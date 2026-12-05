module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sushovan Majhi, Carola Wenk, "Distance
   Measures for Geometric Graphs", arXiv:2209.12869, https://arxiv.org/abs/2209.12869. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12869.GGD
public import Papers.arxiv_2209_12869.Tightness
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Blob-Graph Reduction from 3-PARTITION to PROBLEM GGD

This module formalizes **Definition 10 (`PROBLEM GGD`)** (`main.tex:920-923`) and the planar
2D blob-graph construction used in the proof of **Proposition 6 (`prop:hard-2D`)**
(`main.tex:941-1165`, `fig:blob`, `fig:reduction`) of Sushovan Majhi and Carola Wenk,
*Distance Measures for Geometric Graphs* (`arXiv:2209.12869`,
`main.tex`).

## Main definitions

- `ProblemGGD`: Definition 10 decision predicate (`0 ≤ τ ∧ ∃ π ∈ Π(G, H), π.cost C_V C_E ≤ τ`).
- `blobOffset`: integer horizontal start index of the `r`-th blob in a side-by-side blob layout.
- `blobCollectionGraph`: planar geometric graph in `ℝ²` (`GeometricGraph 2`) consisting of
  non-overlapping path-connected blobs of given positive sizes `sizes`.

## Main results

- `problemGGD_iff_ggd_le`: `ProblemGGD C_V C_E G H τ ↔ 0 ≤ τ ∧ ggd C_V C_E G H ≤ τ`.
- `matchingCost_ge_vol_diff_add_two_deleted`: strengthened volume-difference lower bound used in
  `main.tex:1150`.
- `card_vertices_blobCollectionGraph`, `volume_blobCollectionGraph`,
  `blobCollectionGraph_noIsolated`, `vertex_x_bounds_blobCollectionGraph`: exact structural
  properties of the planar blob graphs.
-/

public section

namespace Papers.arxiv_2209_12869

/-- **Definition 10 (PROBLEM `GGD`)** (`main.tex:920-923`):
given geometric graphs `G, H ∈ 𝒢(ℝ^d)` and a threshold `τ ≥ 0`, does there exist an inexact
matching `π ∈ Π(G, H)` with `π.cost C_V C_E ≤ τ`? -/
@[expose] def ProblemGGD {d : ℕ} (C_V C_E : ℝ) (G H : GeometricGraph d) (τ : ℝ) : Prop :=
  0 ≤ τ ∧ ∃ π : InexactMatching G H, π.cost C_V C_E ≤ τ

/-- `ProblemGGD C_V C_E G H τ` holds iff `0 ≤ τ` and `ggd C_V C_E G H ≤ τ`. -/
theorem problemGGD_iff_ggd_le {d : ℕ} (C_V C_E : ℝ) (G H : GeometricGraph d) (τ : ℝ) :
    ProblemGGD C_V C_E G H τ ↔ 0 ≤ τ ∧ ggd C_V C_E G H ≤ τ := by
  unfold ProblemGGD
  constructor
  · rintro ⟨hτ, π, hπ⟩
    exact ⟨hτ, (ggd_le_cost C_V C_E π).trans hπ⟩
  · rintro ⟨hτ, hle⟩
    obtain ⟨π, hπ⟩ := exists_matching_cost_eq_ggd C_V C_E G H
    exact ⟨hτ, π, hπ.le.trans hle⟩

/-- Strengthened Lemma 4 (`main.tex:1150`): for any matching `π ∈ Π(G, H)` and `C_E ≥ 0`,
`π.cost C_V C_E` is at least the matched-vertex cost plus `C_E (vol(H) - vol(G))` plus
`2 C_E ∑_{π(e) = none} |e|`. -/
theorem matchingCost_ge_vol_diff_add_two_deleted {d : ℕ} {C_V C_E : ℝ}
    (hCE : 0 ≤ C_E) {G H : GeometricGraph d} (π : InexactMatching G H) :
    (∑ u ∈ G.vertices, C_V * optDist (some u) (π.mapPt u)) +
    C_E * (H.volume - G.volume) +
    2 * C_E * (∑ e ∈ G.edges.filter (fun e ↦ (π.mapEdge e).isNone), edgeLen e) ≤
      π.cost C_V C_E := by
  classical
  rw [InexactMatching.cost_eq_sums]
  let S_G := G.edges.filter (fun e ↦ (π.mapEdge e).isSome)
  let D_G := G.edges.filter (fun e ↦ (π.mapEdge e).isNone)
  let S_H := H.edges.filter (fun f ↦ (π.invEdge f).isSome)
  let I_H := H.edges.filter (fun f ↦ (π.invEdge f).isNone)
  -- Bijection between `S_G` and `S_H` via `π.mapEdge`.
  let fMap : Sym2 (Point d) → Sym2 (Point d) := fun e ↦ (π.mapEdge e).getD s(0, 0)
  have hS_im : S_G.image fMap = S_H := by
    ext f
    simp only [Finset.mem_image, Finset.mem_filter, S_G, S_H]
    constructor
    · rintro ⟨e, ⟨heG, hs⟩, rfl⟩
      rcases Option.isSome_iff_exists.mp hs with ⟨f', hf'⟩
      have hfMap : fMap e = f' := by simp [fMap, hf']
      rw [hfMap]
      have hf'H := π.mem_edges_of_mapEdge_eq_some hf'
      exact ⟨hf'H, by simp [(π.mapEdge_eq_some_iff_invEdge heG hf'H).mp hf']⟩
    · rintro ⟨hfH, hs⟩
      rcases Option.isSome_iff_exists.mp hs with ⟨e, he⟩
      have he' : π.symm.mapEdge f = some e := by rwa [InexactMatching.mapEdge_symm]
      have heG := π.symm.mem_edges_of_mapEdge_eq_some he'
      have hfwd := (π.mapEdge_eq_some_iff_invEdge heG hfH).mpr he
      exact ⟨e, ⟨heG, by simp [hfwd]⟩, by simp [fMap, hfwd]⟩
  have hS_inj : Set.InjOn fMap S_G := by
    intro e₁ he₁ e₂ he₂ heq
    have he₁G := (Finset.mem_filter.mp he₁).1
    have he₂G := (Finset.mem_filter.mp he₂).1
    rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp he₁).2 with ⟨f₁, hf₁⟩
    rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp he₂).2 with ⟨f₂, hf₂⟩
    have h1 : fMap e₁ = f₁ := by simp [fMap, hf₁]
    have h2 : fMap e₂ = f₂ := by simp [fMap, hf₂]
    rw [h1, h2] at heq
    exact π.mapEdge_injective he₁G he₂G hf₁ (heq ▸ hf₂)
  have hvolG : G.volume = (∑ e ∈ S_G, edgeLen e) + ∑ e ∈ D_G, edgeLen e := by
    rw [GeometricGraph.volume_eq_sum]
    have := (Finset.sum_filter_add_sum_filter_not G.edges (fun e ↦ (π.mapEdge e).isSome)
      edgeLen).symm
    have hD : G.edges.filter (fun e ↦ ¬(π.mapEdge e).isSome = true) = D_G := by
      ext e; simp [D_G]
    rwa [hD] at this
  have hvolH : H.volume = (∑ e ∈ S_G, edgeLen (fMap e)) + ∑ f ∈ I_H, edgeLen f := by
    rw [GeometricGraph.volume_eq_sum]
    have := (Finset.sum_filter_add_sum_filter_not H.edges (fun f ↦ (π.invEdge f).isSome)
      edgeLen).symm
    have hI : H.edges.filter (fun f ↦ ¬(π.invEdge f).isSome = true) = I_H := by
      ext f; simp [I_H]
    rw [hI] at this
    rw [this]
    change (∑ x ∈ S_H, edgeLen x) + ∑ x ∈ I_H, edgeLen x = _
    rw [← hS_im, Finset.sum_image hS_inj]
  have hG_edges :
      (∑ e ∈ G.edges, match π.mapEdge e with
        | some f => C_E * |edgeLen e - edgeLen f|
        | none => C_E * edgeLen e) =
      (∑ e ∈ S_G, C_E * |edgeLen e - edgeLen (fMap e)|) +
      (∑ e ∈ D_G, C_E * edgeLen e) := by
    rw [← Finset.sum_filter_add_sum_filter_not G.edges (fun e ↦ (π.mapEdge e).isSome)]
    have hD : G.edges.filter (fun e ↦ ¬(π.mapEdge e).isSome = true) = D_G := by
      ext e; simp [D_G]
    rw [hD]
    congr 1
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp he).2 with ⟨f, hf⟩
      simp [fMap, hf]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      have hnone := Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp he).2
      simp [hnone]
  have hH_edges :
      (∑ f ∈ H.edges, match π.invEdge f with | some _ => 0 | none => C_E * edgeLen f) =
      ∑ f ∈ I_H, C_E * edgeLen f := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rcases Option.eq_none_or_eq_some (π.invEdge f) with h | ⟨e, h⟩ <;> simp [h]
  have hdiff_le :
      C_E * ((∑ e ∈ S_G, edgeLen (fMap e)) - ∑ e ∈ S_G, edgeLen e) ≤
      ∑ e ∈ S_G, C_E * |edgeLen e - edgeLen (fMap e)| := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ hCE
    have := neg_le_abs (edgeLen e - edgeLen (fMap e))
    linarith
  have hsum_eq :
      (∑ u ∈ G.vertices, C_V * optDist (some u) (π.mapPt u)) +
      (∑ e ∈ S_G, C_E * |edgeLen e - edgeLen (fMap e)|) +
      (∑ e ∈ D_G, C_E * edgeLen e) +
      (∑ f ∈ I_H, C_E * edgeLen f) =
      (∑ u ∈ G.vertices, C_V * optDist (some u) (π.mapPt u)) +
      (∑ e ∈ G.edges, match π.mapEdge e with
        | some f => C_E * |edgeLen e - edgeLen f|
        | none => C_E * edgeLen e) +
      (∑ f ∈ H.edges, match π.invEdge f with | some _ => 0 | none => C_E * edgeLen f) := by
    rw [hG_edges, hH_edges]; ring
  have hmulD : C_E * (∑ e ∈ D_G, edgeLen e) = ∑ e ∈ D_G, C_E * edgeLen e := by
    rw [Finset.mul_sum]
  have hmulI : C_E * (∑ f ∈ I_H, edgeLen f) = ∑ f ∈ I_H, C_E * edgeLen f := by
    rw [Finset.mul_sum]
  have hrew_goal :
      (∑ u ∈ G.vertices, C_V * optDist (some u) (π.mapPt u)) +
      C_E * (H.volume - G.volume) +
      2 * C_E * (∑ e ∈ D_G, edgeLen e) ≤
      (∑ u ∈ G.vertices, C_V * optDist (some u) (π.mapPt u)) +
      (∑ e ∈ S_G, C_E * |edgeLen e - edgeLen (fMap e)|) +
      (∑ e ∈ D_G, C_E * edgeLen e) +
      (∑ f ∈ I_H, C_E * edgeLen f) := by
    rw [hvolG, hvolH]
    linarith
  exact hrew_goal.trans (le_of_eq (hsum_eq.trans (by
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · exact Finset.sum_congr rfl fun e _ ↦ by cases π.mapEdge e <;> rfl
    · exact Finset.sum_congr rfl fun f _ ↦ by cases π.invEdge f <;> rfl)))

/-! ### Side-by-side planar blob layout (`fig:blob`, `fig:reduction`) -/

/-- Horizontal integer grid offset of blob `r` in a side-by-side layout of blobs with sizes
`sizes`: each blob of size `k` occupies integer columns `[off, off + k]` (width `k`) followed by
a 1-column gap before the next blob. -/
@[expose] def blobOffset (sizes : List ℕ) (r : ℕ) : ℕ :=
  ((sizes.take r).map (· + 1)).sum

/-- Offset of blob `0` is `0`. -/
@[simp]
theorem blobOffset_zero (sizes : List ℕ) : blobOffset sizes 0 = 0 := rfl

/-- `blobOffset sizes r` equals the sum plus the count of the first `r` blob sizes. -/
theorem blobOffset_eq_sum_add_length (sizes : List ℕ) (r : ℕ) :
    blobOffset sizes r = (sizes.take r).sum + (sizes.take r).length := by
  unfold blobOffset
  induction (sizes.take r) with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-- Total offset after all blobs equals `sizes.sum + sizes.length`. -/
theorem blobOffset_length (sizes : List ℕ) :
    blobOffset sizes sizes.length = sizes.sum + sizes.length := by
  unfold blobOffset
  rw [List.take_length]
  induction sizes with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-- Strict separation between consecutive blobs: if `r₁ < r₂` and `r₁ < sizes.length`, then
`blobOffset sizes r₁ + sizes[r₁] + 1 ≤ blobOffset sizes r₂`. -/
theorem blobOffset_add_succ_le {sizes : List ℕ} {r₁ r₂ : ℕ}
    (hr₁ : r₁ < sizes.length) (hlt : r₁ < r₂) :
    blobOffset sizes r₁ + sizes[r₁] + 1 ≤ blobOffset sizes r₂ := by
  have h1 : blobOffset sizes (r₁ + 1) = blobOffset sizes r₁ + sizes[r₁] + 1 := by
    unfold blobOffset
    rw [List.take_add_one, List.getElem?_eq_getElem hr₁]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero]
    omega
  have hmono : ∀ a d : ℕ, blobOffset sizes a ≤ blobOffset sizes (a + d) := by
    intro a d
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep : blobOffset sizes (a + d) ≤ blobOffset sizes (a + d + 1) := by
        unfold blobOffset
        rw [List.take_add_one]
        cases sizes[a + d]? with
        | none => simp
        | some v =>
          simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
            List.sum_append, List.sum_cons, List.sum_nil, add_zero]
          omega
      exact ih.trans (by simpa [Nat.add_assoc] using hstep)
  have h2 := hmono (r₁ + 1) (r₂ - (r₁ + 1))
  have hr2 : r₁ + 1 + (r₂ - (r₁ + 1)) = r₂ := by omega
  rw [hr2] at h2
  omega

/-- Upper vertex `u_{t+1}` of blob `r` (`0 ≤ t < sizes[r]`). -/
@[expose] noncomputable def blobU (x₀ δ L : ℝ) (sizes : List ℕ) (r t : ℕ) : Point 2 :=
  pt2 (x₀ + ((blobOffset sizes r + t : ℕ) : ℝ) * δ) L

/-- Lower vertex `l_{t+1}` of blob `r` (`0 ≤ t < sizes[r]`). -/
@[expose] noncomputable def blobL (x₀ δ : ℝ) (sizes : List ℕ) (r t : ℕ) : Point 2 :=
  pt2 (x₀ + ((blobOffset sizes r + t + 1 : ℕ) : ℝ) * δ) 0

/-- Slanted edge `{u_{t+1}, l_{t+1}}` of blob `r` (`0 ≤ t < sizes[r]`). -/
@[expose] noncomputable def blobSlantedEdge (x₀ δ L : ℝ) (sizes : List ℕ) (r t : ℕ) :
    Sym2 (Point 2) :=
  s(blobU x₀ δ L sizes r t, blobL x₀ δ sizes r t)

/-- Vertical edge `{u_{t+2}, l_{t+1}}` of blob `r` (`0 ≤ t < sizes[r] - 1`). -/
@[expose] noncomputable def blobVerticalEdge (x₀ δ L : ℝ) (sizes : List ℕ) (r t : ℕ) :
    Sym2 (Point 2) :=
  s(blobU x₀ δ L sizes r (t + 1), blobL x₀ δ sizes r t)

/-- Horizontal coordinate of an upper blob vertex `blobU`. -/
theorem blobU_apply_zero (x₀ δ L : ℝ) (sizes : List ℕ) (r t : ℕ) :
    blobU x₀ δ L sizes r t 0 = x₀ + ((blobOffset sizes r + t : ℕ) : ℝ) * δ := by
  simp [blobU]

/-- Vertical coordinate of an upper blob vertex `blobU` is `L`. -/
theorem blobU_apply_one (x₀ δ L : ℝ) (sizes : List ℕ) (r t : ℕ) :
    blobU x₀ δ L sizes r t 1 = L := by
  simp [blobU]

/-- Horizontal coordinate of a lower blob vertex `blobL`. -/
theorem blobL_apply_zero (x₀ δ : ℝ) (sizes : List ℕ) (r t : ℕ) :
    blobL x₀ δ sizes r t 0 = x₀ + ((blobOffset sizes r + t + 1 : ℕ) : ℝ) * δ := by
  simp [blobL]

/-- Vertical coordinate of a lower blob vertex `blobL` is `0`. -/
theorem blobL_apply_one (x₀ δ : ℝ) (sizes : List ℕ) (r t : ℕ) :
    blobL x₀ δ sizes r t 1 = 0 := by
  simp [blobL]

/-- On unit spacing (`δ = 1`) with integer shift `xOff` and height `L`, `blobU` lands on the
integer grid point `(xOff + blobOffset sizes r + t, L)`. -/
theorem blobU_eq_pt2_unit (xOff L : ℕ) (sizes : List ℕ) (r t : ℕ) :
    blobU (xOff : ℝ) 1 (L : ℝ) sizes r t =
      pt2 ((xOff + blobOffset sizes r + t : ℕ) : ℝ) (L : ℝ) := by
  simp only [blobU, mul_one]
  congr 1
  push_cast
  ring

/-- On unit spacing (`δ = 1`) with integer shift `xOff`, `blobL` lands on the integer grid point
`(xOff + blobOffset sizes r + t + 1, 0)`. -/
theorem blobL_eq_pt2_unit (xOff : ℕ) (sizes : List ℕ) (r t : ℕ) :
    blobL (xOff : ℝ) 1 sizes r t =
      pt2 ((xOff + blobOffset sizes r + t + 1 : ℕ) : ℝ) 0 := by
  simp only [blobL, mul_one]
  congr 1
  push_cast
  ring

/-- Characterization of `π.mapEdge` on a slanted blob edge. -/
theorem InexactMatching.mapEdge_blobSlantedEdge_eq_some_iff
    {G H : GeometricGraph 2} (π : InexactMatching G H)
    {x₀ δ L : ℝ} {sizes : List ℕ} {r t : ℕ} {f : Sym2 (Point 2)} :
    π.mapEdge (blobSlantedEdge x₀ δ L sizes r t) = some f ↔
      ∃ a' b', π.mapPt (blobU x₀ δ L sizes r t) = some a' ∧
        π.mapPt (blobL x₀ δ sizes r t) = some b' ∧ s(a', b') ∈ H.edges ∧ s(a', b') = f := by
  rw [blobSlantedEdge, InexactMatching.mapEdge_mk_eq_some_iff]

/-- Characterization of `π.mapEdge` on a vertical blob edge. -/
theorem InexactMatching.mapEdge_blobVerticalEdge_eq_some_iff
    {G H : GeometricGraph 2} (π : InexactMatching G H)
    {x₀ δ L : ℝ} {sizes : List ℕ} {r t : ℕ} {f : Sym2 (Point 2)} :
    π.mapEdge (blobVerticalEdge x₀ δ L sizes r t) = some f ↔
      ∃ a' b', π.mapPt (blobU x₀ δ L sizes r (t + 1)) = some a' ∧
        π.mapPt (blobL x₀ δ sizes r t) = some b' ∧ s(a', b') ∈ H.edges ∧ s(a', b') = f := by
  rw [blobVerticalEdge, InexactMatching.mapEdge_mk_eq_some_iff]

/-- Length of every slanted edge is `√(δ² + L²)`. -/
theorem edgeLen_blobSlantedEdge (x₀ δ L : ℝ) (sizes : List ℕ) (r t : ℕ) :
    edgeLen (blobSlantedEdge x₀ δ L sizes r t) = Real.sqrt (δ ^ 2 + L ^ 2) := by
  simp only [blobSlantedEdge, blobU, blobL, edgeLen_mk, dist_pt2]
  congr 1
  push_cast
  ring

/-- Length of every vertical edge is `L` (for `0 ≤ L`). -/
theorem edgeLen_blobVerticalEdge (x₀ δ : ℝ) {L : ℝ} (hL : 0 ≤ L) (sizes : List ℕ) (r t : ℕ) :
    edgeLen (blobVerticalEdge x₀ δ L sizes r t) = L := by
  simp only [blobVerticalEdge, blobU, blobL, edgeLen_mk, dist_pt2]
  have : ((x₀ + ((blobOffset sizes r + (t + 1) : ℕ) : ℝ) * δ) -
      (x₀ + ((blobOffset sizes r + t + 1 : ℕ) : ℝ) * δ)) ^ 2 + (L - 0) ^ 2 = L ^ 2 := by
    push_cast; ring
  rw [this, Real.sqrt_sq hL]

/-- All upper vertices in a blob collection are distinct from all lower vertices (for `L ≠ 0`). -/
theorem blobU_ne_blobL {x₀ δ L : ℝ} (hL : L ≠ 0) (sizes : List ℕ) (r₁ t₁ r₂ t₂ : ℕ) :
    blobU x₀ δ L sizes r₁ t₁ ≠ blobL x₀ δ sizes r₂ t₂ := by
  intro h
  have := congrArg (fun p : Point 2 ↦ p 1) h
  simp [blobU, blobL, hL] at this

/-- Distinct `(r, t)` pairs produce distinct integer columns `blobOffset sizes r + t`. -/
theorem blobCol_inj {sizes : List ℕ} {r₁ r₂ t₁ t₂ : ℕ}
    (hr₁ : r₁ < sizes.length) (ht₁ : t₁ < sizes[r₁])
    (hr₂ : r₂ < sizes.length) (ht₂ : t₂ < sizes[r₂])
    (heq : blobOffset sizes r₁ + t₁ = blobOffset sizes r₂ + t₂) : r₁ = r₂ ∧ t₁ = t₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have := blobOffset_add_succ_le hr₁ hlt; omega
  · exact ⟨rfl, by omega⟩
  · have := blobOffset_add_succ_le hr₂ hgt; omega

/-- Upper vertex coordinates are injective over valid `(r, t)` indices. -/
theorem blobU_inj {x₀ δ L : ℝ} (hδ : 0 < δ) {sizes : List ℕ} {r₁ r₂ t₁ t₂ : ℕ}
    (hr₁ : r₁ < sizes.length) (ht₁ : t₁ < sizes[r₁])
    (hr₂ : r₂ < sizes.length) (ht₂ : t₂ < sizes[r₂])
    (heq : blobU x₀ δ L sizes r₁ t₁ = blobU x₀ δ L sizes r₂ t₂) : r₁ = r₂ ∧ t₁ = t₂ := by
  have hx := congrArg (fun p : Point 2 ↦ p 0) heq
  simp only [blobU, pt2_apply_zero] at hx
  have hcast : ((blobOffset sizes r₁ + t₁ : ℕ) : ℝ) = ((blobOffset sizes r₂ + t₂ : ℕ) : ℝ) := by
    have hmul :
        (((blobOffset sizes r₁ + t₁ : ℕ) : ℝ) - ((blobOffset sizes r₂ + t₂ : ℕ) : ℝ)) * δ = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · linarith
    · exact absurd h0 hδ.ne'
  exact blobCol_inj hr₁ ht₁ hr₂ ht₂ (Nat.cast_injective hcast)

/-- Lower vertex coordinates are injective over valid `(r, t)` indices. -/
theorem blobL_inj {x₀ δ : ℝ} (hδ : 0 < δ) {sizes : List ℕ} {r₁ r₂ t₁ t₂ : ℕ}
    (hr₁ : r₁ < sizes.length) (ht₁ : t₁ < sizes[r₁])
    (hr₂ : r₂ < sizes.length) (ht₂ : t₂ < sizes[r₂])
    (heq : blobL x₀ δ sizes r₁ t₁ = blobL x₀ δ sizes r₂ t₂) : r₁ = r₂ ∧ t₁ = t₂ := by
  have hx := congrArg (fun p : Point 2 ↦ p 0) heq
  simp only [blobL, pt2_apply_zero] at hx
  have hcast : ((blobOffset sizes r₁ + t₁ + 1 : ℕ) : ℝ) =
      ((blobOffset sizes r₂ + t₂ + 1 : ℕ) : ℝ) := by
    have : (((blobOffset sizes r₁ + t₁ + 1 : ℕ) : ℝ) -
        ((blobOffset sizes r₂ + t₂ + 1 : ℕ) : ℝ)) * δ = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exact absurd h0 hδ.ne'
  have hnat : blobOffset sizes r₁ + t₁ + 1 = blobOffset sizes r₂ + t₂ + 1 :=
    Nat.cast_injective hcast
  exact blobCol_inj hr₁ ht₁ hr₂ ht₂ (by omega)

/-- Index set of valid `(r, t)` pairs (`r < sizes.length`, `t < sizes[r]`). -/
def blobIndices (sizes : List ℕ) : Finset (ℕ × ℕ) :=
  ((List.range sizes.length).flatMap fun r ↦
    (List.range (sizes.getD r 0)).map fun t ↦ (r, t)).toFinset

/-- Membership in `blobIndices`. -/
theorem mem_blobIndices_iff {sizes : List ℕ} {p : ℕ × ℕ} :
    p ∈ blobIndices sizes ↔ ∃ hr : p.1 < sizes.length, p.2 < sizes[p.1] := by
  simp only [blobIndices, List.mem_toFinset, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨r, hr, t, ht, rfl⟩
    have hget : sizes.getD r 0 = sizes[r] := by simp [List.getD_eq_getElem?_getD, hr]
    exact ⟨hr, hget ▸ ht⟩
  · rintro ⟨hr, ht⟩
    have hget : sizes.getD p.1 0 = sizes[p.1] := by simp [List.getD_eq_getElem?_getD, hr]
    exact ⟨p.1, hr, p.2, hget.symm ▸ ht, rfl⟩

/-- Cardinality of `blobIndices sizes` equals `sizes.sum`. -/
theorem card_blobIndices (sizes : List ℕ) : (blobIndices sizes).card = sizes.sum := by
  have hnd : ((List.range sizes.length).flatMap fun r ↦
      (List.range (sizes.getD r 0)).map fun t ↦ (r, t)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun r _ ↦ List.nodup_range.map fun _ _ h ↦ (Prod.mk.inj h).2, ?_⟩
    exact List.nodup_range.imp_of_mem fun {r₁ r₂} _ _ hne p hp₁ hp₂ ↦ by
      rcases List.mem_map.mp hp₁ with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  rw [blobIndices, List.toFinset_card_of_nodup hnd, List.length_flatMap]
  have hmap : ((List.range sizes.length).map fun r ↦
      ((List.range (sizes.getD r 0)).map fun t ↦ (r, t)).length) = sizes := by
    apply List.ext_getElem
    · simp
    · intro r hr1 hr2
      simp [List.getD_eq_getElem?_getD, hr2]
  rw [hmap]

/-- Index set of valid vertical-edge pairs (`r < sizes.length`, `t + 1 < sizes[r]`). -/
def blobVertIndices (sizes : List ℕ) : Finset (ℕ × ℕ) :=
  ((List.range sizes.length).flatMap fun r ↦
    (List.range (sizes.getD r 0 - 1)).map fun t ↦ (r, t)).toFinset

/-- Membership in `blobVertIndices`. -/
theorem mem_blobVertIndices_iff {sizes : List ℕ} {p : ℕ × ℕ} :
    p ∈ blobVertIndices sizes ↔ ∃ hr : p.1 < sizes.length, p.2 + 1 < sizes[p.1] := by
  simp only [blobVertIndices, List.mem_toFinset, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨r, hr, t, ht, rfl⟩
    have hget : sizes.getD r 0 = sizes[r] := by simp [List.getD_eq_getElem?_getD, hr]
    exact ⟨hr, by dsimp only; rw [hget] at ht; omega⟩
  · rintro ⟨hr, ht⟩
    have hget : sizes.getD p.1 0 = sizes[p.1] := by simp [List.getD_eq_getElem?_getD, hr]
    exact ⟨p.1, hr, p.2, by rw [hget]; omega, rfl⟩

/-- Cardinality of `blobVertIndices sizes` equals `sizes.sum - sizes.length` when all sizes are
positive. -/
theorem card_blobVertIndices {sizes : List ℕ} (hpos : ∀ a ∈ sizes, 0 < a) :
    (blobVertIndices sizes).card = sizes.sum - sizes.length := by
  have hnd : ((List.range sizes.length).flatMap fun r ↦
      (List.range (sizes.getD r 0 - 1)).map fun t ↦ (r, t)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun r _ ↦ List.nodup_range.map fun _ _ h ↦ (Prod.mk.inj h).2, ?_⟩
    exact List.nodup_range.imp_of_mem fun {r₁ r₂} _ _ hne p hp₁ hp₂ ↦ by
      rcases List.mem_map.mp hp₁ with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  rw [blobVertIndices, List.toFinset_card_of_nodup hnd, List.length_flatMap]
  have hmap : ((List.range sizes.length).map fun r ↦
      ((List.range (sizes.getD r 0 - 1)).map fun t ↦ (r, t)).length) =
      sizes.map (· - 1) := by
    apply List.ext_getElem
    · simp
    · intro r hr1 hr2
      rw [List.length_map] at hr2
      simp [List.getD_eq_getElem?_getD, hr2]
  rw [hmap]
  clear hnd hmap
  induction sizes with
  | nil => simp
  | cons a rest ih =>
    have ha := hpos a (List.mem_cons_self ..)
    have hrest := ih fun b hb ↦ hpos b (List.mem_cons_of_mem a hb)
    have hlen_le_sum : ∀ l : List ℕ, (∀ b ∈ l, 0 < b) → l.length ≤ l.sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons b tl ih2 =>
        intro htl_pos
        have hb := htl_pos b (List.mem_cons_self ..)
        have htl := ih2 fun c hc ↦ htl_pos c (List.mem_cons_of_mem b hc)
        simp only [List.length_cons, List.sum_cons]
        omega
    have hge : rest.length ≤ rest.sum :=
      hlen_le_sum rest fun b hb ↦ hpos b (List.mem_cons_of_mem a hb)
    rw [List.map_cons, List.sum_cons, List.sum_cons, List.length_cons, hrest]
    omega

private theorem mem_segment_iff_endpoints_or_open {d : ℕ} {a b p : Point d} :
    p ∈ segment ℝ a b → p = a ∨ p = b ∨ p ∈ openSegment ℝ a b := by
  rintro ⟨r₁, r₂, hr₁, hr₂, hr12, rfl⟩
  rcases eq_or_lt_of_le hr₁ with h1 | hr₁'
  · right; left
    have h2 : r₂ = 1 := by linarith
    simp [← h1, h2]
  · rcases eq_or_lt_of_le hr₂ with h2 | hr₂'
    · left
      have h1 : r₁ = 1 := by linarith
      simp [← h2, h1]
    · right; right; exact ⟨r₁, r₂, hr₁', hr₂', hr12, rfl⟩

/-- Open-segment coordinate bounds in `ℝ²`. -/
private theorem openSegment_x_eq {a b p : Point 2} (hp : p ∈ openSegment ℝ a b) (hab : a 0 = b 0) :
    p 0 = a 0 := by
  rcases hp with ⟨r₁, r₂, _, _, hr12, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hab]
  calc r₁ * b 0 + r₂ * b 0 = (r₁ + r₂) * b 0 := by ring
    _ = b 0 := by rw [hr12, one_mul]

private theorem openSegment_x_strict {a b p : Point 2} (hp : p ∈ openSegment ℝ a b)
    (hab : a 0 < b 0) : a 0 < p 0 ∧ p 0 < b 0 := by
  rcases hp with ⟨r₁, r₂, hr₁, hr₂, hr12, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : r₁ * a 0 < r₁ * b 0 := mul_lt_mul_of_pos_left hab hr₁
  have h2 : r₂ * a 0 < r₂ * b 0 := mul_lt_mul_of_pos_left hab hr₂
  have hsum_a : r₁ * a 0 + r₂ * a 0 = a 0 := by
    calc r₁ * a 0 + r₂ * a 0 = (r₁ + r₂) * a 0 := by ring
      _ = a 0 := by rw [hr12, one_mul]
  have hsum_b : r₁ * b 0 + r₂ * b 0 = b 0 := by
    calc r₁ * b 0 + r₂ * b 0 = (r₁ + r₂) * b 0 := by ring
      _ = b 0 := by rw [hr12, one_mul]
  constructor <;> linarith

private theorem openSegment_y_strict {a b p : Point 2} {L : ℝ} (hL : 0 < L)
    (hp : p ∈ openSegment ℝ a b) (ha : a 1 = L) (hb : b 1 = 0) :
    0 < p 1 ∧ p 1 < L := by
  rcases hp with ⟨r₁, r₂, hr₁, hr₂, hr12, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha, hb, mul_zero, add_zero]
  exact ⟨mul_pos hr₁ hL, by nlinarith⟩

/-- **Planar blob-collection geometric graph** (`fig:blob`, `fig:reduction`, `main.tex:955-1021`):
given positive blob sizes `sizes`, horizontal offset `x₀`, spacing `δ > 0`, and row height `L > 0`,
constructs the non-crossing planar geometric graph in `ℝ²` (`GeometricGraph 2`) consisting of
`sizes.length` disjoint path-connected blobs placed side-by-side. -/
noncomputable def blobCollectionGraph (sizes : List ℕ) (x₀ δ L : ℝ)
    (hδ : 0 < δ) (hL : 0 < L) : GeometricGraph 2 := by
  classical
  let idx := blobIndices sizes
  let vidx := blobVertIndices sizes
  let V : Finset (Point 2) :=
    idx.image (fun p ↦ blobU x₀ δ L sizes p.1 p.2) ∪
    idx.image (fun p ↦ blobL x₀ δ sizes p.1 p.2)
  let E_s : Finset (Sym2 (Point 2)) :=
    idx.image (fun p ↦ blobSlantedEdge x₀ δ L sizes p.1 p.2)
  let E_v : Finset (Sym2 (Point 2)) :=
    vidx.image (fun p ↦ blobVerticalEdge x₀ δ L sizes p.1 p.2)
  let E : Finset (Sym2 (Point 2)) := E_s ∪ E_v
  refine
    { vertices := V
      edges := E
      loopless := ?_
      edges_mem_vertices := ?_
      noncrossing := ?_ }
  · intro e he
    simp only [E, E_s, E_v, Finset.mem_union, Finset.mem_image] at he
    rcases he with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩
    · simp [blobSlantedEdge, Sym2.mk_isDiag_iff, blobU_ne_blobL hL.ne']
    · simp [blobVerticalEdge, Sym2.mk_isDiag_iff, blobU_ne_blobL hL.ne']
  · intro e he v hv
    simp only [E, E_s, E_v, Finset.mem_union, Finset.mem_image] at he
    rcases he with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
    · rcases mem_blobVertIndices_iff.mp hp with ⟨hr, ht⟩
      have hp1 : (p.1, p.2 + 1) ∈ idx := mem_blobIndices_iff.mpr ⟨hr, ht⟩
      have hp0 : (p.1, p.2) ∈ idx := mem_blobIndices_iff.mpr ⟨hr, by dsimp only; omega⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p.1, p.2 + 1), hp1, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p.1, p.2), hp0, rfl⟩)
  · -- Non-crossing via y-separation (endpoints vs interiors) + disjoint open x-projections!
    intro e₁ he₁ e₂ he₂ hne pt ⟨hpt1, hpt2⟩
    have hedge_class : ∀ e ∈ E, pt ∈ edgeSegment e →
        (pt ∈ e ∧ (pt 1 = L ∨ pt 1 = 0)) ∨
        (0 < pt 1 ∧ pt 1 < L ∧
          ((∃ p ∈ idx, e = blobSlantedEdge x₀ δ L sizes p.1 p.2 ∧
              x₀ + ((blobOffset sizes p.1 + p.2 : ℕ) : ℝ) * δ < pt 0 ∧
              pt 0 < x₀ + ((blobOffset sizes p.1 + p.2 + 1 : ℕ) : ℝ) * δ) ∨
           (∃ p ∈ vidx, e = blobVerticalEdge x₀ δ L sizes p.1 p.2 ∧
              pt 0 = x₀ + ((blobOffset sizes p.1 + p.2 + 1 : ℕ) : ℝ) * δ))) := by
      intro e he hpt
      simp only [E, E_s, E_v, Finset.mem_union, Finset.mem_image] at he
      rcases he with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [blobSlantedEdge, edgeSegment_mk] at hpt
        rcases mem_segment_iff_endpoints_or_open hpt with rfl | rfl | hopen
        · exact Or.inl ⟨by simp [blobSlantedEdge], Or.inl (by simp [blobU])⟩
        · exact Or.inl ⟨by simp [blobSlantedEdge], Or.inr (by simp [blobL])⟩
        · have hy := openSegment_y_strict hL hopen (by simp [blobU]) (by simp [blobL])
          have hlt : (blobU x₀ δ L sizes p.1 p.2) 0 < (blobL x₀ δ sizes p.1 p.2) 0 := by
            simp only [blobU, blobL, pt2_apply_zero]; push_cast; linarith
          have hx := openSegment_x_strict hopen hlt
          simp only [blobU, blobL, pt2_apply_zero] at hx
          exact Or.inr ⟨hy.1, hy.2, Or.inl ⟨p, hp, rfl, hx.1, hx.2⟩⟩
      · rw [blobVerticalEdge, edgeSegment_mk] at hpt
        rcases mem_segment_iff_endpoints_or_open hpt with rfl | rfl | hopen
        · exact Or.inl ⟨by simp [blobVerticalEdge], Or.inl (by simp [blobU])⟩
        · exact Or.inl ⟨by simp [blobVerticalEdge], Or.inr (by simp [blobL])⟩
        · have hy := openSegment_y_strict hL hopen (by simp [blobU]) (by simp [blobL])
          have heq : (blobU x₀ δ L sizes p.1 (p.2 + 1)) 0 = (blobL x₀ δ sizes p.1 p.2) 0 := by
            simp only [blobU, blobL, pt2_apply_zero]; push_cast; ring
          have hx := openSegment_x_eq hopen heq
          simp only [blobU, pt2_apply_zero] at hx
          exact Or.inr ⟨hy.1, hy.2, Or.inr ⟨p, hp, rfl, hx⟩⟩
    rcases hedge_class e₁ he₁ hpt1 with ⟨hm1, hy1⟩ | ⟨hy1l, hy1u, ho1⟩ <;>
      rcases hedge_class e₂ he₂ hpt2 with ⟨hm2, hy2⟩ | ⟨hy2l, hy2u, ho2⟩
    · exact ⟨hm1, hm2⟩
    · exfalso; rcases hy1 with h | h <;> linarith
    · exfalso; rcases hy2 with h | h <;> linarith
    · exfalso
      rcases ho1 with ⟨p₁, hp₁, rfl, hx1l, hx1u⟩ | ⟨p₁, hp₁, rfl, hx1⟩ <;>
        rcases ho2 with ⟨p₂, hp₂, rfl, hx2l, hx2u⟩ | ⟨p₂, hp₂, rfl, hx2⟩
      · set m₁ := blobOffset sizes p₁.1 + p₁.2
        set m₂ := blobOffset sizes p₂.1 + p₂.2
        have hlt1 : (m₁ : ℝ) < (m₂ : ℝ) + 1 := by
          have : ((m₂ + 1 : ℕ) : ℝ) = (m₂ : ℝ) + 1 := by push_cast; rfl
          nlinarith
        have hlt2 : (m₂ : ℝ) < (m₁ : ℝ) + 1 := by
          have : ((m₁ + 1 : ℕ) : ℝ) = (m₁ : ℝ) + 1 := by push_cast; rfl
          nlinarith
        have hnat1 : m₁ < m₂ + 1 := by exact_mod_cast hlt1
        have hnat2 : m₂ < m₁ + 1 := by exact_mod_cast hlt2
        have hm_eq : m₁ = m₂ := by omega
        rcases mem_blobIndices_iff.mp hp₁ with ⟨hr₁, ht₁⟩
        rcases mem_blobIndices_iff.mp hp₂ with ⟨hr₂, ht₂⟩
        have hp_eq := blobCol_inj hr₁ ht₁ hr₂ ht₂ hm_eq
        exact hne (by rw [Prod.ext hp_eq.1 hp_eq.2])
      · set m₁ := blobOffset sizes p₁.1 + p₁.2
        set m₂ := blobOffset sizes p₂.1 + p₂.2 + 1
        have hlt1 : (m₁ : ℝ) < (m₂ : ℝ) := by nlinarith
        have hlt2 : (m₂ : ℝ) < (m₁ : ℝ) + 1 := by
          have : ((m₁ + 1 : ℕ) : ℝ) = (m₁ : ℝ) + 1 := by push_cast; rfl
          nlinarith
        have hnat1 : m₁ < m₂ := by exact_mod_cast hlt1
        have hnat2 : m₂ < m₁ + 1 := by exact_mod_cast hlt2
        omega
      · set m₁ := blobOffset sizes p₁.1 + p₁.2 + 1
        set m₂ := blobOffset sizes p₂.1 + p₂.2
        have hlt1 : (m₂ : ℝ) < (m₁ : ℝ) := by nlinarith
        have hlt2 : (m₁ : ℝ) < (m₂ : ℝ) + 1 := by
          have : ((m₂ + 1 : ℕ) : ℝ) = (m₂ : ℝ) + 1 := by push_cast; rfl
          nlinarith
        have hnat1 : m₂ < m₁ := by exact_mod_cast hlt1
        have hnat2 : m₁ < m₂ + 1 := by exact_mod_cast hlt2
        omega
      · set m₁ := blobOffset sizes p₁.1 + p₁.2 + 1
        set m₂ := blobOffset sizes p₂.1 + p₂.2 + 1
        have hcast : (m₁ : ℝ) = (m₂ : ℝ) := by
          have : ((m₁ : ℝ) - (m₂ : ℝ)) * δ = 0 := by linarith
          rcases mul_eq_zero.mp this with h0 | h0
          · linarith
          · exact absurd h0 hδ.ne'
        have hm_eq : blobOffset sizes p₁.1 + p₁.2 = blobOffset sizes p₂.1 + p₂.2 := by
          have : m₁ = m₂ := Nat.cast_injective hcast; omega
        rcases mem_blobVertIndices_iff.mp hp₁ with ⟨hr₁, ht₁⟩
        rcases mem_blobVertIndices_iff.mp hp₂ with ⟨hr₂, ht₂⟩
        have hp_eq := blobCol_inj hr₁ (by omega) hr₂ (by omega) hm_eq
        exact hne (by rw [Prod.ext hp_eq.1 hp_eq.2])

/-- Vertex membership in `blobCollectionGraph`. -/
theorem mem_vertices_blobCollectionGraph {sizes : List ℕ} {x₀ δ L : ℝ}
    {hδ : 0 < δ} {hL : 0 < L} {v : Point 2} :
    v ∈ (blobCollectionGraph sizes x₀ δ L hδ hL).vertices ↔
      (∃ (r : ℕ) (_ : r < sizes.length) (t : ℕ) (_ : t < sizes[r]),
        v = blobU x₀ δ L sizes r t) ∨
      (∃ (r : ℕ) (_ : r < sizes.length) (t : ℕ) (_ : t < sizes[r]),
        v = blobL x₀ δ sizes r t) := by
  classical
  simp only [blobCollectionGraph, Finset.mem_union, Finset.mem_image, mem_blobIndices_iff]
  constructor
  · rintro (⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩ | ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩)
    · exact Or.inl ⟨r, hr, t, ht, rfl⟩
    · exact Or.inr ⟨r, hr, t, ht, rfl⟩
  · rintro (⟨r, hr, t, ht, rfl⟩ | ⟨r, hr, t, ht, rfl⟩)
    · exact Or.inl ⟨(r, t), ⟨hr, ht⟩, rfl⟩
    · exact Or.inr ⟨(r, t), ⟨hr, ht⟩, rfl⟩

/-- Edge membership in `blobCollectionGraph`. -/
theorem mem_edges_blobCollectionGraph {sizes : List ℕ} {x₀ δ L : ℝ}
    {hδ : 0 < δ} {hL : 0 < L} {e : Sym2 (Point 2)} :
    e ∈ (blobCollectionGraph sizes x₀ δ L hδ hL).edges ↔
      (∃ (r : ℕ) (hr : r < sizes.length) (t : ℕ) (_ : t < sizes[r]),
        e = blobSlantedEdge x₀ δ L sizes r t) ∨
      (∃ (r : ℕ) (hr : r < sizes.length) (t : ℕ) (_ : t + 1 < sizes[r]),
        e = blobVerticalEdge x₀ δ L sizes r t) := by
  classical
  simp only [blobCollectionGraph, Finset.mem_union, Finset.mem_image, mem_blobIndices_iff,
    mem_blobVertIndices_iff]
  constructor
  · rintro (⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩ | ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩)
    · exact Or.inl ⟨r, hr, t, ht, rfl⟩
    · exact Or.inr ⟨r, hr, t, ht, rfl⟩
  · rintro (⟨r, hr, t, ht, rfl⟩ | ⟨r, hr, t, ht, rfl⟩)
    · exact Or.inl ⟨(r, t), ⟨hr, ht⟩, rfl⟩
    · exact Or.inr ⟨(r, t), ⟨hr, ht⟩, rfl⟩

/-- Every blob-collection graph has no isolated vertices (`G ∈ 𝒢₀(ℝ²)`). -/
theorem blobCollectionGraph_noIsolated (sizes : List ℕ) (x₀ δ L : ℝ)
    (hδ : 0 < δ) (hL : 0 < L) :
    (blobCollectionGraph sizes x₀ δ L hδ hL).HasNoIsolatedVertex := by
  intro v hv
  rcases mem_vertices_blobCollectionGraph.mp hv with ⟨r, hr, t, ht, rfl⟩ | ⟨r, hr, t, ht, rfl⟩
  · exact ⟨blobSlantedEdge x₀ δ L sizes r t,
      mem_edges_blobCollectionGraph.mpr (Or.inl ⟨r, hr, t, ht, rfl⟩), by simp [blobSlantedEdge]⟩
  · exact ⟨blobSlantedEdge x₀ δ L sizes r t,
      mem_edges_blobCollectionGraph.mpr (Or.inl ⟨r, hr, t, ht, rfl⟩), by simp [blobSlantedEdge]⟩

/-- Vertex count of `blobCollectionGraph`: `|V| = 2 * sizes.sum`. -/
theorem card_vertices_blobCollectionGraph (sizes : List ℕ) (x₀ δ L : ℝ)
    (hδ : 0 < δ) (hL : 0 < L) :
    (blobCollectionGraph sizes x₀ δ L hδ hL).vertices.card = 2 * sizes.sum := by
  classical
  change ((blobIndices sizes).image (fun p ↦ blobU x₀ δ L sizes p.1 p.2) ∪
    (blobIndices sizes).image (fun p ↦ blobL x₀ δ sizes p.1 p.2)).card = 2 * sizes.sum
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injOn, Finset.card_image_of_injOn, card_blobIndices]
    · ring
    · intro p₁ hp₁ p₂ hp₂ hEq
      rcases mem_blobIndices_iff.mp hp₁ with ⟨hr₁, ht₁⟩
      rcases mem_blobIndices_iff.mp hp₂ with ⟨hr₂, ht₂⟩
      have h := blobL_inj hδ hr₁ ht₁ hr₂ ht₂ hEq
      exact Prod.ext h.1 h.2
    · intro p₁ hp₁ p₂ hp₂ hEq
      rcases mem_blobIndices_iff.mp hp₁ with ⟨hr₁, ht₁⟩
      rcases mem_blobIndices_iff.mp hp₂ with ⟨hr₂, ht₂⟩
      have h := blobU_inj hδ hr₁ ht₁ hr₂ ht₂ hEq
      exact Prod.ext h.1 h.2
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨p₁, _, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨p₂, _, hEq⟩
    exact blobU_ne_blobL hL.ne' sizes p₁.1 p₁.2 p₂.1 p₂.2 hEq.symm

/-- Exact volume of `blobCollectionGraph`:
`sizes.sum * √(δ² + L²) + (sizes.sum - sizes.length) * L`. -/
theorem volume_blobCollectionGraph {sizes : List ℕ} (hpos : ∀ a ∈ sizes, 0 < a)
    (x₀ δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) :
    (blobCollectionGraph sizes x₀ δ L hδ hL).volume =
      (sizes.sum : ℝ) * Real.sqrt (δ ^ 2 + L ^ 2) +
      ((sizes.sum - sizes.length : ℕ) : ℝ) * L := by
  classical
  rw [GeometricGraph.volume_eq_sum]
  change ∑ e ∈ (blobIndices sizes).image (fun p ↦ blobSlantedEdge x₀ δ L sizes p.1 p.2) ∪
      (blobVertIndices sizes).image (fun p ↦ blobVerticalEdge x₀ δ L sizes p.1 p.2), edgeLen e = _
  have hdisj : Disjoint
      ((blobIndices sizes).image (fun p ↦ blobSlantedEdge x₀ δ L sizes p.1 p.2))
      ((blobVertIndices sizes).image (fun p ↦ blobVerticalEdge x₀ δ L sizes p.1 p.2)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨p₁, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨p₂, _, hEq⟩
    have hlen1 := edgeLen_blobSlantedEdge x₀ δ L sizes p₁.1 p₁.2
    have hlen2 := edgeLen_blobVerticalEdge x₀ δ hL.le sizes p₂.1 p₂.2
    rw [← hEq, hlen2] at hlen1
    have hsq : Real.sqrt (δ ^ 2 + L ^ 2) > L := by
      conv_rhs => rw [← Real.sqrt_sq hL.le]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    linarith
  have hinj_s : Set.InjOn (fun p : ℕ × ℕ ↦ blobSlantedEdge x₀ δ L sizes p.1 p.2)
      (blobIndices sizes) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    rcases mem_blobIndices_iff.mp hp₁ with ⟨hr₁, ht₁⟩
    rcases mem_blobIndices_iff.mp hp₂ with ⟨hr₂, ht₂⟩
    rcases Sym2.eq_iff.mp hEq with ⟨hu, _⟩ | ⟨hul, _⟩
    · have h := blobU_inj hδ hr₁ ht₁ hr₂ ht₂ hu; exact Prod.ext h.1 h.2
    · exact absurd hul (blobU_ne_blobL hL.ne' sizes _ _ _ _)
  have hinj_v : Set.InjOn (fun p : ℕ × ℕ ↦ blobVerticalEdge x₀ δ L sizes p.1 p.2)
      (blobVertIndices sizes) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    rcases mem_blobVertIndices_iff.mp hp₁ with ⟨hr₁, ht₁⟩
    rcases mem_blobVertIndices_iff.mp hp₂ with ⟨hr₂, ht₂⟩
    rcases Sym2.eq_iff.mp hEq with ⟨_, hl⟩ | ⟨hul, _⟩
    · have h := blobL_inj hδ hr₁ (by omega) hr₂ (by omega) hl; exact Prod.ext h.1 h.2
    · exact absurd hul (blobU_ne_blobL hL.ne' sizes _ _ _ _)
  rw [Finset.sum_union hdisj, Finset.sum_image hinj_s, Finset.sum_image hinj_v]
  have hs : (∑ p ∈ blobIndices sizes, edgeLen (blobSlantedEdge x₀ δ L sizes p.1 p.2)) =
      (sizes.sum : ℝ) * Real.sqrt (δ ^ 2 + L ^ 2) := by
    calc (∑ p ∈ blobIndices sizes, edgeLen (blobSlantedEdge x₀ δ L sizes p.1 p.2))
        = ∑ _p ∈ blobIndices sizes, Real.sqrt (δ ^ 2 + L ^ 2) :=
          Finset.sum_congr rfl fun p _ ↦ edgeLen_blobSlantedEdge x₀ δ L sizes p.1 p.2
      _ = ((blobIndices sizes).card : ℝ) * Real.sqrt (δ ^ 2 + L ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (sizes.sum : ℝ) * Real.sqrt (δ ^ 2 + L ^ 2) := by rw [card_blobIndices]
  have hv : (∑ p ∈ blobVertIndices sizes, edgeLen (blobVerticalEdge x₀ δ L sizes p.1 p.2)) =
      ((sizes.sum - sizes.length : ℕ) : ℝ) * L := by
    calc (∑ p ∈ blobVertIndices sizes, edgeLen (blobVerticalEdge x₀ δ L sizes p.1 p.2))
        = ∑ _p ∈ blobVertIndices sizes, L :=
          Finset.sum_congr rfl fun p _ ↦ edgeLen_blobVerticalEdge x₀ δ hL.le sizes p.1 p.2
      _ = ((blobVertIndices sizes).card : ℝ) * L := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((sizes.sum - sizes.length : ℕ) : ℝ) * L := by rw [card_blobVertIndices hpos]
  rw [hs, hv]

/-- Every edge of `blobCollectionGraph` has length at least `L`. -/
theorem edgeLen_ge_of_mem_blobCollectionGraph {sizes : List ℕ} {x₀ δ L : ℝ}
    {hδ : 0 < δ} {hL : 0 < L} {e : Sym2 (Point 2)}
    (he : e ∈ (blobCollectionGraph sizes x₀ δ L hδ hL).edges) : L ≤ edgeLen e := by
  rcases mem_edges_blobCollectionGraph.mp he with ⟨r, _, t, _, rfl⟩ | ⟨r, _, t, _, rfl⟩
  · rw [edgeLen_blobSlantedEdge]
    conv_lhs => rw [← Real.sqrt_sq hL.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  · rw [edgeLen_blobVerticalEdge x₀ δ hL.le]

/-- Every vertex of `blobCollectionGraph` has `x`-coordinate in
`[x₀, x₀ + (sizes.sum + sizes.length - 1) * δ]`. -/
theorem vertex_x_bounds_blobCollectionGraph {sizes : List ℕ} {x₀ δ L : ℝ}
    {hδ : 0 < δ} {hL : 0 < L} {v : Point 2}
    (hv : v ∈ (blobCollectionGraph sizes x₀ δ L hδ hL).vertices) :
    x₀ ≤ v 0 ∧ v 0 ≤ x₀ + ((sizes.sum + sizes.length - 1 : ℕ) : ℝ) * δ := by
  have hcol_bound : ∀ (r : ℕ) (hr : r < sizes.length) (t : ℕ) (_ : t < sizes[r]),
      blobOffset sizes r + t + 1 ≤ sizes.sum + sizes.length - 1 := by
    intro r hr t ht
    have hstep : blobOffset sizes r + sizes[r] + 1 ≤ blobOffset sizes sizes.length :=
      blobOffset_add_succ_le hr hr
    rw [blobOffset_length] at hstep
    omega
  rcases mem_vertices_blobCollectionGraph.mp hv with
    ⟨r, hr, t, ht, rfl⟩ | ⟨r, hr, t, ht, rfl⟩
  · have hb := hcol_bound r hr t ht
    simp only [blobU, pt2_apply_zero]
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · have : ((blobOffset sizes r + t : ℕ) : ℝ) ≤ ((sizes.sum + sizes.length - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show blobOffset sizes r + t ≤ sizes.sum + sizes.length - 1 by omega)
      nlinarith
  · have hb := hcol_bound r hr t ht
    simp only [blobL, pt2_apply_zero]
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · have : ((blobOffset sizes r + t + 1 : ℕ) : ℝ) ≤ ((sizes.sum + sizes.length - 1 : ℕ) : ℝ) := by
        exact_mod_cast hb
      nlinarith

/-- Unique blob index `blobOfVertex` of a vertex in `blobCollectionGraph`. -/
theorem blob_component_of_adj {sizes : List ℕ} {x₀ δ L : ℝ} {hδ : 0 < δ} {hL : 0 < L}
    {r₁ r₂ t₁ t₂ : ℕ} (hr₁ : r₁ < sizes.length) (ht₁ : t₁ < sizes[r₁])
    (hr₂ : r₂ < sizes.length) (ht₂ : t₂ < sizes[r₂]) :
    (s(blobU x₀ δ L sizes r₁ t₁, blobL x₀ δ sizes r₂ t₂) ∈
        (blobCollectionGraph sizes x₀ δ L hδ hL).edges → r₁ = r₂) ∧
    (s(blobU x₀ δ L sizes r₁ t₁, blobU x₀ δ L sizes r₂ t₂) ∉
        (blobCollectionGraph sizes x₀ δ L hδ hL).edges) ∧
    (s(blobL x₀ δ sizes r₁ t₁, blobL x₀ δ sizes r₂ t₂) ∉
        (blobCollectionGraph sizes x₀ δ L hδ hL).edges) := by
  refine ⟨?_, ?_, ?_⟩
  · intro he
    rcases mem_edges_blobCollectionGraph.mp he with
      ⟨r, hr, t, ht, hEq⟩ | ⟨r, hr, t, ht, hEq⟩
    · rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact (blobU_inj hδ hr₁ ht₁ hr ht h1).1.trans (blobL_inj hδ hr₂ ht₂ hr ht h2).1.symm
      · exact absurd h1 (blobU_ne_blobL hL.ne' sizes _ _ _ _)
    · rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact (blobU_inj hδ hr₁ ht₁ hr ht h1).1.trans
          (blobL_inj hδ hr₂ ht₂ hr (by omega) h2).1.symm
      · exact absurd h1 (blobU_ne_blobL hL.ne' sizes _ _ _ _)
  · intro he
    rcases mem_edges_blobCollectionGraph.mp he with
      ⟨r, _, t, _, hEq⟩ | ⟨r, _, t, _, hEq⟩ <;>
    · rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact blobU_ne_blobL hL.ne' sizes _ _ _ _ h2
      · exact blobU_ne_blobL hL.ne' sizes _ _ _ _ h1
  · intro he
    rcases mem_edges_blobCollectionGraph.mp he with
      ⟨r, _, t, _, hEq⟩ | ⟨r, _, t, _, hEq⟩ <;>
    · rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact blobU_ne_blobL hL.ne' sizes _ _ _ _ h1.symm
      · exact blobU_ne_blobL hL.ne' sizes _ _ _ _ h2.symm


end Papers.arxiv_2209_12869
