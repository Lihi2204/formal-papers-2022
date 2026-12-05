module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Michael Zheng, "Interval
   colorings of graphs—Coordinated and unstable no‐wait schedules", arXiv:2205.05947,
   https://arxiv.org/abs/2205.05947v1, DOI: https://doi.org/10.1002/jgt.23003. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.IntervalEdgeColoring.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Interval.Set.OrdConnected

import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Set.OrdConnectedLinear
import Mathlib.Tactic.FinCases

/-!
# Shared Definitions and Interval-Coloring Bridges for `arxiv-2205.05947`

Establishes the paper's `ℤ`-valued interval edge coloring predicate (`IsIntIntervalEdgeColoring`),
proves that on connected nonempty finite graphs local vertex intervals force a contiguous global
palette (`[1, t]` after shifting), bridges `ℤ`-interval colorings to the canonical `ℕ`-valued
`SimpleGraph.IsIntervalColorable` and `SimpleGraph.intervalColorableSet` (`S(G)`), defines
spectrum gaps (`IsSpectrumGap`, `gapsOfSizeAtLeast`) with non-vacuity checks, and extracts a proper
`k`-edge coloring of `⊤ : SimpleGraph (Fin k)` (`1 ≤ k`) from Vizing's theorem.

## Main declarations

- `Papers.arxiv_2205_05947.IsIntIntervalEdgeColoring` and API lemmas (`_def`, `_iff`,
  `.pullback_iso`, `.compRight_add`, `.compRight_sub_left`, `.abs_sub_le_degree_sub_one`).
- `Papers.arxiv_2205_05947.IsIntIntervalEdgeColoring.ordConnected_range_of_connected`,
  `exists_range_eq_Ico_of_connected`, `isIntIntervalColorable_iff_isIntervalColorable`,
  `mem_intervalColorableSet_iff_exists_int`.
- `Papers.arxiv_2205_05947.IsSpectrumGap`, `gapsOfSizeAtLeast`, `isSpectrumGap_iff_exists_Ioo`,
  `isSpectrumGap_iff_min_max`, `ncard_gapsOfSizeAtLeast_example`.
- `Papers.arxiv_2205_05947.exists_isProperEdgeColoring_top_fin`,
  `Papers.arxiv_2205_05947.intervalColorableSet_top_fin_two`,
  `Papers.arxiv_2205_05947.ncard_gapsOfSizeAtLeast_top_fin_two`.

## Source correspondence

Formalizes Section 1 definitions and observations from `arXiv:2205.05947`
(`Interval-thickness-2022-5-12.tex`, lines 88–126), including
`ℤ`-interval colorability (line 88), connected-graph contiguous global palettes (line 97), spectrum
`S(G)` (line 100), and spectrum gaps with the example `{2, 3, 6, 7}` (lines 117–118).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_05947

open SimpleGraph

/-! ### 1. `ℤ`-Valued Interval Edge Colorings and Connected-Graph Equivalence -/

section IntIntervalColoring

variable {V V' : Type*}

/-- A `ℤ`-valued edge labeling `C : G.EdgeLabeling ℤ` is an **interval edge coloring** if `C` is
proper and at every vertex `v`, the set of incident edge colors `C.incidentColorSet v` is a
contiguous interval of integers (`Set.OrdConnected`). -/
@[expose] def IsIntIntervalEdgeColoring (G : SimpleGraph V) (C : G.EdgeLabeling ℤ) : Prop :=
  G.IsProperEdgeColoring C ∧ ∀ v : V, Set.OrdConnected (C.incidentColorSet v)

/-- Definitional expansion of `IsIntIntervalEdgeColoring`. -/
lemma isIntIntervalEdgeColoring_def (G : SimpleGraph V) (C : G.EdgeLabeling ℤ) :
    IsIntIntervalEdgeColoring G C =
      (G.IsProperEdgeColoring C ∧ ∀ v : V, Set.OrdConnected (C.incidentColorSet v)) :=
  rfl

@[simp, grind =]
theorem isIntIntervalEdgeColoring_iff {G : SimpleGraph V} {C : G.EdgeLabeling ℤ} :
    IsIntIntervalEdgeColoring G C ↔
      G.IsProperEdgeColoring C ∧ ∀ v : V, Set.OrdConnected (C.incidentColorSet v) :=
  Iff.rfl

/-- Every `ℤ`-interval coloring is a proper edge coloring. -/
theorem IsIntIntervalEdgeColoring.isProperEdgeColoring {G : SimpleGraph V} {C : G.EdgeLabeling ℤ}
    (hC : IsIntIntervalEdgeColoring G C) : G.IsProperEdgeColoring C :=
  hC.1

/-- Under a `ℤ`-interval coloring, every vertex's incident color set is order-connected. -/
theorem IsIntIntervalEdgeColoring.ordConnected_incidentColorSet {G : SimpleGraph V}
    {C : G.EdgeLabeling ℤ} (hC : IsIntIntervalEdgeColoring G C) (v : V) :
    Set.OrdConnected (C.incidentColorSet v) :=
  hC.2 v

/-- Pulling back a `ℤ`-interval coloring along a graph isomorphism yields a `ℤ`-interval
coloring. -/
theorem IsIntIntervalEdgeColoring.pullback_iso {G : SimpleGraph V} {G' : SimpleGraph V'}
    {C : G.EdgeLabeling ℤ} (hC : IsIntIntervalEdgeColoring G C) (e : G' ≃g G) :
    IsIntIntervalEdgeColoring G' (C.pullback e.toHom) := by
  refine ⟨hC.isProperEdgeColoring.pullback_of_injective e.toHom e.injective, fun v ↦ ?_⟩
  have hinc : (C.pullback e.toHom).incidentColorSet v = C.incidentColorSet (e v) := by
    ext c
    simp only [EdgeLabeling.mem_incidentColorSet_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨e w, e.map_rel_iff.mpr hw, ?_⟩
      rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq, EdgeLabeling.pullback_apply]
      rfl
    · rintro ⟨w, hw, rfl⟩
      have hw' : G'.Adj v (e.symm w) := by
        rw [← e.map_rel_iff, e.apply_symm_apply]
        exact hw
      refine ⟨e.symm w, hw', ?_⟩
      rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq, EdgeLabeling.pullback_apply]
      congr 1; ext1
      change Sym2.map e.toHom s(v, e.symm w) = s(e v, w)
      simp
  rw [hinc]
  exact hC.ordConnected_incidentColorSet (e v)

/-- Shifting all colors of a `ℤ`-interval coloring by `+ p` preserves `IsIntIntervalEdgeColoring`.
-/
theorem IsIntIntervalEdgeColoring.compRight_add {G : SimpleGraph V} {C : G.EdgeLabeling ℤ}
    (hC : IsIntIntervalEdgeColoring G C) (p : ℤ) :
    IsIntIntervalEdgeColoring G (C.compRight (· + p)) := by
  refine ⟨hC.isProperEdgeColoring.compRight_of_injective (add_left_injective p), fun v ↦ ?_⟩
  rw [EdgeLabeling.incidentColorSet_compRight, Set.ordConnected_def]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
  dsimp only at hza hzb
  exact ⟨z - p, (hC.ordConnected_incidentColorSet v).out ha hb ⟨by omega, by omega⟩,
    by dsimp only; omega⟩

/-- Reflecting all colors of a `ℤ`-interval coloring via `c ↦ m - c` preserves
`IsIntIntervalEdgeColoring`. -/
theorem IsIntIntervalEdgeColoring.compRight_sub_left {G : SimpleGraph V} {C : G.EdgeLabeling ℤ}
    (hC : IsIntIntervalEdgeColoring G C) (m : ℤ) :
    IsIntIntervalEdgeColoring G (C.compRight (fun c ↦ m - c)) := by
  refine ⟨hC.isProperEdgeColoring.compRight_of_injective sub_right_injective, fun v ↦ ?_⟩
  rw [EdgeLabeling.incidentColorSet_compRight, Set.ordConnected_def]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
  dsimp only at hza hzb
  exact ⟨m - z, (hC.ordConnected_incidentColorSet v).out hb ha ⟨by omega, by omega⟩,
    by dsimp only; omega⟩

/-- Under a `ℤ`-interval coloring of a locally finite graph, the incident color set at any vertex
`v` is finite of cardinality `G.degree v`. -/
theorem IsIntIntervalEdgeColoring.finite_and_ncard_incidentColorSet {G : SimpleGraph V}
    [G.LocallyFinite] {C : G.EdgeLabeling ℤ} (hC : IsIntIntervalEdgeColoring G C) (v : V) :
    (C.incidentColorSet v).Finite ∧ (C.incidentColorSet v).ncard = G.degree v := by
  classical
  let f : G.neighborFinset v → ℤ := fun u ↦ C.get v u.1 ((G.mem_neighborFinset v u.1).mp u.2)
  have hset : C.incidentColorSet v = Set.range f := by
    ext c
    simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_range, Subtype.exists,
      mem_neighborFinset, f]
  have hinj : Function.Injective f := fun u₁ u₂ heq ↦ Subtype.ext <|
    isProperEdgeColoring_iff_forall_adj.mp hC.isProperEdgeColoring v u₁.1 u₂.1
      ((G.mem_neighborFinset v u₁.1).mp u₁.2) ((G.mem_neighborFinset v u₂.1).mp u₂.2) heq
  refine ⟨hset ▸ Set.finite_range f, ?_⟩
  rw [hset, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe,
    G.card_neighborFinset_eq_degree]

/-- Under a `ℤ`-interval coloring of a locally finite graph, any two colors in
`C.incidentColorSet v` have difference at most `G.degree v - 1` (in particular, adjacent edges at
`v` satisfy `|C(e₁) - C(e₂)| ≤ G.degree v - 1`). -/
theorem IsIntIntervalEdgeColoring.abs_sub_le_degree_sub_one {G : SimpleGraph V} [G.LocallyFinite]
    {C : G.EdgeLabeling ℤ} (hC : IsIntIntervalEdgeColoring G C) {v : V} {a b : ℤ}
    (ha : a ∈ C.incidentColorSet v) (hb : b ∈ C.incidentColorSet v) :
    |a - b| ≤ (G.degree v : ℤ) - 1 := by
  classical
  have hdeg : 1 ≤ G.degree v := by
    obtain ⟨w, hw, _⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp ha
    rw [← G.card_neighborFinset_eq_degree, Finset.one_le_card]
    exact ⟨w, (G.mem_neighborFinset v w).mpr hw⟩
  have ⟨hfin, hncard⟩ := hC.finite_and_ncard_incidentColorSet v
  suffices h : ∀ x y : ℤ, x ∈ C.incidentColorSet v → y ∈ C.incidentColorSet v → x ≤ y →
      y - x ≤ (G.degree v : ℤ) - 1 by
    rcases le_total a b with hab | hba
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact h a b ha hb hab
    · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      exact h b a hb ha hba
  intro x y hx hy hxy
  have hsub : Set.Icc x y ⊆ C.incidentColorSet v :=
    (hC.ordConnected_incidentColorSet v).out hx hy
  have hle : (Set.Icc x y).ncard ≤ (C.incidentColorSet v).ncard := Set.ncard_le_ncard hsub hfin
  rw [hncard] at hle
  have hIcc : (Set.Icc x y).ncard = (y + 1 - x).toNat := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
  rw [hIcc] at hle
  omega

/-- Key edge-distance bound: for two edges `{v, w₁}` and `{v, w₂}` incident to `v` under a
`ℤ`-interval coloring, `C.get v w₁ h₁ - C.get v w₂ h₂ ≤ G.degree v - 1`. -/
theorem IsIntIntervalEdgeColoring.sub_get_le_degree_sub_one {G : SimpleGraph V} [G.LocallyFinite]
    {C : G.EdgeLabeling ℤ} (hC : IsIntIntervalEdgeColoring G C) {v w₁ w₂ : V}
    (h₁ : G.Adj v w₁) (h₂ : G.Adj v w₂) :
    C.get v w₁ h₁ - C.get v w₂ h₂ ≤ (G.degree v : ℤ) - 1 :=
  (le_abs_self _).trans (hC.abs_sub_le_degree_sub_one
    (C.mem_incidentColorSet_of_adj h₁) (C.mem_incidentColorSet_of_adj h₂))

/-- Along any walk in `G`, all integers between the colors of edges incident to the endpoints lie
in `Set.range C` when `C` is a `ℤ`-interval coloring. -/
private lemma walk_uIcc_subset_range {G : SimpleGraph V} {C : G.EdgeLabeling ℤ}
    (hC : IsIntIntervalEdgeColoring G C) {u v : V} (p : G.Walk u v) :
    ∀ {u' v' : V} (h₁ : G.Adj u' u) (h₂ : G.Adj v v'),
      Set.uIcc (C.get u' u h₁) (C.get v v' h₂) ⊆ Set.range C := by
  induction p with
  | nil =>
    intro u' v' h₁ h₂
    have hsub : Set.uIcc (C.get _ u' h₁.symm) (C.get _ v' h₂) ⊆ C.incidentColorSet _ :=
      (hC.ordConnected_incidentColorSet _).uIcc_subset
        (C.mem_incidentColorSet_of_adj h₁.symm) (C.mem_incidentColorSet_of_adj h₂)
    rw [EdgeLabeling.get_comm] at hsub
    refine hsub.trans ?_
    rintro c hc
    obtain ⟨w, hw, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc
    exact ⟨⟨s(_, w), hw⟩, rfl⟩
  | @cons x y z hxy p' ih =>
    intro u' v' h₁ h₂
    have hhead : Set.uIcc (C.get u' x h₁) (C.get x y hxy) ⊆ Set.range C := by
      have hsub : Set.uIcc (C.get x u' h₁.symm) (C.get x y hxy) ⊆ C.incidentColorSet x :=
        (hC.ordConnected_incidentColorSet x).uIcc_subset
          (C.mem_incidentColorSet_of_adj h₁.symm) (C.mem_incidentColorSet_of_adj hxy)
      rw [EdgeLabeling.get_comm] at hsub
      refine hsub.trans ?_
      rintro c hc
      obtain ⟨w, hw, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc
      exact ⟨⟨s(x, w), hw⟩, rfl⟩
    have htail : Set.uIcc (C.get x y hxy) (C.get z v' h₂) ⊆ Set.range C := ih hxy h₂
    exact (Set.uIcc_subset_uIcc_union_uIcc).trans (Set.union_subset hhead htail)

/-- If `G` is connected, then the global color range `Set.range C` of any `ℤ`-interval coloring `C`
is a contiguous interval of integers (`Set.OrdConnected`). -/
theorem IsIntIntervalEdgeColoring.ordConnected_range_of_connected {G : SimpleGraph V}
    (hconn : G.Connected) {C : G.EdgeLabeling ℤ} (hC : IsIntIntervalEdgeColoring G C) :
    Set.OrdConnected (Set.range C) := by
  rw [Set.ordConnected_iff_uIcc_subset]
  rintro _ ⟨⟨e₁, he₁⟩, rfl⟩ _ ⟨⟨e₂, he₂⟩, rfl⟩
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  have h₁ : G.Adj u₁ v₁ := he₁
  have h₂ : G.Adj u₂ v₂ := he₂
  obtain ⟨p⟩ := hconn v₁ u₂
  have hsub := walk_uIcc_subset_range hC p h₁ h₂
  simpa only [EdgeLabeling.get_eq] using hsub

/-- On a connected nonempty finite simple graph `G ≠ ⊥`, every `ℤ`-interval edge coloring has
global range equal to `Set.Ico c₁ (c₁ + t)` for some `c₁ : ℤ` and `t : ℕ` with `0 < t`. -/
theorem IsIntIntervalEdgeColoring.exists_range_eq_Ico_of_connected [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hne : G ≠ ⊥) {C : G.EdgeLabeling ℤ}
    (hC : IsIntIntervalEdgeColoring G C) :
    ∃ (c₁ : ℤ) (t : ℕ), 0 < t ∧ Set.range C = Set.Ico c₁ (c₁ + t) := by
  let _ : Fintype V := Fintype.ofFinite V
  have hne_edge : G.edgeSet.Nonempty := edgeSet_nonempty.mpr hne
  obtain ⟨e₀, he₀⟩ := hne_edge
  have hne_range : (Set.range C).Nonempty := ⟨C ⟨e₀, he₀⟩, Set.mem_range_self _⟩
  have hfin_range : (Set.range C).Finite := Set.finite_range C
  let S : Finset ℤ := hfin_range.toFinset
  have hS_ne : S.Nonempty := hfin_range.toFinset_nonempty.mpr hne_range
  let c₁ : ℤ := S.min' hS_ne
  let c₂ : ℤ := S.max' hS_ne
  have hc₁_mem : c₁ ∈ Set.range C := hfin_range.mem_toFinset.mp (S.min'_mem hS_ne)
  have hc₂_mem : c₂ ∈ Set.range C := hfin_range.mem_toFinset.mp (S.max'_mem hS_ne)
  have hle : c₁ ≤ c₂ := S.min'_le c₂ (S.max'_mem hS_ne)
  have hord := hC.ordConnected_range_of_connected hconn
  have hIcc : Set.range C = Set.Icc c₁ c₂ := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (hord.out hc₁_mem hc₂_mem)
    have hxS : x ∈ S := hfin_range.mem_toFinset.mpr hx
    exact ⟨S.min'_le x hxS, S.le_max' x hxS⟩
  let t : ℕ := (c₂ - c₁ + 1).toNat
  refine ⟨c₁, t, by omega, ?_⟩
  rw [hIcc]
  ext x
  simp only [Set.mem_Icc, Set.mem_Ico]
  omega

/-- Every `ℕ`-valued interval `t`-coloring induces a `ℤ`-interval coloring via `Int.ofNat`. -/
theorem isIntIntervalEdgeColoring_of_isIntervalEdgeColoring {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) :
    IsIntIntervalEdgeColoring G (C.compRight Int.ofNat) := by
  refine ⟨hC.isProperEdgeColoring.compRight_of_injective Nat.cast_injective, fun v ↦ ?_⟩
  rw [EdgeLabeling.incidentColorSet_compRight, Set.ordConnected_def]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
  change (a : ℤ) ≤ z at hza
  change z ≤ (b : ℤ) at hzb
  refine ⟨z.toNat, (hC.ordConnected_incidentColorSet v).out ha hb ⟨by omega, by omega⟩, ?_⟩
  change ((z.toNat : ℕ) : ℤ) = z
  omega

private lemma isIntervalEdgeColoring_toNat_of_range_Ico {G : SimpleGraph V} {C : G.EdgeLabeling ℤ}
    (hC : IsIntIntervalEdgeColoring G C) {c₁ : ℤ} {t : ℕ}
    (hrange : Set.range C = Set.Ico c₁ (c₁ + t)) :
    G.IsIntervalEdgeColoring t (C.compRight fun c ↦ (c - c₁ + 1).toNat) := by
  let f : ℤ → ℕ := fun c ↦ (c - c₁ + 1).toNat
  refine ⟨?_, ⟨1, ?_⟩, ?_⟩
  · intro e₁ e₂ hadj heq
    have h1 : c₁ ≤ C e₁ := (hrange ▸ Set.mem_range_self e₁).1
    have h2 : c₁ ≤ C e₂ := (hrange ▸ Set.mem_range_self e₂).1
    have he : C e₁ = C e₂ := by simp only [EdgeLabeling.compRight_apply] at heq; omega
    exact hC.isProperEdgeColoring hadj he
  · ext y
    simp only [Set.mem_Ico]
    constructor
    · rintro ⟨e, rfl⟩
      have he := hrange ▸ Set.mem_range_self e
      rw [Set.mem_Ico] at he
      simp only [EdgeLabeling.compRight_apply]
      omega
    · rintro ⟨hy1, hy2⟩
      have hmem : c₁ + (y : ℤ) - 1 ∈ Set.range C := by
        rw [hrange, Set.mem_Ico]; omega
      obtain ⟨e, he⟩ := hmem
      refine ⟨e, ?_⟩
      simp only [EdgeLabeling.compRight_apply, he]
      omega
  · intro v
    rw [EdgeLabeling.incidentColorSet_compRight, Set.ordConnected_def]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
    obtain ⟨u₁, hu₁, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp ha
    obtain ⟨u₂, hu₂, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hb
    have ha_lo : c₁ ≤ C.get v u₁ hu₁ := by
      rw [EdgeLabeling.get_eq]
      exact (hrange ▸ Set.mem_range_self (⟨s(v, u₁), hu₁⟩ : G.edgeSet)).1
    have hb_lo : c₁ ≤ C.get v u₂ hu₂ := by
      rw [EdgeLabeling.get_eq]
      exact (hrange ▸ Set.mem_range_self (⟨s(v, u₂), hu₂⟩ : G.edgeSet)).1
    dsimp only [f] at hza hzb
    refine ⟨c₁ + (z : ℤ) - 1, ?_, by dsimp only [f]; omega⟩
    exact (hC.ordConnected_incidentColorSet v).out
      (C.mem_incidentColorSet_of_adj hu₁) (C.mem_incidentColorSet_of_adj hu₂)
      ⟨by omega, by omega⟩

/-- For any connected nonempty finite simple graph `G ≠ ⊥`, `ℤ`-interval colorability coincides
with canonical `ℕ`-valued `SimpleGraph.IsIntervalColorable`. -/
theorem isIntIntervalColorable_iff_isIntervalColorable [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hne : G ≠ ⊥) :
    (∃ C : G.EdgeLabeling ℤ, IsIntIntervalEdgeColoring G C) ↔ G.IsIntervalColorable := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨c₁, t, ht, hrange⟩ := hC.exists_range_eq_Ico_of_connected hconn hne
    exact ⟨t, ht, _, isIntervalEdgeColoring_toNat_of_range_Ico hC hrange⟩
  · rintro ⟨_, _, C, hC⟩
    exact ⟨C.compRight Int.ofNat, isIntIntervalEdgeColoring_of_isIntervalEdgeColoring hC⟩

/-- For any connected finite simple graph `G`, `t` belongs to `G.intervalColorableSet` (`S(G)`)
if and only if `0 < t` and `G` admits a `ℤ`-interval coloring using `t` distinct colors. -/
theorem mem_intervalColorableSet_iff_exists_int [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {t : ℕ} :
    t ∈ G.intervalColorableSet ↔
      0 < t ∧ ∃ C : G.EdgeLabeling ℤ, IsIntIntervalEdgeColoring G C ∧ (Set.range C).ncard = t := by
  constructor
  · rintro ⟨ht, C, hC⟩
    refine ⟨ht, C.compRight Int.ofNat, isIntIntervalEdgeColoring_of_isIntervalEdgeColoring hC, ?_⟩
    obtain ⟨c₁, hc₁⟩ := hC.exists_range_eq_Ico
    have hrg : Set.range (C.compRight Int.ofNat) = Int.ofNat '' Set.Ico c₁ (c₁ + t) := by
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨e, rfl⟩
        exact ⟨C e, hc₁ ▸ Set.mem_range_self e, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        rw [← hc₁] at hn
        obtain ⟨e, he⟩ := hn
        exact ⟨e, by simp [he]⟩
    rw [hrg, Set.ncard_image_of_injective _ (fun _ _ h ↦ Int.ofNat.inj h),
      ← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]
    omega
  · rintro ⟨ht, C, hC, hcard⟩
    have hne : G ≠ ⊥ := by
      intro hbot
      subst hbot
      have hsub : Set.range C = ∅ := by
        ext z; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨e, he⟩, _⟩; simp at he
      rw [hsub, Set.ncard_empty] at hcard
      omega
    obtain ⟨c₁, s, _, hrange⟩ := hC.exists_range_eq_Ico_of_connected hconn hne
    have hseq : s = t := by
      rw [hrange] at hcard
      have hcard_s : (Set.Ico c₁ (c₁ + (s : ℤ))).ncard = s := by
        rw [← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico]; omega
      omega
    subst hseq
    exact ⟨ht, _, isIntervalEdgeColoring_toNat_of_range_Ico hC hrange⟩

end IntIntervalColoring

/-! ### 2. Spectrum Gaps -/

section SpectrumGaps

/-- A set `X : Set ℕ` is a **gap** of `S : Set ℕ` if `X` is a maximal nonempty set of consecutive
integers disjoint from `S` and bounded strictly between two elements of `S` (`min S < min X` and
`max X < max S` when `S` is finite and nonempty). -/
@[expose] def IsSpectrumGap (S X : Set ℕ) : Prop :=
  X.Nonempty ∧ Set.OrdConnected X ∧ Disjoint X S ∧
    (∃ s₁ ∈ S, ∀ x ∈ X, s₁ < x) ∧ (∃ s₂ ∈ S, ∀ x ∈ X, x < s₂) ∧
    ∀ Y : Set ℕ, Y.Nonempty → Set.OrdConnected Y → Disjoint Y S → X ⊆ Y → Y = X

/-- Definitional expansion of `IsSpectrumGap`. -/
lemma isSpectrumGap_def (S X : Set ℕ) :
    IsSpectrumGap S X =
      (X.Nonempty ∧ Set.OrdConnected X ∧ Disjoint X S ∧
        (∃ s₁ ∈ S, ∀ x ∈ X, s₁ < x) ∧ (∃ s₂ ∈ S, ∀ x ∈ X, x < s₂) ∧
        ∀ Y : Set ℕ, Y.Nonempty → Set.OrdConnected Y → Disjoint Y S → X ⊆ Y → Y = X) :=
  rfl

/-- Characterization of a spectrum gap `IsSpectrumGap S X` as an open interval `Set.Ioo a b`
with endpoints `a, b ∈ S` (`a + 2 ≤ b`) and `Disjoint (Set.Ioo a b) S`. -/
theorem isSpectrumGap_iff_exists_Ioo {S X : Set ℕ} :
    IsSpectrumGap S X ↔
      ∃ a b : ℕ, a + 2 ≤ b ∧ a ∈ S ∧ b ∈ S ∧ X = Set.Ioo a b ∧ Disjoint (Set.Ioo a b) S := by
  constructor
  · rintro ⟨hXne, hXord, hXdisj, ⟨s₁, hs₁, hlt₁⟩, ⟨s₂, hs₂, hlt₂⟩, hmax⟩
    have hX_sub : X ⊆ Set.Icc s₁ s₂ := fun x hx ↦ ⟨(hlt₁ x hx).le, (hlt₂ x hx).le⟩
    have hX_fin : X.Finite := (Set.finite_Icc s₁ s₂).subset hX_sub
    have hX_eq : X = Set.Icc (sInf X) (sSup X) :=
      (hXne.ordConnected_iff_of_bdd (OrderBot.bddBelow X) hX_fin.bddAbove).mp hXord
    have hm_mem : sInf X ∈ X := Nat.sInf_mem hXne
    have hM_mem : sSup X ∈ X := Nat.sSup_mem hXne hX_fin.bddAbove
    have hm_pos : 0 < sInf X := lt_of_le_of_lt (Nat.zero_le s₁) (hlt₁ _ hm_mem)
    have hm_le_M : sInf X ≤ sSup X := le_csSup hX_fin.bddAbove hm_mem
    let a : ℕ := sInf X - 1
    let b : ℕ := sSup X + 1
    have ha_lt_inf : a < sInf X := by dsimp [a]; omega
    have hsup_lt_b : sSup X < b := by dsimp [b]; omega
    have ha_mem : a ∈ S := by
      by_contra ha_not
      let Y := Set.Icc a (sSup X)
      have hXY : X ⊆ Y := by
        rw [hX_eq]; intro z hz
        have hz' : sInf X ≤ z ∧ z ≤ sSup X := hz
        dsimp [Y, a]; exact ⟨by omega, hz'.2⟩
      have hY_disj : Disjoint Y S := by
        rw [Set.disjoint_left]
        intro z hz hzS
        by_cases hza : z = a
        · exact ha_not (hza ▸ hzS)
        · have hz_mem : a ≤ z ∧ z ≤ sSup X := hz
          have hzX : z ∈ X := by rw [hX_eq]; exact ⟨by omega, hz_mem.2⟩
          exact Set.disjoint_left.mp hXdisj hzX hzS
      have hY_ne : Y.Nonempty := ⟨sSup X, by change sInf X - 1 ≤ sSup X ∧ sSup X ≤ sSup X; omega⟩
      have hY_eq := hmax Y hY_ne Set.ordConnected_Icc hY_disj hXY
      have : a ∈ X := by rw [← hY_eq]; exact ⟨le_rfl, by omega⟩
      rw [hX_eq] at this; exact absurd this.1 (by omega)
    have hb_mem : b ∈ S := by
      by_contra hb_not
      let Y := Set.Icc (sInf X) b
      have hXY : X ⊆ Y := by
        rw [hX_eq]; intro z hz
        have hz' : sInf X ≤ z ∧ z ≤ sSup X := hz
        dsimp [Y, b]; exact ⟨hz'.1, by omega⟩
      have hY_disj : Disjoint Y S := by
        rw [Set.disjoint_left]
        intro z hz hzS
        by_cases hzb : z = b
        · exact hb_not (hzb ▸ hzS)
        · have hz_mem : sInf X ≤ z ∧ z ≤ b := hz
          have hzX : z ∈ X := by rw [hX_eq]; exact ⟨hz_mem.1, by omega⟩
          exact Set.disjoint_left.mp hXdisj hzX hzS
      have hY_ne : Y.Nonempty := ⟨sInf X, le_rfl, by omega⟩
      have hY_eq := hmax Y hY_ne Set.ordConnected_Icc hY_disj hXY
      have : b ∈ X := by rw [← hY_eq]; exact ⟨by omega, le_rfl⟩
      rw [hX_eq] at this; exact absurd this.2 (by omega)
    have hX_Ioo : X = Set.Ioo a b := by
      rw [hX_eq]; ext z; simp only [Set.mem_Icc, Set.mem_Ioo, a, b]; omega
    exact ⟨a, b, by omega, ha_mem, hb_mem, hX_Ioo, hX_Ioo ▸ hXdisj⟩
  · rintro ⟨a, b, hab, ha, hb, rfl, hdisj⟩
    refine ⟨⟨a + 1, by omega, by omega⟩, Set.ordConnected_Ioo, hdisj,
      ⟨a, ha, fun x hx ↦ hx.1⟩, ⟨b, hb, fun x hx ↦ hx.2⟩, fun Y hYne hYord hYdisj hXY ↦ ?_⟩
    refine Set.Subset.antisymm (fun y hy ↦ ?_) hXY
    have ha1_Y : a + 1 ∈ Y := hXY ⟨by omega, by omega⟩
    have ha_lt : a < y := by
      by_contra! hle
      have ha_mem_Y : a ∈ Y := (hYord.out hy ha1_Y) ⟨hle, by omega⟩
      exact Set.disjoint_left.mp hYdisj ha_mem_Y ha
    have hb_gt : y < b := by
      by_contra! hle
      have hb_mem_Y : b ∈ Y := (hYord.out ha1_Y hy) ⟨by omega, hle⟩
      exact Set.disjoint_left.mp hYdisj hb_mem_Y hb
    exact ⟨ha_lt, hb_gt⟩

/-- On a nonempty bounded-above set `S : Set ℕ`, any bounded-above set `X : Set ℕ` satisfies
`IsSpectrumGap S X` if and only if it is a maximal nonempty `OrdConnected` set disjoint from `S`
with `sInf S < sInf X` and `sSup X < sSup S`. -/
theorem isSpectrumGap_iff_min_max {S X : Set ℕ} (hSne : S.Nonempty) (hSbdd : BddAbove S)
    (hXbdd : BddAbove X) :
    IsSpectrumGap S X ↔
      X.Nonempty ∧ Set.OrdConnected X ∧ Disjoint X S ∧
        sInf S < sInf X ∧ sSup X < sSup S ∧
        ∀ Y : Set ℕ, Y.Nonempty → Set.OrdConnected Y → Disjoint Y S → X ⊆ Y → Y = X := by
  constructor
  · intro h
    obtain ⟨a, b, hab, ha, hb, rfl, hdisj⟩ := isSpectrumGap_iff_exists_Ioo.mp h
    have hinf_le : sInf S ≤ a := Nat.sInf_le ha
    have hle_sup : b ≤ sSup S := le_csSup hSbdd hb
    have hIoo_ne : (Set.Ioo a b).Nonempty := ⟨a + 1, by omega, by omega⟩
    have ha_lt_inf : a < sInf (Set.Ioo a b) := (Nat.sInf_mem hIoo_ne).1
    have hsup_lt_b : sSup (Set.Ioo a b) < b :=
      (Nat.sSup_mem hIoo_ne ⟨b, fun x hx ↦ hx.2.le⟩).2
    exact ⟨hIoo_ne, h.2.1, hdisj, lt_of_le_of_lt hinf_le ha_lt_inf,
      lt_of_lt_of_le hsup_lt_b hle_sup, h.2.2.2.2.2⟩
  · rintro ⟨hXne, hXord, hXdisj, hmin, hmax_s, hmax⟩
    refine ⟨hXne, hXord, hXdisj, ⟨sInf S, Nat.sInf_mem hSne, fun x hx ↦ ?_⟩,
      ⟨sSup S, Nat.sSup_mem hSne hSbdd, fun x hx ↦ ?_⟩, hmax⟩
    · exact lt_of_lt_of_le hmin (Nat.sInf_le hx)
    · exact lt_of_le_of_lt (le_csSup hXbdd hx) hmax_s

/-- The set of spectrum gaps `X` of `S : Set ℕ` having cardinality at least `d`. -/
@[expose] def gapsOfSizeAtLeast (S : Set ℕ) (d : ℕ) : Set (Set ℕ) :=
  {X : Set ℕ | IsSpectrumGap S X ∧ d ≤ X.ncard}

/-- Definitional expansion of `gapsOfSizeAtLeast`. -/
lemma gapsOfSizeAtLeast_def (S : Set ℕ) (d : ℕ) :
    gapsOfSizeAtLeast S d = {X : Set ℕ | IsSpectrumGap S X ∧ d ≤ X.ncard} :=
  rfl

@[simp, grind =]
theorem mem_gapsOfSizeAtLeast_iff {S : Set ℕ} {d : ℕ} {X : Set ℕ} :
    X ∈ gapsOfSizeAtLeast S d ↔ IsSpectrumGap S X ∧ d ≤ X.ncard :=
  Iff.rfl

/-- Example from Section 1 of `arXiv:2205.05947`: the set `{2, 3, 6, 7}` has the unique gap
`{4, 5}` of size `2` (and hence `1` gap of size at least `2`). -/
theorem gapsOfSizeAtLeast_example_eq :
    gapsOfSizeAtLeast ({2, 3, 6, 7} : Set ℕ) 2 = {({4, 5} : Set ℕ)} := by
  ext X
  simp only [mem_gapsOfSizeAtLeast_iff, isSpectrumGap_iff_exists_Ioo, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨a, b, hab, ha, hb, rfl, hdisj⟩, hcard⟩
    have ha_cases : a = 2 ∨ a = 3 ∨ a = 6 ∨ a = 7 := by simpa using ha
    have hb_cases : b = 2 ∨ b = 3 ∨ b = 6 ∨ b = 7 := by simpa using hb
    have hnot3 : 3 ∉ Set.Ioo a b := fun h ↦ Set.disjoint_left.mp hdisj h (by simp)
    have hnot6 : 6 ∉ Set.Ioo a b := fun h ↦ Set.disjoint_left.mp hdisj h (by simp)
    rw [Set.mem_Ioo] at hnot3 hnot6
    rcases ha_cases with rfl | rfl | rfl | rfl <;>
      rcases hb_cases with rfl | rfl | rfl | rfl <;> try omega
    ext n; simp only [Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  · rintro rfl
    refine ⟨⟨3, 6, by omega, by simp, by simp, ?_, ?_⟩, ?_⟩
    · ext n; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ioo]; omega
    · rw [Set.disjoint_left]
      intro x hx hxS
      rw [Set.mem_Ioo] at hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxS
      omega
    · have h45 : ({4, 5} : Set ℕ) = (({4, 5} : Finset ℕ) : Set ℕ) := by simp
      rw [h45, Set.ncard_coe_finset]
      decide

/-- The count of gaps of size at least `2` in `{2, 3, 6, 7}` equals `1`. -/
theorem ncard_gapsOfSizeAtLeast_example :
    (gapsOfSizeAtLeast ({2, 3, 6, 7} : Set ℕ) 2).ncard = 1 := by
  rw [gapsOfSizeAtLeast_example_eq, Set.ncard_singleton]

end SpectrumGaps

/-! ### 3. Complete-Graph Proper Edge Colorings and the `k = 0` Spectrum Base Case -/

section CompleteGraphs

/-- By Vizing's theorem, for every `k ≥ 1`, the complete graph `⊤ : SimpleGraph (Fin k)` admits
a proper edge coloring with `k` colors. -/
theorem exists_isProperEdgeColoring_top_fin {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : (⊤ : SimpleGraph (Fin k)).EdgeLabeling (Fin k),
      (⊤ : SimpleGraph (Fin k)).IsProperEdgeColoring c := by
  have hdeg : ∀ v : Fin k, (⊤ : SimpleGraph (Fin k)).degree v ≤ k - 1 := fun v ↦ by
    have hlt := (⊤ : SimpleGraph (Fin k)).degree_lt_card_verts v
    rw [Fintype.card_fin] at hlt
    omega
  have hcol :=
    colorable_lineGraph_add_one_of_forall_degree_le (⊤ : SimpleGraph (Fin k)) (k - 1) hdeg
  rw [Nat.sub_add_cancel hk] at hcol
  exact colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hcol

/-- The interval spectrum of `K₂` (`⊤ : SimpleGraph (Fin 2)`) is `{1}`. -/
theorem intervalColorableSet_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).intervalColorableSet = {1} := by
  ext t
  constructor
  · intro ht
    have h1 : 1 ≤ t := ht.1
    obtain ⟨_, C, hC⟩ := ht
    have hle : t ≤ (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard := hC.le_ncard_edgeSet
    have hed : (⊤ : SimpleGraph (Fin 2)).edgeSet = {s(0, 1)} := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeSet, top_adj, Set.mem_singleton_iff]
      fin_cases a <;> fin_cases b <;> decide
    rw [hed, Set.ncard_singleton] at hle
    exact Set.mem_singleton_iff.mpr (by omega)
  · intro ht
    rw [Set.mem_singleton_iff.mp ht, ← minIntervalColors_top_fin_two]
    exact isIntervalColorable_top_fin_two.minIntervalColors_mem

/-- The spectrum of `K₂` has `0` gaps of size at least `d` for any `d : ℕ`. -/
theorem ncard_gapsOfSizeAtLeast_top_fin_two (d : ℕ) :
    (gapsOfSizeAtLeast (⊤ : SimpleGraph (Fin 2)).intervalColorableSet d).ncard = 0 := by
  have hemp : gapsOfSizeAtLeast (⊤ : SimpleGraph (Fin 2)).intervalColorableSet d = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro X ⟨hgap, _⟩
    rw [intervalColorableSet_top_fin_two, isSpectrumGap_iff_exists_Ioo] at hgap
    obtain ⟨a, b, hab, ha, hb, _, _⟩ := hgap
    simp only [Set.mem_singleton_iff] at ha hb
    omega
  rw [hemp, Set.ncard_empty]

end CompleteGraphs

end Papers.arxiv_2205_05947
