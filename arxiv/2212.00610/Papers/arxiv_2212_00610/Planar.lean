module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Hudson LaFayette, "The
   $t$-Tone Chromatic Number of Classes of Sparse Graphs", arXiv:2212.00610v1,
   https://arxiv.org/abs/2212.00610. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic
public import PaperLib.Combinatorics.SimpleGraph.TToneColoring
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import PaperLib.Combinatorics.RibbonGraph.RotationMap.PlanarLightVertices
import PaperLib.Combinatorics.SimpleGraph.Outerplanar.LightEdges
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import Mathlib.Tactic

/-!
# $2$-Tone Coloring Bounds for General, Planar, and Outerplanar Graphs

Formalizes the second-neighborhood partial coloring extension lemma, the greedy maximum-degree
upper bound for general graphs, edge-contraction pullback and degree preservation helpers, and the
square-root $2$-tone chromatic number upper bounds for planar and outerplanar graphs, using only
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_00610.secondNeighborFinset`: finset of vertices at distance `2` from a
  given vertex, together with its equivalence to `G.edist v w = 2`.
* `Papers.arxiv_2212_00610.extend_partial_two_tone_of_colored_bounds` and
  `Papers.arxiv_2212_00610.lemma3_1_extend_partial_two_tone`: extending a partial $2$-tone
  $k$-coloring to an uncolored vertex using first- and second-neighborhood bounds.
* `Papers.arxiv_2212_00610.lemma2_5_two_tone_delta_bound`: greedy upper bound
  `τ₂(G) ≤ ⌈(2 + √2) * Δ(G)⌉₊` for graphs with `1 ≤ Δ(G)`.
* `Papers.arxiv_2212_00610.isPartialTToneColoring_pullback_contractEdge`,
  `Papers.arxiv_2212_00610.maxDegree_contractEdge_le`, and
  `Papers.arxiv_2212_00610.isTopologicallyPlanar_contractEdge`: edge-contraction pullback,
  maximum-degree preservation, and topological planarity preservation.
* `Papers.arxiv_2212_00610.thm3_2_planar` and `Papers.arxiv_2212_00610.thm3_2_planar_bound_le`:
  $2$-tone chromatic number upper bounds for finite topologically planar graphs.
* `Papers.arxiv_2212_00610.thm3_3_outerplanar` and
  `Papers.arxiv_2212_00610.thm3_3_outerplanar_bound_le`: $2$-tone chromatic number upper bounds
  for finite outerplanar graphs.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00610v1`):
- Section 2, Lemma 2.5 (`\label{lem: 2-tone constant Delta bound}`, lines 222–228):
  `lemma2_5_two_tone_delta_bound`.
- Section 3, Lemma 3.1 (`\label{lem: 2-tone coloring via 1st and 2nd neighborhoods}`,
  lines 367–444): `lemma3_1_extend_partial_two_tone`.
- Section 3, Theorem 3.2 (`\label{thm:planar}`, lines 454–496): `thm3_2_planar` and
  `thm3_2_planar_bound_le`.
- Section 3, Theorem 3.3 (`\label{thm:outerplanar}`, lines 521–547): `thm3_3_outerplanar` and
  `thm3_3_outerplanar_bound_le`.

## Formalization Notes

At `Δ(G) = 0` on nonempty edgeless graphs (`τ₂(G) = 2`), the bound `⌈(2 + √2) * Δ(G)⌉₊` evaluates
to `0 < 2`, and the chained floor inequalities `⌊√(4Δ + 50.25) + 31.1⌋₊ ≤ ⌊√(4Δ) + 36.5⌋₊`
(`38 > 36`) and `⌊√(2Δ + 4.25) + 5.5⌋₊ ≤ ⌊√(2Δ) + 6.6⌋₊` (`7 > 6`) require `1 ≤ Δ`; the chromatic
bounds on `τ₂(G)` in Theorems 3.2 and 3.3 still hold unconditionally for `Δ(G) = 0`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2212_00610

open SimpleGraph

/-! ### 1. Second Neighborhood Finset -/

section SecondNeighborhood

variable {V : Type*}

/-- The finset of vertices at distance exactly `2` from `v` in a finite simple graph `G`,
defined computably as vertices `w ≠ v` non-adjacent to `v` that share a common neighbor with `v`. -/
def secondNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : Finset V :=
  Finset.univ.filter fun w ↦ w ≠ v ∧ ¬ G.Adj v w ∧ ∃ u : V, G.Adj v u ∧ G.Adj u w

/-- Definitional expansion of `secondNeighborFinset`. -/
theorem secondNeighborFinset_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    secondNeighborFinset G v =
      Finset.univ.filter fun w ↦ w ≠ v ∧ ¬ G.Adj v w ∧ ∃ u : V, G.Adj v u ∧ G.Adj u w := by
  rfl

/-- Membership characterization of `secondNeighborFinset`. -/
@[simp]
theorem mem_secondNeighborFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v w : V} :
    w ∈ secondNeighborFinset G v ↔ w ≠ v ∧ ¬ G.Adj v w ∧ ∃ u : V, G.Adj v u ∧ G.Adj u w := by
  simp [secondNeighborFinset_def]

/-- A vertex `w` lies in `secondNeighborFinset G v` if and only if `G.edist v w = 2`. -/
theorem mem_secondNeighborFinset_iff_edist_eq_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} :
    w ∈ secondNeighborFinset G v ↔ G.edist v w = 2 := by
  rw [mem_secondNeighborFinset]
  constructor
  · rintro ⟨hwv, hnotadj, u, hvu, huw⟩
    have hle : G.edist v w ≤ 2 := by
      simpa using G.edist_le (Walk.cons hvu (Walk.cons huw Walk.nil))
    have hne0 : G.edist v w ≠ 0 := fun h0 ↦ hwv (SimpleGraph.edist_eq_zero_iff.mp h0).symm
    have hne1 : G.edist v w ≠ 1 := fun h1 ↦ hnotadj (SimpleGraph.edist_eq_one_iff_adj.mp h1)
    rcases lt_or_eq_of_le hle with hlt | heq
    · cases hval : G.edist v w with
      | top => simp [hval] at hlt
      | coe n =>
        rw [hval] at hlt hne0 hne1
        have hn : n < 2 := by exact_mod_cast hlt
        have hn0 : n ≠ 0 := fun h ↦ hne0 (by simp [h])
        have hn1 : n ≠ 1 := fun h ↦ hne1 (by simp [h])
        omega
    · exact heq
  · intro hed
    refine ⟨fun hEq ↦ by subst hEq; simp at hed,
      fun hadj ↦ by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj] at hed; norm_num at hed, ?_⟩
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top (by rw [hed]; simp)
    rw [hed] at hp
    have hlen : p.length = 2 := by exact_mod_cast hp
    cases p with
    | nil => simp at hlen
    | @cons _ u _ hvu p₁ =>
      cases p₁ with
      | nil => simp at hlen
      | @cons _ w' _ huw' p₂ =>
        cases p₂ with
        | nil => exact ⟨u, hvu, huw'⟩
        | cons _ _ => simp at hlen

private lemma card_secondNeighborFinset_le_sum [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #(secondNeighborFinset G v) ≤ ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := by
  have hsub : secondNeighborFinset G v ⊆
      (G.neighborFinset v).biUnion fun u ↦ (G.neighborFinset u).erase v := by
    intro w hw
    rcases mem_secondNeighborFinset.mp hw with ⟨hwv, _, u, hvu, huw⟩
    exact Finset.mem_biUnion.mpr ⟨u, (G.mem_neighborFinset v u).mpr hvu,
      Finset.mem_erase.mpr ⟨hwv, (G.mem_neighborFinset u w).mpr huw⟩⟩
  calc
    #(secondNeighborFinset G v)
      ≤ #((G.neighborFinset v).biUnion fun u ↦ (G.neighborFinset u).erase v) :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ G.neighborFinset v, #((G.neighborFinset u).erase v) := Finset.card_biUnion_le
    _ = ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hvu : v ∈ G.neighborFinset u :=
          (G.mem_neighborFinset u v).mpr ((G.mem_neighborFinset v u).mp hu).symm
        rw [Finset.card_erase_of_mem hvu, G.card_neighborFinset_eq_degree]

end SecondNeighborhood

/-! ### 2. Partial $2$-Tone Coloring Extension and Greedy Bound -/

section GreedyExtension

variable {V : Type*}

private lemma card_inter_lt_two_of_ne {C : Type*} [DecidableEq C] {S T : Finset C}
    (hS : S.card = 2) (hT : T.card = 2) (hne : S ≠ T) :
    (S ∩ T).card < 2 := by
  by_contra hge
  push Not at hge
  have hST : S ∩ T = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have hTS : S ∩ T = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hne (hST.symm.trans hTS)

/-- Extending a partial $2$-tone $k$-coloring to an uncolored vertex `v` whenever the number of
colored second neighbors of `v` is strictly less than `(k - 2 * c₁).choose 2`, where `c₁` is the
number of colored neighbors of `v`. -/
theorem extend_partial_two_tone_of_colored_bounds [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {φ : V → Finset (Fin k)}
    (hφ : G.IsPartialTToneColoring 2 φ) {v : V} (hv : φ v = ∅)
    (hcard :
      #((secondNeighborFinset G v).filter fun w ↦ φ w ≠ ∅) <
        (k - 2 * #((G.neighborFinset v).filter fun u ↦ φ u ≠ ∅)).choose 2) :
    ∃ S : Finset (Fin k), S.card = 2 ∧ G.IsPartialTToneColoring 2 (Function.update φ v S) := by
  have hφ' := isPartialTToneColoring_iff.mp hφ
  let N₁ := (G.neighborFinset v).filter fun u ↦ φ u ≠ ∅
  let N₂ := (secondNeighborFinset G v).filter fun w ↦ φ w ≠ ∅
  let F : Finset (Fin k) := N₁.biUnion φ
  let A : Finset (Fin k) := Finset.univ \ F
  let B : Finset (Finset (Fin k)) := N₂.image φ
  have hF_card : F.card ≤ 2 * N₁.card := by
    calc
      F.card ≤ ∑ u ∈ N₁, (φ u).card := Finset.card_biUnion_le
      _ = ∑ _u ∈ N₁, 2 := Finset.sum_congr rfl fun u hu ↦
            (hφ'.1 u).resolve_right (Finset.mem_filter.mp hu).2
      _ = 2 * N₁.card := by simp [mul_comm]
  have hA_card : k - 2 * N₁.card ≤ A.card := by
    have hcardA : A.card = k - F.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ, Fintype.card_fin]
    omega
  have hB_lt : B.card < (A.powersetCard 2).card := by
    calc
      B.card ≤ N₂.card := Finset.card_image_le
      _ < (k - 2 * N₁.card).choose 2 := hcard
      _ ≤ A.card.choose 2 := Nat.choose_le_choose 2 hA_card
      _ = (A.powersetCard 2).card := (Finset.card_powersetCard 2 A).symm
  obtain ⟨S, hSA, hSB⟩ := Finset.exists_mem_notMem_of_card_lt_card hB_lt
  rcases Finset.mem_powersetCard.mp hSA with ⟨hS_sub, hS_card⟩
  refine ⟨S, hS_card, isPartialTToneColoring_iff.mpr ⟨?_, ?_⟩⟩
  · intro u
    by_cases huv : u = v
    · subst huv; left; simpa using hS_card
    · simp only [Function.update_of_ne huv]; exact hφ'.1 u
  · have haux : ∀ w : V, w ≠ v → ((S ∩ φ w).card : ℕ∞) < G.edist v w := by
      intro w hwv
      by_cases hφw : φ w = ∅
      · rw [hφw, Finset.inter_empty, Finset.card_empty, Nat.cast_zero]
        exact pos_iff_ne_zero.mpr fun h0 ↦ hwv (SimpleGraph.edist_eq_zero_iff.mp h0).symm
      · have hφw_card : (φ w).card = 2 := (hφ'.1 w).resolve_right hφw
        cases hdist : G.edist v w with
        | top => exact WithTop.coe_lt_top _
        | coe d =>
          have hd0 : d ≠ 0 := fun h0 ↦
            hwv (SimpleGraph.edist_eq_zero_iff.mp (h0 ▸ hdist)).symm
          by_cases hd1 : d = 1
          · subst hd1
            have hadj : G.Adj v w := SimpleGraph.edist_eq_one_iff_adj.mp hdist
            have hwN₁ : w ∈ N₁ := Finset.mem_filter.mpr
              ⟨(G.mem_neighborFinset v w).mpr hadj, hφw⟩
            have hinter : S ∩ φ w = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦
              (Finset.mem_sdiff.mp (hS_sub (Finset.mem_inter.mp hc).1)).2
                (Finset.mem_biUnion.mpr ⟨w, hwN₁, (Finset.mem_inter.mp hc).2⟩)
            rw [hinter, Finset.card_empty]
            exact_mod_cast Nat.zero_lt_one
          · by_cases hd2 : d = 2
            · subst hd2
              have hwN₂ : w ∈ N₂ := Finset.mem_filter.mpr
                ⟨mem_secondNeighborFinset_iff_edist_eq_two.mpr hdist, hφw⟩
              have hne : S ≠ φ w := fun heq ↦ hSB (Finset.mem_image.mpr ⟨w, hwN₂, heq.symm⟩)
              exact_mod_cast card_inter_lt_two_of_ne hS_card hφw_card hne
            · have hle2 : (S ∩ φ w).card ≤ 2 :=
                (Finset.card_le_card Finset.inter_subset_left).trans_eq hS_card
              exact_mod_cast (show (S ∩ φ w).card < d by omega)
    intro x y hxy
    by_cases hxv : x = v
    · subst hxv
      simp only [Function.update_self, Function.update_of_ne hxy.symm]
      exact haux y hxy.symm
    · by_cases hyv : y = v
      · subst hyv
        simp only [Function.update_self, Function.update_of_ne hxv]
        rw [Finset.inter_comm, G.edist_comm]
        exact haux x hxv
      · simp only [Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hφ'.2 hxy

/-- Extending a partial $2$-tone $k$-coloring to an uncolored vertex `v` whenever
`#(secondNeighborFinset G v) < (k - 2 * G.degree v).choose 2`. -/
theorem lemma3_1_extend_partial_two_tone [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {φ : V → Finset (Fin k)}
    (hφ : G.IsPartialTToneColoring 2 φ) {v : V} (hv : φ v = ∅)
    (hcard : #(secondNeighborFinset G v) < (k - 2 * G.degree v).choose 2) :
    ∃ S : Finset (Fin k), S.card = 2 ∧ G.IsPartialTToneColoring 2 (Function.update φ v S) := by
  refine extend_partial_two_tone_of_colored_bounds hφ hv ?_
  have h1 : #((secondNeighborFinset G v).filter fun w ↦ φ w ≠ ∅) ≤
      #(secondNeighborFinset G v) := Finset.card_filter_le _ _
  have h2 : #((G.neighborFinset v).filter fun u ↦ φ u ≠ ∅) ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_filter_le _ _
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le hcard (Nat.choose_le_choose 2 (by omega)))

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  have heven : Even (m * (m - 1)) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, ?_⟩
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]; ring
  rcases heven with ⟨q, hq⟩
  omega

private lemma isTToneColorable_two_of_forall_choose_gt [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (h : ∀ v : V, #(secondNeighborFinset G v) < (k - 2 * G.degree v).choose 2) :
    G.IsTToneColorable 2 k := by
  suffices hrec : ∀ (n : ℕ) (φ : V → Finset (Fin k)),
      G.IsPartialTToneColoring 2 φ →
      (Finset.univ.filter fun v ↦ φ v = ∅).card = n →
      G.IsTToneColorable 2 k from
    hrec _ (fun _ ↦ ∅) (G.isPartialTToneColoring_empty 2) rfl
  intro n
  induction n with
  | zero =>
    intro φ hφ hcard
    have hφ' := isPartialTToneColoring_iff.mp hφ
    refine isTToneColorable_iff.mpr ⟨φ, isTToneColoring_iff.mpr ⟨fun v ↦ ?_, hφ'.2⟩⟩
    refine (hφ'.1 v).resolve_right fun hv ↦ ?_
    have hmem : v ∈ Finset.univ.filter fun u ↦ φ u = ∅ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    rw [Finset.card_eq_zero.mp hcard] at hmem
    exact Finset.notMem_empty v hmem
  | succ n ih =>
    intro φ hφ hcard
    obtain ⟨v, hv_mem⟩ :=
      Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun v ↦ φ v = ∅).card)
    obtain ⟨S, hS_card, hφ'⟩ :=
      lemma3_1_extend_partial_two_tone hφ (Finset.mem_filter.mp hv_mem).2 (h v)
    have hS_ne : S ≠ ∅ := fun h0 ↦ by rw [h0, Finset.card_empty] at hS_card; omega
    have hfilt : (Finset.univ.filter fun u ↦ Function.update φ v S u = ∅) =
        (Finset.univ.filter fun u ↦ φ u = ∅).erase v := by
      ext u
      by_cases huv : u = v
      · subst huv; simp [hS_ne]
      · simp [huv]
    refine ih (Function.update φ v S) hφ' ?_
    rw [hfilt, Finset.card_erase_of_mem hv_mem, hcard]; omega

/-- Greedy $2$-tone chromatic number upper bound in terms of the maximum degree: every finite graph
with `1 ≤ G.maxDegree` satisfies `G.tToneChromaticNumber 2 ≤ ⌈(2 + Real.sqrt 2) * Δ(G)⌉₊`. -/
theorem lemma2_5_two_tone_delta_bound [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 1 ≤ G.maxDegree) :
    G.tToneChromaticNumber 2 ≤ ⌈(2 + Real.sqrt 2) * (G.maxDegree : ℝ)⌉₊ := by
  classical
  set d := G.maxDegree
  set k := ⌈(2 + Real.sqrt 2) * (d : ℝ)⌉₊
  refine G.tToneChromaticNumber_le (isTToneColorable_two_of_forall_choose_gt G fun v ↦ ?_)
  have h2nd : #(secondNeighborFinset G v) ≤ d * (d - 1) := by
    calc
      #(secondNeighborFinset G v)
        ≤ ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := card_secondNeighborFinset_le_sum G v
      _ ≤ ∑ _u ∈ G.neighborFinset v, (d - 1) :=
          Finset.sum_le_sum fun u _ ↦ Nat.sub_le_sub_right (G.degree_le_maxDegree u) 1
      _ = G.degree v * (d - 1) := by simp [G.card_neighborFinset_eq_degree]
      _ ≤ d * (d - 1) := Nat.mul_le_mul_right _ (G.degree_le_maxDegree v)
  have hmono : (k - 2 * d).choose 2 ≤ (k - 2 * G.degree v).choose 2 :=
    Nat.choose_le_choose 2 (by have := G.degree_le_maxDegree v; omega)
  refine lt_of_le_of_lt h2nd (lt_of_lt_of_le ?_ hmono)
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd_pos : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hΔ
  have hk_ge : (2 + Real.sqrt 2) * (d : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have h2d_le_k : 2 * d ≤ k := by exact_mod_cast le_of_lt (show (2 * d : ℝ) < k by nlinarith)
  set m := k - 2 * d
  have hm_cast : (m : ℝ) = (k : ℝ) - 2 * (d : ℝ) := by
    simpa [m] using Nat.cast_sub h2d_le_k (R := ℝ)
  have hm_ge : Real.sqrt 2 * (d : ℝ) ≤ (m : ℝ) := by linarith
  have hm_ge1 : 1 ≤ m := by exact_mod_cast le_of_lt (show (1 : ℝ) < m by nlinarith)
  have hreal : 2 * ((d : ℝ) * ((d : ℝ) - 1)) < (m : ℝ) * ((m : ℝ) - 1) := by
    have hprod : (0 : ℝ) ≤ ((m : ℝ) - Real.sqrt 2 * (d : ℝ)) *
        ((m : ℝ) + Real.sqrt 2 * (d : ℝ) - 1) :=
      mul_nonneg (by linarith) (by nlinarith)
    have hsq : (Real.sqrt 2 * (d : ℝ)) ^ 2 = 2 * (d : ℝ) ^ 2 := by rw [mul_pow, hsqrt_sq]
    have hge : 2 * (d : ℝ) ^ 2 - Real.sqrt 2 * (d : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) := by
      have hid : ((m : ℝ) - Real.sqrt 2 * (d : ℝ)) * ((m : ℝ) + Real.sqrt 2 * (d : ℝ) - 1) =
          (m : ℝ) * ((m : ℝ) - 1) - (Real.sqrt 2 * (d : ℝ)) ^ 2 + Real.sqrt 2 * (d : ℝ) := by ring
      linarith
    have hgap : (0 : ℝ) < (d : ℝ) * (2 - Real.sqrt 2) := mul_pos (by linarith) (by linarith)
    linarith
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub hΔ (R := ℝ)
  have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub hm_ge1 (R := ℝ)
  have hnat : 2 * (d * (d - 1)) < m * (m - 1) := by
    have hreal' : ((2 * (d * (d - 1)) : ℕ) : ℝ) < ((m * (m - 1) : ℕ) : ℝ) := by
      push_cast [hd_sub, hm_sub]; exact hreal
    exact_mod_cast hreal'
  have hch := two_mul_choose_two m
  omega

end GreedyExtension

/-! ### 3. Edge-Contraction Pullback, Degree, and Planarity Helpers -/

section ContractionHelpers

variable {V : Type*}

private lemma exists_walk_contractEdge_length_le {G : SimpleGraph V} (e : Sym2 V)
    {x y : V} (p : G.Walk x y) :
    ∃ q : (G.contractEdge e).Walk (contractProj e x) (contractProj e y), q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨Walk.nil, le_rfl⟩
  | @cons a b c hab p' ih =>
    obtain ⟨q', hq'⟩ := ih
    by_cases hEq : contractProj e a = contractProj e b
    · exact ⟨q'.copy hEq.symm rfl, by simpa using Nat.le_succ_of_le hq'⟩
    · have hadj : (G.contractEdge e).Adj (contractProj e a) (contractProj e b) :=
        contractEdge_adj_iff.mpr ⟨hEq, a, b, hab, rfl, rfl⟩
      exact ⟨Walk.cons hadj q', Nat.succ_le_succ hq'⟩

private lemma edist_contractEdge_le {G : SimpleGraph V} (e : Sym2 V) (x y : V) :
    (G.contractEdge e).edist (contractProj e x) (contractProj e y) ≤ G.edist x y := by
  by_cases htop : G.edist x y = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top htop
    obtain ⟨q, hq⟩ := exists_walk_contractEdge_length_le e p
    calc
      (G.contractEdge e).edist (contractProj e x) (contractProj e y)
        ≤ (q.length : ℕ∞) := (G.contractEdge e).edist_le q
      _ ≤ (p.length : ℕ∞) := by exact_mod_cast hq
      _ = G.edist x y := hp

/-- Pulling back a full $t$-tone coloring of `G.contractEdge s(v, w)` along `contractProj s(v, w)`
and leaving `v` uncolored yields a partial $t$-tone coloring of `G`. -/
theorem isPartialTToneColoring_pullback_contractEdge {C : Type*} [DecidableEq V] [DecidableEq C]
    {G : SimpleGraph V} {v w : V} (hadj : G.Adj v w) {t : ℕ}
    {ψ : Quotient (edgeSetoid s(v, w)) → Finset C}
    (hψ : (G.contractEdge s(v, w)).IsTToneColoring t ψ) :
    G.IsPartialTToneColoring t
      (fun u ↦ if u = v then ∅ else ψ (contractProj s(v, w) u)) := by
  have hψ' := isTToneColoring_iff.mp hψ
  refine isPartialTToneColoring_iff.mpr ⟨?_, ?_⟩
  · intro u
    by_cases huv : u = v
    · right; simp [huv]
    · left; simpa [huv] using hψ'.1 (contractProj s(v, w) u)
  · intro x y hxy
    by_cases hxv : x = v
    · subst hxv
      simp only [ite_true, Finset.empty_inter, Finset.card_empty, Nat.cast_zero]
      exact pos_iff_ne_zero.mpr fun h0 ↦ hxy (SimpleGraph.edist_eq_zero_iff.mp h0)
    · by_cases hyv : y = v
      · subst hyv
        simp only [ite_true, Finset.inter_empty, Finset.card_empty, Nat.cast_zero]
        exact pos_iff_ne_zero.mpr fun h0 ↦ hxy (SimpleGraph.edist_eq_zero_iff.mp h0)
      · simp only [hxv, hyv, ↓reduceIte]
        have hproj_ne : contractProj s(v, w) x ≠ contractProj s(v, w) y := by
          intro heq
          rcases contractProj_eq_iff.mp heq with rfl | hpair
          · exact hxy rfl
          · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact hxv rfl
            · exact hyv rfl
        exact lt_of_lt_of_le (hψ'.2 hproj_ne) (edist_contractEdge_le s(v, w) x y)

/-- Contracting an edge `s(v, w)` with `G.degree v + G.degree w - 2 ≤ G.maxDegree` does not
increase the maximum degree. -/
theorem maxDegree_contractEdge_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v w : V} (hadj : G.Adj v w)
    [Fintype (Quotient (edgeSetoid s(v, w)))] [DecidableRel (G.contractEdge s(v, w)).Adj]
    (hdeg : G.degree v + G.degree w - 2 ≤ G.maxDegree) :
    (G.contractEdge s(v, w)).maxDegree ≤ G.maxDegree := by
  classical
  refine (G.contractEdge s(v, w)).maxDegree_le_of_forall_degree_le G.maxDegree fun c ↦ ?_
  induction c using Quotient.inductionOn with | _ x =>
  change (G.contractEdge s(v, w)).degree (contractProj s(v, w) x) ≤ G.maxDegree
  by_cases hx : x = v ∨ x = w
  · have hproj_x : contractProj s(v, w) x = contractProj s(v, w) v := by
      rcases hx with rfl | rfl
      · rfl
      · exact contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
    rw [hproj_x, ← SimpleGraph.card_neighborFinset_eq_degree]
    let S : Finset V := (G.neighborFinset v).erase w ∪ (G.neighborFinset w).erase v
    have hsub : (G.contractEdge s(v, w)).neighborFinset (contractProj s(v, w) v) ⊆
        S.image (contractProj s(v, w)) := by
      intro c' hc'
      rcases contractEdge_adj_iff.mp ((G.contractEdge s(v, w)).mem_neighborFinset _ _ |>.mp hc')
        with ⟨hne, a, b, hab, ha, rfl⟩
      have ha_vw : a = v ∨ a = w := by
        rcases contractProj_eq_iff.mp ha with rfl | hpair
        · exact Or.inl rfl
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      have hbv : b ≠ v := fun h ↦ hne (h ▸ rfl)
      have hbw : b ≠ w := fun h ↦ hne (h ▸ (contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)).symm)
      refine Finset.mem_image.mpr ⟨b, ?_, rfl⟩
      rcases ha_vw with ha_v | ha_w
      · rw [ha_v] at hab
        exact Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨hbw, (G.mem_neighborFinset v b).mpr hab⟩)
      · rw [ha_w] at hab
        exact Finset.mem_union_right _
          (Finset.mem_erase.mpr ⟨hbv, (G.mem_neighborFinset w b).mpr hab⟩)
    have hw_mem : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hadj
    have hv_mem : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).mpr hadj.symm
    have hdv_pos : 1 ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w, hw_mem⟩
    have hdw_pos : 1 ≤ G.degree w := by
      rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨v, hv_mem⟩
    calc
      #((G.contractEdge s(v, w)).neighborFinset (contractProj s(v, w) v))
        ≤ #(S.image (contractProj s(v, w))) := Finset.card_le_card hsub
      _ ≤ #S := Finset.card_image_le
      _ ≤ #((G.neighborFinset v).erase w) + #((G.neighborFinset w).erase v) :=
          Finset.card_union_le _ _
      _ = (G.degree v - 1) + (G.degree w - 1) := by
          rw [Finset.card_erase_of_mem hw_mem, Finset.card_erase_of_mem hv_mem,
            G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree]
      _ = G.degree v + G.degree w - 2 := by omega
      _ ≤ G.maxDegree := hdeg
  · push Not at hx
    rcases hx with ⟨hxv, hxw⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (G.contractEdge s(v, w)).neighborFinset (contractProj s(v, w) x) ⊆
        (G.neighborFinset x).image (contractProj s(v, w)) := by
      intro c' hc'
      rcases contractEdge_adj_iff.mp ((G.contractEdge s(v, w)).mem_neighborFinset _ _ |>.mp hc')
        with ⟨_, a, b, hab, ha, rfl⟩
      have hax : a = x := by
        rcases contractProj_eq_iff.mp ha with rfl | hpair
        · rfl
        · rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact absurd rfl hxw
          · exact absurd rfl hxv
      subst hax
      exact Finset.mem_image.mpr ⟨b, (G.mem_neighborFinset a b).mpr hab, rfl⟩
    calc
      #((G.contractEdge s(v, w)).neighborFinset (contractProj s(v, w) x))
        ≤ #((G.neighborFinset x).image (contractProj s(v, w))) := Finset.card_le_card hsub
      _ ≤ #(G.neighborFinset x) := Finset.card_image_le
      _ = G.degree x := G.card_neighborFinset_eq_degree x
      _ ≤ G.maxDegree := G.degree_le_maxDegree x

/-- Contracting an edge preserves topological planarity for finite graphs. -/
theorem isTopologicallyPlanar_contractEdge [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) {v w : V} (hadj : G.Adj v w) :
    (G.contractEdge s(v, w)).IsTopologicallyPlanar := by
  rw [SimpleGraph.isTopologicallyPlanar_iff_isWagnerPlanar] at hpl ⊢
  exact hpl.of_isMinor hadj.isMinor_contractEdge

private lemma eq_bot_of_maxDegree_eq_zero [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : G.maxDegree = 0) : G = ⊥ := by
  ext u v
  simp only [bot_adj, iff_false]
  intro hadj
  have hpos : 1 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
  have := G.degree_le_maxDegree u
  omega

private lemma tToneChromaticNumber_two_le_two_of_eq_bot {G : SimpleGraph V}
    (hG : G = ⊥) : G.tToneChromaticNumber 2 ≤ 2 := by
  subst hG
  refine SimpleGraph.tToneChromaticNumber_le
    (isTToneColorable_iff.mpr ⟨fun _ ↦ Finset.univ, isTToneColoring_iff.mpr ⟨by simp, ?_⟩⟩)
  intro u v huv
  have htop : (⊥ : SimpleGraph V).edist u v = ⊤ :=
    SimpleGraph.edist_eq_top_of_not_reachable fun ⟨p⟩ ↦ by
      cases p with
      | nil => exact huv rfl
      | cons h _ => exact h
  rw [htop]
  exact WithTop.coe_lt_top _

private lemma isTToneColorable_two_of_contractEdge_extend [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} (hadj : G.Adj v w) {k : ℕ}
    (hH : (G.contractEdge s(v, w)).IsTToneColorable 2 k)
    (hcard : #(secondNeighborFinset G v) < (k - 2 * G.degree v).choose 2) :
    G.IsTToneColorable 2 k := by
  obtain ⟨ψ, hψ⟩ := hH.exists_isTToneColoring
  let φ : V → Finset (Fin k) := fun u ↦ if u = v then ∅ else ψ (contractProj s(v, w) u)
  have hφ : G.IsPartialTToneColoring 2 φ := isPartialTToneColoring_pullback_contractEdge hadj hψ
  obtain ⟨S, hS_card, hφ_ext⟩ := lemma3_1_extend_partial_two_tone hφ (by simp [φ]) hcard
  refine isTToneColorable_iff.mpr ⟨Function.update φ v S,
    isTToneColoring_iff.mpr ⟨fun u ↦ ?_, (isPartialTToneColoring_iff.mp hφ_ext).2⟩⟩
  by_cases huv : u = v
  · subst huv; simpa using hS_card
  · simp only [Function.update_of_ne huv, φ, huv, ↓reduceIte]
    exact (isTToneColoring_iff.mp hψ).1 _

private lemma isTToneColorable_two_of_isolated [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} (hv : G.degree v = 0) {k : ℕ} (hk : 2 ≤ k)
    (hH : (G.induce {u : V | u ≠ v}).IsTToneColorable 2 k) :
    G.IsTToneColorable 2 k := by
  classical
  obtain ⟨ψ, hψ⟩ := hH.exists_isTToneColoring
  have hψ' := isTToneColoring_iff.mp hψ
  have hno_adj : ∀ u : V, ¬ G.Adj v u := fun u hadj ↦ by
    have hpos : 0 < G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩
    omega
  let S : Finset (Fin k) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hS_card : S.card = 2 :=
    Finset.card_pair fun h ↦ by have := congrArg Fin.val h; norm_num at this
  let φ : V → Finset (Fin k) := fun u ↦ if h : u = v then S else ψ ⟨u, h⟩
  refine isTToneColorable_iff.mpr ⟨φ, isTToneColoring_iff.mpr ⟨?_, ?_⟩⟩
  · intro u
    by_cases huv : u = v
    · simpa [φ, huv] using hS_card
    · simpa [φ, huv] using hψ'.1 ⟨u, huv⟩
  · have hwalk_lift : ∀ {x y : V} (hx : x ≠ v) (hy : y ≠ v) (p : G.Walk x y),
        ∃ q : (G.induce {u : V | u ≠ v}).Walk ⟨x, hx⟩ ⟨y, hy⟩, q.length = p.length := by
      intro x y hx hy p
      induction p with
      | nil => exact ⟨Walk.nil, rfl⟩
      | @cons a b c hab p' ih =>
        have hb : b ≠ v := fun h ↦ hno_adj a (h ▸ hab.symm)
        obtain ⟨q', hq'⟩ := ih hb hy
        have hab' : (G.induce {u : V | u ≠ v}).Adj ⟨a, hx⟩ ⟨b, hb⟩ := hab
        exact ⟨Walk.cons hab' q', by simp [hq']⟩
    intro x y hxy
    by_cases hxv : x = v
    · subst hxv
      have htop : G.edist x y = ⊤ := SimpleGraph.edist_eq_top_of_not_reachable fun ⟨p⟩ ↦ by
        cases p with
        | nil => exact hxy rfl
        | cons h _ => exact hno_adj _ h
      rw [htop]; exact WithTop.coe_lt_top _
    · by_cases hyv : y = v
      · subst hyv
        have htop : G.edist x y = ⊤ := by
          rw [G.edist_comm]
          exact SimpleGraph.edist_eq_top_of_not_reachable fun ⟨p⟩ ↦ by
            cases p with
            | nil => exact hxy rfl
            | cons h _ => exact hno_adj _ h
        rw [htop]; exact WithTop.coe_lt_top _
      · have hne : (⟨x, hxv⟩ : {u : V // u ≠ v}) ≠ ⟨y, hyv⟩ :=
          fun h ↦ hxy (congrArg Subtype.val h)
        have hed : (G.induce {u : V | u ≠ v}).edist ⟨x, hxv⟩ ⟨y, hyv⟩ ≤ G.edist x y := by
          by_cases htop : G.edist x y = ⊤
          · rw [htop]; exact le_top
          · obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top htop
            obtain ⟨q, hq⟩ := hwalk_lift hxv hyv p
            calc
              (G.induce {u : V | u ≠ v}).edist ⟨x, hxv⟩ ⟨y, hyv⟩
                ≤ (q.length : ℕ∞) := (G.induce {u : V | u ≠ v}).edist_le q
              _ = (p.length : ℕ∞) := by rw [hq]
              _ = G.edist x y := hp
        simpa [φ, hxv, hyv] using lt_of_lt_of_le (hψ'.2 hne) hed

private lemma maxDegree_induce_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Set V) [Fintype s] [DecidableRel (G.induce s).Adj] :
    (G.induce s).maxDegree ≤ G.maxDegree := by
  classical
  refine (G.induce s).maxDegree_le_of_forall_degree_le G.maxDegree fun x ↦ ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : ((G.induce s).neighborFinset x).image Subtype.val ⊆ G.neighborFinset x.1 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    exact (G.mem_neighborFinset x.1 z.1).mpr ((G.induce s).mem_neighborFinset x z |>.mp hz)
  calc
    #((G.induce s).neighborFinset x)
      = #(((G.induce s).neighborFinset x).image Subtype.val) :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ #(G.neighborFinset x.1) := Finset.card_le_card hsub
    _ = G.degree x.1 := G.card_neighborFinset_eq_degree x.1
    _ ≤ G.maxDegree := G.degree_le_maxDegree x.1

private lemma lt_choose_two_sub_of_floor_le {B c k : ℕ}
    (hk : ⌊Real.sqrt (2 * (B : ℝ) + 1 / 4) + (c : ℝ) + 3 / 2⌋₊ ≤ k) :
    B < (k - c).choose 2 := by
  have hr_nonneg : (0 : ℝ) ≤ 2 * (B : ℝ) + 1 / 4 := by positivity
  have hr_sq : Real.sqrt (2 * (B : ℝ) + 1 / 4) ^ 2 = 2 * (B : ℝ) + 1 / 4 := Real.sq_sqrt hr_nonneg
  have hr_ge : (1 / 2 : ℝ) ≤ Real.sqrt (2 * (B : ℝ) + 1 / 4) := by
    rw [Real.le_sqrt (by norm_num) hr_nonneg]
    linarith [Nat.cast_nonneg (α := ℝ) B]
  have hk_lt : Real.sqrt (2 * (B : ℝ) + 1 / 4) + (c : ℝ) + 3 / 2 < (k : ℝ) + 1 := by
    have h1 := Nat.lt_floor_add_one (Real.sqrt (2 * (B : ℝ) + 1 / 4) + (c : ℝ) + 3 / 2)
    have h2 : (⌊Real.sqrt (2 * (B : ℝ) + 1 / 4) + (c : ℝ) + 3 / 2⌋₊ : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hk
    linarith
  have hc_le_k : c ≤ k := by exact_mod_cast le_of_lt (show (c : ℝ) < k by linarith)
  set m := k - c
  have hm_cast : (m : ℝ) = (k : ℝ) - (c : ℝ) := by simpa [m] using Nat.cast_sub hc_le_k (R := ℝ)
  have hm_ge1 : 1 ≤ m := by exact_mod_cast le_of_lt (show (1 : ℝ) < m by linarith)
  have hreal : 2 * (B : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := by
    have hlt : Real.sqrt (2 * (B : ℝ) + 1 / 4) < (m : ℝ) - 1 / 2 := by linarith
    have hsq : Real.sqrt (2 * (B : ℝ) + 1 / 4) ^ 2 < ((m : ℝ) - 1 / 2) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (2 * (B : ℝ) + 1 / 4)]
    nlinarith
  have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub hm_ge1 (R := ℝ)
  have hnat : 2 * B < m * (m - 1) := by
    have hreal' : ((2 * B : ℕ) : ℝ) < ((m * (m - 1) : ℕ) : ℝ) := by
      push_cast [hm_sub]; exact hreal
    exact_mod_cast hreal'
  have hch := two_mul_choose_two m
  omega

end ContractionHelpers

/-! ### 4. Planar $2$-Tone Chromatic Number Bounds -/

section PlanarBounds

private lemma planar_induction_scheme (f : ℕ → ℕ) (hf_mono : Monotone f) (hf0 : 2 ≤ f 0)
    (hf_small : ∀ d : ℕ, 1 ≤ d → d ≤ 12 → ⌈(2 + Real.sqrt 2) * (d : ℝ)⌉₊ ≤ f d)
    (hf_large : ∀ d : ℕ, 13 ≤ d → ⌊Real.sqrt (4 * (d : ℝ) + 201 / 4) + 23 / 2⌋₊ ≤ f d)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) :
    G.tToneChromaticNumber 2 ≤ f G.maxDegree := by
  classical
  suffices h : ∀ (n : ℕ) (W : Type _) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → H.IsTopologicallyPlanar → H.tToneChromaticNumber 2 ≤ f H.maxDegree from
    h (Fintype.card V) V G rfl hpl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H _ hcard hHpl
    by_cases hΔ0 : H.maxDegree = 0
    · calc
        H.tToneChromaticNumber 2 ≤ 2 :=
          tToneChromaticNumber_two_le_two_of_eq_bot (eq_bot_of_maxDegree_eq_zero hΔ0)
        _ ≤ f 0 := hf0
        _ = f H.maxDegree := by rw [hΔ0]
    · by_cases hΔ12 : H.maxDegree ≤ 12
      · exact le_trans (lemma2_5_two_tone_delta_bound H (by omega))
          (hf_small H.maxDegree (by omega) hΔ12)
      · have hΔ13 : 13 ≤ H.maxDegree := by omega
        have hnonempty : Nonempty W := by
          by_contra hempty
          rw [not_nonempty_iff] at hempty
          have : H.maxDegree ≤ 0 := H.maxDegree_le_of_forall_degree_le 0 fun v ↦ isEmptyElim v
          omega
        obtain ⟨v, hdv5, hhigh⟩ := hHpl.exists_degree_le_five_at_most_two_high
        by_cases hdv0 : H.degree v = 0
        · let H' := H.induce {u : W | u ≠ v}
          have hcard' : Fintype.card {u : W // u ≠ v} < n := by
            rw [← hcard, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
            have hpos : 0 < Fintype.card W := Fintype.card_pos
            omega
          have hH'_bound : H'.tToneChromaticNumber 2 ≤ f H.maxDegree :=
            le_trans (ih _ hcard' _ H' rfl (hHpl.induce _))
              (hf_mono (maxDegree_induce_le H _))
          exact H.tToneChromaticNumber_le
            (isTToneColorable_two_of_isolated hdv0 (le_trans hf0 (hf_mono (Nat.zero_le _)))
              (H'.tToneChromaticNumber_le_iff.mp hH'_bound))
        · have hex_w : ∃ w : W, H.Adj v w ∧ H.degree v + H.degree w - 2 ≤ H.maxDegree := by
            by_cases hdv2 : H.degree v ≤ 2
            · obtain ⟨w, hw⟩ := Finset.card_pos.mp
                (by rw [H.card_neighborFinset_eq_degree]; omega : 0 < #(H.neighborFinset v))
              exact ⟨w, (H.mem_neighborFinset v w).mp hw, by have := H.degree_le_maxDegree w; omega⟩
            · let L := (H.neighborFinset v).filter fun u ↦ ¬ 11 ≤ H.degree u
              have hsum_card :
                  #((H.neighborFinset v).filter fun u ↦ 11 ≤ H.degree u) + #L = H.degree v := by
                rw [Finset.card_filter_add_card_filter_not, H.card_neighborFinset_eq_degree]
              obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < #L)
              have hw' := Finset.mem_filter.mp hw
              exact ⟨w, (H.mem_neighborFinset v w).mp hw'.1, by omega⟩
          obtain ⟨w, hadj, hsum_deg⟩ := hex_w
          let H' := H.contractEdge s(v, w)
          have hcard' : Fintype.card (Quotient (edgeSetoid s(v, w))) < n := by
            have := hadj.card_quotient_edgeSetoid_add_one; omega
          have hH'_bound : H'.tToneChromaticNumber 2 ≤ f H.maxDegree :=
            le_trans (ih _ hcard' _ H' rfl (isTopologicallyPlanar_contractEdge hHpl hadj))
              (hf_mono (maxDegree_contractEdge_le hadj hsum_deg))
          have h2nd : #(secondNeighborFinset H v) ≤ 2 * H.maxDegree + 25 := by
            let Hi := (H.neighborFinset v).filter fun u ↦ 11 ≤ H.degree u
            let Lo := (H.neighborFinset v).filter fun u ↦ ¬ 11 ≤ H.degree u
            have hpart : ∑ u ∈ H.neighborFinset v, (H.degree u - 1) =
                (∑ u ∈ Hi, (H.degree u - 1)) + ∑ u ∈ Lo, (H.degree u - 1) := by
              simpa [Hi, Lo] using (Finset.sum_filter_add_sum_filter_not (H.neighborFinset v)
                (fun u ↦ 11 ≤ H.degree u) (fun u ↦ H.degree u - 1)).symm
            have hHi_sum : ∑ u ∈ Hi, (H.degree u - 1) ≤ #Hi * (H.maxDegree - 1) :=
              (Finset.sum_le_sum fun u _ ↦
                Nat.sub_le_sub_right (H.degree_le_maxDegree u) 1).trans_eq (by simp)
            have hLo_sum : ∑ u ∈ Lo, (H.degree u - 1) ≤ #Lo * 9 := by
              calc
                ∑ u ∈ Lo, (H.degree u - 1) ≤ ∑ _u ∈ Lo, 9 := by
                  refine Finset.sum_le_sum fun u hu ↦ ?_
                  have := (Finset.mem_filter.mp hu).2
                  omega
                _ = #Lo * 9 := by simp
            have hcards : #Hi + #Lo = H.degree v := by
              rw [Finset.card_filter_add_card_filter_not, H.card_neighborFinset_eq_degree]
            have hHi_le : #Hi ≤ 2 := hhigh
            have hcalc : #Hi * (H.maxDegree - 1) + #Lo * 9 ≤ 2 * H.maxDegree + 25 := by
              have hstep1 : #Lo * 9 ≤ (5 - #Hi) * 9 := Nat.mul_le_mul_right 9 (by omega)
              have hstep2 : #Hi * (H.maxDegree - 1) + (5 - #Hi) * 9 ≤
                  2 * (H.maxDegree - 1) + 3 * 9 := by
                have hdiff : (2 - #Hi) * 9 ≤ (2 - #Hi) * (H.maxDegree - 1) :=
                  Nat.mul_le_mul_left _ (by omega)
                zify [hHi_le, (show #Hi ≤ 5 by omega), (show 1 ≤ H.maxDegree by omega)]
                  at hdiff ⊢
                nlinarith
              omega
            exact (card_secondNeighborFinset_le_sum H v).trans
              (hpart.trans_le ((Nat.add_le_add hHi_sum hLo_sum).trans hcalc))
          have hch_gt : 2 * H.maxDegree + 25 < (f H.maxDegree - 2 * H.degree v).choose 2 := by
            have h1 : 2 * H.maxDegree + 25 < (f H.maxDegree - 10).choose 2 := by
              refine lt_choose_two_sub_of_floor_le ?_
              have hEq :
                  Real.sqrt (2 * ((2 * H.maxDegree + 25 : ℕ) : ℝ) + 1 / 4) + ((10 : ℕ) : ℝ) +
                      3 / 2 =
                    Real.sqrt (4 * (H.maxDegree : ℝ) + 201 / 4) + 23 / 2 := by
                push_cast; ring_nf
              rw [hEq]
              exact hf_large H.maxDegree hΔ13
            exact lt_of_lt_of_le h1 (Nat.choose_le_choose 2 (by omega))
          exact H.tToneChromaticNumber_le
            (isTToneColorable_two_of_contractEdge_extend hadj
              (H'.tToneChromaticNumber_le_iff.mp hH'_bound) (lt_of_le_of_lt h2nd hch_gt))

/-- For every `1 ≤ d`, the sharper planar floor bound is at most the simplified floor bound:
`⌊√(4d + 201/4) + 311/10⌋₊ ≤ ⌊√(4d) + 73/2⌋₊`. -/
theorem thm3_2_planar_bound_le {d : ℕ} (hd : 1 ≤ d) :
    ⌊Real.sqrt (4 * (d : ℝ) + 201 / 4) + 311 / 10⌋₊ ≤
      ⌊Real.sqrt (4 * (d : ℝ)) + 73 / 2⌋₊ := by
  refine Nat.floor_mono ?_
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsq4d : (2 : ℝ) ≤ Real.sqrt (4 * (d : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hsqrt_le : Real.sqrt (4 * (d : ℝ) + 201 / 4) ≤ Real.sqrt (4 * (d : ℝ)) + 27 / 5 := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : Real.sqrt (4 * (d : ℝ)) ^ 2 = 4 * (d : ℝ) := Real.sq_sqrt (by positivity)
    nlinarith
  linarith

private lemma ceil_two_add_sqrt_two_mul_le_41 {d : ℕ} (hd : d ≤ 12) :
    ⌈(2 + Real.sqrt 2) * (d : ℝ)⌉₊ ≤ 41 := by
  rw [Nat.ceil_le]
  push_cast
  have hd' : (d : ℝ) ≤ 12 := by exact_mod_cast hd
  have h12 : Real.sqrt 2 < 17 / 12 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

private lemma ceil_two_add_sqrt_two_mul_le_planar1 {d : ℕ} (hd : d ≤ 12) :
    ⌈(2 + Real.sqrt 2) * (d : ℝ)⌉₊ ≤ ⌊Real.sqrt (4 * (d : ℝ) + 201 / 4) + 311 / 10⌋₊ := by
  by_cases hd11 : d ≤ 11
  · have hceil : ⌈(2 + Real.sqrt 2) * (d : ℝ)⌉₊ ≤ 38 := by
      rw [Nat.ceil_le]
      push_cast
      have hd' : (d : ℝ) ≤ 11 := by exact_mod_cast hd11
      have h11 : Real.sqrt 2 < 16 / 11 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hfl : 38 ≤ ⌊Real.sqrt (4 * (d : ℝ) + 201 / 4) + 311 / 10⌋₊ := by
      rw [Nat.le_floor_iff (by positivity)]
      push_cast
      have h7 : (7 : ℝ) ≤ Real.sqrt (4 * (d : ℝ) + 201 / 4) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) d]
      linarith
    exact le_trans hceil hfl
  · have hd12 : d = 12 := by omega
    subst hd12
    refine le_trans (ceil_two_add_sqrt_two_mul_le_41 le_rfl) ?_
    rw [Nat.le_floor_iff (by positivity)]
    have h99 : (99 / 10 : ℝ) ≤ Real.sqrt (4 * (12 : ℝ) + 201 / 4) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    norm_num at h99 ⊢; linarith

/-- Planar $2$-tone chromatic number upper bounds: every finite topologically planar graph `G`
satisfies `τ₂(G) ≤ ⌊√(4Δ + 201/4) + 311/10⌋₊`, `τ₂(G) ≤ ⌊√(4Δ) + 73/2⌋₊`, and
`τ₂(G) ≤ max 41 ⌊√(4Δ + 201/4) + 23/2⌋₊`. -/
theorem thm3_2_planar {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) :
    G.tToneChromaticNumber 2 ≤ ⌊Real.sqrt (4 * (G.maxDegree : ℝ) + 201 / 4) + 311 / 10⌋₊ ∧
    G.tToneChromaticNumber 2 ≤ ⌊Real.sqrt (4 * (G.maxDegree : ℝ)) + 73 / 2⌋₊ ∧
    G.tToneChromaticNumber 2 ≤
      max 41 ⌊Real.sqrt (4 * (G.maxDegree : ℝ) + 201 / 4) + 23 / 2⌋₊ := by
  have h1 :
      G.tToneChromaticNumber 2 ≤ ⌊Real.sqrt (4 * (G.maxDegree : ℝ) + 201 / 4) + 311 / 10⌋₊ := by
    refine planar_induction_scheme (fun d ↦ ⌊Real.sqrt (4 * (d : ℝ) + 201 / 4) + 311 / 10⌋₊)
      ?_ ?_ ?_ ?_ G hpl
    · intro a b hab
      refine Nat.floor_mono ?_
      have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      linarith [Real.sqrt_le_sqrt (show 4 * (a : ℝ) + 201 / 4 ≤ 4 * (b : ℝ) + 201 / 4 by linarith)]
    · rw [Nat.le_floor_iff (by positivity)]
      linarith [Real.sqrt_nonneg (4 * ((0 : ℕ) : ℝ) + 201 / 4)]
    · exact fun _ _ hd12 ↦ ceil_two_add_sqrt_two_mul_le_planar1 hd12
    · exact fun _ _ ↦ Nat.floor_mono (by linarith)
  have h2 : G.tToneChromaticNumber 2 ≤ ⌊Real.sqrt (4 * (G.maxDegree : ℝ)) + 73 / 2⌋₊ := by
    by_cases hΔ0 : G.maxDegree = 0
    · refine le_trans (tToneChromaticNumber_two_le_two_of_eq_bot (eq_bot_of_maxDegree_eq_zero hΔ0))
        ?_
      rw [hΔ0, Nat.le_floor_iff (by positivity)]; norm_num
    · exact le_trans h1 (thm3_2_planar_bound_le (by omega))
  have h3 :
      G.tToneChromaticNumber 2 ≤
        max 41 ⌊Real.sqrt (4 * (G.maxDegree : ℝ) + 201 / 4) + 23 / 2⌋₊ := by
    refine planar_induction_scheme
      (fun d ↦ max 41 ⌊Real.sqrt (4 * (d : ℝ) + 201 / 4) + 23 / 2⌋₊) ?_ ?_ ?_ ?_ G hpl
    · intro a b hab
      refine max_le_max_left 41 (Nat.floor_mono ?_)
      have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      linarith [Real.sqrt_le_sqrt (show 4 * (a : ℝ) + 201 / 4 ≤ 4 * (b : ℝ) + 201 / 4 by linarith)]
    · exact le_trans (by norm_num) (le_max_left 41 _)
    · exact fun _ _ hd12 ↦ le_trans (ceil_two_add_sqrt_two_mul_le_41 hd12) (le_max_left 41 _)
    · exact fun _ _ ↦ le_max_right 41 _
  exact ⟨h1, h2, h3⟩

end PlanarBounds

/-! ### 5. Outerplanar $2$-Tone Chromatic Number Bounds -/

section OuterplanarBounds

/-- For every `1 ≤ d`, the sharper outerplanar floor bound is at most the simplified floor bound:
`⌊√(2d + 17/4) + 11/2⌋₊ ≤ ⌊√(2d) + 33/5⌋₊`. -/
theorem thm3_3_outerplanar_bound_le {d : ℕ} (hd : 1 ≤ d) :
    ⌊Real.sqrt (2 * (d : ℝ) + 17 / 4) + 11 / 2⌋₊ ≤
      ⌊Real.sqrt (2 * (d : ℝ)) + 33 / 5⌋₊ := by
  refine Nat.floor_mono ?_
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsq2d : (76 / 55 : ℝ) ≤ Real.sqrt (2 * (d : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  have hsqrt_le : Real.sqrt (2 * (d : ℝ) + 17 / 4) ≤ Real.sqrt (2 * (d : ℝ)) + 11 / 10 := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : Real.sqrt (2 * (d : ℝ)) ^ 2 = 2 * (d : ℝ) := Real.sq_sqrt (by positivity)
    nlinarith
  linarith

/-- Outerplanar $2$-tone chromatic number upper bounds: every finite outerplanar graph `G`
satisfies `τ₂(G) ≤ ⌊√(2Δ + 17/4) + 11/2⌋₊` and `τ₂(G) ≤ ⌊√(2Δ) + 33/5⌋₊`. -/
theorem thm3_3_outerplanar {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ho : G.IsOuterplanar) :
    G.tToneChromaticNumber 2 ≤ ⌊Real.sqrt (2 * (G.maxDegree : ℝ) + 17 / 4) + 11 / 2⌋₊ ∧
    G.tToneChromaticNumber 2 ≤ ⌊Real.sqrt (2 * (G.maxDegree : ℝ)) + 33 / 5⌋₊ := by
  classical
  let f : ℕ → ℕ := fun d ↦ ⌊Real.sqrt (2 * (d : ℝ) + 17 / 4) + 11 / 2⌋₊
  have hf_mono : Monotone f := by
    intro a b hab
    refine Nat.floor_mono ?_
    have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith [Real.sqrt_le_sqrt (show 2 * (a : ℝ) + 17 / 4 ≤ 2 * (b : ℝ) + 17 / 4 by linarith)]
  have h1 : G.tToneChromaticNumber 2 ≤ f G.maxDegree := by
    suffices h : ∀ (n : ℕ) (W : Type _) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
        Fintype.card W = n → H.IsOuterplanar → H.tToneChromaticNumber 2 ≤ f H.maxDegree from
      h (Fintype.card V) V G rfl ho
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ H _ hcard hHo
      by_cases hedge : ∃ u v : W, H.Adj u v
      · obtain ⟨v, w, hadj, hdeg⟩ := hHo.exists_lightEdge hedge
        have hdv2 : H.degree v ≤ 2 := by rcases hdeg with h1 | ⟨h2, _⟩ <;> omega
        have hsum_deg : H.degree v + H.degree w - 2 ≤ H.maxDegree := by
          have := H.degree_le_maxDegree w; rcases hdeg with h1 | ⟨h2, _⟩ <;> omega
        have hΔ1 : 1 ≤ H.maxDegree := by
          have hv1 : 1 ≤ H.degree v := by rcases hdeg with h1 | ⟨h2, _⟩ <;> omega
          exact le_trans hv1 (H.degree_le_maxDegree v)
        let H' := H.contractEdge s(v, w)
        have hcard' : Fintype.card (Quotient (edgeSetoid s(v, w))) < n := by
          have := hadj.card_quotient_edgeSetoid_add_one; omega
        have hH'_bound : H'.tToneChromaticNumber 2 ≤ f H.maxDegree :=
          le_trans (ih _ hcard' _ H' rfl (hHo.of_isMinor hadj.isMinor_contractEdge))
            (hf_mono (maxDegree_contractEdge_le hadj hsum_deg))
        have h2nd : #(secondNeighborFinset H v) ≤ H.maxDegree + 2 := by
          have hw_mem : w ∈ H.neighborFinset v := (H.mem_neighborFinset v w).mpr hadj
          have hsplit : ∑ u ∈ H.neighborFinset v, (H.degree u - 1) =
              (H.degree w - 1) + ∑ u ∈ (H.neighborFinset v).erase w, (H.degree u - 1) :=
            (Finset.add_sum_erase (H.neighborFinset v) (fun u ↦ H.degree u - 1) hw_mem).symm
          have herase_sum : ∑ u ∈ (H.neighborFinset v).erase w, (H.degree u - 1) ≤
              (H.degree v - 1) * (H.maxDegree - 1) := by
            calc
              ∑ u ∈ (H.neighborFinset v).erase w, (H.degree u - 1)
                ≤ ∑ _u ∈ (H.neighborFinset v).erase w, (H.maxDegree - 1) :=
                  Finset.sum_le_sum fun u _ ↦ Nat.sub_le_sub_right (H.degree_le_maxDegree u) 1
              _ = (H.degree v - 1) * (H.maxDegree - 1) := by
                  simp [Finset.card_erase_of_mem hw_mem, H.card_neighborFinset_eq_degree]
          have hbound : (H.degree w - 1) + (H.degree v - 1) * (H.maxDegree - 1) ≤
              H.maxDegree + 2 := by
            rcases hdeg with hv1 | ⟨hv2, hw4⟩
            · have := H.degree_le_maxDegree w; rw [hv1]; omega
            · rw [hv2]; omega
          exact (card_secondNeighborFinset_le_sum H v).trans
            (hsplit.trans_le ((Nat.add_le_add_left herase_sum _).trans hbound))
        have hch_gt : H.maxDegree + 2 < (f H.maxDegree - 2 * H.degree v).choose 2 := by
          have h1 : H.maxDegree + 2 < (f H.maxDegree - 4).choose 2 := by
            refine lt_choose_two_sub_of_floor_le ?_
            have hEq :
                Real.sqrt (2 * ((H.maxDegree + 2 : ℕ) : ℝ) + 1 / 4) + ((4 : ℕ) : ℝ) + 3 / 2 =
                  Real.sqrt (2 * (H.maxDegree : ℝ) + 17 / 4) + 11 / 2 := by
              push_cast; ring_nf
            rw [hEq]
          exact lt_of_lt_of_le h1 (Nat.choose_le_choose 2 (by omega))
        exact H.tToneChromaticNumber_le
          (isTToneColorable_two_of_contractEdge_extend hadj
            (H'.tToneChromaticNumber_le_iff.mp hH'_bound) (lt_of_le_of_lt h2nd hch_gt))
      · have hbot : H = ⊥ := by
          ext u v; simp only [bot_adj, iff_false]; exact fun hadj ↦ hedge ⟨u, v, hadj⟩
        refine le_trans (tToneChromaticNumber_two_le_two_of_eq_bot hbot) ?_
        rw [Nat.le_floor_iff (by positivity)]
        linarith [Real.sqrt_nonneg (2 * (H.maxDegree : ℝ) + 17 / 4)]
  have h2 : G.tToneChromaticNumber 2 ≤ ⌊Real.sqrt (2 * (G.maxDegree : ℝ)) + 33 / 5⌋₊ := by
    by_cases hΔ0 : G.maxDegree = 0
    · refine le_trans (tToneChromaticNumber_two_le_two_of_eq_bot (eq_bot_of_maxDegree_eq_zero hΔ0))
        ?_
      rw [hΔ0, Nat.le_floor_iff (by positivity)]; norm_num
    · exact le_trans h1 (thm3_3_outerplanar_bound_le (by omega))
  exact ⟨h1, h2⟩

end OuterplanarBounds

end Papers.arxiv_2212_00610
