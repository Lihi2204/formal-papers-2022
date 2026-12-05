module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Damnjanović and Dragan Stevanović,
   "Greedy trees have minimum Sombor indices", arXiv:2211.05559v1,
   https://arxiv.org/abs/2211.05559v1 (Publ. Inst. Math. 113 (2023) 57-65;
   DOI: 10.2298/PIM2327057D). Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeSwitch
public import Papers.arxiv_2211_05559.PseudoSombor

/-!
# Greedy Trees Attain the Minimum Sombor Index

This module formalizes Section 3 and the main theorem of Ivan Damnjanović and Dragan Stevanović,
*"Greedy trees have minimum Sombor indices"* (`arXiv:2211.05559`), under standard Lean axioms:

1. **Two-edge switching criterion for the pseudo-Sombor index
   (`Papers.«arxiv-2211.05559».edgeSwitch_mem_treesWithDegreeSeq`,
   `Papers.«arxiv-2211.05559».pseudoSomborIndex_edgeSwitch_lt_iff`,
   `Papers.«arxiv-2211.05559».edgeSwitch_mem_and_pseudoSomborIndex_lt_iff`)**: if
   `T ∈ treesWithDegreeSeq d` admits a tree-preserving two-edge switch on four distinct vertices
   `u, v, w, t`, the switched tree remains in `treesWithDegreeSeq d` and strictly decreases
   `pseudoSomborIndex` if and only if
   `0 < (vertexScore d T u - vertexScore d T t) * (vertexScore d T w - vertexScore d T v)`.
2. **Elimination of level and sibling-child score inversions
   (`Papers.«arxiv-2211.05559».exists_pseudoSomborIndex_lt_of_dist_lt_of_vertexScore_lt`,
   `Papers.«arxiv-2211.05559».not_isLeast_pseudoSomborValues_of_dist_lt_of_vertexScore_lt`,
   `Papers.«arxiv-2211.05559».exists_pseudoSomborIndex_lt_of_dist_eq_of_isChild`,
   `Papers.«arxiv-2211.05559».not_isLeast_pseudoSomborValues_of_dist_eq_of_isChild`)**: any tree in
   `treesWithDegreeSeq d` with a cross-level score inversion or a same-level parent-child score
   inversion admits a degree-preserving tree switch that strictly lowers `pseudoSomborIndex`.
3. **Uniqueness of the pseudo-Sombor minimizer and global Sombor optimality of the greedy tree
   (`Papers.«arxiv-2211.05559».eq_greedyTree_of_isLeast_pseudoSomborValues`,
   `Papers.«arxiv-2211.05559».isLeast_pseudoSomborValues_greedyTree`,
   `Papers.«arxiv-2211.05559».isLeast_pseudoSomborValues_iff_eq_greedyTree`,
   `Papers.«arxiv-2211.05559».isLeast_somborValues_greedyTree`,
   `Papers.«arxiv-2211.05559».somborIndex_greedyTree_le`,
   `Papers.«arxiv-2211.05559».exists_iso_treesWithDegreeSeq_of_multiset_degree_eq`,
   `Papers.«arxiv-2211.05559».somborIndex_greedyTree_le_of_multiset_degree_eq`,
   `Papers.«arxiv-2211.05559».main_theorem_multiset_nonvacuity_witness`)**: `greedyTree d` is the
   unique minimizer of `pseudoSomborIndex` on `treesWithDegreeSeq d`, and consequently attains the
   minimum `somborIndex` among all labeled trees in `treesWithDegreeSeq d` as well as among all
   finite trees on arbitrary vertex types realizing the degree multiset of `d`.

## Main declarations

- `Papers.«arxiv-2211.05559».edgeSwitch_mem_treesWithDegreeSeq`,
  `Papers.«arxiv-2211.05559».pseudoSomborIndex_edgeSwitch_lt_iff`,
  `Papers.«arxiv-2211.05559».edgeSwitch_mem_and_pseudoSomborIndex_lt_iff`
- `Papers.«arxiv-2211.05559».exists_pseudoSomborIndex_lt_of_dist_lt_of_vertexScore_lt`,
  `Papers.«arxiv-2211.05559».not_isLeast_pseudoSomborValues_of_dist_lt_of_vertexScore_lt`
- `Papers.«arxiv-2211.05559».exists_pseudoSomborIndex_lt_of_dist_eq_of_isChild`,
  `Papers.«arxiv-2211.05559».not_isLeast_pseudoSomborValues_of_dist_eq_of_isChild`
- `Papers.«arxiv-2211.05559».eq_greedyTree_of_isLeast_pseudoSomborValues`,
  `Papers.«arxiv-2211.05559».isLeast_pseudoSomborValues_greedyTree`,
  `Papers.«arxiv-2211.05559».isLeast_pseudoSomborValues_iff_eq_greedyTree`
- `Papers.«arxiv-2211.05559».isLeast_somborValues_greedyTree`,
  `Papers.«arxiv-2211.05559».somborIndex_greedyTree_le`,
  `Papers.«arxiv-2211.05559».exists_iso_treesWithDegreeSeq_of_multiset_degree_eq`,
  `Papers.«arxiv-2211.05559».somborIndex_greedyTree_le_of_multiset_degree_eq`,
  `Papers.«arxiv-2211.05559».main_theorem_multiset_nonvacuity_witness`

## Source correspondence

Corresponds to Section 1 (`\label{main_theorem}`, lines 118–121, 172–175) and Section 3
(`\label{main_section}`, lines 311–500) of `arXiv:2211.05559`:
- `\label{switching}` (Lemma 5, lines 328–367): `edgeSwitch_mem_treesWithDegreeSeq`,
  `pseudoSomborIndex_edgeSwitch_lt_iff`, and `edgeSwitch_mem_and_pseudoSomborIndex_lt_iff`.
- `\label{main_lemma_1}` (Lemma 6, lines 373–444):
  `exists_pseudoSomborIndex_lt_of_dist_lt_of_vertexScore_lt` and
  `not_isLeast_pseudoSomborValues_of_dist_lt_of_vertexScore_lt`.
- `\label{main_lemma_2}` (Lemma 7, lines 451–473):
  `exists_pseudoSomborIndex_lt_of_dist_eq_of_isChild` and
  `not_isLeast_pseudoSomborValues_of_dist_eq_of_isChild`.
- `\label{main_section}` (uniqueness of the pseudo-Sombor minimizer, lines 475–484):
  `eq_greedyTree_of_isLeast_pseudoSomborValues`, `isLeast_pseudoSomborValues_greedyTree`, and
  `isLeast_pseudoSomborValues_iff_eq_greedyTree`.
- `\label{main_theorem}` (Theorem 1 and isomorphism-invariant degree-multiset corollary, lines
  118–121, 172–175, 487–500): `isLeast_somborValues_greedyTree`, `somborIndex_greedyTree_le`,
  `exists_iso_treesWithDegreeSeq_of_multiset_degree_eq`,
  `somborIndex_greedyTree_le_of_multiset_degree_eq`, and
  `main_theorem_multiset_nonvacuity_witness`.
-/

public section

open SimpleGraph
open scoped Finset

namespace Papers.arxiv_2211_05559

/-! ### 1. Pseudo-Sombor Two-Edge Switching Criterion -/

section SwitchingCriterion

private lemma four_distinct_extract {V : Type*} {u v w t : V} (hnodup : [u, v, w, t].Nodup) :
    u ≠ w ∧ u ≠ t ∧ v ≠ w ∧ v ≠ t := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  exact ⟨hnodup.1.2.1, hnodup.1.2.2, hnodup.2.1.1, hnodup.2.1.2⟩

private lemma four_le_of_nodup_fin {n : ℕ} {u v w t : Fin n} (hnodup : [u, v, w, t].Nodup) :
    4 ≤ n := by
  have hsub : [u, v, w, t].toFinset ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnodup, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

private lemma sqrt_sum_switch_pos_iff {a b c e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    0 < Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + e ^ 2) -
        Real.sqrt (a ^ 2 + c ^ 2) - Real.sqrt (b ^ 2 + e ^ 2) ↔
      0 < (a - e) * (c - b) := by
  let A : ℝ := a ^ 2 + b ^ 2
  let B : ℝ := c ^ 2 + e ^ 2
  let C : ℝ := a ^ 2 + c ^ 2
  let D : ℝ := b ^ 2 + e ^ 2
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hC : 0 ≤ C := by positivity
  have hD : 0 ≤ D := by positivity
  have hCD_nn : 0 ≤ Real.sqrt C + Real.sqrt D := by positivity
  have hAB_nn : 0 ≤ Real.sqrt A + Real.sqrt B := by positivity
  have hmulCD_nn : 0 ≤ Real.sqrt C * Real.sqrt D := by positivity
  have hmulAB_nn : 0 ≤ Real.sqrt A * Real.sqrt B := by positivity
  have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
  have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
  have hsqC : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC
  have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
  have hsum_eq : A + B = C + D := by ring
  have hstep1 : 0 < Real.sqrt A + Real.sqrt B - Real.sqrt C - Real.sqrt D ↔
      Real.sqrt C + Real.sqrt D < Real.sqrt A + Real.sqrt B := by
    constructor <;> intro h <;> linarith
  have hstep2 : Real.sqrt C + Real.sqrt D < Real.sqrt A + Real.sqrt B ↔
      (Real.sqrt C + Real.sqrt D) ^ 2 < (Real.sqrt A + Real.sqrt B) ^ 2 := by
    constructor
    · intro h; nlinarith
    · intro h; by_contra! hle; nlinarith
  have hstep3 : (Real.sqrt C + Real.sqrt D) ^ 2 < (Real.sqrt A + Real.sqrt B) ^ 2 ↔
      Real.sqrt C * Real.sqrt D < Real.sqrt A * Real.sqrt B := by
    have hexp1 : (Real.sqrt A + Real.sqrt B) ^ 2 = A + B + 2 * (Real.sqrt A * Real.sqrt B) := by
      nlinarith
    have hexp2 : (Real.sqrt C + Real.sqrt D) ^ 2 = C + D + 2 * (Real.sqrt C * Real.sqrt D) := by
      nlinarith
    rw [hexp1, hexp2, hsum_eq]
    constructor <;> intro h <;> linarith
  have hstep4 : Real.sqrt C * Real.sqrt D < Real.sqrt A * Real.sqrt B ↔ C * D < A * B := by
    have hp1 : (Real.sqrt C * Real.sqrt D) ^ 2 = C * D := by rw [mul_pow, hsqC, hsqD]
    have hp2 : (Real.sqrt A * Real.sqrt B) ^ 2 = A * B := by rw [mul_pow, hsqA, hsqB]
    constructor
    · intro h; nlinarith
    · intro h; by_contra! hle; nlinarith
  have hstep5 : C * D < A * B ↔ 0 < (a + e) * (c + b) * ((a - e) * (c - b)) := by
    have hident : A * B - C * D = (a + e) * (c + b) * ((a - e) * (c - b)) := by
      dsimp only [A, B, C, D]; ring
    constructor <;> intro h <;> linarith
  have hpos_sum : 0 < (a + e) * (c + b) := by positivity
  exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans
    (hstep5.trans (mul_pos_iff_of_pos_left hpos_sum)))))

/-- A tree-preserving two-edge switch on four distinct vertices of `T ∈ treesWithDegreeSeq d`
produces a tree in `treesWithDegreeSeq d`. -/
theorem edgeSwitch_mem_treesWithDegreeSeq {n : ℕ} {d : Fin n → ℕ} {T : SimpleGraph (Fin n)}
    (hT : T ∈ treesWithDegreeSeq d) {u v w t : Fin n} (hnodup : [u, v, w, t].Nodup)
    (huv : T.Adj u v) (hwt : T.Adj w t) (hnuw : ¬ T.Adj u w) (hnvt : ¬ T.Adj v t)
    (hT₁ : (T.edgeSwitch u v w t).IsTree) :
    T.edgeSwitch u v w t ∈ treesWithDegreeSeq d := by
  obtain ⟨huw, hut, hvw, hvt⟩ := four_distinct_extract hnodup
  rw [mem_treesWithDegreeSeq]
  refine ⟨hT₁, fun x ↦ ?_⟩
  rw [T.ncard_neighborSet_edgeSwitch huw hut hvw hvt huv hwt hnuw hnvt x]
  exact (mem_treesWithDegreeSeq.mp hT).2 x

/-- Exact sign criterion for `pseudoSomborIndex` decrease under a valid four-vertex two-edge switch
on `T ∈ treesWithDegreeSeq d`. -/
theorem pseudoSomborIndex_edgeSwitch_lt_iff {n : ℕ} {d : Fin n → ℕ}
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T ∈ treesWithDegreeSeq d)
    {u v w t : Fin n} [DecidableRel (T.edgeSwitch u v w t).Adj] (hnodup : [u, v, w, t].Nodup)
    (huv : T.Adj u v) (hwt : T.Adj w t) (hnuw : ¬ T.Adj u w) (hnvt : ¬ T.Adj v t) :
    pseudoSomborIndex d (T.edgeSwitch u v w t) < pseudoSomborIndex d T ↔
      0 < (vertexScore d T u - vertexScore d T t) * (vertexScore d T w - vertexScore d T v) := by
  obtain ⟨huw, hut, hvw, hvt⟩ := four_distinct_extract hnodup
  have hn2 : 2 ≤ n := by have := four_le_of_nodup_fin hnodup; omega
  have hscr_eq : ∀ x : Fin n, vertexScore d (T.edgeSwitch u v w t) x = vertexScore d T x :=
    fun x ↦ by
      rw [vertexScore_def, vertexScore_def,
        T.degree_edgeSwitch huw hut hvw hvt huv hwt hnuw hnvt x]
  let f : Fin n → Fin n → ℝ :=
    fun a b ↦ Real.sqrt (vertexScore d T a ^ 2 + vertexScore d T b ^ 2)
  have hf : ∀ a b, f a b = f b a := fun a b ↦ by dsimp only [f]; rw [add_comm]
  have hT_eq : pseudoSomborIndex d T = T.edgeWeightSum f hf := pseudoSomborIndex_def d T
  have hT₁_eq : pseudoSomborIndex d (T.edgeSwitch u v w t) =
      (T.edgeSwitch u v w t).edgeWeightSum f hf := by
    rw [pseudoSomborIndex_def]
    exact (T.edgeSwitch u v w t).edgeWeightSum_congr _ hf fun a b _ ↦ by
      dsimp only [f]; rw [hscr_eq a, hscr_eq b]
  have hdiff : pseudoSomborIndex d T - pseudoSomborIndex d (T.edgeSwitch u v w t) =
      f u v + f w t - f u w - f v t := by
    rw [hT_eq, hT₁_eq]
    exact T.edgeWeightSum_sub_edgeWeightSum_edgeSwitch huw hut hvw hvt huv hwt hnuw hnvt f hf
  rw [← sub_pos (a := pseudoSomborIndex d T), hdiff]
  exact sqrt_sum_switch_pos_iff (vertexScore_pos hn2 hT u) (vertexScore_pos hn2 hT v)
    (vertexScore_pos hn2 hT w) (vertexScore_pos hn2 hT t)

/-- Combined two-edge switching theorem on `treesWithDegreeSeq d`: a tree-preserving valid
four-vertex switch stays in `treesWithDegreeSeq d` and strictly decreases `pseudoSomborIndex` iff
`0 < (vertexScore d T u - vertexScore d T t) * (vertexScore d T w - vertexScore d T v)`. -/
theorem edgeSwitch_mem_and_pseudoSomborIndex_lt_iff {n : ℕ} {d : Fin n → ℕ}
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T ∈ treesWithDegreeSeq d)
    {u v w t : Fin n} [DecidableRel (T.edgeSwitch u v w t).Adj] (hnodup : [u, v, w, t].Nodup)
    (huv : T.Adj u v) (hwt : T.Adj w t) (hnuw : ¬ T.Adj u w) (hnvt : ¬ T.Adj v t)
    (hT₁ : (T.edgeSwitch u v w t).IsTree) :
    T.edgeSwitch u v w t ∈ treesWithDegreeSeq d ∧
      (pseudoSomborIndex d (T.edgeSwitch u v w t) < pseudoSomborIndex d T ↔
        0 < (vertexScore d T u - vertexScore d T t) *
          (vertexScore d T w - vertexScore d T v)) :=
  ⟨edgeSwitch_mem_treesWithDegreeSeq hT hnodup huv hwt hnuw hnvt hT₁,
    pseudoSomborIndex_edgeSwitch_lt_iff hT hnodup huv hwt hnuw hnvt⟩

end SwitchingCriterion

/-! ### 2. Eliminating Cross-Level and Same-Level Score Inversions -/

section InversionElimination

private lemma nodup_four_of_switch_conds {V : Type*} {a b c e : V}
    (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e)
    (hab : a ≠ b) (hce : c ≠ e) : [a, b, c, e].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨⟨hab, hac, hae⟩, ⟨hbc, hbe⟩, hce, not_false, List.nodup_nil⟩

private lemma exists_isChild_of_two_le_degree {n : ℕ} [NeZero n] {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (hT : T.IsTree) {u : Fin n} (hdeg : 2 ≤ T.degree u) :
    ∃ ε : Fin n, hT.IsChild 0 u ε := by
  let p : Fin n := hT.rootParent 0 u
  have hcard : 1 ≤ #((T.neighborFinset u).erase p) := by
    have hpred := Finset.pred_card_le_card_erase (s := T.neighborFinset u) (a := p)
    rw [T.card_neighborFinset_eq_degree] at hpred
    omega
  obtain ⟨ε, hε⟩ := Finset.card_pos.mp (by omega : 0 < #((T.neighborFinset u).erase p))
  obtain ⟨hε_ne_p, hε_nbhd⟩ := Finset.mem_erase.mp hε
  have hadj : T.Adj u ε := (T.mem_neighborFinset u ε).mp hε_nbhd
  rcases (hT.adj_iff_isChild_or_isChild (o := (0 : Fin n))).mp hadj with hc | hc
  · exact ⟨ε, hc⟩
  · exact absurd ((hT.isChild_iff_rootParent_eq 0 ε u).mp hc).2.symm hε_ne_p

/-- If `T ∈ treesWithDegreeSeq d` (for nonincreasing `d`) contains vertices `α, β` with
`T.dist 0 β < T.dist 0 α` and `vertexScore d T β < vertexScore d T α`, then some tree
`T₁ ∈ treesWithDegreeSeq d` has strictly smaller `pseudoSomborIndex`. -/
theorem exists_pseudoSomborIndex_lt_of_dist_lt_of_vertexScore_lt {n : ℕ} [NeZero n]
    {d : Fin n → ℕ} (hd : Antitone d) {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T ∈ treesWithDegreeSeq d) {α β : Fin n} (hdist : T.dist 0 β < T.dist 0 α)
    (hscr : vertexScore d T β < vertexScore d T α) :
    ∃ (T₁ : SimpleGraph (Fin n)) (_ : DecidableRel T₁.Adj),
      T₁ ∈ treesWithDegreeSeq d ∧ pseudoSomborIndex d T₁ < pseudoSomborIndex d T := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ b a : Fin n, T.dist 0 b = k ∧ k < T.dist 0 a ∧ vertexScore d T b < vertexScore d T a
  have hexP : ∃ k, P k := ⟨T.dist 0 β, β, α, rfl, hdist, hscr⟩
  let j : ℕ := Nat.find hexP
  obtain ⟨β', α', hdβ', hdα', hscr'⟩ := Nat.find_spec hexP
  have hsAnti : StrictAnti (vertexScore d T) := strictAnti_vertexScore hd hT
  have hmin_level : ∀ u v : Fin n,
      T.dist 0 u < j → T.dist 0 u < T.dist 0 v → vertexScore d T v < vertexScore d T u := by
    intro u v hdu hduv
    rcases lt_trichotomy (vertexScore d T v) (vertexScore d T u) with hlt | heq | hgt
    · exact hlt
    · exact absurd (hsAnti.injective heq) fun hvu ↦ hduv.ne' (congrArg (T.dist 0) hvu)
    · exact False.elim (Nat.find_min hexP hdu ⟨u, v, rfl, hduv, hgt⟩)
  have hj_pos : 1 ≤ j := by
    by_contra hj0
    have hj_eq : j = 0 := by omega
    have hβ'0 : β' = 0 :=
      ((hT.1.connected 0 β').dist_eq_zero_iff.mp (hdβ'.trans hj_eq)).symm
    subst hβ'0
    exact not_le_of_gt hscr' (hsAnti.antitone (Fin.zero_le α'))
  have hβ'0 : β' ≠ 0 := fun h ↦ by rw [h, dist_self] at hdβ'; omega
  let γ : Fin n := hT.1.rootParent 0 β'
  have hβ'_child : hT.1.IsChild 0 γ β' :=
    (hT.1.isChild_iff_rootParent_eq 0 γ β').mpr ⟨hβ'0, rfl⟩
  have hdγ_step : T.dist 0 β' = T.dist 0 γ + 1 :=
    (hT.1.isChild_iff_adj_and_dist_eq.mp hβ'_child).2
  have hdγ_lt_j : T.dist 0 γ < j := by omega
  by_cases hanc : hT.1.IsAncestor 0 β' α'
  · have hβ'α' : β' ≠ α' := fun h ↦ by rw [h] at hdβ'; omega
    obtain ⟨c, ⟨hc_child, -⟩, -⟩ :=
      (hT.1.mem_sector_ne_iff_existsUnique_child (o := (0 : Fin n)) (u := β') (v := α')).mp
        ⟨hanc, hβ'α'.symm⟩
    have hdc_step : T.dist 0 c = T.dist 0 β' + 1 :=
      (hT.1.isChild_iff_adj_and_dist_eq.mp hc_child).2
    have hγc_ne : γ ≠ c := fun h ↦ by rw [h] at hdγ_step; omega
    have hdeg_β' : 2 ≤ T.degree β' := by
      rw [← T.card_neighborFinset_eq_degree, ← Finset.card_pair hγc_ne]
      refine Finset.card_le_card fun x hx ↦ ?_
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (T.mem_neighborFinset β' γ).mpr hβ'_child.adj.symm
      · rw [Finset.mem_singleton.mp hx']
        exact (T.mem_neighborFinset β' c).mpr hc_child.adj
    have hα'_lt_β' : α' < β' := (vertexScore_lt_vertexScore_iff hd hT).mp hscr'
    have hdeg_eq := (mem_treesWithDegreeSeq_iff_degree.mp hT).2
    have hdeg_α' : 2 ≤ T.degree α' := by
      have hle_d : d β' ≤ d α' := hd hα'_lt_β'.le
      rw [hdeg_eq β'] at hdeg_β'
      rw [hdeg_eq α']
      omega
    obtain ⟨ε, hε_child⟩ := exists_isChild_of_two_le_degree hT.1 hdeg_α'
    have hdε_step : T.dist 0 ε = T.dist 0 α' + 1 :=
      (hT.1.isChild_iff_adj_and_dist_eq.mp hε_child).2
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, htree⟩ :=
      hT.1.edgeSwitch_of_isAncestor_of_isChild hanc hβ'α' hβ'_child hε_child
    have hnodup : [α', ε, γ, β'].Nodup :=
      nodup_four_of_switch_conds h1 h2 h3 h4 h5.ne h6.ne
    let T₁ := T.edgeSwitch α' ε γ β'
    refine ⟨T₁, inferInstance,
      edgeSwitch_mem_treesWithDegreeSeq hT hnodup h5 h6 h7 h8 htree, ?_⟩
    rw [pseudoSomborIndex_edgeSwitch_lt_iff hT hnodup h5 h6 h7 h8]
    have hscr_εγ : vertexScore d T ε < vertexScore d T γ :=
      hmin_level γ ε hdγ_lt_j (by omega)
    exact mul_pos (sub_pos.mpr hscr') (sub_pos.mpr hscr_εγ)
  · have hα'0 : α' ≠ 0 := fun h ↦ by rw [h, dist_self] at hdα'; omega
    let δ : Fin n := hT.1.rootParent 0 α'
    have hα'_child : hT.1.IsChild 0 δ α' :=
      (hT.1.isChild_iff_rootParent_eq 0 δ α').mpr ⟨hα'0, rfl⟩
    have hdδ_step : T.dist 0 α' = T.dist 0 δ + 1 :=
      (hT.1.isChild_iff_adj_and_dist_eq.mp hα'_child).2
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, htree⟩ :=
      hT.1.edgeSwitch_of_dist_lt_of_not_isAncestor (hdβ'.trans_lt hdα') hβ'_child hα'_child hanc
    have hnodup : [α', δ, γ, β'].Nodup :=
      nodup_four_of_switch_conds h1 h2 h3 h4 h5.ne h6.ne
    let T₁ := T.edgeSwitch α' δ γ β'
    refine ⟨T₁, inferInstance,
      edgeSwitch_mem_treesWithDegreeSeq hT hnodup h5 h6 h7 h8 htree, ?_⟩
    rw [pseudoSomborIndex_edgeSwitch_lt_iff hT hnodup h5 h6 h7 h8]
    have hscr_δγ : vertexScore d T δ < vertexScore d T γ :=
      hmin_level γ δ hdγ_lt_j (by omega)
    exact mul_pos (sub_pos.mpr hscr') (sub_pos.mpr hscr_δγ)

/-- No tree in `treesWithDegreeSeq d` (with nonincreasing `d`) containing a cross-level score
inversion can attain the minimum `pseudoSomborIndex`. -/
theorem not_isLeast_pseudoSomborValues_of_dist_lt_of_vertexScore_lt {n : ℕ} [NeZero n]
    {d : Fin n → ℕ} (hd : Antitone d) {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T ∈ treesWithDegreeSeq d) {α β : Fin n} (hdist : T.dist 0 β < T.dist 0 α)
    (hscr : vertexScore d T β < vertexScore d T α) :
    ¬ IsLeast (pseudoSomborValues d : Set ℝ) (pseudoSomborIndex d T) := by
  intro hmin
  obtain ⟨T₁, inst₁, hT₁, hlt⟩ :=
    exists_pseudoSomborIndex_lt_of_dist_lt_of_vertexScore_lt hd hT hdist hscr
  have hle : pseudoSomborIndex d T ≤ @pseudoSomborIndex n d T₁ inst₁ :=
    @isLeast_pseudoSomborValues_iff n d T _ hT |>.mp hmin T₁ hT₁
  linarith

/-- If `T ∈ treesWithDegreeSeq d` has two vertices `α, β` at equal root distance with
`vertexScore d T β < vertexScore d T α` and children `γ` of `α` and `δ` of `β` satisfying
`vertexScore d T γ < vertexScore d T δ`, then swapping `{α, γ}` and `{β, δ}` yields a tree in
`treesWithDegreeSeq d` with strictly smaller `pseudoSomborIndex`. -/
theorem exists_pseudoSomborIndex_lt_of_dist_eq_of_isChild {n : ℕ} [NeZero n]
    {d : Fin n → ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T ∈ treesWithDegreeSeq d) {α β γ δ : Fin n}
    (hdist : T.dist 0 α = T.dist 0 β) (hscr_ab : vertexScore d T β < vertexScore d T α)
    (hγ : hT.1.IsChild 0 α γ) (hδ : hT.1.IsChild 0 β δ)
    (hscr_gd : vertexScore d T γ < vertexScore d T δ) :
    ∃ (T₁ : SimpleGraph (Fin n)) (_ : DecidableRel T₁.Adj),
      T₁ ∈ treesWithDegreeSeq d ∧ pseudoSomborIndex d T₁ < pseudoSomborIndex d T := by
  classical
  have hne : α ≠ β := fun h ↦ hscr_ab.ne (congrArg (vertexScore d T) h.symm)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, htree⟩ :=
    hT.1.edgeSwitch_of_dist_eq_of_isChild hdist hne hγ hδ
  have hnodup : [α, γ, δ, β].Nodup :=
    nodup_four_of_switch_conds h1 h2 h3 h4 h5.ne h6.ne
  let T₁ := T.edgeSwitch α γ δ β
  refine ⟨T₁, inferInstance,
    edgeSwitch_mem_treesWithDegreeSeq hT hnodup h5 h6 h7 h8 htree, ?_⟩
  rw [pseudoSomborIndex_edgeSwitch_lt_iff hT hnodup h5 h6 h7 h8]
  exact mul_pos (sub_pos.mpr hscr_ab) (sub_pos.mpr hscr_gd)

/-- No tree in `treesWithDegreeSeq d` with a same-level parent-child score inversion can attain
the minimum `pseudoSomborIndex`. -/
theorem not_isLeast_pseudoSomborValues_of_dist_eq_of_isChild {n : ℕ} [NeZero n]
    {d : Fin n → ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T ∈ treesWithDegreeSeq d) {α β γ δ : Fin n}
    (hdist : T.dist 0 α = T.dist 0 β) (hscr_ab : vertexScore d T β < vertexScore d T α)
    (hγ : hT.1.IsChild 0 α γ) (hδ : hT.1.IsChild 0 β δ)
    (hscr_gd : vertexScore d T γ < vertexScore d T δ) :
    ¬ IsLeast (pseudoSomborValues d : Set ℝ) (pseudoSomborIndex d T) := by
  intro hmin
  obtain ⟨T₁, inst₁, hT₁, hlt⟩ :=
    exists_pseudoSomborIndex_lt_of_dist_eq_of_isChild hT hdist hscr_ab hγ hδ hscr_gd
  have hle : pseudoSomborIndex d T ≤ @pseudoSomborIndex n d T₁ inst₁ :=
    @isLeast_pseudoSomborValues_iff n d T _ hT |>.mp hmin T₁ hT₁
  linarith

end InversionElimination

/-! ### 3. Uniqueness of the Pseudo-Sombor Minimizer and Main Sombor Optimality Theorem -/

section GreedyOptimality

/-- Every minimizer of `pseudoSomborIndex` over `treesWithDegreeSeq d` (for nonincreasing `d`)
coincides with `SimpleGraph.greedyTree d`. -/
theorem eq_greedyTree_of_isLeast_pseudoSomborValues {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d)
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T ∈ treesWithDegreeSeq d)
    (hmin : IsLeast (pseudoSomborValues d : Set ℝ) (pseudoSomborIndex d T)) :
    T = greedyTree d := by
  rcases n with _ | _ | m
  · rw [treesWithDegreeSeq_eq_empty_of_isEmpty] at hT
    exact False.elim hT
  · have _ : Subsingleton (Fin (0 + 1)) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    have _ : Nonempty (Fin (0 + 1)) := ⟨0⟩
    have hT_bot : T = ⊥ := (mem_treesWithDegreeSeq_of_subsingleton.mp hT).1
    have hG_bot : greedyTree d = ⊥ :=
      (mem_treesWithDegreeSeq_of_subsingleton.mp (greedyTree_mem_treesWithDegreeSeq hd ⟨T, hT⟩)).1
    exact hT_bot.trans hG_bot.symm
  · have hn : 2 ≤ m + 2 := by omega
    let _ : NeZero (m + 2) := ⟨by omega⟩
    refine eq_greedyTree_of_level_and_child_order hn hd hT ?_ ?_
    · intro α β hdist
      by_contra hnot
      have hle : α ≤ β := le_of_not_gt hnot
      have hlt : α < β := lt_of_le_of_ne hle fun h ↦ by subst h; exact hdist.ne rfl
      have hscr : vertexScore d T β < vertexScore d T α :=
        (vertexScore_lt_vertexScore_iff hd hT).mpr hlt
      exact not_isLeast_pseudoSomborValues_of_dist_lt_of_vertexScore_lt hd hT hdist hscr hmin
    · intro α β γ δ hdist hαβ hγ hδ
      by_contra hnot
      have hle : δ ≤ γ := le_of_not_gt hnot
      have hne_δγ : δ ≠ γ := fun h ↦ by
        subst h
        exact hαβ.ne (hγ.unique_parent hδ)
      have hscr_ab : vertexScore d T β < vertexScore d T α :=
        (vertexScore_lt_vertexScore_iff hd hT).mpr hαβ
      have hscr_gd : vertexScore d T γ < vertexScore d T δ :=
        (vertexScore_lt_vertexScore_iff hd hT).mpr (lt_of_le_of_ne hle hne_δγ)
      exact not_isLeast_pseudoSomborValues_of_dist_eq_of_isChild
        hT hdist hscr_ab hγ hδ hscr_gd hmin

/-- Whenever `d : Fin n → ℕ` is nonincreasing and `treesWithDegreeSeq d` is nonempty,
`greedyTree d` attains the minimum `pseudoSomborIndex` over `treesWithDegreeSeq d`. -/
theorem isLeast_pseudoSomborValues_greedyTree {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d)
    (hne : (treesWithDegreeSeq d).Nonempty) [DecidableRel (greedyTree d).Adj] :
    IsLeast (pseudoSomborValues d : Set ℝ) (pseudoSomborIndex d (greedyTree d)) := by
  have hs : (pseudoSomborValues d).Nonempty := pseudoSomborValues_nonempty hne
  let m : ℝ := (pseudoSomborValues d).min' hs
  have hm_least : IsLeast (pseudoSomborValues d : Set ℝ) m :=
    ⟨Finset.min'_mem _ hs, fun _ hx ↦ Finset.min'_le _ _ hx⟩
  obtain ⟨T, instT, hT, hm_eq⟩ := mem_pseudoSomborValues_iff.mp (Finset.min'_mem _ hs)
  have hT_least :
      IsLeast (pseudoSomborValues d : Set ℝ) (@pseudoSomborIndex n d T instT) :=
    hm_eq.symm ▸ hm_least
  have hTeq : T = greedyTree d :=
    @eq_greedyTree_of_isLeast_pseudoSomborValues n d hd T instT hT hT_least
  subst hTeq
  exact congrArg (IsLeast (pseudoSomborValues d : Set ℝ))
    (pseudoSomborIndex_congr_decidable d (greedyTree d) instT _) ▸ hT_least

/-- A tree `T ∈ treesWithDegreeSeq d` (for nonincreasing `d`) attains the minimum
`pseudoSomborIndex` over `treesWithDegreeSeq d` if and only if `T = greedyTree d`. -/
theorem isLeast_pseudoSomborValues_iff_eq_greedyTree {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d)
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T ∈ treesWithDegreeSeq d) :
    IsLeast (pseudoSomborValues d : Set ℝ) (pseudoSomborIndex d T) ↔ T = greedyTree d := by
  refine ⟨eq_greedyTree_of_isLeast_pseudoSomborValues hd hT, fun heq ↦ ?_⟩
  have hne : (treesWithDegreeSeq d).Nonempty := ⟨T, hT⟩
  subst heq
  exact isLeast_pseudoSomborValues_greedyTree hd hne

/-- For any `n : ℕ` and any nonincreasing degree sequence `d : Fin n → ℕ` with
`(treesWithDegreeSeq d).Nonempty`, the greedy tree `greedyTree d` attains the minimum Sombor index
in `treesWithDegreeSeq d`. -/
theorem isLeast_somborValues_greedyTree {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d)
    (hne : (treesWithDegreeSeq d).Nonempty) [DecidableRel (greedyTree d).Adj] :
    IsLeast (somborValues d : Set ℝ) (greedyTree d).somborIndex :=
  isLeast_somborValues_of_isLeast_pseudoSomborValues
    (greedyTree_mem_treesWithDegreeSeq hd hne)
    (isLeast_pseudoSomborValues_greedyTree hd hne)

/-- Pairwise Sombor optimality of `greedyTree d`: for every nonincreasing `d : Fin n → ℕ` and every
tree `T ∈ treesWithDegreeSeq d`, `(greedyTree d).somborIndex ≤ T.somborIndex`. -/
theorem somborIndex_greedyTree_le {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d)
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T ∈ treesWithDegreeSeq d)
    [DecidableRel (greedyTree d).Adj] :
    (greedyTree d).somborIndex ≤ T.somborIndex :=
  (isLeast_somborValues_greedyTree hd ⟨T, hT⟩).2 (somborIndex_mem_somborValues hT)

private lemma exists_perm_forall₂_of_map_perm {α β γ : Type*} {g : β → γ} {f : α → γ} :
    ∀ (lb : List β) {la : List α},
      (lb.map g).Perm (la.map f) →
      ∃ la' : List α, la'.Perm la ∧ List.Forall₂ (fun b a ↦ f a = g b) lb la'
  | [], la, hp => by
    simp only [List.map_nil, List.nil_perm, List.map_eq_nil_iff] at hp
    subst hp
    exact ⟨[], List.Perm.nil, List.Forall₂.nil⟩
  | b :: lb_tail, la, hp => by
    have hmem : g b ∈ la.map f := hp.subset (by simp)
    obtain ⟨a, ha_mem, hfab⟩ := List.mem_map.mp hmem
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha_mem
    have hperm_a : (l₁ ++ a :: l₂).Perm (a :: (l₁ ++ l₂)) := List.perm_middle
    have hmap_perm : ((b :: lb_tail).map g).Perm (g b :: (l₁ ++ l₂).map f) := by
      have hp' := hperm_a.map f
      rw [List.map_cons, hfab] at hp'
      exact hp.trans hp'
    have htail_perm : (lb_tail.map g).Perm ((l₁ ++ l₂).map f) :=
      List.Perm.cons_inv hmap_perm
    obtain ⟨la'_tail, hperm_tail, hf2_tail⟩ :=
      exists_perm_forall₂_of_map_perm lb_tail htail_perm
    exact ⟨a :: la'_tail, (hperm_tail.cons a).trans hperm_a.symm,
      List.Forall₂.cons hfab hf2_tail⟩

private noncomputable def equiv_of_nodup_complete_list {α : Type*} (l : List α) (hnd : l.Nodup)
    (hall : ∀ x : α, x ∈ l) : Fin l.length ≃ α :=
  Equiv.ofBijective (fun i : Fin l.length ↦ l[i.val])
    ⟨fun _ _ hij ↦ (List.nodup_iff_injective_getElem.mp hnd) hij,
      fun x ↦ by
        obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp (hall x)
        exact ⟨⟨i, hi⟩, hxi⟩⟩

private lemma equiv_of_nodup_complete_list_apply {α : Type*} (l : List α) (hnd : l.Nodup)
    (hall : ∀ x : α, x ∈ l) (i : Fin l.length) :
    equiv_of_nodup_complete_list l hnd hall i = l[i.val] :=
  Equiv.ofBijective_apply _ _ i

private lemma exists_equiv_of_multiset_map_eq {α β γ : Type*} [Fintype α] [Fintype β]
    {f : α → γ} {g : β → γ}
    (h : (Finset.univ : Finset α).val.map f = (Finset.univ : Finset β).val.map g) :
    ∃ e : β ≃ α, ∀ b : β, f (e b) = g b := by
  classical
  let la : List α := (Finset.univ : Finset α).toList
  let lb : List β := (Finset.univ : Finset β).toList
  have hmap_eq : (lb.map g : Multiset γ) = (la.map f : Multiset γ) := by
    rw [← Multiset.map_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.coe_toList, h]
  have hp : (lb.map g).Perm (la.map f) := Multiset.coe_eq_coe.mp hmap_eq
  obtain ⟨la', hperm, hf2⟩ := exists_perm_forall₂_of_map_perm lb hp
  have hnd_b : lb.Nodup := Finset.nodup_toList _
  have hall_b : ∀ b : β, b ∈ lb := fun b ↦ Finset.mem_toList.mpr (Finset.mem_univ b)
  have hnd_a' : la'.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hall_a' : ∀ a : α, a ∈ la' :=
    fun a ↦ hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ a))
  have hlen : lb.length = la'.length := hf2.length_eq
  let eb : Fin lb.length ≃ β := equiv_of_nodup_complete_list lb hnd_b hall_b
  let ea : Fin la'.length ≃ α := equiv_of_nodup_complete_list la' hnd_a' hall_a'
  let e : β ≃ α := eb.symm.trans ((finCongr hlen).trans ea)
  refine ⟨e, fun b ↦ ?_⟩
  let i : Fin lb.length := eb.symm b
  have hb_eq : lb[i.val] = b := by
    rw [← equiv_of_nodup_complete_list_apply lb hnd_b hall_b i]
    exact eb.apply_symm_apply b
  have hget := (List.forall₂_iff_get.mp hf2).2 i.val i.isLt (hlen ▸ i.isLt)
  rw [List.get_eq_getElem, List.get_eq_getElem, hb_eq] at hget
  simpa only [e, i, Equiv.trans_apply, finCongr_apply, Fin.val_cast, ea,
    equiv_of_nodup_complete_list_apply] using hget

/-- Any finite tree `T` on an arbitrary finite type `V` whose vertex-degree multiset coincides with
that of `d : Fin n → ℕ` is isomorphic to some tree `T₀ ∈ treesWithDegreeSeq d`
(`main.tex`, lines 119–121). -/
theorem exists_iso_treesWithDegreeSeq_of_multiset_degree_eq {V : Type*} [Fintype V] {n : ℕ}
    {d : Fin n → ℕ} (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hdeg : Finset.univ.val.map (fun v ↦ T.degree v) = Finset.univ.val.map d) :
    ∃ T₀ ∈ treesWithDegreeSeq d, Nonempty (T ≃g T₀) := by
  obtain ⟨e, he⟩ := exists_equiv_of_multiset_map_eq hdeg
  let T₀ : SimpleGraph (Fin n) := T.comap e
  have hT_mem : T ∈ treesWithDegreeSeq (fun v ↦ T.degree v) :=
    mem_treesWithDegreeSeq_iff_degree.mpr ⟨hT, fun _ ↦ rfl⟩
  have hT₀_mem : T₀ ∈ treesWithDegreeSeq d := by
    have hcomp : (fun v ↦ T.degree v) ∘ e = d := funext he
    rw [← hcomp]
    exact (comap_mem_treesWithDegreeSeq e).mpr hT_mem
  exact ⟨T₀, hT₀_mem, ⟨(Iso.comap e T).symm⟩⟩

/-- Isomorphism-invariant global Sombor optimality: for any finite tree `T` on an arbitrary finite
type `V` whose vertex-degree multiset coincides with that of a nonincreasing sequence
`d : Fin n → ℕ`, `(greedyTree d).somborIndex ≤ T.somborIndex`. -/
theorem somborIndex_greedyTree_le_of_multiset_degree_eq {V : Type*} [Fintype V] {n : ℕ}
    {d : Fin n → ℕ} (hd : Antitone d) (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hdeg : Finset.univ.val.map (fun v ↦ T.degree v) = Finset.univ.val.map d)
    [DecidableRel (greedyTree d).Adj] :
    (greedyTree d).somborIndex ≤ T.somborIndex := by
  obtain ⟨T₀, hT₀_mem, ⟨φ⟩⟩ := exists_iso_treesWithDegreeSeq_of_multiset_degree_eq T hT hdeg
  let _ : DecidableRel T₀.Adj := Classical.decRel T₀.Adj
  exact (somborIndex_greedyTree_le hd hT₀_mem).trans_eq φ.symm.somborIndex_eq

/-- Unconditional non-degenerate joint-hypothesis witness for
`somborIndex_greedyTree_le_of_multiset_degree_eq` on the non-`Fin` vertex type `Bool × Fin 2`
with degree sequence `d = (2, 2, 1, 1)`. -/
theorem main_theorem_multiset_nonvacuity_witness :
    let d : Fin 4 → ℕ := ![2, 2, 1, 1]
    ∃ (T : SimpleGraph (Bool × Fin 2)) (_ : DecidableRel T.Adj)
      (_ : DecidableRel (greedyTree d).Adj),
      Antitone d ∧
        T.IsTree ∧
        Finset.univ.val.map (fun v ↦ T.degree v) = Finset.univ.val.map d ∧
        (greedyTree d).somborIndex ≤ T.somborIndex := by
  let d : Fin 4 → ℕ := ![2, 2, 1, 1]
  let p : Bool × Fin 2 → Bool × Fin 2 := fun v ↦ if v = (true, 1) then (true, 0) else (false, 0)
  have hp0 : p (false, 0) = (false, 0) := rfl
  have hp : ∀ v : Bool × Fin 2, ∃ k, p^[k] v = (false, 0) := by
    rintro ⟨b, i⟩
    fin_cases b <;> fin_cases i <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
  let T : SimpleGraph (Bool × Fin 2) := graphOfParentMap p
  let _ : DecidableRel T.Adj := fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (p u = v ∨ p v = u)))
  have hT : T.IsTree := isTree_graphOfParentMap hp0 hp
  have hd : Antitone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d]
  have hdeg : Finset.univ.val.map (fun v ↦ T.degree v) = Finset.univ.val.map d := by decide
  let _ : DecidableRel (greedyTree d).Adj := Classical.decRel _
  exact ⟨T, inferInstance, inferInstance, hd, hT, hdeg,
    somborIndex_greedyTree_le_of_multiset_degree_eq hd T hT hdeg⟩

end GreedyOptimality

end Papers.arxiv_2211_05559
