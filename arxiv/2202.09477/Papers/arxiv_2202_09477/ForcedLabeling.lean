module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvaro Carbonero, Dylan Obata, "The
   Integer-Magic Spectra of Trees", arXiv:2202.09477, https://arxiv.org/abs/2202.09477. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MagicLabeling
public import Mathlib.Data.Int.ModEq
public import Papers.arxiv_2202_09477.TreeBranches

import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# The Forced Edge Labeling and Characterization of `h`-Magic Trees

This module formalizes Section 3 (`\section{The Forced Labeling $f$}`) of Carbonero and Obata,
*The Integer-Magic Spectra of Trees* (`arXiv:2202.09477`), on finite simple trees
(`SimpleGraph.IsTree`) with `[Fintype V]`:

1. **Forced weight and forced edge labeling**: defines `forcedWeight hT u m` and the integer edge
   labeling `forcedLabeling hT c₁ : T.EdgeLabeling ℤ`, proving exact evaluation on layer-stepping
   edges, the central bicenter edge in odd-diameter trees, invariance under `c₁` for even-diameter
   trees, and `= 1` on pendant edges.
2. **Telescoping and weighted-degree identities**: proves the branch-sum telescoping identity
   `forcedWeight_add_sum_succ` and exact formulas for `(forcedLabeling hT c₁).weightedDegree` at
   non-center vertices (`= 1`), at the even center, and at both odd center vertices `c₁` (`= 1`)
   and `c₂`.
3. **Forced labeling lemma**: proves that every constant-weighted-degree
   (in particular, every `ZMod h`-magic) edge labeling `ω` with pendant weight `x` satisfies
   `ω e = x * ((forcedLabeling hT c₁ e : ℤ) : ZMod h)` on every edge `e`.
4. **Characterization of `ZMod h`-magic trees and divisibility corollary**: proves the exact
necessary and sufficient conditions for `T.IsMagic (ZMod h)`
   for both even diameter `T.diam = 2 * k` and odd diameter `T.diam = 2 * k + 1`, together with
   the resulting congruence conditions on `x`.

## Main declarations

- `Papers.arxiv_2202_09477.forcedWeight`, `Papers.arxiv_2202_09477.forcedWeight_def`,
  `Papers.arxiv_2202_09477.forcedLabeling`, `Papers.arxiv_2202_09477.forcedLabeling_def`,
  `Papers.arxiv_2202_09477.forcedLabeling_get`,
  `Papers.arxiv_2202_09477.forcedLabeling_get_of_centerDist`,
  `Papers.arxiv_2202_09477.forcedLabeling_get_of_mem_center`,
  `Papers.arxiv_2202_09477.forcedLabeling_eq_of_even`,
  `Papers.arxiv_2202_09477.forcedWeight_eq_one_of_isPendant`,
  `Papers.arxiv_2202_09477.forcedLabeling_get_of_isPendant`
- `Papers.arxiv_2202_09477.sum_forcedWeight_succ`,
  `Papers.arxiv_2202_09477.forcedWeight_add_sum_succ`,
  `Papers.arxiv_2202_09477.weightedDegree_forcedLabeling_of_not_mem_center`,
  `Papers.arxiv_2202_09477.weightedDegree_forcedLabeling_even_center`,
  `Papers.arxiv_2202_09477.weightedDegree_forcedLabeling_odd_left`,
  `Papers.arxiv_2202_09477.weightedDegree_forcedLabeling_odd_right`
- `Papers.arxiv_2202_09477.eq_mul_forcedLabeling_of_weightedDegree_const`,
  `Papers.arxiv_2202_09477.eq_mul_forcedLabeling_of_isMagicLabeling`,
  `Papers.arxiv_2202_09477.eq_int_mul_forcedLabeling_of_isMagicLabeling`
- `Papers.arxiv_2202_09477.isMagic_zmod_iff_even`,
  `Papers.arxiv_2202_09477.isMagic_zmod_iff_odd`
- `Papers.arxiv_2202_09477.cor_even_of_weightedDegree_const`,
  `Papers.arxiv_2202_09477.cor_even_of_isMagicLabeling`,
  `Papers.arxiv_2202_09477.cor_odd_of_weightedDegree_const`,
  `Papers.arxiv_2202_09477.cor_odd_of_isMagicLabeling`

## Source correspondence

Corresponds to Section 3 (`\section{The Forced Labeling $f$}`) of
`main.tex` (`arXiv:2202.09477`):
- Definition 3.1 (`f`): `forcedWeight`, `forcedLabeling`, `forcedLabeling_get_of_centerDist`,
  `forcedLabeling_get_of_mem_center`, `forcedLabeling_eq_of_even`,
  `forcedLabeling_get_of_isPendant`.
- Lemma : `eq_mul_forcedLabeling_of_weightedDegree_const`,
  `eq_mul_forcedLabeling_of_isMagicLabeling`, `eq_int_mul_forcedLabeling_of_isMagicLabeling`.
- Theorem : `isMagic_zmod_iff_even`, `isMagic_zmod_iff_odd`.
- Corollary : `cor_even_of_weightedDegree_const`, `cor_even_of_isMagicLabeling`,
  `cor_odd_of_weightedDegree_const`, `cor_odd_of_isMagicLabeling`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_09477

open SimpleGraph
open scoped Finset

/-! ### 1. Forced Weight and Forced Edge Labeling -/

section ForcedDefinition

/-- The forced integer weight associated with a vertex `u` at center distance `m` in a finite
tree `T`, defined as `(-1)^(k + 1 - m) * ∑ i ∈ [1, k + 1 - m], (-1)^i * |D^u_{k + 1 - i}|`
where `k = T.diam / 2`. -/
noncomputable def forcedWeight {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (u : V) (m : ℕ) : ℤ :=
  (-1 : ℤ) ^ (T.diam / 2 + 1 - m) *
    ∑ i ∈ Finset.Icc 1 (T.diam / 2 + 1 - m),
      (-1 : ℤ) ^ i * ((branchLayer hT u (T.diam / 2 + 1 - i)).ncard : ℤ)

/-- Definitional unfolding of `forcedWeight`. -/
theorem forcedWeight_def {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (u : V) (m : ℕ) :
    forcedWeight hT u m =
      (-1 : ℤ) ^ (T.diam / 2 + 1 - m) *
        ∑ i ∈ Finset.Icc 1 (T.diam / 2 + 1 - m),
          (-1 : ℤ) ^ i * ((branchLayer hT u (T.diam / 2 + 1 - i)).ncard : ℤ) :=
  rfl

/-- The forced integer edge labeling `f : E(T) → ℤ` with distinguished center vertex `c₁` (used
only for the central bicenter edge in odd-diameter trees). -/
noncomputable def forcedLabeling {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (c₁ : V) : T.EdgeLabeling ℤ :=
  EdgeLabeling.mk
    (fun a b _ ↦
      let _ : DecidablePred (· ∈ T.center) := Classical.decPred _
      if a ∈ T.center ∧ b ∈ T.center then forcedWeight hT c₁ 0
      else forcedWeight hT (if centerDist T a < centerDist T b then b else a)
        (max (centerDist T a) (centerDist T b)))
    (fun a b hadj ↦ by
      classical
      by_cases hmem : a ∈ T.center ∧ b ∈ T.center
      · have hmem' : b ∈ T.center ∧ a ∈ T.center := ⟨hmem.2, hmem.1⟩
        rw [ite_eq_left hmem', ite_eq_left hmem]
      · have hmem' : ¬(b ∈ T.center ∧ a ∈ T.center) := fun h ↦ hmem ⟨h.2, h.1⟩
        have hne := centerDist_ne_of_adj_of_not_both_mem_center hT hadj hmem
        rw [ite_eq_right hmem', ite_eq_right hmem, max_comm]
        rcases lt_trichotomy (centerDist T a) (centerDist T b) with hlt | heq | hgt
        · rw [ite_eq_right (not_lt_of_gt hlt), ite_eq_left hlt]
        · exact (hne heq).elim
        · rw [ite_eq_left hgt, ite_eq_right (not_lt_of_gt hgt)])

/-- Definitional unfolding of `forcedLabeling`. -/
theorem forcedLabeling_def {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (c₁ : V) :
    forcedLabeling hT c₁ =
      EdgeLabeling.mk
        (fun a b _ ↦
          let _ : DecidablePred (· ∈ T.center) := Classical.decPred _
          if a ∈ T.center ∧ b ∈ T.center then forcedWeight hT c₁ 0
          else forcedWeight hT (if centerDist T a < centerDist T b then b else a)
            (max (centerDist T a) (centerDist T b)))
        (fun a b hadj ↦ by
          classical
          by_cases hmem : a ∈ T.center ∧ b ∈ T.center
          · have hmem' : b ∈ T.center ∧ a ∈ T.center := ⟨hmem.2, hmem.1⟩
            rw [ite_eq_left hmem', ite_eq_left hmem]
          · have hmem' : ¬(b ∈ T.center ∧ a ∈ T.center) := fun h ↦ hmem ⟨h.2, h.1⟩
            have hne := centerDist_ne_of_adj_of_not_both_mem_center hT hadj hmem
            rw [ite_eq_right hmem', ite_eq_right hmem, max_comm]
            rcases lt_trichotomy (centerDist T a) (centerDist T b) with hlt | heq | hgt
            · rw [ite_eq_right (not_lt_of_gt hlt), ite_eq_left hlt]
            · exact (hne heq).elim
            · rw [ite_eq_left hgt, ite_eq_right (not_lt_of_gt hgt)]) :=
  rfl

/-- Endpoint evaluation of `forcedLabeling`. -/
theorem forcedLabeling_get {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (c₁ : V) {a b : V} (hadj : T.Adj a b) :
    (forcedLabeling hT c₁).get a b hadj =
      let _ : DecidablePred (· ∈ T.center) := Classical.decPred _
      if a ∈ T.center ∧ b ∈ T.center then forcedWeight hT c₁ 0
      else forcedWeight hT (if centerDist T a < centerDist T b then b else a)
        (max (centerDist T a) (centerDist T b)) :=
  rfl

/-- On an edge `u ~ v` with `u ∈ centerLayer T m` and `v ∈ centerLayer T (m - 1)`,
`forcedLabeling` evaluates to `forcedWeight hT u m`. -/
theorem forcedLabeling_get_of_centerDist {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (c₁ : V) {u v : V} {m : ℕ} (hadj : T.Adj u v)
    (hu : centerDist T u = m) (hv : centerDist T v + 1 = m) :
    (forcedLabeling hT c₁).get u v hadj = forcedWeight hT u m := by
  classical
  have hunc : u ∉ T.center := by
    intro hmem
    have h0 := centerDist_eq_zero_of_mem_center hmem
    omega
  have hnot : ¬(u ∈ T.center ∧ v ∈ T.center) := fun h ↦ hunc h.1
  have hnlt : ¬(centerDist T u < centerDist T v) := by omega
  have hmax : max (centerDist T u) (centerDist T v) = m := by omega
  rw [forcedLabeling_get]
  dsimp only
  rw [ite_eq_right hnot, ite_eq_right hnlt, hmax]

/-- On an edge between two center vertices `a, b ∈ T.center`, `forcedLabeling` evaluates to
`forcedWeight hT c₁ 0`. -/
theorem forcedLabeling_get_of_mem_center {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (c₁ : V) {a b : V} (ha : a ∈ T.center) (hb : b ∈ T.center)
    (hadj : T.Adj a b) :
    (forcedLabeling hT c₁).get a b hadj = forcedWeight hT c₁ 0 := by
  classical
  rw [forcedLabeling_get]
  dsimp only
  exact ite_eq_left ⟨ha, hb⟩

/-- In an even-diameter tree, `forcedLabeling hT c₁` does not depend on the vertex `c₁`. -/
theorem forcedLabeling_eq_of_even {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (heven : Even T.diam) (c₁ c₁' : V) :
    forcedLabeling hT c₁ = forcedLabeling hT c₁' := by
  classical
  obtain ⟨k, hk⟩ := heven
  have hdiam : T.diam = 2 * k := by omega
  obtain ⟨c, -, huniq⟩ := hT.existsUnique_mem_center_of_diam_eq_two_mul hdiam
  refine EdgeLabeling.ext_get fun a b hadj ↦ ?_
  have hnot : ¬(a ∈ T.center ∧ b ∈ T.center) := fun ⟨ha, hb⟩ ↦
    hadj.ne ((huniq a ha).trans (huniq b hb).symm)
  rw [forcedLabeling_get, forcedLabeling_get]
  dsimp only
  rw [ite_eq_right hnot, ite_eq_right hnot]

/-- At any pendant vertex `u` in `centerLayer T m`, `forcedWeight hT u m` equals `1`. -/
theorem forcedWeight_eq_one_of_isPendant {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {u : V} {m : ℕ} (hu : u ∈ centerLayer T m)
    (hp : T.IsPendant u) :
    forcedWeight hT u m = 1 := by
  have hm : m ≤ T.diam / 2 := by
    have hle := centerDist_le_half_diam hT u
    rw [mem_centerLayer_iff] at hu
    omega
  set d := T.diam / 2 + 1 - m
  have hd_pos : 1 ≤ d := by omega
  have hsum :
      ∑ i ∈ Finset.Icc 1 d,
          (-1 : ℤ) ^ i * ((branchLayer hT u (T.diam / 2 + 1 - i)).ncard : ℤ) =
        (-1 : ℤ) ^ d := by
    have hd_eq : d = (d - 1) + 1 := by omega
    rw [hd_eq, Finset.sum_Icc_succ_top (by omega)]
    have hzero :
        ∑ i ∈ Finset.Icc 1 (d - 1),
          (-1 : ℤ) ^ i * ((branchLayer hT u (T.diam / 2 + 1 - i)).ncard : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hgt : m < T.diam / 2 + 1 - i := by omega
      rw [ncard_branchLayer_eq_zero_of_isPendant hT hu hp hgt, Nat.cast_zero, mul_zero]
    have htop : T.diam / 2 + 1 - ((d - 1) + 1) = m := by omega
    rw [hzero, zero_add, htop, ncard_branchLayer_self hT hu, Nat.cast_one, mul_one, ← hd_eq]
  rw [forcedWeight_def]
  change (-1 : ℤ) ^ d * _ = 1
  rw [hsum, ← pow_add]
  have heven : Even (d + d) := ⟨d, by omega⟩
  exact heven.neg_one_pow

/-- Every pendant edge carries weight `1` under `forcedLabeling`. -/
theorem forcedLabeling_get_of_isPendant {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (c₁ : V) {u v : V} (hp : T.IsPendant u)
    (hadj : T.Adj u v) :
    (forcedLabeling hT c₁).get u v hadj = 1 := by
  by_cases hmem : u ∈ T.center ∧ v ∈ T.center
  · obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd T.diam
    · obtain ⟨c, -, huniq⟩ := hT.existsUnique_mem_center_of_diam_eq_two_mul (k := k) (by omega)
      exact (hadj.ne ((huniq u hmem.1).trans (huniq v hmem.2).symm)).elim
    · have hk0 : k = 0 := by
        by_contra hkne
        have hpos : 0 < k := Nat.pos_of_ne_zero hkne
        obtain ⟨a, ha_br, -, hda⟩ :=
          hT.exists_isPendant_mem_bridgeReachSet_dist_eq_of_diam_eq_two_mul_add_one hk
            hmem.1 hmem.2 hadj.ne
        have ha_br' : a ∈ branchVerts hT u := by
          rwa [branchVerts_odd_center hT ⟨k, hk⟩ hmem.1 hmem.2 hadj.ne]
        have ha_dist : centerDist T a = k := by
          rw [centerDist_eq_of_mem_bridgeReachSet hT ⟨k, hk⟩ hmem.1 hmem.2 hadj.ne ha_br, hda]
        have ha_bl : a ∈ branchLayer hT u k := ⟨ha_dist, ha_br'⟩
        have hu0 : u ∈ centerLayer T 0 := centerDist_eq_zero_of_mem_center hmem.1
        rw [branchLayer_eq_empty_of_isPendant hT hu0 hp hpos] at ha_bl
        exact ha_bl
      have hhalf : T.diam / 2 = 0 := by omega
      have hc₁_0 : c₁ ∈ centerLayer T 0 := by
        rcases Nat.even_or_odd T.diam with ⟨k', hk'⟩ | ⟨k', hk'⟩
        · have : T.diam = 2 * k + 1 := hk
          omega
        · have hc₁_or : c₁ ∈ T.center := by
            by_contra hnc
            have hle := centerDist_le_half_diam hT c₁
            have hne0 : centerDist T c₁ ≠ 0 := fun h0 ↦
              hnc ((centerDist_eq_zero_iff hT).mp h0)
            omega
          exact centerDist_eq_zero_of_mem_center hc₁_or
      rw [forcedLabeling_get_of_mem_center hT c₁ hmem.1 hmem.2 hadj, forcedWeight_def, hhalf]
      simp only [Nat.sub_zero, zero_add, Finset.Icc_self, Finset.sum_singleton, pow_one]
      rw [ncard_branchLayer_self hT hc₁_0]
      norm_num
  · have hu_m : u ∈ centerLayer T (centerDist T u) := mem_centerLayer_iff.mpr rfl
    have hstep : centerDist T v + 1 = centerDist T u := by
      rcases centerDist_adj_of_not_both_mem_center hT hadj hmem with hlt | hgt
      · exfalso
        have hv_bl : v ∈ branchLayer hT u (centerDist T u + 1) := by
          rw [branchLayer_succ_eq_adj hT hu_m, Set.mem_ofPred_eq]
          exact ⟨hadj, hlt.symm⟩
        rw [branchLayer_succ_eq_empty_of_isPendant hT hu_m hp] at hv_bl
        exact hv_bl
      · exact hgt
    rw [forcedLabeling_get_of_centerDist hT c₁ hadj rfl hstep]
    exact forcedWeight_eq_one_of_isPendant hT hu_m hp

end ForcedDefinition

/-! ### 2. Telescoping and Weighted-Degree Identities -/

section WeightedDegreeIdentities

private lemma exists_unique_adj_centerDist_add_one_odd_side {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hodd : Odd T.diam) {c₁ c₂ u : V}
    (hc₁ : c₁ ∈ T.center) (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂)
    (hu : u ∉ T.center) (hu_br : u ∈ T.bridgeReachSet c₁ c₂) :
    ∃! v : V, T.Adj u v ∧ centerDist T v + 1 = centerDist T u := by
  obtain ⟨k, hk⟩ := hodd
  have hadj_c := hT.adj_of_mem_center_ne_of_diam_eq_two_mul_add_one hk hc₁ hc₂ hne
  have hbr := hT.isBridge_of_adj hadj_c
  have hdist : ∀ x ∈ T.bridgeReachSet c₁ c₂, centerDist T x = T.dist c₁ x := fun x hx ↦ by
    rw [centerDist_eq_of_mem_bridgeReachSet hT ⟨k, hk⟩ hc₁ hc₂ hne hx, SimpleGraph.dist_comm]
  have huc : u ≠ c₁ := fun h ↦ hu (h ▸ hc₁)
  let v := hT.treeParent c₁ u
  have hv_br : v ∈ T.bridgeReachSet c₁ c₂ :=
    hbr.mem_bridgeReachSet_of_mem_support_of_isPath (hT.uniquePath_isPath c₁ u)
      (T.self_mem_bridgeReachSet c₁ c₂) hu_br (hT.treeParent_isAncestor huc)
  refine ⟨v, ⟨(hT.adj_treeParent huc).symm, ?_⟩, fun w ⟨huw, hw⟩ ↦ ?_⟩
  · have hlen := hT.vertexLength_treeParent_add_one huc
    rw [vertexLength_def, vertexLength_def, ← hdist u hu_br, ← hdist v hv_br] at hlen
    exact hlen
  · have hsne : s(u, w) ≠ s(c₁, c₂) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hu hc₁
      · exact hu hc₂
    have hw_br : w ∈ T.bridgeReachSet c₁ c₂ := (huw.mem_bridgeReachSet_iff hsne).mp hu_br
    rw [hdist u hu_br, hdist w hw_br] at hw
    have hchild : hT.IsChild c₁ w u := hT.isChild_iff_adj_and_dist_eq.mpr ⟨huw.symm, hw.symm⟩
    exact ((hT.treeParent_eq_iff huc).mpr hchild).symm

private lemma exists_unique_adj_centerDist_add_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {u : V} (hu : u ∉ T.center) :
    ∃! v : V, T.Adj u v ∧ centerDist T v + 1 = centerDist T u := by
  rcases Nat.even_or_odd T.diam with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hdiam : T.diam = 2 * k := by omega
    obtain ⟨c, hc, -⟩ := hT.existsUnique_mem_center_of_diam_eq_two_mul hdiam
    have hcenter := hT.center_eq_singleton_of_diam_eq_two_mul hdiam hc
    have hdist : ∀ x : V, centerDist T x = T.dist c x := fun x ↦ by
      rw [centerDist_eq_dist_of_center_eq_singleton hcenter, SimpleGraph.dist_comm]
    have huc : u ≠ c := fun h ↦ hu (h ▸ hc)
    let v := hT.treeParent c u
    refine ⟨v, ⟨(hT.adj_treeParent huc).symm, ?_⟩, fun w ⟨huw, hw⟩ ↦ ?_⟩
    · have hlen := hT.vertexLength_treeParent_add_one huc
      rw [vertexLength_def, vertexLength_def, ← hdist u, ← hdist v] at hlen
      exact hlen
    · rw [hdist u, hdist w] at hw
      have hchild : hT.IsChild c w u := hT.isChild_iff_adj_and_dist_eq.mpr ⟨huw.symm, hw.symm⟩
      exact ((hT.treeParent_eq_iff huc).mpr hchild).symm
  · obtain ⟨c₁, c₂, hadj_c, hcenter⟩ :=
      hT.exists_adj_center_eq_pair_of_diam_eq_two_mul_add_one hk
    have hc₁ : c₁ ∈ T.center := by simp [hcenter]
    have hc₂ : c₂ ∈ T.center := by simp [hcenter]
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap c₁ c₂ u with hu₁ | hu₂
    · exact exists_unique_adj_centerDist_add_one_odd_side hT ⟨k, hk⟩ hc₁ hc₂ hadj_c.ne hu hu₁
    · exact exists_unique_adj_centerDist_add_one_odd_side hT ⟨k, hk⟩ hc₂ hc₁ hadj_c.symm.ne hu hu₂

private lemma coe_erase_neighborFinset_eq_branchLayer {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u v : V} {m : ℕ}
    (hu : u ∈ centerLayer T m) (huv : T.Adj u v) (hvm : centerDist T v + 1 = m) :
    (((T.neighborFinset u).erase v : Finset V) : Set V) = branchLayer hT u (m + 1) := by
  have hunc : u ∉ T.center := by
    intro hmem
    have h0 := centerDist_eq_zero_of_mem_center hmem
    have hu_d : centerDist T u = m := mem_centerLayer_iff.mp hu
    omega
  obtain ⟨v₀, hv₀, hv₀_uniq⟩ := exists_unique_adj_centerDist_add_one hT hunc
  have hvv₀ : v = v₀ := hv₀_uniq v ⟨huv, by simpa [mem_centerLayer_iff.mp hu] using hvm⟩
  ext w
  rw [Finset.mem_coe, Finset.mem_erase, T.mem_neighborFinset, branchLayer_succ_eq_adj hT hu,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hwv, huw⟩
    have hnot : ¬(u ∈ T.center ∧ w ∈ T.center) := fun h ↦ hunc h.1
    rcases centerDist_adj_of_not_both_mem_center hT huw hnot with hlt | hgt
    · exact ⟨huw, by rw [mem_centerLayer_iff]; have := mem_centerLayer_iff.mp hu; omega⟩
    · exfalso
      have hwv₀ : w = v₀ := hv₀_uniq w ⟨huw, hgt⟩
      exact hwv (hwv₀.trans hvv₀.symm)
  · rintro ⟨huw, hw_l⟩
    refine ⟨?_, huw⟩
    rintro rfl
    rw [mem_centerLayer_iff] at hw_l
    omega

private lemma coe_erase_neighborFinset_center_eq_branchLayer {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hodd : Odd T.diam)
    {c₁ c₂ : V} (hc₁ : c₁ ∈ T.center) (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂) :
    (((T.neighborFinset c₁).erase c₂ : Finset V) : Set V) = branchLayer hT c₁ 1 := by
  have hc₁_0 : c₁ ∈ centerLayer T 0 := centerDist_eq_zero_of_mem_center hc₁
  have hcenter := centerLayer_zero_of_odd hT hodd hc₁ hc₂ hne
  ext w
  rw [Finset.mem_coe, Finset.mem_erase, T.mem_neighborFinset, branchLayer_succ_eq_adj hT hc₁_0,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hwc₂, hadj⟩
    have hwnc : w ∉ T.center := by
      intro hmem
      have h0 : w ∈ centerLayer T 0 := centerDist_eq_zero_of_mem_center hmem
      rw [hcenter] at h0
      rcases h0 with rfl | rfl
      · exact hadj.ne rfl
      · exact hwc₂ rfl
    have hnot : ¬(c₁ ∈ T.center ∧ w ∈ T.center) := fun h ↦ hwnc h.2
    rcases centerDist_adj_of_not_both_mem_center hT hadj hnot with hlt | hgt
    · refine ⟨hadj, ?_⟩
      rw [mem_centerLayer_iff]
      have h0 : centerDist T c₁ = 0 := centerDist_eq_zero_of_mem_center hc₁
      omega
    · exfalso
      have h0 := centerDist_eq_zero_of_mem_center hc₁
      omega
  · rintro ⟨hadj, hw1⟩
    refine ⟨?_, hadj⟩
    rintro rfl
    have h0 := centerDist_eq_zero_of_mem_center hc₂
    rw [mem_centerLayer_iff] at hw1
    omega

private lemma weightedDegree_eq_sum_neighborFinset {V M : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [AddCommMonoid M]
    (ω : G.EdgeLabeling M) (u : V) (g : V → M)
    (hg : ∀ w ∈ G.neighborFinset u, ∀ h : G.Adj u w, ω.get u w h = g w) :
    ω.weightedDegree u = ∑ w ∈ G.neighborFinset u, g w := by
  rw [EdgeLabeling.weightedDegree_def, ← Finset.sum_attach (G.neighborFinset u) g]
  exact Finset.sum_congr rfl fun w _ ↦ hg w.1 w.2 ((G.mem_neighborFinset u w.1).mp w.2)

private lemma weightedDegree_eq_get_add_sum_erase {V M : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [AddCommMonoid M]
    (ω : G.EdgeLabeling M) {u v : V} (huv : G.Adj u v) (g : V → M)
    (hg : ∀ w ∈ (G.neighborFinset u).erase v, ∀ h : G.Adj u w, ω.get u w h = g w) :
    ω.weightedDegree u = ω.get u v huv + ∑ w ∈ (G.neighborFinset u).erase v, g w := by
  rw [EdgeLabeling.weightedDegree_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_attach _ ⟨v, (G.mem_neighborFinset u v).mpr huv⟩)]
  congr 1
  refine Finset.sum_bij (fun w _ ↦ w.1) ?_ ?_ ?_ ?_
  · intro w hw
    exact Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.ne_of_mem_erase hw) (Subtype.ext heq), w.2⟩
  · intro _ _ _ _ heq
    exact Subtype.ext heq
  · intro w hw
    rw [Finset.mem_erase] at hw
    exact ⟨⟨w, hw.2⟩,
      Finset.mem_erase.mpr ⟨fun heq ↦ hw.1 (congrArg Subtype.val heq), Finset.mem_attach _ _⟩, rfl⟩
  · intro w hw
    exact hg w.1
      (Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.ne_of_mem_erase hw) (Subtype.ext heq), w.2⟩)
      ((G.mem_neighborFinset u w.1).mp w.2)

/-- For `u ∈ centerLayer T m` with `m < T.diam / 2` and any finset `s` representing
`branchLayer hT u (m + 1)`, the sum of `forcedWeight hT w (m + 1)` over `w ∈ s` collapses via
the branch-layer counting decomposition to
`(-1)^(k - m) * ∑ j ∈ [1, k - m], (-1)^j * |D^u_{k + 1 - j}|`. -/
theorem sum_forcedWeight_succ {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u : V} {m : ℕ} (hu : u ∈ centerLayer T m) (hm : m < T.diam / 2)
    {s : Finset V} (hs : (s : Set V) = branchLayer hT u (m + 1)) :
    ∑ w ∈ s, forcedWeight hT w (m + 1) =
      (-1 : ℤ) ^ (T.diam / 2 - m) *
        ∑ j ∈ Finset.Icc 1 (T.diam / 2 - m),
          (-1 : ℤ) ^ j * ((branchLayer hT u (T.diam / 2 + 1 - j)).ncard : ℤ) := by
  set d := T.diam / 2 - m
  have hd_eq : T.diam / 2 + 1 - (m + 1) = d := by omega
  have hd_pos : 1 ≤ d := by omega
  have h1 :
      ∑ w ∈ s, forcedWeight hT w (m + 1) =
        (-1 : ℤ) ^ d * ∑ j ∈ Finset.Icc 1 d,
          (-1 : ℤ) ^ j * ∑ w ∈ s, ((branchLayer hT w (T.diam / 2 + 1 - j)).ncard : ℤ) := by
    simp_rw [forcedWeight_def, hd_eq]
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congrArg ((-1 : ℤ) ^ d * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Finset.mul_sum]
  rw [h1]
  congr 1
  have hsplit : d = (d - 1) + 1 := by omega
  rw [hsplit, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hmd : m + 1 < T.diam / 2 + 1 - j := by omega
    congr 1
    exact_mod_cast sum_ncard_branchLayer_succ_eq hT hu hmd hs
  · have htop : T.diam / 2 + 1 - ((d - 1) + 1) = m + 1 := by omega
    rw [htop]
    congr 1
    have hcard :
        ∑ w ∈ s, ((branchLayer hT w (m + 1)).ncard : ℤ) = (s.card : ℤ) := by
      have hconst : ∀ w ∈ s, ((branchLayer hT w (m + 1)).ncard : ℤ) = 1 := fun w hw ↦ by
        have hw_mem : w ∈ branchLayer hT u (m + 1) := hs ▸ hw
        have hw_layer : w ∈ centerLayer T (m + 1) := (mem_branchLayer_iff hT).mp hw_mem |>.1
        rw [ncard_branchLayer_self hT hw_layer, Nat.cast_one]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard, ← Set.ncard_coe_finset, hs]

/-- **Telescoping forced-weight identity**: for any `u ∈ centerLayer T m` with `m ≤ T.diam / 2`
and `s` representing `branchLayer hT u (m + 1)`,
`forcedWeight hT u m + ∑ w ∈ s, forcedWeight hT w (m + 1) = 1`. -/
theorem forcedWeight_add_sum_succ {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u : V} {m : ℕ} (hu : u ∈ centerLayer T m) (hm : m ≤ T.diam / 2)
    {s : Finset V} (hs : (s : Set V) = branchLayer hT u (m + 1)) :
    forcedWeight hT u m + ∑ w ∈ s, forcedWeight hT w (m + 1) = 1 := by
  by_cases hmk : m = T.diam / 2
  · subst hmk
    have hs_empty : s = ∅ := by
      rw [← Finset.coe_eq_empty, hs]
      exact branchLayer_eq_empty_of_half_diam_lt hT u (Nat.lt_succ_self _)
    rw [hs_empty, Finset.sum_empty, add_zero, forcedWeight_def]
    have hsub : T.diam / 2 + 1 - T.diam / 2 = 1 := by omega
    have hself : T.diam / 2 + 1 - 1 = T.diam / 2 := by omega
    rw [hsub, Finset.Icc_self, Finset.sum_singleton, pow_one, hself,
      ncard_branchLayer_self hT hu, Nat.cast_one]
    norm_num
  · have hlt : m < T.diam / 2 := Nat.lt_of_le_of_ne hm hmk
    rw [sum_forcedWeight_succ hT hu hlt hs, forcedWeight_def]
    set d := T.diam / 2 - m
    have hd1 : T.diam / 2 + 1 - m = d + 1 := by omega
    rw [hd1, Finset.sum_Icc_succ_top (by omega)]
    have htop : T.diam / 2 + 1 - (d + 1) = m := by omega
    rw [htop, ncard_branchLayer_self hT hu, Nat.cast_one, mul_one]
    set S : ℤ := ∑ i ∈ Finset.Icc 1 d,
      (-1 : ℤ) ^ i * ((branchLayer hT u (T.diam / 2 + 1 - i)).ncard : ℤ)
    have hpow_neg : (-1 : ℤ) ^ (d + 1) = -((-1 : ℤ) ^ d) := by
      rw [pow_succ, mul_neg_one]
    have hpow_sq : (-1 : ℤ) ^ (d + 1) * (-1 : ℤ) ^ (d + 1) = 1 := by
      rw [← pow_add]
      have heven : Even ((d + 1) + (d + 1)) := ⟨d + 1, by omega⟩
      exact heven.neg_one_pow
    calc
      (-1 : ℤ) ^ (d + 1) * (S + (-1 : ℤ) ^ (d + 1)) + (-1 : ℤ) ^ d * S
        = (-1 : ℤ) ^ (d + 1) * S + ((-1 : ℤ) ^ (d + 1) * (-1 : ℤ) ^ (d + 1)) +
            (-1 : ℤ) ^ d * S := by ring
      _ = (-1 : ℤ) ^ (d + 1) * S + 1 + (-1 : ℤ) ^ d * S := by rw [hpow_sq]
      _ = -((-1 : ℤ) ^ d) * S + 1 + (-1 : ℤ) ^ d * S := by rw [hpow_neg]
      _ = 1 := by ring

/-- At every non-center vertex `u`, the weighted degree of `forcedLabeling` equals `1`. -/
theorem weightedDegree_forcedLabeling_of_not_mem_center {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (c₁ : V) {u : V}
    (hu : u ∉ T.center) :
    (forcedLabeling hT c₁).weightedDegree u = 1 := by
  classical
  obtain ⟨v, ⟨huv, hvm⟩, -⟩ := exists_unique_adj_centerDist_add_one hT hu
  set m := centerDist T u
  have hu_layer : u ∈ centerLayer T m := mem_centerLayer_iff.mpr rfl
  have hm : m ≤ T.diam / 2 := centerDist_le_half_diam hT u
  have hs : (((T.neighborFinset u).erase v : Finset V) : Set V) = branchLayer hT u (m + 1) :=
    coe_erase_neighborFinset_eq_branchLayer hT hu_layer huv hvm
  rw [weightedDegree_eq_get_add_sum_erase (forcedLabeling hT c₁) huv
      (fun w ↦ forcedWeight hT w (m + 1)),
    forcedLabeling_get_of_centerDist hT c₁ huv rfl hvm]
  · exact forcedWeight_add_sum_succ hT hu_layer hm hs
  · intro w hw hadj_uw
    have hw_mem : w ∈ branchLayer hT u (m + 1) := by
      rw [← hs, Finset.mem_coe]
      exact hw
    have hw_layer : centerDist T w = m + 1 := (mem_branchLayer_iff hT).mp hw_mem |>.1
    rw [EdgeLabeling.get_comm]
    exact forcedLabeling_get_of_centerDist hT c₁ hadj_uw.symm hw_layer rfl

/-- In an even-diameter tree `T.diam = 2 * k`, the weighted degree of `forcedLabeling` at the
center vertex `c` equals `∑ i ∈ [1, k], (-1)^(k + i) * |D_{k + 1 - i}|`. -/
theorem weightedDegree_forcedLabeling_even_center {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {k : ℕ}
    (hdiam : T.diam = 2 * k) {c : V} (hc : c ∈ T.center) (c₀ : V) :
    (forcedLabeling hT c₀).weightedDegree c =
      ∑ i ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k + i) * ((centerLayer T (k + 1 - i)).ncard : ℤ) := by
  have heven : Even T.diam := ⟨k, by omega⟩
  have hhalf : T.diam / 2 = k := by omega
  have hbr_univ : branchVerts hT c = Set.univ := branchVerts_even_center hT heven hc
  have hlayer_eq : ∀ d : ℕ, branchLayer hT c d = centerLayer T d := fun d ↦ by
    rw [branchLayer_def, hbr_univ, Set.inter_univ]
  have hc0 : c ∈ centerLayer T 0 := centerDist_eq_zero_of_mem_center hc
  have hnbr_coe : ((T.neighborFinset c : Finset V) : Set V) = branchLayer hT c 1 := by
    have hcenter := centerLayer_zero_of_even hT heven hc
    ext w
    rw [Finset.mem_coe, T.mem_neighborFinset, branchLayer_succ_eq_adj hT hc0, Set.mem_ofPred_eq]
    refine ⟨fun hadj ↦ ⟨hadj, ?_⟩, fun h ↦ h.1⟩
    have hwnc : w ∉ T.center := fun hmem ↦ by
      have hw0 : w ∈ centerLayer T 0 := centerDist_eq_zero_of_mem_center hmem
      rw [hcenter, Set.mem_singleton_iff] at hw0
      exact hadj.ne hw0.symm
    have hnot : ¬(c ∈ T.center ∧ w ∈ T.center) := fun h ↦ hwnc h.2
    rcases centerDist_adj_of_not_both_mem_center hT hadj hnot with hlt | hgt
    · rw [mem_centerLayer_iff]
      have hc_d : centerDist T c = 0 := centerDist_eq_zero_of_mem_center hc
      omega
    · exfalso
      have hc_d : centerDist T c = 0 := centerDist_eq_zero_of_mem_center hc
      omega
  have hdeg :
      (forcedLabeling hT c₀).weightedDegree c = ∑ w ∈ T.neighborFinset c, forcedWeight hT w 1 := by
    refine weightedDegree_eq_sum_neighborFinset _ c _ fun w hw hadj ↦ ?_
    have hw_mem : w ∈ branchLayer hT c 1 := hnbr_coe ▸ Finset.mem_coe.mpr hw
    have hw1 : centerDist T w = 1 := (mem_branchLayer_iff hT).mp hw_mem |>.1
    rw [EdgeLabeling.get_comm]
    exact forcedLabeling_get_of_centerDist hT c₀ hadj.symm hw1
      (by rw [centerDist_eq_zero_of_mem_center hc])
  rw [hdeg]
  by_cases hk0 : k = 0
  · subst hk0
    have hEmpty : T.neighborFinset c = ∅ := by
      rw [← Finset.coe_eq_empty, hnbr_coe]
      exact branchLayer_eq_empty_of_half_diam_lt hT c (by omega)
    simp [hEmpty]
  · have hpos : 0 < T.diam / 2 := by omega
    rw [sum_forcedWeight_succ hT hc0 hpos hnbr_coe, hhalf, Nat.sub_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hlayer_eq, ← mul_assoc, ← pow_add]

/-- In an odd-diameter tree with distinct center vertices `c₁, c₂`, the weighted degree of
`forcedLabeling hT c₁` at `c₁` equals `1`. -/
theorem weightedDegree_forcedLabeling_odd_left {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {k : ℕ}
    (hdiam : T.diam = 2 * k + 1) {c₁ c₂ : V} (hc₁ : c₁ ∈ T.center)
    (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂) :
    (forcedLabeling hT c₁).weightedDegree c₁ = 1 := by
  classical
  have hadj := hT.adj_of_mem_center_ne_of_diam_eq_two_mul_add_one hdiam hc₁ hc₂ hne
  have hs : (((T.neighborFinset c₁).erase c₂ : Finset V) : Set V) = branchLayer hT c₁ 1 :=
    coe_erase_neighborFinset_center_eq_branchLayer hT ⟨k, hdiam⟩ hc₁ hc₂ hne
  have hc₁_0 : c₁ ∈ centerLayer T 0 := centerDist_eq_zero_of_mem_center hc₁
  rw [weightedDegree_eq_get_add_sum_erase (forcedLabeling hT c₁) hadj
      (fun w ↦ forcedWeight hT w 1),
    forcedLabeling_get_of_mem_center hT c₁ hc₁ hc₂ hadj]
  · exact forcedWeight_add_sum_succ hT hc₁_0 (Nat.zero_le _) hs
  · intro w hw hadj_w
    have hw1 : centerDist T w = 1 := by
      have hw_mem : w ∈ branchLayer hT c₁ 1 := hs ▸ Finset.mem_coe.mpr hw
      exact (mem_branchLayer_iff hT).mp hw_mem |>.1
    rw [EdgeLabeling.get_comm]
    exact forcedLabeling_get_of_centerDist hT c₁ hadj_w.symm hw1
      (by rw [centerDist_eq_zero_of_mem_center hc₁])

/-- In an odd-diameter tree `T.diam = 2 * k + 1` with distinct center vertices `c₁, c₂`, the
weighted degree of `forcedLabeling hT c₁` at `c₂` equals
`1 + (-1)^k * (-∑ i, (-1)^i |D^{c₁}_{k+1-i}| + ∑ j, (-1)^j |D^{c₂}_{k+1-j}|)`. -/
theorem weightedDegree_forcedLabeling_odd_right {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {k : ℕ}
    (hdiam : T.diam = 2 * k + 1) {c₁ c₂ : V} (hc₁ : c₁ ∈ T.center)
    (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂) :
    (forcedLabeling hT c₁).weightedDegree c₂ =
      1 + (-1 : ℤ) ^ k *
        (-(∑ i ∈ Finset.Icc 1 k,
            (-1 : ℤ) ^ i * ((branchLayer hT c₁ (k + 1 - i)).ncard : ℤ)) +
          ∑ j ∈ Finset.Icc 1 k,
            (-1 : ℤ) ^ j * ((branchLayer hT c₂ (k + 1 - j)).ncard : ℤ)) := by
  classical
  have hhalf : T.diam / 2 = k := by omega
  have hadj := hT.adj_of_mem_center_ne_of_diam_eq_two_mul_add_one hdiam hc₁ hc₂ hne
  have hs₂ : (((T.neighborFinset c₂).erase c₁ : Finset V) : Set V) = branchLayer hT c₂ 1 :=
    coe_erase_neighborFinset_center_eq_branchLayer hT ⟨k, hdiam⟩ hc₂ hc₁ hne.symm
  have hc₁_0 : c₁ ∈ centerLayer T 0 := centerDist_eq_zero_of_mem_center hc₁
  have hc₂_0 : c₂ ∈ centerLayer T 0 := centerDist_eq_zero_of_mem_center hc₂
  have hdeg :
      (forcedLabeling hT c₁).weightedDegree c₂ =
        forcedWeight hT c₁ 0 + ∑ w ∈ (T.neighborFinset c₂).erase c₁, forcedWeight hT w 1 := by
    rw [weightedDegree_eq_get_add_sum_erase (forcedLabeling hT c₁) hadj.symm
        (fun w ↦ forcedWeight hT w 1),
      EdgeLabeling.get_comm, forcedLabeling_get_of_mem_center hT c₁ hc₁ hc₂ hadj]
    intro w hw hadj_w
    have hw1 : centerDist T w = 1 := by
      have hw_mem : w ∈ branchLayer hT c₂ 1 := hs₂ ▸ Finset.mem_coe.mpr hw
      exact (mem_branchLayer_iff hT).mp hw_mem |>.1
    rw [EdgeLabeling.get_comm]
    exact forcedLabeling_get_of_centerDist hT c₁ hadj_w.symm hw1
      (by rw [centerDist_eq_zero_of_mem_center hc₂])
  rw [hdeg]
  set S₁ : ℤ := ∑ i ∈ Finset.Icc 1 k, (-1 : ℤ) ^ i * ((branchLayer hT c₁ (k + 1 - i)).ncard : ℤ)
  set S₂ : ℤ := ∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ j * ((branchLayer hT c₂ (k + 1 - j)).ncard : ℤ)
  have hfw₁ : forcedWeight hT c₁ 0 = 1 - (-1 : ℤ) ^ k * S₁ := by
    rw [forcedWeight_def, hhalf, Nat.sub_zero, Finset.sum_Icc_succ_top (by omega)]
    have h0 : k + 1 - (k + 1) = 0 := by omega
    rw [h0, ncard_branchLayer_self hT hc₁_0, Nat.cast_one, mul_one]
    have hpow_neg : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by rw [pow_succ, mul_neg_one]
    have hpow_sq : (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ (k + 1) = 1 := by
      rw [← pow_add]
      have heven : Even ((k + 1) + (k + 1)) := ⟨k + 1, by omega⟩
      exact heven.neg_one_pow
    change (-1 : ℤ) ^ (k + 1) * (S₁ + (-1 : ℤ) ^ (k + 1)) = 1 - (-1 : ℤ) ^ k * S₁
    calc
      (-1 : ℤ) ^ (k + 1) * (S₁ + (-1 : ℤ) ^ (k + 1))
        = (-1 : ℤ) ^ (k + 1) * S₁ + ((-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ (k + 1)) := by ring
      _ = (-1 : ℤ) ^ (k + 1) * S₁ + 1 := by rw [hpow_sq]
      _ = -((-1 : ℤ) ^ k) * S₁ + 1 := by rw [hpow_neg]
      _ = 1 - (-1 : ℤ) ^ k * S₁ := by ring
  have hsum₂ : ∑ w ∈ (T.neighborFinset c₂).erase c₁, forcedWeight hT w 1 = (-1 : ℤ) ^ k * S₂ := by
    by_cases hk0 : k = 0
    · subst hk0
      have hEmpty : (T.neighborFinset c₂).erase c₁ = ∅ := by
        rw [← Finset.coe_eq_empty, hs₂]
        exact branchLayer_eq_empty_of_half_diam_lt hT c₂ (by omega)
      simp [hEmpty, S₂]
    · have hpos : 0 < T.diam / 2 := by omega
      rw [sum_forcedWeight_succ hT hc₂_0 hpos hs₂, hhalf, Nat.sub_zero]
  rw [hfw₁, hsum₂]
  ring

end WeightedDegreeIdentities

/-! ### 3. The Forced Labeling Lemma -/

section MainLemma

private lemma eq_mul_forcedLabeling_layer_aux {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {h : ℕ} {ω : T.EdgeLabeling (ZMod h)} {x : ZMod h}
    (hx : ∀ v : V, ω.weightedDegree v = x) (c₁ : V) :
    ∀ d : ℕ, ∀ ⦃u v : V⦄ (hadj : T.Adj u v),
      centerDist T u = T.diam / 2 - d →
      centerDist T v + 1 = T.diam / 2 - d →
      ω.get u v hadj = x * ((forcedLabeling hT c₁).get u v hadj : ZMod h) := by
  classical
  intro d
  induction d with
  | zero =>
    intro u v hadj hu hv
    have hu' : centerDist T u = T.diam / 2 := by simpa using hu
    have hv' : centerDist T v + 1 = T.diam / 2 := by simpa using hv
    have hu_l : u ∈ centerLayer T (T.diam / 2) := mem_centerLayer_iff.mpr hu'
    have hunc : u ∉ T.center := fun hmem ↦ by
      have h0 := centerDist_eq_zero_of_mem_center hmem
      omega
    have hs : (((T.neighborFinset u).erase v : Finset V) : Set V) =
        branchLayer hT u (T.diam / 2 + 1) :=
      coe_erase_neighborFinset_eq_branchLayer hT hu_l hadj hv'
    have hEmpty : (T.neighborFinset u).erase v = ∅ := by
      rw [← Finset.coe_eq_empty, hs]
      exact branchLayer_eq_empty_of_half_diam_lt hT u (Nat.lt_succ_self _)
    have hdeg := weightedDegree_eq_get_add_sum_erase ω hadj (fun _ ↦ (0 : ZMod h))
      (fun w hw _ ↦ by rw [hEmpty] at hw; exact False.elim (Finset.notMem_empty w hw))
    rw [hEmpty, Finset.sum_empty, add_zero, hx u] at hdeg
    have hfw := forcedWeight_add_sum_succ hT hu_l le_rfl hs
    rw [hEmpty, Finset.sum_empty, add_zero] at hfw
    rw [forcedLabeling_get_of_centerDist hT c₁ hadj hu' hv', hfw, Int.cast_one, mul_one, hdeg]
  | succ d ih =>
    intro u v hadj hu hv
    set m := T.diam / 2 - (d + 1)
    have hm_le : m ≤ T.diam / 2 := Nat.sub_le _ _
    have hm_succ : m + 1 = T.diam / 2 - d := by omega
    have hu_l : u ∈ centerLayer T m := mem_centerLayer_iff.mpr hu
    have hs : (((T.neighborFinset u).erase v : Finset V) : Set V) =
        branchLayer hT u (m + 1) :=
      coe_erase_neighborFinset_eq_branchLayer hT hu_l hadj hv
    have hdeg := weightedDegree_eq_get_add_sum_erase ω hadj
      (fun w ↦ x * ((forcedWeight hT w (m + 1) : ℤ) : ZMod h))
      fun w hw hadj_w ↦ by
        have hw_mem : w ∈ branchLayer hT u (m + 1) := hs ▸ Finset.mem_coe.mpr hw
        have hw_d : centerDist T w = T.diam / 2 - d := by
          rw [((mem_branchLayer_iff hT).mp hw_mem).1, hm_succ]
        have hu_d : centerDist T u + 1 = T.diam / 2 - d := by
          rw [hu, hm_succ]
        rw [EdgeLabeling.get_comm, ih hadj_w.symm hw_d hu_d,
          forcedLabeling_get_of_centerDist hT c₁ hadj_w.symm hw_d hu_d, hm_succ]
    rw [hx u, ← Finset.mul_sum] at hdeg
    have hfw := forcedWeight_add_sum_succ hT hu_l hm_le hs
    have hcast :
        (((forcedWeight hT u m + ∑ w ∈ (T.neighborFinset u).erase v,
          forcedWeight hT w (m + 1) : ℤ) : ZMod h)) = 1 := by
      rw [hfw, Int.cast_one]
    push_cast at hcast
    rw [forcedLabeling_get_of_centerDist hT c₁ hadj hu hv]
    have hsolve :
        ω.get u v hadj =
          x - x * ∑ w ∈ (T.neighborFinset u).erase v, (forcedWeight hT w (m + 1) : ZMod h) :=
      eq_sub_of_add_eq hdeg.symm
    calc
      ω.get u v hadj
        = x * 1 -
            x * ∑ w ∈ (T.neighborFinset u).erase v, (forcedWeight hT w (m + 1) : ZMod h) := by
            rw [mul_one]; exact hsolve
      _ = x * ((forcedWeight hT u m : ZMod h) +
            ∑ w ∈ (T.neighborFinset u).erase v, (forcedWeight hT w (m + 1) : ZMod h)) -
            x * ∑ w ∈ (T.neighborFinset u).erase v, (forcedWeight hT w (m + 1) : ZMod h) := by
            rw [hcast]
      _ = x * (forcedWeight hT u m : ZMod h) := by ring

/-- **Forced labeling lemma** in `ZMod h` for any labeling with constant weighted degree
`x : ZMod h` (without assuming `x` arises from a pendant vertex, and valid for all `T.diam`
including `0`). When `Odd T.diam`, `c₁` must belong to `T.center`. -/
theorem eq_mul_forcedLabeling_of_weightedDegree_const {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {h : ℕ}
    {ω : T.EdgeLabeling (ZMod h)} {x : ZMod h} (hx : ∀ v : V, ω.weightedDegree v = x)
    {c₁ : V} (hc₁ : Even T.diam ∨ c₁ ∈ T.center) :
    ∀ e : T.edgeSet, ω e = x * ((forcedLabeling hT c₁ e : ℤ) : ZMod h) := by
  classical
  have hget_noncenter : ∀ ⦃u v : V⦄ (hadj : T.Adj u v), ¬(u ∈ T.center ∧ v ∈ T.center) →
      ω.get u v hadj = x * ((forcedLabeling hT c₁).get u v hadj : ZMod h) := by
    intro u v hadj hnot
    rcases centerDist_adj_of_not_both_mem_center hT hadj hnot with hlt | hgt
    · rw [← EdgeLabeling.get_comm (C := ω) u v hadj.symm,
        ← EdgeLabeling.get_comm (C := forcedLabeling hT c₁) u v hadj.symm]
      have hv_le : centerDist T v ≤ T.diam / 2 := centerDist_le_half_diam hT v
      set d := T.diam / 2 - centerDist T v
      have hv_eq : centerDist T v = T.diam / 2 - d := by omega
      have hu_eq : centerDist T u + 1 = T.diam / 2 - d := by omega
      exact eq_mul_forcedLabeling_layer_aux hT hx c₁ d hadj.symm hv_eq hu_eq
    · have hu_le : centerDist T u ≤ T.diam / 2 := centerDist_le_half_diam hT u
      set d := T.diam / 2 - centerDist T u
      have hu_eq : centerDist T u = T.diam / 2 - d := by omega
      have hv_eq : centerDist T v + 1 = T.diam / 2 - d := by omega
      exact eq_mul_forcedLabeling_layer_aux hT hx c₁ d hadj hu_eq hv_eq
  intro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hadj : T.Adj u v := he
    change ω.get u v hadj = x * ((forcedLabeling hT c₁).get u v hadj : ZMod h)
    by_cases hnot : ¬(u ∈ T.center ∧ v ∈ T.center)
    · exact hget_noncenter hadj hnot
    · push Not at hnot
      have hu_c : u ∈ T.center := hnot.1
      have hv_c : v ∈ T.center := hnot.2
      rcases Nat.even_or_odd T.diam with ⟨k, hk⟩ | ⟨k, hk⟩
      · obtain ⟨c, -, huniq⟩ := hT.existsUnique_mem_center_of_diam_eq_two_mul (k := k) (by omega)
        exact (hadj.ne ((huniq u hu_c).trans (huniq v hv_c).symm)).elim
      · have hodd : Odd T.diam := ⟨k, hk⟩
        have hc₁_mem : c₁ ∈ T.center := hc₁.resolve_left (Nat.not_even_iff_odd.mpr hodd)
        have hcenter := hT.center_eq_pair_of_mem_center_ne_of_diam_eq_two_mul_add_one hk hu_c hv_c
          hadj.ne
        have hc₁_cases : c₁ = u ∨ c₁ = v := by simpa [hcenter] using hc₁_mem
        suffices hpair : ∀ ⦃c₂ : V⦄, c₂ ∈ T.center → c₁ ≠ c₂ → ∀ hadj_c : T.Adj c₁ c₂,
            ω.get c₁ c₂ hadj_c = x * ((forcedLabeling hT c₁).get c₁ c₂ hadj_c : ZMod h) by
          rcases hc₁_cases with rfl | rfl
          · exact hpair hv_c hadj.ne hadj
          · rw [← EdgeLabeling.get_comm (C := ω) u c₁ hadj.symm,
              ← EdgeLabeling.get_comm (C := forcedLabeling hT c₁) u c₁ hadj.symm]
            exact hpair hu_c hadj.symm.ne hadj.symm
        intro c₂ hc₂_mem hne hadj_c
        have hs : (((T.neighborFinset c₁).erase c₂ : Finset V) : Set V) = branchLayer hT c₁ 1 :=
          coe_erase_neighborFinset_center_eq_branchLayer hT hodd hc₁_mem hc₂_mem hne
        have hc₁_0 : c₁ ∈ centerLayer T 0 := centerDist_eq_zero_of_mem_center hc₁_mem
        have hdeg := weightedDegree_eq_get_add_sum_erase ω hadj_c
          (fun w ↦ x * ((forcedWeight hT w 1 : ℤ) : ZMod h))
          fun w hw hadj_w ↦ by
            have hw_mem : w ∈ branchLayer hT c₁ 1 := hs ▸ Finset.mem_coe.mpr hw
            have hw1 : centerDist T w = 1 := (mem_branchLayer_iff hT).mp hw_mem |>.1
            have hc₁_d : centerDist T c₁ = 0 := centerDist_eq_zero_of_mem_center hc₁_mem
            have hnot_cw : ¬(c₁ ∈ T.center ∧ w ∈ T.center) := fun h ↦ by
              have h0 := centerDist_eq_zero_of_mem_center h.2
              omega
            rw [EdgeLabeling.get_comm, hget_noncenter hadj_w.symm (fun h ↦ hnot_cw ⟨h.2, h.1⟩),
              forcedLabeling_get_of_centerDist hT c₁ hadj_w.symm hw1 (by omega)]
        rw [hx c₁, ← Finset.mul_sum] at hdeg
        have hfw := forcedWeight_add_sum_succ hT hc₁_0 (Nat.zero_le _) hs
        have hcast :
            (((forcedWeight hT c₁ 0 + ∑ w ∈ (T.neighborFinset c₁).erase c₂,
              forcedWeight hT w 1 : ℤ) : ZMod h)) = 1 := by
          rw [hfw, Int.cast_one]
        push_cast at hcast
        rw [forcedLabeling_get_of_mem_center hT c₁ hc₁_mem hc₂_mem hadj_c]
        have hsolve :
            ω.get c₁ c₂ hadj_c =
              x - x * ∑ w ∈ (T.neighborFinset c₁).erase c₂, (forcedWeight hT w 1 : ZMod h) :=
          eq_sub_of_add_eq hdeg.symm
        calc
          ω.get c₁ c₂ hadj_c
            = x * 1 -
                x * ∑ w ∈ (T.neighborFinset c₁).erase c₂, (forcedWeight hT w 1 : ZMod h) := by
                rw [mul_one]; exact hsolve
          _ = x * ((forcedWeight hT c₁ 0 : ZMod h) +
                ∑ w ∈ (T.neighborFinset c₁).erase c₂, (forcedWeight hT w 1 : ZMod h)) -
                x * ∑ w ∈ (T.neighborFinset c₁).erase c₂, (forcedWeight hT w 1 : ZMod h) := by
                rw [hcast]
          _ = x * (forcedWeight hT c₁ 0 : ZMod h) := by ring

/-- **Forced labeling lemma** for a magic edge labeling `ω` over `ZMod h` whose pendant edges
carry weight `x : ZMod h`. -/
theorem eq_mul_forcedLabeling_of_isMagicLabeling {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {h : ℕ}
    {ω : T.EdgeLabeling (ZMod h)} (hω : ω.IsMagicLabeling) {x : ZMod h}
    (hx : ∀ ⦃u v : V⦄ (hadj : T.Adj u v), T.IsPendant u → ω.get u v hadj = x)
    {c₁ : V} (hc₁ : Even T.diam ∨ c₁ ∈ T.center) :
    ∀ e : T.edgeSet, ω e = x * ((forcedLabeling hT c₁ e : ℤ) : ZMod h) := by
  by_cases hnt : Nontrivial V
  · obtain ⟨a, -, -, ha_pend, -⟩ := hT.exists_pair_ne_isPendant
    obtain ⟨b, hab, -⟩ := ha_pend.existsUnique_adj
    have hconst : ∀ v : V, ω.weightedDegree v = x := fun v ↦ by
      rw [hω.weightedDegree_eq_of_isPendant ha_pend hab v, hx hab ha_pend]
    exact eq_mul_forcedLabeling_of_weightedDegree_const hT hconst hc₁
  · rw [not_nontrivial_iff_subsingleton] at hnt
    intro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u v => exact (he.ne (Subsingleton.elim u v)).elim

/-- Integer-congruence version of the forced labeling lemma: for any magic edge labeling `ω` over
`ZMod h` whose pendant edges carry `(x : ZMod h)`, every edge `e` satisfies
`ω e = (x : ZMod h) * ((forcedLabeling hT c₁ e : ℤ) : ZMod h)` (and hence for any integer lift
`l e : ℤ` of `ω e`, `l e ≡ x * forcedLabeling hT c₁ e [ZMOD h]`). -/
theorem eq_int_mul_forcedLabeling_of_isMagicLabeling {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {h : ℕ}
    {ω : T.EdgeLabeling (ZMod h)} (hω : ω.IsMagicLabeling) {x : ℤ}
    (hx : ∀ ⦃u v : V⦄ (hadj : T.Adj u v), T.IsPendant u → ω.get u v hadj = (x : ZMod h))
    {c₁ : V} (hc₁ : Even T.diam ∨ c₁ ∈ T.center) (l : T.edgeSet → ℤ)
    (hl : ∀ e : T.edgeSet, (l e : ZMod h) = ω e) :
    ∀ e : T.edgeSet, l e ≡ x * forcedLabeling hT c₁ e [ZMOD h] := by
  intro e
  rw [← ZMod.intCast_eq_intCast_iff, hl e, Int.cast_mul]
  exact eq_mul_forcedLabeling_of_isMagicLabeling hT hω hx hc₁ e

end MainLemma

/-! ### 4. Characterization of `h`-Magic Trees and Divisibility Corollary -/

section MainTheoremAndCorollary

private lemma isMagicLabeling_forcedLabeling_mul {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {h : ℕ} (c₁ : V) {x : ℤ}
    (h1 : ∀ e : T.edgeSet, ¬(x * forcedLabeling hT c₁ e ≡ 0 [ZMOD h]))
    (h2 : ((forcedLabeling hT c₁).compRight
        (fun z : ℤ ↦ (x : ZMod h) * (z : ZMod h))).weightedDegree c₁ = (x : ZMod h) ∧
      ∀ c₂ ∈ T.center,
        ((forcedLabeling hT c₁).compRight
          (fun z : ℤ ↦ (x : ZMod h) * (z : ZMod h))).weightedDegree c₂ = (x : ZMod h)) :
    T.IsMagic (ZMod h) := by
  let φ : ℤ →+ ZMod h :=
    { toFun := fun z ↦ (x : ZMod h) * (z : ZMod h)
      map_zero' := by simp
      map_add' := fun a b ↦ by push_cast; ring }
  let ω : T.EdgeLabeling (ZMod h) := (forcedLabeling hT c₁).compRight φ
  refine isMagic_iff.mpr ⟨ω, fun e hzero ↦ ?_, (x : ZMod h), fun v ↦ ?_⟩
  · apply h1 e
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero, Int.cast_mul]
    exact hzero
  · by_cases hv : v ∈ T.center
    · exact h2.2 v hv
    · rw [EdgeLabeling.weightedDegree_compRight,
        weightedDegree_forcedLabeling_of_not_mem_center hT c₁ hv]
      simp [φ]

/-- **Characterization of `ZMod h`-magic even-diameter trees**: a finite tree `T` of even diameter
`T.diam = 2 * k` with center `c ∈ T.center` is `ZMod h`-magic if and only if there exists `x : ℤ`
such that `x * forcedLabeling hT c e ≢ 0 [ZMOD h]` for every edge `e` and
`x * ∑ i ∈ [1, k], (-1)^(k + i) * |D_{k + 1 - i}| ≡ x [ZMOD h]`. -/
theorem isMagic_zmod_iff_even {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hdiam : T.diam = 2 * k) {c : V} (hc : c ∈ T.center) (h : ℕ) :
    T.IsMagic (ZMod h) ↔
      ∃ x : ℤ,
        (∀ e : T.edgeSet, ¬(x * forcedLabeling hT c e ≡ 0 [ZMOD h])) ∧
        (x * ∑ i ∈ Finset.Icc 1 k,
            (-1 : ℤ) ^ (k + i) * ((centerLayer T (k + 1 - i)).ncard : ℤ) ≡ x [ZMOD h]) := by
  classical
  have heven : Even T.diam := ⟨k, by omega⟩
  have hc_uniq : ∀ v ∈ T.center, v = c := fun v hv ↦
    (hT.existsUnique_mem_center_of_diam_eq_two_mul hdiam).unique hv hc
  constructor
  · intro hmag
    obtain ⟨ω, hω⟩ := isMagic_iff.mp hmag
    by_cases hk0 : k = 0
    · refine ⟨0, fun ⟨e, he⟩ _ ↦ ?_, ?_⟩
      · have hle := hT.dist_le_of_mem_center_of_diam_eq_two_mul hdiam hc
        induction e using Sym2.inductionOn with
        | _ u v =>
          have hu : u = c := (hT.connected.dist_eq_zero_iff.mp (by have := hle u; omega)).symm
          have hv : v = c := (hT.connected.dist_eq_zero_iff.mp (by have := hle v; omega)).symm
          exact (he : T.Adj u v).ne (hu.trans hv.symm)
      · subst hk0
        simp
    · have hd_ne : T.diam ≠ 0 := by omega
      have _ : Nontrivial V := nontrivial_of_diam_ne_zero hd_ne
      obtain ⟨a, -, -, ha_pend, -⟩ := hT.exists_pair_ne_isPendant
      obtain ⟨b, hab, -⟩ := ha_pend.existsUnique_adj
      obtain ⟨x, hx⟩ := ZMod.intCast_surjective (ω.get a b hab)
      have hx_pend : ∀ ⦃u v : V⦄ (hadj : T.Adj u v), T.IsPendant u →
          ω.get u v hadj = (x : ZMod h) := fun u v hadj hu ↦ by
        rw [hx, ← hω.weightedDegree_eq_of_isPendant ha_pend hab u,
          hω.weightedDegree_eq_of_isPendant hu hadj u]
      have hconst : ∀ v : V, ω.weightedDegree v = (x : ZMod h) := fun v ↦ by
        rw [hω.weightedDegree_eq_of_isPendant ha_pend hab v, hx]
      have hmul := eq_mul_forcedLabeling_of_isMagicLabeling hT hω hx_pend (c₁ := c) (Or.inl heven)
      refine ⟨x, fun e he0 ↦ ?_, ?_⟩
      · apply hω.ne_zero e
        rw [hmul e, ← Int.cast_mul, ← Int.cast_zero (R := ZMod h), ZMod.intCast_eq_intCast_iff]
        exact he0
      · rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul]
        let φ : ℤ →+ ZMod h :=
          { toFun := fun z ↦ (x : ZMod h) * (z : ZMod h)
            map_zero' := by simp
            map_add' := fun u w ↦ by push_cast; ring }
        have hω_eq : ω = (forcedLabeling hT c).compRight φ := by
          funext e
          exact hmul e
        have hc_deg := hconst c
        rw [hω_eq, EdgeLabeling.weightedDegree_compRight,
          weightedDegree_forcedLabeling_even_center hT hdiam hc c] at hc_deg
        exact hc_deg
  · rintro ⟨x, h1, h2⟩
    let φ : ℤ →+ ZMod h :=
      { toFun := fun z ↦ (x : ZMod h) * (z : ZMod h)
        map_zero' := by simp
        map_add' := fun u w ↦ by push_cast; ring }
    have hc_deg :
        ((forcedLabeling hT c).compRight
          (fun z : ℤ ↦ (x : ZMod h) * (z : ZMod h))).weightedDegree c = (x : ZMod h) := by
      change ((forcedLabeling hT c).compRight φ).weightedDegree c = (x : ZMod h)
      rw [EdgeLabeling.weightedDegree_compRight,
        weightedDegree_forcedLabeling_even_center hT hdiam hc c]
      dsimp [φ]
      rw [← Int.cast_mul, ZMod.intCast_eq_intCast_iff]
      exact h2
    exact isMagicLabeling_forcedLabeling_mul hT c h1
      ⟨hc_deg, fun c₂ hc₂ ↦ hc_uniq c₂ hc₂ ▸ hc_deg⟩

/-- **Characterization of `ZMod h`-magic odd-diameter trees**: a finite tree `T` of odd diameter
`T.diam = 2 * k + 1` with distinct center vertices `c₁, c₂ ∈ T.center` is `ZMod h`-magic if and
only if there exists `x : ℤ` such that `x * forcedLabeling hT c₁ e ≢ 0 [ZMOD h]` for every edge
`e` and
`x * ∑ i ∈ [1, k], (-1)^i |D^{c₁}_{k+1-i}| ≡ x * ∑ i ∈ [1, k], (-1)^i |D^{c₂}_{k+1-i}| [ZMOD h]`.
-/
theorem isMagic_zmod_iff_odd {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hdiam : T.diam = 2 * k + 1) {c₁ c₂ : V} (hc₁ : c₁ ∈ T.center)
    (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂) (h : ℕ) :
    T.IsMagic (ZMod h) ↔
      ∃ x : ℤ,
        (∀ e : T.edgeSet, ¬(x * forcedLabeling hT c₁ e ≡ 0 [ZMOD h])) ∧
        (x * ∑ i ∈ Finset.Icc 1 k,
            (-1 : ℤ) ^ i * ((branchLayer hT c₁ (k + 1 - i)).ncard : ℤ) ≡
          x * ∑ i ∈ Finset.Icc 1 k,
            (-1 : ℤ) ^ i * ((branchLayer hT c₂ (k + 1 - i)).ncard : ℤ) [ZMOD h]) := by
  classical
  have hcenter := hT.center_eq_pair_of_mem_center_ne_of_diam_eq_two_mul_add_one hdiam hc₁ hc₂ hne
  have hφ_deg₁ : ∀ x : ℤ,
      ((forcedLabeling hT c₁).compRight (fun z : ℤ ↦ (x : ZMod h) * (z : ZMod h))).weightedDegree
        c₁ = (x : ZMod h) := fun x ↦ by
    let φ : ℤ →+ ZMod h :=
      { toFun := fun z ↦ (x : ZMod h) * (z : ZMod h)
        map_zero' := by simp
        map_add' := fun u w ↦ by push_cast; ring }
    change ((forcedLabeling hT c₁).compRight φ).weightedDegree c₁ = (x : ZMod h)
    rw [EdgeLabeling.weightedDegree_compRight,
      weightedDegree_forcedLabeling_odd_left hT hdiam hc₁ hc₂ hne]
    simp [φ]
  have hdeg₂_iff : ∀ x : ℤ,
      ((forcedLabeling hT c₁).compRight (fun z : ℤ ↦ (x : ZMod h) * (z : ZMod h))).weightedDegree
        c₂ = (x : ZMod h) ↔
      (x * ∑ i ∈ Finset.Icc 1 k,
          (-1 : ℤ) ^ i * ((branchLayer hT c₁ (k + 1 - i)).ncard : ℤ) ≡
        x * ∑ i ∈ Finset.Icc 1 k,
          (-1 : ℤ) ^ i * ((branchLayer hT c₂ (k + 1 - i)).ncard : ℤ) [ZMOD h]) := by
    intro x
    let φ : ℤ →+ ZMod h :=
      { toFun := fun z ↦ (x : ZMod h) * (z : ZMod h)
        map_zero' := by simp
        map_add' := fun u w ↦ by push_cast; ring }
    change ((forcedLabeling hT c₁).compRight φ).weightedDegree c₂ = (x : ZMod h) ↔ _
    rw [EdgeLabeling.weightedDegree_compRight,
      weightedDegree_forcedLabeling_odd_right hT hdiam hc₁ hc₂ hne]
    dsimp [φ]
    set S₁ : ℤ := ∑ i ∈ Finset.Icc 1 k, (-1 : ℤ) ^ i * ((branchLayer hT c₁ (k + 1 - i)).ncard : ℤ)
    set S₂ : ℤ := ∑ i ∈ Finset.Icc 1 k, (-1 : ℤ) ^ i * ((branchLayer hT c₂ (k + 1 - i)).ncard : ℤ)
    have h_lhs :
        (x : ZMod h) * ((1 + (-1 : ℤ) ^ k * (-S₁ + S₂) : ℤ) : ZMod h) =
          ((x * (1 + (-1 : ℤ) ^ k * (-S₁ + S₂)) : ℤ) : ZMod h) := by
      rw [Int.cast_mul]
    have h_rhs : (x : ZMod h) = ((x * 1 : ℤ) : ZMod h) := by simp
    rw [h_lhs, h_rhs, ZMod.intCast_eq_intCast_iff]
    have hpow_ne : ((-1 : ℤ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul]
      have heven : Even (k * 2) := ⟨k, by omega⟩
      exact heven.neg_one_pow
    constructor
    · intro hmod
      have hdiff : x * ((-1 : ℤ) ^ k * (-S₁ + S₂)) ≡ 0 [ZMOD h] := by
        have hsub := hmod.sub_right x
        have heq : x * (1 + (-1 : ℤ) ^ k * (-S₁ + S₂)) - x = x * ((-1 : ℤ) ^ k * (-S₁ + S₂)) := by
          ring
        have heq0 : x * 1 - x = 0 := by ring
        rwa [heq, heq0] at hsub
      have hmul_pow := hdiff.mul_left ((-1 : ℤ) ^ k)
      have heq' : (-1 : ℤ) ^ k * (x * ((-1 : ℤ) ^ k * (-S₁ + S₂))) = x * S₂ - x * S₁ := by
        calc
          (-1 : ℤ) ^ k * (x * ((-1 : ℤ) ^ k * (-S₁ + S₂)))
            = ((-1 : ℤ) ^ k) ^ 2 * (x * (-S₁ + S₂)) := by ring
          _ = 1 * (x * (-S₁ + S₂)) := by rw [hpow_ne]
          _ = x * S₂ - x * S₁ := by ring
      rw [heq', mul_zero] at hmul_pow
      exact Int.modEq_iff_dvd.mpr (Int.modEq_zero_iff_dvd.mp hmul_pow)
    · intro hmod
      have hdiff : x * (-S₁ + S₂) ≡ 0 [ZMOD h] := by
        have heq : x * (-S₁ + S₂) = x * S₂ - x * S₁ := by ring
        rw [heq]
        exact Int.modEq_zero_iff_dvd.mpr (Int.modEq_iff_dvd.mp hmod)
      have hmul_pow := (hdiff.mul_left ((-1 : ℤ) ^ k)).add_left x
      have heq1 : x + (-1 : ℤ) ^ k * (x * (-S₁ + S₂)) = x * (1 + (-1 : ℤ) ^ k * (-S₁ + S₂)) := by
        ring
      have heq2 : x + (-1 : ℤ) ^ k * 0 = x * 1 := by ring
      rwa [heq1, heq2] at hmul_pow
  constructor
  · intro hmag
    obtain ⟨ω, hω⟩ := isMagic_iff.mp hmag
    have _ : Nontrivial V := ⟨⟨c₁, c₂, hne⟩⟩
    obtain ⟨a, -, -, ha_pend, -⟩ := hT.exists_pair_ne_isPendant
    obtain ⟨b, hab, -⟩ := ha_pend.existsUnique_adj
    obtain ⟨x, hx⟩ := ZMod.intCast_surjective (ω.get a b hab)
    have hx_pend : ∀ ⦃u v : V⦄ (hadj : T.Adj u v), T.IsPendant u →
        ω.get u v hadj = (x : ZMod h) := fun u v hadj hu ↦ by
      rw [hx, ← hω.weightedDegree_eq_of_isPendant ha_pend hab u,
        hω.weightedDegree_eq_of_isPendant hu hadj u]
    have hconst : ∀ v : V, ω.weightedDegree v = (x : ZMod h) := fun v ↦ by
      rw [hω.weightedDegree_eq_of_isPendant ha_pend hab v, hx]
    have hmul := eq_mul_forcedLabeling_of_isMagicLabeling hT hω hx_pend (Or.inr hc₁)
    refine ⟨x, fun e he0 ↦ ?_, (hdeg₂_iff x).mp ?_⟩
    · apply hω.ne_zero e
      rw [hmul e, ← Int.cast_mul, ← Int.cast_zero (R := ZMod h), ZMod.intCast_eq_intCast_iff]
      exact he0
    · have hω_eq : ω = (forcedLabeling hT c₁).compRight (fun z : ℤ ↦ (x : ZMod h) * (z : ZMod h)) :=
        funext fun e ↦ hmul e
      rw [← hω_eq]
      exact hconst c₂
  · rintro ⟨x, h1, h2⟩
    refine isMagicLabeling_forcedLabeling_mul hT c₁ h1 ⟨hφ_deg₁ x, fun c' hc' ↦ ?_⟩
    have hc'_cases : c' = c₁ ∨ c' = c₂ := by simpa [hcenter] using hc'
    rcases hc'_cases with rfl | rfl
    · exact hφ_deg₁ x
    · exact (hdeg₂_iff x).mpr h2

/-- **Even-diameter divisibility corollary (constant weighted degree form)**: if `T` has
even diameter `T.diam = 2 * k` with center `c ∈ T.center` and `ω : T.EdgeLabeling (ZMod h)` has
constant weighted degree `(x : ZMod h)`, then
`x * ∑ i ∈ [1, k + 1], (-1)^(k + i) * |D_{k + 1 - i}| ≡ 0 [ZMOD h]`. -/
theorem cor_even_of_weightedDegree_const {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {k : ℕ}
    (hdiam : T.diam = 2 * k) {c : V} (hc : c ∈ T.center) {h : ℕ}
    {ω : T.EdgeLabeling (ZMod h)} {x : ℤ} (hx : ∀ v : V, ω.weightedDegree v = (x : ZMod h)) :
    x * ∑ i ∈ Finset.Icc 1 (k + 1),
        (-1 : ℤ) ^ (k + i) * ((centerLayer T (k + 1 - i)).ncard : ℤ) ≡ 0 [ZMOD h] := by
  have heven : Even T.diam := ⟨k, by omega⟩
  have hmul := eq_mul_forcedLabeling_of_weightedDegree_const hT hx (Or.inl heven) (c₁ := c)
  let φ : ℤ →+ ZMod h :=
    { toFun := fun z ↦ (x : ZMod h) * (z : ZMod h)
      map_zero' := by simp
      map_add' := fun u w ↦ by push_cast; ring }
  have hω_eq : ω = (forcedLabeling hT c).compRight φ := funext fun e ↦ hmul e
  have hc_deg := hx c
  rw [hω_eq, EdgeLabeling.weightedDegree_compRight,
    weightedDegree_forcedLabeling_even_center hT hdiam hc c] at hc_deg
  dsimp [φ] at hc_deg
  rw [← Int.cast_mul, ZMod.intCast_eq_intCast_iff] at hc_deg
  have hc_layer : c ∈ centerLayer T 0 := centerDist_eq_zero_of_mem_center hc
  have hcenter0 : centerLayer T 0 = {c} := centerLayer_zero_of_even hT heven hc
  have hcard0 : (centerLayer T 0).ncard = 1 := by rw [hcenter0, Set.ncard_singleton]
  have hpow : (-1 : ℤ) ^ (k + (k + 1)) = -1 := by
    have hodd : Odd (k + (k + 1)) := ⟨k, by omega⟩
    exact hodd.neg_one_pow
  rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, hcard0, Nat.cast_one, mul_one, hpow,
    mul_add, mul_neg_one]
  set S : ℤ := ∑ i ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k + i) * ((centerLayer T (k + 1 - i)).ncard : ℤ)
  have heq : x * S + -x = x * S - x := by ring
  change x * S + -x ≡ 0 [ZMOD h]
  rw [heq]
  exact Int.modEq_zero_iff_dvd.mpr (Int.modEq_iff_dvd.mp hc_deg.symm)

/-- **Even-diameter divisibility corollary**: for an even-diameter tree `T.diam = 2 * k`
with `0 < k`, if `ω` is a `ZMod h`-magic labeling with pendant weight `(x : ZMod h)`, then
`x * ∑ i ∈ [1, k + 1], (-1)^(k + i) * |D_{k + 1 - i}| ≡ 0 [ZMOD h]`. -/
theorem cor_even_of_isMagicLabeling {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {k : ℕ} (hk : 0 < k)
    (hdiam : T.diam = 2 * k) {c : V} (hc : c ∈ T.center) {h : ℕ}
    {ω : T.EdgeLabeling (ZMod h)} (hω : ω.IsMagicLabeling) {x : ℤ}
    (hx : ∀ ⦃u v : V⦄ (hadj : T.Adj u v), T.IsPendant u → ω.get u v hadj = (x : ZMod h)) :
    x * ∑ i ∈ Finset.Icc 1 (k + 1),
        (-1 : ℤ) ^ (k + i) * ((centerLayer T (k + 1 - i)).ncard : ℤ) ≡ 0 [ZMOD h] := by
  have hd_ne : T.diam ≠ 0 := by omega
  have _ : Nontrivial V := nontrivial_of_diam_ne_zero hd_ne
  obtain ⟨a, -, -, ha_pend, -⟩ := hT.exists_pair_ne_isPendant
  obtain ⟨b, hab, -⟩ := ha_pend.existsUnique_adj
  have hconst : ∀ v : V, ω.weightedDegree v = (x : ZMod h) := fun v ↦ by
    rw [hω.weightedDegree_eq_of_isPendant ha_pend hab v, hx hab ha_pend]
  exact cor_even_of_weightedDegree_const hT hdiam hc hconst

/-- **Odd-diameter divisibility corollary (constant weighted degree form)**: if `T` has
odd diameter `T.diam = 2 * k + 1` with distinct center vertices `c₁, c₂ ∈ T.center` and
`ω : T.EdgeLabeling (ZMod h)` has constant weighted degree `(x : ZMod h)`, then
`x * ∑ i ∈ [1, k], (-1)^i * (|D^{c₁}_{k + 1 - i}| - |D^{c₂}_{k + 1 - i}|) ≡ 0 [ZMOD h]`. -/
theorem cor_odd_of_weightedDegree_const {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {k : ℕ}
    (hdiam : T.diam = 2 * k + 1) {c₁ c₂ : V} (hc₁ : c₁ ∈ T.center) (hc₂ : c₂ ∈ T.center)
    (hne : c₁ ≠ c₂) {h : ℕ} {ω : T.EdgeLabeling (ZMod h)} {x : ℤ}
    (hx : ∀ v : V, ω.weightedDegree v = (x : ZMod h)) :
    x * ∑ i ∈ Finset.Icc 1 k, (-1 : ℤ) ^ i *
        (((branchLayer hT c₁ (k + 1 - i)).ncard : ℤ) -
          ((branchLayer hT c₂ (k + 1 - i)).ncard : ℤ)) ≡ 0 [ZMOD h] := by
  have hmul := eq_mul_forcedLabeling_of_weightedDegree_const hT hx (Or.inr hc₁)
  let φ : ℤ →+ ZMod h :=
    { toFun := fun z ↦ (x : ZMod h) * (z : ZMod h)
      map_zero' := by simp
      map_add' := fun u w ↦ by push_cast; ring }
  have hω_eq : ω = (forcedLabeling hT c₁).compRight φ := funext fun e ↦ hmul e
  have hc₂_deg := hx c₂
  rw [hω_eq, EdgeLabeling.weightedDegree_compRight,
    weightedDegree_forcedLabeling_odd_right hT hdiam hc₁ hc₂ hne] at hc₂_deg
  dsimp [φ] at hc₂_deg
  set S₁ : ℤ := ∑ i ∈ Finset.Icc 1 k, (-1 : ℤ) ^ i * ((branchLayer hT c₁ (k + 1 - i)).ncard : ℤ)
  set S₂ : ℤ := ∑ i ∈ Finset.Icc 1 k, (-1 : ℤ) ^ i * ((branchLayer hT c₂ (k + 1 - i)).ncard : ℤ)
  rw [← Int.cast_mul, ZMod.intCast_eq_intCast_iff] at hc₂_deg
  have hdiff : x * ((-1 : ℤ) ^ k * (-S₁ + S₂)) ≡ 0 [ZMOD h] := by
    have hsub := hc₂_deg.sub_right x
    have heq1 : x * (1 + (-1 : ℤ) ^ k * (-S₁ + S₂)) - x = x * ((-1 : ℤ) ^ k * (-S₁ + S₂)) := by
      ring
    have heq0 : x - x = 0 := by ring
    rwa [heq1, heq0] at hsub
  have hpow_ne : ((-1 : ℤ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul]
    have heven : Even (k * 2) := ⟨k, by omega⟩
    exact heven.neg_one_pow
  have hmul_pow := hdiff.mul_left (-((-1 : ℤ) ^ k))
  have hsum_split :
      ∑ i ∈ Finset.Icc 1 k, (-1 : ℤ) ^ i *
          (((branchLayer hT c₁ (k + 1 - i)).ncard : ℤ) -
            ((branchLayer hT c₂ (k + 1 - i)).ncard : ℤ)) = S₁ - S₂ := by
    simp only [mul_sub, Finset.sum_sub_distrib, S₁, S₂]
  have heq_lhs :
      -((-1 : ℤ) ^ k) * (x * ((-1 : ℤ) ^ k * (-S₁ + S₂))) = x * (S₁ - S₂) := by
    calc
      -((-1 : ℤ) ^ k) * (x * ((-1 : ℤ) ^ k * (-S₁ + S₂)))
        = -(((-1 : ℤ) ^ k) ^ 2 * (x * (-S₁ + S₂))) := by ring
      _ = -(1 * (x * (-S₁ + S₂))) := by rw [hpow_ne]
      _ = x * (S₁ - S₂) := by ring
  rw [hsum_split, ← heq_lhs]
  simpa using hmul_pow

/-- **Odd-diameter divisibility corollary**: for an odd-diameter tree `T.diam = 2 * k + 1`
with distinct center vertices `c₁, c₂ ∈ T.center`, if `ω` is a `ZMod h`-magic labeling with
pendant weight `(x : ZMod h)`, then
`x * ∑ i ∈ [1, k], (-1)^i * (|D^{c₁}_{k + 1 - i}| - |D^{c₂}_{k + 1 - i}|) ≡ 0 [ZMOD h]`. -/
theorem cor_odd_of_isMagicLabeling {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {k : ℕ}
    (hdiam : T.diam = 2 * k + 1) {c₁ c₂ : V} (hc₁ : c₁ ∈ T.center) (hc₂ : c₂ ∈ T.center)
    (hne : c₁ ≠ c₂) {h : ℕ} {ω : T.EdgeLabeling (ZMod h)} (hω : ω.IsMagicLabeling) {x : ℤ}
    (hx : ∀ ⦃u v : V⦄ (hadj : T.Adj u v), T.IsPendant u → ω.get u v hadj = (x : ZMod h)) :
    x * ∑ i ∈ Finset.Icc 1 k, (-1 : ℤ) ^ i *
        (((branchLayer hT c₁ (k + 1 - i)).ncard : ℤ) -
          ((branchLayer hT c₂ (k + 1 - i)).ncard : ℤ)) ≡ 0 [ZMOD h] := by
  have _ : Nontrivial V := ⟨⟨c₁, c₂, hne⟩⟩
  obtain ⟨a, -, -, ha_pend, -⟩ := hT.exists_pair_ne_isPendant
  obtain ⟨b, hab, -⟩ := ha_pend.existsUnique_adj
  have hconst : ∀ v : V, ω.weightedDegree v = (x : ZMod h) := fun v ↦ by
    rw [hω.weightedDegree_eq_of_isPendant ha_pend hab v, hx hab ha_pend]
  exact cor_odd_of_weightedDegree_const hT hdiam hc₁ hc₂ hne hconst

end MainTheoremAndCorollary

end Papers.arxiv_2202_09477

