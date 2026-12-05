module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingli Ran, Yaoyao Zhang, Zhao Zhang, "A
   parallel algorithm for minimum weight set cover with small neighborhood property",
   arXiv:2202.03872, https://arxiv.org/abs/2202.03872. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03872.LayerDecomp
public import Papers.arxiv_2202_03872.LayeredMIS
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Counterexample to Literal Algorithm 2 Line 9 (`main.tex:271, 303`)

Constructs an explicit 5-element, 4-set, strictly positive-weight `2`-SNC set system
(`line9Counterexample`) showing that literal Line 9 of Algorithm 2 (`main.tex:303`, restricting
`e ∈ I` to `⋃_{j=k}^L Z_j`) is not always executable, whereas restricting each `e ∈ I` to
`⋃_{j=L(e)}^L Z_j` is always `τ`-collapsible and preserves all downstream coverage and
approximation guarantees.

## Main definitions

* `Papers.arxiv_2202_03872.line9Set`, `line9Weight`, `line9Counterexample`: the 5-element
  `2`-SNC instance with layer decomposition `[{0, 1, 2, 3}, {4}]`.

## Main results

* `Papers.arxiv_2202_03872.line9Counterexample_valid`: verifies coverability, strictly positive
  weights, the `2`-SNC property, and the exact layer decomposition `[{0, 1, 2, 3}, {4}]`.
* `Papers.arxiv_2202_03872.algorithm2_line9_literal_counterexample`: verifies that `{0, 4}` is a
  valid layered MIS at `k = 0`, refutes `2`-collapsibility of `4` on `⋃_{j=0}^1 Z_j`, and verifies
  `2`-collapsibility of `4` on `⋃_{j ≥ L(4)} Z_j`.
-/

public section

namespace Papers.arxiv_2202_03872

section Line9Counterexample

/-- Ground sets of the 5-element, 4-set, `2`-SNC counterexample to literal Algorithm 2 Line 9
(`main.tex:303`): `0 = v`, `1 = u₁`, `2 = u₂`, `3 = u₃`, `4 = e`. -/
def line9Set : Fin 4 → Finset (Fin 5)
  | 0 => {0, 1, 2, 3}
  | 1 => {1, 4}
  | 2 => {2, 4}
  | 3 => {3, 4}

/-- Strictly positive weights `(4, 1, 1, 1)` on `line9Set`. -/
def line9Weight (S : Finset (Fin 5)) : ℝ :=
  if S = line9Set 0 then 4 else 1

/-- Concrete 5-element, 4-set weighted set system refuting literal Algorithm 2 Line 9
(`main.tex:303`) while satisfying all standing paper assumptions (`2`-SNC, coverable, strictly
positive weights). -/
def line9Counterexample : WeightedSetSystem (Fin 5) where
  ground := Finset.univ
  sets := {line9Set 0, line9Set 1, line9Set 2, line9Set 3}
  weight := line9Weight

/-- `line9Counterexample` has 5 ground elements. -/
theorem line9Counterexample_ground_card : line9Counterexample.ground.card = 5 := by
  decide

/-- `line9Counterexample` has 4 sets. -/
theorem line9Counterexample_sets_card : line9Counterexample.sets.card = 4 := by
  decide

/-- Every element of `Fin 5` belongs to `line9Counterexample.ground`. -/
theorem mem_line9Counterexample_ground (x : Fin 5) : x ∈ line9Counterexample.ground := by
  unfold line9Counterexample
  exact Finset.mem_univ x

/-- `line9Counterexample` is coverable with strictly positive weights and has the `2`-SNC
property, with layer decomposition `[{0, 1, 2, 3}, {4}]`. -/
theorem line9Counterexample_valid :
    line9Counterexample.Coverable ∧
    (∀ S ∈ line9Counterexample.sets, 0 < line9Counterexample.weight S) ∧
    line9Counterexample.HasTauSNC 2 ∧
    layerDecomp line9Counterexample.toSetSystem 2 = [{0, 1, 2, 3}, {4}] := by
  have hcov : line9Counterexample.Coverable := by
    rw [line9Counterexample.toSetSystem.coverable_iff]
    intro x _
    rw [mem_coverUnion_iff]
    fin_cases x
    · exact ⟨line9Set 0, by simp [line9Counterexample], by decide⟩
    · exact ⟨line9Set 0, by simp [line9Counterexample], by decide⟩
    · exact ⟨line9Set 0, by simp [line9Counterexample], by decide⟩
    · exact ⟨line9Set 0, by simp [line9Counterexample], by decide⟩
    · exact ⟨line9Set 1, by simp [line9Counterexample], by decide⟩
  have hwPos : ∀ S ∈ line9Counterexample.sets, 0 < line9Counterexample.weight S := by
    intro S _
    change 0 < line9Weight S
    unfold line9Weight
    split_ifs <;> norm_num
  have hSNC0123 : ∀ x : Fin 5, x ≠ 4 →
      IsTauSNCElement line9Counterexample.sets 2 Finset.univ x := by
    intro x hx
    rw [isTauSNCElement_iff]
    refine ⟨Finset.mem_univ x, fun S' hS' => isTauCollapsible_of_card_le ?_⟩
    have hle : (neighborhood S' x).card ≤ (neighborhood line9Counterexample.sets x).card :=
      Finset.card_le_card ((neighborhood_subset S' x).trans hS')
    refine hle.trans ?_
    fin_cases x
    · have hsub : neighborhood line9Counterexample.sets 0 ⊆ {line9Set 0} := by
        intro S hS
        obtain ⟨hSG, h0S⟩ := mem_neighborhood_iff.mp hS
        simp only [line9Counterexample, Finset.mem_insert, Finset.mem_singleton] at hSG
        rcases hSG with rfl | rfl | rfl | rfl <;> simp [line9Set] at h0S ⊢
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : neighborhood line9Counterexample.sets 1 ⊆ {line9Set 0, line9Set 1} := by
        intro S hS
        obtain ⟨hSG, h1S⟩ := mem_neighborhood_iff.mp hS
        simp only [line9Counterexample, Finset.mem_insert, Finset.mem_singleton] at hSG
        rcases hSG with rfl | rfl | rfl | rfl <;> simp [line9Set] at h1S ⊢
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : neighborhood line9Counterexample.sets 2 ⊆ {line9Set 0, line9Set 2} := by
        intro S hS
        obtain ⟨hSG, h2S⟩ := mem_neighborhood_iff.mp hS
        simp only [line9Counterexample, Finset.mem_insert, Finset.mem_singleton] at hSG
        rcases hSG with rfl | rfl | rfl | rfl <;> simp [line9Set] at h2S ⊢
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : neighborhood line9Counterexample.sets 3 ⊆ {line9Set 0, line9Set 3} := by
        intro S hS
        obtain ⟨hSG, h3S⟩ := mem_neighborhood_iff.mp hS
        simp only [line9Counterexample, Finset.mem_insert, Finset.mem_singleton] at hSG
        rcases hSG with rfl | rfl | rfl | rfl <;> simp [line9Set] at h3S ⊢
      exact (Finset.card_le_card hsub).trans (by decide)
    · exact absurd rfl hx
  have h4notSNC : ¬ IsTauSNCElement line9Counterexample.sets 2 Finset.univ (4 : Fin 5) := by
    rw [isTauSNCElement_iff_no_shattered]
    rintro ⟨_, hno⟩
    apply hno
    refine ⟨({1, 2, 3} : Finset (Fin 5)), by decide, ?_⟩
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨line9Set 1, mem_neighborhood_iff.mpr ⟨by simp [line9Counterexample], by decide⟩,
        by decide⟩
    · exact ⟨line9Set 2, mem_neighborhood_iff.mpr ⟨by simp [line9Counterexample], by decide⟩,
        by decide⟩
    · exact ⟨line9Set 3, mem_neighborhood_iff.mpr ⟨by simp [line9Counterexample], by decide⟩,
        by decide⟩
  have hsnc : line9Counterexample.HasTauSNC 2 := by
    rw [line9Counterexample.toSetSystem.hasTauSNC_iff]
    intro X' _ hne
    by_cases hother : ∃ x ∈ X', x ≠ (4 : Fin 5)
    · obtain ⟨x, hxX', hx4⟩ := hother
      exact ⟨x, hxX', (hSNC0123 x hx4).mono Finset.Subset.rfl (Finset.subset_univ X') hxX'⟩
    · push Not at hother
      obtain ⟨x, hxX'⟩ := hne
      have hx4 : x = 4 := hother x hxX'
      subst hx4
      have hX'eq : X' = {4} := by
        ext z
        simp only [Finset.mem_singleton]
        exact ⟨fun hz => hother z hz, fun h => h ▸ hxX'⟩
      refine ⟨4, hxX', isTauSNCElement_iff.mpr ⟨hxX', fun S' _ => ?_⟩⟩
      rw [isTauCollapsible_iff]
      by_cases hS'ne : (neighborhood S' (4 : Fin 5)).Nonempty
      · obtain ⟨T, hT⟩ := hS'ne
        refine ⟨{T}, isBaseGroupSet_iff.mpr ⟨Finset.singleton_subset_iff.mpr hT, by simp, ?_⟩⟩
        intro z hz
        have hz4 : z = 4 :=
          Finset.mem_singleton.mp (hX'eq ▸ (mem_restrictedNeighborhood_iff.mp hz).1)
        subst hz4
        rw [coverUnion_singleton]
        exact (mem_neighborhood_iff.mp hT).2
      · rw [Finset.not_nonempty_iff_eq_empty] at hS'ne
        refine ⟨∅, isBaseGroupSet_iff.mpr ⟨Finset.empty_subset _, by simp, ?_⟩⟩
        intro z hz
        obtain ⟨_, T, hTS', h4T, _⟩ := mem_restrictedNeighborhood_iff.mp hz
        exact absurd (mem_neighborhood_iff.mpr ⟨hTS', h4T⟩) (hS'ne ▸ Finset.notMem_empty T)
  have hlayers : layerDecomp line9Counterexample.toSetSystem 2 = [{0, 1, 2, 3}, {4}] := by
    have hld := isLayerDecomp_layerDecomp hsnc
    have hZ0 : sncElements line9Counterexample.sets 2 Finset.univ = {0, 1, 2, 3} := by
      ext x
      rw [mem_sncElements_iff]
      fin_cases x
      · simp [hSNC0123 0 (by decide)]
      · simp [hSNC0123 1 (by decide)]
      · simp [hSNC0123 2 (by decide)]
      · simp [hSNC0123 3 (by decide)]
      · simp [h4notSNC]
    have hlenPos : 0 < (layerDecomp line9Counterexample.toSetSystem 2).length := by
      by_contra h0
      have hlen0 : (layerDecomp line9Counterexample.toSetSystem 2).length = 0 := by omega
      have hnil : layerDecomp line9Counterexample.toSetSystem 2 = [] :=
        List.eq_nil_of_length_eq_zero hlen0
      have hu := hld.union_eq
      rw [hnil, upperUnion_nil] at hu
      have h0 : (0 : Fin 5) ∈ line9Counterexample.ground := Finset.mem_univ 0
      rw [← hu] at h0
      exact Finset.notMem_empty 0 h0
    have hL0 : (layerDecomp line9Counterexample.toSetSystem 2)[0] = {0, 1, 2, 3} := by
      rw [hld.layer_eq_snc 0 hlenPos, hld.union_eq]
      exact hZ0
    have hU1 : upperUnion (layerDecomp line9Counterexample.toSetSystem 2) 1 = {4} := by
      have hu0 := hld.union_eq
      rw [upperUnion_eq_getElem_union_succ hlenPos, hL0] at hu0
      have hdisj : Disjoint ({0, 1, 2, 3} : Finset (Fin 5))
          (upperUnion (layerDecomp line9Counterexample.toSetSystem 2) 1) := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        obtain ⟨j, hj1, hxj⟩ := mem_upperUnion_iff.mp hx1
        have hpw := List.pairwise_iff_getElem.mp hld.pairwise_disjoint 0 j.1 hlenPos j.2 (by omega)
        rw [hL0] at hpw
        exact Finset.disjoint_left.mp hpw hx0 hxj
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx1
        by_contra hx4
        have hx0 : x ∈ ({0, 1, 2, 3} : Finset (Fin 5)) := by fin_cases x <;> simp_all
        exact Finset.disjoint_left.mp hdisj hx0 hx1
      · rintro rfl
        have h4mem : (4 : Fin 5) ∈ ({0, 1, 2, 3} : Finset (Fin 5)) ∪
            upperUnion (layerDecomp line9Counterexample.toSetSystem 2) 1 := by
          rw [hu0]; exact Finset.mem_univ 4
        rcases Finset.mem_union.mp h4mem with h0 | h1
        · simp at h0
        · exact h1
    have hlenGt1 : 1 < (layerDecomp line9Counterexample.toSetSystem 2).length := by
      have h4mem : (4 : Fin 5) ∈ upperUnion (layerDecomp line9Counterexample.toSetSystem 2) 1 := by
        rw [hU1]; exact Finset.mem_singleton_self 4
      obtain ⟨j, hj1, _⟩ := mem_upperUnion_iff.mp h4mem
      omega
    have hL1 : (layerDecomp line9Counterexample.toSetSystem 2)[1] = {4} := by
      have hne1 := hld.nonempty 1 hlenGt1
      have hsub1 : (layerDecomp line9Counterexample.toSetSystem 2)[1] ⊆ {4} := by
        rw [← hU1]
        intro x hx
        exact mem_upperUnion_iff.mpr ⟨⟨1, hlenGt1⟩, le_rfl, hx⟩
      exact Finset.Subset.antisymm hsub1 (by
        obtain ⟨x, hx⟩ := hne1
        have hx4 : x = 4 := Finset.mem_singleton.mp (hsub1 hx)
        subst hx4
        exact Finset.singleton_subset_iff.mpr hx)
    have hlenEq2 : (layerDecomp line9Counterexample.toSetSystem 2).length = 2 := by
      by_contra hne2
      have hgt2 : 2 < (layerDecomp line9Counterexample.toSetSystem 2).length := by omega
      obtain ⟨x, hx⟩ := hld.nonempty 2 hgt2
      have hxU1 : x ∈ upperUnion (layerDecomp line9Counterexample.toSetSystem 2) 1 :=
        mem_upperUnion_iff.mpr ⟨⟨2, hgt2⟩, Nat.le_succ 1, hx⟩
      rw [hU1, Finset.mem_singleton] at hxU1
      subst hxU1
      have hpw := List.pairwise_iff_getElem.mp hld.pairwise_disjoint 1 2 hlenGt1 hgt2 (by omega)
      rw [hL1] at hpw
      exact Finset.disjoint_left.mp hpw (Finset.mem_singleton_self 4) hx
    cases hList : layerDecomp line9Counterexample.toSetSystem 2 with
    | nil => simp [hList] at hlenEq2
    | cons a rest =>
      cases rest with
      | nil => simp [hList] at hlenEq2
      | cons b rest' =>
        cases rest' with
        | nil =>
          simp only [hList, List.getElem_cons_zero] at hL0
          simp only [hList, List.getElem_cons_succ, List.getElem_cons_zero] at hL1
          rw [hL0, hL1]
        | cons c rest'' => simp [hList] at hlenEq2
  exact ⟨hcov, hwPos, hsnc, hlayers⟩

/-- **Counterexample to Literal Algorithm 2 Line 9 (`main.tex:271, 303`)**:
On the valid `2`-SNC instance `line9Counterexample` (layer decomposition `[{0,1,2,3}, {4}]`),
at layer `k = 0` with `B = line9Counterexample.sets`, the set `I = {0, 4}` is a valid layered MIS
(`IsLayeredMIS`), yet `4 ∈ I` has **no** `2`-base group set restricted to `⋃_{j=0}^1 Z_j = X`
as written in literal Line 9 (`main.tex:303`); whereas restricting to `⋃_{j ≥ L(4)} Z_j = {4}`
(the sharp `L(e)` repair) **is** `2`-collapsible. -/
theorem algorithm2_line9_literal_counterexample :
    let layers := layerDecomp line9Counterexample.toSetSystem 2
    let B := line9Counterexample.sets
    IsLayeredMIS layers 0 B {0, 4} ∧
    ¬ IsTauCollapsible 2 (4 : Fin 5) (upperUnion layers 0) (neighborhood B 4) ∧
    IsTauCollapsible 2 (4 : Fin 5)
      (upperUnion layers (layerLevel layers 4)) (neighborhood B 4) := by
  have hvalid := line9Counterexample_valid
  have hlayers : layerDecomp line9Counterexample.toSetSystem 2 = [{0, 1, 2, 3}, {4}] :=
    hvalid.2.2.2
  dsimp only
  rw [hlayers]
  have hN4 : neighborhood line9Counterexample.sets 4 = {line9Set 1, line9Set 2, line9Set 3} := by
    ext S
    simp only [mem_neighborhood_iff, line9Counterexample, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hS, h4⟩
      rcases hS with rfl | rfl | rfl | rfl
      · simp [line9Set] at h4
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), by decide⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by decide⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Prove `IsLayeredMIS [{0,1,2,3}, {4}] 0 B {0, 4}` with `I_0 = {0}`, `I_1 = {4}`
    rw [isLayeredMIS_iff, List.drop_zero, isLayeredMISAux_cons_iff]
    refine ⟨{0}, ?_,
      isLayeredMISAux_cons_iff.mpr ⟨{4}, ?_, isLayeredMISAux_nil_iff.mpr (by decide)⟩⟩
    · rw [isMaximalIndepIn_iff]
      have hres0 : residualVertices line9Counterexample.sets ({0, 1, 2, 3} : Finset (Fin 5)) ∅ =
          {0, 1, 2, 3} := by
        ext x
        simp [mem_residualVertices_iff]
      rw [hres0]
      refine ⟨by decide, by simp, fun u hu huNot => ?_⟩
      refine ⟨0, Finset.mem_singleton_self 0, neighborGraph_adj_iff.mpr
        ⟨fun h => huNot (Finset.mem_singleton.mpr h),
         line9Set 0, by simp [line9Counterexample], ?_, by decide⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> decide
    · rw [isMaximalIndepIn_iff]
      have hres1 : residualVertices line9Counterexample.sets ({4} : Finset (Fin 5))
          (∅ ∪ {0}) = {4} := by
        ext x
        simp only [mem_residualVertices_iff, Finset.empty_union, Finset.mem_singleton]
        constructor
        · intro h; exact h.1
        · rintro rfl
          refine ⟨rfl, fun v hv hadj => ?_⟩
          subst hv
          obtain ⟨_, S, hS, h4S, h0S⟩ := neighborGraph_adj_iff.mp hadj
          simp only [line9Counterexample, Finset.mem_insert, Finset.mem_singleton] at hS
          rcases hS with rfl | rfl | rfl | rfl <;> simp [line9Set] at h4S h0S
      rw [hres1]
      exact ⟨Finset.Subset.rfl, by simp, fun u hu huNot => absurd hu huNot⟩
  · -- Refute `IsTauCollapsible 2 4 (upperUnion [{0,1,2,3}, {4}] 0) (neighborhood B 4)`
    have hU0 : upperUnion ([{0, 1, 2, 3}, {4}] : List (Finset (Fin 5))) 0 = Finset.univ := by
      ext x
      rw [mem_upperUnion_iff]
      simp only [Finset.mem_univ, iff_true]
      fin_cases x
      · exact ⟨⟨0, by decide⟩, Nat.zero_le _, by decide⟩
      · exact ⟨⟨0, by decide⟩, Nat.zero_le _, by decide⟩
      · exact ⟨⟨0, by decide⟩, Nat.zero_le _, by decide⟩
      · exact ⟨⟨0, by decide⟩, Nat.zero_le _, by decide⟩
      · exact ⟨⟨1, by decide⟩, Nat.zero_le _, by decide⟩
    rw [hU0, isTauCollapsible_iff]
    rintro ⟨C, hC⟩
    obtain ⟨hCsub, hCcard, hCcov⟩ := isBaseGroupSet_iff.mp hC
    have hsubN : C ⊆ {line9Set 1, line9Set 2, line9Set 3} := by
      rw [← hN4]
      exact hCsub.trans (neighborhood_subset _ 4)
    have h1 : (1 : Fin 5) ∈ coverUnion C := hCcov (mem_restrictedNeighborhood_iff.mpr
      ⟨Finset.mem_univ 1, line9Set 1, hN4 ▸ by simp, by decide, by decide⟩)
    have h2 : (2 : Fin 5) ∈ coverUnion C := hCcov (mem_restrictedNeighborhood_iff.mpr
      ⟨Finset.mem_univ 2, line9Set 2, hN4 ▸ by simp, by decide, by decide⟩)
    have h3 : (3 : Fin 5) ∈ coverUnion C := hCcov (mem_restrictedNeighborhood_iff.mpr
      ⟨Finset.mem_univ 3, line9Set 3, hN4 ▸ by simp, by decide, by decide⟩)
    have hm1 : line9Set 1 ∈ C := by
      obtain ⟨S, hSC, h1S⟩ := mem_coverUnion_iff.mp h1
      have hS := hsubN hSC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl
      · exact hSC
      · simp [line9Set] at h1S
      · simp [line9Set] at h1S
    have hm2 : line9Set 2 ∈ C := by
      obtain ⟨S, hSC, h2S⟩ := mem_coverUnion_iff.mp h2
      have hS := hsubN hSC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl
      · simp [line9Set] at h2S
      · exact hSC
      · simp [line9Set] at h2S
    have hm3 : line9Set 3 ∈ C := by
      obtain ⟨S, hSC, h3S⟩ := mem_coverUnion_iff.mp h3
      have hS := hsubN hSC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl
      · simp [line9Set] at h3S
      · simp [line9Set] at h3S
      · exact hSC
    have h3le : 3 ≤ C.card := by
      calc 3 = ({line9Set 1, line9Set 2, line9Set 3} : Finset (Finset (Fin 5))).card := by decide
        _ ≤ C.card := Finset.card_le_card (by
            intro S hS
            simp only [Finset.mem_insert, Finset.mem_singleton] at hS
            rcases hS with rfl | rfl | rfl <;> assumption)
    omega
  · -- Verify sharp repair: `IsTauCollapsible 2 4 (upperUnion [{0,1,2,3}, {4}] (layerLevel _ 4)) _`
    have hlev : layerLevel ([{0, 1, 2, 3}, {4}] : List (Finset (Fin 5))) 4 = 1 := by
      have hpw : ([{0, 1, 2, 3}, {4}] : List (Finset (Fin 5))).Pairwise Disjoint := by decide
      exact layerLevel_eq_of_mem hpw (by decide) (by decide)
    rw [hlev, isTauCollapsible_iff]
    refine ⟨{line9Set 1}, isBaseGroupSet_iff.mpr ⟨?_, by simp, ?_⟩⟩
    · refine Finset.singleton_subset_iff.mpr (mem_neighborhood_iff.mpr ⟨?_, by decide⟩)
      rw [hN4]; simp
    · intro x hx
      obtain ⟨hxU, _, _, _, _⟩ := mem_restrictedNeighborhood_iff.mp hx
      obtain ⟨j, hj1, hxj⟩ := mem_upperUnion_iff.mp hxU
      have hjEq : j.1 = 1 := by have := j.2; dsimp at this; omega
      have hx4 : x = 4 := by
        have hmem : x ∈ ([{0, 1, 2, 3}, {4}] : List (Finset (Fin 5)))[1] := by
          simpa [hjEq] using hxj
        exact Finset.mem_singleton.mp hmem
      subst hx4
      rw [coverUnion_singleton]
      decide

end Line9Counterexample

end Papers.arxiv_2202_03872
