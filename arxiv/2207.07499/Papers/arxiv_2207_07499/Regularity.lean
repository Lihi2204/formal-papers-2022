module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chelsea Edmonds, Angeliki
   Koutsoukou-Argyraki, Lawrence C. Paulson, "Formalising Szemerédi's Regularity Lemma and
   Roth's Theorem on Arithmetic Progressions in Isabelle/HOL", arXiv:2207.07499,
   https://arxiv.org/abs/2207.07499. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
public import Papers.arxiv_2207_07499.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Density
import TauCeti.Order.Partition.Finpartition

/-!
# Szemerédi's Regularity Lemma (Non-Equitable and Equitable Versions)

This module formalizes Section 2 (`sec:formalising-S`) and Theorem `\ref{equitable}` of Section 6
(`sec:Lean`) of Edmonds, Koutsoukou-Argyraki, and Paulson (`arXiv:2207.07499`).

## Main definitions

* `towerTwo` (`main.tex:490`): tower of powers of `2`, `towerTwo 0 = 2`,
  `towerTwo (k + 1) = 2 ^ towerTwo k`.

## Main results

* `sum_partition_le` (`main.tex:254-256`): sum of pairwise part size products is at most `|V| ^ 2`.
* `mean_square_density_bounded` (`main.tex:263-265`): `meanSquareDensity G P ≤ 1`.
* `edge_density_partition` (`main.tex:273-275`): edge density as size-weighted average over a
  partition.
* `energy_graph_partition_half` (`main.tex:286-289`),
  `energy_graph_partition_increase` (`main.tex:297-300`),
  `energy_graph_partitions_increase` (`main.tex:306-309`),
  `mean_square_density_increase` (`main.tex:315-317`): monotonicity of energy under refinement.
* `energy_boost` (`main.tex:341-351`): energy increment for a single `ε`-irregular pair using `P2`.
* `exists_refinement` (`main.tex:362-369`): energy increment of `ε ^ 5` with part bound
  `k * 2 ^ (k + 1)` for any `ε`-irregular partition (including diagonal pairs).
* `le_tower_two` (`main.tex:406-430`, Fig. 1): `k * 2 ^ (k + 1) ≤ 2 ^ (2 ^ k)`.
* `szemeredi_regularity_lemma` (`main.tex:144-146, 398-402`): non-equitable Szemerédi Regularity
  Lemma with diagonal pairs included.
* `szemeredi_regularity_equitable` (`main.tex:941-943`): equitable Szemerédi Regularity Lemma
  derived from Mathlib's `szemeredi_regularity`.
-/

public section

namespace Papers.arxiv_2207_07499

open Finset SimpleGraph

/-! ### Elementary partition and edge-density lemmas (Section 2.2) -/

section PartitionBasics

variable {V : Type*} [DecidableEq V]

/-- Any `Finpartition` of the empty finset has empty `parts`. -/
private lemma parts_eq_empty_of_finpartition_empty (P : Finpartition (∅ : Finset V)) :
    P.parts = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hR ↦
    (P.nonempty_of_mem_parts hR).ne_empty (Finset.subset_empty.mp (P.le hR))

/-- The sum of `|R| * |S|` over all ordered pairs of parts of a partition `P` of `s` equals
`|s| ^ 2`. -/
theorem sum_partition_eq {s : Finset V} (P : Finpartition s) :
    (∑ R ∈ P.parts, ∑ S ∈ P.parts, (#R : ℝ) * (#S : ℝ)) = (#s : ℝ) ^ 2 := by
  have hsum : (∑ R ∈ P.parts, (#R : ℝ)) = (#s : ℝ) := by
    exact_mod_cast P.sum_card_parts
  rw [← sum_mul_sum, hsum, sq]

/-- `sum_partition_le` (`main.tex:254-256`): the sum of `|R| * |S|` over all ordered pairs of
parts of a partition `P` of `s` is at most `|s| ^ 2`. -/
theorem sum_partition_le {s : Finset V} (P : Finpartition s) :
    (∑ R ∈ P.parts, ∑ S ∈ P.parts, (#R : ℝ) * (#S : ℝ)) ≤ (#s : ℝ) ^ 2 :=
  (sum_partition_eq P).le

/-- `edge_density_partition` (`main.tex:273-275`): the edge density `d(U, W)` equals the
size-weighted average of `d(X, W)` over a partition `P` of `U`. -/
theorem edge_density_partition (G : SimpleGraph V) [DecidableRel G.Adj] {U W : Finset V}
    (P : Finpartition U) :
    (G.edgeDensity U W : ℝ) =
      (∑ X ∈ P.parts, (G.edgeDensity X W : ℝ) * (#X : ℝ)) / (#U : ℝ) := by
  by_cases hU : U = ∅
  · subst hU
    simp [parts_eq_empty_of_finpartition_empty P]
  by_cases hW : W = ∅
  · subst hW
    simp
  have hUpos : (0 : ℝ) < #U := Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU).card_pos
  have hWpos : (0 : ℝ) < #W := Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hW).card_pos
  have hsum :
      ∑ X ∈ P.parts, (G.edgeDensity X W : ℝ) * (#X : ℝ) * (#W : ℝ) =
        (#(G.interedges U W) : ℝ) := by
    calc ∑ X ∈ P.parts, (G.edgeDensity X W : ℝ) * (#X : ℝ) * (#W : ℝ)
        = ∑ X ∈ P.parts, (#(G.interedges X W) : ℝ) := by
            refine sum_congr rfl fun X _ ↦ ?_
            rw [← G.card_mul_card_mul_edgeDensity_real X W]
            ring
      _ = (#(G.interedges U W) : ℝ) := by
            exact_mod_cast (Rel.card_interedges_finpartition_left G.Adj P W).symm
  have hmul :
      (∑ X ∈ P.parts, (G.edgeDensity X W : ℝ) * (#X : ℝ)) * (#W : ℝ) =
        (#U : ℝ) * (#W : ℝ) * (G.edgeDensity U W : ℝ) := by
    rw [sum_mul, hsum, G.card_mul_card_mul_edgeDensity_real U W]
  have havg :
      ∑ X ∈ P.parts, (G.edgeDensity X W : ℝ) * (#X : ℝ) =
        (#U : ℝ) * (G.edgeDensity U W : ℝ) := by
    nlinarith
  rw [havg, mul_div_cancel_left₀ _ hUpos.ne']

/-- `energy_graph_partition_half` (`main.tex:286-289`): partitioning `U` does not decrease
`|U| * d(U, W) ^ 2`. -/
theorem energy_graph_partition_half (G : SimpleGraph V) [DecidableRel G.Adj] {U W : Finset V}
    (P : Finpartition U) :
    (#U : ℝ) * (G.edgeDensity U W : ℝ) ^ 2 ≤
      ∑ R ∈ P.parts, (#R : ℝ) * (G.edgeDensity R W : ℝ) ^ 2 := by
  have hsum_card : (∑ R ∈ P.parts, (#R : ℝ)) = (#U : ℝ) := by
    exact_mod_cast P.sum_card_parts
  have hsum_dens :
      ∑ R ∈ P.parts, (#R : ℝ) * (G.edgeDensity R W : ℝ) = (#U : ℝ) * (G.edgeDensity U W : ℝ) := by
    by_cases hU : U = ∅
    · subst hU; simp [parts_eq_empty_of_finpartition_empty P]
    have hUpos : (0 : ℝ) < #U := Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU).card_pos
    have hpart := edge_density_partition G P (W := W)
    rw [eq_div_iff hUpos.ne'] at hpart
    calc ∑ R ∈ P.parts, (#R : ℝ) * (G.edgeDensity R W : ℝ)
        = ∑ R ∈ P.parts, (G.edgeDensity R W : ℝ) * (#R : ℝ) :=
            sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = (#U : ℝ) * (G.edgeDensity U W : ℝ) := by linarith
  have hnonneg :
      0 ≤ ∑ R ∈ P.parts, (#R : ℝ) * ((G.edgeDensity R W : ℝ) - (G.edgeDensity U W : ℝ)) ^ 2 :=
    sum_nonneg fun _ _ ↦ by positivity
  have hexpand :
      ∑ R ∈ P.parts, (#R : ℝ) * ((G.edgeDensity R W : ℝ) - (G.edgeDensity U W : ℝ)) ^ 2 =
        (∑ R ∈ P.parts, (#R : ℝ) * (G.edgeDensity R W : ℝ) ^ 2) -
          (#U : ℝ) * (G.edgeDensity U W : ℝ) ^ 2 := by
    calc ∑ R ∈ P.parts, (#R : ℝ) * ((G.edgeDensity R W : ℝ) - (G.edgeDensity U W : ℝ)) ^ 2
        = ∑ R ∈ P.parts, ((#R : ℝ) * (G.edgeDensity R W : ℝ) ^ 2 -
            2 * (G.edgeDensity U W : ℝ) * ((#R : ℝ) * (G.edgeDensity R W : ℝ)) +
            (G.edgeDensity U W : ℝ) ^ 2 * (#R : ℝ)) :=
            sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ R ∈ P.parts, (#R : ℝ) * (G.edgeDensity R W : ℝ) ^ 2) -
            2 * (G.edgeDensity U W : ℝ) * (∑ R ∈ P.parts, (#R : ℝ) * (G.edgeDensity R W : ℝ)) +
            (G.edgeDensity U W : ℝ) ^ 2 * (∑ R ∈ P.parts, (#R : ℝ)) := by
            simp only [sum_add_distrib, sum_sub_distrib, mul_sum]
      _ = (∑ R ∈ P.parts, (#R : ℝ) * (G.edgeDensity R W : ℝ) ^ 2) -
            (#U : ℝ) * (G.edgeDensity U W : ℝ) ^ 2 := by
            rw [hsum_dens, hsum_card]
            ring
  linarith

/-- Atomising `s` by a family `F` containing a nonempty subset `A ⊆ s` refines
`binaryFinpartition A s`. -/
private lemma atomise_le_binaryFinpartition {s A : Finset V} {F : Finset (Finset V)}
    (hA : A.Nonempty) (hAs : A ⊆ s) (hAF : A ∈ F) :
    Finpartition.atomise s F ≤ binaryFinpartition A s hA hAs := by
  intro t ht
  rw [parts_binaryFinpartition hA hAs]
  by_cases hss : A ⊂ s
  · rw [binaryPartition_of_ssubset hss]
    rcases Finpartition.subset_or_disjoint_of_mem_atomise ht hAF with hsub | hdisj
    · exact ⟨A, by simp, hsub⟩
    · refine ⟨s \ A, by simp, ?_⟩
      exact Finset.subset_sdiff.mpr ⟨(Finpartition.atomise s F).le ht, hdisj⟩
  · rw [binaryPartition_of_not_ssubset hss]
    exact ⟨s, by simp, (Finpartition.atomise s F).le ht⟩

end PartitionBasics

/-! ### Energy monotonicity, Energy Boost, and Refinement (Sections 2.2–2.4) -/

section EnergyAndRefinement

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `mean_square_density_bounded` (`main.tex:263-265`): the mean square density of any partition
is at most `1`. -/
theorem mean_square_density_bounded (P : Finpartition (univ : Finset V)) :
    meanSquareDensity G P ≤ 1 := by
  rw [meanSquareDensity_eq_weightedEnergy]
  exact G.weightedEnergy_le_one P

/-- Variance defect identity for partitioning a pair of subsets `(U, W)` by `(P, Q)`. -/
private lemma partitionPairEnergy_sub_subsetEnergy {U W : Finset V}
    (P : Finpartition U) (Q : Finpartition W) :
    partitionPairEnergy G P Q - subsetEnergy G U W =
      ∑ A ∈ P.parts, ∑ B ∈ Q.parts,
        (#A : ℝ) * (#B : ℝ) * ((G.edgeDensity A B : ℝ) - (G.edgeDensity U W : ℝ)) ^ 2 /
          (Fintype.card V : ℝ) ^ 2 := by
  have hcardU : (∑ A ∈ P.parts, (#A : ℝ)) = (#U : ℝ) := by exact_mod_cast P.sum_card_parts
  have hcardW : (∑ B ∈ Q.parts, (#B : ℝ)) = (#W : ℝ) := by exact_mod_cast Q.sum_card_parts
  have hinter :
      ∑ A ∈ P.parts, ∑ B ∈ Q.parts, (#A : ℝ) * (#B : ℝ) * (G.edgeDensity A B : ℝ) =
        (#U : ℝ) * (#W : ℝ) * (G.edgeDensity U W : ℝ) := by
    calc ∑ A ∈ P.parts, ∑ B ∈ Q.parts, (#A : ℝ) * (#B : ℝ) * (G.edgeDensity A B : ℝ)
        = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, (#(G.interedges A B) : ℝ) :=
            sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦
              G.card_mul_card_mul_edgeDensity_real A B
      _ = ∑ p ∈ P.parts ×ˢ Q.parts, (#(G.interedges p.1 p.2) : ℝ) :=
            (Finset.sum_product (s := P.parts) (t := Q.parts)
              (f := fun p : Finset V × Finset V ↦ (#(G.interedges p.1 p.2) : ℝ))).symm
      _ = (#(G.interedges U W) : ℝ) := by
            have hnat : ∑ p ∈ P.parts ×ˢ Q.parts, #(G.interedges p.1 p.2) = #(G.interedges U W) :=
              (Rel.card_interedges_finpartition G.Adj P Q).symm
            exact_mod_cast hnat
      _ = (#U : ℝ) * (#W : ℝ) * (G.edgeDensity U W : ℝ) :=
            (G.card_mul_card_mul_edgeDensity_real U W).symm
  let c₁ : ℝ := (G.edgeDensity U W : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2
  have hconst :
      ∑ A ∈ P.parts, ∑ B ∈ Q.parts, (#A : ℝ) * (#B : ℝ) * c₁ = subsetEnergy G U W := by
    calc ∑ A ∈ P.parts, ∑ B ∈ Q.parts, (#A : ℝ) * (#B : ℝ) * c₁
        = ∑ A ∈ P.parts, (∑ B ∈ Q.parts, (#A : ℝ) * (#B : ℝ)) * c₁ :=
            sum_congr rfl fun _ _ ↦ (sum_mul _ _ _).symm
      _ = (∑ A ∈ P.parts, ∑ B ∈ Q.parts, (#A : ℝ) * (#B : ℝ)) * c₁ := (sum_mul _ _ _).symm
      _ = (#U : ℝ) * (#W : ℝ) * c₁ := by rw [← sum_mul_sum, hcardU, hcardW]
      _ = subsetEnergy G U W := by rw [subsetEnergy_eq]; dsimp only [c₁]; ring
  let c₂ : ℝ := 2 * (G.edgeDensity U W : ℝ) / (Fintype.card V : ℝ) ^ 2
  have hcross :
      ∑ A ∈ P.parts, ∑ B ∈ Q.parts,
        ((#A : ℝ) * (#B : ℝ) * (G.edgeDensity A B : ℝ)) * c₂ = 2 * subsetEnergy G U W := by
    calc ∑ A ∈ P.parts, ∑ B ∈ Q.parts,
          ((#A : ℝ) * (#B : ℝ) * (G.edgeDensity A B : ℝ)) * c₂
        = ∑ A ∈ P.parts,
            (∑ B ∈ Q.parts, (#A : ℝ) * (#B : ℝ) * (G.edgeDensity A B : ℝ)) * c₂ :=
            sum_congr rfl fun _ _ ↦ (sum_mul _ _ _).symm
      _ = (∑ A ∈ P.parts, ∑ B ∈ Q.parts, (#A : ℝ) * (#B : ℝ) * (G.edgeDensity A B : ℝ)) * c₂ :=
            (sum_mul _ _ _).symm
      _ = ((#U : ℝ) * (#W : ℝ) * (G.edgeDensity U W : ℝ)) * c₂ := by rw [hinter]
      _ = 2 * subsetEnergy G U W := by rw [subsetEnergy_eq]; dsimp only [c₂]; ring
  symm
  calc ∑ A ∈ P.parts, ∑ B ∈ Q.parts,
        (#A : ℝ) * (#B : ℝ) * ((G.edgeDensity A B : ℝ) - (G.edgeDensity U W : ℝ)) ^ 2 /
          (Fintype.card V : ℝ) ^ 2
      = ∑ A ∈ P.parts, ∑ B ∈ Q.parts,
          (subsetEnergy G A B -
            ((#A : ℝ) * (#B : ℝ) * (G.edgeDensity A B : ℝ)) * c₂ +
            (#A : ℝ) * (#B : ℝ) * c₁) := by
          refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ ?_
          rw [subsetEnergy_eq]
          dsimp only [c₁, c₂]
          ring
    _ = partitionPairEnergy G P Q - 2 * subsetEnergy G U W + subsetEnergy G U W := by
          simp only [sum_add_distrib, sum_sub_distrib]
          rw [hcross, hconst, partitionPairEnergy_eq_sum]
    _ = partitionPairEnergy G P Q - subsetEnergy G U W := by ring

/-- `energy_graph_partition_increase` (`main.tex:297-300`): partitioning subsets `(U, W)` cannot
decrease their energy. -/
theorem energy_graph_partition_increase {U W : Finset V}
    (P : Finpartition U) (Q : Finpartition W) :
    subsetEnergy G U W ≤ partitionPairEnergy G P Q := by
  rw [← sub_nonneg, partitionPairEnergy_sub_subsetEnergy]
  exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity

/-- `energy_graph_partitions_increase` (`main.tex:306-309`): refining both partitions `(P, P')`
to `(Q, Q')` cannot decrease the partition-pair energy. -/
theorem energy_graph_partitions_increase {U W : Finset V}
    {P Q : Finpartition U} {P' Q' : Finpartition W} (hQP : Q ≤ P) (hQ'P' : Q' ≤ P') :
    partitionPairEnergy G P P' ≤ partitionPairEnergy G Q Q' := by
  have hrewrite :
      partitionPairEnergy G Q Q' =
        ∑ A ∈ P.parts.attach, ∑ B ∈ P'.parts.attach,
          partitionPairEnergy G (Q.restrict (P.le A.2)) (Q'.restrict (P'.le B.2)) := by
    have hQ : P.bind (fun _ hA ↦ Q.restrict (P.le hA)) = Q := Finpartition.bind_restrict hQP
    have hQ' : P'.bind (fun _ hB ↦ Q'.restrict (P'.le hB)) = Q' := Finpartition.bind_restrict hQ'P'
    have hpartsQ : Q.parts = P.parts.attach.biUnion (fun A ↦ (Q.restrict (P.le A.2)).parts) := by
      ext X
      conv_lhs => rw [← hQ]
      simp only [Finpartition.mem_bind, mem_biUnion, mem_attach, true_and, Subtype.exists]
    have hpartsQ' : Q'.parts = P'.parts.attach.biUnion (fun B ↦ (Q'.restrict (P'.le B.2)).parts) :=
      by
      ext Y
      conv_lhs => rw [← hQ']
      simp only [Finpartition.mem_bind, mem_biUnion, mem_attach, true_and, Subtype.exists]
    have hdisjQ :
        (P.parts.attach : Set P.parts).PairwiseDisjoint
          (fun A ↦ (Q.restrict (P.le A.2)).parts) := by
      intro A _ A' _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro X hXA hXA'
      have hXne : X.Nonempty := (Q.restrict (P.le A.2)).nonempty_of_mem_parts hXA
      have hsubA : X ⊆ A.1 := (Q.restrict (P.le A.2)).le hXA
      have hsubA' : X ⊆ A'.1 := (Q.restrict (P.le A'.2)).le hXA'
      have hdisj : Disjoint A.1 A'.1 := P.disjoint A.2 A'.2 (Subtype.val_injective.ne hne)
      obtain ⟨v, hv⟩ := hXne
      exact Finset.disjoint_left.mp hdisj (hsubA hv) (hsubA' hv)
    have hdisjQ' :
        (P'.parts.attach : Set P'.parts).PairwiseDisjoint
          (fun B ↦ (Q'.restrict (P'.le B.2)).parts) := by
      intro B _ B' _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro Y hYB hYB'
      have hYne : Y.Nonempty := (Q'.restrict (P'.le B.2)).nonempty_of_mem_parts hYB
      have hsubB : Y ⊆ B.1 := (Q'.restrict (P'.le B.2)).le hYB
      have hsubB' : Y ⊆ B'.1 := (Q'.restrict (P'.le B'.2)).le hYB'
      have hdisj : Disjoint B.1 B'.1 := P'.disjoint B.2 B'.2 (Subtype.val_injective.ne hne)
      obtain ⟨v, hv⟩ := hYne
      exact Finset.disjoint_left.mp hdisj (hsubB hv) (hsubB' hv)
    rw [partitionPairEnergy_eq_sum, hpartsQ, sum_biUnion hdisjQ]
    refine sum_congr rfl fun A _ ↦ ?_
    trans ∑ X ∈ (Q.restrict (P.le A.2)).parts, ∑ B ∈ P'.parts.attach,
        ∑ Y ∈ (Q'.restrict (P'.le B.2)).parts, subsetEnergy G X Y
    · refine sum_congr rfl fun X _ ↦ ?_
      rw [hpartsQ', sum_biUnion hdisjQ']
    · rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ (partitionPairEnergy_eq_sum G _ _).symm
  rw [hrewrite, partitionPairEnergy_eq_sum, ← sum_attach P.parts]
  refine sum_le_sum fun A _ ↦ ?_
  rw [← sum_attach P'.parts]
  exact sum_le_sum fun B _ ↦
    energy_graph_partition_increase G (Q.restrict (P.le A.2)) (Q'.restrict (P'.le B.2))

/-- `mean_square_density_increase` (`main.tex:315-317`): refining a partition of `V(G)` cannot
decrease its mean square density. -/
theorem mean_square_density_increase {P Q : Finpartition (univ : Finset V)} (hQP : Q ≤ P) :
    meanSquareDensity G P ≤ meanSquareDensity G Q := by
  rw [meanSquareDensity_eq_weightedEnergy, meanSquareDensity_eq_weightedEnergy]
  exact G.weightedEnergy_mono_of_refines hQP

/-! ### The Energy Boost Lemma (Section 2.3) -/

/-- `energy_boost` (`main.tex:341-351`): splitting an `ε`-irregular pair `(U, W)` along its
irregularity witness `(U', W')` via `P2` increases the energy by at least
`ε ^ 4 * |U| * |W| / |V| ^ 2`. -/
theorem energy_boost {U W U' W' : Finset V} {ε : ℝ}
    (hU'U : U' ⊆ U) (hW'W : W' ⊆ W) (hε : 0 < ε)
    (hU'card : ε * (#U : ℝ) ≤ (#U' : ℝ)) (hW'card : ε * (#W : ℝ) ≤ (#W' : ℝ))
    (hgt : ε < |(G.edgeDensity U' W' : ℝ) - (G.edgeDensity U W : ℝ)|) :
    subsetEnergy G U W + ε ^ 4 * ((#U : ℝ) * (#W : ℝ)) / (Fintype.card V : ℝ) ^ 2 ≤
      ∑ A ∈ binaryPartition U' U, ∑ B ∈ binaryPartition W' W, subsetEnergy G A B := by
  have hUne : U.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    have hU'e : U' = ∅ := Finset.subset_empty.mp hU'U
    subst hU'e
    simp only [SimpleGraph.edgeDensity_empty_left, Rat.cast_zero, sub_self, abs_zero] at hgt
    linarith
  have hWne : W.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    have hW'e : W' = ∅ := Finset.subset_empty.mp hW'W
    subst hW'e
    simp only [SimpleGraph.edgeDensity_empty_right, Rat.cast_zero, sub_self, abs_zero] at hgt
    linarith
  have hU'ne : U'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    subst h
    have : (0 : ℝ) < ε * (#U : ℝ) := mul_pos hε (Nat.cast_pos.mpr hUne.card_pos)
    simp only [Finset.card_empty, Nat.cast_zero] at hU'card
    linarith
  have hW'ne : W'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    subst h
    have : (0 : ℝ) < ε * (#W : ℝ) := mul_pos hε (Nat.cast_pos.mpr hWne.card_pos)
    simp only [Finset.card_empty, Nat.cast_zero] at hW'card
    linarith
  let PU := binaryFinpartition U' U hU'ne hU'U
  let PW := binaryFinpartition W' W hW'ne hW'W
  have hsum_eq :
      ∑ A ∈ binaryPartition U' U, ∑ B ∈ binaryPartition W' W, subsetEnergy G A B =
        partitionPairEnergy G PU PW := by
    rw [partitionPairEnergy_eq_sum, parts_binaryFinpartition hU'ne hU'U,
      parts_binaryFinpartition hW'ne hW'W]
  rw [hsum_eq, ← sub_nonneg]
  have hdiff :
      partitionPairEnergy G PU PW -
        (subsetEnergy G U W + ε ^ 4 * ((#U : ℝ) * (#W : ℝ)) / (Fintype.card V : ℝ) ^ 2) =
        (partitionPairEnergy G PU PW - subsetEnergy G U W) -
          ε ^ 4 * ((#U : ℝ) * (#W : ℝ)) / (Fintype.card V : ℝ) ^ 2 := by ring
  rw [hdiff, sub_nonneg, partitionPairEnergy_sub_subsetEnergy G PU PW]
  have hmemU' : U' ∈ PU.parts := mem_parts_binaryFinpartition hU'ne hU'U
  have hmemW' : W' ∈ PW.parts := mem_parts_binaryFinpartition hW'ne hW'W
  have hterm_le :
      (#U' : ℝ) * (#W' : ℝ) * ((G.edgeDensity U' W' : ℝ) - (G.edgeDensity U W : ℝ)) ^ 2 /
          (Fintype.card V : ℝ) ^ 2 ≤
        ∑ A ∈ PU.parts, ∑ B ∈ PW.parts,
          (#A : ℝ) * (#B : ℝ) * ((G.edgeDensity A B : ℝ) - (G.edgeDensity U W : ℝ)) ^ 2 /
            (Fintype.card V : ℝ) ^ 2 := by
    refine le_trans ?_ (single_le_sum (f := fun A ↦ ∑ B ∈ PW.parts,
      (#A : ℝ) * (#B : ℝ) * ((G.edgeDensity A B : ℝ) - (G.edgeDensity U W : ℝ)) ^ 2 /
        (Fintype.card V : ℝ) ^ 2) (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity) hmemU')
    exact single_le_sum (f := fun B ↦
      (#U' : ℝ) * (#B : ℝ) * ((G.edgeDensity U' B : ℝ) - (G.edgeDensity U W : ℝ)) ^ 2 /
        (Fintype.card V : ℝ) ^ 2) (fun _ _ ↦ by positivity) hmemW'
  refine le_trans ?_ hterm_le
  have hsq : ε ^ 2 ≤ ((G.edgeDensity U' W' : ℝ) - (G.edgeDensity U W : ℝ)) ^ 2 := by
    calc ε ^ 2 ≤ |(G.edgeDensity U' W' : ℝ) - (G.edgeDensity U W : ℝ)| ^ 2 :=
          sq_le_sq' (by linarith) hgt.le
      _ = ((G.edgeDensity U' W' : ℝ) - (G.edgeDensity U W : ℝ)) ^ 2 := sq_abs _
  have hprod : ε ^ 2 * ((#U : ℝ) * (#W : ℝ)) ≤ (#U' : ℝ) * (#W' : ℝ) := by
    calc ε ^ 2 * ((#U : ℝ) * (#W : ℝ))
        = (ε * (#U : ℝ)) * (ε * (#W : ℝ)) := by ring
      _ ≤ (#U' : ℝ) * (#W' : ℝ) :=
          mul_le_mul hU'card hW'card (by positivity) (Nat.cast_nonneg _)
  have hnum :
      ε ^ 4 * ((#U : ℝ) * (#W : ℝ)) ≤
        (#U' : ℝ) * (#W' : ℝ) * ((G.edgeDensity U' W' : ℝ) - (G.edgeDensity U W : ℝ)) ^ 2 := by
    calc ε ^ 4 * ((#U : ℝ) * (#W : ℝ))
        = (ε ^ 2 * ((#U : ℝ) * (#W : ℝ))) * ε ^ 2 := by ring
      _ ≤ (#U' : ℝ) * (#W' : ℝ) *
            ((G.edgeDensity U' W' : ℝ) - (G.edgeDensity U W : ℝ)) ^ 2 :=
          mul_le_mul hprod hsq (by positivity) (by positivity)
  exact div_le_div_of_nonneg_right hnum (by positivity)

/-! ### Energy Boost Lemma for an irregular partition (Section 2.4) -/

/-- `exists_refinement` (`main.tex:362-369`): every `ε`-irregular partition `P` of `V(G)` into `k`
parts has a refinement `Q` increasing `meanSquareDensity` by at least `ε ^ 5`, splitting each part
of `P` into at most `2 ^ (k + 1)` parts, and having at most `k * 2 ^ (k + 1)` parts in total. -/
theorem exists_refinement {P : Finpartition (univ : Finset V)} {ε : ℝ}
    (hirreg : ¬ IsRegularPartition G ε P) (hε : 0 < ε) :
    ∃ Q : Finpartition (univ : Finset V),
      Q ≤ P ∧
      meanSquareDensity G P + ε ^ 5 ≤ meanSquareDensity G Q ∧
      (∀ R ∈ P.parts, #{S ∈ Q.parts | S ⊆ R} ≤ 2 ^ (#P.parts + 1)) ∧
      #Q.parts ≤ #P.parts * 2 ^ (#P.parts + 1) := by
  classical
  -- Step 1: Choose irregularity witnesses `(witPair R S)` and symmetrize off-diagonal pairs.
  let witPair (R S : Finset V) : Finset V × Finset V :=
    if h : ¬ IsRegularPair G ε R S then
      let h' := (not_isRegularPair_iff G).mp h
      (h'.choose, h'.choose_spec.2.choose)
    else (R, S)
  have hwit_spec : ∀ R S, ¬ IsRegularPair G ε R S →
      (witPair R S).1 ⊆ R ∧ (witPair R S).2 ⊆ S ∧
      ε * (#R : ℝ) ≤ (#(witPair R S).1 : ℝ) ∧
      ε * (#S : ℝ) ≤ (#(witPair R S).2 : ℝ) ∧
      ε < |(G.edgeDensity (witPair R S).1 (witPair R S).2 : ℝ) - (G.edgeDensity R S : ℝ)| := by
    intro R S h
    simp only [witPair, dite_eq_left h]
    have h' := (not_isRegularPair_iff G).mp h
    exact ⟨h'.choose_spec.1, h'.choose_spec.2.choose_spec.1,
      h'.choose_spec.2.choose_spec.2.1, h'.choose_spec.2.choose_spec.2.2.1,
      h'.choose_spec.2.choose_spec.2.2.2⟩
  let symWit (R S : Finset V) : Finset V :=
    if WellOrderingRel R S then (witPair R S).1 else (witPair S R).2
  have hsymWit_spec : ∀ R S, R ≠ S → ¬ IsRegularPair G ε R S →
      symWit R S ⊆ R ∧ symWit S R ⊆ S ∧
      ε * (#R : ℝ) ≤ (#(symWit R S) : ℝ) ∧
      ε * (#S : ℝ) ≤ (#(symWit S R) : ℝ) ∧
      ε < |(G.edgeDensity (symWit R S) (symWit S R) : ℝ) - (G.edgeDensity R S : ℝ)| := by
    intro R S hne hnot
    rcases trichotomous_of WellOrderingRel R S with hlt | rfl | hgt
    · have hnotgt : ¬ WellOrderingRel S R := asymm hlt
      simp only [symWit, ite_eq_left hlt, ite_eq_right hnotgt]
      exact hwit_spec R S hnot
    · exact absurd rfl hne
    · have hnotlt : ¬ WellOrderingRel R S := asymm hgt
      have hnotSR : ¬ IsRegularPair G ε S R := fun h ↦ hnot ((isRegularPair_comm G).mpr h)
      obtain ⟨h1, h2, h3, h4, h5⟩ := hwit_spec S R hnotSR
      simp only [symWit, ite_eq_right hnotlt, ite_eq_left hgt]
      rw [edgeDensity_comm G (witPair S R).2 (witPair S R).1, edgeDensity_comm G R S]
      exact ⟨h2, h1, h4, h3, h5⟩
  -- Step 2: Refine each `R ∈ P.parts` by at most `#P.parts + 1` subsets via `Finpartition.atomise`.
  let F (R : Finset V) : Finset (Finset V) :=
    ((P.parts.erase R).image (symWit R)) ∪ {(witPair R R).1, (witPair R R).2}
  have hF_card : ∀ R ∈ P.parts, #(F R) ≤ #P.parts + 1 := by
    intro R hR
    have h1 : #((P.parts.erase R).image (symWit R)) ≤ #P.parts - 1 :=
      (card_image_le).trans_eq (card_erase_of_mem hR)
    have h2 : #({(witPair R R).1, (witPair R R).2} : Finset (Finset V)) ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    have hpos : 1 ≤ #P.parts := Finset.Nonempty.card_pos ⟨R, hR⟩
    calc #(F R)
        ≤ #((P.parts.erase R).image (symWit R)) +
            #({(witPair R R).1, (witPair R R).2} : Finset (Finset V)) := card_union_le _ _
      _ ≤ (#P.parts - 1) + 2 := Nat.add_le_add h1 h2
      _ = #P.parts + 1 := by omega
  let subP : ∀ R ∈ P.parts, Finpartition R := fun R _ ↦ Finpartition.atomise R (F R)
  let Q : Finpartition (univ : Finset V) := P.bind subP
  refine ⟨Q, Finpartition.bind_le P subP, ?_, ?_, ?_⟩
  · -- Step 3: Prove `meanSquareDensity G P + ε ^ 5 ≤ meanSquareDensity G Q`.
    have hQ_parts : Q.parts = P.parts.attach.biUnion (fun R ↦ (subP R.1 R.2).parts) := by
      ext X
      simp only [Q, Finpartition.mem_bind, mem_biUnion, mem_attach, true_and, Subtype.exists]
    have hdisj :
        (P.parts.attach : Set P.parts).PairwiseDisjoint (fun R ↦ (subP R.1 R.2).parts) := by
      intro R _ R' _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro X hXR hXR'
      have hXne : X.Nonempty := (subP R.1 R.2).nonempty_of_mem_parts hXR
      have hdisjR : Disjoint R.1 R'.1 := P.disjoint R.2 R'.2 (Subtype.val_injective.ne hne)
      obtain ⟨v, hv⟩ := hXne
      exact Finset.disjoint_left.mp hdisjR ((subP R.1 R.2).le hXR hv) ((subP R'.1 R'.2).le hXR' hv)
    have hQ_energy :
        meanSquareDensity G Q =
          ∑ R ∈ P.parts.attach, ∑ S ∈ P.parts.attach,
            partitionPairEnergy G (subP R.1 R.2) (subP S.1 S.2) := by
      rw [meanSquareDensity_eq_partitionPairEnergy, partitionPairEnergy_eq_sum, hQ_parts,
        sum_biUnion hdisj]
      refine sum_congr rfl fun R _ ↦ ?_
      trans ∑ X ∈ (subP R.1 R.2).parts, ∑ S ∈ P.parts.attach,
          ∑ Y ∈ (subP S.1 S.2).parts, subsetEnergy G X Y
      · refine sum_congr rfl fun X _ ↦ ?_
        rw [sum_biUnion hdisj]
      · rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ (partitionPairEnergy_eq_sum G _ _).symm
    -- Pairwise lower bound: each pair gains `ε ^ 4 * |R| * |S| / |V| ^ 2` when irregular.
    have hpair_ge : ∀ (R S : P.parts),
        subsetEnergy G R.1 S.1 +
            (if (R.1, S.1) ∈ irregularPairs G ε P then
              ε ^ 4 * ((#R.1 : ℝ) * (#S.1 : ℝ)) / (Fintype.card V : ℝ) ^ 2
            else 0) ≤
          partitionPairEnergy G (subP R.1 R.2) (subP S.1 S.2) := by
      intro R S
      split_ifs with hmem
      · have hnot : ¬ IsRegularPair G ε R.1 S.1 := ((mem_irregularPairs_iff G).mp hmem).2.2
        have hboost_pair : ∀ (A B : Finset V), A ∈ F R.1 → B ∈ F S.1 →
            A ⊆ R.1 → B ⊆ S.1 →
            ε * (#R.1 : ℝ) ≤ (#A : ℝ) → ε * (#S.1 : ℝ) ≤ (#B : ℝ) →
            ε < |(G.edgeDensity A B : ℝ) - (G.edgeDensity R.1 S.1 : ℝ)| →
            subsetEnergy G R.1 S.1 +
              ε ^ 4 * ((#R.1 : ℝ) * (#S.1 : ℝ)) / (Fintype.card V : ℝ) ^ 2 ≤
              partitionPairEnergy G (subP R.1 R.2) (subP S.1 S.2) := by
          intro A B hAF hBF hAR hBS hAc hBc hgt
          have hAne : A.Nonempty := by
            have hRpos : (0 : ℝ) < #R.1 :=
              Nat.cast_pos.mpr (P.nonempty_of_mem_parts R.2).card_pos
            have : (0 : ℝ) < #A := (mul_pos hε hRpos).trans_le hAc
            exact Finset.card_pos.mp (Nat.cast_pos.mp this)
          have hBne : B.Nonempty := by
            have hSpos : (0 : ℝ) < #S.1 :=
              Nat.cast_pos.mpr (P.nonempty_of_mem_parts S.2).card_pos
            have : (0 : ℝ) < #B := (mul_pos hε hSpos).trans_le hBc
            exact Finset.card_pos.mp (Nat.cast_pos.mp this)
          have hboost := energy_boost G hAR hBS hε hAc hBc hgt
          have hrefA := atomise_le_binaryFinpartition hAne hAR hAF
          have hrefB := atomise_le_binaryFinpartition hBne hBS hBF
          have hinc := energy_graph_partitions_increase G hrefA hrefB
          rw [partitionPairEnergy_eq_sum, parts_binaryFinpartition hAne hAR,
            parts_binaryFinpartition hBne hBS] at hinc
          exact hboost.trans hinc
        by_cases hRS : R = S
        · subst hRS
          obtain ⟨h1, h2, h3, h4, h5⟩ := hwit_spec R.1 R.1 hnot
          have hA : (witPair R.1 R.1).1 ∈ F R.1 := by simp [F]
          have hB : (witPair R.1 R.1).2 ∈ F R.1 := by simp [F]
          exact hboost_pair (witPair R.1 R.1).1 (witPair R.1 R.1).2 hA hB h1 h2 h3 h4 h5
        · have hne : R.1 ≠ S.1 := Subtype.val_injective.ne hRS
          obtain ⟨h1, h2, h3, h4, h5⟩ := hsymWit_spec R.1 S.1 hne hnot
          have hA : symWit R.1 S.1 ∈ F R.1 :=
            mem_union_left _ (mem_image_of_mem _ (mem_erase.mpr ⟨Ne.symm hne, S.2⟩))
          have hB : symWit S.1 R.1 ∈ F S.1 :=
            mem_union_left _ (mem_image_of_mem _ (mem_erase.mpr ⟨hne, R.2⟩))
          exact hboost_pair (symWit R.1 S.1) (symWit S.1 R.1) hA hB h1 h2 h3 h4 h5
      · rw [add_zero]
        exact energy_graph_partition_increase G (subP R.1 R.2) (subP S.1 S.2)
    have hsum_ge :
        meanSquareDensity G P +
            ε ^ 4 * (∑ p ∈ irregularPairs G ε P, (#p.1 : ℝ) * (#p.2 : ℝ)) /
              (Fintype.card V : ℝ) ^ 2 ≤
          meanSquareDensity G Q := by
      have h1 :
          (∑ R ∈ P.parts.attach, ∑ S ∈ P.parts.attach,
              (subsetEnergy G R.1 S.1 +
                if (R.1, S.1) ∈ irregularPairs G ε P then
                  ε ^ 4 * ((#R.1 : ℝ) * (#S.1 : ℝ)) / (Fintype.card V : ℝ) ^ 2
                else 0)) ≤
            meanSquareDensity G Q := by
        rw [hQ_energy]
        exact sum_le_sum fun R _ ↦ sum_le_sum fun S _ ↦ hpair_ge R S
      refine le_trans (le_of_eq ?_) h1
      simp_rw [sum_add_distrib]
      congr 1
      · rw [meanSquareDensity_eq_partitionPairEnergy, partitionPairEnergy_eq_sum,
          ← sum_attach P.parts]
        refine sum_congr rfl fun R _ ↦ ?_
        rw [← sum_attach P.parts]
      · have hprod :
            ∑ R ∈ P.parts.attach, ∑ S ∈ P.parts.attach,
              (if (R.1, S.1) ∈ irregularPairs G ε P then
                ε ^ 4 * ((#R.1 : ℝ) * (#S.1 : ℝ)) / (Fintype.card V : ℝ) ^ 2
              else 0) =
              ∑ p ∈ P.parts ×ˢ P.parts,
                if p ∈ irregularPairs G ε P then
                  ε ^ 4 * ((#p.1 : ℝ) * (#p.2 : ℝ)) / (Fintype.card V : ℝ) ^ 2
                else 0 := by
          rw [sum_product, ← sum_attach P.parts]
          refine sum_congr rfl fun R _ ↦ ?_
          rw [← sum_attach P.parts]
        rw [hprod, ← sum_filter]
        have hfilt :
            (P.parts ×ˢ P.parts).filter (fun p ↦ p ∈ irregularPairs G ε P) =
              irregularPairs G ε P := by
          ext ⟨R, S⟩
          simp only [mem_filter, mem_product, mem_irregularPairs_iff]
          tauto
        rw [hfilt]
        have hpull :
            ∑ p ∈ irregularPairs G ε P,
              ε ^ 4 * ((#p.1 : ℝ) * (#p.2 : ℝ)) / (Fintype.card V : ℝ) ^ 2 =
            (∑ p ∈ irregularPairs G ε P, (#p.1 : ℝ) * (#p.2 : ℝ)) *
              (ε ^ 4 / (Fintype.card V : ℝ) ^ 2) := by
          rw [sum_mul]
          refine sum_congr rfl fun _ _ ↦ by ring
        rw [hpull]
        ring
    have hirreg_gt :
        ε * (Fintype.card V : ℝ) ^ 2 <
          ∑ p ∈ irregularPairs G ε P, (#p.1 : ℝ) * (#p.2 : ℝ) := by
      rw [isRegularPartition_iff, not_le] at hirreg
      exact hirreg
    have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
      by_contra hle
      have hcard0 : Fintype.card V = 0 := by
        have hsq0 : (Fintype.card V : ℝ) ^ 2 ≤ 0 := le_of_not_gt hle
        have : (Fintype.card V : ℝ) = 0 := by nlinarith
        exact Nat.cast_eq_zero.mp this
      have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard0
      have hparts0 : P.parts = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro R hR
        obtain ⟨v, _⟩ := P.nonempty_of_mem_parts hR
        exact hempty.false v
      have hirreg0 : irregularPairs G ε P = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro ⟨R, S⟩ hmem
        have hR := ((mem_irregularPairs_iff G).mp hmem).1
        simp [hparts0] at hR
      rw [hirreg0, sum_empty, hcard0] at hirreg_gt
      norm_num at hirreg_gt
    have hstep :
        ε ^ 5 ≤
          ε ^ 4 * (∑ p ∈ irregularPairs G ε P, (#p.1 : ℝ) * (#p.2 : ℝ)) /
            (Fintype.card V : ℝ) ^ 2 := by
      rw [le_div_iff₀ hVpos]
      have : ε ^ 5 * (Fintype.card V : ℝ) ^ 2 = ε ^ 4 * (ε * (Fintype.card V : ℝ) ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hirreg_gt.le (by positivity)
    linarith
  · -- Step 4: Bound the number of subparts of each `R ∈ P.parts` by `2 ^ (#P.parts + 1)`.
    intro R hR
    have hfilt_eq : {S ∈ Q.parts | S ⊆ R} = (subP R hR).parts := by
      ext S
      simp only [mem_filter, Q, Finpartition.mem_bind]
      constructor
      · rintro ⟨⟨R', hR', hS⟩, hSR⟩
        have hSne : S.Nonempty := (subP R' hR').nonempty_of_mem_parts hS
        have hSR' : S ⊆ R' := (subP R' hR').le hS
        have hEq : R' = R := by
          by_contra hne
          obtain ⟨v, hv⟩ := hSne
          exact Finset.disjoint_left.mp (P.disjoint hR' hR hne) (hSR' hv) (hSR hv)
        subst hEq
        exact hS
      · intro hS
        exact ⟨⟨R, hR, hS⟩, (subP R hR).le hS⟩
    rw [hfilt_eq]
    exact (Finpartition.card_atomise_le).trans
      (Nat.pow_le_pow_right (by norm_num) (hF_card R hR))
  · -- Step 5: Bound `#Q.parts ≤ #P.parts * 2 ^ (#P.parts + 1)`.
    rw [Finpartition.card_bind]
    calc ∑ R ∈ P.parts.attach, #(subP R.1 R.2).parts
        ≤ ∑ _R ∈ P.parts.attach, 2 ^ (#P.parts + 1) := by
          refine sum_le_sum fun R _ ↦ ?_
          exact (Finpartition.card_atomise_le).trans
            (Nat.pow_le_pow_right (by norm_num) (hF_card R.1 R.2))
      _ = #P.parts * 2 ^ (#P.parts + 1) := by
          rw [sum_const, card_attach, smul_eq_mul]

end EnergyAndRefinement

/-! ### Tower bound and Szemerédi's Regularity Lemma (Section 2.5) -/

/-- `le_tower_two` (`main.tex:406-430`, Fig. 1): `k * 2 ^ (k + 1) ≤ 2 ^ (2 ^ k)` for all `k : ℕ`.
-/
theorem le_tower_two (k : ℕ) : k * 2 ^ (k + 1) ≤ 2 ^ (2 ^ k) := by
  induction k with
  | zero => norm_num
  | succ j ih =>
    rcases le_or_gt j 1 with hj | hj
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl <;> norm_num
    · have hpow : 2 ^ j + 3 ≤ 2 ^ (j + 1) := by
        have h4 : 4 ≤ 2 ^ j := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
        rw [pow_succ]
        omega
      have h1 : (j + 1) * 2 ^ (j + 2) ≤ 6 * (j * 2 ^ (j + 1)) := by
        have : (j + 1) * 2 ^ (j + 2) = 2 * (j + 1) * 2 ^ (j + 1) := by ring
        rw [this]
        have h2 : 2 * (j + 1) ≤ 6 * j := by omega
        calc 2 * (j + 1) * 2 ^ (j + 1) ≤ 6 * j * 2 ^ (j + 1) :=
              Nat.mul_le_mul_right _ h2
          _ = 6 * (j * 2 ^ (j + 1)) := by ring
      have h2 : 6 * (j * 2 ^ (j + 1)) ≤ 6 * 2 ^ (2 ^ j) := Nat.mul_le_mul_left 6 ih
      have h3 : 6 * 2 ^ (2 ^ j) ≤ 2 ^ (2 ^ j + 3) := by
        rw [pow_add]
        have : 6 ≤ 2 ^ 3 := by norm_num
        calc 6 * 2 ^ (2 ^ j) = 2 ^ (2 ^ j) * 6 := Nat.mul_comm _ _
          _ ≤ 2 ^ (2 ^ j) * 2 ^ 3 := Nat.mul_le_mul_left _ this
      have h4 : 2 ^ (2 ^ j + 3) ≤ 2 ^ (2 ^ (j + 1)) := Nat.pow_le_pow_right (by norm_num) hpow
      exact h1.trans (h2.trans (h3.trans h4))

/-- Tower of powers of `2` (`main.tex:490`): `towerTwo 0 = 2`, `towerTwo (k + 1) = 2 ^ towerTwo k`.
-/
def towerTwo : ℕ → ℕ
  | 0 => 2
  | k + 1 => 2 ^ towerTwo k

/-- `towerTwo` is monotone. -/
lemma towerTwo_mono : Monotone towerTwo :=
  monotone_nat_of_le_succ fun k ↦ Nat.le_of_lt (Nat.lt_two_pow_self (n := towerTwo k))

/-- **Szemerédi's Regularity Lemma** (`main.tex:144-146, 398-402`, Theorem
`\ref{SzemerediRegularity}`): for every `ε > 0`, there exists a constant `M` (independent of the
graph) such that every finite graph `G` has an `ε`-regular partition (diagonal pairs included) into
at most `M` parts. -/
theorem szemeredi_regularity_lemma {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∃ P : Finpartition (univ : Finset V), IsRegularPartition G ε P ∧ #P.parts ≤ M := by
  let last : ℕ := ⌈1 / ε ^ 5⌉₊ + 1
  refine ⟨towerTwo (2 * last), fun {V} _ _ G _ ↦ ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨⊥, isRegularPartition_bot G hε, ?_⟩
    rw [Finpartition.card_bot, card_univ, Fintype.card_eq_zero]
    exact Nat.zero_le _
  have hstep :
      ∀ i : ℕ, ∃ P : Finpartition (univ : Finset V),
        #P.parts ≤ towerTwo (2 * i) ∧
        (IsRegularPartition G ε P ∨ (i : ℝ) * ε ^ 5 ≤ meanSquareDensity G P) := by
    intro i
    induction i with
    | zero =>
      refine ⟨Finpartition.indiscrete Finset.univ_nonempty.ne_empty, ?_, Or.inr ?_⟩
      · rw [Finpartition.indiscrete_parts, card_singleton]
        norm_num [towerTwo]
      · rw [Nat.cast_zero, zero_mul, meanSquareDensity_eq_weightedEnergy]
        exact G.weightedEnergy_nonneg _
    | succ i ih =>
      obtain ⟨P, hcard, hreg | henergy⟩ := ih
      · refine ⟨P, hcard.trans (towerTwo_mono (by omega)), Or.inl hreg⟩
      · by_cases hP : IsRegularPartition G ε P
        · exact ⟨P, hcard.trans (towerTwo_mono (by omega)), Or.inl hP⟩
        · obtain ⟨Q, _, hQenergy, _, hQcard⟩ := exists_refinement G hP hε
          refine ⟨Q, ?_, Or.inr ?_⟩
          · calc #Q.parts
                ≤ #P.parts * 2 ^ (#P.parts + 1) := hQcard
              _ ≤ 2 ^ (2 ^ #P.parts) := le_tower_two #P.parts
              _ ≤ 2 ^ (2 ^ towerTwo (2 * i)) :=
                  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hcard)
              _ = towerTwo (2 * (i + 1)) := by
                  have h2 : 2 * (i + 1) = (2 * i + 1) + 1 := by omega
                  rw [h2, towerTwo, towerTwo]
          · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
            linarith
  obtain ⟨P, hcard, hreg | henergy⟩ := hstep last
  · exact ⟨P, hreg, hcard⟩
  · exfalso
    have hbd : meanSquareDensity G P ≤ 1 := mean_square_density_bounded G P
    have hε5 : 0 < ε ^ 5 := pow_pos hε 5
    have hgt : 1 < (last : ℝ) * ε ^ 5 := by
      have hceil : 1 / ε ^ 5 < (last : ℝ) := by
        simp only [last, Nat.cast_add, Nat.cast_one]
        linarith [Nat.le_ceil (1 / ε ^ 5)]
      calc (1 : ℝ) = (1 / ε ^ 5) * ε ^ 5 := by field_simp
        _ < (last : ℝ) * ε ^ 5 := mul_lt_mul_of_pos_right hceil hε5
    linarith

/-! ### Equitable Szemerédi Regularity Lemma (Section 6, Theorem `\ref{equitable}`) -/

/-- **Equitable Szemerédi Regularity Lemma** (`main.tex:941-943`, Theorem `\ref{equitable}`):
for every `ε > 0` and `m₀ : ℕ`, there exists `M` such that every graph `G` on at least `m₀`
vertices has an equitable partition `P` into `k` parts with `m₀ ≤ k ≤ M` that is both `ε`-regular
(diagonal pairs included) and `ε`-uniform in Mathlib's off-diagonal sense. -/
theorem szemeredi_regularity_equitable {ε : ℝ} (hε : 0 < ε) (m₀ : ℕ) :
    ∃ M : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      m₀ ≤ Fintype.card V →
      ∃ P : Finpartition (univ : Finset V),
        P.IsEquipartition ∧ m₀ ≤ #P.parts ∧ #P.parts ≤ M ∧
        IsRegularPartition G ε P ∧ P.IsUniform G ε := by
  let l : ℕ := max m₀ ⌈8 / ε⌉₊
  let M : ℕ := max l (SzemerediRegularity.bound (ε / 8) l)
  refine ⟨M, fun {V} _ _ G _ hm₀ ↦ ?_⟩
  rcases lt_or_ge (Fintype.card V) l with hsmall | hlarge
  · refine ⟨⊥, Finpartition.bot_isEquipartition _, ?_, ?_, isRegularPartition_bot G hε,
      Finpartition.bot_isUniform G hε⟩
    · simpa [Finpartition.card_bot] using hm₀
    · rw [Finpartition.card_bot, card_univ]
      exact hsmall.le.trans (le_max_left _ _)
  · obtain ⟨P, hPeq, hPl, hPM, hPunif⟩ :=
      szemeredi_regularity G (show (0 : ℝ) < ε / 8 by positivity) hlarge
    refine ⟨P, hPeq, (le_max_left m₀ _).trans hPl, hPM.trans (le_max_right _ _), ?_,
      hPunif.mono (by linarith)⟩
    have hk_pos : 0 < #P.parts := by
      have hceil_pos : 0 < ⌈8 / ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
      exact lt_of_lt_of_le (lt_of_lt_of_le hceil_pos (le_max_right m₀ _)) hPl
    have hk_le_n : #P.parts ≤ Fintype.card V := by
      simpa [card_univ] using P.card_parts_le_card
    have hpart_le : ∀ R ∈ P.parts, (#R : ℝ) ≤ 2 * (Fintype.card V : ℝ) / (#P.parts : ℝ) := by
      intro R hR
      have hdiv_ge : 1 ≤ Fintype.card V / #P.parts := Nat.div_pos hk_le_n hk_pos
      have hR_le : #R ≤ Fintype.card V / #P.parts + 1 := by
        simpa [card_univ] using hPeq.card_part_le_average_add_one hR
      have hR_le2 : #R ≤ 2 * (Fintype.card V / #P.parts) := by omega
      have hdiv_real : ((Fintype.card V / #P.parts : ℕ) : ℝ) ≤
          (Fintype.card V : ℝ) / (#P.parts : ℝ) :=
        Nat.cast_div_le
      calc (#R : ℝ)
          ≤ (2 * (Fintype.card V / #P.parts) : ℕ) := by exact_mod_cast hR_le2
        _ = 2 * ((Fintype.card V / #P.parts : ℕ) : ℝ) := by push_cast; ring
        _ ≤ 2 * ((Fintype.card V : ℝ) / (#P.parts : ℝ)) := by gcongr
        _ = 2 * (Fintype.card V : ℝ) / (#P.parts : ℝ) := by ring
    have hpair_le : ∀ p ∈ P.parts ×ˢ P.parts,
        (#p.1 : ℝ) * (#p.2 : ℝ) ≤ 4 * (Fintype.card V : ℝ) ^ 2 / (#P.parts : ℝ) ^ 2 := by
      rintro ⟨R, S⟩ hp
      rw [mem_product] at hp
      calc (#R : ℝ) * (#S : ℝ)
          ≤ (2 * (Fintype.card V : ℝ) / (#P.parts : ℝ)) *
              (2 * (Fintype.card V : ℝ) / (#P.parts : ℝ)) :=
            mul_le_mul (hpart_le R hp.1) (hpart_le S hp.2) (Nat.cast_nonneg _) (by positivity)
        _ = 4 * (Fintype.card V : ℝ) ^ 2 / (#P.parts : ℝ) ^ 2 := by ring
    have hsub :
        irregularPairs G ε P ⊆ P.nonUniforms G (ε / 8) ∪ P.parts.diag := by
      rintro ⟨R, S⟩ hmem
      rw [mem_irregularPairs_iff] at hmem
      by_cases hRS : R = S
      · exact mem_union_right _ (mem_diag.mpr ⟨hmem.1, hRS⟩)
      · refine mem_union_left _
          ((Finpartition.mk_mem_nonUniforms P G).mpr ⟨hmem.1, hmem.2.1, hRS, ?_⟩)
        intro hunif
        exact hmem.2.2 (IsRegularPair.mono G (by linarith) (isRegularPair_of_isUniform G hunif))
    have hcard_irreg :
        (#(irregularPairs G ε P) : ℝ) ≤
          (ε / 8) * (#P.parts : ℝ) ^ 2 + (#P.parts : ℝ) := by
      have h1 : #(irregularPairs G ε P) ≤ #(P.nonUniforms G (ε / 8)) + #P.parts := by
        calc #(irregularPairs G ε P)
            ≤ #(P.nonUniforms G (ε / 8) ∪ P.parts.diag) := card_le_card hsub
          _ ≤ #(P.nonUniforms G (ε / 8)) + #P.parts.diag := card_union_le _ _
          _ = #(P.nonUniforms G (ε / 8)) + #P.parts := by rw [diag_card]
      have h2 : (#(P.nonUniforms G (ε / 8)) : ℝ) ≤ (ε / 8) * (#P.parts : ℝ) ^ 2 := by
        have hu : (#(P.nonUniforms G (ε / 8)) : ℝ) ≤
            (#P.parts * (#P.parts - 1) : ℕ) * (ε / 8) := hPunif
        have hkk : (#P.parts * (#P.parts - 1) : ℕ) ≤ #P.parts ^ 2 := by
          rw [sq]
          exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        calc (#(P.nonUniforms G (ε / 8)) : ℝ)
            ≤ (#P.parts * (#P.parts - 1) : ℕ) * (ε / 8) := hu
          _ ≤ (#P.parts ^ 2 : ℕ) * (ε / 8) := by gcongr
          _ = (ε / 8) * (#P.parts : ℝ) ^ 2 := by push_cast; ring
      have h1r : (#(irregularPairs G ε P) : ℝ) ≤
          (#(P.nonUniforms G (ε / 8)) : ℝ) + (#P.parts : ℝ) := by exact_mod_cast h1
      linarith
    have hk_ge_8 : 8 / ε ≤ (#P.parts : ℝ) := by
      have h1 : (⌈8 / ε⌉₊ : ℝ) ≤ (#P.parts : ℝ) := by
        exact_mod_cast (le_max_right m₀ _).trans hPl
      exact (Nat.le_ceil _).trans h1
    have hk_rpos : (0 : ℝ) < #P.parts := Nat.cast_pos.mpr hk_pos
    rw [isRegularPartition_iff]
    calc ∑ p ∈ irregularPairs G ε P, (#p.1 : ℝ) * (#p.2 : ℝ)
        ≤ ∑ _p ∈ irregularPairs G ε P,
            (4 * (Fintype.card V : ℝ) ^ 2 / (#P.parts : ℝ) ^ 2) := by
          refine sum_le_sum fun p hp ↦ hpair_le p ?_
          rw [mem_product]
          have hm := (mem_irregularPairs_iff G).mp hp
          exact ⟨hm.1, hm.2.1⟩
      _ = (#(irregularPairs G ε P) : ℝ) *
            (4 * (Fintype.card V : ℝ) ^ 2 / (#P.parts : ℝ) ^ 2) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((ε / 8) * (#P.parts : ℝ) ^ 2 + (#P.parts : ℝ)) *
            (4 * (Fintype.card V : ℝ) ^ 2 / (#P.parts : ℝ) ^ 2) := by
          gcongr
      _ = (ε / 2 + 4 / (#P.parts : ℝ)) * (Fintype.card V : ℝ) ^ 2 := by
          field_simp
          ring
      _ ≤ (ε / 2 + ε / 2) * (Fintype.card V : ℝ) ^ 2 := by
          have h4k : 4 / (#P.parts : ℝ) ≤ ε / 2 := by
            rw [div_le_iff₀ hk_rpos]
            have h8 : 8 ≤ (#P.parts : ℝ) * ε := (div_le_iff₀ hε).mp hk_ge_8
            linarith
          gcongr
      _ = ε * (Fintype.card V : ℝ) ^ 2 := by ring

end Papers.arxiv_2207_07499
