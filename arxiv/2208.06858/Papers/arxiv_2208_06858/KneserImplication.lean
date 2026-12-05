module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Ehud Friedgut, Gil Kalai, Guy
   Kindler, "The Success Probability in Levine’s Hat Problem, and Independent Sets in Graphs",
   arXiv:2208.06858, https://arxiv.org/abs/2208.06858, DOI: https://doi.org/10.1137/22m1515975.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Papers.arxiv_2208_06858.Defs
public import Papers.arxiv_2208_06858.KneserAndPartition
public import Papers.arxiv_2208_06858.RandomSubgraphDefs

import PaperLib.Combinatorics.SimpleGraph.Kneser
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Reduction of `Kneser2Conjecture` and `LevineHatConjecture` to `RandomIndSetConjecture`

This module formalizes the implication in Subsection 2.4 (`main.tex:412–428`) of
Alon–Friedgut–Kalai–Kindler (`arXiv:2208.06858`), all under standard Lean axioms:

1. **Simple Kneser cube `simpleKneserCube` and `SimpleGraph.boxPower t (simpleKneserCube n)`**:
   Relates independent sets of the looped graph `(kneserCubeGraph n).boxPower t` and the
   loopless simple graph `SimpleGraph.boxPower t (simpleKneserCube n)`, establishing
   `pIntersectingFin t n ≤ barAlpha (SimpleGraph.boxPower t (simpleKneserCube n)) ≤
     pIntersectingFin t n + t / 2 ^ n` and
   `pIntersectingFin (t + 1) n ≤ alphaStar (SimpleGraph.boxPower t (simpleKneserCube n))`.
2. **Isolated-vertex padding lemma (`G ⊕g ⊥_m`)**:
   Proves `barAlpha_sum_bot`, `card_mul_alphaStar_le_sum_bot`, and
   `alphaStar_le_alphaStar_sum_bot`.
3. **Implication `RandomIndSetConjecture → Kneser2Conjecture` (`main.tex:412–428`)**:
   Uses isolated-vertex padding so that `α ≤ barAlpha H_n` holds at every `n ≥ 1` without
   requiring continuity of `epsStar`, giving `randomIndSetConjecture_imp_kneserHatConjecture`,
   `randomIndSetConjecture_imp_kneser2Conjecture`, and
   `randomIndSetConjecture_imp_levineHatConjecture`.
-/

public section

namespace Papers.arxiv_2208_06858

open Finset Filter

section SimpleKneserCube

/-- The simple Kneser graph on `{0, 1}^n`: distinct Boolean `n`-tuples with disjoint supports
(removing the self-loop at `fun _ ↦ false` from `kneserCubeGraph n`). -/
def simpleKneserCube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := x ≠ y ∧ ∀ i : Fin n, ¬ (x i = true ∧ y i = true)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun i hi ↦ h.2 i ⟨hi.2, hi.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `simpleKneserCube`. -/
theorem simpleKneserCube_def (n : ℕ) :
    (simpleKneserCube n).Adj =
      fun x y : Fin n → Bool ↦ x ≠ y ∧ ∀ i : Fin n, ¬ (x i = true ∧ y i = true) := by
  rfl

/-- Adjacency characterization for `simpleKneserCube`. -/
@[simp]
theorem simpleKneserCube_adj {n : ℕ} (x y : Fin n → Bool) :
    (simpleKneserCube n).Adj x y ↔ x ≠ y ∧ ∀ i : Fin n, ¬ (x i = true ∧ y i = true) := by
  rw [simpleKneserCube_def]

/-- `simpleKneserCube n` equals `(kneserCubeGraph n).toSimpleGraph`. -/
theorem simpleKneserCube_eq_toSimpleGraph (n : ℕ) :
    simpleKneserCube n = (kneserCubeGraph n).toSimpleGraph := by
  ext x y; simp

/-- Every independent set of `(kneserCubeGraph n).boxPower t` is an independent set of
`SimpleGraph.boxPower t (simpleKneserCube n)`. -/
theorem isIndepSet_simpleKneserCube_boxPower_of_kneserCubeGraph {t n : ℕ}
    {S : Set (Fin t → Fin n → Bool)}
    (hS : ((kneserCubeGraph n).boxPower t).IsIndepSet S) :
    (SimpleGraph.boxPower t (simpleKneserCube n)).IsIndepSet S := by
  rw [LoopedGraph.isIndepSet_def] at hS
  intro x hx y hy _ hadj
  obtain ⟨i, hi, heq⟩ := SimpleGraph.boxPower_adj.mp hadj
  exact hS x hx y hy ((LoopedGraph.boxPower_adj (kneserCubeGraph n) t x y).mpr
    ⟨i, (kneserCubeGraph_adj (x i) (y i)).mpr
      ((simpleKneserCube_adj (x i) (y i)).mp hi).2, heq⟩)

/-- Every independent set of `SimpleGraph.boxPower t (simpleKneserCube n)` containing no
zero coordinate `fun _ ↦ false` is an independent set of `(kneserCubeGraph n).boxPower t`. -/
theorem isIndepSet_kneserCubeGraph_boxPower_of_nonzero {t n : ℕ}
    {S : Set (Fin t → Fin n → Bool)}
    (hnz : ∀ x ∈ S, ∀ i : Fin t, x i ≠ fun _ ↦ false)
    (hS : (SimpleGraph.boxPower t (simpleKneserCube n)).IsIndepSet S) :
    ((kneserCubeGraph n).boxPower t).IsIndepSet S := by
  rw [LoopedGraph.isIndepSet_def]
  intro x hx y hy hadj
  obtain ⟨i, hi, heq⟩ := (LoopedGraph.boxPower_adj (kneserCubeGraph n) t x y).mp hadj
  by_cases hxy : x i = y i
  · have hloop : (kneserCubeGraph n).Adj (x i) (x i) := hxy ▸ hi
    exact hnz x hx i ((kneserCubeGraph_adj_self_iff (x i)).mp hloop)
  · have hne : x ≠ y := fun h ↦ hxy (congrFun h i)
    exact hS hx hy hne (SimpleGraph.boxPower_adj.mpr
      ⟨i, (simpleKneserCube_adj (x i) (y i)).mpr ⟨hxy, (kneserCubeGraph_adj _ _).mp hi⟩, heq⟩)

/-- Lower bound `pIntersectingFin t n ≤ barAlpha (SimpleGraph.boxPower t (simpleKneserCube n))`
for `1 ≤ t`. -/
theorem pIntersectingFin_le_barAlpha_simpleKneserCube_boxPower {t n : ℕ} (ht : 1 ≤ t) :
    pIntersectingFin t n ≤ barAlpha (SimpleGraph.boxPower t (simpleKneserCube n)) := by
  rw [pIntersectingFin_eq_barAlpha_kneserCubeGraph ht, LoopedGraph.barAlpha_def, barAlpha_def]
  obtain ⟨S, hS, hcard⟩ := ((kneserCubeGraph n).boxPower t).exists_isIndepSet_card_eq_indepNum
  have hS' : (SimpleGraph.boxPower t (simpleKneserCube n)).IsIndepSet
      (S : Set (Fin t → Fin n → Bool)) :=
    isIndepSet_simpleKneserCube_boxPower_of_kneserCubeGraph hS
  rw [← hcard]
  gcongr
  exact hS'.card_le_indepNum

/-- Upper bound `barAlpha (SimpleGraph.boxPower t (simpleKneserCube n)) ≤`
`pIntersectingFin t n + t / 2 ^ n` for `1 ≤ t`. -/
theorem barAlpha_simpleKneserCube_boxPower_le {t n : ℕ} (ht : 1 ≤ t) :
    barAlpha (SimpleGraph.boxPower t (simpleKneserCube n)) ≤
      pIntersectingFin t n + (t : ℝ) / (2 ^ n : ℝ) := by
  classical
  let G := SimpleGraph.boxPower t (simpleKneserCube n)
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  let I₀ : Finset (Fin t → Fin n → Bool) :=
    I.filter fun x ↦ ∀ i : Fin t, x i ≠ fun _ ↦ false
  let Z : Finset (Fin t → Fin n → Bool) :=
    Finset.univ.filter fun x ↦ ∃ i : Fin t, x i = fun _ ↦ false
  have hsub : I ⊆ I₀ ∪ Z := by
    intro x hx
    by_cases hnz : ∀ i : Fin t, x i ≠ fun _ ↦ false
    · exact Finset.mem_union_left Z (Finset.mem_filter.mpr ⟨hx, hnz⟩)
    · push Not at hnz
      exact Finset.mem_union_right I₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnz⟩)
  have hI₀_indep : ((kneserCubeGraph n).boxPower t).IsIndepSet
      (I₀ : Set (Fin t → Fin n → Bool)) := by
    refine isIndepSet_kneserCubeGraph_boxPower_of_nonzero ?_ ?_
    · intro x hx
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    · exact hI.isIndepSet.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hI₀_le : I₀.card ≤ ((kneserCubeGraph n).boxPower t).indepNum :=
    LoopedGraph.card_le_indepNum hI₀_indep
  let Zi : Fin t → Finset (Fin t → Fin n → Bool) := fun i ↦
    Finset.univ.filter fun x ↦ x i = fun _ ↦ false
  have hZ_eq : Z = Finset.univ.biUnion Zi := by
    ext x
    simp [Z, Zi]
  have hZi_card : ∀ i : Fin t, (Zi i).card = (2 ^ n) ^ (t - 1) := by
    intro i
    let e : {x : Fin t → Fin n → Bool // x i = fun _ ↦ false} ≃
        ({j : Fin t // j ≠ i} → Fin n → Bool) :=
      { toFun := fun x j ↦ x.1 j.1
        invFun := fun g ↦ ⟨fun k ↦ if h : k = i then fun _ ↦ false else g ⟨k, h⟩, by simp⟩
        left_inv := fun x ↦ Subtype.ext <| funext fun k ↦ by
          by_cases h : k = i
          · subst h; simp [x.2]
          · simp [h]
        right_inv := fun g ↦ funext fun ⟨j, hj⟩ ↦ by simp [hj] }
    have hsub_eq : Fintype.card {x : Fin t // x = i} = 1 := Fintype.card_unique
    have hZ_coe : (Zi i).card =
        Fintype.card {x : Fin t → Fin n → Bool // x i = fun _ ↦ false} := by
      rw [Fintype.card_subtype]
    rw [hZ_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_subtype_compl,
      hsub_eq, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hZ_le : Z.card ≤ t * (2 ^ n) ^ (t - 1) := by
    rw [hZ_eq]
    refine Finset.card_biUnion_le.trans ?_
    simp [hZi_card]
  have hI_le : I.card ≤ ((kneserCubeGraph n).boxPower t).indepNum + t * (2 ^ n) ^ (t - 1) :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le I₀ Z).trans (Nat.add_le_add hI₀_le hZ_le))
  have hcard_dom : Fintype.card (Fin t → Fin n → Bool) = (2 ^ n) ^ t := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hpow_split : (2 ^ n : ℝ) ^ t = (2 ^ n : ℝ) ^ (t - 1) * (2 ^ n : ℝ) := by
    have ht1 : t = (t - 1) + 1 := (Nat.sub_add_cancel ht).symm
    conv_lhs => rw [ht1, pow_succ]
  have h2nm_pos : (0 : ℝ) < (2 ^ n : ℝ) ^ (t - 1) := by positivity
  rw [barAlpha_def, ← hI.card_eq, pIntersectingFin_eq_barAlpha_kneserCubeGraph ht,
    LoopedGraph.barAlpha_def, hcard_dom]
  have hI_leR : (I.card : ℝ) ≤
      (((kneserCubeGraph n).boxPower t).indepNum : ℝ) +
        (t : ℝ) * (2 ^ n : ℝ) ^ (t - 1) := by
    exact_mod_cast hI_le
  have hcast_pow : (((2 ^ n) ^ t : ℕ) : ℝ) = (2 ^ n : ℝ) ^ t := by push_cast; rfl
  rw [hcast_pow]
  have hdiv1 : (I.card : ℝ) / ((2 ^ n : ℝ) ^ t) ≤
      ((((kneserCubeGraph n).boxPower t).indepNum : ℝ) +
        (t : ℝ) * (2 ^ n : ℝ) ^ (t - 1)) / ((2 ^ n : ℝ) ^ t) :=
    div_le_div_of_nonneg_right hI_leR (by positivity)
  refine hdiv1.trans_eq ?_
  rw [add_div]
  congr 1
  rw [hpow_split, mul_comm ((2 ^ n : ℝ) ^ (t - 1)), mul_div_mul_right _ _ h2nm_pos.ne']

/-- **Inequality `\eqref{1}` transfer**: `pIntersectingFin (t + 1) n ≤ alphaStar (G_n)` where
`G_n = SimpleGraph.boxPower t (simpleKneserCube n)`, for `1 ≤ t` and `1 ≤ n`. -/
theorem pIntersectingFin_succ_le_alphaStar_simpleKneserCube {t n : ℕ}
    (ht : 1 ≤ t) (hn : 1 ≤ n) :
    pIntersectingFin (t + 1) n ≤ alphaStar (SimpleGraph.boxPower t (simpleKneserCube n)) := by
  obtain ⟨V, hV, hle⟩ := exists_partition_pIntersectingFin_succ_le ht hn
  let r := Fintype.card (maxIntersectingFamily n)
  let e : Fin r ≃ maxIntersectingFamily n := (Fintype.equivFin (maxIntersectingFamily n)).symm
  let eSet : Finset (Fin r) ≃ Finset (maxIntersectingFamily n) :=
    { toFun := fun R ↦ R.map e.toEmbedding
      invFun := fun R ↦ R.map e.symm.toEmbedding
      left_inv := fun R ↦ by ext i; simp
      right_inv := fun R ↦ by ext W; simp }
  let D : Finset (Fin r) → ℝ := fun R ↦ InducedMaxInterDist n (eSet R)
  let U : Fin r → Finset (Fin t → Fin n → Bool) := fun i ↦ V (e i)
  have hD_sum : ∑ R, D R = 1 := by
    simpa [D] using (Equiv.sum_comp eSet (InducedMaxInterDist n)).trans
      (sum_inducedMaxInterDist_eq_one n)
  have hD_marg : ∀ i : Fin r, ∑ R with i ∈ R, D R = 1 / 2 := fun i ↦ by
    simp_rw [Finset.sum_filter]
    have hcomp :
        (∑ R : Finset (Fin r),
          if e i ∈ eSet R then InducedMaxInterDist n (eSet R) else 0) =
        ∑ R : Finset (maxIntersectingFamily n),
          if e i ∈ R then InducedMaxInterDist n R else 0 :=
      Equiv.sum_comp eSet (fun R ↦ if e i ∈ R then InducedMaxInterDist n R else 0)
    have heq : (∑ R : Finset (Fin r), if i ∈ R then D R else 0) =
        ∑ R : Finset (Fin r), if e i ∈ eSet R then InducedMaxInterDist n (eSet R) else 0 :=
      Finset.sum_congr rfl fun R _ ↦ by simp [eSet, D]
    rw [heq, hcomp, ← Finset.sum_filter]
    exact marginal_inducedMaxInterDist (e i)
  have hD_corr : ∀ U₁ U₂ : Finset (Finset (Fin r)),
      IsUpperSet (U₁ : Set (Finset (Fin r))) → IsUpperSet (U₂ : Set (Finset (Fin r))) →
      (∑ R ∈ U₁, D R) * (∑ R ∈ U₂, D R) ≤ ∑ R ∈ U₁ ∩ U₂, D R := by
    intro U₁ U₂ hU₁ hU₂
    have hmap : ∀ (A : Finset (Finset (Fin r))), IsUpperSet (A : Set (Finset (Fin r))) →
        IsUpperSet ((A.map eSet.toEmbedding : Finset _) :
          Set (Finset (maxIntersectingFamily n))) := fun A hA R₁ R₂ hleR hR₁ ↦ by
      obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hR₁)
      refine Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨eSet.symm R₂, hA (fun i hi ↦
        Finset.mem_map.mpr ⟨e i, hleR (Finset.mem_map.mpr ⟨i, hi, rfl⟩),
          e.symm_apply_apply i⟩) hB, eSet.apply_symm_apply R₂⟩)
    have hs1 : ∑ R ∈ U₁, D R = ∑ R ∈ U₁.map eSet.toEmbedding, InducedMaxInterDist n R := by
      rw [Finset.sum_map]; rfl
    have hs2 : ∑ R ∈ U₂, D R = ∑ R ∈ U₂.map eSet.toEmbedding, InducedMaxInterDist n R := by
      rw [Finset.sum_map]; rfl
    have hs12 : ∑ R ∈ U₁ ∩ U₂, D R =
        ∑ R ∈ U₁.map eSet.toEmbedding ∩ U₂.map eSet.toEmbedding, InducedMaxInterDist n R := by
      rw [← Finset.map_inter U₁ U₂, Finset.sum_map]; rfl
    rw [hs1, hs2, hs12]
    exact isUpperSet_corr_inducedMaxInterDist (hmap U₁ hU₁) (hmap U₂ hU₂)
  have hD : IsPosCorrHalfDist r D :=
    (isPosCorrHalfDist_def r D).mpr
      ⟨fun R ↦ inducedMaxInterDist_nonneg n (eSet R), hD_sum, hD_marg, hD_corr⟩
  have hdisj : Pairwise (Function.onFun Disjoint U) :=
    fun i j hij ↦ Finset.disjoint_left.mpr fun x₁ hxi hxj ↦
      hij (e.injective ((hV x₁).unique hxi hxj))
  have hcov : Finset.univ ⊆ Finset.univ.biUnion U := by
    intro x₁ _
    obtain ⟨W, hW, _⟩ := hV x₁
    exact Finset.mem_biUnion.mpr ⟨e.symm W, Finset.mem_univ _, by simpa [U] using hW⟩
  have hbi : ∀ R : Finset (Fin r), (eSet R).biUnion V = R.biUnion U := fun R ↦ by
    ext x₁
    change x₁ ∈ (R.map e.toEmbedding).biUnion V ↔ x₁ ∈ R.biUnion U
    simp only [Finset.mem_biUnion, Finset.mem_map, Equiv.coe_toEmbedding, U]
    exact ⟨fun ⟨_, ⟨i, hi, rfl⟩, h⟩ ↦ ⟨i, hi, h⟩, fun ⟨i, hi, h⟩ ↦ ⟨e i, ⟨i, hi, rfl⟩, h⟩⟩
  have hsum_eq :
      (∑ R : Finset (maxIntersectingFamily n), InducedMaxInterDist n R *
        sSup {r' : ℝ | ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (intersectingFamily n) t,
          r' = unifProb (W₁ ∩ R.biUnion V)}) =
      ∑ R : Finset (Fin r), D R *
        sSup {r' : ℝ | ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (intersectingFamily n) t,
          r' = unifProb (W₁ ∩ R.biUnion U)} := by
    refine (Equiv.sum_comp eSet (fun R ↦ InducedMaxInterDist n R *
      sSup {r' : ℝ | ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (intersectingFamily n) t,
        r' = unifProb (W₁ ∩ R.biUnion V)})).symm.trans ?_
    exact Finset.sum_congr rfl fun R _ ↦ by rw [hbi R]
  let G := SimpleGraph.boxPower t (simpleKneserCube n)
  have hterm_le : ∀ R : Finset (Fin r),
      sSup {r' : ℝ | ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (intersectingFamily n) t,
        r' = unifProb (W₁ ∩ R.biUnion U)} ≤
      (inducedIndepNum G (R.biUnion U) : ℝ) /
        (Fintype.card (Fin t → Fin n → Bool) : ℝ) := by
    intro R
    obtain ⟨W₀, hW₀⟩ := winningSetFamily_nonempty (intersectingFamily_nonempty n) t
    refine csSup_le ⟨unifProb (W₀ ∩ R.biUnion U), W₀, hW₀, rfl⟩ ?_
    rintro _ ⟨W₁, hW₁, rfl⟩
    have hW₁_ind : ((kneserCubeGraph n).boxPower t).IsIndepSet
        (W₁ : Set (Fin t → Fin n → Bool)) :=
      (mem_winningSetFamily_intersecting_iff_isIndepSet ht).mp hW₁
    rw [LoopedGraph.isIndepSet_def] at hW₁_ind
    have hinter_ind : ((kneserCubeGraph n).boxPower t).IsIndepSet
        ((W₁ ∩ R.biUnion U : Finset _) : Set (Fin t → Fin n → Bool)) := by
      rw [LoopedGraph.isIndepSet_def]
      intro x hx y hy hadj
      exact hW₁_ind x (Finset.mem_inter.mp (Finset.mem_coe.mp hx)).1
        y (Finset.mem_inter.mp (Finset.mem_coe.mp hy)).1 hadj
    have hG_ind : G.IsIndepSet ((W₁ ∩ R.biUnion U : Finset _) : Set (Fin t → Fin n → Bool)) :=
      isIndepSet_simpleKneserCube_boxPower_of_kneserCubeGraph hinter_ind
    have hcard : (W₁ ∩ R.biUnion U).card ≤ inducedIndepNum G (R.biUnion U) :=
      card_le_inducedIndepNum hG_ind Finset.inter_subset_right
    rw [unifProb_def]
    gcongr
  calc
    pIntersectingFin (t + 1) n
        ≤ ∑ R : Finset (maxIntersectingFamily n), InducedMaxInterDist n R *
            sSup {r' : ℝ | ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (intersectingFamily n) t,
              r' = unifProb (W₁ ∩ R.biUnion V)} := hle
    _ = ∑ R : Finset (Fin r), D R *
          sSup {r' : ℝ | ∃ W₁ ∈ winningSetFamily (Fin n → Bool) (intersectingFamily n) t,
            r' = unifProb (W₁ ∩ R.biUnion U)} := hsum_eq
    _ ≤ ∑ R : Finset (Fin r), D R *
          ((inducedIndepNum G (R.biUnion U) : ℝ) /
            (Fintype.card (Fin t → Fin n → Bool) : ℝ)) :=
          Finset.sum_le_sum fun R _ ↦ mul_le_mul_of_nonneg_left (hterm_le R) (hD.nonneg R)
    _ ≤ alphaStar G := le_alphaStar_of_biUnion G hD U hdisj hcov

end SimpleKneserCube

section IsolatedVertexPadding

/-- Normalized independence number of `G ⊕g (⊥ : SimpleGraph (Fin m))`. -/
theorem barAlpha_sum_bot {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    barAlpha (G ⊕g (⊥ : SimpleGraph (Fin m))) =
      ((Fintype.card V : ℝ) * barAlpha G + (m : ℝ)) /
        ((Fintype.card V : ℝ) + (m : ℝ)) := by
  rw [barAlpha_def, SimpleGraph.indepNum_sum_eq_add, SimpleGraph.indepNum_bot,
    Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin]
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    rw [SimpleGraph.indepNum_of_isEmpty G, hV]
    simp
  · have hVpos : (Fintype.card V : ℝ) ≠ 0 := by positivity
    rw [barAlpha_def, mul_div_cancel₀ _ hVpos]
    push_cast
    rfl

/-- Padding `G` with `m` isolated vertices preserves `(Fintype.card V) * alphaStar G` up to the
enlarged denominator `Fintype.card V + m`. -/
theorem card_mul_alphaStar_le_sum_bot {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (m : ℕ) :
    (Fintype.card V : ℝ) * alphaStar G ≤
      ((Fintype.card V : ℝ) + (m : ℝ)) * alphaStar (G ⊕g (⊥ : SimpleGraph (Fin m))) := by
  let H := G ⊕g (⊥ : SimpleGraph (Fin m))
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hne : {x : ℝ | ∃ (r : ℕ) (D : Finset (Fin r) → ℝ) (U : Fin r → Finset V),
      IsPosCorrHalfDist r D ∧ (∀ v : V, ∃! i : Fin r, v ∈ U i) ∧
        x = ∑ R : Finset (Fin r),
          D R * ((inducedIndepNum G (partUnion U R) : ℝ) /
            (Fintype.card V : ℝ))}.Nonempty :=
    ⟨_, 1, unifBoolSubsetDist 1, fun _ ↦ Finset.univ, unifBoolSubsetDist_isPosCorrHalfDist 1,
      fun v ↦ ⟨0, Finset.mem_univ v, fun i _ ↦ Subsingleton.elim i 0⟩, rfl⟩
  have halpha_le : alphaStar G ≤
      ((Fintype.card V : ℝ) + (m : ℝ)) * alphaStar H / (Fintype.card V : ℝ) := by
    rw [alphaStar_def]
    refine csSup_le hne ?_
    rintro x ⟨r, D, U, hD, hpart, rfl⟩
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨i₀, _, _⟩ := hpart v₀
    let U' : Fin r → Finset (V ⊕ Fin m) := fun i ↦
      if i = i₀ then (U i).disjSum Finset.univ else (U i).disjSum ∅
    have hpart' : ∀ w : V ⊕ Fin m, ∃! i : Fin r, w ∈ U' i := by
      rintro (v | k)
      · obtain ⟨i, hi, huniq⟩ := hpart v
        refine ⟨i, ?_, fun j hj ↦ ?_⟩
        · dsimp [U']
          split_ifs <;> exact Finset.inl_mem_disjSum.mpr hi
        · dsimp [U'] at hj
          split_ifs at hj <;> exact huniq j (Finset.inl_mem_disjSum.mp hj)
      · refine ⟨i₀, ?_, fun j hj ↦ ?_⟩
        · simp [U']
        · by_contra hne
          simp [U', hne] at hj
    have hind_le : ∀ R : Finset (Fin r),
        inducedIndepNum G (partUnion U R) ≤
          inducedIndepNum H (partUnion U' R) := by
      intro R
      obtain ⟨I, hI, hIU, hcard⟩ :=
        exists_isIndepSet_subset_card_eq_inducedIndepNum G (partUnion U R)
      let I' : Finset (V ⊕ Fin m) := I.map ⟨Sum.inl, Sum.inl_injective⟩
      have hI' : H.IsIndepSet (I' : Set (V ⊕ Fin m)) := by
        intro x hx y hy hxy hadj
        simp only [I', Finset.coe_map, Set.mem_image, Finset.mem_coe,
          Function.Embedding.coeFn_mk] at hx hy
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact hI ha hb (fun h ↦ hxy (congrArg Sum.inl h)) (SimpleGraph.sum_adj_inl.mp hadj)
      have hI'U : I' ⊆ partUnion U' R := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
        obtain ⟨i, hiR, hvi⟩ := mem_partUnion_iff.mp (hIU hv)
        refine mem_partUnion_iff.mpr ⟨i, hiR, ?_⟩
        dsimp [U']
        split_ifs <;> exact Finset.inl_mem_disjSum.mpr hvi
      simpa [I', hcard] using card_le_inducedIndepNum hI' hI'U
    have hcardH : (Fintype.card (V ⊕ Fin m) : ℝ) = (Fintype.card V : ℝ) + (m : ℝ) := by
      simp [Fintype.card_sum]
    have hsum_le :
        (Fintype.card V : ℝ) * ∑ R : Finset (Fin r),
          D R * ((inducedIndepNum G (partUnion U R) : ℝ) / (Fintype.card V : ℝ)) ≤
        ((Fintype.card V : ℝ) + (m : ℝ)) * ∑ R : Finset (Fin r),
          D R * ((inducedIndepNum H (partUnion U' R) : ℝ) /
            (Fintype.card (V ⊕ Fin m) : ℝ)) := by
      have hL :
          (Fintype.card V : ℝ) * ∑ R : Finset (Fin r),
            D R * ((inducedIndepNum G (partUnion U R) : ℝ) / (Fintype.card V : ℝ)) =
          ∑ R : Finset (Fin r), D R * (inducedIndepNum G (partUnion U R) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun R _ ↦ ?_
        rw [mul_left_comm, mul_div_cancel₀ _ hVpos.ne']
      have hHpos : (0 : ℝ) < (Fintype.card (V ⊕ Fin m) : ℝ) := by positivity
      have hR :
          ((Fintype.card V : ℝ) + (m : ℝ)) * ∑ R : Finset (Fin r),
            D R * ((inducedIndepNum H (partUnion U' R) : ℝ) /
              (Fintype.card (V ⊕ Fin m) : ℝ)) =
          ∑ R : Finset (Fin r), D R * (inducedIndepNum H (partUnion U' R) : ℝ) := by
        rw [← hcardH, Finset.mul_sum]
        refine Finset.sum_congr rfl fun R _ ↦ ?_
        rw [mul_left_comm, mul_div_cancel₀ _ hHpos.ne']
      rw [hL, hR]
      refine Finset.sum_le_sum fun R _ ↦ mul_le_mul_of_nonneg_left ?_ (hD.nonneg R)
      exact_mod_cast hind_le R
    have hle_H := le_alphaStar H hD U' hpart'
    have hHm : ((Fintype.card V : ℝ) + (m : ℝ)) *
        ∑ R : Finset (Fin r), D R * ((inducedIndepNum H (partUnion U' R) : ℝ) /
          (Fintype.card (V ⊕ Fin m) : ℝ)) ≤
        ((Fintype.card V : ℝ) + (m : ℝ)) * alphaStar H :=
      mul_le_mul_of_nonneg_left hle_H (by positivity)
    have hmul_le :
        (Fintype.card V : ℝ) * ∑ R : Finset (Fin r),
          D R * ((inducedIndepNum G (partUnion U R) : ℝ) / (Fintype.card V : ℝ)) ≤
        ((Fintype.card V : ℝ) + (m : ℝ)) * alphaStar H :=
      hsum_le.trans hHm
    rw [le_div_iff₀ hVpos, mul_comm]
    exact hmul_le
  calc
    (Fintype.card V : ℝ) * alphaStar G
        ≤ (Fintype.card V : ℝ) *
            (((Fintype.card V : ℝ) + (m : ℝ)) * alphaStar H / (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_left halpha_le hVpos.le
    _ = ((Fintype.card V : ℝ) + (m : ℝ)) * alphaStar H := mul_div_cancel₀ _ hVpos.ne'

/-- Padding `G` with `m` isolated vertices reduces `alphaStar` by at most `m / |V|`. -/
theorem alphaStar_le_alphaStar_sum_bot {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (m : ℕ) :
    alphaStar G ≤
      alphaStar (G ⊕g (⊥ : SimpleGraph (Fin m))) + (m : ℝ) / (Fintype.card V : ℝ) := by
  have hmul := card_mul_alphaStar_le_sum_bot G m
  have h1 : (m : ℝ) * alphaStar (G ⊕g (⊥ : SimpleGraph (Fin m))) ≤ (m : ℝ) :=
    mul_le_of_le_one_right (Nat.cast_nonneg m) (alphaStar_le_one _)
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hsub : (alphaStar G - alphaStar (G ⊕g (⊥ : SimpleGraph (Fin m)))) *
      (Fintype.card V : ℝ) ≤ (m : ℝ) := by
    linarith
  have hdiv : alphaStar G - alphaStar (G ⊕g (⊥ : SimpleGraph (Fin m))) ≤
      (m : ℝ) / (Fintype.card V : ℝ) :=
    (le_div_iff₀ hVpos).mpr hsub
  linarith

end IsolatedVertexPadding

section Implication

/-- `pIntersecting t` converges downward to `⨅ t, pIntersecting t` as `t → ∞`. -/
theorem tendsto_pIntersecting_iInf :
    Filter.Tendsto pIntersecting Filter.atTop (nhds (⨅ t, pIntersecting t)) :=
  tendsto_atTop_ciInf antitone_pIntersecting
    ⟨0, fun _ ⟨t, ht⟩ ↦ ht ▸ pIntersecting_nonneg t⟩

/-- **Subsection 2.4 Implication (`main.tex:412–428`)**: `RandomIndSetConjecture` implies
`KneserHatConjecture`. -/
theorem randomIndSetConjecture_imp_kneserHatConjecture :
    RandomIndSetConjecture → KneserHatConjecture := by
  intro hconj
  rw [randomIndSetConjecture_iff] at hconj
  rw [kneserHatConjecture_iff]
  set α : ℝ := ⨅ t, pIntersecting t
  have hbdd : BddBelow (Set.range pIntersecting) :=
    ⟨0, fun _ ⟨t, ht⟩ ↦ ht ▸ pIntersecting_nonneg t⟩
  have hα_nonneg : 0 ≤ α := le_ciInf fun t ↦ pIntersecting_nonneg t
  by_cases hα0 : α = 0
  · exact hα0 ▸ tendsto_pIntersecting_iInf
  have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg (Ne.symm hα0)
  have hα_le_p2 : α ≤ pIntersecting 2 := ciInf_le hbdd 2
  have hα_lt_half : α < 1 / 2 :=
    lt_of_le_of_lt (hα_le_p2.trans pIntersecting_two_le_three_eighths) (by norm_num)
  have hε_pos : 0 < epsStar α := hconj α hα_pos hα_lt_half
  have hev_t : ∀ᶠ s in Filter.atTop, pIntersecting s < α + epsStar α :=
    tendsto_pIntersecting_iInf.eventually (gt_mem_nhds (lt_add_of_pos_right α hε_pos))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_t
  let t : ℕ := max N 2
  have ht1 : 1 ≤ t := by omega
  have hpt_lt : pIntersecting t < α + epsStar α := hN t (le_max_left N 2)
  have hα_le_pt : α ≤ pIntersecting t := ciInf_le hbdd t
  have h1α_pos : 0 < 1 - α := by linarith
  let G (n : ℕ) : SimpleGraph (Fin t → Fin n → Bool) :=
    SimpleGraph.boxPower t (simpleKneserCube n)
  let m : ℕ → ℕ := fun n ↦
    Nat.ceil ((max 0 (α - barAlpha (G n)) / (1 - α)) *
      (Fintype.card (Fin t → Fin n → Bool) : ℝ))
  have hstep : ∀ n : ℕ, 1 ≤ n →
      pIntersectingFin (t + 1) n ≤
        pIntersectingFin t n - epsStar α + (t : ℝ) / (2 ^ n : ℝ) +
          2 * ((pIntersecting t - pIntersectingFin t n) / (1 - α) + 1 / (2 ^ n : ℝ)) := by
    intro n hn
    let V := Fin t → Fin n → Bool
    let H := G n ⊕g (⊥ : SimpleGraph (Fin (m n)))
    have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
    have hHpos : (0 : ℝ) < (Fintype.card V : ℝ) + (m n : ℝ) := by positivity
    have hceil_ge :
        (max 0 (α - barAlpha (G n)) / (1 - α)) * (Fintype.card V : ℝ) ≤ (m n : ℝ) :=
      Nat.le_ceil _
    have hα_sub_le : (α - barAlpha (G n)) * (Fintype.card V : ℝ) ≤ (1 - α) * (m n : ℝ) := by
      have h1 : ((α - barAlpha (G n)) / (1 - α)) * (Fintype.card V : ℝ) ≤
          (max 0 (α - barAlpha (G n)) / (1 - α)) * (Fintype.card V : ℝ) := by
        gcongr
        exact le_max_right _ _
      have h2 := h1.trans hceil_ge
      have h3 := mul_le_mul_of_nonneg_left h2 h1α_pos.le
      have h4 : (1 - α) * (((α - barAlpha (G n)) / (1 - α)) * (Fintype.card V : ℝ)) =
          (α - barAlpha (G n)) * (Fintype.card V : ℝ) := by
        field_simp [h1α_pos.ne']
      linarith
    have hα_le_H : α ≤ barAlpha H := by
      rw [barAlpha_sum_bot, le_div_iff₀ hHpos]
      linarith
    have heps := epsStar_le_barAlpha_sub_alphaStar H hα_le_H
    have hbar_H_le : barAlpha H ≤ barAlpha (G n) + (m n : ℝ) / (Fintype.card V : ℝ) := by
      rw [barAlpha_sum_bot]
      have hnum_nn : 0 ≤ (Fintype.card V : ℝ) * barAlpha (G n) + (m n : ℝ) :=
        add_nonneg (mul_nonneg hVpos.le (barAlpha_nonneg _)) (Nat.cast_nonneg _)
      have hdiv : ((Fintype.card V : ℝ) * barAlpha (G n) + (m n : ℝ)) /
          ((Fintype.card V : ℝ) + (m n : ℝ)) ≤
          ((Fintype.card V : ℝ) * barAlpha (G n) + (m n : ℝ)) / (Fintype.card V : ℝ) :=
        div_le_div_of_nonneg_left hnum_nn hVpos (by linarith [Nat.cast_nonneg (α := ℝ) (m n)])
      refine hdiv.trans_eq ?_
      rw [add_div, mul_div_cancel_left₀ _ hVpos.ne']
    have hstar_le := alphaStar_le_alphaStar_sum_bot (G n) (m n)
    have hp1_le := pIntersectingFin_succ_le_alphaStar_simpleKneserCube ht1 hn
    have hbar_G_le := barAlpha_simpleKneserCube_boxPower_le (n := n) ht1
    have hceil_lt : (m n : ℝ) <
        (max 0 (α - barAlpha (G n)) / (1 - α)) * (Fintype.card V : ℝ) + 1 := by
      refine Nat.ceil_lt_add_one ?_
      exact mul_nonneg (div_nonneg (le_max_left _ _) h1α_pos.le) hVpos.le
    have hm_div_le :
        (m n : ℝ) / (Fintype.card V : ℝ) ≤
          (pIntersecting t - pIntersectingFin t n) / (1 - α) + 1 / (2 ^ n : ℝ) := by
      have hm1 : (m n : ℝ) / (Fintype.card V : ℝ) ≤
          ((max 0 (α - barAlpha (G n)) / (1 - α)) * (Fintype.card V : ℝ) + 1) /
            (Fintype.card V : ℝ) := by
        gcongr
      have hm2 :
          ((max 0 (α - barAlpha (G n)) / (1 - α)) * (Fintype.card V : ℝ) + 1) /
            (Fintype.card V : ℝ) =
            max 0 (α - barAlpha (G n)) / (1 - α) + 1 / (Fintype.card V : ℝ) := by
        rw [add_div, mul_div_cancel_right₀ _ hVpos.ne']
      have hmax_le : max 0 (α - barAlpha (G n)) ≤ pIntersecting t - pIntersectingFin t n := by
        refine max_le (sub_nonneg.mpr (pIntersectingFin_le_pIntersecting t n)) ?_
        have hbar_ge := pIntersectingFin_le_barAlpha_simpleKneserCube_boxPower (n := n) ht1
        linarith [hα_le_pt, hbar_ge]
      have hcard_ge : (2 ^ n : ℝ) ≤ (Fintype.card V : ℝ) := by
        have hcardV : Fintype.card V = (2 ^ n) ^ t := by
          simp [V, Fintype.card_bool, Fintype.card_fin]
        rw [hcardV]
        exact_mod_cast Nat.le_self_pow (by omega : t ≠ 0) (2 ^ n)
      have hinv_le : 1 / (Fintype.card V : ℝ) ≤ 1 / (2 ^ n : ℝ) :=
        one_div_le_one_div_of_le (by positivity) hcard_ge
      have hm3 : max 0 (α - barAlpha (G n)) / (1 - α) ≤
          (pIntersecting t - pIntersectingFin t n) / (1 - α) := by
        gcongr
      linarith
    have hcomb : pIntersectingFin (t + 1) n ≤
        pIntersectingFin t n - epsStar α + (t : ℝ) / (2 ^ n : ℝ) +
          2 * ((m n : ℝ) / (Fintype.card V : ℝ)) := by
      linarith [hp1_le, hstar_le, heps, hbar_H_le, hbar_G_le]
    linarith [hcomb, hm_div_le]
  have hinv2_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 ^ n : ℝ)) Filter.atTop (nhds 0) := by
    have hbase : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hfun : (fun n : ℕ ↦ (1 : ℝ) / (2 ^ n : ℝ)) = fun n ↦ ((2 : ℝ)⁻¹) ^ n := by
      funext n; rw [one_div, inv_pow]
    rwa [hfun]
  have ht2_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ (t : ℝ) / (2 ^ n : ℝ)) Filter.atTop (nhds 0) := by
    have hfun : (fun n : ℕ ↦ (t : ℝ) / (2 ^ n : ℝ)) =
        fun n ↦ (t : ℝ) * ((1 : ℝ) / (2 ^ n : ℝ)) := by
      funext n; rw [div_eq_mul_one_div]
    rw [hfun]
    have h0 : (t : ℝ) * 0 = 0 := mul_zero _
    rw [← h0]
    exact hinv2_tendsto.const_mul (t : ℝ)
  have hdiff_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ (pIntersecting t - pIntersectingFin t n) / (1 - α))
        Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun n : ℕ ↦ pIntersecting t - pIntersectingFin t n)
        Filter.atTop (nhds (pIntersecting t - pIntersecting t)) :=
      tendsto_const_nhds.sub (tendsto_pIntersectingFin t)
    have h0 : (pIntersecting t - pIntersecting t) / (1 - α) = 0 := by rw [sub_self, zero_div]
    rw [← h0]
    exact hsub.div_const (1 - α)
  have hrhs_tendsto :
      Filter.Tendsto (fun n : ℕ ↦
        pIntersectingFin t n - epsStar α + (t : ℝ) / (2 ^ n : ℝ) +
          2 * ((pIntersecting t - pIntersectingFin t n) / (1 - α) + 1 / (2 ^ n : ℝ)))
        Filter.atTop (nhds (pIntersecting t - epsStar α)) := by
    have hlim :
        pIntersecting t - epsStar α + 0 + 2 * (0 + 0) = pIntersecting t - epsStar α := by
      ring
    rw [← hlim]
    exact (((tendsto_pIntersectingFin t).sub tendsto_const_nhds).add ht2_tendsto).add
      ((hdiff_tendsto.add hinv2_tendsto).const_mul 2)
  have hle_lim : pIntersecting (t + 1) ≤ pIntersecting t - epsStar α :=
    le_of_tendsto_of_tendsto (tendsto_pIntersectingFin (t + 1)) hrhs_tendsto
      (eventually_atTop.mpr ⟨1, hstep⟩)
  have hα_le_next : α ≤ pIntersecting (t + 1) := ciInf_le hbdd (t + 1)
  linarith

/-- `RandomIndSetConjecture` implies `Kneser2Conjecture` (`Conjecture \ref{Kneser2}`). -/
theorem randomIndSetConjecture_imp_kneser2Conjecture :
    RandomIndSetConjecture → Kneser2Conjecture :=
  fun h ↦ kneserHatConjecture_iff_kneser2Conjecture.mp
    (randomIndSetConjecture_imp_kneserHatConjecture h)

/-- `RandomIndSetConjecture` implies `LevineHatConjecture` (`Conjecture \ref{Main}`). -/
theorem randomIndSetConjecture_imp_levineHatConjecture :
    RandomIndSetConjecture → LevineHatConjecture :=
  fun h ↦ kneserHatConjecture_imp_levineHatConjecture
    (randomIndSetConjecture_imp_kneserHatConjecture h)

end Implication

end Papers.arxiv_2208_06858
