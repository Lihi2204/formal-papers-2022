module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Aldous, Alice Contat, Nicolas Curien,
   Olivier Hénard, "Parking on the infinite binary tree", arXiv:2205.15932,
   https://arxiv.org/abs/2205.15932, DOI: https://doi.org/10.1007/s00440-023-01189-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import Papers.arxiv_2205_15932.PhaseTransition
public import Papers.arxiv_2205_15932.WhiteClusterIso

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Galton–Watson Law of the Conditioned Root White Void Cluster

Establishes measurability of the ordered Ulam–Harris white-tree configuration `whiteTreeCfg ω`
and proves the exact finite-horizon, generation-size, finite-tree, and infinite-ray equivalence
between `whiteTreeCfg ω` under `(parkingMeasure μ)[| {ω | IsVoid ω []}]` and the
Bienaymé–Galton–Watson tree measure `ProbabilityTheory.gwTreeMeasure (whiteClusterOffspring μ)`.

## Main declarations

* `Papers.arxiv_2205_15932.measurableSet_isVoid`, `measurable_whiteTreeCfg`,
  `condWhiteLaw_ball_eq`: measurability and exact finite-horizon law equivalence on depth-`n`
  ordered balls `ulamHarrisBallFinset`.
* `Papers.arxiv_2205_15932.condWhiteLaw_map_ulamHarrisGenSize`,
  `condWhiteLaw_real_ulamHarrisAliveSet_eq`, `condWhiteLaw_real_hasInfiniteUlamHarrisRay`:
  exact generation-size law, finite-tree `gwTreeWeight` formula, and infinite-ray survival
  probability equality with `gwSurvivalProb (whiteClusterOffspring μ)`.

## Source correspondence

`ParkingBinary.tex` (`arXiv:2205.15932`): Section 1 (white
void clusters and Galton–Watson representation, lines 273–276) and Section `\label{sec:proba}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_15932

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

private abbrev Cfg := List Bool → ℕ

/-! ### 1. Measurability and Root Conditional Independence -/

private def voidSet : Set Cfg := {ω | IsVoid ω []}
private def zeroFluxSet : Set Cfg := {ω | parkingVisits ω [] ≤ 1}

/-- Measurability of the event `{ω | IsVoid ω v}`. -/
theorem measurableSet_isVoid (v : List Bool) :
    MeasurableSet {ω : List Bool → ℕ | IsVoid ω v} := by
  have heq : {ω : Cfg | IsVoid ω v} = (fun ω : Cfg ↦ parkingVisits ω v) ⁻¹' {(0 : ℕ∞)} := by
    ext ω; simp [isVoid_def]
  rw [heq]
  exact measurable_parkingVisits v (MeasurableSet.of_discrete (s := {(0 : ℕ∞)}))

private lemma measurableSet_voidSet : MeasurableSet voidSet := measurableSet_isVoid []

private lemma measurableSet_zeroFluxSet : MeasurableSet zeroFluxSet :=
  measurable_parkingVisits [] (MeasurableSet.of_discrete (s := Iic (1 : ℕ∞)))

private lemma measurableSet_whiteUlamRel_eq_some (u : List ℕ) (v : List Bool) :
    MeasurableSet {ω : Cfg | whiteUlamRel ω u = some v} := by
  induction u generalizing v with
  | nil =>
    have heq : {ω : Cfg | whiteUlamRel ω [] = some v} = if v = [] then univ else ∅ := by
      ext ω; by_cases hv : v = [] <;> simp [hv, eq_comm]
    rw [heq]; by_cases hv : v = [] <;> simp [hv]
  | cons i u ih =>
    cases v with
    | nil =>
      rcases i with _ | _ | k
      · have heq : {ω : Cfg | whiteUlamRel ω (0 :: u) = some []} = ∅ :=
          eq_empty_of_forall_notMem fun ω (h : whiteUlamRel ω (0 :: u) = some []) ↦ by
            by_cases hf : IsVoid ω [false]
            · rw [whiteUlamRel_zero_of_false u hf] at h; simp at h
            · by_cases ht : IsVoid ω [true]
              · rw [whiteUlamRel_zero_of_not_false u hf ht] at h; simp at h
              · rw [whiteUlamRel_zero_of_neither u hf ht] at h; simp at h
        rw [heq]; exact .empty
      · have heq : {ω : Cfg | whiteUlamRel ω (1 :: u) = some []} = ∅ :=
          eq_empty_of_forall_notMem fun ω (h : whiteUlamRel ω (1 :: u) = some []) ↦ by
            by_cases hft : IsVoid ω [false] ∧ IsVoid ω [true]
            · rw [whiteUlamRel_one_of_both u hft.1 hft.2] at h; simp at h
            · rw [whiteUlamRel_one_of_not u hft] at h; simp at h
        rw [heq]; exact .empty
      · simp only [whiteUlamRel_add_two, reduceCtorEq, Set.ofPred_false, MeasurableSet.empty]
    | cons b v' =>
      rcases i with _ | _ | k
      · cases b with
        | false =>
          have heq : {ω : Cfg | whiteUlamRel ω (0 :: u) = some (false :: v')} =
              {ω | IsVoid ω [false]} ∩
                binShift [false] ⁻¹' {η | whiteUlamRel η u = some v'} := by
            ext ω; simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_preimage]
            by_cases hf : IsVoid ω [false]
            · rw [whiteUlamRel_zero_of_false u hf]; simp [hf]
            · by_cases ht : IsVoid ω [true]
              · rw [whiteUlamRel_zero_of_not_false u hf ht]; simp [hf]
              · rw [whiteUlamRel_zero_of_neither u hf ht]; simp [hf]
          rw [heq]
          exact (measurableSet_isVoid [false]).inter ((measurable_binShift [false]) (ih v'))
        | true =>
          have heq : {ω : Cfg | whiteUlamRel ω (0 :: u) = some (true :: v')} =
              {ω | IsVoid ω [false]}ᶜ ∩ {ω | IsVoid ω [true]} ∩
                binShift [true] ⁻¹' {η | whiteUlamRel η u = some v'} := by
            ext ω
            simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_preimage]
            by_cases hf : IsVoid ω [false]
            · rw [whiteUlamRel_zero_of_false u hf]; simp [hf]
            · by_cases ht : IsVoid ω [true]
              · rw [whiteUlamRel_zero_of_not_false u hf ht]; simp [hf, ht]
              · rw [whiteUlamRel_zero_of_neither u hf ht]; simp [ht]
          rw [heq]
          exact (((measurableSet_isVoid [false]).compl).inter (measurableSet_isVoid [true])).inter
            ((measurable_binShift [true]) (ih v'))
      · cases b with
        | false =>
          have heq : {ω : Cfg | whiteUlamRel ω (1 :: u) = some (false :: v')} = ∅ :=
            eq_empty_of_forall_notMem fun ω
                (h : whiteUlamRel ω (1 :: u) = some (false :: v')) ↦ by
              by_cases hft : IsVoid ω [false] ∧ IsVoid ω [true]
              · rw [whiteUlamRel_one_of_both u hft.1 hft.2] at h; simp at h
              · rw [whiteUlamRel_one_of_not u hft] at h; simp at h
          rw [heq]; exact .empty
        | true =>
          have heq : {ω : Cfg | whiteUlamRel ω (1 :: u) = some (true :: v')} =
              {ω | IsVoid ω [false]} ∩ {ω | IsVoid ω [true]} ∩
                binShift [true] ⁻¹' {η | whiteUlamRel η u = some v'} := by
            ext ω; simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_preimage]
            by_cases hft : IsVoid ω [false] ∧ IsVoid ω [true]
            · rw [whiteUlamRel_one_of_both u hft.1 hft.2]; simp [hft.1, hft.2]
            · rw [whiteUlamRel_one_of_not u hft]
              refine iff_of_false (by simp) ?_
              rintro ⟨⟨hf, ht⟩, _⟩
              exact hft ⟨hf, ht⟩
          rw [heq]
          exact ((measurableSet_isVoid [false]).inter (measurableSet_isVoid [true])).inter
            ((measurable_binShift [true]) (ih v'))
      · simp only [whiteUlamRel_add_two, reduceCtorEq, Set.ofPred_false, MeasurableSet.empty]

private lemma measurableSet_whiteUlamRel_eq_none (u : List ℕ) :
    MeasurableSet {ω : Cfg | whiteUlamRel ω u = none} := by
  have heq : {ω : Cfg | whiteUlamRel ω u = none} =
      (⋃ v : List Bool, {ω : Cfg | whiteUlamRel ω u = some v})ᶜ := by
    ext ω; simp [Option.eq_none_iff_forall_ne_some]
  rw [heq]
  exact (MeasurableSet.iUnion fun v ↦ measurableSet_whiteUlamRel_eq_some u v).compl

private lemma measurable_voidChildrenCount : Measurable voidChildrenCount := by
  classical
  have heq : voidChildrenCount = fun η : Cfg ↦
      (if IsVoid η [false] then 1 else 0) + (if IsVoid η [true] then 1 else 0) := by
    ext η
    by_cases hf : IsVoid η [false] <;> by_cases ht : IsVoid η [true] <;>
      simp only [hf, ht, ↓reduceIte]
    · exact voidChildrenCount_eq_two hf ht
    · exact voidChildrenCount_eq_one_false hf ht
    · exact voidChildrenCount_eq_one_true hf ht
    · exact voidChildrenCount_eq_zero hf ht
  rw [heq]
  exact Measurable.add
    (Measurable.ite (measurableSet_isVoid [false]) measurable_const measurable_const)
    (Measurable.ite (measurableSet_isVoid [true]) measurable_const measurable_const)

/-- Measurability of `whiteTreeCfg : (List Bool → ℕ) → (List ℕ → ℕ)` with respect to the product
`σ`-algebras. -/
theorem measurable_whiteTreeCfg : Measurable whiteTreeCfg := by
  refine measurable_pi_iff.mpr fun u ↦ measurable_to_countable' fun k ↦ ?_
  have heq : (fun ω : Cfg ↦ whiteTreeCfg ω u) ⁻¹' {k} =
      ({ω : Cfg | whiteUlamRel ω u = none} ∩ (if k = 0 then univ else ∅)) ∪
      ⋃ v : List Bool, ({ω : Cfg | whiteUlamRel ω u = some v} ∩
        binShift v ⁻¹' (voidChildrenCount ⁻¹' {k})) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, whiteTreeCfg_def, mem_union, mem_inter_iff,
      mem_iUnion, Set.mem_ofPred_eq]
    cases whiteUlamRel ω u with
    | none => by_cases hk : k = 0 <;> simp [hk, eq_comm]
    | some v => by_cases hk : k = 0 <;> simp [hk, eq_comm]
  rw [heq]
  have hm_const : MeasurableSet (if k = 0 then (univ : Set Cfg) else ∅) := by
    by_cases hk : k = 0 <;> simp [hk]
  exact ((measurableSet_whiteUlamRel_eq_none u).inter hm_const).union
    (.iUnion fun v ↦ (measurableSet_whiteUlamRel_eq_some u v).inter
      ((measurable_binShift v) (measurable_voidChildrenCount (measurableSet_singleton k))))

private lemma measurableSet_ulamHarrisAlive (u : List ℕ) :
    MeasurableSet {τ : List ℕ → ℕ | ProbabilityTheory.ulamHarrisAlive τ u = true} := by
  induction u with
  | nil => simp
  | cons i u ih =>
    have heq : {τ : List ℕ → ℕ | ProbabilityTheory.ulamHarrisAlive τ (i :: u) = true} =
        (fun τ : List ℕ → ℕ ↦ τ []) ⁻¹' Ioi i ∩
          ProbabilityTheory.ulamHarrisShift [i] ⁻¹'
            {τ | ProbabilityTheory.ulamHarrisAlive τ u = true} := by
      ext τ; simp [ProbabilityTheory.ulamHarrisAlive_cons]
    rw [heq]
    exact (measurable_pi_apply [] measurableSet_Ioi).inter
      (ProbabilityTheory.measurable_ulamHarrisShift [i] ih)

private lemma measurableSet_ulamHarrisBallFinset_eq (n : ℕ) (T : Finset (List ℕ)) :
    MeasurableSet {τ : List ℕ → ℕ | ProbabilityTheory.ulamHarrisBallFinset τ n = T} := by
  let A (u : List ℕ) : Set (List ℕ → ℕ) :=
    (if u.length ≤ n then univ else ∅) ∩
      {τ : List ℕ → ℕ | ProbabilityTheory.ulamHarrisAlive τ u = true}
  have hmA (u : List ℕ) : MeasurableSet (A u) := by
    have hm_len : MeasurableSet (if u.length ≤ n then (univ : Set (List ℕ → ℕ)) else ∅) := by
      by_cases h : u.length ≤ n <;> simp [h]
    exact hm_len.inter (measurableSet_ulamHarrisAlive u)
  have heq : {τ : List ℕ → ℕ | ProbabilityTheory.ulamHarrisBallFinset τ n = T} =
      ⋂ u : List ℕ, if u ∈ T then A u else (A u)ᶜ := by
    ext τ
    simp only [Set.mem_ofPred_eq, Finset.ext_iff, ProbabilityTheory.mem_ulamHarrisBallFinset,
      mem_iInter]
    refine forall_congr' fun u ↦ ?_
    by_cases hu : u ∈ T <;> by_cases hlen : u.length ≤ n <;> simp [A, hu, hlen]
  rw [heq]
  exact .iInter fun u ↦ by by_cases hu : u ∈ T <;> simp [hu, hmA u, (hmA u).compl]

private lemma measurableSet_ball_whiteTreeCfg (n : ℕ) (T : Finset (List ℕ)) :
    MeasurableSet {ω : Cfg | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg ω) n = T} :=
  measurable_whiteTreeCfg (measurableSet_ulamHarrisBallFinset_eq n T)

private lemma voidSet_eq : voidSet = {ω : Cfg | parkingVisits ω [] = ((0 : ℕ) : ℕ∞)} := by
  ext ω; simp [voidSet, isVoid_def]

private lemma voidSet_ne_zero (μ : Measure ℕ) (hp0 : 0 < voidProb μ) :
    parkingMeasure μ voidSet ≠ 0 := fun h0 ↦ by
  rw [voidProb_def, visitProb_def, measureReal_def, ← voidSet_eq, h0, ENNReal.toReal_zero] at hp0
  exact lt_irrefl _ hp0

private lemma voidSet_subset_zeroFluxSet : voidSet ⊆ zeroFluxSet := fun ω hω ↦ by
  rw [voidSet_eq, Set.mem_ofPred_eq] at hω
  rw [zeroFluxSet, Set.mem_ofPred_eq, hω]
  exact zero_le_one

private lemma zeroFluxSet_ne_zero (μ : Measure ℕ) (hp0 : 0 < voidProb μ) :
    parkingMeasure μ zeroFluxSet ≠ 0 := fun h0 ↦
  voidSet_ne_zero μ hp0 (measure_mono_null voidSet_subset_zeroFluxSet h0)

private abbrev binPair (ω : Cfg) : Cfg × Cfg := (binShift [false] ω, binShift [true] ω)

private lemma measurable_binPair : Measurable binPair :=
  (measurable_binShift [false]).prodMk (measurable_binShift [true])

private lemma cond_voidSet_map_pair (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hp0 : 0 < voidProb μ) :
    ((parkingMeasure μ)[| voidSet]).map binPair =
      ((parkingMeasure μ)[| zeroFluxSet]).prod ((parkingMeasure μ)[| zeroFluxSet]) := by
  let P := parkingMeasure μ
  let Φ : Cfg → ℕ × Cfg × Cfg := fun ω ↦ (ω [], binShift [false] ω, binShift [true] ω)
  have hmΦ : Measurable Φ := (measurable_pi_apply []).prodMk measurable_binPair
  have hP0_ne : P voidSet ≠ 0 := voidSet_ne_zero μ hp0
  have hS1_ne : P zeroFluxSet ≠ 0 := zeroFluxSet_ne_zero μ hp0
  have : IsProbabilityMeasure (P[| voidSet]) := cond_isProbabilityMeasure hP0_ne
  have : IsProbabilityMeasure (P[| zeroFluxSet]) := cond_isProbabilityMeasure hS1_ne
  have : IsProbabilityMeasure ((P[| voidSet]).map binPair) :=
    (Measure.isProbabilityMeasure_map_iff measurable_binPair.aemeasurable).mpr inferInstance
  have hvoid_eq : voidSet = Φ ⁻¹' ({0} ×ˢ (zeroFluxSet ×ˢ zeroFluxSet)) := by
    ext ω
    simp only [voidSet, isVoid_def, Set.mem_ofPred_eq, mem_preimage, mem_prod, mem_singleton_iff,
      zeroFluxSet, Φ, parkingVisits_eq ω [], List.nil_append, parkingFlux_def,
      parkingVisits_binShift, List.append_nil, add_eq_zero, Nat.cast_eq_zero,
      tsub_eq_zero_iff_le]
    tauto
  have hV_prod : P voidSet = μ {0} * (P zeroFluxSet * P zeroFluxSet) := by
    rw [hvoid_eq, ← Measure.map_apply hmΦ ((measurableSet_singleton 0).prod
        (measurableSet_zeroFluxSet.prod measurableSet_zeroFluxSet)),
      parkingMeasure_map_root_left_right, Measure.prod_prod, Measure.prod_prod]
  have hμ0_ne : μ {0} ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hV_prod; exact hP0_ne hV_prod
  have hμ0_top : μ {0} ≠ ∞ := measure_ne_top _ _
  have hS1_top : P zeroFluxSet ≠ ∞ := measure_ne_top _ _
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply measurable_binPair (hs.prod ht), cond_apply measurableSet_voidSet,
    cond_apply measurableSet_zeroFluxSet, cond_apply measurableSet_zeroFluxSet]
  have hinter : voidSet ∩ binPair ⁻¹' (s ×ˢ t) =
      Φ ⁻¹' ({0} ×ˢ ((zeroFluxSet ∩ s) ×ˢ (zeroFluxSet ∩ t))) := by
    ext ω; rw [hvoid_eq]; simp [Φ, binPair]; tauto
  rw [hinter, ← Measure.map_apply hmΦ ((measurableSet_singleton 0).prod
      ((measurableSet_zeroFluxSet.inter hs).prod (measurableSet_zeroFluxSet.inter ht))),
    parkingMeasure_map_root_left_right, Measure.prod_prod, Measure.prod_prod, hV_prod,
    ENNReal.mul_inv (Or.inl hμ0_ne) (Or.inl hμ0_top),
    ENNReal.mul_inv (Or.inl hS1_ne) (Or.inl hS1_top)]
  have hre : (μ {0})⁻¹ * ((P zeroFluxSet)⁻¹ * (P zeroFluxSet)⁻¹) *
        (μ {0} * (P (zeroFluxSet ∩ s) * P (zeroFluxSet ∩ t))) =
      ((μ {0})⁻¹ * μ {0}) *
        ((P zeroFluxSet)⁻¹ * P (zeroFluxSet ∩ s) *
          ((P zeroFluxSet)⁻¹ * P (zeroFluxSet ∩ t))) := by ring
  rw [hre, ENNReal.inv_mul_cancel hμ0_ne hμ0_top, one_mul]

private lemma treeBranch_congr {k₁ k₂ : ℕ} {F₁ : Fin k₁ → Finset (List ℕ)}
    {F₂ : Fin k₂ → Finset (List ℕ)} (hk : k₁ = k₂)
    (hF : ∀ i : Fin k₂, F₁ ⟨i.1, hk.symm ▸ i.2⟩ = F₂ i) :
    ProbabilityTheory.treeBranch k₁ F₁ = ProbabilityTheory.treeBranch k₂ F₂ := by
  subst hk
  exact congrArg (ProbabilityTheory.treeBranch k₁) (funext fun i ↦ hF i)

private lemma ulamHarrisBallFinset_succ_eq_treeBranch (τ : List ℕ → ℕ) (n : ℕ) :
    ProbabilityTheory.ulamHarrisBallFinset τ (n + 1) =
      ProbabilityTheory.treeBranch (τ []) fun i : Fin (τ []) ↦
        ProbabilityTheory.ulamHarrisBallFinset
          (ProbabilityTheory.ulamHarrisShift [(i : ℕ)] τ) n := by
  ext w
  cases w with
  | nil => simp [ProbabilityTheory.treeBranch_def]
  | cons j u =>
    simp only [ProbabilityTheory.mem_ulamHarrisBallFinset, List.length_cons,
      Nat.add_le_add_iff_right, ProbabilityTheory.ulamHarrisAlive_cons, Bool.and_eq_true,
      decide_eq_true_eq, ProbabilityTheory.cons_mem_treeBranch_iff]
    exact ⟨fun ⟨hlen, hj, hal⟩ ↦ ⟨hj, hlen, hal⟩, fun ⟨hj, hlen, hal⟩ ↦ ⟨hlen, hj, hal⟩⟩

private lemma treeBranch_treeSubtree_eq {T : Finset (List ℕ)}
    (hT : ProbabilityTheory.IsRootedOrderedTree T) :
    T = ProbabilityTheory.treeBranch (ProbabilityTheory.treeOffspringCount T []) fun
        i : Fin (ProbabilityTheory.treeOffspringCount T []) ↦
      ProbabilityTheory.treeSubtree T [(i : ℕ)] := by
  ext w
  cases w with
  | nil => simp [ProbabilityTheory.treeBranch_def, hT.1]
  | cons j u =>
    rw [ProbabilityTheory.cons_mem_treeBranch_iff]
    refine ⟨fun hw ↦ ?_, fun ⟨hj, hu⟩ ↦ ?_⟩
    · have hchild : ([] ++ [j]) ∈ T := hT.2.1 ⟨u, rfl⟩ hw
      have hj : j < ProbabilityTheory.treeOffspringCount T [] :=
        hT.snoc_mem_iff_lt_treeOffspringCount.mp hchild
      exact ⟨hj, (ProbabilityTheory.mem_treeSubtree_iff hchild u).mpr hw⟩
    · have hchild : [j] ∈ T := by
        simpa using hT.snoc_mem_iff_lt_treeOffspringCount.mpr hj
      exact (ProbabilityTheory.mem_treeSubtree_iff hchild u).mp hu

private lemma cond_zeroFluxSet_parts (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hp0 : 0 < voidProb μ) :
    let P := parkingMeasure μ
    let s := voidProb μ + zeroFluxClusterProb μ
    P zeroFluxSet = ENNReal.ofReal s ∧
      P voidSet / P zeroFluxSet = ENNReal.ofReal (voidProb μ / s) ∧
      P (zeroFluxSet \ voidSet) / P zeroFluxSet = ENNReal.ofReal (zeroFluxClusterProb μ / s) := by
  intro P s
  have hdisj : Disjoint voidSet {ω : Cfg | parkingVisits ω [] = ((1 : ℕ) : ℕ∞)} :=
    Set.disjoint_left.mpr fun ω h0 h1 ↦ by
      rw [voidSet_eq, Set.mem_ofPred_eq] at h0
      rw [Set.mem_ofPred_eq] at h1
      rw [h0] at h1; norm_cast at h1
  have hunion : zeroFluxSet = voidSet ∪ {ω : Cfg | parkingVisits ω [] = ((1 : ℕ) : ℕ∞)} := by
    ext ω; simp only [zeroFluxSet, voidSet, isVoid_def, Set.mem_ofPred_eq, mem_union,
      Nat.cast_one]
    cases parkingVisits ω [] with | top => simp | coe _ => norm_cast; omega
  have h0_real : P.real voidSet = voidProb μ := by
    rw [voidProb_def, visitProb_def, voidSet_eq]
  have h1_real : P.real {ω : Cfg | parkingVisits ω [] = ((1 : ℕ) : ℕ∞)} =
      zeroFluxClusterProb μ := by
    rw [zeroFluxClusterProb_def, visitProb_def]
  have hm1 : MeasurableSet {ω : Cfg | parkingVisits ω [] = ((1 : ℕ) : ℕ∞)} := by
    have heq : {ω : Cfg | parkingVisits ω [] = ((1 : ℕ) : ℕ∞)} =
        (fun ω : Cfg ↦ parkingVisits ω []) ⁻¹' {((1 : ℕ) : ℕ∞)} := rfl
    rw [heq]
    exact measurable_parkingVisits [] (MeasurableSet.of_discrete (s := {((1 : ℕ) : ℕ∞)}))
  have hS1_real : P.real zeroFluxSet = s := by
    rw [hunion, measureReal_union hdisj hm1 (measure_ne_top _ _) (measure_ne_top _ _),
      h0_real, h1_real]
  have hS1 : P zeroFluxSet = ENNReal.ofReal s := by rw [← hS1_real, ofReal_measureReal]
  have hV0 : P voidSet = ENNReal.ofReal (voidProb μ) := by
    rw [← h0_real, ofReal_measureReal]
  have hs_pos : 0 < s := by
    have hp1 : 0 ≤ zeroFluxClusterProb μ := by
      rw [zeroFluxClusterProb_def, visitProb_def]; exact measureReal_nonneg
    dsimp [s]; linarith
  have hdiff : zeroFluxSet \ voidSet = {ω : Cfg | parkingVisits ω [] = ((1 : ℕ) : ℕ∞)} := by
    ext ω; simp only [zeroFluxSet, voidSet, isVoid_def, Set.mem_ofPred_eq, Set.mem_sdiff,
      Nat.cast_one]
    cases parkingVisits ω [] with | top => simp | coe _ => norm_cast; omega
  have hV1 : P (zeroFluxSet \ voidSet) = ENNReal.ofReal (zeroFluxClusterProb μ) := by
    rw [hdiff, ← h1_real, ofReal_measureReal]
  refine ⟨hS1, ?_, ?_⟩
  · rw [hV0, hS1, ← ENNReal.ofReal_div_of_pos hs_pos]
  · rw [hV1, hS1, ← ENNReal.ofReal_div_of_pos hs_pos]

private lemma whiteClusterOffspring_real_weights (μ : Measure ℕ) (hp0 : 0 < voidProb μ) :
    let ξ := whiteClusterOffspring μ
    let q₀ := zeroFluxClusterProb μ / (voidProb μ + zeroFluxClusterProb μ)
    let q₁ := voidProb μ / (voidProb μ + zeroFluxClusterProb μ)
    0 ≤ q₀ ∧ 0 ≤ q₁ ∧ ξ {0} = ENNReal.ofReal (q₀ ^ 2) ∧
      ξ {1} = ENNReal.ofReal (2 * q₀ * q₁) ∧ ξ {2} = ENNReal.ofReal (q₁ ^ 2) ∧
      ∀ k : ℕ, 3 ≤ k → ξ {k} = 0 := by
  intro ξ q₀ q₁
  have hp1 : 0 ≤ zeroFluxClusterProb μ := by
    rw [zeroFluxClusterProb_def, visitProb_def]; exact measureReal_nonneg
  have hs_pos : 0 < voidProb μ + zeroFluxClusterProb μ := by linarith
  have hq0 : 0 ≤ q₀ := div_nonneg hp1 hs_pos.le
  have hq1 : 0 ≤ q₁ := div_nonneg hp0.le hs_pos.le
  have hw (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      ProbabilityTheory.binaryOffspringMeasure a b c {0} = ENNReal.ofReal a ∧
      ProbabilityTheory.binaryOffspringMeasure a b c {1} = ENNReal.ofReal b ∧
      ProbabilityTheory.binaryOffspringMeasure a b c {2} = ENNReal.ofReal c ∧
      ∀ k : ℕ, 3 ≤ k → ProbabilityTheory.binaryOffspringMeasure a b c {k} = 0 := by
    refine ⟨?_, ?_, ?_, fun k hk ↦ ?_⟩
    · simp [ProbabilityTheory.binaryOffspringMeasure_def]
    · simp [ProbabilityTheory.binaryOffspringMeasure_def]
    · simp [ProbabilityTheory.binaryOffspringMeasure_def]
    · simp [ProbabilityTheory.binaryOffspringMeasure_def, show k ≠ 0 by omega,
        show k ≠ 1 by omega, show k ≠ 2 by omega]
  have hp02 : (zeroFluxClusterProb μ) ^ 2 / (voidProb μ + zeroFluxClusterProb μ) ^ 2 = q₀ ^ 2 := by
    dsimp [q₀]; rw [div_pow]
  have hp12 : 2 * zeroFluxClusterProb μ * voidProb μ / (voidProb μ + zeroFluxClusterProb μ) ^ 2 =
      2 * q₀ * q₁ := by
    dsimp [q₀, q₁]; field_simp [hs_pos.ne']
  have hp22 : (voidProb μ) ^ 2 / (voidProb μ + zeroFluxClusterProb μ) ^ 2 = q₁ ^ 2 := by
    dsimp [q₁]; rw [div_pow]
  have hξ := hw
    ((zeroFluxClusterProb μ) ^ 2 / (voidProb μ + zeroFluxClusterProb μ) ^ 2)
    (2 * zeroFluxClusterProb μ * voidProb μ / (voidProb μ + zeroFluxClusterProb μ) ^ 2)
    ((voidProb μ) ^ 2 / (voidProb μ + zeroFluxClusterProb μ) ^ 2)
    (div_nonneg (sq_nonneg _) (sq_nonneg _))
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp1) hp0.le) (sq_nonneg _))
    (div_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [← whiteClusterOffspring_def, hp02, hp12, hp22] at hξ
  exact ⟨hq0, hq1, hξ⟩

private lemma gwTreeMeasure_map_root_zero_one (ξ : Measure ℕ) [IsProbabilityMeasure ξ] :
    (ProbabilityTheory.gwTreeMeasure ξ).map
        (fun τ : List ℕ → ℕ ↦ (τ [], ProbabilityTheory.ulamHarrisShift [0] τ,
          ProbabilityTheory.ulamHarrisShift [1] τ)) =
      ξ.prod ((ProbabilityTheory.gwTreeMeasure ξ).prod (ProbabilityTheory.gwTreeMeasure ξ)) := by
  let G := ProbabilityTheory.gwTreeMeasure ξ
  let proj : (ℕ → List ℕ → ℕ) → (List ℕ → ℕ) × (List ℕ → ℕ) := fun g ↦ (g 0, g 1)
  have hm_proj : Measurable proj := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hm_top : Measurable fun τ : List ℕ → ℕ ↦ (τ [], fun i : ℕ ↦
      ProbabilityTheory.ulamHarrisShift [i] τ) :=
    (measurable_pi_apply []).prodMk
      (measurable_pi_iff.mpr fun i ↦ ProbabilityTheory.measurable_ulamHarrisShift [i])
  have hpair : (Measure.infinitePi fun _ : ℕ ↦ G).map proj = G.prod G := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply hm_proj (hs.prod ht)]
    have hind := (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ G)
      (X := fun _ x ↦ x) (fun _ ↦ measurable_id)).indepFun (by decide : (0 : ℕ) ≠ 1)
    have hpre : proj ⁻¹' (s ×ˢ t) = (fun g : ℕ → List ℕ → ℕ ↦ g 0) ⁻¹' s ∩
        (fun g : ℕ → List ℕ → ℕ ↦ g 1) ⁻¹' t := rfl
    rw [hpre, ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind s t hs ht,
      ← Measure.map_apply (measurable_pi_apply 0) hs,
      ← Measure.map_apply (measurable_pi_apply 1) ht,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ G) 0).map_eq,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ G) 1).map_eq]
  rw [show (fun τ : List ℕ → ℕ ↦ (τ [], ProbabilityTheory.ulamHarrisShift [0] τ,
      ProbabilityTheory.ulamHarrisShift [1] τ)) = Prod.map id proj ∘
      fun τ ↦ (τ [], fun i : ℕ ↦ ProbabilityTheory.ulamHarrisShift [i] τ) from rfl,
    ← Measure.map_map (measurable_id.prodMap hm_proj) hm_top,
    ProbabilityTheory.gwTreeMeasure_map_root_shift ξ,
    ← Measure.map_prod_map _ _ measurable_id hm_proj, Measure.map_id, hpair]

private lemma treeBranch_two_inj {A₁ B₁ A₂ B₂ : Finset (List ℕ)}
    (heq : ProbabilityTheory.treeBranch 2 ![A₁, B₁] =
      ProbabilityTheory.treeBranch 2 ![A₂, B₂]) : A₁ = A₂ ∧ B₁ = B₂ := by
  have ext_mem (i : Fin 2) (F₁ F₂ : Fin 2 → Finset (List ℕ))
      (h : ProbabilityTheory.treeBranch 2 F₁ = ProbabilityTheory.treeBranch 2 F₂) :
      F₁ i = F₂ i := by
    ext w
    have hi : (i : ℕ) < 2 := i.isLt
    have hmem : (i : ℕ) :: w ∈ ProbabilityTheory.treeBranch 2 F₁ ↔
        (i : ℕ) :: w ∈ ProbabilityTheory.treeBranch 2 F₂ := by rw [h]
    simpa [ProbabilityTheory.cons_mem_treeBranch_iff, hi] using hmem
  exact ⟨ext_mem 0 ![A₁, B₁] ![A₂, B₂] heq, ext_mem 1 ![A₁, B₁] ![A₂, B₂] heq⟩

private lemma treeBranch_one_inj {A₁ A₂ : Finset (List ℕ)}
    (heq : ProbabilityTheory.treeBranch 1 ![A₁] = ProbabilityTheory.treeBranch 1 ![A₂]) :
    A₁ = A₂ := by
  ext w
  have hmem : (0 :: w) ∈ ProbabilityTheory.treeBranch 1 ![A₁] ↔
      (0 :: w) ∈ ProbabilityTheory.treeBranch 1 ![A₂] := by rw [heq]
  simpa [ProbabilityTheory.cons_mem_treeBranch_iff] using hmem

private lemma treeBranch_root_degree (k : ℕ) {F : Fin k → Finset (List ℕ)}
    (hF : ∀ i, ProbabilityTheory.IsRootedOrderedTree (F i)) :
    ProbabilityTheory.treeOffspringCount (ProbabilityTheory.treeBranch k F) [] = k := by
  have h : ProbabilityTheory.treeChildIndices (ProbabilityTheory.treeBranch k F) [] =
      Finset.range k := by
    ext j
    rw [ProbabilityTheory.mem_treeChildIndices_iff, List.nil_append,
      ProbabilityTheory.cons_mem_treeBranch_iff, Finset.mem_range]
    exact ⟨fun ⟨hj, _⟩ ↦ hj, fun hj ↦ ⟨hj, (hF ⟨j, hj⟩).1⟩⟩
  rw [ProbabilityTheory.treeOffspringCount_apply, h, Finset.card_range]

private lemma ulamHarrisBallFinset_isRootedOrderedTree (τ : List ℕ → ℕ) (n : ℕ) :
    ProbabilityTheory.IsRootedOrderedTree (ProbabilityTheory.ulamHarrisBallFinset τ n) := by
  refine ⟨by simp [ProbabilityTheory.ulamHarrisAlive_nil],
    fun u v huv hv ↦ ?_, fun u i j hj hij ↦ ?_⟩
  · rw [ProbabilityTheory.mem_ulamHarrisBallFinset] at hv ⊢
    exact ⟨huv.length_le.trans hv.1, ProbabilityTheory.ulamHarrisAlive_of_prefix huv hv.2⟩
  · rw [ProbabilityTheory.mem_ulamHarrisBallFinset] at hj ⊢
    rw [ProbabilityTheory.ulamHarrisAlive_snoc, Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
    exact ⟨by simpa using hj.1, hj.2.1, hij.trans hj.2.2⟩

private lemma ulamHarrisBallFinset_whiteTreeCfg_succ_two {ω : Cfg} (n : ℕ)
    (hf : IsVoid ω [false]) (ht : IsVoid ω [true]) :
    ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg ω) (n + 1) =
      ProbabilityTheory.treeBranch 2
        ![ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg (binShift [false] ω)) n,
          ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg (binShift [true] ω)) n] := by
  rw [ulamHarrisBallFinset_succ_eq_treeBranch, whiteTreeCfg_nil]
  refine treeBranch_congr (voidChildrenCount_eq_two hf ht) fun i ↦ ?_
  fin_cases i
  · exact congrArg (fun τ ↦ ProbabilityTheory.ulamHarrisBallFinset τ n)
      (ulamHarrisShift_zero_whiteTreeCfg_of_false hf)
  · exact congrArg (fun τ ↦ ProbabilityTheory.ulamHarrisBallFinset τ n)
      (ulamHarrisShift_one_whiteTreeCfg hf ht)

private lemma ulamHarrisBallFinset_whiteTreeCfg_succ_one_false {ω : Cfg} (n : ℕ)
    (hf : IsVoid ω [false]) (ht : ¬IsVoid ω [true]) :
    ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg ω) (n + 1) =
      ProbabilityTheory.treeBranch 1
        ![ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg (binShift [false] ω)) n] := by
  rw [ulamHarrisBallFinset_succ_eq_treeBranch, whiteTreeCfg_nil]
  refine treeBranch_congr (voidChildrenCount_eq_one_false hf ht) fun i ↦ ?_
  fin_cases i
  exact congrArg (fun τ ↦ ProbabilityTheory.ulamHarrisBallFinset τ n)
    (ulamHarrisShift_zero_whiteTreeCfg_of_false hf)

private lemma ulamHarrisBallFinset_whiteTreeCfg_succ_one_true {ω : Cfg} (n : ℕ)
    (hf : ¬IsVoid ω [false]) (ht : IsVoid ω [true]) :
    ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg ω) (n + 1) =
      ProbabilityTheory.treeBranch 1
        ![ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg (binShift [true] ω)) n] := by
  rw [ulamHarrisBallFinset_succ_eq_treeBranch, whiteTreeCfg_nil]
  refine treeBranch_congr (voidChildrenCount_eq_one_true hf ht) fun i ↦ ?_
  fin_cases i
  exact congrArg (fun τ ↦ ProbabilityTheory.ulamHarrisBallFinset τ n)
    (ulamHarrisShift_zero_whiteTreeCfg_of_not_false hf ht)

private lemma ulamHarrisBallFinset_whiteTreeCfg_succ_zero {ω : Cfg} (n : ℕ)
    (hf : ¬IsVoid ω [false]) (ht : ¬IsVoid ω [true]) :
    ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg ω) (n + 1) =
      ProbabilityTheory.treeBranch 0 Fin.elim0 := by
  rw [ulamHarrisBallFinset_succ_eq_treeBranch, whiteTreeCfg_nil]
  exact treeBranch_congr (voidChildrenCount_eq_zero hf ht) fun i ↦ Fin.elim0 i

private lemma cond_zeroFluxSet_compl_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hp0 : 0 < voidProb μ) :
    ((parkingMeasure μ)[| zeroFluxSet]) voidSetᶜ =
      ENNReal.ofReal (zeroFluxClusterProb μ / (voidProb μ + zeroFluxClusterProb μ)) := by
  obtain ⟨_, _, hq0_div⟩ := cond_zeroFluxSet_parts μ hp0
  rw [cond_apply measurableSet_zeroFluxSet]
  have hinter : zeroFluxSet ∩ voidSetᶜ = zeroFluxSet \ voidSet := rfl
  rw [hinter, mul_comm, ← div_eq_mul_inv]
  exact hq0_div

private lemma cond_zeroFluxSet_inter_ball (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hp0 : 0 < voidProb μ) (n : ℕ) (A : Finset (List ℕ)) :
    ((parkingMeasure μ)[| zeroFluxSet])
        (voidSet ∩ {η | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg η) n = A}) =
      ENNReal.ofReal (voidProb μ / (voidProb μ + zeroFluxClusterProb μ)) *
        ((parkingMeasure μ)[| voidSet])
          {η | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg η) n = A} := by
  have hP0_ne : parkingMeasure μ voidSet ≠ 0 := voidSet_ne_zero μ hp0
  obtain ⟨_, hq1_div, _⟩ := cond_zeroFluxSet_parts μ hp0
  rw [cond_apply measurableSet_zeroFluxSet, cond_apply measurableSet_voidSet, ← Set.inter_assoc,
    Set.inter_eq_right.mpr voidSet_subset_zeroFluxSet, ← hq1_div, div_eq_mul_inv]
  have hre : (parkingMeasure μ zeroFluxSet)⁻¹ *
        parkingMeasure μ (voidSet ∩
          {η | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg η) n = A}) =
      (parkingMeasure μ voidSet * (parkingMeasure μ voidSet)⁻¹) *
        ((parkingMeasure μ zeroFluxSet)⁻¹ *
          parkingMeasure μ (voidSet ∩
            {η | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg η) n = A})) := by
    rw [ENNReal.mul_inv_cancel hP0_ne (measure_ne_top _ _), one_mul]
  rw [hre]
  ring

/-! ### 2. Exact Finite-Horizon, Generation-Size, and Survival Bridge to `gwTreeMeasure` -/

private lemma isVoid_shift_iff (b : Bool) (ω : Cfg) : IsVoid ω [b] ↔ binShift [b] ω ∈ voidSet := by
  simp [voidSet, isVoid_def, parkingVisits_binShift]

private lemma treeBranch_ne_of_degree_ne {k : ℕ} (d : ℕ) {T : Finset (List ℕ)}
    (hk : ProbabilityTheory.treeOffspringCount T [] = k)
    {g : Fin d → Finset (List ℕ)} (hg : ∀ i, ProbabilityTheory.IsRootedOrderedTree (g i))
    (hkd : k ≠ d) : ProbabilityTheory.treeBranch d g ≠ T := fun h ↦ hkd <| by
  rw [← h, treeBranch_root_degree d hg] at hk
  exact hk.symm

private lemma condWhiteLaw_ball_succ_zero {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hp0 : 0 < voidProb μ) {n : ℕ} {T : Finset (List ℕ)}
    (hT : ProbabilityTheory.IsRootedOrderedTree T)
    (hk : ProbabilityTheory.treeOffspringCount T [] = 0) :
    ((parkingMeasure μ)[| voidSet])
        {ω | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg ω) (n + 1) = T} =
      (ProbabilityTheory.gwTreeMeasure (whiteClusterOffspring μ))
        {η | ProbabilityTheory.ulamHarrisBallFinset η (n + 1) = T} := by
  have : IsProbabilityMeasure (whiteClusterOffspring μ) :=
    isProbabilityMeasure_whiteClusterOffspring hp0
  obtain ⟨hq0_nn, _, hξ0, _, _, _⟩ := whiteClusterOffspring_real_weights μ hp0
  have hT0 : T = ProbabilityTheory.treeBranch 0 Fin.elim0 := by
    rw [treeBranch_treeSubtree_eq hT]
    exact treeBranch_congr hk fun i ↦ Fin.elim0 i
  have hev1 : {ω : Cfg | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg ω) (n + 1) = T} =
      binPair ⁻¹' (voidSetᶜ ×ˢ voidSetᶜ) := by
    ext ω
    rw [mem_preimage, mem_prod, mem_compl_iff, mem_compl_iff, ← isVoid_shift_iff false,
      ← isVoid_shift_iff true, Set.mem_ofPred_eq]
    by_cases hf : IsVoid ω [false] <;> by_cases ht : IsVoid ω [true]
    · rw [ulamHarrisBallFinset_whiteTreeCfg_succ_two n hf ht]
      simp only [hf, ht, not_true_eq_false, and_self, iff_false]
      exact treeBranch_ne_of_degree_ne 2 hk
        (fun i ↦ by fin_cases i <;> exact ulamHarrisBallFinset_isRootedOrderedTree _ n) (by decide)
    · rw [ulamHarrisBallFinset_whiteTreeCfg_succ_one_false n hf ht]
      simp only [hf, ht, not_true_eq_false, false_and, iff_false]
      exact treeBranch_ne_of_degree_ne 1 hk
        (fun i ↦ by fin_cases i; exact ulamHarrisBallFinset_isRootedOrderedTree _ n) (by decide)
    · rw [ulamHarrisBallFinset_whiteTreeCfg_succ_one_true n hf ht]
      simp only [hf, ht, not_true_eq_false, and_false, iff_false]
      exact treeBranch_ne_of_degree_ne 1 hk
        (fun i ↦ by fin_cases i; exact ulamHarrisBallFinset_isRootedOrderedTree _ n) (by decide)
    · rw [ulamHarrisBallFinset_whiteTreeCfg_succ_zero n hf ht, hT0]
      simp [hf, ht]
  have hev2 : {η : List ℕ → ℕ | ProbabilityTheory.ulamHarrisBallFinset η (n + 1) = T} =
      (fun η : List ℕ → ℕ ↦ η []) ⁻¹' {0} := by
    ext η; simp only [Set.mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    rw [ulamHarrisBallFinset_succ_eq_treeBranch, hT0]
    refine ⟨fun h ↦ ?_, fun h ↦ treeBranch_congr h fun i ↦ Fin.elim0 i⟩
    have hdeg := congrArg (ProbabilityTheory.treeOffspringCount · []) h
    have hB0 : ProbabilityTheory.treeOffspringCount (ProbabilityTheory.treeBranch 0 Fin.elim0) [] =
        0 := treeBranch_root_degree 0 fun i ↦ i.elim0
    rw [treeBranch_root_degree _ fun _ ↦ ulamHarrisBallFinset_isRootedOrderedTree _ n, hB0] at hdeg
    exact hdeg
  rw [hev1, ← Measure.map_apply measurable_binPair (measurableSet_voidSet.compl.prod
      measurableSet_voidSet.compl), cond_voidSet_map_pair μ hp0, Measure.prod_prod,
    cond_zeroFluxSet_compl_eq μ hp0, ← ENNReal.ofReal_mul hq0_nn, ← sq, ← hξ0, hev2,
    ← Measure.map_apply (measurable_pi_apply []) (measurableSet_singleton 0),
    ProbabilityTheory.gwTreeMeasure_map_eval]

private lemma condWhiteLaw_ball_succ_one {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hp0 : 0 < voidProb μ) {n : ℕ} {T : Finset (List ℕ)}
    (hT : ProbabilityTheory.IsRootedOrderedTree T)
    (hk : ProbabilityTheory.treeOffspringCount T [] = 1)
    (ih : ∀ A : Finset (List ℕ),
      ((parkingMeasure μ)[| voidSet])
        {ω | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg ω) n = A} =
      (ProbabilityTheory.gwTreeMeasure (whiteClusterOffspring μ))
        {η | ProbabilityTheory.ulamHarrisBallFinset η n = A}) :
    ((parkingMeasure μ)[| voidSet])
        {ω | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg ω) (n + 1) = T} =
      (ProbabilityTheory.gwTreeMeasure (whiteClusterOffspring μ))
        {η | ProbabilityTheory.ulamHarrisBallFinset η (n + 1) = T} := by
  have : IsProbabilityMeasure (whiteClusterOffspring μ) :=
    isProbabilityMeasure_whiteClusterOffspring hp0
  obtain ⟨hq0_nn, hq1_nn, _, hξ1, _, _⟩ := whiteClusterOffspring_real_weights μ hp0
  let A := ProbabilityTheory.treeSubtree T [0]
  have hT1 : T = ProbabilityTheory.treeBranch 1 ![A] := by
    rw [treeBranch_treeSubtree_eq hT]
    exact treeBranch_congr hk fun i ↦ by fin_cases i; rfl
  let S_L : Set (Cfg × Cfg) :=
    (voidSet ∩ {η | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg η) n = A}) ×ˢ voidSetᶜ
  let S_R : Set (Cfg × Cfg) :=
    voidSetᶜ ×ˢ (voidSet ∩ {η | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg η) n = A})
  have hmA := measurableSet_ball_whiteTreeCfg n A
  have hmSL : MeasurableSet S_L :=
    (measurableSet_voidSet.inter hmA).prod measurableSet_voidSet.compl
  have hmSR : MeasurableSet S_R :=
    measurableSet_voidSet.compl.prod (measurableSet_voidSet.inter hmA)
  have hdisj : Disjoint S_L S_R := Set.disjoint_left.mpr fun _ hpL hpR ↦ hpR.1 hpL.1.1
  have hev1 : {ω : Cfg | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg ω) (n + 1) = T} =
      binPair ⁻¹' (S_L ∪ S_R) := by
    ext ω
    rw [mem_preimage, mem_union, Set.mem_ofPred_eq, hT1]
    by_cases hf : IsVoid ω [false] <;> by_cases ht : IsVoid ω [true]
    · rw [ulamHarrisBallFinset_whiteTreeCfg_succ_two n hf ht]
      simp only [binPair, S_L, S_R, mem_prod, mem_inter_iff, mem_compl_iff,
        ← isVoid_shift_iff false, ← isVoid_shift_iff true, hf, ht, not_true_eq_false, and_false,
        false_and, or_self, iff_false]
      rw [← hT1]
      exact treeBranch_ne_of_degree_ne 2 hk
        (fun i ↦ by fin_cases i <;> exact ulamHarrisBallFinset_isRootedOrderedTree _ n) (by decide)
    · rw [ulamHarrisBallFinset_whiteTreeCfg_succ_one_false n hf ht]
      simp only [binPair, S_L, S_R, mem_prod, mem_inter_iff, mem_compl_iff,
        ← isVoid_shift_iff false, ← isVoid_shift_iff true, hf, ht, Set.mem_ofPred_eq,
        not_false_eq_true, true_and, and_true, not_true_eq_false, false_and, or_false]
      exact ⟨fun h ↦ treeBranch_one_inj h, fun h ↦ by rw [h]⟩
    · rw [ulamHarrisBallFinset_whiteTreeCfg_succ_one_true n hf ht]
      simp only [binPair, S_L, S_R, mem_prod, mem_inter_iff, mem_compl_iff,
        ← isVoid_shift_iff false, ← isVoid_shift_iff true, hf, ht, Set.mem_ofPred_eq,
        not_false_eq_true, true_and, not_true_eq_false, false_and, false_or]
      exact ⟨fun h ↦ treeBranch_one_inj h, fun h ↦ by rw [h]⟩
    · rw [ulamHarrisBallFinset_whiteTreeCfg_succ_zero n hf ht]
      simp only [binPair, S_L, S_R, mem_prod, mem_inter_iff, mem_compl_iff,
        ← isVoid_shift_iff false, ← isVoid_shift_iff true, hf, ht, false_and, not_false_eq_true,
        and_false, or_self, iff_false]
      rw [← hT1]
      exact treeBranch_ne_of_degree_ne 0 hk (g := Fin.elim0) (fun i ↦ i.elim0) (by decide)
  have hchild0 : ([0] : List ℕ) ∈ T := by
    have hlt : 0 < ProbabilityTheory.treeOffspringCount T [] := by omega
    simpa using hT.snoc_mem_iff_lt_treeOffspringCount.mpr hlt
  have hA_tree : ProbabilityTheory.IsRootedOrderedTree A := hT.treeSubtree hchild0
  have hev2 : {η : List ℕ → ℕ | ProbabilityTheory.ulamHarrisBallFinset η (n + 1) = T} =
      (fun η : List ℕ → ℕ ↦ (η [], ProbabilityTheory.ulamHarrisShift [0] η,
        ProbabilityTheory.ulamHarrisShift [1] η)) ⁻¹'
        ({1} ×ˢ ({η | ProbabilityTheory.ulamHarrisBallFinset η n = A} ×ˢ univ)) := by
    ext η; simp only [Set.mem_ofPred_eq, mem_preimage, mem_prod, mem_singleton_iff, mem_univ,
      and_true]
    rw [ulamHarrisBallFinset_succ_eq_treeBranch, hT1]
    refine ⟨fun h ↦ ?_, fun ⟨h1, hA⟩ ↦ ?_⟩
    · have hdeg := congrArg (ProbabilityTheory.treeOffspringCount · []) h
      have hB1 : ProbabilityTheory.treeOffspringCount (ProbabilityTheory.treeBranch 1 ![A]) [] =
          1 := treeBranch_root_degree 1 fun i ↦ by fin_cases i; exact hA_tree
      rw [treeBranch_root_degree _ fun _ ↦ ulamHarrisBallFinset_isRootedOrderedTree _ n,
        hB1] at hdeg
      refine ⟨hdeg, ?_⟩
      have h'' : ProbabilityTheory.treeBranch (η [])
          (fun i : Fin (η []) ↦ ProbabilityTheory.ulamHarrisBallFinset
            (ProbabilityTheory.ulamHarrisShift [(i : ℕ)] η) n) =
          ProbabilityTheory.treeBranch 1
            ![ProbabilityTheory.ulamHarrisBallFinset (ProbabilityTheory.ulamHarrisShift [0] η) n] :=
        treeBranch_congr hdeg fun i ↦ by fin_cases i; rfl
      exact treeBranch_one_inj (h''.symm.trans h)
    · exact treeBranch_congr h1 fun i ↦ by fin_cases i; exact hA
  rw [hev1, ← Measure.map_apply measurable_binPair (hmSL.union hmSR), measure_union hdisj hmSR,
    cond_voidSet_map_pair μ hp0, Measure.prod_prod, Measure.prod_prod,
    cond_zeroFluxSet_compl_eq μ hp0, cond_zeroFluxSet_inter_ball μ hp0 n A, ih A, hev2,
    ← Measure.map_apply ((measurable_pi_apply []).prodMk
      ((ProbabilityTheory.measurable_ulamHarrisShift [0]).prodMk
        (ProbabilityTheory.measurable_ulamHarrisShift [1])))
      ((measurableSet_singleton 1).prod
        ((measurableSet_ulamHarrisBallFinset_eq n A).prod MeasurableSet.univ)),
    gwTreeMeasure_map_root_zero_one (whiteClusterOffspring μ), Measure.prod_prod, Measure.prod_prod,
    measure_univ, mul_one, hξ1]
  have hq01 :
      ENNReal.ofReal (voidProb μ / (voidProb μ + zeroFluxClusterProb μ)) *
        ENNReal.ofReal (zeroFluxClusterProb μ / (voidProb μ + zeroFluxClusterProb μ)) =
      ENNReal.ofReal (zeroFluxClusterProb μ / (voidProb μ + zeroFluxClusterProb μ) *
        (voidProb μ / (voidProb μ + zeroFluxClusterProb μ))) := by
    rw [← ENNReal.ofReal_mul hq1_nn, mul_comm]
  have hq01' :
      ENNReal.ofReal (zeroFluxClusterProb μ / (voidProb μ + zeroFluxClusterProb μ)) *
        ENNReal.ofReal (voidProb μ / (voidProb μ + zeroFluxClusterProb μ)) =
      ENNReal.ofReal (zeroFluxClusterProb μ / (voidProb μ + zeroFluxClusterProb μ) *
        (voidProb μ / (voidProb μ + zeroFluxClusterProb μ))) :=
    (ENNReal.ofReal_mul hq0_nn).symm
  have h2 :
      ENNReal.ofReal (2 * (zeroFluxClusterProb μ / (voidProb μ + zeroFluxClusterProb μ)) *
        (voidProb μ / (voidProb μ + zeroFluxClusterProb μ))) =
      2 * ENNReal.ofReal (zeroFluxClusterProb μ / (voidProb μ + zeroFluxClusterProb μ) *
        (voidProb μ / (voidProb μ + zeroFluxClusterProb μ))) := by
    rw [mul_assoc, ← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_mul (by norm_num)]
  rw [mul_right_comm (ENNReal.ofReal (voidProb μ / _)), hq01, ← mul_assoc, hq01', h2]
  ring

private lemma condWhiteLaw_ball_succ_two {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hp0 : 0 < voidProb μ) {n : ℕ} {T : Finset (List ℕ)}
    (hT : ProbabilityTheory.IsRootedOrderedTree T)
    (hk : ProbabilityTheory.treeOffspringCount T [] = 2)
    (ih : ∀ A : Finset (List ℕ),
      ((parkingMeasure μ)[| voidSet])
        {ω | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg ω) n = A} =
      (ProbabilityTheory.gwTreeMeasure (whiteClusterOffspring μ))
        {η | ProbabilityTheory.ulamHarrisBallFinset η n = A}) :
    ((parkingMeasure μ)[| voidSet])
        {ω | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg ω) (n + 1) = T} =
      (ProbabilityTheory.gwTreeMeasure (whiteClusterOffspring μ))
        {η | ProbabilityTheory.ulamHarrisBallFinset η (n + 1) = T} := by
  have : IsProbabilityMeasure (whiteClusterOffspring μ) :=
    isProbabilityMeasure_whiteClusterOffspring hp0
  obtain ⟨_, hq1_nn, _, _, hξ2, _⟩ := whiteClusterOffspring_real_weights μ hp0
  let A := ProbabilityTheory.treeSubtree T [0]
  let B := ProbabilityTheory.treeSubtree T [1]
  have hchild0 : ([0] : List ℕ) ∈ T := by
    have hlt : 0 < ProbabilityTheory.treeOffspringCount T [] := by omega
    simpa using hT.snoc_mem_iff_lt_treeOffspringCount.mpr hlt
  have hchild1 : ([1] : List ℕ) ∈ T := by
    have hlt : 1 < ProbabilityTheory.treeOffspringCount T [] := by omega
    simpa using hT.snoc_mem_iff_lt_treeOffspringCount.mpr hlt
  have hA_tree : ProbabilityTheory.IsRootedOrderedTree A := hT.treeSubtree hchild0
  have hB_tree : ProbabilityTheory.IsRootedOrderedTree B := hT.treeSubtree hchild1
  have hT2 : T = ProbabilityTheory.treeBranch 2 ![A, B] := by
    rw [treeBranch_treeSubtree_eq hT]
    exact treeBranch_congr hk fun i ↦ by fin_cases i <;> rfl
  have hmA := measurableSet_ball_whiteTreeCfg n A
  have hmB := measurableSet_ball_whiteTreeCfg n B
  have hev1 : {ω : Cfg | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg ω) (n + 1) = T} =
      binPair ⁻¹'
        ((voidSet ∩ {η | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg η) n = A}) ×ˢ
        (voidSet ∩ {η | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg η) n = B})) := by
    ext ω
    rw [mem_preimage, mem_prod, mem_inter_iff, mem_inter_iff, ← isVoid_shift_iff false,
      ← isVoid_shift_iff true, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hT2]
    by_cases hf : IsVoid ω [false] <;> by_cases ht : IsVoid ω [true]
    · rw [ulamHarrisBallFinset_whiteTreeCfg_succ_two n hf ht]
      simp only [hf, ht, true_and]
      exact ⟨fun h ↦ treeBranch_two_inj h, fun ⟨hA, hB⟩ ↦ by rw [hA, hB]⟩
    · rw [ulamHarrisBallFinset_whiteTreeCfg_succ_one_false n hf ht]
      simp only [hf, ht, false_and, and_false, iff_false]
      rw [← hT2]
      exact treeBranch_ne_of_degree_ne 1 hk
        (fun i ↦ by fin_cases i; exact ulamHarrisBallFinset_isRootedOrderedTree _ n) (by decide)
    · rw [ulamHarrisBallFinset_whiteTreeCfg_succ_one_true n hf ht]
      simp only [hf, ht, false_and, iff_false]
      rw [← hT2]
      exact treeBranch_ne_of_degree_ne 1 hk
        (fun i ↦ by fin_cases i; exact ulamHarrisBallFinset_isRootedOrderedTree _ n) (by decide)
    · rw [ulamHarrisBallFinset_whiteTreeCfg_succ_zero n hf ht]
      simp only [hf, ht, false_and, iff_false]
      rw [← hT2]
      exact treeBranch_ne_of_degree_ne 0 hk (fun i ↦ i.elim0) (by decide)
  have hev2 : {η : List ℕ → ℕ | ProbabilityTheory.ulamHarrisBallFinset η (n + 1) = T} =
      (fun η : List ℕ → ℕ ↦ (η [], ProbabilityTheory.ulamHarrisShift [0] η,
        ProbabilityTheory.ulamHarrisShift [1] η)) ⁻¹'
        ({2} ×ˢ ({η | ProbabilityTheory.ulamHarrisBallFinset η n = A} ×ˢ
          {η | ProbabilityTheory.ulamHarrisBallFinset η n = B})) := by
    ext η; simp only [Set.mem_ofPred_eq, mem_preimage, mem_prod, mem_singleton_iff]
    rw [ulamHarrisBallFinset_succ_eq_treeBranch, hT2]
    refine ⟨fun h ↦ ?_, fun ⟨h2, hA, hB⟩ ↦ ?_⟩
    · have hdeg := congrArg (ProbabilityTheory.treeOffspringCount · []) h
      have hB2 : ProbabilityTheory.treeOffspringCount (ProbabilityTheory.treeBranch 2 ![A, B]) [] =
          2 := treeBranch_root_degree 2 fun i ↦ by fin_cases i; exacts [hA_tree, hB_tree]
      rw [treeBranch_root_degree _ fun _ ↦ ulamHarrisBallFinset_isRootedOrderedTree _ n,
        hB2] at hdeg
      refine ⟨hdeg, ?_⟩
      have h'' : ProbabilityTheory.treeBranch (η [])
          (fun i : Fin (η []) ↦ ProbabilityTheory.ulamHarrisBallFinset
            (ProbabilityTheory.ulamHarrisShift [(i : ℕ)] η) n) =
          ProbabilityTheory.treeBranch 2
            ![ProbabilityTheory.ulamHarrisBallFinset (ProbabilityTheory.ulamHarrisShift [0] η) n,
              ProbabilityTheory.ulamHarrisBallFinset (ProbabilityTheory.ulamHarrisShift [1] η) n] :=
        treeBranch_congr hdeg fun i ↦ by fin_cases i <;> rfl
      exact treeBranch_two_inj (h''.symm.trans h)
    · exact treeBranch_congr h2 fun i ↦ by fin_cases i; exacts [hA, hB]
  rw [hev1, ← Measure.map_apply measurable_binPair ((measurableSet_voidSet.inter hmA).prod
      (measurableSet_voidSet.inter hmB)), cond_voidSet_map_pair μ hp0, Measure.prod_prod,
    cond_zeroFluxSet_inter_ball μ hp0 n A, cond_zeroFluxSet_inter_ball μ hp0 n B, ih A, ih B, hev2,
    ← Measure.map_apply ((measurable_pi_apply []).prodMk
      ((ProbabilityTheory.measurable_ulamHarrisShift [0]).prodMk
        (ProbabilityTheory.measurable_ulamHarrisShift [1])))
      ((measurableSet_singleton 2).prod ((measurableSet_ulamHarrisBallFinset_eq n A).prod
        (measurableSet_ulamHarrisBallFinset_eq n B))),
    gwTreeMeasure_map_root_zero_one (whiteClusterOffspring μ), Measure.prod_prod, Measure.prod_prod,
    hξ2]
  have hsq : ENNReal.ofReal (voidProb μ / (voidProb μ + zeroFluxClusterProb μ)) *
      ENNReal.ofReal (voidProb μ / (voidProb μ + zeroFluxClusterProb μ)) =
      ENNReal.ofReal ((voidProb μ / (voidProb μ + zeroFluxClusterProb μ)) ^ 2) := by
    rw [← ENNReal.ofReal_mul hq1_nn, ← sq]
  calc
    ENNReal.ofReal (voidProb μ / (voidProb μ + zeroFluxClusterProb μ)) *
        (ProbabilityTheory.gwTreeMeasure (whiteClusterOffspring μ))
          {η | ProbabilityTheory.ulamHarrisBallFinset η n = A} *
        (ENNReal.ofReal (voidProb μ / (voidProb μ + zeroFluxClusterProb μ)) *
          (ProbabilityTheory.gwTreeMeasure (whiteClusterOffspring μ))
            {η | ProbabilityTheory.ulamHarrisBallFinset η n = B})
      = (ENNReal.ofReal (voidProb μ / (voidProb μ + zeroFluxClusterProb μ)) *
          ENNReal.ofReal (voidProb μ / (voidProb μ + zeroFluxClusterProb μ))) *
          ((ProbabilityTheory.gwTreeMeasure (whiteClusterOffspring μ))
            {η | ProbabilityTheory.ulamHarrisBallFinset η n = A} *
          (ProbabilityTheory.gwTreeMeasure (whiteClusterOffspring μ))
            {η | ProbabilityTheory.ulamHarrisBallFinset η n = B}) := by ring
    _ = ENNReal.ofReal ((voidProb μ / (voidProb μ + zeroFluxClusterProb μ)) ^ 2) *
          ((ProbabilityTheory.gwTreeMeasure (whiteClusterOffspring μ))
            {η | ProbabilityTheory.ulamHarrisBallFinset η n = A} *
          (ProbabilityTheory.gwTreeMeasure (whiteClusterOffspring μ))
            {η | ProbabilityTheory.ulamHarrisBallFinset η n = B}) := by rw [hsq]

private lemma condWhiteLaw_ball_succ_ge_three {μ : Measure ℕ}
    (hp0 : 0 < voidProb μ) {n k3 : ℕ} {T : Finset (List ℕ)}
    (hk : ProbabilityTheory.treeOffspringCount T [] = k3 + 3) :
    ((parkingMeasure μ)[| voidSet])
        {ω | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg ω) (n + 1) = T} =
      (ProbabilityTheory.gwTreeMeasure (whiteClusterOffspring μ))
        {η | ProbabilityTheory.ulamHarrisBallFinset η (n + 1) = T} := by
  let P₀ := (parkingMeasure μ)[| voidSet]
  let G := ProbabilityTheory.gwTreeMeasure (whiteClusterOffspring μ)
  have : IsProbabilityMeasure (whiteClusterOffspring μ) :=
    isProbabilityMeasure_whiteClusterOffspring hp0
  obtain ⟨_, _, _, _, _, hξ3⟩ := whiteClusterOffspring_real_weights μ hp0
  have he1 : {ω : Cfg | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg ω) (n + 1) = T} =
      ∅ := eq_empty_of_forall_notMem fun ω hω ↦ by
    have hdeg := congrArg (ProbabilityTheory.treeOffspringCount · []) hω
    rw [ulamHarrisBallFinset_succ_eq_treeBranch,
      treeBranch_root_degree _ fun _ ↦ ulamHarrisBallFinset_isRootedOrderedTree _ n,
      whiteTreeCfg_nil, hk] at hdeg
    have hle := voidChildrenCount_le_two ω
    omega
  have he2 : G {η | ProbabilityTheory.ulamHarrisBallFinset η (n + 1) = T} = 0 := by
    refine measure_mono_null (s := {η : List ℕ → ℕ |
      ProbabilityTheory.ulamHarrisBallFinset η (n + 1) = T})
      (t := (fun η : List ℕ → ℕ ↦ η []) ⁻¹' {k3 + 3}) (fun η hη ↦ ?_) ?_
    · have hdeg := congrArg (ProbabilityTheory.treeOffspringCount · []) hη
      rwa [ulamHarrisBallFinset_succ_eq_treeBranch,
        treeBranch_root_degree _ fun _ ↦ ulamHarrisBallFinset_isRootedOrderedTree _ n,
        hk] at hdeg
    · rw [← Measure.map_apply (measurable_pi_apply []) (measurableSet_singleton _),
        ProbabilityTheory.gwTreeMeasure_map_eval]
      exact hξ3 (k3 + 3) (by omega)
  change P₀ {ω | _} = G {η | _}
  rw [he1, measure_empty, he2]

/-- Exact finite-horizon ordered-tree law: for every `n : ℕ` and `T : Finset (List ℕ)`, the
conditioned root white tree up to depth `n` has the exact same law as `gwTreeMeasure
(whiteClusterOffspring μ)`. -/
theorem condWhiteLaw_ball_eq {μ : Measure ℕ} [IsProbabilityMeasure μ] (hp0 : 0 < voidProb μ) :
    ∀ n : ℕ, ∀ T : Finset (List ℕ),
      ((parkingMeasure μ)[| {ω | IsVoid ω []}])
        {ω | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg ω) n = T} =
      (ProbabilityTheory.gwTreeMeasure (whiteClusterOffspring μ))
        {η | ProbabilityTheory.ulamHarrisBallFinset η n = T} := by
  let P₀ := (parkingMeasure μ)[| voidSet]
  let G := ProbabilityTheory.gwTreeMeasure (whiteClusterOffspring μ)
  have : IsProbabilityMeasure (whiteClusterOffspring μ) :=
    isProbabilityMeasure_whiteClusterOffspring hp0
  have : IsProbabilityMeasure P₀ := cond_isProbabilityMeasure (voidSet_ne_zero μ hp0)
  intro n
  induction n with
  | zero =>
    intro T
    have hball0 (τ : List ℕ → ℕ) : ProbabilityTheory.ulamHarrisBallFinset τ 0 = {[]} := by
      ext u
      simp only [ProbabilityTheory.mem_ulamHarrisBallFinset, Finset.mem_singleton]
      exact ⟨fun ⟨hl, _⟩ ↦ List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl),
        fun h ↦ h ▸ ⟨le_rfl, ProbabilityTheory.ulamHarrisAlive_nil τ⟩⟩
    simp_rw [hball0]
    by_cases hT : ({[]} : Finset (List ℕ)) = T
    · simp only [hT, Set.ofPred_true]
      change P₀ univ = G univ
      rw [measure_univ, measure_univ]
    · simp [hT]
  | succ n ih =>
    intro T
    by_cases hT : ProbabilityTheory.IsRootedOrderedTree T
    · rcases hk : ProbabilityTheory.treeOffspringCount T [] with _ | _ | _ | k3
      · exact condWhiteLaw_ball_succ_zero hp0 hT hk
      · exact condWhiteLaw_ball_succ_one hp0 hT hk ih
      · exact condWhiteLaw_ball_succ_two hp0 hT hk ih
      · exact condWhiteLaw_ball_succ_ge_three hp0 hk
    · have he1 : {ω : Cfg | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg ω) (n + 1) = T} =
          ∅ := eq_empty_of_forall_notMem fun ω hω ↦ hT (hω ▸
          ulamHarrisBallFinset_isRootedOrderedTree (whiteTreeCfg ω) (n + 1))
      have he2 : {η : List ℕ → ℕ | ProbabilityTheory.ulamHarrisBallFinset η (n + 1) = T} = ∅ :=
        eq_empty_of_forall_notMem fun η hη ↦ hT (hη ▸
          ulamHarrisBallFinset_isRootedOrderedTree η (n + 1))
      change P₀ {ω | _} = G {η | _}
      rw [he1, he2, measure_empty, measure_empty]

/-- Generation-size law of the root white cluster: conditionally on `IsVoid ω []`, the number of
void vertices at depth `n` in `whiteCluster ω []` has law
`ProbabilityTheory.gwDescendantMeasure (whiteClusterOffspring μ) n`. -/
theorem condWhiteLaw_map_ulamHarrisGenSize {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hp0 : 0 < voidProb μ) (n : ℕ) :
    ((parkingMeasure μ)[| {ω | IsVoid ω []}]).map
        (fun ω ↦ ProbabilityTheory.ulamHarrisGenSize (whiteTreeCfg ω) n) =
      ProbabilityTheory.gwDescendantMeasure (whiteClusterOffspring μ) n := by
  have : IsProbabilityMeasure (whiteClusterOffspring μ) :=
    isProbabilityMeasure_whiteClusterOffspring hp0
  have hfilter (τ : List ℕ → ℕ) :
      ProbabilityTheory.ulamHarrisGenSize τ n =
        ((ProbabilityTheory.ulamHarrisBallFinset τ n).filter fun u ↦ u.length = n).card := by
    rw [ProbabilityTheory.ulamHarrisGenSize_apply]
    congr 1; ext u
    simp only [Finset.mem_filter, ProbabilityTheory.mem_ulamHarrisGenFinset,
      ProbabilityTheory.mem_ulamHarrisBallFinset]
    exact ⟨fun ⟨hl, ha⟩ ↦ ⟨⟨hl.le, ha⟩, hl⟩, fun ⟨⟨_, ha⟩, hl⟩ ↦ ⟨hl, ha⟩⟩
  rw [← ProbabilityTheory.gwTreeMeasure_map_ulamHarrisGenSize (whiteClusterOffspring μ) n]
  refine Measure.ext_of_singleton fun m ↦ ?_
  let f₁ : Cfg → ℕ := fun ω ↦ ProbabilityTheory.ulamHarrisGenSize (whiteTreeCfg ω) n
  let f₂ : (List ℕ → ℕ) → ℕ := fun η ↦ ProbabilityTheory.ulamHarrisGenSize η n
  have hm₁ : Measurable f₁ := (ProbabilityTheory.measurable_ulamHarrisGenSize n).comp
    measurable_whiteTreeCfg
  have hm₂ : Measurable f₂ := ProbabilityTheory.measurable_ulamHarrisGenSize n
  rw [Measure.map_apply hm₁ (measurableSet_singleton m),
    Measure.map_apply hm₂ (measurableSet_singleton m)]
  have hm_pre (τ : List ℕ → ℕ) :
      ProbabilityTheory.ulamHarrisGenSize τ n = m ↔ ∃ T : Finset (List ℕ),
        ProbabilityTheory.ulamHarrisBallFinset τ n = T ∧
          (T.filter fun u : List ℕ ↦ u.length = n).card = m := by
    refine ⟨fun h ↦ ⟨ProbabilityTheory.ulamHarrisBallFinset τ n, rfl, hfilter τ ▸ h⟩, ?_⟩
    rintro ⟨T, rfl, hcard⟩
    exact (hfilter τ).trans hcard
  let S : Set (Finset (List ℕ)) := {T | (T.filter fun u : List ℕ ↦ u.length = n).card = m}
  have hpre1 : f₁ ⁻¹' {m} =
      ⋃ T ∈ S, {ω | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg ω) n = T} := by
    ext ω; simp [f₁, S, hm_pre]
  have hpre2 : f₂ ⁻¹' {m} =
      ⋃ T ∈ S, {η | ProbabilityTheory.ulamHarrisBallFinset η n = T} := by
    ext η; simp [f₂, S, hm_pre]
  have hdisj1 : Set.PairwiseDisjoint S fun T ↦
      {ω : Cfg | ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg ω) n = T} :=
    fun T₁ _ T₂ _ hne ↦ Set.disjoint_left.mpr fun ω
      (h₁ : ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg ω) n = T₁)
      (h₂ : ProbabilityTheory.ulamHarrisBallFinset (whiteTreeCfg ω) n = T₂) ↦
      hne (h₁.symm.trans h₂)
  have hdisj2 : Set.PairwiseDisjoint S fun T ↦
      {η : List ℕ → ℕ | ProbabilityTheory.ulamHarrisBallFinset η n = T} :=
    fun T₁ _ T₂ _ hne ↦ Set.disjoint_left.mpr fun η
      (h₁ : ProbabilityTheory.ulamHarrisBallFinset η n = T₁)
      (h₂ : ProbabilityTheory.ulamHarrisBallFinset η n = T₂) ↦
      hne (h₁.symm.trans h₂)
  rw [hpre1, hpre2,
    measure_biUnion (Set.to_countable S) hdisj1 (fun T _ ↦ measurableSet_ball_whiteTreeCfg n T),
    measure_biUnion (Set.to_countable S) hdisj2
      (fun T _ ↦ measurableSet_ulamHarrisBallFinset_eq n T)]
  exact tsum_congr fun T ↦ condWhiteLaw_ball_eq hp0 n T.1

/-- Exact finite-tree probability formula: conditionally on `IsVoid ω []`, for any finite rooted
ordered tree `T`, the probability that the root white tree equals `T` equals the Galton–Watson
tree weight `ProbabilityTheory.gwTreeWeight (whiteClusterOffspring μ) T`. -/
theorem condWhiteLaw_real_ulamHarrisAliveSet_eq {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hp0 : 0 < voidProb μ) {T : Finset (List ℕ)} (hT : ProbabilityTheory.IsRootedOrderedTree T) :
    ((parkingMeasure μ)[| {ω | IsVoid ω []}]).real
        {ω | ProbabilityTheory.ulamHarrisAliveSet (whiteTreeCfg ω) = (T : Set (List ℕ))} =
      (ProbabilityTheory.gwTreeMeasure (whiteClusterOffspring μ)).real
        {η | ProbabilityTheory.ulamHarrisAliveSet η = (T : Set (List ℕ))} ∧
      (ProbabilityTheory.gwTreeMeasure (whiteClusterOffspring μ)).real
        {η | ProbabilityTheory.ulamHarrisAliveSet η = (T : Set (List ℕ))} =
      ProbabilityTheory.gwTreeWeight (whiteClusterOffspring μ) T := by
  let d := ProbabilityTheory.treeDepth T + 1
  have halive_iff_ball (τ : List ℕ → ℕ) :
      ProbabilityTheory.ulamHarrisAliveSet τ = (T : Set (List ℕ)) ↔
        ProbabilityTheory.ulamHarrisBallFinset τ d = T := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext u; simp only [ProbabilityTheory.mem_ulamHarrisBallFinset]
      refine ⟨fun ⟨_, ha⟩ ↦ by rwa [← Finset.mem_coe, ← h], fun hu ↦ ⟨?_, ?_⟩⟩
      · have hle : u.length ≤ ProbabilityTheory.treeDepth T :=
          ProbabilityTheory.treeDepth_apply T ▸ Finset.le_sup (f := List.length) hu
        exact hle.trans (Nat.le_succ _)
      · exact (ProbabilityTheory.mem_ulamHarrisAliveSet_iff.mp (h.symm ▸ hu))
    · rw [Set.ext_iff]; intro u
      simp only [ProbabilityTheory.mem_ulamHarrisAliveSet_iff, Finset.mem_coe]
      refine ⟨fun ha ↦ ?_, fun hu ↦ ?_⟩
      · have hlen : u.length < d := by
          by_contra! hge
          have htake : u.take d ∈ ProbabilityTheory.ulamHarrisBallFinset τ d :=
            ProbabilityTheory.mem_ulamHarrisBallFinset.mpr ⟨by simp [hge],
              ProbabilityTheory.ulamHarrisAlive_of_prefix (List.take_prefix d u) ha⟩
          rw [h] at htake
          have hle : (u.take d).length ≤ ProbabilityTheory.treeDepth T :=
            ProbabilityTheory.treeDepth_apply T ▸ Finset.le_sup (f := List.length) htake
          rw [List.length_take, min_eq_left hge] at hle
          exact Nat.not_succ_le_self (ProbabilityTheory.treeDepth T) hle
        rw [← h, ProbabilityTheory.mem_ulamHarrisBallFinset]
        exact ⟨hlen.le, ha⟩
      · rw [← h, ProbabilityTheory.mem_ulamHarrisBallFinset] at hu
        exact hu.2
  have h1 : ((parkingMeasure μ)[| {ω | IsVoid ω []}]).real
      {ω | ProbabilityTheory.ulamHarrisAliveSet (whiteTreeCfg ω) = (T : Set (List ℕ))} =
      (ProbabilityTheory.gwTreeMeasure (whiteClusterOffspring μ)).real
      {η | ProbabilityTheory.ulamHarrisAliveSet η = (T : Set (List ℕ))} := by
    simp only [Measure.real, halive_iff_ball]
    exact congrArg ENNReal.toReal (condWhiteLaw_ball_eq hp0 d T)
  have : IsProbabilityMeasure (whiteClusterOffspring μ) :=
    isProbabilityMeasure_whiteClusterOffspring hp0
  have h2 : (ProbabilityTheory.gwTreeMeasure (whiteClusterOffspring μ)).real
      {η | ProbabilityTheory.ulamHarrisAliveSet η = (T : Set (List ℕ))} =
      ProbabilityTheory.gwTreeWeight (whiteClusterOffspring μ) T := by
    simp_rw [hT.ulamHarrisAliveSet_eq_coe_iff]
    rw [ProbabilityTheory.gwTreeWeight_apply]
    let Φ : (List ℕ → ℕ) → (T → ℕ) := T.restrict
    have hmΦ : Measurable Φ := Finset.measurable_restrict T
    have hpre : {η : List ℕ → ℕ | ∀ u ∈ T, η u = ProbabilityTheory.treeOffspringCount T u} =
        Φ ⁻¹' {fun u : T ↦ ProbabilityTheory.treeOffspringCount T u.1} := by
      ext η; simp [Φ, funext_iff]
    rw [Measure.real, hpre, ← Measure.map_apply hmΦ .of_discrete,
      ProbabilityTheory.gwTreeMeasure_def, Measure.infinitePi_map_restrict,
      show ({fun u : T ↦ ProbabilityTheory.treeOffspringCount T u.1} : Set (T → ℕ)) =
        Set.univ.pi (fun u : T ↦ {ProbabilityTheory.treeOffspringCount T u.1}) by
        ext f; simp [funext_iff],
      Measure.pi_pi, ENNReal.toReal_prod]
    simp_rw [← measureReal_def]
    exact Finset.prod_coe_sort T fun u ↦ (whiteClusterOffspring μ).real
      {ProbabilityTheory.treeOffspringCount T u}
  exact ⟨h1, h2⟩

/-- Survival probability of the conditioned root white tree equals `gwSurvivalProb
(whiteClusterOffspring μ)`. -/
theorem condWhiteLaw_real_hasInfiniteUlamHarrisRay {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hp0 : 0 < voidProb μ) :
    ((parkingMeasure μ)[| {ω | IsVoid ω []}]).real
        {ω | ProbabilityTheory.HasInfiniteUlamHarrisRay (whiteTreeCfg ω)} =
      ProbabilityTheory.gwSurvivalProb (whiteClusterOffspring μ) := by
  let ξ := whiteClusterOffspring μ
  let P₀ := (parkingMeasure μ)[| voidSet]
  have : IsProbabilityMeasure ξ := isProbabilityMeasure_whiteClusterOffspring hp0
  have : IsProbabilityMeasure P₀ := cond_isProbabilityMeasure (voidSet_ne_zero μ hp0)
  have hzero {τ : List ℕ → ℕ} {m n : ℕ}
      (hm : ProbabilityTheory.ulamHarrisGenSize τ m = 0) (hmn : m ≤ n) :
      ProbabilityTheory.ulamHarrisGenSize τ n = 0 := by
    induction hmn with
    | refl => exact hm
    | @step k _ ih =>
      rw [Nat.succ_eq_add_one, ProbabilityTheory.ulamHarrisGenSize_succ_eq_sum]
      rw [ProbabilityTheory.ulamHarrisGenSize_apply, Finset.card_eq_zero] at ih
      simp [ih]
  have hEq : {ω : Cfg | ProbabilityTheory.HasInfiniteUlamHarrisRay (whiteTreeCfg ω)} =
      ⋂ n : ℕ, {ω : Cfg | 0 < ProbabilityTheory.ulamHarrisGenSize (whiteTreeCfg ω) n} := by
    ext ω; rw [mem_ofPred, mem_iInter]
    exact ProbabilityTheory.hasInfiniteUlamHarrisRay_iff_forall_ulamHarrisGenSize_pos _
  have hAnti : Antitone fun n : ℕ ↦
      {ω : Cfg | 0 < ProbabilityTheory.ulamHarrisGenSize (whiteTreeCfg ω) n} :=
    fun _ _ hmn _ hω ↦ by
      by_contra hnot
      exact (Nat.ne_of_gt hω) (hzero (Nat.eq_zero_of_not_pos hnot) hmn)
  have ht1 : Tendsto
      (fun n : ℕ ↦ P₀.real {ω | 0 < ProbabilityTheory.ulamHarrisGenSize (whiteTreeCfg ω) n})
      atTop (𝓝 (P₀.real {ω | ProbabilityTheory.HasInfiniteUlamHarrisRay (whiteTreeCfg ω)})) := by
    have ht := tendsto_measure_iInter_atTop
      (s := fun n : ℕ ↦ {ω : Cfg | 0 < ProbabilityTheory.ulamHarrisGenSize (whiteTreeCfg ω) n})
      (fun n ↦ ((ProbabilityTheory.measurable_ulamHarrisGenSize n |>.comp
        measurable_whiteTreeCfg) measurableSet_Ioi).nullMeasurableSet)
      hAnti ⟨0, measure_ne_top P₀ _⟩
    rw [← hEq] at ht
    exact (ENNReal.continuousAt_toReal (measure_ne_top P₀ _)).tendsto.comp ht
  have hstep : ∀ n : ℕ,
      P₀.real {ω | 0 < ProbabilityTheory.ulamHarrisGenSize (whiteTreeCfg ω) n} =
        1 - (TauCeti.Probability.pgf id ξ)^[n] 0 := fun n ↦ by
    let g : Cfg → ℕ := fun ω ↦ ProbabilityTheory.ulamHarrisGenSize (whiteTreeCfg ω) n
    have hg_set : {ω : Cfg | 0 < ProbabilityTheory.ulamHarrisGenSize (whiteTreeCfg ω) n} =
        g ⁻¹' Ici 1 := by
      ext ω; simp [g]; omega
    have hm_g : Measurable g :=
      (ProbabilityTheory.measurable_ulamHarrisGenSize n).comp measurable_whiteTreeCfg
    rw [Measure.real, hg_set, ← Measure.map_apply hm_g measurableSet_Ici, ← Measure.real]
    dsimp only [P₀, voidSet]
    rw [show g = fun ω ↦ ProbabilityTheory.ulamHarrisGenSize (whiteTreeCfg ω) n from rfl,
      condWhiteLaw_map_ulamHarrisGenSize hp0 n,
      ProbabilityTheory.one_sub_iterate_pgf_zero_eq_gwDescendantMeasure_real_Ici_one ξ n]
  simp_rw [hstep] at ht1
  rw [ProbabilityTheory.gwSurvivalProb_def]
  exact tendsto_nhds_unique ht1
    (tendsto_const_nhds.sub (ProbabilityTheory.tendsto_iterate_pgf_zero ξ))

end Papers.arxiv_2205_15932
