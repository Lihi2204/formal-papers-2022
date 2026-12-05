module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Porras, Concepción Domínguez, Juan
   M. Morales, Salvador Pineda, "Tight and Compact Sample Average Approximation for Joint
   Chance-constrained Problems with Applications to Optimal Power Flow", arXiv:2205.03370,
   https://arxiv.org/abs/2205.03370. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.QuantileClosure
public import Papers.arxiv_2205_03370.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Neighborhoods

/-!
# Relationship Between Envelope Valid Inequalities and Quantile Cuts

This module formalizes the quantile-cut theory, single-row upper-envelope equivalence, iterated
quantile closures, conjunctive convex-hull representations, and Hausdorff convergence results for
rank-one joint chance-constrained programs in Porras, Domínguez, Morales, and Pineda
(`arXiv:2205.03370`, Appendix A).

## Source correspondence

- Feasible scenario subsets $\mathcal{S}^F$, disjunctive feasible-region representation, minimal
  partial covering subsets $\mathcal{S}^C$, and conjunctive normal form (`arXiv.tex`, Appendix A,
  Definition A.1 and Proposition A.2, lines 785–805):
  `RankOneJCCPProblem.feasibleScenarioSubsets`, `RankOneJCCPProblem.IsPartialCover`,
  `RankOneJCCPProblem.IsMinimalPartialCover`, `RankOneJCCPProblem.minimalPartialCovers`,
  `RankOneJCCPProblem.feasibleRegion_eq_saaFeasibleRegion`,
  `RankOneJCCPProblem.feasibleRegion_eq_biUnion_feasibleScenarioSubsets`,
  `RankOneJCCPProblem.feasibleRegion_eq_iInter_minimalCovers`.
- Single-row chance-constrained relaxation `\eqref{GenCCSingle}`, single-row conjunctive normal
  form, upper-envelope region $\mathcal{U}_j$, and equality $\mathcal{U}_j = \mathcal{FR}_j$
  (`arXiv.tex`, Appendix A, Proposition A.3 `\ref{prop:UequalFR}`, lines 807–835):
  `RankOneJCCPProblem.IsRowChanceFeasible`,
  `RankOneJCCPProblem.isRowChanceFeasible_iff_mem_rowFeasibleRegion`,
  `RankOneJCCPProblem.rowFeasibleRegion_eq_saaFeasibleRegion`,
  `RankOneJCCPProblem.rowFeasibleRegion_eq_biUnion_feasibleScenarioSubsets`,
  `RankOneJCCPProblem.rowFeasibleRegion_eq_iInter_minimalCovers`,
  `RankOneJCCPProblem.upperEnvelopeRegion`,
  `RankOneJCCPProblem.upperEnvelopeRegion_eq_rowFeasibleRegion`,
  `RankOneJCCPProblem.rowFeasibleRegion_eq_kUpperEnvelopeSet`.
- Joint scenario optimal values $\gamma^\alpha_s$, quantile $\gamma^\alpha_q$, quantile cuts,
  iterated quantile closures $X^r$, conjunctive convex-hull form, and Hausdorff convergence to
  $\mathrm{conv}(\mathcal{FR})$ (`arXiv.tex`, Appendix A, Definitions A.4–A.5 and Theorems
  A.6–A.7, lines 838–877): `RankOneJCCPProblem.gammaScenario`,
  `RankOneJCCPProblem.gammaQuantile`, `RankOneJCCPProblem.quantileCut`,
  `RankOneJCCPProblem.firstQuantileClosure`, `RankOneJCCPProblem.quantileClosure`,
  `RankOneJCCPProblem.firstQuantileClosure_eq_iInter_convexHull`,
  `RankOneJCCPProblem.quantileClosure_succ_eq_iInter_convexHull`,
  `RankOneJCCPProblem.quantileClosure_eq_iInter_convexHull`,
  `RankOneJCCPProblem.limitQuantileClosure`,
  `RankOneJCCPProblem.limitQuantileClosure_eq_convexHull_feasibleRegion`,
  `RankOneJCCPProblem.tendsto_hausdorffDist_quantileClosure`.
- Single-row quantile cuts, closures $X^r_j$, conjunctive convex-hull form, Hausdorff convergence
  to $\mathrm{conv}(\mathcal{FR}_j)$, and upper-envelope convex-hull identity
  $\mathcal{U}_j \subseteq \mathrm{conv}(\mathcal{U}_j) = \widebar{X}_j$ (`arXiv.tex`, Appendix A,
  Definitions A.8–A.9, Theorems A.10–A.11, and Corollary A.12 `\ref{cor:clausuramedianteVVII}`,
  lines 880–922): `RankOneJCCPProblem.gammaRowScenario`, `RankOneJCCPProblem.gammaRowQuantile`,
  `RankOneJCCPProblem.rowQuantileCut`, `RankOneJCCPProblem.firstRowQuantileClosure`,
  `RankOneJCCPProblem.rowQuantileClosure`,
  `RankOneJCCPProblem.firstRowQuantileClosure_eq_iInter_convexHull`,
  `RankOneJCCPProblem.rowQuantileClosure_succ_eq_iInter_convexHull`,
  `RankOneJCCPProblem.rowQuantileClosure_eq_iInter_convexHull`,
  `RankOneJCCPProblem.limitRowQuantileClosure`,
  `RankOneJCCPProblem.limitRowQuantileClosure_eq_convexHull_rowFeasibleRegion`,
  `RankOneJCCPProblem.tendsto_hausdorffDist_rowQuantileClosure`,
  `RankOneJCCPProblem.convexHull_upperEnvelopeRegion_eq_limitRowQuantileClosure`,
  `RankOneJCCPProblem.upperEnvelopeRegion_subset_and_convexHull_eq_limitRowQuantileClosure`,
  `exists_fin2_disconnected_upperEnvelopeRegion_eq_limitRowQuantileClosure`.

All results in this module rely only on the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_03370

open scoped ENNReal

/-! ### Private helpers for boundary budgets, scenario monotonicity, and line intersections -/

private lemma minimalScenarioPartialCovers_eq_empty_of_card_le {S : Type*} [Fintype S] {p : ℕ}
    (hp : Fintype.card S ≤ p) :
    Optimization.minimalScenarioPartialCovers S p = ∅ := by
  rw [Optimization.minimalScenarioPartialCovers_eq_card]
  ext S''
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  have hle := Finset.card_le_univ S''
  omega

private lemma quantileClosureStep_eq_univ_of_card_le {ι S : Type*} [Fintype ι] [Fintype S]
    (𝒳 : S → Set (ι → ℝ)) {p : ℕ} (hp : Fintype.card S ≤ p) (A : Set (ι → ℝ)) :
    Optimization.quantileClosureStep 𝒳 p A = Set.univ := by
  ext x
  simp only [Optimization.mem_quantileClosureStep_iff, Set.mem_univ, iff_true]
  intro α
  rw [Optimization.scenarioQuantile_eq_iSup_minimalScenarioPartialCovers,
    minimalScenarioPartialCovers_eq_empty_of_card_le hp]
  simp

private lemma scenarioOptVal_anti_family {ι S : Type*} [Fintype ι]
    {𝒳₁ 𝒳₂ : S → Set (ι → ℝ)} (h𝒳 : ∀ s, 𝒳₁ s ⊆ 𝒳₂ s) (α : ι → ℝ) (A : Set (ι → ℝ))
    (s : S) :
    Optimization.scenarioOptVal 𝒳₂ α A s ≤ Optimization.scenarioOptVal 𝒳₁ α A s := by
  rw [Optimization.scenarioOptVal_def, Optimization.scenarioOptVal_def]
  exact biInf_mono (Set.inter_subset_inter_right A (h𝒳 s))

private lemma scenarioQuantile_anti_family {ι S : Type*} [Fintype ι] [Fintype S]
    {𝒳₁ 𝒳₂ : S → Set (ι → ℝ)} (h𝒳 : ∀ s, 𝒳₁ s ⊆ 𝒳₂ s) (p : ℕ) (α : ι → ℝ)
    (A : Set (ι → ℝ)) :
    Optimization.scenarioQuantile 𝒳₂ p α A ≤ Optimization.scenarioQuantile 𝒳₁ p α A := by
  rw [Optimization.scenarioQuantile_def, Optimization.scenarioQuantile_def]
  exact iInf₂_mono fun _ _ ↦ iSup₂_mono fun s _ ↦ scenarioOptVal_anti_family h𝒳 α A s

private lemma quantileClosureStep_mono_both {ι S : Type*} [Fintype ι] [Fintype S]
    {𝒳₁ 𝒳₂ : S → Set (ι → ℝ)} (h𝒳 : ∀ s, 𝒳₁ s ⊆ 𝒳₂ s) (p : ℕ)
    {A₁ A₂ : Set (ι → ℝ)} (hA : A₁ ⊆ A₂) :
    Optimization.quantileClosureStep 𝒳₁ p A₁ ⊆ Optimization.quantileClosureStep 𝒳₂ p A₂ := by
  intro x hx
  rw [Optimization.mem_quantileClosureStep_iff] at hx ⊢
  intro α
  exact (scenarioQuantile_anti_family h𝒳 p α A₂).trans
    ((Optimization.scenarioQuantile_anti_set 𝒳₁ p α hA).trans (hx α))

private lemma iteratedQuantileClosure_mono_family {ι S : Type*} [Fintype ι] [Fintype S]
    {𝒳₁ 𝒳₂ : S → Set (ι → ℝ)} (h𝒳 : ∀ s, 𝒳₁ s ⊆ 𝒳₂ s) (p : ℕ) (r : ℕ)
    (X : Set (ι → ℝ)) :
    Optimization.iteratedQuantileClosure 𝒳₁ p r X ⊆
      Optimization.iteratedQuantileClosure 𝒳₂ p r X := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Optimization.iteratedQuantileClosure_succ, Optimization.iteratedQuantileClosure_succ]
    exact quantileClosureStep_mono_both h𝒳 p ih

private lemma exists_min_max_scenarioQuantile {ι S : Type*} [Fintype ι] [Fintype S]
    (𝒳 : S → Set (ι → ℝ)) {p : ℕ} (hp : p < Fintype.card S) (α : ι → ℝ) (A : Set (ι → ℝ)) :
    ∃ S' ∈ Optimization.feasibleScenarioSubsets S p,
      (⨆ s ∈ S', Optimization.scenarioOptVal 𝒳 α A s) =
        Optimization.scenarioQuantile 𝒳 p α A ∧
      ∃ s ∈ S', Optimization.scenarioOptVal 𝒳 α A s =
        Optimization.scenarioQuantile 𝒳 p α A := by
  classical
  let g : Finset S → EReal := fun S' ↦ ⨆ s ∈ S', Optimization.scenarioOptVal 𝒳 α A s
  let F : Finset (Finset S) := Finset.univ.filter (fun S' ↦ Fintype.card S - p ≤ S'.card)
  have hF_ne : F.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨S'₀, hS'₀F, hmin⟩ := Finset.exists_min_image F g hF_ne
  have hS'₀_mem : S'₀ ∈ Optimization.feasibleScenarioSubsets S p :=
    Optimization.mem_feasibleScenarioSubsets_iff.mpr (Finset.mem_filter.mp hS'₀F).2
  have hg_eq : g S'₀ = Optimization.scenarioQuantile 𝒳 p α A := by
    rw [Optimization.scenarioQuantile_def]
    refine le_antisymm ?_ (iInf₂_le S'₀ hS'₀_mem)
    refine le_iInf₂ fun S' hS' ↦ hmin S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    exact Optimization.mem_feasibleScenarioSubsets_iff.mp hS'
  have hS'₀_ne : S'₀.Nonempty := by
    have hcard := Optimization.mem_feasibleScenarioSubsets_iff.mp hS'₀_mem
    exact Finset.card_pos.mp (by omega)
  obtain ⟨s₀, hs₀, hmax⟩ :=
    Finset.exists_max_image S'₀ (Optimization.scenarioOptVal 𝒳 α A) hS'₀_ne
  have hs₀_eq : Optimization.scenarioOptVal 𝒳 α A s₀ = g S'₀ :=
    le_antisymm (le_iSup₂ (f := fun s _ ↦ Optimization.scenarioOptVal 𝒳 α A s) s₀ hs₀)
      (iSup₂_le fun s hs ↦ hmax s hs)
  exact ⟨S'₀, hS'₀_mem, hg_eq, s₀, hs₀, hs₀_eq.trans hg_eq⟩

private lemma subsingleton_eq_affineLineEval {S : Type*} (Ω b : S → ℝ)
    (hinj : Function.Injective (fun s : S ↦ (Ω s, b s))) {s₁ s₂ : S} (hne : s₁ ≠ s₂) :
    {z : ℝ | affineLineEval (Ω s₁) (b s₁) z = affineLineEval (Ω s₂) (b s₂) z}.Subsingleton := by
  intro z₁ hz₁ z₂ hz₂
  simp only [Set.mem_ofPred_eq, affineLineEval_apply] at hz₁ hz₂
  by_cases hΩ : Ω s₁ = Ω s₂
  · have hb : b s₁ = b s₂ := by linarith [hΩ ▸ hz₁]
    exact False.elim (hne (hinj (Prod.ext hΩ hb)))
  · have hsub : (Ω s₁ - Ω s₂) * (z₁ - z₂) = 0 := by linarith
    rcases mul_eq_zero.mp hsub with h0 | hz
    · exact False.elim (hΩ (sub_eq_zero.mp h0))
    · exact sub_eq_zero.mp hz

/-! ### Geometric k-upper envelope graph equivalence -/

private lemma kUpperEnvelopeSet_subset_graph_aux {S : Type*} [Finite S] (Ω b : S → ℝ) (k : ℕ) :
    kUpperEnvelopeSet Ω b k ⊆ {pt : ℝ × ℝ | pt.2 = kUpperEnvelopeFun Ω b k pt.1} := by
  let _ : Fintype S := Fintype.ofFinite S
  rw [kUpperEnvelopeSet_def]
  refine closure_minimal ?_
    (isClosed_eq continuous_snd ((continuous_kUpperEnvelopeFun Ω b k).comp continuous_fst))
  rintro ⟨z, t⟩ ⟨hfam, hscore⟩
  simp only [Set.mem_ofPred_eq]
  obtain ⟨s₀, hs₀⟩ := (pointBelongsToLineFamily_iff Ω b (z, t)).mp hfam
  rw [upperLineScore_apply] at hscore
  dsimp at hs₀ hscore
  have hk1 : 1 ≤ k := by omega
  let Ugt : Set S := {s : S | t < affineLineEval (Ω s) (b s) z}
  let Uge : Set S := {s : S | t ≤ affineLineEval (Ω s) (b s) z}
  have hs₀_not : s₀ ∉ Ugt := by
    intro h
    change t < affineLineEval (Ω s₀) (b s₀) z at h
    linarith
  have hins_sub : insert s₀ Ugt ⊆ Uge := by
    intro s hs
    rcases Set.mem_insert_iff.mp hs with rfl | (hlt : t < affineLineEval (Ω s) (b s) z)
    · exact hs₀.le
    · exact hlt.le
  have hk_le_ge : k ≤ Uge.ncard := by
    have hcard_ins : (insert s₀ Ugt).ncard = k := by
      rw [Set.ncard_insert_of_notMem hs₀_not (Set.toFinite Ugt)]
      exact hscore
    exact hcard_ins ▸ Set.ncard_le_ncard hins_sub (Set.toFinite Uge)
  have hk2 : k ≤ Fintype.card S := by
    have hle_univ : Uge.ncard ≤ Fintype.card S := by
      simpa [Nat.card_eq_fintype_card] using Set.ncard_le_ncard (Set.subset_univ Uge)
    exact hk_le_ge.trans hle_univ
  have h1 : kUpperEnvelopeFun Ω b k z ≤ t :=
    (kUpperEnvelopeFun_le_iff Ω b hk1 hk2 z t).mpr (by omega)
  have h2 : t ≤ kUpperEnvelopeFun Ω b k z :=
    (le_kUpperEnvelopeFun_iff Ω b hk1 hk2 z t).mpr hk_le_ge
  exact le_antisymm h2 h1

private lemma kUpperEnvelopeSet_eq_graph_aux {S : Type*} [Fintype S] (Ω b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S)
    (hinj : Function.Injective (fun s : S ↦ (Ω s, b s))) :
    kUpperEnvelopeSet Ω b k = {pt : ℝ × ℝ | pt.2 = kUpperEnvelopeFun Ω b k pt.1} := by
  refine Set.Subset.antisymm (kUpperEnvelopeSet_subset_graph_aux Ω b k) ?_
  rintro ⟨z₀, t₀⟩ (rfl : t₀ = kUpperEnvelopeFun Ω b k z₀)
  rw [mem_kUpperEnvelopeSet_iff]
  let Bad : Set ℝ := ⋃ (s₁ : S) (s₂ : S) (_ : s₁ ≠ s₂),
    {z : ℝ | affineLineEval (Ω s₁) (b s₁) z = affineLineEval (Ω s₂) (b s₂) z}
  have hBad_fin : Bad.Finite :=
    Set.finite_iUnion fun s₁ ↦ Set.finite_iUnion fun s₂ ↦
      Set.finite_iUnion fun hne ↦ (subsingleton_eq_affineLineEval Ω b hinj hne).finite
  let seq : ℕ → ℝ := fun n ↦ z₀ + 1 / ((n : ℝ) + 1)
  have hseq_inj : Function.Injective seq := by
    intro m n hmn
    dsimp [seq] at hmn
    have hdiv : (1 : ℝ) / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := add_left_cancel hmn
    rw [one_div, one_div, inv_inj] at hdiv
    exact Nat.cast_injective (add_right_cancel hdiv)
  have hpre_fin : (seq ⁻¹' Bad).Finite := hBad_fin.preimage hseq_inj.injOn
  obtain ⟨N, hN⟩ := hpre_fin.bddAbove
  have hev_good : ∀ᶠ n : ℕ in Filter.atTop, seq n ∉ Bad :=
    Filter.eventually_atTop.mpr ⟨N + 1, fun n hn hmem ↦ by have := hN hmem; omega⟩
  have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds z₀) := by
    simpa [seq] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let g : ℝ → ℝ × ℝ := fun z ↦ (z, kUpperEnvelopeFun Ω b k z)
  have hg_cont : Continuous g := continuous_id.prodMk (continuous_kUpperEnvelopeFun Ω b k)
  refine mem_closure_of_tendsto (hg_cont.tendsto z₀ |>.comp hseq_tend) ?_
  filter_upwards [hev_good] with n hn_good
  simp only [Function.comp_apply, g]
  set z := seq n
  set t := kUpperEnvelopeFun Ω b k z
  refine ⟨pointBelongsToLineFamily_kUpperEnvelopeFun Ω b hk1 hk2 z, ?_⟩
  obtain ⟨s₀, hs₀⟩ := exists_eq_kUpperEnvelopeFun Ω b hk1 hk2 z
  have hs₀_t : t = affineLineEval (Ω s₀) (b s₀) z := hs₀
  have hUge_eq : {s : S | t ≤ affineLineEval (Ω s) (b s) z} =
      insert s₀ {s : S | t < affineLineEval (Ω s) (b s) z} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · intro hle
      rcases eq_or_ne s s₀ with rfl | hne
      · exact Or.inl rfl
      · refine Or.inr (lt_of_le_of_ne hle fun heq ↦ hn_good ?_)
        exact Set.mem_iUnion.mpr ⟨s₀, Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hne.symm,
          hs₀_t.symm.trans heq⟩⟩⟩
    · rintro (rfl | hlt)
      · exact hs₀_t.le
      · exact hlt.le
  have hs₀_not : s₀ ∉ {s : S | t < affineLineEval (Ω s) (b s) z} := by
    intro h
    change t < affineLineEval (Ω s₀) (b s₀) z at h
    linarith
  have hk_le : k ≤ upperLineScore Ω b (z, t) + 1 := by
    have hge := (le_kUpperEnvelopeFun_iff Ω b hk1 hk2 z t).mp le_rfl
    rw [hUge_eq, Set.ncard_insert_of_notMem hs₀_not (Set.toFinite _),
      ← upperLineScore_apply Ω b (z, t)] at hge
    exact hge
  have hlt_k : upperLineScore Ω b (z, t) < k := upperLineScore_kUpperEnvelopeFun_lt Ω b hk1 hk2 z
  omega

namespace RankOneJCCPProblem

/-! ### 1. Feasible scenario subsets, minimal partial covers, and conjunctive normal form -/

section ScenarioCovers
variable {ι J S : Type*} [Fintype S]

/-- Collection `𝒮^F` of feasible scenario subsets of `S` for problem `P`. -/
def feasibleScenarioSubsets (P : RankOneJCCPProblem ι J S) : Set (Finset S) :=
  Optimization.feasibleScenarioSubsets S P.p

theorem feasibleScenarioSubsets_def (P : RankOneJCCPProblem ι J S) :
    P.feasibleScenarioSubsets = Optimization.feasibleScenarioSubsets S P.p := by rfl

@[simp, grind =]
theorem mem_feasibleScenarioSubsets_iff (P : RankOneJCCPProblem ι J S) (S' : Finset S) :
    S' ∈ P.feasibleScenarioSubsets ↔ Fintype.card S - P.p ≤ S'.card := by
  rw [feasibleScenarioSubsets_def, Optimization.mem_feasibleScenarioSubsets_iff]

theorem feasibleScenarioSubsets_eq (P : RankOneJCCPProblem ι J S) :
    P.feasibleScenarioSubsets = {S' : Finset S | Fintype.card S - P.p ≤ S'.card} := by
  rw [feasibleScenarioSubsets_def, Optimization.feasibleScenarioSubsets_def]

/-- `S''` is a partial covering subset for `P` if it intersects every feasible scenario subset in
`P.feasibleScenarioSubsets`. -/
def IsPartialCover (P : RankOneJCCPProblem ι J S) (S'' : Finset S) : Prop :=
  Optimization.IsScenarioPartialCover P.p S''

theorem isPartialCover_def (P : RankOneJCCPProblem ι J S) :
    P.IsPartialCover = Optimization.IsScenarioPartialCover P.p := by rfl

@[simp, grind =]
theorem isPartialCover_iff (P : RankOneJCCPProblem ι J S) (S'' : Finset S) :
    P.IsPartialCover S'' ↔
      ∀ S' ∈ Optimization.feasibleScenarioSubsets S P.p,
        ((S' : Set S) ∩ (S'' : Set S)).Nonempty :=
  Optimization.isScenarioPartialCover_iff

theorem isPartialCover_iff_card (P : RankOneJCCPProblem ι J S) (S'' : Finset S) :
    P.IsPartialCover S'' ↔ P.p + 1 ≤ S''.card :=
  Optimization.isScenarioPartialCover_iff_card

/-- `S''` is a minimal partial covering subset for `P` if it is a partial cover and contains no
proper partial covering subset. -/
def IsMinimalPartialCover (P : RankOneJCCPProblem ι J S) (S'' : Finset S) : Prop :=
  Optimization.IsMinimalScenarioPartialCover P.p S''

theorem isMinimalPartialCover_def (P : RankOneJCCPProblem ι J S) :
    P.IsMinimalPartialCover = Optimization.IsMinimalScenarioPartialCover P.p := by rfl

@[simp, grind =]
theorem isMinimalPartialCover_iff (P : RankOneJCCPProblem ι J S) (S'' : Finset S) :
    P.IsMinimalPartialCover S'' ↔
      P.IsPartialCover S'' ∧ ¬ ∃ T : Finset S, P.IsPartialCover T ∧ T ⊂ S'' :=
  Optimization.isMinimalScenarioPartialCover_iff

theorem isMinimalPartialCover_iff_card (P : RankOneJCCPProblem ι J S) (S'' : Finset S) :
    P.IsMinimalPartialCover S'' ↔ S''.card = P.p + 1 := by
  rw [isMinimalPartialCover_def, ← Optimization.mem_minimalScenarioPartialCovers_iff,
    Optimization.minimalScenarioPartialCovers_eq_card]
  rfl

/-- Collection `𝒮^C` of minimal partial covering subsets of `S` for problem `P`. -/
def minimalPartialCovers (P : RankOneJCCPProblem ι J S) : Set (Finset S) :=
  Optimization.minimalScenarioPartialCovers S P.p

theorem minimalPartialCovers_def (P : RankOneJCCPProblem ι J S) :
    P.minimalPartialCovers = Optimization.minimalScenarioPartialCovers S P.p := by rfl

@[simp, grind =]
theorem mem_minimalPartialCovers_iff (P : RankOneJCCPProblem ι J S) (S'' : Finset S) :
    S'' ∈ P.minimalPartialCovers ↔ P.IsMinimalPartialCover S'' := by
  rw [minimalPartialCovers_def, isMinimalPartialCover_def,
    Optimization.mem_minimalScenarioPartialCovers_iff]

/-- Under equal scenario weights, minimal partial covering subsets are precisely subsets of
cardinality `P.p + 1`. -/
theorem minimalPartialCovers_eq_card (P : RankOneJCCPProblem ι J S) :
    P.minimalPartialCovers = {S'' : Finset S | S''.card = P.p + 1} := by
  rw [minimalPartialCovers_def, Optimization.minimalScenarioPartialCovers_eq_card]

end ScenarioCovers

section JointCNF
variable {ι J S : Type*} [Fintype ι] [Fintype S]

/-- Bridge identifying `P.feasibleRegion` with `Optimization.saaFeasibleRegion`. -/
theorem feasibleRegion_eq_saaFeasibleRegion (P : RankOneJCCPProblem ι J S) :
    P.feasibleRegion = Optimization.saaFeasibleRegion P.X P.scenarioSet P.p := by
  ext x
  rw [P.mem_feasibleRegion_iff, Optimization.mem_saaFeasibleRegion_iff_ncard_compl_le]

/-- Disjunctive representation of `P.feasibleRegion` over feasible scenario subsets. -/
theorem feasibleRegion_eq_biUnion_feasibleScenarioSubsets (P : RankOneJCCPProblem ι J S) :
    P.feasibleRegion =
      ⋃ S' ∈ Optimization.feasibleScenarioSubsets S P.p,
        (P.X ∩ ⋂ s ∈ S', P.scenarioSet s) := by
  rw [P.feasibleRegion_eq_saaFeasibleRegion, Optimization.saaFeasibleRegion_def]

omit [Fintype S] in
/-- Compactness of `P.feasibleRegion` when `P.X` is compact. -/
theorem isCompact_feasibleRegion [Finite S] (P : RankOneJCCPProblem ι J S) (hX : IsCompact P.X) :
    IsCompact P.feasibleRegion := by
  let _ : Fintype S := Fintype.ofFinite S
  rw [P.feasibleRegion_eq_saaFeasibleRegion]
  exact Optimization.isCompact_saaFeasibleRegion hX P.isClosed_scenarioSet P.p

/-- Conjunctive normal form of `P.feasibleRegion` over minimal scenario partial covers. -/
theorem feasibleRegion_eq_iInter_minimalCovers (P : RankOneJCCPProblem ι J S)
    (hp : P.p < Fintype.card S) :
    P.feasibleRegion =
      ⋂ S'' ∈ Optimization.minimalScenarioPartialCovers S P.p,
        ⋃ s ∈ S'', (P.X ∩ P.scenarioSet s) := by
  rw [P.feasibleRegion_eq_saaFeasibleRegion]
  exact Optimization.saaFeasibleRegion_eq_iInter_minimalScenarioPartialCovers
    P.X P.scenarioSet hp

end JointCNF

/-! ### 2. Single-row relaxation, conjunctive normal form, and upper-envelope equivalence -/

section SingleRowChance
variable {ι J S : Type*} [Fintype ι]

/-- Feasibility of `x` for the single-row probabilistic chance constraint associated with row `j`
at risk tolerance `ε` under measure `μ`. -/
def IsRowChanceFeasible [MeasurableSpace S] (P : RankOneJCCPProblem ι J S)
    (μ : MeasureTheory.Measure S) (j : J) (ε : ℝ) (x : ι → ℝ) : Prop :=
  x ∈ P.X ∧ ENNReal.ofReal (1 - ε) ≤ μ {s : S | P.rowVec j s ⬝ᵥ x ≤ P.b j s}

theorem isRowChanceFeasible_def [MeasurableSpace S] (P : RankOneJCCPProblem ι J S)
    (μ : MeasureTheory.Measure S) (j : J) (ε : ℝ) :
    P.IsRowChanceFeasible μ j ε = fun x ↦
      x ∈ P.X ∧ ENNReal.ofReal (1 - ε) ≤ μ {s : S | P.rowVec j s ⬝ᵥ x ≤ P.b j s} := by rfl

@[simp, grind =]
theorem isRowChanceFeasible_iff [MeasurableSpace S] (P : RankOneJCCPProblem ι J S)
    (μ : MeasureTheory.Measure S) (j : J) (ε : ℝ) (x : ι → ℝ) :
    P.IsRowChanceFeasible μ j ε x ↔
      x ∈ P.X ∧ ENNReal.ofReal (1 - ε) ≤ μ {s : S | P.rowVec j s ⬝ᵥ x ≤ P.b j s} := by rfl

/-- Characterization of single-row probabilistic feasibility via `P.rowScenarioSet j`. -/
theorem isRowChanceFeasible_iff_rowScenarioSet [MeasurableSpace S] (P : RankOneJCCPProblem ι J S)
    (μ : MeasureTheory.Measure S) (j : J) (ε : ℝ) (x : ι → ℝ) :
    P.IsRowChanceFeasible μ j ε x ↔
      x ∈ P.X ∧ ENNReal.ofReal (1 - ε) ≤ μ {s : S | x ∈ P.rowScenarioSet j s} := by
  rw [isRowChanceFeasible_iff]
  have hset : {s : S | P.rowVec j s ⬝ᵥ x ≤ P.b j s} = {s : S | x ∈ P.rowScenarioSet j s} := by
    ext s
    simp only [Set.mem_ofPred_eq, rowVec_dotProduct, mem_rowScenarioSet_iff]
    rw [dotProduct_comm (P.aZero j) x]
    constructor <;> intro h <;> linarith
  rw [hset]

/-- Every joint chance-feasible solution satisfies each single-row chance-constrained
relaxation. -/
theorem isRowChanceFeasible_of_isJCCPFeasible [MeasurableSpace S] (P : RankOneJCCPProblem ι J S)
    {μ : MeasureTheory.Measure S} {ε : ℝ} {x : ι → ℝ}
    (hx : IsJCCPFeasible μ P.X P.rowVec P.b ε x) (j : J) :
    P.IsRowChanceFeasible μ j ε x := by
  have hsccp := hx.isSCCPFeasible (εJ := fun _ ↦ ε) (fun _ ↦ le_rfl)
  rw [isSCCPFeasible_iff] at hsccp
  exact (isRowChanceFeasible_iff P μ j ε x).mpr ⟨hsccp.1, hsccp.2 j⟩

/-- Upper-envelope region `𝒰_j = {x ∈ X | U_j^{p+1}(â_j ⬝ᵥ x) ≤ -(x ⬝ᵥ a_j^0)}` for row `j`. -/
noncomputable def upperEnvelopeRegion (P : RankOneJCCPProblem ι J S) (j : J) : Set (ι → ℝ) :=
  {x ∈ P.X | kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) (P.aHat j ⬝ᵥ x) ≤ -(x ⬝ᵥ P.aZero j)}

theorem upperEnvelopeRegion_def (P : RankOneJCCPProblem ι J S) :
    P.upperEnvelopeRegion = fun j ↦
      {x ∈ P.X |
        kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) (P.aHat j ⬝ᵥ x) ≤ -(x ⬝ᵥ P.aZero j)} := by rfl

@[simp, grind =]
theorem mem_upperEnvelopeRegion_iff (P : RankOneJCCPProblem ι J S) (j : J) (x : ι → ℝ) :
    x ∈ P.upperEnvelopeRegion j ↔
      x ∈ P.X ∧ kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) (P.aHat j ⬝ᵥ x) ≤ -(x ⬝ᵥ P.aZero j) :=
  by rfl

/-- Closedness of `P.upperEnvelopeRegion j` when `P.X` is closed and `S` is finite. -/
theorem isClosed_upperEnvelopeRegion [Finite S] (P : RankOneJCCPProblem ι J S) (j : J)
    (hX : IsClosed P.X) : IsClosed (P.upperEnvelopeRegion j) := by
  rw [upperEnvelopeRegion_def]
  have h1 : Continuous (fun x : ι → ℝ ↦
      kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) (P.aHat j ⬝ᵥ x)) :=
    (continuous_kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1)).comp
      (Continuous.dotProduct continuous_const continuous_id)
  have h2 : Continuous (fun x : ι → ℝ ↦ -(x ⬝ᵥ P.aZero j)) :=
    (Continuous.dotProduct continuous_id continuous_const).neg
  exact hX.inter (isClosed_le h1 h2)

end SingleRowChance

section SingleRowEnvelopeEquiv
variable {ι J S : Type*} [Fintype ι] [Fintype S]

/-- Equivalence between single-row probabilistic feasibility under a uniform discrete distribution
on `S` and membership in `P.rowFeasibleRegion j`. -/
theorem isRowChanceFeasible_iff_mem_rowFeasibleRegion [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : RankOneJCCPProblem ι J S) (μ : MeasureTheory.Measure S)
    (hμ : ∀ s : S, μ {s} = (Fintype.card S : ℝ≥0∞)⁻¹) (j : J)
    {ε : ℝ} (hε : 0 ≤ ε) (hp : P.p = violationBudget ε (Fintype.card S)) (x : ι → ℝ) :
    P.IsRowChanceFeasible μ j ε x ↔ x ∈ P.rowFeasibleRegion j := by
  let Q : SAAMIPProblem ι Unit S :=
    { f := P.f, X := P.X, a := fun _ ↦ P.rowVec j, b := fun _ ↦ P.b j, p := P.p }
  have hjccp : P.IsRowChanceFeasible μ j ε x ↔ IsJCCPFeasible μ Q.X Q.a Q.b ε x := by
    simp [isRowChanceFeasible_iff, isJCCPFeasible_iff, Q]
  have hscen : ∀ s : S, Q.scenarioSet s = P.rowScenarioSet j s := by
    intro s
    ext y
    simp only [SAAMIPProblem.mem_scenarioSet_iff, Unique.forall_iff, mem_rowScenarioSet_iff, Q,
      rowVec_dotProduct]
    rw [dotProduct_comm (P.aZero j) y]
    constructor <;> intro h <;> linarith
  have hfeas : Q.feasibleRegion = P.rowFeasibleRegion j := by
    ext y
    simp [SAAMIPProblem.mem_feasibleRegion_iff, mem_rowFeasibleRegion_iff, hscen, Q]
  rw [hjccp, Q.isJCCPFeasible_iff_mem_feasibleRegion μ hμ hε hp x, hfeas]

/-- Set-level equality between the uniform-sample single-row chance-constrained feasible set and
`P.rowFeasibleRegion j`. -/
theorem setOf_isRowChanceFeasible_eq_rowFeasibleRegion [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : RankOneJCCPProblem ι J S) (μ : MeasureTheory.Measure S)
    (hμ : ∀ s : S, μ {s} = (Fintype.card S : ℝ≥0∞)⁻¹) (j : J)
    {ε : ℝ} (hε : 0 ≤ ε) (hp : P.p = violationBudget ε (Fintype.card S)) :
    {x : ι → ℝ | P.IsRowChanceFeasible μ j ε x} = P.rowFeasibleRegion j := by
  ext x
  exact P.isRowChanceFeasible_iff_mem_rowFeasibleRegion μ hμ j hε hp x

/-- Bridge identifying `P.rowFeasibleRegion j` with `Optimization.saaFeasibleRegion`. -/
theorem rowFeasibleRegion_eq_saaFeasibleRegion (P : RankOneJCCPProblem ι J S) (j : J) :
    P.rowFeasibleRegion j = Optimization.saaFeasibleRegion P.X (P.rowScenarioSet j) P.p := by
  ext x
  rw [P.mem_rowFeasibleRegion_iff, Optimization.mem_saaFeasibleRegion_iff_ncard_compl_le]

/-- Disjunctive representation of `P.rowFeasibleRegion j` over feasible scenario subsets. -/
theorem rowFeasibleRegion_eq_biUnion_feasibleScenarioSubsets (P : RankOneJCCPProblem ι J S)
    (j : J) :
    P.rowFeasibleRegion j =
      ⋃ S' ∈ Optimization.feasibleScenarioSubsets S P.p,
        (P.X ∩ ⋂ s ∈ S', P.rowScenarioSet j s) := by
  rw [P.rowFeasibleRegion_eq_saaFeasibleRegion j, Optimization.saaFeasibleRegion_def]

omit [Fintype S] in
/-- Compactness of `P.rowFeasibleRegion j` when `P.X` is compact. -/
theorem isCompact_rowFeasibleRegion [Finite S] (P : RankOneJCCPProblem ι J S) (j : J)
    (hX : IsCompact P.X) : IsCompact (P.rowFeasibleRegion j) := by
  let _ : Fintype S := Fintype.ofFinite S
  rw [P.rowFeasibleRegion_eq_saaFeasibleRegion j]
  exact Optimization.isCompact_saaFeasibleRegion hX (P.isClosed_rowScenarioSet j) P.p

/-- Conjunctive normal form of `P.rowFeasibleRegion j` over minimal scenario partial covers. -/
theorem rowFeasibleRegion_eq_iInter_minimalCovers (P : RankOneJCCPProblem ι J S) (j : J)
    (hp : P.p < Fintype.card S) :
    P.rowFeasibleRegion j =
      ⋂ S'' ∈ Optimization.minimalScenarioPartialCovers S P.p,
        ⋃ s ∈ S'', (P.X ∩ P.rowScenarioSet j s) := by
  rw [P.rowFeasibleRegion_eq_saaFeasibleRegion j]
  exact Optimization.saaFeasibleRegion_eq_iInter_minimalScenarioPartialCovers
    P.X (P.rowScenarioSet j) hp

/-- Combined disjunctive and conjunctive representations of `P.rowFeasibleRegion j`. -/
theorem rowFeasibleRegion_biUnion_eq_iInter_minimalCovers (P : RankOneJCCPProblem ι J S) (j : J)
    (hp : P.p < Fintype.card S) :
    (⋃ S' ∈ Optimization.feasibleScenarioSubsets S P.p,
        (P.X ∩ ⋂ s ∈ S', P.rowScenarioSet j s)) =
      ⋂ S'' ∈ Optimization.minimalScenarioPartialCovers S P.p,
        ⋃ s ∈ S'', (P.X ∩ P.rowScenarioSet j s) := by
  rw [← P.rowFeasibleRegion_eq_biUnion_feasibleScenarioSubsets j,
    P.rowFeasibleRegion_eq_iInter_minimalCovers j hp]

/-- Equality `𝒰_j = ℱℛ_j` between the `(p + 1)`-upper-envelope region and the single-row feasible
region. -/
theorem upperEnvelopeRegion_eq_rowFeasibleRegion (P : RankOneJCCPProblem ι J S) (j : J)
    (hp : P.p < Fintype.card S) :
    P.upperEnvelopeRegion j = P.rowFeasibleRegion j := by
  have hk1 : 1 ≤ P.p + 1 := by omega
  have hk2 : P.p + 1 ≤ Fintype.card S := by omega
  have hviol_eq : ∀ x : ι → ℝ,
      {s : S | -(x ⬝ᵥ P.aZero j) < affineLineEval (P.Ω j s) (P.b j s) (P.aHat j ⬝ᵥ x)} =
        {s : S | x ∉ P.rowScenarioSet j s} := by
    intro x
    ext s
    simp only [Set.mem_ofPred_eq, affineLineEval_apply, mem_rowScenarioSet_iff, not_le]
    constructor <;> intro h <;> linarith
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    rcases (mem_upperEnvelopeRegion_iff P j x).mp hx with ⟨hxX, hU⟩
    rw [kUpperEnvelopeFun_le_iff (P.Ω j) (P.b j) hk1 hk2, hviol_eq x] at hU
    rw [P.rowFeasibleRegion_eq_iInter_minimalCovers j hp]
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
    intro S'' hS''
    rw [Optimization.minimalScenarioPartialCovers_eq_card, Set.mem_ofPred_eq] at hS''
    by_contra! hnone
    have hsub : (S'' : Set S) ⊆ {s : S | x ∉ P.rowScenarioSet j s} :=
      fun s hs ↦ hnone s hs hxX
    have hcard_le : P.p + 1 ≤ Set.ncard {s : S | x ∉ P.rowScenarioSet j s} := by
      have hc : (S'' : Set S).ncard = P.p + 1 := by rwa [Set.ncard_coe_finset]
      exact hc ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  · intro x hx
    rcases (mem_rowFeasibleRegion_iff P j x).mp hx with ⟨hxX, hcard⟩
    rw [mem_upperEnvelopeRegion_iff]
    refine ⟨hxX, ?_⟩
    rw [kUpperEnvelopeFun_le_iff (P.Ω j) (P.b j) hk1 hk2, hviol_eq x]
    omega

/-- Every jointly feasible point belongs to `P.upperEnvelopeRegion j` for every row `j`. -/
theorem feasibleRegion_subset_iInter_upperEnvelopeRegion (P : RankOneJCCPProblem ι J S)
    (hp : P.p < Fintype.card S) :
    P.feasibleRegion ⊆ ⋂ j : J, P.upperEnvelopeRegion j := by
  refine P.feasibleRegion_subset_iInter_rowFeasibleRegion.trans (Set.iInter_mono fun j ↦ ?_)
  rw [P.upperEnvelopeRegion_eq_rowFeasibleRegion j hp]

/-- Geometric `kUpperEnvelopeSet` characterization of `P.upperEnvelopeRegion j` when scenario
lines for row `j` are distinct. -/
theorem upperEnvelopeRegion_eq_kUpperEnvelopeSet (P : RankOneJCCPProblem ι J S) (j : J)
    (hp : P.p < Fintype.card S)
    (hinj : Function.Injective (fun s : S ↦ (P.Ω j s, P.b j s))) :
    P.upperEnvelopeRegion j =
      {x ∈ P.X | ∃ t : ℝ,
        (P.aHat j ⬝ᵥ x, t) ∈ kUpperEnvelopeSet (P.Ω j) (P.b j) (P.p + 1) ∧
          t ≤ -(x ⬝ᵥ P.aZero j)} := by
  have hk1 : 1 ≤ P.p + 1 := by omega
  have hk2 : P.p + 1 ≤ Fintype.card S := by omega
  ext x
  simp [mem_upperEnvelopeRegion_iff, kUpperEnvelopeSet_eq_graph_aux (P.Ω j) (P.b j) hk1 hk2 hinj]

/-- Geometric `kUpperEnvelopeSet` characterization of `P.rowFeasibleRegion j` when scenario lines
for row `j` are distinct. -/
theorem rowFeasibleRegion_eq_kUpperEnvelopeSet (P : RankOneJCCPProblem ι J S) (j : J)
    (hp : P.p < Fintype.card S)
    (hinj : Function.Injective (fun s : S ↦ (P.Ω j s, P.b j s))) :
    P.rowFeasibleRegion j =
      {x ∈ P.X | ∃ t : ℝ,
        (P.aHat j ⬝ᵥ x, t) ∈ kUpperEnvelopeSet (P.Ω j) (P.b j) (P.p + 1) ∧
          t ≤ -(x ⬝ᵥ P.aZero j)} := by
  rw [← P.upperEnvelopeRegion_eq_rowFeasibleRegion j hp,
    P.upperEnvelopeRegion_eq_kUpperEnvelopeSet j hp hinj]

end SingleRowEnvelopeEquiv

/-! ### 3. Joint quantile cuts, iterated quantile closures, and Hausdorff convergence -/

section JointQuantileCuts
variable {ι J S : Type*} [Fintype ι]

/-- Joint scenario optimal value `γ^α_s(A) = inf {α ⬝ᵥ x | x ∈ A ∩ 𝒳_s}` in `EReal`. -/
noncomputable def gammaScenario (P : RankOneJCCPProblem ι J S) (α : ι → ℝ) (A : Set (ι → ℝ))
    (s : S) : EReal :=
  Optimization.scenarioOptVal P.scenarioSet α A s

theorem gammaScenario_def (P : RankOneJCCPProblem ι J S) :
    P.gammaScenario = Optimization.scenarioOptVal P.scenarioSet := by rfl

@[simp, grind =]
theorem gammaScenario_apply (P : RankOneJCCPProblem ι J S) (α : ι → ℝ) (A : Set (ι → ℝ))
    (s : S) :
    P.gammaScenario α A s = ⨅ x ∈ A ∩ P.scenarioSet s, ((α ⬝ᵥ x : ℝ) : EReal) := by
  rw [gammaScenario_def, Optimization.scenarioOptVal_def]

/-- Minimum attainment for `P.gammaScenario α A s` when `A` is compact and `A ∩ 𝒳_s` is
nonempty. -/
theorem exists_mem_eq_gammaScenario (P : RankOneJCCPProblem ι J S) (α : ι → ℝ)
    {A : Set (ι → ℝ)} (hA : IsCompact A) {s : S} (hne : (A ∩ P.scenarioSet s).Nonempty) :
    ∃ x₀ ∈ A ∩ P.scenarioSet s, ((α ⬝ᵥ x₀ : ℝ) : EReal) = P.gammaScenario α A s :=
  Optimization.exists_mem_eq_scenarioOptVal α hA (P.isClosed_scenarioSet s) hne

/-- Real-valued `sInf` representation of `P.gammaScenario α A s` when `A` is compact and
`A ∩ 𝒳_s` is nonempty. -/
theorem gammaScenario_eq_coe_sInf (P : RankOneJCCPProblem ι J S) (α : ι → ℝ)
    {A : Set (ι → ℝ)} (hA : IsCompact A) {s : S} (hne : (A ∩ P.scenarioSet s).Nonempty) :
    P.gammaScenario α A s =
      ((sInf ((fun x ↦ α ⬝ᵥ x) '' (A ∩ P.scenarioSet s)) : ℝ) : EReal) :=
  Optimization.scenarioOptVal_eq_coe_sInf α hA (P.isClosed_scenarioSet s) hne

end JointQuantileCuts

section JointQuantileClosures
variable {ι J S : Type*} [Fintype ι] [Fintype S]

/-- Joint `(1 - ε)`-quantile value `γ^α_q(A)` across feasible scenario subsets. -/
noncomputable def gammaQuantile (P : RankOneJCCPProblem ι J S) (α : ι → ℝ)
    (A : Set (ι → ℝ)) : EReal :=
  Optimization.scenarioQuantile P.scenarioSet P.p α A

theorem gammaQuantile_def (P : RankOneJCCPProblem ι J S) :
    P.gammaQuantile = Optimization.scenarioQuantile P.scenarioSet P.p := by rfl

theorem gammaQuantile_apply (P : RankOneJCCPProblem ι J S) (α : ι → ℝ) (A : Set (ι → ℝ)) :
    P.gammaQuantile α A =
      ⨅ S' ∈ Optimization.feasibleScenarioSubsets S P.p, ⨆ s ∈ S', P.gammaScenario α A s := by
  rw [gammaQuantile_def, Optimization.scenarioQuantile_def, gammaScenario_def]

/-- Minimax representation of `P.gammaQuantile α A` over minimal scenario partial covers. -/
theorem gammaQuantile_eq_iSup_minimalCovers (P : RankOneJCCPProblem ι J S) (α : ι → ℝ)
    (A : Set (ι → ℝ)) :
    P.gammaQuantile α A =
      ⨆ S'' ∈ Optimization.minimalScenarioPartialCovers S P.p,
        ⨅ s ∈ S'', P.gammaScenario α A s := by
  rw [gammaQuantile_def, Optimization.scenarioQuantile_eq_iSup_minimalScenarioPartialCovers,
    gammaScenario_def]

/-- Finite min-max attainment of `P.gammaQuantile α A` by a feasible scenario subset `S'` and a
scenario `s ∈ S'` when `P.p < Fintype.card S`. -/
theorem exists_mem_eq_gammaQuantile (P : RankOneJCCPProblem ι J S) (hp : P.p < Fintype.card S)
    (α : ι → ℝ) (A : Set (ι → ℝ)) :
    ∃ S' ∈ Optimization.feasibleScenarioSubsets S P.p,
      (⨆ s ∈ S', P.gammaScenario α A s) = P.gammaQuantile α A ∧
      ∃ s ∈ S', P.gammaScenario α A s = P.gammaQuantile α A :=
  exists_min_max_scenarioQuantile P.scenarioSet hp α A

/-- Half-space joint quantile cut `{x | γ^α_q(A) ≤ α ⬝ᵥ x}` in direction `α`. -/
def quantileCut (P : RankOneJCCPProblem ι J S) (α : ι → ℝ) (A : Set (ι → ℝ)) : Set (ι → ℝ) :=
  Optimization.quantileCutSet P.scenarioSet P.p α A

theorem quantileCut_def (P : RankOneJCCPProblem ι J S) :
    P.quantileCut = Optimization.quantileCutSet P.scenarioSet P.p := by rfl

@[simp, grind =]
theorem mem_quantileCut_iff (P : RankOneJCCPProblem ι J S) (α : ι → ℝ) (A : Set (ι → ℝ))
    (x : ι → ℝ) :
    x ∈ P.quantileCut α A ↔ P.gammaQuantile α A ≤ ((α ⬝ᵥ x : ℝ) : EReal) := by
  rw [quantileCut_def, Optimization.mem_quantileCutSet_iff, gammaQuantile_def]

theorem convex_quantileCut (P : RankOneJCCPProblem ι J S) (α : ι → ℝ) (A : Set (ι → ℝ)) :
    Convex ℝ (P.quantileCut α A) :=
  Optimization.convex_quantileCutSet P.scenarioSet P.p α A

theorem isClosed_quantileCut (P : RankOneJCCPProblem ι J S) (α : ι → ℝ) (A : Set (ι → ℝ)) :
    IsClosed (P.quantileCut α A) :=
  Optimization.isClosed_quantileCutSet P.scenarioSet P.p α A

/-- First joint quantile closure `X^1 = ⋂ α, P.quantileCut α P.X`. -/
def firstQuantileClosure (P : RankOneJCCPProblem ι J S) : Set (ι → ℝ) :=
  Optimization.quantileClosureStep P.scenarioSet P.p P.X

theorem firstQuantileClosure_def (P : RankOneJCCPProblem ι J S) :
    P.firstQuantileClosure = Optimization.quantileClosureStep P.scenarioSet P.p P.X := by rfl

theorem firstQuantileClosure_eq_iInter (P : RankOneJCCPProblem ι J S) :
    P.firstQuantileClosure = ⋂ α : ι → ℝ, P.quantileCut α P.X := by
  rw [firstQuantileClosure_def, Optimization.quantileClosureStep_def, quantileCut_def]

@[simp, grind =]
theorem mem_firstQuantileClosure_iff (P : RankOneJCCPProblem ι J S) (x : ι → ℝ) :
    x ∈ P.firstQuantileClosure ↔ ∀ α : ι → ℝ, P.gammaQuantile α P.X ≤ ((α ⬝ᵥ x : ℝ) : EReal) := by
  rw [firstQuantileClosure_def, Optimization.mem_quantileClosureStep_iff, gammaQuantile_def]

/-- `r`-th round joint quantile closure `X^r` of `P.X` (`X^0 = P.X`). -/
def quantileClosure (P : RankOneJCCPProblem ι J S) (r : ℕ) : Set (ι → ℝ) :=
  Optimization.iteratedQuantileClosure P.scenarioSet P.p r P.X

theorem quantileClosure_def (P : RankOneJCCPProblem ι J S) :
    P.quantileClosure = fun r ↦ Optimization.iteratedQuantileClosure P.scenarioSet P.p r P.X := by
  rfl

theorem quantileClosure_apply (P : RankOneJCCPProblem ι J S) (r : ℕ) :
    P.quantileClosure r = Optimization.iteratedQuantileClosure P.scenarioSet P.p r P.X := by rfl

@[simp, grind =]
theorem quantileClosure_zero (P : RankOneJCCPProblem ι J S) :
    P.quantileClosure 0 = P.X := by
  rw [quantileClosure_apply, Optimization.iteratedQuantileClosure_zero]

theorem quantileClosure_one (P : RankOneJCCPProblem ι J S) :
    P.quantileClosure 1 = P.firstQuantileClosure := by
  rw [quantileClosure_apply, Optimization.iteratedQuantileClosure_one, firstQuantileClosure_def]

theorem quantileClosure_succ_eq_iInter (P : RankOneJCCPProblem ι J S) (r : ℕ) :
    P.quantileClosure (r + 1) = ⋂ α : ι → ℝ, P.quantileCut α (P.quantileClosure r) := by
  rw [quantileClosure_apply, quantileClosure_apply, Optimization.iteratedQuantileClosure_succ,
    Optimization.quantileClosureStep_def, quantileCut_def]

theorem quantileClosure_eq_iInter_of_pos (P : RankOneJCCPProblem ι J S) {r : ℕ} (hr : 1 ≤ r) :
    P.quantileClosure r = ⋂ α : ι → ℝ, P.quantileCut α (P.quantileClosure (r - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simpa using P.quantileClosure_succ_eq_iInter k

/-- Conjunctive convex-hull representation of the first joint quantile closure `X^1`. -/
theorem firstQuantileClosure_eq_iInter_convexHull (P : RankOneJCCPProblem ι J S)
    (hX : IsCompact P.X) :
    P.firstQuantileClosure =
      ⋂ S'' ∈ Optimization.minimalScenarioPartialCovers S P.p,
        convexHull ℝ (⋃ s ∈ S'', (P.X ∩ P.scenarioSet s)) := by
  rw [firstQuantileClosure_def]
  exact Optimization.quantileClosureStep_eq_iInter_convexHull P.p hX P.isClosed_scenarioSet

/-- Conjunctive convex-hull representation of `(r + 1)`-th joint quantile closure `X^{r+1}`. -/
theorem quantileClosure_succ_eq_iInter_convexHull (P : RankOneJCCPProblem ι J S)
    (hX : IsCompact P.X) (r : ℕ) :
    P.quantileClosure (r + 1) =
      ⋂ S'' ∈ Optimization.minimalScenarioPartialCovers S P.p,
        convexHull ℝ (⋃ s ∈ S'', (P.quantileClosure r ∩ P.scenarioSet s)) := by
  rcases lt_or_ge P.p (Fintype.card S) with hp | hp
  · rw [quantileClosure_apply, quantileClosure_apply]
    exact Optimization.iteratedQuantileClosure_succ_eq_iInter_convexHull
      hp hX P.isClosed_scenarioSet r
  · rw [quantileClosure_apply, Optimization.iteratedQuantileClosure_succ,
      quantileClosureStep_eq_univ_of_card_le P.scenarioSet hp,
      minimalScenarioPartialCovers_eq_empty_of_card_le hp]
    simp

/-- Conjunctive convex-hull representation of `P.quantileClosure r` for every positive round
`1 ≤ r` (including all `r ≥ 2`). -/
theorem quantileClosure_eq_iInter_convexHull (P : RankOneJCCPProblem ι J S)
    (hX : IsCompact P.X) {r : ℕ} (hr : 1 ≤ r) :
    P.quantileClosure r =
      ⋂ S'' ∈ Optimization.minimalScenarioPartialCovers S P.p,
        convexHull ℝ (⋃ s ∈ S'', (P.quantileClosure (r - 1) ∩ P.scenarioSet s)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simpa using P.quantileClosure_succ_eq_iInter_convexHull hX k

/-- Limit joint quantile closure `X̄ = ⋂ r : ℕ, X^r`. -/
def limitQuantileClosure (P : RankOneJCCPProblem ι J S) : Set (ι → ℝ) :=
  ⋂ r : ℕ, P.quantileClosure r

theorem limitQuantileClosure_def (P : RankOneJCCPProblem ι J S) :
    P.limitQuantileClosure = ⋂ r : ℕ, P.quantileClosure r := by rfl

@[simp, grind =]
theorem mem_limitQuantileClosure_iff (P : RankOneJCCPProblem ι J S) (x : ι → ℝ) :
    x ∈ P.limitQuantileClosure ↔ ∀ r : ℕ, x ∈ P.quantileClosure r := by
  rw [limitQuantileClosure_def, Set.mem_iInter]

/-- Exact convergence `X̄ = conv(ℱℛ)` of the iterated joint quantile closures when `P.X` is
compact and convex and `P.p < Fintype.card S`. -/
theorem limitQuantileClosure_eq_convexHull_feasibleRegion (P : RankOneJCCPProblem ι J S)
    (hp : P.p < Fintype.card S) (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X) :
    P.limitQuantileClosure = convexHull ℝ P.feasibleRegion := by
  rw [limitQuantileClosure_def, quantileClosure_def, P.feasibleRegion_eq_saaFeasibleRegion]
  exact Optimization.iInter_iteratedQuantileClosure_eq_convexHull
    hp hX_comp hX_conv P.isClosed_scenarioSet

/-- Hausdorff convergence of `{X^r}` to `conv(ℱℛ)` as `r → ∞`. -/
theorem tendsto_hausdorffDist_quantileClosure (P : RankOneJCCPProblem ι J S)
    (hp : P.p < Fintype.card S) (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X) :
    Filter.Tendsto
      (fun r : ℕ ↦ Metric.hausdorffDist (P.quantileClosure r) (convexHull ℝ P.feasibleRegion))
      Filter.atTop (nhds 0) := by
  rw [quantileClosure_def, P.feasibleRegion_eq_saaFeasibleRegion]
  exact Optimization.tendsto_hausdorffDist_iteratedQuantileClosure
    hp hX_comp hX_conv P.isClosed_scenarioSet

end JointQuantileClosures

/-! ### 4. Single-row quantile cuts, closures, and upper-envelope convex-hull corollary -/

section RowQuantileCuts
variable {ι J S : Type*} [Fintype ι]

/-- Single-row scenario optimal value `γ^α_{js}(A) = inf {α ⬝ᵥ x | x ∈ A ∩ 𝒳_{js}}` in `EReal`. -/
noncomputable def gammaRowScenario (P : RankOneJCCPProblem ι J S) (j : J) (α : ι → ℝ)
    (A : Set (ι → ℝ)) (s : S) : EReal :=
  Optimization.scenarioOptVal (P.rowScenarioSet j) α A s

theorem gammaRowScenario_def (P : RankOneJCCPProblem ι J S) (j : J) :
    P.gammaRowScenario j = Optimization.scenarioOptVal (P.rowScenarioSet j) := by rfl

@[simp, grind =]
theorem gammaRowScenario_apply (P : RankOneJCCPProblem ι J S) (j : J) (α : ι → ℝ)
    (A : Set (ι → ℝ)) (s : S) :
    P.gammaRowScenario j α A s = ⨅ x ∈ A ∩ P.rowScenarioSet j s, ((α ⬝ᵥ x : ℝ) : EReal) := by
  rw [gammaRowScenario_def, Optimization.scenarioOptVal_def]

/-- Minimum attainment for `P.gammaRowScenario j α A s` when `A` is compact and `A ∩ 𝒳_{js}` is
nonempty. -/
theorem exists_mem_eq_gammaRowScenario (P : RankOneJCCPProblem ι J S) (j : J) (α : ι → ℝ)
    {A : Set (ι → ℝ)} (hA : IsCompact A) {s : S} (hne : (A ∩ P.rowScenarioSet j s).Nonempty) :
    ∃ x₀ ∈ A ∩ P.rowScenarioSet j s, ((α ⬝ᵥ x₀ : ℝ) : EReal) = P.gammaRowScenario j α A s :=
  Optimization.exists_mem_eq_scenarioOptVal α hA (P.isClosed_rowScenarioSet j s) hne

/-- Real-valued `sInf` representation of `P.gammaRowScenario j α A s` when `A` is compact and
`A ∩ 𝒳_{js}` is nonempty. -/
theorem gammaRowScenario_eq_coe_sInf (P : RankOneJCCPProblem ι J S) (j : J) (α : ι → ℝ)
    {A : Set (ι → ℝ)} (hA : IsCompact A) {s : S} (hne : (A ∩ P.rowScenarioSet j s).Nonempty) :
    P.gammaRowScenario j α A s =
      ((sInf ((fun x ↦ α ⬝ᵥ x) '' (A ∩ P.rowScenarioSet j s)) : ℝ) : EReal) :=
  Optimization.scenarioOptVal_eq_coe_sInf α hA (P.isClosed_rowScenarioSet j s) hne

theorem gammaRowScenario_le_gammaScenario (P : RankOneJCCPProblem ι J S) (j : J) (α : ι → ℝ)
    (A : Set (ι → ℝ)) (s : S) :
    P.gammaRowScenario j α A s ≤ P.gammaScenario α A s :=
  scenarioOptVal_anti_family
    (fun s' _ hx ↦ (mem_rowScenarioSet_iff P j s' _).mpr ((mem_scenarioSet_iff P s' _).mp hx j))
    α A s

end RowQuantileCuts

section RowQuantileClosures
variable {ι J S : Type*} [Fintype ι] [Fintype S]

/-- Single-row `(1 - ε)`-quantile value `γ^α_{jq}(A)` associated with row `j`. -/
noncomputable def gammaRowQuantile (P : RankOneJCCPProblem ι J S) (j : J) (α : ι → ℝ)
    (A : Set (ι → ℝ)) : EReal :=
  Optimization.scenarioQuantile (P.rowScenarioSet j) P.p α A

theorem gammaRowQuantile_def (P : RankOneJCCPProblem ι J S) (j : J) :
    P.gammaRowQuantile j = Optimization.scenarioQuantile (P.rowScenarioSet j) P.p := by rfl

theorem gammaRowQuantile_apply (P : RankOneJCCPProblem ι J S) (j : J) (α : ι → ℝ)
    (A : Set (ι → ℝ)) :
    P.gammaRowQuantile j α A =
      ⨅ S' ∈ Optimization.feasibleScenarioSubsets S P.p,
        ⨆ s ∈ S', P.gammaRowScenario j α A s := by
  rw [gammaRowQuantile_def, Optimization.scenarioQuantile_def, gammaRowScenario_def]

/-- Minimax representation of `P.gammaRowQuantile j α A` over minimal scenario partial covers. -/
theorem gammaRowQuantile_eq_iSup_minimalCovers (P : RankOneJCCPProblem ι J S) (j : J)
    (α : ι → ℝ) (A : Set (ι → ℝ)) :
    P.gammaRowQuantile j α A =
      ⨆ S'' ∈ Optimization.minimalScenarioPartialCovers S P.p,
        ⨅ s ∈ S'', P.gammaRowScenario j α A s := by
  rw [gammaRowQuantile_def, Optimization.scenarioQuantile_eq_iSup_minimalScenarioPartialCovers,
    gammaRowScenario_def]

/-- Finite min-max attainment of `P.gammaRowQuantile j α A` when `P.p < Fintype.card S`. -/
theorem exists_mem_eq_gammaRowQuantile (P : RankOneJCCPProblem ι J S) (j : J)
    (hp : P.p < Fintype.card S) (α : ι → ℝ) (A : Set (ι → ℝ)) :
    ∃ S' ∈ Optimization.feasibleScenarioSubsets S P.p,
      (⨆ s ∈ S', P.gammaRowScenario j α A s) = P.gammaRowQuantile j α A ∧
      ∃ s ∈ S', P.gammaRowScenario j α A s = P.gammaRowQuantile j α A :=
  exists_min_max_scenarioQuantile (P.rowScenarioSet j) hp α A

theorem gammaRowQuantile_le_gammaQuantile (P : RankOneJCCPProblem ι J S) (j : J) (α : ι → ℝ)
    (A : Set (ι → ℝ)) :
    P.gammaRowQuantile j α A ≤ P.gammaQuantile α A :=
  scenarioQuantile_anti_family
    (fun s' _ hx ↦ (mem_rowScenarioSet_iff P j s' _).mpr ((mem_scenarioSet_iff P s' _).mp hx j))
    P.p α A

/-- Half-space single-row quantile cut `{x | γ^α_{jq}(A) ≤ α ⬝ᵥ x}` associated with row `j`. -/
def rowQuantileCut (P : RankOneJCCPProblem ι J S) (j : J) (α : ι → ℝ) (A : Set (ι → ℝ)) :
    Set (ι → ℝ) :=
  Optimization.quantileCutSet (P.rowScenarioSet j) P.p α A

theorem rowQuantileCut_def (P : RankOneJCCPProblem ι J S) (j : J) :
    P.rowQuantileCut j = Optimization.quantileCutSet (P.rowScenarioSet j) P.p := by rfl

@[simp, grind =]
theorem mem_rowQuantileCut_iff (P : RankOneJCCPProblem ι J S) (j : J) (α : ι → ℝ)
    (A : Set (ι → ℝ)) (x : ι → ℝ) :
    x ∈ P.rowQuantileCut j α A ↔ P.gammaRowQuantile j α A ≤ ((α ⬝ᵥ x : ℝ) : EReal) := by
  rw [rowQuantileCut_def, Optimization.mem_quantileCutSet_iff, gammaRowQuantile_def]

theorem convex_rowQuantileCut (P : RankOneJCCPProblem ι J S) (j : J) (α : ι → ℝ)
    (A : Set (ι → ℝ)) : Convex ℝ (P.rowQuantileCut j α A) :=
  Optimization.convex_quantileCutSet (P.rowScenarioSet j) P.p α A

theorem isClosed_rowQuantileCut (P : RankOneJCCPProblem ι J S) (j : J) (α : ι → ℝ)
    (A : Set (ι → ℝ)) : IsClosed (P.rowQuantileCut j α A) :=
  Optimization.isClosed_quantileCutSet (P.rowScenarioSet j) P.p α A

theorem quantileCut_subset_rowQuantileCut (P : RankOneJCCPProblem ι J S) (j : J) (α : ι → ℝ)
    (A : Set (ι → ℝ)) : P.quantileCut α A ⊆ P.rowQuantileCut j α A :=
  fun _ hx ↦ (mem_rowQuantileCut_iff P j α A _).mpr
    ((P.gammaRowQuantile_le_gammaQuantile j α A).trans ((mem_quantileCut_iff P α A _).mp hx))

/-- First single-row quantile closure `X^1_j = ⋂ α, P.rowQuantileCut j α P.X`. -/
def firstRowQuantileClosure (P : RankOneJCCPProblem ι J S) (j : J) : Set (ι → ℝ) :=
  Optimization.quantileClosureStep (P.rowScenarioSet j) P.p P.X

theorem firstRowQuantileClosure_def (P : RankOneJCCPProblem ι J S) (j : J) :
    P.firstRowQuantileClosure j =
      Optimization.quantileClosureStep (P.rowScenarioSet j) P.p P.X := by rfl

theorem firstRowQuantileClosure_eq_iInter (P : RankOneJCCPProblem ι J S) (j : J) :
    P.firstRowQuantileClosure j = ⋂ α : ι → ℝ, P.rowQuantileCut j α P.X := by
  rw [firstRowQuantileClosure_def, Optimization.quantileClosureStep_def, rowQuantileCut_def]

@[simp, grind =]
theorem mem_firstRowQuantileClosure_iff (P : RankOneJCCPProblem ι J S) (j : J) (x : ι → ℝ) :
    x ∈ P.firstRowQuantileClosure j ↔
      ∀ α : ι → ℝ, P.gammaRowQuantile j α P.X ≤ ((α ⬝ᵥ x : ℝ) : EReal) := by
  rw [firstRowQuantileClosure_def, Optimization.mem_quantileClosureStep_iff, gammaRowQuantile_def]

theorem firstQuantileClosure_subset_firstRowQuantileClosure (P : RankOneJCCPProblem ι J S)
    (j : J) : P.firstQuantileClosure ⊆ P.firstRowQuantileClosure j :=
  quantileClosureStep_mono_both
    (fun s' _ hx ↦ (mem_rowScenarioSet_iff P j s' _).mpr ((mem_scenarioSet_iff P s' _).mp hx j))
    P.p Set.Subset.rfl

/-- `r`-th round single-row quantile closure `X^r_j` of `P.X` (`X^0_j = P.X`). -/
def rowQuantileClosure (P : RankOneJCCPProblem ι J S) (j : J) (r : ℕ) : Set (ι → ℝ) :=
  Optimization.iteratedQuantileClosure (P.rowScenarioSet j) P.p r P.X

theorem rowQuantileClosure_def (P : RankOneJCCPProblem ι J S) (j : J) :
    P.rowQuantileClosure j =
      fun r ↦ Optimization.iteratedQuantileClosure (P.rowScenarioSet j) P.p r P.X := by rfl

theorem rowQuantileClosure_apply (P : RankOneJCCPProblem ι J S) (j : J) (r : ℕ) :
    P.rowQuantileClosure j r =
      Optimization.iteratedQuantileClosure (P.rowScenarioSet j) P.p r P.X := by rfl

@[simp, grind =]
theorem rowQuantileClosure_zero (P : RankOneJCCPProblem ι J S) (j : J) :
    P.rowQuantileClosure j 0 = P.X := by
  rw [rowQuantileClosure_apply, Optimization.iteratedQuantileClosure_zero]

theorem rowQuantileClosure_one (P : RankOneJCCPProblem ι J S) (j : J) :
    P.rowQuantileClosure j 1 = P.firstRowQuantileClosure j := by
  rw [rowQuantileClosure_apply, Optimization.iteratedQuantileClosure_one,
    firstRowQuantileClosure_def]

theorem rowQuantileClosure_succ_eq_iInter (P : RankOneJCCPProblem ι J S) (j : J) (r : ℕ) :
    P.rowQuantileClosure j (r + 1) =
      ⋂ α : ι → ℝ, P.rowQuantileCut j α (P.rowQuantileClosure j r) := by
  rw [rowQuantileClosure_apply, rowQuantileClosure_apply,
    Optimization.iteratedQuantileClosure_succ, Optimization.quantileClosureStep_def,
    rowQuantileCut_def]

theorem rowQuantileClosure_eq_iInter_of_pos (P : RankOneJCCPProblem ι J S) (j : J) {r : ℕ}
    (hr : 1 ≤ r) :
    P.rowQuantileClosure j r =
      ⋂ α : ι → ℝ, P.rowQuantileCut j α (P.rowQuantileClosure j (r - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simpa using P.rowQuantileClosure_succ_eq_iInter j k

/-- Every joint quantile-closure iterate `X^r` is contained in each single-row iterate `X^r_j`. -/
theorem quantileClosure_subset_rowQuantileClosure (P : RankOneJCCPProblem ι J S) (j : J)
    (r : ℕ) : P.quantileClosure r ⊆ P.rowQuantileClosure j r :=
  iteratedQuantileClosure_mono_family
    (fun s' _ hx ↦ (mem_rowScenarioSet_iff P j s' _).mpr ((mem_scenarioSet_iff P s' _).mp hx j))
    P.p r P.X

/-- Conjunctive convex-hull representation of the first single-row quantile closure `X^1_j`. -/
theorem firstRowQuantileClosure_eq_iInter_convexHull (P : RankOneJCCPProblem ι J S) (j : J)
    (hX : IsCompact P.X) :
    P.firstRowQuantileClosure j =
      ⋂ S'' ∈ Optimization.minimalScenarioPartialCovers S P.p,
        convexHull ℝ (⋃ s ∈ S'', (P.X ∩ P.rowScenarioSet j s)) := by
  rw [firstRowQuantileClosure_def]
  exact Optimization.quantileClosureStep_eq_iInter_convexHull
    P.p hX (P.isClosed_rowScenarioSet j)

/-- Conjunctive convex-hull representation of `(r + 1)`-th single-row quantile closure
`X^{r+1}_j`. -/
theorem rowQuantileClosure_succ_eq_iInter_convexHull (P : RankOneJCCPProblem ι J S) (j : J)
    (hX : IsCompact P.X) (r : ℕ) :
    P.rowQuantileClosure j (r + 1) =
      ⋂ S'' ∈ Optimization.minimalScenarioPartialCovers S P.p,
        convexHull ℝ (⋃ s ∈ S'', (P.rowQuantileClosure j r ∩ P.rowScenarioSet j s)) := by
  rcases lt_or_ge P.p (Fintype.card S) with hp | hp
  · rw [rowQuantileClosure_apply, rowQuantileClosure_apply]
    exact Optimization.iteratedQuantileClosure_succ_eq_iInter_convexHull
      hp hX (P.isClosed_rowScenarioSet j) r
  · rw [rowQuantileClosure_apply, Optimization.iteratedQuantileClosure_succ,
      quantileClosureStep_eq_univ_of_card_le (P.rowScenarioSet j) hp,
      minimalScenarioPartialCovers_eq_empty_of_card_le hp]
    simp

/-- Conjunctive convex-hull representation of `P.rowQuantileClosure j r` for every positive round
`1 ≤ r` (including all `r ≥ 2`). -/
theorem rowQuantileClosure_eq_iInter_convexHull (P : RankOneJCCPProblem ι J S) (j : J)
    (hX : IsCompact P.X) {r : ℕ} (hr : 1 ≤ r) :
    P.rowQuantileClosure j r =
      ⋂ S'' ∈ Optimization.minimalScenarioPartialCovers S P.p,
        convexHull ℝ (⋃ s ∈ S'', (P.rowQuantileClosure j (r - 1) ∩ P.rowScenarioSet j s)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simpa using P.rowQuantileClosure_succ_eq_iInter_convexHull j hX k

/-- Limit single-row quantile closure `X̄_j = ⋂ r : ℕ, X^r_j`. -/
def limitRowQuantileClosure (P : RankOneJCCPProblem ι J S) (j : J) : Set (ι → ℝ) :=
  ⋂ r : ℕ, P.rowQuantileClosure j r

theorem limitRowQuantileClosure_def (P : RankOneJCCPProblem ι J S) (j : J) :
    P.limitRowQuantileClosure j = ⋂ r : ℕ, P.rowQuantileClosure j r := by rfl

@[simp, grind =]
theorem mem_limitRowQuantileClosure_iff (P : RankOneJCCPProblem ι J S) (j : J) (x : ι → ℝ) :
    x ∈ P.limitRowQuantileClosure j ↔ ∀ r : ℕ, x ∈ P.rowQuantileClosure j r := by
  rw [limitRowQuantileClosure_def, Set.mem_iInter]

theorem limitQuantileClosure_subset_iInter_limitRowQuantileClosure
    (P : RankOneJCCPProblem ι J S) :
    P.limitQuantileClosure ⊆ ⋂ j : J, P.limitRowQuantileClosure j := by
  intro x hx
  rw [Set.mem_iInter]
  intro j
  rw [mem_limitRowQuantileClosure_iff]
  intro r
  exact P.quantileClosure_subset_rowQuantileClosure j r
    ((mem_limitQuantileClosure_iff P x).mp hx r)

/-- Exact convergence `X̄_j = conv(ℱℛ_j)` of the single-row quantile closures when `P.X` is
compact and convex and `P.p < Fintype.card S`. -/
theorem limitRowQuantileClosure_eq_convexHull_rowFeasibleRegion (P : RankOneJCCPProblem ι J S)
    (j : J) (hp : P.p < Fintype.card S) (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X) :
    P.limitRowQuantileClosure j = convexHull ℝ (P.rowFeasibleRegion j) := by
  rw [limitRowQuantileClosure_def, rowQuantileClosure_def,
    P.rowFeasibleRegion_eq_saaFeasibleRegion j]
  exact Optimization.iInter_iteratedQuantileClosure_eq_convexHull
    hp hX_comp hX_conv (P.isClosed_rowScenarioSet j)

/-- Hausdorff convergence of `{X^r_j}` to `conv(ℱℛ_j)` as `r → ∞`. -/
theorem tendsto_hausdorffDist_rowQuantileClosure (P : RankOneJCCPProblem ι J S) (j : J)
    (hp : P.p < Fintype.card S) (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X) :
    Filter.Tendsto
      (fun r : ℕ ↦
        Metric.hausdorffDist (P.rowQuantileClosure j r) (convexHull ℝ (P.rowFeasibleRegion j)))
      Filter.atTop (nhds 0) := by
  rw [rowQuantileClosure_def, P.rowFeasibleRegion_eq_saaFeasibleRegion j]
  exact Optimization.tendsto_hausdorffDist_iteratedQuantileClosure
    hp hX_comp hX_conv (P.isClosed_rowScenarioSet j)

omit [Fintype S] in
/-- Inclusion `𝒰_j ⊆ conv(𝒰_j)` of the upper-envelope region in its convex hull. -/
theorem upperEnvelopeRegion_subset_convexHull (P : RankOneJCCPProblem ι J S) (j : J) :
    P.upperEnvelopeRegion j ⊆ convexHull ℝ (P.upperEnvelopeRegion j) :=
  subset_convexHull ℝ (P.upperEnvelopeRegion j)

/-- Equality `conv(𝒰_j) = conv(ℱℛ_j)` when `P.p < Fintype.card S`. -/
theorem convexHull_upperEnvelopeRegion_eq_convexHull_rowFeasibleRegion
    (P : RankOneJCCPProblem ι J S) (j : J) (hp : P.p < Fintype.card S) :
    convexHull ℝ (P.upperEnvelopeRegion j) = convexHull ℝ (P.rowFeasibleRegion j) := by
  rw [P.upperEnvelopeRegion_eq_rowFeasibleRegion j hp]

/-- Equality `conv(𝒰_j) = X̄_j` identifying the convex hull of the `(p + 1)`-upper-envelope
region with the limit of the single-row quantile closures. -/
theorem convexHull_upperEnvelopeRegion_eq_limitRowQuantileClosure (P : RankOneJCCPProblem ι J S)
    (j : J) (hp : P.p < Fintype.card S) (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X) :
    convexHull ℝ (P.upperEnvelopeRegion j) = P.limitRowQuantileClosure j := by
  rw [P.convexHull_upperEnvelopeRegion_eq_convexHull_rowFeasibleRegion j hp,
    P.limitRowQuantileClosure_eq_convexHull_rowFeasibleRegion j hp hX_comp hX_conv]

/-- Inclusion `𝒰_j ⊆ X̄_j` of the upper-envelope region in the limit single-row quantile
closure. -/
theorem upperEnvelopeRegion_subset_limitRowQuantileClosure (P : RankOneJCCPProblem ι J S) (j : J)
    (hp : P.p < Fintype.card S) (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X) :
    P.upperEnvelopeRegion j ⊆ P.limitRowQuantileClosure j := by
  rw [← P.convexHull_upperEnvelopeRegion_eq_limitRowQuantileClosure j hp hX_comp hX_conv]
  exact P.upperEnvelopeRegion_subset_convexHull j

/-- Combined upper-envelope convex-hull chain `𝒰_j ⊆ conv(𝒰_j) = X̄_j`. -/
theorem upperEnvelopeRegion_subset_and_convexHull_eq_limitRowQuantileClosure
    (P : RankOneJCCPProblem ι J S) (j : J) (hp : P.p < Fintype.card S)
    (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X) :
    P.upperEnvelopeRegion j ⊆ convexHull ℝ (P.upperEnvelopeRegion j) ∧
      convexHull ℝ (P.upperEnvelopeRegion j) = P.limitRowQuantileClosure j :=
  ⟨P.upperEnvelopeRegion_subset_convexHull j,
    P.convexHull_upperEnvelopeRegion_eq_limitRowQuantileClosure j hp hX_comp hX_conv⟩

/-- Hausdorff convergence of `{X^r_j}` directly to `conv(𝒰_j)`. -/
theorem tendsto_hausdorffDist_rowQuantileClosure_upperEnvelopeRegion
    (P : RankOneJCCPProblem ι J S) (j : J) (hp : P.p < Fintype.card S)
    (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X) :
    Filter.Tendsto
      (fun r : ℕ ↦
        Metric.hausdorffDist (P.rowQuantileClosure j r) (convexHull ℝ (P.upperEnvelopeRegion j)))
      Filter.atTop (nhds 0) := by
  rw [P.convexHull_upperEnvelopeRegion_eq_convexHull_rowFeasibleRegion j hp]
  exact P.tendsto_hausdorffDist_rowQuantileClosure j hp hX_comp hX_conv

end RowQuantileClosures

end RankOneJCCPProblem

/-! ### 5. Two-dimensional non-vacuity witness -/

/-- Concrete rank-one witness on `Fin 2 → ℝ` where `P.X = [0, 1]²` is compact and convex, scenario
lines are distinct, `P.upperEnvelopeRegion ()` is a disconnected union of two disjoint nonempty
compact convex regions (hence non-convex), the first quantile closure strictly tightens `P.X`, and
`convexHull ℝ (P.upperEnvelopeRegion ()) = P.limitRowQuantileClosure ()`. -/
theorem exists_fin2_disconnected_upperEnvelopeRegion_eq_limitRowQuantileClosure :
    ∃ P : RankOneJCCPProblem (Fin 2) Unit (Fin 2),
      P.p < Fintype.card (Fin 2) ∧
      IsCompact P.X ∧ Convex ℝ P.X ∧
      Function.Injective (fun s : Fin 2 ↦ (P.Ω () s, P.b () s)) ∧
      (∃ U V : Set (Fin 2 → ℝ),
        IsClosed U ∧ IsClosed V ∧ U.Nonempty ∧ V.Nonempty ∧ Disjoint U V ∧
        P.upperEnvelopeRegion () = U ∪ V) ∧
      ¬ Convex ℝ (P.upperEnvelopeRegion ()) ∧
      P.firstRowQuantileClosure () ⊂ P.X ∧
      convexHull ℝ (P.upperEnvelopeRegion ()) = P.limitRowQuantileClosure () ∧
      Filter.Tendsto
        (fun r : ℕ ↦
          Metric.hausdorffDist (P.rowQuantileClosure () r)
            (convexHull ℝ (P.upperEnvelopeRegion ())))
        Filter.atTop (nhds 0) := by
  let P : RankOneJCCPProblem (Fin 2) Unit (Fin 2) :=
    { f := fun _ ↦ 0
      X := Set.Icc 0 1
      aZero := fun _ ↦ ![0, 1]
      aHat := fun _ ↦ ![1, 0]
      Ω := fun _ s ↦ if s = 0 then 3 else -3
      b := fun _ s ↦ if s = 0 then 1 / 2 else -(5 / 2)
      p := 1 }
  have hp : P.p < Fintype.card (Fin 2) := by decide
  have hX_comp : IsCompact P.X := isCompact_Icc
  have hX_conv : Convex ℝ P.X := by
    rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b ha hb hab
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i))
    · simp only [Pi.one_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hxi : x i ≤ 1 := hx1 i
      have hyi : y i ≤ 1 := hy1 i
      nlinarith
  have hinj : Function.Injective (fun s : Fin 2 ↦ (P.Ω () s, P.b () s)) := by
    intro s₁ s₂ h
    fin_cases s₁ <;> fin_cases s₂
    · rfl
    · exfalso; norm_num [P] at h
    · exfalso; norm_num [P] at h
    · rfl
  let U : Set (Fin 2 → ℝ) := P.X ∩ P.rowScenarioSet () 0
  let V : Set (Fin 2 → ℝ) := P.X ∩ P.rowScenarioSet () 1
  have hdot_hat : ∀ x : Fin 2 → ℝ, P.aHat () ⬝ᵥ x = x 0 := fun x ↦ by
    simp [P, dotProduct, Fin.sum_univ_two]
  have hdot_zero : ∀ x : Fin 2 → ℝ, x ⬝ᵥ P.aZero () = x 1 := fun x ↦ by
    simp [P, dotProduct, Fin.sum_univ_two]
  have hx0_mem : (![0, 0] : Fin 2 → ℝ) ∈ U := by
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num
    · rw [RankOneJCCPProblem.mem_rowScenarioSet_iff, hdot_hat, hdot_zero]
      norm_num [P]
  have hx1_mem : (![1, 0] : Fin 2 → ℝ) ∈ V := by
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num
    · rw [RankOneJCCPProblem.mem_rowScenarioSet_iff, hdot_hat, hdot_zero]
      norm_num [P]
  have hU_bound : ∀ x ∈ U, x 0 ≤ 1 / 6 ∧ x 1 ≤ 1 / 2 := by
    rintro x ⟨⟨hx0, _⟩, hxs⟩
    rw [RankOneJCCPProblem.mem_rowScenarioSet_iff, hdot_hat, hdot_zero] at hxs
    have hx00 : 0 ≤ x 0 := hx0 0
    have hx01 : 0 ≤ x 1 := hx0 1
    simp only [P, ↓reduceIte] at hxs
    exact ⟨by linarith, by linarith⟩
  have hV_bound : ∀ x ∈ V, 5 / 6 ≤ x 0 ∧ x 1 ≤ 1 / 2 := by
    rintro x ⟨⟨hx0, hx1⟩, hxs⟩
    rw [RankOneJCCPProblem.mem_rowScenarioSet_iff, hdot_hat, hdot_zero] at hxs
    have hx01 : 0 ≤ x 1 := hx0 1
    have hx10 : x 0 ≤ 1 := hx1 0
    have h1ne : (1 : Fin 2) ≠ 0 := by decide
    simp only [P, h1ne, ↓reduceIte] at hxs
    exact ⟨by linarith, by linarith⟩
  have hUV_disj : Disjoint U V := Set.disjoint_left.mpr fun x hxU hxV ↦ by
    linarith [(hU_bound x hxU).1, (hV_bound x hxV).1]
  have hU_eq_union : P.upperEnvelopeRegion () = U ∪ V := by
    rw [P.upperEnvelopeRegion_eq_rowFeasibleRegion () hp,
      P.rowFeasibleRegion_eq_iInter_minimalCovers () hp]
    have hcov : Optimization.minimalScenarioPartialCovers (Fin 2) P.p = {Finset.univ} := by
      rw [Optimization.minimalScenarioPartialCovers_eq_card]
      ext S''
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, P]
      exact ⟨fun hc ↦ Finset.eq_univ_of_card S'' hc, fun h ↦ by simp [h]⟩
    rw [hcov]
    ext x
    simp [U, V, Fin.exists_fin_two, and_or_left]
  have hnot_conv : ¬ Convex ℝ (P.upperEnvelopeRegion ()) := by
    intro hconv
    have hx0_ue : (![0, 0] : Fin 2 → ℝ) ∈ P.upperEnvelopeRegion () := by
      rw [hU_eq_union]; exact Or.inl hx0_mem
    have hx1_ue : (![1, 0] : Fin 2 → ℝ) ∈ P.upperEnvelopeRegion () := by
      rw [hU_eq_union]; exact Or.inr hx1_mem
    have hmid := hconv hx0_ue hx1_ue
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    rw [hU_eq_union] at hmid
    rcases hmid with hmU | hmV
    · have hle := (hU_bound _ hmU).1
      norm_num at hle
    · have hge := (hV_bound _ hmV).1
      norm_num at hge
  have hssub : P.firstRowQuantileClosure () ⊂ P.X := by
    have hsub : P.firstRowQuantileClosure () ⊆ P.X :=
      Optimization.quantileClosureStep_subset_of_convex hp hX_comp hX_conv
        (P.isClosed_rowScenarioSet ())
    refine lt_of_le_of_ne hsub fun heq ↦ ?_
    have htop_mem : (![0, 1] : Fin 2 → ℝ) ∈ P.firstRowQuantileClosure () := by
      rw [heq]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num
    rw [P.firstRowQuantileClosure_eq_iInter_convexHull () hX_comp] at htop_mem
    have huniv : (Finset.univ : Finset (Fin 2)) ∈
        Optimization.minimalScenarioPartialCovers (Fin 2) P.p := by
      rw [Optimization.minimalScenarioPartialCovers_eq_card]
      decide
    have hhull := Set.mem_iInter₂.mp htop_mem Finset.univ huniv
    have hhalf_sub : (⋃ s ∈ (Finset.univ : Finset (Fin 2)), (P.X ∩ P.rowScenarioSet () s)) ⊆
        {y : Fin 2 → ℝ | y 1 ≤ 1 / 2} := by
      intro y hy
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, Fin.exists_fin_two] at hy
      rcases hy with hyU | hyV
      · exact (hU_bound y hyU).2
      · exact (hV_bound y hyV).2
    have hhalf_conv : Convex ℝ {y : Fin 2 → ℝ | y 1 ≤ 1 / 2} :=
      fun x hx y hy a b ha hb hab ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
        nlinarith
    have hbad : (![0, 1] : Fin 2 → ℝ) 1 ≤ 1 / 2 := convexHull_min hhalf_sub hhalf_conv hhull
    norm_num at hbad
  exact ⟨P, hp, hX_comp, hX_conv, hinj,
    ⟨U, V, hX_comp.isClosed.inter (P.isClosed_rowScenarioSet () 0),
      hX_comp.isClosed.inter (P.isClosed_rowScenarioSet () 1),
      ⟨![0, 0], hx0_mem⟩, ⟨![1, 0], hx1_mem⟩, hUV_disj, hU_eq_union⟩,
    hnot_conv, hssub,
    P.convexHull_upperEnvelopeRegion_eq_limitRowQuantileClosure () hp hX_comp hX_conv,
    P.tendsto_hausdorffDist_rowQuantileClosure_upperEnvelopeRegion () hp hX_comp hX_conv⟩

end Papers.arxiv_2205_03370
