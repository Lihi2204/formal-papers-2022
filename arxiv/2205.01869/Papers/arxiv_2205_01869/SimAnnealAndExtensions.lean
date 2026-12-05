module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kapur, Sung-Pil Hong, "The College
   Application Problem", arXiv:2205.01869, https://arxiv.org/abs/2205.01869. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2205_01869.PortfolioValuation

/-!
# Simulated Annealing Heuristic for Ellis's Problem

Formalizes Section 4.5 (Algorithm 5 , the `O(Nm)` runtime proposition,
the `0`-opt ratio-greedy initialization witness, and the neighbor-repair feasibility witness) of Max
Kapur and Sung-Pil Hong, *The College Application Problem* (`arXiv:2205.01869`, 2022-05-03, English
branch). (Section 6.2 signaling strategies live in `SignalingStrategies.lean`.) All declarations
live in `namespace Papers.arxiv_2205_01869`.

## Main declarations

* `greedyRatioInit`, `greedyRatioInit_isFeasiblePortfolio`, `greedyRatioInit_notMem_cost_gt`,
  `simAnneal_greedyInit_zero_opt`, `simAnnealRun_zero_opt`, `simAnnealChainPMF_zero_opt_pos`:
  ratio-greedy initialization (`f_j t_j / g_j`), budget feasibility, budget exhaustion, and
  `0`-opt witnesses (for greedy initialization, arbitrary-`N` `simAnnealRun`, and positive-mass
  `simAnnealChainPMF` trajectories).
* `paperRemoveFromXOnly`, `simAnneal_paperRemoval_infeasible_witness`: witness showing that
  removing only elements of `X` from an infeasible neighbor `X_n` need not restore feasibility.
* `addUntilInfeasible`, `restoreFeasible`, `restoreFeasible_isFeasiblePortfolio`,
  `proposeNeighbor`, `proposeNeighbor_isFeasiblePortfolio`: repaired neighbor-generation and
  feasibility-restoration operators.
* `metropolisAcceptProb`, `metropolisAcceptProb_le_one`, `bernoulliBoolPMF`, `metropolisStepPMF`,
  `uniformPermPairPMF`, `simAnnealStepPMF`, `simAnnealChainPMF`, `simAnnealStep`, `simAnnealRun`,
  `simAnnealRunWithOps`, `simAnnealRun_isFeasiblePortfolio`, `simAnnealRun_best_monotone`,
  `simAnnealChainPMF_support_isFeasiblePortfolio`, `simAnnealChainPMF_support_best_monotone`:
  Metropolis acceptance probabilities, genuine `PMF` Markov chain, deterministic and instrumented
  trajectory runners, and feasibility/monotonicity invariants.
* `simAnnealLoopOps`, `simAnnealOps`, `simAnnealLoopOps_bound`, `simAnnealOps_bound`,
  `simAnnealOps_le_of_log_le`, `simAnnealOps_one_not_linear_witness`,
  `simAnnealOps_zero_not_linear_witness`, `comparisonSort_not_linear_in_m`: operation counts,
  `O(Nm)` loop / `O(m log m + Nm)` total complexity bounds, and model-independent comparison-tree
  lower bound.

## Source correspondence

* Section 4.5, Algorithm 5 (, lines 1581, 1592–1602):
  `greedyRatioInit`, `greedyRatioInit_isFeasiblePortfolio`, `simAnneal_greedyInit_zero_opt`,
  `simAnnealRun_zero_opt`, `simAnnealChainPMF_zero_opt_pos`, `paperRemoveFromXOnly`,
  `simAnneal_paperRemoval_infeasible_witness`, `addUntilInfeasible`, `restoreFeasible`,
  `restoreFeasible_isFeasiblePortfolio`, `proposeNeighbor`, `metropolisAcceptProb`,
  `metropolisStepPMF`, `simAnnealChainPMF`, `simAnnealRun`, `simAnnealRun_isFeasiblePortfolio`,
  `simAnnealRun_best_monotone`.
* Section 4.5, Proposition (line 1624): `simAnnealLoopOps`, `simAnnealOps`, `simAnnealRunWithOps`,
  `simAnnealRunWithOps_fst`, `simAnnealRunWithOps_snd`, `simAnnealLoopOps_bound`,
  `simAnnealOps_bound`, `simAnnealOps_le_of_log_le`, `simAnnealOps_one_not_linear_witness`,
  `simAnnealOps_zero_not_linear_witness`, `comparisonSort_not_linear_in_m`.

## Formalization Notes

* **Algorithm 5 neighbor repair (lines 1581 & 1595–1596)**: After copying `X` to `X_n` and adding
  schools from `C \ X` until `X_n` is infeasible, removing elements only from `X` cannot always
  restore feasibility. On `m = 3`, `g = (1, 3, 4)`, `H = 5`, `X = {0}` (satisfying all standing
  assumptions `0 < g_j ≤ H` and `∑ g_j > H`), adding `{1, 2}` yields infeasible `X_n = {0, 1, 2}`
  with cost `8 > 5`, and even removing all of `X = {0}` leaves `{1, 2}` with cost `7 > 5`
  (`simAnneal_paperRemoval_infeasible_witness`). Repaired `restoreFeasible` removes elements from
  `X_n` (not only `X`) and always restores feasibility for `0 ≤ H`
  (`restoreFeasible_isFeasiblePortfolio`).
* **Algorithm 5 runtime proposition (line 1624)**: The proposition states runtime `O(Nm)`. Each
  of the `N` loop iterations takes `O(m)` time (`simAnnealLoopOps_bound`, matching the
  instrumented loop runner `simAnnealRunWithOps`), assuming pre-sorted utilities `t` as in
  Section 2, but sorting schools by `f_j t_j / g_j` in the initialization step (line 1592)
  requires `O(m log m)` operations, giving total runtime `O(m log m + Nm)` (`simAnnealOps_bound`),
  which reduces to `O(Nm)` when `log₂(m + 1) + 1 ≤ N` (`simAnnealOps_le_of_log_le`), strictly
  exceeds `C * (1 * m)` for `N = 1` and large `m` (`simAnnealOps_one_not_linear_witness`), and
  exceeds `C * (1 * m)` in worst-case depth `d` for any binary comparison tree distinguishing all
  `m!` ratio orderings (`comparisonSort_not_linear_in_m`).
-/

@[expose] public section

namespace Papers.arxiv_2205_01869

open scoped ENNReal NNReal

/-! ### 1. Greedy Ratio Initialization (Algorithm 5, Line 1592) -/

section GreedyRatioInit
variable {m : ℕ}

private noncomputable def greedyRatioStep (g : Fin m → ℝ) (H : ℝ)
    (acc : Finset (Fin m) × ℝ) (j : Fin m) : Finset (Fin m) × ℝ :=
  if acc.2 + g j ≤ H then (insert j acc.1, acc.2 + g j) else acc

/-- Initial greedy portfolio for Algorithm 5: sorts schools descending by `f j * t j / g j`
and adds each school in order while `cost + g j ≤ H`. -/
noncomputable def greedyRatioInit (t f g : Fin m → ℝ) (H : ℝ) : Finset (Fin m) :=
  let σ := Tuple.sortDesc (fun j ↦ f j * t j / g j)
  (((List.finRange m).map σ).foldl
    (fun (acc : Finset (Fin m) × ℝ) j ↦
      if acc.2 + g j ≤ H then (insert j acc.1, acc.2 + g j) else acc)
    (∅, 0)).1
/-- Definitional formula for `greedyRatioInit`. -/
theorem greedyRatioInit_def (t f g : Fin m → ℝ) (H : ℝ) :
    greedyRatioInit t f g H =
      (((List.finRange m).map (Tuple.sortDesc (fun j ↦ f j * t j / g j))).foldl
        (fun (acc : Finset (Fin m) × ℝ) j ↦
          if acc.2 + g j ≤ H then (insert j acc.1, acc.2 + g j) else acc)
        (∅, 0)).1 := rfl

private lemma greedyRatioStep_foldl_inv (g : Fin m → ℝ) (H : ℝ) :
    ∀ (l : List (Fin m)) (acc : Finset (Fin m) × ℝ),
      l.Nodup → Disjoint acc.1 l.toFinset → acc.2 = ∑ i ∈ acc.1, g i → acc.2 ≤ H →
      let res := l.foldl (greedyRatioStep g H) acc
      acc.1 ⊆ res.1 ∧ res.1 ⊆ acc.1 ∪ l.toFinset ∧ res.2 = ∑ i ∈ res.1, g i ∧ res.2 ≤ H := by
  intro l; induction l with
  | nil => intro acc _ _ hsum hle; exact ⟨Finset.Subset.rfl, by simp, hsum, hle⟩
  | cons j l ih =>
    intro acc hnod hdisj hsum hle; rw [List.nodup_cons] at hnod
    have hdisj_tail : Disjoint acc.1 l.toFinset :=
      hdisj.mono_right (by intro x hx; simp [hx])
    have hj_not : j ∉ acc.1 := fun hj ↦ Finset.disjoint_left.mp hdisj hj (by simp)
    rw [List.foldl_cons]
    by_cases hfit : acc.2 + g j ≤ H
    · rw [show greedyRatioStep g H acc j = (insert j acc.1, acc.2 + g j) from by
        simp [greedyRatioStep, hfit]]
      have hdisj_ins : Disjoint (insert j acc.1) l.toFinset :=
        Finset.disjoint_insert_left.mpr ⟨by simpa using hnod.1, hdisj_tail⟩
      have hsum_ins : acc.2 + g j = ∑ i ∈ insert j acc.1, g i := by
        rw [Finset.sum_insert hj_not, hsum, add_comm]
      obtain ⟨hsub, hsup, hres_sum, hres_le⟩ :=
        ih (insert j acc.1, acc.2 + g j) hnod.2 hdisj_ins hsum_ins hfit
      refine ⟨(Finset.subset_insert j acc.1).trans hsub, hsup.trans fun x hx ↦ ?_,
        hres_sum, hres_le⟩
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hx ⊢; tauto
    · rw [show greedyRatioStep g H acc j = acc from by simp [greedyRatioStep, hfit]]
      obtain ⟨hsub, hsup, hres_sum, hres_le⟩ := ih acc hnod.2 hdisj_tail hsum hle
      refine ⟨hsub, hsup.trans fun x hx ↦ ?_, hres_sum, hres_le⟩
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hx ⊢; tauto

private lemma greedyRatioStep_foldl_snd_mono {g : Fin m → ℝ} (hg : ∀ j, 0 ≤ g j) (H : ℝ) :
    ∀ (l : List (Fin m)) (acc : Finset (Fin m) × ℝ),
      acc.2 ≤ (l.foldl (greedyRatioStep g H) acc).2 := by
  intro l; induction l with
  | nil => intro acc; simp
  | cons j l ih =>
    intro acc; rw [List.foldl_cons]
    by_cases hfit : acc.2 + g j ≤ H
    · rw [show greedyRatioStep g H acc j = (insert j acc.1, acc.2 + g j) from by
        simp [greedyRatioStep, hfit]]
      exact (le_add_of_nonneg_right (hg j)).trans (ih (insert j acc.1, acc.2 + g j))
    · rw [show greedyRatioStep g H acc j = acc from by simp [greedyRatioStep, hfit]]
      exact ih acc

private lemma greedyRatioStep_foldl_notMem_cost_gt {g : Fin m → ℝ} (hg : ∀ j, 0 ≤ g j) (H : ℝ) :
    ∀ (l : List (Fin m)) (acc : Finset (Fin m) × ℝ),
      l.Nodup → Disjoint acc.1 l.toFinset → acc.2 = ∑ i ∈ acc.1, g i → acc.2 ≤ H →
      ∀ j ∈ l, j ∉ (l.foldl (greedyRatioStep g H) acc).1 →
        H < (l.foldl (greedyRatioStep g H) acc).2 + g j := by
  intro l; induction l with
  | nil => intro acc _ _ _ _ j hj; simp at hj
  | cons a l ih =>
    intro acc hnod hdisj hsum hle j hj hjnot; rw [List.nodup_cons] at hnod
    have hdisj_tail : Disjoint acc.1 l.toFinset :=
      hdisj.mono_right (by intro x hx; simp [hx])
    have ha_not : a ∉ acc.1 := fun ha ↦ Finset.disjoint_left.mp hdisj ha (by simp)
    rw [List.foldl_cons] at hjnot ⊢
    rcases List.mem_cons.mp hj with rfl | hjl
    · by_cases hfit : acc.2 + g j ≤ H
      · rw [show greedyRatioStep g H acc j = (insert j acc.1, acc.2 + g j) from by
          simp [greedyRatioStep, hfit]] at hjnot
        have hdisj_ins : Disjoint (insert j acc.1) l.toFinset :=
          Finset.disjoint_insert_left.mpr ⟨by simpa using hnod.1, hdisj_tail⟩
        have hsum_ins : acc.2 + g j = ∑ i ∈ insert j acc.1, g i := by
          rw [Finset.sum_insert ha_not, hsum, add_comm]
        have hsub := (greedyRatioStep_foldl_inv g H l (insert j acc.1, acc.2 + g j)
          hnod.2 hdisj_ins hsum_ins hfit).1
        exact absurd (hsub (Finset.mem_insert_self j acc.1)) hjnot
      · rw [show greedyRatioStep g H acc j = acc from by simp [greedyRatioStep, hfit]]
        linarith [greedyRatioStep_foldl_snd_mono hg H l acc]
    · by_cases hfit : acc.2 + g a ≤ H
      · rw [show greedyRatioStep g H acc a = (insert a acc.1, acc.2 + g a) from by
          simp [greedyRatioStep, hfit]] at hjnot ⊢
        have hdisj_ins : Disjoint (insert a acc.1) l.toFinset :=
          Finset.disjoint_insert_left.mpr ⟨by simpa using hnod.1, hdisj_tail⟩
        have hsum_ins : acc.2 + g a = ∑ i ∈ insert a acc.1, g i := by
          rw [Finset.sum_insert ha_not, hsum, add_comm]
        exact ih (insert a acc.1, acc.2 + g a) hnod.2 hdisj_ins hsum_ins hfit j hjl hjnot
      · rw [show greedyRatioStep g H acc a = acc from by simp [greedyRatioStep, hfit]]
          at hjnot ⊢
        exact ih acc hnod.2 hdisj_tail hsum hle j hjl hjnot

/-- When `0 ≤ H`, `greedyRatioInit t f g H` is a feasible portfolio for budget `H`. -/
theorem greedyRatioInit_isFeasiblePortfolio (t f g : Fin m → ℝ) {H : ℝ} (hH : 0 ≤ H) :
    IsFeasiblePortfolio g H (greedyRatioInit t f g H) := by
  rw [isFeasiblePortfolio_iff, greedyRatioInit_def]
  let σ := Tuple.sortDesc (fun j ↦ f j * t j / g j)
  have hnod : ((List.finRange m).map σ).Nodup := (List.nodup_finRange m).map σ.injective
  obtain ⟨_, _, hsum, hle⟩ := greedyRatioStep_foldl_inv g H ((List.finRange m).map σ) (∅, 0)
    hnod (Finset.disjoint_empty_left _) (by simp) hH
  change ∑ j ∈ (((List.finRange m).map σ).foldl (greedyRatioStep g H) (∅, 0)).1, g j ≤ H
  linarith

/-- When `0 ≤ H` and `∀ j, 0 ≤ g j`, any school omitted by `greedyRatioInit` would cause the
portfolio cost to exceed `H`. -/
theorem greedyRatioInit_notMem_cost_gt (t f : Fin m → ℝ) {g : Fin m → ℝ} (hg : ∀ j, 0 ≤ g j)
    {H : ℝ} (hH : 0 ≤ H) {j : Fin m} (hj : j ∉ greedyRatioInit t f g H) :
    H < (∑ i ∈ greedyRatioInit t f g H, g i) + g j := by
  rw [greedyRatioInit_def] at hj ⊢
  let σ := Tuple.sortDesc (fun k ↦ f k * t k / g k)
  have hnod : ((List.finRange m).map σ).Nodup := (List.nodup_finRange m).map σ.injective
  have hmem : j ∈ (List.finRange m).map σ :=
    List.mem_map.mpr ⟨σ.symm j, List.mem_finRange _, σ.apply_symm_apply j⟩
  obtain ⟨_, _, hsum, _⟩ := greedyRatioStep_foldl_inv g H ((List.finRange m).map σ) (∅, 0)
    hnod (Finset.disjoint_empty_left _) (by simp) hH
  change j ∉ (((List.finRange m).map σ).foldl (greedyRatioStep g H) (∅, 0)).1 at hj
  have hgt := greedyRatioStep_foldl_notMem_cost_gt hg H ((List.finRange m).map σ) (∅, 0)
    hnod (Finset.disjoint_empty_left _) (by simp) hH j hmem hj
  change H < (∑ i ∈ (((List.finRange m).map σ).foldl (greedyRatioStep g H) (∅, 0)).1, g i) + g j
  linarith

/-- On a 2-school market where school `0` has strictly larger ratio `f j * t j / g j` than
school `1`, `g 0 ≤ H`, and `H < g 0 + g 1`, `greedyRatioInit` selects `{0}`. -/
theorem greedyRatioInit_two_schools_eq_zero {t f g : Fin 2 → ℝ} {H : ℝ}
    (hratio : f 1 * t 1 / g 1 < f 0 * t 0 / g 0) (hg0 : g 0 ≤ H) (hsum : H < g 0 + g 1) :
    greedyRatioInit t f g H = {0} := by
  let r : Fin 2 → ℝ := fun j ↦ f j * t j / g j
  have hsort : Tuple.sortDesc r = Equiv.refl (Fin 2) := by
    symm; rw [Tuple.eq_sortDesc_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j hij _ ↦ hij⟩
    fin_cases i
    · fin_cases j
      · exact le_rfl
      · exact hratio.le
    · fin_cases j
      · simp at hij
      · exact le_rfl
  rw [greedyRatioInit_def]
  change (((List.finRange 2).map (Tuple.sortDesc r)).foldl (greedyRatioStep g H) (∅, 0)).1 = {0}
  rw [hsort]
  simp only [List.finRange_succ, List.finRange_zero, Fin.reduceSucc, List.map_cons, List.map_nil,
    Equiv.refl_apply, List.foldl_cons, List.foldl_nil]
  rw [show greedyRatioStep g H (∅, 0) 0 = ({0}, g 0) from by simp [greedyRatioStep, hg0],
    show greedyRatioStep g H ({0}, g 0) 1 = ({0}, g 0) from by
      simp [greedyRatioStep, not_le_of_gt hsum]]

private lemma twoSchoolZeroOpt_base {ε : ℝ} (hε : 0 < ε) :
    let H : ℝ := max 3 (4 / ε)
    let t : Fin 2 → ℝ := ![2, H]; let f : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let g : Fin 2 → ℝ := ![1, H]
    0 < H ∧ (∀ j, 0 < t j) ∧ StrictMono t ∧ (∀ j, 0 < f j ∧ f j ≤ 1) ∧
      (∀ j, 0 < g j ∧ g j ≤ H) ∧ H < ∑ j, g j ∧ IsOptimalPortfolio 0 t f g H {1} ∧
      greedyRatioInit t f g H = {0} ∧
      portfolioVal 0 t f {0} < ε * portfolioVal 0 t f {1} := by
  intro H t f g
  have hH3 : 3 ≤ H := le_max_left 3 (4 / ε)
  have hH4 : 4 / ε ≤ H := le_max_right 3 (4 / ε)
  have hH_pos : 0 < H := lt_of_lt_of_le (by norm_num) hH3
  have hopt : IsOptimalPortfolio 0 t f g H {1} := by
    rw [isOptimalPortfolio_iff]
    refine ⟨by rw [isFeasiblePortfolio_iff]; simp [g], fun Y hY ↦ ?_⟩
    rw [isFeasiblePortfolio_iff] at hY
    have hnot_both : ¬ ((0 : Fin 2) ∈ Y ∧ (1 : Fin 2) ∈ Y) := by
      rintro ⟨h0, h1⟩
      have hY_eq : Y = Finset.univ := by ext x; fin_cases x <;> simp [h0, h1]
      rw [hY_eq, Fin.sum_univ_two] at hY
      simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one] at hY; linarith
    have hval1 : portfolioVal 0 t f {1} = H / 2 := by
      rw [portfolioVal_singleton]; simp only [f, t, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    rw [hval1]
    by_cases h1Y : (1 : Fin 2) ∈ Y
    · have h0Y : (0 : Fin 2) ∉ Y := fun h0 ↦ hnot_both ⟨h0, h1Y⟩
      rw [show Y = {1} from by ext x; fin_cases x <;> simp [h0Y, h1Y], hval1]
    · by_cases h0Y : (0 : Fin 2) ∈ Y
      · rw [show Y = {0} from by ext x; fin_cases x <;> simp [h0Y, h1Y], portfolioVal_singleton]
        simp only [f, t, Matrix.cons_val_zero]; linarith
      · rw [show Y = ∅ from by ext x; fin_cases x <;> simp [h0Y, h1Y], portfolioVal_empty]; linarith
  have hratio : f 1 * t 1 / g 1 < f 0 * t 0 / g 0 := by
    simp only [f, t, g, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [div_one, mul_div_cancel_right₀ _ hH_pos.ne']; norm_num
  have hinit : greedyRatioInit t f g H = {0} :=
    greedyRatioInit_two_schools_eq_zero hratio (by simp only [g, Matrix.cons_val_zero]; linarith)
      (by simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
  have hgap : portfolioVal 0 t f {0} < ε * portfolioVal 0 t f {1} := by
    rw [portfolioVal_singleton, portfolioVal_singleton]
    simp only [f, t, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : 4 ≤ ε * H := (div_le_iff₀' hε).mp hH4
    linarith
  refine ⟨hH_pos, fun j ↦ by fin_cases j <;> dsimp [t] <;> linarith,
    fun i j hij ↦ by
      fin_cases i
      · fin_cases j
        · simp at hij
        · dsimp [t]; linarith
      · fin_cases j <;> simp at hij,
    fun j ↦ by fin_cases j <;> dsimp [f] <;> norm_num,
    fun j ↦ by fin_cases j <;> (dsimp [g]; exact ⟨by linarith, by linarith⟩),
    by simp [Fin.sum_univ_two, g], hopt, hinit, hgap⟩

/-- **`0`-opt witness for ratio-greedy initialization**: for every `ε > 0`, there exists a valid
2-school market `(t, f, g, H)` satisfying all standing assumptions (`0 < H`, `0 < t`,
`StrictMono t`, `f j ∈ (0, 1]`, `0 < g j ≤ H`, `H < ∑ j, g j`) together with an optimal portfolio
`Xopt` such that `portfolioVal 0 t f (greedyRatioInit t f g H) < ε * portfolioVal 0 t f Xopt`. -/
theorem simAnneal_greedyInit_zero_opt {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (t f g : Fin m → ℝ) (H : ℝ) (Xopt : Finset (Fin m)),
      0 < H ∧ (∀ j, 0 < t j) ∧ StrictMono t ∧ (∀ j, 0 < f j ∧ f j ≤ 1) ∧
      (∀ j, 0 < g j ∧ g j ≤ H) ∧ H < ∑ j, g j ∧ IsOptimalPortfolio 0 t f g H Xopt ∧
      portfolioVal 0 t f (greedyRatioInit t f g H) < ε * portfolioVal 0 t f Xopt := by
  obtain ⟨hH, ht, hst, hf, hg, hsum, hopt, hinit, hgap⟩ := twoSchoolZeroOpt_base hε
  exact ⟨2, _, _, _, _, {1}, hH, ht, hst, hf, hg, hsum, hopt, hinit ▸ hgap⟩

end GreedyRatioInit

/-! ### 2. Neighbor Proposal, Erratum Witness, and Feasibility Repair -/

section NeighborRepair
variable {m : ℕ}

/-- The source paper's neighbor-repair step (Algorithm 5, lines 1581 & 1595–1596), removing
elements only from `X` along `order` until `∑ i ∈ cur, g i ≤ H`. -/
noncomputable def paperRemoveFromXOnly (g : Fin m → ℝ) (H : ℝ) (X : Finset (Fin m))
    (order : List (Fin m)) (Xn : Finset (Fin m)) : Finset (Fin m) :=
  order.foldl
    (fun cur j ↦ if ∑ i ∈ cur, g i ≤ H then cur else if j ∈ X then cur.erase j else cur) Xn
/-- Definitional formula for `paperRemoveFromXOnly`. -/
theorem paperRemoveFromXOnly_def (g : Fin m → ℝ) (H : ℝ) (X : Finset (Fin m))
    (order : List (Fin m)) (Xn : Finset (Fin m)) :
    paperRemoveFromXOnly g H X order Xn =
      order.foldl
        (fun cur j ↦ if ∑ i ∈ cur, g i ≤ H then cur else if j ∈ X then cur.erase j else cur)
        Xn := rfl

/-- Elements of `Xn \ X` are never removed by `paperRemoveFromXOnly`. -/
theorem sdiff_subset_paperRemoveFromXOnly (g : Fin m → ℝ) (H : ℝ) (X : Finset (Fin m))
    (order : List (Fin m)) (Xn : Finset (Fin m)) :
    Xn \ X ⊆ paperRemoveFromXOnly g H X order Xn := by
  rw [paperRemoveFromXOnly_def]
  induction order generalizing Xn with
  | nil => exact Finset.sdiff_subset
  | cons a l ih =>
    rw [List.foldl_cons]
    by_cases hfeas : ∑ i ∈ Xn, g i ≤ H
    · simpa [hfeas] using ih Xn
    · by_cases haX : a ∈ X
      · simp only [hfeas, ↓reduceIte, haX]
        refine Finset.Subset.trans ?_ (ih (Xn.erase a))
        intro x hx; rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨Finset.mem_erase.mpr ⟨fun hxa ↦ hx.2 (hxa ▸ haX), hx.1⟩, hx.2⟩
      · simpa [hfeas, haX] using ih Xn

/-- **Erratum witness for Algorithm 5 (lines 1581 & 1595–1596)**: on `m = 3`, `g = ![1, 3, 4]`,
`H = 5`, `X = {0}` (satisfying `0 < g j ≤ H` and `H < ∑ j, g j`), adding `1` stays feasible,
adding `2` makes `Xn = {0, 1, 2}` infeasible (`8 > 5`), and removing any subset of `X` (or running
`paperRemoveFromXOnly` in any order) leaves `{1, 2}` with cost `7 > 5` (still infeasible). -/
theorem simAnneal_paperRemoval_infeasible_witness :
    let g : Fin 3 → ℝ := ![1, 3, 4]; let H : ℝ := 5
    let X : Finset (Fin 3) := {0}; let Xn : Finset (Fin 3) := {0, 1, 2}
    0 < H ∧ (∀ j, 0 < g j ∧ g j ≤ H) ∧ H < ∑ j, g j ∧
      IsFeasiblePortfolio g H X ∧ IsFeasiblePortfolio g H (insert 1 X) ∧
      insert 2 (insert 1 X) = Xn ∧ ¬ IsFeasiblePortfolio g H Xn ∧
      ¬ IsFeasiblePortfolio g H (Xn \ X) ∧
      (∀ R : Finset (Fin 3), R ⊆ X → ¬ IsFeasiblePortfolio g H (Xn \ R)) ∧
      (∀ order : List (Fin 3),
        ¬ IsFeasiblePortfolio g H (paperRemoveFromXOnly g H X order Xn)) := by
  intro g H X Xn
  have hg_nn : ∀ j : Fin 3, 0 ≤ g j := fun j ↦ by fin_cases j <;> norm_num [g]
  have h12_cost : ∑ j ∈ ({1, 2} : Finset (Fin 3)), g j = 7 := by
    rw [Finset.sum_pair (by decide)]; norm_num [g]
  have h12_sub_sdiff : ({1, 2} : Finset (Fin 3)) ⊆ Xn \ X := fun j hj ↦ by
    fin_cases j <;> simp_all [Xn, X]
  have hnot_feas_of_sup : ∀ S : Finset (Fin 3), ({1, 2} : Finset (Fin 3)) ⊆ S →
      ¬ IsFeasiblePortfolio g H S := fun S hsub hfeas ↦ by
    rw [isFeasiblePortfolio_iff] at hfeas
    linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hg_nn j]
  refine ⟨by norm_num [H], fun j ↦ by fin_cases j <;> norm_num [g, H],
    by norm_num [Fin.sum_univ_three, g, H],
    by rw [isFeasiblePortfolio_iff]; norm_num [X, g, H],
    by rw [isFeasiblePortfolio_iff, Finset.sum_insert (by decide), Finset.sum_singleton]
       norm_num [g, H],
    by ext j; fin_cases j <;> simp [X, Xn],
    hnot_feas_of_sup Xn (fun j hj ↦ by fin_cases j <;> simp_all [Xn]),
    hnot_feas_of_sup (Xn \ X) h12_sub_sdiff,
    fun R hR ↦ hnot_feas_of_sup (Xn \ R)
      (h12_sub_sdiff.trans (Finset.sdiff_subset_sdiff Finset.Subset.rfl hR)),
    fun order ↦ hnot_feas_of_sup (paperRemoveFromXOnly g H X order Xn)
      (h12_sub_sdiff.trans (sdiff_subset_paperRemoveFromXOnly g H X order Xn))⟩

private noncomputable def restoreStep (g : Fin m → ℝ) (H : ℝ) (cur : Finset (Fin m)) (j : Fin m) :
    Finset (Fin m) :=
  if ∑ i ∈ cur, g i ≤ H then cur else cur.erase j

/-- Repaired neighbor-repair step for Algorithm 5: removes elements of `Xn` along `order`
(and any remaining schools in `List.finRange m` if `order` did not finish restoring feasibility)
until `∑ i ∈ cur, g i ≤ H`. -/
noncomputable def restoreFeasible (g : Fin m → ℝ) (H : ℝ) (order : List (Fin m))
    (Xn : Finset (Fin m)) : Finset (Fin m) :=
  (order ++ List.finRange m).foldl
    (fun cur j ↦ if ∑ i ∈ cur, g i ≤ H then cur else cur.erase j) Xn
/-- Definitional formula for `restoreFeasible`. -/
theorem restoreFeasible_def (g : Fin m → ℝ) (H : ℝ) (order : List (Fin m))
    (Xn : Finset (Fin m)) :
    restoreFeasible g H order Xn =
      (order ++ List.finRange m).foldl
        (fun cur j ↦ if ∑ i ∈ cur, g i ≤ H then cur else cur.erase j) Xn := rfl

private lemma restoreStep_foldl_subset (g : Fin m → ℝ) (H : ℝ) :
    ∀ (l : List (Fin m)) (cur : Finset (Fin m)), l.foldl (restoreStep g H) cur ⊆ cur := by
  intro l; induction l with
  | nil => intro cur; exact Finset.Subset.rfl
  | cons a l ih =>
    intro cur; rw [List.foldl_cons]; dsimp only [restoreStep]
    split_ifs
    · exact ih cur
    · exact (ih (cur.erase a)).trans (Finset.erase_subset _ _)

private lemma restoreStep_foldl_of_feasible (g : Fin m → ℝ) (H : ℝ) :
    ∀ (l : List (Fin m)) {cur : Finset (Fin m)},
      IsFeasiblePortfolio g H cur → l.foldl (restoreStep g H) cur = cur := by
  intro l; induction l with
  | nil => intro cur _; rfl
  | cons a l ih =>
    intro cur hcur; rw [isFeasiblePortfolio_iff] at hcur
    rw [List.foldl_cons, show restoreStep g H cur a = cur from by simp [restoreStep, hcur]]
    exact ih hcur

private lemma restoreStep_foldl_spec (g : Fin m → ℝ) (H : ℝ) :
    ∀ (l : List (Fin m)) (cur : Finset (Fin m)),
      IsFeasiblePortfolio g H (l.foldl (restoreStep g H) cur) ∨
        l.foldl (restoreStep g H) cur ⊆ cur \ l.toFinset := by
  intro l; induction l with
  | nil => intro cur; right; simp
  | cons a l ih =>
    intro cur; rw [List.foldl_cons]
    by_cases hfeas : ∑ i ∈ cur, g i ≤ H
    · have hcur : IsFeasiblePortfolio g H cur := (isFeasiblePortfolio_iff g H cur).mpr hfeas
      left; rw [show restoreStep g H cur a = cur from by simp [restoreStep, hfeas],
        restoreStep_foldl_of_feasible g H l hcur]; exact hcur
    · rw [show restoreStep g H cur a = cur.erase a from by simp [restoreStep, hfeas]]
      rcases ih (cur.erase a) with hok | hsub
      · exact Or.inl hok
      · right; refine hsub.trans fun x hx ↦ ?_
        simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset, List.toFinset_cons,
          Finset.mem_insert, not_or] at hx ⊢
        exact ⟨hx.1.2, hx.1.1, hx.2⟩

/-- `restoreFeasible` returns a subset of `Xn`. -/
theorem restoreFeasible_subset (g : Fin m → ℝ) (H : ℝ) (order : List (Fin m))
    (Xn : Finset (Fin m)) : restoreFeasible g H order Xn ⊆ Xn := by
  rw [restoreFeasible_def]; exact restoreStep_foldl_subset g H (order ++ List.finRange m) Xn

/-- When `Xn` is already feasible, `restoreFeasible` leaves `Xn` unchanged. -/
theorem restoreFeasible_of_isFeasiblePortfolio (g : Fin m → ℝ) (H : ℝ) (order : List (Fin m))
    {Xn : Finset (Fin m)} (hXn : IsFeasiblePortfolio g H Xn) :
    restoreFeasible g H order Xn = Xn := by
  rw [restoreFeasible_def]; exact restoreStep_foldl_of_feasible g H (order ++ List.finRange m) hXn

/-- Whenever `0 ≤ H`, `restoreFeasible g H order Xn` is a feasible portfolio. -/
theorem restoreFeasible_isFeasiblePortfolio (g : Fin m → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (order : List (Fin m)) (Xn : Finset (Fin m)) :
    IsFeasiblePortfolio g H (restoreFeasible g H order Xn) := by
  rw [restoreFeasible_def]
  change IsFeasiblePortfolio g H ((order ++ List.finRange m).foldl (restoreStep g H) Xn)
  rcases restoreStep_foldl_spec g H (order ++ List.finRange m) Xn with hok | hsub
  · exact hok
  · have hempty : (order ++ List.finRange m).foldl (restoreStep g H) Xn = ∅ :=
      Finset.eq_empty_of_forall_notMem fun x hx ↦ by
        have hx' := hsub hx
        rw [Finset.mem_sdiff, List.mem_toFinset, List.mem_append] at hx'
        exact hx'.2 (Or.inr (List.mem_finRange x))
    rw [hempty]; exact isFeasiblePortfolio_empty g hH

/-- Adds schools from `order` outside `X` into `X` while `∑ i ∈ cur, g i ≤ H`. -/
noncomputable def addUntilInfeasible (g : Fin m → ℝ) (H : ℝ) (order : List (Fin m))
    (X : Finset (Fin m)) : Finset (Fin m) :=
  order.foldl
    (fun cur j ↦ if ∑ i ∈ cur, g i ≤ H then if j ∈ X then cur else insert j cur else cur) X
/-- Definitional formula for `addUntilInfeasible`. -/
theorem addUntilInfeasible_def (g : Fin m → ℝ) (H : ℝ) (order : List (Fin m))
    (X : Finset (Fin m)) :
    addUntilInfeasible g H order X =
      order.foldl
        (fun cur j ↦ if ∑ i ∈ cur, g i ≤ H then if j ∈ X then cur else insert j cur else cur)
        X := rfl

/-- `X` is always a subset of `addUntilInfeasible g H order X`. -/
theorem subset_addUntilInfeasible (g : Fin m → ℝ) (H : ℝ) (order : List (Fin m))
    (X : Finset (Fin m)) : X ⊆ addUntilInfeasible g H order X := by
  rw [addUntilInfeasible_def]
  have haux : ∀ (l : List (Fin m)) (cur : Finset (Fin m)),
      cur ⊆ l.foldl
        (fun c j ↦ if ∑ i ∈ c, g i ≤ H then if j ∈ X then c else insert j c else c) cur := by
    intro l; induction l with
    | nil => intro cur; exact Finset.Subset.rfl
    | cons a l ih =>
      intro cur; rw [List.foldl_cons]; refine Finset.Subset.trans ?_ (ih _)
      split_ifs; exacts [Finset.Subset.rfl, Finset.subset_insert _ _, Finset.Subset.rfl]
  exact haux order X

/-- Repaired neighbor proposal for Algorithm 5: copies `X`, adds schools along `addOrder` until
infeasible, and restores feasibility along `remOrder` via `restoreFeasible`. -/
noncomputable def proposeNeighbor (g : Fin m → ℝ) (H : ℝ) (addOrder remOrder : List (Fin m))
    (X : Finset (Fin m)) : Finset (Fin m) :=
  restoreFeasible g H remOrder (addUntilInfeasible g H addOrder X)
/-- Definitional formula for `proposeNeighbor`. -/
theorem proposeNeighbor_def (g : Fin m → ℝ) (H : ℝ) (addOrder remOrder : List (Fin m))
    (X : Finset (Fin m)) :
    proposeNeighbor g H addOrder remOrder X =
      restoreFeasible g H remOrder (addUntilInfeasible g H addOrder X) := rfl

/-- Whenever `0 ≤ H`, `proposeNeighbor g H addOrder remOrder X` is a feasible portfolio. -/
theorem proposeNeighbor_isFeasiblePortfolio (g : Fin m → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (addOrder remOrder : List (Fin m)) (X : Finset (Fin m)) :
    IsFeasiblePortfolio g H (proposeNeighbor g H addOrder remOrder X) :=
  restoreFeasible_isFeasiblePortfolio g hH remOrder _

end NeighborRepair

/-! ### 3. Metropolis Acceptance, `PMF` Markov Chain, and Simulated Annealing Runner -/

section SimulatedAnnealing
variable {m : ℕ}

/-- Metropolis acceptance probability: `1` if `0 ≤ Δ`, `exp (Δ / T)` if `Δ < 0 ∧ 0 < T`, and `0`
otherwise. -/
noncomputable def metropolisAcceptProb (Δ T : ℝ) : ℝ≥0 :=
  if 0 ≤ Δ then 1
  else if 0 < T then Real.toNNReal (Real.exp (Δ / T))
  else 0
/-- Definitional formula for `metropolisAcceptProb`. -/
theorem metropolisAcceptProb_def (Δ T : ℝ) :
    metropolisAcceptProb Δ T =
      if 0 ≤ Δ then 1
      else if 0 < T then Real.toNNReal (Real.exp (Δ / T))
      else 0 := rfl

/-- When `0 ≤ Δ`, `metropolisAcceptProb Δ T = 1`. -/
@[simp] theorem metropolisAcceptProb_of_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) (T : ℝ) :
    metropolisAcceptProb Δ T = 1 := by
  rw [metropolisAcceptProb_def]; split_ifs; rfl

/-- When `Δ < 0` and `0 < T`, `metropolisAcceptProb Δ T` has real value `Real.exp (Δ / T)`. -/
@[simp] theorem metropolisAcceptProb_of_neg_of_pos {Δ T : ℝ} (hΔ : Δ < 0) (hT : 0 < T) :
    (metropolisAcceptProb Δ T : ℝ) = Real.exp (Δ / T) := by
  have hnΔ : ¬ 0 ≤ Δ := hΔ.not_ge
  rw [metropolisAcceptProb_def]; split_ifs
  exact Real.coe_toNNReal _ (Real.exp_pos _).le

/-- When `Δ < 0` and `T ≤ 0`, `metropolisAcceptProb Δ T = 0`. -/
@[simp] theorem metropolisAcceptProb_of_neg_of_nonpos {Δ T : ℝ} (hΔ : Δ < 0) (hT : T ≤ 0) :
    metropolisAcceptProb Δ T = 0 := by
  have hnΔ : ¬ 0 ≤ Δ := hΔ.not_ge
  have hnT : ¬ 0 < T := hT.not_gt
  rw [metropolisAcceptProb_def]; split_ifs; rfl

/-- `metropolisAcceptProb Δ T` is always at most `1`. -/
theorem metropolisAcceptProb_le_one (Δ T : ℝ) : metropolisAcceptProb Δ T ≤ 1 := by
  rw [metropolisAcceptProb_def]
  split_ifs with h1 h2
  · exact le_rfl
  · exact Real.toNNReal_le_one.mpr
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (not_le.mp h1).le h2.le))
  · exact zero_le

/-- Non-deprecated Bernoulli probability mass function on `Bool` assigning mass `p` to `true`
and `1 - p` to `false`. -/
noncomputable def bernoulliBoolPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ cond b (p : ℝ≥0∞) ((1 - p : ℝ≥0) : ℝ≥0∞))
    (by
      rw [Fintype.sum_bool]
      simp only [Bool.cond_true, Bool.cond_false, ← ENNReal.coe_add,
        add_tsub_cancel_of_le hp, ENNReal.coe_one])
/-- Definitional formula for `bernoulliBoolPMF`. -/
theorem bernoulliBoolPMF_apply (p : ℝ≥0) (hp : p ≤ 1) (b : Bool) :
    bernoulliBoolPMF p hp b = cond b (p : ℝ≥0∞) ((1 - p : ℝ≥0) : ℝ≥0∞) := rfl
/-- Evaluation of `bernoulliBoolPMF` at `true`. -/
@[simp] theorem bernoulliBoolPMF_true (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliBoolPMF p hp true = p := rfl
/-- Evaluation of `bernoulliBoolPMF` at `false`. -/
@[simp] theorem bernoulliBoolPMF_false (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliBoolPMF p hp false = ((1 - p : ℝ≥0) : ℝ≥0∞) := rfl
/-- Support characterization for `bernoulliBoolPMF`. -/
theorem mem_support_bernoulliBoolPMF_iff {p : ℝ≥0} (hp : p ≤ 1) (b : Bool) :
    b ∈ (bernoulliBoolPMF p hp).support ↔ cond b (p ≠ 0) (p ≠ 1) := by
  cases b with
  | false =>
    simp only [PMF.mem_support_iff, bernoulliBoolPMF_false, Bool.cond_false, ne_eq,
      ENNReal.coe_eq_zero, tsub_eq_zero_iff_le]
    exact not_congr ⟨fun h ↦ le_antisymm hp h, fun h ↦ h.ge⟩
  | true =>
    simp only [PMF.mem_support_iff, bernoulliBoolPMF_true, Bool.cond_true, ne_eq,
      ENNReal.coe_eq_zero]

/-- One Metropolis transition `PMF` over `(current, bestSoFar)` given candidate neighbor `Xn` and
temperature `T`. -/
noncomputable def metropolisStepPMF (t₀ : ℝ) (t f : Fin m → ℝ) (T : ℝ)
    (cur best Xn : Finset (Fin m)) : PMF (Finset (Fin m) × Finset (Fin m)) :=
  let vNew := portfolioVal t₀ t f Xn
  let Δ := vNew - portfolioVal t₀ t f cur
  (bernoulliBoolPMF (metropolisAcceptProb Δ T) (metropolisAcceptProb_le_one Δ T)).map
    fun accept ↦
      if accept then (Xn, if portfolioVal t₀ t f best ≤ vNew then Xn else best) else (cur, best)
/-- Definitional formula for `metropolisStepPMF`. -/
theorem metropolisStepPMF_def (t₀ : ℝ) (t f : Fin m → ℝ) (T : ℝ)
    (cur best Xn : Finset (Fin m)) :
    metropolisStepPMF t₀ t f T cur best Xn =
      let vNew := portfolioVal t₀ t f Xn
      let Δ := vNew - portfolioVal t₀ t f cur
      (bernoulliBoolPMF (metropolisAcceptProb Δ T) (metropolisAcceptProb_le_one Δ T)).map
        fun accept ↦
          if accept then (Xn, if portfolioVal t₀ t f best ≤ vNew then Xn else best)
          else (cur, best) := rfl

/-- Any outcome in the support of `metropolisStepPMF` is either the accepted state or `(cur,
best)`. -/
theorem metropolisStepPMF_support_subset (t₀ : ℝ) (t f : Fin m → ℝ) (T : ℝ)
    (cur best Xn : Finset (Fin m)) {s : Finset (Fin m) × Finset (Fin m)}
    (hs : s ∈ (metropolisStepPMF t₀ t f T cur best Xn).support) :
    s = (Xn, if portfolioVal t₀ t f best ≤ portfolioVal t₀ t f Xn then Xn else best) ∨
      s = (cur, best) := by
  rw [metropolisStepPMF_def, PMF.mem_support_map_iff] at hs
  obtain ⟨b, _, rfl⟩ := hs; cases b <;> simp

/-- When `portfolioVal t₀ t f cur ≤ portfolioVal t₀ t f Xn`, `metropolisStepPMF` deterministically
accepts `Xn`. -/
theorem metropolisStepPMF_of_le (t₀ : ℝ) (t f : Fin m → ℝ) (T : ℝ)
    {cur best Xn : Finset (Fin m)} (hle : portfolioVal t₀ t f cur ≤ portfolioVal t₀ t f Xn) :
    metropolisStepPMF t₀ t f T cur best Xn =
      PMF.pure (Xn, if portfolioVal t₀ t f best ≤ portfolioVal t₀ t f Xn then Xn else best) := by
  ext s; have hΔ : 0 ≤ portfolioVal t₀ t f Xn - portfolioVal t₀ t f cur := sub_nonneg.mpr hle
  rw [metropolisStepPMF_def]
  simp only [metropolisAcceptProb_of_nonneg hΔ T, PMF.map_apply, PMF.pure_apply, tsum_bool,
    bernoulliBoolPMF_true, bernoulliBoolPMF_false]
  simp

/-- When `portfolioVal t₀ t f Xn < portfolioVal t₀ t f cur` and `T ≤ 0`, `metropolisStepPMF`
deterministically stays at `(cur, best)`. -/
theorem metropolisStepPMF_of_lt_of_nonpos (t₀ : ℝ) (t f : Fin m → ℝ) {T : ℝ} (hT : T ≤ 0)
    {cur best Xn : Finset (Fin m)} (hlt : portfolioVal t₀ t f Xn < portfolioVal t₀ t f cur) :
    metropolisStepPMF t₀ t f T cur best Xn = PMF.pure (cur, best) := by
  ext s; have hΔ : portfolioVal t₀ t f Xn - portfolioVal t₀ t f cur < 0 := sub_neg.mpr hlt
  rw [metropolisStepPMF_def]
  simp only [metropolisAcceptProb_of_neg_of_nonpos hΔ hT, PMF.map_apply, PMF.pure_apply,
    tsum_bool, bernoulliBoolPMF_true, bernoulliBoolPMF_false]
  simp

/-- Support feasibility for `metropolisStepPMF`. -/
theorem metropolisStepPMF_support_isFeasiblePortfolio (t₀ : ℝ) (t f g : Fin m → ℝ) (H T : ℝ)
    {cur best Xn : Finset (Fin m)} (hcur : IsFeasiblePortfolio g H cur)
    (hbest : IsFeasiblePortfolio g H best) (hXn : IsFeasiblePortfolio g H Xn)
    {s : Finset (Fin m) × Finset (Fin m)}
    (hs : s ∈ (metropolisStepPMF t₀ t f T cur best Xn).support) :
    IsFeasiblePortfolio g H s.1 ∧ IsFeasiblePortfolio g H s.2 := by
  rcases metropolisStepPMF_support_subset t₀ t f T cur best Xn hs with rfl | rfl
  · refine ⟨hXn, ?_⟩; split_ifs <;> assumption
  · exact ⟨hcur, hbest⟩

/-- Support best-value monotonicity for `metropolisStepPMF`. -/
theorem metropolisStepPMF_support_best_mono (t₀ : ℝ) (t f : Fin m → ℝ) (T : ℝ)
    (cur best Xn : Finset (Fin m)) {s : Finset (Fin m) × Finset (Fin m)}
    (hs : s ∈ (metropolisStepPMF t₀ t f T cur best Xn).support) :
    portfolioVal t₀ t f best ≤ portfolioVal t₀ t f s.2 := by
  rcases metropolisStepPMF_support_subset t₀ t f T cur best Xn hs with rfl | rfl
  · dsimp only; split_ifs with h; exacts [h, le_rfl]
  · exact le_rfl

/-- Support invariant `v(cur') ≤ v(best')` for `metropolisStepPMF`. -/
theorem metropolisStepPMF_support_cur_le_best (t₀ : ℝ) (t f : Fin m → ℝ) (T : ℝ)
    {cur best : Finset (Fin m)} (hcb : portfolioVal t₀ t f cur ≤ portfolioVal t₀ t f best)
    (Xn : Finset (Fin m)) {s : Finset (Fin m) × Finset (Fin m)}
    (hs : s ∈ (metropolisStepPMF t₀ t f T cur best Xn).support) :
    portfolioVal t₀ t f s.1 ≤ portfolioVal t₀ t f s.2 := by
  rcases metropolisStepPMF_support_subset t₀ t f T cur best Xn hs with rfl | rfl
  · dsimp only; split_ifs with h; exacts [le_rfl, (not_le.mp h).le]
  · exact hcb

/-- Uniform distribution on pairs of school permutations `(σ₁, σ₂)` used to sample random
addition and removal orders in Algorithm 5. -/
noncomputable def uniformPermPairPMF (m : ℕ) :
    PMF (Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) :=
  PMF.ofFintype
    (fun _ ↦ (Fintype.card (Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) : ℝ≥0∞)⁻¹)
    (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
        (ENNReal.natCast_ne_top _))

/-- One full stochastic iteration of Algorithm 5 as a Markov transition kernel `PMF` over
`(current, bestSoFar)`. -/
noncomputable def simAnnealStepPMF (t₀ : ℝ) (t f g : Fin m → ℝ) (H T : ℝ)
    (state : Finset (Fin m) × Finset (Fin m)) : PMF (Finset (Fin m) × Finset (Fin m)) :=
  (uniformPermPairPMF m).bind fun p ↦
    let Xn := proposeNeighbor g H ((List.finRange m).map p.1) ((List.finRange m).map p.2) state.1
    metropolisStepPMF t₀ t f T state.1 state.2 Xn

/-- `N`-step `PMF` Markov chain for Algorithm 5 starting at `(greedyRatioInit, greedyRatioInit)`
with cooling schedule `T * r ^ i`. -/
noncomputable def simAnnealChainPMF (t₀ : ℝ) (t f g : Fin m → ℝ) (H T r : ℝ) :
    ℕ → PMF (Finset (Fin m) × Finset (Fin m))
  | 0 => let init := greedyRatioInit t f g H; PMF.pure (init, init)
  | i + 1 => (simAnnealChainPMF t₀ t f g H T r i).bind (simAnnealStepPMF t₀ t f g H (T * r ^ i))
/-- Base distribution of `simAnnealChainPMF` at iteration `0`. -/
@[simp] theorem simAnnealChainPMF_zero (t₀ : ℝ) (t f g : Fin m → ℝ) (H T r : ℝ) :
    simAnnealChainPMF t₀ t f g H T r 0 =
      PMF.pure (greedyRatioInit t f g H, greedyRatioInit t f g H) := rfl
/-- Step recurrence of `simAnnealChainPMF` at iteration `i + 1`. -/
@[simp] theorem simAnnealChainPMF_succ (t₀ : ℝ) (t f g : Fin m → ℝ) (H T r : ℝ) (i : ℕ) :
    simAnnealChainPMF t₀ t f g H T r (i + 1) =
      (simAnnealChainPMF t₀ t f g H T r i).bind (simAnnealStepPMF t₀ t f g H (T * r ^ i)) := rfl

/-- Every state in the support of `simAnnealChainPMF` has feasible `current` and `bestSoFar`
whenever `0 ≤ H`. -/
theorem simAnnealChainPMF_support_isFeasiblePortfolio (t₀ : ℝ) (t f g : Fin m → ℝ) {H : ℝ}
    (hH : 0 ≤ H) (T r : ℝ) (N : ℕ) {s : Finset (Fin m) × Finset (Fin m)}
    (hs : s ∈ (simAnnealChainPMF t₀ t f g H T r N).support) :
    IsFeasiblePortfolio g H s.1 ∧ IsFeasiblePortfolio g H s.2 := by
  induction N generalizing s with
  | zero =>
    rw [simAnnealChainPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hs; subst hs
    exact ⟨greedyRatioInit_isFeasiblePortfolio t f g hH,
      greedyRatioInit_isFeasiblePortfolio t f g hH⟩
  | succ i ih =>
    rw [simAnnealChainPMF_succ, PMF.mem_support_bind_iff] at hs
    obtain ⟨state, hstate, hs'⟩ := hs; obtain ⟨h1, h2⟩ := ih hstate
    rw [simAnnealStepPMF, PMF.mem_support_bind_iff] at hs'; obtain ⟨p, _, hs''⟩ := hs'
    exact metropolisStepPMF_support_isFeasiblePortfolio t₀ t f g H (T * r ^ i) h1 h2
      (proposeNeighbor_isFeasiblePortfolio g hH _ _ state.1) hs''

/-- Every state in the support of `simAnnealChainPMF` satisfies
`v(greedyRatioInit) ≤ v(bestSoFar)` and `v(current) ≤ v(bestSoFar)`. -/
theorem simAnnealChainPMF_support_best_monotone (t₀ : ℝ) (t f g : Fin m → ℝ) (H T r : ℝ)
    (N : ℕ) {s : Finset (Fin m) × Finset (Fin m)}
    (hs : s ∈ (simAnnealChainPMF t₀ t f g H T r N).support) :
    portfolioVal t₀ t f (greedyRatioInit t f g H) ≤ portfolioVal t₀ t f s.2 ∧
      portfolioVal t₀ t f s.1 ≤ portfolioVal t₀ t f s.2 := by
  induction N generalizing s with
  | zero =>
    rw [simAnnealChainPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hs; subst hs
    exact ⟨le_rfl, le_rfl⟩
  | succ i ih =>
    rw [simAnnealChainPMF_succ, PMF.mem_support_bind_iff] at hs
    obtain ⟨state, hstate, hs'⟩ := hs; obtain ⟨hinit, hcb⟩ := ih hstate
    rw [simAnnealStepPMF, PMF.mem_support_bind_iff] at hs'; obtain ⟨p, _, hs''⟩ := hs'
    exact ⟨hinit.trans (metropolisStepPMF_support_best_mono t₀ t f (T * r ^ i)
        state.1 state.2 _ hs''),
      metropolisStepPMF_support_cur_le_best t₀ t f (T * r ^ i) hcb _ hs''⟩

/-- One deterministic step of Algorithm 5 given random-choice triple `(addOrder, remOrder, u)`. -/
noncomputable def simAnnealStep (t₀ : ℝ) (t f g : Fin m → ℝ) (H T : ℝ)
    (choice : List (Fin m) × List (Fin m) × ℝ)
    (state : Finset (Fin m) × Finset (Fin m)) : Finset (Fin m) × Finset (Fin m) :=
  let Xn := proposeNeighbor g H choice.1 choice.2.1 state.1
  let vNew := portfolioVal t₀ t f Xn
  let Δ := vNew - portfolioVal t₀ t f state.1
  if 0 ≤ Δ ∨ (0 ≤ choice.2.2 ∧ choice.2.2 < (metropolisAcceptProb Δ T : ℝ)) then
    (Xn, if portfolioVal t₀ t f state.2 ≤ vNew then Xn else state.2)
  else state
/-- Definitional formula for `simAnnealStep`. -/
theorem simAnnealStep_def (t₀ : ℝ) (t f g : Fin m → ℝ) (H T : ℝ)
    (choice : List (Fin m) × List (Fin m) × ℝ)
    (state : Finset (Fin m) × Finset (Fin m)) :
    simAnnealStep t₀ t f g H T choice state =
      let Xn := proposeNeighbor g H choice.1 choice.2.1 state.1
      let vNew := portfolioVal t₀ t f Xn
      let Δ := vNew - portfolioVal t₀ t f state.1
      if 0 ≤ Δ ∨ (0 ≤ choice.2.2 ∧ choice.2.2 < (metropolisAcceptProb Δ T : ℝ)) then
        (Xn, if portfolioVal t₀ t f state.2 ≤ vNew then Xn else state.2)
      else state := rfl

/-- Deterministic `N`-iteration trajectory runner for Algorithm 5 given step choices
`choices : ℕ → List (Fin m) × List (Fin m) × ℝ`, returning `(current, bestSoFar)`. -/
noncomputable def simAnnealRun (t₀ : ℝ) (t f g : Fin m → ℝ) (H T r : ℝ) (N : ℕ)
    (choices : ℕ → List (Fin m) × List (Fin m) × ℝ) : Finset (Fin m) × Finset (Fin m) :=
  match N with
  | 0 => let init := greedyRatioInit t f g H; (init, init)
  | i + 1 =>
    simAnnealStep t₀ t f g H (T * r ^ i) (choices i) (simAnnealRun t₀ t f g H T r i choices)
/-- Base value of `simAnnealRun` at `0` iterations. -/
@[simp] theorem simAnnealRun_zero (t₀ : ℝ) (t f g : Fin m → ℝ) (H T r : ℝ)
    (choices : ℕ → List (Fin m) × List (Fin m) × ℝ) :
    simAnnealRun t₀ t f g H T r 0 choices =
      (greedyRatioInit t f g H, greedyRatioInit t f g H) := rfl
/-- Step equation of `simAnnealRun` at `i + 1` iterations. -/
@[simp] theorem simAnnealRun_succ (t₀ : ℝ) (t f g : Fin m → ℝ) (H T r : ℝ) (i : ℕ)
    (choices : ℕ → List (Fin m) × List (Fin m) × ℝ) :
    simAnnealRun t₀ t f g H T r (i + 1) choices =
      simAnnealStep t₀ t f g H (T * r ^ i) (choices i)
        (simAnnealRun t₀ t f g H T r i choices) := rfl

/-- When `0 ≤ H`, both `current` and `bestSoFar` returned by `simAnnealRun` are feasible
portfolios. -/
theorem simAnnealRun_isFeasiblePortfolio (t₀ : ℝ) (t f g : Fin m → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (T r : ℝ) (N : ℕ) (choices : ℕ → List (Fin m) × List (Fin m) × ℝ) :
    IsFeasiblePortfolio g H (simAnnealRun t₀ t f g H T r N choices).1 ∧
      IsFeasiblePortfolio g H (simAnnealRun t₀ t f g H T r N choices).2 := by
  induction N with
  | zero =>
    exact ⟨greedyRatioInit_isFeasiblePortfolio t f g hH,
      greedyRatioInit_isFeasiblePortfolio t f g hH⟩
  | succ i ih =>
    rw [simAnnealRun_succ, simAnnealStep_def]; dsimp only; split_ifs
    · exact ⟨proposeNeighbor_isFeasiblePortfolio g hH _ _ _,
        proposeNeighbor_isFeasiblePortfolio g hH _ _ _⟩
    · exact ⟨proposeNeighbor_isFeasiblePortfolio g hH _ _ _, ih.2⟩
    · exact ih

/-- The `bestSoFar` portfolio value along `simAnnealRun` is monotone nondecreasing in step count
(`N₁ ≤ N₂`). -/
theorem simAnnealRun_best_step_le (t₀ : ℝ) (t f g : Fin m → ℝ) (H T r : ℝ)
    (choices : ℕ → List (Fin m) × List (Fin m) × ℝ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    portfolioVal t₀ t f (simAnnealRun t₀ t f g H T r N₁ choices).2 ≤
      portfolioVal t₀ t f (simAnnealRun t₀ t f g H T r N₂ choices).2 := by
  induction N₂ with
  | zero => obtain rfl : N₁ = 0 := Nat.le_zero.mp hN; exact le_rfl
  | succ i ih =>
    rcases Nat.le_succ_iff.mp hN with hle | rfl
    · refine (ih hle).trans ?_; rw [simAnnealRun_succ, simAnnealStep_def]; dsimp only
      split_ifs with _ hbest; exacts [hbest, le_rfl, le_rfl]
    · exact le_rfl

/-- `simAnnealRun` never returns a best portfolio worse than `greedyRatioInit`. -/
theorem simAnnealRun_best_monotone (t₀ : ℝ) (t f g : Fin m → ℝ) (H T r : ℝ) (N : ℕ)
    (choices : ℕ → List (Fin m) × List (Fin m) × ℝ) :
    portfolioVal t₀ t f (greedyRatioInit t f g H) ≤
      portfolioVal t₀ t f (simAnnealRun t₀ t f g H T r N choices).2 := by
  simpa using simAnnealRun_best_step_le t₀ t f g H T r choices (Nat.zero_le N)

/-- `simAnnealRun` maintains `v(current) ≤ v(bestSoFar)` at every step. -/
theorem simAnnealRun_cur_le_best (t₀ : ℝ) (t f g : Fin m → ℝ) (H T r : ℝ) (N : ℕ)
    (choices : ℕ → List (Fin m) × List (Fin m) × ℝ) :
    portfolioVal t₀ t f (simAnnealRun t₀ t f g H T r N choices).1 ≤
      portfolioVal t₀ t f (simAnnealRun t₀ t f g H T r N choices).2 := by
  induction N with
  | zero => exact le_rfl
  | succ i ih =>
    rw [simAnnealRun_succ, simAnnealStep_def]; dsimp only; split_ifs with _ hbest
    · exact le_rfl
    · exact (not_le.mp hbest).le
    · exact ih

/-- Cooling-schedule invariants: when `0 ≤ T` and `r ∈ [0, 1]`, temperatures `T * r ^ i` stay
nonnegative and nonincreasing. -/
theorem simAnnealTemp_nonneg_antitone {T r : ℝ} (hT : 0 ≤ T) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (i : ℕ) : 0 ≤ T * r ^ i ∧ T * r ^ (i + 1) ≤ T * r ^ i := by
  have hpow : 0 ≤ r ^ i := pow_nonneg hr0 i
  refine ⟨mul_nonneg hT hpow, ?_⟩
  rw [pow_succ]
  calc T * (r ^ i * r) = (T * r ^ i) * r := by ring
    _ ≤ (T * r ^ i) * 1 := mul_le_mul_of_nonneg_left hr1 (mul_nonneg hT hpow)
    _ = T * r ^ i := mul_one _

private lemma twoSchoolZeroOpt_market {ε : ℝ} (hε : 0 < ε) :
    let H : ℝ := max 3 (4 / ε)
    let t : Fin 2 → ℝ := ![2, H]; let f : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let g : Fin 2 → ℝ := ![1, H]
    0 < H ∧ (∀ j, 0 < t j) ∧ StrictMono t ∧ (∀ j, 0 < f j ∧ f j ≤ 1) ∧
      (∀ j, 0 < g j ∧ g j ≤ H) ∧ H < ∑ j, g j ∧ IsOptimalPortfolio 0 t f g H {1} ∧
      greedyRatioInit t f g H = {0} ∧
      portfolioVal 0 t f {0} < ε * portfolioVal 0 t f {1} ∧
      proposeNeighbor g H [1] [1, 0] {0} = {0} ∧
      proposeNeighbor g H [0, 1] [1, 0] {0} = {0} := by
  intro H t f g
  have hH3 : 3 ≤ H := le_max_left 3 (4 / ε)
  have hH4 : 4 / ε ≤ H := le_max_right 3 (4 / ε)
  have hH_pos : 0 < H := lt_of_lt_of_le (by norm_num) hH3
  have hopt : IsOptimalPortfolio 0 t f g H {1} := by
    rw [isOptimalPortfolio_iff]
    refine ⟨by rw [isFeasiblePortfolio_iff]; simp [g], fun Y hY ↦ ?_⟩
    rw [isFeasiblePortfolio_iff] at hY
    have hnot_both : ¬ ((0 : Fin 2) ∈ Y ∧ (1 : Fin 2) ∈ Y) := by
      rintro ⟨h0, h1⟩
      have hY_eq : Y = Finset.univ := by ext x; fin_cases x <;> simp [h0, h1]
      rw [hY_eq, Fin.sum_univ_two] at hY
      simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one] at hY; linarith
    have hval1 : portfolioVal 0 t f {1} = H / 2 := by
      rw [portfolioVal_singleton]; simp only [f, t, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    rw [hval1]
    by_cases h1Y : (1 : Fin 2) ∈ Y
    · have h0Y : (0 : Fin 2) ∉ Y := fun h0 ↦ hnot_both ⟨h0, h1Y⟩
      rw [show Y = {1} from by ext x; fin_cases x <;> simp [h0Y, h1Y], hval1]
    · by_cases h0Y : (0 : Fin 2) ∈ Y
      · rw [show Y = {0} from by ext x; fin_cases x <;> simp [h0Y, h1Y], portfolioVal_singleton]
        simp only [f, t, Matrix.cons_val_zero]; linarith
      · rw [show Y = ∅ from by ext x; fin_cases x <;> simp [h0Y, h1Y], portfolioVal_empty]; linarith
  have hratio : f 1 * t 1 / g 1 < f 0 * t 0 / g 0 := by
    simp only [f, t, g, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [div_one, mul_div_cancel_right₀ _ hH_pos.ne']; norm_num
  have hinit : greedyRatioInit t f g H = {0} :=
    greedyRatioInit_two_schools_eq_zero hratio (by simp only [g, Matrix.cons_val_zero]; linarith)
      (by simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
  have hgap : portfolioVal 0 t f {0} < ε * portfolioVal 0 t f {1} := by
    rw [portfolioVal_singleton, portfolioVal_singleton]
    simp only [f, t, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : 4 ≤ ε * H := (div_le_iff₀' hε).mp hH4
    linarith
  have hfeas0 : IsFeasiblePortfolio g H {0} := by
    rw [isFeasiblePortfolio_iff]
    simp only [Finset.sum_singleton, g, Matrix.cons_val_zero]; linarith
  have hinfeas01 : ¬ (∑ i ∈ ({0, 1} : Finset (Fin 2)), g i ≤ H) := by
    rw [Finset.sum_pair (by decide)]
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hadd1 : addUntilInfeasible g H [1] {0} = {0, 1} := by
    rw [addUntilInfeasible_def, List.foldl_cons, List.foldl_nil]
    have h0le : ∑ i ∈ ({0} : Finset (Fin 2)), g i ≤ H := by
      simp only [Finset.sum_singleton, g, Matrix.cons_val_zero]; linarith
    simp only [h0le, ↓reduceIte, Finset.mem_singleton, Fin.one_eq_zero_iff]
    ext x; fin_cases x <;> simp
  have hadd01 : addUntilInfeasible g H [0, 1] {0} = {0, 1} := by
    rw [addUntilInfeasible_def, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    have h0le : ∑ i ∈ ({0} : Finset (Fin 2)), g i ≤ H := by
      simp only [Finset.sum_singleton, g, Matrix.cons_val_zero]; linarith
    simp only [h0le, ↓reduceIte, Finset.mem_singleton, Fin.one_eq_zero_iff]
    ext x; fin_cases x <;> simp
  have hrem : restoreFeasible g H [1, 0] {0, 1} = {0} := by
    rw [restoreFeasible_def]
    change ([1, 0] ++ List.finRange 2).foldl (restoreStep g H) {0, 1} = {0}
    rw [List.cons_append, List.foldl_cons]
    have hstep : restoreStep g H {0, 1} 1 = {0} := by
      dsimp only [restoreStep]; split_ifs
      ext x; fin_cases x <;> simp
    rw [hstep]
    exact restoreStep_foldl_of_feasible g H ([0] ++ List.finRange 2) hfeas0
  refine ⟨hH_pos, fun j ↦ by fin_cases j <;> dsimp [t] <;> linarith,
    fun i j hij ↦ by
      fin_cases i
      · fin_cases j
        · simp at hij
        · dsimp [t]; linarith
      · fin_cases j <;> simp at hij,
    fun j ↦ by fin_cases j <;> dsimp [f] <;> norm_num,
    fun j ↦ by fin_cases j <;> (dsimp [g]; exact ⟨by linarith, by linarith⟩),
    by simp [Fin.sum_univ_two, g], hopt, hinit, hgap,
    by rw [proposeNeighbor_def, hadd1, hrem], by rw [proposeNeighbor_def, hadd01, hrem]⟩

/-- **`0`-opt witness for Algorithm 5 (`simAnnealRun`) over arbitrary iteration count `N`**
(Table 4): for every `ε > 0`, `T₀ ≥ 0`, `r ∈ (0, 1]`, and `N : ℕ`, there exist a valid strict
2-school market `(t, f, g, H)`, an optimal portfolio `Xopt`, and a valid constant neighbor-proposal
schedule `choices` (`addOrder = [1]`, `remOrder = [1, 0]`, `u = 0`) such that
`simAnnealRun 0 t f g H T₀ r N choices` returns `bestSoFar = {0}` with
`portfolioVal 0 t f (simAnnealRun 0 t f g H T₀ r N choices).2 < ε * portfolioVal 0 t f Xopt`. -/
theorem simAnnealRun_zero_opt {ε T₀ r : ℝ} (hε : 0 < ε) (hT : 0 ≤ T₀) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (N : ℕ) :
    ∃ (m : ℕ) (t f g : Fin m → ℝ) (H : ℝ) (Xopt : Finset (Fin m))
      (choices : ℕ → List (Fin m) × List (Fin m) × ℝ) (j₀ : Fin m),
      0 < H ∧ (∀ j, 0 < t j) ∧ StrictMono t ∧ (∀ j, 0 < f j ∧ f j ≤ 1) ∧
      (∀ j, 0 < g j ∧ g j ≤ H) ∧ H < ∑ j, g j ∧ IsOptimalPortfolio 0 t f g H Xopt ∧
      (∀ i, (choices i).1.Nodup ∧ (choices i).2.1.Nodup ∧
        0 ≤ (choices i).2.2 ∧ (choices i).2.2 < 1) ∧
      (∀ i, 0 ≤ T₀ * r ^ i ∧ T₀ * r ^ (i + 1) ≤ T₀ * r ^ i) ∧
      (simAnnealRun 0 t f g H T₀ r N choices).2 = {j₀} ∧
      portfolioVal 0 t f (simAnnealRun 0 t f g H T₀ r N choices).2 <
        ε * portfolioVal 0 t f Xopt := by
  let H : ℝ := max 3 (4 / ε)
  let t : Fin 2 → ℝ := ![2, H]; let f : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let g : Fin 2 → ℝ := ![1, H]
  obtain ⟨hH, ht, hst, hf, hg, hsum, hopt, hinit, hgap, hprop1, _⟩ := twoSchoolZeroOpt_market hε
  let choices : ℕ → List (Fin 2) × List (Fin 2) × ℝ := fun _ ↦ ([1], [1, 0], 0)
  have hrun : ∀ n : ℕ, simAnnealRun 0 t f g H T₀ r n choices = ({0}, {0}) := by
    intro n; induction n with
    | zero => rw [simAnnealRun_zero, hinit]
    | succ i ih =>
      rw [simAnnealRun_succ, ih, simAnnealStep_def]
      dsimp only [choices]; rw [hprop1]
      simp only [sub_self, le_refl, true_or, ↓reduceIte]
  refine ⟨2, t, f, g, H, {1}, choices, 0, hH, ht, hst, hf, hg, hsum, hopt,
    fun _ ↦ ⟨by decide, by decide, le_rfl, zero_lt_one⟩,
    fun i ↦ simAnnealTemp_nonneg_antitone hT hr0.le hr1 i,
    by rw [hrun N], by rw [hrun N]; exact hgap⟩

/-- **Positive-probability `0`-opt witness for the `PMF` Markov chain `simAnnealChainPMF`**:
for every `ε > 0`, `T₀ ≥ 0`, `r ∈ (0, 1]`, and `N : ℕ`, on the strict 2-school market
`(t, f, g, H)`, the state `({0}, {0})` retains strictly positive probability mass at step `N`,
with `v({0}) < ε * v(Xopt)`. -/
theorem simAnnealChainPMF_zero_opt_pos {ε T₀ r : ℝ} (hε : 0 < ε) (hT : 0 ≤ T₀)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (N : ℕ) :
    ∃ (m : ℕ) (t f g : Fin m → ℝ) (H : ℝ) (Xopt : Finset (Fin m)) (j₀ : Fin m),
      0 < H ∧ (∀ j, 0 < t j) ∧ StrictMono t ∧ (∀ j, 0 < f j ∧ f j ≤ 1) ∧
      (∀ j, 0 < g j ∧ g j ≤ H) ∧ H < ∑ j, g j ∧ IsOptimalPortfolio 0 t f g H Xopt ∧
      greedyRatioInit t f g H = {j₀} ∧
      (∀ i, 0 ≤ T₀ * r ^ i ∧ T₀ * r ^ (i + 1) ≤ T₀ * r ^ i) ∧
      0 < simAnnealChainPMF 0 t f g H T₀ r N ({j₀}, {j₀}) ∧
      portfolioVal 0 t f {j₀} < ε * portfolioVal 0 t f Xopt := by
  let H : ℝ := max 3 (4 / ε)
  let t : Fin 2 → ℝ := ![2, H]; let f : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let g : Fin 2 → ℝ := ![1, H]
  obtain ⟨hH, ht, hst, hf, hg, hsum, hopt, hinit, hgap, _, hprop01⟩ := twoSchoolZeroOpt_market hε
  have hsupp : ∀ n : ℕ, ({0}, {0}) ∈ (simAnnealChainPMF 0 t f g H T₀ r n).support := by
    intro n; induction n with
    | zero => rw [simAnnealChainPMF_zero, hinit, PMF.support_pure, Set.mem_singleton_iff]
    | succ i ih =>
      rw [simAnnealChainPMF_succ, PMF.mem_support_bind_iff]
      refine ⟨({0}, {0}), ih, ?_⟩
      rw [simAnnealStepPMF, PMF.mem_support_bind_iff]
      refine ⟨(Equiv.refl (Fin 2), Equiv.swap 0 1), ?_, ?_⟩
      · simp [uniformPermPairPMF, ENNReal.mul_eq_top]
      · have hm1 : (List.finRange 2).map (Equiv.refl (Fin 2)) = [0, 1] := by decide
        have hm2 : (List.finRange 2).map (Equiv.swap 0 1) = [1, 0] := by decide
        rw [hm1, hm2, hprop01, metropolisStepPMF_of_le 0 t f (T₀ * r ^ i) le_rfl]
        simp
  refine ⟨2, t, f, g, H, {1}, 0, hH, ht, hst, hf, hg, hsum, hopt, hinit,
    fun i ↦ simAnnealTemp_nonneg_antitone hT hr0.le hr1 i,
    pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp (hsupp N)), hgap⟩

end SimulatedAnnealing

/-! ### 4. Complexity Analysis (Proposition, Line 1624) -/

section Complexity

/-- Comparison/merge operation count for top-down merge sort on `n` elements in Algorithm 5's
ratio-greedy initialization. -/
def saMergeSortOps : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    let k := (n + 2) / 2; saMergeSortOps k + saMergeSortOps (n + 2 - k) + (n + 2)
termination_by n => n

private lemma saMergeSortOps_succ_succ (n : ℕ) :
    saMergeSortOps (n + 2) =
      let k := (n + 2) / 2; saMergeSortOps k + saMergeSortOps (n + 2 - k) + (n + 2) := by
  rw [saMergeSortOps]

private lemma saMergeSortOps_le_mul_clog (n : ℕ) : saMergeSortOps n ≤ n * Nat.clog 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [saMergeSortOps]
    | 1 => simp [saMergeSortOps]
    | n + 2 =>
      let N := n + 2; let k := N / 2; let r := N - k
      have hc_pos : 1 ≤ Nat.clog 2 N := by
        rw [Nat.one_le_iff_ne_zero]; intro h0
        have hle := Nat.le_pow_clog (by norm_num : 1 < 2) N; rw [h0, pow_zero] at hle; omega
      have hN_pow : N ≤ 2 * 2 ^ (Nat.clog 2 N - 1) := by
        have hle := Nat.le_pow_clog (by norm_num : 1 < 2) N
        rwa [← Nat.sub_add_cancel hc_pos, pow_succ'] at hle
      have hck : Nat.clog 2 k ≤ Nat.clog 2 N - 1 :=
        (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by omega)
      have hcr : Nat.clog 2 r ≤ Nat.clog 2 N - 1 :=
        (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by omega)
      have ihk := (ih k (by omega)).trans (Nat.mul_le_mul_left k hck)
      have ihr := (ih r (by omega)).trans (Nat.mul_le_mul_left r hcr)
      rw [saMergeSortOps_succ_succ]
      change saMergeSortOps k + saMergeSortOps r + N ≤ N * Nat.clog 2 N
      calc saMergeSortOps k + saMergeSortOps r + N
          ≤ k * (Nat.clog 2 N - 1) + r * (Nat.clog 2 N - 1) + N := by omega
        _ = N * Nat.clog 2 N := by
          rw [← add_mul, show k + r = N from by omega, ← mul_add_one,
            Nat.sub_add_cancel hc_pos]

private lemma saClog_two_le_log_two_succ (n : ℕ) : Nat.clog 2 n ≤ Nat.log 2 (n + 1) + 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · exact ((Nat.clog_le_iff_le_pow (by norm_num)).mpr
        (Nat.lt_pow_succ_log_self (by norm_num) n).le).trans
      (Nat.add_le_add_right (Nat.log_mono_right (Nat.le_succ n)) 1)

private lemma saMergeSortOps_two_pow (k : ℕ) : saMergeSortOps (2 ^ k) = k * 2 ^ k := by
  induction k with
  | zero => simp [saMergeSortOps]
  | succ k ih =>
    have hk_ge : 2 ≤ 2 ^ (k + 1) := by
      rw [pow_succ]; have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num); omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hk_ge
    rw [hn, saMergeSortOps_succ_succ, ← hn]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    have hsub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ]; omega
    rw [hdiv]; dsimp only; rw [hsub, ih, pow_succ]; ring

/-- Explicit operation count for the `N`-iteration loop of Algorithm 5 (`0` when `m = 0`). -/
def simAnnealLoopOps (m N : ℕ) : ℕ :=
  if m = 0 then 0 else N * (4 * m + 1)
/-- Definitional formula for `simAnnealLoopOps`. -/
theorem simAnnealLoopOps_def (m N : ℕ) :
    simAnnealLoopOps m N = if m = 0 then 0 else N * (4 * m + 1) := rfl

/-- Total operation count for Algorithm 5: sorting `m` schools by `f_j t_j / g_j`, greedy pass,
and the `N`-iteration loop (`0` when `m = 0`). -/
def simAnnealOps (m N : ℕ) : ℕ :=
  if m = 0 then 0 else saMergeSortOps m + m + simAnnealLoopOps m N
/-- Definitional formula for `simAnnealOps`. -/
theorem simAnnealOps_def (m N : ℕ) :
    simAnnealOps m N = if m = 0 then 0 else saMergeSortOps m + m + simAnnealLoopOps m N := rfl

/-- **`O(Nm)` loop bound** for Algorithm 5: `simAnnealLoopOps m N ≤ 5 * (N * m)`. -/
theorem simAnnealLoopOps_bound (m N : ℕ) :
    simAnnealLoopOps m N ≤ 5 * (N * m) := by
  rw [simAnnealLoopOps_def]
  split_ifs with hm
  · subst hm; simp
  · have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    calc N * (4 * m + 1) ≤ N * (4 * m + m) := Nat.mul_le_mul_left N (by omega)
      _ = 5 * (N * m) := by ring

/-- **`O(m log m + Nm)` total runtime bound** for Algorithm 5. -/
theorem simAnnealOps_bound (m N : ℕ) :
    simAnnealOps m N ≤ 2 * m * (Nat.log 2 (m + 1) + 1) + 5 * (N * m) := by
  rw [simAnnealOps_def]
  split_ifs with hm
  · subst hm; simp
  · have hsort : saMergeSortOps m ≤ m * (Nat.log 2 (m + 1) + 1) :=
      (saMergeSortOps_le_mul_clog m).trans (Nat.mul_le_mul_left m (saClog_two_le_log_two_succ m))
    have hm_le_log : m ≤ m * (Nat.log 2 (m + 1) + 1) :=
      Nat.le_mul_of_pos_right m (Nat.le_add_left 1 _)
    have hloop := simAnnealLoopOps_bound m N
    linarith

/-- Whenever `Nat.log 2 (m + 1) + 1 ≤ N`, total operations of Algorithm 5 satisfy the `O(Nm)`
bound `simAnnealOps m N ≤ 7 * (N * m)`. -/
theorem simAnnealOps_le_of_log_le {m N : ℕ} (hlog : Nat.log 2 (m + 1) + 1 ≤ N) :
    simAnnealOps m N ≤ 7 * (N * m) := by
  have h := simAnnealOps_bound m N
  have h1 : 2 * m * (Nat.log 2 (m + 1) + 1) ≤ 2 * m * N := Nat.mul_le_mul_left (2 * m) hlog
  nlinarith

/-- For `N = 1`, no linear bound `C * (1 * m)` dominates `simAnnealOps m 1` uniformly in `m`,
reflecting the `O(m log m)` initialization sort in line 1592. -/
theorem simAnnealOps_one_not_linear_witness (C : ℕ) :
    ∃ m : ℕ, 0 < m ∧ C * (1 * m) < simAnnealOps m 1 := by
  have hpos : 0 < 2 ^ C := Nat.one_le_pow C 2 (by norm_num)
  refine ⟨2 ^ C, hpos, ?_⟩
  rw [simAnnealOps_def]; split_ifs with hm
  · exact absurd hm hpos.ne'
  · rw [saMergeSortOps_two_pow]; nlinarith

/-- For `N = 0` (initial greedy pass alone), `C * (0 * m) = 0 < 1 = simAnnealOps 1 0` for
every constant `C : ℕ`. -/
theorem simAnnealOps_zero_not_linear_witness (C : ℕ) :
    ∃ m : ℕ, 0 < m ∧ C * (0 * m) < simAnnealOps m 0 :=
  ⟨1, one_pos, by simp [simAnnealOps, saMergeSortOps, simAnnealLoopOps]⟩

private lemma pow_le_add_factorial (a b : ℕ) : a ^ b ≤ (a + b).factorial := by
  induction b with
  | zero => exact Nat.one_le_of_lt (Nat.factorial_pos a)
  | succ b ih =>
    rw [pow_succ, ← add_assoc, Nat.factorial_succ, mul_comm (a + b + 1)]
    exact Nat.mul_le_mul ih (by omega)

/-- Model-independent comparison-tree lower bound for Erratum #5 (`paper.tex:1592, 1624`):
any binary comparison tree distinguishing all `m!` orderings of `m` distinct ratios
`f_j t_j / g_j` has worst-case depth `d` satisfying `m! ≤ 2 ^ d`; no linear bound
`C * (1 * m)` dominates `d` uniformly in `m`. -/
theorem comparisonSort_not_linear_in_m (C : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ d : ℕ, m.factorial ≤ 2 ^ d → C * (1 * m) < d := by
  let k := 2 * C + 1
  let m := 2 ^ (k + 1)
  have hm_pos : 0 < m := Nat.one_le_pow (k + 1) 2 (by norm_num)
  refine ⟨m, hm_pos, fun d hd ↦ ?_⟩
  have hpow : 2 ^ (k * 2 ^ k) ≤ 2 ^ d := by
    calc 2 ^ (k * 2 ^ k) = (2 ^ k) ^ (2 ^ k) := by rw [pow_mul]
      _ ≤ (2 ^ k + 2 ^ k).factorial := pow_le_add_factorial (2 ^ k) (2 ^ k)
      _ = m.factorial := by rw [show 2 ^ k + 2 ^ k = m from by rw [pow_succ]; ring]
      _ ≤ 2 ^ d := hd
  have hkd : k * 2 ^ k ≤ d := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  have hk2 : 0 < 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hm_eq : m = 2 * 2 ^ k := by rw [pow_succ]; ring
  calc C * (1 * m) = 2 * C * 2 ^ k := by rw [hm_eq]; ring
    _ < (2 * C + 1) * 2 ^ k := by nlinarith
    _ = k * 2 ^ k := rfl
    _ ≤ d := hkd

/-- Instrumented `N`-iteration loop runner for Algorithm 5 returning `((current, bestSoFar), ops)`,
charging `if m = 0 then 0 else 4 * m + 1` loop operations per iteration (matching `simAnnealRun`
in output and `simAnnealLoopOps m N` in operation count). -/
noncomputable def simAnnealRunWithOps {m : ℕ} (t₀ : ℝ) (t f g : Fin m → ℝ) (H T r : ℝ) (N : ℕ)
    (choices : ℕ → List (Fin m) × List (Fin m) × ℝ) :
    (Finset (Fin m) × Finset (Fin m)) × ℕ :=
  match N with
  | 0 => let init := greedyRatioInit t f g H; ((init, init), 0)
  | i + 1 =>
    let prev := simAnnealRunWithOps t₀ t f g H T r i choices
    (simAnnealStep t₀ t f g H (T * r ^ i) (choices i) prev.1,
      prev.2 + if m = 0 then 0 else 4 * m + 1)

/-- Output equivalence between `simAnnealRunWithOps` and `simAnnealRun`. -/
@[simp] theorem simAnnealRunWithOps_fst {m : ℕ} (t₀ : ℝ) (t f g : Fin m → ℝ) (H T r : ℝ)
    (N : ℕ) (choices : ℕ → List (Fin m) × List (Fin m) × ℝ) :
    (simAnnealRunWithOps t₀ t f g H T r N choices).1 =
      simAnnealRun t₀ t f g H T r N choices := by
  induction N with
  | zero => rfl
  | succ i ih => simp [simAnnealRunWithOps, simAnnealRun, ih]

/-- Exact loop operation count of `simAnnealRunWithOps` equals `simAnnealLoopOps m N`. -/
@[simp] theorem simAnnealRunWithOps_snd {m : ℕ} (t₀ : ℝ) (t f g : Fin m → ℝ) (H T r : ℝ)
    (N : ℕ) (choices : ℕ → List (Fin m) × List (Fin m) × ℝ) :
    (simAnnealRunWithOps t₀ t f g H T r N choices).2 = simAnnealLoopOps m N := by
  induction N with
  | zero => simp [simAnnealRunWithOps, simAnnealLoopOps_def]
  | succ i ih =>
    rw [simAnnealRunWithOps, ih, simAnnealLoopOps_def, simAnnealLoopOps_def]
    split_ifs <;> ring

/-- Loop operations recorded by `simAnnealRunWithOps` satisfy `≤ 5 * (N * m)`. -/
theorem simAnnealRunWithOps_snd_le {m : ℕ} (t₀ : ℝ) (t f g : Fin m → ℝ) (H T r : ℝ)
    (N : ℕ) (choices : ℕ → List (Fin m) × List (Fin m) × ℝ) :
    (simAnnealRunWithOps t₀ t f g H T r N choices).2 ≤ 5 * (N * m) := by
  rw [simAnnealRunWithOps_snd]; exact simAnnealLoopOps_bound m N

end Complexity

/-! ### 5. Non-Vacuity Benchmarks -/

section Benchmarks

/-- Non-vacuity benchmark for repaired neighbor proposal and `simAnnealRun`: on `m = 3`,
`g = ![1, 3, 4]`, `H = 5`, `restoreFeasible` repairs `{0, 1, 2}` along `[2, 1, 0]` to feasible
`{0, 1}` with cost `4 ≤ 5`, and `simAnnealRun` preserves feasibility and monotonicity. -/
theorem simAnneal_repair_and_run_benchmark :
    let t : Fin 3 → ℝ := ![10, 20, 30]; let f : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
    let g : Fin 3 → ℝ := ![1, 3, 4]; let H : ℝ := 5
    restoreFeasible g H [2, 1, 0] {0, 1, 2} = {0, 1} ∧
      IsFeasiblePortfolio g H (restoreFeasible g H [2, 1, 0] {0, 1, 2}) ∧
      let out := simAnnealRun 0 t f g H 1 (1 / 2) 1 (fun _ ↦ ([1, 2], [2, 1, 0], 0))
      IsFeasiblePortfolio g H out.1 ∧ IsFeasiblePortfolio g H out.2 ∧
        portfolioVal 0 t f (greedyRatioInit t f g H) ≤ portfolioVal 0 t f out.2 := by
  intro t f g H
  have hrep : restoreFeasible g H [2, 1, 0] {0, 1, 2} = {0, 1} := by
    rw [restoreFeasible_def]
    change ([2, 1, 0] ++ List.finRange 3).foldl (restoreStep g H) {0, 1, 2} = {0, 1}
    rw [List.cons_append, List.foldl_cons]
    have hsum3 : ¬ (∑ i ∈ ({0, 1, 2} : Finset (Fin 3)), g i ≤ H) := by
      have h3 : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by ext i; fin_cases i <;> simp
      rw [h3, Fin.sum_univ_three]; norm_num [g, H]
    have herase2 : ({0, 1, 2} : Finset (Fin 3)).erase 2 = {0, 1} := by
      ext i; fin_cases i <;> simp
    have hstep : restoreStep g H {0, 1, 2} 2 = {0, 1} := by
      dsimp only [restoreStep]
      split_ifs
      exact herase2
    have hfeas01 : IsFeasiblePortfolio g H {0, 1} := by
      rw [isFeasiblePortfolio_iff, Finset.sum_pair (by decide)]; norm_num [g, H]
    rw [hstep]
    exact restoreStep_foldl_of_feasible g H ([1, 0] ++ List.finRange 3) hfeas01
  refine ⟨hrep, ?_, ?_⟩
  · rw [hrep, isFeasiblePortfolio_iff, Finset.sum_pair (by decide)]; norm_num [g, H]
  · exact ⟨(simAnnealRun_isFeasiblePortfolio 0 t f g (by norm_num [H]) 1 (1 / 2) 1 _).1,
      (simAnnealRun_isFeasiblePortfolio 0 t f g (by norm_num [H]) 1 (1 / 2) 1 _).2,
      simAnnealRun_best_monotone 0 t f g H 1 (1 / 2) 1 _⟩

end Benchmarks

end Papers.arxiv_2205_01869
