module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Balkanski, Vasilis Gkatzelis, Xizhi
   Tan, "Strategyproof Scheduling with Predictions", arXiv:2209.04058,
   https://arxiv.org/abs/2209.04058. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04058.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Warm-Up: The `SimpleScaledGreedy` Mechanism (Section 3 & Appendix A)

Formalizes Section 3 (`sec:warmup`, `main.tex:269-386`) and Appendix A (`sec:appwarmuplemma`,
`main.tex:770-814`) of Eric Balkanski, Vasilis Gkatzelis, and Xizhi Tan, *"Strategyproof
Scheduling with Predictions"* (`arXiv:2209.04058`).

## Main definitions

* `Papers.arxiv_2209_04058.simpleScaledGreedyRatio`: scaling factors
  `r(i,j) = max(1, min(p̂(î_j, j) / p̂(i, j), n))` (Mechanism 1, `mech:simplescaledgreedy`,
  `main.tex:283`).
* `Papers.arxiv_2209_04058.simpleScaledGreedyAlloc`,
  `Papers.arxiv_2209_04058.simpleScaledGreedyMechanism`: the `SimpleScaledGreedy` allocation rule
  and strategyproof mechanism (`mech:simplescaledgreedy`, `main.tex:278-289`).

## Main results

* `Papers.arxiv_2209_04058.simpleScaledGreedy_load_inter_le`: Lemma `lem:boundcap`
  (`main.tex:296-299`), `∑_{j ∈ M_i ∩ M̂_i} p(i, j) ≤ α * OPT(p)`.
* `Papers.arxiv_2209_04058.simpleScaledGreedy_ratio_eq_card_of_mem_sdiff`: Lemma
  `lem:scalefactorn` (`main.tex:310-313`), `r(i, j) = n` for `j ∈ M_i \ M̂_i` when `p̂ = p`.
* `Papers.arxiv_2209_04058.simpleScaledGreedy_load_sdiff_le`: Lemma `lem:boundintersect`
  (`main.tex:324-327`), `∑_{j ∈ M_i \ M̂_i} p(i, j) ≤ α * OPT(p)`.
* `Papers.arxiv_2209_04058.simpleScaledGreedy_isConsistent`: Lemma `lem:wconsistency`
  (`main.tex:338-341`), `2α`-consistency on strictly positive profiles.
* `Papers.arxiv_2209_04058.simpleScaledGreedy_isRobust`: Lemma `lem:wrobustness` upper bound
  (`main.tex:351-360`), `n²`-robustness on nonnegative profiles.
* `Papers.arxiv_2209_04058.simpleScaledGreedy_robustness_lowerBound`: Lemma `lem:wrobustness`
  tight lower bound (Appendix A, `sec:appwarmuplemma`, `main.tex:773-814`), proving `n(n - 1) ≤ β`
  whenever `2 ≤ n`, `2n - 2 ≤ m`, and `algo` is optimal (`α = 1`).
* `Papers.arxiv_2209_04058.simpleScaledGreedy_isMonotone`,
  `Papers.arxiv_2209_04058.simpleScaledGreedy_isStrategyproof`: Lemma `lem:wstrategyproof`
  (`main.tex:367-370`).
* `Papers.arxiv_2209_04058.simpleScaledGreedy_main`: Section 3 Theorem (`main.tex:381-383`).
-/

public section

namespace Papers.arxiv_2209_04058

open Cslib.GameTheory.Scheduling

section SimpleScaledGreedyDefs

variable {Machine Job : Type*} [Fintype Machine]

/-- Scaling factors `r(i, j) = max(1, min(p̂(î_j, j) / p̂(i, j), n))` of Mechanism 1
(`mech:simplescaledgreedy`, `main.tex:283`). -/
@[expose] noncomputable def simpleScaledGreedyRatio (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (i : Machine) (j : Job) : ℝ :=
  max 1 (min (pHat (algo pHat j) j / pHat i j) (Fintype.card Machine : ℝ))

/-- Tie-breaking priority for Mechanism 1 (`main.tex:274,284`): break ties in favor of the
predicted machine `î_j = algo p̂ j` first, and minimum machine index otherwise. -/
@[expose] def simpleScaledGreedyPrio [DecidableEq Machine] (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (j : Job) (i : Machine) : ℕ :=
  if i = algo pHat j then 0 else 1

/-- The `SimpleScaledGreedy` allocation rule (Mechanism 1, `mech:simplescaledgreedy`,
`main.tex:278-289`). -/
@[expose] noncomputable def simpleScaledGreedyAlloc [LinearOrder Machine] [Nonempty Machine]
    (algo : AllocRule Machine Job) : PredictionAllocRule Machine Job :=
  fun pHat ↦ weightedMinAlloc (simpleScaledGreedyRatio algo pHat) (simpleScaledGreedyPrio algo pHat)

/-- The `SimpleScaledGreedy` strategyproof mechanism pairing `simpleScaledGreedyAlloc` with
weighted second-price payments (`mech:simplescaledgreedy`, `main.tex:278-289`). -/
@[expose] noncomputable def simpleScaledGreedyMechanism [LinearOrder Machine] [Nonempty Machine]
    [Fintype Job] (algo : AllocRule Machine Job) : PredictionMechanism Machine Job :=
  fun pHat ↦
    weightedMinMechanism (simpleScaledGreedyRatio algo pHat) (simpleScaledGreedyPrio algo pHat)

theorem one_le_simpleScaledGreedyRatio (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (i : Machine) (j : Job) :
    1 ≤ simpleScaledGreedyRatio algo pHat i j :=
  le_max_left _ _

theorem simpleScaledGreedyRatio_pos (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (i : Machine) (j : Job) :
    0 < simpleScaledGreedyRatio algo pHat i j :=
  lt_of_lt_of_le zero_lt_one (one_le_simpleScaledGreedyRatio algo pHat i j)

theorem simpleScaledGreedyRatio_le_card [Nonempty Machine] (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (i : Machine) (j : Job) :
    simpleScaledGreedyRatio algo pHat i j ≤ (Fintype.card Machine : ℝ) := by
  have h1 : (1 : ℝ) ≤ (Fintype.card Machine : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Machine)
  exact max_le h1 (min_le_right _ _)

theorem simpleScaledGreedyRatio_predMachine [Nonempty Machine] (algo : AllocRule Machine Job)
    {pHat : Machine → Job → ℝ} (hpHat : IsPositiveProfile pHat) (j : Job) :
    simpleScaledGreedyRatio algo pHat (algo pHat j) j = 1 := by
  unfold simpleScaledGreedyRatio
  have h1 : (1 : ℝ) ≤ (Fintype.card Machine : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Machine)
  rw [div_self (hpHat (algo pHat j) j).ne', min_eq_left h1, max_self]

end SimpleScaledGreedyDefs

/-! ### Consistency, Robustness, and Strategyproofness of `SimpleScaledGreedy` -/

section SimpleScaledGreedyAnalysis

variable {Machine Job : Type*} [LinearOrder Machine] [Fintype Machine] [Nonempty Machine]
  [Fintype Job]

/-- **Lemma (`lem:boundcap`, `main.tex:296-299`)**: when `p̂ = p` and `algo` is an `α`-approximation
algorithm, for every machine `i`, `∑_{j ∈ M_i ∩ M̂_i} p(i, j) ≤ α * OPT(p)`. -/
theorem simpleScaledGreedy_load_inter_le [DecidableEq Job] {algo : AllocRule Machine Job} {α : ℝ}
    {P : (Machine → Job → ℝ) → Prop} (halgo : IsApproxSchedulingAlg algo P α)
    {p : Machine → Job → ℝ} (hP : P p) (hp : IsNonnegProfile p) (i : Machine) :
    ∑ j ∈ assignedJobs (simpleScaledGreedyAlloc algo p p) i ∩ assignedJobs (algo p) i, p i j ≤
      α * optMakespan p := by
  calc ∑ j ∈ assignedJobs (simpleScaledGreedyAlloc algo p p) i ∩ assignedJobs (algo p) i, p i j
      ≤ ∑ j ∈ assignedJobs (algo p) i, p i j :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun j _ _ ↦ hp i j
    _ = load p (algo p) i := rfl
    _ ≤ makespan p (algo p) := load_le_makespan p (algo p) i
    _ ≤ α * optMakespan p := halgo p hP

/-- **Lemma (`lem:scalefactorn`, `main.tex:310-313`)**: for any job `j` and machine `i`, if
`p̂ = p` (strictly positive) and `j ∈ M_i \ M̂_i`, then `r(i, j) = n`. -/
theorem simpleScaledGreedy_ratio_eq_card_of_mem_sdiff [DecidableEq Job]
    (algo : AllocRule Machine Job) {p : Machine → Job → ℝ} (hp : IsPositiveProfile p)
    {i : Machine} {j : Job}
    (hj : j ∈ assignedJobs (simpleScaledGreedyAlloc algo p p) i \ assignedJobs (algo p) i) :
    simpleScaledGreedyRatio algo p i j = (Fintype.card Machine : ℝ) := by
  have hmem := Finset.mem_sdiff.mp hj
  have hassign : simpleScaledGreedyAlloc algo p p j = i := mem_assignedJobs.mp hmem.1
  have hne : algo p j ≠ i := fun heq ↦ hmem.2 (mem_assignedJobs.mpr heq)
  have hprio : simpleScaledGreedyPrio algo p j (algo p j) <
      simpleScaledGreedyPrio algo p j (simpleScaledGreedyAlloc algo p p j) := by
    rw [hassign]
    simp [simpleScaledGreedyPrio, hne.symm]
  have hlt := weightedMinAlloc_lt_of_prio_lt hprio
  rw [simpleScaledGreedyAlloc] at hassign
  rw [hassign, simpleScaledGreedyRatio_predMachine algo hp j, one_mul] at hlt
  have hrlt : simpleScaledGreedyRatio algo p i j < p (algo p j) j / p i j :=
    (lt_div_iff₀ (hp i j)).mpr hlt
  have h1 : (1 : ℝ) ≤ (Fintype.card Machine : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Machine)
  have hcard_lt : (Fintype.card Machine : ℝ) < p (algo p j) j / p i j := by
    by_contra hle
    push Not at hle
    have hge : p (algo p j) j / p i j ≤ simpleScaledGreedyRatio algo p i j := by
      unfold simpleScaledGreedyRatio
      rw [min_eq_left hle]
      exact le_max_right _ _
    linarith
  unfold simpleScaledGreedyRatio
  rw [min_eq_right hcard_lt.le, max_eq_right h1]

/-- **Lemma (`lem:boundintersect`, `main.tex:324-327`)**: when `p̂ = p` (strictly positive) and
`algo` is `α`-approximate, for every machine `i`, `∑_{j ∈ M_i \ M̂_i} p(i, j) ≤ α * OPT(p)`. -/
theorem simpleScaledGreedy_load_sdiff_le [DecidableEq Job] {algo : AllocRule Machine Job} {α : ℝ}
    (halgo : IsApproxSchedulingAlg algo IsPositiveProfile α)
    {p : Machine → Job → ℝ} (hp : IsPositiveProfile p) (i : Machine) :
    ∑ j ∈ assignedJobs (simpleScaledGreedyAlloc algo p p) i \ assignedJobs (algo p) i, p i j ≤
      α * optMakespan p := by
  have hn_pos : (0 : ℝ) < (Fintype.card Machine : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos (α := Machine))
  have hterm : ∀ j ∈ assignedJobs (simpleScaledGreedyAlloc algo p p) i \ assignedJobs (algo p) i,
      p i j ≤ (1 / (Fintype.card Machine : ℝ)) * p (algo p j) j := by
    intro j hj
    have hr := simpleScaledGreedy_ratio_eq_card_of_mem_sdiff algo hp hj
    have hassign : simpleScaledGreedyAlloc algo p p j = i :=
      mem_assignedJobs.mp (Finset.mem_sdiff.mp hj).1
    have hle := weightedMinAlloc_le (simpleScaledGreedyRatio algo p)
      (simpleScaledGreedyPrio algo p) p j (algo p j)
    rw [simpleScaledGreedyAlloc] at hassign
    rw [hassign, hr, simpleScaledGreedyRatio_predMachine algo hp j, one_mul] at hle
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hn_pos]
    exact hle
  calc ∑ j ∈ assignedJobs (simpleScaledGreedyAlloc algo p p) i \ assignedJobs (algo p) i, p i j
      ≤ ∑ j ∈ assignedJobs (simpleScaledGreedyAlloc algo p p) i \ assignedJobs (algo p) i,
          (1 / (Fintype.card Machine : ℝ)) * p (algo p j) j := Finset.sum_le_sum hterm
    _ = (1 / (Fintype.card Machine : ℝ)) *
          ∑ j ∈ assignedJobs (simpleScaledGreedyAlloc algo p p) i \ assignedJobs (algo p) i,
            p (algo p j) j := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / (Fintype.card Machine : ℝ)) * ∑ j : Job, p (algo p j) j :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
            (hp (algo p j) j).le)
          (by positivity)
    _ = (1 / (Fintype.card Machine : ℝ)) * totalWork p (algo p) := rfl
    _ ≤ (1 / (Fintype.card Machine : ℝ)) * ((Fintype.card Machine : ℝ) * makespan p (algo p)) := by
        gcongr
        exact totalWork_le_card_mul_makespan p (algo p)
    _ = makespan p (algo p) := by field_simp
    _ ≤ α * optMakespan p := halgo p hp

/-- **Lemma (`lem:wconsistency`, `main.tex:338-341`)**: if `algo` is an `α`-approximation
algorithm on strictly positive profiles, then `SimpleScaledGreedy` is `2α`-consistent. -/
theorem simpleScaledGreedy_isConsistent {algo : AllocRule Machine Job} {α : ℝ}
    (halgo : IsApproxSchedulingAlg algo IsPositiveProfile α) :
    (simpleScaledGreedyMechanism algo).IsConsistentOn IsPositiveProfile (2 * α) := by
  classical
  intro p hp
  rw [makespan_le_iff]
  intro i
  change ∑ j ∈ assignedJobs (simpleScaledGreedyAlloc algo p p) i, p i j ≤ 2 * α * optMakespan p
  have hdisj : Disjoint
      (assignedJobs (simpleScaledGreedyAlloc algo p p) i ∩ assignedJobs (algo p) i)
      (assignedJobs (simpleScaledGreedyAlloc algo p p) i \ assignedJobs (algo p) i) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦
      (Finset.mem_sdiff.mp hj2).2 (Finset.mem_inter.mp hj1).2
  have hunion :
      (assignedJobs (simpleScaledGreedyAlloc algo p p) i ∩ assignedJobs (algo p) i) ∪
      (assignedJobs (simpleScaledGreedyAlloc algo p p) i \ assignedJobs (algo p) i) =
      assignedJobs (simpleScaledGreedyAlloc algo p p) i := by
    ext j
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hsplit : ∑ j ∈ assignedJobs (simpleScaledGreedyAlloc algo p p) i, p i j =
      (∑ j ∈ assignedJobs (simpleScaledGreedyAlloc algo p p) i ∩ assignedJobs (algo p) i, p i j) +
      ∑ j ∈ assignedJobs (simpleScaledGreedyAlloc algo p p) i \ assignedJobs (algo p) i, p i j := by
    rw [← Finset.sum_union hdisj, hunion]
  rw [hsplit]
  have h1 := simpleScaledGreedy_load_inter_le halgo hp hp.isNonnegProfile i
  have h2 := simpleScaledGreedy_load_sdiff_le halgo hp i
  linarith

/-- **Lemma (`lem:wrobustness`, upper bound, `main.tex:351-360`)**: `SimpleScaledGreedy` is
`n²`-robust on nonnegative profiles (for arbitrary predictions). -/
theorem simpleScaledGreedy_isRobust (algo : AllocRule Machine Job) :
    (simpleScaledGreedyMechanism algo).IsRobustOn IsNonnegProfile
      ((Fintype.card Machine : ℝ) ^ 2) := by
  intro p pHat hp _
  obtain ⟨σStar, hσStar⟩ := exists_makespan_eq_optMakespan p
  set σ := simpleScaledGreedyAlloc algo pHat p
  have hjob : ∀ j : Job, p (σ j) j ≤ (Fintype.card Machine : ℝ) * p (σStar j) j := by
    intro j
    have h1 : p (σ j) j ≤ simpleScaledGreedyRatio algo pHat (σ j) j * p (σ j) j :=
      le_mul_of_one_le_left (hp (σ j) j) (one_le_simpleScaledGreedyRatio algo pHat (σ j) j)
    have h2 : simpleScaledGreedyRatio algo pHat (σ j) j * p (σ j) j ≤
        simpleScaledGreedyRatio algo pHat (σStar j) j * p (σStar j) j :=
      weightedMinAlloc_le (simpleScaledGreedyRatio algo pHat)
        (simpleScaledGreedyPrio algo pHat) p j (σStar j)
    have h3 : simpleScaledGreedyRatio algo pHat (σStar j) j * p (σStar j) j ≤
        (Fintype.card Machine : ℝ) * p (σStar j) j :=
      mul_le_mul_of_nonneg_right (simpleScaledGreedyRatio_le_card algo pHat (σStar j) j)
        (hp (σStar j) j)
    linarith
  calc makespan p σ ≤ totalWork p σ := makespan_le_totalWork hp σ
    _ = ∑ j : Job, p (σ j) j := rfl
    _ ≤ ∑ j : Job, (Fintype.card Machine : ℝ) * p (σStar j) j := Finset.sum_le_sum fun j _ ↦ hjob j
    _ = (Fintype.card Machine : ℝ) * totalWork p σStar := (Finset.mul_sum _ _ _).symm
    _ ≤ (Fintype.card Machine : ℝ) * ((Fintype.card Machine : ℝ) * makespan p σStar) := by
        gcongr
        exact totalWork_le_card_mul_makespan p σStar
    _ = (Fintype.card Machine : ℝ) ^ 2 * optMakespan p := by rw [hσStar]; ring

/-- **Lemma (`lem:wrobustness`, tight `Ω(n²)` lower bound, Appendix A, `main.tex:773-814`)**:
when `2 ≤ n`, `2n - 2 ≤ m`, and `algo` computes an optimal schedule on strictly positive profiles
(`α = 1`), any robustness ratio `β` achieved by `SimpleScaledGreedy` on strictly positive profiles
satisfies `n(n - 1) ≤ β`. -/
theorem simpleScaledGreedy_robustness_lowerBound {algo : AllocRule Machine Job}
    (halgo : IsApproxSchedulingAlg algo IsPositiveProfile 1)
    (hmach : 2 ≤ Fintype.card Machine)
    (hjob : 2 * Fintype.card Machine - 2 ≤ Fintype.card Job)
    {β : ℝ} (hrob : (simpleScaledGreedyMechanism algo).IsRobustOn IsPositiveProfile β) :
    (Fintype.card Machine : ℝ) * ((Fintype.card Machine : ℝ) - 1) ≤ β := by
  classical
  by_contra hlt_not
  have hβ_lt : β < (Fintype.card Machine : ℝ) * ((Fintype.card Machine : ℝ) - 1) :=
    not_le.mp hlt_not
  set n := Fintype.card Machine
  set m := Fintype.card Job
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmach
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnn1_ge : (2 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  let β' : ℝ := max β 0
  have hβ'_nn : 0 ≤ β' := le_max_right β 0
  have hβ'_lt : β' < (n : ℝ) * ((n : ℝ) - 1) := max_lt hβ_lt (by linarith)
  let ε : ℝ := min (1 / 4 : ℝ) (((n : ℝ) * ((n : ℝ) - 1) - β') / (4 * (β' + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hε_le_q : ε ≤ 1 / 4 := min_le_left _ _
  have hε_gap : β' * (1 + 2 * ε) < (n : ℝ) * ((n : ℝ) - 1) := by
    have hle : ε ≤ ((n : ℝ) * ((n : ℝ) - 1) - β') / (4 * (β' + 1)) := min_le_right _ _
    have hmul : 4 * (β' + 1) * ε ≤ (n : ℝ) * ((n : ℝ) - 1) - β' := by
      have := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 4 * (β' + 1) by positivity)
      have hne : (4 * (β' + 1) : ℝ) ≠ 0 := by positivity
      rwa [mul_div_cancel₀ _ hne] at this
    nlinarith
  let L : ℝ := (n : ℝ) * ((n : ℝ) - 1) + 2
  have hL_gt_nn1 : (n : ℝ) * ((n : ℝ) - 1) < L := by dsimp [L]; linarith
  have hL_gt_n : (n : ℝ) < L := by dsimp [L]; nlinarith
  let δ : ℝ := ε / ((m : ℝ) + 1)
  have hδ_pos : 0 < δ := div_pos hε_pos (by positivity)
  have hmδ_lt : (m : ℝ) * δ < ε := by
    have h1 : (m : ℝ) < (m : ℝ) + 1 := by linarith
    have hden : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    calc (m : ℝ) * δ = ε * ((m : ℝ) / ((m : ℝ) + 1)) := by dsimp [δ]; ring
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).mpr h1) hε_pos
      _ = ε := mul_one ε
  let eM : Machine ≃ Fin n := Fintype.equivFin Machine
  let eJ : Job ≃ Fin m := Fintype.equivFin Job
  let mLast : Machine := eM.symm ⟨n - 1, by omega⟩
  let mZero : Machine := eM.symm ⟨0, by omega⟩
  have hmZero_ne_last : mZero ≠ mLast := fun h ↦ by
    have := congrArg Fin.val (eM.symm.injective h)
    dsimp at this
    omega
  let A : Finset Job := Finset.univ.filter fun j ↦ (eJ j).val < n - 1
  let B : Finset Job := Finset.univ.filter fun j ↦ n - 1 ≤ (eJ j).val ∧ (eJ j).val < 2 * (n - 1)
  let E : Finset Job := Finset.univ.filter fun j ↦ 2 * (n - 1) ≤ (eJ j).val
  have hE_le_m : (E.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast E.card_le_univ
  have hEδ_lt : (E.card : ℝ) * δ < ε :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hE_le_m hδ_pos.le) hmδ_lt
  let homeOf (j : Job) : Machine :=
    if h : (eJ j).val < n - 1 then eM.symm ⟨(eJ j).val, by omega⟩ else mZero
  let partnerOf (j : Job) : Machine :=
    if h : n - 1 ≤ (eJ j).val ∧ (eJ j).val < 2 * (n - 1) then
      eM.symm ⟨(eJ j).val - (n - 1), by omega⟩
    else mZero
  have hhome_ne_last : ∀ j ∈ A, homeOf j ≠ mLast := fun j hj h ↦ by
    have hlt : (eJ j).val < n - 1 := (Finset.mem_filter.mp hj).2
    have heq : eM.symm ⟨(eJ j).val, by omega⟩ = mLast := by
      simpa only [homeOf, dite_eq_left hlt] using h
    have := congrArg Fin.val (eM.symm.injective heq)
    dsimp at this
    omega
  have hA_card : A.card = n - 1 := by
    have heq : A = Finset.univ.image (fun k : Fin (n - 1) ↦ eJ.symm ⟨k.val, by omega⟩) := by
      ext j
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hlt
        refine ⟨⟨(eJ j).val, hlt⟩, ?_⟩
        apply eJ.injective
        ext
        simp
      · rintro ⟨k, rfl⟩
        simp [k.isLt]
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro k₁ k₂ hk
      have := congrArg Fin.val (eJ.symm.injective hk)
      exact Fin.ext this
  let pHat : Machine → Job → ℝ := fun i j ↦
    if (eJ j).val < n - 1 then
      if i = homeOf j then 1 else if i = mLast then (n : ℝ) else L
    else if (eJ j).val < 2 * (n - 1) then
      if i = partnerOf j then
        if partnerOf j = mZero then (n : ℝ) * ((n : ℝ) - 1) - (E.card : ℝ) * δ
        else (n : ℝ) * ((n : ℝ) - 1)
      else L
    else
      if i = mZero then δ else L
  have hpHat_pos : IsPositiveProfile pHat := fun i j ↦ by
    dsimp only [pHat]
    split_ifs <;> linarith
  -- Construct schedule `σ₀` achieving makespan `n * (n - 1)` on `pHat`.
  let σ₀ : Job → Machine := fun j ↦
    if (eJ j).val < n - 1 then mLast
    else if (eJ j).val < 2 * (n - 1) then partnerOf j
    else mZero
  have hopt_pHat : optMakespan pHat ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    refine (optMakespan_le_makespan pHat σ₀).trans (makespan_le_iff.mpr fun i ↦ ?_)
    by_cases hiLast : i = mLast
    · subst hiLast
      have hflt : assignedJobs σ₀ mLast = A := by
        ext j
        simp only [mem_assignedJobs, A, Finset.mem_filter, Finset.mem_univ, true_and, σ₀]
        split_ifs with h1 h2
        · simp [h1]
        · constructor
          · intro h
            have hlt : n - 1 ≤ (eJ j).val ∧ (eJ j).val < 2 * (n - 1) := ⟨by omega, h2⟩
            have hval : eM.symm ⟨(eJ j).val - (n - 1), by omega⟩ = mLast := by
              simpa only [partnerOf, dite_eq_left hlt] using h
            have := congrArg Fin.val (eM.symm.injective hval)
            dsimp at this; omega
          · intro h; omega
        · simp [hmZero_ne_last, h1]
      rw [load_eq_sum_assignedJobs, hflt]
      have hterm : ∀ j ∈ A, pHat mLast j = (n : ℝ) := fun j hj ↦ by
        have hlt : (eJ j).val < n - 1 := (Finset.mem_filter.mp hj).2
        simp [pHat, hlt, (hhome_ne_last j hj).symm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hA_card, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      linarith
    · have hi_lt : (eM i).val < n - 1 := by
        have hlt := (eM i).isLt
        have hne : (eM i).val ≠ n - 1 := fun heq ↦ hiLast (by
          apply eM.injective; ext; simpa [mLast] using heq)
        omega
      let jB : Job := eJ.symm ⟨n - 1 + (eM i).val, by omega⟩
      have hjB_val : (eJ jB).val = n - 1 + (eM i).val := by simp [jB]
      have hjB_partner : partnerOf jB = i := by
        have hcond : n - 1 ≤ (eJ jB).val ∧ (eJ jB).val < 2 * (n - 1) := by omega
        simp only [partnerOf, dite_eq_left hcond]
        apply eM.injective
        ext
        simp [hjB_val]
      have hjB_notA : ¬ (eJ jB).val < n - 1 := by omega
      have hjB_B : (eJ jB).val < 2 * (n - 1) := by omega
      by_cases hiZero : i = mZero
      · subst hiZero
        have hflt : assignedJobs σ₀ mZero = insert jB E := by
          ext j
          simp only [mem_assignedJobs, E, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, σ₀]
          split_ifs with h1 h2
          · simp only [hmZero_ne_last.symm, false_iff, not_or]
            refine ⟨fun h ↦ by rw [h] at h1; exact hjB_notA h1, by omega⟩
          · constructor
            · intro h
              left
              have hcond : n - 1 ≤ (eJ j).val ∧ (eJ j).val < 2 * (n - 1) := ⟨by omega, h2⟩
              have hp_eq : eM.symm ⟨(eJ j).val - (n - 1), by omega⟩ = mZero := by
                simpa only [partnerOf, dite_eq_left hcond] using h
              have hv : (eM mZero).val = (eJ j).val - (n - 1) := by
                have := congrArg (fun x ↦ (eM x).val) hp_eq
                simpa using this.symm
              apply eJ.injective; ext; simp [jB]; omega
            · rintro (rfl | hE)
              · exact hjB_partner
              · omega
          · simp only [true_iff]
            right; omega
        have hjB_notE : jB ∉ E := by simp [E, hjB_val]; omega
        rw [load_eq_sum_assignedJobs, hflt, Finset.sum_insert hjB_notE]
        have hp_jB : pHat mZero jB = (n : ℝ) * ((n : ℝ) - 1) - (E.card : ℝ) * δ := by
          simp [pHat, hjB_notA, hjB_B, hjB_partner]
        have hp_E : ∀ j ∈ E, pHat mZero j = δ := fun j hj ↦ by
          have hge : 2 * (n - 1) ≤ (eJ j).val := (Finset.mem_filter.mp hj).2
          have h1 : ¬ (eJ j).val < n - 1 := by omega
          have h2 : ¬ (eJ j).val < 2 * (n - 1) := by omega
          simp [pHat, h1, h2]
        rw [hp_jB, Finset.sum_congr rfl hp_E, Finset.sum_const, nsmul_eq_mul]
        linarith
      · have hflt : assignedJobs σ₀ i = {jB} := by
          ext j
          simp only [mem_assignedJobs, Finset.mem_singleton, σ₀]
          split_ifs with h1 h2
          · exact ⟨fun h ↦ absurd h.symm hiLast,
              fun h ↦ False.elim (hjB_notA (h ▸ h1))⟩
          · constructor
            · intro h
              have hcond : n - 1 ≤ (eJ j).val ∧ (eJ j).val < 2 * (n - 1) := ⟨by omega, h2⟩
              have hp_eq : eM.symm ⟨(eJ j).val - (n - 1), by omega⟩ = i := by
                simpa only [partnerOf, dite_eq_left hcond] using h
              have hv2 : (eM i).val = (eJ j).val - (n - 1) := by
                have := congrArg (fun x ↦ (eM x).val) hp_eq
                simpa using this.symm
              apply eJ.injective; ext; simp [jB]; omega
            · rintro rfl; exact hjB_partner
          · exact ⟨fun h ↦ absurd h.symm hiZero,
              fun h ↦ False.elim (h2 (h ▸ hjB_B))⟩
        rw [load_eq_sum_assignedJobs, hflt, Finset.sum_singleton]
        simp [pHat, hjB_notA, hjB_B, hjB_partner, hiZero]
  -- Deduce that `σHat = algo pHat` must assign every job in `A` to `mLast`.
  set σHat := algo pHat
  have hms_hat : makespan pHat σHat ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    have := halgo pHat hpHat_pos
    linarith
  have hσHat_B : ∀ j ∈ B, σHat j = partnerOf j := by
    intro j hj
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
    by_contra hne
    have hL : L ≤ makespan pHat σHat := by
      have hval : pHat (σHat j) j = L := by
        simp [pHat, show ¬ (eJ j).val < n - 1 by omega, h2, hne]
      rw [← hval]
      exact entry_le_makespan hpHat_pos.isNonnegProfile σHat j
    linarith
  have hσHat_E : ∀ j ∈ E, σHat j = mZero := by
    intro j hj
    have hge : 2 * (n - 1) ≤ (eJ j).val := (Finset.mem_filter.mp hj).2
    by_contra hne
    have hL : L ≤ makespan pHat σHat := by
      have hval : pHat (σHat j) j = L := by
        simp [pHat, show ¬ (eJ j).val < n - 1 by omega,
          show ¬ (eJ j).val < 2 * (n - 1) by omega, hne]
      rw [← hval]
      exact entry_le_makespan hpHat_pos.isNonnegProfile σHat j
    linarith
  have hσHat_A : ∀ j ∈ A, σHat j = mLast := by
    intro j hj
    have hlt : (eJ j).val < n - 1 := (Finset.mem_filter.mp hj).2
    by_contra hneLast
    by_cases hhome : σHat j = homeOf j
    · -- `homeOf j` already carries its partner job in `B` (plus `E` if `homeOf j = mZero`),
      -- so adding `j` of cost `1` exceeds `n * (n - 1)`.
      set i := homeOf j
      have hi_val : (eM i).val = (eJ j).val := by
        simp [i, homeOf, dite_eq_left hlt]
      let jB : Job := eJ.symm ⟨n - 1 + (eJ j).val, by omega⟩
      have hjB_val : (eJ jB).val = n - 1 + (eJ j).val := by simp [jB]
      have hjB_memB : jB ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
      have hjB_partner : partnerOf jB = i := by
        have hcond : n - 1 ≤ (eJ jB).val ∧ (eJ jB).val < 2 * (n - 1) := by omega
        simp only [partnerOf, dite_eq_left hcond]
        apply eM.injective; ext; simp [hjB_val, hi_val]
      have hjB_sig : σHat jB = i := (hσHat_B jB hjB_memB).trans hjB_partner
      have hj_ne_jB : j ≠ jB := fun h ↦ by rw [h] at hlt; omega
      have hload_gt : (n : ℝ) * ((n : ℝ) - 1) < load pHat σHat i := by
        rw [load_eq_sum_assignedJobs]
        by_cases hiZ : i = mZero
        · have hsub : insert j (insert jB E) ⊆ assignedJobs σHat i := by
            intro x hx
            rw [mem_assignedJobs]
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hhome
            · rcases Finset.mem_insert.mp hx' with rfl | hxE
              · exact hjB_sig
              · exact (hσHat_E x hxE).trans hiZ.symm
          have hj_not : j ∉ insert jB E := by
            simp only [Finset.mem_insert, E, Finset.mem_filter, Finset.mem_univ, true_and,
              not_or]
            exact ⟨hj_ne_jB, by omega⟩
          have hjB_notE : jB ∉ E := by simp [E, hjB_val]; omega
          have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦
            (hpHat_pos i x).le
          rw [Finset.sum_insert hj_not, Finset.sum_insert hjB_notE] at hsum_le
          have hp_j : pHat i j = 1 := by simp [pHat, hlt, i]
          have hp_jB : pHat i jB = (n : ℝ) * ((n : ℝ) - 1) - (E.card : ℝ) * δ := by
            simp [pHat, show ¬ (eJ jB).val < n - 1 by omega,
              show (eJ jB).val < 2 * (n - 1) by omega, hjB_partner, hiZ]
          have hp_E : ∀ x ∈ E, pHat i x = δ := fun x hx ↦ by
            have hge : 2 * (n - 1) ≤ (eJ x).val := (Finset.mem_filter.mp hx).2
            simp [pHat, show ¬ (eJ x).val < n - 1 by omega,
              show ¬ (eJ x).val < 2 * (n - 1) by omega, hiZ]
          rw [hp_j, hp_jB, Finset.sum_congr rfl hp_E, Finset.sum_const, nsmul_eq_mul] at hsum_le
          linarith
        · have hsub : ({j, jB} : Finset Job) ⊆ assignedJobs σHat i := by
            intro x hx
            rw [mem_assignedJobs]
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hhome
            · rw [Finset.mem_singleton.mp hx']; exact hjB_sig
          have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦
            (hpHat_pos i x).le
          rw [Finset.sum_pair hj_ne_jB] at hsum_le
          have hp_j : pHat i j = 1 := by simp [pHat, hlt, i]
          have hp_jB : pHat i jB = (n : ℝ) * ((n : ℝ) - 1) := by
            simp [pHat, show ¬ (eJ jB).val < n - 1 by omega,
              show (eJ jB).val < 2 * (n - 1) by omega, hjB_partner, hiZ]
          rw [hp_j, hp_jB] at hsum_le
          linarith
      linarith [load_le_makespan pHat σHat i]
    · have hL : L ≤ makespan pHat σHat := by
        have hval : pHat (σHat j) j = L := by simp [pHat, hlt, hhome, hneLast]
        rw [← hval]
        exact entry_le_makespan hpHat_pos.isNonnegProfile σHat j
      linarith
  -- Define actual instance `p` from Figure 2(b) (`main.tex:798-806`), strictly positive.
  let p : Machine → Job → ℝ := fun i j ↦
    if (eJ j).val < n - 1 then
      if i = homeOf j then 1 + ε else if i = mLast then (n : ℝ) else L
    else
      if i = mZero then δ else L
  have hp_pos : IsPositiveProfile p := fun i j ↦ by
    dsimp only [p]
    split_ifs <;> linarith
  -- Every job in `A` is assigned to `mLast` by `SimpleScaledGreedy`.
  have hsg_A : ∀ j ∈ A, simpleScaledGreedyAlloc algo pHat p j = mLast := by
    intro j hj
    have hlt : (eJ j).val < n - 1 := (Finset.mem_filter.mp hj).2
    rw [simpleScaledGreedyAlloc, weightedMinAlloc_eq_iff]
    intro k hk
    have hrmLast : simpleScaledGreedyRatio algo pHat mLast j = 1 := by
      have := simpleScaledGreedyRatio_predMachine algo hpHat_pos j
      simpa only [σHat, hσHat_A j hj] using this
    have hpmLast : p mLast j = (n : ℝ) := by simp [p, hlt, (hhome_ne_last j hj).symm]
    have hstrict : simpleScaledGreedyRatio algo pHat mLast j * p mLast j <
        simpleScaledGreedyRatio algo pHat k j * p k j := by
      rw [hrmLast, hpmLast, one_mul]
      by_cases hkh : k = homeOf j
      · subst hkh
        have hrhome : simpleScaledGreedyRatio algo pHat (homeOf j) j = (n : ℝ) := by
          unfold simpleScaledGreedyRatio
          have hp1 : pHat (algo pHat j) j = (n : ℝ) := by
            change pHat (σHat j) j = (n : ℝ)
            rw [hσHat_A j hj]
            simp [pHat, hlt, (hhome_ne_last j hj).symm]
          have hp2 : pHat (homeOf j) j = 1 := by simp [pHat, hlt]
          rw [hp1, hp2, div_one, min_self, max_eq_right (by linarith : (1 : ℝ) ≤ (n : ℝ))]
        have hphome : p (homeOf j) j = 1 + ε := by simp [p, hlt]
        rw [hrhome, hphome]
        nlinarith
      · have hrk : 1 ≤ simpleScaledGreedyRatio algo pHat k j :=
          one_le_simpleScaledGreedyRatio algo pHat k j
        have hpk : p k j = L := by simp [p, hlt, hkh, hk]
        rw [hpk]
        nlinarith
    exact ⟨hstrict.le, fun _ ↦ hstrict⟩
  have hms_ge : (n : ℝ) * ((n : ℝ) - 1) ≤
      makespan p (simpleScaledGreedyAlloc algo pHat p) := by
    refine le_trans ?_ (load_le_makespan p (simpleScaledGreedyAlloc algo pHat p) mLast)
    rw [load_eq_sum_assignedJobs]
    have hsub : A ⊆ assignedJobs (simpleScaledGreedyAlloc algo pHat p) mLast :=
      fun j hj ↦ mem_assignedJobs.mpr (hsg_A j hj)
    calc (n : ℝ) * ((n : ℝ) - 1) = ∑ _j ∈ A, (n : ℝ) := by
            rw [Finset.sum_const, hA_card, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n),
              Nat.cast_one]; ring
      _ = ∑ j ∈ A, p mLast j := Finset.sum_congr rfl fun j hj ↦ by
            have hlt : (eJ j).val < n - 1 := (Finset.mem_filter.mp hj).2
            simp [p, hlt, (hhome_ne_last j hj).symm]
      _ ≤ ∑ j ∈ assignedJobs (simpleScaledGreedyAlloc algo pHat p) mLast, p mLast j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ (hp_pos mLast j).le
  -- Upper bound `optMakespan p ≤ 1 + 2 * ε`.
  let σOpt : Job → Machine := fun j ↦ if (eJ j).val < n - 1 then homeOf j else mZero
  have hopt_p : optMakespan p ≤ 1 + 2 * ε := by
    refine (optMakespan_le_makespan p σOpt).trans (makespan_le_iff.mpr fun i ↦ ?_)
    rw [load_eq_sum_assignedJobs]
    by_cases hiLast : i = mLast
    · subst hiLast
      have hempty : assignedJobs σOpt mLast = ∅ := by
        ext j
        simp only [mem_assignedJobs, Finset.notMem_empty, iff_false, σOpt]
        split_ifs with h1
        · exact hhome_ne_last j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · exact hmZero_ne_last
      rw [hempty, Finset.sum_empty]
      linarith
    · have hi_lt : (eM i).val < n - 1 := by
        have hlt := (eM i).isLt
        have hne : (eM i).val ≠ n - 1 := fun heq ↦ hiLast (by
          apply eM.injective; ext; simpa [mLast] using heq)
        omega
      let jA : Job := eJ.symm ⟨(eM i).val, by omega⟩
      have hjA_val : (eJ jA).val = (eM i).val := by simp [jA]
      have hjA_lt : (eJ jA).val < n - 1 := by omega
      have hjA_home : homeOf jA = i := by
        simp only [homeOf, dite_eq_left hjA_lt]
        apply eM.injective; ext; simp [hjA_val]
      have hsub : assignedJobs σOpt i ⊆ insert jA (Finset.univ \ A) := by
        intro j hj
        have hσ := mem_assignedJobs.mp hj
        rw [Finset.mem_insert]
        by_cases hjlt : (eJ j).val < n - 1
        · left
          simp only [σOpt, hjlt, ↓reduceIte, homeOf] at hσ
          have hv : (eJ j).val = (eM i).val := by
            have := congrArg (fun x ↦ (eM x).val) hσ
            simpa using this
          apply eJ.injective; ext; simp [jA, hv]
        · right
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hA ↦ hjlt (Finset.mem_filter.mp hA).2⟩
      by_cases hiZero : i = mZero
      · subst hiZero
        have hjA_not : jA ∉ Finset.univ \ A := by
          simp [A, hjA_lt]
        calc ∑ j ∈ assignedJobs σOpt mZero, p mZero j
            ≤ ∑ j ∈ insert jA (Finset.univ \ A), p mZero j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ (hp_pos mZero j).le
          _ = p mZero jA + ∑ j ∈ Finset.univ \ A, p mZero j := Finset.sum_insert hjA_not
          _ = (1 + ε) + ∑ _j ∈ Finset.univ \ A, δ := by
              congr 1
              · simp [p, hjA_lt, hjA_home]
              · refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hnotA : ¬ (eJ j).val < n - 1 := fun h ↦
                  (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                simp [p, hnotA]
          _ ≤ (1 + ε) + (m : ℝ) * δ := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hc : ((Finset.univ \ A).card : ℝ) ≤ (m : ℝ) := by
                exact_mod_cast (Finset.univ \ A).card_le_univ
              nlinarith
          _ ≤ 1 + 2 * ε := by linarith
      · have hflt : assignedJobs σOpt i = {jA} := by
          ext j
          simp only [mem_assignedJobs, Finset.mem_singleton, σOpt]
          split_ifs with h1
          · constructor
            · intro h
              simp only [homeOf, dite_eq_left h1] at h
              have hv : (eJ j).val = (eM i).val := by
                have := congrArg (fun x ↦ (eM x).val) h
                simpa using this
              apply eJ.injective; ext; simp [jA, hv]
            · rintro rfl; exact hjA_home
          · exact ⟨fun h ↦ absurd h.symm hiZero, fun h ↦ by subst h; omega⟩
        rw [hflt, Finset.sum_singleton]
        have hpjA : p i jA = 1 + ε := by simp [p, hjA_lt, hjA_home]
        linarith
  have hbound : makespan p (simpleScaledGreedyAlloc algo pHat p) ≤ β * optMakespan p :=
    hrob p pHat hp_pos hpHat_pos
  have hβ_le : β * optMakespan p ≤ β' * (1 + 2 * ε) :=
    (mul_le_mul_of_nonneg_right (le_max_left β 0) (optMakespan_nonneg hp_pos.isNonnegProfile)).trans
      (mul_le_mul_of_nonneg_left hopt_p hβ'_nn)
  linarith

/-- **Lemma (`lem:wstrategyproof`, `main.tex:367-370`)**: for every predicted instance `p̂`,
`SimpleScaledGreedy` satisfies the Monotonicity Property. -/
theorem simpleScaledGreedy_isMonotone (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) :
    IsMonotone (simpleScaledGreedyAlloc algo pHat) :=
  weightedMinAlloc_isMonotone (simpleScaledGreedyRatio_pos algo pHat)
    (simpleScaledGreedyPrio algo pHat)

/-- **Lemma (`lem:wstrategyproof`, `main.tex:367-370`)**: `SimpleScaledGreedy` is a strategyproof
(DSIC) learning-augmented mechanism across all real profiles. -/
theorem simpleScaledGreedy_isStrategyproof (algo : AllocRule Machine Job) :
    (simpleScaledGreedyMechanism algo).IsStrategyproof :=
  fun pHat ↦
    weightedMinMechanism_isDSIC (simpleScaledGreedyRatio_pos algo pHat)
      (simpleScaledGreedyPrio algo pHat)

/-- **Section 3 Theorem (`main.tex:381-383`)**: for any `α`-approximation scheduling algorithm
`algo`, `SimpleScaledGreedy` is strategyproof, `2α`-consistent on strictly positive profiles, and
`n²`-robust on nonnegative (hence strictly positive) profiles. -/
theorem simpleScaledGreedy_main {algo : AllocRule Machine Job} {α : ℝ}
    (halgo : IsApproxSchedulingAlg algo IsPositiveProfile α) :
    (simpleScaledGreedyMechanism algo).IsStrategyproof ∧
      (simpleScaledGreedyMechanism algo).IsConsistentOn IsPositiveProfile (2 * α) ∧
      (simpleScaledGreedyMechanism algo).IsRobustOn IsNonnegProfile
        ((Fintype.card Machine : ℝ) ^ 2) :=
  ⟨simpleScaledGreedy_isStrategyproof algo,
    simpleScaledGreedy_isConsistent halgo,
    simpleScaledGreedy_isRobust algo⟩

end SimpleScaledGreedyAnalysis

end Papers.arxiv_2209_04058
