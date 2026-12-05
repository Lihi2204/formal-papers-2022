module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayank Singhal, Suman Banerjee,
   "Envy\mbox{-}free Trip Planning in Group Trip Planning Query Problem", arXiv:2207.07836,
   https://arxiv.org/abs/2207.07836. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2207_07836.ProductBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exhaustive Search Algorithm, Complexity, and Correctness (Algorithm 1, Theorems 1–2)

This module formalizes Section 3.1 (`main.tex:160-256`) of Singhal and Banerjee,
*"Envy-free Trip Planning in Group Trip Planning Query Problem"* (`arXiv:2207.07836`):

* **Algorithm 1 (, `main.tex:179-231`)**: Modeled explicitly in
  `Cslib.Algorithms.Lean.TimeM TimeSpaceCost`, faithfully implementing the nested category
  enumeration (`enumerateCategories`), the `Route_Matrix` table of `|Q| × (k + 3)` cells
  (`RouteRow`), the per-combination `DIS` array of size `b`, the pairwise envy loop over all
  `C(b, 2)` unordered member pairs (`Count` and `max` initialized to `0` and `-1`), the early-break
  feasibility scan (`flag`), and the branch returning either an optimal feasible POI tuple or the
  minimum additional distance `ε = d - D`.
* **Theorem 1 (, `main.tex:248-250`)**: Both exact non-asymptotic worst-case bounds
  for arbitrary finite vertex types (`exhaustiveSearch_time_le`, `exhaustiveSearch_space_le`, using
  Lemma 1's `card_poiCombinations_le_pow`) and asymptotic `Cslib.CostIsBigO` bounds
  `O(n^k · b^2)` in time (`exhaustiveSearch_time_isBigO`) and `O(n^k + b)` in extra space
  (`exhaustiveSearch_space_isBigO`) for fixed constant `k ≥ 1` (`main.tex:158`).
* **Theorem 2 (, `main.tex:253-255`)**: Correctness of Algorithm 1 — whenever the
  feasible solution set is nonempty, Algorithm 1 returns an optimal Envy-Free GTP solution
  (`exhaustiveSearch_correct`).
* **Surrogate Problem Correctness (`Eq:3`, `main.tex:239-245`)**: Whenever the feasible solution
  set is empty and every category is nonempty, Algorithm 1 returns `ε = d - D > 0` which is the
  exact minimum additional threshold distance making the feasible set nonempty
  (`exhaustiveSearch_infeasible_minAdditionalDist`).

## Main definitions

* `Papers.arxiv_2207_07836.RouteRow`: one `(k + 3)`-cell row of `Route_Matrix`.
* `Papers.arxiv_2207_07836.Algo1Output`: output of Algorithm 1 (optimal tuple or additional
  distance `ε`).
* `Papers.arxiv_2207_07836.enumerateCategories`: recursive enumeration of `V₁ × ⋯ × V_k`.
* `Papers.arxiv_2207_07836.exhaustiveSearch`: full cost-tracked implementation of Algorithm 1.
* `Papers.arxiv_2207_07836.FinEnvyFreeGTPInstance`: finite-instance family for `Cslib.CostIsBigO`.

## Main results

* `Papers.arxiv_2207_07836.exhaustiveSearch_correct`: Theorem 2 (`Th:2`).
* `Papers.arxiv_2207_07836.exhaustiveSearch_infeasible_minAdditionalDist`: Eq. `Eq:3` surrogate
  correctness.
* `Papers.arxiv_2207_07836.exhaustiveSearch_time_le`,
  `Papers.arxiv_2207_07836.exhaustiveSearch_space_le`: exact non-asymptotic bounds.
* `Papers.arxiv_2207_07836.exhaustiveSearch_time_isBigO`,
  `Papers.arxiv_2207_07836.exhaustiveSearch_space_isBigO`: Theorem 1 (`Th:1`).
-/

public section

namespace Papers.arxiv_2207_07836

open Asymptotics Cslib Cslib.Algorithms.Lean Filter

universe u

/-! ### Data Structures for `Route_Matrix` and Algorithm 1 Output -/

/-- A single row of Algorithm 1's `(k + 3)`-column table `Route_Matrix` (`main.tex:160-171`):
`k` POI cells, the aggregated group distance (`(k+1)`-th cell), the maximum pairwise distance gap
(`(k+2)`-th cell), and the 1-bit feasibility flag (`(k+3)`-th cell). -/
@[ext]
structure RouteRow (V : Type u) (k : ℕ) where
  /-- The POI combination `ρ = (v_1, …, v_k)` stored in the first `k` cells. -/
  pois : Fin k → V
  /-- The aggregated group distance `D_U(ρ)` stored in the `(k + 1)`-th cell. -/
  aggrDist : ℝ
  /-- The maximum pairwise distance difference `d^ρ_max` stored in the `(k + 2)`-th cell. -/
  maxDiff : ℝ
  /-- The 1-bit feasibility indicator stored in the `(k + 3)`-th cell (`true` iff feasible). -/
  isFeasible : Bool

/-- Output returned by Algorithm 1 (`main.tex:220-228`). -/
inductive Algo1Output (V : Type u) (k : ℕ) where
  /-- An optimal feasible POI combination `⟨v*_1, …, v*_k⟩` when a feasible solution exists. -/
  | optimal (pois : Fin k → V)
  /-- Minimum additional distance `ε = d - D` when no feasible solution exists (and `Q ≠ ∅`). -/
  | infeasible (additionalDist : ℝ)
  /-- Returned only in the degenerate case where some category is empty (`Q = ∅`). -/
  | emptySearchSpace

/-! ### Cartesian Enumeration of Categories and Unordered Member Pairs -/

/-- Recursive cartesian enumeration of `ls 0 × ls 1 × ⋯ × ls (k - 1)`, modeling the `k` nested
`for` loops of Algorithm 1 (`main.tex:185-188`). -/
def enumerateCategories {V : Type u} : {k : ℕ} → (Fin k → List V) → List (Fin k → V)
  | 0, _ => [Fin.elim0]
  | _ + 1, ls =>
    (ls 0).flatMap fun v ↦
      (enumerateCategories fun i ↦ ls i.succ).map fun rest ↦ Fin.cons v rest

/-- Membership in `enumerateCategories` holds iff each coordinate belongs to its category list. -/
theorem mem_enumerateCategories {V : Type u} :
    ∀ {k : ℕ} (ls : Fin k → List V) (ρ : Fin k → V),
      ρ ∈ enumerateCategories ls ↔ ∀ i : Fin k, ρ i ∈ ls i
  | 0, ls, ρ => by
    simp only [enumerateCategories, List.mem_singleton]
    exact ⟨fun h i ↦ i.elim0, fun _ ↦ funext fun i ↦ i.elim0⟩
  | k + 1, ls, ρ => by
    simp only [enumerateCategories, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨v, hv, rest, hrest, rfl⟩ i
      refine Fin.cases ?_ ?_ i
      · simpa only [Fin.cons_zero] using hv
      · intro j
        have hj := (mem_enumerateCategories (fun m ↦ ls m.succ) rest).mp hrest j
        simpa only [Fin.cons_succ] using hj
    · intro h
      refine ⟨ρ 0, h 0, fun j ↦ ρ j.succ, ?_, ?_⟩
      · exact (mem_enumerateCategories (fun m ↦ ls m.succ) (fun j ↦ ρ j.succ)).mpr fun j ↦
          h j.succ
      · exact funext (Fin.cases rfl fun _ ↦ rfl)

/-- The length of `enumerateCategories ls` equals `∏ i, (ls i).length`. -/
theorem length_enumerateCategories {V : Type u} :
    ∀ {k : ℕ} (ls : Fin k → List V),
      (enumerateCategories ls).length = ∏ i : Fin k, (ls i).length
  | 0, _ => rfl
  | k + 1, ls => by
    simp only [enumerateCategories, List.length_flatMap, List.length_map,
      length_enumerateCategories (fun i : Fin k ↦ ls i.succ), List.map_const',
      List.sum_replicate, smul_eq_mul, Fin.prod_univ_succ]

/-- Canonical list of all ordered pairs `(i, j) : Fin b × Fin b` with `i < j`, corresponding
bijectively to the `C(b, 2)` unordered 2-element subsets `C(U, 2)` (`main.tex:197`). -/
def unorderedPairs (b : ℕ) : List (Fin b × Fin b) :=
  (List.finRange b).flatMap fun i ↦
    (List.finRange b).filterMap fun j ↦ if i < j then some (i, j) else none

/-- Membership in `unorderedPairs b` is equivalent to `p.1 < p.2`. -/
theorem mem_unorderedPairs {b : ℕ} {p : Fin b × Fin b} :
    p ∈ unorderedPairs b ↔ p.1 < p.2 := by
  unfold unorderedPairs
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · rintro ⟨i, j, hj⟩
    split_ifs at hj with h
    · cases hj
      exact h
  · intro h
    exact ⟨p.1, p.2, by simp [h]⟩

/-- `unorderedPairs b` has no duplicate entries. -/
theorem nodup_unorderedPairs (b : ℕ) : (unorderedPairs b).Nodup := by
  unfold unorderedPairs
  refine List.nodup_flatMap.mpr ⟨fun i _ ↦ ?_, ?_⟩
  · refine List.Nodup.filterMap (fun j₁ j₂ o h₁ h₂ ↦ ?_) (List.nodup_finRange b)
    simp only [Option.mem_def] at h₁ h₂
    split_ifs at h₁ with hi₁
    split_ifs at h₂ with hi₂
    exact (Prod.mk.inj (Option.some.inj (h₁.trans h₂.symm))).2
  · refine (List.nodup_finRange b).pairwise_of_forall_ne fun i₁ _ i₂ _ hne p hp₁ hp₂ ↦ ?_
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at hp₁ hp₂
    obtain ⟨j₁, hj₁⟩ := hp₁
    obtain ⟨j₂, hj₂⟩ := hp₂
    split_ifs at hj₁ with h₁
    split_ifs at hj₂ with h₂
    cases hj₁
    exact hne (Prod.mk.inj (Option.some.inj hj₂)).1.symm

private theorem sum_range_id_nat (b : ℕ) : ∑ i ∈ Finset.range b, i = b * (b - 1) / 2 := by
  induction b with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases m with _ | m'
    · simp
    · have heven : 2 ∣ (m' + 1) * m' := by
        rcases Nat.even_or_odd m' with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(k + k + 1) * k, by ring⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      have hdiv : (m' + 1) * m' / 2 + (m' + 1) = (m' + 1 + 1) * (m' + 1) / 2 := by
        obtain ⟨q, hq⟩ := heven
        rw [hq]
        have h2 : (m' + 1 + 1) * (m' + 1) = 2 * (q + (m' + 1)) := by
          have : (m' + 1 + 1) * (m' + 1) = (m' + 1) * m' + 2 * (m' + 1) := by ring
          omega
        rw [h2]
        omega
      simpa only [Nat.add_sub_cancel] using hdiv

/-- The number of pairs in `unorderedPairs b` is exactly `Nat.choose b 2`. -/
theorem length_unorderedPairs (b : ℕ) : (unorderedPairs b).length = b.choose 2 := by
  have hcard : (unorderedPairs b).length =
      (Finset.univ.filter fun p : Fin b × Fin b ↦ p.1 < p.2).card := by
    rw [← List.toFinset_card_of_nodup (nodup_unorderedPairs b)]
    congr 1
    ext p
    simp only [List.mem_toFinset, mem_unorderedPairs, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hcard]
  have hfiber : (Finset.univ.filter fun p : Fin b × Fin b ↦ p.1 < p.2).card =
      ∑ j : Fin b, (Finset.univ.filter fun i : Fin b ↦ i < j).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := Prod.snd) (t := (Finset.univ : Finset (Fin b))) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.card_eq_sum_ones]
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.2 ▸ hp.1
    · intro p₁ hp₁ p₂ hp₂ hfst
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext hfst (hp₁.2.trans hp₂.2.symm)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨(i, j), by simp [hi], rfl⟩
  rw [hfiber]
  have hlt_card : ∀ j : Fin b, (Finset.univ.filter fun i : Fin b ↦ i < j).card = j.1 := by
    intro j
    rw [← Finset.card_range j.1]
    refine Finset.card_bij (fun (i : Fin b) _ ↦ i.1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro m hm
      have hmj : m < j.1 := Finset.mem_range.mp hm
      have hmb : m < b := lt_trans hmj j.2
      exact ⟨⟨m, hmb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj⟩, rfl⟩
  simp only [hlt_card, Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ m), sum_range_id_nat,
    Nat.choose_two_right]

/-! ### Cost-Tracked Subroutines of Algorithm 1 (`main.tex:183-228`) -/

section Subroutines

variable {V : Type u} {k b : ℕ}

private noncomputable def sumSharedLoop (G : RoadNetwork V) (ρ : Fin k → V) :
    List (Fin (k - 1)) → ℝ → TimeM TimeSpaceCost ℝ
  | [], acc => do
    TimeSpaceCost.step 1 1
    pure acc
  | i :: is, acc => do
    TimeSpaceCost.step 2 2
    let d := shortestPathDist G (ρ ⟨i.1, by omega⟩) (ρ ⟨i.1 + 1, by omega⟩)
    sumSharedLoop G ρ is (acc + d)

private theorem ret_sumSharedLoop (G : RoadNetwork V) (ρ : Fin k → V)
    (l : List (Fin (k - 1))) (acc : ℝ) :
    (sumSharedLoop G ρ l acc).ret =
      acc + (l.map fun i ↦
        shortestPathDist G (ρ ⟨i.1, by omega⟩) (ρ ⟨i.1 + 1, by omega⟩)).sum := by
  induction l generalizing acc with
  | nil => simp [sumSharedLoop]
  | cons i is ih =>
    simp only [sumSharedLoop, TimeM.ret_bind, ih, List.map_cons, List.sum_cons, add_assoc]

private theorem time_sumSharedLoop (G : RoadNetwork V) (ρ : Fin k → V)
    (l : List (Fin (k - 1))) (acc : ℝ) :
    (sumSharedLoop G ρ l acc).time.time = 2 * l.length + 1 := by
  induction l generalizing acc with
  | nil => simp [sumSharedLoop]
  | cons i is ih =>
    simp only [sumSharedLoop, TimeM.time_bind, TimeSpaceCost.add_time, TimeSpaceCost.time_step, ih,
      List.length_cons]
    omega

private theorem peakSpace_sumSharedLoop (G : RoadNetwork V) (ρ : Fin k → V)
    (l : List (Fin (k - 1))) (acc : ℝ) :
    (sumSharedLoop G ρ l acc).time.peakSpace ≤ 2 := by
  induction l generalizing acc with
  | nil => simp [sumSharedLoop]
  | cons i is ih =>
    simp only [sumSharedLoop, TimeM.time_bind, TimeSpaceCost.add_peakSpace,
      TimeSpaceCost.peakSpace_step, max_le_iff]
    exact ⟨le_rfl, ih _⟩

/-- Compute the shared inter-POI distance `D_All = ∑_{i=1}^{k-1} dist(v_i, v_{i+1})` in
`2(k - 1) + 1` steps and `O(1)` auxiliary space. -/
noncomputable def computeSharedDistM (I : GTPInstance V k b) (ρ : Fin k → V) :
    TimeM TimeSpaceCost ℝ :=
  sumSharedLoop I.roadNetwork ρ (List.finRange (k - 1)) 0

theorem ret_computeSharedDistM (I : GTPInstance V k b) (ρ : Fin k → V) :
    (computeSharedDistM I ρ).ret = I.sharedPOIDist ρ := by
  unfold computeSharedDistM
  rw [ret_sumSharedLoop, zero_add, I.sharedPOIDist_eq, ← Fin.sum_univ_def]

theorem time_computeSharedDistM (I : GTPInstance V k b) (ρ : Fin k → V) :
    (computeSharedDistM I ρ).time.time = 2 * (k - 1) + 1 := by
  unfold computeSharedDistM
  rw [time_sumSharedLoop, List.length_finRange]

theorem peakSpace_computeSharedDistM (I : GTPInstance V k b) (ρ : Fin k → V) :
    (computeSharedDistM I ρ).time.peakSpace ≤ 2 :=
  peakSpace_sumSharedLoop _ _ _ _

private noncomputable def fillIndividualDistsLoop (I : GTPInstance V k b) (hk : 0 < k)
    (ρ : Fin k → V) (dAll : ℝ) : List (Fin b) → (Fin b → ℝ) → TimeM TimeSpaceCost (Fin b → ℝ)
  | [], arr => pure arr
  | u :: us, arr => do
    TimeSpaceCost.step 4 2
    let du :=
      shortestPathDist I.roadNetwork (I.sources u) (ρ ⟨0, hk⟩) + dAll +
        shortestPathDist I.roadNetwork (ρ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
          (I.destinations u)
    fillIndividualDistsLoop I hk ρ dAll us (Function.update arr u du)

private theorem ret_fillIndividualDistsLoop (I : GTPInstance V k b) (hk : 0 < k)
    (ρ : Fin k → V) (dAll : ℝ) (l : List (Fin b)) (arr : Fin b → ℝ) (u : Fin b) :
    (fillIndividualDistsLoop I hk ρ dAll l arr).ret u =
      if u ∈ l then
        shortestPathDist I.roadNetwork (I.sources u) (ρ ⟨0, hk⟩) + dAll +
          shortestPathDist I.roadNetwork (ρ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
            (I.destinations u)
      else arr u := by
  induction l generalizing arr with
  | nil => simp [fillIndividualDistsLoop]
  | cons v vs ih =>
    simp only [fillIndividualDistsLoop, TimeM.ret_bind, ih, List.mem_cons]
    by_cases hv : u ∈ vs
    · simp [hv]
    · by_cases huv : u = v
      · subst huv
        simp [hv]
      · simp [hv, huv]

private theorem time_fillIndividualDistsLoop (I : GTPInstance V k b) (hk : 0 < k)
    (ρ : Fin k → V) (dAll : ℝ) (l : List (Fin b)) (arr : Fin b → ℝ) :
    (fillIndividualDistsLoop I hk ρ dAll l arr).time.time = 4 * l.length := by
  induction l generalizing arr with
  | nil => simp [fillIndividualDistsLoop]
  | cons v vs ih =>
    simp only [fillIndividualDistsLoop, TimeM.time_bind, TimeSpaceCost.add_time,
      TimeSpaceCost.time_step, ih, List.length_cons]
    omega

private theorem peakSpace_fillIndividualDistsLoop (I : GTPInstance V k b) (hk : 0 < k)
    (ρ : Fin k → V) (dAll : ℝ) (l : List (Fin b)) (arr : Fin b → ℝ) :
    (fillIndividualDistsLoop I hk ρ dAll l arr).time.peakSpace ≤ 2 := by
  induction l generalizing arr with
  | nil => simp [fillIndividualDistsLoop]
  | cons v vs ih =>
    simp only [fillIndividualDistsLoop, TimeM.time_bind, TimeSpaceCost.add_peakSpace,
      TimeSpaceCost.peakSpace_step, max_le_iff]
    exact ⟨le_rfl, ih _⟩

/-- Compute the `b`-element array `DIS` of individual distances for a POI combination `ρ`
(Algorithm 1, lines 190–193), in `O(b + k)` time and `b + O(1)` space (`main.tex:236`). -/
noncomputable def computeIndividualDistsM (I : GTPInstance V k b) (hk : 0 < k) (ρ : Fin k → V) :
    TimeM TimeSpaceCost (Fin b → ℝ) := do
  let dAll ← computeSharedDistM I ρ
  TimeSpaceCost.withSpace b (fillIndividualDistsLoop I hk ρ dAll (List.finRange b) (fun _ ↦ 0))

theorem ret_computeIndividualDistsM (I : GTPInstance V k b) (hk : 0 < k) (ρ : Fin k → V) :
    (computeIndividualDistsM I hk ρ).ret = I.individualDist hk ρ := by
  funext u
  unfold computeIndividualDistsM
  simp only [TimeM.ret_bind, TimeSpaceCost.ret_withSpace, ret_fillIndividualDistsLoop,
    List.mem_finRange, ↓reduceIte, ret_computeSharedDistM]
  exact (I.individualDist_eq hk ρ u).symm

theorem time_computeIndividualDistsM (I : GTPInstance V k b) (hk : 0 < k) (ρ : Fin k → V) :
    (computeIndividualDistsM I hk ρ).time.time = 2 * (k - 1) + 1 + 4 * b := by
  unfold computeIndividualDistsM
  simp only [TimeM.time_bind, TimeSpaceCost.add_time, TimeSpaceCost.time_withSpace,
    time_computeSharedDistM, time_fillIndividualDistsLoop, List.length_finRange]

theorem peakSpace_computeIndividualDistsM (I : GTPInstance V k b) (hk : 0 < k) (ρ : Fin k → V) :
    (computeIndividualDistsM I hk ρ).time.peakSpace ≤ b + 2 := by
  unfold computeIndividualDistsM
  simp only [TimeM.time_bind, TimeSpaceCost.add_peakSpace, TimeSpaceCost.peakSpace_withSpace,
    max_le_iff]
  exact ⟨(peakSpace_computeSharedDistM I ρ).trans (by omega),
    Nat.add_le_add_left (peakSpace_fillIndividualDistsLoop _ _ _ _ _ _) b⟩

private noncomputable def sumAggrLoop (dis : Fin b → ℝ) :
    List (Fin b) → ℝ → TimeM TimeSpaceCost ℝ
  | [], acc => do
    TimeSpaceCost.step 1 1
    pure acc
  | u :: us, acc => do
    TimeSpaceCost.step 1 1
    sumAggrLoop dis us (acc + dis u)

private theorem ret_sumAggrLoop (dis : Fin b → ℝ) (l : List (Fin b)) (acc : ℝ) :
    (sumAggrLoop dis l acc).ret = acc + (l.map dis).sum := by
  induction l generalizing acc with
  | nil => simp [sumAggrLoop]
  | cons u us ih =>
    simp only [sumAggrLoop, TimeM.ret_bind, ih, List.map_cons, List.sum_cons, add_assoc]

private theorem time_sumAggrLoop (dis : Fin b → ℝ) (l : List (Fin b)) (acc : ℝ) :
    (sumAggrLoop dis l acc).time.time = l.length + 1 := by
  induction l generalizing acc with
  | nil => simp [sumAggrLoop]
  | cons u us ih =>
    simp only [sumAggrLoop, TimeM.time_bind, TimeSpaceCost.add_time, TimeSpaceCost.time_step, ih,
      List.length_cons]
    omega

private theorem peakSpace_sumAggrLoop (dis : Fin b → ℝ) (l : List (Fin b)) (acc : ℝ) :
    (sumAggrLoop dis l acc).time.peakSpace ≤ 1 := by
  induction l generalizing acc with
  | nil => simp [sumAggrLoop]
  | cons u us ih =>
    simp only [sumAggrLoop, TimeM.time_bind, TimeSpaceCost.add_peakSpace,
      TimeSpaceCost.peakSpace_step, max_le_iff]
    exact ⟨le_rfl, ih _⟩

/-- Compute `Aggr_Dis = ∑_{u ∈ U} DIS(u)` (Algorithm 1, line 194) in `b + 1` steps. -/
noncomputable def computeAggrDistM (dis : Fin b → ℝ) : TimeM TimeSpaceCost ℝ :=
  sumAggrLoop dis (List.finRange b) 0

theorem ret_computeAggrDistM (dis : Fin b → ℝ) :
    (computeAggrDistM dis).ret = ∑ u : Fin b, dis u := by
  unfold computeAggrDistM
  rw [ret_sumAggrLoop, zero_add, ← Fin.sum_univ_def]

theorem time_computeAggrDistM (dis : Fin b → ℝ) :
    (computeAggrDistM dis).time.time = b + 1 := by
  unfold computeAggrDistM
  rw [time_sumAggrLoop, List.length_finRange]

theorem peakSpace_computeAggrDistM (dis : Fin b → ℝ) :
    (computeAggrDistM dis).time.peakSpace ≤ 1 :=
  peakSpace_sumAggrLoop _ _ _

private noncomputable def scanPairsLoop (D : ℝ) (dis : Fin b → ℝ) :
    List (Fin b × Fin b) → ℕ → ℝ → TimeM TimeSpaceCost (ℕ × ℝ)
  | [], count, maxVal => pure (count, maxVal)
  | (i, j) :: ps, count, maxVal => by
    classical
    exact do
      TimeSpaceCost.step 4 3
      let diff := |dis i - dis j|
      let count' := if diff ≤ D then count + 1 else count
      let maxVal' := if diff > maxVal then diff else maxVal
      scanPairsLoop D dis ps count' maxVal'

private theorem ret_fst_scanPairsLoop (D : ℝ) (dis : Fin b → ℝ)
    (ps : List (Fin b × Fin b)) (count : ℕ) (maxVal : ℝ) :
    (scanPairsLoop D dis ps count maxVal).ret.1 =
      count + (ps.filter fun p ↦ decide (|dis p.1 - dis p.2| ≤ D)).length := by
  classical
  induction ps generalizing count maxVal with
  | nil => simp [scanPairsLoop]
  | cons p ps ih =>
    rcases p with ⟨i, j⟩
    simp only [scanPairsLoop, TimeM.ret_bind, ih, List.filter_cons]
    by_cases h : |dis i - dis j| ≤ D
    · simp only [h, ↓reduceIte, decide_true, List.length_cons]
      omega
    · simp only [h, ↓reduceIte, decide_false, Bool.false_eq_true]

private theorem ret_snd_scanPairsLoop (D : ℝ) (dis : Fin b → ℝ)
    (ps : List (Fin b × Fin b)) (count : ℕ) (maxVal : ℝ) :
    (scanPairsLoop D dis ps count maxVal).ret.2 =
      ps.foldl (fun acc p ↦ max acc |dis p.1 - dis p.2|) maxVal := by
  classical
  induction ps generalizing count maxVal with
  | nil => simp [scanPairsLoop]
  | cons p ps ih =>
    rcases p with ⟨i, j⟩
    simp only [scanPairsLoop, TimeM.ret_bind, ih, List.foldl_cons]
    congr 1
    by_cases h : |dis i - dis j| > maxVal
    · simp only [h, ↓reduceIte, max_eq_right (le_of_lt h)]
    · simp only [h, ↓reduceIte, max_eq_left (not_lt.mp h)]

private theorem time_scanPairsLoop (D : ℝ) (dis : Fin b → ℝ)
    (ps : List (Fin b × Fin b)) (count : ℕ) (maxVal : ℝ) :
    (scanPairsLoop D dis ps count maxVal).time.time = 4 * ps.length := by
  classical
  induction ps generalizing count maxVal with
  | nil => simp [scanPairsLoop]
  | cons p ps ih =>
    rcases p with ⟨i, j⟩
    simp only [scanPairsLoop, TimeM.time_bind, TimeSpaceCost.add_time, TimeSpaceCost.time_step, ih,
      List.length_cons]
    omega

private theorem peakSpace_scanPairsLoop (D : ℝ) (dis : Fin b → ℝ)
    (ps : List (Fin b × Fin b)) (count : ℕ) (maxVal : ℝ) :
    (scanPairsLoop D dis ps count maxVal).time.peakSpace ≤ 3 := by
  classical
  induction ps generalizing count maxVal with
  | nil => simp [scanPairsLoop]
  | cons p ps ih =>
    rcases p with ⟨i, j⟩
    simp only [scanPairsLoop, TimeM.time_bind, TimeSpaceCost.add_peakSpace,
      TimeSpaceCost.peakSpace_step, max_le_iff]
    exact ⟨le_rfl, ih _ _⟩

/-- Scan all `C(b, 2)` unordered pairs `{u_i, u_j}` (Algorithm 1, lines 196–204), maintaining
`Count` (initialized to `0`) and `max` (initialized to `-1`). -/
noncomputable def scanPairsM (D : ℝ) (dis : Fin b → ℝ) : TimeM TimeSpaceCost (ℕ × ℝ) := do
  TimeSpaceCost.step 2 2
  scanPairsLoop D dis (unorderedPairs b) 0 (-1)

private theorem toFinset_nonempty_of_ne_nil {α : Type*} [DecidableEq α] {l : List α}
    (hne : l ≠ []) : l.toFinset.Nonempty :=
  ⟨l.head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩

private theorem foldl_max_eq_sup' {α : Type*} [DecidableEq α] (f : α → ℝ) (l : List α) (init : ℝ)
    (hne : l ≠ []) (hinit : ∀ x ∈ l, init ≤ f x) :
    l.foldl (fun acc x ↦ max acc (f x)) init =
      l.toFinset.sup' (toFinset_nonempty_of_ne_nil hne) f := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a as =>
    have hma : max init (f a) = f a := max_eq_right (hinit a (List.mem_cons_self ..))
    simp only [List.foldl_cons, hma]
    apply le_antisymm
    · have hstep : ∀ (ys : List α) (z : ℝ),
          z ≤ (a :: as).toFinset.sup' (toFinset_nonempty_of_ne_nil hne) f →
          (∀ y ∈ ys, y ∈ a :: as) →
          ys.foldl (fun acc x ↦ max acc (f x)) z ≤
            (a :: as).toFinset.sup' (toFinset_nonempty_of_ne_nil hne) f := by
        intro ys
        induction ys with
        | nil => intro z hz _; exact hz
        | cons y ys' ihy =>
          intro z hz hsub
          refine ihy (max z (f y)) (max_le hz ?_) fun w hw ↦ hsub w (List.mem_cons_of_mem y hw)
          exact Finset.le_sup' f (List.mem_toFinset.mpr (hsub y (List.mem_cons_self ..)))
      exact hstep as (f a)
        (Finset.le_sup' f (List.mem_toFinset.mpr (List.mem_cons_self ..)))
        (fun y hy ↦ List.mem_cons_of_mem a hy)
    · refine Finset.sup'_le _ _ fun x hx ↦ ?_
      have hx' : x ∈ a :: as := List.mem_toFinset.mp hx
      have hge_init : ∀ (ys : List α) (z : ℝ),
          z ≤ ys.foldl (fun acc y ↦ max acc (f y)) z := by
        intro ys
        induction ys with
        | nil => intro z; exact le_rfl
        | cons y ys' ihy =>
          intro z
          exact (le_max_left z (f y)).trans (ihy (max z (f y)))
      have hge_mem : ∀ (ys : List α) (z : ℝ), x ∈ ys →
          f x ≤ ys.foldl (fun acc y ↦ max acc (f y)) z := by
        intro ys
        induction ys with
        | nil => intro _ h; cases h
        | cons y ys' ihy =>
          intro z hxy
          rcases List.mem_cons.mp hxy with rfl | hmem
          · exact (le_max_right z (f x)).trans (hge_init ys' (max z (f x)))
          · exact ihy (max z (f y)) hmem
      rcases List.mem_cons.mp hx' with rfl | hmem
      · exact hge_init as (f x)
      · exact hge_mem as (f a) hmem

/-- `Count == C(b, 2)` holds iff every pair of group members satisfies `|D_i - D_j| ≤ D`
(assuming `0 ≤ D`, `main.tex:206, 236`). -/
theorem scanPairsM_count_eq_choose_iff (I : EnvyFreeGTPInstance V k b) (hk : 0 < k)
    (ρ : Fin k → V) :
    (scanPairsM I.threshold (I.individualDist hk ρ)).ret.1 = b.choose 2 ↔
      I.IsEnvyFree hk ρ := by
  classical
  unfold scanPairsM
  simp only [TimeM.ret_bind, ret_fst_scanPairsLoop, Nat.zero_add]
  rw [← length_unorderedPairs b, List.length_filter_eq_length_iff, I.isEnvyFree_iff]
  constructor
  · intro hall u₁ u₂
    rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
    · exact of_decide_eq_true (hall (u₁, u₂) (mem_unorderedPairs.mpr hlt))
    · rw [sub_self, abs_zero]
      exact I.threshold_nonneg
    · rw [abs_sub_comm]
      exact of_decide_eq_true (hall (u₂, u₁) (mem_unorderedPairs.mpr hgt))
  · intro hef p hp
    exact decide_eq_true (hef p.1 p.2)

/-- When `2 ≤ b`, the `max` variable produced by `scanPairsM` equals `d^ρ_max`
(`main.tex:167, 196-205`). -/
theorem scanPairsM_maxDiff_eq (I : GTPInstance V k b) (hk : 0 < k) (ρ : Fin k → V) (D : ℝ)
    (hb : 2 ≤ b) :
    (scanPairsM D (I.individualDist hk ρ)).ret.2 = I.maxEnvyDiff hk ρ := by
  unfold scanPairsM
  simp only [TimeM.ret_bind, ret_snd_scanPairsLoop]
  have hne : unorderedPairs b ≠ [] := by
    intro h
    have hmem : ((⟨0, by omega⟩ : Fin b), (⟨1, by omega⟩ : Fin b)) ∈ unorderedPairs b :=
      mem_unorderedPairs.mpr (by simp)
    rw [h] at hmem
    cases hmem
  rw [foldl_max_eq_sup' (fun p : Fin b × Fin b ↦ |I.individualDist hk ρ p.1 -
      I.individualDist hk ρ p.2|) (unorderedPairs b) (-1) hne
    (fun p _ ↦ by linarith [abs_nonneg (I.individualDist hk ρ p.1 - I.individualDist hk ρ p.2)])]
  rw [I.maxEnvyDiff_eq_sup'_lt hk ρ hb]
  have hset : (unorderedPairs b).toFinset =
      Finset.univ.filter fun p : Fin b × Fin b ↦ p.1 < p.2 := by
    ext p
    simp only [List.mem_toFinset, mem_unorderedPairs, Finset.mem_filter, Finset.mem_univ, true_and]
  congr 1

theorem time_scanPairsM (D : ℝ) (dis : Fin b → ℝ) :
    (scanPairsM D dis).time.time = 2 + 4 * b.choose 2 := by
  unfold scanPairsM
  simp only [TimeM.time_bind, TimeSpaceCost.add_time, TimeSpaceCost.time_step, time_scanPairsLoop,
    length_unorderedPairs]

theorem peakSpace_scanPairsM (D : ℝ) (dis : Fin b → ℝ) :
    (scanPairsM D dis).time.peakSpace ≤ 3 := by
  unfold scanPairsM
  simp only [TimeM.time_bind, TimeSpaceCost.add_peakSpace, TimeSpaceCost.peakSpace_step,
    max_le_iff]
  exact ⟨by omega, peakSpace_scanPairsLoop _ _ _ _ _⟩

/-- Construct one row of `Route_Matrix` for a POI combination `ρ` (Algorithm 1, lines 189–208). -/
noncomputable def buildRouteRowM (I : EnvyFreeGTPInstance V k b) (hk : 0 < k) (ρ : Fin k → V) :
    TimeM TimeSpaceCost (RouteRow V k) :=
  TimeSpaceCost.bindU (computeIndividualDistsM I.toGTPInstance hk ρ) fun dis ↦
    TimeSpaceCost.withSpace b <|
      TimeSpaceCost.bindU (computeAggrDistM dis) fun aggr ↦
        TimeSpaceCost.bindU (scanPairsM I.threshold dis) fun p ↦
          TimeSpaceCost.bindU (TimeSpaceCost.step (k + 4) (k + 3)) fun _ ↦
            pure ⟨ρ, aggr, p.2, decide (p.1 = b.choose 2)⟩

theorem ret_buildRouteRowM_pois (I : EnvyFreeGTPInstance V k b) (hk : 0 < k) (ρ : Fin k → V) :
    (buildRouteRowM I hk ρ).ret.pois = ρ := by
  unfold buildRouteRowM
  simp only [TimeSpaceCost.ret_bindU, TimeSpaceCost.ret_withSpace, TimeM.ret_pure]

theorem ret_buildRouteRowM_aggrDist (I : EnvyFreeGTPInstance V k b) (hk : 0 < k) (ρ : Fin k → V) :
    (buildRouteRowM I hk ρ).ret.aggrDist = I.aggregatedDist hk ρ := by
  unfold buildRouteRowM
  simp only [TimeSpaceCost.ret_bindU, TimeSpaceCost.ret_withSpace, TimeM.ret_pure,
    ret_computeIndividualDistsM, ret_computeAggrDistM]
  exact (I.aggregatedDist_eq_sum_individualDist hk ρ).symm

theorem ret_buildRouteRowM_isFeasible (I : EnvyFreeGTPInstance V k b) (hk : 0 < k)
    (ρ : Fin k → V) :
    (buildRouteRowM I hk ρ).ret.isFeasible = true ↔ I.IsEnvyFree hk ρ := by
  unfold buildRouteRowM
  simp only [TimeSpaceCost.ret_bindU, TimeSpaceCost.ret_withSpace, TimeM.ret_pure,
    ret_computeIndividualDistsM, decide_eq_true_eq]
  exact scanPairsM_count_eq_choose_iff I hk ρ

theorem ret_buildRouteRowM_maxDiff (I : EnvyFreeGTPInstance V k b) (hk : 0 < k) (ρ : Fin k → V)
    (hb : 2 ≤ b) :
    (buildRouteRowM I hk ρ).ret.maxDiff = I.maxEnvyDiff hk ρ := by
  unfold buildRouteRowM
  simp only [TimeSpaceCost.ret_bindU, TimeSpaceCost.ret_withSpace, TimeM.ret_pure,
    ret_computeIndividualDistsM]
  exact scanPairsM_maxDiff_eq I.toGTPInstance hk ρ I.threshold hb

theorem time_buildRouteRowM (I : EnvyFreeGTPInstance V k b) (hk : 0 < k) (ρ : Fin k → V) :
    (buildRouteRowM I hk ρ).time.time =
      2 * (k - 1) + 1 + 4 * b + (b + 1 + (2 + 4 * b.choose 2 + (k + 4))) := by
  unfold buildRouteRowM
  simp only [TimeSpaceCost.time_bindU, TimeSpaceCost.time_withSpace,
    time_computeIndividualDistsM, time_computeAggrDistM, time_scanPairsM, TimeSpaceCost.time_step,
    TimeM.time_pure, TimeSpaceCost.zero_time, Nat.add_zero]

theorem time_buildRouteRowM_le (I : EnvyFreeGTPInstance V k b) (hk : 0 < k) (ρ : Fin k → V) :
    (buildRouteRowM I hk ρ).time.time ≤ 3 * k + 5 * b + 2 * b ^ 2 + 8 := by
  rw [time_buildRouteRowM]
  have hchoose : 2 * b.choose 2 ≤ b ^ 2 := by
    rw [Nat.choose_two_right, sq]
    calc 2 * (b * (b - 1) / 2) ≤ b * (b - 1) := Nat.mul_div_le _ 2
      _ ≤ b * b := Nat.mul_le_mul_left b (Nat.sub_le b 1)
  omega

theorem peakSpace_buildRouteRowM_le (I : EnvyFreeGTPInstance V k b) (hk : 0 < k) (ρ : Fin k → V) :
    (buildRouteRowM I hk ρ).time.peakSpace ≤ b + k + 3 := by
  unfold buildRouteRowM
  simp only [TimeSpaceCost.peakSpace_bindU, TimeSpaceCost.peakSpace_withSpace,
    TimeSpaceCost.peakSpace_step, TimeM.time_pure, TimeSpaceCost.zero_peakSpace, max_le_iff]
  refine ⟨(peakSpace_computeIndividualDistsM _ _ _).trans (by omega), ?_⟩
  have h1 := peakSpace_computeAggrDistM (computeIndividualDistsM I.toGTPInstance hk ρ).ret
  have h2 := peakSpace_scanPairsM I.threshold (computeIndividualDistsM I.toGTPInstance hk ρ).ret
  omega

private noncomputable def buildRouteMatrixLoop (I : EnvyFreeGTPInstance V k b) (hk : 0 < k) :
    List (Fin k → V) → TimeM TimeSpaceCost (List (RouteRow V k))
  | [] => pure []
  | ρ :: ρs => do
    let r ← buildRouteRowM I hk ρ
    let rs ← buildRouteMatrixLoop I hk ρs
    pure (r :: rs)

private theorem ret_buildRouteMatrixLoop (I : EnvyFreeGTPInstance V k b) (hk : 0 < k)
    (combos : List (Fin k → V)) :
    (buildRouteMatrixLoop I hk combos).ret =
      combos.map fun ρ ↦ (buildRouteRowM I hk ρ).ret := by
  induction combos with
  | nil => simp [buildRouteMatrixLoop]
  | cons ρ ρs ih =>
    simp only [buildRouteMatrixLoop, TimeM.ret_bind, TimeM.ret_pure, ih, List.map_cons]

private theorem time_buildRouteMatrixLoop_le (I : EnvyFreeGTPInstance V k b) (hk : 0 < k)
    (combos : List (Fin k → V)) :
    (buildRouteMatrixLoop I hk combos).time.time ≤
      combos.length * (3 * k + 5 * b + 2 * b ^ 2 + 8) := by
  induction combos with
  | nil => simp [buildRouteMatrixLoop]
  | cons ρ ρs ih =>
    simp only [buildRouteMatrixLoop, TimeM.time_bind, TimeSpaceCost.add_time, TimeM.time_pure,
      TimeSpaceCost.zero_time, Nat.add_zero, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hrow := time_buildRouteRowM_le I hk ρ
    omega

private theorem peakSpace_buildRouteMatrixLoop_le (I : EnvyFreeGTPInstance V k b) (hk : 0 < k)
    (combos : List (Fin k → V)) :
    (buildRouteMatrixLoop I hk combos).time.peakSpace ≤ b + k + 3 := by
  induction combos with
  | nil => simp [buildRouteMatrixLoop]
  | cons ρ ρs ih =>
    simp only [buildRouteMatrixLoop, TimeM.time_bind, TimeSpaceCost.add_peakSpace, TimeM.time_pure,
      TimeSpaceCost.zero_peakSpace, Nat.max_zero, max_le_iff]
    exact ⟨peakSpace_buildRouteRowM_le I hk ρ, ih⟩

/-- Allocate `Route_Matrix` of size `|combos| × (k + 3)` and populate every row
(Algorithm 1, lines 183–212). -/
noncomputable def buildRouteMatrixM (I : EnvyFreeGTPInstance V k b) (hk : 0 < k)
    (combos : List (Fin k → V)) : TimeM TimeSpaceCost (List (RouteRow V k)) :=
  TimeSpaceCost.bindU
    (TimeSpaceCost.step ((k + 3) * combos.length + 1) ((k + 3) * combos.length)) fun _ ↦
    TimeSpaceCost.withSpace ((k + 3) * combos.length) (buildRouteMatrixLoop I hk combos)

/-- Scan `Route_Matrix` for a feasible row (`isFeasible == true`), stopping immediately upon the
first hit (Algorithm 1, lines 213–219). -/
noncomputable def scanFeasibleFlagM : List (RouteRow V k) → TimeM TimeSpaceCost Bool
  | [] => do
    TimeSpaceCost.step 1 1
    pure false
  | r :: rs => do
    TimeSpaceCost.step 1 1
    if r.isFeasible then pure true else scanFeasibleFlagM rs

theorem ret_scanFeasibleFlagM (rows : List (RouteRow V k)) :
    (scanFeasibleFlagM rows).ret = rows.any (·.isFeasible) := by
  induction rows with
  | nil => simp [scanFeasibleFlagM]
  | cons r rs ih =>
    simp only [scanFeasibleFlagM, TimeM.ret_bind, List.any_cons]
    cases hr : r.isFeasible <;> simp [ih]

theorem time_scanFeasibleFlagM_le (rows : List (RouteRow V k)) :
    (scanFeasibleFlagM rows).time.time ≤ rows.length + 1 := by
  induction rows with
  | nil => simp [scanFeasibleFlagM]
  | cons r rs ih =>
    simp only [scanFeasibleFlagM, TimeM.time_bind, TimeSpaceCost.add_time, TimeSpaceCost.time_step,
      List.length_cons]
    cases hr : r.isFeasible
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [↓reduceIte, TimeM.time_pure, TimeSpaceCost.zero_time]
      omega

theorem peakSpace_scanFeasibleFlagM_le (rows : List (RouteRow V k)) :
    (scanFeasibleFlagM rows).time.peakSpace ≤ 1 := by
  induction rows with
  | nil => simp [scanFeasibleFlagM]
  | cons r rs ih =>
    simp only [scanFeasibleFlagM, TimeM.time_bind, TimeSpaceCost.add_peakSpace,
      TimeSpaceCost.peakSpace_step, max_le_iff]
    refine ⟨le_rfl, ?_⟩
    cases r.isFeasible <;> simp [ih]

private noncomputable def updateBestRow (r : RouteRow V k) (best : Option (RouteRow V k)) :
    Option (RouteRow V k) := by
  classical
  exact if r.isFeasible then
    match best with
    | none => some r
    | some b0 => if r.aggrDist < b0.aggrDist then some r else some b0
  else best

private noncomputable def findMinAggrLoop :
    List (RouteRow V k) → Option (RouteRow V k) → TimeM TimeSpaceCost (Option (RouteRow V k))
  | [], best =>
    TimeSpaceCost.bindU (TimeSpaceCost.step 1 (k + 4)) fun _ ↦ pure best
  | r :: rs, best =>
    TimeSpaceCost.bindU (TimeSpaceCost.step 2 (k + 4)) fun _ ↦
      findMinAggrLoop rs (updateBestRow r best)

private theorem ret_findMinAggrLoop_spec (rows : List (RouteRow V k))
    (best : Option (RouteRow V k))
    (hbest : ∀ b0, best = some b0 → b0.isFeasible = true) :
    match (findMinAggrLoop rows best).ret with
    | none => best = none ∧ ∀ r ∈ rows, r.isFeasible = false
    | some rstar =>
      rstar.isFeasible = true ∧
      (best = some rstar ∨ rstar ∈ rows) ∧
      (∀ b0, best = some b0 → rstar.aggrDist ≤ b0.aggrDist) ∧
      (∀ r ∈ rows, r.isFeasible = true → rstar.aggrDist ≤ r.aggrDist) := by
  induction rows generalizing best with
  | nil =>
    simp only [findMinAggrLoop, TimeSpaceCost.ret_bindU, TimeM.ret_pure]
    cases best with
    | none => exact ⟨rfl, fun _ h ↦ by cases h⟩
    | some b0 =>
      refine ⟨hbest b0 rfl, Or.inl rfl, fun b1 h1 ↦ ?_, fun _ h ↦ by cases h⟩
      cases h1
      exact le_rfl
  | cons r rs ih =>
    simp only [findMinAggrLoop, TimeSpaceCost.ret_bindU]
    have hbest' : ∀ b0, updateBestRow r best = some b0 → b0.isFeasible = true := by
      classical
      intro b0 hb0
      unfold updateBestRow at hb0
      by_cases hr : r.isFeasible = true
      · simp only [hr, ↓reduceIte] at hb0
        rcases best with _ | b1
        · cases hb0
          exact hr
        · dsimp only at hb0
          by_cases hlt : r.aggrDist < b1.aggrDist
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at hb0
            exact hb0 ▸ hr
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at hb0
            exact hb0 ▸ hbest b1 rfl
      · simp only [hr] at hb0
        exact hbest b0 hb0
    have hih := ih (updateBestRow r best) hbest'
    cases hret : (findMinAggrLoop rs (updateBestRow r best)).ret with
    | none =>
      classical
      rw [hret] at hih
      obtain ⟨hb'none, hrs⟩ := hih
      have hr_false : r.isFeasible = false := by
        by_contra hne
        have hr : r.isFeasible = true := Bool.eq_true_of_not_eq_false hne
        unfold updateBestRow at hb'none
        simp only [hr, ↓reduceIte] at hb'none
        rcases best with _ | b1
        · cases hb'none
        · dsimp only at hb'none
          split_ifs at hb'none
      have hb_none : best = none := by
        unfold updateBestRow at hb'none
        simpa [hr_false] using hb'none
      refine ⟨hb_none, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hr_false
      · exact hrs x hmem
    | some rstar =>
      classical
      rw [hret] at hih
      obtain ⟨hfeas, hmem, hle_best', hle_rs⟩ := hih
      refine ⟨hfeas, ?_, ?_, ?_⟩
      · rcases hmem with heq | hmem_rs
        · unfold updateBestRow at heq
          by_cases hr : r.isFeasible = true
          · simp only [hr, ↓reduceIte] at heq
            rcases best with _ | b1
            · cases heq
              exact Or.inr (List.mem_cons_self ..)
            · dsimp only at heq
              by_cases hlt : r.aggrDist < b1.aggrDist
              · simp only [hlt, ↓reduceIte, Option.some.injEq] at heq
                exact Or.inr (heq ▸ List.mem_cons_self ..)
              · simp only [hlt, ↓reduceIte, Option.some.injEq] at heq
                exact Or.inl (heq ▸ rfl)
          · simp only [hr] at heq
            exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem r hmem_rs)
      · intro b0 hb0
        unfold updateBestRow at hle_best'
        by_cases hr : r.isFeasible = true
        · simp only [hr, ↓reduceIte, hb0] at hle_best'
          by_cases hlt : r.aggrDist < b0.aggrDist
          · simp only [hlt, ↓reduceIte] at hle_best'
            exact (hle_best' r rfl).trans hlt.le
          · simp only [hlt, ↓reduceIte] at hle_best'
            exact hle_best' b0 rfl
        · simp only [hr] at hle_best'
          exact hle_best' b0 hb0
      · intro x hx hxf
        rcases List.mem_cons.mp hx with rfl | hmem_rs
        · unfold updateBestRow at hle_best'
          simp only [hxf, ↓reduceIte] at hle_best'
          rcases best with _ | b1
          · exact hle_best' x rfl
          · by_cases hlt : x.aggrDist < b1.aggrDist
            · simp only [hlt, ↓reduceIte] at hle_best'
              exact hle_best' x rfl
            · simp only [hlt, ↓reduceIte] at hle_best'
              exact (hle_best' b1 rfl).trans (not_lt.mp hlt)
        · exact hle_rs x hmem_rs hxf

private theorem time_findMinAggrLoop (rows : List (RouteRow V k))
    (best : Option (RouteRow V k)) :
    (findMinAggrLoop rows best).time.time = 2 * rows.length + 1 := by
  induction rows generalizing best with
  | nil => simp [findMinAggrLoop]
  | cons r rs ih =>
    simp only [findMinAggrLoop, TimeSpaceCost.time_bindU, TimeSpaceCost.time_step,
      ih, List.length_cons]
    omega

private theorem peakSpace_findMinAggrLoop (rows : List (RouteRow V k))
    (best : Option (RouteRow V k)) :
    (findMinAggrLoop rows best).time.peakSpace ≤ k + 4 := by
  induction rows generalizing best with
  | nil => simp [findMinAggrLoop]
  | cons r rs ih =>
    simp only [findMinAggrLoop, TimeSpaceCost.peakSpace_bindU,
      TimeSpaceCost.peakSpace_step, max_le_iff]
    exact ⟨le_rfl, ih _⟩

/-- Scan the `(k + 1)`-th column of feasible rows of `Route_Matrix` to return a feasible row
minimizing `aggrDist` (Algorithm 1, line 221). -/
noncomputable def findMinAggrFeasibleM (rows : List (RouteRow V k)) :
    TimeM TimeSpaceCost (Option (RouteRow V k)) :=
  findMinAggrLoop rows none

private noncomputable def findMinMaxDiffLoop :
    List (RouteRow V k) → ℝ → TimeM TimeSpaceCost ℝ
  | [], curMin => do
    TimeSpaceCost.step 1 2
    pure curMin
  | r :: rs, curMin => by
    classical
    exact do
      TimeSpaceCost.step 2 2
      let curMin' := if r.maxDiff < curMin then r.maxDiff else curMin
      findMinMaxDiffLoop rs curMin'

private theorem ret_findMinMaxDiffLoop (rows : List (RouteRow V k)) (curMin : ℝ) :
    (findMinMaxDiffLoop rows curMin).ret =
      rows.foldl (fun acc r ↦ min acc r.maxDiff) curMin := by
  classical
  induction rows generalizing curMin with
  | nil => simp [findMinMaxDiffLoop]
  | cons r rs ih =>
    simp only [findMinMaxDiffLoop, TimeM.ret_bind, ih, List.foldl_cons]
    congr 1
    by_cases h : r.maxDiff < curMin
    · simp only [h, ↓reduceIte, min_eq_right h.le]
    · simp only [h, ↓reduceIte, min_eq_left (not_lt.mp h)]

private theorem time_findMinMaxDiffLoop (rows : List (RouteRow V k)) (curMin : ℝ) :
    (findMinMaxDiffLoop rows curMin).time.time = 2 * rows.length + 1 := by
  classical
  induction rows generalizing curMin with
  | nil => simp [findMinMaxDiffLoop]
  | cons r rs ih =>
    simp only [findMinMaxDiffLoop, TimeM.time_bind, TimeSpaceCost.add_time, TimeSpaceCost.time_step,
      ih, List.length_cons]
    omega

private theorem peakSpace_findMinMaxDiffLoop (rows : List (RouteRow V k)) (curMin : ℝ) :
    (findMinMaxDiffLoop rows curMin).time.peakSpace ≤ 2 := by
  classical
  induction rows generalizing curMin with
  | nil => simp [findMinMaxDiffLoop]
  | cons r rs ih =>
    simp only [findMinMaxDiffLoop, TimeM.time_bind, TimeSpaceCost.add_peakSpace,
      TimeSpaceCost.peakSpace_step, max_le_iff]
    exact ⟨le_rfl, ih _⟩

private theorem foldl_min_eq_inf' {α : Type*} [DecidableEq α] (f : α → ℝ) (a : α) (as : List α) :
    as.foldl (fun acc x ↦ min acc (f x)) (f a) =
      (a :: as).toFinset.inf' (toFinset_nonempty_of_ne_nil (List.cons_ne_nil a as)) f := by
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun x hx ↦ ?_
    have hx' : x ∈ a :: as := List.mem_toFinset.mp hx
    have hle_init : ∀ (ys : List α) (z : ℝ),
        ys.foldl (fun acc y ↦ min acc (f y)) z ≤ z := by
      intro ys
      induction ys with
      | nil => intro z; exact le_rfl
      | cons y ys' ihy =>
        intro z
        exact (ihy (min z (f y))).trans (min_le_left z (f y))
    have hle_mem : ∀ (ys : List α) (z : ℝ), x ∈ ys →
        ys.foldl (fun acc y ↦ min acc (f y)) z ≤ f x := by
      intro ys
      induction ys with
      | nil => intro _ h; cases h
      | cons y ys' ihy =>
        intro z hxy
        rcases List.mem_cons.mp hxy with rfl | hmem
        · exact (hle_init ys' (min z (f x))).trans (min_le_right z (f x))
        · exact ihy (min z (f y)) hmem
    rcases List.mem_cons.mp hx' with rfl | hmem
    · exact hle_init as (f x)
    · exact hle_mem as (f a) hmem
  · have hstep : ∀ (ys : List α) (z : ℝ),
        (a :: as).toFinset.inf' (toFinset_nonempty_of_ne_nil (List.cons_ne_nil a as)) f ≤ z →
        (∀ y ∈ ys, y ∈ a :: as) →
        (a :: as).toFinset.inf' (toFinset_nonempty_of_ne_nil (List.cons_ne_nil a as)) f ≤
          ys.foldl (fun acc y ↦ min acc (f y)) z := by
      intro ys
      induction ys with
      | nil => intro z hz _; exact hz
      | cons y ys' ihy =>
        intro z hz hsub
        refine ihy (min z (f y)) (le_min hz ?_) fun w hw ↦ hsub w (List.mem_cons_of_mem y hw)
        exact Finset.inf'_le f (List.mem_toFinset.mpr (hsub y (List.mem_cons_self ..)))
    exact hstep as (f a)
      (Finset.inf'_le f (List.mem_toFinset.mpr (List.mem_cons_self ..)))
      (fun y hy ↦ List.mem_cons_of_mem a hy)

/-- Scan the `(k + 2)`-th column of `Route_Matrix` to compute `d = min_{ρ ∈ Q} d^ρ_max`
(Algorithm 1, line 225). -/
noncomputable def findMinMaxDiffM : List (RouteRow V k) → TimeM TimeSpaceCost (Option ℝ)
  | [] => pure none
  | r :: rs => do
    let d ← findMinMaxDiffLoop rs r.maxDiff
    pure (some d)

/-! ### Full Algorithm 1 (, `main.tex:179-231`) -/

/-- Algorithm 1 executed on an explicit list `combos` of POI combinations (`main.tex:179-231`). -/
noncomputable def exhaustiveSearchOn (I : EnvyFreeGTPInstance V k b) (hk : 0 < k)
    (combos : List (Fin k → V)) : TimeM TimeSpaceCost (Algo1Output V k) :=
  TimeSpaceCost.bindU (buildRouteMatrixM I hk combos) fun matrix ↦
    TimeSpaceCost.withSpace ((k + 3) * combos.length) <|
      TimeSpaceCost.bindU (scanFeasibleFlagM matrix) fun flag ↦
        if flag then
          TimeSpaceCost.bindU (findMinAggrFeasibleM matrix) fun best ↦
            match best with
            | some bestRow => pure (.optimal bestRow.pois)
            | none => pure .emptySearchSpace
        else
          TimeSpaceCost.bindU (findMinMaxDiffM matrix) fun minD ↦
            match minD with
            | some d =>
              TimeSpaceCost.bindU (TimeSpaceCost.step 1 2) fun _ ↦
                pure (.infeasible (d - I.threshold))
            | none => pure .emptySearchSpace

/-- Full Algorithm 1 (, `main.tex:179-231`) on an Envy-Free GTP Query Problem
instance `I`: enumerates all `∏ i, |V_i|` POI combinations, builds `Route_Matrix`, scans for
feasibility, and returns either an optimal feasible POI tuple or the minimum additional threshold
distance `ε = d - D`. -/
noncomputable def exhaustiveSearch (I : EnvyFreeGTPInstance V k b) (hk : 0 < k) :
    TimeM TimeSpaceCost (Algo1Output V k) :=
  exhaustiveSearchOn I hk (enumerateCategories fun i ↦ (I.categories i).toList)

private theorem combos_mem_iff (I : GTPInstance V k b) (ρ : Fin k → V) :
    ρ ∈ enumerateCategories (fun i ↦ (I.categories i).toList) ↔ ρ ∈ I.poiCombinations := by
  rw [mem_enumerateCategories, I.mem_poiCombinations]
  simp only [Finset.mem_toList]

private theorem combos_length (I : GTPInstance V k b) :
    (enumerateCategories fun i ↦ (I.categories i).toList).length = I.poiCombinations.card := by
  rw [length_enumerateCategories, I.card_poiCombinations]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact Finset.length_toList (I.categories i)

/-! ### Theorem 2 and Surrogate Problem Correctness (`Eq:3`) -/

/-- **Theorem 2 (, `main.tex:253-255`)**: Given an Envy-Free GTP Query Problem
instance whose feasible solution set is nonempty, Algorithm 1 returns `.optimal ρ*` where `ρ*` is
an optimal Envy-Free GTP solution. -/
theorem exhaustiveSearch_correct (I : EnvyFreeGTPInstance V k b) (hk : 0 < k)
    (hfeas : (I.feasibleSet hk).Nonempty) :
    ∃ ρ : Fin k → V,
      (exhaustiveSearch I hk).ret = .optimal ρ ∧ I.IsOptimalEnvyFree hk ρ := by
  set combos := enumerateCategories fun i ↦ (I.categories i).toList
  have hmem_combos : ∀ ρ, ρ ∈ combos ↔ ρ ∈ I.poiCombinations := combos_mem_iff I.toGTPInstance
  set matrix := (buildRouteMatrixM I hk combos).ret
  have hmatrix : matrix = combos.map fun ρ ↦ (buildRouteRowM I hk ρ).ret := by
    simp only [matrix, buildRouteMatrixM, TimeSpaceCost.ret_bindU, TimeSpaceCost.ret_withSpace,
      ret_buildRouteMatrixLoop]
  obtain ⟨ρ₀, hρ₀⟩ := hfeas
  obtain ⟨hρ₀Q, hρ₀ef⟩ := (I.mem_feasibleSet hk).mp hρ₀
  have hflag : (scanFeasibleFlagM matrix).ret = true := by
    rw [ret_scanFeasibleFlagM, List.any_eq_true]
    refine ⟨(buildRouteRowM I hk ρ₀).ret, ?_, (ret_buildRouteRowM_isFeasible I hk ρ₀).mpr hρ₀ef⟩
    rw [hmatrix]
    exact List.mem_map_of_mem ((hmem_combos ρ₀).mpr hρ₀Q)
  have hspec := ret_findMinAggrLoop_spec matrix none (fun _ h ↦ by cases h)
  cases hbest : (findMinAggrFeasibleM matrix).ret with
  | none =>
    unfold findMinAggrFeasibleM at hbest
    rw [hbest] at hspec
    obtain ⟨_, hnone⟩ := hspec
    have hrow_mem : (buildRouteRowM I hk ρ₀).ret ∈ matrix := by
      rw [hmatrix]
      exact List.mem_map_of_mem ((hmem_combos ρ₀).mpr hρ₀Q)
    have htrue := (ret_buildRouteRowM_isFeasible I hk ρ₀).mpr hρ₀ef
    have hfalse := hnone _ hrow_mem
    rw [htrue] at hfalse
    cases hfalse
  | some bestRow =>
    unfold findMinAggrFeasibleM at hbest
    rw [hbest] at hspec
    obtain ⟨hbf, hbm, _, hbmin⟩ := hspec
    have hbm_matrix : bestRow ∈ matrix := by
      rcases hbm with h | h
      · cases h
      · exact h
    rw [hmatrix, List.mem_map] at hbm_matrix
    obtain ⟨ρstar, hρstar_c, hrow_eq⟩ := hbm_matrix
    have hpois : bestRow.pois = ρstar := by
      rw [← hrow_eq, ret_buildRouteRowM_pois]
    have hret : (exhaustiveSearch I hk).ret = .optimal ρstar := by
      have h1 : (exhaustiveSearch I hk).ret = (exhaustiveSearchOn I hk combos).ret := rfl
      rw [h1]
      unfold exhaustiveSearchOn
      simp only [TimeSpaceCost.ret_bindU, TimeSpaceCost.ret_withSpace]
      have hmat_id : (buildRouteMatrixM I hk combos).ret = matrix := rfl
      rw [hmat_id, hflag]
      simp only [↓reduceIte, TimeSpaceCost.ret_bindU]
      unfold findMinAggrFeasibleM
      rw [hbest]
      dsimp only
      rw [TimeM.ret_pure, hpois]
    refine ⟨ρstar, hret, (I.isOptimalEnvyFree_iff hk ρstar).mpr ⟨?_, ?_⟩⟩
    · rw [I.mem_feasibleSet hk]
      refine ⟨(hmem_combos ρstar).mp hρstar_c, ?_⟩
      rw [← ret_buildRouteRowM_isFeasible I hk ρstar, hrow_eq]
      exact hbf
    · intro ρ' hρ'
      obtain ⟨hρ'Q, hρ'ef⟩ := (I.mem_feasibleSet hk).mp hρ'
      have hrow'_mem : (buildRouteRowM I hk ρ').ret ∈ matrix := by
        rw [hmatrix]
        exact List.mem_map_of_mem ((hmem_combos ρ').mpr hρ'Q)
      have hrow'_feas : (buildRouteRowM I hk ρ').ret.isFeasible = true :=
        (ret_buildRouteRowM_isFeasible I hk ρ').mpr hρ'ef
      have hle := hbmin _ hrow'_mem hrow'_feas
      rw [← hrow_eq, ret_buildRouteRowM_aggrDist, ret_buildRouteRowM_aggrDist] at hle
      exact hle

/-- **Surrogate Minimum Additional Distance Correctness (`Eq:3`, `main.tex:224-228, 239-245`)**:
When the feasible solution set is empty and every category is nonempty (`Q ≠ ∅`), Algorithm 1
returns `.infeasible ε` with `ε = I.minAdditionalDist hk hne > 0`: adding `ε` to `D` makes the
feasible solution set nonempty (hence an optimal solution exists), and no strictly smaller
addition `ε' < ε` yields any feasible solution. -/
theorem exhaustiveSearch_infeasible_minAdditionalDist (I : EnvyFreeGTPInstance V k b) (hk : 0 < k)
    (hne : I.poiCombinations.Nonempty) (hempty : I.feasibleSet hk = ∅) :
    (exhaustiveSearch I hk).ret = .infeasible (I.minAdditionalDist hk hne) ∧
    0 < I.minAdditionalDist hk hne ∧
    (∃ hDε : 0 ≤ I.threshold + I.minAdditionalDist hk hne,
      ((I.withThreshold (I.threshold + I.minAdditionalDist hk hne) hDε).feasibleSet hk).Nonempty) ∧
    (∀ δ : ℝ, (hδ : 0 ≤ I.threshold + δ) → δ < I.minAdditionalDist hk hne →
      (I.withThreshold (I.threshold + δ) hδ).feasibleSet hk = ∅) := by
  have hb : 2 ≤ b := I.two_le_of_feasibleSet_eq_empty hk hne hempty
  have hε_pos : 0 < I.minAdditionalDist hk hne :=
    I.minAdditionalDist_pos_of_feasibleSet_eq_empty hk hne hempty
  set combos := enumerateCategories fun i ↦ (I.categories i).toList
  have hmem_combos : ∀ ρ, ρ ∈ combos ↔ ρ ∈ I.poiCombinations := combos_mem_iff I.toGTPInstance
  set matrix := (buildRouteMatrixM I hk combos).ret
  have hmatrix : matrix = combos.map fun ρ ↦ (buildRouteRowM I hk ρ).ret := by
    simp only [matrix, buildRouteMatrixM, TimeSpaceCost.ret_bindU, TimeSpaceCost.ret_withSpace,
      ret_buildRouteMatrixLoop]
  have hflag : (scanFeasibleFlagM matrix).ret = false := by
    rw [ret_scanFeasibleFlagM]
    cases h : matrix.any (·.isFeasible) with
    | false => rfl
    | true =>
      exfalso
      rw [List.any_eq_true] at h
      obtain ⟨r, hr_mem, hr_feas⟩ := h
      rw [hmatrix, List.mem_map] at hr_mem
      obtain ⟨ρ, hρ_c, rfl⟩ := hr_mem
      have hρ_in : ρ ∈ I.feasibleSet hk :=
        (I.mem_feasibleSet hk).mpr
          ⟨(hmem_combos ρ).mp hρ_c, (ret_buildRouteRowM_isFeasible I hk ρ).mp hr_feas⟩
      rw [hempty] at hρ_in
      exact Finset.notMem_empty _ hρ_in
  have hcombos_ne : combos ≠ [] := by
    intro hnil
    obtain ⟨ρ, hρ⟩ := hne
    have hmem := (hmem_combos ρ).mpr hρ
    rw [hnil] at hmem
    cases hmem
  cases hcs : combos with
  | nil => exact absurd hcs hcombos_ne
  | cons ρ₀ ρs =>
    have hmat_cons : matrix = (buildRouteRowM I hk ρ₀).ret ::
        ρs.map fun ρ ↦ (buildRouteRowM I hk ρ).ret := by
      rw [hmatrix, hcs, List.map_cons]
    have hd : (findMinMaxDiffM matrix).ret = some (I.minMaxEnvyDiff hk hne) := by
      classical
      rw [hmat_cons]
      simp only [findMinMaxDiffM, TimeM.ret_bind, TimeM.ret_pure, ret_findMinMaxDiffLoop]
      congr 1
      rw [foldl_min_eq_inf' (fun r : RouteRow V k ↦ r.maxDiff)]
      have htoFinset : ((buildRouteRowM I hk ρ₀).ret ::
          ρs.map fun ρ ↦ (buildRouteRowM I hk ρ).ret).toFinset =
          I.poiCombinations.image (fun ρ ↦ (buildRouteRowM I hk ρ).ret) := by
        ext r
        simp only [List.mem_toFinset, Finset.mem_image]
        rw [← hmat_cons, hmatrix, List.mem_map]
        exact ⟨fun ⟨ρ, hρ, hr⟩ ↦ ⟨ρ, (hmem_combos ρ).mp hρ, hr⟩,
          fun ⟨ρ, hρ, hr⟩ ↦ ⟨ρ, (hmem_combos ρ).mpr hρ, hr⟩⟩
      have hinf_eq :
          ((buildRouteRowM I hk ρ₀).ret ::
            ρs.map fun ρ ↦ (buildRouteRowM I hk ρ).ret).toFinset.inf'
              (toFinset_nonempty_of_ne_nil (List.cons_ne_nil _ _))
              (fun r : RouteRow V k ↦ r.maxDiff) =
          (I.poiCombinations.image (fun ρ ↦ (buildRouteRowM I hk ρ).ret)).inf'
            (hne.image _) (fun r : RouteRow V k ↦ r.maxDiff) := by
        congr 1
      rw [hinf_eq, Finset.inf'_image, I.minMaxEnvyDiff_eq hk hne]
      apply le_antisymm
      · refine Finset.le_inf' _ _ fun ρ hρ ↦ ?_
        have hle := Finset.inf'_le (fun ρ ↦ (buildRouteRowM I hk ρ).ret.maxDiff) hρ
        rwa [ret_buildRouteRowM_maxDiff I hk ρ hb] at hle
      · refine Finset.le_inf' _ _ fun ρ hρ ↦ ?_
        have hle := Finset.inf'_le (I.maxEnvyDiff hk) hρ
        rwa [← ret_buildRouteRowM_maxDiff I hk ρ hb] at hle
    have hret : (exhaustiveSearch I hk).ret = .infeasible (I.minAdditionalDist hk hne) := by
      have h1 : (exhaustiveSearch I hk).ret = (exhaustiveSearchOn I hk combos).ret := rfl
      rw [h1]
      unfold exhaustiveSearchOn
      simp only [TimeSpaceCost.ret_bindU, TimeSpaceCost.ret_withSpace]
      have hmat_id : (buildRouteMatrixM I hk combos).ret = matrix := rfl
      rw [hmat_id, hflag]
      simp only [Bool.false_eq_true, ↓reduceIte, TimeSpaceCost.ret_bindU, hd, TimeM.ret_pure,
        I.minAdditionalDist_eq hk hne]
    refine ⟨hret, hε_pos, ⟨by linarith [I.threshold_nonneg, hε_pos],
      (I.withThreshold_feasibleSet_nonempty_iff hk hne
        (by linarith [I.threshold_nonneg, hε_pos])).mpr le_rfl⟩, ?_⟩
    · intro δ hδ hlt
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ρ hρ
      have hne' : ((I.withThreshold (I.threshold + δ) hδ).feasibleSet hk).Nonempty := ⟨ρ, hρ⟩
      have hge := (I.withThreshold_feasibleSet_nonempty_iff hk hne hδ).mp hne'
      linarith

/-! ### Theorem 1: Exact and Asymptotic Time and Space Complexity -/

/-- Exact non-asymptotic time bound for Algorithm 1 on any finite road network, derived via
Lemma 1's `card_poiCombinations_le_pow` (`|Q| ≤ n^k`). -/
theorem exhaustiveSearch_time_le [Fintype V] (I : EnvyFreeGTPInstance V k b) (hk : 0 < k) :
    (exhaustiveSearch I hk).time.time ≤
      (Fintype.card V) ^ k * (4 * k + 5 * b + 2 * b ^ 2 + 14) + 5 := by
  set combos := enumerateCategories fun i ↦ (I.categories i).toList
  have h1 : (exhaustiveSearch I hk).time.time = (exhaustiveSearchOn I hk combos).time.time := rfl
  rw [h1]
  have hlen : combos.length = I.poiCombinations.card := combos_length I.toGTPInstance
  have hQ_le : combos.length ≤ (Fintype.card V) ^ k := hlen ▸ I.card_poiCombinations_le_pow
  set matrix := (buildRouteMatrixM I hk combos).ret
  have hmat_len : matrix.length = combos.length := by
    simp only [matrix, buildRouteMatrixM, TimeSpaceCost.ret_bindU, TimeSpaceCost.ret_withSpace,
      ret_buildRouteMatrixLoop, List.length_map]
  unfold exhaustiveSearchOn buildRouteMatrixM
  simp only [TimeSpaceCost.time_bindU, TimeSpaceCost.time_withSpace, TimeSpaceCost.time_step]
  have hbuild := time_buildRouteMatrixLoop_le I hk combos
  have hflag := time_scanFeasibleFlagM_le matrix
  have hbranch :
      (if (scanFeasibleFlagM matrix).ret = true then
        TimeSpaceCost.bindU (findMinAggrFeasibleM matrix) fun best ↦
          match best with
          | some bestRow => pure (Algo1Output.optimal bestRow.pois)
          | none => pure Algo1Output.emptySearchSpace
      else
        TimeSpaceCost.bindU (findMinMaxDiffM matrix) fun minD ↦
          match minD with
          | some d =>
            TimeSpaceCost.bindU (TimeSpaceCost.step 1 2) fun _ ↦
              pure (Algo1Output.infeasible (d - I.threshold))
          | none => pure Algo1Output.emptySearchSpace).time.time ≤
        2 * matrix.length + 2 := by
    split_ifs
    · simp only [TimeSpaceCost.time_bindU, findMinAggrFeasibleM, time_findMinAggrLoop]
      cases (findMinAggrLoop matrix none).ret <;> simp
    · simp only [TimeSpaceCost.time_bindU]
      cases hmat : matrix with
      | nil => simp [findMinMaxDiffM]
      | cons r rs =>
        simp only [findMinMaxDiffM, TimeM.time_bind, TimeSpaceCost.add_time, TimeM.time_pure,
          TimeSpaceCost.zero_time, Nat.add_zero, time_findMinMaxDiffLoop, TimeM.ret_bind,
          TimeM.ret_pure, TimeSpaceCost.time_bindU, TimeSpaceCost.time_step, List.length_cons]
        omega
  have hstep1 : (k + 3) * combos.length + 1 +
      combos.length * (3 * k + 5 * b + 2 * b ^ 2 + 8) +
      (matrix.length + 1) + (2 * matrix.length + 2) =
      combos.length * (4 * k + 5 * b + 2 * b ^ 2 + 14) + 4 := by
    rw [hmat_len]
    ring
  have hmono : combos.length * (4 * k + 5 * b + 2 * b ^ 2 + 14) ≤
      (Fintype.card V) ^ k * (4 * k + 5 * b + 2 * b ^ 2 + 14) :=
    Nat.mul_le_mul_right _ hQ_le
  have hmat_eq :
      (TimeSpaceCost.bindU
        (TimeSpaceCost.step ((k + 3) * combos.length + 1) ((k + 3) * combos.length)) fun _ ↦
        TimeSpaceCost.withSpace ((k + 3) * combos.length) (buildRouteMatrixLoop I hk combos)).ret =
        matrix := rfl
  rw [hmat_eq]
  omega

/-- Exact non-asymptotic extra-space bound for Algorithm 1 on any finite road network, derived via
Lemma 1's `card_poiCombinations_le_pow` (`|Q| ≤ n^k`): `(k + 3) · n^k + b + k + 4` cells
(`main.tex:245`). -/
theorem exhaustiveSearch_space_le [Fintype V] (I : EnvyFreeGTPInstance V k b) (hk : 0 < k) :
    (exhaustiveSearch I hk).time.peakSpace ≤ (k + 3) * (Fintype.card V) ^ k + b + k + 4 := by
  set combos := enumerateCategories fun i ↦ (I.categories i).toList
  have h1 : (exhaustiveSearch I hk).time.peakSpace =
      (exhaustiveSearchOn I hk combos).time.peakSpace := rfl
  rw [h1]
  have hlen : combos.length = I.poiCombinations.card := combos_length I.toGTPInstance
  have hQ_le : combos.length ≤ (Fintype.card V) ^ k := hlen ▸ I.card_poiCombinations_le_pow
  set matrix := (buildRouteMatrixM I hk combos).ret
  unfold exhaustiveSearchOn buildRouteMatrixM
  simp only [TimeSpaceCost.peakSpace_bindU, TimeSpaceCost.peakSpace_withSpace,
    TimeSpaceCost.peakSpace_step, max_le_iff]
  have hmat_bound : (k + 3) * combos.length ≤ (k + 3) * (Fintype.card V) ^ k :=
    Nat.mul_le_mul_left (k + 3) hQ_le
  have hloop := peakSpace_buildRouteMatrixLoop_le I hk combos
  have hflag := peakSpace_scanFeasibleFlagM_le matrix
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  have hmat_eq :
      (TimeSpaceCost.bindU
        (TimeSpaceCost.step ((k + 3) * combos.length + 1) ((k + 3) * combos.length)) fun _ ↦
        TimeSpaceCost.withSpace ((k + 3) * combos.length) (buildRouteMatrixLoop I hk combos)).ret =
        matrix := rfl
  rw [hmat_eq]
  have hbranch :
      (if (scanFeasibleFlagM matrix).ret = true then
        TimeSpaceCost.bindU (findMinAggrFeasibleM matrix) fun best ↦
          match best with
          | some bestRow => pure (Algo1Output.optimal bestRow.pois)
          | none => pure Algo1Output.emptySearchSpace
      else
        TimeSpaceCost.bindU (findMinMaxDiffM matrix) fun minD ↦
          match minD with
          | some d =>
            TimeSpaceCost.bindU (TimeSpaceCost.step 1 2) fun _ ↦
              pure (Algo1Output.infeasible (d - I.threshold))
          | none => pure Algo1Output.emptySearchSpace).time.peakSpace ≤ k + 4 := by
    split_ifs
    · simp only [TimeSpaceCost.peakSpace_bindU, findMinAggrFeasibleM, max_le_iff]
      refine ⟨peakSpace_findMinAggrLoop matrix none, ?_⟩
      cases (findMinAggrLoop matrix none).ret <;> simp
    · simp only [TimeSpaceCost.peakSpace_bindU, max_le_iff]
      cases hmat : matrix with
      | nil => simp [findMinMaxDiffM]
      | cons r rs =>
        simp only [findMinMaxDiffM, TimeM.time_bind, TimeSpaceCost.add_peakSpace, TimeM.time_pure,
          TimeSpaceCost.zero_peakSpace, Nat.max_zero, TimeM.ret_bind, TimeM.ret_pure,
          TimeSpaceCost.peakSpace_bindU, TimeSpaceCost.peakSpace_step]
        have hmin := peakSpace_findMinMaxDiffLoop rs r.maxDiff
        omega
  have hpost : max (scanFeasibleFlagM matrix).time.peakSpace
      (if (scanFeasibleFlagM matrix).ret = true then
        TimeSpaceCost.bindU (findMinAggrFeasibleM matrix) fun best ↦
          match best with
          | some bestRow => pure (Algo1Output.optimal bestRow.pois)
          | none => pure Algo1Output.emptySearchSpace
      else
        TimeSpaceCost.bindU (findMinMaxDiffM matrix) fun minD ↦
          match minD with
          | some d =>
            TimeSpaceCost.bindU (TimeSpaceCost.step 1 2) fun _ ↦
              pure (Algo1Output.infeasible (d - I.threshold))
          | none => pure Algo1Output.emptySearchSpace).time.peakSpace ≤ k + 4 :=
    max_le (hflag.trans (by omega)) hbranch
  omega

end Subroutines

/-! ### Asymptotic `Cslib.CostIsBigO` Formulations of Theorem 1 -/

/-- A finite Envy-Free GTP query instance on `Fin numVertices` with fixed category count `k`,
providing the instance domain for asymptotic `Cslib.CostIsBigO` bounds (`main.tex:158, 248-250`). -/
structure FinEnvyFreeGTPInstance (k : ℕ) where
  /-- Number of vertices `n = |V|` in the road network. -/
  numVertices : ℕ
  /-- Number of group members `b = |U|`. -/
  groupSize : ℕ
  /-- The underlying Envy-Free GTP query instance on `Fin numVertices`. -/
  query : EnvyFreeGTPInstance (Fin numVertices) k groupSize

/-- **Theorem 1, Time Complexity (, `main.tex:248-250`)**: For any fixed constant
number of categories `k > 0` (`main.tex:158`), the total time of Algorithm 1 is `O(n^k · b^2)` in
`(n, b) → ∞`. -/
theorem exhaustiveSearch_time_isBigO {k : ℕ} (hk : 0 < k) :
    CostIsBigO Filter.atTop
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ k * (p.2 : ℝ) ^ 2)
      (fun a : FinEnvyFreeGTPInstance k ↦ (a.numVertices, a.groupSize))
      (fun a : FinEnvyFreeGTPInstance k ↦ (exhaustiveSearch a.query hk).time.time) := by
  let F : ℕ × ℕ → ℕ := fun p ↦ p.1 ^ k * (4 * k + 5 * p.2 + 2 * p.2 ^ 2 + 14) + 5
  refine CostIsBigO.of_le_nat (F := F) ?_ ?_ ?_
  · intro p q hpq
    have h1 : p.1 ^ k ≤ q.1 ^ k := Nat.pow_le_pow_left hpq.1 k
    have h2 : 4 * k + 5 * p.2 + 2 * p.2 ^ 2 + 14 ≤ 4 * k + 5 * q.2 + 2 * q.2 ^ 2 + 14 := by
      have hsq : p.2 ^ 2 ≤ q.2 ^ 2 := Nat.pow_le_pow_left hpq.2 2
      have hle2 : p.2 ≤ q.2 := hpq.2
      omega
    exact Nat.add_le_add_right (Nat.mul_le_mul h1 h2) 5
  · refine IsBigO.of_bound (4 * k + 26 : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop ((1, 1) : ℕ × ℕ)] with p hp
    have hp1 : 1 ≤ p.1 := hp.1
    have hp2 : 1 ≤ p.2 := hp.2
    have h1r : (1 : ℝ) ≤ p.1 := by exact_mod_cast hp1
    have h2r : (1 : ℝ) ≤ p.2 := by exact_mod_cast hp2
    have hpow : (1 : ℝ) ≤ (p.1 : ℝ) ^ k := one_le_pow₀ h1r
    have hsq : (p.2 : ℝ) ≤ (p.2 : ℝ) ^ 2 := by nlinarith
    have h1sq : (1 : ℝ) ≤ (p.2 : ℝ) ^ 2 := by nlinarith
    have hprod : (1 : ℝ) ≤ (p.1 : ℝ) ^ k * (p.2 : ℝ) ^ 2 := by nlinarith
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    simp only [F, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hlin : (4 * (k : ℝ) + 5 * (p.2 : ℝ) + 2 * (p.2 : ℝ) ^ 2 + 14) ≤
        (4 * (k : ℝ) + 21) * (p.2 : ℝ) ^ 2 := by nlinarith
    nlinarith
  · intro a
    simpa only [F, Fintype.card_fin] using exhaustiveSearch_time_le a.query hk

/-- **Theorem 1, Space Complexity (, `main.tex:248-250`)**: For any fixed constant
number of categories `k > 0` (`main.tex:158`), the total auxiliary space of Algorithm 1 is
`O(n^k + b)` in `(n, b) → ∞`. -/
theorem exhaustiveSearch_space_isBigO {k : ℕ} (hk : 0 < k) :
    CostIsBigO Filter.atTop
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ k + (p.2 : ℝ))
      (fun a : FinEnvyFreeGTPInstance k ↦ (a.numVertices, a.groupSize))
      (fun a : FinEnvyFreeGTPInstance k ↦ (exhaustiveSearch a.query hk).time.peakSpace) := by
  let G : ℕ × ℕ → ℕ := fun p ↦ (k + 3) * p.1 ^ k + p.2 + k + 4
  refine CostIsBigO.of_le_nat (F := G) ?_ ?_ ?_
  · intro p q hpq
    dsimp only [G]
    have h1 : p.1 ^ k ≤ q.1 ^ k := Nat.pow_le_pow_left hpq.1 k
    have h2 : p.2 ≤ q.2 := hpq.2
    have hmul : (k + 3) * p.1 ^ k ≤ (k + 3) * q.1 ^ k := Nat.mul_le_mul_left (k + 3) h1
    omega
  · refine IsBigO.of_bound (2 * k + 7 : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop ((1, 1) : ℕ × ℕ)] with p hp
    have h1r : (1 : ℝ) ≤ p.1 := by exact_mod_cast hp.1
    have h2r : (1 : ℝ) ≤ p.2 := by exact_mod_cast hp.2
    have hpow : (1 : ℝ) ≤ (p.1 : ℝ) ^ k := one_le_pow₀ h1r
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    simp only [G, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    nlinarith
  · intro a
    simpa only [G, Fintype.card_fin] using exhaustiveSearch_space_le a.query hk

end Papers.arxiv_2207_07836
