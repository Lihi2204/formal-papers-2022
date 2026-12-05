module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sait Cakmak, Siyang Gao, Enlu Zhou,
   "Contextual Ranking and Selection with Gaussian Processes", arXiv:2201.07782,
   https://arxiv.org/abs/2201.07782. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07782.Consistency

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Order.Prod.Lex.Basic

/-!
# Sampling Policies (GP-C-OCBA and IKG)

This module formalizes the sequential sampling policies (GP-C-OCBA, its uninformative-prior
specialization, and Integrated Knowledge Gradient) and trajectory measurability from Sait Cakmak,
Siyang Gao, and Enlu Zhou, *Contextual Ranking and Selection with Gaussian Processes*
(`arXiv:2201.07782v1`, Sections 5.1–5.2 and Appendix B) in Lean with standard axioms.

## Main declarations
- **Counts & fractions**: `contextCount`, `totalCount`, `empFracGlobal`, `empFracContext`,
  `incrementCount`.
- **GP-C-OCBA**: `gpCOcbaZeta`, `gpCOcbaPsi1`, `gpCOcbaPsi2`, `gpCOcbaPsi_lt_empFracGlobal_iff`,
  `gpCOcbaPsi_lt_empFracContext_iff`, `gpCOcbaPsi_lt_empFracGlobal_iff_empFracContext`,
  `gpCOcbaMinPair`, `gpCOcbaChoice`, `gpCOcbaCounts`, `uninfGpCOcbaCounts`,
  `measurable_gpCOcbaCounts`, `measurable_uninfGpCOcbaCounts`.
- **IKG**: `kgStepScale`, `kgFactor`, `kgFactor_eq_predictive_expectation`, `kgFactor_nonneg`,
  `ikgFactor`, `ikgFactor_nonneg`, `ikgChoice`, `ikgCounts`, `measurable_ikgCounts`.

## Source correspondence
- Section 5.1 and Appendix B (line 888): GP-C-OCBA and branch-equivalence.
- Section 5.2: IKG definitions, predictive expectation, and nonnegativity.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder NNReal ENNReal Topology
namespace Papers.arxiv_2201_07782
/-! ### 1. Sample Count Totals and Empirical Allocation Fractions -/

section SampleCounts
variable {K C : Type*}

/-- Total number of observations allocated to context `c` across all alternatives. -/
def contextCount [Fintype K] (N : K → C → ℕ) (c : C) : ℕ := ∑ k : K, N k c
lemma contextCount_def [Fintype K] (N : K → C → ℕ) (c : C) :
    contextCount N c = ∑ k : K, N k c := rfl
/-- Total number of observations allocated across all alternative-context pairs. -/
def totalCount [Fintype K] [Fintype C] (N : K → C → ℕ) : ℕ := ∑ k : K, ∑ c : C, N k c
lemma totalCount_def [Fintype K] [Fintype C] (N : K → C → ℕ) :
    totalCount N = ∑ k : K, ∑ c : C, N k c := rfl
/-- Empirical fraction of global samples allocated to `(k, c)`. -/
def empFracGlobal [Fintype K] [Fintype C] (N : K → C → ℕ) (k : K) (c : C) : ℝ :=
  (N k c : ℝ) / (totalCount N : ℝ)
lemma empFracGlobal_def [Fintype K] [Fintype C] (N : K → C → ℕ) (k : K) (c : C) :
    empFracGlobal N k c = (N k c : ℝ) / (totalCount N : ℝ) := rfl
/-- Empirical fraction of context-`c` samples allocated to alternative `k`. -/
def empFracContext [Fintype K] (N : K → C → ℕ) (k : K) (c : C) : ℝ :=
  (N k c : ℝ) / (contextCount N c : ℝ)
lemma empFracContext_def [Fintype K] (N : K → C → ℕ) (k : K) (c : C) :
    empFracContext N k c = (N k c : ℝ) / (contextCount N c : ℝ) := rfl
@[simp, grind =] lemma contextCount_zero [Fintype K] (c : C) :
    contextCount (0 : K → C → ℕ) c = 0 := by simp [contextCount_def]
@[simp, grind =] lemma totalCount_zero [Fintype K] [Fintype C] :
    totalCount (0 : K → C → ℕ) = 0 := by simp [totalCount_def]
lemma totalCount_eq_sum_contextCount [Fintype K] [Fintype C] (N : K → C → ℕ) :
    totalCount N = ∑ c : C, contextCount N c := by
  simp only [totalCount_def, contextCount_def]; exact Finset.sum_comm
lemma le_contextCount [Fintype K] (N : K → C → ℕ) (k : K) (c : C) : N k c ≤ contextCount N c :=
  Finset.single_le_sum (f := fun k' ↦ N k' c) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
lemma contextCount_le_totalCount [Fintype K] [Fintype C] (N : K → C → ℕ) (c : C) :
    contextCount N c ≤ totalCount N := by
  rw [totalCount_eq_sum_contextCount]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
lemma le_totalCount [Fintype K] [Fintype C] (N : K → C → ℕ) (k : K) (c : C) :
    N k c ≤ totalCount N := (le_contextCount N k c).trans (contextCount_le_totalCount N c)
lemma empFracGlobal_nonneg [Fintype K] [Fintype C] (N : K → C → ℕ) (k : K) (c : C) :
    0 ≤ empFracGlobal N k c := by rw [empFracGlobal_def]; positivity
lemma empFracContext_nonneg [Fintype K] (N : K → C → ℕ) (k : K) (c : C) :
    0 ≤ empFracContext N k c := by rw [empFracContext_def]; positivity
lemma sum_empFracGlobal_eq_one [Fintype K] [Fintype C] {N : K → C → ℕ} (hN : 0 < totalCount N) :
    ∑ k : K, ∑ c : C, empFracGlobal N k c = 1 := by
  simp_rw [empFracGlobal_def, ← Finset.sum_div]
  have hcast : (∑ x : K, ∑ y : C, (N x y : ℝ)) = (totalCount N : ℝ) := by simp [totalCount_def]
  rw [hcast, div_self (Nat.cast_ne_zero.mpr hN.ne')]
lemma sum_empFracContext_eq_one [Fintype K] {N : K → C → ℕ} {c : C} (hc : 0 < contextCount N c) :
    ∑ k : K, empFracContext N k c = 1 := by
  simp_rw [empFracContext_def, ← Finset.sum_div]
  have hcast : (∑ x : K, (N x c : ℝ)) = (contextCount N c : ℝ) := by simp [contextCount_def]
  rw [hcast, div_self (Nat.cast_ne_zero.mpr hc.ne')]
/-- Count table obtained by adding one observation at pair `p = (k*, c*)`. -/
def incrementCount [DecidableEq K] [DecidableEq C] (N : K → C → ℕ) (p : K × C)
    (k : K) (c : C) : ℕ := if k = p.1 ∧ c = p.2 then N k c + 1 else N k c
lemma incrementCount_def [DecidableEq K] [DecidableEq C] (N : K → C → ℕ) (p : K × C)
    (k : K) (c : C) : incrementCount N p k c = if k = p.1 ∧ c = p.2 then N k c + 1 else N k c := rfl
@[simp, grind =] lemma incrementCount_apply [DecidableEq K] [DecidableEq C]
    (N : K → C → ℕ) (p : K × C) (k : K) (c : C) :
    incrementCount N p k c = if k = p.1 ∧ c = p.2 then N k c + 1 else N k c := rfl
lemma incrementCount_self [DecidableEq K] [DecidableEq C] (N : K → C → ℕ) (p : K × C) :
    incrementCount N p p.1 p.2 = N p.1 p.2 + 1 := by simp
lemma incrementCount_of_ne [DecidableEq K] [DecidableEq C] (N : K → C → ℕ) {p : K × C}
    {k : K} {c : C} (h : (k, c) ≠ p) : incrementCount N p k c = N k c := by
  have h' : ¬ (k = p.1 ∧ c = p.2) := fun ⟨hk, hc⟩ ↦ h (Prod.ext hk hc); simp [h']
lemma le_incrementCount [DecidableEq K] [DecidableEq C] (N : K → C → ℕ) (p : K × C)
    (k : K) (c : C) : N k c ≤ incrementCount N p k c := by
  simp only [incrementCount_apply]; split_ifs <;> omega
lemma incrementCount_le_add_one [DecidableEq K] [DecidableEq C] (N : K → C → ℕ) (p : K × C)
    (k : K) (c : C) : incrementCount N p k c ≤ N k c + 1 := by
  simp only [incrementCount_apply]; split_ifs <;> omega
lemma contextCount_incrementCount [Fintype K] [DecidableEq K] [DecidableEq C]
    (N : K → C → ℕ) (p : K × C) (c : C) : contextCount (incrementCount N p) c =
      if c = p.2 then contextCount N c + 1 else contextCount N c := by
  rw [contextCount_def, contextCount_def]
  by_cases hc : c = p.2
  · subst hc; simp only [incrementCount_apply, and_true, ↓reduceIte]
    have h1 : ∀ k : K, (if k = p.1 then N k p.2 + 1 else N k p.2) =
        N k p.2 + if k = p.1 then 1 else 0 := fun k ↦ by split_ifs <;> omega
    simp [h1, Finset.sum_add_distrib]
  · simp [incrementCount_apply, hc]
lemma totalCount_incrementCount [Fintype K] [DecidableEq K] [Fintype C] [DecidableEq C]
    (N : K → C → ℕ) (p : K × C) : totalCount (incrementCount N p) = totalCount N + 1 := by
  rw [totalCount_eq_sum_contextCount, totalCount_eq_sum_contextCount]
  simp_rw [contextCount_incrementCount]
  have h1 : ∀ c : C, (if c = p.2 then contextCount N c + 1 else contextCount N c) =
      contextCount N c + if c = p.2 then 1 else 0 := fun c ↦ by split_ifs <;> omega
  simp [h1, Finset.sum_add_distrib]
end SampleCounts

/-! ### 2. GP-C-OCBA Sampling Policy -/

section GPCOcba
section Statistics
variable {K C : Type*} [Fintype K] [Nonempty K] [LinearOrder K]

/-- Pairwise signal-to-variance ratio `ζ(k, c)` used by the GP-C-OCBA policy. -/
def gpCOcbaZeta (μ v : K → C → ℝ) (k : K) (c : C) : ℝ :=
  (μ (predictedBest μ c) c - μ k c) ^ 2 / (v (predictedBest μ c) c + v k c)
lemma gpCOcbaZeta_def (μ v : K → C → ℝ) (k : K) (c : C) : gpCOcbaZeta μ v k c =
    (μ (predictedBest μ c) c - μ k c) ^ 2 / (v (predictedBest μ c) c + v k c) := rfl
lemma gpCOcbaZeta_nonneg {μ v : K → C → ℝ} (k : K) (c : C)
    (hv1 : 0 ≤ v (predictedBest μ c) c) (hv2 : 0 ≤ v k c) : 0 ≤ gpCOcbaZeta μ v k c :=
  div_nonneg (sq_nonneg _) (add_nonneg hv1 hv2)
/-- Leader allocation-to-variance statistic `ψ^{(1)}(c)` in GP-C-OCBA. -/
def gpCOcbaPsi1 (pHat μ v : K → C → ℝ) (c : C) : ℝ :=
  pHat (predictedBest μ c) c / v (predictedBest μ c) c
lemma gpCOcbaPsi1_def (pHat μ v : K → C → ℝ) (c : C) :
    gpCOcbaPsi1 pHat μ v c = pHat (predictedBest μ c) c / v (predictedBest μ c) c := rfl
/-- Challenger sum statistic `ψ^{(2)}(c)` in GP-C-OCBA. -/
def gpCOcbaPsi2 (pHat μ v : K → C → ℝ) (c : C) : ℝ :=
  ∑ k ∈ Finset.univ.erase (predictedBest μ c), pHat k c / v k c
lemma gpCOcbaPsi2_def (pHat μ v : K → C → ℝ) (c : C) : gpCOcbaPsi2 pHat μ v c =
    ∑ k ∈ Finset.univ.erase (predictedBest μ c), pHat k c / v k c := rfl
private lemma gpCOcbaPsi_lt_div_iff {D : ℝ} (hD : 0 < D) (N : K → C → ℕ) (μ v : K → C → ℝ) (c : C) :
    gpCOcbaPsi1 (fun k c' ↦ (N k c' : ℝ) / D) μ v c <
        gpCOcbaPsi2 (fun k c' ↦ (N k c' : ℝ) / D) μ v c ↔
      (N (predictedBest μ c) c : ℝ) / v (predictedBest μ c) c <
        ∑ k ∈ Finset.univ.erase (predictedBest μ c), (N k c : ℝ) / v k c := by
  rw [gpCOcbaPsi1_def, gpCOcbaPsi2_def, div_right_comm]
  have hsum : (∑ k ∈ Finset.univ.erase (predictedBest μ c), (N k c : ℝ) / D / v k c) =
      (∑ k ∈ Finset.univ.erase (predictedBest μ c), (N k c : ℝ) / v k c) / D := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ div_right_comm _ _ _
  rw [hsum, div_lt_div_iff_of_pos_right hD]
/-- Whenever `0 < totalCount N`, the GP-C-OCBA branch test under `empFracGlobal N` is equivalent to
the unnormalized count-to-variance comparison. -/
theorem gpCOcbaPsi_lt_empFracGlobal_iff [Fintype C] {N : K → C → ℕ} (hN : 0 < totalCount N)
    (μ v : K → C → ℝ) (c : C) :
    gpCOcbaPsi1 (empFracGlobal N) μ v c < gpCOcbaPsi2 (empFracGlobal N) μ v c ↔
      (N (predictedBest μ c) c : ℝ) / v (predictedBest μ c) c <
        ∑ k ∈ Finset.univ.erase (predictedBest μ c), (N k c : ℝ) / v k c :=
  gpCOcbaPsi_lt_div_iff (Nat.cast_pos.mpr hN) N μ v c
/-- For every count table `N`, the GP-C-OCBA branch test under `empFracContext N` is equivalent to
the unnormalized count-to-variance comparison. -/
theorem gpCOcbaPsi_lt_empFracContext_iff (N : K → C → ℕ) (μ v : K → C → ℝ) (c : C) :
    gpCOcbaPsi1 (empFracContext N) μ v c < gpCOcbaPsi2 (empFracContext N) μ v c ↔
      (N (predictedBest μ c) c : ℝ) / v (predictedBest μ c) c <
        ∑ k ∈ Finset.univ.erase (predictedBest μ c), (N k c : ℝ) / v k c := by
  by_cases hc : contextCount N c = 0
  · have hzero : ∀ k : K, N k c = 0 := fun k ↦
      Nat.eq_zero_of_le_zero ((le_contextCount N k c).trans hc.le)
    simp [gpCOcbaPsi1_def, gpCOcbaPsi2_def, empFracContext_def, hc, hzero]
  · rw [gpCOcbaPsi1_def, gpCOcbaPsi2_def]; simp only [empFracContext_def]
    exact gpCOcbaPsi_lt_div_iff (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)) N μ v c
/-- Replacing `empFracGlobal N` by `empFracContext N` leaves the GP-C-OCBA branch decision
identically unchanged whenever `0 < totalCount N`. -/
theorem gpCOcbaPsi_lt_empFracGlobal_iff_empFracContext [Fintype C] {N : K → C → ℕ}
    (hN : 0 < totalCount N) (μ v : K → C → ℝ) (c : C) :
    gpCOcbaPsi1 (empFracGlobal N) μ v c < gpCOcbaPsi2 (empFracGlobal N) μ v c ↔
      gpCOcbaPsi1 (empFracContext N) μ v c < gpCOcbaPsi2 (empFracContext N) μ v c :=
  (gpCOcbaPsi_lt_empFracGlobal_iff hN μ v c).trans (gpCOcbaPsi_lt_empFracContext_iff N μ v c).symm
end Statistics

section PolicySelection
variable {K C : Type*} [Fintype K] [Nontrivial K] [LinearOrder K]
  [Fintype C] [Nonempty C] [LinearOrder C]

/-- Lexicographically smallest non-leader pair `(k̃, c̃)` with `k̃ ≠ predictedBest μ c̃` minimizing
`gpCOcbaZeta μ v k̃ c̃`. -/
def gpCOcbaMinPair (μ v : K → C → ℝ) : K × C :=
  let cand := (Finset.univ : Finset (K × C)).filter (fun p ↦ p.1 ≠ predictedBest μ p.2)
  ofLex <| ((cand.filter fun p ↦ ∀ q ∈ cand, gpCOcbaZeta μ v p.1 p.2 ≤ gpCOcbaZeta μ v q.1 q.2).map
    toLex.toEmbedding).min' <| by
      let c₀ : C := Classical.arbitrary C; obtain ⟨k₀, hk₀⟩ := exists_ne (predictedBest μ c₀)
      obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image cand (fun p ↦ gpCOcbaZeta μ v p.1 p.2)
        ⟨(k₀, c₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩⟩
      exact ⟨toLex p₀, Finset.mem_map.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, hmin⟩, rfl⟩⟩
lemma gpCOcbaMinPair_def (μ v : K → C → ℝ) : gpCOcbaMinPair μ v =
    let cand := (Finset.univ : Finset (K × C)).filter (fun p ↦ p.1 ≠ predictedBest μ p.2)
    ofLex (((cand.filter fun p ↦ ∀ q ∈ cand, gpCOcbaZeta μ v p.1 p.2 ≤ gpCOcbaZeta μ v q.1 q.2).map
      toLex.toEmbedding).min' (by
        let c₀ : C := Classical.arbitrary C; obtain ⟨k₀, hk₀⟩ := exists_ne (predictedBest μ c₀)
        obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image cand (fun p ↦ gpCOcbaZeta μ v p.1 p.2)
          ⟨(k₀, c₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩⟩
        exact ⟨toLex p₀, Finset.mem_map.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, hmin⟩, rfl⟩⟩)) := rfl
private lemma gpCOcbaMinPair_mem_aux (μ v : K → C → ℝ) :
    let cand := (Finset.univ : Finset (K × C)).filter (fun p ↦ p.1 ≠ predictedBest μ p.2)
    gpCOcbaMinPair μ v ∈
      cand.filter fun p ↦ ∀ q ∈ cand, gpCOcbaZeta μ v p.1 p.2 ≤ gpCOcbaZeta μ v q.1 q.2 := by
  intro cand
  let minSet := cand.filter fun p ↦ ∀ q ∈ cand, gpCOcbaZeta μ v p.1 p.2 ≤ gpCOcbaZeta μ v q.1 q.2
  have hne : (minSet.map toLex.toEmbedding).Nonempty := by
    let c₀ : C := Classical.arbitrary C; obtain ⟨k₀, hk₀⟩ := exists_ne (predictedBest μ c₀)
    obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image cand (fun p ↦ gpCOcbaZeta μ v p.1 p.2)
      ⟨(k₀, c₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩⟩
    exact ⟨toLex p₀, Finset.mem_map.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, hmin⟩, rfl⟩⟩
  rcases Finset.mem_map.mp (Finset.min'_mem (minSet.map toLex.toEmbedding) hne) with ⟨p, hp, heq⟩
  have hp_eq : p = gpCOcbaMinPair μ v := by
    simpa [gpCOcbaMinPair_def, cand, minSet] using congrArg ofLex heq
  exact hp_eq ▸ hp
/-- The alternative returned by `gpCOcbaMinPair μ v` is strictly distinct from the predicted leader
at its selected context. -/
theorem gpCOcbaMinPair_fst_ne_predictedBest (μ v : K → C → ℝ) :
    (gpCOcbaMinPair μ v).1 ≠ predictedBest μ (gpCOcbaMinPair μ v).2 :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp (gpCOcbaMinPair_mem_aux μ v)).1).2
/-- `gpCOcbaMinPair μ v` minimizes `gpCOcbaZeta μ v` among all non-leader pairs `(k, c)` with
`k ≠ predictedBest μ c`. -/
theorem gpCOcbaZeta_gpCOcbaMinPair_le (μ v : K → C → ℝ) {k : K} {c : C}
    (hk : k ≠ predictedBest μ c) :
    gpCOcbaZeta μ v (gpCOcbaMinPair μ v).1 (gpCOcbaMinPair μ v).2 ≤ gpCOcbaZeta μ v k c :=
  (Finset.mem_filter.mp (gpCOcbaMinPair_mem_aux μ v)).2 (k, c)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
/-- Exact tie-breaking characterization of `gpCOcbaMinPair μ v`. -/
theorem gpCOcbaMinPair_eq_iff (μ v : K → C → ℝ) (p : K × C) :
    gpCOcbaMinPair μ v = p ↔ p.1 ≠ predictedBest μ p.2 ∧
      (∀ q : K × C, q.1 ≠ predictedBest μ q.2 → gpCOcbaZeta μ v p.1 p.2 ≤ gpCOcbaZeta μ v q.1 q.2) ∧
      (∀ q : K × C, q.1 ≠ predictedBest μ q.2 → toLex q < toLex p →
        gpCOcbaZeta μ v p.1 p.2 < gpCOcbaZeta μ v q.1 q.2) := by
  let cand := (Finset.univ : Finset (K × C)).filter (fun x ↦ x.1 ≠ predictedBest μ x.2)
  let minSet := cand.filter fun x ↦ ∀ r ∈ cand, gpCOcbaZeta μ v x.1 x.2 ≤ gpCOcbaZeta μ v r.1 r.2
  constructor
  · rintro rfl; refine ⟨gpCOcbaMinPair_fst_ne_predictedBest μ v,
      fun q hq ↦ gpCOcbaZeta_gpCOcbaMinPair_le μ v hq, fun q hq hlt ↦ ?_⟩
    by_contra hnot
    have hq_mem : toLex q ∈ minSet.map toLex.toEmbedding := Finset.mem_map.mpr ⟨q,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, fun r hr ↦
        (not_lt.mp hnot).trans (gpCOcbaZeta_gpCOcbaMinPair_le μ v (Finset.mem_filter.mp hr).2)⟩,
      rfl⟩
    have hmin_le := Finset.min'_le (minSet.map toLex.toEmbedding) (toLex q) hq_mem
    exact hlt.not_ge (by simpa [gpCOcbaMinPair_def, cand, minSet] using hmin_le)
  · rintro ⟨hne, hle, hlt⟩
    have hp_mem : toLex p ∈ minSet.map toLex.toEmbedding := Finset.mem_map.mpr ⟨p,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
        fun r hr ↦ hle r (Finset.mem_filter.mp hr).2⟩, rfl⟩
    have h1 : toLex (gpCOcbaMinPair μ v) ≤ toLex p := by
      simpa [gpCOcbaMinPair_def, cand, minSet] using
        Finset.min'_le (minSet.map toLex.toEmbedding) (toLex p) hp_mem
    have h2 : toLex p ≤ toLex (gpCOcbaMinPair μ v) := by
      by_contra hnot
      exact (hlt _ (gpCOcbaMinPair_fst_ne_predictedBest μ v) (not_le.mp hnot)).not_ge
        (gpCOcbaZeta_gpCOcbaMinPair_le μ v hne)
    exact congrArg ofLex (le_antisymm h1 h2)
/-- Single-step GP-C-OCBA sampling decision given posterior mean `μ`, posterior variance `v`, and
current count table `N`. -/
def gpCOcbaChoice (μ v : K → C → ℝ) (N : K → C → ℕ) : K × C :=
  let p := gpCOcbaMinPair μ v
  if gpCOcbaPsi1 (empFracGlobal N) μ v p.2 < gpCOcbaPsi2 (empFracGlobal N) μ v p.2 then
    (predictedBest μ p.2, p.2) else p
lemma gpCOcbaChoice_def (μ v : K → C → ℝ) (N : K → C → ℕ) :
    gpCOcbaChoice μ v N = let p := gpCOcbaMinPair μ v
      if gpCOcbaPsi1 (empFracGlobal N) μ v p.2 < gpCOcbaPsi2 (empFracGlobal N) μ v p.2 then
        (predictedBest μ p.2, p.2) else p := rfl
@[simp] lemma gpCOcbaChoice_snd (μ v : K → C → ℝ) (N : K → C → ℕ) :
    (gpCOcbaChoice μ v N).2 = (gpCOcbaMinPair μ v).2 := by
  rw [gpCOcbaChoice_def]; dsimp only; split_ifs <;> rfl
/-- Sequential sample-count trajectory produced by GP-C-OCBA from initial counts `N₀`. -/
def gpCOcbaCounts (prior : GPPrior K C) (N₀ : K → C → ℕ) (ω : ObsSpace K C) : ℕ → K → C → ℕ
  | 0 => N₀
  | t + 1 => let N := gpCOcbaCounts prior N₀ ω t
    incrementCount N (gpCOcbaChoice
      (fun k c ↦ posteriorMean prior.μ₀ prior.cov₀ prior.σSq k (N k) (sampleSum ω N k) c)
      (fun k c ↦ posteriorVar prior.cov₀ prior.σSq k (N k) c) N)
@[simp, grind =] lemma gpCOcbaCounts_zero (prior : GPPrior K C) (N₀ : K → C → ℕ)
    (ω : ObsSpace K C) : gpCOcbaCounts prior N₀ ω 0 = N₀ := rfl
lemma gpCOcbaCounts_succ (prior : GPPrior K C) (N₀ : K → C → ℕ) (ω : ObsSpace K C) (t : ℕ) :
    gpCOcbaCounts prior N₀ ω (t + 1) = let N := gpCOcbaCounts prior N₀ ω t
      incrementCount N (gpCOcbaChoice
        (fun k c ↦ posteriorMean prior.μ₀ prior.cov₀ prior.σSq k (N k) (sampleSum ω N k) c)
        (fun k c ↦ posteriorVar prior.cov₀ prior.σSq k (N k) c) N) := rfl
/-- Sequential sample-count trajectory of GP-C-OCBA under the uninformative-prior sample-mean
specialization (`Σ₀ = ∞`). -/
def uninfGpCOcbaCounts (σSq : K → C → ℝ) (N₀ : K → C → ℕ) (ω : ObsSpace K C) : ℕ → K → C → ℕ
  | 0 => N₀
  | t + 1 => let N := uninfGpCOcbaCounts σSq N₀ ω t
    incrementCount N (gpCOcbaChoice (fun k c ↦ uninformativeMean (sampleSum ω N k) (N k) c)
      (fun k c ↦ uninformativeVar σSq k (N k) c) N)
@[simp, grind =] lemma uninfGpCOcbaCounts_zero (σSq : K → C → ℝ) (N₀ : K → C → ℕ)
    (ω : ObsSpace K C) : uninfGpCOcbaCounts σSq N₀ ω 0 = N₀ := rfl
lemma uninfGpCOcbaCounts_succ (σSq : K → C → ℝ) (N₀ : K → C → ℕ) (ω : ObsSpace K C) (t : ℕ) :
    uninfGpCOcbaCounts σSq N₀ ω (t + 1) = let N := uninfGpCOcbaCounts σSq N₀ ω t
      incrementCount N (gpCOcbaChoice (fun k c ↦ uninformativeMean (sampleSum ω N k) (N k) c)
        (fun k c ↦ uninformativeVar σSq k (N k) c) N) := rfl
lemma gpCOcbaCounts_le_succ (prior : GPPrior K C) (N₀ : K → C → ℕ) (ω : ObsSpace K C)
    (t : ℕ) (k : K) (c : C) :
    gpCOcbaCounts prior N₀ ω t k c ≤ gpCOcbaCounts prior N₀ ω (t + 1) k c := by
  rw [gpCOcbaCounts_succ]; exact le_incrementCount _ _ k c
lemma gpCOcbaCounts_mono (prior : GPPrior K C) (N₀ : K → C → ℕ) (ω : ObsSpace K C)
    (k : K) (c : C) : Monotone (fun t ↦ gpCOcbaCounts prior N₀ ω t k c) :=
  monotone_nat_of_le_succ fun t ↦ gpCOcbaCounts_le_succ prior N₀ ω t k c
/-- Exact global sample count after `t` GP-C-OCBA iterations. -/
theorem totalCount_gpCOcbaCounts (prior : GPPrior K C) (N₀ : K → C → ℕ) (ω : ObsSpace K C)
    (t : ℕ) : totalCount (gpCOcbaCounts prior N₀ ω t) = totalCount N₀ + t := by
  induction t with
  | zero => simp
  | succ t ih => rw [gpCOcbaCounts_succ, totalCount_incrementCount, ih, Nat.add_assoc]
lemma uninfGpCOcbaCounts_le_succ (σSq : K → C → ℝ) (N₀ : K → C → ℕ) (ω : ObsSpace K C)
    (t : ℕ) (k : K) (c : C) :
    uninfGpCOcbaCounts σSq N₀ ω t k c ≤ uninfGpCOcbaCounts σSq N₀ ω (t + 1) k c := by
  rw [uninfGpCOcbaCounts_succ]; exact le_incrementCount _ _ k c
lemma uninfGpCOcbaCounts_mono (σSq : K → C → ℝ) (N₀ : K → C → ℕ) (ω : ObsSpace K C)
    (k : K) (c : C) : Monotone (fun t ↦ uninfGpCOcbaCounts σSq N₀ ω t k c) :=
  monotone_nat_of_le_succ fun t ↦ uninfGpCOcbaCounts_le_succ σSq N₀ ω t k c
/-- Exact global sample count after `t` uninformative GP-C-OCBA iterations. -/
theorem totalCount_uninfGpCOcbaCounts (σSq : K → C → ℝ) (N₀ : K → C → ℕ) (ω : ObsSpace K C)
    (t : ℕ) : totalCount (uninfGpCOcbaCounts σSq N₀ ω t) = totalCount N₀ + t := by
  induction t with
  | zero => simp
  | succ t ih => rw [uninfGpCOcbaCounts_succ, totalCount_incrementCount, ih, Nat.add_assoc]
end PolicySelection
end GPCOcba

/-! ### 3. Integrated Knowledge Gradient (IKG) Policy -/

section IKG
section KGFactor
variable {K C : Type*}

/-- Predictive posterior-mean step scale `Σ_n(c', c; k) / √(σ²(k, c) + Σ_n(c, c; k))` induced by a
single observation at `(k, c)`. -/
def kgStepScale (covN : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K) (c c' : C) : ℝ :=
  covN k c' c / Real.sqrt (σSq k c + covN k c c)
lemma kgStepScale_def (covN : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K) (c c' : C) :
    kgStepScale covN σSq k c c' = covN k c' c / Real.sqrt (σSq k c + covN k c c) := rfl
/-- One-step Knowledge Gradient factor `KG(k, c; c')` measuring expected improvement in the maximum
predicted value at context `c'` from sampling `(k, c)`. -/
def kgFactor [Fintype K] [Nonempty K] [DecidableEq K] (μ : K → C → ℝ)
    (covN : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K) (c c' : C) : ℝ :=
  (∫ z : ℝ, Finset.univ.sup' Finset.univ_nonempty
      (fun k' : K ↦ if k' = k then μ k c' + kgStepScale covN σSq k c c' * z else μ k' c')
    ∂gaussianReal 0 1) - Finset.univ.sup' Finset.univ_nonempty (fun k' : K ↦ μ k' c')
lemma kgFactor_def [Fintype K] [Nonempty K] [DecidableEq K] (μ : K → C → ℝ)
    (covN : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K) (c c' : C) : kgFactor μ covN σSq k c c' =
      (∫ z : ℝ, Finset.univ.sup' Finset.univ_nonempty
          (fun k' : K ↦ if k' = k then μ k c' + kgStepScale covN σSq k c c' * z else μ k' c')
        ∂gaussianReal 0 1) - Finset.univ.sup' Finset.univ_nonempty (fun k' : K ↦ μ k' c') := rfl
private lemma integrable_sup'_kgBranch [Fintype K] [Nonempty K] [DecidableEq K]
    (μ : K → C → ℝ) (s : ℝ) (k : K) (c' : C) :
    Integrable (fun z : ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun k' : K ↦ if k' = k then μ k c' + s * z else μ k' c')) (gaussianReal 0 1) := by
  let g (k' : K) (z : ℝ) : ℝ := if k' = k then μ k c' + s * z else μ k' c'
  have hg_cont : ∀ k' : K, Continuous (g k') := fun k' ↦ by dsimp [g]; split_ifs <;> fun_prop
  have hsup_cont : Continuous (fun z : ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty (fun k' : K ↦ g k' z)) :=
    (Finset.sup'_induction Finset.univ_nonempty g (p := Continuous)
      (fun _ h1 _ h2 ↦ h1.max h2) (fun k' _ ↦ hg_cont k')).congr
        fun z ↦ Finset.sup'_apply Finset.univ_nonempty g z
  have hg_int : ∀ k' : K, Integrable (g k') (gaussianReal 0 1) := fun k' ↦ by
    dsimp [g]; split_ifs <;> [exact (integrable_const _).add
      (((memLp_id_gaussianReal 1).integrable le_rfl).const_mul s); exact integrable_const _]
  refine (integrable_finsetSum Finset.univ fun k' _ ↦ (hg_int k').abs).mono'
    hsup_cont.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k' : K ↦ g k' z)
  rw [Real.norm_eq_abs, hk₀]
  exact Finset.single_le_sum (fun k' _ ↦ abs_nonneg (g k' z)) (Finset.mem_univ k₀)
/-- `kgFactor` equals the conditional expectation of the one-step improvement in the maximum
posterior mean at context `c'` under a predictive observation
`Y = μ_n(k, c) + √(σ²(k, c) + Σ_n(c, c; k)) Z` with `Z ∼ N(0, 1)`. -/
theorem kgFactor_eq_predictive_expectation [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype C] [DecidableEq C] {μ₀ : K → C → ℝ} {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ}
    (hcov : ∀ k, (cov₀ k).PosDef) (hσ : ∀ k c, 0 < σSq k c)
    (N : K → C → ℕ) (S : K → C → ℝ) (k : K) (c c' : C) :
    let μ := fun k' b ↦ posteriorMean μ₀ cov₀ σSq k' (N k') (S k') b
    let covN := fun k' ↦ posteriorCov cov₀ σSq k' (N k')
    kgFactor μ covN σSq k c c' =
      ∫ z : ℝ, (Finset.univ.sup' Finset.univ_nonempty (fun k' : K ↦
          let y := μ k c + Real.sqrt (σSq k c + posteriorVar cov₀ σSq k (N k) c) * z
          if k' = k then posteriorMean μ₀ cov₀ σSq k (Function.update (N k) c (N k c + 1))
            (Function.update (S k) c (S k c + y)) c' else μ k' c') -
        Finset.univ.sup' Finset.univ_nonempty (fun k' : K ↦ μ k' c')) ∂gaussianReal 0 1 := by
  intro μ covN
  have hden : 0 < σSq k c + posteriorVar cov₀ σSq k (N k) c :=
    add_pos (hσ k c) (posteriorVar_pos (hcov k) (hσ k) (N k) c)
  have hstep : ∀ (z : ℝ) (k' : K),
      (let y := μ k c + Real.sqrt (σSq k c + posteriorVar cov₀ σSq k (N k) c) * z
       if k' = k then posteriorMean μ₀ cov₀ σSq k (Function.update (N k) c (N k c + 1))
         (Function.update (S k) c (S k c + y)) c' else μ k' c') =
      (if k' = k then μ k c' + kgStepScale covN σSq k c c' * z else μ k' c') := by
    intro z k'; dsimp only; split_ifs with hk'
    · rw [posteriorMean_update_one (hcov k) (hσ k) (N k) (S k) c _ c']
      dsimp only [μ, covN]; rw [kgStepScale_def, ← posteriorVar_def, add_sub_cancel_left]
      let r := Real.sqrt (σSq k c + posteriorVar cov₀ σSq k (N k) c)
      have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hden).ne'
      have hD_eq : σSq k c + posteriorVar cov₀ σSq k (N k) c = r * r :=
        (Real.mul_self_sqrt hden.le).symm
      change μ k c' + r * z * covN k c' c / (σSq k c + posteriorVar cov₀ σSq k (N k) c) =
        μ k c' + covN k c' c / r * z
      rw [hD_eq]; field_simp [hr_ne]
    · rfl
  simp_rw [hstep]
  rw [integral_sub (integrable_sup'_kgBranch μ (kgStepScale covN σSq k c c') k c')
    (integrable_const _), integral_const, probReal_univ, one_smul, kgFactor_def]
/-- The Knowledge Gradient factor is always nonnegative. -/
theorem kgFactor_nonneg [Fintype K] [Nonempty K] [DecidableEq K]
    (μ : K → C → ℝ) (covN : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K) (c c' : C) :
    0 ≤ kgFactor μ covN σSq k c c' := by
  let s := kgStepScale covN σSq k c c'
  let g (k' : K) (z : ℝ) : ℝ := if k' = k then μ k c' + s * z else μ k' c'
  have hz_int : Integrable (fun z : ℝ ↦ s * z) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).const_mul s
  rw [kgFactor_def, sub_nonneg]; refine Finset.sup'_le _ _ fun k₀ _ ↦ ?_
  have hg₀_int : Integrable (g k₀) (gaussianReal 0 1) := by
    dsimp [g]; split_ifs <;> [exact (integrable_const _).add hz_int; exact integrable_const _]
  have hmono := integral_mono hg₀_int (integrable_sup'_kgBranch μ s k c') fun z ↦
    Finset.le_sup' (fun k' : K ↦ if k' = k then μ k c' + s * z else μ k' c') (Finset.mem_univ k₀)
  have hmean : ∫ z, g k₀ z ∂gaussianReal 0 1 = μ k₀ c' := by
    dsimp [g]; split_ifs with hk₀
    · subst hk₀; rw [integral_add (integrable_const _) hz_int, integral_const, probReal_univ,
        one_smul, integral_const_mul, integral_id_gaussianReal, mul_zero, add_zero]
    · rw [integral_const, probReal_univ, one_smul]
  linarith
/-- Integrated Knowledge Gradient factor `IKG(k, c) = ∑_{c'} KG(k, c; c') w(c')`. -/
def ikgFactor [Fintype K] [Nonempty K] [DecidableEq K] [Fintype C] (w : C → ℝ)
    (μ : K → C → ℝ) (covN : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K) (c : C) : ℝ :=
  ∑ c' : C, kgFactor μ covN σSq k c c' * w c'
lemma ikgFactor_def [Fintype K] [Nonempty K] [DecidableEq K] [Fintype C] (w : C → ℝ)
    (μ : K → C → ℝ) (covN : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K) (c : C) :
    ikgFactor w μ covN σSq k c = ∑ c' : C, kgFactor μ covN σSq k c c' * w c' := rfl
/-- Nonnegativity of `ikgFactor` under nonnegative context weights `w`. -/
theorem ikgFactor_nonneg [Fintype K] [Nonempty K] [DecidableEq K] [Fintype C] {w : C → ℝ}
    (hw : ∀ c', 0 ≤ w c') (μ : K → C → ℝ) (covN : K → Matrix C C ℝ)
    (σSq : K → C → ℝ) (k : K) (c : C) : 0 ≤ ikgFactor w μ covN σSq k c :=
  Finset.sum_nonneg fun c' _ ↦ mul_nonneg (kgFactor_nonneg μ covN σSq k c c') (hw c')
end KGFactor

section IKGPolicy
variable {K C : Type*} [Fintype K] [Nonempty K] [LinearOrder K]
  [Fintype C] [Nonempty C] [LinearOrder C]

/-- Lexicographically smallest pair `(k̃, c̃)` maximizing `ikgFactor w μ covN σSq k̃ c̃`. -/
def ikgChoice (w : C → ℝ) (μ : K → C → ℝ) (covN : K → Matrix C C ℝ) (σSq : K → C → ℝ) : K × C :=
  let maxSet := (Finset.univ : Finset (K × C)).filter fun p ↦
    ∀ q : K × C, ikgFactor w μ covN σSq q.1 q.2 ≤ ikgFactor w μ covN σSq p.1 p.2
  ofLex <| (maxSet.map toLex.toEmbedding).min' <| by
    obtain ⟨p₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (K × C))
      (fun p ↦ ikgFactor w μ covN σSq p.1 p.2) Finset.univ_nonempty
    exact ⟨toLex p₀, Finset.mem_map.mpr ⟨p₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun q ↦ hmax q (Finset.mem_univ q)⟩, rfl⟩⟩
lemma ikgChoice_def (w : C → ℝ) (μ : K → C → ℝ) (covN : K → Matrix C C ℝ) (σSq : K → C → ℝ) :
    ikgChoice w μ covN σSq =
      let maxSet := (Finset.univ : Finset (K × C)).filter fun p ↦
        ∀ q : K × C, ikgFactor w μ covN σSq q.1 q.2 ≤ ikgFactor w μ covN σSq p.1 p.2
      ofLex ((maxSet.map toLex.toEmbedding).min' (by
        obtain ⟨p₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (K × C))
          (fun p ↦ ikgFactor w μ covN σSq p.1 p.2) Finset.univ_nonempty
        exact ⟨toLex p₀, Finset.mem_map.mpr ⟨p₀, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun q ↦ hmax q (Finset.mem_univ q)⟩, rfl⟩⟩)) := rfl
/-- `ikgChoice` maximizes `ikgFactor` over all `(k, c) : K × C`. -/
theorem le_ikgFactor_ikgChoice (w : C → ℝ) (μ : K → C → ℝ) (covN : K → Matrix C C ℝ)
    (σSq : K → C → ℝ) (k : K) (c : C) : ikgFactor w μ covN σSq k c ≤
      ikgFactor w μ covN σSq (ikgChoice w μ covN σSq).1 (ikgChoice w μ covN σSq).2 := by
  let maxSet := (Finset.univ : Finset (K × C)).filter fun p ↦
    ∀ q : K × C, ikgFactor w μ covN σSq q.1 q.2 ≤ ikgFactor w μ covN σSq p.1 p.2
  have hne : (maxSet.map toLex.toEmbedding).Nonempty := by
    obtain ⟨p₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (K × C))
      (fun p ↦ ikgFactor w μ covN σSq p.1 p.2) Finset.univ_nonempty
    exact ⟨toLex p₀, Finset.mem_map.mpr ⟨p₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun q ↦ hmax q (Finset.mem_univ q)⟩, rfl⟩⟩
  rcases Finset.mem_map.mp (Finset.min'_mem (maxSet.map toLex.toEmbedding) hne) with ⟨p, hp, heq⟩
  have hp_eq : p = ikgChoice w μ covN σSq := by
    simpa [ikgChoice_def, maxSet] using congrArg ofLex heq
  subst hp_eq; exact (Finset.mem_filter.mp hp).2 (k, c)
/-- Exact tie-breaking characterization of `ikgChoice`. -/
theorem ikgChoice_eq_iff (w : C → ℝ) (μ : K → C → ℝ) (covN : K → Matrix C C ℝ)
    (σSq : K → C → ℝ) (p : K × C) : ikgChoice w μ covN σSq = p ↔
      (∀ q : K × C, ikgFactor w μ covN σSq q.1 q.2 ≤ ikgFactor w μ covN σSq p.1 p.2) ∧
      (∀ q : K × C, toLex q < toLex p →
        ikgFactor w μ covN σSq q.1 q.2 < ikgFactor w μ covN σSq p.1 p.2) := by
  let maxSet := (Finset.univ : Finset (K × C)).filter fun x ↦
    ∀ q : K × C, ikgFactor w μ covN σSq q.1 q.2 ≤ ikgFactor w μ covN σSq x.1 x.2
  constructor
  · rintro rfl; refine ⟨fun q ↦ le_ikgFactor_ikgChoice w μ covN σSq q.1 q.2, fun q hlt ↦ ?_⟩
    by_contra hnot
    have hq_mem : toLex q ∈ maxSet.map toLex.toEmbedding := Finset.mem_map.mpr ⟨q,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun r ↦ (le_ikgFactor_ikgChoice w μ covN σSq r.1 r.2).trans (not_lt.mp hnot)⟩, rfl⟩
    have hmin_le := Finset.min'_le (maxSet.map toLex.toEmbedding) (toLex q) hq_mem
    exact hlt.not_ge (by simpa [ikgChoice_def, maxSet] using hmin_le)
  · rintro ⟨hmax, hlt⟩
    have hp_mem : toLex p ∈ maxSet.map toLex.toEmbedding :=
      Finset.mem_map.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax⟩, rfl⟩
    have h1 : toLex (ikgChoice w μ covN σSq) ≤ toLex p := by
      simpa [ikgChoice_def, maxSet] using
        Finset.min'_le (maxSet.map toLex.toEmbedding) (toLex p) hp_mem
    have h2 : toLex p ≤ toLex (ikgChoice w μ covN σSq) := by
      by_contra hnot
      exact (hlt _ (not_le.mp hnot)).not_ge (le_ikgFactor_ikgChoice w μ covN σSq p.1 p.2)
    exact congrArg ofLex (le_antisymm h1 h2)
/-- Sequential sample-count trajectory produced by the IKG policy from initial counts `N₀`. -/
def ikgCounts (w : C → ℝ) (prior : GPPrior K C) (N₀ : K → C → ℕ) (ω : ObsSpace K C) :
    ℕ → K → C → ℕ
  | 0 => N₀
  | t + 1 => let N := ikgCounts w prior N₀ ω t
    incrementCount N (ikgChoice w
      (fun k c ↦ posteriorMean prior.μ₀ prior.cov₀ prior.σSq k (N k) (sampleSum ω N k) c)
      (fun k ↦ posteriorCov prior.cov₀ prior.σSq k (N k)) prior.σSq)
@[simp, grind =] lemma ikgCounts_zero (w : C → ℝ) (prior : GPPrior K C) (N₀ : K → C → ℕ)
    (ω : ObsSpace K C) : ikgCounts w prior N₀ ω 0 = N₀ := rfl
lemma ikgCounts_succ (w : C → ℝ) (prior : GPPrior K C) (N₀ : K → C → ℕ)
    (ω : ObsSpace K C) (t : ℕ) : ikgCounts w prior N₀ ω (t + 1) = let N := ikgCounts w prior N₀ ω t
      incrementCount N (ikgChoice w
        (fun k c ↦ posteriorMean prior.μ₀ prior.cov₀ prior.σSq k (N k) (sampleSum ω N k) c)
        (fun k ↦ posteriorCov prior.cov₀ prior.σSq k (N k)) prior.σSq) := rfl
lemma ikgCounts_le_succ (w : C → ℝ) (prior : GPPrior K C) (N₀ : K → C → ℕ)
    (ω : ObsSpace K C) (t : ℕ) (k : K) (c : C) :
    ikgCounts w prior N₀ ω t k c ≤ ikgCounts w prior N₀ ω (t + 1) k c := by
  rw [ikgCounts_succ]; exact le_incrementCount _ _ k c
lemma ikgCounts_mono (w : C → ℝ) (prior : GPPrior K C) (N₀ : K → C → ℕ)
    (ω : ObsSpace K C) (k : K) (c : C) : Monotone (fun t ↦ ikgCounts w prior N₀ ω t k c) :=
  monotone_nat_of_le_succ fun t ↦ ikgCounts_le_succ w prior N₀ ω t k c
/-- Exact global sample count after `t` IKG iterations. -/
theorem totalCount_ikgCounts (w : C → ℝ) (prior : GPPrior K C) (N₀ : K → C → ℕ)
    (ω : ObsSpace K C) (t : ℕ) : totalCount (ikgCounts w prior N₀ ω t) = totalCount N₀ + t := by
  induction t with
  | zero => simp
  | succ t ih => rw [ikgCounts_succ, totalCount_incrementCount, ih, Nat.add_assoc]
end IKGPolicy
end IKG

/-! ### 4. Measurability of Sequential Policy Trajectories -/

section TrajectoryMeasurability
private lemma measurable_sampleSum_fixed {K C : Type*} (N : K → C → ℕ) (k : K) (c : C) :
    Measurable (fun ω : ObsSpace K C ↦ sampleSum ω N k c) := by
  simp_rw [sampleSum_def]
  exact Finset.measurable_sum _ fun m _ ↦ (measurable_pi_apply _).comp (measurable_pi_apply m)
private lemma measurable_posteriorMean_fixed {K C : Type*} [Fintype C] [DecidableEq C]
    (prior : GPPrior K C) (N : K → C → ℕ) (k : K) (c : C) :
    Measurable (fun ω : ObsSpace K C ↦
      posteriorMean prior.μ₀ prior.cov₀ prior.σSq k (N k) (sampleSum ω N k) c) := by
  have heq : (fun ω : ObsSpace K C ↦
      posteriorMean prior.μ₀ prior.cov₀ prior.σSq k (N k) (sampleSum ω N k) c) =
      fun ω ↦ prior.μ₀ k c + ∑ c' : C, posteriorCov prior.cov₀ prior.σSq k (N k) c c' *
        ((sampleSum ω N k c' - (N k c' : ℝ) * prior.μ₀ k c') / prior.σSq k c') := by
    ext ω; rw [posteriorMean_def]; rfl
  rw [heq]; exact measurable_const.add (Finset.measurable_sum _ fun c' _ ↦
    measurable_const.mul (((measurable_sampleSum_fixed N k c').sub measurable_const).div_const _))
private lemma measurable_eval_at_selector {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    {f : α → Ω → ℝ} {sel : Ω → α} (hf : ∀ a, Measurable (f a))
    (hsel : ∀ a, MeasurableSet {ω | sel ω = a}) : Measurable (fun ω ↦ f (sel ω) ω) := by
  classical
  let _ := Fintype.ofFinite α
  have heq : (fun ω ↦ f (sel ω) ω) =
      fun ω ↦ ∑ a : α, ({ω' | sel ω' = a}).indicator (f a) ω := by ext ω; simp [Set.indicator_apply]
  rw [heq]; exact Finset.measurable_sum _ fun a _ ↦ (hf a).indicator (hsel a)
private lemma measurableSet_ite_eq {Ω α : Type*} [MeasurableSpace Ω] {P : Ω → Prop}
    [DecidablePred P] {f g : Ω → α} (a : α) (hP : MeasurableSet {ω | P ω})
    (hf : MeasurableSet {ω | f ω = a}) (hg : MeasurableSet {ω | g ω = a}) :
    MeasurableSet {ω | (if P ω then f ω else g ω) = a} := by
  have heq : {ω | (if P ω then f ω else g ω) = a} =
      ({ω | P ω} ∩ {ω | f ω = a}) ∪ ({ω | P ω}ᶜ ∩ {ω | g ω = a}) := by
    ext ω; by_cases h : P ω <;> simp [h]
  rw [heq]; exact (hP.inter hf).union (hP.compl.inter hg)
private lemma measurableSet_gpCOcbaChoice_eq {Ω K C : Type*} [MeasurableSpace Ω]
    [Fintype K] [Nontrivial K] [LinearOrder K] [Fintype C] [Nonempty C] [LinearOrder C]
    {μ v : Ω → K → C → ℝ} (hμ : ∀ k c, Measurable (fun ω ↦ μ ω k c))
    (hv : ∀ k c, Measurable (fun ω ↦ v ω k c)) (N : K → C → ℕ) (p : K × C) :
    MeasurableSet {ω | gpCOcbaChoice (μ ω) (v ω) N = p} := by
  have hpb : ∀ (c : C) (k₀ : K), MeasurableSet {ω | predictedBest (μ ω) c = k₀} :=
    fun c k₀ ↦ measurableSet_predictedBest_eq c k₀ (fun k ↦ hμ k c)
  have hμ_pb : ∀ c : C, Measurable (fun ω ↦ μ ω (predictedBest (μ ω) c) c) :=
    fun c ↦ measurable_eval_at_selector (fun k ↦ hμ k c) (hpb c)
  have hv_pb : ∀ c : C, Measurable (fun ω ↦ v ω (predictedBest (μ ω) c) c) :=
    fun c ↦ measurable_eval_at_selector (fun k ↦ hv k c) (hpb c)
  have hzeta : ∀ (k : K) (c : C), Measurable (fun ω ↦ gpCOcbaZeta (μ ω) (v ω) k c) := fun k c ↦ by
    simp_rw [gpCOcbaZeta_def]
    exact (((hμ_pb c).sub (hμ k c)).pow_const 2).div ((hv_pb c).add (hv k c))
  have hmin_eq : ∀ q : K × C, MeasurableSet {ω | gpCOcbaMinPair (μ ω) (v ω) = q} := fun q ↦ by
    have heq : {ω | gpCOcbaMinPair (μ ω) (v ω) = q} = {ω | predictedBest (μ ω) q.2 = q.1}ᶜ ∩
        ((⋂ r : K × C, {ω | predictedBest (μ ω) r.2 = r.1} ∪
            {ω | gpCOcbaZeta (μ ω) (v ω) q.1 q.2 ≤ gpCOcbaZeta (μ ω) (v ω) r.1 r.2}) ∩
         (⋂ r : K × C, if toLex r < toLex q then {ω | predictedBest (μ ω) r.2 = r.1} ∪
            {ω | gpCOcbaZeta (μ ω) (v ω) q.1 q.2 < gpCOcbaZeta (μ ω) (v ω) r.1 r.2}
          else Set.univ)) := by
      ext ω; simp only [gpCOcbaMinPair_eq_iff, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_compl_iff, Set.mem_iInter, Set.mem_union]
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm,
          fun r ↦ or_iff_not_imp_left.mpr fun hr ↦ h2 r (Ne.symm hr), fun r ↦ ?_⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨Ne.symm h1,
          fun r hr ↦ (h2 r).resolve_left hr.symm, fun r hr hlt ↦ ?_⟩⟩
      · split_ifs with hlt <;> [exact or_iff_not_imp_left.mpr fun hr ↦ h3 r (Ne.symm hr) hlt;
          trivial]
      · have h3r := h3 r
        rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hlt).elim] at h3r; exact h3r.resolve_left hr.symm
    rw [heq]; refine MeasurableSet.inter (hpb q.2 q.1).compl (MeasurableSet.inter
      (MeasurableSet.iInter fun r ↦ MeasurableSet.union (hpb r.2 r.1)
        (measurableSet_le (hzeta q.1 q.2) (hzeta r.1 r.2))) (MeasurableSet.iInter fun r ↦ ?_))
    split_ifs <;> [exact MeasurableSet.union (hpb r.2 r.1)
      (measurableSet_lt (hzeta q.1 q.2) (hzeta r.1 r.2)); exact MeasurableSet.univ]
  have hpsi_c : ∀ c : C, MeasurableSet {ω | gpCOcbaPsi1 (empFracGlobal N) (μ ω) (v ω) c <
      gpCOcbaPsi2 (empFracGlobal N) (μ ω) (v ω) c} := fun c ↦ by
    have hp1 : Measurable (fun ω ↦ gpCOcbaPsi1 (empFracGlobal N) (μ ω) (v ω) c) := by
      simp_rw [gpCOcbaPsi1_def]; exact measurable_eval_at_selector
        (f := fun k ω ↦ empFracGlobal N k c / v ω k c) (fun k ↦ measurable_const.div (hv k c))
        (hpb c)
    have hp2 : Measurable (fun ω ↦ gpCOcbaPsi2 (empFracGlobal N) (μ ω) (v ω) c) := by
      simp_rw [gpCOcbaPsi2_def]; exact measurable_eval_at_selector
        (f := fun b ω ↦ ∑ k ∈ Finset.univ.erase b, empFracGlobal N k c / v ω k c)
        (fun _ ↦ Finset.measurable_sum _ fun k _ ↦ measurable_const.div (hv k c)) (hpb c)
    exact measurableSet_lt hp1 hp2
  have hpsi_min : MeasurableSet {ω |
      gpCOcbaPsi1 (empFracGlobal N) (μ ω) (v ω) (gpCOcbaMinPair (μ ω) (v ω)).2 <
        gpCOcbaPsi2 (empFracGlobal N) (μ ω) (v ω) (gpCOcbaMinPair (μ ω) (v ω)).2} := by
    have heq : {ω | gpCOcbaPsi1 (empFracGlobal N) (μ ω) (v ω) (gpCOcbaMinPair (μ ω) (v ω)).2 <
        gpCOcbaPsi2 (empFracGlobal N) (μ ω) (v ω) (gpCOcbaMinPair (μ ω) (v ω)).2} =
        ⋃ q : K × C, {ω | gpCOcbaMinPair (μ ω) (v ω) = q} ∩
          {ω | gpCOcbaPsi1 (empFracGlobal N) (μ ω) (v ω) q.2 <
            gpCOcbaPsi2 (empFracGlobal N) (μ ω) (v ω) q.2} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨q, hq, h⟩ ↦ by rwa [hq]⟩
    rw [heq]; exact MeasurableSet.iUnion fun q ↦ (hmin_eq q).inter (hpsi_c q.2)
  have hbr1 : MeasurableSet {ω | (predictedBest (μ ω) (gpCOcbaMinPair (μ ω) (v ω)).2,
      (gpCOcbaMinPair (μ ω) (v ω)).2) = p} := by
    have heq : {ω | (predictedBest (μ ω) (gpCOcbaMinPair (μ ω) (v ω)).2,
        (gpCOcbaMinPair (μ ω) (v ω)).2) = p} = {ω | predictedBest (μ ω) p.2 = p.1} ∩
          ⋃ k : K, {ω | gpCOcbaMinPair (μ ω) (v ω) = (k, p.2)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Prod.ext_iff, Set.mem_inter_iff, Set.mem_iUnion]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [← h2], _, rfl, h2⟩,
        fun ⟨h1, _, _, hk2⟩ ↦ ⟨by rwa [hk2], hk2⟩⟩
    rw [heq]; exact (hpb p.2 p.1).inter (MeasurableSet.iUnion fun k ↦ hmin_eq (k, p.2))
  simpa only [gpCOcbaChoice_def] using measurableSet_ite_eq p hpsi_min hbr1 (hmin_eq p)
private lemma measurable_of_step_traj {Ω K C : Type*} [MeasurableSpace Ω]
    [Finite K] [LinearOrder K] [Finite C] [LinearOrder C]
    (traj : ℕ → Ω → K → C → ℕ) (step : (K → C → ℕ) → Ω → K × C)
    (N₀ : K → C → ℕ) (h0 : ∀ ω, traj 0 ω = N₀)
    (hsucc : ∀ t ω, traj (t + 1) ω = incrementCount (traj t ω) (step (traj t ω) ω))
    (hstep : ∀ (N : K → C → ℕ) (p : K × C), MeasurableSet {ω | step N ω = p})
    (t : ℕ) (k : K) (c : C) : Measurable (fun ω ↦ traj t ω k c) := by
  have htraj : ∀ (s : ℕ) (N : K → C → ℕ), MeasurableSet {ω | traj s ω = N} := by
    intro s; induction s with
    | zero => intro N; simp_rw [h0]; by_cases h : N₀ = N <;> simp [h]
    | succ s ih =>
      intro N'
      have heq : {ω | traj (s + 1) ω = N'} =
          ⋃ (p : K × C) (N : {N : K → C → ℕ // incrementCount N p = N'}),
            {ω | traj s ω = N.1} ∩ {ω | step N.1 ω = p} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun h ↦ by rw [hsucc s ω] at h; exact ⟨step (traj s ω) ω, ⟨traj s ω, h⟩, rfl, rfl⟩,
          fun ⟨p, ⟨N, hinc⟩, hN, hp⟩ ↦ by rw [hsucc s ω, hN, hp, hinc]⟩
      rw [heq]
      exact MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun N ↦ (ih N.1).inter (hstep N.1 p)
  refine measurable_to_countable' fun m ↦ ?_
  have hpre : (fun ω ↦ traj t ω k c) ⁻¹' {m} =
      ⋃ N : {N : K → C → ℕ // N k c = m}, {ω | traj t ω = N.1} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun hm ↦ ⟨⟨traj t ω, hm⟩, rfl⟩, fun ⟨N, hN⟩ ↦ by rw [hN, N.2]⟩
  rw [hpre]; exact MeasurableSet.iUnion fun N ↦ htraj t N.1
/-- Every coordinate `ω ↦ gpCOcbaCounts prior N₀ ω t k c` is measurable on `ObsSpace K C`. -/
theorem measurable_gpCOcbaCounts {K C : Type*} [Fintype K] [Nontrivial K] [LinearOrder K]
    [Fintype C] [Nonempty C] [LinearOrder C] (prior : GPPrior K C) (N₀ : K → C → ℕ)
    (t : ℕ) (k : K) (c : C) :
    Measurable (fun ω : ObsSpace K C ↦ gpCOcbaCounts prior N₀ ω t k c) := by
  let μ_fn (N : K → C → ℕ) (ω : ObsSpace K C) (k' : K) (c' : C) : ℝ :=
    posteriorMean prior.μ₀ prior.cov₀ prior.σSq k' (N k') (sampleSum ω N k') c'
  let v_fn (N : K → C → ℕ) (_ω : ObsSpace K C) (k' : K) (c' : C) : ℝ :=
    posteriorVar prior.cov₀ prior.σSq k' (N k') c'
  exact measurable_of_step_traj (fun s ω ↦ gpCOcbaCounts prior N₀ ω s)
    (fun N ω ↦ gpCOcbaChoice (μ_fn N ω) (v_fn N ω) N)
    N₀ (gpCOcbaCounts_zero prior N₀) (fun s ω ↦ gpCOcbaCounts_succ prior N₀ ω s)
    (fun N p ↦ measurableSet_gpCOcbaChoice_eq (μ := μ_fn N) (v := v_fn N)
      (fun k' c' ↦ measurable_posteriorMean_fixed prior N k' c')
      (fun _ _ ↦ measurable_const) N p) t k c
/-- Every coordinate `ω ↦ uninfGpCOcbaCounts σSq N₀ ω t k c` is measurable on `ObsSpace K C`. -/
theorem measurable_uninfGpCOcbaCounts {K C : Type*} [Fintype K] [Nontrivial K] [LinearOrder K]
    [Fintype C] [Nonempty C] [LinearOrder C] (σSq : K → C → ℝ) (N₀ : K → C → ℕ)
    (t : ℕ) (k : K) (c : C) :
    Measurable (fun ω : ObsSpace K C ↦ uninfGpCOcbaCounts σSq N₀ ω t k c) := by
  let μ_fn (N : K → C → ℕ) (ω : ObsSpace K C) (k' : K) (c' : C) : ℝ :=
    uninformativeMean (sampleSum ω N k') (N k') c'
  let v_fn (N : K → C → ℕ) (_ω : ObsSpace K C) (k' : K) (c' : C) : ℝ :=
    uninformativeVar σSq k' (N k') c'
  exact measurable_of_step_traj (fun s ω ↦ uninfGpCOcbaCounts σSq N₀ ω s)
    (fun N ω ↦ gpCOcbaChoice (μ_fn N ω) (v_fn N ω) N)
    N₀ (uninfGpCOcbaCounts_zero σSq N₀) (fun s ω ↦ uninfGpCOcbaCounts_succ σSq N₀ ω s)
    (fun N p ↦ measurableSet_gpCOcbaChoice_eq (μ := μ_fn N) (v := v_fn N)
      (fun k' c' ↦ by
        change Measurable (fun ω : ObsSpace K C ↦ uninformativeMean (sampleSum ω N k') (N k') c')
        simp_rw [uninformativeMean_def]; exact (measurable_sampleSum_fixed N k' c').div_const _)
      (fun _ _ ↦ measurable_const) N p) t k c
private lemma measurable_kgFactor_comp {Ω K C : Type*} [MeasurableSpace Ω]
    [Fintype K] [Nonempty K] [DecidableEq K] {μ : Ω → K → C → ℝ}
    (hμ : ∀ k' c', Measurable (fun ω ↦ μ ω k' c'))
    (covN : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K) (c c' : C) :
    Measurable (fun ω ↦ kgFactor (μ ω) covN σSq k c c') := by
  let m := Fintype.card K; let e : K ≃ Fin m := Fintype.equivFin K
  let s := kgStepScale covN σSq k c c'
  let f (x : Fin m → ℝ) (z : ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun k' : K ↦ if k' = k then x (e k) + s * z else x (e k'))
  let Φ (x : Fin m → ℝ) : ℝ :=
    (∫ z : ℝ, f x z ∂gaussianReal 0 1) - Finset.univ.sup' Finset.univ_nonempty fun k' ↦ x (e k')
  have hΦ_cont : Continuous Φ := by
    have h2 : Continuous (fun x : Fin m → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty (fun k' : K ↦ x (e k'))) :=
      (Finset.sup'_induction Finset.univ_nonempty (fun (k' : K) (x : Fin m → ℝ) ↦ x (e k'))
        (p := Continuous) (fun _ h1 _ h2 ↦ h1.max h2) (fun k' _ ↦ continuous_apply (e k'))).congr
          fun x ↦ Finset.sup'_apply Finset.univ_nonempty (fun k' y ↦ y (e k')) x
    suffices h1 : LipschitzWith 1 (fun x : Fin m → ℝ ↦ ∫ z : ℝ, f x z ∂gaussianReal 0 1) from
      h1.continuous.sub h2
    refine LipschitzWith.of_dist_le_mul fun x₂ x₁ ↦ ?_
    have hf_int : ∀ x : Fin m → ℝ, Integrable (f x) (gaussianReal 0 1) := fun x ↦
      integrable_sup'_kgBranch (fun (k' : K) (_ : C) ↦ x (e k')) s k c'
    have hle_dir : ∀ (u w : Fin m → ℝ) (z : ℝ), f u z - f w z ≤ dist u w := fun u w z ↦ by
      refine sub_le_iff_le_add.mpr (Finset.sup'_le _ _ fun k' _ ↦ ?_)
      have hle := Finset.le_sup'
        (fun k'' : K ↦ if k'' = k then w (e k) + s * z else w (e k'')) (Finset.mem_univ k')
      change (if k' = k then w (e k) + s * z else w (e k')) ≤ f w z at hle
      have hc : ∀ a : K, |u (e a) - w (e a)| ≤ dist u w := fun a ↦ by
        rw [← Real.dist_eq]; exact dist_le_pi_dist u w (e a)
      split_ifs at hle ⊢ <;> [linarith [abs_le.mp (hc k)]; linarith [abs_le.mp (hc k')]]
    have hpt : ∀ z : ℝ, |f x₂ z - f x₁ z| ≤ dist x₂ x₁ := fun z ↦
      abs_sub_le_iff.mpr ⟨hle_dir x₂ x₁ z, dist_comm x₁ x₂ ▸ hle_dir x₁ x₂ z⟩
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← integral_sub (hf_int x₂) (hf_int x₁)]
    calc |∫ z, (f x₂ z - f x₁ z) ∂gaussianReal 0 1|
        ≤ ∫ z, |f x₂ z - f x₁ z| ∂gaussianReal 0 1 := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z ↦ f x₂ z - f x₁ z)
      _ ≤ ∫ _z, dist x₂ x₁ ∂gaussianReal 0 1 :=
          integral_mono ((hf_int x₂).sub (hf_int x₁)).abs (integrable_const _) hpt
      _ = dist x₂ x₁ := by rw [integral_const, probReal_univ, one_smul]
  have hcomp : (fun ω ↦ kgFactor (μ ω) covN σSq k c c') =
      Φ ∘ (fun ω (i : Fin m) ↦ μ ω (e.symm i) c') := by ext ω; simp [Φ, f, kgFactor_def, s]
  rw [hcomp]; exact hΦ_cont.measurable.comp (Measurable.of_eval fun i ↦ hμ (e.symm i) c')

/-- Every coordinate `ω ↦ ikgCounts w prior N₀ ω t k c` is measurable on `ObsSpace K C`. -/
theorem measurable_ikgCounts {K C : Type*} [Fintype K] [Nonempty K] [LinearOrder K]
    [Fintype C] [Nonempty C] [LinearOrder C] (w : C → ℝ) (prior : GPPrior K C) (N₀ : K → C → ℕ)
    (t : ℕ) (k : K) (c : C) :
    Measurable (fun ω : ObsSpace K C ↦ ikgCounts w prior N₀ ω t k c) := by
  let μ_fn (N : K → C → ℕ) (ω : ObsSpace K C) (k' : K) (c' : C) : ℝ :=
    posteriorMean prior.μ₀ prior.cov₀ prior.σSq k' (N k') (sampleSum ω N k') c'
  let covN_fn (N : K → C → ℕ) (k' : K) : Matrix C C ℝ := posteriorCov prior.cov₀ prior.σSq k' (N k')
  refine measurable_of_step_traj (fun s ω ↦ ikgCounts w prior N₀ ω s)
    (fun N ω ↦ ikgChoice w (μ_fn N ω) (covN_fn N) prior.σSq)
    N₀ (ikgCounts_zero w prior N₀) (fun s ω ↦ ikgCounts_succ w prior N₀ ω s) (fun N p ↦ ?_) t k c
  have hikg_meas : ∀ (k' : K) (c' : C),
      Measurable (fun ω ↦ ikgFactor w (μ_fn N ω) (covN_fn N) prior.σSq k' c') := fun k' c' ↦ by
    simp_rw [ikgFactor_def]; exact Finset.measurable_sum _ fun c'' _ ↦
      (measurable_kgFactor_comp (fun a b ↦ measurable_posteriorMean_fixed prior N a b)
        (covN_fn N) prior.σSq k' c' c'').mul_const _
  have heq : {ω : ObsSpace K C | ikgChoice w (μ_fn N ω) (covN_fn N) prior.σSq = p} =
      (⋂ q : K × C, {ω | ikgFactor w (μ_fn N ω) (covN_fn N) prior.σSq q.1 q.2 ≤
        ikgFactor w (μ_fn N ω) (covN_fn N) prior.σSq p.1 p.2}) ∩
      (⋂ q : K × C, if toLex q < toLex p then
        {ω | ikgFactor w (μ_fn N ω) (covN_fn N) prior.σSq q.1 q.2 <
          ikgFactor w (μ_fn N ω) (covN_fn N) prior.σSq p.1 p.2} else Set.univ) := by
    ext ω; simp only [ikgChoice_eq_iff, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun q ↦ by split_ifs with hq <;> [exact h2 q hq; trivial]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun q hq ↦ ?_⟩⟩
    have h2q := h2 q; rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hq).elim] at h2q; exact h2q
  rw [heq]; refine MeasurableSet.inter
    (MeasurableSet.iInter fun q ↦ measurableSet_le (hikg_meas q.1 q.2) (hikg_meas p.1 p.2))
    (MeasurableSet.iInter fun q ↦ ?_)
  split_ifs <;> [exact measurableSet_lt (hikg_meas q.1 q.2) (hikg_meas p.1 p.2);
    exact MeasurableSet.univ]
end TrajectoryMeasurability

end Papers.arxiv_2201_07782
