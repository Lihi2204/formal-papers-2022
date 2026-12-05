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
public import Papers.arxiv_2205_01869.PortfolioValuation

/-!
# Pseudopolynomial-Time Dynamic Program for Heterogeneous Application Costs

Formalizes Section 4.3 (Eq. (22), Algorithm 3 , and Theorem "Validity of
Algorithm 3") of Max Kapur and Sung-Pil Hong, *The College Application Problem*
(`arXiv:2205.01869`, 2022-05-03, English branch). All declarations live in
`namespace Papers.arxiv_2205_01869`.

## Main declarations

* `costsDPValSorted`, `costsDPVal`: Bellman DP values `V[j, h]` in sorted utility order
  (`Tuple.sort t`), restricting inclusion to `g' ⟨j, hj⟩ ≤ h`.
* `costsDPValSorted_mono_idx`, `costsDPValSorted_mono_budget`, `costsDPValSorted_nonneg`,
  `costsDPValSorted_eq_max`: monotonicity, nonnegativity, and Bellman optimality.
* `costsDPBuildTable`, `costsDPBuildTable_getD`: bottom-up `(m + 1) × (H + 1)` list-of-rows DP
  lookup table matching `costsDPValSorted`.
* `costsDPBacktrack`, `costsDPTableBacktrack`, `ellisCostsDP`: Algorithm 3 backtracking and full
  sorted DP solver.
* `ellisCostsDP_val_eq`, `ellisCostsDP_isOptimalPortfolio`, `ellisCostsDP_isOptimalPortfolioRV`,
  `ellisCostsDPOps`, `ellisCostsDPOps_bound`: closed-form and `portfolioValRV` optimality and
  `O(Hm + m log m)` operation-count complexity bound.
* `section41Market_ellisCostsDP_budget_two`, `section41Market_ellisCostsDP_budget_three`,
  `section41Market_nonNested`, `unsortedMarket_ellisCostsDP_witness`: non-vacuity benchmarks.

## Source correspondence

* Section 4.3, Eq. (22): `costsDPValSorted`, `costsDPVal`, `costsDPValSorted_mono_idx`,
  `costsDPValSorted_mono_budget`, `costsDPValSorted_nonneg`, `costsDPValSorted_eq_max`.
* Algorithm 3: `costsDPBuildTable`, `costsDPBuildTable_getD`,
  `costsDPTableBacktrack`, `costsDPBacktrack`, `ellisCostsDP`.
* Theorem ("Validity of Algorithm 3"): `ellisCostsDP_val_eq`, `ellisCostsDP_isFeasiblePortfolio`,
  `ellisCostsDP_isOptimalPortfolio`, `ellisCostsDP_isOptimalPortfolioRV`, `ellisCostsDPOps`,
  `ellisCostsDPOps_bound`.
* Section 4.1 benchmark: `section41Market_ellisCostsDP_budget_two`,
  `section41Market_ellisCostsDP_budget_three`, `section41Market_nonNested`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_01869

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-! ### 1. Bellman Dynamic Programming Value Table (Eq. (22)) -/

section BellmanDP
variable {m : ℕ}

/-- Bellman DP value `V[j, h]` for sorted utilities `t'`, admission probabilities `f'`, and
integral costs `g'`, guarding `g' ⟨j, hj⟩ ≤ h` to represent `V[j - 1, h - g_j] = -\infty`
for `h < g_j`. -/
noncomputable def costsDPValSorted (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | j + 1, h =>
    if hj : j < m then
      let prev := costsDPValSorted t' f' g' j h
      if g' ⟨j, hj⟩ ≤ h then
        max prev
          ((1 - f' ⟨j, hj⟩) * costsDPValSorted t' f' g' j (h - g' ⟨j, hj⟩) +
            f' ⟨j, hj⟩ * t' ⟨j, hj⟩)
      else prev
    else costsDPValSorted t' f' g' j h

/-- Base value `V[0, h] = 0` for the empty school prefix. -/
@[simp, grind =]
theorem costsDPValSorted_zero (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) (h : ℕ) :
    costsDPValSorted t' f' g' 0 h = 0 := rfl
/-- Step recurrence equation for `costsDPValSorted` at index `j + 1`. -/
theorem costsDPValSorted_succ (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) (j h : ℕ) :
    costsDPValSorted t' f' g' (j + 1) h =
      if hj : j < m then
        let prev := costsDPValSorted t' f' g' j h
        if g' ⟨j, hj⟩ ≤ h then
          max prev ((1 - f' ⟨j, hj⟩) * costsDPValSorted t' f' g' j (h - g' ⟨j, hj⟩) +
            f' ⟨j, hj⟩ * t' ⟨j, hj⟩)
        else prev
      else costsDPValSorted t' f' g' j h := rfl
/-- Bellman update when `j < m` and school `⟨j, hj⟩` fits within budget `h`. -/
theorem costsDPValSorted_succ_of_le (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) {j h : ℕ}
    (hj : j < m) (hg : g' ⟨j, hj⟩ ≤ h) :
    costsDPValSorted t' f' g' (j + 1) h = max (costsDPValSorted t' f' g' j h)
      ((1 - f' ⟨j, hj⟩) * costsDPValSorted t' f' g' j (h - g' ⟨j, hj⟩) +
        f' ⟨j, hj⟩ * t' ⟨j, hj⟩) := by
  simp only [costsDPValSorted_succ, hj, ↓reduceDIte, hg, ↓reduceIte]
/-- Bellman update when `j < m` and school `⟨j, hj⟩` exceeds budget `h`. -/
theorem costsDPValSorted_succ_of_lt (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) {j h : ℕ}
    (hj : j < m) (hg : h < g' ⟨j, hj⟩) :
    costsDPValSorted t' f' g' (j + 1) h = costsDPValSorted t' f' g' j h := by
  simp only [costsDPValSorted_succ, hj, ↓reduceDIte, not_le_of_gt hg, ↓reduceIte]
/-- Stabilization of `costsDPValSorted` for prefix lengths `j ≥ m`. -/
theorem costsDPValSorted_succ_of_ge (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) {j : ℕ}
    (hj : m ≤ j) (h : ℕ) :
    costsDPValSorted t' f' g' (j + 1) h = costsDPValSorted t' f' g' j h := by
  simp only [costsDPValSorted_succ, not_lt_of_ge hj, ↓reduceDIte]

/-- Monotonicity of `costsDPValSorted` in one prefix-index step `j ↦ j + 1`. -/
theorem costsDPValSorted_mono_idx (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) (j h : ℕ) :
    costsDPValSorted t' f' g' j h ≤ costsDPValSorted t' f' g' (j + 1) h := by
  rw [costsDPValSorted_succ]; split_ifs <;> simp
/-- Monotonicity of `costsDPValSorted` with respect to the prefix length `j`. -/
theorem costsDPValSorted_mono_idx_le (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) {j₁ j₂ : ℕ}
    (hj : j₁ ≤ j₂) (h : ℕ) :
    costsDPValSorted t' f' g' j₁ h ≤ costsDPValSorted t' f' g' j₂ h :=
  monotone_nat_of_le_succ (fun k ↦ costsDPValSorted_mono_idx t' f' g' k h) hj
/-- Nonnegativity of `costsDPValSorted` for all prefix lengths and budgets. -/
theorem costsDPValSorted_nonneg (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) (j h : ℕ) :
    0 ≤ costsDPValSorted t' f' g' j h := by
  simpa using costsDPValSorted_mono_idx_le t' f' g' (Nat.zero_le j) h
/-- Monotonicity of `costsDPValSorted` with respect to budget `h` when `∀ i, f' i ≤ 1`. -/
theorem costsDPValSorted_mono_budget (t' : Fin m → ℝ) {f' : Fin m → ℝ} (hf' : ∀ i, f' i ≤ 1)
    (g' : Fin m → ℕ) (j : ℕ) : Monotone (costsDPValSorted t' f' g' j) := by
  intro h₁ h₂ hh
  induction j generalizing h₁ h₂ with
  | zero => simp
  | succ j ih =>
    by_cases hj : j < m
    · by_cases hg₁ : g' ⟨j, hj⟩ ≤ h₁
      · rw [costsDPValSorted_succ_of_le _ _ _ hj hg₁,
          costsDPValSorted_succ_of_le _ _ _ hj (hg₁.trans hh)]
        refine max_le_max (ih hh) ?_
        have hsub : costsDPValSorted t' f' g' j (h₁ - g' ⟨j, hj⟩) ≤
            costsDPValSorted t' f' g' j (h₂ - g' ⟨j, hj⟩) := ih (Nat.sub_le_sub_right hh _)
        linarith [mul_le_mul_of_nonneg_left hsub (sub_nonneg.mpr (hf' ⟨j, hj⟩))]
      · rw [costsDPValSorted_succ_of_lt _ _ _ hj (lt_of_not_ge hg₁)]
        exact (ih hh).trans (costsDPValSorted_mono_idx t' f' g' j h₂)
    · rw [costsDPValSorted_succ_of_ge _ _ _ (not_lt.mp hj),
        costsDPValSorted_succ_of_ge _ _ _ (not_lt.mp hj)]; exact ih hh

/-- Unsorted Bellman DP value `V[j, h]`, sorting schools in ascending order of `t`. -/
noncomputable def costsDPVal (t f : Fin m → ℝ) (g : Fin m → ℕ) (j h : ℕ) : ℝ :=
  let e := Tuple.sort t; costsDPValSorted (t ∘ e) (f ∘ e) (g ∘ e) j h
/-- Definitional formula for `costsDPVal`. -/
theorem costsDPVal_def (t f : Fin m → ℝ) (g : Fin m → ℕ) (j h : ℕ) :
    costsDPVal t f g j h =
      let e := Tuple.sort t; costsDPValSorted (t ∘ e) (f ∘ e) (g ∘ e) j h := rfl
/-- Base value `V[0, h] = 0` for `costsDPVal`. -/
@[simp, grind =] theorem costsDPVal_zero (t f : Fin m → ℝ) (g : Fin m → ℕ) (h : ℕ) :
    costsDPVal t f g 0 h = 0 := rfl

end BellmanDP

/-! ### 2. Bottom-Up Table Construction and Backtracking (Algorithm 3) -/

section Algorithm3
variable {m : ℕ}

/-- Computes row `j + 1` of length `H + 1` from `prevRow` in the DP lookup table. -/
noncomputable def costsDPStepRow (fj tj : ℝ) (gj H : ℕ) (prevRow : List ℝ) : List ℝ :=
  (List.range (H + 1)).map fun h ↦
    let prev := prevRow.getD h 0
    if gj ≤ h then max prev ((1 - fj) * prevRow.getD (h - gj) 0 + fj * tj) else prev
/-- Definitional formula for `costsDPStepRow`. -/
theorem costsDPStepRow_def (fj tj : ℝ) (gj H : ℕ) (prevRow : List ℝ) :
    costsDPStepRow fj tj gj H prevRow = (List.range (H + 1)).map fun h ↦
      let prev := prevRow.getD h 0
      if gj ≤ h then max prev ((1 - fj) * prevRow.getD (h - gj) 0 + fj * tj) else prev := rfl
private lemma costsDPStepRow_getD (fj tj : ℝ) (gj H : ℕ) (prevRow : List ℝ) {h : ℕ}
    (hh : h ≤ H) :
    (costsDPStepRow fj tj gj H prevRow).getD h 0 =
      let prev := prevRow.getD h 0
      if gj ≤ h then max prev ((1 - fj) * prevRow.getD (h - gj) 0 + fj * tj) else prev := by
  rw [costsDPStepRow_def, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hh)]; simp
/-- Bottom-up DP row accumulator producing rows `[row j, ..., row 0]` in reverse order. -/
noncomputable def costsDPBuildTableAux (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) (H : ℕ) :
    ℕ → List (List ℝ)
  | 0 => [List.replicate (H + 1) 0]
  | j + 1 =>
    let acc := costsDPBuildTableAux t' f' g' H j
    let prevRow := acc.headD (List.replicate (H + 1) 0)
    let nextRow :=
      if hj : j < m then costsDPStepRow (f' ⟨j, hj⟩) (t' ⟨j, hj⟩) (g' ⟨j, hj⟩) H prevRow
      else prevRow
    nextRow :: acc
/-- Explicit bottom-up `(m + 1) × (H + 1)` DP lookup table builder returning rows
`0, 1, ..., m` as a `List (List ℝ)`. -/
noncomputable def costsDPBuildTable (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) (H : ℕ) :
    List (List ℝ) :=
  (costsDPBuildTableAux t' f' g' H m).reverse
/-- Definitional formula for `costsDPBuildTable`. -/
theorem costsDPBuildTable_def (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) (H : ℕ) :
    costsDPBuildTable t' f' g' H = (costsDPBuildTableAux t' f' g' H m).reverse := rfl
private lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (k : ℕ) (d : α)
    (hk : k < l₁.length) : (l₁ ++ l₂).getD k d = l₁.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
private lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (k : ℕ) (d : α)
    (hk : l₁.length ≤ k) : (l₁ ++ l₂).getD k d = l₂.getD (k - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hk]

private lemma costsDPBuildTableAux_spec (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) (H j : ℕ) :
    (costsDPBuildTableAux t' f' g' H j).length = j + 1 ∧
      (∀ row ∈ costsDPBuildTableAux t' f' g' H j, row.length = H + 1) ∧
      (∀ d h, h ≤ H → ((costsDPBuildTableAux t' f' g' H j).headD d).getD h 0 =
        costsDPValSorted t' f' g' j h) ∧
      (∀ k ≤ j, ∀ h ≤ H,
        (((costsDPBuildTableAux t' f' g' H j).reverse).getD k []).getD h 0 =
          costsDPValSorted t' f' g' k h) := by
  induction j with
  | zero =>
    refine ⟨rfl, fun row hrow ↦ ?_, fun d h hh ↦ ?_, fun k hk h hh ↦ ?_⟩
    · simp only [costsDPBuildTableAux, List.mem_singleton] at hrow; subst hrow; simp
    · simp [costsDPBuildTableAux, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hh]
    · obtain rfl : k = 0 := Nat.le_zero.mp hk
      simp only [costsDPBuildTableAux, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.getD_cons_zero]
      simp [List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hh]
  | succ j ih =>
    rcases ih with ⟨hlen, hrows, hhead, hrev⟩
    let acc := costsDPBuildTableAux t' f' g' H j
    let prevRow := acc.headD (List.replicate (H + 1) 0)
    have hnext_len :
        (if hj : j < m then costsDPStepRow (f' ⟨j, hj⟩) (t' ⟨j, hj⟩) (g' ⟨j, hj⟩) H prevRow
          else prevRow).length = H + 1 := by
      split_ifs with hj
      · simp [costsDPStepRow]
      · cases hacc : acc with
        | nil => have hlen' : ([] : List (List ℝ)).length = j + 1 := hacc ▸ hlen; simp at hlen'
        | cons r rs =>
          simp only [prevRow, hacc, List.headD_cons]
          exact hrows r (show r ∈ acc from by rw [hacc]; exact List.mem_cons_self)
    have hnext_val : ∀ h ≤ H,
        (if hj : j < m then costsDPStepRow (f' ⟨j, hj⟩) (t' ⟨j, hj⟩) (g' ⟨j, hj⟩) H prevRow
          else prevRow).getD h 0 = costsDPValSorted t' f' g' (j + 1) h := fun h hh ↦ by
      by_cases hj : j < m
      · simp only [hj, ↓reduceDIte, costsDPStepRow_getD _ _ _ _ _ hh, costsDPValSorted_succ]
        rw [hhead _ h hh, hhead _ (h - g' ⟨j, hj⟩) ((Nat.sub_le h _).trans hh)]
      · simp only [hj, ↓reduceDIte, costsDPValSorted_succ_of_ge _ _ _ (not_lt.mp hj)]
        exact hhead _ h hh
    refine ⟨by simp [costsDPBuildTableAux, hlen], fun row hrow ↦ ?_,
      fun d h hh ↦ ?_, fun k hk h hh ↦ ?_⟩
    · rcases List.mem_cons.mp hrow with rfl | hmem; exacts [hnext_len, hrows row hmem]
    · simpa [costsDPBuildTableAux, acc, prevRow] using hnext_val h hh
    · simp only [costsDPBuildTableAux, List.reverse_cons]
      have hrev_len : acc.reverse.length = j + 1 := by simp [acc, hlen]
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · rw [list_getD_append_left _ _ _ _ (hrev_len ▸ hlt)]
        exact hrev k (Nat.lt_succ_iff.mp hlt) h hh
      · rw [list_getD_append_right _ _ _ _ hrev_len.le, hrev_len, Nat.sub_self,
          List.getD_cons_zero]
        simpa [acc, prevRow] using hnext_val h hh

/-- The table built by `costsDPBuildTable` has `m + 1` rows. -/
theorem costsDPBuildTable_length (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) (H : ℕ) :
    (costsDPBuildTable t' f' g' H).length = m + 1 := by
  rw [costsDPBuildTable_def, List.length_reverse]; exact (costsDPBuildTableAux_spec t' f' g' H m).1
/-- Every row of `costsDPBuildTable` has length `H + 1`. -/
theorem costsDPBuildTable_row_length (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) (H : ℕ)
    {row : List ℝ} (hrow : row ∈ costsDPBuildTable t' f' g' H) : row.length = H + 1 := by
  rw [costsDPBuildTable_def, List.mem_reverse] at hrow
  exact (costsDPBuildTableAux_spec t' f' g' H m).2.1 row hrow
/-- Total number of scalar entries stored in `costsDPBuildTable` is `(m + 1) * (H + 1)`. -/
theorem costsDPBuildTable_cellCount (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) (H : ℕ) :
    ((costsDPBuildTable t' f' g' H).map List.length).sum = (m + 1) * (H + 1) := by
  have hmap : (costsDPBuildTable t' f' g' H).map List.length = List.replicate (m + 1) (H + 1) :=
    List.eq_replicate_iff.mpr ⟨by simp [costsDPBuildTable_length], fun len hlen ↦ by
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hlen
      exact costsDPBuildTable_row_length t' f' g' H hrow⟩
  rw [hmap, List.sum_replicate, smul_eq_mul]
/-- Reading entry `(j, h)` from `costsDPBuildTable` recovers `costsDPValSorted t' f' g' j h`
for all `j ≤ m` and `h ≤ H`. -/
theorem costsDPBuildTable_getD (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) (H : ℕ)
    {j h : ℕ} (hj : j ≤ m) (hh : h ≤ H) :
    ((costsDPBuildTable t' f' g' H).getD j []).getD h 0 = costsDPValSorted t' f' g' j h := by
  rw [costsDPBuildTable_def]; exact (costsDPBuildTableAux_spec t' f' g' H m).2.2.2 j hj h hh

/-- Backtracking pass of Algorithm 3 reading from an explicit lookup table. -/
noncomputable def costsDPTableBacktrack (g' : Fin m → ℕ) (table : List (List ℝ)) :
    ℕ → ℕ → Finset (Fin m)
  | 0, _ => ∅
  | j + 1, h =>
    if hj : j < m then
      if (table.getD j []).getD h 0 < (table.getD (j + 1) []).getD h 0 then
        insert ⟨j, hj⟩ (costsDPTableBacktrack g' table j (h - g' ⟨j, hj⟩))
      else costsDPTableBacktrack g' table j h
    else costsDPTableBacktrack g' table j h
/-- Base case for `costsDPTableBacktrack`. -/
@[simp, grind =]
theorem costsDPTableBacktrack_zero (g' : Fin m → ℕ) (table : List (List ℝ)) (h : ℕ) :
    costsDPTableBacktrack g' table 0 h = ∅ := rfl
/-- Step recurrence for `costsDPTableBacktrack`. -/
theorem costsDPTableBacktrack_succ (g' : Fin m → ℕ) (table : List (List ℝ)) (j h : ℕ) :
    costsDPTableBacktrack g' table (j + 1) h =
      if hj : j < m then
        if (table.getD j []).getD h 0 < (table.getD (j + 1) []).getD h 0 then
          insert ⟨j, hj⟩ (costsDPTableBacktrack g' table j (h - g' ⟨j, hj⟩))
        else costsDPTableBacktrack g' table j h
      else costsDPTableBacktrack g' table j h := rfl

/-- Direct functional backtracking pass of Algorithm 3 using `costsDPValSorted`. -/
noncomputable def costsDPBacktrack (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) :
    ℕ → ℕ → Finset (Fin m)
  | 0, _ => ∅
  | j + 1, h =>
    if hj : j < m then
      if costsDPValSorted t' f' g' j h < costsDPValSorted t' f' g' (j + 1) h then
        insert ⟨j, hj⟩ (costsDPBacktrack t' f' g' j (h - g' ⟨j, hj⟩))
      else costsDPBacktrack t' f' g' j h
    else costsDPBacktrack t' f' g' j h
/-- Base case for `costsDPBacktrack`. -/
@[simp, grind =]
theorem costsDPBacktrack_zero (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) (h : ℕ) :
    costsDPBacktrack t' f' g' 0 h = ∅ := rfl
/-- Step recurrence for `costsDPBacktrack`. -/
theorem costsDPBacktrack_succ (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) (j h : ℕ) :
    costsDPBacktrack t' f' g' (j + 1) h =
      if hj : j < m then
        if costsDPValSorted t' f' g' j h < costsDPValSorted t' f' g' (j + 1) h then
          insert ⟨j, hj⟩ (costsDPBacktrack t' f' g' j (h - g' ⟨j, hj⟩))
        else costsDPBacktrack t' f' g' j h
      else costsDPBacktrack t' f' g' j h := rfl
private lemma costsDPBacktrack_take {t' f' : Fin m → ℝ} {g' : Fin m → ℕ} {j h : ℕ}
    (hj : j < m) (hlt : costsDPValSorted t' f' g' j h < costsDPValSorted t' f' g' (j + 1) h) :
    costsDPBacktrack t' f' g' (j + 1) h =
      insert ⟨j, hj⟩ (costsDPBacktrack t' f' g' j (h - g' ⟨j, hj⟩)) := by
  simp only [costsDPBacktrack_succ, hj, ↓reduceDIte, hlt, ↓reduceIte]
private lemma costsDPBacktrack_skip {t' f' : Fin m → ℝ} {g' : Fin m → ℕ} {j h : ℕ}
    (hj : j < m) (hle : costsDPValSorted t' f' g' (j + 1) h ≤ costsDPValSorted t' f' g' j h) :
    costsDPBacktrack t' f' g' (j + 1) h = costsDPBacktrack t' f' g' j h := by
  simp only [costsDPBacktrack_succ, hj, ↓reduceDIte, not_lt_of_ge hle, ↓reduceIte]
/-- Table-driven backtracking on `costsDPBuildTable` agrees with `costsDPBacktrack`. -/
theorem costsDPTableBacktrack_eq_costsDPBacktrack (t' f' : Fin m → ℝ) (g' : Fin m → ℕ)
    (H : ℕ) {j h : ℕ} (hj : j ≤ m) (hh : h ≤ H) :
    costsDPTableBacktrack g' (costsDPBuildTable t' f' g' H) j h =
      costsDPBacktrack t' f' g' j h := by
  induction j generalizing h with
  | zero => rfl
  | succ j ih =>
    have hjm : j < m := hj
    rw [costsDPTableBacktrack_succ, costsDPBacktrack_succ]
    simp only [hjm, ↓reduceDIte, costsDPBuildTable_getD t' f' g' H hjm.le hh,
      costsDPBuildTable_getD t' f' g' H hj hh]
    split_ifs
    · congr 1; exact ih hjm.le ((Nat.sub_le h _).trans hh)
    · exact ih hjm.le hh

/-- **Algorithm 3**: sorts schools in ascending order of utility `t` via
`Tuple.sort t`, builds the `(m + 1) × (H + 1)` DP table, backtracks from `(m, H)`, and maps the
selected sorted indices back to `Fin m`. -/
noncomputable def ellisCostsDP (t f : Fin m → ℝ) (g : Fin m → ℕ) (H : ℕ) : Finset (Fin m) :=
  let e := Tuple.sort t
  let table := costsDPBuildTable (t ∘ e) (f ∘ e) (g ∘ e) H
  (costsDPTableBacktrack (g ∘ e) table m H).map e.toEmbedding
/-- Definitional formula for `ellisCostsDP`. -/
theorem ellisCostsDP_def (t f : Fin m → ℝ) (g : Fin m → ℕ) (H : ℕ) :
    ellisCostsDP t f g H =
      let e := Tuple.sort t
      let table := costsDPBuildTable (t ∘ e) (f ∘ e) (g ∘ e) H
      (costsDPTableBacktrack (g ∘ e) table m H).map e.toEmbedding := rfl
/-- Equivalence between `ellisCostsDP` and functional backtracking `costsDPBacktrack`. -/
theorem ellisCostsDP_eq_backtrack (t f : Fin m → ℝ) (g : Fin m → ℕ) (H : ℕ) :
    ellisCostsDP t f g H =
      let e := Tuple.sort t; (costsDPBacktrack (t ∘ e) (f ∘ e) (g ∘ e) m H).map e.toEmbedding := by
  rw [ellisCostsDP_def]; dsimp only
  rw [costsDPTableBacktrack_eq_costsDPBacktrack _ _ _ H le_rfl le_rfl]

end Algorithm3

/-! ### 3. Bellman Optimality and Validity of Algorithm 3 -/

section Optimality
variable {m : ℕ}

private lemma costsDPBacktrack_subset_lt (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) (j h : ℕ) :
    ∀ i ∈ costsDPBacktrack t' f' g' j h, i.1 < j := by
  induction j generalizing h with
  | zero => simp
  | succ j ih =>
    intro i hi; rw [costsDPBacktrack_succ] at hi
    split_ifs at hi with hj
    · rcases Finset.mem_insert.mp hi with rfl | hi
      exacts [Nat.lt_succ_self _, Nat.lt_succ_of_lt (ih _ i hi)]
    · exact Nat.lt_succ_of_lt (ih _ i hi)
    · exact Nat.lt_succ_of_lt (ih _ i hi)

private lemma costsDPBacktrack_sum_le (t' f' : Fin m → ℝ) (g' : Fin m → ℕ) (j h : ℕ) :
    ∑ i ∈ costsDPBacktrack t' f' g' j h, g' i ≤ h := by
  induction j generalizing h with
  | zero => simp
  | succ j ih =>
    rw [costsDPBacktrack_succ]
    split_ifs with hj hlt
    · have hgk : g' ⟨j, hj⟩ ≤ h := by
        by_contra hlt_g; linarith [costsDPValSorted_succ_of_lt t' f' g' hj (lt_of_not_ge hlt_g)]
      have hnot : ⟨j, hj⟩ ∉ costsDPBacktrack t' f' g' j (h - g' ⟨j, hj⟩) := fun hm ↦
        (costsDPBacktrack_subset_lt t' f' g' j (h - g' ⟨j, hj⟩) ⟨j, hj⟩ hm).false
      rw [Finset.sum_insert hnot]; have ih' := ih (h - g' ⟨j, hj⟩); omega
    · exact ih h
    · exact ih h
private lemma portfolioVal_costsDPBacktrack {t' f' : Fin m → ℝ} (g' : Fin m → ℕ)
    (ht' : Monotone t') (j h : ℕ) :
    portfolioVal 0 t' f' (costsDPBacktrack t' f' g' j h) = costsDPValSorted t' f' g' j h := by
  induction j generalizing h with
  | zero => simp
  | succ j ih =>
    rw [costsDPBacktrack_succ]
    by_cases hj : j < m
    · simp only [hj, ↓reduceDIte]
      by_cases hlt : costsDPValSorted t' f' g' j h < costsDPValSorted t' f' g' (j + 1) h
      · simp only [hlt, ↓reduceIte]
        have hgk : g' ⟨j, hj⟩ ≤ h := by
          by_contra hlt_g; linarith [costsDPValSorted_succ_of_lt t' f' g' hj (lt_of_not_ge hlt_g)]
        have hnot : ⟨j, hj⟩ ∉ costsDPBacktrack t' f' g' j (h - g' ⟨j, hj⟩) := fun hm ↦
          (costsDPBacktrack_subset_lt t' f' g' j (h - g' ⟨j, hj⟩) ⟨j, hj⟩ hm).false
        have hle : ∀ i ∈ costsDPBacktrack t' f' g' j (h - g' ⟨j, hj⟩), t' i ≤ t' ⟨j, hj⟩ :=
          fun i hi ↦ ht' (Fin.le_def.mpr
            (costsDPBacktrack_subset_lt t' f' g' j (h - g' ⟨j, hj⟩) i hi).le)
        rw [portfolioVal_insert_of_le 0 t' f' hnot hle, ih (h - g' ⟨j, hj⟩),
          costsDPValSorted_succ_of_le _ _ _ hj hgk]
        rw [costsDPValSorted_succ_of_le _ _ _ hj hgk] at hlt
        exact (max_eq_right_iff.mpr (le_of_not_ge fun hge ↦ by
          rw [max_eq_left hge] at hlt; exact lt_irrefl _ hlt)).symm
      · simp only [hlt, ↓reduceIte, ih h]
        exact le_antisymm (costsDPValSorted_mono_idx t' f' g' j h) (not_lt.mp hlt)
    · simp only [hj, ↓reduceDIte, costsDPValSorted_succ_of_ge _ _ _ (not_lt.mp hj), ih h]
/-- Upper bound half of Bellman optimality: any portfolio using indices `< j` and cost `≤ h`
has valuation at most `costsDPValSorted t' f' g' j h` when `t'` is monotone and `f' ≤ 1`. -/
theorem portfolioVal_le_costsDPValSorted {t' f' : Fin m → ℝ} (g' : Fin m → ℕ)
    (ht' : Monotone t') (hf' : ∀ i, f' i ≤ 1) {j h : ℕ} {Y : Finset (Fin m)}
    (hY_idx : ∀ i ∈ Y, i.1 < j) (hY_cost : ∑ i ∈ Y, g' i ≤ h) :
    portfolioVal 0 t' f' Y ≤ costsDPValSorted t' f' g' j h := by
  induction j generalizing h Y with
  | zero =>
    have hYe : Y = ∅ := Finset.eq_empty_of_forall_notMem fun i hi ↦ Nat.not_lt_zero _ (hY_idx i hi)
    subst hYe; simp
  | succ j ih =>
    by_cases hj : j < m
    · let k : Fin m := ⟨j, hj⟩
      by_cases hk : k ∈ Y
      · let Y' := Y.erase k
        have hidx' : ∀ i ∈ Y', i.1 < j := fun i hi ↦ by
          have him := Finset.mem_erase.mp hi
          exact lt_of_le_of_ne (Nat.lt_succ_iff.mp (hY_idx i him.2)) fun heq ↦ him.1 (Fin.ext heq)
        have hsum : g' k + ∑ i ∈ Y', g' i = ∑ i ∈ Y, g' i := Finset.add_sum_erase Y g' hk
        have hgk : g' k ≤ h := by omega
        have hcost' : ∑ i ∈ Y', g' i ≤ h - g' k := by omega
        have hle : ∀ i ∈ Y', t' i ≤ t' k := fun i hi ↦ ht' (Fin.le_def.mpr (hidx' i hi).le)
        have hval : portfolioVal 0 t' f' Y = (1 - f' k) * portfolioVal 0 t' f' Y' + f' k * t' k :=
          by rw [← Finset.insert_erase hk,
            portfolioVal_insert_of_le 0 t' f' (Finset.notMem_erase k Y) hle]
        have hmul := mul_le_mul_of_nonneg_left (ih hidx' hcost') (sub_nonneg.mpr (hf' k))
        rw [hval, costsDPValSorted_succ_of_le _ _ _ hj hgk]; exact le_max_of_le_right (by linarith)
      · have hidx' : ∀ i ∈ Y, i.1 < j := fun i hi ↦
          lt_of_le_of_ne (Nat.lt_succ_iff.mp (hY_idx i hi))
            fun heq ↦ hk ((Fin.ext heq : i = k) ▸ hi)
        exact (ih hidx' hY_cost).trans (costsDPValSorted_mono_idx t' f' g' j h)
    · rw [costsDPValSorted_succ_of_ge _ _ _ (not_lt.mp hj)]
      exact ih (fun i hi ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp (hY_idx i hi)) fun heq ↦
        hj (heq ▸ i.isLt)) hY_cost

/-- Finset of portfolios using only sorted indices `< j` with total cost `≤ h`. -/
def feasiblePrefixPortfolios (g' : Fin m → ℕ) (j h : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun Y ↦ (∀ i ∈ Y, i.1 < j) ∧ ∑ i ∈ Y, g' i ≤ h)
/-- Membership criterion for `feasiblePrefixPortfolios`. -/
@[simp, grind =]
theorem mem_feasiblePrefixPortfolios_iff (g' : Fin m → ℕ) (j h : ℕ) (Y : Finset (Fin m)) :
    Y ∈ feasiblePrefixPortfolios g' j h ↔ (∀ i ∈ Y, i.1 < j) ∧ ∑ i ∈ Y, g' i ≤ h := by
  simp [feasiblePrefixPortfolios]
/-- Nonemptiness of the portfolio valuation image over `feasiblePrefixPortfolios`. -/
theorem feasiblePrefixPortfolios_image_nonempty (t' f' : Fin m → ℝ) (g' : Fin m → ℕ)
    (j h : ℕ) : ((feasiblePrefixPortfolios g' j h).image (portfolioVal 0 t' f')).Nonempty :=
  ⟨0, Finset.mem_image.mpr ⟨∅, by simp, portfolioVal_empty 0 t' f'⟩⟩

/-- `IsGreatest` formulation of Bellman optimality for `costsDPValSorted`. -/
theorem costsDPValSorted_isGreatest {t' f' : Fin m → ℝ} (g' : Fin m → ℕ)
    (ht' : Monotone t') (hf' : ∀ i, f' i ≤ 1) (j h : ℕ) :
    IsGreatest (portfolioVal 0 t' f' '' {Y : Finset (Fin m) |
        (∀ i ∈ Y, i.1 < j) ∧ ∑ i ∈ Y, g' i ≤ h})
      (costsDPValSorted t' f' g' j h) := by
  refine ⟨⟨costsDPBacktrack t' f' g' j h,
      ⟨costsDPBacktrack_subset_lt t' f' g' j h, costsDPBacktrack_sum_le t' f' g' j h⟩,
      portfolioVal_costsDPBacktrack g' ht' j h⟩, ?_⟩
  rintro v ⟨Y, ⟨hidx, hcost⟩, rfl⟩
  exact portfolioVal_le_costsDPValSorted g' ht' hf' hidx hcost

/-- **Bellman optimality (`costsDPValSorted_eq_max`)**: when `t'` is monotone and `f' ≤ 1`,
`costsDPValSorted t' f' g' j h` equals the maximum of `portfolioVal 0 t' f' Y` over
`feasiblePrefixPortfolios g' j h`. -/
theorem costsDPValSorted_eq_max {t' f' : Fin m → ℝ} (g' : Fin m → ℕ)
    (ht' : Monotone t') (hf' : ∀ i, f' i ≤ 1) (j h : ℕ) :
    costsDPValSorted t' f' g' j h =
      ((feasiblePrefixPortfolios g' j h).image (portfolioVal 0 t' f')).max'
        (feasiblePrefixPortfolios_image_nonempty t' f' g' j h) := by
  symm; rw [Finset.max'_eq_iff]
  refine ⟨Finset.mem_image.mpr ⟨costsDPBacktrack t' f' g' j h,
      (mem_feasiblePrefixPortfolios_iff g' j h _).mpr
        ⟨costsDPBacktrack_subset_lt t' f' g' j h, costsDPBacktrack_sum_le t' f' g' j h⟩,
      portfolioVal_costsDPBacktrack g' ht' j h⟩, ?_⟩
  intro v hv; obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hidx, hcost⟩ := (mem_feasiblePrefixPortfolios_iff g' j h Y).mp hY
  exact portfolioVal_le_costsDPValSorted g' ht' hf' hidx hcost

/-- Exact valuation of the portfolio returned by Algorithm 3 (`ellisCostsDP`). -/
theorem ellisCostsDP_val_eq (t f : Fin m → ℝ) (g : Fin m → ℕ) (H : ℕ) :
    portfolioVal 0 t f (ellisCostsDP t f g H) =
      costsDPValSorted (t ∘ Tuple.sort t) (f ∘ Tuple.sort t) (g ∘ Tuple.sort t) m H := by
  rw [ellisCostsDP_eq_backtrack]; dsimp only
  rw [← portfolioVal_comp_equiv (Tuple.sort t)]
  exact portfolioVal_costsDPBacktrack (g ∘ Tuple.sort t) (Tuple.monotone_sort t) m H
/-- Feasibility of the portfolio returned by Algorithm 3 (`ellisCostsDP`). -/
theorem ellisCostsDP_isFeasiblePortfolio (t f : Fin m → ℝ) (g : Fin m → ℕ) (H : ℕ) :
    IsFeasiblePortfolio (fun j ↦ (g j : ℝ)) (H : ℝ) (ellisCostsDP t f g H) := by
  rw [isFeasiblePortfolio_iff, ellisCostsDP_eq_backtrack]; dsimp only; rw [Finset.sum_map]
  exact_mod_cast costsDPBacktrack_sum_le (t ∘ Tuple.sort t) (f ∘ Tuple.sort t)
    (g ∘ Tuple.sort t) m H
/-- **Theorem (Validity of Algorithm 3, closed-form)**: whenever `∀ j, f j ≤ 1`,
`ellisCostsDP t f g H` is an optimal portfolio for `(0, t, f, g, H)`. -/
theorem ellisCostsDP_isOptimalPortfolio (t : Fin m → ℝ) {f : Fin m → ℝ} (hf : ∀ j, f j ≤ 1)
    (g : Fin m → ℕ) (H : ℕ) :
    IsOptimalPortfolio 0 t f (fun j ↦ (g j : ℝ)) (H : ℝ) (ellisCostsDP t f g H) := by
  rw [isOptimalPortfolio_iff]
  refine ⟨ellisCostsDP_isFeasiblePortfolio t f g H, fun Y hY ↦ ?_⟩
  rw [ellisCostsDP_val_eq]
  let e := Tuple.sort t; let Y' := Y.map e.symm.toEmbedding
  have hY'_map : Y'.map e.toEmbedding = Y := by ext i; simp [Y']
  rw [← hY'_map, ← portfolioVal_comp_equiv e 0 t f Y']; rw [isFeasiblePortfolio_iff] at hY
  have hcost_nat : ∑ i ∈ Y', (g ∘ e) i ≤ H := by
    have hcast : (∑ i ∈ Y', (g (e i) : ℝ)) ≤ (H : ℝ) := by simpa [Y', Finset.sum_map] using hY
    exact_mod_cast hcast
  exact portfolioVal_le_costsDPValSorted (g ∘ e) (Tuple.monotone_sort t)
    (fun i ↦ hf (e i)) (fun i _ ↦ i.isLt) hcost_nat
/-- **Theorem (Validity of Algorithm 3, probabilistic form)**: for independent Bernoulli
admissions `Z j ~ Ber(1, 0, f j)` and nonnegative utilities `0 ≤ t j`, `ellisCostsDP` produces
a feasible portfolio maximizing `portfolioValRV P 0 t Z`. -/
theorem ellisCostsDP_isOptimalPortfolioRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t : Fin m → ℝ} {f : Fin m → I} {Z : Fin m → Ω → ℝ}
    (hind : iIndepFun Z P) (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P)
    (ht : ∀ j, 0 ≤ t j) (g : Fin m → ℕ) (H : ℕ) :
    IsFeasiblePortfolio (fun j ↦ (g j : ℝ)) (H : ℝ)
        (ellisCostsDP t (fun j ↦ (f j : ℝ)) g H) ∧
      ∀ Y : Finset (Fin m), IsFeasiblePortfolio (fun j ↦ (g j : ℝ)) (H : ℝ) Y →
        portfolioValRV P 0 t Z Y ≤
          portfolioValRV P 0 t Z (ellisCostsDP t (fun j ↦ (f j : ℝ)) g H) := by
  have hopt := ellisCostsDP_isOptimalPortfolio t (fun j ↦ unitInterval.le_one (f j)) g H
  rw [isOptimalPortfolio_iff] at hopt
  refine ⟨hopt.1, fun Y hY ↦ ?_⟩
  rw [portfolioValRV_eq_portfolioVal hind hlaw le_rfl ht Y,
    portfolioValRV_eq_portfolioVal hind hlaw le_rfl ht (ellisCostsDP t (fun j ↦ (f j : ℝ)) g H)]
  exact hopt.2 Y hY

end Optimality

/-! ### 4. Explicit Operation Count and Complexity Bound -/

section Complexity

/-- Comparison/merge operation count for top-down merge sort on `n` elements. -/
def mergeSortOps : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => let k := (n + 2) / 2; mergeSortOps k + mergeSortOps (n + 2 - k) + (n + 2)
termination_by n => n
decreasing_by all_goals omega
/-- Definitional recursion equation for `mergeSortOps`. -/
theorem mergeSortOps_succ_succ (n : ℕ) :
    mergeSortOps (n + 2) =
      let k := (n + 2) / 2; mergeSortOps k + mergeSortOps (n + 2 - k) + (n + 2) := by
  rw [mergeSortOps]

private lemma mergeSortOps_le_mul_clog (n : ℕ) : mergeSortOps n ≤ n * Nat.clog 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [mergeSortOps]
    | 1 => simp [mergeSortOps]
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
      rw [mergeSortOps_succ_succ]; change mergeSortOps k + mergeSortOps r + N ≤ N * Nat.clog 2 N
      calc mergeSortOps k + mergeSortOps r + N
          ≤ k * (Nat.clog 2 N - 1) + r * (Nat.clog 2 N - 1) + N := by omega
        _ = N * Nat.clog 2 N := by
            rw [← add_mul, show k + r = N from by omega, ← mul_add_one, Nat.sub_add_cancel hc_pos]
private lemma clog_two_le_log_two_succ (n : ℕ) : Nat.clog 2 n ≤ Nat.log 2 (n + 1) + 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · exact ((Nat.clog_le_iff_le_pow (by norm_num)).mpr
        (Nat.lt_pow_succ_log_self (by norm_num) n).le).trans
      (Nat.add_le_add_right (Nat.log_mono_right (Nat.le_succ n)) 1)

/-- Explicit operation count for Algorithm 3 (`ellisCostsDP`): merge sort, `(m + 1) × (H + 1)`
DP table construction, and `m`-step backtracking (returning `0` when `m = 0`). -/
def ellisCostsDPOps (m H : ℕ) : ℕ :=
  if m = 0 then 0 else mergeSortOps m + (m + 1) * (H + 1) + m
/-- Definitional formula for `ellisCostsDPOps`. -/
theorem ellisCostsDPOps_def (m H : ℕ) :
    ellisCostsDPOps m H = if m = 0 then 0 else mergeSortOps m + (m + 1) * (H + 1) + m := rfl
/-- **`O(Hm + m log m)` operation-count complexity bound** for Algorithm 3 (`ellisCostsDP`). -/
theorem ellisCostsDPOps_bound (m H : ℕ) :
    ellisCostsDPOps m H ≤ 4 * H * m + 4 * m * (Nat.log 2 (m + 1) + 1) := by
  rw [ellisCostsDPOps_def]
  split_ifs with hm
  · subst hm; simp
  · have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hsort : mergeSortOps m ≤ m * (Nat.log 2 (m + 1) + 1) :=
      (mergeSortOps_le_mul_clog m).trans (Nat.mul_le_mul_left m (clog_two_le_log_two_succ m))
    have hm_le_log : m ≤ m * (Nat.log 2 (m + 1) + 1) :=
      Nat.le_mul_of_pos_right m (Nat.le_add_left 1 _)
    by_cases hH : H = 0
    · subst hH; have hmul : (m + 1) * (0 + 1) ≤ 2 * m := by omega
      linarith
    · have hH_pos : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr hH
      have htable : (m + 1) * (H + 1) ≤ 4 * H * m := by
        nlinarith [Nat.le_mul_of_pos_left m hH_pos, Nat.le_mul_of_pos_right H hm_pos,
          Nat.mul_pos hH_pos hm_pos]
      linarith

end Complexity

/-! ### 5. Concrete Non-Vacuity Benchmarks (Section 4.1 Non-Nested Market) -/

section Benchmarks

private lemma section41_sort_eq : Tuple.sort (![1, 1, 219] : Fin 3 → ℝ) = Equiv.refl _ :=
  Tuple.sort_eq_refl_iff_monotone.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num
private lemma section41_dp_vals :
    let t : Fin 3 → ℝ := ![1, 1, 219]; let f : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
    let g : Fin 3 → ℕ := ![1, 1, 3]
    costsDPValSorted t f g 1 0 = 0 ∧ costsDPValSorted t f g 1 1 = 1 / 2 ∧
      costsDPValSorted t f g 1 2 = 1 / 2 ∧ costsDPValSorted t f g 1 3 = 1 / 2 ∧
      costsDPValSorted t f g 2 0 = 0 ∧ costsDPValSorted t f g 2 2 = 3 / 4 ∧
      costsDPValSorted t f g 2 3 = 3 / 4 ∧ costsDPValSorted t f g 3 2 = 3 / 4 ∧
      costsDPValSorted t f g 3 3 = 219 / 2 := by
  intro t f g
  have h10 : costsDPValSorted t f g 1 0 = 0 := by
    rw [costsDPValSorted_succ_of_lt _ _ _ (by norm_num) (by norm_num [g]), costsDPValSorted_zero]
  have h1pos : ∀ h, 1 ≤ h → costsDPValSorted t f g 1 h = 1 / 2 := fun h hh ↦ by
    rw [costsDPValSorted_succ_of_le _ _ _ (by norm_num) (by simpa [g] using hh),
      costsDPValSorted_zero, costsDPValSorted_zero]; norm_num [t, f]
  have h20 : costsDPValSorted t f g 2 0 = 0 := by
    rw [costsDPValSorted_succ_of_lt _ _ _ (by norm_num) (by norm_num [g]), h10]
  have h22 : costsDPValSorted t f g 2 2 = 3 / 4 := by
    rw [costsDPValSorted_succ_of_le _ _ _ (by norm_num) (by norm_num [g]),
      show 2 - g ⟨1, by norm_num⟩ = 1 from by norm_num [g], h1pos 2 (by omega),
      h1pos 1 le_rfl]; norm_num [t, f]
  have h23 : costsDPValSorted t f g 2 3 = 3 / 4 := by
    rw [costsDPValSorted_succ_of_le _ _ _ (by norm_num) (by norm_num [g]),
      show 3 - g ⟨1, by norm_num⟩ = 2 from by norm_num [g], h1pos 3 (by omega),
      h1pos 2 (by omega)]; norm_num [t, f]
  exact ⟨h10, h1pos 1 le_rfl, h1pos 2 (by omega), h1pos 3 (by omega), h20, h22, h23,
    by rw [costsDPValSorted_succ_of_lt _ _ _ (by norm_num) (by norm_num [g]), h22],
    by rw [costsDPValSorted_succ_of_le _ _ _ (by norm_num) (by norm_num [g]),
        show 3 - g ⟨2, by norm_num⟩ = 0 from by norm_num [g], h23, h20]; norm_num [t, f]⟩

/-- **Section 4.1 benchmark at `H = 2`**: on `f = (1/2, 1/2, 1/2)`, `t = (1, 1, 219)`,
`g = (1, 1, 3)`, `ellisCostsDP` returns `{0, 1}` with valuation `3 / 4` and is optimal
(in both closed-form and random-utility `portfolioValRV`). -/
theorem section41Market_ellisCostsDP_budget_two :
    let t : Fin 3 → ℝ := ![1, 1, 219]
    let f : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
    let g : Fin 3 → ℕ := ![1, 1, 3]
    ellisCostsDP t f g 2 = {0, 1} ∧ portfolioVal 0 t f (ellisCostsDP t f g 2) = 3 / 4 ∧
      IsOptimalPortfolio 0 t f (fun j ↦ (g j : ℝ)) 2 (ellisCostsDP t f g 2) ∧
      let fI : Fin 3 → I := fun _ ↦ ⟨1 / 2, by norm_num⟩
      ∀ Y : Finset (Fin 3), IsFeasiblePortfolio (fun j ↦ (g j : ℝ)) 2 Y →
        portfolioValRV (canonicalMarketMeasure fI) 0 t (fun j ω ↦ ω j) Y ≤
          portfolioValRV (canonicalMarketMeasure fI) 0 t (fun j ω ↦ ω j)
            (ellisCostsDP t (fun j ↦ (fI j : ℝ)) g 2) := by
  intro t f g; obtain ⟨_, h11, h12, _, _, h22, _, h32, _⟩ := section41_dp_vals
  have hdp : ellisCostsDP t f g 2 = {0, 1} := by
    rw [ellisCostsDP_eq_backtrack, section41_sort_eq]
    simp only [Equiv.refl_toEmbedding, Equiv.coe_refl, Finset.map_refl]
    change costsDPBacktrack t f g 3 2 = {0, 1}
    rw [costsDPBacktrack_skip (by omega) (by linarith),
      costsDPBacktrack_take (by omega) (by linarith),
      show 2 - g ⟨1, by omega⟩ = 1 from by norm_num [g],
      costsDPBacktrack_take (by omega) (by rw [costsDPValSorted_zero]; linarith),
      costsDPBacktrack_zero]; ext i; fin_cases i <;> simp
  refine ⟨hdp, ?_, ?_, ?_⟩
  · rw [hdp, show ({0, 1} : Finset (Fin 3)) = insert 1 {0} from by ext i; fin_cases i <;> simp,
      portfolioVal_insert_of_le 0 _ _ (by simp) (fun j hj ↦ by
        simp only [Finset.mem_singleton] at hj; subst hj; norm_num [t]),
      portfolioVal_singleton]; norm_num [t, f]
  · exact ellisCostsDP_isOptimalPortfolio t (fun j ↦ by fin_cases j <;> norm_num [f]) g 2
  · intro fI Y hY
    exact (ellisCostsDP_isOptimalPortfolioRV (iIndepFun_eval_canonicalMarketMeasure fI)
      (hasLaw_eval_canonicalMarketMeasure fI) (fun j ↦ by fin_cases j <;> norm_num [t]) g 2).2
      Y hY

/-- **Section 4.1 benchmark at `H = 3`**: on the same market, `ellisCostsDP` returns `{2}` with
valuation `219 / 2` and is optimal in both closed-form and random-utility `portfolioValRV`. -/
theorem section41Market_ellisCostsDP_budget_three :
    let t : Fin 3 → ℝ := ![1, 1, 219]
    let f : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
    let g : Fin 3 → ℕ := ![1, 1, 3]
    ellisCostsDP t f g 3 = {2} ∧ portfolioVal 0 t f (ellisCostsDP t f g 3) = 219 / 2 ∧
      IsOptimalPortfolio 0 t f (fun j ↦ (g j : ℝ)) 3 (ellisCostsDP t f g 3) ∧
      let fI : Fin 3 → I := fun _ ↦ ⟨1 / 2, by norm_num⟩
      ∀ Y : Finset (Fin 3), IsFeasiblePortfolio (fun j ↦ (g j : ℝ)) 3 Y →
        portfolioValRV (canonicalMarketMeasure fI) 0 t (fun j ω ↦ ω j) Y ≤
          portfolioValRV (canonicalMarketMeasure fI) 0 t (fun j ω ↦ ω j)
            (ellisCostsDP t (fun j ↦ (fI j : ℝ)) g 3) := by
  intro t f g; obtain ⟨h10, _, _, _, h20, _, h23, _, h33⟩ := section41_dp_vals
  have hdp : ellisCostsDP t f g 3 = {2} := by
    rw [ellisCostsDP_eq_backtrack, section41_sort_eq]
    simp only [Equiv.refl_toEmbedding, Equiv.coe_refl, Finset.map_refl]
    change costsDPBacktrack t f g 3 3 = {2}
    rw [costsDPBacktrack_take (by omega) (by linarith),
      show 3 - g ⟨2, by omega⟩ = 0 from by norm_num [g],
      costsDPBacktrack_skip (by omega) (by linarith),
      costsDPBacktrack_skip (by omega) (by rw [costsDPValSorted_zero]; linarith),
      costsDPBacktrack_zero]; rfl
  refine ⟨hdp, ?_, ?_, ?_⟩
  · rw [hdp, portfolioVal_singleton]; norm_num [t, f]
  · exact ellisCostsDP_isOptimalPortfolio t (fun j ↦ by fin_cases j <;> norm_num [f]) g 3
  · intro fI Y hY
    exact (ellisCostsDP_isOptimalPortfolioRV (iIndepFun_eval_canonicalMarketMeasure fI)
      (hasLaw_eval_canonicalMarketMeasure fI) (fun j ↦ by fin_cases j <;> norm_num [t]) g 3).2
      Y hY

/-- Non-nestedness of Section 4.1 optimal portfolios: the budget-2 optimum `{0, 1}` is not a
subset of the budget-3 optimum `{2}`. -/
theorem section41Market_nonNested :
    let t : Fin 3 → ℝ := ![1, 1, 219]
    let f : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
    let g : Fin 3 → ℕ := ![1, 1, 3]
    ¬ (ellisCostsDP t f g 2 ⊆ ellisCostsDP t f g 3) := by
  intro t f g hsub
  rw [section41Market_ellisCostsDP_budget_two.1, section41Market_ellisCostsDP_budget_three.1]
    at hsub
  have h0 : (0 : Fin 3) ∈ ({2} : Finset (Fin 3)) := hsub (by simp); simp at h0

/-- Unsorted non-vacuity benchmark exercising `Tuple.sort` on a non-monotone tuple
`t = ![219, 1]`, `f = ![1 / 2, 1 / 2]`, `g = ![3, 1]` at budgets `2` and `3`. -/
theorem unsortedMarket_ellisCostsDP_witness :
    let t : Fin 2 → ℝ := ![219, 1]
    let f : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let g : Fin 2 → ℕ := ![3, 1]
    ellisCostsDP t f g 2 = {1} ∧ ellisCostsDP t f g 3 = {0} := by
  intro t f g
  have hsort : Tuple.sort t = Equiv.swap 0 1 := by
    symm; rw [Tuple.eq_sort_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j hij heq ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [t]
    · fin_cases i <;> fin_cases j <;> simp at hij heq <;> norm_num [t] at heq <;> exact le_rfl
  let t' := t ∘ Equiv.swap 0 1; let f' := f ∘ Equiv.swap 0 1; let g' := g ∘ Equiv.swap 0 1
  have hv10 : costsDPValSorted t' f' g' 1 0 = 0 := by
    rw [costsDPValSorted_succ_of_lt _ _ _ (by norm_num) (by norm_num [g', g]),
      costsDPValSorted_zero]
  have hv1pos : ∀ h, 1 ≤ h → costsDPValSorted t' f' g' 1 h = 1 / 2 := fun h hh ↦ by
    rw [costsDPValSorted_succ_of_le _ _ _ (by norm_num) (by simpa [g', g] using hh),
      costsDPValSorted_zero, costsDPValSorted_zero]; norm_num [t', f', t, f]
  have hv22 : costsDPValSorted t' f' g' 2 2 = 1 / 2 := by
    rw [costsDPValSorted_succ_of_lt _ _ _ (by norm_num) (by norm_num [g', g]), hv1pos 2 (by omega)]
  have hv23 : costsDPValSorted t' f' g' 2 3 = 219 / 2 := by
    rw [costsDPValSorted_succ_of_le _ _ _ (by norm_num) (by norm_num [g', g]),
      show 3 - g' ⟨1, by norm_num⟩ = 0 from by norm_num [g', g], hv1pos 3 (by omega), hv10]
    norm_num [t', f', t, f]
  refine ⟨?_, ?_⟩
  · rw [ellisCostsDP_eq_backtrack, hsort]
    change (costsDPBacktrack t' f' g' 2 2).map (Equiv.swap (0 : Fin 2) 1).toEmbedding = {1}
    rw [costsDPBacktrack_skip (by omega) (by linarith [hv1pos 2 (by omega)]),
      costsDPBacktrack_take (by omega)
        (by rw [costsDPValSorted_zero]; linarith [hv1pos 2 (by omega)]),
      costsDPBacktrack_zero]; ext i; fin_cases i <;> simp
  · rw [ellisCostsDP_eq_backtrack, hsort]
    change (costsDPBacktrack t' f' g' 2 3).map (Equiv.swap (0 : Fin 2) 1).toEmbedding = {0}
    rw [costsDPBacktrack_take (by omega) (by linarith [hv1pos 3 (by omega)]),
      show 3 - g' ⟨1, by omega⟩ = 0 from by norm_num [g', g],
      costsDPBacktrack_skip (by omega) (by rw [costsDPValSorted_zero]; linarith),
      costsDPBacktrack_zero]; ext i; fin_cases i <;> simp

end Benchmarks

end Papers.arxiv_2205_01869
