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
public import Papers.arxiv_2205_01869.FPTASGrid
public import Papers.arxiv_2205_01869.PortfolioValuation

/-!
# Fully Polynomial-Time Approximation Scheme for Heterogeneous Application Costs

Formalizes Section 4.4 (Algorithm 4  and Theorem "Validity of Algorithm 4") and
the binary fixed-point integer-scaling variant from Section 5.1 of Max Kapur and Sung-Pil Hong,
*The College Application Problem* (`arXiv:2205.01869`, 2022-05-03, English branch). All
declarations live in `namespace Papers.arxiv_2205_01869`.

## Main declarations

* `fptasBuildTable`, `fptasBuildTable_getD`, `fptasBestIdx`, `fptasTableBacktrack`,
  `fptasBacktrack`, `fptasKStar`, `ellisFPTAS`: bottom-up table, backtracking, and Algorithm 4.
* `ellisFPTAS_isFeasiblePortfolio`, `kstar_mul_step_le_portfolioVal`, `rounded_portfolio_le`,
  `ellisFPTAS_approx`, `ellisFPTAS_approxRV`: feasibility and `(1 - ε)`-optimality bounds.
* `fptasMergeSortOps`, `ellisFPTASOps`, `ellisFPTASOps_bound`, `fptasBuildTable_cellCount_bound`:
  explicit `O(m^3 / ε)` time (`≤ 35 * m^3 / ε`) and space bounds.
* `fptasKStarBinary`, `ellisFPTASBinary`, `ellisFPTASBinary_isFeasiblePortfolio`,
  `ellisFPTASBinary_approx`, `ellisFPTASBinary_approxRV`, `ellisFPTASBinaryOps`,
  `ellisFPTASBinaryOps_bound`: Section 5.1 base-2 binary fixed-point FPTAS variant
  (`≤ 11 * m^3 / ε`).
* `section41Market_ellisFPTAS_budget_three`, `section41Market_pruned_ellisFPTAS_budget_two`,
  `section41Market_unpruned_budget_two_sharpness`, `unsortedMarket_ellisFPTAS_witness`,
  `unsortedMarket_ellisFPTASBinary_witness`: non-vacuity and sharpness benchmarks.

## Source correspondence

* Algorithm 4: `fptasBuildTable`, `fptasBuildTable_getD`, `fptasBestIdx`,
  `fptasTableBacktrack`, `fptasBacktrack`, `fptasTableBacktrack_eq_fptasBacktrack`, `ellisFPTAS`.
* Validity theorem: `ellisFPTAS_isFeasiblePortfolio`, `kstar_mul_step_le_portfolioVal`,
  `rounded_portfolio_le`, `ellisFPTAS_approx`, `ellisFPTAS_approxRV`, `ellisFPTASOps_bound`,
  `fptasBuildTable_cellCount_bound`.
* Section 5.1 binary variant (line 1656): `fptasKStarBinary`, `ellisFPTASBinary`,
  `ellisFPTASBinary_isFeasiblePortfolio`, `ellisFPTASBinary_approx`, `ellisFPTASBinary_approxRV`,
  `ellisFPTASBinaryOps`, `ellisFPTASBinaryOps_bound`, `unsortedMarket_ellisFPTASBinary_witness`.

## Formalization Notes

None for the theorem statement; minor presentation notes: (1) grid size is
`\lfloor \bar U \cdot 10^P \rfloor + 1 \le \bar U \cdot 10^P + 1` (requiring the floor when
`\bar U \cdot 10^P \notin \mathbb{N}`); (2) Algorithm 4 prints `H \in (0, \infty)^m` for scalar
`H \in (0, \infty)`; (3) `v'(\mathcal{W}) \le v(\mathcal{W})` holds without additive loss because
`\Delta_j(v)` is rounded down.
-/

@[expose] public section

namespace Papers.arxiv_2205_01869

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-! ### 3. Bottom-Up Table Construction, Backtracking, and Algorithm 4 -/

section Algorithm4
variable {m : ℕ}

/-- Computes row `j + 1` of length `K + 1` from `prevRow` in the FPTAS DP lookup table. -/
noncomputable def fptasStepRow (tj fj gj s : ℝ) (K : ℕ)
    (prevRow : List (WithTop ℝ)) : List (WithTop ℝ) :=
  (List.range (K + 1)).map fun (k : ℕ) ↦
    if k = 0 then (0 : WithTop ℝ) else if tj < (k : ℝ) * s then ⊤
    else min (prevRow.getD k ⊤) ((gj : WithTop ℝ) + prevRow.getD (fptasPrevIdx s tj fj k) ⊤)
/-- Definitional formula for `fptasStepRow`. -/
theorem fptasStepRow_def (tj fj gj s : ℝ) (K : ℕ) (prevRow : List (WithTop ℝ)) :
    fptasStepRow tj fj gj s K prevRow = (List.range (K + 1)).map fun (k : ℕ) ↦
      if k = 0 then (0 : WithTop ℝ) else if tj < (k : ℝ) * s then ⊤
      else min (prevRow.getD k ⊤) ((gj : WithTop ℝ) + prevRow.getD (fptasPrevIdx s tj fj k) ⊤) :=
  rfl
private lemma fptasStepRow_getD (tj fj gj s : ℝ) (K : ℕ) (prevRow : List (WithTop ℝ)) {k : ℕ}
    (hk : k ≤ K) : (fptasStepRow tj fj gj s K prevRow).getD k ⊤ =
      if k = 0 then (0 : WithTop ℝ) else if tj < (k : ℝ) * s then ⊤
      else min (prevRow.getD k ⊤) ((gj : WithTop ℝ) + prevRow.getD (fptasPrevIdx s tj fj k) ⊤) := by
  rw [fptasStepRow_def, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hk)]; simp

/-- Bottom-up DP row accumulator producing rows `[row j, ..., row 0]` in reverse order. -/
noncomputable def fptasBuildTableAux (t' f' g' : Fin m → ℝ) (s : ℝ) (K : ℕ) :
    ℕ → List (List (WithTop ℝ))
  | 0 => [(0 : WithTop ℝ) :: List.replicate K (⊤ : WithTop ℝ)]
  | j + 1 =>
    let acc := fptasBuildTableAux t' f' g' s K j
    let prevRow := acc.headD ((0 : WithTop ℝ) :: List.replicate K (⊤ : WithTop ℝ))
    (if hj : j < m then fptasStepRow (t' ⟨j, hj⟩) (f' ⟨j, hj⟩) (g' ⟨j, hj⟩) s K prevRow
      else prevRow) :: acc
/-- Explicit bottom-up `(m + 1) × (K + 1)` FPTAS DP lookup table builder returning rows
`0, 1, ..., m` as a `List (List (WithTop ℝ))`. -/
noncomputable def fptasBuildTable (t' f' g' : Fin m → ℝ) (s : ℝ) (K : ℕ) :
    List (List (WithTop ℝ)) := (fptasBuildTableAux t' f' g' s K m).reverse
/-- Definitional formula for `fptasBuildTable`. -/
theorem fptasBuildTable_def (t' f' g' : Fin m → ℝ) (s : ℝ) (K : ℕ) :
    fptasBuildTable t' f' g' s K = (fptasBuildTableAux t' f' g' s K m).reverse := rfl

private lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (k : ℕ) (d : α)
    (hk : k < l₁.length) : (l₁ ++ l₂).getD k d = l₁.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
private lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (k : ℕ) (d : α)
    (hk : l₁.length ≤ k) : (l₁ ++ l₂).getD k d = l₂.getD (k - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hk]

private lemma fptasBuildTableAux_shape (t' f' g' : Fin m → ℝ) (s : ℝ) (K j : ℕ) :
    (fptasBuildTableAux t' f' g' s K j).length = j + 1 ∧
      (∀ row ∈ fptasBuildTableAux t' f' g' s K j, row.length = K + 1) := by
  induction j with
  | zero =>
    refine ⟨rfl, fun row hr ↦ ?_⟩
    simp only [fptasBuildTableAux, List.mem_singleton] at hr; subst hr; simp
  | succ j ih =>
    rcases ih with ⟨hlen, hrows⟩; let acc := fptasBuildTableAux t' f' g' s K j
    let prevRow := acc.headD ((0 : WithTop ℝ) :: List.replicate K (⊤ : WithTop ℝ))
    have hnext_len : (if hj : j < m then fptasStepRow (t' ⟨j, hj⟩) (f' ⟨j, hj⟩)
        (g' ⟨j, hj⟩) s K prevRow else prevRow).length = K + 1 := by
      split_ifs
      · simp [fptasStepRow]
      · cases hacc : acc with
        | nil => have h' : ([] : List (List (WithTop ℝ))).length = j + 1 := hacc ▸ hlen; simp at h'
        | cons r _ =>
          simp only [prevRow, hacc, List.headD_cons]
          exact hrows r (by change r ∈ acc; rw [hacc]; exact List.mem_cons_self)
    exact ⟨by simp [fptasBuildTableAux, hlen], fun row hr ↦
      (List.mem_cons.mp hr).elim (fun h ↦ h ▸ hnext_len) (hrows row)⟩

private lemma fptasBuildTableAux_spec (t' : Fin m → ℝ) {f' : Fin m → ℝ}
    (hf' : ∀ i, 0 ≤ f' i ∧ f' i ≤ 1) (g' : Fin m → ℝ) {s : ℝ} (hs : 0 < s) (K j : ℕ) :
    (∀ d k, k ≤ K → ((fptasBuildTableAux t' f' g' s K j).headD d).getD k ⊤ =
        fptasCostSorted t' f' g' s j k) ∧
      (∀ r ≤ j, ∀ k ≤ K,
        (((fptasBuildTableAux t' f' g' s K j).reverse).getD r []).getD k ⊤ =
          fptasCostSorted t' f' g' s r k) := by
  induction j with
  | zero =>
    have hrow0 : ∀ k ≤ K, ((0 : WithTop ℝ) :: List.replicate K (⊤ : WithTop ℝ)).getD k ⊤ =
        fptasCostSorted t' f' g' s 0 k := fun k hk ↦ by
      cases k with
      | zero => simp
      | succ k => simp [List.getD_eq_getElem?_getD, Nat.lt_of_succ_le hk]
    exact ⟨fun _ k hk ↦ by simpa [fptasBuildTableAux] using hrow0 k hk, fun r hr k hk ↦ by
      obtain rfl : r = 0 := Nat.le_zero.mp hr; simpa [fptasBuildTableAux] using hrow0 k hk⟩
  | succ j ih =>
    rcases ih with ⟨hhead, hrev⟩; let acc := fptasBuildTableAux t' f' g' s K j
    let prevRow := acc.headD ((0 : WithTop ℝ) :: List.replicate K (⊤ : WithTop ℝ))
    have hnext_val : ∀ k ≤ K, (if hj : j < m then fptasStepRow (t' ⟨j, hj⟩) (f' ⟨j, hj⟩)
        (g' ⟨j, hj⟩) s K prevRow else prevRow).getD k ⊤ =
        fptasCostSorted t' f' g' s (j + 1) k := fun k hk ↦ by
      by_cases hj : j < m
      · simp only [hj, ↓reduceDIte, fptasStepRow_getD _ _ _ _ _ _ hk]
        cases k with
        | zero => simp
        | succ k =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          by_cases hlt : t' ⟨j, hj⟩ < ((k + 1 : ℕ) : ℝ) * s
          · simp only [hlt, ↓reduceIte, fptasCostSorted_succ_of_lt t' f' g' s hj hlt]
          · have hle : ((k + 1 : ℕ) : ℝ) * s ≤ t' ⟨j, hj⟩ := not_lt.mp hlt
            simp only [hlt, ↓reduceIte, fptasCostSorted_succ_of_le t' f' g' s hj hle]
            rw [hhead _ (k + 1) hk,
              hhead _ _ ((fptasPrevIdx_le hs (hf' ⟨j, hj⟩).1 (hf' ⟨j, hj⟩).2 hle).trans hk)]
      · simp only [hj, ↓reduceDIte, fptasCostSorted_succ_of_ge t' f' g' s (not_lt.mp hj)]
        exact hhead _ k hk
    refine ⟨fun _ k hk ↦ by simpa [fptasBuildTableAux, acc, prevRow] using hnext_val k hk,
      fun r hr k hk ↦ ?_⟩
    simp only [fptasBuildTableAux, List.reverse_cons]
    have hrev_len : acc.reverse.length = j + 1 := by
      simp [acc, (fptasBuildTableAux_shape t' f' g' s K j).1]
    rcases Nat.lt_or_eq_of_le hr with hlt | rfl
    · rw [list_getD_append_left _ _ _ _ (hrev_len ▸ hlt)]
      exact hrev r (Nat.lt_succ_iff.mp hlt) k hk
    · rw [list_getD_append_right _ _ _ _ hrev_len.le, hrev_len, Nat.sub_self, List.getD_cons_zero]
      simpa [acc, prevRow] using hnext_val k hk

/-- The table built by `fptasBuildTable` has `m + 1` rows. -/
theorem fptasBuildTable_length (t' f' g' : Fin m → ℝ) (s : ℝ) (K : ℕ) :
    (fptasBuildTable t' f' g' s K).length = m + 1 := by
  rw [fptasBuildTable_def, List.length_reverse]; exact (fptasBuildTableAux_shape t' f' g' s K m).1
/-- Every row of `fptasBuildTable` has length `K + 1`. -/
theorem fptasBuildTable_row_length (t' f' g' : Fin m → ℝ) (s : ℝ) (K : ℕ)
    {row : List (WithTop ℝ)} (hrow : row ∈ fptasBuildTable t' f' g' s K) : row.length = K + 1 :=
  (fptasBuildTableAux_shape t' f' g' s K m).2 row
    (List.mem_reverse.mp (fptasBuildTable_def t' f' g' s K ▸ hrow))
/-- Total number of scalar entries stored in `fptasBuildTable` is `(m + 1) * (K + 1)`. -/
theorem fptasBuildTable_cellCount (t' f' g' : Fin m → ℝ) (s : ℝ) (K : ℕ) :
    ((fptasBuildTable t' f' g' s K).map List.length).sum = (m + 1) * (K + 1) := by
  have hmap : (fptasBuildTable t' f' g' s K).map List.length = List.replicate (m + 1) (K + 1) :=
    List.eq_replicate_iff.mpr ⟨by simp [fptasBuildTable_length], fun len hlen ↦ by
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hlen
      exact fptasBuildTable_row_length t' f' g' s K hrow⟩
  rw [hmap, List.sum_replicate, smul_eq_mul]
/-- Reading entry `(j, k)` from `fptasBuildTable` recovers `fptasCostSorted t' f' g' s j k`
for all `j ≤ m` and `k ≤ K` whenever `0 < s` and `∀ i, 0 ≤ f' i ≤ 1`. -/
theorem fptasBuildTable_getD (t' : Fin m → ℝ) {f' : Fin m → ℝ}
    (hf' : ∀ i, 0 ≤ f' i ∧ f' i ≤ 1) (g' : Fin m → ℝ) {s : ℝ} (hs : 0 < s) (K : ℕ)
    {j k : ℕ} (hj : j ≤ m) (hk : k ≤ K) :
    ((fptasBuildTable t' f' g' s K).getD j []).getD k ⊤ = fptasCostSorted t' f' g' s j k :=
  fptasBuildTable_def t' f' g' s K ▸ (fptasBuildTableAux_spec t' hf' g' hs K m).2 j hj k hk

/-- Recursive helper finding the largest `k' ≤ k` whose row entry is at most `(H : WithTop ℝ)`. -/
noncomputable def fptasBestIdxAux (row : List (WithTop ℝ)) (H : ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if row.getD (k + 1) ⊤ ≤ (H : WithTop ℝ) then k + 1 else fptasBestIdxAux row H k
/-- Largest achievable grid index `k ≤ K` whose row cost is at most `H`. -/
noncomputable def fptasBestIdx (row : List (WithTop ℝ)) (K : ℕ) (H : ℝ) : ℕ :=
  fptasBestIdxAux row H K
/-- Definitional formula for `fptasBestIdx`. -/
theorem fptasBestIdx_def (row : List (WithTop ℝ)) (K : ℕ) (H : ℝ) :
    fptasBestIdx row K H = fptasBestIdxAux row H K := rfl
/-- `fptasBestIdx row K H` is always at most `K`. -/
theorem fptasBestIdx_le (row : List (WithTop ℝ)) (K : ℕ) (H : ℝ) : fptasBestIdx row K H ≤ K := by
  rw [fptasBestIdx_def]; induction K with
  | zero => rfl
  | succ k ih => rw [fptasBestIdxAux]; split_ifs; exacts [le_rfl, ih.trans (Nat.le_succ k)]
/-- Whenever index `0` has cost `≤ H`, the entry at `fptasBestIdx row K H` has cost `≤ H`. -/
theorem fptasBestIdx_spec (row : List (WithTop ℝ)) (K : ℕ) (H : ℝ)
    (h0 : row.getD 0 ⊤ ≤ (H : WithTop ℝ)) :
    row.getD (fptasBestIdx row K H) ⊤ ≤ (H : WithTop ℝ) := by
  rw [fptasBestIdx_def]; induction K with
  | zero => exact h0 | succ k ih => rw [fptasBestIdxAux]; split_ifs with h; exacts [h, ih]
/-- Any grid index `k ≤ K` with cost `≤ H` is at most `fptasBestIdx row K H`. -/
theorem le_fptasBestIdx (row : List (WithTop ℝ)) (K : ℕ) (H : ℝ) {k : ℕ}
    (hk : k ≤ K) (hcost : row.getD k ⊤ ≤ (H : WithTop ℝ)) : k ≤ fptasBestIdx row K H := by
  rw [fptasBestIdx_def]; induction K with
  | zero => exact (Nat.le_zero.mp hk).le
  | succ K ih =>
    rw [fptasBestIdxAux]; split_ifs with hK
    · exact hk
    · exact (Nat.lt_or_eq_of_le hk).elim
        (fun h ↦ ih (Nat.lt_succ_iff.mp h)) (fun h ↦ absurd (h ▸ hcost) hK)
private lemma fptasBestIdx_eq_of_spec (row : List (WithTop ℝ)) (K : ℕ) (H : ℝ) {k : ℕ}
    (hk : k ≤ K) (hpass : k = 0 ∨ row.getD k ⊤ ≤ (H : WithTop ℝ))
    (hfail : ∀ k', k < k' → k' ≤ K → ¬ row.getD k' ⊤ ≤ (H : WithTop ℝ)) :
    fptasBestIdx row K H = k := by
  rw [fptasBestIdx_def]; induction K with
  | zero => exact (Nat.le_zero.mp hk).symm
  | succ K ih =>
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · rw [fptasBestIdxAux]; simp only [hfail (K + 1) hlt le_rfl, ↓reduceIte]
      exact ih (Nat.lt_succ_iff.mp hlt) fun k' hk' hle ↦ hfail k' hk' (hle.trans (Nat.le_succ K))
    · rcases hpass with h0 | hp
      · omega
      · rw [fptasBestIdxAux]; simp only [hp, ↓reduceIte]

/-- Backtracking pass of Algorithm 4 reading from an explicit lookup table. -/
noncomputable def fptasTableBacktrack (t' f' : Fin m → ℝ) (s : ℝ)
    (table : List (List (WithTop ℝ))) : ℕ → ℕ → Finset (Fin m)
  | 0, _ => ∅
  | j + 1, k =>
    if hj : j < m then
      let cur := (table.getD (j + 1) []).getD k ⊤; let prev := (table.getD j []).getD k ⊤
      if cur < ⊤ ∧ cur < prev then
        insert ⟨j, hj⟩
          (fptasTableBacktrack t' f' s table j (fptasPrevIdx s (t' ⟨j, hj⟩) (f' ⟨j, hj⟩) k))
      else fptasTableBacktrack t' f' s table j k
    else fptasTableBacktrack t' f' s table j k
/-- Base case for `fptasTableBacktrack`. -/
@[simp, grind =] theorem fptasTableBacktrack_zero (t' f' : Fin m → ℝ) (s : ℝ)
    (table : List (List (WithTop ℝ))) (k : ℕ) : fptasTableBacktrack t' f' s table 0 k = ∅ := rfl
/-- Step recurrence for `fptasTableBacktrack`. -/
theorem fptasTableBacktrack_succ (t' f' : Fin m → ℝ) (s : ℝ)
    (table : List (List (WithTop ℝ))) (j k : ℕ) :
    fptasTableBacktrack t' f' s table (j + 1) k = if hj : j < m then
      let cur := (table.getD (j + 1) []).getD k ⊤; let prev := (table.getD j []).getD k ⊤
      if cur < ⊤ ∧ cur < prev then insert ⟨j, hj⟩
        (fptasTableBacktrack t' f' s table j (fptasPrevIdx s (t' ⟨j, hj⟩) (f' ⟨j, hj⟩) k))
      else fptasTableBacktrack t' f' s table j k
    else fptasTableBacktrack t' f' s table j k := rfl

/-- Direct functional backtracking pass of Algorithm 4 using `fptasCostSorted`. -/
noncomputable def fptasBacktrack (t' f' g' : Fin m → ℝ) (s : ℝ) : ℕ → ℕ → Finset (Fin m)
  | 0, _ => ∅
  | j + 1, k =>
    if hj : j < m then
      let cur := fptasCostSorted t' f' g' s (j + 1) k; let prev := fptasCostSorted t' f' g' s j k
      if cur < ⊤ ∧ cur < prev then
        insert ⟨j, hj⟩ (fptasBacktrack t' f' g' s j (fptasPrevIdx s (t' ⟨j, hj⟩) (f' ⟨j, hj⟩) k))
      else fptasBacktrack t' f' g' s j k
    else fptasBacktrack t' f' g' s j k
/-- Base case for `fptasBacktrack`. -/
@[simp, grind =] theorem fptasBacktrack_zero (t' f' g' : Fin m → ℝ) (s : ℝ) (k : ℕ) :
    fptasBacktrack t' f' g' s 0 k = ∅ := rfl
/-- Step recurrence for `fptasBacktrack`. -/
theorem fptasBacktrack_succ (t' f' g' : Fin m → ℝ) (s : ℝ) (j k : ℕ) :
    fptasBacktrack t' f' g' s (j + 1) k = if hj : j < m then
      let cur := fptasCostSorted t' f' g' s (j + 1) k; let prev := fptasCostSorted t' f' g' s j k
      if cur < ⊤ ∧ cur < prev then
        insert ⟨j, hj⟩ (fptasBacktrack t' f' g' s j (fptasPrevIdx s (t' ⟨j, hj⟩) (f' ⟨j, hj⟩) k))
      else fptasBacktrack t' f' g' s j k
    else fptasBacktrack t' f' g' s j k := rfl
private lemma fptasBacktrack_k_zero (t' f' g' : Fin m → ℝ) (s : ℝ) (j : ℕ) :
    fptasBacktrack t' f' g' s j 0 = ∅ := by
  induction j with | zero => rfl | succ j ih =>
    rw [fptasBacktrack_succ]; by_cases hj : j < m
    · simp only [hj, ↓reduceDIte]; split_ifs with hlt; exacts [by simp at hlt, ih]
    · simp only [hj, ↓reduceDIte]; exact ih
private lemma fptasBacktrack_take {t' f' g' : Fin m → ℝ} {s : ℝ} {j k : ℕ} (hj : j < m)
    (hlt : fptasCostSorted t' f' g' s (j + 1) k < ⊤ ∧
      fptasCostSorted t' f' g' s (j + 1) k < fptasCostSorted t' f' g' s j k) :
    fptasBacktrack t' f' g' s (j + 1) k = insert ⟨j, hj⟩
      (fptasBacktrack t' f' g' s j (fptasPrevIdx s (t' ⟨j, hj⟩) (f' ⟨j, hj⟩) k)) := by
  rw [fptasBacktrack_succ]; simp only [hj, ↓reduceDIte, hlt, and_self, ↓reduceIte]
private lemma fptasBacktrack_skip {t' f' g' : Fin m → ℝ} {s : ℝ} {j k : ℕ} (hj : j < m)
    (hskip : ¬ (fptasCostSorted t' f' g' s (j + 1) k < ⊤ ∧
      fptasCostSorted t' f' g' s (j + 1) k < fptasCostSorted t' f' g' s j k)) :
    fptasBacktrack t' f' g' s (j + 1) k = fptasBacktrack t' f' g' s j k := by
  rw [fptasBacktrack_succ]; simp only [hj, ↓reduceDIte, hskip, ↓reduceIte]

/-- Table-driven backtracking on `fptasBuildTable` agrees with `fptasBacktrack` whenever `0 < s`,
`0 ≤ f' ≤ 1`, `j ≤ m`, and `k ≤ K`. -/
theorem fptasTableBacktrack_eq_fptasBacktrack (t' : Fin m → ℝ) {f' : Fin m → ℝ}
    (hf' : ∀ i, 0 ≤ f' i ∧ f' i ≤ 1) (g' : Fin m → ℝ) {s : ℝ} (hs : 0 < s) (K : ℕ)
    {j k : ℕ} (hj : j ≤ m) (hk : k ≤ K) :
    fptasTableBacktrack t' f' s (fptasBuildTable t' f' g' s K) j k =
      fptasBacktrack t' f' g' s j k := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    have hjm : j < m := hj; rw [fptasTableBacktrack_succ, fptasBacktrack_succ]
    simp only [hjm, ↓reduceDIte, fptasBuildTable_getD t' hf' g' hs K hjm.le hk,
      fptasBuildTable_getD t' hf' g' hs K hj hk]
    split_ifs with hlt
    · congr 1
      refine ih hjm.le ?_
      cases k with
      | zero => exfalso; simp at hlt
      | succ k' =>
        have hle : ((k' + 1 : ℕ) : ℝ) * s ≤ t' ⟨j, hjm⟩ := by
          by_contra hbad
          rw [fptasCostSorted_succ_of_lt t' f' g' s hjm (lt_of_not_ge hbad)] at hlt
          exact lt_irrefl _ hlt.1
        exact (fptasPrevIdx_le hs (hf' ⟨j, hjm⟩).1 (hf' ⟨j, hjm⟩).2 hle).trans hk
    · exact ih hjm.le hk

/-- Target grid index `k*` selected in line 4 of Algorithm 4. -/
noncomputable def fptasKStar (t f g : Fin m → ℝ) (H ε : ℝ) : ℕ :=
  let e := Tuple.sort t; let Ubar := ∑ j : Fin m, f j * t j; let s := fptasStep m ε Ubar
  let K := Nat.floor (Ubar / s)
  fptasBestIdx ((fptasBuildTable (t ∘ e) (f ∘ e) (g ∘ e) s K).getD m []) K H
/-- Definitional formula for `fptasKStar`. -/
theorem fptasKStar_def (t f g : Fin m → ℝ) (H ε : ℝ) :
    fptasKStar t f g H ε =
      let e := Tuple.sort t; let Ubar := ∑ j : Fin m, f j * t j; let s := fptasStep m ε Ubar
      let K := Nat.floor (Ubar / s)
      fptasBestIdx ((fptasBuildTable (t ∘ e) (f ∘ e) (g ∘ e) s K).getD m []) K H := rfl

/-- **Algorithm 4**: sorts schools in ascending order of utility `t` via
`Tuple.sort t`, builds the `(m + 1) × (K + 1)` DP table at step `s = fptasStep m ε \bar U`,
selects `k* = max {k ≤ K | G[m, k] ≤ H}`, backtracks from `(m, k*)`, and maps selected sorted
indices back to `Fin m`. -/
noncomputable def ellisFPTAS (t f g : Fin m → ℝ) (H ε : ℝ) : Finset (Fin m) :=
  let e := Tuple.sort t; let Ubar := ∑ j : Fin m, f j * t j; let s := fptasStep m ε Ubar
  let K := Nat.floor (Ubar / s); let table := fptasBuildTable (t ∘ e) (f ∘ e) (g ∘ e) s K
  (fptasTableBacktrack (t ∘ e) (f ∘ e) s table m
    (fptasBestIdx (table.getD m []) K H)).map e.toEmbedding
/-- Definitional formula for `ellisFPTAS`. -/
theorem ellisFPTAS_def (t f g : Fin m → ℝ) (H ε : ℝ) :
    ellisFPTAS t f g H ε =
      let e := Tuple.sort t; let Ubar := ∑ j : Fin m, f j * t j; let s := fptasStep m ε Ubar
      let K := Nat.floor (Ubar / s); let table := fptasBuildTable (t ∘ e) (f ∘ e) (g ∘ e) s K
      (fptasTableBacktrack (t ∘ e) (f ∘ e) s table m
        (fptasBestIdx (table.getD m []) K H)).map e.toEmbedding := rfl

/-- Equivalence between `ellisFPTAS` and functional backtracking `fptasBacktrack` at `k*` when
`∀ j, 0 ≤ f j ≤ 1`. -/
theorem ellisFPTAS_eq_backtrack (t : Fin m → ℝ) {f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (g : Fin m → ℝ) (H ε : ℝ) :
    ellisFPTAS t f g H ε =
      let e := Tuple.sort t; let Ubar := ∑ j : Fin m, f j * t j; let s := fptasStep m ε Ubar
      (fptasBacktrack (t ∘ e) (f ∘ e) (g ∘ e) s m (fptasKStar t f g H ε)).map e.toEmbedding := by
  rw [ellisFPTAS_def, fptasKStar_def]; dsimp only
  exact congrArg (Finset.map (Tuple.sort t).toEmbedding)
    (fptasTableBacktrack_eq_fptasBacktrack (t ∘ Tuple.sort t) (fun i ↦ hf (Tuple.sort t i))
      (g ∘ Tuple.sort t) (fptasStep_pos m ε _) _ le_rfl (fptasBestIdx_le _ _ _))

end Algorithm4

/-! ### 4. Validity of Algorithm 4 (Approximation and `O(m^3 / ε)` Complexity) -/

section Validity
variable {m : ℕ}

private lemma fptasBacktrack_subset_lt (t' f' g' : Fin m → ℝ) (s : ℝ) (j k : ℕ) :
    ∀ i ∈ fptasBacktrack t' f' g' s j k, i.1 < j := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    intro i hi; rw [fptasBacktrack_succ] at hi; dsimp only at hi; split_ifs at hi with hj
    · exact (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ Nat.lt_succ_self _)
        (fun h ↦ Nat.lt_succ_of_lt (ih _ i h))
    · exact Nat.lt_succ_of_lt (ih _ i hi)
    · exact Nat.lt_succ_of_lt (ih _ i hi)

private lemma fptasCostSorted_take_eq {t' f' g' : Fin m → ℝ} {s : ℝ} {j k' : ℕ} (hj : j < m)
    (hlt : fptasCostSorted t' f' g' s (j + 1) (k' + 1) < ⊤ ∧
      fptasCostSorted t' f' g' s (j + 1) (k' + 1) < fptasCostSorted t' f' g' s j (k' + 1)) :
    ((k' + 1 : ℕ) : ℝ) * s ≤ t' ⟨j, hj⟩ ∧
      fptasCostSorted t' f' g' s (j + 1) (k' + 1) = (g' ⟨j, hj⟩ : WithTop ℝ) +
        fptasCostSorted t' f' g' s j (fptasPrevIdx s (t' ⟨j, hj⟩) (f' ⟨j, hj⟩) (k' + 1)) := by
  have hle_t : ((k' + 1 : ℕ) : ℝ) * s ≤ t' ⟨j, hj⟩ := by
    by_contra h; rw [fptasCostSorted_succ_of_lt t' f' g' s hj (lt_of_not_ge h)] at hlt
    exact lt_irrefl _ hlt.1
  have hrec := fptasCostSorted_succ_of_le t' f' g' s hj hle_t
  have hlt' := hlt.2; rw [hrec] at hlt'
  exact ⟨hle_t, hrec.trans (min_eq_right (le_of_not_ge fun hge ↦ by
    rw [min_eq_left hge] at hlt'; exact lt_irrefl _ hlt'))⟩

private lemma fptasBacktrack_cost_le (t' f' g' : Fin m → ℝ) (s : ℝ) (j k : ℕ) :
    ((∑ i ∈ fptasBacktrack t' f' g' s j k, g' i : ℝ) : WithTop ℝ) ≤
      fptasCostSorted t' f' g' s j k := by
  induction j generalizing k with
  | zero => cases k <;> simp
  | succ j ih =>
    by_cases hj : j < m
    · by_cases hlt : fptasCostSorted t' f' g' s (j + 1) k < ⊤ ∧
          fptasCostSorted t' f' g' s (j + 1) k < fptasCostSorted t' f' g' s j k
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at hlt : k ≠ 0)
        have hnot : ⟨j, hj⟩ ∉ fptasBacktrack t' f' g' s j
            (fptasPrevIdx s (t' ⟨j, hj⟩) (f' ⟨j, hj⟩) (k' + 1)) := fun hm ↦
          (fptasBacktrack_subset_lt t' f' g' s j _ ⟨j, hj⟩ hm).false
        rw [fptasBacktrack_take hj hlt, Finset.sum_insert hnot, WithTop.coe_add,
          (fptasCostSorted_take_eq hj hlt).2]; exact add_le_add_right (ih _) _
      · rw [fptasBacktrack_skip hj hlt]
        by_cases htop : fptasCostSorted t' f' g' s (j + 1) k = ⊤
        · rw [htop]; exact le_top
        · exact (ih k).trans (le_of_not_gt fun hgt ↦
            hlt ⟨WithTop.lt_top_iff_ne_top.mpr htop, hgt⟩)
    · rw [fptasBacktrack_succ]; simp only [hj, ↓reduceDIte]
      rw [fptasCostSorted_succ_of_ge t' f' g' s (not_lt.mp hj)]; exact ih k

private lemma fptasBacktrack_val_ge {t' f' : Fin m → ℝ} (ht' : Monotone t')
    (hf' : ∀ i, 0 ≤ f' i ∧ f' i ≤ 1) (g' : Fin m → ℝ) {s : ℝ} (hs : 0 < s) (j k : ℕ)
    (hfin : fptasCostSorted t' f' g' s j k < ⊤) :
    (k : ℝ) * s ≤ portfolioVal 0 t' f' (fptasBacktrack t' f' g' s j k) := by
  induction j generalizing k with
  | zero => cases k with | zero => simp | succ k => simp at hfin
  | succ j ih =>
    cases k with | zero => rw [fptasBacktrack_k_zero]; simp | succ k =>
      by_cases hj : j < m
      · by_cases hlt : fptasCostSorted t' f' g' s (j + 1) (k + 1) < ⊤ ∧
            fptasCostSorted t' f' g' s (j + 1) (k + 1) < fptasCostSorted t' f' g' s j (k + 1)
        · obtain ⟨hle_t, hmin⟩ := fptasCostSorted_take_eq hj hlt; rw [hmin] at hfin
          have hnot : ⟨j, hj⟩ ∉ fptasBacktrack t' f' g' s j
              (fptasPrevIdx s (t' ⟨j, hj⟩) (f' ⟨j, hj⟩) (k + 1)) := fun hm ↦
            (fptasBacktrack_subset_lt t' f' g' s j _ ⟨j, hj⟩ hm).false
          rw [fptasBacktrack_take hj hlt, portfolioVal_insert_of_le 0 t' f' hnot fun i hi ↦
            ht' (Fin.le_def.mpr (fptasBacktrack_subset_lt t' f' g' s j _ i hi).le)]
          have hmul := mul_le_mul_of_nonneg_left (ih _ (WithTop.add_lt_top.mp hfin).2)
            (sub_nonneg.mpr (hf' ⟨j, hj⟩).2)
          have hstep := le_one_sub_mul_fptasPrevIdx hs (hf' ⟨j, hj⟩).1 (hf' ⟨j, hj⟩).2 hle_t
          push_cast at hstep ⊢; linarith
        · rw [fptasBacktrack_skip hj hlt]
          exact ih (k + 1) ((le_of_not_gt fun hgt ↦ hlt ⟨hfin, hgt⟩).trans_lt hfin)
      · rw [fptasBacktrack_succ]; simp only [hj, ↓reduceDIte]
        rw [fptasCostSorted_succ_of_ge t' f' g' s (not_lt.mp hj)] at hfin; exact ih (k + 1) hfin

private lemma fptasCostSorted_kStar_le (t : Fin m → ℝ) {f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (g : Fin m → ℝ) {H : ℝ} (hH : 0 ≤ H) (ε : ℝ) :
    let e := Tuple.sort t; let Ubar := ∑ j : Fin m, f j * t j; let s := fptasStep m ε Ubar
    fptasCostSorted (t ∘ e) (f ∘ e) (g ∘ e) s m (fptasKStar t f g H ε) ≤ (H : WithTop ℝ) := by
  dsimp only; set e := Tuple.sort t; set Ubar := ∑ j : Fin m, f j * t j
  set s := fptasStep m ε Ubar; set K := Nat.floor (Ubar / s); have hs := fptasStep_pos m ε Ubar
  have hf' : ∀ i, 0 ≤ (f ∘ e) i ∧ (f ∘ e) i ≤ 1 := fun i ↦ hf (e i)
  have hspec := fptasBestIdx_spec ((fptasBuildTable (t ∘ e) (f ∘ e) (g ∘ e) s K).getD m []) K H
    (by rw [fptasBuildTable_getD (t ∘ e) hf' (g ∘ e) hs K le_rfl (Nat.zero_le K),
        fptasCostSorted_k_zero]; exact WithTop.coe_le_coe.mpr hH)
  rw [fptasKStar_def]; dsimp only
  rwa [← fptasBuildTable_getD (t ∘ e) hf' (g ∘ e) hs K le_rfl (fptasBestIdx_le _ _ _)]

/-- Feasibility of the portfolio returned by Algorithm 4 (`ellisFPTAS`) whenever `0 ≤ f j ≤ 1`
and `0 ≤ H`. -/
theorem ellisFPTAS_isFeasiblePortfolio (t : Fin m → ℝ) {f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (g : Fin m → ℝ) {H : ℝ} (hH : 0 ≤ H) (ε : ℝ) :
    IsFeasiblePortfolio g H (ellisFPTAS t f g H ε) := by
  rw [isFeasiblePortfolio_iff, ellisFPTAS_eq_backtrack t hf g H ε]; dsimp only; rw [Finset.sum_map]
  exact WithTop.coe_le_coe.mp ((fptasBacktrack_cost_le _ _ _ _ _ _).trans
    (fptasCostSorted_kStar_le t hf g hH ε))

/-- Target fixed-point valuation `(k* : ℝ) * s` achieved by `ellisFPTAS` never exceeds its true
portfolio valuation `portfolioVal 0 t f (ellisFPTAS t f g H ε)`. -/
theorem kstar_mul_step_le_portfolioVal (t : Fin m → ℝ) {f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (g : Fin m → ℝ) {H : ℝ} (hH : 0 ≤ H) (ε : ℝ) :
    (fptasKStar t f g H ε : ℝ) * fptasStep m ε (∑ j : Fin m, f j * t j) ≤
      portfolioVal 0 t f (ellisFPTAS t f g H ε) := by
  rw [ellisFPTAS_eq_backtrack t hf g H ε]; dsimp only
  rw [← portfolioVal_comp_equiv (Tuple.sort t)]
  set e := Tuple.sort t; set Ubar := ∑ j : Fin m, f j * t j
  exact fptasBacktrack_val_ge (Tuple.monotone_sort t) (fun i ↦ hf (e i)) (g ∘ e)
    (fptasStep_pos m ε Ubar) m (fptasKStar t f g H ε)
    ((fptasCostSorted_kStar_le t hf g hH ε).trans_lt (WithTop.coe_lt_top H))

/-- Fixed-point rounded valuation index `k_Y` obtained by inserting the sorted elements of `Y'`
in ascending index order and rounding down to multiples of `s` at each step. -/
noncomputable def fptasRoundedIdx (t' f' : Fin m → ℝ) (s : ℝ) (Y' : Finset (Fin m)) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let prevIdx := fptasRoundedIdx t' f' s Y' j
    if hj : j < m then if ⟨j, hj⟩ ∈ Y' then
      Nat.floor (((1 - f' ⟨j, hj⟩) * ((prevIdx : ℝ) * s) + f' ⟨j, hj⟩ * t' ⟨j, hj⟩) / s)
      else prevIdx
    else prevIdx

private lemma portfolioVal_le_of_le {t' f' : Fin m → ℝ} (ht' : Monotone t')
    (hf' : ∀ i, 0 ≤ f' i ∧ f' i ≤ 1) {S : Finset (Fin m)} {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ i ∈ S, t' i ≤ c) : portfolioVal 0 t' f' S ≤ c := by
  rw [portfolioVal_eq_portfolioValClosed 0 ht', portfolioValClosed_def, zero_mul, zero_add]
  have hsum : ∑ i : Fin m, t' i * attendProb f' S (some i) ≤
      ∑ i : Fin m, c * attendProb f' S (some i) := Finset.sum_le_sum fun i _ ↦ by
    by_cases hi : i ∈ S
    · exact mul_le_mul_of_nonneg_right (hle i hi) (attendProb_nonneg hf' S (some i))
    · rw [attendProb_some_of_notMem f' hi, mul_zero, mul_zero]
  have hprob : ∑ i : Fin m, c * attendProb f' S (some i) ≤ c := by
    rw [← Finset.mul_sum]; have h1 := sum_attendProb_eq_one f' S; rw [Fintype.sum_option] at h1
    nlinarith [attendProb_nonneg hf' S none]
  exact hsum.trans hprob

private lemma filter_lt_succ_of_mem {Y' : Finset (Fin m)} {j : ℕ} (hj : j < m)
    (hmem : ⟨j, hj⟩ ∈ Y') : Y'.filter (fun i : Fin m ↦ i.1 < j + 1) =
      insert ⟨j, hj⟩ (Y'.filter (fun i : Fin m ↦ i.1 < j)) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
  · rintro ⟨hiY, hilt⟩; exact (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hilt)).elim
      (fun h ↦ Or.inr ⟨hiY, h⟩) (fun h ↦ Or.inl (Fin.ext h))
  · rintro (rfl | ⟨hiY, hilt⟩); exacts [⟨hmem, Nat.lt_succ_self j⟩, ⟨hiY, Nat.lt_succ_of_lt hilt⟩]
private lemma filter_lt_succ_of_notMem {Y' : Finset (Fin m)} {j : ℕ} (hj : j < m)
    (hnot : ⟨j, hj⟩ ∉ Y') :
    Y'.filter (fun i : Fin m ↦ i.1 < j + 1) = Y'.filter (fun i : Fin m ↦ i.1 < j) := by
  ext i; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hiY, hilt⟩ ↦ ⟨hiY, lt_of_le_of_ne (Nat.lt_succ_iff.mp hilt)
    fun heq ↦ hnot (by rw [show (⟨j, hj⟩ : Fin m) = i from Fin.ext heq.symm]; exact hiY)⟩,
    fun ⟨hiY, hilt⟩ ↦ ⟨hiY, Nat.lt_succ_of_lt hilt⟩⟩
private lemma filter_lt_succ_of_ge (Y' : Finset (Fin m)) {j : ℕ} (hj : m ≤ j) :
    Y'.filter (fun i : Fin m ↦ i.1 < j + 1) = Y'.filter (fun i : Fin m ↦ i.1 < j) := by
  ext i; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hiY, _⟩ ↦ ⟨hiY, i.isLt.trans_le hj⟩, fun ⟨hiY, hilt⟩ ↦ ⟨hiY, Nat.lt_succ_of_lt hilt⟩⟩

private lemma fptasRoundedIdx_mul_le_and_err {t' f' : Fin m → ℝ} (ht' : Monotone t')
    (hf' : ∀ i, 0 ≤ f' i ∧ f' i ≤ 1) (ht'_nn : ∀ i, 0 ≤ t' i) {s : ℝ} (hs : 0 < s)
    (Y' : Finset (Fin m)) (j : ℕ) :
    let S := Y'.filter (fun i : Fin m ↦ i.1 < j); let k := fptasRoundedIdx t' f' s Y' j
    (k : ℝ) * s ≤ portfolioVal 0 t' f' S ∧
      portfolioVal 0 t' f' S - (k : ℝ) * s ≤ (S.card : ℝ) * s := by
  induction j with
  | zero => simp [fptasRoundedIdx]
  | succ j ih =>
    dsimp only at ih ⊢; set S := Y'.filter (fun i : Fin m ↦ i.1 < j)
    set k := fptasRoundedIdx t' f' s Y' j; by_cases hj : j < m
    · by_cases hmem : ⟨j, hj⟩ ∈ Y'
      · have hfilt := filter_lt_succ_of_mem hj hmem
        have hnot : ⟨j, hj⟩ ∉ S := fun hm ↦ (Finset.mem_filter.mp hm).2.false
        have hval : portfolioVal 0 t' f' (Y'.filter (fun i : Fin m ↦ i.1 < j + 1)) =
            (1 - f' ⟨j, hj⟩) * portfolioVal 0 t' f' S + f' ⟨j, hj⟩ * t' ⟨j, hj⟩ := by
          rw [hfilt, portfolioVal_insert_of_le 0 t' f' hnot
            fun i hi ↦ ht' (Fin.le_def.mpr (Finset.mem_filter.mp hi).2.le)]
        set x := (1 - f' ⟨j, hj⟩) * ((k : ℝ) * s) + f' ⟨j, hj⟩ * t' ⟨j, hj⟩
        have hk_eq : fptasRoundedIdx t' f' s Y' (j + 1) = Nat.floor (x / s) := by
          simp [fptasRoundedIdx, hj, hmem, x, k]
        have h1mf : 0 ≤ 1 - f' ⟨j, hj⟩ := sub_nonneg.mpr (hf' ⟨j, hj⟩).2
        have hfl_le : (fptasRoundedIdx t' f' s Y' (j + 1) : ℝ) * s ≤ x := by
          rw [hk_eq, ← le_div_iff₀ hs]
          exact Nat.floor_le (div_nonneg (add_nonneg (mul_nonneg h1mf
            (mul_nonneg (Nat.cast_nonneg k) hs.le))
            (mul_nonneg (hf' ⟨j, hj⟩).1 (ht'_nn ⟨j, hj⟩))) hs.le)
        have hlt_fl : x < (fptasRoundedIdx t' f' s Y' (j + 1) : ℝ) * s + s := by
          rw [hk_eq]; have h1 := Nat.lt_floor_add_one (x / s); rw [div_lt_iff₀ hs] at h1; linarith
        have hcard : ((Y'.filter (fun i : Fin m ↦ i.1 < j + 1)).card : ℝ) = (S.card : ℝ) + 1 := by
          rw [hfilt, Finset.card_insert_of_notMem hnot]; push_cast; ring
        have herr : (1 - f' ⟨j, hj⟩) * (portfolioVal 0 t' f' S - (k : ℝ) * s) ≤ (S.card : ℝ) * s :=
          (mul_le_mul_of_nonneg_right (sub_le_self 1 (hf' ⟨j, hj⟩).1)
            (sub_nonneg.mpr ih.1)).trans (by linarith [ih.2])
        refine ⟨hfl_le.trans (by rw [hval]; linarith [mul_le_mul_of_nonneg_left ih.1 h1mf]),
          by rw [hval, hcard]; linarith⟩
      · rw [filter_lt_succ_of_notMem hj hmem,
          show fptasRoundedIdx t' f' s Y' (j + 1) = k from by simp [fptasRoundedIdx, hj, hmem, k]]
        exact ih
    · rw [filter_lt_succ_of_ge Y' (not_lt.mp hj),
        show fptasRoundedIdx t' f' s Y' (j + 1) = k from by simp [fptasRoundedIdx, hj, k]]; exact ih

private lemma fptasCostSorted_fptasRoundedIdx_le {t' f' g' : Fin m → ℝ} (ht' : Monotone t')
    (hf' : ∀ i, 0 ≤ f' i ∧ f' i ≤ 1) (ht'_nn : ∀ i, 0 ≤ t' i) (hg' : ∀ i, 0 ≤ g' i)
    {s : ℝ} (hs : 0 < s) (Y' : Finset (Fin m)) (j : ℕ) :
    fptasCostSorted t' f' g' s j (fptasRoundedIdx t' f' s Y' j) ≤
      ((∑ i ∈ Y'.filter (fun i : Fin m ↦ i.1 < j), g' i : ℝ) : WithTop ℝ) := by
  induction j with
  | zero => simp [fptasRoundedIdx]
  | succ j ih =>
    set S := Y'.filter (fun i : Fin m ↦ i.1 < j); set k := fptasRoundedIdx t' f' s Y' j
    by_cases hj : j < m
    · by_cases hmem : ⟨j, hj⟩ ∈ Y'
      · have hfilt := filter_lt_succ_of_mem hj hmem
        have hnot : ⟨j, hj⟩ ∉ S := fun hm ↦ (Finset.mem_filter.mp hm).2.false
        rw [hfilt, Finset.sum_insert hnot]; set k' := fptasRoundedIdx t' f' s Y' (j + 1)
        cases hk' : k' with
        | zero =>
          rw [fptasCostSorted_k_zero, WithTop.coe_nonneg]
          exact add_nonneg (hg' ⟨j, hj⟩) (Finset.sum_nonneg fun i _ ↦ hg' i)
        | succ k₀ =>
          have hks_le_t : (k : ℝ) * s ≤ t' ⟨j, hj⟩ :=
            (fptasRoundedIdx_mul_le_and_err ht' hf' ht'_nn hs Y' j).1.trans
              (portfolioVal_le_of_le ht' hf' (ht'_nn ⟨j, hj⟩) fun i hi ↦
                ht' (Fin.le_def.mpr (Finset.mem_filter.mp hi).2.le))
          set x := (1 - f' ⟨j, hj⟩) * ((k : ℝ) * s) + f' ⟨j, hj⟩ * t' ⟨j, hj⟩
          have h1mf : 0 ≤ 1 - f' ⟨j, hj⟩ := sub_nonneg.mpr (hf' ⟨j, hj⟩).2
          have hk'_mul_le_x : (k' : ℝ) * s ≤ x := by
            rw [show k' = Nat.floor (x / s) from by simp [k', fptasRoundedIdx, hj, hmem, x, k],
              ← le_div_iff₀ hs]
            exact Nat.floor_le (div_nonneg (add_nonneg (mul_nonneg h1mf
              (mul_nonneg (Nat.cast_nonneg k) hs.le))
              (mul_nonneg (hf' ⟨j, hj⟩).1 (ht'_nn ⟨j, hj⟩))) hs.le)
          have hk₀_le_t : ((k₀ + 1 : ℕ) : ℝ) * s ≤ t' ⟨j, hj⟩ := by
            have hmul := mul_le_mul_of_nonneg_left hks_le_t h1mf
            simpa [hk'] using hk'_mul_le_x.trans (by linarith : x ≤ t' ⟨j, hj⟩)
          rw [fptasCostSorted_succ_of_le t' f' g' s hj hk₀_le_t, WithTop.coe_add]
          refine min_le_of_right_le (add_le_add_right ?_ _)
          have hprev_le_k : fptasPrevIdx s (t' ⟨j, hj⟩) (f' ⟨j, hj⟩) (k₀ + 1) ≤ k := by
            by_cases h1 : f' ⟨j, hj⟩ = 1
            · rw [h1, fptasPrevIdx_one]; exact Nat.zero_le k
            · rw [fptasPrevIdx_ne_one h1]
              set v := ((k₀ + 1 : ℕ) : ℝ) * s
              have hv_le_x : v ≤ x := by simpa [v, hk'] using hk'_mul_le_x
              have h1mf_pos : 0 < 1 - f' ⟨j, hj⟩ := sub_pos.mpr (lt_of_le_of_ne (hf' ⟨j, hj⟩).2 h1)
              set q := f' ⟨j, hj⟩ / (1 - f' ⟨j, hj⟩) * (t' ⟨j, hj⟩ - v)
              have hmul1 : (1 - f' ⟨j, hj⟩) * (v - (k : ℝ) * s) ≤
                  f' ⟨j, hj⟩ * (t' ⟨j, hj⟩ - v) := by simp only [x] at hv_le_x; linarith
              have hdiv1 : v - (k : ℝ) * s ≤ q := by
                calc v - (k : ℝ) * s =
                      ((1 - f' ⟨j, hj⟩) * (v - (k : ℝ) * s)) / (1 - f' ⟨j, hj⟩) := by
                      field_simp [h1mf_pos.ne']
                  _ ≤ (f' ⟨j, hj⟩ * (t' ⟨j, hj⟩ - v)) / (1 - f' ⟨j, hj⟩) :=
                      div_le_div_of_nonneg_right hmul1 h1mf_pos.le
                  _ = q := by simp only [q]; ring
              have hfl_ge : ((k₀ : ℤ) + 1 - (k : ℤ) : ℤ) ≤ ⌊q / s⌋ := by
                refine Int.le_floor.mpr ?_
                have hcast : ((k₀ : ℝ) + 1 - (k : ℝ)) = (v - (k : ℝ) * s) / s := by
                  simp only [v, Nat.cast_add, Nat.cast_one]; field_simp [hs.ne']
                push_cast; rw [hcast]; exact div_le_div_of_nonneg_right hdiv1 hs.le
              have hdiv_eq : (v - fpRound s q) / s = ((k₀ : ℝ) + 1 - (⌊q / s⌋ : ℝ)) := by
                simp only [v, fpRound_def, Nat.cast_add, Nat.cast_one]; field_simp [hs.ne']
              have hle_real : (k₀ : ℝ) + 1 - (⌊q / s⌋ : ℝ) ≤ (k : ℝ) := by
                exact_mod_cast (by omega : (k₀ : ℤ) + 1 - ⌊q / s⌋ ≤ (k : ℤ))
              exact Nat.floor_le_of_le (by rwa [hdiv_eq])
          exact (fptasCostSorted_mono_k t' hf' hg' hs j hprev_le_k).trans ih
      · rw [filter_lt_succ_of_notMem hj hmem, show fptasRoundedIdx t' f' s Y' (j + 1) = k by
          simp [fptasRoundedIdx, hj, hmem, k]]
        exact (fptasCostSorted_antitone_j ht' f' g' s k (Nat.le_succ j)).trans ih
    · rw [filter_lt_succ_of_ge Y' (not_lt.mp hj), show fptasRoundedIdx t' f' s Y' (j + 1) = k by
        simp [fptasRoundedIdx, hj, k], fptasCostSorted_succ_of_ge t' f' g' s (not_lt.mp hj)]
      exact ih

/-- **Rounded-portfolio comparison (`rounded_portfolio_le`)**: for any portfolio `Y` with
`0 ≤ f ≤ 1`, `0 ≤ t`, and `0 ≤ g`, its rounded index `k_Y` satisfies
`(k_Y : ℝ) * s ≥ portfolioVal 0 t f Y - m * s`, `k_Y ≤ K`,
`G[m, k_Y] ≤ ∑ j ∈ Y, g j`, and when `Y` is feasible for `H`, `(k_Y : ℝ) * s ≤ k* * s`. -/
theorem rounded_portfolio_le (t : Fin m → ℝ) {f g : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (ht : ∀ j, 0 ≤ t j) (hg : ∀ j, 0 ≤ g j) (H ε : ℝ)
    (Y : Finset (Fin m)) :
    let e := Tuple.sort t; let Ubar := ∑ j : Fin m, f j * t j; let s := fptasStep m ε Ubar
    let K := Nat.floor (Ubar / s)
    let kY := fptasRoundedIdx (t ∘ e) (f ∘ e) s (Y.map e.symm.toEmbedding) m
    portfolioVal 0 t f Y - (m : ℝ) * s ≤ (kY : ℝ) * s ∧ kY ≤ K ∧
      fptasCostSorted (t ∘ e) (f ∘ e) (g ∘ e) s m kY ≤ ((∑ j ∈ Y, g j : ℝ) : WithTop ℝ) ∧
      (IsFeasiblePortfolio g H Y → (kY : ℝ) * s ≤ (fptasKStar t f g H ε : ℝ) * s) := by
  dsimp only; set e := Tuple.sort t; set Ubar := ∑ j : Fin m, f j * t j
  set s := fptasStep m ε Ubar; set K := Nat.floor (Ubar / s)
  set Y' := Y.map e.symm.toEmbedding; set kY := fptasRoundedIdx (t ∘ e) (f ∘ e) s Y' m
  have hs := fptasStep_pos m ε Ubar
  have hf' : ∀ i, 0 ≤ (f ∘ e) i ∧ (f ∘ e) i ≤ 1 := fun i ↦ hf (e i)
  have hS : Y'.filter (fun i : Fin m ↦ i.1 < m) = Y' := by
    ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; exact i.isLt
  have hval_eq : portfolioVal 0 (t ∘ e) (f ∘ e) Y' = portfolioVal 0 t f Y := by
    rw [portfolioVal_comp_equiv e 0 t f Y', show Y'.map e.toEmbedding = Y by ext i; simp [Y']]
  obtain ⟨hle_val, herr⟩ := fptasRoundedIdx_mul_le_and_err (Tuple.monotone_sort t) hf'
    (fun i ↦ ht (e i)) hs Y' m
  rw [hS, hval_eq] at hle_val herr
  have hcard : (Y'.card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Finset.card_le_univ Y').trans_eq (Fintype.card_fin m)
  have hkY_le_K : kY ≤ K := Nat.le_floor ((le_div_iff₀ hs).mpr (hle_val.trans
    ((portfolioVal_le_sum hf ht Y).trans
      (Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg (hf j).1 (ht j)))))
  have hcost_Y : fptasCostSorted (t ∘ e) (f ∘ e) (g ∘ e) s m kY ≤
      ((∑ j ∈ Y, g j : ℝ) : WithTop ℝ) := by
    have h := fptasCostSorted_fptasRoundedIdx_le (Tuple.monotone_sort t) hf'
      (fun i ↦ ht (e i)) (fun i ↦ hg (e i)) hs Y' m
    rw [hS] at h; rwa [← show ∑ i ∈ Y', g (e i) = ∑ j ∈ Y, g j by simp [Y']]
  refine ⟨by linarith [herr.trans (mul_le_mul_of_nonneg_right hcard hs.le)], hkY_le_K, hcost_Y,
    fun hfeas ↦ ?_⟩
  rw [isFeasiblePortfolio_iff] at hfeas
  have hcost_H : ((fptasBuildTable (t ∘ e) (f ∘ e) (g ∘ e) s K).getD m []).getD kY ⊤ ≤
      (H : WithTop ℝ) := by
    rw [fptasBuildTable_getD (t ∘ e) hf' (g ∘ e) hs K le_rfl hkY_le_K]
    exact hcost_Y.trans (WithTop.coe_le_coe.mpr hfeas)
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by rw [fptasKStar_def]; exact le_fptasBestIdx _ K H hkY_le_K hcost_H)) hs.le

/-- **Theorem (Validity of Algorithm 4, `(1 - ε)`-approximation in closed form)**:
for `m ≥ 1`, `0 < ε < 1`, `0 < f j ≤ 1`, `0 < t j`, `0 ≤ g j ≤ H`, and `0 < H`, every feasible
portfolio `Y` satisfies
`(1 - ε) * portfolioVal 0 t f Y ≤ portfolioVal 0 t f (ellisFPTAS t f g H ε)`. -/
theorem ellisFPTAS_approx (t f g : Fin m → ℝ) (H ε : ℝ) (hm : 1 ≤ m)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hf : ∀ j, 0 < f j ∧ f j ≤ 1) (ht : ∀ j, 0 < t j)
    (hg : ∀ j, 0 ≤ g j ∧ g j ≤ H) (hH : 0 < H) :
    IsFeasiblePortfolio g H (ellisFPTAS t f g H ε) ∧
      ∀ Y : Finset (Fin m), IsFeasiblePortfolio g H Y →
        (1 - ε) * portfolioVal 0 t f Y ≤ portfolioVal 0 t f (ellisFPTAS t f g H ε) := by
  have hf' : ∀ j, 0 ≤ f j ∧ f j ≤ 1 := fun j ↦ ⟨(hf j).1.le, (hf j).2⟩
  refine ⟨ellisFPTAS_isFeasiblePortfolio t hf' g hH.le ε, fun Y hY ↦ ?_⟩
  obtain ⟨X, hX⟩ := exists_isOptimalPortfolio 0 t f g hH.le; rw [isOptimalPortfolio_iff] at hX
  set Ubar := ∑ j : Fin m, f j * t j; set s := fptasStep m ε Ubar
  have hUbar_pos : 0 < Ubar := by
    obtain ⟨j₀⟩ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hf' j).1 (ht j).le)
      ⟨j₀, Finset.mem_univ j₀, mul_pos (hf j₀).1 (ht j₀)⟩
  have hUbar_le_mX : Ubar ≤ (m : ℝ) * portfolioVal 0 t f X := by
    calc Ubar = ∑ j : Fin m, f j * t j := rfl
      _ ≤ ∑ _j : Fin m, portfolioVal 0 t f X := Finset.sum_le_sum fun j _ ↦ by
        rw [← show portfolioVal 0 t f {j} = f j * t j from by rw [portfolioVal_singleton]; ring]
        exact hX.2 {j} (by rw [isFeasiblePortfolio_iff, Finset.sum_singleton]; exact (hg j).2)
      _ = (m : ℝ) * portfolioVal 0 t f X := by simp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hstep_le : (m : ℝ) * s ≤ ε * portfolioVal 0 t f X := by
    calc (m : ℝ) * s ≤ (m : ℝ) * (ε * Ubar / (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (fptasStep_le hm hε0 hUbar_pos) hm_pos.le
      _ = ε * (Ubar / (m : ℝ)) := by field_simp [hm_pos.ne']
      _ ≤ ε * portfolioVal 0 t f X :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hm_pos).mpr (by linarith)) hε0.le
  obtain ⟨hround_X, _, _, hkX_le⟩ :=
    rounded_portfolio_le t hf' (fun j ↦ (ht j).le) (fun j ↦ (hg j).1) H ε X
  have hkstar_le_W := kstar_mul_step_le_portfolioVal t hf' g hH.le ε
  calc (1 - ε) * portfolioVal 0 t f Y ≤ (1 - ε) * portfolioVal 0 t f X :=
        mul_le_mul_of_nonneg_left (hX.2 Y hY) (sub_nonneg.mpr hε1.le)
    _ ≤ portfolioVal 0 t f (ellisFPTAS t f g H ε) := by linarith [hkX_le hX.1]

/-- **Theorem (Validity of Algorithm 4, probabilistic `portfolioValRV` form)**: for independent
Bernoulli admissions `Z j ~ Ber(1, 0, f j)` with `f j > 0`, `m ≥ 1`, `0 < ε < 1`, `0 < t j`,
`0 ≤ g j ≤ H`, and `0 < H`, `ellisFPTAS` returns a feasible `(1 - ε)`-optimal portfolio for
`portfolioValRV P 0 t Z`. -/
theorem ellisFPTAS_approxRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (t : Fin m → ℝ) {f : Fin m → I} (g : Fin m → ℝ) {Z : Fin m → Ω → ℝ} (H ε : ℝ)
    (hind : iIndepFun Z P) (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P)
    (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1) (hf : ∀ j, 0 < (f j : ℝ))
    (ht : ∀ j, 0 < t j) (hg : ∀ j, 0 ≤ g j ∧ g j ≤ H) (hH : 0 < H) :
    IsFeasiblePortfolio g H (ellisFPTAS t (fun j ↦ (f j : ℝ)) g H ε) ∧
      ∀ Y : Finset (Fin m), IsFeasiblePortfolio g H Y →
        (1 - ε) * portfolioValRV P 0 t Z Y ≤
          portfolioValRV P 0 t Z (ellisFPTAS t (fun j ↦ (f j : ℝ)) g H ε) := by
  obtain ⟨hfeas, happrox⟩ := ellisFPTAS_approx t (fun j ↦ (f j : ℝ)) g H ε hm hε0 hε1
    (fun j ↦ ⟨hf j, unitInterval.le_one (f j)⟩) ht hg hH
  refine ⟨hfeas, fun Y hY ↦ ?_⟩
  simp only [portfolioValRV_eq_portfolioVal hind hlaw le_rfl (fun j ↦ (ht j).le)]
  exact happrox Y hY

/-- Comparison/merge operation count for top-down merge sort on `n` elements in Algorithm 4. -/
def fptasMergeSortOps : ℕ → ℕ
  | 0 => 0 | 1 => 0
  | n + 2 => let k := (n + 2) / 2; fptasMergeSortOps k + fptasMergeSortOps (n + 2 - k) + (n + 2)
termination_by n => n
decreasing_by all_goals omega
/-- Definitional recursion equation for `fptasMergeSortOps`. -/
theorem fptasMergeSortOps_succ_succ (n : ℕ) :
    fptasMergeSortOps (n + 2) =
      let k := (n + 2) / 2; fptasMergeSortOps k + fptasMergeSortOps (n + 2 - k) + (n + 2) := by
  rw [fptasMergeSortOps]
private lemma fptasMergeSortOps_le_mul_clog (n : ℕ) : fptasMergeSortOps n ≤ n * Nat.clog 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [fptasMergeSortOps] | 1 => simp [fptasMergeSortOps]
    | n + 2 =>
      let N := n + 2; let k := N / 2; let r := N - k
      have hc_pos : 1 ≤ Nat.clog 2 N := by
        rw [Nat.one_le_iff_ne_zero]; intro h0
        have hle := Nat.le_pow_clog (by norm_num : 1 < 2) N; rw [h0, pow_zero] at hle; omega
      have hN_pow : N ≤ 2 * 2 ^ (Nat.clog 2 N - 1) := by
        have hle := Nat.le_pow_clog (by norm_num : 1 < 2) N
        rwa [← Nat.sub_add_cancel hc_pos, pow_succ'] at hle
      have ihk := (ih k (by omega)).trans (Nat.mul_le_mul_left k
        ((Nat.clog_le_iff_le_pow (by norm_num)).mpr (by omega) : Nat.clog 2 k ≤ Nat.clog 2 N - 1))
      have ihr := (ih r (by omega)).trans (Nat.mul_le_mul_left r
        ((Nat.clog_le_iff_le_pow (by norm_num)).mpr (by omega) : Nat.clog 2 r ≤ Nat.clog 2 N - 1))
      rw [fptasMergeSortOps_succ_succ]
      change fptasMergeSortOps k + fptasMergeSortOps r + N ≤ N * Nat.clog 2 N
      exact (by omega : fptasMergeSortOps k + fptasMergeSortOps r + N ≤
        k * (Nat.clog 2 N - 1) + r * (Nat.clog 2 N - 1) + N).trans_eq (by
          rw [← add_mul, show k + r = N from by omega, ← mul_add_one, Nat.sub_add_cancel hc_pos])

/-- Explicit operation count for Algorithm 4 (`ellisFPTAS`): merge sort, `(m + 1) × (K + 1)`
DP table construction (`fptasBuildTable_cellCount`), `(K + 1)`-step `fptasBestIdx` scan
(`paper.tex:1459`), and `m`-step backtracking (returning `0` when `m = 0`). -/
noncomputable def ellisFPTASOps (m : ℕ) (ε Ubar : ℝ) : ℕ :=
  if m = 0 then 0
  else
    let s := fptasStep m ε Ubar
    let K := Nat.floor (Ubar / s)
    fptasMergeSortOps m +
      ((fptasBuildTable (fun _ : Fin m ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) s K).map
        List.length).sum +
      (K + 1) + m
/-- Definitional formula for `ellisFPTASOps` (with table fill simplified via
`fptasBuildTable_cellCount`). -/
theorem ellisFPTASOps_def (m : ℕ) (ε Ubar : ℝ) :
    ellisFPTASOps m ε Ubar = if m = 0 then 0 else
      let K := Nat.floor (Ubar / fptasStep m ε Ubar)
      fptasMergeSortOps m + (m + 1) * (K + 1) + (K + 1) + m := by
  simp only [ellisFPTASOps, fptasBuildTable_cellCount]

private lemma fptasGrid_succ_bound_aux {m : ℕ} {ε Ubar : ℝ} (hm : 1 ≤ m) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hU : 0 < Ubar) :
    (Nat.floor (Ubar / fptasStep m ε Ubar) : ℝ) + 1 ≤ 11 * (m : ℝ) ^ 2 / ε := by
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have h1_lt : (1 : ℝ) < (m : ℝ) ^ 2 / ε := by
    rw [lt_div_iff₀ hε0, one_mul]; exact hε1.trans_le (by nlinarith)
  have hgrid := fptasGridSize_lt hm hε0 hU; push_cast at hgrid
  have hsum : 10 * (m : ℝ) ^ 2 / ε + (m : ℝ) ^ 2 / ε = 11 * (m : ℝ) ^ 2 / ε := by ring
  linarith

private lemma fptasTable_cells_bound_aux {m : ℕ} {ε Ubar : ℝ} (hm : 1 ≤ m) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hU : 0 < Ubar) :
    ((m : ℝ) + 1) * ((Nat.floor (Ubar / fptasStep m ε Ubar) : ℝ) + 1) ≤ 22 * (m : ℝ) ^ 3 / ε := by
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hK := fptasGrid_succ_bound_aux hm hε0 hε1 hU
  calc ((m : ℝ) + 1) * ((Nat.floor (Ubar / fptasStep m ε Ubar) : ℝ) + 1)
        ≤ (2 * (m : ℝ)) * (11 * (m : ℝ) ^ 2 / ε) :=
      mul_le_mul (by linarith) hK (by positivity) (by positivity)
    _ = 22 * (m : ℝ) ^ 3 / ε := by ring

/-- **`O(m^3 / ε)` lookup-table cell-count bound** for `fptasBuildTable`. -/
theorem fptasBuildTable_cellCount_bound (t' f' g' : Fin m → ℝ) {ε Ubar : ℝ}
    (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1) (hU : 0 < Ubar) :
    (((fptasBuildTable t' f' g' (fptasStep m ε Ubar)
        (Nat.floor (Ubar / fptasStep m ε Ubar))).map List.length).sum : ℝ) ≤
      22 * (m : ℝ) ^ 3 / ε := by
  rw [fptasBuildTable_cellCount]; push_cast; exact fptasTable_cells_bound_aux hm hε0 hε1 hU

/-- **`O(m^3 / ε)` operation-count complexity bound** (`≤ 35 * m^3 / ε`) for Algorithm 4
(`ellisFPTAS`) when `1 ≤ m`, `0 < ε < 1`, and `0 < Ubar`. -/
theorem ellisFPTASOps_bound {m : ℕ} {ε Ubar : ℝ} (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hU : 0 < Ubar) : (ellisFPTASOps m ε Ubar : ℝ) ≤ 35 * (m : ℝ) ^ 3 / ε := by
  rw [ellisFPTASOps_def]; simp only [show m ≠ 0 from by omega, ↓reduceIte]; push_cast
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hsq_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have htable := fptasTable_cells_bound_aux hm hε0 hε1 hU
  have h11 : 11 * (m : ℝ) ^ 2 / ε ≤ 11 * (m : ℝ) ^ 3 / ε :=
    div_le_div_of_nonneg_right (by nlinarith) hε0.le
  have hscan : (Nat.floor (Ubar / fptasStep m ε Ubar) : ℝ) + 1 ≤ 11 * (m : ℝ) ^ 3 / ε :=
    (fptasGrid_succ_bound_aux hm hε0 hε1 hU).trans h11
  have hclog_le : Nat.clog 2 m ≤ m :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  have h1' : (fptasMergeSortOps m : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
    exact_mod_cast (fptasMergeSortOps_le_mul_clog m).trans (Nat.mul_le_mul_left m hclog_le)
  have hsort : (fptasMergeSortOps m : ℝ) ≤ (m : ℝ) ^ 3 / ε :=
    (h1'.trans (by nlinarith)).trans ((div_one _).symm.trans_le
      (div_le_div_of_nonneg_left (by positivity) hε0 hε1.le))
  have hm_le : (m : ℝ) ≤ (m : ℝ) ^ 3 / ε :=
    (by nlinarith : (m : ℝ) ≤ (m : ℝ) ^ 3).trans ((div_one _).symm.trans_le
      (div_le_div_of_nonneg_left (by positivity) hε0 hε1.le))
  calc (fptasMergeSortOps m : ℝ) +
        ((m : ℝ) + 1) * ((Nat.floor (Ubar / fptasStep m ε Ubar) : ℝ) + 1) +
        ((Nat.floor (Ubar / fptasStep m ε Ubar) : ℝ) + 1) + (m : ℝ)
      ≤ (m : ℝ) ^ 3 / ε + 22 * (m : ℝ) ^ 3 / ε + 11 * (m : ℝ) ^ 3 / ε + (m : ℝ) ^ 3 / ε := by
        linarith
    _ = 35 * (m : ℝ) ^ 3 / ε := by ring

end Validity

/-! ### 5. Base-2 Integer-Scaled FPTAS Variant (Section 5.1) -/

section BinaryVariant
variable {m : ℕ}

/-- Target grid index `k*_2` for the Section 5.1 base-2 binary fixed-point variant (`s = 2^{-P_2}`,
equivalently integer-scaled multiples of `2^{P_2}`). -/
noncomputable def fptasKStarBinary (t f g : Fin m → ℝ) (H ε : ℝ) : ℕ :=
  let e := Tuple.sort t; let Ubar := ∑ j : Fin m, f j * t j; let s := fptasStep2 m ε Ubar
  let K := Nat.floor (Ubar / s)
  fptasBestIdx ((fptasBuildTable (t ∘ e) (f ∘ e) (g ∘ e) s K).getD m []) K H
/-- Definitional formula for `fptasKStarBinary`. -/
theorem fptasKStarBinary_def (t f g : Fin m → ℝ) (H ε : ℝ) :
    fptasKStarBinary t f g H ε =
      let e := Tuple.sort t; let Ubar := ∑ j : Fin m, f j * t j; let s := fptasStep2 m ε Ubar
      let K := Nat.floor (Ubar / s)
      fptasBestIdx ((fptasBuildTable (t ∘ e) (f ∘ e) (g ∘ e) s K).getD m []) K H := rfl

/-- Section 5.1 base-2 binary fixed-point FPTAS solver (replacing `10^{-P}` with `2^{-P_2}`). -/
noncomputable def ellisFPTASBinary (t f g : Fin m → ℝ) (H ε : ℝ) : Finset (Fin m) :=
  let e := Tuple.sort t; let Ubar := ∑ j : Fin m, f j * t j; let s := fptasStep2 m ε Ubar
  let K := Nat.floor (Ubar / s); let table := fptasBuildTable (t ∘ e) (f ∘ e) (g ∘ e) s K
  (fptasTableBacktrack (t ∘ e) (f ∘ e) s table m
    (fptasBestIdx (table.getD m []) K H)).map e.toEmbedding
/-- Definitional formula for `ellisFPTASBinary`. -/
theorem ellisFPTASBinary_def (t f g : Fin m → ℝ) (H ε : ℝ) :
    ellisFPTASBinary t f g H ε =
      let e := Tuple.sort t; let Ubar := ∑ j : Fin m, f j * t j; let s := fptasStep2 m ε Ubar
      let K := Nat.floor (Ubar / s); let table := fptasBuildTable (t ∘ e) (f ∘ e) (g ∘ e) s K
      (fptasTableBacktrack (t ∘ e) (f ∘ e) s table m
        (fptasBestIdx (table.getD m []) K H)).map e.toEmbedding := rfl

private lemma ellisFPTASBinary_eq_backtrack (t : Fin m → ℝ) {f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (g : Fin m → ℝ) (H ε : ℝ) :
    ellisFPTASBinary t f g H ε =
      let e := Tuple.sort t; let Ubar := ∑ j : Fin m, f j * t j; let s := fptasStep2 m ε Ubar
      (fptasBacktrack (t ∘ e) (f ∘ e) (g ∘ e) s m (fptasKStarBinary t f g H ε)).map
        e.toEmbedding := by
  rw [ellisFPTASBinary_def, fptasKStarBinary_def]; dsimp only
  exact congrArg (Finset.map (Tuple.sort t).toEmbedding)
    (fptasTableBacktrack_eq_fptasBacktrack (t ∘ Tuple.sort t) (fun i ↦ hf (Tuple.sort t i))
      (g ∘ Tuple.sort t) (fptasStep2_pos m ε _) _ le_rfl (fptasBestIdx_le _ _ _))

private lemma fptasCostSorted_kStarBinary_le (t : Fin m → ℝ) {f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (g : Fin m → ℝ) {H : ℝ} (hH : 0 ≤ H) (ε : ℝ) :
    let e := Tuple.sort t; let Ubar := ∑ j : Fin m, f j * t j; let s := fptasStep2 m ε Ubar
    fptasCostSorted (t ∘ e) (f ∘ e) (g ∘ e) s m (fptasKStarBinary t f g H ε) ≤
      (H : WithTop ℝ) := by
  dsimp only; set e := Tuple.sort t; set Ubar := ∑ j : Fin m, f j * t j
  set s := fptasStep2 m ε Ubar; set K := Nat.floor (Ubar / s); have hs := fptasStep2_pos m ε Ubar
  have hf' : ∀ i, 0 ≤ (f ∘ e) i ∧ (f ∘ e) i ≤ 1 := fun i ↦ hf (e i)
  have hspec := fptasBestIdx_spec ((fptasBuildTable (t ∘ e) (f ∘ e) (g ∘ e) s K).getD m []) K H
    (by rw [fptasBuildTable_getD (t ∘ e) hf' (g ∘ e) hs K le_rfl (Nat.zero_le K),
        fptasCostSorted_k_zero]; exact WithTop.coe_le_coe.mpr hH)
  rw [fptasKStarBinary_def]; dsimp only
  rwa [← fptasBuildTable_getD (t ∘ e) hf' (g ∘ e) hs K le_rfl (fptasBestIdx_le _ _ _)]

/-- Feasibility of the portfolio returned by the Section 5.1 base-2 binary FPTAS. -/
theorem ellisFPTASBinary_isFeasiblePortfolio (t : Fin m → ℝ) {f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (g : Fin m → ℝ) {H : ℝ} (hH : 0 ≤ H) (ε : ℝ) :
    IsFeasiblePortfolio g H (ellisFPTASBinary t f g H ε) := by
  rw [isFeasiblePortfolio_iff, ellisFPTASBinary_eq_backtrack t hf g H ε]; dsimp only
  rw [Finset.sum_map]
  exact WithTop.coe_le_coe.mp ((fptasBacktrack_cost_le _ _ _ _ _ _).trans
    (fptasCostSorted_kStarBinary_le t hf g hH ε))

/-- **Section 5.1 binary FPTAS `(1 - ε)`-approximation (closed form)**: replacing base `10` with
base `2` preserves feasibility and `(1 - ε)`-optimality. -/
theorem ellisFPTASBinary_approx (t f g : Fin m → ℝ) (H ε : ℝ) (hm : 1 ≤ m)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hf : ∀ j, 0 < f j ∧ f j ≤ 1) (ht : ∀ j, 0 < t j)
    (hg : ∀ j, 0 ≤ g j ∧ g j ≤ H) (hH : 0 < H) :
    IsFeasiblePortfolio g H (ellisFPTASBinary t f g H ε) ∧
      ∀ Y : Finset (Fin m), IsFeasiblePortfolio g H Y →
        (1 - ε) * portfolioVal 0 t f Y ≤ portfolioVal 0 t f (ellisFPTASBinary t f g H ε) := by
  have hf' : ∀ j, 0 ≤ f j ∧ f j ≤ 1 := fun j ↦ ⟨(hf j).1.le, (hf j).2⟩
  refine ⟨ellisFPTASBinary_isFeasiblePortfolio t hf' g hH.le ε, fun Y hY ↦ ?_⟩
  obtain ⟨X, hX⟩ := exists_isOptimalPortfolio 0 t f g hH.le; rw [isOptimalPortfolio_iff] at hX
  set e := Tuple.sort t; set Ubar := ∑ j : Fin m, f j * t j; set s := fptasStep2 m ε Ubar
  set K := Nat.floor (Ubar / s); have hs := fptasStep2_pos m ε Ubar
  have hf_e : ∀ i, 0 ≤ (f ∘ e) i ∧ (f ∘ e) i ≤ 1 := fun i ↦ hf' (e i)
  have hUbar_pos : 0 < Ubar := by
    obtain ⟨j₀⟩ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hf' j).1 (ht j).le)
      ⟨j₀, Finset.mem_univ j₀, mul_pos (hf j₀).1 (ht j₀)⟩
  have hUbar_le_mX : Ubar ≤ (m : ℝ) * portfolioVal 0 t f X := by
    calc Ubar = ∑ j : Fin m, f j * t j := rfl
      _ ≤ ∑ _j : Fin m, portfolioVal 0 t f X := Finset.sum_le_sum fun j _ ↦ by
        rw [← show portfolioVal 0 t f {j} = f j * t j from by rw [portfolioVal_singleton]; ring]
        exact hX.2 {j} (by rw [isFeasiblePortfolio_iff, Finset.sum_singleton]; exact (hg j).2)
      _ = (m : ℝ) * portfolioVal 0 t f X := by simp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hstep_le : (m : ℝ) * s ≤ ε * portfolioVal 0 t f X := by
    calc (m : ℝ) * s ≤ (m : ℝ) * (ε * Ubar / (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (fptasStep2_le hm hε0 hUbar_pos) hm_pos.le
      _ = ε * (Ubar / (m : ℝ)) := by field_simp [hm_pos.ne']
      _ ≤ ε * portfolioVal 0 t f X :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hm_pos).mpr (by linarith)) hε0.le
  set X' := X.map e.symm.toEmbedding; set kX := fptasRoundedIdx (t ∘ e) (f ∘ e) s X' m
  have hS : X'.filter (fun i : Fin m ↦ i.1 < m) = X' := by
    ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; exact i.isLt
  have hval_eq : portfolioVal 0 (t ∘ e) (f ∘ e) X' = portfolioVal 0 t f X := by
    rw [portfolioVal_comp_equiv e 0 t f X', show X'.map e.toEmbedding = X by ext i; simp [X']]
  obtain ⟨hle_val, herr⟩ := fptasRoundedIdx_mul_le_and_err (Tuple.monotone_sort t) hf_e
    (fun i ↦ (ht (e i)).le) hs X' m
  rw [hS, hval_eq] at hle_val herr
  have hcard : (X'.card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Finset.card_le_univ X').trans_eq (Fintype.card_fin m)
  have hkX_le_K : kX ≤ K := Nat.le_floor ((le_div_iff₀ hs).mpr (hle_val.trans
    ((portfolioVal_le_sum hf' (fun j ↦ (ht j).le) X).trans
      (Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg (hf' j).1 (ht j).le))))
  have hcost_X : fptasCostSorted (t ∘ e) (f ∘ e) (g ∘ e) s m kX ≤
      ((∑ j ∈ X, g j : ℝ) : WithTop ℝ) := by
    have h := fptasCostSorted_fptasRoundedIdx_le (Tuple.monotone_sort t) hf_e
      (fun i ↦ (ht (e i)).le) (fun i ↦ (hg (e i)).1) hs X' m
    rw [hS] at h; rwa [← show ∑ i ∈ X', g (e i) = ∑ j ∈ X, g j by simp [X']]
  have hcost_H : ((fptasBuildTable (t ∘ e) (f ∘ e) (g ∘ e) s K).getD m []).getD kX ⊤ ≤
      (H : WithTop ℝ) := by
    rw [fptasBuildTable_getD (t ∘ e) hf_e (g ∘ e) hs K le_rfl hkX_le_K]
    exact hcost_X.trans (WithTop.coe_le_coe.mpr
      (by have h := hX.1; rwa [isFeasiblePortfolio_iff] at h))
  have hkX_le_star : (kX : ℝ) * s ≤ (fptasKStarBinary t f g H ε : ℝ) * s :=
    mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by rw [fptasKStarBinary_def]; exact le_fptasBestIdx _ K H hkX_le_K hcost_H))
      hs.le
  have hkstar_le_W : (fptasKStarBinary t f g H ε : ℝ) * s ≤
      portfolioVal 0 t f (ellisFPTASBinary t f g H ε) := by
    rw [ellisFPTASBinary_eq_backtrack t hf' g H ε]; dsimp only
    rw [← portfolioVal_comp_equiv e]
    exact fptasBacktrack_val_ge (Tuple.monotone_sort t) hf_e (g ∘ e) hs m
      (fptasKStarBinary t f g H ε)
      ((fptasCostSorted_kStarBinary_le t hf' g hH.le ε).trans_lt (WithTop.coe_lt_top H))
  have hround_X : portfolioVal 0 t f X - (m : ℝ) * s ≤ (kX : ℝ) * s := by
    linarith [herr.trans (mul_le_mul_of_nonneg_right hcard hs.le)]
  calc (1 - ε) * portfolioVal 0 t f Y ≤ (1 - ε) * portfolioVal 0 t f X :=
        mul_le_mul_of_nonneg_left (hX.2 Y hY) (sub_nonneg.mpr hε1.le)
    _ ≤ portfolioVal 0 t f (ellisFPTASBinary t f g H ε) := by linarith

/-- **Section 5.1 binary FPTAS `(1 - ε)`-approximation (`portfolioValRV` form)**. -/
theorem ellisFPTASBinary_approxRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (t : Fin m → ℝ) {f : Fin m → I} (g : Fin m → ℝ) {Z : Fin m → Ω → ℝ} (H ε : ℝ)
    (hind : iIndepFun Z P) (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P)
    (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1) (hf : ∀ j, 0 < (f j : ℝ))
    (ht : ∀ j, 0 < t j) (hg : ∀ j, 0 ≤ g j ∧ g j ≤ H) (hH : 0 < H) :
    IsFeasiblePortfolio g H (ellisFPTASBinary t (fun j ↦ (f j : ℝ)) g H ε) ∧
      ∀ Y : Finset (Fin m), IsFeasiblePortfolio g H Y →
        (1 - ε) * portfolioValRV P 0 t Z Y ≤
          portfolioValRV P 0 t Z (ellisFPTASBinary t (fun j ↦ (f j : ℝ)) g H ε) := by
  obtain ⟨hfeas, happrox⟩ := ellisFPTASBinary_approx t (fun j ↦ (f j : ℝ)) g H ε hm hε0 hε1
    (fun j ↦ ⟨hf j, unitInterval.le_one (f j)⟩) ht hg hH
  refine ⟨hfeas, fun Y hY ↦ ?_⟩
  simp only [portfolioValRV_eq_portfolioVal hind hlaw le_rfl (fun j ↦ (ht j).le)]
  exact happrox Y hY

/-- Operation count for the Section 5.1 base-2 binary fixed-point FPTAS: merge sort,
`(m + 1) × (K + 1)` DP table construction (`fptasBuildTable_cellCount`), `(K + 1)`-step
`fptasBestIdx` scan (`paper.tex:1459`), and `m`-step backtracking (returning `0` when `m = 0`). -/
noncomputable def ellisFPTASBinaryOps (m : ℕ) (ε Ubar : ℝ) : ℕ :=
  if m = 0 then 0
  else
    let s := fptasStep2 m ε Ubar
    let K := Nat.floor (Ubar / s)
    fptasMergeSortOps m +
      ((fptasBuildTable (fun _ : Fin m ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) s K).map
        List.length).sum +
      (K + 1) + m
/-- Definitional formula for `ellisFPTASBinaryOps` (with table fill simplified via
`fptasBuildTable_cellCount`). -/
theorem ellisFPTASBinaryOps_def (m : ℕ) (ε Ubar : ℝ) :
    ellisFPTASBinaryOps m ε Ubar = if m = 0 then 0 else
      let K := Nat.floor (Ubar / fptasStep2 m ε Ubar)
      fptasMergeSortOps m + (m + 1) * (K + 1) + (K + 1) + m := by
  simp only [ellisFPTASBinaryOps, fptasBuildTable_cellCount]

/-- **`O(m^3 / ε)` complexity bound** for the Section 5.1 binary FPTAS (`≤ 11 * m^3 / ε`). -/
theorem ellisFPTASBinaryOps_bound {m : ℕ} {ε Ubar : ℝ} (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hU : 0 < Ubar) : (ellisFPTASBinaryOps m ε Ubar : ℝ) ≤ 11 * (m : ℝ) ^ 3 / ε := by
  rw [ellisFPTASBinaryOps_def]; simp only [show m ≠ 0 from by omega, ↓reduceIte]; push_cast
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have h1_lt : (1 : ℝ) < (m : ℝ) ^ 2 / ε := by
    rw [lt_div_iff₀ hε0, one_mul]; exact hε1.trans_le (by nlinarith)
  have hfl := Nat.floor_le (div_nonneg hU.le (fptasStep2_pos m ε Ubar).le)
  have hK : (Nat.floor (Ubar / fptasStep2 m ε Ubar) : ℝ) + 1 ≤ 3 * (m : ℝ) ^ 2 / ε := by
    have hlt := div_fptasStep2_lt hm hε0 hU
    have hsum : 2 * (m : ℝ) ^ 2 / ε + (m : ℝ) ^ 2 / ε = 3 * (m : ℝ) ^ 2 / ε := by ring
    linarith
  have htable : ((m : ℝ) + 1) * ((Nat.floor (Ubar / fptasStep2 m ε Ubar) : ℝ) + 1) ≤
      6 * (m : ℝ) ^ 3 / ε :=
    (mul_le_mul (by linarith : (m : ℝ) + 1 ≤ 2 * (m : ℝ)) hK (by positivity)
      (by positivity)).trans_eq (by ring)
  have h3 : 3 * (m : ℝ) ^ 2 / ε ≤ 3 * (m : ℝ) ^ 3 / ε :=
    div_le_div_of_nonneg_right (by nlinarith) hε0.le
  have hscan : (Nat.floor (Ubar / fptasStep2 m ε Ubar) : ℝ) + 1 ≤ 3 * (m : ℝ) ^ 3 / ε :=
    hK.trans h3
  have hclog_le : Nat.clog 2 m ≤ m :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  have h1' : (fptasMergeSortOps m : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
    exact_mod_cast (fptasMergeSortOps_le_mul_clog m).trans (Nat.mul_le_mul_left m hclog_le)
  have hsort : (fptasMergeSortOps m : ℝ) ≤ (m : ℝ) ^ 3 / ε :=
    (h1'.trans (by nlinarith)).trans ((div_one _).symm.trans_le
      (div_le_div_of_nonneg_left (by positivity) hε0 hε1.le))
  have hm_le : (m : ℝ) ≤ (m : ℝ) ^ 3 / ε :=
    (by nlinarith : (m : ℝ) ≤ (m : ℝ) ^ 3).trans ((div_one _).symm.trans_le
      (div_le_div_of_nonneg_left (by positivity) hε0 hε1.le))
  calc (fptasMergeSortOps m : ℝ) +
        ((m : ℝ) + 1) * ((Nat.floor (Ubar / fptasStep2 m ε Ubar) : ℝ) + 1) +
        ((Nat.floor (Ubar / fptasStep2 m ε Ubar) : ℝ) + 1) + (m : ℝ)
      ≤ (m : ℝ) ^ 3 / ε + 6 * (m : ℝ) ^ 3 / ε + 3 * (m : ℝ) ^ 3 / ε + (m : ℝ) ^ 3 / ε := by
        linarith
    _ = 11 * (m : ℝ) ^ 3 / ε := by ring

end BinaryVariant

/-! ### 6. Concrete Non-Vacuity and Sharpness Benchmarks (Section 4.1 Market) -/

section Benchmarks

private lemma fptasPrecision_eq_of_bounds {m : ℕ} {ε Ubar : ℝ} (P : ℤ)
    (hpos : 0 < (m : ℝ) ^ 2 / (ε * Ubar))
    (hlo : (10 : ℝ) ^ ((P : ℝ) - 1) < (m : ℝ) ^ 2 / (ε * Ubar))
    (hhi : (m : ℝ) ^ 2 / (ε * Ubar) ≤ (10 : ℝ) ^ (P : ℝ)) : fptasPrecision m ε Ubar = P :=
  fptasPrecision_def m ε Ubar ▸ Int.ceil_eq_iff.mpr
    ⟨(Real.lt_logb_iff_rpow_lt (by norm_num) hpos).mpr hlo,
      (Real.logb_le_iff_le_rpow (by norm_num) hpos).mpr hhi⟩

private lemma fptasPrecision2_eq_of_bounds {m : ℕ} {ε Ubar : ℝ} (P : ℤ)
    (hpos : 0 < (m : ℝ) ^ 2 / (ε * Ubar))
    (hlo : (2 : ℝ) ^ ((P : ℝ) - 1) < (m : ℝ) ^ 2 / (ε * Ubar))
    (hhi : (m : ℝ) ^ 2 / (ε * Ubar) ≤ (2 : ℝ) ^ (P : ℝ)) : fptasPrecision2 m ε Ubar = P :=
  fptasPrecision2_def m ε Ubar ▸ Int.ceil_eq_iff.mpr
    ⟨(Real.lt_logb_iff_rpow_lt (by norm_num) hpos).mpr hlo,
      (Real.logb_le_iff_le_rpow (by norm_num) hpos).mpr hhi⟩

private lemma dp_top_step_one {m : ℕ} (t f g : Fin m → ℝ) {j : ℕ} (hj : j < m)
    (ht : t ⟨j, hj⟩ = 1) (hf : f ⟨j, hj⟩ = 1 / 2)
    (hprev : ∀ k, 1 ≤ k → fptasCostSorted t f g 1 j k = ⊤) :
    ∀ k, 1 ≤ k → fptasCostSorted t f g 1 (j + 1) k = ⊤ := fun k hk ↦ by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  by_cases hk0 : k' = 0
  · subst hk0
    rw [fptasCostSorted_succ_of_le t f g 1 hj (by rw [ht]; norm_num),
      show fptasPrevIdx 1 (t ⟨j, hj⟩) (f ⟨j, hj⟩) 1 = 1 from by
        rw [fptasPrevIdx_ne_one (by rw [hf]; norm_num), ht, hf]; norm_num [fpRound_def],
      hprev 1 le_rfl]; simp
  · refine fptasCostSorted_succ_of_lt t f g 1 hj ?_
    rw [ht]; push_cast
    linarith [show (1 : ℝ) < (k' : ℝ) + 1 from by exact_mod_cast (by omega : 1 < k' + 1)]

private lemma section41_sort_three : Tuple.sort (![1, 1, 219] : Fin 3 → ℝ) = Equiv.refl _ :=
  Tuple.sort_eq_refl_iff_monotone.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num
private lemma section41_sort_two : Tuple.sort (![1, 1] : Fin 2 → ℝ) = Equiv.refl _ :=
  Tuple.sort_eq_refl_iff_monotone.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num

private lemma section41_prec_three :
    let t : Fin 3 → ℝ := ![1, 1, 219]; let f : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
    ∑ j : Fin 3, f j * t j = 221 / 2 ∧ fptasStep 3 (1 / 2) (221 / 2) = 1 ∧
      Nat.floor ((221 / 2) / (1 : ℝ)) = 110 :=
  ⟨by simp [Fin.sum_univ_three]; norm_num,
    by rw [fptasStep_def, fptasPrecision_eq_of_bounds 0 (by norm_num) (by norm_num) (by norm_num)]
       norm_num,
    by rw [div_one, Nat.floor_eq_iff (by norm_num)]; norm_num⟩

private lemma section41_dp_three :
    let t : Fin 3 → ℝ := ![1, 1, 219]; let f : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
    let g : Fin 3 → ℝ := ![1, 1, 3]
    (∀ k, 1 ≤ k → fptasCostSorted t f g 1 2 k = ⊤) ∧
      (∀ k, 1 ≤ k → k ≤ 109 → fptasCostSorted t f g 1 3 k = ((3 : ℝ) : WithTop ℝ)) ∧
      fptasCostSorted t f g 1 3 110 = ⊤ := by
  intro t f g
  have h1 := dp_top_step_one t f g (j := 0) (by norm_num) (by norm_num [t]) (by norm_num [f])
    fun k hk ↦ by obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); rfl
  have h2 := dp_top_step_one t f g (j := 1) (by norm_num) (by norm_num [t]) (by norm_num [f]) h1
  refine ⟨h2, fun k hk hk109 ↦ ?_, ?_⟩
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have ht2 : t ⟨2, by norm_num⟩ = 219 := by norm_num [t]
    rw [fptasCostSorted_succ_of_le t f g 1 (by norm_num)
        (by rw [ht2, mul_one]; exact_mod_cast (by omega : k' + 1 ≤ 219)), h2 (k' + 1) (by omega),
      show fptasPrevIdx 1 (t ⟨2, by norm_num⟩) (f ⟨2, by norm_num⟩) (k' + 1) = 0 from by
        rw [fptasPrevIdx_ne_one (by norm_num [f]), ht2,
          show f ⟨2, by norm_num⟩ = 1 / 2 from by norm_num [f],
          show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 from by norm_num, one_mul, mul_one,
          show 219 - ((k' + 1 : ℕ) : ℝ) = (((219 - (k' + 1) : ℤ) : ℝ)) * 1 from by push_cast; ring,
          fpRound_intCast_mul one_ne_zero, mul_one]
        exact Nat.floor_eq_zero.mpr (by
          rw [div_one]; exact_mod_cast (by omega : (k' + 1 : ℤ) - (219 - (k' + 1)) < 1)),
      fptasCostSorted_k_zero]; norm_num [g]
  · rw [fptasCostSorted_succ_of_le t f g 1 (by norm_num) (by norm_num [t]), h2 110 (by omega),
      show fptasPrevIdx 1 (t ⟨2, by norm_num⟩) (f ⟨2, by norm_num⟩) 110 = 1 from by
        rw [fptasPrevIdx_ne_one (by norm_num [f])]; norm_num [t, f, fpRound_def], h2 1 le_rfl]; simp

/-- **Section 4.1 benchmark at `H = 3`**: on `t = ![1, 1, 219]`, `f = ![1/2, 1/2, 1/2]`,
`g = ![1, 1, 3]`, `H = 3`, and `ε = 1/2`, `ellisFPTAS` returns `{2}`, is feasible with valuation
`219 / 2`, and achieves the `(1 - 1/2)`-approximation guarantee in both closed-form and
`portfolioValRV`. -/
theorem section41Market_ellisFPTAS_budget_three :
    let t : Fin 3 → ℝ := ![1, 1, 219]; let f : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
    let g : Fin 3 → ℝ := ![1, 1, 3]
    ellisFPTAS t f g 3 (1 / 2) = {2} ∧ IsFeasiblePortfolio g 3 (ellisFPTAS t f g 3 (1 / 2)) ∧
      portfolioVal 0 t f (ellisFPTAS t f g 3 (1 / 2)) = 219 / 2 ∧
      (∀ Y : Finset (Fin 3), IsFeasiblePortfolio g 3 Y →
        (1 - 1 / 2) * portfolioVal 0 t f Y ≤ portfolioVal 0 t f (ellisFPTAS t f g 3 (1 / 2))) ∧
      let fI : Fin 3 → I := fun _ ↦ ⟨1 / 2, by norm_num⟩
      ∀ Y : Finset (Fin 3), IsFeasiblePortfolio g 3 Y →
        (1 - 1 / 2) * portfolioValRV (canonicalMarketMeasure fI) 0 t (fun j ω ↦ ω j) Y ≤
          portfolioValRV (canonicalMarketMeasure fI) 0 t (fun j ω ↦ ω j)
            (ellisFPTAS t (fun j ↦ (fI j : ℝ)) g 3 (1 / 2)) := by
  intro t f g
  obtain ⟨hU, hs, hK⟩ := section41_prec_three; obtain ⟨h2, h3_le, h3_110⟩ := section41_dp_three
  have hf_b : ∀ j, 0 ≤ f j ∧ f j ≤ 1 := fun j ↦ by fin_cases j <;> norm_num [f]
  have hkstar : fptasKStar t f g 3 (1 / 2) = 109 := by
    rw [fptasKStar_def]; dsimp only; rw [section41_sort_three]
    simp only [Equiv.coe_refl, Function.comp_id]; rw [hU, hs, hK]
    refine fptasBestIdx_eq_of_spec _ 110 3 (by omega) (Or.inr ?_) fun k' hk' hle ↦ ?_
    · rw [fptasBuildTable_getD t hf_b g one_pos 110 le_rfl (by omega), h3_le 109 (by omega) le_rfl]
    · obtain rfl : k' = 110 := by omega
      rw [fptasBuildTable_getD t hf_b g one_pos 110 le_rfl le_rfl, h3_110]; simp
  have hdp : ellisFPTAS t f g 3 (1 / 2) = {2} := by
    rw [ellisFPTAS_eq_backtrack t hf_b g 3 (1 / 2)]; dsimp only
    rw [section41_sort_three, hkstar, hU, hs]
    simp only [Equiv.refl_toEmbedding, Equiv.coe_refl, Function.comp_id, Finset.map_refl]
    rw [fptasBacktrack_take (by omega) (by
          rw [h3_le 109 (by omega) le_rfl, h2 109 (by omega)]
          exact ⟨WithTop.coe_lt_top _, WithTop.coe_lt_top _⟩),
      show fptasPrevIdx 1 (t ⟨2, by omega⟩) (f ⟨2, by omega⟩) 109 = 0 from by
        rw [fptasPrevIdx_ne_one (by norm_num [f])]; norm_num [t, f, fpRound_def],
      fptasBacktrack_k_zero]; rfl
  have happrox := ellisFPTAS_approx t f g 3 (1 / 2) (by omega) (by norm_num) (by norm_num)
    (fun j ↦ by fin_cases j <;> norm_num [f]) (fun j ↦ by fin_cases j <;> norm_num [t])
    (fun j ↦ by fin_cases j <;> norm_num [g]) (by norm_num)
  refine ⟨hdp, happrox.1, by rw [hdp, portfolioVal_singleton]; norm_num [t, f], happrox.2,
    fun Y hY ↦ (ellisFPTAS_approxRV t g 3 (1 / 2) (iIndepFun_eval_canonicalMarketMeasure _)
      (hasLaw_eval_canonicalMarketMeasure _) (by omega) (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num) (fun j ↦ by fin_cases j <;> norm_num [t])
      (fun j ↦ by fin_cases j <;> norm_num [g]) (by norm_num)).2 Y hY⟩

/-- **Section 4.1 pruned benchmark at `H = 2`**: after dropping the individually infeasible school
`g 2 = 3 > 2` (so `∀ j, g j ≤ 2` holds), on `t = ![1, 1]`, `f = ![1/2, 1/2]`, `g = ![1, 1]`,
`H = 2`, `ε = 1/2`, `ellisFPTAS` returns `{0, 1}` with valuation `3 / 4` and satisfies the
`(1 - 1/2)`-approximation bound in closed form and `portfolioValRV`. -/
theorem section41Market_pruned_ellisFPTAS_budget_two :
    let t : Fin 2 → ℝ := ![1, 1]; let f : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let g : Fin 2 → ℝ := ![1, 1]
    ellisFPTAS t f g 2 (1 / 2) = {0, 1} ∧ IsFeasiblePortfolio g 2 (ellisFPTAS t f g 2 (1 / 2)) ∧
      portfolioVal 0 t f (ellisFPTAS t f g 2 (1 / 2)) = 3 / 4 ∧
      (∀ Y : Finset (Fin 2), IsFeasiblePortfolio g 2 Y →
        (1 - 1 / 2) * portfolioVal 0 t f Y ≤ portfolioVal 0 t f (ellisFPTAS t f g 2 (1 / 2))) ∧
      let fI : Fin 2 → I := fun _ ↦ ⟨1 / 2, by norm_num⟩
      ∀ Y : Finset (Fin 2), IsFeasiblePortfolio g 2 Y →
        (1 - 1 / 2) * portfolioValRV (canonicalMarketMeasure fI) 0 t (fun j ω ↦ ω j) Y ≤
          portfolioValRV (canonicalMarketMeasure fI) 0 t (fun j ω ↦ ω j)
            (ellisFPTAS t (fun j ↦ (fI j : ℝ)) g 2 (1 / 2)) := by
  intro t f g
  have hU : ∑ j : Fin 2, f j * t j = 1 := by simp [Fin.sum_univ_two, t, f]; norm_num
  have hs : fptasStep 2 (1 / 2) 1 = 1 / 10 := by
    rw [fptasStep_def, fptasPrecision_eq_of_bounds 1 (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hK : Nat.floor (1 / (1 / 10 : ℝ)) = 10 := by norm_num
  have hf_b : ∀ j, 0 ≤ f j ∧ f j ≤ 1 := fun j ↦ by fin_cases j <;> norm_num [f]
  have hs_pos : (0 : ℝ) < 1 / 10 := by norm_num
  have hprev : ∀ i : Fin 2, ∀ k : ℕ, k ≤ 10 →
      fptasPrevIdx (1 / 10) (t i) (f i) k = if k ≤ 5 then 0 else 2 * k - 10 := fun i k hk ↦ by
    rw [fptasPrevIdx_ne_one (by fin_cases i <;> norm_num [f]),
      show t i = 1 from by fin_cases i <;> norm_num [t],
      show f i = 1 / 2 from by fin_cases i <;> norm_num [f],
      show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 from by norm_num, one_mul,
      show 1 - (k : ℝ) * (1 / 10) = (((10 - (k : ℤ) : ℤ) : ℝ)) * (1 / 10) from by push_cast; ring,
      fpRound_intCast_mul (by norm_num),
      show ((k : ℝ) * (1 / 10) - (((10 - (k : ℤ) : ℤ) : ℝ)) * (1 / 10)) / (1 / 10) =
        ((2 * (k : ℤ) - 10 : ℤ) : ℝ) from by push_cast; ring]
    split_ifs with hk5
    · exact Nat.floor_eq_zero.mpr (by exact_mod_cast (by omega : 2 * (k : ℤ) - 10 < 1))
    · rw [show ((2 * (k : ℤ) - 10 : ℤ) : ℝ) = ((2 * k - 10 : ℕ) : ℝ) from by
        exact_mod_cast (by omega : (2 * (k : ℤ) - 10) = (2 * k - 10 : ℕ)), Nat.floor_natCast]
  have hle_10 : ∀ k' : ℕ, k' + 1 ≤ 10 → ((k' + 1 : ℕ) : ℝ) * (1 / 10) ≤ 1 := fun k' hk ↦ by
    have : (k' : ℝ) + 1 ≤ 10 := by exact_mod_cast hk
    push_cast; linarith
  have h1 : ∀ k, 1 ≤ k → k ≤ 10 →
      fptasCostSorted t f g (1 / 10) 1 k = if k ≤ 5 then ((1 : ℝ) : WithTop ℝ) else ⊤ := by
    intro k hk1 hk10; obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [fptasCostSorted_succ_of_le t f g (1 / 10) (by norm_num)
        (by rw [show t ⟨0, by norm_num⟩ = 1 from by norm_num [t]]; exact hle_10 k' hk10),
      hprev ⟨0, by norm_num⟩ _ hk10, fptasCostSorted_zero_succ]
    split_ifs with hk5
    · rw [fptasCostSorted_k_zero]; norm_num [g]
    · obtain ⟨p, hp⟩ : ∃ p, 2 * (k' + 1) - 10 = p + 1 := ⟨2 * (k' + 1) - 11, by omega⟩
      rw [hp, fptasCostSorted_zero_succ]; simp
  have h2_7 : fptasCostSorted t f g (1 / 10) 2 7 = ((2 : ℝ) : WithTop ℝ) := by
    rw [fptasCostSorted_succ_of_le t f g (1 / 10) (by norm_num) (by norm_num [t]),
      hprev ⟨1, by norm_num⟩ 7 (by omega), h1 7 (by omega) (by omega)]
    simp only [show ¬ (7 ≤ 5) from by omega, ↓reduceIte, show 2 * 7 - 10 = 4 from rfl,
      h1 4 (by omega) (by omega), show (4 ≤ 5) from by omega]; norm_num [g]
  have h2_hi : ∀ k, 8 ≤ k → k ≤ 10 → fptasCostSorted t f g (1 / 10) 2 k = ⊤ := fun k hk8 hk10 ↦ by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [fptasCostSorted_succ_of_le t f g (1 / 10) (by norm_num)
        (by rw [show t ⟨1, by norm_num⟩ = 1 from by norm_num [t]]; exact hle_10 k' hk10),
      hprev ⟨1, by norm_num⟩ _ hk10, h1 _ (by omega) hk10]
    simp only [show ¬ (k' + 1 ≤ 5) from by omega, ↓reduceIte,
      h1 (2 * (k' + 1) - 10) (by omega) (by omega), show ¬ (2 * (k' + 1) - 10 ≤ 5) from by omega]
    simp
  have hkstar : fptasKStar t f g 2 (1 / 2) = 7 := by
    rw [fptasKStar_def]; dsimp only; rw [section41_sort_two, hU, hs, hK]
    simp only [Equiv.coe_refl, Function.comp_id]
    refine fptasBestIdx_eq_of_spec _ 10 2 (by omega) (Or.inr ?_) fun k' hk' hle ↦ ?_
    · rw [fptasBuildTable_getD t hf_b g hs_pos 10 le_rfl (by omega), h2_7]
    · rw [fptasBuildTable_getD t hf_b g hs_pos 10 le_rfl hle, h2_hi k' hk' hle]; simp
  have hdp : ellisFPTAS t f g 2 (1 / 2) = {0, 1} := by
    rw [ellisFPTAS_eq_backtrack t hf_b g 2 (1 / 2)]; dsimp only
    rw [section41_sort_two, hkstar, hU, hs]
    simp only [Equiv.refl_toEmbedding, Equiv.coe_refl, Function.comp_id, Finset.map_refl]
    rw [fptasBacktrack_take (by omega) (by
          rw [h2_7, h1 7 (by omega) (by omega)]
          simp only [show ¬ (7 ≤ 5) from by omega, ↓reduceIte]
          exact ⟨WithTop.coe_lt_top _, WithTop.coe_lt_top _⟩), hprev ⟨1, by omega⟩ 7 (by omega)]
    simp only [show ¬ (7 ≤ 5) from by omega, ↓reduceIte, show 2 * 7 - 10 = 4 from rfl]
    rw [fptasBacktrack_take (by omega) (by
          rw [h1 4 (by omega) (by omega), fptasCostSorted_zero_succ]
          simp only [show (4 ≤ 5) from by omega, ↓reduceIte]
          exact ⟨WithTop.coe_lt_top _, WithTop.coe_lt_top _⟩), hprev ⟨0, by omega⟩ 4 (by omega)]
    simp only [show (4 ≤ 5) from by omega, ↓reduceIte, fptasBacktrack_k_zero]
    ext i; fin_cases i <;> simp
  have happrox := ellisFPTAS_approx t f g 2 (1 / 2) (by omega) (by norm_num) (by norm_num)
    (fun j ↦ by fin_cases j <;> norm_num [f]) (fun j ↦ by fin_cases j <;> norm_num [t])
    (fun j ↦ by fin_cases j <;> norm_num [g]) (by norm_num)
  refine ⟨hdp, happrox.1, ?_, happrox.2, fun Y hY ↦
    (ellisFPTAS_approxRV t g 2 (1 / 2) (iIndepFun_eval_canonicalMarketMeasure _)
      (hasLaw_eval_canonicalMarketMeasure _) (by omega) (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num) (fun j ↦ by fin_cases j <;> norm_num [t])
      (fun j ↦ by fin_cases j <;> norm_num [g]) (by norm_num)).2 Y hY⟩
  rw [hdp, show ({0, 1} : Finset (Fin 2)) = insert 1 {0} from by ext i; fin_cases i <;> simp,
    portfolioVal_insert_of_le 0 _ _ (by simp) (fun j hj ↦ by
      simp only [Finset.mem_singleton] at hj; subst hj; norm_num [t]),
    portfolioVal_singleton]; norm_num [t, f]

/-- **Sharpness of `∀ j, g j ≤ H` on the unpruned Section 4.1 market at `H = 2`**: without
filtering out school `2` (`g 2 = 3 > 2`), `ellisFPTAS` returns `∅` with valuation `0`, strictly
below `(1 - 1/2) * portfolioVal 0 t f {0, 1} = 3 / 8` for the feasible portfolio `{0, 1}`. -/
theorem section41Market_unpruned_budget_two_sharpness :
    let t : Fin 3 → ℝ := ![1, 1, 219]; let f : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
    let g : Fin 3 → ℝ := ![1, 1, 3]
    ellisFPTAS t f g 2 (1 / 2) = ∅ ∧ IsFeasiblePortfolio g 2 ({0, 1} : Finset (Fin 3)) ∧
      portfolioVal 0 t f (ellisFPTAS t f g 2 (1 / 2)) <
        (1 - 1 / 2) * portfolioVal 0 t f ({0, 1} : Finset (Fin 3)) := by
  intro t f g
  obtain ⟨hU, hs, hK⟩ := section41_prec_three; obtain ⟨_, h3_le, h3_110⟩ := section41_dp_three
  have hf_b : ∀ j, 0 ≤ f j ∧ f j ≤ 1 := fun j ↦ by fin_cases j <;> norm_num [f]
  have hkstar0 : fptasKStar t f g 2 (1 / 2) = 0 := by
    rw [fptasKStar_def]; dsimp only; rw [section41_sort_three]
    simp only [Equiv.coe_refl, Function.comp_id]; rw [hU, hs, hK]
    refine fptasBestIdx_eq_of_spec _ 110 2 (Nat.zero_le _) (Or.inl rfl) fun k' hk' hle ↦ ?_
    rw [fptasBuildTable_getD t hf_b g one_pos 110 le_rfl hle]
    rcases Nat.lt_or_eq_of_le hle with hk109 | rfl
    · rw [h3_le k' hk' (Nat.lt_succ_iff.mp hk109), WithTop.coe_le_coe]; norm_num
    · rw [h3_110]; simp
  have hdp : ellisFPTAS t f g 2 (1 / 2) = ∅ := by
    rw [ellisFPTAS_eq_backtrack t hf_b g 2 (1 / 2)]; dsimp only
    rw [section41_sort_three, hkstar0, fptasBacktrack_k_zero]; simp
  refine ⟨hdp, by
      rw [isFeasiblePortfolio_iff, show ({0, 1} : Finset (Fin 3)) = insert 0 {1} from rfl,
        Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num [g], ?_⟩
  rw [hdp, portfolioVal_empty,
    show ({0, 1} : Finset (Fin 3)) = insert 1 {0} from by ext i; fin_cases i <;> simp,
    portfolioVal_insert_of_le 0 _ _ (by simp) (fun j hj ↦ by
      simp only [Finset.mem_singleton] at hj; subst hj; norm_num [t]),
    portfolioVal_singleton]; norm_num [t, f]

/-- Unsorted non-vacuity benchmark exercising `Tuple.sort` (and negative decimal precision `P = -1`,
grid step `s = 10`) on `t = ![219, 1]`, `f = ![1/2, 1/2]`, `g = ![3, 1]` at `H = 3`, `ε = 1/2`. -/
theorem unsortedMarket_ellisFPTAS_witness :
    let t : Fin 2 → ℝ := ![219, 1]; let f : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let g : Fin 2 → ℝ := ![3, 1]
    ellisFPTAS t f g 3 (1 / 2) = {0} ∧ IsFeasiblePortfolio g 3 (ellisFPTAS t f g 3 (1 / 2)) ∧
      ∀ Y : Finset (Fin 2), IsFeasiblePortfolio g 3 Y →
        (1 - 1 / 2) * portfolioVal 0 t f Y ≤ portfolioVal 0 t f (ellisFPTAS t f g 3 (1 / 2)) := by
  intro t f g
  have hsort : Tuple.sort t = Equiv.swap 0 1 := by
    symm; rw [Tuple.eq_sort_iff]; refine ⟨fun i j h ↦ ?_, fun i j h e ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at h <;> norm_num [t]
    · fin_cases i <;> fin_cases j <;> simp at h e <;> norm_num [t] at e <;> exact le_rfl
  let t' := t ∘ Equiv.swap 0 1; let f' := f ∘ Equiv.swap 0 1; let g' := g ∘ Equiv.swap 0 1
  have hU : ∑ j : Fin 2, f j * t j = 110 := by simp [Fin.sum_univ_two, t, f]; norm_num
  have hs : fptasStep 2 (1 / 2) 110 = 10 := by
    rw [fptasStep_def, fptasPrecision_eq_of_bounds (-1) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hK : Nat.floor (110 / (10 : ℝ)) = 11 := by norm_num
  have hf_b : ∀ j, 0 ≤ f j ∧ f j ≤ 1 := fun j ↦ by fin_cases j <;> norm_num [f]
  have hf'_b : ∀ j, 0 ≤ f' j ∧ f' j ≤ 1 := fun j ↦ hf_b _
  have hs_pos : (0 : ℝ) < 10 := by norm_num
  have h1 : ∀ k, 1 ≤ k → fptasCostSorted t' f' g' 10 1 k = ⊤ := fun k hk ↦ by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine fptasCostSorted_succ_of_lt t' f' g' 10 (by norm_num) ?_
    rw [show t' ⟨0, by norm_num⟩ = 1 from by norm_num [t', t]]
    exact_mod_cast (by omega : 1 < (k' + 1) * 10)
  have h2_le : ∀ k, 1 ≤ k → k ≤ 10 → fptasCostSorted t' f' g' 10 2 k = ((3 : ℝ) : WithTop ℝ) := by
    intro k hk hk10; obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have ht1 : t' ⟨1, by norm_num⟩ = 219 := by norm_num [t', t]
    have hle_t : ((k' + 1 : ℕ) : ℝ) * 10 ≤ t' ⟨1, by norm_num⟩ := by
      rw [ht1]; have : (k' : ℝ) + 1 ≤ 10 := by exact_mod_cast hk10
      push_cast; linarith
    rw [fptasCostSorted_succ_of_le t' f' g' 10 (by norm_num) hle_t, h1 (k' + 1) (by omega),
      show fptasPrevIdx 10 (t' ⟨1, by norm_num⟩) (f' ⟨1, by norm_num⟩) (k' + 1) = 0 from by
        rw [fptasPrevIdx_ne_one (by norm_num [f', f]), ht1,
          show f' ⟨1, by norm_num⟩ = 1 / 2 from by norm_num [f', f],
          show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 from by norm_num, one_mul,
          show fpRound 10 (219 - ((k' + 1 : ℕ) : ℝ) * 10) = (21 - (k' + 1 : ℝ)) * 10 from by
            rw [fpRound_def, show (219 - ((k' + 1 : ℕ) : ℝ) * 10) / 10 =
                ((21 - (k' + 1 : ℤ) : ℤ) : ℝ) + (9 / 10 : ℝ) from by push_cast; ring,
              Int.floor_intCast_add,
              show ⌊(9 / 10 : ℝ)⌋ = 0 from by rw [Int.floor_eq_iff]; norm_num,
              add_zero]; push_cast; ring]
        apply Nat.floor_eq_zero.mpr; have : (k' : ℝ) + 1 ≤ 10 := by exact_mod_cast hk10
        push_cast; linarith,
      fptasCostSorted_k_zero]; norm_num [g', g]
  have h2_11 : fptasCostSorted t' f' g' 10 2 11 = ⊤ := by
    rw [fptasCostSorted_succ_of_le t' f' g' 10 (by norm_num) (by norm_num [t', t]),
      h1 11 (by omega),
      show fptasPrevIdx 10 (t' ⟨1, by norm_num⟩) (f' ⟨1, by norm_num⟩) 11 = 1 from by
        rw [fptasPrevIdx_ne_one (by norm_num [f', f])]; norm_num [t', f', t, f, fpRound_def],
      h1 1 le_rfl]; simp
  have hkstar : fptasKStar t f g 3 (1 / 2) = 10 := by
    rw [fptasKStar_def]; dsimp only; rw [hsort, hU, hs, hK]
    refine fptasBestIdx_eq_of_spec _ 11 3 (by omega) (Or.inr ?_) fun k' hk' hle ↦ ?_
    · rw [fptasBuildTable_getD t' hf'_b g' hs_pos 11 le_rfl (by omega), h2_le 10 (by omega) le_rfl]
    · obtain rfl : k' = 11 := by omega
      rw [fptasBuildTable_getD t' hf'_b g' hs_pos 11 le_rfl le_rfl, h2_11]; simp
  have hdp : ellisFPTAS t f g 3 (1 / 2) = {0} := by
    rw [ellisFPTAS_eq_backtrack t hf_b g 3 (1 / 2)]; dsimp only; rw [hsort, hkstar, hU, hs]
    change (fptasBacktrack t' f' g' 10 2 10).map (Equiv.swap (0 : Fin 2) 1).toEmbedding = {0}
    rw [fptasBacktrack_take (by omega) (by
          rw [h2_le 10 (by omega) le_rfl, h1 10 (by omega)]
          exact ⟨WithTop.coe_lt_top _, WithTop.coe_lt_top _⟩),
      show fptasPrevIdx 10 (t' ⟨1, by norm_num⟩) (f' ⟨1, by norm_num⟩) 10 = 0 from by
        rw [fptasPrevIdx_ne_one (by norm_num [f', f])]; norm_num [t', f', t, f, fpRound_def],
      fptasBacktrack_k_zero]; ext i; fin_cases i <;> simp
  have happrox := ellisFPTAS_approx t f g 3 (1 / 2) (by omega) (by norm_num) (by norm_num)
    (fun j ↦ by fin_cases j <;> norm_num [f]) (fun j ↦ by fin_cases j <;> norm_num [t])
    (fun j ↦ by fin_cases j <;> norm_num [g]) (by norm_num)
  exact ⟨hdp, happrox.1, happrox.2⟩

/-- Unsorted non-vacuity benchmark for the Section 5.1 binary integer-scaling FPTAS (exercising
`Tuple.sort` and negative binary precision `P₂ = -3`, grid step `s = 8`, `K = 13`) on
`t = ![219, 1]`, `f = ![1/2, 1/2]`, `g = ![3, 1]` at `H = 3`, `ε = 1/2`. -/
theorem unsortedMarket_ellisFPTASBinary_witness :
    let t : Fin 2 → ℝ := ![219, 1]; let f : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let g : Fin 2 → ℝ := ![3, 1]
    ellisFPTASBinary t f g 3 (1 / 2) = {0} ∧
      IsFeasiblePortfolio g 3 (ellisFPTASBinary t f g 3 (1 / 2)) ∧
      ∀ Y : Finset (Fin 2), IsFeasiblePortfolio g 3 Y →
        (1 - 1 / 2) * portfolioVal 0 t f Y ≤
          portfolioVal 0 t f (ellisFPTASBinary t f g 3 (1 / 2)) := by
  intro t f g
  have hsort : Tuple.sort t = Equiv.swap 0 1 := by
    symm; rw [Tuple.eq_sort_iff]; refine ⟨fun i j h ↦ ?_, fun i j h e ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at h <;> norm_num [t]
    · fin_cases i <;> fin_cases j <;> simp at h e <;> norm_num [t] at e <;> exact le_rfl
  let t' := t ∘ Equiv.swap 0 1; let f' := f ∘ Equiv.swap 0 1; let g' := g ∘ Equiv.swap 0 1
  have hU : ∑ j : Fin 2, f j * t j = 110 := by simp [Fin.sum_univ_two, t, f]; norm_num
  have hs : fptasStep2 2 (1 / 2) 110 = 8 := by
    rw [fptasStep2_def, fptasPrecision2_eq_of_bounds (-3) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hK : Nat.floor (110 / (8 : ℝ)) = 13 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have hf_b : ∀ j, 0 ≤ f j ∧ f j ≤ 1 := fun j ↦ by fin_cases j <;> norm_num [f]
  have hf'_b : ∀ j, 0 ≤ f' j ∧ f' j ≤ 1 := fun j ↦ hf_b _
  have hs_pos : (0 : ℝ) < 8 := by norm_num
  have h1 : ∀ k, 1 ≤ k → fptasCostSorted t' f' g' 8 1 k = ⊤ := fun k hk ↦ by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine fptasCostSorted_succ_of_lt t' f' g' 8 (by norm_num) ?_
    rw [show t' ⟨0, by norm_num⟩ = 1 from by norm_num [t', t]]
    exact_mod_cast (by omega : 1 < (k' + 1) * 8)
  have h2_13 : fptasCostSorted t' f' g' 8 2 13 = ((3 : ℝ) : WithTop ℝ) := by
    have ht1 : t' ⟨1, by norm_num⟩ = 219 := by norm_num [t', t]
    rw [fptasCostSorted_succ_of_le t' f' g' 8 (by norm_num) (by norm_num [t', t]),
      h1 13 (by omega),
      show fptasPrevIdx 8 (t' ⟨1, by norm_num⟩) (f' ⟨1, by norm_num⟩) 13 = 0 from by
        rw [fptasPrevIdx_ne_one (by norm_num [f', f]), ht1,
          show f' ⟨1, by norm_num⟩ = 1 / 2 from by norm_num [f', f],
          show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 from by norm_num, one_mul,
          show fpRound 8 (219 - ((13 : ℕ) : ℝ) * 8) = 14 * 8 from by
            rw [fpRound_def, show (219 - ((13 : ℕ) : ℝ) * 8) / 8 =
                ((14 : ℤ) : ℝ) + (3 / 8 : ℝ) from by norm_num,
              Int.floor_intCast_add,
              show ⌊(3 / 8 : ℝ)⌋ = 0 from by rw [Int.floor_eq_iff]; norm_num,
              add_zero]; norm_num]
        norm_num,
      fptasCostSorted_k_zero]; norm_num [g', g]
  have hkstar : fptasKStarBinary t f g 3 (1 / 2) = 13 := by
    rw [fptasKStarBinary_def]; dsimp only; rw [hsort, hU, hs, hK]
    refine fptasBestIdx_eq_of_spec _ 13 3 (by omega) (Or.inr ?_) fun k' hk' hle ↦ by omega
    rw [fptasBuildTable_getD t' hf'_b g' hs_pos 13 le_rfl (by omega), h2_13]
  have hdp : ellisFPTASBinary t f g 3 (1 / 2) = {0} := by
    rw [ellisFPTASBinary_eq_backtrack t hf_b g 3 (1 / 2)]; dsimp only; rw [hsort, hkstar, hU, hs]
    change (fptasBacktrack t' f' g' 8 2 13).map (Equiv.swap (0 : Fin 2) 1).toEmbedding = {0}
    rw [fptasBacktrack_take (by omega) (by
          rw [h2_13, h1 13 (by omega)]
          exact ⟨WithTop.coe_lt_top _, WithTop.coe_lt_top _⟩),
      show fptasPrevIdx 8 (t' ⟨1, by norm_num⟩) (f' ⟨1, by norm_num⟩) 13 = 0 from by
        rw [fptasPrevIdx_ne_one (by norm_num [f', f])]; norm_num [t', f', t, f, fpRound_def],
      fptasBacktrack_k_zero]; ext i; fin_cases i <;> simp
  have happrox := ellisFPTASBinary_approx t f g 3 (1 / 2) (by omega) (by norm_num) (by norm_num)
    (fun j ↦ by fin_cases j <;> norm_num [f]) (fun j ↦ by fin_cases j <;> norm_num [t])
    (fun j ↦ by fin_cases j <;> norm_num [g]) (by norm_num)
  exact ⟨hdp, happrox.1, happrox.2⟩

end Benchmarks

end Papers.arxiv_2205_01869
