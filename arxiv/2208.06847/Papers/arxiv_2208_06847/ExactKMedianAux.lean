module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor V. Fomin, Petr A. Golovach, Tanmay
   Inamdar, Nidhi Purohit, Saket Saurabh, "Exact Exponential Algorithms for Clustering
   Problems", arXiv:2208.06847, https://arxiv.org/abs/2208.06847. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06847.Defs
public import Papers.arxiv_2208_06847.AuxGraph
public import Papers.arxiv_2208_06847.WeightedMatching
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Executable Auxiliary Graph Reduction & Exact `k`-Median Algorithm (Section 3)

Constructs the executable exact algorithm for `$k$-median` from Section 3 (`main.tex:608-798`)
of Fomin, Golovach, Inamdar, Purohit, and Saurabh, *Exact Exponential Algorithms for Clustering
Problems* (`arXiv:2208.06847`):

* `pascalRevTable`, `totalGuesses`, `unrankSmallSubset`: enumerates all subsets of `{0, ..., n-1}`
  of cardinality at most `⌊n / 3⌋` in exact count `∑_{t=0}^{⌊n/3⌋} C(n, t) ≤ (1.89)^n` via
  combinatorial-number-system unranking.
* `buildAuxWeightedGraph`: constructs the executable `WeightedGraph` isomorphic to `auxGraph`
  (`AuxGraph.lean`) with weights matching `auxWeight`, proving `buildAuxWeightedGraph_optPMNat_eq`.
* `exactKMedianOpt` and `exactKMedianDecide`: evaluates all valid guesses `(k₁, k₂, C₃)` via
  Edmonds' minimum-weight perfect matching (`edmondsMWPM`), proving exact optimality
  `exactKMedianOpt_eq_some_optKMedianNat` and decision equivalence
  `exactKMedianDecide_eq_true_iff`.
-/

public section

namespace Papers.arxiv_2208_06847

open Finset SimpleGraph

/-! ### Pascal's Triangle & Combinatorial Unranking of Small Subsets -/

/-- Compute the next row of Pascal's triangle from the current row. -/
@[expose] def pascalNextRow (row : List ℕ) : List ℕ :=
  1 :: (List.range row.length).map fun j ↦ row.getD j 0 + row.getD (j + 1) 0

/-- Reversed Pascal's triangle of rows `n, n - 1, ..., 0`: row `n - i` sits at index `i`. -/
@[expose] def pascalRevTable (n : ℕ) : List (List ℕ) :=
  (fun rows : List (List ℕ) ↦ pascalNextRow (rows.headD [1]) :: rows)^[n] [[1]]

private theorem pascalNextRow_length (row : List ℕ) :
    (pascalNextRow row).length = row.length + 1 := by
  simp [pascalNextRow]

private theorem pascalNextRow_getD (row : List ℕ) (m : ℕ)
    (hlen : row.length = m + 1) (hget : ∀ j, row.getD j 0 = m.choose j) (j : ℕ) :
    (pascalNextRow row).getD j 0 = (m + 1).choose j := by
  cases j with
  | zero => simp [pascalNextRow]
  | succ k =>
    unfold pascalNextRow
    simp only [List.getD_cons_succ]
    by_cases hk : k < row.length
    · rw [List.getD_eq_getElem _ 0 (by simp [hk]), List.getElem_map, List.getElem_range]
      rw [hget k, hget (k + 1), Nat.choose_succ_succ]
    · rw [List.getD_eq_default _ 0 (by simp; omega)]
      have hgt : m + 1 < k + 1 := by omega
      exact (Nat.choose_eq_zero_of_lt hgt).symm

/-- Specification of `pascalRevTable n`: has length `n + 1`, and entry `(i, j)` for `i ≤ n`
equals `(n - i).choose j`. -/
theorem pascalRevTable_spec (n : ℕ) :
    (pascalRevTable n).length = n + 1 ∧
      ∀ i ≤ n, ((pascalRevTable n).getD i []).length = n - i + 1 ∧
        ∀ j, ((pascalRevTable n).getD i []).getD j 0 = (n - i).choose j := by
  induction n with
  | zero =>
    refine ⟨rfl, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨rfl, fun j ↦ ?_⟩
    cases j with
    | zero => rfl
    | succ k => simp [pascalRevTable]
  | succ n ih =>
    obtain ⟨hlen, hspec⟩ := ih
    have hstep : pascalRevTable (n + 1) =
        pascalNextRow ((pascalRevTable n).headD [1]) :: pascalRevTable n := by
      unfold pascalRevTable
      rw [Function.iterate_succ_apply']
    have hhd : (pascalRevTable n).headD [1] = (pascalRevTable n).getD 0 [] := by
      cases h : pascalRevTable n with
      | nil => rw [h] at hlen; simp at hlen
      | cons r rs => rfl
    have h0 := hspec 0 (Nat.zero_le n)
    simp only [Nat.sub_zero] at h0
    rw [hstep]
    refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, Nat.sub_zero, hhd]
      exact ⟨by rw [pascalNextRow_length, h0.1], pascalNextRow_getD _ n h0.1 h0.2⟩
    | succ k =>
      simp only [List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]
      exact hspec k (by omega)

/-- The list `[0, 1, ..., n / 3]` computed via unary filter on `List.range (n + 1)`. -/
@[expose] def smallSizes (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun t ↦ decide (3 * t ≤ n)

private theorem filter_range_lt (m k : ℕ) :
    (List.range m).filter (fun t ↦ decide (t < k)) = List.range (min m k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : m < k
    · have hmin1 : min (m + 1) k = m + 1 := by omega
      have hmin2 : min m k = m := by omega
      rw [hmin1, hmin2, List.range_succ]
      simp [h]
    · have hmin1 : min (m + 1) k = k := by omega
      have hmin2 : min m k = k := by omega
      rw [hmin1, hmin2]
      simp [h]

/-- `smallSizes n` equals `List.range (n / 3 + 1)`. -/
theorem smallSizes_eq_range (n : ℕ) : smallSizes n = List.range (n / 3 + 1) := by
  unfold smallSizes
  have hcongr : (List.range (n + 1)).filter (fun t ↦ decide (3 * t ≤ n)) =
      (List.range (n + 1)).filter (fun t ↦ decide (t < n / 3 + 1)) :=
    List.filter_congr fun t _ ↦ Bool.eq_iff_iff.mpr (by simp; omega)
  rw [hcongr, filter_range_lt, Nat.min_eq_right (by omega)]

/-- Total number of guessed `Type3` center subsets `∑_{t=0}^{⌊n/3⌋} C(n, t)`. -/
@[expose] def totalGuesses (n : ℕ) : ℕ :=
  let top := (pascalRevTable n).headD [1]
  ((smallSizes n).map fun t ↦ top.getD t 0).sum

/-- `totalGuesses n` equals `∑ i ∈ Finset.range (n / 3 + 1), n.choose i`. -/
theorem totalGuesses_eq (n : ℕ) :
    totalGuesses n = ∑ i ∈ Finset.range (n / 3 + 1), n.choose i := by
  unfold totalGuesses
  have hspec := pascalRevTable_spec n
  have hhd : (pascalRevTable n).headD [1] = (pascalRevTable n).getD 0 [] := by
    cases h : pascalRevTable n with
    | nil => rw [h] at hspec; simp at hspec
    | cons _ _ => rfl
  rw [smallSizes_eq_range, hhd]
  dsimp only
  have hmap : ((List.range (n / 3 + 1)).map fun t ↦
      ((pascalRevTable n).getD 0 []).getD t 0) =
      (List.range (n / 3 + 1)).map fun t ↦ n.choose t := by
    refine List.map_congr_left fun t _ ↦ ?_
    have := (hspec.2 0 (Nat.zero_le n)).2 t
    simpa using this
  rw [hmap]
  induction (n / 3 + 1) with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton, Finset.sum_range_succ]

/-- Decode a flat rank `r < totalGuesses n` into `(t, rem)` with `t ≤ n / 3` and `rem < C(n, t)`. -/
@[expose] def findSizeAndRem (top : List ℕ) (n r : ℕ) : ℕ × ℕ :=
  let res := (smallSizes n).foldl (fun (st : Bool × ℕ × ℕ) (t : ℕ) ↦
    if st.1 then st
    else
      let c := top.getD t 0
      if decide (st.2.2 < c) then (true, t, st.2.2)
      else (false, t + 1, st.2.2 - c)) (false, 0, r)
  (res.2.1, res.2.2)

private theorem findSizeAndRem_fold_spec (f : ℕ → ℕ) (m r : ℕ)
    (hr : r < ∑ i ∈ Finset.range m, f i) :
    let res := (List.range m).foldl (fun (st : Bool × ℕ × ℕ) (t : ℕ) ↦
      if st.1 then st
      else if decide (st.2.2 < f t) then (true, t, st.2.2)
      else (false, t + 1, st.2.2 - f t)) (false, 0, r)
    res.1 = true ∧ res.2.1 < m ∧ res.2.2 < f res.2.1 := by
  let step : (Bool × ℕ × ℕ) → ℕ → Bool × ℕ × ℕ := fun st t ↦
    if st.1 then st
    else if decide (st.2.2 < f t) then (true, t, st.2.2)
    else (false, t + 1, st.2.2 - f t)
  have hinv : ∀ k,
      let st := (List.range k).foldl step (false, 0, r)
      (st.1 = true ∧ st.2.1 < k ∧ st.2.2 < f st.2.1) ∨
        (st.1 = false ∧ st.2.1 = k ∧ st.2.2 + ∑ i ∈ Finset.range k, f i = r) := by
    intro k
    induction k with
    | zero => exact Or.inr ⟨rfl, rfl, by simp⟩
    | succ k ih =>
      dsimp only at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range k).foldl step (false, 0, r)
      rcases ih with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left
        have hs : step st k = st := by simp [step, h1]
        rw [hs]
        exact ⟨h1, by omega, h3⟩
      · by_cases hlt : st.2.2 < f k
        · left
          have hs : step st k = (true, k, st.2.2) := by simp [step, h1, hlt]
          rw [hs]
          exact ⟨rfl, by dsimp only; omega, hlt⟩
        · right
          have hs : step st k = (false, k + 1, st.2.2 - f k) := by simp [step, h1, hlt]
          rw [hs]
          refine ⟨rfl, rfl, ?_⟩
          dsimp only; rw [Finset.sum_range_succ]; omega
  rcases hinv m with h | ⟨_, _, hsum⟩
  · exact h
  · omega

private theorem findSizeAndRem_fold_exact (f : ℕ → ℕ) (m t₀ r₀ : ℕ)
    (ht₀ : t₀ < m) (hr₀ : r₀ < f t₀) :
    let r := (∑ i ∈ Finset.range t₀, f i) + r₀
    let res := (List.range m).foldl (fun (st : Bool × ℕ × ℕ) (t : ℕ) ↦
      if st.1 then st
      else if decide (st.2.2 < f t) then (true, t, st.2.2)
      else (false, t + 1, st.2.2 - f t)) (false, 0, r)
    res = (true, t₀, r₀) := by
  let step : (Bool × ℕ × ℕ) → ℕ → Bool × ℕ × ℕ := fun st t ↦
    if st.1 then st
    else if decide (st.2.2 < f t) then (true, t, st.2.2)
    else (false, t + 1, st.2.2 - f t)
  set r := (∑ i ∈ Finset.range t₀, f i) + r₀
  have hpre : ∀ k ≤ t₀,
      (List.range k).foldl step (false, 0, r) =
        (false, k, (∑ i ∈ Finset.range t₀, f i) - (∑ i ∈ Finset.range k, f i) + r₀) := by
    intro k hk
    induction k with
    | zero => simp [r]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      dsimp only [step]
      have hle : (∑ i ∈ Finset.range (k + 1), f i) ≤ ∑ i ∈ Finset.range t₀, f i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hk)
      rw [Finset.sum_range_succ] at hle
      have hnot : ¬ ((∑ i ∈ Finset.range t₀, f i) - (∑ i ∈ Finset.range k, f i) + r₀ < f k) := by
        omega
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false hnot, Finset.sum_range_succ]
      congr 2; omega
  have hat : (List.range (t₀ + 1)).foldl step (false, 0, r) = (true, t₀, r₀) := by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hpre t₀ le_rfl]
    simp only [Nat.sub_self, zero_add, step, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true hr₀]
  have hkeep : ∀ l : List ℕ, l.foldl step (true, t₀, r₀) = (true, t₀, r₀) := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.foldl_cons, step, ↓reduceIte, ih]
  have hsplit : List.range m = List.range (t₀ + 1) ++ (List.range m).drop (t₀ + 1) := by
    have htake : (List.range m).take (t₀ + 1) = List.range (t₀ + 1) := by
      rw [List.take_range, Nat.min_eq_left (by omega)]
    rw [← htake, List.take_append_drop]
  change (List.range m).foldl step (false, 0, r) = (true, t₀, r₀)
  rw [hsplit, List.foldl_append, hat, hkeep]

/-- Executable unranking of the `r`-th `t`-subset of `{0, ..., n - 1}` in strictly increasing order,
given `rows = pascalRevTable n`. -/
@[expose] def unrankKSubsetExec (rows : List (List ℕ)) (n t r : ℕ) : List ℕ :=
  let res := (List.range n).foldl (fun (st : ℕ × ℕ × List ℕ) (i : ℕ) ↦
    if decide (st.1 = 0) then st
    else
      let c := (rows.getD (i + 1) []).getD st.1 0
      if decide (st.2.1 < c) then st
      else (st.1 - 1, st.2.1 - c, (n - 1 - i) :: st.2.2)) (t, r, [])
  res.2.2

/-- Pure recursive specification of `unrankKSubsetExec` for clean inductive proofs. -/
private def unrankKRec : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | _ + 1, 0, _ => []
  | n + 1, t + 1, r =>
    let c := n.choose (t + 1)
    if r < c then unrankKRec n (t + 1) r
    else unrankKRec n t (r - c) ++ [n]

private theorem foldl_congr' {α β : Type*} {f g : β → α → β} {l : List α} {b : β}
    (h : ∀ acc a, a ∈ l → f acc a = g acc a) : l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, h b x List.mem_cons_self]
    exact ih fun acc a ha ↦ h acc a (List.mem_cons_of_mem x ha)

private theorem unrankKSubsetExec_eq_rec (n t r : ℕ) :
    unrankKSubsetExec (pascalRevTable n) n t r = unrankKRec n t r := by
  let step : ℕ → List (List ℕ) → (ℕ × ℕ × List ℕ) → ℕ → ℕ × ℕ × List ℕ := fun m rows st i ↦
    if decide (st.1 = 0) then st
    else
      let c := (rows.getD (i + 1) []).getD st.1 0
      if decide (st.2.1 < c) then st
      else (st.1 - 1, st.2.1 - c, (m - 1 - i) :: st.2.2)
  have hgen : ∀ (m : ℕ) (acc : List ℕ) (t r : ℕ),
      ((List.range m).foldl (step m (pascalRevTable m)) (t, r, acc)).2.2 =
        unrankKRec m t r ++ acc := by
    intro m
    induction m with
    | zero => intro acc t r; simp [unrankKRec]
    | succ m ih =>
      intro acc t r
      have hrange : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
        rw [List.range_succ_eq_map]
      have htbl : pascalRevTable (m + 1) =
          pascalNextRow ((pascalRevTable m).headD [1]) :: pascalRevTable m := by
        unfold pascalRevTable; rw [Function.iterate_succ_apply']
      have hshift : ∀ (st : ℕ × ℕ × List ℕ),
          ((List.range m).map (· + 1)).foldl (step (m + 1) (pascalRevTable (m + 1))) st =
            (List.range m).foldl (step m (pascalRevTable m)) st := by
        intro st
        rw [List.foldl_map]
        refine foldl_congr' fun a i _ ↦ ?_
        dsimp only [step]
        rw [htbl, List.getD_cons_succ]
        have hsub : m + 1 - 1 - (i + 1) = m - 1 - i := by omega
        rw [hsub]
      rw [hrange, List.foldl_cons, hshift]
      cases t with
      | zero =>
        simp only [step, decide_true, ↓reduceIte, unrankKRec, List.nil_append]
        have h0 : ∀ l : List ℕ, l.foldl (step m (pascalRevTable m)) (0, r, acc) = (0, r, acc) := by
          intro l; induction l with
          | nil => rfl
          | cons x xs ihx => simp only [List.foldl_cons, step, decide_true, ↓reduceIte, ihx]
        rw [h0]
      | succ t =>
        have hget : ((pascalRevTable (m + 1)).getD 1 []).getD (t + 1) 0 = m.choose (t + 1) := by
          have := ((pascalRevTable_spec (m + 1)).2 1 (by omega)).2 (t + 1)
          simpa using this
        by_cases hlt : r < m.choose (t + 1)
        · have hs : step (m + 1) (pascalRevTable (m + 1)) (t + 1, r, acc) 0 = (t + 1, r, acc) := by
            dsimp only [step]
            rw [decide_eq_false (Nat.succ_ne_zero t)]
            simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
            rw [hget]
            simp [hlt]
          rw [hs, ih acc (t + 1) r]
          simp [unrankKRec, hlt]
        · have hs : step (m + 1) (pascalRevTable (m + 1)) (t + 1, r, acc) 0 =
              (t, r - m.choose (t + 1), m :: acc) := by
            dsimp only [step]
            rw [decide_eq_false (Nat.succ_ne_zero t)]
            simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
            rw [hget]
            simp [hlt]
          rw [hs, ih (m :: acc) t (r - m.choose (t + 1))]
          simp [unrankKRec, hlt, List.append_assoc]
  have := hgen n [] t r
  simpa [unrankKSubsetExec, step] using this

private theorem unrankKRec_spec (n t r : ℕ) (ht : t ≤ n) (hr : r < n.choose t) :
    (unrankKRec n t r).Pairwise (· < ·) ∧ (unrankKRec n t r).length = t ∧
      ∀ v ∈ unrankKRec n t r, v < n := by
  induction n generalizing t r with
  | zero =>
    have ht0 : t = 0 := by omega
    subst ht0; exact ⟨List.Pairwise.nil, rfl, fun _ h ↦ by cases h⟩
  | succ n ih =>
    cases t with
    | zero => exact ⟨List.Pairwise.nil, rfl, fun _ h ↦ by cases h⟩
    | succ t =>
      by_cases hlt : r < n.choose (t + 1)
      · simp only [unrankKRec, hlt, ↓reduceIte]
        have hle : t + 1 ≤ n := by
          by_contra hgt
          have : n.choose (t + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          omega
        obtain ⟨hpw, hlen, hmem⟩ := ih (t + 1) r hle hlt
        exact ⟨hpw, hlen, fun v hv ↦ Nat.lt_succ_of_lt (hmem v hv)⟩
      · simp only [unrankKRec, hlt, ↓reduceIte]
        rw [Nat.choose_succ_succ] at hr
        simp only [Nat.succ_eq_add_one] at hr
        obtain ⟨hpw, hlen, hmem⟩ := ih t (r - n.choose (t + 1)) (by omega) (by omega)
        refine ⟨List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _,
            fun x hx y hy ↦ (List.mem_singleton.mp hy) ▸ hmem x hx⟩,
          by simp [hlen], fun v hv ↦ ?_⟩
        rcases List.mem_append.mp hv with h1 | h2
        · exact Nat.lt_succ_of_lt (hmem v h1)
        · rw [List.mem_singleton.mp h2]; exact Nat.lt_succ_self n

private theorem exists_unrankKRec (n : ℕ) (L : List ℕ) (hpw : L.Pairwise (· < ·))
    (hlt : ∀ v ∈ L, v < n) :
    ∃ r < n.choose L.length, unrankKRec n L.length r = L := by
  induction n generalizing L with
  | zero =>
    cases L with
    | nil => exact ⟨0, by simp, rfl⟩
    | cons a _ => exact absurd (hlt a List.mem_cons_self) (Nat.not_lt_zero _)
  | succ n ih =>
    cases L with
    | nil => exact ⟨0, by simp, rfl⟩
    | cons a as =>
      have hne : a :: as ≠ [] := List.cons_ne_nil a as
      let last := (a :: as).getLast hne
      let init := (a :: as).dropLast
      have hsplit : init ++ [last] = a :: as := List.dropLast_append_getLast hne
      have hlast_lt : last < n + 1 := hlt last (List.getLast_mem hne)
      by_cases hlast_eq : last = n
      · have hpw_split : (init ++ [n]).Pairwise (· < ·) := by rwa [← hlast_eq, hsplit]
        obtain ⟨hpw_i, _, hrel⟩ := List.pairwise_append.mp hpw_split
        have hlt_i : ∀ v ∈ init, v < n := fun v hv ↦ hrel v hv n List.mem_cons_self
        obtain ⟨r', hr', hrec⟩ := ih init hpw_i hlt_i
        have hlen : (a :: as).length = init.length + 1 := by
          rw [← hsplit, List.length_append, List.length_singleton]
        refine ⟨n.choose (init.length + 1) + r', ?_, ?_⟩
        · rw [hlen, Nat.choose_succ_succ]; simp only [Nat.succ_eq_add_one]; omega
        · rw [hlen]
          simp only [unrankKRec, not_lt.mpr (Nat.le_add_right _ _), ↓reduceIte,
            Nat.add_sub_cancel_left]
          rw [hrec, ← hlast_eq, hsplit]
      · have hlt_all : ∀ v ∈ a :: as, v < n := by
          intro v hv
          have hvle : v ≤ last := by
            rw [← hsplit] at hv
            rcases List.mem_append.mp hv with h1 | h2
            · have hpw_split : (init ++ [last]).Pairwise (· < ·) := by rwa [hsplit]
              exact Nat.le_of_lt ((List.pairwise_append.mp hpw_split).2.2 v h1 last
                List.mem_cons_self)
            · exact le_of_eq (List.mem_singleton.mp h2)
          omega
        obtain ⟨r, hr, hrec⟩ := ih (a :: as) hpw hlt_all
        refine ⟨r, ?_, ?_⟩
        · rw [List.length_cons, Nat.choose_succ_succ]
          simp only [Nat.succ_eq_add_one]
          have hr' : r < n.choose (as.length + 1) := by simpa using hr
          omega
        · have hr' : r < n.choose (as.length + 1) := by simpa using hr
          rw [List.length_cons]
          simp only [unrankKRec, hr', ↓reduceIte]
          simpa using hrec

/-- Unrank flat index `r < totalGuesses n` into a strictly increasing subset of `{0, ..., n - 1}`
of size at most `⌊n / 3⌋`. -/
@[expose] def unrankSmallSubset (n r : ℕ) : List ℕ :=
  let rows := pascalRevTable n
  let sr := findSizeAndRem (rows.headD [1]) n r
  unrankKSubsetExec rows n sr.1 sr.2

/-- Convert a list of vertex indices into a `Finset (Fin n)`. -/
@[expose] def finsetOfList (n : ℕ) (L : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ L.contains i.1

/-- Every `unrankSmallSubset n r` (`r < totalGuesses n`) is strictly increasing, of length
`≤ n / 3`, with all elements `< n`. -/
theorem unrankSmallSubset_spec {n r : ℕ} (hr : r < totalGuesses n) :
    let L := unrankSmallSubset n r
    L.Pairwise (· < ·) ∧ L.length ≤ n / 3 ∧ ∀ v ∈ L, v < n := by
  have hspec := pascalRevTable_spec n
  have hhd : (pascalRevTable n).headD [1] = (pascalRevTable n).getD 0 [] := by
    cases h : pascalRevTable n with
    | nil => rw [h] at hspec; simp at hspec
    | cons _ _ => rfl
  have htop : ∀ t, ((pascalRevTable n).headD [1]).getD t 0 = n.choose t := fun t ↦ by
    rw [hhd]; simpa using (hspec.2 0 (Nat.zero_le n)).2 t
  rw [totalGuesses_eq] at hr
  have hsr := findSizeAndRem_fold_spec (fun t ↦ n.choose t) (n / 3 + 1) r hr
  have hsr_eq : findSizeAndRem ((pascalRevTable n).headD [1]) n r =
      let res := (List.range (n / 3 + 1)).foldl (fun (st : Bool × ℕ × ℕ) (t : ℕ) ↦
        if st.1 then st
        else if decide (st.2.2 < n.choose t) then (true, t, st.2.2)
        else (false, t + 1, st.2.2 - n.choose t)) (false, 0, r)
      (res.2.1, res.2.2) := by
    unfold findSizeAndRem
    rw [smallSizes_eq_range]
    have hfold : (List.range (n / 3 + 1)).foldl (fun (st : Bool × ℕ × ℕ) (t : ℕ) ↦
        if st.1 then st
        else
          let c := ((pascalRevTable n).headD [1]).getD t 0
          if decide (st.2.2 < c) then (true, t, st.2.2)
          else (false, t + 1, st.2.2 - c)) (false, 0, r) =
      (List.range (n / 3 + 1)).foldl (fun (st : Bool × ℕ × ℕ) (t : ℕ) ↦
        if st.1 then st
        else if decide (st.2.2 < n.choose t) then (true, t, st.2.2)
        else (false, t + 1, st.2.2 - n.choose t)) (false, 0, r) :=
      foldl_congr' fun st t _ ↦ by dsimp only; rw [htop t]
    dsimp only; rw [hfold]
  unfold unrankSmallSubset
  dsimp only
  rw [hsr_eq, unrankKSubsetExec_eq_rec]
  have h1 := unrankKRec_spec n _ _ (by omega) hsr.2.2
  exact ⟨h1.1, by rw [h1.2.1]; omega, h1.2.2⟩

/-- Every subset `C : Finset (Fin n)` of size `≤ n / 3` is hit by `unrankSmallSubset n r` for
some `r < totalGuesses n`. -/
theorem exists_unrankSmallSubset {n : ℕ} (C : Finset (Fin n)) (hcard : C.card ≤ n / 3) :
    ∃ r < totalGuesses n, finsetOfList n (unrankSmallSubset n r) = C := by
  let S : Finset ℕ := C.image Fin.val
  let L : List ℕ := S.sort (· ≤ ·)
  have hpw_le : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnod : L.Nodup := S.sort_nodup (· ≤ ·)
  have hpw : L.Pairwise (· < ·) := by
    refine List.Pairwise.imp_of_mem ?_
      (List.Pairwise.and hpw_le (List.nodup_iff_pairwise_ne.mp hnod))
    intro a b _ _ ⟨hle, hne⟩; omega
  have hmem_L : ∀ v, v ∈ L ↔ v ∈ S := fun v ↦ S.mem_sort (· ≤ ·)
  have hlt : ∀ v ∈ L, v < n := fun v hv ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ((hmem_L v).mp hv)
    exact x.isLt
  have hlen : L.length = C.card := by
    rw [Finset.length_sort, Finset.card_image_of_injective C Fin.val_injective]
  obtain ⟨r₀, hr₀, hrec⟩ := exists_unrankKRec n L hpw hlt
  let r := (∑ i ∈ Finset.range L.length, n.choose i) + r₀
  have hspec := pascalRevTable_spec n
  have hhd : (pascalRevTable n).headD [1] = (pascalRevTable n).getD 0 [] := by
    cases h : pascalRevTable n with
    | nil => rw [h] at hspec; simp at hspec
    | cons _ _ => rfl
  have htop : ∀ t, ((pascalRevTable n).headD [1]).getD t 0 = n.choose t := fun t ↦ by
    rw [hhd]; simpa using (hspec.2 0 (Nat.zero_le n)).2 t
  have hr_lt : r < totalGuesses n := by
    rw [totalGuesses_eq]
    have hle : ∑ i ∈ Finset.range (L.length + 1), n.choose i ≤
        ∑ i ∈ Finset.range (n / 3 + 1), n.choose i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    rw [Finset.sum_range_succ] at hle
    dsimp only [r]; omega
  refine ⟨r, hr_lt, ?_⟩
  have hex := findSizeAndRem_fold_exact (fun t ↦ n.choose t) (n / 3 + 1) L.length r₀
    (by omega) hr₀
  have hsr : findSizeAndRem ((pascalRevTable n).headD [1]) n r = (L.length, r₀) := by
    unfold findSizeAndRem
    rw [smallSizes_eq_range]
    have hfold : (List.range (n / 3 + 1)).foldl (fun (st : Bool × ℕ × ℕ) (t : ℕ) ↦
        if st.1 then st
        else
          let c := ((pascalRevTable n).headD [1]).getD t 0
          if decide (st.2.2 < c) then (true, t, st.2.2)
          else (false, t + 1, st.2.2 - c)) (false, 0, r) =
      (List.range (n / 3 + 1)).foldl (fun (st : Bool × ℕ × ℕ) (t : ℕ) ↦
        if st.1 then st
        else if decide (st.2.2 < n.choose t) then (true, t, st.2.2)
        else (false, t + 1, st.2.2 - n.choose t)) (false, 0, r) :=
      foldl_congr' fun st t _ ↦ by dsimp only; rw [htop t]
    dsimp only
    rw [hfold]
    dsimp only at hex
    rw [hex]
  have hunr : unrankSmallSubset n r = L := by
    unfold unrankSmallSubset
    dsimp only
    rw [hsr, unrankKSubsetExec_eq_rec, hrec]
  rw [hunr]
  ext x
  simp only [finsetOfList, Finset.mem_filter, Finset.mem_univ, true_and, List.contains_iff_mem,
    hmem_L, S, Finset.mem_image]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ Fin.ext hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-! ### Executable Auxiliary Weighted Graph Construction & Isomorphism -/

/-- Tagged vertex list of the executable auxiliary graph:
* `(0, c)`: copy of Type-3 center `c ∈ C₃L`,
* `(1, y)`: remaining point `y ∈ {0..n-1} \ C₃L`,
* `(2, 0)`: isolated-cluster dummy in `U_iso`,
* `(3, 0)`: filler vertex in `Z_fill`. -/
@[expose] def auxNodes (n k₁ k₂ : ℕ) (C₃L : List ℕ) : List (ℕ × ℕ) :=
  let k₃ := C₃L.length
  let Y := (List.range n).filter fun i ↦ !C₃L.contains i
  let s := n - k₃ - 2 * k₂ - k₁
  (C₃L.flatMap fun c ↦ List.replicate s (0, c)) ++
    (Y.map fun y ↦ (1, y)) ++
    List.replicate k₁ (2, 0) ++
    List.replicate (s * (k₃ - 1)) (3, 0)

/-- Pairwise edge weight between tagged vertices `(i, p)` and `(j, q)` in the auxiliary graph. -/
@[expose] def auxPairWeight (D : List (List ℕ)) (i : ℕ) (p : ℕ × ℕ) (j : ℕ) (q : ℕ × ℕ) :
    Option ℕ :=
  if decide (p.1 = 1) && decide (q.1 = 1) then
    if decide (i ≠ j) then some (matDist D p.2 q.2) else none
  else if (decide (p.1 = 1) && decide (q.1 = 0)) || (decide (p.1 = 0) && decide (q.1 = 1)) then
    some (matDist D p.2 q.2)
  else if (decide (p.1 = 1) && decide (q.1 = 2)) || (decide (p.1 = 2) && decide (q.1 = 1)) then
    some 0
  else if (decide (p.1 = 0) && decide (q.1 = 3)) || (decide (p.1 = 3) && decide (q.1 = 0)) then
    some 0
  else none

/-- Executable `WeightedGraph` realization of the Section 3 auxiliary graph (`main.tex:629-650`). -/
@[expose] def buildAuxWeightedGraph (D : List (List ℕ)) (n k₁ k₂ : ℕ) (C₃L : List ℕ) :
    WeightedGraph :=
  let nodes := auxNodes n k₁ k₂ C₃L
  let indexed := (List.range nodes.length).map fun i ↦ (i, nodes.getD i (0, 0))
  WeightedGraph.mk nodes.length
    (indexed.map fun a ↦ indexed.map fun b ↦ auxPairWeight D a.1 a.2 b.1 b.2)

private theorem auxNodes_payload_lt {n k₁ k₂ : ℕ} {C₃L : List ℕ}
    (hC : ∀ c ∈ C₃L, c < n) {p : ℕ × ℕ} (hp : p ∈ auxNodes n k₁ k₂ C₃L)
    (htag : p.1 = 0 ∨ p.1 = 1) : p.2 < n := by
  unfold auxNodes at hp
  simp only [List.mem_append, List.mem_flatMap, List.mem_replicate, List.mem_map,
    List.mem_filter, List.mem_range] at hp
  rcases hp with (((⟨c, hc, _, rfl⟩ | ⟨y, ⟨hy, _⟩, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩)
  · exact hC c hc
  · exact hy
  · simp at htag
  · simp at htag

/-- Explicit formula for `wEdge u v` of `buildAuxWeightedGraph` at in-bounds vertex indices. -/
theorem buildAuxWeightedGraph_wEdge (D : List (List ℕ)) (n k₁ k₂ : ℕ) (C₃L : List ℕ)
    {u v : ℕ} (hu : u < (auxNodes n k₁ k₂ C₃L).length) (hv : v < (auxNodes n k₁ k₂ C₃L).length) :
    (buildAuxWeightedGraph D n k₁ k₂ C₃L).wEdge u v =
      auxPairWeight D u ((auxNodes n k₁ k₂ C₃L).getD u (0, 0))
        v ((auxNodes n k₁ k₂ C₃L).getD v (0, 0)) := by
  rw [WeightedGraph.wEdge_eq_getD]
  unfold buildAuxWeightedGraph
  dsimp only
  rw [List.getD_eq_getElem _ [] (by simp [hu]), List.getElem_map, List.getElem_map,
    List.getElem_range, List.getD_eq_getElem _ none (by simp [hv]), List.getElem_map,
    List.getElem_map, List.getElem_range]

/-- `buildAuxWeightedGraph` produces a valid `WeightedGraph` whenever `D` is a valid distance
matrix and all entries of `C₃L` are `< D.length`. -/
theorem buildAuxWeightedGraph_isValid {D : List (List ℕ)} (hD : IsValidDist D)
    {k₁ k₂ : ℕ} {C₃L : List ℕ} (hC : ∀ c ∈ C₃L, c < D.length) :
    (buildAuxWeightedGraph D D.length k₁ k₂ C₃L).IsValid := by
  obtain ⟨_, _, hDsym⟩ := isValidDist_iff.mp hD
  set nodes := auxNodes D.length k₁ k₂ C₃L
  set G := buildAuxWeightedGraph D D.length k₁ k₂ C₃L
  have hlen : G.weight.length = G.numVerts := by simp [G, buildAuxWeightedGraph]
  have hrow : ∀ row ∈ G.weight, row.length = G.numVerts := by
    intro row hr
    unfold G buildAuxWeightedGraph at hr
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    simp [G, buildAuxWeightedGraph]
  have hout : ∀ u v, G.numVerts ≤ u ∨ G.numVerts ≤ v → G.wEdge u v = none := by
    intro u v hge
    rw [WeightedGraph.wEdge_eq_getD]
    rcases hge with hu | hv
    · rw [List.getD_eq_default G.weight [] (by omega)]; rfl
    · by_cases hu : u < G.weight.length
      · have hmem : G.weight[u]'hu ∈ G.weight := List.getElem_mem hu
        rw [List.getD_eq_getElem G.weight [] hu,
          List.getD_eq_default _ none (by rw [hrow _ hmem]; exact hv)]
      · rw [List.getD_eq_default G.weight [] (by omega)]; rfl
  refine ⟨hlen, hrow, fun u v ↦ ?_, fun u ↦ ?_⟩
  · by_cases huv : u < nodes.length ∧ v < nodes.length
    · obtain ⟨hu, hv⟩ := huv
      rw [buildAuxWeightedGraph_wEdge D D.length k₁ k₂ C₃L hu hv,
        buildAuxWeightedGraph_wEdge D D.length k₁ k₂ C₃L hv hu]
      have hpu : nodes.getD u (0, 0) ∈ nodes := by
        rw [List.getD_eq_getElem _ _ hu]; exact List.getElem_mem hu
      have hpv : nodes.getD v (0, 0) ∈ nodes := by
        rw [List.getD_eq_getElem _ _ hv]; exact List.getElem_mem hv
      set p := nodes.getD u (0, 0)
      set q := nodes.getD v (0, 0)
      unfold auxPairWeight
      by_cases hp1 : p.1 = 1 <;> by_cases hq1 : q.1 = 1 <;>
        by_cases hp0 : p.1 = 0 <;> by_cases hq0 : q.1 = 0 <;>
        by_cases hp2 : p.1 = 2 <;> by_cases hq2 : q.1 = 2 <;>
        by_cases hp3 : p.1 = 3 <;> by_cases hq3 : q.1 = 3 <;>
        simp only [hp1, hq1, hp0, hq0, hp2, hq2, hp3, hq3, decide_true, decide_false,
          Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
          Bool.true_or, Bool.or_true, Bool.or_false, ↓reduceIte]
      all_goals try rfl
      all_goals try (
        by_cases heq : u = v
        · subst heq; simp
        · simp only [heq, ne_eq, not_false_eq_true, decide_true, Ne.symm heq, ↓reduceIte]
          exact congrArg some (hDsym _ (auxNodes_payload_lt hC hpu (Or.inr hp1)) _
            (auxNodes_payload_lt hC hpv (Or.inr hq1))))
      all_goals exact congrArg some (hDsym _
        (auxNodes_payload_lt hC hpu (by first | exact Or.inl hp0 | exact Or.inr hp1)) _
        (auxNodes_payload_lt hC hpv (by first | exact Or.inl hq0 | exact Or.inr hq1)))
    · have hge : G.numVerts ≤ u ∨ G.numVerts ≤ v := by
        change nodes.length ≤ u ∨ nodes.length ≤ v; omega
      rw [hout u v hge, hout v u hge.symm]
  · by_cases hu : u < nodes.length
    · rw [buildAuxWeightedGraph_wEdge D D.length k₁ k₂ C₃L hu hu]
      unfold auxPairWeight
      split_ifs <;> simp_all; omega
    · exact hout u u (Or.inl (by change nodes.length ≤ u; omega))

/-- Graph-isomorphism invariance of perfect-matching existence and `optPMNat`. -/
theorem optPMNat_congr_equiv {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {w₁ : V₁ → V₁ → ℕ} {w₂ : V₂ → V₂ → ℕ}
    (hw₁ : ∀ u v, w₁ u v = w₁ v u) (hw₂ : ∀ u v, w₂ u v = w₂ v u)
    (e : V₁ ≃ V₂)
    (hadj : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v))
    (hw : ∀ u v, G₁.Adj u v → w₁ u v = w₂ (e u) (e v)) :
    (Nonempty (GraphPM G₁) ↔ Nonempty (GraphPM G₂)) ∧
      (Nonempty (GraphPM G₁) → optPMNat G₁ w₁ hw₁ = optPMNat G₂ w₂ hw₂) := by
  let map12 (M : GraphPM G₁) : GraphPM G₂ :=
    ⟨fun v ↦ e (M.partner (e.symm v)),
     fun v ↦ by dsimp only; rw [Equiv.symm_apply_apply, M.involutive, Equiv.apply_symm_apply],
     fun v ↦ by
       have := (hadj (e.symm v) (M.partner (e.symm v))).mp (M.adj_partner _)
       simpa using this⟩
  let map21 (M : GraphPM G₂) : GraphPM G₁ :=
    ⟨fun u ↦ e.symm (M.partner (e u)),
     fun u ↦ by dsimp only; rw [Equiv.apply_symm_apply, M.involutive, Equiv.symm_apply_apply],
     fun u ↦ (hadj u _).mpr (by simpa using M.adj_partner (e u))⟩
  have hiff : Nonempty (GraphPM G₁) ↔ Nonempty (GraphPM G₂) :=
    ⟨fun ⟨M⟩ ↦ ⟨map12 M⟩, fun ⟨M⟩ ↦ ⟨map21 M⟩⟩
  refine ⟨hiff, fun hne1 ↦ ?_⟩
  have hw12 : ∀ M : GraphPM G₁, (map12 M).weight w₂ hw₂ = M.weight w₁ hw₁ := fun M ↦ by
    have h2 : 2 * (map12 M).weight w₂ hw₂ = 2 * M.weight w₁ hw₁ := by
      have hL := (map12 M).two_nsmul_weight w₂ hw₂
      have hR := M.two_nsmul_weight w₁ hw₁
      simp only [smul_eq_mul] at hL hR
      rw [hL, hR, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [map12]
      rw [Equiv.symm_apply_apply]
      exact (hw u (M.partner u) (M.adj_partner u)).symm
    omega
  have hw21 : ∀ M : GraphPM G₂, (map21 M).weight w₁ hw₁ = M.weight w₂ hw₂ := fun M ↦ by
    have h2 : 2 * (map21 M).weight w₁ hw₁ = 2 * M.weight w₂ hw₂ := by
      have hL := (map21 M).two_nsmul_weight w₁ hw₁
      have hR := M.two_nsmul_weight w₂ hw₂
      simp only [smul_eq_mul] at hL hR
      rw [hL, hR, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [map21]
      have h := hw u (e.symm (M.partner (e u)))
        ((hadj u _).mpr (by simpa using M.adj_partner (e u)))
      simpa using h
    omega
  have hne2 : Nonempty (GraphPM G₂) := hiff.mp hne1
  obtain ⟨M₁, hM₁⟩ := exists_pm_optPMNat (w := w₁) (hwsym := hw₁) hne1
  obtain ⟨M₂, hM₂⟩ := exists_pm_optPMNat (w := w₂) (hwsym := hw₂) hne2
  exact le_antisymm
    ((optPMNat_le (map21 M₂)).trans (by rw [hw21, hM₂]))
    ((optPMNat_le (map12 M₁)).trans (by rw [hw12, hM₁]))

private theorem getElem_flatMap_replicate {α β : Type*} (L : List α) (s : ℕ) (f : α → β)
    (j : ℕ) (hj : j < L.length) (h : ℕ) (hh : h < s) :
    (L.flatMap fun c ↦ List.replicate s (f c))[j * s + h]'(by
      simp only [List.length_flatMap, List.length_replicate, List.map_const',
        List.sum_replicate, smul_eq_mul]
      have : (j + 1) * s ≤ L.length * s := Nat.mul_le_mul_right s hj
      nlinarith) = f (L[j]'hj) := by
  induction L generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    cases j with
    | zero =>
      simp only [Nat.zero_mul, zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by simp [hh]), List.getElem_replicate]
    | succ j =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hge : (List.replicate s (f a)).length ≤ (j + 1) * s + h := by
        simp only [List.length_replicate]
        have : s ≤ (j + 1) * s := Nat.le_mul_of_pos_left s (Nat.succ_pos j)
        omega
      rw [List.getElem_append_right hge]
      have hidx : (j + 1) * s + h - (List.replicate s (f a)).length = j * s + h := by
        rw [List.length_replicate, Nat.add_mul, one_mul, add_assoc, add_comm s h, ← add_assoc,
          Nat.add_sub_cancel]
      simp only [hidx]
      exact ih j (by simpa using hj)

private theorem card_finsetOfList {n : ℕ} {L : List ℕ} (hnod : L.Nodup) (hlt : ∀ x ∈ L, x < n) :
    (finsetOfList n L).card = L.length := by
  have hbij : (finsetOfList n L).card = L.toFinset.card := by
    refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
    · intro x hx
      exact List.mem_toFinset.mpr (List.contains_iff_mem.mp (Finset.mem_filter.mp hx).2)
    · intro x _ y _ h; exact Fin.ext h
    · intro a ha
      have haL : a ∈ L := List.mem_toFinset.mp ha
      exact ⟨⟨a, hlt a haL⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.contains_iff_mem.mpr haL⟩, rfl⟩
  rw [hbij, List.toFinset_card_of_nodup hnod]

/-- Exact perfect-matching existence and minimum-weight equality between `buildAuxWeightedGraph`
and the abstract `auxGraph` from `AuxGraph.lean`. -/
theorem buildAuxWeightedGraph_optPMNat_eq {D : List (List ℕ)} (hD : IsValidDist D)
    {k₁ k₂ : ℕ} {C₃L : List ℕ} (hnod : C₃L.Nodup) (hC : ∀ c ∈ C₃L, c < D.length) :
    let n := D.length
    let C₃ := finsetOfList n C₃L
    let G := buildAuxWeightedGraph D n k₁ k₂ C₃L
    let hG := buildAuxWeightedGraph_isValid hD hC
    (Nonempty (GraphPM (G.toSimpleGraph hG)) ↔ Nonempty (GraphPM (auxGraph (Fin n) k₁ k₂ C₃))) ∧
      (Nonempty (GraphPM (auxGraph (Fin n) k₁ k₂ C₃)) →
        optPMNat (G.toSimpleGraph hG) G.edgeWeight (G.edgeWeight_symm hG) =
          optPMNat (auxGraph (Fin n) k₁ k₂ C₃) (auxWeight (fun i j ↦ matDist D i.1 j.1))
            (auxWeight_symm fun i j ↦ (isValidDist_iff.mp hD).2.2 i.1 i.isLt j.1 j.isLt)) := by
  obtain ⟨_, _, hDsym⟩ := isValidDist_iff.mp hD
  set n := D.length
  set C₃ := finsetOfList n C₃L
  set G := buildAuxWeightedGraph D n k₁ k₂ C₃L
  have hG : G.IsValid := buildAuxWeightedGraph_isValid hD hC
  set Y := (List.range n).filter fun i ↦ !C₃L.contains i
  set k₃ := C₃L.length
  set s := n - k₃ - 2 * k₂ - k₁
  have hCcard : C₃.card = k₃ := card_finsetOfList hnod hC
  have hs_eq : auxS (Fin n) k₁ k₂ C₃ = s := by
    rw [auxS_eq, Fintype.card_fin, hCcard]
  have hYnod : Y.Nodup := (List.nodup_range).filter _
  have hYlt : ∀ y ∈ Y, y < n := fun y hy ↦ List.mem_range.mp (List.mem_filter.mp hy).1
  have hYmem : ∀ i : Fin n, i.1 ∈ Y ↔ i ∉ C₃ := fun i ↦ by
    simp only [Y, C₃, finsetOfList, List.mem_filter, List.mem_range, i.isLt, true_and,
      Finset.mem_filter, Finset.mem_univ, Bool.not_eq_true, Bool.not_eq_true']
  -- Index bijections for `C₃L` and `Y`.
  let eC : Fin k₃ ≃ C₃ :=
    Equiv.ofBijective
      (fun j ↦ ⟨⟨C₃L[j.1]'j.isLt, hC _ (List.getElem_mem j.isLt)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          List.contains_iff_mem.mpr (List.getElem_mem j.isLt)⟩⟩)
      ⟨fun j₁ j₂ heq ↦ by
        have hv : C₃L[j₁.1]'j₁.isLt = C₃L[j₂.1]'j₂.isLt :=
          congrArg (fun x : C₃ ↦ x.1.1) heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp hv),
       fun ⟨x, hx⟩ ↦ by
        have hmem : x.1 ∈ C₃L := List.contains_iff_mem.mp (Finset.mem_filter.mp hx).2
        obtain ⟨j, hj, hval⟩ := List.getElem_of_mem hmem
        exact ⟨⟨j, hj⟩, Subtype.ext (Fin.ext hval)⟩⟩
  let eY : Fin Y.length ≃ {x : Fin n // x ∉ C₃} :=
    Equiv.ofBijective
      (fun j ↦ ⟨⟨Y[j.1]'j.isLt, hYlt _ (List.getElem_mem j.isLt)⟩,
        (hYmem _).mp (List.getElem_mem j.isLt)⟩)
      ⟨fun j₁ j₂ heq ↦ by
        have hv : Y[j₁.1]'j₁.isLt = Y[j₂.1]'j₂.isLt :=
          congrArg (fun x : {x : Fin n // x ∉ C₃} ↦ x.1.1) heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hYnod).mp hv),
       fun ⟨x, hx⟩ ↦ by
        have hmem : x.1 ∈ Y := (hYmem x).mpr hx
        obtain ⟨j, hj, hval⟩ := List.getElem_of_mem hmem
        exact ⟨⟨j, hj⟩, Subtype.ext (Fin.ext hval)⟩⟩
  set nodes := auxNodes n k₁ k₂ C₃L
  let blkW := C₃L.flatMap fun c ↦ List.replicate s (0, c)
  let blkY := Y.map fun y ↦ (1, y)
  let blkIso := List.replicate k₁ (2, 0)
  let blkFill := List.replicate (s * (k₃ - 1)) (3, 0)
  have hnodes_eq : nodes = ((blkW ++ blkY) ++ blkIso) ++ blkFill := rfl
  have hWlen : blkW.length = k₃ * s := by simp [blkW, k₃]
  have hYlen : blkY.length = Y.length := by simp [blkY]
  have hIsolen : blkIso.length = k₁ := by simp [blkIso]
  have hFilllen : blkFill.length = s * (k₃ - 1) := by simp [blkFill]
  have hNlen : nodes.length = k₃ * s + Y.length + k₁ + s * (k₃ - 1) := by
    rw [hnodes_eq, List.length_append, List.length_append, List.length_append,
      hWlen, hYlen, hIsolen, hFilllen]
  have hGverts : G.numVerts = nodes.length := rfl
  -- Map `AuxVertex` to `Fin G.numVerts`.
  let toIdx : AuxVertex (Fin n) k₁ k₂ C₃ → Fin G.numVerts
    | .copy c h => ⟨(eC.symm c).1 * s + h.1, by
        rw [hGverts, hNlen]
        have hc := (eC.symm c).isLt
        have hh : h.1 < s := hs_eq ▸ h.isLt
        have : ((eC.symm c).1 + 1) * s ≤ k₃ * s := Nat.mul_le_mul_right s hc
        nlinarith⟩
    | .rem y => ⟨k₃ * s + (eY.symm y).1, by
        rw [hGverts, hNlen]; have := (eY.symm y).isLt; omega⟩
    | .iso u => ⟨k₃ * s + Y.length + u.1, by
        rw [hGverts, hNlen]; have := u.isLt; omega⟩
    | .fill z => ⟨k₃ * s + Y.length + k₁ + z.1, by
        rw [hGverts, hNlen]
        have hz : z.1 < s * (k₃ - 1) := by rw [← hs_eq, ← hCcard]; exact z.isLt
        omega⟩
  have htoIdx_inj : Function.Injective toIdx := by
    intro u v h
    have hval : (toIdx u).1 = (toIdx v).1 := congrArg Fin.val h
    cases u with
    | copy c₁ h₁ =>
      cases v with
      | copy c₂ h₂ =>
        dsimp only [toIdx] at hval
        have hh₁ : h₁.1 < s := hs_eq ▸ h₁.isLt
        have hh₂ : h₂.1 < s := hs_eq ▸ h₂.isLt
        have hspos : 0 < s := by omega
        have hq : (eC.symm c₁).1 = (eC.symm c₂).1 := by
          have := congrArg (· / s) hval
          rw [Nat.mul_comm (eC.symm c₁).1 s, Nat.mul_comm (eC.symm c₂).1 s,
            Nat.mul_add_div hspos, Nat.mul_add_div hspos,
            Nat.div_eq_of_lt hh₁, Nat.div_eq_of_lt hh₂, add_zero, add_zero] at this
          exact this
        have hr : h₁.1 = h₂.1 := by
          have := congrArg (· % s) hval
          rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt hh₁, Nat.mod_eq_of_lt hh₂] at this
        have hc : c₁ = c₂ := eC.symm.injective (Fin.ext hq)
        subst hc; exact congrArg _ (Fin.ext hr)
      | rem y₂ =>
        dsimp only [toIdx] at hval
        have := (eC.symm c₁).isLt; have hh₁ : h₁.1 < s := hs_eq ▸ h₁.isLt
        have : ((eC.symm c₁).1 + 1) * s ≤ k₃ * s := Nat.mul_le_mul_right s this
        nlinarith
      | iso u₂ =>
        dsimp only [toIdx] at hval
        have := (eC.symm c₁).isLt; have hh₁ : h₁.1 < s := hs_eq ▸ h₁.isLt
        have : ((eC.symm c₁).1 + 1) * s ≤ k₃ * s := Nat.mul_le_mul_right s this
        nlinarith
      | fill z₂ =>
        dsimp only [toIdx] at hval
        have := (eC.symm c₁).isLt; have hh₁ : h₁.1 < s := hs_eq ▸ h₁.isLt
        have : ((eC.symm c₁).1 + 1) * s ≤ k₃ * s := Nat.mul_le_mul_right s this
        nlinarith
    | rem y₁ =>
      cases v with
      | copy c₂ h₂ =>
        dsimp only [toIdx] at hval
        have := (eC.symm c₂).isLt; have hh₂ : h₂.1 < s := hs_eq ▸ h₂.isLt
        have : ((eC.symm c₂).1 + 1) * s ≤ k₃ * s := Nat.mul_le_mul_right s this
        nlinarith
      | rem y₂ =>
        dsimp only [toIdx] at hval
        exact congrArg _ (eY.symm.injective (Fin.ext (by omega)))
      | iso u₂ => dsimp only [toIdx] at hval; have := (eY.symm y₁).isLt; omega
      | fill z₂ => dsimp only [toIdx] at hval; have := (eY.symm y₁).isLt; omega
    | iso u₁ =>
      cases v with
      | copy c₂ h₂ =>
        dsimp only [toIdx] at hval
        have := (eC.symm c₂).isLt; have hh₂ : h₂.1 < s := hs_eq ▸ h₂.isLt
        have : ((eC.symm c₂).1 + 1) * s ≤ k₃ * s := Nat.mul_le_mul_right s this
        nlinarith
      | rem y₂ => dsimp only [toIdx] at hval; have := (eY.symm y₂).isLt; omega
      | iso u₂ => dsimp only [toIdx] at hval; exact congrArg _ (Fin.ext (by omega))
      | fill z₂ => dsimp only [toIdx] at hval; have := u₁.isLt; omega
    | fill z₁ =>
      cases v with
      | copy c₂ h₂ =>
        dsimp only [toIdx] at hval
        have := (eC.symm c₂).isLt; have hh₂ : h₂.1 < s := hs_eq ▸ h₂.isLt
        have : ((eC.symm c₂).1 + 1) * s ≤ k₃ * s := Nat.mul_le_mul_right s this
        nlinarith
      | rem y₂ => dsimp only [toIdx] at hval; have := (eY.symm y₂).isLt; omega
      | iso u₂ => dsimp only [toIdx] at hval; have := u₂.isLt; omega
      | fill z₂ => dsimp only [toIdx] at hval; exact congrArg _ (Fin.ext (by omega))
  have hcard_eq : Fintype.card (AuxVertex (Fin n) k₁ k₂ C₃) = Fintype.card (Fin G.numVerts) := by
    rw [Fintype.card_congr (auxVertexEquiv (Fin n) k₁ k₂ C₃), Fintype.card_fin, hGverts, hNlen]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    have hYcard : Fintype.card {x : Fin n // x ∉ C₃} = Y.length := by
      rw [Fintype.card_congr eY.symm, Fintype.card_fin]
    rw [hCcard, hs_eq, hYcard]; omega
  let e : AuxVertex (Fin n) k₁ k₂ C₃ ≃ Fin G.numVerts :=
    Equiv.ofBijective toIdx ((Fintype.bijective_iff_injective_and_card toIdx).mpr
      ⟨htoIdx_inj, hcard_eq⟩)
  -- Identify `nodes.getD (e v).1 (0, 0)` for each constructor.
  have hnode : ∀ v : AuxVertex (Fin n) k₁ k₂ C₃,
      nodes.getD (e v).1 (0, 0) = match v with
        | .copy c _ => (0, c.1.1)
        | .rem y => (1, y.1.1)
        | .iso _ => (2, 0)
        | .fill _ => (3, 0) := by
    intro v
    have hlt := (e v).isLt
    rw [List.getD_eq_getElem _ _ hlt]
    cases v with
    | copy c h =>
      have hidx_lt : (eC.symm c).1 * s + h.1 < blkW.length := by
        rw [hWlen]
        have := (eC.symm c).isLt; have hh : h.1 < s := hs_eq ▸ h.isLt
        have : ((eC.symm c).1 + 1) * s ≤ k₃ * s := Nat.mul_le_mul_right s this
        nlinarith
      change nodes[(eC.symm c).1 * s + h.1]'_ = (0, c.1.1)
      have h1 : (eC.symm c).1 * s + h.1 < ((blkW ++ blkY) ++ blkIso).length := by
        rw [List.length_append, List.length_append]; omega
      have h2 : (eC.symm c).1 * s + h.1 < (blkW ++ blkY).length := by
        rw [List.length_append]; omega
      simp only [hnodes_eq]
      rw [List.getElem_append_left h1, List.getElem_append_left h2,
        List.getElem_append_left hidx_lt]
      dsimp only [blkW]
      rw [getElem_flatMap_replicate C₃L s (fun x ↦ (0, x)) (eC.symm c).1 (eC.symm c).isLt h.1
        (hs_eq ▸ h.isLt)]
      have hc : (eC (eC.symm c)).1.1 = c.1.1 := by rw [Equiv.apply_symm_apply]
      exact congrArg (0, ·) hc
    | rem y =>
      change nodes[k₃ * s + (eY.symm y).1]'_ = (1, y.1.1)
      have hy_lt : (eY.symm y).1 < Y.length := (eY.symm y).isLt
      have h1 : k₃ * s + (eY.symm y).1 < ((blkW ++ blkY) ++ blkIso).length := by
        rw [List.length_append, List.length_append, hWlen, hYlen]; omega
      have h2 : k₃ * s + (eY.symm y).1 < (blkW ++ blkY).length := by
        rw [List.length_append, hWlen, hYlen]; omega
      have h3 : blkW.length ≤ k₃ * s + (eY.symm y).1 := by rw [hWlen]; omega
      simp only [hnodes_eq]
      rw [List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_append_right h3]
      simp only [hWlen, Nat.add_sub_cancel_left, blkY, List.getElem_map]
      have hy : (eY (eY.symm y)).1.1 = y.1.1 := by rw [Equiv.apply_symm_apply]
      exact congrArg (1, ·) hy
    | iso u =>
      change nodes[k₃ * s + Y.length + u.1]'_ = (2, 0)
      have h1 : k₃ * s + Y.length + u.1 < ((blkW ++ blkY) ++ blkIso).length := by
        rw [List.length_append, List.length_append, hWlen, hYlen, hIsolen]; have := u.isLt; omega
      have h2 : (blkW ++ blkY).length ≤ k₃ * s + Y.length + u.1 := by
        rw [List.length_append, hWlen, hYlen]; omega
      simp only [hnodes_eq]
      rw [List.getElem_append_left h1, List.getElem_append_right h2]
      simp only [blkIso, List.getElem_replicate]
    | fill z =>
      change nodes[k₃ * s + Y.length + k₁ + z.1]'_ = (3, 0)
      have h1 : ((blkW ++ blkY) ++ blkIso).length ≤ k₃ * s + Y.length + k₁ + z.1 := by
        rw [List.length_append, List.length_append, hWlen, hYlen, hIsolen]; omega
      simp only [hnodes_eq]
      rw [List.getElem_append_right h1]
      simp only [blkFill, List.getElem_replicate]
  have hwEdge_e : ∀ u v : AuxVertex (Fin n) k₁ k₂ C₃,
      G.wEdge (e u).1 (e v).1 = auxPairWeight D (e u).1 (nodes.getD (e u).1 (0, 0))
        (e v).1 (nodes.getD (e v).1 (0, 0)) := fun u v ↦
    buildAuxWeightedGraph_wEdge D n k₁ k₂ C₃L (e u).isLt (e v).isLt
  have hadj_e : ∀ u v : AuxVertex (Fin n) k₁ k₂ C₃,
      (auxGraph (Fin n) k₁ k₂ C₃).Adj u v ↔ (G.toSimpleGraph hG).Adj (e u) (e v) := by
    intro u v
    rw [auxGraph_adj_iff, WeightedGraph.toSimpleGraph_adj_iff, hwEdge_e u v, hnode u, hnode v]
    cases u with
    | copy _ _ => cases v <;> simp [auxPairWeight]
    | iso _ => cases v <;> simp [auxPairWeight]
    | fill _ => cases v <;> simp [auxPairWeight]
    | rem y₁ =>
      cases v with
      | copy _ _ => simp [auxPairWeight]
      | iso _ => simp [auxPairWeight]
      | fill _ => simp [auxPairWeight]
      | rem y₂ =>
        simp only [auxPairWeight, decide_true, Bool.and_self, ↓reduceIte,
          Option.isSome_ite, decide_eq_true_eq]
        exact ⟨fun hne h ↦ hne (AuxVertex.rem.inj (e.injective (Fin.ext h))),
          fun hne h ↦ hne (congrArg (fun x ↦ (e x).1) (congrArg AuxVertex.rem h))⟩
  have hw_e : ∀ u v : AuxVertex (Fin n) k₁ k₂ C₃,
      (auxGraph (Fin n) k₁ k₂ C₃).Adj u v →
        auxWeight (fun i j ↦ matDist D i.1 j.1) u v = G.edgeWeight (e u) (e v) := by
    intro u v hadj
    rw [auxGraph_adj_iff] at hadj
    rw [auxWeight_eq, WeightedGraph.edgeWeight_eq_getD, hwEdge_e u v, hnode u, hnode v]
    cases u with
    | copy c h =>
      cases v <;> simp at hadj <;> simp [auxPairWeight]
    | rem y₁ =>
      cases v with
      | copy c h => simp [auxPairWeight]
      | rem y₂ =>
        dsimp only at hadj
        have hne : (e (.rem y₁)).1 ≠ (e (.rem y₂)).1 := fun h ↦
          hadj (AuxVertex.rem.inj (e.injective (Fin.ext h)))
        simp [auxPairWeight, hne]
      | iso u => simp [auxPairWeight]
      | fill z => simp at hadj
    | iso u =>
      cases v <;> simp at hadj; simp [auxPairWeight]
    | fill z =>
      cases v <;> simp at hadj; simp [auxPairWeight]
  have hcongr := optPMNat_congr_equiv
    (G₁ := auxGraph (Fin n) k₁ k₂ C₃) (G₂ := G.toSimpleGraph hG)
    (auxWeight_symm fun i j : Fin n ↦ hDsym i.1 i.isLt j.1 j.isLt)
    (G.edgeWeight_symm hG) e hadj_e hw_e
  exact ⟨hcongr.1.symm, fun hne ↦ (hcongr.2 hne).symm⟩

/-! ### Exact `k`-Median Optimization & Decision Algorithm -/

/-- Minimum of two optional natural numbers (`none` represents `+∞`). -/
@[expose] def minOptNat (a b : Option ℕ) : Option ℕ :=
  match a, b with
  | none, y => y
  | some x, none => some x
  | some x, some y => some (if decide (x ≤ y) then x else y)

/-- Minimum of a list of natural numbers (`none` on `[]`). -/
@[expose] def minNatOptList (l : List ℕ) : Option ℕ :=
  l.foldl (fun acc x ↦ minOptNat acc (some x)) none

private theorem minOptNat_eq_none_iff (a b : Option ℕ) :
    minOptNat a b = none ↔ a = none ∧ b = none := by
  cases a <;> cases b <;> simp [minOptNat]

private theorem minOptNat_le_left {a b : Option ℕ} {v w : ℕ}
    (h : minOptNat a b = some w) (ha : a = some v) : w ≤ v := by
  subst ha
  cases b with
  | none => simp [minOptNat] at h; omega
  | some y =>
    simp only [minOptNat, Option.some.injEq] at h
    split_ifs at h with hle
    · omega
    · simp only [decide_eq_true_eq] at hle; omega

private theorem minOptNat_le_right {a b : Option ℕ} {v w : ℕ}
    (h : minOptNat a b = some w) (hb : b = some v) : w ≤ v := by
  subst hb
  cases a with
  | none => simp [minOptNat] at h; omega
  | some x =>
    simp only [minOptNat, Option.some.injEq] at h
    split_ifs at h with hle
    · simp only [decide_eq_true_eq] at hle; omega
    · omega

/-- Any `some w` value returned by `minOptNat a b` equals either `a` or `b`. -/
theorem minOptNat_mem {a b : Option ℕ} {w : ℕ} (h : minOptNat a b = some w) :
    a = some w ∨ b = some w := by
  cases a with
  | none => exact Or.inr h
  | some x =>
    cases b with
    | none => exact Or.inl h
    | some y =>
      simp only [minOptNat, Option.some.injEq] at h
      split_ifs at h
      · exact Or.inl (congrArg some h)
      · exact Or.inr (congrArg some h)

/-- Specification of `minNatOptList`: returns `none` iff empty, otherwise returns a minimum
element belonging to the list. -/
theorem minNatOptList_spec (l : List ℕ) :
    (minNatOptList l = none ↔ l = []) ∧
      (∀ w, minNatOptList l = some w → w ∈ l ∧ ∀ x ∈ l, w ≤ x) := by
  have hfold : ∀ (xs : List ℕ) (acc : Option ℕ),
      (xs.foldl (fun a x ↦ minOptNat a (some x)) acc = none ↔ acc = none ∧ xs = []) ∧
      (∀ w, xs.foldl (fun a x ↦ minOptNat a (some x)) acc = some w →
        (acc = some w ∨ w ∈ xs) ∧ (∀ a, acc = some a → w ≤ a) ∧ ∀ x ∈ xs, w ≤ x) := by
    intro xs
    induction xs with
    | nil =>
      intro acc
      exact ⟨by simp, fun w hw ↦ ⟨Or.inl hw, fun a ha ↦ by rw [ha] at hw; cases hw; exact le_rfl,
        fun _ h ↦ by cases h⟩⟩
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      obtain ⟨hnone, hsome⟩ := ih (minOptNat acc (some x))
      refine ⟨⟨fun h ↦ (by
          have := (hnone.mp h).1
          rw [minOptNat_eq_none_iff] at this
          cases this.2),
        fun h ↦ (by cases h.2)⟩, fun w hw ↦ ?_⟩
      obtain ⟨hmem, hacc, hxs⟩ := hsome w hw
      have hmin_some : ∃ m, minOptNat acc (some x) = some m := by
        cases hmin : minOptNat acc (some x) with
        | none => rw [minOptNat_eq_none_iff] at hmin; cases hmin.2
        | some m => exact ⟨m, rfl⟩
      obtain ⟨m, hmin⟩ := hmin_some
      have hwx : w ≤ x := (hacc m hmin).trans (minOptNat_le_right hmin rfl)
      refine ⟨?_, fun a ha ↦ (hacc m hmin).trans (minOptNat_le_left hmin ha), fun y hy ↦ ?_⟩
      · rcases hmem with hm | hm
        · rcases minOptNat_mem hm with ha | hx
          · exact Or.inl ha
          · exact Or.inr (List.mem_cons.mpr (Or.inl (Option.some.inj hx).symm))
        · exact Or.inr (List.mem_cons_of_mem x hm)
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact hwx
        · exact hxs y hy'
  obtain ⟨h1, h2⟩ := hfold l none
  exact ⟨by simpa [minNatOptList] using h1, fun w hw ↦
    let ⟨hm, _, hall⟩ := h2 w hw
    ⟨hm.resolve_left (by simp), hall⟩⟩

/-- Evaluate a single `Type3` center-set guess `C₃L` by trying all valid `(k₁, k₂)` partitions
with `k₁ + k₂ + |C₃L| = min n k` and returning the minimum perfect-matching weight found. -/
@[expose] def evalSubsetCost (D : List (List ℕ)) (k : ℕ) (C₃L : List ℕ) : Option ℕ :=
  let n := D.length
  let kU := min n k
  let k₃ := C₃L.length
  if decide (k₃ ≤ kU) then
    let cands := (List.range (kU - k₃ + 1)).flatMap fun k₁ ↦
      let k₂ := kU - k₃ - k₁
      if decide (k₁ + 2 * k₂ + k₃ ≤ n) && (decide (k₃ ≠ 0) || decide (k₁ + 2 * k₂ = n)) then
        let G := buildAuxWeightedGraph D n k₁ k₂ C₃L
        match edmondsMWPM G with
        | none => []
        | some edges => [matchingWeight G edges]
      else []
    minNatOptList cands
  else none

/-- One step of the exact `(1.89)^n` enumeration loop over subsets `C₃ ⊆ {0..n-1}` of size
`≤ ⌊n / 3⌋`. -/
@[expose] def exactKMedianStep (x : KMedianInstance) (st : ℕ × Option ℕ) : ℕ × Option ℕ :=
  let C₃L := unrankSmallSubset x.dist.length st.1
  let c := evalSubsetCost x.dist x.k C₃L
  (st.1 + 1, minOptNat st.2 c)

/-- Exact optimal `k`-median cost computed by iterating `exactKMedianStep` over all
`totalGuesses x.dist.length` subsets of size at most `⌊n / 3⌋`. -/
@[expose] def exactKMedianOpt (x : KMedianInstance) : Option ℕ :=
  ((exactKMedianStep x)^[totalGuesses x.dist.length] (0, none)).2

/-- Executable decision algorithm for `KMedian` (`main.tex:619-622`). -/
@[expose] def exactKMedianDecide (x : KMedianInstance) : Bool :=
  if isValidDistBool x.dist && decide (1 ≤ x.k) && decide (x.k ≤ x.dist.length) then
    match exactKMedianOpt x with
    | none => false
    | some c => decide (c ≤ x.bound)
  else false

private theorem evalSubsetCost_ge_opt {D : List (List ℕ)} (hD : IsValidDist D)
    {k : ℕ} (hkn : k ≤ D.length) {C₃L : List ℕ} (hnod : C₃L.Nodup)
    (hC : ∀ c ∈ C₃L, c < D.length) {w : ℕ} (hw : evalSubsetCost D k C₃L = some w) :
    optKMedianNat (fun i j : Fin D.length ↦ matDist D i.1 j.1) k ≤ w := by
  obtain ⟨_, hDdiag, hDsym⟩ := isValidDist_iff.mp hD
  unfold evalSubsetCost at hw
  have hkU : min D.length k = k := Nat.min_eq_right hkn
  simp only [hkU] at hw
  split_ifs at hw with hk3
  obtain ⟨hw_mem, _⟩ := (minNatOptList_spec _).2 w hw
  obtain ⟨k₁, hk₁_rng, hinner⟩ := List.mem_flatMap.mp hw_mem
  have hk₁_le : k₁ ≤ k - C₃L.length := by have := List.mem_range.mp hk₁_rng; omega
  split_ifs at hinner with hcond
  · set k₂ := k - C₃L.length - k₁
    set G := buildAuxWeightedGraph D D.length k₁ k₂ C₃L
    have hG : G.IsValid := buildAuxWeightedGraph_isValid hD hC
    cases hm : edmondsMWPM G with
    | none => rw [hm] at hinner; cases hinner
    | some edges =>
      rw [hm] at hinner
      have hw_eq : w = matchingWeight G edges := List.mem_singleton.mp hinner
      obtain ⟨M, _, hMw, hMopt⟩ := (edmondsMWPM_spec hG).2 edges hm
      have hCcard : (finsetOfList D.length C₃L).card = C₃L.length := card_finsetOfList hnod hC
      have hvalid : ValidAuxGuess k₁ k₂ (finsetOfList D.length C₃L) := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
        refine validAuxGuess_iff.mpr ⟨by rw [Fintype.card_fin, hCcard]; exact hcond.1, fun h0 ↦ ?_⟩
        rw [hCcard] at h0
        have heq : k₁ + 2 * k₂ = D.length := hcond.2.resolve_left (by omega)
        rw [auxS_eq, Fintype.card_fin, hCcard]; omega
      have hne_aux :
          Nonempty (GraphPM (auxGraph (Fin D.length) k₁ k₂ (finsetOfList D.length C₃L))) :=
        auxGraph_exists_perfectMatching hvalid
      have hopt_eq :=
        (buildAuxWeightedGraph_optPMNat_eq hD hnod hC (k₁ := k₁) (k₂ := k₂)).2 hne_aux
      obtain ⟨M_aux, hM_aux⟩ := exists_pm_optPMNat
        (w := auxWeight (fun i j : Fin D.length ↦ matDist D i.1 j.1))
        (hwsym := auxWeight_symm fun i j ↦ hDsym i.1 i.isLt j.1 j.isLt) hne_aux
      obtain ⟨cl, hcl⟩ := extractClustering_of_perfectMatching hvalid
        (fun i j : Fin D.length ↦ matDist D i.1 j.1)
        (fun i ↦ hDdiag i.1 i.isLt) (fun i j ↦ hDsym i.1 i.isLt j.1 j.isLt) M_aux
      have hk3' : C₃L.length ≤ k := by simpa [hkU] using hk3
      have hsumk : k₁ + k₂ + (finsetOfList D.length C₃L).card = k := by
        rw [hCcard]; dsimp only [k₂]; omega
      let cl' : KClustering (Fin D.length) k :=
        ⟨cl.centers, cl.card_centers.trans hsumk, cl.assign, cl.assign_mem, cl.assign_center⟩
      have hcost : cl'.cost (fun i j ↦ matDist D i.1 j.1) = w := by
        calc cl'.cost (fun i j ↦ matDist D i.1 j.1)
            = M_aux.weight (auxWeight (fun i j ↦ matDist D i.1 j.1)) _ := hcl
          _ = optPMNat (auxGraph (Fin D.length) k₁ k₂ (finsetOfList D.length C₃L)) _ _ := hM_aux
          _ = optPMNat (G.toSimpleGraph hG) G.edgeWeight (G.edgeWeight_symm hG) := hopt_eq.symm
          _ = matchingWeight G edges := (hMw.trans hMopt).symm
          _ = w := hw_eq.symm
      rw [← hcost]
      exact optKMedianNat_le _ cl'
  · cases hinner

private theorem evalSubsetCost_le_of_valid {D : List (List ℕ)} (hD : IsValidDist D)
    {k k₁ k₂ : ℕ} (hkn : k ≤ D.length) {C₃L : List ℕ} (hnod : C₃L.Nodup)
    (hC : ∀ c ∈ C₃L, c < D.length)
    (hsumk : k₁ + k₂ + C₃L.length = k)
    (hvalid : ValidAuxGuess k₁ k₂ (finsetOfList D.length C₃L)) :
    ∃ w, evalSubsetCost D k C₃L = some w ∧
      w ≤ optPMNat (auxGraph (Fin D.length) k₁ k₂ (finsetOfList D.length C₃L))
        (auxWeight (fun i j ↦ matDist D i.1 j.1))
        (auxWeight_symm fun i j ↦ (isValidDist_iff.mp hD).2.2 i.1 i.isLt j.1 j.isLt) := by
  have hCcard : (finsetOfList D.length C₃L).card = C₃L.length := card_finsetOfList hnod hC
  have hkU : min D.length k = k := Nat.min_eq_right hkn
  have hk3 : C₃L.length ≤ k := by omega
  have hk1_mem : k₁ ∈ List.range (k - C₃L.length + 1) := List.mem_range.mpr (by omega)
  have hk2_eq : k - C₃L.length - k₁ = k₂ := by omega
  have hcond : (decide (k₁ + 2 * k₂ + C₃L.length ≤ D.length) &&
      (decide (C₃L.length ≠ 0) || decide (k₁ + 2 * k₂ = D.length))) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    have h1 := (validAuxGuess_iff.mp hvalid).1
    rw [Fintype.card_fin, hCcard] at h1
    refine ⟨h1, ?_⟩
    by_cases h0 : C₃L.length = 0
    · right
      have hs0 := (validAuxGuess_iff.mp hvalid).2 (by rw [hCcard]; exact h0)
      rw [auxS_eq, Fintype.card_fin, hCcard] at hs0; omega
    · exact Or.inl h0
  set G := buildAuxWeightedGraph D D.length k₁ k₂ C₃L
  have hG : G.IsValid := buildAuxWeightedGraph_isValid hD hC
  have hne_aux : Nonempty (GraphPM (auxGraph (Fin D.length) k₁ k₂ (finsetOfList D.length C₃L))) :=
    auxGraph_exists_perfectMatching hvalid
  obtain ⟨hiff_pm, hopt_eq_fn⟩ := buildAuxWeightedGraph_optPMNat_eq hD hnod hC (k₁ := k₁) (k₂ := k₂)
  have hopt_eq := hopt_eq_fn hne_aux
  have hne_G : Nonempty (GraphPM (G.toSimpleGraph hG)) := hiff_pm.mpr hne_aux
  cases hm : edmondsMWPM G with
  | none => exact absurd hne_G ((edmondsMWPM_spec hG).1.mp hm)
  | some edges =>
    obtain ⟨M, _, hMw, hMopt⟩ := (edmondsMWPM_spec hG).2 edges hm
    set cands := (List.range (k - C₃L.length + 1)).flatMap fun j ↦
      let j₂ := k - C₃L.length - j
      if decide (j + 2 * j₂ + C₃L.length ≤ D.length) &&
          (decide (C₃L.length ≠ 0) || decide (j + 2 * j₂ = D.length)) then
        let Gj := buildAuxWeightedGraph D D.length j j₂ C₃L
        match edmondsMWPM Gj with
        | none => []
        | some es => [matchingWeight Gj es]
      else []
    have hmem : matchingWeight G edges ∈ cands := by
      refine List.mem_flatMap.mpr ⟨k₁, hk1_mem, ?_⟩
      simp only [hk2_eq, hcond, ↓reduceIte]
      change matchingWeight G edges ∈ match edmondsMWPM G with
        | none => []
        | some es => [matchingWeight G es]
      rw [hm]; exact List.mem_singleton_self _
    have hne : cands ≠ [] := fun h ↦ by rw [h] at hmem; cases hmem
    cases hmin : minNatOptList cands with
    | none => exact absurd ((minNatOptList_spec cands).1.mp hmin) hne
    | some w =>
      refine ⟨w, ?_, ?_⟩
      · unfold evalSubsetCost
        simp only [hkU, decide_eq_true hk3, ↓reduceIte]
        exact hmin
      · have hle := ((minNatOptList_spec cands).2 w hmin).2 _ hmem
        rw [hMw, hMopt, hopt_eq] at hle
        exact hle

/-- Exact optimality theorem for `exactKMedianOpt` (`main.tex:619-622, 701-704`):
on every valid instance `(D, k)` with `1 ≤ k ≤ |D|`, `exactKMedianOpt x` returns
`some (optKMedianNat d k)`. -/
theorem exactKMedianOpt_eq_some_optKMedianNat {x : KMedianInstance}
    (hD : IsValidDist x.dist) (hk1 : 1 ≤ x.k) (hkn : x.k ≤ x.dist.length) :
    exactKMedianOpt x =
      some (optKMedianNat (fun i j : Fin x.dist.length ↦ matDist x.dist i.1 j.1) x.k) := by
  obtain ⟨_, hDdiag, hDsym⟩ := isValidDist_iff.mp hD
  set n := x.dist.length
  set d : Fin n → Fin n → ℕ := fun i j ↦ matDist x.dist i.1 j.1
  set opt := optKMedianNat d x.k
  have hinv : ∀ r ≤ totalGuesses n,
      let st := (exactKMedianStep x)^[r] (0, none)
      st.1 = r ∧
        (∀ w, st.2 = some w → opt ≤ w) ∧
        (∀ j < r, ∀ w, evalSubsetCost x.dist x.k (unrankSmallSubset n j) = some w →
          ∃ m, st.2 = some m ∧ m ≤ w) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨rfl, fun _ h ↦ (by cases h), fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ r ih =>
      intro hr
      obtain ⟨h1, hge, hle⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      set st := (exactKMedianStep x)^[r] (0, none)
      set C₃L := unrankSmallSubset n r
      have hspec := unrankSmallSubset_spec (n := n) (r := r) (by omega)
      have hnod : C₃L.Nodup := List.nodup_iff_pairwise_ne.mpr (hspec.1.imp fun h ↦ ne_of_lt h)
      unfold exactKMedianStep
      rw [h1]
      refine ⟨rfl, fun w hw ↦ ?_, fun j hj w hw ↦ ?_⟩
      · rcases minOptNat_mem hw with hst | hc
        · exact hge w hst
        · exact evalSubsetCost_ge_opt hD hkn hnod hspec.2.2 hc
      · by_cases hjr : j < r
        · obtain ⟨m, hm, hmw⟩ := hle j hjr w hw
          cases hmin : minOptNat st.2 (evalSubsetCost x.dist x.k C₃L) with
          | none =>
            have := (minOptNat_eq_none_iff ..).mp hmin
            rw [hm] at this; cases this.1
          | some m' => exact ⟨m', hmin, (minOptNat_le_left hmin hm).trans hmw⟩
        · have hjr' : j = r := by omega
          subst hjr'
          cases hmin : minOptNat st.2 (evalSubsetCost x.dist x.k C₃L) with
          | none =>
            have := (minOptNat_eq_none_iff ..).mp hmin
            rw [hw] at this; cases this.2
          | some m' => exact ⟨m', hmin, minOptNat_le_right hmin hw⟩
  obtain ⟨_, hge, hle⟩ := hinv (totalGuesses n) le_rfl
  obtain ⟨cl_opt, hcl_opt⟩ := exists_kClustering_optKMedianNat d hk1 (by simpa using hkn)
  obtain ⟨hvalid, _⟩ := validAuxGuess_of_clustering cl_opt
  have hcard3 := three_mul_card_type3Centers_le cl_opt
  have hsumk := card_type_centers_sum cl_opt
  rw [Fintype.card_fin] at hcard3
  obtain ⟨r₀, hr₀, hC₃eq⟩ := exists_unrankSmallSubset (type3Centers cl_opt) (by omega)
  have hspec0 := unrankSmallSubset_spec hr₀
  have hnod0 : (unrankSmallSubset n r₀).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (hspec0.1.imp fun h ↦ ne_of_lt h)
  have hlen0 : (unrankSmallSubset n r₀).length = (type3Centers cl_opt).card := by
    rw [← card_finsetOfList hnod0 hspec0.2.2, hC₃eq]
  have hvalid' : ValidAuxGuess (type1Centers cl_opt).card (type2Centers cl_opt).card
      (finsetOfList n (unrankSmallSubset n r₀)) := hC₃eq.symm ▸ hvalid
  obtain ⟨w₀, hw₀, hw₀_le⟩ := evalSubsetCost_le_of_valid hD hkn hnod0 hspec0.2.2
    (by omega) hvalid'
  have hopt_aux := auxGraph_optMatching_eq_optKMedian d
    (fun i ↦ hDdiag i.1 i.isLt) (fun i j ↦ hDsym i.1 i.isLt j.1 j.isLt) cl_opt hcl_opt
  have hw₀_opt : w₀ ≤ opt := by
    have heq_opt : optPMNat (auxGraph (Fin n) (type1Centers cl_opt).card (type2Centers cl_opt).card
          (finsetOfList n (unrankSmallSubset n r₀)))
        (auxWeight d) (auxWeight_symm fun i j ↦ hDsym i.1 i.isLt j.1 j.isLt) = opt := by
      generalize finsetOfList n (unrankSmallSubset n r₀) = C₃' at hC₃eq ⊢
      subst hC₃eq
      exact hopt_aux
    exact hw₀_le.trans heq_opt.le
  obtain ⟨m, hm, hm_le⟩ := hle r₀ hr₀ w₀ hw₀
  have hopt_le_m : opt ≤ m := hge m hm
  have hm_eq : m = opt := le_antisymm (hm_le.trans hw₀_opt) hopt_le_m
  exact hm.trans (congrArg some hm_eq)

/-- Exact decision equivalence for `exactKMedianDecide`:
`exactKMedianDecide x = true ↔ x ∈ KMedian`. -/
theorem exactKMedianDecide_eq_true_iff (x : KMedianInstance) :
    exactKMedianDecide x = true ↔ x ∈ KMedian := by
  unfold exactKMedianDecide
  rw [mem_kMedian_iff]
  by_cases hv : isValidDistBool x.dist && decide (1 ≤ x.k) && decide (x.k ≤ x.dist.length)
  · simp only [hv, ↓reduceIte]
    simp only [Bool.and_eq_true, isValidDistBool_eq_true_iff, decide_eq_true_eq] at hv
    obtain ⟨⟨hD, hk1⟩, hkn⟩ := hv
    rw [exactKMedianOpt_eq_some_optKMedianNat hD hk1 hkn]
    simp only [decide_eq_true_eq]
    constructor
    · intro hle
      exact ⟨hD, hk1, hkn, (optKMedianNat_le_iff _ hk1 (by simpa using hkn) x.bound).mp hle⟩
    · rintro ⟨_, _, _, cl, hcl⟩
      exact (optKMedianNat_le _ cl).trans hcl
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, false_iff]
    intro ⟨hD, hk1, hkn, _⟩
    apply hv
    simp only [Bool.and_eq_true, isValidDistBool_eq_true_iff, decide_eq_true_eq]
    exact ⟨⟨hD, hk1⟩, hkn⟩

/-! ### Semantic API Lemmas & Cost Bound -/

theorem pascalRevTable_succ (n : ℕ) :
    pascalRevTable (n + 1) =
      pascalNextRow ((pascalRevTable n).headD [1]) :: pascalRevTable n := by
  unfold pascalRevTable; rw [Function.iterate_succ_apply']

theorem minOptNat_none_left (b : Option ℕ) : minOptNat none b = b := rfl

theorem minOptNat_some_some (a b : ℕ) :
    minOptNat (some a) (some b) = some (if decide (a ≤ b) then a else b) := rfl

theorem exactKMedianStep_eq (x : KMedianInstance) (st : ℕ × Option ℕ) :
    exactKMedianStep x st =
      (st.1 + 1, minOptNat st.2 (evalSubsetCost x.dist x.k (unrankSmallSubset x.dist.length st.1)))
        :=
  rfl

theorem auxPairWeight_le_maxMatDist (D : List (List ℕ)) (i : ℕ) (p : ℕ × ℕ)
    (j : ℕ) (q : ℕ × ℕ) {w : ℕ} (h : auxPairWeight D i p j q = some w) :
    w ≤ maxMatDist D := by
  unfold auxPairWeight at h
  split_ifs at h <;> cases h
  · exact matDist_le_maxMatDist D p.2 q.2
  · exact matDist_le_maxMatDist D p.2 q.2
  · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem evalSubsetCost_bound (D : List (List ℕ)) (k : ℕ) {C₃L : List ℕ}
    (hC : C₃L.length ≤ D.length) {w : ℕ} (hw : evalSubsetCost D k C₃L = some w) :
    w ≤ (2 * D.length ^ 2 + 2 * D.length) * maxMatDist D := by
  unfold evalSubsetCost at hw; dsimp only at hw
  split_ifs at hw with hk3
  obtain ⟨hw_mem, _⟩ := (minNatOptList_spec _).2 w hw
  obtain ⟨k₁, hk₁_rng, hinner⟩ := List.mem_flatMap.mp hw_mem
  have hk₁_le : k₁ ≤ D.length := by have := List.mem_range.mp hk₁_rng; omega
  split_ifs at hinner
  · set k₂ := min D.length k - C₃L.length - k₁
    set G := buildAuxWeightedGraph D D.length k₁ k₂ C₃L
    cases hm : edmondsMWPM G with
    | none => rw [hm] at hinner; cases hinner
    | some edges =>
      rw [hm] at hinner
      have hw_eq : w = matchingWeight G edges := List.mem_singleton.mp hinner
      have hG : G.IsValid := edmondsMWPM_isValid_of_some hm
      obtain ⟨M, _, hMw, _⟩ := (edmondsMWPM_spec hG).2 edges hm
      have hedge_le : ∀ u v : Fin G.numVerts, G.edgeWeight u v ≤ maxMatDist D := fun u v ↦ by
        rw [WeightedGraph.edgeWeight_eq_getD,
          buildAuxWeightedGraph_wEdge D D.length k₁ k₂ C₃L u.isLt v.isLt]
        cases hpair : auxPairWeight D u.1 _ v.1 _ with
        | none => simp
        | some wt => exact auxPairWeight_le_maxMatDist D _ _ _ _ hpair
      have h2M : 2 * M.weight G.edgeWeight (G.edgeWeight_symm hG) ≤
          G.numVerts * maxMatDist D := by
        have h2 := M.two_nsmul_weight G.edgeWeight (G.edgeWeight_symm hG)
        simp only [smul_eq_mul] at h2; rw [h2]
        exact (Finset.sum_le_sum fun u _ ↦ hedge_le u (M.partner u)).trans (by simp)
      have hN_le : G.numVerts ≤ 2 * D.length ^ 2 + 2 * D.length := by
        change (auxNodes D.length k₁ k₂ C₃L).length ≤ _
        unfold auxNodes
        simp only [List.length_append, List.length_flatMap, List.length_replicate,
          List.map_const', List.sum_replicate, smul_eq_mul, List.length_map]
        have hY : ((List.range D.length).filter fun i ↦ !C₃L.contains i).length ≤ D.length :=
          (List.length_filter_le _ _).trans (by simp)
        set s := D.length - C₃L.length - 2 * k₂ - k₁
        have h1 : C₃L.length * s ≤ D.length ^ 2 := by rw [sq]; exact Nat.mul_le_mul hC (by omega)
        have h2 : s * (C₃L.length - 1) ≤ D.length ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        omega
      rw [hw_eq, hMw]
      exact (show M.weight G.edgeWeight (G.edgeWeight_symm hG) ≤
        G.numVerts * maxMatDist D by omega).trans
        (Nat.mul_le_mul_right _ hN_le)
  · cases hinner

end Papers.arxiv_2208_06847
