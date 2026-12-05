module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ta-Wei Tu, "Subquadratic Weighted Matroid
   Intersection Under Rank Oracles", arXiv:2212.00508, https://arxiv.org/abs/2212.00508.
   Original paper copyright (c) 2022 Ta-Wei Tu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00508.WeightAdjustment
public import Papers.arxiv_2212_00508.Dijkstra
public import Papers.arxiv_2212_00508.Augmentation
public import Papers.arxiv_2212_00508.UnweightedRankMI
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Matroid.Minor.Restrict
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Subquadratic Weighted Matroid Intersection Under Rank Oracles

This module combines the weight-adjustment subroutine (`WeightAdjustment.lean`), buffered
shortest-path Dijkstra (`Dijkstra.lean`), shortest-path augmentation (`Augmentation.lean`), and
the `O(n √r log n)` unweighted rank-oracle algorithm (`UnweightedRankMI.lean`) with the Section 2
zero-weight padding reduction (`main.tex:288-309`) to prove the main theorems of Ta-Wei Tu's
`arXiv:2212.00508`:

* **Theorem 2.3 (`thm:main`, `main.tex:373`)**: `scalePhaseProg` converts a `2ε`-solution into an
  `ε`-solution in `O(n r^{3/4} log n)` rank-oracle queries.
* **Theorem 2.4 (`thm:weighted_matroid_intersection`, `main.tex:385`)**:
  `weightedMatroidIntersectionProg` computes an exact maximum-weight common independent set of two
  matroids `(M₁, M₂)` under integer weights `w : α → ℤ` in `O(n r^{3/4} log n log(r W))` rank
  queries.
* **Theorem 1.1 (`thm:result`, `main.tex:208`)**: headline subquadratic weighted matroid
  intersection theorem.

## Main definitions

* `augmentLoop`, `scalePhaseProg`: single weight-scaling phase (`2ε`-solution → `ε`-solution).
* `paddedMatroid`, `padOrig`, `padDum`, `padWeight`, `restrictQueryHandler`, `padQueryHandler`:
  Section 2 zero-weight padding reduction (`main.tex:295-309`) and 1-to-1 rank-oracle lifting.
* `scaleLoop`, `weightedMatroidIntersectionProg`: full exact weighted matroid intersection
  algorithm under rank oracles.

## Main results

* `thm_main_nat`, `thm_main`: Theorem 2.3 (`thm:main`, `main.tex:373`).
* `thm_weighted_matroid_intersection`: Theorem 2.4 (`thm:weighted_matroid_intersection`,
  `main.tex:385`).
* `thm_result`: Theorem 1.1 (`thm:result`, `main.tex:208`).
* `weighted_matroid_intersection_nonvacuity`: constructive non-degenerate witness on a 4-element
  rank-2 two-matroid instance verifying all hypotheses and optimal output `{0, 3}` of weight `12`.
-/

public section

namespace Papers.arxiv_2212_00508

open Cslib Cslib.Algorithms.Lean.Matroid

/-! ### Section 3.3: Scaling Phase (`2ε`-solution → `ε`-solution, Theorem 2.3) -/

section ScalingPhase

variable {α : Type} [DecidableEq α]
variable {β : Type} [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]

/-- Iterative shortest-path augmentation loop: runs `bufferedDijkstraProg` and augments `(S₁, S₂)`
up to `fuel` times, terminating early as soon as `S₁ = S₂`. -/
def augmentLoop (xs : List α) :
    ℕ → (α → β) → (α → β) → Finset α → Finset α →
    FreeM (RankPairQuery α) ((α → β) × (α → β) × Finset α × Finset α)
  | 0, w₁, w₂, S₁, S₂ => pure (w₁, w₂, S₁, S₂)
  | fuel + 1, w₁, w₂, S₁, S₂ =>
    if S₁ = S₂ then pure (w₁, w₂, S₁, S₂)
    else do
      let (d, path?) ← bufferedDijkstraProg xs S₁ S₂ w₁ w₂
      match path? with
      | none => pure (w₁, w₂, S₁, S₂)
      | some (_, es) =>
        augmentLoop xs fuel (shiftWeight₁ w₁ d) (shiftWeight₂ w₂ d)
          (augSet₁ S₁ es) (augSet₂ S₂ es)

/-- Single weight-scaling phase (`main.tex:373`, Section 3): converts a `2ε`-solution `(w0₁, w0₂,
S')` into an `ε`-solution by choosing `k = max 1 ⌊(r ⌊√r⌋)^{1/2}⌋ ≈ r^{3/4}`, running
`weightAdjustmentProg`, and then running at most `3r / k` buffered-Dijkstra augmentations. -/
def scalePhaseProg (xs : List α) (w w0₁ : α → β) (ε : β) (S' : Finset α) :
    FreeM (RankPairQuery α) ((α → β) × (α → β) × Finset α) := do
  let r := S'.card
  let k := max 1 (Nat.sqrt (r * Nat.sqrt r))
  let st ← weightAdjustmentProg xs w w0₁ ε k
  let (w₁, w₂, S₁, _) ← augmentLoop xs (3 * r / k) st.w₁ st.w₂ st.S₁ st.S₂
  pure (w₁, w₂, S₁)

private theorem augmentLoop_spec
    {M₁ M₂ : Matroid α} {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    {xs : List α} {S₀ : Finset α} {w : α → β} {ε : β}
    (hV₁ : M₁.E = (xs.toFinset : Set α)) (hV₂ : M₂.E = (xs.toFinset : Set α))
    (hS₀₁ : M₁.IsBase (S₀ : Set α)) (hS₀₂ : M₂.IsBase (S₀ : Set α)) :
    ∀ fuel : ℕ, ∀ w₁ w₂ : α → β, ∀ S₁ S₂ : Finset α,
      IsEpsPartialSolution M₁ M₂ xs.toFinset w ε w₁ w₂ S₁ S₂ →
      S₀.card - (S₁ ∩ S₂).card ≤ fuel →
      let res := (augmentLoop xs fuel w₁ w₂ S₁ S₂).eval oracle
      IsEpsSolution M₁ M₂ xs.toFinset w ε res.1 res.2.1 res.2.2.1 ∧
      res.2.2.1 = res.2.2.2 ∧
      (augmentLoop xs fuel w₁ w₂ S₁ S₂).countQueries oracle ≤
        fuel * (8 * xs.length * (Nat.sqrt S₀.card + 1) * (Nat.log 2 xs.length + 1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro w₁ w₂ S₁ S₂ hpart hle
    have hpart' := isEpsPartialSolution_iff.mp hpart
    have hcard₁ : S₁.card = S₀.card := isBase_card_eq hpart'.2.1.isBase hS₀₁
    have hcard₂ : S₂.card = S₀.card := isBase_card_eq hpart'.2.2.isBase hS₀₂
    have hinter_ge : S₀.card ≤ (S₁ ∩ S₂).card := by omega
    have h1 : S₁ ∩ S₂ = S₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h2 : S₁ ∩ S₂ = S₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have heq : S₁ = S₂ := h1.symm.trans h2
    simp only [augmentLoop, FreeM.eval_pure, FreeM.countQueries_pure, zero_mul, le_refl, and_true]
    exact ⟨isEpsSolution_iff.mpr (heq ▸ hpart), heq⟩
  | succ fuel ih =>
    intro w₁ w₂ S₁ S₂ hpart hle
    by_cases heq : S₁ = S₂
    · simp only [augmentLoop, heq, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure]
      exact ⟨isEpsSolution_iff.mpr (heq ▸ hpart), trivial, Nat.zero_le _⟩
    · have hpart' := isEpsPartialSolution_iff.mp hpart
      have hcard₁ : S₁.card = S₀.card := isBase_card_eq hpart'.2.1.isBase hS₀₁
      have hcard₂ : S₂.card = S₀.card := isBase_card_eq hpart'.2.2.isBase hS₀₂
      have hdijk := lemma_dijkstra hM₁ hM₂ hV₁ hV₂ hpart'.2.1 hpart'.2.2 (hcard₁.trans hcard₂.symm)
      have hex_path := lemma_has_path hV₁ hV₂ hpart'.2.1.isBase hpart'.2.2.isBase hS₀₁ hS₀₂ heq
      set resD := (bufferedDijkstraProg xs S₁ S₂ w₁ w₂).eval oracle
      simp only [augmentLoop, heq, ↓reduceIte, FreeM.eval_bind, FreeM.countQueries_bind]
      cases hpath : resD.2 with
      | none =>
        exfalso
        have hno := hdijk.2.1
        rw [hpath] at hno
        exact hno hex_path
      | some p =>
        rcases p with ⟨v₀, es⟩
        have hshort : IsShortestSTPath M₁ M₂ xs.toFinset S₁ S₂ w₁ w₂ v₀ es := by
          have := hdijk.2.1; rw [hpath] at this; exact this
        have ⟨hpart', hinc⟩ := lemma_augment hV₁ hV₂ hpart hdijk.1 hshort
        have hrem' : S₀.card - (augSet₁ S₁ es ∩ augSet₂ S₂ es).card ≤ fuel := by omega
        obtain ⟨hsol_end, heq_end, hq_rec⟩ := ih _ _ _ _ hpart' hrem'
        refine ⟨hsol_end, heq_end, ?_⟩
        have hq_d : (bufferedDijkstraProg xs S₁ S₂ w₁ w₂).countQueries oracle ≤
            8 * xs.length * (Nat.sqrt S₀.card + 1) * (Nat.log 2 xs.length + 1) := by
          rw [← hcard₁]; exact hdijk.2.2
        have hstep : (fuel + 1) *
            (8 * xs.length * (Nat.sqrt S₀.card + 1) * (Nat.log 2 xs.length + 1)) =
            8 * xs.length * (Nat.sqrt S₀.card + 1) * (Nat.log 2 xs.length + 1) +
            fuel * (8 * xs.length * (Nat.sqrt S₀.card + 1) * (Nat.log 2 xs.length + 1)) := by ring
        change (bufferedDijkstraProg xs S₁ S₂ w₁ w₂).countQueries oracle +
            (augmentLoop xs fuel (shiftWeight₁ w₁ resD.1) (shiftWeight₂ w₂ resD.1)
              (augSet₁ S₁ es) (augSet₂ S₂ es)).countQueries oracle ≤ _
        omega

private lemma aug_product_bound (r : ℕ) :
    let k := max 1 (Nat.sqrt (r * Nat.sqrt r))
    (3 * r / k) * (Nat.sqrt r + 1) ≤ 24 * k := by
  intro k
  by_cases hr0 : r = 0
  · subst hr0; simp [k]
  · have hs_pos : 1 ≤ Nat.sqrt r := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hr0)
    have hk_pos : 1 ≤ k := le_max_left 1 _
    have hs1 : Nat.sqrt r + 1 ≤ 2 * Nat.sqrt r := by omega
    have hk_ge_sq : Nat.sqrt (r * Nat.sqrt r) ≤ k := le_max_right 1 _
    have hlt : r * Nat.sqrt r < (k + 1) * (k + 1) := by
      have h1 := Nat.lt_succ_sqrt (r * Nat.sqrt r)
      rw [Nat.succ_eq_add_one] at h1
      have h2 : (Nat.sqrt (r * Nat.sqrt r) + 1) * (Nat.sqrt (r * Nat.sqrt r) + 1) ≤
          (k + 1) * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hk4 : (k + 1) * (k + 1) ≤ 4 * k * k := by nlinarith
    have hrs_le : r * Nat.sqrt r ≤ 4 * k * k := by omega
    have hmul : (3 * r / k * (Nat.sqrt r + 1)) * k ≤ (24 * k) * k := by
      calc (3 * r / k * (Nat.sqrt r + 1)) * k
          = (3 * r / k * k) * (Nat.sqrt r + 1) := by ring
        _ ≤ (3 * r) * (2 * Nat.sqrt r) := Nat.mul_le_mul (Nat.div_mul_le_self _ _) hs1
        _ = 6 * (r * Nat.sqrt r) := by ring
        _ ≤ 6 * (4 * k * k) := Nat.mul_le_mul_left 6 hrs_le
        _ = (24 * k) * k := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega)

private lemma k_pow_four_le (r : ℕ) (hr : 1 ≤ r) :
    (max 1 (Nat.sqrt (r * Nat.sqrt r))) ^ 4 ≤ r ^ 3 := by
  have hs_pos : 1 ≤ Nat.sqrt r := Nat.sqrt_pos.mpr hr
  have hrs_pos : 1 ≤ r * Nat.sqrt r := Nat.mul_pos hr hs_pos
  have hsq_pos : 1 ≤ Nat.sqrt (r * Nat.sqrt r) := Nat.sqrt_pos.mpr hrs_pos
  rw [max_eq_right hsq_pos]
  set k := Nat.sqrt (r * Nat.sqrt r)
  have hk2 : k * k ≤ r * Nat.sqrt r := Nat.sqrt_le _
  have hs2 : Nat.sqrt r * Nat.sqrt r ≤ r := Nat.sqrt_le _
  calc k ^ 4 = (k * k) * (k * k) := by ring
    _ ≤ (r * Nat.sqrt r) * (r * Nat.sqrt r) := Nat.mul_le_mul hk2 hk2
    _ = r ^ 2 * (Nat.sqrt r * Nat.sqrt r) := by ring
    _ ≤ r ^ 2 * r := Nat.mul_le_mul_left _ hs2
    _ = r ^ 3 := by ring

private lemma k_real_le_rpow (r : ℕ) :
    ((max 1 (Nat.sqrt (r * Nat.sqrt r)) : ℕ) : ℝ) ≤ max (1 : ℝ) ((r : ℝ) ^ ((3 : ℝ) / 4)) := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hpow4 : (((max 1 (Nat.sqrt (r * Nat.sqrt r)) : ℕ) : ℝ)) ^ (4 : ℕ) ≤
        ((r : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) := by
      have hnat : ((max 1 (Nat.sqrt (r * Nat.sqrt r)) ^ 4 : ℕ) : ℝ) ≤ ((r ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast k_pow_four_le r hr1
      rw [Nat.cast_pow, Nat.cast_pow] at hnat
      have hrpow : ((r : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = (r : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_mul_natCast hr_nonneg]
        have h3 : ((3 : ℝ) / 4) * (4 : ℕ) = (3 : ℕ) := by norm_num
        rw [h3, Real.rpow_natCast]
      linarith
    have hle : ((max 1 (Nat.sqrt (r * Nat.sqrt r)) : ℕ) : ℝ) ≤ (r : ℝ) ^ ((3 : ℝ) / 4) := by
      have hnonneg₁ : (0 : ℝ) ≤ ((max 1 (Nat.sqrt (r * Nat.sqrt r)) : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      have hnonneg₂ : (0 : ℝ) ≤ (r : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hr_nonneg _
      exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) hnonneg₂ hpow4
    exact le_trans hle (le_max_right _ _)

/-- **Theorem 2.3 (`thm:main`, `main.tex:373`, exact `ℕ` form)**: given a `2ε`-solution
`(w0₁, w0₂, S')` of `w` with `0 < ε`, `scalePhaseProg` computes an `ε`-solution `(w₁, w₂, S)`
using at most `196 * xs.length * max 1 ⌊(r ⌊√r⌋)^{1/2}⌋ * (⌊log₂ n⌋ + 1)` rank queries. -/
theorem thm_main_nat
    {M₁ M₂ : Matroid α} {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    {xs : List α} {S' : Finset α} {w w0₁ w0₂ : α → β} {ε : β}
    (hV₁ : M₁.E = (xs.toFinset : Set α)) (hV₂ : M₂.E = (xs.toFinset : Set α))
    (hε : 0 < ε) (hsol0 : IsEpsSolution M₁ M₂ xs.toFinset w (2 • ε) w0₁ w0₂ S') :
    let res := (scalePhaseProg xs w w0₁ ε S').eval oracle
    IsEpsSolution M₁ M₂ xs.toFinset w ε res.1 res.2.1 res.2.2 ∧
    (scalePhaseProg xs w w0₁ ε S').countQueries oracle ≤
      196 * xs.length * max 1 (Nat.sqrt (S'.card * Nat.sqrt S'.card)) *
        (Nat.log 2 xs.length + 1) := by
  set r := S'.card
  set k := max 1 (Nat.sqrt (r * Nat.sqrt r))
  have hk1 : 1 ≤ k := le_max_left 1 _
  have hwa := lemma_weight_adjustment hM₁ hM₂ hV₁ hV₂ hε hk1 hsol0
  set st := (weightAdjustmentProg xs w w0₁ ε k).eval oracle
  have hrem : r - (st.S₁ ∩ st.S₂).card ≤ 3 * r / k := by
    have := hwa.2.2.2.1; dsimp only [r] at *; omega
  have hsol0' := isEpsPartialSolution_iff.mp (isEpsSolution_iff.mp hsol0)
  have haug := augmentLoop_spec hM₁ hM₂ hV₁ hV₂ hsol0'.2.1.isBase hsol0'.2.2.isBase
    (3 * r / k) st.w₁ st.w₂ st.S₁ st.S₂ hwa.1 hrem
  simp only [scalePhaseProg, FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
    FreeM.countQueries_pure, add_zero]
  refine ⟨haug.1, ?_⟩
  have hq1 : (weightAdjustmentProg xs w w0₁ ε k).countQueries oracle ≤
      4 * xs.length * k * (Nat.log 2 xs.length + 1) := by
    have hwa_q := hwa.2.2.2.2
    have hlog1 : 1 ≤ Nat.log 2 xs.length + 1 := Nat.succ_pos _
    have h2le : 2 * xs.length ≤ 2 * xs.length * k * (Nat.log 2 xs.length + 1) := by
      calc 2 * xs.length
          = 2 * xs.length * 1 * 1 := by ring
        _ ≤ 2 * xs.length * k * (Nat.log 2 xs.length + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hk1) hlog1
    have h4 : 4 * xs.length * k * (Nat.log 2 xs.length + 1) =
        2 * xs.length * k * (Nat.log 2 xs.length + 1) +
        2 * xs.length * k * (Nat.log 2 xs.length + 1) := by ring
    omega
  have hq2 : (augmentLoop xs (3 * r / k) st.w₁ st.w₂ st.S₁ st.S₂).countQueries oracle ≤
      192 * xs.length * k * (Nat.log 2 xs.length + 1) := by
    have hprod := aug_product_bound r
    calc (augmentLoop xs (3 * r / k) st.w₁ st.w₂ st.S₁ st.S₂).countQueries oracle
        ≤ (3 * r / k) * (8 * xs.length * (Nat.sqrt r + 1) * (Nat.log 2 xs.length + 1)) := haug.2.2
      _ = 8 * xs.length * ((3 * r / k) * (Nat.sqrt r + 1)) * (Nat.log 2 xs.length + 1) := by ring
      _ ≤ 8 * xs.length * (24 * k) * (Nat.log 2 xs.length + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hprod)
      _ = 192 * xs.length * k * (Nat.log 2 xs.length + 1) := by ring
  have h196 : 4 * xs.length * k * (Nat.log 2 xs.length + 1) +
      192 * xs.length * k * (Nat.log 2 xs.length + 1) =
      196 * xs.length * k * (Nat.log 2 xs.length + 1) := by ring
  change (weightAdjustmentProg xs w w0₁ ε k).countQueries oracle +
      (augmentLoop xs (3 * r / k) st.w₁ st.w₂ st.S₁ st.S₂).countQueries oracle ≤ _
  omega

/-- **Theorem 2.3 (`thm:main`, `main.tex:373`, real `O(n r^{3/4} log n)` form)**: given a
`2ε`-solution `(w0₁, w0₂, S')` of `w` with `0 < ε`, `scalePhaseProg` returns an `ε`-solution using
at most `196 * n * max 1 (r^{3/4}) * (⌊log₂ n⌋ + 1)` rank queries. -/
theorem thm_main
    {M₁ M₂ : Matroid α} {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    {xs : List α} {S' : Finset α} {w w0₁ w0₂ : α → β} {ε : β}
    (hV₁ : M₁.E = (xs.toFinset : Set α)) (hV₂ : M₂.E = (xs.toFinset : Set α))
    (hε : 0 < ε) (hsol0 : IsEpsSolution M₁ M₂ xs.toFinset w (2 • ε) w0₁ w0₂ S') :
    let res := (scalePhaseProg xs w w0₁ ε S').eval oracle
    IsEpsSolution M₁ M₂ xs.toFinset w ε res.1 res.2.1 res.2.2 ∧
    ((scalePhaseProg xs w w0₁ ε S').countQueries oracle : ℝ) ≤
      196 * (xs.length : ℝ) * max (1 : ℝ) ((S'.card : ℝ) ^ ((3 : ℝ) / 4)) *
        ((Nat.log 2 xs.length + 1 : ℕ) : ℝ) := by
  obtain ⟨hsol, hq⟩ := thm_main_nat hM₁ hM₂ hV₁ hV₂ hε hsol0
  refine ⟨hsol, ?_⟩
  have hqR : ((scalePhaseProg xs w w0₁ ε S').countQueries oracle : ℝ) ≤
      196 * (xs.length : ℝ) * ((max 1 (Nat.sqrt (S'.card * Nat.sqrt S'.card)) : ℕ) : ℝ) *
        ((Nat.log 2 xs.length + 1 : ℕ) : ℝ) := by
    exact_mod_cast hq
  have hkR := k_real_le_rpow S'.card
  have h1 : (0 : ℝ) ≤ 196 * (xs.length : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ ((Nat.log 2 xs.length + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ((scalePhaseProg xs w w0₁ ε S').countQueries oracle : ℝ)
      ≤ 196 * (xs.length : ℝ) * ((max 1 (Nat.sqrt (S'.card * Nat.sqrt S'.card)) : ℕ) : ℝ) *
          ((Nat.log 2 xs.length + 1 : ℕ) : ℝ) := hqR
    _ ≤ 196 * (xs.length : ℝ) * max (1 : ℝ) ((S'.card : ℝ) ^ ((3 : ℝ) / 4)) *
          ((Nat.log 2 xs.length + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkR h1) h2

end ScalingPhase

/-! ### Section 2: Zero-Weight Padding Reduction and Rank-Oracle Lifting (`main.tex:288-309`) -/

section PaddingReduction

variable {α : Type} [DecidableEq α]

/-- Original elements contained in a subset `S` of the padded ground set `α ⊕ Fin r`. -/
def padOrig {r : ℕ} (S : Finset (α ⊕ Fin r)) : Finset α :=
  S.biUnion fun z ↦ match z with | .inl a => {a} | .inr _ => ∅

/-- Dummy zero-weight elements contained in a subset `S` of `α ⊕ Fin r`. -/
def padDum {r : ℕ} (S : Finset (α ⊕ Fin r)) : Finset (Fin r) :=
  S.biUnion fun z ↦ match z with | .inl _ => ∅ | .inr j => {j}

/-- Padded ground set `V ⊕ Fin r` as a `Finset`. -/
def padGround (V : Finset α) (r : ℕ) : Finset (α ⊕ Fin r) :=
  V.image Sum.inl ∪ Finset.univ.image Sum.inr

/-- Padded weight function (`main.tex:295-307`): original weight on `V`, `0` on dummies. -/
def padWeight {r : ℕ} (w : α → ℤ) : α ⊕ Fin r → ℤ
  | .inl a => w a
  | .inr _ => 0

private lemma mem_padOrig {r : ℕ} {S : Finset (α ⊕ Fin r)} {a : α} :
    a ∈ padOrig S ↔ Sum.inl a ∈ S := by
  simp only [padOrig, Finset.mem_biUnion]
  constructor
  · rintro ⟨z, hz, ha⟩
    cases z with
    | inl b => simp only [Finset.mem_singleton] at ha; rwa [ha]
    | inr _ => simp at ha
  · intro h; exact ⟨.inl a, h, Finset.mem_singleton_self a⟩

omit [DecidableEq α] in
private lemma mem_padDum {r : ℕ} {S : Finset (α ⊕ Fin r)} {j : Fin r} :
    j ∈ padDum S ↔ Sum.inr j ∈ S := by
  simp only [padDum, Finset.mem_biUnion]
  constructor
  · rintro ⟨z, hz, hj⟩
    cases z with
    | inl _ => simp at hj
    | inr k => simp only [Finset.mem_singleton] at hj; rwa [hj]
  · intro h; exact ⟨.inr j, h, Finset.mem_singleton_self j⟩

private lemma padOrig_coe_eq_preimage {r : ℕ} (S : Finset (α ⊕ Fin r)) :
    ((padOrig S : Finset α) : Set α) = Sum.inl ⁻¹' (S : Set (α ⊕ Fin r)) := by
  ext a; simp [mem_padOrig]

private lemma card_eq_padOrig_add_padDum {r : ℕ} (S : Finset (α ⊕ Fin r)) :
    S.card = (padOrig S).card + (padDum S).card := by
  have hun : S = (padOrig S).image Sum.inl ∪ (padDum S).image Sum.inr := by
    ext z; cases z with
    | inl a => simp [mem_padOrig]
    | inr j => simp [mem_padDum]
  have hdisj : Disjoint ((padOrig S).image Sum.inl) ((padDum S).image Sum.inr) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, -, h⟩ := Finset.mem_image.mp h2
    cases h
  conv_lhs => rw [hun]
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

/-- Independence predicate of the Section 2 padded & truncated matroid
`\tilde{M} = (M ⊕ U_{r, r})|_r` (`main.tex:300-303`):
`S` is independent iff `S` is finite, `|S| ≤ r`, and `Sum.inl ⁻¹' S ∈ M.Indep`. -/
def padIndep (M : Matroid α) (r : ℕ) (S : Set (α ⊕ Fin r)) : Prop :=
  S.Finite ∧ S.ncard ≤ r ∧ M.Indep (Sum.inl ⁻¹' S)

/-- Section 2 padded and rank-`r`-truncated matroid `\tilde{M}` on `M.E ⊕ Fin r`
(`main.tex:297-307`). -/
noncomputable def paddedMatroid (M : Matroid α) (r : ℕ) : Matroid (α ⊕ Fin r) :=
  (IndepMatroid.ofFinitary
    (E := Sum.inl '' M.E ∪ Set.range Sum.inr)
    (Indep := padIndep M r)
    (indep_empty := ⟨Set.finite_empty, by simp, by simp⟩)
    (indep_subset := fun I J hJ hIJ ↦
      ⟨hJ.1.subset hIJ, le_trans (Set.ncard_le_ncard hIJ hJ.1) hJ.2.1,
       hJ.2.2.subset (Set.preimage_mono hIJ)⟩)
    (indep_aug := fun I B hI hInot hBmax ↦ by
      set If : Finset (α ⊕ Fin r) := hI.1.toFinset
      set Bf : Finset (α ⊕ Fin r) := hBmax.1.1.toFinset
      have hIf_coe : (If : Set (α ⊕ Fin r)) = I := Set.Finite.coe_toFinset hI.1
      have hBf_coe : (Bf : Set (α ⊕ Fin r)) = B := Set.Finite.coe_toFinset hBmax.1.1
      have hIf_card : If.card = I.ncard := by rw [← hIf_coe, Set.ncard_coe_finset]
      have hBf_card : Bf.card = B.ncard := by rw [← hBf_coe, Set.ncard_coe_finset]
      have hBcard : Bf.card = r := by
        have hle : Bf.card ≤ r := hBf_card ▸ hBmax.1.2.1
        by_contra hne
        have hlt : Bf.card < r := by omega
        have hdum_lt : (padDum Bf).card < (Finset.univ : Finset (Fin r)).card := by
          rw [Finset.card_fin]; have := card_eq_padOrig_add_padDum Bf; omega
        obtain ⟨j, -, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hdum_lt
        have hjB : Sum.inr j ∉ B := by
          rw [← hBf_coe, Finset.mem_coe, ← mem_padDum]; exact hjnot
        have hins : padIndep M r (insert (Sum.inr j) B) := by
          refine ⟨hBmax.1.1.insert _, ?_, ?_⟩
          · rw [Set.ncard_insert_of_notMem hjB hBmax.1.1, ← hBf_card]; omega
          · convert hBmax.1.2.2 using 1; ext a; simp
        have hsub := hBmax.2 hins (Set.subset_insert _ B)
        exact hjB (hsub (Set.mem_insert _ _))
      have hIcard_lt : If.card < r := by
        have hle : If.card ≤ r := hIf_card ▸ hI.2.1
        by_contra hge
        have heq : If.card = r := by omega
        apply hInot
        refine ⟨hI, fun K hK hIK ↦ ?_⟩
        have hKcard : K.ncard ≤ I.ncard := by rw [← hIf_card, heq]; exact hK.2.1
        exact (Set.eq_of_subset_of_ncard_le hIK hKcard hK.1).symm.subset
      have hsplitI := card_eq_padOrig_add_padDum If
      have hsplitB := card_eq_padOrig_add_padDum Bf
      by_cases hdum : (padDum If).card < (padDum Bf).card
      · obtain ⟨j, hjB, hjI⟩ := Finset.exists_mem_notMem_of_card_lt_card hdum
        refine ⟨Sum.inr j, ⟨?_, ?_⟩, hI.1.insert _, ?_, ?_⟩
        · rw [← hBf_coe, Finset.mem_coe]; exact mem_padDum.mp hjB
        · rw [← hIf_coe, Finset.mem_coe]; exact fun h ↦ hjI (mem_padDum.mpr h)
        · have hjnotI : Sum.inr j ∉ I := by
            rw [← hIf_coe, Finset.mem_coe]; exact fun h ↦ hjI (mem_padDum.mpr h)
          rw [Set.ncard_insert_of_notMem hjnotI hI.1, ← hIf_card]; omega
        · convert hI.2.2 using 1; ext a; simp
      · have horig : (padOrig If).card < (padOrig Bf).card := by omega
        have hIorig : M.Indep ((padOrig If : Finset α) : Set α) := by
          rw [padOrig_coe_eq_preimage, hIf_coe]; exact hI.2.2
        have hBorig : M.Indep ((padOrig Bf : Finset α) : Set α) := by
          rw [padOrig_coe_eq_preimage, hBf_coe]; exact hBmax.1.2.2
        have henc : ((padOrig If : Finset α) : Set α).encard <
            ((padOrig Bf : Finset α) : Set α).encard := by
          rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]
          exact Nat.cast_lt.mpr horig
        obtain ⟨a, ⟨haB, haI⟩, hind⟩ := hIorig.exists_insert_of_encard_lt hBorig henc
        have ha_inB : Sum.inl a ∈ B := by
          rw [← hBf_coe, Finset.mem_coe]; exact mem_padOrig.mp (Finset.mem_coe.mp haB)
        have ha_notI : Sum.inl a ∉ I := by
          rw [← hIf_coe, Finset.mem_coe]; exact fun h ↦ haI (Finset.mem_coe.mpr (mem_padOrig.mpr h))
        refine ⟨Sum.inl a, ⟨ha_inB, ha_notI⟩, hI.1.insert _, ?_, ?_⟩
        · rw [Set.ncard_insert_of_notMem ha_notI hI.1, ← hIf_card]; omega
        · convert hind using 1
          rw [padOrig_coe_eq_preimage, hIf_coe]; ext b; simp)
    (indep_compact := fun S hfin ↦ by
      have hSfin : S.Finite := by
        by_contra hinf
        obtain ⟨T, hTS, hTfin, hTcard⟩ :=
          (Set.not_finite.mp hinf).exists_subset_ncard_eq (r + 1)
        have := (hfin T hTS hTfin).2.1
        omega
      exact hfin S Set.Subset.rfl hSfin)
    (subset_ground := fun I hI z hz ↦ by
      cases z with
      | inl a => exact Or.inl ⟨a, hI.2.2.subset_ground hz, rfl⟩
      | inr j => exact Or.inr ⟨j, rfl⟩)).matroid

theorem paddedMatroid_E {M : Matroid α} {V : Finset α} (hV : M.E = (V : Set α)) (r : ℕ) :
    (paddedMatroid M r).E = (padGround V r : Set (α ⊕ Fin r)) := by
  ext z
  change z ∈ Sum.inl '' M.E ∪ Set.range Sum.inr ↔ z ∈ (padGround V r : Set (α ⊕ Fin r))
  rw [hV]
  cases z with
  | inl a => simp [padGround]
  | inr j => simp [padGround]

theorem paddedMatroid_indep_iff {M : Matroid α} {r : ℕ} {S : Finset (α ⊕ Fin r)} :
    (paddedMatroid M r).Indep (S : Set (α ⊕ Fin r)) ↔
      S.card ≤ r ∧ M.Indep ((padOrig S : Finset α) : Set α) := by
  change padIndep M r (S : Set (α ⊕ Fin r)) ↔ _
  simp only [padIndep, Set.ncard_coe_finset, padOrig_coe_eq_preimage]
  exact ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨S.finite_toSet, h.1, h.2⟩⟩

theorem paddedMatroid_isBase_iff {M : Matroid α} {r : ℕ} {B : Finset (α ⊕ Fin r)} :
    (paddedMatroid M r).IsBase (B : Set (α ⊕ Fin r)) ↔
      B.card = r ∧ M.Indep ((padOrig B : Finset α) : Set α) := by
  rw [Matroid.isBase_iff_maximal_indep]
  constructor
  · rintro ⟨hBind, hBmax⟩
    obtain ⟨hle, hM⟩ := paddedMatroid_indep_iff.mp hBind
    refine ⟨?_, hM⟩
    by_contra hne
    have hlt : B.card < r := by omega
    have hdum_lt : (padDum B).card < (Finset.univ : Finset (Fin r)).card := by
      rw [Finset.card_fin]; have := card_eq_padOrig_add_padDum B; omega
    obtain ⟨j, -, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hdum_lt
    have hjB : Sum.inr j ∉ B := fun h ↦ hjnot (mem_padDum.mpr h)
    have hins : (paddedMatroid M r).Indep ((insert (Sum.inr j) B : Finset (α ⊕ Fin r)) :
        Set (α ⊕ Fin r)) := by
      rw [paddedMatroid_indep_iff, Finset.card_insert_of_notMem hjB]
      refine ⟨by omega, ?_⟩
      convert hM using 1; ext a; simp [mem_padOrig]
    have hsub := hBmax hins (Finset.coe_subset.mpr (Finset.subset_insert _ B))
    exact hjB (Finset.mem_coe.mp (hsub (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))))
  · rintro ⟨hcard, hM⟩
    have hBind : (paddedMatroid M r).Indep (B : Set (α ⊕ Fin r)) :=
      paddedMatroid_indep_iff.mpr ⟨hcard.le, hM⟩
    refine ⟨hBind, fun K hKind hBK ↦ ?_⟩
    have hKind' : padIndep M r K := hKind
    have hKfin : K.Finite := hKind'.1
    have hKcard : K.ncard ≤ (B : Set (α ⊕ Fin r)).ncard := by
      rw [Set.ncard_coe_finset, hcard]; exact hKind'.2.1
    exact (Set.eq_of_subset_of_ncard_le hBK hKcard hKfin).symm.subset

/-- **Section 2 padded rank formula (`main.tex:305-306`)**:
`\tilde{rank}(S) = min(rank(S \ Z) + |S ∩ Z|, r)`. -/
theorem paddedMatroid_eRk_toNat (M : Matroid α) (r : ℕ) (S : Finset (α ⊕ Fin r)) :
    ((paddedMatroid M r).eRk (S : Set (α ⊕ Fin r))).toNat =
      min ((M.eRk ((padOrig S : Finset α) : Set α)).toNat + (padDum S).card) r := by
  have hSfin : (S : Set (α ⊕ Fin r)).Finite := S.finite_toSet
  have hS_lt : (paddedMatroid M r).eRk (S : Set (α ⊕ Fin r)) ≠ ⊤ :=
    ((paddedMatroid M r).isRkFinite_of_finite hSfin).eRk_lt_top.ne
  have horig_lt : M.eRk ((padOrig S : Finset α) : Set α) ≠ ⊤ :=
    (M.isRkFinite_of_finite (padOrig S).finite_toSet).eRk_lt_top.ne
  apply le_antisymm
  · obtain ⟨B, hB⟩ := (paddedMatroid M r).exists_isBasis' (S : Set (α ⊕ Fin r))
    have hBfin : B.Finite := hSfin.subset hB.subset
    set Bf : Finset (α ⊕ Fin r) := hBfin.toFinset
    have hBf_coe : (Bf : Set (α ⊕ Fin r)) = B := Set.Finite.coe_toFinset hBfin
    have hBf_sub : Bf ⊆ S := Finset.coe_subset.mp (hBf_coe.symm ▸ hB.subset)
    have hB_eq : ((paddedMatroid M r).eRk (S : Set (α ⊕ Fin r))).toNat = Bf.card := by
      rw [← hB.eRk_eq_eRk, hB.indep.eRk_eq_encard, ← hBf_coe,
        Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast]
    obtain ⟨hBf_le, hBf_M⟩ := paddedMatroid_indep_iff.mp (hBf_coe.symm ▸ hB.indep)
    rw [hB_eq]
    refine le_min ?_ hBf_le
    rw [card_eq_padOrig_add_padDum Bf]
    have h1 : (padOrig Bf).card ≤ (M.eRk ((padOrig S : Finset α) : Set α)).toNat := by
      have hsub : ((padOrig Bf : Finset α) : Set α) ⊆ ((padOrig S : Finset α) : Set α) := by
        intro a ha; simp only [Finset.mem_coe, mem_padOrig] at ha ⊢; exact hBf_sub ha
      have hrk : ((padOrig Bf).card : ℕ∞) ≤ M.eRk ((padOrig S : Finset α) : Set α) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, ← hBf_M.eRk_eq_encard]
        exact M.eRk_mono hsub
      simpa [ENat.toNat_natCast] using ENat.toNat_le_toNat hrk horig_lt
    have h2 : (padDum Bf).card ≤ (padDum S).card := by
      refine Finset.card_le_card fun j hj ↦ ?_
      rw [mem_padDum] at hj ⊢; exact hBf_sub hj
    omega
  · obtain ⟨A, hA⟩ := M.exists_isBasis' ((padOrig S : Finset α) : Set α)
    have hAfin : A.Finite := (padOrig S).finite_toSet.subset hA.subset
    set Af : Finset α := hAfin.toFinset
    have hAf_coe : (Af : Set α) = A := Set.Finite.coe_toFinset hAfin
    have hAf_sub : Af ⊆ padOrig S := Finset.coe_subset.mp (hAf_coe.symm ▸ hA.subset)
    have hAf_card : Af.card = (M.eRk ((padOrig S : Finset α) : Set α)).toNat := by
      rw [← hA.eRk_eq_eRk, hA.indep.eRk_eq_encard, ← hAf_coe,
        Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast]
    set T : Finset (α ⊕ Fin r) := Af.image Sum.inl ∪ (padDum S).image Sum.inr
    have hT_sub : T ⊆ S := by
      intro z hz; rcases Finset.mem_union.mp hz with h1 | h2
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1; exact mem_padOrig.mp (hAf_sub ha)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2; exact mem_padDum.mp hj
    have hT_disj : Disjoint (Af.image Sum.inl) ((padDum S).image Sum.inr) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, -, h⟩ := Finset.mem_image.mp h2; cases h
    have hT_card : T.card = (M.eRk ((padOrig S : Finset α) : Set α)).toNat + (padDum S).card := by
      rw [Finset.card_union_of_disjoint hT_disj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective, hAf_card]
    obtain ⟨U, hUT, hUcard⟩ :=
      Finset.exists_subset_card_eq (s := T)
        (n := min ((M.eRk ((padOrig S : Finset α) : Set α)).toNat + (padDum S).card) r)
        (hT_card.symm ▸ Nat.min_le_left _ r)
    have hUind : (paddedMatroid M r).Indep (U : Set (α ⊕ Fin r)) := by
      rw [paddedMatroid_indep_iff]
      refine ⟨hUcard ▸ Nat.min_le_right _ r, ?_⟩
      have hUorig : ((padOrig U : Finset α) : Set α) ⊆ A := by
        intro a ha; rw [← hAf_coe, Finset.mem_coe]
        have haT := hUT (mem_padOrig.mp (Finset.mem_coe.mp ha))
        rcases Finset.mem_union.mp haT with h1 | h2
        · obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp h1
          exact (Sum.inl.inj heq) ▸ hb
        · obtain ⟨j, -, heq⟩ := Finset.mem_image.mp h2; cases heq
      exact hA.indep.subset hUorig
    have hrk_le : (U.card : ℕ∞) ≤ (paddedMatroid M r).eRk (S : Set (α ⊕ Fin r)) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, ← hUind.eRk_eq_encard]
      exact (paddedMatroid M r).eRk_mono (Finset.coe_subset.mpr (hUT.trans hT_sub))
    rw [← hUcard]
    simpa [ENat.toNat_natCast] using ENat.toNat_le_toNat hrk_le hS_lt

/-- 1-to-1 query handler lifting a rank-oracle program on `(M₁.restrict Vpos, M₂.restrict Vpos)` to
`(M₁, M₂)`. -/
def restrictQueryHandler (Vpos : Finset α) :
    {ι : Type} → RankPairQuery α ι → FreeM (RankPairQuery α) ι
  | _, .inl (.rank S) => RankPairQuery.liftLeft (RankQuery.ask (S ∩ Vpos))
  | _, .inr (.rank S) => RankPairQuery.liftRight (RankQuery.ask (S ∩ Vpos))

/-- 1-to-1 query handler lifting a rank-oracle program on the padded matroids
`(paddedMatroid (M₁.restrict Vpos) r, paddedMatroid (M₂.restrict Vpos) r)` to the original
`(M₁, M₂)` oracle (`main.tex:305-307`). -/
def padQueryHandler (Vpos : Finset α) (r : ℕ) :
    {ι : Type} → RankPairQuery (α ⊕ Fin r) ι → FreeM (RankPairQuery α) ι
  | _, .inl (.rank S) => do
    let rk ← RankPairQuery.liftLeft (RankQuery.ask (padOrig S ∩ Vpos))
    pure (min (rk + (padDum S).card) r)
  | _, .inr (.rank S) => do
    let rk ← RankPairQuery.liftRight (RankQuery.ask (padOrig S ∩ Vpos))
    pure (min (rk + (padDum S).card) r)

private theorem liftM_eval_and_count {F G : Type → Type} {γ : Type}
    (handler : {ι : Type} → F ι → FreeM G ι)
    (oracle : {ι : Type} → G ι → ι)
    (h1 : ∀ {ι} (op : F ι), (handler op).countQueries oracle = 1) :
    ∀ prog : FreeM F γ,
      (prog.liftM handler).eval oracle =
        prog.eval (fun op ↦ (handler op).eval oracle) ∧
      (prog.liftM handler).countQueries oracle =
        prog.countQueries (fun op ↦ (handler op).eval oracle) := by
  intro prog
  induction prog using FreeM.induction with
  | pure a => simp [FreeM.liftM_pure]
  | lift_bind op cont ih =>
    simp only [FreeM.bind_eq_bind, FreeM.liftM_lift_bind, FreeM.eval_bind, FreeM.eval_lift,
      FreeM.countQueries_bind, FreeM.countQueries_lift, h1 op]
    exact ⟨(ih _).1, by rw [(ih _).2]⟩

private lemma restrictQueryHandler_count (Vpos : Finset α)
    (oracle : {ι : Type} → RankPairQuery α ι → ι) {ι : Type} (op : RankPairQuery α ι) :
    (restrictQueryHandler Vpos op).countQueries oracle = 1 := by
  cases op with
  | inl q => cases q with | rank S => simp [restrictQueryHandler]
  | inr q => cases q with | rank S => simp [restrictQueryHandler]

private lemma padQueryHandler_count (Vpos : Finset α) (r : ℕ)
    (oracle : {ι : Type} → RankPairQuery α ι → ι) {ι : Type} (op : RankPairQuery (α ⊕ Fin r) ι) :
    (padQueryHandler Vpos r op).countQueries oracle = 1 := by
  cases op with
  | inl q => cases q with | rank S => simp [padQueryHandler]
  | inr q => cases q with | rank S => simp [padQueryHandler]

private lemma implementsMatroid_restrict {M₁ M₂ : Matroid α}
    {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    (Vpos : Finset α) :
    let o' : {ι : Type} → RankPairQuery α ι → ι :=
      fun op ↦ (restrictQueryHandler Vpos op).eval oracle
    RankQuery.ImplementsMatroid (RankPairQuery.left o') (M₁.restrict (Vpos : Set α)) ∧
    RankQuery.ImplementsMatroid (RankPairQuery.right o') (M₂.restrict (Vpos : Set α)) := by
  constructor
  · intro S
    change (RankPairQuery.liftLeft (RankQuery.ask (S ∩ Vpos))).eval oracle = _
    rw [RankPairQuery.eval_liftLeft, RankQuery.eval_ask]
    exact (hM₁ (S ∩ Vpos)).trans (by rw [Matroid.restrict_eRk_eq', Finset.coe_inter])
  · intro S
    change (RankPairQuery.liftRight (RankQuery.ask (S ∩ Vpos))).eval oracle = _
    rw [RankPairQuery.eval_liftRight, RankQuery.eval_ask]
    exact (hM₂ (S ∩ Vpos)).trans (by rw [Matroid.restrict_eRk_eq', Finset.coe_inter])

private lemma implementsMatroid_pad {M₁ M₂ : Matroid α}
    {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    (Vpos : Finset α) (r : ℕ) :
    let o' : {ι : Type} → RankPairQuery (α ⊕ Fin r) ι → ι :=
      fun op ↦ (padQueryHandler Vpos r op).eval oracle
    RankQuery.ImplementsMatroid (RankPairQuery.left o')
      (paddedMatroid (M₁.restrict (Vpos : Set α)) r) ∧
    RankQuery.ImplementsMatroid (RankPairQuery.right o')
      (paddedMatroid (M₂.restrict (Vpos : Set α)) r) := by
  constructor
  · intro S
    change min ((RankPairQuery.liftLeft (RankQuery.ask (padOrig S ∩ Vpos))).eval oracle +
      (padDum S).card) r = _
    rw [RankPairQuery.eval_liftLeft, RankQuery.eval_ask]
    have h1 : RankPairQuery.left oracle (.rank (padOrig S ∩ Vpos)) =
        (M₁.eRk ((padOrig S ∩ Vpos : Finset α) : Set α)).toNat := hM₁ (padOrig S ∩ Vpos)
    rw [h1, paddedMatroid_eRk_toNat, Matroid.restrict_eRk_eq', Finset.coe_inter]
  · intro S
    change min ((RankPairQuery.liftRight (RankQuery.ask (padOrig S ∩ Vpos))).eval oracle +
      (padDum S).card) r = _
    rw [RankPairQuery.eval_liftRight, RankQuery.eval_ask]
    have h2 : RankPairQuery.right oracle (.rank (padOrig S ∩ Vpos)) =
        (M₂.eRk ((padOrig S ∩ Vpos : Finset α) : Set α)).toNat := hM₂ (padOrig S ∩ Vpos)
    rw [h2, paddedMatroid_eRk_toNat, Matroid.restrict_eRk_eq', Finset.coe_inter]

private lemma sum_padWeight_eq {r : ℕ} (w : α → ℤ) (B : Finset (α ⊕ Fin r)) :
    ∑ z ∈ B, padWeight w z = ∑ a ∈ padOrig B, w a := by
  have hun : B = (padOrig B).image Sum.inl ∪ (padDum B).image Sum.inr := by
    ext z; cases z with
    | inl a => simp [mem_padOrig]
    | inr j => simp [mem_padDum]
  have hdisj : Disjoint ((padOrig B).image Sum.inl) ((padDum B).image Sum.inr) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, -, h⟩ := Finset.mem_image.mp h2; cases h
  conv_lhs => rw [hun]
  rw [Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
    Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
  simp [padWeight]

end PaddingReduction

/-! ### Section 2 & Theorem 1.1 / Theorem 2.4: Full Weighted Matroid Intersection Algorithm -/

section WeightedMatroidIntersection

variable {α : Type} [DecidableEq α]

/-- Repeatedly applies `scalePhaseProg` `steps` times, halving `ε` at each step
(`main.tex:398-399`). -/
def scaleLoop {γ : Type} [DecidableEq γ] (xs : List γ) (w : γ → ℚ) :
    ℕ → (γ → ℚ) → (γ → ℚ) → Finset γ → ℚ →
    FreeM (RankPairQuery γ) ((γ → ℚ) × (γ → ℚ) × Finset γ)
  | 0, w₁, w₂, S, _ => pure (w₁, w₂, S)
  | steps + 1, w₁, _, S, ε => do
    let (w₁', w₂', S') ← scalePhaseProg xs w w₁ (ε / 2) S
    scaleLoop xs w steps w₁' w₂' S' (ε / 2)

/-- Full exact weighted matroid intersection algorithm under rank oracles (`main.tex:288-309`,
`385-406`):
1. Filters positive-weight elements `posXs ⊆ xs` and computes a maximum-cardinality common
   independent set `S₀` via `unweightedMatroidIntersectionProg` (`r = |S₀|`).
2. Pads `(M₁ ↾ V⁺, M₂ ↾ V⁺)` with `r` zero-weight dummy elements on `α ⊕ Fin r`, initializes the
   `W`-solution `w₁ = w₂ = W / 2` on the all-dummy common basis `B₀`, and runs
   `T = ⌊log₂(r W)⌋ + 1` halving iterations of `scalePhaseProg` via `padQueryHandler`.
3. Projects the resulting exact maximum-weight common basis back to `α`. -/
def weightedMatroidIntersectionProg (xs : List α) (w : α → ℤ) :
    FreeM (RankPairQuery α) (Finset α) := do
  let posXs := xs.dedup.filter (fun x ↦ decide (0 < w x))
  let S₀ ← (unweightedMatroidIntersectionProg posXs).liftM (restrictQueryHandler posXs.toFinset)
  let r := S₀.card
  if r = 0 then
    pure ∅
  else
    let Wpos : ℕ := max 1 (posXs.foldl (fun acc x ↦ max acc (w x).toNat) 0)
    let padXs : List (α ⊕ Fin r) := posXs.map Sum.inl ++ (List.finRange r).map Sum.inr
    let wPad : α ⊕ Fin r → ℚ := fun z ↦ (padWeight w z : ℚ)
    let B₀ : Finset (α ⊕ Fin r) := Finset.univ.image Sum.inr
    let T : ℕ := Nat.log 2 (r * Wpos) + 1
    let (_, _, B) ←
      (scaleLoop padXs wPad T (fun _ ↦ (Wpos : ℚ) / 2) (fun _ ↦ (Wpos : ℚ) / 2) B₀ (Wpos : ℚ)).liftM
        (padQueryHandler posXs.toFinset r)
    pure (padOrig B)

private theorem scaleLoop_spec {γ : Type} [DecidableEq γ]
    {M₁ M₂ : Matroid γ} {oracle : {ι : Type} → RankPairQuery γ ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    {xs : List γ} {w : γ → ℚ}
    (hV₁ : M₁.E = (xs.toFinset : Set γ)) (hV₂ : M₂.E = (xs.toFinset : Set γ)) :
    ∀ steps : ℕ, ∀ w₁ w₂ : γ → ℚ, ∀ S : Finset γ, ∀ ε : ℚ,
      0 < ε → IsEpsSolution M₁ M₂ xs.toFinset w ε w₁ w₂ S →
      let res := (scaleLoop xs w steps w₁ w₂ S ε).eval oracle
      IsEpsSolution M₁ M₂ xs.toFinset w (ε / (2 : ℚ) ^ steps) res.1 res.2.1 res.2.2 ∧
      res.2.2.card = S.card ∧
      (scaleLoop xs w steps w₁ w₂ S ε).countQueries oracle ≤
        steps * (196 * xs.length * max 1 (Nat.sqrt (S.card * Nat.sqrt S.card)) *
          (Nat.log 2 xs.length + 1)) := by
  intro steps
  induction steps with
  | zero =>
    intro w₁ w₂ S ε _ hsol
    simp only [scaleLoop, FreeM.eval_pure, FreeM.countQueries_pure, pow_zero, div_one, zero_mul]
    exact ⟨hsol, trivial, le_rfl⟩
  | succ steps ih =>
    intro w₁ w₂ S ε hε hsol
    have hε2 : (0 : ℚ) < ε / 2 := half_pos hε
    have h2eq : (2 : ℕ) • (ε / 2) = ε := by rw [nsmul_eq_mul]; push_cast; ring
    have hph := thm_main_nat hM₁ hM₂ hV₁ hV₂ hε2 (h2eq.symm ▸ hsol)
    set res₁ := (scalePhaseProg xs w w₁ (ε / 2) S).eval oracle
    have hph' := isEpsPartialSolution_iff.mp (isEpsSolution_iff.mp hph.1)
    have hsol' := isEpsPartialSolution_iff.mp (isEpsSolution_iff.mp hsol)
    have hcard₁ : res₁.2.2.card = S.card := isBase_card_eq hph'.2.1.isBase hsol'.2.1.isBase
    obtain ⟨hsol_end, hcard_end, hq_rec⟩ := ih res₁.1 res₁.2.1 res₁.2.2 (ε / 2) hε2 hph.1
    have hdiv : ε / 2 / (2 : ℚ) ^ steps = ε / (2 : ℚ) ^ (steps + 1) := by
      rw [div_div, pow_succ']
    simp only [scaleLoop, FreeM.eval_bind, FreeM.countQueries_bind]
    refine ⟨hdiv ▸ hsol_end, hcard_end.trans hcard₁, ?_⟩
    rw [hcard₁] at hq_rec
    have hstep : (steps + 1) * (196 * xs.length * max 1 (Nat.sqrt (S.card * Nat.sqrt S.card)) *
        (Nat.log 2 xs.length + 1)) =
        196 * xs.length * max 1 (Nat.sqrt (S.card * Nat.sqrt S.card)) * (Nat.log 2 xs.length + 1) +
        steps * (196 * xs.length * max 1 (Nat.sqrt (S.card * Nat.sqrt S.card)) *
          (Nat.log 2 xs.length + 1)) := by ring
    change (scalePhaseProg xs w w₁ (ε / 2) S).countQueries oracle +
        (scaleLoop xs w steps res₁.1 res₁.2.1 res₁.2.2 (ε / 2)).countQueries oracle ≤ _
    omega

omit [DecidableEq α] in
private lemma foldl_max_ge (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ),
      init ≤ l.foldl (fun acc x ↦ max acc (f x)) init ∧
      ∀ x ∈ l, f x ≤ l.foldl (fun acc x ↦ max acc (f x)) init := by
  intro l
  induction l with
  | nil => intro init; exact ⟨le_rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
  | cons a t ih =>
    intro init
    obtain ⟨h1, h2⟩ := ih (max init (f a))
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hxt

omit [DecidableEq α] in
private lemma foldl_max_le (f : α → ℕ) {B : ℕ} :
    ∀ (l : List α) (init : ℕ), init ≤ B → (∀ x ∈ l, f x ≤ B) →
      l.foldl (fun acc x ↦ max acc (f x)) init ≤ B := by
  intro l
  induction l with
  | nil => intro init h _; exact h
  | cons a t ih =>
    intro init hinit hall
    exact ih (max init (f a)) (max_le hinit (hall a List.mem_cons_self))
      (fun x hx ↦ hall x (List.mem_cons_of_mem a hx))

private lemma sqrt_add_one_le_two_rpow (r : ℕ) :
    ((Nat.sqrt r + 1 : ℕ) : ℝ) ≤ 2 * max (1 : ℝ) ((r : ℝ) ^ ((3 : ℝ) / 4)) := by
  by_cases hr0 : r = 0
  · subst hr0; norm_num
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have h1_le_rpow : (1 : ℝ) ≤ (r : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.one_le_rpow (by exact_mod_cast hr1) (by norm_num)
    have hsq_le : ((Nat.sqrt r : ℕ) : ℝ) ≤ (r : ℝ) ^ ((3 : ℝ) / 4) := by
      have h4 : ((Nat.sqrt r : ℕ) : ℝ) ^ (4 : ℕ) ≤ ((r : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) := by
        have hnat : (Nat.sqrt r) ^ 4 ≤ r ^ 3 := by
          have hs2 : Nat.sqrt r * Nat.sqrt r ≤ r := Nat.sqrt_le r
          calc (Nat.sqrt r) ^ 4 = (Nat.sqrt r * Nat.sqrt r) * (Nat.sqrt r * Nat.sqrt r) := by ring
            _ ≤ r * r := Nat.mul_le_mul hs2 hs2
            _ = r * r * 1 := by ring
            _ ≤ r * r * r := Nat.mul_le_mul_left _ hr1
            _ = r ^ 3 := by ring
        have hnatR : ((Nat.sqrt r : ℕ) : ℝ) ^ (4 : ℕ) ≤ (r : ℝ) ^ (3 : ℕ) := by exact_mod_cast hnat
        have hrpow : ((r : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = (r : ℝ) ^ (3 : ℕ) := by
          rw [← Real.rpow_mul_natCast hr_nn]
          have h3 : ((3 : ℝ) / 4) * (4 : ℕ) = (3 : ℕ) := by norm_num
          rw [h3, Real.rpow_natCast]
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (Real.rpow_nonneg hr_nn _) h4
    push_cast
    have hmax : (r : ℝ) ^ ((3 : ℝ) / 4) ≤ max (1 : ℝ) ((r : ℝ) ^ ((3 : ℝ) / 4)) := le_max_right _ _
    linarith

/-- **Theorem 2.4 (`thm:weighted_matroid_intersection`, `main.tex:385`)**:
given two matroids `M₁, M₂` on finite ground set `V = xs.toFinset` accessed via rank oracles and
integer weights `w : α → ℤ`, `weightedMatroidIntersectionProg xs w` computes a maximum-weight
common independent set `S* ∈ I₁ ∩ I₂` using at most
`816 * n * max 1 (r^{3/4}) * (⌊log₂ n⌋ + 1) * (⌊log₂(r W + 1)⌋ + 1)` rank queries, where
`r = max_{S ∈ I₁ ∩ I₂} |S|` and `W = max_{x ∈ V} |w(x)|`. -/
theorem thm_weighted_matroid_intersection
    {M₁ M₂ : Matroid α} {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    {xs : List α} (w : α → ℤ)
    {Jopt : Finset α} (hJmax : IsMaxCommonIndep M₁ M₂ xs.toFinset Jopt) :
    let S := (weightedMatroidIntersectionProg xs w).eval oracle
    let W := xs.toFinset.sup (fun x ↦ (w x).natAbs)
    S ⊆ xs.toFinset ∧
    IsCommonIndep M₁ M₂ S ∧
    (∀ J : Finset α, J ⊆ xs.toFinset → IsCommonIndep M₁ M₂ J → ∑ x ∈ J, w x ≤ ∑ x ∈ S, w x) ∧
    ((weightedMatroidIntersectionProg xs w).countQueries oracle : ℝ) ≤
      816 * (xs.length : ℝ) * max (1 : ℝ) ((Jopt.card : ℝ) ^ ((3 : ℝ) / 4)) *
        ((Nat.log 2 xs.length + 1 : ℕ) : ℝ) *
        ((Nat.log 2 (Jopt.card * W + 1) + 1 : ℕ) : ℝ) := by
  set posXs := xs.dedup.filter (fun x ↦ decide (0 < w x))
  set Vpos := posXs.toFinset
  set W := xs.toFinset.sup (fun x ↦ (w x).natAbs)
  have hpos_nd : posXs.Nodup := (List.nodup_dedup xs).filter _
  have hpos_len : posXs.length ≤ xs.length :=
    le_trans (List.length_filter_le _ _) (List.dedup_sublist xs).length_le
  have hVpos_sub : Vpos ⊆ xs.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (List.mem_dedup.mp (List.mem_filter.mp (List.mem_toFinset.mp hx)).1)
  have hVpos_pos : ∀ x ∈ Vpos, 0 < w x := fun x hx ↦
    of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
  have hM₁_res_E : (M₁.restrict (Vpos : Set α)).E = (Vpos : Set α) := Matroid.restrict_ground_eq
  have hM₂_res_E : (M₂.restrict (Vpos : Set α)).E = (Vpos : Set α) := Matroid.restrict_ground_eq
  obtain ⟨hres_eval, hres_cnt⟩ :=
    liftM_eval_and_count (restrictQueryHandler Vpos) oracle (restrictQueryHandler_count Vpos oracle)
      (unweightedMatroidIntersectionProg posXs)
  obtain ⟨hM₁r, hM₂r⟩ := implementsMatroid_restrict hM₁ hM₂ Vpos
  obtain ⟨hS₀_max, hS₀_q⟩ :=
    unweighted_matroid_intersection_spec hM₁r hM₂r hpos_nd hM₁_res_E hM₂_res_E
  set S₀ := (unweightedMatroidIntersectionProg posXs).eval
    (fun op ↦ (restrictQueryHandler Vpos op).eval oracle)
  set r := S₀.card
  have hS₀_ind : IsCommonIndep M₁ M₂ S₀ :=
    ⟨(Matroid.restrict_indep_iff.mp hS₀_max.2.1.indep_left).1,
     (Matroid.restrict_indep_iff.mp hS₀_max.2.1.indep_right).1⟩
  have hr_le_J : r ≤ Jopt.card := hJmax.2.2 S₀ (hS₀_max.1.trans hVpos_sub) hS₀_ind
  have hq_unw_le : (unweightedMatroidIntersectionProg posXs).countQueries
      (fun op ↦ (restrictQueryHandler Vpos op).eval oracle) ≤
      16 * xs.length * (Nat.sqrt r + 1) * (Nat.log 2 xs.length + 1) := by
    have hlog : Nat.log 2 posXs.length + 1 ≤ Nat.log 2 xs.length + 1 :=
      Nat.add_le_add_right (Nat.log_mono_right hpos_len) 1
    exact le_trans hS₀_q (Nat.mul_le_mul (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 16 hpos_len)) hlog)
  unfold weightedMatroidIntersectionProg
  dsimp only
  rw [FreeM.eval_bind, FreeM.countQueries_bind]
  dsimp only [Vpos, posXs] at hres_eval hres_cnt
  rw [hres_eval, hres_cnt]
  by_cases hr0 : r = 0
  · have hr0' : S₀.card = 0 := hr0
    simp only [hr0', ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, add_zero]
    refine ⟨Finset.empty_subset _, isCommonIndep_empty M₁ M₂, ?_, ?_⟩
    · intro J hJV hJind
      set Jpos := J.filter (fun x ↦ 0 < w x)
      have hJpos_sub : Jpos ⊆ Vpos := fun x hx ↦ by
        obtain ⟨hxJ, hwx⟩ := Finset.mem_filter.mp hx
        exact List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨List.mem_dedup.mpr (List.mem_toFinset.mp (hJV hxJ)), decide_eq_true hwx⟩)
      have hJpos_ind :
          IsCommonIndep (M₁.restrict (Vpos : Set α)) (M₂.restrict (Vpos : Set α)) Jpos :=
        ⟨Matroid.restrict_indep_iff.mpr
          ⟨hJind.indep_left.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)),
           Finset.coe_subset.mpr hJpos_sub⟩,
         Matroid.restrict_indep_iff.mpr
          ⟨hJind.indep_right.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)),
           Finset.coe_subset.mpr hJpos_sub⟩⟩
      have hcard0 : Jpos.card = 0 := by have := hS₀_max.2.2 Jpos hJpos_sub hJpos_ind; omega
      have hJ_nonpos : ∀ x ∈ J, w x ≤ 0 := fun x hx ↦ by
        by_contra hpos; push Not at hpos
        have : x ∈ Jpos := Finset.mem_filter.mpr ⟨hx, hpos⟩
        exact Finset.notMem_empty x (Finset.card_eq_zero.mp hcard0 ▸ this)
      rw [Finset.sum_empty]
      exact Finset.sum_nonpos hJ_nonpos
    · have hq0 : (unweightedMatroidIntersectionProg posXs).countQueries
          (fun op ↦ (restrictQueryHandler Vpos op).eval oracle) ≤
          16 * xs.length * 1 * (Nat.log 2 xs.length + 1) := by
        simpa [hr0] using hq_unw_le
      have hqR : ((unweightedMatroidIntersectionProg posXs).countQueries
          (fun op ↦ (restrictQueryHandler Vpos op).eval oracle) : ℝ) ≤
          16 * (xs.length : ℝ) * 1 * ((Nat.log 2 xs.length + 1 : ℕ) : ℝ) := by exact_mod_cast hq0
      have h1 : (1 : ℝ) ≤ max (1 : ℝ) ((Jopt.card : ℝ) ^ ((3 : ℝ) / 4)) := le_max_left _ _
      have h2 : (1 : ℝ) ≤ ((Nat.log 2 (Jopt.card * W + 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_pos _
      have hnn1 : (0 : ℝ) ≤ (xs.length : ℝ) := Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤ ((Nat.log 2 xs.length + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      calc ((unweightedMatroidIntersectionProg posXs).countQueries
            (fun op ↦ (restrictQueryHandler Vpos op).eval oracle) : ℝ)
          ≤ 16 * (xs.length : ℝ) * 1 * ((Nat.log 2 xs.length + 1 : ℕ) : ℝ) * 1 := by linarith
        _ ≤ 816 * (xs.length : ℝ) * max (1 : ℝ) ((Jopt.card : ℝ) ^ ((3 : ℝ) / 4)) *
            ((Nat.log 2 xs.length + 1 : ℕ) : ℝ) *
            ((Nat.log 2 (Jopt.card * W + 1) + 1 : ℕ) : ℝ) := by
          have ha : 16 * (xs.length : ℝ) * 1 ≤
              816 * (xs.length : ℝ) * max (1 : ℝ) ((Jopt.card : ℝ) ^ ((3 : ℝ) / 4)) := by
            nlinarith
          have hb := mul_le_mul_of_nonneg_right ha hnn2
          have hc := mul_le_mul hb h2 (by norm_num) (by positivity)
          exact hc
  · -- Non-trivial case `r ≥ 1`: run padded weight scaling.
    have hr0' : ¬ S₀.card = 0 := hr0
    simp only [hr0', ↓reduceIte]
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    set Wpos : ℕ := max 1 (posXs.foldl (fun acc x ↦ max acc (w x).toNat) 0)
    set padXs : List (α ⊕ Fin r) := posXs.map Sum.inl ++ (List.finRange r).map Sum.inr
    set wPad : α ⊕ Fin r → ℚ := fun z ↦ (padWeight w z : ℚ)
    set B₀ : Finset (α ⊕ Fin r) := Finset.univ.image Sum.inr
    set T : ℕ := Nat.log 2 (r * Wpos) + 1
    set PM₁ := paddedMatroid (M₁.restrict (Vpos : Set α)) r
    set PM₂ := paddedMatroid (M₂.restrict (Vpos : Set α)) r
    have hpadXs_fin : padXs.toFinset = padGround Vpos r := by
      ext z; simp only [padXs, padGround, Vpos, Finset.mem_union, Finset.mem_image,
        List.mem_toFinset, List.mem_append, List.mem_map, List.mem_finRange, Finset.mem_univ,
        true_and]
    have hPM₁_E : PM₁.E = (padXs.toFinset : Set (α ⊕ Fin r)) := by
      rw [hpadXs_fin]; exact paddedMatroid_E hM₁_res_E r
    have hPM₂_E : PM₂.E = (padXs.toFinset : Set (α ⊕ Fin r)) := by
      rw [hpadXs_fin]; exact paddedMatroid_E hM₂_res_E r
    have hWpos1 : 1 ≤ Wpos := le_max_left 1 _
    have hWpos_ge : ∀ x ∈ Vpos, w x ≤ (Wpos : ℤ) := fun x hx ↦ by
      have hmem : x ∈ posXs := List.mem_toFinset.mp hx
      have h1 := (foldl_max_ge (fun y ↦ (w y).toNat) posXs 0).2 x hmem
      have h2 : (w x).toNat ≤ Wpos := le_trans h1 (le_max_right 1 _)
      have hpos := hVpos_pos x hx
      omega
    have hWpos_le_W : Wpos ≤ W := by
      obtain ⟨x₀, hx₀S₀⟩ := Finset.card_pos.mp hr1
      have hx₀Vpos : x₀ ∈ Vpos := hS₀_max.1 hx₀S₀
      have hW1 : 1 ≤ W := by
        have hpos := hVpos_pos x₀ hx₀Vpos
        have hle := Finset.le_sup (f := fun x ↦ (w x).natAbs) (hVpos_sub hx₀Vpos)
        dsimp only [W]; omega
      refine max_le hW1 (foldl_max_le (fun y ↦ (w y).toNat) posXs 0 (Nat.zero_le _) fun y hy ↦ ?_)
      have hyVpos : y ∈ Vpos := List.mem_toFinset.mpr hy
      have hpos := hVpos_pos y hyVpos
      have hle := Finset.le_sup (f := fun x ↦ (w x).natAbs) (hVpos_sub hyVpos)
      dsimp only [W]; omega
    have hB₀_card : B₀.card = r := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
    have hB₀_orig : padOrig B₀ = ∅ := by
      ext a; simp [mem_padOrig, B₀]
    have hB₀_base₁ : PM₁.IsBase (B₀ : Set (α ⊕ Fin r)) :=
      paddedMatroid_isBase_iff.mpr
        ⟨hB₀_card, by rw [hB₀_orig, Finset.coe_empty]; exact (M₁.restrict _).empty_indep⟩
    have hB₀_base₂ : PM₂.IsBase (B₀ : Set (α ⊕ Fin r)) :=
      paddedMatroid_isBase_iff.mpr
        ⟨hB₀_card, by rw [hB₀_orig, Finset.coe_empty]; exact (M₂.restrict _).empty_indep⟩
    have hsol0 : IsEpsSolution PM₁ PM₂ padXs.toFinset wPad (Wpos : ℚ)
        (fun _ ↦ (Wpos : ℚ) / 2) (fun _ ↦ (Wpos : ℚ) / 2) B₀ := by
      rw [isEpsSolution_iff, isEpsPartialSolution_iff, isEpsSplitting_iff,
        isMaxWeightBasis_iff, isMaxWeightBasis_iff]
      refine ⟨fun z hz ↦ ?_, ⟨hB₀_base₁, fun R hR ↦ ?_⟩, ⟨hB₀_base₂, fun R hR ↦ ?_⟩⟩
      · rw [hpadXs_fin] at hz
        cases z with
        | inl a =>
          have haVpos : a ∈ Vpos := by
            rcases Finset.mem_union.mp hz with h1 | h2
            · obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp h1; exact (Sum.inl.inj heq) ▸ hb
            · obtain ⟨j, -, heq⟩ := Finset.mem_image.mp h2; cases heq
          have hlo : (0 : ℚ) < (w a : ℚ) := by exact_mod_cast hVpos_pos a haVpos
          have hhi : (w a : ℚ) ≤ (Wpos : ℚ) := by exact_mod_cast hWpos_ge a haVpos
          simp only [wPad, padWeight]; constructor <;> linarith
        | inr j =>
          have hnn : (0 : ℚ) ≤ (Wpos : ℚ) := Nat.cast_nonneg _
          simp only [wPad, padWeight]; constructor <;> linarith
      · have hcard := isBase_card_eq hR hB₀_base₁
        simp only [Finset.sum_const, nsmul_eq_mul, hcard, le_refl]
      · have hcard := isBase_card_eq hR hB₀_base₂
        simp only [Finset.sum_const, nsmul_eq_mul, hcard, le_refl]
    obtain ⟨hpad_eval, hpad_cnt⟩ :=
      liftM_eval_and_count (padQueryHandler Vpos r) oracle (padQueryHandler_count Vpos r oracle)
        (scaleLoop padXs wPad T (fun _ ↦ (Wpos : ℚ) / 2) (fun _ ↦ (Wpos : ℚ) / 2) B₀ (Wpos : ℚ))
    obtain ⟨hPM₁_o, hPM₂_o⟩ := implementsMatroid_pad hM₁ hM₂ Vpos r
    have hWpos_q : (0 : ℚ) < (Wpos : ℚ) := by exact_mod_cast hWpos1
    obtain ⟨hsol_end, hcard_end, hq_scale⟩ :=
      scaleLoop_spec hPM₁_o hPM₂_o hPM₁_E hPM₂_E T
        (fun _ ↦ (Wpos : ℚ) / 2) (fun _ ↦ (Wpos : ℚ) / 2) B₀ (Wpos : ℚ) hWpos_q hsol0
    set resS := (scaleLoop padXs wPad T (fun _ ↦ (Wpos : ℚ) / 2)
      (fun _ ↦ (Wpos : ℚ) / 2) B₀ (Wpos : ℚ)).eval
      (fun op ↦ (padQueryHandler Vpos r op).eval oracle)
    set B := resS.2.2
    have hB_card : B.card = r := hcard_end.trans hB₀_card
    have hsol_end' := isEpsPartialSolution_iff.mp (isEpsSolution_iff.mp hsol_end)
    obtain ⟨-, hB_ind₁⟩ := paddedMatroid_isBase_iff.mp hsol_end'.2.1.isBase
    obtain ⟨-, hB_ind₂⟩ := paddedMatroid_isBase_iff.mp hsol_end'.2.2.isBase
    obtain ⟨hB_M₁, hB_sub₁⟩ := Matroid.restrict_indep_iff.mp hB_ind₁
    obtain ⟨hB_M₂, -⟩ := Matroid.restrict_indep_iff.mp hB_ind₂
    have hmul_lt : (B.card : ℚ) * ((Wpos : ℚ) / (2 : ℚ) ^ T) < 1 := by
      rw [hB_card]
      have h2pos : (0 : ℚ) < (2 : ℚ) ^ T := by positivity
      have hlt_nat : r * Wpos < 2 ^ T := Nat.lt_pow_succ_log_self (by norm_num) (r * Wpos)
      have hlt_q : (r : ℚ) * (Wpos : ℚ) < (2 : ℚ) ^ T := by exact_mod_cast hlt_nat
      rw [mul_div_assoc', div_lt_one h2pos]
      exact hlt_q
    dsimp only [Vpos, posXs, r] at hpad_eval hpad_cnt
    simp only [FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
      FreeM.countQueries_pure, add_zero, hpad_eval, hpad_cnt]
    refine ⟨(Finset.coe_subset.mp hB_sub₁).trans hVpos_sub, ⟨hB_M₁, hB_M₂⟩, ?_, ?_⟩
    · -- Optimality of `padOrig B` over all common independent sets `J ⊆ xs.toFinset`.
      intro J hJV hJind
      set Jpos := J.filter (fun x ↦ 0 < w x)
      have hJpos_sub : Jpos ⊆ Vpos := fun x hx ↦ by
        obtain ⟨hxJ, hwx⟩ := Finset.mem_filter.mp hx
        exact List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨List.mem_dedup.mpr (List.mem_toFinset.mp (hJV hxJ)), decide_eq_true hwx⟩)
      have hJpos_ind :
          IsCommonIndep (M₁.restrict (Vpos : Set α)) (M₂.restrict (Vpos : Set α)) Jpos :=
        ⟨Matroid.restrict_indep_iff.mpr
          ⟨hJind.indep_left.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)),
           Finset.coe_subset.mpr hJpos_sub⟩,
         Matroid.restrict_indep_iff.mpr
          ⟨hJind.indep_right.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)),
           Finset.coe_subset.mpr hJpos_sub⟩⟩
      have hJpos_card_le : Jpos.card ≤ r := hS₀_max.2.2 Jpos hJpos_sub hJpos_ind
      obtain ⟨D, -, hDcard⟩ := Finset.exists_subset_card_eq
        (show r - Jpos.card ≤ (Finset.univ : Finset (Fin r)).card by rw [Finset.card_fin]; omega)
      set BJ : Finset (α ⊕ Fin r) := Jpos.image Sum.inl ∪ D.image Sum.inr
      have hBJ_disj : Disjoint (Jpos.image Sum.inl) (D.image Sum.inr) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨j, -, h⟩ := Finset.mem_image.mp h2; cases h
      have hBJ_card : BJ.card = r := by
        rw [Finset.card_union_of_disjoint hBJ_disj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective, hDcard]; omega
      have hBJ_orig : padOrig BJ = Jpos := by
        ext a; simp [BJ, mem_padOrig]
      have hBJ_base₁ : PM₁.IsBase (BJ : Set (α ⊕ Fin r)) :=
        paddedMatroid_isBase_iff.mpr ⟨hBJ_card, hBJ_orig ▸ hJpos_ind.indep_left⟩
      have hBJ_base₂ : PM₂.IsBase (BJ : Set (α ⊕ Fin r)) :=
        paddedMatroid_isBase_iff.mpr ⟨hBJ_card, hBJ_orig ▸ hJpos_ind.indep_right⟩
      have hopt_pad :=
        hsol_end.isMaxWeightCommonBasis_of_mul_lt_one hPM₁_E hmul_lt hBJ_base₁ hBJ_base₂
      rw [sum_padWeight_eq, sum_padWeight_eq, hBJ_orig] at hopt_pad
      have hJ_le_Jpos : ∑ x ∈ J, w x ≤ ∑ x ∈ Jpos, w x := by
        have hsplit := (Finset.sum_filter_add_sum_filter_not J (fun x ↦ 0 < w x) w).symm
        have hnonpos : ∑ x ∈ J.filter (fun x ↦ ¬ 0 < w x), w x ≤ 0 :=
          Finset.sum_nonpos fun x hx ↦ by
            have := (Finset.mem_filter.mp hx).2; omega
        dsimp only [Jpos]; linarith
      exact hJ_le_Jpos.trans hopt_pad
    · -- Total rank-query bound `≤ 816 * n * max 1 (r^{3/4}) * (log₂ n + 1) * (log₂(r W + 1) + 1)`.
      have hr_le_pos : r ≤ posXs.length := by
        rw [← List.toFinset_card_of_nodup hpos_nd]; exact Finset.card_le_card hS₀_max.1
      have hpad_len : padXs.length ≤ 2 * xs.length := by
        simp only [padXs, List.length_append, List.length_map, List.length_finRange]
        omega
      have hlog_pad : Nat.log 2 padXs.length + 1 ≤ 2 * (Nat.log 2 xs.length + 1) := by
        have h1 : Nat.log 2 padXs.length ≤ Nat.log 2 (2 * xs.length) :=
          Nat.log_mono_right hpad_len
        by_cases hxs0 : xs.length = 0
        · simp [hxs0] at h1 ⊢; omega
        · have h2 : Nat.log 2 (2 * xs.length) = Nat.log 2 xs.length + 1 := by
            rw [Nat.mul_comm, Nat.log_mul_base (by norm_num) hxs0]
          omega
      have hT_le : T ≤ Nat.log 2 (Jopt.card * W + 1) + 1 := by
        have hmul_le : r * Wpos ≤ Jopt.card * W + 1 :=
          le_trans (Nat.mul_le_mul hr_le_J hWpos_le_W) (Nat.le_succ _)
        exact Nat.add_le_add_right (Nat.log_mono_right hmul_le) 1
      have hk_mono : max 1 (Nat.sqrt (r * Nat.sqrt r)) ≤
          max 1 (Nat.sqrt (Jopt.card * Nat.sqrt Jopt.card)) :=
        max_le_max_left 1 (Nat.sqrt_le_sqrt (Nat.mul_le_mul hr_le_J (Nat.sqrt_le_sqrt hr_le_J)))
      have hq_sc_nat :
          (scaleLoop padXs wPad T (fun _ ↦ (Wpos : ℚ) / 2)
            (fun _ ↦ (Wpos : ℚ) / 2) B₀ (Wpos : ℚ)).countQueries
            (fun op ↦ (padQueryHandler Vpos r op).eval oracle) ≤
          784 * xs.length * max 1 (Nat.sqrt (Jopt.card * Nat.sqrt Jopt.card)) *
            (Nat.log 2 xs.length + 1) * (Nat.log 2 (Jopt.card * W + 1) + 1) := by
        rw [hB₀_card] at hq_scale
        calc (scaleLoop padXs wPad T (fun _ ↦ (Wpos : ℚ) / 2)
                (fun _ ↦ (Wpos : ℚ) / 2) B₀ (Wpos : ℚ)).countQueries
                (fun op ↦ (padQueryHandler Vpos r op).eval oracle)
            ≤ T * (196 * padXs.length * max 1 (Nat.sqrt (r * Nat.sqrt r)) *
                (Nat.log 2 padXs.length + 1)) := hq_scale
          _ ≤ (Nat.log 2 (Jopt.card * W + 1) + 1) *
              (196 * (2 * xs.length) * max 1 (Nat.sqrt (Jopt.card * Nat.sqrt Jopt.card)) *
                (2 * (Nat.log 2 xs.length + 1))) :=
              Nat.mul_le_mul hT_le (Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul_left 196 hpad_len) hk_mono) hlog_pad)
          _ = 784 * xs.length * max 1 (Nat.sqrt (Jopt.card * Nat.sqrt Jopt.card)) *
                (Nat.log 2 xs.length + 1) * (Nat.log 2 (Jopt.card * W + 1) + 1) := by ring
      have hq_unw_R : ((unweightedMatroidIntersectionProg posXs).countQueries
          (fun op ↦ (restrictQueryHandler Vpos op).eval oracle) : ℝ) ≤
          32 * (xs.length : ℝ) * max (1 : ℝ) ((Jopt.card : ℝ) ^ ((3 : ℝ) / 4)) *
            ((Nat.log 2 xs.length + 1 : ℕ) : ℝ) *
            ((Nat.log 2 (Jopt.card * W + 1) + 1 : ℕ) : ℝ) := by
        have h1 : (unweightedMatroidIntersectionProg posXs).countQueries
            (fun op ↦ (restrictQueryHandler Vpos op).eval oracle) ≤
            16 * xs.length * (Nat.sqrt Jopt.card + 1) * (Nat.log 2 xs.length + 1) :=
          le_trans hq_unw_le (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sqrt_le_sqrt hr_le_J) 1)))
        have h1R : ((unweightedMatroidIntersectionProg posXs).countQueries
            (fun op ↦ (restrictQueryHandler Vpos op).eval oracle) : ℝ) ≤
            16 * (xs.length : ℝ) * ((Nat.sqrt Jopt.card + 1 : ℕ) : ℝ) *
              ((Nat.log 2 xs.length + 1 : ℕ) : ℝ) := by exact_mod_cast h1
        have hsq := sqrt_add_one_le_two_rpow Jopt.card
        have hT1 : (1 : ℝ) ≤ ((Nat.log 2 (Jopt.card * W + 1) + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_pos _
        have hnn_l : (0 : ℝ) ≤ ((Nat.log 2 xs.length + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have h2 : 16 * (xs.length : ℝ) * ((Nat.sqrt Jopt.card + 1 : ℕ) : ℝ) ≤
            32 * (xs.length : ℝ) * max (1 : ℝ) ((Jopt.card : ℝ) ^ ((3 : ℝ) / 4)) := by
          have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 16 * (xs.length : ℝ) by positivity)
          linarith
        have h3 := mul_le_mul_of_nonneg_right h2 hnn_l
        have h4 : 32 * (xs.length : ℝ) * max (1 : ℝ) ((Jopt.card : ℝ) ^ ((3 : ℝ) / 4)) *
            ((Nat.log 2 xs.length + 1 : ℕ) : ℝ) * 1 ≤
            32 * (xs.length : ℝ) * max (1 : ℝ) ((Jopt.card : ℝ) ^ ((3 : ℝ) / 4)) *
            ((Nat.log 2 xs.length + 1 : ℕ) : ℝ) *
            ((Nat.log 2 (Jopt.card * W + 1) + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hT1 (by positivity)
        linarith
      have hq_sc_R : (((scaleLoop padXs wPad T (fun _ ↦ (Wpos : ℚ) / 2)
            (fun _ ↦ (Wpos : ℚ) / 2) B₀ (Wpos : ℚ)).countQueries
            (fun op ↦ (padQueryHandler Vpos r op).eval oracle)) : ℝ) ≤
          784 * (xs.length : ℝ) * max (1 : ℝ) ((Jopt.card : ℝ) ^ ((3 : ℝ) / 4)) *
            ((Nat.log 2 xs.length + 1 : ℕ) : ℝ) *
            ((Nat.log 2 (Jopt.card * W + 1) + 1 : ℕ) : ℝ) := by
        have hscR : (((scaleLoop padXs wPad T (fun _ ↦ (Wpos : ℚ) / 2)
              (fun _ ↦ (Wpos : ℚ) / 2) B₀ (Wpos : ℚ)).countQueries
              (fun op ↦ (padQueryHandler Vpos r op).eval oracle)) : ℝ) ≤
            784 * (xs.length : ℝ) *
              ((max 1 (Nat.sqrt (Jopt.card * Nat.sqrt Jopt.card)) : ℕ) : ℝ) *
              ((Nat.log 2 xs.length + 1 : ℕ) : ℝ) *
              ((Nat.log 2 (Jopt.card * W + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hq_sc_nat
        have hkR := k_real_le_rpow Jopt.card
        have hmul1 : 784 * (xs.length : ℝ) *
            ((max 1 (Nat.sqrt (Jopt.card * Nat.sqrt Jopt.card)) : ℕ) : ℝ) ≤
            784 * (xs.length : ℝ) * max (1 : ℝ) ((Jopt.card : ℝ) ^ ((3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hkR (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_right hmul1
          (show (0 : ℝ) ≤ ((Nat.log 2 xs.length + 1 : ℕ) : ℝ) by positivity)
        have hmul3 := mul_le_mul_of_nonneg_right hmul2
          (show (0 : ℝ) ≤ ((Nat.log 2 (Jopt.card * W + 1) + 1 : ℕ) : ℝ) by positivity)
        linarith
      rw [Nat.cast_add]
      linarith

/-- **Theorem 1.1 (`thm:result`, `main.tex:208`)**: weighted matroid intersection on two matroids
over an `n`-element ground set with integer weights bounded by `W` and maximum common independent
set size `r` can be solved in `O(n r^{3/4} log n log(r W))` rank-oracle queries. -/
theorem thm_result
    {M₁ M₂ : Matroid α} {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    {xs : List α} (w : α → ℤ) :
    ∃ r : ℕ, (∃ J : Finset α, IsMaxCommonIndep M₁ M₂ xs.toFinset J ∧ J.card = r) ∧
      ∃ prog : FreeM (RankPairQuery α) (Finset α),
        let S := prog.eval oracle
        let W := xs.toFinset.sup (fun x ↦ (w x).natAbs)
        S ⊆ xs.toFinset ∧
        IsCommonIndep M₁ M₂ S ∧
        (∀ J : Finset α, J ⊆ xs.toFinset → IsCommonIndep M₁ M₂ J →
          ∑ x ∈ J, w x ≤ ∑ x ∈ S, w x) ∧
        (prog.countQueries oracle : ℝ) ≤
          816 * (xs.length : ℝ) * max (1 : ℝ) ((r : ℝ) ^ ((3 : ℝ) / 4)) *
            ((Nat.log 2 xs.length + 1 : ℕ) : ℝ) *
            ((Nat.log 2 (r * W + 1) + 1 : ℕ) : ℝ) := by
  obtain ⟨Jopt, -, -, hJmax, -⟩ := exists_commonIndep_card_eq_eRk_add_eRk M₁ M₂ xs.toFinset
  exact ⟨Jopt.card, ⟨Jopt, hJmax, rfl⟩, weightedMatroidIntersectionProg xs w,
    thm_weighted_matroid_intersection hM₁ hM₂ w hJmax⟩

end WeightedMatroidIntersection

/-! ### Joint Non-Vacuity Witness on a Concrete Rank-2 Two-Matroid Instance -/

section NonVacuityWitness

/-- Partition matroid on `Fin 4` with parts `{a, b}` and `{c, d}` (at most one element per part). -/
private def part2Indep (p₁ p₂ : Finset (Fin 4)) (I : Set (Fin 4)) : Prop :=
  ∀ S : Finset (Fin 4), (S : Set (Fin 4)) = I → (S ∩ p₁).card ≤ 1 ∧ (S ∩ p₂).card ≤ 1

private lemma part2Indep_iff_finset {p₁ p₂ : Finset (Fin 4)} {S : Finset (Fin 4)} :
    part2Indep p₁ p₂ (S : Set (Fin 4)) ↔ (S ∩ p₁).card ≤ 1 ∧ (S ∩ p₂).card ≤ 1 :=
  ⟨fun h ↦ h S rfl, fun h _ hT ↦ Finset.coe_inj.mp hT ▸ h⟩

private def mkPart2Matroid (p₁ p₂ : Finset (Fin 4)) (hdisj : Disjoint p₁ p₂)
    (hun : p₁ ∪ p₂ = Finset.univ) (hp₁ : p₁.Nonempty) (hp₂ : p₂.Nonempty) : Matroid (Fin 4) :=
  (IndepMatroid.ofFinitary
    (E := Set.univ)
    (Indep := part2Indep p₁ p₂)
    (indep_empty := fun S hS ↦ by
      have : S = ∅ := Finset.coe_eq_empty.mp hS; simp [this])
    (indep_subset := fun I J hJ hIJ S hS ↦ by
      have hJf : J.Finite := Set.toFinite J
      have hJ' := hJ hJf.toFinset (Set.Finite.coe_toFinset hJf)
      have hsub : S ⊆ hJf.toFinset := Finset.coe_subset.mp
        (by rw [hS, Set.Finite.coe_toFinset]; exact hIJ)
      exact ⟨le_trans (Finset.card_le_card (Finset.inter_subset_inter_right hsub)) hJ'.1,
             le_trans (Finset.card_le_card (Finset.inter_subset_inter_right hsub)) hJ'.2⟩)
    (indep_aug := fun I B hI hInot hBmax ↦ by
      classical
      set If := (Set.toFinite I).toFinset
      set Bf := (Set.toFinite B).toFinset
      have hIc : (If : Set (Fin 4)) = I := Set.Finite.coe_toFinset _
      have hBc : (Bf : Set (Fin 4)) = B := Set.Finite.coe_toFinset _
      have hI' := part2Indep_iff_finset.mp (hIc ▸ hI)
      have hB' := part2Indep_iff_finset.mp (hBc ▸ hBmax.1)
      have hcard_eq : ∀ S : Finset (Fin 4), S.card = (S ∩ p₁).card + (S ∩ p₂).card := fun S ↦ by
        rw [← Finset.card_union_of_disjoint (hdisj.mono Finset.inter_subset_right
          Finset.inter_subset_right), ← Finset.inter_union_distrib_left, hun, Finset.inter_univ]
      have hB1 : (Bf ∩ p₁).card = 1 := by
        by_contra hne; have h0 : (Bf ∩ p₁).card = 0 := by omega
        obtain ⟨x, hx⟩ := hp₁
        have hxB : x ∉ Bf := fun h ↦ by
          have := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨h, hx⟩⟩; omega
        have hins : part2Indep p₁ p₂ ((insert x Bf : Finset (Fin 4)) : Set (Fin 4)) := by
          rw [part2Indep_iff_finset]
          have hxp₂ : x ∉ p₂ := Finset.disjoint_left.mp hdisj hx
          have hi1 : (insert x Bf ∩ p₁).card ≤ 1 := by
            rw [Finset.insert_inter_of_mem hx, Finset.card_insert_of_notMem
              (fun h ↦ hxB (Finset.mem_inter.mp h).1), h0]
          have hi2 : (insert x Bf ∩ p₂).card ≤ 1 := by
            rw [Finset.insert_inter_of_notMem hxp₂]; exact hB'.2
          exact ⟨hi1, hi2⟩
        have hsub := hBmax.2 hins (hBc ▸ Finset.coe_subset.mpr (Finset.subset_insert x Bf))
        exact hxB (Finset.mem_coe.mp
          (hBc ▸ hsub (Finset.mem_coe.mpr (Finset.mem_insert_self x Bf))))
      have hB2 : (Bf ∩ p₂).card = 1 := by
        by_contra hne; have h0 : (Bf ∩ p₂).card = 0 := by omega
        obtain ⟨x, hx⟩ := hp₂
        have hxB : x ∉ Bf := fun h ↦ by
          have := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨h, hx⟩⟩; omega
        have hins : part2Indep p₁ p₂ ((insert x Bf : Finset (Fin 4)) : Set (Fin 4)) := by
          rw [part2Indep_iff_finset]
          have hxp₁ : x ∉ p₁ := Finset.disjoint_right.mp hdisj hx
          have hi1 : (insert x Bf ∩ p₁).card ≤ 1 := by
            rw [Finset.insert_inter_of_notMem hxp₁]; exact hB'.1
          have hi2 : (insert x Bf ∩ p₂).card ≤ 1 := by
            rw [Finset.insert_inter_of_mem hx, Finset.card_insert_of_notMem
              (fun h ↦ hxB (Finset.mem_inter.mp h).1), h0]
          exact ⟨hi1, hi2⟩
        have hsub := hBmax.2 hins (hBc ▸ Finset.coe_subset.mpr (Finset.subset_insert x Bf))
        exact hxB (Finset.mem_coe.mp
          (hBc ▸ hsub (Finset.mem_coe.mpr (Finset.mem_insert_self x Bf))))
      have hIlt : (If ∩ p₁).card = 0 ∨ (If ∩ p₂).card = 0 := by
        by_contra hboth; push Not at hboth
        apply hInot; refine ⟨hI, fun K hK hIK ↦ ?_⟩
        set Kf := (Set.toFinite K).toFinset
        have hKc : (Kf : Set (Fin 4)) = K := Set.Finite.coe_toFinset _
        have hK' := part2Indep_iff_finset.mp (hKc ▸ hK)
        have hsub : If ⊆ Kf := Finset.coe_subset.mp (by rw [hIc, hKc]; exact hIK)
        have hle : Kf.card ≤ If.card := by rw [hcard_eq Kf, hcard_eq If]; omega
        rw [← hIc, ← hKc, Finset.coe_subset]
        exact (Finset.eq_of_subset_of_card_le hsub hle).symm.subset
      rcases hIlt with hI1 | hI2
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Bf ∩ p₁).card)
        have hxB : x ∈ B := hBc ▸ Finset.mem_coe.mpr (Finset.mem_inter.mp hx).1
        have hxp₁ : x ∈ p₁ := (Finset.mem_inter.mp hx).2
        have hxI : x ∉ I := fun h ↦ by
          have := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr
            ⟨Finset.mem_coe.mp (hIc.symm ▸ h), hxp₁⟩⟩; omega
        refine ⟨x, ⟨hxB, hxI⟩, ?_⟩
        have heq : insert x I = ((insert x If : Finset (Fin 4)) : Set (Fin 4)) := by
          rw [Finset.coe_insert, hIc]
        rw [heq, part2Indep_iff_finset]
        have hxp₂ : x ∉ p₂ := Finset.disjoint_left.mp hdisj hxp₁
        refine ⟨?_, by rw [Finset.insert_inter_of_notMem hxp₂]; exact hI'.2⟩
        rw [Finset.insert_inter_of_mem hxp₁, Finset.card_insert_of_notMem
          (fun h ↦ hxI (hIc ▸ Finset.mem_coe.mpr (Finset.mem_inter.mp h).1)), hI1]
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Bf ∩ p₂).card)
        have hxB : x ∈ B := hBc ▸ Finset.mem_coe.mpr (Finset.mem_inter.mp hx).1
        have hxp₂ : x ∈ p₂ := (Finset.mem_inter.mp hx).2
        have hxI : x ∉ I := fun h ↦ by
          have := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr
            ⟨Finset.mem_coe.mp (hIc.symm ▸ h), hxp₂⟩⟩; omega
        refine ⟨x, ⟨hxB, hxI⟩, ?_⟩
        have heq : insert x I = ((insert x If : Finset (Fin 4)) : Set (Fin 4)) := by
          rw [Finset.coe_insert, hIc]
        rw [heq, part2Indep_iff_finset]
        have hxp₁ : x ∉ p₁ := Finset.disjoint_right.mp hdisj hxp₂
        refine ⟨by rw [Finset.insert_inter_of_notMem hxp₁]; exact hI'.1, ?_⟩
        rw [Finset.insert_inter_of_mem hxp₂, Finset.card_insert_of_notMem
          (fun h ↦ hxI (hIc ▸ Finset.mem_coe.mpr (Finset.mem_inter.mp h).1)), hI2])
    (indep_compact := fun S hfin ↦ hfin S Set.Subset.rfl (Set.toFinite S))
    (subset_ground := fun _ _ ↦ Set.subset_univ _)).matroid

/-- **Joint Non-Vacuity Witness** for `thm_weighted_matroid_intersection` and `thm_result` on a
non-degenerate 4-element, rank-2 two-matroid instance:
- `M₁` is the partition matroid on `{0, 1} ⊔ {2, 3}`,
- `M₂` is the partition matroid on `{0, 2} ⊔ {1, 3}`,
- weights `w = ![5, 3, 2, 7]`.

The two matroids are distinct (`M₁ ≠ M₂`), have maximum common independent set size `r = 2`,
and `weightedMatroidIntersectionProg` returns the unique optimal common independent set `{0, 3}`
of weight `12` (strictly beating the alternative common basis `{1, 2}` of weight `5`). -/
theorem weighted_matroid_intersection_nonvacuity :
    ∃ (M₁ M₂ : Matroid (Fin 4)) (oracle : {ι : Type} → RankPairQuery (Fin 4) ι → ι)
      (w : Fin 4 → ℤ),
      M₁ ≠ M₂ ∧
      RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁ ∧
      RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂ ∧
      M₁.E = (([0, 1, 2, 3] : List (Fin 4)).toFinset : Set (Fin 4)) ∧
      M₂.E = (([0, 1, 2, 3] : List (Fin 4)).toFinset : Set (Fin 4)) ∧
      (weightedMatroidIntersectionProg [0, 1, 2, 3] w).eval oracle = {0, 3} ∧
      ∑ x ∈ ({0, 3} : Finset (Fin 4)), w x = 12 := by
  let p₁ : Finset (Fin 4) := {0, 1}
  let p₂ : Finset (Fin 4) := {2, 3}
  let q₁ : Finset (Fin 4) := {0, 2}
  let q₂ : Finset (Fin 4) := {1, 3}
  let M₁ := mkPart2Matroid p₁ p₂ (by decide) (by decide) (by decide) (by decide)
  let M₂ := mkPart2Matroid q₁ q₂ (by decide) (by decide) (by decide) (by decide)
  let oracle : {ι : Type} → RankPairQuery (Fin 4) ι → ι := fun {_} q ↦
    match q with
    | .inl (.rank S) => (M₁.eRk (S : Set (Fin 4))).toNat
    | .inr (.rank S) => (M₂.eRk (S : Set (Fin 4))).toNat
  let w : Fin 4 → ℤ := fun i ↦ match i with | 0 => 5 | 1 => 3 | 2 => 2 | 3 => 7
  have hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁ := fun _ ↦ rfl
  have hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂ := fun _ ↦ rfl
  have hE₁ : M₁.E = (([0, 1, 2, 3] : List (Fin 4)).toFinset : Set (Fin 4)) := by
    ext x; change x ∈ (Set.univ : Set (Fin 4)) ↔ _
    simp only [Set.mem_univ, true_iff, Finset.mem_coe, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false]
    fin_cases x <;> decide
  have hE₂ : M₂.E = (([0, 1, 2, 3] : List (Fin 4)).toFinset : Set (Fin 4)) := by
    ext x; change x ∈ (Set.univ : Set (Fin 4)) ↔ _
    simp only [Set.mem_univ, true_iff, Finset.mem_coe, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false]
    fin_cases x <;> decide
  have hne : M₁ ≠ M₂ := by
    intro heq
    have h1 : M₁.Indep (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) :=
      part2Indep_iff_finset.mpr (by decide)
    have h2 : ¬ M₂.Indep (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      rw [show M₂.Indep (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) ↔ _ from part2Indep_iff_finset]
      decide
    exact h2 (heq ▸ h1)
  have h03_ind : IsCommonIndep M₁ M₂ ({0, 3} : Finset (Fin 4)) :=
    ⟨part2Indep_iff_finset.mpr (by decide), part2Indep_iff_finset.mpr (by decide)⟩
  have hJmax : IsMaxCommonIndep M₁ M₂ ([0, 1, 2, 3] : List (Fin 4)).toFinset {0, 3} := by
    refine ⟨by decide, h03_ind, fun J _ hJ ↦ ?_⟩
    have hJ1 := part2Indep_iff_finset.mp hJ.indep_left
    have hcard : J.card = (J ∩ p₁).card + (J ∩ p₂).card := by
      rw [← Finset.card_union_of_disjoint ((show Disjoint p₁ p₂ by decide).mono
        Finset.inter_subset_right Finset.inter_subset_right),
        ← Finset.inter_union_distrib_left, show p₁ ∪ p₂ = Finset.univ by decide, Finset.inter_univ]
    have h03c : ({0, 3} : Finset (Fin 4)).card = 2 := by decide
    omega
  obtain ⟨-, hSind, hSopt, -⟩ :=
    thm_weighted_matroid_intersection hM₁ hM₂ w hJmax
  set S := (weightedMatroidIntersectionProg [0, 1, 2, 3] w).eval oracle
  have hge12 : 12 ≤ ∑ x ∈ S, w x := by
    have h := hSopt {0, 3} (by decide) h03_ind
    have h12 : ∑ x ∈ ({0, 3} : Finset (Fin 4)), w x = 12 := by decide
    omega
  have hSeq : S = {0, 3} := by
    have h1 := part2Indep_iff_finset.mp hSind.indep_left
    have h2 := part2Indep_iff_finset.mp hSind.indep_right
    have hall : ∀ T : Finset (Fin 4),
        ((T ∩ {0, 1}).card ≤ 1 ∧ (T ∩ {2, 3}).card ≤ 1) →
        ((T ∩ {0, 2}).card ≤ 1 ∧ (T ∩ {1, 3}).card ≤ 1) →
        12 ≤ ∑ x ∈ T, w x → T = {0, 3} := by decide
    exact hall S h1 h2 hge12
  exact ⟨M₁, M₂, oracle, w, hne, hM₁, hM₂, hE₁, hE₂, hSeq, by decide⟩

end NonVacuityWitness

end Papers.arxiv_2212_00508
