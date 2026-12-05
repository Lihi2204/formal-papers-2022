module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ta-Wei Tu, "Subquadratic Weighted Matroid
   Intersection Under Rank Oracles", arXiv:2212.00508, https://arxiv.org/abs/2212.00508.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00508.RankOracles
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.Matroid.BasisExchange

/-!
# Weight Adjustment and Large-Intersection Bound

This module formalizes Section 3.1 (`lemma:weight_adjustment`, `main.tex:426-478`) and Appendix A.1
(`lemma:large_intersection`, `main.tex:879-933`) of Ta-Wei Tu, *Subquadratic Weighted Matroid
Intersection Under Rank Oracles* (`arXiv:2212.00508`), following Shigeno and Iwata [1995].

## Main definitions

* `WeightAdjState`: mutable state `(w₁, w₂, S₁, S₂, p)` of the weight-adjustment loop.
* `weightAdjStep`, `weightAdjLoop`, `weightAdjustmentProg`: executable rank-oracle query program
  implementing the weight-adjustment procedure of `main.tex:443-467`.

## Main results

* `lemma_large_intersection` (`lemma:large_intersection`, `main.tex:879`): proves the sharp
  potential bound `∑ x ∈ S₁ \ S₂, p x ≤ 3 * r`, hence `|S₁ \ S₂| ≤ 3 * r / k` and
  `|S₁ ∩ S₂| ≥ r - 3 * r / k`.
* `lemma_weight_adjustment` (`lemma:weight_adjustment`, `main.tex:426`): given a `2ε`-solution
  `(w^{2ε}, S')` and `1 ≤ k`, produces an `ε`-partial-solution `(w^ε, S)` with
  `|S₁ ∩ S₂| ≥ r - 3 * r / k` in `≤ 2 * n + 2 * n * k * (Nat.log 2 n + 1)` rank queries.
* `lemma_large_intersection_two_r_counterexample`: concrete 3-element matroid pair (`r = 1, k = 3`)
  on which the verbatim procedure of `main.tex:443-467` terminates with `p(S₁ \ S₂) = 3 = 3r > 2r`
  and `|S₁ \ S₂| = 1 > 2r / k`, showing the intermediate `2r` constant at `main.tex:920` is false
  and `3r` is tight.
-/

public section

open Cslib Cslib.Query

namespace Papers.arxiv_2212_00508

/-! ### Weight-adjustment state and query program (`main.tex:443-467`) -/

section WeightAdjProgram

variable {α β : Type} [DecidableEq α]

/-- State of the weight-adjustment procedure (`main.tex:443-467`): current splitting `(w₁, w₂)`,
current maximum-weight bases `(S₁, S₂)`, and per-element `w₂`-increment counts `p`. -/
structure WeightAdjState (α β : Type) where
  /-- Current first-matroid weight function `w^ε_1`. -/
  w₁ : α → β
  /-- Current second-matroid weight function `w^ε_2`. -/
  w₂ : α → β
  /-- Current `w₁`-maximum basis of `M₁`. -/
  S₁ : Finset α
  /-- Current `w₂`-maximum basis of `M₂`. -/
  S₂ : Finset α
  /-- Number of `w₂`-increments applied to each element. -/
  p : α → ℕ

/-- One step of the weight-adjustment loop (`main.tex:449-467`). Returns `(st', true)` if an
element `x ∈ S₁ \ S₂` with `p x < k` was adjusted, or `(st, false)` (using `0` rank queries) if no
such element exists. -/
def weightAdjStep [AddCommGroup β] [LinearOrder β]
    (xs : List α) (w : α → β) (ε : β) (k : ℕ) (st : WeightAdjState α β) :
    FreeM (RankPairQuery α) (WeightAdjState α β × Bool) :=
  match xs.find? (fun x ↦ decide (x ∈ st.S₁ ∧ x ∉ st.S₂ ∧ st.p x < k)) with
  | none => pure (st, false)
  | some x =>
    if st.w₁ x + st.w₂ x = w x + ε then do
      let w₁' := Function.update st.w₁ x (st.w₁ x - ε)
      let cand := xs.filter (fun z ↦ decide (z ∉ st.S₁))
      let y? ← RankPairQuery.liftLeft
        (findExchangeOut st.S₁ cand x (fun z ↦ OrderDual.toDual (w₁' z)))
      let S₁' := match y? with
        | some y => if w₁' x < w₁' y then insert y (st.S₁.erase x) else st.S₁
        | none => st.S₁
      pure ({ st with w₁ := w₁', S₁ := S₁' }, true)
    else do
      let p' := Function.update st.p x (st.p x + 1)
      let w₂' := Function.update st.w₂ x (st.w₂ x + ε)
      let cand := xs.filter (fun z ↦ decide (z ∈ st.S₂))
      let y? ← RankPairQuery.liftRight (findExchangeIn st.S₂ cand x w₂')
      let S₂' := match y? with
        | some y => if w₂' y < w₂' x then insert x (st.S₂.erase y) else st.S₂
        | none => st.S₂
      pure ({ st with w₂ := w₂', S₂ := S₂', p := p' }, true)

/-- Bounded-fuel driver for `weightAdjStep`. -/
def weightAdjLoop [AddCommGroup β] [LinearOrder β]
    (xs : List α) (w : α → β) (ε : β) (k : ℕ) :
    ℕ → WeightAdjState α β → FreeM (RankPairQuery α) (WeightAdjState α β)
  | 0, st => pure st
  | fuel + 1, st => do
    let res ← weightAdjStep xs w ε k st
    if res.2 then weightAdjLoop xs w ε k fuel res.1 else pure res.1

/-- Complete weight-adjustment procedure of Lemma 3.2 (`lemma:weight_adjustment`,
`main.tex:443-467`). Initializes `w^ε = (w^{2ε}_1, w - w^{2ε}_1 + ε)`, computes initial greedy
bases `S₁, S₂`, and runs `weightAdjLoop` with fuel `2 * xs.length * k + 1`. -/
def weightAdjustmentProg [AddCommGroup β] [LinearOrder β]
    (xs : List α) (w w0₁ : α → β) (ε : β) (k : ℕ) :
    FreeM (RankPairQuery α) (WeightAdjState α β) := do
  let w₁₀ := w0₁
  let w₂₀ := fun x ↦ w x - w0₁ x + ε
  let S₁₀ ← RankPairQuery.liftLeft (rankGreedyMaxBasis w₁₀ xs)
  let S₂₀ ← RankPairQuery.liftRight (rankGreedyMaxBasis w₂₀ xs)
  weightAdjLoop xs w ε k (2 * xs.length * k + 1) ⟨w₁₀, w₂₀, S₁₀, S₂₀, fun _ ↦ 0⟩

end WeightAdjProgram

/-! ### Single-coordinate weight-update maximality preservation -/

section MaximalityPreservation

variable {α β : Type*} [DecidableEq α]
variable [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]

omit [LinearOrder β] [IsOrderedAddMonoid β] in
private theorem sum_update_of_mem {S : Finset α} {f : α → β} {x : α} {v : β} (hx : x ∈ S) :
    ∑ z ∈ S, Function.update f x v z = ∑ z ∈ S, f z - f x + v := by
  rw [← Finset.add_sum_erase _ _ hx, Function.update_self]
  have hrest : ∑ z ∈ S.erase x, Function.update f x v z = ∑ z ∈ S.erase x, f z :=
    Finset.sum_congr rfl fun z hz ↦ Function.update_of_ne (Finset.ne_of_mem_erase hz) v f
  rw [hrest, ← Finset.add_sum_erase _ _ hx]
  abel

omit [LinearOrder β] [IsOrderedAddMonoid β] in
private theorem sum_update_of_notMem {S : Finset α} {f : α → β} {x : α} {v : β} (hx : x ∉ S) :
    ∑ z ∈ S, Function.update f x v z = ∑ z ∈ S, f z :=
  Finset.sum_congr rfl fun z hz ↦ Function.update_of_ne (fun h ↦ hx (by rwa [← h])) v f

omit [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β] in
private theorem coe_insert_erase_set {S : Finset α} {x y : α} :
    ((insert y (S.erase x) : Finset α) : Set α) = insert y ((S : Set α) \ {x}) := by
  simp [Finset.coe_insert, Finset.coe_erase]

/-- Decreasing `w₁` at a single `x ∈ S₁` by `ε` and performing the best swap out of `x` (if
strictly improving) preserves `IsMaxWeightBasis` for `M₁`. -/
private theorem isMaxWeightBasis_after_dec {M₁ : Matroid α} {S₁ : Finset α} {w₁ : α → β}
    {x : α} (ε : β) (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hx : x ∈ S₁)
    {y? : Option α}
    (hy : match y? with
      | some y =>
          y ∉ S₁ ∧ M₁.Indep ((insert y (S₁.erase x) : Finset α) : Set α) ∧
            ∀ y' ∈ M₁.E, y' ∉ S₁ → M₁.Indep ((insert y' (S₁.erase x) : Finset α) : Set α) →
              w₁ y' ≤ w₁ y
      | none =>
          ∀ y' ∈ M₁.E, y' ∉ S₁ → ¬ M₁.Indep ((insert y' (S₁.erase x) : Finset α) : Set α)) :
    IsMaxWeightBasis M₁ (Function.update w₁ x (w₁ x - ε))
      (Option.elim y? S₁ fun y ↦
        if Function.update w₁ x (w₁ x - ε) x < Function.update w₁ x (w₁ x - ε) y
        then insert y (S₁.erase x) else S₁) := by
  have hS₁base : M₁.IsBase (S₁ : Set α) := hS₁.isBase
  set w₁' := Function.update w₁ x (w₁ x - ε)
  cases y? with
  | none =>
    dsimp only [Option.elim]
    refine isMaxWeightBasis_iff.mpr ⟨hS₁base, fun R hR ↦ ?_⟩
    by_cases hxR : x ∈ R
    · rw [sum_update_of_mem hxR, sum_update_of_mem hx]
      have hle := hS₁.sum_le hR
      calc ∑ z ∈ R, w₁ z - w₁ x + (w₁ x - ε) = ∑ z ∈ R, w₁ z - ε := by abel
        _ ≤ ∑ z ∈ S₁, w₁ z - ε := sub_le_sub_right hle ε
        _ = ∑ z ∈ S₁, w₁ z - w₁ x + (w₁ x - ε) := by abel
    · exfalso
      have hx_sd : x ∈ (S₁ : Set α) \ (R : Set α) := ⟨Finset.mem_coe.mpr hx, by simpa using hxR⟩
      obtain ⟨v, hv_sd, hv_base₁, _⟩ := hS₁base.symmetric_exchange hR hx_sd
      have hvR : v ∈ R := Finset.mem_coe.mp hv_sd.1
      have hvS₁ : v ∉ S₁ := by simpa using hv_sd.2
      have hvE : v ∈ M₁.E := hR.subset_ground (Finset.mem_coe.mpr hvR)
      have hv_ind : M₁.Indep ((insert v (S₁.erase x) : Finset α) : Set α) := by
        rw [coe_insert_erase_set]; exact hv_base₁.indep
      exact hy v hvE hvS₁ hv_ind
  | some y =>
    dsimp only [Option.elim]
    obtain ⟨hyS₁, hy_ind, hy_max⟩ := hy
    have hyx : y ≠ x := fun h ↦ hyS₁ (h ▸ hx)
    have hw₁'_y : w₁' y = w₁ y := Function.update_of_ne hyx _ _
    have hw₁'_x : w₁' x = w₁ x - ε := Function.update_self _ _ _
    by_cases hlt : w₁' x < w₁' y
    · simp only [hlt, ↓reduceIte]
      have hS₁'base : M₁.IsBase ((insert y (S₁.erase x) : Finset α) : Set α) := by
        rw [coe_insert_erase_set]
        exact hS₁base.exchange_isBase_of_indep hyS₁ (by rw [← coe_insert_erase_set]; exact hy_ind)
      have hx_not_S₁' : x ∉ insert y (S₁.erase x) := by
        simp [Finset.mem_insert, Finset.mem_erase, hyx.symm]
      have hsum_S₁' : ∑ z ∈ insert y (S₁.erase x), w₁' z = ∑ z ∈ S₁, w₁ z - w₁ x + w₁ y := by
        rw [sum_update_of_notMem hx_not_S₁',
          Finset.sum_insert (fun h ↦ hyS₁ (Finset.mem_of_mem_erase h)),
          ← Finset.add_sum_erase _ _ hx]
        abel
      refine isMaxWeightBasis_iff.mpr ⟨hS₁'base, fun R hR ↦ ?_⟩
      rw [hsum_S₁']
      by_cases hxR : x ∈ R
      · rw [sum_update_of_mem hxR]
        have hle := hS₁.sum_le hR
        have h1 : w₁ x - ε ≤ w₁ y := by rw [← hw₁'_x, ← hw₁'_y]; exact hlt.le
        calc ∑ z ∈ R, w₁ z - w₁ x + (w₁ x - ε)
            = ∑ z ∈ R, w₁ z - ε := by abel
          _ ≤ ∑ z ∈ S₁, w₁ z - ε := sub_le_sub_right hle ε
          _ = ∑ z ∈ S₁, w₁ z - w₁ x + (w₁ x - ε) := by abel
          _ ≤ ∑ z ∈ S₁, w₁ z - w₁ x + w₁ y := add_le_add_right h1 _
      · rw [sum_update_of_notMem hxR]
        have hx_sd : x ∈ (S₁ : Set α) \ (R : Set α) := ⟨Finset.mem_coe.mpr hx, by simpa using hxR⟩
        obtain ⟨v, hv_sd, hv_base₁, hv_baseR⟩ := hS₁base.symmetric_exchange hR hx_sd
        have hvR : v ∈ R := Finset.mem_coe.mp hv_sd.1
        have hvS₁ : v ∉ S₁ := by simpa using hv_sd.2
        have hvE : v ∈ M₁.E := hR.subset_ground (Finset.mem_coe.mpr hvR)
        have hv_ind : M₁.Indep ((insert v (S₁.erase x) : Finset α) : Set α) := by
          rw [coe_insert_erase_set]; exact hv_base₁.indep
        have hvy : w₁ v ≤ w₁ y := hy_max v hvE hvS₁ hv_ind
        have hR'base : M₁.IsBase ((insert x (R.erase v) : Finset α) : Set α) := by
          rw [coe_insert_erase_set]; exact hv_baseR
        have hR'le := hS₁.sum_le hR'base
        have hx_not_er : x ∉ R.erase v := fun h ↦ hxR (Finset.mem_of_mem_erase h)
        rw [Finset.sum_insert hx_not_er] at hR'le
        have hRsum : ∑ z ∈ R, w₁ z = w₁ v + ∑ z ∈ R.erase v, w₁ z :=
          (Finset.add_sum_erase R w₁ hvR).symm
        have hstep : ∑ z ∈ R, w₁ z ≤ ∑ z ∈ S₁, w₁ z - w₁ x + w₁ v := by
          have hsub := add_le_add_right hR'le (w₁ v - w₁ x)
          calc ∑ z ∈ R, w₁ z = (w₁ x + ∑ z ∈ R.erase v, w₁ z) + (w₁ v - w₁ x) := by
                rw [hRsum]; abel
            _ ≤ ∑ z ∈ S₁, w₁ z + (w₁ v - w₁ x) := by
                simpa [add_comm] using hsub
            _ = ∑ z ∈ S₁, w₁ z - w₁ x + w₁ v := by abel
        exact hstep.trans (add_le_add_right hvy _)
    · simp only [hlt, ↓reduceIte]
      have hge : w₁ y ≤ w₁ x - ε := by
        rw [← hw₁'_x, ← hw₁'_y]; exact le_of_not_gt hlt
      refine isMaxWeightBasis_iff.mpr ⟨hS₁base, fun R hR ↦ ?_⟩
      rw [sum_update_of_mem hx]
      by_cases hxR : x ∈ R
      · rw [sum_update_of_mem hxR]
        have hle := hS₁.sum_le hR
        calc ∑ z ∈ R, w₁ z - w₁ x + (w₁ x - ε) = ∑ z ∈ R, w₁ z - ε := by abel
          _ ≤ ∑ z ∈ S₁, w₁ z - ε := sub_le_sub_right hle ε
          _ = ∑ z ∈ S₁, w₁ z - w₁ x + (w₁ x - ε) := by abel
      · rw [sum_update_of_notMem hxR]
        have hx_sd : x ∈ (S₁ : Set α) \ (R : Set α) := ⟨Finset.mem_coe.mpr hx, by simpa using hxR⟩
        obtain ⟨v, hv_sd, hv_base₁, hv_baseR⟩ := hS₁base.symmetric_exchange hR hx_sd
        have hvR : v ∈ R := Finset.mem_coe.mp hv_sd.1
        have hvS₁ : v ∉ S₁ := by simpa using hv_sd.2
        have hvE : v ∈ M₁.E := hR.subset_ground (Finset.mem_coe.mpr hvR)
        have hv_ind : M₁.Indep ((insert v (S₁.erase x) : Finset α) : Set α) := by
          rw [coe_insert_erase_set]; exact hv_base₁.indep
        have hvle : w₁ v ≤ w₁ x - ε := (hy_max v hvE hvS₁ hv_ind).trans hge
        have hR'base : M₁.IsBase ((insert x (R.erase v) : Finset α) : Set α) := by
          rw [coe_insert_erase_set]; exact hv_baseR
        have hR'le := hS₁.sum_le hR'base
        have hx_not_er : x ∉ R.erase v := fun h ↦ hxR (Finset.mem_of_mem_erase h)
        rw [Finset.sum_insert hx_not_er] at hR'le
        have hRsum : ∑ z ∈ R, w₁ z = w₁ v + ∑ z ∈ R.erase v, w₁ z :=
          (Finset.add_sum_erase R w₁ hvR).symm
        have hstep : ∑ z ∈ R, w₁ z ≤ ∑ z ∈ S₁, w₁ z - w₁ x + w₁ v := by
          have hsub := add_le_add_right hR'le (w₁ v - w₁ x)
          calc ∑ z ∈ R, w₁ z = (w₁ x + ∑ z ∈ R.erase v, w₁ z) + (w₁ v - w₁ x) := by
                rw [hRsum]; abel
            _ ≤ ∑ z ∈ S₁, w₁ z + (w₁ v - w₁ x) := by
                simpa [add_comm] using hsub
            _ = ∑ z ∈ S₁, w₁ z - w₁ x + w₁ v := by abel
        exact hstep.trans (add_le_add_right hvle _)

/-- Increasing `w₂` at a single `x ∉ S₂` by `ε` and performing the best swap into `x` (if
strictly improving) preserves `IsMaxWeightBasis` for `M₂`. -/
private theorem isMaxWeightBasis_after_inc {M₂ : Matroid α} {S₂ : Finset α} {w₂ : α → β}
    {x : α} (ε : β) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂) (hx : x ∉ S₂)
    {y? : Option α}
    (hy : match y? with
      | some y =>
          y ∈ S₂ ∧ M₂.Indep ((insert x (S₂.erase y) : Finset α) : Set α) ∧
            ∀ y' ∈ S₂, M₂.Indep ((insert x (S₂.erase y') : Finset α) : Set α) → w₂ y ≤ w₂ y'
      | none =>
          ∀ y' ∈ S₂, ¬ M₂.Indep ((insert x (S₂.erase y') : Finset α) : Set α)) :
    IsMaxWeightBasis M₂ (Function.update w₂ x (w₂ x + ε))
      (Option.elim y? S₂ fun y ↦
        if Function.update w₂ x (w₂ x + ε) y < Function.update w₂ x (w₂ x + ε) x
        then insert x (S₂.erase y) else S₂) := by
  have hS₂base : M₂.IsBase (S₂ : Set α) := hS₂.isBase
  set w₂' := Function.update w₂ x (w₂ x + ε)
  cases y? with
  | none =>
    dsimp only [Option.elim]
    refine isMaxWeightBasis_iff.mpr ⟨hS₂base, fun R hR ↦ ?_⟩
    rw [sum_update_of_notMem hx]
    by_cases hxR : x ∈ R
    · exfalso
      have hx_sd : x ∈ (R : Set α) \ (S₂ : Set α) := ⟨Finset.mem_coe.mpr hxR, by simpa using hx⟩
      obtain ⟨v, hv_sd, _, hv_base₂⟩ := hR.symmetric_exchange hS₂base hx_sd
      have hvS₂ : v ∈ S₂ := Finset.mem_coe.mp hv_sd.1
      have hv_ind : M₂.Indep ((insert x (S₂.erase v) : Finset α) : Set α) := by
        rw [coe_insert_erase_set]; exact hv_base₂.indep
      exact hy v hvS₂ hv_ind
    · rw [sum_update_of_notMem hxR]
      exact hS₂.sum_le hR
  | some y =>
    dsimp only [Option.elim]
    obtain ⟨hyS₂, hy_ind, hy_min⟩ := hy
    have hyx : y ≠ x := fun h ↦ hx (h ▸ hyS₂)
    have hw₂'_y : w₂' y = w₂ y := Function.update_of_ne hyx _ _
    have hw₂'_x : w₂' x = w₂ x + ε := Function.update_self _ _ _
    by_cases hlt : w₂' y < w₂' x
    · simp only [hlt, ↓reduceIte]
      have hS₂'base : M₂.IsBase ((insert x (S₂.erase y) : Finset α) : Set α) := by
        rw [coe_insert_erase_set]
        exact hS₂base.exchange_isBase_of_indep hx (by rw [← coe_insert_erase_set]; exact hy_ind)
      have hx_not_er : x ∉ S₂.erase y := fun h ↦ hx (Finset.mem_of_mem_erase h)
      have hsum_S₂' : ∑ z ∈ insert x (S₂.erase y), w₂' z =
          ∑ z ∈ S₂, w₂ z - w₂ y + (w₂ x + ε) := by
        rw [Finset.sum_insert hx_not_er, hw₂'_x, sum_update_of_notMem hx_not_er,
          ← Finset.add_sum_erase _ _ hyS₂]
        abel
      refine isMaxWeightBasis_iff.mpr ⟨hS₂'base, fun R hR ↦ ?_⟩
      rw [hsum_S₂']
      by_cases hxR : x ∈ R
      · rw [sum_update_of_mem hxR]
        have hx_sd : x ∈ (R : Set α) \ (S₂ : Set α) := ⟨Finset.mem_coe.mpr hxR, by simpa using hx⟩
        obtain ⟨v, hv_sd, hv_baseR, hv_base₂⟩ := hR.symmetric_exchange hS₂base hx_sd
        have hvS₂ : v ∈ S₂ := Finset.mem_coe.mp hv_sd.1
        have hvR : v ∉ R := by simpa using hv_sd.2
        have hv_ind : M₂.Indep ((insert x (S₂.erase v) : Finset α) : Set α) := by
          rw [coe_insert_erase_set]; exact hv_base₂.indep
        have hyv : w₂ y ≤ w₂ v := hy_min v hvS₂ hv_ind
        have hR'base : M₂.IsBase ((insert v (R.erase x) : Finset α) : Set α) := by
          rw [coe_insert_erase_set]; exact hv_baseR
        have hR'le := hS₂.sum_le hR'base
        have hv_not_er : v ∉ R.erase x := fun h ↦ hvR (Finset.mem_of_mem_erase h)
        rw [Finset.sum_insert hv_not_er] at hR'le
        have hRsum : ∑ z ∈ R, w₂ z = w₂ x + ∑ z ∈ R.erase x, w₂ z :=
          (Finset.add_sum_erase R w₂ hxR).symm
        have hstep : ∑ z ∈ R, w₂ z - w₂ x ≤ ∑ z ∈ S₂, w₂ z - w₂ v := by
          have hsub := add_le_add_right hR'le (-w₂ v)
          calc ∑ z ∈ R, w₂ z - w₂ x = (w₂ v + ∑ z ∈ R.erase x, w₂ z) + (-w₂ v) := by
                rw [hRsum]; abel
            _ ≤ ∑ z ∈ S₂, w₂ z + (-w₂ v) := by
                simpa [add_comm] using hsub
            _ = ∑ z ∈ S₂, w₂ z - w₂ v := by abel
        have hstep2 : ∑ z ∈ R, w₂ z - w₂ x ≤ ∑ z ∈ S₂, w₂ z - w₂ y :=
          hstep.trans (sub_le_sub_left hyv _)
        exact add_le_add_left hstep2 (w₂ x + ε)
      · rw [sum_update_of_notMem hxR]
        have hle := hS₂.sum_le hR
        have hpos : 0 ≤ (w₂ x + ε) - w₂ y := by
          rw [← hw₂'_x, ← hw₂'_y]; exact sub_nonneg.mpr hlt.le
        calc ∑ z ∈ R, w₂ z ≤ ∑ z ∈ S₂, w₂ z := hle
          _ ≤ ∑ z ∈ S₂, w₂ z + ((w₂ x + ε) - w₂ y) := le_add_of_nonneg_right hpos
          _ = ∑ z ∈ S₂, w₂ z - w₂ y + (w₂ x + ε) := by abel
    · simp only [hlt, ↓reduceIte]
      have hge : w₂ x + ε ≤ w₂ y := by
        rw [← hw₂'_x, ← hw₂'_y]; exact le_of_not_gt hlt
      refine isMaxWeightBasis_iff.mpr ⟨hS₂base, fun R hR ↦ ?_⟩
      rw [sum_update_of_notMem hx]
      by_cases hxR : x ∈ R
      · rw [sum_update_of_mem hxR]
        have hx_sd : x ∈ (R : Set α) \ (S₂ : Set α) := ⟨Finset.mem_coe.mpr hxR, by simpa using hx⟩
        obtain ⟨v, hv_sd, hv_baseR, hv_base₂⟩ := hR.symmetric_exchange hS₂base hx_sd
        have hvS₂ : v ∈ S₂ := Finset.mem_coe.mp hv_sd.1
        have hvR : v ∉ R := by simpa using hv_sd.2
        have hv_ind : M₂.Indep ((insert x (S₂.erase v) : Finset α) : Set α) := by
          rw [coe_insert_erase_set]; exact hv_base₂.indep
        have hxv : w₂ x + ε ≤ w₂ v := hge.trans (hy_min v hvS₂ hv_ind)
        have hR'base : M₂.IsBase ((insert v (R.erase x) : Finset α) : Set α) := by
          rw [coe_insert_erase_set]; exact hv_baseR
        have hR'le := hS₂.sum_le hR'base
        have hv_not_er : v ∉ R.erase x := fun h ↦ hvR (Finset.mem_of_mem_erase h)
        rw [Finset.sum_insert hv_not_er] at hR'le
        have hRsum : ∑ z ∈ R, w₂ z = w₂ x + ∑ z ∈ R.erase x, w₂ z :=
          (Finset.add_sum_erase R w₂ hxR).symm
        calc ∑ z ∈ R, w₂ z - w₂ x + (w₂ x + ε)
            = (w₂ x + ε) + ∑ z ∈ R.erase x, w₂ z := by rw [hRsum]; abel
          _ ≤ w₂ v + ∑ z ∈ R.erase x, w₂ z := add_le_add_left hxv _
          _ ≤ ∑ z ∈ S₂, w₂ z := hR'le
      · rw [sum_update_of_notMem hxR]
        exact hS₂.sum_le hR

end MaximalityPreservation

/-! ### Lemma A.1 (`lemma:large_intersection`): Sharp `3r` potential & intersection bound -/

section LargeIntersection

variable {α β : Type*} [DecidableEq α]
variable [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]

private theorem nsmul_le_cancel {ε : β} (hε : 0 < ε) {m n : ℕ} (h : m • ε ≤ n • ε) : m ≤ n := by
  by_contra hlt
  push Not at hlt
  have hdiff : 0 < (m - n) • ε := nsmul_pos hε (by omega)
  have heq : m • ε = n • ε + (m - n) • ε := by
    rw [← add_nsmul, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
  have hgt : n • ε < m • ε := by
    rw [heq]; exact lt_add_of_pos_right _ hdiff
  exact not_lt_of_ge h hgt

/-- **Lemma A.1 (`lemma:large_intersection`, `main.tex:879`)**: under the terminal invariants of the
weight-adjustment procedure from a `2ε`-solution `(w^{2ε}, S')`, we have the tight bound
`∑ x ∈ S₁ \ S₂, p x ≤ 3 * r`, whence `|S₁ \ S₂| ≤ 3 * r / k` and `|S₁ ∩ S₂| ≥ r - 3 * r / k`. -/
theorem lemma_large_intersection
    {M₁ M₂ : Matroid α} {V S' S₁ S₂ : Finset α} {w w0₁ w0₂ w₁ w₂ : α → β} {ε : β}
    {p : α → ℕ} {k : ℕ}
    (hV₁ : M₁.E = (V : Set α)) (hV₂ : M₂.E = (V : Set α))
    (hε : 0 < ε) (hk : 1 ≤ k)
    (hsol0 : IsEpsSolution M₁ M₂ V w (2 • ε) w0₁ w0₂ S')
    (hpart : IsEpsPartialSolution M₁ M₂ V w ε w₁ w₂ S₁ S₂)
    (hp_w₁ : ∀ x ∈ V, (p x) • ε ≤ w0₁ x - w₁ x)
    (hp_w₂ : ∀ x ∈ V, w₂ x = w x - w0₁ x + (p x + 1) • ε)
    (hp_s2 : ∀ x ∈ S₂ \ S₁, p x = 0)
    (hp_term : ∀ x ∈ S₁ \ S₂, p x = k) :
    (∑ x ∈ S₁ \ S₂, p x) ≤ 3 * S'.card ∧
      (S₁ \ S₂).card ≤ 3 * S'.card / k ∧
      S'.card - 3 * S'.card / k ≤ (S₁ ∩ S₂).card := by
  obtain ⟨hsp0, hS'₁, hS'₂⟩ := isEpsPartialSolution_iff.mp (isEpsSolution_iff.mp hsol0)
  obtain ⟨hsp, hS₁, hS₂⟩ := isEpsPartialSolution_iff.mp hpart
  have hS'subV : S' ⊆ V := fun x hx ↦
    Finset.mem_coe.mp (hV₁ ▸ hS'₁.isBase.subset_ground (Finset.mem_coe.mpr hx))
  have hS₁subV : S₁ ⊆ V := fun x hx ↦
    Finset.mem_coe.mp (hV₁ ▸ hS₁.isBase.subset_ground (Finset.mem_coe.mpr hx))
  have hS₂subV : S₂ ⊆ V := fun x hx ↦
    Finset.mem_coe.mp (hV₂ ▸ hS₂.isBase.subset_ground (Finset.mem_coe.mpr hx))
  have hcard₁ : S₁.card = S'.card := by
    have h1 := hS₁.isBase.encard_eq_eRank
    have h2 := hS'₁.isBase.encard_eq_eRank
    rw [Set.encard_coe_eq_coe_finsetCard] at h1 h2
    exact Nat.cast_injective (R := ℕ∞) (h1.trans h2.symm)
  have hcard₂ : S₂.card = S'.card := by
    have h1 := hS₂.isBase.encard_eq_eRank
    have h2 := hS'₂.isBase.encard_eq_eRank
    rw [Set.encard_coe_eq_coe_finsetCard] at h1 h2
    exact Nat.cast_injective (R := ℕ∞) (h1.trans h2.symm)
  -- `p(S₁ \ S₂) = p(S₁) - p(S₂)` because `p = 0` on `S₂ \ S₁`.
  have hp_split : (∑ x ∈ S₁ \ S₂, p x) + ∑ x ∈ S₂, p x = ∑ x ∈ S₁, p x := by
    have h1 : ∑ x ∈ S₁, p x = (∑ x ∈ S₁ \ S₂, p x) + ∑ x ∈ S₁ ∩ S₂, p x := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S₁ S₂), Finset.sdiff_union_inter]
    have h2 : ∑ x ∈ S₂, p x = (∑ x ∈ S₂ \ S₁, p x) + ∑ x ∈ S₂ ∩ S₁, p x := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S₂ S₁), Finset.sdiff_union_inter]
    have h0 : ∑ x ∈ S₂ \ S₁, p x = 0 := Finset.sum_eq_zero fun x hx ↦ hp_s2 x hx
    rw [h1, h2, h0, zero_add, Finset.inter_comm]
  -- Bound `(∑ x ∈ S₁ \ S₂, p x) • ε ≤ (3 * S'.card) • ε`.
  have hbound_ε : (∑ x ∈ S₁ \ S₂, p x) • ε ≤ (3 * S'.card) • ε := by
    have hsum_s1 : (∑ x ∈ S₁, p x) • ε ≤ ∑ x ∈ S₁, w0₁ x - ∑ x ∈ S₁, w₁ x := by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun x hx ↦ hp_w₁ x (hS₁subV hx)
    have hsum_s2 : (∑ x ∈ S₂, p x) • ε =
        ∑ x ∈ S₂, w₂ x - ∑ x ∈ S₂, w x + ∑ x ∈ S₂, w0₁ x - S'.card • ε := by
      rw [Finset.sum_smul]
      have hterm : ∀ x ∈ S₂, (p x) • ε = w₂ x - w x + w0₁ x - ε := fun x hx ↦ by
        have h := hp_w₂ x (hS₂subV hx)
        rw [h, add_nsmul, one_nsmul]
        abel
      calc ∑ x ∈ S₂, (p x) • ε
          = ∑ x ∈ S₂, (w₂ x - w x + w0₁ x - ε) := Finset.sum_congr rfl hterm
        _ = ∑ x ∈ S₂, w₂ x - ∑ x ∈ S₂, w x + ∑ x ∈ S₂, w0₁ x - ∑ _x ∈ S₂, ε := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = ∑ x ∈ S₂, w₂ x - ∑ x ∈ S₂, w x + ∑ x ∈ S₂, w0₁ x - S'.card • ε := by
            rw [Finset.sum_const, hcard₂]
    have hmax_S₁ : ∑ x ∈ S', w₁ x ≤ ∑ x ∈ S₁, w₁ x := hS₁.sum_le hS'₁.isBase
    have hmax_S₂ : ∑ x ∈ S', w₂ x ≤ ∑ x ∈ S₂, w₂ x := hS₂.sum_le hS'₂.isBase
    have hsp_S' : ∑ x ∈ S', w x ≤ ∑ x ∈ S', w₁ x + ∑ x ∈ S', w₂ x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x hx ↦ (isEpsSplitting_iff.mp hsp x (hS'subV hx)).1
    have hsp0_S' : ∑ x ∈ S', w0₁ x + ∑ x ∈ S', w0₂ x ≤ ∑ x ∈ S', w x + (2 * S'.card) • ε := by
      have hsum : ∑ x ∈ S', (w0₁ x + w0₂ x) ≤ ∑ x ∈ S', (w x + 2 • ε) :=
        Finset.sum_le_sum fun x hx ↦ (isEpsSplitting_iff.mp hsp0 x (hS'subV hx)).2
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, ← mul_nsmul] at hsum
      exact hsum
    have hsp0_S₂ : ∑ x ∈ S₂, w x ≤ ∑ x ∈ S₂, w0₁ x + ∑ x ∈ S₂, w0₂ x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x hx ↦ (isEpsSplitting_iff.mp hsp0 x (hS₂subV hx)).1
    have hmax0_₁ : ∑ x ∈ S₁, w0₁ x ≤ ∑ x ∈ S', w0₁ x := hS'₁.sum_le hS₁.isBase
    have hmax0_₂ : ∑ x ∈ S₂, w0₂ x ≤ ∑ x ∈ S', w0₂ x := hS'₂.sum_le hS₂.isBase
    -- Combine the 8 linear inequalities cleanly in `AddCommGroup β`!
    have hsplit_ε : (∑ x ∈ S₁ \ S₂, p x) • ε = (∑ x ∈ S₁, p x) • ε - (∑ x ∈ S₂, p x) • ε := by
      rw [← hp_split, add_nsmul]; abel
    rw [hsplit_ε, hsum_s2]
    have h1 : (∑ x ∈ S₁, p x) • ε -
          (∑ x ∈ S₂, w₂ x - ∑ x ∈ S₂, w x + ∑ x ∈ S₂, w0₁ x - S'.card • ε) ≤
        (∑ x ∈ S₁, w0₁ x - ∑ x ∈ S₁, w₁ x) -
          (∑ x ∈ S₂, w₂ x - ∑ x ∈ S₂, w x + ∑ x ∈ S₂, w0₁ x - S'.card • ε) :=
      sub_le_sub_right hsum_s1 _
    have h2 : (∑ x ∈ S₁, w0₁ x - ∑ x ∈ S₁, w₁ x) -
          (∑ x ∈ S₂, w₂ x - ∑ x ∈ S₂, w x + ∑ x ∈ S₂, w0₁ x - S'.card • ε) ≤
        ∑ x ∈ S₁, w0₁ x - ∑ x ∈ S', w x + (∑ x ∈ S₂, w x - ∑ x ∈ S₂, w0₁ x) + S'.card • ε := by
      have hcomb : ∑ x ∈ S', w x ≤ ∑ x ∈ S₁, w₁ x + ∑ x ∈ S₂, w₂ x :=
        hsp_S'.trans (add_le_add hmax_S₁ hmax_S₂)
      have hneg : -(∑ x ∈ S₁, w₁ x + ∑ x ∈ S₂, w₂ x) ≤ -∑ x ∈ S', w x := neg_le_neg hcomb
      have hadd := add_le_add_left hneg
        (∑ x ∈ S₁, w0₁ x + ∑ x ∈ S₂, w x - ∑ x ∈ S₂, w0₁ x + S'.card • ε)
      calc (∑ x ∈ S₁, w0₁ x - ∑ x ∈ S₁, w₁ x) -
              (∑ x ∈ S₂, w₂ x - ∑ x ∈ S₂, w x + ∑ x ∈ S₂, w0₁ x - S'.card • ε)
          = -(∑ x ∈ S₁, w₁ x + ∑ x ∈ S₂, w₂ x) +
              (∑ x ∈ S₁, w0₁ x + ∑ x ∈ S₂, w x - ∑ x ∈ S₂, w0₁ x + S'.card • ε) := by abel
        _ ≤ -∑ x ∈ S', w x +
              (∑ x ∈ S₁, w0₁ x + ∑ x ∈ S₂, w x - ∑ x ∈ S₂, w0₁ x + S'.card • ε) := hadd
        _ = ∑ x ∈ S₁, w0₁ x - ∑ x ∈ S', w x + (∑ x ∈ S₂, w x - ∑ x ∈ S₂, w0₁ x) + S'.card • ε := by
            abel
    have h3 : ∑ x ∈ S₁, w0₁ x - ∑ x ∈ S', w x + (∑ x ∈ S₂, w x - ∑ x ∈ S₂, w0₁ x) + S'.card • ε ≤
        (3 * S'.card) • ε := by
      have hA : -∑ x ∈ S', w x ≤ (2 * S'.card) • ε - ∑ x ∈ S', w0₁ x - ∑ x ∈ S', w0₂ x := by
        have := add_le_add_left hsp0_S' (-∑ x ∈ S', w x - ∑ x ∈ S', w0₁ x - ∑ x ∈ S', w0₂ x)
        calc -∑ x ∈ S', w x
            = (∑ x ∈ S', w0₁ x + ∑ x ∈ S', w0₂ x) +
                (-∑ x ∈ S', w x - ∑ x ∈ S', w0₁ x - ∑ x ∈ S', w0₂ x) := by abel
          _ ≤ (∑ x ∈ S', w x + (2 * S'.card) • ε) +
                (-∑ x ∈ S', w x - ∑ x ∈ S', w0₁ x - ∑ x ∈ S', w0₂ x) := this
          _ = (2 * S'.card) • ε - ∑ x ∈ S', w0₁ x - ∑ x ∈ S', w0₂ x := by abel
      have hB : ∑ x ∈ S₂, w x - ∑ x ∈ S₂, w0₁ x ≤ ∑ x ∈ S₂, w0₂ x := by
        have := sub_le_sub_right hsp0_S₂ (∑ x ∈ S₂, w0₁ x)
        simpa [add_sub_cancel_left] using this
      have hC : ∑ x ∈ S₁, w0₁ x + (-∑ x ∈ S', w x) + (∑ x ∈ S₂, w x - ∑ x ∈ S₂, w0₁ x) ≤
          ∑ x ∈ S', w0₁ x + ((2 * S'.card) • ε - ∑ x ∈ S', w0₁ x - ∑ x ∈ S', w0₂ x) +
            ∑ x ∈ S', w0₂ x :=
        add_le_add (add_le_add hmax0_₁ hA) (hB.trans hmax0_₂)
      have hD : ∑ x ∈ S₁, w0₁ x - ∑ x ∈ S', w x + (∑ x ∈ S₂, w x - ∑ x ∈ S₂, w0₁ x) ≤
          (2 * S'.card) • ε := by
        calc ∑ x ∈ S₁, w0₁ x - ∑ x ∈ S', w x + (∑ x ∈ S₂, w x - ∑ x ∈ S₂, w0₁ x)
            = ∑ x ∈ S₁, w0₁ x + (-∑ x ∈ S', w x) + (∑ x ∈ S₂, w x - ∑ x ∈ S₂, w0₁ x) := by abel
          _ ≤ ∑ x ∈ S', w0₁ x + ((2 * S'.card) • ε - ∑ x ∈ S', w0₁ x - ∑ x ∈ S', w0₂ x) +
                ∑ x ∈ S', w0₂ x := hC
          _ = (2 * S'.card) • ε := by abel
      calc ∑ x ∈ S₁, w0₁ x - ∑ x ∈ S', w x + (∑ x ∈ S₂, w x - ∑ x ∈ S₂, w0₁ x) + S'.card • ε
          ≤ (2 * S'.card) • ε + S'.card • ε := add_le_add_left hD _
        _ = (3 * S'.card) • ε := by
            rw [← add_nsmul]
            congr 1; omega
    exact (h1.trans h2).trans h3
  have hp_le : (∑ x ∈ S₁ \ S₂, p x) ≤ 3 * S'.card := nsmul_le_cancel hε hbound_ε
  have hsum_k : (∑ x ∈ S₁ \ S₂, p x) = (S₁ \ S₂).card * k := by
    rw [Finset.sum_congr rfl fun x hx ↦ hp_term x hx, Finset.sum_const, smul_eq_mul]
  have hdiff_le : (S₁ \ S₂).card ≤ 3 * S'.card / k := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have hinter_ge : S'.card - 3 * S'.card / k ≤ (S₁ ∩ S₂).card := by
    have hsplit := Finset.card_sdiff_add_card_inter S₁ S₂
    omega
  exact ⟨hp_le, hdiff_le, hinter_ge⟩

end LargeIntersection

/-! ### Lemma 3.2 (`lemma:weight_adjustment`): Full correctness and query complexity -/

section WeightAdjustmentCorrectness

variable {α β : Type} [DecidableEq α]
variable [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]

private structure WeightAdjInv (M₁ M₂ : Matroid α) (V : Finset α) (w w0₁ : α → β) (ε : β)
    (k : ℕ) (st : WeightAdjState α β) (a : α → ℕ) : Prop where
  hw₁ : ∀ x ∈ V, st.w₁ x = w0₁ x - (a x) • ε
  hw₂ : ∀ x ∈ V, st.w₂ x = w x - w0₁ x + (st.p x + 1) • ε
  hpa : ∀ x ∈ V, a x = st.p x ∨ a x = st.p x + 1
  hple : ∀ x ∈ V, st.p x ≤ k
  hale : ∀ x ∈ V, a x ≤ k
  hp_s2 : ∀ x ∈ st.S₂ \ st.S₁, st.p x = 0
  hS₁ : IsMaxWeightBasis M₁ st.w₁ st.S₁
  hS₂ : IsMaxWeightBasis M₂ st.w₂ st.S₂

private theorem WeightAdjInv.isEpsPartialSolution
    {M₁ M₂ : Matroid α} {V : Finset α} {w w0₁ : α → β} {ε : β} {k : ℕ}
    {st : WeightAdjState α β} {a : α → ℕ}
    (hε : 0 ≤ ε) (hinv : WeightAdjInv M₁ M₂ V w w0₁ ε k st a) :
    IsEpsPartialSolution M₁ M₂ V w ε st.w₁ st.w₂ st.S₁ st.S₂ := by
  refine isEpsPartialSolution_iff.mpr ⟨isEpsSplitting_iff.mpr fun x hx ↦ ?_, hinv.hS₁, hinv.hS₂⟩
  rw [hinv.hw₁ x hx, hinv.hw₂ x hx]
  rcases hinv.hpa x hx with h | h
  · rw [h, add_nsmul, one_nsmul]
    have hsum : w0₁ x - st.p x • ε + (w x - w0₁ x + (st.p x • ε + ε)) = w x + ε := by abel
    rw [hsum]
    exact ⟨le_add_of_nonneg_right hε, le_rfl⟩
  · rw [h]
    have hsum : w0₁ x - (st.p x + 1) • ε + (w x - w0₁ x + (st.p x + 1) • ε) = w x := by abel
    rw [hsum]
    exact ⟨le_rfl, le_add_of_nonneg_right hε⟩

private theorem weightAdjStep_spec
    {M₁ M₂ : Matroid α} {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    {xs : List α} {w w0₁ : α → β} {ε : β} {k : ℕ} {st : WeightAdjState α β} {a : α → ℕ}
    (hV₁ : M₁.E = (xs.toFinset : Set α)) (hV₂ : M₂.E = (xs.toFinset : Set α))
    (hε : 0 < ε) (hinv : WeightAdjInv M₁ M₂ xs.toFinset w w0₁ ε k st a) :
    let res := (weightAdjStep xs w ε k st).eval oracle
    (res.2 = false →
      res.1 = st ∧ (∀ x ∈ st.S₁ \ st.S₂, st.p x = k) ∧
        (weightAdjStep xs w ε k st).countQueries oracle = 0) ∧
    (res.2 = true →
      ∃ a' : α → ℕ, WeightAdjInv M₁ M₂ xs.toFinset w w0₁ ε k res.1 a' ∧
        (∑ z ∈ xs.toFinset, (a' z + res.1.p z)) =
          (∑ z ∈ xs.toFinset, (a z + st.p z)) + 1 ∧
        (weightAdjStep xs w ε k st).countQueries oracle ≤ Nat.log 2 xs.length + 1) := by
  intro res
  set V := xs.toFinset
  have hS₁subV : st.S₁ ⊆ V := fun z hz ↦
    Finset.mem_coe.mp (hV₁ ▸ hinv.hS₁.isBase.subset_ground (Finset.mem_coe.mpr hz))
  have hS₂subV : st.S₂ ⊆ V := fun z hz ↦
    Finset.mem_coe.mp (hV₂ ▸ hinv.hS₂.isBase.subset_ground (Finset.mem_coe.mpr hz))
  cases hfind : xs.find? (fun x ↦ decide (x ∈ st.S₁ ∧ x ∉ st.S₂ ∧ st.p x < k)) with
  | none =>
    have hstep_eq : weightAdjStep xs w ε k st = pure (st, false) := by
      unfold weightAdjStep; rw [hfind]
    have hres : res = (st, false) := by dsimp only [res]; rw [hstep_eq]; rfl
    have hq : (weightAdjStep xs w ε k st).countQueries oracle = 0 := by rw [hstep_eq]; rfl
    refine ⟨fun _ ↦ ⟨by simp [hres], fun x hx ↦ ?_, hq⟩, fun h ↦ by simp [hres] at h⟩
    have hxV : x ∈ V := hS₁subV (Finset.mem_sdiff.mp hx).1
    have hnot := List.find?_eq_none.mp hfind x (List.mem_toFinset.mp hxV)
    simp only [decide_eq_true_eq, not_and, not_lt] at hnot
    have hge : k ≤ st.p x := hnot (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
    exact le_antisymm (hinv.hple x hxV) hge
  | some x =>
    have hx_xs : x ∈ xs := List.mem_of_find?_eq_some hfind
    have hxV : x ∈ V := List.mem_toFinset.mpr hx_xs
    have hx_prop : x ∈ st.S₁ ∧ x ∉ st.S₂ ∧ st.p x < k := by
      simpa using List.find?_some hfind
    obtain ⟨hxS₁, hxS₂, hxpk⟩ := hx_prop
    by_cases hbr : st.w₁ x + st.w₂ x = w x + ε
    · -- Branch 1: decrease `w₁ x` by `ε`.
      have hax : a x = st.p x := by
        rcases hinv.hpa x hxV with h | h
        · exact h
        · exfalso
          rw [hinv.hw₁ x hxV, hinv.hw₂ x hxV, h] at hbr
          have h0 : w x = w x + ε := by
            calc w x = w0₁ x - (st.p x + 1) • ε + (w x - w0₁ x + (st.p x + 1) • ε) := by abel
              _ = w x + ε := hbr
          have hlt : w x < w x + ε := lt_add_of_pos_right _ hε
          exact ne_of_lt hlt h0
      set w₁' := Function.update st.w₁ x (st.w₁ x - ε)
      set cand := xs.filter (fun z ↦ decide (z ∉ st.S₁))
      let prog := RankPairQuery.liftLeft
        (findExchangeOut st.S₁ cand x (fun z ↦ OrderDual.toDual (w₁' z)))
      set y? := prog.eval oracle
      set S₁' := match y? with
        | some y => if w₁' x < w₁' y then insert y (st.S₁.erase x) else st.S₁
        | none => st.S₁
      have hstep_eq : weightAdjStep xs w ε k st =
          (prog >>= fun y ↦ pure ({ st with
            w₁ := w₁'
            S₁ := match y with
              | some y => if w₁' x < w₁' y then insert y (st.S₁.erase x) else st.S₁
              | none => st.S₁ }, true)) := by
        unfold weightAdjStep
        rw [hfind]
        simp only [hbr, ↓reduceIte]
        rfl
      have hres_eq : res = ({ st with w₁ := w₁', S₁ := S₁' }, true) := by
        dsimp only [res]; rw [hstep_eq, FreeM.eval_bind, FreeM.eval_pure]
      refine ⟨fun hf ↦ by simp [hres_eq] at hf, fun _ ↦ ?_⟩
      -- Verify `findExchangeOut` spec on `cand`.
      have hcandE : ∀ b ∈ cand, b ∈ M₁.E := fun b hb ↦ by
        rw [hV₁, Finset.mem_coe, List.mem_toFinset]
        exact (List.mem_filter.mp hb).1
      have hcandS₁ : ∀ b ∈ cand, b ∉ st.S₁ := fun b hb ↦ by
        simpa using (List.mem_filter.mp hb).2
      have hfe := lemma_find_exchange_out hM₁ (fun z ↦ OrderDual.toDual (w₁' z))
        hinv.hS₁.indep hxS₁ hcandE hcandS₁
      have hy_spec : match y? with
          | some y =>
              y ∉ st.S₁ ∧ M₁.Indep ((insert y (st.S₁.erase x) : Finset α) : Set α) ∧
                ∀ y' ∈ M₁.E, y' ∉ st.S₁ →
                  M₁.Indep ((insert y' (st.S₁.erase x) : Finset α) : Set α) →
                  st.w₁ y' ≤ st.w₁ y
          | none =>
              ∀ y' ∈ M₁.E, y' ∉ st.S₁ →
                ¬ M₁.Indep ((insert y' (st.S₁.erase x) : Finset α) : Set α) := by
        have hfe1 := hfe.1
        have hev : y? = (findExchangeOut st.S₁ cand x (fun z ↦ OrderDual.toDual (w₁' z))).eval
            (RankPairQuery.left oracle) := by
          simp [y?, prog]
        rw [hev]
        cases hres_fe : (findExchangeOut st.S₁ cand x (fun z ↦ OrderDual.toDual (w₁' z))).eval
            (RankPairQuery.left oracle) with
        | none =>
          rw [hres_fe] at hfe1
          intro y' hy'E hy'S₁
          have hy'cand : y' ∈ cand := List.mem_filter.mpr
            ⟨List.mem_toFinset.mp (Finset.mem_coe.mp (hV₁ ▸ hy'E)), by simpa using hy'S₁⟩
          exact hfe1 y' hy'cand
        | some y =>
          rw [hres_fe] at hfe1
          obtain ⟨hycand, hyind, hymin⟩ := hfe1
          have hyS₁ : y ∉ st.S₁ := hcandS₁ y hycand
          refine ⟨hyS₁, hyind, fun y' hy'E hy'S₁ hy'ind ↦ ?_⟩
          have hy'cand : y' ∈ cand := List.mem_filter.mpr
            ⟨List.mem_toFinset.mp (Finset.mem_coe.mp (hV₁ ▸ hy'E)), by simpa using hy'S₁⟩
          have hdual := hymin y' hy'cand hy'ind
          have hle : w₁' y' ≤ w₁' y := OrderDual.toDual_le_toDual.mp hdual
          have hyx : y ≠ x := fun h ↦ hyS₁ (h ▸ hxS₁)
          have hy'x : y' ≠ x := fun h ↦ hy'S₁ (h ▸ hxS₁)
          simpa [w₁', Function.update_of_ne hyx, Function.update_of_ne hy'x] using hle
      have hS₁'_eq_elim : S₁' = Option.elim y? st.S₁ fun y ↦
          if w₁' x < w₁' y then insert y (st.S₁.erase x) else st.S₁ := by
        dsimp only [S₁']; cases y? <;> rfl
      have hS₁'_max : IsMaxWeightBasis M₁ w₁' S₁' := by
        rw [hS₁'_eq_elim]
        exact isMaxWeightBasis_after_dec ε hinv.hS₁ hxS₁ hy_spec
      have hp_s2' : ∀ z ∈ st.S₂ \ S₁', st.p z = 0 := by
        intro z hz
        have hzS₂ : z ∈ st.S₂ := (Finset.mem_sdiff.mp hz).1
        have hzS₁' : z ∉ S₁' := (Finset.mem_sdiff.mp hz).2
        have hzS₁ : z ∉ st.S₁ := by
          intro hz1
          have hzx : z ≠ x := fun h ↦ hxS₂ (h ▸ hzS₂)
          have hz_in : z ∈ S₁' := by
            rw [hS₁'_eq_elim]
            cases y? with
            | none => exact hz1
            | some y =>
              dsimp only [Option.elim]
              split_ifs
              · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hz1⟩)
              · exact hz1
          exact hzS₁' hz_in
        exact hinv.hp_s2 z (Finset.mem_sdiff.mpr ⟨hzS₂, hzS₁⟩)
      let a' := Function.update a x (a x + 1)
      have hinv' : WeightAdjInv M₁ M₂ V w w0₁ ε k res.1 a' := by
        rw [hres_eq]
        refine ⟨?_, hinv.hw₂, ?_, hinv.hple, ?_, hp_s2', hS₁'_max, hinv.hS₂⟩
        · intro z hz
          by_cases hzx : z = x
          · subst hzx
            simp only [w₁', a', Function.update_self, hinv.hw₁ z hz, add_nsmul, one_nsmul]
            abel
          · simp [w₁', a', Function.update_of_ne hzx, hinv.hw₁ z hz]
        · intro z hz
          by_cases hzx : z = x
          · subst hzx; right; simp [a', hax]
          · simpa [a', Function.update_of_ne hzx] using hinv.hpa z hz
        · intro z hz
          by_cases hzx : z = x
          · subst hzx; simp only [a', Function.update_self]; omega
          · simpa [a', Function.update_of_ne hzx] using hinv.hale z hz
      refine ⟨a', hinv', ?_, ?_⟩
      · have hsum_a : ∑ z ∈ V, a' z = (∑ z ∈ V, a z) + 1 := by
          rw [← Finset.add_sum_erase _ _ hxV, ← Finset.add_sum_erase V a hxV]
          have hrest : ∑ z ∈ V.erase x, a' z = ∑ z ∈ V.erase x, a z :=
            Finset.sum_congr rfl fun z hz ↦ Function.update_of_ne (Finset.ne_of_mem_erase hz) _ _
          rw [hrest]
          simp only [a', Function.update_self]
          omega
        have hp_eq : res.1.p = st.p := by rw [hres_eq]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_a, hp_eq]
        omega
      · rw [hstep_eq, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
        have hq : prog.countQueries oracle ≤
            if cand = [] then 0 else Nat.log 2 cand.length + 1 := by
          simpa [prog] using hfe.2
        have hcand_le : cand.length ≤ xs.length := List.length_filter_le _ _
        have hlog_le : Nat.log 2 cand.length ≤ Nat.log 2 xs.length :=
          Nat.log_mono_right hcand_le
        split_ifs at hq <;> omega
    · -- Branch 2: increment `p x` and `w₂ x` by `ε`.
      have hax : a x = st.p x + 1 := by
        rcases hinv.hpa x hxV with h | h
        · exfalso
          apply hbr
          rw [hinv.hw₁ x hxV, hinv.hw₂ x hxV, h, add_nsmul, one_nsmul]
          abel
        · exact h
      set p' := Function.update st.p x (st.p x + 1)
      set w₂' := Function.update st.w₂ x (st.w₂ x + ε)
      set cand := xs.filter (fun z ↦ decide (z ∈ st.S₂))
      let prog := RankPairQuery.liftRight (findExchangeIn st.S₂ cand x w₂')
      set y? := prog.eval oracle
      set S₂' := match y? with
        | some y => if w₂' y < w₂' x then insert x (st.S₂.erase y) else st.S₂
        | none => st.S₂
      have hstep_eq : weightAdjStep xs w ε k st =
          (prog >>= fun y ↦ pure ({ st with
            w₂ := w₂'
            S₂ := match y with
              | some y => if w₂' y < w₂' x then insert x (st.S₂.erase y) else st.S₂
              | none => st.S₂
            p := p' }, true)) := by
        unfold weightAdjStep
        rw [hfind]
        simp only [hbr, ↓reduceIte]
        rfl
      have hres_eq : res = ({ st with w₂ := w₂', S₂ := S₂', p := p' }, true) := by
        dsimp only [res]; rw [hstep_eq, FreeM.eval_bind, FreeM.eval_pure]
      refine ⟨fun hf ↦ by simp [hres_eq] at hf, fun _ ↦ ?_⟩
      have hxE₂ : x ∈ M₂.E := hV₂ ▸ Finset.mem_coe.mpr hxV
      have hfe := lemma_find_exchange_in (bs := cand) hM₂ w₂' hinv.hS₂.indep hxE₂ hxS₂
      have hy_spec : match y? with
          | some y =>
              y ∈ st.S₂ ∧ M₂.Indep ((insert x (st.S₂.erase y) : Finset α) : Set α) ∧
                ∀ y' ∈ st.S₂, M₂.Indep ((insert x (st.S₂.erase y') : Finset α) : Set α) →
                  st.w₂ y ≤ st.w₂ y'
          | none =>
              ∀ y' ∈ st.S₂, ¬ M₂.Indep ((insert x (st.S₂.erase y') : Finset α) : Set α) := by
        have hfe1 := hfe.1
        have hev : y? = (findExchangeIn st.S₂ cand x w₂').eval (RankPairQuery.right oracle) := by
          simp [y?, prog]
        rw [hev]
        cases hres_fe : (findExchangeIn st.S₂ cand x w₂').eval (RankPairQuery.right oracle) with
        | none =>
          rw [hres_fe] at hfe1
          intro y' hy'S₂
          have hy'cand : y' ∈ cand := List.mem_filter.mpr
            ⟨List.mem_toFinset.mp (hS₂subV hy'S₂), by simpa using hy'S₂⟩
          exact hfe1 y' hy'cand
        | some y =>
          rw [hres_fe] at hfe1
          obtain ⟨hycand, hyind, hymin⟩ := hfe1
          have hyS₂ : y ∈ st.S₂ := by simpa using (List.mem_filter.mp hycand).2
          refine ⟨hyS₂, hyind, fun y' hy'S₂ hy'ind ↦ ?_⟩
          have hy'cand : y' ∈ cand := List.mem_filter.mpr
            ⟨List.mem_toFinset.mp (hS₂subV hy'S₂), by simpa using hy'S₂⟩
          have hle : w₂' y ≤ w₂' y' := hymin y' hy'cand hy'ind
          have hyx : y ≠ x := fun h ↦ hxS₂ (h ▸ hyS₂)
          have hy'x : y' ≠ x := fun h ↦ hxS₂ (h ▸ hy'S₂)
          simpa [w₂', Function.update_of_ne hyx, Function.update_of_ne hy'x] using hle
      have hS₂'_eq_elim : S₂' = Option.elim y? st.S₂ fun y ↦
          if w₂' y < w₂' x then insert x (st.S₂.erase y) else st.S₂ := by
        dsimp only [S₂']; cases y? <;> rfl
      have hS₂'_max : IsMaxWeightBasis M₂ w₂' S₂' := by
        rw [hS₂'_eq_elim]
        exact isMaxWeightBasis_after_inc ε hinv.hS₂ hxS₂ hy_spec
      have hp_s2' : ∀ z ∈ S₂' \ st.S₁, p' z = 0 := by
        intro z hz
        have hzS₂' : z ∈ S₂' := (Finset.mem_sdiff.mp hz).1
        have hzS₁ : z ∉ st.S₁ := (Finset.mem_sdiff.mp hz).2
        have hzx : z ≠ x := fun h ↦ hzS₁ (h ▸ hxS₁)
        have hzS₂ : z ∈ st.S₂ := by
          rw [hS₂'_eq_elim] at hzS₂'
          cases hy? : y? with
          | none => simpa [hy?] using hzS₂'
          | some y =>
            simp only [hy?, Option.elim_some] at hzS₂'
            split_ifs at hzS₂'
            · rcases Finset.mem_insert.mp hzS₂' with rfl | her
              · exact absurd rfl hzx
              · exact Finset.mem_of_mem_erase her
            · exact hzS₂'
        simp only [p', Function.update_of_ne hzx]
        exact hinv.hp_s2 z (Finset.mem_sdiff.mpr ⟨hzS₂, hzS₁⟩)
      have hinv' : WeightAdjInv M₁ M₂ V w w0₁ ε k res.1 a := by
        rw [hres_eq]
        refine ⟨hinv.hw₁, ?_, ?_, ?_, hinv.hale, hp_s2', hinv.hS₁, hS₂'_max⟩
        · intro z hz
          by_cases hzx : z = x
          · subst hzx
            simp only [w₂', p', Function.update_self, hinv.hw₂ z hz, add_nsmul, one_nsmul]
            abel
          · simp [w₂', p', Function.update_of_ne hzx, hinv.hw₂ z hz]
        · intro z hz
          by_cases hzx : z = x
          · subst hzx; left; simp [p', hax]
          · simpa [p', Function.update_of_ne hzx] using hinv.hpa z hz
        · intro z hz
          by_cases hzx : z = x
          · subst hzx; simp only [p', Function.update_self]; omega
          · simpa [p', Function.update_of_ne hzx] using hinv.hple z hz
      refine ⟨a, hinv', ?_, ?_⟩
      · have hsum_p : ∑ z ∈ V, res.1.p z = (∑ z ∈ V, st.p z) + 1 := by
          have hp'_eq : res.1.p = p' := by rw [hres_eq]
          rw [hp'_eq, ← Finset.add_sum_erase _ _ hxV, ← Finset.add_sum_erase V st.p hxV]
          have hrest : ∑ z ∈ V.erase x, p' z = ∑ z ∈ V.erase x, st.p z :=
            Finset.sum_congr rfl fun z hz ↦ Function.update_of_ne (Finset.ne_of_mem_erase hz) _ _
          rw [hrest]
          simp only [p', Function.update_self]
          omega
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_p]
        omega
      · rw [hstep_eq, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
        have hq : prog.countQueries oracle ≤
            if cand = [] then 0 else Nat.log 2 cand.length + 1 := by
          simpa [prog] using hfe.2
        have hcand_le : cand.length ≤ xs.length := List.length_filter_le _ _
        have hlog_le : Nat.log 2 cand.length ≤ Nat.log 2 xs.length :=
          Nat.log_mono_right hcand_le
        split_ifs at hq <;> omega

private theorem weightAdjLoop_spec
    {M₁ M₂ : Matroid α} {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    {xs : List α} {w w0₁ : α → β} {ε : β} {k : ℕ}
    (hV₁ : M₁.E = (xs.toFinset : Set α)) (hV₂ : M₂.E = (xs.toFinset : Set α))
    (hε : 0 < ε) :
    ∀ fuel st a, WeightAdjInv M₁ M₂ xs.toFinset w w0₁ ε k st a →
      2 * xs.toFinset.card * k - ∑ z ∈ xs.toFinset, (a z + st.p z) < fuel →
      let st' := (weightAdjLoop xs w ε k fuel st).eval oracle
      (∃ a' : α → ℕ, WeightAdjInv M₁ M₂ xs.toFinset w w0₁ ε k st' a' ∧
        ∀ x ∈ st'.S₁ \ st'.S₂, st'.p x = k) ∧
      (weightAdjLoop xs w ε k fuel st).countQueries oracle ≤
        (2 * xs.toFinset.card * k - ∑ z ∈ xs.toFinset, (a z + st.p z)) *
          (Nat.log 2 xs.length + 1) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hlt; omega
  | succ f ih =>
    intro st a hinv hlt
    have hstep := weightAdjStep_spec hM₁ hM₂ hV₁ hV₂ hε hinv
    set res := (weightAdjStep xs w ε k st).eval oracle
    have hpot_le : ∑ z ∈ xs.toFinset, (a z + st.p z) ≤ 2 * xs.toFinset.card * k := by
      have hterm : ∀ z ∈ xs.toFinset, a z + st.p z ≤ 2 * k := fun z hz ↦ by
        have := hinv.hale z hz; have := hinv.hple z hz; omega
      calc ∑ z ∈ xs.toFinset, (a z + st.p z)
          ≤ ∑ _z ∈ xs.toFinset, (2 * k) := Finset.sum_le_sum hterm
        _ = xs.toFinset.card * (2 * k) := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * xs.toFinset.card * k := by ring
    cases hcont : res.2 with
    | false =>
      obtain ⟨hsteq, hterm, hq0⟩ := hstep.1 hcont
      have heval : (weightAdjLoop xs w ε k (f + 1) st).eval oracle = st := by
        simp [weightAdjLoop, FreeM.eval_bind, res, hcont, hsteq]
      have hq : (weightAdjLoop xs w ε k (f + 1) st).countQueries oracle = 0 := by
        simp [weightAdjLoop, FreeM.countQueries_bind, res, hcont, hq0]
      rw [heval, hq]
      exact ⟨⟨a, hinv, hterm⟩, Nat.zero_le _⟩
    | true =>
      obtain ⟨a', hinv', hsum_inc, hq_step⟩ := hstep.2 hcont
      have hpot_le' : ∑ z ∈ xs.toFinset, (a' z + res.1.p z) ≤ 2 * xs.toFinset.card * k := by
        have hterm : ∀ z ∈ xs.toFinset, a' z + res.1.p z ≤ 2 * k := fun z hz ↦ by
          have := hinv'.hale z hz; have := hinv'.hple z hz; omega
        calc ∑ z ∈ xs.toFinset, (a' z + res.1.p z)
            ≤ ∑ _z ∈ xs.toFinset, (2 * k) := Finset.sum_le_sum hterm
          _ = xs.toFinset.card * (2 * k) := by rw [Finset.sum_const, smul_eq_mul]
          _ = 2 * xs.toFinset.card * k := by ring
      have hlt' : 2 * xs.toFinset.card * k - ∑ z ∈ xs.toFinset, (a' z + res.1.p z) < f := by
        omega
      obtain ⟨⟨a_end, hinv_end, hterm_end⟩, hq_rest⟩ := ih res.1 a' hinv' hlt'
      have heval : (weightAdjLoop xs w ε k (f + 1) st).eval oracle =
          (weightAdjLoop xs w ε k f res.1).eval oracle := by
        simp [weightAdjLoop, FreeM.eval_bind, res, hcont]
      have hq_eq : (weightAdjLoop xs w ε k (f + 1) st).countQueries oracle =
          (weightAdjStep xs w ε k st).countQueries oracle +
            (weightAdjLoop xs w ε k f res.1).countQueries oracle := by
        simp [weightAdjLoop, FreeM.countQueries_bind, res, hcont]
      rw [heval, hq_eq]
      refine ⟨⟨a_end, hinv_end, hterm_end⟩, ?_⟩
      have hrem : 2 * xs.toFinset.card * k - ∑ z ∈ xs.toFinset, (a z + st.p z) =
          (2 * xs.toFinset.card * k - ∑ z ∈ xs.toFinset, (a' z + res.1.p z)) + 1 := by omega
      rw [hrem, Nat.add_mul, one_mul]
      omega

/-- **Lemma 3.2 (`lemma:weight_adjustment`, `main.tex:426`)**: given a `2ε`-solution
`(w^{2ε}, S')` and `1 ≤ k`, `weightAdjustmentProg` returns an `ε`-partial-solution `(w^ε, S)`
with `|S₁ ∩ S₂| ≥ |S'| - 3 * |S'| / k` using at most
`2 * xs.length + 2 * xs.length * k * (Nat.log 2 xs.length + 1)` rank queries. -/
theorem lemma_weight_adjustment
    {M₁ M₂ : Matroid α} {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    {xs : List α} {S' : Finset α} {w w0₁ w0₂ : α → β} {ε : β} {k : ℕ}
    (hV₁ : M₁.E = (xs.toFinset : Set α)) (hV₂ : M₂.E = (xs.toFinset : Set α))
    (hε : 0 < ε) (hk : 1 ≤ k)
    (hsol0 : IsEpsSolution M₁ M₂ xs.toFinset w (2 • ε) w0₁ w0₂ S') :
    let st := (weightAdjustmentProg xs w w0₁ ε k).eval oracle
    IsEpsPartialSolution M₁ M₂ xs.toFinset w ε st.w₁ st.w₂ st.S₁ st.S₂ ∧
      (∑ x ∈ st.S₁ \ st.S₂, st.p x) ≤ 3 * S'.card ∧
      (st.S₁ \ st.S₂).card ≤ 3 * S'.card / k ∧
      S'.card - 3 * S'.card / k ≤ (st.S₁ ∩ st.S₂).card ∧
      (weightAdjustmentProg xs w w0₁ ε k).countQueries oracle ≤
        2 * xs.length + 2 * xs.length * k * (Nat.log 2 xs.length + 1) := by
  intro st
  set w₂₀ : α → β := fun x ↦ w x - w0₁ x + ε
  have hg₁ := lemma_greedy hM₁ w0₁ xs hV₁
  have hg₂ := lemma_greedy hM₂ w₂₀ xs hV₂
  set S₁₀ := (rankGreedyMaxBasis w0₁ xs).eval (RankPairQuery.left oracle)
  set S₂₀ := (rankGreedyMaxBasis w₂₀ xs).eval (RankPairQuery.right oracle)
  let st₀ : WeightAdjState α β := ⟨w0₁, w₂₀, S₁₀, S₂₀, fun _ ↦ 0⟩
  have hinv₀ : WeightAdjInv M₁ M₂ xs.toFinset w w0₁ ε k st₀ (fun _ ↦ 0) :=
    ⟨fun x _ ↦ by simp [st₀],
     fun x _ ↦ by simp [st₀, w₂₀],
     fun _ _ ↦ .inl rfl,
     fun _ _ ↦ Nat.zero_le k,
     fun _ _ ↦ Nat.zero_le k,
     fun _ _ ↦ rfl,
     hg₁.1, hg₂.1⟩
  have hsum₀ : ∑ z ∈ xs.toFinset, ((0 : ℕ) + st₀.p z) = 0 := by simp [st₀]
  have hcard_le : xs.toFinset.card ≤ xs.length := List.toFinset_card_le xs
  have hfuel : 2 * xs.toFinset.card * k - ∑ z ∈ xs.toFinset, ((0 : ℕ) + st₀.p z) <
      2 * xs.length * k + 1 := by
    rw [hsum₀, Nat.sub_zero]
    have : 2 * xs.toFinset.card * k ≤ 2 * xs.length * k := by
      exact Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hcard_le)
    omega
  obtain ⟨⟨a_end, hinv_end, hterm⟩, hq_loop⟩ := weightAdjLoop_spec hM₁ hM₂ hV₁ hV₂ hε
    (2 * xs.length * k + 1) st₀ (fun _ ↦ 0) hinv₀ hfuel
  have hst_eq : st = (weightAdjLoop xs w ε k (2 * xs.length * k + 1) st₀).eval oracle := by
    simp [st, weightAdjustmentProg, FreeM.eval_bind, st₀, S₁₀, S₂₀, w₂₀]
  have hpart : IsEpsPartialSolution M₁ M₂ xs.toFinset w ε st.w₁ st.w₂ st.S₁ st.S₂ := by
    rw [hst_eq]; exact hinv_end.isEpsPartialSolution hε.le
  have hp_w₁ : ∀ x ∈ xs.toFinset, (st.p x) • ε ≤ w0₁ x - st.w₁ x := by
    intro x hx
    rw [hst_eq, hinv_end.hw₁ x hx]
    have heq : w0₁ x - (w0₁ x - a_end x • ε) = a_end x • ε := by abel
    rw [heq]
    rcases hinv_end.hpa x hx with h | h
    · rw [h]
    · rw [h, add_nsmul, one_nsmul]; exact le_add_of_nonneg_right hε.le
  have hp_w₂ : ∀ x ∈ xs.toFinset, st.w₂ x = w x - w0₁ x + (st.p x + 1) • ε := fun x hx ↦ by
    rw [hst_eq]; exact hinv_end.hw₂ x hx
  have hp_s2 : ∀ x ∈ st.S₂ \ st.S₁, st.p x = 0 := fun x hx ↦ by
    rw [hst_eq] at hx ⊢; exact hinv_end.hp_s2 x hx
  have hp_term : ∀ x ∈ st.S₁ \ st.S₂, st.p x = k := fun x hx ↦ by
    rw [hst_eq] at hx ⊢; exact hterm x hx
  obtain ⟨hp_le, hdiff_le, hinter_ge⟩ :=
    lemma_large_intersection hV₁ hV₂ hε hk hsol0 hpart hp_w₁ hp_w₂ hp_s2 hp_term
  have hq_total : (weightAdjustmentProg xs w w0₁ ε k).countQueries oracle ≤
      2 * xs.length + 2 * xs.length * k * (Nat.log 2 xs.length + 1) := by
    have hq_eq : (weightAdjustmentProg xs w w0₁ ε k).countQueries oracle =
        xs.length + xs.length +
          (weightAdjLoop xs w ε k (2 * xs.length * k + 1) st₀).countQueries oracle := by
      simp [weightAdjustmentProg, FreeM.countQueries_bind, hg₁.2, hg₂.2, st₀, S₁₀, S₂₀, w₂₀,
        add_assoc]
    rw [hq_eq]
    rw [hsum₀, Nat.sub_zero] at hq_loop
    have hmul : 2 * xs.toFinset.card * k * (Nat.log 2 xs.length + 1) ≤
        2 * xs.length * k * (Nat.log 2 xs.length + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hcard_le))
    omega
  exact ⟨hpart, hp_le, hdiff_le, hinter_ge, hq_total⟩

end WeightAdjustmentCorrectness

/-! ### Counterexample to the intermediate `2r` bound in Lemma A.1 (`main.tex:920, 926`) -/

section TwoRCounterexample

private def pairIndep (u v : Fin 3) (I : Set (Fin 3)) : Prop := I = ∅ ∨ I = {u} ∨ I = {v}

private def pairMatroid (u v : Fin 3) (huv : u ≠ v) : Matroid (Fin 3) :=
  (IndepMatroid.ofFinitary (E := Set.univ) (Indep := pairIndep u v)
    (indep_empty := .inl rfl)
    (indep_subset := fun _ J hJ hIJ ↦ by
      rcases hJ with rfl | rfl | rfl
      · exact .inl (Set.subset_empty_iff.mp hIJ)
      · rcases Set.subset_singleton_iff_eq.mp hIJ with rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)
      · rcases Set.subset_singleton_iff_eq.mp hIJ with rfl | rfl
        · exact .inl rfl
        · exact .inr (.inr rfl))
    (indep_aug := fun I _ hI hInot hBmax ↦ by
      have hI0 : I = ∅ := by
        rcases hI with rfl | rfl | rfl
        · rfl
        · exfalso; apply hInot; refine ⟨.inr (.inl rfl), fun K hK hsub ↦ ?_⟩
          rcases hK with rfl | rfl | rfl
          · exact absurd (Set.subset_empty_iff.mp hsub) (Set.singleton_ne_empty u)
          · exact Set.Subset.rfl
          · exact absurd (by simpa using hsub (Set.mem_singleton u)) huv
        · exfalso; apply hInot; refine ⟨.inr (.inr rfl), fun K hK hsub ↦ ?_⟩
          rcases hK with rfl | rfl | rfl
          · exact absurd (Set.subset_empty_iff.mp hsub) (Set.singleton_ne_empty v)
          · exact absurd (by simpa using hsub (Set.mem_singleton v)) huv.symm
          · exact Set.Subset.rfl
      rcases hBmax.1 with rfl | rfl | rfl
      · exfalso
        have := hBmax.2 (y := {u}) (.inr (.inl rfl)) (Set.empty_subset _)
        exact absurd (Set.subset_empty_iff.mp this) (Set.singleton_ne_empty u)
      · exact ⟨u, ⟨Set.mem_singleton u, by simp [hI0]⟩, by simp [hI0, pairIndep]⟩
      · exact ⟨v, ⟨Set.mem_singleton v, by simp [hI0]⟩, by simp [hI0, pairIndep]⟩)
    (indep_compact := fun I h ↦ h I Set.Subset.rfl (Set.toFinite I))
    (subset_ground := fun _ _ ↦ Set.subset_univ _)).matroid

private def pairRk (u v : Fin 3) (S : Finset (Fin 3)) : ℕ := if u ∈ S ∨ v ∈ S then 1 else 0

private theorem pairRk_implements (u v : Fin 3) (huv : u ≠ v) :
    RankQuery.ImplementsMatroid (RankQuery.oracleOf (pairRk u v)) (pairMatroid u v huv) := by
  intro S
  change pairRk u v S = ((pairMatroid u v huv).eRk (S : Set (Fin 3))).toNat
  dsimp only [pairRk]
  have hle1 : (pairMatroid u v huv).eRk (S : Set (Fin 3)) ≤ 1 := by
    obtain ⟨I, hIS⟩ := (pairMatroid u v huv).exists_isBasis (S : Set (Fin 3)) (Set.subset_univ _)
    rw [← hIS.encard_eq_eRk]
    rcases hIS.indep with rfl | rfl | rfl <;> simp
  split_ifs with h
  · have hge1 : (1 : ℕ∞) ≤ (pairMatroid u v huv).eRk (S : Set (Fin 3)) := by
      rcases h with hu | hv
      · have hI : (pairMatroid u v huv).Indep ({u} : Set (Fin 3)) := .inr (.inl rfl)
        calc (1 : ℕ∞) = ({u} : Set (Fin 3)).encard := by simp
          _ = (pairMatroid u v huv).eRk ({u} : Set (Fin 3)) := hI.eRk_eq_encard.symm
          _ ≤ (pairMatroid u v huv).eRk (S : Set (Fin 3)) :=
              (pairMatroid u v huv).eRk_mono (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hu))
      · have hI : (pairMatroid u v huv).Indep ({v} : Set (Fin 3)) := .inr (.inr rfl)
        calc (1 : ℕ∞) = ({v} : Set (Fin 3)).encard := by simp
          _ = (pairMatroid u v huv).eRk ({v} : Set (Fin 3)) := hI.eRk_eq_encard.symm
          _ ≤ (pairMatroid u v huv).eRk (S : Set (Fin 3)) :=
              (pairMatroid u v huv).eRk_mono (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hv))
    rw [le_antisymm hle1 hge1]; rfl
  · obtain ⟨I, hIS⟩ := (pairMatroid u v huv).exists_isBasis (S : Set (Fin 3)) (Set.subset_univ _)
    rw [← hIS.encard_eq_eRk]
    rcases hIS.indep with rfl | rfl | rfl
    · simp
    · exact absurd (.inl (Finset.mem_coe.mp (hIS.subset (Set.mem_singleton u)))) h
    · exact absurd (.inr (Finset.mem_coe.mp (hIS.subset (Set.mem_singleton v)))) h

private abbrev ceMatroid₁ : Matroid (Fin 3) := pairMatroid 0 2 (by decide)
private abbrev ceMatroid₂ : Matroid (Fin 3) := pairMatroid 0 1 (by decide)
private abbrev ceRk₁ : Finset (Fin 3) → ℕ := pairRk 0 2
private abbrev ceRk₂ : Finset (Fin 3) → ℕ := pairRk 0 1

private theorem ceRk₁_implements :
    RankQuery.ImplementsMatroid (RankQuery.oracleOf ceRk₁) ceMatroid₁ :=
  pairRk_implements 0 2 (by decide)

private theorem ceRk₂_implements :
    RankQuery.ImplementsMatroid (RankQuery.oracleOf ceRk₂) ceMatroid₂ :=
  pairRk_implements 0 1 (by decide)

private theorem ce_findExchangeOut₁_0 (key : Fin 3 → OrderDual ℤ) :
    (findExchangeOut ({0} : Finset (Fin 3))
      ([0, 2, 1].filter fun z ↦ decide (z ∉ ({0} : Finset (Fin 3)))) 0 key).eval
      (RankQuery.oracleOf ceRk₁) = some 2 := by
  have hS : ceMatroid₁.Indep (({0} : Finset (Fin 3)) : Set (Fin 3)) :=
    .inr (.inl (by simp))
  have hspec := (lemma_find_exchange_out
    (bs := [0, 2, 1].filter fun z ↦ decide (z ∉ ({0} : Finset (Fin 3)))) (x := 0)
    ceRk₁_implements key hS (by decide)
    (fun _ _ ↦ Set.mem_univ _)
    (fun b hb ↦ by simpa using (List.mem_filter.mp hb).2)).1
  cases hres : (findExchangeOut ({0} : Finset (Fin 3))
      ([0, 2, 1].filter fun z ↦ decide (z ∉ ({0} : Finset (Fin 3)))) 0 key).eval
      (RankQuery.oracleOf ceRk₁) with
  | none =>
    rw [hres] at hspec
    have h2 : ceMatroid₁.Indep ((insert (2 : Fin 3) (({0} : Finset (Fin 3)).erase 0) :
        Finset (Fin 3)) : Set (Fin 3)) := .inr (.inr (by ext z; fin_cases z <;> simp))
    exact absurd h2 (hspec 2 (by decide))
  | some b =>
    rw [hres] at hspec
    obtain ⟨hbmem, hbind, -⟩ := hspec
    fin_cases b
    · simp at hbmem
    · rcases hbind with h | h | h
      · have h1 : (1 : Fin 3) ∈ (∅ : Set (Fin 3)) := h ▸ (by simp)
        cases h1
      · have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ (by simp)
        simp at h1
      · have h1 : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := h ▸ (by simp)
        simp at h1
    · rfl

private theorem ce_findExchangeOut₁_2 (key : Fin 3 → OrderDual ℤ) :
    (findExchangeOut ({2} : Finset (Fin 3))
      ([0, 2, 1].filter fun z ↦ decide (z ∉ ({2} : Finset (Fin 3)))) 2 key).eval
      (RankQuery.oracleOf ceRk₁) = some 0 := by
  have hS : ceMatroid₁.Indep (({2} : Finset (Fin 3)) : Set (Fin 3)) :=
    .inr (.inr (by simp))
  have hspec := (lemma_find_exchange_out
    (bs := [0, 2, 1].filter fun z ↦ decide (z ∉ ({2} : Finset (Fin 3)))) (x := 2)
    ceRk₁_implements key hS (by decide)
    (fun _ _ ↦ Set.mem_univ _)
    (fun b hb ↦ by simpa using (List.mem_filter.mp hb).2)).1
  cases hres : (findExchangeOut ({2} : Finset (Fin 3))
      ([0, 2, 1].filter fun z ↦ decide (z ∉ ({2} : Finset (Fin 3)))) 2 key).eval
      (RankQuery.oracleOf ceRk₁) with
  | none =>
    rw [hres] at hspec
    have h0 : ceMatroid₁.Indep ((insert (0 : Fin 3) (({2} : Finset (Fin 3)).erase 2) :
        Finset (Fin 3)) : Set (Fin 3)) := .inr (.inl (by ext z; fin_cases z <;> simp))
    exact absurd h0 (hspec 0 (by decide))
  | some b =>
    rw [hres] at hspec
    obtain ⟨hbmem, hbind, -⟩ := hspec
    fin_cases b
    · rfl
    · rcases hbind with h | h | h
      · have h1 : (1 : Fin 3) ∈ (∅ : Set (Fin 3)) := h ▸ (by simp)
        cases h1
      · have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ (by simp)
        simp at h1
      · have h1 : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := h ▸ (by simp)
        simp at h1
    · simp at hbmem

private theorem ce_findExchangeIn₂_0 (key : Fin 3 → ℤ) :
    (findExchangeIn ({1} : Finset (Fin 3))
      ([0, 2, 1].filter fun z ↦ decide (z ∈ ({1} : Finset (Fin 3)))) 0 key).eval
      (RankQuery.oracleOf ceRk₂) = some 1 := by
  have hS : ceMatroid₂.Indep (({1} : Finset (Fin 3)) : Set (Fin 3)) :=
    .inr (.inr (by simp))
  have hspec := (lemma_find_exchange_in
    (bs := [0, 2, 1].filter fun z ↦ decide (z ∈ ({1} : Finset (Fin 3))))
    ceRk₂_implements key hS (Set.mem_univ 0) (by decide)).1
  cases hres : (findExchangeIn ({1} : Finset (Fin 3))
      ([0, 2, 1].filter fun z ↦ decide (z ∈ ({1} : Finset (Fin 3)))) 0 key).eval
      (RankQuery.oracleOf ceRk₂) with
  | none =>
    rw [hres] at hspec
    have h0 : ceMatroid₂.Indep ((insert (0 : Fin 3) (({1} : Finset (Fin 3)).erase 1) :
        Finset (Fin 3)) : Set (Fin 3)) := .inr (.inl (by ext z; fin_cases z <;> simp))
    exact absurd h0 (hspec 1 (by decide))
  | some b =>
    rw [hres] at hspec
    obtain ⟨hbmem, -, -⟩ := hspec
    fin_cases b
    · simp at hbmem
    · rfl
    · simp at hbmem

private theorem ce_findExchangeIn₂_2 (key : Fin 3 → ℤ) :
    (findExchangeIn ({1} : Finset (Fin 3))
      ([0, 2, 1].filter fun z ↦ decide (z ∈ ({1} : Finset (Fin 3)))) 2 key).eval
      (RankQuery.oracleOf ceRk₂) = none := by
  have hS : ceMatroid₂.Indep (({1} : Finset (Fin 3)) : Set (Fin 3)) :=
    .inr (.inr (by simp))
  have hspec := (lemma_find_exchange_in
    (bs := [0, 2, 1].filter fun z ↦ decide (z ∈ ({1} : Finset (Fin 3))))
    ceRk₂_implements key hS (Set.mem_univ 2) (by decide)).1
  cases hres : (findExchangeIn ({1} : Finset (Fin 3))
      ([0, 2, 1].filter fun z ↦ decide (z ∈ ({1} : Finset (Fin 3)))) 2 key).eval
      (RankQuery.oracleOf ceRk₂) with
  | none => rfl
  | some b =>
    rw [hres] at hspec
    obtain ⟨hbmem, hbind, -⟩ := hspec
    fin_cases b
    · simp at hbmem
    · rcases hbind with h | h | h
      · have h2 : (2 : Fin 3) ∈ (∅ : Set (Fin 3)) := h ▸ (by simp)
        cases h2
      · have h2 : (2 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ (by simp)
        simp at h2
      · have h2 : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := h ▸ (by simp)
        simp at h2
    · simp at hbmem

/-- **Counterexample to the intermediate `p(S₁ \ S₂) ≤ 2r` bound in `main.tex:920, 926`**:
on two rank-`1` matroids on `Fin 3` (`ceMatroid₁` with bases `{0}, {2}` and `ceMatroid₂` with
bases `{0}, {1}`), with `w = 0`, `ε = 1`, `k = 3`, `w0₁ = (2, 0, 2)`, `w0₂ = (0, 0, 0)`, and
`2ε`-solution `S' = {0}`, the verbatim weight-adjustment procedure of `main.tex:443-467`
terminates with `S₁ = {2}`, `S₂ = {1}`, `p(S₁ \ S₂) = 3 = 3r > 2r`, and `|S₁ \ S₂| = 1 > 2r / k`.
Thus `3r` in `lemma_large_intersection` is sharp and the `2r` constant in `main.tex:920` fails. -/
theorem lemma_large_intersection_two_r_counterexample :
    ∃ (M₁ M₂ : Matroid (Fin 3)) (oracle : {ι : Type} → RankPairQuery (Fin 3) ι → ι)
      (S' : Finset (Fin 3)) (w w0₁ w0₂ : Fin 3 → ℤ),
      RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁ ∧
      RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂ ∧
      M₁.E = (([0, 2, 1] : List (Fin 3)).toFinset : Set (Fin 3)) ∧
      M₂.E = (([0, 2, 1] : List (Fin 3)).toFinset : Set (Fin 3)) ∧
      IsEpsSolution M₁ M₂ ([0, 2, 1] : List (Fin 3)).toFinset w (2 • (1 : ℤ)) w0₁ w0₂ S' ∧
      let st := (weightAdjustmentProg [0, 2, 1] w w0₁ (1 : ℤ) 3).eval oracle
      2 * S'.card < ∑ x ∈ st.S₁ \ st.S₂, st.p x ∧
        2 * S'.card / 3 < (st.S₁ \ st.S₂).card ∧
        ∑ x ∈ st.S₁ \ st.S₂, st.p x = 3 * S'.card := by
  let oracle : {ι : Type} → RankPairQuery (Fin 3) ι → ι :=
    RankPairQuery.pair (RankQuery.oracleOf ceRk₁) (RankQuery.oracleOf ceRk₂)
  let w : Fin 3 → ℤ := fun _ ↦ 0
  let w0₁ : Fin 3 → ℤ := fun i ↦ if i = 1 then 0 else 2
  let w0₂ : Fin 3 → ℤ := fun _ ↦ 0
  let S' : Finset (Fin 3) := {0}
  have hE₁ : ceMatroid₁.E = (([0, 2, 1] : List (Fin 3)).toFinset : Set (Fin 3)) := by
    have : ceMatroid₁.E = Set.univ := rfl
    rw [this]; ext x; fin_cases x <;> simp
  have hE₂ : ceMatroid₂.E = (([0, 2, 1] : List (Fin 3)).toFinset : Set (Fin 3)) := by
    have : ceMatroid₂.E = Set.univ := rfl
    rw [this]; ext x; fin_cases x <;> simp
  refine ⟨ceMatroid₁, ceMatroid₂, oracle, S', w, w0₁, w0₂, ceRk₁_implements, ceRk₂_implements,
    hE₁, hE₂, ?_, ?_⟩
  · refine isEpsSolution_iff.mpr (isEpsPartialSolution_iff.mpr
      ⟨isEpsSplitting_iff.mpr fun x _ ↦ ?_, ?_, ?_⟩)
    · fin_cases x <;> decide
    · have hbase₁ : ceMatroid₁.IsBase (S' : Set (Fin 3)) := by
        rw [Matroid.isBase_iff_maximal_indep]
        refine ⟨.inr (.inl (by simp [S'])), fun K hK hsub ↦ ?_⟩
        rcases hK with rfl | rfl | rfl
        · exfalso; have : (0 : Fin 3) ∈ (∅ : Set (Fin 3)) := hsub (by simp [S']); cases this
        · simp [S']
        · exfalso; have : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := hsub (by simp [S']); simp at this
      refine isMaxWeightBasis_iff.mpr ⟨hbase₁, fun R hR ↦ ?_⟩
      rcases hR.indep with h | h | h
      · exfalso
        have := (Matroid.isBase_iff_maximal_indep.mp hR).2 (.inr (.inl rfl))
          (h ▸ Set.empty_subset _)
        exact absurd (Set.subset_empty_iff.mp (h ▸ this)) (Set.singleton_ne_empty 0)
      · have hR0 : R = {0} := Finset.coe_inj.mp (by simpa using h)
        simp [hR0, S']
      · have hR2 : R = {2} := Finset.coe_inj.mp (by simpa using h)
        simp [hR2, S', w0₁]
    · have hbase₂ : ceMatroid₂.IsBase (S' : Set (Fin 3)) := by
        rw [Matroid.isBase_iff_maximal_indep]
        refine ⟨.inr (.inl (by simp [S'])), fun K hK hsub ↦ ?_⟩
        rcases hK with rfl | rfl | rfl
        · exfalso; have : (0 : Fin 3) ∈ (∅ : Set (Fin 3)) := hsub (by simp [S']); cases this
        · simp [S']
        · exfalso; have : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := hsub (by simp [S']); simp at this
      refine isMaxWeightBasis_iff.mpr ⟨hbase₂, fun R _ ↦ by simp [w0₂]⟩
  · -- Trace the exact 11-step execution of `weightAdjustmentProg [0, 2, 1] w w0₁ 1 3`.
    have hS₁₀ : (rankGreedyMaxBasis w0₁ [0, 2, 1]).eval (RankPairQuery.left oracle) = {0} := by
      rw [eval_rankGreedyMaxBasis, eval_matroidGreedyMaxBasis]
      unfold Cslib.Algorithms.Lean.Matroid.greedyMaxBasis
      have hpw : ([0, 2, 1] : List (Fin 3)).Pairwise (fun a b ↦ decide (w0₁ b ≤ w0₁ a)) := by
        decide
      rw [List.mergeSort_of_pairwise hpw]
      decide
    have hS₂₀ : (rankGreedyMaxBasis (fun x ↦ w x - w0₁ x + 1) [0, 2, 1]).eval
        (RankPairQuery.right oracle) = {1} := by
      have hg₂ := (lemma_greedy (oracle := RankPairQuery.right oracle) ceRk₂_implements
        (fun x ↦ w x - w0₁ x + 1) [0, 2, 1] hE₂).1
      rcases hg₂.indep with h | h | h
      · exfalso
        have := (Matroid.isBase_iff_maximal_indep.mp hg₂.isBase).2 (.inr (.inr rfl))
          (h ▸ Set.empty_subset _)
        exact absurd (Set.subset_empty_iff.mp (h ▸ this)) (Set.singleton_ne_empty 1)
      · exfalso
        have h0 : (rankGreedyMaxBasis (fun x ↦ w x - w0₁ x + 1) [0, 2, 1]).eval
            (RankPairQuery.right oracle) = {0} := Finset.coe_inj.mp (by simpa using h)
        have hb1 : ceMatroid₂.IsBase (({1} : Finset (Fin 3)) : Set (Fin 3)) := by
          rw [Matroid.isBase_iff_maximal_indep]
          refine ⟨.inr (.inr (by simp)), fun K hK hsub ↦ ?_⟩
          rcases hK with rfl | rfl | rfl
          · exfalso; have : (1 : Fin 3) ∈ (∅ : Set (Fin 3)) := hsub (by simp); cases this
          · exfalso; have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := hsub (by simp); simp at this
          · simp
        have hle := hg₂.sum_le hb1
        rw [h0] at hle
        simp [w, w0₁] at hle
      · exact Finset.coe_inj.mp (by simpa using h)
    let mkSt (a0 a2 b0 b2 : ℤ) (p0 p2 : ℕ) (S₁ : Finset (Fin 3)) : WeightAdjState (Fin 3) ℤ :=
      ⟨fun i ↦ if i = 0 then a0 else if i = 2 then a2 else 0,
       fun i ↦ if i = 0 then b0 else if i = 2 then b2 else 1,
       S₁, {1},
       fun i ↦ if i = 0 then p0 else if i = 2 then p2 else 0⟩
    have hstep_b1_0 : ∀ a0 a2 b0 b2 p0 p2,
        p0 < 3 → a0 + b0 = 1 →
        (weightAdjStep [0, 2, 1] w 1 3 (mkSt a0 a2 b0 b2 p0 p2 {0})).eval oracle =
          (mkSt (a0 - 1) a2 b0 b2 p0 p2 (if a0 - 1 < a2 then {2} else {0}), true) := by
      intro a0 a2 b0 b2 p0 p2 hp0 hsum
      have hfind : List.find? (fun x ↦ decide (x ∈ ({0} : Finset (Fin 3)) ∧
          x ∉ ({1} : Finset (Fin 3)) ∧ (mkSt a0 a2 b0 b2 p0 p2 {0}).p x < 3)) [0, 2, 1] =
          some 0 := by simp [mkSt, hp0]
      unfold weightAdjStep; rw [hfind]
      have hbr : (mkSt a0 a2 b0 b2 p0 p2 {0}).w₁ 0 + (mkSt a0 a2 b0 b2 p0 p2 {0}).w₂ 0 =
          w 0 + 1 := by simpa [mkSt, w] using hsum
      simp only [hbr, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure, RankPairQuery.eval_liftLeft]
      have hfe := ce_findExchangeOut₁_0 (fun z ↦ OrderDual.toDual
        (Function.update (mkSt a0 a2 b0 b2 p0 p2 {0}).w₁ 0
          ((mkSt a0 a2 b0 b2 p0 p2 {0}).w₁ 0 - 1) z))
      have hfe' : (findExchangeOut ({0} : Finset (Fin 3))
          ([0, 2, 1].filter fun z ↦ decide (z ∉ ({0} : Finset (Fin 3)))) 0 (fun z ↦ OrderDual.toDual
          (Function.update (mkSt a0 a2 b0 b2 p0 p2 {0}).w₁ 0
            ((mkSt a0 a2 b0 b2 p0 p2 {0}).w₁ 0 - 1) z))).eval
          (RankPairQuery.left oracle) = some 2 := hfe
      rw [hfe']
      simp only [mkSt, Function.update_self, Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
      congr 1; congr 1
      funext i; fin_cases i <;> simp
    have hstep_b1_2 : ∀ a0 a2 b0 b2 p0 p2,
        p2 < 3 → a2 + b2 = 1 →
        (weightAdjStep [0, 2, 1] w 1 3 (mkSt a0 a2 b0 b2 p0 p2 {2})).eval oracle =
          (mkSt a0 (a2 - 1) b0 b2 p0 p2 (if a2 - 1 < a0 then {0} else {2}), true) := by
      intro a0 a2 b0 b2 p0 p2 hp2 hsum
      have hfind : List.find? (fun x ↦ decide (x ∈ ({2} : Finset (Fin 3)) ∧
          x ∉ ({1} : Finset (Fin 3)) ∧ (mkSt a0 a2 b0 b2 p0 p2 {2}).p x < 3)) [0, 2, 1] =
          some 2 := by simp [mkSt, hp2]
      unfold weightAdjStep; rw [hfind]
      have hbr : (mkSt a0 a2 b0 b2 p0 p2 {2}).w₁ 2 + (mkSt a0 a2 b0 b2 p0 p2 {2}).w₂ 2 =
          w 2 + 1 := by simpa [mkSt, w] using hsum
      simp only [hbr, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure, RankPairQuery.eval_liftLeft]
      have hfe := ce_findExchangeOut₁_2 (fun z ↦ OrderDual.toDual
        (Function.update (mkSt a0 a2 b0 b2 p0 p2 {2}).w₁ 2
          ((mkSt a0 a2 b0 b2 p0 p2 {2}).w₁ 2 - 1) z))
      have hfe' : (findExchangeOut ({2} : Finset (Fin 3))
          ([0, 2, 1].filter fun z ↦ decide (z ∉ ({2} : Finset (Fin 3)))) 2 (fun z ↦ OrderDual.toDual
          (Function.update (mkSt a0 a2 b0 b2 p0 p2 {2}).w₁ 2
            ((mkSt a0 a2 b0 b2 p0 p2 {2}).w₁ 2 - 1) z))).eval
          (RankPairQuery.left oracle) = some 0 := hfe
      rw [hfe']
      simp only [mkSt, Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide)]
      congr 1; congr 1
      funext i; fin_cases i <;> simp
    have hstep_b2_0 : ∀ a0 a2 b0 b2 p0 p2,
        p0 < 3 → a0 + b0 ≠ 1 → b0 + 1 ≤ 1 →
        (weightAdjStep [0, 2, 1] w 1 3 (mkSt a0 a2 b0 b2 p0 p2 {0})).eval oracle =
          (mkSt a0 a2 (b0 + 1) b2 (p0 + 1) p2 {0}, true) := by
      intro a0 a2 b0 b2 p0 p2 hp0 hne hle
      have hfind : List.find? (fun x ↦ decide (x ∈ ({0} : Finset (Fin 3)) ∧
          x ∉ ({1} : Finset (Fin 3)) ∧ (mkSt a0 a2 b0 b2 p0 p2 {0}).p x < 3)) [0, 2, 1] =
          some 0 := by simp [mkSt, hp0]
      unfold weightAdjStep; rw [hfind]
      have hbr : ¬ ((mkSt a0 a2 b0 b2 p0 p2 {0}).w₁ 0 + (mkSt a0 a2 b0 b2 p0 p2 {0}).w₂ 0 =
          w 0 + 1) := by simpa [mkSt, w] using hne
      simp only [hbr, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure, RankPairQuery.eval_liftRight]
      have hfe := ce_findExchangeIn₂_0
        (Function.update (mkSt a0 a2 b0 b2 p0 p2 {0}).w₂ 0 ((mkSt a0 a2 b0 b2 p0 p2 {0}).w₂ 0 + 1))
      have hfe' : (findExchangeIn ({1} : Finset (Fin 3))
          ([0, 2, 1].filter fun z ↦ decide (z ∈ ({1} : Finset (Fin 3)))) 0
          (Function.update (mkSt a0 a2 b0 b2 p0 p2 {0}).w₂ 0
            ((mkSt a0 a2 b0 b2 p0 p2 {0}).w₂ 0 + 1))).eval
          (RankPairQuery.right oracle) = some 1 := hfe
      rw [hfe']
      have hnotlt : ¬ (1 < b0 + 1) := by omega
      have h1 : (if (1 : Fin 3) = 0 then b0 else if (1 : Fin 3) = 2 then b2 else 1) = 1 := rfl
      simp only [mkSt, Function.update_self,
        Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide), h1, hnotlt, ↓reduceIte]
      congr 1; congr 1
      · funext i; fin_cases i <;> simp
      · funext i; fin_cases i <;> simp
    have hstep_b2_2 : ∀ a0 a2 b0 b2 p0 p2,
        p2 < 3 → a2 + b2 ≠ 1 →
        (weightAdjStep [0, 2, 1] w 1 3 (mkSt a0 a2 b0 b2 p0 p2 {2})).eval oracle =
          (mkSt a0 a2 b0 (b2 + 1) p0 (p2 + 1) {2}, true) := by
      intro a0 a2 b0 b2 p0 p2 hp2 hne
      have hfind : List.find? (fun x ↦ decide (x ∈ ({2} : Finset (Fin 3)) ∧
          x ∉ ({1} : Finset (Fin 3)) ∧ (mkSt a0 a2 b0 b2 p0 p2 {2}).p x < 3)) [0, 2, 1] =
          some 2 := by simp [mkSt, hp2]
      unfold weightAdjStep; rw [hfind]
      have hbr : ¬ ((mkSt a0 a2 b0 b2 p0 p2 {2}).w₁ 2 + (mkSt a0 a2 b0 b2 p0 p2 {2}).w₂ 2 =
          w 2 + 1) := by simpa [mkSt, w] using hne
      simp only [hbr, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure, RankPairQuery.eval_liftRight]
      have hfe := ce_findExchangeIn₂_2
        (Function.update (mkSt a0 a2 b0 b2 p0 p2 {2}).w₂ 2 ((mkSt a0 a2 b0 b2 p0 p2 {2}).w₂ 2 + 1))
      have hfe' : (findExchangeIn ({1} : Finset (Fin 3))
          ([0, 2, 1].filter fun z ↦ decide (z ∈ ({1} : Finset (Fin 3)))) 2
          (Function.update (mkSt a0 a2 b0 b2 p0 p2 {2}).w₂ 2
            ((mkSt a0 a2 b0 b2 p0 p2 {2}).w₂ 2 + 1))).eval
          (RankPairQuery.right oracle) = none := hfe
      rw [hfe']
      congr 1; congr 1
      · funext i; fin_cases i <;> simp [mkSt]
      · funext i; fin_cases i <;> simp [mkSt]
    have hstep_done : ∀ a0 a2 b0 b2 p0,
        (weightAdjStep [0, 2, 1] w 1 3 (mkSt a0 a2 b0 b2 p0 3 {2})).eval oracle =
          (mkSt a0 a2 b0 b2 p0 3 {2}, false) := by
      intro a0 a2 b0 b2 p0
      have hfind : List.find? (fun x ↦ decide (x ∈ ({2} : Finset (Fin 3)) ∧
          x ∉ ({1} : Finset (Fin 3)) ∧ (mkSt a0 a2 b0 b2 p0 3 {2}).p x < 3)) [0, 2, 1] = none := by
        simp [mkSt]
      unfold weightAdjStep; rw [hfind]; rfl
    have hst₀_eq :
        WeightAdjState.mk w0₁ (fun x ↦ w x - w0₁ x + 1) {0} {1} (fun _ ↦ 0) =
          mkSt 2 2 (-1) (-1) 0 0 {0} := by
      congr 1
      · funext i; fin_cases i <;> decide
      · funext i; fin_cases i <;> decide
      · funext i; fin_cases i <;> decide
    have hloop_step : ∀ n st st',
        (weightAdjStep [0, 2, 1] w 1 3 st).eval oracle = (st', true) →
        (weightAdjLoop [0, 2, 1] w 1 3 (n + 1) st).eval oracle =
          (weightAdjLoop [0, 2, 1] w 1 3 n st').eval oracle := by
      intro n st st' h; simp [weightAdjLoop, FreeM.eval_bind, h]
    have hloop_stop : ∀ n st,
        (weightAdjStep [0, 2, 1] w 1 3 st).eval oracle = (st, false) →
        (weightAdjLoop [0, 2, 1] w 1 3 (n + 1) st).eval oracle = st := by
      intro n st h; simp [weightAdjLoop, FreeM.eval_bind, h]
    have hfinal : (weightAdjustmentProg [0, 2, 1] w w0₁ (1 : ℤ) 3).eval oracle =
        mkSt (-1) (-1) 1 2 2 3 {2} := by
      simp only [weightAdjustmentProg, FreeM.eval_bind, RankPairQuery.eval_liftLeft,
        RankPairQuery.eval_liftRight, hS₁₀, hS₂₀, hst₀_eq]
      change (weightAdjLoop [0, 2, 1] w 1 3 19 (mkSt 2 2 (-1) (-1) 0 0 {0})).eval oracle = _
      rw [hloop_step _ _ _ (by simpa using hstep_b1_0 2 2 (-1) (-1) 0 0 (by omega) (by omega))]
      rw [hloop_step _ _ _ (by simpa using hstep_b1_2 1 2 (-1) (-1) 0 0 (by omega) (by omega))]
      rw [hloop_step _ _ _ (by simpa using hstep_b2_2 1 1 (-1) (-1) 0 0 (by omega) (by omega))]
      rw [hloop_step _ _ _ (by simpa using hstep_b1_2 1 1 (-1) 0 0 1 (by omega) (by omega))]
      rw [hloop_step _ _ _
        (by simpa using hstep_b2_0 1 0 (-1) 0 0 1 (by omega) (by omega) (by omega))]
      rw [hloop_step _ _ _ (by simpa using hstep_b1_0 1 0 0 0 1 1 (by omega) (by omega))]
      rw [hloop_step _ _ _
        (by simpa using hstep_b2_0 0 0 0 0 1 1 (by omega) (by omega) (by omega))]
      rw [hloop_step _ _ _ (by simpa using hstep_b1_0 0 0 1 0 2 1 (by omega) (by omega))]
      rw [hloop_step _ _ _ (by simpa using hstep_b2_2 (-1) 0 1 0 2 1 (by omega) (by omega))]
      rw [hloop_step _ _ _ (by simpa using hstep_b1_2 (-1) 0 1 1 2 2 (by omega) (by omega))]
      rw [hloop_step _ _ _ (by simpa using hstep_b2_2 (-1) (-1) 1 1 2 2 (by omega) (by omega))]
      exact hloop_stop _ _ (hstep_done (-1) (-1) 1 2 2)
    dsimp only
    rw [hfinal]
    have hsdiff : ({2} : Finset (Fin 3)) \ {1} = {2} := by decide
    simp only [mkSt, S', hsdiff, Finset.card_singleton, Finset.sum_singleton]
    decide

end TwoRCounterexample

end Papers.arxiv_2212_00508
