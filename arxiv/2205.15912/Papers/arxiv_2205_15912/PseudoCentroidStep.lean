module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Roychoudhury, Jatin Yadav,
   "Efficient Algorithms for Sorting in Trees", arXiv:2205.15912,
   https://arxiv.org/abs/2205.15912. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15912.NaiveAlgorithm
public import Papers.arxiv_2205_15912.ProbBounds

import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 1a): Deterministic Step and Sampling Helpers for `GET-PSEUDO-CENTROID`

This module provides the deterministic single-iteration body and structural analysis of Algorithm
`GET-PSEUDO-CENTROID` (Section 5, L362–L415) of *Efficient Algorithms for Sorting in Trees*
(`arXiv:2205.15912`):

- **`prod3PMF`**, **`sampleProb`**, **`sum_pi_coin_comp_emb`**: three-way product PMF,
  `p = 1 / log n` sampling probability, and marginal projection of i.i.d. `coin p` trials along
  injective embeddings.
- **`selectMask`**, **`filterBetweenProg`**, **`estSizeGe`**: mask filtering, interval filtering
  `L = {z_i} ∪ {u ∈ Y | z_i ≻ u ≻ z_{i+1}}`, and estimated-size predicate `S'_j ≥ n / 2 - 1 / p`.
- **`getPseudoCentroidStepProg`** and **`getPseudoCentroidStepProg_analysis`**: exact equivalence
  of the two-phase binary search on `(Z, L)` with direct binary search on sorted `Y`, together with
  the gap-length upper bound on `|L|` and exact per-sample time bound.
-/

public section

namespace Papers.arxiv_2205_15912

open scoped ENNReal BigOperators unitInterval
open Cslib Cslib.Probability.PMF

/-! ## 1. Product Sampling, Marginal Projection, and List Helpers -/

section Helpers

/-- Three-way independent product distribution on `α × β × γ`. -/
noncomputable def prod3PMF {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF α) (ν : PMF β) (ξ : PMF γ) : PMF (α × β × γ) :=
  PMF.ofFintype (fun t ↦ μ t.1 * ν t.2.1 * ξ t.2.2) (by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum]
    have hξ : ∑ c : γ, ξ c = 1 := by simpa [tsum_fintype] using ξ.tsum_coe
    have hν : ∑ b : β, ν b = 1 := by simpa [tsum_fintype] using ν.tsum_coe
    have hμ : ∑ a : α, μ a = 1 := by simpa [tsum_fintype] using μ.tsum_coe
    simp only [hξ, mul_one]
    simp_rw [← Finset.mul_sum, hν, mul_one]
    exact hμ)

theorem prod3PMF_apply {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF α) (ν : PMF β) (ξ : PMF γ) (t : α × β × γ) :
    prod3PMF μ ν ξ t = μ t.1 * ν t.2.1 * ξ t.2.2 := by
  simp [prod3PMF]

/-- Sampling probability `p = 1 / Real.log n` for `n ≥ pseudoCentroidThreshold` (and `1 / 2`
otherwise, where `GET-PSEUDO-CENTROID` falls back to `GET-CENTROID`). -/
noncomputable def sampleProb (n : ℕ) : I :=
  if h : pseudoCentroidThreshold ≤ n then
    ⟨1 / Real.log (n : ℝ), by
      have hlog := two_le_log_of_ge_threshold h
      constructor
      · positivity
      · rw [div_le_one (by linarith)]; linarith⟩
  else
    ⟨1 / 2, by norm_num⟩

theorem sampleProb_val {n : ℕ} (hn : pseudoCentroidThreshold ≤ n) :
    (sampleProb n : ℝ) = 1 / Real.log (n : ℝ) := by
  simp [sampleProb, hn]

theorem sampleProb_pos (n : ℕ) : 0 < (sampleProb n : ℝ) := by
  unfold sampleProb
  split_ifs with h
  · have hlog := two_le_log_of_ge_threshold h
    positivity
  · norm_num

theorem sampleProb_le_half (n : ℕ) : (sampleProb n : ℝ) ≤ 1 / 2 := by
  unfold sampleProb
  split_ifs with h
  · have hlog := two_le_log_of_ge_threshold h
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · norm_num

/-- Marginal projection of i.i.d. `coin p` trials along any injective embedding `emb : ι ↪ κ`. -/
theorem sum_pi_coin_comp_emb {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (emb : ι ↪ κ) (p : I) (g : (ι → Bool) → ℝ) :
    (∑ v : κ → Bool, ((pi fun _ : κ ↦ coin p) v).toReal * g (fun i ↦ v (emb i))) =
      ∑ w : ι → Bool, ((pi fun _ : ι ↦ coin p) w).toReal * g w := by
  classical
  let comp := {k : κ // k ∉ Set.range emb}
  let eSum : κ ≃ ι ⊕ comp :=
    { toFun := fun k ↦
        if h : ∃ i : ι, emb i = k then Sum.inl h.choose
        else Sum.inr ⟨k, fun ⟨i, hi⟩ ↦ h ⟨i, hi⟩⟩
      invFun := Sum.elim emb Subtype.val
      left_inv := fun k ↦ by
        by_cases h : ∃ i : ι, emb i = k
        · simp [h, h.choose_spec]
        · simp [h]
      right_inv := fun s ↦ by
        cases s with
        | inl i =>
          have h : ∃ j : ι, emb j = emb i := ⟨i, rfl⟩
          change (if h' : ∃ j : ι, emb j = emb i then Sum.inl h'.choose else _) = Sum.inl i
          rw [dite_eq_left h]
          exact congrArg Sum.inl (emb.injective h.choose_spec)
        | inr c =>
          have h : ¬ ∃ j : ι, emb j = c.1 := fun ⟨j, hj⟩ ↦ c.2 ⟨j, hj⟩
          simp [h] }
  let eFun : (κ → Bool) ≃ (ι → Bool) × (comp → Bool) :=
    { toFun := fun v ↦ (fun i ↦ v (emb i), fun c ↦ v c.1)
      invFun := fun vw k ↦ (eSum k).elim vw.1 vw.2
      left_inv := fun v ↦ by
        funext k
        by_cases h : ∃ i : ι, emb i = k
        · simp [eSum, h, h.choose_spec]
        · simp [eSum, h]
      right_inv := fun ⟨w, u⟩ ↦ by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun c ↦ ?_)
        · have h : ∃ j : ι, emb j = emb i := ⟨i, rfl⟩
          change Sum.elim w u (if h' : ∃ j : ι, emb j = emb i then Sum.inl h'.choose else _) = w i
          rw [dite_eq_left h, Sum.elim_inl]
          exact congrArg w (emb.injective h.choose_spec)
        · have h : ¬ ∃ j : ι, emb j = c.1 := fun ⟨j, hj⟩ ↦ c.2 ⟨j, hj⟩
          change Sum.elim w u (if h' : ∃ j : ι, emb j = c.1 then _ else Sum.inr ⟨c.1, _⟩) = u c
          rw [dite_eq_right h, Sum.elim_inr] }
  have hpi_factor : ∀ v : κ → Bool,
      ((pi fun _ : κ ↦ coin p) v).toReal =
        ((pi fun _ : ι ↦ coin p) (eFun v).1).toReal *
          ((pi fun _ : comp ↦ coin p) (eFun v).2).toReal := by
    intro v
    simp only [pi_apply, ENNReal.toReal_prod]
    have hsum_prod : (∏ s : ι ⊕ comp, ((coin p) (Sum.elim (eFun v).1 (eFun v).2 s)).toReal) =
        (∏ i : ι, ((coin p) ((eFun v).1 i)).toReal) *
          (∏ c : comp, ((coin p) ((eFun v).2 c)).toReal) :=
      Fintype.prod_sum_type _
    rw [← hsum_prod]
    refine Fintype.prod_equiv eSum _ _ fun k ↦ ?_
    by_cases h : ∃ i : ι, emb i = k
    · simp only [eSum, Equiv.coe_fn_mk, dite_eq_left h, Sum.elim_inl, eFun, h.choose_spec]
    · simp only [eSum, Equiv.coe_fn_mk, dite_eq_right h, Sum.elim_inr, eFun]
  rw [Fintype.sum_equiv eFun (fun v ↦ ((pi fun _ : κ ↦ coin p) v).toReal * g (fun i ↦ v (emb i)))
    (fun wu ↦ ((pi fun _ : ι ↦ coin p) wu.1).toReal *
      ((pi fun _ : comp ↦ coin p) wu.2).toReal * g wu.1)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hrearr : (∑ u : comp → Bool,
        ((pi fun _ : ι ↦ coin p) w).toReal * ((pi fun _ : comp ↦ coin p) u).toReal * g w) =
        ((pi fun _ : ι ↦ coin p) w).toReal * g w *
          ∑ u : comp → Bool, ((pi fun _ : comp ↦ coin p) u).toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hrearr, sum_toReal, mul_one]
  · intro v
    rw [hpi_factor v]
    rfl

/-- Convert `PMF.toOuterMeasure` on a finite type to an explicit indicator sum in `ℝ`. -/
theorem toOuterMeasure_toReal_eq_sum {ι : Type*} [Fintype ι] (μ : PMF ι)
    (P : ι → Prop) [DecidablePred P] :
    (μ.toOuterMeasure {x | P x}).toReal = ∑ x : ι, if P x then (μ x).toReal else 0 := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum (fun x _ ↦ by
    simp only [Set.indicator_apply]
    split_ifs
    · exact PMF.apply_ne_top μ x
    · exact ENNReal.zero_ne_top)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : P x <;> simp [hx]

/-- Filter elements of `xs` selected by a boolean mask `mask : Fin xs.length → Bool`. -/
def selectMask {α : Type} (xs : List α) (mask : Fin xs.length → Bool) : List α :=
  ((List.finRange xs.length).filter fun i ↦ mask i).map fun i ↦ xs[i.1]'i.2

theorem nodup_selectMask {α : Type} {xs : List α} (hnd : xs.Nodup)
    (mask : Fin xs.length → Bool) : (selectMask xs mask).Nodup := by
  unfold selectMask
  refine List.Nodup.map ?_ ((List.nodup_finRange xs.length).filter _)
  intro i j hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)

theorem mem_selectMask {α : Type} (xs : List α) (mask : Fin xs.length → Bool) (y : α) :
    y ∈ selectMask xs mask ↔ ∃ i : Fin xs.length, mask i = true ∧ xs[i.1]'i.2 = y := by
  simp only [selectMask, List.mem_map, List.mem_filter, List.mem_finRange, true_and]

theorem length_selectMask {α : Type} (xs : List α) (mask : Fin xs.length → Bool) :
    (selectMask xs mask).length =
      (Finset.univ.filter fun i : Fin xs.length ↦ mask i = true).card := by
  unfold selectMask
  rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange xs.length).filter _)]
  congr 1
  ext i
  simp

/-- Collect `hi` together with all elements `u ∈ ys` satisfying `hi > u` and (when `lo = some b`)
`u > b`, implementing Lines 399–405 of `GET-PSEUDO-CENTROID` in at most `2 * ys.length` time. -/
def filterBetweenProg {α : Type} (hi : α) (lo : Option α) (ys : List α) :
    FreeM (TimedCompQuery α) (List α) := do
  let rec go : List α → FreeM (TimedCompQuery α) (List α)
    | [] => pure []
    | u :: us => do
      let r1 ← TimedCompQuery.ask hi u
      let keep ←
        match lo with
        | none => pure (r1 == CompResult.gt)
        | some b => do
          let r2 ← TimedCompQuery.ask u b
          pure ((r1 == CompResult.gt) && (r2 == CompResult.gt))
      let rest ← go us
      pure (if keep then u :: rest else rest)
  let middle ← go ys
  pure (hi :: middle)

theorem timedTimeCost_filterBetweenProg_le {α : Type} (O : α → α → CompResult)
    (hi : α) (lo : Option α) (ys : List α) :
    timedTimeCost O (filterBetweenProg hi lo ys) ≤ 2 * ys.length := by
  simp only [filterBetweenProg, timedTimeCost_bind, timedTimeCost_pure, add_zero]
  induction ys with
  | nil => simp [filterBetweenProg.go]
  | cons u us ih =>
    simp only [filterBetweenProg.go, timedTimeCost_bind, timedTimeCost_ask, List.length_cons]
    cases lo with
    | none =>
      simp only [timedTimeCost_pure, timedTimeCost_bind, add_zero]
      omega
    | some b =>
      simp only [timedTimeCost_bind, timedTimeCost_ask, timedTimeCost_pure, add_zero]
      omega

theorem eval_filterBetweenProg_mem {α : Type} [PartialOrder α] [DecidableLT α]
    (hi : α) (lo : Option α) (ys : List α) (u : α) :
    u ∈ (filterBetweenProg hi lo ys).eval (TimedCompQuery.oracleOf compOracleFn) ↔
      u = hi ∨ (u ∈ ys ∧ u < hi ∧ ∀ b, lo = some b → b < u) := by
  have hgo : ∀ zs : List α,
      u ∈ (filterBetweenProg.go hi lo zs).eval (TimedCompQuery.oracleOf compOracleFn) ↔
        u ∈ zs ∧ u < hi ∧ ∀ b, lo = some b → b < u := by
    intro zs
    induction zs with
    | nil => simp [filterBetweenProg.go]
    | cons y zs ih =>
      simp only [filterBetweenProg.go, FreeM.eval_bind, eval_ask]
      cases lo with
      | none =>
        simp only [FreeM.eval_pure, FreeM.eval_bind]
        by_cases h1 : (compOracleFn hi y == CompResult.gt) = true
        · have hyhi : y < hi := (compOracleFn_gt_iff (a := hi) (b := y)).mp (beq_iff_eq.mp h1)
          simp only [h1, ↓reduceIte, List.mem_cons, ih, reduceCtorEq, false_imp_iff,
            implies_true, and_true]
          constructor
          · rintro (rfl | ⟨hmem, hlt⟩)
            · exact ⟨Or.inl rfl, hyhi⟩
            · exact ⟨Or.inr hmem, hlt⟩
          · rintro ⟨rfl | hmem, hlt⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hmem, hlt⟩
        · have hnot : ¬ y < hi := fun hlt ↦
            h1 (beq_iff_eq.mpr ((compOracleFn_gt_iff (a := hi) (b := y)).mpr hlt))
          simp only [h1, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons, reduceCtorEq,
            false_imp_iff, implies_true, and_true]
          constructor
          · intro ⟨hmem, hlt⟩; exact ⟨Or.inr hmem, hlt⟩
          · rintro ⟨rfl | hmem, hlt⟩
            · exact absurd hlt hnot
            · exact ⟨hmem, hlt⟩
      | some b =>
        simp only [FreeM.eval_bind, eval_ask, FreeM.eval_pure]
        by_cases h1 : ((compOracleFn hi y == CompResult.gt) &&
            (compOracleFn y b == CompResult.gt)) = true
        · have h1' : y < hi ∧ b < y := by
            rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, compOracleFn_gt_iff,
              compOracleFn_gt_iff] at h1
            exact h1
          simp only [h1, ↓reduceIte, List.mem_cons, ih, Option.some.injEq]
          constructor
          · rintro (rfl | ⟨hmem, hlt1, hlt2⟩)
            · exact ⟨Or.inl rfl, h1'.1, fun b' hb' ↦ hb' ▸ h1'.2⟩
            · exact ⟨Or.inr hmem, hlt1, hlt2⟩
          · rintro ⟨rfl | hmem, hlt1, hlt2⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hmem, hlt1, hlt2⟩
        · have hnot : ¬ (y < hi ∧ b < y) := by
            intro ⟨h1', h2'⟩
            apply h1
            rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, compOracleFn_gt_iff,
              compOracleFn_gt_iff]
            exact ⟨h1', h2'⟩
          simp only [h1, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons, Option.some.injEq]
          constructor
          · intro ⟨hmem, hlt1, hlt2⟩; exact ⟨Or.inr hmem, hlt1, hlt2⟩
          · rintro ⟨rfl | hmem, hlt1, hlt2⟩
            · exact absurd ⟨hlt1, hlt2 b rfl⟩ hnot
            · exact ⟨hmem, hlt1, hlt2⟩
  simp only [filterBetweenProg, FreeM.eval_bind, FreeM.eval_pure, List.mem_cons, hgo]

theorem nodup_eval_filterBetweenProg {α : Type} [PartialOrder α] [DecidableLT α]
    (hi : α) (lo : Option α) {ys : List α} (hnd : ys.Nodup) :
    ((filterBetweenProg hi lo ys).eval (TimedCompQuery.oracleOf compOracleFn)).Nodup := by
  have hgo : ∀ zs : List α, zs.Nodup →
      ((filterBetweenProg.go hi lo zs).eval (TimedCompQuery.oracleOf compOracleFn)).Nodup ∧
      ∀ u ∈ (filterBetweenProg.go hi lo zs).eval (TimedCompQuery.oracleOf compOracleFn),
        u ∈ zs ∧ u < hi := by
    intro zs
    induction zs with
    | nil => intro _; simp [filterBetweenProg.go]
    | cons y zs ih =>
      intro hnd'
      rw [List.nodup_cons] at hnd'
      obtain ⟨ihNd, ihMem⟩ := ih hnd'.2
      simp only [filterBetweenProg.go, FreeM.eval_bind, eval_ask]
      cases lo with
      | none =>
        simp only [FreeM.eval_pure, FreeM.eval_bind]
        by_cases h1 : (compOracleFn hi y == CompResult.gt) = true
        · have hyhi : y < hi := (compOracleFn_gt_iff (a := hi) (b := y)).mp (beq_iff_eq.mp h1)
          simp only [h1, ↓reduceIte, List.nodup_cons, List.mem_cons]
          refine ⟨⟨fun hm ↦ hnd'.1 (ihMem y hm).1, ihNd⟩, fun u hu ↦ ?_⟩
          rcases hu with rfl | hu'
          · exact ⟨Or.inl rfl, hyhi⟩
          · exact ⟨Or.inr (ihMem u hu').1, (ihMem u hu').2⟩
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ihNd, fun u hu ↦ ⟨List.mem_cons_of_mem y (ihMem u hu).1, (ihMem u hu).2⟩⟩
      | some b =>
        simp only [FreeM.eval_bind, eval_ask, FreeM.eval_pure]
        by_cases h1 : ((compOracleFn hi y == CompResult.gt) &&
            (compOracleFn y b == CompResult.gt)) = true
        · have hyhi : y < hi :=
            (compOracleFn_gt_iff (a := hi) (b := y)).mp
              (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).1)
          simp only [h1, ↓reduceIte, List.nodup_cons, List.mem_cons]
          refine ⟨⟨fun hm ↦ hnd'.1 (ihMem y hm).1, ihNd⟩, fun u hu ↦ ?_⟩
          rcases hu with rfl | hu'
          · exact ⟨Or.inl rfl, hyhi⟩
          · exact ⟨Or.inr (ihMem u hu').1, (ihMem u hu').2⟩
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ihNd, fun u hu ↦ ⟨List.mem_cons_of_mem y (ihMem u hu).1, (ihMem u hu).2⟩⟩
  obtain ⟨hndM, hmemM⟩ := hgo ys hnd
  simp only [filterBetweenProg, FreeM.eval_bind, FreeM.eval_pure, List.nodup_cons]
  exact ⟨fun hm ↦ lt_irrefl hi (hmemM hi hm).2, hndM⟩

/-- Threshold predicate `S'_j ≥ n / 2 - 1 / p` for sampled subtree size `f = F'_j`
(Section 5, L394–L409). -/
noncomputable def estSizeGe (n : ℕ) (p : ℝ) (f : ℕ) : Bool :=
  @decide ((n : ℝ) / 2 - 1 / p ≤ (f : ℝ) / p) (Classical.propDecidable _)

theorem estSizeGe_eq_true_iff (n : ℕ) (p : ℝ) (f : ℕ) :
    estSizeGe n p f = true ↔ (n : ℝ) / 2 - 1 / p ≤ (f : ℝ) / p := by
  unfold estSizeGe
  simp only [decide_eq_true_eq]

theorem estSizeGe_mono {n : ℕ} {p : ℝ} (hp : 0 < p) {f₁ f₂ : ℕ} (hle : f₁ ≤ f₂)
    (h1 : estSizeGe n p f₁ = true) : estSizeGe n p f₂ = true := by
  rw [estSizeGe_eq_true_iff] at h1 ⊢
  exact h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hle) hp.le)

end Helpers

/-! ## 2. Deterministic Body of `GET-PSEUDO-CENTROID` and Structural Analysis -/

section PseudoCentroidStep

/-- Two-phase binary search stage of `GET-PSEUDO-CENTROID` (Lines 396–412) once `V`, `Y`, and
`Zsorted` have been constructed. -/
noncomputable def getPseudoCentroidSearchProg {α : Type} [DecidableEq α]
    (xs V Y Zsorted : List α) (x : α) (p : ℝ) : FreeM (TimedCompQuery α) (α × Bool) :=
  if hZ : 0 < Zsorted.length then do
    let f0 ← countSubtreeInProg Zsorted[0] V
    if estSizeGe xs.length p f0 then do
      let askZ : ℕ → FreeM (TimedCompQuery α) Bool := fun j ↦
        if hj : j < Zsorted.length then do
          let f ← countSubtreeInProg Zsorted[j] V
          pure (estSizeGe xs.length p f)
        else pure false
      let i ← lastIndexTrueProg askZ Zsorted.length
      if hi : i < Zsorted.length then do
        let lo : Option α := if hhi : i + 1 < Zsorted.length then some Zsorted[i + 1] else none
        let L ← filterBetweenProg Zsorted[i] lo Y
        let Lsorted ← sortChainDescProg L
        let askL : ℕ → FreeM (TimedCompQuery α) Bool := fun j ↦
          if hj : j < Lsorted.length then do
            let f ← countSubtreeInProg Lsorted[j] V
            pure (estSizeGe xs.length p f)
          else pure false
        let j ← lastIndexTrueProg askL Lsorted.length
        let t := if hj : j < Lsorted.length then Lsorted[j] else x
        let ok ← isPseudoCentroidProg xs t
        pure (t, ok)
      else do
        let ok ← isPseudoCentroidProg xs x
        pure (x, ok)
    else do
      let ok ← isPseudoCentroidProg xs x
      pure (x, ok)
  else do
    let ok ← isPseudoCentroidProg xs x
    pure (x, ok)

/-- Deterministic body of one iteration of `GET-PSEUDO-CENTROID` (Section 5, L373–L412) given
independent random draws `(v, idxX, z)` (`V ⊆ xs`, `x = xs[idxX]`, and `Z ⊆ Y`). -/
noncomputable def getPseudoCentroidStepProg {α : Type} [DecidableEq α] (xs : List α)
    (v : Fin xs.length → Bool) (idxX : Fin xs.length) (z : Fin xs.length → Bool) :
    FreeM (TimedCompQuery α) (α × Bool) := do
  let p : ℝ := (sampleProb xs.length : ℝ)
  TimedCompQuery.ticks xs.length
  let V := selectMask xs v
  let x := xs[idxX.1]'idxX.2
  let ancPair ← partitionAncestorsProg x xs
  let Y := ancPair.1
  let oroot ← getRootProg xs
  TimedCompQuery.ticks xs.length
  let Z := selectMask xs fun i ↦
    decide (xs[i.1]'i.2 ∈ Y ∧ (oroot == some (xs[i.1]'i.2) || z i) = true)
  let Zsorted ← sortChainDescProg Z
  getPseudoCentroidSearchProg xs V Y Zsorted x p

/-- Structural analysis of one deterministic step `getPseudoCentroidStepProg xs v idxX z`:
exact equivalence with direct binary search on `Ysorted`, gap-size upper bound on `|L|`, and
per-sample time bound. -/
theorem getPseudoCentroidStepProg_analysis {α : Type} [PartialOrder α] [DecidableEq α]
    [DecidableLT α] (hT : IsTreePoset α) {H : Finset α} (hSR : SingleRooted H)
    {xs : List α} (hnd : xs.Nodup) (hxs : xs.toFinset = H)
    (v : Fin xs.length → Bool) (idxX : Fin xs.length) (z : Fin xs.length → Bool) :
    let p : ℝ := (sampleProb xs.length : ℝ)
    let V := selectMask xs v
    let x := xs[idxX.1]'idxX.2
    let Y := ((partitionAncestorsProg x xs).eval (TimedCompQuery.oracleOf compOracleFn)).1
    let Ysorted := (sortChainDescProg Y).eval (TimedCompQuery.oracleOf compOracleFn)
    let fOf : α → ℕ := fun u ↦ (subtree V.toFinset u).card
    let res := (getPseudoCentroidStepProg xs v idxX z).eval (TimedCompQuery.oracleOf compOracleFn)
    (res.2 = true ↔ IsPseudoCentroid H res.1) ∧
    (∀ (r : α), (∀ u ∈ H, u ≤ r) → r ∈ H →
      (estSizeGe xs.length p (fOf r) = true →
        ∃ (a : ℕ) (ha : a < Ysorted.length),
          res.1 = Ysorted[a] ∧
          estSizeGe xs.length p (fOf Ysorted[a]) = true ∧
          (∀ (k : ℕ) (hk : k < Ysorted.length), a < k →
            estSizeGe xs.length p (fOf Ysorted[k]) = false) ∧
          (∀ (emb : Fin Ysorted.length ↪ Fin xs.length),
            (∀ k : Fin Ysorted.length, xs[(emb k).1]'(emb k).2 = Ysorted[k.1]'k.2) →
            timedTimeCost compOracleFn (getPseudoCentroidStepProg xs v idxX z) ≤
              (2 * maxTreeDeg H + 9) * H.card +
              (1 + (Finset.univ.filter fun i : Fin xs.length ↦ z i = true).card) *
                Nat.clog 2 H.card +
              2 * (Finset.univ.filter fun i : Fin xs.length ↦ v i = true).card *
                (Nat.log 2 H.card + 1) +
              (1 + leftGap Ysorted.length a (fun k ↦ z (emb k)) +
                rightGap Ysorted.length a (fun k ↦ z (emb k))) * Nat.clog 2 H.card)) ∧
      (estSizeGe xs.length p (fOf r) = false →
        timedTimeCost compOracleFn (getPseudoCentroidStepProg xs v idxX z) ≤
          (2 * maxTreeDeg H + 9) * H.card +
          (1 + (Finset.univ.filter fun i : Fin xs.length ↦ z i = true).card) *
            Nat.clog 2 H.card +
          2 * (Finset.univ.filter fun i : Fin xs.length ↦ v i = true).card *
            (Nat.log 2 H.card + 1))) := by
  have hlen_xs : xs.length = H.card := (List.toFinset_card_of_nodup hnd).symm.trans (by rw [hxs])
  have hp_pos : 0 < (sampleProb xs.length : ℝ) := sampleProb_pos xs.length
  have hne : xs ≠ [] := by
    intro hnil
    have hpos := Finset.card_pos.mpr hSR.nonempty
    simp [hnil] at hlen_xs
    omega
  set p : ℝ := (sampleProb xs.length : ℝ)
  set V := selectMask xs v
  have hndV : V.Nodup := nodup_selectMask hnd v
  have hlenV : V.length = (Finset.univ.filter fun i : Fin xs.length ↦ v i = true).card :=
    length_selectMask xs v
  have hVle : V.length ≤ H.card := by
    rw [hlenV, ← hlen_xs]
    exact (Finset.card_filter_le _ _).trans (by simp)
  set x := xs[idxX.1]'idxX.2
  have hxH : x ∈ H := hxs ▸ List.mem_toFinset.mpr (List.getElem_mem idxX.2)
  set Y := ((partitionAncestorsProg x xs).eval (TimedCompQuery.oracleOf compOracleFn)).1
  have hndY : Y.Nodup := (nodup_eval_partitionAncestorsProg x hnd).1
  have hYmem : ∀ y, y ∈ Y ↔ y ∈ H ∧ x ≤ y := fun y ↦ by
    simp only [Y, mem_eval_partitionAncestorsProg_fst, ← hxs, List.mem_toFinset]
  have hYlen : Y.length ≤ H.card := by
    have h1 := length_eval_partitionAncestorsProg_add x xs
    dsimp only [Y]; omega
  have hYchain : ∀ a ∈ Y, ∀ b ∈ Y, a ≤ b ∨ b ≤ a := fun a ha b hb ↦
    hT.le_ancestors_comparable ((hYmem a).mp ha).2 ((hYmem b).mp hb).2
  set Ysorted := (sortChainDescProg Y).eval (TimedCompQuery.oracleOf compOracleFn)
  have hYperm : Ysorted.Perm Y := eval_sortChainDescProg_perm compOracleFn Y
  have hYpw : Ysorted.Pairwise (fun a b ↦ b < a) :=
    eval_sortChainDescProg_strictPairwise hndY hYchain
  obtain ⟨r₀, hr₀H, hr₀Top⟩ := singleRooted_iff_exists_top.mp hSR
  obtain ⟨r1, hr1Eq, hr1Mem, hr1Max⟩ := eval_getRootProg_spec hne
  have hr1_eq : r1 = r₀ := by
    have hle := hr₀Top r1 (hxs ▸ List.mem_toFinset.mpr hr1Mem)
    rcases eq_or_lt_of_le hle with hEq | hlt
    · exact hEq
    · exact absurd hlt (hr1Max.2 r₀ (hxs.symm ▸ hr₀H))
  rw [hr1_eq] at hr1Eq
  have hr₀Y : r₀ ∈ Y := (hYmem r₀).mpr ⟨hr₀H, hr₀Top x hxH⟩
  set maskZ : Fin xs.length → Bool := fun i ↦
    decide (xs[i.1]'i.2 ∈ Y ∧ (some r₀ == some (xs[i.1]'i.2) || z i) = true)
  set Z := selectMask xs maskZ
  have hndZ : Z.Nodup := nodup_selectMask hnd maskZ
  have hZmem : ∀ y, y ∈ Z ↔
      y ∈ Y ∧ (y = r₀ ∨ ∃ i : Fin xs.length, xs[i.1]'i.2 = y ∧ z i = true) := by
    intro y
    rw [mem_selectMask]
    constructor
    · rintro ⟨i, hmi, rfl⟩
      simp only [maskZ, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, Option.some.injEq] at hmi
      refine ⟨hmi.1, ?_⟩
      rcases hmi.2 with hEq | hzi
      · exact Or.inl hEq.symm
      · exact Or.inr ⟨i, rfl, hzi⟩
    · rintro ⟨hyY, hEq | ⟨i, rfl, hzi⟩⟩
      · subst hEq
        obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hxs.symm ▸ hr₀H))
        refine ⟨⟨j, hj⟩, ?_, hjEq⟩
        simp only [maskZ, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, Option.some.injEq]
        exact ⟨hjEq.symm ▸ hyY, Or.inl hjEq.symm⟩
      · refine ⟨i, ?_, rfl⟩
        simp only [maskZ, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, Option.some.injEq]
        exact ⟨hyY, Or.inr hzi⟩
  have hZsubY : ∀ y ∈ Z, y ∈ Y := fun y hy ↦ ((hZmem y).mp hy).1
  have hr₀Z : r₀ ∈ Z := (hZmem r₀).mpr ⟨hr₀Y, Or.inl rfl⟩
  have hZlen_le_H : Z.length ≤ H.card := by
    rw [length_selectMask, ← hlen_xs]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hZlen_le_z : Z.length ≤
      1 + (Finset.univ.filter fun i : Fin xs.length ↦ z i = true).card := by
    rw [length_selectMask]
    obtain ⟨j₀, hj₀, hj₀Eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hxs.symm ▸ hr₀H))
    have hsub : (Finset.univ.filter fun i : Fin xs.length ↦ maskZ i = true) ⊆
        insert (⟨j₀, hj₀⟩ : Fin xs.length)
          (Finset.univ.filter fun i : Fin xs.length ↦ z i = true) := by
      intro i hi
      have hmi := (Finset.mem_filter.mp hi).2
      simp only [maskZ, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, Option.some.injEq] at hmi
      rw [Finset.mem_insert, Finset.mem_filter]
      rcases hmi.2 with hEq | hzi
      · left
        have heq_xs : xs[i.1]'i.2 = xs[j₀]'hj₀ := hEq.symm.trans hj₀Eq.symm
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq_xs)
      · right; exact ⟨Finset.mem_univ _, hzi⟩
    calc (Finset.univ.filter fun i : Fin xs.length ↦ maskZ i = true).card
        ≤ (insert (⟨j₀, hj₀⟩ : Fin xs.length)
            (Finset.univ.filter fun i : Fin xs.length ↦ z i = true)).card :=
          Finset.card_le_card hsub
      _ ≤ 1 + (Finset.univ.filter fun i : Fin xs.length ↦ z i = true).card := by
          have := Finset.card_insert_le (⟨j₀, hj₀⟩ : Fin xs.length)
            (Finset.univ.filter fun i : Fin xs.length ↦ z i = true)
          omega
  have hZchain : ∀ a ∈ Z, ∀ b ∈ Z, a ≤ b ∨ b ≤ a := fun a ha b hb ↦
    hYchain a (hZsubY a ha) b (hZsubY b hb)
  set Zsorted := (sortChainDescProg Z).eval (TimedCompQuery.oracleOf compOracleFn)
  have hZperm : Zsorted.Perm Z := eval_sortChainDescProg_perm compOracleFn Z
  have hZpw : Zsorted.Pairwise (fun a b ↦ b < a) :=
    eval_sortChainDescProg_strictPairwise hndZ hZchain
  have hr₀Zs : r₀ ∈ Zsorted := hZperm.mem_iff.mpr hr₀Z
  have hZpos : 0 < Zsorted.length := List.length_pos_of_mem hr₀Zs
  have hZs0 : Zsorted[0] = r₀ := by
    obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hr₀Zs
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hjEq
    · have hlt : Zsorted[j] < Zsorted[0] := (List.pairwise_iff_getElem.mp hZpw) 0 j hZpos hj hjpos
      rw [hjEq] at hlt
      have h0Y : Zsorted[0] ∈ Y := hZsubY _ (hZperm.mem_iff.mp (List.getElem_mem hZpos))
      exact absurd hlt (not_lt_of_ge (hr₀Top _ ((hYmem _).mp h0Y).1))
  have hZsorted_le_H : Zsorted.length ≤ H.card := by rw [hZperm.length_eq]; exact hZlen_le_H
  set fOf : α → ℕ := fun u ↦ (subtree V.toFinset u).card
  have hfOf_eq : ∀ u, (countSubtreeInProg u V).eval (TimedCompQuery.oracleOf compOracleFn) =
      fOf u := fun u ↦ eval_countSubtreeInProg_eq_card u hndV
  have hfOf_mono : ∀ {u w : α}, u ≤ w → fOf u ≤ fOf w := fun huw ↦
    Finset.card_le_card (subtree_mono (H := V.toFinset) huw)
  have hstep_eval :
      (getPseudoCentroidStepProg xs v idxX z).eval (TimedCompQuery.oracleOf compOracleFn) =
      (getPseudoCentroidSearchProg xs V Y Zsorted x p).eval
        (TimedCompQuery.oracleOf compOracleFn) := by
    unfold getPseudoCentroidStepProg
    rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, hr1Eq, FreeM.eval_bind, FreeM.eval_bind]
  have hstep_cost :
      timedTimeCost compOracleFn (getPseudoCentroidStepProg xs v idxX z) =
      xs.length + (xs.length + (timedTimeCost compOracleFn (getRootProg xs) +
        (xs.length + (timedTimeCost compOracleFn (sortChainDescProg Z) +
          timedTimeCost compOracleFn (getPseudoCentroidSearchProg xs V Y Zsorted x p))))) := by
    unfold getPseudoCentroidStepProg
    rw [timedTimeCost_bind, timedTimeCost_ticks, timedTimeCost_bind,
      timedTimeCost_partitionAncestorsProg, timedTimeCost_bind, hr1Eq, timedTimeCost_bind,
      timedTimeCost_ticks, timedTimeCost_bind]
  have hcost_sortZ : timedTimeCost compOracleFn (sortChainDescProg Z) ≤
      (1 + (Finset.univ.filter fun i : Fin xs.length ↦ z i = true).card) * Nat.clog 2 H.card := by
    calc timedTimeCost compOracleFn (sortChainDescProg Z)
        ≤ Z.length * Nat.clog 2 Z.length := timedTimeCost_sortChainDescProg_le _ Z
      _ ≤ (1 + (Finset.univ.filter fun i : Fin xs.length ↦ z i = true).card) * Nat.clog 2 H.card :=
          Nat.mul_le_mul hZlen_le_z (Nat.clog_mono_right 2 hZlen_le_H)
  have hcost_root : timedTimeCost compOracleFn (getRootProg xs) ≤ H.card := by
    rw [← hlen_xs]; exact timedTimeCost_getRootProg_le _ xs
  by_cases hroot_ge : estSizeGe xs.length p (fOf r₀) = true
  · let askZ : ℕ → FreeM (TimedCompQuery α) Bool := fun j ↦
      if hj : j < Zsorted.length then do
        let f ← countSubtreeInProg Zsorted[j] V
        pure (estSizeGe xs.length p f)
      else pure false
    have haskZ_eval : ∀ (j : ℕ) (hj : j < Zsorted.length),
        (askZ j).eval (TimedCompQuery.oracleOf compOracleFn) =
          estSizeGe xs.length p (fOf Zsorted[j]) := by
      intro j hj
      dsimp only [askZ]
      rw [dite_eq_left hj, FreeM.eval_bind, FreeM.eval_pure, hfOf_eq]
    have haskZ0 : (askZ 0).eval (TimedCompQuery.oracleOf compOracleFn) = true := by
      rw [haskZ_eval 0 hZpos, hZs0]; exact hroot_ge
    have haskZ_mono : ∀ m m', m ≤ m' → m' < Zsorted.length →
        (askZ m').eval (TimedCompQuery.oracleOf compOracleFn) = true →
        (askZ m).eval (TimedCompQuery.oracleOf compOracleFn) = true := by
      intro m m' hmm' hm' htr
      have hm : m < Zsorted.length := lt_of_le_of_lt hmm' hm'
      rw [haskZ_eval m' hm'] at htr
      rw [haskZ_eval m hm]
      have hle : Zsorted[m'] ≤ Zsorted[m] := by
        rcases eq_or_lt_of_le hmm' with rfl | hlt
        · exact le_rfl
        · exact ((List.pairwise_iff_getElem.mp hZpw) m m' hm hm' hlt).le
      exact estSizeGe_mono hp_pos (hfOf_mono hle) htr
    set i := (lastIndexTrueProg askZ Zsorted.length).eval (TimedCompQuery.oracleOf compOracleFn)
    obtain ⟨hi_lt, hi_true, hi_false⟩ :=
      eval_lastIndexTrueProg_spec compOracleFn askZ hZpos haskZ0 haskZ_mono
    rw [haskZ_eval i hi_lt] at hi_true
    set loOpt : Option α := if hhi : i + 1 < Zsorted.length then some Zsorted[i + 1] else none
    set L := (filterBetweenProg Zsorted[i] loOpt Y).eval (TimedCompQuery.oracleOf compOracleFn)
    have hndL : L.Nodup := nodup_eval_filterBetweenProg Zsorted[i] loOpt hndY
    have hZi_mem_Y : Zsorted[i] ∈ Y := hZsubY _ (hZperm.mem_iff.mp (List.getElem_mem hi_lt))
    have hLsubY : ∀ u ∈ L, u ∈ Y := by
      intro u hu
      rcases (eval_filterBetweenProg_mem Zsorted[i] loOpt Y u).mp hu with rfl | ⟨huY, _, _⟩
      · exact hZi_mem_Y
      · exact huY
    have hLchain : ∀ a ∈ L, ∀ b ∈ L, a ≤ b ∨ b ≤ a := fun a ha b hb ↦
      hYchain a (hLsubY a ha) b (hLsubY b hb)
    set Lsorted := (sortChainDescProg L).eval (TimedCompQuery.oracleOf compOracleFn)
    have hLperm : Lsorted.Perm L := eval_sortChainDescProg_perm compOracleFn L
    have hLpw : Lsorted.Pairwise (fun a b ↦ b < a) :=
      eval_sortChainDescProg_strictPairwise hndL hLchain
    have hZi_L : Zsorted[i] ∈ L :=
      (eval_filterBetweenProg_mem Zsorted[i] loOpt Y _).mpr (Or.inl rfl)
    have hZi_Ls : Zsorted[i] ∈ Lsorted := hLperm.mem_iff.mpr hZi_L
    have hLpos : 0 < Lsorted.length := List.length_pos_of_mem hZi_Ls
    have hLs0 : Lsorted[0] = Zsorted[i] := by
      obtain ⟨k, hk, hkEq⟩ := List.getElem_of_mem hZi_Ls
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact hkEq
      · have hlt : Lsorted[k] < Lsorted[0] :=
          (List.pairwise_iff_getElem.mp hLpw) 0 k hLpos hk hkpos
        rw [hkEq] at hlt
        have h0L : Lsorted[0] ∈ L := hLperm.mem_iff.mp (List.getElem_mem hLpos)
        rcases (eval_filterBetweenProg_mem Zsorted[i] loOpt Y _).mp h0L with hEq | ⟨_, hlt', _⟩
        · exact absurd (hEq ▸ hlt) (lt_irrefl _)
        · exact absurd hlt' (lt_asymm hlt)
    have hLlen_le_H : L.length ≤ H.card := by
      rw [← List.toFinset_card_of_nodup hndL]
      calc L.toFinset.card ≤ Y.toFinset.card :=
            Finset.card_le_card fun u hu ↦
              List.mem_toFinset.mpr (hLsubY u (List.mem_toFinset.mp hu))
        _ = Y.length := List.toFinset_card_of_nodup hndY
        _ ≤ H.card := hYlen
    have hLsorted_le_H : Lsorted.length ≤ H.card := by rw [hLperm.length_eq]; exact hLlen_le_H
    let askL : ℕ → FreeM (TimedCompQuery α) Bool := fun j ↦
      if hj : j < Lsorted.length then do
        let f ← countSubtreeInProg Lsorted[j] V
        pure (estSizeGe xs.length p f)
      else pure false
    have haskL_eval : ∀ (j : ℕ) (hj : j < Lsorted.length),
        (askL j).eval (TimedCompQuery.oracleOf compOracleFn) =
          estSizeGe xs.length p (fOf Lsorted[j]) := by
      intro j hj
      dsimp only [askL]
      rw [dite_eq_left hj, FreeM.eval_bind, FreeM.eval_pure, hfOf_eq]
    have haskL0 : (askL 0).eval (TimedCompQuery.oracleOf compOracleFn) = true := by
      rw [haskL_eval 0 hLpos, hLs0]; exact hi_true
    have haskL_mono : ∀ m m', m ≤ m' → m' < Lsorted.length →
        (askL m').eval (TimedCompQuery.oracleOf compOracleFn) = true →
        (askL m).eval (TimedCompQuery.oracleOf compOracleFn) = true := by
      intro m m' hmm' hm' htr
      have hm : m < Lsorted.length := lt_of_le_of_lt hmm' hm'
      rw [haskL_eval m' hm'] at htr
      rw [haskL_eval m hm]
      have hle : Lsorted[m'] ≤ Lsorted[m] := by
        rcases eq_or_lt_of_le hmm' with rfl | hlt
        · exact le_rfl
        · exact ((List.pairwise_iff_getElem.mp hLpw) m m' hm hm' hlt).le
      exact estSizeGe_mono hp_pos (hfOf_mono hle) htr
    set j := (lastIndexTrueProg askL Lsorted.length).eval (TimedCompQuery.oracleOf compOracleFn)
    obtain ⟨hj_lt, hj_true, hj_false⟩ :=
      eval_lastIndexTrueProg_spec compOracleFn askL hLpos haskL0 haskL_mono
    rw [haskL_eval j hj_lt] at hj_true
    set t := Lsorted[j]
    have htY : t ∈ Y := hLsubY t (hLperm.mem_iff.mp (List.getElem_mem hj_lt))
    have htH : t ∈ H := ((hYmem t).mp htY).1
    obtain ⟨hok_iff, hok_cost⟩ := isPseudoCentroidProg_spec hT htH hnd hxs
    have hsearch_eval : (getPseudoCentroidSearchProg xs V Y Zsorted x p).eval
        (TimedCompQuery.oracleOf compOracleFn) =
        (t, (isPseudoCentroidProg xs t).eval (TimedCompQuery.oracleOf compOracleFn)) := by
      unfold getPseudoCentroidSearchProg
      rw [dite_eq_left hZpos, FreeM.eval_bind, hZs0, hfOf_eq, ite_eq_left hroot_ge, FreeM.eval_bind]
      rw [dite_eq_left hi_lt, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind]
      rw [dite_eq_left hj_lt, FreeM.eval_bind, FreeM.eval_pure]
    have hsearch_cost :
        timedTimeCost compOracleFn (getPseudoCentroidSearchProg xs V Y Zsorted x p) =
        V.length + (timedTimeCost compOracleFn (lastIndexTrueProg askZ Zsorted.length) +
          (timedTimeCost compOracleFn (filterBetweenProg Zsorted[i] loOpt Y) +
            (timedTimeCost compOracleFn (sortChainDescProg L) +
              (timedTimeCost compOracleFn (lastIndexTrueProg askL Lsorted.length) +
                timedTimeCost compOracleFn (isPseudoCentroidProg xs t))))) := by
      unfold getPseudoCentroidSearchProg
      rw [dite_eq_left hZpos, timedTimeCost_bind, timedTimeCost_countSubtreeInProg,
        hZs0, hfOf_eq, ite_eq_left hroot_ge, timedTimeCost_bind]
      rw [dite_eq_left hi_lt, timedTimeCost_bind, timedTimeCost_bind, timedTimeCost_bind]
      rw [dite_eq_left hj_lt, timedTimeCost_bind, timedTimeCost_pure, add_zero]
    obtain ⟨a, ha, haEq⟩ := List.getElem_of_mem (hYperm.mem_iff.mpr htY)
    obtain ⟨loIdx, hloIdx_lt, hloIdx_eq⟩ := List.getElem_of_mem (hYperm.mem_iff.mpr hZi_mem_Y)
    have hY_getElem_lt : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ < Ysorted.length) (hk₂ : k₂ < Ysorted.length),
        Ysorted[k₂] < Ysorted[k₁] ↔ k₁ < k₂ := by
      intro k₁ k₂ hk₁ hk₂
      constructor
      · intro hlt
        rcases lt_trichotomy k₁ k₂ with h | rfl | h
        · exact h
        · exact absurd hlt (lt_irrefl _)
        · exact absurd hlt (lt_asymm ((List.pairwise_iff_getElem.mp hYpw) k₂ k₁ hk₂ hk₁ h))
      · exact (List.pairwise_iff_getElem.mp hYpw) k₁ k₂ hk₁ hk₂
    have hhiIdx_ex : ∃ hiIdx : ℕ, loIdx < hiIdx ∧ hiIdx ≤ Ysorted.length ∧
        (∀ b, loOpt = some b → ∃ hhi : hiIdx < Ysorted.length, Ysorted[hiIdx] = b) ∧
        (loOpt = none → hiIdx = Ysorted.length) := by
      dsimp only [loOpt]
      by_cases hhiZ : i + 1 < Zsorted.length
      · rw [dite_eq_left hhiZ]
        have hZip1_Y : Zsorted[i + 1] ∈ Y :=
          hZsubY _ (hZperm.mem_iff.mp (List.getElem_mem hhiZ))
        obtain ⟨hiIdx, hhi_lt, hhi_eq⟩ := List.getElem_of_mem (hYperm.mem_iff.mpr hZip1_Y)
        have hlt_el : Ysorted[hiIdx] < Ysorted[loIdx] := by
          rw [hhi_eq, hloIdx_eq]
          exact (List.pairwise_iff_getElem.mp hZpw) i (i + 1) hi_lt hhiZ (by omega)
        refine ⟨hiIdx, (hY_getElem_lt hloIdx_lt hhi_lt).mp hlt_el, hhi_lt.le, ?_, by simp⟩
        intro b hb
        simp only [Option.some.injEq] at hb
        exact ⟨hhi_lt, hhi_eq.trans hb⟩
      · rw [dite_eq_right hhiZ]
        exact ⟨Ysorted.length, hloIdx_lt, le_rfl, by simp, fun _ ↦ rfl⟩
    obtain ⟨hiIdx, hlo_lt_hi, hhi_le_Y, hhi_some, hhi_none⟩ := hhiIdx_ex
    have hL_iff_range : ∀ k (hk : k < Ysorted.length),
        Ysorted[k] ∈ L ↔ loIdx ≤ k ∧ k < hiIdx := by
      intro k hk
      rw [eval_filterBetweenProg_mem]
      constructor
      · rintro (hEq | ⟨_, hltHi, hltLo⟩)
        · have hklo : k = loIdx :=
            (List.Nodup.getElem_inj_iff (hYperm.nodup_iff.mpr hndY)).mp
              (hEq.trans hloIdx_eq.symm)
          omega
        · have hlo_lt_k : loIdx < k :=
            (hY_getElem_lt hloIdx_lt hk).mp (hloIdx_eq.symm ▸ hltHi)
          refine ⟨hlo_lt_k.le, ?_⟩
          cases hloO : loOpt with
          | none => rw [hhi_none hloO]; exact hk
          | some b =>
            obtain ⟨hhi_lt, hhi_eq⟩ := hhi_some b hloO
            have hlt_b : Ysorted[hiIdx] < Ysorted[k] := hhi_eq.symm ▸ hltLo b hloO
            exact (hY_getElem_lt hk hhi_lt).mp hlt_b
      · intro ⟨hlo_le, hk_lt⟩
        rcases eq_or_lt_of_le hlo_le with rfl | hlo_lt
        · exact Or.inl hloIdx_eq
        · right
          refine ⟨hYperm.mem_iff.mp (List.getElem_mem hk),
            hloIdx_eq ▸ (hY_getElem_lt hloIdx_lt hk).mpr hlo_lt, fun b hloO ↦ ?_⟩
          obtain ⟨hhi_lt, hhi_eq⟩ := hhi_some b hloO
          exact hhi_eq ▸ (hY_getElem_lt hk hhi_lt).mpr hk_lt
    have ha_bounds : loIdx ≤ a ∧ a < hiIdx :=
      (hL_iff_range a ha).mp (haEq.symm ▸ hLperm.mem_iff.mp (List.getElem_mem hj_lt))
    have ha_false_after : ∀ (k : ℕ) (hk : k < Ysorted.length), a < k →
        estSizeGe xs.length p (fOf Ysorted[k]) = false := by
      intro k hk hak
      by_cases hk_hi : k < hiIdx
      · have hkL : Ysorted[k] ∈ Lsorted :=
          hLperm.mem_iff.mpr ((hL_iff_range k hk).mpr ⟨by omega, hk_hi⟩)
        obtain ⟨j', hj', hj'Eq⟩ := List.getElem_of_mem hkL
        have hlt_el : Lsorted[j'] < Lsorted[j] := by
          rw [hj'Eq]
          have h1 : Ysorted[a] = Lsorted[j] := haEq
          exact h1 ▸ (hY_getElem_lt ha hk).mpr hak
        have hj_lt_j' : j < j' := by
          rcases lt_trichotomy j j' with h | rfl | h
          · exact h
          · exact absurd hlt_el (lt_irrefl _)
          · exact absurd hlt_el (lt_asymm ((List.pairwise_iff_getElem.mp hLpw) j' j hj' hj_lt h))
        have hf := hj_false j' hj_lt_j' hj'
        rwa [haskL_eval j' hj', hj'Eq] at hf
      · cases hloO : loOpt with
        | none =>
          have := hhi_none hloO
          omega
        | some b =>
          obtain ⟨hhi_lt, hhi_eq⟩ := hhi_some b hloO
          have hhiZ : i + 1 < Zsorted.length := by
            by_contra hnot
            dsimp only [loOpt] at hloO
            rw [dite_eq_right hnot] at hloO
            exact absurd hloO (by simp)
          have hbEq : b = Zsorted[i + 1] := by
            dsimp only [loOpt] at hloO
            rw [dite_eq_left hhiZ] at hloO
            exact (Option.some.inj hloO).symm
          have hZip1_false : estSizeGe xs.length p (fOf Zsorted[i + 1]) = false := by
            have hf := hi_false (i + 1) (by omega) hhiZ
            rwa [haskZ_eval (i + 1) hhiZ] at hf
          have hle_el : Ysorted[k] ≤ Ysorted[hiIdx] := by
            rcases eq_or_lt_of_le (show hiIdx ≤ k by omega) with rfl | hlt
            · exact le_rfl
            · exact ((hY_getElem_lt hhi_lt hk).mpr hlt).le
          by_contra hnotf
          have htr : estSizeGe xs.length p (fOf Ysorted[k]) = true := by
            cases h : estSizeGe xs.length p (fOf Ysorted[k]) <;> simp_all
          have htr2 := estSizeGe_mono hp_pos (hfOf_mono hle_el) htr
          rw [hhi_eq, hbEq, hZip1_false] at htr2
          exact Bool.noConfusion htr2
    have hLcard_eq : L.length = hiIdx - loIdx := by
      rw [← List.toFinset_card_of_nodup hndL]
      have hcard_range : (Finset.Ico loIdx hiIdx).card = hiIdx - loIdx := Nat.card_Ico loIdx hiIdx
      rw [← hcard_range]
      refine Finset.card_bij (fun u hu ↦
        (List.getElem_of_mem (hYperm.mem_iff.mpr (hLsubY u (List.mem_toFinset.mp hu)))).choose)
        ?_ ?_ ?_
      · intro u hu
        set h := List.getElem_of_mem (hYperm.mem_iff.mpr (hLsubY u (List.mem_toFinset.mp hu)))
        have hmem : Ysorted[h.choose]'(h.choose_spec.choose) ∈ L := by
          rw [h.choose_spec.choose_spec]
          exact List.mem_toFinset.mp hu
        exact Finset.mem_Ico.mpr ((hL_iff_range _ _).mp hmem)
      · intro u₁ hu₁ u₂ hu₂ heq
        set h₁ := List.getElem_of_mem (hYperm.mem_iff.mpr (hLsubY u₁ (List.mem_toFinset.mp hu₁)))
        set h₂ := List.getElem_of_mem (hYperm.mem_iff.mpr (hLsubY u₂ (List.mem_toFinset.mp hu₂)))
        rw [← h₁.choose_spec.choose_spec, ← h₂.choose_spec.choose_spec]
        congr 1
      · intro k hk
        obtain ⟨hlo_le, hk_lt⟩ := Finset.mem_Ico.mp hk
        have hkY : k < Ysorted.length := lt_of_lt_of_le hk_lt hhi_le_Y
        have hkL : Ysorted[k] ∈ L.toFinset :=
          List.mem_toFinset.mpr ((hL_iff_range k hkY).mpr ⟨hlo_le, hk_lt⟩)
        refine ⟨Ysorted[k], hkL, ?_⟩
        set h := List.getElem_of_mem
          (hYperm.mem_iff.mpr (hLsubY Ysorted[k] (List.mem_toFinset.mp hkL)))
        exact (List.Nodup.getElem_inj_iff (hYperm.nodup_iff.mpr hndY)).mp h.choose_spec.choose_spec
    have hcost_bsZ : timedTimeCost compOracleFn (lastIndexTrueProg askZ Zsorted.length) ≤
        (Finset.univ.filter fun i : Fin xs.length ↦ v i = true).card * (Nat.log 2 H.card + 1) := by
      have h1 := timedTimeCost_lastIndexTrueProg_le compOracleFn askZ (c := V.length)
        (n := Zsorted.length) (fun m hm ↦ by
          dsimp only [askZ]
          rw [dite_eq_left hm, timedTimeCost_bind, timedTimeCost_countSubtreeInProg,
            timedTimeCost_pure, add_zero])
      rw [hlenV] at h1
      exact h1.trans (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (Nat.log_mono_right hZsorted_le_H) 1))
    have hcost_bsL : timedTimeCost compOracleFn (lastIndexTrueProg askL Lsorted.length) ≤
        (Finset.univ.filter fun i : Fin xs.length ↦ v i = true).card * (Nat.log 2 H.card + 1) := by
      have h1 := timedTimeCost_lastIndexTrueProg_le compOracleFn askL (c := V.length)
        (n := Lsorted.length) (fun m hm ↦ by
          dsimp only [askL]
          rw [dite_eq_left hm, timedTimeCost_bind, timedTimeCost_countSubtreeInProg,
            timedTimeCost_pure, add_zero])
      rw [hlenV] at h1
      exact h1.trans (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (Nat.log_mono_right hLsorted_le_H) 1))
    refine ⟨by rw [hstep_eval, hsearch_eval]; exact hok_iff, fun r hrTop hrH ↦ ?_⟩
    have hr_eq : r = r₀ := le_antisymm (hr₀Top r hrH) (hrTop r₀ hr₀H)
    subst hr_eq
    refine ⟨fun _ ↦ ⟨a, ha, ?_, ?_, ha_false_after, fun emb hemb ↦ ?_⟩,
      fun hfalse ↦ by rw [hroot_ge] at hfalse; exact Bool.noConfusion hfalse⟩
    · rw [hstep_eval, hsearch_eval]; exact haEq.symm
    · rw [haEq]; exact hj_true
    · have hno_left : ∀ k : Fin Ysorted.length, loIdx < k.1 → k.1 ≤ a → z (emb k) = false := by
        intro k hlo_lt_k hk_le_a
        by_contra hnotf
        have hzk : z (emb k) = true := by cases h : z (emb k) <;> simp_all
        have hkZ : Ysorted[k.1]'k.2 ∈ Zsorted := by
          rw [hZperm.mem_iff, hZmem]
          exact ⟨hYperm.mem_iff.mp (List.getElem_mem k.2), Or.inr ⟨emb k, hemb k, hzk⟩⟩
        obtain ⟨i', hi', hi'Eq⟩ := List.getElem_of_mem hkZ
        have hlt_el : Zsorted[i'] < Zsorted[i] := by
          rw [hi'Eq, ← hloIdx_eq]
          exact (hY_getElem_lt hloIdx_lt k.2).mpr hlo_lt_k
        have hi_lt_i' : i < i' := by
          rcases lt_trichotomy i i' with h | rfl | h
          · exact h
          · exact absurd hlt_el (lt_irrefl _)
          · exact absurd hlt_el (lt_asymm ((List.pairwise_iff_getElem.mp hZpw) i' i hi' hi_lt h))
        have hf := hi_false i' hi_lt_i' hi'
        rw [haskZ_eval i' hi', hi'Eq] at hf
        have hle_el : Ysorted[a] ≤ Ysorted[k.1]'k.2 := by
          rcases eq_or_lt_of_le hk_le_a with rfl | hlt
          · exact le_rfl
          · exact ((hY_getElem_lt k.2 ha).mpr hlt).le
        have htr := estSizeGe_mono hp_pos (hfOf_mono hle_el) (haEq.symm ▸ hj_true)
        rw [hf] at htr
        exact Bool.noConfusion htr
      have hno_right : ∀ k : Fin Ysorted.length, a < k.1 → k.1 < hiIdx → z (emb k) = false := by
        intro k ha_lt_k hk_lt_hi
        by_contra hnotf
        have hzk : z (emb k) = true := by cases h : z (emb k) <;> simp_all
        have hkZ : Ysorted[k.1]'k.2 ∈ Zsorted := by
          rw [hZperm.mem_iff, hZmem]
          exact ⟨hYperm.mem_iff.mp (List.getElem_mem k.2), Or.inr ⟨emb k, hemb k, hzk⟩⟩
        obtain ⟨i', hi', hi'Eq⟩ := List.getElem_of_mem hkZ
        have hlt_el : Zsorted[i'] < Zsorted[i] := by
          rw [hi'Eq, ← hloIdx_eq]
          exact (hY_getElem_lt hloIdx_lt k.2).mpr (by omega)
        have hi_lt_i' : i < i' := by
          rcases lt_trichotomy i i' with h | rfl | h
          · exact h
          · exact absurd hlt_el (lt_irrefl _)
          · exact absurd hlt_el (lt_asymm ((List.pairwise_iff_getElem.mp hZpw) i' i hi' hi_lt h))
        have hhiZ : i + 1 < Zsorted.length := by omega
        have hloO : loOpt = some Zsorted[i + 1] := by
          dsimp only [loOpt]; rw [dite_eq_left hhiZ]
        obtain ⟨hhi_lt, hhi_eq⟩ := hhi_some Zsorted[i + 1] hloO
        have hle_z : Zsorted[i'] ≤ Zsorted[i + 1] := by
          rcases eq_or_lt_of_le (show i + 1 ≤ i' by omega) with rfl | hlt
          · exact le_rfl
          · exact ((List.pairwise_iff_getElem.mp hZpw) (i + 1) i' hhiZ hi' hlt).le
        rw [hi'Eq, ← hhi_eq] at hle_z
        exact not_lt_of_ge hle_z ((hY_getElem_lt k.2 hhi_lt).mpr hk_lt_hi)
      have hgap := card_between_sampled_le_gap ha (fun k ↦ z (emb k)) ha_bounds.1 ha_bounds.2
        hhi_le_Y hno_left hno_right
      have hcost_sortL : timedTimeCost compOracleFn (sortChainDescProg L) ≤
          (1 + leftGap Ysorted.length a (fun k ↦ z (emb k)) +
            rightGap Ysorted.length a (fun k ↦ z (emb k))) * Nat.clog 2 H.card := by
        calc timedTimeCost compOracleFn (sortChainDescProg L)
            ≤ L.length * Nat.clog 2 L.length := timedTimeCost_sortChainDescProg_le _ L
          _ ≤ (1 + leftGap Ysorted.length a (fun k ↦ z (emb k)) +
                rightGap Ysorted.length a (fun k ↦ z (emb k))) * Nat.clog 2 H.card :=
              Nat.mul_le_mul (hLcard_eq ▸ hgap) (Nat.clog_mono_right 2 hLlen_le_H)
      have hcost_filt : timedTimeCost compOracleFn (filterBetweenProg Zsorted[i] loOpt Y) ≤
          2 * H.card :=
        (timedTimeCost_filterBetweenProg_le compOracleFn Zsorted[i] loOpt Y).trans
          (Nat.mul_le_mul_left 2 hYlen)
      rw [hstep_cost, hsearch_cost]
      dsimp only [Ysorted, Y] at hcost_sortL
      have h2v : 2 * (Finset.univ.filter fun i : Fin xs.length ↦ v i = true).card *
          (Nat.log 2 H.card + 1) =
          (Finset.univ.filter fun i : Fin xs.length ↦ v i = true).card *
            (Nat.log 2 H.card + 1) +
          (Finset.univ.filter fun i : Fin xs.length ↦ v i = true).card *
            (Nat.log 2 H.card + 1) := by ring
      have hlin : H.card + H.card + H.card + H.card + H.card + 2 * H.card +
          (2 * maxTreeDeg H + 2) * H.card = (2 * maxTreeDeg H + 9) * H.card := by ring
      omega
  · have hroot_false : estSizeGe xs.length p (fOf r₀) = false := by
      cases h : estSizeGe xs.length p (fOf r₀) <;> simp_all
    obtain ⟨hok_iff, hok_cost⟩ := isPseudoCentroidProg_spec hT hxH hnd hxs
    have hsearch_eval : (getPseudoCentroidSearchProg xs V Y Zsorted x p).eval
        (TimedCompQuery.oracleOf compOracleFn) =
        (x, (isPseudoCentroidProg xs x).eval (TimedCompQuery.oracleOf compOracleFn)) := by
      unfold getPseudoCentroidSearchProg
      rw [dite_eq_left hZpos, FreeM.eval_bind, hZs0, hfOf_eq, ite_eq_right (by simp [hroot_false]),
        FreeM.eval_bind, FreeM.eval_pure]
    have hsearch_cost :
        timedTimeCost compOracleFn (getPseudoCentroidSearchProg xs V Y Zsorted x p) =
        V.length + timedTimeCost compOracleFn (isPseudoCentroidProg xs x) := by
      unfold getPseudoCentroidSearchProg
      rw [dite_eq_left hZpos, timedTimeCost_bind, timedTimeCost_countSubtreeInProg, hZs0,
        hfOf_eq, ite_eq_right (by simp [hroot_false]), timedTimeCost_bind, timedTimeCost_pure,
        add_zero]
    refine ⟨by rw [hstep_eval, hsearch_eval]; exact hok_iff, fun r hrTop hrH ↦ ?_⟩
    have hr_eq : r = r₀ := le_antisymm (hr₀Top r hrH) (hrTop r₀ hr₀H)
    subst hr_eq
    refine ⟨fun htr ↦ by rw [hroot_false] at htr; exact Bool.noConfusion htr, fun _ ↦ ?_⟩
    rw [hstep_cost, hsearch_cost]
    have hlin : H.card + H.card + H.card + H.card + H.card + (2 * maxTreeDeg H + 2) * H.card +
        2 * H.card = (2 * maxTreeDeg H + 9) * H.card := by ring
    omega

end PseudoCentroidStep

end Papers.arxiv_2205_15912
