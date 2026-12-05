module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Optimal exact
   quantum algorithm for the promised element distinctness problem", arXiv:2211.05443,
   https://arxiv.org/abs/2211.05443, DOI: https://doi.org/10.1016/j.tcs.2024.114551. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05443.SubspaceReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Register Synchronization and Measurement Readout of Algorithm 1

This module proves that the two-register value-query circuit `alg1Unitaries` implementing
Algorithm 1 (`alg:main_block`) stays synchronized with the first-register staggered quantum walk
`((u^{ct₂} R_T(α₂) u^{ct₂} R_T(α₁))^{t₁}) |ψ₀⟩` on every input `x : Fin N → Fin M` with `M ≤ 2 ^ m`,
and yields exact (probability-1) measurement outcomes in both the all-distinct and
unique-collision cases of Problem 1 (`problem:at_most_1`).

## Main results

* `Papers.arxiv_2211_05443.walkStep_psiZero`,
  `Papers.arxiv_2211_05443.markOp_of_isAllDistinct`: invariance of `|ψ₀⟩` in the all-distinct
  case (Section 3).
* `Papers.arxiv_2211_05443.runValue_alg1Unitaries`: exact two-register synchronization of
  Algorithm 1 (`alg:main_block`) after `r + 4 * t₁ * ct₂` queries.
* `Papers.arxiv_2211_05443.measureOut_synced_allDistinct` and
  `Papers.arxiv_2211_05443.measureOut_synced_target`: certainty of measurement readout in both
  promise cases.
-/

public section

namespace Papers.arxiv_2211_05443

open Finset Cslib.Quantum

/-- `U_A(θ₁)` multiplies the uniform initial state `|ψ₀⟩` by `e^{i θ₁}`. -/
theorem walkUA_psiZero {N r : ℕ} (hr : r < N) (θ₁ : ℝ) :
    walkUA hr θ₁ (psiZero N r) = Complex.exp (Complex.I * θ₁) • psiZero N r := by
  ext v
  rw [walkUA_apply, projA_apply, PiLp.smul_apply, smul_eq_mul]
  simp_rw [psiZero_apply]
  rw [sum_const, card_cliqueA ⟨v.subset, v.card_subset⟩, nsmul_eq_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Nat.cast_sub hr.le]
  have hNr : (N : ℝ) - r ≠ 0 := by
    have : (r : ℝ) < N := Nat.cast_lt.mpr hr
    linarith
  rw [inv_mul_cancel_left₀ hNr]
  ring

/-- `U_B(θ₂)` multiplies the uniform initial state `|ψ₀⟩` by `e^{i θ₂}`. -/
theorem walkUB_psiZero (N r : ℕ) (θ₂ : ℝ) :
    walkUB N r θ₂ (psiZero N r) = Complex.exp (Complex.I * θ₂) • psiZero N r := by
  ext v
  rw [walkUB_apply, projB_apply, PiLp.smul_apply, smul_eq_mul]
  simp_rw [psiZero_apply]
  have haug : (insert v.elem v.subset).card = r + 1 := by
    rw [card_insert_of_notMem v.elem_notMem, v.card_subset]
  rw [sum_const, card_cliqueB ⟨insert v.elem v.subset, haug⟩, nsmul_eq_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Nat.cast_add, Nat.cast_one]
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [inv_mul_cancel_left₀ hr1]
  ring

/-- `walkStep` multiplies `|ψ₀⟩` by the global phase `e^{i (θ₁ + θ₂)}`. -/
theorem walkStep_psiZero {N r : ℕ} (hr : r < N) (θ₁ θ₂ : ℝ) :
    walkStep hr θ₁ θ₂ (psiZero N r) = Complex.exp (Complex.I * (θ₁ + θ₂)) • psiZero N r := by
  simp only [walkStep_apply, walkUA_psiZero hr, map_smul, walkUB_psiZero, smul_smul,
    ← Complex.exp_add]
  congr 2; ring

/-- When `x` is all distinct, `markOp x α` acts as the identity on all states. -/
theorem markOp_of_isAllDistinct {N r M : ℕ} {x : Fin N → Fin M} (hdist : IsAllDistinct x)
    (α : ℝ) (φ : EuclideanSpace ℂ (QJVertex N r)) :
    markOp x α φ = φ := by
  ext v
  rw [markOp_apply]
  have hnc : ¬ hasCollisionOnSubset x v.subset := by
    rintro ⟨i, _, j, _, hne, heq⟩
    exact hne (hdist heq)
  simp [hnc]

/-- Helper: partial-prefix state during Step 2 after loading slots `0, ..., k - 1`. -/
private noncomputable def step2State {N r M m : ℕ} [NeZero N] (x : Fin N → Fin M) (k : ℕ) :
    WalkState N r m :=
  WithLp.toLp 2 fun p ↦
    if p.1 = 0 ∧ p.2.1 = 0 ∧
        p.2.2.2 = fun j : Fin r ↦ if j.val < k then bitEncode m (x (sortedElem p.2.2.1 j)) else 0
    then (((Real.sqrt (Fintype.card (QJVertex N r) : ℝ))⁻¹ : ℝ) : ℂ) else 0

/-- One query pair `(decodeSwapSlot k, decodeSwapSlot k)` loads slot `k` of `step2State`. -/
private theorem step2_single_query {N r M m : ℕ} [NeZero N] (x : Fin N → Fin M) (k : Fin r) :
    decodeSwapSlot k (valueOracle (xorStep m M) x (decodeSwapSlot k (step2State x k.val))) =
      step2State x (k.val + 1) := by
  ext ⟨q, b, v, f⟩
  simp only [decodeSwapSlot_apply, valueOracle_apply, step2State, xorStep_apply,
    Equiv.swap_apply_self, WithLp.ofLp_toLp]
  have hupd_k : Function.update (Function.update f k b) k (f k +
      bitEncode m (x (Equiv.swap 0 (sortedElem v k) q))) =
      Function.update f k (f k + bitEncode m (x (Equiv.swap 0 (sortedElem v k) q))) :=
    Function.update_idem _ _ _
  have hget_k : Function.update f k b k = b := Function.update_self k b f
  rw [hupd_k, hget_k]
  congr 1
  refine propext ⟨?_, ?_⟩
  · rintro ⟨rfl, rfl, hf⟩
    refine ⟨rfl, rfl, ?_⟩
    ext j
    have hj := congrFun hf j
    by_cases hjk : j = k
    · subst hjk
      simp only [Equiv.swap_apply_left, Function.update_self, Nat.lt_irrefl, ↓reduceIte] at hj
      have hfk : f j = bitEncode m (x (sortedElem v j)) := by
        have := congrArg (· + bitEncode m (x (sortedElem v j))) hj
        simpa only [add_assoc, bitWord_add_self, add_zero, zero_add] using this
      simp [hfk]
    · simp only [Function.update_of_ne hjk] at hj
      have hlt_iff : j.val < k.val + 1 ↔ j.val < k.val := by
        have hne : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
        omega
      simp [hj, hlt_iff]
  · rintro ⟨rfl, rfl, hf⟩
    refine ⟨rfl, rfl, ?_⟩
    funext j
    by_cases hjk : j = k
    · subst hjk
      simp only [Equiv.swap_apply_left, Function.update_self, Nat.lt_irrefl, ↓reduceIte]
      have hfj := congrFun hf j
      simp only [Nat.lt_succ_self, ↓reduceIte] at hfj
      rw [hfj, bitWord_add_self]
    · simp only [Function.update_of_ne hjk]
      have hfj := congrFun hf j
      have hlt_iff : j.val < k.val + 1 ↔ j.val < k.val := by
        have hne : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
        omega
      simp only [hlt_iff] at hfj
      exact hfj

/-- Step 2 of Algorithm 1 (`r` queries) synchronizes `initWalkState` into
`syncedState x (psiZero N r)`. -/
theorem step2_sync {N r M m : ℕ} [NeZero N] (x : Fin N → Fin M) :
    ((List.finRange r).map fun k ↦ (decodeSwapSlot (N := N) (m := m) k, decodeSwapSlot k)).foldl
      (fun ψ pr ↦ pr.2 (valueOracle (xorStep m M) x (pr.1 ψ))) (initWalkState N r m) =
      syncedState x (psiZero N r) := by
  have hinit : initWalkState N r m = step2State (m := m) x 0 := by
    ext ⟨q, b, v, f⟩
    rw [initWalkState_apply, step2State]
    simp only [Nat.not_lt_zero, ↓reduceIte]
    rfl
  have hfinal : step2State (m := m) x r = syncedState (m := m) x (psiZero N r) := by
    ext ⟨q, b, v, f⟩
    rw [step2State, syncedState_apply, psiZero_apply]
    simp only [Fin.isLt, ↓reduceIte]
  rw [hinit, ← hfinal]
  have hpref : ∀ t (ht : t ≤ r),
      (((List.finRange r).take t).map
        fun k ↦ (decodeSwapSlot (N := N) (m := m) k, decodeSwapSlot k)).foldl
        (fun ψ pr ↦ pr.2 (valueOracle (xorStep m M) x (pr.1 ψ))) (step2State (m := m) x 0) =
        step2State (m := m) x t := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hlt : t < (List.finRange r).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.foldl_append,
        ih (Nat.le_of_succ_le ht)]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
        List.getElem_finRange]
      exact step2_single_query x ⟨t, by omega⟩
  have h := hpref r le_rfl
  rwa [show (List.finRange r).take r = List.finRange r by
    rw [List.take_of_length_le (by simp)]] at h

/-- `liftUA` preserves synchronization and applies `walkUA` on the first register. -/
theorem liftUA_syncedState {N r M m : ℕ} [NeZero N] (hr : r < N) (θ₁ : ℝ) (x : Fin N → Fin M)
    (φ : EuclideanSpace ℂ (QJVertex N r)) :
    liftUA (m := m) hr θ₁ (syncedState (m := m) x φ) =
      syncedState (m := m) x (walkUA hr θ₁ φ) := by
  ext ⟨q, b, v, f⟩
  rw [liftUA_apply, syncedState_apply, walkUA_apply, projA_apply, walkUA_apply, projA_apply]
  simp only [syncedState_apply]
  by_cases hcond : q = 0 ∧ b = 0 ∧ f = fun k ↦ bitEncode m (x (sortedElem v k))
  · rcases hcond with ⟨rfl, rfl, rfl⟩
    simp only [true_and, ↓reduceIte]
    have hsum : ∑ w : QJVertex N r with w.subset = v.subset,
        (if (fun k ↦ bitEncode m (x (sortedElem v k))) =
            fun k ↦ bitEncode m (x (sortedElem w k)) then φ.ofLp w else 0) =
        ∑ w : QJVertex N r with w.subset = v.subset, φ.ofLp w := by
      refine sum_congr rfl fun w hw ↦ ?_
      have hsub : w.subset = v.subset := (mem_filter.mp hw).2
      have hsort : (fun k ↦ bitEncode m (x (sortedElem v k))) =
          fun k ↦ bitEncode m (x (sortedElem w k)) := by
        funext k
        rw [sortedElem_congr hsub.symm k]
      simp only [hsort, ↓reduceIte]
    rw [hsum]
  · simp only [hcond, ↓reduceIte, zero_sub]
    have hzero : ∑ w : QJVertex N r with w.subset = v.subset,
        (if q = 0 ∧ b = 0 ∧ f = fun k ↦ bitEncode m (x (sortedElem w k)) then φ.ofLp w else 0) =
        0 := by
      refine sum_eq_zero fun w hw ↦ ?_
      have hsub : w.subset = v.subset := (mem_filter.mp hw).2
      have hsort : (fun k ↦ bitEncode m (x (sortedElem w k))) =
          fun k ↦ bitEncode m (x (sortedElem v k)) := by
        funext k; rw [sortedElem_congr hsub k]
      simp only [hsort, hcond, ↓reduceIte]
    rw [hzero, mul_zero, mul_zero, neg_zero]

/-- Two-query inner walk block (Step 3(b)) preserves synchronization and applies `walkStep`. -/
theorem innerStep_syncedState {N r M m : ℕ} [NeZero N] (hr : r < N) (θ₁ θ₂ : ℝ)
    (x : Fin N → Fin M) (φ : EuclideanSpace ℂ (QJVertex N r)) :
    let innerOne : List _ :=
      [((liftUA (m := m) hr θ₁).trans (decodeSwapElem N r m),
        (decodeSwapElem N r m).trans (extUB N r m θ₂)),
       (decodeSwapElem N r m, decodeSwapElem N r m)]
    innerOne.foldl (fun ψ pr ↦ pr.2 (valueOracle (xorStep m M) x (pr.1 ψ))) (syncedState x φ) =
      syncedState x (walkStep hr θ₁ θ₂ φ) := by
  intro innerOne
  dsimp only [innerOne]
  simp only [List.foldl_cons, List.foldl_nil, LinearIsometryEquiv.trans_apply]
  rw [liftUA_syncedState hr θ₁ x φ]
  set φ₁ := walkUA hr θ₁ φ
  let loaded (ψ : EuclideanSpace ℂ (QJVertex N r)) : WalkState N r m :=
    WithLp.toLp 2 fun p ↦
      if p.1 = 0 ∧ p.2.1 = bitEncode m (x p.2.2.1.elem) ∧
          p.2.2.2 = fun k ↦ bitEncode m (x (sortedElem p.2.2.1 k)) then
        ψ.ofLp p.2.2.1
      else 0
  have hload : ∀ ψ : EuclideanSpace ℂ (QJVertex N r),
      decodeSwapElem N r m
        (valueOracle (xorStep m M) x (decodeSwapElem N r m (syncedState x ψ))) =
        loaded ψ := by
    intro ψ
    ext ⟨q, b, v, f⟩
    simp only [decodeSwapElem_apply, valueOracle_apply, syncedState_apply, loaded,
      xorStep_apply, Equiv.swap_apply_self]
    congr 1
    refine propext ⟨?_, ?_⟩
    · rintro ⟨rfl, hb, hf⟩
      simp only [Equiv.swap_apply_left] at hb
      have hb' : b = bitEncode m (x v.elem) := by
        have := congrArg (· + bitEncode m (x v.elem)) hb
        simpa only [add_assoc, bitWord_add_self, add_zero, zero_add] using this
      exact ⟨rfl, hb', hf⟩
    · rintro ⟨rfl, rfl, hf⟩
      simp [Equiv.swap_apply_left, bitWord_add_self, hf]
  have hunload : ∀ ψ : EuclideanSpace ℂ (QJVertex N r),
      decodeSwapElem N r m (valueOracle (xorStep m M) x (decodeSwapElem N r m (loaded ψ))) =
        syncedState x ψ := by
    intro ψ
    ext ⟨q, b, v, f⟩
    simp only [decodeSwapElem_apply, valueOracle_apply, syncedState_apply, loaded,
      xorStep_apply, Equiv.swap_apply_self]
    congr 1
    refine propext ⟨?_, ?_⟩
    · rintro ⟨rfl, hb, hf⟩
      simp only [Equiv.swap_apply_left] at hb
      have hb' : b = 0 := by
        have := congrArg (· + bitEncode m (x v.elem)) hb
        simpa only [add_assoc, bitWord_add_self, add_zero] using this
      exact ⟨rfl, hb', hf⟩
    · rintro ⟨rfl, rfl, hf⟩
      simp [Equiv.swap_apply_left, hf]
  have hslot_x : ∀ v : QJVertex N r,
      slotValueMap v (fun k ↦ bitEncode m (x (sortedElem v k))) (bitEncode m (x v.elem)) =
        fun i ↦ if i ∈ insert v.elem v.subset then bitEncode m (x i) else 0 :=
    slotValueMap_synced x
  have hextUB : extUB N r m θ₂ (loaded φ₁) = loaded (walkUB N r θ₂ φ₁) := by
    ext ⟨q, b, v, f⟩
    rw [extUB_apply]
    simp only [loaded, walkUB_apply, projB_apply]
    by_cases hcond : q = 0 ∧ b = bitEncode m (x v.elem) ∧
        f = fun k ↦ bitEncode m (x (sortedElem v k))
    · rcases hcond with ⟨rfl, rfl, rfl⟩
      simp only [true_and, ↓reduceIte]
      have hsum : ∑ a with extBRel (0, bitEncode m (x v.elem), v,
            fun k ↦ bitEncode m (x (sortedElem v k))) a,
          (if a.1 = 0 ∧ a.2.1 = bitEncode m (x a.2.2.1.elem) ∧
              a.2.2.2 = fun k ↦ bitEncode m (x (sortedElem a.2.2.1 k)) then φ₁.ofLp a.2.2.1
            else 0) =
          ∑ w : QJVertex N r with insert w.elem w.subset = insert v.elem v.subset, φ₁.ofLp w := by
        rw [← sum_filter]
        refine Finset.sum_bij (fun (p : Fin N × BitWord m × WalkWork N r m) _ ↦ p.2.2.1)
          ?_ ?_ ?_ ?_
        · intro p hp
          have hrel : extBRel (0, bitEncode m (x v.elem), v,
              fun k ↦ bitEncode m (x (sortedElem v k))) p :=
            (mem_filter.mp (mem_filter.mp hp).1).2
          exact mem_filter.mpr ⟨mem_univ _, hrel.2.1.symm⟩
        · intro p₁ hp₁ p₂ hp₂ hv
          have h1 := (mem_filter.mp hp₁).2
          have h2 := (mem_filter.mp hp₂).2
          rcases p₁ with ⟨q₁, b₁, v₁, f₁⟩
          rcases p₂ with ⟨q₂, b₂, v₂, f₂⟩
          simp only at h1 h2 hv
          subst hv
          rw [h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2, h2.2.2]
        · intro w hw
          have haug : insert w.elem w.subset = insert v.elem v.subset := (mem_filter.mp hw).2
          refine ⟨(0, bitEncode m (x w.elem), w, fun k ↦ bitEncode m (x (sortedElem w k))),
            ?_, rfl⟩
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl, rfl, rfl⟩
          exact ⟨rfl, haug.symm, by rw [hslot_x v, hslot_x w, haug]⟩
        · intro _ _; rfl
      rw [hsum]
    · simp only [hcond, ↓reduceIte, zero_sub]
      have hzero : ∑ p with extBRel (q, b, v, f) p,
          (if p.1 = 0 ∧ p.2.1 = bitEncode m (x p.2.2.1.elem) ∧
              p.2.2.2 = fun k ↦ bitEncode m (x (sortedElem p.2.2.1 k)) then φ₁.ofLp p.2.2.1
            else 0) = 0 := by
        refine sum_eq_zero fun p hp ↦ ?_
        have hrel := (mem_filter.mp hp).2
        split_ifs with hp_ok
        · exfalso; apply hcond
          rcases hp_ok with ⟨hq0, hb0, hf0⟩
          have hq : q = 0 := hrel.1.trans hq0
          have hmap : slotValueMap v f b =
              fun i ↦ if i ∈ insert v.elem v.subset then bitEncode m (x i) else 0 := by
            rw [hrel.2.2, hb0, hf0, hslot_x p.2.2.1, ← hrel.2.1]
          have hb : b = bitEncode m (x v.elem) := by
            have := congrFun hmap v.elem
            simpa [slotValueMap_self] using this
          have hf : f = fun k ↦ bitEncode m (x (sortedElem v k)) := by
            ext k j
            have hmem : sortedElem v k ∈ v.subset :=
              Finset.orderEmbOfFin_mem v.subset v.card_subset k
            have h := congrFun hmap (sortedElem v k)
            rw [slotValueMap_sortedElem] at h
            simp only [mem_insert_of_mem hmem, ↓reduceIte] at h
            exact congrFun h j
          exact ⟨hq, hb, hf⟩
        · rfl
      rw [hzero, mul_zero, mul_zero, neg_zero]
  rw [hload φ₁, hextUB, hunload]
  rfl

/-- When `M ≤ 2 ^ m`, `extMarkOp` preserves synchronization and applies `markOp x α`. -/
theorem extMarkOp_syncedState {N r M m : ℕ} [NeZero N] (hM : M ≤ 2 ^ m) (α : ℝ)
    (x : Fin N → Fin M) (φ : EuclideanSpace ℂ (QJVertex N r)) :
    extMarkOp N r m α (syncedState x φ) = syncedState x (markOp x α φ) := by
  ext ⟨q, b, v, f⟩
  rw [extMarkOp_apply, syncedState_apply, syncedState_apply, markOp_apply]
  by_cases hcond : q = 0 ∧ b = 0 ∧ f = fun k ↦ bitEncode m (x (sortedElem v k))
  · rcases hcond with ⟨rfl, rfl, rfl⟩
    simp only [true_and, ↓reduceIte]
    have hiff : ¬ Function.Injective (fun k : Fin r ↦ bitEncode m (x (sortedElem v k))) ↔
        hasCollisionOnSubset x v.subset := by
      constructor
      · intro hni
        rw [Function.Injective] at hni
        push Not at hni
        obtain ⟨k₁, k₂, heq, hne⟩ := hni
        refine ⟨sortedElem v k₁, Finset.orderEmbOfFin_mem v.subset v.card_subset k₁,
          sortedElem v k₂, Finset.orderEmbOfFin_mem v.subset v.card_subset k₂, ?_, ?_⟩
        · exact fun h ↦ hne ((v.subset.orderEmbOfFin v.card_subset).injective h)
        · exact bitEncode_injective hM heq
      · rintro ⟨i, hi, j, hj, hne, heq⟩ hinj
        let iso := v.subset.orderIsoOfFin v.card_subset
        have h1 : sortedElem v (iso.symm ⟨i, hi⟩) = i :=
          congrArg Subtype.val (iso.apply_symm_apply ⟨i, hi⟩)
        have h2 : sortedElem v (iso.symm ⟨j, hj⟩) = j :=
          congrArg Subtype.val (iso.apply_symm_apply ⟨j, hj⟩)
        have hk : iso.symm ⟨i, hi⟩ = iso.symm ⟨j, hj⟩ :=
          hinj (by dsimp only; rw [h1, h2, heq])
        exact hne (congrArg Subtype.val (iso.symm.injective hk))
    simp only [hiff]
  · simp [hcond]

/-- **Full Algorithm 1 Synchronization**: Running `alg1Unitaries` for `r + 4 * t₁ * ct₂` queries
from `initWalkState` on input `x` (with `M ≤ 2 ^ m` and `1 ≤ ct₂`) produces the synchronized state
of the first-register quantum walk `((u^{ct₂} R_T(α₂) u^{ct₂} R_T(α₁))^{t₁}) |ψ₀⟩`. -/
theorem runValue_alg1Unitaries {N r M m : ℕ} [NeZero N] (hr : r < N) (hM : M ≤ 2 ^ m)
    (t₁ ct₂ : ℕ) (hct₂ : 1 ≤ ct₂) (θ₁ θ₂ α₁ α₂ : ℝ) (x : Fin N → Fin M) :
    runValue (xorStep m M) (alg1Unitaries hr t₁ ct₂ θ₁ θ₂ α₁ α₂)
      (initWalkState N r m) x (r + 4 * t₁ * ct₂) =
      syncedState x
        ((((walkStep hr θ₁ θ₂)^[ct₂] ∘ markOp x α₂ ∘ (walkStep hr θ₁ θ₂)^[ct₂] ∘
            markOp x α₁)^[t₁]) (psiZero N r)) := by
  rw [runValue_alg1Unitaries_eq_foldl, List.foldl_append, step2_sync]
  let F : WalkState N r m →
      (WalkState N r m ≃ₗᵢ[ℂ] WalkState N r m) × (WalkState N r m ≃ₗᵢ[ℂ] WalkState N r m) →
      WalkState N r m :=
    fun ψ pr ↦ pr.2 (valueOracle (xorStep m M) x (pr.1 ψ))
  let innerOne : List _ :=
    [((liftUA (m := m) hr θ₁).trans (decodeSwapElem N r m),
      (decodeSwapElem N r m).trans (extUB N r m θ₂)),
     (decodeSwapElem N r m, decodeSwapElem N r m)]
  have hrep : ∀ k (φ : EuclideanSpace ℂ (QJVertex N r)),
      (List.flatten (List.replicate k innerOne)).foldl F (syncedState x φ) =
        syncedState x ((walkStep hr θ₁ θ₂)^[k] φ) := by
    intro k
    induction k with
    | zero => intro φ; simp
    | succ k ih =>
      intro φ
      rw [List.replicate_succ, List.flatten_cons, List.foldl_append,
        innerStep_syncedState hr θ₁ θ₂ x φ, ih, Function.iterate_succ_apply]
  have hblock : ∀ (α : ℝ) (φ : EuclideanSpace ℂ (QJVertex N r)),
      (prependFirst (extMarkOp N r m α)
        (List.flatten (List.replicate ct₂ innerOne))).foldl F (syncedState x φ) =
        syncedState x ((walkStep hr θ₁ θ₂)^[ct₂] (markOp x α φ)) := by
    intro α φ
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ct₂ ≠ 0)
    rw [List.replicate_succ, List.flatten_cons]
    dsimp only [innerOne]
    simp only [List.cons_append, List.nil_append, prependFirst_cons, List.foldl_cons, F,
      LinearIsometryEquiv.trans_apply]
    rw [extMarkOp_syncedState hM α x φ]
    have hinner := innerStep_syncedState (m := m) hr θ₁ θ₂ x (markOp x α φ)
    dsimp only at hinner
    simp only [List.foldl_cons, List.foldl_nil, LinearIsometryEquiv.trans_apply] at hinner
    change (List.flatten (List.replicate k innerOne)).foldl F
      (decodeSwapElem N r m (valueOracle (xorStep m M) x (decodeSwapElem N r m
        (extUB N r m θ₂ (decodeSwapElem N r m (valueOracle (xorStep m M) x
          (decodeSwapElem N r m (liftUA hr θ₁ (syncedState x (markOp x α φ)))))))))) = _
    rw [hinner, hrep k, Function.iterate_succ_apply]
  have houter : ∀ k (φ : EuclideanSpace ℂ (QJVertex N r)),
      (List.flatten (List.replicate k
        (prependFirst (extMarkOp N r m α₁) (List.flatten (List.replicate ct₂ innerOne)) ++
         prependFirst (extMarkOp N r m α₂) (List.flatten (List.replicate ct₂ innerOne))))).foldl F
        (syncedState x φ) =
        syncedState x
          ((((walkStep hr θ₁ θ₂)^[ct₂] ∘ markOp x α₂ ∘ (walkStep hr θ₁ θ₂)^[ct₂] ∘
              markOp x α₁)^[k]) φ) := by
    intro k
    induction k with
    | zero => intro φ; simp
    | succ k ih =>
      intro φ
      rw [List.replicate_succ, List.flatten_cons, List.foldl_append, List.foldl_append,
        hblock α₁ φ, hblock α₂, ih, Function.iterate_succ_apply]
      rfl
  exact houter t₁ (psiZero N r)

/-- Measurement certainty in the all-distinct case: measuring any normalized `syncedState x φ` via
`walkReadout` outputs `none` with probability `1`. -/
theorem measureOut_synced_allDistinct {N r M m : ℕ} [NeZero N] (hM : M ≤ 2 ^ m)
    {x : Fin N → Fin M} (hdist : IsAllDistinct x) {φ : EuclideanSpace ℂ (QJVertex N r)}
    (hnorm : ‖syncedState (m := m) x φ‖ = 1) :
    measureOut (syncedState (m := m) x φ) hnorm (walkReadout N r m) =
      PMF.pure none := by
  ext out
  rw [measureOut_eq_ofReal_measureProb, PMF.pure_apply]
  have hsupp : ∀ p : Fin N × BitWord m × WalkWork N r m,
      (syncedState (m := m) x φ).ofLp p ≠ 0 → walkReadout N r m p = none := by
    intro ⟨q, b, v, f⟩ hp
    rw [syncedState_apply] at hp
    have hcond : q = 0 ∧ b = 0 ∧ f = fun k ↦ bitEncode m (x (sortedElem v k)) := by
      by_contra h; exact hp (by simp [h])
    refine walkReadout_eq_none_of_injective ?_
    rw [hcond.2.2]
    intro k₁ k₂ heq
    exact (v.subset.orderEmbOfFin v.card_subset).injective (hdist (bitEncode_injective hM heq))
  by_cases hout : out = none
  · subst hout
    simp only [↓reduceIte]
    have hsq : ‖syncedState (m := m) x φ‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    have hprob : measureProb (syncedState (m := m) x φ)
        {p | walkReadout N r m p = none} = 1 := by
      rw [measureProb, ← hsq, EuclideanSpace.norm_sq_eq]
      refine sum_subset (subset_univ _) fun p _ hp ↦ ?_
      rw [mem_filter] at hp
      have hz : (syncedState (m := m) x φ).ofLp p = 0 := by
        by_contra hne
        exact hp ⟨mem_univ _, hsupp p hne⟩
      simp [hz]
    simp [hprob]
  · simp only [hout, ↓reduceIte]
    have hprob : measureProb (syncedState (m := m) x φ)
        {p | walkReadout N r m p = out} = 0 := by
      rw [measureProb]
      refine sum_eq_zero fun p hp ↦ ?_
      have hout_p : walkReadout N r m p = out := (mem_filter.mp hp).2
      have hz : (syncedState (m := m) x φ).ofLp p = 0 := by
        by_contra hne
        exact hout (hout_p.symm.trans (hsupp p hne))
      simp [hz]
    simp [hprob]

/-- Measurement certainty in the unique-collision case: if the final first-register state is
`γ • etaKet r i₁ i₂ 4` (supported on `η_2^0`), measuring `syncedState x φ` via `walkReadout`
outputs `some ⟨(i₁, i₂), hi⟩` with probability `1`. -/
theorem measureOut_synced_target {N r M m : ℕ} [NeZero N] (hM : M ≤ 2 ^ m)
    {x : Fin N → Fin M} {i₁ i₂ : Fin N} (huniq : IsUniqueCollidingPair x i₁ i₂)
    {φ : EuclideanSpace ℂ (QJVertex N r)} (γ : ℂ) (hφ : φ = γ • etaKet r i₁ i₂ 4)
    (hnorm : ‖syncedState (m := m) x φ‖ = 1) :
    measureOut (syncedState (m := m) x φ) hnorm (walkReadout N r m) =
      PMF.pure (some ⟨(i₁, i₂), huniq.1⟩) := by
  ext out
  rw [measureOut_eq_ofReal_measureProb, PMF.pure_apply]
  have hsupp : ∀ p : Fin N × BitWord m × WalkWork N r m,
      (syncedState (m := m) x φ).ofLp p ≠ 0 →
        walkReadout N r m p = some ⟨(i₁, i₂), huniq.1⟩ := by
    intro ⟨q, b, v, f⟩ hp
    rw [syncedState_apply] at hp
    have hcond : q = 0 ∧ b = 0 ∧ f = fun k ↦ bitEncode m (x (sortedElem v k)) := by
      by_contra h; exact hp (by simp [h])
    simp only [hcond, hφ, PiLp.smul_apply, smul_eq_mul, etaKet_apply] at hp
    have h4 : etaClass i₁ i₂ v = 4 := by
      by_contra hne4
      exact hp (by simp [hne4])
    have hcard2 : (v.subset ∩ ({i₁, i₂} : Finset (Fin N))).card = 2 :=
      card_inter_eq_two_of_etaClass_eq_four h4
    have hK2 : ({i₁, i₂} : Finset (Fin N)).card = 2 := card_pair huniq.1.ne
    have heq : v.subset ∩ ({i₁, i₂} : Finset (Fin N)) = {i₁, i₂} :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    have hi₁ : i₁ ∈ v.subset := by
      have hm : i₁ ∈ v.subset ∩ ({i₁, i₂} : Finset (Fin N)) := by
        rw [heq]; exact mem_insert_self i₁ {i₂}
      exact (mem_inter.mp hm).1
    have hi₂ : i₂ ∈ v.subset := by
      have hm : i₂ ∈ v.subset ∩ ({i₁, i₂} : Finset (Fin N)) := by
        rw [heq]; exact mem_insert_of_mem (mem_singleton_self i₂)
      exact (mem_inter.mp hm).1
    exact walkReadout_eq_some_of_unique hM huniq hcond.2.2 hi₁ hi₂
  by_cases hout : out = some ⟨(i₁, i₂), huniq.1⟩
  · subst hout
    simp only [↓reduceIte]
    have hsq : ‖syncedState (m := m) x φ‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    have hprob : measureProb (syncedState (m := m) x φ)
        {p | walkReadout N r m p = some ⟨(i₁, i₂), huniq.1⟩} = 1 := by
      rw [measureProb, ← hsq, EuclideanSpace.norm_sq_eq]
      refine sum_subset (subset_univ _) fun p _ hp ↦ ?_
      rw [mem_filter] at hp
      have hz : (syncedState (m := m) x φ).ofLp p = 0 := by
        by_contra hne
        exact hp ⟨mem_univ _, hsupp p hne⟩
      simp [hz]
    simp [hprob]
  · simp only [hout, ↓reduceIte]
    have hprob : measureProb (syncedState (m := m) x φ)
        {p | walkReadout N r m p = out} = 0 := by
      rw [measureProb]
      refine sum_eq_zero fun p hp ↦ ?_
      have hout_p : walkReadout N r m p = out := (mem_filter.mp hp).2
      have hz : (syncedState (m := m) x φ).ofLp p = 0 := by
        by_contra hne
        exact hout (hout_p.symm.trans (hsupp p hne))
      simp [hz]
    simp [hprob]

end Papers.arxiv_2211_05443
