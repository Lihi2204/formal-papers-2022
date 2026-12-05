module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Themis Gouleakis, Konstantinos Lakis,
   Golnoosh Shahkarami, "Learning-Augmented Algorithms for Online TSP on the Line",
   arXiv:2206.00655, https://arxiv.org/abs/2206.00655. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00655.KnownNClosedInv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Motion-Segment Preservation of `GoldInv`

This module proves that following the timed plan emitted by `fwGoldStepper` between consecutive
arrival times preserves `GoldInv` across all four atomic modes: returning to `0`, moving left,
hold mode on the left (`GoldInv_hold_left`), and moving right toward `0` and crossing into the
reflected side (`GoldInv_move_right_to_zero`, `GoldInv_motion_left`, `GoldInv_motion`).

## Main results
* `GoldInv_motion`: single-step motion preservation of `GoldInv` for `fwGoldStepper` on both sides.
-/

namespace Papers.arxiv_2206_00655

public section

/-! ### Segment-Clipping / `evalTimedPts` Helpers -/

private theorem negWpList_invol (l : List (ℝ × ℝ)) : negWpList (negWpList l) = l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨t, x⟩
    simp only [negWpList_cons, neg_neg]
    exact congrArg ((t, x) :: ·) ih

private theorem hitsSegList_clip_iff {tMax : ℝ} {a : ℝ × ℝ} {rest : List (ℝ × ℝ)}
    (hc : (a :: rest).IsChain WpStep) (hle : a.1 ≤ tMax) (y : ℝ) :
    hitsSegList y (a :: clipTimedTail tMax a rest) ↔
      ∃ u : ℝ, a.1 ≤ u ∧ u ≤ tMax ∧ evalTimedPts (a :: rest) u = y := by
  constructor
  · exact hitsSegList_clip_mem hc hle
  · rintro ⟨u, hu1, hu2, rfl⟩
    exact hitsSegList_of_evalTimedPts hc hu1 hu2

private theorem linInterp_unit_pos {t x y u : ℝ} (hu1 : t ≤ u) (hu2 : u ≤ t + (y - x)) :
    linInterp t x (t + (y - x)) y u = x + (u - t) := by
  rw [linInterp_eq_ite]
  split_ifs with heq
  · linarith
  · have hne : y - x ≠ 0 := by intro h; apply heq; linarith
    have hsimp : t + (y - x) - t = y - x := by ring
    rw [hsimp]; field_simp [hne]

private theorem linInterp_unit_neg {t x y u : ℝ} (hu1 : t ≤ u) (hu2 : u ≤ t + (x - y)) :
    linInterp t x (t + (x - y)) y u = x - (u - t) := by
  rw [linInterp_eq_ite]
  split_ifs with heq
  · linarith
  · have hne : x - y ≠ 0 := by intro h; apply heq; linarith
    have hsimp : t + (x - y) - t = x - y := by ring
    rw [hsimp]; field_simp [hne]; ring

/-- Unserved pairs in `U` whose positions are not hit by the segment list `segs`. -/
@[expose] public noncomputable def filterOutHits (U : Finset (ℝ × ℝ))
    (segs : List (ℝ × ℝ)) : Finset (ℝ × ℝ) := by
  classical
  exact U.filter fun q => ¬ hitsSegList q.1 segs

public theorem mem_filterOutHits (U : Finset (ℝ × ℝ)) (segs : List (ℝ × ℝ)) (q : ℝ × ℝ) :
    q ∈ filterOutHits U segs ↔ q ∈ U ∧ ¬ hitsSegList q.1 segs := by
  classical
  unfold filterOutHits
  exact Finset.mem_filter

/-- Filtered unserved set after following `((t, x) :: tail)` up to `t'`. -/
private noncomputable def filterOutPlan (U : Finset (ℝ × ℝ)) (t x : ℝ)
    (tail : List (ℝ × ℝ)) (t' : ℝ) : Finset (ℝ × ℝ) := by
  classical
  exact U.filter fun q => ¬ ∃ u : ℝ, t ≤ u ∧ u ≤ t' ∧ evalTimedPts ((t, x) :: tail) u = q.1

private theorem filterOutPlan_eq_clip {U : Finset (ℝ × ℝ)} {t x t' : ℝ}
    {tail : List (ℝ × ℝ)} (hc : ((t, x) :: tail).IsChain WpStep) (htt' : t ≤ t') :
    filterOutHits U ((t, x) :: clipTimedTail t' (t, x) tail) =
      filterOutPlan U t x tail t' := by
  classical
  ext q
  simp only [mem_filterOutHits, filterOutPlan, Finset.mem_filter, hitsSegList_clip_iff hc htt']

private theorem filterOutPlan_negWpList (U : Finset (ℝ × ℝ)) (t x : ℝ)
    (tail : List (ℝ × ℝ)) (t' : ℝ) :
    filterOutPlan (negPairs U) t (-x) (negWpList tail) t' =
      negPairs (filterOutPlan U t x tail t') := by
  classical
  ext q
  simp only [filterOutPlan, Finset.mem_filter, mem_negPairs]
  have hev : ∀ u, evalTimedPts ((t, -x) :: negWpList tail) u = -evalTimedPts ((t, x) :: tail) u :=
    fun u => by
      have := evalTimedPts_negWpList ((t, x) :: tail) u
      simpa [negWpList_cons] using this
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
    refine ⟨a, ⟨ha, fun ⟨u, hu1, hu2, hueq⟩ => hnot ⟨u, hu1, hu2, ?_⟩⟩, rfl⟩
    rw [hev u, hueq]; rfl
  · rintro ⟨a, ⟨ha, hnot⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, fun ⟨u, hu1, hu2, hueq⟩ => hnot ⟨u, hu1, hu2, ?_⟩⟩
    rw [hev u] at hueq; rw [negPair_fst] at hueq; linarith

private theorem filterOutPlan_cons_le {U : Finset (ℝ × ℝ)} {t x t₁ x₁ t' : ℝ}
    {rest : List (ℝ × ℝ)} (hc : ((t, x) :: (t₁, x₁) :: rest).IsChain WpStep)
    (ht : t ≤ t') (ht' : t' ≤ t₁) :
    filterOutPlan U t x ((t₁, x₁) :: rest) t' =
      filterOutInterval U
        (min x (evalTimedPts ((t, x) :: (t₁, x₁) :: rest) t'))
        (max x (evalTimedPts ((t, x) :: (t₁, x₁) :: rest) t')) := by
  classical
  have hab : WpStep (t, x) (t₁, x₁) := by cases hc with | cons_cons h _ => exact h
  have hEq_eval : evalTimedPts ((t, x) :: (t₁, x₁) :: rest) t' = linInterp t x t₁ x₁ t' := by
    simp [evalTimedPts_cons, ht']
  set x' := evalTimedPts ((t, x) :: (t₁, x₁) :: rest) t'
  ext q
  simp only [filterOutPlan, Finset.mem_filter, mem_filterOutInterval]
  refine and_congr_right fun _ => not_congr ⟨?_, ?_⟩
  · rintro ⟨u, hu1, hu2, hueq⟩
    have hub : u ≤ t₁ := hu2.trans ht'
    simp only [evalTimedPts_cons, hub, ↓reduceIte] at hueq
    rw [← hueq]
    by_cases hEq : t = t₁
    · have hxx1 : x₁ = x := by
        have h2 := hab.2; rw [hEq, sub_self, abs_nonpos_iff, sub_eq_zero] at h2; exact h2
      have hx'eq : x' = x := by
        rw [show x' = linInterp t x t₁ x₁ t' from hEq_eval, linInterp_of_eq hEq, hxx1]
      rw [linInterp_of_eq hEq, hxx1, hx'eq, min_self, max_self]
      exact ⟨le_rfl, le_rfl⟩
    · have hpos : 0 < t₁ - t :=
        lt_of_le_of_ne (sub_nonneg.mpr hab.1) (Ne.symm (sub_ne_zero.mpr (Ne.symm hEq)))
      have hy1 : linInterp t x t₁ x₁ u = x + (x₁ - x) * ((u - t) / (t₁ - t)) :=
        linInterp_of_ne hEq
      have hy2 : x' = x + (x₁ - x) * ((t' - t) / (t₁ - t)) := by
        rw [show x' = linInterp t x t₁ x₁ t' from hEq_eval, linInterp_of_ne hEq]
      have hr1 : 0 ≤ (u - t) / (t₁ - t) := div_nonneg (sub_nonneg.mpr hu1) (le_of_lt hpos)
      have hr2 : (u - t) / (t₁ - t) ≤ (t' - t) / (t₁ - t) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
      rcases le_total x x₁ with hle | hle
      · have h1 : x ≤ linInterp t x t₁ x₁ u := by rw [hy1]; nlinarith
        have h2 : linInterp t x t₁ x₁ u ≤ x' := by rw [hy1, hy2]; nlinarith
        exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
      · have h1 : linInterp t x t₁ x₁ u ≤ x := by rw [hy1]; nlinarith
        have h2 : x' ≤ linInterp t x t₁ x₁ u := by rw [hy1, hy2]; nlinarith
        exact ⟨(min_le_right _ _).trans h2, h1.trans (le_max_left _ _)⟩
  · rintro ⟨h1, h2⟩
    by_cases heq : x = x'
    · rw [heq, min_self] at h1
      rw [heq, max_self] at h2
      have hqx : q.1 = x' := le_antisymm h2 h1
      exact ⟨t', ht, le_rfl, hqx.symm⟩
    · have hne : t ≠ t₁ := by
        intro h; apply heq
        have hxx1 : x₁ = x := by
          have h2 := hab.2; rw [h, sub_self, abs_nonpos_iff, sub_eq_zero] at h2; exact h2
        rw [show x' = linInterp t x t₁ x₁ t' from hEq_eval, linInterp_of_eq h, hxx1]
      have hpos : 0 < t₁ - t :=
        lt_of_le_of_ne (sub_nonneg.mpr hab.1) (Ne.symm (sub_ne_zero.mpr (Ne.symm hne)))
      have hpos' : 0 < t' - t := by
        by_contra hle0; push Not at hle0
        have ht'eq : t' = t := le_antisymm (by linarith) ht
        apply heq
        rw [show x' = linInterp t x t₁ x₁ t' from hEq_eval, ht'eq, linInterp_of_ne hne]; simp
      set θ := (q.1 - x) / (x' - x)
      have hθ0 : 0 ≤ θ := by
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · rw [min_eq_left (le_of_lt hlt)] at h1
          exact div_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (le_of_lt hlt))
        · rw [max_eq_left (le_of_lt hgt)] at h2
          exact div_nonneg_of_nonpos (sub_nonpos.mpr h2) (sub_nonpos.mpr (le_of_lt hgt))
      have hθ1 : θ ≤ 1 := by
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · rw [max_eq_right (le_of_lt hlt)] at h2
          exact (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
        · rw [min_eq_right (le_of_lt hgt)] at h1
          rw [div_le_one_of_neg (sub_neg.mpr hgt)]; linarith
      set u := t + θ * (t' - t)
      refine ⟨u, by nlinarith, by nlinarith, ?_⟩
      have hub : u ≤ t₁ := by nlinarith
      simp only [evalTimedPts_cons, hub, ↓reduceIte, linInterp_of_ne hne]
      have hx'_def : x' - x = (x₁ - x) * ((t' - t) / (t₁ - t)) := by
        rw [show x' = linInterp t x t₁ x₁ t' from hEq_eval, linInterp_of_ne hne]; ring
      have hxne : x' - x ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
      have hmul : (x₁ - x) * ((u - t) / (t₁ - t)) = θ * (x' - x) := by
        rw [hx'_def]; simp only [u]; field_simp [hpos.ne']; ring
      rw [hmul]; simp only [θ]; field_simp [hxne]; ring

private theorem filterOutPlan_cons_gt {U : Finset (ℝ × ℝ)} {t x t₁ x₁ t' : ℝ}
    {rest : List (ℝ × ℝ)} (hc : ((t, x) :: (t₁, x₁) :: rest).IsChain WpStep)
    (ht : t ≤ t₁) (ht' : t₁ ≤ t') :
    filterOutPlan U t x ((t₁, x₁) :: rest) t' =
      filterOutPlan (filterOutInterval U (min x x₁) (max x x₁)) t₁ x₁ rest t' := by
  classical
  have hrest : ((t₁, x₁) :: rest).IsChain WpStep := by cases hc with | cons_cons _ h => exact h
  have hseg1 := filterOutPlan_cons_le (U := U) hc ht le_rfl
  have hev_t1 : evalTimedPts ((t, x) :: (t₁, x₁) :: rest) t₁ = x₁ := by
    simp only [evalTimedPts_cons, le_rfl, ↓reduceIte, linInterp_right]
  rw [hev_t1] at hseg1
  ext q
  simp only [filterOutPlan, Finset.mem_filter, mem_filterOutInterval]
  constructor
  · rintro ⟨hq, hnot⟩
    refine ⟨⟨hq, ?_⟩, ?_⟩
    · intro hmid
      have hmem : q ∉ filterOutInterval U (min x x₁) (max x x₁) := fun h =>
        ((mem_filterOutInterval U _ _ q).mp h).2 hmid
      rw [← hseg1] at hmem
      simp only [filterOutPlan, Finset.mem_filter, hq, true_and, not_not] at hmem
      rcases hmem with ⟨u, hu1, hu2, hueq⟩
      exact hnot ⟨u, hu1, hu2.trans ht', hueq⟩
    · rintro ⟨u, hu1, hu2, hueq⟩
      apply hnot
      refine ⟨u, ht.trans hu1, hu2, ?_⟩
      by_cases hub : u ≤ t₁
      · have heq : u = t₁ := le_antisymm hub hu1
        subst heq; rw [hev_t1]; rw [evalTimedPts_head hrest] at hueq; simpa using hueq
      · simp only [evalTimedPts_cons, hub, ↓reduceIte]; exact hueq
  · rintro ⟨⟨hq, hnot1⟩, hnot2⟩
    refine ⟨hq, ?_⟩
    rintro ⟨u, hu1, hu2, hueq⟩
    by_cases hub : u ≤ t₁
    · have hmem : q ∉ filterOutPlan U t x ((t₁, x₁) :: rest) t₁ := by
        simp only [filterOutPlan, Finset.mem_filter, hq, true_and, not_not]
        exact ⟨u, hu1, hub, hueq⟩
      rw [hseg1] at hmem
      exact hmem ((mem_filterOutInterval U _ _ q).mpr ⟨hq, hnot1⟩)
    · simp only [evalTimedPts_cons, hub, ↓reduceIte] at hueq
      exact hnot2 ⟨u, le_of_not_ge hub, hu2, hueq⟩

private theorem filterOutPlan_nil {U : Finset (ℝ × ℝ)} {t x t' : ℝ} (ht : t ≤ t') :
    filterOutPlan U t x [] t' = filterOutInterval U x x := by
  classical
  ext q
  unfold filterOutPlan
  rw [Finset.mem_filter, mem_filterOutInterval]
  simp only [evalTimedPts_singleton]
  refine and_congr_right fun _ => not_congr ⟨?_, ?_⟩
  · rintro ⟨_, _, _, rfl⟩; exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨t, le_rfl, ht, (le_antisymm h2 h1).symm⟩

private theorem filterOutInterval_comp_right {U : Finset (ℝ × ℝ)} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    filterOutInterval (filterOutInterval U a b) b c = filterOutInterval U a c := by
  classical
  ext q
  simp only [mem_filterOutInterval]
  constructor
  · rintro ⟨⟨hq, h1⟩, h2⟩
    exact ⟨hq, fun ⟨ha, hc⟩ => by
      rcases le_or_gt q.1 b with hle | hgt
      · exact h1 ⟨ha, hle⟩
      · exact h2 ⟨le_of_lt hgt, hc⟩⟩
  · rintro ⟨hq, h⟩
    exact ⟨⟨hq, fun ⟨h1, h2⟩ => h ⟨h1, h2.trans hbc⟩⟩,
      fun ⟨h1, h2⟩ => h ⟨hab.trans h1, h2⟩⟩

/-- Shared plan-level wrapper around `GoldInv_return_zero` for returning along `[(t - x, 0)]`. -/
private theorem GoldInv_return_plan {t t' x : ℝ} {S U : Finset (ℝ × ℝ)}
    (H : GoldInv t x S U) (hx : x ≤ 0) (hxLu : x ≤ unservLeft U)
    (hRu0 : unservRight U = 0) (htt' : t ≤ t') :
    GoldInv t' (evalTimedPts ((t, x) :: [(t - x, 0)]) t') S
      (filterOutPlan U t x [(t - x, 0)] t') := by
  have hch : ((t, x) :: [(t - x, 0)]).IsChain WpStep :=
    List.IsChain.cons_cons
      ⟨by linarith, by rw [zero_sub, abs_neg, abs_of_nonpos hx]; linarith⟩
      (List.IsChain.singleton _)
  have hret := GoldInv_return_zero H hx hxLu hRu0 htt'
  by_cases hle : t' ≤ t - x
  · have hx_r : evalTimedPts ((t, x) :: [(t - x, 0)]) t' = x + (t' - t) := by
      simp only [evalTimedPts_cons, hle, ↓reduceIte]
      have h := linInterp_unit_pos (t := t) (x := x) (y := 0) (u := t') htt' (by linarith)
      simpa [zero_sub, sub_eq_add_neg] using h
    have hU_r : filterOutPlan U t x [(t - x, 0)] t' = filterOutInterval U x (x + (t' - t)) := by
      have h1 := filterOutPlan_cons_le (U := U) hch htt' hle
      rw [hx_r, min_eq_left (by linarith), max_eq_right (by linarith)] at h1
      exact h1
    rw [hx_r, hU_r]
    simpa [hle] using hret
  · push Not at hle
    have hx_r : evalTimedPts ((t, x) :: [(t - x, 0)]) t' = 0 := by
      simp [evalTimedPts_cons, evalTimedPts_singleton, not_le.mpr hle]
    have hU_r : filterOutPlan U t x [(t - x, 0)] t' = filterOutInterval U x 0 := by
      have h1 := filterOutPlan_cons_gt (U := U) hch (by linarith) (le_of_lt hle)
      rw [filterOutPlan_nil (le_of_lt hle), min_eq_left hx, max_eq_right hx,
        filterOutInterval_comp_right hx le_rfl] at h1
      exact h1
    rw [hx_r, hU_r]
    simpa [not_le.mpr hle] using hret

/-! ### Atomic Motion Segment 3: Hold Mode on the Left (`x < 0, x ≤ Lu, 0 < Ru ≤ La`) -/

/-- Hold mode on the left (`x < 0, x ≤ Lu, 0 < Ru ≤ La`) preserves `GoldInv` for any `t' ≥ t`. -/
private theorem GoldInv_hold_left {t t' x : ℝ} {S U : Finset (ℝ × ℝ)}
    (H : GoldInv t x S U) (hx : x < 0) (hLu : x ≤ unservLeft U)
    (hRu_pos : 0 < unservRight U) (hRu_le : unservRight U ≤ -pairsLeft S ⟨(0, 0), H.h0⟩)
    (htt' : t ≤ t') :
    let tail := holdLeftTail t x (unservRight U) (reqPairBound S ⟨(0, 0), H.h0⟩)
    GoldInv t' (evalTimedPts ((t, x) :: tail) t') S (filterOutPlan U t x tail t') := by
  classical
  have hS : S.Nonempty := ⟨(0, 0), H.h0⟩
  set Ru := unservRight U
  set rR := relAtRight U Ru
  set Bt := reqPairBound S hS
  set La := -pairsLeft S hS
  set p₀ := -x
  set pHold := max 0 ((cRatio - 1) * Bt - 2 * Ru)
  set tLeave := cRatio * Bt - 2 * Ru - p₀
  set tail := holdLeftTail t x Ru Bt
  set x' := evalTimedPts ((t, x) :: tail) t'
  set U' := filterOutPlan U t x tail t'
  have htail_def : tail =
      if t ≥ Bt ∨ p₀ ≤ pHold then []
      else if tLeave ≤ t then [(t + (p₀ - pHold), -pHold)]
      else [(tLeave, x), (tLeave + (p₀ - pHold), -pHold)] := rfl
  have hmemR : (Ru, rR) ∈ S := H.hsub (exists_unservRight_rel hRu_pos)
  have hBt4 : 4 * Ru ≤ Bt := by
    linarith [two_span_le_reqPairBound (S := S) (hS := hS), le_pairsRight (hS := hS) hmemR]
  have hpHold_val : pHold = (cRatio - 1) * Bt - 2 * Ru := by
    dsimp only [pHold]; apply max_eq_right; rw [cRatio_eq]; linarith
  have hpHold_pos : 0 < pHold := by rw [hpHold_val, cRatio_eq]; linarith
  have hhold_old : t + 4 * p₀ ≥ 5 * Ru ∨ rR + p₀ ≥ 2 * Ru :=
    (H.hsideL (le_of_lt hx)).1 hRu_pos hRu_le (Or.inl hLu)
  have hfin_old : t + p₀ + 2 * Ru ≤ cRatio * max Bt t := by
    have h := goldInv_fin_le H
    rw [finishDist_eq_left_of_le_zero (le_of_lt hx) (unservLeft_nonpos U) (unservRight_nonneg U),
      abs_of_nonpos (by linarith : x - unservLeft U ≤ 0)] at h
    linarith
  have hhc := holdLeftTail_chain t x Ru Bt
  -- Extract the 6 uniform properties across all branches of `holdLeftTail`.
  have hcore : x ≤ x' ∧ x' < 0 ∧ x' - x ≤ t' - t ∧
      t' + (-x') + 2 * Ru ≤ cRatio * max Bt t' ∧
      (t' + 4 * (-x') ≥ 5 * Ru ∨ rR + (-x') ≥ 2 * Ru) ∧
      U' = filterOutInterval U x x' := by
    by_cases h1 : t ≥ Bt ∨ p₀ ≤ pHold
    · have htail_eq : tail = [] := by rw [htail_def]; simp only [h1, ↓reduceIte]
      have hx'eq : x' = x := by simp [x', htail_eq, evalTimedPts_singleton]
      have hU'eq : U' = filterOutInterval U x x' := by
        rw [hx'eq]; simp [U', htail_eq, filterOutPlan_nil htt']
      refine ⟨by linarith, by linarith, by linarith, ?_, ?_, hU'eq⟩
      · rw [hx'eq]
        rcases h1 with htB | hpLe
        · rw [max_eq_right htB] at hfin_old
          have hm : t' ≤ max Bt t' := le_max_right _ _
          rw [cRatio_eq] at *; linarith
        · have hm1 : Bt ≤ max Bt t' := le_max_left _ _
          have hm2 : t' ≤ max Bt t' := le_max_right _ _
          rw [hpHold_val] at hpLe
          rw [cRatio_eq] at *; linarith
      · rw [hx'eq]
        rcases hhold_old with h | h
        · left; linarith
        · right; linarith
    · have h1' := h1
      push Not at h1'
      rcases h1' with ⟨htBt, hpGt⟩
      rw [max_eq_left (le_of_lt htBt)] at hfin_old
      by_cases h2 : tLeave ≤ t
      · have htail_eq : tail = [(t + (p₀ - pHold), -pHold)] := by
          rw [htail_def]; simp only [h1, h2, ↓reduceIte]
        have hch : ((t, x) :: [(t + (p₀ - pHold), -pHold)]).IsChain WpStep := by
          rw [← htail_eq]; exact hhc
        by_cases hmid : t' ≤ t + (p₀ - pHold)
        · have hx'eq : x' = x + (t' - t) := by
            simp only [x', htail_eq, evalTimedPts_cons, hmid, ↓reduceIte]
            have hdiff : -pHold - x = p₀ - pHold := by dsimp only [p₀]; ring
            have h := linInterp_unit_pos (t := t) (x := x) (y := -pHold) (u := t') htt'
              (by linarith)
            rwa [hdiff] at h
          have hU'eq : U' = filterOutInterval U x x' := by
            have h := filterOutPlan_cons_le (U := U) hch htt' hmid
            rw [← htail_eq] at h
            change U' = filterOutInterval U (min x x') (max x x') at h
            rw [min_eq_left (by linarith), max_eq_right (by linarith)] at h
            exact h
          refine ⟨by linarith, by linarith, by linarith, ?_, ?_, hU'eq⟩
          · have hm : Bt ≤ max Bt t' := le_max_left _ _
            rw [cRatio_eq] at *; linarith
          · left; rw [hpHold_val] at hpGt
            dsimp only [tLeave] at h2; rw [cRatio_eq] at *; linarith
        · push Not at hmid
          have hx'eq : x' = -pHold := by
            simp [x', htail_eq, evalTimedPts_cons, evalTimedPts_singleton, not_le.mpr hmid]
          have hU'eq : U' = filterOutInterval U x x' := by
            have hgt := filterOutPlan_cons_gt (U := U) hch (by linarith) (le_of_lt hmid)
            rw [filterOutPlan_nil (le_of_lt hmid)] at hgt
            have hmin : min x (-pHold) = x := min_eq_left (by linarith)
            have hmax : max x (-pHold) = -pHold := max_eq_right (by linarith)
            rw [hmin, hmax, filterOutInterval_comp_right (by linarith) le_rfl] at hgt
            simpa [U', htail_eq, hx'eq] using hgt
          refine ⟨by linarith, by linarith, by linarith, ?_, ?_, hU'eq⟩
          · rw [hx'eq, neg_neg, hpHold_val]
            have hm1 : Bt ≤ max Bt t' := le_max_left _ _
            have hm2 : t' ≤ max Bt t' := le_max_right _ _
            rw [cRatio_eq] at *; linarith
          · left; rw [hx'eq, neg_neg, hpHold_val] at *
            dsimp only [tLeave] at h2; rw [cRatio_eq] at *; linarith
      · have h2' := h2
        push Not at h2'
        have htail_eq : tail = [(tLeave, x), (tLeave + (p₀ - pHold), -pHold)] := by
          rw [htail_def]; simp only [h1, h2, ↓reduceIte]
        have hch : ((t, x) :: [(tLeave, x), (tLeave + (p₀ - pHold), -pHold)]).IsChain WpStep := by
          rw [← htail_eq]; exact hhc
        have hch2 : ((tLeave, x) :: [(tLeave + (p₀ - pHold), -pHold)]).IsChain WpStep := by
          cases hch with | cons_cons _ h => exact h
        by_cases h1a : t' ≤ tLeave
        · have hx'eq : x' = x := by
            simp only [x', htail_eq, evalTimedPts_cons, h1a, ↓reduceIte, linInterp_self]
          have hU'eq : U' = filterOutInterval U x x' := by
            have h := filterOutPlan_cons_le (U := U) hch htt' h1a
            rw [← htail_eq] at h
            change U' = filterOutInterval U (min x x') (max x x') at h
            rw [min_eq_left (by linarith), max_eq_right (by linarith)] at h
            exact h
          refine ⟨by linarith, by linarith, by linarith, ?_, ?_, hU'eq⟩
          · rw [hx'eq]
            have hm : Bt ≤ max Bt t' := le_max_left _ _
            dsimp only [tLeave] at h1a; rw [cRatio_eq] at *; linarith
          · rw [hx'eq]
            rcases hhold_old with h | h
            · left; linarith
            · right; linarith
        · push Not at h1a
          have hgt1 := filterOutPlan_cons_gt (U := U) hch (le_of_lt h2') (le_of_lt h1a)
          rw [min_self, max_self] at hgt1
          by_cases h1b : t' ≤ tLeave + (p₀ - pHold)
          · have hx'eq : x' = x + (t' - tLeave) := by
              simp only [x', htail_eq, evalTimedPts_cons, not_le.mpr h1a, h1b, ↓reduceIte]
              have hdiff : -pHold - x = p₀ - pHold := by dsimp only [p₀]; ring
              have h := linInterp_unit_pos (t := tLeave) (x := x) (y := -pHold) (u := t')
                (le_of_lt h1a) (by linarith)
              rwa [hdiff] at h
            have hU'eq : U' = filterOutInterval U x x' := by
              have h2f := filterOutPlan_cons_le (U := filterOutInterval U x x) hch2
                (le_of_lt h1a) h1b
              have hev2 : evalTimedPts ((tLeave, x) :: [(tLeave + (p₀ - pHold), -pHold)]) t' =
                  x' := by
                simp only [x', htail_eq, evalTimedPts_cons, not_le.mpr h1a, ↓reduceIte]
              rw [hev2, min_eq_left (by linarith), max_eq_right (by linarith),
                filterOutInterval_comp_right le_rfl (by linarith)] at h2f
              simpa [U', htail_eq, hgt1] using h2f
            refine ⟨by linarith, by linarith, by linarith, ?_, ?_, hU'eq⟩
            · have hm : Bt ≤ max Bt t' := le_max_left _ _
              dsimp only [tLeave] at hx'eq h1b; rw [cRatio_eq] at *; linarith
            · left; rw [hpHold_val] at hpGt
              dsimp only [tLeave] at hx'eq h1b; rw [cRatio_eq] at *; linarith
          · push Not at h1b
            have hx'eq : x' = -pHold := by
              simp [x', htail_eq, evalTimedPts_cons, evalTimedPts_singleton,
                not_le.mpr h1a, not_le.mpr h1b]
            have hU'eq : U' = filterOutInterval U x x' := by
              have h2f := filterOutPlan_cons_gt (U := filterOutInterval U x x) hch2
                (by linarith) (le_of_lt h1b)
              rw [filterOutPlan_nil (le_of_lt h1b),
                min_eq_left (by linarith), max_eq_right (by linarith),
                filterOutInterval_comp_right le_rfl (by linarith),
                filterOutInterval_comp_right (by linarith) le_rfl] at h2f
              simpa [U', htail_eq, hx'eq, hgt1] using h2f
            refine ⟨by linarith, by linarith, by linarith, ?_, ?_, hU'eq⟩
            · rw [hx'eq, neg_neg, hpHold_val]
              have hm1 : Bt ≤ max Bt t' := le_max_left _ _
              have hm2 : t' ≤ max Bt t' := le_max_right _ _
              rw [cRatio_eq] at *; linarith
            · left; rw [hx'eq, neg_neg, hpHold_val] at *
              dsimp only [tLeave] at h1b; rw [cRatio_eq] at *; linarith
  -- Now prove all fields of `GoldInv` uniformly from `hcore`.
  rcases hcore with ⟨hxx', hx'neg, hdx, hfin_hold, hhold', hU'eq⟩
  have hU'sub : U' ⊆ U := by rw [hU'eq]; exact filterOutInterval_subset U x x'
  have hRu_eq : unservRight U' = Ru := by
    rw [hU'eq]; exact (unservRight_filterOutInterval_nonpos (le_of_lt hx'neg)).1
  have hrR_eq : relAtRight U' Ru = rR := by
    rw [hU'eq]; exact (unservRight_filterOutInterval_nonpos (le_of_lt hx'neg)).2 hRu_pos
  have hLu'_ge : x' ≤ unservLeft U' := by
    refine le_unservLeft_of_forall (le_of_lt hx'neg) fun q hq => ?_
    rw [hU'eq] at hq
    rcases (mem_filterOutInterval U x x' q).mp hq with ⟨hqU, hnot⟩
    have hqge : x ≤ q.1 := hLu.trans (unservLeft_le hqU)
    by_contra hlt; push Not at hlt
    exact hnot ⟨hqge, le_of_lt hlt⟩
  have hx'_t' : |x'| ≤ t' := by
    rw [abs_of_neg hx'neg]
    linarith [(abs_le.mp H.hx_t).1]
  refine ⟨H.h0, hU'sub.trans H.hsub, by linarith [H.ht0], hx'_t',
    ⟨by linarith [H.hx_bounds.1], (le_of_lt hx'neg).trans (pairsRight_nonneg H.h0)⟩,
    fun q hq => ⟨(H.hrel_bounds q hq).1, (H.hrel_bounds q hq).2.trans htt'⟩,
    ?_, ?_, ?_, ?_, fun h => by linarith⟩
  · -- `hhistL`
    intro hall
    rcases eq_or_lt_of_le H.hx_bounds.1 with hxeq | hxgt
    · have htx : -x ≤ t := by linarith [(abs_le.mp H.hx_t).1]
      linarith
    · have hLold : ∀ q ∈ U, pairsLeft S hS < q.1 := fun q hq => by
        linarith [unservLeft_le hq]
      linarith [H.hhistL hLold]
  · -- `hhistR`
    intro hall
    have hRold : ∀ q ∈ U, q.1 < pairsRight S hS := fun q hq => by
      by_contra hge; push Not at hge
      have hqpos : 0 < q.1 :=
        lt_of_lt_of_le hRu_pos (by linarith [le_pairsRight (hS := hS) hmemR])
      have hqU' : q ∈ U' := by
        rw [hU'eq]; exact (mem_filterOutInterval U x x' q).mpr ⟨hq, fun ⟨_, h2⟩ => by linarith⟩
      linarith [hall q hqU']
    linarith [H.hhistR hRold]
  · -- `hsafe`
    intro a b ha hb
    rw [hRu_eq]
    set T := insert (a, t') (insert (b, t') S)
    have hT : T.Nonempty := Finset.insert_nonempty _ _
    set B2 := reqPairBound T hT
    have hBt_B2 : Bt ≤ B2 :=
      reqPairBound_mono ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
    have ht'_B2 : t' ≤ B2 := by
      have := single_le_reqPairBound (hS := hT) (Finset.mem_insert_self (a, t') _)
      linarith [abs_nonneg a]
    set L' := -min (unservLeft U') a
    set R' := max Ru b
    have hL'_eq : min (unservLeft U') a = -L' := by dsimp only [L']; ring
    rw [hL'_eq]
    rcases le_or_gt L' (-x') with hL_le | hL_gt
    · have hfd : finishDist x' (-L') R' = -x' + 2 * R' := by
        rw [finishDist_eq_left_of_le_zero (le_of_lt hx'neg)
            (by dsimp only [L']; linarith [min_le_right (unservLeft U') a])
            ((unservRight_nonneg U).trans (le_max_left _ _)),
          abs_of_nonpos (by linarith)]
        ring
      rw [hfd]
      rcases le_or_gt b Ru with hbRu | hRub
      · rw [show R' = Ru from max_eq_left hbRu]
        have hm : max Bt t' ≤ B2 := max_le hBt_B2 ht'_B2
        have hc : 0 ≤ cRatio := by rw [cRatio_eq]; norm_num
        linarith [hfin_hold, mul_le_mul_of_nonneg_left hm hc]
      · rw [show R' = b from max_eq_right (le_of_lt hRub)]
        have hB_tb : t' + b ≤ B2 := by
          have := single_le_reqPairBound (hS := hT)
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          rwa [abs_of_nonneg hb] at this
        have hB_sp : 2 * (b + (-x')) ≤ B2 := by
          have hL_le' : pairsLeft T hT ≤ pairsLeft S hS :=
            Finset.le_inf' hS Prod.fst fun q hq =>
              pairsLeft_le (S := T) (hS := hT)
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq))
          have hb_le : b ≤ pairsRight T hT :=
            le_pairsRight (S := T) (hS := hT)
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          linarith [two_span_le_reqPairBound (S := T) (hS := hT), H.hx_bounds.1]
        rw [cRatio_eq]; linarith
    · have ha_lt : a < unservLeft U' := by
        by_contra h; push Not at h
        dsimp only [L'] at hL_gt; rw [min_eq_left h] at hL_gt; linarith
      have ha_eq : a = -L' := by
        dsimp only [L']; rw [min_eq_right (le_of_lt ha_lt)]; ring
      have hB_sL : t' + L' ≤ B2 := by
        have := single_le_reqPairBound (hS := hT) (Finset.mem_insert_self (a, t') _)
        rw [ha_eq, abs_neg, abs_of_pos (by linarith)] at this; exact this
      rcases le_or_gt b Ru with hbRu | hRub
      · rw [show R' = Ru from max_eq_left hbRu]
        have hfd : finishDist x' (-L') Ru = 2 * L' - (-x') + 2 * Ru := by
          rw [finishDist_eq_left_of_le_zero (le_of_lt hx'neg) (by linarith) (le_of_lt hRu_pos),
            abs_of_nonneg (by linarith)]
          ring
        rw [hfd]
        have hB_sp : 2 * (Ru + L') ≤ B2 := by
          have ha_ge : pairsLeft T hT ≤ -L' := by
            rw [← ha_eq]; exact pairsLeft_le (S := T) (hS := hT) (Finset.mem_insert_self _ _)
          have hR_le : Ru ≤ pairsRight T hT :=
            le_pairsRight (S := T) (hS := hT)
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmemR))
          linarith [two_span_le_reqPairBound (S := T) (hS := hT)]
        have hB_pair : min (rR + (Ru + L') + L') (t' + (Ru + L') + Ru) ≤ B2 := by
          have h1 := pairCost_le_reqPairBound (hS := hT)
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmemR))
            (Finset.mem_insert_self (a, t') _)
          rw [pairCost_eq, ha_eq] at h1
          have ha1 : |Ru - -L'| = Ru + L' := by
            rw [show Ru - -L' = Ru + L' by ring, abs_of_pos (by linarith)]
          have ha2 : |-L'| = L' := by rw [abs_neg, abs_of_pos (by linarith)]
          have ha3 : |Ru| = Ru := abs_of_pos hRu_pos
          rwa [ha1, ha2, ha3] at h1
        have hres := hold_safePair_arith (s := t') (p := -x') (Ru := Ru) (rR := rR) (Bt := Bt)
          (L' := L') (B2 := B2) (by linarith) hBt4 hBt_B2 hB_sL hB_sp hB_pair hhold'
        linarith
      · rw [show R' = b from max_eq_right (le_of_lt hRub)]
        have hB_sR : t' + b ≤ B2 := by
          have := single_le_reqPairBound (hS := hT)
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          rwa [abs_of_nonneg hb] at this
        have hB_spR : 2 * (b + (-x')) ≤ B2 := by
          have hL_le' : pairsLeft T hT ≤ pairsLeft S hS :=
            Finset.le_inf' hS Prod.fst fun q hq =>
              pairsLeft_le (S := T) (hS := hT)
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq))
          have hb_le : b ≤ pairsRight T hT :=
            le_pairsRight (S := T) (hS := hT)
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          linarith [two_span_le_reqPairBound (S := T) (hS := hT), H.hx_bounds.1]
        have hB_spLR : 2 * (b + L') ≤ B2 := by
          have ha_ge : pairsLeft T hT ≤ -L' := by
            rw [← ha_eq]; exact pairsLeft_le (S := T) (hS := hT) (Finset.mem_insert_self _ _)
          have hb_le : b ≤ pairsRight T hT :=
            le_pairsRight (S := T) (hS := hT)
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          linarith [two_span_le_reqPairBound (S := T) (hS := hT)]
        have hB_pair : min (t' + (b + L') + L') (t' + (b + L') + b) ≤ B2 := by
          have h1 := pairCost_le_reqPairBound (hS := hT)
            (Finset.mem_insert_self (a, t') _)
            (Finset.mem_insert_of_mem (Finset.mem_insert_self (b, t') _))
          rw [pairCost_eq, ha_eq] at h1
          have ha1 : |-L' - b| = b + L' := by
            rw [show -L' - b = -(b + L') by ring, abs_neg, abs_of_pos (by linarith)]
          have ha2 : |b| = b := abs_of_nonneg hb
          have ha3 : |-L'| = L' := by rw [abs_neg, abs_of_pos (by linarith)]
          rw [ha1, ha2, ha3, min_comm] at h1; exact h1
        have hres := both_new_safePair_arith (s := t') (p := -x') (L' := L') (R' := b) (B2 := B2)
          (by linarith) hb hB_sR hB_spR hB_spLR hB_pair
        simpa [neg_neg] using hres
  · -- `hsideL`
    intro _
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _; rw [hRu_eq, hrR_eq]; exact hhold'
    · intro hfar; exfalso; rw [hRu_eq] at hfar; linarith
    · intro hlt; exfalso; linarith

/-! ### Atomic Motion Segment 4: Move Right to `0` (`x ≤ 0, La < Ru`) -/

/-- Moving right toward `0` from `(t, x)` (`x ≤ 0, La < Ru`) by `δ ∈ [0, -x]` preserves `GoldInv`
when either `x ≤ unservLeft U`, or `unservLeft U < x < 0` with `okRGold'`. -/
private theorem GoldInv_move_right_to_zero {t x δ : ℝ} {S U : Finset (ℝ × ℝ)}
    (H : GoldInv t x S U) (hx : x ≤ 0) (hfar : -pairsLeft S ⟨(0, 0), H.h0⟩ < unservRight U)
    (hmode : x ≤ unservLeft U ∨
      (unservLeft U < x ∧ x < 0 ∧
        okRGold' t x (unservLeft U) (relAtLeft U (unservLeft U)) (unservRight U)
          (reqPairBound S ⟨(0, 0), H.h0⟩)))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ -x) :
    GoldInv (t + δ) (x + δ) S (filterOutInterval U x (x + δ)) := by
  classical
  have hS : S.Nonempty := ⟨(0, 0), H.h0⟩
  set Lu := unservLeft U
  set Ru := unservRight U
  set rL := relAtLeft U Lu
  set rR := relAtRight U Ru
  set Bt := reqPairBound S hS
  set La := -pairsLeft S hS
  set x' := x + δ
  set t' := t + δ
  set U' := filterOutInterval U x x'
  have hU'sub : U' ⊆ U := filterOutInterval_subset U x x'
  have hx'0 : x' ≤ 0 := by linarith
  have hRu_pos : 0 < Ru := by linarith [pairsLeft_nonpos (hS := hS) H.h0]
  have hmemR : (Ru, rR) ∈ S := H.hsub (exists_unservRight_rel hRu_pos)
  have hRu_eq : unservRight U' = Ru := (unservRight_filterOutInterval_nonpos hx'0).1
  have hrR_eq : relAtRight U' Ru = rR := (unservRight_filterOutInterval_nonpos hx'0).2 hRu_pos
  have hfc_old := goldSide_farCross_zero (H.hsideL hx) hfar
  have hs_const : t' - x' = t - x := by dsimp only [t', x']; ring
  have hx'_t' : |x'| ≤ t' := by
    rw [abs_of_nonpos hx'0]
    linarith [(abs_le.mp H.hx_t).1]
  have hLu_mode1 : x ≤ Lu → x' ≤ unservLeft U' := fun hxLu =>
    le_unservLeft_of_forall hx'0 fun q hq => by
      rcases (mem_filterOutInterval U x x' q).mp hq with ⟨hqU, hnot⟩
      have hqge : x ≤ q.1 := hxLu.trans (unservLeft_le hqU)
      by_contra hlt; push Not at hlt; exact hnot ⟨hqge, le_of_lt hlt⟩
  have hLu_mode2 : Lu < x → unservLeft U' = Lu ∧ relAtLeft U' Lu = rL := fun hLux => by
    have hmemL := exists_unservLeft_rel (by linarith : Lu < 0)
    have hmemL' : (Lu, rL) ∈ U' :=
      (mem_filterOutInterval U x x' _).mpr ⟨hmemL, fun ⟨h1, _⟩ => by linarith⟩
    have hge : Lu ≤ unservLeft U' :=
      le_unservLeft_of_forall (unservLeft_nonpos U) fun q hq => unservLeft_le (hU'sub hq)
    have hEq : unservLeft U' = Lu := le_antisymm (unservLeft_le hmemL') hge
    refine ⟨hEq, relAtLeft_congr fun q hle => ?_⟩
    rw [mem_filterOutInterval]
    exact ⟨fun h => h.1, fun hq => ⟨hq, fun ⟨h1, _⟩ => by linarith⟩⟩
  have hokR_keep : okRGold' t x Lu rL Ru Bt → okRGold' t' x' Lu rL Ru Bt := fun hok => by
    rw [okRGold'_iff, okRGold_iff, cRatio_eq] at *
    refine ⟨by linarith, ?_⟩
    rcases hok.2 with h1 | ⟨h2, h3⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, by linarith⟩
  refine ⟨H.h0, hU'sub.trans H.hsub, by linarith [H.ht0], hx'_t',
    ⟨by linarith [H.hx_bounds.1], hx'0.trans (pairsRight_nonneg H.h0)⟩,
    fun q hq => ⟨(H.hrel_bounds q hq).1, by linarith [(H.hrel_bounds q hq).2]⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- `hhistL`
    intro hall
    rcases eq_or_lt_of_le H.hx_bounds.1 with hxeq | hxgt
    · have htx : -x ≤ t := by linarith [(abs_le.mp H.hx_t).1]
      linarith
    · have hLold : ∀ q ∈ U, pairsLeft S hS < q.1 := fun q hq => by
        by_contra hle; push Not at hle
        have hqeq : q.1 = pairsLeft S hS := le_antisymm hle (pairsLeft_le (H.hsub hq))
        have hqU' : q ∈ U' := (mem_filterOutInterval U x x' q).mpr ⟨hq, fun ⟨h1, _⟩ => by linarith⟩
        linarith [hall q hqU']
      linarith [H.hhistL hLold]
  · -- `hhistR`
    intro hall
    have hRold : ∀ q ∈ U, q.1 < pairsRight S hS := fun q hq => by
      by_contra hge; push Not at hge
      have hqpos : 0 < q.1 :=
        lt_of_lt_of_le hRu_pos (by linarith [le_pairsRight (hS := hS) hmemR])
      have hqU' : q ∈ U' := (mem_filterOutInterval U x x' q).mpr ⟨hq, fun ⟨_, h2⟩ => by linarith⟩
      linarith [hall q hqU']
    linarith [H.hhistR hRold]
  · -- `hsafe`
    intro a b ha hb
    rw [hRu_eq]
    set T := insert (a, t') (insert (b, t') S)
    have hT : T.Nonempty := Finset.insert_nonempty _ _
    set B2 := reqPairBound T hT
    have hBt_B2 : Bt ≤ B2 :=
      reqPairBound_mono ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
    have ht'_B2 : t' ≤ B2 := by
      have := single_le_reqPairBound (hS := hT) (Finset.mem_insert_self (a, t') _)
      linarith [abs_nonneg a]
    set L' := -min (unservLeft U') a
    set R' := max Ru b
    have hL'_eq : min (unservLeft U') a = -L' := by dsimp only [L']; ring
    rw [hL'_eq]
    have hnewL_bound : -x' < L' → a = -L' → t' + finishDist x' (-L') R' ≤ cRatio * B2 := by
      intro hLgt ha_eq
      have hB_sL : (t - x - (-x')) + L' ≤ B2 := by
        have h1 := single_le_reqPairBound (hS := hT) (Finset.mem_insert_self (a, t') _)
        rw [ha_eq, abs_neg, abs_of_pos (by linarith)] at h1
        have heq : t - x - (-x') = t' := by dsimp only [t', x']; ring
        rwa [heq]
      rcases le_or_gt b Ru with hbRu | hRub
      · rw [show R' = Ru from max_eq_left hbRu]
        have hfd : finishDist x' (-L') Ru = 2 * L' - (-x') + 2 * Ru := by
          rw [finishDist_eq_left_of_le_zero hx'0 (by linarith) (le_of_lt hRu_pos),
            abs_of_nonneg (by linarith)]
          ring
        rw [hfd]
        have hB_sp : 2 * (Ru + L') ≤ B2 := by
          have ha_ge : pairsLeft T hT ≤ -L' := by
            rw [← ha_eq]; exact pairsLeft_le (S := T) (hS := hT) (Finset.mem_insert_self _ _)
          have hR_le : Ru ≤ pairsRight T hT :=
            le_pairsRight (S := T) (hS := hT)
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmemR))
          linarith [two_span_le_reqPairBound (S := T) (hS := hT)]
        have hB_pair : min (rR + (Ru + L') + L') ((t - x - (-x')) + (Ru + L') + Ru) ≤ B2 := by
          have h1 := pairCost_le_reqPairBound (hS := hT)
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmemR))
            (Finset.mem_insert_self (a, t') _)
          rw [pairCost_eq, ha_eq] at h1
          have ha1 : |Ru - -L'| = Ru + L' := by
            rw [show Ru - -L' = Ru + L' by ring, abs_of_pos (by linarith)]
          have ha2 : |-L'| = L' := by rw [abs_neg, abs_of_pos (by linarith)]
          have ha3 : |Ru| = Ru := abs_of_pos hRu_pos
          have heq : t' = t - x - (-x') := by dsimp only [t', x']; ring
          rw [ha1, ha2, ha3, heq] at h1; exact h1
        have hres := far_safePair_arith (s := t - x) (p' := -x') (Ru := Ru) (rR := rR) (Bt := Bt)
          (L' := L') (B2 := B2) (by linarith) (by linarith) hBt_B2 hB_sL hB_sp hB_pair hfc_old.1
        have heq : t' = t - x - (-x') := by dsimp only [t', x']; ring
        linarith
      · rw [show R' = b from max_eq_right (le_of_lt hRub)]
        have hB_sR : t' + b ≤ B2 := by
          have := single_le_reqPairBound (hS := hT)
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          rwa [abs_of_nonneg hb] at this
        have hB_spR : 2 * (b + (-x')) ≤ B2 := by
          have hL_le : pairsLeft T hT ≤ pairsLeft S hS :=
            Finset.le_inf' hS Prod.fst fun q hq =>
              pairsLeft_le (S := T) (hS := hT)
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq))
          have hb_le : b ≤ pairsRight T hT :=
            le_pairsRight (S := T) (hS := hT)
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          linarith [two_span_le_reqPairBound (S := T) (hS := hT), H.hx_bounds.1]
        have hB_spLR : 2 * (b + L') ≤ B2 := by
          have ha_ge : pairsLeft T hT ≤ -L' := by
            rw [← ha_eq]; exact pairsLeft_le (S := T) (hS := hT) (Finset.mem_insert_self _ _)
          have hb_le : b ≤ pairsRight T hT :=
            le_pairsRight (S := T) (hS := hT)
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          linarith [two_span_le_reqPairBound (S := T) (hS := hT)]
        have hB_pair : min (t' + (b + L') + L') (t' + (b + L') + b) ≤ B2 := by
          have h1 := pairCost_le_reqPairBound (hS := hT)
            (Finset.mem_insert_self (a, t') _)
            (Finset.mem_insert_of_mem (Finset.mem_insert_self (b, t') _))
          rw [pairCost_eq, ha_eq] at h1
          have ha1 : |-L' - b| = b + L' := by
            rw [show -L' - b = -(b + L') by ring, abs_neg, abs_of_pos (by linarith)]
          have ha2 : |b| = b := abs_of_nonneg hb
          have ha3 : |-L'| = L' := by rw [abs_neg, abs_of_pos (by linarith)]
          rw [ha1, ha2, ha3, min_comm] at h1; exact h1
        have hres := both_new_safePair_arith (s := t') (p := -x') (L' := L') (R' := b) (B2 := B2)
          (by linarith) hb hB_sR hB_spR hB_spLR hB_pair
        simpa [neg_neg] using hres
    rcases hmode with hxLu | ⟨hLux, _, hok⟩
    · have hx'Lu' := hLu_mode1 hxLu
      rcases le_or_gt L' (-x') with hLle | hLgt
      · have hfd : finishDist x' (-L') R' = -x' + 2 * R' := by
          rw [finishDist_eq_left_of_le_zero hx'0
              (by dsimp only [L']; linarith [min_le_right (unservLeft U') a])
              ((unservRight_nonneg U).trans (le_max_left _ _)),
            abs_of_nonpos (by linarith)]
          ring
        rw [hfd]
        rcases le_or_gt b Ru with hbRu | hRub
        · rw [show R' = Ru from max_eq_left hbRu]
          have hfin_old := goldInv_fin_le H
          rw [finishDist_eq_left_of_le_zero hx (unservLeft_nonpos U) (unservRight_nonneg U),
            abs_of_nonpos (by linarith : x - Lu ≤ 0)] at hfin_old
          have hm : max Bt t ≤ B2 := max_le hBt_B2 (by linarith)
          have hc : 0 ≤ cRatio := by rw [cRatio_eq]; norm_num
          linarith [mul_le_mul_of_nonneg_left hm hc]
        · rw [show R' = b from max_eq_right (le_of_lt hRub)]
          have hB_tb : t' + b ≤ B2 := by
            have := single_le_reqPairBound (hS := hT)
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            rwa [abs_of_nonneg hb] at this
          have hB_sp : 2 * (b + (-x')) ≤ B2 := by
            have hL_le : pairsLeft T hT ≤ pairsLeft S hS :=
              Finset.le_inf' hS Prod.fst fun q hq =>
                pairsLeft_le (S := T) (hS := hT)
                  (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq))
            have hb_le : b ≤ pairsRight T hT :=
              le_pairsRight (S := T) (hS := hT)
                (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            linarith [two_span_le_reqPairBound (S := T) (hS := hT), H.hx_bounds.1]
          rw [cRatio_eq]; linarith
      · have ha_lt : a < unservLeft U' := by
          by_contra h; push Not at h
          dsimp only [L'] at hLgt; rw [min_eq_left h] at hLgt; linarith
        have ha_eq : a = -L' := by
          dsimp only [L']; rw [min_eq_right (le_of_lt ha_lt)]; ring
        exact hnewL_bound hLgt ha_eq
    · rcases hLu_mode2 hLux with ⟨hLu_eq, _⟩
      rcases le_or_gt Lu a with hLua | haLu
      · have hL'_val : L' = -Lu := by dsimp only [L']; rw [hLu_eq, min_eq_left hLua]
        have hR'0 : 0 ≤ R' := (unservRight_nonneg U).trans (le_max_left _ _)
        have hright : finishDist x' (-L') R' ≤ (R' - x') + (R' + L') + L' := by
          have h := min_le_right (|x' - (-L')| + (R' - (-L')) + R')
            (|x' - R'| + (R' - (-L')) - (-L'))
          have ha1 : |x' - R'| = R' - x' := by
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          rw [finishDist_eq]; rw [ha1] at h ⊢; linarith
        refine (by linarith : t' + finishDist x' (-L') R' ≤ t' - x' + 2 * R' - 2 * Lu).trans ?_
        rcases le_or_gt b Ru with hbRu | hRub
        · rw [show R' = Ru from max_eq_left hbRu, hs_const]
          have hc : 0 ≤ cRatio := by rw [cRatio_eq]; norm_num
          exact hok.1.trans (mul_le_mul_of_nonneg_left hBt_B2 hc)
        · rw [show R' = b from max_eq_right (le_of_lt hRub)]
          have hmemL : (Lu, rL) ∈ S := H.hsub (exists_unservLeft_rel (by linarith : Lu < 0))
          have hsp : 2 * (b - Lu) ≤ B2 := by
            have hL_le : pairsLeft T hT ≤ Lu :=
              pairsLeft_le (S := T) (hS := hT)
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmemL))
            have hb_le : b ≤ pairsRight T hT :=
              le_pairsRight (S := T) (hS := hT)
                (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            linarith [two_span_le_reqPairBound (S := T) (hS := hT)]
          have hpc : min (rL + (b - Lu) + b) (t' + (b - Lu) + (-Lu)) ≤ B2 := by
            have h1 := pairCost_le_reqPairBound (hS := hT)
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmemL))
              (Finset.mem_insert_of_mem (Finset.mem_insert_self (b, t') _))
            rw [pairCost_eq] at h1
            have ha1 : |Lu - b| = b - Lu := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
            have ha2 : |b| = b := abs_of_nonneg hb
            have ha3 : |Lu| = -Lu := abs_of_nonpos (by linarith)
            rwa [ha1, ha2, ha3] at h1
          exact okRGold_universal hBt_B2 hsp hpc (hokR_keep hok).2
      · have hLgt : -x' < L' := by
          dsimp only [L']; rw [hLu_eq, min_eq_right (le_of_lt haLu)]; linarith
        have ha_eq : a = -L' := by
          dsimp only [L']; rw [hLu_eq, min_eq_right (le_of_lt haLu)]; ring
        exact hnewL_bound hLgt ha_eq
  · -- `hsideL`
    intro _
    refine ⟨?_, ?_, ?_⟩
    · intro _ hle; exfalso; rw [hRu_eq] at hle; linarith
    · intro _
      rw [hRu_eq, hrR_eq]
      split_ifs with hgoL'
      · exfalso
        rcases hmode with hxLu | ⟨hLux, _, hok⟩
        · linarith [hLu_mode1 hxLu, hgoL'.1]
        · rcases hLu_mode2 hLux with ⟨hLu_eq, hrL_eq⟩
          rw [hLu_eq, hrL_eq] at hgoL'
          exact hgoL'.2.2 (hokR_keep hok)
      · rw [hs_const]; exact hfc_old
    · intro hLux' hgoL' hx'z
      exfalso
      rcases hmode with hxLu | ⟨hLux, _, hok⟩
      · linarith [hLu_mode1 hxLu]
      · rcases hLu_mode2 hLux with ⟨hLu_eq, hrL_eq⟩
        rcases lt_or_eq_of_le hx'0 with hxn | hxz
        · exact hgoL' hxn ⟨by rw [hRu_eq]; exact hfar,
            by rw [hRu_eq, hLu_eq, hrL_eq]; exact hokR_keep hok⟩
        · have := hx'z hxz
          rw [hRu_eq, hLu_eq] at this
          linarith [pairsLeft_le_unservLeft (hS := hS) H.h0 H.hsub]
  · -- `hsideR`
    intro hx'ge
    have hx'z : x' = 0 := le_antisymm hx'0 hx'ge
    have ht'eq : t' = t - x := by dsimp only [t']; linarith
    rw [hx'z, neg_zero]
    have hRa_ge_Ru : Ru ≤ pairsRight S hS := le_pairsRight (hS := hS) hmemR
    have hLu'_ge_La : pairsLeft S hS ≤ unservLeft U' :=
      pairsLeft_le_unservLeft (hS := hS) H.h0 (hU'sub.trans H.hsub)
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ h3
      exfalso
      rw [unservLeft_negPairs, hRu_eq] at h3
      rcases h3 with h3a | ⟨h3b, _⟩ <;> linarith
    · intro hfarR
      exfalso
      rw [pairsLeft_negPairs (hS := hS), unservRight_negPairs] at hfarR
      linarith
    · intro _ _ _
      rw [unservLeft_negPairs, hRu_eq, relAtLeft_negPairs, hrR_eq, neg_neg, add_zero, ht'eq]
      exact hfc_old.2

/-! ### Full Single-Step Motion Preservation: `GoldInv_motion` -/

/-- Moving from `x ≤ 0` along `fwGoldLeftTail` preserves `GoldInv` for any `t' ≥ t`. -/
private theorem GoldInv_motion_left {t t' x : ℝ} {S U : Finset (ℝ × ℝ)}
    (H : GoldInv t x S U) (hx : x ≤ 0) (htt' : t ≤ t') :
    let hS : S.Nonempty := ⟨(0, 0), H.h0⟩
    let tail := fwGoldLeftTail t x (-pairsLeft S hS) (pairsRight S hS)
      (unservLeft U) (relAtLeft U (unservLeft U)) (unservRight U) (reqPairBound S hS)
    GoldInv t' (evalTimedPts ((t, x) :: tail) t') S (filterOutPlan U t x tail t') := by
  classical
  have hS : S.Nonempty := ⟨(0, 0), H.h0⟩
  set La := -pairsLeft S hS
  set Ra := pairsRight S hS
  set Lu := unservLeft U
  set Ru := unservRight U
  set rL := relAtLeft U Lu
  set rR := relAtRight U Ru
  set Bt := reqPairBound S hS
  have hmoveRightFar : ∀ (t₀ x₀ : ℝ) (U₀ : Finset (ℝ × ℝ)),
      GoldInv t₀ x₀ S U₀ → x₀ ≤ 0 →
      La < unservRight U₀ →
      (x₀ ≤ unservLeft U₀ ∨ (unservLeft U₀ < x₀ ∧ x₀ < 0 ∧
        okRGold' t₀ x₀ (unservLeft U₀) (relAtLeft U₀ (unservLeft U₀)) (unservRight U₀) Bt)) →
      t₀ ≤ t' →
      ∀ (post : List (ℝ × ℝ)),
      let t₁ := t₀ + (unservRight U₀ - x₀)
      (x₀ ≤ unservLeft U₀ ∧ post = [(t₁ + unservRight U₀, 0)] ∨
        (unservLeft U₀ < x₀ ∧
          post = negWpList (holdLeftTail t₁ (-unservRight U₀) (-unservLeft U₀) Bt))) →
      GoldInv t' (evalTimedPts ((t₀, x₀) :: (t₁, unservRight U₀) :: post) t') S
        (filterOutPlan U₀ t₀ x₀ ((t₁, unservRight U₀) :: post) t') := by
    intro t₀ x₀ U₀ H₀ hx₀ hfar₀ hmode₀ ht₀' post t₁ hpost
    set Ru₀ := unservRight U₀
    set Lu₀ := unservLeft U₀
    have hRu₀_pos : 0 < Ru₀ := by linarith [pairsLeft_nonpos (hS := hS) H.h0]
    have hch_post : ((t₁, Ru₀) :: post).IsChain WpStep := by
      rcases hpost with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · refine List.IsChain.cons_cons ⟨by linarith, ?_⟩ (List.IsChain.singleton _)
        rw [zero_sub, abs_neg, abs_of_pos hRu₀_pos]; linarith
      · have hc := negWpList_chain (holdLeftTail_chain t₁ (-Ru₀) (-Lu₀) Bt)
        simpa [negWpList_cons] using hc
    have hch_full : ((t₀, x₀) :: (t₁, Ru₀) :: post).IsChain WpStep :=
      List.IsChain.cons_cons ⟨by linarith, by rw [abs_of_nonneg (by linarith)]; linarith⟩ hch_post
    by_cases hcross : t' ≤ t₀ - x₀
    · have hle_t1 : t' ≤ t₁ := by dsimp only [t₁]; linarith
      have hx'eq : evalTimedPts ((t₀, x₀) :: (t₁, Ru₀) :: post) t' = x₀ + (t' - t₀) := by
        simp only [evalTimedPts_cons, hle_t1, ↓reduceIte]
        exact linInterp_unit_pos ht₀' hle_t1
      have hU'eq : filterOutPlan U₀ t₀ x₀ ((t₁, Ru₀) :: post) t' =
          filterOutInterval U₀ x₀ (x₀ + (t' - t₀)) := by
        have h1 := filterOutPlan_cons_le (U := U₀) hch_full ht₀' hle_t1
        rw [hx'eq, min_eq_left (by linarith), max_eq_right (by linarith)] at h1
        exact h1
      rw [hx'eq, hU'eq]
      have hres := GoldInv_move_right_to_zero H₀ hx₀ hfar₀ hmode₀ (by linarith : 0 ≤ t' - t₀)
        (by linarith)
      simpa [add_sub_cancel] using hres
    · push Not at hcross
      set t_z := t₀ - x₀
      have hH_z : GoldInv t_z 0 S (filterOutInterval U₀ x₀ 0) := by
        have hres := GoldInv_move_right_to_zero H₀ hx₀ hfar₀ hmode₀ (by linarith : 0 ≤ -x₀) le_rfl
        simpa [t_z, sub_eq_add_neg] using hres
      set U_z := filterOutInterval U₀ x₀ 0
      have hH_z_neg : GoldInv t_z 0 (negPairs S) (negPairs U_z) := by
        simpa [neg_zero] using GoldInv_neg hH_z
      have hRu_z : unservRight U_z = Ru₀ := (unservRight_filterOutInterval_nonpos le_rfl).1
      have hLu_z_le : pairsLeft S hS ≤ unservLeft U_z :=
        pairsLeft_le_unservLeft (hS := hS) H.h0 ((filterOutInterval_subset U₀ x₀ 0).trans H₀.hsub)
      have ht₁_eq : t₁ = t_z + Ru₀ := by dsimp only [t₁, t_z]; ring
      by_cases hbefore : t' ≤ t₁
      · have hx'eq : evalTimedPts ((t₀, x₀) :: (t₁, Ru₀) :: post) t' = t' - t_z := by
          simp only [evalTimedPts_cons, hbefore, ↓reduceIte]
          rw [linInterp_unit_pos ht₀' hbefore]; dsimp only [t_z]; ring
        have hU'eq : filterOutPlan U₀ t₀ x₀ ((t₁, Ru₀) :: post) t' =
            filterOutInterval U_z 0 (t' - t_z) := by
          have h1 := filterOutPlan_cons_le (U := U₀) hch_full ht₀' hbefore
          rw [hx'eq, min_eq_left (by linarith), max_eq_right (by linarith)] at h1
          rw [h1]; exact (filterOutInterval_comp_right hx₀ (by linarith)).symm
        rw [hx'eq, hU'eq]
        have hLux_neg : unservLeft (negPairs U_z) < 0 := by
          rw [unservLeft_negPairs, hRu_z]; linarith
        have hRu_le_neg : unservRight (negPairs U_z) ≤ -unservLeft (negPairs U_z) := by
          rw [unservRight_negPairs, unservLeft_negPairs, hRu_z]; linarith
        have hstep := GoldInv_move_left_seg hH_z_neg le_rfl hLux_neg (fun h => by linarith)
          (fun _ => hRu_le_neg) (by linarith : 0 ≤ t' - t_z)
          (by rw [unservLeft_negPairs, hRu_z]; linarith)
        rw [zero_sub] at hstep
        have hback := GoldInv_neg hstep
        have hS_inv : negPairs (negPairs S) = S := negPairs_invol S
        have hU_inv : negPairs (filterOutInterval (negPairs U_z) (-(t' - t_z)) 0) =
            filterOutInterval U_z 0 (t' - t_z) := by
          have h := filterOutInterval_negPairs U_z 0 (t' - t_z)
          rw [neg_zero] at h
          rw [h, negPairs_invol]
        rw [hS_inv, hU_inv, neg_neg, add_sub_cancel] at hback
        exact hback
      · push Not at hbefore
        have hLux_neg : unservLeft (negPairs U_z) < 0 := by
          rw [unservLeft_negPairs, hRu_z]; linarith
        have hRu_le_neg : unservRight (negPairs U_z) ≤ -unservLeft (negPairs U_z) := by
          rw [unservRight_negPairs, unservLeft_negPairs, hRu_z]; linarith
        have hH1_neg := GoldInv_move_left_seg hH_z_neg le_rfl hLux_neg (fun h => by linarith)
          (fun _ => hRu_le_neg) (le_of_lt hRu₀_pos)
          (by rw [unservLeft_negPairs, hRu_z]; linarith)
        set U₁ := filterOutInterval U₀ x₀ Ru₀
        have hU1_neg : filterOutInterval (negPairs U_z) (-Ru₀) 0 = negPairs U₁ := by
          rw [← neg_zero, filterOutInterval_negPairs U_z 0 Ru₀,
            filterOutInterval_comp_right hx₀ (le_of_lt hRu₀_pos)]
        rw [show t_z + Ru₀ = t₁ from ht₁_eq.symm, zero_sub, hU1_neg] at hH1_neg
        have hgt := filterOutPlan_cons_gt (U := U₀) hch_full (by linarith) (le_of_lt hbefore)
        rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hgt
        have hev_gt : evalTimedPts ((t₀, x₀) :: (t₁, Ru₀) :: post) t' =
            evalTimedPts ((t₁, Ru₀) :: post) t' := by
          simp [evalTimedPts_cons, not_le.mpr hbefore]
        rw [hev_gt, hgt]
        rcases hpost with ⟨hxLu₀, rfl⟩ | ⟨hLux₀, rfl⟩
        · have hLu1 : unservLeft (negPairs U₁) = 0 := by
            rw [unservLeft_negPairs]; apply neg_eq_zero.mpr
            refine le_antisymm ?_ (unservRight_nonneg U₁)
            refine unservRight_le_of_forall le_rfl fun q hq => ?_
            rcases (mem_filterOutInterval U₀ x₀ Ru₀ q).mp hq with ⟨hqU, hnot⟩
            by_contra hgt0; push Not at hgt0
            exact hnot ⟨hx₀.trans (le_of_lt hgt0), le_unservRight hqU⟩
          have hRu1 : unservRight (negPairs U₁) = 0 := by
            rw [unservRight_negPairs]; apply neg_eq_zero.mpr
            refine le_antisymm (unservLeft_nonpos U₁) ?_
            refine le_unservLeft_of_forall le_rfl fun q hq => ?_
            rcases (mem_filterOutInterval U₀ x₀ Ru₀ q).mp hq with ⟨hqU, hnot⟩
            by_contra hlt0; push Not at hlt0
            exact hnot
              ⟨hxLu₀.trans (unservLeft_le hqU), (le_of_lt hlt0).trans (le_of_lt hRu₀_pos)⟩
          have hret := GoldInv_return_plan hH1_neg (by linarith) (by rw [hLu1]; linarith)
            hRu1 (le_of_lt hbefore)
          rw [show t₁ - -Ru₀ = t₁ + Ru₀ by ring] at hret
          have hback := GoldInv_neg hret
          have hS_inv : negPairs (negPairs S) = S := negPairs_invol S
          have hev_r : evalTimedPts ((t₁, Ru₀) :: [(t₁ + Ru₀, 0)]) t' =
              -evalTimedPts ((t₁, -Ru₀) :: [(t₁ + Ru₀, 0)]) t' := by
            have := evalTimedPts_negWpList ((t₁, -Ru₀) :: [(t₁ + Ru₀, 0)]) t'
            simpa [negWpList_cons, negWpList_nil] using this
          have hU_r : negPairs (filterOutPlan (negPairs U₁) t₁ (-Ru₀) [(t₁ + Ru₀, 0)] t') =
              filterOutPlan U₁ t₁ Ru₀ [(t₁ + Ru₀, 0)] t' := by
            have := filterOutPlan_negWpList U₁ t₁ Ru₀ [(t₁ + Ru₀, 0)] t'
            simp only [negWpList_cons, negWpList_nil, neg_zero] at this
            rw [this, negPairs_invol]
          rw [hev_r, ← hU_r]
          simpa [hS_inv] using hback
        · have hLu1 : -Ru₀ ≤ unservLeft (negPairs U₁) := by
            rw [unservLeft_negPairs]
            have hle : unservRight U₁ ≤ Ru₀ :=
              unservRight_le_of_forall (le_of_lt hRu₀_pos) fun q hq =>
                le_unservRight (filterOutInterval_subset U₀ x₀ Ru₀ hq)
            linarith
          have hRu1_eq : unservRight (negPairs U₁) = -Lu₀ := by
            rw [unservRight_negPairs]; congr 1
            have hmemL := exists_unservLeft_rel (by linarith : Lu₀ < 0)
            have hmemL' : (Lu₀, relAtLeft U₀ Lu₀) ∈ U₁ :=
              (mem_filterOutInterval U₀ x₀ Ru₀ _).mpr ⟨hmemL, fun ⟨h1, _⟩ => by linarith⟩
            refine le_antisymm (unservLeft_le hmemL') ?_
            exact le_unservLeft_of_forall (unservLeft_nonpos U₀) fun q hq =>
              unservLeft_le (filterOutInterval_subset U₀ x₀ Ru₀ hq)
          have hBt_neg : reqPairBound (negPairs S) (negPairs_nonempty hS) = Bt :=
            reqPairBound_negPairs (hS := hS)
          have hRa_neg : -pairsLeft (negPairs S) (negPairs_nonempty hS) = Ra := by
            rw [pairsLeft_negPairs (hS := hS), neg_neg]
          have hRu1_le : unservRight (negPairs U₁) ≤
              -pairsLeft (negPairs S) (negPairs_nonempty hS) := by
            rw [hRu1_eq, hRa_neg]
            have hRmem := H₀.hsub (exists_unservRight_rel hRu₀_pos)
            linarith [pairsLeft_le_unservLeft (hS := hS) H.h0 H₀.hsub,
              le_pairsRight (hS := hS) hRmem]
          have hhold := GoldInv_hold_left hH1_neg (by linarith) hLu1
            (by rw [hRu1_eq]; linarith) hRu1_le (le_of_lt hbefore)
          rw [hRu1_eq, hBt_neg] at hhold
          have hback := GoldInv_neg hhold
          have hS_inv : negPairs (negPairs S) = S := negPairs_invol S
          have hev_neg : evalTimedPts
              ((t₁, Ru₀) :: negWpList (holdLeftTail t₁ (-Ru₀) (-Lu₀) Bt)) t' =
              -evalTimedPts ((t₁, -Ru₀) :: holdLeftTail t₁ (-Ru₀) (-Lu₀) Bt) t' := by
            have := evalTimedPts_negWpList ((t₁, -Ru₀) :: holdLeftTail t₁ (-Ru₀) (-Lu₀) Bt) t'
            simpa [negWpList_cons] using this
          have hU_inv : negPairs (filterOutPlan (negPairs U₁) t₁ (-Ru₀)
              (holdLeftTail t₁ (-Ru₀) (-Lu₀) Bt) t') =
              filterOutPlan U₁ t₁ Ru₀ (negWpList (holdLeftTail t₁ (-Ru₀) (-Lu₀) Bt)) t' := by
            have := filterOutPlan_negWpList U₁ t₁ Ru₀
              (negWpList (holdLeftTail t₁ (-Ru₀) (-Lu₀) Bt)) t'
            rw [negWpList_invol] at this
            rw [this, negPairs_invol]
          rw [hev_neg, ← hU_inv]
          simpa [hS_inv] using hback
  have hmoveLeftThen : Lu < x →
      (x < 0 → ¬ (La < Ru ∧ okRGold' t x Lu rL Ru Bt)) →
      (x = 0 → Ru ≤ -Lu) →
      let t₁ := t + (x - Lu)
      let post := if Ru = 0 then [(t₁ - Lu, 0)]
        else if Ru ≤ La then holdLeftTail t₁ Lu Ru Bt
        else [(t₁ + (Ru - Lu), Ru), (t₁ + (Ru - Lu) + Ru, 0)]
      GoldInv t' (evalTimedPts ((t, x) :: (t₁, Lu) :: post) t') S
        (filterOutPlan U t x ((t₁, Lu) :: post) t') := by
    intro hLux hgoL hx0 t₁ post
    have hLu_neg : Lu < 0 := by linarith
    have hch_post : ((t₁, Lu) :: post).IsChain WpStep := by
      dsimp only [post]
      split_ifs with h1 h2
      · refine List.IsChain.cons_cons ⟨by linarith, ?_⟩ (List.IsChain.singleton _)
        rw [zero_sub, abs_neg, abs_of_neg hLu_neg]; linarith
      · exact holdLeftTail_chain t₁ Lu Ru Bt
      · refine List.IsChain.cons_cons
          ⟨by linarith [unservRight_nonneg U],
            by rw [abs_of_nonneg (by linarith [unservRight_nonneg U])]; linarith⟩ ?_
        refine List.IsChain.cons_cons
          ⟨by linarith [unservRight_nonneg U],
            by rw [zero_sub, abs_neg, abs_of_nonneg (unservRight_nonneg U)]; linarith⟩
          (List.IsChain.singleton _)
    have hch_full : ((t, x) :: (t₁, Lu) :: post).IsChain WpStep :=
      List.IsChain.cons_cons
        ⟨by linarith, by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith⟩ hch_post
    by_cases hmid : t' ≤ t₁
    · have hx'eq : evalTimedPts ((t, x) :: (t₁, Lu) :: post) t' = x - (t' - t) := by
        simp only [evalTimedPts_cons, hmid, ↓reduceIte]
        exact linInterp_unit_neg htt' hmid
      have hU'eq : filterOutPlan U t x ((t₁, Lu) :: post) t' =
          filterOutInterval U (x - (t' - t)) x := by
        have h1 := filterOutPlan_cons_le (U := U) hch_full htt' hmid
        rw [hx'eq, min_eq_right (by linarith), max_eq_left (by linarith)] at h1
        exact h1
      rw [hx'eq, hU'eq]
      have hstep :=
        GoldInv_move_left_seg H hx hLux hgoL hx0 (by linarith : 0 ≤ t' - t) (by linarith)
      simpa [add_sub_cancel] using hstep
    · push Not at hmid
      have hH1 : GoldInv t₁ Lu S (filterOutInterval U Lu x) := by
        have hstep := GoldInv_move_left_seg H hx hLux hgoL hx0 (by linarith : 0 ≤ x - Lu) le_rfl
        simpa [t₁, sub_sub_cancel] using hstep
      set U₁ := filterOutInterval U Lu x
      have hLu1 : Lu ≤ unservLeft U₁ :=
        le_unservLeft_of_forall (le_of_lt hLu_neg) fun q hq =>
          unservLeft_le (filterOutInterval_subset U Lu x hq)
      have hRu1 : unservRight U₁ = Ru := (unservRight_filterOutInterval_nonpos hx).1
      have hgt := filterOutPlan_cons_gt (U := U) hch_full (by linarith) (le_of_lt hmid)
      rw [min_eq_right (le_of_lt hLux), max_eq_left (le_of_lt hLux)] at hgt
      have hev_gt : evalTimedPts ((t, x) :: (t₁, Lu) :: post) t' =
          evalTimedPts ((t₁, Lu) :: post) t' := by
        simp [evalTimedPts_cons, not_le.mpr hmid]
      rw [hev_gt, hgt]
      dsimp only [post]
      split_ifs with hRu0 hRuLa
      · exact GoldInv_return_plan hH1 (le_of_lt hLu_neg) hLu1 (by rw [hRu1]; exact hRu0)
          (le_of_lt hmid)
      · have hRu_pos : 0 < Ru := lt_of_le_of_ne (unservRight_nonneg U) (Ne.symm hRu0)
        have hhold := GoldInv_hold_left hH1 hLu_neg hLu1 (by rw [hRu1]; exact hRu_pos)
          (by rw [hRu1]; exact hRuLa) (le_of_lt hmid)
        simpa [hRu1] using hhold
      · push Not at hRuLa
        have hres := hmoveRightFar t₁ Lu U₁ hH1 (le_of_lt hLu_neg) (by rw [hRu1]; exact hRuLa)
          (Or.inl hLu1) (le_of_lt hmid) [(t₁ + (Ru - Lu) + Ru, 0)]
          (Or.inl ⟨hLu1, by rw [hRu1]⟩)
        simpa [hRu1] using hres
  dsimp only
  rw [fwGoldLeftTail_eq]
  split_ifs with h0 hx0 hdir hRu0 hLu0 hLux hgoR hLuRa hRu02 hRuLa2 hRu03 hRuLa3
  · -- Branch 1: `Lu = 0 ∧ Ru = 0`
    rw [abs_of_nonpos hx, show t + -x = t - x by ring]
    exact GoldInv_return_plan H hx (by linarith) h0.2 htt'
  · -- Branch 2: `x = 0, Ru ≤ -Lu, Ru = 0`
    have hLu_neg : Lu < 0 := lt_of_le_of_ne (unservLeft_nonpos U) fun h => h0 ⟨h, hRu0⟩
    have hm := hmoveLeftThen (by linarith) (fun h => by linarith) (fun _ => hdir)
    dsimp only
    simpa [hx0, hRu0, zero_sub, sub_eq_add_neg] using hm
  · -- Branch 3: `x = 0, Ru ≤ -Lu, Ru ≠ 0`
    have hRu_pos : 0 < Ru := lt_of_le_of_ne (unservRight_nonneg U) (Ne.symm hRu0)
    have hLu_neg : Lu < 0 := by linarith
    have hRuLa : Ru ≤ La := by linarith [pairsLeft_le_unservLeft (hS := hS) H.h0 H.hsub]
    have hm := hmoveLeftThen (by linarith) (fun h => by linarith) (fun _ => hdir)
    dsimp only
    simpa [hx0, hRu0, hRuLa, zero_sub, sub_eq_add_neg] using hm
  · -- Branch 4: `x = 0, -Lu < Ru, Lu = 0`
    push Not at hdir
    have hHneg : GoldInv t 0 (negPairs S) (negPairs U) := by
      simpa [hx0, neg_zero] using GoldInv_neg H
    have hRu_pos : 0 < Ru := by linarith [unservLeft_nonpos U]
    have hLu_n : unservLeft (negPairs U) = -Ru := unservLeft_negPairs U
    have hRu_n : unservRight (negPairs U) = 0 := by
      rw [unservRight_negPairs]; change -Lu = 0; rw [hLu0, neg_zero]
    have hch_neg : ((t, (0 : ℝ)) :: (t + Ru, -Ru) :: [(t + Ru + Ru, 0)]).IsChain WpStep := by
      refine List.IsChain.cons_cons
        ⟨by linarith, by rw [sub_zero, abs_neg, abs_of_pos hRu_pos]; linarith⟩ ?_
      refine List.IsChain.cons_cons
        ⟨by linarith, by rw [zero_sub, abs_neg, abs_neg, abs_of_pos hRu_pos]; linarith⟩
        (List.IsChain.singleton _)
    have hpos_neg :
        GoldInv t' (evalTimedPts ((t, (0 : ℝ)) :: (t + Ru, -Ru) :: [(t + Ru + Ru, 0)]) t')
          (negPairs S)
          (filterOutPlan (negPairs U) t 0 ((t + Ru, -Ru) :: [(t + Ru + Ru, 0)]) t') := by
      by_cases hmid : t' ≤ t + Ru
      · have hx'eq : evalTimedPts ((t, (0 : ℝ)) :: (t + Ru, -Ru) :: [(t + Ru + Ru, 0)]) t' =
            0 - (t' - t) := by
          simp only [evalTimedPts_cons, hmid, ↓reduceIte]
          have h := linInterp_unit_neg (t := t) (x := 0) (y := -Ru) (u := t') htt' (by linarith)
          simpa [sub_neg_eq_add] using h
        have hU'eq : filterOutPlan (negPairs U) t 0 ((t + Ru, -Ru) :: [(t + Ru + Ru, 0)]) t' =
            filterOutInterval (negPairs U) (0 - (t' - t)) 0 := by
          have h := filterOutPlan_cons_le (U := negPairs U) hch_neg htt' hmid
          rw [hx'eq, min_eq_right (by linarith), max_eq_left (by linarith)] at h; exact h
        rw [hx'eq, hU'eq]
        have hstep := GoldInv_move_left_seg hHneg le_rfl (by rw [hLu_n]; linarith)
          (fun h => by linarith) (fun _ => by rw [hRu_n, hLu_n]; linarith)
          (by linarith : 0 ≤ t' - t) (by rw [hLu_n]; linarith)
        simpa [add_sub_cancel] using hstep
      · push Not at hmid
        have hH1 := GoldInv_move_left_seg hHneg le_rfl (by rw [hLu_n]; linarith)
          (fun h => by linarith) (fun _ => by rw [hRu_n, hLu_n]; linarith)
          (le_of_lt hRu_pos) (by rw [hLu_n]; linarith)
        rw [zero_sub] at hH1
        set U₁ := filterOutInterval (negPairs U) (-Ru) 0
        have hgt := filterOutPlan_cons_gt (U := negPairs U) hch_neg (by linarith) (le_of_lt hmid)
        rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hgt
        have hev_gt : evalTimedPts ((t, (0 : ℝ)) :: (t + Ru, -Ru) :: [(t + Ru + Ru, 0)]) t' =
            evalTimedPts ((t + Ru, -Ru) :: [(t + Ru + Ru, 0)]) t' := by
          simp [evalTimedPts_cons, not_le.mpr hmid]
        rw [hev_gt, hgt]
        have hLu1 : -Ru ≤ unservLeft U₁ := by
          rw [← hLu_n]
          exact le_unservLeft_of_forall (unservLeft_nonpos _) fun q hq =>
            unservLeft_le (filterOutInterval_subset _ _ _ hq)
        have hRu1 : unservRight U₁ = 0 := by
          rw [← hRu_n]; exact (unservRight_filterOutInterval_nonpos le_rfl).1
        have hret := GoldInv_return_plan hH1 (by linarith) hLu1 hRu1 (le_of_lt hmid)
        simpa [show t + Ru - -Ru = t + Ru + Ru by ring] using hret
    have hback := GoldInv_neg hpos_neg
    have hS_inv : negPairs (negPairs S) = S := negPairs_invol S
    have hev_eq : evalTimedPts ((t, (0 : ℝ)) :: [(t + Ru, Ru), (t + Ru + Ru, 0)]) t' =
        -evalTimedPts ((t, (0 : ℝ)) :: (t + Ru, -Ru) :: [(t + Ru + Ru, 0)]) t' := by
      have := evalTimedPts_negWpList ((t, (0 : ℝ)) :: (t + Ru, -Ru) :: [(t + Ru + Ru, 0)]) t'
      simpa [negWpList_cons, negWpList_nil] using this
    have hU_eq : negPairs
        (filterOutPlan (negPairs U) t 0 ((t + Ru, -Ru) :: [(t + Ru + Ru, 0)]) t') =
        filterOutPlan U t 0 [(t + Ru, Ru), (t + Ru + Ru, 0)] t' := by
      have := filterOutPlan_negWpList U t 0 [(t + Ru, Ru), (t + Ru + Ru, 0)] t'
      simp only [negWpList_cons, negWpList_nil, neg_zero] at this
      rw [this, negPairs_invol]
    dsimp only
    rw [hx0, hev_eq, ← hU_eq]
    simpa [hS_inv] using hback
  · -- Branch 5: `x = 0, -Lu < Ru, Lu ≠ 0`
    push Not at hdir
    have hHneg : GoldInv t 0 (negPairs S) (negPairs U) := by
      simpa [hx0, neg_zero] using GoldInv_neg H
    have hLu_neg : Lu < 0 := lt_of_le_of_ne (unservLeft_nonpos U) hLu0
    have hRu_pos : 0 < Ru := by linarith
    have hLu_n : unservLeft (negPairs U) = -Ru := unservLeft_negPairs U
    have hRu_n : unservRight (negPairs U) = -Lu := unservRight_negPairs U
    have hBt_neg : reqPairBound (negPairs S) (negPairs_nonempty hS) = Bt :=
      reqPairBound_negPairs (hS := hS)
    set ht_tail := holdLeftTail (t + Ru) (-Ru) (-Lu) Bt
    have hch_neg : ((t, (0 : ℝ)) :: (t + Ru, -Ru) :: ht_tail).IsChain WpStep :=
      List.IsChain.cons_cons
        ⟨by linarith, by rw [sub_zero, abs_neg, abs_of_pos hRu_pos]; linarith⟩
        (holdLeftTail_chain (t + Ru) (-Ru) (-Lu) Bt)
    have hpos_neg : GoldInv t' (evalTimedPts ((t, (0 : ℝ)) :: (t + Ru, -Ru) :: ht_tail) t')
        (negPairs S) (filterOutPlan (negPairs U) t 0 ((t + Ru, -Ru) :: ht_tail) t') := by
      by_cases hmid : t' ≤ t + Ru
      · have hx'eq : evalTimedPts ((t, (0 : ℝ)) :: (t + Ru, -Ru) :: ht_tail) t' =
            0 - (t' - t) := by
          simp only [evalTimedPts_cons, hmid, ↓reduceIte]
          have h := linInterp_unit_neg (t := t) (x := 0) (y := -Ru) (u := t') htt' (by linarith)
          simpa [sub_neg_eq_add] using h
        have hU'eq : filterOutPlan (negPairs U) t 0 ((t + Ru, -Ru) :: ht_tail) t' =
            filterOutInterval (negPairs U) (0 - (t' - t)) 0 := by
          have h := filterOutPlan_cons_le (U := negPairs U) hch_neg htt' hmid
          rw [hx'eq, min_eq_right (by linarith), max_eq_left (by linarith)] at h; exact h
        rw [hx'eq, hU'eq]
        have hstep := GoldInv_move_left_seg hHneg le_rfl (by rw [hLu_n]; linarith)
          (fun h => by linarith) (fun _ => by rw [hRu_n, hLu_n]; linarith)
          (by linarith : 0 ≤ t' - t) (by rw [hLu_n]; linarith)
        simpa [add_sub_cancel] using hstep
      · push Not at hmid
        have hH1 := GoldInv_move_left_seg hHneg le_rfl (by rw [hLu_n]; linarith)
          (fun h => by linarith) (fun _ => by rw [hRu_n, hLu_n]; linarith)
          (le_of_lt hRu_pos) (by rw [hLu_n]; linarith)
        rw [zero_sub] at hH1
        set U₁ := filterOutInterval (negPairs U) (-Ru) 0
        have hgt := filterOutPlan_cons_gt (U := negPairs U) hch_neg (by linarith) (le_of_lt hmid)
        rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hgt
        have hev_gt : evalTimedPts ((t, (0 : ℝ)) :: (t + Ru, -Ru) :: ht_tail) t' =
            evalTimedPts ((t + Ru, -Ru) :: ht_tail) t' := by
          simp [evalTimedPts_cons, not_le.mpr hmid]
        rw [hev_gt, hgt]
        have hLu1 : -Ru ≤ unservLeft U₁ := by
          rw [← hLu_n]
          exact le_unservLeft_of_forall (unservLeft_nonpos _) fun q hq =>
            unservLeft_le (filterOutInterval_subset _ _ _ hq)
        have hRu1 : unservRight U₁ = -Lu := by
          rw [← hRu_n]; exact (unservRight_filterOutInterval_nonpos le_rfl).1
        have hRu1_le : unservRight U₁ ≤ -pairsLeft (negPairs S) (negPairs_nonempty hS) := by
          rw [hRu1, pairsLeft_negPairs (hS := hS), neg_neg]
          have hRmem := H.hsub (exists_unservRight_rel hRu_pos)
          linarith [le_pairsRight (hS := hS) hRmem]
        have hhold := GoldInv_hold_left hH1 (by linarith) hLu1 (by rw [hRu1]; linarith)
          hRu1_le (le_of_lt hmid)
        simpa [hRu1, hBt_neg, ht_tail] using hhold
    have hback := GoldInv_neg hpos_neg
    have hS_inv : negPairs (negPairs S) = S := negPairs_invol S
    have hev_eq : evalTimedPts ((t, (0 : ℝ)) :: (t + Ru, Ru) :: negWpList ht_tail) t' =
        -evalTimedPts ((t, (0 : ℝ)) :: (t + Ru, -Ru) :: ht_tail) t' := by
      have := evalTimedPts_negWpList ((t, (0 : ℝ)) :: (t + Ru, -Ru) :: ht_tail) t'
      simpa [negWpList_cons] using this
    have hU_eq : negPairs (filterOutPlan (negPairs U) t 0 ((t + Ru, -Ru) :: ht_tail) t') =
        filterOutPlan U t 0 ((t + Ru, Ru) :: negWpList ht_tail) t' := by
      have h1 := filterOutPlan_negWpList U t 0 ((t + Ru, Ru) :: negWpList ht_tail) t'
      have hlist : negWpList ((t + Ru, Ru) :: negWpList ht_tail) = (t + Ru, -Ru) :: ht_tail := by
        change (t + Ru, -Ru) :: negWpList (negWpList ht_tail) = _
        rw [negWpList_invol]
      rw [hlist, neg_zero] at h1
      rw [h1, negPairs_invol]
    change GoldInv t' (evalTimedPts ((t, x) :: (t + Ru, Ru) :: negWpList ht_tail) t') S
      (filterOutPlan U t x ((t + Ru, Ru) :: negWpList ht_tail) t')
    rw [hx0, hev_eq, ← hU_eq]
    simpa [hS_inv] using hback
  · -- Branch 6: `Lu < x < 0, La < Ru ∧ okRGold', -Lu ≤ Ra`
    have hxn : x < 0 := lt_of_le_of_ne hx hx0
    exact hmoveRightFar t x U H hx hgoR.1 (Or.inr ⟨hLux, hxn, hgoR.2⟩) htt'
      (negWpList (holdLeftTail (t + (Ru - x)) (-Ru) (-Lu) Bt)) (Or.inr ⟨hLux, rfl⟩)
  · -- Branch 7: `Lu < x < 0, La < Ru ∧ okRGold', ¬ (-Lu ≤ Ra)` — impossible
    exfalso
    have hRu_pos : 0 < Ru := by linarith [pairsLeft_nonpos (hS := hS) H.h0]
    have hRmem := H.hsub (exists_unservRight_rel hRu_pos)
    have := pairsLeft_le_unservLeft (hS := hS) H.h0 H.hsub
    have := le_pairsRight (hS := hS) hRmem
    exact hLuRa (by linarith [hgoR.1])
  · -- Branch 8: `Lu < x < 0, ¬ (La < Ru ∧ okRGold'), Ru = 0`
    have hm := hmoveLeftThen hLux (fun _ => hgoR) (fun h => absurd h hx0)
    dsimp only
    simpa [Ru, hRu02] using hm
  · -- Branch 9: `Lu < x < 0, ¬ (La < Ru ∧ okRGold'), 0 < Ru ≤ La`
    have hm := hmoveLeftThen hLux (fun _ => hgoR) (fun h => absurd h hx0)
    dsimp only
    simpa [Ru, La, hRu02, hRuLa2] using hm
  · -- Branch 10: `Lu < x < 0, ¬ (La < Ru ∧ okRGold'), La < Ru`
    have hm := hmoveLeftThen hLux (fun _ => hgoR) (fun h => absurd h hx0)
    dsimp only
    simpa [Ru, La, hRu02, hRuLa2] using hm
  · -- Branch 11: `x ≤ Lu, x < 0, Ru = 0`
    push Not at hLux
    exact GoldInv_return_plan H hx hLux hRu03 htt'
  · -- Branch 12: `x ≤ Lu, x < 0, La < Ru`
    push Not at hLux
    exact hmoveRightFar t x U H hx hRuLa3 (Or.inl hLux) htt'
      [(t + (Ru - x) + Ru, 0)] (Or.inl ⟨hLux, rfl⟩)
  · -- Branch 13: `x ≤ Lu, x < 0, 0 < Ru ≤ La`
    push Not at hLux hRuLa3
    have hxn : x < 0 := lt_of_le_of_ne hx hx0
    have hRu_pos : 0 < Ru := lt_of_le_of_ne (unservRight_nonneg U) (Ne.symm hRu03)
    exact GoldInv_hold_left H hxn hLux hRu_pos hRuLa3 htt'

/-- Full single-step motion preservation for `fwGoldStepper` on either side (`x ≤ 0` or `x > 0`). -/
public theorem GoldInv_motion {t t' x : ℝ} {S U : Finset (ℝ × ℝ)}
    (H : GoldInv t x S U) (htt' : t ≤ t') :
    let pl := fwGoldStepper.plan t x S U false
    let seg := clipTimedTail t' (t, x) pl.tail
    let xNext := (seg.getLast (clipTimedTail_nonempty t' (t, x) pl.tail)).2
    GoldInv t' xNext S (filterOutHits U ((t, x) :: seg)) := by
  classical
  have hS : S.Nonempty := ⟨(0, 0), H.h0⟩
  dsimp only
  set pl := fwGoldStepper.plan t x S U false
  set seg := clipTimedTail t' (t, x) pl.tail
  have hx_eq : (seg.getLast (clipTimedTail_nonempty t' (t, x) pl.tail)).2 =
      evalTimedPts ((t, x) :: pl.tail) t' :=
    clipTimedTail_last_pos t' (t, x) pl.tail pl.chain
  have hU_eq : filterOutHits U ((t, x) :: seg) = filterOutPlan U t x pl.tail t' :=
    filterOutPlan_eq_clip pl.chain htt'
  rw [hx_eq, hU_eq]
  by_cases hx : x ≤ 0
  · have hpl : pl.tail = fwGoldLeftTail t x (-pairsLeft S hS) (pairsRight S hS)
        (unservLeft U) (relAtLeft U (unservLeft U)) (unservRight U) (reqPairBound S hS) :=
      fwGoldStepper_plan_left hS hx
    rw [hpl]
    exact GoldInv_motion_left H hx htt'
  · have hpl : pl.tail = negWpList (fwGoldLeftTail t (-x) (pairsRight S hS) (-pairsLeft S hS)
        (-unservRight U) (relAtRight U (unservRight U)) (-unservLeft U) (reqPairBound S hS)) :=
      fwGoldStepper_plan_right hS hx
    have hHneg := GoldInv_neg H
    have hmot := GoldInv_motion_left hHneg (by linarith) htt'
    dsimp only at hmot
    have hLa_n : -pairsLeft (negPairs S) (negPairs_nonempty hS) = pairsRight S hS := by
      rw [pairsLeft_negPairs (hS := hS), neg_neg]
    have hRa_n : pairsRight (negPairs S) (negPairs_nonempty hS) = -pairsLeft S hS :=
      pairsRight_negPairs (hS := hS)
    have hLu_n : unservLeft (negPairs U) = -unservRight U := unservLeft_negPairs U
    have hRu_n : unservRight (negPairs U) = -unservLeft U := unservRight_negPairs U
    have hrL_n : relAtLeft (negPairs U) (-unservRight U) = relAtRight U (unservRight U) :=
      relAtLeft_negPairs U (unservRight U)
    have hBt_n : reqPairBound (negPairs S) (negPairs_nonempty hS) = reqPairBound S hS :=
      reqPairBound_negPairs (hS := hS)
    rw [hLa_n, hRa_n, hLu_n, hRu_n, hrL_n, hBt_n] at hmot
    have hback := GoldInv_neg hmot
    have hS_inv : negPairs (negPairs S) = S := negPairs_invol S
    set Ltail := fwGoldLeftTail t (-x) (pairsRight S hS) (-pairsLeft S hS)
      (-unservRight U) (relAtRight U (unservRight U)) (-unservLeft U) (reqPairBound S hS)
    have hev : evalTimedPts ((t, x) :: negWpList Ltail) t' =
        -evalTimedPts ((t, -x) :: Ltail) t' := by
      have := evalTimedPts_negWpList ((t, -x) :: Ltail) t'
      simpa [negWpList_cons] using this
    have hU : negPairs (filterOutPlan (negPairs U) t (-x) Ltail t') =
        filterOutPlan U t x (negWpList Ltail) t' := by
      have h1 := filterOutPlan_negWpList U t x (negWpList Ltail) t'
      rw [negWpList_invol] at h1
      rw [h1, negPairs_invol]
    rw [hpl, hev, ← hU]
    simpa [hS_inv] using hback

end

end Papers.arxiv_2206_00655
