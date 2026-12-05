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

public import Papers.arxiv_2206_00655.OpenCore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B Claims (`claim:OpenChainSaw` and `claim:OpenFastFinish`)

This module formalizes the two helper claims from Appendix B (`main.tex:815-849`) used in the
proof of Lemma `lem:OpenDelay`:

* `claim:OpenChainSaw` (`main.tex:815-822`): concrete zero-error counterexample
  (`counterexample_claim_OpenChainSaw`) showing that the literal wording fails when a request is
  released at `t_drop` (causing `L_U[t]` to jump immediately after `t_drop`), together with the
  sharp repaired statement (`claim_OpenChainSaw_repaired`) assuming no request is released in
  `[t_drop, t_next)` and at least one request is released at or after `t_next`.
* `claim:OpenFastFinish` (`main.tex:844-849`): concrete counterexample
  (`counterexample_claim_OpenFastFinish`) showing that the literal equality
  `|ALG| = t' + |pos(t') - R|` can fail when `R` was already served before `t_chase`, together
  with the sharp repaired upper bound (`claim_OpenFastFinish_repaired`) showing
  `|ALG| ≤ t_chase + D(t_chase) + |L_U[t_chase] - R|`.
-/

namespace Papers.arxiv_2206_00655

public section

/-! ### Helper lemmas for `openDelayD`, `leftOut`, `leftUnrelOpenGe`, and `execTargetsPos` -/

private theorem le_leftOut {n : ℕ} (Q : Instance n) (γ : Trajectory) {t c : ℝ}
    (hc_pos : c ≤ γ.pos t)
    (hc_out : ∀ i : Fin (n + 1), ¬ (Q.req i).ServedBy γ t → c ≤ (Q.req i).pos) :
    c ≤ leftOut Q γ t :=
  le_leftOut_of_forall Q γ t hc_pos hc_out

private theorem leftOut_le_of_le_rel {n : ℕ} (Q : Instance n) (γ : Trajectory) {t : ℝ}
    {i : Fin (n + 1)} (hrel : t ≤ (Q.req i).rel) :
    leftOut Q γ t ≤ (Q.req i).pos := by
  by_cases hs : (Q.req i).ServedBy γ t
  · rcases hs with ⟨s, hs1, hs2, hs3⟩
    have hst : s = t := le_antisymm hs2 (hrel.trans hs1)
    subst hst
    rw [← hs3]
    exact leftOut_le_pos Q γ s
  · exact leftOut_le_of_not_served Q γ t hs

private theorem leftUnrelOpenGe_le_rightExt {n : ℕ} (Q : Instance n) (t : ℝ) :
    leftUnrelOpenGe Q t ≤ rightExt Q := by
  rw [leftUnrelOpenGe_eq_leftUnrelGe]
  exact leftUnrelGe_le_lim Q (rightExt Q) t

private theorem leftUnrelOpenGe_le_of_le_rel {n : ℕ} (Q : Instance n) {t : ℝ}
    {i : Fin (n + 1)} (hrel : t ≤ (Q.req i).rel) :
    leftUnrelOpenGe Q t ≤ (Q.req i).pos := by
  rw [leftUnrelOpenGe_eq_leftUnrelGe]
  exact leftUnrelGe_le_of_rel_ge Q (rightExt Q) t hrel

private theorem exists_eq_leftUnrelOpenGe {n : ℕ} (Q : Instance n) {t : ℝ}
    (hne : ∃ i : Fin (n + 1), t ≤ (Q.req i).rel) :
    ∃ i : Fin (n + 1), t ≤ (Q.req i).rel ∧ (Q.req i).pos = leftUnrelOpenGe Q t := by
  classical
  set S : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => t ≤ (Q.req i).rel)
  have hSne : S.Nonempty := by
    rcases hne with ⟨i, hi⟩; exact ⟨i, by simp [S, hi]⟩
  obtain ⟨i, hiS, himin⟩ := Finset.exists_min_image S (fun j => (Q.req j).pos) hSne
  have hi_rel : t ≤ (Q.req i).rel := by simpa [S] using hiS
  refine ⟨i, hi_rel, le_antisymm ?_ (leftUnrelOpenGe_le_of_le_rel Q hi_rel)⟩
  rw [leftUnrelOpenGe_eq_leftUnrelGe]
  refine le_leftUnrelGe_of_forall Q (rightExt Q) t (Q.req i).pos (le_rightExt Q i) fun j hj => ?_
  exact himin j (by simp [S, hj])

private theorem leftOut_le_leftUnrelOpenGe {n : ℕ} (Q : Instance n) (γ : Trajectory) {t : ℝ}
    (hne : ∃ i : Fin (n + 1), t ≤ (Q.req i).rel) :
    leftOut Q γ t ≤ leftUnrelOpenGe Q t := by
  rcases exists_eq_leftUnrelOpenGe Q hne with ⟨i, hi_rel, hi_eq⟩
  rw [← hi_eq]
  exact leftOut_le_of_le_rel Q γ hi_rel

private theorem leftUnrelOpenGe_eq_of_no_rel_between {n : ℕ} (Q : Instance n) {t₁ t₂ : ℝ}
    (h : ∀ i : Fin (n + 1), t₁ ≤ (Q.req i).rel ↔ t₂ ≤ (Q.req i).rel) :
    leftUnrelOpenGe Q t₁ = leftUnrelOpenGe Q t₂ := by
  rw [leftUnrelOpenGe_eq_leftUnrelGe, leftUnrelOpenGe_eq_leftUnrelGe]
  refine le_antisymm ?_ ?_
  · refine le_leftUnrelGe_of_forall Q (rightExt Q) t₂ _ (leftUnrelGe_le_lim Q _ t₁) fun i hi => ?_
    exact leftUnrelGe_le_of_rel_ge Q _ t₁ ((h i).mpr hi)
  · refine le_leftUnrelGe_of_forall Q (rightExt Q) t₁ _ (leftUnrelGe_le_lim Q _ t₂) fun i hi => ?_
    exact leftUnrelGe_le_of_rel_ge Q _ t₂ ((h i).mp hi)

private theorem openDelayD_eq_linear {n : ℕ} (Q : Instance n) (γ : Trajectory) {t : ℝ}
    (hne : ∃ i : Fin (n + 1), t ≤ (Q.req i).rel) :
    openDelayD Q γ t = γ.pos t + leftUnrelOpenGe Q t - 2 * leftOut Q γ t := by
  rw [openDelayD_eq]
  have h1 : leftOut Q γ t ≤ γ.pos t := leftOut_le_pos Q γ t
  have h2 : leftOut Q γ t ≤ leftUnrelOpenGe Q t := leftOut_le_leftUnrelOpenGe Q γ hne
  rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2)]
  ring

private theorem abs_openMinPred_sub_leftUnrel_le {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    {t : ℝ} {U : Finset (Fin (n + 1))} (hU : U.Nonempty)
    (hU_iff : ∀ i : Fin (n + 1), i ∈ U ↔ t ≤ (Q.req i).rel) :
    |openMinPred P U hU - leftUnrelOpenGe Q t| ≤ maxPredErr Q P := by
  have hne : ∃ i : Fin (n + 1), t ≤ (Q.req i).rel := by
    rcases hU with ⟨i, hi⟩; exact ⟨i, (hU_iff i).mp hi⟩
  rcases exists_eq_leftUnrelOpenGe Q hne with ⟨iU, hiU_rel, hiU_eq⟩
  obtain ⟨jP, hjP_mem, hjP_min⟩ := Finset.exists_min_image U P.pred hU
  have hp_eq : openMinPred P U hU = P.pred jP := by
    rw [openMinPred_eq_inf']
    refine le_antisymm (Finset.inf'_le P.pred hjP_mem) ?_
    exact Finset.le_inf' hU P.pred fun k hk => hjP_min k hk
  have hp_le_iU : openMinPred P U hU ≤ P.pred iU :=
    openMinPred_le P hU ((hU_iff iU).mpr hiU_rel)
  have hu_le_jP : leftUnrelOpenGe Q t ≤ (Q.req jP).pos :=
    leftUnrelOpenGe_le_of_le_rel Q ((hU_iff jP).mp hjP_mem)
  have herr_iU : |(Q.req iU).pos - P.pred iU| ≤ maxPredErr Q P := abs_sub_pred_le_maxPredErr Q P iU
  have herr_jP : |(Q.req jP).pos - P.pred jP| ≤ maxPredErr Q P := abs_sub_pred_le_maxPredErr Q P jP
  rw [abs_le] at herr_iU herr_jP ⊢
  constructor <;> linarith

private theorem execTargetsPos_seg1 {t x x₁ u : ℝ} {rest : List ℝ}
    (h1 : t ≤ u) (h2 : u ≤ t + |x₁ - x|) :
    execTargetsPos t x (x₁ :: rest) u = if x ≤ x₁ then x + (u - t) else x - (u - t) := by
  have _ := h1
  rw [execTargetsPos_cons]
  simp only [h2, ↓reduceIte]

private theorem execTargetsPos_two_seg2 {t x x₁ p u : ℝ}
    (h1 : t + |x₁ - x| ≤ u) (h2 : u ≤ t + |x₁ - x| + |p - x₁|) :
    execTargetsPos t x [x₁, p] u =
      if x₁ ≤ p then x₁ + (u - (t + |x₁ - x|)) else x₁ - (u - (t + |x₁ - x|)) := by
  rcases eq_or_lt_of_le h1 with rfl | hlt1
  · rw [execTargetsPos_seg1 (by linarith [abs_nonneg (x₁ - x)]) le_rfl]
    split_ifs with hx hp
    · rw [show t + |x₁ - x| - t = |x₁ - x| by ring, abs_of_nonneg (sub_nonneg.mpr hx)]; ring
    · rw [show t + |x₁ - x| - t = |x₁ - x| by ring, abs_of_nonneg (sub_nonneg.mpr hx)]; ring
    · push Not at hx
      rw [show t + |x₁ - x| - t = |x₁ - x| by ring, abs_of_neg (sub_neg.mpr hx)]; ring
    · push Not at hx
      rw [show t + |x₁ - x| - t = |x₁ - x| by ring, abs_of_neg (sub_neg.mpr hx)]; ring
  · rw [execTargetsPos_cons, execTargetsPos_cons]
    simp only [not_le.mpr hlt1, h2, ↓reduceIte]

private theorem execTargetsPos_two_seg3 {t x x₁ p u : ℝ}
    (h : t + |x₁ - x| + |p - x₁| ≤ u) :
    execTargetsPos t x [x₁, p] u = p := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · rw [execTargetsPos_two_seg2 (by linarith [abs_nonneg (p - x₁)]) le_rfl]
    split_ifs with hp
    · rw [show t + |x₁ - x| + |p - x₁| - (t + |x₁ - x|) = |p - x₁| by ring,
        abs_of_nonneg (sub_nonneg.mpr hp)]; ring
    · push Not at hp
      rw [show t + |x₁ - x| + |p - x₁| - (t + |x₁ - x|) = |p - x₁| by ring,
        abs_of_neg (sub_neg.mpr hp)]; ring
  · have hlt1 : t + |x₁ - x| < u := lt_of_le_of_lt (by linarith [abs_nonneg (p - x₁)]) hlt
    rw [execTargetsPos_cons, execTargetsPos_cons, execTargetsPos_nil]
    simp only [not_le.mpr hlt1, not_le.mpr hlt, ↓reduceIte]

/-! ### Shared single-step helpers for `openLRPlanner` -/

private theorem openLR_step_D_of_swept {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    {t tNext x : ℝ} {S : Finset (Fin (n + 1))}
    (hno_mid : ∀ i : Fin (n + 1), t < (Q.req i).rel → tNext ≤ (Q.req i).rel)
    (htNext_ex : ∃ i : Fin (n + 1), (Q.req i).rel = tNext)
    (hServIff : ∀ i : Fin (n + 1), (Q.req i).ServedBy (runPlanTraj Q (openLRPlanner P)) t ↔
      i ∈ updateServed Q t S [(t, x)])
    {s : ℝ} (hs1 : t < s) (hs2 : s ≤ tNext)
    (hsw : ∀ i : Fin (n + 1), (Q.req i).rel ≤ t →
      i ∉ updateServed Q t S [(t, x)] →
      (Q.req i).pos < (runPlanTraj Q (openLRPlanner P)).pos s →
      (Q.req i).ServedBy (runPlanTraj Q (openLRPlanner P)) s) :
    openDelayD Q (runPlanTraj Q (openLRPlanner P)) s =
      |(runPlanTraj Q (openLRPlanner P)).pos s - leftUnrelOpenGe Q tNext| := by
  set γ := runPlanTraj Q (openLRPlanner P)
  set u := leftUnrelOpenGe Q tNext
  have hu_eq : leftUnrelOpenGe Q s = u := by
    refine leftUnrelOpenGe_eq_of_no_rel_between Q fun i => ?_
    constructor
    · intro hsi; exact hno_mid i (hs1.trans_le hsi)
    · intro hNi; exact hs2.trans hNi
  have hne_s : ∃ i : Fin (n + 1), s ≤ (Q.req i).rel := by
    rcases htNext_ex with ⟨i, hi⟩; exact ⟨i, hs2.trans (le_of_eq hi.symm)⟩
  have hLO : leftOut Q γ s = min u (γ.pos s) := by
    refine le_antisymm (le_min ?_ (leftOut_le_pos Q γ s)) ?_
    · rw [← hu_eq]; exact leftOut_le_leftUnrelOpenGe Q γ hne_s
    · refine le_leftOut Q γ (min_le_right _ _) fun i hi_ns => ?_
      by_cases hti : (Q.req i).rel ≤ t
      · have hni : i ∉ updateServed Q t S [(t, x)] := fun hmem =>
          hi_ns (((hServIff i).mpr hmem).mono (le_of_lt hs1))
        have hge : γ.pos s ≤ (Q.req i).pos := by
          by_contra hlt; push Not at hlt
          exact hi_ns (hsw i hti hni hlt)
        exact (min_le_right _ _).trans hge
      · push Not at hti
        have hrel_s : s ≤ (Q.req i).rel := hs2.trans (hno_mid i hti)
        have : u ≤ (Q.req i).pos := by
          rw [← hu_eq]; exact leftUnrelOpenGe_le_of_le_rel Q hrel_s
        exact (min_le_left _ _).trans this
  rw [openDelayD_eq_linear Q γ hne_s, hu_eq, hLO]
  rcases le_total u (γ.pos s) with h | h
  · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring

private theorem openLR_step_served_after_t1 {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    {t tNext x x₁ p : ℝ} (ht : 0 ≤ t)
    (hpos_two : ∀ s : ℝ, t ≤ s → s ≤ tNext →
      (runPlanTraj Q (openLRPlanner P)).pos s = execTargetsPos t x [x₁, p] s)
    {s : ℝ} (hs1 : t + |x₁ - x| ≤ s) (hs2 : s ≤ tNext)
    {i : Fin (n + 1)} (hi_rel : (Q.req i).rel ≤ t) (hge : x₁ ≤ (Q.req i).pos)
    (hle : (Q.req i).pos ≤ (runPlanTraj Q (openLRPlanner P)).pos s) :
    (Q.req i).ServedBy (runPlanTraj Q (openLRPlanner P)) s := by
  set γ := runPlanTraj Q (openLRPlanner P)
  set t₁ := t + |x₁ - x|
  have ht1_ge : t ≤ t₁ := by linarith [abs_nonneg (x₁ - x)]
  have hpos_t1 : γ.pos t₁ = x₁ := by
    rw [hpos_two t₁ ht1_ge (hs1.trans hs2), execTargetsPos_seg1 ht1_ge le_rfl]
    split_ifs with hx
    · rw [show t₁ - t = |x₁ - x| by ring, abs_of_nonneg (sub_nonneg.mpr hx)]; ring
    · push Not at hx
      rw [show t₁ - t = |x₁ - x| by ring, abs_of_neg (sub_neg.mpr hx)]; ring
  rcases γ.exists_pos_between (ht.trans ht1_ge) hs1
      (by rw [hpos_t1]; exact ⟨(min_le_left _ _).trans hge, hle.trans (le_max_right _ _)⟩) with
    ⟨r, ⟨hr1, hr2⟩, hr3⟩
  exact ⟨r, hi_rel.trans (ht1_ge.trans hr1), hr2, hr3⟩

private theorem openLR_step_pos_after_t1 {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    {t tNext x x₁ p : ℝ} (hx1_le_p : x₁ ≤ p)
    (hpos_two : ∀ s : ℝ, t ≤ s → s ≤ tNext →
      (runPlanTraj Q (openLRPlanner P)).pos s = execTargetsPos t x [x₁, p] s)
    {s : ℝ} (hs1 : t + |x₁ - x| ≤ s) (hs2 : s ≤ tNext) :
    x₁ ≤ (runPlanTraj Q (openLRPlanner P)).pos s ∧
      (runPlanTraj Q (openLRPlanner P)).pos s ≤ p := by
  have ht1_ge : t ≤ t + |x₁ - x| := by linarith [abs_nonneg (x₁ - x)]
  rw [hpos_two s (ht1_ge.trans hs1) hs2]
  rcases le_or_gt s (t + |x₁ - x| + |p - x₁|) with hle | hgt
  · rw [execTargetsPos_two_seg2 hs1 hle]
    simp only [hx1_le_p, ↓reduceIte]
    have habs : |p - x₁| = p - x₁ := abs_of_nonneg (sub_nonneg.mpr hx1_le_p)
    constructor <;> linarith
  · rw [execTargetsPos_two_seg3 (le_of_lt hgt)]
    exact ⟨hx1_le_p, le_rfl⟩

/-! ### Sharp repair of `claim:OpenChainSaw` (`main.tex:815-822`) -/

private theorem openLR_step_chainSaw {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    {t tNext x : ℝ} {S : Finset (Fin (n + 1))}
    (ht : 0 ≤ t) (ht_lt : t < tNext)
    (hno_mid : ∀ i : Fin (n + 1), t < (Q.req i).rel → tNext ≤ (Q.req i).rel)
    (htNext_ex : ∃ i : Fin (n + 1), (Q.req i).rel = tNext)
    (hpos_on : ∀ u : ℝ, t ≤ u → u ≤ tNext →
      (runPlanTraj Q (openLRPlanner P)).pos u =
        execTargetsPos t x
          ((openLRPlanner P).targets t x
            (relUnservIdx Q t (updateServed Q t S [(t, x)]))
            (unrelIdx Q t) (fun i => (Q.req i).pos)) u)
    (hServIff : ∀ i : Fin (n + 1), (Q.req i).ServedBy (runPlanTraj Q (openLRPlanner P)) t ↔
      i ∈ updateServed Q t S [(t, x)])
    {t_drop : ℝ} (ht_lt_drop : t < t_drop) (hdrop_le : t_drop ≤ tNext)
    (hD_drop : openDelayD Q (runPlanTraj Q (openLRPlanner P)) t_drop ≤ maxPredErr Q P) :
    ∀ t' : ℝ, t_drop ≤ t' → t' ≤ tNext →
      openDelayD Q (runPlanTraj Q (openLRPlanner P)) t' ≤ maxPredErr Q P := by
  classical
  set γ := runPlanTraj Q (openLRPlanner P)
  set S' := updateServed Q t S [(t, x)]
  set O := relUnservIdx Q t S'
  set U := unrelIdx Q t
  have hU_ne : U.Nonempty := by
    rcases htNext_ex with ⟨i, hi⟩; exact ⟨i, (mem_unrelIdx Q t i).mpr (by linarith)⟩
  set p := openMinPred P U hU_ne
  set Opos := O.image (fun i => (Q.req i).pos)
  set x₁ := extSet false Opos p
  have hx1_le_p : x₁ ≤ p := extSet_false_le (Or.inr rfl)
  have hO_ge_x1 : ∀ i ∈ O, x₁ ≤ (Q.req i).pos := fun i hi =>
    extSet_false_le (Or.inl (Finset.mem_image_of_mem _ hi))
  have htargets : (openLRPlanner P).targets t x O U (fun i => (Q.req i).pos) = [x₁, p] :=
    openLRPlanner_targets_of_nonempty P t x O U _ hU_ne
  have hpos_two : ∀ s : ℝ, t ≤ s → s ≤ tNext → γ.pos s = execTargetsPos t x [x₁, p] s := by
    intro s hs1 hs2; have := hpos_on s hs1 hs2; rwa [htargets] at this
  set t₁ := t + |x₁ - x|
  set t₂ := t₁ + |p - x₁|
  set u := leftUnrelOpenGe Q tNext
  have hu_eq : ∀ s : ℝ, t < s → s ≤ tNext → leftUnrelOpenGe Q s = u := by
    intro s hs1 hs2
    refine leftUnrelOpenGe_eq_of_no_rel_between Q fun i => ?_
    exact ⟨fun hsi => hno_mid i (hs1.trans_le hsi), fun hNi => hs2.trans hNi⟩
  have hpu : |p - u| ≤ maxPredErr Q P :=
    abs_openMinPred_sub_leftUnrel_le Q P hU_ne fun i => by
      rw [mem_unrelIdx]
      exact ⟨fun hti => hno_mid i hti, fun hNi => ht_lt.trans_le hNi⟩
  have hPhaseA : ∀ s : ℝ, t_drop ≤ s → s ≤ min t₁ tNext → openDelayD Q γ s ≤ maxPredErr Q P := by
    intro s hds hs_min
    have ht_lt_s : t < s := ht_lt_drop.trans_le hds
    have hs_t1 : s ≤ t₁ := hs_min.trans (min_le_left _ _)
    have hs_tN : s ≤ tNext := hs_min.trans (min_le_right _ _)
    have hd_t1 : t_drop ≤ t₁ := hds.trans hs_t1
    by_cases hxx1 : x ≤ x₁
    · have hpos_s : γ.pos s = x + (s - t) := by
        rw [hpos_two s (le_of_lt ht_lt_s) hs_tN, execTargetsPos_seg1 (le_of_lt ht_lt_s) hs_t1]
        simp [hxx1]
      have hpos_d : γ.pos t_drop = x + (t_drop - t) := by
        rw [hpos_two t_drop (le_of_lt ht_lt_drop) hdrop_le,
          execTargetsPos_seg1 (le_of_lt ht_lt_drop) hd_t1]
        simp [hxx1]
      have habs : |x₁ - x| = x₁ - x := abs_of_nonneg (sub_nonneg.mpr hxx1)
      have hDs : openDelayD Q γ s = |γ.pos s - u| :=
        openLR_step_D_of_swept Q P hno_mid htNext_ex hServIff ht_lt_s hs_tN
          fun i hti hni hlt => by
            have hiO : i ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti, hni⟩
            linarith [hO_ge_x1 i hiO]
      have hDd : openDelayD Q γ t_drop = |γ.pos t_drop - u| :=
        openLR_step_D_of_swept Q P hno_mid htNext_ex hServIff ht_lt_drop hdrop_le
          fun i hti hni hlt => by
            have hiO : i ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti, hni⟩
            linarith [hO_ge_x1 i hiO]
      rw [hDs]; rw [hDd] at hD_drop; rw [abs_le] at hD_drop hpu ⊢
      constructor <;> linarith
    · push Not at hxx1
      have hpos_s : γ.pos s = x - (s - t) := by
        rw [hpos_two s (le_of_lt ht_lt_s) hs_tN, execTargetsPos_seg1 (le_of_lt ht_lt_s) hs_t1]
        simp [not_le.mpr hxx1]
      have hpos_d : γ.pos t_drop = x - (t_drop - t) := by
        rw [hpos_two t_drop (le_of_lt ht_lt_drop) hdrop_le,
          execTargetsPos_seg1 (le_of_lt ht_lt_drop) hd_t1]
        simp [not_le.mpr hxx1]
      have habs : |x₁ - x| = x - x₁ := by rw [abs_of_neg (sub_neg.mpr hxx1)]; ring
      have hne_s : ∃ i : Fin (n + 1), s ≤ (Q.req i).rel := by
        rcases htNext_ex with ⟨i, hi⟩; exact ⟨i, hs_tN.trans (le_of_eq hi.symm)⟩
      have hne_d : ∃ i : Fin (n + 1), t_drop ≤ (Q.req i).rel := by
        rcases htNext_ex with ⟨i, hi⟩; exact ⟨i, hdrop_le.trans (le_of_eq hi.symm)⟩
      rcases le_or_gt (leftOut Q γ t_drop) (γ.pos s) with hLO_le | hLO_gt
      · have hLO_mono : leftOut Q γ t_drop ≤ leftOut Q γ s :=
          le_leftOut Q γ hLO_le fun i hi_ns =>
            leftOut_le_of_not_served Q γ t_drop fun hsd => hi_ns (hsd.mono hds)
        rw [openDelayD_eq_linear Q γ hne_s, hu_eq s ht_lt_s hs_tN]
        rw [openDelayD_eq_linear Q γ hne_d, hu_eq t_drop ht_lt_drop hdrop_le] at hD_drop
        linarith
      · have hLO_eq : leftOut Q γ s = γ.pos s := by
          refine le_antisymm (leftOut_le_pos Q γ s) (le_leftOut Q γ le_rfl fun i hi_ns => ?_)
          exact le_of_lt (hLO_gt.trans_le (leftOut_le_of_not_served Q γ t_drop fun hsd =>
            hi_ns (hsd.mono hds)))
        have hx1_eq_p : x₁ = p := by
          rcases exists_eq_extSet_false Opos p with heq | ⟨y, hyO, heq⟩
          · exact heq
          · rcases Finset.mem_image.mp hyO with ⟨i, hiO, rfl⟩
            have hi_not_d : ¬ (Q.req i).ServedBy γ t_drop := by
              rintro ⟨r, hr1, hr2, hr3⟩
              rcases le_or_gt r t with hrt | hrt
              · exact ((mem_relUnservIdx Q t S' i).mp hiO).2 ((hServIff i).mp ⟨r, hr1, hrt, hr3⟩)
              · have hpos_r : γ.pos r = x - (r - t) := by
                  rw [hpos_two r (le_of_lt hrt) (hr2.trans hdrop_le),
                    execTargetsPos_seg1 (le_of_lt hrt) (hr2.trans hd_t1)]
                  simp [not_le.mpr hxx1]
                have hsd : s = t_drop := by linarith
                subst hsd
                exact not_le_of_gt hLO_gt (leftOut_le_pos Q γ s)
            have hLO_le_x1 : leftOut Q γ t_drop ≤ x₁ := by
              change leftOut Q γ t_drop ≤ extSet false Opos p
              rw [heq]; exact leftOut_le_of_not_served Q γ t_drop hi_not_d
            linarith
        rw [openDelayD_eq_linear Q γ hne_s, hu_eq s ht_lt_s hs_tN, hLO_eq]
        rw [abs_le] at hpu
        linarith
  intro t' hdt' ht'N
  have ht_lt_t' : t < t' := ht_lt_drop.trans_le hdt'
  rcases le_or_gt t' t₁ with ht'_le | ht'_gt
  · exact hPhaseA t' hdt' (le_min ht'_le ht'N)
  · have hDt' : openDelayD Q γ t' = |γ.pos t' - u| :=
      openLR_step_D_of_swept Q P hno_mid htNext_ex hServIff ht_lt_t' ht'N
        fun i hti hni hlt =>
          openLR_step_served_after_t1 Q P ht hpos_two (le_of_lt ht'_gt) ht'N hti
            (hO_ge_x1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti, hni⟩)) (le_of_lt hlt)
    rw [hDt']
    have ⟨hge_x1, hle_p⟩ := openLR_step_pos_after_t1 Q P hx1_le_p hpos_two (le_of_lt ht'_gt) ht'N
    rcases le_or_gt t_drop t₁ with hd_le | hd_gt
    · have ht1_le_N : t₁ ≤ tNext := (le_of_lt ht'_gt).trans ht'N
      have hDt1_le : openDelayD Q γ t₁ ≤ maxPredErr Q P :=
        hPhaseA t₁ hd_le (le_min le_rfl ht1_le_N)
      have ht_lt_t1 : t < t₁ := ht_lt_drop.trans_le hd_le
      have hDt1_eq : openDelayD Q γ t₁ = |γ.pos t₁ - u| :=
        openLR_step_D_of_swept Q P hno_mid htNext_ex hServIff ht_lt_t1 ht1_le_N
          fun i hti hni hlt =>
            openLR_step_served_after_t1 Q P ht hpos_two le_rfl ht1_le_N hti
              (hO_ge_x1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti, hni⟩)) (le_of_lt hlt)
      have hpos_t1 : γ.pos t₁ = x₁ := by
        rw [hpos_two t₁ (le_of_lt ht_lt_t1) ht1_le_N,
          execTargetsPos_seg1 (le_of_lt ht_lt_t1) le_rfl]
        split_ifs with hx
        · rw [show t₁ - t = |x₁ - x| by ring, abs_of_nonneg (sub_nonneg.mpr hx)]; ring
        · push Not at hx
          rw [show t₁ - t = |x₁ - x| by ring, abs_of_neg (sub_neg.mpr hx)]; ring
      rw [hDt1_eq, hpos_t1] at hDt1_le
      rw [abs_le] at hDt1_le hpu ⊢
      constructor <;> linarith
    · have hDd_eq : openDelayD Q γ t_drop = |γ.pos t_drop - u| :=
        openLR_step_D_of_swept Q P hno_mid htNext_ex hServIff ht_lt_drop hdrop_le
          fun i hti hni hlt =>
            openLR_step_served_after_t1 Q P ht hpos_two (le_of_lt hd_gt) hdrop_le hti
              (hO_ge_x1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti, hni⟩)) (le_of_lt hlt)
      have hpos_mono : γ.pos t_drop ≤ γ.pos t' := by
        rcases le_or_gt t₂ t' with ht2_le | ht2_gt
        · rw [hpos_two t' (le_of_lt ht_lt_t') ht'N, execTargetsPos_two_seg3 ht2_le]
          exact (openLR_step_pos_after_t1 Q P hx1_le_p hpos_two (le_of_lt hd_gt) hdrop_le).2
        · rw [hpos_two t_drop (le_of_lt ht_lt_drop) hdrop_le,
            execTargetsPos_two_seg2 (le_of_lt hd_gt) (hdt'.trans (le_of_lt ht2_gt)),
            hpos_two t' (le_of_lt ht_lt_t') ht'N,
            execTargetsPos_two_seg2 (le_of_lt ht'_gt) (le_of_lt ht2_gt)]
          simp only [hx1_le_p, ↓reduceIte]
          linarith
      rw [hDd_eq] at hD_drop
      rw [abs_le] at hD_drop hpu ⊢
      constructor <;> linarith

/-- **Sharp repair of `claim:OpenChainSaw` (`main.tex:815-822`)**:
for `γ = runPlanTraj Q (openLRPlanner P)`, if `D(t_drop) ≤ M`, no request is released in
`[t_drop, t_next)`, and at least one request is released at or after `t_next`, then
`D(t') ≤ M` for all `t' ∈ [t_drop, t_next]`. -/
public theorem claim_OpenChainSaw_repaired {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    {t_drop t_next : ℝ} (h0 : 0 ≤ t_drop) (hle : t_drop ≤ t_next)
    (hno_rel : ∀ i : Fin (n + 1), (Q.req i).rel < t_drop ∨ t_next ≤ (Q.req i).rel)
    (hnext_ex : ∃ i : Fin (n + 1), t_next ≤ (Q.req i).rel)
    (hD_drop : openDelayD Q (runPlanTraj Q (openLRPlanner P)) t_drop ≤ maxPredErr Q P) :
    ∀ t' : ℝ, t_drop ≤ t' → t' ≤ t_next →
      openDelayD Q (runPlanTraj Q (openLRPlanner P)) t' ≤ maxPredErr Q P := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · intro t' h1 h2; rw [le_antisymm h2 h1]; exact hD_drop
  · have h0_lt : 0 < t_drop := by
      rcases hno_rel 0 with h | h
      · rw [Q.req_zero] at h; simpa using h
      · rw [Q.req_zero] at h; simp at h; linarith
    set PropGoal : Prop :=
      ∀ t' : ℝ, t_drop ≤ t' → t' ≤ t_next →
        openDelayD Q (runPlanTraj Q (openLRPlanner P)) t' ≤ maxPredErr Q P
    rcases runPlanWaypoints_induction_exact Q (openLRPlanner P)
      (Inv := fun t _ _ => t < t_drop ∨ PropGoal)
      (hinit := Or.inl h0_lt)
      (hstep := fun t tNext x S ht ht_lt hno_mid htNext_ex hInv hpos_on hServIff => by
        rcases hInv with ht_lt_d | hG
        · by_cases hd_le : tNext < t_drop
          · exact Or.inl hd_le
          · push Not at hd_le
            have htn_le : t_next ≤ tNext := by
              rcases htNext_ex with ⟨i, hi⟩
              rcases hno_rel i with hlt_i | hge_i
              · rw [hi] at hlt_i; linarith
              · rwa [hi] at hge_i
            exact Or.inr fun t' h1 h2 =>
              openLR_step_chainSaw Q P ht ht_lt hno_mid htNext_ex hpos_on hServIff
                ht_lt_d (hle.trans htn_le) hD_drop t' h1 (h2.trans htn_le)
        · exact Or.inr hG) with ⟨_, _, hInv, _⟩
    rcases hInv with hlast_lt | hG
    · rcases hnext_ex with ⟨i, hi⟩
      linarith [rel_le_lastRel Q i]
    · exact hG

/-! ### Concrete counterexample to literal `claim:OpenChainSaw` (`main.tex:815-822`) -/

/-- Counterexample instance for literal `claim:OpenChainSaw`:
`q₀ = (0, 0)`, `q₁ = (-1, 1)`, `q₂ = (2, 10)`. -/
@[expose] public def chainSawExInst : Instance 2 where
  req
    | 0 => Request.origin
    | 1 => ⟨-1, 1, by norm_num⟩
    | 2 => ⟨2, 10, by norm_num⟩
  req_zero := rfl

/-- Exact (zero-error) location predictions for `chainSawExInst`. -/
@[expose] public def chainSawExPred : LocationsPred 2 where
  pred i := (chainSawExInst.req i).pos
  pred_zero := rfl

private theorem chainSawEx_maxPredErr :
    maxPredErr chainSawExInst chainSawExPred = 0 := by
  refine le_antisymm ?_ (maxPredErr_nonneg _ _)
  refine maxPredErr_le_of_forall _ _ fun i => ?_
  simp [chainSawExPred]

private theorem chainSawEx_nearFirst_eq :
    NEARFIRST.traj chainSawExInst chainSawExPred =
      runPlanTraj chainSawExInst (openLRPlanner chainSawExPred) := by
  have hL : predLeftExt chainSawExPred = -1 := by
    refine le_antisymm (predLeftExt_le chainSawExPred 1) ?_
    refine le_predLeftExt_of_forall _ fun i => ?_
    fin_cases i <;> norm_num [chainSawExPred, chainSawExInst]
  have hR : predRightExt chainSawExPred = 2 := by
    refine le_antisymm ?_ (le_predRightExt chainSawExPred 2)
    refine predRightExt_le_of_forall _ fun i => ?_
    fin_cases i <;> norm_num [chainSawExPred, chainSawExInst]
  rw [NEARFIRST_traj_eq, hL, hR]
  have hlt : |(-1 : ℝ)| < |(2 : ℝ)| := by norm_num
  simp only [hlt, ↓reduceIte]

private theorem chainSawEx_pos_vals :
    let γ := NEARFIRST.traj chainSawExInst chainSawExPred
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → γ.pos u = -u) ∧
    (∀ u : ℝ, 1 ≤ u → u ≤ 4 → γ.pos u = u - 2) := by
  classical
  rw [chainSawEx_nearFirst_eq]
  set Q := chainSawExInst
  set P := chainSawExPred
  set γ := runPlanTraj Q (openLRPlanner P)
  set Goal1 : Prop := ∀ u : ℝ, 0 ≤ u → u ≤ 1 → γ.pos u = -u
  set Goal2 : Prop := ∀ u : ℝ, 1 ≤ u → u ≤ 4 → γ.pos u = u - 2
  rcases runPlanWaypoints_induction_exact Q (openLRPlanner P)
    (Inv := fun t x S =>
      (t = 0 ∧ x = 0) ∨
      (t = 1 ∧ x = -1 ∧ Goal1 ∧ (∀ i : Fin 3, i ∈ updateServed Q 1 S [(1, -1)] ↔ i ≠ 2)) ∨
      (t = 10 ∧ Goal1 ∧ Goal2))
    (hinit := Or.inl ⟨rfl, rfl⟩)
    (hstep := fun t tNext x S ht ht_lt hno_mid htNext_ex hInv hpos_on hServIff => by
      rcases hInv with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hG1, hS1⟩ | ⟨rfl, _, _⟩
      · have htN : tNext = 1 := by
          have hle1 : tNext ≤ 1 := hno_mid 1 (by norm_num [Q, chainSawExInst])
          rcases htNext_ex with ⟨i, hi⟩
          fin_cases i
          · simp [Q, chainSawExInst] at hi; linarith
          · simp [Q, chainSawExInst] at hi; linarith
          · simp [Q, chainSawExInst] at hi; linarith
        subst htN
        set S' := updateServed Q 0 S [(0, 0)]
        set O := relUnservIdx Q 0 S'
        set U := unrelIdx Q 0
        have h0_serv : (0 : Fin 3) ∈ S' := by
          rw [← hServIff 0]
          exact ⟨0, by simp [Q, chainSawExInst], le_rfl, γ.pos_zero⟩
        have hO_empty : O = ∅ := by
          ext i; simp only [O, mem_relUnservIdx, Finset.notMem_empty, iff_false, not_and]
          fin_cases i
          · intro _; exact not_not.mpr h0_serv
          · intro h; norm_num [Q, chainSawExInst] at h
          · intro h; norm_num [Q, chainSawExInst] at h
        have hU_eq : U = {1, 2} := by
          ext i; simp only [U, mem_unrelIdx, Finset.mem_insert, Finset.mem_singleton]
          fin_cases i <;> norm_num [Q, chainSawExInst]
        have hU_ne : U.Nonempty := by rw [hU_eq]; simp
        have hp_eq : openMinPred P U hU_ne = -1 := by
          rw [openMinPred_eq_inf']
          refine le_antisymm ?_ ?_
          · change U.inf' hU_ne P.pred ≤ P.pred 1
            exact Finset.inf'_le P.pred (by rw [hU_eq]; simp)
          · refine Finset.le_inf' hU_ne P.pred fun i hi => ?_
            rw [hU_eq] at hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl <;> norm_num [P, chainSawExPred, chainSawExInst]
        have hx1_eq : extSet false (O.image fun i => (Q.req i).pos) (-1) = -1 := by
          rw [hO_empty, Finset.image_empty, extSet_false_eq]; simp
        have hys : (openLRPlanner P).targets 0 0 O U (fun i => (Q.req i).pos) = [-1, -1] := by
          rw [openLRPlanner_targets_of_nonempty P 0 0 O U _ hU_ne, hp_eq, hx1_eq]
        have hG1 : Goal1 := by
          intro u hu0 hu1
          have hp := hpos_on u hu0 hu1
          rw [hys, execTargetsPos_seg1 hu0 (by norm_num; linarith)] at hp
          norm_num at hp; linarith
        have hseg_eq : execTargetsClipped 0 0 1 [-1, -1] = [(1, -1), (1, -1), (1, -1)] := by
          simp [execTargetsClipped_cons, execTargetsClipped_nil]
        have h2_nserv : (2 : Fin 3) ∉ S' := by
          rw [← hServIff 2]
          rintro ⟨s, hs1, hs2, _⟩; norm_num [Q, chainSawExInst] at hs1; linarith
        have hxNext : ((execTargetsClipped 0 0 1
            ((openLRPlanner P).targets 0 0 O U (fun i => (Q.req i).pos))).getLast
            (execTargetsClipped_nonempty _ _ _ _)).2 = -1 := by
          simp [hys, hseg_eq]
        right; left
        refine ⟨rfl, hxNext, hG1, fun i => ?_⟩
        rw [hys, hseg_eq]
        simp only [mem_updateServed, hitsSegList_cons, hitsSegList_singleton]
        fin_cases i
        · simp [Q, chainSawExInst, h0_serv]
        · simp [Q, chainSawExInst]
        · simp [Q, chainSawExInst, h2_nserv]
      · have htN : tNext = 10 := by
          rcases htNext_ex with ⟨i, hi⟩
          fin_cases i
          · simp [Q, chainSawExInst] at hi; linarith
          · simp [Q, chainSawExInst] at hi; linarith
          · simp [Q, chainSawExInst] at hi; linarith
        subst htN
        set S' := updateServed Q 1 S [(1, -1)]
        set O := relUnservIdx Q 1 S'
        set U := unrelIdx Q 1
        have hO_empty : O = ∅ := by
          ext i; simp only [O, mem_relUnservIdx, Finset.notMem_empty, iff_false, not_and]
          fin_cases i
          · intro _; exact not_not.mpr ((hS1 0).mpr (by decide))
          · intro _; exact not_not.mpr ((hS1 1).mpr (by decide))
          · intro h; norm_num [Q, chainSawExInst] at h
        have hU_eq : U = {2} := by
          ext i; simp only [U, mem_unrelIdx, Finset.mem_singleton]
          fin_cases i <;> norm_num [Q, chainSawExInst]
        have hU_ne : U.Nonempty := by rw [hU_eq]; simp
        have hp_eq : openMinPred P U hU_ne = 2 := by
          rw [openMinPred_eq_inf']; simp [hU_eq, P, chainSawExPred, chainSawExInst]
        have hx1_eq : extSet false (O.image fun i => (Q.req i).pos) 2 = 2 := by
          rw [hO_empty, Finset.image_empty, extSet_false_eq]; simp
        have hys : (openLRPlanner P).targets 1 (-1) O U (fun i => (Q.req i).pos) = [2, 2] := by
          rw [openLRPlanner_targets_of_nonempty P 1 (-1) O U _ hU_ne, hp_eq, hx1_eq]
        have hG2 : Goal2 := by
          intro u hu1 hu4
          have hp := hpos_on u hu1 (hu4.trans (by norm_num))
          rw [hys, execTargetsPos_seg1 hu1 (by norm_num; linarith)] at hp
          norm_num at hp; linarith
        exact Or.inr (Or.inr ⟨rfl, hG1, hG2⟩)
      · rcases htNext_ex with ⟨i, hi⟩
        fin_cases i
        · simp [Q, chainSawExInst] at hi; linarith
        · simp [Q, chainSawExInst] at hi; linarith
        · simp [Q, chainSawExInst] at hi; linarith) with ⟨_, _, hInv, _⟩
  have hlast : lastRel Q = 10 := by
    refine le_antisymm ?_ (rel_le_lastRel Q 2)
    refine lastRel_le_of_forall _ fun i => ?_
    fin_cases i <;> norm_num [Q, chainSawExInst]
  rcases hInv with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hG1, hG2⟩
  · linarith
  · linarith
  · exact ⟨hG1, hG2⟩

/-- **Counterexample to literal `claim:OpenChainSaw` (`main.tex:815-822`)**:
on `chainSawExInst` with exact predictions `chainSawExPred` (`M = 0`), `γ = NEARFIRST.traj Q P`
satisfies `D(1) = 0 ≤ M` at `t_drop = 1`, the earliest release strictly after `1` is `t_next = 10`,
yet at `t' = 2 ∈ [1, 10]` we have `D(2) = 2 > 0 = M`. -/
public theorem counterexample_claim_OpenChainSaw :
    let Q := chainSawExInst
    let P := chainSawExPred
    let γ := NEARFIRST.traj Q P
    openDelayD Q γ 1 ≤ maxPredErr Q P ∧
    (∃ i : Fin 3, (Q.req i).rel = 10) ∧
    (∀ i : Fin 3, 1 < (Q.req i).rel → 10 ≤ (Q.req i).rel) ∧
    (1 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 10 ∧
    maxPredErr Q P < openDelayD Q γ 2 := by
  dsimp only
  set Q := chainSawExInst
  set P := chainSawExPred
  set γ := NEARFIRST.traj Q P
  obtain ⟨hpos1, hpos2⟩ := chainSawEx_pos_vals
  have hM : maxPredErr Q P = 0 := chainSawEx_maxPredErr
  have hpos_at1 : γ.pos 1 = -1 := by simpa using hpos1 1 (by norm_num) le_rfl
  have hpos_at2 : γ.pos 2 = 0 := by
    have := hpos2 2 (by norm_num) (by norm_num); linarith
  have hserv0_1 : (Q.req 0).ServedBy γ 1 :=
    ⟨0, by simp [Q, chainSawExInst], by norm_num, γ.pos_zero⟩
  have hserv1_1 : (Q.req 1).ServedBy γ 1 :=
    ⟨1, by norm_num [Q, chainSawExInst], le_rfl, hpos_at1⟩
  have hLO1 : leftOut Q γ 1 = -1 := by
    refine le_antisymm ?_ (le_leftOut Q γ (by rw [hpos_at1]) fun i hi => ?_)
    · rw [← hpos_at1]; exact leftOut_le_pos Q γ 1
    · fin_cases i
      · exact absurd hserv0_1 hi
      · exact absurd hserv1_1 hi
      · norm_num [Q, chainSawExInst]
  have hLO2 : leftOut Q γ 2 = 0 := by
    refine le_antisymm ?_ (le_leftOut Q γ (by rw [hpos_at2]) fun i hi => ?_)
    · rw [← hpos_at2]; exact leftOut_le_pos Q γ 2
    · fin_cases i
      · exact absurd (hserv0_1.mono (by norm_num)) hi
      · exact absurd (hserv1_1.mono (by norm_num)) hi
      · norm_num [Q, chainSawExInst]
  have hR : rightExt Q = 2 := by
    refine le_antisymm ?_ (le_rightExt Q 2)
    refine rightExt_le_of_forall _ fun i => ?_
    fin_cases i <;> norm_num [Q, chainSawExInst]
  have hLU1 : leftUnrelOpenGe Q 1 = -1 := by
    refine le_antisymm
      (leftUnrelOpenGe_le_of_le_rel Q (i := 1) (by norm_num [Q, chainSawExInst])) ?_
    rw [leftUnrelOpenGe_eq_leftUnrelGe]
    refine le_leftUnrelGe_of_forall Q (rightExt Q) 1 (-1) (by rw [hR]; norm_num) fun i hi => ?_
    fin_cases i
    · norm_num [Q, chainSawExInst] at hi
    · norm_num [Q, chainSawExInst]
    · norm_num [Q, chainSawExInst]
  have hLU2 : leftUnrelOpenGe Q 2 = 2 := by
    refine le_antisymm
      (leftUnrelOpenGe_le_of_le_rel Q (i := 2) (by norm_num [Q, chainSawExInst])) ?_
    rw [leftUnrelOpenGe_eq_leftUnrelGe]
    refine le_leftUnrelGe_of_forall Q (rightExt Q) 2 2 (by rw [hR]) fun i hi => ?_
    fin_cases i
    · norm_num [Q, chainSawExInst] at hi
    · norm_num [Q, chainSawExInst] at hi
    · norm_num [Q, chainSawExInst]
  have hD1 : openDelayD Q γ 1 = 0 := by
    rw [openDelayD_eq, hpos_at1, hLO1, hLU1]; norm_num
  have hD2 : openDelayD Q γ 2 = 2 := by
    rw [openDelayD_eq, hpos_at2, hLO2, hLU2]; norm_num
  refine ⟨by linarith, ⟨2, rfl⟩, fun i hi => ?_, by norm_num, by norm_num, by linarith⟩
  fin_cases i
  · norm_num [Q, chainSawExInst] at hi
  · norm_num [Q, chainSawExInst] at hi
  · norm_num [Q, chainSawExInst]

/-! ### Sharp repair of `claim:OpenFastFinish` (`main.tex:844-849`) -/

private theorem openChaseTime_bounds {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    (γ : Trajectory) :
    0 ≤ openChaseTime Q P γ ∧ openChaseTime Q P γ ≤ lastRel Q ∧
    (∀ s : ℝ, openChaseTime Q P γ < s → s ≤ lastRel Q →
      maxPredErr Q P < openDelayD Q γ s) := by
  set S : Set ℝ := { t : ℝ | 0 ≤ t ∧ t ≤ lastRel Q ∧
    ∀ t' : ℝ, t < t' → t' ≤ lastRel Q → maxPredErr Q P < openDelayD Q γ t' }
  have hne : S.Nonempty := ⟨lastRel Q, lastRel_nonneg Q, le_rfl, fun _ h1 h2 => by linarith⟩
  have hbdd : BddBelow S := ⟨0, fun _ ht => ht.1⟩
  refine ⟨le_csInf hne fun _ ht => ht.1, csInf_le hbdd ⟨lastRel_nonneg Q, le_rfl,
    fun _ h1 h2 => by linarith⟩, fun s hs1 hs2 => ?_⟩
  rcases (csInf_lt_iff hbdd hne).mp hs1 with ⟨t, htS, hts⟩
  exact htS.2.2 s hts hs2

private theorem openLR_psi_step_mono {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    {t tNext x : ℝ} {S : Finset (Fin (n + 1))}
    (ht : 0 ≤ t) (ht_lt : t < tNext)
    (hno_mid : ∀ i : Fin (n + 1), t < (Q.req i).rel → tNext ≤ (Q.req i).rel)
    (htNext_ex : ∃ i : Fin (n + 1), (Q.req i).rel = tNext)
    (hpos_on : ∀ u : ℝ, t ≤ u → u ≤ tNext →
      (runPlanTraj Q (openLRPlanner P)).pos u =
        execTargetsPos t x
          ((openLRPlanner P).targets t x
            (relUnservIdx Q t (updateServed Q t S [(t, x)]))
            (unrelIdx Q t) (fun i => (Q.req i).pos)) u)
    (hServIff : ∀ i : Fin (n + 1), (Q.req i).ServedBy (runPlanTraj Q (openLRPlanner P)) t ↔
      i ∈ updateServed Q t S [(t, x)])
    {a b : ℝ} (hta : t ≤ a) (hab : a ≤ b) (hbN : b ≤ tNext)
    (hD_gt : ∀ s : ℝ, a < s → s ≤ b →
      maxPredErr Q P < openDelayD Q (runPlanTraj Q (openLRPlanner P)) s) :
    b + (runPlanTraj Q (openLRPlanner P)).pos b -
        2 * leftOut Q (runPlanTraj Q (openLRPlanner P)) b ≤
      a + (runPlanTraj Q (openLRPlanner P)).pos a -
        2 * leftOut Q (runPlanTraj Q (openLRPlanner P)) a := by
  classical
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact le_rfl
  set γ := runPlanTraj Q (openLRPlanner P)
  set S' := updateServed Q t S [(t, x)]
  set O := relUnservIdx Q t S'
  set U := unrelIdx Q t
  have hU_ne : U.Nonempty := by
    rcases htNext_ex with ⟨i, hi⟩; exact ⟨i, (mem_unrelIdx Q t i).mpr (by linarith)⟩
  set p := openMinPred P U hU_ne
  set Opos := O.image (fun i => (Q.req i).pos)
  set x₁ := extSet false Opos p
  have hx1_le_p : x₁ ≤ p := extSet_false_le (Or.inr rfl)
  have hO_ge_x1 : ∀ i ∈ O, x₁ ≤ (Q.req i).pos := fun i hi =>
    extSet_false_le (Or.inl (Finset.mem_image_of_mem _ hi))
  have htargets : (openLRPlanner P).targets t x O U (fun i => (Q.req i).pos) = [x₁, p] :=
    openLRPlanner_targets_of_nonempty P t x O U _ hU_ne
  have hpos_two : ∀ s : ℝ, t ≤ s → s ≤ tNext → γ.pos s = execTargetsPos t x [x₁, p] s := by
    intro s hs1 hs2; have := hpos_on s hs1 hs2; rwa [htargets] at this
  set t₁ := t + |x₁ - x|
  set t₂ := t₁ + |p - x₁|
  set u := leftUnrelOpenGe Q tNext
  have hu_eq : ∀ s : ℝ, t < s → s ≤ tNext → leftUnrelOpenGe Q s = u := by
    intro s hs1 hs2
    refine leftUnrelOpenGe_eq_of_no_rel_between Q fun i => ?_
    exact ⟨fun hsi => hno_mid i (hs1.trans_le hsi), fun hNi => hs2.trans hNi⟩
  have hpu : |p - u| ≤ maxPredErr Q P :=
    abs_openMinPred_sub_leftUnrel_le Q P hU_ne fun i => by
      rw [mem_unrelIdx]
      exact ⟨fun hti => hno_mid i hti, fun hNi => ht_lt.trans_le hNi⟩
  have hb_le_t2 : b ≤ t₂ := by
    by_contra hgt; push Not at hgt
    have ht2_ge : t₁ ≤ t₂ := by linarith [abs_nonneg (p - x₁)]
    have hpos_b : γ.pos b = p := by
      rw [hpos_two b (hta.trans (le_of_lt hab_lt)) hbN, execTargetsPos_two_seg3 (le_of_lt hgt)]
    have hDb : openDelayD Q γ b = |p - u| := by
      rw [← hpos_b]
      exact openLR_step_D_of_swept Q P hno_mid htNext_ex hServIff (hta.trans_lt hab_lt) hbN
        fun i hti hni hlt =>
          openLR_step_served_after_t1 Q P ht hpos_two (ht2_ge.trans (le_of_lt hgt)) hbN hti
            (hO_ge_x1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti, hni⟩)) (le_of_lt hlt)
    linarith [hD_gt b hab_lt le_rfl]
  have hPhaseA_mono : ∀ a' b' : ℝ, a ≤ a' → a' ≤ b' → b' ≤ min b t₁ →
      b' + γ.pos b' - 2 * leftOut Q γ b' ≤ a' + γ.pos a' - 2 * leftOut Q γ a' := by
    intro a' b' haa' hab' hb'_min
    rcases eq_or_lt_of_le hab' with rfl | hab'_lt
    · exact le_rfl
    have hb'_b : b' ≤ b := hb'_min.trans (min_le_left _ _)
    have hb'_t1 : b' ≤ t₁ := hb'_min.trans (min_le_right _ _)
    have ha'_t1 : a' ≤ t₁ := hab'.trans hb'_t1
    have ht_a' : t ≤ a' := hta.trans haa'
    have ht_b' : t ≤ b' := ht_a'.trans (le_of_lt hab'_lt)
    have hb'_N : b' ≤ tNext := hb'_b.trans hbN
    have ha'_N : a' ≤ tNext := hab'.trans hb'_N
    by_cases hxx1 : x ≤ x₁
    · have hpos_a' : γ.pos a' = x + (a' - t) := by
        rw [hpos_two a' ht_a' ha'_N, execTargetsPos_seg1 ht_a' ha'_t1]; simp [hxx1]
      have hpos_b' : γ.pos b' = x + (b' - t) := by
        rw [hpos_two b' ht_b' hb'_N, execTargetsPos_seg1 ht_b' hb'_t1]; simp [hxx1]
      have hle_x1 : γ.pos b' ≤ x₁ := by
        have habs : |x₁ - x| = x₁ - x := abs_of_nonneg (sub_nonneg.mpr hxx1)
        linarith
      have hDb' : openDelayD Q γ b' = |γ.pos b' - u| :=
        openLR_step_D_of_swept Q P hno_mid htNext_ex hServIff (ht_a'.trans_lt hab'_lt) hb'_N
          fun i hti hni hlt => by
            have hiO : i ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti, hni⟩
            linarith [hO_ge_x1 i hiO]
      have hpos_le_u : γ.pos b' ≤ u := by
        by_contra hgt; push Not at hgt
        rw [abs_of_pos (sub_pos.mpr hgt)] at hDb'
        rw [abs_le] at hpu
        linarith [hD_gt b' (haa'.trans_lt hab'_lt) hb'_b]
      have hLO_b' : leftOut Q γ b' = γ.pos b' := by
        refine le_antisymm (leftOut_le_pos Q γ b') (le_leftOut Q γ le_rfl fun i hi_ns => ?_)
        by_cases hti : (Q.req i).rel ≤ t
        · have hiO : i ∈ O :=
            (mem_relUnservIdx Q t S' i).mpr
              ⟨hti, fun hmem => hi_ns (((hServIff i).mpr hmem).mono ht_b')⟩
          exact hle_x1.trans (hO_ge_x1 i hiO)
        · push Not at hti
          have hrel_b' : b' ≤ (Q.req i).rel := hb'_N.trans (hno_mid i hti)
          have : u ≤ (Q.req i).pos := by
            rw [← hu_eq b' (ht_a'.trans_lt hab'_lt) hb'_N]
            exact leftUnrelOpenGe_le_of_le_rel Q hrel_b'
          exact hpos_le_u.trans this
      have hLO_a'_le : leftOut Q γ a' ≤ γ.pos a' := leftOut_le_pos Q γ a'
      rw [hLO_b']
      linarith
    · push Not at hxx1
      have hpos_a' : γ.pos a' = x - (a' - t) := by
        rw [hpos_two a' ht_a' ha'_N, execTargetsPos_seg1 ht_a' ha'_t1]; simp [not_le.mpr hxx1]
      have hpos_b' : γ.pos b' = x - (b' - t) := by
        rw [hpos_two b' ht_b' hb'_N, execTargetsPos_seg1 ht_b' hb'_t1]; simp [not_le.mpr hxx1]
      have habs : |x₁ - x| = x - x₁ := by rw [abs_of_neg (sub_neg.mpr hxx1)]; ring
      have hge_x1 : x₁ ≤ γ.pos b' := by linarith
      have hLO_mono : leftOut Q γ a' ≤ leftOut Q γ b' := by
        refine le_leftOut Q γ ?_ fun i hi_ns =>
          leftOut_le_of_not_served Q γ a' fun hsa => hi_ns (hsa.mono hab')
        by_contra hgt; push Not at hgt
        have hLO_b' : leftOut Q γ b' = γ.pos b' := by
          refine le_antisymm (leftOut_le_pos Q γ b') (le_leftOut Q γ le_rfl fun i hi_ns => ?_)
          exact le_of_lt (hgt.trans_le (leftOut_le_of_not_served Q γ a' fun hsa =>
            hi_ns (hsa.mono hab')))
        have hx1_eq_p : x₁ = p := by
          rcases exists_eq_extSet_false Opos p with heq | ⟨y, hyO, heq⟩
          · exact heq
          · rcases Finset.mem_image.mp hyO with ⟨i, hiO, rfl⟩
            have hi_not_a' : ¬ (Q.req i).ServedBy γ a' := by
              rintro ⟨r, hr1, hr2, hr3⟩
              rcases le_or_gt r t with hrt | hrt
              · exact ((mem_relUnservIdx Q t S' i).mp hiO).2 ((hServIff i).mp ⟨r, hr1, hrt, hr3⟩)
              · have hpos_r : γ.pos r = x - (r - t) := by
                  rw [hpos_two r (le_of_lt hrt) (hr2.trans ha'_N),
                    execTargetsPos_seg1 (le_of_lt hrt) (hr2.trans ha'_t1)]
                  simp [not_le.mpr hxx1]
                linarith
            have hLO_le : leftOut Q γ a' ≤ x₁ := by
              change leftOut Q γ a' ≤ extSet false Opos p
              rw [heq]; exact leftOut_le_of_not_served Q γ a' hi_not_a'
            linarith
        have hne_b' : ∃ i : Fin (n + 1), b' ≤ (Q.req i).rel := by
          rcases htNext_ex with ⟨i, hi⟩; exact ⟨i, hb'_N.trans (le_of_eq hi.symm)⟩
        have hDb' : openDelayD Q γ b' = u - γ.pos b' := by
          rw [openDelayD_eq_linear Q γ hne_b', hu_eq b' (ht_a'.trans_lt hab'_lt) hb'_N, hLO_b']
          ring
        rw [abs_le] at hpu
        linarith [hD_gt b' (haa'.trans_lt hab'_lt) hb'_b]
      linarith
  have hPhaseB_mono : ∀ a' b' : ℝ, max a t₁ ≤ a' → a' ≤ b' → b' ≤ b →
      b' + γ.pos b' - 2 * leftOut Q γ b' ≤ a' + γ.pos a' - 2 * leftOut Q γ a' := by
    intro a' b' hmax hab' hb'b
    rcases eq_or_lt_of_le hab' with rfl | hab'_lt
    · exact le_rfl
    have haa' : a ≤ a' := (le_max_left _ _).trans hmax
    have ht1a' : t₁ ≤ a' := (le_max_right _ _).trans hmax
    have ht1_ge : t ≤ t₁ := by linarith [abs_nonneg (x₁ - x)]
    have ht_a' : t ≤ a' := ht1_ge.trans ht1a'
    have ht_b' : t ≤ b' := ht_a'.trans (le_of_lt hab'_lt)
    have hb'_N : b' ≤ tNext := hb'b.trans hbN
    have ha'_N : a' ≤ tNext := hab'.trans hb'_N
    have hb'_t2 : b' ≤ t₂ := hb'b.trans hb_le_t2
    have ha'_t2 : a' ≤ t₂ := hab'.trans hb'_t2
    have hpos_a' : γ.pos a' = x₁ + (a' - t₁) := by
      rw [hpos_two a' ht_a' ha'_N, execTargetsPos_two_seg2 ht1a' ha'_t2]
      simp only [hx1_le_p, ↓reduceIte]; rfl
    have hpos_b' : γ.pos b' = x₁ + (b' - t₁) := by
      rw [hpos_two b' ht_b' hb'_N, execTargetsPos_two_seg2 (ht1a'.trans (le_of_lt hab'_lt)) hb'_t2]
      simp only [hx1_le_p, ↓reduceIte]; rfl
    have hle_p : γ.pos b' ≤ p := by
      have habs : |p - x₁| = p - x₁ := abs_of_nonneg (sub_nonneg.mpr hx1_le_p)
      linarith
    have hDb' : openDelayD Q γ b' = |γ.pos b' - u| :=
      openLR_step_D_of_swept Q P hno_mid htNext_ex hServIff (ht_a'.trans_lt hab'_lt) hb'_N
        fun i hti hni hlt =>
          openLR_step_served_after_t1 Q P ht hpos_two (ht1a'.trans (le_of_lt hab'_lt)) hb'_N hti
            (hO_ge_x1 i ((mem_relUnservIdx Q t S' i).mpr ⟨hti, hni⟩)) (le_of_lt hlt)
    have hpos_le_u : γ.pos b' ≤ u := by
      by_contra hgt; push Not at hgt
      rw [abs_of_pos (sub_pos.mpr hgt)] at hDb'
      rw [abs_le] at hpu
      linarith [hD_gt b' (haa'.trans_lt hab'_lt) hb'b]
    have hLO_b' : leftOut Q γ b' = γ.pos b' := by
      refine le_antisymm (leftOut_le_pos Q γ b') (le_leftOut Q γ le_rfl fun i hi_ns => ?_)
      by_cases hti : (Q.req i).rel ≤ t
      · have hni : i ∉ S' := fun hmem => hi_ns (((hServIff i).mpr hmem).mono ht_b')
        by_contra hlt; push Not at hlt
        exact hi_ns (openLR_step_served_after_t1 Q P ht hpos_two (ht1a'.trans (le_of_lt hab'_lt))
          hb'_N hti (hO_ge_x1 i ((mem_relUnservIdx Q t S' i).mpr ⟨hti, hni⟩)) (le_of_lt hlt))
      · push Not at hti
        have hrel_b' : b' ≤ (Q.req i).rel := hb'_N.trans (hno_mid i hti)
        have : u ≤ (Q.req i).pos := by
          rw [← hu_eq b' (ht_a'.trans_lt hab'_lt) hb'_N]
          exact leftUnrelOpenGe_le_of_le_rel Q hrel_b'
        exact hpos_le_u.trans this
    have hLO_a'_le : leftOut Q γ a' ≤ γ.pos a' := leftOut_le_pos Q γ a'
    rw [hLO_b']
    linarith
  rcases le_or_gt b t₁ with hb_le | hb_gt
  · exact hPhaseA_mono a b le_rfl hab (le_min le_rfl hb_le)
  · rcases le_or_gt t₁ a with ht1_le | ht1_gt
    · exact hPhaseB_mono a b (max_le le_rfl ht1_le) hab le_rfl
    · exact (hPhaseB_mono t₁ b (max_le (le_of_lt ht1_gt) le_rfl) (le_of_lt hb_gt) le_rfl).trans
        (hPhaseA_mono a t₁ le_rfl (le_of_lt ht1_gt) (le_min (le_of_lt hb_gt) le_rfl))

/-- **Sharp repair of `claim:OpenFastFinish` (`main.tex:844-849`)**:
for `γ = runPlanTraj Q (openLRPlanner P)` and `t_chase = openChaseTime Q P γ`, the open makespan
satisfies `openMakespan Q γ ≤ t_chase + D(t_chase) + |L_U[t_chase] - R|`. -/
public theorem claim_OpenFastFinish_repaired {n : ℕ} (Q : Instance n) (P : LocationsPred n) :
    let γ := runPlanTraj Q (openLRPlanner P)
    let t_chase := openChaseTime Q P γ
    openMakespan Q γ ≤
      t_chase + openDelayD Q γ t_chase + |leftUnrelOpenGe Q t_chase - rightExt Q| := by
  classical
  dsimp only
  set γ := runPlanTraj Q (openLRPlanner P)
  set tc := openChaseTime Q P γ
  obtain ⟨htc0, htc_le, hD_gt⟩ := openChaseTime_bounds Q P γ
  have hne_tc : ∃ i : Fin (n + 1), tc ≤ (Q.req i).rel := by
    rcases exists_eq_lastRel Q with ⟨i, hi⟩
    exact ⟨i, by rw [hi]; exact htc_le⟩
  have hRHS : tc + openDelayD Q γ tc + |leftUnrelOpenGe Q tc - rightExt Q| =
      tc + γ.pos tc - 2 * leftOut Q γ tc + rightExt Q := by
    rw [openDelayD_eq_linear Q γ hne_tc,
      abs_of_nonpos (sub_nonpos.mpr (leftUnrelOpenGe_le_rightExt Q tc))]
    ring
  rw [hRHS]
  rcases runPlanWaypoints_induction_exact Q (openLRPlanner P)
    (Inv := fun t _ _ =>
      tc ≤ t → t + γ.pos t - 2 * leftOut Q γ t ≤ tc + γ.pos tc - 2 * leftOut Q γ tc)
    (hinit := fun hle => by rw [le_antisymm hle htc0])
    (hstep := fun t tNext x S ht ht_lt hno_mid htNext_ex hInv hpos_on hServIff htc_le_N => by
      have htN_le : tNext ≤ lastRel Q := by
        rcases htNext_ex with ⟨i, hi⟩; rw [← hi]; exact rel_le_lastRel Q i
      rcases le_or_gt tc t with htc_t | htc_gt
      · exact (openLR_psi_step_mono Q P ht ht_lt hno_mid htNext_ex hpos_on hServIff
          le_rfl (le_of_lt ht_lt) le_rfl fun s hs1 hs2 =>
            hD_gt s (htc_t.trans_lt hs1) (hs2.trans htN_le)).trans (hInv htc_t)
      · exact openLR_psi_step_mono Q P ht ht_lt hno_mid htNext_ex hpos_on hServIff
          (le_of_lt htc_gt) htc_le_N le_rfl fun s hs1 hs2 =>
            hD_gt s hs1 (hs2.trans htN_le)) with ⟨xLast, SLast, hInv, hServIff, hpos_on⟩
  have hpsi_le : lastRel Q + γ.pos (lastRel Q) - 2 * leftOut Q γ (lastRel Q) ≤
      tc + γ.pos tc - 2 * leftOut Q γ tc := hInv htc_le
  set tL := lastRel Q
  set S' := updateServed Q tL SLast [(tL, xLast)]
  set O := relUnservIdx Q tL S'
  set U := unrelIdx Q tL
  have hU_empty : U = ∅ := by
    ext i; simp only [U, mem_unrelIdx, Finset.notMem_empty, iff_false, not_lt]
    exact rel_le_lastRel Q i
  have hpos_tL : γ.pos tL = xLast := by
    have hp := hpos_on tL le_rfl
    cases hys : (openLRPlanner P).targets tL xLast O U (fun i => (Q.req i).pos) with
    | nil => simpa [hys, execTargetsPos_nil] using hp
    | cons y ys =>
      rw [hys, execTargetsPos_seg1 le_rfl (by linarith [abs_nonneg (y - xLast)])] at hp
      split_ifs at hp <;> linarith
  by_cases hO_ne : O.Nonempty
  · set Opos := O.image (fun i => (Q.req i).pos)
    have hOpos : Opos.Nonempty := hO_ne.image _
    set mL := Opos.inf' hOpos id
    set mR := Opos.sup' hOpos id
    have hmLR : mL ≤ mR := by
      rcases hOpos with ⟨y, hy⟩; exact (Finset.inf'_le id hy).trans (Finset.le_sup' id hy)
    have hmR_le : mR ≤ rightExt Q := by
      refine Finset.sup'_le hOpos id fun y hy => ?_
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact le_rightExt Q i
    have hys : (openLRPlanner P).targets tL xLast O U (fun i => (Q.req i).pos) =
        if xLast < (mL + mR) / 2 then [mL, mR] else [mR, mL] := by
      rw [hU_empty, openLRPlanner_targets_of_empty]
      simp only [hO_ne, ↓reduceDIte]; rfl
    set T := tL + min |mL - xLast| |mR - xLast| + (mR - mL)
    have hmin_nonneg : 0 ≤ min |mL - xLast| |mR - xLast| :=
      le_min (abs_nonneg _) (abs_nonneg _)
    have hT_valid : IsOpenValid Q γ T := by
      refine ⟨by linarith [lastRel_nonneg Q], fun i => ?_⟩
      by_cases hiS : i ∈ S'
      · exact ((hServIff i).mpr hiS).mono (by linarith)
      · have hiO : i ∈ O := (mem_relUnservIdx Q tL S' i).mpr ⟨rel_le_lastRel Q i, hiS⟩
        have hgeL : mL ≤ (Q.req i).pos := Finset.inf'_le id (Finset.mem_image_of_mem _ hiO)
        have hleR : (Q.req i).pos ≤ mR :=
          Finset.le_sup' id (Finset.mem_image_of_mem (fun j => (Q.req j).pos) hiO)
        split_ifs at hys with hside
        · have hdist_le : |mL - xLast| ≤ |mR - xLast| := by
            rcases le_total xLast mL with h1 | h1
            · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonneg (by linarith)]; linarith
          set t1 := tL + |mL - xLast|
          have hT_eq : T = t1 + |mR - mL| := by
            simp only [T, t1, min_eq_left hdist_le, abs_of_nonneg (sub_nonneg.mpr hmLR)]
          have ht1_ge : tL ≤ t1 := by linarith [abs_nonneg (mL - xLast)]
          have ht1_le_T : t1 ≤ T := by rw [hT_eq]; linarith [abs_nonneg (mR - mL)]
          have hpos_t1 : γ.pos t1 = mL := by
            rw [hpos_on t1 ht1_ge, hys, execTargetsPos_seg1 ht1_ge le_rfl]
            split_ifs with hx
            · rw [show t1 - tL = |mL - xLast| by ring, abs_of_nonneg (sub_nonneg.mpr hx)]; ring
            · push Not at hx
              rw [show t1 - tL = |mL - xLast| by ring, abs_of_neg (sub_neg.mpr hx)]; ring
          have hpos_T : γ.pos T = mR := by
            rw [hpos_on T (ht1_ge.trans ht1_le_T), hys,
              execTargetsPos_two_seg3 (by rw [← hT_eq])]
          rcases γ.exists_pos_between ((lastRel_nonneg Q).trans ht1_ge) ht1_le_T
              (by rw [hpos_t1, hpos_T]
                  exact ⟨(min_le_left _ _).trans hgeL, hleR.trans (le_max_right _ _)⟩) with
            ⟨r, ⟨hr1, hr2⟩, hr3⟩
          exact ⟨r, (rel_le_lastRel Q i).trans (ht1_ge.trans hr1), hr2, hr3⟩
        · push Not at hside
          have hdist_le : |mR - xLast| ≤ |mL - xLast| := by
            rcases le_total mR xLast with h1 | h1
            · rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (by linarith)]; linarith
          set t1 := tL + |mR - xLast|
          have hT_eq : T = t1 + |mL - mR| := by
            simp only [T, t1, min_eq_right hdist_le,
              abs_of_nonpos (sub_nonpos.mpr hmLR)]; ring
          have ht1_ge : tL ≤ t1 := by linarith [abs_nonneg (mR - xLast)]
          have ht1_le_T : t1 ≤ T := by rw [hT_eq]; linarith [abs_nonneg (mL - mR)]
          have hpos_t1 : γ.pos t1 = mR := by
            rw [hpos_on t1 ht1_ge, hys, execTargetsPos_seg1 ht1_ge le_rfl]
            split_ifs with hx
            · rw [show t1 - tL = |mR - xLast| by ring, abs_of_nonneg (sub_nonneg.mpr hx)]; ring
            · push Not at hx
              rw [show t1 - tL = |mR - xLast| by ring, abs_of_neg (sub_neg.mpr hx)]; ring
          have hpos_T : γ.pos T = mL := by
            rw [hpos_on T (ht1_ge.trans ht1_le_T), hys,
              execTargetsPos_two_seg3 (by rw [← hT_eq])]
          rcases γ.exists_pos_between ((lastRel_nonneg Q).trans ht1_ge) ht1_le_T
              (by rw [hpos_t1, hpos_T]
                  exact ⟨(min_le_right _ _).trans hgeL, hleR.trans (le_max_left _ _)⟩) with
            ⟨r, ⟨hr1, hr2⟩, hr3⟩
          exact ⟨r, (rel_le_lastRel Q i).trans (ht1_ge.trans hr1), hr2, hr3⟩
    have hms_le : openMakespan Q γ ≤ T := openMakespan_le hT_valid
    obtain ⟨yL, hyL_mem, hyL_min⟩ := Finset.exists_min_image Opos id hOpos
    have hmL_eq : mL = yL :=
      le_antisymm (Finset.inf'_le id hyL_mem) (Finset.le_inf' hOpos id fun y hy => hyL_min y hy)
    rcases Finset.mem_image.mp hyL_mem with ⟨iL, hiL_O, rfl⟩
    have hiL_ns : ¬ (Q.req iL).ServedBy γ tL := fun hs =>
      ((mem_relUnservIdx Q tL S' iL).mp hiL_O).2 ((hServIff iL).mp hs)
    have hLO_le_mL : leftOut Q γ tL ≤ mL := by
      rw [hmL_eq]; exact leftOut_le_of_not_served Q γ tL hiL_ns
    have hLO_le_x : leftOut Q γ tL ≤ xLast := by rw [← hpos_tL]; exact leftOut_le_pos Q γ tL
    rcases le_total xLast mL with h1 | h1
    · have hmin : min |mL - xLast| |mR - xLast| ≤ mL - xLast :=
        (min_le_left _ _).trans_eq (abs_of_nonneg (sub_nonneg.mpr h1))
      linarith
    · have hmin : min |mL - xLast| |mR - xLast| ≤ xLast - mL := by
        refine (min_le_left _ _).trans_eq ?_
        rw [abs_of_nonpos (sub_nonpos.mpr h1)]; ring
      linarith
  · have hvalid : IsOpenValid Q γ tL := by
      refine ⟨lastRel_nonneg Q, fun i => (hServIff i).mpr ?_⟩
      by_contra hni
      exact hO_ne ⟨i, (mem_relUnservIdx Q tL S' i).mpr ⟨rel_le_lastRel Q i, hni⟩⟩
    have hms_le : openMakespan Q γ ≤ tL := openMakespan_le hvalid
    rcases exists_eq_lastRel Q with ⟨iL, hiL⟩
    rcases hvalid.2 iL with ⟨s, hs1, hs2, hs3⟩
    have hst : s = tL := le_antisymm hs2 (by change lastRel Q ≤ s; rw [← hiL]; exact hs1)
    rw [hst] at hs3
    have hpos_le_R : γ.pos tL ≤ rightExt Q := by rw [hs3]; exact le_rightExt Q iL
    have hLO_le : leftOut Q γ tL ≤ γ.pos tL := leftOut_le_pos Q γ tL
    linarith

/-! ### Concrete counterexample to literal `claim:OpenFastFinish` (`main.tex:844-849`) -/

/-- Counterexample instance for literal `claim:OpenFastFinish`:
`q₀ = (0, 0)`, `q₁ = (1, 10)`, `q₂ = (5, 0)`. -/
@[expose] public def fastFinishExInst : Instance 2 where
  req
    | 0 => Request.origin
    | 1 => ⟨1, 10, by norm_num⟩
    | 2 => ⟨5, 0, by norm_num⟩
  req_zero := rfl

public theorem fastFinishExInst_req_zero : fastFinishExInst.req 0 = Request.origin := rfl
public theorem fastFinishExInst_req_one_pos : (fastFinishExInst.req 1).pos = 1 := rfl
public theorem fastFinishExInst_req_one_rel : (fastFinishExInst.req 1).rel = 10 := rfl
public theorem fastFinishExInst_req_two_pos : (fastFinishExInst.req 2).pos = 5 := rfl
public theorem fastFinishExInst_req_two_rel : (fastFinishExInst.req 2).rel = 0 := rfl

/-- Location predictions for `fastFinishExInst`: `p₀ = 0, p₁ = 5, p₂ = 5` (`M = 4`). -/
@[expose] public def fastFinishExPred : LocationsPred 2 where
  pred
    | 0 => 0
    | 1 => 5
    | 2 => 5
  pred_zero := rfl

public theorem fastFinishExPred_pred_one : fastFinishExPred.pred 1 = 5 := rfl

private theorem fastFinishEx_maxPredErr :
    maxPredErr fastFinishExInst fastFinishExPred = 4 := by
  refine le_antisymm ?_ ?_
  · refine maxPredErr_le_of_forall _ _ fun i => ?_
    fin_cases i <;> norm_num [fastFinishExInst, fastFinishExPred]
  · have := abs_sub_pred_le_maxPredErr fastFinishExInst fastFinishExPred 1
    norm_num [fastFinishExInst, fastFinishExPred] at this
    exact this

private theorem fastFinishEx_nearFirst_eq :
    NEARFIRST.traj fastFinishExInst fastFinishExPred =
      runPlanTraj fastFinishExInst (openLRPlanner fastFinishExPred) := by
  have hL : predLeftExt fastFinishExPred = 0 := by
    refine le_antisymm (predLeftExt_nonpos _) ?_
    refine le_predLeftExt_of_forall _ fun i => ?_
    fin_cases i <;> norm_num [fastFinishExPred]
  have hR : predRightExt fastFinishExPred = 5 := by
    refine le_antisymm ?_ (le_predRightExt fastFinishExPred 1)
    refine predRightExt_le_of_forall _ fun i => ?_
    fin_cases i <;> norm_num [fastFinishExPred]
  rw [NEARFIRST_traj_eq, hL, hR]
  have hlt : |(0 : ℝ)| < |(5 : ℝ)| := by norm_num
  simp only [hlt, ↓reduceIte]

private theorem fastFinishEx_traj_vals :
    let γ := NEARFIRST.traj fastFinishExInst fastFinishExPred
    γ.pos 5 = 5 ∧ γ.pos 10 = 5 ∧
    (∀ u : ℝ, 10 ≤ u → u ≤ 14 → γ.pos u = 15 - u) ∧
    (∀ u : ℝ, 14 ≤ u → γ.pos u = 1) := by
  classical
  rw [fastFinishEx_nearFirst_eq]
  set Q := fastFinishExInst
  set P := fastFinishExPred
  set γ := runPlanTraj Q (openLRPlanner P)
  set Goal1 : Prop := γ.pos 5 = 5 ∧ γ.pos 10 = 5
  rcases runPlanWaypoints_induction_exact Q (openLRPlanner P)
    (Inv := fun t x S =>
      (t = 0 ∧ x = 0) ∨
      (t = 10 ∧ x = 5 ∧ Goal1 ∧ (∀ i : Fin 3, i ∈ updateServed Q 10 S [(10, 5)] ↔ i ≠ 1)))
    (hinit := Or.inl ⟨rfl, rfl⟩)
    (hstep := fun t tNext x S ht ht_lt hno_mid htNext_ex hInv hpos_on hServIff => by
      rcases hInv with ⟨rfl, rfl⟩ | ⟨rfl, _, _, _⟩
      · have htN : tNext = 10 := by
          rcases htNext_ex with ⟨i, hi⟩
          fin_cases i
          · simp [Q, fastFinishExInst] at hi; linarith
          · simp [Q, fastFinishExInst] at hi; linarith
          · simp [Q, fastFinishExInst] at hi; linarith
        subst htN
        set S' := updateServed Q 0 S [(0, 0)]
        set O := relUnservIdx Q 0 S'
        set U := unrelIdx Q 0
        have h0_serv : (0 : Fin 3) ∈ S' := by
          rw [← hServIff 0]
          exact ⟨0, by simp [Q, fastFinishExInst], le_rfl, γ.pos_zero⟩
        have h2_nserv : (2 : Fin 3) ∉ S' := by
          rw [← hServIff 2]
          rintro ⟨s, hs1, hs2, hs3⟩
          have hs0 : s = 0 := le_antisymm hs2
            (by norm_num [Q, fastFinishExInst] at hs1; linarith)
          subst hs0; rw [γ.pos_zero] at hs3; norm_num [Q, fastFinishExInst] at hs3
        have hO_eq : O = {2} := by
          ext i; simp only [O, mem_relUnservIdx, Finset.mem_singleton]
          fin_cases i
          · simp [h0_serv]
          · norm_num [Q, fastFinishExInst]
          · simp [Q, fastFinishExInst, h2_nserv]
        have hU_eq : U = {1} := by
          ext i; simp only [U, mem_unrelIdx, Finset.mem_singleton]
          fin_cases i <;> norm_num [Q, fastFinishExInst]
        have hU_ne : U.Nonempty := by rw [hU_eq]; simp
        have hp_eq : openMinPred P U hU_ne = 5 := by
          rw [openMinPred_eq_inf']; simp [hU_eq, P, fastFinishExPred]
        have hx1_eq : extSet false (O.image fun i => (Q.req i).pos) 5 = 5 := by
          rw [hO_eq, extSet_false_eq]; simp [Q, fastFinishExInst]
        have hys : (openLRPlanner P).targets 0 0 O U (fun i => (Q.req i).pos) = [5, 5] := by
          rw [openLRPlanner_targets_of_nonempty P 0 0 O U _ hU_ne, hp_eq, hx1_eq]
        have hpos5 : γ.pos 5 = 5 := by
          have hp := hpos_on 5 (by norm_num) (by norm_num)
          rw [hys, execTargetsPos_seg1 (by norm_num) (by norm_num)] at hp
          norm_num at hp; exact hp
        have hpos10 : γ.pos 10 = 5 := by
          have hp := hpos_on 10 (by norm_num) le_rfl
          rw [hys, execTargetsPos_two_seg3 (by norm_num)] at hp
          exact hp
        have hseg_eq : execTargetsClipped 0 0 10 [5, 5] = [(5, 5), (5, 5), (10, 5)] := by
          simp [execTargetsClipped_cons, execTargetsClipped_nil]; norm_num
        have hxNext : ((execTargetsClipped 0 0 10
            ((openLRPlanner P).targets 0 0 O U (fun i => (Q.req i).pos))).getLast
            (execTargetsClipped_nonempty _ _ _ _)).2 = 5 := by
          simp [hys, hseg_eq]
        have h1_nserv : (1 : Fin 3) ∉ S' := by
          rw [← hServIff 1]
          rintro ⟨s, hs1, hs2, _⟩; norm_num [Q, fastFinishExInst] at hs1; linarith
        right
        refine ⟨rfl, hxNext, ⟨hpos5, hpos10⟩, fun i => ?_⟩
        rw [hys, hseg_eq]
        simp only [mem_updateServed, hitsSegList_cons, hitsSegList_singleton]
        fin_cases i
        · simp [Q, fastFinishExInst, h0_serv]
        · simp [Q, fastFinishExInst, h1_nserv]
        · simp [Q, fastFinishExInst]
      · rcases htNext_ex with ⟨i, hi⟩
        fin_cases i
        · simp [Q, fastFinishExInst] at hi; linarith
        · simp [Q, fastFinishExInst] at hi; linarith
        · simp [Q, fastFinishExInst] at hi; linarith) with ⟨xLast, SLast, hInv, hServIff, hpos_on⟩
  have hlast : lastRel Q = 10 := by
    refine le_antisymm ?_ (rel_le_lastRel Q 1)
    refine lastRel_le_of_forall _ fun i => ?_
    fin_cases i <;> norm_num [Q, fastFinishExInst]
  rcases hInv with ⟨h0, _⟩ | ⟨_, rfl, ⟨hpos5, hpos10⟩, hS10⟩
  · linarith
  · rw [hlast] at hpos_on hServIff
    set S' := updateServed Q 10 SLast [(10, 5)]
    set O := relUnservIdx Q 10 S'
    set U := unrelIdx Q 10
    have hO_eq : O = {1} := by
      ext i; simp only [O, mem_relUnservIdx, Finset.mem_singleton]
      fin_cases i
      · simp [(hS10 0).mpr (by decide)]
      · simp [Q, fastFinishExInst, hS10 1]
      · simp [(hS10 2).mpr (by decide)]
    have hU_empty : U = ∅ := by
      ext i; simp only [U, mem_unrelIdx, Finset.notMem_empty, iff_false, not_lt]
      fin_cases i <;> norm_num [Q, fastFinishExInst]
    have hys : (openLRPlanner P).targets 10 5 O U (fun i => (Q.req i).pos) = [1, 1] := by
      rw [hU_empty, openLRPlanner_targets_of_empty]
      simp [hO_eq, Q, fastFinishExInst]
    refine ⟨hpos5, hpos10, fun u hu1 hu2 => ?_, fun u hu => ?_⟩
    · have hp := hpos_on u hu1
      rw [hys, execTargetsPos_seg1 hu1 (by norm_num; linarith)] at hp
      norm_num at hp; linarith
    · have hp := hpos_on u (by linarith)
      rw [hys, execTargetsPos_two_seg3 (by norm_num; linarith)] at hp
      exact hp

/-- **Counterexample to literal `claim:OpenFastFinish` (`main.tex:844-849`)**:
on `fastFinishExInst` with predictions `fastFinishExPred` (`M = 4`), `γ = NEARFIRST.traj Q P` has
`t_chase = 10`, `D(10) = 4`, `t' = t_chase + D(t_chase) = 14`, `γ.pos t' = 1 = L_U[t_chase]`,
and `openMakespan Q γ = 14`, whereas `t' + |γ.pos t' - R| = 18 ≠ 14` (because `R = 5` was already
served at `t = 5`). -/
public theorem counterexample_claim_OpenFastFinish :
    let Q := fastFinishExInst
    let P := fastFinishExPred
    let γ := NEARFIRST.traj Q P
    let tc := openChaseTime Q P γ
    let t' := tc + openDelayD Q γ tc
    tc = 10 ∧ openDelayD Q γ tc = 4 ∧ γ.pos t' = leftUnrelOpenGe Q tc ∧
    openMakespan Q γ = 14 ∧
    openMakespan Q γ ≠ t' + |γ.pos t' - rightExt Q| := by
  dsimp only
  set Q := fastFinishExInst
  set P := fastFinishExPred
  set γ := NEARFIRST.traj Q P
  obtain ⟨hpos5, hpos10, hpos_seg, hpos_tail⟩ := fastFinishEx_traj_vals
  have hM : maxPredErr Q P = 4 := fastFinishEx_maxPredErr
  have hlast : lastRel Q = 10 := by
    refine le_antisymm ?_ (rel_le_lastRel Q 1)
    refine lastRel_le_of_forall _ fun i => ?_
    fin_cases i <;> norm_num [Q, fastFinishExInst]
  have hR : rightExt Q = 5 := by
    refine le_antisymm ?_ (le_rightExt Q 2)
    refine rightExt_le_of_forall _ fun i => ?_
    fin_cases i <;> norm_num [Q, fastFinishExInst]
  have hserv0_10 : (Q.req 0).ServedBy γ 10 :=
    ⟨0, by simp [Q, fastFinishExInst], by norm_num, γ.pos_zero⟩
  have hserv2_10 : (Q.req 2).ServedBy γ 10 :=
    ⟨5, by norm_num [Q, fastFinishExInst], by norm_num, hpos5⟩
  have hnot1_10 : ¬ (Q.req 1).ServedBy γ 10 := by
    rintro ⟨s, hs1, hs2, hs3⟩
    have hs10 : s = 10 := le_antisymm hs2 (by norm_num [Q, fastFinishExInst] at hs1; linarith)
    subst hs10; rw [hpos10] at hs3; norm_num [Q, fastFinishExInst] at hs3
  have hLO10 : leftOut Q γ 10 = 1 := by
    refine le_antisymm (leftOut_le_of_not_served Q γ 10 (i := 1) hnot1_10) ?_
    refine le_leftOut Q γ (by rw [hpos10]; norm_num) fun i hi => ?_
    fin_cases i
    · exact absurd hserv0_10 hi
    · norm_num [Q, fastFinishExInst]
    · exact absurd hserv2_10 hi
  have hLU10 : leftUnrelOpenGe Q 10 = 1 := by
    refine le_antisymm
      (leftUnrelOpenGe_le_of_le_rel Q (i := 1) (by norm_num [Q, fastFinishExInst])) ?_
    rw [leftUnrelOpenGe_eq_leftUnrelGe]
    refine le_leftUnrelGe_of_forall Q (rightExt Q) 10 1 (by rw [hR]; norm_num) fun i hi => ?_
    fin_cases i
    · norm_num [Q, fastFinishExInst] at hi
    · norm_num [Q, fastFinishExInst]
    · norm_num [Q, fastFinishExInst] at hi
  have hD10 : openDelayD Q γ 10 = 4 := by
    rw [openDelayD_eq, hpos10, hLO10, hLU10]; norm_num
  have htc : openChaseTime Q P γ = 10 := by
    obtain ⟨_, hle, hgt⟩ := openChaseTime_bounds Q P γ
    rw [hlast] at hle hgt
    refine le_antisymm hle ?_
    by_contra hlt; push Not at hlt
    have := hgt 10 hlt le_rfl
    linarith
  have hpos14 : γ.pos 14 = 1 := hpos_tail 14 le_rfl
  have hms : openMakespan Q γ = 14 := by
    refine le_antisymm ?_ ?_
    · refine openMakespan_le ⟨by norm_num, fun i => ?_⟩
      fin_cases i
      · exact hserv0_10.mono (by norm_num)
      · exact ⟨14, by norm_num [Q, fastFinishExInst], le_rfl, hpos14⟩
      · exact hserv2_10.mono (by norm_num)
    · refine le_openMakespan ⟨14, by norm_num, fun i => ?_⟩ fun T hT => ?_
      · fin_cases i
        · exact hserv0_10.mono (by norm_num)
        · exact ⟨14, by norm_num [Q, fastFinishExInst], le_rfl, hpos14⟩
        · exact hserv2_10.mono (by norm_num)
      · rcases hT.2 1 with ⟨s, hs1, hs2, hs3⟩
        norm_num [Q, fastFinishExInst] at hs1 hs3
        by_contra hlt; push Not at hlt
        have hs14 : s < 14 := hs2.trans_lt hlt
        have hps := hpos_seg s hs1 (le_of_lt hs14)
        linarith
  refine ⟨htc, by rw [htc, hD10], ?_, hms, ?_⟩
  · rw [htc, hD10, hLU10]; norm_num [hpos14]
  · rw [htc, hD10, hms, hR]
    have h14 : (10 : ℝ) + 4 = 14 := by norm_num
    rw [h14, hpos14]; norm_num

end

end Papers.arxiv_2206_00655
