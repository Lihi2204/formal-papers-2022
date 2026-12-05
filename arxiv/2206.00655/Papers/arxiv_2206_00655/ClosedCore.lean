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

public import Papers.arxiv_2206_00655.PlanRunner

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed Variant Core: Phases, Reflection Symmetry, `FARFIRST`, and 3-Robustness

This module defines `IsPhase` (Definition `phase`, `main.tex:387-389`), origin-reflection
symmetry helpers, Algorithm 1 (`FARFIRST`, `alg:FarFirstSmooth`, `main.tex:362-384`), its
closed feasibility, and its unconditional `3`-robustness.

## Main definitions

* `IsPhase`: Definition `phase` (`main.tex:387-389`).
* `reflectInst`, `reflectPred`, `Trajectory.reflect`: symmetry helpers reused across closed
  and open sections.
* `extSet`, `farFirstNextPred`, `farFirstRightPlanner`, `FARFIRST`: causal formalization of
  Algorithm 1 (`alg:FarFirstSmooth`).

## Main results

* `FARFIRST_feasibleClosed`: `FARFIRST` is closed-feasible on every instance.
* `theorem_FarFirstBound_robust`: unconditional `3`-robustness of `FARFIRST`.
* `clipped_three_cases`: exact 4-way case decomposition of a clipped 3-move plan.
-/

namespace Papers.arxiv_2206_00655

public section

/-! ### Definition `phase` (`main.tex:387-389`) -/

/-- **Definition `phase`** (`main.tex:387-389`): a phase of trajectory `γ` is an interval
`[t_s, t_e]` (`0 ≤ t_s < t_e`) such that `γ.pos t_s = 0`, `γ.pos t_e = 0`, and `γ.pos t' ≠ 0`
for all `t' ∈ (t_s, t_e)`. -/
@[expose] public def IsPhase (γ : Trajectory) (t_s t_e : ℝ) : Prop :=
  0 ≤ t_s ∧ t_s < t_e ∧ γ.pos t_s = 0 ∧ γ.pos t_e = 0 ∧
    ∀ t' : ℝ, t_s < t' → t' < t_e → γ.pos t' ≠ 0

/-! ### Reflection symmetry helpers -/

/-- Reflect an instance across the origin (`pos ↦ -pos`). -/
@[expose] public def reflectInst {n : ℕ} (Q : Instance n) : Instance n where
  req i := ⟨-(Q.req i).pos, (Q.req i).rel, (Q.req i).rel_nonneg⟩
  req_zero := by ext <;> simp [Q.req_zero]

public theorem reflectInst_req {n : ℕ} (Q : Instance n) (i : Fin (n + 1)) :
    (reflectInst Q).req i = ⟨-(Q.req i).pos, (Q.req i).rel, (Q.req i).rel_nonneg⟩ := rfl

/-- Reflect `LOCATIONS` predictions across the origin (`pred ↦ -pred`). -/
@[expose] public def reflectPred {n : ℕ} (P : LocationsPred n) : LocationsPred n where
  pred i := -P.pred i
  pred_zero := by simp [P.pred_zero]

/-- Reflect a trajectory across the origin (`pos ↦ -pos`). -/
@[expose] public def Trajectory.reflect (γ : Trajectory) : Trajectory where
  pos t := -γ.pos t
  pos_zero := by simp [γ.pos_zero]
  unit_speed t₁ t₂ h₁ h₂ := by
    have h := γ.unit_speed t₁ t₂ h₁ h₂
    have heq : |-γ.pos t₁ - -γ.pos t₂| = |γ.pos t₁ - γ.pos t₂| := by
      rw [← abs_neg]; congr 1; ring
    rwa [heq]

public theorem Trajectory.reflect_pos (γ : Trajectory) (t : ℝ) :
    γ.reflect.pos t = -γ.pos t := rfl

public theorem reflect_servedBy {q : Request} {γ : Trajectory} {t : ℝ} :
    (Request.mk (-q.pos) q.rel q.rel_nonneg).ServedBy γ.reflect t ↔ q.ServedBy γ t := by
  constructor <;> rintro ⟨s, h1, h2, h3⟩
  · exact ⟨s, h1, h2, by simpa [Trajectory.reflect] using h3⟩
  · exact ⟨s, h1, h2, by simp [Trajectory.reflect, h3]⟩

public theorem reflect_isClosedValid {n : ℕ} {Q : Instance n} {γ : Trajectory} {T : ℝ} :
    IsClosedValid (reflectInst Q) γ.reflect T ↔ IsClosedValid Q γ T := by
  constructor <;> rintro ⟨⟨h0, hall⟩, hz⟩
  · refine ⟨⟨h0, fun i => ?_⟩, by simpa [Trajectory.reflect] using hz⟩
    exact reflect_servedBy.mp (hall i)
  · refine ⟨⟨h0, fun i => ?_⟩, by simp [Trajectory.reflect, hz]⟩
    exact reflect_servedBy.mpr (hall i)

public theorem reflect_isOpenValid {n : ℕ} {Q : Instance n} {γ : Trajectory} {T : ℝ} :
    IsOpenValid (reflectInst Q) γ.reflect T ↔ IsOpenValid Q γ T := by
  constructor <;> rintro ⟨h0, hall⟩
  · exact ⟨h0, fun i => reflect_servedBy.mp (hall i)⟩
  · exact ⟨h0, fun i => reflect_servedBy.mpr (hall i)⟩

public theorem closedMakespan_reflect {n : ℕ} (Q : Instance n) (γ : Trajectory) :
    closedMakespan (reflectInst Q) γ.reflect = closedMakespan Q γ := by
  rw [closedMakespan_eq_sInf, closedMakespan_eq_sInf]
  congr 1; ext T; exact reflect_isClosedValid

public theorem openMakespan_reflect {n : ℕ} (Q : Instance n) (γ : Trajectory) :
    openMakespan (reflectInst Q) γ.reflect = openMakespan Q γ := by
  rw [openMakespan_eq_sInf, openMakespan_eq_sInf]
  congr 1; ext T; exact reflect_isOpenValid

public theorem closedOpt_reflect {n : ℕ} (Q : Instance n) :
    closedOpt (reflectInst Q) = closedOpt Q := by
  rw [closedOpt_eq_sInf, closedOpt_eq_sInf]
  congr 1; ext T
  constructor <;> rintro ⟨γ, hγ⟩
  · refine ⟨γ.reflect, ?_⟩
    have h := (reflect_isClosedValid (Q := Q) (γ := γ.reflect) (T := T)).mp
    have hrr : γ.reflect.reflect = γ := by ext t; simp [Trajectory.reflect]
    rw [hrr] at h
    exact h hγ
  · exact ⟨γ.reflect, reflect_isClosedValid.mpr hγ⟩

public theorem openOpt_reflect {n : ℕ} (Q : Instance n) :
    openOpt (reflectInst Q) = openOpt Q := by
  rw [openOpt_eq_sInf, openOpt_eq_sInf]
  congr 1; ext T
  constructor <;> rintro ⟨γ, hγ⟩
  · refine ⟨γ.reflect, ?_⟩
    have h := (reflect_isOpenValid (Q := Q) (γ := γ.reflect) (T := T)).mp
    have hrr : γ.reflect.reflect = γ := by ext t; simp [Trajectory.reflect]
    rw [hrr] at h
    exact h hγ
  · exact ⟨γ.reflect, reflect_isOpenValid.mpr hγ⟩

public theorem leftExt_reflect {n : ℕ} (Q : Instance n) :
    leftExt (reflectInst Q) = -rightExt Q := by
  obtain ⟨iR, hiR⟩ := exists_eq_rightExt Q
  apply le_antisymm
  · calc leftExt (reflectInst Q) ≤ ((reflectInst Q).req iR).pos := leftExt_le _ iR
      _ = -rightExt Q := by simp [reflectInst, hiR]
  · refine le_leftExt_of_forall (reflectInst Q) fun i => ?_
    have h := le_rightExt Q i
    change -rightExt Q ≤ -(Q.req i).pos
    linarith

public theorem rightExt_reflect {n : ℕ} (Q : Instance n) :
    rightExt (reflectInst Q) = -leftExt Q := by
  obtain ⟨iL, hiL⟩ := exists_eq_leftExt Q
  apply le_antisymm
  · refine rightExt_le_of_forall (reflectInst Q) fun i => ?_
    have h := leftExt_le Q i
    change -(Q.req i).pos ≤ -leftExt Q
    linarith
  · calc -leftExt Q = ((reflectInst Q).req iL).pos := by simp [reflectInst, hiL]
      _ ≤ rightExt (reflectInst Q) := le_rightExt _ iL

public theorem span_reflect {n : ℕ} (Q : Instance n) :
    span (reflectInst Q) = span Q := by
  rw [span_eq_right_sub_left, span_eq_right_sub_left, rightExt_reflect, leftExt_reflect]
  ring

public theorem maxPredErr_reflect {n : ℕ} (Q : Instance n) (P : LocationsPred n) :
    maxPredErr (reflectInst Q) (reflectPred P) = maxPredErr Q P := by
  apply le_antisymm
  · refine maxPredErr_le_of_forall _ _ fun i => ?_
    have h := abs_sub_pred_le_maxPredErr Q P i
    have heq : |((reflectInst Q).req i).pos - (reflectPred P).pred i| =
        |(Q.req i).pos - P.pred i| := by
      change |-(Q.req i).pos - -P.pred i| = |(Q.req i).pos - P.pred i|
      rw [← abs_neg]; congr 1; ring
    rwa [heq]
  · refine maxPredErr_le_of_forall _ _ fun i => ?_
    have h := abs_sub_pred_le_maxPredErr (reflectInst Q) (reflectPred P) i
    have heq : |((reflectInst Q).req i).pos - (reflectPred P).pred i| =
        |(Q.req i).pos - P.pred i| := by
      change |-(Q.req i).pos - -P.pred i| = |(Q.req i).pos - P.pred i|
      rw [← abs_neg]; congr 1; ring
    rwa [heq] at h

public theorem eta_reflect {n : ℕ} (Q : Instance n) (P : LocationsPred n) :
    eta (reflectInst Q) (reflectPred P) = eta Q P := by
  rw [eta_eq_div, eta_eq_div, maxPredErr_reflect, span_reflect]

public theorem predLeftExt_reflect {n : ℕ} (P : LocationsPred n) :
    predLeftExt (reflectPred P) = -predRightExt P := by
  obtain ⟨iR, hiR⟩ := exists_eq_predRightExt P
  apply le_antisymm
  · calc predLeftExt (reflectPred P) ≤ (reflectPred P).pred iR := predLeftExt_le _ iR
      _ = -predRightExt P := by simp [reflectPred, hiR]
  · refine le_predLeftExt_of_forall (reflectPred P) fun i => ?_
    have h := le_predRightExt P i
    change -predRightExt P ≤ -P.pred i
    linarith

public theorem predRightExt_reflect {n : ℕ} (P : LocationsPred n) :
    predRightExt (reflectPred P) = -predLeftExt P := by
  obtain ⟨iL, hiL⟩ := exists_eq_predLeftExt P
  apply le_antisymm
  · refine predRightExt_le_of_forall (reflectPred P) fun i => ?_
    have h := predLeftExt_le P i
    change -P.pred i ≤ -predLeftExt P
    linarith
  · calc -predLeftExt P = (reflectPred P).pred iL := by simp [reflectPred, hiL]
      _ ≤ predRightExt (reflectPred P) := le_predRightExt _ iL

/-! ### `extSet` and `farFirstNextPred` -/

/-- Extreme element `ext(side, S ∪ {fallback})`: maximum when `side = true`, minimum when
`side = false`. -/
@[expose] public noncomputable def extSet (side : Bool) (S : Finset ℝ) (fallback : ℝ) : ℝ :=
  if side then (S ∪ {fallback}).sup' (by simp) id
  else (S ∪ {fallback}).inf' (by simp) id

public theorem extSet_true_eq (S : Finset ℝ) (fallback : ℝ) :
    extSet true S fallback = (S ∪ {fallback}).sup' (by simp) id := rfl

public theorem extSet_false_eq (S : Finset ℝ) (fallback : ℝ) :
    extSet false S fallback = (S ∪ {fallback}).inf' (by simp) id := rfl

public theorem le_extSet_true {S : Finset ℝ} {fb x : ℝ} (hx : x ∈ S ∨ x = fb) :
    x ≤ extSet true S fb := by
  unfold extSet
  simp only [↓reduceIte]
  refine Finset.le_sup' id ?_
  simp only [Finset.mem_union, Finset.mem_singleton]
  exact hx

public theorem extSet_true_le {S : Finset ℝ} {fb b : ℝ} (hfb : fb ≤ b)
    (hS : ∀ x ∈ S, x ≤ b) : extSet true S fb ≤ b := by
  unfold extSet
  simp only [↓reduceIte]
  refine Finset.sup'_le _ _ fun x hx => ?_
  simp only [Finset.mem_union, Finset.mem_singleton] at hx
  rcases hx with h | rfl
  · exact hS x h
  · exact hfb

public theorem extSet_false_le {S : Finset ℝ} {fb x : ℝ} (hx : x ∈ S ∨ x = fb) :
    extSet false S fb ≤ x := by
  unfold extSet
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Finset.inf'_le id ?_
  simp only [Finset.mem_union, Finset.mem_singleton]
  exact hx

public theorem le_extSet_false {S : Finset ℝ} {fb b : ℝ} (hfb : b ≤ fb)
    (hS : ∀ x ∈ S, b ≤ x) : b ≤ extSet false S fb := by
  unfold extSet
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Finset.le_inf' _ _ fun x hx => ?_
  simp only [Finset.mem_union, Finset.mem_singleton] at hx
  rcases hx with h | rfl
  · exact hS x h
  · exact hfb

public theorem exists_eq_extSet_true (S : Finset ℝ) (fb : ℝ) :
    extSet true S fb = fb ∨ ∃ x ∈ S, extSet true S fb = x := by
  obtain ⟨m, hm, hmmax⟩ := Finset.exists_max_image (S ∪ {fb}) id (by simp)
  have hm' : m ∈ S ∨ m = fb := by
    simpa [Finset.mem_union, Finset.mem_singleton, or_comm] using hm
  have heq : extSet true S fb = m :=
    le_antisymm (extSet_true_le (hmmax fb (by simp)) (fun x hx => hmmax x (by simp [hx])))
      (le_extSet_true hm')
  rw [heq]
  rcases hm' with hS | rfl
  · exact Or.inr ⟨m, hS, rfl⟩
  · exact Or.inl rfl

public theorem exists_eq_extSet_false (S : Finset ℝ) (fb : ℝ) :
    extSet false S fb = fb ∨ ∃ x ∈ S, extSet false S fb = x := by
  obtain ⟨m, hm, hmmin⟩ := Finset.exists_min_image (S ∪ {fb}) id (by simp)
  have hm' : m ∈ S ∨ m = fb := by
    simpa [Finset.mem_union, Finset.mem_singleton, or_comm] using hm
  have heq : extSet false S fb = m :=
    le_antisymm (extSet_false_le hm')
      (le_extSet_false (hmmin fb (by simp)) (fun x hx => hmmin x (by simp [hx])))
  rw [heq]
  rcases hm' with hS | rfl
  · exact Or.inr ⟨m, hS, rfl⟩
  · exact Or.inl rfl

/-- First unreleased prediction in the `FARFIRST` ordering (for `farSide = true`):
the maximum positive unreleased prediction if any exist, otherwise the minimum negative
unreleased prediction if any exist, otherwise `0`. -/
@[expose] public noncomputable def farFirstNextPred {n : ℕ} (P : LocationsPred n)
    (U : Finset (Fin (n + 1))) : ℝ := by
  classical
  let posU := U.filter (fun i => 0 < P.pred i)
  let negU := U.filter (fun i => P.pred i < 0)
  exact if hpos : posU.Nonempty then posU.sup' hpos P.pred
    else if hneg : negU.Nonempty then negU.inf' hneg P.pred
    else 0

public theorem farFirstNextPred_empty {n : ℕ} (P : LocationsPred n) :
    farFirstNextPred P ∅ = 0 := by
  classical
  simp [farFirstNextPred]

public theorem farFirstNextPred_pos_spec {n : ℕ} (P : LocationsPred n)
    (U : Finset (Fin (n + 1))) (h : 0 < farFirstNextPred P U) :
    (∃ j ∈ U, P.pred j = farFirstNextPred P U) ∧
    (∀ i ∈ U, P.pred i ≤ farFirstNextPred P U) := by
  classical
  unfold farFirstNextPred at h ⊢
  set posU := U.filter (fun i => 0 < P.pred i)
  set negU := U.filter (fun i => P.pred i < 0)
  by_cases hpos : posU.Nonempty
  · simp only [hpos, ↓reduceDIte] at h ⊢
    obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image posU P.pred hpos
    have heq : posU.sup' hpos P.pred = P.pred j :=
      le_antisymm (Finset.sup'_le hpos _ fun k hk => hjmax k hk) (Finset.le_sup' P.pred hj)
    refine ⟨⟨j, (Finset.mem_filter.mp hj).1, heq.symm⟩, fun i hi => ?_⟩
    by_cases hpi : 0 < P.pred i
    · exact Finset.le_sup' P.pred (Finset.mem_filter.mpr ⟨hi, hpi⟩)
    · linarith
  · simp only [hpos, ↓reduceDIte] at h
    by_cases hneg : negU.Nonempty
    · simp only [hneg, ↓reduceDIte] at h
      obtain ⟨j, hj⟩ := hneg
      have hle : negU.inf' ⟨j, hj⟩ P.pred ≤ P.pred j := Finset.inf'_le P.pred hj
      have hjneg : P.pred j < 0 := (Finset.mem_filter.mp hj).2
      linarith
    · simp only [hneg, ↓reduceDIte] at h
      linarith

public theorem farFirstNextPred_neg_spec {n : ℕ} (P : LocationsPred n)
    (U : Finset (Fin (n + 1))) (h : farFirstNextPred P U < 0) :
    (∀ i ∈ U, P.pred i ≤ 0) ∧
    (∃ j ∈ U, P.pred j = farFirstNextPred P U) ∧
    (∀ i ∈ U, farFirstNextPred P U ≤ P.pred i) := by
  classical
  unfold farFirstNextPred at h ⊢
  set posU := U.filter (fun i => 0 < P.pred i)
  set negU := U.filter (fun i => P.pred i < 0)
  have hnpos : ¬ posU.Nonempty := by
    intro hpos
    simp only [hpos, ↓reduceDIte] at h
    obtain ⟨j, hj⟩ := hpos
    have hge : P.pred j ≤ posU.sup' ⟨j, hj⟩ P.pred := Finset.le_sup' P.pred hj
    have hjpos : 0 < P.pred j := (Finset.mem_filter.mp hj).2
    linarith
  simp only [hnpos, ↓reduceDIte] at h ⊢
  have hall_le : ∀ i ∈ U, P.pred i ≤ 0 := by
    intro i hi
    by_contra hlt; push Not at hlt
    exact hnpos ⟨i, Finset.mem_filter.mpr ⟨hi, hlt⟩⟩
  by_cases hneg : negU.Nonempty
  · simp only [hneg, ↓reduceDIte] at h ⊢
    obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image negU P.pred hneg
    have heq : negU.inf' hneg P.pred = P.pred j :=
      le_antisymm (Finset.inf'_le P.pred hj) (Finset.le_inf' hneg _ fun k hk => hjmin k hk)
    refine ⟨hall_le, ⟨j, (Finset.mem_filter.mp hj).1, heq.symm⟩, fun i hi => ?_⟩
    by_cases hpi : P.pred i < 0
    · exact Finset.inf'_le P.pred (Finset.mem_filter.mpr ⟨hi, hpi⟩)
    · linarith
  · simp only [hneg, ↓reduceDIte] at h
    linarith

public theorem farFirstNextPred_nonpos_spec {n : ℕ} (P : LocationsPred n)
    (U : Finset (Fin (n + 1))) (h : farFirstNextPred P U ≤ 0) :
    ∀ i ∈ U, P.pred i ≤ 0 := by
  classical
  unfold farFirstNextPred at h
  set posU := U.filter (fun i => 0 < P.pred i)
  intro i hi
  by_contra hlt; push Not at hlt
  have hpos : posU.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hlt⟩⟩
  simp only [hpos, ↓reduceDIte] at h
  have hge : P.pred i ≤ posU.sup' hpos P.pred :=
    Finset.le_sup' P.pred (Finset.mem_filter.mpr ⟨hi, hlt⟩)
  linarith

public theorem farFirstNextPred_zero_spec {n : ℕ} (P : LocationsPred n)
    (U : Finset (Fin (n + 1))) (h : farFirstNextPred P U = 0) :
    ∀ i ∈ U, P.pred i = 0 := by
  classical
  have hle := farFirstNextPred_nonpos_spec P U (le_of_eq h)
  unfold farFirstNextPred at h
  set posU := U.filter (fun i => 0 < P.pred i)
  set negU := U.filter (fun i => P.pred i < 0)
  have hnpos : ¬ posU.Nonempty := by
    rintro ⟨i, hi⟩
    have := hle i (Finset.mem_filter.mp hi).1
    linarith [(Finset.mem_filter.mp hi).2]
  simp only [hnpos, ↓reduceDIte] at h
  intro i hi
  apply le_antisymm (hle i hi)
  by_contra hlt; push Not at hlt
  have hneg : negU.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hlt⟩⟩
  simp only [hneg, ↓reduceDIte] at h
  have hle' : negU.inf' hneg P.pred ≤ P.pred i :=
    Finset.inf'_le P.pred (Finset.mem_filter.mpr ⟨hi, hlt⟩)
  linarith

public theorem farFirstNextPred_mono_pos {n : ℕ} (P : LocationsPred n)
    {U₁ U₂ : Finset (Fin (n + 1))} (hsub : U₂ ⊆ U₁) (h1 : 0 ≤ farFirstNextPred P U₁) :
    farFirstNextPred P U₂ ≤ farFirstNextPred P U₁ := by
  by_cases h2 : 0 < farFirstNextPred P U₂
  · rcases (farFirstNextPred_pos_spec P U₂ h2).1 with ⟨j, hj, hjeq⟩
    have hj1 : j ∈ U₁ := hsub hj
    have h1pos : 0 < farFirstNextPred P U₁ := by
      by_contra hnp; push Not at hnp
      have := farFirstNextPred_nonpos_spec P U₁ hnp j hj1
      linarith
    rw [← hjeq]
    exact (farFirstNextPred_pos_spec P U₁ h1pos).2 j hj1
  · linarith

public theorem farFirstNextPred_mono_neg {n : ℕ} (P : LocationsPred n)
    {U₁ U₂ : Finset (Fin (n + 1))} (hsub : U₂ ⊆ U₁) (h1 : farFirstNextPred P U₁ ≤ 0) :
    farFirstNextPred P U₁ ≤ farFirstNextPred P U₂ ∧ farFirstNextPred P U₂ ≤ 0 := by
  have h2le : farFirstNextPred P U₂ ≤ 0 := by
    by_contra hgt; push Not at hgt
    rcases (farFirstNextPred_pos_spec P U₂ hgt).1 with ⟨j, hj, hjeq⟩
    have := farFirstNextPred_nonpos_spec P U₁ h1 j (hsub hj)
    linarith
  refine ⟨?_, h2le⟩
  by_cases h2neg : farFirstNextPred P U₂ < 0
  · rcases (farFirstNextPred_neg_spec P U₂ h2neg).2.1 with ⟨j, hj, hjeq⟩
    have h1neg : farFirstNextPred P U₁ < 0 := by
      by_contra hnn; push Not at hnn
      have h1z : farFirstNextPred P U₁ = 0 := le_antisymm h1 hnn
      have := farFirstNextPred_zero_spec P U₁ h1z j (hsub hj)
      linarith
    rw [← hjeq]
    exact (farFirstNextPred_neg_spec P U₁ h1neg).2.2 j (hsub hj)
  · linarith

/-! ### Algorithm 1: `FARFIRST` (`alg:FarFirstSmooth`, `main.tex:362-384`) -/

/-- `StepPlanner` for `FARFIRST` with `farSide = true` (Algorithm 1, `main.tex:362-384`). -/
@[expose] public noncomputable def farFirstRightPlanner {n : ℕ} (P : LocationsPred n) :
    StepPlanner n where
  targets := fun _ x O U reqPos => by
    classical
    let p := farFirstNextPred P U
    let posSide : Bool := if x = 0 then true else decide (0 < x)
    let pSide : Bool := if p = 0 then !posSide else decide (0 < p)
    let Opos := O.image reqPos
    let x₁ := extSet posSide Opos x
    let x₂ := extSet pSide Opos p
    exact [x₁, x₂, p]
  local_pos := fun _ x O U f₁ f₂ hloc => by
    classical
    have himg : O.image f₁ = O.image f₂ := Finset.image_congr hloc
    simp only [himg]

public theorem farFirstRightPlanner_targets {n : ℕ} (P : LocationsPred n)
    (t x : ℝ) (O U : Finset (Fin (n + 1))) (reqPos : Fin (n + 1) → ℝ) :
    (farFirstRightPlanner P).targets t x O U reqPos = by
      classical
      let p := farFirstNextPred P U
      let posSide : Bool := if x = 0 then true else decide (0 < x)
      let pSide : Bool := if p = 0 then !posSide else decide (0 < p)
      let Opos := O.image reqPos
      exact [extSet posSide Opos x, extSet pSide Opos p, p] := rfl

/-- **Algorithm 1 (`FARFIRST`)** (`alg:FarFirstSmooth`, `main.tex:362-384`) as a causal
`LocationsAlg`. -/
@[expose] public noncomputable def FARFIRST : LocationsAlg where
  traj := fun Q P =>
    if |predRightExt P| ≥ |predLeftExt P| then
      runPlanTraj Q (farFirstRightPlanner P)
    else
      (runPlanTraj (reflectInst Q) (farFirstRightPlanner (reflectPred P))).reflect
  causal := fun Q₁ Q₂ P t ht hagree => by
    split_ifs with hside
    · exact runPlanTraj_causal (farFirstRightPlanner P) Q₁ Q₂ ht hagree
    · change -(runPlanTraj (reflectInst Q₁) (farFirstRightPlanner (reflectPred P))).pos t =
        -(runPlanTraj (reflectInst Q₂) (farFirstRightPlanner (reflectPred P))).pos t
      congr 1
      refine runPlanTraj_causal (farFirstRightPlanner (reflectPred P))
        (reflectInst Q₁) (reflectInst Q₂) ht fun i hi => ?_
      have heq := hagree i hi
      simp [reflectInst, heq]

public theorem FARFIRST_traj_eq {n : ℕ} (Q : Instance n) (P : LocationsPred n) :
    FARFIRST.traj Q P =
      if |predRightExt P| ≥ |predLeftExt P| then
        runPlanTraj Q (farFirstRightPlanner P)
      else
        (runPlanTraj (reflectInst Q) (farFirstRightPlanner (reflectPred P))).reflect := rfl

/-! ### Clipped 3-move helper and final makespan characterization -/

private theorem hitsSegList_full_of_mem_interval {t x x₁ x₂ x₃ y : ℝ}
    (h : (min x x₁ ≤ y ∧ y ≤ max x x₁) ∨ (min x₁ x₂ ≤ y ∧ y ≤ max x₁ x₂) ∨
      (min x₂ x₃ ≤ y ∧ y ≤ max x₂ x₃)) :
    hitsSegList y ((t, x) :: execTargetsFull t x [x₁, x₂, x₃]) := by
  simp only [execTargetsFull_cons, execTargetsFull_nil]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))

/-- Exact 4-way case decomposition for executing a 3-target plan `[x₁, x₂, x₃]` clipped at
`tNext`. -/
public theorem clipped_three_cases {t x tNext x₁ x₂ x₃ : ℝ} (_hle : t ≤ tNext) :
    let seg := execTargetsClipped t x tNext [x₁, x₂, x₃]
    let xNext := (seg.getLast (execTargetsClipped_nonempty t x tNext [x₁, x₂, x₃])).2
    let d₁ := |x₁ - x|
    let d₂ := |x₂ - x₁|
    let d₃ := |x₃ - x₂|
    (tNext < t + d₁ ∧
      xNext = (if x ≤ x₁ then x + (tNext - t) else x - (tNext - t)) ∧
      (∀ z, min x xNext ≤ z → z ≤ max x xNext → hitsSegList z ((t, x) :: seg))) ∨
    (t + d₁ ≤ tNext ∧ tNext < t + d₁ + d₂ ∧
      xNext = (if x₁ ≤ x₂ then x₁ + (tNext - (t + d₁)) else x₁ - (tNext - (t + d₁))) ∧
      (∀ z, min x x₁ ≤ z → z ≤ max x x₁ → hitsSegList z ((t, x) :: seg)) ∧
      (∀ z, min x₁ xNext ≤ z → z ≤ max x₁ xNext → hitsSegList z ((t, x) :: seg))) ∨
    (t + d₁ + d₂ ≤ tNext ∧ tNext < t + d₁ + d₂ + d₃ ∧
      xNext = (if x₂ ≤ x₃ then x₂ + (tNext - (t + d₁ + d₂)) else x₂ - (tNext - (t + d₁ + d₂))) ∧
      (∀ z, min x x₁ ≤ z → z ≤ max x x₁ → hitsSegList z ((t, x) :: seg)) ∧
      (∀ z, min x₁ x₂ ≤ z → z ≤ max x₁ x₂ → hitsSegList z ((t, x) :: seg)) ∧
      (∀ z, min x₂ xNext ≤ z → z ≤ max x₂ xNext → hitsSegList z ((t, x) :: seg))) ∨
    (t + d₁ + d₂ + d₃ ≤ tNext ∧ xNext = x₃ ∧
      (∀ z, min x x₁ ≤ z → z ≤ max x x₁ → hitsSegList z ((t, x) :: seg)) ∧
      (∀ z, min x₁ x₂ ≤ z → z ≤ max x₁ x₂ → hitsSegList z ((t, x) :: seg)) ∧
      (∀ z, min x₂ x₃ ≤ z → z ≤ max x₂ x₃ → hitsSegList z ((t, x) :: seg))) := by
  by_cases h1 : t + |x₁ - x| ≤ tNext
  · by_cases h2 : t + |x₁ - x| + |x₂ - x₁| ≤ tNext
    · by_cases h3 : t + |x₁ - x| + |x₂ - x₁| + |x₃ - x₂| ≤ tNext
      · right; right; right
        have hseg : execTargetsClipped t x tNext [x₁, x₂, x₃] =
            [(t + |x₁ - x|, x₁), (t + |x₁ - x| + |x₂ - x₁|, x₂),
             (t + |x₁ - x| + |x₂ - x₁| + |x₃ - x₂|, x₃), (tNext, x₃)] := by
          simp [execTargetsClipped_cons, execTargetsClipped_nil, h1, h2, h3]
        refine ⟨h3, by simp [hseg], ?_, ?_, ?_⟩
        · intro z hz1 hz2; rw [hseg]; exact Or.inl ⟨hz1, hz2⟩
        · intro z hz1 hz2; rw [hseg]; exact Or.inr (Or.inl ⟨hz1, hz2⟩)
        · intro z hz1 hz2; rw [hseg]; exact Or.inr (Or.inr (Or.inl ⟨hz1, hz2⟩))
      · right; right; left
        have h3' : tNext < t + |x₁ - x| + |x₂ - x₁| + |x₃ - x₂| := lt_of_not_ge h3
        set x' := if x₂ ≤ x₃ then x₂ + (tNext - (t + |x₁ - x| + |x₂ - x₁|))
                  else x₂ - (tNext - (t + |x₁ - x| + |x₂ - x₁|))
        have hseg : execTargetsClipped t x tNext [x₁, x₂, x₃] =
            [(t + |x₁ - x|, x₁), (t + |x₁ - x| + |x₂ - x₁|, x₂), (tNext, x')] := by
          simp [execTargetsClipped_cons, h1, h2, h3, x']
        have hxN : ((execTargetsClipped t x tNext [x₁, x₂, x₃]).getLast
            (execTargetsClipped_nonempty t x tNext [x₁, x₂, x₃])).2 = x' := by simp [hseg]
        refine ⟨h2, h3', hxN, ?_, ?_, ?_⟩
        · intro z hz1 hz2; rw [hseg]; exact Or.inl ⟨hz1, hz2⟩
        · intro z hz1 hz2; rw [hseg]; exact Or.inr (Or.inl ⟨hz1, hz2⟩)
        · intro z hz1 hz2; rw [hxN] at hz1 hz2; rw [hseg]; exact Or.inr (Or.inr (Or.inl ⟨hz1, hz2⟩))
    · right; left
      have h2' : tNext < t + |x₁ - x| + |x₂ - x₁| := lt_of_not_ge h2
      set x' := if x₁ ≤ x₂ then x₁ + (tNext - (t + |x₁ - x|))
                else x₁ - (tNext - (t + |x₁ - x|))
      have hseg : execTargetsClipped t x tNext [x₁, x₂, x₃] =
          [(t + |x₁ - x|, x₁), (tNext, x')] := by
        simp [execTargetsClipped_cons, h1, h2, x']
      have hxN : ((execTargetsClipped t x tNext [x₁, x₂, x₃]).getLast
          (execTargetsClipped_nonempty t x tNext [x₁, x₂, x₃])).2 = x' := by simp [hseg]
      refine ⟨h1, h2', hxN, ?_, ?_⟩
      · intro z hz1 hz2; rw [hseg]; exact Or.inl ⟨hz1, hz2⟩
      · intro z hz1 hz2; rw [hxN] at hz1 hz2; rw [hseg]; exact Or.inr (Or.inl ⟨hz1, hz2⟩)
  · left
    have h1' : tNext < t + |x₁ - x| := lt_of_not_ge h1
    set x' := if x ≤ x₁ then x + (tNext - t) else x - (tNext - t)
    have hseg : execTargetsClipped t x tNext [x₁, x₂, x₃] = [(tNext, x')] := by
      simp [execTargetsClipped_cons, h1, x']
    have hxN : ((execTargetsClipped t x tNext [x₁, x₂, x₃]).getLast
        (execTargetsClipped_nonempty t x tNext [x₁, x₂, x₃])).2 = x' := by simp [hseg]
    refine ⟨h1', hxN, ?_⟩
    intro z hz1 hz2; rw [hxN] at hz1 hz2; rw [hseg]; exact Or.inl ⟨hz1, hz2⟩

/-- Image of positions of requests not in `S` (used in final closed/open makespan bounds). -/
@[expose] public noncomputable def unservPosOf {n : ℕ} (Q : Instance n)
    (S : Finset (Fin (n + 1))) : Finset ℝ := by
  classical
  exact (Finset.univ.filter (fun i => i ∉ S)).image (fun i => (Q.req i).pos)

public theorem mem_unservPosOf {n : ℕ} (Q : Instance n) (S : Finset (Fin (n + 1))) (y : ℝ) :
    y ∈ unservPosOf Q S ↔ ∃ i : Fin (n + 1), i ∉ S ∧ (Q.req i).pos = y := by
  classical
  unfold unservPosOf
  simp

public theorem farFirstRight_final_makespan {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    (Inv : ℝ → ℝ → Finset (Fin (n + 1)) → Prop)
    (hinit : Inv 0 0 ∅)
    (hstep : ∀ (t tNext x : ℝ) (S : Finset (Fin (n + 1))),
      0 ≤ t → t < tNext →
      (∀ i : Fin (n + 1), t < (Q.req i).rel → tNext ≤ (Q.req i).rel) →
      (∃ i : Fin (n + 1), (Q.req i).rel = tNext) →
      Inv t x S →
      let S' := updateServed Q t S [(t, x)]
      let O := relUnservIdx Q t S'
      let U := unrelIdx Q t
      let ys := (farFirstRightPlanner P).targets t x O U (fun i => (Q.req i).pos)
      let seg := execTargetsClipped t x tNext ys
      let xNext := (seg.getLast (execTargetsClipped_nonempty t x tNext ys)).2
      let SNext := updateServed Q t S' ((t, x) :: seg)
      Inv tNext xNext SNext) :
    ∃ (xLast : ℝ) (SLast : Finset (Fin (n + 1))),
      Inv (lastRel Q) xLast SLast ∧
      (runPlanTraj Q (farFirstRightPlanner P)).pos (lastRel Q) = xLast ∧
      (let S' := updateServed Q (lastRel Q) SLast [(lastRel Q, xLast)]
       let Opos := unservPosOf Q S'
       let posSide : Bool := if xLast = 0 then true else decide (0 < xLast)
       let x₁ := extSet posSide Opos xLast
       let x₂ := extSet (!posSide) Opos 0
       let T := lastRel Q + |x₁ - xLast| + |x₂ - x₁| + |0 - x₂|
       IsClosedValid Q (runPlanTraj Q (farFirstRightPlanner P)) T) := by
  classical
  rcases runPlanWaypoints_induction Q (farFirstRightPlanner P) Inv hinit hstep with
    ⟨xLast, SLast, pref, hInv, _, hW, hS'_serv, hhit_serv⟩
  set tL := lastRel Q
  set S' := updateServed Q tL SLast [(tL, xLast)]
  have hU_empty : unrelIdx Q tL = ∅ := by
    ext i
    rw [mem_unrelIdx]
    simp only [Finset.notMem_empty, iff_false, not_lt]
    exact rel_le_lastRel Q i
  have hO_eq : relUnservIdx Q tL S' = Finset.univ.filter (fun i : Fin (n + 1) => i ∉ S') := by
    ext i
    rw [mem_relUnservIdx]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro _; exact rel_le_lastRel Q i
  set Opos := unservPosOf Q S'
  set posSide : Bool := if xLast = 0 then true else decide (0 < xLast)
  set x₁ := extSet posSide Opos xLast
  set x₂ := extSet (!posSide) Opos 0
  have hys_eq : (farFirstRightPlanner P).targets tL xLast
      (relUnservIdx Q tL S') (unrelIdx Q tL) (fun i => (Q.req i).pos) =
      [x₁, x₂, 0] := by
    dsimp only [farFirstRightPlanner]
    rw [hU_empty, farFirstNextPred_empty, hO_eq]
    simp only [↓reduceIte]
    rfl
  rw [hys_eq] at hW hhit_serv
  have hpos_tL : (runPlanTraj Q (farFirstRightPlanner P)).pos tL = xLast := by
    have hmem : (tL, xLast) ∈ (runPlanWaypoints Q (farFirstRightPlanner P)).pts := by
      rw [hW]; simp
    exact runPlanTraj_pos_of_mem Q (farFirstRightPlanner P) hmem
  have hlen : targetsLength xLast [x₁, x₂, 0] = |x₁ - xLast| + |x₂ - x₁| + |0 - x₂| := by
    simp [targetsLength_cons, targetsLength_nil]; ring
  set T := tL + |x₁ - xLast| + |x₂ - x₁| + |0 - x₂|
  have hT_eq : tL + targetsLength xLast [x₁, x₂, 0] = T := by rw [hlen]; ring
  have hT_nonneg : 0 ≤ T := by
    have := lastRel_nonneg Q
    linarith [abs_nonneg (x₁ - xLast), abs_nonneg (x₂ - x₁), abs_nonneg (0 - x₂)]
  have hpos_T : (runPlanTraj Q (farFirstRightPlanner P)).pos T = 0 := by
    have hmem : (T, (0 : ℝ)) ∈ (runPlanWaypoints Q (farFirstRightPlanner P)).pts := by
      rw [hW]
      apply List.mem_append_right
      simp only [execTargetsFull_cons, execTargetsFull_nil, List.mem_cons]
      right; right; right; left
      exact Prod.ext (by ring) rfl
    exact runPlanTraj_pos_of_mem Q (farFirstRightPlanner P) hmem
  refine ⟨xLast, SLast, hInv, hpos_tL, ⟨⟨hT_nonneg, fun i => ?_⟩, hpos_T⟩⟩
  by_cases hi : i ∈ S'
  · exact (hS'_serv i hi).mono (by
      linarith [abs_nonneg (x₁ - xLast), abs_nonneg (x₂ - x₁), abs_nonneg (0 - x₂)])
  · change (Q.req i).ServedBy (runPlanTraj Q (farFirstRightPlanner P)) T
    rw [← hT_eq]
    apply hhit_serv i
    apply hitsSegList_full_of_mem_interval
    right; left
    have hmemO : (Q.req i).pos ∈ Opos := (mem_unservPosOf Q S' _).mpr ⟨i, hi, rfl⟩
    cases hside : posSide with
    | true =>
      have hx2_le : x₂ ≤ (Q.req i).pos := by
        simp only [x₂, hside, Bool.not_true]
        exact extSet_false_le (Or.inl hmemO)
      have hle_x1 : (Q.req i).pos ≤ x₁ := by
        simp only [x₁, hside]
        exact le_extSet_true (Or.inl hmemO)
      have hx21 : x₂ ≤ x₁ := hx2_le.trans hle_x1
      rw [min_eq_right hx21, max_eq_left hx21]
      exact ⟨hx2_le, hle_x1⟩
    | false =>
      have hx1_le : x₁ ≤ (Q.req i).pos := by
        simp only [x₁, hside]
        exact extSet_false_le (Or.inl hmemO)
      have hle_x2 : (Q.req i).pos ≤ x₂ := by
        simp only [x₂, hside, Bool.not_false]
        exact le_extSet_true (Or.inl hmemO)
      have hx12 : x₁ ≤ x₂ := hx1_le.trans hle_x2
      rw [min_eq_left hx12, max_eq_right hx12]
      exact ⟨hx1_le, hle_x2⟩

private theorem farFirstRight_robust {n : ℕ} (Q : Instance n) (P : LocationsPred n) :
    IsClosedFeasible Q (runPlanTraj Q (farFirstRightPlanner P)) ∧
    closedMakespan Q (runPlanTraj Q (farFirstRightPlanner P)) ≤ 3 * closedOpt Q := by
  classical
  rcases farFirstRight_final_makespan Q P (fun _ _ _ => True) trivial
      (fun _ _ _ _ _ _ _ _ _ => trivial) with
    ⟨xLast, SLast, _, hpos_tL, hvalid⟩
  refine ⟨⟨_, hvalid⟩, (closedMakespan_le hvalid).trans ?_⟩
  set tL := lastRel Q
  set S' := updateServed Q tL SLast [(tL, xLast)]
  set Opos := unservPosOf Q S'
  set posSide : Bool := if xLast = 0 then true else decide (0 < xLast)
  set x₁ := extSet posSide Opos xLast
  set x₂ := extSet (!posSide) Opos 0
  have hO_bounds : ∀ y ∈ Opos, leftExt Q ≤ y ∧ y ≤ rightExt Q := by
    intro y hy
    rcases (mem_unservPosOf Q S' y).mp hy with ⟨i, _, rfl⟩
    exact ⟨leftExt_le Q i, le_rightExt Q i⟩
  have hL0 : leftExt Q ≤ 0 := leftExt_nonpos Q
  have hR0 : 0 ≤ rightExt Q := rightExt_nonneg Q
  have htL_opt : tL ≤ closedOpt Q := lastRel_le_closedOpt Q
  have hspan_opt : 2 * (rightExt Q - leftExt Q) ≤ closedOpt Q := by
    have := two_mul_span_le_closedOpt Q
    rwa [span_eq_right_sub_left] at this
  have hx_abs : |xLast| ≤ tL := by
    rw [← hpos_tL]
    exact (runPlanTraj Q (farFirstRightPlanner P)).abs_pos_le (lastRel_nonneg Q)
  by_cases hx_nn : 0 ≤ xLast
  · have hps : posSide = true := by
      unfold posSide
      rcases eq_or_lt_of_le hx_nn with rfl | hpos
      · simp
      · simp [ne_of_gt hpos, hpos]
    have hx1_ge : xLast ≤ x₁ := by
      simp only [x₁, hps]; exact le_extSet_true (Or.inr rfl)
    have hx2_le0 : x₂ ≤ 0 := by
      simp only [x₂, hps, Bool.not_true]; exact extSet_false_le (Or.inr rfl)
    have hx2_geL : leftExt Q ≤ x₂ := by
      simp only [x₂, hps, Bool.not_true]
      exact le_extSet_false hL0 (fun y hy => (hO_bounds y hy).1)
    have hcalc : tL + |x₁ - xLast| + |x₂ - x₁| + |0 - x₂| = tL - xLast + 2 * x₁ - 2 * x₂ := by
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      ring
    rw [hcalc]
    by_cases hxR : xLast ≤ rightExt Q
    · have hx1_leR : x₁ ≤ rightExt Q := by
        simp only [x₁, hps]
        exact extSet_true_le hxR (fun y hy => (hO_bounds y hy).2)
      linarith
    · push Not at hxR
      have hx1_eq : x₁ = xLast := by
        apply le_antisymm _ hx1_ge
        simp only [x₁, hps]
        exact extSet_true_le le_rfl (fun y hy => le_of_lt ((hO_bounds y hy).2.trans_lt hxR))
      rw [hx1_eq, abs_of_nonneg hx_nn] at *
      linarith
  · push Not at hx_nn
    have hps : posSide = false := by
      unfold posSide
      simp [ne_of_lt hx_nn, not_lt.mpr (le_of_lt hx_nn)]
    have hx1_le : x₁ ≤ xLast := by
      simp only [x₁, hps]; exact extSet_false_le (Or.inr rfl)
    have hx2_ge0 : 0 ≤ x₂ := by
      simp only [x₂, hps, Bool.not_false]; exact le_extSet_true (Or.inr rfl)
    have hx2_leR : x₂ ≤ rightExt Q := by
      simp only [x₂, hps, Bool.not_false]
      exact extSet_true_le hR0 (fun y hy => (hO_bounds y hy).2)
    have hcalc : tL + |x₁ - xLast| + |x₂ - x₁| + |0 - x₂| = tL + xLast - 2 * x₁ + 2 * x₂ := by
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      ring
    rw [hcalc]
    by_cases hxL : leftExt Q ≤ xLast
    · have hx1_geL : leftExt Q ≤ x₁ := by
        simp only [x₁, hps]
        exact le_extSet_false hxL (fun y hy => (hO_bounds y hy).1)
      linarith
    · push Not at hxL
      have hx1_eq : x₁ = xLast := by
        apply le_antisymm hx1_le
        simp only [x₁, hps]
        exact le_extSet_false le_rfl (fun y hy => le_of_lt (hxL.trans_le (hO_bounds y hy).1))
      rw [hx1_eq, abs_of_neg hx_nn] at *
      linarith

/-- `FARFIRST` is closed-feasible on every instance. -/
public theorem FARFIRST_feasibleClosed : FARFIRST.FeasibleClosed := by
  intro n Q P
  dsimp only [FARFIRST]
  split_ifs
  · exact (farFirstRight_robust Q P).1
  · rcases (farFirstRight_robust (reflectInst Q) (reflectPred P)).1 with ⟨T, hT⟩
    refine ⟨T, ?_⟩
    have h := (reflect_isClosedValid (Q := Q) (T := T)
      (γ := (runPlanTraj (reflectInst Q) (farFirstRightPlanner (reflectPred P))).reflect)).mp
    have hrr :
        (runPlanTraj (reflectInst Q) (farFirstRightPlanner (reflectPred P))).reflect.reflect =
        runPlanTraj (reflectInst Q) (farFirstRightPlanner (reflectPred P)) := by
      ext t; simp [Trajectory.reflect]
    rw [hrr] at h
    exact h hT

/-- Unconditional `3`-robustness of `FARFIRST` (holds even when `span Q = 0`). -/
public theorem theorem_FarFirstBound_robust {n : ℕ} (Q : Instance n) (P : LocationsPred n) :
    closedMakespan Q (FARFIRST.traj Q P) ≤ 3 * closedOpt Q := by
  dsimp only [FARFIRST]
  split_ifs
  · exact (farFirstRight_robust Q P).2
  · have h := (farFirstRight_robust (reflectInst Q) (reflectPred P)).2
    have hrr :
        (runPlanTraj (reflectInst Q) (farFirstRightPlanner (reflectPred P))).reflect.reflect =
        runPlanTraj (reflectInst Q) (farFirstRightPlanner (reflectPred P)) := by
      ext t; simp [Trajectory.reflect]
    rw [← closedOpt_reflect Q, ← closedMakespan_reflect Q, hrr]
    exact h

end

end Papers.arxiv_2206_00655
