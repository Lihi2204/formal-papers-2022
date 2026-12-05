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

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2206_00655.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Piecewise-Linear Trajectories and Offline Optimum Characterization

This module develops two foundational tools shared across the closed, open, and known-`n`
formalizations of `arXiv:2206.00655`:

1. `Waypoints`: a finite-waypoint piecewise-linear unit-speed trajectory builder with exact
   evaluation at waypoints and intermediate-value serving on segments.
2. Finite-permutation characterization of `openOpt` and `closedOpt`, establishing attainment
   of both offline optima, non-emptiness of `IsOptFinalReq`, and the standard lower bounds on
   `|OPT|`.

## Main definitions

* `Waypoints`, `Waypoints.toTrajectory`: piecewise-linear 1-Lipschitz trajectory construction.
* `permOpenTime`, `permClosedTime`: greedy schedule times along a request permutation `σ`.

## Main results

* `Waypoints.pos_of_mem`, `Waypoints.pos_of_last_le`, `Trajectory.exists_pos_between`: exact
  trajectory properties of waypoint plans and intermediate-value serving.
* `exists_openOpt_traj`, `exists_closedOpt_traj`, `exists_optFinalReq`,
  `exists_optFinalReq_eq_finalErr`: attainment of `openOpt`, `closedOpt`, and `finalErr`.
* `two_mul_span_le_closedOpt`, `min_sweep_le_openOpt`, `span_le_openOpt`,
  `openOpt_final_decomp`, `rel_add_dist_le_openOpt`: structural offline lower bounds.
-/

namespace Papers.arxiv_2206_00655

public section

/-! ### Piecewise-linear unit-speed trajectory builder -/

/-- A finite sequence of `(time, position)` waypoints defining a 1-Lipschitz piecewise-linear
trajectory starting at `(0, 0)` and staying constant after the last waypoint. -/
public structure Waypoints where
  /-- List of `(time, position)` pairs. -/
  pts : List (ℝ × ℝ)
  /-- Non-empty list. -/
  nonempty : pts ≠ []
  /-- Starts at `(0, 0)`. -/
  head_zero : pts.head nonempty = (0, 0)
  /-- Each consecutive step satisfies `t₁ ≤ t₂` and `|x₂ - x₁| ≤ t₂ - t₁`. -/
  chain : pts.IsChain (fun a b => a.1 ≤ b.1 ∧ |b.2 - a.2| ≤ b.1 - a.1)

/-- Linear interpolation between `(t₁, x₁)` and `(t₂, x₂)` at time `t`. -/
@[expose] public noncomputable def linInterp (t₁ x₁ t₂ x₂ t : ℝ) : ℝ :=
  if t₁ = t₂ then x₂ else x₁ + (x₂ - x₁) * ((t - t₁) / (t₂ - t₁))

public theorem linInterp_of_eq {t₁ x₁ t₂ x₂ t : ℝ} (h : t₁ = t₂) :
    linInterp t₁ x₁ t₂ x₂ t = x₂ := by
  unfold linInterp; simp [h]

public theorem linInterp_of_ne {t₁ x₁ t₂ x₂ t : ℝ} (h : t₁ ≠ t₂) :
    linInterp t₁ x₁ t₂ x₂ t = x₁ + (x₂ - x₁) * ((t - t₁) / (t₂ - t₁)) := by
  unfold linInterp; simp [h]

public theorem linInterp_eq_ite (t₁ x₁ t₂ x₂ t : ℝ) :
    linInterp t₁ x₁ t₂ x₂ t = if t₁ = t₂ then x₂ else x₁ + (x₂ - x₁) * ((t - t₁) / (t₂ - t₁)) :=
  rfl

public theorem linInterp_self (t₁ t₂ x t : ℝ) :
    linInterp t₁ x t₂ x t = x := by
  unfold linInterp; split_ifs <;> ring

private noncomputable def evalWaypointsList : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | [(_, x)], _ => x
  | (t₁, x₁) :: (t₂, x₂) :: rest, t =>
    if t ≤ t₁ then x₁
    else if t ≤ t₂ then linInterp t₁ x₁ t₂ x₂ t
    else evalWaypointsList ((t₂, x₂) :: rest) t

public theorem linInterp_left {t₁ x₁ t₂ x₂ : ℝ} (h : t₁ = t₂ → x₁ = x₂) :
    linInterp t₁ x₁ t₂ x₂ t₁ = x₁ := by
  unfold linInterp
  split_ifs with heq
  · exact (h heq).symm
  · simp

public theorem linInterp_right (t₁ x₁ t₂ x₂ : ℝ) :
    linInterp t₁ x₁ t₂ x₂ t₂ = x₂ := by
  unfold linInterp
  split_ifs with heq
  · rfl
  · have hne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    rw [div_self hne, mul_one, add_sub_cancel]

private theorem linInterp_lip {t₁ x₁ t₂ x₂ s t : ℝ} (ht : t₁ ≤ t₂) (hlip : |x₂ - x₁| ≤ t₂ - t₁) :
    |linInterp t₁ x₁ t₂ x₂ s - linInterp t₁ x₁ t₂ x₂ t| ≤ |s - t| := by
  unfold linInterp
  split_ifs with heq
  · simp
  · have hpos : 0 < t₂ - t₁ :=
      lt_of_le_of_ne (sub_nonneg.mpr ht) (Ne.symm (sub_ne_zero.mpr (Ne.symm heq)))
    have hdiff : (x₁ + (x₂ - x₁) * ((s - t₁) / (t₂ - t₁))) -
        (x₁ + (x₂ - x₁) * ((t - t₁) / (t₂ - t₁))) =
        ((x₂ - x₁) / (t₂ - t₁)) * (s - t) := by
      field_simp [hpos.ne']
      ring
    rw [hdiff, abs_mul, abs_div, abs_of_pos hpos]
    calc |x₂ - x₁| / (t₂ - t₁) * |s - t|
        ≤ 1 * |s - t| := by
          gcongr
          exact (div_le_one hpos).mpr hlip
      _ = |s - t| := one_mul _

private theorem chain_head_rel {a b : ℝ × ℝ} {rest : List (ℝ × ℝ)}
    (hc : ((a :: b :: rest) : List (ℝ × ℝ)).IsChain
      (fun p q => p.1 ≤ q.1 ∧ |q.2 - p.2| ≤ q.1 - p.1)) :
    a.1 ≤ b.1 ∧ |b.2 - a.2| ≤ b.1 - a.1 := by
  cases hc with
  | cons_cons h _ => exact h

private theorem chain_tail {a : ℝ × ℝ} {rest : List (ℝ × ℝ)}
    (hc : (a :: rest).IsChain (fun p q => p.1 ≤ q.1 ∧ |q.2 - p.2| ≤ q.1 - p.1)) :
    rest.IsChain (fun p q => p.1 ≤ q.1 ∧ |q.2 - p.2| ≤ q.1 - p.1) := by
  cases hc with
  | singleton => exact List.IsChain.nil
  | cons_cons _ h => exact h

private theorem chain_head_le_mem :
    ∀ (l : List (ℝ × ℝ)) (a : ℝ × ℝ),
      (a :: l).IsChain (fun u v => u.1 ≤ v.1 ∧ |v.2 - u.2| ≤ v.1 - u.1) →
      ∀ q ∈ (a :: l), a.1 ≤ q.1
  | [], _, _, q, hq => by
    simp only [List.mem_singleton] at hq
    rw [hq]
  | b :: bs, a, hc, q, hq => by
    rcases List.mem_cons.mp hq with rfl | hqb
    · exact le_rfl
    · exact (chain_head_rel hc).1.trans (chain_head_le_mem bs b (chain_tail hc) q hqb)

private theorem evalWaypointsList_le_head : ∀ (l : List (ℝ × ℝ)) (a : ℝ × ℝ) (t : ℝ),
    l.IsChain (fun p q => p.1 ≤ q.1 ∧ |q.2 - p.2| ≤ q.1 - p.1) →
    t ≤ a.1 → evalWaypointsList (a :: l) t = a.2
  | [], _, _, _, _ => rfl
  | _ :: _, _, _, _, ht => by simp [evalWaypointsList, ht]

private theorem evalWaypointsList_lip_aux :
    ∀ (l : List (ℝ × ℝ)),
      l.IsChain (fun p q => p.1 ≤ q.1 ∧ |q.2 - p.2| ≤ q.1 - p.1) →
      ∀ s t : ℝ, s ≤ t → |evalWaypointsList l t - evalWaypointsList l s| ≤ t - s
  | [], _, s, t, hst => by simp [evalWaypointsList]; linarith
  | [_], _, s, t, hst => by simp [evalWaypointsList]; linarith
  | (t₁, x₁) :: (t₂, x₂) :: rest, hc, s, t, hst => by
    have h12 : t₁ ≤ t₂ ∧ |x₂ - x₁| ≤ t₂ - t₁ := chain_head_rel hc
    have hrest := chain_tail hc
    have ih := evalWaypointsList_lip_aux ((t₂, x₂) :: rest) hrest
    have heq_same : t₁ = t₂ → x₁ = x₂ := fun heq => by
      have := h12.2
      rw [heq, sub_self, abs_nonpos_iff, sub_eq_zero] at this
      exact this.symm
    have heval_le1 : ∀ u, u ≤ t₁ → evalWaypointsList ((t₁, x₁) :: (t₂, x₂) :: rest) u = x₁ :=
      fun u hu => by simp [evalWaypointsList, hu]
    have heval_mid : ∀ u, t₁ ≤ u → u ≤ t₂ →
        evalWaypointsList ((t₁, x₁) :: (t₂, x₂) :: rest) u = linInterp t₁ x₁ t₂ x₂ u := by
      intro u hu1 hu2
      by_cases h1 : u ≤ t₁
      · have hu : u = t₁ := le_antisymm h1 hu1
        simp only [evalWaypointsList, h1, ↓reduceIte]
        rw [hu, linInterp_left heq_same]
      · simp only [evalWaypointsList, h1, hu2, ↓reduceIte]
    have heval_ge2 : ∀ u, t₂ ≤ u →
        evalWaypointsList ((t₁, x₁) :: (t₂, x₂) :: rest) u =
          evalWaypointsList ((t₂, x₂) :: rest) u := by
      intro u hu2
      by_cases h1 : u ≤ t₁
      · have ht12 : t₁ = t₂ := le_antisymm h12.1 (hu2.trans h1)
        have hu : u = t₂ := le_antisymm (h1.trans (le_of_eq ht12)) hu2
        conv_lhs => simp only [evalWaypointsList, h1, ↓reduceIte]
        rw [evalWaypointsList_le_head rest (t₂, x₂) u (chain_tail hrest) (le_of_eq hu),
          heq_same ht12]
      · by_cases h2 : u ≤ t₂
        · have hu : u = t₂ := le_antisymm h2 hu2
          conv_lhs => simp only [evalWaypointsList, h1, h2, ↓reduceIte]
          rw [hu, linInterp_right,
            evalWaypointsList_le_head rest (t₂, x₂) t₂ (chain_tail hrest) le_rfl]
        · conv_lhs => simp only [evalWaypointsList, h1, h2, ↓reduceIte]
    by_cases hs1 : s ≤ t₁
    · rw [heval_le1 s hs1]
      by_cases ht1 : t ≤ t₁
      · rw [heval_le1 t ht1, sub_self, abs_zero]; linarith
      · push Not at ht1
        by_cases ht2 : t ≤ t₂
        · rw [heval_mid t (le_of_lt ht1) ht2]
          have hlip := linInterp_lip h12.1 h12.2 (s := t) (t := t₁)
          rw [linInterp_left heq_same, abs_of_nonneg (sub_nonneg.mpr (le_of_lt ht1))] at hlip
          linarith
        · push Not at ht2
          rw [heval_ge2 t (le_of_lt ht2)]
          have hstep2 := ih t₂ t (le_of_lt ht2)
          rw [evalWaypointsList_le_head rest (t₂, x₂) t₂ (chain_tail hrest) le_rfl] at hstep2
          calc |evalWaypointsList ((t₂, x₂) :: rest) t - x₁|
              = |(evalWaypointsList ((t₂, x₂) :: rest) t - x₂) + (x₂ - x₁)| := by ring_nf
            _ ≤ |evalWaypointsList ((t₂, x₂) :: rest) t - x₂| + |x₂ - x₁| := abs_add_le _ _
            _ ≤ (t - t₂) + (t₂ - t₁) := add_le_add hstep2 h12.2
            _ ≤ t - s := by linarith
    · push Not at hs1
      by_cases hs2 : s ≤ t₂
      · rw [heval_mid s (le_of_lt hs1) hs2]
        by_cases ht2 : t ≤ t₂
        · rw [heval_mid t (le_of_lt (hs1.trans_le hst)) ht2]
          have hlip := linInterp_lip h12.1 h12.2 (s := t) (t := s)
          rwa [abs_of_nonneg (sub_nonneg.mpr hst)] at hlip
        · push Not at ht2
          rw [heval_ge2 t (le_of_lt ht2)]
          have hstep2 := ih t₂ t (le_of_lt ht2)
          rw [evalWaypointsList_le_head rest (t₂, x₂) t₂ (chain_tail hrest) le_rfl] at hstep2
          have hstep1 := linInterp_lip h12.1 h12.2 (s := t₂) (t := s)
          rw [linInterp_right, abs_of_nonneg (sub_nonneg.mpr hs2)] at hstep1
          calc |evalWaypointsList ((t₂, x₂) :: rest) t - linInterp t₁ x₁ t₂ x₂ s|
              = |(evalWaypointsList ((t₂, x₂) :: rest) t - x₂) +
                  (x₂ - linInterp t₁ x₁ t₂ x₂ s)| := by ring_nf
            _ ≤ |evalWaypointsList ((t₂, x₂) :: rest) t - x₂| +
                  |x₂ - linInterp t₁ x₁ t₂ x₂ s| := abs_add_le _ _
            _ ≤ (t - t₂) + (t₂ - s) := add_le_add hstep2 hstep1
            _ = t - s := by ring
      · push Not at hs2
        rw [heval_ge2 s (le_of_lt hs2), heval_ge2 t (le_of_lt (hs2.trans_le hst))]
        exact ih s t hst

private theorem evalWaypointsList_mem :
    ∀ (l : List (ℝ × ℝ)),
      l.IsChain (fun p q => p.1 ≤ q.1 ∧ |q.2 - p.2| ≤ q.1 - p.1) →
      ∀ p ∈ l, evalWaypointsList l p.1 = p.2
  | [], _, _, h => nomatch h
  | [_], _, p, hp => by simp only [List.mem_singleton] at hp; subst hp; rfl
  | (t₁, x₁) :: (t₂, x₂) :: rest, hc, p, hp => by
    have h12 : t₁ ≤ t₂ ∧ |x₂ - x₁| ≤ t₂ - t₁ := chain_head_rel hc
    have hrest := chain_tail hc
    have heq_same : t₁ = t₂ → x₁ = x₂ := fun heq => by
      have := h12.2
      rw [heq, sub_self, abs_nonpos_iff, sub_eq_zero] at this
      exact this.symm
    rcases List.mem_cons.mp hp with rfl | hmem
    · simp [evalWaypointsList]
    · have ih := evalWaypointsList_mem ((t₂, x₂) :: rest) hrest p hmem
      have hp_ge : t₂ ≤ p.1 := chain_head_le_mem rest (t₂, x₂) hrest p hmem
      unfold evalWaypointsList
      split_ifs with h1 h2
      · have ht12 : t₁ = t₂ := le_antisymm h12.1 (hp_ge.trans h1)
        have hpt2 : p.1 = t₂ := le_antisymm (h1.trans (le_of_eq ht12)) hp_ge
        rw [← ih, hpt2,
          evalWaypointsList_le_head rest (t₂, x₂) t₂ (chain_tail hrest) le_rfl, heq_same ht12]
      · have hpt2 : p.1 = t₂ := le_antisymm h2 hp_ge
        rw [← ih, hpt2, linInterp_right,
          evalWaypointsList_le_head rest (t₂, x₂) t₂ (chain_tail hrest) le_rfl]
      · exact ih

private theorem evalWaypointsList_last :
    ∀ (l : List (ℝ × ℝ)) (hne : l ≠ []),
      l.IsChain (fun p q => p.1 ≤ q.1 ∧ |q.2 - p.2| ≤ q.1 - p.1) →
      ∀ t : ℝ, (l.getLast hne).1 ≤ t → evalWaypointsList l t = (l.getLast hne).2
  | [], hne, _, _, _ => absurd rfl hne
  | [(_, _)], _, _, _, _ => rfl
  | (t₁, x₁) :: (t₂, x₂) :: rest, _, hc, t, ht => by
    have h12 : t₁ ≤ t₂ ∧ |x₂ - x₁| ≤ t₂ - t₁ := chain_head_rel hc
    have hrest := chain_tail hc
    have hne2 : ((t₂, x₂) :: rest) ≠ [] := List.cons_ne_nil _ _
    have hlast : ((t₁, x₁) :: (t₂, x₂) :: rest).getLast (List.cons_ne_nil _ _) =
        ((t₂, x₂) :: rest).getLast hne2 := List.getLast_cons hne2
    rw [hlast] at ht ⊢
    have ht2_le_last : t₂ ≤ (((t₂, x₂) :: rest).getLast hne2).1 :=
      chain_head_le_mem rest (t₂, x₂) hrest _ (List.getLast_mem hne2)
    have ht2 : t₂ ≤ t := ht2_le_last.trans ht
    have ih := evalWaypointsList_last ((t₂, x₂) :: rest) hne2 hrest t ht
    unfold evalWaypointsList
    split_ifs with h1 h2
    · have ht12 : t₁ = t₂ := le_antisymm h12.1 (ht2.trans h1)
      have htt2 : t = t₂ := le_antisymm (h1.trans (le_of_eq ht12)) ht2
      have hx12 : x₁ = x₂ := by
        have := h12.2
        rw [ht12, sub_self, abs_nonpos_iff, sub_eq_zero] at this
        exact this.symm
      rw [← ih, htt2,
        evalWaypointsList_le_head rest (t₂, x₂) t₂ (chain_tail hrest) le_rfl, hx12]
    · have htt2 : t = t₂ := le_antisymm h2 ht2
      rw [← ih, htt2, linInterp_right,
        evalWaypointsList_le_head rest (t₂, x₂) t₂ (chain_tail hrest) le_rfl]
    · exact ih

/-- Construct a unit-speed `Trajectory` from a valid `Waypoints` list. -/
public noncomputable def Waypoints.toTrajectory (W : Waypoints) : Trajectory where
  pos := evalWaypointsList W.pts
  pos_zero := by
    cases h : W.pts with
    | nil => exact absurd h W.nonempty
    | cons a rest =>
      have ha : a = (0, 0) := by
        have h0 := W.head_zero
        simp only [h, List.head_cons] at h0
        exact h0
      subst ha
      have hchain : ((0, 0) :: rest).IsChain (fun p q => p.1 ≤ q.1 ∧ |q.2 - p.2| ≤ q.1 - p.1) := by
        rw [← h]; exact W.chain
      exact evalWaypointsList_le_head rest (0, 0) 0 (chain_tail hchain) le_rfl
  unit_speed := fun t₁ t₂ _ _ => by
    rcases le_total t₁ t₂ with hle | hle
    · rw [abs_sub_comm (evalWaypointsList W.pts t₁), abs_sub_comm t₁ t₂,
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact evalWaypointsList_lip_aux W.pts W.chain t₁ t₂ hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact evalWaypointsList_lip_aux W.pts W.chain t₂ t₁ hle

/-- A waypoint trajectory passes through every listed waypoint `(t, x)`. -/
public theorem Waypoints.pos_of_mem (W : Waypoints) {p : ℝ × ℝ} (hp : p ∈ W.pts) :
    W.toTrajectory.pos p.1 = p.2 :=
  evalWaypointsList_mem W.pts W.chain p hp

/-- A waypoint trajectory stays at the final waypoint position for all `t ≥ last.1`. -/
public theorem Waypoints.pos_of_last_le (W : Waypoints) {t : ℝ}
    (ht : (W.pts.getLast W.nonempty).1 ≤ t) :
    W.toTrajectory.pos t = (W.pts.getLast W.nonempty).2 :=
  evalWaypointsList_last W.pts W.nonempty W.chain t ht

private theorem evalWaypointsList_append_left :
    ∀ (p l : List (ℝ × ℝ)) (hne : p ≠ []),
      (p ++ l).IsChain (fun a b => a.1 ≤ b.1 ∧ |b.2 - a.2| ≤ b.1 - a.1) →
      ∀ u : ℝ, u ≤ (p.getLast hne).1 →
      evalWaypointsList (p ++ l) u = evalWaypointsList p u
  | [], _, hne, _, _, _ => absurd rfl hne
  | [a], l, _, hc, u, hu => by
    simp only [List.getLast_singleton] at hu
    simp only [List.singleton_append]
    exact evalWaypointsList_le_head l a u (chain_tail hc) hu
  | (t₁, x₁) :: (t₂, x₂) :: ps, l, _, hc, u, hu => by
    have hne2 : (t₂, x₂) :: ps ≠ [] := List.cons_ne_nil _ _
    rw [List.getLast_cons hne2] at hu
    have ih := evalWaypointsList_append_left ((t₂, x₂) :: ps) l hne2 (chain_tail hc) u hu
    simp only [List.cons_append]
    unfold evalWaypointsList
    split_ifs <;> [rfl; rfl; exact ih]

private theorem evalWaypointsList_of_adj :
    ∀ (p₁ p₂ : List (ℝ × ℝ)) (a b : ℝ × ℝ),
      (p₁ ++ a :: b :: p₂).IsChain (fun p q => p.1 ≤ q.1 ∧ |q.2 - p.2| ≤ q.1 - p.1) →
      ∀ u : ℝ, a.1 ≤ u → u ≤ b.1 →
      evalWaypointsList (p₁ ++ a :: b :: p₂) u = linInterp a.1 a.2 b.1 b.2 u
  | [], p₂, (t₁, x₁), (t₂, x₂), hc, u, hu1, hu2 => by
    have h12 := chain_head_rel hc
    have heq_same : t₁ = t₂ → x₁ = x₂ := fun heq => by
      have := h12.2
      rw [heq, sub_self, abs_nonpos_iff, sub_eq_zero] at this
      exact this.symm
    simp only [List.nil_append]
    by_cases h1 : u ≤ t₁
    · have hu : u = t₁ := le_antisymm h1 hu1
      simp only [evalWaypointsList, h1, ↓reduceIte]
      rw [hu, linInterp_left heq_same]
    · simp only [evalWaypointsList, h1, hu2, ↓reduceIte]
  | (t₀, x₀) :: ps, p₂, a, b, hc, u, hu1, hu2 => by
    have ih := evalWaypointsList_of_adj ps p₂ a b (chain_tail hc) u hu1 hu2
    simp only [List.cons_append] at hc ⊢
    cases hps : ps ++ a :: b :: p₂ with
    | nil =>
      have : a ∈ ps ++ a :: b :: p₂ := List.mem_append_right _ List.mem_cons_self
      simp [hps] at this
    | cons c cs =>
      have h0c : t₀ ≤ c.1 ∧ |c.2 - x₀| ≤ c.1 - t₀ := by
        rw [hps] at hc; exact chain_head_rel hc
      have hrest : (c :: cs).IsChain (fun p q => p.1 ≤ q.1 ∧ |q.2 - p.2| ≤ q.1 - p.1) := by
        rw [hps] at hc; exact chain_tail hc
      have hca : c.1 ≤ a.1 := by
        have hmem : a ∈ c :: cs := by rw [← hps]; exact List.mem_append_right _ List.mem_cons_self
        exact chain_head_le_mem cs c hrest a hmem
      have hcu : c.1 ≤ u := hca.trans hu1
      have h0u : t₀ ≤ u := h0c.1.trans hcu
      rw [← ih, hps]
      by_cases h1 : u ≤ t₀
      · have hu0 : u = t₀ := le_antisymm h1 h0u
        have ht0c : t₀ = c.1 := le_antisymm h0c.1 (hcu.trans h1)
        have hx0c : x₀ = c.2 := by
          have := h0c.2
          rw [ht0c, sub_self, abs_nonpos_iff, sub_eq_zero] at this
          exact this.symm
        conv_lhs => simp only [evalWaypointsList, h1, ↓reduceIte]
        rw [evalWaypointsList_le_head cs c u (chain_tail hrest) (by linarith), hx0c]
      · by_cases h2 : u ≤ c.1
        · have huc : u = c.1 := le_antisymm h2 hcu
          conv_lhs => simp only [evalWaypointsList, h1, h2, ↓reduceIte]
          rw [huc, linInterp_right,
            evalWaypointsList_le_head cs c c.1 (chain_tail hrest) le_rfl]
        · conv_lhs => simp only [evalWaypointsList, h1, h2, ↓reduceIte]

/-- On any adjacent pair of waypoints `(a, b)` in `W.pts`, `W.toTrajectory.pos` is linear
interpolation on `[a.1, b.1]`. -/
public theorem Waypoints.pos_of_adj (W : Waypoints) (p₁ p₂ : List (ℝ × ℝ))
    {a b : ℝ × ℝ} (heq : W.pts = p₁ ++ a :: b :: p₂) {u : ℝ} (hu1 : a.1 ≤ u) (hu2 : u ≤ b.1) :
    W.toTrajectory.pos u = linInterp a.1 a.2 b.1 b.2 u := by
  change evalWaypointsList W.pts u = _
  have hc : (p₁ ++ a :: b :: p₂).IsChain (fun p q => p.1 ≤ q.1 ∧ |q.2 - p.2| ≤ q.1 - p.1) := by
    rw [← heq]; exact W.chain
  rw [heq]
  exact evalWaypointsList_of_adj p₁ p₂ a b hc u hu1 hu2

/-- Two waypoint trajectories sharing a prefix `pref` agree at every time `u ≤ (pref.getLast).1`. -/
public theorem Waypoints.pos_eq_of_prefix (W₁ W₂ : Waypoints)
    (pref tail₁ tail₂ : List (ℝ × ℝ)) (hne : pref ≠ [])
    (h1 : W₁.pts = pref ++ tail₁) (h2 : W₂.pts = pref ++ tail₂)
    {u : ℝ} (hu : u ≤ (pref.getLast hne).1) :
    W₁.toTrajectory.pos u = W₂.toTrajectory.pos u := by
  change evalWaypointsList W₁.pts u = evalWaypointsList W₂.pts u
  have hc1 : (pref ++ tail₁).IsChain (fun a b => a.1 ≤ b.1 ∧ |b.2 - a.2| ≤ b.1 - a.1) := by
    rw [← h1]; exact W₁.chain
  have hc2 : (pref ++ tail₂).IsChain (fun a b => a.1 ≤ b.1 ∧ |b.2 - a.2| ≤ b.1 - a.1) := by
    rw [← h2]; exact W₂.chain
  rw [h1, h2, evalWaypointsList_append_left pref tail₁ hne hc1 u hu,
    evalWaypointsList_append_left pref tail₂ hne hc2 u hu]

private theorem evalWaypointsList_range_on_seg :
    ∀ (l : List (ℝ × ℝ)), l ≠ [] →
      l.IsChain (fun a b => a.1 ≤ b.1 ∧ |b.2 - a.2| ≤ b.1 - a.1) →
      ∀ s : ℝ, ∃ a b : ℝ × ℝ, (a = b ∧ a ∈ l ∧ evalWaypointsList l s = a.2) ∨
        (∃ p₁ p₂ : List (ℝ × ℝ), l = p₁ ++ a :: b :: p₂ ∧
          a.1 ≤ s ∧ s ≤ b.1 ∧
          min a.2 b.2 ≤ evalWaypointsList l s ∧ evalWaypointsList l s ≤ max a.2 b.2) := by
  intro l
  induction l with
  | nil => intro hne; exact absurd rfl hne
  | cons a rest ih =>
    intro _ hc s
    cases rest with
    | nil => exact ⟨a, a, Or.inl ⟨rfl, List.mem_cons_self, rfl⟩⟩
    | cons b bs =>
      have h12 := chain_head_rel hc
      have hrest := chain_tail hc
      by_cases h1 : s ≤ a.1
      · refine ⟨a, a, Or.inl ⟨rfl, List.mem_cons_self, ?_⟩⟩
        exact evalWaypointsList_le_head (b :: bs) a s hrest h1
      · by_cases h2 : s ≤ b.1
        · refine ⟨a, b, Or.inr ⟨[], bs, rfl, le_of_not_ge h1, h2, ?_⟩⟩
          have heval : evalWaypointsList (a :: b :: bs) s = linInterp a.1 a.2 b.1 b.2 s := by
            simp only [evalWaypointsList, h1, h2, ↓reduceIte]
          rw [heval]
          unfold linInterp
          split_ifs with heq
          · exact ⟨min_le_right _ _, le_max_right _ _⟩
          · have hpos : 0 < b.1 - a.1 :=
              lt_of_le_of_ne (sub_nonneg.mpr h12.1) (Ne.symm (sub_ne_zero.mpr (Ne.symm heq)))
            set θ : ℝ := (s - a.1) / (b.1 - a.1)
            have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr (le_of_not_ge h1)) (le_of_lt hpos)
            have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr (by linarith)
            have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
            have hval : a.2 + (b.2 - a.2) * θ = (1 - θ) * a.2 + θ * b.2 := by ring
            rw [hval]
            constructor
            · calc min a.2 b.2 = (1 - θ) * min a.2 b.2 + θ * min a.2 b.2 := by ring
                _ ≤ (1 - θ) * a.2 + θ * b.2 :=
                  add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) h1θ)
                    (mul_le_mul_of_nonneg_left (min_le_right _ _) hθ0)
            · calc (1 - θ) * a.2 + θ * b.2
                  ≤ (1 - θ) * max a.2 b.2 + θ * max a.2 b.2 :=
                    add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1θ)
                      (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
                _ = max a.2 b.2 := by ring
        · have heval : evalWaypointsList (a :: b :: bs) s = evalWaypointsList (b :: bs) s := by
            simp only [evalWaypointsList, h1, h2, ↓reduceIte]
          rw [heval]
          rcases ih (List.cons_ne_nil _ _) hrest s with
            ⟨u, v, ⟨rfl, hmem, hval⟩ | ⟨p₁, p₂, heq_l, hsu, hsv, hmin, hmax⟩⟩
          · exact ⟨u, u, Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem, hval⟩⟩
          · exact ⟨u, v, Or.inr ⟨a :: p₁, p₂, by simp [heq_l], hsu, hsv, hmin, hmax⟩⟩

/-- For any waypoint trajectory `W` and time `s`, `W.toTrajectory.pos s` either equals a waypoint
position or lies on an adjacent segment `[a, b]` containing `s` in `[a.1, b.1]`. -/
public theorem Waypoints.pos_on_some_seg (W : Waypoints) (s : ℝ) :
    ∃ a b : ℝ × ℝ, (a = b ∧ a ∈ W.pts ∧ W.toTrajectory.pos s = a.2) ∨
      (∃ p₁ p₂ : List (ℝ × ℝ), W.pts = p₁ ++ a :: b :: p₂ ∧
        a.1 ≤ s ∧ s ≤ b.1 ∧
        min a.2 b.2 ≤ W.toTrajectory.pos s ∧ W.toTrajectory.pos s ≤ max a.2 b.2) :=
  evalWaypointsList_range_on_seg W.pts W.nonempty W.chain s

/-- Intermediate-value property for any trajectory: if `γ.pos t₁ = x₁`, `γ.pos t₂ = x₂` with
`0 ≤ t₁ ≤ t₂`, and `y` lies between `x₁` and `x₂`, then `γ` visits `y` at some `s ∈ [t₁, t₂]`. -/
public theorem Trajectory.exists_pos_between (γ : Trajectory) {t₁ t₂ y : ℝ}
    (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂)
    (hy : min (γ.pos t₁) (γ.pos t₂) ≤ y ∧ y ≤ max (γ.pos t₁) (γ.pos t₂)) :
    ∃ s ∈ Set.Icc t₁ t₂, γ.pos s = y := by
  have hcont : ContinuousOn γ.pos (Set.Icc t₁ t₂) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    refine ⟨ε, hε, fun s hs hst => ?_⟩
    rw [Real.dist_eq] at hst ⊢
    exact lt_of_le_of_lt (γ.unit_speed s t (ht₁.trans hs.1) (ht₁.trans ht.1)) hst
  rcases le_total (γ.pos t₁) (γ.pos t₂) with h12 | h21
  · rw [min_eq_left h12, max_eq_right h12] at hy
    exact intermediate_value_Icc hle hcont hy
  · rw [min_eq_right h21, max_eq_left h21] at hy
    exact intermediate_value_Icc' hle hcont hy

/-! ### Finite-permutation characterization and attainment of `openOpt` and `closedOpt` -/

/-- Greedy schedule waypoints along a permutation `σ` of `Fin (n + 1)`. -/
private noncomputable def permScheduleGo {n : ℕ} (Q : Instance n)
    (σ : Equiv.Perm (Fin (n + 1))) (k : ℕ) (t x : ℝ) : List (ℝ × ℝ) :=
  if h : k < n + 1 then
    let q := Q.req (σ ⟨k, h⟩)
    let t' := max (t + |q.pos - x|) q.rel
    (t', q.pos) :: permScheduleGo Q σ (k + 1) t' q.pos
  else []
termination_by n + 1 - k

private theorem permScheduleGo_eq_cons {n : ℕ} (Q : Instance n)
    (σ : Equiv.Perm (Fin (n + 1))) {k : ℕ} (hk : k < n + 1) (t x : ℝ) :
    permScheduleGo Q σ k t x =
      (max (t + |(Q.req (σ ⟨k, hk⟩)).pos - x|) (Q.req (σ ⟨k, hk⟩)).rel,
        (Q.req (σ ⟨k, hk⟩)).pos) ::
        permScheduleGo Q σ (k + 1)
          (max (t + |(Q.req (σ ⟨k, hk⟩)).pos - x|) (Q.req (σ ⟨k, hk⟩)).rel)
          (Q.req (σ ⟨k, hk⟩)).pos := by
  rw [permScheduleGo]
  simp [hk]

private theorem permScheduleGo_eq_nil {n : ℕ} (Q : Instance n)
    (σ : Equiv.Perm (Fin (n + 1))) {k : ℕ} (hk : ¬ k < n + 1) (t x : ℝ) :
    permScheduleGo Q σ k t x = [] := by
  rw [permScheduleGo]
  simp [hk]

private noncomputable def permSchedule {n : ℕ} (Q : Instance n) (σ : Equiv.Perm (Fin (n + 1))) :
    List (ℝ × ℝ) :=
  (0, 0) :: permScheduleGo Q σ 0 0 0

private theorem permScheduleGo_chain {n : ℕ} (Q : Instance n) (σ : Equiv.Perm (Fin (n + 1))) :
    ∀ (m k : ℕ) (t x : ℝ), m = n + 1 - k →
      ((t, x) :: permScheduleGo Q σ k t x).IsChain
        (fun a b => a.1 ≤ b.1 ∧ |b.2 - a.2| ≤ b.1 - a.1) := by
  intro m
  induction m with
  | zero =>
    intro k t x hm
    have hk : ¬ k < n + 1 := by omega
    rw [permScheduleGo_eq_nil Q σ hk]
    exact List.IsChain.singleton _
  | succ m ih =>
    intro k t x hm
    have hk : k < n + 1 := by omega
    rw [permScheduleGo_eq_cons Q σ hk]
    set q := Q.req (σ ⟨k, hk⟩)
    set t' := max (t + |q.pos - x|) q.rel
    have hstep : t ≤ t' ∧ |q.pos - x| ≤ t' - t := by
      have h1 : t + |q.pos - x| ≤ t' := le_max_left _ _
      exact ⟨by linarith [abs_nonneg (q.pos - x)], by linarith⟩
    have htail := ih (k + 1) t' q.pos (by omega)
    exact List.IsChain.cons_cons hstep htail

private noncomputable def permWaypoints {n : ℕ} (Q : Instance n)
    (σ : Equiv.Perm (Fin (n + 1))) : Waypoints where
  pts := permSchedule Q σ
  nonempty := List.cons_ne_nil _ _
  head_zero := rfl
  chain := permScheduleGo_chain Q σ (n + 1) 0 0 0 (by omega)

/-- Exact open makespan of serving requests in permutation order `σ`. -/
public noncomputable def permOpenTime {n : ℕ} (Q : Instance n)
    (σ : Equiv.Perm (Fin (n + 1))) : ℝ :=
  ((permWaypoints Q σ).pts.getLast (permWaypoints Q σ).nonempty).1

/-- Exact closed makespan of serving requests in permutation order `σ` and returning to `0`. -/
public noncomputable def permClosedTime {n : ℕ} (Q : Instance n)
    (σ : Equiv.Perm (Fin (n + 1))) : ℝ :=
  permOpenTime Q σ + |((permWaypoints Q σ).pts.getLast (permWaypoints Q σ).nonempty).2|

private theorem permScheduleGo_mem_and_last {n : ℕ} (Q : Instance n)
    (σ : Equiv.Perm (Fin (n + 1))) :
    ∀ (m k : ℕ) (t x : ℝ), m = n + 1 - k → 0 ≤ t →
      (∀ j : Fin (n + 1), k ≤ j.val →
        ∃ s : ℝ, (Q.req (σ j)).rel ≤ s ∧
          s ≤ (((t, x) :: permScheduleGo Q σ k t x).getLast (List.cons_ne_nil _ _)).1 ∧
          (s, (Q.req (σ j)).pos) ∈ permScheduleGo Q σ k t x) ∧
      (0 ≤ (((t, x) :: permScheduleGo Q σ k t x).getLast (List.cons_ne_nil _ _)).1) ∧
      (k < n + 1 →
        (((t, x) :: permScheduleGo Q σ k t x).getLast (List.cons_ne_nil _ _)).2 =
          (Q.req (σ ⟨n, Nat.lt_succ_self n⟩)).pos ∧
        (Q.req (σ ⟨n, Nat.lt_succ_self n⟩)).rel ≤
          (((t, x) :: permScheduleGo Q σ k t x).getLast (List.cons_ne_nil _ _)).1) := by
  intro m
  induction m with
  | zero =>
    intro k t x hm ht
    have hk : ¬ k < n + 1 := by omega
    rw [permScheduleGo_eq_nil Q σ hk]
    simp only [List.getLast_singleton]
    exact ⟨fun j hj => by omega, ht, fun h => absurd h hk⟩
  | succ m ih =>
    intro k t x hm ht
    have hk : k < n + 1 := by omega
    rw [permScheduleGo_eq_cons Q σ hk]
    set q := Q.req (σ ⟨k, hk⟩)
    set t' := max (t + |q.pos - x|) q.rel
    have ht' : 0 ≤ t' := q.rel_nonneg.trans (le_max_right _ _)
    have hne : (t', q.pos) :: permScheduleGo Q σ (k + 1) t' q.pos ≠ [] := List.cons_ne_nil _ _
    have hlast_eq : ((t, x) :: (t', q.pos) :: permScheduleGo Q σ (k + 1) t' q.pos).getLast
        (List.cons_ne_nil _ _) =
        ((t', q.pos) :: permScheduleGo Q σ (k + 1) t' q.pos).getLast hne :=
      List.getLast_cons hne
    rw [hlast_eq]
    rcases ih (k + 1) t' q.pos (by omega) ht' with ⟨hmem, hnonneg, hlast_pos⟩
    have ht'_le_last : t' ≤ (((t', q.pos) :: permScheduleGo Q σ (k + 1) t' q.pos).getLast hne).1 :=
      chain_head_le_mem _ (t', q.pos) (permScheduleGo_chain Q σ m (k + 1) t' q.pos (by omega))
        _ (List.getLast_mem hne)
    refine ⟨?_, hnonneg, ?_⟩
    · intro j hj
      rcases eq_or_lt_of_le hj with hkj | hkj
      · have hjeq : j = ⟨k, hk⟩ := Fin.ext hkj.symm
        subst hjeq
        exact ⟨t', le_max_right _ _, ht'_le_last, List.mem_cons_self⟩
      · rcases hmem j hkj with ⟨s, hs1, hs2, hs3⟩
        exact ⟨s, hs1, hs2, List.mem_cons_of_mem _ hs3⟩
    · intro _
      by_cases hkn : k + 1 < n + 1
      · exact hlast_pos hkn
      · have hkeq : k = n := by omega
        simp only [permScheduleGo_eq_nil Q σ hkn, List.getLast_singleton]
        have hfin : (⟨k, hk⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hkeq
        rw [← hfin]
        exact ⟨rfl, le_max_right _ _⟩

private theorem permWaypoints_openValid {n : ℕ} (Q : Instance n) (σ : Equiv.Perm (Fin (n + 1))) :
    IsOpenValid Q (permWaypoints Q σ).toTrajectory (permOpenTime Q σ) ∧
    (permWaypoints Q σ).toTrajectory.pos (permOpenTime Q σ) =
      (Q.req (σ ⟨n, Nat.lt_succ_self n⟩)).pos ∧
    (Q.req (σ ⟨n, Nat.lt_succ_self n⟩)).rel ≤ permOpenTime Q σ := by
  rcases permScheduleGo_mem_and_last Q σ (n + 1) 0 0 0 (by omega) le_rfl with
    ⟨hmem, hnonneg, hlast⟩
  rcases hlast (Nat.succ_pos n) with ⟨hpos_last, hrel_last⟩
  refine ⟨⟨hnonneg, fun i => ?_⟩, ?_, hrel_last⟩
  · rcases hmem (σ.symm i) (Nat.zero_le _) with ⟨s, hs1, hs2, hs3⟩
    rw [Equiv.apply_symm_apply] at hs1 hs3
    refine ⟨s, hs1, hs2, ?_⟩
    exact (permWaypoints Q σ).pos_of_mem (List.mem_cons_of_mem _ hs3)
  · have hmem_last := List.getLast_mem (permWaypoints Q σ).nonempty
    have hval := (permWaypoints Q σ).pos_of_mem hmem_last
    change (permWaypoints Q σ).toTrajectory.pos
      (((permWaypoints Q σ).pts.getLast (permWaypoints Q σ).nonempty).1) = _
    rw [hval]
    exact hpos_last

private theorem chain_append_single :
    ∀ (l : List (ℝ × ℝ)) (hne : l ≠ []) (b : ℝ × ℝ),
      l.IsChain (fun u v => u.1 ≤ v.1 ∧ |v.2 - u.2| ≤ v.1 - u.1) →
      ((l.getLast hne).1 ≤ b.1 ∧ |b.2 - (l.getLast hne).2| ≤ b.1 - (l.getLast hne).1) →
      (l ++ [b]).IsChain (fun u v => u.1 ≤ v.1 ∧ |v.2 - u.2| ≤ v.1 - u.1)
  | [], hne, _, _, _ => absurd rfl hne
  | [a], _, b, _, hrel => by
    simp only [List.getLast_singleton] at hrel
    exact List.IsChain.cons_cons hrel (List.IsChain.singleton b)
  | a :: c :: cs, _, b, hcl, hrel => by
    have hne_c : c :: cs ≠ [] := List.cons_ne_nil _ _
    rw [List.getLast_cons hne_c] at hrel
    exact List.IsChain.cons_cons (chain_head_rel hcl)
      (chain_append_single (c :: cs) hne_c b (chain_tail hcl) hrel)

private noncomputable def permClosedWaypoints {n : ℕ} (Q : Instance n)
    (σ : Equiv.Perm (Fin (n + 1))) : Waypoints where
  pts := (permWaypoints Q σ).pts ++ [(permClosedTime Q σ, 0)]
  nonempty := by simp
  head_zero := by
    change ((0, 0) :: _).head _ = (0, 0)
    rfl
  chain := by
    have hne := (permWaypoints Q σ).nonempty
    set last := (permWaypoints Q σ).pts.getLast hne
    have hstep : last.1 ≤ permClosedTime Q σ ∧ |0 - last.2| ≤ permClosedTime Q σ - last.1 := by
      unfold permClosedTime permOpenTime
      constructor
      · linarith [abs_nonneg last.2]
      · rw [zero_sub, abs_neg]
        linarith
    exact chain_append_single (permWaypoints Q σ).pts hne (permClosedTime Q σ, 0)
      (permWaypoints Q σ).chain hstep

private theorem permClosedWaypoints_closedValid {n : ℕ} (Q : Instance n)
    (σ : Equiv.Perm (Fin (n + 1))) :
    IsClosedValid Q (permClosedWaypoints Q σ).toTrajectory (permClosedTime Q σ) := by
  rcases permScheduleGo_mem_and_last Q σ (n + 1) 0 0 0 (by omega) le_rfl with
    ⟨hmem, hnonneg, _⟩
  have hle : permOpenTime Q σ ≤ permClosedTime Q σ := by
    unfold permClosedTime
    linarith [abs_nonneg (((permWaypoints Q σ).pts.getLast (permWaypoints Q σ).nonempty).2)]
  refine ⟨⟨hnonneg.trans hle, fun i => ?_⟩, ?_⟩
  · rcases hmem (σ.symm i) (Nat.zero_le _) with ⟨s, hs1, hs2, hs3⟩
    rw [Equiv.apply_symm_apply] at hs1 hs3
    have hmem' : (s, (Q.req i).pos) ∈ (permClosedWaypoints Q σ).pts :=
      List.mem_append_left _ (List.mem_cons_of_mem _ hs3)
    exact ⟨s, hs1, hs2.trans hle, (permClosedWaypoints Q σ).pos_of_mem hmem'⟩
  · have hmem_end : (permClosedTime Q σ, (0 : ℝ)) ∈ (permClosedWaypoints Q σ).pts :=
      List.mem_append_right _ (List.mem_singleton_self _)
    exact (permClosedWaypoints Q σ).pos_of_mem hmem_end

private theorem permScheduleGo_le_of_times {n : ℕ} (Q : Instance n)
    (σ : Equiv.Perm (Fin (n + 1))) (τ : Fin (n + 1) → ℝ)
    (hrel : ∀ j, (Q.req (σ j)).rel ≤ τ j)
    (hstep : ∀ k (hk : k + 1 < n + 1),
      τ ⟨k, by omega⟩ + |(Q.req (σ ⟨k + 1, hk⟩)).pos - (Q.req (σ ⟨k, by omega⟩)).pos| ≤
        τ ⟨k + 1, hk⟩) :
    ∀ (m k : ℕ) (t x : ℝ), m = n + 1 - k →
      (∀ (hk : k < n + 1), t + |(Q.req (σ ⟨k, hk⟩)).pos - x| ≤ τ ⟨k, hk⟩) →
      (n + 1 ≤ k → t ≤ τ ⟨n, Nat.lt_succ_self n⟩) →
      (((t, x) :: permScheduleGo Q σ k t x).getLast (List.cons_ne_nil _ _)).1 ≤
        τ ⟨n, Nat.lt_succ_self n⟩ := by
  intro m
  induction m with
  | zero =>
    intro k t x hm _ heq
    have hk : ¬ k < n + 1 := by omega
    rw [permScheduleGo_eq_nil Q σ hk]
    simp only [List.getLast_singleton]
    exact heq (by omega)
  | succ m ih =>
    intro k t x hm hfirst _
    have hk : k < n + 1 := by omega
    rw [permScheduleGo_eq_cons Q σ hk]
    set q := Q.req (σ ⟨k, hk⟩)
    set t' := max (t + |q.pos - x|) q.rel
    have ht'_le : t' ≤ τ ⟨k, hk⟩ := max_le (hfirst hk) (hrel ⟨k, hk⟩)
    have hne : (t', q.pos) :: permScheduleGo Q σ (k + 1) t' q.pos ≠ [] := List.cons_ne_nil _ _
    rw [List.getLast_cons hne]
    refine ih (k + 1) t' q.pos (by omega) ?_ ?_
    · intro hk1
      calc t' + |(Q.req (σ ⟨k + 1, hk1⟩)).pos - q.pos|
          ≤ τ ⟨k, hk⟩ + |(Q.req (σ ⟨k + 1, hk1⟩)).pos - q.pos| := by linarith
        _ ≤ τ ⟨k + 1, hk1⟩ := hstep k hk1
    · intro hkn
      have hkn' : k = n := by omega
      subst hkn'
      exact ht'_le

/-- Every open-valid trajectory has makespan at least `permOpenTime Q σ` for some
permutation `σ`. -/
public theorem exists_perm_le_openValid {n : ℕ} {Q : Instance n} {γ : Trajectory} {T : ℝ}
    (h : IsOpenValid Q γ T) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), permOpenTime Q σ ≤ T := by
  choose s hs_rel hs_le hs_pos using h.2
  let σ : Equiv.Perm (Fin (n + 1)) := Tuple.sort s
  have hmono : Monotone (s ∘ σ) := Tuple.monotone_sort s
  refine ⟨σ, ?_⟩
  have hbound : permOpenTime Q σ ≤ s (σ ⟨n, Nat.lt_succ_self n⟩) := by
    apply permScheduleGo_le_of_times Q σ (s ∘ σ)
      (fun j => hs_rel (σ j))
      (fun k hk => by
        have hle_k : s (σ ⟨k, by omega⟩) ≤ s (σ ⟨k + 1, hk⟩) :=
          hmono (Fin.mk_le_mk.mpr (Nat.le_succ k))
        have h0k : 0 ≤ s (σ ⟨k, by omega⟩) :=
          (Q.req _).rel_nonneg.trans (hs_rel _)
        have h0k1 : 0 ≤ s (σ ⟨k + 1, hk⟩) :=
          (Q.req _).rel_nonneg.trans (hs_rel _)
        have hlip := γ.unit_speed (s (σ ⟨k + 1, hk⟩)) (s (σ ⟨k, by omega⟩)) h0k1 h0k
        rw [hs_pos, hs_pos, abs_of_nonneg (sub_nonneg.mpr hle_k)] at hlip
        simp only [Function.comp_apply]
        linarith)
      (n + 1) 0 0 0 (by omega)
      (fun _ => by
        simp only [zero_add, sub_zero, Function.comp_apply]
        have := γ.abs_pos_le ((Q.req (σ ⟨0, Nat.succ_pos n⟩)).rel_nonneg.trans (hs_rel _))
        rwa [hs_pos] at this)
      (fun h0 => by omega)
  exact hbound.trans (hs_le _)

/-- Every closed-valid trajectory has makespan at least `permClosedTime Q σ` for some `σ`. -/
public theorem exists_perm_le_closedValid {n : ℕ} {Q : Instance n} {γ : Trajectory} {T : ℝ}
    (h : IsClosedValid Q γ T) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), permClosedTime Q σ ≤ T := by
  choose s hs_rel hs_le hs_pos using h.1.2
  let σ : Equiv.Perm (Fin (n + 1)) := Tuple.sort s
  have hmono : Monotone (s ∘ σ) := Tuple.monotone_sort s
  refine ⟨σ, ?_⟩
  have hopen : permOpenTime Q σ ≤ s (σ ⟨n, Nat.lt_succ_self n⟩) := by
    apply permScheduleGo_le_of_times Q σ (s ∘ σ)
      (fun j => hs_rel (σ j))
      (fun k hk => by
        have hle_k : s (σ ⟨k, by omega⟩) ≤ s (σ ⟨k + 1, hk⟩) :=
          hmono (Fin.mk_le_mk.mpr (Nat.le_succ k))
        have h0k : 0 ≤ s (σ ⟨k, by omega⟩) :=
          (Q.req _).rel_nonneg.trans (hs_rel _)
        have h0k1 : 0 ≤ s (σ ⟨k + 1, hk⟩) :=
          (Q.req _).rel_nonneg.trans (hs_rel _)
        have hlip := γ.unit_speed (s (σ ⟨k + 1, hk⟩)) (s (σ ⟨k, by omega⟩)) h0k1 h0k
        rw [hs_pos, hs_pos, abs_of_nonneg (sub_nonneg.mpr hle_k)] at hlip
        simp only [Function.comp_apply]
        linarith)
      (n + 1) 0 0 0 (by omega)
      (fun _ => by
        simp only [zero_add, sub_zero, Function.comp_apply]
        have := γ.abs_pos_le ((Q.req (σ ⟨0, Nat.succ_pos n⟩)).rel_nonneg.trans (hs_rel _))
        rwa [hs_pos] at this)
      (fun h0 => by omega)
  have hlast_pos : (((permWaypoints Q σ).pts.getLast (permWaypoints Q σ).nonempty).2) =
      (Q.req (σ ⟨n, Nat.lt_succ_self n⟩)).pos := by
    rcases permScheduleGo_mem_and_last Q σ (n + 1) 0 0 0 (by omega) le_rfl with ⟨_, _, hl⟩
    exact (hl (Nat.succ_pos n)).1
  have hret : |(Q.req (σ ⟨n, Nat.lt_succ_self n⟩)).pos| ≤ T - s (σ ⟨n, Nat.lt_succ_self n⟩) := by
    have h0n : 0 ≤ s (σ ⟨n, Nat.lt_succ_self n⟩) := (Q.req _).rel_nonneg.trans (hs_rel _)
    have hlip := γ.unit_speed T (s (σ ⟨n, Nat.lt_succ_self n⟩)) h.1.1 h0n
    rw [h.2, hs_pos, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr (hs_le _))] at hlip
    exact hlip
  unfold permClosedTime
  rw [hlast_pos]
  linarith

public theorem openOpt_le {n : ℕ} {Q : Instance n} {γ : Trajectory} {T : ℝ}
    (h : IsOpenValid Q γ T) : openOpt Q ≤ T :=
  csInf_le ⟨0, fun _ ⟨_, h'⟩ => h'.1⟩ ⟨γ, h⟩

public theorem closedOpt_le {n : ℕ} {Q : Instance n} {γ : Trajectory} {T : ℝ}
    (h : IsClosedValid Q γ T) : closedOpt Q ≤ T :=
  csInf_le ⟨0, fun _ ⟨_, h'⟩ => h'.1.1⟩ ⟨γ, h⟩

public theorem openOpt_nonneg {n : ℕ} (Q : Instance n) : 0 ≤ openOpt Q :=
  le_csInf ⟨permOpenTime Q 1, (permWaypoints Q 1).toTrajectory,
    (permWaypoints_openValid Q 1).1⟩ fun _ ⟨_, h⟩ => h.1

public theorem closedOpt_nonneg {n : ℕ} (Q : Instance n) : 0 ≤ closedOpt Q :=
  le_csInf ⟨permClosedTime Q 1, (permClosedWaypoints Q 1).toTrajectory,
    permClosedWaypoints_closedValid Q 1⟩ fun _ ⟨_, h⟩ => h.1.1

public theorem openOpt_le_openMakespan {n : ℕ} {Q : Instance n} {γ : Trajectory}
    (hf : IsOpenFeasible Q γ) : openOpt Q ≤ openMakespan Q γ :=
  openOpt_le (openMakespan_valid hf)

public theorem closedOpt_le_closedMakespan {n : ℕ} {Q : Instance n} {γ : Trajectory}
    (hf : IsClosedFeasible Q γ) : closedOpt Q ≤ closedMakespan Q γ :=
  closedOpt_le (closedMakespan_valid hf)

/-- `openOpt Q` is attained by a permutation trajectory finishing at an actual request `q_f`. -/
public theorem exists_openOpt_traj {n : ℕ} (Q : Instance n) :
    ∃ (γ : Trajectory) (f : Fin (n + 1)),
      IsOpenValid Q γ (openOpt Q) ∧
      γ.pos (openOpt Q) = (Q.req f).pos ∧
      (Q.req f).rel ≤ openOpt Q := by
  obtain ⟨σ, _, hσ_min⟩ :=
    Finset.exists_min_image Finset.univ (permOpenTime Q) Finset.univ_nonempty
  have hle : openOpt Q ≤ permOpenTime Q σ := openOpt_le (permWaypoints_openValid Q σ).1
  have hge : permOpenTime Q σ ≤ openOpt Q := by
    refine le_csInf ⟨permOpenTime Q σ, (permWaypoints Q σ).toTrajectory,
      (permWaypoints_openValid Q σ).1⟩ ?_
    rintro T ⟨γ, hγ⟩
    rcases exists_perm_le_openValid hγ with ⟨τ, hτ⟩
    exact (hσ_min τ (Finset.mem_univ τ)).trans hτ
  have heq : openOpt Q = permOpenTime Q σ := le_antisymm hle hge
  rw [heq]
  exact ⟨(permWaypoints Q σ).toTrajectory, σ ⟨n, Nat.lt_succ_self n⟩,
    permWaypoints_openValid Q σ⟩

/-- Every instance has at least one optimal open finishing request `f` (`IsOptFinalReq Q f`). -/
public theorem exists_optFinalReq {n : ℕ} (Q : Instance n) :
    ∃ f : Fin (n + 1), IsOptFinalReq Q f := by
  rcases exists_openOpt_traj Q with ⟨γ, f, h1, h2, h3⟩
  exact ⟨f, γ, h1, h2, h3⟩

/-- `closedOpt Q` is attained by a valid closed trajectory. -/
public theorem exists_closedOpt_traj {n : ℕ} (Q : Instance n) :
    ∃ γ : Trajectory, IsClosedValid Q γ (closedOpt Q) := by
  obtain ⟨σ, _, hσ_min⟩ :=
    Finset.exists_min_image Finset.univ (permClosedTime Q) Finset.univ_nonempty
  have hle : closedOpt Q ≤ permClosedTime Q σ := closedOpt_le (permClosedWaypoints_closedValid Q σ)
  have hge : permClosedTime Q σ ≤ closedOpt Q := by
    refine le_csInf ⟨permClosedTime Q σ, (permClosedWaypoints Q σ).toTrajectory,
      permClosedWaypoints_closedValid Q σ⟩ ?_
    rintro T ⟨γ, hγ⟩
    rcases exists_perm_le_closedValid hγ with ⟨τ, hτ⟩
    exact (hσ_min τ (Finset.mem_univ τ)).trans hτ
  have heq : closedOpt Q = permClosedTime Q σ := le_antisymm hle hge
  rw [heq]
  exact ⟨(permClosedWaypoints Q σ).toTrajectory, permClosedWaypoints_closedValid Q σ⟩

/-- `finalErr Q f'` is attained by an optimal finishing request `f`. -/
public theorem exists_optFinalReq_eq_finalErr {n : ℕ} (Q : Instance n) (f' : Fin (n + 1)) :
    ∃ f : Fin (n + 1), IsOptFinalReq Q f ∧ |(Q.req f').pos - (Q.req f).pos| = finalErr Q f' := by
  classical
  let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun f => IsOptFinalReq Q f)
  have hSne : S.Nonempty := by
    rcases exists_optFinalReq Q with ⟨f, hf⟩
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩
  obtain ⟨f₀, hf₀S, hf₀min⟩ :=
    Finset.exists_min_image S (fun f => |(Q.req f').pos - (Q.req f).pos|) hSne
  have hf₀ : IsOptFinalReq Q f₀ := (Finset.mem_filter.mp hf₀S).2
  refine ⟨f₀, hf₀, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨|(Q.req f').pos - (Q.req f₀).pos|, f₀, hf₀, rfl⟩ ?_
    rintro d ⟨f, hf, rfl⟩
    exact hf₀min f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
  · exact csInf_le ⟨0, fun _ ⟨_, _, hd⟩ => hd ▸ abs_nonneg _⟩ ⟨f₀, hf₀, rfl⟩

public theorem finalErr_nonneg {n : ℕ} (Q : Instance n) (f' : Fin (n + 1)) :
    0 ≤ finalErr Q f' := by
  rcases exists_optFinalReq_eq_finalErr Q f' with ⟨_, _, h⟩
  rw [← h]
  exact abs_nonneg _

public theorem finalErr_le_of_isOptFinalReq {n : ℕ} {Q : Instance n} {f f' : Fin (n + 1)}
    (hf : IsOptFinalReq Q f) :
    finalErr Q f' ≤ |(Q.req f').pos - (Q.req f).pos| :=
  csInf_le ⟨0, fun _ ⟨_, _, hd⟩ => hd ▸ abs_nonneg _⟩ ⟨f, hf, rfl⟩

/-! ### Standard lower bounds on `openOpt` and `closedOpt` -/

public theorem rel_le_openOpt {n : ℕ} (Q : Instance n) (i : Fin (n + 1)) :
    (Q.req i).rel ≤ openOpt Q := by
  rcases exists_openOpt_traj Q with ⟨γ, _, hvalid, _, _⟩
  exact (hvalid.2 i).rel_le

public theorem lastRel_le_openOpt {n : ℕ} (Q : Instance n) : lastRel Q ≤ openOpt Q := by
  rcases exists_eq_lastRel Q with ⟨i, hi⟩
  rw [← hi]
  exact rel_le_openOpt Q i

public theorem rel_add_abs_le_closedOpt {n : ℕ} (Q : Instance n) (i : Fin (n + 1)) :
    (Q.req i).rel + |(Q.req i).pos| ≤ closedOpt Q := by
  rcases exists_closedOpt_traj Q with ⟨γ, hvalid⟩
  rcases hvalid.1.2 i with ⟨s, hs1, hs2, hs3⟩
  have hlip := γ.unit_speed (closedOpt Q) s hvalid.1.1 ((Q.req i).rel_nonneg.trans hs1)
  rw [hvalid.2, hs3, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hs2)] at hlip
  linarith

public theorem lastRel_le_closedOpt {n : ℕ} (Q : Instance n) : lastRel Q ≤ closedOpt Q := by
  rcases exists_eq_lastRel Q with ⟨i, hi⟩
  rw [← hi]
  linarith [rel_add_abs_le_closedOpt Q i, abs_nonneg (Q.req i).pos]

public theorem two_mul_span_le_closedOpt {n : ℕ} (Q : Instance n) :
    2 * span Q ≤ closedOpt Q := by
  rcases exists_closedOpt_traj Q with ⟨γ, hvalid⟩
  obtain ⟨iL, hiL⟩ := exists_eq_leftExt Q
  obtain ⟨iR, hiR⟩ := exists_eq_rightExt Q
  rcases hvalid.1.2 iL with ⟨tL, htL1, htL2, htL3⟩
  rcases hvalid.1.2 iR with ⟨tR, htR1, htR2, htR3⟩
  have h0L : 0 ≤ tL := (Q.req iL).rel_nonneg.trans htL1
  have h0R : 0 ≤ tR := (Q.req iR).rel_nonneg.trans htR1
  have hL : leftExt Q ≤ 0 := leftExt_nonpos Q
  have hR : 0 ≤ rightExt Q := rightExt_nonneg Q
  rw [span_eq_right_sub_left]
  rcases le_total tL tR with hLR | hRL
  · have h1 := γ.abs_pos_le h0L
    have h2 := γ.unit_speed tR tL h0R h0L
    have h3 := γ.unit_speed (closedOpt Q) tR hvalid.1.1 h0R
    rw [htL3, hiL, abs_of_nonpos hL] at h1
    rw [htR3, htL3, hiR, hiL, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h2
    rw [hvalid.2, htR3, hiR, zero_sub, abs_neg, abs_of_nonneg hR,
      abs_of_nonneg (by linarith)] at h3
    linarith
  · have h1 := γ.abs_pos_le h0R
    have h2 := γ.unit_speed tL tR h0L h0R
    have h3 := γ.unit_speed (closedOpt Q) tL hvalid.1.1 h0L
    rw [htR3, hiR, abs_of_nonneg hR] at h1
    rw [htL3, htR3, hiL, hiR, abs_sub_comm (leftExt Q), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)] at h2
    rw [hvalid.2, htL3, hiL, zero_sub, abs_neg, abs_of_nonpos hL,
      abs_of_nonneg (by linarith)] at h3
    linarith

public theorem min_sweep_le_openValid {n : ℕ} {Q : Instance n} {γ : Trajectory} {T : ℝ}
    (hvalid : IsOpenValid Q γ T) :
    min (2 * |leftExt Q| + |rightExt Q|) (2 * |rightExt Q| + |leftExt Q|) ≤ T := by
  obtain ⟨iL, hiL⟩ := exists_eq_leftExt Q
  obtain ⟨iR, hiR⟩ := exists_eq_rightExt Q
  rcases hvalid.2 iL with ⟨tL, htL1, htL2, htL3⟩
  rcases hvalid.2 iR with ⟨tR, htR1, htR2, htR3⟩
  have h0L : 0 ≤ tL := (Q.req iL).rel_nonneg.trans htL1
  have h0R : 0 ≤ tR := (Q.req iR).rel_nonneg.trans htR1
  have hL : leftExt Q ≤ 0 := leftExt_nonpos Q
  have hR : 0 ≤ rightExt Q := rightExt_nonneg Q
  rcases le_total tL tR with hLR | hRL
  · have h1 := γ.abs_pos_le h0L
    have h2 := γ.unit_speed tR tL h0R h0L
    rw [htL3, hiL, abs_of_nonpos hL] at h1
    rw [htR3, htL3, hiR, hiL, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h2
    have hsum : 2 * |leftExt Q| + |rightExt Q| ≤ T := by
      rw [abs_of_nonpos hL, abs_of_nonneg hR]; linarith
    exact (min_le_left _ _).trans hsum
  · have h1 := γ.abs_pos_le h0R
    have h2 := γ.unit_speed tL tR h0L h0R
    rw [htR3, hiR, abs_of_nonneg hR] at h1
    rw [htL3, htR3, hiL, hiR, abs_sub_comm (leftExt Q), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)] at h2
    have hsum : 2 * |rightExt Q| + |leftExt Q| ≤ T := by
      rw [abs_of_nonpos hL, abs_of_nonneg hR]; linarith
    exact (min_le_right _ _).trans hsum

public theorem min_sweep_le_openOpt {n : ℕ} (Q : Instance n) :
    min (2 * |leftExt Q| + |rightExt Q|) (2 * |rightExt Q| + |leftExt Q|) ≤ openOpt Q := by
  rcases exists_openOpt_traj Q with ⟨γ, _, hvalid, _, _⟩
  exact min_sweep_le_openValid hvalid

public theorem span_le_openOpt {n : ℕ} (Q : Instance n) : span Q ≤ openOpt Q := by
  have h := min_sweep_le_openOpt Q
  unfold span
  have h1 : |leftExt Q| + |rightExt Q| ≤ 2 * |leftExt Q| + |rightExt Q| := by
    linarith [abs_nonneg (leftExt Q)]
  have h2 : |leftExt Q| + |rightExt Q| ≤ 2 * |rightExt Q| + |leftExt Q| := by
    linarith [abs_nonneg (rightExt Q)]
  exact (le_min h1 h2).trans h

public theorem openOpt_final_decomp {n : ℕ} {Q : Instance n} {f : Fin (n + 1)}
    (hf : IsOptFinalReq Q f) :
    (2 * |rightExt Q| + |leftExt Q| + ((Q.req f).pos - leftExt Q) ≤ openOpt Q) ∨
    (2 * |leftExt Q| + |rightExt Q| + (rightExt Q - (Q.req f).pos) ≤ openOpt Q) := by
  rcases hf with ⟨γ, hvalid, hpos, _⟩
  obtain ⟨iL, hiL⟩ := exists_eq_leftExt Q
  obtain ⟨iR, hiR⟩ := exists_eq_rightExt Q
  rcases hvalid.2 iL with ⟨tL, htL1, htL2, htL3⟩
  rcases hvalid.2 iR with ⟨tR, htR1, htR2, htR3⟩
  have h0L : 0 ≤ tL := (Q.req iL).rel_nonneg.trans htL1
  have h0R : 0 ≤ tR := (Q.req iR).rel_nonneg.trans htR1
  have hL : leftExt Q ≤ 0 := leftExt_nonpos Q
  have hR : 0 ≤ rightExt Q := rightExt_nonneg Q
  have hfL : leftExt Q ≤ (Q.req f).pos := leftExt_le Q f
  have hfR : (Q.req f).pos ≤ rightExt Q := le_rightExt Q f
  rcases le_total tR tL with hRL | hLR
  · left
    have h1 := γ.abs_pos_le h0R
    have h2 := γ.unit_speed tL tR h0L h0R
    have h3 := γ.unit_speed (openOpt Q) tL hvalid.1 h0L
    rw [htR3, hiR, abs_of_nonneg hR] at h1
    rw [htL3, htR3, hiL, hiR, abs_sub_comm (leftExt Q), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)] at h2
    rw [hpos, htL3, hiL, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h3
    rw [abs_of_nonpos hL, abs_of_nonneg hR]
    linarith
  · right
    have h1 := γ.abs_pos_le h0L
    have h2 := γ.unit_speed tR tL h0R h0L
    have h3 := γ.unit_speed (openOpt Q) tR hvalid.1 h0R
    rw [htL3, hiL, abs_of_nonpos hL] at h1
    rw [htR3, htL3, hiR, hiL, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h2
    rw [hpos, htR3, hiR, abs_sub_comm (Q.req f).pos, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)] at h3
    rw [abs_of_nonpos hL, abs_of_nonneg hR]
    linarith

public theorem rel_add_dist_le_openOpt {n : ℕ} {Q : Instance n} {f : Fin (n + 1)}
    (hf : IsOptFinalReq Q f) (i : Fin (n + 1)) :
    (Q.req i).rel + |(Q.req i).pos - (Q.req f).pos| ≤ openOpt Q := by
  rcases hf with ⟨γ, hvalid, hpos, _⟩
  rcases hvalid.2 i with ⟨s, hs1, hs2, hs3⟩
  have hlip := γ.unit_speed (openOpt Q) s hvalid.1 ((Q.req i).rel_nonneg.trans hs1)
  rw [hpos, hs3, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs2)] at hlip
  linarith

end

end Papers.arxiv_2206_00655
