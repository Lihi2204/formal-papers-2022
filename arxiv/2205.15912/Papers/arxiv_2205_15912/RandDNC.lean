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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2205_15912.Defs

import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Program Calculus and Theorem `Randomised DNC` (`arXiv:2205.15912`)

This module formalizes the operational cost calculus for `RandProg` (including Wald's identity
for Las Vegas `repeatUntil` loops) and Appendix A's Theorem `Randomised DNC` (L609–L614) of
*Efficient Algorithms for Sorting in Trees* (`arXiv:2205.15912`), entirely under standard Lean
axioms:

- **Operational calculus for `RandProg`**: `evalDist_ofFreeM`, `expectedTime_ofFreeM`,
  `evalDist_bind`, `mem_support_evalDist_bind`, `evalDist_bind_none_eq_zero`,
  `expectedTime_bind`, `expectedTime_bind_le`, `evalDist_repeatUntil_none_eq_zero`,
  `mem_support_evalDist_repeatUntil`, and Wald's identity (`expectedTime_repeatUntil_le`).
- **Theorem `randomised_dnc_ennreal` / `randomised_dnc` (Appendix A, L609–L614)**: expected
  `O(f(n) log n)` worst-case complexity for randomized divide-and-conquer recurrences with
  superadditive `f` and constant shrinking factor `0 < c < 1`.
-/

public section

namespace Papers.arxiv_2205_15912

open scoped ENNReal
open Cslib Cslib.Probability.PMF

/-! ## 1. Operational Calculus and Wald Identity for `RandProg` -/

section RandProgCalculus

/-- Auxiliary cost weight on `Option (β × ℕ × ℕ)` extracting the time coordinate (`⊤` on `none`). -/
private def optTimeWeight {β : Type} : Option (β × ℕ × ℕ) → ℝ≥0∞
  | none => ⊤
  | some (_, _, t) => (t : ℝ≥0∞)

private theorem pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    PMF.map f (PMF.pure a) = PMF.pure (f a) := by
  ext b
  rw [PMF.map_apply, tsum_eq_single a]
  · simp [PMF.pure_apply]
  · intro x hx; simp [PMF.pure_apply, hx]

private theorem expectedTime_eq_tsum_optTimeWeight {α β : Type} (O : α → α → CompResult)
    (p : RandProg α β) :
    expectedTime O p = ∑' x, evalDist O p x * optTimeWeight x := rfl

private theorem tsum_map_shift_optTimeWeight {β : Type} (μ : PMF (Option (β × ℕ × ℕ)))
    (dq dt : ℕ) :
    (∑' x, (PMF.map (Option.map fun (p : β × ℕ × ℕ) ↦ (p.1, dq + p.2.1, dt + p.2.2)) μ) x *
      optTimeWeight x) =
    (dt : ℝ≥0∞) + ∑' x, μ x * optTimeWeight x := by
  rw [tsum_map_mul]
  have hterm : ∀ x : Option (β × ℕ × ℕ),
      μ x * optTimeWeight (Option.map (fun p : β × ℕ × ℕ ↦ (p.1, dq + p.2.1, dt + p.2.2)) x) =
      μ x * (dt : ℝ≥0∞) + μ x * optTimeWeight x := by
    intro x
    cases x with
    | none =>
      simp only [Option.map_none, optTimeWeight]
      by_cases h0 : μ none = 0
      · simp [h0]
      · rw [ENNReal.mul_top h0, add_top]
    | some p =>
      simp only [Option.map_some, optTimeWeight, Nat.cast_add, mul_add]
  simp_rw [hterm]
  rw [tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

private theorem tsum_map_shift_right_optTimeWeight {β : Type} (μ : PMF (Option (β × ℕ × ℕ)))
    (dq dt : ℕ) :
    (∑' x, (PMF.map (Option.map fun (p : β × ℕ × ℕ) ↦ (p.1, p.2.1 + dq, p.2.2 + dt)) μ) x *
      optTimeWeight x) =
    (dt : ℝ≥0∞) + ∑' x, μ x * optTimeWeight x := by
  have heq : (fun p : β × ℕ × ℕ ↦ (p.1, p.2.1 + dq, p.2.2 + dt)) =
      (fun p : β × ℕ × ℕ ↦ (p.1, dq + p.2.1, dt + p.2.2)) := by
    funext p
    simp [Nat.add_comm]
  rw [heq]
  exact tsum_map_shift_optTimeWeight μ dq dt

/-- `evalDist` of `pure` never diverges. -/
theorem evalDist_pure_none_eq_zero {α β : Type} (O : α → α → CompResult) (x : β) :
    evalDist O (.pure x) none = 0 := by
  rw [evalDist_pure]
  simp [PMF.pure_apply]

/-- `evalDist` of `cmp` vanishes on `none` iff the continuation does. -/
theorem evalDist_cmp_none_eq_zero {α β : Type} (O : α → α → CompResult) (a b : α)
    (k : CompResult → RandProg α β) (hk : evalDist O (k (O a b)) none = 0) :
    evalDist O (.cmp a b k) none = 0 := by
  rw [evalDist_cmp, PMF.map_apply, tsum_eq_zero_iff]
  intro y
  cases y with
  | none => simp [hk]
  | some _ => simp

/-- `evalDist` of `tick` vanishes on `none` iff the continuation does. -/
theorem evalDist_tick_none_eq_zero {α β : Type} (O : α → α → CompResult) (k : RandProg α β)
    (hk : evalDist O k none = 0) :
    evalDist O (.tick k) none = 0 := by
  rw [evalDist_tick, PMF.map_apply, tsum_eq_zero_iff]
  intro y
  cases y with
  | none => simp [hk]
  | some _ => simp

/-- `evalDist` of `sample` vanishes on `none` if every supported branch terminates. -/
theorem evalDist_sample_none_eq_zero {α γ β : Type} (O : α → α → CompResult) (d : PMF γ)
    (k : γ → RandProg α β) (hk : ∀ r ∈ d.support, evalDist O (k r) none = 0) :
    evalDist O (.sample d k) none = 0 := by
  rw [evalDist_sample, PMF.bind_apply, tsum_eq_zero_iff]
  intro r
  by_cases h0 : d r = 0
  · simp [h0]
  · have hkr := hk r ((PMF.mem_support_iff d r).mpr h0)
    have hmap : PMF.map (Option.map fun (p : β × ℕ × ℕ) ↦ (p.1, p.2.1, p.2.2 + 1))
        (evalDist O (k r)) none = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro y
      cases y with
      | none => simp [hkr]
      | some _ => simp
    simp [hmap]

/-- Support characterization for `RandProg.sample`. -/
theorem mem_support_evalDist_sample {α γ β : Type} (O : α → α → CompResult) (d : PMF γ)
    (k : γ → RandProg α β) {b : β} {q t : ℕ}
    (h : some (b, q, t) ∈ (evalDist O (.sample d k)).support) :
    ∃ (r : γ) (t₀ : ℕ), r ∈ d.support ∧
      some (b, q, t₀) ∈ (evalDist O (k r)).support ∧ t = t₀ + 1 := by
  rw [evalDist_sample, PMF.mem_support_bind_iff] at h
  rcases h with ⟨r, hr, hmap⟩
  rw [PMF.mem_support_map_iff] at hmap
  rcases hmap with ⟨y, hy, hEq⟩
  cases y with
  | none => simp at hEq
  | some p =>
    rcases p with ⟨b₀, q₀, t₀⟩
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl, rfl⟩
    exact ⟨r, t₀, hr, hy, rfl⟩

@[simp] theorem expectedTime_pure {α β : Type} (O : α → α → CompResult) (x : β) :
    expectedTime O (.pure x) = 0 := by
  rw [expectedTime_eq_tsum_optTimeWeight, evalDist_pure]
  rw [tsum_eq_single (some (x, 0, 0))]
  · simp [optTimeWeight]
  · intro y hy; simp [PMF.pure_apply, hy]

@[simp] theorem expectedTime_cmp {α β : Type} (O : α → α → CompResult) (a b : α)
    (k : CompResult → RandProg α β) :
    expectedTime O (.cmp a b k) = 1 + expectedTime O (k (O a b)) := by
  rw [expectedTime_eq_tsum_optTimeWeight, evalDist_cmp, expectedTime_eq_tsum_optTimeWeight]
  simpa only [Nat.cast_one] using
    tsum_map_shift_right_optTimeWeight (evalDist O (k (O a b))) 1 1

@[simp] theorem expectedTime_tick {α β : Type} (O : α → α → CompResult) (k : RandProg α β) :
    expectedTime O (.tick k) = 1 + expectedTime O k := by
  rw [expectedTime_eq_tsum_optTimeWeight, evalDist_tick, expectedTime_eq_tsum_optTimeWeight]
  simpa only [Nat.cast_one, add_zero] using tsum_map_shift_right_optTimeWeight (evalDist O k) 0 1

@[simp] theorem expectedTime_sample {α γ β : Type} (O : α → α → CompResult) (d : PMF γ)
    (k : γ → RandProg α β) :
    expectedTime O (.sample d k) = 1 + ∑' r : γ, d r * expectedTime O (k r) := by
  rw [expectedTime_eq_tsum_optTimeWeight, evalDist_sample, tsum_bind_mul]
  have hinner : ∀ r : γ,
      (∑' x, (PMF.map (Option.map fun (p : β × ℕ × ℕ) ↦ (p.1, p.2.1, p.2.2 + 1))
        (evalDist O (k r))) x * optTimeWeight x) = 1 + expectedTime O (k r) := by
    intro r
    rw [expectedTime_eq_tsum_optTimeWeight]
    simpa only [Nat.cast_one, add_zero] using
      tsum_map_shift_right_optTimeWeight (evalDist O (k r)) 0 1
  simp_rw [hinner, mul_add, mul_one]
  rw [tsum_add, d.tsum_coe]

/-- Exact distribution of a lifted deterministic `FreeM (TimedCompQuery α)` program. -/
theorem evalDist_ofFreeM {α β : Type} (O : α → α → CompResult) (p : FreeM (TimedCompQuery α) β) :
    evalDist O (.ofFreeM p) =
      PMF.pure (some (p.eval (TimedCompQuery.oracleOf O),
        timedQueryCount O p, timedTimeCost O p)) := by
  induction p with
  | pure x =>
    change evalDist O (.pure x) = _
    rw [evalDist_pure, timedQueryCount_pure, timedTimeCost_pure]
    rfl
  | lift_bind op cont ih =>
    cases op with
    | cmp a b =>
      change evalDist O (.cmp a b fun r ↦ .ofFreeM (cont r)) = _
      rw [evalDist_cmp, ih (O a b), pmf_map_pure]
      have hbind : (FreeM.lift (TimedCompQuery.cmp a b)).bind cont =
          TimedCompQuery.ask a b >>= cont := rfl
      rw [hbind, FreeM.eval_bind, eval_ask, timedQueryCount_bind, timedQueryCount_ask, eval_ask,
        timedTimeCost_bind, timedTimeCost_ask, eval_ask]
      simp [add_comm]
    | tick =>
      change evalDist O (.tick (.ofFreeM (cont PUnit.unit))) = _
      rw [evalDist_tick, ih PUnit.unit, pmf_map_pure]
      have hbind : (FreeM.lift (TimedCompQuery.tick (α := α))).bind cont =
          TimedCompQuery.step >>= cont := rfl
      rw [hbind, FreeM.eval_bind, eval_step, timedQueryCount_bind, timedQueryCount_step, eval_step,
        timedTimeCost_bind, timedTimeCost_step, eval_step]
      simp [add_comm]

/-- A lifted deterministic `FreeM (TimedCompQuery α)` program never diverges. -/
theorem evalDist_ofFreeM_none_eq_zero {α β : Type} (O : α → α → CompResult)
    (p : FreeM (TimedCompQuery α) β) :
    evalDist O (.ofFreeM p) none = 0 := by
  rw [evalDist_ofFreeM]
  simp [PMF.pure_apply]

/-- Support characterization for a lifted deterministic program. -/
theorem mem_support_evalDist_ofFreeM {α β : Type} (O : α → α → CompResult)
    (p : FreeM (TimedCompQuery α) β) {b : β} {q t : ℕ}
    (h : some (b, q, t) ∈ (evalDist O (.ofFreeM p)).support) :
    b = p.eval (TimedCompQuery.oracleOf O) ∧
      q = timedQueryCount O p ∧ t = timedTimeCost O p := by
  rw [evalDist_ofFreeM, PMF.mem_support_pure_iff] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact h

/-- Expected time of a lifted deterministic program equals its exact `timedTimeCost`. -/
theorem expectedTime_ofFreeM {α β : Type} (O : α → α → CompResult)
    (p : FreeM (TimedCompQuery α) β) :
    expectedTime O (.ofFreeM p) = (timedTimeCost O p : ℝ≥0∞) := by
  rw [expectedTime_eq_tsum_optTimeWeight, evalDist_ofFreeM]
  rw [tsum_eq_single (some (p.eval (TimedCompQuery.oracleOf O),
      timedQueryCount O p, timedTimeCost O p))]
  · simp [optTimeWeight]
  · intro y hy; simp [PMF.pure_apply, hy]

/-- Operational bind law for `evalDist`. -/
theorem evalDist_bind {α : Type} (O : α → α → CompResult) :
    ∀ {β γ : Type} (p : RandProg α β) (f : β → RandProg α γ),
      evalDist O (p.bind f) =
        PMF.bind (evalDist O p) fun res ↦
          match res with
          | none => PMF.pure none
          | some (b, q, t) =>
            PMF.map (Option.map fun (y : γ × ℕ × ℕ) ↦ (y.1, q + y.2.1, t + y.2.2))
              (evalDist O (f b))
  | _, γ, .pure x, f => by
    simp only [RandProg.bind_pure, evalDist_pure, PMF.pure_bind, zero_add]
    have hid : (Option.map fun y : γ × ℕ × ℕ ↦ (y.1, y.2.1, y.2.2)) = id := by
      funext y; cases y <;> rfl
    rw [hid, PMF.map_id]
  | _, γ, .cmp a b k, f => by
    simp only [RandProg.bind_cmp, evalDist_cmp, evalDist_bind O (k (O a b)) f, PMF.map_bind,
      PMF.bind_map]
    refine congrArg (PMF.bind (evalDist O (k (O a b)))) (funext fun res ↦ ?_)
    cases res with
    | none => simp
    | some p =>
      simp only [PMF.map_comp]
      refine congrArg (fun g ↦ PMF.map g (evalDist O (f p.1))) (funext fun y ↦ ?_)
      cases y with
      | none => rfl
      | some z => simp [add_assoc, add_left_comm, add_comm]
  | _, γ, .tick k, f => by
    simp only [RandProg.bind_tick, evalDist_tick, evalDist_bind O k f, PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind (evalDist O k)) (funext fun res ↦ ?_)
    cases res with
    | none => simp
    | some p =>
      simp only [PMF.map_comp]
      refine congrArg (fun g ↦ PMF.map g (evalDist O (f p.1))) (funext fun y ↦ ?_)
      cases y with
      | none => rfl
      | some z => simp [add_assoc, add_left_comm, add_comm]
  | _, γ, .sample d k, f => by
    simp only [RandProg.bind_sample, evalDist_sample, PMF.bind_bind]
    refine congrArg (PMF.bind d) (funext fun r ↦ ?_)
    rw [evalDist_bind O (k r) f, PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind (evalDist O (k r))) (funext fun res ↦ ?_)
    cases res with
    | none => simp
    | some p =>
      simp only [PMF.map_comp]
      refine congrArg (fun g ↦ PMF.map g (evalDist O (f p.1))) (funext fun y ↦ ?_)
      cases y with
      | none => rfl
      | some z => simp [add_assoc, add_left_comm, add_comm]
  | _, γ, .repeatUntil body k, f => by
    simp only [RandProg.bind_repeatUntil, evalDist_repeatUntil, PMF.bind_bind]
    refine congrArg (PMF.bind (repeatUntilDist (evalDist O body))) (funext fun res ↦ ?_)
    cases res with
    | none => simp [PMF.pure_bind]
    | some p =>
      rcases p with ⟨b, q, t⟩
      dsimp only
      rw [evalDist_bind O (k b) f, PMF.map_bind, PMF.bind_map]
      refine congrArg (PMF.bind (evalDist O (k b))) (funext fun res₂ ↦ ?_)
      cases res₂ with
      | none => simp
      | some p₂ =>
        simp only [PMF.map_comp]
        refine congrArg (fun g ↦ PMF.map g (evalDist O (f p₂.1))) (funext fun y ↦ ?_)
        cases y with
        | none => rfl
        | some z => simp [add_assoc]

/-- Support characterization for `RandProg.bind`. -/
theorem mem_support_evalDist_bind {α β γ : Type} (O : α → α → CompResult)
    (p : RandProg α β) (f : β → RandProg α γ) {c : γ} {q t : ℕ}
    (h : some (c, q, t) ∈ (evalDist O (p.bind f)).support) :
    ∃ (b : β) (q₁ t₁ q₂ t₂ : ℕ),
      some (b, q₁, t₁) ∈ (evalDist O p).support ∧
      some (c, q₂, t₂) ∈ (evalDist O (f b)).support ∧
      q = q₁ + q₂ ∧ t = t₁ + t₂ := by
  rw [evalDist_bind, PMF.mem_support_bind_iff] at h
  rcases h with ⟨res, hres, hcont⟩
  cases res with
  | none => simp at hcont
  | some p₁ =>
    rcases p₁ with ⟨b, q₁, t₁⟩
    rw [PMF.mem_support_map_iff] at hcont
    rcases hcont with ⟨y, hy, hEq⟩
    cases y with
    | none => simp at hEq
    | some p₂ =>
      rcases p₂ with ⟨c₂, q₂, t₂⟩
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      exact ⟨b, q₁, t₁, q₂, t₂, hres, hy, rfl, rfl⟩

/-- `evalDist` on `none` for `p.bind f` vanishes if neither `p` nor any reachable `f b` diverges. -/
theorem evalDist_bind_none_eq_zero {α β γ : Type} (O : α → α → CompResult)
    (p : RandProg α β) (f : β → RandProg α γ)
    (hp : evalDist O p none = 0)
    (hf : ∀ b q t, some (b, q, t) ∈ (evalDist O p).support → evalDist O (f b) none = 0) :
    evalDist O (p.bind f) none = 0 := by
  rw [evalDist_bind, PMF.bind_apply, tsum_eq_zero_iff]
  intro res
  cases res with
  | none => simp [hp]
  | some p₁ =>
    rcases p₁ with ⟨b, q, t⟩
    by_cases h0 : evalDist O p (some (b, q, t)) = 0
    · simp [h0]
    · have hfb := hf b q t ((PMF.mem_support_iff _ _).mpr h0)
      have hmap : PMF.map (Option.map fun y : γ × ℕ × ℕ ↦ (y.1, q + y.2.1, t + y.2.2))
          (evalDist O (f b)) none = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro y
        cases y with
        | none => simp [hfb]
        | some z => simp
      simp [hmap]

/-- Exact expected-time law for `RandProg.bind`. -/
theorem expectedTime_bind {α β γ : Type} (O : α → α → CompResult)
    (p : RandProg α β) (f : β → RandProg α γ) :
    expectedTime O (p.bind f) =
      expectedTime O p + ∑' res : Option (β × ℕ × ℕ), evalDist O p res *
        match res with
        | none => ⊤
        | some (b, _, _) => expectedTime O (f b) := by
  rw [expectedTime_eq_tsum_optTimeWeight, evalDist_bind, tsum_bind_mul]
  have hinner : ∀ res : Option (β × ℕ × ℕ),
      evalDist O p res *
        (∑' x : Option (γ × ℕ × ℕ), (match res with
          | none => PMF.pure none
          | some (b, q, t) =>
            PMF.map (Option.map fun (y : γ × ℕ × ℕ) ↦ (y.1, q + y.2.1, t + y.2.2))
              (evalDist O (f b))) x * optTimeWeight x) =
      evalDist O p res * optTimeWeight res +
      evalDist O p res * match res with
        | none => ⊤
        | some (b, _, _) => expectedTime O (f b) := by
    intro res
    cases res with
    | none =>
      have h1 : (∑' x : Option (γ × ℕ × ℕ), (PMF.pure none) x * optTimeWeight x) = ⊤ := by
        rw [tsum_eq_single none]
        · simp [optTimeWeight]
        · intro y hy; simp [PMF.pure_apply, hy]
      rw [h1]
      by_cases h0 : evalDist O p none = 0
      · simp [h0]
      · simp only [optTimeWeight]
        rw [ENNReal.mul_top h0, top_add]
    | some p₁ =>
      rcases p₁ with ⟨b, q, t⟩
      rw [tsum_map_shift_optTimeWeight, mul_add]
      rfl
  trans (∑' res : Option (β × ℕ × ℕ),
      (evalDist O p res * optTimeWeight res +
        evalDist O p res * match res with
          | none => ⊤
          | some (b, _, _) => expectedTime O (f b)))
  · exact tsum_congr hinner
  · rw [tsum_add]; rfl

/-- Additive expected-time bound for `RandProg.bind`. -/
theorem expectedTime_bind_le {α β γ : Type} (O : α → α → CompResult)
    (p : RandProg α β) (f : β → RandProg α γ) {B₁ B₂ : ℝ≥0∞}
    (hp_none : evalDist O p none = 0)
    (hp : expectedTime O p ≤ B₁)
    (hf : ∀ b q t, some (b, q, t) ∈ (evalDist O p).support → expectedTime O (f b) ≤ B₂) :
    expectedTime O (p.bind f) ≤ B₁ + B₂ := by
  rw [expectedTime_bind]
  refine add_le_add hp ?_
  calc (∑' res : Option (β × ℕ × ℕ), evalDist O p res *
        match res with | none => ⊤ | some (b, _, _) => expectedTime O (f b))
      ≤ ∑' res : Option (β × ℕ × ℕ), evalDist O p res * B₂ := by
        refine tsum_le_tsum fun res ↦ ?_
        cases res with
        | none => simp [hp_none]
        | some p₁ =>
          rcases p₁ with ⟨b, q, t⟩
          by_cases h0 : evalDist O p (some (b, q, t)) = 0
          · simp [h0]
          · exact mul_le_mul_right (hf b q t ((PMF.mem_support_iff _ _).mpr h0)) _
    _ = B₂ := by rw [ENNReal.tsum_mul_right, (evalDist O p).tsum_coe, one_mul]

/-- Every output in the support of `repeatUntilDist μ` came from a succeeding iteration of `μ`. -/
theorem exists_true_of_mem_support_repeatUntilDist {β : Type}
    (μ : PMF (Option ((β × Bool) × ℕ × ℕ))) {b : β} {q t : ℕ}
    (h : some (b, q, t) ∈ (repeatUntilDist μ).support) :
    ∃ q₀ t₀ : ℕ, some ((b, true), q₀, t₀) ∈ μ.support :=
  exists_true_of_loopTermMass_ne_zero μ
    (by simpa [PMF.mem_support_iff, repeatUntilDist_some] using h)

/-- Support characterization for `RandProg.repeatUntil`. -/
theorem mem_support_evalDist_repeatUntil {α β γ : Type} (O : α → α → CompResult)
    (body : RandProg α (β × Bool)) (k : β → RandProg α γ) {c : γ} {q t : ℕ}
    (h : some (c, q, t) ∈ (evalDist O (.repeatUntil body k)).support) :
    ∃ (b : β) (q₀ t₀ q₂ t₂ : ℕ),
      some ((b, true), q₀, t₀) ∈ (evalDist O body).support ∧
      some (c, q₂, t₂) ∈ (evalDist O (k b)).support := by
  rw [evalDist_repeatUntil, PMF.mem_support_bind_iff] at h
  rcases h with ⟨res, hres, hcont⟩
  cases res with
  | none => simp at hcont
  | some p₁ =>
    rcases p₁ with ⟨b, q₁, t₁⟩
    obtain ⟨q₀, t₀, hsup⟩ := exists_true_of_mem_support_repeatUntilDist _ hres
    rw [PMF.mem_support_map_iff] at hcont
    rcases hcont with ⟨y, hy, hEq⟩
    cases y with
    | none => simp at hEq
    | some p₂ =>
      rcases p₂ with ⟨c₂, q₂, t₂⟩
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, _, _⟩
      exact ⟨b, q₀, t₀, q₂, t₂, hsup, hy⟩

/-- Helper geometric series identity in `ℝ≥0∞`: `∑' k, (k + 1) * r ^ k = (1 - r)⁻¹ * (1 - r)⁻¹`. -/
private theorem tsum_succ_mul_pow_eq (r : ℝ≥0∞) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * r ^ n) = (1 - r)⁻¹ * (1 - r)⁻¹ := by
  have hconv : (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), r ^ k * r ^ (n - k)) =
      (∑' k : ℕ, r ^ k) * (∑' j : ℕ, r ^ j) := by
    have hsplit : ∀ n : ℕ,
        (∑ k ∈ Finset.range (n + 1), r ^ k * r ^ (n - k)) =
          ∑' k : ℕ, if k ≤ n then r ^ k * r ^ (n - k) else 0 := by
      intro n
      rw [tsum_eq_sum (s := Finset.range (n + 1))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      · intro k hk
        exact ite_eq_right fun hle ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    simp_rw [hsplit]
    rw [tsum_comm]
    have hinner : ∀ k : ℕ,
        (∑' n : ℕ, if k ≤ n then r ^ k * r ^ (n - k) else 0) = r ^ k * ∑' j : ℕ, r ^ j := by
      intro k
      rw [← ENNReal.tsum_mul_left]
      refine tsum_eq_tsum_of_ne_zero_bij (fun (j : Function.support (fun j ↦ r ^ k * r ^ j)) ↦
        k + j.1) ?_ ?_ ?_
      · intro a b hab; exact Subtype.ext (Nat.add_left_cancel hab)
      · intro n hn
        simp only [Function.mem_support, ne_eq] at hn
        have hkn : k ≤ n := by by_contra h; exact hn (ite_eq_right h)
        refine ⟨⟨n - k, ?_⟩, ?_⟩
        · simp only [Function.mem_support, ne_eq]; rwa [ite_eq_left hkn] at hn
        · dsimp only; omega
      · intro j; simp
    simp_rw [hinner, ENNReal.tsum_mul_right]
  have hterm : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), r ^ k * r ^ (n - k)) = ((n + 1 : ℕ) : ℝ≥0∞) * r ^ n := by
    intro n
    have heq : ∀ k ∈ Finset.range (n + 1), r ^ k * r ^ (n - k) = r ^ n := by
      intro k hk
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp_rw [hterm, ENNReal.tsum_geometric] at hconv
  exact hconv

/-- Splitting off the `m = 0` term of an `ℝ≥0∞` series over `ℕ`. -/
private theorem tsum_nat_eq_zero_add (f : ℕ → ℝ≥0∞) :
    (∑' m : ℕ, f m) = f 0 + ∑' m : ℕ, f (m + 1) := by
  let e : Option ℕ ≃ ℕ :=
    { toFun := fun | none => 0 | some n => n + 1
      invFun := fun | 0 => none | n + 1 => some n
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun n ↦ by cases n <;> rfl }
  rw [← e.tsum_eq, Cslib.Probability.tsum_option_eq]
  rfl

/-- **Wald's identity for `repeatUntilDist`**: if one iteration never diverges (`μ none = 0`)
and succeeds with probability `pSucc = loopSuccProb μ ≠ 0`, then the expected total time of
the loop equals `(one-iteration expected time) / pSucc`. -/
private theorem expectedTime_repeatUntilDist {β : Type} (μ : PMF (Option ((β × Bool) × ℕ × ℕ)))
    (hnone : μ none = 0) (hs : loopSuccProb μ ≠ 0) :
    (∑' x : Option (β × ℕ × ℕ), repeatUntilDist μ x * optTimeWeight x) =
      (∑' y : Option ((β × Bool) × ℕ × ℕ), μ y * optTimeWeight y) / loopSuccProb μ := by
  have heq : loopFailProb μ + loopSuccProb μ = 1 := by
    have h := loopFailProb_add_loopSuccProb_eq μ
    simpa [hnone] using h
  have hf_lt : loopFailProb μ < 1 := by
    by_contra hge
    push Not at hge
    have h1 : 1 + loopSuccProb μ ≤ 1 := by
      calc 1 + loopSuccProb μ ≤ loopFailProb μ + loopSuccProb μ := add_le_add_left hge _
        _ = 1 := heq
    exact absurd h1 (not_le_of_gt (ENNReal.lt_add_right ENNReal.one_ne_top hs))
  have hsub : 1 - loopFailProb μ = loopSuccProb μ := by
    rw [← heq, add_comm, ENNReal.add_sub_cancel_right (ne_top_of_lt hf_lt)]
  have hs_ne_top : loopSuccProb μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_add_self heq.le)
  set EF : ℝ≥0∞ := ∑' q : ℕ, ∑' t : ℕ, loopFailW μ q t * (t : ℝ≥0∞)
  set ES : ℝ≥0∞ := ∑' b : β, ∑' q : ℕ, ∑' t : ℕ, loopSuccW μ b q t * (t : ℝ≥0∞)
  have hbody : (∑' y : Option ((β × Bool) × ℕ × ℕ), μ y * optTimeWeight y) = EF + ES := by
    rw [Cslib.Probability.tsum_option_eq, hnone, zero_mul, zero_add, tsum_prod', tsum_prod']
    have hsplit : ∀ b : β,
        (∑' fl : Bool, ∑' p : ℕ × ℕ, μ (some ((b, fl), p)) * (p.2 : ℝ≥0∞)) =
          (∑' q : ℕ, ∑' t : ℕ, μ (some ((b, false), q, t)) * (t : ℝ≥0∞)) +
          (∑' q : ℕ, ∑' t : ℕ, μ (some ((b, true), q, t)) * (t : ℝ≥0∞)) := by
      intro b
      rw [tsum_bool]
      simp only [tsum_prod']
    simp only [optTimeWeight]
    simp_rw [hsplit]
    rw [tsum_add]
    congr 1
    calc (∑' a : β, ∑' q : ℕ, ∑' t : ℕ, μ (some ((a, false), q, t)) * (t : ℝ≥0∞))
        = ∑' q : ℕ, ∑' a : β, ∑' t : ℕ, μ (some ((a, false), q, t)) * (t : ℝ≥0∞) := tsum_comm
      _ = ∑' q : ℕ, ∑' t : ℕ, ∑' a : β, μ (some ((a, false), q, t)) * (t : ℝ≥0∞) :=
          tsum_congr fun _ ↦ tsum_comm
      _ = EF := by
          refine tsum_congr fun q ↦ tsum_congr fun t ↦ ?_
          rw [ENNReal.tsum_mul_right]
          rfl
  rw [Cslib.Probability.tsum_option_eq, repeatUntilDist_none_eq_zero μ hnone hs, zero_mul,
    zero_add, tsum_prod']
  have hprod : (∑' b : β, ∑' p : ℕ × ℕ, repeatUntilDist μ (some (b, p)) *
        optTimeWeight (some (b, p))) =
      ∑' b : β, ∑' q : ℕ, ∑' t : ℕ, loopTermMass μ b q t * (t : ℝ≥0∞) := by
    refine tsum_congr fun b ↦ ?_
    rw [tsum_prod']
    refine tsum_congr fun q ↦ tsum_congr fun t ↦ ?_
    simp only [repeatUntilDist_some, optTimeWeight]
  rw [hprod]
  have hper_b : ∀ b : β,
      (∑' q : ℕ, ∑' t : ℕ, loopTermMass μ b q t * (t : ℝ≥0∞)) =
        (∑' m : ℕ, ((m + 1 : ℕ) : ℝ≥0∞) * loopFailProb μ ^ m) * EF *
          (∑' q : ℕ, ∑' t : ℕ, loopSuccW μ b q t) +
        (∑' m : ℕ, loopFailProb μ ^ m) *
          (∑' q : ℕ, ∑' t : ℕ, loopSuccW μ b q t * (t : ℝ≥0∞)) := by
    intro b
    have hmul_m : ∀ q t : ℕ,
        loopTermMass μ b q t * (t : ℝ≥0∞) =
          ∑' m : ℕ, (∑ q₁ ∈ Finset.range (q + 1), ∑ t₁ ∈ Finset.range (t + 1),
            loopFailConv μ m q₁ t₁ * loopSuccW μ b (q - q₁) (t - t₁)) * (t : ℝ≥0∞) :=
      fun q t ↦ loopTermMass_mul_eq μ b q t (t : ℝ≥0∞)
    simp_rw [hmul_m]
    calc (∑' q : ℕ, ∑' t : ℕ, ∑' m : ℕ,
          (∑ q₁ ∈ Finset.range (q + 1), ∑ t₁ ∈ Finset.range (t + 1),
            loopFailConv μ m q₁ t₁ * loopSuccW μ b (q - q₁) (t - t₁)) * (t : ℝ≥0∞))
        = ∑' q : ℕ, ∑' m : ℕ, ∑' t : ℕ,
          (∑ q₁ ∈ Finset.range (q + 1), ∑ t₁ ∈ Finset.range (t + 1),
            loopFailConv μ m q₁ t₁ * loopSuccW μ b (q - q₁) (t - t₁)) * (t : ℝ≥0∞) :=
          tsum_congr fun _ ↦ tsum_comm
      _ = ∑' m : ℕ, ∑' q : ℕ, ∑' t : ℕ,
          (∑ q₁ ∈ Finset.range (q + 1), ∑ t₁ ∈ Finset.range (t + 1),
            loopFailConv μ m q₁ t₁ * loopSuccW μ b (q - q₁) (t - t₁)) * (t : ℝ≥0∞) := tsum_comm
      _ = ∑' m : ℕ,
            ((∑' q₁, ∑' t₁, loopFailConv μ m q₁ t₁ * (t₁ : ℝ≥0∞)) *
              (∑' q₂, ∑' t₂, loopSuccW μ b q₂ t₂) +
            (∑' q₁, ∑' t₁, loopFailConv μ m q₁ t₁) *
              (∑' q₂, ∑' t₂, loopSuccW μ b q₂ t₂ * (t₂ : ℝ≥0∞))) :=
          tsum_congr fun m ↦ tsum_range_conv2_mul_snd (loopFailConv μ m) (loopSuccW μ b)
      _ = (∑' m : ℕ, (∑' q₁, ∑' t₁, loopFailConv μ m q₁ t₁ * (t₁ : ℝ≥0∞)) *
            (∑' q₂, ∑' t₂, loopSuccW μ b q₂ t₂)) +
          (∑' m : ℕ, loopFailProb μ ^ m *
            (∑' q₂, ∑' t₂, loopSuccW μ b q₂ t₂ * (t₂ : ℝ≥0∞))) := by
          rw [tsum_add]
          congr 1
          refine tsum_congr fun m ↦ by rw [tsum_loopFailConv]
      _ = _ := by
          congr 1
          · rw [ENNReal.tsum_mul_right,
              tsum_nat_eq_zero_add (fun m ↦ ∑' q₁, ∑' t₁, loopFailConv μ m q₁ t₁ * (t₁ : ℝ≥0∞))]
            simp only [tsum_loopFailConv_mul_snd, zero_add]
            rw [ENNReal.tsum_mul_right]
          · rw [ENNReal.tsum_mul_right]
  simp_rw [hper_b]
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    tsum_succ_mul_pow_eq, ENNReal.tsum_geometric, hsub, hbody, div_eq_mul_inv]
  change ((loopSuccProb μ)⁻¹ * (loopSuccProb μ)⁻¹) * EF * loopSuccProb μ +
      (loopSuccProb μ)⁻¹ * ES = (EF + ES) * (loopSuccProb μ)⁻¹
  have hcancel : (loopSuccProb μ)⁻¹ * (loopSuccProb μ)⁻¹ * EF * loopSuccProb μ =
      EF * (loopSuccProb μ)⁻¹ := by
    calc (loopSuccProb μ)⁻¹ * (loopSuccProb μ)⁻¹ * EF * loopSuccProb μ
        = EF * (loopSuccProb μ)⁻¹ * ((loopSuccProb μ)⁻¹ * loopSuccProb μ) := by ring
      _ = EF * (loopSuccProb μ)⁻¹ * 1 := by rw [ENNReal.inv_mul_cancel hs hs_ne_top]
      _ = EF * (loopSuccProb μ)⁻¹ := mul_one _
  rw [hcancel, add_mul, mul_comm (loopSuccProb μ)⁻¹ ES]

/-- **Wald's identity bound for `RandProg.repeatUntil`**: if one iteration of `body` terminates
with probability 1, succeeds with probability `≥ q > 0`, and has expected time `≤ M`, and
continuation `k b` has expected time `≤ K` for every accepted output `b`, then
`expectedTime O (.repeatUntil body k) ≤ M / q + K`. -/
theorem expectedTime_repeatUntil_le {α β γ : Type} (O : α → α → CompResult)
    (body : RandProg α (β × Bool)) (k : β → RandProg α γ) {q M K : ℝ≥0∞}
    (hnone : evalDist O body none = 0) (hq0 : q ≠ 0) (hq : q ≤ loopSuccProb (evalDist O body))
    (hM : expectedTime O body ≤ M)
    (hK : ∀ b q₀ t₀, some ((b, true), q₀, t₀) ∈ (evalDist O body).support →
      expectedTime O (k b) ≤ K) :
    expectedTime O (.repeatUntil body k) ≤ M / q + K := by
  have hs : loopSuccProb (evalDist O body) ≠ 0 :=
    fun h0 ↦ hq0 (le_antisymm (h0 ▸ hq) bot_le)
  have hrep_none : repeatUntilDist (evalDist O body) none = 0 :=
    repeatUntilDist_none_eq_zero _ hnone hs
  rw [expectedTime_eq_tsum_optTimeWeight, evalDist_repeatUntil, tsum_bind_mul]
  have hterm : ∀ res : Option (β × ℕ × ℕ),
      repeatUntilDist (evalDist O body) res *
        (∑' x : Option (γ × ℕ × ℕ), (match res with
          | none => PMF.pure none
          | some (b, q₁, t₁) =>
            PMF.map (Option.map fun (y : γ × ℕ × ℕ) ↦ (y.1, q₁ + y.2.1, t₁ + y.2.2))
              (evalDist O (k b))) x * optTimeWeight x) ≤
      repeatUntilDist (evalDist O body) res * optTimeWeight res +
      repeatUntilDist (evalDist O body) res * K := by
    intro res
    cases res with
    | none => simp [hrep_none]
    | some p₁ =>
      rcases p₁ with ⟨b, q₁, t₁⟩
      by_cases h0 : repeatUntilDist (evalDist O body) (some (b, q₁, t₁)) = 0
      · simp [h0]
      · rw [tsum_map_shift_optTimeWeight, mul_add]
        have ⟨q₀, t₀, hsup⟩ :=
          exists_true_of_mem_support_repeatUntilDist _ ((PMF.mem_support_iff _ _).mpr h0)
        exact add_le_add le_rfl (mul_le_mul_right (hK b q₀ t₀ hsup) _)
  calc (∑' res, repeatUntilDist (evalDist O body) res *
        (∑' x : Option (γ × ℕ × ℕ), (match res with
          | none => PMF.pure none
          | some (b, q₁, t₁) =>
            PMF.map (Option.map fun (y : γ × ℕ × ℕ) ↦ (y.1, q₁ + y.2.1, t₁ + y.2.2))
              (evalDist O (k b))) x * optTimeWeight x))
      ≤ ∑' res, (repeatUntilDist (evalDist O body) res * optTimeWeight res +
          repeatUntilDist (evalDist O body) res * K) := tsum_le_tsum hterm
    _ = (∑' res, repeatUntilDist (evalDist O body) res * optTimeWeight res) +
        (∑' res, repeatUntilDist (evalDist O body) res * K) := tsum_add
    _ = expectedTime O body / loopSuccProb (evalDist O body) + K := by
        rw [expectedTime_repeatUntilDist _ hnone hs, ENNReal.tsum_mul_right,
          (repeatUntilDist (evalDist O body)).tsum_coe, one_mul]
        rfl
    _ ≤ M / q + K := add_le_add (ENNReal.div_le_div hM hq) le_rfl

/-- Termination of `repeatUntil` when `body` terminates with positive success probability and
`k` terminates on all accepted outputs. -/
theorem evalDist_repeatUntil_none_eq_zero {α β γ : Type} (O : α → α → CompResult)
    (body : RandProg α (β × Bool)) (k : β → RandProg α γ)
    (hnone : evalDist O body none = 0) (hs : loopSuccProb (evalDist O body) ≠ 0)
    (hk : ∀ b q₀ t₀, some ((b, true), q₀, t₀) ∈ (evalDist O body).support →
      evalDist O (k b) none = 0) :
    evalDist O (.repeatUntil body k) none = 0 := by
  have hrep_none := repeatUntilDist_none_eq_zero _ hnone hs
  rw [evalDist_repeatUntil, PMF.bind_apply, tsum_eq_zero_iff]
  intro res
  cases res with
  | none => simp [hrep_none]
  | some p₁ =>
    rcases p₁ with ⟨b, q₁, t₁⟩
    by_cases h0 : repeatUntilDist (evalDist O body) (some (b, q₁, t₁)) = 0
    · simp [h0]
    · have ⟨q₀, t₀, hsup⟩ :=
        exists_true_of_mem_support_repeatUntilDist _ ((PMF.mem_support_iff _ _).mpr h0)
      have hkb := hk b q₀ t₀ hsup
      have hmap : PMF.map (Option.map fun y : γ × ℕ × ℕ ↦ (y.1, q₁ + y.2.1, t₁ + y.2.2))
          (evalDist O (k b)) none = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro y
        cases y with
        | none => simp [hkb]
        | some z => simp
      simp [hmap]

end RandProgCalculus

/-! ## 2. Theorem `Randomised DNC` (Appendix A, L609–L614) -/

section RandomisedDNC

private theorem sum_map_superadditive {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hf_super : ∀ u v, 1 ≤ u → 1 ≤ v → f u + f v ≤ f (u + v)) :
    ∀ (l : List ℕ), (∀ m ∈ l, 1 ≤ m) → ∀ n : ℕ, l.sum ≤ n → 1 ≤ n →
      (l.map f).sum ≤ f n
  | [], _, n, _, _ => by simpa using hf0 n
  | [a], h1, n, hsum, _ => by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum ⊢
    rcases eq_or_lt_of_le hsum with rfl | hlt
    · exact le_rfl
    · have hge1 : 1 ≤ a := h1 a (List.mem_singleton_self a)
      have hsub : 1 ≤ n - a := by omega
      have h := hf_super a (n - a) hge1 hsub
      rw [Nat.add_sub_of_le hsum] at h
      linarith [hf0 (n - a)]
  | a :: b :: rest, h1, n, hsum, _ => by
    have ha : 1 ≤ a := h1 a (List.mem_cons_self ..)
    have hrest : ∀ m ∈ b :: rest, 1 ≤ m := fun m hm ↦ h1 m (List.mem_cons_of_mem a hm)
    set s := (b :: rest).sum
    have hsum_pos : 1 ≤ s := by
      have hb : 1 ≤ b := hrest b (List.mem_cons_self ..)
      dsimp only [s]; simp only [List.sum_cons]; omega
    have hih := sum_map_superadditive hf0 hf_super (b :: rest) hrest s le_rfl hsum_pos
    have hstep : f a + f s ≤ f (a + s) := hf_super a s ha hsum_pos
    have hsum' : a + s ≤ n := by
      simpa [s, List.sum_cons] using hsum
    have hmono : f (a + s) ≤ f n := by
      rcases eq_or_lt_of_le hsum' with heq | hlt
      · rw [heq]
      · have h2 := hf_super (a + s) (n - (a + s)) (by omega) (by omega)
        rw [Nat.add_sub_of_le hsum'] at h2
        linarith [hf0 (n - (a + s))]
    simp only [List.map_cons, List.sum_cons] at hih ⊢
    linarith

/-- **Theorem `Randomised DNC` (Appendix A, L609–L614)**: if a randomized divide-and-conquer
algorithm divides any instance of size `n ≥ 1` into random subproblems of size `≤ c * n`
(`0 < c < 1`) with total subproblem size `≤ n` in expected work `≤ C * f n`, where `f ≥ 0`
is superadditive on `u, v ≥ 1`, then the worst-case expected complexity satisfies
`Q n ≤ C * f n * (1 + Real.log n / Real.log (1 / c))` (which is `O(f(n) log n)`). -/
theorem randomised_dnc_ennreal {Q : ℕ → ℝ≥0∞} {f : ℕ → ℝ} {c C : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hC : 0 ≤ C)
    (hf0 : ∀ n, 0 ≤ f n)
    (hf_super : ∀ u v, 1 ≤ u → 1 ≤ v → f u + f v ≤ f (u + v))
    (hstep : ∀ (n : ℕ), 1 ≤ n → ∃ (ι : Type) (μ : PMF ι) (sizes : ι → List ℕ),
      (∀ i ∈ μ.support, (∀ m ∈ sizes i, 1 ≤ m ∧ (m : ℝ) ≤ c * (n : ℝ)) ∧ (sizes i).sum ≤ n) ∧
      Q n ≤ ENNReal.ofReal (C * f n) + ∑' i, μ i * ((sizes i).map Q).sum) :
    ∀ (n : ℕ), 1 ≤ n →
      Q n ≤ ENNReal.ofReal (C * f n * (1 + Real.log (n : ℝ) / Real.log (1 / c))) := by
  have hlogc : 0 < Real.log (1 / c) := Real.log_pos (by rw [one_lt_div hc0]; exact hc1)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨ι, μ, sizes, hsz, hrec⟩ := hstep n hn
    have hper : ∀ i ∈ μ.support,
        ((sizes i).map Q).sum ≤
          ENNReal.ofReal (C * f n * (Real.log (n : ℝ) / Real.log (1 / c))) := by
      intro i hi
      obtain ⟨hbound, hsum_le⟩ := hsz i hi
      have hterm : ∀ m ∈ sizes i,
          Q m ≤ ENNReal.ofReal (C * f m * (Real.log (n : ℝ) / Real.log (1 / c))) := by
        intro m hm
        obtain ⟨hm1, hmc⟩ := hbound m hm
        have hmlt : m < n := by
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hlt : (m : ℝ) < (n : ℝ) := lt_of_le_of_lt hmc (by nlinarith)
          exact_mod_cast hlt
        refine (ih m hmlt hm1).trans (ENNReal.ofReal_le_ofReal ?_)
        have hlog_step :
            1 + Real.log (m : ℝ) / Real.log (1 / c) ≤ Real.log (n : ℝ) / Real.log (1 / c) := by
          have hmpos : (0 : ℝ) < m := by positivity
          have hnpos : (0 : ℝ) < n := by positivity
          have hlog_le : Real.log (m : ℝ) ≤ Real.log (c * (n : ℝ)) := Real.log_le_log hmpos hmc
          have hlog_cn : Real.log (c * (n : ℝ)) = Real.log (n : ℝ) - Real.log (1 / c) := by
            rw [Real.log_mul hc0.ne' hnpos.ne', one_div, Real.log_inv]
            ring
          rw [hlog_cn] at hlog_le
          have hdiv : (Real.log (m : ℝ) + Real.log (1 / c)) / Real.log (1 / c) ≤
              Real.log (n : ℝ) / Real.log (1 / c) :=
            div_le_div_of_nonneg_right (by linarith) hlogc.le
          have h1 : 1 + Real.log (m : ℝ) / Real.log (1 / c) =
              (Real.log (m : ℝ) + Real.log (1 / c)) / Real.log (1 / c) := by
            field_simp [hlogc.ne']
            ring
          linarith
        exact mul_le_mul_of_nonneg_left hlog_step (mul_nonneg hC (hf0 m))
      have hlist_le : ∀ (l : List ℕ), (∀ m ∈ l,
          Q m ≤ ENNReal.ofReal (C * f m * (Real.log (n : ℝ) / Real.log (1 / c)))) →
          (l.map Q).sum ≤
            ENNReal.ofReal (C * (l.map f).sum * (Real.log (n : ℝ) / Real.log (1 / c))) := by
        intro l hl
        induction l with
        | nil => simp
        | cons m l' ihl =>
          simp only [List.map_cons, List.sum_cons]
          have h1 := hl m (List.mem_cons_self ..)
          have h2 := ihl (fun x hx ↦ hl x (List.mem_cons_of_mem m hx))
          have hnonneg1 : 0 ≤ C * f m * (Real.log (n : ℝ) / Real.log (1 / c)) :=
            mul_nonneg (mul_nonneg hC (hf0 m))
              (div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hlogc.le)
          have hnonneg2 : 0 ≤ C * (l'.map f).sum * (Real.log (n : ℝ) / Real.log (1 / c)) := by
            refine mul_nonneg (mul_nonneg hC ?_)
              (div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hlogc.le)
            exact List.sum_nonneg fun x hx ↦ by
              obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
              exact hf0 k
          calc Q m + (l'.map Q).sum
              ≤ ENNReal.ofReal (C * f m * (Real.log (n : ℝ) / Real.log (1 / c))) +
                ENNReal.ofReal (C * (l'.map f).sum * (Real.log (n : ℝ) / Real.log (1 / c))) :=
                add_le_add h1 h2
            _ = ENNReal.ofReal (C * f m * (Real.log (n : ℝ) / Real.log (1 / c)) +
                  C * (l'.map f).sum * (Real.log (n : ℝ) / Real.log (1 / c))) :=
                (ENNReal.ofReal_add hnonneg1 hnonneg2).symm
            _ = ENNReal.ofReal
                  (C * (f m + (l'.map f).sum) * (Real.log (n : ℝ) / Real.log (1 / c))) := by
                ring_nf
      refine (hlist_le (sizes i) hterm).trans (ENNReal.ofReal_le_ofReal ?_)
      have hsup := sum_map_superadditive hf0 hf_super (sizes i) (fun m hm ↦ (hbound m hm).1)
        n hsum_le hn
      have hfac : 0 ≤ Real.log (n : ℝ) / Real.log (1 / c) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hlogc.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup hC) hfac
    have hexp : (∑' i, μ i * ((sizes i).map Q).sum) ≤
        ENNReal.ofReal (C * f n * (Real.log (n : ℝ) / Real.log (1 / c))) := by
      calc (∑' i, μ i * ((sizes i).map Q).sum)
          ≤ ∑' i, μ i * ENNReal.ofReal (C * f n * (Real.log (n : ℝ) / Real.log (1 / c))) := by
            refine tsum_le_tsum fun i ↦ ?_
            by_cases h0 : μ i = 0
            · simp [h0]
            · exact mul_le_mul_right (hper i ((PMF.mem_support_iff μ i).mpr h0)) _
        _ = ENNReal.ofReal (C * f n * (Real.log (n : ℝ) / Real.log (1 / c))) := by
            rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    have hnonneg1 : 0 ≤ C * f n := mul_nonneg hC (hf0 n)
    have hnonneg2 : 0 ≤ C * f n * (Real.log (n : ℝ) / Real.log (1 / c)) :=
      mul_nonneg hnonneg1 (div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hlogc.le)
    calc Q n ≤ ENNReal.ofReal (C * f n) + ∑' i, μ i * ((sizes i).map Q).sum := hrec
      _ ≤ ENNReal.ofReal (C * f n) +
            ENNReal.ofReal (C * f n * (Real.log (n : ℝ) / Real.log (1 / c))) :=
          add_le_add le_rfl hexp
      _ = ENNReal.ofReal (C * f n + C * f n * (Real.log (n : ℝ) / Real.log (1 / c))) :=
          (ENNReal.ofReal_add hnonneg1 hnonneg2).symm
      _ = ENNReal.ofReal (C * f n * (1 + Real.log (n : ℝ) / Real.log (1 / c))) := by ring_nf

/-- Family form of **Theorem `Randomised DNC` (Appendix A, L609–L614)**: if every problem
instance `x : Inst n` of size `n ≥ 1` randomly decomposes into subproblem instances `sub i` of
sizes `1 ≤ m ≤ c * n` with total size `≤ n` in expected division work `≤ C * f n`, where `f ≥ 0`
is superadditive on `u, v ≥ 1`, then every instance of size `n ≥ 1` has expected cost at most
`C * f n * (1 + Real.log n / Real.log (1 / c))`. -/
theorem randomised_dnc_family_ennreal {Inst : ℕ → Type*} {cost : ∀ n, Inst n → ℝ≥0∞}
    {f : ℕ → ℝ} {c C : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hC : 0 ≤ C)
    (hf0 : ∀ n, 0 ≤ f n)
    (hf_super : ∀ u v, 1 ≤ u → 1 ≤ v → f u + f v ≤ f (u + v))
    (hstep : ∀ (n : ℕ), 1 ≤ n → ∀ (x : Inst n),
      ∃ (ι : Type) (μ : PMF ι) (sub : ι → List (Σ m, Inst m)),
        (∀ i ∈ μ.support,
          (∀ p ∈ sub i, 1 ≤ p.1 ∧ (p.1 : ℝ) ≤ c * (n : ℝ)) ∧
          ((sub i).map Sigma.fst).sum ≤ n) ∧
        cost n x ≤ ENNReal.ofReal (C * f n) +
          ∑' i, μ i * ((sub i).map fun p ↦ cost p.1 p.2).sum) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (x : Inst n),
      cost n x ≤ ENNReal.ofReal (C * f n * (1 + Real.log (n : ℝ) / Real.log (1 / c))) := by
  have hlogc : 0 < Real.log (1 / c) := Real.log_pos (by rw [one_lt_div hc0]; exact hc1)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn x
    obtain ⟨ι, μ, sub, hsz, hrec⟩ := hstep n hn x
    have hper : ∀ i ∈ μ.support,
        ((sub i).map fun p ↦ cost p.1 p.2).sum ≤
          ENNReal.ofReal (C * f n * (Real.log (n : ℝ) / Real.log (1 / c))) := by
      intro i hi
      obtain ⟨hbound, hsum_le⟩ := hsz i hi
      have hterm : ∀ p ∈ sub i,
          cost p.1 p.2 ≤ ENNReal.ofReal (C * f p.1 * (Real.log (n : ℝ) / Real.log (1 / c))) := by
        intro p hp
        obtain ⟨hm1, hmc⟩ := hbound p hp
        have hmlt : p.1 < n := by
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hlt : (p.1 : ℝ) < (n : ℝ) := lt_of_le_of_lt hmc (by nlinarith)
          exact_mod_cast hlt
        refine (ih p.1 hmlt hm1 p.2).trans (ENNReal.ofReal_le_ofReal ?_)
        have hlog_step :
            1 + Real.log (p.1 : ℝ) / Real.log (1 / c) ≤ Real.log (n : ℝ) / Real.log (1 / c) := by
          have hmpos : (0 : ℝ) < p.1 := by positivity
          have hnpos : (0 : ℝ) < n := by positivity
          have hlog_le : Real.log (p.1 : ℝ) ≤ Real.log (c * (n : ℝ)) :=
            Real.log_le_log hmpos hmc
          have hlog_cn : Real.log (c * (n : ℝ)) = Real.log (n : ℝ) - Real.log (1 / c) := by
            rw [Real.log_mul hc0.ne' hnpos.ne', one_div, Real.log_inv]
            ring
          rw [hlog_cn] at hlog_le
          have hdiv : (Real.log (p.1 : ℝ) + Real.log (1 / c)) / Real.log (1 / c) ≤
              Real.log (n : ℝ) / Real.log (1 / c) :=
            div_le_div_of_nonneg_right (by linarith) hlogc.le
          have h1 : 1 + Real.log (p.1 : ℝ) / Real.log (1 / c) =
              (Real.log (p.1 : ℝ) + Real.log (1 / c)) / Real.log (1 / c) := by
            field_simp [hlogc.ne']
            ring
          linarith
        exact mul_le_mul_of_nonneg_left hlog_step (mul_nonneg hC (hf0 p.1))
      have hlist_le : ∀ (l : List (Σ m, Inst m)), (∀ p ∈ l,
          cost p.1 p.2 ≤ ENNReal.ofReal (C * f p.1 * (Real.log (n : ℝ) / Real.log (1 / c)))) →
          (l.map fun p ↦ cost p.1 p.2).sum ≤
            ENNReal.ofReal
              (C * ((l.map Sigma.fst).map f).sum * (Real.log (n : ℝ) / Real.log (1 / c))) := by
        intro l hl
        induction l with
        | nil => simp
        | cons p l' ihl =>
          simp only [List.map_cons, List.sum_cons]
          have h1 := hl p (List.mem_cons_self ..)
          have h2 := ihl (fun q hq ↦ hl q (List.mem_cons_of_mem p hq))
          have hnonneg1 : 0 ≤ C * f p.1 * (Real.log (n : ℝ) / Real.log (1 / c)) :=
            mul_nonneg (mul_nonneg hC (hf0 p.1))
              (div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hlogc.le)
          have hnonneg2 :
              0 ≤ C * ((l'.map Sigma.fst).map f).sum * (Real.log (n : ℝ) / Real.log (1 / c)) := by
            refine mul_nonneg (mul_nonneg hC ?_)
              (div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hlogc.le)
            exact List.sum_nonneg fun v hv ↦ by
              obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
              exact hf0 k
          calc cost p.1 p.2 + (l'.map fun q ↦ cost q.1 q.2).sum
              ≤ ENNReal.ofReal (C * f p.1 * (Real.log (n : ℝ) / Real.log (1 / c))) +
                ENNReal.ofReal (C * ((l'.map Sigma.fst).map f).sum *
                  (Real.log (n : ℝ) / Real.log (1 / c))) :=
                add_le_add h1 h2
            _ = ENNReal.ofReal (C * f p.1 * (Real.log (n : ℝ) / Real.log (1 / c)) +
                  C * ((l'.map Sigma.fst).map f).sum * (Real.log (n : ℝ) / Real.log (1 / c))) :=
                (ENNReal.ofReal_add hnonneg1 hnonneg2).symm
            _ = ENNReal.ofReal (C * (f p.1 + ((l'.map Sigma.fst).map f).sum) *
                  (Real.log (n : ℝ) / Real.log (1 / c))) := by
                ring_nf
      refine (hlist_le (sub i) hterm).trans (ENNReal.ofReal_le_ofReal ?_)
      have hsup := sum_map_superadditive hf0 hf_super ((sub i).map Sigma.fst)
        (fun m hm ↦ by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
          exact (hbound p hp).1)
        n hsum_le hn
      have hfac : 0 ≤ Real.log (n : ℝ) / Real.log (1 / c) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hlogc.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup hC) hfac
    have hexp : (∑' i, μ i * ((sub i).map fun p ↦ cost p.1 p.2).sum) ≤
        ENNReal.ofReal (C * f n * (Real.log (n : ℝ) / Real.log (1 / c))) := by
      calc (∑' i, μ i * ((sub i).map fun p ↦ cost p.1 p.2).sum)
          ≤ ∑' i, μ i * ENNReal.ofReal (C * f n * (Real.log (n : ℝ) / Real.log (1 / c))) := by
            refine tsum_le_tsum fun i ↦ ?_
            by_cases h0 : μ i = 0
            · simp [h0]
            · exact mul_le_mul_right (hper i ((PMF.mem_support_iff μ i).mpr h0)) _
        _ = ENNReal.ofReal (C * f n * (Real.log (n : ℝ) / Real.log (1 / c))) := by
            rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    have hnonneg1 : 0 ≤ C * f n := mul_nonneg hC (hf0 n)
    have hnonneg2 : 0 ≤ C * f n * (Real.log (n : ℝ) / Real.log (1 / c)) :=
      mul_nonneg hnonneg1 (div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hlogc.le)
    calc cost n x ≤ ENNReal.ofReal (C * f n) +
            ∑' i, μ i * ((sub i).map fun p ↦ cost p.1 p.2).sum := hrec
      _ ≤ ENNReal.ofReal (C * f n) +
            ENNReal.ofReal (C * f n * (Real.log (n : ℝ) / Real.log (1 / c))) :=
          add_le_add le_rfl hexp
      _ = ENNReal.ofReal (C * f n + C * f n * (Real.log (n : ℝ) / Real.log (1 / c))) :=
          (ENNReal.ofReal_add hnonneg1 hnonneg2).symm
      _ = ENNReal.ofReal (C * f n * (1 + Real.log (n : ℝ) / Real.log (1 / c))) := by ring_nf

/-- Real-valued statement of **Theorem `Randomised DNC` (Appendix A, L609–L614)**. -/
theorem randomised_dnc {Q f : ℕ → ℝ} {c C : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hC : 0 ≤ C)
    (hf0 : ∀ n, 0 ≤ f n)
    (hf_super : ∀ u v, 1 ≤ u → 1 ≤ v → f u + f v ≤ f (u + v))
    (hstep : ∀ (n : ℕ), 1 ≤ n → ∃ (ι : Type) (μ : PMF ι) (sizes : ι → List ℕ),
      (∀ i ∈ μ.support, (∀ m ∈ sizes i, 1 ≤ m ∧ (m : ℝ) ≤ c * (n : ℝ)) ∧ (sizes i).sum ≤ n) ∧
      ENNReal.ofReal (Q n) ≤
        ENNReal.ofReal (C * f n) +
          ∑' i, μ i * ((sizes i).map (fun m ↦ ENNReal.ofReal (Q m))).sum) :
    ∀ (n : ℕ), 1 ≤ n → Q n ≤ C * f n * (1 + Real.log (n : ℝ) / Real.log (1 / c)) := by
  intro n hn
  have h := randomised_dnc_ennreal (Q := fun m ↦ ENNReal.ofReal (Q m)) hc0 hc1 hC hf0 hf_super
    hstep n hn
  have hlogc : 0 < Real.log (1 / c) := Real.log_pos (by rw [one_lt_div hc0]; exact hc1)
  have hrhs : 0 ≤ C * f n * (1 + Real.log (n : ℝ) / Real.log (1 / c)) :=
    mul_nonneg (mul_nonneg hC (hf0 n))
      (add_nonneg zero_le_one (div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hlogc.le))
  exact (ENNReal.ofReal_le_ofReal_iff hrhs).mp h

end RandomisedDNC

end Papers.arxiv_2205_15912
