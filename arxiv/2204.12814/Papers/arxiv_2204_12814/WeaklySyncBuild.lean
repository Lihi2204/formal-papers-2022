/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Doyen, Marie van den Bogaard,
   "Bounds for Synchronizing Markov Decision Processes", arXiv:2204.12814,
   https://arxiv.org/abs/2204.12814. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12814.WeaklySyncSureLoop

import Mathlib.Data.Finset.Card
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Almost-Sure Weakly Synchronizing Strategy Construction

This module completes the construction of a single almost-sure weakly synchronizing strategy
(`∃ σ ∀ ε > 0`) from the limit-sure recurrence condition of `[DMS19, Lemma 23 & Theorem 7]`:
if `T' ⊆ T`, `d₀ ∈ ⟨⟨1⟩⟩_limit^event(T')`, and `T' ∈ ⟨⟨1⟩⟩_limit^event(Pre(T'))`, then
`d₀ ∈ ⟨⟨1⟩⟩_almost^weakly(T)`.

## Main results

* `MDP.winAlmost_weakly_of_cond`: constructs an almost-sure weakly synchronizing strategy from the
  recurrence condition of Lemma 5 (`lem:ls-weakly`).
-/

open Filter
open scoped ENNReal

namespace Papers.arxiv_2204_12814

section StageMachineCase

variable {Q A : Type*}

private inductive StageMode (r₀ r₁ : ℕ)
  | s0Reach (c₀ : Fin r₀)
  | s0Wait (c₀ : Fin r₀)
  | s0Count (rem : ℕ)
  | sReach (m : ℕ) (c₁ : Fin r₁)
  | sWait (m : ℕ) (c₁ : Fin r₁)
  | sCount (m : ℕ) (rem : ℕ)

private def StageMode.stage {r₀ r₁ : ℕ} : StageMode r₀ r₁ → ℕ
  | .s0Reach _ | .s0Wait _ | .s0Count _ => 0
  | .sReach m _ | .sWait m _ | .sCount m _ => m

private def StageMode.reachedWait {r₀ r₁ : ℕ} (m : ℕ) : StageMode r₀ r₁ → Prop
  | .s0Reach _ | .s0Wait _ | .s0Count _ => m = 0
  | .sReach m' _ => m < m'
  | .sWait m' _ | .sCount m' _ => m ≤ m'

private theorem StageMode.eq_sReach_of_stage_not_wait {r₀ r₁ : ℕ} {m : ℕ} (hm : 1 ≤ m)
    {mode : StageMode r₀ r₁} (hge : m ≤ mode.stage) (hnot : ¬ mode.reachedWait m) :
    ∃ c₁, mode = .sReach m c₁ := by
  cases mode with
  | s0Reach _ | s0Wait _ | s0Count _ => simp [StageMode.stage] at hge; omega
  | sReach k c₁ =>
    simp only [StageMode.stage] at hge; simp only [StageMode.reachedWait] at hnot
    exact ⟨c₁, by rw [show k = m by omega]⟩
  | sWait _ _ | sCount _ _ => exact absurd hge hnot

private theorem mem_support_historyDist_succ (M : MDP Q A) (d : PMF Q) (σ : Strategy Q A)
    {m : ℕ} {ρ : History Q A} (hρ : ρ ∈ (M.historyDist d σ (m + 1)).support) :
    ∃ ρ₀ a q', ρ = .step ρ₀ a q' ∧ ρ₀ ∈ (M.historyDist d σ m).support ∧
      a ∈ (σ ρ₀).support ∧ q' ∈ (M.delta ρ₀.last a).support := by
  rw [MDP.historyDist_succ, PMF.mem_support_bind_iff] at hρ
  rcases hρ with ⟨ρ₀, hρ₀, hρ⟩
  rw [PMF.mem_support_bind_iff] at hρ
  rcases hρ with ⟨a, ha, hρ⟩
  rw [PMF.mem_support_map_iff] at hρ
  rcases hρ with ⟨q', hq', rfl⟩
  exact ⟨ρ₀, a, q', rfl, hρ₀, ha, hq'⟩

private abbrev TrackZero {r : ℕ} [NeZero r] (R : Set Q) : Set (Q × Fin r) :=
  R ×ˢ {⟨0, NeZero.pos r⟩}

private abbrev HasReachDecay [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (r : ℕ) [NeZero r] (R : Set Q) (act : Q × Fin r → A) : Prop :=
  ∀ L, ∀ p ∈ (M.trackCounter r).almostSureReachSet (TrackZero R),
    probMass ((M.trackCounter r).historyDist (PMF.pure p)
        (Strategy.ofMemoryless fun x => PMF.pure (act x)) (L * (Fintype.card Q * r)))
      {ρ | ρ.allStatesIn (TrackZero R)ᶜ} ≤
      (1 - (M.trackCounter r).minPosProb ^ (Fintype.card Q * r)) ^ L

private structure StageCtx (Q A : Type*) [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (r₀ r₁ : ℕ) [NeZero r₀] [NeZero r₁] where
  M : MDP Q A
  d₀ : PMF Q
  T' : Set Q
  k₀ : ℕ
  t₀ : Fin r₀
  hR₀ : (d₀.support ⊆ (M.pre^[k₀]) T' ∧ r₀ = 1) ∨
    (M.pre^[r₀]) ((M.pre^[k₀]) T') = (M.pre^[k₀]) T'
  hAS₀ : ∀ q ∈ d₀.support,
    (q, t₀) ∈ (M.trackCounter r₀).almostSureReachSet (TrackZero ((M.pre^[k₀]) T'))
  k₁ : ℕ
  t₁ : Fin r₁
  hR₁ : (M.pre^[r₁]) ((M.pre^[k₁ + 1]) T') = (M.pre^[k₁ + 1]) T'
  hT'_AS : ∀ q ∈ T',
    (q, t₁) ∈ (M.trackCounter r₁).almostSureReachSet (TrackZero ((M.pre^[k₁ + 1]) T'))
  actR₀ : Q × Fin r₀ → A
  hactR₀_stay : ∀ p ∈ (M.trackCounter r₀).almostSureReachSet (TrackZero ((M.pre^[k₀]) T')),
    p ∉ TrackZero ((M.pre^[k₀]) T') →
    ((M.trackCounter r₀).delta p (actR₀ p)).support ⊆
      (M.trackCounter r₀).almostSureReachSet (TrackZero ((M.pre^[k₀]) T'))
  hactR₀_decay : HasReachDecay M r₀ ((M.pre^[k₀]) T') actR₀
  actR₁ : Q × Fin r₁ → A
  hactR₁_stay : ∀ p ∈ (M.trackCounter r₁).almostSureReachSet (TrackZero ((M.pre^[k₁ + 1]) T')),
    p ∉ TrackZero ((M.pre^[k₁ + 1]) T') →
    ((M.trackCounter r₁).delta p (actR₁ p)).support ⊆
      (M.trackCounter r₁).almostSureReachSet (TrackZero ((M.pre^[k₁ + 1]) T'))
  hactR₁_decay : HasReachDecay M r₁ ((M.pre^[k₁ + 1]) T') actR₁
  actCyc₀ : Fin r₀ → Q → A
  hactCyc₀ : (d₀.support ⊆ (M.pre^[k₀]) T' ∧ r₀ = 1) ∨
    ∀ (j : Fin r₀) (q : Q), q ∈ (M.pre^[j.1]) ((M.pre^[k₀]) T') →
      (M.delta q (actCyc₀ j q)).support ⊆ (M.pre^[(decFin r₀ j).1]) ((M.pre^[k₀]) T')
  actCyc₁ : Fin r₁ → Q → A
  hactCyc₁ : ∀ (j : Fin r₁) (q : Q), q ∈ (M.pre^[j.1]) ((M.pre^[k₁ + 1]) T') →
    (M.delta q (actCyc₁ j q)).support ⊆ (M.pre^[(decFin r₁ j).1]) ((M.pre^[k₁ + 1]) T')
  actCnt : ℕ → Q → A
  hactCnt : ∀ (j : ℕ) (q : Q), q ∈ (M.pre^[j + 1]) T' →
    (M.delta q (actCnt j q)).support ⊆ (M.pre^[j]) T'

namespace StageCtx

variable [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
variable {r₀ r₁ : ℕ} [NeZero r₀] [NeZero r₁] (ctx : StageCtx Q A r₀ r₁)

private abbrev R₀ : Set Q := (ctx.M.pre^[ctx.k₀]) ctx.T'
private abbrev R₁ : Set Q := (ctx.M.pre^[ctx.k₁ + 1]) ctx.T'
private noncomputable abbrev N₀ : MDP (Q × Fin r₀) A := ctx.M.trackCounter r₀
private noncomputable abbrev N₁ : MDP (Q × Fin r₁) A := ctx.M.trackCounter r₁
private abbrev z₀ (_ : StageCtx Q A r₀ r₁) : Fin r₀ := ⟨0, NeZero.pos r₀⟩
private abbrev z₁ (_ : StageCtx Q A r₀ r₁) : Fin r₁ := ⟨0, NeZero.pos r₁⟩
private abbrev P (_ : StageCtx Q A r₀ r₁) : ℕ := r₀ * r₁
private abbrev b₀ : ℕ := ctx.t₀.1 + ctx.k₀
private abbrev Δ : ℕ := ctx.t₁.1 + (ctx.k₁ + 1)

private theorem P_pos (ctx : StageCtx Q A r₀ r₁) : 0 < ctx.P :=
  Nat.mul_pos (NeZero.pos r₀) (NeZero.pos r₁)

private theorem t₀_lt_P : ctx.t₀.1 < ctx.P :=
  lt_of_lt_of_le ctx.t₀.2 (Nat.le_mul_of_pos_right r₀ (NeZero.pos r₁))

private def ValidSched (C : ℕ → Option ℕ) : Prop :=
  ∀ m tgt, C m = some tgt → 1 ≤ m ∧ ctx.k₁ + 1 ≤ tgt ∧ tgt % r₁ = (ctx.b₀ + m * ctx.Δ) % r₁

private noncomputable def norm1 (q : Q) : StageMode r₀ r₁ → StageMode r₀ r₁
  | .s0Reach c₀ => by classical exact if q ∈ ctx.R₀ ∧ c₀.1 = 0 then .s0Wait c₀ else .s0Reach c₀
  | x => x

private theorem norm1_s0Reach_pos {q : Q} {c₀ : Fin r₀} (h : q ∈ ctx.R₀ ∧ c₀.1 = 0) :
    ctx.norm1 q (.s0Reach c₀) = .s0Wait c₀ := by
  classical simp only [norm1]; split_ifs; rfl

private theorem norm1_s0Reach_neg {q : Q} {c₀ : Fin r₀} (h : ¬ (q ∈ ctx.R₀ ∧ c₀.1 = 0)) :
    ctx.norm1 q (.s0Reach c₀) = .s0Reach c₀ := by
  classical simp only [norm1]; split_ifs; rfl

private def norm2 (step : ℕ) : StageMode r₀ r₁ → StageMode r₀ r₁
  | .s0Wait c₀ => if step % ctx.P = ctx.t₀.1 then .s0Count ctx.k₀ else .s0Wait c₀
  | x => x

private def norm3 : StageMode r₀ r₁ → StageMode r₀ r₁
  | .s0Count 0 => .sReach 1 ctx.t₁
  | .sCount k 0 => .sReach (k + 1) ctx.t₁
  | x => x

private noncomputable def norm4 (q : Q) : StageMode r₀ r₁ → StageMode r₀ r₁
  | .sReach k c₁ => by classical exact if q ∈ ctx.R₁ ∧ c₁.1 = 0 then .sWait k c₁ else .sReach k c₁
  | x => x

private theorem norm4_sReach_pos {q : Q} {k : ℕ} {c₁ : Fin r₁} (h : q ∈ ctx.R₁ ∧ c₁.1 = 0) :
    ctx.norm4 q (.sReach k c₁) = .sWait k c₁ := by
  classical simp only [norm4]; split_ifs; rfl

private theorem norm4_sReach_neg {q : Q} {k : ℕ} {c₁ : Fin r₁} (h : ¬ (q ∈ ctx.R₁ ∧ c₁.1 = 0)) :
    ctx.norm4 q (.sReach k c₁) = .sReach k c₁ := by
  classical simp only [norm4]; split_ifs; rfl

private def norm5 (C : ℕ → Option ℕ) (step : ℕ) :
    StageMode r₀ r₁ → StageMode r₀ r₁
  | .sWait k c₁ =>
    match C k with
    | some tgt =>
      if c₁.1 = 0 ∧ tgt - (ctx.k₁ + 1) ≤ step then .sCount k (ctx.k₁ + 1) else .sWait k c₁
    | none => .sWait k c₁
  | x => x

private noncomputable def norm (C : ℕ → Option ℕ) (step : ℕ) (q : Q)
    (m : StageMode r₀ r₁) : StageMode r₀ r₁ :=
  ctx.norm5 C step (ctx.norm4 q (ctx.norm3 (ctx.norm2 step (ctx.norm1 q m))))

private def stepRaw (_ : StageCtx Q A r₀ r₁) : StageMode r₀ r₁ → StageMode r₀ r₁
  | .s0Reach c₀ => .s0Reach (decFin r₀ c₀)
  | .s0Wait c₀ => .s0Wait (decFin r₀ c₀)
  | .s0Count rem => .s0Count (rem - 1)
  | .sReach k c₁ => .sReach k (decFin r₁ c₁)
  | .sWait k c₁ => .sWait k (decFin r₁ c₁)
  | .sCount k rem => .sCount k (rem - 1)

private noncomputable def modeOf (ctx : StageCtx Q A r₀ r₁) (C : ℕ → Option ℕ) :
    History Q A → StageMode r₀ r₁
  | .start q => ctx.norm C 0 q (.s0Reach ctx.t₀)
  | .step ρ _ q => ctx.norm C (ρ.len + 1) q (ctx.stepRaw (modeOf ctx C ρ))

private noncomputable def strat (C : ℕ → Option ℕ) : Strategy Q A := fun ρ =>
  match ctx.modeOf C ρ with
  | .s0Reach c₀ => PMF.pure (ctx.actR₀ (ρ.last, c₀))
  | .s0Wait c₀ => PMF.pure (ctx.actCyc₀ c₀ ρ.last)
  | .s0Count rem => PMF.pure (ctx.actCnt (rem - 1) ρ.last)
  | .sReach _ c₁ => PMF.pure (ctx.actR₁ (ρ.last, c₁))
  | .sWait _ c₁ => PMF.pure (ctx.actCyc₁ c₁ ρ.last)
  | .sCount _ rem => PMF.pure (ctx.actCnt (rem - 1) ρ.last)

private def Inv (C : ℕ → Option ℕ) (len : ℕ) (q : Q) : StageMode r₀ r₁ → Prop
  | .s0Reach c₀ =>
      (q, c₀) ∈ ctx.N₀.almostSureReachSet (ctx.R₀ ×ˢ {ctx.z₀}) ∧ (len + c₀.1) % r₀ = ctx.t₀.1 ∧
        ¬ (q ∈ ctx.R₀ ∧ c₀.1 = 0) ∧ ¬ (ctx.d₀.support ⊆ ctx.R₀ ∧ r₀ = 1)
  | .s0Wait c₀ =>
      q ∈ (ctx.M.pre^[c₀.1]) ctx.R₀ ∧ (len + c₀.1) % r₀ = ctx.t₀.1 ∧ len % ctx.P ≠ ctx.t₀.1 ∧
        ¬ (ctx.d₀.support ⊆ ctx.R₀ ∧ r₀ = 1)
  | .s0Count rem =>
      1 ≤ rem ∧ rem ≤ ctx.k₀ ∧ q ∈ (ctx.M.pre^[rem]) ctx.T' ∧ (len + rem) % r₁ = ctx.b₀ % r₁
  | .sReach k c₁ =>
      1 ≤ k ∧ (q, c₁) ∈ ctx.N₁.almostSureReachSet (ctx.R₁ ×ˢ {ctx.z₁}) ∧
        (len + c₁.1) % r₁ = (ctx.b₀ + (k - 1) * ctx.Δ + ctx.t₁.1) % r₁ ∧
        ¬ (q ∈ ctx.R₁ ∧ c₁.1 = 0)
  | .sWait k c₁ =>
      1 ≤ k ∧ q ∈ (ctx.M.pre^[c₁.1]) ctx.R₁ ∧
        (len + c₁.1) % r₁ = (ctx.b₀ + (k - 1) * ctx.Δ + ctx.t₁.1) % r₁ ∧
        (∀ tgt, C k = some tgt → ¬ (c₁.1 = 0 ∧ tgt - (ctx.k₁ + 1) ≤ len))
  | .sCount k rem =>
      1 ≤ k ∧ 1 ≤ rem ∧ rem ≤ ctx.k₁ + 1 ∧ q ∈ (ctx.M.pre^[rem]) ctx.T' ∧
        (len + rem) % r₁ = (ctx.b₀ + k * ctx.Δ) % r₁

private theorem norm5_inv (C : ℕ → Option ℕ) (step : ℕ) (q : Q) (m : StageMode r₀ r₁)
    (hm : match m with
      | .sWait k c₁ => 1 ≤ k ∧ q ∈ (ctx.M.pre^[c₁.1]) ctx.R₁ ∧
          (step + c₁.1) % r₁ = (ctx.b₀ + (k - 1) * ctx.Δ + ctx.t₁.1) % r₁
      | x => ctx.Inv C step q x) :
    ctx.Inv C step q (ctx.norm5 C step m) := by
  cases m with
  | sWait k c₁ =>
    simp only [norm5]
    cases hCk : C k with
    | none => exact ⟨hm.1, hm.2.1, hm.2.2, fun _ h => by simp [hCk] at h⟩
    | some tgt =>
      by_cases htrig : c₁.1 = 0 ∧ tgt - (ctx.k₁ + 1) ≤ step
      · simp only [htrig, and_self, ↓reduceIte, Inv]
        have hqR₁ : q ∈ (ctx.M.pre^[ctx.k₁ + 1]) ctx.T' := by simpa [R₁, htrig.1] using hm.2.1
        have hmod : (step + (ctx.k₁ + 1)) % r₁ = (ctx.b₀ + k * ctx.Δ) % r₁ := by
          have h1 := hm.2.2
          rw [htrig.1, add_zero] at h1
          have hk_eq : ctx.b₀ + k * ctx.Δ = ctx.b₀ + (k - 1) * ctx.Δ + ctx.t₁.1 + (ctx.k₁ + 1) := by
            have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hm.1).symm
            conv_lhs => rw [hk1]
            simp only [Δ]; ring
          rw [hk_eq, Nat.add_mod step, h1, ← Nat.add_mod]
        exact ⟨hm.1, Nat.succ_pos ctx.k₁, le_rfl, hqR₁, hmod⟩
      · simp only [htrig, ↓reduceIte, Inv]
        refine ⟨hm.1, hm.2.1, hm.2.2, fun tgt' h => ?_⟩
        rw [hCk] at h; cases Option.some.inj h; exact htrig
  | s0Reach _ | s0Wait _ | s0Count _ | sReach _ _ | sCount _ _ => exact hm

private theorem norm4_inv (C : ℕ → Option ℕ) (step : ℕ) (q : Q) (m : StageMode r₀ r₁)
    (hm : match m with
      | .sReach k c₁ => 1 ≤ k ∧ (q, c₁) ∈ ctx.N₁.almostSureReachSet (ctx.R₁ ×ˢ {ctx.z₁}) ∧
          (step + c₁.1) % r₁ = (ctx.b₀ + (k - 1) * ctx.Δ + ctx.t₁.1) % r₁
      | .sWait k c₁ => 1 ≤ k ∧ q ∈ (ctx.M.pre^[c₁.1]) ctx.R₁ ∧
          (step + c₁.1) % r₁ = (ctx.b₀ + (k - 1) * ctx.Δ + ctx.t₁.1) % r₁
      | x => ctx.Inv C step q x) :
    ctx.Inv C step q (ctx.norm5 C step (ctx.norm4 q m)) := by
  classical
  cases m with
  | sReach k c₁ =>
    by_cases hhit : q ∈ ctx.R₁ ∧ c₁.1 = 0
    · have hq0 : q ∈ (ctx.M.pre^[c₁.1]) ctx.R₁ := by simpa [hhit.2] using hhit.1
      rw [ctx.norm4_sReach_pos hhit]
      exact ctx.norm5_inv C step q (.sWait k c₁) ⟨hm.1, hq0, hm.2.2⟩
    · rw [ctx.norm4_sReach_neg hhit]
      exact ctx.norm5_inv C step q (.sReach k c₁) ⟨hm.1, hm.2.1, hm.2.2, hhit⟩
  | s0Reach _ | s0Wait _ | s0Count _ | sWait _ _ | sCount _ _ =>
    exact ctx.norm5_inv C step q _ hm

private theorem norm3_inv (C : ℕ → Option ℕ) (step : ℕ) (q : Q) (m : StageMode r₀ r₁)
    (hm : match m with
      | .s0Count rem => rem ≤ ctx.k₀ ∧ q ∈ (ctx.M.pre^[rem]) ctx.T' ∧
          (step + rem) % r₁ = ctx.b₀ % r₁
      | .sReach k c₁ => 1 ≤ k ∧ (q, c₁) ∈ ctx.N₁.almostSureReachSet (ctx.R₁ ×ˢ {ctx.z₁}) ∧
          (step + c₁.1) % r₁ = (ctx.b₀ + (k - 1) * ctx.Δ + ctx.t₁.1) % r₁
      | .sWait k c₁ => 1 ≤ k ∧ q ∈ (ctx.M.pre^[c₁.1]) ctx.R₁ ∧
          (step + c₁.1) % r₁ = (ctx.b₀ + (k - 1) * ctx.Δ + ctx.t₁.1) % r₁
      | .sCount k rem => 1 ≤ k ∧ rem ≤ ctx.k₁ + 1 ∧ q ∈ (ctx.M.pre^[rem]) ctx.T' ∧
          (step + rem) % r₁ = (ctx.b₀ + k * ctx.Δ) % r₁
      | x => ctx.Inv C step q x) :
    ctx.Inv C step q (ctx.norm5 C step (ctx.norm4 q (ctx.norm3 m))) := by
  cases m with
  | s0Count rem =>
    cases rem with
    | zero =>
      have hqT' : q ∈ ctx.T' := by simpa using hm.2.1
      have hmod : (step + ctx.t₁.1) % r₁ = (ctx.b₀ + 0 * ctx.Δ + ctx.t₁.1) % r₁ := by
        simp only [zero_mul, add_zero]
        rw [Nat.add_mod, show step % r₁ = ctx.b₀ % r₁ by simpa using hm.2.2, ← Nat.add_mod]
      exact ctx.norm4_inv C step q (.sReach 1 ctx.t₁) ⟨le_rfl, ctx.hT'_AS q hqT', hmod⟩
    | succ rem' =>
      exact ctx.norm4_inv C step q (.s0Count (rem' + 1)) ⟨Nat.succ_pos _, hm.1, hm.2.1, hm.2.2⟩
  | sCount k rem =>
    cases rem with
    | zero =>
      have hqT' : q ∈ ctx.T' := by simpa using hm.2.2.1
      have hmod : (step + ctx.t₁.1) % r₁ = (ctx.b₀ + k * ctx.Δ + ctx.t₁.1) % r₁ := by
        rw [Nat.add_mod, show step % r₁ = (ctx.b₀ + k * ctx.Δ) % r₁ by simpa using hm.2.2.2,
          ← Nat.add_mod]
      exact ctx.norm4_inv C step q (.sReach (k + 1) ctx.t₁)
        ⟨Nat.succ_pos k, ctx.hT'_AS q hqT', by simpa using hmod⟩
    | succ rem' =>
      exact ctx.norm4_inv C step q (.sCount k (rem' + 1))
        ⟨hm.1, Nat.succ_pos _, hm.2.1, hm.2.2.1, hm.2.2.2⟩
  | s0Reach _ | s0Wait _ | sReach _ _ | sWait _ _ =>
    exact ctx.norm4_inv C step q _ hm

private theorem norm_inv (C : ℕ → Option ℕ) (step : ℕ) (q : Q) (m : StageMode r₀ r₁)
    (hm : match m with
      | .s0Reach c₀ =>
          (q, c₀) ∈ ctx.N₀.almostSureReachSet (ctx.R₀ ×ˢ {ctx.z₀}) ∧
            (step + c₀.1) % r₀ = ctx.t₀.1 ∧
            ((ctx.d₀.support ⊆ ctx.R₀ ∧ r₀ = 1) → step = 0 ∧ q ∈ ctx.R₀)
      | .s0Wait c₀ =>
          q ∈ (ctx.M.pre^[c₀.1]) ctx.R₀ ∧ (step + c₀.1) % r₀ = ctx.t₀.1 ∧
            ¬ (ctx.d₀.support ⊆ ctx.R₀ ∧ r₀ = 1)
      | .s0Count rem => rem ≤ ctx.k₀ ∧ q ∈ (ctx.M.pre^[rem]) ctx.T' ∧
          (step + rem) % r₁ = ctx.b₀ % r₁
      | .sReach k c₁ => 1 ≤ k ∧ (q, c₁) ∈ ctx.N₁.almostSureReachSet (ctx.R₁ ×ˢ {ctx.z₁}) ∧
          (step + c₁.1) % r₁ = (ctx.b₀ + (k - 1) * ctx.Δ + ctx.t₁.1) % r₁
      | .sWait k c₁ => 1 ≤ k ∧ q ∈ (ctx.M.pre^[c₁.1]) ctx.R₁ ∧
          (step + c₁.1) % r₁ = (ctx.b₀ + (k - 1) * ctx.Δ + ctx.t₁.1) % r₁
      | .sCount k rem => 1 ≤ k ∧ rem ≤ ctx.k₁ + 1 ∧ q ∈ (ctx.M.pre^[rem]) ctx.T' ∧
          (step + rem) % r₁ = (ctx.b₀ + k * ctx.Δ) % r₁) :
    ctx.Inv C step q (ctx.norm C step q m) := by
  classical
  have hwait : ∀ c₀, q ∈ (ctx.M.pre^[c₀.1]) ctx.R₀ → (step + c₀.1) % r₀ = ctx.t₀.1 →
      ((ctx.d₀.support ⊆ ctx.R₀ ∧ r₀ = 1) → step = 0) →
      ctx.Inv C step q
        (ctx.norm5 C step (ctx.norm4 q (ctx.norm3 (ctx.norm2 step (.s0Wait c₀))))) := by
    intro c₀ hqR hmod hsure
    by_cases hmodP : step % ctx.P = ctx.t₀.1
    · have h2 : ctx.norm2 step (.s0Wait c₀) = .s0Count ctx.k₀ := by simp [norm2, hmodP]
      rw [h2]
      have hmodr₀ : step % r₀ = ctx.t₀.1 % r₀ := by
        rw [← Nat.mod_mod_of_dvd step (dvd_mul_right r₀ r₁), hmodP]
      have h1mod : (step + c₀.1) % r₀ = ctx.t₀.1 % r₀ := by
        rw [hmod, Nat.mod_eq_of_lt ctx.t₀.2]
      have hc₀0 : c₀.1 = 0 := fin_val_eq_zero_of_add_mod_eq h1mod hmodr₀
      have hqR₀ : q ∈ (ctx.M.pre^[ctx.k₀]) ctx.T' := by simpa [R₀, hc₀0] using hqR
      have hmodr₁ : step % r₁ = ctx.t₀.1 % r₁ := by
        rw [← Nat.mod_mod_of_dvd step (dvd_mul_left r₁ r₀), hmodP]
      have hadd : (step + ctx.k₀) % r₁ = ctx.b₀ % r₁ := by
        rw [Nat.add_mod, hmodr₁, ← Nat.add_mod]
      exact ctx.norm3_inv C step q (.s0Count ctx.k₀) ⟨le_rfl, hqR₀, hadd⟩
    · have h2 : ctx.norm2 step (.s0Wait c₀) = .s0Wait c₀ := by simp [norm2, hmodP]
      rw [h2]
      have hnotSure : ¬ (ctx.d₀.support ⊆ ctx.R₀ ∧ r₀ = 1) := by
        intro hs
        have hstep0 : step = 0 := hsure hs
        have ht₀0 : ctx.t₀.1 = 0 := by have := ctx.t₀.2; omega
        exact hmodP (by simp [hstep0, ht₀0])
      exact ctx.norm3_inv C step q (.s0Wait c₀) ⟨hqR, hmod, hmodP, hnotSure⟩
  cases m with
  | s0Reach c₀ =>
    by_cases hhit : q ∈ ctx.R₀ ∧ c₀.1 = 0
    · have hq0 : q ∈ (ctx.M.pre^[c₀.1]) ctx.R₀ := by simpa [hhit.2] using hhit.1
      rw [norm, ctx.norm1_s0Reach_pos hhit]
      exact hwait c₀ hq0 hm.2.1 (fun hs => (hm.2.2 hs).1)
    · have hnotSure : ¬ (ctx.d₀.support ⊆ ctx.R₀ ∧ r₀ = 1) := by
        intro hs; have := c₀.2; exact hhit ⟨(hm.2.2 hs).2, by omega⟩
      rw [norm, ctx.norm1_s0Reach_neg hhit]
      exact ctx.norm3_inv C step q (.s0Reach c₀) ⟨hm.1, hm.2.1, hhit, hnotSure⟩
  | s0Wait c₀ => exact hwait c₀ hm.1 hm.2.1 (fun hs => absurd hs hm.2.2)
  | s0Count rem => exact ctx.norm3_inv C step q (.s0Count rem) hm
  | sReach k c₁ => exact ctx.norm3_inv C step q (.sReach k c₁) hm
  | sWait k c₁ => exact ctx.norm3_inv C step q (.sWait k c₁) hm
  | sCount k rem => exact ctx.norm3_inv C step q (.sCount k rem) hm

private theorem hInv (C : ℕ → Option ℕ) (m : ℕ) (ρ : History Q A)
    (hρ : ρ ∈ (ctx.M.historyDist ctx.d₀ (ctx.strat C) m).support) :
    ctx.Inv C m ρ.last (ctx.modeOf C ρ) := by
  induction m generalizing ρ with
  | zero =>
    rw [MDP.historyDist_zero, PMF.mem_support_map_iff] at hρ
    rcases hρ with ⟨q, hq, rfl⟩
    exact ctx.norm_inv C 0 q (.s0Reach ctx.t₀)
      ⟨ctx.hAS₀ q hq, by simp [Nat.mod_eq_of_lt ctx.t₀.2], fun hs => ⟨rfl, hs.1 hq⟩⟩
  | succ m ih =>
    obtain ⟨ρ₀, a, q', rfl, hρ₀, ha, hq'⟩ := mem_support_historyDist_succ ctx.M _ _ hρ
    have hlen := ctx.M.len_eq_of_mem_support_historyDist ctx.d₀ (ctx.strat C) hρ₀
    have hI0 := ih ρ₀ hρ₀
    simp only [modeOf, hlen]
    refine ctx.norm_inv C (m + 1) q' _ ?_
    cases hmod : ctx.modeOf C ρ₀ with
    | s0Reach c₀ =>
      rw [hmod] at hI0
      rw [show a = ctx.actR₀ (ρ₀.last, c₀) by
        simpa [strat, hmod, PMF.mem_support_pure_iff] using ha] at hq'
      have hnotT : (ρ₀.last, c₀) ∉ ctx.R₀ ×ˢ {ctx.z₀} := fun ⟨h1, h2⟩ =>
        hI0.2.2.1 ⟨h1, congrArg Fin.val (Set.mem_singleton_iff.mp h2)⟩
      have hsupp_N : (q', decFin r₀ c₀) ∈
          (ctx.N₀.delta (ρ₀.last, c₀) (ctx.actR₀ (ρ₀.last, c₀))).support := by
        rw [MDP.trackCounter_delta, PMF.mem_support_map_iff]; exact ⟨q', hq', by rw [decFin_eq_mk]⟩
      exact ⟨ctx.hactR₀_stay _ hI0.1 hnotT hsupp_N, by rw [decFin_add_mod, hI0.2.1],
        fun hs => absurd hs hI0.2.2.2⟩
    | s0Wait c₀ =>
      rw [hmod] at hI0
      rw [show a = ctx.actCyc₀ c₀ ρ₀.last by
        simpa [strat, hmod, PMF.mem_support_pure_iff] using ha] at hq'
      rcases ctx.hactCyc₀ with hs | hcyc
      · exact absurd hs hI0.2.2.2
      · exact ⟨hcyc c₀ ρ₀.last hI0.1 hq', by rw [decFin_add_mod, hI0.2.1], hI0.2.2.2⟩
    | s0Count rem =>
      rw [hmod] at hI0
      rw [show a = ctx.actCnt (rem - 1) ρ₀.last by
        simpa [strat, hmod, PMF.mem_support_pure_iff] using ha] at hq'
      refine ⟨Nat.le_trans (Nat.sub_le rem 1) hI0.2.1,
        ctx.hactCnt (rem - 1) ρ₀.last ((Nat.sub_add_cancel hI0.1).symm ▸ hI0.2.2.1) hq', ?_⟩
      have := hI0.1; rw [show m + 1 + (rem - 1) = m + rem by omega, hI0.2.2.2]
    | sReach k c₁ =>
      rw [hmod] at hI0
      rw [show a = ctx.actR₁ (ρ₀.last, c₁) by
        simpa [strat, hmod, PMF.mem_support_pure_iff] using ha] at hq'
      have hnotT : (ρ₀.last, c₁) ∉ ctx.R₁ ×ˢ {ctx.z₁} := fun ⟨h1, h2⟩ =>
        hI0.2.2.2 ⟨h1, congrArg Fin.val (Set.mem_singleton_iff.mp h2)⟩
      have hsupp_N : (q', decFin r₁ c₁) ∈
          (ctx.N₁.delta (ρ₀.last, c₁) (ctx.actR₁ (ρ₀.last, c₁))).support := by
        rw [MDP.trackCounter_delta, PMF.mem_support_map_iff]; exact ⟨q', hq', by rw [decFin_eq_mk]⟩
      exact ⟨hI0.1, ctx.hactR₁_stay _ hI0.2.1 hnotT hsupp_N, by rw [decFin_add_mod, hI0.2.2.1]⟩
    | sWait k c₁ =>
      rw [hmod] at hI0
      rw [show a = ctx.actCyc₁ c₁ ρ₀.last by
        simpa [strat, hmod, PMF.mem_support_pure_iff] using ha] at hq'
      exact ⟨hI0.1, ctx.hactCyc₁ c₁ ρ₀.last hI0.2.1 hq', by rw [decFin_add_mod, hI0.2.2.1]⟩
    | sCount k rem =>
      rw [hmod] at hI0
      rw [show a = ctx.actCnt (rem - 1) ρ₀.last by
        simpa [strat, hmod, PMF.mem_support_pure_iff] using ha] at hq'
      refine ⟨hI0.1, Nat.le_trans (Nat.sub_le rem 1) hI0.2.2.1,
        ctx.hactCnt (rem - 1) ρ₀.last ((Nat.sub_add_cancel hI0.2.1).symm ▸ hI0.2.2.2.1) hq', ?_⟩
      have := hI0.2.1; rw [show m + 1 + (rem - 1) = m + rem by omega, hI0.2.2.2.2]

private theorem norm4_mono_stage (q : Q) (m : StageMode r₀ r₁) :
    m.stage ≤ (ctx.norm4 q m).stage := by
  classical cases m <;> simp only [norm4]
  all_goals first | exact le_rfl | (split_ifs <;> exact le_rfl)

private theorem norm5_mono_stage (C : ℕ → Option ℕ) (step : ℕ) (m : StageMode r₀ r₁) :
    m.stage ≤ (ctx.norm5 C step m).stage := by
  cases m with
  | sWait k c₁ =>
    simp only [norm5]; cases C k with | none => exact le_rfl | some _ => dsimp; split_ifs <;> rfl
  | _ => exact le_rfl

private theorem norm_mono_stage (C : ℕ → Option ℕ) (step : ℕ) (q : Q)
    (m : StageMode r₀ r₁) : m.stage ≤ (ctx.norm C step q m).stage := by
  have h1 : m.stage ≤ (ctx.norm1 q m).stage := by
    classical cases m <;> simp [norm1, StageMode.stage]
  have h2 : (ctx.norm1 q m).stage ≤ (ctx.norm2 step (ctx.norm1 q m)).stage := by
    cases ctx.norm1 q m <;> simp [norm2, StageMode.stage]
  have h3 : ∀ x, x.stage ≤ (ctx.norm3 x).stage := by
    intro x; cases x with
    | s0Count rem | sCount _ rem => cases rem <;> simp [norm3, StageMode.stage]
    | _ => exact le_rfl
  exact (((h1.trans h2).trans (h3 _)).trans (ctx.norm4_mono_stage q _)).trans
    (ctx.norm5_mono_stage C step _)

private theorem step_mono_stage (C : ℕ → Option ℕ) (ρ : History Q A) (a : A) (q' : Q) :
    (ctx.modeOf C ρ).stage ≤ (ctx.modeOf C (.step ρ a q')).stage := by
  simp only [modeOf]
  rw [show (ctx.modeOf C ρ).stage = (ctx.stepRaw (ctx.modeOf C ρ)).stage by
    cases ctx.modeOf C ρ <;> rfl]
  exact ctx.norm_mono_stage C (ρ.len + 1) q' _

private theorem app_mono_stage (C : ℕ → Option ℕ) (ρ₁ ρ₂ : History Q A) :
    (ctx.modeOf C ρ₁).stage ≤ (ctx.modeOf C (ρ₁.append ρ₂)).stage := by
  induction ρ₂ with
  | start _ => exact le_rfl
  | step ρ₂ a q ih => exact ih.trans (ctx.step_mono_stage C (ρ₁.append ρ₂) a q)

private theorem norm_mono_wait (C : ℕ → Option ℕ) (step : ℕ) (q : Q) (m₀ : ℕ)
    (m : StageMode r₀ r₁) (hw : m.reachedWait m₀) :
    (ctx.norm C step q m).reachedWait m₀ := by
  classical
  have h1 : ∀ x : StageMode r₀ r₁, x.reachedWait m₀ → (ctx.norm1 q x).reachedWait m₀ := by
    intro x hx
    cases x with | s0Reach _ => simp only [norm1]; split_ifs <;> exact hx | _ => exact hx
  have h2 : ∀ x : StageMode r₀ r₁, x.reachedWait m₀ → (ctx.norm2 step x).reachedWait m₀ := by
    intro x hx
    cases x with | s0Wait _ => simp only [norm2]; split_ifs <;> exact hx | _ => exact hx
  have h3 : ∀ x : StageMode r₀ r₁, x.reachedWait m₀ → (ctx.norm3 x).reachedWait m₀ := by
    intro x hx
    cases x with
    | s0Count rem =>
      have hm0 : m₀ = 0 := hx; subst hm0; cases rem <;> simp [norm3, StageMode.reachedWait]
    | sCount k rem =>
      have hle : m₀ ≤ k := hx; cases rem <;> simp [norm3, StageMode.reachedWait] <;> omega
    | _ => exact hx
  have h4 : ∀ x : StageMode r₀ r₁, x.reachedWait m₀ → (ctx.norm4 q x).reachedWait m₀ := by
    intro x hx
    cases x with
    | sReach k _ =>
      have hlt : m₀ < k := hx
      simp only [norm4]; split_ifs <;> simp [StageMode.reachedWait] <;> omega
    | _ => exact hx
  have h5 : ∀ x : StageMode r₀ r₁, x.reachedWait m₀ → (ctx.norm5 C step x).reachedWait m₀ := by
    intro x hx; cases x with
    | sWait k _ =>
      simp only [norm5]; cases C k with | none => exact hx | some _ => dsimp; split_ifs <;> exact hx
    | _ => exact hx
  exact h5 _ (h4 _ (h3 _ (h2 _ (h1 _ hw))))

private theorem step_mono_wait (C : ℕ → Option ℕ) (m₀ : ℕ) (ρ : History Q A) (a : A) (q' : Q)
    (hw : (ctx.modeOf C ρ).reachedWait m₀) : (ctx.modeOf C (.step ρ a q')).reachedWait m₀ := by
  simp only [modeOf]
  exact ctx.norm_mono_wait C (ρ.len + 1) q' m₀ _
    (by cases h : ctx.modeOf C ρ <;> rw [h] at hw <;> exact hw)

private theorem app_mono_wait (C : ℕ → Option ℕ) (m₀ : ℕ) (ρ₁ ρ₂ : History Q A)
    (hw : (ctx.modeOf C ρ₁).reachedWait m₀) : (ctx.modeOf C (ρ₁.append ρ₂)).reachedWait m₀ := by
  induction ρ₂ with
  | start _ => exact hw
  | step ρ₂ a q ih => exact ctx.step_mono_wait C m₀ (ρ₁.append ρ₂) a q ih

private theorem norm_eq_s0Reach {C : ℕ → Option ℕ} {step : ℕ} {q : Q}
    {m : StageMode r₀ r₁} {c : Fin r₀} (h : ctx.norm C step q m = .s0Reach c) :
    m = .s0Reach c ∧ ¬ (q ∈ ctx.R₀ ∧ c.1 = 0) := by
  classical
  have h5 : ∀ x, ctx.norm5 C step x = .s0Reach c → x = .s0Reach c := by
    intro x hx; cases x with
    | sWait k _ =>
      simp only [norm5] at hx
      cases hCk : C k with
      | none => simp [hCk] at hx
      | some _ => simp only [hCk] at hx; split_ifs at hx
    | _ => exact hx
  have h4 : ∀ x, ctx.norm4 q x = .s0Reach c → x = .s0Reach c := by
    intro x hx
    cases x with | sReach _ _ => simp only [norm4] at hx; split_ifs at hx | _ => exact hx
  have h3 : ∀ x, ctx.norm3 x = .s0Reach c → x = .s0Reach c := by
    intro x hx; cases x with
    | s0Count rem | sCount _ rem => cases rem <;> simp [norm3] at hx
    | _ => exact hx
  have h2 : ∀ x, ctx.norm2 step x = .s0Reach c → x = .s0Reach c := by
    intro x hx; cases x with | s0Wait _ => simp only [norm2] at hx; split_ifs at hx | _ => exact hx
  have h1 := h2 _ (h3 _ (h4 _ (h5 _ h)))
  cases m with
  | s0Reach c₀ =>
    by_cases hhit : q ∈ ctx.R₀ ∧ c₀.1 = 0
    · rw [ctx.norm1_s0Reach_pos hhit] at h1; cases h1
    · rw [ctx.norm1_s0Reach_neg hhit] at h1; cases h1; exact ⟨rfl, hhit⟩
  | _ => simp [norm1] at h1

private theorem mem_support_append_historyDist (C : ℕ → Option ℕ) {m₁ d : ℕ} {ρ₁ ρ₂ : History Q A}
    (hρ₁ : ρ₁ ∈ (ctx.M.historyDist ctx.d₀ (ctx.strat C) m₁).support)
    (hρ₂ : ρ₂ ∈ (ctx.M.historyDist (PMF.pure ρ₁.last) ((ctx.strat C).shift ρ₁) d).support) :
    ρ₁.append ρ₂ ∈ (ctx.M.historyDist ctx.d₀ (ctx.strat C) (m₁ + d)).support := by
  rw [historyDist_add, PMF.mem_support_bind_iff]
  exact ⟨ρ₁, hρ₁, by rw [PMF.mem_support_map_iff]; exact ⟨ρ₂, hρ₂, rfl⟩⟩

private theorem potential_iter_le (C : ℕ → Option ℕ) (Pinv : History Q A → Prop)
    (eta : ℕ → StageMode r₀ r₁ → ℕ) (m₁ : ℕ)
    (hstep : ∀ ρ a q', m₁ ≤ ρ.len → Pinv ρ → ctx.Inv C ρ.len ρ.last (ctx.modeOf C ρ) →
      Pinv (.step ρ a q') ∧
        eta (ρ.len + 1) (ctx.modeOf C (.step ρ a q')) ≤ eta ρ.len (ctx.modeOf C ρ) - 1)
    (d : ℕ) (ρ₁ : History Q A) (hρ₁ : ρ₁ ∈ (ctx.M.historyDist ctx.d₀ (ctx.strat C) m₁).support)
    (hP₁ : Pinv ρ₁)
    (ρ₂ : History Q A)
    (hρ₂ : ρ₂ ∈ (ctx.M.historyDist (PMF.pure ρ₁.last) ((ctx.strat C).shift ρ₁) d).support) :
    Pinv (ρ₁.append ρ₂) ∧
      eta (m₁ + d) (ctx.modeOf C (ρ₁.append ρ₂)) ≤ eta m₁ (ctx.modeOf C ρ₁) - d := by
  have hlen₁ := ctx.M.len_eq_of_mem_support_historyDist ctx.d₀ (ctx.strat C) hρ₁
  induction d generalizing ρ₂ with
  | zero =>
    rw [MDP.historyDist_zero, PMF.mem_support_map_iff] at hρ₂
    rcases hρ₂ with ⟨_, _, rfl⟩
    simp [History.append_start, hP₁]
  | succ d ih =>
    obtain ⟨ρ₀, a, q', rfl, hρ₀, _, _⟩ := mem_support_historyDist_succ ctx.M _ _ hρ₂
    obtain ⟨hP0, heta0⟩ := ih ρ₀ hρ₀
    have hlen₀ := ctx.M.len_eq_of_mem_support_historyDist (PMF.pure ρ₁.last)
      ((ctx.strat C).shift ρ₁) hρ₀
    have hlen_app : (ρ₁.append ρ₀).len = m₁ + d := by rw [history_len_append, hlen₁, hlen₀]
    have hI0 := ctx.hInv C (m₁ + d) (ρ₁.append ρ₀) (ctx.mem_support_append_historyDist C hρ₁ hρ₀)
    rw [← hlen_app] at hI0
    obtain ⟨hP1, heta1⟩ := hstep (ρ₁.append ρ₀) a q' (by omega) hP0 hI0
    rw [hlen_app] at heta1
    refine ⟨by simpa [History.append_step] using hP1, ?_⟩
    simp only [History.append_step, ← Nat.add_assoc]; omega

private theorem exists_reach_decay_pow_le {S : Type*} [Fintype S] [Nonempty S]
    (N : MDP S A) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    0 ≤ 1 - N.minPosProb ^ k ∧ ∃ L : ℕ, (1 - N.minPosProb ^ k) ^ L ≤ ε := by
  have hnn : 0 ≤ 1 - N.minPosProb ^ k := by
    linarith [pow_le_one₀ (le_of_lt N.minPosProb_pos) N.minPosProb_le_one (n := k)]
  have hlt : 1 - N.minPosProb ^ k < 1 := by linarith [pow_pos N.minPosProb_pos k]
  exact ⟨hnn, exists_pow_le hnn hlt hε⟩

private theorem hS1 (C : ℕ → Option ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ T₁ : ℕ, 1 - ε ≤ probMass (ctx.M.historyDist ctx.d₀ (ctx.strat C) T₁)
      {ρ | 1 ≤ (ctx.modeOf C ρ).stage} := by
  classical
  let ctr0 : History Q A → Option (Fin r₀) := fun ρ =>
    match ctx.modeOf C ρ with
    | .s0Reach c₀ => some c₀
    | _ => none
  have hctr0_step : ∀ ρ a q' c, ctr0 (.step ρ a q') = some c →
      ∃ c', c = decFin r₀ c' ∧ ctr0 ρ = some c' ∧
        ctx.strat C ρ = PMF.pure (ctx.actR₀ (ρ.last, c')) ∧ (q', c) ∉ ctx.R₀ ×ˢ {ctx.z₀} := by
    intro ρ a q' c hc
    have hstep_eq : ctx.modeOf C (.step ρ a q') = .s0Reach c := by
      cases h : ctx.modeOf C (.step ρ a q') with
      | s0Reach c₀ => simp only [ctr0, h, Option.some.injEq] at hc; rw [hc]
      | _ => simp [ctr0, h] at hc
    obtain ⟨hraw, hnot⟩ := ctx.norm_eq_s0Reach hstep_eq
    cases hmod : ctx.modeOf C ρ with
    | s0Reach c' =>
      rw [hmod] at hraw
      simp only [stepRaw, StageMode.s0Reach.injEq] at hraw
      refine ⟨c', hraw.symm, by simp [ctr0, hmod], by simp [strat, hmod], ?_⟩
      rintro ⟨h1, h2⟩
      exact hnot ⟨h1, congrArg Fin.val (Set.mem_singleton_iff.mp h2)⟩
    | _ => rw [hmod] at hraw; simp [stepRaw] at hraw
  let eta0 : ℕ → StageMode r₀ r₁ → ℕ
    | _, .s0Reach _ => ctx.P + ctx.k₀ + 1
    | s, .s0Wait _ => (ctx.t₀.1 + ctx.P - s % ctx.P) % ctx.P + ctx.k₀
    | _, .s0Count rem => rem
    | _, _ => 0
  have heta0_zero_of_stage : ∀ s m, 1 ≤ m.stage → eta0 s m = 0 := by
    intro s m hm
    cases m <;> simp [StageMode.stage] at hm <;> rfl
  have heta0_step : ∀ ρ a q', (ctr0 ρ).isNone → ctx.Inv C ρ.len ρ.last (ctx.modeOf C ρ) →
      (ctr0 (.step ρ a q')).isNone ∧
      eta0 (ρ.len + 1) (ctx.modeOf C (.step ρ a q')) ≤ eta0 ρ.len (ctx.modeOf C ρ) - 1 := by
    intro ρ a q' hnone hI
    have hnone' : (ctr0 (.step ρ a q')).isNone := by
      cases hres : ctr0 (.step ρ a q') with
      | none => rfl
      | some c =>
        obtain ⟨_, _, hc', _, _⟩ := hctr0_step ρ a q' c hres
        simp [hc'] at hnone
    refine ⟨hnone', ?_⟩
    cases hmod : ctx.modeOf C ρ with
    | s0Reach _ => simp [ctr0, hmod] at hnone
    | s0Wait c₀ =>
      rw [hmod] at hI
      have hdist := modDist_succ ctx.P_pos ctx.t₀_lt_P hI.2.2.1
      by_cases hmodP : (ρ.len + 1) % ctx.P = ctx.t₀.1
      · have h0 : (ctx.t₀.1 + ctx.P - (ρ.len + 1) % ctx.P) % ctx.P = 0 := by
          rw [hmodP, Nat.add_sub_cancel_left, Nat.mod_self]
        rw [h0, zero_add] at hdist
        have h2 : ctx.norm2 (ρ.len + 1) (.s0Wait (decFin r₀ c₀)) = .s0Count ctx.k₀ := by
          simp [norm2, hmodP]
        have hstep : ctx.modeOf C (.step ρ a q') =
            ctx.norm5 C (ρ.len + 1) (ctx.norm4 q' (ctx.norm3 (.s0Count ctx.k₀))) := by
          simp only [modeOf, hmod, stepRaw, norm, norm1, h2]
        rw [hstep]
        cases hk₀ : ctx.k₀ with
        | zero =>
          have hstg : 1 ≤ (ctx.norm5 C (ρ.len + 1) (ctx.norm4 q' (ctx.norm3 (.s0Count 0)))).stage :=
            (show 1 ≤ (ctx.norm3 (.s0Count 0)).stage by simp [norm3, StageMode.stage]).trans
              ((ctx.norm4_mono_stage q' _).trans (ctx.norm5_mono_stage C _ _))
          rw [heta0_zero_of_stage _ _ hstg]; exact Nat.zero_le _
        | succ k' =>
          simp only [norm3, norm4, norm5, eta0]; omega
      · have h2 : ctx.norm2 (ρ.len + 1) (.s0Wait (decFin r₀ c₀)) = .s0Wait (decFin r₀ c₀) := by
          simp [norm2, hmodP]
        have hstep : ctx.modeOf C (.step ρ a q') = .s0Wait (decFin r₀ c₀) := by
          simp only [modeOf, hmod, stepRaw, norm, norm1, h2, norm3, norm4, norm5]
        rw [hstep]; simp only [eta0]; omega
    | s0Count rem =>
      rw [hmod] at hI
      have hstep : ctx.modeOf C (.step ρ a q') =
          ctx.norm5 C (ρ.len + 1) (ctx.norm4 q' (ctx.norm3 (.s0Count (rem - 1)))) := by
        simp only [modeOf, hmod, stepRaw, norm, norm1, norm2]
      rw [hstep]
      cases hrem : rem - 1 with
      | zero =>
        have hstg : 1 ≤ (ctx.norm5 C (ρ.len + 1) (ctx.norm4 q' (ctx.norm3 (.s0Count 0)))).stage :=
          (show 1 ≤ (ctx.norm3 (.s0Count 0)).stage by simp [norm3, StageMode.stage]).trans
            ((ctx.norm4_mono_stage q' _).trans (ctx.norm5_mono_stage C _ _))
        exact le_trans (le_of_eq (heta0_zero_of_stage _ _ hstg)) (Nat.zero_le _)
      | succ rem' => simp only [norm3, norm4, norm5, eta0]; omega
    | sReach _ _ | sWait _ _ | sCount _ _ =>
      have h1 : 1 ≤ (ctx.modeOf C ρ).stage := by rw [hmod] at hI ⊢; exact hI.1
      exact le_trans (le_of_eq (heta0_zero_of_stage _ _ (h1.trans (ctx.step_mono_stage C ρ a q'))))
        (Nat.zero_le _)
  have heta0_iter : ∀ m₁ d ρ₁, ρ₁ ∈ (ctx.M.historyDist ctx.d₀ (ctx.strat C) m₁).support →
      (ctr0 ρ₁).isNone →
      ∀ ρ₂ ∈ (ctx.M.historyDist (PMF.pure ρ₁.last) ((ctx.strat C).shift ρ₁) d).support,
        (ctr0 (ρ₁.append ρ₂)).isNone ∧
        eta0 (m₁ + d) (ctx.modeOf C (ρ₁.append ρ₂)) ≤ eta0 m₁ (ctx.modeOf C ρ₁) - d :=
    fun m₁ d ρ₁ hρ₁ hnone ρ₂ hρ₂ =>
      ctx.potential_iter_le C (fun ρ => (ctr0 ρ).isNone) eta0 m₁
        (fun ρ a q' _ => heta0_step ρ a q') d ρ₁ hρ₁ hnone ρ₂ hρ₂
  obtain ⟨hc0_nn, L, hL⟩ := exists_reach_decay_pow_le ctx.N₀ (Fintype.card Q * r₀) ε hε
  let m₁ := L * (Fintype.card Q * r₀)
  have hdec0 : probMass (ctx.M.historyDist ctx.d₀ (ctx.strat C) m₁) {ρ | (ctr0 ρ).isSome} ≤
      (1 - ctx.N₀.minPosProb ^ (Fintype.card Q * r₀)) ^ L := by
    simpa using probMass_bind_decay_bound ctx.M ctx.d₀ (ctx.strat C) 0 m₁
      (fun ρ => (ctr0 ρ).isSome) (fun _ => True)
      ((1 - ctx.N₀.minPosProb ^ (Fintype.card Q * r₀)) ^ L) (pow_nonneg hc0_nn L)
      (fun ρ₁ hρ₁ _ => by
        cases hctr : ctr0 ρ₁ with
        | none =>
          rw [show probMass (ctx.M.historyDist (PMF.pure ρ₁.last) ((ctx.strat C).shift ρ₁) m₁)
              {ρ₂ | (ctr0 (ρ₁.append ρ₂)).isSome} = 0 by
            rw [probMass_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
            rintro ρ₂ ⟨hρ₂, hsome⟩
            have hnone1 := (heta0_iter 0 m₁ ρ₁ hρ₁ (by simp [hctr]) ρ₂ hρ₂).1
            cases hc : ctr0 (ρ₁.append ρ₂) <;> simp [hc] at hsome hnone1]
          exact pow_nonneg hc0_nn L
        | some c₁ =>
          have hI1 := ctx.hInv C 0 ρ₁ hρ₁
          have hmod1 : ctx.modeOf C ρ₁ = .s0Reach c₁ := by
            cases hm : ctx.modeOf C ρ₁ with
            | s0Reach c' => simp only [ctr0, hm, Option.some.injEq] at hctr; rw [hctr]
            | _ => simp [ctr0, hm] at hctr
          rw [hmod1] at hI1
          have hnotR1 : (ρ₁.last, c₁) ∉ ctx.R₀ ×ˢ {ctx.z₀} := fun ⟨h1, h2⟩ =>
            hI1.2.2.1 ⟨h1, congrArg Fin.val (Set.mem_singleton_iff.mp h2)⟩
          exact probMass_suffix_stay_reach_le ctx.M (ctx.strat C) ctx.R₀ ctx.actR₀ ctr0 ρ₁ c₁
            (fun ρ₀ a q' c hc => hctr0_step (ρ₁.append ρ₀) a q' c hc) hctr hI1.1 hnotR1
            ctx.hactR₀_decay L)
  refine ⟨m₁ + (ctx.P + ctx.k₀), ?_⟩
  have htr : probMass (ctx.M.historyDist ctx.d₀ (ctx.strat C) m₁) {ρ | (ctr0 ρ).isNone} ≤
      probMass (ctx.M.historyDist ctx.d₀ (ctx.strat C) (m₁ + (ctx.P + ctx.k₀)))
        {ρ | 1 ≤ (ctx.modeOf C ρ).stage} := by
    refine probMass_step_transfer ctx.M ctx.d₀ (ctx.strat C) m₁ (ctx.P + ctx.k₀) _ _
      fun ρ₁ hρ₁ hnone ρ₂ hρ₂ => ?_
    have hI₁ := ctx.hInv C m₁ ρ₁ hρ₁
    have hI₂ := ctx.hInv C (m₁ + (ctx.P + ctx.k₀)) (ρ₁.append ρ₂)
      (ctx.mem_support_append_historyDist C hρ₁ hρ₂)
    obtain ⟨hnone2, heta2⟩ := heta0_iter m₁ (ctx.P + ctx.k₀) ρ₁ hρ₁ hnone ρ₂ hρ₂
    have heta_le : eta0 m₁ (ctx.modeOf C ρ₁) ≤ ctx.P + ctx.k₀ := by
      cases hm : ctx.modeOf C ρ₁ with
      | s0Reach _ => simp [ctr0, hm] at hnone
      | s0Wait _ =>
        simp only [eta0]; have := Nat.mod_lt (ctx.t₀.1 + ctx.P - m₁ % ctx.P) ctx.P_pos; omega
      | s0Count rem => rw [hm] at hI₁; simp only [Inv] at hI₁; simp only [eta0]; omega
      | _ => simp [eta0]
    have heta0_eq : eta0 (m₁ + (ctx.P + ctx.k₀)) (ctx.modeOf C (ρ₁.append ρ₂)) = 0 := by omega
    cases hm2 : ctx.modeOf C (ρ₁.append ρ₂) with
    | s0Reach _ => simp [ctr0, hm2] at hnone2
    | s0Wait _ =>
      rw [hm2] at heta0_eq hI₂; simp only [eta0] at heta0_eq
      set r := (m₁ + (ctx.P + ctx.k₀)) % ctx.P
      have hlt : r < ctx.P := Nat.mod_lt _ ctx.P_pos
      have htlt := ctx.t₀_lt_P
      have h0 : (ctx.t₀.1 + ctx.P - r) % ctx.P = 0 := by omega
      have heq_mod : r = ctx.t₀.1 := by
        by_cases hle : r ≤ ctx.t₀.1
        · rw [show ctx.t₀.1 + ctx.P - r = (ctx.t₀.1 - r) + ctx.P by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at h0; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
      exact absurd heq_mod hI₂.2.2.1
    | s0Count _ =>
      rw [hm2] at heta0_eq hI₂; simp only [Inv] at hI₂; simp only [eta0] at heta0_eq; omega
    | sReach _ _ | sWait _ _ | sCount _ _ => rw [hm2] at hI₂; exact hI₂.1
  rw [show {ρ : History Q A | (ctr0 ρ).isNone} = {ρ | (ctr0 ρ).isSome}ᶜ by ext; simp,
    probMass_compl] at htr
  linarith

private theorem hS2 (C : ℕ → Option ℕ) (m : ℕ) (hm : 1 ≤ m)
    (hstage : ∀ ε : ℝ, 0 < ε → ∃ T₁, 1 - ε ≤ probMass (ctx.M.historyDist ctx.d₀ (ctx.strat C) T₁)
      {ρ | m ≤ (ctx.modeOf C ρ).stage})
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T₂, 1 - ε ≤ probMass (ctx.M.historyDist ctx.d₀ (ctx.strat C) T₂)
      {ρ | (ctx.modeOf C ρ).reachedWait m} := by
  classical
  obtain ⟨T₁, hT₁⟩ := hstage (ε / 2) (by linarith)
  obtain ⟨_, L, hL⟩ := exists_reach_decay_pow_le ctx.N₁ (Fintype.card Q * r₁) (ε / 2) (by linarith)
  let D := L * (Fintype.card Q * r₁)
  refine ⟨T₁ + D, ?_⟩
  let ctrM : History Q A → Option (Fin r₁) := fun ρ =>
    match ctx.modeOf C ρ with
    | .sReach k c₁ => if k = m then some c₁ else none
    | _ => none
  have hbd := probMass_bind_decay_bound ctx.M ctx.d₀ (ctx.strat C) T₁ D
    (fun ρ => ¬ (ctx.modeOf C ρ).reachedWait m)
    (fun ρ₁ => m ≤ (ctx.modeOf C ρ₁).stage)
    (ε / 2) (by linarith)
    (fun ρ₁ hρ₁ hge => by
      by_cases hw₁ : (ctx.modeOf C ρ₁).reachedWait m
      · have hzero : probMass (ctx.M.historyDist (PMF.pure ρ₁.last) ((ctx.strat C).shift ρ₁) D)
            {ρ₂ | ¬ (ctx.modeOf C (ρ₁.append ρ₂)).reachedWait m} = 0 := by
          rw [probMass_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
          rintro ρ₂ ⟨_, hnotw⟩
          exact hnotw (ctx.app_mono_wait C m ρ₁ ρ₂ hw₁)
        rw [hzero]; linarith
      · obtain ⟨c₁, hc₁⟩ := StageMode.eq_sReach_of_stage_not_wait hm hge hw₁
        have hI₁ := ctx.hInv C T₁ ρ₁ hρ₁
        rw [hc₁] at hI₁
        have hnotR₁ : (ρ₁.last, c₁) ∉ ctx.R₁ ×ˢ {ctx.z₁} := by
          rintro ⟨h1, h2⟩
          exact hI₁.2.2.2 ⟨h1, congrArg Fin.val (Set.mem_singleton_iff.mp h2)⟩
        have hctr₁ : ctrM ρ₁ = some c₁ := by simp [ctrM, hc₁]
        have hStep : ∀ ρ₀ a q' c, ctrM (.step (ρ₁.append ρ₀) a q') = some c →
            ∃ c', c = decFin r₁ c' ∧ ctrM (ρ₁.append ρ₀) = some c' ∧
              ctx.strat C (ρ₁.append ρ₀) = PMF.pure (ctx.actR₁ ((ρ₁.append ρ₀).last, c')) ∧
              (q', c) ∉ ctx.R₁ ×ˢ {ctx.z₁} := by
          intro ρ₀ a q' c hc
          have hstep_mod : ctx.modeOf C (.step (ρ₁.append ρ₀) a q') = .sReach m c := by
            cases hres : ctx.modeOf C (.step (ρ₁.append ρ₀) a q') with
            | sReach k c₀ =>
              simp only [ctrM, hres] at hc
              split_ifs at hc with hkm
              cases Option.some.inj hc; rw [hkm]
            | _ => simp [ctrM, hres] at hc
          have hnotw_step : ¬ (ctx.modeOf C (.step (ρ₁.append ρ₀) a q')).reachedWait m := by
            simp [hstep_mod, StageMode.reachedWait]
          have hnotw : ¬ (ctx.modeOf C (ρ₁.append ρ₀)).reachedWait m := fun hw =>
            hnotw_step (ctx.step_mono_wait C m (ρ₁.append ρ₀) a q' hw)
          have hge_app : m ≤ (ctx.modeOf C (ρ₁.append ρ₀)).stage :=
            hge.trans (ctx.app_mono_stage C ρ₁ ρ₀)
          obtain ⟨c', hc'⟩ := StageMode.eq_sReach_of_stage_not_wait hm hge_app hnotw
          by_cases hhit : q' ∈ ctx.R₁ ∧ (decFin r₁ c').1 = 0
          · exfalso
            have h4 := ctx.norm4_sReach_pos (k := m) hhit
            simp only [modeOf, hc', stepRaw, norm, norm1, norm2, norm3, h4, norm5] at hstep_mod
            cases hCm : C m with
            | none => simp [hCm] at hstep_mod
            | some _ => simp only [hCm] at hstep_mod; split_ifs at hstep_mod
          · have h4 := ctx.norm4_sReach_neg (k := m) hhit
            simp only [modeOf, hc', stepRaw, norm, norm1, norm2, norm3, h4, norm5,
              StageMode.sReach.injEq] at hstep_mod
            cases hstep_mod.2
            refine ⟨c', rfl, by simp [ctrM, hc'], by simp [strat, hc'], ?_⟩
            rintro ⟨h1, h2⟩
            exact hhit ⟨h1, congrArg Fin.val (Set.mem_singleton_iff.mp h2)⟩
        have hsub_set : {ρ₂ | ¬ (ctx.modeOf C (ρ₁.append ρ₂)).reachedWait m} ⊆
            {ρ₂ | (ctrM (ρ₁.append ρ₂)).isSome} := by
          intro ρ₂ hnotw
          obtain ⟨c, hc⟩ :=
            StageMode.eq_sReach_of_stage_not_wait hm (hge.trans (ctx.app_mono_stage C ρ₁ ρ₂)) hnotw
          simp [ctrM, hc]
        have h1 := probMass_mono
          (ctx.M.historyDist (PMF.pure ρ₁.last) ((ctx.strat C).shift ρ₁) D) hsub_set
        have h2 := probMass_suffix_stay_reach_le ctx.M (ctx.strat C) ctx.R₁ ctx.actR₁ ctrM ρ₁ c₁
          hStep hctr₁ hI₁.2.1 hnotR₁ ctx.hactR₁_decay L
        exact (h1.trans h2).trans hL)
  rw [show {ρ₁ : History Q A | ¬ m ≤ (ctx.modeOf C ρ₁).stage} =
      {ρ₁ | m ≤ (ctx.modeOf C ρ₁).stage}ᶜ from rfl, probMass_compl,
    show {ρ : History Q A | ¬ (ctx.modeOf C ρ).reachedWait m} =
      {ρ | (ctx.modeOf C ρ).reachedWait m}ᶜ from rfl, probMass_compl] at hbd
  linarith

private theorem hS3 (C : ℕ → Option ℕ) (m : ℕ) (hm : 1 ≤ m) (tgt : ℕ) (hCm : C m = some tgt)
    (hwait : ∀ ε : ℝ, 0 < ε → ∃ T₂, 1 - ε ≤ probMass (ctx.M.historyDist ctx.d₀ (ctx.strat C) T₂)
      {ρ | (ctx.modeOf C ρ).reachedWait m})
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T₃, 1 - ε ≤ probMass (ctx.M.historyDist ctx.d₀ (ctx.strat C) T₃)
      {ρ | m + 1 ≤ (ctx.modeOf C ρ).stage} := by
  obtain ⟨T₂, hT₂⟩ := hwait ε hε
  let S := tgt - (ctx.k₁ + 1)
  let M₂ := max T₂ S
  have hM₂_wait : 1 - ε ≤ probMass (ctx.M.historyDist ctx.d₀ (ctx.strat C) M₂)
      {ρ | (ctx.modeOf C ρ).reachedWait m} := by
    have htr := probMass_step_transfer ctx.M ctx.d₀ (ctx.strat C) T₂ (M₂ - T₂)
      (fun ρ => (ctx.modeOf C ρ).reachedWait m) (fun ρ => (ctx.modeOf C ρ).reachedWait m)
      fun ρ₁ _ hw₁ ρ₂ _ => ctx.app_mono_wait C m ρ₁ ρ₂ hw₁
    rw [Nat.add_sub_cancel' (le_max_left T₂ S)] at htr; exact hT₂.trans htr
  let etaM : StageMode r₀ r₁ → ℕ
    | .sWait k c₁ => if k = m then c₁.1 + (ctx.k₁ + 1) else 0
    | .sCount k rem => if k = m then rem else 0
    | _ => 0
  have hetaM_zero_of_gt : ∀ mode : StageMode r₀ r₁, m + 1 ≤ mode.stage → etaM mode = 0 := by
    intro mode hgt; cases mode with
    | s0Reach _ | s0Wait _ | s0Count _ | sReach _ _ => rfl
    | sWait k _ | sCount k _ => simp only [StageMode.stage] at hgt; simp [etaM, show k ≠ m by omega]
  have hetaM_step : ∀ ρ a q', S ≤ ρ.len → (ctx.modeOf C ρ).reachedWait m →
      ctx.Inv C ρ.len ρ.last (ctx.modeOf C ρ) →
      etaM (ctx.modeOf C (.step ρ a q')) ≤ etaM (ctx.modeOf C ρ) - 1 := by
    intro ρ a q' hSlen hw hI
    have hgt_close : m + 1 ≤ (ctx.modeOf C ρ).stage →
        ∀ n, etaM (ctx.modeOf C (.step ρ a q')) ≤ n := fun h _ =>
      le_trans (le_of_eq (hetaM_zero_of_gt _ (h.trans (ctx.step_mono_stage C ρ a q'))))
        (Nat.zero_le _)
    cases hmod : ctx.modeOf C ρ with
    | s0Reach _ | s0Wait _ | s0Count _ =>
      rw [hmod] at hw; simp [StageMode.reachedWait] at hw; omega
    | sReach k _ =>
      rw [hmod] at hw
      exact hgt_close (by
        rw [hmod]; simp only [StageMode.stage]; simp only [StageMode.reachedWait] at hw; omega) _
    | sWait k c₁ =>
      rw [hmod] at hw hI
      by_cases hkm : k = m
      · subst hkm
        have hc_pos : 0 < c₁.1 := Nat.pos_of_ne_zero fun hc0 => hI.2.2.2 tgt hCm ⟨hc0, hSlen⟩
        have hdec : (decFin r₁ c₁).1 = c₁.1 - 1 := decFin_val_pos r₁ c₁ hc_pos
        have hstep : ctx.modeOf C (.step ρ a q') =
            if (decFin r₁ c₁).1 = 0 ∧ tgt - (ctx.k₁ + 1) ≤ ρ.len + 1
            then .sCount k (ctx.k₁ + 1) else .sWait k (decFin r₁ c₁) := by
          simp only [modeOf, hmod, stepRaw, norm, norm1, norm2, norm3, norm4, norm5, hCm]
        rw [hstep]
        split_ifs with htrig
        · simp only [etaM, ↓reduceIte]; omega
        · simp only [etaM, ↓reduceIte, hdec]; omega
      · exact hgt_close (by
          rw [hmod]; simp only [StageMode.stage]; simp only [StageMode.reachedWait] at hw; omega) _
    | sCount k rem =>
      rw [hmod] at hw hI
      by_cases hkm : k = m
      · subst hkm
        have hrem1 : 1 ≤ rem := hI.2.1
        have hstep : ctx.modeOf C (.step ρ a q') =
            ctx.norm5 C (ρ.len + 1) (ctx.norm4 q' (ctx.norm3 (.sCount k (rem - 1)))) := by
          simp only [modeOf, hmod, stepRaw, norm, norm1, norm2]
        rw [hstep]
        cases hrem : rem - 1 with
        | zero =>
          have hgt : k + 1 ≤
              (ctx.norm5 C (ρ.len + 1) (ctx.norm4 q' (ctx.norm3 (.sCount k 0)))).stage :=
            (show k + 1 ≤ (ctx.norm3 (.sCount k 0)).stage by simp [norm3, StageMode.stage]).trans
              ((ctx.norm4_mono_stage q' _).trans (ctx.norm5_mono_stage C _ _))
          exact le_trans (le_of_eq (hetaM_zero_of_gt _ hgt)) (Nat.zero_le _)
        | succ rem' => simp only [norm3, norm4, norm5, etaM, ↓reduceIte]; omega
      · exact hgt_close (by
          rw [hmod]; simp only [StageMode.stage]; simp only [StageMode.reachedWait] at hw; omega) _
  have hetaM_iter : ∀ d ρ₁, ρ₁ ∈ (ctx.M.historyDist ctx.d₀ (ctx.strat C) M₂).support →
      (ctx.modeOf C ρ₁).reachedWait m →
      ∀ ρ₂ ∈ (ctx.M.historyDist (PMF.pure ρ₁.last) ((ctx.strat C).shift ρ₁) d).support,
        etaM (ctx.modeOf C (ρ₁.append ρ₂)) ≤ etaM (ctx.modeOf C ρ₁) - d :=
    fun d ρ₁ hρ₁ hw₁ ρ₂ hρ₂ =>
      (ctx.potential_iter_le C (fun ρ => (ctx.modeOf C ρ).reachedWait m) (fun _ x => etaM x) M₂
        (fun ρ a q' hlen hw hI =>
          ⟨ctx.step_mono_wait C m ρ a q' hw,
            hetaM_step ρ a q' ((le_max_right T₂ S).trans hlen) hw hI⟩)
        d ρ₁ hρ₁ hw₁ ρ₂ hρ₂).2
  let D := r₁ + (ctx.k₁ + 1)
  refine ⟨M₂ + D, hM₂_wait.trans ?_⟩
  refine probMass_step_transfer ctx.M ctx.d₀ (ctx.strat C) M₂ D _ _ fun ρ₁ hρ₁ hw₁ ρ₂ hρ₂ => ?_
  have hI₁ := ctx.hInv C M₂ ρ₁ hρ₁
  have hI₂ := ctx.hInv C (M₂ + D) (ρ₁.append ρ₂) (ctx.mem_support_append_historyDist C hρ₁ hρ₂)
  have hw₂ := ctx.app_mono_wait C m ρ₁ ρ₂ hw₁
  have heta2 := hetaM_iter D ρ₁ hρ₁ hw₁ ρ₂ hρ₂
  have heta_le : etaM (ctx.modeOf C ρ₁) ≤ D := by
    cases hm1 : ctx.modeOf C ρ₁ with
    | sWait k c₁ =>
      simp only [etaM]; split_ifs
      · have := c₁.2; omega
      · exact Nat.zero_le _
    | sCount k rem =>
      rw [hm1] at hI₁; simp only [Inv] at hI₁; simp only [etaM]; split_ifs <;> omega
    | _ => simp [etaM]
  have heta0 : etaM (ctx.modeOf C (ρ₁.append ρ₂)) = 0 := by omega
  cases hm2 : ctx.modeOf C (ρ₁.append ρ₂) with
  | s0Reach _ | s0Wait _ | s0Count _ =>
    rw [hm2] at hw₂; simp [StageMode.reachedWait] at hw₂; omega
  | sReach _ _ =>
    rw [hm2] at hw₂; simp only [StageMode.stage]; simp only [StageMode.reachedWait] at hw₂; omega
  | sWait k _ =>
    rw [hm2] at hw₂ heta0; simp only [StageMode.reachedWait] at hw₂; simp only [StageMode.stage]
    by_contra hlt; simp [etaM, show k = m by omega] at heta0
  | sCount k _ =>
    rw [hm2] at hw₂ heta0 hI₂; simp only [StageMode.reachedWait] at hw₂; simp only [StageMode.stage]
    by_contra hlt; simp only [etaM, show k = m by omega, ↓reduceIte] at heta0
    have := hI₂.2.1; omega

private theorem hStage_reach (C : ℕ → Option ℕ) (m : ℕ)
    (hdef : ∀ k, 1 ≤ k → k ≤ m → (C k).isSome) (ε : ℝ) (hε : 0 < ε) :
    ∃ T₂, 1 - ε ≤ probMass (ctx.M.historyDist ctx.d₀ (ctx.strat C) T₂)
      {ρ | (ctx.modeOf C ρ).reachedWait (m + 1)} := by
  have hst : ∀ j ≤ m, ∀ ε' : ℝ, 0 < ε' →
      ∃ T₁, 1 - ε' ≤ probMass (ctx.M.historyDist ctx.d₀ (ctx.strat C) T₁)
        {ρ | j + 1 ≤ (ctx.modeOf C ρ).stage} := by
    intro j; induction j with
    | zero => intro _; exact ctx.hS1 C
    | succ j ih =>
      intro hj
      obtain ⟨tgt, htgt⟩ := Option.isSome_iff_exists.mp (hdef (j + 1) (Nat.succ_pos j) hj)
      exact ctx.hS3 C (j + 1) (Nat.succ_pos j) tgt htgt
        (ctx.hS2 C (j + 1) (Nat.succ_pos j) (ih (Nat.le_of_succ_le hj)))
  exact ctx.hS2 C (m + 1) (Nat.succ_pos m) (hst m le_rfl) ε hε

private def Cap (_ : StageCtx Q A r₀ r₁) (m : ℕ) (mode : StageMode r₀ r₁) : Prop :=
  mode.stage ≤ m + 1 ∧ ∀ rem, mode ≠ .sCount (m + 1) rem

private theorem norm_cap (C : ℕ → Option ℕ) (m : ℕ) (hCnone : C (m + 1) = none)
    (step : ℕ) (q : Q) (mode : StageMode r₀ r₁) (hc : ctx.Cap m mode) :
    ctx.Cap m (ctx.norm C step q mode) := by
  classical
  have hc1 : ∀ x, ctx.Cap m x → ctx.Cap m (ctx.norm1 q x) := fun x hx => by
    cases x <;> simp only [norm1]
    all_goals first | exact hx | (split_ifs; exact ⟨Nat.zero_le _, fun _ h => by cases h⟩; exact hx)
  have hc2 : ∀ x, ctx.Cap m x → ctx.Cap m (ctx.norm2 step x) := fun x hx => by
    cases x <;> simp only [norm2]
    all_goals first | exact hx | (split_ifs; exact ⟨Nat.zero_le _, fun _ h => by cases h⟩; exact hx)
  have hc3 : ∀ x, ctx.Cap m x → ctx.Cap m (ctx.norm3 x) := fun x hx => by
    cases x with
    | s0Count rem =>
      cases rem with
      | zero => exact ⟨Nat.succ_le_succ (Nat.zero_le m), fun _ h => by cases h⟩
      | succ _ => exact hx
    | sCount k rem =>
      cases rem with
      | zero =>
        have h1 := hx.1; simp only [StageMode.stage] at h1
        have hklt : k ≤ m := by by_contra hgt; exact hx.2 0 (by congr; omega)
        exact ⟨by simp [norm3, StageMode.stage]; omega, fun _ h => by simp [norm3] at h⟩
      | succ _ => exact hx
    | _ => exact hx
  have hc4 : ∀ x, ctx.Cap m x → ctx.Cap m (ctx.norm4 q x) := fun x hx => by
    cases x <;> simp only [norm4]
    all_goals first | exact hx | (split_ifs; exact ⟨hx.1, fun _ h => by cases h⟩; exact hx)
  have hc5 : ∀ x, ctx.Cap m x → ctx.Cap m (ctx.norm5 C step x) := fun x hx => by
    cases x with
    | sWait k _ =>
      simp only [norm5]
      by_cases hkm : k = m + 1
      · subst hkm; rw [hCnone]; exact hx
      · cases C k with
        | none => exact hx
        | some _ =>
          dsimp only; split_ifs
          · exact ⟨hx.1, fun _ h => by cases h; exact hkm rfl⟩
          · exact hx
    | _ => exact hx
  exact hc5 _ (hc4 _ (hc3 _ (hc2 _ (hc1 _ hc))))

private theorem hcap (C : ℕ → Option ℕ) (m : ℕ) (hCnone : C (m + 1) = none) (ρ : History Q A) :
    ctx.Cap m (ctx.modeOf C ρ) := by
  induction ρ with
  | start q => exact ctx.norm_cap C m hCnone 0 q _ ⟨Nat.zero_le _, fun _ h => by cases h⟩
  | step ρ _ q ih =>
    simp only [modeOf]
    refine ctx.norm_cap C m hCnone (ρ.len + 1) q _ ?_
    cases h : ctx.modeOf C ρ with
    | s0Reach _ | s0Wait _ | s0Count _ => exact ⟨Nat.zero_le _, fun _ h' => by cases h'⟩
    | sReach _ _ | sWait _ _ => rw [h] at ih; exact ⟨ih.1, fun _ h' => by cases h'⟩
    | sCount k _ => rw [h] at ih; exact ⟨ih.1, fun _ h' => by cases h'; exact ih.2 _ rfl⟩

private theorem hwait_eq_sWait (C : ℕ → Option ℕ) (m : ℕ) (hCnone : C (m + 1) = none)
    (ρ : History Q A) (hw : (ctx.modeOf C ρ).reachedWait (m + 1)) :
    ∃ c₁, ctx.modeOf C ρ = .sWait (m + 1) c₁ := by
  obtain ⟨hstg, hnc⟩ := ctx.hcap C m hCnone ρ
  cases hmod : ctx.modeOf C ρ with
  | s0Reach _ | s0Wait _ | s0Count _ => rw [hmod] at hw; simp [StageMode.reachedWait] at hw
  | sReach _ _ =>
    rw [hmod] at hw hstg; simp [StageMode.reachedWait] at hw; simp [StageMode.stage] at hstg; omega
  | sWait k c₁ =>
    rw [hmod] at hw hstg; simp [StageMode.reachedWait] at hw; simp [StageMode.stage] at hstg
    exact ⟨c₁, by rw [show k = m + 1 by omega]⟩
  | sCount k rem =>
    rw [hmod] at hw hstg hnc; simp [StageMode.reachedWait] at hw; simp [StageMode.stage] at hstg
    exact absurd (by rw [show k = m + 1 by omega]) (hnc rem)

private theorem hagree (C₁ C₂ : ℕ → Option ℕ) (B : ℕ)
    (hCeq : ∀ k, C₁ k = C₂ k ∨
      ((∀ t, C₁ k = some t → B ≤ t - (ctx.k₁ + 1)) ∧ (∀ t, C₂ k = some t → B ≤ t - (ctx.k₁ + 1)))) :
    (∀ ρ, ρ.len < B → ctx.modeOf C₁ ρ = ctx.modeOf C₂ ρ) ∧
    (∀ s ≤ B, ctx.M.historyDist ctx.d₀ (ctx.strat C₁) s =
      ctx.M.historyDist ctx.d₀ (ctx.strat C₂) s) := by
  have hnorm5_eq : ∀ step < B, ∀ mode, ctx.norm5 C₁ step mode = ctx.norm5 C₂ step mode := by
    intro step hstep mode
    cases mode with
    | sWait k c₁ =>
      have hnoop : ∀ C : ℕ → Option ℕ, (∀ t, C k = some t → B ≤ t - (ctx.k₁ + 1)) →
          ctx.norm5 C step (.sWait k c₁) = .sWait k c₁ := fun C hC => by
        simp only [norm5]; cases hCk : C k with
        | none => rfl
        | some t => have := hC t hCk; dsimp only; split_ifs <;> first | omega | rfl
      rcases hCeq k with heq | ⟨h1, h2⟩
      · simp only [norm5, heq]
      · rw [hnoop C₁ h1, hnoop C₂ h2]
    | _ => rfl
  have hmode : ∀ ρ, ρ.len < B → ctx.modeOf C₁ ρ = ctx.modeOf C₂ ρ := by
    intro ρ; induction ρ with
    | start q => intro hlt; exact hnorm5_eq 0 hlt _
    | step ρ _ q ih =>
      intro hlt; simp only [History.len_step] at hlt
      simp only [modeOf, ih (by omega), norm]; exact hnorm5_eq (ρ.len + 1) hlt _
  exact ⟨hmode, historyDist_eq_of_strategy_eq_lt ctx.M ctx.d₀ (ctx.strat C₁) (ctx.strat C₂) B
    fun ρ hlt => by simp only [strat, hmode ρ hlt]⟩

private theorem harrive (C : ℕ → Option ℕ) (hC : ctx.ValidSched C) (m tgt : ℕ)
    (hCm : C (m + 1) = some tgt) (T₂ : ℕ) (hT₂lt : T₂ < tgt - (ctx.k₁ + 1)) :
    probMass (ctx.M.historyDist ctx.d₀ (ctx.strat C) T₂)
        {ρ | ∃ c₁, ctx.modeOf C ρ = .sWait (m + 1) c₁} ≤
      probMass (ctx.M.dist ctx.d₀ (ctx.strat C) tgt) ctx.T' := by
  obtain ⟨_, htgt_ge, htgt_mod⟩ := hC (m + 1) tgt hCm
  let S := tgt - (ctx.k₁ + 1)
  have hS_add : S + (ctx.k₁ + 1) = tgt := Nat.sub_add_cancel htgt_ge
  have hS_mod : S % r₁ = (ctx.b₀ + m * ctx.Δ + ctx.t₁.1) % r₁ := by
    have h1 : (S + (ctx.k₁ + 1)) % r₁ = ((ctx.b₀ + m * ctx.Δ + ctx.t₁.1) + (ctx.k₁ + 1)) % r₁ := by
      rw [hS_add, htgt_mod]; congr 1; simp only [Δ]; ring
    exact mod_eq_of_add_mod_eq (NeZero.pos r₁) h1
  rw [MDP.dist_eq_map_last, probMass_map]
  have hEq_tgt : tgt = T₂ + (tgt - T₂) := (Nat.add_sub_cancel' (by omega)).symm
  rw [hEq_tgt]
  refine probMass_step_transfer ctx.M ctx.d₀ (ctx.strat C) T₂ (tgt - T₂) _ _
    fun ρ₁ hρ₁ hw₁ ρ₂ hρ₂ => ?_
  have hlen₁ := ctx.M.len_eq_of_mem_support_historyDist ctx.d₀ (ctx.strat C) hρ₁
  have htrace : ∀ d ≤ tgt - T₂,
      ∀ ρ₂' ∈ (ctx.M.historyDist (PMF.pure ρ₁.last) ((ctx.strat C).shift ρ₁) d).support,
        (T₂ + d < S → ∃ c', ctx.modeOf C (ρ₁.append ρ₂') = .sWait (m + 1) c') ∧
        (S ≤ T₂ + d → T₂ + d < tgt →
          ctx.modeOf C (ρ₁.append ρ₂') = .sCount (m + 1) (tgt - (T₂ + d))) ∧
        (T₂ + d = tgt → (ρ₁.append ρ₂').last ∈ ctx.T') := by
    intro d
    induction d with
    | zero =>
      intro _ ρ₂' hρ₂'
      rw [MDP.historyDist_zero, PMF.mem_support_map_iff] at hρ₂'
      rcases hρ₂' with ⟨_, _, rfl⟩
      refine ⟨fun _ => by simpa [History.append_start] using hw₁, fun h _ => by omega,
        fun h => by omega⟩
    | succ d ih =>
      intro hd ρ₂' hρ₂'
      obtain ⟨ρ₀, a, q', rfl, hρ₀, ha, hq'⟩ := mem_support_historyDist_succ ctx.M _ _ hρ₂'
      obtain ⟨ih1, ih2, _⟩ := ih (Nat.le_of_succ_le hd) ρ₀ hρ₀
      have hlen₀ := ctx.M.len_eq_of_mem_support_historyDist (PMF.pure ρ₁.last)
        ((ctx.strat C).shift ρ₁) hρ₀
      have hlen_app : (ρ₁.append ρ₀).len = T₂ + d := by rw [history_len_append, hlen₁, hlen₀]
      have hfirst₀ := historyDist_pure_first ctx.M ρ₁.last ((ctx.strat C).shift ρ₁) d ρ₀ hρ₀
      have hlast_app : (ρ₁.append ρ₀).last = ρ₀.last := history_last_append_of_eq hfirst₀.symm
      have hI0 := ctx.hInv C (T₂ + d) (ρ₁.append ρ₀)
        (ctx.mem_support_append_historyDist C hρ₁ hρ₀)
      refine ⟨?_, ?_, ?_⟩
      · intro hlt
        obtain ⟨c', hc'⟩ := ih1 (by omega)
        refine ⟨decFin r₁ c', ?_⟩
        simp only [History.append_step, modeOf, hc', stepRaw, hlen_app, norm, norm1, norm2, norm3,
          norm4, norm5, hCm]
        split_ifs with h
        · omega
        · rfl
      · intro hge hlt
        by_cases heqS : T₂ + d + 1 = S
        · obtain ⟨c', hc'⟩ := ih1 (by omega)
          rw [hc'] at hI0
          have hadd_mod : (S + (decFin r₁ c').1) % r₁ =
              (ctx.b₀ + m * ctx.Δ + ctx.t₁.1) % r₁ := by
            rw [← heqS, decFin_add_mod]; simpa using hI0.2.2.1
          have hc0 : (decFin r₁ c').1 = 0 :=
            fin_val_eq_zero_of_add_mod_eq hadd_mod hS_mod
          simp only [History.append_step, modeOf, hc', stepRaw, hlen_app, norm, norm1, norm2, norm3,
            norm4, norm5, hCm]
          have htrig : (decFin r₁ c').1 = 0 ∧ tgt - (ctx.k₁ + 1) ≤ T₂ + d + 1 := ⟨hc0, by omega⟩
          simp only [htrig, and_self, ↓reduceIte]
          congr 1; omega
        · have hprev := ih2 (by omega) (by omega)
          simp only [History.append_step, modeOf, hprev, stepRaw, hlen_app, norm, norm1, norm2]
          have hpos : tgt - (T₂ + d) - 1 = tgt - (T₂ + (d + 1)) := by omega
          rw [hpos]
          cases hval : tgt - (T₂ + (d + 1)) with
          | zero => omega
          | succ _ => rfl
      · intro heq_tgt
        have hprev := ih2 (by omega) (by omega)
        have hrem1 : tgt - (T₂ + d) = 1 := by omega
        rw [hrem1] at hprev
        rw [hprev] at hI0
        have ha_eq : a = ctx.actCnt 0 ρ₀.last := by
          rw [Strategy.shift_apply] at ha
          simpa [strat, hprev, hlast_app, PMF.mem_support_pure_iff] using ha
        rw [ha_eq] at hq'
        have hqpre : ρ₀.last ∈ (ctx.M.pre^[0 + 1]) ctx.T' := by simpa [hlast_app] using hI0.2.2.2.1
        simpa [History.append_step] using ctx.hactCnt 0 ρ₀.last hqpre hq'
  exact (htrace (tgt - T₂) le_rfl ρ₂ hρ₂).2.2 (by omega)

private theorem winAlmost_weakly {T : Set Q} (hsub : ctx.T' ⊆ T) :
    ctx.d₀ ∈ ctx.M.winRegion .weakly .almost T := by
  classical
  let toSched {m : ℕ} (vals : Fin m → ℕ) : ℕ → Option ℕ := fun k =>
    if h : 1 ≤ k ∧ k ≤ m then some (vals ⟨k - 1, by omega⟩) else none
  let GoodVals (m : ℕ) (vals : Fin m → ℕ) : Prop :=
    ctx.ValidSched (toSched vals) ∧
    (∀ (j : Fin m) (h : j.1 + 1 < m), vals j + (ctx.k₁ + 1) ≤ vals ⟨j.1 + 1, h⟩) ∧
    (∀ j : Fin m, 1 - 1 / ((j.1 + 1 : ℕ) : ℝ) ≤
      probMass (ctx.M.dist ctx.d₀ (ctx.strat (toSched vals)) (vals j)) ctx.T')
  let nextVals : ∀ m, {vals : Fin m → ℕ // GoodVals m vals} →
      {vals : Fin (m + 1) → ℕ // GoodVals (m + 1) vals} := fun m ⟨vals, hvalid, hmono, hsync⟩ => by
    have hdef : ∀ k, 1 ≤ k → k ≤ m → (toSched vals k).isSome := fun k hk1 hkm => by
      simp [toSched, hk1, hkm]
    have hreach := ctx.hStage_reach (toSched vals) m hdef (1 / ((m + 1 : ℕ) : ℝ)) (by positivity)
    let T₂ := Classical.choose hreach
    have hT₂ := Classical.choose_spec hreach
    let prevMax := if hm : 0 < m then vals ⟨m - 1, by omega⟩ else 0
    let L := max (T₂ + (ctx.k₁ + 2)) (prevMax + (ctx.k₁ + 1))
    let tgt := L + ((ctx.b₀ + (m + 1) * ctx.Δ) % r₁ + r₁ - L % r₁) % r₁
    have htgt_ge_L : L ≤ tgt := Nat.le_add_right L _
    have htgt_ge_T₂ : T₂ + (ctx.k₁ + 2) ≤ tgt := (le_max_left _ _).trans htgt_ge_L
    have htgt_ge_prev : prevMax + (ctx.k₁ + 1) ≤ tgt := (le_max_right _ _).trans htgt_ge_L
    have htgt_mod : tgt % r₁ = (ctx.b₀ + (m + 1) * ctx.Δ) % r₁ := by
      have hr₁ : 0 < r₁ := NeZero.pos r₁
      have hLlt : L % r₁ < r₁ := Nat.mod_lt L hr₁
      have hAlt : (ctx.b₀ + (m + 1) * ctx.Δ) % r₁ < r₁ := Nat.mod_lt _ hr₁
      have hsum : L % r₁ + ((ctx.b₀ + (m + 1) * ctx.Δ) % r₁ + r₁ - L % r₁) =
          (ctx.b₀ + (m + 1) * ctx.Δ) % r₁ + r₁ := by omega
      calc tgt % r₁
          = (L % r₁ + (((ctx.b₀ + (m + 1) * ctx.Δ) % r₁ + r₁ - L % r₁) % r₁) % r₁) % r₁ :=
            Nat.add_mod _ _ _
        _ = ((L % r₁) % r₁ + ((ctx.b₀ + (m + 1) * ctx.Δ) % r₁ + r₁ - L % r₁) % r₁) % r₁ := by
            rw [Nat.mod_mod, Nat.mod_mod]
        _ = (L % r₁ + ((ctx.b₀ + (m + 1) * ctx.Δ) % r₁ + r₁ - L % r₁)) % r₁ :=
            (Nat.add_mod _ _ _).symm
        _ = ((ctx.b₀ + (m + 1) * ctx.Δ) % r₁ + r₁) % r₁ := by rw [hsum]
        _ = (ctx.b₀ + (m + 1) * ctx.Δ) % r₁ := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hAlt]
    let vals' : Fin (m + 1) → ℕ := Fin.snoc vals tgt
    have hval : ∀ i : Fin (m + 1), vals' i = if hlt : i.1 < m then vals ⟨i.1, hlt⟩ else tgt := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [vals']
      · intro j; simp [vals', j.2]
    have htoSched_pos : ∀ {n} (v : Fin n → ℕ) {k} (h : 1 ≤ k ∧ k ≤ n),
        toSched v k = some (v ⟨k - 1, by omega⟩) := fun _ _ h => by
      simp only [toSched]; split_ifs; rfl
    have htoSched_neg : ∀ {n} (v : Fin n → ℕ) {k} (h : ¬ (1 ≤ k ∧ k ≤ n)),
        toSched v k = none := fun _ _ h => by
      simp only [toSched]; split_ifs; rfl
    have hvalid' : ctx.ValidSched (toSched vals') := by
      intro k t hk
      simp only [toSched] at hk
      split_ifs at hk with h
      cases Option.some.inj hk
      rw [hval]
      split_ifs with hlt
      · dsimp only at hlt
        exact hvalid k (vals ⟨k - 1, hlt⟩) (by rw [htoSched_pos vals ⟨h.1, by omega⟩])
      · dsimp only at hlt
        have hkm : k = m + 1 := by omega
        subst hkm
        exact ⟨Nat.succ_pos m, by omega, htgt_mod⟩
    have hmono' : ∀ (j : Fin (m + 1)) (h : j.1 + 1 < m + 1),
        vals' j + (ctx.k₁ + 1) ≤ vals' ⟨j.1 + 1, h⟩ := by
      intro j h
      rw [hval, hval]
      by_cases hlt : j.1 + 1 < m
      · have hj : j.1 < m := by omega
        simp only [hj, hlt, ↓reduceDIte]
        exact hmono ⟨j.1, hj⟩ hlt
      · have hj : j.1 < m := by omega
        have hmpos : 0 < m := by omega
        simp only [hj, hlt, ↓reduceDIte]
        have hjeq : (⟨j.1, hj⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq]
        simpa [prevMax, hmpos] using htgt_ge_prev
    have hagree_step := ctx.hagree (toSched vals') (toSched vals) (tgt - (ctx.k₁ + 1)) (fun k => by
      by_cases hk : k = m + 1
      · subst hk; right
        refine ⟨fun t ht => ?_, fun t ht => by simp [toSched] at ht⟩
        rw [htoSched_pos vals' ⟨Nat.succ_pos m, le_rfl⟩] at ht
        cases Option.some.inj ht
        rw [hval]; simp
      · left
        by_cases h1 : 1 ≤ k ∧ k ≤ m
        · have h2 : 1 ≤ k ∧ k ≤ m + 1 := ⟨h1.1, Nat.le_succ_of_le h1.2⟩
          rw [htoSched_pos vals' h2, htoSched_pos vals h1, hval]
          have hlt : (⟨k - 1, by omega⟩ : Fin (m + 1)).1 < m := by dsimp; omega
          simp only [hlt, ↓reduceDIte]
        · have h2 : ¬ (1 ≤ k ∧ k ≤ m + 1) := fun ⟨a, b⟩ => h1 ⟨a, by omega⟩
          rw [htoSched_neg vals' h2, htoSched_neg vals h1])
    have hvals_le_prevMax : ∀ j : Fin m, vals j ≤ prevMax := by
      intro j
      have hmpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2
      simp only [prevMax, hmpos, ↓reduceDIte]
      have hinc : ∀ a b (ha : a < m) (hb : b < m), a ≤ b → vals ⟨a, ha⟩ ≤ vals ⟨b, hb⟩ := by
        intro a b ha hb hab
        induction b with
        | zero => exact le_of_eq (congrArg vals (Fin.ext (by dsimp; omega)))
        | succ b ih =>
          by_cases hle : a ≤ b
          · have hstep := hmono ⟨b, by omega⟩ hb
            dsimp only at hstep
            exact (ih (by omega) hle).trans (by omega)
          · exact le_of_eq (congrArg vals (Fin.ext (by dsimp; omega)))
      exact hinc j.1 (m - 1) j.2 (by omega) (by omega)
    have hsync' : ∀ j : Fin (m + 1), 1 - 1 / ((j.1 + 1 : ℕ) : ℝ) ≤
        probMass (ctx.M.dist ctx.d₀ (ctx.strat (toSched vals')) (vals' j)) ctx.T' := by
      intro j
      refine Fin.lastCases ?_ ?_ j
      · have hT₂_lt_S : T₂ < tgt - (ctx.k₁ + 1) := by omega
        have hdist_eq := hagree_step.2 T₂ (le_of_lt hT₂_lt_S)
        have hCnone : toSched vals (m + 1) = none := by simp [toSched]
        have hwait_le :
            probMass (ctx.M.historyDist ctx.d₀ (ctx.strat (toSched vals)) T₂)
              {ρ | (ctx.modeOf (toSched vals) ρ).reachedWait (m + 1)} ≤
            probMass (ctx.M.historyDist ctx.d₀ (ctx.strat (toSched vals')) T₂)
              {ρ | ∃ c₁, ctx.modeOf (toSched vals') ρ = .sWait (m + 1) c₁} := by
          rw [hdist_eq]
          refine probMass_le_of_history_implication ctx.M ctx.d₀ (ctx.strat (toSched vals)) T₂ _ _
            fun ρ hρ hw => ?_
          have hlen := ctx.M.len_eq_of_mem_support_historyDist ctx.d₀ (ctx.strat (toSched vals)) hρ
          rw [hagree_step.1 ρ (by omega)]
          exact ctx.hwait_eq_sWait (toSched vals) m hCnone ρ hw
        have hCm' : toSched vals' (m + 1) = some tgt := by
          rw [htoSched_pos vals' ⟨Nat.succ_pos m, le_rfl⟩, hval]; simp
        rw [show vals' (Fin.last m) = tgt from Fin.snoc_last _ _, Fin.val_last]
        exact hT₂.trans
          (hwait_le.trans (ctx.harrive (toSched vals') hvalid' m tgt hCm' T₂ hT₂_lt_S))
      · intro j'
        have hle_S : vals j' ≤ tgt - (ctx.k₁ + 1) := by have := hvals_le_prevMax j'; omega
        have hdist_eq : ctx.M.dist ctx.d₀ (ctx.strat (toSched vals')) (vals j') =
            ctx.M.dist ctx.d₀ (ctx.strat (toSched vals)) (vals j') := by
          rw [MDP.dist_eq_map_last, MDP.dist_eq_map_last, hagree_step.2 (vals j') hle_S]
        rw [show vals' j'.castSucc = vals j' from Fin.snoc_castSucc _ _ _, Fin.val_castSucc,
          hdist_eq]
        exact hsync j'
    exact ⟨vals', hvalid', hmono', hsync'⟩
  let baseData : {vals : Fin 0 → ℕ // GoodVals 0 vals} :=
    ⟨Fin.elim0, fun _ _ h => by simp only [toSched] at h; split_ifs at h; omega,
      fun j => j.elim0, fun j => j.elim0⟩
  let data : ∀ m : ℕ, {vals : Fin m → ℕ // GoodVals m vals} := Nat.rec baseData nextVals
  have hdata_ext : ∀ m (j : Fin m), (data (m + 1)).1 j.castSucc = (data m).1 j := fun m j => by
    dsimp only [data, nextVals]; exact Fin.snoc_castSucc _ _ _
  have hdata_ext_le : ∀ m₁ m₂ (h : m₁ ≤ m₂) (j : Fin m₁),
      (data m₂).1 ⟨j.1, lt_of_lt_of_le j.2 h⟩ = (data m₁).1 j := by
    intro m₁ m₂ h
    induction m₂ with
    | zero => intro j; exfalso; have := j.2; omega
    | succ m₂ ih =>
      intro j
      by_cases hle : m₁ ≤ m₂
      · exact (hdata_ext m₂ ⟨j.1, lt_of_lt_of_le j.2 hle⟩).trans (ih hle j)
      · have heq : m₁ = m₂ + 1 := by omega
        subst heq; rfl
  let C_val : ℕ → ℕ := fun k => if hk : k = 0 then 0 else (data k).1 ⟨k - 1, by omega⟩
  have hdata_eq_Cval : ∀ m (j : Fin m), (data m).1 j = C_val (j.1 + 1) := by
    intro m j
    simp only [C_val, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    exact hdata_ext_le (j.1 + 1) m (Nat.succ_le_of_lt j.2) ⟨j.1, Nat.lt_succ_self j.1⟩
  have hCval_step : ∀ k ≥ 1, C_val k + (ctx.k₁ + 1) ≤ C_val (k + 1) := by
    intro k hk
    have hmono := (data (k + 1)).2.2.1 ⟨k - 1, by omega⟩ (by dsimp; omega)
    rw [hdata_eq_Cval (k + 1) ⟨k - 1, by omega⟩,
      hdata_eq_Cval (k + 1) ⟨k - 1 + 1, by omega⟩] at hmono
    simpa [Nat.sub_add_cancel hk] using hmono
  have hCval_gt : ∀ m k, 1 ≤ m → m < k → C_val m + (ctx.k₁ + 1) ≤ C_val k := by
    intro m k hm hlt
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases heq : m = k
      · subst heq; exact hCval_step m hm
      · exact (ih (by omega)).trans (by have := hCval_step k (by omega); omega)
  have hCval_ge : ∀ m, m ≤ C_val m := by
    intro m; induction m with
    | zero => exact le_rfl
    | succ m ih =>
      cases m with
      | zero =>
        have h1 := ((data 1).2.1 1 (C_val 1) (by
          simp only [toSched, le_refl, and_self, ↓reduceDIte]
          rw [hdata_eq_Cval 1 ⟨0, zero_lt_one⟩]; rfl)).2.1
        exact le_trans (Nat.succ_le_succ (Nat.zero_le ctx.k₁)) h1
      | succ m' => have := hCval_step (m' + 1) (Nat.succ_pos m'); omega
  let C_full : ℕ → Option ℕ := fun k => if k = 0 then none else some (C_val k)
  rw [ctx.M.mem_winRegion_almost_iff]
  refine ⟨ctx.strat C_full, fun ε hε => isSyncSeq_weakly_iff.mpr fun N => ?_⟩
  let m := max (max N 1) (Nat.ceil (1 / ε) + 1)
  have hm1 : 1 ≤ m := le_trans (le_max_right N 1) (le_max_left _ _)
  have hmN : N ≤ m := le_trans (le_max_left N 1) (le_max_left _ _)
  have hagree_full := ctx.hagree C_full (toSched (data m).1) (C_val m) (fun k => by
    by_cases hk0 : k = 0
    · subst hk0; left; simp [C_full, toSched]
    · by_cases hkm : k ≤ m
      · left; have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        simp only [C_full, hk0, ↓reduceIte, toSched, hk1, hkm, and_self, ↓reduceDIte]
        congr 1; rw [hdata_eq_Cval m ⟨k - 1, by omega⟩, Nat.sub_add_cancel hk1]
      · right; refine ⟨fun t ht => ?_, fun t ht => by simp [toSched, hkm] at ht⟩
        simp only [C_full, hk0, ↓reduceIte] at ht; cases Option.some.inj ht
        have := hCval_gt m k hm1 (by omega); omega)
  have hsync_m := (data m).2.2.2 ⟨m - 1, by omega⟩
  rw [hdata_eq_Cval m ⟨m - 1, by omega⟩, Nat.sub_add_cancel hm1] at hsync_m
  have hdist_eq : ctx.M.dist ctx.d₀ (ctx.strat C_full) (C_val m) =
      ctx.M.dist ctx.d₀ (ctx.strat (toSched (data m).1)) (C_val m) := by
    rw [MDP.dist_eq_map_last, MDP.dist_eq_map_last, hagree_full.2 (C_val m) le_rfl]
  refine ⟨C_val m, hmN.trans (hCval_ge m), isPSynchronized_iff.mpr ?_⟩
  rw [hdist_eq]
  have h1_le : 1 / (m : ℝ) ≤ ε := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hceil : 1 / ε ≤ (m : ℝ) := (Nat.le_ceil (1 / ε)).trans
      (by exact_mod_cast le_trans (Nat.le_succ _) (le_max_right (max N 1) _))
    rw [div_le_iff₀ hm_pos]; linarith [(div_le_iff₀ hε).mp hceil]
  have hmono_T := probMass_mono (ctx.M.dist ctx.d₀ (ctx.strat (toSched (data m).1)) (C_val m)) hsub
  linarith

end StageCtx

end StageMachineCase

public section

/-- Core construction for Lemma 5 (`lem:ls-weakly`) and `[DMS19, Theorem 7]`:
if `T' ⊆ T`, `d₀ ∈ ⟨⟨1⟩⟩_limit^event(T')`, and `T' ∈ ⟨⟨1⟩⟩_limit^event(Pre(T'))`, then
`d₀ ∈ ⟨⟨1⟩⟩_almost^weakly(T)`. -/
theorem MDP.winAlmost_weakly_of_cond {Q A : Type*} [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q)
    (hcond : ∃ T' ⊆ T, d₀ ∈ M.winRegion .event .limit T' ∧ M.winSet .event .limit (M.pre T') T') :
    d₀ ∈ M.winRegion .weakly .almost T := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype A := Fintype.ofFinite A
  rcases hcond with ⟨T', hsub, hd₀, hT'win⟩
  rw [M.winSet_iff] at hT'win
  rcases hT'win with ⟨dT', hdT'supp, hdT'lim⟩
  by_cases hT'sure : dT' ∈ M.winRegion .event .sure (M.pre T')
  · obtain ⟨k, hk⟩ := (M.mem_winRegion_event_sure_iff dT' (M.pre T')).mp hT'sure
    rw [hdT'supp, ← Function.iterate_succ_apply] at hk
    exact winAlmost_weakly_of_sure_loop M d₀ hsub hd₀ (Nat.succ_pos k) hk
  · obtain ⟨k₁, r₁, _, hr₁pos, _, hper₁⟩ := M.pre_eventually_periodic (M.pre T')
    let instR₁ : NeZero r₁ := ⟨Nat.ne_of_gt hr₁pos⟩
    have hR₁_eq : (M.pre^[k₁]) (M.pre T') = (M.pre^[k₁ + 1]) T' :=
      (Function.iterate_succ_apply M.pre k₁ T').symm
    have hR₁_per : (M.pre^[r₁]) ((M.pre^[k₁ + 1]) T') = (M.pre^[k₁ + 1]) T' := by
      rw [← hR₁_eq, ← Function.iterate_add_apply, Nat.add_comm r₁ k₁]; exact hper₁.symm
    have hdT'_R₁ : dT' ∈ M.winRegion .event .limit ((M.pre^[k₁ + 1]) T') := by
      rw [M.winRegion_event_limit_eq_union_pre (M.pre T') k₁] at hdT'lim
      rw [← hR₁_eq]; exact hdT'lim.resolve_left hT'sure
    obtain ⟨t₁, hAS₁⟩ :=
      (M.mem_winRegion_event_limit_iff_trackCounter hR₁_per dT').mp hdT'_R₁
    have hsupp₁ := ((M.trackCounter r₁).isAlmostSureWinning_reachEvent_iff _ _).mp hAS₁
    have hT'_AS : ∀ q ∈ T', (q, t₁) ∈
        (M.trackCounter r₁).almostSureReachSet (TrackZero ((M.pre^[k₁ + 1]) T')) := fun q hq =>
      hsupp₁ (by rw [distTrack_eq_map, PMF.mem_support_map_iff]; exact ⟨q, hdT'supp.symm ▸ hq, rfl⟩)
    obtain ⟨k₀, r₀, hr₀pos, t₀, hR₀, hAS₀⟩ :
        ∃ (k₀ r₀ : ℕ) (hr₀ : 0 < r₀) (t₀ : Fin r₀),
          ((d₀.support ⊆ (M.pre^[k₀]) T' ∧ r₀ = 1) ∨
            (M.pre^[r₀]) ((M.pre^[k₀]) T') = (M.pre^[k₀]) T') ∧
          ∀ q ∈ d₀.support, let _ : NeZero r₀ := ⟨Nat.ne_of_gt hr₀⟩
            (q, t₀) ∈ (M.trackCounter r₀).almostSureReachSet (TrackZero ((M.pre^[k₀]) T')) := by
      by_cases hsure : d₀ ∈ M.winRegion .event .sure T'
      · obtain ⟨k₀, hk₀⟩ := (M.mem_winRegion_event_sure_iff d₀ T').mp hsure
        refine ⟨k₀, 1, zero_lt_one, ⟨0, zero_lt_one⟩, Or.inl ⟨hk₀, rfl⟩, fun q hq => ?_⟩
        let N₀ := M.trackCounter 1
        rw [N₀.mem_almostSureReachSet_iff, N₀.isAlmostSureWinningEvent_iff]
        obtain ⟨a₀⟩ := ‹Nonempty A›
        refine ⟨Strategy.ofPure fun _ => a₀, ?_⟩
        have hge := N₀.probMass_dist_le_pathProb_reachEvent (PMF.pure (q, ⟨0, zero_lt_one⟩))
          (Strategy.ofPure fun _ => a₀) 0 (TrackZero ((M.pre^[k₀]) T'))
        have hmem : (q, (⟨0, zero_lt_one⟩ : Fin 1)) ∈ TrackZero ((M.pre^[k₀]) T') :=
          ⟨hk₀ hq, Set.mem_singleton _⟩
        rw [MDP.dist_zero, probMass_pure_of_mem hmem] at hge
        exact le_antisymm (N₀.pathProb_le_one _ _ _) hge
      · obtain ⟨k₀, r₀, _, hr₀pos, _, hper₀⟩ := M.pre_eventually_periodic T'
        let _ : NeZero r₀ := ⟨Nat.ne_of_gt hr₀pos⟩
        have hR₀_per : (M.pre^[r₀]) ((M.pre^[k₀]) T') = (M.pre^[k₀]) T' := by
          rw [← Function.iterate_add_apply, Nat.add_comm r₀ k₀]; exact hper₀.symm
        have hd₀_R₀ : d₀ ∈ M.winRegion .event .limit ((M.pre^[k₀]) T') := by
          rw [M.winRegion_event_limit_eq_union_pre T' k₀] at hd₀; exact hd₀.resolve_left hsure
        obtain ⟨t₀, hAS⟩ := (M.mem_winRegion_event_limit_iff_trackCounter hR₀_per d₀).mp hd₀_R₀
        have hsupp₀ := ((M.trackCounter r₀).isAlmostSureWinning_reachEvent_iff _ _).mp hAS
        refine ⟨k₀, r₀, hr₀pos, t₀, Or.inr hR₀_per, fun q hq => hsupp₀ ?_⟩
        rw [distTrack_eq_map, PMF.mem_support_map_iff]; exact ⟨q, hq, rfl⟩
    let instR₀ : NeZero r₀ := ⟨Nat.ne_of_gt hr₀pos⟩
    obtain ⟨actR₀, hactR₀_stay, hactR₀_decay⟩ :=
      (M.trackCounter r₀).exists_memoryless_almostSureReach_uniform (TrackZero ((M.pre^[k₀]) T'))
    obtain ⟨actR₁, hactR₁_stay, hactR₁_decay⟩ :=
      (M.trackCounter r₁).exists_memoryless_almostSureReach_uniform
        (TrackZero ((M.pre^[k₁ + 1]) T'))
    obtain ⟨a₀⟩ := ‹Nonempty A›
    obtain ⟨actCyc₀, hactCyc₀⟩ :
        ∃ act : Fin r₀ → Q → A, (d₀.support ⊆ (M.pre^[k₀]) T' ∧ r₀ = 1) ∨
          ∀ (j : Fin r₀) (q : Q), q ∈ (M.pre^[j.1]) ((M.pre^[k₀]) T') →
            (M.delta q (act j q)).support ⊆ (M.pre^[(decFin r₀ j).1]) ((M.pre^[k₀]) T') := by
      rcases hR₀ with hs | hp
      · exact ⟨fun _ _ => a₀, Or.inl hs⟩
      · obtain ⟨act, hact⟩ := exists_pre_cycle_action M hp; exact ⟨act, Or.inr hact⟩
    obtain ⟨actCyc₁, hactCyc₁⟩ := exists_pre_cycle_action M hR₁_per
    obtain ⟨actCnt, hactCnt⟩ := exists_pre_countdown_action M T'
    exact StageCtx.winAlmost_weakly
      { M, d₀, T', k₀, t₀, hR₀, hAS₀, k₁, t₁, hR₁ := hR₁_per, hT'_AS,
        actR₀, hactR₀_stay,
        hactR₀_decay := fun L p hp => by
          simpa [Fintype.card_prod, Fintype.card_fin] using hactR₀_decay L p hp,
        actR₁, hactR₁_stay,
        hactR₁_decay := fun L p hp => by
          simpa [Fintype.card_prod, Fintype.card_fin] using hactR₁_decay L p hp,
        actCyc₀, hactCyc₀, actCyc₁, hactCyc₁, actCnt, hactCnt }
      hsub

end

end Papers.arxiv_2204_12814
