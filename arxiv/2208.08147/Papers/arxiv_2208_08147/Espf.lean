module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Fuegger, Christoph Lenzen, Ulrich
   Schmid, "On Specifications and Proofs of Timed Circuits", arXiv:2208.08147,
   https://arxiv.org/abs/2208.08147. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08147.Defs
public import Papers.arxiv_2208_08147.WeirdModule
public import Papers.arxiv_2208_08147.DelayPreservation
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eventual Short-Pulse Filter (`eSPF` / `eSPF'`) and Feedback BD-Non-Preservation

This module formalizes the feedback-loop bounded-delay counterexample (`eSPF` / `eSPF'`) from
Section 7 (`main.tex:1728-1760`) of M. Függer, C. Lenzen, and U. Schmid, *On Specifications and
Proofs of Timed Circuits* (`arXiv:2208.08147`).

## Main definitions

* `Papers.arxiv_2208_08147.initZeroDelayChannelBasic` and `initZeroDelayChannel`: Initial-zero
  pure delay channel with delay `d` (`main.tex:1735-1746`).
* `Papers.arxiv_2208_08147.inertialDelayChannelBasic` and `inertialDelayChannel`: Unit-pulse-
  suppressing inertial delay channel (`main.tex:1747-1753`).
* `Papers.arxiv_2208_08147.espfPrimeCompound`: The `eSPF'` feedback compound module combining
  two 2-input OR gates, pure delays `1` and `√2` in feedback, and an inertial delay channel.

## Main results

* `Papers.arxiv_2208_08147.espfPrimeCompound_sub_isBoundedDelay`: All five submodules of `eSPF'`
  have bounded delay (`0`, `0`, `1`, `√2`, `1`).
* `Papers.arxiv_2208_08147.espfPrime_eventually_high`: Eventual stabilization of `eSPF'` on any
  positive input pulse `[0, Δ)` via Kronecker density of `{a + b * √2 | a, b ∈ ℕ}`.
* `Papers.arxiv_2208_08147.espfPrime_low_up_to`: Unbounded stabilization delay as `Δ → 0` via
  pigeonhole over `Fin ((n + 1) ^ 2 + 2)`.
* `Papers.arxiv_2208_08147.espfPrimeCompound_not_isBoundedDelay`: `espfPrimeCompound` is NOT a
  bounded-delay module despite all submodules being bounded-delay (`main.tex:1757-1759`).
-/

public section

namespace Papers.arxiv_2208_08147

universe u

/-! ### Feedback BD-Non-Preservation: `eSPF` and `eSPF'` (`main.tex:1728-1760`) -/

/-- Basic initial-zero pure delay channel with delay `d`: outputs `false` for `t < 0` and
`inp (t - d)` for `t ≥ 0` (`main.tex:1735-1746`). -/
@[expose] def initZeroDelayChannelBasic {Port : Type u} (d : ℝ) (inPort outPort : Port) :
    BasicModule Port where
  inputs := {inPort}
  outputs := {outPort}
  spec inp := { out |
    (∀ t : ℝ, t < 0 → out ⟨outPort, Set.mem_singleton _⟩ t = false) ∧
    (∀ t : ℝ, 0 ≤ t →
      out ⟨outPort, Set.mem_singleton _⟩ t = inp ⟨inPort, Set.mem_singleton _⟩ (t - d)) }

/-- Interval-restricted initial-zero pure delay channel (by extension). -/
@[expose] def initZeroDelayChannel {Port : Type u} (d : ℝ) (inPort outPort : Port) :
    IntervalModule Port :=
  (initZeroDelayChannelBasic d inPort outPort).toIntervalModule

@[simp]
theorem initZeroDelayChannel_inputs {Port : Type u} (d : ℝ) (inPort outPort : Port) :
    (initZeroDelayChannel d inPort outPort).inputs = {inPort} :=
  rfl

@[simp]
theorem initZeroDelayChannel_outputs {Port : Type u} (d : ℝ) (inPort outPort : Port) :
    (initZeroDelayChannel d inPort outPort).outputs = {outPort} :=
  rfl

/-- Characterization of interval feasibility for `initZeroDelayChannel`. -/
theorem mem_initZeroDelayChannel_spec {Port : Type u} {d : ℝ} {inPort outPort : Port}
    {I : TimeInterval} {inp : (initZeroDelayChannel d inPort outPort).inputs → I → Bool}
    {out : (initZeroDelayChannel d inPort outPort).outputs → I → Bool} :
    out ∈ (initZeroDelayChannel d inPort outPort).spec I inp ↔
      (∀ t : I, t.1 < 0 → out ⟨outPort, Set.mem_singleton _⟩ t = false) ∧
      (∀ (t : I) (htd : t.1 - d ∈ I), 0 ≤ t.1 →
        out ⟨outPort, Set.mem_singleton _⟩ t =
          inp ⟨inPort, Set.mem_singleton _⟩ ⟨t.1 - d, htd⟩) := by
  classical
  constructor
  · rintro ⟨inp', out', ⟨hneg, hpos⟩, hinp, hout⟩
    refine ⟨fun t ht ↦ ?_, fun t htd ht0 ↦ ?_⟩
    · exact (congrFun (congrFun hout ⟨outPort, Set.mem_singleton _⟩) t).symm.trans (hneg t.1 ht)
    · have h1 := congrFun (congrFun hout ⟨outPort, Set.mem_singleton _⟩) t
      have h2 := congrFun (congrFun hinp ⟨inPort, Set.mem_singleton _⟩) ⟨t.1 - d, htd⟩
      exact h1.symm.trans ((hpos t.1 ht0).trans h2)
  · rintro ⟨hneg, hpos⟩
    let inp' : ({inPort} : Set Port) → Signal := fun _ s ↦
      if hs : s ∈ I then inp ⟨inPort, Set.mem_singleton _⟩ ⟨s, hs⟩
      else if hsd : 0 ≤ s + d ∧ s + d ∈ I then
        out ⟨outPort, Set.mem_singleton _⟩ ⟨s + d, hsd.2⟩
      else false
    let out' : ({outPort} : Set Port) → Signal := fun _ t ↦
      if t < 0 then false else inp' ⟨inPort, Set.mem_singleton _⟩ (t - d)
    refine ⟨inp', out', ⟨fun t ht ↦ by simp [out', ht], fun t ht ↦ by simp [out', not_lt.mpr ht]⟩,
      ?_, ?_⟩
    · funext ⟨p, hp⟩ ⟨s, hs⟩
      obtain rfl : p = inPort := Set.mem_singleton_iff.mp hp
      exact dite_eq_left_of_eq_true (eq_true hs)
    · funext ⟨p, hp⟩ ⟨t, ht⟩
      obtain rfl : p = outPort := Set.mem_singleton_iff.mp hp
      by_cases ht0 : t < 0
      · exact (by simp [out', ht0] : out' ⟨p, Set.mem_singleton _⟩ t = false).trans
          (hneg ⟨t, ht⟩ ht0).symm
      · have ht_nonneg : 0 ≤ t := not_lt.mp ht0
        change (if t < 0 then false else inp' ⟨inPort, Set.mem_singleton _⟩ (t - d)) =
          out ⟨p, Set.mem_singleton _⟩ ⟨t, ht⟩
        simp only [ht0, ↓reduceIte]
        by_cases htd : t - d ∈ I
        · exact (dite_eq_left_of_eq_true (eq_true htd)).trans (hpos ⟨t, ht⟩ htd ht_nonneg).symm
        · dsimp only [inp']
          rw [dite_eq_right_of_eq_false (eq_false htd)]
          have hadd : 0 ≤ (t - d) + d ∧ (t - d) + d ∈ I := by
            refine ⟨by linarith, ?_⟩
            simpa using ht
          rw [dite_eq_left_of_eq_true (eq_true hadd)]
          exact congrArg (out ⟨p, Set.mem_singleton _⟩) (Subtype.ext (by ring))

/-- `initZeroDelayChannel d` has bounded delay with bound `d` (for `d ≥ 0`). -/
theorem initZeroDelayChannel_hasBoundedDelay {Port : Type u} {d : ℝ} (hd : 0 ≤ d)
    (inPort outPort : Port) :
    (initZeroDelayChannel d inPort outPort).HasBoundedDelay d := by
  rw [IntervalModule.hasBoundedDelay_iff]
  refine ⟨hd, fun J inp out hnot ↦ ?_⟩
  by_cases hneg : ∀ t : J, t.1 < 0 → out ⟨outPort, Set.mem_singleton _⟩ t = false
  · have hpos_fail : ¬ ∀ (t : J) (htd : t.1 - d ∈ J), 0 ≤ t.1 →
        out ⟨outPort, Set.mem_singleton _⟩ t = inp ⟨inPort, Set.mem_singleton _⟩ ⟨t.1 - d, htd⟩ :=
      fun hpos ↦ hnot (mem_initZeroDelayChannel_spec.mpr ⟨hneg, hpos⟩)
    push Not at hpos_fail
    obtain ⟨t, htd, ht0, hne⟩ := hpos_fail
    have hsub : TimeInterval.Icc (t.1 - d) t.1 ≤ J := fun s hs ↦
      J.ordConnected.out htd t.2 (TimeInterval.mem_Icc.mp hs)
    refine ⟨TimeInterval.Icc (t.1 - d) t.1, hsub, TimeInterval.isCompact_Icc _ _,
      by rw [TimeInterval.length_Icc (by linarith)]; linarith, fun hmem ↦ ?_⟩
    have hspec := (mem_initZeroDelayChannel_spec.mp hmem).2
    exact hne (hspec ⟨t.1, TimeInterval.mem_Icc.mpr ⟨by linarith, le_rfl⟩⟩
      (TimeInterval.mem_Icc.mpr ⟨le_rfl, by linarith⟩) ht0)
  · push Not at hneg
    obtain ⟨t, htlt, hne⟩ := hneg
    have hsub : TimeInterval.Icc t.1 t.1 ≤ J := fun s hs ↦ by
      have hs' := TimeInterval.mem_Icc.mp hs
      exact (le_antisymm hs'.2 hs'.1) ▸ t.2
    refine ⟨TimeInterval.Icc t.1 t.1, hsub, TimeInterval.isCompact_Icc _ _,
      by rw [TimeInterval.length_Icc le_rfl]; linarith, fun hmem ↦ ?_⟩
    exact hne ((mem_initZeroDelayChannel_spec.mp hmem).1
      ⟨t.1, TimeInterval.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩ htlt)

/-- Basic unit-pulse-suppressing inertial delay channel (`main.tex:1747-1753`): outputs `true` at
time `t` iff the input has remained `true` throughout `[t - 1, t]`. -/
@[expose] def inertialDelayChannelBasic {Port : Type u} (inPort outPort : Port) :
    BasicModule Port where
  inputs := {inPort}
  outputs := {outPort}
  spec inp := { out | ∀ t : ℝ,
    out ⟨outPort, Set.mem_singleton _⟩ t = true ↔
      ∀ s ∈ Set.Icc (t - 1) t, inp ⟨inPort, Set.mem_singleton _⟩ s = true }

/-- Interval-restricted unit-pulse-suppressing inertial delay channel (by extension). -/
@[expose] def inertialDelayChannel {Port : Type u} (inPort outPort : Port) : IntervalModule Port :=
  (inertialDelayChannelBasic inPort outPort).toIntervalModule

@[simp]
theorem inertialDelayChannel_inputs {Port : Type u} (inPort outPort : Port) :
    (inertialDelayChannel inPort outPort).inputs = {inPort} :=
  rfl

@[simp]
theorem inertialDelayChannel_outputs {Port : Type u} (inPort outPort : Port) :
    (inertialDelayChannel inPort outPort).outputs = {outPort} :=
  rfl

/-- `inertialDelayChannel` has bounded delay with bound `B = 1` (`main.tex:1748-1749`). -/
theorem inertialDelayChannel_hasBoundedDelay {Port : Type u} (inPort outPort : Port) :
    (inertialDelayChannel inPort outPort).HasBoundedDelay 1 := by
  classical
  rw [IntervalModule.hasBoundedDelay_iff]
  refine ⟨by norm_num, fun J inp out hnot ↦ ?_⟩
  let xI : J → Bool := inp ⟨inPort, Set.mem_singleton _⟩
  let yI : J → Bool := out ⟨outPort, Set.mem_singleton _⟩
  -- Condition 1: every `yI t = true` requires `xI s = true` on `J ∩ [t - 1, t]`.
  by_cases hcond1 : ∀ t : J, yI t = true → ∀ s : J, s.1 ∈ Set.Icc (t.1 - 1) t.1 → xI s = true
  · -- Condition 2: extend `xI` by setting `x = true` outside `J` iff covered by some
    -- `[t' - 1, t']` with `yI t' = true`.
    let xExt : Signal := fun s ↦
      if hs : s ∈ J then xI ⟨s, hs⟩
      else decide (∃ t' : J, yI t' = true ∧ s ∈ Set.Icc (t'.1 - 1) t'.1)
    have hfail2 : ∃ t : J, yI t = false ∧ ∀ s ∈ Set.Icc (t.1 - 1) t.1, xExt s = true := by
      by_contra hno
      push Not at hno
      apply hnot
      let inp' : ({inPort} : Set Port) → Signal := fun _ ↦ xExt
      let out' : ({outPort} : Set Port) → Signal := fun _ t ↦
        decide (∀ s ∈ Set.Icc (t - 1) t, xExt s = true)
      refine ⟨inp', out', fun t ↦ by simp [out', inp'], ?_, ?_⟩
      · funext ⟨p, hp⟩ ⟨s, hs⟩
        obtain rfl : p = inPort := Set.mem_singleton_iff.mp hp
        exact dite_eq_left_of_eq_true (eq_true hs)
      · funext ⟨p, hp⟩ t
        obtain rfl : p = outPort := Set.mem_singleton_iff.mp hp
        change decide (∀ s ∈ Set.Icc (t.1 - 1) t.1, xExt s = true) = yI t
        cases hyt : yI t with
        | true =>
          rw [decide_eq_true_iff]
          intro s hs
          by_cases hsJ : s ∈ J
          · exact (dite_eq_left_of_eq_true (eq_true hsJ)).trans (hcond1 t hyt ⟨s, hsJ⟩ hs)
          · dsimp only [xExt]
            rw [dite_eq_right_of_eq_false (eq_false hsJ)]
            exact decide_eq_true_iff.mpr ⟨t, hyt, hs⟩
        | false =>
          rw [decide_eq_false_iff_not]
          obtain ⟨s, hs, hsf⟩ := hno t hyt
          exact fun hall ↦ hsf (hall s hs)
    obtain ⟨t, hyt_f, hall_x⟩ := hfail2
    by_cases ht1J : t.1 - 1 ∈ J
    · -- `[t - 1, t] ⊆ J` has length `1` and `xI = true` throughout, forcing `y t = true`.
      have hsub : TimeInterval.Icc (t.1 - 1) t.1 ≤ J := fun s hs ↦
        J.ordConnected.out ht1J t.2 (TimeInterval.mem_Icc.mp hs)
      refine ⟨TimeInterval.Icc (t.1 - 1) t.1, hsub, TimeInterval.isCompact_Icc _ _,
        by rw [TimeInterval.length_Icc (by linarith)]; linarith, ?_⟩
      rintro ⟨inp', out', hspec, hinp', hout'⟩
      have htI : t.1 ∈ TimeInterval.Icc (t.1 - 1) t.1 :=
        TimeInterval.mem_Icc.mpr ⟨by linarith, le_rfl⟩
      have hall_inp :
          ∀ s ∈ Set.Icc (t.1 - 1) t.1, inp' ⟨inPort, Set.mem_singleton _⟩ s = true := by
        intro s hs
        have hsI : s ∈ TimeInterval.Icc (t.1 - 1) t.1 := TimeInterval.mem_Icc.mpr hs
        have h1 := congrFun (congrFun hinp' ⟨inPort, Set.mem_singleton _⟩) ⟨s, hsI⟩
        have h2 := hall_x s hs
        have hsJ : s ∈ J := hsub hsI
        dsimp only [xExt] at h2
        rw [dite_eq_left_of_eq_true (eq_true hsJ)] at h2
        exact h1.trans h2
      have hout_t : out' ⟨outPort, Set.mem_singleton _⟩ t.1 = true := (hspec t.1).mpr hall_inp
      have hag := congrFun (congrFun hout' ⟨outPort, Set.mem_singleton _⟩) ⟨t.1, htI⟩
      exact Bool.false_ne_true (hyt_f.symm.trans (hag.symm.trans hout_t))
    · -- `t - 1 ∉ J`: `xExt (t - 1) = true` gives `t' ∈ J` with `yI t' = true` and `t' ∈ [t-1, t]`.
      have hx_left := hall_x (t.1 - 1) ⟨le_rfl, by linarith⟩
      dsimp only [xExt] at hx_left
      rw [dite_eq_right_of_eq_false (eq_false ht1J), decide_eq_true_iff] at hx_left
      obtain ⟨t', hyt'_t, ht'_cov⟩ := hx_left
      have ht'_le_t : t'.1 ≤ t.1 := by linarith [ht'_cov.1]
      have ht_sub_le1 : t.1 - t'.1 ≤ 1 := by linarith [ht'_cov.2]
      have hsub : TimeInterval.Icc t'.1 t.1 ≤ J := fun s hs ↦
        J.ordConnected.out t'.2 t.2 (TimeInterval.mem_Icc.mp hs)
      refine ⟨TimeInterval.Icc t'.1 t.1, hsub, TimeInterval.isCompact_Icc _ _,
        by rw [TimeInterval.length_Icc ht'_le_t]; linarith, ?_⟩
      rintro ⟨inp', out', hspec, hinp', hout'⟩
      have htI : t.1 ∈ TimeInterval.Icc t'.1 t.1 := TimeInterval.mem_Icc.mpr ⟨ht'_le_t, le_rfl⟩
      have ht'I : t'.1 ∈ TimeInterval.Icc t'.1 t.1 := TimeInterval.mem_Icc.mpr ⟨le_rfl, ht'_le_t⟩
      have hout_t' : out' ⟨outPort, Set.mem_singleton _⟩ t'.1 = true :=
        (congrFun (congrFun hout' ⟨outPort, Set.mem_singleton _⟩) ⟨t'.1, ht'I⟩).trans hyt'_t
      have hleft_cov := (hspec t'.1).mp hout_t'
      have hall_inp :
          ∀ s ∈ Set.Icc (t.1 - 1) t.1, inp' ⟨inPort, Set.mem_singleton _⟩ s = true := by
        intro s hs
        by_cases hs_le : s ≤ t'.1
        · exact hleft_cov s ⟨by linarith [hs.1, ht'_cov.1], hs_le⟩
        · have hsI : s ∈ TimeInterval.Icc t'.1 t.1 :=
            TimeInterval.mem_Icc.mpr ⟨le_of_lt (not_le.mp hs_le), hs.2⟩
          have h1 := congrFun (congrFun hinp' ⟨inPort, Set.mem_singleton _⟩) ⟨s, hsI⟩
          have h2 := hall_x s hs
          have hsJ : s ∈ J := hsub hsI
          dsimp only [xExt] at h2
          rw [dite_eq_left_of_eq_true (eq_true hsJ)] at h2
          exact h1.trans h2
      have hout_t : out' ⟨outPort, Set.mem_singleton _⟩ t.1 = true := (hspec t.1).mpr hall_inp
      have hag := congrFun (congrFun hout' ⟨outPort, Set.mem_singleton _⟩) ⟨t.1, htI⟩
      exact Bool.false_ne_true (hyt_f.symm.trans (hag.symm.trans hout_t))
  · push Not at hcond1
    obtain ⟨t, hyt_t, s, hsIcc, hxs_f⟩ := hcond1
    have hsub : TimeInterval.Icc s.1 t.1 ≤ J := fun x hx ↦
      J.ordConnected.out s.2 t.2 (TimeInterval.mem_Icc.mp hx)
    refine ⟨TimeInterval.Icc s.1 t.1, hsub, TimeInterval.isCompact_Icc _ _,
      by rw [TimeInterval.length_Icc hsIcc.2]; linarith [hsIcc.1], ?_⟩
    rintro ⟨inp', out', hspec, hinp', hout'⟩
    have htI : t.1 ∈ TimeInterval.Icc s.1 t.1 := TimeInterval.mem_Icc.mpr ⟨hsIcc.2, le_rfl⟩
    have hsI : s.1 ∈ TimeInterval.Icc s.1 t.1 := TimeInterval.mem_Icc.mpr ⟨le_rfl, hsIcc.2⟩
    have hout_t : out' ⟨outPort, Set.mem_singleton _⟩ t.1 = true :=
      (congrFun (congrFun hout' ⟨outPort, Set.mem_singleton _⟩) ⟨t.1, htI⟩).trans hyt_t
    have hinp_s : inp' ⟨inPort, Set.mem_singleton _⟩ s.1 = true :=
      (hspec t.1).mp hout_t s hsIcc
    have hag := congrFun (congrFun hinp' ⟨inPort, Set.mem_singleton _⟩) ⟨s.1, hsI⟩
    exact hxs_f (hag.symm.trans hinp_s)

/-- Port identifiers for the `eSPF'` feedback compound module (`main.tex:1734-1759`). -/
inductive EspfPort where
  | inp
  | d1Out
  | d2Out
  | mid
  | orOut
  | out
  deriving DecidableEq

/-- Submodule identifiers for the `eSPF'` feedback compound module (`main.tex:1743-1753`). -/
inductive EspfSub where
  | or1
  | or2
  | del1
  | delSqrt2
  | inertial
  deriving DecidableEq

/-- Submodule map of `eSPF'`: two 2-input OR gates, initial-zero pure delay channels of delays `1`
and `√2` in feedback, and a unit-pulse-suppressing inertial delay channel on the output. -/
@[expose] noncomputable def espfPrimeSub : EspfSub → IntervalModule EspfPort
  | .or1 => orGate .inp .d1Out .mid
  | .or2 => orGate .mid .d2Out .orOut
  | .del1 => initZeroDelayChannel 1 .orOut .d1Out
  | .delSqrt2 => initZeroDelayChannel (Real.sqrt 2) .orOut .d2Out
  | .inertial => inertialDelayChannel .orOut .out

/-- The `eSPF'` compound module (`main.tex:1734-1759`). -/
@[expose] noncomputable def espfPrimeCompound : CompoundModule EspfPort EspfSub where
  inputs := {.inp}
  outputs := {.out}
  sub := espfPrimeSub
  outputs_disjoint := by
    intro s₁ s₂ hne
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    cases s₁ <;> cases s₂ <;> simp_all [espfPrimeSub]
  inputs_disjoint_outputs := by
    intro s
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    cases s <;> simp_all [espfPrimeSub]
  outputs_driven := by
    intro p hp
    obtain rfl : p = .out := Set.mem_singleton_iff.mp hp
    exact ⟨.inertial, by simp [espfPrimeSub]⟩
  inputs_driven := by
    intro s p hp
    cases s with
    | or1 =>
      simp only [espfPrimeSub, orGate_inputs, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact Or.inl (Set.mem_singleton _)
      · exact Or.inr ⟨.del1, by simp [espfPrimeSub]⟩
    | or2 =>
      simp only [espfPrimeSub, orGate_inputs, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact Or.inr ⟨.or1, by simp [espfPrimeSub]⟩
      · exact Or.inr ⟨.delSqrt2, by simp [espfPrimeSub]⟩
    | del1 =>
      simp only [espfPrimeSub, initZeroDelayChannel_inputs, Set.mem_singleton_iff] at hp
      subst hp
      exact Or.inr ⟨.or2, by simp [espfPrimeSub]⟩
    | delSqrt2 =>
      simp only [espfPrimeSub, initZeroDelayChannel_inputs, Set.mem_singleton_iff] at hp
      subst hp
      exact Or.inr ⟨.or2, by simp [espfPrimeSub]⟩
    | inertial =>
      simp only [espfPrimeSub, inertialDelayChannel_inputs, Set.mem_singleton_iff] at hp
      subst hp
      exact Or.inr ⟨.or2, by simp [espfPrimeSub]⟩

/-- Every submodule of `espfPrimeCompound` is a bounded-delay (BD) module (`main.tex:1757`). -/
theorem espfPrimeCompound_sub_isBoundedDelay (s : EspfSub) :
    (espfPrimeCompound.sub s).IsBoundedDelay := by
  rw [IntervalModule.isBoundedDelay_iff]
  cases s with
  | or1 => exact ⟨0, orGate_hasBoundedDelay_zero EspfPort.inp EspfPort.d1Out EspfPort.mid⟩
  | or2 => exact ⟨0, orGate_hasBoundedDelay_zero EspfPort.mid EspfPort.d2Out EspfPort.orOut⟩
  | del1 =>
    exact ⟨1, initZeroDelayChannel_hasBoundedDelay (by norm_num) EspfPort.orOut EspfPort.d1Out⟩
  | delSqrt2 =>
    exact ⟨Real.sqrt 2, initZeroDelayChannel_hasBoundedDelay (Real.sqrt_nonneg 2)
      EspfPort.orOut EspfPort.d2Out⟩
  | inertial => exact ⟨1, inertialDelayChannel_hasBoundedDelay EspfPort.orOut EspfPort.out⟩

/-- Kronecker-style density helper for `{ a + b * √2 | a, b ∈ ℕ }`: for every `Δ > 0`, there is
`T₀ ≥ 0` such that every `t ≥ T₀` lies in `[a + b * √2, a + b * √2 + Δ)` for some `a, b : ℕ`. -/
private theorem exists_nat_add_sqrt2_cover {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ T₀ : ℝ, ∀ t ≥ T₀, ∃ a b : ℕ, t - (a : ℝ) - (b : ℝ) * Real.sqrt 2 ∈ Set.Ico 0 Δ := by
  -- Pigeonhole on `Int.fract (b * √2)` in `N` equal subintervals of `[0, 1)`.
  let N : ℕ := Nat.ceil (1 / Δ) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hinvN_lt : 1 / (N : ℝ) < Δ := by
    rw [div_lt_iff₀ hN_pos]
    have hceil : 1 / Δ ≤ (Nat.ceil (1 / Δ) : ℝ) := Nat.le_ceil _
    have h1 : 1 ≤ (Nat.ceil (1 / Δ) : ℝ) * Δ := (div_le_iff₀ hΔ).mp hceil
    dsimp only [N]
    push_cast
    linarith
  let bucket : Fin (N + 1) → Fin N := fun j ↦
    ⟨Int.toNat (Int.floor (Int.fract ((j.1 : ℝ) * Real.sqrt 2) * (N : ℝ))), by
      have hfr := Int.fract_lt_one ((j.1 : ℝ) * Real.sqrt 2)
      have hlt : Int.fract ((j.1 : ℝ) * Real.sqrt 2) * (N : ℝ) < (N : ℝ) := by nlinarith
      have hfl : Int.floor (Int.fract ((j.1 : ℝ) * Real.sqrt 2) * (N : ℝ)) < (N : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast hlt)
      omega⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  obtain ⟨j₁, j₂, hjne, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hex_ord : ∃ b₁ b₂ : ℕ, b₁ < b₂ ∧
      |Int.fract ((b₂ : ℝ) * Real.sqrt 2) - Int.fract ((b₁ : ℝ) * Real.sqrt 2)| < 1 / (N : ℝ) := by
    have hfl_eq : ∀ u v : Fin (N + 1), bucket u = bucket v →
        |Int.fract ((u.1 : ℝ) * Real.sqrt 2) - Int.fract ((v.1 : ℝ) * Real.sqrt 2)| <
          1 / (N : ℝ) := by
      intro u v huv
      have hval : Int.toNat (Int.floor (Int.fract ((u.1 : ℝ) * Real.sqrt 2) * (N : ℝ))) =
          Int.toNat (Int.floor (Int.fract ((v.1 : ℝ) * Real.sqrt 2) * (N : ℝ))) :=
        congrArg Fin.val huv
      have hu_nn : 0 ≤ Int.floor (Int.fract ((u.1 : ℝ) * Real.sqrt 2) * (N : ℝ)) :=
        Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) (le_of_lt hN_pos))
      have hv_nn : 0 ≤ Int.floor (Int.fract ((v.1 : ℝ) * Real.sqrt 2) * (N : ℝ)) :=
        Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) (le_of_lt hN_pos))
      have hfeq : Int.floor (Int.fract ((u.1 : ℝ) * Real.sqrt 2) * (N : ℝ)) =
          Int.floor (Int.fract ((v.1 : ℝ) * Real.sqrt 2) * (N : ℝ)) := by omega
      have h1 := Int.floor_le (Int.fract ((u.1 : ℝ) * Real.sqrt 2) * (N : ℝ))
      have h2 := Int.lt_floor_add_one (Int.fract ((u.1 : ℝ) * Real.sqrt 2) * (N : ℝ))
      have h3 := Int.floor_le (Int.fract ((v.1 : ℝ) * Real.sqrt 2) * (N : ℝ))
      have h4 := Int.lt_floor_add_one (Int.fract ((v.1 : ℝ) * Real.sqrt 2) * (N : ℝ))
      rw [hfeq] at h1 h2
      rw [abs_lt]
      constructor
      · rw [neg_lt, lt_div_iff₀ hN_pos]; linarith
      · rw [lt_div_iff₀ hN_pos]; linarith
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hgt
    · exact ⟨j₁.1, j₂.1, hlt, hfl_eq j₂ j₁ hbeq.symm⟩
    · exact ⟨j₂.1, j₁.1, hgt, hfl_eq j₁ j₂ hbeq⟩
  obtain ⟨b₁, b₂, hb_lt, hfr_diff⟩ := hex_ord
  let c : ℕ := b₂ - b₁
  have hc_pos : 0 < c := Nat.sub_pos_of_lt hb_lt
  let d_int : ℤ := Int.floor ((b₂ : ℝ) * Real.sqrt 2) - Int.floor ((b₁ : ℝ) * Real.sqrt 2)
  have hd_nn : 0 ≤ d_int := by
    have hle : (b₁ : ℝ) * Real.sqrt 2 ≤ (b₂ : ℝ) * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hb_lt)) (Real.sqrt_nonneg 2)
    have hfl : Int.floor ((b₁ : ℝ) * Real.sqrt 2) ≤ Int.floor ((b₂ : ℝ) * Real.sqrt 2) :=
      Int.floor_mono hle
    dsimp only [d_int]
    omega
  let d : ℕ := Int.toNat d_int
  have hd_eq : (d : ℤ) = d_int := Int.toNat_of_nonneg hd_nn
  let δ : ℝ := (c : ℝ) * Real.sqrt 2 - (d : ℝ)
  have hδ_eq : δ = Int.fract ((b₂ : ℝ) * Real.sqrt 2) - Int.fract ((b₁ : ℝ) * Real.sqrt 2) := by
    have hc_cast : (c : ℝ) = (b₂ : ℝ) - (b₁ : ℝ) := Nat.cast_sub (le_of_lt hb_lt)
    have hd_cast : (d : ℝ) = (Int.floor ((b₂ : ℝ) * Real.sqrt 2) : ℝ) -
        (Int.floor ((b₁ : ℝ) * Real.sqrt 2) : ℝ) := by
      have : ((d : ℤ) : ℝ) = (d_int : ℝ) := by exact_mod_cast hd_eq
      push_cast [d_int] at this
      exact_mod_cast this
    dsimp only [δ]
    rw [hc_cast, hd_cast, Int.fract, Int.fract]
    ring
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have hmul : (c : ℝ) * Real.sqrt 2 = (d : ℝ) := sub_eq_zero.mp h0
    have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc_pos)
    have hrat : (((d : ℚ) / (c : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      rw [div_eq_iff hc_ne]
      linarith
    exact irrational_sqrt_two ⟨(d : ℚ) / (c : ℚ), hrat⟩
  have hδ_abs : |δ| < Δ := hδ_eq ▸ hfr_diff.trans hinvN_lt
  rcases lt_or_gt_of_ne hδ_ne with hδ_neg | hδ_pos
  · -- Case `δ < 0`: let `δ' = -δ = d - c * √2 ∈ (0, Δ)`.
    let δ' : ℝ := -δ
    have hδ'_pos : 0 < δ' := neg_pos.mpr hδ_neg
    have hδ'_lt : δ' < Δ := by
      dsimp only [δ']
      rwa [abs_of_neg hδ_neg] at hδ_abs
    let K : ℕ := Nat.ceil (1 / δ') + 1
    refine ⟨(K : ℝ) * (d : ℝ), fun t ht ↦ ?_⟩
    have ht_nn : 0 ≤ t := by
      have : (0 : ℝ) ≤ (K : ℝ) * (d : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    let r : ℝ := Int.fract t
    have hr_nn : 0 ≤ r := Int.fract_nonneg t
    have hr_lt : r < 1 := Int.fract_lt_one t
    let m : ℕ := Int.toNat (Int.floor ((1 - r) / δ')) + 1
    have hm_le_K : m ≤ K := by
      have hdiv_le : (1 - r) / δ' ≤ 1 / δ' :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hδ'_pos)
      have hle_ceil : (1 - r) / δ' ≤ (Nat.ceil (1 / δ') : ℝ) := hdiv_le.trans (Nat.le_ceil _)
      have hfl_le : Int.floor ((1 - r) / δ') ≤ (Nat.ceil (1 / δ') : ℤ) :=
        Int.floor_le_iff.mpr (by push_cast; linarith)
      dsimp only [m, K]
      omega
    have hm_cast : (m : ℝ) = (Int.floor ((1 - r) / δ') : ℝ) + 1 := by
      have hnn : 0 ≤ Int.floor ((1 - r) / δ') :=
        Int.floor_nonneg.mpr (div_nonneg (by linarith) (le_of_lt hδ'_pos))
      dsimp only [m]
      push_cast
      have hto : ((Int.toNat (Int.floor ((1 - r) / δ')) : ℤ) : ℝ) =
          (Int.floor ((1 - r) / δ') : ℝ) := by rw [Int.toNat_of_nonneg hnn]
      exact_mod_cast congrArg (· + (1 : ℝ)) hto
    have hm_gt : 1 - r < (m : ℝ) * δ' := by
      have h1 : (1 - r) / δ' < (m : ℝ) := hm_cast ▸ Int.lt_floor_add_one _
      exact (div_lt_iff₀ hδ'_pos).mp h1
    have hm_le : (m : ℝ) * δ' ≤ (1 - r) + δ' := by
      have h1 : (m : ℝ) - 1 ≤ (1 - r) / δ' := by
        rw [hm_cast]; linarith [Int.floor_le ((1 - r) / δ')]
      have h2 := (le_div_iff₀ hδ'_pos).mp h1
      linarith
    have hfl_t_ge : (m * d : ℤ) ≤ Int.floor t := by
      have hmd_le : ((m * d : ℕ) : ℝ) ≤ t := by
        have h1 : ((m * d : ℕ) : ℝ) ≤ (K : ℝ) * (d : ℝ) := by
          push_cast
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_le_K) (Nat.cast_nonneg _)
        linarith
      exact Int.le_floor.mpr (by exact_mod_cast hmd_le)
    let a : ℕ := Int.toNat (Int.floor t + 1 - (m * d : ℤ))
    have ha_cast : (a : ℝ) = (Int.floor t : ℝ) + 1 - (m : ℝ) * (d : ℝ) := by
      have hnn : 0 ≤ Int.floor t + 1 - (m * d : ℤ) := by omega
      have h1 : ((a : ℤ) : ℝ) = ((Int.floor t + 1 - (m * d : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      push_cast at h1
      exact_mod_cast h1
    refine ⟨a, m * c, ?_, ?_⟩
    · have hval : t - (a : ℝ) - ((m * c : ℕ) : ℝ) * Real.sqrt 2 = r - 1 + (m : ℝ) * δ' := by
        rw [ha_cast]
        push_cast
        dsimp only [r, Int.fract, δ', δ]
        ring
      linarith
    · have hval : t - (a : ℝ) - ((m * c : ℕ) : ℝ) * Real.sqrt 2 = r - 1 + (m : ℝ) * δ' := by
        rw [ha_cast]
        push_cast
        dsimp only [r, Int.fract, δ', δ]
        ring
      linarith
  · -- Case `δ > 0`: `δ = c * √2 - d ∈ (0, Δ)`.
    have hδ_lt : δ < Δ := by rwa [abs_of_pos hδ_pos] at hδ_abs
    let K : ℕ := Nat.ceil (1 / δ) + 1
    refine ⟨(K : ℝ) * (d : ℝ), fun t ht ↦ ?_⟩
    let r : ℝ := Int.fract t
    have hr_nn : 0 ≤ r := Int.fract_nonneg t
    have hr_lt : r < 1 := Int.fract_lt_one t
    let m : ℕ := Int.toNat (Int.floor (r / δ))
    have hm_le_K : m ≤ K := by
      have hdiv_le : r / δ ≤ 1 / δ :=
        div_le_div_of_nonneg_right (le_of_lt hr_lt) (le_of_lt hδ_pos)
      have hle_ceil : r / δ ≤ (Nat.ceil (1 / δ) : ℝ) := hdiv_le.trans (Nat.le_ceil _)
      have hfl_le : Int.floor (r / δ) ≤ (Nat.ceil (1 / δ) : ℤ) :=
        Int.floor_le_iff.mpr (by push_cast; linarith)
      dsimp only [m, K]
      omega
    have hm_cast : (m : ℝ) = (Int.floor (r / δ) : ℝ) := by
      have hnn : 0 ≤ Int.floor (r / δ) := Int.floor_nonneg.mpr (div_nonneg hr_nn (le_of_lt hδ_pos))
      have h1 : ((m : ℤ) : ℝ) = (Int.floor (r / δ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      exact_mod_cast h1
    have hm_le : (m : ℝ) * δ ≤ r := (le_div_iff₀ hδ_pos).mp (hm_cast ▸ Int.floor_le (r / δ))
    have hm_gt : r < ((m : ℝ) + 1) * δ :=
      (div_lt_iff₀ hδ_pos).mp (hm_cast ▸ Int.lt_floor_add_one (r / δ))
    have hfl_t_ge : (m * d : ℤ) ≤ Int.floor t := by
      have hmd_le : ((m * d : ℕ) : ℝ) ≤ t := by
        have h1 : ((m * d : ℕ) : ℝ) ≤ (K : ℝ) * (d : ℝ) := by
          push_cast
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_le_K) (Nat.cast_nonneg _)
        linarith
      exact Int.le_floor.mpr (by exact_mod_cast hmd_le)
    let a : ℕ := Int.toNat (Int.floor t - (m * d : ℤ))
    have ha_cast : (a : ℝ) = (Int.floor t : ℝ) - (m : ℝ) * (d : ℝ) := by
      have hnn : 0 ≤ Int.floor t - (m * d : ℤ) := by omega
      have h1 : ((a : ℤ) : ℝ) = ((Int.floor t - (m * d : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      push_cast at h1
      exact_mod_cast h1
    refine ⟨a, m * c, ?_, ?_⟩
    · have hval : t - (a : ℝ) - ((m * c : ℕ) : ℝ) * Real.sqrt 2 = r - (m : ℝ) * δ := by
        rw [ha_cast]
        push_cast
        dsimp only [r, Int.fract, δ]
        ring
      linarith
    · have hval : t - (a : ℝ) - ((m * c : ℕ) : ℝ) * Real.sqrt 2 = r - (m : ℝ) * δ := by
        rw [ha_cast]
        push_cast
        dsimp only [r, Int.fract, δ]
        ring
      linarith

/-- Eventual stabilization of `eSPF'` (`main.tex:1737-1742`): given an input pulse of any positive
duration `Δ > 0` on `[0, Δ)`, there is `T₀` such that EVERY full-line feasible execution of
`espfPrimeCompound` satisfies `out(t) = true` for all `t ≥ T₀`. -/
theorem espfPrime_eventually_high {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ T₀ : ℝ, ∀ (out : espfPrimeCompound.toBasicModule.outputs → Signal),
      out ∈ espfPrimeCompound.toBasicModule.spec (fun _ t ↦ decide (t ∈ Set.Ico 0 Δ)) →
      ∀ t ≥ T₀, out ⟨EspfPort.out, Set.mem_singleton _⟩ t = true := by
  obtain ⟨T₁, hcov⟩ := exists_nat_add_sqrt2_cover hΔ
  refine ⟨T₁ + 1, fun out hout t ht ↦ ?_⟩
  obtain ⟨w, hwsub, hwinp, hwout⟩ := CompoundModule.mem_toBasicModule_spec.mp hout
  have hor1 : ∀ s : ℝ, w .mid s = (w .inp s || w .d1Out s) :=
    BasicModule.mem_toIntervalModule_toBasicModule_spec.mp (hwsub .or1)
  have hor2 : ∀ s : ℝ, w .orOut s = (w .mid s || w .d2Out s) :=
    BasicModule.mem_toIntervalModule_toBasicModule_spec.mp (hwsub .or2)
  have hdel1 : (∀ s < 0, w .d1Out s = false) ∧ (∀ s ≥ 0, w .d1Out s = w .orOut (s - 1)) :=
    BasicModule.mem_toIntervalModule_toBasicModule_spec.mp (hwsub .del1)
  have hdel2 : (∀ s < 0, w .d2Out s = false) ∧
      (∀ s ≥ 0, w .d2Out s = w .orOut (s - Real.sqrt 2)) :=
    BasicModule.mem_toIntervalModule_toBasicModule_spec.mp (hwsub .delSqrt2)
  have hiner : ∀ s : ℝ, w .out s = true ↔ ∀ u ∈ Set.Icc (s - 1) s, w .orOut u = true :=
    BasicModule.mem_toIntervalModule_toBasicModule_spec.mp (hwsub .inertial)
  have hinp_eq : ∀ s : ℝ, w .inp s = decide (s ∈ Set.Ico 0 Δ) := fun s ↦
    congrFun (hwinp ⟨EspfPort.inp, Set.mem_singleton _⟩) s
  have hor_prop : ∀ (n : ℕ) (a b : ℕ), a + b = n →
      ∀ s : ℝ, s - (a : ℝ) - (b : ℝ) * Real.sqrt 2 ∈ Set.Ico 0 Δ → w .orOut s = true := by
    intro n
    induction n with
    | zero =>
      intro a b hab s hs
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      have hs' : s ∈ Set.Ico 0 Δ := by simpa using hs
      rw [hor2 s, hor1 s, hinp_eq s]
      simp [hs']
    | succ n ih =>
      intro a b hab s hs
      have hs_nn : 0 ≤ s := by
        have h1 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
        have h2 : (0 : ℝ) ≤ (b : ℝ) * Real.sqrt 2 :=
          mul_nonneg (Nat.cast_nonneg b) (Real.sqrt_nonneg 2)
        linarith [hs.1]
      cases a with
      | succ a' =>
        have hprev : w .orOut (s - 1) = true := ih a' b (by omega) (s - 1) (by
          push_cast at hs
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        rw [hor2 s, hor1 s, hdel1.2 s hs_nn, hprev]
        simp
      | zero =>
        cases b with
        | zero => omega
        | succ b' =>
          have hprev : w .orOut (s - Real.sqrt 2) = true :=
            ih 0 b' (by omega) (s - Real.sqrt 2) (by
              push_cast at hs ⊢
              exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          rw [hor2 s, hdel2.2 s hs_nn, hprev]
          simp
  have hout_eq := congrFun (hwout ⟨EspfPort.out, Set.mem_singleton _⟩) t
  have hw_true : w .out t = true := (hiner t).mpr fun u hu ↦ by
    obtain ⟨a, b, hab⟩ := hcov u (by linarith [hu.1])
    exact hor_prop (a + b) a b rfl u hab
  exact hout_eq.symm.trans hw_true

/-- Unbounded delay of `eSPF'` (`main.tex:1738-1740`, `1754-1757`): for every `n : ℕ`, taking
`Δ = 1 / (2 * ((n + 1) ^ 2 + 1)) > 0` admits a full-line feasible execution of `espfPrimeCompound`
on the pulse `[0, Δ)` whose output remains `false` for all `t ≤ n`. -/
theorem espfPrime_low_up_to (n : ℕ) :
    let Δ : ℝ := 1 / (2 * (((n + 1) * (n + 1) + 1 : ℕ) : ℝ))
    0 < Δ ∧
    ∃ out : espfPrimeCompound.toBasicModule.outputs → Signal,
      out ∈ espfPrimeCompound.toBasicModule.spec (fun _ t ↦ decide (t ∈ Set.Ico 0 Δ)) ∧
      ∀ t ≤ (n : ℝ), out ⟨EspfPort.out, Set.mem_singleton _⟩ t = false := by
  classical
  let K : ℕ := (n + 1) * (n + 1) + 1
  let Δ : ℝ := 1 / (2 * (K : ℝ))
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hΔ_pos : 0 < Δ := one_div_pos.mpr (by linarith)
  let inpSig : Signal := fun t ↦ decide (t ∈ Set.Ico 0 Δ)
  let orSig : Signal := fun t ↦
    decide (∃ a b : ℕ, t - (a : ℝ) - (b : ℝ) * Real.sqrt 2 ∈ Set.Ico 0 Δ)
  let d1Sig : Signal := fun t ↦ if t < 0 then false else orSig (t - 1)
  let d2Sig : Signal := fun t ↦ if t < 0 then false else orSig (t - Real.sqrt 2)
  let midSig : Signal := fun t ↦ inpSig t || d1Sig t
  let outSig : Signal := fun t ↦ decide (∀ s ∈ Set.Icc (t - 1) t, orSig s = true)
  have hor_eq : ∀ t : ℝ, orSig t = (midSig t || d2Sig t) := by
    intro t
    by_cases ht0 : t < 0
    · have hor_f : orSig t = false := by
        simp only [orSig, decide_eq_false_iff_not]
        rintro ⟨a, b, hs⟩
        have h1 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
        have h2 : (0 : ℝ) ≤ (b : ℝ) * Real.sqrt 2 :=
          mul_nonneg (Nat.cast_nonneg b) (Real.sqrt_nonneg 2)
        linarith [hs.1]
      have hinp_f : inpSig t = false := by
        simp only [inpSig, decide_eq_false_iff_not]
        exact fun h ↦ not_le.mpr ht0 h.1
      simp [hor_f, midSig, hinp_f, d1Sig, d2Sig, ht0]
    · apply Bool.eq_iff_iff.mpr
      simp only [orSig, midSig, inpSig, d1Sig, d2Sig, ht0, ↓reduceIte, Bool.or_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ⟨a, b, hs⟩
        cases a with
        | succ a' =>
          refine Or.inl (Or.inr ⟨a', b, ?_⟩)
          push_cast at hs
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        | zero =>
          cases b with
          | zero => exact Or.inl (Or.inl (by simpa using hs))
          | succ b' =>
            refine Or.inr ⟨0, b', ?_⟩
            push_cast at hs ⊢
            exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · rintro ((hs | ⟨a', b, hs⟩) | ⟨a, b', hs⟩)
        · exact ⟨0, 0, by simpa using hs⟩
        · exact ⟨a' + 1, b, by push_cast; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
        · exact ⟨a, b' + 1, by push_cast; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  refine ⟨hΔ_pos, fun _ ↦ outSig, ?_, ?_⟩
  · apply CompoundModule.mem_toBasicModule_spec.mpr
    let w : EspfPort → Signal := fun port ↦
      match port with
      | .inp => inpSig
      | .d1Out => d1Sig
      | .d2Out => d2Sig
      | .mid => midSig
      | .orOut => orSig
      | .out => outSig
    refine ⟨w, fun s ↦ ?_, fun ⟨p, hp⟩ ↦ by
      obtain rfl : p = .inp := Set.mem_singleton_iff.mp hp; rfl, fun ⟨p, hp⟩ ↦ by
      obtain rfl : p = .out := Set.mem_singleton_iff.mp hp; rfl⟩
    cases s with
    | or1 => exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr fun _ ↦ rfl
    | or2 => exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr hor_eq
    | del1 =>
      exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr
        ⟨fun t ht ↦ by simp [w, d1Sig, ht], fun t ht ↦ by simp [w, d1Sig, not_lt.mpr ht]⟩
    | delSqrt2 =>
      exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr
        ⟨fun t ht ↦ by simp [w, d2Sig, ht], fun t ht ↦ by simp [w, d2Sig, not_lt.mpr ht]⟩
    | inertial =>
      exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr fun t ↦ by
        simp [w, outSig]
  · intro t ht
    by_cases ht1 : t < 1
    · simp only [outSig, decide_eq_false_iff_not]
      intro hall
      have hleft := hall (t - 1) ⟨le_rfl, by linarith⟩
      simp only [orSig, decide_eq_true_eq] at hleft
      obtain ⟨a, b, hs⟩ := hleft
      have h1 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have h2 : (0 : ℝ) ≤ (b : ℝ) * Real.sqrt 2 :=
        mul_nonneg (Nat.cast_nonneg b) (Real.sqrt_nonneg 2)
      linarith [hs.1]
    · simp only [outSig, decide_eq_false_iff_not]
      intro hall
      -- Pigeonhole on `K + 1` points `(t - 1) + j / K ∈ [t - 1, t]` vs `(n + 1)^2` pairs `(a, b)`.
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      let x : Fin (K + 1) → ℝ := fun j ↦ (t - 1) + (j.1 : ℝ) / (K : ℝ)
      have hx_mem : ∀ j : Fin (K + 1), x j ∈ Set.Icc (t - 1) t := by
        intro j
        have hj_le : (j.1 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ j.2)
        have hdiv_le : (j.1 : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr hj_le
        have hdiv_nn : 0 ≤ (j.1 : ℝ) / (K : ℝ) :=
          div_nonneg (Nat.cast_nonneg (α := ℝ) j.1) (le_of_lt hK_pos)
        exact ⟨by dsimp only [x]; linarith, by dsimp only [x]; linarith⟩
      have hex_pair : ∀ j : Fin (K + 1),
          ∃ p : Fin (n + 1) × Fin (n + 1),
            x j - (p.1.1 : ℝ) - (p.2.1 : ℝ) * Real.sqrt 2 ∈ Set.Ico 0 Δ := by
        intro j
        have hj_true := hall (x j) (hx_mem j)
        simp only [orSig, decide_eq_true_eq] at hj_true
        obtain ⟨a, b, hs⟩ := hj_true
        have hx_le_n : x j ≤ (n : ℝ) := (hx_mem j).2.trans ht
        have ha_le : (a : ℝ) ≤ (n : ℝ) := by
          have hb_nn : (0 : ℝ) ≤ (b : ℝ) * Real.sqrt 2 :=
            mul_nonneg (Nat.cast_nonneg b) (Real.sqrt_nonneg 2)
          linarith [hs.1]
        have hb_le : (b : ℝ) ≤ (n : ℝ) := by
          have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
          have hb1 : (b : ℝ) ≤ (b : ℝ) * Real.sqrt 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) b]
          linarith [hs.1]
        have ha_lt : a < n + 1 := Nat.lt_succ_of_le (by exact_mod_cast ha_le)
        have hb_lt : b < n + 1 := Nat.lt_succ_of_le (by exact_mod_cast hb_le)
        exact ⟨(⟨a, ha_lt⟩, ⟨b, hb_lt⟩), hs⟩
      let f : Fin (K + 1) → Fin (n + 1) × Fin (n + 1) := fun j ↦ (hex_pair j).choose
      have hcard : Fintype.card (Fin (n + 1) × Fin (n + 1)) < Fintype.card (Fin (K + 1)) := by
        simp only [Fintype.card_prod, Fintype.card_fin]
        dsimp only [K]
        omega
      obtain ⟨j₁, j₂, hjne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have h1 := (hex_pair j₁).choose_spec
      have h2 := (hex_pair j₂).choose_spec
      change x j₁ - ((f j₁).1.1 : ℝ) - ((f j₁).2.1 : ℝ) * Real.sqrt 2 ∈ Set.Ico 0 Δ at h1
      change x j₂ - ((f j₂).1.1 : ℝ) - ((f j₂).2.1 : ℝ) * Real.sqrt 2 ∈ Set.Ico 0 Δ at h2
      rw [hfeq] at h1
      have hdiff_lt : |x j₁ - x j₂| < Δ := by
        rw [abs_lt]
        exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      have hdiff_ge : 1 / (K : ℝ) ≤ |x j₁ - x j₂| := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hgt
        · have hge1 : (1 : ℝ) ≤ (j₂.1 : ℝ) - (j₁.1 : ℝ) := by
            have : j₁.1 + 1 ≤ j₂.1 := hlt
            have : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast this
            linarith
          have heq : x j₂ - x j₁ = ((j₂.1 : ℝ) - (j₁.1 : ℝ)) / (K : ℝ) := by
            dsimp only [x]; ring
          have hpos : 0 < x j₂ - x j₁ := by
            rw [heq]; exact div_pos (by linarith) hK_pos
          rw [abs_sub_comm, abs_of_pos hpos, heq]
          exact div_le_div_of_nonneg_right hge1 (le_of_lt hK_pos)
        · have hge1 : (1 : ℝ) ≤ (j₁.1 : ℝ) - (j₂.1 : ℝ) := by
            have : j₂.1 + 1 ≤ j₁.1 := hgt
            have : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast this
            linarith
          have heq : x j₁ - x j₂ = ((j₁.1 : ℝ) - (j₂.1 : ℝ)) / (K : ℝ) := by
            dsimp only [x]; ring
          have hpos : 0 < x j₁ - x j₂ := by
            rw [heq]; exact div_pos (by linarith) hK_pos
          rw [abs_of_pos hpos, heq]
          exact div_le_div_of_nonneg_right hge1 (le_of_lt hK_pos)
      have hΔ_lt : Δ < 1 / (K : ℝ) := by
        dsimp only [Δ]
        exact one_div_lt_one_div_of_lt hK_pos (by linarith)
      linarith

/-- **Feedback BD-Non-Preservation (`main.tex:1728-1760`)**: All submodules of `espfPrimeCompound`
have bounded delay, yet `espfPrimeCompound` is NOT a bounded-delay module. -/
theorem espfPrimeCompound_not_isBoundedDelay :
    (∀ s : EspfSub, (espfPrimeCompound.sub s).IsBoundedDelay) ∧
    ¬ espfPrimeCompound.toIntervalModule.IsBoundedDelay := by
  refine ⟨espfPrimeCompound_sub_isBoundedDelay, fun hbd ↦ ?_⟩
  rw [IntervalModule.isBoundedDelay_iff] at hbd
  obtain ⟨B, hBD'⟩ := hbd
  rw [IntervalModule.hasBoundedDelay_iff] at hBD'
  obtain ⟨_, hBD⟩ := hBD'
  let n : ℕ := Nat.ceil B + 2
  have hn_gt : B + 1 < (n : ℝ) := by
    have hceil : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    dsimp only [n]
    push_cast
    linarith
  obtain ⟨hΔ_pos, outLow, houtLow_spec, houtLow_zero⟩ := espfPrime_low_up_to n
  let Δ : ℝ := 1 / (2 * (((n + 1) * (n + 1) + 1 : ℕ) : ℝ))
  have hΔ_le1 : Δ ≤ 1 := by
    dsimp only [Δ]
    have hpos : (0 : ℝ) < 2 * (((n + 1) * (n + 1) + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_one hpos]
    have : (1 : ℝ) ≤ (((n + 1) * (n + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos ((n + 1) * (n + 1))
    linarith
  let inpPulse : Signal := fun t ↦ decide (t ∈ Set.Ico 0 Δ)
  -- The all-`false` output on `ℝ` is infeasible on input `inpPulse` (by eventual stabilization).
  have hnot : (fun _ : espfPrimeCompound.toIntervalModule.outputs ↦
      fun _ : TimeInterval.univ ↦ false) ∉
      espfPrimeCompound.toIntervalModule.spec TimeInterval.univ
        (fun _ ↦ restrictFromReal TimeInterval.univ inpPulse) := by
    intro hmem
    obtain ⟨T₀, hev⟩ := espfPrime_eventually_high hΔ_pos
    have h1 := hev (fun _ _ ↦ false) hmem T₀ le_rfl
    exact Bool.false_ne_true h1
  obtain ⟨I, hIU, hcomp, hlen, hnotI⟩ := hBD TimeInterval.univ _ _ hnot
  have hsc : espfPrimeCompound.toIntervalModule.IsSubsetClosed :=
    espfPrimeCompound.toIntervalModule_isSubsetClosed fun s ↦ by
      cases s <;> exact BasicModule.toIntervalModule_isSubsetClosed _
  apply hnotI
  by_cases hgt : ∃ t₀ : I, (n : ℝ) < t₀.1
  · -- `I` contains a point `> n`: since `|I| ≤ B < n - 1`, `I ⊆ (1, ∞)`, so `inpPulse = false` on
    -- `I`, matching the all-zero full-line execution.
    obtain ⟨t₀, ht₀⟩ := hgt
    obtain ⟨a, b, _, hIeq⟩ := TimeInterval.exists_eq_Icc_of_isCompact_nonempty hcomp ⟨t₀.1, t₀.2⟩
    have hbdd : Bornology.IsBounded (I : Set ℝ) := by
      rw [hIeq, TimeInterval.coe_Icc]
      exact Metric.isBounded_Icc a b
    have hall_zero : (fun _ : espfPrimeCompound.toBasicModule.outputs ↦ fun _ : ℝ ↦ false) ∈
        espfPrimeCompound.toBasicModule.spec (fun _ _ ↦ false) := by
      apply CompoundModule.mem_toBasicModule_spec.mpr
      refine ⟨fun _ _ ↦ false, fun s ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
      cases s with
      | or1 => exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr fun _ ↦ rfl
      | or2 => exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr fun _ ↦ rfl
      | del1 =>
        exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      | delSqrt2 =>
        exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      | inertial =>
        exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr fun t ↦ by
          constructor
          · intro h; exact (Bool.false_ne_true h).elim
          · intro hall; exact hall t ⟨by linarith, le_rfl⟩
    have hrest :
        restrictPortSignals hIU
          (fun _ : espfPrimeCompound.toIntervalModule.outputs ↦
            fun _ : TimeInterval.univ ↦ false) ∈
        espfPrimeCompound.toIntervalModule.spec I
          (restrictPortSignals hIU
            (fun _ : espfPrimeCompound.toIntervalModule.inputs ↦
              fun _ : TimeInterval.univ ↦ false)) :=
      hsc.restrict hIU hall_zero
    have hin_eq :
        restrictPortSignals hIU
          (fun _ : espfPrimeCompound.toIntervalModule.inputs ↦
            fun _ : TimeInterval.univ ↦ false) =
        restrictPortSignals hIU
          (fun _ : espfPrimeCompound.toIntervalModule.inputs ↦
            restrictFromReal TimeInterval.univ inpPulse) := by
      funext ⟨p, hp⟩ t
      have hdist : |t.1 - t₀.1| ≤ I.length := TimeInterval.dist_le_length hbdd t.2 t₀.2
      have hgt1 : 1 < t.1 := by
        have habs := abs_le.mp (hdist.trans hlen)
        linarith [habs.1]
      have hnotIco : t.1 ∉ Set.Ico 0 Δ := fun h ↦ by linarith [h.2]
      symm
      exact decide_eq_false_iff_not.mpr hnotIco
    rwa [hin_eq] at hrest
  · -- `I ⊆ (-∞, n]`: restricting `outLow` to `I` agrees with `false` everywhere on `I`!
    push Not at hgt
    have hrest :
        restrictPortSignals hIU
          (restrictPortsFromReal TimeInterval.univ outLow) ∈
        espfPrimeCompound.toIntervalModule.spec I
          (restrictPortSignals hIU
            (fun _ : espfPrimeCompound.toIntervalModule.inputs ↦
              restrictFromReal TimeInterval.univ inpPulse)) :=
      hsc.restrict hIU houtLow_spec
    have hout_eq :
        restrictPortSignals hIU (restrictPortsFromReal TimeInterval.univ outLow) =
        restrictPortSignals hIU
          (fun _ : espfPrimeCompound.toIntervalModule.outputs ↦
            fun _ : TimeInterval.univ ↦ false) := by
      funext ⟨p, hp⟩ t
      obtain rfl : p = .out := Set.mem_singleton_iff.mp hp
      exact houtLow_zero t.1 (hgt t)
    rwa [hout_eq] at hrest

end Papers.arxiv_2208_08147
