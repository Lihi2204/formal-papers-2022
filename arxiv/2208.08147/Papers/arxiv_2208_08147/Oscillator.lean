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

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Resettable and Self-Stabilizing Oscillators

This module formalizes the oscillator circuits of Section 3 (Figure 1, `main.tex:520-576`),
Section 5 (`main.tex:1185-1193`), and Section 6 (Figure 5 and Lemma 1, `main.tex:1311-1575`) of
M. Függer, C. Lenzen, and U. Schmid, *On Specifications and Proofs of Timed Circuits*
(`arXiv:2208.08147`).

## Main definitions

* `Papers.arxiv_2208_08147.resetOscCompound`: The Figure 1 resettable digital oscillator
  composed of a unit-delay channel, an inverter, and an AND gate (`main.tex:520-568`).
* `Papers.arxiv_2208_08147.watchdogMemBasic` and `watchdogMem`: The watchdog-timed memory
  cell `Mem` (`main.tex:1352-1358`).
* `Papers.arxiv_2208_08147.oscWave`, `oscBasic`, `oscModule`: The target periodic oscillator
  specification `osc` (`main.tex:1363-1376`).
* `Papers.arxiv_2208_08147.ssOscCompound`: The Figure 5 self-stabilizing oscillator compound
  module (`main.tex:1311-1359`).

## Main results

* `Papers.arxiv_2208_08147.resetOscCompound_not_selfStabilizing`: The Figure 1 oscillator is
  not a self-stabilizing implementation of a unit-period oscillator (`main.tex:1185-1193`).
* `Papers.arxiv_2208_08147.watchdogMem_zeroSet_isClosed`: For any feasible execution of `Mem`,
  the zero set `{t : ℝ | Y t = false}` is closed (`main.tex:1357-1358`).
* `Papers.arxiv_2208_08147.ssOsc_isStabilizingImpl_of_lt`: Sharp repair of Lemma 1
  (`main.tex:1541-1573`): when `0 ≤ d` and `d < T`, `ssOscCompound T d` is a
  `(T + 2 * d)`-stabilizing implementation of `oscModule T d .y`.
* `Papers.arxiv_2208_08147.ssOsc_not_selfStabilizing_of_le`: Boundary counterexample and
  converse (`main.tex:1541-1544`, `1574-1575`): for all `0 < T` and `T ≤ d` (including the
  boundary `T = d`), `ssOscCompound T d` is not a self-stabilizing implementation of
  `oscModule T d .y`.
-/

public section

namespace Papers.arxiv_2208_08147

universe u

/-! ### Target Periodic Oscillator Specification `osc` (`main.tex:1363-1376`) -/

/-- Periodic oscillator waveform with high-phase duration `T`, low-phase duration `d`, and offset
`δ`: outputs `true` iff `∃ z : ℤ, ∃ τ ∈ (0, T), t = δ + z * (T + d) + τ` (`main.tex:1370-1376`). -/
noncomputable def oscWave (T d δ : ℝ) : Signal := by
  classical
  exact fun t ↦ decide (∃ (z : ℤ) (τ : ℝ), τ ∈ Set.Ioo 0 T ∧ t = δ + (z : ℝ) * (T + d) + τ)

theorem oscWave_eq_true_iff {T d δ t : ℝ} :
    oscWave T d δ t = true ↔
      ∃ (z : ℤ) (τ : ℝ), τ ∈ Set.Ioo 0 T ∧ t = δ + (z : ℝ) * (T + d) + τ := by
  classical
  simp [oscWave]

theorem oscWave_eq_false_iff {T d δ t : ℝ} :
    oscWave T d δ t = false ↔
      ∀ (z : ℤ) (τ : ℝ), τ ∈ Set.Ioo 0 T → t ≠ δ + (z : ℝ) * (T + d) + τ := by
  classical
  simp [oscWave]

/-- If `0 ≤ d`, `0 < T`, and `t = δ + z₀ * (T + d) + r` with `r ∈ [T, T + d]`, then
`oscWave T d δ t = false`. -/
theorem oscWave_eq_false_of_low_phase {T d δ : ℝ} (hd : 0 ≤ d) (hT : 0 < T)
    (z₀ : ℤ) {r : ℝ} (hr₁ : T ≤ r) (hr₂ : r ≤ T + d) :
    oscWave T d δ (δ + (z₀ : ℝ) * (T + d) + r) = false := by
  rw [oscWave_eq_false_iff]
  intro z τ hτ heq
  have hP : 0 < T + d := by linarith
  have hdiff : ((z₀ - z : ℤ) : ℝ) * (T + d) = τ - r := by
    push_cast
    linarith
  have hlt : τ - r < 0 := by linarith [hτ.2]
  have hgt : -(T + d) < τ - r := by linarith [hτ.1]
  have hneg : ((z₀ - z : ℤ) : ℝ) < 0 := by nlinarith
  have hgt_neg1 : (-1 : ℝ) < ((z₀ - z : ℤ) : ℝ) := by nlinarith
  have hz1 : z₀ - z < 0 := by exact_mod_cast hneg
  have hz2 : (-1 : ℤ) < z₀ - z := by exact_mod_cast hgt_neg1
  omega

/-- If `0 ≤ d` and `0 < T`, then `oscWave T d δ (δ + z₀ * (T + d)) = false`. -/
theorem oscWave_eq_false_at_edge {T d δ : ℝ} (hd : 0 ≤ d) (hT : 0 < T) (z₀ : ℤ) :
    oscWave T d δ (δ + (z₀ : ℝ) * (T + d)) = false := by
  have h := oscWave_eq_false_of_low_phase (δ := δ) hd hT (z₀ - 1) (r := T + d) (by linarith) le_rfl
  have heq : δ + ((z₀ - 1 : ℤ) : ℝ) * (T + d) + (T + d) = δ + (z₀ : ℝ) * (T + d) := by
    push_cast; ring
  rwa [heq] at h

/-- Basic specification of the target oscillator module `osc` (`main.tex:1363-1376`): no inputs,
one output `yPort`, feasible outputs are `oscWave T d δ` for `δ ∈ [0, T + d)`. -/
@[expose] def oscBasic {Port : Type u} (T d : ℝ) (yPort : Port) : BasicModule Port where
  inputs := ∅
  outputs := {yPort}
  spec _ := { out |
    ∃ δ ∈ Set.Ico 0 (T + d), out ⟨yPort, Set.mem_singleton yPort⟩ = oscWave T d δ }

/-- Interval-restricted specification of `osc` (by extension). -/
@[expose] def oscModule {Port : Type u} (T d : ℝ) (yPort : Port) : IntervalModule Port :=
  (oscBasic T d yPort).toIntervalModule

@[simp]
theorem oscBasic_inputs {Port : Type u} (T d : ℝ) (yPort : Port) :
    (oscBasic T d yPort).inputs = ∅ :=
  rfl

@[simp]
theorem oscBasic_outputs {Port : Type u} (T d : ℝ) (yPort : Port) :
    (oscBasic T d yPort).outputs = {yPort} :=
  rfl

@[simp]
theorem oscModule_inputs {Port : Type u} (T d : ℝ) (yPort : Port) :
    (oscModule T d yPort).inputs = ∅ :=
  rfl

@[simp]
theorem oscModule_outputs {Port : Type u} (T d : ℝ) (yPort : Port) :
    (oscModule T d yPort).outputs = {yPort} :=
  rfl

/-! ### Section 3 & 5 Example: Resettable Digital Oscillator (Fig. 1, `main.tex:520-576`) -/

/-- Port identifiers for the Figure 1 resettable oscillator (`main.tex:520-568`). -/
inductive ResetOscPort where
  | en
  | chnOut
  | invOut
  | y
  deriving DecidableEq

/-- Submodule identifiers for the Figure 1 resettable oscillator (`main.tex:562-564`). -/
inductive ResetOscSub where
  | chn
  | inv
  | andGate
  deriving DecidableEq

/-- Submodule map of the Figure 1 resettable oscillator with fixed unit delay `d = 1`. -/
@[expose] def resetOscSub : ResetOscSub → IntervalModule ResetOscPort
  | .chn => fixedDelayChannel 1 .y .chnOut
  | .inv => inverter .chnOut .invOut
  | .andGate => andGate .en .invOut .y

/-- The Figure 1 resettable digital oscillator as a well-formed compound module
(`main.tex:520-568`). -/
@[expose] def resetOscCompound : CompoundModule ResetOscPort ResetOscSub where
  inputs := {.en}
  outputs := {.y}
  sub := resetOscSub
  outputs_disjoint := by
    intro s₁ s₂ hne
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    cases s₁ <;> cases s₂ <;> simp_all [resetOscSub]
  inputs_disjoint_outputs := by
    intro s
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    cases s <;> simp_all [resetOscSub]
  outputs_driven := by
    intro p hp
    obtain rfl : p = .y := Set.mem_singleton_iff.mp hp
    exact ⟨.andGate, by simp [resetOscSub]⟩
  inputs_driven := by
    intro s p hp
    cases s with
    | chn =>
      simp only [resetOscSub, fixedDelayChannel_inputs, Set.mem_singleton_iff] at hp
      subst hp
      exact Or.inr ⟨.andGate, by simp [resetOscSub]⟩
    | inv =>
      simp only [resetOscSub, inverter_inputs, Set.mem_singleton_iff] at hp
      subst hp
      exact Or.inr ⟨.chn, by simp [resetOscSub]⟩
    | andGate =>
      simp only [resetOscSub, andGate_inputs, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact Or.inl (Set.mem_singleton _)
      · exact Or.inr ⟨.inv, by simp [resetOscSub]⟩

/-- Unit-period square wave with phase offset `δ`: switches once per unit time, matching the
Figure 2 execution (`main.tex:626-630`). -/
noncomputable def unitSquareWave (δ : ℝ) : Signal :=
  fun t ↦ decide (Int.floor (t - δ) % 2 = 0)

/-- Target basic specification for the resettable unit-period oscillator (`main.tex:571-576`,
`1134-1137`): outputs `0` while `En` is `0`, and on every length-`2` window `[a, a + 2]` during
which `En` remains `1`, matches a unit-period square wave `unitSquareWave δ` (one transition per
unit time). -/
@[expose] def resetOscSpecBasic : BasicModule ResetOscPort where
  inputs := {.en}
  outputs := {.y}
  spec inp := { out |
    (∀ t : ℝ, inp ⟨ResetOscPort.en, Set.mem_singleton _⟩ t = false →
      out ⟨ResetOscPort.y, Set.mem_singleton _⟩ t = false) ∧
    (∀ a : ℝ,
      (∀ t ∈ Set.Icc a (a + 2), inp ⟨ResetOscPort.en, Set.mem_singleton _⟩ t = true) →
      ∃ δ ∈ Set.Ico (0 : ℝ) 2,
        ∀ t ∈ Set.Icc a (a + 2),
          out ⟨ResetOscPort.y, Set.mem_singleton _⟩ t = unitSquareWave δ t) }

/-- Interval-restricted specification of the resettable unit-period oscillator (by extension). -/
@[expose] def resetOscSpec : IntervalModule ResetOscPort :=
  resetOscSpecBasic.toIntervalModule

/-- On a step enable input (`En(t) = 0` for `t < 0`, `En(t) = 1` for `t ≥ 0`, Figure 2), the
Figure 1 oscillator has a unique full-line output on `ℝ`: `Y(t) = 0` for `t < 0` and
`Y(t) = decide (⌊t⌋ % 2 = 0)` for `t ≥ 0` (`main.tex:571-576`, `622-630`). -/
theorem resetOscCompound_unique_of_stepEnable {out : ({ResetOscPort.y} : Set ResetOscPort) → Signal}
    (hout : out ∈ resetOscCompound.toBasicModule.spec
      (fun _ t ↦ decide ((0 : ℝ) ≤ t))) :
    ∀ t : ℝ, out ⟨ResetOscPort.y, Set.mem_singleton _⟩ t =
      if 0 ≤ t then decide (Int.floor t % 2 = 0) else false := by
  obtain ⟨w, hwsub, hwinp, hwout⟩ := CompoundModule.mem_toBasicModule_spec.mp hout
  have hEn : ∀ t : ℝ, w .en t = decide (0 ≤ t) := fun t ↦
    congrFun (hwinp ⟨ResetOscPort.en, Set.mem_singleton _⟩) t
  have hY : ∀ t : ℝ, w .y t = out ⟨ResetOscPort.y, Set.mem_singleton _⟩ t := fun t ↦
    congrFun (hwout ⟨ResetOscPort.y, Set.mem_singleton _⟩) t
  have hChn : ∀ t : ℝ, w .chnOut t = w .y (t - 1) :=
    (BasicModule.mem_toIntervalModule_toBasicModule_spec.mp (hwsub .chn))
  have hInv : ∀ t : ℝ, w .invOut t = !w .chnOut t :=
    (BasicModule.mem_toIntervalModule_toBasicModule_spec.mp (hwsub .inv))
  have hAnd : ∀ t : ℝ, w .y t = (w .en t && w .invOut t) :=
    (BasicModule.mem_toIntervalModule_toBasicModule_spec.mp (hwsub .andGate))
  have hstep : ∀ t : ℝ, w .y t = if 0 ≤ t then !w .y (t - 1) else false := by
    intro t
    rw [hAnd t, hEn t, hInv t, hChn t]
    by_cases ht : 0 ≤ t <;> simp [ht]
  have hneg : ∀ t : ℝ, t < 0 → w .y t = false := by
    intro t ht
    rw [hstep t]
    simp [not_le.mpr ht]
  have hnat : ∀ (n : ℕ) (t : ℝ), (n : ℝ) ≤ t → t < (n : ℝ) + 1 →
      w .y t = decide ((n : ℤ) % 2 = 0) := by
    intro n
    induction n with
    | zero =>
      intro t h0 h1
      rw [hstep t]
      have h0' : 0 ≤ t := by simpa using h0
      have h1' : t - 1 < 0 := by norm_num at h1; linarith
      simp [h0', hneg (t - 1) h1']
    | succ n ih =>
      intro t h0 h1
      have hge : 0 ≤ t := by
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        push_cast at h0
        linarith
      rw [hstep t]
      simp only [hge, ↓reduceIte]
      have hsub1 : (n : ℝ) ≤ t - 1 := by push_cast at h0; linarith
      have hsub2 : t - 1 < (n : ℝ) + 1 := by push_cast at h1; linarith
      rw [ih (t - 1) hsub1 hsub2]
      push_cast
      have hmod : ((n : ℤ) + 1) % 2 = 0 ↔ (n : ℤ) % 2 ≠ 0 := by omega
      by_cases h : (n : ℤ) % 2 = 0
      · simp [h, hmod.not.mpr (not_not.mpr h)]
      · simp [h, hmod.mpr h]
  intro t
  rw [← hY t]
  by_cases ht : 0 ≤ t
  · simp only [ht, ↓reduceIte]
    have hfl_nonneg : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht
    let n : ℕ := Int.toNat (Int.floor t)
    have hn_eq : (n : ℤ) = Int.floor t := Int.toNat_of_nonneg hfl_nonneg
    have h1 : (n : ℝ) ≤ t := by
      have : ((n : ℤ) : ℝ) ≤ t := hn_eq ▸ Int.floor_le t
      exact_mod_cast this
    have h2 : t < (n : ℝ) + 1 := by
      have : t < ((n : ℤ) : ℝ) + 1 := hn_eq ▸ Int.lt_floor_add_one t
      exact_mod_cast this
    rw [hnat n t h1 h2, hn_eq]
  · simp only [ht, ↓reduceIte]
    exact hneg t (not_le.mp ht)

/-- Example (`main.tex:1185-1193`): The Figure 1 resettable oscillator is NOT a self-stabilizing
implementation of `resetOscSpec` (because high-frequency oscillations such as period `2/3` are
sustained indefinitely in the unit-delay feedback loop). -/
theorem resetOscCompound_not_selfStabilizing :
    ¬ resetOscCompound.toIntervalModule.IsSelfStabilizingImpl resetOscSpec := by
  intro hss
  rw [IntervalModule.isSelfStabilizingImpl_iff] at hss
  obtain ⟨T, hstab⟩ := hss
  rw [IntervalModule.isStabilizingImpl_iff] at hstab
  obtain ⟨hT, _, _, hprop⟩ := hstab
  -- High-frequency signal `yFast(t) = decide (⌊3t⌋ % 2 = 0)` satisfies `yFast(t) = !yFast(t - 1)`.
  let yFast : Signal := fun t ↦ decide (Int.floor (3 * t) % 2 = 0)
  have hyFast_shift : ∀ t : ℝ, yFast t = !yFast (t - 1) := by
    intro t
    have hfl : Int.floor (3 * (t - 1)) = Int.floor (3 * t) - 3 := by
      have : 3 * (t - 1) = 3 * t + (-3 : ℤ) := by push_cast; ring
      rw [this, Int.floor_add_intCast]
      ring
    have hmod : (Int.floor (3 * t) - 3) % 2 = 0 ↔ Int.floor (3 * t) % 2 ≠ 0 := by omega
    by_cases h : Int.floor (3 * t) % 2 = 0
    · simp [yFast, hfl, h, hmod.not.mpr (not_not.mpr h)]
    · simp [yFast, hfl, h, hmod.mpr h]
  have hyFast_third : ∀ t : ℝ, yFast (t + 1 / 3) = !yFast t := by
    intro t
    have hfl : Int.floor (3 * (t + 1 / 3)) = Int.floor (3 * t) + 1 := by
      have : 3 * (t + 1 / 3) = 3 * t + (1 : ℤ) := by push_cast; ring
      rw [this, Int.floor_add_intCast]
    have hmod : (Int.floor (3 * t) + 1) % 2 = 0 ↔ Int.floor (3 * t) % 2 ≠ 0 := by omega
    dsimp only [yFast]
    rw [hfl]
    by_cases h : Int.floor (3 * t) % 2 = 0
    · simp [h, hmod.not.mpr (not_not.mpr h)]
    · simp [h, hmod.mpr h]
  let I := TimeInterval.Icc 0 (T + 2)
  let f : ResetOscPort → I → Bool := fun _ _ ↦ true
  let g : ResetOscPort → I → Bool := fun p t ↦
    match p with
    | .en => true
    | .chnOut => yFast (t.1 - 1)
    | .invOut => !yFast (t.1 - 1)
    | .y => yFast t.1
  have hfeas : (fun p : resetOscCompound.toIntervalModule.outputs ↦ g p.1) ∈
      resetOscCompound.toIntervalModule.spec I
        (fun p : resetOscCompound.toIntervalModule.inputs ↦ f p.1) := by
    refine ⟨g, fun s ↦ ?_, ?_, ?_⟩
    · cases s with
      | chn => exact mem_fixedDelayChannel_spec.mpr fun _ _ ↦ rfl
      | inv => exact mem_inverter_spec.mpr fun _ ↦ rfl
      | andGate => exact mem_andGate_spec.mpr fun t ↦ by simpa [g] using hyFast_shift t.1
    · intro ⟨p, hp⟩
      obtain rfl : p = .en := Set.mem_singleton_iff.mp hp
      rfl
    · intro ⟨p, hp⟩
      rfl
  have hmem := hprop 0 (T + 2) (by linarith) f g hfeas
  obtain ⟨inp, out, hspec, hinp, hout⟩ := hmem
  have hwin := hspec.2
  have hen_I : ∀ t ∈ Set.Icc T (T + 2),
      inp ⟨ResetOscPort.en, Set.mem_singleton _⟩ t = true := by
    intro t ht
    have htI : t ∈ TimeInterval.Icc (0 + T) (T + 2) :=
      TimeInterval.mem_Icc.mpr ⟨by linarith [ht.1], ht.2⟩
    exact congrFun (congrFun hinp ⟨ResetOscPort.en, Set.mem_singleton _⟩) ⟨t, htI⟩
  have hy_I : ∀ t ∈ Set.Icc T (T + 2),
      out ⟨ResetOscPort.y, Set.mem_singleton _⟩ t = yFast t := by
    intro t ht
    have htI : t ∈ TimeInterval.Icc (0 + T) (T + 2) :=
      TimeInterval.mem_Icc.mpr ⟨by linarith [ht.1], ht.2⟩
    exact congrFun (congrFun hout ⟨ResetOscPort.y, Set.mem_singleton _⟩) ⟨t, htI⟩
  obtain ⟨δ, _, hδ⟩ := hwin T hen_I
  let z : ℤ := Int.ceil (T - δ)
  have hz_ge : T ≤ δ + (z : ℝ) := by linarith [Int.le_ceil (T - δ)]
  have hz_lt : δ + (z : ℝ) < T + 1 := by linarith [Int.ceil_lt_add_one (T - δ)]
  let u₁ : ℝ := δ + (z : ℝ) + 1 / 6
  let u₂ : ℝ := u₁ + 1 / 3
  have hu₁_in : u₁ ∈ Set.Icc T (T + 2) := ⟨by dsimp [u₁]; linarith, by dsimp [u₁]; linarith⟩
  have hu₂_in : u₂ ∈ Set.Icc T (T + 2) := ⟨by dsimp [u₂, u₁]; linarith, by dsimp [u₂, u₁]; linarith⟩
  have hfl₁ : Int.floor (u₁ - δ) = z := by
    rw [Int.floor_eq_iff]
    exact ⟨by dsimp [u₁]; linarith, by dsimp [u₁]; linarith⟩
  have hfl₂ : Int.floor (u₂ - δ) = z := by
    rw [Int.floor_eq_iff]
    exact ⟨by dsimp [u₂, u₁]; linarith, by dsimp [u₂, u₁]; linarith⟩
  have heq_wave : unitSquareWave δ u₁ = unitSquareWave δ u₂ := by
    simp [unitSquareWave, hfl₁, hfl₂]
  have hy1 : yFast u₁ = unitSquareWave δ u₁ := (hy_I u₁ hu₁_in).symm.trans (hδ u₁ hu₁_in)
  have hy2 : yFast u₂ = unitSquareWave δ u₂ := (hy_I u₂ hu₂_in).symm.trans (hδ u₂ hu₂_in)
  have hsame : yFast u₁ = yFast u₂ := hy1.trans (heq_wave.trans hy2.symm)
  have hdiff : yFast u₂ = !yFast u₁ := hyFast_third u₁
  have hcontra : yFast u₁ = !yFast u₁ := hsame.trans hdiff
  cases h : yFast u₁ <;> rw [h] at hcontra <;> exact Bool.noConfusion hcontra

/-! ### Watchdog-Timed Memory Cell `Mem` (`main.tex:1352-1358`) -/

/-- Basic specification of the watchdog-timed memory cell `Mem` (`main.tex:1352-1356`):
`Y(t) = 1 ↔ ∃ t' ∈ (t - T, t), Y(t') = 0 ∧ X(t') = 1`. -/
@[expose] def watchdogMemBasic {Port : Type u} (T : ℝ) (xPort yPort : Port) :
    BasicModule Port where
  inputs := {xPort}
  outputs := {yPort}
  spec inp := { out |
    ∀ t : ℝ, out ⟨yPort, Set.mem_singleton yPort⟩ t = true ↔
      ∃ t' ∈ Set.Ioo (t - T) t,
        out ⟨yPort, Set.mem_singleton yPort⟩ t' = false ∧
        inp ⟨xPort, Set.mem_singleton xPort⟩ t' = true }

/-- Interval-restricted specification of `Mem` (by extension). -/
@[expose] def watchdogMem {Port : Type u} (T : ℝ) (xPort yPort : Port) : IntervalModule Port :=
  (watchdogMemBasic T xPort yPort).toIntervalModule

@[simp]
theorem watchdogMemBasic_inputs {Port : Type u} (T : ℝ) (xPort yPort : Port) :
    (watchdogMemBasic T xPort yPort).inputs = {xPort} :=
  rfl

@[simp]
theorem watchdogMemBasic_outputs {Port : Type u} (T : ℝ) (xPort yPort : Port) :
    (watchdogMemBasic T xPort yPort).outputs = {yPort} :=
  rfl

@[simp]
theorem watchdogMem_inputs {Port : Type u} (T : ℝ) (xPort yPort : Port) :
    (watchdogMem T xPort yPort).inputs = {xPort} :=
  rfl

@[simp]
theorem watchdogMem_outputs {Port : Type u} (T : ℝ) (xPort yPort : Port) :
    (watchdogMem T xPort yPort).outputs = {yPort} :=
  rfl

/-- Property noted in Example (`main.tex:1357-1358`): for every feasible execution `(X, Y)` of
`Mem` on `ℝ`, the zero set `{t : ℝ | Y t = false}` is closed in `ℝ`. -/
theorem watchdogMem_zeroSet_isClosed {T : ℝ} {X Y : Signal}
    (hmem : ∀ t : ℝ, Y t = true ↔ ∃ t' ∈ Set.Ioo (t - T) t, Y t' = false ∧ X t' = true) :
    IsClosed { t : ℝ | Y t = false } := by
  rw [← isOpen_compl_iff]
  have hcompl : ({ t : ℝ | Y t = false })ᶜ =
      ⋃ t' ∈ { s : ℝ | Y s = false ∧ X s = true }, Set.Ioo t' (t' + T) := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Bool.not_eq_false, Set.mem_iUnion,
      Set.mem_Ioo, exists_prop]
    rw [hmem t]
    constructor
    · rintro ⟨t', ⟨h1, h2⟩, h3⟩
      exact ⟨t', h3, h2, by linarith⟩
    · rintro ⟨t', h3, h1, h2⟩
      exact ⟨t', ⟨by linarith, h1⟩, h3⟩
  rw [hcompl]
  exact isOpen_biUnion fun t' _ ↦ isOpen_Ioo

/-! ### Self-Stabilizing Oscillator Compound Module (Figure 5, `main.tex:1311-1359`) -/

/-- Port identifiers for the Figure 5 self-stabilizing oscillator (`main.tex:1311-1346`). -/
inductive SsOscPort where
  | chnOut
  | x
  | y
  deriving DecidableEq

/-- Submodule identifiers for the Figure 5 self-stabilizing oscillator (`main.tex:1339-1341`). -/
inductive SsOscSub where
  | chn
  | inv
  | mem
  deriving DecidableEq

/-- Submodule map for the Figure 5 self-stabilizing oscillator with watchdog timer `T` and
channel delay `d`. -/
@[expose] def ssOscSub (T d : ℝ) : SsOscSub → IntervalModule SsOscPort
  | .chn => fixedDelayChannel d .y .chnOut
  | .inv => inverter .chnOut .x
  | .mem => watchdogMem T .x .y

/-- The Figure 5 self-stabilizing oscillator compound module (`main.tex:1311-1359`). -/
@[expose] def ssOscCompound (T d : ℝ) : CompoundModule SsOscPort SsOscSub where
  inputs := ∅
  outputs := {.y}
  sub := ssOscSub T d
  outputs_disjoint := by
    intro s₁ s₂ hne
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    cases s₁ <;> cases s₂ <;> simp_all [ssOscSub]
  inputs_disjoint_outputs := by
    intro s
    exact Set.empty_disjoint _
  outputs_driven := by
    intro p hp
    obtain rfl : p = .y := Set.mem_singleton_iff.mp hp
    exact ⟨.mem, by simp [ssOscSub]⟩
  inputs_driven := by
    intro s p hp
    cases s with
    | chn =>
      simp only [ssOscSub, fixedDelayChannel_inputs, Set.mem_singleton_iff] at hp
      subst hp
      exact Or.inr ⟨.mem, by simp [ssOscSub]⟩
    | inv =>
      simp only [ssOscSub, inverter_inputs, Set.mem_singleton_iff] at hp
      subst hp
      exact Or.inr ⟨.chn, by simp [ssOscSub]⟩
    | mem =>
      simp only [ssOscSub, watchdogMem_inputs, Set.mem_singleton_iff] at hp
      subst hp
      exact Or.inr ⟨.inv, by simp [ssOscSub]⟩

/-! ### Lemma 1 Sharp Repair (`T > d ≥ 0`) (`main.tex:1541-1573`) -/

/-- One-period induction step for the Figure 5 oscillator under `0 ≤ d < T`: if `Y₃ t₀ = false`
and `X₃ t₀ = true`, then `Y₃` is `true` on `(t₀, t₀ + T)` and `false` on
`[t₀ + T, t₀ + T + d] ∩ (-∞, t₂]`. -/
private theorem ssOsc_one_period {T d t₁ t₂ t₀ : ℝ} (hTd : d < T)
    (ht₀ : t₁ ≤ t₀) {X₃ Y₃ : Signal}
    (hmem : ∀ t : ℝ, Y₃ t = true ↔ ∃ t' ∈ Set.Ioo (t - T) t, Y₃ t' = false ∧ X₃ t' = true)
    (hfb : ∀ t ∈ Set.Icc (t₁ + d) t₂, X₃ t = !Y₃ (t - d))
    (hY0 : Y₃ t₀ = false) (hX0 : X₃ t₀ = true) :
    (∀ t ∈ Set.Ioo t₀ (t₀ + T), Y₃ t = true) ∧
    (∀ t ∈ Set.Icc (t₀ + T) (t₀ + T + d), t ≤ t₂ → Y₃ t = false) := by
  have hhigh : ∀ t ∈ Set.Ioo t₀ (t₀ + T), Y₃ t = true := by
    intro t ht
    exact (hmem t).mpr ⟨t₀, ⟨by linarith [ht.2], ht.1⟩, hY0, hX0⟩
  refine ⟨hhigh, fun t ht ht2 ↦ ?_⟩
  by_contra hne
  have htrue : Y₃ t = true := Bool.eq_true_of_not_eq_false hne
  obtain ⟨t', ht'I, hYt', hXt'⟩ := (hmem t).mp htrue
  have ht'gt : t₀ < t' := by linarith [ht.1, ht'I.1]
  by_cases hlt : t' < t₀ + T
  · exact Bool.false_ne_true (hYt'.symm.trans (hhigh t' ⟨ht'gt, hlt⟩))
  · have hge : t₀ + T ≤ t' := not_lt.mp hlt
    have ht'fb : t' ∈ Set.Icc (t₁ + d) t₂ := ⟨by linarith, by linarith [ht'I.2]⟩
    have hXval : X₃ t' = !Y₃ (t' - d) := hfb t' ht'fb
    have hshift : t' - d ∈ Set.Ioo t₀ (t₀ + T) := ⟨by linarith, by linarith [ht.2, ht'I.2]⟩
    have hYshift : Y₃ (t' - d) = true := hhigh (t' - d) hshift
    rw [hYshift] at hXval
    exact Bool.false_ne_true (hXval.symm.trans hXt')

/-- **Lemma 1 (sharp repair, `main.tex:1541-1573`)**: Whenever `0 ≤ d` and `d < T`, the Figure 5
compound oscillator `ssOscCompound T d` is a `(T + 2 * d)`-stabilizing implementation of
`oscModule T d .y`. (The literal paper hypothesis `T ≥ d` fails at `T = d > 0`; see
`ssOsc_not_selfStabilizing_of_le` below.) -/
theorem ssOsc_isStabilizingImpl_of_lt {T d : ℝ} (hd : 0 ≤ d) (hTd : d < T) :
    (ssOscCompound T d).toIntervalModule.IsStabilizingImpl (oscModule T d .y) (T + 2 * d) := by
  have hTpos : 0 < T := by linarith
  have hPpos : 0 < T + d := by linarith
  rw [IntervalModule.isStabilizingImpl_iff]
  refine ⟨by linarith, rfl, rfl, fun t₁ t₂ hle f g hfg ↦ ?_⟩
  obtain ⟨w, hwsub, _, hwout⟩ := hfg
  have hchn := mem_fixedDelayChannel_spec.mp (hwsub .chn)
  have hinv := mem_inverter_spec.mp (hwsub .inv)
  obtain ⟨inpM, outM, hmemM, hinpM, houtM⟩ := hwsub .mem
  let X₃ : Signal := inpM ⟨SsOscPort.x, Set.mem_singleton _⟩
  let Y₃ : Signal := outM ⟨SsOscPort.y, Set.mem_singleton _⟩
  have hmem_all : ∀ t : ℝ, Y₃ t = true ↔
      ∃ t' ∈ Set.Ioo (t - T) t, Y₃ t' = false ∧ X₃ t' = true := hmemM
  have hclosed : IsClosed { t : ℝ | Y₃ t = false } := watchdogMem_zeroSet_isClosed hmem_all
  have hX_ag : ∀ (t : ℝ) (ht : t ∈ TimeInterval.Icc t₁ t₂), X₃ t = w .x ⟨t, ht⟩ := fun t ht ↦
    congrFun (congrFun hinpM ⟨SsOscPort.x, Set.mem_singleton _⟩) ⟨t, ht⟩
  have hY_ag : ∀ (t : ℝ) (ht : t ∈ TimeInterval.Icc t₁ t₂), Y₃ t = w .y ⟨t, ht⟩ := fun t ht ↦
    congrFun (congrFun houtM ⟨SsOscPort.y, Set.mem_singleton _⟩) ⟨t, ht⟩
  have hfb : ∀ t ∈ Set.Icc (t₁ + d) t₂, X₃ t = !Y₃ (t - d) := by
    intro t ht
    have htI : t ∈ TimeInterval.Icc t₁ t₂ := TimeInterval.mem_Icc.mpr ⟨by linarith [ht.1], ht.2⟩
    have htdI : t - d ∈ TimeInterval.Icc t₁ t₂ :=
      TimeInterval.mem_Icc.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hX_ag t htI, hinv ⟨t, htI⟩, hchn ⟨t, htI⟩ htdI, ← hY_ag (t - d) htdI]
  -- Step 1: There exists `tStar ∈ [t₁, t₁ + T]` with `Y₃ tStar = false`.
  have hstep1 : ∃ tStar ∈ Set.Icc t₁ (t₁ + T), Y₃ tStar = false := by
    by_contra hall
    push Not at hall
    have hT_true : Y₃ (t₁ + T) = true :=
      Bool.eq_true_of_not_eq_false (hall (t₁ + T) ⟨by linarith, le_rfl⟩)
    obtain ⟨t', ht'I, hYt', _⟩ := (hmem_all (t₁ + T)).mp hT_true
    exact hall t' ⟨by linarith [ht'I.1], le_of_lt ht'I.2⟩ hYt'
  obtain ⟨tStar, htStarI, hYtStar⟩ := hstep1
  -- Step 2: Maximal `t₀ ∈ [tStar, tStar + d]` with `Y₃ = false` on `[tStar, t₀]`.
  let S : Set ℝ := { s ∈ Set.Icc tStar (tStar + d) | ∀ t ∈ Set.Icc tStar s, Y₃ t = false }
  have htStar_mem : tStar ∈ S := ⟨⟨le_rfl, by linarith⟩, fun t ht ↦ by
    have : t = tStar := le_antisymm ht.2 ht.1
    rw [this, hYtStar]⟩
  have hSne : S.Nonempty := ⟨tStar, htStar_mem⟩
  have hSbdd : BddAbove S := ⟨tStar + d, fun s hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_ge : tStar ≤ t₀ := le_csSup hSbdd htStar_mem
  have ht₀_le : t₀ ≤ tStar + d := csSup_le hSne fun s hs ↦ hs.1.2
  have ht₀_zero_lt : ∀ t ∈ Set.Ico tStar t₀, Y₃ t = false := by
    intro t ht
    obtain ⟨s, hsS, hts⟩ := (lt_csSup_iff hSbdd hSne).mp ht.2
    exact hsS.2 t ⟨ht.1, le_of_lt hts⟩
  have hYt₀ : Y₃ t₀ = false := by
    rcases eq_or_lt_of_le ht₀_ge with heq | hlt
    · rw [← heq, hYtStar]
    · have hmem_cl : t₀ ∈ closure (Set.Ico tStar t₀) := by
        rw [closure_Ico (ne_of_lt hlt)]
        exact ⟨le_of_lt hlt, le_rfl⟩
      have hsub : closure (Set.Ico tStar t₀) ⊆ { t : ℝ | Y₃ t = false } :=
        hclosed.closure_subset_iff.mpr ht₀_zero_lt
      exact hsub hmem_cl
  have ht₀_zero : ∀ t ∈ Set.Icc tStar t₀, Y₃ t = false := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact hYt₀
    · exact ht₀_zero_lt t ⟨ht.1, hlt⟩
  -- Step 3: No trigger in `(t₀ - T, t₀)`.
  have hstep3 : ∀ t' ∈ Set.Ioo (t₀ - T) t₀, ¬ (Y₃ t' = false ∧ X₃ t' = true) := by
    intro t' ht' htrig
    exact Bool.false_ne_true (hYt₀.symm.trans ((hmem_all t₀).mpr ⟨t', ht', htrig⟩))
  -- Step 4: `X₃ t₀ = true`.
  have hXt₀ : X₃ t₀ = true := by
    rcases eq_or_lt_of_le ht₀_le with heq | hlt
    · have ht₀_fb : t₀ ∈ Set.Icc (t₁ + d) t₂ := ⟨by linarith [htStarI.1], by linarith [htStarI.2]⟩
      rw [hfb t₀ ht₀_fb]
      have : t₀ - d = tStar := by linarith
      rw [this, hYtStar]
      rfl
    · let ε : ℝ := min T (tStar + d - t₀) / 2
      have hεpos : 0 < ε := by
        have : 0 < min T (tStar + d - t₀) := lt_min hTpos (by linarith)
        dsimp [ε]; linarith
      have hε_notS : t₀ + ε ∉ S := fun hmemS ↦ by linarith [le_csSup hSbdd hmemS]
      have hε_in : t₀ + ε ∈ Set.Icc tStar (tStar + d) :=
        ⟨by linarith, by dsimp [ε]; linarith [min_le_right T (tStar + d - t₀)]⟩
      have hex_u1 : ∃ u₁ ∈ Set.Icc tStar (t₀ + ε), Y₃ u₁ = true := by
        by_contra hno
        push Not at hno
        exact hε_notS ⟨hε_in, fun t ht ↦ Bool.eq_false_iff.mpr (hno t ht)⟩
      obtain ⟨u₁, hu₁I, hYu₁⟩ := hex_u1
      have hu₁_gt : t₀ < u₁ := by
        by_contra hle'
        exact Bool.false_ne_true ((ht₀_zero u₁ ⟨hu₁I.1, not_lt.mp hle'⟩).symm.trans hYu₁)
      have hu₁_ltT : u₁ < t₀ + T := by
        have h1 : u₁ ≤ t₀ + ε := hu₁I.2
        dsimp [ε] at h1
        linarith [min_le_left T (tStar + d - t₀)]
      obtain ⟨t', ht'I, hYt', hXt'⟩ := (hmem_all u₁).mp hYu₁
      have ht'_ge : t₀ ≤ t' := by
        by_contra hlt'
        exact hstep3 t' ⟨by linarith [ht'I.1], not_le.mp hlt'⟩ ⟨hYt', hXt'⟩
      rcases eq_or_lt_of_le ht'_ge with rfl | ht'_gt
      · exact hXt'
      · exfalso
        have ht'_notS : t' ∉ S := fun hmemS ↦ by linarith [le_csSup hSbdd hmemS]
        have ht'_in : t' ∈ Set.Icc tStar (tStar + d) := by
          have h1 : u₁ ≤ t₀ + ε := hu₁I.2
          dsimp [ε] at h1
          exact ⟨by linarith, by linarith [ht'I.2, min_le_right T (tStar + d - t₀)]⟩
        have hex_u2 : ∃ u₂ ∈ Set.Icc tStar t', Y₃ u₂ = true := by
          by_contra hno
          push Not at hno
          exact ht'_notS ⟨ht'_in, fun t ht ↦ Bool.eq_false_iff.mpr (hno t ht)⟩
        obtain ⟨u₂, hu₂I, hYu₂⟩ := hex_u2
        have hu₂_gt : t₀ < u₂ := by
          by_contra hle'
          exact Bool.false_ne_true ((ht₀_zero u₂ ⟨hu₂I.1, not_lt.mp hle'⟩).symm.trans hYu₂)
        have hu₂_lt : u₂ < t' := lt_of_le_of_ne hu₂I.2 fun heq ↦
          Bool.false_ne_true ((heq ▸ hYt').symm.trans hYu₂)
        obtain ⟨t'', ht''I, hYt'', hXt''⟩ := (hmem_all u₂).mp hYu₂
        have ht''_ge : t₀ ≤ t'' := by
          by_contra hlt''
          exact hstep3 t'' ⟨by linarith [ht''I.1], not_le.mp hlt''⟩ ⟨hYt'', hXt''⟩
        have ht''_in : t'' ∈ Set.Ioo (t' - T) t' :=
          ⟨by linarith [ht'I.2], by linarith [ht''I.2]⟩
        exact Bool.false_ne_true (hYt'.symm.trans ((hmem_all t').mpr ⟨t'', ht''_in, hYt'', hXt''⟩))
  -- Steps 5-7 & Induction over periods `tₙ = t₀ + n * (T + d)`.
  have hind : ∀ n : ℕ, t₀ + (n : ℝ) * (T + d) ≤ t₂ →
      (Y₃ (t₀ + (n : ℝ) * (T + d)) = false ∧ X₃ (t₀ + (n : ℝ) * (T + d)) = true) ∧
      (∀ t ∈ Set.Ioo (t₀ + (n : ℝ) * (T + d)) (t₀ + (n : ℝ) * (T + d) + T), Y₃ t = true) ∧
      (∀ t ∈ Set.Icc (t₀ + (n : ℝ) * (T + d) + T) (t₀ + (n : ℝ) * (T + d) + T + d),
        t ≤ t₂ → Y₃ t = false) := by
    intro n
    induction n with
    | zero =>
      intro _
      have h1 := ssOsc_one_period hTd (by linarith [htStarI.1]) hmem_all hfb hYt₀ hXt₀
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact ⟨⟨hYt₀, hXt₀⟩, h1.1, h1.2⟩
    | succ n ih =>
      intro hlen
      have hlen_prev : t₀ + (n : ℝ) * (T + d) ≤ t₂ := by
        push_cast at hlen
        linarith
      obtain ⟨_, _, hlow_prev⟩ := ih hlen_prev
      have htn_eq : t₀ + ((n + 1 : ℕ) : ℝ) * (T + d) = t₀ + (n : ℝ) * (T + d) + T + d := by
        push_cast; ring
      have hY_edge : Y₃ (t₀ + (n : ℝ) * (T + d) + T) = false :=
        hlow_prev (t₀ + (n : ℝ) * (T + d) + T) ⟨le_rfl, by linarith⟩ (by linarith [htn_eq])
      have hY_next : Y₃ (t₀ + ((n + 1 : ℕ) : ℝ) * (T + d)) = false := by
        rw [htn_eq]
        exact hlow_prev (t₀ + (n : ℝ) * (T + d) + T + d) ⟨by linarith, le_rfl⟩ (htn_eq ▸ hlen)
      have hX_next : X₃ (t₀ + ((n + 1 : ℕ) : ℝ) * (T + d)) = true := by
        have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hmem_fb : t₀ + ((n + 1 : ℕ) : ℝ) * (T + d) ∈ Set.Icc (t₁ + d) t₂ :=
          ⟨by nlinarith [htStarI.1, htn_eq], hlen⟩
        rw [hfb _ hmem_fb]
        have hsub : t₀ + ((n + 1 : ℕ) : ℝ) * (T + d) - d = t₀ + (n : ℝ) * (T + d) + T := by
          linarith [htn_eq]
        rw [hsub, hY_edge]
        rfl
      have hge_t1 : t₁ ≤ t₀ + ((n + 1 : ℕ) : ℝ) * (T + d) := by
        have hn_nonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith [htStarI.1]
      have hper := ssOsc_one_period hTd hge_t1 hmem_all hfb hY_next hX_next
      exact ⟨⟨hY_next, hX_next⟩, hper.1, hper.2⟩
  -- Match `oscWave T d δ` on `[t₁ + (T + 2 * d), t₂]`.
  let z₀ : ℤ := Int.floor (t₀ / (T + d))
  let δ : ℝ := t₀ - (z₀ : ℝ) * (T + d)
  have hδ_mem : δ ∈ Set.Ico 0 (T + d) := by
    refine ⟨?_, ?_⟩
    · have h1 : (z₀ : ℝ) ≤ t₀ / (T + d) := Int.floor_le _
      have h2 : (z₀ : ℝ) * (T + d) ≤ t₀ := (le_div_iff₀ hPpos).mp h1
      dsimp [δ]; linarith
    · have h1 : t₀ / (T + d) < (z₀ : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 : t₀ < ((z₀ : ℝ) + 1) * (T + d) := (div_lt_iff₀ hPpos).mp h1
      dsimp [δ]; linarith
  refine ⟨fun p ↦ p.2.elim, fun _ ↦ oscWave T d δ, ⟨δ, hδ_mem, rfl⟩,
    funext fun p ↦ p.2.elim, ?_⟩
  funext ⟨p, hp⟩ ⟨t, ht⟩
  obtain rfl : p = .y := Set.mem_singleton_iff.mp hp
  have ht' := TimeInterval.mem_Icc.mp ht
  have htI : t ∈ TimeInterval.Icc t₁ t₂ :=
    TimeInterval.mem_Icc.mpr ⟨by linarith [ht'.1], ht'.2⟩
  have ht_ge_t₀ : t₀ ≤ t := by linarith [ht'.1, htStarI.2]
  have hq_nonneg : 0 ≤ (t - t₀) / (T + d) := div_nonneg (by linarith) (le_of_lt hPpos)
  let k : ℕ := Int.toNat (Int.floor ((t - t₀) / (T + d)))
  have hk_eq : (k : ℤ) = Int.floor ((t - t₀) / (T + d)) :=
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr hq_nonneg)
  have htk_le : t₀ + (k : ℝ) * (T + d) ≤ t := by
    have h1 : (k : ℝ) ≤ (t - t₀) / (T + d) := by
      have := Int.floor_le ((t - t₀) / (T + d))
      rw [← hk_eq] at this
      exact_mod_cast this
    have h2 : (k : ℝ) * (T + d) ≤ t - t₀ := (le_div_iff₀ hPpos).mp h1
    linarith
  have ht_lt : t < t₀ + (k : ℝ) * (T + d) + (T + d) := by
    have h1 : (t - t₀) / (T + d) < (k : ℝ) + 1 := by
      have := Int.lt_floor_add_one ((t - t₀) / (T + d))
      rw [← hk_eq] at this
      exact_mod_cast this
    have h2 : t - t₀ < ((k : ℝ) + 1) * (T + d) := (div_lt_iff₀ hPpos).mp h1
    linarith
  obtain ⟨⟨hYk, _⟩, hhigh_k, hlow_k⟩ := hind k (by linarith [ht'.2])
  have ht_eq_g : Y₃ t = g .y ⟨t, htI⟩ :=
    (hY_ag t htI).trans (congrFun (hwout ⟨SsOscPort.y, Set.mem_singleton _⟩) ⟨t, htI⟩)
  change oscWave T d δ t = g .y ⟨t, htI⟩
  rw [← ht_eq_g]
  have hshift_eq : t₀ + (k : ℝ) * (T + d) = δ + ((z₀ + (k : ℤ) : ℤ) : ℝ) * (T + d) := by
    dsimp [δ]; push_cast; ring
  rcases eq_or_lt_of_le htk_le with heq | hgt
  · rw [← heq, hYk, hshift_eq]
    exact oscWave_eq_false_at_edge hd hTpos (z₀ + k)
  · by_cases hltT : t < t₀ + (k : ℝ) * (T + d) + T
    · rw [hhigh_k t ⟨hgt, hltT⟩, oscWave_eq_true_iff]
      refine ⟨z₀ + k, t - (t₀ + (k : ℝ) * (T + d)), ⟨by linarith, by linarith⟩, ?_⟩
      linarith [hshift_eq]
    · have hgeT : t₀ + (k : ℝ) * (T + d) + T ≤ t := not_lt.mp hltT
      rw [hlow_k t ⟨hgeT, by linarith⟩ ht'.2]
      have hrepr : t = δ + ((z₀ + (k : ℤ) : ℤ) : ℝ) * (T + d) +
          (t - (t₀ + (k : ℝ) * (T + d))) := by linarith [hshift_eq]
      rw [hrepr]
      exact oscWave_eq_false_of_low_phase hd hTpos (z₀ + k) (by linarith) (by linarith)

/-! ### Lemma 1 Disproof at Boundary `T = d` and Converse for `d ≥ T > 0` (`main.tex:1541-1575`) -/

/-- Helper: every `oscWave T d δ` (`0 < T`, `0 < d`) vanishes on an entire closed subinterval
`[a, a + d]` contained inside `[S, S + 2 * (T + d)]`. -/
private theorem oscWave_exists_zero_interval {T d δ S : ℝ} (hT : 0 < T) (hd : 0 ≤ d) :
    ∃ a : ℝ, Set.Icc a (a + d) ⊆ Set.Icc S (S + 2 * (T + d)) ∧
      ∀ t ∈ Set.Icc a (a + d), oscWave T d δ t = false := by
  have hPpos : 0 < T + d := by linarith
  let z : ℤ := Int.ceil ((S - δ) / (T + d))
  have hz_ge : S ≤ δ + (z : ℝ) * (T + d) := by
    have h1 : (S - δ) / (T + d) ≤ (z : ℝ) := Int.le_ceil _
    have h2 : S - δ ≤ (z : ℝ) * (T + d) := (div_le_iff₀ hPpos).mp h1
    linarith
  have hz_lt : δ + (z : ℝ) * (T + d) < S + (T + d) := by
    have h1 : (z : ℝ) < (S - δ) / (T + d) + 1 := Int.ceil_lt_add_one _
    have h2 : ((z : ℝ) - 1) * (T + d) < S - δ := by
      have : (z : ℝ) - 1 < (S - δ) / (T + d) := by linarith
      exact (lt_div_iff₀ hPpos).mp this
    linarith
  refine ⟨δ + (z : ℝ) * (T + d) + T, ?_, ?_⟩
  · intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t ht
    have hrepr : t = δ + (z : ℝ) * (T + d) + (t - (δ + (z : ℝ) * (T + d))) := by ring
    rw [hrepr]
    exact oscWave_eq_false_of_low_phase hd hT z (by linarith [ht.1]) (by linarith [ht.2])

/-- **Case-1 Disproof and Converse of Lemma 1** (`main.tex:1541-1544`, `1574-1575`):
For ALL `0 < T` and `T ≤ d` (in particular at the boundary `T = d > 0` where the paper states
`T ≥ d`, as well as the paper's remark `d > T`), `ssOscCompound T d` is NOT a self-stabilizing
implementation of `oscModule T d .y`. -/
theorem ssOsc_not_selfStabilizing_of_le {T d : ℝ} (hT : 0 < T) (hTd : T ≤ d) :
    ¬ (ssOscCompound T d).toIntervalModule.IsSelfStabilizingImpl (oscModule T d .y) := by
  classical
  have hd : 0 < d := lt_of_lt_of_le hT hTd
  have hPpos : 0 < T + d := by linarith
  -- Construct a complete full-line execution `Y` of `ssOscCompound T d` whose zero set contains
  -- no closed interval of length `d`.
  have hex_exec : ∃ Y : Signal,
      (fun _ ↦ Y) ∈ (ssOscCompound T d).toBasicModule.spec (fun _ _ ↦ false) ∧
      ∀ a : ℝ, ∃ u ∈ Set.Icc a (a + d), Y u = true := by
    by_cases hmult : ∃ m : ℕ, 1 ≤ m ∧ d = (m : ℝ) * T
    · -- Case 1: `d = m * T` (covers the boundary `T = d` with `m = 1`).
      obtain ⟨m, _, hdm⟩ := hmult
      let Y : Signal := fun t ↦ decide (∀ z : ℤ, t ≠ (z : ℝ) * T)
      have hY_eq_false : ∀ t : ℝ, Y t = false ↔ ∃ z : ℤ, t = (z : ℝ) * T := by
        intro t; simp [Y]
      have hY_eq_true : ∀ t : ℝ, Y t = true ↔ ∀ z : ℤ, t ≠ (z : ℝ) * T := by
        intro t; simp [Y]
      have hY_shift : ∀ t : ℝ, Y (t - d) = Y t := by
        intro t
        rw [hdm]
        cases hYt : Y t with
        | false =>
          rw [hY_eq_false] at hYt ⊢
          obtain ⟨z, hz⟩ := hYt
          exact ⟨z - (m : ℤ), by push_cast; linarith⟩
        | true =>
          rw [hY_eq_true] at hYt ⊢
          intro z hz
          exact hYt (z + (m : ℤ)) (by push_cast; linarith)
      refine ⟨Y, ?_, ?_⟩
      · apply CompoundModule.mem_toBasicModule_spec.mpr
        let w : SsOscPort → Signal := fun p ↦
          match p with
          | .chnOut => fun t ↦ Y (t - d)
          | .x => fun t ↦ !Y (t - d)
          | .y => Y
        refine ⟨w, fun s ↦ ?_, fun p ↦ p.2.elim, fun ⟨p, hp⟩ ↦ by
          obtain rfl : p = .y := Set.mem_singleton_iff.mp hp; rfl⟩
        cases s with
        | chn => exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr (fun _ ↦ rfl)
        | inv => exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr (fun _ ↦ rfl)
        | mem =>
          apply BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr
          intro t
          change Y t = true ↔ ∃ t' ∈ Set.Ioo (t - T) t, Y t' = false ∧ !Y (t' - d) = true
          constructor
          · intro hYt
            rw [hY_eq_true] at hYt
            let z : ℤ := Int.floor (t / T)
            have hz_le : (z : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le _)
            have hz_lt : (z : ℝ) * T < t := lt_of_le_of_ne hz_le (hYt z).symm
            have ht_lt : t < ((z : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)
            refine ⟨(z : ℝ) * T, ⟨by linarith, hz_lt⟩, ?_, ?_⟩
            · exact (hY_eq_false _).mpr ⟨z, rfl⟩
            · rw [hY_shift, (hY_eq_false _).mpr ⟨z, rfl⟩]; rfl
          · rintro ⟨t', ht'I, hYt', _⟩
            obtain ⟨z, rfl⟩ := (hY_eq_false t').mp hYt'
            rw [hY_eq_true]
            intro z' hz'
            have hlt1 : (z : ℝ) * T < (z' : ℝ) * T := hz' ▸ ht'I.2
            have hlt2 : (z' : ℝ) * T < ((z : ℝ) + 1) * T := by linarith [hz' ▸ ht'I.1]
            have h1 : z < z' := by
              have : (z : ℝ) < (z' : ℝ) := by nlinarith
              exact_mod_cast this
            have h2 : z' < z + 1 := by
              have : (z' : ℝ) < ((z + 1 : ℤ) : ℝ) := by push_cast; nlinarith
              exact_mod_cast this
            omega
      · intro a
        by_cases h1 : Y (a + T / 3) = true
        · exact ⟨a + T / 3, ⟨by linarith, by linarith⟩, h1⟩
        · have h1f : Y (a + T / 3) = false := Bool.eq_false_iff.mpr h1
          obtain ⟨z₁, hz₁⟩ := (hY_eq_false _).mp h1f
          refine ⟨a + 2 * T / 3, ⟨by linarith, by linarith⟩, (hY_eq_true _).mpr fun z₂ hz₂ ↦ ?_⟩
          have hdiff : ((z₂ - z₁ : ℤ) : ℝ) * T = T / 3 := by push_cast; linarith
          have hgt0 : (0 : ℝ) < ((z₂ - z₁ : ℤ) : ℝ) := by nlinarith
          have hlt1 : ((z₂ - z₁ : ℤ) : ℝ) < 1 := by nlinarith
          have h1' : 0 < z₂ - z₁ := by exact_mod_cast hgt0
          have h2' : z₂ - z₁ < 1 := by exact_mod_cast hlt1
          omega
    · -- Case 2: `T < d` and `d` is not a positive integer multiple of `T`.
      have hTd_lt : T < d := lt_of_le_of_ne hTd fun heq ↦ hmult ⟨1, le_rfl, by simp [heq]⟩
      let q : ℝ := (T + d) / (2 * T)
      have hq_gt1 : 1 < q := by
        dsimp [q]
        rw [one_lt_div (by linarith)]
        linarith
      let k : ℕ := Int.toNat (Int.floor q) + 1
      have hk_ge2 : 2 ≤ k := by
        have h1 : (1 : ℤ) ≤ Int.floor q := Int.le_floor.mpr (by exact_mod_cast le_of_lt hq_gt1)
        have : 1 ≤ Int.toNat (Int.floor q) := by omega
        omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk_gt_q : q < (k : ℝ) := by
        have hfl_nonneg : 0 ≤ Int.floor q := Int.floor_nonneg.mpr (by linarith)
        have hcast : (k : ℝ) = (Int.floor q : ℝ) + 1 := by
          dsimp [k]
          push_cast
          have hto : ((Int.toNat (Int.floor q) : ℤ) : ℝ) = (Int.floor q : ℝ) := by
            rw [Int.toNat_of_nonneg hfl_nonneg]
          exact_mod_cast congrArg (· + (1 : ℝ)) hto
        rw [hcast]
        exact Int.lt_floor_add_one q
      have hk_le_q1 : (k : ℝ) ≤ q + 1 := by
        have hfl_nonneg : 0 ≤ Int.floor q := Int.floor_nonneg.mpr (by linarith)
        have hcast : (k : ℝ) = (Int.floor q : ℝ) + 1 := by
          dsimp [k]
          push_cast
          have hto : ((Int.toNat (Int.floor q) : ℤ) : ℝ) = (Int.floor q : ℝ) := by
            rw [Int.toNat_of_nonneg hfl_nonneg]
          exact_mod_cast congrArg (· + (1 : ℝ)) hto
        rw [hcast]
        linarith [Int.floor_le q]
      let P : ℝ := (T + d) / (k : ℝ)
      have hP_pos' : 0 < P := div_pos hPpos hk_pos
      have hkP : (k : ℝ) * P = T + d := mul_div_cancel₀ (T + d) (ne_of_gt hk_pos)
      have hP_lt_2T : P < 2 * T := by
        dsimp [P]
        rw [div_lt_iff₀ hk_pos]
        have : (T + d) / (2 * T) * (2 * T) < (k : ℝ) * (2 * T) :=
          mul_lt_mul_of_pos_right hk_gt_q (by linarith)
        have hcancel : (T + d) / (2 * T) * (2 * T) = T + d :=
          div_mul_cancel₀ (T + d) (by linarith)
        linarith
      have hT_lt_P : T < P := by
        dsimp [P]
        rw [lt_div_iff₀ hk_pos]
        have h1 : (k : ℝ) * T ≤ (q + 1) * T := mul_le_mul_of_nonneg_right hk_le_q1 (le_of_lt hT)
        have h2 : (q + 1) * T = (T + d) / 2 + T := by
          dsimp [q]; field_simp
        linarith
      have hP_lt_d : P < d := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
        nlinarith [hkP]
      -- Periodic wave with period `P` and high-phase width `T`.
      let Y : Signal := fun t ↦
        decide (∃ z : ℤ, t ∈ Set.Ioo ((z : ℝ) * P) ((z : ℝ) * P + T))
      have hY_true : ∀ t : ℝ,
          Y t = true ↔ ∃ z : ℤ, t ∈ Set.Ioo ((z : ℝ) * P) ((z : ℝ) * P + T) := by
        intro t; simp [Y]
      have hY_false : ∀ t : ℝ, Y t = false ↔
          ∀ z : ℤ, t ∉ Set.Ioo ((z : ℝ) * P) ((z : ℝ) * P + T) := by
        intro t; simp [Y]
      have hY_per : ∀ (t : ℝ) (m : ℤ), Y (t + (m : ℝ) * P) = Y t := by
        intro t m
        cases hYt : Y t with
        | true =>
          rw [hY_true] at hYt ⊢
          obtain ⟨z, hz1, hz2⟩ := hYt
          exact ⟨z + m, by push_cast; linarith, by push_cast; linarith⟩
        | false =>
          rw [hY_false] at hYt ⊢
          intro z hz
          exact hYt (z - m) ⟨by push_cast; linarith [hz.1], by push_cast; linarith [hz.2]⟩
      have htrig_iff : ∀ t' : ℝ,
          (Y t' = false ∧ !Y (t' - d) = true) ↔ ∃ z : ℤ, t' = (z : ℝ) * P := by
        intro t'
        have hshift : Y (t' - d) = Y (t' + T) := by
          have heq : t' - d = (t' + T) + ((-(k : ℤ) : ℤ) : ℝ) * P := by
            push_cast; linarith [hkP]
          rw [heq]
          exact hY_per (t' + T) (-(k : ℤ))
        have hnot : (!Y (t' - d) = true) ↔ Y (t' + T) = false := by
          rw [hshift]
          cases Y (t' + T) <;> decide
        rw [hnot]
        constructor
        · rintro ⟨h1, h2⟩
          rw [hY_false] at h1 h2
          let z : ℤ := Int.floor (t' / P)
          have hz_le : (z : ℝ) * P ≤ t' := (le_div_iff₀ hP_pos').mp (Int.floor_le _)
          have hz_lt : t' < ((z : ℝ) + 1) * P := (div_lt_iff₀ hP_pos').mp (Int.lt_floor_add_one _)
          rcases eq_or_lt_of_le hz_le with heq | hgt
          · exact ⟨z, heq.symm⟩
          · exfalso
            by_cases hltT : t' < (z : ℝ) * P + T
            · exact h1 z ⟨hgt, hltT⟩
            · have hgeT : (z : ℝ) * P + T ≤ t' := not_lt.mp hltT
              have hlt_top : t' + T < ((z + 1 : ℤ) : ℝ) * P + T := by push_cast; linarith
              have hgt_bot : ((z + 1 : ℤ) : ℝ) * P < t' + T := by push_cast; linarith
              exact h2 (z + 1) ⟨hgt_bot, hlt_top⟩
        · rintro ⟨z, rfl⟩
          refine ⟨(hY_false _).mpr fun z' hz' ↦ ?_, (hY_false _).mpr fun z' hz' ↦ ?_⟩
          · have h1 : (z' : ℝ) < (z : ℝ) := by nlinarith [hz'.1]
            have h2 : (z : ℝ) < (z' : ℝ) + 1 := by nlinarith [hz'.2]
            have hz1 : z' < z := by exact_mod_cast h1
            have hz2 : z < z' + 1 := by exact_mod_cast h2
            omega
          · have h1 : (z' : ℝ) * P < (z : ℝ) * P + T := hz'.1
            have h2 : (z : ℝ) * P + T < (z' : ℝ) * P + T := hz'.2
            have hz1 : z < z' := by
              have : (z : ℝ) < (z' : ℝ) := by nlinarith
              exact_mod_cast this
            have hz2 : z' < z + 1 := by
              have : (z' : ℝ) < ((z + 1 : ℤ) : ℝ) := by push_cast; nlinarith
              exact_mod_cast this
            omega
      refine ⟨Y, ?_, ?_⟩
      · apply CompoundModule.mem_toBasicModule_spec.mpr
        let w : SsOscPort → Signal := fun p ↦
          match p with
          | .chnOut => fun t ↦ Y (t - d)
          | .x => fun t ↦ !Y (t - d)
          | .y => Y
        refine ⟨w, fun s ↦ ?_, fun p ↦ p.2.elim, fun ⟨p, hp⟩ ↦ by
          obtain rfl : p = .y := Set.mem_singleton_iff.mp hp; rfl⟩
        cases s with
        | chn => exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr (fun _ ↦ rfl)
        | inv => exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr (fun _ ↦ rfl)
        | mem =>
          apply BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr
          intro t
          change Y t = true ↔ ∃ t' ∈ Set.Ioo (t - T) t, Y t' = false ∧ !Y (t' - d) = true
          rw [hY_true]
          constructor
          · rintro ⟨z, hz1, hz2⟩
            exact ⟨(z : ℝ) * P, ⟨by linarith, hz1⟩, (htrig_iff _).mpr ⟨z, rfl⟩⟩
          · rintro ⟨t', ht'I, htr⟩
            obtain ⟨z, rfl⟩ := (htrig_iff t').mp htr
            exact ⟨z, ht'I.2, by linarith [ht'I.1]⟩
      · intro a
        let z : ℤ := Int.floor (a / P) + 1
        have hz_gt : a < (z : ℝ) * P := by
          have : a / P < (z : ℝ) := by
            dsimp [z]; push_cast; exact Int.lt_floor_add_one _
          exact (div_lt_iff₀ hP_pos').mp this
        have hz_le : (z : ℝ) * P ≤ a + P := by
          have : (Int.floor (a / P) : ℝ) * P ≤ a := (le_div_iff₀ hP_pos').mp (Int.floor_le _)
          dsimp [z]; push_cast; linarith
        let ε : ℝ := min (T / 2) ((d - P) / 2)
        have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
        refine ⟨(z : ℝ) * P + ε, ⟨by linarith, by linarith [min_le_right (T / 2) ((d - P) / 2)]⟩,
          (hY_true _).mpr ⟨z, by linarith, by linarith [min_le_left (T / 2) ((d - P) / 2)]⟩⟩
  -- Derive a contradiction from `IsSelfStabilizingImpl` using the full-line execution `Y`.
  intro hss
  rw [IntervalModule.isSelfStabilizingImpl_iff] at hss
  obtain ⟨S, hstab⟩ := hss
  rw [IntervalModule.isStabilizingImpl_iff] at hstab
  obtain ⟨hS, _, _, hprop⟩ := hstab
  obtain ⟨Y, hYexec, hYhit⟩ := hex_exec
  have hsc : (ssOscCompound T d).toIntervalModule.IsSubsetClosed :=
    (ssOscCompound T d).toIntervalModule_isSubsetClosed fun s ↦ by
      cases s <;> exact BasicModule.toIntervalModule_isSubsetClosed _
  let I := TimeInterval.Icc 0 (S + 2 * (T + d))
  have hY_I : (fun _ : (ssOscCompound T d).toIntervalModule.outputs ↦ fun t : I ↦ Y t.1) ∈
      (ssOscCompound T d).toIntervalModule.spec I (fun _ _ ↦ false) := by
    have hrest := hsc.restrict (TimeInterval.le_univ I) hYexec
    exact hrest
  have hmem := hprop 0 (S + 2 * (T + d)) (by linarith) (fun _ _ ↦ false)
    (fun _ t ↦ Y t.1) hY_I
  obtain ⟨_, outO, ⟨δ, _, houtO⟩, _, hout_eq⟩ := hmem
  obtain ⟨a, ha_sub, ha_zero⟩ := oscWave_exists_zero_interval (T := T) (d := d) (δ := δ) (S := S)
    hT (le_of_lt hd)
  obtain ⟨u, hu_mem, hu_true⟩ := hYhit a
  have hu_in : u ∈ TimeInterval.Icc (0 + S) (S + 2 * (T + d)) := by
    have h := ha_sub hu_mem
    exact TimeInterval.mem_Icc.mpr ⟨by linarith [h.1], h.2⟩
  have h1 := congrFun (congrFun hout_eq ⟨SsOscPort.y, Set.mem_singleton _⟩) ⟨u, hu_in⟩
  have h2 : outO ⟨SsOscPort.y, Set.mem_singleton _⟩ u = false :=
    (congrFun houtO u).trans (ha_zero u hu_mem)
  have h3 : Y u = false := h1.symm.trans h2
  exact Bool.false_ne_true (h3.symm.trans hu_true)

/-- Concrete standing-hypothesis non-vacuity witness at the Figure 6 parameters
(`d = 1`, `T = 3/2`, `main.tex:1381-1382`): `ssOscCompound (3/2) 1` is a `(7/2)`-stabilizing
implementation of `oscModule (3/2) 1 .y`. -/
theorem ssOsc_fig6_witness :
    (ssOscCompound (3 / 2) 1).toIntervalModule.IsStabilizingImpl
      (oscModule (3 / 2) 1 .y) (7 / 2) := by
  have h := ssOsc_isStabilizingImpl_of_lt (T := (3 / 2 : ℝ)) (d := 1) (by norm_num) (by norm_num)
  have heq : (3 / 2 : ℝ) + 2 * 1 = 7 / 2 := by norm_num
  rwa [heq] at h

/-- Concrete boundary counterexample witness at `T = d = 1` showing the literal `T ≥ d` statement
of Lemma 1 (`main.tex:1541-1544`) fails. -/
theorem ssOsc_boundary_counterexample :
    ¬ (ssOscCompound 1 1).toIntervalModule.IsSelfStabilizingImpl (oscModule 1 1 .y) :=
  ssOsc_not_selfStabilizing_of_le (by norm_num) le_rfl

end Papers.arxiv_2208_08147
