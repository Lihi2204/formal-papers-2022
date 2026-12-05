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

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2208_08147.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Modeling Permanent Faults and Fault-Tolerant Implementations

This module formalizes Section 4 (`sec:permanentfaults`, `main.tex:769-957`) of M. Függer,
C. Lenzen, and U. Schmid, *On Specifications and Proofs of Timed Circuits* (`arXiv:2208.08147`).

## Main definitions

* `Papers.arxiv_2208_08147.FaultType`: General fault-type operator weakening basic module
  specifications while preserving port interfaces (`main.tex:772-780`).
* `Papers.arxiv_2208_08147.crashFault` and `Papers.arxiv_2208_08147.byzantineFault`: Crash
  (stuck-at) and Byzantine fault types (`main.tex:783-804`).
* `Papers.arxiv_2208_08147.CompoundModule.withFaults`: Replacing a subset `F` of submodules by
  their faulty versions (`main.tex:806-812`).
* `Papers.arxiv_2208_08147.CompoundModule.ToleratesFaultsImpl` and
  `CompoundModule.IsFTolerantImpl`: Fault-tolerant and `f`-tolerant implementations
  (`main.tex:927-943`).
* `Papers.arxiv_2208_08147.ftAdderCompound`: Figure 4 fault-tolerant 1-bit adder
  (`main.tex:814-911`).
* `Papers.arxiv_2208_08147.tmrAdderCompound`: Triple-modular redundancy (TMR) 1-tolerant
  1-bit adder (`main.tex:946-957`).

## Main results

* `Papers.arxiv_2208_08147.isFTolerantImpl_of_byzantine`: Any `f`-tolerant Byzantine
  implementation is `f`-tolerant for every fault type (`main.tex:947-948`).
* `Papers.arxiv_2208_08147.strictCrash_sink_forces_stuckAt`: An output-driving sink submodule
  cannot strictly tolerate a crash fault unless stuck-at outputs are already permitted
  (`main.tex:916-922`).
* `Papers.arxiv_2208_08147.ftAdderCompound_tolerates_branch_byzantine`: The Figure 4 adder
  tolerates Byzantine failure of any one adder branch (`main.tex:821-823`).
* `Papers.arxiv_2208_08147.tmrAdderCompound_isOneTolerant_byzantine`: The TMR adder is a
  `1`-tolerant Byzantine implementation (`main.tex:946-957`).
-/

public section

namespace Papers.arxiv_2208_08147

universe u v

/-! ### Fault Types: Crash and Byzantine (`main.tex:772-804`) -/

/-- A permanent fault type weakens every basic module specification while keeping its input and
output port sets unchanged (`main.tex:772-780`). -/
@[ext]
structure FaultType (Port : Type u) where
  /-- Maps a basic module specification `φ_M` to its faulty specification `φ̄_M`. -/
  apply : BasicModule Port → BasicModule Port
  /-- Faults preserve input ports. -/
  inputs_eq : ∀ M, (apply M).inputs = M.inputs
  /-- Faults preserve output ports. -/
  outputs_eq : ∀ M, (apply M).outputs = M.outputs
  /-- Faulty behavior is always a weaker specification (`φ_M(In) ⊆ φ̄_M(In)`). -/
  weaker : ∀ M, (apply M).IsWeakerSpec M

/-- Signal stuck at its value at crash time `t` for all `t' ≥ t` (`main.tex:790-796`). -/
noncomputable def crashSignal (σ : Signal) (t : ℝ) : Signal :=
  fun t' ↦ if t' < t then σ t' else σ t

theorem crashSignal_of_lt {σ : Signal} {t t' : ℝ} (h : t' < t) :
    crashSignal σ t t' = σ t' := by
  simp [crashSignal, h]

theorem crashSignal_of_le {σ : Signal} {t t' : ℝ} (h : t ≤ t') :
    crashSignal σ t t' = σ t := by
  simp [crashSignal, not_lt.mpr h]

/-- Crash-faulty version of a basic module `M`: adds for every feasible output `out ∈ φ_M(inp)`
and every crash time `t ∈ ℝ` the stuck-at output `crashSignal (out p) t` (`main.tex:783-798`). -/
@[expose] def crashFaultBasic {Port : Type u} (M : BasicModule Port) : BasicModule Port where
  inputs := M.inputs
  outputs := M.outputs
  spec inp := { out' |
    out' ∈ M.spec inp ∨
      ∃ out ∈ M.spec inp, ∃ t : ℝ, out' = fun p ↦ crashSignal (out p) t }

/-- Crash fault type (`main.tex:783-798`). -/
def crashFault (Port : Type u) : FaultType Port where
  apply := crashFaultBasic
  inputs_eq _ := rfl
  outputs_eq _ := rfl
  weaker _ := BasicModule.isWeakerSpec_iff.mpr <|
    BasicModule.implements_iff.mpr ⟨rfl, rfl, fun _ _ h ↦ Or.inl h⟩

/-- Byzantine-faulty version of a basic module `M`: allows all possible output signals
irrespective of the input (`main.tex:800-804`). -/
@[expose] def byzantineFaultBasic {Port : Type u} (M : BasicModule Port) : BasicModule Port where
  inputs := M.inputs
  outputs := M.outputs
  spec _ := Set.univ

/-- Byzantine fault type (`main.tex:800-804`). -/
def byzantineFault (Port : Type u) : FaultType Port where
  apply := byzantineFaultBasic
  inputs_eq _ := rfl
  outputs_eq _ := rfl
  weaker _ := BasicModule.isWeakerSpec_iff.mpr <|
    BasicModule.implements_iff.mpr ⟨rfl, rfl, fun _ _ _ ↦ Set.mem_univ _⟩

/-- Every fault type is at most as permissive as Byzantine faults. -/
theorem FaultType.implements_byzantine {Port : Type u} (ft : FaultType Port)
    (M : BasicModule Port) :
    (ft.apply M).Implements ((byzantineFault Port).apply M) :=
  BasicModule.implements_iff.mpr ⟨ft.inputs_eq M, ft.outputs_eq M, fun _ _ _ ↦ Set.mem_univ _⟩

/-- In particular, crash faults are a special case of Byzantine faults. -/
theorem crashFault_implements_byzantine {Port : Type u} (M : BasicModule Port) :
    ((crashFault Port).apply M).Implements ((byzantineFault Port).apply M) :=
  (crashFault Port).implements_byzantine M

/-! ### Faulty Compound Modules and Fault-Tolerant Implementations (`main.tex:806-943`) -/

namespace CompoundModule

variable {Port : Type u} {Sub : Type v}

/-- Replace each submodule `s ∈ F` in a compound module `M` by its faulty specification under
fault type `ft` (`main.tex:808-812`). -/
@[expose] noncomputable def withFaults (M : CompoundModule Port Sub)
    (ft : FaultType Port) (F : Set Sub) : CompoundModule Port Sub := by
  classical
  exact
    { inputs := M.inputs
      outputs := M.outputs
      sub := fun s ↦
        if s ∈ F then (ft.apply (M.sub s).toBasicModule).toIntervalModule else M.sub s
      outputs_disjoint := by
        intro s₁ s₂ hne
        have h1 : (if s₁ ∈ F then (ft.apply (M.sub s₁).toBasicModule).toIntervalModule
            else M.sub s₁).outputs = (M.sub s₁).outputs := by
          split_ifs
          · exact ft.outputs_eq _
          · rfl
        have h2 : (if s₂ ∈ F then (ft.apply (M.sub s₂).toBasicModule).toIntervalModule
            else M.sub s₂).outputs = (M.sub s₂).outputs := by
          split_ifs
          · exact ft.outputs_eq _
          · rfl
        rw [h1, h2]
        exact M.outputs_disjoint hne
      inputs_disjoint_outputs := by
        intro s
        have hs : (if s ∈ F then (ft.apply (M.sub s).toBasicModule).toIntervalModule
            else M.sub s).outputs = (M.sub s).outputs := by
          split_ifs
          · exact ft.outputs_eq _
          · rfl
        rw [hs]
        exact M.inputs_disjoint_outputs s
      outputs_driven := by
        intro p hp
        obtain ⟨s, hs⟩ := M.outputs_driven p hp
        refine ⟨s, ?_⟩
        split_ifs
        · simpa [ft.outputs_eq] using hs
        · exact hs
      inputs_driven := by
        intro s p hp
        have hpin : p ∈ (M.sub s).inputs := by
          split_ifs at hp
          · simpa [ft.inputs_eq] using hp
          · exact hp
        rcases M.inputs_driven s p hpin with hExt | ⟨s', hs'⟩
        · exact Or.inl hExt
        · refine Or.inr ⟨s', ?_⟩
          split_ifs
          · simpa [ft.outputs_eq] using hs'
          · exact hs' }

@[simp]
theorem withFaults_inputs (M : CompoundModule Port Sub) (ft : FaultType Port) (F : Set Sub) :
    (M.withFaults ft F).inputs = M.inputs := by
  rfl

@[simp]
theorem withFaults_outputs (M : CompoundModule Port Sub) (ft : FaultType Port) (F : Set Sub) :
    (M.withFaults ft F).outputs = M.outputs := by
  rfl

theorem withFaults_sub_of_mem (M : CompoundModule Port Sub) (ft : FaultType Port) {F : Set Sub}
    {s : Sub} (hs : s ∈ F) :
    (M.withFaults ft F).sub s = (ft.apply (M.sub s).toBasicModule).toIntervalModule := by
  classical
  simp [withFaults, hs]

theorem withFaults_sub_of_not_mem (M : CompoundModule Port Sub) (ft : FaultType Port) {F : Set Sub}
    {s : Sub} (hs : s ∉ F) :
    (M.withFaults ft F).sub s = M.sub s := by
  classical
  simp [withFaults, hs]

/-- Shared helper: if two compound modules have identical interfaces and every full-line wire
assignment feasible for each submodule of `M₁` is also feasible for the corresponding submodule of
`M₂`, then `M₁` implements `M₂` on `ℝ`. -/
private theorem toBasicModule_implements_of_sub {M₁ M₂ : CompoundModule Port Sub}
    (hI : M₁.inputs = M₂.inputs) (hO : M₁.outputs = M₂.outputs)
    (hsub : ∀ (w : Port → Signal) (s : Sub),
      (fun p : (M₁.sub s).toBasicModule.outputs ↦ w p.1) ∈
        (M₁.sub s).toBasicModule.spec (fun p : (M₁.sub s).toBasicModule.inputs ↦ w p.1) →
      (fun p : (M₂.sub s).toBasicModule.outputs ↦ w p.1) ∈
        (M₂.sub s).toBasicModule.spec (fun p : (M₂.sub s).toBasicModule.inputs ↦ w p.1)) :
    M₁.toBasicModule.Implements M₂.toBasicModule := by
  rw [BasicModule.implements_iff]
  refine ⟨hI, hO, fun f g hfg ↦ ?_⟩
  rw [mem_toBasicModule_spec_fun] at hfg ⊢
  obtain ⟨w, hwsub, hwinp, hwout⟩ := hfg
  refine ⟨w, fun s ↦ hsub w s (hwsub s), fun ⟨p, hp⟩ ↦ hwinp ⟨p, (Set.ext_iff.mp hI p).mpr hp⟩,
    fun ⟨p, hp⟩ ↦ hwout ⟨p, (Set.ext_iff.mp hO p).mpr hp⟩⟩

/-- Introducing permanent faults only weakens a compound module's specification. -/
theorem implements_withFaults (M : CompoundModule Port Sub)
    (ft : FaultType Port) (F : Set Sub) :
    M.toBasicModule.Implements (M.withFaults ft F).toBasicModule := by
  classical
  refine toBasicModule_implements_of_sub rfl rfl fun w s hws ↦ ?_
  by_cases hs : s ∈ F
  · have hmem := (BasicModule.isWeakerSpec_iff.mp (ft.weaker (M.sub s).toBasicModule)).apply w w hws
    rw [withFaults_sub_of_mem M ft hs]
    exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr hmem
  · rw [withFaults_sub_of_not_mem M ft hs]
    exact hws

/-- Monotonicity of `withFaults` in the faulty submodule set `F`. -/
theorem withFaults_implements_of_subset (M : CompoundModule Port Sub)
    (ft : FaultType Port) {F₁ F₂ : Set Sub} (hF : F₁ ⊆ F₂) :
    (M.withFaults ft F₁).toBasicModule.Implements (M.withFaults ft F₂).toBasicModule := by
  classical
  refine toBasicModule_implements_of_sub rfl rfl fun w s hs1 ↦ ?_
  by_cases h1 : s ∈ F₁
  · have h2 : s ∈ F₂ := hF h1
    rw [withFaults_sub_of_mem M ft h1] at hs1
    rw [withFaults_sub_of_mem M ft h2]
    exact hs1
  · rw [withFaults_sub_of_not_mem M ft h1] at hs1
    by_cases h2 : s ∈ F₂
    · have hmem := (BasicModule.isWeakerSpec_iff.mp (ft.weaker (M.sub s).toBasicModule)).apply w w
        hs1
      rw [withFaults_sub_of_mem M ft h2]
      exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr hmem
    · rw [withFaults_sub_of_not_mem M ft h2]
      exact hs1

/-- Monotonicity of `withFaults` in the fault type: any fault type is dominated by Byzantine. -/
theorem withFaults_implements_byzantine (M : CompoundModule Port Sub)
    (ft : FaultType Port) (F : Set Sub) :
    (M.withFaults ft F).toBasicModule.Implements
      (M.withFaults (byzantineFault Port) F).toBasicModule := by
  classical
  refine toBasicModule_implements_of_sub rfl rfl fun w s hs1 ↦ ?_
  by_cases hs : s ∈ F
  · rw [withFaults_sub_of_mem M (byzantineFault Port) hs]
    exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr (Set.mem_univ _)
  · rw [withFaults_sub_of_not_mem M ft hs] at hs1
    rw [withFaults_sub_of_not_mem M (byzantineFault Port) hs]
    exact hs1

/-- Strict fault-tolerance of a compound module (`main.tex:808-812`): `φ̄_{M,F} = φ_M`
(equivalently `φ̄_{M,F} ⊆ φ_M`, since `φ_M ⊆ φ̄_{M,F}` holds unconditionally). -/
def StrictlyToleratesFaults (M : CompoundModule Port Sub)
    (ft : FaultType Port) (F : Set Sub) : Prop :=
  (M.withFaults ft F).toBasicModule.Implements M.toBasicModule

/-- `M.StrictlyToleratesFaults ft F` holds iff
`(M.withFaults ft F).toBasicModule = M.toBasicModule`. -/
theorem strictlyToleratesFaults_iff_eq (M : CompoundModule Port Sub)
    (ft : FaultType Port) (F : Set Sub) :
    M.StrictlyToleratesFaults ft F ↔ (M.withFaults ft F).toBasicModule = M.toBasicModule := by
  constructor
  · intro h
    refine BasicModule.ext rfl rfl (heq_of_eq ?_)
    funext inp
    ext out
    have h1 := (BasicModule.implements_iff_subset
      (M := (M.withFaults ft F).toBasicModule) (M' := M.toBasicModule) rfl rfl).mp h inp out
    have h2 := (BasicModule.implements_iff_subset
      (M := M.toBasicModule) (M' := (M.withFaults ft F).toBasicModule) rfl rfl).mp
      (M.implements_withFaults ft F) inp out
    exact ⟨h1, h2⟩
  · intro heq
    rw [StrictlyToleratesFaults, heq]
    exact BasicModule.implements_refl _

/-- `M` is an implementation of `M'` tolerating failures of `F ⊆ S_M` under fault type `ft`
(`main.tex:934-940`). -/
def ToleratesFaultsImpl (M : CompoundModule Port Sub) (M' : BasicModule Port)
    (ft : FaultType Port) (F : Set Sub) : Prop :=
  (M.withFaults ft F).toBasicModule.Implements M'

theorem ToleratesFaultsImpl.implements {M : CompoundModule Port Sub} {M' : BasicModule Port}
    {ft : FaultType Port} {F : Set Sub} (h : M.ToleratesFaultsImpl M' ft F) :
    (M.withFaults ft F).toBasicModule.Implements M' :=
  h

/-- `M` is an `f`-tolerant implementation of `M'` under fault type `ft` iff it tolerates failures
of every finite subset `F ⊆ S_M` with `|F| ≤ f` (`main.tex:941-942`). -/
def IsFTolerantImpl (M : CompoundModule Port Sub) (M' : BasicModule Port)
    (ft : FaultType Port) (f : ℕ) : Prop :=
  ∀ F : Finset Sub, F.card ≤ f → M.ToleratesFaultsImpl M' ft (F : Set Sub)

/-- An `f`-tolerant implementation against Byzantine faults is `f`-tolerant against every fault
type (`main.tex:947-948`). -/
theorem isFTolerantImpl_of_byzantine {M : CompoundModule Port Sub} {M' : BasicModule Port} {f : ℕ}
    (h : M.IsFTolerantImpl M' (byzantineFault Port) f) (ft : FaultType Port) :
    M.IsFTolerantImpl M' ft f := fun F hF ↦
  (M.withFaults_implements_byzantine ft (F : Set Sub)).trans (h F hF)

/-- Impossibility of strict crash-tolerance for output-driving sink submodules
(`main.tex:916-922`): if submodule `s` drives external outputs of `M` without feeding any
submodule input, and `M` strictly tolerates a crash of `{s}`, then for every feasible execution
`(inp, out)` and every crash time `t`, freezing the outputs of `s` at time `t` yields another
feasible execution of `M`. -/
theorem strictCrash_sink_forces_stuckAt (M : CompoundModule Port Sub) (s : Sub)
    (hsink : ∀ s' : Sub, Disjoint (M.sub s).outputs (M.sub s').inputs)
    (htol : M.StrictlyToleratesFaults (crashFault Port) {s})
    (inp : M.inputs → Signal) (out : M.outputs → Signal) (hout : out ∈ M.toBasicModule.spec inp)
    (t : ℝ) :
    ∃ out' ∈ M.toBasicModule.spec inp,
      (∀ p : M.outputs, p.1 ∈ (M.sub s).outputs → out' p = crashSignal (out p) t) ∧
      (∀ p : M.outputs, p.1 ∉ (M.sub s).outputs → out' p = out p) := by
  classical
  let out' : M.outputs → Signal := fun p ↦
    if p.1 ∈ (M.sub s).outputs then crashSignal (out p) t else out p
  refine ⟨out', ?_, fun p hp ↦ by simp [out', hp], fun p hp ↦ by simp [out', hp]⟩
  apply (BasicModule.implements_iff_subset
    (M := (M.withFaults (crashFault Port) {s}).toBasicModule) (M' := M.toBasicModule) rfl rfl).mp
    htol inp out'
  apply (mem_toBasicModule_spec (M := M.withFaults (crashFault Port) {s})).mpr
  rw [mem_toBasicModule_spec] at hout
  obtain ⟨w, hwsub, hwinp, hwout⟩ := hout
  let w' : Port → Signal := fun p ↦
    if p ∈ (M.sub s).outputs then crashSignal (w p) t else w p
  refine ⟨w', fun s' ↦ ?_, ?_, ?_⟩
  · have hwin_eq : (fun p : (M.sub s').inputs ↦ w' p.1) = (fun p : (M.sub s').inputs ↦ w p.1) := by
      funext ⟨p, hp⟩
      have hnot : p ∉ (M.sub s).outputs := Set.disjoint_right.mp (hsink s') hp
      simp [w', hnot]
    by_cases hs' : s' = s
    · subst hs'
      rw [withFaults_sub_of_mem M (crashFault Port) (Set.mem_singleton s')]
      apply BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr
      change (fun p : (M.sub s').outputs ↦ w' p.1) ∈
        (crashFaultBasic (M.sub s').toBasicModule).spec (fun p : (M.sub s').inputs ↦ w' p.1)
      rw [hwin_eq]
      right
      refine ⟨fun p : (M.sub s').outputs ↦ w p.1, hwsub s', t, ?_⟩
      funext ⟨p, hp⟩
      simp [w', hp]
    · rw [withFaults_sub_of_not_mem M (crashFault Port) (Set.mem_singleton_iff.not.mpr hs'),
        hwin_eq]
      have hwout_eq : (fun p : (M.sub s').outputs ↦ w' p.1) =
          (fun p : (M.sub s').outputs ↦ w p.1) := by
        funext ⟨p, hp⟩
        have hnot : p ∉ (M.sub s).outputs :=
          Set.disjoint_right.mp (M.outputs_disjoint (Ne.symm hs')) hp
        simp [w', hnot]
      rw [hwout_eq]
      exact hwsub s'
  · intro ⟨p, hp⟩
    have hnot : p ∉ (M.sub s).outputs := Set.disjoint_left.mp (M.inputs_disjoint_outputs s) hp
    simp only [w', hnot, ↓reduceIte]
    exact hwinp ⟨p, hp⟩
  · intro ⟨p, hp⟩
    by_cases hps : p ∈ (M.sub s).outputs
    · simp only [w', out', hps, ↓reduceIte]
      rw [hwout ⟨p, hp⟩]
      rfl
    · simp only [w', out', hps, ↓reduceIte]
      exact hwout ⟨p, hp⟩

end CompoundModule

/-! ### Example: Fault-Tolerant 1-Bit Adder (Figure 4, `main.tex:814-911`) -/

/-- Port identifiers for the Figure 4 fault-tolerant 1-bit adder (`main.tex:814-911`). -/
inductive AdderPort where
  | inA
  | inB
  | chanA (i : Fin 3)
  | chanB (i : Fin 3)
  | sumOut (i : Fin 3)
  | carryOut (i : Fin 3)
  | outY0
  | outY1
  deriving DecidableEq

/-- Submodule identifiers for the Figure 4 fault-tolerant 1-bit adder (`main.tex:814-911`):
6 FIFO channels of maximum delay `d`, 3 zero-time 1-bit adders, and 1 majority voter. -/
inductive AdderSub where
  | fifoA (i : Fin 3)
  | fifoB (i : Fin 3)
  | adder (i : Fin 3)
  | voter
  deriving DecidableEq

instance : Fintype AdderSub where
  elems :=
    {AdderSub.fifoA 0, AdderSub.fifoA 1, AdderSub.fifoA 2,
     AdderSub.fifoB 0, AdderSub.fifoB 1, AdderSub.fifoB 2,
     AdderSub.adder 0, AdderSub.adder 1, AdderSub.adder 2,
     AdderSub.voter}
  complete s := by
    cases s with
    | fifoA i => fin_cases i <;> decide
    | fifoB i => fin_cases i <;> decide
    | adder i => fin_cases i <;> decide
    | voter => decide

/-- Submodule map of the Figure 4 fault-tolerant 1-bit adder with channel delay `d`. -/
@[expose] def ftAdderSub (d : ℝ) : AdderSub → IntervalModule AdderPort
  | .fifoA i => fifoChannel d .inA (.chanA i)
  | .fifoB i => fifoChannel d .inB (.chanB i)
  | .adder i => adder1Bit (.chanA i) (.chanB i) (.sumOut i) (.carryOut i)
  | .voter => majorityVoter2Bit
      (.sumOut 0) (.sumOut 1) (.sumOut 2)
      (.carryOut 0) (.carryOut 1) (.carryOut 2)
      .outY0 .outY1

/-- The Figure 4 fault-tolerant 1-bit adder as a well-formed compound module
(`main.tex:814-911`). -/
@[expose] def ftAdderCompound (d : ℝ) : CompoundModule AdderPort AdderSub where
  inputs := {.inA, .inB}
  outputs := {.outY0, .outY1}
  sub := ftAdderSub d
  outputs_disjoint := by
    intro s₁ s₂ hne
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    cases s₁ <;> cases s₂ <;> simp_all [ftAdderSub] <;> grind
  inputs_disjoint_outputs := by
    intro s
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    cases s <;> simp_all [ftAdderSub] <;> grind
  outputs_driven := by
    intro p hp
    rcases hp with rfl | rfl
    · exact ⟨.voter, by simp [ftAdderSub]⟩
    · exact ⟨.voter, by simp [ftAdderSub]⟩
  inputs_driven := by
    intro s p hp
    cases s with
    | fifoA i =>
      simp only [ftAdderSub, fifoChannel_inputs, Set.mem_singleton_iff] at hp
      subst hp
      exact Or.inl (by simp)
    | fifoB i =>
      simp only [ftAdderSub, fifoChannel_inputs, Set.mem_singleton_iff] at hp
      subst hp
      exact Or.inl (by simp)
    | adder i =>
      simp only [ftAdderSub, adder1Bit_inputs, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact Or.inr ⟨.fifoA i, by simp [ftAdderSub]⟩
      · exact Or.inr ⟨.fifoB i, by simp [ftAdderSub]⟩
    | voter =>
      simp only [ftAdderSub, majorityVoter2Bit_inputs, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr ⟨.adder 0, by simp [ftAdderSub]⟩
      · exact Or.inr ⟨.adder 1, by simp [ftAdderSub]⟩
      · exact Or.inr ⟨.adder 2, by simp [ftAdderSub]⟩
      · exact Or.inr ⟨.adder 0, by simp [ftAdderSub]⟩
      · exact Or.inr ⟨.adder 1, by simp [ftAdderSub]⟩
      · exact Or.inr ⟨.adder 2, by simp [ftAdderSub]⟩

/-- Layer classification of directed edges in the Figure 4 adder circuit graph: FIFO channels feed
adders, and adders feed the voter. -/
theorem ftAdderCompound_edge_layer (d : ℝ) {s₁ s₂ : AdderSub} {p : AdderPort}
    (hp₁ : p ∈ ((ftAdderCompound d).sub s₁).outputs)
    (hp₂ : p ∈ ((ftAdderCompound d).sub s₂).inputs) :
    (∃ i, (s₁ = .fifoA i ∨ s₁ = .fifoB i) ∧ s₂ = .adder i) ∨
    (∃ i, s₁ = .adder i ∧ s₂ = .voter) := by
  cases s₁ <;> cases s₂ <;> simp_all [ftAdderCompound, ftAdderSub] <;> grind

/-- Target specification for the delayed 1-bit adder (`main.tex:821-823`): whenever both inputs
have been stable for duration `d` on `[t - d, t]`, the output `(Y₀(t), Y₁(t))` is the 1-bit sum
`(xor A(t) B(t), A(t) && B(t))`. -/
@[expose] def delayedAdderSpec (d : ℝ) : BasicModule AdderPort where
  inputs := {.inA, .inB}
  outputs := {.outY0, .outY1}
  spec inp := { out |
    ∀ t : ℝ,
      (∀ s ∈ Set.Icc (t - d) t,
        inp ⟨.inA, by simp⟩ s = inp ⟨.inA, by simp⟩ t ∧
        inp ⟨.inB, by simp⟩ s = inp ⟨.inB, by simp⟩ t) →
      out ⟨.outY0, by simp⟩ t = xor (inp ⟨.inA, by simp⟩ t) (inp ⟨.inB, by simp⟩ t) ∧
      out ⟨.outY1, by simp⟩ t = (inp ⟨.inA, by simp⟩ t && inp ⟨.inB, by simp⟩ t) }

/-- Faulty branch set for adder copy `i : Fin 3` (the adder plus both its input channels). -/
def adderBranch (i : Fin 3) : Set AdderSub :=
  {.fifoA i, .fifoB i, .adder i}

private theorem fifo_stable_output {Port : Type u} {d : ℝ} {inPort outPort : Port}
    {f : Port → Signal}
    (hf : (fun p : ({outPort} : Set Port) ↦ f p.1) ∈
      (fifoChannelBasic d inPort outPort).spec (fun p : ({inPort} : Set Port) ↦ f p.1))
    {t : ℝ} (hstab : ∀ s ∈ Set.Icc (t - d) t, f inPort s = f inPort t) :
    f outPort t = f inPort t := by
  obtain ⟨δ, hδ, hmap⟩ := hf
  have hinv := (hδ.apply_symm_iff (f inPort) (f outPort)).mpr hmap t
  rw [hinv]
  exact hstab (hδ.orderIso.symm t) (hδ.symm_bounds t)

/-- The Figure 4 fault-tolerant 1-bit adder implements `delayedAdderSpec d` while tolerating
Byzantine failure of any one of its three adder branches (`main.tex:821-823`). -/
theorem ftAdderCompound_tolerates_branch_byzantine (d : ℝ) (i : Fin 3) :
    (ftAdderCompound d).ToleratesFaultsImpl
      (delayedAdderSpec d) (byzantineFault AdderPort) (adderBranch i) := by
  rw [CompoundModule.ToleratesFaultsImpl, BasicModule.implements_iff]
  refine ⟨rfl, rfl, fun f g hfg ↦ ?_⟩
  rw [CompoundModule.mem_toBasicModule_spec_fun] at hfg
  obtain ⟨w, hwsub, hwinp, hwout⟩ := hfg
  have hA : w .inA = f .inA := hwinp ⟨.inA, by simp [ftAdderCompound]⟩
  have hB : w .inB = f .inB := hwinp ⟨.inB, by simp [ftAdderCompound]⟩
  have hY0 : w .outY0 = g .outY0 := hwout ⟨.outY0, by simp [ftAdderCompound]⟩
  have hY1 : w .outY1 = g .outY1 := hwout ⟨.outY1, by simp [ftAdderCompound]⟩
  have hvoter_not : AdderSub.voter ∉ adderBranch i := by
    simp [adderBranch]
  have hvoter := hwsub .voter
  rw [CompoundModule.withFaults_sub_of_not_mem _ _ hvoter_not] at hvoter
  have hvoter : (fun p : (majorityVoter2BitBasic (.sumOut 0) (.sumOut 1) (.sumOut 2)
      (.carryOut 0) (.carryOut 1) (.carryOut 2) .outY0 .outY1).outputs ↦ w p.1) ∈
      (majorityVoter2BitBasic (.sumOut 0) (.sumOut 1) (.sumOut 2)
        (.carryOut 0) (.carryOut 1) (.carryOut 2) .outY0 .outY1).spec
        (fun p ↦ w p.1) :=
    BasicModule.mem_toIntervalModule_toBasicModule_spec.mp hvoter
  have hvoter1 : ∀ t : ℝ, w .outY0 t =
      maj3 (w (.sumOut 0) t) (w (.sumOut 1) t) (w (.sumOut 2) t) := hvoter.1
  have hvoter2 : ∀ t : ℝ, w .outY1 t =
      maj3 (w (.carryOut 0) t) (w (.carryOut 1) t) (w (.carryOut 2) t) := hvoter.2
  have hbranch : ∀ j : Fin 3, j ≠ i →
      ∀ t : ℝ,
        (∀ s ∈ Set.Icc (t - d) t, w .inA s = w .inA t ∧ w .inB s = w .inB t) →
        w (.sumOut j) t = xor (w .inA t) (w .inB t) ∧
        w (.carryOut j) t = (w .inA t && w .inB t) := by
    intro j hj t hstab
    have hfA_not : AdderSub.fifoA j ∉ adderBranch i := by simp [adderBranch, hj]
    have hfB_not : AdderSub.fifoB j ∉ adderBranch i := by simp [adderBranch, hj]
    have hadd_not : AdderSub.adder j ∉ adderBranch i := by simp [adderBranch, hj]
    have hfa := hwsub (.fifoA j)
    have hfb := hwsub (.fifoB j)
    have hadd := hwsub (.adder j)
    rw [CompoundModule.withFaults_sub_of_not_mem _ _ hfA_not] at hfa
    rw [CompoundModule.withFaults_sub_of_not_mem _ _ hfB_not] at hfb
    rw [CompoundModule.withFaults_sub_of_not_mem _ _ hadd_not] at hadd
    have hfa' : (fun p : (fifoChannelBasic d .inA (.chanA j)).outputs ↦ w p.1) ∈
        (fifoChannelBasic d .inA (.chanA j)).spec (fun p ↦ w p.1) :=
      BasicModule.mem_toIntervalModule_toBasicModule_spec.mp hfa
    have hfb' : (fun p : (fifoChannelBasic d .inB (.chanB j)).outputs ↦ w p.1) ∈
        (fifoChannelBasic d .inB (.chanB j)).spec (fun p ↦ w p.1) :=
      BasicModule.mem_toIntervalModule_toBasicModule_spec.mp hfb
    have hadd' : (fun p : (adder1BitBasic (.chanA j) (.chanB j) (.sumOut j) (.carryOut j)).outputs
        ↦ w p.1) ∈
        (adder1BitBasic (.chanA j) (.chanB j) (.sumOut j) (.carryOut j)).spec (fun p ↦ w p.1) :=
      BasicModule.mem_toIntervalModule_toBasicModule_spec.mp hadd
    have hadd1 : w (.sumOut j) t = xor (w (.chanA j) t) (w (.chanB j) t) := hadd'.1 t
    have hadd2 : w (.carryOut j) t = (w (.chanA j) t && w (.chanB j) t) := hadd'.2 t
    have hcA : w (.chanA j) t = w .inA t :=
      fifo_stable_output hfa' (fun s hs ↦ (hstab s hs).1)
    have hcB : w (.chanB j) t = w .inB t :=
      fifo_stable_output hfb' (fun s hs ↦ (hstab s hs).2)
    refine ⟨?_, ?_⟩
    · rw [hadd1, hcA, hcB]
    · rw [hadd2, hcA, hcB]
  intro t hstab
  have hstab' : ∀ s ∈ Set.Icc (t - d) t, w .inA s = w .inA t ∧ w .inB s = w .inB t := by
    intro s hs
    have h := hstab s hs
    simpa [hA, hB] using h
  dsimp only
  rw [← hY0, ← hY1, ← hA, ← hB]
  fin_cases i
  · have h1 := hbranch 1 (by decide) t hstab'
    have h2 := hbranch 2 (by decide) t hstab'
    refine ⟨?_, ?_⟩
    · rw [hvoter1 t, h1.1, h2.1, maj3_eq_of_eq_right rfl]
    · rw [hvoter2 t, h1.2, h2.2, maj3_eq_of_eq_right rfl]
  · have h0 := hbranch 0 (by decide) t hstab'
    have h2 := hbranch 2 (by decide) t hstab'
    refine ⟨?_, ?_⟩
    · rw [hvoter1 t, h0.1, h2.1, maj3_eq_of_eq_outer rfl]
    · rw [hvoter2 t, h0.2, h2.2, maj3_eq_of_eq_outer rfl]
  · have h0 := hbranch 0 (by decide) t hstab'
    have h1 := hbranch 1 (by decide) t hstab'
    refine ⟨?_, ?_⟩
    · rw [hvoter1 t, h0.1, h1.1, maj3_eq_of_eq_left rfl]
    · rw [hvoter2 t, h0.2, h1.2, maj3_eq_of_eq_left rfl]

/-- The Figure 4 adder cannot strictly tolerate a crash failure of its majority voter
(`main.tex:914-915`). -/
theorem ftAdderCompound_not_strictCrash_voter {d : ℝ} (hd : 0 ≤ d) :
    ¬ (ftAdderCompound d).StrictlyToleratesFaults (crashFault AdderPort) {.voter} := by
  intro htol
  have hsink : ∀ s' : AdderSub,
      Disjoint ((ftAdderCompound d).sub .voter).outputs ((ftAdderCompound d).sub s').inputs := by
    intro s'
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    cases s' <;> simp_all [ftAdderCompound, ftAdderSub] <;> grind
  let inpSig : AdderPort → Signal := fun p t ↦
    match p with
    | .inA => decide (0 ≤ t)
    | _ => false
  let w : AdderPort → Signal := fun p t ↦
    match p with
    | .inA => decide (0 ≤ t)
    | .chanA _ => decide (0 ≤ t)
    | .sumOut _ => decide (0 ≤ t)
    | .outY0 => decide (0 ≤ t)
    | _ => false
  have hid : IsFifoDelay d id := isFifoDelay_id hd
  have hout : (fun p : (ftAdderCompound d).outputs ↦ w p.1) ∈
      (ftAdderCompound d).toBasicModule.spec (fun p : (ftAdderCompound d).inputs ↦ inpSig p.1) := by
    rw [CompoundModule.mem_toBasicModule_spec]
    refine ⟨w, fun s ↦ ?_, ?_, ?_⟩
    · cases s with
      | fifoA i =>
        exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr ⟨id, hid, fun _ ↦ rfl⟩
      | fifoB i =>
        exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr ⟨id, hid, fun _ ↦ rfl⟩
      | adder i =>
        exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr
          ⟨fun t ↦ by simp [w], fun t ↦ by simp [w]⟩
      | voter =>
        exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr
          ⟨fun t ↦ by simp [w], fun t ↦ by simp [w]⟩
    · intro ⟨p, hp⟩
      rcases hp with rfl | rfl <;> rfl
    · intro ⟨p, hp⟩
      rfl
  obtain ⟨out', hcrash, hstuck, _⟩ :=
    (ftAdderCompound d).strictCrash_sink_forces_stuckAt .voter hsink htol
      (fun p : (ftAdderCompound d).inputs ↦ inpSig p.1)
      (fun p : (ftAdderCompound d).outputs ↦ w p.1) hout (-1)
  have himpl := ftAdderCompound_tolerates_branch_byzantine d 0
  have hclean : (ftAdderCompound d).toBasicModule.Implements (delayedAdderSpec d) :=
    ((ftAdderCompound d).implements_withFaults (byzantineFault AdderPort) (adderBranch 0)).trans
      himpl
  have hspec :=
    (BasicModule.implements_iff_subset
      (M := (ftAdderCompound d).toBasicModule) (M' := delayedAdderSpec d) rfl rfl).mp
      hclean _ _ hcrash
  have hval := (hspec (d + 1) (fun s hs ↦ by
    have h0 : 0 ≤ s := by linarith [hs.1]
    have h1 : 0 ≤ d + 1 := by linarith
    simp [inpSig, h0, h1])).1
  have hmem : AdderPort.outY0 ∈ ((ftAdderCompound d).sub .voter).outputs := by
    simp [ftAdderCompound, ftAdderSub]
  have houtY0 := congrFun (hstuck ⟨.outY0, by simp [ftAdderCompound]⟩ hmem) (d + 1)
  have hval' : out' ⟨.outY0, by simp [ftAdderCompound]⟩ (d + 1) =
      xor (inpSig .inA (d + 1)) (inpSig .inB (d + 1)) := hval
  have hcontra := houtY0.symm.trans hval'
  simp only [crashSignal] at hcontra
  have hlt1 : ¬ (d + 1 < -1) := by linarith
  have hlt2 : ¬ (0 ≤ (-1 : ℝ)) := by linarith
  have hge3 : (0 : ℝ) ≤ d + 1 := by linarith
  simp [w, inpSig, hlt1, hlt2, hge3] at hcontra

/-! ### Example: TMR 1-Tolerant 1-Bit Adder (`main.tex:946-957`) -/

/-- Port identifiers for the triple-modular redundancy (TMR) 1-bit adder (`main.tex:946-957`). -/
inductive TmrAdderPort where
  | inA (i : Fin 3)
  | inB (i : Fin 3)
  | votedA (i : Fin 3)
  | votedB (i : Fin 3)
  | outSum (i : Fin 3)
  | outCarry (i : Fin 3)
  deriving DecidableEq

/-- Submodule identifiers for the TMR 1-bit adder: 3 voters (each voting on both triplicated
inputs `A` and `B`) and 3 zero-time 1-bit adders (`main.tex:949-954`). -/
inductive TmrAdderSub where
  | voter (i : Fin 3)
  | adder (i : Fin 3)
  deriving DecidableEq

/-- Submodule map of the TMR 1-bit adder. -/
@[expose] def tmrAdderSub : TmrAdderSub → IntervalModule TmrAdderPort
  | .voter i => majorityVoter2Bit
      (.inA 0) (.inA 1) (.inA 2)
      (.inB 0) (.inB 1) (.inB 2)
      (.votedA i) (.votedB i)
  | .adder i => adder1Bit (.votedA i) (.votedB i) (.outSum i) (.outCarry i)

/-- The TMR 1-bit adder compound module (`main.tex:946-957`). -/
@[expose] def tmrAdderCompound : CompoundModule TmrAdderPort TmrAdderSub where
  inputs := { p | (∃ i, p = .inA i) ∨ (∃ i, p = .inB i) }
  outputs := { p | (∃ i, p = .outSum i) ∨ (∃ i, p = .outCarry i) }
  sub := tmrAdderSub
  outputs_disjoint := by
    intro s₁ s₂ hne
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    cases s₁ <;> cases s₂ <;> simp_all [tmrAdderSub] <;> grind
  inputs_disjoint_outputs := by
    intro s
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    cases s <;> rcases hp₁ with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp_all [tmrAdderSub]
  outputs_driven := by
    intro p hp
    rcases hp with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨.adder i, by simp [tmrAdderSub]⟩
    · exact ⟨.adder i, by simp [tmrAdderSub]⟩
  inputs_driven := by
    intro s p hp
    cases s with
    | voter i =>
      simp only [tmrAdderSub, majorityVoter2Bit_inputs, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨0, rfl⟩)
      · exact Or.inl (Or.inl ⟨1, rfl⟩)
      · exact Or.inl (Or.inl ⟨2, rfl⟩)
      · exact Or.inl (Or.inr ⟨0, rfl⟩)
      · exact Or.inl (Or.inr ⟨1, rfl⟩)
      · exact Or.inl (Or.inr ⟨2, rfl⟩)
    | adder i =>
      simp only [tmrAdderSub, adder1Bit_inputs, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact Or.inr ⟨.voter i, by simp [tmrAdderSub]⟩
      · exact Or.inr ⟨.voter i, by simp [tmrAdderSub]⟩

/-- Relaxed triplicated 1-bit adder specification (`main.tex:949-956`): whenever the triplicated
inputs agree (at least 2 copies of `A` equal `a` and at least 2 copies of `B` equal `b`), at
least two of the three replicated output copies produce the exact sum `(xor a b, a && b)`. -/
@[expose] def tmrAdderSpec : BasicModule TmrAdderPort where
  inputs := { p | (∃ i, p = .inA i) ∨ (∃ i, p = .inB i) }
  outputs := { p | (∃ i, p = .outSum i) ∨ (∃ i, p = .outCarry i) }
  spec inp := { out |
    ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧
      ∀ t : ℝ,
        let a := maj3
          (inp ⟨.inA 0, Or.inl ⟨0, rfl⟩⟩ t)
          (inp ⟨.inA 1, Or.inl ⟨1, rfl⟩⟩ t)
          (inp ⟨.inA 2, Or.inl ⟨2, rfl⟩⟩ t)
        let b := maj3
          (inp ⟨.inB 0, Or.inr ⟨0, rfl⟩⟩ t)
          (inp ⟨.inB 1, Or.inr ⟨1, rfl⟩⟩ t)
          (inp ⟨.inB 2, Or.inr ⟨2, rfl⟩⟩ t)
        out ⟨.outSum j₁, Or.inl ⟨j₁, rfl⟩⟩ t = xor a b ∧
        out ⟨.outCarry j₁, Or.inr ⟨j₁, rfl⟩⟩ t = (a && b) ∧
        out ⟨.outSum j₂, Or.inl ⟨j₂, rfl⟩⟩ t = xor a b ∧
        out ⟨.outCarry j₂, Or.inr ⟨j₂, rfl⟩⟩ t = (a && b) }

/-- The TMR 1-bit adder is a `1`-tolerant Byzantine implementation of `tmrAdderSpec`
(`main.tex:946-957`). -/
theorem tmrAdderCompound_isOneTolerant_byzantine :
    tmrAdderCompound.IsFTolerantImpl tmrAdderSpec (byzantineFault TmrAdderPort) 1 := by
  intro F hF
  rw [CompoundModule.ToleratesFaultsImpl, BasicModule.implements_iff]
  refine ⟨rfl, rfl, fun f g hfg ↦ ?_⟩
  rw [CompoundModule.mem_toBasicModule_spec_fun] at hfg
  obtain ⟨w, hwsub, hwinp, hwout⟩ := hfg
  have hcopy_ok : ∀ i : Fin 3, TmrAdderSub.voter i ∉ F → TmrAdderSub.adder i ∉ F →
      ∀ t : ℝ,
        w (.outSum i) t = xor
          (maj3 (f (.inA 0) t) (f (.inA 1) t) (f (.inA 2) t))
          (maj3 (f (.inB 0) t) (f (.inB 1) t) (f (.inB 2) t)) ∧
        w (.outCarry i) t =
          (maj3 (f (.inA 0) t) (f (.inA 1) t) (f (.inA 2) t) &&
           maj3 (f (.inB 0) t) (f (.inB 1) t) (f (.inB 2) t)) := by
    intro i hv ha t
    have hv' : TmrAdderSub.voter i ∉ (F : Set TmrAdderSub) := hv
    have ha' : TmrAdderSub.adder i ∉ (F : Set TmrAdderSub) := ha
    have hvsub := hwsub (.voter i)
    have hasub := hwsub (.adder i)
    rw [CompoundModule.withFaults_sub_of_not_mem _ _ hv'] at hvsub
    rw [CompoundModule.withFaults_sub_of_not_mem _ _ ha'] at hasub
    have hvsub' : (fun p : (majorityVoter2BitBasic (.inA 0) (.inA 1) (.inA 2)
        (.inB 0) (.inB 1) (.inB 2) (.votedA i) (.votedB i)).outputs ↦ w p.1) ∈
        (majorityVoter2BitBasic (.inA 0) (.inA 1) (.inA 2)
          (.inB 0) (.inB 1) (.inB 2) (.votedA i) (.votedB i)).spec (fun p ↦ w p.1) :=
      BasicModule.mem_toIntervalModule_toBasicModule_spec.mp hvsub
    have hasub' : (fun p : (adder1BitBasic (.votedA i) (.votedB i)
        (.outSum i) (.outCarry i)).outputs ↦ w p.1) ∈
        (adder1BitBasic (.votedA i) (.votedB i) (.outSum i) (.outCarry i)).spec (fun p ↦ w p.1) :=
      BasicModule.mem_toIntervalModule_toBasicModule_spec.mp hasub
    have hv1 : w (.votedA i) t = maj3 (w (.inA 0) t) (w (.inA 1) t) (w (.inA 2) t) := hvsub'.1 t
    have hv2 : w (.votedB i) t = maj3 (w (.inB 0) t) (w (.inB 1) t) (w (.inB 2) t) := hvsub'.2 t
    have ha1 : w (.outSum i) t = xor (w (.votedA i) t) (w (.votedB i) t) := hasub'.1 t
    have ha2 : w (.outCarry i) t = (w (.votedA i) t && w (.votedB i) t) := hasub'.2 t
    have hA0 : w (.inA 0) = f (.inA 0) := hwinp ⟨.inA 0, Or.inl ⟨0, rfl⟩⟩
    have hA1 : w (.inA 1) = f (.inA 1) := hwinp ⟨.inA 1, Or.inl ⟨1, rfl⟩⟩
    have hA2 : w (.inA 2) = f (.inA 2) := hwinp ⟨.inA 2, Or.inl ⟨2, rfl⟩⟩
    have hB0 : w (.inB 0) = f (.inB 0) := hwinp ⟨.inB 0, Or.inr ⟨0, rfl⟩⟩
    have hB1 : w (.inB 1) = f (.inB 1) := hwinp ⟨.inB 1, Or.inr ⟨1, rfl⟩⟩
    have hB2 : w (.inB 2) = f (.inB 2) := hwinp ⟨.inB 2, Or.inr ⟨2, rfl⟩⟩
    refine ⟨?_, ?_⟩
    · rw [ha1, hv1, hv2, hA0, hA1, hA2, hB0, hB1, hB2]
    · rw [ha2, hv1, hv2, hA0, hA1, hA2, hB0, hB1, hB2]
  have hex : ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧
      TmrAdderSub.voter j₁ ∉ F ∧ TmrAdderSub.adder j₁ ∉ F ∧
      TmrAdderSub.voter j₂ ∉ F ∧ TmrAdderSub.adder j₂ ∉ F := by
    have hle : ∀ {a b}, a ∈ F → b ∈ F → a = b :=
      fun ha hb ↦ Finset.card_le_one_iff.mp hF ha hb
    by_cases h0 : TmrAdderSub.voter 0 ∈ F ∨ TmrAdderSub.adder 0 ∈ F
    · refine ⟨1, 2, by decide, ?_, ?_, ?_, ?_⟩
      · intro h1
        rcases h0 with hv0 | ha0
        · exact absurd (hle hv0 h1) (by decide)
        · exact absurd (hle ha0 h1) (by decide)
      · intro h1
        rcases h0 with hv0 | ha0
        · exact absurd (hle hv0 h1) (by decide)
        · exact absurd (hle ha0 h1) (by decide)
      · intro h2
        rcases h0 with hv0 | ha0
        · exact absurd (hle hv0 h2) (by decide)
        · exact absurd (hle ha0 h2) (by decide)
      · intro h2
        rcases h0 with hv0 | ha0
        · exact absurd (hle hv0 h2) (by decide)
        · exact absurd (hle ha0 h2) (by decide)
    · push Not at h0
      by_cases h1 : TmrAdderSub.voter 1 ∈ F ∨ TmrAdderSub.adder 1 ∈ F
      · refine ⟨0, 2, by decide, h0.1, h0.2, ?_, ?_⟩
        · intro h2
          rcases h1 with hv1 | ha1
          · exact absurd (hle hv1 h2) (by decide)
          · exact absurd (hle ha1 h2) (by decide)
        · intro h2
          rcases h1 with hv1 | ha1
          · exact absurd (hle hv1 h2) (by decide)
          · exact absurd (hle ha1 h2) (by decide)
      · push Not at h1
        exact ⟨0, 1, by decide, h0.1, h0.2, h1.1, h1.2⟩
  obtain ⟨j₁, j₂, hne, hv₁, ha₁, hv₂, ha₂⟩ := hex
  refine ⟨j₁, j₂, hne, fun t ↦ ?_⟩
  have h1 := hcopy_ok j₁ hv₁ ha₁ t
  have h2 := hcopy_ok j₂ hv₂ ha₂ t
  have hs1 : w (.outSum j₁) = g (.outSum j₁) := hwout ⟨.outSum j₁, Or.inl ⟨j₁, rfl⟩⟩
  have hc1 : w (.outCarry j₁) = g (.outCarry j₁) := hwout ⟨.outCarry j₁, Or.inr ⟨j₁, rfl⟩⟩
  have hs2 : w (.outSum j₂) = g (.outSum j₂) := hwout ⟨.outSum j₂, Or.inl ⟨j₂, rfl⟩⟩
  have hc2 : w (.outCarry j₂) = g (.outCarry j₂) := hwout ⟨.outCarry j₂, Or.inr ⟨j₂, rfl⟩⟩
  dsimp only
  exact ⟨by rw [← hs1]; exact h1.1, by rw [← hc1]; exact h1.2,
    by rw [← hs2]; exact h2.1, by rw [← hc2]; exact h2.2⟩

/-- Consequently, the TMR 1-bit adder is `1`-tolerant to every fault type (`main.tex:947-948`). -/
theorem tmrAdderCompound_isOneTolerant (ft : FaultType TmrAdderPort) :
    tmrAdderCompound.IsFTolerantImpl tmrAdderSpec ft 1 :=
  CompoundModule.isFTolerantImpl_of_byzantine tmrAdderCompound_isOneTolerant_byzantine ft

end Papers.arxiv_2208_08147
