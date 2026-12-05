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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.Real

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for State-Oblivious Timed Circuits

This module formalizes the foundational definitions of the state-oblivious timed circuit
framework from M. Függer, C. Lenzen, and U. Schmid, *On Specifications and Proofs of Timed
Circuits* (`arXiv:2208.08147`), Sections 2, 3, and 5.

## Main definitions

* `Papers.arxiv_2208_08147.Signal`: Binary continuous-time signals `ℝ → Bool`.
* `Papers.arxiv_2208_08147.TimeInterval`: Contiguous (order-connected) subsets of `ℝ`.
* `Papers.arxiv_2208_08147.BasicModule`: Basic module specification `φ_M` on time domain `ℝ`
  (Definition `def:module`, `main.tex:444-458`).
* `Papers.arxiv_2208_08147.IntervalModule`: Interval-restricted module specification
  (`main.tex:1066-1071`), together with definition by extension `BasicModule.toIntervalModule`
  (`main.tex:1097-1104`) and extendibility `IntervalModule.IsExtendible` (`def:extendible`).
* `Papers.arxiv_2208_08147.CompoundModule`: Well-formed compound module (`def:comp_module`,
  `main.tex:482-513`) and its interval-restricted specification (`main.tex:1148-1159`).
* `Papers.arxiv_2208_08147.IntervalModule.IsStabilizingImpl` and
  `IntervalModule.IsSelfStabilizingImpl`: Self-stabilizing implementations (`def:selfstab`,
  `main.tex:1168-1183`).
* Basic circuit building blocks: bounded-delay FIFO channel (`main.tex:394-408`), fixed delay
  channel, zero-time inverter, AND gate, OR gate, identity buffer, 1-bit adder, and majority voter.
-/

public section

namespace Papers.arxiv_2208_08147

universe u v

/-- A continuous-time binary signal `ℝ → {0, 1}`, modeled with `Bool` (`false` = `0`, `true` = `1`).
Matches Definition `def:module` (`main.tex:446`). -/
abbrev Signal : Type := ℝ → Bool

/-! ### Contiguous Time Intervals -/

/-- A contiguous (order-connected) time interval `I ⊆ ℝ`, covering closed, open, half-open,
unbounded, singleton, and empty intervals (`main.tex:1063-1064`, `main.tex:1608-1609`). -/
@[ext]
structure TimeInterval where
  /-- The underlying subset of `ℝ`. -/
  carrier : Set ℝ
  /-- Contiguity (order-convexity) of the subset. -/
  ordConnected : carrier.OrdConnected

namespace TimeInterval

instance : SetLike TimeInterval ℝ where
  coe I := I.carrier
  coe_injective _ _ h := TimeInterval.ext h

instance : PartialOrder TimeInterval :=
  PartialOrder.lift (fun I : TimeInterval ↦ (I : Set ℝ)) SetLike.coe_injective

theorem le_def {I J : TimeInterval} : I ≤ J ↔ (I : Set ℝ) ⊆ (J : Set ℝ) :=
  Iff.rfl

@[simp]
theorem mem_mk {s : Set ℝ} {hs : s.OrdConnected} {t : ℝ} :
    t ∈ TimeInterval.mk s hs ↔ t ∈ s :=
  Iff.rfl

@[simp]
theorem coe_mk {s : Set ℝ} {hs : s.OrdConnected} :
    ((TimeInterval.mk s hs : TimeInterval) : Set ℝ) = s := by
  rfl

/-- The full real line `ℝ` as a contiguous time interval. -/
def univ : TimeInterval where
  carrier := Set.univ
  ordConnected := Set.ordConnected_univ

/-- The empty time interval `∅`. -/
def empty : TimeInterval where
  carrier := ∅
  ordConnected := Set.ordConnected_empty

/-- The closed interval `[a, b]` as a `TimeInterval`. -/
def Icc (a b : ℝ) : TimeInterval where
  carrier := Set.Icc a b
  ordConnected := Set.ordConnected_Icc

/-- The open interval `(a, b)` as a `TimeInterval`. -/
def Ioo (a b : ℝ) : TimeInterval where
  carrier := Set.Ioo a b
  ordConnected := Set.ordConnected_Ioo

/-- The half-open interval `[a, b)` as a `TimeInterval`. -/
def Ico (a b : ℝ) : TimeInterval where
  carrier := Set.Ico a b
  ordConnected := Set.ordConnected_Ico

/-- The half-open interval `(a, b]` as a `TimeInterval`. -/
def Ioc (a b : ℝ) : TimeInterval where
  carrier := Set.Ioc a b
  ordConnected := Set.ordConnected_Ioc

/-- The right-unbounded closed ray `[a, ∞)` as a `TimeInterval`. -/
def Ici (a : ℝ) : TimeInterval where
  carrier := Set.Ici a
  ordConnected := Set.ordConnected_Ici

/-- The left-unbounded closed ray `(-∞, b]` as a `TimeInterval`. -/
def Iic (b : ℝ) : TimeInterval where
  carrier := Set.Iic b
  ordConnected := Set.ordConnected_Iic

/-- The intersection of two contiguous time intervals is contiguous. -/
def inter (I J : TimeInterval) : TimeInterval where
  carrier := (I : Set ℝ) ∩ (J : Set ℝ)
  ordConnected := I.ordConnected.inter J.ordConnected

/-- The union of a monotone sequence of contiguous time intervals is contiguous. -/
def iUnion (I : ℕ → TimeInterval) (hmono : Monotone I) : TimeInterval where
  carrier := ⋃ i, (I i : Set ℝ)
  ordConnected := by
    refine ⟨fun x hx y hy z hz ↦ ?_⟩
    rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
    rcases Set.mem_iUnion.mp hy with ⟨j, hyj⟩
    refine Set.mem_iUnion.mpr ⟨max i j, ?_⟩
    have hxi' : x ∈ I (max i j) := hmono (le_max_left i j) hxi
    have hyj' : y ∈ I (max i j) := hmono (le_max_right i j) hyj
    exact (I (max i j)).ordConnected.out hxi' hyj' hz

@[simp]
theorem mem_univ (t : ℝ) : t ∈ univ := by
  exact Set.mem_univ t

@[simp]
theorem coe_univ : (univ : Set ℝ) = Set.univ := by
  rfl

@[simp]
theorem not_mem_empty (t : ℝ) : t ∉ empty := by
  exact Set.notMem_empty t

@[simp]
theorem coe_empty : (empty : Set ℝ) = ∅ := by
  rfl

@[simp]
theorem mem_Icc {a b t : ℝ} : t ∈ Icc a b ↔ a ≤ t ∧ t ≤ b := by
  rfl

@[simp]
theorem coe_Icc (a b : ℝ) : (Icc a b : Set ℝ) = Set.Icc a b := by
  rfl

@[simp]
theorem mem_Ioo {a b t : ℝ} : t ∈ Ioo a b ↔ a < t ∧ t < b := by
  rfl

@[simp]
theorem coe_Ioo (a b : ℝ) : (Ioo a b : Set ℝ) = Set.Ioo a b := by
  rfl

@[simp]
theorem mem_Ico {a b t : ℝ} : t ∈ Ico a b ↔ a ≤ t ∧ t < b := by
  rfl

@[simp]
theorem coe_Ico (a b : ℝ) : (Ico a b : Set ℝ) = Set.Ico a b := by
  rfl

@[simp]
theorem mem_Ioc {a b t : ℝ} : t ∈ Ioc a b ↔ a < t ∧ t ≤ b := by
  rfl

@[simp]
theorem coe_Ioc (a b : ℝ) : (Ioc a b : Set ℝ) = Set.Ioc a b := by
  rfl

@[simp]
theorem mem_Ici {a t : ℝ} : t ∈ Ici a ↔ a ≤ t := by
  rfl

@[simp]
theorem coe_Ici (a : ℝ) : (Ici a : Set ℝ) = Set.Ici a := by
  rfl

@[simp]
theorem mem_Iic {b t : ℝ} : t ∈ Iic b ↔ t ≤ b := by
  rfl

@[simp]
theorem coe_Iic (b : ℝ) : (Iic b : Set ℝ) = Set.Iic b := by
  rfl

@[simp]
theorem mem_inter {I J : TimeInterval} {t : ℝ} : t ∈ inter I J ↔ t ∈ I ∧ t ∈ J := by
  rfl

@[simp]
theorem coe_inter (I J : TimeInterval) : (inter I J : Set ℝ) = (I : Set ℝ) ∩ (J : Set ℝ) := by
  rfl

@[simp]
theorem mem_iUnion {I : ℕ → TimeInterval} {hmono : Monotone I} {t : ℝ} :
    t ∈ iUnion I hmono ↔ ∃ i, t ∈ I i := by
  exact Set.mem_iUnion

theorem le_univ (I : TimeInterval) : I ≤ univ :=
  fun _ _ ↦ mem_univ _

theorem empty_le (I : TimeInterval) : empty ≤ I :=
  fun _ ht ↦ (not_mem_empty _ ht).elim

theorem Icc_le_Icc {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    Icc a₁ b₁ ≤ Icc a₂ b₂ := by
  change Set.Icc a₁ b₁ ⊆ Set.Icc a₂ b₂
  exact Set.Icc_subset_Icc ha hb

theorem inter_le_left (I J : TimeInterval) : inter I J ≤ I :=
  Set.inter_subset_left

theorem inter_le_right (I J : TimeInterval) : inter I J ≤ J :=
  Set.inter_subset_right

theorem le_iUnion {I : ℕ → TimeInterval} (hmono : Monotone I) (i : ℕ) :
    I i ≤ iUnion I hmono :=
  fun _ ht ↦ mem_iUnion.mpr ⟨i, ht⟩

/-- A time interval is compact (a closed bounded interval `[a, b]` or `∅`). -/
def IsCompact (I : TimeInterval) : Prop :=
  _root_.IsCompact (I : Set ℝ)

/-- The length `|I|` of a time interval, defined as its metric diameter in `ℝ`. -/
noncomputable def length (I : TimeInterval) : ℝ :=
  Metric.diam (I : Set ℝ)

theorem isCompact_Icc (a b : ℝ) : (Icc a b).IsCompact := by
  simpa [IsCompact] using ConditionallyCompleteLinearOrder.isCompact_Icc a b

theorem isCompact_empty : empty.IsCompact := by
  simp [IsCompact]

theorem length_nonneg (I : TimeInterval) : 0 ≤ I.length :=
  Metric.diam_nonneg

theorem length_empty : empty.length = 0 := by
  simp [length]

theorem length_Icc {a b : ℝ} (h : a ≤ b) : (Icc a b).length = b - a := by
  simpa [length] using Real.diam_Icc h

theorem length_mono {I J : TimeInterval} (hIJ : I ≤ J) (hJ : Bornology.IsBounded (J : Set ℝ)) :
    I.length ≤ J.length :=
  Metric.diam_mono hIJ hJ

theorem dist_le_length {I : TimeInterval} (hI : Bornology.IsBounded (I : Set ℝ))
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : |x - y| ≤ I.length := by
  simpa [Real.dist_eq, length] using Metric.dist_le_diam_of_mem hI hx hy

/-- Every nonempty compact contiguous time interval is a closed interval `[a, b]` with `a ≤ b`. -/
theorem exists_eq_Icc_of_isCompact_nonempty {I : TimeInterval} (hcomp : I.IsCompact)
    (hne : (I : Set ℝ).Nonempty) : ∃ a b : ℝ, a ≤ b ∧ I = Icc a b := by
  obtain ⟨a, haI, hamin⟩ := hcomp.exists_isMinOn hne continuousOn_id
  obtain ⟨b, hbI, hbmax⟩ := hcomp.exists_isMaxOn hne continuousOn_id
  refine ⟨a, b, hamin hbI, TimeInterval.ext ?_⟩
  ext x
  exact ⟨fun hx ↦ ⟨hamin hx, hbmax hx⟩, fun hx ↦ I.ordConnected.out haI hbI hx⟩

end TimeInterval

/-! ### Signal Restriction Helpers -/

/-- Restrict an interval-restricted signal from `J` to a subinterval `I ≤ J`. -/
@[expose] def restrictSignal {I J : TimeInterval} (h : I ≤ J) (σ : J → Bool) : I → Bool :=
  fun t ↦ σ ⟨t.1, h t.2⟩

/-- Restrict a port-indexed family of interval signals from `J` to `I ≤ J`. -/
@[expose] def restrictPortSignals {Port : Type u} {P : Set Port} {I J : TimeInterval}
    (h : I ≤ J) (f : P → J → Bool) : P → I → Bool :=
  fun p t ↦ f p ⟨t.1, h t.2⟩

/-- Restrict a full-line signal `ℝ → Bool` to an interval `I`. -/
@[expose] def restrictFromReal (I : TimeInterval) (σ : Signal) : I → Bool :=
  fun t ↦ σ t.1

/-- Restrict a port-indexed family of full-line signals to an interval `I`. -/
@[expose] def restrictPortsFromReal {Port : Type u} {P : Set Port}
    (I : TimeInterval) (f : P → Signal) : P → I → Bool :=
  fun p t ↦ f p t.1

/-- View a signal defined on `TimeInterval.univ` as a full-line `Signal`. -/
@[expose] def ofUnivSignal (σ : TimeInterval.univ → Bool) : Signal :=
  fun t ↦ σ ⟨t, TimeInterval.mem_univ t⟩

/-- View a port-indexed family of signals on `TimeInterval.univ` as full-line signals. -/
@[expose] def ofUnivPortSignals {Port : Type u} {P : Set Port}
    (f : P → TimeInterval.univ → Bool) : P → Signal :=
  fun p t ↦ f p ⟨t, TimeInterval.mem_univ t⟩

@[simp]
theorem restrictSignal_refl {I : TimeInterval} (σ : I → Bool) :
    restrictSignal (le_refl I) σ = σ :=
  rfl

@[simp]
theorem restrictSignal_trans {I J K : TimeInterval} (hIJ : I ≤ J) (hJK : J ≤ K)
    (σ : K → Bool) :
    restrictSignal hIJ (restrictSignal hJK σ) = restrictSignal (hIJ.trans hJK) σ :=
  rfl

@[simp]
theorem restrictPortSignals_refl {Port : Type u} {P : Set Port} {I : TimeInterval}
    (f : P → I → Bool) :
    restrictPortSignals (le_refl I) f = f :=
  rfl

@[simp]
theorem restrictPortSignals_trans {Port : Type u} {P : Set Port} {I J K : TimeInterval}
    (hIJ : I ≤ J) (hJK : J ≤ K) (f : P → K → Bool) :
    restrictPortSignals hIJ (restrictPortSignals hJK f) =
      restrictPortSignals (hIJ.trans hJK) f :=
  rfl

@[simp]
theorem restrictSignal_restrictFromReal {I J : TimeInterval} (hIJ : I ≤ J) (σ : Signal) :
    restrictSignal hIJ (restrictFromReal J σ) = restrictFromReal I σ :=
  rfl

@[simp]
theorem restrictPortSignals_restrictPortsFromReal {Port : Type u} {P : Set Port}
    {I J : TimeInterval} (hIJ : I ≤ J) (f : P → Signal) :
    restrictPortSignals hIJ (restrictPortsFromReal J f) = restrictPortsFromReal I f :=
  rfl

@[simp]
theorem ofUnivSignal_restrictFromReal (σ : Signal) :
    ofUnivSignal (restrictFromReal TimeInterval.univ σ) = σ :=
  rfl

@[simp]
theorem restrictFromReal_ofUnivSignal (σ : TimeInterval.univ → Bool) :
    restrictFromReal TimeInterval.univ (ofUnivSignal σ) = σ :=
  rfl

@[simp]
theorem ofUnivPortSignals_restrictPortsFromReal {Port : Type u} {P : Set Port}
    (f : P → Signal) :
    ofUnivPortSignals (restrictPortsFromReal TimeInterval.univ f) = f :=
  rfl

@[simp]
theorem restrictPortsFromReal_ofUnivPortSignals {Port : Type u} {P : Set Port}
    (f : P → TimeInterval.univ → Bool) :
    restrictPortsFromReal TimeInterval.univ (ofUnivPortSignals f) = f :=
  rfl

/-! ### Basic Modules (Section 3, Definition `def:module`) -/

/-- A basic timed circuit module over port type `Port`, specified directly on time domain `ℝ`
by its input ports `I(M)`, output ports `O(M)`, and input-output specification `φ_M`
(Definition `def:module`, `main.tex:444-458`). -/
@[ext]
structure BasicModule (Port : Type u) where
  /-- Input ports `I(M)`. -/
  inputs : Set Port
  /-- Output ports `O(M)`. -/
  outputs : Set Port
  /-- Specification `φ_M` mapping input signals to sets of feasible output signals. -/
  spec : (inputs → Signal) → Set (outputs → Signal)

namespace BasicModule

variable {Port : Type u}

/-- A pair `(inp, out)` is a feasible execution of basic module `M` iff `out ∈ M.spec inp`
(`main.tex:453-457`). -/
def IsExecution (M : BasicModule Port) (inp : M.inputs → Signal) (out : M.outputs → Signal) :
    Prop :=
  out ∈ M.spec inp

/-- A basic module `M` is causal iff outputs up to any time `t` depend only on inputs up to `t`
(`main.tex:459-461`). -/
def IsCausal (M : BasicModule Port) : Prop :=
  ∀ (t : ℝ) (inp₁ inp₂ : M.inputs → Signal),
    (∀ p s, s ≤ t → inp₁ p s = inp₂ p s) →
    ∀ out₁ ∈ M.spec inp₁, ∃ out₂ ∈ M.spec inp₂, ∀ p s, s ≤ t → out₁ p s = out₂ p s

theorem isCausal_iff {M : BasicModule Port} :
    M.IsCausal ↔
      ∀ (t : ℝ) (inp₁ inp₂ : M.inputs → Signal),
        (∀ p s, s ≤ t → inp₁ p s = inp₂ p s) →
        ∀ out₁ ∈ M.spec inp₁, ∃ out₂ ∈ M.spec inp₂, ∀ p s, s ≤ t → out₁ p s = out₂ p s :=
  Iff.rfl

/-- A basic module `M` is time-shift invariant iff shifting inputs and outputs by any `Δ ∈ ℝ`
preserves feasibility. -/
def IsTimeInvariant (M : BasicModule Port) : Prop :=
  ∀ (Δ : ℝ) (inp : M.inputs → Signal) (out : M.outputs → Signal),
    out ∈ M.spec inp →
    (fun p t ↦ out p (t + Δ)) ∈ M.spec (fun p t ↦ inp p (t + Δ))

theorem isTimeInvariant_iff {M : BasicModule Port} :
    M.IsTimeInvariant ↔
      ∀ (Δ : ℝ) (inp : M.inputs → Signal) (out : M.outputs → Signal),
        out ∈ M.spec inp →
        (fun p t ↦ out p (t + Δ)) ∈ M.spec (fun p t ↦ inp p (t + Δ)) :=
  Iff.rfl

/-- Module `M` implements module `M'` iff `I(M) = I(M')`, `O(M) = O(M')`, and
`φ_M(In) ⊆ φ_{M'}(In)` for all input signals `In` (`main.tex:927-933`). -/
def Implements (M M' : BasicModule Port) : Prop :=
  M.inputs = M'.inputs ∧ M.outputs = M'.outputs ∧
    ∀ (f g : Port → Signal),
      (fun p : M.outputs ↦ g p.1) ∈ M.spec (fun p : M.inputs ↦ f p.1) →
      (fun p : M'.outputs ↦ g p.1) ∈ M'.spec (fun p : M'.inputs ↦ f p.1)

/-- `Mbar` is a weaker specification than `M` iff `M` implements `Mbar` (`main.tex:775-780`). -/
def IsWeakerSpec (Mbar M : BasicModule Port) : Prop :=
  M.Implements Mbar

theorem implements_iff {M M' : BasicModule Port} :
    M.Implements M' ↔
      M.inputs = M'.inputs ∧ M.outputs = M'.outputs ∧
        ∀ (f g : Port → Signal),
          (fun p : M.outputs ↦ g p.1) ∈ M.spec (fun p : M.inputs ↦ f p.1) →
          (fun p : M'.outputs ↦ g p.1) ∈ M'.spec (fun p : M'.inputs ↦ f p.1) :=
  Iff.rfl

theorem isWeakerSpec_iff {Mbar M : BasicModule Port} :
    Mbar.IsWeakerSpec M ↔ M.Implements Mbar :=
  Iff.rfl

theorem implements_refl (M : BasicModule Port) : M.Implements M :=
  ⟨rfl, rfl, fun _ _ h ↦ h⟩

theorem implements_trans {M₁ M₂ M₃ : BasicModule Port}
    (h₁₂ : M₁.Implements M₂) (h₂₃ : M₂.Implements M₃) : M₁.Implements M₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, fun f g h ↦ h₂₃.2.2 f g (h₁₂.2.2 f g h)⟩

theorem Implements.trans {M₁ M₂ M₃ : BasicModule Port}
    (h₁₂ : M₁.Implements M₂) (h₂₃ : M₂.Implements M₃) : M₁.Implements M₃ :=
  implements_trans h₁₂ h₂₃

theorem Implements.apply {M M' : BasicModule Port} (h : M.Implements M')
    (f g : Port → Signal)
    (hfg : (fun p : M.outputs ↦ g p.1) ∈ M.spec (fun p : M.inputs ↦ f p.1)) :
    (fun p : M'.outputs ↦ g p.1) ∈ M'.spec (fun p : M'.inputs ↦ f p.1) :=
  h.2.2 f g hfg

/-- When `M` and `M'` have equal input and output port sets, `M.Implements M'` reduces to
pointwise inclusion of output sets. -/
theorem implements_iff_subset {M M' : BasicModule Port}
    (hI : M.inputs = M'.inputs) (hO : M.outputs = M'.outputs) :
    M.Implements M' ↔
      ∀ (inp : M.inputs → Signal) (out : M.outputs → Signal),
        out ∈ M.spec inp →
        (fun p : M'.outputs ↦ out ⟨p.1, (Set.ext_iff.mp hO p.1).mpr p.2⟩) ∈
          M'.spec (fun p : M'.inputs ↦ inp ⟨p.1, (Set.ext_iff.mp hI p.1).mpr p.2⟩) := by
  classical
  constructor
  · intro h inp out hout
    let f : Port → Signal := fun p ↦ if hp : p ∈ M.inputs then inp ⟨p, hp⟩ else fun _ ↦ false
    let g : Port → Signal := fun p ↦ if hp : p ∈ M.outputs then out ⟨p, hp⟩ else fun _ ↦ false
    have hf : (fun p : M.inputs ↦ f p.1) = inp := by
      funext ⟨p, hp⟩; simp [f, hp]
    have hg : (fun p : M.outputs ↦ g p.1) = out := by
      funext ⟨p, hp⟩; simp [g, hp]
    have hmem := h.2.2 f g (by simpa [hf, hg] using hout)
    have hf' : (fun p : M'.inputs ↦ f p.1) =
        fun p : M'.inputs ↦ inp ⟨p.1, (Set.ext_iff.mp hI p.1).mpr p.2⟩ := by
      funext ⟨p, hp⟩
      have hp' : p ∈ M.inputs := (Set.ext_iff.mp hI p).mpr hp
      simp [f, hp']
    have hg' : (fun p : M'.outputs ↦ g p.1) =
        fun p : M'.outputs ↦ out ⟨p.1, (Set.ext_iff.mp hO p.1).mpr p.2⟩ := by
      funext ⟨p, hp⟩
      have hp' : p ∈ M.outputs := (Set.ext_iff.mp hO p).mpr hp
      simp [g, hp']
    simpa [hf', hg'] using hmem
  · intro h
    refine ⟨hI, hO, fun f g hfg ↦ ?_⟩
    simpa using h (fun p : M.inputs ↦ f p.1) (fun p : M.outputs ↦ g p.1) hfg

/-- For identical port sets, `M.Implements M'` is equivalent to
`∀ inp, M.spec inp ⊆ M'.spec inp`. -/
theorem implements_iff_spec_subset {I O : Set Port}
    {s₁ s₂ : (I → Signal) → Set (O → Signal)} :
    (BasicModule.mk I O s₁).Implements (BasicModule.mk I O s₂) ↔
      ∀ inp, s₁ inp ⊆ s₂ inp := by
  rw [implements_iff_subset
    (M := BasicModule.mk I O s₁) (M' := BasicModule.mk I O s₂) rfl rfl]
  rfl

end BasicModule

/-! ### Interval-Restricted Specifications and Definition by Extension (Section 5) -/

/-- An interval-restricted module specification, mapping each contiguous interval `I ⊆ ℝ` and
interval-restricted input tuple on `I` to a set of feasible interval-restricted output tuples
(`main.tex:1066-1071`). -/
@[ext]
structure IntervalModule (Port : Type u) where
  /-- Input ports `I(M)`. -/
  inputs : Set Port
  /-- Output ports `O(M)`. -/
  outputs : Set Port
  /-- Interval-restricted specification `φ_M` on each contiguous interval `I`. -/
  spec : (I : TimeInterval) → (inputs → I → Bool) → Set (outputs → I → Bool)

namespace IntervalModule

variable {Port : Type u}

/-- An interval-restricted module is subset-closed iff every execution feasible on `J` remains
feasible when restricted to any subinterval `I ≤ J` (`main.tex:1078-1080`, `1676-1677`). -/
def IsSubsetClosed (M : IntervalModule Port) : Prop :=
  ∀ ⦃I J : TimeInterval⦄ (hIJ : I ≤ J)
    (inp : M.inputs → J → Bool) (out : M.outputs → J → Bool),
    out ∈ M.spec J inp →
    restrictPortSignals hIJ out ∈ M.spec I (restrictPortSignals hIJ inp)

theorem isSubsetClosed_iff {M : IntervalModule Port} :
    M.IsSubsetClosed ↔
      ∀ ⦃I J : TimeInterval⦄ (hIJ : I ≤ J)
        (inp : M.inputs → J → Bool) (out : M.outputs → J → Bool),
        out ∈ M.spec J inp →
        restrictPortSignals hIJ out ∈ M.spec I (restrictPortSignals hIJ inp) :=
  Iff.rfl

theorem IsSubsetClosed.restrict {M : IntervalModule Port} (h : M.IsSubsetClosed)
    {I J : TimeInterval} (hIJ : I ≤ J)
    {inp : M.inputs → J → Bool} {out : M.outputs → J → Bool}
    (hout : out ∈ M.spec J inp) :
    restrictPortSignals hIJ out ∈ M.spec I (restrictPortSignals hIJ inp) :=
  h hIJ inp out hout

/-- Extract the full-line (`ℝ`) basic module specification from an `IntervalModule`. -/
@[expose] def toBasicModule (M : IntervalModule Port) : BasicModule Port where
  inputs := M.inputs
  outputs := M.outputs
  spec inp := { out |
    restrictPortsFromReal TimeInterval.univ out ∈
      M.spec TimeInterval.univ (restrictPortsFromReal TimeInterval.univ inp) }

@[simp]
theorem toBasicModule_inputs (M : IntervalModule Port) : M.toBasicModule.inputs = M.inputs :=
  rfl

@[simp]
theorem toBasicModule_outputs (M : IntervalModule Port) : M.toBasicModule.outputs = M.outputs :=
  rfl

theorem mem_toBasicModule_spec {M : IntervalModule Port}
    {inp : M.inputs → Signal} {out : M.outputs → Signal} :
    out ∈ M.toBasicModule.spec inp ↔
      restrictPortsFromReal TimeInterval.univ out ∈
        M.spec TimeInterval.univ (restrictPortsFromReal TimeInterval.univ inp) :=
  Iff.rfl

end IntervalModule

/-- Definition by extension (`main.tex:1097-1104`): an interval-restricted execution `(inpI, outI)`
on `I` is feasible iff it is the restriction to `I` of some feasible execution on `ℝ`. -/
@[expose] def BasicModule.toIntervalModule {Port : Type u} (M : BasicModule Port) :
    IntervalModule Port where
  inputs := M.inputs
  outputs := M.outputs
  spec I inpI := { outI |
    ∃ (inp : M.inputs → Signal) (out : M.outputs → Signal),
      out ∈ M.spec inp ∧
      restrictPortsFromReal I inp = inpI ∧
      restrictPortsFromReal I out = outI }

@[simp]
theorem BasicModule.toIntervalModule_inputs {Port : Type u} (M : BasicModule Port) :
    M.toIntervalModule.inputs = M.inputs :=
  rfl

@[simp]
theorem BasicModule.toIntervalModule_outputs {Port : Type u} (M : BasicModule Port) :
    M.toIntervalModule.outputs = M.outputs :=
  rfl

theorem BasicModule.mem_toIntervalModule_spec {Port : Type u} {M : BasicModule Port}
    {I : TimeInterval} {inpI : M.inputs → I → Bool} {outI : M.outputs → I → Bool} :
    outI ∈ M.toIntervalModule.spec I inpI ↔
      ∃ (inp : M.inputs → Signal) (out : M.outputs → Signal),
        out ∈ M.spec inp ∧
        restrictPortsFromReal I inp = inpI ∧
        restrictPortsFromReal I out = outI :=
  Iff.rfl

/-- Definition by extension guarantees subset-closure by construction (`main.tex:1093-1095`,
citing `[dolev14, Lem. 3.3]`). -/
theorem BasicModule.toIntervalModule_isSubsetClosed {Port : Type u} (M : BasicModule Port) :
    M.toIntervalModule.IsSubsetClosed := by
  intro I J hIJ inpJ outJ ⟨inp, out, hout, hinpJ, houtJ⟩
  refine ⟨inp, out, hout, ?_, ?_⟩
  · rw [← hinpJ]; rfl
  · rw [← houtJ]; rfl

/-- Restricting `M.toIntervalModule` back to full-line `ℝ` recovers `M` identically. -/
theorem BasicModule.toIntervalModule_toBasicModule {Port : Type u} (M : BasicModule Port) :
    M.toIntervalModule.toBasicModule = M := by
  cases M with
  | mk I O s =>
    refine BasicModule.ext rfl rfl (heq_of_eq ?_)
    funext inp
    ext out
    constructor
    · rintro ⟨inp', out', hout', hinp', hout''⟩
      have h1 : inp' = inp := by
        funext p t
        exact congrFun (congrFun hinp' p) ⟨t, TimeInterval.mem_univ t⟩
      have h2 : out' = out := by
        funext p t
        exact congrFun (congrFun hout'' p) ⟨t, TimeInterval.mem_univ t⟩
      rwa [← h1, ← h2]
    · intro hout
      exact ⟨inp, out, hout, rfl, rfl⟩

/-- Membership in `M.toIntervalModule.toBasicModule.spec` coincides directly with `M.spec`. -/
theorem BasicModule.mem_toIntervalModule_toBasicModule_spec {Port : Type u} {M : BasicModule Port}
    {inp : M.inputs → Signal} {out : M.outputs → Signal} :
    out ∈ M.toIntervalModule.toBasicModule.spec inp ↔ out ∈ M.spec inp := by
  constructor
  · rintro ⟨inp', out', hout', hinp', hout''⟩
    have h1 : inp' = inp := by
      funext p t
      exact congrFun (congrFun hinp' p) ⟨t, TimeInterval.mem_univ t⟩
    have h2 : out' = out := by
      funext p t
      exact congrFun (congrFun hout'' p) ⟨t, TimeInterval.mem_univ t⟩
    rwa [← h1, ← h2]
  · intro hout
    exact ⟨inp, out, hout, rfl, rfl⟩

/-- A module is extendible iff every feasible interval-restricted execution can be extended to a
feasible execution on `ℝ` (Definition `def:extendible`, `main.tex:1113-1119`). -/
def IntervalModule.IsExtendible {Port : Type u} (M : IntervalModule Port) : Prop :=
  ∀ (I : TimeInterval) (inpI : M.inputs → I → Bool) (outI : M.outputs → I → Bool),
    outI ∈ M.spec I inpI →
    outI ∈ M.toBasicModule.toIntervalModule.spec I inpI

theorem IntervalModule.isExtendible_iff {Port : Type u} {M : IntervalModule Port} :
    M.IsExtendible ↔
      ∀ (I : TimeInterval) (inpI : M.inputs → I → Bool) (outI : M.outputs → I → Bool),
        outI ∈ M.spec I inpI →
        outI ∈ M.toBasicModule.toIntervalModule.spec I inpI :=
  Iff.rfl

/-- Every basic module lifted via definition by extension is extendible. -/
theorem BasicModule.toIntervalModule_isExtendible {Port : Type u} (M : BasicModule Port) :
    M.toIntervalModule.IsExtendible := by
  intro I inpI outI ⟨inp, out, hout, hinp, hout'⟩
  refine ⟨inp, out, ?_, hinp, hout'⟩
  exact ⟨inp, out, hout, rfl, rfl⟩

/-- A subset-closed module is extendible iff it coincides with the extension of its `ℝ` spec. -/
theorem IntervalModule.isExtendible_iff_eq_toBasicModule {Port : Type u}
    {M : IntervalModule Port} (hsc : M.IsSubsetClosed) :
    M.IsExtendible ↔ M = M.toBasicModule.toIntervalModule := by
  constructor
  · intro hext
    cases M with
    | mk I O s =>
      refine IntervalModule.ext rfl rfl (heq_of_eq ?_)
      funext J inpJ
      ext outJ
      constructor
      · exact hext J inpJ outJ
      · rintro ⟨inp, out, hout, rfl, rfl⟩
        exact hsc (TimeInterval.le_univ J)
          (restrictPortsFromReal TimeInterval.univ inp)
          (restrictPortsFromReal TimeInterval.univ out) hout
  · intro heq
    rw [heq]
    exact M.toBasicModule.toIntervalModule_isExtendible

/-! ### Compound Modules (Section 3 `def:comp_module` & Section 5 Interval Specification) -/

/-- A well-formed compound module over port type `Port` and submodule index type `Sub`
(Definition `def:comp_module`, `main.tex:482-513`, and interval-restricted specification,
`main.tex:1148-1159`). -/
structure CompoundModule (Port : Type u) (Sub : Type v) where
  /-- External input ports `I(M)`. -/
  inputs : Set Port
  /-- External output ports `O(M)`. -/
  outputs : Set Port
  /-- Submodule specifications `S ∈ S_M`. -/
  sub : Sub → IntervalModule Port
  /-- Distinct submodules have disjoint output ports (single-driver discipline). -/
  outputs_disjoint : Pairwise fun s₁ s₂ ↦ Disjoint (sub s₁).outputs (sub s₂).outputs
  /-- External inputs are disjoint from submodule output ports. -/
  inputs_disjoint_outputs : ∀ s : Sub, Disjoint inputs (sub s).outputs
  /-- Every external output port is driven by some submodule. -/
  outputs_driven : ∀ p ∈ outputs, ∃ s : Sub, p ∈ (sub s).outputs
  /-- Every submodule input port is either an external input or driven by some submodule. -/
  inputs_driven : ∀ (s : Sub), ∀ p ∈ (sub s).inputs,
    p ∈ inputs ∨ ∃ s' : Sub, p ∈ (sub s').outputs

namespace CompoundModule

variable {Port : Type u} {Sub : Type v}

/-- Every output port of a compound module is an output port of a unique submodule
(first well-formedness condition of Definition `def:comp_module`, `main.tex:495-496`). -/
theorem existsUnique_output_driver (M : CompoundModule Port Sub) {p : Port} (hp : p ∈ M.outputs) :
    ∃! s : Sub, p ∈ (M.sub s).outputs := by
  obtain ⟨s, hs⟩ := M.outputs_driven p hp
  refine ⟨s, hs, fun s' hs' ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (M.outputs_disjoint hne) hs' hs

/-- Every input port of a submodule is either an external input of `M` or an output of a unique
submodule, exclusively (second well-formedness condition of Definition `def:comp_module`,
`main.tex:497-498`). -/
theorem input_driver_or_external (M : CompoundModule Port Sub) (s : Sub)
    {p : Port} (hp : p ∈ (M.sub s).inputs) :
    (p ∈ M.inputs ∧ ∀ s', p ∉ (M.sub s').outputs) ∨
      (p ∉ M.inputs ∧ ∃! s' : Sub, p ∈ (M.sub s').outputs) := by
  rcases M.inputs_driven s p hp with hExt | ⟨s', hs'⟩
  · exact Or.inl ⟨hExt, fun s' hs' ↦ Set.disjoint_left.mp (M.inputs_disjoint_outputs s') hExt hs'⟩
  · refine Or.inr ⟨fun hExt ↦ Set.disjoint_left.mp (M.inputs_disjoint_outputs s') hExt hs',
      s', hs', fun s'' hs'' ↦ ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (M.outputs_disjoint hne) hs'' hs'

/-- The interval-restricted specification of a compound module (`main.tex:1148-1159`). -/
@[expose] def toIntervalModule (M : CompoundModule Port Sub) : IntervalModule Port where
  inputs := M.inputs
  outputs := M.outputs
  spec I inpI := { outI |
    ∃ f : Port → I → Bool,
      (∀ s : Sub,
        (fun p : (M.sub s).outputs ↦ f p.1) ∈
          (M.sub s).spec I (fun p : (M.sub s).inputs ↦ f p.1)) ∧
      (∀ p : M.inputs, f p.1 = inpI p) ∧
      (∀ p : M.outputs, f p.1 = outI p) }

/-- The full-line (`ℝ`) specification of a compound module (Definition `def:comp_module`,
`main.tex:500-511`). -/
@[expose] def toBasicModule (M : CompoundModule Port Sub) : BasicModule Port :=
  M.toIntervalModule.toBasicModule

@[simp]
theorem toIntervalModule_inputs (M : CompoundModule Port Sub) :
    M.toIntervalModule.inputs = M.inputs :=
  rfl

@[simp]
theorem toIntervalModule_outputs (M : CompoundModule Port Sub) :
    M.toIntervalModule.outputs = M.outputs :=
  rfl

@[simp]
theorem toBasicModule_inputs (M : CompoundModule Port Sub) :
    M.toBasicModule.inputs = M.inputs :=
  rfl

@[simp]
theorem toBasicModule_outputs (M : CompoundModule Port Sub) :
    M.toBasicModule.outputs = M.outputs :=
  rfl

theorem mem_toIntervalModule_spec {M : CompoundModule Port Sub} {I : TimeInterval}
    {inpI : M.inputs → I → Bool} {outI : M.outputs → I → Bool} :
    outI ∈ M.toIntervalModule.spec I inpI ↔
      ∃ f : Port → I → Bool,
        (∀ s : Sub,
          (fun p : (M.sub s).outputs ↦ f p.1) ∈
            (M.sub s).spec I (fun p : (M.sub s).inputs ↦ f p.1)) ∧
        (∀ p : M.inputs, f p.1 = inpI p) ∧
        (∀ p : M.outputs, f p.1 = outI p) :=
  Iff.rfl

/-- On full time domain `ℝ`, `M.toBasicModule` coincides with Step 3 of Definition
`def:comp_module` (`main.tex:500-511`). -/
theorem mem_toBasicModule_spec {M : CompoundModule Port Sub}
    {inp : M.inputs → Signal} {out : M.outputs → Signal} :
    out ∈ M.toBasicModule.spec inp ↔
      ∃ f : Port → Signal,
        (∀ s : Sub,
          (fun p : (M.sub s).outputs ↦ f p.1) ∈
            (M.sub s).toBasicModule.spec (fun p : (M.sub s).inputs ↦ f p.1)) ∧
        (∀ p : M.inputs, f p.1 = inp p) ∧
        (∀ p : M.outputs, f p.1 = out p) := by
  constructor
  · rintro ⟨f, hsub, hinp, hout⟩
    refine ⟨fun p t ↦ f p ⟨t, TimeInterval.mem_univ t⟩, ?_, ?_, ?_⟩
    · intro s
      exact hsub s
    · intro p
      funext t
      exact congrFun (hinp p) ⟨t, TimeInterval.mem_univ t⟩
    · intro p
      funext t
      exact congrFun (hout p) ⟨t, TimeInterval.mem_univ t⟩
  · rintro ⟨f, hsub, hinp, hout⟩
    refine ⟨fun p t ↦ f p t.1, fun s ↦ hsub s, ?_, ?_⟩
    · intro p
      funext t
      exact congrFun (hinp p) t.1
    · intro p
      funext t
      exact congrFun (hout p) t.1

/-- Convenience form of `mem_toBasicModule_spec` for ambient assignments `f g : Port → Signal`. -/
theorem mem_toBasicModule_spec_fun {M : CompoundModule Port Sub} {f g : Port → Signal} :
    (fun p : M.toBasicModule.outputs ↦ g p.1) ∈
      M.toBasicModule.spec (fun p : M.toBasicModule.inputs ↦ f p.1) ↔
      ∃ w : Port → Signal,
        (∀ s : Sub,
          (fun p : (M.sub s).outputs ↦ w p.1) ∈
            (M.sub s).toBasicModule.spec (fun p : (M.sub s).inputs ↦ w p.1)) ∧
        (∀ p : M.inputs, w p.1 = f p.1) ∧
        (∀ p : M.outputs, w p.1 = g p.1) :=
  mem_toBasicModule_spec

/-- Composition preserves subset-closure: if every submodule is subset-closed, then so is the
compound module. -/
theorem toIntervalModule_isSubsetClosed (M : CompoundModule Port Sub)
    (hsub : ∀ s : Sub, (M.sub s).IsSubsetClosed) :
    M.toIntervalModule.IsSubsetClosed := by
  intro I J hIJ inpJ outJ ⟨f, hfsub, hfinp, hfout⟩
  refine ⟨fun p ↦ restrictSignal hIJ (f p), ?_, ?_, ?_⟩
  · intro s
    exact hsub s hIJ (fun p : (M.sub s).inputs ↦ f p.1)
      (fun p : (M.sub s).outputs ↦ f p.1) (hfsub s)
  · intro p
    funext t
    exact congrFun (hfinp p) ⟨t.1, hIJ t.2⟩
  · intro p
    funext t
    exact congrFun (hfout p) ⟨t.1, hIJ t.2⟩

end CompoundModule

/-! ### Self-Stabilizing Implementation (Section 5, Definition `def:selfstab`) -/

namespace IntervalModule

variable {Port : Type u}

/-- Module `M` is a `T`-stabilizing implementation of `M'` iff `T ≥ 0`, `I(M) = I(M')`,
`O(M) = O(M')`, and cutting off the first `T` time units from any feasible execution of `M` on
`[t₁, t₂]` (with `t₂ ≥ t₁ + T`) yields a feasible execution of `M'` on `[t₁ + T, t₂]`
(Definition `def:selfstab`, `main.tex:1168-1180`). -/
def IsStabilizingImpl (M M' : IntervalModule Port) (T : ℝ) : Prop :=
  ∃ hT : 0 ≤ T, M.inputs = M'.inputs ∧ M.outputs = M'.outputs ∧
    ∀ (t₁ t₂ : ℝ) (_ : t₁ + T ≤ t₂)
      (f g : Port → TimeInterval.Icc t₁ t₂ → Bool),
      (fun p : M.outputs ↦ g p.1) ∈
        M.spec (TimeInterval.Icc t₁ t₂) (fun p : M.inputs ↦ f p.1) →
      (fun p : M'.outputs ↦
        restrictSignal
          (TimeInterval.Icc_le_Icc (a₁ := t₁ + T) (b₁ := t₂) (a₂ := t₁) (b₂ := t₂)
            (le_add_of_nonneg_right hT) le_rfl) (g p.1)) ∈
        M'.spec (TimeInterval.Icc (t₁ + T) t₂)
          (fun p : M'.inputs ↦
            restrictSignal
              (TimeInterval.Icc_le_Icc (a₁ := t₁ + T) (b₁ := t₂) (a₂ := t₁) (b₂ := t₂)
                (le_add_of_nonneg_right hT) le_rfl) (f p.1))

/-- Module `M` is a self-stabilizing implementation of `M'` iff it is a `T`-stabilizing
implementation for some finite `T ≥ 0` (Definition `def:selfstab`, `main.tex:1181-1182`). -/
def IsSelfStabilizingImpl (M M' : IntervalModule Port) : Prop :=
  ∃ T : ℝ, M.IsStabilizingImpl M' T

theorem isStabilizingImpl_iff {M M' : IntervalModule Port} {T : ℝ} :
    M.IsStabilizingImpl M' T ↔
      ∃ hT : 0 ≤ T, M.inputs = M'.inputs ∧ M.outputs = M'.outputs ∧
        ∀ (t₁ t₂ : ℝ) (_ : t₁ + T ≤ t₂)
          (f g : Port → TimeInterval.Icc t₁ t₂ → Bool),
          (fun p : M.outputs ↦ g p.1) ∈
            M.spec (TimeInterval.Icc t₁ t₂) (fun p : M.inputs ↦ f p.1) →
          (fun p : M'.outputs ↦
            restrictSignal
              (TimeInterval.Icc_le_Icc (a₁ := t₁ + T) (b₁ := t₂) (a₂ := t₁) (b₂ := t₂)
                (le_add_of_nonneg_right hT) le_rfl) (g p.1)) ∈
            M'.spec (TimeInterval.Icc (t₁ + T) t₂)
              (fun p : M'.inputs ↦
                restrictSignal
                  (TimeInterval.Icc_le_Icc (a₁ := t₁ + T) (b₁ := t₂) (a₂ := t₁) (b₂ := t₂)
                    (le_add_of_nonneg_right hT) le_rfl) (f p.1)) :=
  Iff.rfl

theorem isSelfStabilizingImpl_iff {M M' : IntervalModule Port} :
    M.IsSelfStabilizingImpl M' ↔ ∃ T : ℝ, M.IsStabilizingImpl M' T :=
  Iff.rfl

/-- Increasing the stabilization time preserves `IsStabilizingImpl` when `M'` is subset-closed. -/
theorem isStabilizingImpl_mono {M M' : IntervalModule Port} {T T' : ℝ}
    (h : M.IsStabilizingImpl M' T) (hTT' : T ≤ T') (hsc' : M'.IsSubsetClosed) :
    M.IsStabilizingImpl M' T' := by
  rcases h with ⟨hT, hI, hO, hstab⟩
  refine ⟨hT.trans hTT', hI, hO, fun t₁ t₂ hle f g hfg ↦ ?_⟩
  have hle1 : t₁ + T ≤ t₂ := by linarith
  have hsub : TimeInterval.Icc (t₁ + T') t₂ ≤ TimeInterval.Icc (t₁ + T) t₂ :=
    TimeInterval.Icc_le_Icc (by linarith) le_rfl
  have hmem := hstab t₁ t₂ hle1 f g hfg
  exact hsc' hsub _ _ hmem

end IntervalModule

/-! ### Standard Timed Circuit Building Blocks -/

/-- A FIFO delay function with maximum delay `d`: continuous, strictly increasing, and satisfying
`t ≤ δ t ≤ t + d` for all `t ∈ ℝ` (`main.tex:402-407`). -/
def IsFifoDelay (d : ℝ) (δ : ℝ → ℝ) : Prop :=
  Continuous δ ∧ StrictMono δ ∧ ∀ t : ℝ, t ≤ δ t ∧ δ t ≤ t + d

theorem isFifoDelay_iff {d : ℝ} {δ : ℝ → ℝ} :
    IsFifoDelay d δ ↔ Continuous δ ∧ StrictMono δ ∧ ∀ t : ℝ, t ≤ δ t ∧ δ t ≤ t + d :=
  Iff.rfl

theorem isFifoDelay_id {d : ℝ} (hd : 0 ≤ d) : IsFifoDelay d id :=
  ⟨continuous_id, strictMono_id, fun _ ↦ ⟨le_rfl, le_add_of_nonneg_right hd⟩⟩

/-- Any FIFO delay function is surjective onto `ℝ`, hence bijective. -/
theorem IsFifoDelay.bijective {d : ℝ} {δ : ℝ → ℝ} (hδ : IsFifoDelay d δ) :
    Function.Bijective δ := by
  refine ⟨hδ.2.1.injective, fun y ↦ ?_⟩
  have h1 : δ (y - d) ≤ y := by
    have := (hδ.2.2 (y - d)).2
    linarith
  have h2 : y ≤ δ y := (hδ.2.2 y).1
  have hd : 0 ≤ d := by
    have := hδ.2.2 0
    linarith
  have hab : y - d ≤ y := by linarith
  have hy : y ∈ Set.Icc (δ (y - d)) (δ y) := ⟨h1, h2⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hδ.1.continuousOn hy
  exact ⟨x, hx⟩

/-- Order isomorphism associated with a FIFO delay function `δ`, providing its inverse `δ⁻¹`. -/
noncomputable def IsFifoDelay.orderIso {d : ℝ} {δ : ℝ → ℝ} (hδ : IsFifoDelay d δ) : ℝ ≃o ℝ :=
  { Equiv.ofBijective δ hδ.bijective with
    map_rel_iff' := fun {_ _} ↦ hδ.2.1.le_iff_le }

@[simp]
theorem IsFifoDelay.orderIso_apply {d : ℝ} {δ : ℝ → ℝ} (hδ : IsFifoDelay d δ) (t : ℝ) :
    hδ.orderIso t = δ t := by
  rfl

/-- Inverse delay bounds: `t - d ≤ δ⁻¹(t) ≤ t` for all `t ∈ ℝ`. -/
theorem IsFifoDelay.symm_bounds {d : ℝ} {δ : ℝ → ℝ} (hδ : IsFifoDelay d δ) (t : ℝ) :
    t - d ≤ hδ.orderIso.symm t ∧ hδ.orderIso.symm t ≤ t := by
  have hb := hδ.2.2 (hδ.orderIso.symm t)
  have hcancel : δ (hδ.orderIso.symm t) = t := by
    rw [← hδ.orderIso_apply]
    exact hδ.orderIso.apply_symm_apply t
  rw [hcancel] at hb
  exact ⟨by linarith, hb.1⟩

/-- `Out(t) = In(δ⁻¹(t))` for all `t` is equivalent to `Out(δ(t)) = In(t)` for all `t`. -/
theorem IsFifoDelay.apply_symm_iff {d : ℝ} {δ : ℝ → ℝ} (hδ : IsFifoDelay d δ)
    (inp out : Signal) :
    (∀ t : ℝ, out t = inp (hδ.orderIso.symm t)) ↔ (∀ t : ℝ, out (δ t) = inp t) := by
  constructor
  · intro h t
    have h1 := h (δ t)
    have hinv : hδ.orderIso.symm (δ t) = t := by
      rw [← hδ.orderIso_apply]
      exact hδ.orderIso.symm_apply_apply t
    rwa [hinv] at h1
  · intro h t
    have h1 := h (hδ.orderIso.symm t)
    have hcancel : δ (hδ.orderIso.symm t) = t := by
      rw [← hδ.orderIso_apply]
      exact hδ.orderIso.apply_symm_apply t
    rwa [hcancel] at h1

/-- Basic bounded-delay FIFO channel with maximum delay `d` (`main.tex:394-408`). -/
@[expose] def fifoChannelBasic {Port : Type u} (d : ℝ) (inPort outPort : Port) :
    BasicModule Port where
  inputs := {inPort}
  outputs := {outPort}
  spec inp := { out |
    ∃ δ : ℝ → ℝ, IsFifoDelay d δ ∧
      ∀ t : ℝ, out ⟨outPort, Set.mem_singleton outPort⟩ (δ t) =
        inp ⟨inPort, Set.mem_singleton inPort⟩ t }

/-- Interval-restricted bounded-delay FIFO channel (by extension). -/
@[expose] def fifoChannel {Port : Type u} (d : ℝ) (inPort outPort : Port) : IntervalModule Port :=
  (fifoChannelBasic d inPort outPort).toIntervalModule

/-- Basic fixed-delay channel with delay `d`: `Out(t) = In(t - d)` (`main.tex:523`, `1356`). -/
@[expose] def fixedDelayChannelBasic {Port : Type u} (d : ℝ) (inPort outPort : Port) :
    BasicModule Port where
  inputs := {inPort}
  outputs := {outPort}
  spec inp := { out |
    ∀ t : ℝ, out ⟨outPort, Set.mem_singleton outPort⟩ t =
      inp ⟨inPort, Set.mem_singleton inPort⟩ (t - d) }

/-- Interval-restricted fixed-delay channel (by extension). -/
@[expose] def fixedDelayChannel {Port : Type u} (d : ℝ) (inPort outPort : Port) :
    IntervalModule Port :=
  (fixedDelayChannelBasic d inPort outPort).toIntervalModule

/-- Characterization of interval-restricted executions of `fixedDelayChannel`. -/
theorem mem_fixedDelayChannel_spec {Port : Type u} {d : ℝ} {inPort outPort : Port}
    {I : TimeInterval}
    {inpI : ({inPort} : Set Port) → I → Bool}
    {outI : ({outPort} : Set Port) → I → Bool} :
    outI ∈ (fixedDelayChannel d inPort outPort).spec I inpI ↔
      ∀ (t : I) (htd : t.1 - d ∈ I),
        outI ⟨outPort, Set.mem_singleton outPort⟩ t =
          inpI ⟨inPort, Set.mem_singleton inPort⟩ ⟨t.1 - d, htd⟩ := by
  classical
  constructor
  · rintro ⟨inp, out, hout, rfl, rfl⟩ t htd
    exact hout t.1
  · intro h
    let inp : ({inPort} : Set Port) → Signal := fun _ t ↦
      if ht : t ∈ I then inpI ⟨inPort, Set.mem_singleton inPort⟩ ⟨t, ht⟩
      else if htd : t + d ∈ I then outI ⟨outPort, Set.mem_singleton outPort⟩ ⟨t + d, htd⟩
      else false
    let out : ({outPort} : Set Port) → Signal := fun _ t ↦
      inp ⟨inPort, Set.mem_singleton inPort⟩ (t - d)
    refine ⟨inp, out, fun _ ↦ rfl, ?_, ?_⟩
    · funext ⟨p, hp⟩ ⟨t, ht⟩
      obtain rfl : p = inPort := Set.mem_singleton_iff.mp hp
      simp only [restrictPortsFromReal, inp, ht, ↓reduceDIte]
      rfl
    · funext ⟨p, hp⟩ ⟨t, ht⟩
      obtain rfl : p = outPort := Set.mem_singleton_iff.mp hp
      simp only [restrictPortsFromReal, out, inp]
      by_cases htd : t - d ∈ I
      · simp only [htd, ↓reduceDIte]
        exact (h ⟨t, ht⟩ htd).symm
      · have htd' : t - d + d ∈ I := by simpa using ht
        simp only [htd, ↓reduceDIte, htd']
        congr 1
        exact Subtype.ext (by ring)

/-- Basic zero-time inverter: `Out(t) = !In(t)`. -/
@[expose] def inverterBasic {Port : Type u} (inPort outPort : Port) : BasicModule Port where
  inputs := {inPort}
  outputs := {outPort}
  spec inp := { out |
    ∀ t : ℝ, out ⟨outPort, Set.mem_singleton outPort⟩ t =
      !inp ⟨inPort, Set.mem_singleton inPort⟩ t }

/-- Interval-restricted zero-time inverter (by extension). -/
@[expose] def inverter {Port : Type u} (inPort outPort : Port) : IntervalModule Port :=
  (inverterBasic inPort outPort).toIntervalModule

/-- Characterization of interval-restricted executions of `inverter`. -/
theorem mem_inverter_spec {Port : Type u} {inPort outPort : Port} {I : TimeInterval}
    {inpI : ({inPort} : Set Port) → I → Bool}
    {outI : ({outPort} : Set Port) → I → Bool} :
    outI ∈ (inverter inPort outPort).spec I inpI ↔
      ∀ t : I, outI ⟨outPort, Set.mem_singleton outPort⟩ t =
        !inpI ⟨inPort, Set.mem_singleton inPort⟩ t := by
  classical
  constructor
  · rintro ⟨inp, out, hout, rfl, rfl⟩ t
    exact hout t.1
  · intro h
    let inp : ({inPort} : Set Port) → Signal := fun _ t ↦
      if ht : t ∈ I then inpI ⟨inPort, Set.mem_singleton inPort⟩ ⟨t, ht⟩ else false
    let out : ({outPort} : Set Port) → Signal := fun _ t ↦
      !inp ⟨inPort, Set.mem_singleton inPort⟩ t
    refine ⟨inp, out, fun _ ↦ rfl, ?_, ?_⟩
    · funext ⟨p, hp⟩ ⟨t, ht⟩
      obtain rfl : p = inPort := Set.mem_singleton_iff.mp hp
      simp only [restrictPortsFromReal, inp, ht, ↓reduceDIte]
      rfl
    · funext ⟨p, hp⟩ ⟨t, ht⟩
      obtain rfl : p = outPort := Set.mem_singleton_iff.mp hp
      simp only [restrictPortsFromReal, out, inp, ht, ↓reduceDIte]
      exact (h ⟨t, ht⟩).symm

/-- Basic zero-time identity buffer: `Out(t) = In(t)`. -/
@[expose] def bufferBasic {Port : Type u} (inPort outPort : Port) : BasicModule Port where
  inputs := {inPort}
  outputs := {outPort}
  spec inp := { out |
    ∀ t : ℝ, out ⟨outPort, Set.mem_singleton outPort⟩ t =
      inp ⟨inPort, Set.mem_singleton inPort⟩ t }

/-- Interval-restricted zero-time identity buffer (by extension). -/
@[expose] def buffer {Port : Type u} (inPort outPort : Port) : IntervalModule Port :=
  (bufferBasic inPort outPort).toIntervalModule

/-- Characterization of interval-restricted executions of `buffer`. -/
theorem mem_buffer_spec {Port : Type u} {inPort outPort : Port} {I : TimeInterval}
    {inpI : ({inPort} : Set Port) → I → Bool}
    {outI : ({outPort} : Set Port) → I → Bool} :
    outI ∈ (buffer inPort outPort).spec I inpI ↔
      ∀ t : I, outI ⟨outPort, Set.mem_singleton outPort⟩ t =
        inpI ⟨inPort, Set.mem_singleton inPort⟩ t := by
  classical
  constructor
  · rintro ⟨inp, out, hout, rfl, rfl⟩ t
    exact hout t.1
  · intro h
    let inp : ({inPort} : Set Port) → Signal := fun _ t ↦
      if ht : t ∈ I then inpI ⟨inPort, Set.mem_singleton inPort⟩ ⟨t, ht⟩ else false
    let out : ({outPort} : Set Port) → Signal := fun _ t ↦
      inp ⟨inPort, Set.mem_singleton inPort⟩ t
    refine ⟨inp, out, fun _ ↦ rfl, ?_, ?_⟩
    · funext ⟨p, hp⟩ ⟨t, ht⟩
      obtain rfl : p = inPort := Set.mem_singleton_iff.mp hp
      simp only [restrictPortsFromReal, inp, ht, ↓reduceDIte]
      rfl
    · funext ⟨p, hp⟩ ⟨t, ht⟩
      obtain rfl : p = outPort := Set.mem_singleton_iff.mp hp
      simp only [restrictPortsFromReal, out, inp, ht, ↓reduceDIte]
      exact (h ⟨t, ht⟩).symm

/-- Basic zero-time 2-input AND gate: `Out(t) = In₁(t) && In₂(t)`. -/
@[expose] def andGateBasic {Port : Type u} (in₁ in₂ outPort : Port) : BasicModule Port where
  inputs := {in₁, in₂}
  outputs := {outPort}
  spec inp := { out |
    ∀ t : ℝ, out ⟨outPort, Set.mem_singleton outPort⟩ t =
      (inp ⟨in₁, by simp⟩ t && inp ⟨in₂, by simp⟩ t) }

/-- Interval-restricted zero-time 2-input AND gate (by extension). -/
@[expose] def andGate {Port : Type u} (in₁ in₂ outPort : Port) : IntervalModule Port :=
  (andGateBasic in₁ in₂ outPort).toIntervalModule

/-- Characterization of interval-restricted executions of `andGate`. -/
theorem mem_andGate_spec {Port : Type u} {in₁ in₂ outPort : Port} {I : TimeInterval}
    {inpI : ({in₁, in₂} : Set Port) → I → Bool}
    {outI : ({outPort} : Set Port) → I → Bool} :
    outI ∈ (andGate in₁ in₂ outPort).spec I inpI ↔
      ∀ t : I, outI ⟨outPort, Set.mem_singleton outPort⟩ t =
        (inpI ⟨in₁, by simp⟩ t && inpI ⟨in₂, by simp⟩ t) := by
  classical
  constructor
  · rintro ⟨inp, out, hout, rfl, rfl⟩ t
    exact hout t.1
  · intro h
    let inp : ({in₁, in₂} : Set Port) → Signal := fun p t ↦
      if ht : t ∈ I then inpI p ⟨t, ht⟩ else false
    let out : ({outPort} : Set Port) → Signal := fun _ t ↦
      inp ⟨in₁, by simp⟩ t && inp ⟨in₂, by simp⟩ t
    refine ⟨inp, out, fun _ ↦ rfl, ?_, ?_⟩
    · funext p ⟨t, ht⟩
      simp [restrictPortsFromReal, inp, ht]
    · funext ⟨p, hp⟩ ⟨t, ht⟩
      obtain rfl : p = outPort := Set.mem_singleton_iff.mp hp
      simp only [restrictPortsFromReal, out, inp, ht, ↓reduceDIte]
      exact (h ⟨t, ht⟩).symm

/-- Basic zero-time 2-input OR gate: `Out(t) = In₁(t) || In₂(t)`. -/
@[expose] def orGateBasic {Port : Type u} (in₁ in₂ outPort : Port) : BasicModule Port where
  inputs := {in₁, in₂}
  outputs := {outPort}
  spec inp := { out |
    ∀ t : ℝ, out ⟨outPort, Set.mem_singleton outPort⟩ t =
      (inp ⟨in₁, by simp⟩ t || inp ⟨in₂, by simp⟩ t) }

/-- Interval-restricted zero-time 2-input OR gate (by extension). -/
@[expose] def orGate {Port : Type u} (in₁ in₂ outPort : Port) : IntervalModule Port :=
  (orGateBasic in₁ in₂ outPort).toIntervalModule

/-- Characterization of interval-restricted executions of `orGate`. -/
theorem mem_orGate_spec {Port : Type u} {in₁ in₂ outPort : Port} {I : TimeInterval}
    {inpI : ({in₁, in₂} : Set Port) → I → Bool}
    {outI : ({outPort} : Set Port) → I → Bool} :
    outI ∈ (orGate in₁ in₂ outPort).spec I inpI ↔
      ∀ t : I, outI ⟨outPort, Set.mem_singleton outPort⟩ t =
        (inpI ⟨in₁, by simp⟩ t || inpI ⟨in₂, by simp⟩ t) := by
  classical
  constructor
  · rintro ⟨inp, out, hout, rfl, rfl⟩ t
    exact hout t.1
  · intro h
    let inp : ({in₁, in₂} : Set Port) → Signal := fun p t ↦
      if ht : t ∈ I then inpI p ⟨t, ht⟩ else false
    let out : ({outPort} : Set Port) → Signal := fun _ t ↦
      inp ⟨in₁, by simp⟩ t || inp ⟨in₂, by simp⟩ t
    refine ⟨inp, out, fun _ ↦ rfl, ?_, ?_⟩
    · funext p ⟨t, ht⟩
      simp [restrictPortsFromReal, inp, ht]
    · funext ⟨p, hp⟩ ⟨t, ht⟩
      obtain rfl : p = outPort := Set.mem_singleton_iff.mp hp
      simp only [restrictPortsFromReal, out, inp, ht, ↓reduceDIte]
      exact (h ⟨t, ht⟩).symm

/-- Majority of three Booleans: `true` iff at least two inputs are `true`. -/
@[expose] def maj3 (a b c : Bool) : Bool :=
  (a && b) || (b && c) || (a && c)

@[simp]
theorem maj3_eq_of_eq_left {a b c : Bool} (h : a = b) : maj3 a b c = a := by
  cases a <;> cases b <;> cases c <;> simp_all [maj3]

@[simp]
theorem maj3_eq_of_eq_right {a b c : Bool} (h : b = c) : maj3 a b c = b := by
  cases a <;> cases b <;> cases c <;> simp_all [maj3]

@[simp]
theorem maj3_eq_of_eq_outer {a b c : Bool} (h : a = c) : maj3 a b c = a := by
  cases a <;> cases b <;> cases c <;> simp_all [maj3]

/-- Basic zero-time 1-bit half-adder: `sum(t) = xor (a t) (b t)`, `carry(t) = a t && b t`
(`main.tex:816-823`). -/
@[expose] def adder1BitBasic {Port : Type u} (a b sumPort carryPort : Port) :
    BasicModule Port where
  inputs := {a, b}
  outputs := {sumPort, carryPort}
  spec inp := { out |
    (∀ t : ℝ, out ⟨sumPort, by simp⟩ t = xor (inp ⟨a, by simp⟩ t) (inp ⟨b, by simp⟩ t)) ∧
    (∀ t : ℝ, out ⟨carryPort, by simp⟩ t = (inp ⟨a, by simp⟩ t && inp ⟨b, by simp⟩ t)) }

/-- Interval-restricted zero-time 1-bit half-adder (by extension). -/
@[expose] def adder1Bit {Port : Type u} (a b sumPort carryPort : Port) : IntervalModule Port :=
  (adder1BitBasic a b sumPort carryPort).toIntervalModule

/-- Basic zero-time 3-way 1-bit majority voter: `out(t) = maj3 (in₁ t) (in₂ t) (in₃ t)`. -/
@[expose] def majorityVoter1BitBasic {Port : Type u} (in₁ in₂ in₃ outPort : Port) :
    BasicModule Port where
  inputs := {in₁, in₂, in₃}
  outputs := {outPort}
  spec inp := { out |
    ∀ t : ℝ, out ⟨outPort, Set.mem_singleton outPort⟩ t =
      maj3 (inp ⟨in₁, by simp⟩ t) (inp ⟨in₂, by simp⟩ t) (inp ⟨in₃, by simp⟩ t) }

/-- Interval-restricted zero-time 3-way 1-bit majority voter (by extension). -/
@[expose] def majorityVoter1Bit {Port : Type u} (in₁ in₂ in₃ outPort : Port) :
    IntervalModule Port :=
  (majorityVoter1BitBasic in₁ in₂ in₃ outPort).toIntervalModule

/-- Basic zero-time 3-way 2-bit majority voter (for the 2-bit sum output of Figure 4,
`main.tex:817`). -/
@[expose] def majorityVoter2BitBasic {Port : Type u}
    (s₁ s₂ s₃ c₁ c₂ c₃ outSum outCarry : Port) : BasicModule Port where
  inputs := {s₁, s₂, s₃, c₁, c₂, c₃}
  outputs := {outSum, outCarry}
  spec inp := { out |
    (∀ t : ℝ, out ⟨outSum, by simp⟩ t =
      maj3 (inp ⟨s₁, by simp⟩ t) (inp ⟨s₂, by simp⟩ t) (inp ⟨s₃, by simp⟩ t)) ∧
    (∀ t : ℝ, out ⟨outCarry, by simp⟩ t =
      maj3 (inp ⟨c₁, by simp⟩ t) (inp ⟨c₂, by simp⟩ t) (inp ⟨c₃, by simp⟩ t)) }

/-- Interval-restricted zero-time 3-way 2-bit majority voter (by extension). -/
@[expose] def majorityVoter2Bit {Port : Type u}
    (s₁ s₂ s₃ c₁ c₂ c₃ outSum outCarry : Port) : IntervalModule Port :=
  (majorityVoter2BitBasic s₁ s₂ s₃ c₁ c₂ c₃ outSum outCarry).toIntervalModule

@[simp]
theorem fifoChannelBasic_inputs {Port : Type u} (d : ℝ) (inPort outPort : Port) :
    (fifoChannelBasic d inPort outPort).inputs = {inPort} :=
  rfl

@[simp]
theorem fifoChannelBasic_outputs {Port : Type u} (d : ℝ) (inPort outPort : Port) :
    (fifoChannelBasic d inPort outPort).outputs = {outPort} :=
  rfl

@[simp]
theorem fifoChannel_inputs {Port : Type u} (d : ℝ) (inPort outPort : Port) :
    (fifoChannel d inPort outPort).inputs = {inPort} :=
  rfl

@[simp]
theorem fifoChannel_outputs {Port : Type u} (d : ℝ) (inPort outPort : Port) :
    (fifoChannel d inPort outPort).outputs = {outPort} :=
  rfl

@[simp]
theorem fixedDelayChannelBasic_inputs {Port : Type u} (d : ℝ) (inPort outPort : Port) :
    (fixedDelayChannelBasic d inPort outPort).inputs = {inPort} :=
  rfl

@[simp]
theorem fixedDelayChannelBasic_outputs {Port : Type u} (d : ℝ) (inPort outPort : Port) :
    (fixedDelayChannelBasic d inPort outPort).outputs = {outPort} :=
  rfl

@[simp]
theorem fixedDelayChannel_inputs {Port : Type u} (d : ℝ) (inPort outPort : Port) :
    (fixedDelayChannel d inPort outPort).inputs = {inPort} :=
  rfl

@[simp]
theorem fixedDelayChannel_outputs {Port : Type u} (d : ℝ) (inPort outPort : Port) :
    (fixedDelayChannel d inPort outPort).outputs = {outPort} :=
  rfl

@[simp]
theorem inverterBasic_inputs {Port : Type u} (inPort outPort : Port) :
    (inverterBasic inPort outPort).inputs = {inPort} :=
  rfl

@[simp]
theorem inverterBasic_outputs {Port : Type u} (inPort outPort : Port) :
    (inverterBasic inPort outPort).outputs = {outPort} :=
  rfl

@[simp]
theorem inverter_inputs {Port : Type u} (inPort outPort : Port) :
    (inverter inPort outPort).inputs = {inPort} :=
  rfl

@[simp]
theorem inverter_outputs {Port : Type u} (inPort outPort : Port) :
    (inverter inPort outPort).outputs = {outPort} :=
  rfl

@[simp]
theorem bufferBasic_inputs {Port : Type u} (inPort outPort : Port) :
    (bufferBasic inPort outPort).inputs = {inPort} :=
  rfl

@[simp]
theorem bufferBasic_outputs {Port : Type u} (inPort outPort : Port) :
    (bufferBasic inPort outPort).outputs = {outPort} :=
  rfl

@[simp]
theorem buffer_inputs {Port : Type u} (inPort outPort : Port) :
    (buffer inPort outPort).inputs = {inPort} :=
  rfl

@[simp]
theorem buffer_outputs {Port : Type u} (inPort outPort : Port) :
    (buffer inPort outPort).outputs = {outPort} :=
  rfl

@[simp]
theorem andGateBasic_inputs {Port : Type u} (in₁ in₂ outPort : Port) :
    (andGateBasic in₁ in₂ outPort).inputs = {in₁, in₂} :=
  rfl

@[simp]
theorem andGateBasic_outputs {Port : Type u} (in₁ in₂ outPort : Port) :
    (andGateBasic in₁ in₂ outPort).outputs = {outPort} :=
  rfl

@[simp]
theorem andGate_inputs {Port : Type u} (in₁ in₂ outPort : Port) :
    (andGate in₁ in₂ outPort).inputs = {in₁, in₂} :=
  rfl

@[simp]
theorem andGate_outputs {Port : Type u} (in₁ in₂ outPort : Port) :
    (andGate in₁ in₂ outPort).outputs = {outPort} :=
  rfl

@[simp]
theorem orGateBasic_inputs {Port : Type u} (in₁ in₂ outPort : Port) :
    (orGateBasic in₁ in₂ outPort).inputs = {in₁, in₂} :=
  rfl

@[simp]
theorem orGateBasic_outputs {Port : Type u} (in₁ in₂ outPort : Port) :
    (orGateBasic in₁ in₂ outPort).outputs = {outPort} :=
  rfl

@[simp]
theorem orGate_inputs {Port : Type u} (in₁ in₂ outPort : Port) :
    (orGate in₁ in₂ outPort).inputs = {in₁, in₂} :=
  rfl

@[simp]
theorem orGate_outputs {Port : Type u} (in₁ in₂ outPort : Port) :
    (orGate in₁ in₂ outPort).outputs = {outPort} :=
  rfl

@[simp]
theorem adder1BitBasic_inputs {Port : Type u} (a b sumPort carryPort : Port) :
    (adder1BitBasic a b sumPort carryPort).inputs = {a, b} :=
  rfl

@[simp]
theorem adder1BitBasic_outputs {Port : Type u} (a b sumPort carryPort : Port) :
    (adder1BitBasic a b sumPort carryPort).outputs = {sumPort, carryPort} :=
  rfl

@[simp]
theorem adder1Bit_inputs {Port : Type u} (a b sumPort carryPort : Port) :
    (adder1Bit a b sumPort carryPort).inputs = {a, b} :=
  rfl

@[simp]
theorem adder1Bit_outputs {Port : Type u} (a b sumPort carryPort : Port) :
    (adder1Bit a b sumPort carryPort).outputs = {sumPort, carryPort} :=
  rfl

@[simp]
theorem majorityVoter1BitBasic_inputs {Port : Type u} (in₁ in₂ in₃ outPort : Port) :
    (majorityVoter1BitBasic in₁ in₂ in₃ outPort).inputs = {in₁, in₂, in₃} :=
  rfl

@[simp]
theorem majorityVoter1BitBasic_outputs {Port : Type u} (in₁ in₂ in₃ outPort : Port) :
    (majorityVoter1BitBasic in₁ in₂ in₃ outPort).outputs = {outPort} :=
  rfl

@[simp]
theorem majorityVoter1Bit_inputs {Port : Type u} (in₁ in₂ in₃ outPort : Port) :
    (majorityVoter1Bit in₁ in₂ in₃ outPort).inputs = {in₁, in₂, in₃} :=
  rfl

@[simp]
theorem majorityVoter1Bit_outputs {Port : Type u} (in₁ in₂ in₃ outPort : Port) :
    (majorityVoter1Bit in₁ in₂ in₃ outPort).outputs = {outPort} :=
  rfl

@[simp]
theorem majorityVoter2BitBasic_inputs {Port : Type u}
    (s₁ s₂ s₃ c₁ c₂ c₃ outSum outCarry : Port) :
    (majorityVoter2BitBasic s₁ s₂ s₃ c₁ c₂ c₃ outSum outCarry).inputs =
      {s₁, s₂, s₃, c₁, c₂, c₃} :=
  rfl

@[simp]
theorem majorityVoter2BitBasic_outputs {Port : Type u}
    (s₁ s₂ s₃ c₁ c₂ c₃ outSum outCarry : Port) :
    (majorityVoter2BitBasic s₁ s₂ s₃ c₁ c₂ c₃ outSum outCarry).outputs = {outSum, outCarry} :=
  rfl

@[simp]
theorem majorityVoter2Bit_inputs {Port : Type u}
    (s₁ s₂ s₃ c₁ c₂ c₃ outSum outCarry : Port) :
    (majorityVoter2Bit s₁ s₂ s₃ c₁ c₂ c₃ outSum outCarry).inputs = {s₁, s₂, s₃, c₁, c₂, c₃} :=
  rfl

@[simp]
theorem majorityVoter2Bit_outputs {Port : Type u}
    (s₁ s₂ s₃ c₁ c₂ c₃ outSum outCarry : Port) :
    (majorityVoter2Bit s₁ s₂ s₃ c₁ c₂ c₃ outSum outCarry).outputs = {outSum, outCarry} :=
  rfl

/-- `andGate`'s full-line basic specification is causal. -/
theorem andGate_toBasicModule_isCausal {Port : Type u} (in₁ in₂ outPort : Port) :
    (andGate in₁ in₂ outPort).toBasicModule.IsCausal := by
  rw [andGate, BasicModule.toIntervalModule_toBasicModule]
  refine BasicModule.isCausal_iff.mpr fun t inp₁ inp₂ hag out₁ hout₁ ↦ ?_
  refine ⟨fun _ s ↦ inp₂ ⟨in₁, by simp⟩ s && inp₂ ⟨in₂, by simp⟩ s, fun _ ↦ rfl, ?_⟩
  intro ⟨port, hport⟩ s hs
  obtain rfl : port = outPort := Set.mem_singleton_iff.mp hport
  exact (hout₁ s).trans (congrArg₂ (· && ·) (hag ⟨in₁, by simp⟩ s hs) (hag ⟨in₂, by simp⟩ s hs))

/-- `andGate`'s full-line basic specification is time-shift invariant. -/
theorem andGate_toBasicModule_isTimeInvariant {Port : Type u} (in₁ in₂ outPort : Port) :
    (andGate in₁ in₂ outPort).toBasicModule.IsTimeInvariant := by
  rw [andGate, BasicModule.toIntervalModule_toBasicModule]
  exact BasicModule.isTimeInvariant_iff.mpr fun Δ _ _ hout t ↦ hout (t + Δ)

end Papers.arxiv_2208_08147
