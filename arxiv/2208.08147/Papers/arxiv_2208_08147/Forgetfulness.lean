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

public import Cslib.Foundations.Relation.Defs
public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2208_08147.Defs
public import Papers.arxiv_2208_08147.PermanentFaults

import CslibFrontier.Foundations.Relation.Acyclic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Forgetfulness, Feedback-Free Composition, and Self-Stabilization

This module formalizes Section 6 (Part 1, `main.tex:1201-1303`) of M. Függer, C. Lenzen, and
U. Schmid, *On Specifications and Proofs of Timed Circuits* (`arXiv:2208.08147`).

## Main definitions

* `Papers.arxiv_2208_08147.IntervalModule.IsForgetful`: `F`-forgetfulness of a module
  (Definition `def:forgetfulness`, `main.tex:1220-1238`).
* `Papers.arxiv_2208_08147.CompoundModule.circuitGraph` and `CompoundModule.IsFeedbackFree`:
  The circuit digraph `G_M` (`Mathlib.Combinatorics.Digraph.Basic`) and feedback-freeness
  (`Cslib.Foundations.Relation.Defs` `Relation.Acyclic`, Definition `def:feedbackfree`,
  `main.tex:1247-1255`).
* `Papers.arxiv_2208_08147.maxPathWeight`: Maximum sum of submodule forgetfulness bounds over
  directed paths (`CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity` `Digraph.IsDipath`)
  in `G_M`.

## Main results

* `Papers.arxiv_2208_08147.fifoChannel_isForgetful`: A FIFO channel with maximum delay `d ≥ 0`
  is `d`-forgetful (`main.tex:1242-1245`).
* `Papers.arxiv_2208_08147.theorem_forgetful`: Theorem `theorem:forgetful` (`main.tex:1260-1269`,
  citing `[dolev14, Theorem 3.7]`): a finite feedback-free compound module of `F_S`-forgetful
  subset-closed submodules is `(maxPathWeight M.circuitGraph F)`-forgetful.
* `Papers.arxiv_2208_08147.cor_selfStabilizing_of_forgetful`: Corollary `cor:s`
  (`main.tex:1279-1291`): a finite feedback-free compound module implementing `M'` on `ℝ` is a
  self-stabilizing implementation of `M'`.
* `Papers.arxiv_2208_08147.ftAdderCompound_isSelfStabilizing`: Application to the Figure 4
  1-bit adder (`main.tex:1194-1197`).
-/

public section

namespace Papers.arxiv_2208_08147

universe u v

/-! ### Forgetfulness (Definition `def:forgetfulness`, `main.tex:1220-1238`) -/

namespace IntervalModule

variable {Port : Type u}

/-- For `F ≥ 0`, module `M` is `F`-forgetful iff any interval-restricted execution on `[t₁, t₂]`
with `t₂ ≥ t₁ + F` and any full-line input extension `inp'` agreeing with `inpI` on `[t₁, t₂]`
admit a full-line feasible output `out' ∈ φ_M(inp')` agreeing with `outI` on `[t₁ + F, t₂]`
(Definition `def:forgetfulness`, `main.tex:1220-1238`). -/
def IsForgetful (M : IntervalModule Port) (F : ℝ) : Prop :=
  ∃ hF : 0 ≤ F,
    ∀ (t₁ t₂ : ℝ) (_ : t₁ + F ≤ t₂)
      (inpI : M.inputs → TimeInterval.Icc t₁ t₂ → Bool)
      (outI : M.outputs → TimeInterval.Icc t₁ t₂ → Bool),
      outI ∈ M.spec (TimeInterval.Icc t₁ t₂) inpI →
      ∀ inp' : M.inputs → Signal,
        restrictPortsFromReal (TimeInterval.Icc t₁ t₂) inp' = inpI →
        ∃ out' ∈ M.toBasicModule.spec inp',
          restrictPortsFromReal (TimeInterval.Icc (t₁ + F) t₂) out' =
            restrictPortSignals
              (TimeInterval.Icc_le_Icc (a₁ := t₁ + F) (b₁ := t₂) (a₂ := t₁) (b₂ := t₂)
                (le_add_of_nonneg_right hF) le_rfl) outI

theorem isForgetful_iff {M : IntervalModule Port} {F : ℝ} :
    M.IsForgetful F ↔
      ∃ hF : 0 ≤ F,
        ∀ (t₁ t₂ : ℝ) (_ : t₁ + F ≤ t₂)
          (inpI : M.inputs → TimeInterval.Icc t₁ t₂ → Bool)
          (outI : M.outputs → TimeInterval.Icc t₁ t₂ → Bool),
          outI ∈ M.spec (TimeInterval.Icc t₁ t₂) inpI →
          ∀ inp' : M.inputs → Signal,
            restrictPortsFromReal (TimeInterval.Icc t₁ t₂) inp' = inpI →
            ∃ out' ∈ M.toBasicModule.spec inp',
              restrictPortsFromReal (TimeInterval.Icc (t₁ + F) t₂) out' =
                restrictPortSignals
                  (TimeInterval.Icc_le_Icc (a₁ := t₁ + F) (b₁ := t₂) (a₂ := t₁) (b₂ := t₂)
                    (le_add_of_nonneg_right hF) le_rfl) outI :=
  Iff.rfl

theorem IsForgetful.nonneg {M : IntervalModule Port} {F : ℝ} (h : M.IsForgetful F) : 0 ≤ F :=
  h.1

/-- Monotonicity of forgetfulness: an `F`-forgetful module is `F'`-forgetful for every `F' ≥ F`. -/
theorem IsForgetful.mono {M : IntervalModule Port} {F F' : ℝ}
    (h : M.IsForgetful F) (hFF' : F ≤ F') : M.IsForgetful F' := by
  rcases h with ⟨hF, hfor⟩
  refine ⟨hF.trans hFF', fun t₁ t₂ hle inpI outI houtI inp' hinp' ↦ ?_⟩
  obtain ⟨out', hout', hag⟩ := hfor t₁ t₂ (by linarith) inpI outI houtI inp' hinp'
  refine ⟨out', hout', ?_⟩
  funext p ⟨t, ht⟩
  have ht' : t ∈ TimeInterval.Icc (t₁ + F) t₂ :=
    TimeInterval.mem_Icc.mpr ⟨by linarith [(TimeInterval.mem_Icc.mp ht).1],
      (TimeInterval.mem_Icc.mp ht).2⟩
  exact congrFun (congrFun hag p) ⟨t, ht'⟩

end IntervalModule

/-! ### Forgetfulness of Standard Building Blocks -/

/-- Any basic module with no input ports, lifted by extension, is `0`-forgetful. -/
theorem isForgetful_zero_of_empty_inputs {Port : Type u} (M : BasicModule Port)
    (hI : M.inputs = ∅) : M.toIntervalModule.IsForgetful 0 := by
  refine ⟨le_rfl, fun t₁ t₂ _ inpI outI ⟨inp, out, hout, _, houtI⟩ inp' _ ↦ ?_⟩
  have hinp_eq : inp' = inp := by
    funext ⟨p, hp⟩
    have hp' : p ∈ M.inputs := hp
    rw [hI] at hp'
    exact hp'.elim
  refine ⟨out, ?_, ?_⟩
  · rw [hinp_eq]
    exact BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr hout
  · funext p ⟨t, ht⟩
    have ht' : t ∈ TimeInterval.Icc t₁ t₂ := by simpa using ht
    exact congrFun (congrFun houtI p) ⟨t, ht'⟩

/-- Example (`main.tex:1242-1245`): A FIFO channel with maximum delay `d ≥ 0` is `d`-forgetful. -/
theorem fifoChannel_isForgetful {Port : Type u} {d : ℝ} (hd : 0 ≤ d) (inPort outPort : Port) :
    (fifoChannel d inPort outPort).IsForgetful d := by
  refine ⟨hd, fun t₁ t₂ _ inpI outI houtI inp' hinp' ↦ ?_⟩
  obtain ⟨inp₀, out₀, ⟨δ, hδ, hmap⟩, hinp₀, hout₀⟩ := houtI
  let out' : ({outPort} : Set Port) → Signal := fun _ t ↦
    inp' ⟨inPort, Set.mem_singleton inPort⟩ (hδ.orderIso.symm t)
  refine ⟨out', ?_, ?_⟩
  · apply BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr
    refine ⟨δ, hδ, fun t ↦ ?_⟩
    exact (hδ.apply_symm_iff (inp' ⟨inPort, Set.mem_singleton inPort⟩)
      (out' ⟨outPort, Set.mem_singleton outPort⟩)).mp (fun _ ↦ rfl) t
  · funext ⟨p, hp⟩ ⟨t, ht⟩
    obtain rfl : p = outPort := Set.mem_singleton_iff.mp hp
    have hb := hδ.symm_bounds t
    have ht' := TimeInterval.mem_Icc.mp ht
    have hsI : hδ.orderIso.symm t ∈ TimeInterval.Icc t₁ t₂ :=
      TimeInterval.mem_Icc.mpr ⟨by linarith [ht'.1, hb.1], by linarith [ht'.2, hb.2]⟩
    have htI : t ∈ TimeInterval.Icc t₁ t₂ :=
      TimeInterval.mem_Icc.mpr ⟨by linarith [ht'.1], ht'.2⟩
    have h1 : inp' ⟨inPort, Set.mem_singleton inPort⟩ (hδ.orderIso.symm t) =
        inp₀ ⟨inPort, Set.mem_singleton inPort⟩ (hδ.orderIso.symm t) := by
      have ha := congrFun (congrFun hinp' ⟨inPort, Set.mem_singleton inPort⟩)
        ⟨hδ.orderIso.symm t, hsI⟩
      have hb' := congrFun (congrFun hinp₀ ⟨inPort, Set.mem_singleton inPort⟩)
        ⟨hδ.orderIso.symm t, hsI⟩
      exact ha.trans hb'.symm
    have h2 : out₀ ⟨p, Set.mem_singleton p⟩ t =
        inp₀ ⟨inPort, Set.mem_singleton inPort⟩ (hδ.orderIso.symm t) :=
      (hδ.apply_symm_iff (inp₀ ⟨inPort, Set.mem_singleton inPort⟩)
        (out₀ ⟨p, Set.mem_singleton p⟩)).mpr hmap t
    have h3 := congrFun (congrFun hout₀ ⟨p, Set.mem_singleton p⟩) ⟨t, htI⟩
    change out' ⟨p, Set.mem_singleton p⟩ t = outI ⟨p, Set.mem_singleton p⟩ ⟨t, htI⟩
    calc
      out' ⟨p, Set.mem_singleton p⟩ t
          = inp' ⟨inPort, Set.mem_singleton inPort⟩ (hδ.orderIso.symm t) := rfl
      _ = inp₀ ⟨inPort, Set.mem_singleton inPort⟩ (hδ.orderIso.symm t) := h1
      _ = out₀ ⟨p, Set.mem_singleton p⟩ t := h2.symm
      _ = outI ⟨p, Set.mem_singleton p⟩ ⟨t, htI⟩ := h3

/-- A fixed delay channel with delay `d ≥ 0` is `d`-forgetful. -/
theorem fixedDelayChannel_isForgetful {Port : Type u} {d : ℝ} (hd : 0 ≤ d)
    (inPort outPort : Port) :
    (fixedDelayChannel d inPort outPort).IsForgetful d := by
  refine ⟨hd, fun t₁ t₂ _ inpI outI houtI inp' hinp' ↦ ?_⟩
  have hchar := mem_fixedDelayChannel_spec.mp houtI
  let out' : ({outPort} : Set Port) → Signal := fun _ t ↦
    inp' ⟨inPort, Set.mem_singleton inPort⟩ (t - d)
  refine ⟨out', BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr (fun _ ↦ rfl), ?_⟩
  funext ⟨p, hp⟩ ⟨t, ht⟩
  obtain rfl : p = outPort := Set.mem_singleton_iff.mp hp
  have ht' := TimeInterval.mem_Icc.mp ht
  have htI : t ∈ TimeInterval.Icc t₁ t₂ :=
    TimeInterval.mem_Icc.mpr ⟨by linarith [ht'.1], ht'.2⟩
  have htdI : t - d ∈ TimeInterval.Icc t₁ t₂ :=
    TimeInterval.mem_Icc.mpr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have h1 := congrFun (congrFun hinp' ⟨inPort, Set.mem_singleton inPort⟩) ⟨t - d, htdI⟩
  have h2 := hchar ⟨t, htI⟩ htdI
  exact h1.trans h2.symm

/-- Memoryless zero-time 2-input AND gate is `0`-forgetful. -/
theorem andGate_isForgetful_zero {Port : Type u} (in₁ in₂ outPort : Port) :
    (andGate in₁ in₂ outPort).IsForgetful 0 := by
  refine ⟨le_rfl, fun t₁ t₂ _ inpI outI houtI inp' hinp' ↦ ?_⟩
  have hchar := mem_andGate_spec.mp houtI
  let out' : ({outPort} : Set Port) → Signal := fun _ t ↦
    inp' ⟨in₁, by simp⟩ t && inp' ⟨in₂, by simp⟩ t
  refine ⟨out', BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr (fun _ ↦ rfl), ?_⟩
  funext ⟨p, hp⟩ ⟨t, ht⟩
  obtain rfl : p = outPort := Set.mem_singleton_iff.mp hp
  have htI : t ∈ TimeInterval.Icc t₁ t₂ := by simpa using ht
  have h1 := congrFun (congrFun hinp' ⟨in₁, by simp⟩) ⟨t, htI⟩
  have h2 := congrFun (congrFun hinp' ⟨in₂, by simp⟩) ⟨t, htI⟩
  change (inp' ⟨in₁, by simp⟩ t && inp' ⟨in₂, by simp⟩ t) =
    outI ⟨p, Set.mem_singleton p⟩ ⟨t, htI⟩
  exact (congrArg₂ (· && ·) h1 h2).trans (hchar ⟨t, htI⟩).symm

/-- Memoryless zero-time identity buffer is `0`-forgetful. -/
theorem buffer_isForgetful_zero {Port : Type u} (inPort outPort : Port) :
    (buffer inPort outPort).IsForgetful 0 := by
  refine ⟨le_rfl, fun t₁ t₂ _ inpI outI houtI inp' hinp' ↦ ?_⟩
  have hchar := mem_buffer_spec.mp houtI
  let out' : ({outPort} : Set Port) → Signal := fun _ t ↦
    inp' ⟨inPort, Set.mem_singleton inPort⟩ t
  refine ⟨out', BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr (fun _ ↦ rfl), ?_⟩
  funext ⟨p, hp⟩ ⟨t, ht⟩
  obtain rfl : p = outPort := Set.mem_singleton_iff.mp hp
  have htI : t ∈ TimeInterval.Icc t₁ t₂ := by simpa using ht
  have h1 := congrFun (congrFun hinp' ⟨inPort, Set.mem_singleton inPort⟩) ⟨t, htI⟩
  exact h1.trans (hchar ⟨t, htI⟩).symm

/-- Memoryless zero-time 1-bit half-adder (with distinct output ports) is `0`-forgetful. -/
theorem adder1Bit_isForgetful_zero {Port : Type u} {a b sumPort carryPort : Port}
    (hne : sumPort ≠ carryPort) :
    (adder1Bit a b sumPort carryPort).IsForgetful 0 := by
  classical
  refine ⟨le_rfl, fun t₁ t₂ _ inpI outI houtI inp' hinp' ↦ ?_⟩
  obtain ⟨inp₀, out₀, ⟨hs₀, hc₀⟩, hinp₀, hout₀⟩ := houtI
  let out' : ({sumPort, carryPort} : Set Port) → Signal := fun p t ↦
    if p.1 = sumPort then xor (inp' ⟨a, by simp⟩ t) (inp' ⟨b, by simp⟩ t)
    else inp' ⟨a, by simp⟩ t && inp' ⟨b, by simp⟩ t
  refine ⟨out', ?_, ?_⟩
  · apply BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr
    exact ⟨fun t ↦ by simp [out'], fun t ↦ by simp [out', Ne.symm hne]⟩
  · funext ⟨p, hp⟩ ⟨t, ht⟩
    have htI : t ∈ TimeInterval.Icc t₁ t₂ := by simpa using ht
    have hA : inp' ⟨a, by simp⟩ t = inp₀ ⟨a, by simp⟩ t :=
      (congrFun (congrFun hinp' ⟨a, by simp⟩) ⟨t, htI⟩).trans
        (congrFun (congrFun hinp₀ ⟨a, by simp⟩) ⟨t, htI⟩).symm
    have hB : inp' ⟨b, by simp⟩ t = inp₀ ⟨b, by simp⟩ t :=
      (congrFun (congrFun hinp' ⟨b, by simp⟩) ⟨t, htI⟩).trans
        (congrFun (congrFun hinp₀ ⟨b, by simp⟩) ⟨t, htI⟩).symm
    rcases hp with rfl | rfl
    · have h0 := congrFun (congrFun hout₀ ⟨p, by simp⟩) ⟨t, htI⟩
      change out' ⟨p, by simp⟩ t = outI ⟨p, by simp⟩ ⟨t, htI⟩
      simp only [out', ↓reduceIte, hA, hB]
      exact (hs₀ t).symm.trans h0
    · have h0 := congrFun (congrFun hout₀ ⟨p, by simp⟩) ⟨t, htI⟩
      change out' ⟨p, by simp⟩ t = outI ⟨p, by simp⟩ ⟨t, htI⟩
      simp only [out', Ne.symm hne, ↓reduceIte, hA, hB]
      exact (hc₀ t).symm.trans h0

/-- Memoryless zero-time 3-way 2-bit majority voter (with distinct output ports) is
`0`-forgetful. -/
theorem majorityVoter2Bit_isForgetful_zero {Port : Type u}
    {s₁ s₂ s₃ c₁ c₂ c₃ outSum outCarry : Port} (hne : outSum ≠ outCarry) :
    (majorityVoter2Bit s₁ s₂ s₃ c₁ c₂ c₃ outSum outCarry).IsForgetful 0 := by
  classical
  refine ⟨le_rfl, fun t₁ t₂ _ inpI outI houtI inp' hinp' ↦ ?_⟩
  obtain ⟨inp₀, out₀, ⟨hs₀, hc₀⟩, hinp₀, hout₀⟩ := houtI
  let out' : ({outSum, outCarry} : Set Port) → Signal := fun p t ↦
    if p.1 = outSum then
      maj3 (inp' ⟨s₁, by simp⟩ t) (inp' ⟨s₂, by simp⟩ t) (inp' ⟨s₃, by simp⟩ t)
    else
      maj3 (inp' ⟨c₁, by simp⟩ t) (inp' ⟨c₂, by simp⟩ t) (inp' ⟨c₃, by simp⟩ t)
  refine ⟨out', ?_, ?_⟩
  · apply BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr
    exact ⟨fun t ↦ by simp [out'], fun t ↦ by simp [out', Ne.symm hne]⟩
  · funext ⟨p, hp⟩ ⟨t, ht⟩
    have htI : t ∈ TimeInterval.Icc t₁ t₂ := by simpa using ht
    have hq : ∀ (q : Port) (hq : q ∈ ({s₁, s₂, s₃, c₁, c₂, c₃} : Set Port)),
        inp' ⟨q, hq⟩ t = inp₀ ⟨q, hq⟩ t := fun q hq ↦
      (congrFun (congrFun hinp' ⟨q, hq⟩) ⟨t, htI⟩).trans
        (congrFun (congrFun hinp₀ ⟨q, hq⟩) ⟨t, htI⟩).symm
    rcases hp with rfl | rfl
    · have h0 := congrFun (congrFun hout₀ ⟨p, by simp⟩) ⟨t, htI⟩
      change out' ⟨p, by simp⟩ t = outI ⟨p, by simp⟩ ⟨t, htI⟩
      simp only [out', ↓reduceIte, hq s₁ (by simp), hq s₂ (by simp), hq s₃ (by simp)]
      exact (hs₀ t).symm.trans h0
    · have h0 := congrFun (congrFun hout₀ ⟨p, by simp⟩) ⟨t, htI⟩
      change out' ⟨p, by simp⟩ t = outI ⟨p, by simp⟩ ⟨t, htI⟩
      simp only [out', Ne.symm hne, ↓reduceIte, hq c₁ (by simp), hq c₂ (by simp), hq c₃ (by simp)]
      exact (hc₀ t).symm.trans h0

/-! ### Circuit Graph, Feedback-Freeness, and Weighted Paths (`def:feedbackfree`) -/

namespace CompoundModule

variable {Port : Type u} {Sub : Type v}

/-- The circuit digraph `G_M` of a compound module `M`: vertices are submodules `Sub`, and there
is a directed arc `s → s'` iff some output port of `s` is an input port of `s'`
(Definition `def:feedbackfree`, `main.tex:1248-1252`). -/
def circuitGraph (M : CompoundModule Port Sub) : Digraph Sub where
  Adj s s' := ∃ p : Port, p ∈ (M.sub s).outputs ∧ p ∈ (M.sub s').inputs

theorem circuitGraph_adj_iff (M : CompoundModule Port Sub) {s s' : Sub} :
    M.circuitGraph.Adj s s' ↔ ∃ p : Port, p ∈ (M.sub s).outputs ∧ p ∈ (M.sub s').inputs :=
  Iff.rfl

/-- A compound module `M` is feedback-free iff all its submodules are forgetful and its circuit
digraph `G_M` is acyclic (Definition `def:feedbackfree`, `main.tex:1253-1254`). -/
def IsFeedbackFree (M : CompoundModule Port Sub) : Prop :=
  (∀ s : Sub, ∃ F : ℝ, (M.sub s).IsForgetful F) ∧ Relation.Acyclic M.circuitGraph.Adj

theorem isFeedbackFree_iff (M : CompoundModule Port Sub) :
    M.IsFeedbackFree ↔
      (∀ s : Sub, ∃ F : ℝ, (M.sub s).IsForgetful F) ∧ Relation.Acyclic M.circuitGraph.Adj :=
  Iff.rfl

end CompoundModule

/-- Sum of vertex weights `F` along a path `p : List V`. -/
def pathWeight {V : Type v} (F : V → ℝ) (p : List V) : ℝ :=
  (p.map F).sum

/-- The set of total weights of all simple directed paths (`Digraph.IsDipath`) in `G`. -/
def dipathWeights {V : Type v} (G : Digraph V) (F : V → ℝ) : Set ℝ :=
  { w | ∃ (s t : V) (p : List V), G.IsDipath s t p ∧ pathWeight F p = w }

/-- The set of total weights of all simple directed paths in `G` ending at vertex `v`. -/
def dipathWeightsEndingAt {V : Type v} (G : Digraph V) (F : V → ℝ) (v : V) : Set ℝ :=
  { w | ∃ (s : V) (p : List V), G.IsDipath s v p ∧ pathWeight F p = w }

/-- Maximum total weight of a directed path in `G` (matching `max_{(S_1,...,S_k) ∈ P} ∑ F_{S_i}`
in Theorem `theorem:forgetful`, `main.tex:1267`). -/
noncomputable def maxPathWeight {V : Type v} (G : Digraph V) (F : V → ℝ) : ℝ :=
  sSup (dipathWeights G F)

/-- Maximum total weight of a directed path in `G` ending at `v`. -/
noncomputable def maxPathWeightEndingAt {V : Type v} (G : Digraph V) (F : V → ℝ) (v : V) : ℝ :=
  sSup (dipathWeightsEndingAt G F v)

private theorem isDipath_singleton {V : Type v} (G : Digraph V) (v : V) :
    G.IsDipath v v [v] :=
  ⟨List.nodup_singleton v, rfl, rfl, List.isChain_singleton v⟩

private theorem reflTransGen_of_isChain_mem_getLast {V : Type v} {r : V → V → Prop} :
    ∀ {p : List V} {u v : V}, p.IsChain r → v ∈ p → p.getLast? = some u →
      Relation.ReflTransGen r v u
  | [], _, _, _, hv, _ => (List.not_mem_nil hv).elim
  | [x], u, v, _, hv, hlast => by
    simp only [List.mem_singleton] at hv
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hv; subst hlast
    exact Relation.ReflTransGen.refl
  | x :: y :: rest, u, v, hch, hv, hlast => by
    rw [List.isChain_cons_cons] at hch
    have hlast' : (y :: rest).getLast? = some u := by simpa using hlast
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact Relation.ReflTransGen.head hch.1
        (reflTransGen_of_isChain_mem_getLast hch.2 List.mem_cons_self hlast')
    · exact reflTransGen_of_isChain_mem_getLast hch.2 hv' hlast'

private theorem isDipath_append_singleton {V : Type v} {G : Digraph V}
    (hacyc : Relation.Acyclic G.Adj) {s u v : V} {p : List V}
    (hp : G.IsDipath s u p) (huv : G.Adj u v) :
    G.IsDipath s v (p ++ [v]) := by
  rcases hp with ⟨hnodup, hhead, hlast, hchain⟩
  have hv_not_mem : v ∉ p := by
    intro hmem
    have hreach : Relation.ReflTransGen G.Adj v u :=
      reflTransGen_of_isChain_mem_getLast hchain hmem hlast
    have hcyc : Relation.TransGen G.Adj v v :=
      Relation.TransGen.tail'_iff.mpr ⟨u, hreach, huv⟩
    exact hacyc.irrefl v hcyc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨hnodup, List.nodup_singleton v, fun a ha b hb hab ↦ by
      simp only [List.mem_singleton] at hb
      subst hb; subst hab
      exact hv_not_mem ha⟩
  · cases p with
    | nil => simp at hhead
    | cons x xs => simpa using hhead
  · simp
  · rw [List.isChain_append]
    refine ⟨hchain, List.isChain_singleton v, fun x hx y hy ↦ ?_⟩
    have hx' : x = u := Option.some.inj (hx.symm.trans hlast)
    have hy' : y = v := Option.some.inj (by simpa using hy.symm)
    subst hx'; subst hy'
    exact huv

private theorem csSup_mem_of_finite {s : Set ℝ} (hfin : s.Finite) (hne : s.Nonempty) :
    sSup s ∈ s := by
  classical
  have hne' : hfin.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  have heq : sSup s = hfin.toFinset.max' hne' := by
    apply le_antisymm
    · refine csSup_le hne fun x hx ↦ ?_
      exact Finset.le_max' hfin.toFinset x (hfin.mem_toFinset.mpr hx)
    · exact le_csSup hfin.bddAbove (hfin.mem_toFinset.mp (Finset.max'_mem _ hne'))
  rw [heq]
  exact hfin.mem_toFinset.mp (Finset.max'_mem _ hne')

private theorem finite_dipaths {V : Type v} [Finite V] (G : Digraph V) :
    { p : List V | ∃ s t : V, G.IsDipath s t p }.Finite := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hsub : { p : List V | ∃ s t : V, G.IsDipath s t p } ⊆
      ⋃ n : Fin (Fintype.card V + 1), { p : List V | p.length = n.1 } := by
    intro p ⟨s, t, hnodup, _, _, _⟩
    refine Set.mem_iUnion.mpr ⟨⟨p.length, Nat.lt_succ_of_le hnodup.length_le_card⟩, rfl⟩
  refine (Set.finite_iUnion fun n : Fin (Fintype.card V + 1) ↦ ?_).subset hsub
  have heq : { p : List V | p.length = n.1 } =
      Set.range (List.ofFn : (Fin n.1 → V) → List V) := by
    ext p
    constructor
    · intro hlen
      have hlen' : p.length = n.1 := hlen
      refine ⟨fun i ↦ p[i.1]'(hlen'.symm ▸ i.2), ?_⟩
      apply List.ext_getElem (by simpa using hlen'.symm)
      intro k _ _
      simp
    · rintro ⟨f, rfl⟩
      simp
  rw [heq]
  exact Set.finite_range _

private theorem finite_dipathWeights {V : Type v} [Finite V] (G : Digraph V) (F : V → ℝ) :
    (dipathWeights G F).Finite := by
  have heq : dipathWeights G F = pathWeight F '' { p : List V | ∃ s t : V, G.IsDipath s t p } := by
    ext w
    constructor
    · rintro ⟨s, t, p, hp, hw⟩
      exact ⟨p, ⟨s, t, hp⟩, hw⟩
    · rintro ⟨p, ⟨s, t, hp⟩, hw⟩
      exact ⟨s, t, p, hp, hw⟩
  rw [heq]
  exact (finite_dipaths G).image (pathWeight F)

private theorem finite_dipathWeightsEndingAt {V : Type v} [Finite V]
    (G : Digraph V) (F : V → ℝ) (v : V) :
    (dipathWeightsEndingAt G F v).Finite :=
  (finite_dipathWeights G F).subset fun _ ⟨s, p, hp, hw⟩ ↦ ⟨s, v, p, hp, hw⟩

theorem maxPathWeightEndingAt_ge_self {V : Type v} [Finite V]
    (G : Digraph V) (F : V → ℝ) (v : V) :
    F v ≤ maxPathWeightEndingAt G F v := by
  apply le_csSup (finite_dipathWeightsEndingAt G F v).bddAbove
  refine ⟨v, [v], isDipath_singleton G v, ?_⟩
  simp [pathWeight]

theorem maxPathWeightEndingAt_le_maxPathWeight {V : Type v} [Finite V]
    (G : Digraph V) (F : V → ℝ) (v : V) :
    maxPathWeightEndingAt G F v ≤ maxPathWeight G F := by
  apply csSup_le_csSup (finite_dipathWeights G F).bddAbove
  · exact ⟨F v, v, [v], isDipath_singleton G v, by simp [pathWeight]⟩
  · exact fun _ ⟨s, p, hp, hw⟩ ↦ ⟨s, v, p, hp, hw⟩

theorem maxPathWeight_nonneg {V : Type v} [Finite V] (G : Digraph V) {F : V → ℝ}
    (hF : ∀ v, 0 ≤ F v) : 0 ≤ maxPathWeight G F := by
  by_cases hne : Nonempty V
  · obtain ⟨v⟩ := hne
    exact (hF v).trans ((maxPathWeightEndingAt_ge_self G F v).trans
      (maxPathWeightEndingAt_le_maxPathWeight G F v))
  · have hemp : dipathWeights G F = ∅ := by
      ext w
      simp only [dipathWeights, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro s
      exact (hne ⟨s⟩).elim
    simp [maxPathWeight, hemp]

theorem maxPathWeightEndingAt_add_le_of_adj {V : Type v} [Finite V]
    {G : Digraph V} (hacyc : Relation.Acyclic G.Adj) (F : V → ℝ) {u v : V} (huv : G.Adj u v) :
    maxPathWeightEndingAt G F u + F v ≤ maxPathWeightEndingAt G F v := by
  have hne : (dipathWeightsEndingAt G F u).Nonempty :=
    ⟨F u, u, [u], isDipath_singleton G u, by simp [pathWeight]⟩
  have hmem : maxPathWeightEndingAt G F u ∈ dipathWeightsEndingAt G F u :=
    csSup_mem_of_finite (finite_dipathWeightsEndingAt G F u) hne
  obtain ⟨s, p, hp, hpw⟩ := hmem
  rw [← hpw]
  apply le_csSup (finite_dipathWeightsEndingAt G F v).bddAbove
  refine ⟨s, p ++ [v], isDipath_append_singleton hacyc hp huv, ?_⟩
  simp [pathWeight]

/-- For a nonempty finite vertex set, `maxPathWeight G F` is attained by some directed path in `G`
and dominates every directed path's total weight. -/
theorem maxPathWeight_eq_max {V : Type v} [Finite V] [Nonempty V]
    (G : Digraph V) (F : V → ℝ) :
    (∃ (s t : V) (p : List V), G.IsDipath s t p ∧ pathWeight F p = maxPathWeight G F) ∧
      ∀ (s t : V) (p : List V), G.IsDipath s t p → pathWeight F p ≤ maxPathWeight G F := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hne : (dipathWeights G F).Nonempty :=
    ⟨F v₀, v₀, v₀, [v₀], isDipath_singleton G v₀, by simp [pathWeight]⟩
  refine ⟨csSup_mem_of_finite (finite_dipathWeights G F) hne, fun s t p hp ↦ ?_⟩
  exact le_csSup (finite_dipathWeights G F).bddAbove ⟨s, t, p, hp, rfl⟩

/-! ### Theorem 1 (`theorem:forgetful`, `main.tex:1260-1269`) -/

/-- **Theorem 1** (`theorem:forgetful`, `main.tex:1260-1269`, citing `[dolev14, Theorem 3.7]`):
Given a finite feedback-free compound module `M` whose submodules `S ∈ S_M` are subset-closed and
`F_S`-forgetful (with `F_S ≥ 0`), `M` is `F`-forgetful where
`F = max_{(S_1, ..., S_k) ∈ P} ∑_{i=1}^k F_{S_i}` is the maximum sum of forgetfulness bounds over
directed paths in the circuit graph `G_M`. -/
theorem theorem_forgetful {Port : Type u} {Sub : Type v} [Finite Sub]
    (M : CompoundModule Port Sub)
    (hff : M.IsFeedbackFree)
    (hsc : ∀ s : Sub, (M.sub s).IsSubsetClosed)
    (F : Sub → ℝ)
    (hfor : ∀ s : Sub, (M.sub s).IsForgetful (F s)) :
    M.toIntervalModule.IsForgetful (maxPathWeight M.circuitGraph F) := by
  classical
  have : Fintype Sub := Fintype.ofFinite Sub
  have hF_nonneg : ∀ s : Sub, 0 ≤ F s := fun s ↦ (hfor s).nonneg
  have hFmax_nonneg : 0 ≤ maxPathWeight M.circuitGraph F :=
    maxPathWeight_nonneg M.circuitGraph hF_nonneg
  have hacyc : Relation.Acyclic M.circuitGraph.Adj := hff.2
  obtain ⟨rank, hrank_lt, hrank_mono⟩ :=
    hacyc.exists_rank Finset.univ (fun _ _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  refine ⟨hFmax_nonneg, fun t₁ t₂ hle inpI outI houtI inp' hinp' ↦ ?_⟩
  obtain ⟨fI, hfIsub, hfIinp, hfIout⟩ := houtI
  let W : Sub → ℝ := maxPathWeightEndingAt M.circuitGraph F
  have hW_ge : ∀ s : Sub, F s ≤ W s := maxPathWeightEndingAt_ge_self M.circuitGraph F
  have hW_le : ∀ s : Sub, W s ≤ maxPathWeight M.circuitGraph F :=
    maxPathWeightEndingAt_le_maxPathWeight M.circuitGraph F
  have hW_adj : ∀ {u v : Sub}, M.circuitGraph.Adj u v → W u + F v ≤ W v :=
    fun huv ↦ maxPathWeightEndingAt_add_le_of_adj hacyc F huv
  have hW_nonneg : ∀ s : Sub, 0 ≤ W s := fun s ↦ (hF_nonneg s).trans (hW_ge s)
  -- Construct full-line signals inductively in topological rank order.
  have hind : ∀ k : ℕ, ∃ w : Port → Signal,
      (∀ p : M.inputs, w p.1 = inp' p) ∧
      (∀ s : Sub, rank s < k →
        (fun p : (M.sub s).outputs ↦ w p.1) ∈
          (M.sub s).toBasicModule.spec (fun p : (M.sub s).inputs ↦ w p.1) ∧
        ∀ (p : Port) (_ : p ∈ (M.sub s).outputs) (t : ℝ)
          (ht : t ∈ TimeInterval.Icc (t₁ + W s) t₂),
          w p t = fI p ⟨t, TimeInterval.mem_Icc.mpr
            ⟨by linarith [(TimeInterval.mem_Icc.mp ht).1, hW_nonneg s],
              (TimeInterval.mem_Icc.mp ht).2⟩⟩) := by
    intro k
    induction k with
    | zero =>
      let w₀ : Port → Signal := fun p ↦
        if hp : p ∈ M.inputs then inp' ⟨p, hp⟩ else fun _ ↦ false
      refine ⟨w₀, fun ⟨p, hp⟩ ↦ by simp [w₀, hp], fun s hs ↦ (Nat.not_lt_zero _ hs).elim⟩
    | succ k ih =>
      obtain ⟨wk, hwk_inp, hwk_sub⟩ := ih
      -- For each submodule `s` at rank `k`, apply `F s`-forgetfulness on `[t₁ + (W s - F s), t₂]`.
      have hstep : ∀ s : Sub, rank s = k →
          ∃ out_s ∈ (M.sub s).toBasicModule.spec (fun p : (M.sub s).inputs ↦ wk p.1),
            ∀ (p : (M.sub s).outputs) (t : ℝ) (ht : t ∈ TimeInterval.Icc (t₁ + W s) t₂),
              out_s p t = fI p.1 ⟨t, TimeInterval.mem_Icc.mpr
                ⟨by linarith [(TimeInterval.mem_Icc.mp ht).1, hW_nonneg s],
                  (TimeInterval.mem_Icc.mp ht).2⟩⟩ := by
        intro s hsk
        let Ds : ℝ := W s - F s
        have hDs_nonneg : 0 ≤ Ds := sub_nonneg.mpr (hW_ge s)
        have hle_s : (t₁ + Ds) + F s ≤ t₂ := by
          have : (t₁ + Ds) + F s = t₁ + W s := by dsimp [Ds]; ring
          linarith [hW_le s]
        have hsubI : TimeInterval.Icc (t₁ + Ds) t₂ ≤ TimeInterval.Icc t₁ t₂ :=
          TimeInterval.Icc_le_Icc (by linarith) le_rfl
        have hfeas_s := (hsc s).restrict hsubI (hfIsub s)
        have hmatch_inp :
            restrictPortsFromReal (TimeInterval.Icc (t₁ + Ds) t₂)
              (fun p : (M.sub s).inputs ↦ wk p.1) =
            restrictPortSignals hsubI (fun p : (M.sub s).inputs ↦ fI p.1) := by
          funext ⟨p, hp⟩ ⟨t, ht⟩
          rcases M.inputs_driven s p hp with hExt | ⟨u, hu⟩
          · have h1 : wk p t = inp' ⟨p, hExt⟩ t := congrFun (hwk_inp ⟨p, hExt⟩) t
            have h2 := congrFun (congrFun hinp' ⟨p, hExt⟩) ⟨t, hsubI ht⟩
            have h3 := congrFun (hfIinp ⟨p, hExt⟩) ⟨t, hsubI ht⟩
            exact h1.trans (h2.trans h3.symm)
          · have hadj : M.circuitGraph.Adj u s := ⟨p, hu, hp⟩
            have hru : rank u < k := hsk ▸ hrank_mono u s hadj
            have hWu : W u ≤ Ds := by
              have := hW_adj hadj
              dsimp [Ds]
              linarith
            have ht' := TimeInterval.mem_Icc.mp ht
            have htu : t ∈ TimeInterval.Icc (t₁ + W u) t₂ :=
              TimeInterval.mem_Icc.mpr ⟨by linarith [ht'.1], ht'.2⟩
            exact (hwk_sub u hru).2 p hu t htu
        obtain ⟨out_s, hout_s, hag⟩ :=
          (hfor s).2 (t₁ + Ds) t₂ hle_s _ _ hfeas_s (fun p : (M.sub s).inputs ↦ wk p.1) hmatch_inp
        refine ⟨out_s, hout_s, fun p t ht ↦ ?_⟩
        have ht' : t ∈ TimeInterval.Icc ((t₁ + Ds) + F s) t₂ := by
          have : (t₁ + Ds) + F s = t₁ + W s := by dsimp [Ds]; ring
          rwa [this]
        exact congrFun (congrFun hag p) ⟨t, ht'⟩
      -- Assemble `w_{k+1}` by overwriting ports driven by rank-`k` submodules.
      let w_next : Port → Signal := fun p ↦
        if h : ∃ s : Sub, rank s = k ∧ p ∈ (M.sub s).outputs then
          let s := h.choose
          (hstep s h.choose_spec.1).choose ⟨p, h.choose_spec.2⟩
        else wk p
      have hw_next_eq_of_rank : ∀ (s : Sub) (hsk : rank s = k) {p : Port}
          (hp : p ∈ (M.sub s).outputs),
          w_next p = (hstep s hsk).choose ⟨p, hp⟩ := by
        intro s hsk p hp
        have hex : ∃ s' : Sub, rank s' = k ∧ p ∈ (M.sub s').outputs := ⟨s, hsk, hp⟩
        simp only [w_next, hex, ↓reduceDIte]
        have hs_eq : hex.choose = s := by
          by_contra hne
          exact Set.disjoint_left.mp (M.outputs_disjoint hne) hex.choose_spec.2 hp
        subst hs_eq
        rfl
      have hw_next_eq_wk_of_not : ∀ {p : Port},
          (∀ s : Sub, rank s = k → p ∉ (M.sub s).outputs) → w_next p = wk p := by
        intro p hno
        have hnot : ¬ ∃ s : Sub, rank s = k ∧ p ∈ (M.sub s).outputs := by
          rintro ⟨s, hsk, hp⟩
          exact hno s hsk hp
        simp [w_next, hnot]
      refine ⟨w_next, ?_, fun s hs ↦ ?_⟩
      · intro ⟨p, hp⟩
        rw [hw_next_eq_wk_of_not (fun s _ hps ↦
          Set.disjoint_left.mp (M.inputs_disjoint_outputs s) hp hps)]
        exact hwk_inp ⟨p, hp⟩
      · have hwin_eq : (fun p : (M.sub s).inputs ↦ w_next p.1) =
            (fun p : (M.sub s).inputs ↦ wk p.1) := by
          funext ⟨p, hp⟩
          apply hw_next_eq_wk_of_not
          intro s' hs' hps'
          have hadj : M.circuitGraph.Adj s' s := ⟨p, hps', hp⟩
          have hlt : rank s' < rank s := hrank_mono s' s hadj
          omega
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | hsk
        · have hwout_eq : (fun p : (M.sub s).outputs ↦ w_next p.1) =
              (fun p : (M.sub s).outputs ↦ wk p.1) := by
            funext ⟨p, hp⟩
            apply hw_next_eq_wk_of_not
            intro s' hs' hps'
            have hne : s' ≠ s := fun heq ↦ by rw [heq] at hs'; omega
            exact Set.disjoint_left.mp (M.outputs_disjoint hne) hps' hp
          refine ⟨?_, fun p hp t ht ↦ ?_⟩
          · rw [hwin_eq, hwout_eq]
            exact (hwk_sub s hlt).1
          · have hp_eq := congrFun hwout_eq ⟨p, hp⟩
            rw [congrFun hp_eq t]
            exact (hwk_sub s hlt).2 p hp t ht
        · have hwout_eq : (fun p : (M.sub s).outputs ↦ w_next p.1) = (hstep s hsk).choose := by
            funext ⟨p, hp⟩
            exact hw_next_eq_of_rank s hsk hp
          refine ⟨?_, fun p hp t ht ↦ ?_⟩
          · rw [hwin_eq, hwout_eq]
            exact (hstep s hsk).choose_spec.1
          · rw [hw_next_eq_of_rank s hsk hp]
            exact (hstep s hsk).choose_spec.2 ⟨p, hp⟩ t ht
  obtain ⟨w, hw_inp, hw_sub⟩ := hind (Fintype.card Sub)
  refine ⟨fun p : M.outputs ↦ w p.1, ?_, ?_⟩
  · apply (CompoundModule.mem_toBasicModule_spec (M := M)).mpr
    exact ⟨w, fun s ↦ (hw_sub s (hrank_lt s (Finset.mem_univ s))).1, hw_inp, fun _ ↦ rfl⟩
  · funext ⟨p, hp⟩ ⟨t, ht⟩
    obtain ⟨s, hs⟩ := M.outputs_driven p hp
    have ht' := TimeInterval.mem_Icc.mp ht
    have hts : t ∈ TimeInterval.Icc (t₁ + W s) t₂ :=
      TimeInterval.mem_Icc.mpr ⟨by linarith [ht'.1, hW_le s], ht'.2⟩
    have h1 := (hw_sub s (hrank_lt s (Finset.mem_univ s))).2 p hs t hts
    have h2 := congrFun (hfIout ⟨p, hp⟩)
      ⟨t, TimeInterval.mem_Icc.mpr ⟨by linarith [ht'.1], ht'.2⟩⟩
    exact h1.trans h2

/-! ### Corollary 1 (`cor:s`, `main.tex:1279-1291`) -/

/-- General bridge: any `F`-forgetful module `M` that implements a subset-closed module `M'` on
full time domain `ℝ` is an `F`-stabilizing implementation of `M'`. -/
theorem isStabilizingImpl_of_isForgetful {Port : Type u}
    {M M' : IntervalModule Port} {F : ℝ}
    (hfor : M.IsForgetful F)
    (himpl : M.toBasicModule.Implements M'.toBasicModule)
    (hsc' : M'.IsSubsetClosed) :
    M.IsStabilizingImpl M' F := by
  classical
  rcases hfor with ⟨hF, hfor⟩
  rcases BasicModule.implements_iff.mp himpl with ⟨hI, hO, hsub⟩
  rw [IntervalModule.isStabilizingImpl_iff]
  refine ⟨hF, hI, hO, fun t₁ t₂ hle f g hfg ↦ ?_⟩
  let inp' : M.inputs → Signal := fun p t ↦
    if ht : t ∈ TimeInterval.Icc t₁ t₂ then f p.1 ⟨t, ht⟩ else false
  have hinp' : restrictPortsFromReal (TimeInterval.Icc t₁ t₂) inp' =
      (fun p : M.inputs ↦ f p.1) := by
    funext p ⟨t, ht⟩
    exact dite_eq_left_of_eq_true (eq_true ht)
  obtain ⟨out', hout', hag⟩ := hfor t₁ t₂ hle _ _ hfg inp' hinp'
  let fFull : Port → Signal := fun p ↦ if hp : p ∈ M.inputs then inp' ⟨p, hp⟩ else fun _ ↦ false
  let gFull : Port → Signal := fun p ↦ if hp : p ∈ M.outputs then out' ⟨p, hp⟩ else fun _ ↦ false
  have hfFull : (fun p : M.inputs ↦ fFull p.1) = inp' := by
    funext ⟨p, hp⟩; simp [fFull, hp]
  have hgFull : (fun p : M.outputs ↦ gFull p.1) = out' := by
    funext ⟨p, hp⟩; simp [gFull, hp]
  have hmem' : (fun p : M'.outputs ↦ gFull p.1) ∈
      M'.toBasicModule.spec (fun p : M'.inputs ↦ fFull p.1) :=
    hsub fFull gFull (by simpa [hfFull, hgFull] using hout')
  have hrest := hsc'.restrict (TimeInterval.le_univ (TimeInterval.Icc (t₁ + F) t₂)) hmem'
  have hin_eq :
      restrictPortSignals (TimeInterval.le_univ (TimeInterval.Icc (t₁ + F) t₂))
        (restrictPortsFromReal TimeInterval.univ (fun p : M'.inputs ↦ fFull p.1)) =
      (fun p : M'.inputs ↦
        restrictSignal
          (TimeInterval.Icc_le_Icc (a₁ := t₁ + F) (b₁ := t₂) (a₂ := t₁) (b₂ := t₂)
            (le_add_of_nonneg_right hF) le_rfl) (f p.1)) := by
    funext ⟨p, hp⟩ ⟨t, ht⟩
    have hpM : p ∈ M.inputs := (Set.ext_iff.mp hI p).mpr hp
    have ht' := TimeInterval.mem_Icc.mp ht
    have htI : t ∈ TimeInterval.Icc t₁ t₂ :=
      TimeInterval.mem_Icc.mpr ⟨by linarith [ht'.1], ht'.2⟩
    change fFull p t = f p ⟨t, htI⟩
    simp only [fFull, inp', hpM, htI, ↓reduceDIte]
  have hout_eq :
      restrictPortSignals (TimeInterval.le_univ (TimeInterval.Icc (t₁ + F) t₂))
        (restrictPortsFromReal TimeInterval.univ (fun p : M'.outputs ↦ gFull p.1)) =
      (fun p : M'.outputs ↦
        restrictSignal
          (TimeInterval.Icc_le_Icc (a₁ := t₁ + F) (b₁ := t₂) (a₂ := t₁) (b₂ := t₂)
            (le_add_of_nonneg_right hF) le_rfl) (g p.1)) := by
    funext ⟨p, hp⟩ ⟨t, ht⟩
    have hpM : p ∈ M.outputs := (Set.ext_iff.mp hO p).mpr hp
    have h1 := congrFun (congrFun hag ⟨p, hpM⟩) ⟨t, ht⟩
    change gFull p t = _
    simp only [gFull, hpM, ↓reduceDIte]
    exact h1
  rwa [hin_eq, hout_eq] at hrest

/-- **Corollary 1** (`cor:s`, `main.tex:1279-1291`): Suppose a finite feedback-free compound module
`M` satisfies the prerequisites of Theorem `theorem:forgetful` and implements a subset-closed
module `M'` on full time domain `ℝ`. Then `M` is a self-stabilizing implementation of `M'`. -/
theorem cor_selfStabilizing_of_forgetful {Port : Type u} {Sub : Type v} [Finite Sub]
    (M : CompoundModule Port Sub) (M' : IntervalModule Port)
    (hff : M.IsFeedbackFree)
    (hsc : ∀ s : Sub, (M.sub s).IsSubsetClosed)
    (F : Sub → ℝ)
    (hfor : ∀ s : Sub, (M.sub s).IsForgetful (F s))
    (himpl : M.toBasicModule.Implements M'.toBasicModule)
    (hsc' : M'.IsSubsetClosed) :
    M.toIntervalModule.IsSelfStabilizingImpl M' :=
  IntervalModule.isSelfStabilizingImpl_iff.mpr
    ⟨maxPathWeight M.circuitGraph F,
      isStabilizingImpl_of_isForgetful (theorem_forgetful M hff hsc F hfor) himpl hsc'⟩

/-! ### Application & Non-Vacuity: Figure 4 Fault-Tolerant 1-Bit Adder (`main.tex:1194-1197`) -/

/-- Layer rank for the Figure 4 adder circuit graph (`fifo -> adder -> voter`). -/
private def ftAdderRank : AdderSub → ℕ
  | .fifoA _ => 0
  | .fifoB _ => 0
  | .adder _ => 1
  | .voter => 2

/-- Every edge of the Figure 4 adder strictly increases `ftAdderRank`, proving acyclicity. -/
theorem ftAdderCompound_acyclic (d : ℝ) :
    Relation.Acyclic (ftAdderCompound d).circuitGraph.Adj := by
  apply Relation.acyclic_of_rank (f := ftAdderRank)
  intro s₁ s₂ ⟨_, hp₁, hp₂⟩
  rcases ftAdderCompound_edge_layer d hp₁ hp₂ with ⟨i, rfl | rfl, rfl⟩ | ⟨i, rfl, rfl⟩ <;>
    simp [ftAdderRank]

/-- Submodule forgetfulness weights for the Figure 4 adder: `d` on FIFO channels, `0` on gates. -/
def ftAdderForgetWeight (d : ℝ) : AdderSub → ℝ
  | .fifoA _ => d
  | .fifoB _ => d
  | .adder _ => 0
  | .voter => 0

theorem ftAdderCompound_isFeedbackFree {d : ℝ} (hd : 0 ≤ d) :
    (ftAdderCompound d).IsFeedbackFree := by
  refine ⟨fun s ↦ ?_, ftAdderCompound_acyclic d⟩
  cases s with
  | fifoA i => exact ⟨d, fifoChannel_isForgetful hd AdderPort.inA (AdderPort.chanA i)⟩
  | fifoB i => exact ⟨d, fifoChannel_isForgetful hd AdderPort.inB (AdderPort.chanB i)⟩
  | adder i => exact ⟨0, adder1Bit_isForgetful_zero (fun h ↦ by cases h)⟩
  | voter => exact ⟨0, majorityVoter2Bit_isForgetful_zero (fun h ↦ by cases h)⟩

/-- Example (`main.tex:1194-1197`, and non-vacuity witness for Theorem 1 & Corollary 1):
For every `d ≥ 0`, the Figure 4 1-bit adder is a self-stabilizing implementation of
`(delayedAdderSpec d).toIntervalModule`. -/
theorem ftAdderCompound_isSelfStabilizing {d : ℝ} (hd : 0 ≤ d) :
    (ftAdderCompound d).toIntervalModule.IsSelfStabilizingImpl
      (delayedAdderSpec d).toIntervalModule := by
  have hsc : ∀ s : AdderSub, ((ftAdderCompound d).sub s).IsSubsetClosed := by
    intro s
    cases s <;> exact BasicModule.toIntervalModule_isSubsetClosed _
  have hfor : ∀ s : AdderSub,
      ((ftAdderCompound d).sub s).IsForgetful (ftAdderForgetWeight d s) := by
    intro s
    cases s with
    | fifoA i => exact fifoChannel_isForgetful hd AdderPort.inA (AdderPort.chanA i)
    | fifoB i => exact fifoChannel_isForgetful hd AdderPort.inB (AdderPort.chanB i)
    | adder i => exact adder1Bit_isForgetful_zero (fun h ↦ by cases h)
    | voter => exact majorityVoter2Bit_isForgetful_zero (fun h ↦ by cases h)
  have himpl : (ftAdderCompound d).toBasicModule.Implements
      (delayedAdderSpec d).toIntervalModule.toBasicModule := by
    rw [BasicModule.toIntervalModule_toBasicModule]
    exact ((ftAdderCompound d).implements_withFaults
      (byzantineFault AdderPort) (adderBranch 0)).trans
      (ftAdderCompound_tolerates_branch_byzantine d 0).implements
  exact cor_selfStabilizing_of_forgetful (ftAdderCompound d)
    (delayedAdderSpec d).toIntervalModule
    (ftAdderCompound_isFeedbackFree hd) hsc (ftAdderForgetWeight d) hfor himpl
    (BasicModule.toIntervalModule_isSubsetClosed _)

end Papers.arxiv_2208_08147
