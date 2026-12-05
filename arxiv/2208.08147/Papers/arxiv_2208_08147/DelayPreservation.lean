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
public import Papers.arxiv_2208_08147.Forgetfulness
public import Papers.arxiv_2208_08147.WeirdModule

import CslibFrontier.Foundations.Relation.Acyclic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preservation and Non-Preservation of Finite and Bounded Delay

This module formalizes the analysis of Corollary 2 (`cor:presBD`, `main.tex:1711-1726`,
`1762-1790`) of M. Függer, C. Lenzen, and U. Schmid, *On Specifications and Proofs of Timed
Circuits* (`arXiv:2208.08147`), including:

1. Bounded-delay bounds for basic circuit primitives (`andGate`, `orGate`, `fixedDelayChannel`,
   `constModule`).
2. **Case-2 Refutations of Corollary 2 (`cor:presBD`, `main.tex:1716-1726`)**:
   - Sentence 1 claims every feedback-free compound module of FD submodules is FD (contradicted by
     the paper itself at `main.tex:1771-1775`). Refuted by `fdNotPreservedCompound`.
   - Sentence 2 claims every feedback-free compound module of BD submodules with bounds `B_S` is BD
     with bound `max_path ∑ B_S`. Refuted by `bdNotPreservedCompound` (`And ∘ Const`), whose
     submodules are basic extendible, causal, time-invariant, `0`-forgetful, and BD (bounds `1`
     and `0`), yet the feedback-free compound module is NOT BD for any `B ≥ 0` because internal
     port hiding prevents bounded-window detection of inconsistencies across arbitrary delays.
   - Standing-hypothesis non-vacuity witness `seriesDelayCompound`: a 2-stage series chain of
     fixed-delay channels IS feedback-free, has BD submodules, and IS BD with bound `d₁ + d₂`.

## Main results

* `Papers.arxiv_2208_08147.not_preserves_hasFiniteDelay_feedbackFree`: Disproof of Corollary 2,
  Sentence 1 (`cor:presBD`, `main.tex:1717-1719`).
* `Papers.arxiv_2208_08147.not_preserves_boundedDelay_feedbackFree`: Disproof of Corollary 2,
  Sentence 2 (`cor:presBD`, `main.tex:1720-1725`).
* `Papers.arxiv_2208_08147.seriesDelayCompound_hasBoundedDelay`: Non-vacuity witness for
  bounded-delay preservation in a feedback-free series delay chain.
-/

public section

namespace Papers.arxiv_2208_08147

universe u

/-! ### Bounded-Delay Bounds for Basic Circuit Primitives -/

/-- Helper: any interval module whose feasibility on `I` is characterized by a pointwise predicate
`∀ t : I, P t (inp · t) (out · t)` has bounded delay with bound `0`. -/
private theorem hasBoundedDelay_zero_of_pointwise {Port : Type u} {M : IntervalModule Port}
    (P : (M.inputs → Bool) → (M.outputs → Bool) → Prop)
    (hchar : ∀ (I : TimeInterval) (inp : M.inputs → I → Bool) (out : M.outputs → I → Bool),
      out ∈ M.spec I inp ↔ ∀ t : I, P (fun p ↦ inp p t) (fun p ↦ out p t)) :
    M.HasBoundedDelay 0 := by
  rw [IntervalModule.hasBoundedDelay_iff]
  refine ⟨le_rfl, fun J inp out hnot ↦ ?_⟩
  have hfail : ¬ ∀ t : J, P (fun p ↦ inp p t) (fun p ↦ out p t) := fun h ↦
    hnot ((hchar J inp out).mpr h)
  push Not at hfail
  obtain ⟨t, hbad⟩ := hfail
  have hsub : TimeInterval.Icc t.1 t.1 ≤ J := fun s hs ↦ by
    have hs' := TimeInterval.mem_Icc.mp hs
    exact (le_antisymm hs'.2 hs'.1) ▸ t.2
  refine ⟨TimeInterval.Icc t.1 t.1, hsub, TimeInterval.isCompact_Icc _ _,
    by rw [TimeInterval.length_Icc le_rfl]; linarith, fun hmem ↦ ?_⟩
  exact hbad ((hchar _ _ _).mp hmem ⟨t.1, TimeInterval.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩)

/-- A zero-time 2-input AND gate has bounded delay with bound `0`. -/
theorem andGate_hasBoundedDelay_zero {Port : Type u} (in₁ in₂ outPort : Port) :
    (andGate in₁ in₂ outPort).HasBoundedDelay 0 :=
  hasBoundedDelay_zero_of_pointwise
    (fun inp out ↦ out ⟨outPort, Set.mem_singleton _⟩ =
      (inp ⟨in₁, by simp⟩ && inp ⟨in₂, by simp⟩))
    (fun _ _ _ ↦ mem_andGate_spec)

/-- A zero-time 2-input OR gate has bounded delay with bound `0`. -/
theorem orGate_hasBoundedDelay_zero {Port : Type u} (in₁ in₂ outPort : Port) :
    (orGate in₁ in₂ outPort).HasBoundedDelay 0 :=
  hasBoundedDelay_zero_of_pointwise
    (fun inp out ↦ out ⟨outPort, Set.mem_singleton _⟩ =
      (inp ⟨in₁, by simp⟩ || inp ⟨in₂, by simp⟩))
    (fun _ _ _ ↦ mem_orGate_spec)

/-- A fixed pure delay channel with delay `d ≥ 0` has bounded delay with bound `d`. -/
theorem fixedDelayChannel_hasBoundedDelay {Port : Type u} {d : ℝ} (hd : 0 ≤ d)
    (inPort outPort : Port) :
    (fixedDelayChannel d inPort outPort).HasBoundedDelay d := by
  rw [IntervalModule.hasBoundedDelay_iff]
  refine ⟨hd, fun J inp out hnot ↦ ?_⟩
  have hfail : ¬ ∀ (t : J) (htd : t.1 - d ∈ J),
      out ⟨outPort, Set.mem_singleton _⟩ t = inp ⟨inPort, Set.mem_singleton _⟩ ⟨t.1 - d, htd⟩ :=
    fun h ↦ hnot (mem_fixedDelayChannel_spec.mpr h)
  push Not at hfail
  obtain ⟨t, htd, hne⟩ := hfail
  have hsub : TimeInterval.Icc (t.1 - d) t.1 ≤ J := fun s hs ↦
    J.ordConnected.out htd t.2 (TimeInterval.mem_Icc.mp hs)
  refine ⟨TimeInterval.Icc (t.1 - d) t.1, hsub, TimeInterval.isCompact_Icc _ _,
    by rw [TimeInterval.length_Icc (by linarith)]; linarith, fun hmem ↦ ?_⟩
  have hspec := mem_fixedDelayChannel_spec.mp hmem
  exact hne (hspec ⟨t.1, TimeInterval.mem_Icc.mpr ⟨by linarith, le_rfl⟩⟩
    (TimeInterval.mem_Icc.mpr ⟨le_rfl, by linarith⟩))

/-- Basic module emitting an arbitrary constant Boolean signal on `outPort` (0 inputs, 1 output). -/
@[expose] def constModuleBasic {Port : Type u} (outPort : Port) : BasicModule Port where
  inputs := ∅
  outputs := {outPort}
  spec _ := { out | ∀ t₁ t₂ : ℝ,
    out ⟨outPort, Set.mem_singleton _⟩ t₁ = out ⟨outPort, Set.mem_singleton _⟩ t₂ }

/-- Interval-restricted constant-signal generator (by extension). -/
@[expose] def constModule {Port : Type u} (outPort : Port) : IntervalModule Port :=
  (constModuleBasic outPort).toIntervalModule

@[simp]
theorem constModule_inputs {Port : Type u} (outPort : Port) :
    (constModule outPort).inputs = ∅ :=
  rfl

@[simp]
theorem constModule_outputs {Port : Type u} (outPort : Port) :
    (constModule outPort).outputs = {outPort} :=
  rfl

/-- `constModuleBasic` is causal. -/
theorem constModuleBasic_isCausal {Port : Type u} (outPort : Port) :
    (constModuleBasic outPort).IsCausal :=
  BasicModule.isCausal_iff.mpr fun _ _ _ _ out₁ hout₁ ↦ ⟨out₁, hout₁, fun _ _ _ ↦ rfl⟩

/-- `constModuleBasic` is time-shift invariant. -/
theorem constModuleBasic_isTimeInvariant {Port : Type u} (outPort : Port) :
    (constModuleBasic outPort).IsTimeInvariant :=
  BasicModule.isTimeInvariant_iff.mpr fun Δ _ _ hout t₁ t₂ ↦ hout (t₁ + Δ) (t₂ + Δ)

/-- `constModule` is `0`-forgetful. -/
theorem constModule_isForgetful_zero {Port : Type u} (outPort : Port) :
    (constModule outPort).IsForgetful 0 :=
  isForgetful_zero_of_empty_inputs _ rfl

/-- Characterization of interval feasibility for `constModule`: output is constant on `I`. -/
theorem mem_constModule_spec {Port : Type u} {outPort : Port} {I : TimeInterval}
    {inp : (constModule outPort).inputs → I → Bool}
    {out : (constModule outPort).outputs → I → Bool} :
    out ∈ (constModule outPort).spec I inp ↔
      ∀ t₁ t₂ : I,
        out ⟨outPort, Set.mem_singleton _⟩ t₁ = out ⟨outPort, Set.mem_singleton _⟩ t₂ := by
  constructor
  · rintro ⟨_, out', hconst, _, hout_eq⟩ t₁ t₂
    have h1 := congrFun (congrFun hout_eq ⟨outPort, Set.mem_singleton _⟩) t₁
    have h2 := congrFun (congrFun hout_eq ⟨outPort, Set.mem_singleton _⟩) t₂
    exact h1.symm.trans ((hconst t₁.1 t₂.1).trans h2)
  · intro hconst
    by_cases hne : (I : Set ℝ).Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      let c : Bool := out ⟨outPort, Set.mem_singleton _⟩ ⟨t₀, ht₀⟩
      refine ⟨fun p ↦ p.2.elim, fun _ _ ↦ c, fun _ _ ↦ rfl, funext fun p ↦ p.2.elim, ?_⟩
      funext ⟨p, hp⟩ t
      obtain rfl : p = outPort := Set.mem_singleton_iff.mp hp
      exact hconst ⟨t₀, ht₀⟩ t
    · refine ⟨fun p ↦ p.2.elim, fun _ _ ↦ false, fun _ _ ↦ rfl, funext fun p ↦ p.2.elim, ?_⟩
      funext _ ⟨t, ht⟩
      exact (hne ⟨t, ht⟩).elim

/-- `constModule` has bounded delay with bound `B = 1` (by subdividing any two disagreeing
timestamps into steps of width `≤ 1`). -/
theorem constModule_hasBoundedDelay {Port : Type u} (outPort : Port) :
    (constModule outPort).HasBoundedDelay 1 := by
  rw [IntervalModule.hasBoundedDelay_iff]
  refine ⟨by norm_num, fun J inp out hnot ↦ ?_⟩
  have hfail : ¬ ∀ t₁ t₂ : J,
      out ⟨outPort, Set.mem_singleton _⟩ t₁ = out ⟨outPort, Set.mem_singleton _⟩ t₂ := fun h ↦
    hnot (mem_constModule_spec.mpr h)
  push Not at hfail
  obtain ⟨u, v, huv_ne⟩ := hfail
  have hex_ord : ∃ t₁ t₂ : J, t₁.1 < t₂.1 ∧
      out ⟨outPort, Set.mem_singleton _⟩ t₁ ≠ out ⟨outPort, Set.mem_singleton _⟩ t₂ := by
    rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
    · exact ⟨u, v, hlt, huv_ne⟩
    · exact (huv_ne (congrArg _ (Subtype.ext heq))).elim
    · exact ⟨v, u, hgt, Ne.symm huv_ne⟩
  obtain ⟨t₁, t₂, hlt, hne⟩ := hex_ord
  let N : ℕ := Nat.ceil (t₂.1 - t₁.1) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hstep_le : (t₂.1 - t₁.1) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hN_pos]
    have hceil : t₂.1 - t₁.1 ≤ (Nat.ceil (t₂.1 - t₁.1) : ℝ) := Nat.le_ceil _
    dsimp only [N]
    push_cast
    linarith
  let pt : ℕ → ℝ := fun k ↦ t₁.1 + (k : ℝ) * ((t₂.1 - t₁.1) / (N : ℝ))
  have hpt_mem : ∀ k ≤ N, pt k ∈ J := by
    intro k hk
    have hk' : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
    have hstep_nonneg : 0 ≤ (t₂.1 - t₁.1) / (N : ℝ) := div_nonneg (by linarith) (le_of_lt hN_pos)
    have hge : t₁.1 ≤ pt k := by
      dsimp only [pt]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hle : pt k ≤ t₂.1 := by
      dsimp only [pt]
      have hmul : (k : ℝ) * ((t₂.1 - t₁.1) / (N : ℝ)) ≤
          (N : ℝ) * ((t₂.1 - t₁.1) / (N : ℝ)) := mul_le_mul_of_nonneg_right hk' hstep_nonneg
      rw [mul_div_cancel₀ _ (ne_of_gt hN_pos)] at hmul
      linarith
    exact J.ordConnected.out t₁.2 t₂.2 ⟨hge, hle⟩
  have hpt0 : pt 0 = t₁.1 := by simp [pt]
  have hptN : pt N = t₂.1 := by
    dsimp only [pt]
    rw [mul_div_cancel₀ _ (ne_of_gt hN_pos)]
    ring
  -- Find an adjacent index `k < N` where the output changes.
  have hex_k : ∃ (k : ℕ) (hk : k < N),
      out ⟨outPort, Set.mem_singleton _⟩ ⟨pt k, hpt_mem k (le_of_lt hk)⟩ ≠
      out ⟨outPort, Set.mem_singleton _⟩ ⟨pt (k + 1), hpt_mem (k + 1) hk⟩ := by
    by_contra hall
    push Not at hall
    have hsame : ∀ (k : ℕ) (hk : k ≤ N),
        out ⟨outPort, Set.mem_singleton _⟩ ⟨pt k, hpt_mem k hk⟩ =
        out ⟨outPort, Set.mem_singleton _⟩ ⟨pt 0, hpt_mem 0 (Nat.zero_le N)⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        exact (hall k hk).symm.trans (ih (Nat.le_of_succ_le hk))
    have hEq := hsame N le_rfl
    have h0 : (⟨pt 0, hpt_mem 0 (Nat.zero_le N)⟩ : J) = t₁ := Subtype.ext hpt0
    have hN' : (⟨pt N, hpt_mem N le_rfl⟩ : J) = t₂ := Subtype.ext hptN
    rw [h0, hN'] at hEq
    exact hne hEq.symm
  obtain ⟨k, hklt, hk_ne⟩ := hex_k
  have hpt_le : pt k ≤ pt (k + 1) := by
    dsimp only [pt]
    have hstep_nonneg : 0 ≤ (t₂.1 - t₁.1) / (N : ℝ) := div_nonneg (by linarith) (le_of_lt hN_pos)
    push_cast
    nlinarith
  have hdiff_eq : pt (k + 1) - pt k = (t₂.1 - t₁.1) / (N : ℝ) := by
    dsimp only [pt]
    push_cast
    ring
  have hsub : TimeInterval.Icc (pt k) (pt (k + 1)) ≤ J := fun s hs ↦
    J.ordConnected.out (hpt_mem k (le_of_lt hklt)) (hpt_mem (k + 1) hklt)
      (TimeInterval.mem_Icc.mp hs)
  refine ⟨TimeInterval.Icc (pt k) (pt (k + 1)), hsub, TimeInterval.isCompact_Icc _ _, ?_, ?_⟩
  · rw [TimeInterval.length_Icc hpt_le, hdiff_eq]
    exact hstep_le
  · intro hmem
    have hconstI := mem_constModule_spec.mp hmem
    exact hk_ne (hconstI ⟨pt k, TimeInterval.mem_Icc.mpr ⟨le_rfl, hpt_le⟩⟩
      ⟨pt (k + 1), TimeInterval.mem_Icc.mpr ⟨hpt_le, le_rfl⟩⟩)

/-! ### Corollary 2 (`cor:presBD`) Case-2 Refutation 1: FD Not Preserved in Feedback-Free
Composition (`main.tex:1716-1719`, `1771-1775`) -/

/-- Run length `r(p) = sup { r ∈ [0, 1] | ∀ t ∈ [0, r], p t = true }` of a signal `p` starting at
time `0`. -/
noncomputable def fdRunLen (p : Signal) : ℝ :=
  sSup { r ∈ Set.Icc (0 : ℝ) 1 | ∀ t ∈ Set.Icc (0 : ℝ) r, p t = true }

/-- Port identifiers for the 2-submodule FD non-preservation counterexample. -/
inductive FdCounterPort where
  | p
  | q
  | y
  deriving DecidableEq

/-- Submodule identifiers for the 2-submodule FD non-preservation counterexample. -/
inductive FdCounterSub where
  | src
  | proj
  deriving DecidableEq

/-- Basic source module for the FD non-preservation counterexample: 0 inputs, 2 outputs `{p, q}`.
A pair `(p, q)` is feasible iff `{t | p t = true}` is open in `ℝ`, and either `p 0 = true` with
`r(p) > 0` and `q (1 / r(p)) = true`, or else `q 0 = true`. -/
@[expose] def fdCounterSrcBasic : BasicModule FdCounterPort where
  inputs := ∅
  outputs := {.p, .q}
  spec _ := { out |
    IsOpen { t : ℝ | out ⟨FdCounterPort.p, by simp⟩ t = true } ∧
    (out ⟨FdCounterPort.p, by simp⟩ 0 = true ∧ 0 < fdRunLen (out ⟨FdCounterPort.p, by simp⟩) →
      out ⟨FdCounterPort.q, by simp⟩ (1 / fdRunLen (out ⟨FdCounterPort.p, by simp⟩)) = true) ∧
    (¬ (out ⟨FdCounterPort.p, by simp⟩ 0 = true ∧ 0 < fdRunLen (out ⟨FdCounterPort.p, by simp⟩)) →
      out ⟨FdCounterPort.q, by simp⟩ 0 = true) }

/-- Interval-restricted source module `fdCounterSrc` (by extension). -/
@[expose] def fdCounterSrc : IntervalModule FdCounterPort :=
  fdCounterSrcBasic.toIntervalModule

@[simp]
theorem fdCounterSrcBasic_inputs : fdCounterSrcBasic.inputs = ∅ :=
  rfl

@[simp]
theorem fdCounterSrcBasic_outputs : fdCounterSrcBasic.outputs = {.p, .q} :=
  rfl

@[simp]
theorem fdCounterSrc_inputs : fdCounterSrc.inputs = ∅ :=
  rfl

@[simp]
theorem fdCounterSrc_outputs : fdCounterSrc.outputs = {.p, .q} :=
  rfl

/-- Basic projection module: 2 inputs `{p, q}`, 1 output `{y}`, copying `q` to `y` and hiding
`p`. -/
@[expose] def fdCounterProjBasic : BasicModule FdCounterPort where
  inputs := {.p, .q}
  outputs := {.y}
  spec inp := { out | ∀ t : ℝ,
    out ⟨FdCounterPort.y, Set.mem_singleton _⟩ t = inp ⟨FdCounterPort.q, by simp⟩ t }

@[simp]
theorem fdCounterProjBasic_inputs : fdCounterProjBasic.inputs = {.p, .q} :=
  rfl

@[simp]
theorem fdCounterProjBasic_outputs : fdCounterProjBasic.outputs = {.y} :=
  rfl

/-- Interval-restricted projection module `fdCounterProj` (by extension). -/
@[expose] def fdCounterProj : IntervalModule FdCounterPort :=
  fdCounterProjBasic.toIntervalModule

/-- Helper: characterizing `fdRunLen p` when `p` is `true` on `[0, r₀)` and `false` at `r₀ ∈ (0,1]`.
-/
private theorem fdRunLen_eq_of_first_false {p : Signal} {r₀ : ℝ}
    (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1)
    (htrue : ∀ t ∈ Set.Ico (0 : ℝ) r₀, p t = true) (hfalse : p r₀ = false) :
    fdRunLen p = r₀ := by
  let S : Set ℝ := { r ∈ Set.Icc (0 : ℝ) 1 | ∀ t ∈ Set.Icc (0 : ℝ) r, p t = true }
  have h0_mem : (0 : ℝ) ∈ S := ⟨⟨le_rfl, by norm_num⟩, fun t ht ↦ by
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0]
    exact htrue 0 ⟨le_rfl, hr₀_pos⟩⟩
  have hSne : S.Nonempty := ⟨0, h0_mem⟩
  have hSbdd : BddAbove S := ⟨1, fun _ hr ↦ hr.1.2⟩
  have hle : sSup S ≤ r₀ := by
    refine csSup_le hSne fun r hr ↦ ?_
    by_contra hgt
    have hr_gt : r₀ < r := not_le.mp hgt
    exact Bool.false_ne_true (hfalse.symm.trans (hr.2 r₀ ⟨le_of_lt hr₀_pos, le_of_lt hr_gt⟩))
  have hge : r₀ ≤ sSup S := by
    by_contra hlt
    have hs_lt : sSup S < r₀ := not_le.mp hlt
    let m : ℝ := (max 0 (sSup S) + r₀) / 2
    have hm_gt : sSup S < m := by
      dsimp only [m]
      linarith [le_max_right 0 (sSup S)]
    have hm_nonneg : 0 ≤ m := by
      dsimp only [m]
      linarith [le_max_left 0 (sSup S)]
    have hm_lt : m < r₀ := by
      dsimp only [m]
      linarith [max_lt hr₀_pos hs_lt]
    have hm_mem : m ∈ S := ⟨⟨hm_nonneg, le_trans (le_of_lt hm_lt) hr₀_le⟩,
      fun t ht ↦ htrue t ⟨ht.1, lt_of_le_of_lt ht.2 hm_lt⟩⟩
    exact not_lt.mpr (le_csSup hSbdd hm_mem) hm_gt
  exact le_antisymm hle hge

/-- Helper: `fdRunLen p = 1` when `p` is `true` on all of `[0, 1]`. -/
private theorem fdRunLen_eq_one_of_Icc {p : Signal} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, p t = true) :
    fdRunLen p = 1 := by
  let S : Set ℝ := { r ∈ Set.Icc (0 : ℝ) 1 | ∀ t ∈ Set.Icc (0 : ℝ) r, p t = true }
  have h1_mem : (1 : ℝ) ∈ S := ⟨⟨by norm_num, le_rfl⟩, h⟩
  exact le_antisymm
    (csSup_le ⟨1, h1_mem⟩ fun _ hr ↦ hr.1.2)
    (le_csSup ⟨1, fun _ hr ↦ hr.1.2⟩ h1_mem)

/-- `fdCounterSrc` is `0`-forgetful. -/
theorem fdCounterSrc_isForgetful_zero : fdCounterSrc.IsForgetful 0 :=
  isForgetful_zero_of_empty_inputs _ rfl

/-- `fdCounterSrc` has finite delay (`HasFiniteDelay`). -/
theorem fdCounterSrc_hasFiniteDelay : fdCounterSrc.HasFiniteDelay := by
  classical
  rw [IntervalModule.hasFiniteDelay_iff]
  intro J inp out hnot
  let pI : J → Bool := out ⟨FdCounterPort.p, by simp⟩
  let qI : J → Bool := out ⟨FdCounterPort.q, by simp⟩
  -- Helper: packaging a valid full-line extension `(p, q)` contradicts `hnot`.
  have mkExt : ∀ (p q : Signal),
      IsOpen { t : ℝ | p t = true } →
      (p 0 = true ∧ 0 < fdRunLen p → q (1 / fdRunLen p) = true) →
      (¬ (p 0 = true ∧ 0 < fdRunLen p) → q 0 = true) →
      (∀ t : J, p t.1 = pI t) → (∀ t : J, q t.1 = qI t) → False := by
    intro p q hopen hpos hneg hp hq
    apply hnot
    let outFull : ({FdCounterPort.p, FdCounterPort.q} : Set FdCounterPort) → Signal := fun port ↦
      if port.1 = FdCounterPort.p then p else q
    refine ⟨fun port ↦ port.2.elim, outFull, ⟨hopen, hpos, hneg⟩,
      funext fun port ↦ port.2.elim, ?_⟩
    funext ⟨port, hport⟩ t
    simp only [fdCounterSrcBasic_outputs, Set.mem_insert_iff, Set.mem_singleton_iff] at hport
    rcases hport with rfl | rfl
    · exact hp t
    · exact hq t
  -- Case 1: `{t : J | pI t = true}` is NOT open in the subtype topology of `J`.
  by_cases hopenJ : IsOpen { t : J | pI t = true }
  · -- Case 2: `{t : J | pI t = true}` IS open in `J`, so it equals `U ∩ J` for open `U ⊆ ℝ`.
    obtain ⟨U, hUopen, hUeq⟩ := isOpen_induced_iff.mp hopenJ
    have hU_iff : ∀ t : J, t.1 ∈ U ↔ pI t = true := fun t ↦ by
      have h := Set.ext_iff.mp hUeq t
      simpa using h
    -- Subcase 2a: `0 ∉ J`.
    by_cases h0J : (0 : ℝ) ∈ J
    · -- Subcase 2b: `0 ∈ J` and `pI 0 = false`.
      by_cases hp0 : pI ⟨0, h0J⟩ = true
      · -- Subcase 2c: `0 ∈ J` and `pI 0 = true`.
        have h0U : (0 : ℝ) ∈ U := (hU_iff ⟨0, h0J⟩).mpr hp0
        obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp hUopen 0 h0U
        let ε₀ : ℝ := min ε 1
        have hε₀_pos : 0 < ε₀ := lt_min hεpos (by norm_num)
        have hε₀_ball : ∀ x : ℝ, |x| < ε₀ → x ∈ U := fun x hx ↦ by
          apply hεsub
          rw [Metric.mem_ball, Real.dist_eq, sub_zero]
          exact lt_of_lt_of_le hx (min_le_left _ _)
        let F : Set ℝ := { t : ℝ | ∃ ht : t ∈ J, 0 < t ∧ t ≤ 1 ∧ pI ⟨t, ht⟩ = false }
        by_cases hFne : F.Nonempty
        · -- `F` is nonempty: `r₀ = sInf F ∈ (0, 1] ∩ J`, `pI r₀ = false`, `pI = true` on `[0, r₀)`.
          have hFlb : ∀ t ∈ F, ε₀ ≤ t := by
            rintro t ⟨htJ, htpos, _, hpf⟩
            by_contra hlt
            have habs : |t| < ε₀ := by rw [abs_of_pos htpos]; exact not_le.mp hlt
            have hpt : pI ⟨t, htJ⟩ = true := (hU_iff ⟨t, htJ⟩).mp (hε₀_ball t habs)
            exact Bool.false_ne_true (hpf.symm.trans hpt)
          let r₀ : ℝ := sInf F
          have hFbb : BddBelow F := ⟨ε₀, hFlb⟩
          have hr₀_ge : ε₀ ≤ r₀ := le_csInf hFne hFlb
          have hr₀_pos : 0 < r₀ := lt_of_lt_of_le hε₀_pos hr₀_ge
          obtain ⟨t₁, ht₁F⟩ := hFne
          obtain ⟨ht₁J, ht₁pos, ht₁_le1, ht₁f⟩ := ht₁F
          have hr₀_le_t₁ : r₀ ≤ t₁ := csInf_le hFbb ⟨ht₁J, ht₁pos, ht₁_le1, ht₁f⟩
          have hr₀_le1 : r₀ ≤ 1 := hr₀_le_t₁.trans ht₁_le1
          have hr₀J : r₀ ∈ J := J.ordConnected.out h0J ht₁J ⟨le_of_lt hr₀_pos, hr₀_le_t₁⟩
          have hr₀_false : pI ⟨r₀, hr₀J⟩ = false := by
            by_contra hne
            have htrue : pI ⟨r₀, hr₀J⟩ = true := Bool.eq_true_of_not_eq_false hne
            have hr₀U : r₀ ∈ U := (hU_iff ⟨r₀, hr₀J⟩).mpr htrue
            obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp hUopen r₀ hr₀U
            obtain ⟨t, htF, ht_lt⟩ := (csInf_lt_iff hFbb ⟨t₁, ht₁J, ht₁pos, ht₁_le1, ht₁f⟩).mp
              (show r₀ < r₀ + δ by linarith)
            have ht_ge : r₀ ≤ t := csInf_le hFbb htF
            have ht_ball : t ∈ Metric.ball r₀ δ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_ge)]
              linarith
            obtain ⟨htJ, _, _, htf⟩ := htF
            exact Bool.false_ne_true (htf.symm.trans ((hU_iff ⟨t, htJ⟩).mp (hδsub ht_ball)))
          have hr₀_true_lt : ∀ t ∈ Set.Ico (0 : ℝ) r₀, ∃ ht : t ∈ J, pI ⟨t, ht⟩ = true := by
            intro t ht
            have htJ : t ∈ J := J.ordConnected.out h0J hr₀J ⟨ht.1, le_of_lt ht.2⟩
            refine ⟨htJ, ?_⟩
            rcases eq_or_lt_of_le ht.1 with rfl | htpos
            · exact hp0
            · by_contra hne
              have htf : pI ⟨t, htJ⟩ = false := Bool.eq_false_iff.mpr hne
              have htF : t ∈ F := ⟨htJ, htpos, le_trans (le_of_lt ht.2) hr₀_le1, htf⟩
              exact not_le.mpr ht.2 (csInf_le hFbb htF)
          let p : Signal := fun t ↦ decide (t ∈ U)
          have hp_eq : ∀ t : J, p t.1 = pI t := fun t ↦ by
            cases hpt : pI t with
            | true => simp [p, (hU_iff t).mpr hpt]
            | false =>
              have hnotU : t.1 ∉ U := fun hU ↦
                Bool.false_ne_true (hpt.symm.trans ((hU_iff t).mp hU))
              simp [p, hnotU]
          have hrun_p : fdRunLen p = r₀ := by
            apply fdRunLen_eq_of_first_false hr₀_pos hr₀_le1
            · intro t ht
              obtain ⟨htJ, hpt⟩ := hr₀_true_lt t ht
              exact (hp_eq ⟨t, htJ⟩).trans hpt
            · exact (hp_eq ⟨r₀, hr₀J⟩).trans hr₀_false
          by_cases hinvJ : 1 / r₀ ∈ J
          · have hqinv_false : qI ⟨1 / r₀, hinvJ⟩ = false := by
              by_contra hne
              have hqinv : qI ⟨1 / r₀, hinvJ⟩ = true := Bool.eq_true_of_not_eq_false hne
              let q : Signal := fun t ↦ if ht : t ∈ J then qI ⟨t, ht⟩ else true
              exact mkExt p q (by simpa [p] using hUopen)
                (fun _ ↦ by
                  rw [hrun_p]
                  exact (dite_eq_left_of_eq_true (eq_true hinvJ)).trans hqinv)
                (fun h ↦ (h ⟨(hp_eq ⟨0, h0J⟩).trans hp0, hrun_p ▸ hr₀_pos⟩).elim)
                hp_eq (fun t ↦ dite_eq_left_of_eq_true (eq_true t.2))
            have hinv_ge1 : (1 : ℝ) ≤ 1 / r₀ := (one_le_div hr₀_pos).mpr hr₀_le1
            have hsub : TimeInterval.Icc 0 (1 / r₀) ≤ J := fun s hs ↦
              J.ordConnected.out h0J hinvJ (TimeInterval.mem_Icc.mp hs)
            refine ⟨TimeInterval.Icc 0 (1 / r₀), hsub, TimeInterval.isCompact_Icc _ _, ?_⟩
            rintro ⟨_, outFull, ⟨_, hpos, _⟩, _, hout_eq⟩
            have h0I : (0 : ℝ) ∈ TimeInterval.Icc 0 (1 / r₀) :=
              TimeInterval.mem_Icc.mpr ⟨le_rfl, by linarith⟩
            have hr₀I : r₀ ∈ TimeInterval.Icc 0 (1 / r₀) :=
              TimeInterval.mem_Icc.mpr ⟨le_of_lt hr₀_pos, hr₀_le1.trans hinv_ge1⟩
            have hinvI : 1 / r₀ ∈ TimeInterval.Icc 0 (1 / r₀) :=
              TimeInterval.mem_Icc.mpr ⟨by linarith, le_rfl⟩
            have hrun_full : fdRunLen (outFull ⟨FdCounterPort.p, by simp⟩) = r₀ := by
              apply fdRunLen_eq_of_first_false hr₀_pos hr₀_le1
              · intro t ht
                have htI : t ∈ TimeInterval.Icc 0 (1 / r₀) :=
                  TimeInterval.mem_Icc.mpr ⟨ht.1, le_trans (le_of_lt ht.2) (hr₀_le1.trans hinv_ge1)⟩
                obtain ⟨htJ, hpt⟩ := hr₀_true_lt t ht
                exact (congrFun (congrFun hout_eq ⟨FdCounterPort.p, by simp⟩) ⟨t, htI⟩).trans hpt
              · exact (congrFun (congrFun hout_eq ⟨FdCounterPort.p, by simp⟩)
                  ⟨r₀, hr₀I⟩).trans hr₀_false
            have hp0_full : outFull ⟨FdCounterPort.p, by simp⟩ 0 = true :=
              (congrFun (congrFun hout_eq ⟨FdCounterPort.p, by simp⟩) ⟨0, h0I⟩).trans hp0
            let pF : Signal := outFull ⟨FdCounterPort.p, by simp⟩
            let qF : Signal := outFull ⟨FdCounterPort.q, by simp⟩
            have hpos' : pF 0 = true ∧ 0 < fdRunLen pF → qF (1 / fdRunLen pF) = true := hpos
            have hrun_pF : fdRunLen pF = r₀ := hrun_full
            have hqinv_full : qF (1 / r₀) = true := by
              have h := hpos' ⟨hp0_full, hrun_pF ▸ hr₀_pos⟩
              rwa [hrun_pF] at h
            have hag := congrFun (congrFun hout_eq ⟨FdCounterPort.q, by simp⟩) ⟨1 / r₀, hinvI⟩
            exact Bool.false_ne_true (hqinv_false.symm.trans (hag.symm.trans hqinv_full))
          · let q : Signal := fun t ↦ if ht : t ∈ J then qI ⟨t, ht⟩ else true
            exact (mkExt p q (by simpa [p] using hUopen)
              (fun _ ↦ by
                rw [hrun_p]
                exact dite_eq_right_of_eq_false (eq_false hinvJ))
              (fun h ↦ (h ⟨(hp_eq ⟨0, h0J⟩).trans hp0, hrun_p ▸ hr₀_pos⟩).elim)
              hp_eq (fun t ↦ dite_eq_left_of_eq_true (eq_true t.2))).elim
        · -- `F` is empty: `pI t = true` for all `t ∈ J ∩ [0, 1]`.
          have hI_true : ∀ (t : J), 0 ≤ t.1 → t.1 ≤ 1 → pI t = true := by
            intro t ht0 ht1
            rcases eq_or_lt_of_le ht0 with heq | htpos
            · exact (congrArg pI (Subtype.ext heq.symm)).trans hp0
            · by_contra hne
              exact hFne ⟨t.1, t.2, htpos, ht1, Bool.eq_false_iff.mpr hne⟩
          by_cases h1J : (1 : ℝ) ∈ J
          · have hq1_false : qI ⟨1, h1J⟩ = false := by
              by_contra hne
              have hq1 : qI ⟨1, h1J⟩ = true := Bool.eq_true_of_not_eq_false hne
              let p : Signal := fun t ↦ decide (t ∈ U)
              let q : Signal := fun t ↦ if ht : t ∈ J then qI ⟨t, ht⟩ else true
              have hp_eq : ∀ t : J, p t.1 = pI t := fun t ↦ by
                cases hpt : pI t with
                | true => simp [p, (hU_iff t).mpr hpt]
                | false =>
                  have hnotU : t.1 ∉ U := fun hU ↦
                    Bool.false_ne_true (hpt.symm.trans ((hU_iff t).mp hU))
                  simp [p, hnotU]
              have hrun_p : fdRunLen p = 1 := fdRunLen_eq_one_of_Icc fun t ht ↦ by
                have htJ : t ∈ J := J.ordConnected.out h0J h1J ht
                exact (hp_eq ⟨t, htJ⟩).trans (hI_true ⟨t, htJ⟩ ht.1 ht.2)
              exact mkExt p q (by simpa [p] using hUopen)
                (fun _ ↦ by
                  rw [hrun_p, div_one]
                  exact (dite_eq_left_of_eq_true (eq_true h1J)).trans hq1)
                (fun h ↦ (h ⟨(hp_eq ⟨0, h0J⟩).trans hp0, by rw [hrun_p]; norm_num⟩).elim)
                hp_eq (fun t ↦ dite_eq_left_of_eq_true (eq_true t.2))
            have hsub : TimeInterval.Icc 0 1 ≤ J := fun s hs ↦
              J.ordConnected.out h0J h1J (TimeInterval.mem_Icc.mp hs)
            refine ⟨TimeInterval.Icc 0 1, hsub, TimeInterval.isCompact_Icc 0 1, ?_⟩
            rintro ⟨_, outFull, ⟨_, hpos, _⟩, _, hout_eq⟩
            have hrun_full : fdRunLen (outFull ⟨FdCounterPort.p, by simp⟩) = 1 :=
              fdRunLen_eq_one_of_Icc fun t ht ↦ by
                have htI : t ∈ TimeInterval.Icc 0 1 := TimeInterval.mem_Icc.mpr ht
                exact (congrFun (congrFun hout_eq ⟨FdCounterPort.p, by simp⟩) ⟨t, htI⟩).trans
                  (hI_true ⟨t, hsub htI⟩ ht.1 ht.2)
            have hp0_full : outFull ⟨FdCounterPort.p, by simp⟩ 0 = true :=
              (congrFun (congrFun hout_eq ⟨FdCounterPort.p, by simp⟩)
                ⟨0, TimeInterval.mem_Icc.mpr ⟨le_rfl, by norm_num⟩⟩).trans hp0
            let pF : Signal := outFull ⟨FdCounterPort.p, by simp⟩
            let qF : Signal := outFull ⟨FdCounterPort.q, by simp⟩
            have hpos' : pF 0 = true ∧ 0 < fdRunLen pF → qF (1 / fdRunLen pF) = true := hpos
            have hrun_pF : fdRunLen pF = 1 := hrun_full
            have hq1_full : qF 1 = true := by
              have h := hpos' ⟨hp0_full, by rw [hrun_pF]; norm_num⟩
              rwa [hrun_pF, div_one] at h
            have hag := congrFun (congrFun hout_eq ⟨FdCounterPort.q, by simp⟩)
              ⟨1, TimeInterval.mem_Icc.mpr ⟨by norm_num, le_rfl⟩⟩
            exact Bool.false_ne_true (hq1_false.symm.trans (hag.symm.trans hq1_full))
          · -- `1 ∉ J`: extend `U` to `U ∪ (-ε₀, 2)` and set `q 1 = true`.
            have hJ_lt1 : ∀ t : J, t.1 < 1 := fun t ↦ by
              by_contra hge
              exact h1J (J.ordConnected.out h0J t.2 ⟨by norm_num, not_lt.mp hge⟩)
            let U' : Set ℝ := U ∪ Set.Ioo (-ε₀) 2
            have hU'open : IsOpen U' := hUopen.union isOpen_Ioo
            let p : Signal := fun t ↦ decide (t ∈ U')
            let q : Signal := fun t ↦ if ht : t ∈ J then qI ⟨t, ht⟩ else true
            have hp_eq : ∀ t : J, p t.1 = pI t := fun t ↦ by
              cases hpt : pI t with
              | true =>
                have htU' : t.1 ∈ U' := Or.inl ((hU_iff t).mpr hpt)
                simp [p, htU']
              | false =>
                have hnotU' : t.1 ∉ U' := by
                  rintro (htU | htIoo)
                  · exact Bool.false_ne_true (hpt.symm.trans ((hU_iff t).mp htU))
                  · by_cases hlt : t.1 < ε₀
                    · have habs : |t.1| < ε₀ := abs_lt.mpr ⟨htIoo.1, hlt⟩
                      exact Bool.false_ne_true (hpt.symm.trans ((hU_iff t).mp (hε₀_ball t.1 habs)))
                    · have ht0 : 0 ≤ t.1 := le_trans (le_of_lt hε₀_pos) (not_lt.mp hlt)
                      exact Bool.false_ne_true
                        (hpt.symm.trans (hI_true t ht0 (le_of_lt (hJ_lt1 t))))
                simp [p, hnotU']
            have hrun_p : fdRunLen p = 1 := fdRunLen_eq_one_of_Icc fun t ht ↦ by
              have htU' : t ∈ U' := Or.inr ⟨by linarith [ht.1], by linarith [ht.2]⟩
              simp [p, htU']
            exact (mkExt p q (by simpa [p] using hU'open)
              (fun _ ↦ by
                rw [hrun_p, div_one]
                exact dite_eq_right_of_eq_false (eq_false h1J))
              (fun h ↦ (h ⟨(hp_eq ⟨0, h0J⟩).trans hp0, by rw [hrun_p]; norm_num⟩).elim)
              hp_eq (fun t ↦ dite_eq_left_of_eq_true (eq_true t.2))).elim
      · -- `0 ∈ J` and `pI 0 = false`: must have `qI 0 = false`, caught on `[0, 0]`.
        have hq0_false : qI ⟨0, h0J⟩ = false := by
          by_contra hne
          have hq0 : qI ⟨0, h0J⟩ = true := Bool.eq_true_of_not_eq_false hne
          let p : Signal := fun t ↦ decide (t ∈ U)
          let q : Signal := fun t ↦ if ht : t ∈ J then qI ⟨t, ht⟩ else true
          have hp_eq : ∀ t : J, p t.1 = pI t := fun t ↦ by
            cases hpt : pI t with
            | true => simp [p, (hU_iff t).mpr hpt]
            | false =>
              have hnotU : t.1 ∉ U := fun hU ↦
                Bool.false_ne_true (hpt.symm.trans ((hU_iff t).mp hU))
              simp [p, hnotU]
          have hp0_eq : p 0 = false := (hp_eq ⟨0, h0J⟩).trans (Bool.eq_false_iff.mpr hp0)
          exact mkExt p q (by simpa [p] using hUopen)
            (fun h ↦ (Bool.false_ne_true (hp0_eq.symm.trans h.1)).elim)
            (fun _ ↦ by simpa [q, h0J] using hq0) hp_eq
            (fun t ↦ dite_eq_left_of_eq_true (eq_true t.2))
        have hsub : TimeInterval.Icc 0 0 ≤ J := fun s hs ↦ by
          have hs' := TimeInterval.mem_Icc.mp hs
          exact (le_antisymm hs'.2 hs'.1) ▸ h0J
        refine ⟨TimeInterval.Icc 0 0, hsub, TimeInterval.isCompact_Icc 0 0, ?_⟩
        rintro ⟨_, outFull, ⟨_, _, hneg⟩, _, hout_eq⟩
        have h0I : (0 : ℝ) ∈ TimeInterval.Icc 0 0 := TimeInterval.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
        have hp_ag := congrFun (congrFun hout_eq ⟨FdCounterPort.p, by simp⟩) ⟨0, h0I⟩
        have hq_ag := congrFun (congrFun hout_eq ⟨FdCounterPort.q, by simp⟩) ⟨0, h0I⟩
        have hp_f : outFull ⟨FdCounterPort.p, by simp⟩ 0 = false :=
          hp_ag.trans (Bool.eq_false_iff.mpr hp0)
        have hq_t : outFull ⟨FdCounterPort.q, by simp⟩ 0 = true :=
          hneg fun h ↦ Bool.false_ne_true (hp_f.symm.trans h.1)
        exact Bool.false_ne_true (hq0_false.symm.trans (hq_ag.symm.trans hq_t))
    · -- `0 ∉ J`: replace `U` by `U \ {0}` and set `q 0 = true`.
      let U' : Set ℝ := U \ {0}
      have hU'open : IsOpen U' := hUopen.sdiff isClosed_singleton
      let p : Signal := fun t ↦ decide (t ∈ U')
      let q : Signal := fun t ↦ if ht : t ∈ J then qI ⟨t, ht⟩ else true
      have hp_eq : ∀ t : J, p t.1 = pI t := fun t ↦ by
        have hne0 : t.1 ≠ 0 := fun h0 ↦ h0J (h0 ▸ t.2)
        have hmemU' : t.1 ∈ U' ↔ t.1 ∈ U := by simp [U', hne0]
        cases hpt : pI t with
        | true => simp [p, hmemU', (hU_iff t).mpr hpt]
        | false =>
          have hnotU : t.1 ∉ U := fun hU ↦ Bool.false_ne_true (hpt.symm.trans ((hU_iff t).mp hU))
          simp [p, hmemU', hnotU]
      have hp0_f : p 0 = false := by simp [p, U']
      exact (mkExt p q (by simpa [p] using hU'open)
        (fun h ↦ (Bool.false_ne_true (hp0_f.symm.trans h.1)).elim)
        (fun _ ↦ dite_eq_right_of_eq_false (eq_false h0J)) hp_eq
        (fun t ↦ dite_eq_left_of_eq_true (eq_true t.2))).elim
  · -- Case 1: `{t : J | pI t = true}` is NOT open in `J`.
    rw [Metric.isOpen_iff] at hopenJ
    push Not at hopenJ
    obtain ⟨t₀, ht₀_true, hbad⟩ := hopenJ
    have hside : (∀ δ > 0, ∃ s : J, t₀.1 < s.1 ∧ s.1 < t₀.1 + δ ∧ pI s = false) ∨
        (∀ δ > 0, ∃ s : J, t₀.1 - δ < s.1 ∧ s.1 < t₀.1 ∧ pI s = false) := by
      by_contra hboth
      push Not at hboth
      obtain ⟨⟨δ₁, hδ₁, hnoR⟩, ⟨δ₂, hδ₂, hnoL⟩⟩ := hboth
      have hnot_sub : ¬ Metric.ball t₀ (min δ₁ δ₂) ⊆ { t : J | pI t = true } :=
        hbad (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
      rw [Set.not_subset] at hnot_sub
      obtain ⟨s, hs_ball, hs_nottrue⟩ := hnot_sub
      have hs_false : pI s = false := Bool.eq_false_iff.mpr hs_nottrue
      have hdist : |s.1 - t₀.1| < min δ₁ δ₂ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hs_ball
      have habs := abs_lt.mp hdist
      rcases lt_trichotomy s.1 t₀.1 with hlt | heq | hgt
      · exact Bool.false_ne_true (hs_false.symm.trans
          (Bool.eq_true_of_not_eq_false (hnoL s (by linarith [habs.1, min_le_right δ₁ δ₂]) hlt)))
      · exact Bool.false_ne_true (hs_false.symm.trans
          (congrArg pI (Subtype.ext heq) |>.trans ht₀_true))
      · exact Bool.false_ne_true (hs_false.symm.trans
          (Bool.eq_true_of_not_eq_false (hnoR s hgt (by linarith [habs.2, min_le_left δ₁ δ₂]))))
    rcases hside with hright | hleft
    · obtain ⟨s₁, hs₁_gt, _, _⟩ := hright 1 (by norm_num)
      have hsub : TimeInterval.Icc t₀.1 s₁.1 ≤ J := fun x hx ↦
        J.ordConnected.out t₀.2 s₁.2 (TimeInterval.mem_Icc.mp hx)
      refine ⟨TimeInterval.Icc t₀.1 s₁.1, hsub, TimeInterval.isCompact_Icc _ _, ?_⟩
      rintro ⟨_, outFull, ⟨hopen, _, _⟩, _, hout_eq⟩
      have ht₀I : t₀.1 ∈ TimeInterval.Icc t₀.1 s₁.1 :=
        TimeInterval.mem_Icc.mpr ⟨le_rfl, le_of_lt hs₁_gt⟩
      have hfull_t₀ : outFull ⟨FdCounterPort.p, by simp⟩ t₀.1 = true :=
        (congrFun (congrFun hout_eq ⟨FdCounterPort.p, by simp⟩) ⟨t₀.1, ht₀I⟩).trans ht₀_true
      obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp hopen t₀.1 hfull_t₀
      obtain ⟨s, hs_gt, hs_lt, hs_false⟩ :=
        hright (min ε (s₁.1 - t₀.1)) (lt_min hεpos (by linarith))
      have hs_le_s1 : s.1 ≤ s₁.1 := by linarith [min_le_right ε (s₁.1 - t₀.1)]
      have hsI : s.1 ∈ TimeInterval.Icc t₀.1 s₁.1 :=
        TimeInterval.mem_Icc.mpr ⟨le_of_lt hs_gt, hs_le_s1⟩
      have hs_ball : s.1 ∈ Metric.ball t₀.1 ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
        exact lt_of_lt_of_le (by linarith) (min_le_left ε (s₁.1 - t₀.1))
      have hfull_s : outFull ⟨FdCounterPort.p, by simp⟩ s.1 = true := hεsub hs_ball
      have hag_s := congrFun (congrFun hout_eq ⟨FdCounterPort.p, by simp⟩) ⟨s.1, hsI⟩
      exact Bool.false_ne_true (hs_false.symm.trans (hag_s.symm.trans hfull_s))
    · obtain ⟨s₁, _, hs₁_lt, _⟩ := hleft 1 (by norm_num)
      have hsub : TimeInterval.Icc s₁.1 t₀.1 ≤ J := fun x hx ↦
        J.ordConnected.out s₁.2 t₀.2 (TimeInterval.mem_Icc.mp hx)
      refine ⟨TimeInterval.Icc s₁.1 t₀.1, hsub, TimeInterval.isCompact_Icc _ _, ?_⟩
      rintro ⟨_, outFull, ⟨hopen, _, _⟩, _, hout_eq⟩
      have ht₀I : t₀.1 ∈ TimeInterval.Icc s₁.1 t₀.1 :=
        TimeInterval.mem_Icc.mpr ⟨le_of_lt hs₁_lt, le_rfl⟩
      have hfull_t₀ : outFull ⟨FdCounterPort.p, by simp⟩ t₀.1 = true :=
        (congrFun (congrFun hout_eq ⟨FdCounterPort.p, by simp⟩) ⟨t₀.1, ht₀I⟩).trans ht₀_true
      obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp hopen t₀.1 hfull_t₀
      obtain ⟨s, hs_gt, hs_lt, hs_false⟩ :=
        hleft (min ε (t₀.1 - s₁.1)) (lt_min hεpos (by linarith))
      have hs_ge_s1 : s₁.1 ≤ s.1 := by linarith [min_le_right ε (t₀.1 - s₁.1)]
      have hsI : s.1 ∈ TimeInterval.Icc s₁.1 t₀.1 :=
        TimeInterval.mem_Icc.mpr ⟨hs_ge_s1, le_of_lt hs_lt⟩
      have hs_ball : s.1 ∈ Metric.ball t₀.1 ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
        exact lt_of_lt_of_le (by linarith) (min_le_left ε (t₀.1 - s₁.1))
      have hfull_s : outFull ⟨FdCounterPort.p, by simp⟩ s.1 = true := hεsub hs_ball
      have hag_s := congrFun (congrFun hout_eq ⟨FdCounterPort.p, by simp⟩) ⟨s.1, hsI⟩
      exact Bool.false_ne_true (hs_false.symm.trans (hag_s.symm.trans hfull_s))

@[simp]
theorem fdCounterProj_inputs : fdCounterProj.inputs = {.p, .q} :=
  rfl

@[simp]
theorem fdCounterProj_outputs : fdCounterProj.outputs = {.y} :=
  rfl

/-- Characterization of interval feasibility for `fdCounterProj`. -/
theorem mem_fdCounterProj_spec {I : TimeInterval}
    {inp : fdCounterProj.inputs → I → Bool} {out : fdCounterProj.outputs → I → Bool} :
    out ∈ fdCounterProj.spec I inp ↔
      ∀ t : I, out ⟨FdCounterPort.y, Set.mem_singleton _⟩ t = inp ⟨FdCounterPort.q, by simp⟩ t := by
  classical
  constructor
  · rintro ⟨inp', out', hspec, hinp, hout⟩ t
    have h1 := congrFun (congrFun hout ⟨FdCounterPort.y, Set.mem_singleton _⟩) t
    have h2 := congrFun (congrFun hinp ⟨FdCounterPort.q, by simp⟩) t
    exact h1.symm.trans ((hspec t.1).trans h2)
  · intro h
    let inp' : ({FdCounterPort.p, FdCounterPort.q} : Set FdCounterPort) → Signal := fun port t ↦
      if ht : t ∈ I then inp port ⟨t, ht⟩ else false
    let out' : ({FdCounterPort.y} : Set FdCounterPort) → Signal :=
      fun _ t ↦ inp' ⟨FdCounterPort.q, by simp⟩ t
    refine ⟨inp', out', fun _ ↦ rfl, ?_, ?_⟩
    · funext port ⟨t, ht⟩
      exact dite_eq_left_of_eq_true (eq_true ht)
    · funext ⟨port, hp⟩ ⟨t, ht⟩
      obtain rfl : port = FdCounterPort.y := Set.mem_singleton_iff.mp hp
      exact (dite_eq_left_of_eq_true (eq_true ht)).trans (h ⟨t, ht⟩).symm

/-- `fdCounterProj` is `0`-forgetful. -/
theorem fdCounterProj_isForgetful_zero : fdCounterProj.IsForgetful 0 := by
  rw [IntervalModule.isForgetful_iff]
  refine ⟨le_rfl, fun t₁ t₂ _ inpI outI houtI inp' hinp' ↦ ?_⟩
  have hchar := mem_fdCounterProj_spec.mp houtI
  let out' : ({FdCounterPort.y} : Set FdCounterPort) → Signal :=
    fun _ t ↦ inp' ⟨FdCounterPort.q, by simp⟩ t
  refine ⟨out', BasicModule.mem_toIntervalModule_toBasicModule_spec.mpr (fun _ ↦ rfl), ?_⟩
  funext ⟨port, hp⟩ ⟨t, ht⟩
  obtain rfl : port = FdCounterPort.y := Set.mem_singleton_iff.mp hp
  have htI : t ∈ TimeInterval.Icc t₁ t₂ := by simpa using ht
  have h1 := congrFun (congrFun hinp' ⟨FdCounterPort.q, by simp⟩) ⟨t, htI⟩
  exact h1.trans (hchar ⟨t, htI⟩).symm

/-- `fdCounterProj` has bounded delay with bound `0` (hence finite delay). -/
theorem fdCounterProj_hasBoundedDelay_zero : fdCounterProj.HasBoundedDelay 0 :=
  hasBoundedDelay_zero_of_pointwise
    (fun inp out ↦ out ⟨FdCounterPort.y, Set.mem_singleton _⟩ = inp ⟨FdCounterPort.q, by simp⟩)
    (fun _ _ _ ↦ mem_fdCounterProj_spec)

/-- Submodule map of the 2-submodule FD non-preservation counterexample. -/
@[expose] def fdNotPreservedSub : FdCounterSub → IntervalModule FdCounterPort
  | .src => fdCounterSrc
  | .proj => fdCounterProj

/-- Feedback-free compound module composed of two extendible, `0`-forgetful, FD submodules whose
compound module is NOT FD (refuting Corollary 2, Sentence 1, `cor:presBD`, `main.tex:1717-1719`). -/
@[expose] def fdNotPreservedCompound : CompoundModule FdCounterPort FdCounterSub where
  inputs := ∅
  outputs := {.y}
  sub := fdNotPreservedSub
  outputs_disjoint := by
    intro s₁ s₂ hne
    rw [Set.disjoint_left]
    intro port hp₁ hp₂
    cases s₁ <;> cases s₂ <;> simp_all [fdNotPreservedSub, fdCounterSrc, fdCounterSrcBasic,
      fdCounterProj, fdCounterProjBasic]
  inputs_disjoint_outputs := fun _ ↦ Set.empty_disjoint _
  outputs_driven := by
    intro port hp
    obtain rfl : port = .y := Set.mem_singleton_iff.mp hp
    exact ⟨.proj, by simp [fdNotPreservedSub, fdCounterProj, fdCounterProjBasic]⟩
  inputs_driven := by
    intro s port hp
    cases s with
    | src =>
      simp only [fdNotPreservedSub, fdCounterSrc, BasicModule.toIntervalModule_inputs,
        fdCounterSrcBasic] at hp
      exact hp.elim
    | proj =>
      simp only [fdNotPreservedSub, fdCounterProj_inputs, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl <;>
        exact Or.inr ⟨.src, by simp [fdNotPreservedSub, fdCounterSrc, fdCounterSrcBasic]⟩

/-- **Case-2 Refutation of Corollary 2, Sentence 1 (`cor:presBD`, `main.tex:1717-1719`)**:
`fdNotPreservedCompound` is feedback-free (acyclic circuit graph, all submodules `0`-forgetful),
every submodule is extendible and has finite delay (`HasFiniteDelay`), yet the compound module does
NOT have finite delay. -/
theorem not_preserves_hasFiniteDelay_feedbackFree :
    fdNotPreservedCompound.IsFeedbackFree ∧
    (∀ s : FdCounterSub, (fdNotPreservedCompound.sub s).IsExtendible) ∧
    (∀ s : FdCounterSub, (fdNotPreservedCompound.sub s).HasFiniteDelay) ∧
    ¬ fdNotPreservedCompound.toIntervalModule.HasFiniteDelay := by
  classical
  refine ⟨CompoundModule.isFeedbackFree_iff _ |>.mpr ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro s
    cases s with
    | src => exact ⟨0, fdCounterSrc_isForgetful_zero⟩
    | proj => exact ⟨0, fdCounterProj_isForgetful_zero⟩
  · refine Relation.acyclic_of_rank
      (f := fun s : FdCounterSub ↦ match s with | .src => 0 | .proj => 1) ?_
    intro s₁ s₂ hadj
    rw [CompoundModule.circuitGraph_adj_iff] at hadj
    obtain ⟨port, hp₁, hp₂⟩ := hadj
    cases s₁ <;> cases s₂ <;>
      simp_all [fdNotPreservedCompound, fdNotPreservedSub, fdCounterSrc, fdCounterSrcBasic,
        fdCounterProj, fdCounterProjBasic]
  · intro s
    cases s <;> exact BasicModule.toIntervalModule_isExtendible _
  · intro s
    cases s with
    | src => exact fdCounterSrc_hasFiniteDelay
    | proj => exact fdCounterProj_hasBoundedDelay_zero.hasFiniteDelay
  · intro hfd
    rw [IntervalModule.hasFiniteDelay_iff] at hfd
    -- The all-`false` output on `ℝ` is infeasible on `ℝ` yet feasible on every compact `I`.
    have hnot : (fun _ : fdNotPreservedCompound.toIntervalModule.outputs ↦
        fun _ : TimeInterval.univ ↦ false) ∉
        fdNotPreservedCompound.toIntervalModule.spec TimeInterval.univ
          (fun port ↦ port.2.elim) := by
      rintro ⟨w, hwsub, _, hwout⟩
      have hproj := mem_fdCounterProj_spec.mp (hwsub .proj)
      obtain ⟨_, outS, ⟨_, hpos, hneg⟩, _, houtS⟩ := hwsub .src
      have hq_zero : ∀ t : ℝ, outS ⟨FdCounterPort.q, by simp⟩ t = false := fun t ↦ by
        have h1 := congrFun (congrFun houtS ⟨FdCounterPort.q, by simp⟩) ⟨t, TimeInterval.mem_univ t⟩
        have h2 := hproj ⟨t, TimeInterval.mem_univ t⟩
        have h3 := congrFun (hwout ⟨FdCounterPort.y, Set.mem_singleton _⟩)
          ⟨t, TimeInterval.mem_univ t⟩
        exact h1.trans (h2.symm.trans h3)
      by_cases hcond : outS ⟨FdCounterPort.p, by simp⟩ 0 = true ∧
          0 < fdRunLen (outS ⟨FdCounterPort.p, by simp⟩)
      · exact Bool.false_ne_true ((hq_zero _).symm.trans (hpos hcond))
      · exact Bool.false_ne_true ((hq_zero 0).symm.trans (hneg hcond))
    obtain ⟨I, hIU, hcomp, hnotI⟩ := hfd TimeInterval.univ (fun port ↦ port.2.elim) _ hnot
    apply hnotI
    by_cases hne : (I : Set ℝ).Nonempty
    · obtain ⟨a, b, hab, rfl⟩ := TimeInterval.exists_eq_Icc_of_isCompact_nonempty hcomp hne
      let M : ℝ := max 1 b + 1
      have hM_gt_b : b < M := by dsimp only [M]; linarith [le_max_right 1 b]
      have hM_ge2 : 2 ≤ M := by dsimp only [M]; linarith [le_max_left 1 b]
      have hM_pos : 0 < M := by linarith
      let ε : ℝ := 1 / M
      have hε_pos : 0 < ε := one_div_pos.mpr hM_pos
      have hε_le1 : ε ≤ 1 := by
        dsimp only [ε]
        rw [div_le_one hM_pos]
        linarith
      let pSig : Signal := fun t ↦ decide (t ∈ Set.Ioo (-ε) ε)
      let qSig : Signal := fun t ↦ decide (t = M)
      have hrun_p : fdRunLen pSig = ε := by
        apply fdRunLen_eq_of_first_false hε_pos hε_le1
        · intro t ht
          exact decide_eq_true_iff.mpr ⟨by linarith [ht.1], ht.2⟩
        · exact decide_eq_false_iff_not.mpr fun h ↦ lt_irrefl ε h.2
      let w : FdCounterPort → TimeInterval.Icc a b → Bool := fun port t ↦
        match port with
        | .p => pSig t.1
        | .q => false
        | .y => false
      refine ⟨w, fun s ↦ ?_, fun port ↦ port.2.elim, fun ⟨port, hp⟩ ↦ by
        obtain rfl : port = .y := Set.mem_singleton_iff.mp hp; rfl⟩
      cases s with
      | src =>
        let outS : fdCounterSrcBasic.outputs → Signal := fun port ↦
          if port.1 = FdCounterPort.p then pSig else qSig
        refine ⟨fun port ↦ port.2.elim, outS, ⟨?_, ?_, ?_⟩, funext fun port ↦ port.2.elim, ?_⟩
        · have hset : { t : ℝ | outS ⟨FdCounterPort.p, by simp⟩ t = true } = Set.Ioo (-ε) ε :=
            Set.ext fun t ↦ by simp [outS, pSig]
          rw [hset]
          exact isOpen_Ioo
        · intro _
          have hinv : 1 / fdRunLen pSig = M := by
            rw [hrun_p]
            dsimp only [ε]
            exact one_div_one_div M
          simp [outS, qSig, hinv]
        · intro h
          have hp0 : pSig 0 = true := decide_eq_true_iff.mpr ⟨by linarith, hε_pos⟩
          exact (h ⟨hp0, hrun_p ▸ hε_pos⟩).elim
        · funext ⟨port, hport⟩ ⟨t, ht⟩
          simp only [fdCounterSrcBasic_outputs, Set.mem_insert_iff, Set.mem_singleton_iff] at hport
          rcases hport with rfl | rfl
          · rfl
          · have ht_le : t ≤ b := (TimeInterval.mem_Icc.mp ht).2
            have hneM : t ≠ M := ne_of_lt (lt_of_le_of_lt ht_le hM_gt_b)
            change qSig t = false
            exact decide_eq_false_iff_not.mpr hneM
      | proj =>
        exact mem_fdCounterProj_spec.mpr fun _ ↦ rfl
    · -- Empty compact interval `I`: witnessed by `p ≡ false`, `q t = decide (t = 0)`.
      refine ⟨fun _ _ ↦ false, fun s ↦ ?_, fun port ↦ port.2.elim, fun ⟨port, hp⟩ ↦ by
        obtain rfl : port = .y := Set.mem_singleton_iff.mp hp; rfl⟩
      cases s with
      | src =>
        let outS : fdCounterSrcBasic.outputs → Signal := fun port ↦
          if port.1 = FdCounterPort.p then fun _ ↦ false else fun t ↦ decide (t = 0)
        refine ⟨fun port ↦ port.2.elim, outS, ⟨?_, ?_, ?_⟩, funext fun port ↦ port.2.elim, ?_⟩
        · simp [outS]
        · rintro ⟨h, _⟩
          exact (Bool.false_ne_true h).elim
        · intro _
          simp [outS]
        · funext _ ⟨t, ht⟩
          exact (hne ⟨t, ht⟩).elim
      | proj =>
        exact mem_fdCounterProj_spec.mpr fun _ ↦ rfl

/-! ### Corollary 2 (`cor:presBD`) Case-2 Refutation 2: BD Not Preserved in Feedback-Free
Composition (`main.tex:1720-1725`) -/

/-- Port identifiers for the 2-submodule BD non-preservation counterexample (`And ∘ Const`). -/
inductive BdCounterPort where
  | x
  | p
  | q
  deriving DecidableEq

/-- Submodule identifiers for the 2-submodule BD non-preservation counterexample. -/
inductive BdCounterSub where
  | const
  | gate
  deriving DecidableEq

/-- Submodule map of the 2-submodule BD non-preservation counterexample (`And ∘ Const`). -/
@[expose] def bdNotPreservedSub : BdCounterSub → IntervalModule BdCounterPort
  | .const => constModule .p
  | .gate => andGate .x .p .q

/-- Feedback-free compound module composed of `constModule` (`BD` with bound `1`) and `andGate`
(`BD` with bound `0`) whose compound module is NOT BD for any `B ≥ 0` (refuting Corollary 2,
Sentence 2, `cor:presBD`, `main.tex:1720-1725`). -/
@[expose] def bdNotPreservedCompound : CompoundModule BdCounterPort BdCounterSub where
  inputs := {.x}
  outputs := {.q}
  sub := bdNotPreservedSub
  outputs_disjoint := by
    intro s₁ s₂ hne
    rw [Set.disjoint_left]
    intro port hp₁ hp₂
    cases s₁ <;> cases s₂ <;> simp_all [bdNotPreservedSub]
  inputs_disjoint_outputs := by
    intro s
    rw [Set.disjoint_left]
    intro port hp₁ hp₂
    cases s <;> simp_all [bdNotPreservedSub]
  outputs_driven := by
    intro port hp
    obtain rfl : port = .q := Set.mem_singleton_iff.mp hp
    exact ⟨.gate, by simp [bdNotPreservedSub]⟩
  inputs_driven := by
    intro s port hp
    cases s with
    | const =>
      simp only [bdNotPreservedSub, constModule_inputs] at hp
      exact hp.elim
    | gate =>
      simp only [bdNotPreservedSub, andGate_inputs, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact Or.inl (Set.mem_singleton _)
      · exact Or.inr ⟨.const, by simp [bdNotPreservedSub]⟩

/-- **Case-2 Refutation of Corollary 2, Sentence 2 (`cor:presBD`, `main.tex:1720-1725`)**:
`bdNotPreservedCompound` is feedback-free (acyclic circuit graph, all submodules `0`-forgetful),
every submodule is basic extendible, causal, time-invariant, and bounded-delay (`const` with bound
`1`, `gate` with bound `0`), yet the compound module is NOT bounded-delay for ANY `B ≥ 0`. -/
theorem not_preserves_boundedDelay_feedbackFree :
    bdNotPreservedCompound.IsFeedbackFree ∧
    (∀ s : BdCounterSub, (bdNotPreservedCompound.sub s).IsExtendible) ∧
    (∀ s : BdCounterSub, (bdNotPreservedCompound.sub s).toBasicModule.IsCausal) ∧
    (∀ s : BdCounterSub, (bdNotPreservedCompound.sub s).toBasicModule.IsTimeInvariant) ∧
    (bdNotPreservedCompound.sub .const).HasBoundedDelay 1 ∧
    (bdNotPreservedCompound.sub .gate).HasBoundedDelay 0 ∧
    ¬ bdNotPreservedCompound.toIntervalModule.IsBoundedDelay := by
  classical
  refine ⟨CompoundModule.isFeedbackFree_iff _ |>.mpr ⟨?_, ?_⟩, ?_, ?_, ?_,
    constModule_hasBoundedDelay BdCounterPort.p,
    andGate_hasBoundedDelay_zero BdCounterPort.x BdCounterPort.p BdCounterPort.q, ?_⟩
  · intro s
    cases s with
    | const => exact ⟨0, constModule_isForgetful_zero BdCounterPort.p⟩
    | gate => exact ⟨0, andGate_isForgetful_zero BdCounterPort.x BdCounterPort.p BdCounterPort.q⟩
  · refine Relation.acyclic_of_rank
      (f := fun s : BdCounterSub ↦ match s with | .const => 0 | .gate => 1) ?_
    intro s₁ s₂ hadj
    rw [CompoundModule.circuitGraph_adj_iff] at hadj
    obtain ⟨port, hp₁, hp₂⟩ := hadj
    cases s₁ <;> cases s₂ <;> simp_all [bdNotPreservedCompound, bdNotPreservedSub]
  · intro s
    cases s <;> exact BasicModule.toIntervalModule_isExtendible _
  · intro s
    cases s with
    | const =>
      dsimp only [bdNotPreservedCompound, bdNotPreservedSub]
      rw [constModule, BasicModule.toIntervalModule_toBasicModule]
      exact constModuleBasic_isCausal BdCounterPort.p
    | gate =>
      exact andGate_toBasicModule_isCausal BdCounterPort.x BdCounterPort.p BdCounterPort.q
  · intro s
    cases s with
    | const =>
      dsimp only [bdNotPreservedCompound, bdNotPreservedSub]
      rw [constModule, BasicModule.toIntervalModule_toBasicModule]
      exact constModuleBasic_isTimeInvariant BdCounterPort.p
    | gate =>
      exact andGate_toBasicModule_isTimeInvariant BdCounterPort.x BdCounterPort.p BdCounterPort.q
  · intro hbd
    rw [IntervalModule.isBoundedDelay_iff] at hbd
    obtain ⟨B, hBD'⟩ := hbd
    rw [IntervalModule.hasBoundedDelay_iff] at hBD'
    obtain ⟨hBnonneg, hBD⟩ := hBD'
    let L : ℝ := B + 2
    let xSig : Signal := fun t ↦ decide (t ∈ Set.Icc 0 1 ∨ t ∈ Set.Icc L (L + 1))
    let qSig : Signal := fun t ↦ decide (t ∈ Set.Icc L (L + 1))
    have hnot : (fun _ : bdNotPreservedCompound.toIntervalModule.outputs ↦
        restrictFromReal TimeInterval.univ qSig) ∉
        bdNotPreservedCompound.toIntervalModule.spec TimeInterval.univ
          (fun _ ↦ restrictFromReal TimeInterval.univ xSig) := by
      rintro ⟨w, hwsub, hwinp, hwout⟩
      have hconst := mem_constModule_spec.mp (hwsub .const)
      have hand := mem_andGate_spec.mp (hwsub .gate)
      have hx0 : w .x ⟨0, TimeInterval.mem_univ 0⟩ = true := by
        have h := congrFun (hwinp ⟨BdCounterPort.x, Set.mem_singleton _⟩)
          ⟨0, TimeInterval.mem_univ 0⟩
        exact h.trans (decide_eq_true_iff.mpr (Or.inl ⟨le_rfl, by norm_num⟩))
      have hq0 : w .q ⟨0, TimeInterval.mem_univ 0⟩ = false := by
        have h := congrFun (hwout ⟨BdCounterPort.q, Set.mem_singleton _⟩)
          ⟨0, TimeInterval.mem_univ 0⟩
        have hnotL : (0 : ℝ) ∉ Set.Icc L (L + 1) := fun hI ↦ by
          dsimp only [L] at hI; linarith [hI.1]
        exact h.trans (decide_eq_false_iff_not.mpr hnotL)
      have hxL : w .x ⟨L, TimeInterval.mem_univ L⟩ = true := by
        have h := congrFun (hwinp ⟨BdCounterPort.x, Set.mem_singleton _⟩)
          ⟨L, TimeInterval.mem_univ L⟩
        exact h.trans (decide_eq_true_iff.mpr (Or.inr ⟨le_rfl, by linarith⟩))
      have hqL : w .q ⟨L, TimeInterval.mem_univ L⟩ = true := by
        have h := congrFun (hwout ⟨BdCounterPort.q, Set.mem_singleton _⟩)
          ⟨L, TimeInterval.mem_univ L⟩
        exact h.trans (decide_eq_true_iff.mpr ⟨le_rfl, by linarith⟩)
      have hp0 : w .p ⟨0, TimeInterval.mem_univ 0⟩ = false := by
        have h := hand ⟨0, TimeInterval.mem_univ 0⟩
        rw [hq0, hx0] at h
        simpa using h.symm
      have hpL : w .p ⟨L, TimeInterval.mem_univ L⟩ = true := by
        have h := hand ⟨L, TimeInterval.mem_univ L⟩
        rw [hqL, hxL] at h
        simpa using h.symm
      have hsame := hconst ⟨0, TimeInterval.mem_univ 0⟩ ⟨L, TimeInterval.mem_univ L⟩
      exact Bool.false_ne_true (hp0.symm.trans (hsame.trans hpL))
    obtain ⟨I, hIU, hcomp, hlen, hnotI⟩ := hBD TimeInterval.univ _ _ hnot
    apply hnotI
    by_cases hhit : ∃ t₀ : I, t₀.1 ∈ Set.Icc L (L + 1)
    · -- `I` meets `[L, L + 1]`: since `|I| ≤ B`, `I` misses `[0, 1]`, so `p ≡ true` works.
      obtain ⟨t₀, ht₀⟩ := hhit
      obtain ⟨a, b, _, hIeq⟩ := TimeInterval.exists_eq_Icc_of_isCompact_nonempty hcomp ⟨t₀.1, t₀.2⟩
      have hbdd : Bornology.IsBounded (I : Set ℝ) := by
        rw [hIeq, TimeInterval.coe_Icc]
        exact Metric.isBounded_Icc a b
      let w : BdCounterPort → I → Bool := fun port t ↦
        match port with
        | .x => xSig t.1
        | .p => true
        | .q => qSig t.1
      refine ⟨w, fun s ↦ ?_, fun ⟨port, hp⟩ ↦ by
        obtain rfl : port = .x := Set.mem_singleton_iff.mp hp; rfl, fun ⟨port, hp⟩ ↦ by
        obtain rfl : port = .q := Set.mem_singleton_iff.mp hp; rfl⟩
      cases s with
      | const => exact mem_constModule_spec.mpr fun _ _ ↦ rfl
      | gate =>
        refine mem_andGate_spec.mpr fun t ↦ ?_
        have hdist : |t.1 - t₀.1| ≤ I.length := TimeInterval.dist_le_length hbdd t.2 t₀.2
        have hge2 : 1 < t.1 := by
          have habs := abs_le.mp (hdist.trans hlen)
          dsimp only [L] at ht₀
          linarith [habs.1, ht₀.1]
        have hnot01 : t.1 ∉ Set.Icc (0 : ℝ) 1 := fun h01 ↦ by linarith [h01.2]
        change qSig t.1 = (xSig t.1 && true)
        rw [Bool.and_true]
        dsimp only [xSig, qSig]
        rw [decide_eq_decide]
        exact ⟨Or.inr, fun h ↦ h.resolve_left hnot01⟩
    · -- `I` misses `[L, L + 1]`: `qSig` is `false` on `I`, so `p ≡ false` works.
      push Not at hhit
      let w : BdCounterPort → I → Bool := fun port t ↦
        match port with
        | .x => xSig t.1
        | .p => false
        | .q => qSig t.1
      refine ⟨w, fun s ↦ ?_, fun ⟨port, hp⟩ ↦ by
        obtain rfl : port = .x := Set.mem_singleton_iff.mp hp; rfl, fun ⟨port, hp⟩ ↦ by
        obtain rfl : port = .q := Set.mem_singleton_iff.mp hp; rfl⟩
      cases s with
      | const => exact mem_constModule_spec.mpr fun _ _ ↦ rfl
      | gate =>
        refine mem_andGate_spec.mpr fun t ↦ ?_
        change qSig t.1 = (xSig t.1 && false)
        rw [Bool.and_false]
        exact decide_eq_false_iff_not.mpr (hhit t)

/-! ### Standing-Hypothesis Non-Vacuity Witness for Corollary 2: Series Delay Chain -/

/-- Port identifiers for a 2-stage series chain of fixed-delay channels. -/
inductive SeriesDelayPort where
  | x
  | m
  | y
  deriving DecidableEq

/-- Submodule identifiers for a 2-stage series chain of fixed-delay channels. -/
inductive SeriesDelaySub where
  | chn1
  | chn2
  deriving DecidableEq

/-- Submodule map of a 2-stage series chain with delays `d₁` and `d₂`. -/
@[expose] def seriesDelaySub (d₁ d₂ : ℝ) : SeriesDelaySub → IntervalModule SeriesDelayPort
  | .chn1 => fixedDelayChannel d₁ .x .m
  | .chn2 => fixedDelayChannel d₂ .m .y

/-- 2-stage series chain of fixed-delay channels (`d₁`, `d₂`). -/
@[expose] def seriesDelayCompound (d₁ d₂ : ℝ) : CompoundModule SeriesDelayPort SeriesDelaySub where
  inputs := {.x}
  outputs := {.y}
  sub := seriesDelaySub d₁ d₂
  outputs_disjoint := by
    intro s₁ s₂ hne
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    cases s₁ <;> cases s₂ <;> simp_all [seriesDelaySub]
  inputs_disjoint_outputs := by
    intro s
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    cases s <;> simp_all [seriesDelaySub]
  outputs_driven := by
    intro p hp
    obtain rfl : p = .y := Set.mem_singleton_iff.mp hp
    exact ⟨.chn2, by simp [seriesDelaySub]⟩
  inputs_driven := by
    intro s p hp
    cases s with
    | chn1 =>
      simp only [seriesDelaySub, fixedDelayChannel_inputs, Set.mem_singleton_iff] at hp
      subst hp
      exact Or.inl (Set.mem_singleton _)
    | chn2 =>
      simp only [seriesDelaySub, fixedDelayChannel_inputs, Set.mem_singleton_iff] at hp
      subst hp
      exact Or.inr ⟨.chn1, by simp [seriesDelaySub]⟩

/-- Standing-hypothesis non-vacuity witness for Corollary 2: a 2-stage series delay chain with
delays `d₁, d₂ ≥ 0` IS feedback-free, has BD submodules with bounds `d₁, d₂`, and IS BD with delay
bound `d₁ + d₂`. -/
theorem seriesDelayCompound_hasBoundedDelay {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) :
    (seriesDelayCompound d₁ d₂).IsFeedbackFree ∧
    ((seriesDelayCompound d₁ d₂).sub .chn1).HasBoundedDelay d₁ ∧
    ((seriesDelayCompound d₁ d₂).sub .chn2).HasBoundedDelay d₂ ∧
    (seriesDelayCompound d₁ d₂).toIntervalModule.HasBoundedDelay (d₁ + d₂) := by
  classical
  refine ⟨CompoundModule.isFeedbackFree_iff _ |>.mpr ⟨?_, ?_⟩,
    fixedDelayChannel_hasBoundedDelay hd₁ SeriesDelayPort.x SeriesDelayPort.m,
    fixedDelayChannel_hasBoundedDelay hd₂ SeriesDelayPort.m SeriesDelayPort.y, ?_⟩
  · intro s
    cases s with
    | chn1 => exact ⟨d₁, fixedDelayChannel_isForgetful hd₁ SeriesDelayPort.x SeriesDelayPort.m⟩
    | chn2 => exact ⟨d₂, fixedDelayChannel_isForgetful hd₂ SeriesDelayPort.m SeriesDelayPort.y⟩
  · refine Relation.acyclic_of_rank
      (f := fun s : SeriesDelaySub ↦ match s with | .chn1 => 0 | .chn2 => 1) ?_
    intro s₁ s₂ hadj
    rw [CompoundModule.circuitGraph_adj_iff] at hadj
    obtain ⟨port, hp₁, hp₂⟩ := hadj
    cases s₁ <;> cases s₂ <;> simp_all [seriesDelayCompound, seriesDelaySub]
  · rw [IntervalModule.hasBoundedDelay_iff]
    refine ⟨by linarith, fun J inp out hnot ↦ ?_⟩
    have hfail : ¬ ∀ (t : J) (htd : t.1 - (d₁ + d₂) ∈ J),
        out ⟨SeriesDelayPort.y, Set.mem_singleton _⟩ t =
          inp ⟨SeriesDelayPort.x, Set.mem_singleton _⟩ ⟨t.1 - (d₁ + d₂), htd⟩ := by
      intro hok
      apply hnot
      let w : SeriesDelayPort → J → Bool := fun port t ↦
        match port with
        | .x => inp ⟨SeriesDelayPort.x, Set.mem_singleton _⟩ t
        | .m =>
          if h1 : t.1 - d₁ ∈ J then inp ⟨SeriesDelayPort.x, Set.mem_singleton _⟩ ⟨t.1 - d₁, h1⟩
          else if h2 : t.1 + d₂ ∈ J then out ⟨SeriesDelayPort.y, Set.mem_singleton _⟩ ⟨t.1 + d₂, h2⟩
          else false
        | .y => out ⟨SeriesDelayPort.y, Set.mem_singleton _⟩ t
      refine ⟨w, fun s ↦ ?_, fun ⟨p, hp⟩ ↦ by
        obtain rfl : p = .x := Set.mem_singleton_iff.mp hp; rfl, fun ⟨p, hp⟩ ↦ by
        obtain rfl : p = .y := Set.mem_singleton_iff.mp hp; rfl⟩
      cases s with
      | chn1 =>
        refine mem_fixedDelayChannel_spec.mpr fun t htd ↦ ?_
        exact dite_eq_left_of_eq_true (eq_true htd)
      | chn2 =>
        refine mem_fixedDelayChannel_spec.mpr fun t htd ↦ ?_
        change out ⟨SeriesDelayPort.y, Set.mem_singleton _⟩ t =
          if h1 : (t.1 - d₂) - d₁ ∈ J then
            inp ⟨SeriesDelayPort.x, Set.mem_singleton _⟩ ⟨(t.1 - d₂) - d₁, h1⟩
          else if h2 : (t.1 - d₂) + d₂ ∈ J then
            out ⟨SeriesDelayPort.y, Set.mem_singleton _⟩ ⟨(t.1 - d₂) + d₂, h2⟩
          else false
        have hsub_eq : (t.1 - d₂) - d₁ = t.1 - (d₁ + d₂) := by ring
        have hadd_eq : (t.1 - d₂) + d₂ = t.1 := by ring
        by_cases h1 : (t.1 - d₂) - d₁ ∈ J
        · rw [dite_eq_left_of_eq_true (eq_true h1)]
          have htd' : t.1 - (d₁ + d₂) ∈ J := hsub_eq ▸ h1
          exact (hok t htd').trans (congrArg (inp ⟨SeriesDelayPort.x, Set.mem_singleton _⟩)
            (Subtype.ext hsub_eq.symm))
        · rw [dite_eq_right_of_eq_false (eq_false h1)]
          have h2 : (t.1 - d₂) + d₂ ∈ J := hadd_eq.symm ▸ t.2
          rw [dite_eq_left_of_eq_true (eq_true h2)]
          exact congrArg (out ⟨SeriesDelayPort.y, Set.mem_singleton _⟩) (Subtype.ext hadd_eq.symm)
    push Not at hfail
    obtain ⟨t, htd, hne⟩ := hfail
    have hsub : TimeInterval.Icc (t.1 - (d₁ + d₂)) t.1 ≤ J := fun s hs ↦
      J.ordConnected.out htd t.2 (TimeInterval.mem_Icc.mp hs)
    refine ⟨TimeInterval.Icc (t.1 - (d₁ + d₂)) t.1, hsub, TimeInterval.isCompact_Icc _ _,
      by rw [TimeInterval.length_Icc (by linarith)]; linarith, ?_⟩
    rintro ⟨w, hwsub, hwinp, hwout⟩
    have h1 := mem_fixedDelayChannel_spec.mp (hwsub .chn1)
    have h2 := mem_fixedDelayChannel_spec.mp (hwsub .chn2)
    have htI : t.1 ∈ TimeInterval.Icc (t.1 - (d₁ + d₂)) t.1 :=
      TimeInterval.mem_Icc.mpr ⟨by linarith, le_rfl⟩
    have hmI : t.1 - d₂ ∈ TimeInterval.Icc (t.1 - (d₁ + d₂)) t.1 :=
      TimeInterval.mem_Icc.mpr ⟨by linarith, by linarith⟩
    have hxI : (t.1 - d₂) - d₁ ∈ TimeInterval.Icc (t.1 - (d₁ + d₂)) t.1 :=
      TimeInterval.mem_Icc.mpr ⟨by linarith, by linarith⟩
    have heq_y := congrFun (hwout ⟨SeriesDelayPort.y, Set.mem_singleton _⟩) ⟨t.1, htI⟩
    have heq_m := h2 ⟨t.1, htI⟩ hmI
    have heq_x1 := h1 ⟨t.1 - d₂, hmI⟩ hxI
    have heq_x2 := congrFun (hwinp ⟨SeriesDelayPort.x, Set.mem_singleton _⟩) ⟨(t.1 - d₂) - d₁, hxI⟩
    have hpt_eq : (⟨(t.1 - d₂) - d₁, hsub hxI⟩ : J) = ⟨t.1 - (d₁ + d₂), htd⟩ :=
      Subtype.ext (by ring)
    exact hne (heq_y.symm.trans (heq_m.trans (heq_x1.trans (heq_x2.trans
      (congrArg (inp ⟨SeriesDelayPort.x, Set.mem_singleton _⟩) hpt_eq)))))

end Papers.arxiv_2208_08147
