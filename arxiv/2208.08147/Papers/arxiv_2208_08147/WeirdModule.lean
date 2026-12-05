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

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Linarith

/-!
# Coverings, Limit-Closure, Finite/Bounded Delay, and the Weird Module

This module formalizes the first half of Section 7 (`main.tex:1594-1710`) of M. Függer,
C. Lenzen, and U. Schmid, *On Specifications and Proofs of Timed Circuits* (`arXiv:2208.08147`):
monotone coverings of signals and executions, limit-closed modules, finite-delay and bounded-delay
modules, Lemma 2 (`lemma:limit-closed`), the weird module `WM`, and the separation between
extendibility and limit-closure.

## Main definitions

* `Papers.arxiv_2208_08147.SignalCovering` and `ExecutionCovering`: Monotone `ℕ`-indexed
  coverings of interval-restricted signals and module executions, together with their unique
  limits (`main.tex:1611-1625`).
* `Papers.arxiv_2208_08147.IntervalModule.IsLimitClosed`: Definition `def:limitclosure`
  (`main.tex:1626-1632`).
* `Papers.arxiv_2208_08147.IntervalModule.HasFiniteDelay`, `HasBoundedDelay`, `IsBoundedDelay`:
  Definition `def:FDmodules` (`main.tex:1663-1674`), using compact contiguous subintervals
  (`I.IsCompact`).
* `Papers.arxiv_2208_08147.weirdModuleBasic` and `weirdModule`: The weird module `WM`
  (`main.tex:1636-1656`).
* `Papers.arxiv_2208_08147.limitClosedNotExtendible`: Non-vacuous bounded-delay (hence
  limit-closed) module that is not extendible (`main.tex:1657-1661`).

## Main results

* `Papers.arxiv_2208_08147.SignalCovering.limit_unique` and `ExecutionCovering.limit_unique`:
  Existence and uniqueness of covering limits (`main.tex:1616-1625`).
* `Papers.arxiv_2208_08147.IntervalModule.not_mem_spec_iff_exists_compact`: Equational
  characterization of finite delay for subset-closed modules (`main.tex:1678-1686`).
* `Papers.arxiv_2208_08147.IntervalModule.isLimitClosed_iff_hasFiniteDelay`: **Lemma 2**
  (`lemma:limit-closed`, `main.tex:1693-1709`): a subset-closed module is limit-closed iff it has
  finite delay.
* `Papers.arxiv_2208_08147.weirdModule_isExtendible`, `weirdModule_not_isLimitClosed`, and
  `weirdModule_not_hasFiniteDelay`: `WM` is extendible and `0`-forgetful, but neither
  limit-closed nor finite-delay (`main.tex:1647-1656`, `1688-1690`).
* `Papers.arxiv_2208_08147.limitClosedNotExtendible_isLimitClosed` and
  `limitClosedNotExtendible_not_isExtendible`: Limit-closure does not imply extendibility
  (`main.tex:1657-1661`).
-/

public section

namespace Papers.arxiv_2208_08147

universe u

/-! ### Monotone Coverings and Unique Limits (`main.tex:1611-1625`) -/

/-- A countable monotone covering of a signal on `⋃ i, intervals i` (`main.tex:1611-1622`). -/
@[ext]
structure SignalCovering where
  /-- The monotone sequence of contiguous intervals `I₀ ⊆ I₁ ⊆ ⋯`. -/
  intervals : ℕ → TimeInterval
  /-- Monotonicity `I_i ⊆ I_j` for `i ≤ j`. -/
  mono : Monotone intervals
  /-- Component signals `σ_i` defined on `I_i`. -/
  signals : ∀ i : ℕ, intervals i → Bool
  /-- Adjacent restriction compatibility `σ_i = σ_{i+1}|_{I_i}`. -/
  compat : ∀ i : ℕ, restrictSignal (mono (Nat.le_succ i)) (signals (i + 1)) = signals i

namespace SignalCovering

/-- Compatibility across arbitrary indices `i ≤ j`: `σ_j|_{I_i} = σ_i`. -/
theorem compat_le (c : SignalCovering) {i j : ℕ} (hij : i ≤ j) :
    restrictSignal (c.mono hij) (c.signals j) = c.signals i := by
  induction hij with
  | refl => rfl
  | @step k hik ih =>
    calc
      restrictSignal (c.mono (Nat.le_succ_of_le hik)) (c.signals (k + 1))
          = restrictSignal (c.mono hik)
              (restrictSignal (c.mono (Nat.le_succ k)) (c.signals (k + 1))) := rfl
      _ = restrictSignal (c.mono hik) (c.signals k) := by rw [c.compat k]
      _ = c.signals i := ih

/-- Pointwise agreement of component signals whenever `t` lies in both `I_i` and `I_j`. -/
theorem signals_eq_of_mem (c : SignalCovering) {i j : ℕ} {t : ℝ}
    (hi : t ∈ c.intervals i) (hj : t ∈ c.intervals j) :
    c.signals i ⟨t, hi⟩ = c.signals j ⟨t, hj⟩ := by
  let k := max i j
  have h1 := congrFun (c.compat_le (le_max_left i j)) ⟨t, hi⟩
  have h2 := congrFun (c.compat_le (le_max_right i j)) ⟨t, hj⟩
  exact h1.symm.trans h2

/-- The union time interval `I = ⋃ i, I_i` of a signal covering. -/
@[expose] def unionInterval (c : SignalCovering) : TimeInterval :=
  TimeInterval.iUnion c.intervals c.mono

/-- The limit signal `lim_{i → ∞} σ_i` defined on `c.unionInterval` (`main.tex:1619-1622`). -/
noncomputable def limit (c : SignalCovering) : c.unionInterval → Bool :=
  fun t ↦
    let h := TimeInterval.mem_iUnion.mp t.2
    c.signals h.choose ⟨t.1, h.choose_spec⟩

/-- The covering `c` restricts `c.limit` back to `c.signals i` on each `I_i`. -/
theorem restrict_limit (c : SignalCovering) (i : ℕ) :
    restrictSignal (TimeInterval.le_iUnion c.mono i) c.limit = c.signals i := by
  funext ⟨t, ht⟩
  exact c.signals_eq_of_mem _ ht

/-- Uniqueness of the limit signal (`main.tex:1616-1620`). -/
theorem limit_unique (c : SignalCovering) (σ : c.unionInterval → Bool)
    (h : ∀ i : ℕ, restrictSignal (TimeInterval.le_iUnion c.mono i) σ = c.signals i) :
    σ = c.limit := by
  funext ⟨t, ht⟩
  obtain ⟨i, hti⟩ := TimeInterval.mem_iUnion.mp ht
  have h1 : σ ⟨t, ht⟩ = c.signals i ⟨t, hti⟩ := congrFun (h i) ⟨t, hti⟩
  have h2 : c.limit ⟨t, ht⟩ = c.signals i ⟨t, hti⟩ := congrFun (c.restrict_limit i) ⟨t, hti⟩
  exact h1.trans h2.symm

end SignalCovering

/-- A countable monotone covering of interval-restricted executions of a module `M`
(`main.tex:1623-1625`). -/
@[ext]
structure ExecutionCovering {Port : Type u} (M : IntervalModule Port) where
  /-- The monotone sequence of contiguous intervals `I₀ ⊆ I₁ ⊆ ⋯`. -/
  intervals : ℕ → TimeInterval
  /-- Monotonicity `I_i ⊆ I_j` for `i ≤ j`. -/
  mono : Monotone intervals
  /-- Input port signals on `I_i`. -/
  inp : ∀ i : ℕ, M.inputs → intervals i → Bool
  /-- Output port signals on `I_i`. -/
  out : ∀ i : ℕ, M.outputs → intervals i → Bool
  /-- Input restriction compatibility `In_i = In_{i+1}|_{I_i}`. -/
  inp_compat : ∀ i : ℕ, restrictPortSignals (mono (Nat.le_succ i)) (inp (i + 1)) = inp i
  /-- Output restriction compatibility `Out_i = Out_{i+1}|_{I_i}`. -/
  out_compat : ∀ i : ℕ, restrictPortSignals (mono (Nat.le_succ i)) (out (i + 1)) = out i

namespace ExecutionCovering

variable {Port : Type u} {M : IntervalModule Port}

/-- The union interval `I = ⋃ i, I_i` of an execution covering. -/
@[expose] def unionInterval (c : ExecutionCovering M) : TimeInterval :=
  TimeInterval.iUnion c.intervals c.mono

/-- Component signal covering on a single input port `p`. -/
def inpCovering (c : ExecutionCovering M) (p : M.inputs) : SignalCovering where
  intervals := c.intervals
  mono := c.mono
  signals i := c.inp i p
  compat i := congrFun (c.inp_compat i) p

/-- Component signal covering on a single output port `p`. -/
def outCovering (c : ExecutionCovering M) (p : M.outputs) : SignalCovering where
  intervals := c.intervals
  mono := c.mono
  signals i := c.out i p
  compat i := congrFun (c.out_compat i) p

/-- The limit input signal family on `c.unionInterval`. -/
noncomputable def limitInp (c : ExecutionCovering M) : M.inputs → c.unionInterval → Bool :=
  fun p ↦ (c.inpCovering p).limit

/-- The limit output signal family on `c.unionInterval`. -/
noncomputable def limitOut (c : ExecutionCovering M) : M.outputs → c.unionInterval → Bool :=
  fun p ↦ (c.outCovering p).limit

/-- Restricting `c.limitInp` to `I_i` recovers `c.inp i`. -/
theorem restrict_limitInp (c : ExecutionCovering M) (i : ℕ) :
    restrictPortSignals (TimeInterval.le_iUnion c.mono i) c.limitInp = c.inp i := by
  funext p
  exact (c.inpCovering p).restrict_limit i

/-- Restricting `c.limitOut` to `I_i` recovers `c.out i`. -/
theorem restrict_limitOut (c : ExecutionCovering M) (i : ℕ) :
    restrictPortSignals (TimeInterval.le_iUnion c.mono i) c.limitOut = c.out i := by
  funext p
  exact (c.outCovering p).restrict_limit i

/-- Uniqueness of the limit execution `(limitInp, limitOut)` (`main.tex:1623-1625`). -/
theorem limit_unique (c : ExecutionCovering M)
    (inpL : M.inputs → c.unionInterval → Bool) (outL : M.outputs → c.unionInterval → Bool)
    (hinp : ∀ i, restrictPortSignals (TimeInterval.le_iUnion c.mono i) inpL = c.inp i)
    (hout : ∀ i, restrictPortSignals (TimeInterval.le_iUnion c.mono i) outL = c.out i) :
    inpL = c.limitInp ∧ outL = c.limitOut := by
  refine ⟨funext fun p ↦ (c.inpCovering p).limit_unique (inpL p) fun i ↦ congrFun (hinp i) p,
    funext fun p ↦ (c.outCovering p).limit_unique (outL p) fun i ↦ congrFun (hout i) p⟩

end ExecutionCovering

/-! ### Limit-Closure and Finite / Bounded Delay (`def:limitclosure`, `def:FDmodules`) -/

namespace IntervalModule

variable {Port : Type u}

/-- A module `M` is limit-closed iff the limit of every countable monotone covering of feasible
interval-restricted executions of `M` is feasible in `M` (Definition `def:limitclosure`,
`main.tex:1626-1632`). -/
def IsLimitClosed (M : IntervalModule Port) : Prop :=
  ∀ c : ExecutionCovering M,
    (∀ i : ℕ, c.out i ∈ M.spec (c.intervals i) (c.inp i)) →
    c.limitOut ∈ M.spec c.unionInterval c.limitInp

theorem isLimitClosed_iff {M : IntervalModule Port} :
    M.IsLimitClosed ↔
      ∀ c : ExecutionCovering M,
        (∀ i : ℕ, c.out i ∈ M.spec (c.intervals i) (c.inp i)) →
        c.limitOut ∈ M.spec c.unionInterval c.limitInp :=
  Iff.rfl

/-- A module `M` has finite delay (FD) iff every infeasible interval-restricted execution on `J`
has a compact (closed bounded, hence finite-length) contiguous subinterval `I ≤ J` on which its
restriction is already infeasible (Definition `def:FDmodules`, `main.tex:1663-1669`). -/
def HasFiniteDelay (M : IntervalModule Port) : Prop :=
  ∀ (J : TimeInterval) (inp : M.inputs → J → Bool) (out : M.outputs → J → Bool),
    out ∉ M.spec J inp →
    ∃ (I : TimeInterval) (hIJ : I ≤ J), I.IsCompact ∧
      restrictPortSignals hIJ out ∉ M.spec I (restrictPortSignals hIJ inp)

theorem hasFiniteDelay_iff {M : IntervalModule Port} :
    M.HasFiniteDelay ↔
      ∀ (J : TimeInterval) (inp : M.inputs → J → Bool) (out : M.outputs → J → Bool),
        out ∉ M.spec J inp →
        ∃ (I : TimeInterval) (hIJ : I ≤ J), I.IsCompact ∧
          restrictPortSignals hIJ out ∉ M.spec I (restrictPortSignals hIJ inp) :=
  Iff.rfl

/-- A module `M` has bounded delay with delay bound `B ≥ 0` iff every infeasible execution on `J`
has a compact infeasible subinterval `I ≤ J` of length `|I| ≤ B` (Definition `def:FDmodules`,
`main.tex:1670-1674`). -/
def HasBoundedDelay (M : IntervalModule Port) (B : ℝ) : Prop :=
  0 ≤ B ∧
    ∀ (J : TimeInterval) (inp : M.inputs → J → Bool) (out : M.outputs → J → Bool),
      out ∉ M.spec J inp →
      ∃ (I : TimeInterval) (hIJ : I ≤ J), I.IsCompact ∧ I.length ≤ B ∧
        restrictPortSignals hIJ out ∉ M.spec I (restrictPortSignals hIJ inp)

theorem hasBoundedDelay_iff {M : IntervalModule Port} {B : ℝ} :
    M.HasBoundedDelay B ↔
      0 ≤ B ∧
        ∀ (J : TimeInterval) (inp : M.inputs → J → Bool) (out : M.outputs → J → Bool),
          out ∉ M.spec J inp →
          ∃ (I : TimeInterval) (hIJ : I ≤ J), I.IsCompact ∧ I.length ≤ B ∧
            restrictPortSignals hIJ out ∉ M.spec I (restrictPortSignals hIJ inp) :=
  Iff.rfl

/-- A module `M` is a bounded-delay (BD) module iff it has bounded delay for some bound `B ≥ 0`
(Definition `def:FDmodules`, `main.tex:1670-1674`). -/
def IsBoundedDelay (M : IntervalModule Port) : Prop :=
  ∃ B : ℝ, M.HasBoundedDelay B

theorem isBoundedDelay_iff {M : IntervalModule Port} :
    M.IsBoundedDelay ↔ ∃ B : ℝ, M.HasBoundedDelay B :=
  Iff.rfl

/-- Every bounded-delay module with bound `B` has finite delay. -/
theorem HasBoundedDelay.hasFiniteDelay {M : IntervalModule Port} {B : ℝ}
    (h : M.HasBoundedDelay B) : M.HasFiniteDelay := by
  intro J inp out hnot
  obtain ⟨I, hIJ, hcomp, _, hnotI⟩ := h.2 J inp out hnot
  exact ⟨I, hIJ, hcomp, hnotI⟩

/-- Monotonicity of bounded-delay bounds: `HasBoundedDelay B` and `B ≤ B'` imply
`HasBoundedDelay B'`. -/
theorem HasBoundedDelay.mono {M : IntervalModule Port} {B B' : ℝ}
    (h : M.HasBoundedDelay B) (hBB' : B ≤ B') : M.HasBoundedDelay B' := by
  refine ⟨h.1.trans hBB', fun J inp out hnot ↦ ?_⟩
  obtain ⟨I, hIJ, hcomp, hlen, hnotI⟩ := h.2 J inp out hnot
  exact ⟨I, hIJ, hcomp, hlen.trans hBB', hnotI⟩

/-- Every bounded-delay module has finite delay. -/
theorem IsBoundedDelay.hasFiniteDelay {M : IntervalModule Port} (h : M.IsBoundedDelay) :
    M.HasFiniteDelay :=
  let ⟨_, hB⟩ := h
  hB.hasFiniteDelay

/-- Biconditional characterization of finite delay for subset-closed modules
(`main.tex:1676-1686`). -/
theorem not_mem_spec_iff_exists_compact {M : IntervalModule Port}
    (hsc : M.IsSubsetClosed) (hfd : M.HasFiniteDelay)
    {J : TimeInterval} {inp : M.inputs → J → Bool} {out : M.outputs → J → Bool} :
    out ∉ M.spec J inp ↔
      ∃ (I : TimeInterval) (hIJ : I ≤ J), I.IsCompact ∧
        restrictPortSignals hIJ out ∉ M.spec I (restrictPortSignals hIJ inp) := by
  constructor
  · exact hfd J inp out
  · rintro ⟨I, hIJ, _, hnotI⟩ hmem
    exact hnotI (hsc.restrict hIJ hmem)

/-! ### Lemma 2 (`lemma:limit-closed`, `main.tex:1693-1709`) -/

/-- Exhaustion of any contiguous `TimeInterval` by a monotone sequence of compact contiguous
subintervals. -/
private theorem exists_compact_exhaustion (J : TimeInterval) :
    ∃ (K : ℕ → TimeInterval) (hmono : Monotone K),
      (∀ i : ℕ, (K i).IsCompact) ∧ TimeInterval.iUnion K hmono = J := by
  classical
  by_cases hne : (J : Set ℝ).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let a : ℕ → ℝ := fun i ↦
      if hbb : BddBelow (J : Set ℝ) then
        let L := sInf (J : Set ℝ)
        if L ∈ J then L else L + (x₀ - L) / ((i : ℝ) + 2)
      else x₀ - (i : ℝ)
    let b : ℕ → ℝ := fun i ↦
      if hba : BddAbove (J : Set ℝ) then
        let R := sSup (J : Set ℝ)
        if R ∈ J then R else R - (R - x₀) / ((i : ℝ) + 2)
      else x₀ + (i : ℝ)
    have ha_le : ∀ i, a i ≤ x₀ := by
      intro i
      dsimp only [a]
      split_ifs with hbb hL
      · exact csInf_le hbb hx₀
      · have hLx : sInf (J : Set ℝ) ≤ x₀ := csInf_le hbb hx₀
        have hpos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
        have h1 : (x₀ - sInf (J : Set ℝ)) / ((i : ℝ) + 2) ≤ x₀ - sInf (J : Set ℝ) := by
          rw [div_le_iff₀ hpos]
          nlinarith [Nat.cast_nonneg (α := ℝ) i]
        linarith
      · linarith [Nat.cast_nonneg (α := ℝ) i]
    have hb_ge : ∀ i, x₀ ≤ b i := by
      intro i
      dsimp only [b]
      split_ifs with hba hR
      · exact le_csSup hba hx₀
      · have hxR : x₀ ≤ sSup (J : Set ℝ) := le_csSup hba hx₀
        have hpos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
        have h1 : (sSup (J : Set ℝ) - x₀) / ((i : ℝ) + 2) ≤ sSup (J : Set ℝ) - x₀ := by
          rw [div_le_iff₀ hpos]
          nlinarith [Nat.cast_nonneg (α := ℝ) i]
        linarith
      · linarith [Nat.cast_nonneg (α := ℝ) i]
    have ha_mem : ∀ i, a i ∈ J := by
      intro i
      dsimp only [a]
      split_ifs with hbb hL
      · exact hL
      · have hLx : sInf (J : Set ℝ) < x₀ :=
          lt_of_le_of_ne (csInf_le hbb hx₀) fun heq ↦ hL (heq ▸ hx₀)
        have hpos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
        have hlt : sInf (J : Set ℝ) < sInf (J : Set ℝ) + (x₀ - sInf (J : Set ℝ)) / ((i : ℝ) + 2) :=
          by linarith [div_pos (sub_pos.mpr hLx) hpos]
        obtain ⟨y, hyJ, hya⟩ := (csInf_lt_iff hbb ⟨x₀, hx₀⟩).mp hlt
        have hle_x : sInf (J : Set ℝ) + (x₀ - sInf (J : Set ℝ)) / ((i : ℝ) + 2) ≤ x₀ := by
          have : (x₀ - sInf (J : Set ℝ)) / ((i : ℝ) + 2) ≤ x₀ - sInf (J : Set ℝ) := by
            rw [div_le_iff₀ hpos]
            nlinarith [Nat.cast_nonneg (α := ℝ) i]
          linarith
        exact J.ordConnected.out hyJ hx₀ ⟨le_of_lt hya, hle_x⟩
      · have hnotlb : ¬ ∀ y ∈ (J : Set ℝ), x₀ - (i : ℝ) ≤ y := fun h ↦ hbb ⟨x₀ - (i : ℝ), h⟩
        push Not at hnotlb
        obtain ⟨y, hyJ, hya⟩ := hnotlb
        exact J.ordConnected.out hyJ hx₀ ⟨le_of_lt hya, by linarith [Nat.cast_nonneg (α := ℝ) i]⟩
    have hb_mem : ∀ i, b i ∈ J := by
      intro i
      dsimp only [b]
      split_ifs with hba hR
      · exact hR
      · have hxR : x₀ < sSup (J : Set ℝ) :=
          lt_of_le_of_ne (le_csSup hba hx₀) fun heq ↦ hR (heq.symm ▸ hx₀)
        have hpos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
        have hlt : sSup (J : Set ℝ) - (sSup (J : Set ℝ) - x₀) / ((i : ℝ) + 2) < sSup (J : Set ℝ) :=
          by linarith [div_pos (sub_pos.mpr hxR) hpos]
        obtain ⟨y, hyJ, hby⟩ := (lt_csSup_iff hba ⟨x₀, hx₀⟩).mp hlt
        have hx_le : x₀ ≤ sSup (J : Set ℝ) - (sSup (J : Set ℝ) - x₀) / ((i : ℝ) + 2) := by
          have : (sSup (J : Set ℝ) - x₀) / ((i : ℝ) + 2) ≤ sSup (J : Set ℝ) - x₀ := by
            rw [div_le_iff₀ hpos]
            nlinarith [Nat.cast_nonneg (α := ℝ) i]
          linarith
        exact J.ordConnected.out hx₀ hyJ ⟨hx_le, le_of_lt hby⟩
      · have hnotub : ¬ ∀ y ∈ (J : Set ℝ), y ≤ x₀ + (i : ℝ) := fun h ↦ hba ⟨x₀ + (i : ℝ), h⟩
        push Not at hnotub
        obtain ⟨y, hyJ, hby⟩ := hnotub
        exact J.ordConnected.out hx₀ hyJ ⟨by linarith [Nat.cast_nonneg (α := ℝ) i], le_of_lt hby⟩
    have ha_anti : Antitone a := by
      intro i j hij
      have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
      dsimp only [a]
      split_ifs with hbb hL
      · exact le_rfl
      · have hLx : 0 ≤ x₀ - sInf (J : Set ℝ) := sub_nonneg.mpr (csInf_le hbb hx₀)
        have hdiv : (x₀ - sInf (J : Set ℝ)) / ((j : ℝ) + 2) ≤
            (x₀ - sInf (J : Set ℝ)) / ((i : ℝ) + 2) :=
          div_le_div_of_nonneg_left hLx (by positivity) (by linarith)
        linarith
      · linarith
    have hb_mono : Monotone b := by
      intro i j hij
      have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
      dsimp only [b]
      split_ifs with hba hR
      · exact le_rfl
      · have hxR : 0 ≤ sSup (J : Set ℝ) - x₀ := sub_nonneg.mpr (le_csSup hba hx₀)
        have hdiv : (sSup (J : Set ℝ) - x₀) / ((j : ℝ) + 2) ≤
            (sSup (J : Set ℝ) - x₀) / ((i : ℝ) + 2) :=
          div_le_div_of_nonneg_left hxR (by positivity) (by linarith)
        linarith
      · linarith
    let K : ℕ → TimeInterval := fun i ↦ TimeInterval.Icc (a i) (b i)
    have hKmono : Monotone K := fun _ _ hij ↦ TimeInterval.Icc_le_Icc (ha_anti hij) (hb_mono hij)
    refine ⟨K, hKmono, fun i ↦ TimeInterval.isCompact_Icc (a i) (b i), TimeInterval.ext ?_⟩
    ext t
    constructor
    · intro ht
      obtain ⟨i, hti⟩ := TimeInterval.mem_iUnion.mp ht
      exact J.ordConnected.out (ha_mem i) (hb_mem i) (TimeInterval.mem_Icc.mp hti)
    · intro ht
      have hex_a : ∃ i : ℕ, a i ≤ t := by
        dsimp only [a]
        split_ifs with hbb hL
        · exact ⟨0, csInf_le hbb ht⟩
        · have hLt : sInf (J : Set ℝ) < t :=
            lt_of_le_of_ne (csInf_le hbb ht) fun heq ↦ hL (heq ▸ ht)
          obtain ⟨i, hi⟩ := exists_nat_gt ((x₀ - sInf (J : Set ℝ)) / (t - sInf (J : Set ℝ)))
          refine ⟨i, ?_⟩
          have hpos1 : 0 < t - sInf (J : Set ℝ) := sub_pos.mpr hLt
          have hpos2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
          have hmul : x₀ - sInf (J : Set ℝ) < ((i : ℝ) + 2) * (t - sInf (J : Set ℝ)) := by
            have h1 := (div_lt_iff₀ hpos1).mp hi
            nlinarith
          have hdiv : (x₀ - sInf (J : Set ℝ)) / ((i : ℝ) + 2) < t - sInf (J : Set ℝ) :=
            (div_lt_iff₀ hpos2).mpr (by linarith)
          linarith
        · obtain ⟨i, hi⟩ := exists_nat_gt (x₀ - t)
          exact ⟨i, by linarith⟩
      have hex_b : ∃ i : ℕ, t ≤ b i := by
        dsimp only [b]
        split_ifs with hba hR
        · exact ⟨0, le_csSup hba ht⟩
        · have htR : t < sSup (J : Set ℝ) :=
            lt_of_le_of_ne (le_csSup hba ht) fun heq ↦ hR (heq.symm ▸ ht)
          obtain ⟨i, hi⟩ := exists_nat_gt ((sSup (J : Set ℝ) - x₀) / (sSup (J : Set ℝ) - t))
          refine ⟨i, ?_⟩
          have hpos1 : 0 < sSup (J : Set ℝ) - t := sub_pos.mpr htR
          have hpos2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
          have hmul : sSup (J : Set ℝ) - x₀ < ((i : ℝ) + 2) * (sSup (J : Set ℝ) - t) := by
            have h1 := (div_lt_iff₀ hpos1).mp hi
            nlinarith
          have hdiv : (sSup (J : Set ℝ) - x₀) / ((i : ℝ) + 2) < sSup (J : Set ℝ) - t :=
            (div_lt_iff₀ hpos2).mpr (by linarith)
          linarith
        · obtain ⟨i, hi⟩ := exists_nat_gt (t - x₀)
          exact ⟨i, by linarith⟩
      obtain ⟨i₁, hi₁⟩ := hex_a
      obtain ⟨i₂, hi₂⟩ := hex_b
      refine TimeInterval.mem_iUnion.mpr ⟨max i₁ i₂, TimeInterval.mem_Icc.mpr ⟨?_, ?_⟩⟩
      · exact (ha_anti (le_max_left i₁ i₂)).trans hi₁
      · exact hi₂.trans (hb_mono (le_max_right i₁ i₂))
  · have hJempty : J = TimeInterval.empty :=
      SetLike.ext fun t ↦
        ⟨fun ht ↦ (hne ⟨t, ht⟩).elim, fun ht ↦ (TimeInterval.not_mem_empty t ht).elim⟩
    have hmono : Monotone (fun _ : ℕ ↦ TimeInterval.empty) := fun _ _ _ ↦ le_rfl
    refine ⟨fun _ ↦ TimeInterval.empty, hmono, fun _ ↦ TimeInterval.isCompact_empty,
      SetLike.ext fun t ↦ by rw [hJempty, TimeInterval.mem_iUnion]; simp⟩

/-- **Lemma 2 (`lemma:limit-closed`, `main.tex:1693-1709`)**: A subset-closed interval module is
limit-closed if and only if it has finite delay. -/
theorem isLimitClosed_iff_hasFiniteDelay {M : IntervalModule Port} (hsc : M.IsSubsetClosed) :
    M.IsLimitClosed ↔ M.HasFiniteDelay := by
  constructor
  · -- Forward direction: `IsLimitClosed → HasFiniteDelay`.
    intro hlc J inp out hnot
    obtain ⟨K, hmono, hcomp, hU⟩ := exists_compact_exhaustion J
    have hKJ : ∀ i, K i ≤ J := fun i ↦ hU ▸ TimeInterval.le_iUnion hmono i
    let c : ExecutionCovering M :=
      { intervals := K
        mono := hmono
        inp := fun i ↦ restrictPortSignals (hKJ i) inp
        out := fun i ↦ restrictPortSignals (hKJ i) out
        inp_compat := fun _ ↦ rfl
        out_compat := fun _ ↦ rfl }
    by_contra hall
    push Not at hall
    have hfeas : ∀ i, c.out i ∈ M.spec (c.intervals i) (c.inp i) := fun i ↦
      hall (K i) (hKJ i) (hcomp i)
    have hlim := hlc c hfeas
    have hEq_le : c.unionInterval ≤ J := le_of_eq hU
    have hJ_le : J ≤ c.unionInterval := le_of_eq hU.symm
    have huniq := c.limit_unique (restrictPortSignals hEq_le inp) (restrictPortSignals hEq_le out)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hlim' : restrictPortSignals hEq_le out ∈
        M.spec c.unionInterval (restrictPortSignals hEq_le inp) := by
      rw [huniq.1, huniq.2]
      exact hlim
    have hJfeas := hsc.restrict hJ_le hlim'
    exact hnot hJfeas
  · -- Backward direction: `HasFiniteDelay → IsLimitClosed`.
    intro hfd c hfeas
    by_contra hnot
    obtain ⟨I, hIU, hcomp, hnotI⟩ := hfd c.unionInterval c.limitInp c.limitOut hnot
    have hex_k : ∃ k : ℕ, I ≤ c.intervals k := by
      by_cases hne : (I : Set ℝ).Nonempty
      · obtain ⟨a, b, hab, rfl⟩ := TimeInterval.exists_eq_Icc_of_isCompact_nonempty hcomp hne
        have ha : a ∈ c.unionInterval := hIU (TimeInterval.mem_Icc.mpr ⟨le_rfl, hab⟩)
        have hb : b ∈ c.unionInterval := hIU (TimeInterval.mem_Icc.mpr ⟨hab, le_rfl⟩)
        obtain ⟨i₁, hi₁⟩ := TimeInterval.mem_iUnion.mp ha
        obtain ⟨i₂, hi₂⟩ := TimeInterval.mem_iUnion.mp hb
        refine ⟨max i₁ i₂, fun t ht ↦ ?_⟩
        exact (c.intervals (max i₁ i₂)).ordConnected.out
          (c.mono (le_max_left i₁ i₂) hi₁)
          (c.mono (le_max_right i₁ i₂) hi₂)
          (TimeInterval.mem_Icc.mp ht)
      · refine ⟨0, fun t ht ↦ (hne ⟨t, ht⟩).elim⟩
    obtain ⟨k, hIk⟩ := hex_k
    have hrest := hsc.restrict hIk (hfeas k)
    have hin : restrictPortSignals hIk (c.inp k) = restrictPortSignals hIU c.limitInp := by
      rw [← c.restrict_limitInp k]
      rfl
    have hout : restrictPortSignals hIk (c.out k) = restrictPortSignals hIU c.limitOut := by
      rw [← c.restrict_limitOut k]
      rfl
    rw [hin, hout] at hrest
    exact hnotI hrest

end IntervalModule

/-! ### Sharpness Remark: Non-Compact Bounded Intervals Break Lemma 2's Converse -/

/-- Basic extendible module with no inputs and one output required to take value `true` at some
point in `[0, 1)`. Demonstrates that replacing compact intervals by arbitrary bounded intervals in
`HasFiniteDelay` would falsify the converse of Lemma 2. -/
@[expose] def hitUnitIcoBasic {Port : Type u} (outPort : Port) : BasicModule Port where
  inputs := ∅
  outputs := {outPort}
  spec _ := { out | ∃ t ∈ Set.Ico (0 : ℝ) 1, out ⟨outPort, Set.mem_singleton _⟩ t = true }

/-- Interval-restricted version of `hitUnitIcoBasic` (by extension). -/
@[expose] def hitUnitIcoModule {Port : Type u} (outPort : Port) : IntervalModule Port :=
  (hitUnitIcoBasic outPort).toIntervalModule

/-- Sharpness witness for the compact-interval formulation of `HasFiniteDelay`: every infeasible
execution of `hitUnitIcoModule` admits a *bounded* (non-compact) infeasible restriction (`[0, 1)`),
yet `hitUnitIcoModule` is NOT limit-closed (via the covering `[0, 1 - 1 / (i + 2)]`). -/
theorem hitUnitIco_bounded_infeasible_not_limitClosed {Port : Type u} (outPort : Port) :
    (∀ (J : TimeInterval) (inp : (hitUnitIcoModule outPort).inputs → J → Bool)
        (out : (hitUnitIcoModule outPort).outputs → J → Bool),
      out ∉ (hitUnitIcoModule outPort).spec J inp →
      ∃ (I : TimeInterval) (hIJ : I ≤ J), Bornology.IsBounded (I : Set ℝ) ∧
        restrictPortSignals hIJ out ∉
          (hitUnitIcoModule outPort).spec I (restrictPortSignals hIJ inp)) ∧
    ¬ (hitUnitIcoModule outPort).IsLimitClosed := by
  classical
  constructor
  · intro J inp out hnot
    have hsub : TimeInterval.Ico 0 1 ≤ J := by
      intro t ht
      by_contra htJ
      have htJ' : t ∉ J := htJ
      apply hnot
      let out' : ({outPort} : Set Port) → Signal := fun _ s ↦
        if hs : s ∈ J then out ⟨outPort, Set.mem_singleton _⟩ ⟨s, hs⟩ else true
      refine ⟨fun p ↦ p.2.elim, out',
        ⟨t, TimeInterval.mem_Ico.mp ht, dite_eq_right_of_eq_false (eq_false htJ')⟩,
        funext fun p ↦ p.2.elim, ?_⟩
      funext ⟨p, hp⟩ ⟨s, hs⟩
      obtain rfl : p = outPort := Set.mem_singleton_iff.mp hp
      exact dite_eq_left_of_eq_true (eq_true hs)
    have hbdd : Bornology.IsBounded ((TimeInterval.Ico (0 : ℝ) 1 : TimeInterval) : Set ℝ) := by
      rw [TimeInterval.coe_Ico]
      exact Metric.isBounded_Ico (0 : ℝ) 1
    refine ⟨TimeInterval.Ico 0 1, hsub, hbdd, ?_⟩
    rintro ⟨_, out', ⟨t, ht, htrue⟩, _, hout_eq⟩
    have htI : t ∈ TimeInterval.Ico 0 1 := TimeInterval.mem_Ico.mpr ht
    have htJ : t ∈ J := hsub htI
    have hval := congrFun (congrFun hout_eq ⟨outPort, Set.mem_singleton _⟩) ⟨t, htI⟩
    have htrueJ : out ⟨outPort, Set.mem_singleton _⟩ ⟨t, htJ⟩ = true := hval.symm.trans htrue
    apply hnot
    let outFull : ({outPort} : Set Port) → Signal := fun _ s ↦
      if hs : s ∈ J then out ⟨outPort, Set.mem_singleton _⟩ ⟨s, hs⟩ else false
    refine ⟨fun p ↦ p.2.elim, outFull,
      ⟨t, ht, (dite_eq_left_of_eq_true (eq_true htJ)).trans htrueJ⟩, funext fun p ↦ p.2.elim, ?_⟩
    funext ⟨p, hp⟩ ⟨s, hs⟩
    obtain rfl : p = outPort := Set.mem_singleton_iff.mp hp
    exact dite_eq_left_of_eq_true (eq_true hs)
  · intro hlc
    let I : ℕ → TimeInterval := fun i ↦ TimeInterval.Icc 0 (1 - 1 / ((i : ℝ) + 2))
    have hmono : Monotone I := by
      intro i j hij
      apply TimeInterval.Icc_le_Icc le_rfl
      have hdiv : 1 / ((j : ℝ) + 2) ≤ 1 / ((i : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      linarith
    let c : ExecutionCovering (hitUnitIcoModule outPort) :=
      { intervals := I
        mono := hmono
        inp := fun _ p ↦ p.2.elim
        out := fun _ _ _ ↦ false
        inp_compat := fun _ ↦ funext fun p ↦ p.2.elim
        out_compat := fun _ ↦ rfl }
    have hfeas : ∀ i, c.out i ∈ (hitUnitIcoModule outPort).spec (c.intervals i) (c.inp i) := by
      intro i
      let t₀ : ℝ := 1 - 1 / (2 * ((i : ℝ) + 2))
      have hpos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
      have ht₀_gt : 1 - 1 / ((i : ℝ) + 2) < t₀ := by
        dsimp only [t₀]
        have : 1 / (2 * ((i : ℝ) + 2)) < 1 / ((i : ℝ) + 2) :=
          one_div_lt_one_div_of_lt hpos (by linarith)
        linarith
      have ht₀_in : t₀ ∈ Set.Ico (0 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · dsimp only [t₀]
          have : 1 / (2 * ((i : ℝ) + 2)) ≤ 1 := by
            rw [div_le_one (by linarith)]
            linarith [Nat.cast_nonneg (α := ℝ) i]
          linarith
        · dsimp only [t₀]
          linarith [one_div_pos.mpr (show 0 < 2 * ((i : ℝ) + 2) by linarith)]
      refine ⟨fun p ↦ p.2.elim, fun _ s ↦ decide (s = t₀), ⟨t₀, ht₀_in, by simp⟩,
        funext fun p ↦ p.2.elim, ?_⟩
      funext ⟨p, hp⟩ ⟨s, hs⟩
      obtain rfl : p = outPort := Set.mem_singleton_iff.mp hp
      have hsle : s ≤ 1 - 1 / ((i : ℝ) + 2) := (TimeInterval.mem_Icc.mp hs).2
      have hne : s ≠ t₀ := ne_of_lt (lt_of_le_of_lt hsle ht₀_gt)
      exact decide_eq_false_iff_not.mpr hne
    obtain ⟨_, outFull, ⟨t, ht, htrue⟩, _, hout_eq⟩ := hlc c hfeas
    have htU : t ∈ c.unionInterval := by
      obtain ⟨i, hi⟩ := exists_nat_gt (1 / (1 - t))
      refine TimeInterval.mem_iUnion.mpr ⟨i, TimeInterval.mem_Icc.mpr ⟨ht.1, ?_⟩⟩
      have hpos1 : 0 < 1 - t := sub_pos.mpr ht.2
      have hpos2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
      have hmul : 1 < ((i : ℝ) + 2) * (1 - t) := by
        have h1 := (div_lt_iff₀ hpos1).mp hi
        nlinarith
      have hdiv : 1 / ((i : ℝ) + 2) < 1 - t := (div_lt_iff₀ hpos2).mpr (by linarith)
      linarith
    have hlim_false : c.limitOut ⟨outPort, Set.mem_singleton _⟩ ⟨t, htU⟩ = false := by
      obtain ⟨i, hti⟩ := TimeInterval.mem_iUnion.mp htU
      exact congrFun (congrFun (c.restrict_limitOut i) ⟨outPort, Set.mem_singleton _⟩) ⟨t, hti⟩
    have hval := congrFun (congrFun hout_eq ⟨outPort, Set.mem_singleton _⟩) ⟨t, htU⟩
    exact Bool.false_ne_true (hlim_false.symm.trans (hval.symm.trans htrue))

/-! ### The Weird Module `WM` and Separation of Extendibility vs. Limit-Closure
(`main.tex:1636-1661`, `1688-1690`) -/

/-- Basic specification of the weird module `WM` (`main.tex:1636-1642`): no inputs, one output
required to make a single `0 → 1` transition at some finite time `t₀ ∈ ℝ` and no other
transitions. -/
@[expose] def weirdModuleBasic {Port : Type u} (outPort : Port) : BasicModule Port where
  inputs := ∅
  outputs := {outPort}
  spec _ := { out |
    ∃ t₀ : ℝ,
      (∀ t : ℝ, t < t₀ → out ⟨outPort, Set.mem_singleton _⟩ t = false) ∧
      (∀ t : ℝ, t₀ < t → out ⟨outPort, Set.mem_singleton _⟩ t = true) }

/-- Interval-restricted specification of the weird module `WM` (by extension). -/
@[expose] def weirdModule {Port : Type u} (outPort : Port) : IntervalModule Port :=
  (weirdModuleBasic outPort).toIntervalModule

@[simp]
theorem weirdModule_inputs {Port : Type u} (outPort : Port) :
    (weirdModule outPort).inputs = ∅ :=
  rfl

@[simp]
theorem weirdModule_outputs {Port : Type u} (outPort : Port) :
    (weirdModule outPort).outputs = {outPort} :=
  rfl

/-- `WM` is subset-closed (as an interval module defined by extension). -/
theorem weirdModule_isSubsetClosed {Port : Type u} (outPort : Port) :
    (weirdModule outPort).IsSubsetClosed :=
  BasicModule.toIntervalModule_isSubsetClosed _

/-- `WM` is extendible (`main.tex:1651`). -/
theorem weirdModule_isExtendible {Port : Type u} (outPort : Port) :
    (weirdModule outPort).IsExtendible :=
  BasicModule.toIntervalModule_isExtendible _

/-- `WM` is `0`-forgetful (it has no input ports). -/
theorem weirdModule_isForgetful_zero {Port : Type u} (outPort : Port) :
    (weirdModule outPort).IsForgetful 0 :=
  isForgetful_zero_of_empty_inputs _ rfl

/-- Example (`main.tex:1647-1656`): The weird module `WM` is NOT limit-closed (witnessed by the
all-zero executions on `[-i, i]`, `i ∈ ℕ`, whose limit on `ℝ` is infeasible). -/
theorem weirdModule_not_isLimitClosed {Port : Type u} (outPort : Port) :
    ¬ (weirdModule outPort).IsLimitClosed := by
  intro hlc
  let I : ℕ → TimeInterval := fun i ↦ TimeInterval.Icc (-(i : ℝ)) (i : ℝ)
  have hmono : Monotone I := by
    intro i j hij
    have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    exact TimeInterval.Icc_le_Icc (by linarith) hij'
  let c : ExecutionCovering (weirdModule outPort) :=
    { intervals := I
      mono := hmono
      inp := fun _ p ↦ p.2.elim
      out := fun _ _ _ ↦ false
      inp_compat := fun _ ↦ funext fun p ↦ p.2.elim
      out_compat := fun _ ↦ rfl }
  have hfeas : ∀ i, c.out i ∈ (weirdModule outPort).spec (c.intervals i) (c.inp i) := by
    intro i
    let outFull : ({outPort} : Set Port) → Signal := fun _ t ↦ decide ((i : ℝ) + 1 ≤ t)
    refine ⟨fun p ↦ p.2.elim, outFull, ⟨(i : ℝ) + 1, ?_, ?_⟩, funext fun p ↦ p.2.elim, ?_⟩
    · intro t ht
      simp [outFull, not_le.mpr ht]
    · intro t ht
      simp [outFull, le_of_lt ht]
    · funext ⟨p, hp⟩ ⟨t, ht⟩
      obtain rfl : p = outPort := Set.mem_singleton_iff.mp hp
      have htle : t ≤ (i : ℝ) := (TimeInterval.mem_Icc.mp ht).2
      exact decide_eq_false_iff_not.mpr (by linarith)
  obtain ⟨_, outFull, ⟨t₀, _, hhi⟩, _, hout_eq⟩ := hlc c hfeas
  have hmemU : t₀ + 1 ∈ c.unionInterval := by
    obtain ⟨i, hi⟩ := exists_nat_gt |t₀ + 1|
    refine TimeInterval.mem_iUnion.mpr ⟨i, TimeInterval.mem_Icc.mpr ?_⟩
    have habs := abs_lt.mp hi
    exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  have hlim_false : c.limitOut ⟨outPort, Set.mem_singleton _⟩ ⟨t₀ + 1, hmemU⟩ = false := by
    obtain ⟨i, hi⟩ := TimeInterval.mem_iUnion.mp hmemU
    exact congrFun (congrFun (c.restrict_limitOut i) ⟨outPort, Set.mem_singleton _⟩) ⟨t₀ + 1, hi⟩
  have hval := congrFun (congrFun hout_eq ⟨outPort, Set.mem_singleton _⟩) ⟨t₀ + 1, hmemU⟩
  have htrue : outFull ⟨outPort, Set.mem_singleton _⟩ (t₀ + 1) = true := hhi (t₀ + 1) (by linarith)
  exact Bool.false_ne_true (hlim_false.symm.trans (hval.symm.trans htrue))

/-- Corollary (`main.tex:1688-1690`): The weird module `WM` does NOT have finite delay. -/
theorem weirdModule_not_hasFiniteDelay {Port : Type u} (outPort : Port) :
    ¬ (weirdModule outPort).HasFiniteDelay := fun hfd ↦
  weirdModule_not_isLimitClosed outPort
    ((IntervalModule.isLimitClosed_iff_hasFiniteDelay (weirdModule_isSubsetClosed outPort)).mpr hfd)

/-- Converse example (`main.tex:1657-1661`): A non-vacuous, subset-closed, bounded-delay (hence
limit-closed) interval module that is NOT extendible. On any interval `I`, output `out` is
feasible iff it is `0` for `t < 0` and satisfies `out(t) = out(t + 1)` whenever `t, t + 1 ∈ I`. -/
@[expose] def limitClosedNotExtendible {Port : Type u} (outPort : Port) : IntervalModule Port where
  inputs := ∅
  outputs := {outPort}
  spec I _ := { out |
    (∀ t : I, t.1 < 0 → out ⟨outPort, Set.mem_singleton _⟩ t = false) ∧
    (∀ (t : I) (ht1 : t.1 + 1 ∈ I),
      out ⟨outPort, Set.mem_singleton _⟩ t = out ⟨outPort, Set.mem_singleton _⟩ ⟨t.1 + 1, ht1⟩) }

/-- `limitClosedNotExtendible` is subset-closed. -/
theorem limitClosedNotExtendible_isSubsetClosed {Port : Type u} (outPort : Port) :
    (limitClosedNotExtendible outPort).IsSubsetClosed :=
  IntervalModule.isSubsetClosed_iff.mpr fun _ _ hIJ _ _ ⟨hneg, hper⟩ ↦
    ⟨fun t ht ↦ hneg ⟨t.1, hIJ t.2⟩ ht, fun t ht1 ↦ hper ⟨t.1, hIJ t.2⟩ (hIJ ht1)⟩

/-- `limitClosedNotExtendible` is non-vacuous on `ℝ` (the constant-`false` output is feasible). -/
theorem limitClosedNotExtendible_nonempty_univ {Port : Type u} (outPort : Port) :
    (fun _ : ({outPort} : Set Port) ↦ fun _ : ℝ ↦ false) ∈
      (limitClosedNotExtendible outPort).toBasicModule.spec (fun _ _ ↦ false) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- `limitClosedNotExtendible` has bounded delay with bound `B = 1`. -/
theorem limitClosedNotExtendible_hasBoundedDelay {Port : Type u} (outPort : Port) :
    (limitClosedNotExtendible outPort).HasBoundedDelay 1 := by
  refine ⟨by norm_num, fun J inp out hnot ↦ ?_⟩
  by_cases hneg : ∀ t : J, t.1 < 0 → out ⟨outPort, Set.mem_singleton _⟩ t = false
  · have hper_fail : ¬ ∀ (t : J) (ht1 : t.1 + 1 ∈ J),
        out ⟨outPort, Set.mem_singleton _⟩ t =
          out ⟨outPort, Set.mem_singleton _⟩ ⟨t.1 + 1, ht1⟩ := fun hper ↦ hnot ⟨hneg, hper⟩
    push Not at hper_fail
    obtain ⟨t, ht1, hne⟩ := hper_fail
    have hsub : TimeInterval.Icc t.1 (t.1 + 1) ≤ J := fun s hs ↦
      J.ordConnected.out t.2 ht1 (TimeInterval.mem_Icc.mp hs)
    refine ⟨TimeInterval.Icc t.1 (t.1 + 1), hsub, TimeInterval.isCompact_Icc _ _, ?_, ?_⟩
    · rw [TimeInterval.length_Icc (by linarith)]
      linarith
    · rintro ⟨_, hperI⟩
      have htI : t.1 ∈ TimeInterval.Icc t.1 (t.1 + 1) :=
        TimeInterval.mem_Icc.mpr ⟨le_rfl, by linarith⟩
      have ht1I : t.1 + 1 ∈ TimeInterval.Icc t.1 (t.1 + 1) :=
        TimeInterval.mem_Icc.mpr ⟨by linarith, le_rfl⟩
      exact hne (hperI ⟨t.1, htI⟩ ht1I)
  · push Not at hneg
    obtain ⟨t, htlt, hne⟩ := hneg
    have hsub : TimeInterval.Icc t.1 t.1 ≤ J := fun s hs ↦ by
      have hs' := TimeInterval.mem_Icc.mp hs
      have hst : s = t.1 := le_antisymm hs'.2 hs'.1
      exact hst ▸ t.2
    refine ⟨TimeInterval.Icc t.1 t.1, hsub, TimeInterval.isCompact_Icc _ _, ?_, ?_⟩
    · rw [TimeInterval.length_Icc le_rfl]
      linarith
    · rintro ⟨hnegI, _⟩
      exact hne (hnegI ⟨t.1, TimeInterval.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩ htlt)

/-- `limitClosedNotExtendible` is limit-closed (`main.tex:1657-1661`). -/
theorem limitClosedNotExtendible_isLimitClosed {Port : Type u} (outPort : Port) :
    (limitClosedNotExtendible outPort).IsLimitClosed :=
  (IntervalModule.isLimitClosed_iff_hasFiniteDelay
    (limitClosedNotExtendible_isSubsetClosed outPort)).mpr
    (limitClosedNotExtendible_hasBoundedDelay outPort).hasFiniteDelay

/-- `limitClosedNotExtendible` is NOT extendible (`main.tex:1657-1661`): the execution `out ≡ true`
on `[0, 0]` is feasible on `[0, 0]` but admits no extension to `ℝ`. -/
theorem limitClosedNotExtendible_not_isExtendible {Port : Type u} (outPort : Port) :
    ¬ (limitClosedNotExtendible outPort).IsExtendible := by
  intro hext
  let I := TimeInterval.Icc 0 0
  have hfeas : (fun _ : ({outPort} : Set Port) ↦ fun _ : I ↦ true) ∈
      (limitClosedNotExtendible outPort).spec I (fun p ↦ p.2.elim) := by
    refine ⟨fun t ht ↦ ?_, fun t ht1 ↦ ?_⟩
    · have ht' := TimeInterval.mem_Icc.mp t.2
      linarith
    · have ht' := TimeInterval.mem_Icc.mp t.2
      have ht1' := TimeInterval.mem_Icc.mp ht1
      linarith
  obtain ⟨_, outFull, ⟨hneg, hper⟩, _, hout_eq⟩ :=
    (IntervalModule.isExtendible_iff.mp hext) I (fun p ↦ p.2.elim) _ hfeas
  have hneg1 : outFull ⟨outPort, Set.mem_singleton _⟩ (-1) = false :=
    hneg ⟨-1, TimeInterval.mem_univ _⟩ (by norm_num)
  have hshift : outFull ⟨outPort, Set.mem_singleton _⟩ (-1) =
      outFull ⟨outPort, Set.mem_singleton _⟩ 0 := by
    have h := hper ⟨-1, TimeInterval.mem_univ _⟩ (TimeInterval.mem_univ _)
    change outFull ⟨outPort, Set.mem_singleton _⟩ (-1) =
      outFull ⟨outPort, Set.mem_singleton _⟩ (-1 + 1) at h
    simpa using h
  have h0_false : outFull ⟨outPort, Set.mem_singleton _⟩ 0 = false := hshift.symm.trans hneg1
  have h0_true : outFull ⟨outPort, Set.mem_singleton _⟩ 0 = true :=
    congrFun (congrFun hout_eq ⟨outPort, Set.mem_singleton _⟩)
      ⟨0, TimeInterval.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
  exact Bool.false_ne_true (h0_false.symm.trans h0_true)

end Papers.arxiv_2208_08147
