module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Barber, Neil I. Gillespie, J. M.
   Taylor, "Post-selection-free preparation of high-quality physical qubits", arXiv:2209.05391v2,
   https://arxiv.org/abs/2209.05391v2, DOI: https://doi.org/10.22331/q-2023-05-04-994. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05391.TolerantCycles
import all Papers.arxiv_2209_05391.TolerantCycles

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Causal Backward Light Cones and Cycle Light-Cone Circuits

This module formalizes the causal backward light-cone framework for reversible CNOT/Toffoli
circuits, together with the four explicit light-cone circuits from the paper's cycle and
fault-tolerant cycle constructions, their parallel schedules, their scheduled `NoisyOp` lists,
and their exact output equivalences to the scheduled even-cycle circuits under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2209.05391».backwardConeStep`, `Papers.«arxiv-2209.05391».backwardCone`,
  `Papers.«arxiv-2209.05391».backwardConeWithGates`, `Papers.«arxiv-2209.05391».coneGates`,
  `Papers.«arxiv-2209.05391».subset_backwardCone`,
  `Papers.«arxiv-2209.05391».circuitPerm_eq_backwardCone`: backward causal light cones and
  causal invariance of output coordinates.
- `Papers.«arxiv-2209.05391».smallCycleCone`, `Papers.«arxiv-2209.05391».largeCycleCone`,
  `Papers.«arxiv-2209.05391».smallTolerantCone`,
  `Papers.«arxiv-2209.05391».largeTolerantCone`: the four explicit `yquant/*-light-cone`
  circuits, their backward light cones (`Finset.univ`), and their `(n, 1, 1)` purification
  theorems.
- `Papers.«arxiv-2209.05391».smallCycleConeSchedule`,
  `Papers.«arxiv-2209.05391».largeCycleConeSchedule`,
  `Papers.«arxiv-2209.05391».smallTolerantConeSchedule`,
  `Papers.«arxiv-2209.05391».largeTolerantConeSchedule`, and `smallCycleConeOps`,
  `largeCycleConeOps`, `smallTolerantConeOps`, `largeTolerantConeOps`: depth-4 and depth-6
  parallel schedules and computable `NoisyOp` lists matching the simulated schedules (including the
  trailing idle on the output qubit after each short light cone).
- `Papers.«arxiv-2209.05391».fin_shift_succ`, `Papers.«arxiv-2209.05391».cycleConeEmb`,
  `Papers.«arxiv-2209.05391».circuitPerm_smallCycleCone_eq_cycleEvenSchedule`,
  `Papers.«arxiv-2209.05391».circuitPerm_largeCycleCone_eq_cycleEvenSchedule`,
  `Papers.«arxiv-2209.05391».circuitPerm_smallTolerantCone_eq_extendedCycleEvenSchedule`,
  `Papers.«arxiv-2209.05391».circuitPerm_largeTolerantCone_eq_extendedCycleEvenSchedule`: embedding
  into even cycles and exact equivalence between the explicit light-cone outputs and the
  4-round and 6-round even-cycle schedules.

## Source correspondence

- `purification.tex` (`arXiv:2209.05391`):
  - Section 3.3 (`sec:graphs`, lines 540–561, 630–642) and `yquant/small-light-cone`,
    `yquant/large-light-cone`, `yquant/small-tolerant-light-cone`,
    `yquant/large-tolerant-light-cone`: backward light cones, explicit circuits, trailing idle
    steps on the short light cones, and equivalence to the even-cycle schedules.
  - Section 4 (`sec:performance`, Table 2 at lines 684–687, lines 699–704): parallel schedules
    (depth 4 and depth 6) and `NoisyOp` lists.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2209_05391

/-! ### Causal backward light cones -/

section LightCones

variable {ι : Type*} [DecidableEq ι]

/-- Single-gate backward step updating the causal cone `S` when walking from outputs to
inputs. -/
@[expose] def backwardConeStep (g : Gate ι) (S : Finset ι) : Finset ι :=
  if Disjoint g.support S then S else S ∪ g.support

theorem backwardConeStep_def (g : Gate ι) (S : Finset ι) :
    backwardConeStep g S = if Disjoint g.support S then S else S ∪ g.support := rfl

/-- The backward causal light cone of output qubits `S` through circuit `circ`. -/
@[expose] def backwardCone (circ : List (Gate ι)) (S : Finset ι) : Finset ι :=
  circ.foldr backwardConeStep S

theorem backwardCone_def (circ : List (Gate ι)) (S : Finset ι) :
    backwardCone circ S = circ.foldr backwardConeStep S := rfl

/-- Helper returning both `(backwardCone circ S, coneGates circ S)`. -/
@[expose] def backwardConeWithGates : List (Gate ι) → Finset ι → Finset ι × List (Gate ι)
  | [], S => (S, [])
  | g :: gs, S =>
      let res := backwardConeWithGates gs S
      if Disjoint g.support res.1 then res else (res.1 ∪ g.support, g :: res.2)

theorem backwardConeWithGates_nil (S : Finset ι) :
    backwardConeWithGates ([] : List (Gate ι)) S = (S, []) := rfl

theorem backwardConeWithGates_cons (g : Gate ι) (gs : List (Gate ι)) (S : Finset ι) :
    backwardConeWithGates (g :: gs) S =
      let res := backwardConeWithGates gs S
      if Disjoint g.support res.1 then res else (res.1 ∪ g.support, g :: res.2) := rfl

/-- The subcircuit of `circ` consisting of gates inside the backward causal light cone of `S`. -/
@[expose] def coneGates (circ : List (Gate ι)) (S : Finset ι) : List (Gate ι) :=
  (backwardConeWithGates circ S).2

theorem coneGates_def (circ : List (Gate ι)) (S : Finset ι) :
    coneGates circ S = (backwardConeWithGates circ S).2 := rfl

@[simp] theorem backwardCone_nil (S : Finset ι) :
    backwardCone ([] : List (Gate ι)) S = S := rfl

@[simp] theorem backwardCone_cons (g : Gate ι) (gs : List (Gate ι)) (S : Finset ι) :
    backwardCone (g :: gs) S = backwardConeStep g (backwardCone gs S) := rfl

theorem backwardConeWithGates_fst (circ : List (Gate ι)) (S : Finset ι) :
    (backwardConeWithGates circ S).1 = backwardCone circ S := by
  induction circ with
  | nil => rfl
  | cons g gs ih =>
    dsimp only [backwardConeWithGates]
    rw [backwardCone_cons, backwardConeStep, ← ih]
    split_ifs <;> rfl

@[simp] theorem coneGates_nil (S : Finset ι) :
    coneGates ([] : List (Gate ι)) S = [] := rfl

theorem coneGates_cons (g : Gate ι) (gs : List (Gate ι)) (S : Finset ι) :
    coneGates (g :: gs) S =
      if Disjoint g.support (backwardCone gs S) then coneGates gs S
      else g :: coneGates gs S := by
  simp only [coneGates, backwardConeWithGates, backwardConeWithGates_fst]
  split_ifs <;> rfl

theorem subset_backwardCone (circ : List (Gate ι)) (S : Finset ι) :
    S ⊆ backwardCone circ S := by
  induction circ with
  | nil => exact Finset.Subset.rfl
  | cons g gs ih =>
    rw [backwardCone_cons, backwardConeStep]
    split_ifs
    · exact ih
    · exact ih.trans Finset.subset_union_left

theorem backwardCone_append (gs₁ gs₂ : List (Gate ι)) (S : Finset ι) :
    backwardCone (gs₁ ++ gs₂) S = backwardCone gs₁ (backwardCone gs₂ S) :=
  List.foldr_append

theorem coneGates_append (gs₁ gs₂ : List (Gate ι)) (S : Finset ι) :
    coneGates (gs₁ ++ gs₂) S =
      coneGates gs₁ (backwardCone gs₂ S) ++ coneGates gs₂ S := by
  induction gs₁ with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.cons_append, coneGates_cons, backwardCone_append, ih]
    split_ifs <;> rfl

private lemma gatePerm_eq_on_of_eq_on_support {g : Gate ι} {x x' : ι → ZMod 2}
    (h : ∀ q ∈ g.support, x q = x' q) {q : ι} (hq : q ∈ g.support) :
    gatePerm g x q = gatePerm g x' q := by
  cases g with
  | cnot c t hc =>
    simp only [Gate.support_cnot, Finset.mem_insert, Finset.mem_singleton] at h hq
    by_cases hqt : q = t
    · subst hqt; simp [h q (Or.inr rfl), h c (Or.inl rfl)]
    · rw [gatePerm_apply_of_ne_target _ x hqt, gatePerm_apply_of_ne_target _ x' hqt]
      exact h q hq
  | toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
    simp only [Gate.support_toffoli, Finset.mem_insert, Finset.mem_singleton] at h hq
    by_cases hqt : q = t
    · subst hqt
      simp [h q (Or.inr (Or.inr rfl)), h c₁ (Or.inl rfl), h c₂ (Or.inr (Or.inl rfl))]
    · rw [gatePerm_apply_of_ne_target _ x hqt, gatePerm_apply_of_ne_target _ x' hqt]
      exact h q hq

/-- Light-cone theorem: the output of `circ` on `S` depends only on the initial values of qubits
in `backwardCone circ S`, and coincides on `S` with running `coneGates circ S`. -/
theorem circuitPerm_eq_backwardCone (circ : List (Gate ι)) (S : Finset ι) :
    (∀ x x' : ι → ZMod 2,
      (∀ q ∈ backwardCone circ S, x q = x' q) →
        ∀ q ∈ S, circuitPerm circ x q = circuitPerm circ x' q) ∧
    (∀ x : ι → ZMod 2,
      ∀ q ∈ S, circuitPerm circ x q = circuitPerm (coneGates circ S) x q) := by
  induction circ generalizing S with
  | nil => exact ⟨fun x x' hx q hq ↦ hx q hq, fun x q _ ↦ rfl⟩
  | cons g gs ih =>
    obtain ⟨ih_dep, ih_sub⟩ := ih S
    have hgt : g.target ∈ g.support := by cases g <;> simp
    refine ⟨?_, ?_⟩
    · intro x x' hx q hq
      simp only [circuitPerm_cons_apply]
      apply ih_dep (gatePerm g x) (gatePerm g x')
      · intro r hr
        rw [backwardCone_cons, backwardConeStep] at hx
        split_ifs at hx with hdisj
        · have hrt : r ≠ g.target := fun heq ↦ Finset.disjoint_left.mp hdisj hgt (heq ▸ hr)
          rw [gatePerm_apply_of_ne_target g x hrt, gatePerm_apply_of_ne_target g x' hrt]
          exact hx r hr
        · by_cases hrs : r ∈ g.support
          · exact gatePerm_eq_on_of_eq_on_support
              (fun u hu ↦ hx u (Finset.mem_union_right _ hu)) hrs
          · have hrt : r ≠ g.target := fun heq ↦ hrs (heq ▸ hgt)
            rw [gatePerm_apply_of_ne_target g x hrt, gatePerm_apply_of_ne_target g x' hrt]
            exact hx r (Finset.mem_union_left _ hr)
      · exact hq
    · intro x q hq
      rw [circuitPerm_cons_apply, coneGates_cons]
      split_ifs with hdisj
      · rw [ih_sub (gatePerm g x) q hq]
        have heq_on : ∀ r ∈ backwardCone gs S, gatePerm g x r = x r := fun r hr ↦
          gatePerm_apply_of_ne_target g x (fun heq ↦ Finset.disjoint_left.mp hdisj hgt (heq ▸ hr))
        have ih_cone := ih_dep (gatePerm g x) x heq_on q hq
        rw [ih_sub (gatePerm g x) q hq] at ih_cone
        rw [ih_cone, ih_sub x q hq]
      · simp only [circuitPerm_cons_apply]
        exact ih_sub (gatePerm g x) q hq

end LightCones

/-! ### Bitmask evaluator and computable schedule materialization -/

section BitmaskAndScheduleHelpers

private def maskToVec (n m : ℕ) : Fin n → ZMod 2 :=
  fun i ↦ if m.testBit i.1 then 1 else 0

private def stepMask {n : ℕ} (m : ℕ) : Gate (Fin n) → ℕ
  | .cnot c t _ => if m.testBit c.1 then m ^^^ (1 <<< t.1) else m
  | .toffoli c₁ c₂ t _ _ _ =>
      if m.testBit c₁.1 && m.testBit c₂.1 then m ^^^ (1 <<< t.1) else m

private def runMask {n : ℕ} (circ : List (Gate (Fin n))) (m : ℕ) : ℕ :=
  circ.foldl stepMask m

private lemma testBit_one_shiftLeft (a b : ℕ) : (1 <<< a).testBit b = decide (a = b) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private lemma maskToVec_xor_shift (n m t : ℕ) :
    maskToVec n (m ^^^ (1 <<< t)) =
      fun i ↦ if i.1 = t then maskToVec n m i + 1 else maskToVec n m i := by
  ext i
  by_cases hi : i.1 = t
  · simp only [maskToVec, Nat.testBit_xor, testBit_one_shiftLeft, hi, decide_true, ↓reduceIte]
    cases m.testBit t <;> decide
  · have hne : ¬ t = i.1 := fun h ↦ hi h.symm
    simp only [maskToVec, Nat.testBit_xor, testBit_one_shiftLeft, hi, ↓reduceIte, hne,
      decide_false]
    cases m.testBit i.1 <;> decide

private lemma maskToVec_stepMask {n : ℕ} (m : ℕ) (g : Gate (Fin n)) :
    maskToVec n (stepMask m g) = gatePerm g (maskToVec n m) := by
  cases g with
  | cnot c t hct =>
    ext i
    simp only [stepMask]
    by_cases hc : m.testBit c.1 = true
    · simp only [hc, ↓reduceIte, maskToVec_xor_shift]
      by_cases hi : i = t
      · subst hi; simp [maskToVec, hc]
      · have hvi : i.1 ≠ t.1 := Fin.val_ne_of_ne hi
        simp only [hvi, ↓reduceIte, gatePerm_cnot_apply, Function.update_of_ne hi]
    · have hcf : m.testBit c.1 = false := Bool.eq_false_iff.mpr hc
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
      by_cases hi : i = t
      · subst hi; simp [maskToVec, hcf]
      · rw [gatePerm_cnot_apply, Function.update_of_ne hi]
  | toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
    ext i
    simp only [stepMask]
    by_cases hc : (m.testBit c₁.1 && m.testBit c₂.1) = true
    · obtain ⟨hc₁, hc₂⟩ := Bool.and_eq_true_iff.mp hc
      simp only [hc, ↓reduceIte, maskToVec_xor_shift]
      by_cases hi : i = t
      · subst hi; simp [maskToVec, hc₁, hc₂]
      · have hvi : i.1 ≠ t.1 := Fin.val_ne_of_ne hi
        simp only [hvi, ↓reduceIte, gatePerm_toffoli_apply, Function.update_of_ne hi]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
      by_cases hi : i = t
      · subst hi; simp only [gatePerm_toffoli_apply_target, maskToVec]
        cases h1 : m.testBit c₁.1 <;> cases h2 : m.testBit c₂.1 <;> simp_all
      · rw [gatePerm_toffoli_apply, Function.update_of_ne hi]

private lemma maskToVec_runMask {n : ℕ} (circ : List (Gate (Fin n))) (m : ℕ) :
    maskToVec n (runMask circ m) = circuitPerm circ (maskToVec n m) := by
  induction circ generalizing m with
  | nil => rfl
  | cons g gs ih =>
    simp only [runMask, List.foldl_cons, circuitPerm_cons_apply]
    rw [← runMask, ih, maskToVec_stepMask]

private lemma maskToVec_shiftLeft_one {n : ℕ} (a : Fin n) :
    maskToVec n (1 <<< a.1) = Pi.single a (1 : ZMod 2) := by
  ext i
  rw [maskToVec, testBit_one_shiftLeft]
  by_cases hi : i = a
  · subst hi; simp
  · have hne : a.1 ≠ i.1 := (Fin.val_ne_of_ne hi).symm
    simp [hne, hi]

private lemma vector_eq_zero_of_hammingNorm_eq_zero {ι : Type*} [Fintype ι]
    {x : ι → ZMod 2} (hx : hammingNorm x = 0) : x = 0 := by
  classical
  ext i
  by_contra hne
  have hmem : i ∈ Finset.univ.filter fun j : ι ↦ x j ≠ 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
  have hpos : 0 < hammingNorm x := Finset.card_pos.mpr ⟨i, hmem⟩
  omega

private lemma eq_single_of_hammingNorm_eq_one {n : ℕ} {x : Fin n → ZMod 2}
    (hx : hammingNorm x = 1) : ∃ a : Fin n, x = Pi.single a (1 : ZMod 2) := by
  have hcard : (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card = 1 := hx
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  refine ⟨a, funext fun i ↦ ?_⟩
  by_cases hi : i = a
  · subst hi
    have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ x j ≠ 0 := by
      rw [ha]; exact Finset.mem_singleton_self i
    have hne : x i ≠ 0 := (Finset.mem_filter.mp hmem).2
    have hval : x i = 1 := by
      generalize x i = z at hne
      fin_cases z
      · exact False.elim (hne rfl)
      · rfl
    simp [hval]
  · have hnot : i ∉ Finset.univ.filter fun j : Fin n ↦ x j ≠ 0 := by
      rw [ha]; exact Finset.notMem_singleton.mpr hi
    have hzero : x i = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    simp [hi, hzero]

private def gateSupportMask {n : ℕ} : Gate (Fin n) → ℕ
  | .cnot c t _ => (1 <<< c.1) ||| (1 <<< t.1)
  | .toffoli c₁ c₂ t _ _ _ => (1 <<< c₁.1) ||| (1 <<< c₂.1) ||| (1 <<< t.1)

private def backwardConeMaskStep {n : ℕ} (g : Gate (Fin n)) (m : ℕ) : ℕ :=
  let gm := gateSupportMask g
  if gm &&& m = 0 then m else m ||| gm

private def backwardConeMask {n : ℕ} (circ : List (Gate (Fin n))) (m : ℕ) : ℕ :=
  circ.foldr backwardConeMaskStep m

private lemma testBit_gateSupportMask {n : ℕ} (g : Gate (Fin n)) (q : Fin n) :
    (gateSupportMask g).testBit q.1 = decide (q ∈ g.support) := by
  cases g with
  | cnot c t hc =>
    simp only [gateSupportMask, Nat.testBit_or, testBit_one_shiftLeft, Gate.support_cnot,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases hqc : q = c
    · subst hqc; simp
    · by_cases hqt : q = t
      · subst hqt; simp
      · have h1 : c.1 ≠ q.1 := (Fin.val_ne_of_ne hqc).symm
        have h2 : t.1 ≠ q.1 := (Fin.val_ne_of_ne hqt).symm
        simp [hqc, hqt, h1, h2]
  | toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
    simp only [gateSupportMask, Nat.testBit_or, testBit_one_shiftLeft, Gate.support_toffoli,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases hq1 : q = c₁
    · subst hq1; simp
    · by_cases hq2 : q = c₂
      · subst hq2; simp
      · by_cases hq3 : q = t
        · subst hq3; simp
        · have hc1 : c₁.1 ≠ q.1 := (Fin.val_ne_of_ne hq1).symm
          have hc2 : c₂.1 ≠ q.1 := (Fin.val_ne_of_ne hq2).symm
          have ht : t.1 ≠ q.1 := (Fin.val_ne_of_ne hq3).symm
          simp [hq1, hq2, hq3, hc1, hc2, ht]

private lemma land_eq_zero_iff_disjoint {n : ℕ} (g : Gate (Fin n)) (S : Finset (Fin n)) (m : ℕ)
    (hm : ∀ q : Fin n, m.testBit q.1 = true ↔ q ∈ S)
    (hm_lt : ∀ i : ℕ, n ≤ i → m.testBit i = false) :
    gateSupportMask g &&& m = 0 ↔ Disjoint g.support S := by
  have hbit : gateSupportMask g &&& m = 0 ↔
      ∀ i : ℕ, (gateSupportMask g).testBit i = true → m.testBit i = false := by
    refine ⟨fun h i hi ↦ ?_, fun h ↦ Nat.eq_of_testBit_eq fun i ↦ ?_⟩
    · have := congrArg (fun x : ℕ ↦ x.testBit i) h
      simp only [Nat.testBit_and, Nat.zero_testBit, hi, Bool.true_and] at this
      exact this
    · rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases h1 : (gateSupportMask g).testBit i = true
      · simp [h1, h i h1]
      · simp [Bool.eq_false_iff.mpr h1]
  have hgm_lt : ∀ i : ℕ, (gateSupportMask g).testBit i = true → i < n := by
    intro i hi
    cases g with
    | cnot c t _ =>
      simp only [gateSupportMask, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true,
        decide_eq_true_eq] at hi
      rcases hi with h1 | h1
      · rw [← h1]; exact c.2
      · rw [← h1]; exact t.2
    | toffoli c₁ c₂ t _ _ _ =>
      simp only [gateSupportMask, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true,
        decide_eq_true_eq] at hi
      rcases hi with (h1 | h1) | h1
      · rw [← h1]; exact c₁.2
      · rw [← h1]; exact c₂.2
      · rw [← h1]; exact t.2
  rw [hbit, Finset.disjoint_left]
  refine ⟨fun h q hq hqS ↦ ?_, fun h i hi ↦ ?_⟩
  · have htb : (gateSupportMask g).testBit q.1 = true := by
      simp [testBit_gateSupportMask, hq]
    have hf := h q.1 htb
    have ht := (hm q).2 hqS
    simp_all
  · by_cases hin : i < n
    · let q : Fin n := ⟨i, hin⟩
      have hq : q ∈ g.support := by
        have htb := testBit_gateSupportMask g q
        rw [hi] at htb
        exact of_decide_eq_true htb.symm
      have hqS : q ∉ S := h hq
      exact Bool.eq_false_iff.mpr fun ht ↦ hqS ((hm q).1 ht)
    · exact hm_lt i (Nat.le_of_not_lt hin)

private lemma mem_backwardCone_iff_testBit_aux {n : ℕ} (circ : List (Gate (Fin n)))
    (S : Finset (Fin n)) (m : ℕ)
    (hm : ∀ q : Fin n, m.testBit q.1 = true ↔ q ∈ S)
    (hm_lt : ∀ i : ℕ, n ≤ i → m.testBit i = false) :
    (∀ q : Fin n, (backwardConeMask circ m).testBit q.1 = true ↔ q ∈ backwardCone circ S) ∧
    (∀ i : ℕ, n ≤ i → (backwardConeMask circ m).testBit i = false) := by
  induction circ with
  | nil => exact ⟨hm, hm_lt⟩
  | cons g gs ih =>
    rcases ih with ⟨ihm, ihlt⟩
    rw [backwardConeMask, List.foldr_cons, backwardCone_cons, backwardConeStep]
    change (∀ q : Fin n, (backwardConeMaskStep g (backwardConeMask gs m)).testBit q.1 = true ↔
        q ∈ if Disjoint g.support (backwardCone gs S) then backwardCone gs S
            else backwardCone gs S ∪ g.support) ∧
      (∀ i : ℕ, n ≤ i → (backwardConeMaskStep g (backwardConeMask gs m)).testBit i = false)
    rw [backwardConeMaskStep]
    have hdisj := land_eq_zero_iff_disjoint g (backwardCone gs S) (backwardConeMask gs m) ihm ihlt
    by_cases h1 : gateSupportMask g &&& backwardConeMask gs m = 0 <;>
      by_cases h2 : Disjoint g.support (backwardCone gs S) <;>
      simp only [h1, h2, ↓reduceIte]
    · exact ⟨ihm, ihlt⟩
    · exact absurd (hdisj.mp h1) h2
    · exact absurd (hdisj.mpr h2) h1
    · constructor
      · intro q
        rw [Nat.testBit_or, Bool.or_eq_true, ihm q, Finset.mem_union, testBit_gateSupportMask,
          decide_eq_true_eq]
      · intro i hi
        rw [Nat.testBit_or, ihlt i hi, Bool.false_or]
        cases g with
        | cnot c t _ =>
          simp only [gateSupportMask, Nat.testBit_or, testBit_one_shiftLeft]
          have hc : c.1 ≠ i := Nat.ne_of_lt (lt_of_lt_of_le c.2 hi)
          have ht : t.1 ≠ i := Nat.ne_of_lt (lt_of_lt_of_le t.2 hi)
          simp [hc, ht]
        | toffoli c₁ c₂ t _ _ _ =>
          simp only [gateSupportMask, Nat.testBit_or, testBit_one_shiftLeft]
          have hc₁ : c₁.1 ≠ i := Nat.ne_of_lt (lt_of_lt_of_le c₁.2 hi)
          have hc₂ : c₂.1 ≠ i := Nat.ne_of_lt (lt_of_lt_of_le c₂.2 hi)
          have ht : t.1 ≠ i := Nat.ne_of_lt (lt_of_lt_of_le t.2 hi)
          simp [hc₁, hc₂, ht]

private lemma mem_backwardCone_singleton_iff_testBit {n : ℕ} (circ : List (Gate (Fin n)))
    (o q : Fin n) :
    q ∈ backwardCone circ {o} ↔ (backwardConeMask circ (1 <<< o.1)).testBit q.1 = true := by
  have hm : ∀ r : Fin n, (1 <<< o.1).testBit r.1 = true ↔ r ∈ ({o} : Finset (Fin n)) := by
    intro r
    rw [testBit_one_shiftLeft, decide_eq_true_eq, Finset.mem_singleton, Fin.ext_iff, eq_comm]
  have hm_lt : ∀ i : ℕ, n ≤ i → (1 <<< o.1).testBit i = false := by
    intro i hi
    rw [testBit_one_shiftLeft, decide_eq_false_iff_not]
    exact Nat.ne_of_lt (lt_of_lt_of_le o.2 hi)
  exact ((mem_backwardCone_iff_testBit_aux circ {o} (1 <<< o.1) hm hm_lt).1 q).symm

private lemma isPurificationPerm_of_single_bit {n : ℕ} {o : Fin n}
    {circ : List (Gate (Fin n))}
    (h1 : ∀ a : Fin n, (runMask circ (1 <<< a.1)).testBit o.1 = false) :
    IsPurificationPerm {o} 1 (circuitPerm circ) := by
  rw [isPurificationPerm_def]
  intro x hx k hk
  rw [Finset.mem_singleton.mp hk]
  have hcases : hammingNorm x = 0 ∨ hammingNorm x = 1 := by omega
  rcases hcases with h0 | h1'
  · rw [vector_eq_zero_of_hammingNorm_eq_zero h0, circuitPerm_zero]; rfl
  · obtain ⟨a, rfl⟩ := eq_single_of_hammingNorm_eq_one h1'
    rw [← maskToVec_shiftLeft_one, ← maskToVec_runMask]
    simp [maskToVec, h1 a]

/-- Computable materialization of a parallel round on `Fin n` into `NoisyOp`s by appending idle
operations on inactive qubits in increasing index order. -/
@[expose] def finRoundToNoisyOps {n : ℕ} (r : List (Gate (Fin n))) : List (NoisyOp (Fin n)) :=
  let active : Finset (Fin n) := r.foldr (fun g s ↦ g.support ∪ s) ∅
  r.map NoisyOp.gate ++
    (((List.finRange n).filter fun q ↦ decide (q ∉ active)).map NoisyOp.idle)

theorem finRoundToNoisyOps_def {n : ℕ} (r : List (Gate (Fin n))) :
    finRoundToNoisyOps r =
      let active : Finset (Fin n) := r.foldr (fun g s ↦ g.support ∪ s) ∅
      r.map NoisyOp.gate ++
        (((List.finRange n).filter fun q ↦ decide (q ∉ active)).map NoisyOp.idle) := rfl

/-- Computable materialization of a `ParallelSchedule (Fin n)` into a list of `NoisyOp`s. -/
@[expose] def ParallelSchedule.toNoisyOpsFin {n : ℕ} (S : ParallelSchedule (Fin n)) :
    List (NoisyOp (Fin n)) :=
  (S.rounds.map finRoundToNoisyOps).flatten

theorem ParallelSchedule.toNoisyOpsFin_def {n : ℕ} (S : ParallelSchedule (Fin n)) :
    S.toNoisyOpsFin = (S.rounds.map finRoundToNoisyOps).flatten := rfl

theorem finRoundToNoisyOps_perm_roundToNoisyOps {n : ℕ} (r : List (Gate (Fin n))) :
    (finRoundToNoisyOps r).Perm (roundToNoisyOps r) := by
  rw [finRoundToNoisyOps_def, roundToNoisyOps_def]
  refine List.Perm.append_left _ (List.Perm.map _ ?_)
  set active : Finset (Fin n) := r.foldr (fun g s ↦ g.support ∪ s) ∅
  have h1 : ((List.finRange n).filter fun q ↦ decide (q ∉ active)).Nodup :=
    (List.nodup_finRange n).filter _
  have h2 : (Finset.univ.filter fun q ↦ q ∉ active).toList.Nodup :=
    Finset.nodup_toList _
  rw [List.perm_ext_iff_of_nodup h1 h2]
  intro q
  simp

end BitmaskAndScheduleHelpers

/-! ### Explicit `yquant/*-light-cone` circuits, schedules, and `NoisyOp` lists -/

section ExplicitLightCones

/-- Small light cone over a long even cycle (`yquant/small-light-cone`, 6 qubits, 6 gates,
output on `q[3]`). Even qubits `0, 2, 4` are vertices; odd qubits `1, 3, 5` are edges. -/
@[expose] def smallCycleCone : List (Gate (Fin 6)) :=
  [ Gate.cnot 5 4 (by decide), Gate.cnot 1 0 (by decide), Gate.cnot 3 2 (by decide),
    Gate.cnot 1 2 (by decide), Gate.cnot 3 4 (by decide),
    Gate.toffoli 2 4 3 (by decide) (by decide) (by decide) ]

theorem smallCycleCone_def : smallCycleCone =
    [ Gate.cnot 5 4 (by decide), Gate.cnot 1 0 (by decide), Gate.cnot 3 2 (by decide),
      Gate.cnot 1 2 (by decide), Gate.cnot 3 4 (by decide),
      Gate.toffoli 2 4 3 (by decide) (by decide) (by decide) ] := rfl

@[simp] theorem smallCycleCone_length : smallCycleCone.length = 6 := rfl

theorem smallCycleCone_cone : backwardCone smallCycleCone {3} = Finset.univ := by
  ext q
  rw [mem_backwardCone_singleton_iff_testBit]
  simp only [Finset.mem_univ, iff_true]
  fin_cases q <;> decide

/-- `smallCycleCone` is a `(6, 1, 1)` purification circuit outputting on wire `3`. -/
theorem smallCycleCone_isPurification : IsNKEPurification 6 1 1 {3} smallCycleCone := by
  rw [isNKEPurification_def]
  refine ⟨Finset.card_singleton 3, isPurificationPerm_of_single_bit fun a ↦ ?_⟩
  fin_cases a <;> decide

/-- Large light cone over a long even cycle (`yquant/large-light-cone`, 10 qubits, 12 gates,
output on `q[5]`). Even qubits `0, 2, 4, 6, 8` are vertices; odd qubits `1, 3, 5, 7, 9` are
edges. -/
@[expose] def largeCycleCone : List (Gate (Fin 10)) :=
  [ Gate.cnot 9 8 (by decide), Gate.cnot 5 4 (by decide), Gate.cnot 1 0 (by decide),
    Gate.cnot 7 6 (by decide), Gate.cnot 3 2 (by decide), Gate.cnot 5 6 (by decide),
    Gate.cnot 1 2 (by decide), Gate.cnot 7 8 (by decide), Gate.cnot 3 4 (by decide),
    Gate.toffoli 6 8 7 (by decide) (by decide) (by decide),
    Gate.toffoli 2 4 3 (by decide) (by decide) (by decide),
    Gate.toffoli 4 6 5 (by decide) (by decide) (by decide) ]

theorem largeCycleCone_def : largeCycleCone =
    [ Gate.cnot 9 8 (by decide), Gate.cnot 5 4 (by decide), Gate.cnot 1 0 (by decide),
      Gate.cnot 7 6 (by decide), Gate.cnot 3 2 (by decide), Gate.cnot 5 6 (by decide),
      Gate.cnot 1 2 (by decide), Gate.cnot 7 8 (by decide), Gate.cnot 3 4 (by decide),
      Gate.toffoli 6 8 7 (by decide) (by decide) (by decide),
      Gate.toffoli 2 4 3 (by decide) (by decide) (by decide),
      Gate.toffoli 4 6 5 (by decide) (by decide) (by decide) ] := rfl

@[simp] theorem largeCycleCone_length : largeCycleCone.length = 12 := rfl

theorem largeCycleCone_cone : backwardCone largeCycleCone {5} = Finset.univ := by
  ext q
  rw [mem_backwardCone_singleton_iff_testBit]
  simp only [Finset.mem_univ, iff_true]
  fin_cases q <;> decide

/-- `largeCycleCone` is a `(10, 1, 1)` purification circuit outputting on wire `5`. -/
theorem largeCycleCone_isPurification : IsNKEPurification 10 1 1 {5} largeCycleCone := by
  rw [isNKEPurification_def]
  refine ⟨Finset.card_singleton 5, isPurificationPerm_of_single_bit fun a ↦ ?_⟩
  fin_cases a <;> decide

/-- Small light cone for the extended fault-tolerant circuit (`yquant/small-tolerant-light-cone`,
10 qubits, 13 gates, output on `q[5]`). Even qubits are vertices; odd qubits are edges. -/
@[expose] def smallTolerantCone : List (Gate (Fin 10)) :=
  [ Gate.cnot 7 6 (by decide), Gate.cnot 3 2 (by decide), Gate.cnot 9 8 (by decide),
    Gate.cnot 5 4 (by decide), Gate.cnot 1 0 (by decide), Gate.cnot 7 8 (by decide),
    Gate.cnot 3 4 (by decide), Gate.cnot 5 6 (by decide), Gate.cnot 1 2 (by decide),
    Gate.toffoli 5 7 6 (by decide) (by decide) (by decide),
    Gate.toffoli 1 3 2 (by decide) (by decide) (by decide),
    Gate.toffoli 3 5 4 (by decide) (by decide) (by decide),
    Gate.toffoli 4 6 5 (by decide) (by decide) (by decide) ]

theorem smallTolerantCone_def : smallTolerantCone =
    [ Gate.cnot 7 6 (by decide), Gate.cnot 3 2 (by decide), Gate.cnot 9 8 (by decide),
      Gate.cnot 5 4 (by decide), Gate.cnot 1 0 (by decide), Gate.cnot 7 8 (by decide),
      Gate.cnot 3 4 (by decide), Gate.cnot 5 6 (by decide), Gate.cnot 1 2 (by decide),
      Gate.toffoli 5 7 6 (by decide) (by decide) (by decide),
      Gate.toffoli 1 3 2 (by decide) (by decide) (by decide),
      Gate.toffoli 3 5 4 (by decide) (by decide) (by decide),
      Gate.toffoli 4 6 5 (by decide) (by decide) (by decide) ] := rfl

@[simp] theorem smallTolerantCone_length : smallTolerantCone.length = 13 := rfl

theorem smallTolerantCone_cone : backwardCone smallTolerantCone {5} = Finset.univ := by
  ext q
  rw [mem_backwardCone_singleton_iff_testBit]
  simp only [Finset.mem_univ, iff_true]
  fin_cases q <;> decide

/-- `smallTolerantCone` is a `(10, 1, 1)` purification circuit outputting on wire `5`. -/
theorem smallTolerantCone_isPurification : IsNKEPurification 10 1 1 {5} smallTolerantCone := by
  rw [isNKEPurification_def]
  refine ⟨Finset.card_singleton 5, isPurificationPerm_of_single_bit fun a ↦ ?_⟩
  fin_cases a <;> decide

/-- Large light cone for the extended fault-tolerant circuit (`yquant/large-tolerant-light-cone`,
14 qubits, 21 gates, output on `q[7]`). Even qubits are vertices; odd qubits are edges. -/
@[expose] def largeTolerantCone : List (Gate (Fin 14)) :=
  [ Gate.cnot 11 10 (by decide), Gate.cnot 7 6 (by decide), Gate.cnot 3 2 (by decide),
    Gate.cnot 13 12 (by decide), Gate.cnot 9 8 (by decide), Gate.cnot 5 4 (by decide),
    Gate.cnot 1 0 (by decide), Gate.cnot 11 12 (by decide), Gate.cnot 7 8 (by decide),
    Gate.cnot 3 4 (by decide), Gate.cnot 9 10 (by decide), Gate.cnot 5 6 (by decide),
    Gate.cnot 1 2 (by decide),
    Gate.toffoli 9 11 10 (by decide) (by decide) (by decide),
    Gate.toffoli 5 7 6 (by decide) (by decide) (by decide),
    Gate.toffoli 1 3 2 (by decide) (by decide) (by decide),
    Gate.toffoli 7 9 8 (by decide) (by decide) (by decide),
    Gate.toffoli 3 5 4 (by decide) (by decide) (by decide),
    Gate.toffoli 8 10 9 (by decide) (by decide) (by decide),
    Gate.toffoli 4 6 5 (by decide) (by decide) (by decide),
    Gate.toffoli 6 8 7 (by decide) (by decide) (by decide) ]

theorem largeTolerantCone_def : largeTolerantCone =
    [ Gate.cnot 11 10 (by decide), Gate.cnot 7 6 (by decide), Gate.cnot 3 2 (by decide),
      Gate.cnot 13 12 (by decide), Gate.cnot 9 8 (by decide), Gate.cnot 5 4 (by decide),
      Gate.cnot 1 0 (by decide), Gate.cnot 11 12 (by decide), Gate.cnot 7 8 (by decide),
      Gate.cnot 3 4 (by decide), Gate.cnot 9 10 (by decide), Gate.cnot 5 6 (by decide),
      Gate.cnot 1 2 (by decide),
      Gate.toffoli 9 11 10 (by decide) (by decide) (by decide),
      Gate.toffoli 5 7 6 (by decide) (by decide) (by decide),
      Gate.toffoli 1 3 2 (by decide) (by decide) (by decide),
      Gate.toffoli 7 9 8 (by decide) (by decide) (by decide),
      Gate.toffoli 3 5 4 (by decide) (by decide) (by decide),
      Gate.toffoli 8 10 9 (by decide) (by decide) (by decide),
      Gate.toffoli 4 6 5 (by decide) (by decide) (by decide),
      Gate.toffoli 6 8 7 (by decide) (by decide) (by decide) ] := rfl

@[simp] theorem largeTolerantCone_length : largeTolerantCone.length = 21 := rfl

theorem largeTolerantCone_cone : backwardCone largeTolerantCone {7} = Finset.univ := by
  ext q
  rw [mem_backwardCone_singleton_iff_testBit]
  simp only [Finset.mem_univ, iff_true]
  fin_cases q <;> decide

/-- `largeTolerantCone` is a `(14, 1, 1)` purification circuit outputting on wire `7`. -/
theorem largeTolerantCone_isPurification : IsNKEPurification 14 1 1 {7} largeTolerantCone := by
  rw [isNKEPurification_def]
  refine ⟨Finset.card_singleton 7, isPurificationPerm_of_single_bit fun a ↦ ?_⟩
  fin_cases a <;> decide

/-- Gate counts of the four explicit `yquant/*-light-cone` circuits. -/
theorem lightCones_lengths :
    smallCycleCone.length = 6 ∧ largeCycleCone.length = 12 ∧
    smallTolerantCone.length = 13 ∧ largeTolerantCone.length = 21 := by
  decide

/-- Depth-4 parallel schedule for `smallCycleCone`: 3 greedy rounds plus the trailing idle round
matching the caption of `fig:light-cone`. -/
@[expose] def smallCycleConeSchedule : ParallelSchedule (Fin 6) where
  rounds := (greedySchedule smallCycleCone).rounds ++ [[]]
  disjoint_rounds := by
    intro r hr
    rw [List.mem_append] at hr
    rcases hr with hr | hr
    · exact (greedySchedule smallCycleCone).disjoint_rounds r hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact List.Pairwise.nil

@[simp] theorem smallCycleConeSchedule_depth : smallCycleConeSchedule.depth = 4 := by decide

theorem smallCycleConeSchedule_toCircuit :
    smallCycleConeSchedule.toCircuit = smallCycleCone := by
  simp [ParallelSchedule.toCircuit_def, smallCycleConeSchedule,
    show (greedySchedule smallCycleCone).rounds.flatten = smallCycleCone from
      greedySchedule_toCircuit smallCycleCone]

/-- Depth-4 greedy parallel schedule for `largeCycleCone`. -/
@[expose] def largeCycleConeSchedule : ParallelSchedule (Fin 10) :=
  greedySchedule largeCycleCone

@[simp] theorem largeCycleConeSchedule_depth : largeCycleConeSchedule.depth = 4 := by decide

theorem largeCycleConeSchedule_toCircuit :
    largeCycleConeSchedule.toCircuit = largeCycleCone :=
  greedySchedule_toCircuit largeCycleCone

/-- Depth-6 parallel schedule for `smallTolerantCone`: 5 greedy rounds plus the trailing idle
round matching the caption of `fig:tolerant-light-cone`. -/
@[expose] def smallTolerantConeSchedule : ParallelSchedule (Fin 10) where
  rounds := (greedySchedule smallTolerantCone).rounds ++ [[]]
  disjoint_rounds := by
    intro r hr
    rw [List.mem_append] at hr
    rcases hr with hr | hr
    · exact (greedySchedule smallTolerantCone).disjoint_rounds r hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact List.Pairwise.nil

@[simp] theorem smallTolerantConeSchedule_depth : smallTolerantConeSchedule.depth = 6 := by decide

theorem smallTolerantConeSchedule_toCircuit :
    smallTolerantConeSchedule.toCircuit = smallTolerantCone := by
  simp [ParallelSchedule.toCircuit_def, smallTolerantConeSchedule,
    show (greedySchedule smallTolerantCone).rounds.flatten = smallTolerantCone from
      greedySchedule_toCircuit smallTolerantCone]

/-- Depth-6 greedy parallel schedule for `largeTolerantCone`. -/
@[expose] def largeTolerantConeSchedule : ParallelSchedule (Fin 14) :=
  greedySchedule largeTolerantCone

@[simp] theorem largeTolerantConeSchedule_depth : largeTolerantConeSchedule.depth = 6 := by decide

theorem largeTolerantConeSchedule_toCircuit :
    largeTolerantConeSchedule.toCircuit = largeTolerantCone :=
  greedySchedule_toCircuit largeTolerantCone

/-- Scheduled `NoisyOp` list for `smallCycleCone`: greedy schedule plus the trailing idle step on
the output qubit `q[3]`. -/
@[expose] def smallCycleConeOps : List (NoisyOp (Fin 6)) :=
  (greedySchedule smallCycleCone).toNoisyOpsFin ++ [NoisyOp.idle 3]

theorem smallCycleConeOps_def :
    smallCycleConeOps =
      (greedySchedule smallCycleCone).toNoisyOpsFin ++ [NoisyOp.idle 3] := rfl

/-- Scheduled `NoisyOp` list for `largeCycleCone` from its 4-round greedy schedule. -/
@[expose] def largeCycleConeOps : List (NoisyOp (Fin 10)) :=
  largeCycleConeSchedule.toNoisyOpsFin

theorem largeCycleConeOps_def :
    largeCycleConeOps = largeCycleConeSchedule.toNoisyOpsFin := rfl

/-- Scheduled `NoisyOp` list for `smallTolerantCone`: greedy schedule plus the trailing idle step
on the output qubit `q[5]`. -/
@[expose] def smallTolerantConeOps : List (NoisyOp (Fin 10)) :=
  (greedySchedule smallTolerantCone).toNoisyOpsFin ++ [NoisyOp.idle 5]

theorem smallTolerantConeOps_def :
    smallTolerantConeOps =
      (greedySchedule smallTolerantCone).toNoisyOpsFin ++ [NoisyOp.idle 5] := rfl

/-- Scheduled `NoisyOp` list for `largeTolerantCone` from its 6-round greedy schedule. -/
@[expose] def largeTolerantConeOps : List (NoisyOp (Fin 14)) :=
  largeTolerantConeSchedule.toNoisyOpsFin

theorem largeTolerantConeOps_def :
    largeTolerantConeOps = largeTolerantConeSchedule.toNoisyOpsFin := rfl

theorem smallCycleConeOps_length : smallCycleConeOps.length = 12 := by decide
theorem largeCycleConeOps_length : largeCycleConeOps.length = 25 := by decide
theorem smallTolerantConeOps_length : smallTolerantConeOps.length = 34 := by decide
theorem largeTolerantConeOps_length : largeTolerantConeOps.length = 55 := by decide

private lemma filterMap_gate_finRoundToNoisyOps {n : ℕ} (r : List (Gate (Fin n)))
    (f : NoisyOp (Fin n) → Option (Gate (Fin n)))
    (hf_gate : ∀ g, f (NoisyOp.gate g) = some g)
    (hf_idle : ∀ q, f (NoisyOp.idle q) = none) :
    ((finRoundToNoisyOps r).filterMap f) = r := by
  rw [finRoundToNoisyOps_def, List.filterMap_append]
  have h1 : ((r.map NoisyOp.gate).filterMap f) = r := by
    induction r with
    | nil => rfl
    | cons g gs ih => simp [hf_gate, ih]
  have h2 : ∀ qs : List (Fin n), ((qs.map NoisyOp.idle).filterMap f) = [] := by
    intro qs
    induction qs with
    | nil => rfl
    | cons q qs ih => simp [hf_idle, ih]
  rw [h1, h2, List.append_nil]

private lemma filterMap_gate_toNoisyOpsFin {n : ℕ} (S : ParallelSchedule (Fin n))
    (f : NoisyOp (Fin n) → Option (Gate (Fin n)))
    (hf_gate : ∀ g, f (NoisyOp.gate g) = some g)
    (hf_idle : ∀ q, f (NoisyOp.idle q) = none) :
    S.toNoisyOpsFin.filterMap f = S.toCircuit := by
  rw [ParallelSchedule.toNoisyOpsFin_def, ParallelSchedule.toCircuit_def]
  induction S.rounds with
  | nil => rfl
  | cons r rs ih =>
    simp [List.map_cons, List.flatten_cons, List.filterMap_append,
      filterMap_gate_finRoundToNoisyOps r f hf_gate hf_idle, ih]

theorem smallCycleConeOps_gates :
    (smallCycleConeOps.filterMap fun op ↦ match op with
      | .idle _ => none
      | .gate g => some g) = smallCycleCone := by
  rw [smallCycleConeOps_def, List.filterMap_append,
    filterMap_gate_toNoisyOpsFin _ _ (fun _ ↦ rfl) (fun _ ↦ rfl), greedySchedule_toCircuit]
  rfl

theorem largeCycleConeOps_gates :
    (largeCycleConeOps.filterMap fun op ↦ match op with
      | .idle _ => none
      | .gate g => some g) = largeCycleCone := by
  rw [largeCycleConeOps_def, filterMap_gate_toNoisyOpsFin _ _ (fun _ ↦ rfl) (fun _ ↦ rfl),
    largeCycleConeSchedule_toCircuit]

theorem smallTolerantConeOps_gates :
    (smallTolerantConeOps.filterMap fun op ↦ match op with
      | .idle _ => none
      | .gate g => some g) = smallTolerantCone := by
  rw [smallTolerantConeOps_def, List.filterMap_append,
    filterMap_gate_toNoisyOpsFin _ _ (fun _ ↦ rfl) (fun _ ↦ rfl), greedySchedule_toCircuit]
  rfl

theorem largeTolerantConeOps_gates :
    (largeTolerantConeOps.filterMap fun op ↦ match op with
      | .idle _ => none
      | .gate g => some g) = largeTolerantCone := by
  rw [largeTolerantConeOps_def, filterMap_gate_toNoisyOpsFin _ _ (fun _ ↦ rfl) (fun _ ↦ rfl),
    largeTolerantConeSchedule_toCircuit]

/-- Modular successor identity for shifted `Fin n` indices. -/
theorem fin_shift_succ (n base j : ℕ) (hn : 0 < n) :
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    (⟨(base + (j + 1)) % n, Nat.mod_lt _ hn⟩ : Fin n) =
      ⟨(base + j) % n, Nat.mod_lt _ hn⟩ + 1 := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  ext
  by_cases hn1 : n = 1
  · subst hn1; simp [Nat.mod_one]
  · have hgt : 1 < n := by omega
    simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hgt, Nat.mod_add_mod, add_assoc]

end ExplicitLightCones

/-! ### Cycle embeddings and light-cone equivalences -/

section CycleEquivalences

/-- Standard embedding of a `2 * r`-qubit segment into an even cycle `cycleGraph (2 * m + 4)`
mapping `2 * j ↦ v_{base + j}` and `2 * j + 1 ↦ e_{base + j}` whenever `r ≤ 2 * m + 4`. -/
@[expose] def cycleConeEmb (m r base : ℕ) (hr : r ≤ 2 * m + 4) :
    Fin (2 * r) ↪ Fin (2 * m + 4) ⊕ (SimpleGraph.cycleGraph (2 * m + 4)).edgeSet :=
  ⟨fun q ↦ if q.1 % 2 = 0 then
      Sum.inl ⟨(base + q.1 / 2) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩
    else
      Sum.inr (cycleEdge (2 * m + 4) (by omega)
        ⟨(base + q.1 / 2) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩), by
    intro a b hab
    have hmod : ∀ x y : ℕ, x < r → y < r →
        (base + x) % (2 * m + 4) = (base + y) % (2 * m + 4) → x = y := by
      intro x y hx hy h
      have : NeZero (2 * m + 4) := ⟨by omega⟩
      have hz : (((base + x) % (2 * m + 4) : ℕ) : ZMod (2 * m + 4)) =
          (((base + y) % (2 * m + 4) : ℕ) : ZMod (2 * m + 4)) := congrArg Nat.cast h
      rw [ZMod.natCast_mod, ZMod.natCast_mod] at hz
      push_cast at hz
      have hxy : ((x : ℕ) : ZMod (2 * m + 4)) = ((y : ℕ) : ZMod (2 * m + 4)) := by
        linear_combination hz
      have hv := congrArg ZMod.val hxy
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hv
      exact hv
    by_cases ha : a.1 % 2 = 0 <;> by_cases hb : b.1 % 2 = 0 <;>
      simp only [ha, hb, ↓reduceIte] at hab
    · have h0 : (base + a.1 / 2) % (2 * m + 4) = (base + b.1 / 2) % (2 * m + 4) := by
        simpa using congrArg Fin.val (Sum.inl.inj hab)
      have hdiv := hmod (a.1 / 2) (b.1 / 2) (by omega) (by omega) h0
      exact Fin.ext (by omega)
    · exact False.elim (Sum.inl_ne_inr hab)
    · exact False.elim (Sum.inr_ne_inl hab)
    · have h0 : (base + a.1 / 2) % (2 * m + 4) = (base + b.1 / 2) % (2 * m + 4) := by
        simpa using congrArg Fin.val (cycleEdge_injective _ _ (Sum.inr.inj hab))
      have hdiv := hmod (a.1 / 2) (b.1 / 2) (by omega) (by omega) h0
      exact Fin.ext (by omega)⟩

theorem cycleConeEmb_apply (m r base : ℕ) (hr : r ≤ 2 * m + 4) (q : Fin (2 * r)) :
    cycleConeEmb m r base hr q =
      if q.1 % 2 = 0 then
        Sum.inl ⟨(base + q.1 / 2) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩
      else
        Sum.inr (cycleEdge (2 * m + 4) (by omega)
          ⟨(base + q.1 / 2) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩) := rfl

@[simp] theorem cycleConeEmb_even (m r base : ℕ) (hr : r ≤ 2 * m + 4) (j : ℕ)
    (hj : 2 * j < 2 * r) :
    cycleConeEmb m r base hr ⟨2 * j, hj⟩ =
      Sum.inl ⟨(base + j) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ := by
  rw [cycleConeEmb_apply]
  simp [Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2)]

@[simp] theorem cycleConeEmb_odd (m r base : ℕ) (hr : r ≤ 2 * m + 4) (j : ℕ)
    (hj : 2 * j + 1 < 2 * r) :
    cycleConeEmb m r base hr ⟨2 * j + 1, hj⟩ =
      Sum.inr (cycleEdge (2 * m + 4) (by omega)
        ⟨(base + j) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩) := by
  rw [cycleConeEmb_apply]
  have hm : (2 * j + 1) % 2 = 1 := by omega
  have hd : (2 * j + 1) / 2 = j := by omega
  simp [hm, hd]

/-- Closed-form output evaluation for `smallCycleCone` at wire `3`. -/
theorem circuitPerm_smallCycleCone_apply (z : Fin 6 → ZMod 2) :
    circuitPerm smallCycleCone z 3 =
      z 3 + (z 2 + z 3 + z 1) * (z 4 + z 5 + z 3) := by
  simp [smallCycleCone]

/-- Closed-form output evaluation for `largeCycleCone` at wire `5`. -/
theorem circuitPerm_largeCycleCone_apply (z : Fin 10 → ZMod 2) :
    circuitPerm largeCycleCone z 5 =
      z 5 + (z 4 + z 5 + z 3) * (z 6 + z 5 + z 7) := by
  simp [largeCycleCone, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  ring

/-- Closed-form output evaluation for `smallTolerantCone` at wire `5`. -/
theorem circuitPerm_smallTolerantCone_apply (z : Fin 10 → ZMod 2) :
    circuitPerm smallTolerantCone z 5 =
      z 5 + (z 4 + z 3 + z 5 + z 3 * z 5) * (z 6 + z 5 + z 7 + z 5 * z 7) := by
  simp [smallTolerantCone, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  ring

/-- Closed-form output evaluation for `largeTolerantCone` at wire `7`. -/
theorem circuitPerm_largeTolerantCone_apply (z : Fin 14 → ZMod 2) :
    circuitPerm largeTolerantCone z 7 =
      z 7 + (z 6 + z 5 + z 7 + z 5 * z 7) * (z 8 + z 7 + z 9 + z 7 * z 9) := by
  simp [largeTolerantCone, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  ring

private lemma cycleEvenSchedule_eval_edge (m : ℕ)
    (x : (Fin (2 * m + 4) ⊕ (SimpleGraph.cycleGraph (2 * m + 4)).edgeSet) → ZMod 2)
    (i : Fin (2 * m + 4)) :
    have : NeZero (2 * m + 4) := ⟨by omega⟩
    circuitPerm (cycleEvenSchedule m).toCircuit x
        (Sum.inr (cycleEdge (2 * m + 4) (by omega) i)) =
      x (Sum.inr (cycleEdge (2 * m + 4) (by omega) i)) +
        (x (Sum.inl i) + x (Sum.inr (cycleEdge (2 * m + 4) (by omega) (i - 1))) +
          x (Sum.inr (cycleEdge (2 * m + 4) (by omega) i))) *
        (x (Sum.inl (i + 1)) + x (Sum.inr (cycleEdge (2 * m + 4) (by omega) i)) +
          x (Sum.inr (cycleEdge (2 * m + 4) (by omega) (i + 1)))) := by
  have : NeZero (2 * m + 4) := ⟨by omega⟩
  rw [circuitPerm_cycleEvenSchedule,
    circuitPerm_graphCircuit_apply_inr_of_mk _ _ _ (cycleEdge_val (2 * m + 4) (by omega) i).symm,
    cycleDetect_eval_vertex (2 * m + 4) (by omega),
    cycleDetect_eval_vertex (2 * m + 4) (by omega)]
  simp only [add_sub_cancel_right]

private lemma extendedCycleEvenSchedule_eval_edge (m : ℕ)
    (x : (Fin (2 * m + 4) ⊕ (SimpleGraph.cycleGraph (2 * m + 4)).edgeSet) → ZMod 2)
    (i : Fin (2 * m + 4)) :
    have : NeZero (2 * m + 4) := ⟨by omega⟩
    circuitPerm (extendedCycleEvenSchedule m).toCircuit x
        (Sum.inr (cycleEdge (2 * m + 4) (by omega) i)) =
      x (Sum.inr (cycleEdge (2 * m + 4) (by omega) i)) +
        (x (Sum.inl i) +
          (x (Sum.inr (cycleEdge (2 * m + 4) (by omega) (i - 1))) +
            x (Sum.inr (cycleEdge (2 * m + 4) (by omega) i)) +
            x (Sum.inr (cycleEdge (2 * m + 4) (by omega) (i - 1))) *
              x (Sum.inr (cycleEdge (2 * m + 4) (by omega) i)))) *
        (x (Sum.inl (i + 1)) +
          (x (Sum.inr (cycleEdge (2 * m + 4) (by omega) i)) +
            x (Sum.inr (cycleEdge (2 * m + 4) (by omega) (i + 1))) +
            x (Sum.inr (cycleEdge (2 * m + 4) (by omega) i)) *
              x (Sum.inr (cycleEdge (2 * m + 4) (by omega) (i + 1))))) := by
  have : NeZero (2 * m + 4) := ⟨by omega⟩
  have h_ext : extendedCycleCircuit (2 * m + 4) =
      extendedGraphCircuit (SimpleGraph.cycleGraph (2 * m + 4)) := rfl
  rw [circuitPerm_extendedCycleEvenSchedule, h_ext, extendedGraphCircuit_def,
    circuitPerm_append, Equiv.Perm.mul_apply,
    circuitPerm_graphCorrectGates_apply_inr_of_mk _ _ _
      (cycleEdge_val (2 * m + 4) (by omega) i).symm,
    circuitPerm_append, Equiv.Perm.mul_apply,
    circuitPerm_graphDetectPrimeGates_apply_inr, circuitPerm_graphDetectGates_apply_inr,
    ← Equiv.Perm.mul_apply, ← circuitPerm_append,
    circuitPerm_detect_detectPrime_apply_inl_of_deg_two _ _ _
      (cycleEdge_ne_sub_one (2 * m + 4) (by omega) i)
      (incEdges_cycleGraph (2 * m + 4) (by omega) i),
    circuitPerm_detect_detectPrime_apply_inl_of_deg_two _ _ _
      (cycleEdge_ne_sub_one (2 * m + 4) (by omega) (i + 1))
      (incEdges_cycleGraph (2 * m + 4) (by omega) (i + 1))]
  simp only [add_sub_cancel_right]

/-- `smallCycleCone` computes the exact same output on `q[3]` as `(cycleEvenSchedule m).toCircuit`
on `cycleEdge (2 * m + 4) _ (base + 1)`. -/
theorem circuitPerm_smallCycleCone_eq_cycleEvenSchedule (m base : ℕ)
    (x : (Fin (2 * m + 4) ⊕ (SimpleGraph.cycleGraph (2 * m + 4)).edgeSet) → ZMod 2) :
    circuitPerm smallCycleCone (x ∘ cycleConeEmb m 3 base (by omega)) 3 =
      circuitPerm (cycleEvenSchedule m).toCircuit x
        (Sum.inr (cycleEdge (2 * m + 4) (by omega)
          ⟨(base + 1) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩)) := by
  have : NeZero (2 * m + 4) := ⟨by omega⟩
  have hv1 : (⟨(base + 1) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 4)) =
      ⟨base % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ + 1 := by
    simpa using fin_shift_succ (2 * m + 4) base 0 (by omega)
  have hv2 : (⟨(base + 2) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 4)) =
      ⟨(base + 1) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ + 1 := by
    simpa using fin_shift_succ (2 * m + 4) base 1 (by omega)
  have hm1 : (⟨(base + 1) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 4)) - 1 =
      ⟨base % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ := by
    rw [hv1, add_sub_cancel_right]
  rw [circuitPerm_smallCycleCone_apply, cycleEvenSchedule_eval_edge]
  simp only [Function.comp_apply, cycleConeEmb_apply]
  rw [hm1, ← hv2]
  simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  ring

/-- `largeCycleCone` computes the exact same output on `q[5]` as `(cycleEvenSchedule m).toCircuit`
on `cycleEdge (2 * m + 4) _ (base + 2)` whenever `1 ≤ m` (`2 * m + 4 ≥ 6`). -/
theorem circuitPerm_largeCycleCone_eq_cycleEvenSchedule (m base : ℕ) (hm : 1 ≤ m)
    (x : (Fin (2 * m + 4) ⊕ (SimpleGraph.cycleGraph (2 * m + 4)).edgeSet) → ZMod 2) :
    circuitPerm largeCycleCone (x ∘ cycleConeEmb m 5 base (by omega)) 5 =
      circuitPerm (cycleEvenSchedule m).toCircuit x
        (Sum.inr (cycleEdge (2 * m + 4) (by omega)
          ⟨(base + 2) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩)) := by
  have : NeZero (2 * m + 4) := ⟨by omega⟩
  have hv2 : (⟨(base + 2) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 4)) =
      ⟨(base + 1) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ + 1 := by
    simpa using fin_shift_succ (2 * m + 4) base 1 (by omega)
  have hv3 : (⟨(base + 3) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 4)) =
      ⟨(base + 2) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ + 1 := by
    simpa using fin_shift_succ (2 * m + 4) base 2 (by omega)
  have hm2 : (⟨(base + 2) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 4)) - 1 =
      ⟨(base + 1) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ := by
    rw [hv2, add_sub_cancel_right]
  rw [circuitPerm_largeCycleCone_apply, cycleEvenSchedule_eval_edge]
  simp only [Function.comp_apply, cycleConeEmb_apply]
  rw [hm2, ← hv3]
  simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  ring

/-- `smallTolerantCone` computes the exact same output on `q[5]` as
`(extendedCycleEvenSchedule m).toCircuit` on `cycleEdge (2 * m + 4) _ (base + 2)` whenever
`1 ≤ m` (`2 * m + 4 ≥ 6`). -/
theorem circuitPerm_smallTolerantCone_eq_extendedCycleEvenSchedule (m base : ℕ) (hm : 1 ≤ m)
    (x : (Fin (2 * m + 4) ⊕ (SimpleGraph.cycleGraph (2 * m + 4)).edgeSet) → ZMod 2) :
    circuitPerm smallTolerantCone (x ∘ cycleConeEmb m 5 base (by omega)) 5 =
      circuitPerm (extendedCycleEvenSchedule m).toCircuit x
        (Sum.inr (cycleEdge (2 * m + 4) (by omega)
          ⟨(base + 2) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩)) := by
  have : NeZero (2 * m + 4) := ⟨by omega⟩
  have hv2 : (⟨(base + 2) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 4)) =
      ⟨(base + 1) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ + 1 := by
    simpa using fin_shift_succ (2 * m + 4) base 1 (by omega)
  have hv3 : (⟨(base + 3) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 4)) =
      ⟨(base + 2) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ + 1 := by
    simpa using fin_shift_succ (2 * m + 4) base 2 (by omega)
  have hm2 : (⟨(base + 2) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 4)) - 1 =
      ⟨(base + 1) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ := by
    rw [hv2, add_sub_cancel_right]
  rw [circuitPerm_smallTolerantCone_apply, extendedCycleEvenSchedule_eval_edge]
  simp only [Function.comp_apply, cycleConeEmb_apply]
  rw [hm2, ← hv3]
  simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  ring

/-- `largeTolerantCone` computes the exact same output on `q[7]` as
`(extendedCycleEvenSchedule m).toCircuit` on `cycleEdge (2 * m + 4) _ (base + 3)` whenever
`2 ≤ m` (`2 * m + 4 ≥ 8`, covering all `k ≥ 10`). -/
theorem circuitPerm_largeTolerantCone_eq_extendedCycleEvenSchedule (m base : ℕ) (hm : 2 ≤ m)
    (x : (Fin (2 * m + 4) ⊕ (SimpleGraph.cycleGraph (2 * m + 4)).edgeSet) → ZMod 2) :
    circuitPerm largeTolerantCone (x ∘ cycleConeEmb m 7 base (by omega)) 7 =
      circuitPerm (extendedCycleEvenSchedule m).toCircuit x
        (Sum.inr (cycleEdge (2 * m + 4) (by omega)
          ⟨(base + 3) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩)) := by
  have : NeZero (2 * m + 4) := ⟨by omega⟩
  have hv3 : (⟨(base + 3) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 4)) =
      ⟨(base + 2) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ + 1 := by
    simpa using fin_shift_succ (2 * m + 4) base 2 (by omega)
  have hv4 : (⟨(base + 4) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 4)) =
      ⟨(base + 3) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ + 1 := by
    simpa using fin_shift_succ (2 * m + 4) base 3 (by omega)
  have hm3 : (⟨(base + 3) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 4)) - 1 =
      ⟨(base + 2) % (2 * m + 4), Nat.mod_lt _ (by omega)⟩ := by
    rw [hv3, add_sub_cancel_right]
  rw [circuitPerm_largeTolerantCone_apply, extendedCycleEvenSchedule_eval_edge]
  simp only [Function.comp_apply, cycleConeEmb_apply]
  rw [hm3, ← hv4]
  simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  ring

end CycleEquivalences

end Papers.arxiv_2209_05391
