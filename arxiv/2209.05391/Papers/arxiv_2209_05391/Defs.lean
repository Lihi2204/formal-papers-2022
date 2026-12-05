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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.InformationTheory.Hamming

/-!
# Core Definitions for Post-Selection-Free Qubit Purification Circuits

This module defines CNOT and Toffoli quantum logic gates (and multi-controlled Toffoli gates)
acting as computational-basis permutations on $\mathbb{F}_2^\iota$, circuits and their induced
permutations, generated subgroups on nonzero basis states, $(n, k, e)$ purification circuits,
combinatorial fault-tolerance, circuit relabelings, and parallel round schedules.

## Main declarations

- `Papers.«arxiv-2209.05391».Gate`, `Papers.«arxiv-2209.05391».MCTGate`: CNOT, Toffoli, and
  multi-controlled Toffoli gates on qubit index type `ι`.
- `Papers.«arxiv-2209.05391».gatePerm`, `Papers.«arxiv-2209.05391».circuitPerm`,
  `Papers.«arxiv-2209.05391».mctPerm`: reversible permutations on `ι → ZMod 2`.
- `Papers.«arxiv-2209.05391».cnotGroup`, `Papers.«arxiv-2209.05391».toffoliGroup`,
  `Papers.«arxiv-2209.05391».cnotToffoliGroup`: permutation subgroups on
  `{x : ι → ZMod 2 // x ≠ 0}`.
- `Papers.«arxiv-2209.05391».IsPurificationPerm`,
  `Papers.«arxiv-2209.05391».IsNKEPurification`,
  `Papers.«arxiv-2209.05391».IsCombinatoriallyFaultTolerantUpTo`,
  `Papers.«arxiv-2209.05391».IsCombinatoriallyFaultTolerant`: purification and combinatorial
  fault-tolerance predicates.
- `Papers.«arxiv-2209.05391».mapGate`, `Papers.«arxiv-2209.05391».mapCircuit`,
  `Papers.«arxiv-2209.05391».NoisyOp`, `Papers.«arxiv-2209.05391».ParallelSchedule`:
  relabeling and round scheduling primitives.

## Source correspondence

- `purification.tex` (`arXiv:2209.05391`):
  - Section 2 (`sec:purification`, lines 203–209): $(n, k, e)$ purification circuit definition.
  - Section 2.1 (`sec:error-model`, lines 217–231) and Section 4 (`sec:performance`,
    lines 698–709): `NoisyOp` and scheduled circuits.
  - Section 3.3 (`lines 576, 658–660`): combinatorial fault-tolerance up to $b$ errors and
    full combinatorial fault-tolerance.
  - Appendix A (`app:existence`, lines 880–907): `cnotGroup`, `toffoliGroup`, `cnotToffoliGroup`.
  - Appendix B (`app:explicit`, lines 955–963): multi-controlled Toffoli gates `MCTGate`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2209_05391

/-! ### Gates and reversible permutations on computational basis states -/

/-- A reversible classical CNOT or Toffoli gate acting on qubits indexed by `ι`. -/
inductive Gate (ι : Type*) : Type _ where
  /-- Controlled-NOT gate flipping `target` when `ctrl` is `1`. -/
  | cnot (ctrl target : ι) (hne : ctrl ≠ target) : Gate ι
  /-- Toffoli (CCNOT) gate flipping `target` when both `ctrl₁` and `ctrl₂` are `1`. -/
  | toffoli (ctrl₁ ctrl₂ target : ι)
      (h₁₂ : ctrl₁ ≠ ctrl₂) (h₁ : ctrl₁ ≠ target) (h₂ : ctrl₂ ≠ target) : Gate ι
  deriving DecidableEq

/-- A multi-controlled Toffoli gate flipping `target` when every qubit in `controls` is `1`. -/
@[ext]
structure MCTGate (ι : Type*) where
  /-- Control qubits. -/
  controls : Finset ι
  /-- Target qubit. -/
  target : ι
  /-- Target qubit is distinct from all controls. -/
  not_mem : target ∉ controls
  deriving DecidableEq

/-- The set of qubits touched by a CNOT or Toffoli gate. -/
@[expose] def Gate.support {ι : Type*} [DecidableEq ι] : Gate ι → Finset ι
  | .cnot c t _ => {c, t}
  | .toffoli c₁ c₂ t _ _ _ => {c₁, c₂, t}

/-- Unfolding identity for `Gate.support` on a CNOT gate. -/
@[simp]
theorem Gate.support_cnot {ι : Type*} [DecidableEq ι] (c t : ι) (h : c ≠ t) :
    (Gate.cnot c t h).support = {c, t} := rfl

/-- Unfolding identity for `Gate.support` on a Toffoli gate. -/
@[simp]
theorem Gate.support_toffoli {ι : Type*} [DecidableEq ι] (c₁ c₂ t : ι)
    (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) :
    (Gate.toffoli c₁ c₂ t h₁₂ h₁ h₂).support = {c₁, c₂, t} := rfl

/-- The target qubit of a gate. -/
@[expose] def Gate.target {ι : Type*} : Gate ι → ι
  | .cnot _ t _ => t
  | .toffoli _ _ t _ _ _ => t

@[simp]
theorem Gate.target_cnot {ι : Type*} (c t : ι) (h : c ≠ t) :
    (Gate.cnot c t h).target = t := rfl

@[simp]
theorem Gate.target_toffoli {ι : Type*} (c₁ c₂ t : ι)
    (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) :
    (Gate.toffoli c₁ c₂ t h₁₂ h₁ h₂).target = t := rfl

/-- Predicate distinguishing CNOT gates from Toffoli gates. -/
@[expose] def Gate.isCNOT {ι : Type*} : Gate ι → Bool
  | .cnot _ _ _ => true
  | .toffoli _ _ _ _ _ _ => false

@[simp]
theorem Gate.isCNOT_cnot {ι : Type*} (c t : ι) (h : c ≠ t) :
    (Gate.cnot c t h).isCNOT = true := rfl

@[simp]
theorem Gate.isCNOT_toffoli {ι : Type*} (c₁ c₂ t : ι)
    (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) :
    (Gate.toffoli c₁ c₂ t h₁₂ h₁ h₂).isCNOT = false := rfl

/-- Predicate distinguishing Toffoli gates from CNOT gates. -/
@[expose] def Gate.isToffoli {ι : Type*} : Gate ι → Bool
  | .cnot _ _ _ => false
  | .toffoli _ _ _ _ _ _ => true

@[simp]
theorem Gate.isToffoli_cnot {ι : Type*} (c t : ι) (h : c ≠ t) :
    (Gate.cnot c t h).isToffoli = false := rfl

@[simp]
theorem Gate.isToffoli_toffoli {ι : Type*} (c₁ c₂ t : ι)
    (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) :
    (Gate.toffoli c₁ c₂ t h₁₂ h₁ h₂).isToffoli = true := rfl

private lemma zmod2_add_self_cancel (a b : ZMod 2) : a + b + b = a := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma gateFun_involutive {ι : Type*} [DecidableEq ι] (g : Gate ι) :
    Function.Involutive (fun x : ι → ZMod 2 ↦ match g with
      | .cnot c t _ => Function.update x t (x t + x c)
      | .toffoli c₁ c₂ t _ _ _ => Function.update x t (x t + x c₁ * x c₂)) := by
  intro x
  cases g with
  | cnot c t h =>
    ext i
    by_cases hi : i = t
    · subst hi
      simp [Function.update_of_ne h, zmod2_add_self_cancel]
    · simp [Function.update_of_ne hi]
  | toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
    ext i
    by_cases hi : i = t
    · subst hi
      simp [Function.update_of_ne h₁, Function.update_of_ne h₂, zmod2_add_self_cancel]
    · simp [Function.update_of_ne hi]

/-- The permutation of `ι → ZMod 2` induced by a CNOT or Toffoli gate. -/
@[expose] def gatePerm {ι : Type*} [DecidableEq ι] (g : Gate ι) : Equiv.Perm (ι → ZMod 2) where
  toFun x := match g with
    | .cnot c t _ => Function.update x t (x t + x c)
    | .toffoli c₁ c₂ t _ _ _ => Function.update x t (x t + x c₁ * x c₂)
  invFun x := match g with
    | .cnot c t _ => Function.update x t (x t + x c)
    | .toffoli c₁ c₂ t _ _ _ => Function.update x t (x t + x c₁ * x c₂)
  left_inv x := by
    cases g with
    | cnot c t h =>
      ext i
      by_cases hi : i = t
      · subst hi
        simp only [Function.update_self, Function.update_of_ne h]
        have hz : ∀ a b : ZMod 2, a + b + b = a := fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl
        exact hz _ _
      · simp [Function.update_of_ne hi]
    | toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
      ext i
      by_cases hi : i = t
      · subst hi
        simp only [Function.update_self, Function.update_of_ne h₁, Function.update_of_ne h₂]
        have hz : ∀ a b : ZMod 2, a + b + b = a := fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl
        exact hz _ _
      · simp [Function.update_of_ne hi]
  right_inv x := by
    cases g with
    | cnot c t h =>
      ext i
      by_cases hi : i = t
      · subst hi
        simp only [Function.update_self, Function.update_of_ne h]
        have hz : ∀ a b : ZMod 2, a + b + b = a := fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl
        exact hz _ _
      · simp [Function.update_of_ne hi]
    | toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
      ext i
      by_cases hi : i = t
      · subst hi
        simp only [Function.update_self, Function.update_of_ne h₁, Function.update_of_ne h₂]
        have hz : ∀ a b : ZMod 2, a + b + b = a := fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl
        exact hz _ _
      · simp [Function.update_of_ne hi]

/-- Characterization of `gatePerm` on a CNOT gate. -/
@[simp]
theorem gatePerm_cnot_apply {ι : Type*} [DecidableEq ι] (c t : ι) (h : c ≠ t)
    (x : ι → ZMod 2) :
    gatePerm (Gate.cnot c t h) x = Function.update x t (x t + x c) := rfl

/-- Characterization of `gatePerm` on a Toffoli gate. -/
@[simp]
theorem gatePerm_toffoli_apply {ι : Type*} [DecidableEq ι] (c₁ c₂ t : ι)
    (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (x : ι → ZMod 2) :
    gatePerm (Gate.toffoli c₁ c₂ t h₁₂ h₁ h₂) x =
      Function.update x t (x t + x c₁ * x c₂) := rfl

/-- A gate preserves every coordinate distinct from its target. -/
@[simp]
theorem gatePerm_apply_of_ne_target {ι : Type*} [DecidableEq ι] (g : Gate ι)
    (x : ι → ZMod 2) {i : ι} (hi : i ≠ g.target) :
    gatePerm g x i = x i := by
  cases g with
  | cnot c t h =>
    rw [gatePerm_cnot_apply]
    exact Function.update_of_ne hi _ _
  | toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
    rw [gatePerm_toffoli_apply]
    exact Function.update_of_ne hi _ _

/-- Coordinate evaluation of a CNOT gate at its target. -/
@[simp]
theorem gatePerm_cnot_apply_target {ι : Type*} [DecidableEq ι] (c t : ι) (h : c ≠ t)
    (x : ι → ZMod 2) :
    gatePerm (Gate.cnot c t h) x t = x t + x c := by
  simp

/-- Coordinate evaluation of a Toffoli gate at its target. -/
@[simp]
theorem gatePerm_toffoli_apply_target {ι : Type*} [DecidableEq ι] (c₁ c₂ t : ι)
    (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (x : ι → ZMod 2) :
    gatePerm (Gate.toffoli c₁ c₂ t h₁₂ h₁ h₂) x t = x t + x c₁ * x c₂ := by
  simp

/-- A gate preserves every coordinate outside its support. -/
theorem gatePerm_apply_of_notMem_support {ι : Type*} [DecidableEq ι] (g : Gate ι)
    (x : ι → ZMod 2) {i : ι} (hi : i ∉ g.support) :
    gatePerm g x i = x i := by
  apply gatePerm_apply_of_ne_target
  intro heq
  apply hi
  cases g with
  | cnot c t h => simp [Gate.target] at heq; simp [heq]
  | toffoli c₁ c₂ t h₁₂ h₁ h₂ => simp [Gate.target] at heq; simp [heq]

/-- Every CNOT or Toffoli gate is self-inverse (`σ * σ = 1`). -/
@[simp]
theorem gatePerm_mul_self {ι : Type*} [DecidableEq ι] (g : Gate ι) :
    gatePerm g * gatePerm g = 1 := by
  ext x i
  exact congrFun ((gatePerm g).left_inv x) i

/-- Every CNOT or Toffoli gate equals its own inverse. -/
@[simp]
theorem gatePerm_inv {ι : Type*} [DecidableEq ι] (g : Gate ι) :
    (gatePerm g)⁻¹ = gatePerm g :=
  inv_eq_of_mul_eq_one_left (gatePerm_mul_self g)

/-- Every CNOT or Toffoli gate fixes the all-zero state. -/
@[simp]
theorem gatePerm_zero {ι : Type*} [DecidableEq ι] (g : Gate ι) :
    gatePerm g 0 = 0 := by
  ext i
  cases g with
  | cnot c t h =>
    by_cases hi : i = t <;> simp [hi]
  | toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
    by_cases hi : i = t <;> simp [hi]

/-- Two gates commute if neither gate's target lies in the other's support (except possibly
equality of targets when controls don't depend on the other's target). -/
theorem gatePerm_commute_of_targets_disjoint {ι : Type*} [DecidableEq ι] {g₁ g₂ : Gate ι}
    (h₁ : g₁.target ∉ g₂.support ∨ g₁.target = g₂.target)
    (h₂ : g₂.target ∉ g₁.support ∨ g₂.target = g₁.target) :
    Commute (gatePerm g₁) (gatePerm g₂) := by
  ext x i
  simp only [Equiv.Perm.mul_apply]
  cases g₁ <;> cases g₂ <;> simp only [Gate.target, Gate.support, Finset.mem_insert,
    Finset.mem_singleton, not_or] at h₁ h₂ ⊢
  · rename_i c₁ t₁ hc₁ c₂ t₂ hc₂
    by_cases hit₁ : i = t₁ <;> by_cases hit₂ : i = t₂
    · subst hit₁ hit₂
      simp only [gatePerm_cnot_apply, Function.update_self, Function.update_of_ne hc₁,
        Function.update_of_ne hc₂, add_assoc]
      rw [add_comm (x c₂)]
    · subst hit₁
      have hne : c₁ ≠ t₂ := by
        rcases h₂ with ⟨h2, _⟩ | h
        · exact Ne.symm h2
        · exact absurd (Eq.symm h) hit₂
      simp [Function.update_of_ne hne, Function.update_of_ne hit₂]
    · subst hit₂
      have hne : c₂ ≠ t₁ := by
        rcases h₁ with ⟨h1, _⟩ | h
        · exact Ne.symm h1
        · exact absurd (Eq.symm h) hit₁
      simp [Function.update_of_ne hne, Function.update_of_ne hit₁]
    · simp [Function.update_of_ne hit₁, Function.update_of_ne hit₂]
  · rename_i c₁ t₁ hc₁ a₂ b₂ t₂ ha₂b₂ ha₂ hb₂
    by_cases hit₁ : i = t₁ <;> by_cases hit₂ : i = t₂
    · subst hit₁ hit₂
      simp only [gatePerm_cnot_apply, gatePerm_toffoli_apply, Function.update_self,
        Function.update_of_ne ha₂, Function.update_of_ne hb₂, Function.update_of_ne hc₁,
        add_assoc]
      rw [add_comm (x a₂ * x b₂)]
    · subst hit₁
      have hc1 : c₁ ≠ t₂ := by
        rcases h₂ with ⟨h, _⟩ | h
        · exact Ne.symm h
        · exact absurd (Eq.symm h) hit₂
      simp [Function.update_of_ne hc1, Function.update_of_ne hit₂]
    · subst hit₂
      have ha : a₂ ≠ t₁ := by
        rcases h₁ with ⟨h, _⟩ | h
        · exact Ne.symm h
        · exact absurd (Eq.symm h) hit₁
      have hb : b₂ ≠ t₁ := by
        rcases h₁ with ⟨_, h, _⟩ | h
        · exact Ne.symm h
        · exact absurd (Eq.symm h) hit₁
      simp [Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hit₁]
    · simp [Function.update_of_ne hit₁, Function.update_of_ne hit₂]
  · rename_i a₁ b₁ t₁ ha₁b₁ ha₁ hb₁ c₂ t₂ hc₂
    by_cases hit₁ : i = t₁ <;> by_cases hit₂ : i = t₂
    · subst hit₁ hit₂
      simp only [gatePerm_toffoli_apply, gatePerm_cnot_apply, Function.update_self,
        Function.update_of_ne ha₁, Function.update_of_ne hb₁, Function.update_of_ne hc₂,
        add_assoc]
      rw [add_comm (x c₂)]
    · subst hit₁
      have ha : a₁ ≠ t₂ := by
        rcases h₂ with ⟨h, _⟩ | h
        · exact Ne.symm h
        · exact absurd (Eq.symm h) hit₂
      have hb : b₁ ≠ t₂ := by
        rcases h₂ with ⟨_, h, _⟩ | h
        · exact Ne.symm h
        · exact absurd (Eq.symm h) hit₂
      simp [Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hit₂]
    · subst hit₂
      have hc2 : c₂ ≠ t₁ := by
        rcases h₁ with ⟨h, _⟩ | h
        · exact Ne.symm h
        · exact absurd (Eq.symm h) hit₁
      simp [Function.update_of_ne hc2, Function.update_of_ne hit₁]
    · simp [Function.update_of_ne hit₁, Function.update_of_ne hit₂]
  · rename_i a₁ b₁ t₁ ha₁b₁ ha₁ hb₁ a₂ b₂ t₂ ha₂b₂ ha₂ hb₂
    by_cases hit₁ : i = t₁ <;> by_cases hit₂ : i = t₂
    · subst hit₁ hit₂
      simp only [gatePerm_toffoli_apply, Function.update_self,
        Function.update_of_ne ha₁, Function.update_of_ne hb₁,
        Function.update_of_ne ha₂, Function.update_of_ne hb₂, add_assoc]
      rw [add_comm (x a₂ * x b₂)]
    · subst hit₁
      have ha : a₁ ≠ t₂ := by
        rcases h₂ with ⟨h, _⟩ | h
        · exact Ne.symm h
        · exact absurd (Eq.symm h) hit₂
      have hb : b₁ ≠ t₂ := by
        rcases h₂ with ⟨_, h, _⟩ | h
        · exact Ne.symm h
        · exact absurd (Eq.symm h) hit₂
      simp [Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hit₂]
    · subst hit₂
      have ha : a₂ ≠ t₁ := by
        rcases h₁ with ⟨h, _⟩ | h
        · exact Ne.symm h
        · exact absurd (Eq.symm h) hit₁
      have hb : b₂ ≠ t₁ := by
        rcases h₁ with ⟨_, h, _⟩ | h
        · exact Ne.symm h
        · exact absurd (Eq.symm h) hit₁
      simp [Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hit₁]
    · simp [Function.update_of_ne hit₁, Function.update_of_ne hit₂]

/-- Two gates with disjoint supports commute. -/
theorem gatePerm_commute_of_disjoint {ι : Type*} [DecidableEq ι] {g₁ g₂ : Gate ι}
    (hd : Disjoint g₁.support g₂.support) :
    Commute (gatePerm g₁) (gatePerm g₂) := by
  have ht₁ : g₁.target ∈ g₁.support := by
    cases g₁ <;> simp [Gate.target, Gate.support]
  have ht₂ : g₂.target ∈ g₂.support := by
    cases g₂ <;> simp [Gate.target, Gate.support]
  exact gatePerm_commute_of_targets_disjoint
    (Or.inl (Finset.disjoint_left.mp hd ht₁))
    (Or.inl (Finset.disjoint_right.mp hd ht₂))

/-- The permutation of `ι → ZMod 2` induced by a multi-controlled Toffoli gate. -/
@[expose] def mctPerm {ι : Type*} [DecidableEq ι] (g : MCTGate ι) :
    Equiv.Perm (ι → ZMod 2) where
  toFun x :=
    if ∀ c ∈ g.controls, x c = 1 then Function.update x g.target (x g.target + 1) else x
  invFun x :=
    if ∀ c ∈ g.controls, x c = 1 then Function.update x g.target (x g.target + 1) else x
  left_inv x := by
    dsimp only
    by_cases h₁ : ∀ c ∈ g.controls, x c = 1
    · have hy : (if ∀ c ∈ g.controls, x c = 1 then
          Function.update x g.target (x g.target + 1) else x) =
          Function.update x g.target (x g.target + 1) :=
        ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h₁)
      have h₂ : ∀ c ∈ g.controls, Function.update x g.target (x g.target + 1) c = 1 := by
        intro c hc
        have hne : c ≠ g.target := fun heq ↦ g.not_mem (heq ▸ hc)
        rw [Function.update_of_ne hne]
        exact h₁ c hc
      rw [hy]
      have hy₂ : (if ∀ c ∈ g.controls, Function.update x g.target (x g.target + 1) c = 1 then
          Function.update (Function.update x g.target (x g.target + 1)) g.target
            (Function.update x g.target (x g.target + 1) g.target + 1)
          else Function.update x g.target (x g.target + 1)) =
          Function.update (Function.update x g.target (x g.target + 1)) g.target
            (Function.update x g.target (x g.target + 1) g.target + 1) :=
        ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h₂)
      rw [hy₂]
      ext i
      by_cases hi : i = g.target
      · subst hi
        simp only [Function.update_self]
        have hz : ∀ a : ZMod 2, a + 1 + 1 = a := fun a ↦ by fin_cases a <;> rfl
        exact hz _
      · simp [Function.update_of_ne hi]
    · have hy : (if ∀ c ∈ g.controls, x c = 1 then
          Function.update x g.target (x g.target + 1) else x) = x :=
        ite_eq_right_iff.mpr fun h ↦ False.elim (h₁ h)
      rw [hy, hy]
  right_inv x := by
    dsimp only
    by_cases h₁ : ∀ c ∈ g.controls, x c = 1
    · have hy : (if ∀ c ∈ g.controls, x c = 1 then
          Function.update x g.target (x g.target + 1) else x) =
          Function.update x g.target (x g.target + 1) :=
        ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h₁)
      have h₂ : ∀ c ∈ g.controls, Function.update x g.target (x g.target + 1) c = 1 := by
        intro c hc
        have hne : c ≠ g.target := fun heq ↦ g.not_mem (heq ▸ hc)
        rw [Function.update_of_ne hne]
        exact h₁ c hc
      rw [hy]
      have hy₂ : (if ∀ c ∈ g.controls, Function.update x g.target (x g.target + 1) c = 1 then
          Function.update (Function.update x g.target (x g.target + 1)) g.target
            (Function.update x g.target (x g.target + 1) g.target + 1)
          else Function.update x g.target (x g.target + 1)) =
          Function.update (Function.update x g.target (x g.target + 1)) g.target
            (Function.update x g.target (x g.target + 1) g.target + 1) :=
        ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h₂)
      rw [hy₂]
      ext i
      by_cases hi : i = g.target
      · subst hi
        simp only [Function.update_self]
        have hz : ∀ a : ZMod 2, a + 1 + 1 = a := fun a ↦ by fin_cases a <;> rfl
        exact hz _
      · simp [Function.update_of_ne hi]
    · have hy : (if ∀ c ∈ g.controls, x c = 1 then
          Function.update x g.target (x g.target + 1) else x) = x :=
        ite_eq_right_iff.mpr fun h ↦ False.elim (h₁ h)
      rw [hy, hy]

/-- Unfolding characterization of `mctPerm`. -/
@[simp]
theorem mctPerm_apply {ι : Type*} [DecidableEq ι] (g : MCTGate ι) (x : ι → ZMod 2) :
    mctPerm g x =
      if ∀ c ∈ g.controls, x c = 1 then Function.update x g.target (x g.target + 1) else x :=
  rfl

/-- Every multi-controlled Toffoli gate is self-inverse. -/
@[simp]
theorem mctPerm_mul_self {ι : Type*} [DecidableEq ι] (g : MCTGate ι) :
    mctPerm g * mctPerm g = 1 := by
  ext x i
  exact congrFun ((mctPerm g).left_inv x) i

/-- Every multi-controlled Toffoli gate with at least one control fixes `0`. -/
theorem mctPerm_zero {ι : Type*} [DecidableEq ι] (g : MCTGate ι)
    (hne : g.controls.Nonempty) : mctPerm g 0 = 0 := by
  obtain ⟨c, hc⟩ := hne
  have hnot : ¬ ∀ d ∈ g.controls, (0 : ι → ZMod 2) d = 1 := by
    intro h
    have h1 : (0 : ZMod 2) = 1 := h c hc
    exact absurd h1 (by decide)
  rw [mctPerm_apply, ite_eq_right_iff]
  intro h
  exact absurd h hnot

/-! ### Circuits and gate-list permutations -/

/-- Permutation of `ι → ZMod 2` realized by executing `circ` from head to tail. -/
@[expose] def circuitPerm {ι : Type*} [DecidableEq ι] (circ : List (Gate ι)) :
    Equiv.Perm (ι → ZMod 2) :=
  (circ.map gatePerm).reverse.prod

@[simp]
theorem circuitPerm_nil {ι : Type*} [DecidableEq ι] :
    circuitPerm ([] : List (Gate ι)) = 1 := rfl

@[simp]
theorem circuitPerm_cons {ι : Type*} [DecidableEq ι] (g : Gate ι) (gs : List (Gate ι)) :
    circuitPerm (g :: gs) = circuitPerm gs * gatePerm g := by
  simp [circuitPerm, List.map_cons, List.reverse_cons, List.prod_append]

theorem circuitPerm_singleton {ι : Type*} [DecidableEq ι] (g : Gate ι) :
    circuitPerm [g] = gatePerm g := by
  simp

theorem circuitPerm_cons_apply {ι : Type*} [DecidableEq ι] (g : Gate ι) (gs : List (Gate ι))
    (x : ι → ZMod 2) :
    circuitPerm (g :: gs) x = circuitPerm gs (gatePerm g x) := by
  simp

@[simp]
theorem circuitPerm_append {ι : Type*} [DecidableEq ι] (gs₁ gs₂ : List (Gate ι)) :
    circuitPerm (gs₁ ++ gs₂) = circuitPerm gs₂ * circuitPerm gs₁ := by
  simp [circuitPerm, List.map_append, List.reverse_append, List.prod_append]

/-- Every CNOT/Toffoli circuit fixes the all-zero basis state. -/
@[simp]
theorem circuitPerm_zero {ι : Type*} [DecidableEq ι] (circ : List (Gate ι)) :
    circuitPerm circ 0 = 0 := by
  induction circ with
  | nil => rfl
  | cons g gs ih => simp [ih]

/-- Reversing a CNOT/Toffoli circuit inverts its permutation (each gate is self-inverse). -/
@[simp]
theorem circuitPerm_reverse_mul {ι : Type*} [DecidableEq ι] (circ : List (Gate ι)) :
    circuitPerm circ.reverse * circuitPerm circ = 1 := by
  induction circ with
  | nil => simp
  | cons g gs ih =>
    simp only [List.reverse_cons, circuitPerm_append, circuitPerm_cons]
    calc
      gatePerm g * circuitPerm gs.reverse * (circuitPerm gs * gatePerm g)
        = gatePerm g * (circuitPerm gs.reverse * circuitPerm gs) * gatePerm g := by
          simp only [mul_assoc]
      _ = gatePerm g * 1 * gatePerm g := by rw [ih]
      _ = 1 := by simp

/-! ### Gate-generated subgroups on nonzero states -/

/-- The subgroup of permutations of `ι → ZMod 2` fixing `0`. -/
def fixZeroSubgroup (ι : Type*) : Subgroup (Equiv.Perm (ι → ZMod 2)) where
  carrier := {σ | σ 0 = 0}
  mul_mem' {σ₁ σ₂} h₁ h₂ := by
    change (σ₁ * σ₂) 0 = 0
    have h₁' : σ₁ 0 = 0 := h₁
    have h₂' : σ₂ 0 = 0 := h₂
    simp [h₁', h₂']
  one_mem' := rfl
  inv_mem' {σ} h := by
    change σ⁻¹ 0 = 0
    have h' : σ 0 = 0 := h
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    exact h'.symm

/-- Equivalence between permutations of `ι → ZMod 2` fixing `0` and permutations of the
nonzero vectors `{x : ι → ZMod 2 // x ≠ 0}`. -/
noncomputable def fixZeroPermEquiv (ι : Type*) :
    fixZeroSubgroup ι ≃* Equiv.Perm {x : ι → ZMod 2 // x ≠ 0} where
  toFun σ :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨σ.1 x, fun h ↦ hx (σ.1.injective (h.trans σ.2.symm))⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨σ.1.symm y, fun h ↦ hy (by
        have h' := congrArg σ.1 h
        rw [Equiv.apply_symm_apply, σ.2] at h'
        exact h')⟩
      left_inv := fun ⟨x, _⟩ ↦ by ext; simp
      right_inv := fun ⟨y, _⟩ ↦ by ext; simp }
  invFun τ := by
    classical
    let e : Equiv.Perm (ι → ZMod 2) :=
      { toFun := fun x ↦ if hx : x = 0 then 0 else (τ ⟨x, hx⟩).1
        invFun := fun y ↦ if hy : y = 0 then 0 else (τ.symm ⟨y, hy⟩).1
        left_inv := fun x ↦ by
          by_cases hx : x = 0
          · simp [hx]
          · have hne : (τ ⟨x, hx⟩).1 ≠ 0 := (τ ⟨x, hx⟩).2
            simp [hx, hne]
        right_inv := fun y ↦ by
          by_cases hy : y = 0
          · simp [hy]
          · have hne : (τ.symm ⟨y, hy⟩).1 ≠ 0 := (τ.symm ⟨y, hy⟩).2
            simp [hy, hne] }
    have he : e 0 = 0 := by
      dsimp [e]
      simp
    exact ⟨e, he⟩
  left_inv σ := by
    ext x
    by_cases hx : x = 0
    · subst hx
      simp only [Equiv.coe_fn_mk, ↓reduceDIte]
      exact (congrFun σ.2 _).symm
    · simp [hx]
  right_inv τ := by
    ext ⟨x, hx⟩
    simp [hx]
  map_mul' σ₁ σ₂ := by
    ext ⟨x, hx⟩
    simp

@[simp]
theorem fixZeroPermEquiv_apply_coe {ι : Type*}
    (σ : fixZeroSubgroup ι) (x : {x : ι → ZMod 2 // x ≠ 0}) :
    (fixZeroPermEquiv ι σ x).1 = σ.1 x.1 := by
  rfl

/-- Restriction of a single CNOT or Toffoli gate to `{x : ι → ZMod 2 // x ≠ 0}`. -/
noncomputable def gateNonzeroPerm {ι : Type*} [DecidableEq ι] (g : Gate ι) :
    Equiv.Perm {x : ι → ZMod 2 // x ≠ 0} :=
  fixZeroPermEquiv ι ⟨gatePerm g, gatePerm_zero g⟩

@[simp]
theorem gateNonzeroPerm_apply_coe {ι : Type*} [DecidableEq ι] (g : Gate ι)
    (x : {x : ι → ZMod 2 // x ≠ 0}) :
    (gateNonzeroPerm g x).1 = gatePerm g x.1 := by
  rfl

/-- Restriction of a circuit permutation to `{x : ι → ZMod 2 // x ≠ 0}`. -/
noncomputable def circuitNonzeroPerm {ι : Type*} [DecidableEq ι] (circ : List (Gate ι)) :
    Equiv.Perm {x : ι → ZMod 2 // x ≠ 0} :=
  fixZeroPermEquiv ι ⟨circuitPerm circ, circuitPerm_zero circ⟩

@[simp]
theorem circuitNonzeroPerm_apply_coe {ι : Type*} [DecidableEq ι] (circ : List (Gate ι))
    (x : {x : ι → ZMod 2 // x ≠ 0}) :
    (circuitNonzeroPerm circ x).1 = circuitPerm circ x.1 := by
  rfl

@[simp]
theorem circuitNonzeroPerm_nil {ι : Type*} [DecidableEq ι] :
    circuitNonzeroPerm ([] : List (Gate ι)) = 1 := by
  ext ⟨x, _⟩
  simp

@[simp]
theorem circuitNonzeroPerm_cons {ι : Type*} [DecidableEq ι] (g : Gate ι) (gs : List (Gate ι)) :
    circuitNonzeroPerm (g :: gs) = circuitNonzeroPerm gs * gateNonzeroPerm g := by
  ext ⟨x, _⟩
  simp

/-- The subgroup of permutations of nonzero basis states generated by CNOT gates (`C_n`). -/
def cnotGroup (ι : Type*) [DecidableEq ι] : Subgroup (Equiv.Perm {x : ι → ZMod 2 // x ≠ 0}) :=
  Subgroup.closure {π | ∃ (c t : ι) (h : c ≠ t), gateNonzeroPerm (Gate.cnot c t h) = π}

/-- The subgroup of permutations of nonzero basis states generated by Toffoli gates (`T_n`). -/
def toffoliGroup (ι : Type*) [DecidableEq ι] :
    Subgroup (Equiv.Perm {x : ι → ZMod 2 // x ≠ 0}) :=
  Subgroup.closure
    {π | ∃ (c₁ c₂ t : ι) (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t),
      gateNonzeroPerm (Gate.toffoli c₁ c₂ t h₁₂ h₁ h₂) = π}

/-- The subgroup of permutations of nonzero basis states generated by CNOT and Toffoli gates
(`G_n`). -/
def cnotToffoliGroup (ι : Type*) [DecidableEq ι] :
    Subgroup (Equiv.Perm {x : ι → ZMod 2 // x ≠ 0}) :=
  Subgroup.closure {π | ∃ g : Gate ι, gateNonzeroPerm g = π}

theorem cnotGroup_le_cnotToffoliGroup {ι : Type*} [DecidableEq ι] :
    cnotGroup ι ≤ cnotToffoliGroup ι := by
  apply Subgroup.closure_mono
  rintro π ⟨c, t, h, rfl⟩
  exact ⟨Gate.cnot c t h, rfl⟩

theorem toffoliGroup_le_cnotToffoliGroup {ι : Type*} [DecidableEq ι] :
    toffoliGroup ι ≤ cnotToffoliGroup ι := by
  apply Subgroup.closure_mono
  rintro π ⟨c₁, c₂, t, h₁₂, h₁, h₂, rfl⟩
  exact ⟨Gate.toffoli c₁ c₂ t h₁₂ h₁ h₂, rfl⟩

theorem gateNonzeroPerm_mem_cnotToffoliGroup {ι : Type*} [DecidableEq ι] (g : Gate ι) :
    gateNonzeroPerm g ∈ cnotToffoliGroup ι :=
  Subgroup.subset_closure ⟨g, rfl⟩

theorem circuitNonzeroPerm_mem_cnotToffoliGroup {ι : Type*} [DecidableEq ι]
    (circ : List (Gate ι)) :
    circuitNonzeroPerm circ ∈ cnotToffoliGroup ι := by
  induction circ with
  | nil => simp
  | cons g gs ih =>
    rw [circuitNonzeroPerm_cons]
    exact Subgroup.mul_mem _ ih (gateNonzeroPerm_mem_cnotToffoliGroup g)

/-- Every element of `cnotToffoliGroup ι` is realized as `circuitNonzeroPerm circ` for some
CNOT/Toffoli circuit `circ`. -/
theorem mem_cnotToffoliGroup_iff_exists_circuit {ι : Type*} [DecidableEq ι]
    {π : Equiv.Perm {x : ι → ZMod 2 // x ≠ 0}} :
    π ∈ cnotToffoliGroup ι ↔ ∃ circ : List (Gate ι), circuitNonzeroPerm circ = π := by
  constructor
  · intro hπ
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hπ
    · rintro _ ⟨g, rfl⟩
      exact ⟨[g], by simp⟩
    · exact ⟨[], by simp⟩
    · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      refine ⟨c₂ ++ c₁, ?_⟩
      ext ⟨x, _⟩
      simp
    · rintro _ _ ⟨c, rfl⟩
      refine ⟨c.reverse, ?_⟩
      apply mul_eq_one_iff_eq_inv.mp
      ext ⟨x, _⟩
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, circuitNonzeroPerm_apply_coe]
      exact congrFun (Equiv.Perm.ext_iff.mp (circuitPerm_reverse_mul c) x) _
  · rintro ⟨circ, rfl⟩
    exact circuitNonzeroPerm_mem_cnotToffoliGroup circ

/-! ### Purification circuits and combinatorial fault-tolerance -/

/-- A permutation `σ` of `ι → ZMod 2` is an `(e, K)`-purification permutation if every input
bitstring of Hamming weight at most `e` is mapped to a bitstring vanishing on `K`. -/
def IsPurificationPerm {ι : Type*} [Fintype ι]
    (K : Finset ι) (e : ℕ) (σ : Equiv.Perm (ι → ZMod 2)) : Prop :=
  ∀ x : ι → ZMod 2, hammingNorm x ≤ e → ∀ i ∈ K, σ x i = 0

lemma isPurificationPerm_def {ι : Type*} [Fintype ι]
    (K : Finset ι) (e : ℕ) (σ : Equiv.Perm (ι → ZMod 2)) :
    IsPurificationPerm K e σ ↔ ∀ x : ι → ZMod 2, hammingNorm x ≤ e → ∀ i ∈ K, σ x i = 0 :=
  Iff.rfl

/-- An `(n, k, e)` purification circuit with `k` nominated output wires `K : Finset (Fin n)`. -/
def IsNKEPurification (n k e : ℕ) (K : Finset (Fin n)) (circ : List (Gate (Fin n))) : Prop :=
  K.card = k ∧ IsPurificationPerm K e (circuitPerm circ)

lemma isNKEPurification_def (n k e : ℕ) (K : Finset (Fin n)) (circ : List (Gate (Fin n))) :
    IsNKEPurification n k e K circ ↔ K.card = k ∧ IsPurificationPerm K e (circuitPerm circ) :=
  Iff.rfl

/-- Canonical first `k` nominated output positions in `Fin n`. -/
@[expose] def prefixOutputs (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ i.1 < k

@[simp]
theorem mem_prefixOutputs_iff {n k : ℕ} {i : Fin n} :
    i ∈ prefixOutputs n k ↔ i.1 < k := by
  simp [prefixOutputs]

@[simp]
theorem card_prefixOutputs {n k : ℕ} (hk : k ≤ n) :
    (prefixOutputs n k).card = k := by
  have h : prefixOutputs n k =
      Finset.image (Fin.castLE hk) (Finset.univ : Finset (Fin k)) := by
    ext i
    simp only [mem_prefixOutputs_iff, Finset.mem_image, Finset.mem_univ, true_and,
      Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [h, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]

/-- Number of output coordinates in `K` equal to `1`. -/
@[expose] def outputErrorWeight {ι : Type*} (K : Finset ι) (y : ι → ZMod 2) : ℕ :=
  (K.filter fun i ↦ y i ≠ 0).card

theorem outputErrorWeight_def {ι : Type*} (K : Finset ι) (y : ι → ZMod 2) :
    outputErrorWeight K y = (K.filter fun i ↦ y i ≠ 0).card := rfl

theorem outputErrorWeight_le_card {ι : Type*} (K : Finset ι) (y : ι → ZMod 2) :
    outputErrorWeight K y ≤ K.card := by
  rw [outputErrorWeight_def]
  exact Finset.card_filter_le _ _

theorem outputErrorWeight_univ {ι : Type*} [Fintype ι] (y : ι → ZMod 2) :
    outputErrorWeight Finset.univ y = hammingNorm y := by
  simp [outputErrorWeight, hammingNorm]

/-- A permutation (or circuit) is combinatorially fault-tolerant up to `b` preparation errors
on nominated outputs `K` if any input with `a ≤ b` errors yields at most `a` output errors. -/
def IsCombinatoriallyFaultTolerantUpTo {ι : Type*} [Fintype ι]
    (K : Finset ι) (b : ℕ) (σ : Equiv.Perm (ι → ZMod 2)) : Prop :=
  ∀ x : ι → ZMod 2, hammingNorm x ≤ b → outputErrorWeight K (σ x) ≤ hammingNorm x

lemma isCombinatoriallyFaultTolerantUpTo_def {ι : Type*} [Fintype ι]
    (K : Finset ι) (b : ℕ) (σ : Equiv.Perm (ι → ZMod 2)) :
    IsCombinatoriallyFaultTolerantUpTo K b σ ↔
      ∀ x : ι → ZMod 2, hammingNorm x ≤ b → outputErrorWeight K (σ x) ≤ hammingNorm x :=
  Iff.rfl

/-- A permutation (or circuit) is combinatorially fault-tolerant for any number of preparation
errors on `K` if `outputErrorWeight K (σ x) ≤ hammingNorm x` for all inputs `x`. -/
def IsCombinatoriallyFaultTolerant {ι : Type*} [Fintype ι]
    (K : Finset ι) (σ : Equiv.Perm (ι → ZMod 2)) : Prop :=
  ∀ x : ι → ZMod 2, outputErrorWeight K (σ x) ≤ hammingNorm x

lemma isCombinatoriallyFaultTolerant_def {ι : Type*} [Fintype ι]
    (K : Finset ι) (σ : Equiv.Perm (ι → ZMod 2)) :
    IsCombinatoriallyFaultTolerant K σ ↔
      ∀ x : ι → ZMod 2, outputErrorWeight K (σ x) ≤ hammingNorm x :=
  Iff.rfl

theorem IsCombinatoriallyFaultTolerant.upTo {ι : Type*} [Fintype ι]
    {K : Finset ι} {σ : Equiv.Perm (ι → ZMod 2)} (h : IsCombinatoriallyFaultTolerant K σ)
    (b : ℕ) : IsCombinatoriallyFaultTolerantUpTo K b σ :=
  fun x _ ↦ h x

/-! ### Circuit embeddings and parallel schedules -/

/-- Relabel a gate along a qubit embedding `f : α ↪ β`. -/
@[expose] def mapGate {α β : Type*} (f : α ↪ β) : Gate α → Gate β
  | .cnot c t h => Gate.cnot (f c) (f t) (f.injective.ne h)
  | .toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
      Gate.toffoli (f c₁) (f c₂) (f t)
        (f.injective.ne h₁₂) (f.injective.ne h₁) (f.injective.ne h₂)

@[simp]
theorem mapGate_cnot {α β : Type*} (f : α ↪ β) (c t : α) (h : c ≠ t) :
    mapGate f (Gate.cnot c t h) = Gate.cnot (f c) (f t) (f.injective.ne h) := rfl

@[simp]
theorem mapGate_toffoli {α β : Type*} (f : α ↪ β) (c₁ c₂ t : α)
    (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) :
    mapGate f (Gate.toffoli c₁ c₂ t h₁₂ h₁ h₂) =
      Gate.toffoli (f c₁) (f c₂) (f t)
        (f.injective.ne h₁₂) (f.injective.ne h₁) (f.injective.ne h₂) := rfl

@[simp]
theorem mapGate_support {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (g : Gate α) :
    (mapGate f g).support = g.support.map f := by
  cases g <;> simp [Gate.support]

/-- Relabel every gate of a circuit along `f : α ↪ β`. -/
@[expose] def mapCircuit {α β : Type*} (f : α ↪ β) (circ : List (Gate α)) : List (Gate β) :=
  circ.map (mapGate f)

@[simp]
theorem mapCircuit_nil {α β : Type*} (f : α ↪ β) :
    mapCircuit f [] = [] := rfl

@[simp]
theorem mapCircuit_cons {α β : Type*} (f : α ↪ β) (g : Gate α) (gs : List (Gate α)) :
    mapCircuit f (g :: gs) = mapGate f g :: mapCircuit f gs := rfl

@[simp]
theorem mapCircuit_append {α β : Type*} (f : α ↪ β) (gs₁ gs₂ : List (Gate α)) :
    mapCircuit f (gs₁ ++ gs₂) = mapCircuit f gs₁ ++ mapCircuit f gs₂ := by
  simp [mapCircuit]

@[simp]
theorem mapCircuit_length {α β : Type*} (f : α ↪ β) (circ : List (Gate α)) :
    (mapCircuit f circ).length = circ.length := by
  simp [mapCircuit]

theorem gatePerm_mapGate_apply_comp {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (g : Gate α) (x : β → ZMod 2) :
    (gatePerm (mapGate f g) x) ∘ f = gatePerm g (x ∘ f) := by
  ext a
  cases g with
  | cnot c t h =>
    by_cases ha : a = t
    · subst ha
      simp
    · simp [Function.update_of_ne (f.injective.ne ha), Function.update_of_ne ha]
  | toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
    by_cases ha : a = t
    · subst ha
      simp
    · simp [Function.update_of_ne (f.injective.ne ha), Function.update_of_ne ha]

theorem gatePerm_mapGate_apply_of_notMem_range {α β : Type*} [DecidableEq β]
    (f : α ↪ β) (g : Gate α) (x : β → ZMod 2) {b : β} (hb : b ∉ Set.range f) :
    gatePerm (mapGate f g) x b = x b := by
  apply gatePerm_apply_of_ne_target
  intro heq
  apply hb
  cases g with
  | cnot c t h => exact ⟨t, heq.symm⟩
  | toffoli c₁ c₂ t h₁₂ h₁ h₂ => exact ⟨t, heq.symm⟩

theorem circuitPerm_mapCircuit_apply_comp {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (circ : List (Gate α)) (x : β → ZMod 2) :
    (circuitPerm (mapCircuit f circ) x) ∘ f = circuitPerm circ (x ∘ f) := by
  induction circ generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [mapCircuit_cons, circuitPerm_cons_apply]
    rw [ih, gatePerm_mapGate_apply_comp]

theorem circuitPerm_mapCircuit_apply_of_notMem_range {α β : Type*} [DecidableEq β]
    (f : α ↪ β) (circ : List (Gate α)) (x : β → ZMod 2) {b : β} (hb : b ∉ Set.range f) :
    circuitPerm (mapCircuit f circ) x b = x b := by
  induction circ generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [mapCircuit_cons, circuitPerm_cons_apply]
    rw [ih, gatePerm_mapGate_apply_of_notMem_range f g x hb]

/-- An elementary noisy operation in a scheduled circuit: an idle step on one qubit or a gate. -/
inductive NoisyOp (ι : Type*) : Type _ where
  /-- An idle round on qubit `q`. -/
  | idle (q : ι) : NoisyOp ι
  /-- A CNOT or Toffoli gate execution. -/
  | gate (g : Gate ι) : NoisyOp ι
  deriving DecidableEq

/-- The set of qubits touched by a noisy operation. -/
@[expose] def NoisyOp.support {ι : Type*} [DecidableEq ι] : NoisyOp ι → Finset ι
  | .idle q => {q}
  | .gate g => g.support

@[simp]
theorem NoisyOp.support_idle {ι : Type*} [DecidableEq ι] (q : ι) :
    (NoisyOp.idle q).support = {q} := rfl

@[simp]
theorem NoisyOp.support_gate {ι : Type*} [DecidableEq ι] (g : Gate ι) :
    (NoisyOp.gate g).support = g.support := rfl

/-- The reversible permutation induced by a `NoisyOp` (identity on an idle step). -/
@[expose] def NoisyOp.perm {ι : Type*} [DecidableEq ι] : NoisyOp ι → Equiv.Perm (ι → ZMod 2)
  | .idle _ => 1
  | .gate g => gatePerm g

@[simp]
theorem NoisyOp.perm_idle {ι : Type*} [DecidableEq ι] (q : ι) :
    (NoisyOp.idle q).perm = 1 := rfl

@[simp]
theorem NoisyOp.perm_gate {ι : Type*} [DecidableEq ι] (g : Gate ι) :
    (NoisyOp.gate g).perm = gatePerm g := rfl

/-- A list of parallel rounds of pairwise-disjoint gates implementing a circuit `circ`. -/
structure ParallelSchedule (ι : Type*) [DecidableEq ι] where
  /-- Sequence of parallel gate rounds. -/
  rounds : List (List (Gate ι))
  /-- Gates within each round act on pairwise disjoint qubit supports. -/
  disjoint_rounds : ∀ r ∈ rounds, r.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.support g₂.support)

/-- The circuit depth (number of parallel rounds) of a schedule. -/
@[expose] def ParallelSchedule.depth {ι : Type*} [DecidableEq ι] (S : ParallelSchedule ι) : ℕ :=
  S.rounds.length

theorem ParallelSchedule.depth_def {ι : Type*} [DecidableEq ι] (S : ParallelSchedule ι) :
    S.depth = S.rounds.length := rfl

/-- Flattened list of gates in a parallel schedule. -/
@[expose] def ParallelSchedule.toCircuit {ι : Type*} [DecidableEq ι] (S : ParallelSchedule ι) :
    List (Gate ι) :=
  S.rounds.flatten

theorem ParallelSchedule.toCircuit_def {ι : Type*} [DecidableEq ι] (S : ParallelSchedule ι) :
    S.toCircuit = S.rounds.flatten := rfl

/-- Materialize each parallel round into `NoisyOp`s by inserting `NoisyOp.idle` on all
qubits not participating in any gate of that round. -/
noncomputable def roundToNoisyOps {ι : Type*} [Fintype ι] [DecidableEq ι] (r : List (Gate ι)) :
    List (NoisyOp ι) :=
  let active : Finset ι := r.foldr (fun g s ↦ g.support ∪ s) ∅
  r.map NoisyOp.gate ++
    ((Finset.univ.filter fun q ↦ q ∉ active).toList.map NoisyOp.idle)

theorem roundToNoisyOps_def {ι : Type*} [Fintype ι] [DecidableEq ι] (r : List (Gate ι)) :
    roundToNoisyOps r =
      let active : Finset ι := r.foldr (fun g s ↦ g.support ∪ s) ∅
      r.map NoisyOp.gate ++
        ((Finset.univ.filter fun q ↦ q ∉ active).toList.map NoisyOp.idle) := by rfl

/-- Materialize an entire parallel schedule as a list of `NoisyOp`s with idle steps. -/
noncomputable def ParallelSchedule.toNoisyOps {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ParallelSchedule ι) : List (NoisyOp ι) :=
  (S.rounds.map roundToNoisyOps).flatten

theorem ParallelSchedule.toNoisyOps_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ParallelSchedule ι) :
    S.toNoisyOps = (S.rounds.map roundToNoisyOps).flatten := by rfl

/-- Greedy round-packing scheduler matching `purification.tex`: places each gate in the
current round if its support is disjoint from all qubits used so far in that round, otherwise
starts a new round. -/
@[expose] def greedyScheduleAux {ι : Type*} [DecidableEq ι] :
    List (Gate ι) → List (Gate ι) → Finset ι → List (List (Gate ι))
  | [], cur, _ => if cur.isEmpty then [] else [cur.reverse]
  | g :: gs, cur, used =>
      if Disjoint g.support used then
        greedyScheduleAux gs (g :: cur) (g.support ∪ used)
      else
        cur.reverse :: greedyScheduleAux gs [g] g.support

/-- Greedy parallel schedule of a gate list. -/
@[expose] def greedyRounds {ι : Type*} [DecidableEq ι] (circ : List (Gate ι)) :
    List (List (Gate ι)) :=
  greedyScheduleAux circ [] ∅

private lemma greedyScheduleAux_flatten {ι : Type*} [DecidableEq ι]
    (gs cur : List (Gate ι)) (used : Finset ι) :
    (greedyScheduleAux gs cur used).flatten = cur.reverse ++ gs := by
  induction gs generalizing cur used with
  | nil =>
    cases cur with
    | nil => simp [greedyScheduleAux]
    | cons c cs => simp [greedyScheduleAux]
  | cons g gs ih =>
    simp only [greedyScheduleAux]
    split_ifs with h
    · rw [ih]
      simp [List.reverse_cons, List.append_assoc]
    · simp only [List.flatten_cons]
      rw [ih]
      simp

lemma greedyScheduleAux_disjoint {ι : Type*} [DecidableEq ι]
    (gs cur : List (Gate ι)) (used : Finset ι)
    (hcur : cur.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.support g₂.support))
    (hused : ∀ g ∈ cur, g.support ⊆ used) :
    ∀ r ∈ greedyScheduleAux gs cur used,
      r.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.support g₂.support) := by
  induction gs generalizing cur used with
  | nil =>
    intro r hr
    simp only [greedyScheduleAux] at hr
    split_ifs at hr with h
    · simp at hr
    · simp only [List.mem_singleton] at hr
      subst hr
      rw [List.pairwise_reverse]
      exact hcur.imp fun h ↦ h.symm
  | cons g gs ih =>
    intro r hr
    simp only [greedyScheduleAux] at hr
    split_ifs at hr with h
    · apply ih (g :: cur) (g.support ∪ used) ?_ ?_ r hr
      · refine List.pairwise_cons.mpr ⟨?_, hcur⟩
        intro g' hg'
        exact h.mono_right (hused g' hg')
      · intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact Finset.subset_union_left
        · exact (hused g' hg').trans Finset.subset_union_right
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · rw [List.pairwise_reverse]
        exact hcur.imp fun h ↦ h.symm
      · refine ih [g] g.support ?_ ?_ r hr
        · simp
        · intro g' hg'
          simp only [List.mem_singleton] at hg'
          subst hg'
          exact Finset.Subset.rfl

/-- Construct a `ParallelSchedule` from a gate list via greedy in-order round packing. -/
@[expose] def greedySchedule {ι : Type*} [DecidableEq ι] (circ : List (Gate ι)) :
    ParallelSchedule ι where
  rounds := greedyRounds circ
  disjoint_rounds :=
    greedyScheduleAux_disjoint circ [] ∅ List.Pairwise.nil (fun _ h ↦ by simp at h)

@[simp]
theorem greedySchedule_toCircuit {ι : Type*} [DecidableEq ι] (circ : List (Gate ι)) :
    (greedySchedule circ).toCircuit = circ := by
  simpa [ParallelSchedule.toCircuit, greedySchedule, greedyRounds] using
    greedyScheduleAux_flatten circ [] ∅

end Papers.arxiv_2209_05391
