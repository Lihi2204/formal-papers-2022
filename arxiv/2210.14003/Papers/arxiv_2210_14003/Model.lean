module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan-Xia Chang, Quan-Lin Li, Qing Wang,
   Xing-Shuo Song, "Dynamic Practical Byzantine Fault Tolerance and Its Blockchain System: A
   Large-Scale Markov Modeling", arXiv:2210.14003 (v1), https://arxiv.org/abs/2210.14003.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.FiniteBlockTridiagonal

import PaperLib.LinearAlgebra.Matrix.MMatrixInverse

/-!
# Dynamic PBFT Voting Process: Parameters, State Space, and QBD Generator

Formalizes Sections 2 and 3 of Chang, Li, Wang, and Song (`arXiv:2210.14003v1`), defining:
* `VotingParams` and `IsValidVotingParams`: node arrival rate `μ`, departure rate `θ`,
  voting rate `γ`, block-pegging/rollback rate `β`, approval/refusal probabilities `p, q`
  with `p + q = 1`, and node thresholds `1 ≤ L ≤ N` (`M = 3L`, `N_max = 3N + 2`).
* Remark 1 thresholds `mThreshold l = (2 * l) / 3 + 1` and `kThreshold l = (l + 2) / 3`,
  together with `mThreshold_add_kThreshold` and strict `2/3`-majority inequalities.
* State space `VotingState L N = (lvl : Fin (VotingNumLevels L N + 1)) × VotingPhase L lvl`
  partitioned into pre-voting level `0` (`{(l, 0, 0) : 0 ≤ l ≤ 3L - 1}`) and voting levels
  `3L ≤ l ≤ 3N + 2` (`{(l, i, j) : i + j ≤ l}`).
* Explicit block-tridiagonal QBD generator `votingGen vp` and proofs of
  `isMarkovGenerator_votingGen` and `isBlockIrreducible_votingGen`.
-/

public section

namespace Papers.arxiv_2210_14003

open Finset Matrix

section Parameters

/-- Parameters of the dynamic PBFT voting process (Section 2). -/
@[ext]
structure VotingParams where
  /-- External node arrival rate `μ > 0`. -/
  μ : ℝ
  /-- Individual node departure rate `θ > 0`. -/
  θ : ℝ
  /-- Individual node voting completion rate `γ > 0`. -/
  γ : ℝ
  /-- Block-pegging and orphan-rollback rate `β > 0`. -/
  β : ℝ
  /-- Single-node transaction approval probability `p ∈ (0, 1)`. -/
  p : ℝ
  /-- Single-node transaction refusal probability `q = 1 - p ∈ (0, 1)`. -/
  q : ℝ
  /-- Lower threshold parameter `L ≥ 1` (`M = 3L`). -/
  L : ℕ
  /-- Upper threshold parameter `N ≥ L` (`N_max = 3N + 2`). -/
  N : ℕ

/-- Positivity, normalization, and node-count threshold assumptions on `VotingParams`. -/
@[expose] def IsValidVotingParams (vp : VotingParams) : Prop :=
  0 < vp.μ ∧ 0 < vp.θ ∧ 0 < vp.γ ∧ 0 < vp.β ∧ 0 < vp.p ∧ 0 < vp.q ∧
    vp.p + vp.q = 1 ∧ 1 ≤ vp.L ∧ vp.L ≤ vp.N

/-- Definitional characterization of `IsValidVotingParams`. -/
theorem isValidVotingParams_def (vp : VotingParams) :
    IsValidVotingParams vp ↔
      0 < vp.μ ∧ 0 < vp.θ ∧ 0 < vp.γ ∧ 0 < vp.β ∧ 0 < vp.p ∧ 0 < vp.q ∧
        vp.p + vp.q = 1 ∧ 1 ≤ vp.L ∧ vp.L ≤ vp.N :=
  Iff.rfl

/-- Canonical concrete parameter configuration witnessing non-vacuity of `IsValidVotingParams`. -/
noncomputable def defaultVotingParams : VotingParams :=
  ⟨1, 1, 1, 1, 1 / 2, 1 / 2, 1, 1⟩

/-- `defaultVotingParams` satisfies `IsValidVotingParams`. -/
theorem isValidVotingParams_default : IsValidVotingParams defaultVotingParams := by
  simp only [IsValidVotingParams, defaultVotingParams]
  norm_num

/-- Existence of valid voting parameters (joint satisfiability witness). -/
theorem exists_isValidVotingParams : ∃ vp : VotingParams, IsValidVotingParams vp :=
  ⟨defaultVotingParams, isValidVotingParams_default⟩

end Parameters

section Remark1Thresholds

/-- Block-approval vote threshold `m_l = ⌊2l / 3⌋ + 1` (Remark 1, Eq. (1)). -/
@[expose] def mThreshold (l : ℕ) : ℕ := (2 * l) / 3 + 1

/-- Orphan-rollback vote threshold `k_l = ⌊(l + 2) / 3⌋` (Remark 1, Eq. (2)). -/
@[expose] def kThreshold (l : ℕ) : ℕ := (l + 2) / 3

@[simp]
theorem mThreshold_three_mul (k : ℕ) : mThreshold (3 * k) = 2 * k + 1 := by
  rw [mThreshold]; omega

@[simp]
theorem mThreshold_three_mul_add_one (k : ℕ) : mThreshold (3 * k + 1) = 2 * k + 1 := by
  rw [mThreshold]; omega

@[simp]
theorem mThreshold_three_mul_add_two (k : ℕ) : mThreshold (3 * k + 2) = 2 * k + 2 := by
  rw [mThreshold]; omega

@[simp]
theorem kThreshold_three_mul (k : ℕ) : kThreshold (3 * k) = k := by
  rw [kThreshold]; omega

@[simp]
theorem kThreshold_three_mul_add_one (k : ℕ) : kThreshold (3 * k + 1) = k + 1 := by
  rw [kThreshold]; omega

@[simp]
theorem kThreshold_three_mul_add_two (k : ℕ) : kThreshold (3 * k + 2) = k + 1 := by
  rw [kThreshold]; omega

/-- Partition identity `m_l + k_l = l + 1` separating block approval and orphan rollback. -/
theorem mThreshold_add_kThreshold (l : ℕ) : mThreshold l + kThreshold l = l + 1 := by
  rw [mThreshold, kThreshold]
  have h1 := Nat.div_add_mod (2 * l) 3
  have h2 := Nat.mod_lt (2 * l) (by decide : 0 < 3)
  have h3 := Nat.div_add_mod (l + 2) 3
  have h4 := Nat.mod_lt (l + 2) (by decide : 0 < 3)
  omega

/-- Strict `2/3`-majority bound `2l < 3 m_l`. -/
theorem two_mul_lt_three_mul_mThreshold (l : ℕ) : 2 * l < 3 * mThreshold l := by
  rw [mThreshold]
  have h1 := Nat.div_add_mod (2 * l) 3
  have h2 := Nat.mod_lt (2 * l) (by decide : 0 < 3)
  omega

/-- `1/3`-threshold lower bound `l ≤ 3 k_l` (sharp equality at multiples of `3`). -/
theorem le_three_mul_kThreshold (l : ℕ) : l ≤ 3 * kThreshold l := by
  rw [kThreshold]; omega

/-- Upper bound `3 k_l ≤ l + 2`. -/
theorem three_mul_kThreshold_le (l : ℕ) : 3 * kThreshold l ≤ l + 2 := by
  rw [kThreshold]; omega

end Remark1Thresholds

section StateSpace

/-- Number of active-voting node-count levels `3L, 3L + 1, ..., 3N + 2`. -/
abbrev VotingNumLevels (L N : ℕ) : ℕ := 3 * (N - L) + 3

/-- Phase space at level `lvl : Fin (VotingNumLevels L N + 1)`:
* `lvl = 0`: pre-voting states `(l, 0, 0)` for `0 ≤ l ≤ 3L - 1`.
* `lvl = d.succ`: voting states `(l, i, j)` at node count `l = 3L + d.val` with `i + j ≤ l`. -/
abbrev VotingPhase (L N : ℕ) (lvl : Fin (VotingNumLevels L N + 1)) : Type :=
  match lvl with
  | ⟨0, _⟩ => Fin (3 * L)
  | ⟨d + 1, _⟩ =>
    {ij : Fin (3 * L + d + 1) × Fin (3 * L + d + 1) // ij.1.val + ij.2.val ≤ 3 * L + d}

instance instFintypeVotingPhase (L N : ℕ) (lvl : Fin (VotingNumLevels L N + 1)) :
    Fintype (VotingPhase L N lvl) :=
  match lvl with
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin (3 * L)))
  | ⟨d + 1, _⟩ =>
    inferInstanceAs (Fintype
      {ij : Fin (3 * L + d + 1) × Fin (3 * L + d + 1) // ij.1.val + ij.2.val ≤ 3 * L + d})

instance instDecidableEqVotingPhase (L N : ℕ) (lvl : Fin (VotingNumLevels L N + 1)) :
    DecidableEq (VotingPhase L N lvl) :=
  match lvl with
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin (3 * L)))
  | ⟨d + 1, _⟩ =>
    inferInstanceAs (DecidableEq
      {ij : Fin (3 * L + d + 1) × Fin (3 * L + d + 1) // ij.1.val + ij.2.val ≤ 3 * L + d})

/-- Full 3D CTMC state space `Θ` of the dynamic PBFT voting process (Eq. (3)). -/
abbrev VotingState (L N : ℕ) : Type :=
  (lvl : Fin (VotingNumLevels L N + 1)) × VotingPhase L N lvl

/-- Level `0` (`{(l, 0, 0) : 0 ≤ l ≤ 3L - 1}`) is nonempty whenever `1 ≤ vp.L`. -/
theorem nonempty_votingPhase_zero {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    Nonempty (VotingPhase vp.L vp.N (0 : Fin (VotingNumLevels vp.L vp.N + 1))) :=
  ⟨⟨0, by have := hvp.2.2.2.2.2.2.2.1; omega⟩⟩

end StateSpace

section GeneratorBlocks

/-- Diagonal generator block `A₁⁽⁰⁾` on the pre-voting level `0` (`{(l, 0, 0) : 0 ≤ l < 3L}`),
encoding node arrivals (`μ`) and departures (`θ`) before voting begins (Section 3, Eq. (5)). -/
@[expose, reducible]
def votingPreDiag (vp : VotingParams) :
    Matrix (Fin (3 * vp.L)) (Fin (3 * vp.L)) ℝ :=
  fun a b ↦
    if a = b then -(vp.μ + if a.val = 0 then 0 else vp.θ)
    else if b.val = a.val + 1 then vp.μ
    else if a.val = b.val + 1 then vp.θ
    else 0

/-- Diagonal generator block on voting level `3L + d` (`0 ≤ d < VotingNumLevels L N`),
encoding honest votes (`γ p`), Byzantine votes (`γ q`), consensus/rollback resets (`β`),
and diagonal exit rates (Section 3, Eq. (5) and Figures 2–4). -/
@[expose, reducible]
def votingSublevelDiag (vp : VotingParams) (d : Fin (VotingNumLevels vp.L vp.N)) :
    Matrix (VotingPhase vp.L vp.N d.succ) (VotingPhase vp.L vp.N d.succ) ℝ :=
  fun x y ↦
    let l := 3 * vp.L + d.val
    let i := x.1.1.val
    let j := x.1.2.val
    let i' := y.1.1.val
    let j' := y.1.2.val
    let resetCond := (i ≠ 0 ∨ j ≠ 0) ∧ (mThreshold l ≤ i ∨ kThreshold l ≤ j)
    if x = y then
      -((if i + j < l then vp.γ else 0) +
        (if resetCond then vp.β else 0) +
        (if d.val + 1 < VotingNumLevels vp.L vp.N then vp.μ else 0) +
        (if (d.val = 0 ∧ i = 0 ∧ j = 0) ∨ (0 < d.val ∧ i + j < l) then vp.θ else 0))
    else
      (if i' = i + 1 ∧ j' = j then vp.γ * vp.p else 0) +
      (if i' = i ∧ j' = j + 1 then vp.γ * vp.q else 0) +
      (if resetCond ∧ i' = 0 ∧ j' = 0 then vp.β else 0)

/-- Intra-level diagonal generator blocks `Q₁⁽⁰⁾ = A₁⁽⁰⁾` and `Q₁⁽ˡ⁾` (`3L ≤ l ≤ 3N + 2`). -/
@[expose, reducible]
def votingQ1 (vp : VotingParams) (lvl : Fin (VotingNumLevels vp.L vp.N + 1)) :
    Matrix (VotingPhase vp.L vp.N lvl) (VotingPhase vp.L vp.N lvl) ℝ :=
  match lvl with
  | ⟨0, _⟩ => votingPreDiag vp
  | ⟨d + 1, hd⟩ => votingSublevelDiag vp ⟨d, Nat.lt_of_succ_lt_succ hd⟩

/-- Upward node-arrival generator blocks `Q₀⁽⁰⁾` and `Q₀⁽ˡ⁾` (`3L ≤ l ≤ 3N + 1`). -/
@[expose, reducible]
def votingQ0 (vp : VotingParams) (lvl : Fin (VotingNumLevels vp.L vp.N)) :
    Matrix (VotingPhase vp.L vp.N lvl.castSucc) (VotingPhase vp.L vp.N lvl.succ) ℝ :=
  match lvl with
  | ⟨0, _⟩ =>
    fun (a : Fin (3 * vp.L))
        (y : VotingPhase vp.L vp.N (0 : Fin (VotingNumLevels vp.L vp.N)).succ) ↦
      if a.val + 1 = 3 * vp.L ∧ y.1.1.val = 0 ∧ y.1.2.val = 0 then vp.μ else 0
  | ⟨d + 1, hd⟩ =>
    let d₀ : Fin (3 * (vp.N - vp.L) + 2) := ⟨d, by simp [VotingNumLevels] at hd; omega⟩
    fun (x : VotingPhase vp.L vp.N d₀.succ.castSucc)
        (y : VotingPhase vp.L vp.N d₀.succ.succ) ↦
      if y.1.1.val = x.1.1.val ∧ y.1.2.val = x.1.2.val then vp.μ else 0

/-- Downward node-departure generator blocks `Q₂⁽³ᴸ⁾` and `Q₂⁽ˡ⁾` (`3L + 1 ≤ l ≤ 3N + 2`). -/
@[expose, reducible]
def votingQ2 (vp : VotingParams) (lvl : Fin (VotingNumLevels vp.L vp.N)) :
    Matrix (VotingPhase vp.L vp.N lvl.succ) (VotingPhase vp.L vp.N lvl.castSucc) ℝ :=
  match lvl with
  | ⟨0, _⟩ =>
    fun (x : VotingPhase vp.L vp.N (0 : Fin (VotingNumLevels vp.L vp.N)).succ)
        (b : Fin (3 * vp.L)) ↦
      if x.1.1.val = 0 ∧ x.1.2.val = 0 ∧ b.val + 1 = 3 * vp.L then vp.θ else 0
  | ⟨d + 1, hd⟩ =>
    let d₀ : Fin (3 * (vp.N - vp.L) + 2) := ⟨d, by simp [VotingNumLevels] at hd; omega⟩
    fun (x : VotingPhase vp.L vp.N d₀.succ.succ)
        (y : VotingPhase vp.L vp.N d₀.succ.castSucc) ↦
      if y.1.1.val = x.1.1.val ∧ y.1.2.val = x.1.2.val then vp.θ else 0

/-- Infinitesimal generator `Q` of the dynamic PBFT voting QBD process (Eq. (5)). -/
@[expose] noncomputable def votingGen (vp : VotingParams) :
    Matrix (VotingState vp.L vp.N) (VotingState vp.L vp.N) ℝ :=
  ProbabilityTheory.blockTridiagGen (votingQ1 vp) (votingQ0 vp) (votingQ2 vp)

theorem votingGen_def (vp : VotingParams) :
    votingGen vp = ProbabilityTheory.blockTridiagGen (votingQ1 vp) (votingQ0 vp) (votingQ2 vp) :=
  rfl

@[simp]
theorem votingQ1_zero (vp : VotingParams) (a b : VotingPhase vp.L vp.N 0) :
    votingQ1 vp 0 a b =
      if a = b then -(vp.μ + if a.val = 0 then 0 else vp.θ)
      else if b.val = a.val + 1 then vp.μ
      else if a.val = b.val + 1 then vp.θ
      else 0 := rfl

@[simp]
theorem votingQ1_succ (vp : VotingParams) (d : Fin (VotingNumLevels vp.L vp.N))
    (x y : VotingPhase vp.L vp.N d.succ) :
    votingQ1 vp d.succ x y = votingSublevelDiag vp d x y := rfl

@[simp]
theorem votingQ0_zero (vp : VotingParams)
    (a : VotingPhase vp.L vp.N (0 : Fin (VotingNumLevels vp.L vp.N)).castSucc)
    (y : VotingPhase vp.L vp.N (0 : Fin (VotingNumLevels vp.L vp.N)).succ) :
    votingQ0 vp 0 a y =
      if a.val + 1 = 3 * vp.L ∧ y.1.1.val = 0 ∧ y.1.2.val = 0 then vp.μ else 0 := rfl

@[simp]
theorem votingQ0_succ (vp : VotingParams) (d : Fin (3 * (vp.N - vp.L) + 2))
    (x : VotingPhase vp.L vp.N d.succ.castSucc) (y : VotingPhase vp.L vp.N d.succ.succ) :
    votingQ0 vp d.succ x y =
      if y.1.1.val = x.1.1.val ∧ y.1.2.val = x.1.2.val then vp.μ else 0 := rfl

@[simp]
theorem votingQ2_zero (vp : VotingParams)
    (x : VotingPhase vp.L vp.N (0 : Fin (VotingNumLevels vp.L vp.N)).succ)
    (b : VotingPhase vp.L vp.N (0 : Fin (VotingNumLevels vp.L vp.N)).castSucc) :
    votingQ2 vp 0 x b =
      if x.1.1.val = 0 ∧ x.1.2.val = 0 ∧ b.val + 1 = 3 * vp.L then vp.θ else 0 := rfl

@[simp]
theorem votingQ2_succ (vp : VotingParams) (d : Fin (3 * (vp.N - vp.L) + 2))
    (x : VotingPhase vp.L vp.N d.succ.succ) (y : VotingPhase vp.L vp.N d.succ.castSucc) :
    votingQ2 vp d.succ x y =
      if y.1.1.val = x.1.1.val ∧ y.1.2.val = x.1.2.val then vp.θ else 0 := rfl

end GeneratorBlocks

section MarkovGeneratorProof

private lemma votingPhase_ext {L N : ℕ} {d : Fin (VotingNumLevels L N)}
    {x y : VotingPhase L N d.succ} (h1 : x.1.1.val = y.1.1.val) (h2 : x.1.2.val = y.1.2.val) :
    x = y :=
  Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

private lemma sum_fin_ite_val {m : ℕ} (k : ℕ) (r : ℝ) :
    (∑ b : Fin m, if b.val = k then r else 0) = if k < m then r else 0 := by
  by_cases hk : k < m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

private lemma sum_votingPhase_eq_ite {L N : ℕ} (d : Fin (VotingNumLevels L N))
    (i j : ℕ) (r : ℝ) :
    (∑ y : VotingPhase L N d.succ, if y.1.1.val = i ∧ y.1.2.val = j then r else 0) =
      if i + j ≤ 3 * L + d.val then r else 0 := by
  by_cases h : i + j ≤ 3 * L + d.val
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']
    have hi : i < 3 * L + d.val + 1 := by omega
    have hj : j < 3 * L + d.val + 1 := by omega
    let y₀ : VotingPhase L N d.succ := ⟨(⟨i, hi⟩, ⟨j, hj⟩), h⟩
    rw [Finset.sum_eq_single y₀]
    · exact ite_eq_left_iff.mpr fun h' ↦ absurd ⟨rfl, rfl⟩ h'
    · intro y _ hy
      exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ False.elim (hy (votingPhase_ext h1 h2))
    · intro hy; exact absurd (Finset.mem_univ y₀) hy
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦
      absurd (h1 ▸ h2 ▸ y.2) h

private lemma isMetzler_votingQ1 {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (lvl : Fin (VotingNumLevels vp.L vp.N + 1)) : (votingQ1 vp lvl).IsMetzler := by
  rcases hvp with ⟨hμ, hθ, hγ, hβ, hp, hq, -, -, -⟩
  rw [Matrix.isMetzler_iff]
  induction lvl using Fin.cases with
  | zero =>
    intro a b hab
    rw [votingQ1_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    split_ifs <;> linarith
  | succ d' =>
    intro x y hxy
    rw [votingQ1_succ, votingSublevelDiag, ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
    refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> split_ifs <;> first | exact le_rfl | positivity

private lemma rowSum_votingQ1_zero {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (a : VotingPhase vp.L vp.N 0) :
    ∑ b : VotingPhase vp.L vp.N 0, votingQ1 vp 0 a b +
      (if hn : 0 < VotingNumLevels vp.L vp.N then
        ∑ b : VotingPhase vp.L vp.N (⟨0, hn⟩ : Fin (VotingNumLevels vp.L vp.N)).succ,
          votingQ0 vp ⟨0, hn⟩ a b
      else 0) = 0 := by
  have hL : 1 ≤ vp.L := hvp.2.2.2.2.2.2.2.1
  have hn : 0 < VotingNumLevels vp.L vp.N := by simp [VotingNumLevels]
  rw [dite_eq_left hn]
  have ha_lt : a.val < 3 * vp.L := a.isLt
  have hpt : ∀ b : VotingPhase vp.L vp.N 0, votingQ1 vp 0 a b =
      (if b = a then -(vp.μ + if a.val = 0 then 0 else vp.θ) else 0) +
      (if b.val = a.val + 1 then vp.μ else 0) +
      (if a.val = b.val + 1 then vp.θ else 0) := by
    intro b
    rw [votingQ1_zero]
    by_cases hba : b = a
    · subst hba
      simp
    · have hab : a ≠ b := fun h ↦ hba h.symm
      simp only [hab, ↓reduceIte, hba, zero_add]
      split_ifs with h1 h2 h3
      · omega
      · rw [add_zero]
      · rw [zero_add]
      · rw [add_zero]
  have hq1_split : (∑ b : VotingPhase vp.L vp.N 0, votingQ1 vp 0 a b) =
      -(vp.μ + if a.val = 0 then 0 else vp.θ) +
      (if a.val + 1 < 3 * vp.L then vp.μ else 0) +
      (∑ b : Fin (3 * vp.L), if a.val = b.val + 1 then vp.θ else 0) := by
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]
    congr 1
    congr 1
    exact sum_fin_ite_val (a.val + 1) vp.μ
  have h_down : (∑ b : Fin (3 * vp.L), if a.val = b.val + 1 then vp.θ else 0) =
      if a.val = 0 then 0 else vp.θ := by
    by_cases ha0 : a.val = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha0 h]
      exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
      have hcongr : (∑ b : Fin (3 * vp.L), if a.val = b.val + 1 then vp.θ else 0) =
          ∑ b : Fin (3 * vp.L), if b.val = a.val - 1 then vp.θ else 0 :=
        Finset.sum_congr rfl fun b _ ↦ by
          by_cases h : a.val = b.val + 1
          · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h',
              ite_eq_left_iff.mpr fun h' ↦ absurd (by omega : b.val = a.val - 1) h']
          · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h,
              ite_eq_right_iff.mpr fun h' ↦ absurd (by omega : a.val = b.val + 1) h]
      rw [hcongr, sum_fin_ite_val,
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega : a.val - 1 < 3 * vp.L) h]
  have h_q0 : (∑ y : VotingPhase vp.L vp.N (0 : Fin (VotingNumLevels vp.L vp.N)).succ,
      votingQ0 vp 0 a y) = if a.val + 1 = 3 * vp.L then vp.μ else 0 := by
    let a' : VotingPhase vp.L vp.N (0 : Fin (VotingNumLevels vp.L vp.N)).castSucc := a
    change (∑ y : VotingPhase vp.L vp.N (0 : Fin (VotingNumLevels vp.L vp.N)).succ,
      votingQ0 vp 0 a' y) = if a'.val + 1 = 3 * vp.L then vp.μ else 0
    by_cases ha_top : a'.val + 1 = 3 * vp.L
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha_top h]
      have hcongr : (∑ y : VotingPhase vp.L vp.N (0 : Fin (VotingNumLevels vp.L vp.N)).succ,
          votingQ0 vp 0 a' y) =
          ∑ y : VotingPhase vp.L vp.N (0 : Fin (VotingNumLevels vp.L vp.N)).succ,
            if y.1.1.val = 0 ∧ y.1.2.val = 0 then vp.μ else 0 :=
        Finset.sum_congr rfl fun y _ ↦ by
          rw [votingQ0_zero]
          by_cases hy : y.1.1.val = 0 ∧ y.1.2.val = 0
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha_top, hy⟩ h,
              ite_eq_left_iff.mpr fun h ↦ absurd hy h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hy,
              ite_eq_right_iff.mpr fun h ↦ absurd h hy]
      rw [hcongr, sum_votingPhase_eq_ite 0 0 0 vp.μ]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by simp : 0 + 0 ≤ 3 * vp.L + (0 : Fin _).val) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha_top]
      exact Finset.sum_eq_zero fun y _ ↦ by
        rw [votingQ0_zero]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 ha_top
  change (∑ b : VotingPhase vp.L vp.N 0, votingQ1 vp 0 a b) +
      (∑ y : VotingPhase vp.L vp.N (0 : Fin (VotingNumLevels vp.L vp.N)).succ,
        votingQ0 vp 0 a y) = 0
  rw [hq1_split, h_down, h_q0]
  by_cases ha_top : a.val + 1 = 3 * vp.L
  · have hnot : ¬ (a.val + 1 < 3 * vp.L) := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ha_top h, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    ring
  · have hlt : a.val + 1 < 3 * vp.L := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha_top, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    ring

private lemma rowSum_votingSublevelDiag {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (d : Fin (VotingNumLevels vp.L vp.N)) (x : VotingPhase vp.L vp.N d.succ) :
    ∑ y : VotingPhase vp.L vp.N d.succ, votingSublevelDiag vp d x y =
      -((if x.1.1.val + x.1.2.val < 3 * vp.L + d.val then vp.γ else 0) +
        (if (x.1.1.val ≠ 0 ∨ x.1.2.val ≠ 0) ∧
            (mThreshold (3 * vp.L + d.val) ≤ x.1.1.val ∨
              kThreshold (3 * vp.L + d.val) ≤ x.1.2.val) then vp.β else 0) +
        (if d.val + 1 < VotingNumLevels vp.L vp.N then vp.μ else 0) +
        (if (d.val = 0 ∧ x.1.1.val = 0 ∧ x.1.2.val = 0) ∨
            (0 < d.val ∧ x.1.1.val + x.1.2.val < 3 * vp.L + d.val) then vp.θ else 0)) +
      (if x.1.1.val + x.1.2.val < 3 * vp.L + d.val then vp.γ else 0) +
      (if (x.1.1.val ≠ 0 ∨ x.1.2.val ≠ 0) ∧
          (mThreshold (3 * vp.L + d.val) ≤ x.1.1.val ∨
            kThreshold (3 * vp.L + d.val) ≤ x.1.2.val) then vp.β else 0) := by
  set l := 3 * vp.L + d.val
  set i := x.1.1.val
  set j := x.1.2.val
  set resetCond := (i ≠ 0 ∨ j ≠ 0) ∧ (mThreshold l ≤ i ∨ kThreshold l ≤ j)
  have hpt : ∀ y : VotingPhase vp.L vp.N d.succ, votingSublevelDiag vp d x y =
      (if y = x then votingSublevelDiag vp d x x else 0) +
      (if y.1.1.val = i + 1 ∧ y.1.2.val = j then vp.γ * vp.p else 0) +
      (if y.1.1.val = i ∧ y.1.2.val = j + 1 then vp.γ * vp.q else 0) +
      (if resetCond ∧ y.1.1.val = 0 ∧ y.1.2.val = 0 then vp.β else 0) := by
    intro y
    by_cases hyx : y = x
    · subst hyx
      have h1 : ¬ (y.1.1.val = y.1.1.val + 1 ∧ y.1.2.val = y.1.2.val) := by omega
      have h2 : ¬ (y.1.1.val = y.1.1.val ∧ y.1.2.val = y.1.2.val + 1) := by omega
      have h3 : ¬ (resetCond ∧ y.1.1.val = 0 ∧ y.1.2.val = 0) := by
        rintro ⟨⟨hi0 | hj0, -⟩, h01, h02⟩ <;> [exact hi0 h01; exact hj0 h02]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        ite_eq_right_iff.mpr fun h ↦ absurd h h3,
        add_zero, add_zero, add_zero]
    · have hxy : x ≠ y := fun h ↦ hyx h.symm
      rw [votingSublevelDiag, ite_eq_right_iff.mpr fun h ↦ absurd h hxy,
        ite_eq_right_iff.mpr fun h ↦ absurd h hyx, zero_add]
  have hs_pt : (∑ y : VotingPhase vp.L vp.N d.succ, votingSublevelDiag vp d x y) =
      (∑ y : VotingPhase vp.L vp.N d.succ, if y = x then votingSublevelDiag vp d x x else 0) +
      (∑ y : VotingPhase vp.L vp.N d.succ,
        if y.1.1.val = i + 1 ∧ y.1.2.val = j then vp.γ * vp.p else 0) +
      (∑ y : VotingPhase vp.L vp.N d.succ,
        if y.1.1.val = i ∧ y.1.2.val = j + 1 then vp.γ * vp.q else 0) +
      (∑ y : VotingPhase vp.L vp.N d.succ,
        if resetCond ∧ y.1.1.val = 0 ∧ y.1.2.val = 0 then vp.β else 0) := by
    rw [Finset.sum_congr rfl fun y _ ↦ hpt y,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hs_diag : (∑ y : VotingPhase vp.L vp.N d.succ,
      if y = x then votingSublevelDiag vp d x x else 0) = votingSublevelDiag vp d x x := by
    rw [Finset.sum_eq_single x]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    · intro y _ hy; exact ite_eq_right_iff.mpr fun h ↦ absurd h hy
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [hs_pt, hs_diag, sum_votingPhase_eq_ite d (i + 1) j (vp.γ * vp.p),
    sum_votingPhase_eq_ite d i (j + 1) (vp.γ * vp.q)]
  have hs_rs : (∑ y : VotingPhase vp.L vp.N d.succ,
      if resetCond ∧ y.1.1.val = 0 ∧ y.1.2.val = 0 then vp.β else 0) =
      if resetCond then vp.β else 0 := by
    by_cases hr : resetCond
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]
      have hcongr : (∑ y : VotingPhase vp.L vp.N d.succ,
          if resetCond ∧ y.1.1.val = 0 ∧ y.1.2.val = 0 then vp.β else 0) =
          ∑ y : VotingPhase vp.L vp.N d.succ,
            if y.1.1.val = 0 ∧ y.1.2.val = 0 then vp.β else 0 :=
        Finset.sum_congr rfl fun y _ ↦ by
          by_cases hy : y.1.1.val = 0 ∧ y.1.2.val = 0
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hr, hy⟩ h,
              ite_eq_left_iff.mpr fun h ↦ absurd hy h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hy,
              ite_eq_right_iff.mpr fun h ↦ absurd h hy]
      rw [hcongr, sum_votingPhase_eq_ite d 0 0 vp.β,
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 0 + 0 ≤ l) h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
      exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hr
  rw [hs_rs]
  have hdiag_eq : votingSublevelDiag vp d x x =
      -((if i + j < l then vp.γ else 0) + (if resetCond then vp.β else 0) +
        (if d.val + 1 < VotingNumLevels vp.L vp.N then vp.μ else 0) +
        (if (d.val = 0 ∧ i = 0 ∧ j = 0) ∨ (0 < d.val ∧ i + j < l) then vp.θ else 0)) := by
    rw [votingSublevelDiag, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rw [hdiag_eq]
  have hpq : vp.p + vp.q = 1 := hvp.2.2.2.2.2.2.1
  by_cases hij : i + j < l
  · have h1 : (i + 1) + j ≤ l := by omega
    have h2 : i + (j + 1) ≤ l := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h,
      ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
      ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
    have hγ : vp.γ * vp.p + vp.γ * vp.q = vp.γ := by
      calc vp.γ * vp.p + vp.γ * vp.q = vp.γ * (vp.p + vp.q) := by ring
        _ = vp.γ := by rw [hpq, mul_one]
    linarith
  · have h1 : ¬ ((i + 1) + j ≤ l) := by omega
    have h2 : ¬ (i + (j + 1) ≤ l) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
      ite_eq_right_iff.mpr fun h ↦ absurd h h1,
      ite_eq_right_iff.mpr fun h ↦ absurd h h2]
    ring

private lemma rowSum_votingQ1_succ {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (m : Fin (VotingNumLevels vp.L vp.N)) (a : VotingPhase vp.L vp.N m.succ) :
    ∑ b : VotingPhase vp.L vp.N m.succ, votingQ1 vp m.succ a b +
      (if hm : m.val + 1 < VotingNumLevels vp.L vp.N then
        ∑ b : VotingPhase vp.L vp.N (⟨m.val + 1, hm⟩ : Fin (VotingNumLevels vp.L vp.N)).succ,
          votingQ0 vp ⟨m.val + 1, hm⟩ a b
      else 0) +
      ∑ b : VotingPhase vp.L vp.N m.castSucc, votingQ2 vp m a b = 0 := by
  have hup : (if hm : m.val + 1 < VotingNumLevels vp.L vp.N then
      ∑ b : VotingPhase vp.L vp.N (⟨m.val + 1, hm⟩ : Fin (VotingNumLevels vp.L vp.N)).succ,
        votingQ0 vp ⟨m.val + 1, hm⟩ a b
      else 0) = if m.val + 1 < VotingNumLevels vp.L vp.N then vp.μ else 0 := by
    by_cases hm : m.val + 1 < VotingNumLevels vp.L vp.N
    · rw [dite_eq_left hm, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
      let d : Fin (3 * (vp.N - vp.L) + 2) := ⟨m.val, by simp [VotingNumLevels] at hm; omega⟩
      have hm_eq : (⟨m.val + 1, hm⟩ : Fin (VotingNumLevels vp.L vp.N)) = d.succ := Fin.ext rfl
      have hcast : m.succ = d.succ.castSucc := Fin.ext rfl
      have hsum : (∑ b : VotingPhase vp.L vp.N d.succ.succ,
          votingQ0 vp d.succ (hcast ▸ a) b) = vp.μ := by
        simp only [votingQ0_succ, sum_votingPhase_eq_ite]
        have hle : (hcast ▸ a).1.1.val + (hcast ▸ a).1.2.val ≤ 3 * vp.L + d.succ.val := by
          have ha2 : a.1.1.val + a.1.2.val ≤ 3 * vp.L + m.val := a.2
          have h1 : (hcast ▸ a).1.1.val = a.1.1.val := by cases hcast; rfl
          have h2 : (hcast ▸ a).1.2.val = a.1.2.val := by cases hcast; rfl
          have h3 : d.succ.val = m.val + 1 := rfl
          omega
        exact ite_eq_left_iff.mpr fun h ↦ absurd hle h
      rw [← hsum]
      cases hm_eq
      cases hcast
      rfl
    · rw [dite_eq_right hm, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
  have hdown : (∑ b : VotingPhase vp.L vp.N m.castSucc, votingQ2 vp m a b) =
      if (m.val = 0 ∧ a.1.1.val = 0 ∧ a.1.2.val = 0) ∨
          (0 < m.val ∧ a.1.1.val + a.1.2.val < 3 * vp.L + m.val) then vp.θ else 0 := by
    induction m using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, true_and, lt_self_iff_false, false_and, or_false]
      by_cases h00 : a.1.1.val = 0 ∧ a.1.2.val = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h00 h]
        have hL : 1 ≤ vp.L := hvp.2.2.2.2.2.2.2.1
        have hcongr : (∑ b : VotingPhase vp.L vp.N (0 : Fin (VotingNumLevels vp.L vp.N)).castSucc,
            votingQ2 vp 0 a b) =
            ∑ b : Fin (3 * vp.L), if b.val = 3 * vp.L - 1 then vp.θ else 0 :=
          Finset.sum_congr rfl fun b _ ↦ by
            rw [votingQ2_zero]
            split_ifs with h1 h2 h3
            · rfl
            · omega
            · omega
            · rfl
        rw [hcongr, sum_fin_ite_val,
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 3 * vp.L - 1 < 3 * vp.L) h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h00]
        exact Finset.sum_eq_zero fun b _ ↦ by
          rw [votingQ2_zero]
          exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ h00
    | succ d₀ =>
      have hd_ne : d₀.succ.val ≠ 0 := by simp
      have hd_pos : 0 < d₀.succ.val := by simp
      simp only [hd_ne, false_and, hd_pos, true_and, false_or, votingQ2_succ]
      change (∑ b : VotingPhase vp.L vp.N d₀.castSucc.succ,
          if b.1.1.val = a.1.1.val ∧ b.1.2.val = a.1.2.val then vp.θ else 0) =
        if a.1.1.val + a.1.2.val < 3 * vp.L + d₀.succ.val then vp.θ else 0
      rw [sum_votingPhase_eq_ite d₀.castSucc]
      by_cases h : a.1.1.val + a.1.2.val ≤ 3 * vp.L + d₀.castSucc.val
      · have h' : a.1.1.val + a.1.2.val < 3 * vp.L + d₀.succ.val := by
          simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢; omega
        rw [ite_eq_left_iff.mpr fun h1 ↦ absurd h h1,
          ite_eq_left_iff.mpr fun h1 ↦ absurd h' h1]
      · have h' : ¬ (a.1.1.val + a.1.2.val < 3 * vp.L + d₀.succ.val) := by
          simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢; omega
        rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 h,
          ite_eq_right_iff.mpr fun h1 ↦ absurd h1 h']
  have hq1 : (∑ b : VotingPhase vp.L vp.N m.succ, votingQ1 vp m.succ a b) =
      ∑ b : VotingPhase vp.L vp.N m.succ, votingSublevelDiag vp m a b := rfl
  rw [hq1, rowSum_votingSublevelDiag hvp m a, hup, hdown]
  ring

/-- `votingGen vp` is a finite-state conservative continuous-time Markov generator. -/
theorem isMarkovGenerator_votingGen {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    (votingGen vp).IsMarkovGenerator := by
  rw [votingGen_def, ProbabilityTheory.isMarkovGenerator_blockTridiagGen_iff]
  refine ⟨isMetzler_votingQ1 hvp, ?_, ?_, rowSum_votingQ1_zero hvp, rowSum_votingQ1_succ hvp⟩
  · intro lvl i j
    induction lvl using Fin.cases with
    | zero =>
      rw [votingQ0_zero]
      split_ifs <;> linarith [hvp.1]
    | succ d₀ =>
      rw [votingQ0_succ]
      split_ifs <;> linarith [hvp.1]
  · intro lvl i j
    induction lvl using Fin.cases with
    | zero =>
      rw [votingQ2_zero]
      split_ifs <;> linarith [hvp.2.1]
    | succ d₀ =>
      rw [votingQ2_succ]
      split_ifs <;> linarith [hvp.2.1]

end MarkovGeneratorProof

section IrreducibilityProof

private abbrev VotingStep (vp : VotingParams) (x y : VotingState vp.L vp.N) : Prop :=
  x ≠ y ∧ 0 < votingGen vp x y

private def preSt (vp : VotingParams) (a : ℕ) (ha : a < 3 * vp.L) :
    VotingState vp.L vp.N :=
  ⟨0, (⟨a, ha⟩ : Fin (3 * vp.L))⟩

private def subSt (vp : VotingParams) (d : ℕ) (hd : d < VotingNumLevels vp.L vp.N)
    (i j : ℕ) (hij : i + j ≤ 3 * vp.L + d) : VotingState vp.L vp.N :=
  ⟨(⟨d, hd⟩ : Fin (VotingNumLevels vp.L vp.N)).succ,
    (⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hij⟩ :
      VotingPhase vp.L vp.N (⟨d, hd⟩ : Fin (VotingNumLevels vp.L vp.N)).succ)⟩

private lemma votingStep_pre_succ {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (a : ℕ) (ha : a + 1 < 3 * vp.L) :
    VotingStep vp (preSt vp a (by omega)) (preSt vp (a + 1) ha) := by
  refine ⟨fun h ↦ by injection h with _ h2; simp at h2, ?_⟩
  let x : VotingPhase vp.L vp.N 0 := ⟨a, by omega⟩
  let y : VotingPhase vp.L vp.N 0 := ⟨a + 1, ha⟩
  change 0 < votingGen vp ⟨0, x⟩ ⟨0, y⟩
  rw [votingGen_def, ProbabilityTheory.blockTridiagGen_diag, votingQ1_zero]
  have hne : x ≠ y := Fin.ext_iff.not.mpr (by simp [x, y])
  have hsucc : y.val = x.val + 1 := rfl
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_left_iff.mpr fun h ↦ absurd hsucc h]
  exact hvp.1

private lemma votingStep_pre_pred {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (a : ℕ) (ha : a + 1 < 3 * vp.L) :
    VotingStep vp (preSt vp (a + 1) ha) (preSt vp a (by omega)) := by
  refine ⟨fun h ↦ by injection h with _ h2; simp at h2, ?_⟩
  let x : VotingPhase vp.L vp.N 0 := ⟨a + 1, ha⟩
  let y : VotingPhase vp.L vp.N 0 := ⟨a, by omega⟩
  change 0 < votingGen vp ⟨0, x⟩ ⟨0, y⟩
  rw [votingGen_def, ProbabilityTheory.blockTridiagGen_diag, votingQ1_zero]
  have hne : x ≠ y := Fin.ext_iff.not.mpr (by simp [x, y])
  have hne1 : ¬ (y.val = x.val + 1) := by dsimp [x, y]; omega
  have hpred : x.val = y.val + 1 := rfl
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
    ite_eq_left_iff.mpr fun h ↦ absurd hpred h]
  exact hvp.2.1

private lemma votingStep_pre_to_sub {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    have hL : 1 ≤ vp.L := hvp.2.2.2.2.2.2.2.1
    VotingStep vp (preSt vp (3 * vp.L - 1) (by omega))
      (subSt vp 0 (by simp [VotingNumLevels]) 0 0 (by simp)) := by
  intro hL
  refine ⟨fun h ↦ absurd (Sigma.mk.inj h).1 (Fin.ext_iff.not.mpr (by simp)), ?_⟩
  let r : Fin (VotingNumLevels vp.L vp.N) := 0
  let a : VotingPhase vp.L vp.N r.castSucc := (⟨3 * vp.L - 1, by omega⟩ : Fin (3 * vp.L))
  let y : VotingPhase vp.L vp.N r.succ := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩
  change 0 < votingGen vp ⟨r.castSucc, a⟩ ⟨r.succ, y⟩
  rw [votingGen_def, ProbabilityTheory.blockTridiagGen_up]
  change 0 < votingQ0 vp 0 a y
  rw [votingQ0_zero, ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.sub_add_cancel (by omega), rfl, rfl⟩ h]
  exact hvp.1

private lemma votingStep_sub_to_pre {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    have hL : 1 ≤ vp.L := hvp.2.2.2.2.2.2.2.1
    VotingStep vp (subSt vp 0 (by simp [VotingNumLevels]) 0 0 (by simp))
      (preSt vp (3 * vp.L - 1) (by omega)) := by
  intro hL
  refine ⟨fun h ↦ absurd (Sigma.mk.inj h).1 (Fin.ext_iff.not.mpr (by simp)), ?_⟩
  let r : Fin (VotingNumLevels vp.L vp.N) := 0
  let x : VotingPhase vp.L vp.N r.succ := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩
  let b : VotingPhase vp.L vp.N r.castSucc := (⟨3 * vp.L - 1, by omega⟩ : Fin (3 * vp.L))
  change 0 < votingGen vp ⟨r.succ, x⟩ ⟨r.castSucc, b⟩
  rw [votingGen_def, ProbabilityTheory.blockTridiagGen_down]
  change 0 < votingQ2 vp 0 x b
  rw [votingQ2_zero, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl, Nat.sub_add_cancel (by omega)⟩ h]
  exact hvp.2.1

private lemma votingStep_level_up {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (d : ℕ) (hd : d + 1 < VotingNumLevels vp.L vp.N) (i j : ℕ) (hij : i + j ≤ 3 * vp.L + d) :
    VotingStep vp (subSt vp d (by omega) i j hij)
      (subSt vp (d + 1) hd i j (by omega)) := by
  refine ⟨fun h ↦ absurd (Sigma.mk.inj h).1 (Fin.ext_iff.not.mpr (by simp)), ?_⟩
  let d₀ : Fin (3 * (vp.N - vp.L) + 2) := ⟨d, by simp [VotingNumLevels] at hd; omega⟩
  have hi1 : i < 3 * vp.L + d + 1 := by omega
  have hj1 : j < 3 * vp.L + d + 1 := by omega
  have hi2 : i < 3 * vp.L + (d + 1) + 1 := by omega
  have hj2 : j < 3 * vp.L + (d + 1) + 1 := by omega
  let x : VotingPhase vp.L vp.N d₀.succ.castSucc := ⟨(⟨i, hi1⟩, ⟨j, hj1⟩), hij⟩
  let y : VotingPhase vp.L vp.N d₀.succ.succ := ⟨(⟨i, hi2⟩, ⟨j, hj2⟩), by simp; omega⟩
  change 0 < votingGen vp ⟨d₀.succ.castSucc, x⟩ ⟨d₀.succ.succ, y⟩
  rw [votingGen_def, ProbabilityTheory.blockTridiagGen_up, votingQ0_succ,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h]
  exact hvp.1

private lemma votingStep_level_down {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (d : ℕ) (hd : d + 1 < VotingNumLevels vp.L vp.N) (i j : ℕ) (hij : i + j ≤ 3 * vp.L + d) :
    VotingStep vp (subSt vp (d + 1) hd i j (by omega))
      (subSt vp d (by omega) i j hij) := by
  refine ⟨fun h ↦ absurd (Sigma.mk.inj h).1 (Fin.ext_iff.not.mpr (by simp)), ?_⟩
  let d₀ : Fin (3 * (vp.N - vp.L) + 2) := ⟨d, by simp [VotingNumLevels] at hd; omega⟩
  have hi1 : i < 3 * vp.L + (d + 1) + 1 := by omega
  have hj1 : j < 3 * vp.L + (d + 1) + 1 := by omega
  have hi2 : i < 3 * vp.L + d + 1 := by omega
  have hj2 : j < 3 * vp.L + d + 1 := by omega
  let x : VotingPhase vp.L vp.N d₀.succ.succ := ⟨(⟨i, hi1⟩, ⟨j, hj1⟩), by simp; omega⟩
  let y : VotingPhase vp.L vp.N d₀.succ.castSucc := ⟨(⟨i, hi2⟩, ⟨j, hj2⟩), hij⟩
  change 0 < votingGen vp ⟨d₀.succ.succ, x⟩ ⟨d₀.succ.castSucc, y⟩
  rw [votingGen_def, ProbabilityTheory.blockTridiagGen_down, votingQ2_succ,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h]
  exact hvp.2.1

private lemma votingStep_approve {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (d : ℕ) (hd : d < VotingNumLevels vp.L vp.N) (i j : ℕ) (hij : i + 1 + j ≤ 3 * vp.L + d) :
    VotingStep vp (subSt vp d hd i j (by omega)) (subSt vp d hd (i + 1) j hij) := by
  let d' : Fin (VotingNumLevels vp.L vp.N) := ⟨d, hd⟩
  have hi1 : i < 3 * vp.L + d + 1 := by omega
  have hj1 : j < 3 * vp.L + d + 1 := by omega
  have hi2 : i + 1 < 3 * vp.L + d + 1 := by omega
  let x : VotingPhase vp.L vp.N d'.succ := ⟨(⟨i, hi1⟩, ⟨j, hj1⟩), by simp; omega⟩
  let y : VotingPhase vp.L vp.N d'.succ := ⟨(⟨i + 1, hi2⟩, ⟨j, hj1⟩), hij⟩
  have hxy : x ≠ y := fun h ↦ by have := congrArg (fun z ↦ z.1.1.val) h; simp [x, y] at this
  change VotingStep vp ⟨d'.succ, x⟩ ⟨d'.succ, y⟩
  refine ⟨fun h ↦ hxy (eq_of_heq (Sigma.mk.inj h).2), ?_⟩
  rw [votingGen_def, ProbabilityTheory.blockTridiagGen_diag, votingQ1_succ, votingSublevelDiag,
    ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
  have hp : 0 < vp.γ * vp.p := mul_pos hvp.2.2.1 hvp.2.2.2.2.1
  have hq : 0 ≤ vp.γ * vp.q := mul_nonneg hvp.2.2.1.le hvp.2.2.2.2.2.1.le
  have hβ : 0 ≤ vp.β := hvp.2.2.2.1.le
  have h1 : y.1.1.val = x.1.1.val + 1 ∧ y.1.2.val = x.1.2.val := ⟨rfl, rfl⟩
  have h2 : ¬ (y.1.1.val = x.1.1.val ∧ y.1.2.val = x.1.2.val + 1) := by
    intro h; have := h.1; dsimp [x, y] at this; omega
  have h3 : ¬ (((x.1.1.val ≠ 0 ∨ x.1.2.val ≠ 0) ∧
      (mThreshold (3 * vp.L + d'.val) ≤ x.1.1.val ∨ kThreshold (3 * vp.L + d'.val) ≤ x.1.2.val)) ∧
      y.1.1.val = 0 ∧ y.1.2.val = 0) := by
    rintro ⟨-, h0, -⟩; dsimp [y] at h0; omega
  rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2,
    ite_eq_right_iff.mpr fun h ↦ absurd h h3]
  linarith

private lemma votingStep_refuse {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (d : ℕ) (hd : d < VotingNumLevels vp.L vp.N) (i j : ℕ) (hij : i + (j + 1) ≤ 3 * vp.L + d) :
    VotingStep vp (subSt vp d hd i j (by omega)) (subSt vp d hd i (j + 1) hij) := by
  let d' : Fin (VotingNumLevels vp.L vp.N) := ⟨d, hd⟩
  have hi1 : i < 3 * vp.L + d + 1 := by omega
  have hj1 : j < 3 * vp.L + d + 1 := by omega
  have hj2 : j + 1 < 3 * vp.L + d + 1 := by omega
  let x : VotingPhase vp.L vp.N d'.succ := ⟨(⟨i, hi1⟩, ⟨j, hj1⟩), by simp; omega⟩
  let y : VotingPhase vp.L vp.N d'.succ := ⟨(⟨i, hi1⟩, ⟨j + 1, hj2⟩), hij⟩
  have hxy : x ≠ y := fun h ↦ by have := congrArg (fun z ↦ z.1.2.val) h; simp [x, y] at this
  change VotingStep vp ⟨d'.succ, x⟩ ⟨d'.succ, y⟩
  refine ⟨fun h ↦ hxy (eq_of_heq (Sigma.mk.inj h).2), ?_⟩
  rw [votingGen_def, ProbabilityTheory.blockTridiagGen_diag, votingQ1_succ, votingSublevelDiag,
    ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
  have hp : 0 ≤ vp.γ * vp.p := mul_nonneg hvp.2.2.1.le hvp.2.2.2.2.1.le
  have hq : 0 < vp.γ * vp.q := mul_pos hvp.2.2.1 hvp.2.2.2.2.2.1
  have hβ : 0 ≤ vp.β := hvp.2.2.2.1.le
  have h1 : ¬ (y.1.1.val = x.1.1.val + 1 ∧ y.1.2.val = x.1.2.val) := by
    intro h; have := h.2; dsimp [x, y] at this; omega
  have h2 : y.1.1.val = x.1.1.val ∧ y.1.2.val = x.1.2.val + 1 := ⟨rfl, rfl⟩
  have h3 : ¬ (((x.1.1.val ≠ 0 ∨ x.1.2.val ≠ 0) ∧
      (mThreshold (3 * vp.L + d'.val) ≤ x.1.1.val ∨ kThreshold (3 * vp.L + d'.val) ≤ x.1.2.val)) ∧
      y.1.1.val = 0 ∧ y.1.2.val = 0) := by
    rintro ⟨-, -, h0⟩; dsimp [y] at h0; omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
    ite_eq_right_iff.mpr fun h ↦ absurd h h3]
  linarith

private lemma votingStep_reset {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (d : ℕ) (hd : d < VotingNumLevels vp.L vp.N) (i j : ℕ) (hij : i + j ≤ 3 * vp.L + d)
    (hne0 : i ≠ 0 ∨ j ≠ 0) (hthr : mThreshold (3 * vp.L + d) ≤ i ∨ kThreshold (3 * vp.L + d) ≤ j) :
    VotingStep vp (subSt vp d hd i j hij) (subSt vp d hd 0 0 (by simp)) := by
  let d' : Fin (VotingNumLevels vp.L vp.N) := ⟨d, hd⟩
  have hi1 : i < 3 * vp.L + d + 1 := by omega
  have hj1 : j < 3 * vp.L + d + 1 := by omega
  have h0 : 0 < 3 * vp.L + d + 1 := by omega
  let x : VotingPhase vp.L vp.N d'.succ := ⟨(⟨i, hi1⟩, ⟨j, hj1⟩), hij⟩
  let y : VotingPhase vp.L vp.N d'.succ := ⟨(⟨0, h0⟩, ⟨0, h0⟩), by simp⟩
  have hxy : x ≠ y := by
    intro h
    rcases hne0 with h1 | h2
    · exact h1 (congrArg (fun z ↦ z.1.1.val) h)
    · exact h2 (congrArg (fun z ↦ z.1.2.val) h)
  change VotingStep vp ⟨d'.succ, x⟩ ⟨d'.succ, y⟩
  refine ⟨fun h ↦ hxy (eq_of_heq (Sigma.mk.inj h).2), ?_⟩
  rw [votingGen_def, ProbabilityTheory.blockTridiagGen_diag, votingQ1_succ, votingSublevelDiag,
    ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
  have hp : 0 ≤ vp.γ * vp.p := mul_nonneg hvp.2.2.1.le hvp.2.2.2.2.1.le
  have hq : 0 ≤ vp.γ * vp.q := mul_nonneg hvp.2.2.1.le hvp.2.2.2.2.2.1.le
  have hβ : 0 < vp.β := hvp.2.2.2.1
  have h1 : ¬ (y.1.1.val = x.1.1.val + 1 ∧ y.1.2.val = x.1.2.val) := by
    intro h; have := h.1; dsimp [x, y] at this; omega
  have h2 : ¬ (y.1.1.val = x.1.1.val ∧ y.1.2.val = x.1.2.val + 1) := by
    intro h; have := h.2; dsimp [x, y] at this; omega
  have h3 : ((x.1.1.val ≠ 0 ∨ x.1.2.val ≠ 0) ∧
      (mThreshold (3 * vp.L + d'.val) ≤ x.1.1.val ∨ kThreshold (3 * vp.L + d'.val) ≤ x.1.2.val)) ∧
      y.1.1.val = 0 ∧ y.1.2.val = 0 := ⟨⟨hne0, hthr⟩, rfl, rfl⟩
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2,
    ite_eq_left_iff.mpr fun h ↦ absurd h3 h]
  linarith

private lemma reaches_pre_of_zero {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (a : ℕ) (ha : a < 3 * vp.L) :
    Relation.ReflTransGen (VotingStep vp)
      (preSt vp 0 (by have := hvp.2.2.2.2.2.2.2.1; omega)) (preSt vp a ha) := by
  induction a with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih => exact Relation.ReflTransGen.tail (ih (by omega)) (votingStep_pre_succ hvp k ha)

private lemma reaches_zero_of_pre {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (a : ℕ) (ha : a < 3 * vp.L) :
    Relation.ReflTransGen (VotingStep vp)
      (preSt vp a ha) (preSt vp 0 (by have := hvp.2.2.2.2.2.2.2.1; omega)) := by
  induction a with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih => exact Relation.ReflTransGen.head (votingStep_pre_pred hvp k ha) (ih (by omega))

private lemma reaches_level_origin_of_zero {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (d : ℕ) (hd : d < VotingNumLevels vp.L vp.N) :
    Relation.ReflTransGen (VotingStep vp)
      (preSt vp 0 (by have := hvp.2.2.2.2.2.2.2.1; omega))
      (subSt vp d hd 0 0 (by simp)) := by
  have hL : 1 ≤ vp.L := hvp.2.2.2.2.2.2.2.1
  induction d with
  | zero =>
    exact Relation.ReflTransGen.tail
      (reaches_pre_of_zero hvp (3 * vp.L - 1) (by omega)) (votingStep_pre_to_sub hvp)
  | succ k ih =>
    exact Relation.ReflTransGen.tail (ih (by omega)) (votingStep_level_up hvp k hd 0 0 (by simp))

private lemma reaches_zero_of_level_origin {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (d : ℕ) (hd : d < VotingNumLevels vp.L vp.N) :
    Relation.ReflTransGen (VotingStep vp)
      (subSt vp d hd 0 0 (by simp))
      (preSt vp 0 (by have := hvp.2.2.2.2.2.2.2.1; omega)) := by
  have hL : 1 ≤ vp.L := hvp.2.2.2.2.2.2.2.1
  induction d with
  | zero =>
    exact Relation.ReflTransGen.head
      (votingStep_sub_to_pre hvp) (reaches_zero_of_pre hvp (3 * vp.L - 1) (by omega))
  | succ k ih =>
    exact Relation.ReflTransGen.head (votingStep_level_down hvp k hd 0 0 (by simp)) (ih (by omega))

private lemma reaches_in_level_of_origin {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (d : ℕ) (hd : d < VotingNumLevels vp.L vp.N) (i j : ℕ) (hij : i + j ≤ 3 * vp.L + d) :
    Relation.ReflTransGen (VotingStep vp)
      (subSt vp d hd 0 0 (by simp)) (subSt vp d hd i j hij) := by
  have h1 : ∀ i' : ℕ, (hi' : i' ≤ 3 * vp.L + d) →
      Relation.ReflTransGen (VotingStep vp)
        (subSt vp d hd 0 0 (by simp)) (subSt vp d hd i' 0 (by omega)) := by
    intro i' hi'
    induction i' with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      exact Relation.ReflTransGen.tail (ih (by omega)) (votingStep_approve hvp d hd k 0 (by omega))
  have h2 : ∀ j' : ℕ, (hj' : i + j' ≤ 3 * vp.L + d) →
      Relation.ReflTransGen (VotingStep vp)
        (subSt vp d hd i 0 (by omega)) (subSt vp d hd i j' hj') := by
    intro j' hj'
    induction j' with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      exact Relation.ReflTransGen.tail (ih (by omega)) (votingStep_refuse hvp d hd i k (by omega))
  exact Relation.ReflTransGen.trans (h1 i (by omega)) (h2 j hij)

private lemma reaches_origin_of_in_level {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (d : ℕ) (hd : d < VotingNumLevels vp.L vp.N) (i j : ℕ) (hij : i + j ≤ 3 * vp.L + d) :
    Relation.ReflTransGen (VotingStep vp)
      (subSt vp d hd i j hij) (subSt vp d hd 0 0 (by simp)) := by
  have hL : 1 ≤ vp.L := hvp.2.2.2.2.2.2.2.1
  set l := 3 * vp.L + d
  have hm_pos : 0 < mThreshold l := by rw [mThreshold]; omega
  have hk_pos : 0 < kThreshold l := by rw [kThreshold]; omega
  by_cases hthr : mThreshold l ≤ i ∨ kThreshold l ≤ j
  · have hne0 : i ≠ 0 ∨ j ≠ 0 := by rcases hthr with hm | hk <;> omega
    exact Relation.ReflTransGen.single (votingStep_reset hvp d hd i j hij hne0 hthr)
  · push Not at hthr
    have hsum_m : mThreshold l + j ≤ l := by have := mThreshold_add_kThreshold l; omega
    have hwalk : ∀ t : ℕ, (ht : i + t ≤ mThreshold l) →
        Relation.ReflTransGen (VotingStep vp)
          (subSt vp d hd i j hij) (subSt vp d hd (i + t) j (by omega)) := by
      intro t ht
      induction t with
      | zero => exact Relation.ReflTransGen.refl
      | succ s ih =>
        exact Relation.ReflTransGen.tail (ih (by omega))
          (votingStep_approve hvp d hd (i + s) j (by omega))
    have hreach_m := hwalk (mThreshold l - i) (by omega)
    have him : i + (mThreshold l - i) = mThreshold l := Nat.add_sub_cancel' hthr.1.le
    have hsub_eq : subSt vp d hd (i + (mThreshold l - i)) j (by omega) =
        subSt vp d hd (mThreshold l) j hsum_m := by
      simp only [him]
    rw [hsub_eq] at hreach_m
    exact Relation.ReflTransGen.tail hreach_m
      (votingStep_reset hvp d hd (mThreshold l) j hsum_m (Or.inl hm_pos.ne') (Or.inl le_rfl))

/-- `votingGen vp` is block-irreducible whenever `IsValidVotingParams vp` holds. -/
theorem isBlockIrreducible_votingGen {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    (votingGen vp).IsBlockIrreducible := by
  have _ : Nonempty (VotingState vp.L vp.N) :=
    ⟨preSt vp 0 (by have := hvp.2.2.2.2.2.2.2.1; omega)⟩
  rw [← Matrix.isBlockIrreducible_neg_iff]
  have hZ : (-votingGen vp).IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro x y hxy
    simp only [Matrix.neg_apply, neg_nonpos]
    exact (isMarkovGenerator_votingGen hvp).offDiag hxy
  rw [hZ.isBlockIrreducible_iff_forall_reflTransGen_neg]
  have hstep_eq : (fun a b : VotingState vp.L vp.N ↦ a ≠ b ∧ 0 < (- -votingGen vp) a b) =
      VotingStep vp := by ext a b; simp [VotingStep]
  rw [hstep_eq]
  let s₀ := preSt vp 0 (by have := hvp.2.2.2.2.2.2.2.1; omega)
  have hfrom : ∀ y : VotingState vp.L vp.N, Relation.ReflTransGen (VotingStep vp) s₀ y := by
    rintro ⟨⟨_ | d, hd⟩, y⟩
    · change Relation.ReflTransGen (VotingStep vp) s₀ (preSt vp y.val y.isLt)
      exact reaches_pre_of_zero hvp y.val y.isLt
    · let d' : Fin (VotingNumLevels vp.L vp.N) := ⟨d, Nat.lt_of_succ_lt_succ hd⟩
      change Relation.ReflTransGen (VotingStep vp) s₀
        (subSt vp d'.val d'.isLt y.1.1.val y.1.2.val y.2)
      exact Relation.ReflTransGen.trans (reaches_level_origin_of_zero hvp d'.val d'.isLt)
        (reaches_in_level_of_origin hvp d'.val d'.isLt y.1.1.val y.1.2.val y.2)
  have hto : ∀ x : VotingState vp.L vp.N, Relation.ReflTransGen (VotingStep vp) x s₀ := by
    rintro ⟨⟨_ | d, hd⟩, x⟩
    · change Relation.ReflTransGen (VotingStep vp) (preSt vp x.val x.isLt) s₀
      exact reaches_zero_of_pre hvp x.val x.isLt
    · let d' : Fin (VotingNumLevels vp.L vp.N) := ⟨d, Nat.lt_of_succ_lt_succ hd⟩
      change Relation.ReflTransGen (VotingStep vp)
        (subSt vp d'.val d'.isLt x.1.1.val x.1.2.val x.2) s₀
      exact Relation.ReflTransGen.trans
        (reaches_origin_of_in_level hvp d'.val d'.isLt x.1.1.val x.1.2.val x.2)
        (reaches_zero_of_level_origin hvp d'.val d'.isLt)
  intro x y
  exact Relation.ReflTransGen.trans (hto x) (hfrom y)

end IrreducibilityProof

end Papers.arxiv_2210_14003
