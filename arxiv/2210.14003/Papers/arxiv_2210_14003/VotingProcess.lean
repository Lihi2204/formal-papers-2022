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

public import PaperLib.Probability.Queueing.BlockTridiagonalStationary
public import Papers.arxiv_2210_14003.Model

/-!
# Dynamic PBFT Voting Process: RG-Factorization, Theorem 1, Performance Measures, and Alg. 1

Formalizes Section 4 and Section 6 Algorithm 1 of Chang, Li, Wang, and Song
(`arXiv:2210.14003v1`):
* UL-type RG-measures `votingU`, `votingR`, `votingG` (`U_k`, `R_k`, `G_k`),
  censored level-`0` stationary vector `votingCensoredVec` (`v₀`), normalizing constant
  `votingRegConst` (`φ`), and stationary distribution `votingStationaryVec` (`π`).
* Theorem 1 (`\label{the1,e12}`, repaired Eq. (12)): `votingStationaryVec_zero`,
  `votingStationaryVec_level_3L`, `votingStationaryVec_level_succ`
  (`π_k = φ v₀ R₀ R_{3L} ⋯ R_{k-1}`), strict positivity, global balance `π ᵥ* Q = 0`,
  normalization `∑ x, π x = 1`, and uniqueness `existsUnique_votingStationaryVec`.
* Section 4.2 performance measures: `blockApprovalProb` (`ζ₁`), `orphanRollbackProb` (`ζ₂`),
  `votingCompleteProb` (`A = ζ₁ + ζ₂`), `votingInactiveProb` (`B = π₀ e`),
  `votingIncompleteProb` (`C = 1 - A - B`), `blockPegRate` (`r₁ = β ζ₁`, Eq. (13)),
  `orphanRollbackRate` (`r₂ = β ζ₂`, Eq. (14)), and strict positivity of `ζ₁, ζ₂, r₁, r₂, A, B, C`.
* Algorithm 1: `alg1ComputeRates` and `alg1ComputeRates_eq`.
-/

public section

namespace Papers.arxiv_2210_14003

open Finset Matrix ProbabilityTheory

section RGMeasuresAndTheorem1

/-- Backward UL-type `U`-measure blocks `U_k` for the voting QBD generator (Eqs. (6)-(8)). -/
noncomputable def votingU (vp : VotingParams)
    (lvl : Fin (VotingNumLevels vp.L vp.N + 1)) :
    Matrix (VotingPhase vp.L vp.N lvl) (VotingPhase vp.L vp.N lvl) ℝ :=
  rgU (votingQ1 vp) (votingQ0 vp) (votingQ2 vp) lvl

/-- UL-type `R`-measure blocks `R_0, R_{3L}, ..., R_{3N+1}` (Eqs. (9)-(10)). -/
noncomputable def votingR (vp : VotingParams)
    (lvl : Fin (VotingNumLevels vp.L vp.N)) :
    Matrix (VotingPhase vp.L vp.N lvl.castSucc) (VotingPhase vp.L vp.N lvl.succ) ℝ :=
  rgR (votingQ1 vp) (votingQ0 vp) (votingQ2 vp) lvl

/-- UL-type `G`-measure blocks `G_{3L}, ..., G_{3N+2}` (Eq. (11)). -/
noncomputable def votingG (vp : VotingParams)
    (lvl : Fin (VotingNumLevels vp.L vp.N)) :
    Matrix (VotingPhase vp.L vp.N lvl.succ) (VotingPhase vp.L vp.N lvl.castSucc) ℝ :=
  rgG (votingQ1 vp) (votingQ0 vp) (votingQ2 vp) lvl

/-- UL-type `RG`-factorization `Q = (I - R_U) U_D (I - G_L)` of `votingGen vp`. -/
theorem votingGen_eq_rg_factorization {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    votingGen vp =
      ((1 : Matrix (VotingState vp.L vp.N) (VotingState vp.L vp.N) ℝ) -
        rgUpperR (votingQ1 vp) (votingQ0 vp) (votingQ2 vp)) *
      rgDiagU (votingQ1 vp) (votingQ0 vp) (votingQ2 vp) *
      ((1 : Matrix (VotingState vp.L vp.N) (VotingState vp.L vp.N) ℝ) -
        rgLowerG (votingQ1 vp) (votingQ0 vp) (votingQ2 vp)) :=
  blockTridiagGen_eq_rg_factorization_of_isMarkovGenerator
    (votingQ1 vp) (votingQ0 vp) (votingQ2 vp)
    (isMarkovGenerator_votingGen hvp) (isBlockIrreducible_votingGen hvp)
    (nonempty_votingPhase_zero hvp)

/-- Stationary probability vector `v₀` of the level-`0` censored Markov generator `U₀`. -/
noncomputable def votingCensoredVec {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    VotingPhase vp.L vp.N (0 : Fin (VotingNumLevels vp.L vp.N + 1)) → ℝ :=
  rgCensoredVec (isMarkovGenerator_votingGen hvp) (isBlockIrreducible_votingGen hvp)
    (nonempty_votingPhase_zero hvp)

/-- Regularization constant `φ = (∑ x, ν(x))⁻¹` normalizing the stationary distribution
(Theorem 1). -/
noncomputable def votingRegConst {vp : VotingParams} (hvp : IsValidVotingParams vp) : ℝ :=
  (rgRegConst (isMarkovGenerator_votingGen hvp) (isBlockIrreducible_votingGen hvp)
    (nonempty_votingPhase_zero hvp))⁻¹

/-- Stationary probability vector `π` of `votingGen vp` (Theorem 1). -/
noncomputable def votingStationaryVec {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    VotingState vp.L vp.N → ℝ :=
  rgStationaryVec (isMarkovGenerator_votingGen hvp) (isBlockIrreducible_votingGen hvp)
    (nonempty_votingPhase_zero hvp)

/-- Strict positivity `0 < φ` of the regularization constant `votingRegConst`. -/
theorem votingRegConst_pos {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    0 < votingRegConst hvp :=
  inv_pos.mpr (rgRegConst_pos (isMarkovGenerator_votingGen hvp)
    (isBlockIrreducible_votingGen hvp) (nonempty_votingPhase_zero hvp))

/-- Theorem 1 (`\label{the1}`, Eq. (12a)): `π₀ = φ v₀`. -/
theorem votingStationaryVec_zero {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (a : VotingPhase vp.L vp.N (0 : Fin (VotingNumLevels vp.L vp.N + 1))) :
    votingStationaryVec hvp ⟨0, a⟩ = votingRegConst hvp * votingCensoredVec hvp a :=
  rgStationaryVec_zero (isMarkovGenerator_votingGen hvp) (isBlockIrreducible_votingGen hvp)
    (nonempty_votingPhase_zero hvp) a

/-- Theorem 1 (`\label{the1}`, Eq. (12b)): `π_{3L} = φ v₀ R₀`. -/
theorem votingStationaryVec_level_3L {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (b : VotingPhase vp.L vp.N (0 : Fin (VotingNumLevels vp.L vp.N)).succ) :
    votingStationaryVec hvp ⟨(0 : Fin (VotingNumLevels vp.L vp.N)).succ, b⟩ =
      ∑ a : VotingPhase vp.L vp.N 0,
        (votingRegConst hvp * votingCensoredVec hvp a) * votingR vp 0 a b := by
  have h := rgStationaryVec_succ (hQ := isMarkovGenerator_votingGen hvp)
    (hirr := isBlockIrreducible_votingGen hvp) (hne0 := nonempty_votingPhase_zero hvp) 0 b
  refine h.trans (Finset.sum_congr rfl fun a _ ↦ ?_)
  have hz : rgStationaryVec (hQ := isMarkovGenerator_votingGen hvp)
      (hirr := isBlockIrreducible_votingGen hvp) (hne0 := nonempty_votingPhase_zero hvp)
      ⟨(0 : Fin (VotingNumLevels vp.L vp.N)).castSucc, a⟩ =
      votingRegConst hvp * votingCensoredVec hvp a :=
    votingStationaryVec_zero hvp a
  rw [hz]
  rfl

/-- Theorem 1 (`\label{the1}`, repaired Eq. (12c)): `π_{k+1} = π_k R_k`
(i.e. `π_k = φ v₀ R₀ R_{3L} ⋯ R_{k-1}` for `3L + 1 ≤ k ≤ 3N + 2`). -/
theorem votingStationaryVec_level_succ {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (lvl : Fin (VotingNumLevels vp.L vp.N)) (b : VotingPhase vp.L vp.N lvl.succ) :
    votingStationaryVec hvp ⟨lvl.succ, b⟩ =
      ∑ a : VotingPhase vp.L vp.N lvl.castSucc,
        votingStationaryVec hvp ⟨lvl.castSucc, a⟩ * votingR vp lvl a b :=
  rgStationaryVec_succ (isMarkovGenerator_votingGen hvp) (isBlockIrreducible_votingGen hvp)
    (nonempty_votingPhase_zero hvp) lvl b

/-- Entrywise strict positivity `0 < π(x)` of `votingStationaryVec` on all of `VotingState`. -/
theorem votingStationaryVec_pos {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (x : VotingState vp.L vp.N) : 0 < votingStationaryVec hvp x :=
  rgStationaryVec_pos (isMarkovGenerator_votingGen hvp) (isBlockIrreducible_votingGen hvp)
    (nonempty_votingPhase_zero hvp) x

/-- Entrywise nonnegativity `0 ≤ π(x)` of `votingStationaryVec`. -/
theorem votingStationaryVec_nonneg {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (x : VotingState vp.L vp.N) : 0 ≤ votingStationaryVec hvp x :=
  (votingStationaryVec_pos hvp x).le

/-- Global balance equation `π ᵥ* Q = 0` for `votingStationaryVec`. -/
theorem votingStationaryVec_vecMul_eq_zero {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    votingStationaryVec hvp ᵥ* votingGen vp = 0 :=
  rgStationaryVec_vecMul (isMarkovGenerator_votingGen hvp) (isBlockIrreducible_votingGen hvp)
    (nonempty_votingPhase_zero hvp)

/-- Probability normalization `∑ x, π(x) = 1` for `votingStationaryVec` (Theorem 1). -/
theorem sum_votingStationaryVec_eq_one {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    ∑ x : VotingState vp.L vp.N, votingStationaryVec hvp x = 1 :=
  sum_rgStationaryVec (isMarkovGenerator_votingGen hvp) (isBlockIrreducible_votingGen hvp)
    (nonempty_votingPhase_zero hvp)

/-- Existence and uniqueness of the strictly positive stationary probability vector of
`votingGen`. -/
theorem existsUnique_votingStationaryVec {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    ∃! π : VotingState vp.L vp.N → ℝ,
      ((∀ x, 0 < π x) ∧ π ᵥ* votingGen vp = 0 ∧ ∑ x, π x = 1) ∧
        ∀ w : VotingState vp.L vp.N → ℝ,
          w ᵥ* votingGen vp = 0 → w = (∑ x, w x) • π :=
  existsUnique_stationaryVec_blockTridiagGen (isMarkovGenerator_votingGen hvp)
    (isBlockIrreducible_votingGen hvp)

end RGMeasuresAndTheorem1

section PerformanceMeasures

private def isBlockApprovalState (L N : ℕ) (d : Fin (VotingNumLevels L N))
    (x : VotingPhase L N d.succ) : Bool :=
  decide (mThreshold (3 * L + d.val) ≤ x.1.1.val)

private def isOrphanRollbackState (L N : ℕ) (d : Fin (VotingNumLevels L N))
    (x : VotingPhase L N d.succ) : Bool :=
  decide (x.1.1.val < mThreshold (3 * L + d.val) ∧ kThreshold (3 * L + d.val) ≤ x.1.2.val)

private def isIncompleteVotingState (L N : ℕ) (d : Fin (VotingNumLevels L N))
    (x : VotingPhase L N d.succ) : Bool :=
  decide (x.1.1.val < mThreshold (3 * L + d.val) ∧ x.1.2.val < kThreshold (3 * L + d.val))

private lemma votingPhase_succ_trichotomy (L N : ℕ) (d : Fin (VotingNumLevels L N))
    (x : VotingPhase L N d.succ) :
    (isBlockApprovalState L N d x = true ∧
      isOrphanRollbackState L N d x = false ∧
      isIncompleteVotingState L N d x = false) ∨
    (isBlockApprovalState L N d x = false ∧
      isOrphanRollbackState L N d x = true ∧
      isIncompleteVotingState L N d x = false) ∨
    (isBlockApprovalState L N d x = false ∧
      isOrphanRollbackState L N d x = false ∧
      isIncompleteVotingState L N d x = true) := by
  simp only [isBlockApprovalState, isOrphanRollbackState, isIncompleteVotingState,
    decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-- Stationary probability `ζ₁` that a transaction package becomes a pegged block
(Section 4.2(a)). -/
noncomputable def blockApprovalProb {vp : VotingParams} (hvp : IsValidVotingParams vp) : ℝ :=
  ∑ d : Fin (VotingNumLevels vp.L vp.N),
    ∑ x : VotingPhase vp.L vp.N d.succ,
      if isBlockApprovalState vp.L vp.N d x then votingStationaryVec hvp ⟨d.succ, x⟩ else 0

/-- Stationary probability `ζ₂` that a transaction package becomes an orphan block and rolls back
(Section 4.2(b)). -/
noncomputable def orphanRollbackProb {vp : VotingParams} (hvp : IsValidVotingParams vp) : ℝ :=
  ∑ d : Fin (VotingNumLevels vp.L vp.N),
    ∑ x : VotingPhase vp.L vp.N d.succ,
      if isOrphanRollbackState vp.L vp.N d x then votingStationaryVec hvp ⟨d.succ, x⟩ else 0

/-- Stationary probability `𝐀 = ζ₁ + ζ₂` that the dynamic PBFT system completes voting
(Section 4.2(c)(i)). -/
@[expose] noncomputable def votingCompleteProb {vp : VotingParams}
    (hvp : IsValidVotingParams vp) : ℝ :=
  blockApprovalProb hvp + orphanRollbackProb hvp

/-- Stationary probability `𝐁 = π₀ e` that the dynamic PBFT system cannot perform voting
(Section 4.2(c)(ii)). -/
@[expose] noncomputable def votingInactiveProb {vp : VotingParams}
    (hvp : IsValidVotingParams vp) : ℝ :=
  ∑ a : VotingPhase vp.L vp.N (0 : Fin (VotingNumLevels vp.L vp.N + 1)),
    votingStationaryVec hvp ⟨0, a⟩

/-- Stationary probability `𝐂 = 1 - 𝐀 - 𝐁` that the system is in active incomplete voting
(Section 4.2(c)(iii)). -/
@[expose] noncomputable def votingIncompleteProb {vp : VotingParams}
    (hvp : IsValidVotingParams vp) : ℝ :=
  1 - votingCompleteProb hvp - votingInactiveProb hvp

/-- Stationary rate `r₁ = β ζ₁` at which blocks are pegged onto the blockchain (Eq. (13)). -/
@[expose] noncomputable def blockPegRate {vp : VotingParams} (hvp : IsValidVotingParams vp) : ℝ :=
  vp.β * blockApprovalProb hvp

/-- Stationary rate `r₂ = β ζ₂` at which orphan blocks are rolled back to the pool (Eq. (14)). -/
@[expose] noncomputable def orphanRollbackRate {vp : VotingParams}
    (hvp : IsValidVotingParams vp) : ℝ :=
  vp.β * orphanRollbackProb hvp

theorem blockPegRate_eq {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    blockPegRate hvp = vp.β * blockApprovalProb hvp :=
  rfl

theorem orphanRollbackRate_eq {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    orphanRollbackRate hvp = vp.β * orphanRollbackProb hvp :=
  rfl

/-- Total probability identity `𝐀 + 𝐁 + 𝐂 = 1`. -/
theorem votingCompleteProb_add_inactive_add_incomplete {vp : VotingParams}
    (hvp : IsValidVotingParams vp) :
    votingCompleteProb hvp + votingInactiveProb hvp + votingIncompleteProb hvp = 1 := by
  simp only [votingIncompleteProb]
  ring

private noncomputable def votingIncompleteSum {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    ℝ :=
  ∑ d : Fin (VotingNumLevels vp.L vp.N),
    ∑ x : VotingPhase vp.L vp.N d.succ,
      if isIncompleteVotingState vp.L vp.N d x then votingStationaryVec hvp ⟨d.succ, x⟩ else 0

private lemma votingIncompleteProb_eq_sum {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    votingIncompleteProb hvp = votingIncompleteSum hvp := by
  have htot := sum_votingStationaryVec_eq_one hvp
  rw [Fintype.sum_sigma, Fin.sum_univ_succ] at htot
  have hpart : ∀ (d : Fin (VotingNumLevels vp.L vp.N)) (x : VotingPhase vp.L vp.N d.succ),
      (if isBlockApprovalState vp.L vp.N d x then votingStationaryVec hvp ⟨d.succ, x⟩ else 0) +
      (if isOrphanRollbackState vp.L vp.N d x then votingStationaryVec hvp ⟨d.succ, x⟩ else 0) +
      (if isIncompleteVotingState vp.L vp.N d x then votingStationaryVec hvp ⟨d.succ, x⟩ else 0) =
      votingStationaryVec hvp ⟨d.succ, x⟩ := by
    intro d x
    rcases votingPhase_succ_trichotomy vp.L vp.N d x with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      simp [h1, h2, h3]
  have hsum_succ :
      (∑ d : Fin (VotingNumLevels vp.L vp.N),
        ∑ x : VotingPhase vp.L vp.N d.succ, votingStationaryVec hvp ⟨d.succ, x⟩) =
      blockApprovalProb hvp + orphanRollbackProb hvp + votingIncompleteSum hvp := by
    simp_rw [blockApprovalProb, orphanRollbackProb, votingIncompleteSum,
      ← Finset.sum_add_distrib, hpart]
  have hB : (∑ a : VotingPhase vp.L vp.N 0, votingStationaryVec hvp ⟨0, a⟩) =
      votingInactiveProb hvp := rfl
  rw [hB, hsum_succ] at htot
  simp only [votingIncompleteProb, votingCompleteProb]
  linarith

/-- Strict positivity `0 < ζ₁` of the block-approval probability `blockApprovalProb`. -/
theorem blockApprovalProb_pos {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    0 < blockApprovalProb hvp := by
  have hL : 1 ≤ vp.L := hvp.2.2.2.2.2.2.2.1
  let d₀ : Fin (VotingNumLevels vp.L vp.N) := 0
  have hd₀ : d₀.val = 0 := rfl
  have hm_le : mThreshold (3 * vp.L + d₀.val) ≤ 3 * vp.L + d₀.val := by
    rw [hd₀, add_zero, mThreshold_three_mul]; omega
  have hm_lt : mThreshold (3 * vp.L + d₀.val) < 3 * vp.L + d₀.val + 1 := by omega
  have h0_lt : 0 < 3 * vp.L + d₀.val + 1 := by omega
  let x₀ : VotingPhase vp.L vp.N d₀.succ :=
    ⟨(⟨mThreshold (3 * vp.L + d₀.val), hm_lt⟩, ⟨0, h0_lt⟩), hm_le⟩
  have hx₀_app : isBlockApprovalState vp.L vp.N d₀ x₀ = true := by
    simp [isBlockApprovalState, x₀]
  have hterm : 0 < votingStationaryVec hvp ⟨d₀.succ, x₀⟩ :=
    votingStationaryVec_pos hvp ⟨d₀.succ, x₀⟩
  have hle_inner : votingStationaryVec hvp ⟨d₀.succ, x₀⟩ ≤
      ∑ x : VotingPhase vp.L vp.N d₀.succ,
        if isBlockApprovalState vp.L vp.N d₀ x then
          votingStationaryVec hvp ⟨d₀.succ, x⟩ else 0 := by
    have hsingle := Finset.single_le_sum (f := fun x : VotingPhase vp.L vp.N d₀.succ ↦
        if isBlockApprovalState vp.L vp.N d₀ x then votingStationaryVec hvp ⟨d₀.succ, x⟩ else 0)
      (fun x _ ↦ by split_ifs <;> [exact votingStationaryVec_nonneg hvp _; exact le_rfl])
      (Finset.mem_univ x₀)
    simpa [hx₀_app] using hsingle
  refine lt_of_lt_of_le (lt_of_lt_of_le hterm hle_inner) ?_
  exact Finset.single_le_sum (f := fun d : Fin (VotingNumLevels vp.L vp.N) ↦
      ∑ x : VotingPhase vp.L vp.N d.succ,
        if isBlockApprovalState vp.L vp.N d x then
          votingStationaryVec hvp ⟨d.succ, x⟩ else 0)
    (fun d _ ↦ Finset.sum_nonneg fun x _ ↦ by
      split_ifs <;> [exact votingStationaryVec_nonneg hvp _; exact le_rfl])
    (Finset.mem_univ d₀)

/-- Strict positivity `0 < ζ₂` of the orphan-rollback probability `orphanRollbackProb`. -/
theorem orphanRollbackProb_pos {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    0 < orphanRollbackProb hvp := by
  have hL : 1 ≤ vp.L := hvp.2.2.2.2.2.2.2.1
  let d₀ : Fin (VotingNumLevels vp.L vp.N) := 0
  have hd₀ : d₀.val = 0 := rfl
  have hm_pos : 0 < mThreshold (3 * vp.L + d₀.val) := by
    rw [hd₀, add_zero, mThreshold_three_mul]; omega
  have hk_le : kThreshold (3 * vp.L + d₀.val) ≤ 3 * vp.L + d₀.val := by
    rw [hd₀, add_zero, kThreshold_three_mul]; omega
  have h0_lt : 0 < 3 * vp.L + d₀.val + 1 := by omega
  have hk_lt : kThreshold (3 * vp.L + d₀.val) < 3 * vp.L + d₀.val + 1 := by omega
  have h0k_le : 0 + kThreshold (3 * vp.L + d₀.val) ≤ 3 * vp.L + d₀.val := by omega
  let x₀ : VotingPhase vp.L vp.N d₀.succ :=
    ⟨(⟨0, h0_lt⟩, ⟨kThreshold (3 * vp.L + d₀.val), hk_lt⟩), h0k_le⟩
  have hx₀_orp : isOrphanRollbackState vp.L vp.N d₀ x₀ = true := by
    simp [isOrphanRollbackState, x₀, hm_pos]
  have hterm : 0 < votingStationaryVec hvp ⟨d₀.succ, x₀⟩ :=
    votingStationaryVec_pos hvp ⟨d₀.succ, x₀⟩
  have hle_inner : votingStationaryVec hvp ⟨d₀.succ, x₀⟩ ≤
      ∑ x : VotingPhase vp.L vp.N d₀.succ,
        if isOrphanRollbackState vp.L vp.N d₀ x then
          votingStationaryVec hvp ⟨d₀.succ, x⟩ else 0 := by
    have hsingle := Finset.single_le_sum (f := fun x : VotingPhase vp.L vp.N d₀.succ ↦
        if isOrphanRollbackState vp.L vp.N d₀ x then votingStationaryVec hvp ⟨d₀.succ, x⟩ else 0)
      (fun x _ ↦ by split_ifs <;> [exact votingStationaryVec_nonneg hvp _; exact le_rfl])
      (Finset.mem_univ x₀)
    simpa [hx₀_orp] using hsingle
  refine lt_of_lt_of_le (lt_of_lt_of_le hterm hle_inner) ?_
  exact Finset.single_le_sum (f := fun d : Fin (VotingNumLevels vp.L vp.N) ↦
      ∑ x : VotingPhase vp.L vp.N d.succ,
        if isOrphanRollbackState vp.L vp.N d x then
          votingStationaryVec hvp ⟨d.succ, x⟩ else 0)
    (fun d _ ↦ Finset.sum_nonneg fun x _ ↦ by
      split_ifs <;> [exact votingStationaryVec_nonneg hvp _; exact le_rfl])
    (Finset.mem_univ d₀)

/-- Strict positivity `0 < 𝐀` of the voting completion probability `votingCompleteProb`. -/
theorem votingCompleteProb_pos {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    0 < votingCompleteProb hvp :=
  add_pos (blockApprovalProb_pos hvp) (orphanRollbackProb_pos hvp)

/-- Strict positivity `0 < 𝐁` of the inactive-voting probability `votingInactiveProb`. -/
theorem votingInactiveProb_pos {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    0 < votingInactiveProb hvp := by
  obtain ⟨a₀⟩ := nonempty_votingPhase_zero hvp
  exact lt_of_lt_of_le (votingStationaryVec_pos hvp ⟨0, a₀⟩)
    (Finset.single_le_sum (fun a _ ↦ votingStationaryVec_nonneg hvp ⟨0, a⟩)
      (Finset.mem_univ a₀))

/-- Strict positivity `0 < 𝐂` of the incomplete-voting probability `votingIncompleteProb`. -/
theorem votingIncompleteProb_pos {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    0 < votingIncompleteProb hvp := by
  rw [votingIncompleteProb_eq_sum]
  have hL : 1 ≤ vp.L := hvp.2.2.2.2.2.2.2.1
  let d₀ : Fin (VotingNumLevels vp.L vp.N) := 0
  have hd₀ : d₀.val = 0 := rfl
  have hm_pos : 0 < mThreshold (3 * vp.L + d₀.val) := by
    rw [hd₀, add_zero, mThreshold_three_mul]; omega
  have hk_pos : 0 < kThreshold (3 * vp.L + d₀.val) := by
    rw [hd₀, add_zero, kThreshold_three_mul]; omega
  let x₀ : VotingPhase vp.L vp.N d₀.succ :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp⟩
  have hx₀_inc : isIncompleteVotingState vp.L vp.N d₀ x₀ = true := by
    simp [isIncompleteVotingState, x₀, hm_pos, hk_pos]
  have hterm : 0 < votingStationaryVec hvp ⟨d₀.succ, x₀⟩ :=
    votingStationaryVec_pos hvp ⟨d₀.succ, x₀⟩
  have hle_inner : votingStationaryVec hvp ⟨d₀.succ, x₀⟩ ≤
      ∑ x : VotingPhase vp.L vp.N d₀.succ,
        if isIncompleteVotingState vp.L vp.N d₀ x then
          votingStationaryVec hvp ⟨d₀.succ, x⟩ else 0 := by
    have hsingle := Finset.single_le_sum (f := fun x : VotingPhase vp.L vp.N d₀.succ ↦
        if isIncompleteVotingState vp.L vp.N d₀ x then votingStationaryVec hvp ⟨d₀.succ, x⟩ else 0)
      (fun x _ ↦ by split_ifs <;> [exact votingStationaryVec_nonneg hvp _; exact le_rfl])
      (Finset.mem_univ x₀)
    simpa [hx₀_inc] using hsingle
  refine lt_of_lt_of_le (lt_of_lt_of_le hterm hle_inner) ?_
  exact Finset.single_le_sum (f := fun d : Fin (VotingNumLevels vp.L vp.N) ↦
      ∑ x : VotingPhase vp.L vp.N d.succ,
        if isIncompleteVotingState vp.L vp.N d x then votingStationaryVec hvp ⟨d.succ, x⟩ else 0)
    (fun d _ ↦ Finset.sum_nonneg fun x _ ↦ by
      split_ifs <;> [exact votingStationaryVec_nonneg hvp _; exact le_rfl])
    (Finset.mem_univ d₀)

/-- Strict positivity `0 < r₁` of the block-pegging rate `blockPegRate`. -/
theorem blockPegRate_pos {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    0 < blockPegRate hvp :=
  mul_pos hvp.2.2.2.1 (blockApprovalProb_pos hvp)

/-- Strict positivity `0 < r₂` of the orphan-rollback rate `orphanRollbackRate`. -/
theorem orphanRollbackRate_pos {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    0 < orphanRollbackRate hvp :=
  mul_pos hvp.2.2.2.1 (orphanRollbackProb_pos hvp)

end PerformanceMeasures

section Algorithm1

/-- Algorithm 1: computes the stationary block-pegging rate `r₁` and
orphan-rollback rate `r₂` via the UL-type RG-factorization of `votingGen vp`. -/
@[expose] noncomputable def alg1ComputeRates {vp : VotingParams}
    (hvp : IsValidVotingParams vp) : ℝ × ℝ :=
  (blockPegRate hvp, orphanRollbackRate hvp)

/-- Exactness of Algorithm 1: `alg1ComputeRates hvp` returns
`(blockPegRate hvp, orphanRollbackRate hvp)` with both components strictly positive. -/
theorem alg1ComputeRates_eq {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    alg1ComputeRates hvp = (blockPegRate hvp, orphanRollbackRate hvp) ∧
      0 < (alg1ComputeRates hvp).1 ∧ 0 < (alg1ComputeRates hvp).2 :=
  ⟨rfl, blockPegRate_pos hvp, orphanRollbackRate_pos hvp⟩

end Algorithm1

section SubcriticalCouplingWitness

private noncomputable abbrev subcritVP : VotingParams :=
  ⟨10, 1, 10, 1, 99 / 100, 1 / 100, 1, 1⟩

private lemma isValidVotingParams_subcritVP : IsValidVotingParams subcritVP := by
  rw [isValidVotingParams_def]; norm_num

private def subcritF : VotingState 1 1 → ℝ
  | ⟨⟨0, _⟩, a⟩ => (a.val : ℝ)
  | ⟨⟨_ + 1, _⟩, x⟩ => 3 + (x.1.1.val : ℝ)

private def subcritG : VotingState 1 1 → ℝ
  | ⟨⟨0, _⟩, _⟩ => 0
  | ⟨⟨_ + 1, _⟩, x⟩ => if 1 ≤ x.1.2.val then 1 else 0

private def subcritIsOrph : VotingState 1 1 → Bool
  | ⟨⟨0, _⟩, _⟩ => false
  | ⟨⟨d + 1, hd⟩, x⟩ => isOrphanRollbackState 1 1 ⟨d, Nat.lt_of_succ_lt_succ hd⟩ x

private def subcritIsReset : VotingState 1 1 → Bool
  | ⟨⟨0, _⟩, _⟩ => false
  | ⟨⟨d + 1, hd⟩, x⟩ =>
      isBlockApprovalState 1 1 ⟨d, Nat.lt_of_succ_lt_succ hd⟩ x ||
      isOrphanRollbackState 1 1 ⟨d, Nat.lt_of_succ_lt_succ hd⟩ x

private lemma subcritF_zero (a : VotingPhase 1 1 0) : subcritF ⟨0, a⟩ = (a.val : ℝ) := rfl

private lemma subcritF_succ (d : Fin (VotingNumLevels 1 1)) (x : VotingPhase 1 1 d.succ) :
    subcritF ⟨d.succ, x⟩ = 3 + (x.1.1.val : ℝ) := rfl

private lemma subcritG_zero (a : VotingPhase 1 1 0) : subcritG ⟨0, a⟩ = 0 := rfl

private lemma subcritG_succ (d : Fin (VotingNumLevels 1 1)) (x : VotingPhase 1 1 d.succ) :
    subcritG ⟨d.succ, x⟩ = if 1 ≤ x.1.2.val then 1 else 0 := rfl

private lemma subcritIsOrph_zero (a : VotingPhase 1 1 0) : subcritIsOrph ⟨0, a⟩ = false := rfl

private lemma subcritIsOrph_succ (d : Fin (VotingNumLevels 1 1)) (x : VotingPhase 1 1 d.succ) :
    subcritIsOrph ⟨d.succ, x⟩ = isOrphanRollbackState 1 1 d x := rfl

private lemma subcritIsReset_zero (a : VotingPhase 1 1 0) : subcritIsReset ⟨0, a⟩ = false := rfl

private lemma subcritIsReset_succ (d : Fin (VotingNumLevels 1 1)) (x : VotingPhase 1 1 d.succ) :
    subcritIsReset ⟨d.succ, x⟩ =
      (isBlockApprovalState 1 1 d x || isOrphanRollbackState 1 1 d x) := rfl

private lemma subcrit_thresholds_pos (d : Fin (VotingNumLevels 1 1)) :
    1 ≤ mThreshold (3 + d.val) ∧ 1 ≤ kThreshold (3 + d.val) := by
  match d with
  | ⟨0, _⟩ =>
    simp only [show (3 : ℕ) + 0 = 3 * 1 by decide, mThreshold_three_mul, kThreshold_three_mul]
    omega
  | ⟨1, _⟩ =>
    simp only [show (3 : ℕ) + 1 = 3 * 1 + 1 by decide, mThreshold_three_mul_add_one,
      kThreshold_three_mul_add_one]
    omega
  | ⟨2, _⟩ =>
    simp only [show (3 : ℕ) + 2 = 3 * 1 + 2 by decide, mThreshold_three_mul_add_two,
      kThreshold_three_mul_add_two]
    omega

private lemma sum_votingPhase_single_ite {L N : ℕ} (d : Fin (VotingNumLevels L N))
    (i j : ℕ) (r : ℝ) :
    (∑ y : VotingPhase L N d.succ, if y.1.1.val = i ∧ y.1.2.val = j then r else 0) =
      if i + j ≤ 3 * L + d.val then r else 0 := by
  by_cases h : i + j ≤ 3 * L + d.val
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']
    let y0 : VotingPhase L N d.succ := ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h⟩
    rw [Finset.sum_eq_single y0 (fun y _ hy ↦ ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦
      absurd (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))) hy)
      (fun hm ↦ absurd (Finset.mem_univ y0) hm)]; simp [y0]
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    exact Finset.sum_eq_zero fun y _ ↦
      ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1 ▸ h2 ▸ y.2) h

private lemma subcrit_gen_mulVec_eq_sum_diff (h : VotingState 1 1 → ℝ) (s : VotingState 1 1) :
    (votingGen subcritVP *ᵥ h) s =
      ∑ t : VotingState 1 1, votingGen subcritVP s t * (h t - h s) := by
  simp only [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    (isMarkovGenerator_votingGen isValidVotingParams_subcritVP).row_sum s, zero_mul, sub_zero]

private lemma subcrit_sum_stat_mul_gen_eq_zero (h : VotingState 1 1 → ℝ) :
    ∑ s : VotingState 1 1,
      votingStationaryVec isValidVotingParams_subcritVP s * (votingGen subcritVP *ᵥ h) s = 0 := by
  have h1 :
      (votingStationaryVec isValidVotingParams_subcritVP ᵥ* votingGen subcritVP) ⬝ᵥ h = 0 := by
    rw [votingStationaryVec_vecMul_eq_zero isValidVotingParams_subcritVP, zero_dotProduct]
  rw [← dotProduct_mulVec] at h1; exact h1

private lemma subcrit_gen_succ_succ_coords {d d' : Fin (VotingNumLevels 1 1)} (hdd' : d ≠ d')
    {x : VotingPhase 1 1 d.succ} {y : VotingPhase 1 1 d'.succ}
    (hne : votingGen subcritVP ⟨d.succ, x⟩ ⟨d'.succ, y⟩ ≠ 0) :
    y.1.1.val = x.1.1.val ∧ y.1.2.val = x.1.2.val := by
  match d, d' with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hdd'
  | ⟨0, h0⟩, ⟨1, h1⟩ =>
    have h : votingGen subcritVP ⟨(⟨0, h0⟩ : Fin 3).succ, x⟩ ⟨(⟨1, h1⟩ : Fin 3).succ, y⟩ =
        votingQ0 subcritVP (0 : Fin 2).succ x y := by
      rw [votingGen_def]; exact blockTridiagGen_up _ _ _ (0 : Fin 2).succ x y
    rw [h, votingQ0_succ] at hne; by_contra hn; exact hne (by simp [hn])
  | ⟨1, h1⟩, ⟨2, h2⟩ =>
    have h : votingGen subcritVP ⟨(⟨1, h1⟩ : Fin 3).succ, x⟩ ⟨(⟨2, h2⟩ : Fin 3).succ, y⟩ =
        votingQ0 subcritVP (1 : Fin 2).succ x y := by
      rw [votingGen_def]; exact blockTridiagGen_up _ _ _ (1 : Fin 2).succ x y
    rw [h, votingQ0_succ] at hne; by_contra hn; exact hne (by simp [hn])
  | ⟨1, h1⟩, ⟨0, h0⟩ =>
    have h : votingGen subcritVP ⟨(⟨1, h1⟩ : Fin 3).succ, x⟩ ⟨(⟨0, h0⟩ : Fin 3).succ, y⟩ =
        votingQ2 subcritVP (0 : Fin 2).succ x y := by
      rw [votingGen_def]; exact blockTridiagGen_down _ _ _ (0 : Fin 2).succ x y
    rw [h, votingQ2_succ] at hne; by_contra hn; exact hne (by simp [hn])
  | ⟨2, h2⟩, ⟨1, h1⟩ =>
    have h : votingGen subcritVP ⟨(⟨2, h2⟩ : Fin 3).succ, x⟩ ⟨(⟨1, h1⟩ : Fin 3).succ, y⟩ =
        votingQ2 subcritVP (1 : Fin 2).succ x y := by
      rw [votingGen_def]; exact blockTridiagGen_down _ _ _ (1 : Fin 2).succ x y
    rw [h, votingQ2_succ] at hne; by_contra hn; exact hne (by simp [hn])
  | ⟨0, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ =>
    rw [votingGen_def] at hne
    exact absurd (blockTridiagGen_zero_of_abs_gt_one _ _ _ (by dsimp; rw [lt_abs]; norm_num)) hne

private lemma subcrit_gen_zero_eq_sum (h : VotingState 1 1 → ℝ) (a : Fin 3) :
    (votingGen subcritVP *ᵥ h) ⟨0, a⟩ =
      (∑ b : Fin 3, votingQ1 subcritVP 0 a b * (h ⟨0, b⟩ - h ⟨0, a⟩)) +
      (∑ y : VotingPhase 1 1 (0 : Fin (VotingNumLevels 1 1)).succ,
        votingQ0 subcritVP 0 a y * (h ⟨(0 : Fin (VotingNumLevels 1 1)).succ, y⟩ - h ⟨0, a⟩)) := by
  rw [subcrit_gen_mulVec_eq_sum_diff, Fintype.sum_sigma, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hhi : (∑ d' : Fin 2, ∑ y : VotingPhase 1 1 d'.succ.succ,
      votingGen subcritVP ⟨0, a⟩ ⟨d'.succ.succ, y⟩ * (h ⟨d'.succ.succ, y⟩ - h ⟨0, a⟩)) = 0 :=
    Finset.sum_eq_zero fun d' _ ↦ Finset.sum_eq_zero fun y _ ↦ by
      have hq : votingGen subcritVP ⟨0, a⟩ ⟨d'.succ.succ, y⟩ = 0 := by
        rw [votingGen_def]
        exact blockTridiagGen_zero_of_abs_gt_one _ _ _ (lt_abs.mpr (by simp))
      rw [hq, zero_mul]
  rw [hhi, add_zero]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun b _ ↦ by rw [votingGen_def, blockTridiagGen_diag]
  · exact Finset.sum_congr rfl fun y _ ↦ by
      have hq : votingGen subcritVP ⟨(0 : Fin (VotingNumLevels 1 1)).castSucc, a⟩
          ⟨(0 : Fin (VotingNumLevels 1 1)).succ, y⟩ = votingQ0 subcritVP 0 a y := by
        rw [votingGen_def]; exact blockTridiagGen_up _ _ _ 0 a y
      exact congrArg (· * _) hq

private lemma subcrit_gen_succ_collapse (h : VotingState 1 1 → ℝ)
    (hcoord : ∀ (d d' : Fin (VotingNumLevels 1 1))
      (x : VotingPhase 1 1 d.succ) (y : VotingPhase 1 1 d'.succ),
      y.1.1.val = x.1.1.val → y.1.2.val = x.1.2.val → h ⟨d'.succ, y⟩ = h ⟨d.succ, x⟩)
    (d : Fin (VotingNumLevels 1 1)) (x : VotingPhase 1 1 d.succ) :
    (votingGen subcritVP *ᵥ h) ⟨d.succ, x⟩ =
      (∑ b : Fin 3, votingGen subcritVP ⟨d.succ, x⟩ ⟨0, b⟩ * (h ⟨0, b⟩ - h ⟨d.succ, x⟩)) +
      (∑ y : VotingPhase 1 1 d.succ,
        votingSublevelDiag subcritVP d x y * (h ⟨d.succ, y⟩ - h ⟨d.succ, x⟩)) := by
  rw [subcrit_gen_mulVec_eq_sum_diff, Fintype.sum_sigma, Fin.sum_univ_succ]; congr 1
  rw [Finset.sum_eq_single d]
  · exact Finset.sum_congr rfl fun y _ ↦ by rw [votingGen_def, blockTridiagGen_diag, votingQ1_succ]
  · intro d' _ hd'; exact Finset.sum_eq_zero fun y _ ↦ by
      by_cases hq : votingGen subcritVP ⟨d.succ, x⟩ ⟨d'.succ, y⟩ = 0
      · rw [hq, zero_mul]
      · have hc := subcrit_gen_succ_succ_coords hd'.symm hq
        rw [hcoord d d' x y hc.1 hc.2, sub_self, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ d) hm

private lemma subcrit_sublevelDiag_of_ne (d : Fin (VotingNumLevels 1 1))
    {x y : VotingPhase 1 1 d.succ} (hyx : y ≠ x) :
    votingSublevelDiag subcritVP d x y =
      (if y.1.1.val = x.1.1.val + 1 ∧ y.1.2.val = x.1.2.val then (99 / 10 : ℝ) else 0) +
      (if y.1.1.val = x.1.1.val ∧ y.1.2.val = x.1.2.val + 1 then (1 / 10 : ℝ) else 0) +
      (if ((x.1.1.val ≠ 0 ∨ x.1.2.val ≠ 0) ∧
          (mThreshold (3 + d.val) ≤ x.1.1.val ∨ kThreshold (3 + d.val) ≤ x.1.2.val)) ∧
          y.1.1.val = 0 ∧ y.1.2.val = 0 then (1 : ℝ) else 0) := by
  have h1 : votingSublevelDiag subcritVP d x y =
      (if y.1.1.val = x.1.1.val + 1 ∧ y.1.2.val = x.1.2.val then (10 : ℝ) * (99 / 100) else 0) +
      (if y.1.1.val = x.1.1.val ∧ y.1.2.val = x.1.2.val + 1 then (10 : ℝ) * (1 / 100) else 0) +
      (if ((x.1.1.val ≠ 0 ∨ x.1.2.val ≠ 0) ∧
          (mThreshold (3 + d.val) ≤ x.1.1.val ∨ kThreshold (3 + d.val) ≤ x.1.2.val)) ∧
          y.1.1.val = 0 ∧ y.1.2.val = 0 then (1 : ℝ) else 0) :=
    ite_eq_right_iff.mpr fun h ↦ absurd h.symm hyx
  rw [h1]; norm_num

private lemma subcrit_lyapunov_g_bound (s : VotingState 1 1) :
    (votingGen subcritVP *ᵥ subcritG) s ≤
      (1 / 10 : ℝ) * (1 - if subcritIsOrph s then 1 else 0) - if subcritIsOrph s then 1 else 0 := by
  rcases s with ⟨l, x⟩
  refine Fin.cases ?_ ?_ l x
  · intro x
    rw [subcrit_gen_zero_eq_sum subcritG x]
    have h1 : (∑ y : VotingPhase 1 1 (0 : Fin (VotingNumLevels 1 1)).succ,
        votingQ0 subcritVP 0 x y *
          (subcritG ⟨(0 : Fin (VotingNumLevels 1 1)).succ, y⟩ - subcritG ⟨0, x⟩)) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by
        rw [votingQ0_zero, subcritG_succ, subcritG_zero]
        by_cases hy : y.1.2.val = 0 <;> simp [hy]
    rw [h1, subcritIsOrph_zero]
    simp [subcritG_zero]
  · intro df x
    rw [subcrit_gen_succ_collapse subcritG
      (fun _ _ _ _ _ h2 ↦ by simp [subcritG_succ, h2]) df x]
    have hdep0 : (∑ b : Fin 3,
        votingGen subcritVP ⟨df.succ, x⟩ ⟨0, b⟩ * (subcritG ⟨0, b⟩ - subcritG ⟨df.succ, x⟩)) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by
        match df, x with
        | ⟨0, _⟩, x =>
          have hq : votingGen subcritVP ⟨(0 : Fin (VotingNumLevels 1 1)).succ, x⟩
              ⟨(0 : Fin (VotingNumLevels 1 1)).castSucc, b⟩ = votingQ2 subcritVP 0 x b :=
            blockTridiagGen_down _ _ _ 0 x b
          rw [show votingGen subcritVP ⟨(⟨0, by decide⟩ : Fin 3).succ, x⟩ ⟨0, b⟩ =
            votingQ2 subcritVP 0 x b from hq, votingQ2_zero, subcritG_zero, subcritG_succ]
          by_cases hx : x.1.2.val = 0 <;> simp [hx]
        | ⟨1, _⟩, x | ⟨2, _⟩, x =>
          rw [show votingGen subcritVP _ _ = 0 from
            blockTridiagGen_zero_of_abs_gt_one _ _ _ (by dsimp; rw [lt_abs]; norm_num), zero_mul]
    rw [hdep0, zero_add]
    have hdiag : ∀ y : VotingPhase 1 1 df.succ,
        votingSublevelDiag subcritVP df x y * (subcritG ⟨df.succ, y⟩ - subcritG ⟨df.succ, x⟩) =
          (if x.1.2.val = 0 ∧ y.1.1.val = x.1.1.val ∧ y.1.2.val = 1 then (1 / 10 : ℝ) else 0) +
          (if ((x.1.1.val ≠ 0 ∨ x.1.2.val ≠ 0) ∧
              (mThreshold (3 + df.val) ≤ x.1.1.val ∨ kThreshold (3 + df.val) ≤ x.1.2.val)) ∧
              1 ≤ x.1.2.val ∧ y.1.1.val = 0 ∧ y.1.2.val = 0 then (-1 : ℝ) else 0) := by
      intro y; by_cases hyx : y = x
      · subst hyx; simp only [sub_self, mul_zero]; split_ifs <;> first | omega | norm_num
      · rw [subcrit_sublevelDiag_of_ne df hyx, subcritG_succ, subcritG_succ]
        simp only [add_mul]
        have ht1 : (if y.1.1.val = x.1.1.val + 1 ∧ y.1.2.val = x.1.2.val then (99 / 10 : ℝ) else 0)
            * ((if 1 ≤ y.1.2.val then (1 : ℝ) else 0) - if 1 ≤ x.1.2.val then 1 else 0) = 0 := by
          split_ifs <;> first | omega | norm_num
        have ht2 : (if y.1.1.val = x.1.1.val ∧ y.1.2.val = x.1.2.val + 1 then (1 / 10 : ℝ) else 0)
            * ((if 1 ≤ y.1.2.val then (1 : ℝ) else 0) - if 1 ≤ x.1.2.val then 1 else 0) =
            if x.1.2.val = 0 ∧ y.1.1.val = x.1.1.val ∧ y.1.2.val = 1 then 1 / 10 else 0 := by
          split_ifs <;> first | omega | norm_num
        have ht3 : (if ((x.1.1.val ≠ 0 ∨ x.1.2.val ≠ 0) ∧
            (mThreshold (3 + df.val) ≤ x.1.1.val ∨ kThreshold (3 + df.val) ≤ x.1.2.val)) ∧
            y.1.1.val = 0 ∧ y.1.2.val = 0 then (1 : ℝ) else 0) *
            ((if 1 ≤ y.1.2.val then (1 : ℝ) else 0) - if 1 ≤ x.1.2.val then 1 else 0) =
            if ((x.1.1.val ≠ 0 ∨ x.1.2.val ≠ 0) ∧
              (mThreshold (3 + df.val) ≤ x.1.1.val ∨ kThreshold (3 + df.val) ≤ x.1.2.val)) ∧
              1 ≤ x.1.2.val ∧ y.1.1.val = 0 ∧ y.1.2.val = 0 then -1 else 0 := by
          split_ifs <;> first | omega | tauto | norm_num
        rw [ht1, ht2, ht3, zero_add]
    simp_rw [hdiag, Finset.sum_add_distrib]
    have hkpos := (subcrit_thresholds_pos df).2
    by_cases horph : subcritIsOrph ⟨df.succ, x⟩ = true
    · have ho' : x.1.1.val < mThreshold (3 + df.val) ∧ kThreshold (3 + df.val) ≤ x.1.2.val := by
        simpa [subcritIsOrph_succ, isOrphanRollbackState] using horph
      have hx1 : 1 ≤ x.1.2.val := by omega
      have hrc : ((x.1.1.val ≠ 0 ∨ x.1.2.val ≠ 0) ∧
          (mThreshold (3 + df.val) ≤ x.1.1.val ∨ kThreshold (3 + df.val) ≤ x.1.2.val)) ∧
          1 ≤ x.1.2.val := ⟨⟨Or.inr (by omega), Or.inr ho'.2⟩, hx1⟩
      have hs1 : (∑ y : VotingPhase 1 1 df.succ,
          if x.1.2.val = 0 ∧ y.1.1.val = x.1.1.val ∧ y.1.2.val = 1 then (1 / 10 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)
      have hs2 : (∑ y : VotingPhase 1 1 df.succ,
          if ((x.1.1.val ≠ 0 ∨ x.1.2.val ≠ 0) ∧
            (mThreshold (3 + df.val) ≤ x.1.1.val ∨ kThreshold (3 + df.val) ≤ x.1.2.val)) ∧
            1 ≤ x.1.2.val ∧ y.1.1.val = 0 ∧ y.1.2.val = 0 then (-1 : ℝ) else 0) = -1 := by
        simp only [hrc, true_and, sum_votingPhase_single_ite, zero_add, Nat.zero_le, ↓reduceIte]
      rw [hs1, hs2, horph]; norm_num
    · have hs1 : (∑ y : VotingPhase 1 1 df.succ,
          if x.1.2.val = 0 ∧ y.1.1.val = x.1.1.val ∧ y.1.2.val = 1 then (1 / 10 : ℝ) else 0) ≤
          1 / 10 := by
        by_cases hx0 : x.1.2.val = 0
        · simp only [hx0, true_and, sum_votingPhase_single_ite]; split_ifs <;> norm_num
        · simp [hx0]
      have hs2 : (∑ y : VotingPhase 1 1 df.succ,
          if ((x.1.1.val ≠ 0 ∨ x.1.2.val ≠ 0) ∧
            (mThreshold (3 + df.val) ≤ x.1.1.val ∨ kThreshold (3 + df.val) ≤ x.1.2.val)) ∧
            1 ≤ x.1.2.val ∧ y.1.1.val = 0 ∧ y.1.2.val = 0 then (-1 : ℝ) else 0) ≤ 0 :=
        Finset.sum_nonpos fun _ _ ↦ by split_ifs <;> norm_num
      have horph_f : subcritIsOrph ⟨df.succ, x⟩ = false := Bool.eq_false_iff.mpr horph
      rw [horph_f]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith

private lemma subcrit_lyapunov_f_bound (s : VotingState 1 1) :
    8 - (if subcritIsReset s then (13 : ℝ) else 0) ≤ (votingGen subcritVP *ᵥ subcritF) s := by
  rcases s with ⟨l, a⟩
  refine Fin.cases ?_ ?_ l a
  · intro a
    rw [subcrit_gen_zero_eq_sum subcritF a]
    have hup : (∑ y : VotingPhase 1 1 (0 : Fin (VotingNumLevels 1 1)).succ,
        votingQ0 subcritVP 0 a y *
          (subcritF ⟨(0 : Fin (VotingNumLevels 1 1)).succ, y⟩ - subcritF ⟨0, a⟩)) =
        if a.val = 2 then 10 else 0 := by
      simp_rw [votingQ0_zero, subcritF_succ, subcritF_zero]
      by_cases ha2 : a.val = 2
      · simp only [ha2, ↓reduceIte, show (2 : ℕ) + 1 = 3 * 1 by decide, true_and]
        have hcongr : (∑ y : VotingPhase 1 1 (0 : Fin (VotingNumLevels 1 1)).succ,
            (if y.1.1.val = 0 ∧ y.1.2.val = 0 then (10 : ℝ) else 0) *
              (3 + (y.1.1.val : ℝ) - ((2 : ℕ) : ℝ))) =
            ∑ y : VotingPhase 1 1 (0 : Fin (VotingNumLevels 1 1)).succ,
              if y.1.1.val = 0 ∧ y.1.2.val = 0 then (10 : ℝ) else 0 :=
          Finset.sum_congr rfl fun y _ ↦ by
            split_ifs with h
            · rw [h.1]; norm_num
            · simp
        rw [hcongr, sum_votingPhase_single_ite]; norm_num
      · simp [ha2, show a.val + 1 ≠ 3 * 1 by omega]
    rw [hup, Fin.sum_univ_three, subcritIsReset_zero]
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, votingQ1_zero, subcritF_zero]
    match a with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
      norm_num; split_ifs <;> norm_num <;>
        (rename_i h1 h2; first
          | exact absurd (congrArg Fin.val h1) (by decide)
          | exact absurd (congrArg Fin.val h2) (by decide))
  · intro df a
    rw [subcrit_gen_succ_collapse subcritF
      (fun _ _ _ _ h1 _ ↦ by simp [subcritF_succ, h1]) df a]
    have hreset_iff : subcritIsReset ⟨df.succ, a⟩ = true ↔
        mThreshold (3 + df.val) ≤ a.1.1.val ∨ kThreshold (3 + df.val) ≤ a.1.2.val := by
      simp only [subcritIsReset_succ, Bool.or_eq_true, isBlockApprovalState,
        isOrphanRollbackState, decide_eq_true_eq, mul_one]
      constructor
      · rintro (h | ⟨_, h⟩)
        · exact Or.inl h
        · exact Or.inr h
      · intro h; by_cases hm : mThreshold (3 + df.val) ≤ a.1.1.val
        · exact Or.inl hm
        · exact Or.inr ⟨by omega, h.resolve_left hm⟩
    have hdep : (if subcritIsReset ⟨df.succ, a⟩ then (0 : ℝ) else -1) ≤
        ∑ b : Fin 3, votingGen subcritVP ⟨df.succ, a⟩ ⟨0, b⟩ *
          (subcritF ⟨0, b⟩ - subcritF ⟨df.succ, a⟩) := by
      match df, a with
      | ⟨0, h0⟩, a =>
        have hsum : (∑ b : Fin 3, votingGen subcritVP ⟨(⟨0, h0⟩ : Fin 3).succ, a⟩ ⟨0, b⟩ *
            (subcritF ⟨0, b⟩ - subcritF ⟨(⟨0, h0⟩ : Fin 3).succ, a⟩)) =
            ∑ b : Fin 3, votingQ2 subcritVP 0 a b * ((b.val : ℝ) - (3 + (a.1.1.val : ℝ))) :=
          Finset.sum_congr rfl fun b _ ↦ by
            have hq : votingGen subcritVP ⟨(0 : Fin (VotingNumLevels 1 1)).succ, a⟩
                ⟨(0 : Fin (VotingNumLevels 1 1)).castSucc, b⟩ = votingQ2 subcritVP 0 a b := by
              rw [votingGen_def]; exact blockTridiagGen_down _ _ _ 0 a b
            rw [subcritF_zero, subcritF_succ]
            exact congrArg (· * _) hq
        rw [hsum, Fin.sum_univ_three]; simp only [votingQ2_zero]
        by_cases ha0 : a.1.1.val = 0 ∧ a.1.2.val = 0
        · have hno : subcritIsReset ⟨(⟨0, h0⟩ : Fin 3).succ, a⟩ = false := by
            rw [Bool.eq_false_iff]
            intro htr
            have hr := hreset_iff.mp htr
            simp only [ha0.1, ha0.2, show (3 : ℕ) + 0 = 3 * 1 by decide,
              mThreshold_three_mul, kThreshold_three_mul] at hr
            omega
          simp only [ha0.1, ha0.2, hno, Bool.false_eq_true, ↓reduceIte]
          norm_num
        · simp only [← and_assoc, ha0, false_and, ↓reduceIte, zero_mul, add_zero]
          split_ifs <;> norm_num
      | ⟨1, h1⟩, a =>
        have h0' : (∑ b : Fin 3, votingGen subcritVP ⟨(⟨1, h1⟩ : Fin 3).succ, a⟩ ⟨0, b⟩ *
            (subcritF ⟨0, b⟩ - subcritF ⟨(⟨1, h1⟩ : Fin 3).succ, a⟩)) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by
            have hq : votingGen subcritVP ⟨(⟨1, h1⟩ : Fin 3).succ, a⟩ ⟨0, b⟩ = 0 := by
              rw [votingGen_def]
              exact blockTridiagGen_zero_of_abs_gt_one _ _ _ (by dsimp; rw [lt_abs]; norm_num)
            rw [hq, zero_mul]
        rw [h0']; split_ifs <;> norm_num
      | ⟨2, h2⟩, a =>
        have h0' : (∑ b : Fin 3, votingGen subcritVP ⟨(⟨2, h2⟩ : Fin 3).succ, a⟩ ⟨0, b⟩ *
            (subcritF ⟨0, b⟩ - subcritF ⟨(⟨2, h2⟩ : Fin 3).succ, a⟩)) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by
            have hq : votingGen subcritVP ⟨(⟨2, h2⟩ : Fin 3).succ, a⟩ ⟨0, b⟩ = 0 := by
              rw [votingGen_def]
              exact blockTridiagGen_zero_of_abs_gt_one _ _ _ (by dsimp; rw [lt_abs]; norm_num)
            rw [hq, zero_mul]
        rw [h0']; split_ifs <;> norm_num
    have hsame : ∀ y : VotingPhase 1 1 df.succ,
        votingSublevelDiag subcritVP df a y * (subcritF ⟨df.succ, y⟩ - subcritF ⟨df.succ, a⟩) =
          (if y.1.1.val = a.1.1.val + 1 ∧ y.1.2.val = a.1.2.val then (99 / 10 : ℝ) else 0) +
          (if ((a.1.1.val ≠ 0 ∨ a.1.2.val ≠ 0) ∧
              (mThreshold (3 + df.val) ≤ a.1.1.val ∨ kThreshold (3 + df.val) ≤ a.1.2.val)) ∧
              y.1.1.val = 0 ∧ y.1.2.val = 0 then -(a.1.1.val : ℝ) else 0) := by
      intro y; by_cases hya : y = a
      · subst hya; simp only [sub_self, mul_zero]; split_ifs <;> first | omega | norm_num
      · rw [subcrit_sublevelDiag_of_ne df hya, subcritF_succ, subcritF_succ]
        simp only [add_mul]
        have ht1 : (if y.1.1.val = a.1.1.val + 1 ∧ y.1.2.val = a.1.2.val then (99 / 10 : ℝ) else 0)
            * ((3 + (y.1.1.val : ℝ)) - (3 + (a.1.1.val : ℝ))) =
            if y.1.1.val = a.1.1.val + 1 ∧ y.1.2.val = a.1.2.val then 99 / 10 else 0 := by
          split_ifs with h
          · rw [h.1]; push_cast; ring
          · ring
        have ht2 : (if y.1.1.val = a.1.1.val ∧ y.1.2.val = a.1.2.val + 1 then (1 / 10 : ℝ) else 0)
            * ((3 + (y.1.1.val : ℝ)) - (3 + (a.1.1.val : ℝ))) = 0 := by
          split_ifs with h
          · rw [h.1]; ring
          · ring
        have ht3 : (if ((a.1.1.val ≠ 0 ∨ a.1.2.val ≠ 0) ∧
            (mThreshold (3 + df.val) ≤ a.1.1.val ∨ kThreshold (3 + df.val) ≤ a.1.2.val)) ∧
            y.1.1.val = 0 ∧ y.1.2.val = 0 then (1 : ℝ) else 0) *
            ((3 + (y.1.1.val : ℝ)) - (3 + (a.1.1.val : ℝ))) =
            if ((a.1.1.val ≠ 0 ∨ a.1.2.val ≠ 0) ∧
              (mThreshold (3 + df.val) ≤ a.1.1.val ∨ kThreshold (3 + df.val) ≤ a.1.2.val)) ∧
              y.1.1.val = 0 ∧ y.1.2.val = 0 then -(a.1.1.val : ℝ) else 0 := by
          split_ifs with h
          · rw [h.2.1]; push_cast; ring
          · ring
        rw [ht1, ht2, ht3, add_zero]
    simp_rw [hsame, Finset.sum_add_distrib]
    have hs1 := sum_votingPhase_single_ite df (a.1.1.val + 1) a.1.2.val (99 / 10)
    have hs2 : (∑ y : VotingPhase 1 1 df.succ,
        if ((a.1.1.val ≠ 0 ∨ a.1.2.val ≠ 0) ∧
          (mThreshold (3 + df.val) ≤ a.1.1.val ∨ kThreshold (3 + df.val) ≤ a.1.2.val)) ∧
          y.1.1.val = 0 ∧ y.1.2.val = 0 then -(a.1.1.val : ℝ) else 0) =
        if subcritIsReset ⟨df.succ, a⟩ then -(a.1.1.val : ℝ) else 0 := by
      obtain ⟨hmpos, hkpos⟩ := subcrit_thresholds_pos df
      by_cases hr : subcritIsReset ⟨df.succ, a⟩ = true
      · have hr' := hreset_iff.mp hr
        have hrc : (a.1.1.val ≠ 0 ∨ a.1.2.val ≠ 0) ∧
            (mThreshold (3 + df.val) ≤ a.1.1.val ∨ kThreshold (3 + df.val) ≤ a.1.2.val) :=
          ⟨by rcases hr' with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)], hr'⟩
        simp only [hr, hrc, true_and, sum_votingPhase_single_ite, zero_add, Nat.zero_le, ↓reduceIte]
      · have hr' : ¬ (mThreshold (3 + df.val) ≤ a.1.1.val ∨
            kThreshold (3 + df.val) ≤ a.1.2.val) := fun h ↦ hr (hreset_iff.mpr h)
        have hrf : subcritIsReset ⟨df.succ, a⟩ = false := Bool.eq_false_iff.mpr hr
        simp only [hrf, Bool.false_eq_true, hr', and_false, false_and, ↓reduceIte,
          Finset.sum_const_zero]
    rw [hs1, hs2]
    by_cases hr : subcritIsReset ⟨df.succ, a⟩ = true
    · have hale : (a.1.1.val : ℝ) ≤ 5 := by
        have ha2 := a.2; have hdlt : df.val < 3 := df.isLt
        exact_mod_cast (show a.1.1.val ≤ 5 by omega)
      have : (0 : ℝ) ≤ if a.1.1.val + 1 + a.1.2.val ≤ 3 * 1 + df.val then 99 / 10 else 0 := by
        split_ifs <;> norm_num
      simp only [hr, ↓reduceIte] at hdep ⊢; linarith
    · have hlt : a.1.1.val + 1 + a.1.2.val ≤ 3 * 1 + df.val := by
        have hr' : ¬ (mThreshold (3 + df.val) ≤ a.1.1.val ∨
            kThreshold (3 + df.val) ≤ a.1.2.val) := fun h ↦ hr (hreset_iff.mpr h)
        have hmk := mThreshold_add_kThreshold (3 + df.val); omega
      have hrf : subcritIsReset ⟨df.succ, a⟩ = false := Bool.eq_false_iff.mpr hr
      simp only [hrf, Bool.false_eq_true, hlt, ↓reduceIte] at hdep ⊢; linarith

/-- Unconditional existence of valid dynamic PBFT voting parameters whose stationary orphan-block
rollback rate is strictly smaller than its block-pegging rate (`r₂ < r₁`). -/
theorem exists_votingParams_orphanRollbackRate_lt_blockPegRate :
    ∃ (vp : VotingParams) (hvp : IsValidVotingParams vp),
      orphanRollbackRate hvp < blockPegRate hvp := by
  have hvp : IsValidVotingParams subcritVP := isValidVotingParams_subcritVP
  refine ⟨subcritVP, hvp, ?_⟩
  have hle_g := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (subcrit_lyapunov_g_bound s) (votingStationaryVec_nonneg hvp s)
  rw [subcrit_sum_stat_mul_gen_eq_zero subcritG] at hle_g
  have hsum_orph : (∑ s : VotingState 1 1,
      votingStationaryVec hvp s * if subcritIsOrph s then (1 : ℝ) else 0) =
      orphanRollbackProb hvp := by
    rw [orphanRollbackProb, Fintype.sum_sigma, Fin.sum_univ_succ]
    simp only [subcritIsOrph_zero, Bool.false_eq_true, ↓reduceIte,
      mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    change votingStationaryVec hvp ⟨d.succ, x⟩ *
        (if isOrphanRollbackState 1 1 d x = true then (1 : ℝ) else 0) = _
    split_ifs <;> simp
  have h_orph : orphanRollbackProb hvp ≤ 1 / 11 := by
    have hexp : (∑ s : VotingState 1 1, votingStationaryVec hvp s *
        ((1 / 10 : ℝ) * (1 - if subcritIsOrph s then 1 else 0) -
          if subcritIsOrph s then 1 else 0)) =
        (1 / 10 : ℝ) * (1 - orphanRollbackProb hvp) - orphanRollbackProb hvp := by
      have h1 : ∀ s : VotingState 1 1, votingStationaryVec hvp s *
          ((1 / 10 : ℝ) * (1 - if subcritIsOrph s then 1 else 0) -
            if subcritIsOrph s then 1 else 0) =
          (1 / 10 : ℝ) * votingStationaryVec hvp s -
            (11 / 10 : ℝ) * (votingStationaryVec hvp s * if subcritIsOrph s then 1 else 0) :=
        fun _ ↦ by ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_votingStationaryVec_eq_one hvp, hsum_orph]; ring
    rw [hexp] at hle_g; linarith
  have hge_f := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (subcrit_lyapunov_f_bound s) (votingStationaryVec_nonneg hvp s)
  rw [subcrit_sum_stat_mul_gen_eq_zero subcritF] at hge_f
  have hsum_reset : (∑ s : VotingState 1 1,
      votingStationaryVec hvp s * if subcritIsReset s then (13 : ℝ) else 0) =
      13 * (blockApprovalProb hvp + orphanRollbackProb hvp) := by
    rw [blockApprovalProb, orphanRollbackProb, Fintype.sum_sigma, Fin.sum_univ_succ]
    simp only [subcritIsReset_zero, subcritIsReset_succ, Bool.false_eq_true, ↓reduceIte,
      mul_zero, Finset.sum_const_zero, zero_add]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases votingPhase_succ_trichotomy 1 1 d x with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;>
      simp [h1, h2, mul_comm]
  have h_comp : 8 / 13 ≤ blockApprovalProb hvp + orphanRollbackProb hvp := by
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hge_f
    rw [← Finset.sum_mul, sum_votingStationaryVec_eq_one hvp, one_mul, hsum_reset] at hge_f
    linarith
  rw [orphanRollbackRate_eq, blockPegRate_eq]
  have hbeta : subcritVP.β = 1 := rfl
  rw [hbeta, one_mul, one_mul]; linarith

end SubcriticalCouplingWitness

end Papers.arxiv_2210_14003
