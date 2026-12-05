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

public import Papers.arxiv_2210_14003.Model

/-!
# Source Discrepancy Witnesses and Counterexamples (`arXiv:2210.14003v1`)

Formalizes three minor typographical discrepancies in Chang, Li, Wang, and Song
(`arXiv:2210.14003v1`) under standard Lean axioms:

1. **Assumption (6)(b)** (`PBFT-LCSZ-2022-1025.tex:327-331`): the prose condition
   `M ≤ (2 / 3) * N ∧ 3 * L ≤ M` is empty at `N = 3 * L` and disagrees with Remark 1
   (`kThreshold N ≤ K ∧ M < mThreshold N`) on valid states at `L = 1, N = 5`.
2. **Theorem 1 Eq. (12)** (`PBFT-LCSZ-2022-1025.tex:1135-1136`): the printed
   product `R_0 R_1 ⋯ R_{k-1}` invokes undefined indices `1, ..., 3L - 1` and lists `k` factors
   instead of the `(k - 3L) + 1` factors `R_0 R_{3L} ⋯ R_{k-1}`.
3. **Theorem 3 Eq. (19)** (`PBFT-LCSZ-2022-1025.tex:1501`): the first
   boundary equation prints `A₁⁽⁰⁾` (`votingPreDiag vp`, Eq. (5)) instead of the queue idle block
   `B₁⁽⁰⁾` (Eq. (15)). Even when `b = 3 * vp.L`, `λ = vp.μ`, and `r₂ = vp.θ`, the two blocks
   differ at `(0, 0)` (`-μ` vs `-(μ + θ)`) and `(1, 0)` (`θ` vs `0`), giving a strictly positive
   residual at entry `0` for any nonnegative boundary solution with `0 < w₀ 0`.
-/

public section

namespace Papers.arxiv_2210_14003

open Finset Matrix

section Assumption6b

/-- At node count `N = 3 * L` with `L ≥ 1`, no valid state `(M, K)` (`M + K ≤ 3 * L`) satisfies
the printed Assumption (6)(b) orphan-rollback condition `M ≤ (2 / 3) * N ∧ 3 * L ≤ M`. -/
theorem assumption6b_empty_at_lower_threshold {L M K : ℕ} (hL : 1 ≤ L)
    (hMK : M + K ≤ 3 * L) :
    ¬ ((M : ℝ) ≤ (2 / 3 : ℝ) * (3 * L : ℝ) ∧ 3 * L ≤ M) := by
  rintro ⟨h_le, h_ge⟩
  have hM : M = 3 * L := by omega
  have hL_real : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hM_real : (M : ℝ) = 3 * (L : ℝ) := by exact_mod_cast hM
  rw [hM_real] at h_le
  linarith

/-- Explicit witnesses at `L = 1, N = 5` showing Assumption (6)(b) disagrees with Remark 1
(`kThreshold N ≤ K ∧ M < mThreshold N`):
* `(5, 3, 0)` satisfies Assumption (6)(b) yet Remark 1 classifies it as incomplete voting.
* `(5, 0, 2)` is an orphan-rollback state under Remark 1 yet fails Assumption (6)(b). -/
theorem assumption6b_mismatch_remark1_witness :
    (3 + 0 ≤ 5 ∧ ((3 : ℝ) ≤ (2 / 3 : ℝ) * (5 : ℝ) ∧ 3 * 1 ≤ 3) ∧
      0 < kThreshold 5 ∧ ¬ (mThreshold 5 ≤ 3) ∧
      ¬ (kThreshold 5 ≤ 0 ∧ 3 < mThreshold 5)) ∧
    (0 + 2 ≤ 5 ∧ (kThreshold 5 ≤ 2 ∧ 0 < mThreshold 5) ∧
      ¬ ((0 : ℝ) ≤ (2 / 3 : ℝ) * (5 : ℝ) ∧ 3 * 1 ≤ 0)) := by
  have hm5 : mThreshold 5 = 4 := by simpa using mThreshold_three_mul_add_two 1
  have hk5 : kThreshold 5 = 2 := by simpa using kThreshold_three_mul_add_two 1
  rw [hm5, hk5]
  refine ⟨⟨by omega, ⟨by norm_num, by omega⟩, by omega, by omega, by omega⟩,
    ⟨by omega, ⟨by omega, by omega⟩, ?_⟩⟩
  rintro ⟨_, h⟩
  omega

end Assumption6b

section Theorem1Eq12

/-- For every `L ≥ 1` and `k ≥ 3 * L + 1`, index `1` lies strictly in the pre-voting gap
`1 < 3 * L`, and the actual factor count `(k - 3 * L) + 1` in `R₀ R_{3L} ⋯ R_{k-1}` is strictly
less than the written factor count `k` in Theorem 1 Eq. (12). -/
theorem theorem1_eq12_index_mismatch {L k : ℕ} (hL : 1 ≤ L) (hk : 3 * L + 1 ≤ k) :
    1 < 3 * L ∧ (k - 3 * L) + 1 < k := by
  omega

/-- The actual number of `votingR` blocks `VotingNumLevels L N` is strictly smaller than `3 * N + 2`
whenever `1 ≤ L ≤ N`. -/
theorem theorem1_eq12_numLevels_lt {L N : ℕ} (hL : 1 ≤ L) (hLN : L ≤ N) :
    VotingNumLevels L N < 3 * N + 2 := by
  change 3 * (N - L) + 3 < 3 * N + 2
  omega

end Theorem1Eq12

section Theorem3Eq17

private theorem votingPreDiag_eq (vp : VotingParams) (a b : Fin (3 * vp.L)) :
    votingPreDiag vp a b =
      if a = b then -(vp.μ + if a.val = 0 then 0 else vp.θ)
      else if b.val = a.val + 1 then vp.μ
      else if a.val = b.val + 1 then vp.θ
      else 0 :=
  votingQ1_zero vp a b

/-- Queue idle diagonal block `B₁⁽⁰⁾` of size `b × b` from Eq. (15), with diagonal `-(λ + r₂)`
and superdiagonal `λ`. -/
def queueIdleDiag (b : ℕ) (lam r2 : ℝ) : Matrix (Fin b) (Fin b) ℝ :=
  fun a c ↦
    if a = c then -(lam + r2)
    else if c.val = a.val + 1 then lam
    else 0

/-- Entrywise evaluation of `queueIdleDiag`. -/
@[simp]
theorem queueIdleDiag_apply (b : ℕ) (lam r2 : ℝ) (a c : Fin b) :
    queueIdleDiag b lam r2 a c =
      if a = c then -(lam + r2)
      else if c.val = a.val + 1 then lam
      else 0 := by
  rfl

/-- Queue downward service-completion block `A₂ = r₁ I_b` of size `b × b` from Eq. (15). -/
def queueServiceDown (b : ℕ) (r1 : ℝ) : Matrix (Fin b) (Fin b) ℝ :=
  fun a c ↦ if a = c then r1 else 0

/-- Entrywise evaluation of `queueServiceDown`. -/
@[simp]
theorem queueServiceDown_apply (b : ℕ) (r1 : ℝ) (a c : Fin b) :
    queueServiceDown b r1 a c = if a = c then r1 else 0 := by
  rfl

/-- Even when `b = 3 * vp.L`, `λ = vp.μ`, and `r₂ = vp.θ`, the pre-voting block `A₁⁽⁰⁾`
(`votingPreDiag vp`) and queue idle block `B₁⁽⁰⁾` (`queueIdleDiag (3 * vp.L) vp.μ vp.θ`)
differ at `(0, 0)` (`-vp.μ ≠ -(vp.μ + vp.θ)`). -/
theorem theorem3_eq17_block_entry00_ne {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    let i0 : Fin (3 * vp.L) := ⟨0, by have := hvp.2.2.2.2.2.2.2.1; omega⟩
    votingPreDiag vp i0 i0 = -vp.μ ∧
      queueIdleDiag (3 * vp.L) vp.μ vp.θ i0 i0 = -(vp.μ + vp.θ) ∧
      votingPreDiag vp i0 i0 ≠ queueIdleDiag (3 * vp.L) vp.μ vp.θ i0 i0 := by
  have hθ : 0 < vp.θ := hvp.2.1
  refine ⟨by simp [votingPreDiag_eq], by simp [queueIdleDiag_apply], ?_⟩
  simp only [votingPreDiag_eq, queueIdleDiag_apply, ↓reduceIte]
  linarith

/-- For any valid `vp`, `votingPreDiag vp` (`A₁⁽⁰⁾`) is not equal to
`queueIdleDiag (3 * vp.L) vp.μ vp.θ` (`B₁⁽⁰⁾` at `b = 3 * vp.L, λ = vp.μ, r₂ = vp.θ`). -/
theorem theorem3_eq17_block_ne {vp : VotingParams} (hvp : IsValidVotingParams vp) :
    votingPreDiag vp ≠ queueIdleDiag (3 * vp.L) vp.μ vp.θ := by
  have h00 := theorem3_eq17_block_entry00_ne hvp
  intro h
  apply h00.2.2
  have hi0 := congrFun (congrFun h ⟨0, by have := hvp.2.2.2.2.2.2.2.1; omega⟩)
    ⟨0, by have := hvp.2.2.2.2.2.2.2.1; omega⟩
  exact hi0

/-- For any valid `vp` and any nonnegative vector `w₀` with `0 < w₀ 0` and vector `w₁`
satisfying the true boundary equation `w₀ ᵥ* B₁⁽⁰⁾ + w₁ ᵥ* A₂ = 0` (at `b = 3 * vp.L`,
`λ = vp.μ`, `r₂ = vp.θ`), replacing `B₁⁽⁰⁾` by `A₁⁽⁰⁾` (`votingPreDiag vp`) as printed in
Eq. (19) produces a nonzero residual `(w₀ 0 + w₀ 1) * vp.θ ≠ 0` at coordinate `0`. -/
theorem theorem3_eq17_boundary_residual_ne_zero {vp : VotingParams} (hvp : IsValidVotingParams vp)
    {r1 : ℝ} {w₀ w₁ : Fin (3 * vp.L) → ℝ}
    (hw₀_nonneg : ∀ i, 0 ≤ w₀ i)
    (hw₀_pos : 0 < w₀ ⟨0, by have := hvp.2.2.2.2.2.2.2.1; omega⟩)
    (htrue : w₀ ᵥ* queueIdleDiag (3 * vp.L) vp.μ vp.θ +
      w₁ ᵥ* queueServiceDown (3 * vp.L) r1 = 0) :
    let i0 : Fin (3 * vp.L) := ⟨0, by have := hvp.2.2.2.2.2.2.2.1; omega⟩
    let i1 : Fin (3 * vp.L) := ⟨1, by have := hvp.2.2.2.2.2.2.2.1; omega⟩
    (w₀ ᵥ* votingPreDiag vp + w₁ ᵥ* queueServiceDown (3 * vp.L) r1) i0 =
        (w₀ i0 + w₀ i1) * vp.θ ∧
      (w₀ ᵥ* votingPreDiag vp + w₁ ᵥ* queueServiceDown (3 * vp.L) r1) i0 ≠ 0 := by
  have hL : 1 ≤ vp.L := hvp.2.2.2.2.2.2.2.1
  have hθ : 0 < vp.θ := hvp.2.1
  let i0 : Fin (3 * vp.L) := ⟨0, by omega⟩
  let i1 : Fin (3 * vp.L) := ⟨1, by omega⟩
  have htrue0 : (w₀ ᵥ* queueIdleDiag (3 * vp.L) vp.μ vp.θ) i0 +
      (w₁ ᵥ* queueServiceDown (3 * vp.L) r1) i0 = 0 := by
    simpa [Pi.add_apply] using congrFun htrue i0
  have hdiff : (w₀ ᵥ* votingPreDiag vp + w₁ ᵥ* queueServiceDown (3 * vp.L) r1) i0 =
      ∑ a : Fin (3 * vp.L),
        w₀ a * (votingPreDiag vp a i0 - queueIdleDiag (3 * vp.L) vp.μ vp.θ a i0) := by
    have hw1 : (w₁ ᵥ* queueServiceDown (3 * vp.L) r1) i0 =
        -(w₀ ᵥ* queueIdleDiag (3 * vp.L) vp.μ vp.θ) i0 := by linarith
    rw [Pi.add_apply, hw1, ← sub_eq_add_neg]
    simp only [Matrix.vecMul, dotProduct]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hcol : ∀ a : Fin (3 * vp.L),
      w₀ a * (votingPreDiag vp a i0 - queueIdleDiag (3 * vp.L) vp.μ vp.θ a i0) =
        (if a = i0 then w₀ i0 * vp.θ else 0) + (if a = i1 then w₀ i1 * vp.θ else 0) := by
    intro a
    by_cases ha0 : a = i0
    · subst ha0
      have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      simp only [votingPreDiag_eq, queueIdleDiag_apply, ↓reduceIte, hne, i0]
      ring
    · by_cases ha1 : a = i1
      · subst ha1
        have hne : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
        simp [votingPreDiag_eq, queueIdleDiag_apply, hne, i0, i1]
      · have ha_ge2 : 2 ≤ a.val := by
          have ha0' : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h)
          have ha1' : a.val ≠ 1 := fun h ↦ ha1 (Fin.ext h)
          omega
        have h0 : ¬ (i0.val = a.val + 1) := by simp [i0]
        have h1 : ¬ (a.val = i0.val + 1) := by simp [i0]; omega
        simp only [votingPreDiag_eq, queueIdleDiag_apply, ha0, ha1, ↓reduceIte, h0, h1,
          sub_zero, mul_zero, add_zero]
  have hsum : (∑ a : Fin (3 * vp.L),
      w₀ a * (votingPreDiag vp a i0 - queueIdleDiag (3 * vp.L) vp.μ vp.θ a i0)) =
      (w₀ i0 + w₀ i1) * vp.θ := by
    rw [Finset.sum_congr rfl fun a _ ↦ hcol a, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hval : (w₀ ᵥ* votingPreDiag vp + w₁ ᵥ* queueServiceDown (3 * vp.L) r1) i0 =
      (w₀ i0 + w₀ i1) * vp.θ := hdiff.trans hsum
  refine ⟨hval, ?_⟩
  rw [hval]
  have hsum_pos : 0 < w₀ i0 + w₀ i1 := add_pos_of_pos_of_nonneg hw₀_pos (hw₀_nonneg i1)
  exact ne_of_gt (mul_pos hsum_pos hθ)

/-- Non-vacuity witness for `theorem3_eq17_boundary_residual_ne_zero` at concrete valid parameters
`L = N = 1, μ = θ = γ = β = 1, p = q = 1/2, r₁ = 1`. -/
theorem theorem3_eq17_concrete_witness :
    let vp : VotingParams := ⟨1, 1, 1, 1, 1 / 2, 1 / 2, 1, 1⟩
    let w₀ : Fin (3 * vp.L) → ℝ := fun _ ↦ 1
    let w₁ : Fin (3 * vp.L) → ℝ := fun i ↦ if i.val = 0 then 2 else 1
    let i0 : Fin (3 * vp.L) := ⟨0, by decide⟩
    IsValidVotingParams vp ∧ (∀ i, 0 ≤ w₀ i) ∧ 0 < w₀ i0 ∧
      w₀ ᵥ* queueIdleDiag (3 * vp.L) vp.μ vp.θ + w₁ ᵥ* queueServiceDown (3 * vp.L) 1 = 0 ∧
      (w₀ ᵥ* votingPreDiag vp + w₁ ᵥ* queueServiceDown (3 * vp.L) 1) i0 = 2 := by
  refine ⟨by rw [isValidVotingParams_def]; norm_num, fun _ ↦ zero_le_one, zero_lt_one, ?_, ?_⟩
  · ext c
    fin_cases c <;>
      simp [queueIdleDiag_apply, queueServiceDown_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_three]
    norm_num
  · simp [votingPreDiag_eq, queueServiceDown_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

end Theorem3Eq17

end Papers.arxiv_2210_14003
