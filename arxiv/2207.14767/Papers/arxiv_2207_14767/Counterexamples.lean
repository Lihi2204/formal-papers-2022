module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Eising, Shenyu Liu, Sonia Martinez,
   Jorge Cortes, "Using data informativity for online stabilization of unknown switched linear
   systems", arXiv:2207.14767, https://arxiv.org/abs/2207.14767. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14767.Stability

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Closed-Loop Stability Counterexamples and Joint Non-Vacuity Witness

Machine-checked closed-loop counterexamples under all standing assumptions of Theorem 4.1
(`\label{thm:stability_control}`) of Eising, Liu, Martínez, and Cortés (`arXiv:2207.14767v2`),
together with a concrete 2D two-mode (`n = 2, m = 1, p = 2`) joint intended-domain non-vacuity
witness with unidentifiable open-loop-unstable dynamics and infinitely many switches.

## Main declarations

- **Closed-loop counterexamples**:
  `Papers.arxiv_2207_14767.stability_lam_u_lt_lam_counterexample`,
  `Papers.arxiv_2207_14767.stability_trigger_step_counterexample`.
- **Joint intended-domain non-vacuity witness**:
  `Papers.arxiv_2207_14767.exists_closedLoop_stability_witness_fin_two`.

## Source correspondence

- Theorem 4.1 (`\label{thm:stability_control}`, `\label{def:mu}`, `\label{ADT_AAT_condition}`,
  `\label{ISS-estimate}`, `\label{eq:a-b}`):
  `Papers.arxiv_2207_14767.stability_lam_u_lt_lam_counterexample`,
  `Papers.arxiv_2207_14767.stability_trigger_step_counterexample`,
  `Papers.arxiv_2207_14767.exists_closedLoop_stability_witness_fin_two`.

## Formalization notes

1. `Papers.arxiv_2207_14767.stability_lam_u_lt_lam_counterexample` constructs a controllable,
   uniformly stabilizable 1D two-mode closed-loop system satisfying Assumptions 1, 2, and 3 (`N₀ = 1
   ≥ 1, τ = 2 ≥ 1, T₀ = 2 ≥ 0, η = 1 / 2 ∈ [0, 1]`), `0 < lam_u < lam`, `0 < k`, `0 ≤ mdLMI`, and
   `HasStabilityRateCondition`, where both `a ∈ (lam, 1)` and `\eqref{ISS-estimate}` at `t = 2`
   fail.
2. `Papers.arxiv_2207_14767.stability_trigger_step_counterexample` constructs a controllable,
   uniformly stabilizable 1D two-mode closed-loop system satisfying Assumptions 1, 2, and 3,
   `lam ≤ lam_u`, `0 < k`, `0 ≤ mdLMI`, and `HasStabilityRateCondition` with `P = 1`
   (`modeJumpFactor P = 1`), where the stale feedback gain at trigger step `t = 2` violates
   `\eqref{ISS-estimate}` at `t = 3` under `μ = modeJumpFactor P`.
-/

@[expose] public section

noncomputable section

open Matrix Real
open scoped MatrixOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2207_14767

/-! ### Closed-Loop Counterexamples and Joint Intended-Domain Non-Vacuity Witness -/

section CounterexamplesAndWitness

private lemma modeJumpFactor_const_one {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    modeJumpFactor (fun _ : Fin p ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  have hinv1 : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) * (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ =
      diagonal (fun _ : Fin n ↦ (1 : ℝ)) := by
    rw [hinv1, Matrix.mul_one]
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [modeJumpFactor_def, dite_eq_left_of_eq_true (eq_true ⟨hn, hp⟩)]
  refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ ?_) ?_
  · rw [h1, l2_opNorm_diagonal]
    simp
  · have hle := Finset.le_sup' (s := (Finset.univ : Finset (Fin p × Fin p)))
      (fun q ↦ ‖(1 : Matrix (Fin n) (Fin n) ℝ) * (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹‖)
      (Finset.mem_univ (⟨0, hp⟩, ⟨0, hp⟩))
    have hnorm1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ) * (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹‖ = 1 := by
      rw [h1, l2_opNorm_diagonal]
      simp
    linarith

private lemma minEigenvalue_const_one_fin1 {p : ℕ} (hp : 0 < p) :
    minEigenvalue (fun _ : Fin p ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  rw [minEigenvalue_def, dite_eq_left_of_eq_true (eq_true ⟨Nat.zero_lt_one, hp⟩)]
  have h1 : Matrix.minEig (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := Matrix.minEig_one
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun _ _ ↦ le_of_eq h1.symm)
  have hle := Finset.inf'_le (s := (Finset.univ : Finset (Fin p)))
    (fun _ ↦ Matrix.minEig (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Finset.mem_univ ⟨0, hp⟩)
  linarith

private lemma maxEigenvalue_const_one_fin1 {p : ℕ} (hp : 0 < p) :
    maxEigenvalue (fun _ : Fin p ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  rw [maxEigenvalue_def, dite_eq_left_of_eq_true (eq_true ⟨Nat.zero_lt_one, hp⟩)]
  have h1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    have hdiag : (1 : Matrix (Fin 1) (Fin 1) ℝ) = diagonal (fun _ ↦ 1) := by
      ext i j; fin_cases i; fin_cases j; rfl
    rw [hdiag, l2_opNorm_diagonal]
    simp
  refine le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_of_eq h1) ?_
  have hle := Finset.le_sup' (s := (Finset.univ : Finset (Fin p)))
    (fun _ ↦ ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖) (Finset.mem_univ ⟨0, hp⟩)
  linarith

private lemma mdLMI_nonneg_of_quad {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {lam_u k : ℝ} (hP : P.PosDef)
    (hq : ∀ (vx : Fin n → ℝ) (vu : Fin m → ℝ),
      (A *ᵥ vx + B *ᵥ vu) ⬝ᵥ P *ᵥ (A *ᵥ vx + B *ᵥ vu) ≤
        lam_u * (vx ⬝ᵥ P *ᵥ vx) + k * (vu ⬝ᵥ vu)) :
    0 ≤ mdLMI A B P lam_u k := by
  let _ : Invertible P := hP.isUnit.invertible
  have hPinv_pd : P⁻¹.PosDef := hP.inv
  rw [Matrix.nonneg_iff_posSemidef, mdLMI_def, ← conjTranspose_eq_transpose_of_trivial,
    hPinv_pd.posSemidef_fromBlocks_iff_quadOverLin_le _ _, Matrix.quadOverLin_def,
    conjTranspose_eq_transpose_of_trivial, Matrix.inv_inv_of_invertible, Matrix.le_iff]
  have hsymm :
      (fromBlocks (lam_u • P) 0 0 (k • (1 : Matrix (Fin m) (Fin m) ℝ)) -
        (fromCols A B)ᵀ * P * fromCols A B).IsHermitian := by
    have hPsym : Pᵀ = P := (isHermitian_iff_isSymm.mp hP.isHermitian).eq
    rw [isHermitian_iff_isSymm, IsSymm, transpose_sub, fromBlocks_transpose, transpose_smul,
      transpose_smul, transpose_one, hPsym, transpose_mul, transpose_mul, transpose_transpose,
      hPsym, Matrix.mul_assoc]
    simp only [transpose_zero]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v ↦ ?_
  let vx : Fin n → ℝ := v ∘ Sum.inl
  let vu : Fin m → ℝ := v ∘ Sum.inr
  have hv : v = vx ⊕ᵥ vu := (Sum.elim_comp_inl_inr v).symm
  rw [hv, star_trivial, sub_mulVec, dotProduct_sub]
  have hdiag :
      (vx ⊕ᵥ vu) ⬝ᵥ fromBlocks (lam_u • P) 0 0
          (k • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ (vx ⊕ᵥ vu) =
        lam_u * (vx ⬝ᵥ P *ᵥ vx) + k * (vu ⬝ᵥ vu) := by
    rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero,
      zero_mulVec, zero_add, sumElim_dotProduct_sumElim, smul_mulVec, smul_mulVec, one_mulVec,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hcross :
      (vx ⊕ᵥ vu) ⬝ᵥ ((fromCols A B)ᵀ * P * fromCols A B) *ᵥ (vx ⊕ᵥ vu) =
        (A *ᵥ vx + B *ᵥ vu) ⬝ᵥ P *ᵥ (A *ᵥ vx + B *ᵥ vu) := by
    have hAB : fromCols A B *ᵥ (vx ⊕ᵥ vu) = A *ᵥ vx + B *ᵥ vu := by
      rw [fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, hAB]
  rw [hdiag, hcross]
  linarith [hq vx vu]

/-- Closed-loop counterexample showing that Theorem 4.1 (`\label{thm:stability_control}`) fails
when `0 < lam_u < lam`: in a controllable 1D 2-mode system (`(A 0, B 0) = (0, 1)`,
`(A 1, B 1) = (0, 2)`, `K = 0`, `P = 1`, `lam = 1 / 2`, `lam_u = 1 / 64`, `k = 4`, `u_max = 1`,
`N₀ = 1`, `τ = 2`, `T₀ = 2`, `η = 1 / 2`, `σ ≡ 1`, `x₀ = 0`), all standing Assumptions 1, 2, and 3,
`0 ≤ mdLMI`, `HasStabilityRateCondition`, and `IsClosedLoopTrajectory` hold with
`effectiveJumpFactor A B K P = modeJumpFactor P = 1`, yet both `stabilityRate ∈ Set.Ioo lam 1`
(`a = 1 / 8 < 1 / 2 = lam`) and the ISS bound `\eqref{ISS-estimate}` at `t = 2` fail. -/
theorem stability_lam_u_lt_lam_counterexample :
    let T : Fin 2 → ℕ := fun _ ↦ 2
    let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun m ↦ if m = 0 then 1 else (2 : ℝ) • 1
    let X : ∀ i : Fin 2, Matrix (Fin 1) (Fin (T i + 1)) ℝ := fun m ↦ Matrix.of fun _ j ↦
      if j.1 = 0 then 1 else if j.1 = 1 then 0 else if m = 0 then 1 else 2
    let X_minus : ∀ i : Fin 2, Matrix (Fin 1) (Fin (T i)) ℝ := fun i ↦ trajXMinus (X i)
    let X_plus : ∀ i : Fin 2, Matrix (Fin 1) (Fin (T i)) ℝ := fun i ↦ trajXPlus (X i)
    let U_minus : ∀ i : Fin 2, Matrix (Fin 1) (Fin (T i)) ℝ := fun _ ↦ Matrix.of fun _ j ↦
      if j.1 = 0 then 0 else 1
    let K : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let P : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let lam : ℝ := 1 / 2
    let lam_u : ℝ := 1 / 64
    let k : ℝ := 4
    let u_max : ℝ := 1
    let N₀ : ℝ := 1
    let τ : ℝ := 2
    let T₀ : ℝ := 2
    let η : ℝ := 1 / 2
    let σ : ℕ → Fin 2 := fun _ ↦ 1
    let x₀ : Fin 1 → ℝ := 0
    let x : ℕ → Fin 1 → ℝ := fun t ↦ if t = 2 then (fun _ ↦ 2) else 0
    let u : ℕ → Fin 1 → ℝ := fun t ↦ if t = 1 then (fun _ ↦ 1) else 0
    let isMD : ℕ → Bool := fun t ↦ decide (t ≤ 1)
    let σ_ctrl : ℕ → Fin 2 := fun _ ↦ 1
    let μ : ℝ := effectiveJumpFactor A B K P
    let a : ℝ := stabilityRate lam lam_u μ τ η
    let b : ℝ := stabilityOffset lam lam_u μ N₀ τ T₀ η
    0 < lam_u ∧ 0 < k ∧ 0 < u_max ∧
      IsModeDataInformative X_plus X_minus U_minus lam ∧
      HasControllableIncompatibleInit A B X_plus X_minus U_minus ∧
      IsConsistentModeInit A B X_plus X_minus U_minus ∧
      (∀ i, (P i).PosDef) ∧
      (∀ i, 0 ≤ mdLMI (A i) (B i) (P i) lam_u k) ∧
      μ = modeJumpFactor P ∧
      HasNoMDModeSwitch σ isMD ∧
      HasADT (mdStartSet isMD) N₀ τ ∧
      HasAAT (mdPhaseSet isMD) T₀ η ∧
      HasStabilityRateCondition lam lam_u μ τ η ∧
      IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀ x u isMD σ_ctrl ∧
      a ∉ Set.Ioo lam 1 ∧
      Real.sqrt ((maxEigenvalue P * lam * b) / (minEigenvalue P * a)) *
          a ^ ((2 : ℝ) / 2) * ‖WithLp.toLp 2 x₀‖ +
        u_max * Real.sqrt ((b * k) / (minEigenvalue P * (1 - a))) <
        ‖WithLp.toLp 2 (x 2)‖ := by
  intro T A B X X_minus X_plus U_minus K P lam lam_u k u_max N₀ τ T₀ η σ x₀ x u isMD σ_ctrl μ a b
  have hcons : IsConsistentModeInit A B X_plus X_minus U_minus := by
    rw [isConsistentModeInit_iff]
    intro i
    rw [mem_consistentSystems_iff]
    ext r j
    fin_cases i <;> fin_cases r <;> fin_cases j <;>
      simp [T, X_plus, X_minus, X, U_minus, A, B]
  have hsys_eq : ∀ (i : Fin 2) (A' B' : Matrix (Fin 1) (Fin 1) ℝ),
      (A', B') ∈ consistentSystems (X_plus i) (X_minus i) (U_minus i) →
        A' = A i ∧ B' = B i := by
    intro i A' B' hAB
    rw [mem_consistentSystems_iff] at hAB
    have h0 := congrFun₂ hAB 0 ⟨0, by simp [T]⟩
    have h1 := congrFun₂ hAB 0 ⟨1, by simp [T]⟩
    refine ⟨?_, ?_⟩
    · ext r s; fin_cases i <;> fin_cases r <;> fin_cases s <;>
        · simp [T, X_plus, X_minus, X, U_minus, A, Matrix.mul_apply] at h0 h1 ⊢; linarith
    · ext r s; fin_cases i <;> fin_cases r <;> fin_cases s <;>
        · simp [T, X_plus, X_minus, X, U_minus, B, Matrix.mul_apply] at h0 h1 ⊢; linarith
  have hP : ∀ i : Fin 2, (P i).PosDef := fun _ ↦ PosDef.one
  have hinit1 : IsModeDataInformative X_plus X_minus U_minus lam := by
    rw [isModeDataInformative_iff]
    refine ⟨⟨by norm_num [lam], by norm_num [lam]⟩, fun i ↦ ?_⟩
    rw [isInformativeForUniformStabilization_iff]
    refine ⟨K i, P i, hP i, fun A' B' hAB' ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := hsys_eq i A' B' hAB'
    rw [Matrix.le_iff]
    have hdiff : lam • P i - (A i + B i * K i)ᵀ * P i * (A i + B i * K i) =
        diagonal (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) := by
      ext r s; fin_cases r; fin_cases s; simp [A, K, P, lam]
    rw [hdiff]
    exact PosSemidef.diagonal fun _ ↦ by norm_num
  have hinit2 : HasControllableIncompatibleInit A B X_plus X_minus U_minus := by
    rw [hasControllableIncompatibleInit_iff]
    refine ⟨fun i ↦ ?_, fun i j hij hcomp ↦ ?_⟩
    · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
      intro v
      let u₀ : Fin 1 → ℝ := fun _ ↦ if i = 0 then v 0 else v 0 / 2
      have hv : v = (A i ^ 0 * B i) *ᵥ u₀ := by
        rw [pow_zero, Matrix.one_mul]
        ext r; fin_cases r; fin_cases i
        · simp [B, u₀, mulVec, dotProduct]
        · simp [B, u₀, mulVec, dotProduct]; ring
      rw [hv]
      exact Matrix.pow_mul_mulVec_mem_reachableSubmodule (A i) (B i) 0 u₀
    · rw [areCompatibleData_iff] at hcomp
      obtain ⟨⟨A', B'⟩, hi, hj⟩ := hcomp
      have hBi := (hsys_eq i A' B' hi).2
      have hBj := (hsys_eq j A' B' hj).2
      have heq := congrFun₂ (hBi.symm.trans hBj) 0 0
      (fin_cases i <;> fin_cases j <;> simp at hij); all_goals norm_num [B] at heq
  have hLMI : ∀ i : Fin 2, 0 ≤ mdLMI (A i) (B i) (P i) lam_u k := fun i ↦
    mdLMI_nonneg_of_quad (hP i) fun vx vu ↦ by
      fin_cases i <;>
        · simp [P, A, B, lam_u, k, mulVec, dotProduct]
          nlinarith [sq_nonneg (vx 0), sq_nonneg (vu 0)]
  have hm_eq : modeJumpFactor P = 1 := modeJumpFactor_const_one Nat.zero_lt_one (by decide)
  have ht_eq : triggerJumpFactor A B K P = 1 := by
    rw [triggerJumpFactor_def, dite_eq_left_of_eq_true (eq_true (by decide : 0 < 2))]
    refine max_eq_left (Finset.sup'_le _ _ fun q _ ↦ ?_)
    have h0 : ((A q.2.1 + B q.2.1 * K q.1)ᵀ * P q.2.2 *
        (A q.2.1 + B q.2.1 * K q.1)) * (P q.1)⁻¹ = 0 := by
      simp [A, K]
    rw [h0, norm_zero]
    exact zero_le_one
  have hμ_mode : μ = modeJumpFactor P := by
    dsimp [μ]
    rw [effectiveJumpFactor_def, hm_eq, ht_eq, max_self]
  have hμ_one : μ = 1 := hμ_mode.trans hm_eq
  have hnomd : HasNoMDModeSwitch σ isMD := fun _ _ _ ↦ rfl
  classical
  have hadt : HasADT (mdStartSet isMD) N₀ τ := by
    refine ⟨le_rfl, by norm_num [τ], fun t_a t_b _ ↦ ?_⟩
    rw [switchCount_def]
    have hsub : mdStartSet isMD ⊆ ({0} : Set ℕ) := by
      rintro r (⟨rfl, _⟩ | ⟨r', rfl, hr0, hr1⟩)
      · exact rfl
      · simp only [isMD, decide_eq_false_iff_not, decide_eq_true_eq] at hr0 hr1
        omega
    have hcard : (@Finset.filter ℕ (· ∈ mdStartSet isMD) (Classical.decPred _)
        (Finset.Ico t_a t_b)).card ≤ 1 := by
      refine (Finset.card_le_card (t := ({0} : Finset ℕ)) fun r hr ↦ ?_).trans (by simp)
      simp only [Finset.mem_filter] at hr
      simpa using hsub hr.2
    have hcast : ((@Finset.filter ℕ (· ∈ mdStartSet isMD) (Classical.decPred _)
        (Finset.Ico t_a t_b)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    have hpos : (0 : ℝ) ≤ ((t_b - t_a : ℕ) : ℝ) / τ :=
      div_nonneg (Nat.cast_nonneg _) (by norm_num [τ])
    dsimp [N₀]
    linarith
  have haat : HasAAT (mdPhaseSet isMD) T₀ η := by
    refine ⟨by norm_num [T₀], ⟨by norm_num [η], by norm_num [η]⟩, fun t_a t_b _ ↦ ?_⟩
    rw [activeDuration_eq_filter_card]
    have hcard : (@Finset.filter ℕ (· ∈ mdPhaseSet isMD) (Classical.decPred _)
        (Finset.Ico t_a t_b)).card ≤ 2 := by
      refine (Finset.card_le_card (t := Finset.range 2) fun r hr ↦ ?_).trans (by simp)
      simp only [Finset.mem_filter, mem_mdPhaseSet_iff, isMD, decide_eq_true_eq] at hr
      exact Finset.mem_range.mpr (by omega)
    have hcast : ((@Finset.filter ℕ (· ∈ mdPhaseSet isMD) (Classical.decPred _)
        (Finset.Ico t_a t_b)).card : ℝ) ≤ 2 := by exact_mod_cast hcard
    have hpos : (0 : ℝ) ≤ η * ((t_b - t_a : ℕ) : ℝ) :=
      mul_nonneg (by norm_num [η]) (Nat.cast_nonneg _)
    dsimp [T₀]
    linarith
  have hcond : HasStabilityRateCondition lam lam_u μ τ η := by
    rw [hμ_one, hasStabilityRateCondition_iff, Real.log_one]
    have hlog_neg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hlog_u : Real.log lam_u = 6 * Real.log (1 / 2 : ℝ) := by
      have hpow : lam_u = (1 / 2 : ℝ) ^ (6 : ℕ) := by norm_num [lam_u]
      rw [hpow, Real.log_pow]
      norm_num
    rw [hlog_u]
    dsimp [lam, τ, η]
    have hne : Real.log (1 / 2 : ℝ) ≠ 0 := hlog_neg.ne
    have hval : (1 - 6 * Real.log (1 / 2 : ℝ) / Real.log (1 / 2 : ℝ)) * (1 / 2) +
        (1 - 0 / Real.log (1 / 2 : ℝ)) * (1 / 2) = -2 := by
      field_simp [hne]; ring
    linarith
  have htraj : IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max
      σ x₀ x u isMD σ_ctrl := by
    refine ⟨rfl, rfl, fun t ↦ ?_, fun t ↦ ?_⟩
    · ext r; fin_cases r
      by_cases ht1 : t = 1
      · subst ht1; simp [x, u, σ, A, B, mulVec, dotProduct]
      · have hne2 : t + 1 ≠ 2 := by omega
        simp [x, u, σ, A, B, ht1, hne2]
    · by_cases ht0 : t = 0
      · subst ht0
        have his0 : isMD 0 = true := rfl
        simp only [his0, ↓reduceIte, mdPhaseStart_zero, Nat.zero_add, Nat.sub_zero]
        refine ⟨?_, Or.inr ⟨?_, rfl⟩⟩
        · rw [isModeDetectionInput_iff]
          simp [u]
        · have hM1 : matchingModes X_plus X_minus U_minus x u 1 = Finset.univ := by
            ext i
            simp only [Finset.mem_univ, iff_true, mem_matchingModes_iff, areCompatibleData_iff]
            refine ⟨(A i, B i), hcons i, ?_⟩
            rw [mem_consistentSystems_online_iff]
            intro r hr
            have hr0 : r = 0 := by omega
            subst hr0
            simp [x, u, A, B]
          simp [hM1]
      · by_cases ht1 : t = 1
        · subst ht1
          have his1 : isMD 1 = true := rfl
          have hstart1 : mdPhaseStart isMD 1 = 0 := rfl
          simp only [his1, ↓reduceIte, hstart1, Nat.zero_add, Nat.sub_zero]
          refine ⟨?_, Or.inl ⟨1, ?_, rfl, rfl⟩⟩
          · rw [isModeDetectionInput_iff]
            have hxm0 : onlineXMinus x 1 = 0 := by
              ext r s; fin_cases r; fin_cases s; simp [x]
            have hum0 : onlineUMinus u 1 = 0 := by
              ext r s; fin_cases r; fin_cases s; simp [u]
            have hguard : 0 < (1 : ℕ) ∧
                x 1 ∈ LinearMap.range (onlineXMinus x 1).mulVecLin ∧
                ∃ (ξ : Fin 1 → ℝ) (η : Fin 1 → ℝ),
                  (onlineXMinus x 1)ᵀ *ᵥ ξ + (onlineUMinus u 1)ᵀ *ᵥ η = 0 ∧ η ≠ 0 := by
              refine ⟨Nat.zero_lt_one, ?_, 0, fun _ ↦ 1, ?_, ?_⟩
              · have hx1 : x 1 = 0 := rfl
                rw [hx1]
                exact Submodule.zero_mem _
              · simp [hxm0, hum0]
              · intro h0; have := congrFun h0 0; norm_num at this
            rw [ite_eq_left hguard]
            refine ⟨?_, 0, fun _ ↦ 1, by simp [hxm0, hum0],
              fun h0 ↦ by have := congrFun h0 0; norm_num at this, ?_⟩
            · change ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ≤ u_max
              rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num [u_max]), PiLp.norm_sq_eq_of_L2]
              norm_num [u_max]
            · simp [u, dotProduct]
          · ext i
            simp only [Finset.mem_singleton, mem_matchingModes_iff, areCompatibleData_iff]
            constructor
            · rintro ⟨⟨A', B'⟩, hinit_i, hon⟩
              obtain ⟨rfl, rfl⟩ := hsys_eq i A' B' hinit_i
              rw [mem_consistentSystems_online_iff] at hon
              have hstep1 := congrFun (hon 1 (by omega)) 0
              fin_cases i
              · norm_num [x, u, A, B, mulVec, dotProduct] at hstep1
              · rfl
            · rintro rfl
              refine ⟨(A 1, B 1), hcons 1, ?_⟩
              rw [mem_consistentSystems_online_iff]
              intro r hr
              have : r = 0 ∨ r = 1 := by omega
              rcases this with rfl | rfl <;>
                · ext s; fin_cases s; simp [x, u, A, B, mulVec, dotProduct]
        · have his_f : isMD t = false := by
            simp only [isMD, decide_eq_false_iff_not]; omega
          have his_f1 : isMD (t + 1) = false := by
            simp only [isMD, decide_eq_false_iff_not]; omega
          simp only [his_f, Bool.false_eq_true, ↓reduceIte]
          have hu_t : u t = K (σ_ctrl t) *ᵥ x t := by simp [u, ht1, K]
          have hnot_trig : ¬ IsStabilizationTrigger P lam x σ_ctrl t := by
            rw [isStabilizationTrigger_iff, not_lt]
            have hx_succ : x (t + 1) = 0 := by
              have hne2 : t + 1 ≠ 2 := by omega
              simp [x, hne2]
            rw [hx_succ, mulVec_zero, dotProduct_zero]
            exact mul_nonneg (by norm_num [lam])
              (by simpa only [star_trivial] using
                (hP (σ_ctrl t)).posSemidef.dotProduct_mulVec_nonneg _)
          simp only [hnot_trig, ↓reduceIte]
          exact ⟨hu_t, his_f1, rfl⟩
  have hrpow_prod : (2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 32 : ℝ) ^ (1 / 2 : ℝ) = 1 / 4 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    have h16 : (2 : ℝ) * (1 / 32 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h16, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have ha_val : a = 1 / 8 := by
    dsimp [a]
    rw [stabilityRate_def, hμ_one]
    dsimp [lam, lam_u, τ, η]
    have h2 : (1 / (1 / 2 : ℝ)) = (2 : ℝ) := by norm_num
    have h32 : ((1 / 64 : ℝ) / (1 / 2 : ℝ)) = (1 / 32 : ℝ) := by norm_num
    rw [h2, h32, mul_assoc, hrpow_prod]
    norm_num
  have hb_val : b = 1 / 2048 := by
    dsimp [b]
    rw [stabilityOffset_def, hμ_one]
    dsimp [lam, lam_u, N₀, τ, T₀, η]
    have h2 : (1 / (1 / 2 : ℝ)) = (2 : ℝ) := by norm_num
    have h32 : ((1 / 64 : ℝ) / (1 / 2 : ℝ)) = (1 / 32 : ℝ) := by norm_num
    rw [h2, h32, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 32), Real.rpow_one]
    have hsq : (1 / 32 : ℝ) ^ (2 : ℝ) = 1 / 1024 := by norm_num
    rw [hsq]
    calc (2 : ℝ) ^ (1 / 2 : ℝ) * 2 * ((1 / 32 : ℝ) ^ (1 / 2 : ℝ) * (1 / 1024))
        = ((2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 32 : ℝ) ^ (1 / 2 : ℝ)) * (2 * (1 / 1024)) := by ring
      _ = 1 / 2048 := by rw [hrpow_prod]; norm_num
  have ha_not_mem : a ∉ Set.Ioo lam 1 := by
    rw [ha_val]
    intro hmem
    have := hmem.1
    norm_num [lam] at this
  have hiss_fail :
      Real.sqrt ((maxEigenvalue P * lam * b) / (minEigenvalue P * a)) *
          a ^ ((2 : ℝ) / 2) * ‖WithLp.toLp 2 x₀‖ +
        u_max * Real.sqrt ((b * k) / (minEigenvalue P * (1 - a))) <
        ‖WithLp.toLp 2 (x 2)‖ := by
    have hx0_norm : ‖WithLp.toLp 2 x₀‖ = 0 := by
      change ‖(0 : EuclideanSpace ℝ (Fin 1))‖ = 0
      exact norm_zero
    have hx2_norm : ‖WithLp.toLp 2 (x 2)‖ = 2 := by
      have hx2 : x 2 = (fun _ : Fin 1 ↦ (2 : ℝ)) := rfl
      rw [hx2]
      have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))‖ ^ 2 = (2 : ℝ) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)))]
    have hmin_eq : minEigenvalue P = 1 := minEigenvalue_const_one_fin1 (by decide)
    rw [hx0_norm, hx2_norm, mul_zero, zero_add, hmin_eq, ha_val, hb_val]
    dsimp [u_max, k]
    rw [one_mul]
    have hlt : ((1 / 2048 : ℝ) * 4) / (1 * (1 - 1 / 8)) < (2 : ℝ) ^ 2 := by norm_num
    exact (Real.sqrt_lt' (by norm_num)).mpr hlt
  exact ⟨by norm_num [lam_u], by norm_num [k], by norm_num [u_max], hinit1, hinit2, hcons, hP,
    hLMI, hμ_mode, hnomd, hadt, haat, hcond, htraj, ha_not_mem, hiss_fail⟩

/-- Closed-loop counterexample showing that Theorem 4.1 (`\label{thm:stability_control}`) fails
under `μ = modeJumpFactor P` due to the stale feedback gain applied at a stabilization trigger step:
in a controllable 1D 2-mode system (`(A 0, B 0) = (1, 1 / 2000)`, `(A 1, B 1) = (1, 1)`,
`K 0 = -2000`, `K 1 = -1`, `P = 1`, `lam = 1 / 4`, `lam_u = 4`, `k = 2`, `u_max = 1`, `N₀ = 2`,
`τ = 4`, `T₀ = 4`, `η = 1 / 8`, `x₀ = ![10]`, `σ t = if t ≤ 1 then 0 else 1`), all Assumptions 1,
2, and 3, `lam ≤ lam_u`, `0 ≤ mdLMI`, `HasStabilityRateCondition`, and `IsClosedLoopTrajectory` hold
with `modeJumpFactor P = 1`, yet at `t = 3` (immediately after trigger step `t = 2`) the ISS bound
`\eqref{ISS-estimate}` evaluated with `μ = modeJumpFactor P` is violated. -/
theorem stability_trigger_step_counterexample :
    let T : Fin 2 → ℕ := fun _ ↦ 2
    let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun m ↦
      if m = 0 then (1 / 2000 : ℝ) • 1 else 1
    let X : ∀ i : Fin 2, Matrix (Fin 1) (Fin (T i + 1)) ℝ := fun _ ↦ Matrix.of fun _ j ↦
      if j.1 = 2 then 2 else 1
    let X_minus : ∀ i : Fin 2, Matrix (Fin 1) (Fin (T i)) ℝ := fun i ↦ trajXMinus (X i)
    let X_plus : ∀ i : Fin 2, Matrix (Fin 1) (Fin (T i)) ℝ := fun i ↦ trajXPlus (X i)
    let U_minus : ∀ i : Fin 2, Matrix (Fin 1) (Fin (T i)) ℝ := fun m ↦ Matrix.of fun _ j ↦
      if j.1 = 0 then 0 else if m = 0 then 2000 else 1
    let K : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun m ↦
      if m = 0 then (-2000 : ℝ) • 1 else (-1 : ℝ) • 1
    let P : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let lam : ℝ := 1 / 4
    let lam_u : ℝ := 4
    let k : ℝ := 2
    let u_max : ℝ := 1
    let N₀ : ℝ := 2
    let τ : ℝ := 4
    let T₀ : ℝ := 4
    let η : ℝ := 1 / 8
    let σ : ℕ → Fin 2 := fun t ↦ if t ≤ 1 then 0 else 1
    let x₀ : Fin 1 → ℝ := fun _ ↦ 10
    let x : ℕ → Fin 1 → ℝ := fun t ↦
      if t ≤ 1 then (fun _ ↦ 10)
      else if t = 2 then (fun _ ↦ 20001 / 2000)
      else if t ≤ 4 then (fun _ ↦ -39981999 / 2000)
      else if t = 5 then (fun _ ↦ -39979999 / 2000)
      else 0
    let u : ℕ → Fin 1 → ℝ := fun t ↦
      if t = 1 then (fun _ ↦ 1)
      else if t = 2 then (fun _ ↦ -20001)
      else if t = 4 then (fun _ ↦ 1)
      else if t = 5 then (fun _ ↦ 39979999 / 2000)
      else 0
    let isMD : ℕ → Bool := fun t ↦ decide (t ≤ 1 ∨ t = 3 ∨ t = 4)
    let σ_ctrl : ℕ → Fin 2 := fun t ↦ if t ≤ 4 then 0 else 1
    let μ : ℝ := modeJumpFactor P
    let a : ℝ := stabilityRate lam lam_u μ τ η
    let b : ℝ := stabilityOffset lam lam_u μ N₀ τ T₀ η
    lam ≤ lam_u ∧ 0 < k ∧ 0 < u_max ∧
      IsModeDataInformative X_plus X_minus U_minus lam ∧
      HasControllableIncompatibleInit A B X_plus X_minus U_minus ∧
      IsConsistentModeInit A B X_plus X_minus U_minus ∧
      (∀ i, (P i).PosDef) ∧
      (∀ i, 0 ≤ mdLMI (A i) (B i) (P i) lam_u k) ∧
      μ = 1 ∧
      HasNoMDModeSwitch σ isMD ∧
      HasADT (mdStartSet isMD) N₀ τ ∧
      HasAAT (mdPhaseSet isMD) T₀ η ∧
      HasStabilityRateCondition lam lam_u μ τ η ∧
      IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max σ x₀ x u isMD σ_ctrl ∧
      Real.sqrt ((maxEigenvalue P * lam * b) / (minEigenvalue P * a)) *
          a ^ ((3 : ℝ) / 2) * ‖WithLp.toLp 2 x₀‖ +
        u_max * Real.sqrt ((b * k) / (minEigenvalue P * (1 - a))) <
        ‖WithLp.toLp 2 (x 3)‖ := by
  intro T A B X X_minus X_plus U_minus K P lam lam_u k u_max N₀ τ T₀ η σ x₀ x u isMD σ_ctrl μ a b
  have hcons : IsConsistentModeInit A B X_plus X_minus U_minus := by
    rw [isConsistentModeInit_iff]
    intro i
    rw [mem_consistentSystems_iff]
    ext r j
    (fin_cases i <;> fin_cases r <;> fin_cases j <;>
      simp [T, X_plus, X_minus, X, U_minus, A, B]); all_goals norm_num
  have hsys_eq : ∀ (i : Fin 2) (A' B' : Matrix (Fin 1) (Fin 1) ℝ),
      (A', B') ∈ consistentSystems (X_plus i) (X_minus i) (U_minus i) →
        A' = A i ∧ B' = B i := by
    intro i A' B' hAB
    rw [mem_consistentSystems_iff] at hAB
    have h0 := congrFun₂ hAB 0 ⟨0, by simp [T]⟩
    have h1 := congrFun₂ hAB 0 ⟨1, by simp [T]⟩
    refine ⟨?_, ?_⟩
    · ext r s; fin_cases i <;> fin_cases r <;> fin_cases s <;>
        · simp [T, X_plus, X_minus, X, U_minus, A, Matrix.mul_apply] at h0 h1 ⊢; linarith
    · ext r s; fin_cases i <;> fin_cases r <;> fin_cases s <;>
        · simp [T, X_plus, X_minus, X, U_minus, B, Matrix.mul_apply] at h0 h1 ⊢; linarith
  have hP : ∀ i : Fin 2, (P i).PosDef := fun _ ↦ PosDef.one
  have hinit1 : IsModeDataInformative X_plus X_minus U_minus lam := by
    rw [isModeDataInformative_iff]
    refine ⟨⟨by norm_num [lam], by norm_num [lam]⟩, fun i ↦ ?_⟩
    rw [isInformativeForUniformStabilization_iff]
    refine ⟨K i, P i, hP i, fun A' B' hAB' ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := hsys_eq i A' B' hAB'
    have hcl0 : A i + B i * K i = 0 := by
      ext r s; fin_cases i <;> fin_cases r <;> fin_cases s <;> norm_num [A, B, K]
    rw [hcl0, Matrix.le_iff]
    have hdiff : lam • P i - (0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * P i * 0 =
        diagonal (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) := by
      ext r s; fin_cases r; fin_cases s; simp [P, lam]
    rw [hdiff]
    exact PosSemidef.diagonal fun _ ↦ by norm_num
  have hinit2 : HasControllableIncompatibleInit A B X_plus X_minus U_minus := by
    rw [hasControllableIncompatibleInit_iff]
    refine ⟨fun i ↦ ?_, fun i j hij hcomp ↦ ?_⟩
    · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
      intro v
      let u₀ : Fin 1 → ℝ := fun _ ↦ if i = 0 then 2000 * v 0 else v 0
      have hv : v = (A i ^ 0 * B i) *ᵥ u₀ := by
        rw [pow_zero, Matrix.one_mul]
        ext r; fin_cases r; fin_cases i <;> simp [B, u₀, mulVec, dotProduct]
      rw [hv]
      exact Matrix.pow_mul_mulVec_mem_reachableSubmodule (A i) (B i) 0 u₀
    · rw [areCompatibleData_iff] at hcomp
      obtain ⟨⟨A', B'⟩, hi, hj⟩ := hcomp
      have hBi := (hsys_eq i A' B' hi).2
      have hBj := (hsys_eq j A' B' hj).2
      have heq := congrFun₂ (hBi.symm.trans hBj) 0 0
      (fin_cases i <;> fin_cases j <;> simp at hij); all_goals norm_num [B] at heq
  have hLMI : ∀ i : Fin 2, 0 ≤ mdLMI (A i) (B i) (P i) lam_u k := fun i ↦
    mdLMI_nonneg_of_quad (hP i) fun vx vu ↦ by
      fin_cases i
      · simp [P, A, B, lam_u, k, mulVec, dotProduct]
        nlinarith [sq_nonneg (vx 0 - (1 / 2000 : ℝ) * vu 0), sq_nonneg (vx 0), sq_nonneg (vu 0)]
      · simp [P, A, B, lam_u, k, mulVec, dotProduct]
        nlinarith [sq_nonneg (vx 0 - vu 0), sq_nonneg (vx 0), sq_nonneg (vu 0)]
  have hμ_one : μ = 1 := modeJumpFactor_const_one Nat.zero_lt_one (by decide)
  have hnomd : HasNoMDModeSwitch σ isMD := by
    intro t ht0 ht1
    simp only [isMD, decide_eq_true_eq] at ht0 ht1
    have hcases : t = 0 ∨ t = 3 := by omega
    rcases hcases with rfl | rfl <;> rfl
  classical
  have hadt : HasADT (mdStartSet isMD) N₀ τ := by
    refine ⟨by norm_num [N₀], by norm_num [τ], fun t_a t_b _ ↦ ?_⟩
    rw [switchCount_def]
    have hsub : mdStartSet isMD ⊆ ({0, 3} : Set ℕ) := by
      rintro r (⟨rfl, _⟩ | ⟨r', rfl, hr0, hr1⟩)
      · simp
      · simp only [isMD, decide_eq_false_iff_not, decide_eq_true_eq] at hr0 hr1
        have hr' : r' = 2 := by omega
        subst hr'; simp
    have hcard : (@Finset.filter ℕ (· ∈ mdStartSet isMD) (Classical.decPred _)
        (Finset.Ico t_a t_b)).card ≤ 2 := by
      refine (Finset.card_le_card (t := ({0, 3} : Finset ℕ)) fun r hr ↦ ?_).trans (by decide)
      simp only [Finset.mem_filter] at hr
      rcases hsub hr.2 with rfl | rfl <;> simp
    have hcast : ((@Finset.filter ℕ (· ∈ mdStartSet isMD) (Classical.decPred _)
        (Finset.Ico t_a t_b)).card : ℝ) ≤ 2 := by exact_mod_cast hcard
    have hpos : (0 : ℝ) ≤ ((t_b - t_a : ℕ) : ℝ) / τ :=
      div_nonneg (Nat.cast_nonneg _) (by norm_num [τ])
    dsimp [N₀]
    linarith
  have haat : HasAAT (mdPhaseSet isMD) T₀ η := by
    refine ⟨by norm_num [T₀], ⟨by norm_num [η], by norm_num [η]⟩, fun t_a t_b _ ↦ ?_⟩
    rw [activeDuration_eq_filter_card]
    have hcard : (@Finset.filter ℕ (· ∈ mdPhaseSet isMD) (Classical.decPred _)
        (Finset.Ico t_a t_b)).card ≤ 4 := by
      refine (Finset.card_le_card (t := ({0, 1, 3, 4} : Finset ℕ)) fun r hr ↦ ?_).trans (by decide)
      simp only [Finset.mem_filter, mem_mdPhaseSet_iff, isMD, decide_eq_true_eq] at hr
      have : r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
    have hcast : ((@Finset.filter ℕ (· ∈ mdPhaseSet isMD) (Classical.decPred _)
        (Finset.Ico t_a t_b)).card : ℝ) ≤ 4 := by exact_mod_cast hcard
    have hpos : (0 : ℝ) ≤ η * ((t_b - t_a : ℕ) : ℝ) :=
      mul_nonneg (by norm_num [η]) (Nat.cast_nonneg _)
    dsimp [T₀]
    linarith
  have hcond : HasStabilityRateCondition lam lam_u μ τ η := by
    rw [hμ_one, hasStabilityRateCondition_iff, Real.log_one]
    have hlog_lam : Real.log lam = -Real.log 4 := by
      dsimp [lam]; rw [one_div, Real.log_inv]
    have hne : Real.log (4 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [hlog_lam]
    dsimp [lam_u, τ, η]
    have hval : (1 - Real.log (4 : ℝ) / -Real.log (4 : ℝ)) * (1 / 8) +
        (1 - 0 / -Real.log (4 : ℝ)) * (1 / 4) = 1 / 2 := by
      field_simp [hne]; ring
    linarith
  have hstate_step : ∀ t : ℕ, x (t + 1) = A (σ t) *ᵥ x t + B (σ t) *ᵥ u t := by
    intro t
    ext r; fin_cases r
    rcases lt_or_ge t 6 with ht6 | ht6
    · interval_cases t <;> norm_num [x, u, σ, A, B, mulVec, dotProduct]
    · have h1 : ¬ t ≤ 1 := by omega
      have h2 : t ≠ 2 := by omega
      have h3 : ¬ t ≤ 4 := by omega
      have h4 : t ≠ 5 := by omega
      have h5 : ¬ t + 1 ≤ 1 := by omega
      have h6 : t + 1 ≠ 2 := by omega
      have h7 : ¬ t + 1 ≤ 4 := by omega
      have h8 : t + 1 ≠ 5 := by omega
      have h9 : t ≠ 1 := by omega
      have h10 : t ≠ 4 := by omega
      simp [x, u, σ, A, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  have htraj : IsClosedLoopTrajectory X_plus X_minus U_minus A B K P lam u_max
      σ x₀ x u isMD σ_ctrl := by
    refine ⟨rfl, rfl, hstate_step, fun t ↦ ?_⟩
    rcases lt_or_ge t 6 with ht6 | ht6
    · interval_cases t
      · -- t = 0
        have his0 : isMD 0 = true := rfl
        simp only [his0, ↓reduceIte, mdPhaseStart_zero, Nat.zero_add, Nat.sub_zero]
        refine ⟨by rw [isModeDetectionInput_iff]; simp [u], Or.inr ⟨?_, rfl⟩⟩
        have hM1 : matchingModes X_plus X_minus U_minus x u 1 = Finset.univ := by
          ext i
          simp only [Finset.mem_univ, iff_true, mem_matchingModes_iff, areCompatibleData_iff]
          refine ⟨(A i, B i), hcons i, ?_⟩
          rw [mem_consistentSystems_online_iff]
          intro r hr
          have hr0 : r = 0 := by omega
          subst hr0
          ext s; fin_cases s; simp [x, u, A, B]
        simp [hM1]
      · -- t = 1
        have his1 : isMD 1 = true := rfl
        have hstart1 : mdPhaseStart isMD 1 = 0 := rfl
        simp only [his1, ↓reduceIte, hstart1, Nat.zero_add, Nat.sub_zero]
        refine ⟨?_, Or.inl ⟨0, ?_, rfl, rfl⟩⟩
        · rw [isModeDetectionInput_iff]
          have hguard : 0 < (1 : ℕ) ∧
              x 1 ∈ LinearMap.range (onlineXMinus x 1).mulVecLin ∧
              ∃ (ξ : Fin 1 → ℝ) (η : Fin 1 → ℝ),
                (onlineXMinus x 1)ᵀ *ᵥ ξ + (onlineUMinus u 1)ᵀ *ᵥ η = 0 ∧ η ≠ 0 := by
            refine ⟨Nat.zero_lt_one, ⟨fun _ ↦ 1, ?_⟩, 0, fun _ ↦ 1, ?_,
              fun h0 ↦ by have := congrFun h0 0; norm_num at this⟩
            · ext s; fin_cases s; simp [x, mulVec, dotProduct]
            · ext s; fin_cases s; simp [u, mulVec, dotProduct]
          rw [ite_eq_left hguard]
          refine ⟨?_, 0, fun _ ↦ 1, ?_,
            fun h0 ↦ by have := congrFun h0 0; norm_num at this, ?_⟩
          · change ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ≤ u_max
            rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num [u_max]), PiLp.norm_sq_eq_of_L2]
            norm_num [u_max]
          · ext s; fin_cases s; simp [u, mulVec, dotProduct]
          · simp [u, dotProduct]
        · ext i
          simp only [Finset.mem_singleton, mem_matchingModes_iff, areCompatibleData_iff]
          constructor
          · rintro ⟨⟨A', B'⟩, hinit_i, hon⟩
            obtain ⟨rfl, rfl⟩ := hsys_eq i A' B' hinit_i
            rw [mem_consistentSystems_online_iff] at hon
            have hstep1 := congrFun (hon 1 (by omega)) 0
            fin_cases i
            · rfl
            · norm_num [x, u, A, B, mulVec, dotProduct] at hstep1
          · rintro rfl
            refine ⟨(A 0, B 0), hcons 0, ?_⟩
            rw [mem_consistentSystems_online_iff]
            intro r hr
            have : r = 0 ∨ r = 1 := by omega
            rcases this with rfl | rfl
            · simpa [σ] using hstate_step 0
            · simpa [σ] using hstate_step 1
      · -- t = 2 (trigger step)
        have his2 : isMD 2 = false := by decide
        simp only [his2, Bool.false_eq_true, ↓reduceIte]
        have hu2 : u 2 = K (σ_ctrl 2) *ᵥ x 2 := by
          ext s; fin_cases s; norm_num [u, x, K, σ_ctrl, mulVec, dotProduct]
        have htrig2 : IsStabilizationTrigger P lam x σ_ctrl 2 := by
          rw [isStabilizationTrigger_iff]
          norm_num [P, lam, x, σ_ctrl, mulVec, dotProduct]
        simp only [htrig2, ↓reduceIte]
        exact ⟨hu2, rfl⟩
      · -- t = 3 (start of second MD phase)
        have his3 : isMD 3 = true := rfl
        have hstart3 : mdPhaseStart isMD 3 = 3 := by decide
        simp only [his3, ↓reduceIte, hstart3, Nat.sub_self]
        refine ⟨by rw [isModeDetectionInput_iff]; simp [u], Or.inr ⟨?_, rfl⟩⟩
        have hM1 : matchingModes X_plus X_minus U_minus
            (fun j ↦ x (3 + j)) (fun j ↦ u (3 + j)) 1 = Finset.univ := by
          ext i
          simp only [Finset.mem_univ, iff_true, mem_matchingModes_iff, areCompatibleData_iff]
          refine ⟨(A i, B i), hcons i, ?_⟩
          rw [mem_consistentSystems_online_iff]
          intro r hr
          have hr0 : r = 0 := by omega
          subst hr0
          ext s; fin_cases s; simp [x, u, A, B]
        simp [hM1]
      · -- t = 4 (second step of second MD phase)
        have his4 : isMD 4 = true := rfl
        have hstart4 : mdPhaseStart isMD 4 = 3 := by decide
        simp only [his4, ↓reduceIte, hstart4, Nat.reduceSub]
        refine ⟨?_, Or.inl ⟨1, ?_, rfl, rfl⟩⟩
        · rw [isModeDetectionInput_iff]
          have hguard : 0 < (1 : ℕ) ∧
              (fun j ↦ x (3 + j)) 1 ∈
                LinearMap.range (onlineXMinus (fun j ↦ x (3 + j)) 1).mulVecLin ∧
              ∃ (ξ : Fin 1 → ℝ) (η : Fin 1 → ℝ),
                (onlineXMinus (fun j ↦ x (3 + j)) 1)ᵀ *ᵥ ξ +
                  (onlineUMinus (fun j ↦ u (3 + j)) 1)ᵀ *ᵥ η = 0 ∧ η ≠ 0 := by
            refine ⟨Nat.zero_lt_one, ⟨fun _ ↦ 1, ?_⟩, 0, fun _ ↦ 1, ?_,
              fun h0 ↦ by have := congrFun h0 0; norm_num at this⟩
            · ext s; fin_cases s; simp [x, mulVec, dotProduct]
            · ext s; fin_cases s; simp [u, mulVec, dotProduct]
          rw [ite_eq_left hguard]
          refine ⟨?_, 0, fun _ ↦ 1, ?_,
            fun h0 ↦ by have := congrFun h0 0; norm_num at this, ?_⟩
          · change ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ≤ u_max
            rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num [u_max]), PiLp.norm_sq_eq_of_L2]
            norm_num [u_max]
          · ext s; fin_cases s; simp [u, mulVec, dotProduct]
          · simp [u, dotProduct]
        · ext i
          simp only [Finset.mem_singleton, mem_matchingModes_iff, areCompatibleData_iff]
          constructor
          · rintro ⟨⟨A', B'⟩, hinit_i, hon⟩
            obtain ⟨rfl, rfl⟩ := hsys_eq i A' B' hinit_i
            rw [mem_consistentSystems_online_iff] at hon
            have hstep1 := congrFun (hon 1 (by omega)) 0
            fin_cases i
            · norm_num [x, u, A, B, mulVec, dotProduct] at hstep1
            · rfl
          · rintro rfl
            refine ⟨(A 1, B 1), hcons 1, ?_⟩
            rw [mem_consistentSystems_online_iff]
            intro r hr
            have : r = 0 ∨ r = 1 := by omega
            rcases this with rfl | rfl
            · simpa [σ] using hstate_step 3
            · simpa [σ] using hstate_step 4
      · -- t = 5
        have his5 : isMD 5 = false := by decide
        simp only [his5, Bool.false_eq_true, ↓reduceIte]
        have hu5 : u 5 = K (σ_ctrl 5) *ᵥ x 5 := by
          ext s; fin_cases s; norm_num [u, x, K, σ_ctrl, mulVec, dotProduct]
        have hnot5 : ¬ IsStabilizationTrigger P lam x σ_ctrl 5 := by
          rw [isStabilizationTrigger_iff, not_lt]
          norm_num [P, lam, x, σ_ctrl, mulVec, dotProduct]
        simp only [hnot5, ↓reduceIte]
        exact ⟨hu5, rfl, rfl⟩
    · -- t ≥ 6
      have his_f : isMD t = false := by
        simp only [isMD, decide_eq_false_iff_not]; omega
      have his_f1 : isMD (t + 1) = false := by
        simp only [isMD, decide_eq_false_iff_not]; omega
      simp only [his_f, Bool.false_eq_true, ↓reduceIte]
      have hx_t : x t = 0 := by
        have h1 : ¬ t ≤ 1 := by omega
        have h2 : t ≠ 2 := by omega
        have h3 : ¬ t ≤ 4 := by omega
        have h4 : t ≠ 5 := by omega
        simp [x, h1, h2, h3, h4]
      have hx_t1 : x (t + 1) = 0 := by
        have h1 : ¬ t + 1 ≤ 1 := by omega
        have h2 : t + 1 ≠ 2 := by omega
        have h3 : ¬ t + 1 ≤ 4 := by omega
        have h4 : t + 1 ≠ 5 := by omega
        simp [x, h1, h2, h3, h4]
      have hu_t : u t = 0 := by
        have h1 : t ≠ 1 := by omega
        have h2 : t ≠ 2 := by omega
        have h3 : t ≠ 4 := by omega
        have h4 : t ≠ 5 := by omega
        simp [u, h1, h2, h3, h4]
      have hctrl_t : σ_ctrl t = 1 := by
        have h1 : ¬ t ≤ 4 := by omega
        simp [σ_ctrl, h1]
      have hctrl_t1 : σ_ctrl (t + 1) = 1 := by
        have h1 : ¬ t + 1 ≤ 4 := by omega
        simp [σ_ctrl, h1]
      have hnot_trig : ¬ IsStabilizationTrigger P lam x σ_ctrl t := by
        rw [isStabilizationTrigger_iff, not_lt, hx_t, hx_t1]
        simp
      simp only [hnot_trig, ↓reduceIte]
      exact ⟨by rw [hu_t, hx_t, mulVec_zero], his_f1, hctrl_t1.trans hctrl_t.symm⟩
  have hrpow_prod : (4 : ℝ) ^ (1 / 4 : ℝ) * (16 : ℝ) ^ (1 / 8 : ℝ) = 2 := by
    have h16_eq : (16 : ℝ) ^ (1 / 8 : ℝ) = (4 : ℝ) ^ (1 / 4 : ℝ) := by
      have hsq : (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [hsq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h16_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have ha_val : a = 1 / 2 := by
    dsimp [a]
    rw [stabilityRate_def, hμ_one]
    dsimp [lam, lam_u, τ, η]
    have h4 : (1 / (1 / 4 : ℝ)) = (4 : ℝ) := by norm_num
    have h16 : (4 / (1 / 4 : ℝ)) = (16 : ℝ) := by norm_num
    rw [h4, h16, mul_assoc, hrpow_prod]
    norm_num
  have hb_val : b = 2097152 := by
    dsimp [b]
    rw [stabilityOffset_def, hμ_one]
    dsimp [lam, lam_u, N₀, τ, T₀, η]
    have h4 : (1 / (1 / 4 : ℝ)) = (4 : ℝ) := by norm_num
    have h16 : (4 / (1 / 4 : ℝ)) = (16 : ℝ) := by norm_num
    rw [h4, h16, Real.rpow_add (by norm_num : (0 : ℝ) < 4),
      Real.rpow_add (by norm_num : (0 : ℝ) < 16)]
    have h4_2 : (4 : ℝ) ^ (2 : ℝ) = 16 := by norm_num
    have h16_4 : (16 : ℝ) ^ (4 : ℝ) = 65536 := by norm_num
    rw [h4_2, h16_4]
    calc (4 : ℝ) ^ (1 / 4 : ℝ) * 16 * ((16 : ℝ) ^ (1 / 8 : ℝ) * 65536)
        = ((4 : ℝ) ^ (1 / 4 : ℝ) * (16 : ℝ) ^ (1 / 8 : ℝ)) * (16 * 65536) := by ring
      _ = 2097152 := by rw [hrpow_prod]; norm_num
  have hiss_fail :
      Real.sqrt ((maxEigenvalue P * lam * b) / (minEigenvalue P * a)) *
          a ^ ((3 : ℝ) / 2) * ‖WithLp.toLp 2 x₀‖ +
        u_max * Real.sqrt ((b * k) / (minEigenvalue P * (1 - a))) <
        ‖WithLp.toLp 2 (x 3)‖ := by
    have hmin_eq : minEigenvalue P = 1 := minEigenvalue_const_one_fin1 (by decide)
    have hmax_eq : maxEigenvalue P = 1 := maxEigenvalue_const_one_fin1 (by decide)
    have hx0_norm : ‖WithLp.toLp 2 x₀‖ = 10 := by
      have hsq : ‖WithLp.toLp 2 x₀‖ ^ 2 = (10 : ℝ) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; norm_num [x₀]
      nlinarith [norm_nonneg (WithLp.toLp 2 x₀)]
    have hx3_norm : ‖WithLp.toLp 2 (x 3)‖ = 39981999 / 2000 := by
      have hx3 : x 3 = (fun _ : Fin 1 ↦ (-39981999 / 2000 : ℝ)) := rfl
      rw [hx3]
      have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (-39981999 / 2000 : ℝ))‖ ^ 2 =
          (39981999 / 2000 : ℝ) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 ↦ (-39981999 / 2000 : ℝ)))]
    rw [hmin_eq, hmax_eq, ha_val, hb_val, hx0_norm, hx3_norm]
    dsimp [lam, u_max, k]
    have hsqrt1 : Real.sqrt ((1 * (1 / 4) * 2097152) / (1 * (1 / 2))) = 1024 := by
      have heq : ((1 : ℝ) * (1 / 4) * 2097152) / (1 * (1 / 2)) = (1024 : ℝ) ^ 2 := by norm_num
      rw [heq, Real.sqrt_sq (by norm_num)]
    have hrpow_le : (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have hsqrt2 : Real.sqrt (((2097152 : ℝ) * 2) / (1 * (1 - 1 / 2))) ≤ 3000 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      norm_num
    rw [hsqrt1, one_mul]
    nlinarith
  exact ⟨by norm_num [lam, lam_u], by norm_num [k], by norm_num [u_max], hinit1, hinit2, hcons,
    hP, hLMI, hμ_one, hnomd, hadt, haat, hcond, htraj, hiss_fail⟩

/-- Joint intended-domain non-vacuity witness in dimension `n = 2, m = 1, p = 2` (`T = 2`,
contiguous initialization trajectories with unidentifiable open-loop-unstable dynamics, nonzero
feedback gain `K`, distinct Lyapunov matrices with `modeJumpFactor P = 2 > 1` and
`triggerJumpFactor A B K P ≤ modeJumpFactor P`, infinitely many plant mode switches, `lam = 1 / 2`,
`lam_u = 16`, `k = 2`, `u_max = 1`, `N₀ = 1`, `τ = 10`, `T₀ = 4`, `η = 1 / 10`): every hypothesis
of `Papers.«arxiv-2207.14767».stability_guarantee_closed_loop_of_trigger_le` and
`Papers.«arxiv-2207.14767».stability_guarantee_closed_loop_repaired` holds simultaneously on a
genuine closed-loop trajectory, yielding the explicit ISS bound for all `t : ℕ`. -/
theorem exists_closedLoop_stability_witness_fin_two :
    let T : Fin 2 → ℕ := fun _ ↦ 2
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun m ↦ Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then (if m = 0 then (1 / 4 : ℝ) else 1 / 8)
      else if i = 1 ∧ j = 1 then 2 else 0
    let B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun i _ ↦
      if i = 1 then (1 : ℝ) else 0
    let X : ∀ i : Fin 2, Matrix (Fin 2) (Fin (T i + 1)) ℝ := fun m ↦ Matrix.of fun r j ↦
      if j.1 = 0 then (if r = 1 then (1 : ℝ) else 0)
      else if j.1 = 1 then (if r = 0 then (if m = 0 then (1 / 4 : ℝ) else 1 / 8) else 0)
      else 0
    let X_minus : ∀ i : Fin 2, Matrix (Fin 2) (Fin (T i)) ℝ := fun i ↦ trajXMinus (X i)
    let X_plus : ∀ i : Fin 2, Matrix (Fin 2) (Fin (T i)) ℝ := fun i ↦ trajXPlus (X i)
    let U_minus : ∀ i : Fin 2, Matrix (Fin 1) (Fin (T i)) ℝ := fun _ ↦ Matrix.of fun _ j ↦
      if j.1 = 0 then (-2 : ℝ) else 0
    let K : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of fun _ j ↦
      if j = 1 then (-2 : ℝ) else 0
    let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun m ↦
      Matrix.diagonal (fun k : Fin 2 ↦ if m = 0 ∧ k = 0 then (2 : ℝ) else 1)
    let σ : ℕ → Fin 2 := fun t ↦ if t ≤ 3 then 0 else ⟨t % 2, Nat.mod_lt t (by decide)⟩
    let x₀ : Fin 2 → ℝ := ![0, 1]
    IsModeDataInformative X_plus X_minus U_minus (1 / 2) ∧
      HasControllableIncompatibleInit A B X_plus X_minus U_minus ∧
      IsConsistentModeInit A B X_plus X_minus U_minus ∧
      (∀ i, ∃ A' B', (A', B') ∈ consistentSystems (X_plus i) (X_minus i) (U_minus i) ∧
        A' ≠ A i) ∧
      (∀ N : ℕ, ∃ t ≥ N, σ (t + 1) ≠ σ t) ∧
      (∀ i, (P i).PosDef) ∧
      modeJumpFactor P = 2 ∧
      triggerJumpFactor A B K P ≤ modeJumpFactor P ∧
      (∀ i, 0 ≤ mdLMI (A i) (B i) (P i) 16 2) ∧
      ∃ (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ) (isMD : ℕ → Bool) (σ_ctrl : ℕ → Fin 2),
        HasNoMDModeSwitch σ isMD ∧
        HasADT (mdStartSet isMD) 1 10 ∧
        HasAAT (mdPhaseSet isMD) 4 (1 / 10) ∧
        HasStabilityRateCondition (1 / 2) 16 (modeJumpFactor P) 10 (1 / 10) ∧
        IsClosedLoopTrajectory X_plus X_minus U_minus A B K P (1 / 2) 1 σ x₀ x u isMD σ_ctrl ∧
        ∀ t : ℕ,
          let μ := modeJumpFactor P
          let a := stabilityRate (1 / 2) 16 μ 10 (1 / 10)
          let b := stabilityOffset (1 / 2) 16 μ 1 10 4 (1 / 10)
          ‖WithLp.toLp 2 (x t)‖ ≤
            Real.sqrt ((maxEigenvalue P * (1 / 2) * b) / (minEigenvalue P * a)) *
              a ^ ((t : ℝ) / 2) * ‖WithLp.toLp 2 x₀‖ +
            1 * Real.sqrt ((b * 2) / (minEigenvalue P * (1 - a))) := by
  intro T A B X X_minus X_plus U_minus K P σ x₀
  have hcons : IsConsistentModeInit A B X_plus X_minus U_minus := by
    rw [isConsistentModeInit_iff]
    intro i
    rw [mem_consistentSystems_iff]
    ext r j
    fin_cases i <;> fin_cases r <;> fin_cases j <;>
      simp [T, X_plus, X_minus, X, U_minus, A, B, Matrix.mul_apply]
  have hF_eq : ∀ (i : Fin 2) (A' : Matrix (Fin 2) (Fin 2) ℝ) (B' : Matrix (Fin 2) (Fin 1) ℝ),
      (A', B') ∈ consistentSystems (X_plus i) (X_minus i) (U_minus i) →
        A' + B' * K i = Matrix.of (fun r s ↦
          if r = 0 ∧ s = 1 then (if i = 0 then (1 / 4 : ℝ) else 1 / 8) else 0) := by
    intro i A' B' hAB
    rw [mem_consistentSystems_iff] at hAB
    ext r s
    have h0 := congrFun₂ hAB r ⟨0, by simp [T]⟩
    have h1 := congrFun₂ hAB r ⟨1, by simp [T]⟩
    fin_cases i <;> fin_cases r <;> fin_cases s <;>
      · simp [T, X_plus, X_minus, X, U_minus, K, Matrix.mul_apply] at h0 h1 ⊢
        linarith
  have hunident : ∀ i : Fin 2, ∃ A' B',
      (A', B') ∈ consistentSystems (X_plus i) (X_minus i) (U_minus i) ∧ A' ≠ A i := by
    intro i
    refine ⟨0, Matrix.of (fun r _ ↦ if r = 0 then (if i = 0 then (-1 / 8 : ℝ) else -1 / 16) else 0),
      ?_, ?_⟩
    · rw [mem_consistentSystems_iff]
      ext r j
      (fin_cases i <;> fin_cases r <;> fin_cases j <;>
        simp [T, X_plus, X_minus, X, U_minus, Matrix.mul_apply]); all_goals norm_num
    · intro heq
      have h11 := congrFun₂ heq 1 1
      fin_cases i <;> norm_num [A] at h11
  have hsw : ∀ N : ℕ, ∃ t ≥ N, σ (t + 1) ≠ σ t := by
    intro N
    refine ⟨max N 4, le_max_left N 4, ?_⟩
    have hnot0 : ¬ max N 4 ≤ 3 := by omega
    have hnot1 : ¬ max N 4 + 1 ≤ 3 := by omega
    simp only [σ, hnot0, hnot1, ↓reduceIte, ne_eq, Fin.ext_iff]
    omega
  have hP : ∀ i : Fin 2, (P i).PosDef := fun i ↦
    PosDef.diagonal fun k ↦ by fin_cases i <;> fin_cases k <;> norm_num
  have hPinv : ∀ i : Fin 2, (P i)⁻¹ =
      Matrix.diagonal (fun k : Fin 2 ↦ if i = 0 ∧ k = 0 then (1 / 2 : ℝ) else 1) := by
    intro i
    apply Matrix.inv_eq_right_inv
    ext r s
    fin_cases i <;> fin_cases r <;> fin_cases s <;>
      norm_num [P, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hinit1 : IsModeDataInformative X_plus X_minus U_minus (1 / 2) := by
    rw [isModeDataInformative_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, fun i ↦ ?_⟩
    rw [isInformativeForUniformStabilization_iff]
    refine ⟨K i, P i, hP i, fun A' B' hAB' ↦ ?_⟩
    rw [hF_eq i A' B' hAB', Matrix.le_iff]
    have hdiff :
        (1 / 2 : ℝ) • P i -
          (Matrix.of (fun r s : Fin 2 ↦
              if r = 0 ∧ s = 1 then (if i = 0 then (1 / 4 : ℝ) else 1 / 8) else 0))ᵀ * P i *
            Matrix.of (fun r s : Fin 2 ↦
              if r = 0 ∧ s = 1 then (if i = 0 then (1 / 4 : ℝ) else 1 / 8) else 0) =
        Matrix.diagonal (fun k : Fin 2 ↦
          if k = 0 then (if i = 0 then (1 : ℝ) else 1 / 2)
          else (if i = 0 then (3 / 8 : ℝ) else 31 / 64)) := by
      ext r s
      fin_cases i <;> fin_cases r <;> fin_cases s <;>
        norm_num [P, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
    rw [hdiff]
    exact PosSemidef.diagonal fun k ↦ by fin_cases i <;> fin_cases k <;> norm_num
  have hinit2 : HasControllableIncompatibleInit A B X_plus X_minus U_minus := by
    rw [hasControllableIncompatibleInit_iff]
    refine ⟨fun i ↦ ?_, fun i j hij hcomp ↦ ?_⟩
    · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
      intro v
      let u₁ : Fin 1 → ℝ := fun _ ↦ if i = 0 then 4 * v 0 else 8 * v 0
      let u₀ : Fin 1 → ℝ := fun _ ↦ v 1 - 2 * u₁ 0
      have hv_decomp : v = (A i ^ 1 * B i) *ᵥ u₁ + (A i ^ 0 * B i) *ᵥ u₀ := by
        rw [pow_one, pow_zero, Matrix.one_mul]
        ext k
        fin_cases i <;> fin_cases k <;>
          simp [A, B, u₁, u₀, mulVec, dotProduct, Matrix.mul_apply]
      rw [hv_decomp]
      exact add_mem
        (Matrix.pow_mul_mulVec_mem_reachableSubmodule (A i) (B i) 1 u₁)
        (Matrix.pow_mul_mulVec_mem_reachableSubmodule (A i) (B i) 0 u₀)
    · rw [areCompatibleData_iff] at hcomp
      obtain ⟨⟨A', B'⟩, hi, hj⟩ := hcomp
      have hK_eq : K i = K j := rfl
      have heq := congrFun₂ ((hF_eq i A' B' hi).symm.trans (hK_eq ▸ hF_eq j A' B' hj)) 0 1
      (fin_cases i <;> fin_cases j <;> simp at hij); all_goals norm_num at heq
  have hLMI : ∀ i : Fin 2, 0 ≤ mdLMI (A i) (B i) (P i) 16 2 := fun i ↦
    mdLMI_nonneg_of_quad (hP i) fun x u ↦ by
      fin_cases i <;>
        · simp [P, A, B, mulVec, dotProduct, Matrix.diagonal_apply]
          nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (2 * x 1 - u 0)]
  have hm_eq : modeJumpFactor P = 2 := by
    rw [modeJumpFactor_def, dite_eq_left_of_eq_true (eq_true (by decide : 0 < 2 ∧ 0 < 2))]
    refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ ?_) ?_
    · rcases q with ⟨i, j⟩
      have hprod : P i * (P j)⁻¹ = Matrix.diagonal (fun k : Fin 2 ↦
          (if i = 0 ∧ k = 0 then (2 : ℝ) else 1) *
            (if j = 0 ∧ k = 0 then (1 / 2 : ℝ) else 1)) := by
        rw [hPinv j]
        ext r s
        fin_cases r <;> fin_cases s <;> simp [P, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [hprod, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num
    · have hle := Finset.le_sup' (s := (Finset.univ : Finset (Fin 2 × Fin 2)))
        (fun q ↦ ‖P q.1 * (P q.2)⁻¹‖) (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2)))
      have hprod01 : P 0 * (P 1)⁻¹ =
          Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (2 : ℝ) else 1) := by
        rw [hPinv 1]
        ext r s
        fin_cases r <;> fin_cases s <;> norm_num [P, Matrix.mul_apply, Matrix.diagonal_apply]
      have h2_le : (2 : ℝ) ≤ ‖P 0 * (P 1)⁻¹‖ := by
        rw [hprod01, l2_opNorm_diagonal]
        simpa using norm_le_pi_norm (fun k : Fin 2 ↦ if k = 0 then (2 : ℝ) else 1) 0
      exact h2_le.trans hle
  have ht_eq : triggerJumpFactor A B K P = 1 := by
    rw [triggerJumpFactor_def, dite_eq_left_of_eq_true (eq_true (by decide : 0 < 2))]
    refine max_eq_left (Finset.sup'_le _ _ fun q _ ↦ ?_)
    rcases q with ⟨i, j, l⟩
    have hdiag :
        ((A j + B j * K i)ᵀ * P l * (A j + B j * K i)) * (P i)⁻¹ =
          Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (0 : ℝ) else
            (if l = 0 then 2 else 1) * (if j = 0 then 1 / 16 else 1 / 64)) := by
      rw [hPinv i]
      ext r s
      fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases r <;> fin_cases s <;>
        norm_num [A, B, K, P, Matrix.mul_apply, Matrix.diagonal_apply,
          Fin.sum_univ_two, Fin.sum_univ_one]
    rw [hdiag, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    fin_cases j <;> fin_cases l <;> fin_cases k <;> norm_num
  have htrig_le : triggerJumpFactor A B K P ≤ modeJumpFactor P := by
    rw [ht_eq, hm_eq]; norm_num
  have hcond : HasStabilityRateCondition (1 / 2) 16 (modeJumpFactor P) 10 (1 / 10) := by
    rw [hm_eq, hasStabilityRateCondition_iff]
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hlog_16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      have hpow : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [hpow, Real.log_pow]
      norm_num
    have hne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [hlog_half, hlog_16]
    field_simp [hne]
    norm_num
  have hstab_σ : ∀ t : ℕ, (A (σ t) + B (σ t) * K 0)ᵀ * P 0 * (A (σ t) + B (σ t) * K 0) ≤
      (1 / 2 : ℝ) • P 0 := by
    intro t
    generalize σ t = j
    rw [Matrix.le_iff]
    have hdiff :
        (1 / 2 : ℝ) • P 0 - (A j + B j * K 0)ᵀ * P 0 * (A j + B j * K 0) =
          Matrix.diagonal (fun k : Fin 2 ↦
            if k = 0 then (1 : ℝ) else if j = 0 then 3 / 8 else 15 / 32) := by
      ext r s
      fin_cases j <;> fin_cases r <;> fin_cases s <;>
        norm_num [A, B, K, P, Matrix.mul_apply, Matrix.diagonal_apply,
          Fin.sum_univ_two, Fin.sum_univ_one]
    rw [hdiff]
    exact PosSemidef.diagonal fun k ↦ by fin_cases j <;> fin_cases k <;> norm_num
  obtain ⟨x, u, isMD, σ_ctrl, hnomd, hmd_lt4, hstart_eq, htraj⟩ :=
    exists_closedLoopTrajectory_of_prefix_const X_plus X_minus U_minus A B K P (1 / 2) 1
      one_pos σ 0 x₀ hinit2 hcons (fun t ht ↦ by simp [σ, ht]) hstab_σ
  classical
  have hadt : HasADT (mdStartSet isMD) 1 10 := by
    refine ⟨le_rfl, by norm_num, fun t_a t_b _ ↦ ?_⟩
    rw [hstart_eq, switchCount_def]
    have hcard : (@Finset.filter ℕ (· ∈ ({0} : Set ℕ)) (Classical.decPred _)
        (Finset.Ico t_a t_b)).card ≤ 1 := by
      refine (Finset.card_le_card (t := ({0} : Finset ℕ)) fun r hr ↦ ?_).trans (by simp)
      simp only [Finset.mem_filter, Set.mem_singleton_iff] at hr
      simp [hr.2]
    have hcast : ((@Finset.filter ℕ (· ∈ ({0} : Set ℕ)) (Classical.decPred _)
        (Finset.Ico t_a t_b)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    have hpos : (0 : ℝ) ≤ ((t_b - t_a : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have haat : HasAAT (mdPhaseSet isMD) 4 (1 / 10) := by
    refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, fun t_a t_b _ ↦ ?_⟩
    rw [activeDuration_eq_filter_card]
    have hcard : (@Finset.filter ℕ (· ∈ mdPhaseSet isMD) (Classical.decPred _)
        (Finset.Ico t_a t_b)).card ≤ 4 := by
      refine (Finset.card_le_card (t := Finset.range 4) fun r hr ↦ ?_).trans (by simp)
      simp only [Finset.mem_filter, mem_mdPhaseSet_iff] at hr
      exact Finset.mem_range.mpr (hmd_lt4 r hr.2)
    have hcast : ((@Finset.filter ℕ (· ∈ mdPhaseSet isMD) (Classical.decPred _)
        (Finset.Ico t_a t_b)).card : ℝ) ≤ 4 := by exact_mod_cast hcard
    have hpos : (0 : ℝ) ≤ ((t_b - t_a : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  refine ⟨hinit1, hinit2, hcons, hunident, hsw, hP, hm_eq, htrig_le, hLMI,
    x, u, isMD, σ_ctrl, hnomd, hadt, haat, hcond, htraj, fun t ↦ ?_⟩
  exact stability_guarantee_closed_loop_of_trigger_le hinit1 hinit2 hcons one_pos hP hLMI
    (by norm_num) (by norm_num) hnomd hadt haat htrig_le hcond htraj t

end CounterexamplesAndWitness

end Papers.arxiv_2207_14767
