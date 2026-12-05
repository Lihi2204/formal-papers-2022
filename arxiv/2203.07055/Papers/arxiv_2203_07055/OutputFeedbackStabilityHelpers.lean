module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Klöppelt, Julian Berberich, Frank
   Allgöwer, Matthias A. Müller, "A novel constraint tightening approach for robust data-driven
   predictive control", arXiv:2203.07055 (v1), https://arxiv.org/abs/2203.07055. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07055.OutputFeedbackOCP
public import Papers.arxiv_2203_07055.StateFeedbackCandidate

/-!
# Auxiliary Bounds and Origin Deadbeat Value Bound for Output-Feedback MPC

Supporting quadratic-form, extended-state rollout, companion shift-register, observability state
recovery, and local deadbeat-feasibility lemmas used in the proof of Theorem 2 (,
Subsection 4.1) of Klöppelt, Berberich, Allgöwer, and Müller (`arXiv:2203.07055v1`).

## Main declarations

- `quad_diff_le_of_entry_bound_of`, `quad_le_of_entry_bound_of`, `matrix_entry_bound_exists_of`:
  entrywise quadratic form difference and upper bounds.
- `openLoopExtState_norm_le`, `disturbanceBoundOF_add_split`,
  `closedLoopExtState_eq_openLoop_add_cumulated`, `companion_shift_block_eq`: extended-state
  rollout bounds and `n`-step shift-register update identity.
- `IsConsistentPastWindowOF`, `observability_state_bound_of_zero_input`,
  `deadbeat_origin_upper_bound_of`: past-window realization consistency and local quadratic value
  upper bound `J_L^*(uPast, yPast) ≤ C_upper ‖ξ_t‖_∞^2 + C_w w̃_max` near the origin.

## Source correspondence

Corresponds to `paper_ck.tex` (`arXiv:2203.07055v1`), Subsection 4.1,
Theorem 2.
-/

@[expose] public section

namespace Papers.arxiv_2203_07055

open Matrix
open scoped NNReal

section OutputFeedbackHelpers

lemma quad_diff_le_of_entry_bound_of {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (CQ : ℝ) (hCQ : ∀ i j, |Q i j| ≤ CQ) (hCQ_nn : 0 ≤ CQ)
    (u v : ι → ℝ) :
    (u + v) ⬝ᵥ (Q *ᵥ (u + v)) - u ⬝ᵥ (Q *ᵥ u) ≤
      (Fintype.card ι : ℝ) ^ 2 * CQ * (‖v‖ ^ 2 + 2 * ‖u‖ * ‖v‖) := by
  have hdiff : (u + v) ⬝ᵥ (Q *ᵥ (u + v)) - u ⬝ᵥ (Q *ᵥ u) =
      ∑ i : ι, ∑ j : ι, Q i j * (v i * v j + u i * v j + v i * u j) := by
    simp only [dotProduct, mulVec, Pi.add_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff]
  have hterm : ∀ i j : ι,
      Q i j * (v i * v j + u i * v j + v i * u j) ≤ CQ * (‖v‖ ^ 2 + 2 * ‖u‖ * ‖v‖) := by
    intro i j
    have hui : |u i| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i
    have huj : |u j| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u j
    have hvi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
    have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
    have h1 : Q i j * (v i * v j + u i * v j + v i * u j) ≤
        |Q i j| * (|v i| * |v j| + |u i| * |v j| + |v i| * |u j|) := by
      calc
        Q i j * (v i * v j + u i * v j + v i * u j)
            ≤ |Q i j * (v i * v j + u i * v j + v i * u j)| := le_abs_self _
        _ = |Q i j| * |v i * v j + u i * v j + v i * u j| := abs_mul _ _
        _ ≤ |Q i j| * (|v i * v j + u i * v j| + |v i * u j|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
        _ ≤ |Q i j| * (|v i * v j| + |u i * v j| + |v i * u j|) :=
            mul_le_mul_of_nonneg_left (add_le_add_left (abs_add_le _ _) _) (abs_nonneg _)
        _ = |Q i j| * (|v i| * |v j| + |u i| * |v j| + |v i| * |u j|) := by
            simp only [abs_mul]
    have h2 : |v i| * |v j| + |u i| * |v j| + |v i| * |u j| ≤ ‖v‖ ^ 2 + 2 * ‖u‖ * ‖v‖ := by
      nlinarith [abs_nonneg (u i), abs_nonneg (u j), abs_nonneg (v i), abs_nonneg (v j),
        norm_nonneg u, norm_nonneg v]
    exact le_trans h1 (mul_le_mul (hCQ i j) h2 (by positivity) hCQ_nn)
  calc
    ∑ i : ι, ∑ j : ι, Q i j * (v i * v j + u i * v j + v i * u j)
        ≤ ∑ _i : ι, ∑ _j : ι, CQ * (‖v‖ ^ 2 + 2 * ‖u‖ * ‖v‖) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = (Fintype.card ι : ℝ) ^ 2 * CQ * (‖v‖ ^ 2 + 2 * ‖u‖ * ‖v‖) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring

lemma quad_le_of_entry_bound_of {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (CQ : ℝ) (hCQ : ∀ i j, |Q i j| ≤ CQ) (hCQ_nn : 0 ≤ CQ)
    (v : ι → ℝ) :
    v ⬝ᵥ (Q *ᵥ v) ≤ (Fintype.card ι : ℝ) ^ 2 * CQ * ‖v‖ ^ 2 := by
  have h := quad_diff_le_of_entry_bound_of Q CQ hCQ hCQ_nn 0 v
  simpa using h

lemma matrix_entry_bound_exists_of {ι : Type*} [Finite ι] (Q : Matrix ι ι ℝ) :
    ∃ CQ : ℝ, 0 ≤ CQ ∧ ∀ i j, |Q i j| ≤ CQ := by
  classical
  cases nonempty_fintype ι
  refine ⟨∑ i : ι, ∑ j : ι, |Q i j|,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun i j ↦ ?_⟩
  have h1 : |Q i j| ≤ ∑ j' : ι, |Q i j'| :=
    Finset.single_le_sum (f := fun j' ↦ |Q i j'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  have h2 : (∑ j' : ι, |Q i j'|) ≤ ∑ i' : ι, ∑ j' : ι, |Q i' j'| :=
    Finset.single_le_sum (f := fun i' ↦ ∑ j' : ι, |Q i' j'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  exact le_trans h1 h2

lemma openLoopExtState_norm_le {dim : ℕ} {m p : Type*}
    [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (ATildeK : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ)
    (BTilde : Matrix (ExtIdx dim m p) m ℝ)
    (xi₀ : ExtIdx dim m p → ℝ) (nu : ℕ → m → ℝ) (k : ℕ)
    {etaA etaB : ℝ} (hetaA : Matrix.maxRowL1Norm ATildeK ≤ etaA)
    (hetaB : Matrix.maxRowL1Norm BTilde ≤ etaB) :
    ‖openLoopPredictedState ATildeK BTilde xi₀ nu k‖ ≤
      (etaA ^ k) * ‖xi₀‖ +
        ∑ i : Fin k, (etaA ^ (k - 1 - i.1)) * etaB * ‖nu i.1‖ := by
  have hetaA_nn : 0 ≤ etaA := le_trans (Matrix.maxRowL1Norm_nonneg ATildeK) hetaA
  have hetaB_nn : 0 ≤ etaB := le_trans (Matrix.maxRowL1Norm_nonneg BTilde) hetaB
  induction k with
  | zero => simp
  | succ k ih =>
    rw [openLoopPredictedState_succ]
    refine le_trans (norm_add_le _ _) ?_
    have hA : ‖ATildeK *ᵥ openLoopPredictedState ATildeK BTilde xi₀ nu k‖ ≤
        etaA * ‖openLoopPredictedState ATildeK BTilde xi₀ nu k‖ :=
      le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul ATildeK _)
        (mul_le_mul_of_nonneg_right hetaA (norm_nonneg _))
    have hB : ‖BTilde *ᵥ nu k‖ ≤ etaB * ‖nu k‖ :=
      le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul BTilde _)
        (mul_le_mul_of_nonneg_right hetaB (norm_nonneg _))
    have hsum : (∑ i : Fin (k + 1), (etaA ^ (k + 1 - 1 - i.1)) * etaB * ‖nu i.1‖) =
        etaA * (∑ i : Fin k, (etaA ^ (k - 1 - i.1)) * etaB * ‖nu i.1‖) + etaB * ‖nu k‖ := by
      rw [Fin.sum_univ_castSucc, Finset.mul_sum]
      have hlast : (etaA ^ (k + 1 - 1 - k)) * etaB * ‖nu k‖ = etaB * ‖nu k‖ := by
        have : k + 1 - 1 - k = 0 := by omega
        rw [this, pow_zero, one_mul]
      simp only [Fin.val_last]
      rw [hlast]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hexp : k + 1 - 1 - i.1 = (k - 1 - i.1) + 1 := by omega
      simp only [Fin.val_castSucc, hexp, pow_succ']
      ring
    rw [hsum]
    have hmul := mul_le_mul_of_nonneg_left ih hetaA_nn
    have hdist : etaA * ((etaA ^ k) * ‖xi₀‖ +
        ∑ i : Fin k, (etaA ^ (k - 1 - i.1)) * etaB * ‖nu i.1‖) =
        (etaA ^ (k + 1)) * ‖xi₀‖ +
          etaA * (∑ i : Fin k, (etaA ^ (k - 1 - i.1)) * etaB * ‖nu i.1‖) := by
      rw [pow_succ']; ring
    linarith only [hA, hB, hmul, hdist]

lemma disturbanceBoundOF_add_split (etaA wTildeMax : ℝ) (k dim : ℕ) :
    disturbanceBoundOF etaA wTildeMax (k + dim) =
      (etaA ^ k) * disturbanceBoundOF etaA wTildeMax dim +
        disturbanceBoundOF etaA wTildeMax k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hidx : k + 1 + dim = (k + dim) + 1 := by omega
    rw [hidx, disturbanceBoundOF_succ, disturbanceBoundOF_succ, ih, pow_succ']
    ring

lemma closedLoopExtState_eq_openLoop_add_cumulated
    {dim : ℕ} {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    {ATildeK : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ}
    {BTilde : Matrix (ExtIdx dim m p) m ℝ}
    {ETilde : Matrix (ExtIdx dim m p) p ℝ}
    {xi : ℕ → ExtIdx dim m p → ℝ} {nu : ℕ → m → ℝ} {wTilde : ℕ → p → ℝ}
    (t k : ℕ)
    (hstep : ∀ j < k,
      xi (t + j + 1) = ATildeK *ᵥ xi (t + j) + BTilde *ᵥ nu j + ETilde *ᵥ wTilde (t + j)) :
    xi (t + k) =
      openLoopPredictedState ATildeK BTilde (xi t) nu k +
      cumulatedDisturbanceOF ATildeK ETilde (fun i ↦ wTilde (t + i)) k := by
  induction k with
  | zero => simp [cumulatedDisturbanceOF_def]
  | succ k ih =>
    have hidx : t + (k + 1) = t + k + 1 := by omega
    rw [hidx, hstep k (Nat.lt_succ_self k), ih fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj),
      openLoopPredictedState_succ]
    simp only [cumulatedDisturbanceOF_def, Finset.sum_range_succ, mulVec_add, Matrix.mulVec_sum,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
    have hcongr : (∑ i ∈ Finset.range k,
        (ATildeK ^ (k + 1 - 1 - i) * ETilde) *ᵥ wTilde (t + i)) =
        ∑ i ∈ Finset.range k, (ATildeK ^ (k - 1 - i + 1) * ETilde) *ᵥ wTilde (t + i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k := Finset.mem_range.mp hi
      have hexp : k + 1 - 1 - i = k - 1 - i + 1 := by omega
      rw [hexp]
    have hlast : (ATildeK ^ (k + 1 - 1 - k) * ETilde) *ᵥ wTilde (t + k) =
        ETilde *ᵥ wTilde (t + k) := by
      have : k + 1 - 1 - k = 0 := by omega
      rw [this, pow_zero, Matrix.one_mul]
    rw [hcongr, hlast]
    abel

lemma companion_shift_block_eq
    {dim : ℕ} {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (ACoeff : Fin dim → Matrix p p ℝ) (BCoeff : Fin dim → Matrix p m ℝ) (D : Matrix p m ℝ)
    (KTilde : Matrix m (ExtIdx dim m p) ℝ)
    (uWin₀ : Fin dim → m → ℝ) (yWin₀ : Fin dim → p → ℝ)
    (xi : ℕ → ExtIdx dim m p → ℝ) (nu : Fin dim → m → ℝ)
    (y wTilde : ℕ → p → ℝ)
    (hxi0 : xi 0 = assembleExtState uWin₀ yWin₀)
    (hstep_xi : ∀ j : Fin dim,
      xi (j.1 + 1) =
        preStabMatrixOF (extCompanionA ACoeff BCoeff) (extCompanionB D) KTilde *ᵥ xi j.1 +
          extCompanionB D *ᵥ nu j + extCompanionE *ᵥ wTilde j.1)
    (hstep_y : ∀ j : Fin dim,
      y j.1 =
        preStabOutputMatrixOF (extCompanionC ACoeff BCoeff) D KTilde *ᵥ xi j.1 +
          D *ᵥ nu j + wTilde j.1) :
    xi dim =
      assembleExtState
        (fun k : Fin dim ↦ KTilde *ᵥ xi k.1 + nu k)
        (fun k : Fin dim ↦ y k.1) := by
  let uFull : Fin dim → m → ℝ := fun k ↦ KTilde *ᵥ xi k.1 + nu k
  have hprefix : ∀ (r : ℕ) (hr : r ≤ dim),
      xi r = assembleExtState
        (fun j : Fin dim ↦
          if hj : j.1 + r < dim then uWin₀ ⟨j.1 + r, hj⟩
          else uFull ⟨j.1 + r - dim, by have := j.2; omega⟩)
        (fun j : Fin dim ↦
          if hj : j.1 + r < dim then yWin₀ ⟨j.1 + r, hj⟩
          else y (j.1 + r - dim)) := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [hxi0]
      congr 1 <;> (ext j; simp)
    | succ r ih =>
      intro hr
      have hr_lt : r < dim := Nat.lt_of_succ_le hr
      let jFin : Fin dim := ⟨r, hr_lt⟩
      have ih_r := ih hr_lt.le
      have h1 : xi (r + 1) =
          preStabMatrixOF (extCompanionA ACoeff BCoeff) (extCompanionB D) KTilde *ᵥ xi r +
            extCompanionB D *ᵥ nu jFin + extCompanionE *ᵥ wTilde r := hstep_xi jFin
      have h2 : y r =
          preStabOutputMatrixOF (extCompanionC ACoeff BCoeff) D KTilde *ᵥ xi r +
            D *ᵥ nu jFin + wTilde r := hstep_y jFin
      have hrewrite_xi :
          preStabMatrixOF (extCompanionA ACoeff BCoeff) (extCompanionB D) KTilde *ᵥ xi r +
            extCompanionB D *ᵥ nu jFin + extCompanionE *ᵥ wTilde r =
          extCompanionA ACoeff BCoeff *ᵥ xi r +
            extCompanionB D *ᵥ uFull jFin + extCompanionE *ᵥ wTilde r := by
        simp only [preStabMatrixOF_def, uFull, add_mulVec, mulVec_add, mulVec_mulVec]
        abel
      have hrewrite_y :
          preStabOutputMatrixOF (extCompanionC ACoeff BCoeff) D KTilde *ᵥ xi r +
            D *ᵥ nu jFin + wTilde r =
          extCompanionC ACoeff BCoeff *ᵥ xi r + D *ᵥ uFull jFin + wTilde r := by
        simp only [preStabOutputMatrixOF_def, uFull, add_mulVec, mulVec_add, mulVec_mulVec]
        abel
      rw [ih_r] at hrewrite_xi hrewrite_y
      obtain ⟨hcomp_xi, hcomp_y⟩ := extCompanion_step_eq ACoeff BCoeff D
        (fun j : Fin dim ↦
          if hj : j.1 + r < dim then uWin₀ ⟨j.1 + r, hj⟩
          else uFull ⟨j.1 + r - dim, by have := j.2; omega⟩)
        (fun j : Fin dim ↦
          if hj : j.1 + r < dim then yWin₀ ⟨j.1 + r, hj⟩
          else y (j.1 + r - dim))
        (uFull jFin) (wTilde r)
      have hy_eq : y r =
          diffOpOutputStep dim ACoeff BCoeff D
            (fun j : Fin dim ↦
              if hj : j.1 + r < dim then uWin₀ ⟨j.1 + r, hj⟩
              else uFull ⟨j.1 + r - dim, by have := j.2; omega⟩)
            (fun j : Fin dim ↦
              if hj : j.1 + r < dim then yWin₀ ⟨j.1 + r, hj⟩
              else y (j.1 + r - dim))
            (uFull jFin) (wTilde r) := by
        rw [h2, ih_r, hrewrite_y, hcomp_y]
      rw [h1, ih_r, hrewrite_xi, hcomp_xi]
      congr 1
      · ext j
        dsimp only
        by_cases hj1 : j.1 + (r + 1) < dim
        · have hj0 : j.1 + 1 + r < dim := by omega
          have hj_step : j.1 + 1 < dim := by omega
          simp only [hj1, hj_step, hj0, ↓reduceDIte]
          congr 1
          exact Fin.ext (by dsimp only; omega)
        · by_cases hj_step : j.1 + 1 < dim
          · have hj0 : ¬ (j.1 + 1 + r < dim) := by omega
            simp only [hj1, hj_step, hj0, ↓reduceDIte]
            congr 1
            exact Fin.ext (by dsimp only; omega)
          · have hj_eq : j.1 + 1 = dim := by have := j.2; omega
            simp only [hj1, hj_step, ↓reduceDIte]
            congr 1
            exact Fin.ext (by dsimp [jFin]; omega)
      · ext j
        dsimp only
        by_cases hj1 : j.1 + (r + 1) < dim
        · have hj0 : j.1 + 1 + r < dim := by omega
          have hj_step : j.1 + 1 < dim := by omega
          simp only [hj1, hj_step, hj0, ↓reduceDIte]
          congr 1
          exact Fin.ext (by dsimp only; omega)
        · by_cases hj_step : j.1 + 1 < dim
          · have hj0 : ¬ (j.1 + 1 + r < dim) := by omega
            simp only [hj1, hj_step, hj0, ↓reduceDIte]
            congr 1
            omega
          · have hj_eq : j.1 + 1 = dim := by have := j.2; omega
            simp only [hj1, hj_step, ↓reduceDIte]
            rw [← hy_eq]
            congr 1
            omega
  have hdim_eq := hprefix dim le_rfl
  rw [hdim_eq]
  congr 1
  · ext j
    have hnot : ¬ (j.1 + dim < dim) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1
    exact Fin.ext (by dsimp only; omega)
  · ext j
    have hnot : ¬ (j.1 + dim < dim) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1
    omega

/-- Initial-state `ℓ∞` norm bound via the observability Gramian left inverse when the `|n|`-step
input sequence vanishes. -/
lemma observability_state_bound_of_zero_input {n m p : Type*}
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    (hAC : Matrix.IsObservable A C)
    {x : ℕ → n → ℝ} {u : ℕ → m → ℝ} {y : ℕ → p → ℝ}
    (htraj : Matrix.IsLtiTrajectory A B C D x u y (Fintype.card n))
    (hu0 : ∀ k < Fintype.card n, u k = 0)
    {Ymax : ℝ} (hYmax_nn : 0 ≤ Ymax) (hy : ∀ k < Fintype.card n, ‖y k‖ ≤ Ymax) :
    ‖x 0‖ ≤ Matrix.maxRowL1Norm (Matrix.observabilityGramianLeftInv A C) * Ymax := by
  have hx0 := Matrix.initStateEstimator_exact
    (Matrix.observabilityGramianLeftInv_mul_extendedObservabilityMatrix hAC) htraj
  have huWin : Matrix.stackedWindow u 0 (Fintype.card n) = 0 := by
    ext ⟨k, r⟩
    simp [Matrix.stackedWindow_apply, hu0 k.1 k.2]
  rw [← hx0, Matrix.initStateEstimator_def, huWin, Matrix.mulVec_zero, sub_zero]
  refine le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul _ _) ?_
  refine mul_le_mul_of_nonneg_left ?_ (Matrix.maxRowL1Norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg hYmax_nn]
  rintro ⟨k, s⟩
  have hks : |y k.1 s| ≤ ‖y k.1‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (y k.1) s
  simpa [Matrix.stackedWindow_apply, Real.norm_eq_abs] using le_trans hks (hy k.1 k.2)

/-- IOSS shift-register Lyapunov function `W(ξ) = ∑_{j=0}^{n-1} (‖u_j‖_2^2 + ‖y_j‖_2^2)`. -/
def iossLyapOF {dim : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    (xi : ExtIdx dim m p → ℝ) : ℝ :=
  ∑ j : Fin dim,
    ((∑ r : m, (extStateInputs xi j r) ^ 2) + (∑ s : p, (extStateOutputs xi j s) ^ 2))

lemma iossLyapOF_nonneg {dim : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    (xi : ExtIdx dim m p → ℝ) : 0 ≤ iossLyapOF xi :=
  Finset.sum_nonneg fun _ _ ↦
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma iossLyapOF_assembleExtState {dim : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    (uWin : Fin dim → m → ℝ) (yWin : Fin dim → p → ℝ) :
    iossLyapOF (assembleExtState uWin yWin) =
      ∑ j : Fin dim, ((∑ r : m, (uWin j r) ^ 2) + (∑ s : p, (yWin j s) ^ 2)) := rfl

lemma norm_sq_le_iossLyapOF {dim : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    (xi : ExtIdx dim m p → ℝ) :
    ‖xi‖ ^ 2 ≤ iossLyapOF xi := by
  have h1 : ‖xi‖ ≤ Real.sqrt (iossLyapOF xi) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    rintro (⟨j, r⟩ | ⟨j, s⟩)
    · rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      have hterm : (xi (Sum.inl (j, r))) ^ 2 ≤
          (∑ r' : m, (extStateInputs xi j r') ^ 2) + (∑ s' : p, (extStateOutputs xi j s') ^ 2) :=
        le_add_of_le_of_nonneg
          (Finset.single_le_sum (f := fun r' : m ↦ (extStateInputs xi j r') ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact le_trans hterm
        (Finset.single_le_sum (fun j' _ ↦
          add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (Finset.mem_univ j))
    · rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      have hterm : (xi (Sum.inr (j, s))) ^ 2 ≤
          (∑ r' : m, (extStateInputs xi j r') ^ 2) + (∑ s' : p, (extStateOutputs xi j s') ^ 2) :=
        le_add_of_nonneg_of_le
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.single_le_sum (f := fun s' : p ↦ (extStateOutputs xi j s') ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s))
      exact le_trans hterm
        (Finset.single_le_sum (fun j' _ ↦
          add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (Finset.mem_univ j))
  calc
    ‖xi‖ ^ 2 ≤ (Real.sqrt (iossLyapOF xi)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = iossLyapOF xi := Real.sq_sqrt (iossLyapOF_nonneg xi)

/-- Terminal-state `ℓ∞` norm bound after a `|n|`-step window from `(uWin, yWin)` via the
observability Gramian left inverse. -/
lemma obs_past_state_bound_of {n m p : Type*}
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    (hAC : Matrix.IsObservable A C)
    (xInit : n → ℝ) (uExt : ℕ → m → ℝ) (yWin : Fin (Fintype.card n) → p → ℝ)
    (hy : ∀ j : Fin (Fintype.card n),
      yWin j = Matrix.seqLtiOutput C D (Matrix.controlTrajectory A B xInit uExt) uExt j.1)
    {Umax Ymax : ℝ} (hU : 0 ≤ Umax) (hY : 0 ≤ Ymax)
    (huBnd : ∀ j : Fin (Fintype.card n), ‖uExt j.1‖ ≤ Umax)
    (hyBnd : ∀ j : Fin (Fintype.card n), ‖yWin j‖ ≤ Ymax) :
    ‖Matrix.controlTrajectory A B xInit uExt (Fintype.card n)‖ ≤
      Matrix.maxRowL1Norm (A ^ Fintype.card n) *
        Matrix.maxRowL1Norm (Matrix.observabilityGramianLeftInv A C) *
        (Ymax + Matrix.maxRowL1Norm (Matrix.ltiToeplitzMatrix A B C D (Fintype.card n)) * Umax) +
      Matrix.maxRowL1Norm (Matrix.revControllabilityMatrix A B (Fintype.card n)) * Umax := by
  let dim := Fintype.card n
  let yExt : ℕ → p → ℝ := fun k ↦ if hk : k < dim then yWin ⟨k, hk⟩ else 0
  have hest := Matrix.termStateEstimator_exact (y := yExt) (D := D)
    (Matrix.observabilityGramianLeftInv_mul_extendedObservabilityMatrix hAC)
    (fun k _ ↦ Matrix.controlTrajectory_succ A B xInit uExt k)
    (fun k hk ↦ by simp only [yExt, show k < dim from hk, ↓reduceDIte]; exact hy ⟨k, hk⟩)
  rw [← hest, Matrix.termStateEstimator_def, Matrix.initStateEstimator_def]
  have huWin : ‖Matrix.stackedWindow uExt 0 dim‖ ≤ Umax := by
    rw [pi_norm_le_iff_of_nonneg hU]
    rintro ⟨k, r⟩
    have hkr : |uExt k.1 r| ≤ ‖uExt k.1‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (uExt k.1) r
    simpa [Matrix.stackedWindow_apply, Real.norm_eq_abs] using le_trans hkr (huBnd k)
  have hyWin : ‖Matrix.stackedWindow yExt 0 dim‖ ≤ Ymax := by
    rw [pi_norm_le_iff_of_nonneg hY]
    rintro ⟨k, s⟩
    have hks : |yWin k s| ≤ ‖yWin k‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (yWin k) s
    simpa [Matrix.stackedWindow_apply, yExt, k.2, Real.norm_eq_abs] using le_trans hks (hyBnd k)
  have hsub : ‖Matrix.stackedWindow yExt 0 dim -
      Matrix.ltiToeplitzMatrix A B C D dim *ᵥ Matrix.stackedWindow uExt 0 dim‖ ≤
      Ymax + Matrix.maxRowL1Norm (Matrix.ltiToeplitzMatrix A B C D dim) * Umax := by
    refine le_trans (norm_sub_le _ _) (add_le_add hyWin ?_)
    exact le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul _ _)
      (mul_le_mul_of_nonneg_left huWin (Matrix.maxRowL1Norm_nonneg _))
  have hinit : ‖Matrix.observabilityGramianLeftInv A C *ᵥ
      (Matrix.stackedWindow yExt 0 dim -
        Matrix.ltiToeplitzMatrix A B C D dim *ᵥ Matrix.stackedWindow uExt 0 dim)‖ ≤
      Matrix.maxRowL1Norm (Matrix.observabilityGramianLeftInv A C) *
        (Ymax + Matrix.maxRowL1Norm (Matrix.ltiToeplitzMatrix A B C D dim) * Umax) :=
    le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul _ _)
      (mul_le_mul_of_nonneg_left hsub (Matrix.maxRowL1Norm_nonneg _))
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · refine le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul _ _) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hinit (Matrix.maxRowL1Norm_nonneg _)
  · exact le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul _ _)
      (mul_le_mul_of_nonneg_left huWin (Matrix.maxRowL1Norm_nonneg _))

/-- Equivalence between an undisturbed LTI trajectory `(x, u, y)` of `(A, B, C, D)` and the
pre-stabilized extended companion trajectory. -/
lemma companion_traj_of_lti_traj {n m p : Type*}
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    (ACoeff : Fin (Fintype.card n) → Matrix p p ℝ)
    (BCoeff : Fin (Fintype.card n) → Matrix p m ℝ)
    (KTilde : Matrix m (ExtIdx (Fintype.card n) m p) ℝ)
    (hdiff_op :
      ∀ (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) (y : ℕ → p → ℝ),
        Matrix.IsLtiTrajectory A B C D x u y (Fintype.card n + 1) →
        y (Fintype.card n) =
          diffOpOutputStep (Fintype.card n) ACoeff BCoeff D
            (fun j : Fin (Fintype.card n) ↦ u j.1)
            (fun j : Fin (Fintype.card n) ↦ y j.1)
            (u (Fintype.card n)) 0)
    {x : ℕ → n → ℝ} {u : ℕ → m → ℝ} {y : ℕ → p → ℝ} {T : ℕ}
    (htraj : Matrix.IsLtiTrajectory A B C D x u y (T + Fintype.card n))
    (nu : ℕ → m → ℝ)
    (hnu : ∀ k < T,
      u (Fintype.card n + k) =
        KTilde *ᵥ assembleExtState
          (fun j : Fin (Fintype.card n) ↦ u (k + j.1))
          (fun j : Fin (Fintype.card n) ↦ y (k + j.1)) + nu k) :
    (∀ k ≤ T,
      assembleExtState
        (fun j : Fin (Fintype.card n) ↦ u (k + j.1))
        (fun j : Fin (Fintype.card n) ↦ y (k + j.1)) =
      openLoopPredictedState
        (preStabMatrixOF (extCompanionA ACoeff BCoeff) (extCompanionB D) KTilde)
        (extCompanionB D)
        (assembleExtState
          (fun j : Fin (Fintype.card n) ↦ u j.1)
          (fun j : Fin (Fintype.card n) ↦ y j.1))
        nu k) ∧
    (∀ k < T,
      y (Fintype.card n + k) =
        preStabOutputMatrixOF (extCompanionC ACoeff BCoeff) D KTilde *ᵥ
          assembleExtState
            (fun j : Fin (Fintype.card n) ↦ u (k + j.1))
            (fun j : Fin (Fintype.card n) ↦ y (k + j.1)) +
        D *ᵥ nu k) := by
  let dim := Fintype.card n
  let xiSeq : ℕ → ExtIdx dim m p → ℝ := fun k ↦
    assembleExtState (fun j : Fin dim ↦ u (k + j.1)) (fun j : Fin dim ↦ y (k + j.1))
  have hstep_both : ∀ k < T,
      xiSeq (k + 1) =
        preStabMatrixOF (extCompanionA ACoeff BCoeff) (extCompanionB D) KTilde *ᵥ xiSeq k +
          extCompanionB D *ᵥ nu k ∧
      y (dim + k) =
        preStabOutputMatrixOF (extCompanionC ACoeff BCoeff) D KTilde *ᵥ xiSeq k + D *ᵥ nu k := by
    intro k hk
    have htraj_k : Matrix.IsLtiTrajectory A B C D
        (fun i ↦ x (k + i)) (fun i ↦ u (k + i)) (fun i ↦ y (k + i)) (dim + 1) := by
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have h1 := htraj.1 (k + i) (by omega)
        have hidx : k + (i + 1) = k + i + 1 := by omega
        simpa [hidx] using h1
      · exact htraj.2 (k + i) (by omega)
    have hdiff_k := hdiff_op _ _ _ htraj_k
    rw [Nat.add_comm k dim] at hdiff_k
    obtain ⟨hcomp_xi, hcomp_y⟩ := extCompanion_step_eq ACoeff BCoeff D
      (fun j : Fin dim ↦ u (k + j.1)) (fun j : Fin dim ↦ y (k + j.1)) (u (dim + k)) 0
    have hu_k : u (dim + k) = KTilde *ᵥ xiSeq k + nu k := hnu k hk
    refine ⟨?_, ?_⟩
    · have hshift : xiSeq (k + 1) =
          assembleExtState
            (fun j : Fin dim ↦ if hj : j.1 + 1 < dim then u (k + (j.1 + 1)) else u (dim + k))
            (fun j : Fin dim ↦ if hj : j.1 + 1 < dim then y (k + (j.1 + 1)) else y (dim + k)) := by
        dsimp only [xiSeq]
        congr 1
        · ext j
          by_cases hj : j.1 + 1 < dim
          · simp only [hj, ↓reduceDIte]; congr 1; omega
          · have heq : j.1 + 1 = dim := by have := j.2; omega
            simp only [hj, ↓reduceDIte]; congr 1; omega
        · ext j
          by_cases hj : j.1 + 1 < dim
          · simp only [hj, ↓reduceDIte]; congr 1; omega
          · have heq : j.1 + 1 = dim := by have := j.2; omega
            simp only [hj, ↓reduceDIte]; congr 1; omega
      have hcomp_rhs :
          assembleExtState
            (fun j : Fin dim ↦ if hj : j.1 + 1 < dim then u (k + ↑(⟨j.1 + 1, hj⟩ : Fin dim))
              else u (dim + k))
            (fun j : Fin dim ↦ if hj : j.1 + 1 < dim then y (k + ↑(⟨j.1 + 1, hj⟩ : Fin dim))
              else diffOpOutputStep dim ACoeff BCoeff D
                (fun j : Fin dim ↦ u (k + j.1)) (fun j : Fin dim ↦ y (k + j.1))
                (u (dim + k)) 0) =
          xiSeq (k + 1) := by
        rw [hshift, ← hdiff_k]
      rw [← hcomp_rhs, ← hcomp_xi]
      simp only [preStabMatrixOF_def, xiSeq, hu_k, add_mulVec, mulVec_add, mulVec_mulVec,
        mulVec_zero, add_zero]
      abel
    · rw [hdiff_k, ← hcomp_y]
      simp only [preStabOutputMatrixOF_def, xiSeq, hu_k, add_mulVec, mulVec_add, mulVec_mulVec,
        add_zero]
      abel
  refine ⟨?_, fun k hk ↦ (hstep_both k hk).2⟩
  intro k hk
  have h0 : xiSeq 0 =
      assembleExtState (fun j : Fin dim ↦ u j.1) (fun j : Fin dim ↦ y j.1) := by
    simp [xiSeq]
  rw [← h0]
  change xiSeq k = openLoopPredictedState
    (preStabMatrixOF (extCompanionA ACoeff BCoeff) (extCompanionB D) KTilde)
    (extCompanionB D) (xiSeq 0) nu k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [(hstep_both k (Nat.lt_of_succ_le hk)).1, ih (Nat.le_of_succ_le hk),
      openLoopPredictedState_succ]

private lemma sq_add_two_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

private lemma sq_add_three_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma pi_norm_sq_le_sum_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖v‖ ^ 2 ≤ ∑ i : ι, (v i) ^ 2 := by
  by_cases hι : Nonempty ι
  · obtain ⟨i₀, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : ι ↦ ‖v i‖₊)
      (Finset.univ_nonempty_iff.mpr hι)
    have h1 : ‖v‖ ≤ |v i₀| := by
      rw [pi_norm_le_iff_of_nonneg (abs_nonneg (v i₀))]
      intro i
      simpa [Real.norm_eq_abs] using (NNReal.coe_le_coe.mpr (hi₀.2 i (Finset.mem_univ i)))
    calc
      ‖v‖ ^ 2 ≤ |v i₀| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (v i₀) ^ 2 := sq_abs _
      _ ≤ ∑ i : ι, (v i) ^ 2 :=
            Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  · have hv0 : v = 0 := funext fun i ↦ False.elim (hι ⟨i⟩)
    simp [hv0]

lemma l1_norm_le_sqrt_card_mul_l2_of {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (∑ j : ι, |v j|) ≤ Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (∑ j : ι, (v j) ^ 2) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : ι ↦ (1 : ℝ)) (fun j : ι ↦ |v j|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  exact hcs

private lemma step_energy_bound_of {ι m p : Type*} [Fintype ι] [Fintype m] [Fintype p]
    (KTilde : Matrix m ι ℝ) (CTildeK : Matrix p ι ℝ) (D : Matrix p m ℝ)
    {etaC etaD kTilBar wTildeMax : ℝ}
    (hetaC : Matrix.maxRowL1Norm CTildeK ≤ etaC)
    (hetaD : Matrix.maxRowL1Norm D ≤ etaD)
    (hkTilBar : Matrix.maxRowL1Norm KTilde ≤ kTilBar)
    (xi : ι → ℝ) (nu : m → ℝ) (w : p → ℝ)
    (hw : inDisturbanceBox wTildeMax w) :
    (∑ r : m, ((KTilde *ᵥ xi + nu) r) ^ 2) +
      (∑ s : p, ((CTildeK *ᵥ xi + D *ᵥ nu + w) s) ^ 2) ≤
      3 * ((Fintype.card m : ℝ) * kTilBar ^ 2 + (Fintype.card p : ℝ) * etaC ^ 2) *
        ‖xi‖ ^ 2 +
      (2 * (Fintype.card m : ℝ) + 3 * (Fintype.card p : ℝ) * etaD ^ 2) *
        (∑ r : m, (nu r) ^ 2) +
      3 * (Fintype.card p : ℝ) * wTildeMax ^ 2 := by
  have hnu_j_sq : ‖nu‖ ^ 2 ≤ ∑ r : m, (nu r) ^ 2 := pi_norm_sq_le_sum_sq nu
  have hu_sq : ∑ r : m, ((KTilde *ᵥ xi + nu) r) ^ 2 ≤
      3 * (Fintype.card m : ℝ) * kTilBar ^ 2 * ‖xi‖ ^ 2 +
        2 * (Fintype.card m : ℝ) * (∑ r : m, (nu r) ^ 2) := by
    have hu_norm : ‖KTilde *ᵥ xi + nu‖ ≤ kTilBar * ‖xi‖ + ‖nu‖ :=
      le_trans (norm_add_le _ _)
        (add_le_add_left (le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul KTilde xi)
          (mul_le_mul_of_nonneg_right hkTilBar (norm_nonneg xi))) _)
    have hnu_mul := mul_le_mul_of_nonneg_left hnu_j_sq
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg (Fintype.card m)))
    have hxk_nn : 0 ≤ (Fintype.card m : ℝ) * kTilBar ^ 2 * ‖xi‖ ^ 2 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    calc
      ∑ r : m, ((KTilde *ᵥ xi + nu) r) ^ 2
          ≤ ∑ _r : m, ‖KTilde *ᵥ xi + nu‖ ^ 2 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have h1 : |(KTilde *ᵥ xi + nu) r| ≤ ‖KTilde *ᵥ xi + nu‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (KTilde *ᵥ xi + nu) r
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (Fintype.card m : ℝ) * ‖KTilde *ᵥ xi + nu‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card m : ℝ) * (2 * ((kTilBar * ‖xi‖) ^ 2 + ‖nu‖ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hu_norm 2) (sq_add_two_le _ _)
      _ = 2 * ((Fintype.card m : ℝ) * kTilBar ^ 2 * ‖xi‖ ^ 2) +
            2 * (Fintype.card m : ℝ) * ‖nu‖ ^ 2 := by ring
      _ ≤ 3 * (Fintype.card m : ℝ) * kTilBar ^ 2 * ‖xi‖ ^ 2 +
            2 * (Fintype.card m : ℝ) * (∑ r : m, (nu r) ^ 2) := by
            linarith only [hnu_mul, hxk_nn]
  have hy_sq : ∑ s : p, ((CTildeK *ᵥ xi + D *ᵥ nu + w) s) ^ 2 ≤
      3 * (Fintype.card p : ℝ) * etaC ^ 2 * ‖xi‖ ^ 2 +
        3 * (Fintype.card p : ℝ) * etaD ^ 2 * (∑ r : m, (nu r) ^ 2) +
        3 * (Fintype.card p : ℝ) * wTildeMax ^ 2 := by
    have hy_norm : ‖CTildeK *ᵥ xi + D *ᵥ nu + w‖ ≤ etaC * ‖xi‖ + etaD * ‖nu‖ + wTildeMax := by
      refine le_trans (norm_add_le _ _) (add_le_add ?_ hw)
      refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
      · exact le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul CTildeK xi)
          (mul_le_mul_of_nonneg_right hetaC (norm_nonneg xi))
      · exact le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul D nu)
          (mul_le_mul_of_nonneg_right hetaD (norm_nonneg nu))
    have hnu_mul := mul_le_mul_of_nonneg_left hnu_j_sq
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (Nat.cast_nonneg (Fintype.card p)))
        (sq_nonneg etaD))
    calc
      ∑ s : p, ((CTildeK *ᵥ xi + D *ᵥ nu + w) s) ^ 2
          ≤ ∑ _s : p, ‖CTildeK *ᵥ xi + D *ᵥ nu + w‖ ^ 2 := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            have h1 : |(CTildeK *ᵥ xi + D *ᵥ nu + w) s| ≤ ‖CTildeK *ᵥ xi + D *ᵥ nu + w‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (CTildeK *ᵥ xi + D *ᵥ nu + w) s
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (Fintype.card p : ℝ) * ‖CTildeK *ᵥ xi + D *ᵥ nu + w‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card p : ℝ) * (3 * ((etaC * ‖xi‖) ^ 2 + (etaD * ‖nu‖) ^ 2 + wTildeMax ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hy_norm 2) (sq_add_three_le _ _ _)
      _ = 3 * (Fintype.card p : ℝ) * etaC ^ 2 * ‖xi‖ ^ 2 +
            3 * (Fintype.card p : ℝ) * etaD ^ 2 * ‖nu‖ ^ 2 +
            3 * (Fintype.card p : ℝ) * wTildeMax ^ 2 := by ring
      _ ≤ 3 * (Fintype.card p : ℝ) * etaC ^ 2 * ‖xi‖ ^ 2 +
            3 * (Fintype.card p : ℝ) * etaD ^ 2 * (∑ r : m, (nu r) ^ 2) +
            3 * (Fintype.card p : ℝ) * wTildeMax ^ 2 := by
            linarith only [hnu_mul]
  have hsum_eq :
      ((Fintype.card m : ℝ) * kTilBar ^ 2 + (Fintype.card p : ℝ) * etaC ^ 2) * ‖xi‖ ^ 2 +
      (2 * (Fintype.card m : ℝ) + 3 * (Fintype.card p : ℝ) * etaD ^ 2) * (∑ r : m, (nu r) ^ 2) +
      3 * (Fintype.card p : ℝ) * wTildeMax ^ 2 =
      ((Fintype.card m : ℝ) * kTilBar ^ 2 * ‖xi‖ ^ 2 +
        2 * (Fintype.card m : ℝ) * (∑ r : m, (nu r) ^ 2)) +
      ((Fintype.card p : ℝ) * etaC ^ 2 * ‖xi‖ ^ 2 +
        3 * (Fintype.card p : ℝ) * etaD ^ 2 * (∑ r : m, (nu r) ^ 2) +
        3 * (Fintype.card p : ℝ) * wTildeMax ^ 2) := by ring
  linarith only [hu_sq, hy_sq, hsum_eq]

/-- Single-block IOSS Lyapunov upper bound on `W(ξ_{t+n})` in terms of `W(ξ_t)`, the block
control energy `∑_{j=0}^{n-1} ‖ν_j‖_2^2`, and `w̃_max^2`. -/
lemma ioss_single_block_bound_of {dim : ℕ} {m p : Type*}
    [Fintype m] [Fintype p]
    (ATildeK : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ)
    (BTilde : Matrix (ExtIdx dim m p) m ℝ)
    (CTildeK : Matrix p (ExtIdx dim m p) ℝ)
    (D : Matrix p m ℝ)
    (ETilde : Matrix (ExtIdx dim m p) p ℝ)
    (KTilde : Matrix m (ExtIdx dim m p) ℝ)
    {etaA etaB etaC etaD kTilBar wTildeMax : ℝ}
    (hetaA_ge : 1 ≤ etaA) (hetaC_ge : 1 ≤ etaC)
    (hetaA : Matrix.maxRowL1Norm ATildeK ≤ etaA)
    (hetaB : Matrix.maxRowL1Norm BTilde ≤ etaB)
    (hetaC : Matrix.maxRowL1Norm CTildeK ≤ etaC)
    (hetaD : Matrix.maxRowL1Norm D ≤ etaD)
    (hkTilBar : Matrix.maxRowL1Norm KTilde ≤ kTilBar)
    (hetaE : Matrix.maxRowL1Norm ETilde ≤ 1)
    (hwTilde_nn : 0 ≤ wTildeMax)
    (xiBlock : ℕ → ExtIdx dim m p → ℝ) (nu : Fin dim → m → ℝ)
    (yBlock wBlock : ℕ → p → ℝ)
    (hwBlock : ∀ j < dim, inDisturbanceBox wTildeMax (wBlock j))
    (hstep_xi : ∀ (j : ℕ) (hj : j < dim),
      xiBlock (j + 1) = ATildeK *ᵥ xiBlock j + BTilde *ᵥ nu ⟨j, hj⟩ + ETilde *ᵥ wBlock j)
    (hstep_y : ∀ (j : ℕ) (hj : j < dim),
      yBlock j = CTildeK *ᵥ xiBlock j + D *ᵥ nu ⟨j, hj⟩ + wBlock j)
    (hshift : xiBlock dim =
      assembleExtState
        (fun j : Fin dim ↦ KTilde *ᵥ xiBlock j.1 + nu j)
        (fun j : Fin dim ↦ yBlock j.1)) :
    let etaAPow : ℝ := (Finset.range (dim + 1)).sum fun j ↦ etaA ^ j
    let C_xi_step : ℝ := etaAPow
    let C_nu_step : ℝ := etaAPow * etaB * Real.sqrt (dim : ℝ)
    let C_w_step : ℝ := disturbanceBoundOF etaA 1 dim
    let C_W_xi : ℝ :=
      9 * (dim : ℝ) * ((Fintype.card m : ℝ) * kTilBar ^ 2 + (Fintype.card p : ℝ) * etaC ^ 2) *
        C_xi_step ^ 2
    let C_W_nu : ℝ :=
      9 * (dim : ℝ) * ((Fintype.card m : ℝ) * kTilBar ^ 2 + (Fintype.card p : ℝ) * etaC ^ 2) *
        C_nu_step ^ 2 +
        2 * (Fintype.card m : ℝ) + 3 * (Fintype.card p : ℝ) * etaD ^ 2
    let C_W_w : ℝ :=
      3 * (dim : ℝ) *
        (3 * ((Fintype.card m : ℝ) * kTilBar ^ 2 + (Fintype.card p : ℝ) * etaC ^ 2) * C_w_step ^ 2 +
          (Fintype.card p : ℝ))
    iossLyapOF (xiBlock dim) ≤
      C_W_xi * iossLyapOF (xiBlock 0) +
        C_W_nu * (∑ j : Fin dim, ∑ r : m, (nu j r) ^ 2) +
        C_W_w * wTildeMax ^ 2 := by
  classical
  dsimp only
  have hetaA_pos : 0 < etaA := by linarith only [hetaA_ge]
  have hetaB_nn : 0 ≤ etaB := le_trans (Matrix.maxRowL1Norm_nonneg BTilde) hetaB
  have hetaC_pos : 0 < etaC := by linarith only [hetaC_ge]
  have hetaD_nn : 0 ≤ etaD := le_trans (Matrix.maxRowL1Norm_nonneg D) hetaD
  have hkTil_nn : 0 ≤ kTilBar := le_trans (Matrix.maxRowL1Norm_nonneg KTilde) hkTilBar
  obtain ⟨etaAPow, hetaAPow⟩ : ∃ x, x = (Finset.range (dim + 1)).sum fun j ↦ etaA ^ j := ⟨_, rfl⟩
  obtain ⟨C_xi_step, hC_xi_step⟩ : ∃ x, x = etaAPow := ⟨_, rfl⟩
  obtain ⟨C_nu_step, hC_nu_step⟩ : ∃ x, x = etaAPow * etaB * Real.sqrt (dim : ℝ) := ⟨_, rfl⟩
  obtain ⟨C_w_step, hC_w_step⟩ : ∃ x, x = disturbanceBoundOF etaA 1 dim := ⟨_, rfl⟩
  rw [← hetaAPow, ← hC_xi_step]
  have hC_nu_step' : C_nu_step = C_xi_step * etaB * Real.sqrt (dim : ℝ) := by
    rw [hC_nu_step, hC_xi_step]
  rw [← hC_nu_step', ← hC_w_step]
  have hetaAPow_nn : 0 ≤ etaAPow := by
    rw [hetaAPow]
    exact Finset.sum_nonneg fun _ _ ↦ pow_nonneg hetaA_pos.le _
  have hCxi_nn : 0 ≤ C_xi_step := hC_xi_step.symm ▸ hetaAPow_nn
  have hCnu_nn : 0 ≤ C_nu_step := by
    rw [hC_nu_step]
    exact mul_nonneg (mul_nonneg hetaAPow_nn hetaB_nn) (Real.sqrt_nonneg _)
  have hCw_nn : 0 ≤ C_w_step := by
    rw [hC_w_step]
    exact disturbanceBoundOF_nonneg hetaA_pos.le zero_le_one dim
  let nuExt : ℕ → m → ℝ := fun i ↦ if hi : i < dim then nu ⟨i, hi⟩ else 0
  obtain ⟨E_nu, hE_nu⟩ : ∃ x, x = ∑ j : Fin dim, ∑ r : m, (nu j r) ^ 2 := ⟨_, rfl⟩
  rw [← hE_nu]
  have hEnu_nn : 0 ≤ E_nu := by
    rw [hE_nu]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnu_l1_l2 : (∑ i : Fin dim, ‖nu i‖) ≤ Real.sqrt (dim : ℝ) * Real.sqrt E_nu := by
    have hcs := l1_norm_le_sqrt_card_mul_l2_of (fun i : Fin dim ↦ ‖nu i‖)
    simp only [Fintype.card_fin, abs_norm] at hcs
    refine le_trans hcs (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    rw [hE_nu]
    exact Finset.sum_le_sum fun i _ ↦ pi_norm_sq_le_sum_sq (nu i)
  have hxi_sq : ∀ j : Fin dim,
      ‖xiBlock j.1‖ ^ 2 ≤
        3 * C_xi_step ^ 2 * iossLyapOF (xiBlock 0) +
        3 * C_nu_step ^ 2 * E_nu +
        3 * C_w_step ^ 2 * wTildeMax ^ 2 := by
    intro j
    have hdec := closedLoopExtState_eq_openLoop_add_cumulated (ATildeK := ATildeK)
      (BTilde := BTilde) (ETilde := ETilde) (xi := xiBlock) (nu := nuExt)
      (wTilde := wBlock) 0 j.1 fun r hr ↦ by
        have hr_dim : r < dim := by omega
        simp only [zero_add, nuExt, hr_dim, ↓reduceDIte]
        exact hstep_xi r hr_dim
    simp only [zero_add] at hdec
    have hnorm : ‖xiBlock j.1‖ ≤
        C_xi_step * ‖xiBlock 0‖ + C_nu_step * Real.sqrt E_nu + C_w_step * wTildeMax := by
      rw [hdec]
      refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
      · refine le_trans (openLoopExtState_norm_le ATildeK BTilde (xiBlock 0) nuExt j.1 hetaA hetaB)
          (add_le_add ?_ ?_)
        · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [hC_xi_step, hetaAPow]
          exact Finset.single_le_sum (fun r _ ↦ pow_nonneg hetaA_pos.le r)
            (Finset.mem_range.mpr (by omega))
        · have hpow_le : ∀ i : Fin j.1, etaA ^ (j.1 - 1 - i.1) ≤ etaAPow := by
            intro i
            rw [hetaAPow]
            exact Finset.single_le_sum (fun r _ ↦ pow_nonneg hetaA_pos.le r)
              (Finset.mem_range.mpr (by omega))
          calc
            ∑ i : Fin j.1, (etaA ^ (j.1 - 1 - i.1)) * etaB * ‖nuExt i.1‖
                ≤ ∑ i : Fin j.1, etaAPow * etaB * ‖nu ⟨i.1, by omega⟩‖ := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  simp only [nuExt, show i.1 < dim by omega, ↓reduceDIte]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (hpow_le i) hetaB_nn) (norm_nonneg _)
            _ = ∑ i ∈ Finset.range j.1, etaAPow * etaB * ‖nuExt i‖ := by
                  rw [Finset.sum_fin_eq_sum_range]
                  refine Finset.sum_congr rfl fun i hi ↦ ?_
                  have hij : i < j.1 := Finset.mem_range.mp hi
                  simp [nuExt, hij, show i < dim by omega]
            _ ≤ ∑ i ∈ Finset.range dim, etaAPow * etaB * ‖nuExt i‖ :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono j.2.le)
                    (fun _ _ _ ↦ mul_nonneg (mul_nonneg hetaAPow_nn hetaB_nn) (norm_nonneg _))
            _ = ∑ i : Fin dim, etaAPow * etaB * ‖nu i‖ := by
                  symm
                  refine Finset.sum_bij (fun i _ ↦ i.1)
                    (fun i _ ↦ Finset.mem_range.mpr i.2)
                    (fun _ _ _ _ h ↦ Fin.ext h)
                    (fun b hb ↦ ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩)
                    (fun i _ ↦ ?_)
                  simp only [nuExt, i.2, ↓reduceDIte]
            _ = etaAPow * etaB * ∑ i : Fin dim, ‖nu i‖ := by rw [← Finset.mul_sum]
            _ ≤ etaAPow * etaB * (Real.sqrt (dim : ℝ) * Real.sqrt E_nu) :=
                  mul_le_mul_of_nonneg_left hnu_l1_l2 (mul_nonneg hetaAPow_nn hetaB_nn)
            _ = C_nu_step * Real.sqrt E_nu := by rw [hC_nu_step]; ring
      · refine le_trans
            (norm_cumulatedDisturbanceOF_le hetaA hetaE fun i hi ↦ hwBlock i (by omega)) ?_
        have hdb_eq : disturbanceBoundOF etaA wTildeMax j.1 =
            disturbanceBoundOF etaA 1 j.1 * wTildeMax := by
          simp only [disturbanceBoundOF_def, Finset.sum_mul, mul_assoc, one_mul]
        rw [hdb_eq, hC_w_step]
        refine mul_le_mul_of_nonneg_right ?_ hwTilde_nn
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono j.2.le)
          (fun _ _ _ ↦ mul_nonneg (pow_nonneg hetaA_pos.le _) zero_le_one)).trans ?_
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : i < dim := Finset.mem_range.mp hi
        simp only [mul_one]
        exact pow_le_pow_right₀ hetaA_ge (by omega)
    have h0_le := mul_le_mul_of_nonneg_left (norm_sq_le_iossLyapOF (xiBlock 0))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg C_xi_step))
    calc
      ‖xiBlock j.1‖ ^ 2
          ≤ (C_xi_step * ‖xiBlock 0‖ + C_nu_step * Real.sqrt E_nu + C_w_step * wTildeMax) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ 3 * ((C_xi_step * ‖xiBlock 0‖) ^ 2 + (C_nu_step * Real.sqrt E_nu) ^ 2 +
            (C_w_step * wTildeMax) ^ 2) := sq_add_three_le _ _ _
      _ = 3 * C_xi_step ^ 2 * ‖xiBlock 0‖ ^ 2 +
            3 * C_nu_step ^ 2 * (Real.sqrt E_nu) ^ 2 + 3 * C_w_step ^ 2 * wTildeMax ^ 2 := by ring
      _ ≤ 3 * C_xi_step ^ 2 * iossLyapOF (xiBlock 0) +
            3 * C_nu_step ^ 2 * E_nu + 3 * C_w_step ^ 2 * wTildeMax ^ 2 := by
            rw [Real.sq_sqrt hEnu_nn]
            linarith only [h0_le]
  rw [hshift, iossLyapOF_assembleExtState]
  obtain ⟨K_mp, hK_mp⟩ :
      ∃ x, x = (Fintype.card m : ℝ) * kTilBar ^ 2 + (Fintype.card p : ℝ) * etaC ^ 2 := ⟨_, rfl⟩
  have hKmp_nn : 0 ≤ K_mp := by
    rw [hK_mp]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  calc
    ∑ j : Fin dim,
        ((∑ r : m, ((KTilde *ᵥ xiBlock j.1 + nu j) r) ^ 2) + (∑ s : p, (yBlock j.1 s) ^ 2))
        ≤ ∑ j : Fin dim,
            (3 * K_mp * (3 * C_xi_step ^ 2 * iossLyapOF (xiBlock 0) +
              3 * C_nu_step ^ 2 * E_nu + 3 * C_w_step ^ 2 * wTildeMax ^ 2) +
              (2 * (Fintype.card m : ℝ) + 3 * (Fintype.card p : ℝ) * etaD ^ 2) *
                (∑ r : m, (nu j r) ^ 2) +
              3 * (Fintype.card p : ℝ) * wTildeMax ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 := step_energy_bound_of KTilde CTildeK D hetaC hetaD hkTilBar
            (xiBlock j.1) (nu j) (wBlock j.1) (hwBlock j.1 j.2)
          rw [← hstep_y j.1 j.2, ← hK_mp] at h1
          have h2 := mul_le_mul_of_nonneg_left (hxi_sq j)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hKmp_nn)
          linarith only [h1, h2]
    _ = 9 * (dim : ℝ) * ((Fintype.card m : ℝ) * kTilBar ^ 2 + (Fintype.card p : ℝ) * etaC ^ 2) *
          C_xi_step ^ 2 * iossLyapOF (xiBlock 0) +
        (9 * (dim : ℝ) * ((Fintype.card m : ℝ) * kTilBar ^ 2 + (Fintype.card p : ℝ) * etaC ^ 2) *
          C_nu_step ^ 2 +
          2 * (Fintype.card m : ℝ) + 3 * (Fintype.card p : ℝ) * etaD ^ 2) *
          (∑ j : Fin dim, ∑ r : m, (nu j r) ^ 2) +
        3 * (dim : ℝ) *
          (3 * ((Fintype.card m : ℝ) * kTilBar ^ 2 + (Fintype.card p : ℝ) * etaC ^ 2) *
            C_w_step ^ 2 +
            (Fintype.card p : ℝ)) * wTildeMax ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          rw [hK_mp, ← hE_nu]
          ring
    _ = _ := by rw [hE_nu]

end OutputFeedbackHelpers

end Papers.arxiv_2203_07055
