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

public import Papers.arxiv_2203_07055.StateFeedbackStability
public import Papers.arxiv_2203_07055.OutputFeedbackOCP
public import Papers.arxiv_2203_07055.EstimationAndExamples
public import Mathlib.Tactic.NormNum

/-!
# Counterexamples and Sharp Repairs for State-Feedback and LMI Bounds

Formalizes genuine-carrier counterexamples and sharp repairs for five local issues in
`paper_ck.tex` (`arXiv:2203.07055v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `erratum_pred_error_proof_dBar_sub_false`, `erratum_sigma_bound_dBar_N_minus_one_false`,
  `erratum_sf_intermediate_step_infeasible`, `erratum_estimation_eta_energy_bound_false`,
  `erratum_estimation_eta_l2_linfty_false`, `sLemma_eta_sharp_repair`,
  `erratum_tight_constants_L_minus_one_strict_lt`,
  `erratum_input_bound_terminal_L_minus_one_false`

## Source correspondence

Corresponds to `paper_ck.tex` (`arXiv:2203.07055v1`),
, , ,
, , and .
See `Papers/arxiv_2203_07055/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2203_07055

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ### Shared private algebraic and Moore–Penrose helpers -/

private lemma isControllable_one_right {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : IsControllable A (1 : Matrix n n ℝ) :=
  (isControllable_iff_forall_exists_control_zero).mpr fun x ↦
    ⟨1, fun _ ↦ x, by simp [controlTrajectory_succ, controlTrajectory_zero]⟩

private lemma inDisturbanceBox_ones {p : Type*} [Fintype p] :
    inDisturbanceBox (1 : ℝ) (fun _ : p ↦ (1 : ℝ)) := by
  rw [inDisturbanceBox_iff, pi_norm_le_iff_of_nonneg zero_le_one]; simp

private lemma canonicalDisturbanceBound_succ {n : Type*} [Fintype n] [DecidableEq n]
    (A_K : Matrix n n ℝ) (wMax : ℝ) (k : ℕ) :
    canonicalDisturbanceBound A_K wMax (k + 1) =
      canonicalDisturbanceBound A_K wMax k + maxRowL1Norm (A_K ^ k) * wMax := by
  simp only [canonicalDisturbanceBound_def, Finset.sum_range_succ',
    show k + 1 - 1 - 0 = k by omega,
    show ∀ i, k + 1 - 1 - (i + 1) = k - 1 - i from fun _ ↦ by omega]

private lemma inputTighteningTuple_kBar_zero {dim N L : ℕ} (hdim : 0 < dim)
    (rhoA dBar : ℕ → ℝ) (cPe Gamma xMax : ℝ) (k : ℕ) :
    inputTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax 0 k = (0, 0, 0, 0) := by
  induction k using Nat.strong_induction_on with | ind k ih =>
  by_cases hk : k < dim
  · simp [inputTighteningTuple_of_lt hdim rhoA dBar cPe Gamma xMax 0 hk]
  · rw [← Nat.sub_add_cancel (Nat.not_lt.mp hk), inputTighteningTuple_add_dim,
      ih _ (Nat.sub_lt (by omega) hdim)]; simp

private noncomputable def oneDHalf : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 2

private lemma oneDHalf_pow (k : ℕ) : oneDHalf ^ k = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => ext i j; fin_cases i; fin_cases j; simp
  | succ k ih =>
    rw [pow_succ, ih]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, oneDHalf]; ring

private lemma oneDHalf_props (k : ℕ) :
    maxRowL1Norm (oneDHalf ^ k) = (1 / 2 : ℝ) ^ k ∧
    cumulatedDisturbance oneDHalf (fun _ _ ↦ (1 : ℝ)) k 0 = 2 - 2 * (1 / 2 : ℝ) ^ k ∧
    canonicalDisturbanceBound oneDHalf 1 k = 2 - 2 * (1 / 2 : ℝ) ^ k := by
  have hrho : ∀ m, maxRowL1Norm (oneDHalf ^ m) = (1 / 2 : ℝ) ^ m := fun m ↦ le_antisymm
    ((maxRowL1Norm_le_iff _).mpr ⟨by positivity, fun i ↦ by fin_cases i; simp [rowL1Norm_def,
      oneDHalf_pow]⟩) (by simpa [rowL1Norm_def, oneDHalf_pow] using
        rowL1Norm_le_maxRowL1Norm (oneDHalf ^ m) (0 : Fin 1))
  refine ⟨hrho k, ?_, ?_⟩
  · induction k with
    | zero => simp [cumulatedDisturbance_zero]
    | succ k ih =>
      rw [cumulatedDisturbance_succ, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      change oneDHalf 0 0 * _ + 1 = _; rw [ih]; simp [oneDHalf]; ring
  · induction k with
    | zero => simp [canonicalDisturbanceBound_def]
    | succ k ih => rw [canonicalDisturbanceBound_succ, ih, hrho k]; ring

private lemma colL1Norm_pinv_le_of_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (H : Matrix m n ℝ) (q : m) {x : n → ℝ} (hx : H *ᵥ x = Pi.single q 1) {C : ℝ} (hC : 0 ≤ C)
    (hxC : (Fintype.card n : ℝ) * ∑ j : n, x j ^ 2 ≤ C ^ 2) : colL1Norm H.pinv q ≤ C := by
  let P : Matrix n n ℝ := H.pinv * H; let p : n → ℝ := P *ᵥ x
  have hPT : Pᵀ = P := by simpa [P, conjTranspose_eq_transpose_of_trivial] using
    (isHermitian_pinv_mul H).eq
  have hPP : P * P = P := by
    dsimp [P]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc H, Matrix.mul_pinv_mul_self]
  have hxpx : ∑ j, x j * p j = ∑ j, p j ^ 2 := by
    simpa [dotProduct, sq] using (calc p ⬝ᵥ p
      _ = x ⬝ᵥ (Pᵀ *ᵥ p) := by rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm,
          ← mulVec_transpose]
      _ = x ⬝ᵥ p := by rw [hPT, mulVec_mulVec, hPP]).symm
  have hd : 0 ≤ ∑ j, (x j - p j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    at hd
  have hpinv : ∑ j, (H.pinv *ᵥ Pi.single q 1) j ^ 2 ≤ ∑ j, x j ^ 2 := by
    rw [← hx, mulVec_mulVec]; change ∑ j, p j ^ 2 ≤ _; linarith [hxpx]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
    (fun _ ↦ (1 : ℝ)) (fun j ↦ |(H.pinv *ᵥ Pi.single q 1) j|)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul, sq_abs]
    at hcs
  have hcol : colL1Norm H.pinv q = ∑ j, |(H.pinv *ᵥ Pi.single q 1) j| := by
    simp [colL1Norm_def, Matrix.mulVec, dotProduct, Pi.single_apply]
  nlinarith [colL1Norm_nonneg H.pinv q, hcol ▸ le_trans hcs
    (le_trans (mul_le_mul_of_nonneg_left hpinv (Nat.cast_nonneg _)) hxC)]

private lemma openLoopPredictedState_smul_add {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A_K : Matrix n n ℝ) (B : Matrix n m ℝ) (c : ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (k : ℕ) :
    openLoopPredictedState A_K B (c • x₀) (fun i r ↦ c * u i r) k =
      c • (A_K ^ k *ᵥ x₀ + controlTrajectory A_K B 0 u k) := by
  induction k with
  | zero => simp [openLoopPredictedState_zero]
  | succ k ih =>
    rw [openLoopPredictedState_succ, ih, controlTrajectory_succ, pow_succ', mulVec_smul,
      mulVec_add, ← mulVec_mulVec, show (fun r ↦ c * u k r) = c • u k from rfl, mulVec_smul]
    simp only [smul_add, add_assoc]

/-! ### 1. Lemma 1 proof typo: `d̄_{N-L-1}` vs. `d̄_{N-L+k}` -/

/-- **Erratum 1 counterexample and repair (, Lemma 1 proof)**:
on `(A = 1/2, B = 1, K = 0)` (`L = 2`, `N = 4`, `w_max = 1`, `w^d ≡ 1`, `α = e_2`),
`‖H_1(d^d_{[0,N-L]}) α‖_∞ = 3/2 > d̄_{N-L-1} ‖α‖₁ = 1`, while `prediction_error_bound_sf` holds
with `d̄_{N-L+k}`. -/
theorem erratum_pred_error_proof_dBar_sub_false :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 2
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1; let K : Matrix (Fin 1) (Fin 1) ℝ := 0
    let A_K := preStabMatrix A B K; let L := 2; let N := 4; let wMax : ℝ := 1
    let w_d : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1; let nu_d : ℕ → Fin 1 → ℝ := 0
    let x_d := cumulatedDisturbance A_K w_d
    let dBar := canonicalDisturbanceBound A_K wMax; let rhoA := canonicalPowerBound A_K
    let alpha : Fin (N + 1 - L) → ℝ := Pi.single ⟨2, by omega⟩ 1
    let zStar : DecisionSF (Fin 1) (Fin 1) L (N + 1 - L) :=
      (alpha, fun k i ↦ cumulatedDisturbance A_K w_d (k.1 + 2) i, 0, 0)
    Matrix.IsControllable A B ∧ IsDisturbedStateTrajectory A_K B x_d nu_d w_d N ∧
    (∀ i < N, inDisturbanceBox wMax (w_d i)) ∧
    IsFeasibleSF nu_d x_d K N L (by decide) rhoA dBar (1 / 100) 1 100 100 0 0 zStar ∧
    ‖∑ j : Fin (N + 1 - L), alpha j • cumulatedDisturbance A_K w_d (0 + j.1)‖ >
      dBar (N - L - 1) * (∑ j : Fin (N + 1 - L), |alpha j|) ∧
    ‖∑ j : Fin (N + 1 - L), alpha j • cumulatedDisturbance A_K w_d (0 + j.1)‖ ≤
      dBar (N - L + 0) * (∑ j : Fin (N + 1 - L), |alpha j|) ∧
    (∀ k : Fin (L + 1),
      ‖openLoopPredictedState A_K B 0
          (fun i ↦ if h : i < L then zStar.2.2.1 ⟨i, h⟩ else 0) k.1 - zStar.2.2.2 k‖ ≤
        cAlpha rhoA dBar N L k.1 * (∑ j : Fin (N + 1 - L), |zStar.1 j|) +
        cSigma rhoA k.1 * ‖zStar.2.1‖) := by
  intro A B K A_K L N wMax w_d nu_d x_d dBar rhoA alpha zStar
  have hAK : A_K = oneDHalf := by ext i j; simp [A_K, preStabMatrix_def, A, B, K, oneDHalf]
  have htraj : IsDisturbedStateTrajectory A_K B x_d nu_d w_d N :=
    fun k _ ↦ by simp [x_d, nu_d, cumulatedDisturbance_succ]
  have hsum_a : (∑ j : Fin (N + 1 - L), |alpha j|) = 1 := by
    dsimp [N, L, alpha]; simp [Fin.sum_univ_three]
  have hnorm_sum :
      ‖∑ j : Fin (N + 1 - L), alpha j • cumulatedDisturbance A_K w_d (0 + j.1)‖ = 3 / 2 := by
    have hvec : cumulatedDisturbance oneDHalf w_d 2 = fun _ ↦ (3 / 2 : ℝ) := by
      ext i; rw [Fin.eq_zero i, show w_d = fun _ _ ↦ (1 : ℝ) from rfl, (oneDHalf_props 2).2.1]
      norm_num
    rw [show (∑ j : Fin (N + 1 - L), alpha j • cumulatedDisturbance A_K w_d (0 + j.1)) =
      cumulatedDisturbance A_K w_d 2 from by dsimp [N, L, alpha]; simp, hAK, hvec, pi_norm_const]
    norm_num
  have hd_eq : ∀ k, dBar k = 2 - 2 * (1 / 2 : ℝ) ^ k :=
    fun k ↦ by simp only [dBar, wMax, hAK, (oneDHalf_props k).2.2]
  have hrho_eq : ∀ k, rhoA k = (1 / 2 : ℝ) ^ k :=
    fun k ↦ by simp only [rhoA, canonicalPowerBound_def, hAK, (oneDHalf_props k).1]
  have hfeas : IsFeasibleSF nu_d x_d K N L (by decide) rhoA dBar (1 / 100) 1 100 100 0 0 zStar := by
    have hsig : ‖zStar.2.1‖ ≤ 15 / 8 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun k ↦
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
        rw [Fin.eq_zero i]; fin_cases k <;> simp [zStar, hAK, w_d,
          (oneDHalf_props _).2.1] <;> norm_num
    have ht0 := stateTighteningTuple_of_lt (dim := Fintype.card (Fin 1)) (N := N) (L := L)
      (by decide) rhoA dBar (1 / 100) 1 100 (k := 0) (by decide)
    have ht1 := stateTighteningTuple_add_dim (dim := Fintype.card (Fin 1)) (N := N) (L := L)
      (by decide) rhoA dBar (1 / 100) 1 100 0
    simp only [Fintype.card_fin, zero_add] at ht1 ht0; rw [ht0] at ht1
    refine ⟨fun _ _ ↦ by simp [nu_d, zStar], fun k i ↦ (by
        rw [Fin.eq_zero i]; dsimp [N, L, zStar, alpha, x_d]
        simp [colBlockHankel_mulVec_apply, Pi.single_apply]),
      rfl, rfl, fun k ↦ by fin_cases k <;> simp only [aU_def, aAlpha_def, aSigma_def, aC_def, ht0,
        ht1, Fintype.card_fin, cAlpha_def, cSigma_def, hrho_eq, hd_eq, zStar, Pi.zero_apply,
        norm_zero, zero_add, hsum_a] <;> norm_num <;> nlinarith [hsig],
      fun _ ↦ by simp [bU_def, bAlpha_def, bSigma_def, bC_def, inputTighteningTuple_kBar_zero,
        zStar, K]⟩
  refine ⟨by simpa [B] using isControllable_one_right A, htraj, fun _ _ ↦ inDisturbanceBox_ones,
    hfeas, by rw [hnorm_sum, hsum_a, show N - L - 1 = 1 by rfl, hd_eq]; norm_num,
    by rw [hnorm_sum, hsum_a, show N - L + 0 = 2 by rfl, hd_eq]; norm_num, fun k ↦ (by
    simpa only [← Pi.norm_def] using prediction_error_bound_sf (A_K := A_K) (B := B) (K := K)
      (by omega) (by decide) (by norm_num [wMax]) htraj (fun _ _ ↦ inDisturbanceBox_ones)
      (isPowerBound_canonical A_K) (isDisturbanceBound_canonical A_K wMax) hfeas k)⟩

/-! ### 2. Slack bound horizon index: `d̄_{N-1}` vs. `d̄_N` -/

private noncomputable def nuD2 : ℕ → Fin 1 → ℝ := fun k _ ↦
  if k = 3 then 100000 else if k = 5 then -(50000000 : ℝ)
  else if k = 6 then (62469 / 250 : ℝ) * 100000 else 0

private noncomputable def xHatD2 : ℕ → Fin 1 → ℝ :=
  controlTrajectory oneDHalf (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 nuD2

private lemma nuD2_pe : IsColPersistentlyExciting nuD2 4 4 := by
  rw [isColPersistentlyExciting_iff_mulVec_surjective]; intro y
  let S : ℝ := 100000; let f : ℕ → ℝ := fun r ↦ if h : r < 4 then y (⟨r, h⟩, 0) else 0
  refine ⟨![(f 3 + 500 * f 1 - 62469 / 250 * f 0) / S, (f 2 + 500 * f 0) / S,
    f 1 / S, f 0 / S], ?_⟩
  ext ⟨r, j⟩; fin_cases j; fin_cases r <;>
    simp [colBlockHankel_mulVec_apply, Fin.sum_univ_four, nuD2, S, f] <;> ring

private lemma xHatD2_vals : xHatD2 2 0 = 0 ∧ xHatD2 3 0 = 0 ∧ xHatD2 4 0 = 100000 ∧
    xHatD2 5 0 = 50000 ∧ xHatD2 7 0 = 100 := by
  have hs : ∀ k, xHatD2 (k + 1) 0 = (1 / 2 : ℝ) * xHatD2 k 0 + nuD2 k 0 := fun k ↦ by
    dsimp only [xHatD2]; rw [Matrix.controlTrajectory_succ]
    simp [Matrix.mulVec, dotProduct, oneDHalf]
  have h0 : xHatD2 0 0 = 0 := rfl; simp only [hs, h0, nuD2]; norm_num

private lemma erratum2_cPe_le : cPeConstant nuD2 xHatD2 2 7 ≤ 1 / 50 := by
  obtain ⟨hx2, hx3, hx4, _, _⟩ := xHatD2_vals
  let H := hankelInputUndistState nuD2 xHatD2 2 7
  rw [cPeConstant_def, maxColL1Norm_le_iff]; refine ⟨by norm_num, fun q ↦ ?_⟩
  have hcol : ∀ q (x : Fin 6 → ℝ), (∀ r' : Fin 2, ∑ j : Fin 6, nuD2 (r'.1 + j.1) 0 * x j =
      (Pi.single q (1 : ℝ) : ((Fin 2 × Fin 1) ⊕ Fin 1) → ℝ) (Sum.inl (r', 0))) →
      ∑ j : Fin 6, xHatD2 j.1 0 * x j =
        (Pi.single q (1 : ℝ) : ((Fin 2 × Fin 1) ⊕ Fin 1) → ℝ) (Sum.inr 0) →
      (6 : ℝ) * ∑ j : Fin 6, x j ^ 2 ≤ (1 / 50 : ℝ) ^ 2 → colL1Norm H.pinv q ≤ 1 / 50 :=
    fun q x hl hr hxC ↦ colL1Norm_pinv_le_of_mulVec H q (by
      ext (⟨r', s'⟩ | i')
      · fin_cases s'; simpa [H, Matrix.mulVec, dotProduct, hankelInputUndistState_def,
          colBlockHankel_apply] using hl r'
      · fin_cases i'; simpa [H, Matrix.mulVec, dotProduct, hankelInputUndistState_def,
          colBlockHankel_apply] using hr) (by norm_num) (by simpa using hxC)
  rcases q with ⟨r, s⟩ | i
  · fin_cases s; fin_cases r
    · exact hcol _ ![0, 0, 0, 1 / 100000, 0, 0] (fun r' ↦ by fin_cases r' <;>
        simp [Fin.sum_univ_six, nuD2]) (by simp [Fin.sum_univ_six, hx3])
        (by simp [Fin.sum_univ_six]; norm_num)
    · exact hcol _ ![0, 0, 1 / 100000, 0, 0, 0] (fun r' ↦ by fin_cases r' <;>
        simp [Fin.sum_univ_six, nuD2]) (by simp [Fin.sum_univ_six, hx2])
        (by simp [Fin.sum_univ_six]; norm_num)
  · fin_cases i; exact hcol _ ![0, 0, 500 / 100000, 0, 1 / 100000, 0]
      (fun r' ↦ by fin_cases r' <;> simp [Fin.sum_univ_six, nuD2]; norm_num)
      (by simp [Fin.sum_univ_six, hx2, hx4]) (by simp [Fin.sum_univ_six]; norm_num)

/-- **Slack bound horizon index counterexample**:
on `(A = 1/2, B = 1, K = 0)` with `L = 2`, `N = 7`, `w_max = 1`, `w^d ≡ 1`, `candidateDecisionSF`
satisfies `‖σ'‖_∞ = 3961/4 > 31595/32 = d̄_{N-1} ‖α'‖₁ + d̄_1`, while `candidate_sigma_linfty_le`
holds with `d̄_N = 127/64` (`d̄_{N-1} < d̄_N`). -/
theorem erratum_sigma_bound_dBar_N_minus_one_false :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 2
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1; let K : Matrix (Fin 1) (Fin 1) ℝ := 0
    let A_K := preStabMatrix A B K; let L := 2; let N := 7; let wMax : ℝ := 1
    let w_d : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
    let nu_d : ℕ → Fin 1 → ℝ := fun k _ ↦
      if k = 3 then 100000 else if k = 5 then -(50000000 : ℝ)
      else if k = 6 then (62469 / 250 : ℝ) * 100000 else 0
    let xHat_d := Matrix.controlTrajectory A_K B 0 nu_d
    let x_d := fun k ↦ xHat_d k + cumulatedDisturbance A_K w_d k
    let dBar := canonicalDisturbanceBound A_K wMax; let rhoA := canonicalPowerBound A_K
    let cPe := cPeConstant nu_d xHat_d L N; let Gamma : ℝ := 1 / 2
    let alphaStar : Fin (N + 1 - L) → ℝ := fun j ↦
      if j.1 = 2 then -250001 else if j.1 = 3 then 250 else 0
    let nuStar : Fin L → Fin 1 → ℝ := fun k _ ↦
      if k.1 = 0 then 250 * 100000 else -250001 * 100000
    let xBarStar : Fin (L + 1) → Fin 1 → ℝ := fun k _ ↦
      if k.1 = 1 then 250 * 100000 else 0
    let sigmaStar : Fin (L + 1) → Fin 1 → ℝ := fun k i ↦
      (Matrix.colBlockHankel x_d (L + 1) (N + 1 - L) *ᵥ alphaStar) (k, i) - xBarStar k i
    let zStar : DecisionSF (Fin 1) (Fin 1) L (N + 1 - L) :=
      (alphaStar, sigmaStar, nuStar, xBarStar)
    let nuDb : Fin (Fintype.card (Fin 1)) → Fin 1 → ℝ := fun _ _ ↦ 124938 * 100000
    let xNext := openLoopPredictedState A_K B 0
      (fun i ↦ if h : i < L then zStar.2.2.1 ⟨i, h⟩ else 0) 1
    let zCand := candidateDecisionSF A_K B nu_d x_d (undisturbedState A_K x_d w_d)
      N L xNext zStar nuDb
    Matrix.IsControllable A B ∧ IsDisturbedStateTrajectory A_K B x_d nu_d w_d N ∧
    (∀ i < N, inDisturbanceBox wMax (w_d i)) ∧
    Matrix.IsColPersistentlyExciting nu_d (L + 1 + 1) (N + 1 - (L + 1 + 1)) ∧
    HasDeadbeatGain A_K B Gamma ∧ cPe ≤ 1 / 50 ∧
    IsFeasibleSF nu_d x_d K N L (by decide) rhoA dBar cPe Gamma (10 ^ 18) (10 ^ 18) 0 0 zStar ∧
    dBar (N - 1) < dBar N ∧
    ‖zCand.2.1‖ > dBar (N - 1) * (∑ j : Fin (N + 1 - L), |zCand.1 j|) + dBar 1 ∧
    (∀ k : Fin (L + 1),
      ‖zCand.2.1 k‖ ≤ dBar N * (∑ j : Fin (N + 1 - L), |zCand.1 j|) + dBar 1) := by
  intro A B K A_K L N wMax w_d nu_d xHat_d x_d dBar rhoA cPe Gamma alphaStar nuStar xBarStar
    sigmaStar zStar nuDb xNext zCand
  have hAK : A_K = oneDHalf := by ext i j; simp [A_K, preStabMatrix_def, A, B, K, oneDHalf]
  have hnu_eq : nu_d = nuD2 := by ext k i; fin_cases i; rfl
  have hxHat_eq : xHat_d = xHatD2 := by simp only [xHat_d, hAK, hnu_eq, B, xHatD2]
  obtain ⟨hx2, hx3, hx4, hx5, hx7⟩ := hxHat_eq ▸ xHatD2_vals
  have hctrl : IsControllable A B := by simpa [B] using isControllable_one_right A
  have htraj : IsDisturbedStateTrajectory A_K B x_d nu_d w_d N := fun k _ ↦ by
    dsimp only [x_d, xHat_d]
    rw [cumulatedDisturbance_succ, Matrix.controlTrajectory_succ, mulVec_add]; abel
  have hGamma : HasDeadbeatGain A_K B Gamma :=
    ⟨by norm_num [Gamma], fun x ↦ ⟨fun _ ↦ -(1 / 2 : ℝ) • x,
    by ext i; rw [Fin.eq_zero i]; simp [controlTrajectory_succ, controlTrajectory_zero, hAK, B,
      Matrix.mulVec, dotProduct, oneDHalf],
    by simp [Gamma, show |x 0| = ‖x‖ by rw [Pi.norm_def, Finset.univ_unique]; simp]⟩⟩
  have hcPe_le : cPe ≤ 1 / 50 := by simpa only [cPe, hxHat_eq, hnu_eq] using erratum2_cPe_le
  have hrho_eq : ∀ k, rhoA k = (1 / 2 : ℝ) ^ k :=
    fun k ↦ by simp only [rhoA, canonicalPowerBound_def, hAK, (oneDHalf_props k).1]
  have hd_eq : ∀ k, dBar k = 2 - 2 * (1 / 2 : ℝ) ^ k :=
    fun k ↦ by simp only [dBar, wMax, hAK, (oneDHalf_props k).2.2]
  have hd_val : ∀ k : ℕ, cumulatedDisturbance A_K w_d k 0 = 2 - 2 * (1 / 2 : ℝ) ^ k :=
    fun k ↦ hAK ▸ (oneDHalf_props k).2.1
  have hfeas : IsFeasibleSF nu_d x_d K N L (by decide) rhoA dBar cPe Gamma
      (10 ^ 18) (10 ^ 18) 0 0 zStar := by
    have hsig_norm : ‖zStar.2.1‖ ≤ 10 ^ 12 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun k ↦
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
        rw [Fin.eq_zero i]; fin_cases k <;> simp [zStar, sigmaStar, x_d, alphaStar, xBarStar, N, L,
          Fin.sum_univ_six, colBlockHankel_mulVec_apply, hx2, hx3, hx4, hx5, hd_val] <;> norm_num
    have hsum_u : (∑ j : Fin L, ∑ r : Fin 1, |zStar.2.2.1 j r|) = 250251 * 100000 := by
      dsimp [L, zStar, nuStar]; simp [Fin.sum_univ_two]; norm_num
    have hsum_a : (∑ j : Fin (N + 1 - L), |zStar.1 j|) = 250251 := by
      dsimp [N, L, zStar, alphaStar]; simp [Fin.sum_univ_six]; norm_num
    have ht0 := stateTighteningTuple_of_lt (dim := Fintype.card (Fin 1)) (N := N) (L := L)
      (by decide) rhoA dBar cPe Gamma (10 ^ 18) (k := 0) (by decide)
    have ht1 := stateTighteningTuple_add_dim (dim := Fintype.card (Fin 1)) (N := N) (L := L)
      (by decide) rhoA dBar cPe Gamma (10 ^ 18) 0
    simp only [Fintype.card_fin, zero_add] at ht1 ht0; rw [ht0] at ht1
    refine ⟨fun k r ↦ by rw [Fin.eq_zero r]; fin_cases k <;> simp [zStar, alphaStar, nuStar,
        colBlockHankel_mulVec_apply, N, L, Fin.sum_univ_six, hnu_eq, nuD2] <;> norm_num,
      fun _ _ ↦ by simp [zStar, sigmaStar], rfl, rfl, fun k ↦ ?_,
      fun k ↦ by simp only [bU_def, bAlpha_def, bSigma_def, bC_def, inputTighteningTuple_kBar_zero,
        zero_mul, add_zero, zStar, K, zero_mulVec, norm_zero]; fin_cases k <;>
        (rw [pi_norm_const]; norm_num [nuStar])⟩
    fin_cases k
    · simp only [aU_def, aAlpha_def, aSigma_def, aC_def, Fintype.card_fin, ht0, cAlpha_def,
        cSigma_def, hrho_eq, hd_eq, zStar, xBarStar, hsum_a]; norm_num; nlinarith [hsig_norm]
    · have hxB1 : ‖xBarStar (⟨1, by decide⟩ : Fin L).castSucc‖ = 250 * 100000 := by
        rw [pi_norm_const]; norm_num [xBarStar]
      simp only [aU_def, aAlpha_def, aSigma_def, aC_def, Fintype.card_fin, ht1, cAlpha_def,
        cSigma_def, hrho_eq, hd_eq, zStar, hsum_u, hsum_a, hxB1]; norm_num
      nlinarith [cPeConstant_nonneg nu_d xHat_d L N, hcPe_le, hsig_norm]
  have hxNext_val : xNext = fun _ ↦ 250 * 100000 := by
    ext i; rw [Fin.eq_zero i]
    simp [xNext, openLoopPredictedState_succ, openLoopPredictedState_zero, zStar, nuStar, B]
    norm_num
  have hx0_z : zStar.2.2.2 ⟨0, Nat.succ_pos L⟩ = 0 := by ext i; simp [zStar, xBarStar]
  have hdb_zero : controlTrajectory A_K B (openLoopPredictedState A_K B
      (zStar.2.2.2 ⟨0, Nat.succ_pos L⟩) (fun i ↦ if h : i < L then zStar.2.2.1 ⟨i, h⟩ else 0) L)
      (fun j ↦ if hj : j < Fintype.card (Fin 1) then nuDb ⟨j, hj⟩ else 0)
      (Fintype.card (Fin 1)) = 0 := by
    have hxHat2 : openLoopPredictedState A_K B 0
        (fun i ↦ if h : i < L then zStar.2.2.1 ⟨i, h⟩ else 0) 2 = fun _ ↦ -249876 * 100000 := by
      ext i; rw [Fin.eq_zero i, openLoopPredictedState_succ]
      change (A_K *ᵥ xNext + B *ᵥ nuStar ⟨1, by decide⟩) 0 = -249876 * 100000
      rw [hxNext_val]; simp [Matrix.mulVec, dotProduct, hAK, oneDHalf, B, nuStar]; norm_num
    ext i; rw [Fin.eq_zero i]; simp only [Fintype.card_fin, controlTrajectory_succ,
      controlTrajectory_zero, hx0_z, L]; rw [hxHat2]
    simp [Matrix.mulVec, dotProduct, hAK, oneDHalf, B, nuDb]; norm_num
  have halphaCand : zCand.1 = ![0, 0, 0, -1, 0, 500] := by
    let H := hankelInputUndistState nu_d xHat_d L N
    let u : (Fin L × Fin 1) ⊕ Fin 1 → ℝ :=
      fun q ↦ if q = Sum.inl (⟨0, by decide⟩, 0) then -(1 / 100000 : ℝ) else 0
    have hHT : Hᵀ *ᵥ u = ![0, 0, 0, -1, 0, 500] := by
      ext j; fin_cases j <;> simp [H, hankelInputUndistState_def, Matrix.mulVec, dotProduct, u, L,
        colBlockHankel_apply, hnu_eq, nuD2] <;> norm_num
    have hHu : Sum.elim (fun p : Fin L × Fin 1 ↦ candidateNuSF L 1 zStar.2.2.1 nuDb p.1 p.2)
        xNext = H *ᵥ (Hᵀ *ᵥ u) := by
      let nuDb1 : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 124938 * 100000
      have hnuDb : nuDb = nuDb1 := rfl
      rw [hHT]; ext (⟨r, s⟩ | i)
      · fin_cases s; change candidateNuSF 2 1 zStar.2.2.1 nuDb1 r 0 = _
        rw [candidateNuSF_def]
        fin_cases r <;> simp [H, hankelInputUndistState_def, colBlockHankel_mulVec_apply, N, L,
          Fin.sum_univ_six, hnu_eq, nuD2, zStar, nuStar, nuDb1] <;> norm_num
      · rw [Fin.eq_zero i]; simp [H, hankelInputUndistState_def, Matrix.mulVec, dotProduct,
          colBlockHankel_apply, N, L, Fin.sum_univ_six, hxNext_val, hx3, hx5]; norm_num
    have hpinv_HT : H.pinv *ᵥ (H *ᵥ (Hᵀ *ᵥ u)) = Hᵀ *ᵥ u := by
      have h1 : H * (H.pinv * H) = H := by rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
      have hPT : (H.pinv * H)ᵀ = H.pinv * H := by
        simpa [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul H).eq
      have h2 : (H.pinv * H) * Hᵀ = Hᵀ := by
        calc (H.pinv * H) * Hᵀ = (H.pinv * H)ᵀ * Hᵀ := by rw [hPT]
          _ = (H * (H.pinv * H))ᵀ := (Matrix.transpose_mul H (H.pinv * H)).symm
          _ = Hᵀ := by rw [h1]
      rw [mulVec_mulVec, mulVec_mulVec, h2]
    dsimp [zCand]; rw [candidateDecisionSF_def]; dsimp
    rw [show undisturbedState A_K x_d w_d = xHat_d from by ext; simp [x_d, undisturbedState_def],
      candidateAlphaSF_def]
    change H.pinv *ᵥ Sum.elim (fun p : Fin L × Fin 1 ↦ candidateNuSF L 1 zStar.2.2.1 nuDb p.1 p.2)
      xNext = _; rw [hHu, hpinv_HT, hHT]
  have hsig2_val : zCand.2.1 ⟨2, by decide⟩ 0 = 3961 / 4 := by
    have hxC2 : candidateXSF A_K B L (Fintype.card (Fin 1)) xNext
        (openLoopPredictedState A_K B (zStar.2.2.2 0)
          fun i ↦ if h : i < L then zStar.2.2.1 ⟨i, h⟩ else 0) nuDb ⟨2, by decide⟩ 0 = 0 := by
      simp only [candidateXSF_def, OfNat.ofNat_ne_zero, ↓reduceIte,
        show ¬ (2 ≤ L - Fintype.card (Fin 1)) by decide,
        show 2 - (L - Fintype.card (Fin 1)) = Fintype.card (Fin 1) by decide]
      exact congrFun hdb_zero 0
    dsimp [zCand] at halphaCand ⊢; rw [candidateDecisionSF_def] at halphaCand ⊢
    dsimp at halphaCand ⊢; rw [candidateSigmaSF_def, hxC2, sub_zero, halphaCand,
      colBlockHankel_mulVec_apply]
    change (∑ x : Fin 6, x_d (2 + x.1) 0 * ![0, 0, 0, -1, 0, 500] x) = 3961 / 4
    simp [Fin.sum_univ_six, x_d, hx5, hx7, hd_val]; norm_num
  refine ⟨hctrl, htraj, fun _ _ ↦ inDisturbanceBox_ones, hnu_eq ▸ nuD2_pe, hGamma, hcPe_le, hfeas,
    by rw [show N - 1 = 6 by rfl, show N = 7 by rfl, hd_eq, hd_eq]; norm_num, ?_, fun k ↦ ?_⟩
  · have ha : |zCand.2.1 ⟨2, by decide⟩ 0| ≤ ‖zCand.2.1 ⟨2, by decide⟩‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (zCand.2.1 ⟨2, by decide⟩) 0
    rw [hsig2_val] at ha; norm_num at ha
    have h1 := le_trans ha (norm_le_pi_norm zCand.2.1 ⟨2, by decide⟩)
    have hsum : (∑ j : Fin (N + 1 - L), |zCand.1 j|) = 501 := by
      dsimp [N, L]; rw [halphaCand]; simp [Fin.sum_univ_six]; norm_num
    rw [hsum, show N - 1 = 6 by rfl, hd_eq, hd_eq]; linarith
  · have hAB_K : IsControllable A_K B := (isControllable_add_mul_iff K).mpr hctrl
    have hPE_L : IsColPersistentlyExciting nu_d (L + Fintype.card (Fin 1))
        (N + 1 - (L + Fintype.card (Fin 1))) :=
      (hnu_eq ▸ nuD2_pe).mono_totalLength (by decide) (by decide) (by decide)
    have hnext_eq : xNext = openLoopPredictedState A_K B (zStar.2.2.2 ⟨0, Nat.succ_pos L⟩)
        (fun i ↦ if h : i < L then zStar.2.2.1 ⟨i, h⟩ else 0) (Fintype.card (Fin 1)) + 0 := by
      rw [hx0_z, add_zero]; rfl
    simpa only [Fintype.card_fin] using candidate_sigma_linfty_le hAB_K (by decide) (by decide)
      (by decide) (by norm_num [wMax]) htraj (fun _ _ ↦ inDisturbanceBox_ones) hPE_L
      (isDisturbanceBound_canonical A_K wMax) xNext 0 (by simp [(isDisturbanceBound_canonical A_K
        wMax).nonneg (by norm_num [wMax])]) zStar nuDb hdb_zero hnext_eq k

/-! ### 3. Intermediate-step infeasibility (, Theorem 1) -/

private noncomputable def nuD3 : ℕ → Fin 1 → ℝ := fun k _ ↦
  if k = 6 then 1 else if k = 8 then 100 else 0

private lemma nuD3_pe : IsColPersistentlyExciting nuD3 7 7 := by
  rw [isColPersistentlyExciting_iff_mulVec_surjective]; intro y
  let f : ℕ → ℝ := fun r ↦ if h : r < 7 then y (⟨r, h⟩, 0) else 0
  let g6 := f 0; let g5 := f 1; let g4 := f 2 - 100 * g6; let g3 := f 3 - 100 * g5
  let g2 := f 4 - 100 * g4; let g1 := f 5 - 100 * g3; let g0 := f 6 - 100 * g2
  refine ⟨![g0, g1, g2, g3, g4, g5, g6], ?_⟩; ext ⟨r, j⟩; rw [Fin.eq_zero j]
  fin_cases r <;> simp [colBlockHankel_mulVec_apply, Fin.sum_univ_succ, nuD3, g0, g1, g2, g3, g4,
    g5, g6, f]

private lemma shiftMatrixFinTwo_sq : shiftMatrixFinTwo * shiftMatrixFinTwo = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, shiftMatrixFinTwo_apply]

private lemma erratum3_rho_dBar (wMax : ℝ) :
    canonicalPowerBound shiftMatrixFinTwo 0 = 1 ∧ canonicalPowerBound shiftMatrixFinTwo 1 = 1 ∧
    (∀ k, 2 ≤ k → canonicalPowerBound shiftMatrixFinTwo k = 0) ∧
    canonicalDisturbanceBound shiftMatrixFinTwo wMax 0 = 0 ∧
    canonicalDisturbanceBound shiftMatrixFinTwo wMax 1 = wMax ∧
    (∀ k, 2 ≤ k → canonicalDisturbanceBound shiftMatrixFinTwo wMax k = 2 * wMax) := by
  have hrho0 : canonicalPowerBound shiftMatrixFinTwo 0 = 1 := le_antisymm
    ((maxRowL1Norm_le_iff _).mpr ⟨zero_le_one, fun i ↦ by fin_cases i <;> simp [rowL1Norm_def]⟩)
    (le_trans (by simp [rowL1Norm_def]) (rowL1Norm_le_maxRowL1Norm _ 0))
  have hrho1 : canonicalPowerBound shiftMatrixFinTwo 1 = 1 := le_antisymm
    ((maxRowL1Norm_le_iff _).mpr ⟨zero_le_one, fun i ↦ by
      fin_cases i <;> simp [rowL1Norm_def, shiftMatrixFinTwo_apply]⟩)
    (le_trans (by simp [rowL1Norm_def, shiftMatrixFinTwo_apply]) (rowL1Norm_le_maxRowL1Norm _ 0))
  have hrho2 : ∀ k, 2 ≤ k → canonicalPowerBound shiftMatrixFinTwo k = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [canonicalPowerBound_def, pow_add, pow_two, shiftMatrixFinTwo_sq, mul_zero,
      maxRowL1Norm_zero]
  have hd0 : canonicalDisturbanceBound shiftMatrixFinTwo wMax 0 = 0 := by
    simp [canonicalDisturbanceBound_def]
  have hd1 : canonicalDisturbanceBound shiftMatrixFinTwo wMax 1 = wMax := by
    rw [canonicalDisturbanceBound_succ, hd0, zero_add,
      show maxRowL1Norm (shiftMatrixFinTwo ^ 0) = 1 from hrho0, one_mul]
  refine ⟨hrho0, hrho1, hrho2, hd0, hd1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; induction m with
  | zero => rw [zero_add, canonicalDisturbanceBound_succ, hd1,
      show maxRowL1Norm (shiftMatrixFinTwo ^ 1) = 1 from hrho1]; ring
  | succ m ih => rw [show m + 1 + 2 = (m + 2) + 1 by omega, canonicalDisturbanceBound_succ,
      ih (by omega), show maxRowL1Norm (shiftMatrixFinTwo ^ (m + 2)) = 0 from
        hrho2 _ (by omega)]; ring

private lemma erratum3_tight_step (dim N L : ℕ) (hdim : 0 < dim) (hdim_eq : dim = 2)
    (hN : N = 13) (hL : L = 4) (rhoA dBar : ℕ → ℝ) (cPe Gamma wMax a0 xMax : ℝ)
    (hxMax : xMax = 1) (hcPe : 0 < cPe) (hGamma : 0 < Gamma) (hw0 : 0 < wMax)
    (hw1 : wMax ≤ 1 / 10) (hw_big : 100 * (cPe + 1) * (Gamma + 1) * wMax ≤ 1)
    (ha0_le : a0 ≤ 1 / 100) (hrho0 : rhoA 0 = 1) (hrho1 : rhoA 1 = 1)
    (hrho2 : ∀ k, 2 ≤ k → rhoA k = 0) (hd0 : dBar 0 = 0) (hd1 : dBar 1 = wMax)
    (hd2 : ∀ k, 2 ≤ k → dBar k = 2 * wMax) (k0 : ℕ) (hk0 : k0 < 2) :
    aU dim N L hdim rhoA dBar cPe Gamma xMax (k0 + 2) * 0 +
      aAlpha dim N L hdim rhoA dBar cPe Gamma xMax (k0 + 2) * a0 +
      aSigma dim N L hdim rhoA dBar cPe Gamma xMax (k0 + 2) * 0 +
      aC dim N L hdim rhoA dBar cPe Gamma xMax (k0 + 2) ≤ xMax := by
  subst hdim_eq hN hL hxMax
  have hca : ∀ j, 2 ≤ j → cAlpha rhoA dBar 13 4 j = 2 * wMax := fun j hj ↦ by
    simp [cAlpha_def, hrho2 j hj, hd2 (13 - 4 + j) (by omega)]
  have hstep := stateTighteningTuple_add_dim (dim := 2) (N := 13) (L := 4) hdim rhoA dBar
    cPe Gamma 1 k0
  rw [stateTighteningTuple_of_lt (dim := 2) (N := 13) (L := 4) hdim rhoA dBar cPe
    Gamma 1 hk0] at hstep
  have hca_p : cAlpha rhoA dBar 13 4 k0 = 4 * wMax := by
    rcases (by omega : k0 = 0 ∨ k0 = 1) with rfl | rfl <;>
      simp [cAlpha_def, hrho0, hrho1, hd2 9 (by decide), hd2 10 (by decide)] <;> ring
  have hcs_p : cSigma rhoA k0 = 2 := by
    rcases (by omega : k0 = 0 ∨ k0 = 1) with rfl | rfl <;>
      simp [cSigma_def, hrho0, hrho1] <;> norm_num
  have hd_p : dBar k0 ≤ wMax := by
    rcases (by omega : k0 = 0 ∨ k0 = 1) with rfl | rfl <;> simp [hd0, hd1, hw0.le]
  simp only [aU_def, aAlpha_def, aSigma_def, aC_def, hstep, hca_p, hcs_p, hd2 2 le_rfl,
    hd2 13 (by decide), hca 4 (by decide), hca (k0 + 2) (by omega), add_zero, mul_zero,
    Nat.cast_ofNat]
  have hcgw : 0 ≤ cPe * Gamma * wMax := by positivity
  have hcw : 0 ≤ cPe * wMax := by positivity
  have hgw : 0 ≤ Gamma * wMax := by positivity
  have h1a := mul_le_of_le_one_right (by positivity : 0 ≤ 8 * cPe * wMax * Gamma * (2 * wMax) +
    2 * wMax) (by linarith only [ha0_le] : a0 ≤ 1)
  have hsq : 16 * cPe * Gamma * wMax * wMax ≤ 16 * cPe * Gamma * wMax := by
    nlinarith only [hw1, hcgw]
  have h4 : cPe * wMax * (2 * 1 + 2 * (2 * wMax)) ≤ 3 * cPe * wMax := by nlinarith only [hw1, hcw]
  have hcg_exp : 100 * (cPe * Gamma * wMax) + 100 * (cPe * wMax) + 100 * (Gamma * wMax) +
      100 * wMax = 100 * (cPe + 1) * (Gamma + 1) * wMax := by ring
  linarith only [h1a, hsq, h4, hd_p, hcg_exp, hw_big, hcgw, hcw, hgw, hw0]

/-- **Intermediate-step infeasibility counterexample (, Theorem 1)**:
on the Schur-stable (`A_K² = 0`) controllable system `(shiftMatrixFinTwo, singleInputFinTwo, 0)`
with `L = 4`, `N = 13`, `x_max = u_max = 1`, `Q = I₂`, `R = I₁`, for every `λ_α, λ_σ ≥ 1`,
`w̄, c̄_{pe} > 0`, and sufficiently small `w_max > 0`,  is feasible at `t = 0`
with `J_L^*(x₀) ≤ 3`, yet the closed-loop state `x₁` at step `t = 1` is infeasible. -/
theorem erratum_sf_intermediate_step_infeasible :
    let A := Matrix.shiftMatrixFinTwo; let B := Matrix.singleInputFinTwo
    let K : Matrix (Fin 1) (Fin 2) ℝ := 0; let A_K := preStabMatrix A B K
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1; let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let L := 4; let N := 13; let xMax : ℝ := 1; let uMax : ℝ := 1; let kBar : ℝ := 0
    let nu_d : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 6 then 1 else if k = 8 then 100 else 0
    let w_d : ℕ → Fin 2 → ℝ := 0; let xHat_d := Matrix.controlTrajectory A_K B 0 nu_d
    let x_d := fun k ↦ xHat_d k + cumulatedDisturbance A_K w_d k
    let rhoA := canonicalPowerBound A_K; let cPe := cPeConstant nu_d xHat_d L N
    let Gamma := Classical.choose (exists_hasDeadbeatGain_of_isControllable K
      Matrix.isControllable_shiftMatrixFinTwo)
    Matrix.IsControllable A B ∧ A_K ^ 2 = 0 ∧
    IsDisturbedStateTrajectory A_K B x_d nu_d w_d N ∧
    Matrix.IsColPersistentlyExciting nu_d (L + 2 + 1) (N + 1 - (L + 2 + 1)) ∧
    0 < cPe ∧ 0 < Gamma ∧
    ∀ (lamAlpha lamSigma wBar cPeBar wMax : ℝ),
      1 ≤ lamAlpha → 1 ≤ lamSigma → 0 < wBar → 0 < cPeBar → 0 < wMax →
      wMax ≤ min (1 / 10) (min wBar (min (cPeBar / cPe)
        (1 / (1 + 100 * (cPe + 1) * (Gamma + 1) + lamAlpha)))) →
      ∃ (x₀ : Fin 2 → ℝ) (w : ℕ → Fin 2 → ℝ),
        (∀ t : ℕ, inDisturbanceBox wMax (w t)) ∧
        (feasibleSetSF nu_d x_d K N L (by decide) rhoA (canonicalDisturbanceBound A_K wMax)
          cPe Gamma xMax uMax kBar x₀).Nonempty ∧
        (∃ z₀, IsOptimalSF Q R lamAlpha lamSigma wMax nu_d x_d K N L (by decide) rhoA
          (canonicalDisturbanceBound A_K wMax) cPe Gamma xMax uMax kBar x₀ z₀) ∧
        optimalValueSF Q R lamAlpha lamSigma wMax nu_d x_d K N L (by decide) rhoA
          (canonicalDisturbanceBound A_K wMax) cPe Gamma xMax uMax kBar x₀ ≤ 3 ∧
        (∀ z₀ : DecisionSF (Fin 2) (Fin 1) L (N + 1 - L),
          IsOptimalSF Q R lamAlpha lamSigma wMax nu_d x_d K N L (by decide) rhoA
            (canonicalDisturbanceBound A_K wMax) cPe Gamma xMax uMax kBar x₀ z₀ →
          let x₁ := A *ᵥ x₀ + B *ᵥ (K *ᵥ x₀ + z₀.2.2.1 ⟨0, by decide⟩) + w 0
          feasibleSetSF nu_d x_d K N L (by decide) rhoA (canonicalDisturbanceBound A_K wMax)
            cPe Gamma xMax uMax kBar x₁ = ∅) := by
  intro A B K A_K Q R L N xMax uMax kBar nu_d w_d xHat_d x_d rhoA cPe Gamma
  have hAK : A_K = A := by ext i j; simp [A_K, preStabMatrix_def, K]
  have hnu_eq : nu_d = nuD3 := by ext k i; rw [Fin.eq_zero i]; rfl
  have hx_eq : x_d = xHat_d := by ext k i; simp [x_d, w_d, cumulatedDisturbance_def]
  have hs1 : ∀ k, xHat_d (k + 1) 1 = nuD3 k 0 := fun k ↦ by
    dsimp only [xHat_d]; rw [Matrix.controlTrajectory_succ, hAK, hnu_eq]
    simp [Matrix.mulVec, dotProduct, A, B, shiftMatrixFinTwo_apply, singleInputFinTwo_apply]
  have hs0 : ∀ k, xHat_d (k + 1) 0 = xHat_d k 1 := fun k ↦ by
    dsimp only [xHat_d]; rw [Matrix.controlTrajectory_succ, hAK]
    simp [Matrix.mulVec, dotProduct, A, B, shiftMatrixFinTwo_apply, singleInputFinTwo_apply]
  have hs2 : ∀ k, xHat_d (k + 2) 0 = nuD3 k 0 := fun k ↦ by rw [hs0 (k + 1), hs1 k]
  have hctrl := isControllable_shiftMatrixFinTwo
  have htraj : IsDisturbedStateTrajectory A_K B x_d nu_d w_d N :=
    fun k _ ↦ by rw [hx_eq]; simp [xHat_d, controlTrajectory_succ, w_d]
  have hPE : IsColPersistentlyExciting nu_d (L + 2 + 1) (N + 1 - (L + 2 + 1)) := hnu_eq ▸ nuD3_pe
  have hcPe_pos : 0 < cPe := cPeConstant_pos_of_pe ((isControllable_add_mul_iff K).mpr hctrl)
    (by decide) (by decide) (by decide) (fun k _ ↦ controlTrajectory_succ A_K B 0 nu_d k)
    (hPE.mono_totalLength (by decide) (by decide) (by decide))
  have hGamma_pos : 0 < Gamma :=
    (Classical.choose_spec (exists_hasDeadbeatGain_of_isControllable K hctrl)).1
  refine ⟨hctrl, by rw [hAK, pow_two]; exact shiftMatrixFinTwo_sq, htraj, hPE, hcPe_pos,
    hGamma_pos, fun lamAlpha lamSigma _ _ wMax hla hls _ _ hw_pos hw_le ↦ ?_⟩
  have hr := erratum3_rho_dBar wMax; rw [show shiftMatrixFinTwo = A_K from hAK.symm] at hr
  obtain ⟨hrho0, hrho1, hrho2, hd0, hd1, hd2⟩ := hr
  have hw_tenth : wMax ≤ 1 / 10 := le_trans hw_le (min_le_left _ _)
  have h1_big := (le_div_iff₀ (by positivity : 0 < 1 + 100 * (cPe + 1) * (Gamma + 1) +
    lamAlpha)).mp (le_trans hw_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (min_le_right _ _))))
  have hcg_bd : 100 * (cPe + 1) * (Gamma + 1) * wMax ≤ 1 := by
    nlinarith only [h1_big, add_nonneg hw_pos.le (mul_nonneg (by linarith only [hla]) hw_pos.le)]
  let dBar := canonicalDisturbanceBound A_K wMax; let x₀ : Fin 2 → ℝ := ![0, 1 - 2 * wMax]
  let w : ℕ → Fin 2 → ℝ := fun t i ↦ if t = 0 ∧ i = 0 then wMax else 0
  have hw_box : ∀ t, inDisturbanceBox wMax (w t) := fun t ↦ (inDisturbanceBox_iff).mpr
    ((pi_norm_le_iff_of_nonneg hw_pos.le).mpr fun i ↦ by
      dsimp [w]; split_ifs <;> simp [abs_of_pos hw_pos, hw_pos.le])
  let a0 : ℝ := (1 - 2 * wMax) / 100
  let alpha₀ : Fin (N + 1 - L) → ℝ := Pi.single ⟨9, by decide⟩ a0
  let xBar₀ : Fin (L + 1) → Fin 2 → ℝ := fun k ↦
    if k.1 = 0 then ![0, 1 - 2 * wMax] else if k.1 = 1 then ![1 - 2 * wMax, 0] else 0
  let z₀ : DecisionSF (Fin 2) (Fin 1) L (N + 1 - L) := (alpha₀, 0, 0, xBar₀)
  have ha0_pos : 0 < a0 := by dsimp [a0]; linarith only [hw_tenth]
  have ha0_le : a0 ≤ 1 / 100 := by dsimp [a0]; linarith only [hw_pos]
  have hsum_a0 : (∑ j : Fin (N + 1 - L), |alpha₀ j|) = a0 := by
    dsimp [N, L, alpha₀]; rw [Finset.sum_eq_single ⟨9, by decide⟩
      (fun b _ hb ↦ by rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (show (b : ℕ) ≠ 9 from
        fun h ↦ hb (Fin.ext h)))]; simp) (by simp)]
    simp [abs_of_pos ha0_pos]
  have hca0 : cAlpha rhoA dBar N L 0 = 4 * wMax := by
    rw [cAlpha_def]; dsimp [rhoA, dBar]; rw [hrho0, one_mul, hd2 (N - L) (by omega)]; ring
  have hfeas₀ : IsFeasibleSF nu_d x_d K N L (by decide) rhoA dBar cPe Gamma xMax uMax kBar
      x₀ z₀ := by
    have hx_tail : ∀ m, 11 ≤ m → xHat_d m = 0 := fun m hm ↦ by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm; ext i; fin_cases i
      · dsimp; rw [show r + 11 = (r + 9) + 2 by omega, hs2]
        simp [nuD3, show r + 9 ≠ 6 by omega, show r + 9 ≠ 8 by omega]
      · dsimp; rw [show r + 11 = (r + 10) + 1 by omega, hs1]
        simp [nuD3, show r + 10 ≠ 6 by omega, show r + 10 ≠ 8 by omega]
    refine ⟨fun k r ↦ ?_, fun k i ↦ ?_, rfl, ?_, fun k ↦ ?_, fun _ ↦ by simp [bU_def, bAlpha_def,
        bSigma_def, bC_def, inputTighteningTuple_kBar_zero, z₀, K, uMax, kBar]⟩
    · rw [Fin.eq_zero r]; dsimp [z₀, alpha₀, N, L]; rw [colBlockHankel_mulVec_apply,
        Finset.sum_eq_single ⟨9, by decide⟩ (fun j _ hj ↦ by
          rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (show (j : ℕ) ≠ 9 from
            fun h ↦ hj (Fin.ext h))), mul_zero]) (by simp)]
      simp [hnu_eq, nuD3, show k.1 + 9 ≠ 6 by omega, show k.1 + 9 ≠ 8 by omega]
    · rw [hx_eq]; dsimp [z₀, alpha₀, N, L, xBar₀] at *; rw [colBlockHankel_mulVec_apply,
        Finset.sum_eq_single ⟨9, by decide⟩ (fun j _ hj ↦ by
          rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (show (j : ℕ) ≠ 9 from
            fun h ↦ hj (Fin.ext h))), mul_zero]) (by simp)]
      fin_cases k <;> fin_cases i <;> simp [L, hs1 8, hs2 7, hs1 9, hs2 8, hx_tail 11 (by decide),
        hx_tail 12 (by decide), hx_tail 13 (by decide), nuD3, a0] <;> ring
    · ext i; fin_cases i <;> simp [z₀, xBar₀, L]
    · have ht0 := stateTighteningTuple_of_lt (dim := Fintype.card (Fin 2)) (N := N) (L := L)
        (by decide) rhoA dBar cPe Gamma xMax (k := 0) (by decide)
      have ht1 := stateTighteningTuple_of_lt (dim := Fintype.card (Fin 2)) (N := N) (L := L)
        (by decide) rhoA dBar cPe Gamma xMax (k := 1) (by decide)
      have hca1 : cAlpha rhoA dBar N L 1 = 4 * wMax := by
        rw [cAlpha_def]; dsimp [rhoA, dBar]
        rw [hrho1, hd2 (N - L) (by omega), hd2 (N - L + 1) (by omega)]; ring
      have h12w_pos : 0 < 1 - 2 * wMax := by linarith only [hw_tenth]
      have h4wa : 4 * wMax * a0 ≤ wMax / 25 := by nlinarith only [hw_pos, ha0_le]
      have hsum_u0 : (∑ j : Fin L, ∑ r : Fin 1, |z₀.2.2.1 j r|) = 0 := by simp [z₀]
      have hnorm01 : ∀ v : Fin 2 → ℝ, v = ![0, 1 - 2 * wMax] ∨ v = ![1 - 2 * wMax, 0] →
          ‖v‖ ≤ 1 - 2 * wMax := fun v hv ↦ (pi_norm_le_iff_of_nonneg h12w_pos.le).mpr fun i ↦ by
        rcases hv with rfl | rfl <;> fin_cases i <;> simp <;>
          linarith only [h12w_pos, abs_of_pos h12w_pos]
      have hz2 : z₀.2.2.2 (⟨2, by decide⟩ : Fin L).castSucc = 0 := rfl
      have hz3 : z₀.2.2.2 (⟨3, by decide⟩ : Fin L).castSucc = 0 := rfl
      fin_cases k
      · have hxb0 : ‖z₀.2.2.2 0‖ ≤ 1 - 2 * wMax := hnorm01 _ (Or.inl rfl)
        simp only [aU_def, aAlpha_def, aSigma_def, aC_def, ht0, hca0,
          show z₀.2.1 = 0 from rfl, norm_zero, mul_zero, add_zero, zero_mul, xMax]
        rw [show (∑ j : Fin (N + 1 - L), |z₀.1 j|) = a0 from hsum_a0]
        dsimp [dBar]; rw [hd0]; linarith only [hxb0, h4wa, hw_pos]
      · have hxb1 : ‖z₀.2.2.2 1‖ ≤ 1 - 2 * wMax := hnorm01 _ (Or.inr rfl)
        simp only [aU_def, aAlpha_def, aSigma_def, aC_def, ht1, hca1,
          show z₀.2.1 = 0 from rfl, norm_zero, mul_zero, add_zero, zero_mul, xMax]
        rw [show (∑ j : Fin (N + 1 - L), |z₀.1 j|) = a0 from hsum_a0]
        dsimp [dBar]; rw [hd1]; linarith only [hxb1, h4wa, hw_pos]
      · rw [hz2, hsum_u0, hsum_a0, show z₀.2.1 = 0 from rfl, norm_zero, zero_add]
        have hstep := erratum3_tight_step (Fintype.card (Fin 2)) N L (by decide) rfl rfl rfl
          rhoA dBar cPe Gamma wMax a0 xMax rfl hcPe_pos hGamma_pos hw_pos hw_tenth hcg_bd ha0_le
          hrho0 hrho1 hrho2 hd0 hd1 hd2 0 (by decide)
        simpa [xMax] using hstep
      · rw [hz3, hsum_u0, hsum_a0, show z₀.2.1 = 0 from rfl, norm_zero, zero_add]
        have hstep := erratum3_tight_step (Fintype.card (Fin 2)) N L (by decide) rfl rfl rfl
          rhoA dBar cPe Gamma wMax a0 xMax rfl hcPe_pos hGamma_pos hw_pos hw_tenth hcg_bd ha0_le
          hrho0 hrho1 hrho2 hd0 hd1 hd2 1 (by decide)
        simpa [xMax] using hstep
  have hopt_ex := exists_optimal_sf PosDef.one PosDef.one (by linarith only [hla])
    (by linarith only [hls]) hw_pos nu_d x_d K N L (by decide) rhoA dBar cPe Gamma xMax uMax
    kBar x₀ ⟨z₀, hfeas₀⟩
  have hval_le : optimalValueSF Q R lamAlpha lamSigma wMax nu_d x_d K N L (by decide) rhoA dBar
      cPe Gamma xMax uMax kBar x₀ ≤ 3 := by
    have hBdd : BddBelow (objectiveSF Q R lamAlpha lamSigma wMax ''
        feasibleSetSF nu_d x_d K N L (by decide) rhoA dBar cPe Gamma xMax uMax kBar x₀) :=
      ⟨0, fun _ ⟨z, _, hz⟩ ↦ hz ▸ objectiveSF_nonneg PosDef.one PosDef.one
        (by linarith only [hla]) (by linarith only [hls]) hw_pos z⟩
    have ha_sq : ∑ j : Fin (N + 1 - L), (alpha₀ j) ^ 2 = a0 ^ 2 := by
      dsimp [N, L, alpha₀]; rw [Finset.sum_eq_single ⟨9, by decide⟩
        (fun b _ hb ↦ by rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (show (b : ℕ) ≠ 9 from
          fun h ↦ hb (Fin.ext h)))]; simp) (by simp)]; simp
    have hstage_sum : ∑ k : Fin L, stageCostSF Q R (z₀.2.2.1 k) (z₀.2.2.2 k.castSucc) =
        2 * (1 - 2 * wMax) ^ 2 := by
      dsimp [L, z₀, stageCostSF_def, Q, R, xBar₀]; rw [Fin.sum_univ_four]
      simp [dotProduct, Fin.sum_univ_two]; ring
    have hpos_cg : (0 : ℝ) ≤ 1 + 100 * (cPe + 1) * (Gamma + 1) := by positivity
    have hla_w : lamAlpha * wMax ≤ 1 := by
      nlinarith only [h1_big, mul_nonneg hw_pos.le hpos_cg]
    have hobj_le : objectiveSF Q R lamAlpha lamSigma wMax z₀ ≤ 3 := by
      have hsig0 : ∑ k : Fin (L + 1), ∑ i : Fin 2, (z₀.2.1 k i) ^ 2 = 0 := by simp [z₀]
      rw [objectiveSF_def, hstage_sum, ha_sq, hsig0, mul_zero]
      nlinarith only [show (1 - 2 * wMax) ^ 2 ≤ 1 by nlinarith only [hw_pos, hw_tenth],
        show lamAlpha * wMax * a0 ^ 2 ≤ 1 by
          nlinarith only [hla_w, show a0 ^ 2 ≤ 1 by nlinarith only [ha0_pos, ha0_le], hw_pos, hla]]
    exact le_trans (csInf_le hBdd ⟨z₀, hfeas₀, rfl⟩) hobj_le
  refine ⟨x₀, w, hw_box, ⟨z₀, hfeas₀⟩, hopt_ex, hval_le, fun zOpt _ ↦ ?_⟩
  dsimp; rw [Set.eq_empty_iff_forall_notMem]; intro z₁ hz₁
  let x₁ := A *ᵥ x₀ + B *ᵥ (K *ᵥ x₀ + zOpt.2.2.1 ⟨0, by decide⟩) + w 0
  have hx1_0 : x₁ 0 = 1 - wMax := by
    simp [x₁, A, B, K, x₀, w, Matrix.mulVec, dotProduct, shiftMatrixFinTwo_apply,
      singleInputFinTwo_apply]; ring
  have hsc0 := hz₁.2.2.2.2.1 0
  have ht0 := stateTighteningTuple_of_lt (dim := Fintype.card (Fin 2)) (N := N) (L := L)
    (by decide) rhoA dBar cPe Gamma xMax (k := 0) (by decide)
  have hz1_0 : z₁.2.2.2 0 = x₁ := hz₁.2.2.1
  dsimp [dBar, rhoA, xMax] at ht0 hca0 hd0 hsc0
  rw [hz1_0] at hsc0
  simp only [aU_def, aAlpha_def, aSigma_def, aC_def, ht0, cSigma_def, hrho0, hd0,
    hca0, zero_mul, add_zero] at hsc0
  have hx1_norm : 1 - wMax ≤ ‖x₁‖ := by
    have h0 := norm_le_pi_norm x₁ 0
    rwa [Real.norm_eq_abs, hx1_0, abs_of_pos (by linarith only [hw_tenth])] at h0
  have ha8_le : z₁.1 ⟨8, by decide⟩ ≤ 1 / 4 := by
    have h1 : 4 * wMax * ∑ j : Fin (N + 1 - L), |z₁.1 j| ≤ wMax := by
      linarith only [hsc0, hx1_norm, norm_nonneg z₁.2.1]
    have hle : |z₁.1 ⟨8, by decide⟩| ≤ ∑ j : Fin (N + 1 - L), |z₁.1 j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (z₁.1 j)) (Finset.mem_univ _)
    nlinarith only [h1, hle, le_abs_self (z₁.1 ⟨8, by decide⟩), hw_pos]
  have hsig0_ge : -(wMax / 2) ≤ z₁.2.1 0 0 := by
    have h4w : 0 ≤ 4 * wMax := by linarith only [hw_pos]
    have hs_nn : 0 ≤ ∑ j : Fin (N + 1 - L), |z₁.1 j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h1 : 2 * ‖z₁.2.1‖ ≤ wMax := by linarith only [hsc0, hx1_norm, mul_nonneg h4w hs_nn]
    have h2 : |z₁.2.1 0 0| ≤ ‖z₁.2.1‖ := le_trans
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (z₁.2.1 0) 0)
      (norm_le_pi_norm z₁.2.1 0)
    linarith only [h1, h2, neg_abs_le (z₁.2.1 0 0)]
  have hH0 := hz₁.2.1 0 0; rw [hz1_0] at hH0
  have hx_d0 : ∀ j : Fin 10, x_d j.1 0 = if j.1 = 8 then 1 else 0 := fun j ↦ by
    rw [hx_eq]; rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ 2 ≤ j.1) with h | h | h
    · simp [h, show xHat_d 0 0 = 0 from rfl]
    · simp [h, hs0 0, show xHat_d 0 1 = 0 from rfl]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h
      have hmj : m + 2 = j.1 := hm.symm
      rw [← hmj, hs2 m]
      by_cases h6 : m = 6
      · simp [nuD3, h6]
      · by_cases h8 : m = 8
        · exfalso; omega
        · simp [nuD3, h6, h8, show m + 2 ≠ 8 by omega]
  have hH_eq : (colBlockHankel x_d (L + 1) (N + 1 - L) *ᵥ z₁.1) (0, 0) =
      z₁.1 ⟨8, by decide⟩ := by
    rw [colBlockHankel_mulVec_apply]; dsimp [N, L]
    rw [Finset.sum_eq_single ⟨8, by decide⟩ (fun j _ hj ↦ by
      simp [hx_d0 j, show j.1 ≠ 8 from fun h ↦ hj (Fin.ext h)]) (by simp)]
    simp [hx_d0 ⟨8, by decide⟩]
  change (colBlockHankel x_d (L + 1) (N + 1 - L) *ᵥ z₁.1) (0, 0) =
    x₁ 0 + z₁.2.1 0 0 at hH0
  rw [hH_eq, hx1_0] at hH0; linarith only [hH0, ha8_le, hsig0_ge, hw_tenth, hw_pos]

/-! ### 4. S-lemma LMI energy and norm conversion bounds -/

/-- **Erratum 4(a) counterexample**: for `n = 1`, `p = 3`, `N = 3`,
`w̃_max = 1`, and `w̃ ≡ [1, 1, 1]ᵀ`, total squared energy is `6 > 3 = n w̃_max² N`. -/
theorem erratum_estimation_eta_energy_bound_false :
    let dim := 1; let N := 3; let wTildeMax : ℝ := 1
    let wTilde : ℕ → Fin 3 → ℝ := fun _ _ ↦ 1
    (∀ k : ℕ, inDisturbanceBox wTildeMax (wTilde k)) ∧
    ∑ k : Fin (N - dim), ∑ s : Fin 3, (wTilde (dim + k.1) s) ^ 2 >
      (dim : ℝ) * wTildeMax ^ 2 * (N : ℝ) := by
  intro dim N wTildeMax wTilde
  exact ⟨fun _ ↦ inDisturbanceBox_ones, by dsimp [dim, N, wTildeMax, wTilde]; simp⟩

/-- **Erratum 4(b) counterexample**: for `n = m = p = 1`
(`c = |ExtIdx 1 (Fin 1) (Fin 1)| = 2`) and `M = [[1, 1], [0, 0]]`, we have
`√n ‖M‖₂ ≤ √2 < 2 = ‖M‖_∞ ≤ √c ‖M‖₂`. -/
theorem erratum_estimation_eta_l2_linfty_false :
    let dim := 1
    let M : Matrix (ExtIdx dim (Fin 1) (Fin 1)) (ExtIdx dim (Fin 1) (Fin 1)) ℝ :=
      Matrix.of fun r _ ↦ match r with | Sum.inl _ => 1 | Sum.inr _ => 0
    Real.sqrt (dim : ℝ) * ‖M‖ < Matrix.maxRowL1Norm M ∧
    Matrix.maxRowL1Norm M ≤ Real.sqrt (Fintype.card (ExtIdx dim (Fin 1) (Fin 1))) * ‖M‖ := by
  intro dim M
  have hrow : maxRowL1Norm M = 2 := le_antisymm ((maxRowL1Norm_le_iff M).mpr ⟨by norm_num,
    fun r ↦ by rcases r with ⟨i, j⟩ | ⟨i, j⟩ <;> simp [rowL1Norm_def, M]⟩)
    (le_trans (by simp [rowL1Norm_def, M]) (rowL1Norm_le_maxRowL1Norm M (Sum.inl (0, 0))))
  have hcol : maxColL1Norm M ≤ 1 := (maxColL1Norm_le_iff M).mpr ⟨by norm_num,
    fun c ↦ by simp [colL1Norm_def, M, Fintype.sum_sum_type]⟩
  have hop_le : ‖M‖ ≤ Real.sqrt 2 := le_trans (l2_opNorm_le_sqrt_maxRowL1_mul_maxColL1 M)
    (Real.sqrt_le_sqrt (by rw [hrow]; linarith only [hcol]))
  refine ⟨?_, maxRowL1Norm_le_sqrt_card_mul_opNorm M⟩
  rw [show Real.sqrt (dim : ℝ) = 1 by simp [dim], one_mul, hrow]
  exact lt_of_le_of_lt hop_le (by rw [Real.sqrt_lt' (by norm_num)]; norm_num)

/-- **Erratum 4(c) sharp repair**:
1. Total squared disturbance energy over `N - dim` steps in `ℝ^p` is `≤ |p| w̃_max² (N - n)`.
2. For `M : Matrix r c ℝ`, `‖Mᵀ v‖₂² ≤ σ̄² ‖v‖₂²` for all `v` implies `‖M‖_∞ ≤ √|c| σ̄`. -/
theorem sLemma_eta_sharp_repair {p r c : Type*} [Fintype p] [Fintype r] [Fintype c] :
    (∀ (dim N : ℕ) (wTildeMax : ℝ), 0 ≤ wTildeMax → ∀ (wTilde : ℕ → p → ℝ),
      (∀ k : Fin (N - dim), inDisturbanceBox wTildeMax (wTilde (dim + k.1))) →
      ∑ k : Fin (N - dim), ∑ s : p, (wTilde (dim + k.1) s) ^ 2 ≤
        (Fintype.card p : ℝ) * wTildeMax ^ 2 * ((N - dim : ℕ) : ℝ)) ∧
    (∀ (M : Matrix r c ℝ) (sigmaBar : ℝ), 0 ≤ sigmaBar →
      (∀ v : r → ℝ, (∑ j : c, (Mᵀ *ᵥ v) j ^ 2) ≤ sigmaBar ^ 2 * (∑ i : r, v i ^ 2)) →
      Matrix.maxRowL1Norm M ≤ Real.sqrt (Fintype.card c) * sigmaBar) := by
  refine ⟨fun dim N wTildeMax _ wTilde hw_box ↦ ?_, fun M sigmaBar hsigma hM ↦ ?_⟩
  · calc ∑ k : Fin (N - dim), ∑ s : p, (wTilde (dim + k.1) s) ^ 2
        ≤ ∑ k : Fin (N - dim), (Fintype.card p : ℝ) * ‖wTilde (dim + k.1)‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ euclidNormSq_le_card_mul_linftySq (wTilde (dim + k.1))
      _ ≤ ∑ _k : Fin (N - dim), (Fintype.card p : ℝ) * wTildeMax ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (norm_nonneg _) ((inDisturbanceBox_iff).mp (hw_box k)) 2) (Nat.cast_nonneg _)
      _ = (Fintype.card p : ℝ) * wTildeMax ^ 2 * ((N - dim : ℕ) : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · classical
    have hop : ‖M‖ ≤ sigmaBar := by
      rw [show ‖M‖ = ‖Mᵀ‖ by simp, l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ hsigma fun v ↦ ?_
      have hv_l2 : ‖v‖ ^ 2 = ∑ i : r, v.ofLp i ^ 2 := by
        rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp [Real.norm_eq_abs]
      have hlhs_sq : ‖((toEuclideanLin (𝕜 := ℝ) (m := c) (n := r)).trans
          LinearMap.toContinuousLinearMap) Mᵀ v‖ = Real.sqrt (∑ j : c, (Mᵀ *ᵥ v.ofLp) j ^ 2) := by
        change ‖Mᵀ.toEuclideanLin v‖ = _; rw [PiLp.norm_eq_of_L2]
        exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by
          simp [toEuclideanLin, Real.norm_eq_abs])
      rw [hlhs_sq, Real.sqrt_le_iff]
      exact ⟨mul_nonneg hsigma (norm_nonneg _), by rw [mul_pow, hv_l2]; exact hM v.ofLp⟩
    exact le_trans (maxRowL1Norm_le_sqrt_card_mul_opNorm M)
      (mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg _))


/-! ### 5. Terminal prediction-error index `L - 1` vs. `L` -/

private noncomputable def matA5 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
  if i = 0 ∧ j = 0 then 99 / 100 else if i = 0 ∧ j = 1 then 1 / 50
  else if i = 1 ∧ j = 1 then 99 / 100 else 0

private lemma matA5_pow (k : ℕ) :
    matA5 ^ k = Matrix.of fun i j ↦ if i = j then (99 / 100 : ℝ) ^ k
      else if i = 0 ∧ j = 1 then (k : ℝ) * (99 / 100 : ℝ) ^ (k - 1) * (1 / 50) else 0 := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    ext i j; rw [pow_succ, ih, Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, matA5]
    · ring
    · cases k
      · simp
      · simp [pow_succ]; ring
    · ring

private lemma maxRowL1Norm_matA5_pow (k : ℕ) : maxRowL1Norm (matA5 ^ k) =
    (99 / 100 : ℝ) ^ k + (k : ℝ) * (99 / 100 : ℝ) ^ (k - 1) * (1 / 50) := by
  have hk := Nat.cast_nonneg (α := ℝ) k; have h99 : |(99 / 100 : ℝ)| = 99 / 100 := by norm_num
  refine le_antisymm ((maxRowL1Norm_le_iff _).mpr ⟨by positivity, fun i ↦ by
    fin_cases i
    · simp [rowL1Norm_def, Fin.sum_univ_two, matA5_pow, abs_mul, abs_pow, abs_of_nonneg hk, h99]
    · simpa [rowL1Norm_def, Fin.sum_univ_two, matA5_pow, abs_pow, h99] using
        mul_nonneg (Nat.cast_nonneg k) (by norm_num : (0 : ℝ) ≤ (99 / 100) ^ (k - 1))⟩) (by
    simpa [rowL1Norm_def, Fin.sum_univ_two, matA5_pow, abs_mul, abs_pow, abs_of_nonneg hk, h99]
      using rowL1Norm_le_maxRowL1Norm (matA5 ^ k) 0)

private lemma matA5_ctrl : IsControllable matA5 singleInputFinTwo := by
  rw [isControllable_iff_forall_exists_control_zero]
  refine fun x ↦ ⟨2, fun k _ ↦ if k = 0 then 50 * x 0 else if k = 1 then x 1 - 99 / 2 * x 0
    else 0, ?_⟩
  ext i; fin_cases i <;> simp [controlTrajectory_succ, controlTrajectory_zero, Matrix.mulVec,
    dotProduct, Matrix.mul_apply, matA5, singleInputFinTwo_apply]; ring

private lemma rhoA5_tendsto : Filter.Tendsto (canonicalPowerBound matA5) Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (199 / 200 : ℝ))
      (by norm_num) (by norm_num)).const_mul 5) (fun _ ↦ maxRowL1Norm_nonneg _) (fun k ↦ ?_)
  rw [canonicalPowerBound_def, maxRowL1Norm_matA5_pow]
  have hp := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 198) k
  rw [show (1 : ℝ) + 1 / 198 = 199 / 198 by norm_num] at hp
  have hk99 : (k : ℝ) * (99 / 100 : ℝ) ^ k ≤ 198 * (199 / 200 : ℝ) ^ k := calc
    (k : ℝ) * (99 / 100 : ℝ) ^ k ≤ (198 * (199 / 198 : ℝ) ^ k) * (99 / 100 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (by linarith only [hp]) (by positivity)
    _ = 198 * (199 / 200 : ℝ) ^ k := by rw [mul_assoc, ← mul_pow]; norm_num
  rcases k with _ | k
  · norm_num
  · have h1 : (99 / 100 : ℝ) ^ (k + 1) ≤ (199 / 200 : ℝ) ^ (k + 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    rw [Nat.add_sub_cancel, show ((k + 1 : ℕ) : ℝ) * (99 / 100 : ℝ) ^ k * (1 / 50) =
      (2 / 99) * (((k + 1 : ℕ) : ℝ) * (99 / 100 : ℝ) ^ (k + 1)) by rw [pow_succ']; ring]
    linarith only [h1, hk99]

private noncomputable def nuD5 : ℕ → Fin 1 → ℝ := fun k _ ↦
  if k = 4 then 50 else if k = 5 then -(97 / 2) else if k = 13 then 1 else 0

private noncomputable def xHatD5 : ℕ → Fin 2 → ℝ :=
  controlTrajectory matA5 singleInputFinTwo 0 nuD5

private lemma nuD5_pe : IsColPersistentlyExciting nuD5 9 13 := by
  rw [isColPersistentlyExciting_iff_mulVec_surjective]; intro y
  let f : ℕ → ℝ := fun r ↦ if h : r < 9 then y (⟨r, h⟩, 0) else 0
  let g5 := f 8; let g4 := (f 0 + 97 / 2 * g5) / 50; let g12 := f 1 + 97 / 2 * g4
  refine ⟨fun j ↦ if j.1 = 4 then g4 else if j.1 = 5 then g5 else if j.1 = 12 then g12
    else if 6 ≤ j.1 ∧ j.1 ≤ 11 then f (13 - j.1) else 0, ?_⟩; ext ⟨r, s⟩; rw [Fin.eq_zero s]
  fin_cases r <;> simp [colBlockHankel_mulVec_apply, Fin.sum_univ_succ, nuD5, f, g5, g4, g12]; ring

private lemma xHatD5_vals : (∀ k ≤ 4, xHatD5 k = 0) ∧ xHatD5 5 = ![0, 50] ∧
    xHatD5 6 = ![1, 1] ∧ (∀ m ≤ 7, xHatD5 (6 + m) = matA5 ^ m *ᵥ ![1, 1]) := by
  have hs := controlTrajectory_succ matA5 singleInputFinTwo 0 nuD5
  have hnu0 : ∀ k, k ≠ 4 → k ≠ 5 → k ≠ 13 → nuD5 k = 0 := fun k h4 h5 h13 ↦ by
    ext; simp [nuD5, h4, h5, h13]
  have h04 : ∀ k ≤ 4, xHatD5 k = 0 := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show xHatD5 (k + 1) = matA5 *ᵥ xHatD5 k + singleInputFinTwo *ᵥ nuD5 k from
        controlTrajectory_succ _ _ _ _ k, ih (by omega), hnu0 k (by omega) (by omega) (by omega)]
      simp
  have h5 : xHatD5 5 = ![0, 50] := by
    rw [show xHatD5 5 = matA5 *ᵥ xHatD5 4 + singleInputFinTwo *ᵥ nuD5 4 from
      controlTrajectory_succ _ _ _ _ 4, h04 4 le_rfl]
    ext i; fin_cases i <;>
      · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
          matA5, singleInputFinTwo_apply, nuD5]
        norm_num
  have h6 : xHatD5 6 = ![1, 1] := by
    rw [show xHatD5 6 = matA5 *ᵥ xHatD5 5 + singleInputFinTwo *ᵥ nuD5 5 from
      controlTrajectory_succ _ _ _ _ 5, h5]
    ext i; fin_cases i <;>
      · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
          matA5, singleInputFinTwo_apply, nuD5]
        norm_num
  refine ⟨h04, h5, h6, fun m hm ↦ ?_⟩
  induction m with
  | zero => simpa using h6
  | succ m ih =>
    dsimp [xHatD5] at ih ⊢
    rw [show 6 + (m + 1) = (6 + m) + 1 by omega, hs, ih (by omega), pow_succ', mulVec_mulVec,
      hnu0 (6 + m) (by omega) (by omega) (by omega), mulVec_zero, add_zero]

private lemma erratum5_cPe_le : cPeConstant nuD5 xHatD5 6 21 ≤ 300 := by
  obtain ⟨_, _, hx6, hxm⟩ := xHatD5_vals
  have hx7 : xHatD5 7 = ![101 / 100, 99 / 100] := by
    rw [show (7 : ℕ) = 6 + 1 by rfl, hxm 1 (by decide)]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, matA5, Fin.sum_univ_two]; norm_num
  let H := hankelInputUndistState nuD5 xHatD5 6 21
  rw [cPeConstant_def, maxColL1Norm_le_iff]; refine ⟨by norm_num, fun q ↦ ?_⟩
  let j₆ : Fin 16 := ⟨6, by decide⟩; let j₇ : Fin 16 := ⟨7, by decide⟩
  have h67 : j₆ ≠ j₇ := by decide
  have hnu67 : ∀ (r' : Fin 6) (j : Fin 16), j.1 = 6 ∨ j.1 = 7 → nuD5 (r'.1 + j.1) 0 = 0 :=
    fun r' j hj ↦ by have := r'.isLt; simp only [nuD5]; split_ifs <;> first | rfl | omega
  have hstep : ∀ q (j₀ : Fin 16), j₀ ≠ j₆ → j₀ ≠ j₇ → ∀ c₀ c₆ c₇ : ℝ,
      (∀ r' : Fin 6, c₀ * nuD5 (r'.1 + j₀.1) 0 =
        (Pi.single q (1 : ℝ) : ((Fin 6 × Fin 1) ⊕ Fin 2) → ℝ) (Sum.inl (r', 0))) →
      (∀ i' : Fin 2, c₀ * xHatD5 j₀.1 i' + c₆ * xHatD5 6 i' + c₇ * xHatD5 7 i' =
        (Pi.single q (1 : ℝ) : ((Fin 6 × Fin 1) ⊕ Fin 2) → ℝ) (Sum.inr i')) →
      (16 : ℝ) * (c₀ ^ 2 + c₆ ^ 2 + c₇ ^ 2) ≤ 300 ^ 2 → colL1Norm H.pinv q ≤ 300 := by
    intro q j₀ h06 h07 c₀ c₆ c₇ hl hr hsq
    let x : Fin 16 → ℝ := fun j ↦
      (if j = j₀ then c₀ else 0) + (if j = j₆ then c₆ else 0) + (if j = j₇ then c₇ else 0)
    have hsp : ∀ v : Fin 16 → ℝ, ∑ j, v j * x j = c₀ * v j₀ + c₆ * v j₆ + c₇ * v j₇ :=
      fun v ↦ by simp [x, mul_add, Finset.sum_add_distrib, mul_comm]
    have hx2 : ∑ j : Fin 16, x j ^ 2 = c₀ ^ 2 + c₆ ^ 2 + c₇ ^ 2 := by
      have hsqj : ∀ j : Fin 16, x j ^ 2 = (if j = j₀ then c₀ ^ 2 else 0) +
          (if j = j₆ then c₆ ^ 2 else 0) + (if j = j₇ then c₇ ^ 2 else 0) := fun j ↦ by
        rcases eq_or_ne j j₀ with rfl | h1 <;> [simp [x, h06, h07];
          rcases eq_or_ne j j₆ with rfl | h2 <;> [simp [x, h1, h67];
            rcases eq_or_ne j j₇ with rfl | h3 <;> [simp [x, h1, h2]; simp [x, h1, h2, h3]]]]
      simp [hsqj, Finset.sum_add_distrib]
    refine colL1Norm_pinv_le_of_mulVec H q (x := x) (by
      ext (⟨r', s'⟩ | i')
      · rw [Fin.eq_zero s', Matrix.mulVec, dotProduct, hsp]; simp only [H,
          hankelInputUndistState_def, fromRows_apply_inl, colBlockHankel_apply,
          hnu67 r' j₆ (Or.inl rfl), hnu67 r' j₇ (Or.inr rfl)]; simpa using hl r'
      · rw [Matrix.mulVec, dotProduct, hsp]; simpa [H, hankelInputUndistState_def,
          fromRows_apply_inr, colBlockHankel_apply] using hr i') (by norm_num) (hx2 ▸ hsq)
  rcases q with ⟨r, s⟩ | i
  · rw [Fin.eq_zero s]; let k : ℕ := 13 - r.1; let j₀ : Fin 16 := ⟨k, by omega⟩
    let a := xHatD5 k 0; let b := xHatD5 k 1
    let c6 := 99 / 2 * a - 101 / 2 * b; let c7 := -50 * (a - b)
    refine hstep (Sum.inl (r, 0)) j₀ (Fin.ne_of_val_ne (by dsimp [j₀, j₆, k]; omega))
      (Fin.ne_of_val_ne (by dsimp [j₀, j₇, k]; omega)) 1 c6 c7 (fun r' ↦ ?_) (fun i' ↦ ?_) ?_
    · by_cases hrr : r' = r
      · subst hrr; simp [j₀, nuD5, show r'.1 + k = 13 by dsimp [k]; omega]
      · simp [j₀, nuD5, show r'.1 + k ≠ 4 by dsimp [k]; omega, show r'.1 + k ≠ 5 by
          dsimp [k]; omega, show r'.1 + k ≠ 13 by dsimp [k]; rw [Fin.ext_iff] at hrr; omega,
          Ne.symm hrr]
    · fin_cases i' <;> simp [j₀, hx6, hx7, a, b, c6, c7] <;> ring
    · have hkm := hxm (k - 6) (by omega); rw [show 6 + (k - 6) = k by omega] at hkm
      have ha : a = (99 / 100 : ℝ) ^ (k - 6) +
          ((k - 6 : ℕ) : ℝ) * (99 / 100 : ℝ) ^ (k - 6 - 1) * (1 / 50) := by
        simp [a, hkm, Matrix.mulVec, dotProduct, matA5_pow, Fin.sum_univ_two]
      have hb : b = (99 / 100 : ℝ) ^ (k - 6) := by
        simp [b, hkm, Matrix.mulVec, dotProduct, matA5_pow]
      have hp : (99 / 100 : ℝ) ^ (k - 6 - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hb0 : 0 ≤ b := by rw [hb]; positivity
      have hb1 : b ≤ 1 := by rw [hb]; exact pow_le_one₀ (by norm_num) (by norm_num)
      have hd0 : 0 ≤ a - b := by rw [ha, hb]; linarith [show 0 ≤ ((k - 6 : ℕ) : ℝ) *
        (99 / 100 : ℝ) ^ (k - 6 - 1) * (1 / 50) by positivity]
      have hkm_r : ((k - 6 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (by omega : k - 6 ≤ 7)
      have hd1 : a - b ≤ 7 / 50 := by
        rw [ha, hb]; nlinarith only [hp, hkm_r, show 0 ≤ (99 / 100 : ℝ) ^ (k - 6 - 1) by positivity]
      have hc6 : c6 ^ 2 ≤ 64 := by
        rw [show c6 = 99 / 2 * (a - b) - b by dsimp [c6]; ring]; nlinarith only [hb0, hb1, hd0, hd1]
      have hc7 : c7 ^ 2 ≤ 49 := by dsimp [c7]; nlinarith only [hd0, hd1]
      linarith only [hc6, hc7]
  · fin_cases i
    · exact hstep (Sum.inr 0) ⟨0, by decide⟩ (by decide) (by decide) 0 (-99 / 2) 50
        (fun _ ↦ by simp) (fun i' ↦ by fin_cases i' <;> simp [hx6, hx7] <;> norm_num) (by norm_num)
    · exact hstep (Sum.inr 1) ⟨0, by decide⟩ (by decide) (by decide) 0 (101 / 2) (-50)
        (fun _ ↦ by simp) (fun i' ↦ by fin_cases i' <;> simp [hx6, hx7] <;> norm_num) (by norm_num)

private lemma erratum5_tight_le (cPe : ℝ) (hcPe0 : 0 ≤ cPe) (hcPe : cPe ≤ 300) :
    let rhoA := canonicalPowerBound matA5
    let dBar := canonicalDisturbanceBound matA5 (1 / 1000000)
    let Gamma : ℝ := 2009601 / 20000
    (∀ k ≤ 6, cAlpha rhoA dBar 21 6 k ≤ 8 / 100000) ∧
    (∀ k : Fin 6,
      aU 2 21 6 (by decide) rhoA dBar cPe Gamma 10000 k.1 ≤ 1 / 2 ∧
      aAlpha 2 21 6 (by decide) rhoA dBar cPe Gamma 10000 k.1 ≤ 1 ∧
      aSigma 2 21 6 (by decide) rhoA dBar cPe Gamma 10000 k.1 ≤ 120 ∧
      aC 2 21 6 (by decide) rhoA dBar cPe Gamma 10000 k.1 ≤ 7000) := by
  intro rhoA dBar Gamma
  let T := stateTighteningTuple 2 21 6 (by decide) rhoA dBar cPe Gamma 10000
  have hrho_bd : ∀ k : ℕ, rhoA k ≤ 1 + (k : ℝ) / 50 := fun k ↦ by
    dsimp [rhoA]; rw [canonicalPowerBound_def, maxRowL1Norm_matA5_pow]
    nlinarith only [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 99 / 100) (by norm_num) (n := k),
      pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 99 / 100) (by norm_num) (n := k - 1),
      Nat.cast_nonneg (α := ℝ) k, pow_nonneg (show (0 : ℝ) ≤ 99 / 100 by norm_num) (k - 1)]
  have hrho_le : ∀ k ≤ 21, rhoA k ≤ 3 / 2 := fun k hk ↦ by
    have hkR : (k : ℝ) ≤ 21 := by exact_mod_cast hk
    exact le_trans (hrho_bd k) (by linarith only [hkR])
  have hrho6_le : ∀ k ≤ 6, rhoA k ≤ 23 / 20 := fun k hk ↦ by
    have hkR : (k : ℝ) ≤ 6 := by exact_mod_cast hk
    exact le_trans (hrho_bd k) (by linarith only [hkR])
  have hd_nn := (isDisturbanceBound_canonical matA5 (1 / 1000000)).nonneg (by norm_num)
  have hd_bd : ∀ k ≤ 21, dBar k ≤ (k : ℝ) * (3 / 2000000) := fun k hk ↦ by
    dsimp [dBar]; rw [canonicalDisturbanceBound_def]
    have hsum := Finset.sum_le_sum fun i (hi : i ∈ Finset.range k) ↦ mul_le_mul_of_nonneg_right
      (hrho_le (k - 1 - i) (by have := Finset.mem_range.mp hi; omega))
      (by norm_num : (0 : ℝ) ≤ 1 / 1000000)
    simp only [rhoA, canonicalPowerBound_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      at hsum
    linarith only [hsum]
  have hd_of : ∀ {k b : ℕ} {c : ℝ}, k ≤ 21 → k ≤ b → (b : ℝ) * (3 / 2000000) ≤ c → dBar k ≤ c :=
    fun hk hkb hc ↦ le_trans (hd_bd _ hk) (le_trans (mul_le_mul_of_nonneg_right
      ((Nat.cast_le (α := ℝ)).mpr hkb) (by norm_num)) hc)
  have hd_le : ∀ k ≤ 21, dBar k ≤ 7 / 200000 := fun _ hk ↦ hd_of hk hk (by norm_num)
  have hd2_le : ∀ k ≤ 2, dBar k ≤ 1 / 100000 := fun _ hk ↦ hd_of (by omega) hk (by norm_num)
  have hca_le : ∀ k ≤ 6, cAlpha rhoA dBar 21 6 k ≤ 8 / 100000 := fun k hk ↦ by
    rw [cAlpha_def]; linarith only [mul_le_mul (hrho6_le k hk) (hd_le 15 (by decide))
      (hd_nn _) (by norm_num), hd_le (15 + k) (by omega)]
  have hcs_le : ∀ k ≤ 6, cSigma rhoA k ≤ 43 / 20 := fun k hk ↦ by
    rw [cSigma_def]; linarith only [hrho6_le k hk]
  have hstep : ∀ (k : ℕ) (pu pa ps pc : ℝ), 0 ≤ pu → 0 ≤ pa → 0 ≤ ps → 0 ≤ pc →
      (T k).1 ≤ pu → (T k).2.1 ≤ pa → (T k).2.2.1 ≤ ps → (T k).2.2.2 ≤ pc → k + 2 < 6 →
      let au := pu + 300 * pa + 300 * (7 / 200000) * ps
      (T (k + 2)).1 ≤ au ∧ (T (k + 2)).2.1 ≤ au * Gamma * (8 / 100000) + 8 / 100000 ∧
      (T (k + 2)).2.2.1 ≤ au * Gamma * (43 / 20) + 43 / 20 ∧ (T (k + 2)).2.2.2 ≤
        pc + 300 * 20001 * pa + (7 / 200000 * 300 * 20001 + 1 / 100000) * ps + 1 / 100000 := by
    intro k pu pa ps pc hpu hpa hps hpc hku hka hks hkc hk6 au
    have hs := stateTighteningTuple_add_dim (dim := 2) (N := 21) (L := 6) (by decide) rhoA dBar
      cPe Gamma 10000 k
    have hdN := hd_le 21 le_rfl; have hd2 := hd2_le 2 le_rfl; have hGam_nn : 0 ≤ Gamma := by
      norm_num [Gamma]
    have hdN_nn := hd_nn 21; have hd2_nn := hd_nn 2
    have h2w : (2 : ℝ) * 10000 + 2 * dBar 2 ≤ 20001 := by linarith only [hd2]
    have h2w_nn : 0 ≤ (2 : ℝ) * 10000 + 2 * dBar 2 := by linarith only [hd2_nn]
    have hau : (T (k + 2)).1 ≤ au := by
      have hT1 : (T (k + 2)).1 = (T k).1 + (T k).2.1 * cPe + (T k).2.2.1 * cPe * dBar 21 := by
        dsimp [T]; rw [hs]
      have ha1 := mul_le_mul hka hcPe hcPe0 hpa
      have ha2 := mul_le_mul (mul_le_mul hks hcPe hcPe0 hps) hdN hdN_nn (by positivity)
      dsimp [au]; linarith only [hT1, hku, ha1, ha2]
    have hb1 := mul_le_mul (mul_le_mul hka hcPe hcPe0 hpa) h2w h2w_nn (by positivity)
    have hb2 := mul_le_mul hks (add_le_add (mul_le_mul (mul_le_mul hdN hcPe hcPe0 (by norm_num))
      h2w h2w_nn (by positivity)) hd2) (by positivity) hps
    refine ⟨hau, ?_, ?_, ?_⟩
    · rw [show (T (k + 2)).2.1 = (T (k + 2)).1 * Gamma * cAlpha rhoA dBar 21 6 6 +
          cAlpha rhoA dBar 21 6 (k + 2) from by dsimp [T]; rw [hs]]
      exact add_le_add (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hau
        hGam_nn) (cAlpha_nonneg (isPowerBound_canonical matA5).nonneg hd_nn 21 6 6))
        (mul_le_mul_of_nonneg_left (hca_le 6 le_rfl) (by positivity))) (hca_le (k + 2) (by omega))
    · rw [show (T (k + 2)).2.2.1 = (T (k + 2)).1 * Gamma * cSigma rhoA 6 +
          cSigma rhoA (k + 2) from by dsimp [T]; rw [hs]]
      exact add_le_add (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hau
        hGam_nn) (cSigma_nonneg (isPowerBound_canonical matA5).nonneg 6))
        (mul_le_mul_of_nonneg_left (hcs_le 6 le_rfl) (by positivity))) (hcs_le (k + 2) (by omega))
    · dsimp [T] at hkc ⊢; rw [hs]; simp only [Nat.cast_ofNat]; linarith only [hkc, hb1, hb2, hd2]
  have hbase : ∀ k0 < 2, (T k0).1 ≤ 0 ∧ (T k0).2.1 ≤ 8 / 100000 ∧
      (T k0).2.2.1 ≤ 43 / 20 ∧ (T k0).2.2.2 ≤ 1 / 100000 := fun k0 hk0 ↦ by
    dsimp [T]; rw [stateTighteningTuple_of_lt (dim := 2) (N := 21) (L := 6) (by decide)
      rhoA dBar cPe Gamma 10000 hk0]
    exact ⟨le_rfl, hca_le k0 (by omega), hcs_le k0 (by omega), hd2_le k0 (by omega)⟩
  have hmid : ∀ k0 < 2, (T (k0 + 2)).1 ≤ 1 / 20 ∧ (T (k0 + 2)).2.1 ≤ 5 / 10000 ∧
      (T (k0 + 2)).2.2.1 ≤ 13 ∧ (T (k0 + 2)).2.2.2 ≤ 935 := fun k0 hk0 ↦ by
    obtain ⟨b0, b1, b2, b3⟩ := hbase k0 hk0
    obtain ⟨s0, s1, s2, s3⟩ := hstep k0 0 (8 / 100000) (43 / 20) (1 / 100000) le_rfl (by norm_num)
      (by norm_num) (by norm_num) b0 b1 b2 b3 (by omega)
    exact ⟨le_trans s0 (by norm_num [Gamma]), le_trans s1 (by norm_num [Gamma]),
      le_trans s2 (by norm_num [Gamma]), le_trans s3 (by norm_num [Gamma])⟩
  refine ⟨hca_le, fun k ↦ ?_⟩; simp only [aU_def, aAlpha_def, aSigma_def, aC_def]
  rcases (by omega : k.1 < 2 ∨ (2 ≤ k.1 ∧ k.1 < 4) ∨ (4 ≤ k.1 ∧ k.1 < 6)) with hk0 | hk2 | hk4
  · obtain ⟨b0, b1, b2, b3⟩ := hbase k.1 hk0; dsimp [T] at b0 b1 b2 b3
    exact ⟨b0.trans (by norm_num), b1.trans (by norm_num), b2.trans (by norm_num),
      b3.trans (by norm_num)⟩
  · rw [show k.1 = (k.1 - 2) + 2 by omega]; obtain ⟨m0, m1, m2, m3⟩ := hmid (k.1 - 2) (by omega)
    exact ⟨m0.trans (by norm_num), m1.trans (by norm_num), m2.trans (by norm_num),
      m3.trans (by norm_num)⟩
  · rw [show k.1 = (k.1 - 2) + 2 by omega]; obtain ⟨m0, m1, m2, m3⟩ := hmid (k.1 - 4) (by omega)
    rw [show (k.1 - 4) + 2 = k.1 - 2 by omega] at m0 m1 m2 m3
    obtain ⟨s0, s1, s2, s3⟩ := hstep (k.1 - 2) (1 / 20) (5 / 10000) 13 935 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) m0 m1 m2 m3 (by omega)
    exact ⟨le_trans s0 (by norm_num [Gamma]), le_trans s1 (by norm_num [Gamma]),
      le_trans s2 (by norm_num [Gamma]), le_trans s3 (by norm_num [Gamma])⟩

private noncomputable def dbGain5 (y₀ : Fin 2 → ℝ) : Fin 2 → Fin 1 → ℝ := fun k _ ↦
  if k.1 = 0 then -(49005 / 1000) * y₀ 0 - (198 / 100) * y₀ 1
  else (4851495 / 100000) * y₀ 0 + (9801 / 10000) * y₀ 1

private lemma erratum5_deadbeat (y₀ : Fin 2 → ℝ) :
    controlTrajectory matA5 singleInputFinTwo y₀
      (fun j ↦ if hj : j < 2 then dbGain5 y₀ ⟨j, hj⟩ else 0) 2 = 0 ∧
    (∑ k : Fin 2, ∑ r : Fin 1, |dbGain5 y₀ k r|) ≤ (2009601 / 20000 : ℝ) * ‖y₀‖ := by
  refine ⟨by ext i; fin_cases i <;> simp [controlTrajectory_succ, controlTrajectory_zero,
    Matrix.mulVec, dotProduct, matA5, singleInputFinTwo_apply, dbGain5] <;> ring, ?_⟩
  have h0 : |y₀ 0| ≤ ‖y₀‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y₀ 0
  have h1 : |y₀ 1| ≤ ‖y₀‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y₀ 1
  have hv0 : |dbGain5 y₀ 0 0| ≤ (49005 / 1000) * |y₀ 0| + (198 / 100) * |y₀ 1| :=
    le_trans (abs_sub _ _) (by rw [abs_mul, abs_mul]; norm_num)
  have hv1 : |dbGain5 y₀ 1 0| ≤ (4851495 / 100000) * |y₀ 0| + (9801 / 10000) * |y₀ 1| :=
    le_trans (abs_add_le _ _) (by rw [abs_mul, abs_mul]; norm_num)
  rw [Fin.sum_univ_two]; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  nlinarith only [h0, h1, hv0, hv1]

private noncomputable def zStar5 : DecisionSF (Fin 2) (Fin 1) 6 (21 + 1 - 6) :=
  let eps : ℝ := 1 / 100000
  let alphaStar : Fin (21 + 1 - 6) → ℝ := Pi.single ⟨0, by decide⟩ eps
  let xBarStar : Fin 7 → Fin 2 → ℝ := fun k i ↦
    if k.1 = 0 then eps else if k.1 = 6 then 0 else eps * xHatD5 k.1 i
  (alphaStar, fun k i ↦ (colBlockHankel xHatD5 7 (21 + 1 - 6) *ᵥ alphaStar) (k, i) - xBarStar k i,
    fun k _ ↦ eps * nuD5 k.1 0, xBarStar)

private lemma erratum5_zStar5_bounds :
    (∑ j : Fin (21 + 1 - 6), |zStar5.1 j|) = 1 / 100000 ∧
    (∑ j : Fin 6, ∑ r : Fin 1, |zStar5.2.2.1 j r|) = 197 / 2 * (1 / 100000) ∧
    ‖zStar5.2.1‖ = 1 / 100000 := by
  have hsum_a : (∑ j : Fin (21 + 1 - 6), |zStar5.1 j|) = 1 / 100000 := by
    dsimp [zStar5]; rw [Finset.sum_eq_single (0 : Fin 16) (fun _ _ h ↦ by
      rw [Pi.single_eq_of_ne (by simpa using h)]; simp) (by simp)]; simp
  have hsum_u : (∑ j : Fin 6, ∑ r : Fin 1, |zStar5.2.2.1 j r|) = 197 / 2 * (1 / 100000) := by
    dsimp [zStar5]; rw [Fin.sum_univ_six]; simp [nuD5]; norm_num
  have hsig : ‖zStar5.2.1‖ = 1 / 100000 := by
    obtain ⟨hx04, _, hx6, _⟩ := xHatD5_vals
    have hH : ∀ k : Fin 7, ∀ i : Fin 2,
        (colBlockHankel xHatD5 7 16 *ᵥ zStar5.1) (k, i) =
          (1 / 100000) * xHatD5 k.1 i := fun k i ↦ by
      dsimp [zStar5]; rw [colBlockHankel_mulVec_apply, Finset.sum_eq_single (0 : Fin 16)
        (fun _ _ h ↦ by rw [Pi.single_eq_of_ne (by simpa using h), mul_zero]) (by simp)]
      simp [mul_comm]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun k ↦
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · dsimp [zStar5] at *; rw [hH k i]
      by_cases hk0 : k.1 = 0; · simp [hk0, hx04 0 (by decide)]
      · by_cases hk6 : k.1 = 6; · fin_cases i <;> simp [hk6, hx6]
        · simp [hk0, hk6]
    · have h0 := le_trans (norm_le_pi_norm (zStar5.2.1 ⟨0, by decide⟩) 0)
        (norm_le_pi_norm zStar5.2.1 ⟨0, by decide⟩)
      have hv0 : zStar5.2.1 ⟨0, by decide⟩ 0 = -(1 / 100000) := by
        dsimp [zStar5] at hH ⊢; rw [hH]; simp [hx04 0 (by decide)]
      rwa [Real.norm_eq_abs, hv0, abs_neg, abs_of_pos (by norm_num)] at h0
  exact ⟨hsum_a, hsum_u, hsig⟩

private lemma erratum5_feasible (cPe : ℝ) (hcPe0 : 0 ≤ cPe) (hcPe : cPe ≤ 300) :
    IsFeasibleSF nuD5 xHatD5 0 21 6 (by decide) (canonicalPowerBound matA5)
      (canonicalDisturbanceBound matA5 (1 / 1000000)) cPe (2009601 / 20000) 10000 10000 0
      (fun _ ↦ 1 / 100000) zStar5 := by
  obtain ⟨hx04, hx5, _, _⟩ := xHatD5_vals
  obtain ⟨_, htight⟩ := erratum5_tight_le cPe hcPe0 hcPe
  obtain ⟨hsum_a, hsum_u, hsig_norm⟩ := erratum5_zStar5_bounds
  refine ⟨fun k r ↦ ?_, fun _ _ ↦ by dsimp [zStar5]; ring,
    by ext i; simp [zStar5], by ext i; simp [zStar5], fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [Fin.eq_zero r]; dsimp [zStar5]; rw [colBlockHankel_mulVec_apply,
      Finset.sum_eq_single (0 : Fin 16) (fun _ _ h ↦ by
        rw [Pi.single_eq_of_ne (by simpa using h), mul_zero]) (by simp)]; simp [mul_comm]
  · obtain ⟨hu, ha, hs, hc⟩ := htight k
    have hx_bd : ‖zStar5.2.2.2 k.castSucc‖ ≤ 50 * (1 / 100000) := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro i; dsimp [zStar5]
      rcases (by omega : k.1 = 0 ∨ (1 ≤ k.1 ∧ k.1 ≤ 4) ∨ k.1 = 5) with hk0 | hk14 | hk5
      · simp [hk0]
      · simp [show k.1 ≠ 0 by omega, show k.1 ≠ 6 by omega, hx04 k.1 hk14.2]
      · fin_cases i <;> simp [hk5, hx5]; norm_num
    rw [hsum_u, hsum_a, hsig_norm]; simp only [Fintype.card_fin]
    have h1 := mul_le_mul_of_nonneg_right hu (by norm_num : (0 : ℝ) ≤ 197 / 2 * (1 / 100000))
    have h2 := mul_le_mul_of_nonneg_right ha (by norm_num : (0 : ℝ) ≤ 1 / 100000)
    have h3 := mul_le_mul_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 1 / 100000)
    linarith only [hx_bd, h1, h2, h3, hc]
  · simp only [bU_def, bAlpha_def, bSigma_def, bC_def, inputTighteningTuple_kBar_zero,
      zero_mul, add_zero, zStar5, zero_mulVec, norm_zero]
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro r; rw [Fin.eq_zero r]
    fin_cases k <;> simp [nuD5] <;> norm_num

/-- **Terminal prediction-error index strict gap**:
on the Schur-stable controllable system `A = [[99/100, 1/50], [0, 99/100]]`, `B = [0, 1]ᵀ`,
`K = 0` with `L = 6`, for every `N ≥ 6` and `w_max > 0`, `‖A^5‖_∞ < ‖A^6‖_∞`, `c_{σ,5} < c_{σ,6}`,
and `c_{α,5} < c_{α,6}`. -/
theorem erratum_tight_constants_L_minus_one_strict_lt (N : ℕ) (hN : 6 ≤ N)
    (wMax : ℝ) (hw : 0 < wMax) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 99 / 100 else if i = 0 ∧ j = 1 then 1 / 50
      else if i = 1 ∧ j = 1 then 99 / 100 else 0
    let B := Matrix.singleInputFinTwo; let K : Matrix (Fin 1) (Fin 2) ℝ := 0
    let A_K := preStabMatrix A B K; let rhoA := canonicalPowerBound A_K
    let dBar := canonicalDisturbanceBound A_K wMax
    Matrix.IsControllable A B ∧ Filter.Tendsto rhoA Filter.atTop (nhds 0) ∧
    rhoA 5 < rhoA 6 ∧ cSigma rhoA 5 < cSigma rhoA 6 ∧
    cAlpha rhoA dBar N 6 5 < cAlpha rhoA dBar N 6 6 := by
  intro A B K A_K rhoA dBar
  have hAK : A_K = matA5 := by ext i j; simp [A_K, preStabMatrix_def, A, K, matA5]
  have hrho : rhoA 5 < rhoA 6 := by
    simp only [rhoA, canonicalPowerBound_def, hAK, maxRowL1Norm_matA5_pow]; norm_num
  have hca : cAlpha rhoA dBar N 6 5 < cAlpha rhoA dBar N 6 6 := by
    rw [cAlpha_def, cAlpha_def, show N - 6 + 6 = (N - 1) + 1 by omega, show N - 6 + 5 = N - 1 by
      omega]
    have hnorm : 0 < maxRowL1Norm (A_K ^ (N - 1)) := by rw [hAK, maxRowL1Norm_matA5_pow]; positivity
    nlinarith only [hrho, (isDisturbanceBound_canonical A_K wMax).nonneg hw.le (N - 6),
      canonicalDisturbanceBound_succ A_K wMax (N - 1), hnorm, hw]
  exact ⟨matA5_ctrl, by simpa only [rhoA, hAK] using rhoA5_tendsto, hrho,
    by simp only [cSigma_def]; linarith only [hrho], hca⟩

/-- **Terminal prediction-error index counterexample**:
on `(A = [[99/100, 1/50], [0, 99/100]], B = [0, 1]ᵀ, K = 0)` with `L = 6`, `N = 21`,
`w_max = 10⁻⁶`, and `Γ = 2009601/20000`, `candidateNuSF` on a feasible OCP tuple `z*` violates the
literal  using index `L - 1 = 5`, while `candidate_input_l1_le` holds
with terminal index `L = 6`. -/
theorem erratum_input_bound_terminal_L_minus_one_false :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 99 / 100 else if i = 0 ∧ j = 1 then 1 / 50
      else if i = 1 ∧ j = 1 then 99 / 100 else 0
    let B := Matrix.singleInputFinTwo; let K : Matrix (Fin 1) (Fin 2) ℝ := 0
    let A_K := preStabMatrix A B K; let L := 6; let N := 21
    let wMax : ℝ := 1 / 1000000; let w_d : ℕ → Fin 2 → ℝ := 0
    let nu_d : ℕ → Fin 1 → ℝ := fun k _ ↦
      if k = 4 then 50 else if k = 5 then -(97 / 2) else if k = 13 then 1 else 0
    let xHat_d := Matrix.controlTrajectory A_K B 0 nu_d
    let x_d := fun k ↦ xHat_d k + cumulatedDisturbance A_K w_d k
    let dBar := canonicalDisturbanceBound A_K wMax; let rhoA := canonicalPowerBound A_K
    let cPe := cPeConstant nu_d xHat_d L N; let Gamma : ℝ := 2009601 / 20000
    let eps : ℝ := 1 / 100000; let x₀ : Fin 2 → ℝ := fun _ ↦ eps
    let alphaStar : Fin (N + 1 - L) → ℝ := Pi.single ⟨0, by decide⟩ eps
    let nuStar : Fin L → Fin 1 → ℝ := fun k _ ↦ eps * nu_d k.1 0
    let xBarStar : Fin (L + 1) → Fin 2 → ℝ := fun k i ↦
      if k.1 = 0 then eps else if k.1 = 6 then 0 else eps * xHat_d k.1 i
    let sigmaStar : Fin (L + 1) → Fin 2 → ℝ := fun k i ↦
      (Matrix.colBlockHankel x_d (L + 1) (N + 1 - L) *ᵥ alphaStar) (k, i) - xBarStar k i
    let zStar : DecisionSF (Fin 2) (Fin 1) L (N + 1 - L) :=
      (alphaStar, sigmaStar, nuStar, xBarStar)
    let xHatL := openLoopPredictedState A_K B x₀
      (fun i ↦ if h : i < L then zStar.2.2.1 ⟨i, h⟩ else 0) L
    let nuDb : Fin (Fintype.card (Fin 2)) → Fin 1 → ℝ := fun k _ ↦
      if k.1 = 0 then -(49005 / 1000) * xHatL 0 - (198 / 100) * xHatL 1
      else (4851495 / 100000) * xHatL 0 + (9801 / 10000) * xHatL 1
    Matrix.IsControllable A B ∧ IsDisturbedStateTrajectory A_K B x_d nu_d w_d N ∧
    (∀ i < N, inDisturbanceBox wMax (w_d i)) ∧
    Matrix.IsColPersistentlyExciting nu_d (L + 2 + 1) (N + 1 - (L + 2 + 1)) ∧
    HasDeadbeatGain A_K B Gamma ∧
    IsFeasibleSF nu_d x_d K N L (by decide) rhoA dBar cPe Gamma 10000 10000 0 x₀ zStar ∧
    Matrix.controlTrajectory A_K B xHatL
      (fun j ↦ if hj : j < 2 then nuDb ⟨j, hj⟩ else 0) 2 = 0 ∧
    (∑ k : Fin 2, ∑ r : Fin 1, |nuDb k r|) ≤ Gamma * ‖xHatL‖ ∧
    (∑ k : Fin L, ∑ r : Fin 1, |candidateNuSF L 2 zStar.2.2.1 nuDb k r|) >
      (∑ k : Fin L, ∑ r : Fin 1, |zStar.2.2.1 k r|) +
      Gamma * (cAlpha rhoA dBar N L (L - 1) * (∑ j : Fin (N + 1 - L), |zStar.1 j|) +
        cSigma rhoA (L - 1) * ‖zStar.2.1‖) ∧
    (∑ k : Fin L, ∑ r : Fin 1, |candidateNuSF L 2 zStar.2.2.1 nuDb k r|) ≤
      (∑ k : Fin L, ∑ r : Fin 1, |zStar.2.2.1 k r|) +
      Gamma * (cAlpha rhoA dBar N L L * (∑ j : Fin (N + 1 - L), |zStar.1 j|) +
        cSigma rhoA L * ‖zStar.2.1‖) := by
  intro A B K A_K L N wMax w_d nu_d xHat_d x_d dBar rhoA cPe Gamma eps x₀ alphaStar nuStar
    xBarStar sigmaStar zStar xHatL nuDb
  have hAK : A_K = matA5 := by ext i j; simp [A_K, preStabMatrix_def, A, K, matA5]
  have hA5 : A = matA5 := by ext i j; simp [A, matA5]
  have hnu : nu_d = nuD5 := by ext k i; rw [Fin.eq_zero i]; rfl
  have hxHat : xHat_d = xHatD5 := by simp only [xHat_d, hAK, hnu, B, xHatD5]
  have hx : x_d = xHatD5 := by ext k i; simp [x_d, w_d, cumulatedDisturbance_def, hxHat]
  have hz : zStar = zStar5 := by
    simp only [zStar, zStar5, alphaStar, sigmaStar, nuStar, xBarStar, eps, N, L, hx, hxHat, hnu]
  have htraj : IsDisturbedStateTrajectory A_K B x_d nu_d w_d N :=
    fun k _ ↦ by rw [hx, ← hxHat]; simp [xHat_d, controlTrajectory_succ, w_d]
  have hw : ∀ i < N, inDisturbanceBox wMax (w_d i) := fun _ _ ↦ by
    rw [inDisturbanceBox_iff]; simp [w_d, wMax]
  have hGamma : HasDeadbeatGain A_K B Gamma := by
    rw [hAK]; refine ⟨by norm_num [Gamma], fun y₀ ↦ ⟨dbGain5 y₀, ?_⟩⟩
    dsimp [B, Gamma]; simp only [Fintype.card_fin]; exact erratum5_deadbeat y₀
  have hcPe_le : cPe ≤ 300 := by simpa only [cPe, hxHat, hnu] using erratum5_cPe_le
  have hfeas : IsFeasibleSF nu_d x_d K N L (by decide) rhoA dBar cPe Gamma 10000 10000 0 x₀
      zStar := by
    dsimp only [K, L, N, wMax, rhoA, dBar, Gamma, eps, x₀]; rw [hnu, hx, hAK, hz]
    exact erratum5_feasible cPe (cPeConstant_nonneg _ _ _ _) hcPe_le
  obtain ⟨hsum_a, hsum_u, hsig_norm⟩ := hz ▸ erratum5_zStar5_bounds
  have hpow4 : (99 / 100 : ℝ) ^ 4 = 96059601 / 100000000 := by norm_num
  have hpow5 : (99 / 100 : ℝ) ^ 5 = 9509900499 / 10000000000 := by norm_num
  have hpow6 : (99 / 100 : ℝ) ^ 6 = 941480149401 / 1000000000000 := by norm_num
  have hxHatL_val :
      xHatL 0 = eps * (1 + ((99 / 100 : ℝ) ^ 6 + 6 * (99 / 100 : ℝ) ^ 5 * (1 / 50))) ∧
      xHatL 1 = eps * (1 + (99 / 100 : ℝ) ^ 6) := by
    have hu_eq : (fun i ↦ if h : i < L then zStar.2.2.1 ⟨i, h⟩ else 0) =
        fun i r ↦ eps * (if i < L then nu_d i r else 0) := by
      ext i r; dsimp [zStar, nuStar]; split_ifs <;> simp [Fin.eq_zero r]
    have hct : ∀ k ≤ L, controlTrajectory A_K B 0 (fun i r ↦ if i < L then nu_d i r else 0) k =
        xHat_d k := fun k hk ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [controlTrajectory_succ, ih (by omega)]; simp [xHat_d,
          controlTrajectory_succ, show k < L by omega]
    have hx_eqL : xHatL = eps • (matA5 ^ 6 *ᵥ (fun _ ↦ 1) + ![1, 1]) := by
      dsimp [xHatL, L]; rw [show x₀ = eps • (fun _ : Fin 2 ↦ (1 : ℝ)) from by ext; simp [x₀],
        hu_eq, openLoopPredictedState_smul_add, hct 6 le_rfl, hxHat, xHatD5_vals.2.2.1, hAK]
    constructor <;> [have hc := congr_fun hx_eqL 0; have hc := congr_fun hx_eqL 1] <;>
      (simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, matA5_pow, of_apply, cons_val_zero, cons_val_one, Fin.isValue] at hc;
        rw [hc]; norm_num [hpow5, hpow6])
  have hcand_sum : (∑ k : Fin L, ∑ r : Fin 1, |candidateNuSF L 2 zStar.2.2.1 nuDb k r|) =
      197 / 2 * eps + |nuDb 0 0| + |nuDb 1 0| := by
    let nuDb2 : Fin 2 → Fin 1 → ℝ := fun k _ ↦
      if k.1 = 0 then -(49005 / 1000) * xHatL 0 - (198 / 100) * xHatL 1
      else (4851495 / 100000) * xHatL 0 + (9801 / 10000) * xHatL 1
    have hnuDb_eq : nuDb = nuDb2 := rfl
    have hsub : ∀ k : Fin 6, candidateNuSF 6 2 nuStar nuDb2 k 0 =
        if hk : k.1 < 4 then nuStar ⟨k.1 + 2, by omega⟩ 0 else nuDb2 ⟨k.1 - 4, by omega⟩ 0 := by
      intro k; rw [candidateNuSF_def]; split_ifs <;> rfl
    dsimp [L]; rw [Fin.sum_univ_six, show zStar.2.2.1 = nuStar from rfl, hnuDb_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hsub]
    simp only [nuStar, hnu, nuD5, nuDb2]; norm_num [eps]
  have hcA5_le : cAlpha rhoA dBar N L (L - 1) ≤ 8 / 100000 := by
    simpa only [rhoA, dBar, N, L, hAK] using
      (erratum5_tight_le cPe (cPeConstant_nonneg _ _ _ _) hcPe_le).1 5 (by decide)
  have hcs5_val : cSigma rhoA 5 =
      1 + ((99 / 100 : ℝ) ^ 5 + 5 * (99 / 100 : ℝ) ^ 4 * (1 / 50)) := by
    dsimp [rhoA]; rw [cSigma_def, canonicalPowerBound_def, hAK, maxRowL1Norm_matA5_pow]; norm_num
  have hnuDb_sum : 2062088 / 10000 * eps < |nuDb 0 0| + |nuDb 1 0| := by
    have hv0 : nuDb 0 0 < 0 := by
      dsimp [nuDb]; rw [hxHatL_val.1, hxHatL_val.2, hpow5, hpow6]; norm_num [eps]
    have hv1 : 0 < nuDb 1 0 := by
      dsimp [nuDb]; rw [hxHatL_val.1, hxHatL_val.2, hpow5, hpow6]; norm_num [eps]
    rw [abs_of_neg hv0, abs_of_pos hv1]; dsimp [nuDb]
    rw [hxHatL_val.1, hxHatL_val.2, hpow5, hpow6]; norm_num [eps]
  have hdb := erratum5_deadbeat xHatL; rw [show dbGain5 xHatL = nuDb from rfl, ← hAK] at hdb
  refine ⟨by simpa [B] using hA5 ▸ matA5_ctrl, htraj, hw, hnu ▸ nuD5_pe, hGamma, hfeas, hdb.1,
    hdb.2, ?_, ?_⟩
  · rw [hcand_sum, hsum_u, hsum_a, hsig_norm, show L - 1 = 5 by rfl]
    have hca_eps : cAlpha rhoA dBar N L 5 * eps ≤ 8 / 100000 * eps :=
      mul_le_mul_of_nonneg_right hcA5_le (by norm_num [eps])
    have hgam_le : Gamma * (cAlpha rhoA dBar N L 5 * eps + cSigma rhoA 5 * eps) <
        2058 / 10 * eps := calc
      Gamma * (cAlpha rhoA dBar N L 5 * eps + cSigma rhoA 5 * eps)
        ≤ Gamma * (8 / 100000 * eps + cSigma rhoA 5 * eps) :=
          mul_le_mul_of_nonneg_left (add_le_add hca_eps le_rfl) (by norm_num [Gamma])
      _ < 2058 / 10 * eps := by
          dsimp [Gamma, eps]; rw [hcs5_val, hpow4, hpow5]; norm_num
    linarith only [hgam_le, hnuDb_sum]
  · exact candidate_input_l1_le (by decide : L ≤ N) (by decide) (by decide) (by norm_num [wMax])
      htraj hw (isPowerBound_canonical A_K) (isDisturbanceBound_canonical A_K wMax)
      (by norm_num [Gamma]) hfeas (nuDb := nuDb) (by dsimp [Gamma]; exact hdb.2)

end Papers.arxiv_2203_07055
