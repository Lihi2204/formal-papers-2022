module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doruk Aksoy, David J. Gorsich, Shravan
   Veerapaneni, Alex A. Gorodetsky, "An Incremental Tensor Train Decomposition Algorithm",
   arXiv:2211.12487, https://arxiv.org/abs/2211.12487, DOI: https://doi.org/10.1137/22m1537734.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12487.TTIceAlg

/-!
# Error Analysis, Online Stream Guarantees, and Evaluation Metrics for TT-ICE

Error bounds, relative tolerance corollaries, prior-observation preservation, multi-batch online
stream guarantees, compression and reconstruction metrics, and an intended-domain non-vacuity check
under standard Lean axioms for Doruk Aksoy, David J. Gorsich, Shravan Veerapaneni, and Alex A.
Gorodetsky, *"An Incremental Tensor Train Decomposition Algorithm"* (`arXiv:2211.12487`).

## Main declarations

* `Papers.arxiv_2211_12487.ttIce_error_bound`: **Theorem 3.1** —
  for any left-orthogonal accumulation `A : AccumTT d n`, streamed batch `Y : BatchTensor n m`,
  and non-negative SVD truncation tolerances `eps : Fin d → ℝ`, the newly compressed batch
  extracted from `ttIceUpdate A Y eps heps` satisfies `‖Y - Yhat‖_F ≤ √(∑ i, (eps i)^2)`.
* `Papers.arxiv_2211_12487.uniformTolerance`,
  `Papers.arxiv_2211_12487.ttIce_relative_error_bound`,
  `Papers.arxiv_2211_12487.ttIce_relative_error_div`:
  **Corollary 3.2** — setting `eps i = epsDes * ‖Y‖_F / √d` for
  `0 < d` and `0 < epsDes` yields `‖Y - Yhat‖_F ≤ epsDes * ‖Y‖_F` (and
  `‖Y - Yhat‖_F / ‖Y‖_F ≤ epsDes` whenever `Y ≠ 0`).
* `Papers.arxiv_2211_12487.ttIce_maintain_error_bound`,
  `Papers.arxiv_2211_12487.ttIce_maintain_obs_error_bound`:
  **Theorem 3.3** — updating `A` via `ttIceUpdate` leaves all
  previously compressed batches and individual observations identically unchanged and preserves
  their relative Frobenius error bounds `‖Y^ℓ - Yhat^ℓ‖_F ≤ eps * ‖Y^ℓ‖_F`.
* `Papers.arxiv_2211_12487.ttIce_accum_error_sq_le`: single-step accumulation squared-error
  inequality `‖[X, Y] - Xhat'‖_F^2 ≤ ‖X - evalBatch A‖_F^2 + ∑ i, (eps i)^2`.
* `Papers.arxiv_2211_12487.streamTotalObs`, `Papers.arxiv_2211_12487.streamOffset`,
  `Papers.arxiv_2211_12487.streamBatchCols`, `Papers.arxiv_2211_12487.streamAccumTensor`,
  `Papers.arxiv_2211_12487.ttIceUniformStream`,
  `Papers.arxiv_2211_12487.ttIceUniformStream_extract_error_le`,
  `Papers.arxiv_2211_12487.ttIceUniformStream_accum_error_le`,
  `Papers.arxiv_2211_12487.ttIceUniformStream_toTTDecomposition_error_le`:
  online stream solution to **Problem 1.1** on both `BatchTensor` and canonical
  `TensorTrain.TTDecomposition.eval` / `Matrix.frobeniusNorm` carriers.
* `Papers.arxiv_2211_12487.fullTensorSize`, `Papers.arxiv_2211_12487.storageCount_accumTT`,
  `Papers.arxiv_2211_12487.compressionRatio`, `Papers.arxiv_2211_12487.compressionRatio_pos`,
  `Papers.arxiv_2211_12487.relativeReconError`, `Papers.arxiv_2211_12487.relativePredError`:
  evaluation metrics of Section 4.1 (`\eqref{eq:compressionratio}`, `\eqref{eq:MRRE}`, RPE) built
  directly on canonical `TensorTrain.storageCount`.
* `Papers.arxiv_2211_12487.exists_nondegenerate_ttIceUpdate`: intended-domain non-vacuity check
  on a concrete non-degenerate `2 × 2 × 2` tensor stream.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.12487`):
* Section 1
* Section 3.2
* Section 4.1 (`\eqref{eq:compressionratio}`, `\eqref{eq:MRRE}`)

## Formalization Notes

None in this module; see `README.md#formalization-notes`. Standard standing hypotheses
(`0 < d` when dividing by `√d`, and `Y ≠ 0` when writing the ratio `‖Y - Yhat‖_F / ‖Y‖_F`) are
stated explicitly on the corresponding theorems.
-/

public section

namespace Papers.arxiv_2211_12487

open scoped Matrix Matrix.Norms.Frobenius
open Matrix TensorTrain

/-! ### 1. Main error and preservation theorems -/

section MainTheorems

variable {d : ℕ} {n : Fin d → ℕ}

/-- Given a left-orthogonal accumulation `A : AccumTT d n`, a streamed batch tensor
`Y : BatchTensor n m`, and non-negative per-mode SVD truncation tolerances `eps : Fin d → ℝ`, the
newly compressed batch extracted from the last `m` columns of `ttIceUpdate A Y eps heps` satisfies
`‖Y - Yhat‖_F ≤ √(∑ p : Fin d, (eps p) ^ 2)`. -/
theorem ttIce_error_bound (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m)
    (eps : Fin d → ℝ) (heps : ∀ p : Fin d, 0 ≤ eps p) :
    batchFrobNorm (Y - (ttIceUpdate A Y eps heps).extractCols (Fin.natAdd A.numObs)) ≤
      Real.sqrt (∑ p : Fin d, (eps p) ^ 2) := by
  have hsq := ttIceUpdate_extractNew_error_sq_le A Y eps heps
  calc batchFrobNorm (Y - (ttIceUpdate A Y eps heps).extractCols (Fin.natAdd A.numObs))
      = Real.sqrt
          (batchFrobNorm (Y - (ttIceUpdate A Y eps heps).extractCols (Fin.natAdd A.numObs)) ^ 2) :=
        (Real.sqrt_sq (batchFrobNorm_nonneg _)).symm
    _ ≤ Real.sqrt (∑ p : Fin d, (eps p) ^ 2) := Real.sqrt_le_sqrt hsq

/-- Uniform per-mode SVD truncation tolerance `epsDes * ‖Y‖_F / √d`. -/
noncomputable def uniformTolerance {m : ℕ} (Y : BatchTensor n m) (epsDes : ℝ) : Fin d → ℝ :=
  fun _ ↦ epsDes * batchFrobNorm Y / Real.sqrt (d : ℝ)

/-- Definitional formula for `uniformTolerance`. -/
theorem uniformTolerance_def {m : ℕ} (Y : BatchTensor n m) (epsDes : ℝ) :
    uniformTolerance (n := n) Y epsDes =
      fun _ ↦ epsDes * batchFrobNorm Y / Real.sqrt (d : ℝ) := by rfl

@[simp, grind =]
theorem uniformTolerance_apply {m : ℕ} (Y : BatchTensor n m) (epsDes : ℝ) (p : Fin d) :
    uniformTolerance (n := n) Y epsDes p = epsDes * batchFrobNorm Y / Real.sqrt (d : ℝ) := by rfl

/-- Non-negativity of `uniformTolerance` whenever `0 ≤ epsDes`. -/
theorem uniformTolerance_nonneg {m : ℕ} (Y : BatchTensor n m) {epsDes : ℝ} (hepsDes : 0 ≤ epsDes)
    (p : Fin d) : 0 ≤ uniformTolerance (n := n) Y epsDes p := by
  rw [uniformTolerance_apply]
  exact div_nonneg (mul_nonneg hepsDes (batchFrobNorm_nonneg Y)) (Real.sqrt_nonneg _)

/-- Multiplicative relative error bound for `ttIceUpdate` under uniform per-mode tolerance: for
`0 < d` and `0 < epsDes`, choosing `uniformTolerance Y epsDes` guarantees
`‖Y - Yhat‖_F ≤ epsDes * ‖Y‖_F`. -/
theorem ttIce_relative_error_bound (hd : 0 < d) (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m)
    {epsDes : ℝ} (hepsDes : 0 < epsDes) :
    batchFrobNorm
        (Y - (ttIceUpdate A Y (uniformTolerance Y epsDes)
          (uniformTolerance_nonneg Y hepsDes.le)).extractCols (Fin.natAdd A.numObs)) ≤
      epsDes * batchFrobNorm Y := by
  have hbound := ttIce_error_bound A Y (uniformTolerance Y epsDes)
    (uniformTolerance_nonneg Y hepsDes.le)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsum : ∑ _p : Fin d, (epsDes * batchFrobNorm Y / Real.sqrt (d : ℝ)) ^ 2 =
      (epsDes * batchFrobNorm Y) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
      Real.sq_sqrt hd_pos.le]
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    field_simp [hd_ne]
  have hrhs : Real.sqrt (∑ p : Fin d, (uniformTolerance Y epsDes p) ^ 2) =
      epsDes * batchFrobNorm Y := by
    simp only [uniformTolerance_apply]
    rw [hsum, Real.sqrt_sq (mul_nonneg hepsDes.le (batchFrobNorm_nonneg Y))]
  rwa [hrhs] at hbound

/-- Ratio form of the relative error bound for `ttIceUpdate`: for `0 < d`, `0 < epsDes`, and a
nonzero streamed batch `Y ≠ 0`, setting `uniformTolerance Y epsDes` ensures
`‖Y - Yhat‖_F / ‖Y‖_F ≤ epsDes`. -/
theorem ttIce_relative_error_div (hd : 0 < d) (A : AccumTT d n) {m : ℕ} {Y : BatchTensor n m}
    (hY : Y ≠ 0) {epsDes : ℝ} (hepsDes : 0 < epsDes) :
    batchFrobNorm
        (Y - (ttIceUpdate A Y (uniformTolerance Y epsDes)
          (uniformTolerance_nonneg Y hepsDes.le)).extractCols (Fin.natAdd A.numObs)) /
      batchFrobNorm Y ≤ epsDes :=
  (div_le_iff₀ (batchFrobNorm_pos_of_ne_zero hY)).mpr (ttIce_relative_error_bound hd A Y hepsDes)

/-- Batch error-preservation theorem for `ttIceUpdate`: if every previously compressed increment
`YOld ℓ` (stored at column indices `cols ℓ`) satisfies `‖YOld ℓ - Yhat_ℓ‖_F ≤ eps * ‖YOld ℓ‖_F`,
then after updating `A` with any new batch `YNew` and non-negative tolerances `epsVec`, the updated
accumulation still satisfies `‖YOld ℓ - Yhat'_ℓ‖_F ≤ eps * ‖YOld ℓ‖_F` at the embedded indices
`Fin.castAdd mNew ∘ cols ℓ`. -/
theorem ttIce_maintain_error_bound (A : AccumTT d n) {K : ℕ} {mOld : Fin K → ℕ}
    (YOld : (ℓ : Fin K) → BatchTensor n (mOld ℓ))
    (cols : (ℓ : Fin K) → Fin (mOld ℓ) → Fin A.numObs)
    {eps : ℝ}
    (hprev : ∀ ℓ : Fin K,
      batchFrobNorm (YOld ℓ - A.extractCols (cols ℓ)) ≤ eps * batchFrobNorm (YOld ℓ))
    {mNew : ℕ} (YNew : BatchTensor n mNew)
    (epsVec : Fin d → ℝ) (hepsVec : ∀ p : Fin d, 0 ≤ epsVec p) :
    ∀ ℓ : Fin K,
      batchFrobNorm
          (YOld ℓ - (ttIceUpdate A YNew epsVec hepsVec).extractCols (Fin.castAdd mNew ∘ cols ℓ)) ≤
        eps * batchFrobNorm (YOld ℓ) := by
  intro ℓ
  have heq : (ttIceUpdate A YNew epsVec hepsVec).extractCols (Fin.castAdd mNew ∘ cols ℓ) =
      A.extractCols (cols ℓ) := by
    funext i j
    have hold := congrFun (congrFun (ttIceUpdate_extractOld A YNew epsVec hepsVec) i) (cols ℓ j)
    have h1 := AccumTT.extractCols_apply (ttIceUpdate A YNew epsVec hepsVec)
      (Fin.castAdd mNew ∘ cols ℓ) i j
    have h2 := AccumTT.extractCols_apply A (cols ℓ) i j
    have h3 := AccumTT.extractCols_apply (ttIceUpdate A YNew epsVec hepsVec)
      (Fin.castAdd mNew) i (cols ℓ j)
    exact h1.trans (h3.symm.trans (hold.trans h2.symm))
  rw [heq]
  exact hprev ℓ

/-- Single-observation error-preservation theorem for `ttIceUpdate`: updating `A` preserves the
exact reconstruction and relative `Matrix.frobeniusNorm` error bound of every individual previously
compressed observation `j : Fin A.numObs`. -/
theorem ttIce_maintain_obs_error_bound (A : AccumTT d n)
    (YOld : Fin A.numObs → SpatialIdx n → ℝ) {eps : ℝ}
    (hprev : ∀ j : Fin A.numObs,
      Matrix.frobeniusNorm (YOld j - A.extractObs j) ≤ eps * Matrix.frobeniusNorm (YOld j))
    {mNew : ℕ} (YNew : BatchTensor n mNew)
    (epsVec : Fin d → ℝ) (hepsVec : ∀ p : Fin d, 0 ≤ epsVec p) :
    ∀ j : Fin A.numObs,
      Matrix.frobeniusNorm
          (YOld j - (ttIceUpdate A YNew epsVec hepsVec).extractObs (Fin.castAdd mNew j)) ≤
        eps * Matrix.frobeniusNorm (YOld j) := by
  intro j
  have heq : (ttIceUpdate A YNew epsVec hepsVec).extractObs (Fin.castAdd mNew j) =
      A.extractObs j := by
    funext i
    have hold := congrFun (congrFun (ttIceUpdate_extractOld A YNew epsVec hepsVec) i) j
    have h1 := AccumTT.extractObs_apply (ttIceUpdate A YNew epsVec hepsVec) (Fin.castAdd mNew j) i
    have h2 := AccumTT.extractObs_apply A j i
    have h3 := AccumTT.extractCols_apply (ttIceUpdate A YNew epsVec hepsVec) (Fin.castAdd mNew) i j
    exact h1.trans (h3.symm.trans (hold.trans h2.symm))
  rw [heq]
  exact hprev j

/-- Single-step accumulation squared-error bound: concatenating `X` with `Y` yields
`‖concatBatch X Y - Xhat'‖_F^2 ≤ ‖X - evalBatch A‖_F^2 + ∑ p, (eps p)^2`. -/
theorem ttIce_accum_error_sq_le (A : AccumTT d n) (X : BatchTensor n A.numObs)
    {m : ℕ} (Y : BatchTensor n m) (eps : Fin d → ℝ) (heps : ∀ p : Fin d, 0 ≤ eps p) :
    let A' := ttIceUpdate A Y eps heps
    let Xhat' : BatchTensor n (A.numObs + m) :=
      A'.extractCols (fun j : Fin (A.numObs + m) ↦ j)
    batchFrobNorm (concatBatch X Y - Xhat') ^ 2 ≤
      batchFrobNorm (X - A.evalBatch) ^ 2 + ∑ p : Fin d, (eps p) ^ 2 := by
  dsimp only
  let A' := ttIceUpdate A Y eps heps
  have hsplit :
      A'.extractCols (fun j : Fin (A.numObs + m) ↦ j) =
        concatBatch (A'.extractCols (Fin.castAdd m)) (A'.extractCols (Fin.natAdd A.numObs)) := by
    funext i j
    have h0 := AccumTT.extractCols_apply A' (fun q : Fin (A.numObs + m) ↦ q) i j
    rw [h0]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
    · rw [concatBatch_castAdd]
      exact (AccumTT.extractCols_apply A' (Fin.castAdd m) i a).symm
    · rw [concatBatch_natAdd]
      exact (AccumTT.extractCols_apply A' (Fin.natAdd A.numObs) i b).symm
  rw [hsplit, concatBatch_sub, batchFrobNorm_sq_concatBatch,
    ttIceUpdate_extractOld A Y eps heps]
  linarith [ttIceUpdate_extractNew_error_sq_le A Y eps heps]

end MainTheorems

/-! ### 2. Multi-batch online stream guarantees -/

section StreamGuarantees

variable {d : ℕ} {n : Fin d → ℕ}

/-- Total number of observations across the first `K` batches with batch sizes `m : Fin K → ℕ`. -/
@[expose] def streamTotalObs : (K : ℕ) → (Fin K → ℕ) → ℕ
  | 0, _ => 0
  | K + 1, m => streamTotalObs K (fun t ↦ m t.castSucc) + m (Fin.last K)

@[simp, grind =]
theorem streamTotalObs_zero (m : Fin 0 → ℕ) : streamTotalObs 0 m = 0 := rfl

@[simp, grind =]
theorem streamTotalObs_succ (K : ℕ) (m : Fin (K + 1) → ℕ) :
    streamTotalObs (K + 1) m = streamTotalObs K (fun t ↦ m t.castSucc) + m (Fin.last K) := rfl

/-- Starting column offset of batch `ℓ : Fin K` in the accumulated `(d + 1)`-mode tensor. -/
def streamOffset : {K : ℕ} → (m : Fin K → ℕ) → Fin K → ℕ
  | 0, _, ℓ => Fin.elim0 ℓ
  | K + 1, m, ℓ =>
      Fin.lastCases
        (streamTotalObs K (fun t ↦ m t.castSucc))
        (fun t ↦ streamOffset (fun s ↦ m s.castSucc) t)
        ℓ

@[simp]
theorem streamOffset_last (K : ℕ) (m : Fin (K + 1) → ℕ) :
    streamOffset m (Fin.last K) = streamTotalObs K (fun t ↦ m t.castSucc) := by
  simp [streamOffset]

@[simp]
theorem streamOffset_castSucc (K : ℕ) (m : Fin (K + 1) → ℕ) (t : Fin K) :
    streamOffset m t.castSucc = streamOffset (fun s ↦ m s.castSucc) t := by
  simp [streamOffset]

/-- Each batch offset plus its batch length fits inside `streamTotalObs K m`. -/
theorem streamOffset_add_le :
    ∀ {K : ℕ} (m : Fin K → ℕ) (ℓ : Fin K),
      streamOffset m ℓ + m ℓ ≤ streamTotalObs K m
  | 0, _, ℓ => Fin.elim0 ℓ
  | K + 1, m, ℓ => by
      refine Fin.lastCases ?_ (fun t ↦ ?_) ℓ
      · simp
      · simp only [streamOffset_castSucc, streamTotalObs_succ]
        exact le_trans (streamOffset_add_le (fun s ↦ m s.castSucc) t) (Nat.le_add_right _ _)

/-- Column embedding `Fin (m ℓ) → Fin (streamTotalObs K m)` locating batch `ℓ` inside the
accumulated tensor of a `K`-batch stream. -/
def streamBatchCols {K : ℕ} (m : Fin K → ℕ) (ℓ : Fin K) :
    Fin (m ℓ) → Fin (streamTotalObs K m) :=
  fun j ↦ ⟨streamOffset m ℓ + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
    (streamOffset_add_le m ℓ)⟩

@[simp]
theorem streamBatchCols_val {K : ℕ} (m : Fin K → ℕ) (ℓ : Fin K) (j : Fin (m ℓ)) :
    (streamBatchCols m ℓ j).1 = streamOffset m ℓ + j.1 := by rfl

/-- Exact accumulated ground-truth tensor formed by concatenating batches `Y 0, …, Y (K - 1)` along
the `(d + 1)`-th mode. -/
def streamAccumTensor :
    (K : ℕ) → (m : Fin K → ℕ) → ((t : Fin K) → BatchTensor n (m t)) →
      BatchTensor n (streamTotalObs K m)
  | 0, _, _ => fun _ j ↦ Fin.elim0 j
  | K + 1, m, Y =>
      concatBatch
        (streamAccumTensor K (fun t ↦ m t.castSucc) (fun t ↦ Y t.castSucc))
        (Y (Fin.last K))

@[simp]
theorem streamAccumTensor_succ (K : ℕ) (m : Fin (K + 1) → ℕ)
    (Y : (t : Fin (K + 1)) → BatchTensor n (m t)) :
    streamAccumTensor (K + 1) m Y =
      concatBatch
        (streamAccumTensor K (fun t ↦ m t.castSucc) (fun t ↦ Y t.castSucc))
        (Y (Fin.last K)) := by rfl

/-- Number of observations in `ttIceStream (ttIceZeroInit d n) K m Y eps heps` equals
`streamTotalObs K m`. -/
theorem ttIceStream_numObs (K : ℕ) (m : Fin K → ℕ)
    (Y : (t : Fin K) → BatchTensor n (m t))
    (eps : Fin K → Fin d → ℝ) (heps : ∀ t p, 0 ≤ eps t p) :
    (ttIceStream (ttIceZeroInit d n) K m Y eps heps).numObs = streamTotalObs K m := by
  induction K with
  | zero => rw [ttIceStream_zero]; rfl
  | succ K ih =>
      rw [ttIceStream_succ, ttIceUpdate_numObs, streamTotalObs_succ, ih]

/-- Online execution of `ttIceStream` from `ttIceZeroInit` over `K` batches using uniform relative
tolerance `epsDes > 0`. -/
noncomputable def ttIceUniformStream (K : ℕ) (m : Fin K → ℕ)
    (Y : (t : Fin K) → BatchTensor n (m t)) {epsDes : ℝ} (hepsDes : 0 < epsDes) :
    AccumTT d n :=
  ttIceStream (ttIceZeroInit d n) K m Y
    (fun t ↦ uniformTolerance (Y t) epsDes)
    (fun t p ↦ uniformTolerance_nonneg (Y t) hepsDes.le p)

/-- Definitional formula for `ttIceUniformStream`. -/
theorem ttIceUniformStream_def (K : ℕ) (m : Fin K → ℕ)
    (Y : (t : Fin K) → BatchTensor n (m t)) {epsDes : ℝ} (hepsDes : 0 < epsDes) :
    ttIceUniformStream K m Y hepsDes =
      ttIceStream (ttIceZeroInit d n) K m Y
        (fun t ↦ uniformTolerance (Y t) epsDes)
        (fun t p ↦ uniformTolerance_nonneg (Y t) hepsDes.le p) := by rfl

@[simp]
theorem ttIceUniformStream_zero (m : Fin 0 → ℕ)
    (Y : (t : Fin 0) → BatchTensor n (m t)) {epsDes : ℝ} (hepsDes : 0 < epsDes) :
    ttIceUniformStream 0 m Y hepsDes = ttIceZeroInit d n := by
  rw [ttIceUniformStream_def, ttIceStream_zero]

@[simp]
theorem ttIceUniformStream_succ (K : ℕ) (m : Fin (K + 1) → ℕ)
    (Y : (t : Fin (K + 1)) → BatchTensor n (m t)) {epsDes : ℝ} (hepsDes : 0 < epsDes) :
    ttIceUniformStream (K + 1) m Y hepsDes =
      ttIceUpdate
        (ttIceUniformStream K (fun t ↦ m t.castSucc) (fun t ↦ Y t.castSucc) hepsDes)
        (Y (Fin.last K))
        (uniformTolerance (Y (Fin.last K)) epsDes)
        (uniformTolerance_nonneg (Y (Fin.last K)) hepsDes.le) := by
  rw [ttIceUniformStream_def, ttIceStream_succ, ← ttIceUniformStream_def]

/-- Total accumulated observation count of `ttIceUniformStream` equals `streamTotalObs K m`. -/
theorem ttIceUniformStream_numObs (K : ℕ) (m : Fin K → ℕ)
    (Y : (t : Fin K) → BatchTensor n (m t)) {epsDes : ℝ} (hepsDes : 0 < epsDes) :
    (ttIceUniformStream K m Y hepsDes).numObs = streamTotalObs K m :=
  ttIceStream_numObs K m Y _ _

/-- Per-increment online stream guarantee: after compressing `K` batches `Y 0, …, Y (K - 1)` with
uniform relative error parameter `epsDes > 0` (`0 < d`), extracting any previously seen increment
`ℓ : Fin K` from the final accumulation satisfies `‖Y ℓ - Yhat_ℓ‖_F ≤ epsDes * ‖Y ℓ‖_F`. -/
theorem ttIceUniformStream_extract_error_le (hd : 0 < d) (K : ℕ) (m : Fin K → ℕ)
    (Y : (t : Fin K) → BatchTensor n (m t)) {epsDes : ℝ} (hepsDes : 0 < epsDes)
    (ℓ : Fin K) :
    let A := ttIceUniformStream K m Y hepsDes
    let cols : Fin (m ℓ) → Fin A.numObs :=
      fun j ↦ Fin.cast (ttIceUniformStream_numObs K m Y hepsDes).symm (streamBatchCols m ℓ j)
    batchFrobNorm (Y ℓ - A.extractCols cols) ≤ epsDes * batchFrobNorm (Y ℓ) := by
  induction K with
  | zero => exact Fin.elim0 ℓ
  | succ K ih =>
      refine Fin.lastCases ?_ (fun t ↦ ?_) ℓ
      · let Aprev := ttIceUniformStream K (fun s ↦ m s.castSucc) (fun s ↦ Y s.castSucc) hepsDes
        dsimp only
        have hcols_eq :
            (ttIceUniformStream (K + 1) m Y hepsDes).extractCols
              (fun j ↦ Fin.cast (ttIceUniformStream_numObs (K + 1) m Y hepsDes).symm
                (streamBatchCols m (Fin.last K) j)) =
            (ttIceUpdate Aprev (Y (Fin.last K))
              (uniformTolerance (Y (Fin.last K)) epsDes)
              (uniformTolerance_nonneg (Y (Fin.last K)) hepsDes.le)).extractCols
              (Fin.natAdd Aprev.numObs) := by
          funext i j
          have h1 := AccumTT.extractCols_apply (ttIceUniformStream (K + 1) m Y hepsDes)
            (fun q ↦ Fin.cast (ttIceUniformStream_numObs (K + 1) m Y hepsDes).symm
              (streamBatchCols m (Fin.last K) q)) i j
          have h2 := AccumTT.extractCols_apply
            (ttIceUpdate Aprev (Y (Fin.last K))
              (uniformTolerance (Y (Fin.last K)) epsDes)
              (uniformTolerance_nonneg (Y (Fin.last K)) hepsDes.le))
            (Fin.natAdd Aprev.numObs) i j
          refine h1.trans (Eq.trans ?_ h2.symm)
          have hstep := ttIceUniformStream_succ K m Y hepsDes
          have hval :
              (streamBatchCols m (Fin.last K) j).1 = Aprev.numObs + j.1 := by
            rw [streamBatchCols_val, streamOffset_last, ttIceUniformStream_numObs]
          have hfin :
              ∀ (A₁ A₂ : AccumTT d n) (hA : A₁ = A₂) (p₁ : Fin A₁.numObs) (p₂ : Fin A₂.numObs),
                p₁.1 = p₂.1 → A₁.evalBatch i p₁ = A₂.evalBatch i p₂ := by
            rintro A₁ _ rfl p₁ p₂ hp
            rw [Fin.ext hp]
          exact hfin _ _ hstep _ _ hval
        rw [hcols_eq]
        exact ttIce_relative_error_bound hd Aprev (Y (Fin.last K)) hepsDes
      · let Aprev := ttIceUniformStream K (fun s ↦ m s.castSucc) (fun s ↦ Y s.castSucc) hepsDes
        let prevCols : Fin (m t.castSucc) → Fin Aprev.numObs :=
          fun j ↦ Fin.cast (ttIceUniformStream_numObs K (fun s ↦ m s.castSucc)
            (fun s ↦ Y s.castSucc) hepsDes).symm
            (streamBatchCols (fun s ↦ m s.castSucc) t j)
        dsimp only
        have hcols_eq :
            (ttIceUniformStream (K + 1) m Y hepsDes).extractCols
              (fun j ↦ Fin.cast (ttIceUniformStream_numObs (K + 1) m Y hepsDes).symm
                (streamBatchCols m t.castSucc j)) =
            (ttIceUpdate Aprev (Y (Fin.last K))
              (uniformTolerance (Y (Fin.last K)) epsDes)
              (uniformTolerance_nonneg (Y (Fin.last K)) hepsDes.le)).extractCols
              (Fin.castAdd (m (Fin.last K)) ∘ prevCols) := by
          funext i j
          have h1 := AccumTT.extractCols_apply (ttIceUniformStream (K + 1) m Y hepsDes)
            (fun q ↦ Fin.cast (ttIceUniformStream_numObs (K + 1) m Y hepsDes).symm
              (streamBatchCols m t.castSucc q)) i j
          have h2 := AccumTT.extractCols_apply
            (ttIceUpdate Aprev (Y (Fin.last K))
              (uniformTolerance (Y (Fin.last K)) epsDes)
              (uniformTolerance_nonneg (Y (Fin.last K)) hepsDes.le))
            (Fin.castAdd (m (Fin.last K)) ∘ prevCols) i j
          refine h1.trans (Eq.trans ?_ h2.symm)
          have hstep := ttIceUniformStream_succ K m Y hepsDes
          have hfin :
              ∀ (A₁ A₂ : AccumTT d n) (hA : A₁ = A₂) (p₁ : Fin A₁.numObs) (p₂ : Fin A₂.numObs),
                p₁.1 = p₂.1 → A₁.evalBatch i p₁ = A₂.evalBatch i p₂ := by
            rintro A₁ _ rfl p₁ p₂ hp
            rw [Fin.ext hp]
          exact hfin _ _ hstep _ _ (by
            change (streamBatchCols m t.castSucc j).1 =
              (streamBatchCols (fun s ↦ m s.castSucc) t j).1
            simp)
        rw [hcols_eq]
        have hprev := ih (fun s ↦ m s.castSucc) (fun s ↦ Y s.castSucc) t
        exact ttIce_maintain_error_bound Aprev
          (K := 1) (mOld := fun _ ↦ m t.castSucc) (YOld := fun _ ↦ Y t.castSucc)
          (cols := fun _ ↦ prevCols)
          (eps := epsDes) (fun _ ↦ hprev)
          (Y (Fin.last K)) (uniformTolerance (Y (Fin.last K)) epsDes)
          (uniformTolerance_nonneg (Y (Fin.last K)) hepsDes.le) 0

/-- Full-accumulation online stream guarantee: after compressing `K` batches `Y 0, …, Y (K - 1)`
with uniform relative error parameter `epsDes > 0` (`0 < d`), the full approximate accumulation
tensor `Xhat` satisfies
`‖streamAccumTensor K m Y - Xhat‖_F ≤ epsDes * ‖streamAccumTensor K m Y‖_F`. -/
theorem ttIceUniformStream_accum_error_le (hd : 0 < d) (K : ℕ) (m : Fin K → ℕ)
    (Y : (t : Fin K) → BatchTensor n (m t)) {epsDes : ℝ} (hepsDes : 0 < epsDes) :
    let A := ttIceUniformStream K m Y hepsDes
    let Xhat : BatchTensor n (streamTotalObs K m) :=
      A.extractCols (fun j ↦ Fin.cast (ttIceUniformStream_numObs K m Y hepsDes).symm j)
    batchFrobNorm (streamAccumTensor K m Y - Xhat) ≤
      epsDes * batchFrobNorm (streamAccumTensor K m Y) := by
  have hsq : ∀ (K : ℕ) (m : Fin K → ℕ) (Y : (t : Fin K) → BatchTensor n (m t)),
      batchFrobNorm
          (streamAccumTensor K m Y -
            (ttIceUniformStream K m Y hepsDes).extractCols
              (fun j ↦ Fin.cast (ttIceUniformStream_numObs K m Y hepsDes).symm j)) ^ 2 ≤
        epsDes ^ 2 * batchFrobNorm (streamAccumTensor K m Y) ^ 2 := by
    intro K
    induction K with
    | zero =>
        intro m Y
        have h0 : streamAccumTensor 0 m Y -
            (ttIceUniformStream 0 m Y hepsDes).extractCols
              (fun j ↦ Fin.cast (ttIceUniformStream_numObs 0 m Y hepsDes).symm j) = 0 := by
          funext i j; exact Fin.elim0 j
        rw [h0, batchFrobNorm_zero, zero_pow two_ne_zero]
        exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    | succ K ih =>
        intro m Y
        let Aprev := ttIceUniformStream K (fun s ↦ m s.castSucc) (fun s ↦ Y s.castSucc) hepsDes
        let Aupd := ttIceUpdate Aprev (Y (Fin.last K))
          (uniformTolerance (Y (Fin.last K)) epsDes)
          (uniformTolerance_nonneg (Y (Fin.last K)) hepsDes.le)
        let Xprev := streamAccumTensor K (fun s ↦ m s.castSucc) (fun s ↦ Y s.castSucc)
        let XprevHat : BatchTensor n (streamTotalObs K (fun s ↦ m s.castSucc)) :=
          Aprev.extractCols
            (fun j ↦ Fin.cast (ttIceUniformStream_numObs K (fun s ↦ m s.castSucc)
              (fun s ↦ Y s.castSucc) hepsDes).symm j)
        let YlastHat : BatchTensor n (m (Fin.last K)) :=
          Aupd.extractCols (Fin.natAdd Aprev.numObs)
        have hfin :
            ∀ (i : SpatialIdx n) (A₁ A₂ : AccumTT d n) (_ : A₁ = A₂)
              (p₁ : Fin A₁.numObs) (p₂ : Fin A₂.numObs),
              p₁.1 = p₂.1 → A₁.evalBatch i p₁ = A₂.evalBatch i p₂ := by
          rintro i A₁ _ rfl p₁ p₂ hp
          rw [Fin.ext hp]
        have hcur_eq :
            (ttIceUniformStream (K + 1) m Y hepsDes).extractCols
              (fun j ↦ Fin.cast (ttIceUniformStream_numObs (K + 1) m Y hepsDes).symm j) =
              concatBatch XprevHat YlastHat := by
          funext i j
          have h1 := AccumTT.extractCols_apply (ttIceUniformStream (K + 1) m Y hepsDes)
            (fun q ↦ Fin.cast (ttIceUniformStream_numObs (K + 1) m Y hepsDes).symm q) i j
          rw [h1]
          refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
          · rw [concatBatch_castAdd]
            have hstep := ttIceUniformStream_succ K m Y hepsDes
            let a' : Fin Aprev.numObs :=
              Fin.cast (ttIceUniformStream_numObs K (fun s ↦ m s.castSucc)
                (fun s ↦ Y s.castSucc) hepsDes).symm a
            have heval : (ttIceUniformStream (K + 1) m Y hepsDes).evalBatch i
                (Fin.cast (ttIceUniformStream_numObs (K + 1) m Y hepsDes).symm
                  (Fin.castAdd (m (Fin.last K)) a)) =
                Aupd.evalBatch i (Fin.castAdd (m (Fin.last K)) a') :=
              hfin i _ _ hstep _ _ rfl
            rw [heval]
            have hold := congrFun (congrFun (ttIceUpdate_extractOld Aprev (Y (Fin.last K))
              (uniformTolerance (Y (Fin.last K)) epsDes)
              (uniformTolerance_nonneg (Y (Fin.last K)) hepsDes.le)) i) a'
            have h2 := AccumTT.extractCols_apply Aupd (Fin.castAdd (m (Fin.last K))) i a'
            have h3 := AccumTT.extractCols_apply Aprev
              (fun q ↦ Fin.cast (ttIceUniformStream_numObs K (fun s ↦ m s.castSucc)
                (fun s ↦ Y s.castSucc) hepsDes).symm q) i a
            exact h2.symm.trans (hold.trans h3.symm)
          · rw [concatBatch_natAdd]
            have hstep := ttIceUniformStream_succ K m Y hepsDes
            have heval : (ttIceUniformStream (K + 1) m Y hepsDes).evalBatch i
                (Fin.cast (ttIceUniformStream_numObs (K + 1) m Y hepsDes).symm
                  (Fin.natAdd (streamTotalObs K (fun s ↦ m s.castSucc)) b)) =
                Aupd.evalBatch i (Fin.natAdd Aprev.numObs b) :=
              hfin i _ _ hstep _ _ (by
                change (Fin.natAdd (streamTotalObs K (fun s ↦ m s.castSucc)) b).1 =
                  Aprev.numObs + b.1
                rw [Fin.val_natAdd, ttIceUniformStream_numObs])
            exact heval.trans (AccumTT.extractCols_apply Aupd (Fin.natAdd Aprev.numObs) i b).symm
        have hsub_eq :
            streamAccumTensor (K + 1) m Y -
              (ttIceUniformStream (K + 1) m Y hepsDes).extractCols
                (fun j ↦ Fin.cast (ttIceUniformStream_numObs (K + 1) m Y hepsDes).symm j) =
              concatBatch (Xprev - XprevHat) (Y (Fin.last K) - YlastHat) := by
          rw [streamAccumTensor_succ, hcur_eq]
          exact concatBatch_sub Xprev XprevHat (Y (Fin.last K)) YlastHat
        have hnorm_lhs :
            batchFrobNorm
                (streamAccumTensor (K + 1) m Y -
                  (ttIceUniformStream (K + 1) m Y hepsDes).extractCols
                    (fun j ↦ Fin.cast (ttIceUniformStream_numObs (K + 1) m Y hepsDes).symm j)) ^ 2 =
              batchFrobNorm (Xprev - XprevHat) ^ 2 +
                batchFrobNorm (Y (Fin.last K) - YlastHat) ^ 2 := by
          rw [hsub_eq]
          exact batchFrobNorm_sq_concatBatch (Xprev - XprevHat) (Y (Fin.last K) - YlastHat)
        have hnorm_rhs :
            batchFrobNorm (streamAccumTensor (K + 1) m Y) ^ 2 =
              batchFrobNorm Xprev ^ 2 + batchFrobNorm (Y (Fin.last K)) ^ 2 := by
          rw [streamAccumTensor_succ]
          exact batchFrobNorm_sq_concatBatch Xprev (Y (Fin.last K))
        rw [hnorm_lhs, hnorm_rhs]
        have hih := ih (fun s ↦ m s.castSucc) (fun s ↦ Y s.castSucc)
        have hlast := ttIce_relative_error_bound hd Aprev (Y (Fin.last K)) hepsDes
        have hlast_sq :
            batchFrobNorm (Y (Fin.last K) - YlastHat) ^ 2 ≤
              epsDes ^ 2 * batchFrobNorm (Y (Fin.last K)) ^ 2 := by
          have h := pow_le_pow_left₀ (batchFrobNorm_nonneg _) hlast 2
          rwa [mul_pow] at h
        linarith
  dsimp only
  have hcur := hsq K m Y
  calc batchFrobNorm
        (streamAccumTensor K m Y -
          (ttIceUniformStream K m Y hepsDes).extractCols
            (fun j ↦ Fin.cast (ttIceUniformStream_numObs K m Y hepsDes).symm j))
      = Real.sqrt (batchFrobNorm
          (streamAccumTensor K m Y -
            (ttIceUniformStream K m Y hepsDes).extractCols
              (fun j ↦ Fin.cast (ttIceUniformStream_numObs K m Y hepsDes).symm j)) ^ 2) :=
        (Real.sqrt_sq (batchFrobNorm_nonneg _)).symm
    _ ≤ Real.sqrt (epsDes ^ 2 * batchFrobNorm (streamAccumTensor K m Y) ^ 2) :=
        Real.sqrt_le_sqrt hcur
    _ = epsDes * batchFrobNorm (streamAccumTensor K m Y) := by
        rw [← mul_pow, Real.sqrt_sq (mul_nonneg hepsDes.le (batchFrobNorm_nonneg _))]

/-- Canonical `TensorTrain.TTDecomposition` and `Matrix.frobeniusNorm` form of the full-accumulation
online stream guarantee: the `(d + 1)`-mode tensor evaluated by
`(ttIceUniformStream K m Y hepsDes).toTTDecomposition.eval` approximates the ground-truth
accumulated stream tensor within relative `Matrix.frobeniusNorm` tolerance `epsDes`. -/
theorem ttIceUniformStream_toTTDecomposition_error_le (hd : 0 < d) (K : ℕ) (m : Fin K → ℕ)
    (Y : (t : Fin K) → BatchTensor n (m t)) {epsDes : ℝ} (hepsDes : 0 < epsDes) :
    let A := ttIceUniformStream K m Y hepsDes
    let X : BatchTensor n A.numObs :=
      fun i j ↦ streamAccumTensor K m Y i
        (Fin.cast (ttIceUniformStream_numObs K m Y hepsDes) j)
    Matrix.frobeniusNorm (batchToTensor X - A.toTTDecomposition.eval) ≤
      epsDes * Matrix.frobeniusNorm (batchToTensor X) := by
  intro A X
  rw [AccumTT.toTTDecomposition_frobeniusNorm_sub A X, ← batchFrobNorm_eq_frobeniusNorm X]
  have hacc := ttIceUniformStream_accum_error_le hd K m Y hepsDes
  let e : Fin A.numObs ≃ Fin (streamTotalObs K m) :=
    finCongr (ttIceUniformStream_numObs K m Y hepsDes)
  have hnormX : batchFrobNorm X = batchFrobNorm (streamAccumTensor K m Y) := by
    refine (sq_eq_sq₀ (batchFrobNorm_nonneg _) (batchFrobNorm_nonneg _)).mp ?_
    rw [batchFrobNorm_sq, batchFrobNorm_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact e.sum_comp (fun j ↦ (streamAccumTensor K m Y i j) ^ 2)
  let cols : Fin (streamTotalObs K m) → Fin A.numObs :=
    fun q ↦ Fin.cast (ttIceUniformStream_numObs K m Y hepsDes).symm q
  have hnormDiff :
      batchFrobNorm (X - A.evalBatch) =
        batchFrobNorm (streamAccumTensor K m Y - A.extractCols cols) := by
    refine (sq_eq_sq₀ (batchFrobNorm_nonneg _) (batchFrobNorm_nonneg _)).mp ?_
    rw [batchFrobNorm_sq, batchFrobNorm_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
      (e.sum_comp (fun k ↦ ((streamAccumTensor K m Y - A.extractCols cols) i k) ^ 2))
    dsimp only [Pi.sub_apply, X]
    have hex : A.extractCols cols i (e j) = A.evalBatch i j := by
      rw [AccumTT.extractCols_apply]
      congr 1
    have hej : Fin.cast (ttIceUniformStream_numObs K m Y hepsDes) j = e j := Fin.ext rfl
    rw [hex, hej]
  rw [hnormDiff, hnormX]
  exact hacc

end StreamGuarantees

/-! ### 3. Evaluation metrics and intended-domain non-vacuity check -/

section EvaluationMetrics

variable {d : ℕ} {n : Fin d → ℕ}

/-- Total number of scalar entries `(∏ p : Fin d, n p) * numObs` in the full `(d + 1)`-mode
accumulation tensor. -/
def fullTensorSize (n : Fin d → ℕ) (numObs : ℕ) : ℕ :=
  (∏ p : Fin d, n p) * numObs

/-- Definitional formula for `fullTensorSize`. -/
theorem fullTensorSize_def (n : Fin d → ℕ) (numObs : ℕ) :
    fullTensorSize n numObs = (∏ p : Fin d, n p) * numObs := by rfl

/-- Explicit sum formula for `TensorTrain.storageCount` on an accumulation tensor train
`A : AccumTT d n`:
`storageCount (d + 1) (batchDim n A.numObs) A.fullRank = ∑_{p < d} r_p n_p r_{p+1} + r_d * numObs`.
-/
theorem storageCount_accumTT (A : AccumTT d n) :
    TensorTrain.storageCount (d + 1) (batchDim n A.numObs) A.fullRank =
      (∑ p : Fin d, A.rank p.castSucc * n p * A.rank p.succ) +
        A.rank (Fin.last d) * A.numObs := by
  rw [TensorTrain.storageCount_def, Fin.sum_univ_castSucc]
  simp only [AccumTT.fullRank_castSucc, batchDim_castSucc, batchDim_last]
  have hlast : (Fin.last d).succ = Fin.last (d + 1) := Fin.ext rfl
  rw [hlast, AccumTT.fullRank_last, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hs : p.castSucc.succ = p.succ.castSucc := Fin.ext rfl
  rw [hs, AccumTT.fullRank_castSucc]

/-- Compression ratio `(∏_{i=1}^{d+1} n_i) / storageCount` of an accumulation `A : AccumTT d n`,
defined directly on canonical `TensorTrain.storageCount`. -/
noncomputable def compressionRatio (A : AccumTT d n) : ℝ :=
  (fullTensorSize n A.numObs : ℝ) /
    (TensorTrain.storageCount (d + 1) (batchDim n A.numObs) A.fullRank : ℝ)

/-- Definitional formula for `compressionRatio`. -/
theorem compressionRatio_def (A : AccumTT d n) :
    compressionRatio A =
      (fullTensorSize n A.numObs : ℝ) /
        (TensorTrain.storageCount (d + 1) (batchDim n A.numObs) A.fullRank : ℝ) := by rfl

/-- Strict positivity of `compressionRatio A` whenever all spatial dimensions, the observation
count, and the final bond rank are positive. -/
theorem compressionRatio_pos (A : AccumTT d n) (hn : ∀ p : Fin d, 0 < n p)
    (hobs : 0 < A.numObs) (hr : 0 < A.rank (Fin.last d)) :
    0 < compressionRatio A := by
  rw [compressionRatio_def]
  have hnum : 0 < fullTensorSize n A.numObs := by
    rw [fullTensorSize_def]
    exact Nat.mul_pos (Finset.prod_pos fun p _ ↦ hn p) hobs
  have hden : 0 < TensorTrain.storageCount (d + 1) (batchDim n A.numObs) A.fullRank := by
    rw [storageCount_accumTT]
    exact Nat.add_pos_right _ (Nat.mul_pos hr hobs)
  exact div_pos (Nat.cast_pos.mpr hnum) (Nat.cast_pos.mpr hden)

/-- Relative reconstruction error `‖X - Xhat‖_F / ‖X‖_F` of an approximation `Xhat` to `X`. -/
noncomputable def relativeReconError {m : ℕ} (X Xhat : BatchTensor n m) : ℝ :=
  batchFrobNorm (X - Xhat) / batchFrobNorm X

/-- Definitional formula for `relativeReconError`. -/
theorem relativeReconError_def {m : ℕ} (X Xhat : BatchTensor n m) :
    relativeReconError X Xhat = batchFrobNorm (X - Xhat) / batchFrobNorm X := by rfl

/-- Relative reconstruction error is non-negative. -/
theorem relativeReconError_nonneg {m : ℕ} (X Xhat : BatchTensor n m) :
    0 ≤ relativeReconError X Xhat := by
  rw [relativeReconError_def]
  exact div_nonneg (batchFrobNorm_nonneg _) (batchFrobNorm_nonneg _)

/-- Relative prediction error `‖Y - A.projectApprox Y‖_F / ‖Y‖_F` on unseen batch data `Y`
evaluated by projecting onto the first `d` spatial cores of `A`. -/
noncomputable def relativePredError (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) : ℝ :=
  relativeReconError Y (A.projectApprox Y)

/-- Definitional formula for `relativePredError`. -/
theorem relativePredError_def (A : AccumTT d n) {m : ℕ} (Y : BatchTensor n m) :
    relativePredError A Y = relativeReconError Y (A.projectApprox Y) := by rfl

/-- Concrete non-degenerate `2 × 2 × 2` accumulation and nonzero `2`-observation batch verifying
that all hypotheses of the error, relative-tolerance, and error-preservation theorems are jointly
satisfiable on intended-domain carriers with positive compression ratio. -/
theorem exists_nondegenerate_ttIceUpdate :
    ∃ (n : Fin 2 → ℕ) (A : AccumTT 2 n) (Y : BatchTensor n 2),
      n = (fun _ ↦ 2) ∧
      A.numObs = 1 ∧
      A.rank (Fin.last 2) = 1 ∧
      Y ≠ 0 ∧
      let epsDes : ℝ := 1 / 10
      let hepsDes : 0 < epsDes := by norm_num
      let A' := ttIceUpdate A Y (uniformTolerance Y epsDes)
        (uniformTolerance_nonneg Y hepsDes.le)
      A'.numObs = 3 ∧
      0 < compressionRatio A' ∧
      A'.extractCols (Fin.castAdd 2) = A.evalBatch ∧
      relativeReconError Y (A'.extractCols (Fin.natAdd A.numObs)) ≤ epsDes := by
  let n : Fin 2 → ℕ := fun _ ↦ 2
  let u0 : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ :=
    Matrix.of fun ⟨_, i⟩ _ ↦ if i.1 = 0 then 1 else 0
  have hu0 : u0.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    fin_cases a; fin_cases b
    simp [u0, Matrix.mul_apply, Fintype.sum_prod_type]
  let A : AccumTT 2 n :=
    { numObs := 1
      rank := fun _ ↦ 1
      rank_zero := rfl
      coreU := fun _ ↦ u0
      coreU_orth := fun _ ↦ hu0
      lastCore := Matrix.of fun _ _ ↦ 3 }
  let Y : BatchTensor n 2 := fun i j ↦
    if (i 0).1 = 1 ∧ (i 1).1 = 1 ∧ j.1 = 0 then 2
    else if (i 0).1 = 0 ∧ (i 1).1 = 1 ∧ j.1 = 1 then 1
    else 0
  have hY : Y ≠ 0 := by
    intro h
    have hval := congrFun (congrFun h (fun _ ↦ (1 : Fin 2))) (0 : Fin 2)
    norm_num [Y] at hval
  let epsDes : ℝ := 1 / 10
  have hepsDes : 0 < epsDes := by norm_num
  let A' := ttIceUpdate A Y (uniformTolerance Y epsDes) (uniformTolerance_nonneg Y hepsDes.le)
  have hobs : 0 < A'.numObs := by
    change 0 < 1 + 2
    norm_num
  have hcr : 0 < compressionRatio A' := by
    refine compressionRatio_pos A' (fun _ ↦ by norm_num [n]) hobs ?_
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one
      (ttIceUpdate_rank_ge A Y _ _ (Fin.last 2))
  refine ⟨n, A, Y, rfl, rfl, rfl, hY, rfl, hcr,
    ttIceUpdate_extractOld A Y _ _, ?_⟩
  rw [relativeReconError_def]
  exact ttIce_relative_error_div (by omega) A hY hepsDes

end EvaluationMetrics

end Papers.arxiv_2211_12487
