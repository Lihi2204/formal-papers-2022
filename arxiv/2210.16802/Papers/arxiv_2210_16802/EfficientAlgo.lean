module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenglun Yi, Mattia Zorzi, "Robust
   fixed-lag smoothing under model perturbations", arXiv:2210.16802v1,
   https://arxiv.org/abs/2210.16802. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2210_16802.Model

/-!
# Efficient Block Implementation of the Robust Fixed-Lag Smoother

This module formalizes Section 4 (`\label{sec_4}`, excluding Proposition 1) and the initial-
condition invariance of Eq. from Shenglun Yi and Mattia Zorzi, *Robust
fixed-lag smoothing under model perturbations* (`arXiv:2210.16802v1`), proved entirely under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_16802.kalmanFilterGain`, `Papers.arxiv_2210_16802.posteriorCov`,
  `Papers.arxiv_2210_16802.nominalGain_eq_augA_mul_kalmanFilterGain`,
  `Papers.arxiv_2210_16802.posDef_posteriorCov`,
  `Papers.arxiv_2210_16802.nominalRiccatiCov_eq_augA_posteriorCov`: two-stage measurement and
  prediction decomposition of the Riccati iteration (Eqs. `\ref{cond1}`–`\ref{cond3}`), wired onto
  `ProbabilityTheory.kalmanFilterGain` and `ProbabilityTheory.kalmanMeasUpdateCov`.
* `Papers.arxiv_2210_16802.rowBlock_kalmanFilterGain`,
  `Papers.arxiv_2210_16802.rowBlock_kalmanFilterGain_eq_mul_inv_mul_zero`,
  `Papers.arxiv_2210_16802.blockOf_posteriorCov`,
  `Papers.arxiv_2210_16802.blockOf_nominalRiccatiCov_zero_zero`,
  `Papers.arxiv_2210_16802.blockOf_nominalRiccatiCov_succ_zero`,
  `Papers.arxiv_2210_16802.blockOf_nominalRiccatiCov_succ_succ`: `n × n` block equations
  underlying Steps 3–18 of Algorithm 2.
* `Papers.arxiv_2210_16802.woodburyPerturbCov`,
  `Papers.arxiv_2210_16802.inv_inv_sub_smul_augH_eq_woodbury`,
  `Papers.arxiv_2210_16802.blockOf_woodburyPerturbCov_of_ne_zero`: Woodbury covariance update
  and its `n × n` block equations (Steps 21–27 of Algorithm 2).
* `Papers.arxiv_2210_16802.kalmanFilterStep`,
  `Papers.arxiv_2210_16802.blockVec_kalmanFilterStep_succ`,
  `Papers.arxiv_2210_16802.augH_fullRflsMean_eq_sum_Icc`: filtered state recursion
  (Eqs. `\ref{triangolo}`–`\ref{trapezio}`) and exact telescoping derivation of Step 31
  (`\ref{sstep_33}`).
* `Papers.arxiv_2210_16802.EfficientRflsState` (imported from `Defs.lean`),
  `Papers.arxiv_2210_16802.efficientRflsStep`,
  `Papers.arxiv_2210_16802.efficientRflsRun`, `Papers.arxiv_2210_16802.efficientRflsEstimate`,
  `Papers.arxiv_2210_16802.ofBlocks_efficientRflsRun_V`,
  `Papers.arxiv_2210_16802.efficientRflsEstimate_eq_augH_fullRflsMean`: concrete Algorithm 2
  implementation and multi-step equivalence with the full `(L + 1)n`-dimensional recursion.
* `Papers.arxiv_2210_16802.initBlockDiagCov`, `Papers.arxiv_2210_16802.posDef_initBlockDiagCov`,
  `Papers.arxiv_2210_16802.augH_fullRflsMean_eq_of_init_eq`: Algorithm 2 Step 1 initialization
  and complete invariance of smoothed estimates for `t ≥ L - 1` to the arbitrary lower blocks in
  Eq. (`\ref{set_init}`).

## Source correspondence

* `\label{set_init}` (`Final-FI-D-21-01970.tex:211-213`) and Algorithm 2 Step 1 (line 680):
  `initBlockDiagCov`, `posDef_initBlockDiagCov`, `augH_fullRflsMean_eq_of_init_eq`.
* `\label{cond1}`–`\label{cond3}` (`Final-FI-D-21-01970.tex:599-604`, line 619):
  `kalmanFilterGain`, `posteriorCov`, `nominalGain_eq_augA_mul_kalmanFilterGain`,
  `nominalRiccatiCov_eq_augA_posteriorCov`.
* Woodbury update (`Final-FI-D-21-01970.tex:655-660`): `woodburyPerturbCov`,
  `inv_inv_sub_smul_augH_eq_woodbury`, `blockOf_woodburyPerturbCov_of_ne_zero`.
* `\label{triangolo}`, `\label{trapezio}`
  (`Final-FI-D-21-01970.tex:661-668`): `kalmanFilterStep`, `blockVec_kalmanFilterStep_zero`,
  `blockVec_kalmanFilterStep_succ`, `blockVec_kalmanFilterStep_succ_eq_mul_inv`.
* Algorithm 2 (`\label{efficent}`, `Final-FI-D-21-01970.tex:671-714`):
  `EfficientRflsState` (from `Defs.lean`), `efficientRflsStep`, `efficientRflsRun`,
  `efficientRflsEstimate`, `ofBlocks_efficientRflsRun_V`,
  `efficientRflsEstimate_eq_augH_fullRflsMean`.

## Formalization notes

Minor notation typos in intermediate Section 4 displays (transposed trailing `H̃ᵀ` for `H̃` on
line 658, subscript `V_t` for `V_{t+1}` on line 666, and `R` for `D Dᵀ` in Step 7) are normalized
to their mathematically consistent forms; all Algorithm 2 recursions are exact.
-/

public section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2210_16802

private lemma transpose_inv_of_transpose_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : Aᵀ = A) : (A⁻¹)ᵀ = A⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, hA]

/-! ### 0. Row-Block Extraction, Principal Diagonal Blocks, and Block-Diagonal Initialization -/

/-- Extract the `j`-th `n × m` row block of an augmented-by-observation matrix. -/
def rowBlock {L n m : ℕ} (K : Matrix (AugIdx L n) (Fin m) ℝ)
    (j : Fin (L + 1)) : Matrix (Fin n) (Fin m) ℝ :=
  fun a i ↦ K (j, a) i

/-- Defining equation for `rowBlock`. -/
theorem rowBlock_def {L n m : ℕ} (K : Matrix (AugIdx L n) (Fin m) ℝ) (j : Fin (L + 1)) :
    rowBlock K j = fun a i ↦ K (j, a) i := by rfl

/-- Entrywise evaluation of `rowBlock`. -/
@[simp]
theorem rowBlock_apply {L n m : ℕ} (K : Matrix (AugIdx L n) (Fin m) ℝ) (j : Fin (L + 1))
    (a : Fin n) (i : Fin m) : rowBlock K j a i = K (j, a) i := by rfl

/-- Blockwise addition on augmented vectors. -/
@[simp]
theorem blockVec_add {L n : ℕ} (u v : AugIdx L n → ℝ) (j : Fin (L + 1)) :
    blockVec (u + v) j = blockVec u j + blockVec v j := by
  ext a
  simp [blockVec_apply]

/-- Block `j` of `K *ᵥ u` equals `rowBlock K j *ᵥ u`. -/
@[simp]
theorem blockVec_mulVec {L n m : ℕ} (K : Matrix (AugIdx L n) (Fin m) ℝ) (u : Fin m → ℝ)
    (j : Fin (L + 1)) : blockVec (K *ᵥ u) j = rowBlock K j *ᵥ u := by
  ext a
  simp only [blockVec_apply, Matrix.mulVec, dotProduct, rowBlock_apply]

/-- Action of `augC` on an augmented vector depends only on block `0`. -/
@[simp]
theorem augC_mulVec {n m : ℕ} (L : ℕ) (C : Matrix (Fin m) (Fin n) ℝ) (v : AugIdx L n → ℝ) :
    augC L C *ᵥ v = C *ᵥ blockVec v 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, augC_apply, blockVec_apply]
  rw [Finset.sum_eq_single (0 : Fin (L + 1))]
  · simp
  · intro k _ hk
    have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp [hk0]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every diagonal `n × n` block of a positive definite augmented matrix is positive definite. -/
theorem posDef_blockOf_diag {L n : ℕ} {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef)
    (j : Fin (L + 1)) : (blockOf V j j).PosDef := by
  have heq : blockOf V j j = V.submatrix (fun a ↦ (j, a)) (fun b ↦ (j, b)) := by
    ext a b
    simp [blockOf_apply]
  rw [heq]
  exact hV.submatrix (fun _ _ h ↦ (Prod.mk.inj h).2)

private lemma mul_augH_transpose_apply {L n : ℕ} (P : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (j : Fin (L + 1)) (a c : Fin n) :
    (P * (augH L n)ᵀ) (j, a) c = blockOf P j (Fin.last L) a c := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, augH_apply, blockOf_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (Fin.last L)]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma augH_mul_apply {L n : ℕ} (P : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (c : Fin n) (k : Fin (L + 1)) (b : Fin n) :
    (augH L n * P) c (k, b) = blockOf P (Fin.last L) k c b := by
  simp only [Matrix.mul_apply, augH_apply, blockOf_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (Fin.last L)]
  · simp
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Block-diagonal initial augmented covariance matrix (Algorithm 2 Step 1, Eq. `\ref{set_init}`):
places `V₀ j` in diagonal block `(j, j)` and `0` in all off-diagonal blocks. -/
def initBlockDiagCov {L n : ℕ} (V₀ : Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (AugIdx L n) (AugIdx L n) ℝ :=
  ofBlocks fun j k ↦ if j = k then V₀ j else 0

/-- Defining equation for `initBlockDiagCov`. -/
theorem initBlockDiagCov_def {L n : ℕ} (V₀ : Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) :
    initBlockDiagCov V₀ = ofBlocks fun j k ↦ if j = k then V₀ j else 0 := by rfl

/-- Block extraction on `initBlockDiagCov`. -/
@[simp]
theorem blockOf_initBlockDiagCov {L n : ℕ} (V₀ : Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ)
    (j k : Fin (L + 1)) :
    blockOf (initBlockDiagCov V₀) j k = if j = k then V₀ j else 0 := by
  rw [initBlockDiagCov_def, blockOf_ofBlocks]

/-- Algorithm 2 Step 1 yields a positive definite augmented covariance whenever every diagonal
block `V₀ j` is positive definite. -/
theorem posDef_initBlockDiagCov {L n : ℕ} {V₀ : Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hV₀ : ∀ j, (V₀ j).PosDef) : (initBlockDiagCov V₀).PosDef := by
  have hHerm : (initBlockDiagCov V₀).IsHermitian := by
    ext ⟨j, a⟩ ⟨k, b⟩
    simp only [Matrix.conjTranspose_apply, star_trivial, initBlockDiagCov, ofBlocks_apply]
    by_cases hjk : j = k
    · subst hjk
      simpa using (hV₀ j).isHermitian.apply a b
    · have hkj : k ≠ j := Ne.symm hjk
      simp [hjk, hkj]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  have hquad : star v ⬝ᵥ initBlockDiagCov V₀ *ᵥ v =
      ∑ j : Fin (L + 1), star (blockVec v j) ⬝ᵥ V₀ j *ᵥ blockVec v j := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, initBlockDiagCov,
      ofBlocks_apply, blockVec_apply]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      have hjk : j ≠ k := Ne.symm hkj
      simp [hjk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hquad]
  have hex : ∃ j : Fin (L + 1), blockVec v j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv
    funext ⟨j, a⟩
    simpa [blockVec_apply] using congrFun (hall j) a
  rcases hex with ⟨j₀, hj₀⟩
  exact Finset.sum_pos' (fun j _ ↦ (hV₀ j).posSemidef.dotProduct_mulVec_nonneg (blockVec v j))
    ⟨j₀, Finset.mem_univ j₀, (hV₀ j₀).dotProduct_mulVec_pos hj₀⟩

/-! ### 1. Two-Stage Measurement–Prediction Decomposition (Eqs. `\ref{cond1}`–`\ref{cond3}`) -/

/-- Kalman filter gain `L̃_t = Ṽ_t C̃ᵀ (C̃ Ṽ_t C̃ᵀ + D̃ D̃ᵀ)⁻¹` (Eq. `\ref{cond1}`). -/
noncomputable def kalmanFilterGain {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) : Matrix (AugIdx L n) (Fin m) ℝ :=
  ProbabilityTheory.kalmanFilterGain (augC L M.C) (augD M.D * (augD M.D)ᵀ) V

/-- Defining equation for `kalmanFilterGain`. -/
theorem kalmanFilterGain_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    kalmanFilterGain M L V = V * (augC L M.C)ᵀ * (innovCov M L V)⁻¹ := by
  simp only [kalmanFilterGain, ProbabilityTheory.kalmanFilterGain_def, innovCov_def]

/-- Predictor gain factors as `G̃_t = Ã L̃_t` (Section 4, line 619). -/
theorem nominalGain_eq_augA_mul_kalmanFilterGain {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    nominalGain M L V = augA L M.A * kalmanFilterGain M L V := by
  rw [nominalGain_def, kalmanFilterGain_def]
  simp only [Matrix.mul_assoc]

/-- Filtered error covariance `P̃_{t|t} = (I - L̃_t C̃) Ṽ_t` (Eq. `\ref{cond2}`). -/
noncomputable def posteriorCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) : Matrix (AugIdx L n) (AugIdx L n) ℝ :=
  ProbabilityTheory.kalmanMeasUpdateCov (augC L M.C) (augD M.D * (augD M.D)ᵀ) V

/-- Defining equation for `posteriorCov`. -/
theorem posteriorCov_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    posteriorCov M L V = (1 - kalmanFilterGain M L V * augC L M.C) * V :=
  ProbabilityTheory.kalmanMeasUpdateCov_def (augC L M.C) (augD M.D * (augD M.D)ᵀ) V

/-- Expanded form `P̃_{t|t} = Ṽ_t - Ṽ_t C̃ᵀ S_t⁻¹ C̃ Ṽ_t`. -/
theorem posteriorCov_eq_sub {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    posteriorCov M L V =
      V - V * (augC L M.C)ᵀ * (innovCov M L V)⁻¹ * augC L M.C * V := by
  rw [posteriorCov, ProbabilityTheory.kalmanMeasUpdateCov_eq_sub,
    ProbabilityTheory.kalmanFilterGain_def, innovCov_def]

/-- Symmetry of the filtered covariance `P̃_{t|t}` when `Ṽ_t` is PSD. -/
theorem posteriorCov_transpose {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosSemidef) :
    (posteriorCov M L V)ᵀ = posteriorCov M L V := by
  have hDD : (augD M.D * (augD M.D)ᵀ).PosDef := by simpa [augD_eq] using M.posDef_DDt
  exact (ProbabilityTheory.posSemidef_kalmanMeasUpdateCov (augC L M.C) hV hDD).isHermitian.eq

/-- Right-factored form `P̃_{t|t} = Ṽ_t (I - C̃ᵀ L̃_tᵀ)` when `Ṽ_t` is PSD. -/
theorem posteriorCov_eq_mul_one_sub_transpose {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosSemidef) :
    posteriorCov M L V = V * (1 - (augC L M.C)ᵀ * (kalmanFilterGain M L V)ᵀ) := by
  rw [← posteriorCov_transpose M L hV, posteriorCov_def, Matrix.transpose_mul,
    Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hV.isHermitian.isSymm.eq]

/-- Woodbury form of `P̃_{t|t}`: `P̃_{t|t} = (Ṽ_t⁻¹ + C̃ᵀ (D̃ D̃ᵀ)⁻¹ C̃)⁻¹`. -/
theorem posteriorCov_eq_woodbury {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef) :
    posteriorCov M L V =
      (V⁻¹ + (augC L M.C)ᵀ * (augD M.D * (augD M.D)ᵀ)⁻¹ * augC L M.C)⁻¹ :=
  ProbabilityTheory.kalmanMeasUpdateCov_eq_inv_precision (augC L M.C) hV
    (by simpa [augD_eq] using M.posDef_DDt)

/-- Positive definiteness of the filtered covariance `P̃_{t|t}` whenever `Ṽ_t > 0`. -/
theorem posDef_posteriorCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef) :
    (posteriorCov M L V).PosDef :=
  ProbabilityTheory.posDef_kalmanMeasUpdateCov_of_posDef (augC L M.C) hV
    (by simpa [augD_eq] using M.posDef_DDt)

/-- Prediction step (Eq. `\ref{cond3}`):
`P̃_{t+1} = Ã P̃_{t|t} Ãᵀ + B̃ B̃ᵀ`, matching `nominalRiccatiCov M L V`. -/
theorem nominalRiccatiCov_eq_augA_posteriorCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    nominalRiccatiCov M L V =
      augA L M.A * posteriorCov M L V * (augA L M.A)ᵀ + augB L M.B * (augB L M.B)ᵀ := by
  rw [nominalRiccatiCov_def, posteriorCov_eq_sub, Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

/-! ### 2. `n × n` Block Formulas for Algorithm 2 Steps 3–27 -/

/-- Algorithm 2 Steps 3 and 7:
block `j` of `L̃_t` equals `V_t^{j,0} Cᵀ (C V_t^{0,0} Cᵀ + D Dᵀ)⁻¹`. -/
theorem rowBlock_kalmanFilterGain {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) (j : Fin (L + 1)) :
    rowBlock (kalmanFilterGain M L V) j =
      blockOf V j 0 * M.Cᵀ * (M.C * blockOf V 0 0 * M.Cᵀ + M.D * M.Dᵀ)⁻¹ := by
  ext a i
  rw [rowBlock_apply, kalmanFilterGain_def, innovCov_eq_block, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_augC_transpose_apply]

/-- Section 4 (line 666): when `V_t^{0,0}` is invertible, `L_t^j = V_t^{j,0} (V_t^{0,0})⁻¹ L_t`. -/
theorem rowBlock_kalmanFilterGain_eq_mul_inv_mul_zero {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV0 : IsUnit (blockOf V 0 0)) (j : Fin (L + 1)) :
    rowBlock (kalmanFilterGain M L V) j =
      blockOf V j 0 * (blockOf V 0 0)⁻¹ * rowBlock (kalmanFilterGain M L V) 0 := by
  rw [rowBlock_kalmanFilterGain M L V j, rowBlock_kalmanFilterGain M L V 0]
  have hdet : IsUnit (blockOf V 0 0).det := (Matrix.isUnit_iff_isUnit_det _).mp hV0
  calc blockOf V j 0 * M.Cᵀ * (M.C * blockOf V 0 0 * M.Cᵀ + M.D * M.Dᵀ)⁻¹
      = blockOf V j 0 * ((blockOf V 0 0)⁻¹ * blockOf V 0 0) * M.Cᵀ *
          (M.C * blockOf V 0 0 * M.Cᵀ + M.D * M.Dᵀ)⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
    _ = blockOf V j 0 * (blockOf V 0 0)⁻¹ *
          (blockOf V 0 0 * M.Cᵀ * (M.C * blockOf V 0 0 * M.Cᵀ + M.D * M.Dᵀ)⁻¹) := by
        simp only [Matrix.mul_assoc]

/-- General block formula for `P̃_{t|t}`:
`blockOf P̃_{t|t} j k = V_t^{j,k} - L_t^j C V_t^{0,k}`. -/
theorem blockOf_posteriorCov_eq_sub {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) (j k : Fin (L + 1)) :
    blockOf (posteriorCov M L V) j k =
      blockOf V j k - rowBlock (kalmanFilterGain M L V) j * M.C * blockOf V 0 k := by
  have hmul : blockOf (kalmanFilterGain M L V * augC L M.C * V) j k =
      rowBlock (kalmanFilterGain M L V) j * M.C * blockOf V 0 k := by
    rw [blockOf_mul]
    rw [Finset.sum_eq_single (0 : Fin (L + 1))]
    · congr 1
      ext a b
      simp only [blockOf_apply, Matrix.mul_apply, augC_apply, Fin.val_zero, ↓reduceIte,
        rowBlock_apply]
    · intro r _ hr
      have hr0 : r.val ≠ 0 := fun h ↦ hr (Fin.ext h)
      have hzero : blockOf (kalmanFilterGain M L V * augC L M.C) j r = 0 := by
        ext a b
        simp [Matrix.mul_apply, hr0]
      rw [hzero, Matrix.zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [posteriorCov_def, Matrix.sub_mul, Matrix.one_mul, blockOf_sub, hmul]

/-- Algorithm 2 Step 9: when `Ṽ_t` is PSD,
`P_{t|t}^{j,k} = V_t^{j,k} - V_t^{j,0} Cᵀ (L_t^k)ᵀ`. -/
theorem blockOf_posteriorCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosSemidef) (j k : Fin (L + 1)) :
    blockOf (posteriorCov M L V) j k =
      blockOf V j k - blockOf V j 0 * M.Cᵀ * (rowBlock (kalmanFilterGain M L V) k)ᵀ := by
  have hS_inv_symm : (M.C * blockOf V 0 0 * M.Cᵀ + M.D * M.Dᵀ)⁻¹ᵀ =
      (M.C * blockOf V 0 0 * M.Cᵀ + M.D * M.Dᵀ)⁻¹ := by
    rw [← innovCov_eq_block]
    exact (posDef_innovCov M L hV).inv.isHermitian.isSymm.eq
  have hVk : (blockOf V k 0)ᵀ = blockOf V 0 k := by
    rw [← blockOf_transpose, hV.isHermitian.isSymm.eq]
  rw [blockOf_posteriorCov_eq_sub, rowBlock_kalmanFilterGain, rowBlock_kalmanFilterGain,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS_inv_symm, hVk]
  simp only [Matrix.mul_assoc]

/-- Algorithm 2 Step 6: `P_{t|t}^{j,0} = V_t^{j,0} (I - Cᵀ L_tᵀ)`. -/
theorem blockOf_posteriorCov_zero {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosSemidef) (j : Fin (L + 1)) :
    blockOf (posteriorCov M L V) j 0 =
      blockOf V j 0 * (1 - M.Cᵀ * (rowBlock (kalmanFilterGain M L V) 0)ᵀ) := by
  rw [blockOf_posteriorCov M L hV j 0, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]

/-- Algorithm 2 Step 4: `P_{t|t}^{0,0} = V_t^{0,0} (I - Cᵀ L_tᵀ)`. -/
theorem blockOf_posteriorCov_zero_zero {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosSemidef) :
    blockOf (posteriorCov M L V) 0 0 =
      blockOf V 0 0 * (1 - M.Cᵀ * (rowBlock (kalmanFilterGain M L V) 0)ᵀ) :=
  blockOf_posteriorCov_zero M L hV 0

private lemma blockOf_augA_mul_zero {n : ℕ} (L : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (AugIdx L n) (AugIdx L n) ℝ) (k : Fin (L + 1)) :
    blockOf (augA L A * Q) 0 k = A * blockOf Q 0 k := by
  rw [blockOf_mul, Finset.sum_eq_single (0 : Fin (L + 1))]
  · rw [blockOf_augA_zero_zero]
  · intro r _ hr
    obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr hr
    rw [blockOf_augA_zero_succ, Matrix.zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma blockOf_augA_mul_succ {n : ℕ} (L : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (AugIdx L n) (AugIdx L n) ℝ) (j : Fin L) (k : Fin (L + 1)) :
    blockOf (augA L A * Q) j.succ k = blockOf Q j.castSucc k := by
  rw [blockOf_mul, Finset.sum_eq_single j.castSucc]
  · simp
  · intro r _ hr
    simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma blockOf_mul_augA_transpose_zero {n : ℕ} (L : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (AugIdx L n) (AugIdx L n) ℝ) (j : Fin (L + 1)) :
    blockOf (Q * (augA L A)ᵀ) j 0 = blockOf Q j 0 * Aᵀ := by
  rw [blockOf_mul, Finset.sum_eq_single (0 : Fin (L + 1))]
  · rw [blockOf_transpose, blockOf_augA_zero_zero]
  · intro r _ hr
    obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr hr
    rw [blockOf_transpose, blockOf_augA_zero_succ, Matrix.transpose_zero, Matrix.mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma blockOf_mul_augA_transpose_succ {n : ℕ} (L : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (AugIdx L n) (AugIdx L n) ℝ) (j : Fin (L + 1)) (k : Fin L) :
    blockOf (Q * (augA L A)ᵀ) j k.succ = blockOf Q j k.castSucc := by
  rw [blockOf_mul, Finset.sum_eq_single k.castSucc]
  · simp
  · intro r _ hr
    simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Algorithm 2 Step 13:
`P_{t+1}^{0,0} = A P_{t|t}^{0,0} Aᵀ + B Bᵀ`. -/
theorem blockOf_nominalRiccatiCov_zero_zero {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    blockOf (nominalRiccatiCov M L V) 0 0 =
      M.A * blockOf (posteriorCov M L V) 0 0 * M.Aᵀ + M.B * M.Bᵀ := by
  rw [nominalRiccatiCov_eq_augA_posteriorCov, blockOf_add, blockOf_mul_augA_transpose_zero,
    blockOf_augA_mul_zero, blockOf_augB_mul_transpose]
  simp

/-- Algorithm 2 Step 15:
`P_{t+1}^{j+1, 0} = P_{t|t}^{j, 0} Aᵀ` for `j : Fin L`. -/
theorem blockOf_nominalRiccatiCov_succ_zero {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) (j : Fin L) :
    blockOf (nominalRiccatiCov M L V) j.succ 0 =
      blockOf (posteriorCov M L V) j.castSucc 0 * M.Aᵀ := by
  rw [nominalRiccatiCov_eq_augA_posteriorCov, blockOf_add, blockOf_mul_augA_transpose_zero,
    blockOf_augA_mul_succ, blockOf_augB_mul_transpose]
  simp

/-- Top-row off-diagonal prediction block: `P_{t+1}^{0, k+1} = A P_{t|t}^{0, k}` for `k : Fin L`. -/
theorem blockOf_nominalRiccatiCov_zero_succ {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) (k : Fin L) :
    blockOf (nominalRiccatiCov M L V) 0 k.succ =
      M.A * blockOf (posteriorCov M L V) 0 k.castSucc := by
  rw [nominalRiccatiCov_eq_augA_posteriorCov, blockOf_add, blockOf_mul_augA_transpose_succ,
    blockOf_augA_mul_zero, blockOf_augB_mul_transpose]
  simp

/-- Algorithm 2 Step 17:
`P_{t+1}^{j+1, k+1} = P_{t|t}^{j, k}` for `j, k : Fin L`. -/
theorem blockOf_nominalRiccatiCov_succ_succ {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) (j k : Fin L) :
    blockOf (nominalRiccatiCov M L V) j.succ k.succ =
      blockOf (posteriorCov M L V) j.castSucc k.castSucc := by
  rw [nominalRiccatiCov_eq_augA_posteriorCov, blockOf_add, blockOf_mul_augA_transpose_succ,
    blockOf_augA_mul_succ, blockOf_augB_mul_transpose]
  simp

/-- Woodbury form of the risk-sensitive covariance perturbation: equals `P` when `θ = 0` and
`P - P H̃ᵀ (P^{L,L} - θ⁻¹ I_n)⁻¹ H̃ P` otherwise. -/
noncomputable def woodburyPerturbCov {L n : ℕ} (P : Matrix (AugIdx L n) (AugIdx L n) ℝ) (θ : ℝ) :
    Matrix (AugIdx L n) (AugIdx L n) ℝ :=
  if θ = 0 then P
  else
    let Γ := blockOf P (Fin.last L) (Fin.last L) - θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)
    P - P * (augH L n)ᵀ * Γ⁻¹ * augH L n * P

/-- Defining equation for `woodburyPerturbCov`. -/
theorem woodburyPerturbCov_def {L n : ℕ} (P : Matrix (AugIdx L n) (AugIdx L n) ℝ) (θ : ℝ) :
    woodburyPerturbCov P θ =
      if θ = 0 then P
      else
        let Γ := blockOf P (Fin.last L) (Fin.last L) - θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)
        P - P * (augH L n)ᵀ * Γ⁻¹ * augH L n * P := by rfl

private lemma inv_sub_smul_augH_mul_woodbury {L n : ℕ} {P : Matrix (AugIdx L n) (AugIdx L n) ℝ}
    (hP : IsUnit P) {θ : ℝ} (hθ : θ ≠ 0)
    (hΓ : IsUnit (blockOf P (Fin.last L) (Fin.last L) - θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    (P⁻¹ - θ • ((augH L n)ᵀ * augH L n)) *
      (P - P * (augH L n)ᵀ *
        (blockOf P (Fin.last L) (Fin.last L) - θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
          augH L n * P) = 1 := by
  set Γ := blockOf P (Fin.last L) (Fin.last L) - θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
  have hΓmul : Γ * Γ⁻¹ = 1 := Matrix.mul_nonsing_inv Γ ((Matrix.isUnit_iff_isUnit_det Γ).mp hΓ)
  have hmid : augH L n * P * (augH L n)ᵀ * Γ⁻¹ = 1 + θ⁻¹ • Γ⁻¹ := by
    rw [augH_mul_mul_transpose, ← sub_add_cancel (blockOf P (Fin.last L) (Fin.last L)) (θ⁻¹ • 1),
      Matrix.add_mul, hΓmul, Matrix.smul_mul, Matrix.one_mul]
  have hterm : θ • ((augH L n)ᵀ * augH L n * (P * (augH L n)ᵀ * Γ⁻¹ * augH L n * P)) =
      θ • ((augH L n)ᵀ * augH L n * P) + (augH L n)ᵀ * Γ⁻¹ * augH L n * P := by
    calc θ • ((augH L n)ᵀ * augH L n * (P * (augH L n)ᵀ * Γ⁻¹ * augH L n * P))
        = θ • ((augH L n)ᵀ * ((augH L n * P * (augH L n)ᵀ * Γ⁻¹) * (augH L n * P))) := by
          simp only [Matrix.mul_assoc]
      _ = θ • ((augH L n)ᵀ * ((1 + θ⁻¹ • Γ⁻¹) * (augH L n * P))) := by rw [hmid]
      _ = θ • ((augH L n)ᵀ * (augH L n * P)) +
            (θ * θ⁻¹) • ((augH L n)ᵀ * (Γ⁻¹ * (augH L n * P))) := by
          simp only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add,
            Matrix.mul_smul, smul_add, smul_smul]
      _ = θ • ((augH L n)ᵀ * augH L n * P) + (augH L n)ᵀ * Γ⁻¹ * augH L n * P := by
          rw [mul_inv_cancel₀ hθ, one_smul]; simp only [Matrix.mul_assoc]
  calc (P⁻¹ - θ • ((augH L n)ᵀ * augH L n)) * (P - P * (augH L n)ᵀ * Γ⁻¹ * augH L n * P)
      = P⁻¹ * P - P⁻¹ * P * (augH L n)ᵀ * Γ⁻¹ * augH L n * P -
          θ • ((augH L n)ᵀ * augH L n * P) +
          θ • ((augH L n)ᵀ * augH L n * (P * (augH L n)ᵀ * Γ⁻¹ * augH L n * P)) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_assoc]; abel
    _ = 1 - (augH L n)ᵀ * Γ⁻¹ * augH L n * P - θ • ((augH L n)ᵀ * augH L n * P) +
          (θ • ((augH L n)ᵀ * augH L n * P) + (augH L n)ᵀ * Γ⁻¹ * augH L n * P) := by
        rw [hPinv, Matrix.one_mul, hterm]
    _ = 1 := by abel

/-- When `P` is invertible and `θ ≠ 0`, `P⁻¹ - θ H̃ᵀ H̃` is invertible if and only if
`Γ = P^{L,L} - θ⁻¹ I_n` is invertible. -/
theorem isUnit_inv_sub_smul_augH_iff {L n : ℕ} {P : Matrix (AugIdx L n) (AugIdx L n) ℝ}
    (hP : IsUnit P) {θ : ℝ} (hθ : θ ≠ 0) :
    IsUnit (P⁻¹ - θ • ((augH L n)ᵀ * augH L n)) ↔
      IsUnit (blockOf P (Fin.last L) (Fin.last L) - θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  constructor
  · intro hM
    set M := P⁻¹ - θ • ((augH L n)ᵀ * augH L n)
    have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
    have hstep1 : P⁻¹ * M⁻¹ = 1 + θ • ((augH L n)ᵀ * augH L n * M⁻¹) := by
      calc P⁻¹ * M⁻¹ = (M + θ • ((augH L n)ᵀ * augH L n)) * M⁻¹ := by simp [M]
        _ = 1 + θ • ((augH L n)ᵀ * augH L n * M⁻¹) := by rw [Matrix.add_mul, Matrix.smul_mul, hMM]
    have hstep2 : M⁻¹ = P + θ • (P * (augH L n)ᵀ * augH L n * M⁻¹) := by
      calc M⁻¹ = P * (P⁻¹ * M⁻¹) := by rw [Matrix.mul_nonsing_inv_cancel_left _ _ hPdet]
        _ = P + θ • (P * (augH L n)ᵀ * augH L n * M⁻¹) := by
            rw [hstep1, Matrix.mul_add, Matrix.mul_one,
              Matrix.mul_smul]; simp only [Matrix.mul_assoc]
    set X := augH L n * M⁻¹ * (augH L n)ᵀ
    set Q := blockOf P (Fin.last L) (Fin.last L)
    have hstep3 : X = Q + θ • (Q * X) := by
      calc X = augH L n * (P + θ • (P * (augH L n)ᵀ * augH L n * M⁻¹)) * (augH L n)ᵀ :=
            congrArg (augH L n * · * (augH L n)ᵀ) hstep2
        _ = augH L n * P * (augH L n)ᵀ +
              θ • ((augH L n * P * (augH L n)ᵀ) * (augH L n * M⁻¹ * (augH L n)ᵀ)) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_assoc]
        _ = Q + θ • (Q * X) := by rw [augH_mul_mul_transpose]
    have hR : (Q - θ⁻¹ • 1) * (-θ • (1 + θ • X)) = 1 := by
      have h1 : (Q - θ⁻¹ • 1) * (1 + θ • X) = -(θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
        calc (Q - θ⁻¹ • 1) * (1 + θ • X)
            = Q * 1 + Q * (θ • X) - (θ⁻¹ • 1 * 1 + θ⁻¹ • 1 * (θ • X)) := by
              rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
          _ = (Q + θ • (Q * X)) - θ⁻¹ • 1 - (θ⁻¹ * θ) • X := by
              rw [Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
                Matrix.smul_mul, Matrix.one_mul, smul_smul]; abel
          _ = X - θ⁻¹ • 1 - (1 : ℝ) • X := by rw [← hstep3, inv_mul_cancel₀ hθ]
          _ = -(θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by rw [one_smul]; abel
      rw [Matrix.mul_smul, h1, smul_neg, ← neg_smul, smul_smul, neg_neg, mul_inv_cancel₀ hθ,
        one_smul]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hR)
  · intro hΓ
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_right_inverse (inv_sub_smul_augH_mul_woodbury hP hθ hΓ))

/-- Section 4 Woodbury identity (lines 657–658): when `P` and `Γ = P^{L,L} - θ⁻¹ I_n` are
invertible and `θ ≠ 0`, `(P⁻¹ - θ H̃ᵀ H̃)⁻¹ = P - P H̃ᵀ Γ⁻¹ H̃ P`. -/
theorem inv_inv_sub_smul_augH_eq_woodbury {L n : ℕ} {P : Matrix (AugIdx L n) (AugIdx L n) ℝ}
    (hP : IsUnit P) {θ : ℝ} (hθ : θ ≠ 0)
    (hΓ : IsUnit (blockOf P (Fin.last L) (Fin.last L) - θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    (P⁻¹ - θ • ((augH L n)ᵀ * augH L n))⁻¹ =
      P - P * (augH L n)ᵀ *
        (blockOf P (Fin.last L) (Fin.last L) - θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
          augH L n * P :=
  Matrix.inv_eq_right_inv (inv_sub_smul_augH_mul_woodbury hP hθ hΓ)

/-- Unified Woodbury identity valid for all `θ : ℝ` (both `θ = 0` and `θ ≠ 0`). -/
theorem inv_inv_sub_smul_augH_eq_woodburyPerturbCov {L n : ℕ}
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : IsUnit P) {θ : ℝ}
    (hΓ : θ ≠ 0 →
      IsUnit (blockOf P (Fin.last L) (Fin.last L) - θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    (P⁻¹ - θ • ((augH L n)ᵀ * augH L n))⁻¹ = woodburyPerturbCov P θ := by
  by_cases hθ : θ = 0
  · subst hθ
    rw [woodburyPerturbCov_def]
    simp only [↓reduceIte, zero_smul, sub_zero]
    exact Matrix.nonsing_inv_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
  · rw [woodburyPerturbCov_def]
    simp only [hθ, ↓reduceIte]
    exact inv_inv_sub_smul_augH_eq_woodbury hP hθ (hΓ hθ)

/-- Block `(j, k)` of `woodburyPerturbCov P θ` for `θ ≠ 0` and symmetric `P`
(Algorithm 2 Steps 22, 24, 26: `\label{sstep_23}`). -/
theorem blockOf_woodburyPerturbCov_of_ne_zero {L n : ℕ}
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hPsymm : Pᵀ = P) {θ : ℝ} (hθ : θ ≠ 0)
    (j k : Fin (L + 1)) :
    blockOf (woodburyPerturbCov P θ) j k =
      blockOf P j k -
        (blockOf P (Fin.last L) j)ᵀ *
          (blockOf P (Fin.last L) (Fin.last L) - θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
            blockOf P (Fin.last L) k := by
  rw [woodburyPerturbCov_def]
  simp only [hθ, ↓reduceIte, blockOf_sub]
  congr 1
  set Γ := blockOf P (Fin.last L) (Fin.last L) - θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hPj : blockOf P j (Fin.last L) = (blockOf P (Fin.last L) j)ᵀ := by
    rw [← blockOf_transpose, hPsymm]
  rw [← hPj]
  ext a b
  have hleft : ∀ c : Fin n, (P * (augH L n)ᵀ * Γ⁻¹) (j, a) c =
      (blockOf P j (Fin.last L) * Γ⁻¹) a c := by
    intro c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [mul_augH_transpose_apply]
  have hassoc : P * (augH L n)ᵀ * Γ⁻¹ * augH L n * P =
      (P * (augH L n)ᵀ * Γ⁻¹) * (augH L n * P) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, blockOf_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hleft c, augH_mul_apply]

/-! ### 3. Predictor Block Update, Filtered Recursion (`\ref{triangolo}`–`\ref{trapezio}`), and
Step 31 Telescoping -/

/-- Algorithm 2 Step 12: block `0` of the augmented predictor update is
`x̂_{t+1} = A x̂_t + A L_t (y_t - C x̂_t)`. -/
theorem blockVec_predictor_step_zero {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) (ξ : AugIdx L n → ℝ) (y : Fin m → ℝ) :
    blockVec (augA L M.A *ᵥ ξ + nominalGain M L V *ᵥ (y - augC L M.C *ᵥ ξ)) 0 =
      M.A *ᵥ blockVec ξ 0 +
        (M.A * rowBlock (kalmanFilterGain M L V) 0) *ᵥ (y - M.C *ᵥ blockVec ξ 0) := by
  rw [blockVec_add, blockVec_augA_mulVec_zero, nominalGain_eq_augA_mul_kalmanFilterGain,
    ← Matrix.mulVec_mulVec, blockVec_augA_mulVec_zero, blockVec_mulVec, augC_mulVec,
    Matrix.mulVec_mulVec]

/-- Shift block `j + 1` of the augmented predictor update:
`ξ̂_{t+1}^{(j+1)} = ξ̂_t^{(j)} + L_t^j (y_t - C ξ̂_t^{(0)})`. -/
theorem blockVec_predictor_step_succ {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) (ξ : AugIdx L n → ℝ) (y : Fin m → ℝ) (j : Fin L) :
    blockVec (augA L M.A *ᵥ ξ + nominalGain M L V *ᵥ (y - augC L M.C *ᵥ ξ)) j.succ =
      blockVec ξ j.castSucc +
        rowBlock (kalmanFilterGain M L V) j.castSucc *ᵥ (y - M.C *ᵥ blockVec ξ 0) := by
  rw [blockVec_add, blockVec_augA_mulVec_succ, nominalGain_eq_augA_mul_kalmanFilterGain,
    ← Matrix.mulVec_mulVec, blockVec_augA_mulVec_succ, blockVec_mulVec, augC_mulVec]

/-- Filtered state update (Eq. `\ref{triangolo}`):
`ξ̂_{t+1|t+1} = Ã ξ̂_{t|t} + L̃_{t+1} (y_{t+1} - C̃ Ã ξ̂_{t|t})`. -/
noncomputable def kalmanFilterStep {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) (ξFilt : AugIdx L n → ℝ) (y : Fin m → ℝ) :
    AugIdx L n → ℝ :=
  augA L M.A *ᵥ ξFilt + kalmanFilterGain M L V *ᵥ (y - augC L M.C *ᵥ (augA L M.A *ᵥ ξFilt))

/-- Defining equation for `kalmanFilterStep`. -/
theorem kalmanFilterStep_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) (ξFilt : AugIdx L n → ℝ) (y : Fin m → ℝ) :
    kalmanFilterStep M L V ξFilt y =
      augA L M.A *ᵥ ξFilt +
        kalmanFilterGain M L V *ᵥ (y - augC L M.C *ᵥ (augA L M.A *ᵥ ξFilt)) := by rfl

/-- Block `0` of the filtered state update (Eq. `\ref{cerchio2}`, `j = 0`):
`x̂_{t+1|t+1}^0 = A x̂_{t|t}^0 + L_{t+1}^0 (y_{t+1} - C A x̂_{t|t}^0)`. -/
theorem blockVec_kalmanFilterStep_zero {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) (ξFilt : AugIdx L n → ℝ) (y : Fin m → ℝ) :
    blockVec (kalmanFilterStep M L V ξFilt y) 0 =
      M.A *ᵥ blockVec ξFilt 0 +
        rowBlock (kalmanFilterGain M L V) 0 *ᵥ (y - M.C *ᵥ (M.A *ᵥ blockVec ξFilt 0)) := by
  rw [kalmanFilterStep_def, blockVec_add, blockVec_augA_mulVec_zero, blockVec_mulVec, augC_mulVec,
    blockVec_augA_mulVec_zero]

/-- Block `j + 1` of the filtered state update (Eq. `\ref{cerchio2}`, `j ≥ 1`):
`x̂_{t+1|t+1}^{j+1} = x̂_{t|t}^j + L_{t+1}^{j+1} (y_{t+1} - C A x̂_{t|t}^0)`. -/
theorem blockVec_kalmanFilterStep_succ {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) (ξFilt : AugIdx L n → ℝ) (y : Fin m → ℝ) (j : Fin L) :
    blockVec (kalmanFilterStep M L V ξFilt y) j.succ =
      blockVec ξFilt j.castSucc +
        rowBlock (kalmanFilterGain M L V) j.succ *ᵥ (y - M.C *ᵥ (M.A *ᵥ blockVec ξFilt 0)) := by
  rw [kalmanFilterStep_def, blockVec_add, blockVec_augA_mulVec_succ, blockVec_mulVec, augC_mulVec,
    blockVec_augA_mulVec_zero]

/-- Filtered state update with gain factored through `V_{t+1}^{0,0}` (Eq. `\ref{trapezio}`). -/
theorem blockVec_kalmanFilterStep_succ_eq_mul_inv {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV0 : IsUnit (blockOf V 0 0))
    (ξFilt : AugIdx L n → ℝ) (y : Fin m → ℝ) (j : Fin L) :
    blockVec (kalmanFilterStep M L V ξFilt y) j.succ =
      blockVec ξFilt j.castSucc +
        (blockOf V j.succ 0 * (blockOf V 0 0)⁻¹ * rowBlock (kalmanFilterGain M L V) 0) *ᵥ
          (y - M.C *ᵥ (M.A *ᵥ blockVec ξFilt 0)) := by
  rw [blockVec_kalmanFilterStep_succ, rowBlock_kalmanFilterGain_eq_mul_inv_mul_zero M L hV0]

/-- Full augmented predictor mean recursion (Algorithm 1 Step 3, Eq. `\ref{asterisco}`) driven by
a covariance sequence `V` and observations `y`. -/
noncomputable def fullRflsMean {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : ℕ → Matrix (AugIdx L n) (AugIdx L n) ℝ) (y : ℕ → Fin m → ℝ) (ξ₀ : AugIdx L n → ℝ) :
    ℕ → AugIdx L n → ℝ
  | 0 => ξ₀
  | t + 1 =>
      let ξ := fullRflsMean M L V y ξ₀ t
      augA L M.A *ᵥ ξ + nominalGain M L (V t) *ᵥ (y t - augC L M.C *ᵥ ξ)

/-- Base step of `fullRflsMean`. -/
@[simp]
theorem fullRflsMean_zero {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : ℕ → Matrix (AugIdx L n) (AugIdx L n) ℝ) (y : ℕ → Fin m → ℝ) (ξ₀ : AugIdx L n → ℝ) :
    fullRflsMean M L V y ξ₀ 0 = ξ₀ := by rfl

/-- Recursive step of `fullRflsMean`. -/
theorem fullRflsMean_succ {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : ℕ → Matrix (AugIdx L n) (AugIdx L n) ℝ) (y : ℕ → Fin m → ℝ) (ξ₀ : AugIdx L n → ℝ)
    (t : ℕ) :
    fullRflsMean M L V y ξ₀ (t + 1) =
      augA L M.A *ᵥ fullRflsMean M L V y ξ₀ t +
        nominalGain M L (V t) *ᵥ (y t - augC L M.C *ᵥ fullRflsMean M L V y ξ₀ t) := by rfl

/-- Full augmented perturbed covariance recursion (Algorithm 1 Steps 5 & 7) driven by a
risk-sensitivity sequence `θ : ℕ → ℝ`. -/
noncomputable def fullRflsCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ) (θ : ℕ → ℝ)
    (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ) : ℕ → Matrix (AugIdx L n) (AugIdx L n) ℝ
  | 0 => V₀
  | t + 1 =>
      let P := nominalRiccatiCov M L (fullRflsCov M L θ V₀ t)
      (P⁻¹ - θ t • ((augH L n)ᵀ * augH L n))⁻¹

/-- Base step of `fullRflsCov`. -/
@[simp]
theorem fullRflsCov_zero {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ) (θ : ℕ → ℝ)
    (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ) : fullRflsCov M L θ V₀ 0 = V₀ := by rfl

/-- Recursive step of `fullRflsCov`. -/
theorem fullRflsCov_succ {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ) (θ : ℕ → ℝ)
    (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ) (t : ℕ) :
    fullRflsCov M L θ V₀ (t + 1) =
      ((nominalRiccatiCov M L (fullRflsCov M L θ V₀ t))⁻¹ -
        θ t • ((augH L n)ᵀ * augH L n))⁻¹ := by rfl

/-- Telescoping block identity for the augmented predictor: for `r ≤ L` and any starting time `s`,
block `r` of `ξ̂_{s+r}` equals `x̂_s + ∑_{i=0}^{r-1} L_{s+i}^i (y_{s+i} - C x̂_{s+i})`. -/
theorem blockVec_fullRflsMean_add {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : ℕ → Matrix (AugIdx L n) (AugIdx L n) ℝ) (y : ℕ → Fin m → ℝ) (ξ₀ : AugIdx L n → ℝ)
    (s : ℕ) :
    ∀ (r : ℕ) (hr : r < L + 1),
      blockVec (fullRflsMean M L V y ξ₀ (s + r)) ⟨r, hr⟩ =
        blockVec (fullRflsMean M L V y ξ₀ s) 0 +
          ∑ i ∈ Finset.range r,
            if hi : i < L + 1 then
              rowBlock (kalmanFilterGain M L (V (s + i))) ⟨i, hi⟩ *ᵥ
                (y (s + i) - M.C *ᵥ blockVec (fullRflsMean M L V y ξ₀ (s + i)) 0)
            else 0 := by
  intro r
  induction r with
  | zero =>
    intro _
    simp
  | succ r ih =>
    intro hr
    have hrL : r < L := Nat.lt_of_succ_lt_succ hr
    have hr1 : r < L + 1 := Nat.lt_succ_of_lt hrL
    let j : Fin L := ⟨r, hrL⟩
    have hj_succ : j.succ = ⟨r + 1, hr⟩ := rfl
    have hj_cast : j.castSucc = ⟨r, hr1⟩ := rfl
    rw [show s + (r + 1) = (s + r) + 1 by omega, ← hj_succ, fullRflsMean_succ,
      blockVec_predictor_step_succ, hj_cast, ih hr1, Finset.sum_range_succ, add_assoc]
    simp only [hr1, ↓reduceDIte]

/-- Exact lag-`L` smoothed output formula (`\tilde H \hat\xi_{t+1}`, Algorithm 2 Step 31 /
`\label{sstep_33}`) for any `t` with `L ≤ t + 1` (i.e., `t ≥ L - 1`). -/
theorem augH_fullRflsMean_eq_sum_Icc {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : ℕ → Matrix (AugIdx L n) (AugIdx L n) ℝ) (y : ℕ → Fin m → ℝ) (ξ₀ : AugIdx L n → ℝ)
    {t : ℕ} (ht : L ≤ t + 1)
    (hV0 : ∀ j ∈ Finset.Icc (t + 1 - L) t, IsUnit (blockOf (V j) 0 0)) :
    augH L n *ᵥ fullRflsMean M L V y ξ₀ (t + 1) =
      blockVec (fullRflsMean M L V y ξ₀ (t + 1 - L)) 0 +
        ∑ j ∈ Finset.Icc (t + 1 - L) t,
          if hj : j + L - (t + 1) < L + 1 then
            (blockOf (V j) ⟨j + L - (t + 1), hj⟩ 0 * (blockOf (V j) 0 0)⁻¹ *
              rowBlock (kalmanFilterGain M L (V j)) 0) *ᵥ
                (y j - M.C *ᵥ blockVec (fullRflsMean M L V y ξ₀ j) 0)
          else 0 := by
  have hsL : t + 1 - L + L = t + 1 := Nat.sub_add_cancel ht
  have hH : augH L n *ᵥ fullRflsMean M L V y ξ₀ (t + 1) =
      blockVec (fullRflsMean M L V y ξ₀ (t + 1 - L + L)) ⟨L, Nat.lt_succ_self L⟩ := by
    rw [augH_mulVec, hsL]
    rfl
  rw [hH, blockVec_fullRflsMean_add M L V y ξ₀ (t + 1 - L) L (Nat.lt_succ_self L)]
  congr 1
  refine Finset.sum_nbij (fun i ↦ t + 1 - L + i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  · intro i₁ _ i₂ _ h
    dsimp only at h
    omega
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_image, Finset.mem_range] at hj ⊢
    exact ⟨j - (t + 1 - L), by omega, by omega⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    have hi1 : i < L + 1 := Nat.lt_succ_of_lt hi
    have hidx : t + 1 - L + i + L - (t + 1) = i := by omega
    have hmem : t + 1 - L + i ∈ Finset.Icc (t + 1 - L) t := by
      rw [Finset.mem_Icc]; omega
    simp only [hi1, hidx, ↓reduceDIte]
    rw [rowBlock_kalmanFilterGain_eq_mul_inv_mul_zero M L (hV0 _ hmem)]

/-! ### 4. Concrete Algorithm 2 and Multi-Step Equivalence -/

/-- Algorithm 2 Step 3: `L_t = V_t Cᵀ (C V_t Cᵀ + D Dᵀ)⁻¹`. -/
noncomputable def efficientGainZero {L n m : ℕ} (M : StateSpaceModel n m)
    (V : Fin (L + 1) → Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  ProbabilityTheory.kalmanFilterGain M.C (M.D * M.Dᵀ) (V 0 0)

/-- Defining equation for `efficientGainZero`. -/
theorem efficientGainZero_def {L n m : ℕ} (M : StateSpaceModel n m)
    (V : Fin (L + 1) → Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) :
    efficientGainZero M V = V 0 0 * M.Cᵀ * (M.C * V 0 0 * M.Cᵀ + M.D * M.Dᵀ)⁻¹ :=
  ProbabilityTheory.kalmanFilterGain_def M.C (M.D * M.Dᵀ) (V 0 0)

/-- Algorithm 2 Step 7: `L_t^j = V_t^{j,0} Cᵀ (C V_t Cᵀ + D Dᵀ)⁻¹`. -/
noncomputable def efficientGainBlock {L n m : ℕ} (M : StateSpaceModel n m)
    (V : Fin (L + 1) → Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) (j : Fin (L + 1)) :
    Matrix (Fin n) (Fin m) ℝ :=
  V j 0 * M.Cᵀ * (M.C * V 0 0 * M.Cᵀ + M.D * M.Dᵀ)⁻¹

/-- Defining equation for `efficientGainBlock`. -/
theorem efficientGainBlock_def {L n m : ℕ} (M : StateSpaceModel n m)
    (V : Fin (L + 1) → Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) (j : Fin (L + 1)) :
    efficientGainBlock M V j = V j 0 * M.Cᵀ * (M.C * V 0 0 * M.Cᵀ + M.D * M.Dᵀ)⁻¹ := by rfl

/-- Algorithm 2 Steps 4–10:
filtered `n × n` covariance blocks `P_{t|t}^{j,k}`. -/
noncomputable def efficientFilteredBlocks {L n m : ℕ} (M : StateSpaceModel n m)
    (V : Fin (L + 1) → Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) :
    Fin (L + 1) → Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ :=
  let L₀ := efficientGainZero M V
  Fin.cases
    (Fin.cases
      (V 0 0 * (1 - M.Cᵀ * L₀ᵀ))
      (fun k ↦ (V k.succ 0 * (1 - M.Cᵀ * L₀ᵀ))ᵀ))
    (fun j ↦ Fin.cases
      (V j.succ 0 * (1 - M.Cᵀ * L₀ᵀ))
      (fun k ↦ V j.succ k.succ - V j.succ 0 * M.Cᵀ * (efficientGainBlock M V k.succ)ᵀ))

/-- Algorithm 2 Steps 13–18:
predicted `n × n` covariance blocks `P_{t+1}^{j,k}`. -/
def efficientPredictedBlocks {L n m : ℕ} (M : StateSpaceModel n m)
    (Pfilt : Fin (L + 1) → Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) :
    Fin (L + 1) → Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ :=
  Fin.cases
    (Fin.cases
      (M.A * Pfilt 0 0 * M.Aᵀ + M.B * M.Bᵀ)
      (fun k ↦ (Pfilt k.castSucc 0 * M.Aᵀ)ᵀ))
    (fun j ↦ Fin.cases
      (Pfilt j.castSucc 0 * M.Aᵀ)
      (fun k ↦ Pfilt j.castSucc k.castSucc))

/-- Algorithm 2 Steps 21–27 (`\label{sstep_22}`–`\label{sstep_27}`):
risk-sensitivity Woodbury block update `V_{t+1}^{j,k}` using `Γ_{t+1} = P_{t+1}^{L,L} - θ⁻¹ I_n`
(and leaving `P_{t+1}` unchanged when `θ = 0`). -/
noncomputable def efficientPerturbedBlocks {L n : ℕ}
    (P : Fin (L + 1) → Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) :
    Fin (L + 1) → Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ :=
  if θ = 0 then P
  else
    let Γ := P (Fin.last L) (Fin.last L) - θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)
    let PL0 := P (Fin.last L) 0
    Fin.cases
      (Fin.cases
        (P 0 0 - PL0ᵀ * Γ⁻¹ * PL0)
        (fun k ↦ (P k.succ 0 - (P (Fin.last L) k.succ)ᵀ * Γ⁻¹ * PL0)ᵀ))
      (fun j ↦ Fin.cases
        (P j.succ 0 - (P (Fin.last L) j.succ)ᵀ * Γ⁻¹ * PL0)
        (fun k ↦ P j.succ k.succ - (P (Fin.last L) j.succ)ᵀ * Γ⁻¹ * P (Fin.last L) k.succ))

/-- One time-step of Algorithm 2 (`\label{efficent}`, Steps 3–27) for a given risk-sensitivity
parameter `θ` and observation `y`. -/
noncomputable def efficientRflsStep {L n m : ℕ} (M : StateSpaceModel n m) (θ : ℝ) (y : Fin m → ℝ)
    (st : EfficientRflsState L n) : EfficientRflsState L n :=
  let L₀ := efficientGainZero M st.V
  let Pfilt := efficientFilteredBlocks M st.V
  let Ppred := efficientPredictedBlocks M Pfilt
  { xHat := M.A *ᵥ st.xHat + (M.A * L₀) *ᵥ (y - M.C *ᵥ st.xHat)
    V := efficientPerturbedBlocks Ppred θ }

/-- Defining equation for `efficientRflsStep`. -/
theorem efficientRflsStep_def {L n m : ℕ} (M : StateSpaceModel n m) (θ : ℝ) (y : Fin m → ℝ)
    (st : EfficientRflsState L n) :
    efficientRflsStep M θ y st =
      { xHat := M.A *ᵥ st.xHat + (M.A * efficientGainZero M st.V) *ᵥ (y - M.C *ᵥ st.xHat)
        V := efficientPerturbedBlocks
          (efficientPredictedBlocks M (efficientFilteredBlocks M st.V)) θ } := by rfl

/-- Multi-step execution of Algorithm 2 driven by risk-sensitivity parameters `θ` and observations
`y`. -/
noncomputable def efficientRflsRun {L n m : ℕ} (M : StateSpaceModel n m) (θ : ℕ → ℝ)
    (y : ℕ → Fin m → ℝ) (st₀ : EfficientRflsState L n) : ℕ → EfficientRflsState L n
  | 0 => st₀
  | t + 1 => efficientRflsStep M (θ t) (y t) (efficientRflsRun M θ y st₀ t)

/-- Base step of `efficientRflsRun`. -/
@[simp]
theorem efficientRflsRun_zero {L n m : ℕ} (M : StateSpaceModel n m) (θ : ℕ → ℝ)
    (y : ℕ → Fin m → ℝ) (st₀ : EfficientRflsState L n) :
    efficientRflsRun M θ y st₀ 0 = st₀ := by rfl

/-- Recursive step of `efficientRflsRun`. -/
theorem efficientRflsRun_succ {L n m : ℕ} (M : StateSpaceModel n m) (θ : ℕ → ℝ)
    (y : ℕ → Fin m → ℝ) (st₀ : EfficientRflsState L n) (t : ℕ) :
    efficientRflsRun M θ y st₀ (t + 1) =
      efficientRflsStep M (θ t) (y t) (efficientRflsRun M θ y st₀ t) := by rfl

/-- Algorithm 2 Step 31: smoothed lag-`L` estimate `x̂_{t-L+1|t}` computed
purely from the block states of `efficientRflsRun`. -/
noncomputable def efficientRflsEstimate {L n m : ℕ} (M : StateSpaceModel n m) (θ : ℕ → ℝ)
    (y : ℕ → Fin m → ℝ) (st₀ : EfficientRflsState L n) (t : ℕ) : Fin n → ℝ :=
  (efficientRflsRun M θ y st₀ (t + 1 - L)).xHat +
    ∑ j ∈ Finset.Icc (t + 1 - L) t,
      if hj : j + L - (t + 1) < L + 1 then
        ((efficientRflsRun M θ y st₀ j).V ⟨j + L - (t + 1), hj⟩ 0 *
          ((efficientRflsRun M θ y st₀ j).V 0 0)⁻¹ *
            efficientGainZero M (efficientRflsRun M θ y st₀ j).V) *ᵥ
          (y j - M.C *ᵥ (efficientRflsRun M θ y st₀ j).xHat)
      else 0

/-- Defining equation for `efficientRflsEstimate`. -/
theorem efficientRflsEstimate_def {L n m : ℕ} (M : StateSpaceModel n m) (θ : ℕ → ℝ)
    (y : ℕ → Fin m → ℝ) (st₀ : EfficientRflsState L n) (t : ℕ) :
    efficientRflsEstimate M θ y st₀ t =
      (efficientRflsRun M θ y st₀ (t + 1 - L)).xHat +
        ∑ j ∈ Finset.Icc (t + 1 - L) t,
          if hj : j + L - (t + 1) < L + 1 then
            ((efficientRflsRun M θ y st₀ j).V ⟨j + L - (t + 1), hj⟩ 0 *
              ((efficientRflsRun M θ y st₀ j).V 0 0)⁻¹ *
                efficientGainZero M (efficientRflsRun M θ y st₀ j).V) *ᵥ
              (y j - M.C *ᵥ (efficientRflsRun M θ y st₀ j).xHat)
          else 0 := by rfl

/-- Assembling `efficientFilteredBlocks` matches `posteriorCov`. -/
theorem ofBlocks_efficientFilteredBlocks {L n m : ℕ} (M : StateSpaceModel n m)
    {V : Fin (L + 1) → Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hV : (ofBlocks V).PosSemidef) :
    ofBlocks (efficientFilteredBlocks M V) = posteriorCov M L (ofBlocks V) := by
  have hsymm := posteriorCov_transpose M L hV
  have hL0 : efficientGainZero M V = rowBlock (kalmanFilterGain M L (ofBlocks V)) 0 := by
    rw [efficientGainZero_def, rowBlock_kalmanFilterGain, blockOf_ofBlocks]
  have hLj : ∀ j, efficientGainBlock M V j = rowBlock (kalmanFilterGain M L (ofBlocks V)) j := by
    intro j
    rw [efficientGainBlock_def, rowBlock_kalmanFilterGain, blockOf_ofBlocks, blockOf_ofBlocks]
  rw [← ofBlocks_blockOf (posteriorCov M L (ofBlocks V))]
  congr 1
  funext j k
  refine Fin.cases ?_ (fun j' ↦ ?_) j <;> refine Fin.cases ?_ (fun k' ↦ ?_) k
  · simp only [efficientFilteredBlocks, Fin.cases_zero]
    rw [hL0, blockOf_posteriorCov_zero_zero M L hV, blockOf_ofBlocks]
  · simp only [efficientFilteredBlocks, Fin.cases_zero, Fin.cases_succ]
    rw [hL0, ← blockOf_ofBlocks V k'.succ 0, ← blockOf_posteriorCov_zero M L hV k'.succ,
      ← blockOf_transpose, hsymm]
  · simp only [efficientFilteredBlocks, Fin.cases_zero, Fin.cases_succ]
    rw [hL0, blockOf_posteriorCov_zero M L hV j'.succ, blockOf_ofBlocks]
  · simp only [efficientFilteredBlocks, Fin.cases_succ]
    rw [hLj, blockOf_posteriorCov M L hV j'.succ k'.succ, blockOf_ofBlocks, blockOf_ofBlocks]

/-- Assembling `efficientPredictedBlocks` applied to `efficientFilteredBlocks` matches
`nominalRiccatiCov`. -/
theorem ofBlocks_efficientPredictedBlocks {L n m : ℕ} (M : StateSpaceModel n m)
    {V : Fin (L + 1) → Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hV : (ofBlocks V).PosSemidef) :
    ofBlocks (efficientPredictedBlocks M (efficientFilteredBlocks M V)) =
      nominalRiccatiCov M L (ofBlocks V) := by
  have hfilt : efficientFilteredBlocks M V = blockOf (posteriorCov M L (ofBlocks V)) := by
    funext j k
    rw [← ofBlocks_efficientFilteredBlocks M hV, blockOf_ofBlocks]
  have hPfilt_symm := posteriorCov_transpose M L hV
  have hPpred_symm :
      (nominalRiccatiCov M L (ofBlocks V))ᵀ = nominalRiccatiCov M L (ofBlocks V) := by
    rw [nominalRiccatiCov_eq_augA_posteriorCov, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, hPfilt_symm, Matrix.mul_assoc]
  rw [← ofBlocks_blockOf (nominalRiccatiCov M L (ofBlocks V))]
  congr 1
  funext j k
  refine Fin.cases ?_ (fun j' ↦ ?_) j <;> refine Fin.cases ?_ (fun k' ↦ ?_) k
  · simp only [efficientPredictedBlocks, Fin.cases_zero, hfilt]
    rw [blockOf_nominalRiccatiCov_zero_zero]
  · simp only [efficientPredictedBlocks, Fin.cases_zero, Fin.cases_succ, hfilt]
    rw [← blockOf_nominalRiccatiCov_succ_zero, ← blockOf_transpose, hPpred_symm]
  · simp only [efficientPredictedBlocks, Fin.cases_zero, Fin.cases_succ, hfilt]
    rw [blockOf_nominalRiccatiCov_succ_zero]
  · simp only [efficientPredictedBlocks, Fin.cases_succ, hfilt]
    rw [blockOf_nominalRiccatiCov_succ_succ]

/-- Assembling `efficientPerturbedBlocks` matches `woodburyPerturbCov` for any symmetric `P`. -/
theorem ofBlocks_efficientPerturbedBlocks {L n : ℕ}
    {P : Fin (L + 1) → Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ} (hPsymm : (ofBlocks P)ᵀ = ofBlocks P)
    (θ : ℝ) :
    ofBlocks (efficientPerturbedBlocks P θ) = woodburyPerturbCov (ofBlocks P) θ := by
  by_cases hθ : θ = 0
  · subst hθ
    simp [efficientPerturbedBlocks, woodburyPerturbCov_def]
  · have hPblk : ∀ j k, P j k = blockOf (ofBlocks P) j k :=
      fun j k ↦ (blockOf_ofBlocks P j k).symm
    have hΓsymm : (P (Fin.last L) (Fin.last L) - θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ =
        P (Fin.last L) (Fin.last L) - θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
        hPblk (Fin.last L) (Fin.last L), ← blockOf_transpose, hPsymm]
    have hΓinv : ((P (Fin.last L) (Fin.last L) - θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹)ᵀ =
        (P (Fin.last L) (Fin.last L) - θ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ :=
      transpose_inv_of_transpose_eq hΓsymm
    rw [← ofBlocks_blockOf (woodburyPerturbCov (ofBlocks P) θ)]
    congr 1
    funext j k
    rw [blockOf_woodburyPerturbCov_of_ne_zero hPsymm hθ]
    simp only [efficientPerturbedBlocks, hθ, ↓reduceIte, blockOf_ofBlocks]
    refine Fin.cases ?_ (fun j' ↦ ?_) j <;> refine Fin.cases ?_ (fun k' ↦ ?_) k
    · simp
    · simp only [Fin.cases_zero, Fin.cases_succ, Matrix.transpose_sub, Matrix.transpose_mul,
        Matrix.transpose_transpose, hΓinv]
      have h0k : (P k'.succ 0)ᵀ = P 0 k'.succ := by
        rw [hPblk k'.succ 0, ← blockOf_transpose, hPsymm, blockOf_ofBlocks]
      rw [h0k, Matrix.mul_assoc]
    · simp
    · simp

/-- One-step covariance equivalence between Algorithm 2 (`efficientRflsStep`) and Algorithm 1. -/
theorem ofBlocks_efficientRflsStep_V {L n m : ℕ} (M : StateSpaceModel n m) {θ : ℝ}
    (y : Fin m → ℝ) {st : EfficientRflsState L n} (hV : (ofBlocks st.V).PosDef)
    (hStep : ((nominalRiccatiCov M L (ofBlocks st.V))⁻¹ -
      θ • ((augH L n)ᵀ * augH L n)).PosDef) :
    ofBlocks (efficientRflsStep M θ y st).V =
      ((nominalRiccatiCov M L (ofBlocks st.V))⁻¹ - θ • ((augH L n)ᵀ * augH L n))⁻¹ := by
  have hP := posDef_nominalRiccatiCov M L hV
  have hpred := ofBlocks_efficientPredictedBlocks M hV.posSemidef
  have hPsymm : (ofBlocks (efficientPredictedBlocks M (efficientFilteredBlocks M st.V)))ᵀ =
      ofBlocks (efficientPredictedBlocks M (efficientFilteredBlocks M st.V)) := by
    rw [hpred]
    exact hP.isHermitian.isSymm.eq
  rw [efficientRflsStep_def, ofBlocks_efficientPerturbedBlocks hPsymm θ, hpred]
  symm
  refine inv_inv_sub_smul_augH_eq_woodburyPerturbCov hP.isUnit fun hθ ↦ ?_
  exact (isUnit_inv_sub_smul_augH_iff hP.isUnit hθ).mp hStep.isUnit

/-- One-step state-prediction equivalence between Algorithm 2 (`efficientRflsStep`) and
Algorithm 1 Step 3. -/
theorem efficientRflsStep_xHat {L n m : ℕ} (M : StateSpaceModel n m) (θ : ℝ) (y : Fin m → ℝ)
    (st : EfficientRflsState L n) (ξ : AugIdx L n → ℝ) (hx : st.xHat = blockVec ξ 0) :
    (efficientRflsStep M θ y st).xHat =
      blockVec (augA L M.A *ᵥ ξ + nominalGain M L (ofBlocks st.V) *ᵥ (y - augC L M.C *ᵥ ξ)) 0 := by
  rw [efficientRflsStep_def, blockVec_predictor_step_zero, hx, efficientGainZero_def,
    rowBlock_kalmanFilterGain, blockOf_ofBlocks]

/-- Positive definiteness propagates along `fullRflsCov` whenever each precision update
`P_{k+1}⁻¹ - θ_k H̃ᵀ H̃` is positive definite. -/
theorem posDef_fullRflsCov_of_step {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ) (θ : ℕ → ℝ)
    {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosDef) {N : ℕ}
    (hStep : ∀ k < N, ((nominalRiccatiCov M L (fullRflsCov M L θ V₀ k))⁻¹ -
      θ k • ((augH L n)ᵀ * augH L n)).PosDef) :
    ∀ k ≤ N, (fullRflsCov M L θ V₀ k).PosDef := by
  intro k hk
  cases k with
  | zero => simpa using hV₀
  | succ k =>
    rw [fullRflsCov_succ]
    exact (hStep k (Nat.lt_of_succ_le hk)).inv

/-- Multi-step covariance equivalence: at every step `k ≤ N`, assembling the `n × n` blocks of
Algorithm 2 (`efficientRflsRun`) recovers the full `(L + 1)n × (L + 1)n` covariance of
Algorithm 1 (`fullRflsCov`). -/
theorem ofBlocks_efficientRflsRun_V {L n m : ℕ} (M : StateSpaceModel n m) (θ : ℕ → ℝ)
    (y : ℕ → Fin m → ℝ) {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ} (st₀ : EfficientRflsState L n)
    (hV₀ : V₀.PosDef) (hVeq : ofBlocks st₀.V = V₀) {N : ℕ}
    (hStep : ∀ k < N, ((nominalRiccatiCov M L (fullRflsCov M L θ V₀ k))⁻¹ -
      θ k • ((augH L n)ᵀ * augH L n)).PosDef) :
    ∀ k ≤ N, ofBlocks (efficientRflsRun M θ y st₀ k).V = fullRflsCov M L θ V₀ k := by
  have hPos := posDef_fullRflsCov_of_step M L θ hV₀ hStep
  intro k
  induction k with
  | zero =>
    intro _
    simpa using hVeq
  | succ k ih =>
    intro hk
    have hklt : k < N := Nat.lt_of_succ_le hk
    have ihk := ih (Nat.le_of_lt hklt)
    rw [efficientRflsRun_succ, fullRflsCov_succ]
    have hVk : (ofBlocks (efficientRflsRun M θ y st₀ k).V).PosDef := by
      rw [ihk]; exact hPos k (Nat.le_of_lt hklt)
    have hSk : ((nominalRiccatiCov M L (ofBlocks (efficientRflsRun M θ y st₀ k).V))⁻¹ -
        θ k • ((augH L n)ᵀ * augH L n)).PosDef := by
      rw [ihk]; exact hStep k hklt
    rw [ofBlocks_efficientRflsStep_V M (y k) hVk hSk, ihk]

/-- Multi-step prediction-mean equivalence: at every step `k ≤ N + 1`, Algorithm 2's `n`-vector
state prediction `xHat` equals block `0` of Algorithm 1's augmented mean `fullRflsMean`. -/
theorem efficientRflsRun_xHat {L n m : ℕ} (M : StateSpaceModel n m) (θ : ℕ → ℝ)
    (y : ℕ → Fin m → ℝ) (ξ₀ : AugIdx L n → ℝ) {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ}
    (st₀ : EfficientRflsState L n) (hV₀ : V₀.PosDef) (hx₀ : st₀.xHat = blockVec ξ₀ 0)
    (hVeq : ofBlocks st₀.V = V₀) {N : ℕ}
    (hStep : ∀ k < N, ((nominalRiccatiCov M L (fullRflsCov M L θ V₀ k))⁻¹ -
      θ k • ((augH L n)ᵀ * augH L n)).PosDef) :
    ∀ k ≤ N + 1,
      (efficientRflsRun M θ y st₀ k).xHat =
        blockVec (fullRflsMean M L (fullRflsCov M L θ V₀) y ξ₀ k) 0 := by
  have hVrun := ofBlocks_efficientRflsRun_V M θ y st₀ hV₀ hVeq hStep
  intro k
  induction k with
  | zero =>
    intro _
    simpa using hx₀
  | succ k ih =>
    intro hk
    have hkN : k ≤ N := Nat.le_of_succ_le_succ hk
    rw [efficientRflsRun_succ, fullRflsMean_succ,
      efficientRflsStep_xHat M (θ k) (y k) _ _ (ih (Nat.le_succ_of_le hkN)), hVrun k hkN]

/-- **Equivalence of Algorithm 2 and Algorithm 1**: for every smoothing time `t` with `L ≤ t + 1`
(i.e. `t ≥ L - 1`), Algorithm 2's Step 31 output (`efficientRflsEstimate`) equals Algorithm 1's
lag-`L` estimate `H̃ ξ̂_{t+1}`. -/
theorem efficientRflsEstimate_eq_augH_fullRflsMean {L n m : ℕ} (M : StateSpaceModel n m)
    (θ : ℕ → ℝ) (y : ℕ → Fin m → ℝ) (ξ₀ : AugIdx L n → ℝ)
    {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ} (st₀ : EfficientRflsState L n) (hV₀ : V₀.PosDef)
    (hx₀ : st₀.xHat = blockVec ξ₀ 0) (hVeq : ofBlocks st₀.V = V₀) {t : ℕ} (ht : L ≤ t + 1)
    (hStep : ∀ k < t, ((nominalRiccatiCov M L (fullRflsCov M L θ V₀ k))⁻¹ -
      θ k • ((augH L n)ᵀ * augH L n)).PosDef) :
    efficientRflsEstimate M θ y st₀ t =
      augH L n *ᵥ fullRflsMean M L (fullRflsCov M L θ V₀) y ξ₀ (t + 1) := by
  have hPos := posDef_fullRflsCov_of_step M L θ hV₀ hStep
  have hVrun := ofBlocks_efficientRflsRun_V M θ y st₀ hV₀ hVeq hStep
  have hxrun := efficientRflsRun_xHat M θ y ξ₀ st₀ hV₀ hx₀ hVeq hStep
  have hV0unit : ∀ j ∈ Finset.Icc (t + 1 - L) t,
      IsUnit (blockOf (fullRflsCov M L θ V₀ j) 0 0) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact (posDef_blockOf_diag (hPos j hj.2) 0).isUnit
  rw [augH_fullRflsMean_eq_sum_Icc M L (fullRflsCov M L θ V₀) y ξ₀ ht hV0unit,
    efficientRflsEstimate_def]
  have hbase : (efficientRflsRun M θ y st₀ (t + 1 - L)).xHat =
      blockVec (fullRflsMean M L (fullRflsCov M L θ V₀) y ξ₀ (t + 1 - L)) 0 :=
    hxrun (t + 1 - L) (Nat.sub_le _ _)
  rw [hbase]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hVj : ofBlocks (efficientRflsRun M θ y st₀ j).V = fullRflsCov M L θ V₀ j := hVrun j hj.2
  have hxj : (efficientRflsRun M θ y st₀ j).xHat =
      blockVec (fullRflsMean M L (fullRflsCov M L θ V₀) y ξ₀ j) 0 :=
    hxrun j (Nat.le_succ_of_le hj.2)
  have hblk : ∀ r c, (efficientRflsRun M θ y st₀ j).V r c =
      blockOf (fullRflsCov M L θ V₀ j) r c := by
    intro r c
    rw [← hVj, blockOf_ofBlocks]
  have hL0 : efficientGainZero M (efficientRflsRun M θ y st₀ j).V =
      rowBlock (kalmanFilterGain M L (fullRflsCov M L θ V₀ j)) 0 := by
    rw [efficientGainZero_def, rowBlock_kalmanFilterGain, hblk 0 0]
  split_ifs with hidx
  · rw [hblk _ 0, hblk 0 0, hL0, hxj]
  · rfl

/-! ### 5. Initial-Condition Independence (Eq. `\ref{set_init}` & Algorithm 2 Step 1) -/

/-- Block `0` of `fullRflsMean` is invariant to the arbitrary lower blocks `ξ₀^{(1..L)}` of `ξ₀`. -/
theorem blockVec_fullRflsMean_zero_eq_of_eq_zero {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : ℕ → Matrix (AugIdx L n) (AugIdx L n) ℝ) (y : ℕ → Fin m → ℝ)
    {ξ₀ ξ₀' : AugIdx L n → ℝ} (hξ : blockVec ξ₀ 0 = blockVec ξ₀' 0) (t : ℕ) :
    blockVec (fullRflsMean M L V y ξ₀ t) 0 = blockVec (fullRflsMean M L V y ξ₀' t) 0 := by
  induction t with
  | zero => simpa using hξ
  | succ t ih =>
    rw [fullRflsMean_succ, fullRflsMean_succ, blockVec_predictor_step_zero,
      blockVec_predictor_step_zero, ih]

/-- For every smoothing time `t` with `L ≤ t + 1`, the lag-`L` estimate `H̃ ξ̂_{t+1}` is invariant
to the arbitrary lower blocks `ξ₀^{(1..L)}` of `ξ₀`. -/
theorem augH_fullRflsMean_eq_of_eq_zero {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : ℕ → Matrix (AugIdx L n) (AugIdx L n) ℝ) (y : ℕ → Fin m → ℝ)
    {ξ₀ ξ₀' : AugIdx L n → ℝ} (hξ : blockVec ξ₀ 0 = blockVec ξ₀' 0) {t : ℕ} (ht : L ≤ t + 1) :
    augH L n *ᵥ fullRflsMean M L V y ξ₀ (t + 1) =
      augH L n *ᵥ fullRflsMean M L V y ξ₀' (t + 1) := by
  have hsL : t + 1 - L + L = t + 1 := Nat.sub_add_cancel ht
  have h1 : augH L n *ᵥ fullRflsMean M L V y ξ₀ (t + 1) =
      blockVec (fullRflsMean M L V y ξ₀ (t + 1 - L + L)) ⟨L, Nat.lt_succ_self L⟩ := by
    rw [augH_mulVec, hsL]; rfl
  have h2 : augH L n *ᵥ fullRflsMean M L V y ξ₀' (t + 1) =
      blockVec (fullRflsMean M L V y ξ₀' (t + 1 - L + L)) ⟨L, Nat.lt_succ_self L⟩ := by
    rw [augH_mulVec, hsL]; rfl
  rw [h1, h2, blockVec_fullRflsMean_add, blockVec_fullRflsMean_add,
    blockVec_fullRflsMean_zero_eq_of_eq_zero M L V y hξ (t + 1 - L)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rw [blockVec_fullRflsMean_zero_eq_of_eq_zero M L V y hξ]
  · rfl

private lemma blockDiag_step_posteriorCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V V' : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosSemidef) (hV' : V'.PosSemidef)
    {t : ℕ}
    (hzero : ∀ j k : Fin (L + 1), j.val ≤ t → t < k.val → blockOf V j k = 0)
    (hzero' : ∀ j k : Fin (L + 1), j.val ≤ t → t < k.val → blockOf V' j k = 0)
    (heq : ∀ j k : Fin (L + 1), j.val ≤ t → k.val ≤ t → blockOf V j k = blockOf V' j k) :
    (∀ j k : Fin (L + 1), j.val ≤ t → t < k.val → blockOf (posteriorCov M L V) j k = 0) ∧
    (∀ j k : Fin (L + 1), j.val ≤ t → t < k.val → blockOf (posteriorCov M L V') j k = 0) ∧
    (∀ j k : Fin (L + 1), j.val ≤ t → k.val ≤ t →
      blockOf (posteriorCov M L V) j k = blockOf (posteriorCov M L V') j k) := by
  have hV_symm : Vᵀ = V := hV.isHermitian.isSymm.eq
  have hV'_symm : V'ᵀ = V' := hV'.isHermitian.isSymm.eq
  have hzk : ∀ (U : Matrix (AugIdx L n) (AugIdx L n) ℝ), Uᵀ = U →
      (∀ j k : Fin (L + 1), j.val ≤ t → t < k.val → blockOf U j k = 0) →
      ∀ k : Fin (L + 1), t < k.val → blockOf U k 0 = 0 := by
    intro U hUs hz k hk
    have h0k := hz 0 k (Nat.zero_le t) hk
    have htr : blockOf U k 0 = (blockOf U 0 k)ᵀ := by rw [← blockOf_transpose, hUs]
    rw [htr, h0k, Matrix.transpose_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro j k hj hk
    rw [blockOf_posteriorCov M L hV, hzero j k hj hk, rowBlock_kalmanFilterGain,
      hzk V hV_symm hzero k hk]
    simp
  · intro j k hj hk
    rw [blockOf_posteriorCov M L hV', hzero' j k hj hk, rowBlock_kalmanFilterGain,
      hzk V' hV'_symm hzero' k hk]
    simp
  · intro j k hj hk
    rw [blockOf_posteriorCov M L hV, blockOf_posteriorCov M L hV', rowBlock_kalmanFilterGain,
      rowBlock_kalmanFilterGain, heq j k hj hk, heq j 0 hj (Nat.zero_le t),
      heq k 0 hk (Nat.zero_le t), heq 0 0 (Nat.zero_le t) (Nat.zero_le t)]

private lemma blockDiag_step_nominalRiccatiCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V V' : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosSemidef) (hV' : V'.PosSemidef)
    {t : ℕ}
    (hzero : ∀ j k : Fin (L + 1), j.val ≤ t → t < k.val → blockOf V j k = 0)
    (hzero' : ∀ j k : Fin (L + 1), j.val ≤ t → t < k.val → blockOf V' j k = 0)
    (heq : ∀ j k : Fin (L + 1), j.val ≤ t → k.val ≤ t → blockOf V j k = blockOf V' j k) :
    (∀ j k : Fin (L + 1), j.val ≤ t + 1 → t + 1 < k.val →
      blockOf (nominalRiccatiCov M L V) j k = 0) ∧
    (∀ j k : Fin (L + 1), j.val ≤ t + 1 → t + 1 < k.val →
      blockOf (nominalRiccatiCov M L V') j k = 0) ∧
    (∀ j k : Fin (L + 1), j.val ≤ t + 1 → k.val ≤ t + 1 →
      blockOf (nominalRiccatiCov M L V) j k = blockOf (nominalRiccatiCov M L V') j k) := by
  obtain ⟨hpz, hpz', hpeq⟩ := blockDiag_step_posteriorCov M L hV hV' hzero hzero' heq
  have hzeroP : ∀ (U : Matrix (AugIdx L n) (AugIdx L n) ℝ),
      (∀ j k : Fin (L + 1), j.val ≤ t → t < k.val → blockOf (posteriorCov M L U) j k = 0) →
      ∀ j k : Fin (L + 1), j.val ≤ t + 1 → t + 1 < k.val →
        blockOf (nominalRiccatiCov M L U) j k = 0 := by
    intro U hzp j k hj hk
    obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr (show k ≠ 0 by intro h; subst h; simp at hk)
    have hk' : t < k'.castSucc.val := by simpa using hk
    cases j using Fin.cases with
    | zero =>
      rw [blockOf_nominalRiccatiCov_zero_succ, hzp 0 k'.castSucc (Nat.zero_le t) hk',
        Matrix.mul_zero]
    | succ j' =>
      have hj' : j'.castSucc.val ≤ t := by
        simpa [Fin.val_castSucc, Fin.val_succ] using hj
      rw [blockOf_nominalRiccatiCov_succ_succ, hzp j'.castSucc k'.castSucc hj' hk']
  refine ⟨hzeroP V hpz, hzeroP V' hpz', ?_⟩
  intro j k hj hk
  cases j using Fin.cases with
  | zero =>
    cases k using Fin.cases with
    | zero =>
      rw [blockOf_nominalRiccatiCov_zero_zero, blockOf_nominalRiccatiCov_zero_zero,
        hpeq 0 0 (Nat.zero_le t) (Nat.zero_le t)]
    | succ k' =>
      have hk' : k'.castSucc.val ≤ t := by simpa [Fin.val_castSucc, Fin.val_succ] using hk
      rw [blockOf_nominalRiccatiCov_zero_succ, blockOf_nominalRiccatiCov_zero_succ,
        hpeq 0 k'.castSucc (Nat.zero_le t) hk']
  | succ j' =>
    have hj' : j'.castSucc.val ≤ t := by simpa [Fin.val_castSucc, Fin.val_succ] using hj
    cases k using Fin.cases with
    | zero =>
      rw [blockOf_nominalRiccatiCov_succ_zero, blockOf_nominalRiccatiCov_succ_zero,
        hpeq j'.castSucc 0 hj' (Nat.zero_le t)]
    | succ k' =>
      have hk' : k'.castSucc.val ≤ t := by simpa [Fin.val_castSucc, Fin.val_succ] using hk
      rw [blockOf_nominalRiccatiCov_succ_succ, blockOf_nominalRiccatiCov_succ_succ,
        hpeq j'.castSucc k'.castSucc hj' hk']

private lemma fullRflsCov_prefix_invariant {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (θ θ' : ℕ → ℝ) {V₀ V₀' : Matrix (AugIdx L n) (AugIdx L n) ℝ}
    (hV₀ : V₀.PosDef) (hV₀' : V₀'.PosDef)
    (h00 : blockOf V₀ 0 0 = blockOf V₀' 0 0)
    (h0k : ∀ k : Fin L, blockOf V₀ 0 k.succ = 0)
    (h0k' : ∀ k : Fin L, blockOf V₀' 0 k.succ = 0)
    (hStep : ∀ k < L, ((nominalRiccatiCov M L (fullRflsCov M L θ V₀ k))⁻¹ -
      θ k • ((augH L n)ᵀ * augH L n)).PosDef)
    (hStep' : ∀ k < L, ((nominalRiccatiCov M L (fullRflsCov M L θ' V₀' k))⁻¹ -
      θ' k • ((augH L n)ᵀ * augH L n)).PosDef) :
    ∀ t < L,
      (∀ j k : Fin (L + 1), j.val ≤ t → t < k.val →
        blockOf (fullRflsCov M L θ V₀ t) j k = 0) ∧
      (∀ j k : Fin (L + 1), j.val ≤ t → t < k.val →
        blockOf (fullRflsCov M L θ' V₀' t) j k = 0) ∧
      (∀ j k : Fin (L + 1), j.val ≤ t → k.val ≤ t →
        blockOf (fullRflsCov M L θ V₀ t) j k = blockOf (fullRflsCov M L θ' V₀' t) j k) := by
  have hPos := posDef_fullRflsCov_of_step M L θ hV₀ hStep
  have hPos' := posDef_fullRflsCov_of_step M L θ' hV₀' hStep'
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨?_, ?_, ?_⟩
    · intro j k hj hk
      have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
      obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr (show k ≠ 0 by intro h; subst h; simp at hk)
      subst hj0
      exact h0k k'
    · intro j k hj hk
      have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
      obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr (show k ≠ 0 by intro h; subst h; simp at hk)
      subst hj0
      exact h0k' k'
    · intro j k hj hk
      have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
      have hk0 : k = 0 := Fin.ext (Nat.eq_zero_of_le_zero hk)
      subst hj0; subst hk0
      exact h00
  | succ t ih =>
    intro htL
    have ht : t < L := Nat.lt_of_succ_lt htL
    obtain ⟨hz, hz', heq⟩ := ih ht
    have hVt := hPos t (Nat.le_of_lt ht)
    have hVt' := hPos' t (Nat.le_of_lt ht)
    obtain ⟨hPz, hPz', hPeq⟩ :=
      blockDiag_step_nominalRiccatiCov M L hVt.posSemidef hVt'.posSemidef hz hz' heq
    have hP := posDef_nominalRiccatiCov M L hVt
    have hP' := posDef_nominalRiccatiCov M L hVt'
    have hW : fullRflsCov M L θ V₀ (t + 1) =
        woodburyPerturbCov (nominalRiccatiCov M L (fullRflsCov M L θ V₀ t)) (θ t) := by
      rw [fullRflsCov_succ]
      refine inv_inv_sub_smul_augH_eq_woodburyPerturbCov hP.isUnit fun hθ ↦ ?_
      exact (isUnit_inv_sub_smul_augH_iff hP.isUnit hθ).mp (hStep t ht).isUnit
    have hW' : fullRflsCov M L θ' V₀' (t + 1) =
        woodburyPerturbCov (nominalRiccatiCov M L (fullRflsCov M L θ' V₀' t)) (θ' t) := by
      rw [fullRflsCov_succ]
      refine inv_inv_sub_smul_augH_eq_woodburyPerturbCov hP'.isUnit fun hθ ↦ ?_
      exact (isUnit_inv_sub_smul_augH_iff hP'.isUnit hθ).mp (hStep' t ht).isUnit
    have hnoPert : ∀ (P : Matrix (AugIdx L n) (AugIdx L n) ℝ) (r : ℝ),
        Pᵀ = P → (∀ j k : Fin (L + 1), j.val ≤ t + 1 → t + 1 < k.val → blockOf P j k = 0) →
        ∀ j k : Fin (L + 1), j.val ≤ t + 1 →
          blockOf (woodburyPerturbCov P r) j k = blockOf P j k := by
      intro P r hPs hzp j k hj
      by_cases hr : r = 0
      · subst hr; simp [woodburyPerturbCov_def]
      · rw [blockOf_woodburyPerturbCov_of_ne_zero hPs hr]
        have hlast : blockOf P j (Fin.last L) = 0 := hzp j (Fin.last L) hj (by simpa using htL)
        have htr : blockOf P (Fin.last L) j = 0 := by
          have : blockOf P (Fin.last L) j = (blockOf P j (Fin.last L))ᵀ := by
            rw [← blockOf_transpose, hPs]
          rw [this, hlast, Matrix.transpose_zero]
        rw [htr, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
    have hPs : (nominalRiccatiCov M L (fullRflsCov M L θ V₀ t))ᵀ =
        nominalRiccatiCov M L (fullRflsCov M L θ V₀ t) :=
      hP.isHermitian.isSymm.eq
    have hPs' : (nominalRiccatiCov M L (fullRflsCov M L θ' V₀' t))ᵀ =
        nominalRiccatiCov M L (fullRflsCov M L θ' V₀' t) :=
      hP'.isHermitian.isSymm.eq
    refine ⟨?_, ?_, ?_⟩
    · intro j k hj hk
      rw [hW, hnoPert _ _ hPs hPz j k hj, hPz j k hj hk]
    · intro j k hj hk
      rw [hW', hnoPert _ _ hPs' hPz' j k hj, hPz' j k hj hk]
    · intro j k hj hk
      rw [hW, hW', hnoPert _ _ hPs hPz j k hj, hnoPert _ _ hPs' hPz' j k hj, hPeq j k hj hk]

/-- **Eq. (`\ref{set_init}`) covariance invariance**: for `L ≥ 1`, under block-diagonal
initializations `V₀, V₀'` sharing the `(0, 0)` block, the full nominal prediction covariance
`P̃_L` at step `L - 1` is identical regardless of the arbitrary lower-right `★` blocks of `V₀` and
regardless of `θ_0, …, θ_{L-2}`. -/
theorem nominalRiccatiCov_lag_eq_of_init_eq {n m : ℕ} (M : StateSpaceModel n m) {L : ℕ}
    (hL : 1 ≤ L) (θ θ' : ℕ → ℝ) {V₀ V₀' : Matrix (AugIdx L n) (AugIdx L n) ℝ}
    (hV₀ : V₀.PosDef) (hV₀' : V₀'.PosDef)
    (h00 : blockOf V₀ 0 0 = blockOf V₀' 0 0)
    (h0k : ∀ k : Fin L, blockOf V₀ 0 k.succ = 0)
    (h0k' : ∀ k : Fin L, blockOf V₀' 0 k.succ = 0)
    (hStep : ∀ k < L, ((nominalRiccatiCov M L (fullRflsCov M L θ V₀ k))⁻¹ -
      θ k • ((augH L n)ᵀ * augH L n)).PosDef)
    (hStep' : ∀ k < L, ((nominalRiccatiCov M L (fullRflsCov M L θ' V₀' k))⁻¹ -
      θ' k • ((augH L n)ᵀ * augH L n)).PosDef) :
    nominalRiccatiCov M L (fullRflsCov M L θ V₀ (L - 1)) =
      nominalRiccatiCov M L (fullRflsCov M L θ' V₀' (L - 1)) := by
  have hlt : L - 1 < L := Nat.sub_lt hL Nat.one_pos
  have hPos := posDef_fullRflsCov_of_step M L θ hV₀ hStep
  have hPos' := posDef_fullRflsCov_of_step M L θ' hV₀' hStep'
  obtain ⟨hz, hz', heq⟩ :=
    fullRflsCov_prefix_invariant M L θ θ' hV₀ hV₀' h00 h0k h0k' hStep hStep' (L - 1) hlt
  obtain ⟨_, _, hPeq⟩ := blockDiag_step_nominalRiccatiCov M L
    (hPos (L - 1) (Nat.le_of_lt hlt)).posSemidef
    (hPos' (L - 1) (Nat.le_of_lt hlt)).posSemidef hz hz' heq
  rw [← ofBlocks_blockOf (nominalRiccatiCov M L (fullRflsCov M L θ V₀ (L - 1))),
    ← ofBlocks_blockOf (nominalRiccatiCov M L (fullRflsCov M L θ' V₀' (L - 1)))]
  congr 1
  funext j k
  exact hPeq j k (by omega) (by omega)

/-- **Eq. (`\ref{set_init}`) full post-lag covariance invariance**: if `V₀, V₀'` share the `(0, 0)`
block with zero `(0, k)` off-diagonal blocks and `θ, θ'` agree for all `k ≥ L - 1`, then
`fullRflsCov` agrees identically for all `t ≥ L`. -/
theorem fullRflsCov_eq_of_init_eq {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ) (θ θ' : ℕ → ℝ)
    {V₀ V₀' : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosDef) (hV₀' : V₀'.PosDef)
    (h00 : blockOf V₀ 0 0 = blockOf V₀' 0 0)
    (h0k : ∀ k : Fin L, blockOf V₀ 0 k.succ = 0)
    (h0k' : ∀ k : Fin L, blockOf V₀' 0 k.succ = 0)
    (hθ : ∀ k, L - 1 ≤ k → θ k = θ' k)
    (hStep : ∀ k < L, ((nominalRiccatiCov M L (fullRflsCov M L θ V₀ k))⁻¹ -
      θ k • ((augH L n)ᵀ * augH L n)).PosDef)
    (hStep' : ∀ k < L, ((nominalRiccatiCov M L (fullRflsCov M L θ' V₀' k))⁻¹ -
      θ' k • ((augH L n)ᵀ * augH L n)).PosDef) :
    ∀ t, L ≤ t → fullRflsCov M L θ V₀ t = fullRflsCov M L θ' V₀' t := by
  intro t ht
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction r with
  | zero =>
    rw [add_zero]
    cases L with
    | zero =>
      rw [fullRflsCov_zero, fullRflsCov_zero, ← ofBlocks_blockOf V₀, ← ofBlocks_blockOf V₀']
      congr 1
      funext j k
      have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
      subst hj; subst hk
      exact h00
    | succ L' =>
      have hlag : nominalRiccatiCov M (L' + 1) (fullRflsCov M (L' + 1) θ V₀ L') =
          nominalRiccatiCov M (L' + 1) (fullRflsCov M (L' + 1) θ' V₀' L') :=
        nominalRiccatiCov_lag_eq_of_init_eq M (Nat.succ_le_succ (Nat.zero_le L')) θ θ' hV₀ hV₀'
          h00 h0k h0k' hStep hStep'
      rw [fullRflsCov_succ, fullRflsCov_succ, hlag, hθ L' (by omega)]
  | succ r ih =>
    rw [show L + (r + 1) = (L + r) + 1 by omega, fullRflsCov_succ, fullRflsCov_succ, ih,
      hθ (L + r) (by omega)]

/-- **Eq. (`\ref{set_init}`) complete smoother invariance**: for every smoothing time `t` with
`L ≤ t + 1`, the lag-`L` smoothed estimate `H̃ ξ̂_{t+1}` is completely independent of the arbitrary
lower blocks of both `ξ₀` and `V₀` (and of `θ_0, …, θ_{L-2}`). -/
theorem augH_fullRflsMean_eq_of_init_eq {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (θ θ' : ℕ → ℝ) (y : ℕ → Fin m → ℝ) {ξ₀ ξ₀' : AugIdx L n → ℝ}
    {V₀ V₀' : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosDef) (hV₀' : V₀'.PosDef)
    (hξ : blockVec ξ₀ 0 = blockVec ξ₀' 0) (h00 : blockOf V₀ 0 0 = blockOf V₀' 0 0)
    (h0k : ∀ k : Fin L, blockOf V₀ 0 k.succ = 0)
    (h0k' : ∀ k : Fin L, blockOf V₀' 0 k.succ = 0)
    (hθ : ∀ k, L - 1 ≤ k → θ k = θ' k)
    (hStep : ∀ k < L, ((nominalRiccatiCov M L (fullRflsCov M L θ V₀ k))⁻¹ -
      θ k • ((augH L n)ᵀ * augH L n)).PosDef)
    (hStep' : ∀ k < L, ((nominalRiccatiCov M L (fullRflsCov M L θ' V₀' k))⁻¹ -
      θ' k • ((augH L n)ᵀ * augH L n)).PosDef)
    {t : ℕ} (ht : L ≤ t + 1) :
    augH L n *ᵥ fullRflsMean M L (fullRflsCov M L θ V₀) y ξ₀ (t + 1) =
      augH L n *ᵥ fullRflsMean M L (fullRflsCov M L θ' V₀') y ξ₀' (t + 1) := by
  have hpre := fullRflsCov_prefix_invariant M L θ θ' hV₀ hV₀' h00 h0k h0k' hStep hStep'
  have hpost := fullRflsCov_eq_of_init_eq M L θ θ' hV₀ hV₀' h00 h0k h0k' hθ hStep hStep'
  have hblk00 : ∀ s, blockOf (fullRflsCov M L θ V₀ s) 0 0 =
      blockOf (fullRflsCov M L θ' V₀' s) 0 0 := by
    intro s
    by_cases hs : s < L
    · exact (hpre s hs).2.2 0 0 (Nat.zero_le s) (Nat.zero_le s)
    · rw [hpost s (Nat.le_of_not_lt hs)]
  have hx0 : ∀ s, blockVec (fullRflsMean M L (fullRflsCov M L θ V₀) y ξ₀ s) 0 =
      blockVec (fullRflsMean M L (fullRflsCov M L θ' V₀') y ξ₀' s) 0 := by
    intro s
    induction s with
    | zero => simpa using hξ
    | succ s ih =>
      rw [fullRflsMean_succ, fullRflsMean_succ, blockVec_predictor_step_zero,
        blockVec_predictor_step_zero, rowBlock_kalmanFilterGain, rowBlock_kalmanFilterGain,
        hblk00 s, ih]
  have hsL : t + 1 - L + L = t + 1 := Nat.sub_add_cancel ht
  have h1 : augH L n *ᵥ fullRflsMean M L (fullRflsCov M L θ V₀) y ξ₀ (t + 1) =
      blockVec (fullRflsMean M L (fullRflsCov M L θ V₀) y ξ₀ (t + 1 - L + L))
        ⟨L, Nat.lt_succ_self L⟩ := by
    rw [augH_mulVec, hsL]; rfl
  have h2 : augH L n *ᵥ fullRflsMean M L (fullRflsCov M L θ' V₀') y ξ₀' (t + 1) =
      blockVec (fullRflsMean M L (fullRflsCov M L θ' V₀') y ξ₀' (t + 1 - L + L))
        ⟨L, Nat.lt_succ_self L⟩ := by
    rw [augH_mulVec, hsL]; rfl
  rw [h1, h2, blockVec_fullRflsMean_add, blockVec_fullRflsMean_add, hx0 (t + 1 - L)]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hi1 : i < L + 1 := Nat.lt_succ_of_lt hi
  simp only [hi1, ↓reduceDIte]
  rw [rowBlock_kalmanFilterGain, rowBlock_kalmanFilterGain, hx0, hblk00]
  have hbi0 : blockOf (fullRflsCov M L θ V₀ (t + 1 - L + i)) ⟨i, hi1⟩ 0 =
      blockOf (fullRflsCov M L θ' V₀' (t + 1 - L + i)) ⟨i, hi1⟩ 0 := by
    by_cases hlt : t + 1 - L + i < L
    · exact (hpre _ hlt).2.2 ⟨i, hi1⟩ 0 (Nat.le_add_left i _) (Nat.zero_le _)
    · rw [hpost _ (Nat.le_of_not_lt hlt)]
  rw [hbi0]

end Papers.arxiv_2210_16802
