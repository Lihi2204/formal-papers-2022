module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoshu Zeng, Roger Ghanem, "Projection
   pursuit adaptation on polynomial chaos expansions", arXiv:2211.13420,
   https://arxiv.org/abs/2211.13420, DOI: https://doi.org/10.1016/j.cma.2022.115845. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13420.ClassicalGaussianAdaptation
public import Papers.arxiv_2211_13420.ReducedAdaptationAndStopping

/-!
# Accelerated Gaussian Adaptation and Sequentially Optimized Adaptation (`arXiv:2211.13420`, §2.2.3)

Formalization of Section 2.2.3 ("Accelerated adaptation", lines 326–408, `\eqref{eq:pilot}`,
`\eqref{eq:1d_adapt}`, and workflow Figure `\ref{workflow}`) of Xiaoshu Zeng and Roger Ghanem,
*Projection pursuit adaptation on polynomial chaos expansions* (`arXiv:2211.13420`,
`PPA.tex`):

## Main declarations

- **Accelerated Method 1 (first-order projection & pilot correction, lines 329–365)**:
  `Papers.«arxiv-2211.13420».projFirstOrderBack`,
  `Papers.«arxiv-2211.13420».projFirstOrderForward`,
  `Papers.«arxiv-2211.13420».projFirstOrderBack_rankOne_eq`,
  `Papers.«arxiv-2211.13420».rankOneGaussianCoeffError_eq`,
  `Papers.«arxiv-2211.13420».projFirstOrderBack_comp_forward_eq`,
  `Papers.«arxiv-2211.13420».pceCoeff_rowOrthonormalL2Isometry_truncatedPCE_one_zero`,
  `Papers.«arxiv-2211.13420».pceCoeff_rowOrthonormalL2Isometry_truncatedPCE_one_eIdx`,
  `Papers.«arxiv-2211.13420».gaussianCoeffs_rowOrthonormalL2Isometry_truncatedPCE_one`,
  `Papers.«arxiv-2211.13420».pceCoeff_rotatedPCE_zero`,
  `Papers.«arxiv-2211.13420».pceCoeff_rotatedPCE_eIdx`,
  `Papers.«arxiv-2211.13420».pceCoeff_rotatedPCE_eIdx_castLE`,
  `Papers.«arxiv-2211.13420».correctOrderOneCoeffs`,
  `Papers.«arxiv-2211.13420».correctOrderOneCoeffs_eq_pceCoeff_rotatedPCE`,
  `Papers.«arxiv-2211.13420».zeroPad_vs_method1_quadratic_witness`,
  `Papers.«arxiv-2211.13420».zeroPadAdaptedQoI_bias_and_method1_correction_witness`.
- **Accelerated Method 2 & Sequentially Optimized Adaptation (SOA, lines 366–408, Figure
  `\ref{workflow}`)**:
  `Papers.«arxiv-2211.13420».rowOfUnitVec`,
  `Papers.«arxiv-2211.13420».rowOfUnitVec_mul_transpose_iff`,
  `Papers.«arxiv-2211.13420».norm_transpose_mulVec_of_rowOrthonormal`,
  `Papers.«arxiv-2211.13420».adapted1dPceEval`,
  `Papers.«arxiv-2211.13420».adapted1dPceEval_eq_rotated`,
  `Papers.«arxiv-2211.13420».soaL2Objective`,
  `Papers.«arxiv-2211.13420».soaL2Objective_nonneg`,
  `Papers.«arxiv-2211.13420».soaL2Objective_eq_reduced_sub_of_mem_rowSpan`,
  `Papers.«arxiv-2211.13420».soaStageStep`,
  `Papers.«arxiv-2211.13420».soaStageStep_mul_transpose`,
  `Papers.«arxiv-2211.13420».soaStageStep_row_zero`,
  `Papers.«arxiv-2211.13420».soaConverged`,
  `Papers.«arxiv-2211.13420».soaL2Objective_witness_fin2`.

## Source correspondence

- `PPA.tex` Section 2.2.3 (lines 326–408): Method 1 first-order projection and pilot correction
  (lines 329–365) and Method 2 sequentially optimized adaptation (SOA) objective and iterative
  workflow (lines 366–408, Figure `\ref{workflow}`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2211_13420

local notation "γ[" ι "]" =>
  Measure.pi (fun _ : ι ↦ (ProbabilityTheory.gaussianReal 0 1 : Measure ℝ))

private lemma coeFn_sum_smul_lp_accel {ι α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (s : Finset ι) (c : ι → ℝ) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, c i • f i : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ]
      fun x ↦ ∑ i ∈ s, c i * (f i : α → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | @insert j t hjt ih =>
    simp only [Finset.sum_insert hjt]
    have hadd := Lp.coeFn_add (c j • f j) (∑ m ∈ t, c m • f m)
    have hsmul := Lp.coeFn_smul (c j) (f j)
    filter_upwards [hadd, hsmul, ih] with x hxadd hxsmul hxih
    rw [hxadd, Pi.add_apply, hxsmul, Pi.smul_apply, smul_eq_mul, hxih]

/-! ### Section 1: Accelerated Method 1 (first-order projection & pilot correction) -/

/-- Backward projection of an `r`-dimensional first-order coefficient vector `v_r` to `d`
dimensions via `A_rᵀ *ᵥ v_r`. -/
def projFirstOrderBack {r d : ℕ} (A_r : Matrix (Fin r) (Fin d) ℝ) (v_r : Fin r → ℝ) :
    Fin d → ℝ :=
  A_rᵀ *ᵥ v_r

lemma projFirstOrderBack_def {r d : ℕ} (A_r : Matrix (Fin r) (Fin d) ℝ) (v_r : Fin r → ℝ) :
    projFirstOrderBack A_r v_r = A_rᵀ *ᵥ v_r := rfl

@[simp, grind =]
lemma projFirstOrderBack_apply {r d : ℕ} (A_r : Matrix (Fin r) (Fin d) ℝ) (v_r : Fin r → ℝ)
    (j : Fin d) : projFirstOrderBack A_r v_r j = ∑ i : Fin r, A_r i j * v_r i := by
  simp [projFirstOrderBack, Matrix.mulVec, dotProduct]

/-- Forward projection of a `d`-dimensional first-order coefficient vector `v` onto the
`r`-dimensional adapted subspace via `A_r *ᵥ v`. -/
def projFirstOrderForward {r d : ℕ} (A_r : Matrix (Fin r) (Fin d) ℝ) (v : Fin d → ℝ) :
    Fin r → ℝ :=
  A_r *ᵥ v

lemma projFirstOrderForward_def {r d : ℕ} (A_r : Matrix (Fin r) (Fin d) ℝ) (v : Fin d → ℝ) :
    projFirstOrderForward A_r v = A_r *ᵥ v := rfl

@[simp, grind =]
lemma projFirstOrderForward_apply {r d : ℕ} (A_r : Matrix (Fin r) (Fin d) ℝ) (v : Fin d → ℝ)
    (i : Fin r) : projFirstOrderForward A_r v i = ∑ j : Fin d, A_r i j * v j := by
  simp [projFirstOrderForward, Matrix.mulVec, dotProduct]

/-- In the rank-1 case (`r = 1`) where the unique row of `A_r` is `v / ‖v‖`, projecting `![y1]`
back yields `(y1 / ‖v‖) • v`. -/
theorem projFirstOrderBack_rankOne_eq {d : ℕ} {A_r : Matrix (Fin 1) (Fin d) ℝ} {v : Fin d → ℝ}
    (hrow : A_r 0 = (‖WithLp.toLp 2 v‖)⁻¹ • v) (y1 : ℝ) :
    projFirstOrderBack A_r ![y1] = (y1 / ‖WithLp.toLp 2 v‖) • v := by
  ext j
  simp only [projFirstOrderBack_apply, Fin.sum_univ_one, Matrix.cons_val_zero, hrow,
    Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Rank-1 Gaussian coefficient error formula `v - A_rᵀ ![y1] = (1 - y1 / ‖v‖) • v`. -/
theorem rankOneGaussianCoeffError_eq {d : ℕ} {A_r : Matrix (Fin 1) (Fin d) ℝ} {v : Fin d → ℝ}
    (hrow : A_r 0 = (‖WithLp.toLp 2 v‖)⁻¹ • v) (y1 : ℝ) :
    v - projFirstOrderBack A_r ![y1] = (1 - y1 / ‖WithLp.toLp 2 v‖) • v := by
  rw [projFirstOrderBack_rankOne_eq hrow y1, sub_smul, one_smul]

/-- For a full orthogonal `d × d` matrix `A` (`A * Aᵀ = 1`), backward-after-forward projection is
the identity on `ℝ^d`. -/
theorem projFirstOrderBack_comp_forward_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) (v : Fin d → ℝ) :
    projFirstOrderBack A (projFirstOrderForward A v) = v := by
  rw [projFirstOrderBack_def, projFirstOrderForward_def, Matrix.mulVec_mulVec,
    transpose_mul_self_eq_one hA, Matrix.one_mulVec]

private lemma rowOrthonormalL2Isometry_truncatedPCE_one_eq_sum {r d : ℕ}
    {A_r : Matrix (Fin r) (Fin d) ℝ} (hAr : A_r * A_rᵀ = 1) (Y_r : Lp ℝ 2 γ[Fin r]) :
    rowOrthonormalL2Isometry hAr (truncatedPCE 1 Y_r) =
      pceCoeff Y_r 0 • TauCeti.gaussianHermitePiBasis ℝ (Fin d) 0 +
        ∑ j : Fin d,
          projFirstOrderBack A_r (gaussianCoeffs Y_r) j •
            TauCeti.gaussianHermitePiBasis ℝ (Fin d) (eIdx j) := by
  apply Lp.ext
  have hiso := coeFn_rowOrthonormalL2Isometry hAr (truncatedPCE 1 Y_r)
  have hpull := (measurePreserving_mulVec_gaussian hAr).quasiMeasurePreserving.ae_eq_comp
    (coeFn_truncatedPCE_one Y_r)
  have hadd := Lp.coeFn_add
    (pceCoeff Y_r 0 • TauCeti.gaussianHermitePiBasis ℝ (Fin d) 0)
    (∑ j : Fin d,
      projFirstOrderBack A_r (gaussianCoeffs Y_r) j •
        TauCeti.gaussianHermitePiBasis ℝ (Fin d) (eIdx j))
  have hsmul0 := Lp.coeFn_smul (pceCoeff Y_r 0)
    (TauCeti.gaussianHermitePiBasis ℝ (Fin d) (0 : Fin d → ℕ))
  have hsum_lp := coeFn_sum_smul_lp_accel (Finset.univ : Finset (Fin d))
    (fun j ↦ projFirstOrderBack A_r (gaussianCoeffs Y_r) j)
    (fun j ↦ TauCeti.gaussianHermitePiBasis ℝ (Fin d) (eIdx j))
  have hb0 := coeFn_gaussianHermitePiBasis_eq_normHermiteFun (d := d) (0 : Fin d → ℕ)
  have hbe : ∀ᵐ x ∂γ[Fin d], ∀ j : Fin d,
      (TauCeti.gaussianHermitePiBasis ℝ (Fin d) (eIdx j) : (Fin d → ℝ) → ℝ) x = x j :=
    ae_all_iff.mpr fun j ↦ by
      filter_upwards [coeFn_gaussianHermitePiBasis_eq_normHermiteFun (d := d) (eIdx j)] with x hx
      rw [hx, normHermiteFun_eIdx]
  filter_upwards [hiso, hpull, hadd, hsmul0, hsum_lp, hb0, hbe] with
    x hx1 hx2 hx3 hx4 hx5 hx6 hx7
  dsimp only [Function.comp_apply] at hx2
  rw [hx1, hx2, hx3, Pi.add_apply, hx4, Pi.smul_apply, smul_eq_mul, hx6, normHermiteFun_zero,
    mul_one, hx5]
  congr 1
  simp only [Matrix.mulVec, dotProduct, projFirstOrderBack_apply, gaussianCoeffs_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hx7 i]
  ring

/-- Pulling back the order-1 `r`-dimensional adapted PCE `truncatedPCE 1 Y_r` along a
row-orthonormal projection `A_r` (`A_r * A_rᵀ = 1`) preserves the constant (`0`-th) PCE
coefficient in `L²(γ^d)`. -/
theorem pceCoeff_rowOrthonormalL2Isometry_truncatedPCE_one_zero {r d : ℕ}
    {A_r : Matrix (Fin r) (Fin d) ℝ} (hAr : A_r * A_rᵀ = 1) (Y_r : Lp ℝ 2 γ[Fin r]) :
    pceCoeff (rowOrthonormalL2Isometry hAr (truncatedPCE 1 Y_r)) 0 = pceCoeff Y_r 0 := by
  have hortho := (TauCeti.gaussianHermitePiBasis ℝ (Fin d)).orthonormal
  rw [rowOrthonormalL2Isometry_truncatedPCE_one_eq_sum hAr Y_r, pceCoeff_eq_inner,
    inner_add_left, real_inner_smul_left, orthonormal_iff_ite.mp hortho, ite_eq_left rfl,
    mul_one, sum_inner]
  have hzero : (∑ j : Fin d,
      inner ℝ
        (projFirstOrderBack A_r (gaussianCoeffs Y_r) j •
          TauCeti.gaussianHermitePiBasis ℝ (Fin d) (eIdx j))
        (TauCeti.gaussianHermitePiBasis ℝ (Fin d) 0)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [real_inner_smul_left, orthonormal_iff_ite.mp hortho, ite_eq_right (eIdx_ne_zero j),
      mul_zero]
  rw [hzero, add_zero]

/-- Projecting the order-1 `r`-dimensional adapted PCE `truncatedPCE 1 Y_r` back to `L²(γ^d)`
along a row-orthonormal matrix `A_r` (`A_r * A_rᵀ = 1`) yields degree-1 Hermite coefficients
`projFirstOrderBack A_r (gaussianCoeffs Y_r)`. -/
theorem pceCoeff_rowOrthonormalL2Isometry_truncatedPCE_one_eIdx {r d : ℕ}
    {A_r : Matrix (Fin r) (Fin d) ℝ} (hAr : A_r * A_rᵀ = 1) (Y_r : Lp ℝ 2 γ[Fin r]) (k : Fin d) :
    pceCoeff (rowOrthonormalL2Isometry hAr (truncatedPCE 1 Y_r)) (eIdx k) =
      projFirstOrderBack A_r (gaussianCoeffs Y_r) k := by
  have hortho := (TauCeti.gaussianHermitePiBasis ℝ (Fin d)).orthonormal
  rw [rowOrthonormalL2Isometry_truncatedPCE_one_eq_sum hAr Y_r, pceCoeff_eq_inner,
    inner_add_left, real_inner_smul_left, orthonormal_iff_ite.mp hortho,
    ite_eq_right (eIdx_ne_zero k).symm, mul_zero, zero_add, sum_inner]
  rw [Finset.sum_eq_single k]
  · rw [real_inner_smul_left, orthonormal_iff_ite.mp hortho, ite_eq_left rfl, mul_one]
  · intro j _ hjk
    rw [real_inner_smul_left, orthonormal_iff_ite.mp hortho,
      ite_eq_right (eIdx_injective.ne hjk), mul_zero]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- Vector form of original-space order-1 projection: the first-order Gaussian coefficient vector
of `rowOrthonormalL2Isometry hAr (truncatedPCE 1 Y_r)` equals
`projFirstOrderBack A_r (gaussianCoeffs Y_r)`. -/
theorem gaussianCoeffs_rowOrthonormalL2Isometry_truncatedPCE_one {r d : ℕ}
    {A_r : Matrix (Fin r) (Fin d) ℝ} (hAr : A_r * A_rᵀ = 1) (Y_r : Lp ℝ 2 γ[Fin r]) :
    gaussianCoeffs (rowOrthonormalL2Isometry hAr (truncatedPCE 1 Y_r)) =
      projFirstOrderBack A_r (gaussianCoeffs Y_r) := by
  ext k
  exact pceCoeff_rowOrthonormalL2Isometry_truncatedPCE_one_eIdx hAr Y_r k

/-- Rotation invariance of the constant (`0`-th) PCE coefficient under `rotatedPCE`. -/
theorem pceCoeff_rotatedPCE_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (Y : Lp ℝ 2 γ[Fin d]) : pceCoeff (rotatedPCE hA Y) 0 = pceCoeff Y 0 := by
  rw [pceCoeff_rotatedPCE_eq_inner, pceCoeff_eq_inner]
  have hzero : rotatedNormHermiteFun A (0 : Fin d → ℕ) = normHermiteFun (0 : Fin d → ℕ) := by
    ext x
    rw [rotatedNormHermiteFun_apply, normHermiteFun_zero, normHermiteFun_zero]
  have hbasis : rotatedHermiteBasis hA (0 : Fin d → ℕ) =
      TauCeti.gaussianHermitePiBasis ℝ (Fin d) (0 : Fin d → ℕ) := by
    apply Lp.ext
    filter_upwards [coeFn_rotatedHermiteBasis_eq hA 0,
      coeFn_gaussianHermitePiBasis_eq_normHermiteFun (d := d) 0] with x hx1 hx2
    rw [hx1, hx2, hzero]
  rw [hbasis]

/-- Exactness of projected pilot coefficients: the degree-1 coefficients of `rotatedPCE hA Y`
equal `projFirstOrderForward A (gaussianCoeffs Y)` (`= A *ᵥ gaussianCoeffs Y`). -/
theorem pceCoeff_rotatedPCE_eIdx {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (Y : Lp ℝ 2 γ[Fin d]) (k : Fin d) :
    pceCoeff (rotatedPCE hA Y) (eIdx k) = projFirstOrderForward A (gaussianCoeffs Y) k := by
  rw [pceCoeff_rotatedPCE_eq_inner, projFirstOrderForward_apply]
  have hrot_basis :
      rotatedHermiteBasis hA (eIdx k) =
        ∑ j : Fin d, A k j • TauCeti.gaussianHermitePiBasis ℝ (Fin d) (eIdx j) := by
    apply Lp.ext
    have hcoord : ∀ j : Fin d,
        ((TauCeti.gaussianHermitePiBasis ℝ (Fin d) (eIdx j) : Lp ℝ 2 γ[Fin d]) :
          (Fin d → ℝ) → ℝ) =ᵐ[γ[Fin d]] fun x ↦ x j := by
      intro j
      filter_upwards [coeFn_gaussianHermitePiBasis_eq_normHermiteFun (d := d) (eIdx j)] with x hx
      rw [hx, normHermiteFun_eIdx]
    have hfin : ∀ᵐ x ∂γ[Fin d], ∀ j : Fin d,
        (TauCeti.gaussianHermitePiBasis ℝ (Fin d) (eIdx j) : (Fin d → ℝ) → ℝ) x = x j :=
      ae_all_iff.mpr hcoord
    have hsum_lp := coeFn_sum_smul_lp_accel (Finset.univ : Finset (Fin d)) (fun j ↦ A k j)
      (fun j ↦ TauCeti.gaussianHermitePiBasis ℝ (Fin d) (eIdx j))
    filter_upwards [coeFn_rotatedHermiteBasis_eq hA (eIdx k), hsum_lp, hfin] with x hx1 hx2 hx3
    rw [hx1, hx2, rotatedNormHermiteFun_apply, normHermiteFun_eIdx]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hx3 j]
  rw [hrot_basis, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right, ← pceCoeff_eq_inner, gaussianCoeffs_apply]

/-- Exactness of projected pilot coefficients on the `r`-dimensional submatrix `subRowMatrix h A`:
for every `j : Fin r`, the `(Fin.castLE h j)`-th rotated degree-1 PCE coefficient equals
`projFirstOrderForward (subRowMatrix h A) (gaussianCoeffs Y) j`. -/
theorem pceCoeff_rotatedPCE_eIdx_castLE {r d : ℕ} (h : r ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) (Y : Lp ℝ 2 γ[Fin d]) (j : Fin r) :
    pceCoeff (rotatedPCE hA Y) (eIdx (Fin.castLE h j)) =
      projFirstOrderForward (subRowMatrix h A) (gaussianCoeffs Y) j := by
  rw [pceCoeff_rotatedPCE_eIdx hA Y (Fin.castLE h j), projFirstOrderForward_apply,
    projFirstOrderForward_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [subRowMatrix_apply]

/-- Accelerated pilot-based coefficient correction: given `r`-dimensional PCE coefficients `c_r`,
original-space zero-th coefficient `y0`, and original-space first-order Gaussian coefficients `v`,
replaces degree-0 and degree-1 entries of `c_r` with the projected pilot coefficients `y0` and
`projFirstOrderForward A_r v` while keeping higher-degree entries unchanged. -/
def correctOrderOneCoeffs {r d : ℕ} (A_r : Matrix (Fin r) (Fin d) ℝ) (y0 : ℝ) (v : Fin d → ℝ)
    (c_r : (Fin r → ℕ) → ℝ) (β : Fin r → ℕ) : ℝ :=
  if β = 0 then y0
  else if ProbabilityTheory.multiIndexDeg β = 1 then
    ∑ j : Fin r, if β = eIdx j then projFirstOrderForward A_r v j else 0
  else c_r β

lemma correctOrderOneCoeffs_def {r d : ℕ} (A_r : Matrix (Fin r) (Fin d) ℝ) (y0 : ℝ)
    (v : Fin d → ℝ) (c_r : (Fin r → ℕ) → ℝ) :
    correctOrderOneCoeffs A_r y0 v c_r = fun β ↦
      if β = 0 then y0
      else if ProbabilityTheory.multiIndexDeg β = 1 then
        ∑ j : Fin r, if β = eIdx j then projFirstOrderForward A_r v j else 0
      else c_r β := rfl

@[simp]
lemma correctOrderOneCoeffs_zero {r d : ℕ} (A_r : Matrix (Fin r) (Fin d) ℝ) (y0 : ℝ)
    (v : Fin d → ℝ) (c_r : (Fin r → ℕ) → ℝ) :
    correctOrderOneCoeffs A_r y0 v c_r 0 = y0 := by
  simp [correctOrderOneCoeffs]

@[simp]
lemma correctOrderOneCoeffs_eIdx {r d : ℕ} (A_r : Matrix (Fin r) (Fin d) ℝ) (y0 : ℝ)
    (v : Fin d → ℝ) (c_r : (Fin r → ℕ) → ℝ) (j : Fin r) :
    correctOrderOneCoeffs A_r y0 v c_r (eIdx j) = projFirstOrderForward A_r v j := by
  have hne0 : eIdx j ≠ 0 := eIdx_ne_zero j
  have hdeg : ProbabilityTheory.multiIndexDeg (eIdx j) = 1 := multiIndexDeg_eIdx j
  dsimp only [correctOrderOneCoeffs]
  rw [ite_eq_right hne0, ite_eq_left hdeg]
  rw [Finset.sum_eq_single j]
  · simp
  · intro m _ hmj
    simp [eIdx_inj, hmj.symm]
  · intro hm
    exact False.elim (hm (Finset.mem_univ j))

/-- On all degree-`≤ 1` multi-indices `β ∈ pceIndexSet r 1`, the corrected coefficients
`correctOrderOneCoeffs (subRowMatrix h A) (pceCoeff Y 0) (gaussianCoeffs Y) c_r β` coincide
with the exact rotated PCE coefficients `pceCoeff (rotatedPCE hA Y) (zeroPadMultiIndex β)`. -/
theorem correctOrderOneCoeffs_eq_pceCoeff_rotatedPCE {r d : ℕ} (h : r ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1) (Y : Lp ℝ 2 γ[Fin d])
    (c_r : (Fin r → ℕ) → ℝ) {β : Fin r → ℕ} (hβ : β ∈ pceIndexSet r 1) :
    correctOrderOneCoeffs (subRowMatrix h A) (pceCoeff Y 0) (gaussianCoeffs Y) c_r β =
      pceCoeff (rotatedPCE hA Y) (zeroPadMultiIndex (d := d) β) := by
  rcases pceIndexSet_one_cases hβ with rfl | ⟨j, rfl⟩
  · have hz : zeroPadMultiIndex (d := d) (0 : Fin r → ℕ) = 0 := by
      ext k; by_cases hk : k.1 < r
      · rw [show k = Fin.castLE h ⟨k.1, hk⟩ from Fin.ext rfl, zeroPadMultiIndex_castLE]; rfl
      · rw [zeroPadMultiIndex_of_le _ (Nat.le_of_not_lt hk)]; rfl
    rw [correctOrderOneCoeffs_zero, hz, pceCoeff_rotatedPCE_zero hA Y]
  · have he : zeroPadMultiIndex (d := d) (eIdx j) = eIdx (Fin.castLE h j) := by
      ext k; by_cases hk : k.1 < r
      · rw [show k = Fin.castLE h ⟨k.1, hk⟩ from Fin.ext rfl, zeroPadMultiIndex_castLE]
        simp [eIdx_apply, Fin.ext_iff]
      · rw [zeroPadMultiIndex_of_le _ (Nat.le_of_not_lt hk)]
        have hne : k ≠ Fin.castLE h j := fun heq ↦ hk (heq ▸ j.isLt)
        simp [eIdx_apply, hne]
    rw [correctOrderOneCoeffs_eIdx, he, pceCoeff_rotatedPCE_eIdx_castLE h hA Y j]

/-- Witness on `Fin 2` separating quadratic zero-padding from degree-1 projection: for `Y` summing
the `eIdx 0` and `α₂ = ![2, 0]` Hermite modes, `projFirstOrderForward` recovers the rotated
degree-1 projections under every orthogonal `A`, while `truncatedPCE 1 Y` (and its rotation) zeroes
out the quadratic mode `α₂`, whereas `liftAdaptedCoeffs` preserves the quadratic coefficient `1`. -/
theorem zeroPad_vs_method1_quadratic_witness :
    let α₂ : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 else 0
    let Y : Lp ℝ 2 γ[Fin 2] :=
      TauCeti.gaussianHermitePiBasis ℝ (Fin 2) (eIdx 0) +
        TauCeti.gaussianHermitePiBasis ℝ (Fin 2) α₂
    let c₁ : (Fin 1 → ℕ) → ℝ := fun β ↦ if β 0 = 1 ∨ β 0 = 2 then 1 else 0
    gaussianCoeffs Y = ![1, 0] ∧
      pceCoeff Y α₂ = 1 ∧
      pceCoeff (truncatedPCE 1 Y) α₂ = 0 ∧
      (∀ {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A * Aᵀ = 1),
        (∀ k : Fin 2,
          pceCoeff (rotatedPCE hA (truncatedPCE 1 Y)) (eIdx k) =
            projFirstOrderForward A (gaussianCoeffs Y) k) ∧
          pceCoeff (rotatedPCE hA (truncatedPCE 1 Y)) α₂ = 0) ∧
      liftAdaptedCoeffs (by decide : 1 ≤ 2) c₁ α₂ = 1 := by
  intro α₂ Y c₁
  have hne : eIdx (0 : Fin 2) ≠ α₂ := by
    intro h
    have h0 := congr_fun h 0
    simp [eIdx_apply, α₂] at h0
  have hortho := (TauCeti.gaussianHermitePiBasis ℝ (Fin 2)).orthonormal
  have hpce : ∀ γ : Fin 2 → ℕ, pceCoeff Y γ =
      (if γ = eIdx 0 then 1 else 0) + (if γ = α₂ then 1 else 0) := by
    intro γ
    simp only [Y, pceCoeff_eq_inner, inner_add_left]
    rw [orthonormal_iff_ite.mp hortho, orthonormal_iff_ite.mp hortho]
    simp only [eq_comm]
  have hgauss : gaussianCoeffs Y = ![1, 0] := by
    ext i
    simp only [gaussianCoeffs_apply, hpce]
    fin_cases i
    · simp [hne]
    · have hi1 : eIdx (1 : Fin 2) ≠ eIdx 0 := by simp [eIdx_inj]
      have hi2 : eIdx (1 : Fin 2) ≠ α₂ := by
        intro h; have h0 := congr_fun h 0; simp [eIdx_apply, α₂] at h0
      simp [hi1, hi2]
  have hYα : pceCoeff Y α₂ = 1 := by rw [hpce]; simp [hne.symm]
  have hα₂_not_mem : α₂ ∉ pceIndexSet 2 1 := by
    intro hmem
    rw [mem_pceIndexSet_iff, ProbabilityTheory.multiIndexDeg_apply, Fin.sum_univ_two] at hmem
    norm_num [α₂] at hmem
  have htrunc : pceCoeff (truncatedPCE 1 Y) α₂ = 0 := by
    rw [pceCoeff_truncatedPCE, ite_eq_right]
    exact fun hmem ↦ False.elim (hα₂_not_mem hmem)
  have hrot : ∀ {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A * Aᵀ = 1),
      (∀ k : Fin 2,
        pceCoeff (rotatedPCE hA (truncatedPCE 1 Y)) (eIdx k) =
          projFirstOrderForward A (gaussianCoeffs Y) k) ∧
        pceCoeff (rotatedPCE hA (truncatedPCE 1 Y)) α₂ = 0 := fun hA ↦ by
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [rotatedPCE_truncatedPCE, pceCoeff_truncatedPCE,
        ite_eq_left (eIdx_mem_pceIndexSet_one k), pceCoeff_rotatedPCE_eIdx hA Y k]
    · rw [rotatedPCE_truncatedPCE, pceCoeff_truncatedPCE, ite_eq_right]
      exact fun hmem ↦ False.elim (hα₂_not_mem hmem)
  have hlift : liftAdaptedCoeffs (by decide : 1 ≤ 2) c₁ α₂ = 1 := by
    have hα₂_eq : α₂ = zeroPadMultiIndex (d := 2) (fun _ : Fin 1 ↦ 2) := by
      rw [zeroPadMultiIndex_def]; ext i; fin_cases i <;> simp [α₂]
    rw [hα₂_eq, liftAdaptedCoeffs_zeroPadMultiIndex]
    simp [c₁]
  exact ⟨hgauss, hYα, htrunc, hrot, hlift⟩

/-- Genuine zero-padding bias and Method 1 pilot-correction witness on `Fin 2` (`r = 1`):
for `f(x) = x 0 + x 1 ^ 2 + x 0 * x 1 ^ 2` and `A = 1`, setting `x 1 = 0` in `zeroPadAdaptedQoI A f`
kills both `x 1 ^ 2` and `x 0 * x 1 ^ 2`, biasing `pceCoeff Y₁ 0` from `1` to `0` and
`pceCoeff Y₁ (eIdx 0)` from `2` to `1` (giving rank-1 backward-projection error `![1, 0] ≠ 0`),
while `correctOrderOneCoeffs` recovers `1` at `0` and `2` at `eIdx 0`, matching
`pceCoeff (rotatedPCE hA Y)` on `pceIndexSet 1 1`. -/
theorem zeroPadAdaptedQoI_bias_and_method1_correction_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A₁ : Matrix (Fin 1) (Fin 2) ℝ := subRowMatrix (by decide : 1 ≤ 2) A
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1 ^ 2 + x 0 * x 1 ^ 2
    let b := TauCeti.gaussianHermitePiBasis ℝ (Fin 2)
    let Y : Lp ℝ 2 γ[Fin 2] :=
      b 0 + (2 : ℝ) • b (eIdx 0) + Real.sqrt 2 • b ![0, 2] + Real.sqrt 2 • b ![1, 2]
    let Y₁ : Lp ℝ 2 γ[Fin 1] := TauCeti.gaussianHermitePiBasis ℝ (Fin 1) (eIdx 0)
    ∃ hA : A * Aᵀ = 1,
      (Y : (Fin 2 → ℝ) → ℝ) =ᵐ[γ[Fin 2]] f ∧
      pceCoeff Y 0 = 1 ∧
      gaussianCoeffs Y = ![2, 0] ∧
      zeroPadAdaptedQoI A f = (fun η : Fin 1 → ℝ ↦ η 0) ∧
      (Y₁ : (Fin 1 → ℝ) → ℝ) =ᵐ[γ[Fin 1]] zeroPadAdaptedQoI A f ∧
      pceCoeff Y₁ 0 = 0 ∧
      pceCoeff Y₁ 0 ≠ pceCoeff Y 0 ∧
      pceCoeff Y₁ (eIdx 0) = 1 ∧
      pceCoeff Y₁ (eIdx 0) ≠ 2 ∧
      gaussianCoeffs Y - projFirstOrderBack A₁ ![pceCoeff Y₁ (eIdx 0)] = ![1, 0] ∧
      gaussianCoeffs Y - projFirstOrderBack A₁ ![pceCoeff Y₁ (eIdx 0)] ≠ 0 ∧
      correctOrderOneCoeffs A₁ (pceCoeff Y 0) (gaussianCoeffs Y) (pceCoeff Y₁) 0 = 1 ∧
      correctOrderOneCoeffs A₁ (pceCoeff Y 0) (gaussianCoeffs Y) (pceCoeff Y₁) (eIdx 0) = 2 ∧
      (∀ β ∈ pceIndexSet 1 1,
        correctOrderOneCoeffs A₁ (pceCoeff Y 0) (gaussianCoeffs Y) (pceCoeff Y₁) β =
          pceCoeff (rotatedPCE hA Y) (zeroPadMultiIndex (d := 2) β)) := by
  intro A A₁ f b Y Y₁
  have hA : A * Aᵀ = 1 := by simp [A]
  have hh2 : ∀ t : ℝ, Polynomial.aeval t (Polynomial.hermite 2) = t ^ 2 - 1 := fun t ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Polynomial.hermite_succ, Polynomial.hermite_one]
    simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.derivative_X, map_one]
    ring
  have hψ02 : ∀ x : Fin 2 → ℝ,
      normHermiteFun (![0, 2] : Fin 2 → ℕ) x = (x 1 ^ 2 - 1) / Real.sqrt 2 := fun x ↦ by
    rw [normHermiteFun_apply, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.hermite_zero,
      map_one, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, div_one, one_mul,
      Nat.factorial_two, Nat.cast_ofNat, hh2]
  have hψ12 : ∀ x : Fin 2 → ℝ,
      normHermiteFun (![1, 2] : Fin 2 → ℕ) x = x 0 * ((x 1 ^ 2 - 1) / Real.sqrt 2) := fun x ↦ by
    rw [normHermiteFun_apply, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.hermite_one,
      Polynomial.aeval_X, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, div_one,
      Nat.factorial_two, Nat.cast_ofNat, hh2]
  have hY_ae : (Y : (Fin 2 → ℝ) → ℝ) =ᵐ[γ[Fin 2]] f := by
    have ha1 := Lp.coeFn_add (b 0 + (2 : ℝ) • b (eIdx 0) + Real.sqrt 2 • b ![0, 2])
      (Real.sqrt 2 • b ![1, 2])
    have ha2 := Lp.coeFn_add (b 0 + (2 : ℝ) • b (eIdx 0)) (Real.sqrt 2 • b ![0, 2])
    have ha3 := Lp.coeFn_add (b 0) ((2 : ℝ) • b (eIdx 0))
    have hs1 := Lp.coeFn_smul (2 : ℝ) (b (eIdx 0))
    have hs2 := Lp.coeFn_smul (Real.sqrt 2) (b ![0, 2])
    have hs3 := Lp.coeFn_smul (Real.sqrt 2) (b ![1, 2])
    have hb0 := coeFn_gaussianHermitePiBasis_eq_normHermiteFun (d := 2) (0 : Fin 2 → ℕ)
    have hbe0 := coeFn_gaussianHermitePiBasis_eq_normHermiteFun (d := 2) (eIdx (0 : Fin 2))
    have hb02 := coeFn_gaussianHermitePiBasis_eq_normHermiteFun (d := 2) (![0, 2] : Fin 2 → ℕ)
    have hb12 := coeFn_gaussianHermitePiBasis_eq_normHermiteFun (d := 2) (![1, 2] : Fin 2 → ℕ)
    have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    filter_upwards [ha1, ha2, ha3, hs1, hs2, hs3, hb0, hbe0, hb02, hb12] with
      x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    change ((b 0 + (2 : ℝ) • b (eIdx 0) + Real.sqrt 2 • b ![0, 2] +
      Real.sqrt 2 • b ![1, 2] : Lp ℝ 2 γ[Fin 2]) : (Fin 2 → ℝ) → ℝ) x = f x
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.add_apply, h4, h5, h6,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      h7, h8, h9, h10, normHermiteFun_zero, normHermiteFun_eIdx, hψ02, hψ12]
    dsimp only [f]
    field_simp [hsq2]
    ring
  have hortho2 := (TauCeti.gaussianHermitePiBasis ℝ (Fin 2)).orthonormal
  have hpceY : ∀ γ : Fin 2 → ℕ, pceCoeff Y γ =
      (if γ = 0 then 1 else 0) +
        2 * (if γ = eIdx 0 then 1 else 0) +
        Real.sqrt 2 * (if γ = ![0, 2] then 1 else 0) +
        Real.sqrt 2 * (if γ = ![1, 2] then 1 else 0) := fun γ ↦ by
    simp only [Y, b, pceCoeff_eq_inner, inner_add_left, real_inner_smul_left]
    rw [orthonormal_iff_ite.mp hortho2, orthonormal_iff_ite.mp hortho2,
      orthonormal_iff_ite.mp hortho2, orthonormal_iff_ite.mp hortho2]
    simp only [eq_comm]
  have hne_idx : ∀ u v : Fin 2 → ℕ, (u 0 ≠ v 0 ∨ u 1 ≠ v 1) → u ≠ v := by
    rintro u v (h | h) heq <;> exact h (congrFun heq _)
  have hY0 : pceCoeff Y 0 = 1 := by
    have h1 : (0 : Fin 2 → ℕ) ≠ eIdx 0 := hne_idx _ _ (Or.inl (by simp [eIdx_apply]))
    have h2 : (0 : Fin 2 → ℕ) ≠ ![0, 2] := hne_idx _ _ (Or.inr (by decide))
    have h3 : (0 : Fin 2 → ℕ) ≠ ![1, 2] := hne_idx _ _ (Or.inr (by decide))
    rw [hpceY, ite_eq_left rfl, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    ring
  have hgauss : gaussianCoeffs Y = ![2, 0] := by
    ext i
    simp only [gaussianCoeffs_apply, hpceY]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have h0 : eIdx (0 : Fin 2) ≠ 0 := eIdx_ne_zero 0
      have h1 : eIdx (0 : Fin 2) ≠ ![0, 2] := hne_idx _ _ (Or.inl (by simp [eIdx_apply]))
      have h2 : eIdx (0 : Fin 2) ≠ ![1, 2] := hne_idx _ _ (Or.inr (by simp [eIdx_apply]))
      rw [ite_eq_right h0, ite_eq_left rfl, ite_eq_right h1, ite_eq_right h2]
      norm_num
    · have h0 : eIdx (1 : Fin 2) ≠ 0 := eIdx_ne_zero 1
      have h1 : eIdx (1 : Fin 2) ≠ eIdx 0 := by simp [eIdx_inj]
      have h2 : eIdx (1 : Fin 2) ≠ ![0, 2] := hne_idx _ _ (Or.inr (by simp [eIdx_apply]))
      have h3 : eIdx (1 : Fin 2) ≠ ![1, 2] := hne_idx _ _ (Or.inl (by simp [eIdx_apply]))
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
      norm_num
  have hzeroPad : zeroPadAdaptedQoI A f = (fun η : Fin 1 → ℝ ↦ η 0) := by
    ext η
    have hl0 : zeroPadLift A η 0 = η 0 := by
      have h0 : zeroPadVec (d := 2) η 0 = η 0 :=
        zeroPadVec_castLE (by decide : 1 ≤ 2) η 0
      simp [zeroPadLift_def, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]
    have hl1 : zeroPadLift A η 1 = 0 := by
      simp [zeroPadLift_def, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [zeroPadAdaptedQoI_apply]
    dsimp only [f]
    rw [hl0, hl1]
    ring
  have hY1_ae : (Y₁ : (Fin 1 → ℝ) → ℝ) =ᵐ[γ[Fin 1]] zeroPadAdaptedQoI A f := by
    rw [hzeroPad]
    filter_upwards [coeFn_gaussianHermitePiBasis_eq_normHermiteFun (d := 1) (eIdx 0)] with η hη
    rw [hη, normHermiteFun_eIdx]
  have hortho1 := (TauCeti.gaussianHermitePiBasis ℝ (Fin 1)).orthonormal
  have hY1_0 : pceCoeff Y₁ 0 = 0 := by
    rw [pceCoeff_eq_inner, orthonormal_iff_ite.mp hortho1, ite_eq_right (eIdx_ne_zero 0)]
  have hY1_0_ne : pceCoeff Y₁ 0 ≠ pceCoeff Y 0 := by norm_num [hY1_0, hY0]
  have hY1_e0 : pceCoeff Y₁ (eIdx 0) = 1 := by
    rw [pceCoeff_eq_inner, orthonormal_iff_ite.mp hortho1, ite_eq_left rfl]
  have hY1_e0_ne : pceCoeff Y₁ (eIdx 0) ≠ 2 := by norm_num [hY1_e0]
  have herr : gaussianCoeffs Y - projFirstOrderBack A₁ ![pceCoeff Y₁ (eIdx 0)] = ![1, 0] := by
    ext i
    rw [Pi.sub_apply, hgauss, projFirstOrderBack_apply, Fin.sum_univ_one, hY1_e0]
    fin_cases i <;> simp [A₁, A, subRowMatrix_apply, Matrix.one_apply]; norm_num
  have herr_ne : gaussianCoeffs Y - projFirstOrderBack A₁ ![pceCoeff Y₁ (eIdx 0)] ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    rw [herr] at h0
    norm_num at h0
  have hcorr0 :
      correctOrderOneCoeffs A₁ (pceCoeff Y 0) (gaussianCoeffs Y) (pceCoeff Y₁) 0 = 1 := by
    rw [correctOrderOneCoeffs_zero, hY0]
  have hcorre0 :
      correctOrderOneCoeffs A₁ (pceCoeff Y 0) (gaussianCoeffs Y) (pceCoeff Y₁) (eIdx 0) = 2 := by
    rw [correctOrderOneCoeffs_eIdx, projFirstOrderForward_apply, Fin.sum_univ_two, hgauss]
    simp [A₁, A, subRowMatrix_apply, Matrix.one_apply]
  have hcorr_match : ∀ β ∈ pceIndexSet 1 1,
      correctOrderOneCoeffs A₁ (pceCoeff Y 0) (gaussianCoeffs Y) (pceCoeff Y₁) β =
        pceCoeff (rotatedPCE hA Y) (zeroPadMultiIndex (d := 2) β) :=
    fun β hβ ↦
      correctOrderOneCoeffs_eq_pceCoeff_rotatedPCE (by decide : 1 ≤ 2) hA Y (pceCoeff Y₁) hβ
  exact ⟨hA, hY_ae, hY0, hgauss, hzeroPad, hY1_ae, hY1_0, hY1_0_ne, hY1_e0, hY1_e0_ne,
    herr, herr_ne, hcorr0, hcorre0, hcorr_match⟩

/-! ### Section 2: Accelerated Method 2 & Sequentially Optimized Adaptation (SOA) -/

/-- Single-row matrix formed from a vector `b : Fin d → ℝ` for 1D directional adaptation. -/
def rowOfUnitVec {d : ℕ} (b : Fin d → ℝ) : Matrix (Fin 1) (Fin d) ℝ :=
  Matrix.of fun _ j ↦ b j

lemma rowOfUnitVec_def {d : ℕ} (b : Fin d → ℝ) :
    rowOfUnitVec b = Matrix.of fun _ j ↦ b j := rfl

@[simp, grind =]
lemma rowOfUnitVec_apply {d : ℕ} (b : Fin d → ℝ) (i : Fin 1) (j : Fin d) :
    rowOfUnitVec b i j = b j := rfl

private lemma norm_sq_toLp_eq_dotProduct {m : ℕ} (w : Fin m → ℝ) :
    ‖WithLp.toLp 2 w‖ ^ 2 = w ⬝ᵥ w := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

/-- `rowOfUnitVec b` is row-orthonormal iff `‖WithLp.toLp 2 b‖ = 1`. -/
theorem rowOfUnitVec_mul_transpose_iff {d : ℕ} (b : Fin d → ℝ) :
    rowOfUnitVec b * (rowOfUnitVec b)ᵀ = 1 ↔ ‖WithLp.toLp 2 b‖ = 1 := by
  have hsq : (rowOfUnitVec b * (rowOfUnitVec b)ᵀ) 0 0 = ‖WithLp.toLp 2 b‖ ^ 2 := by
    rw [norm_sq_toLp_eq_dotProduct]
    simp [Matrix.mul_apply, dotProduct]
  constructor
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [Matrix.one_apply_eq] at h00
    rw [hsq] at h00
    nlinarith [norm_nonneg (WithLp.toLp 2 b)]
  · intro hb
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp only [Matrix.one_apply_eq]
    rw [hsq, hb, one_pow]

/-- Multiplying by `A_rᵀ` preserves the Euclidean norm when `A_r * A_rᵀ = 1`. -/
theorem norm_transpose_mulVec_of_rowOrthonormal {r d : ℕ} {A_r : Matrix (Fin r) (Fin d) ℝ}
    (hAr : A_r * A_rᵀ = 1) (u : Fin r → ℝ) :
    ‖WithLp.toLp 2 (A_rᵀ *ᵥ u)‖ = ‖WithLp.toLp 2 u‖ := by
  have hsq : ‖WithLp.toLp 2 (A_rᵀ *ᵥ u)‖ ^ 2 = ‖WithLp.toLp 2 u‖ ^ 2 := by
    rw [norm_sq_toLp_eq_dotProduct, norm_sq_toLp_eq_dotProduct]
    nth_rw 1 [Matrix.mulVec_transpose]
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hAr, Matrix.one_mulVec]
  nlinarith [norm_nonneg (WithLp.toLp 2 (A_rᵀ *ᵥ u)), norm_nonneg (WithLp.toLp 2 u)]

/-- Evaluate a 1D PCE with coefficients `c1 : Fin (p + 1) → ℝ` at `z : ℝ`. -/
def adapted1dPceEval {p : ℕ} (c1 : Fin (p + 1) → ℝ) (z : ℝ) : ℝ :=
  ∑ k : Fin (p + 1), c1 k * normHermiteFun (fun _ : Fin 1 ↦ k.1) (fun _ ↦ z)

lemma adapted1dPceEval_def {p : ℕ} (c1 : Fin (p + 1) → ℝ) (z : ℝ) :
    adapted1dPceEval c1 z =
      ∑ k : Fin (p + 1), c1 k * normHermiteFun (fun _ : Fin 1 ↦ k.1) (fun _ ↦ z) := rfl

/-- Rotating a degree-`p` 1D PCE along a unit direction `b` yields `adapted1dPceEval` evaluated
at `b ⬝ᵥ x` a.e. -/
theorem adapted1dPceEval_eq_rotated {d p : ℕ} {b : Fin d → ℝ} (hb : ‖WithLp.toLp 2 b‖ = 1)
    (Y₁ : Lp ℝ 2 γ[Fin 1]) :
    (rowOrthonormalL2Isometry ((rowOfUnitVec_mul_transpose_iff b).mpr hb) (truncatedPCE p Y₁) :
        (Fin d → ℝ) → ℝ) =ᵐ[γ[Fin d]]
      fun x ↦ adapted1dPceEval (fun k : Fin (p + 1) ↦ pceCoeff Y₁ (fun _ ↦ k.1))
        (dotProduct b x) := by
  have hM := (rowOfUnitVec_mul_transpose_iff b).mpr hb
  have hiso := coeFn_rowOrthonormalL2Isometry hM (truncatedPCE p Y₁)
  have hcoe : (truncatedPCE p Y₁ : (Fin 1 → ℝ) → ℝ) =ᵐ[γ[Fin 1]] fun z ↦
      ∑ α ∈ pceIndexSet 1 p, pceCoeff Y₁ α * normHermiteFun α z := by
    rw [truncatedPCE_eq_sum]
    have hsum_lp := coeFn_sum_smul_lp_accel (pceIndexSet 1 p) (pceCoeff Y₁)
      (fun α ↦ TauCeti.gaussianHermitePiBasis ℝ (Fin 1) α)
    have hbasis : ∀ᵐ z ∂γ[Fin 1], ∀ α : Fin 1 → ℕ,
        (TauCeti.gaussianHermitePiBasis ℝ (Fin 1) α : (Fin 1 → ℝ) → ℝ) z =
          normHermiteFun α z :=
      ae_all_iff.mpr fun α ↦ coeFn_gaussianHermitePiBasis_eq_normHermiteFun (d := 1) α
    filter_upwards [hsum_lp, hbasis] with z hz1 hz2
    rw [hz1]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [hz2 α]
  have hmp := measurePreserving_mulVec_gaussian hM
  have hpull : (fun x ↦ (truncatedPCE p Y₁ : (Fin 1 → ℝ) → ℝ) (rowOfUnitVec b *ᵥ x)) =ᵐ[γ[Fin d]]
      fun x ↦ ∑ α ∈ pceIndexSet 1 p,
        pceCoeff Y₁ α * normHermiteFun α (rowOfUnitVec b *ᵥ x) :=
    hmp.quasiMeasurePreserving.ae_eq_comp hcoe
  filter_upwards [hiso, hpull] with x hx1 hx2
  rw [hx1, hx2, adapted1dPceEval_def]
  have hmulvec : rowOfUnitVec b *ᵥ x = fun _ ↦ dotProduct b x := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  rw [hmulvec]
  let φ : Fin (p + 1) → (Fin 1 → ℕ) := fun k _ ↦ k.1
  have hinj : Function.Injective φ := fun k₁ k₂ hk ↦ Fin.ext (congr_fun hk 0)
  have himage : pceIndexSet 1 p = (Finset.univ : Finset (Fin (p + 1))).image φ := by
    ext α
    simp only [mem_pceIndexSet_iff, ProbabilityTheory.multiIndexDeg_apply, Fin.sum_univ_one,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hle
      exact ⟨⟨α 0, Nat.lt_succ_of_le hle⟩, funext fun i ↦ by fin_cases i; rfl⟩
    · rintro ⟨k, rfl⟩
      exact Nat.le_of_lt_succ k.2
  rw [himage, Finset.sum_image (fun k₁ _ k₂ _ h ↦ hinj h)]

/-- Sequentially Optimized Adaptation (SOA) $L^2(\gamma^d)$ squared error objective measuring
the discrepancy between an `r`-dimensional adapted PCE pullback and a 1D directional PCE
pullback. -/
def soaL2Objective {r d : ℕ} {A_r : Matrix (Fin r) (Fin d) ℝ} (hAr : A_r * A_rᵀ = 1)
    (Y_r : Lp ℝ 2 γ[Fin r]) {b : Fin d → ℝ} (hb : ‖WithLp.toLp 2 b‖ = 1)
    (Y_1 : Lp ℝ 2 γ[Fin 1]) : ℝ :=
  ‖rowOrthonormalL2Isometry hAr Y_r -
    rowOrthonormalL2Isometry ((rowOfUnitVec_mul_transpose_iff b).mpr hb) Y_1‖ ^ 2

lemma soaL2Objective_def {r d : ℕ} {A_r : Matrix (Fin r) (Fin d) ℝ} (hAr : A_r * A_rᵀ = 1)
    (Y_r : Lp ℝ 2 γ[Fin r]) {b : Fin d → ℝ} (hb : ‖WithLp.toLp 2 b‖ = 1)
    (Y_1 : Lp ℝ 2 γ[Fin 1]) :
    soaL2Objective hAr Y_r hb Y_1 =
      ‖rowOrthonormalL2Isometry hAr Y_r -
        rowOrthonormalL2Isometry ((rowOfUnitVec_mul_transpose_iff b).mpr hb) Y_1‖ ^ 2 := rfl

/-- The SOA objective is always nonnegative. -/
theorem soaL2Objective_nonneg {r d : ℕ} {A_r : Matrix (Fin r) (Fin d) ℝ} (hAr : A_r * A_rᵀ = 1)
    (Y_r : Lp ℝ 2 γ[Fin r]) {b : Fin d → ℝ} (hb : ‖WithLp.toLp 2 b‖ = 1)
    (Y_1 : Lp ℝ 2 γ[Fin 1]) : 0 ≤ soaL2Objective hAr Y_r hb Y_1 :=
  sq_nonneg _

/-- When `b = A_rᵀ *ᵥ u` lies in the row span of `A_r` (`‖u‖ = 1`), the `d`-dimensional SOA
objective reduces exactly to the `r`-dimensional $L^2(\gamma^r)$ objective
`‖Y_r - rowOrthonormalL2Isometry hMu Y_1‖ ^ 2`. -/
theorem soaL2Objective_eq_reduced_sub_of_mem_rowSpan {r d : ℕ} {A_r : Matrix (Fin r) (Fin d) ℝ}
    (hAr : A_r * A_rᵀ = 1) (Y_r : Lp ℝ 2 γ[Fin r]) {b : Fin d → ℝ} (hb : ‖WithLp.toLp 2 b‖ = 1)
    {u : Fin r → ℝ} (hu : ‖WithLp.toLp 2 u‖ = 1) (hb_eq : b = A_rᵀ *ᵥ u)
    (Y_1 : Lp ℝ 2 γ[Fin 1]) :
    soaL2Objective hAr Y_r hb Y_1 =
      ‖Y_r - rowOrthonormalL2Isometry ((rowOfUnitVec_mul_transpose_iff u).mpr hu) Y_1‖ ^ 2 := by
  let hMb := (rowOfUnitVec_mul_transpose_iff b).mpr hb
  let hMu := (rowOfUnitVec_mul_transpose_iff u).mpr hu
  have hcomp : rowOrthonormalL2Isometry hMb Y_1 =
      rowOrthonormalL2Isometry hAr (rowOrthonormalL2Isometry hMu Y_1) := by
    apply Lp.ext
    have h1 := coeFn_rowOrthonormalL2Isometry hMb Y_1
    have h2 := coeFn_rowOrthonormalL2Isometry hAr (rowOrthonormalL2Isometry hMu Y_1)
    have h3 := (measurePreserving_mulVec_gaussian hAr).quasiMeasurePreserving.ae_eq_comp
      (coeFn_rowOrthonormalL2Isometry hMu Y_1)
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    dsimp only [Function.comp_apply] at hx3
    rw [hx1, hx2, hx3]
    congr 1
    ext i
    fin_cases i
    simp only [rowOfUnitVec_apply, Matrix.mulVec, dotProduct, hb_eq, Finset.mul_sum,
      Finset.sum_mul, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [soaL2Objective_def, hcomp, ← map_sub]
  rw [(rowOrthonormalL2Isometry hAr).norm_map]

/-- Sequentially Optimized Adaptation (SOA) rotation-matrix update step: given a unit direction
`b : Fin (n + 1) → ℝ` (`‖WithLp.toLp 2 b‖ = 1`), constructs the updated `(n + 1) × (n + 1)`
orthogonal rotation matrix with first row `b` via `repairedClassicalAdaptMatrix b`. -/
def soaStageStep {n : ℕ} (b : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  repairedClassicalAdaptMatrix b

lemma soaStageStep_def {n : ℕ} (b : Fin (n + 1) → ℝ) :
    soaStageStep b = repairedClassicalAdaptMatrix b := rfl

/-- For any unit vector `b` (`‖WithLp.toLp 2 b‖ = 1`), `soaStageStep b` is a valid orthogonal
rotation matrix (`B * Bᵀ = 1`). -/
theorem soaStageStep_mul_transpose {n : ℕ} {b : Fin (n + 1) → ℝ}
    (hb : ‖WithLp.toLp 2 b‖ = 1) :
    soaStageStep b * (soaStageStep b)ᵀ = 1 := by
  have hb_ne : b ≠ 0 := by
    intro h0
    have hlp : WithLp.toLp 2 b = 0 := congrArg (WithLp.toLp 2) h0
    rw [hlp, norm_zero] at hb
    norm_num at hb
  exact repairedClassicalAdaptMatrix_mul_transpose hb_ne

/-- Row `0` of `soaStageStep b` equals the unit direction `b` itself. -/
theorem soaStageStep_row_zero {n : ℕ} {b : Fin (n + 1) → ℝ}
    (hb : ‖WithLp.toLp 2 b‖ = 1) :
    soaStageStep b 0 = b := by
  rw [soaStageStep_def, repairedClassicalAdaptMatrix_row_zero, hb, inv_one, one_smul]

/-- Sequentially Optimized Adaptation (SOA) stopping predicate comparing two consecutive
coefficient vectors via relative $\ell^2$ discrepancy `relL2Diff curr prev ≤ tol`
($\|\mathrm{prev} - \mathrm{curr}\|_2 / \|\mathrm{curr}\|_2 \le \mathrm{tol}$). -/
def soaConverged {ι : Type*} [Fintype ι] (prev curr : ι → ℝ) (tol : ℝ) : Prop :=
  relL2Diff curr prev ≤ tol

lemma soaConverged_def {ι : Type*} [Fintype ι] (prev curr : ι → ℝ) (tol : ℝ) :
    soaConverged prev curr tol = (relL2Diff curr prev ≤ tol) := rfl

@[simp, grind =]
lemma soaConverged_iff {ι : Type*} [Fintype ι] (prev curr : ι → ℝ) (tol : ℝ) :
    soaConverged prev curr tol ↔ relL2Diff curr prev ≤ tol := Iff.rfl

/-- Exact alignment witness on `Fin 2`: when `Y_r(x) = (x 0 + x 1) / √2`, `b = ![1/√2, 1/√2]`,
and `Y_1(z) = z`, the SOA objective vanishes (`soaL2Objective = 0`). -/
theorem soaL2Objective_witness_fin2 :
    let A_r : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    let Y_r : Lp ℝ 2 γ[Fin 2] :=
      (1 / Real.sqrt 2) • TauCeti.gaussianHermitePiBasis ℝ (Fin 2) (eIdx 0) +
        (1 / Real.sqrt 2) • TauCeti.gaussianHermitePiBasis ℝ (Fin 2) (eIdx 1)
    let Y_1 : Lp ℝ 2 γ[Fin 1] := TauCeti.gaussianHermitePiBasis ℝ (Fin 1) (eIdx 0)
    ∃ (hAr : A_r * A_rᵀ = 1) (hb : ‖WithLp.toLp 2 b‖ = 1),
      soaL2Objective hAr Y_r hb Y_1 = 0 := by
  intro A_r b Y_r Y_1
  have hAr : A_r * A_rᵀ = 1 := by simp [A_r]
  have hb : ‖WithLp.toLp 2 b‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 b‖ ^ 2 = 1 := by
      rw [norm_sq_toLp_eq_dotProduct]
      have hsqrt : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
      simp only [b, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_div, hsqrt]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 b)]
  have heq : rowOrthonormalL2Isometry hAr Y_r =
      rowOrthonormalL2Isometry ((rowOfUnitVec_mul_transpose_iff b).mpr hb) Y_1 := by
    apply Lp.ext
    have hL1 := coeFn_rowOrthonormalL2Isometry hAr Y_r
    have hL2 := coeFn_rowOrthonormalL2Isometry ((rowOfUnitVec_mul_transpose_iff b).mpr hb) Y_1
    have hYr_ae : (Y_r : (Fin 2 → ℝ) → ℝ) =ᵐ[γ[Fin 2]]
        fun x ↦ (1 / Real.sqrt 2) * x 0 + (1 / Real.sqrt 2) * x 1 := by
      have hb0 := coeFn_gaussianHermitePiBasis_eq_normHermiteFun (d := 2) (eIdx 0)
      have hb1 := coeFn_gaussianHermitePiBasis_eq_normHermiteFun (d := 2) (eIdx 1)
      have hadd := MeasureTheory.Lp.coeFn_add
        ((1 / Real.sqrt 2) • TauCeti.gaussianHermitePiBasis ℝ (Fin 2) (eIdx 0))
        ((1 / Real.sqrt 2) • TauCeti.gaussianHermitePiBasis ℝ (Fin 2) (eIdx 1))
      have hs0 := MeasureTheory.Lp.coeFn_smul (1 / Real.sqrt 2)
        (TauCeti.gaussianHermitePiBasis ℝ (Fin 2) (eIdx 0))
      have hs1 := MeasureTheory.Lp.coeFn_smul (1 / Real.sqrt 2)
        (TauCeti.gaussianHermitePiBasis ℝ (Fin 2) (eIdx 1))
      filter_upwards [hadd, hs0, hs1, hb0, hb1] with x h1 h2 h3 h4 h5
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        h4, h5, normHermiteFun_eIdx, normHermiteFun_eIdx]
    have hY1_ae : (Y_1 : (Fin 1 → ℝ) → ℝ) =ᵐ[γ[Fin 1]] fun z ↦ z 0 := by
      filter_upwards [coeFn_gaussianHermitePiBasis_eq_normHermiteFun (d := 1) (eIdx 0)] with z hz
      rw [hz, normHermiteFun_eIdx]
    have hYr_pull := (measurePreserving_mulVec_gaussian hAr).quasiMeasurePreserving.ae_eq_comp
      hYr_ae
    have hY1_pull :=
      (measurePreserving_mulVec_gaussian
        ((rowOfUnitVec_mul_transpose_iff b).mpr hb)).quasiMeasurePreserving.ae_eq_comp hY1_ae
    filter_upwards [hL1, hL2, hYr_pull, hY1_pull] with x hx1 hx2 hx3 hx4
    dsimp only [Function.comp_apply] at hx3 hx4
    rw [hx1, hx2, hx3, hx4]
    simp [A_r, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hAr, hb, ?_⟩
  rw [soaL2Objective_def, heq, sub_self, norm_zero, sq, mul_zero]

end Papers.arxiv_2211_13420

end
