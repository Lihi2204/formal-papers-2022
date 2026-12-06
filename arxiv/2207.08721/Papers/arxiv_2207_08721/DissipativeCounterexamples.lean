module

/- Source paper attribution (adapted work):
   Adapted from: Mohammad Alakhrass, "Numerical Radius of Products of Special Matrices",
   arXiv:2207.08721 (v1), https://arxiv.org/abs/2207.08721. Copyright (c) 2022 Mohammad Alakhrass,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import PaperLib.Analysis.Matrix.HadamardNumericalRadius
public import PaperLib.Analysis.Matrix.Sectorial

/-!
# Dissipative Counterexamples for Sectoriality and Numerical-Radius Product Bounds

Concrete `2 × 2` complex matrix witnesses demonstrating statement discrepancies in the dissipative
extensions of `arXiv:2207.08721v1`, Section 2 (specifically the remark claiming that `i X` is
accretive and `X` is rotationally sectorial of angle `\alpha_X` whenever `\mathrm{Im}(X) > 0`, and
the three ensuing dissipative product and Hadamard numerical-radius inequalities).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2207_08721`:

- `dissipativeWitnessLeft`, `dissipativeWitnessRight`: explicit `2 × 2` complex matrices with
  `cartesianIm` positive definite (`Matrix.diagonal ![1, 9]` and `Matrix.diagonal ![9, 1]`) and
  `cartesianRe = Matrix.of ![![0, 10], ![10, 0]]` invertible and indefinite.
- `cartesianRe_dissipativeWitnessLeft`, `cartesianIm_dissipativeWitnessLeft`,
  `cartesianRe_dissipativeWitnessRight`, `cartesianIm_dissipativeWitnessRight`,
  `isStrictlyDissipativeIm_dissipativeWitnessLeft`,
  `isStrictlyDissipativeIm_dissipativeWitnessRight`,
  `isUnit_cartesianRe_dissipativeWitnessLeft`,
  `isUnit_cartesianRe_dissipativeWitnessRight`: Cartesian decompositions, strict imaginary
  dissipativity, and invertibility of the real parts.
- `matSpectralRadius_cartesianRe_inv_mul_cartesianIm_dissipativeWitnessLeft`,
  `matSpectralRadius_cartesianRe_inv_mul_cartesianIm_dissipativeWitnessRight`: exact spectral
  radius `3 / 10` for `cartesianRe⁻¹ * cartesianIm`.
- `not_posDef_cartesianRe_I_smul_dissipativeWitnessLeft`,
  `not_isRotSectorial_accretiveSectorialAngle_dissipativeWitnessLeft`: counterexamples to the
  dissipative accretivity and sectorial-index claims.
- `numericalRadius_dissipativeWitnessLeft_le`,
  `numericalRadius_dissipativeWitnessRight_le`,
  `dissipativeWitness_mul_gt_one_add_max_re_inv_im_sq`,
  `dissipativeWitness_ofFn_prod_gt_one_add_sup'_re_inv_im_sq`,
  `dissipativeWitness_hadamard_gt_one_add_max_re_inv_im_sq`,
  `dissipativeWitness_hadamardFinProd_gt_one_add_sup'_re_inv_im_sq`,
  `dissipativeWitness_hadamard_gt_one_add_max_re_inv_im_sq_diag`: numerical-radius upper bounds
  (`≤ Real.sqrt 130`) and strict counterexamples to the two-factor and `m`-fold ordinary product,
  Hadamard product, and Hadamard diagonal bounds for dissipative matrices.

## Source correspondence

Addresses `arXiv:2207.08721v1`, Section 2:

- Lines 300–315: remark on accretive and dissipative sectorial indices (Eq. (10)).
- Lines 317–326, 369–378, 463–473, 495–504, 564–573: dissipative cases of the `(1 + a^2)`
  two-factor and `m`-fold ordinary product, Hadamard product, and diagonal Hadamard
  numerical-radius inequalities.

## Formalization notes

Three statement discrepancies in the dissipative (`\mathrm{Im}(X) > 0`) case of
`arXiv:2207.08721v1`, Section 2:
1. Multiplication by `i` sends a dissipative matrix `X` to `i X` with `\mathrm{Re}(i X) =
   -\mathrm{Im}(X) < 0` (negative definite rather than accretive; the accretive rotation is `-i X`).
2. Even when `\mathrm{Re}(X)` is invertible, `X` need not be rotationally sectorial of the
   accretive angle `\arctan \rho(\mathrm{Re}(X)^{-1}\mathrm{Im}(X))` when `\mathrm{Re}(X)` is
   indefinite (the true dissipative sectorial angle uses `\rho(\mathrm{Im}(X)^{-1}\mathrm{Re}(X))`).
3. With `a = \max_j \rho(\mathrm{Re}(X_j)^{-1}\mathrm{Im}(X_j)) = 3 / 10`, all three dissipative
   `(1 + a^2)` bounds fail on the witness pair `(dissipativeWitnessLeft, dissipativeWitnessRight)`
   (ordinary product `≥ 839 / 5 > 1417 / 10`, Hadamard square `≥ 741 / 5 > 1417 / 10`, and
   diagonal Hadamard bound `< 118 < 741 / 5`).
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2207_08721

/-! ### Non-Degenerate `2 × 2` Dissipative Witnesses -/

section WitnessDefinitions

/-- The `2 × 2` complex witness matrix `Matrix.of ![![Complex.I, 10], ![10, 9 * Complex.I]]`,
which has strictly positive-definite imaginary part and invertible indefinite real part. -/
@[nolint defsWithUnderscore]
def dissipativeWitnessLeft : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![Complex.I, 10], ![10, 9 * Complex.I]]

/-- Definitional expansion of `dissipativeWitnessLeft`. -/
theorem dissipativeWitnessLeft_def :
    dissipativeWitnessLeft = Matrix.of ![![Complex.I, 10], ![10, 9 * Complex.I]] := by rfl

/-- Entrywise evaluation of `dissipativeWitnessLeft`. -/
@[simp, grind =]
theorem dissipativeWitnessLeft_apply (i j : Fin 2) :
    dissipativeWitnessLeft i j =
      if i = 0 then if j = 0 then Complex.I else 10
      else if j = 0 then 10 else 9 * Complex.I := by
  fin_cases i <;> fin_cases j <;> simp [dissipativeWitnessLeft_def]

/-- The `2 × 2` complex witness matrix `Matrix.of ![![9 * Complex.I, 10], ![10, Complex.I]]`,
obtained from `dissipativeWitnessLeft` by swapping the diagonal entries. -/
@[nolint defsWithUnderscore]
def dissipativeWitnessRight : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![9 * Complex.I, 10], ![10, Complex.I]]

/-- Definitional expansion of `dissipativeWitnessRight`. -/
theorem dissipativeWitnessRight_def :
    dissipativeWitnessRight = Matrix.of ![![9 * Complex.I, 10], ![10, Complex.I]] := by rfl

/-- Entrywise evaluation of `dissipativeWitnessRight`. -/
@[simp, grind =]
theorem dissipativeWitnessRight_apply (i j : Fin 2) :
    dissipativeWitnessRight i j =
      if i = 0 then if j = 0 then 9 * Complex.I else 10
      else if j = 0 then 10 else Complex.I := by
  fin_cases i <;> fin_cases j <;> simp [dissipativeWitnessRight_def]

/-- The Hermitian real part of `dissipativeWitnessLeft` is
`Matrix.of ![![0, 10], ![10, 0]]`. -/
theorem cartesianRe_dissipativeWitnessLeft :
    dissipativeWitnessLeft.cartesianRe = Matrix.of ![![0, 10], ![10, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> norm_num

/-- The Hermitian imaginary part of `dissipativeWitnessLeft` is
`Matrix.diagonal ![1, 9]`. -/
theorem cartesianIm_dissipativeWitnessLeft :
    dissipativeWitnessLeft.cartesianIm = Matrix.diagonal ![1, 9] := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> norm_num

/-- The Hermitian real part of `dissipativeWitnessRight` is
`Matrix.of ![![0, 10], ![10, 0]]`. -/
theorem cartesianRe_dissipativeWitnessRight :
    dissipativeWitnessRight.cartesianRe = Matrix.of ![![0, 10], ![10, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> norm_num

/-- The Hermitian imaginary part of `dissipativeWitnessRight` is
`Matrix.diagonal ![9, 1]`. -/
theorem cartesianIm_dissipativeWitnessRight :
    dissipativeWitnessRight.cartesianIm = Matrix.diagonal ![9, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> norm_num

/-- `dissipativeWitnessLeft` is strictly dissipative in its imaginary part. -/
theorem isStrictlyDissipativeIm_dissipativeWitnessLeft :
    dissipativeWitnessLeft.IsStrictlyDissipativeIm := by
  rw [isStrictlyDissipativeIm_iff, cartesianIm_dissipativeWitnessLeft]
  exact PosDef.diagonal fun i ↦ by fin_cases i <;> simp

/-- `dissipativeWitnessRight` is strictly dissipative in its imaginary part. -/
theorem isStrictlyDissipativeIm_dissipativeWitnessRight :
    dissipativeWitnessRight.IsStrictlyDissipativeIm := by
  rw [isStrictlyDissipativeIm_iff, cartesianIm_dissipativeWitnessRight]
  exact PosDef.diagonal fun i ↦ by fin_cases i <;> simp

private def cartesianReWitnessInv : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, (1 / 10 : ℂ)], ![(1 / 10 : ℂ), 0]]

private lemma cartesianReWitness_mul_inv :
    Matrix.of ![![0, (10 : ℂ)], ![10, 0]] * cartesianReWitnessInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartesianReWitnessInv, Matrix.mul_apply, Fin.sum_univ_two]

private lemma cartesianReWitness_inv_mul :
    cartesianReWitnessInv * Matrix.of ![![0, (10 : ℂ)], ![10, 0]] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartesianReWitnessInv, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Hermitian real part `dissipativeWitnessLeft.cartesianRe` is nonsingular (`IsUnit`). -/
theorem isUnit_cartesianRe_dissipativeWitnessLeft :
    IsUnit dissipativeWitnessLeft.cartesianRe := by
  rw [cartesianRe_dissipativeWitnessLeft]
  exact ⟨⟨_, cartesianReWitnessInv, cartesianReWitness_mul_inv, cartesianReWitness_inv_mul⟩, rfl⟩

/-- The Hermitian real part `dissipativeWitnessRight.cartesianRe` is nonsingular (`IsUnit`). -/
theorem isUnit_cartesianRe_dissipativeWitnessRight :
    IsUnit dissipativeWitnessRight.cartesianRe := by
  rw [cartesianRe_dissipativeWitnessRight]
  exact ⟨⟨_, cartesianReWitnessInv, cartesianReWitness_mul_inv, cartesianReWitness_inv_mul⟩, rfl⟩

end WitnessDefinitions

/-! ### Exact Spectral Radius of `cartesianRe⁻¹ * cartesianIm` -/

section SpectralRadiusComputation

private lemma matSpectralRadius_antiDiag_le {a b : ℂ} (hab : a * b = 9 / 100) :
    (Matrix.of ![![0, a], ![b, 0]]).matSpectralRadius ≤ 3 / 10 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, a], ![b, 0]]
  have hspec : spectralRadius ℂ M ≤ ENNReal.ofReal (3 / 10) := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not] at hμ
    have hdet : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).det = μ ^ 2 - a * b := by
      rw [Matrix.det_fin_two]
      simp [M]
      ring
    have hfac : (μ - 3 / 10) * (μ + 3 / 10) = 0 := by
      rw [hdet, hab] at hμ
      linear_combination hμ
    have hnorm : ‖μ‖ = 3 / 10 := by
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · rw [sub_eq_zero.mp hsub]; norm_num
      · rw [eq_neg_of_add_eq_zero_left hadd, norm_neg]; norm_num
    have hcoe : (‖μ‖₊ : ℝ≥0∞) = ENNReal.ofReal (3 / 10) := by
      rw [← ENNReal.ofReal_toReal (ENNReal.coe_ne_top : (‖μ‖₊ : ℝ≥0∞) ≠ ⊤), ENNReal.coe_toReal,
        coe_nnNorm, hnorm]
    exact hcoe.le
  rw [← ofReal_matSpectralRadius M] at hspec
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hspec

/-- The spectral radius of `dissipativeWitnessLeft.cartesianRe⁻¹ *
dissipativeWitnessLeft.cartesianIm` equals `3 / 10`. -/
theorem matSpectralRadius_cartesianRe_inv_mul_cartesianIm_dissipativeWitnessLeft :
    (dissipativeWitnessLeft.cartesianRe⁻¹ *
      dissipativeWitnessLeft.cartesianIm).matSpectralRadius = 3 / 10 := by
  have hinv : dissipativeWitnessLeft.cartesianRe⁻¹ = cartesianReWitnessInv := by
    rw [cartesianRe_dissipativeWitnessLeft]
    exact inv_eq_right_inv cartesianReWitness_mul_inv
  have hM : dissipativeWitnessLeft.cartesianRe⁻¹ * dissipativeWitnessLeft.cartesianIm =
      Matrix.of ![![0, (9 / 10 : ℂ)], ![(1 / 10 : ℂ), 0]] := by
    rw [hinv, cartesianIm_dissipativeWitnessLeft]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cartesianReWitnessInv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  rw [hM]
  refine le_antisymm (matSpectralRadius_antiDiag_le (by norm_num)) ?_
  let v : Fin 2 → ℂ := ![3, 1]
  have hv : v ≠ 0 := fun h ↦ by have h1 := congrFun h 1; simp [v] at h1
  have hMv : Matrix.of ![![0, (9 / 10 : ℂ)], ![(1 / 10 : ℂ), 0]] *ᵥ v = (3 / 10 : ℂ) • v := by
    ext i
    fin_cases i <;> simp [v, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  simpa using norm_le_matSpectralRadius_of_mulVec_eq_smul hMv hv

/-- The spectral radius of `dissipativeWitnessRight.cartesianRe⁻¹ *
dissipativeWitnessRight.cartesianIm` equals `3 / 10`. -/
theorem matSpectralRadius_cartesianRe_inv_mul_cartesianIm_dissipativeWitnessRight :
    (dissipativeWitnessRight.cartesianRe⁻¹ *
      dissipativeWitnessRight.cartesianIm).matSpectralRadius = 3 / 10 := by
  have hinv : dissipativeWitnessRight.cartesianRe⁻¹ = cartesianReWitnessInv := by
    rw [cartesianRe_dissipativeWitnessRight]
    exact inv_eq_right_inv cartesianReWitness_mul_inv
  have hM : dissipativeWitnessRight.cartesianRe⁻¹ * dissipativeWitnessRight.cartesianIm =
      Matrix.of ![![0, (1 / 10 : ℂ)], ![(9 / 10 : ℂ), 0]] := by
    rw [hinv, cartesianIm_dissipativeWitnessRight]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cartesianReWitnessInv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  rw [hM]
  refine le_antisymm (matSpectralRadius_antiDiag_le (by norm_num)) ?_
  let v : Fin 2 → ℂ := ![1, 3]
  have hv : v ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [v] at h0
  have hMv : Matrix.of ![![0, (1 / 10 : ℂ)], ![(9 / 10 : ℂ), 0]] *ᵥ v = (3 / 10 : ℂ) • v := by
    ext i
    fin_cases i <;> simp [v, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  simpa using norm_le_matSpectralRadius_of_mulVec_eq_smul hMv hv

end SpectralRadiusComputation

/-! ### Counterexamples to the Dissipative Sectoriality Remark -/

section RemarkCounterexamples

/-- Multiplying the strictly dissipative matrix `dissipativeWitnessLeft` by `Complex.I`
yields a matrix whose Hermitian real part is not positive definite (`(0, 0)` entry `-1`). -/
theorem not_posDef_cartesianRe_I_smul_dissipativeWitnessLeft :
    ¬ (Complex.I • dissipativeWitnessLeft).cartesianRe.PosDef := by
  intro hpd
  have h00 := hpd.diag_pos (i := (0 : Fin 2))
  have hval : (Complex.I • dissipativeWitnessLeft).cartesianRe 0 0 = -1 := by
    apply Complex.ext <;> simp; norm_num
  rw [hval, Complex.pos_iff] at h00
  norm_num at h00

private lemma norm_inv_sqrt_two_pair (s : ℂ) (hs : s = 1 ∨ s = -1) :
    ‖WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, s * (Real.sqrt 2 : ℂ)⁻¹]‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, s * (Real.sqrt 2 : ℂ)⁻¹]‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hs_norm : ‖s‖ = 1 := by
      rcases hs with rfl | rfl <;> norm_num
    change ‖(Real.sqrt 2 : ℂ)⁻¹‖ ^ 2 + ‖s * (Real.sqrt 2 : ℂ)⁻¹‖ ^ 2 = 1
    rw [norm_mul, hs_norm, one_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, s * (Real.sqrt 2 : ℂ)⁻¹])]

private lemma inner_dissipativeWitnessLeft_pm (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ⟪WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, (s : ℂ) * (Real.sqrt 2 : ℂ)⁻¹],
      dissipativeWitnessLeft.toEuclideanLin
        (WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, (s : ℂ) * (Real.sqrt 2 : ℂ)⁻¹])⟫_ℂ =
      (10 * s : ℂ) + 5 * Complex.I := by
  have hrt : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hs_sq : (s : ℂ) * (s : ℂ) = 1 := by
    rcases hs with rfl | rfl <;> norm_num
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, mulVec, dotProduct,
    Fin.sum_univ_two, cons_val_zero, cons_val_one, map_mul, map_inv₀,
    Complex.conj_ofReal, dissipativeWitnessLeft_apply, ↓reduceIte, one_ne_zero]
  have h2inv : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    field_simp [hrt_ne]; rw [sq, hrt]
  calc
    _ = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
          (Complex.I + 10 * (s : ℂ) + 10 * (s : ℂ) + 9 * Complex.I * ((s : ℂ) * (s : ℂ))) := by
        ring
    _ = (1 / 2 : ℂ) * (Complex.I + 10 * (s : ℂ) + 10 * (s : ℂ) + 9 * Complex.I * 1) := by
        rw [h2inv, hs_sq]
    _ = (10 * s : ℂ) + 5 * Complex.I := by ring

/-- `dissipativeWitnessLeft` is not rotationally sectorial of its accretive sectorial
angle `dissipativeWitnessLeft.accretiveSectorialAngle`. -/
theorem not_isRotSectorial_accretiveSectorialAngle_dissipativeWitnessLeft :
    ¬ dissipativeWitnessLeft.IsRotSectorial dissipativeWitnessLeft.accretiveSectorialAngle := by
  intro hrot
  rcases isRotSectorial_iff.mp hrot with ⟨z, hz, hsec⟩
  let u₁ : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, (1 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹]
  let u₂ : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, (-1 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹]
  have hu₁ : ‖u₁‖ = 1 := norm_inv_sqrt_two_pair 1 (Or.inl rfl)
  have hu₂ : ‖u₂‖ = 1 := norm_inv_sqrt_two_pair (-1) (Or.inr rfl)
  let w₁ : ℂ := 10 + 5 * Complex.I
  let w₂ : ℂ := -10 + 5 * Complex.I
  have hw₁ : w₁ ∈ dissipativeWitnessLeft.numericalRange := by
    refine mem_numericalRange_iff.mpr ⟨u₁, hu₁, ?_⟩
    simpa [u₁, w₁] using inner_dissipativeWitnessLeft_pm 1 (Or.inl rfl)
  have hw₂ : w₂ ∈ dissipativeWitnessLeft.numericalRange := by
    refine mem_numericalRange_iff.mpr ⟨u₂, hu₂, ?_⟩
    simpa [u₂, w₂] using inner_dissipativeWitnessLeft_pm (-1) (Or.inr rfl)
  have hzw₁ : z * w₁ ∈ Complex.rightClosedSector dissipativeWitnessLeft.accretiveSectorialAngle :=
    isSectorialIn_iff.mp hsec (by rw [numericalRange_smul]; exact ⟨w₁, hw₁, rfl⟩)
  have hzw₂ : z * w₂ ∈ Complex.rightClosedSector dissipativeWitnessLeft.accretiveSectorialAngle :=
    isSectorialIn_iff.mp hsec (by rw [numericalRange_smul]; exact ⟨w₂, hw₂, rfl⟩)
  rw [Complex.mem_rightClosedSector_iff, tan_accretiveSectorialAngle,
    matSpectralRadius_cartesianRe_inv_mul_cartesianIm_dissipativeWitnessLeft] at hzw₁ hzw₂
  have him_prod : |(z * w₁).im * (z * w₂).im| ≤
      (9 / 100 : ℝ) * ((z * w₁).re * (z * w₂).re) := by
    rw [abs_mul]
    calc |(z * w₁).im| * |(z * w₂).im|
        ≤ ((3 / 10 : ℝ) * (z * w₁).re) * ((3 / 10 : ℝ) * (z * w₂).re) :=
          mul_le_mul hzw₁.2 hzw₂.2 (abs_nonneg _) (mul_nonneg (by norm_num) hzw₁.1.le)
      _ = (9 / 100 : ℝ) * ((z * w₁).re * (z * w₂).re) := by ring
  have hre_prod_pos : 0 < (z * w₁).re * (z * w₂).re := mul_pos hzw₁.1 hzw₂.1
  have hpos : 0 < (z * w₁).re * (z * w₂).re + (z * w₁).im * (z * w₂).im := by
    linarith [(neg_le_abs ((z * w₁).im * (z * w₂).im)).trans him_prod]
  have hconj : star z * z = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hid : (z * w₁).re * (z * w₂).re + (z * w₁).im * (z * w₂).im =
      (star (z * w₁) * (z * w₂)).re := by
    simp; ring
  have hcalc : star (z * w₁) * (z * w₂) = (star z * z) * (star w₁ * w₂) := by
    simp only [star_mul']; ring
  rw [hid, hcalc, hconj, one_mul] at hpos
  have hw_re : (star w₁ * w₂).re = -75 := by
    simp [w₁, w₂]; norm_num
  linarith

end RemarkCounterexamples

/-! ### Numerical-Radius Upper Bounds and Product / Hadamard Counterexamples -/

section ProductCounterexamples

private lemma unit_inner_sq_le_one_thirty (x : EuclideanSpace ℂ (Fin 2)) (hx : ‖x‖ = 1)
    (c₁ c₂ : ℝ) (hc : (c₁ = 1 ∧ c₂ = 9) ∨ (c₁ = 9 ∧ c₂ = 1)) :
    (20 * (star (x.ofLp 0) * x.ofLp 1).re) ^ 2 +
        (c₁ * ‖x.ofLp 0‖ ^ 2 + c₂ * ‖x.ofLp 1‖ ^ 2) ^ 2 ≤ 130 := by
  have hnorm_sq : ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq x
    rw [hx, one_pow, Fin.sum_univ_two] at h
    exact h.symm
  have hcross : (star (x.ofLp 0) * x.ofLp 1).re ^ 2 ≤ ‖x.ofLp 0‖ ^ 2 * ‖x.ofLp 1‖ ^ 2 := by
    calc (star (x.ofLp 0) * x.ofLp 1).re ^ 2
        = |(star (x.ofLp 0) * x.ofLp 1).re| ^ 2 := (sq_abs _).symm
      _ ≤ ‖star (x.ofLp 0) * x.ofLp 1‖ ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
      _ = ‖x.ofLp 0‖ ^ 2 * ‖x.ofLp 1‖ ^ 2 := by rw [norm_mul, norm_star, mul_pow]
  set a : ℝ := ‖x.ofLp 0‖ ^ 2
  set b : ℝ := ‖x.ofLp 1‖ ^ 2
  have hb : b = 1 - a := by linarith
  have h1 : (20 * (star (x.ofLp 0) * x.ofLp 1).re) ^ 2 ≤ 400 * a * b := by
    nlinarith
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hpoly : 400 * a * (1 - a) + (1 * a + 9 * (1 - a)) ^ 2 ≤ 130 := by
      nlinarith [sq_nonneg (84 * a - 32)]
    rw [hb] at h1 ⊢
    linarith
  · have ha : a = 1 - b := by linarith
    have hpoly : 400 * (1 - b) * b + (9 * (1 - b) + 1 * b) ^ 2 ≤ 130 := by
      nlinarith [sq_nonneg (84 * b - 32)]
    rw [ha] at h1 ⊢
    linarith

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- Numerical-radius upper bound `dissipativeWitnessLeft.numericalRadius ≤ Real.sqrt 130`. -/
theorem numericalRadius_dissipativeWitnessLeft_le :
    dissipativeWitnessLeft.numericalRadius ≤ Real.sqrt 130 := by
  refine (numericalRadius_le_iff (Real.sqrt_nonneg 130)).mpr fun z hz ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
  refine Real.le_sqrt_of_sq_le ?_
  rw [complex_norm_sq_eq]
  have hre : (⟪x, dissipativeWitnessLeft.toEuclideanLin x⟫_ℂ).re =
      20 * (star (x.ofLp 0) * x.ofLp 1).re := by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, mulVec, dotProduct,
      Fin.sum_univ_two, dissipativeWitnessLeft_apply, starRingEnd_apply]
    simp
    ring
  have him : (⟪x, dissipativeWitnessLeft.toEuclideanLin x⟫_ℂ).im =
      1 * ‖x.ofLp 0‖ ^ 2 + 9 * ‖x.ofLp 1‖ ^ 2 := by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, mulVec, dotProduct,
      Fin.sum_univ_two, dissipativeWitnessLeft_apply, starRingEnd_apply]
    simp [Complex.normSq_apply, ← Complex.normSq_eq_norm_sq]
    ring
  rw [hre, him]
  exact unit_inner_sq_le_one_thirty x hx 1 9 (Or.inl ⟨rfl, rfl⟩)

/-- Numerical-radius upper bound `dissipativeWitnessRight.numericalRadius ≤ Real.sqrt 130`. -/
theorem numericalRadius_dissipativeWitnessRight_le :
    dissipativeWitnessRight.numericalRadius ≤ Real.sqrt 130 := by
  refine (numericalRadius_le_iff (Real.sqrt_nonneg 130)).mpr fun z hz ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
  refine Real.le_sqrt_of_sq_le ?_
  rw [complex_norm_sq_eq]
  have hre : (⟪x, dissipativeWitnessRight.toEuclideanLin x⟫_ℂ).re =
      20 * (star (x.ofLp 0) * x.ofLp 1).re := by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, mulVec, dotProduct,
      Fin.sum_univ_two, dissipativeWitnessRight_apply, starRingEnd_apply]
    simp
    ring
  have him : (⟪x, dissipativeWitnessRight.toEuclideanLin x⟫_ℂ).im =
      9 * ‖x.ofLp 0‖ ^ 2 + 1 * ‖x.ofLp 1‖ ^ 2 := by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, mulVec, dotProduct,
      Fin.sum_univ_two, dissipativeWitnessRight_apply, starRingEnd_apply]
    simp [Complex.normSq_apply, ← Complex.normSq_eq_norm_sq]
    ring
  rw [hre, him]
  exact unit_inner_sq_le_one_thirty x hx 9 1 (Or.inr ⟨rfl, rfl⟩)

private lemma hadamard_self_numericalRadius_ge :
    (741 / 5 : ℝ) ≤ (dissipativeWitnessLeft ⊙ dissipativeWitnessLeft).numericalRadius := by
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℂ), (-4 / 5 : ℂ)]
  have hv : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖(3 / 5 : ℂ)‖ ^ 2 + ‖(-4 / 5 : ℂ)‖ ^ 2 = 1
      norm_num
    nlinarith [norm_nonneg v]
  have hinner : ⟪v, (dissipativeWitnessLeft ⊙ dissipativeWitnessLeft).toEuclideanLin v⟫_ℂ =
      (-741 / 5 : ℂ) := by
    simp only [v, PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, mulVec, dotProduct,
      Fin.sum_univ_two, cons_val_zero, cons_val_one, starRingEnd_apply,
      hadamard_apply, dissipativeWitnessLeft_apply]
    apply Complex.ext <;> simp; norm_num
  have hmem : (-741 / 5 : ℂ) ∈
      (dissipativeWitnessLeft ⊙ dissipativeWitnessLeft).numericalRange :=
    mem_numericalRange_iff.mpr ⟨v, hv, hinner⟩
  simpa using norm_le_numericalRadius_of_mem hmem

/-- Counterexample to the dissipative ordinary-product bound: for `X = dissipativeWitnessLeft`
and `Y = dissipativeWitnessRight`, `(1 + a^2) * w(X) * w(Y) ≤ 1417 / 10 < 839 / 5 ≤ w(X * Y)`.
-/
theorem dissipativeWitness_mul_gt_one_add_max_re_inv_im_sq :
    (1 + (max
      (dissipativeWitnessLeft.cartesianRe⁻¹ *
        dissipativeWitnessLeft.cartesianIm).matSpectralRadius
      (dissipativeWitnessRight.cartesianRe⁻¹ *
        dissipativeWitnessRight.cartesianIm).matSpectralRadius) ^ 2) *
      dissipativeWitnessLeft.numericalRadius * dissipativeWitnessRight.numericalRadius <
      (dissipativeWitnessLeft * dissipativeWitnessRight).numericalRadius := by
  rw [matSpectralRadius_cartesianRe_inv_mul_cartesianIm_dissipativeWitnessLeft,
    matSpectralRadius_cartesianRe_inv_mul_cartesianIm_dissipativeWitnessRight, max_self]
  have hprod : dissipativeWitnessLeft.numericalRadius * dissipativeWitnessRight.numericalRadius ≤
      130 := by
    calc dissipativeWitnessLeft.numericalRadius * dissipativeWitnessRight.numericalRadius
        ≤ Real.sqrt 130 * Real.sqrt 130 :=
          mul_le_mul numericalRadius_dissipativeWitnessLeft_le
            numericalRadius_dissipativeWitnessRight_le (numericalRadius_nonneg _) (by positivity)
      _ = 130 := Real.mul_self_sqrt (by norm_num)
  have hlhs : (1 + (3 / 10 : ℝ) ^ 2) * dissipativeWitnessLeft.numericalRadius *
      dissipativeWitnessRight.numericalRadius ≤ 1417 / 10 := by
    rw [mul_assoc]
    linarith [mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 1 + (3 / 10 : ℝ) ^ 2)]
  let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℂ), (4 / 5 : ℂ) * Complex.I]
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖(3 / 5 : ℂ)‖ ^ 2 + ‖(4 / 5 : ℂ) * Complex.I‖ ^ 2 = 1
      rw [norm_mul, Complex.norm_I, mul_one]
      norm_num
    nlinarith [norm_nonneg u]
  have hinner : ⟪u, (dissipativeWitnessLeft * dissipativeWitnessRight).toEuclideanLin u⟫_ℂ =
      (839 / 5 : ℂ) := by
    simp only [u, PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, mulVec, dotProduct,
      Fin.sum_univ_two, cons_val_zero, cons_val_one, starRingEnd_apply,
      Matrix.mul_apply, dissipativeWitnessLeft_apply, dissipativeWitnessRight_apply]
    apply Complex.ext <;> simp; norm_num
  have hrhs :
      (839 / 5 : ℝ) ≤ (dissipativeWitnessLeft * dissipativeWitnessRight).numericalRadius := by
    have hmem : (839 / 5 : ℂ) ∈
        (dissipativeWitnessLeft * dissipativeWitnessRight).numericalRange :=
      mem_numericalRange_iff.mpr ⟨u, hu, hinner⟩
    simpa using norm_le_numericalRadius_of_mem hmem
  linarith

/-- Counterexample to the dissipative Hadamard-product bound: for `X = dissipativeWitnessLeft`,
`(1 + a^2) * w(X) * w(X) ≤ 1417 / 10 < 741 / 5 ≤ w(X ⊙ X)`. -/
theorem dissipativeWitness_hadamard_gt_one_add_max_re_inv_im_sq :
    (1 + (max
      (dissipativeWitnessLeft.cartesianRe⁻¹ *
        dissipativeWitnessLeft.cartesianIm).matSpectralRadius
      (dissipativeWitnessLeft.cartesianRe⁻¹ *
        dissipativeWitnessLeft.cartesianIm).matSpectralRadius) ^ 2) *
      dissipativeWitnessLeft.numericalRadius * dissipativeWitnessLeft.numericalRadius <
      (dissipativeWitnessLeft ⊙ dissipativeWitnessLeft).numericalRadius := by
  rw [matSpectralRadius_cartesianRe_inv_mul_cartesianIm_dissipativeWitnessLeft, max_self]
  have hsq : dissipativeWitnessLeft.numericalRadius * dissipativeWitnessLeft.numericalRadius ≤
      130 := by
    calc dissipativeWitnessLeft.numericalRadius * dissipativeWitnessLeft.numericalRadius
        ≤ Real.sqrt 130 * Real.sqrt 130 :=
          mul_le_mul numericalRadius_dissipativeWitnessLeft_le
            numericalRadius_dissipativeWitnessLeft_le (numericalRadius_nonneg _) (by positivity)
      _ = 130 := Real.mul_self_sqrt (by norm_num)
  have hlhs : (1 + (3 / 10 : ℝ) ^ 2) * dissipativeWitnessLeft.numericalRadius *
      dissipativeWitnessLeft.numericalRadius ≤ 1417 / 10 := by
    rw [mul_assoc]
    linarith [mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 1 + (3 / 10 : ℝ) ^ 2)]
  linarith [hadamard_self_numericalRadius_ge]

/-- Counterexample to the dissipative Hadamard diagonal bound: for `X = dissipativeWitnessLeft`,
`(1 + a^2) * min (max_j ‖X_{jj}‖ * w(X)) (max_j ‖X_{jj}‖ * w(X)) < w(X ⊙ X)`. -/
theorem dissipativeWitness_hadamard_gt_one_add_max_re_inv_im_sq_diag :
    (1 + (max
      (dissipativeWitnessLeft.cartesianRe⁻¹ *
        dissipativeWitnessLeft.cartesianIm).matSpectralRadius
      (dissipativeWitnessLeft.cartesianRe⁻¹ *
        dissipativeWitnessLeft.cartesianIm).matSpectralRadius) ^ 2) *
      min
        ((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖dissipativeWitnessLeft j j‖) *
          dissipativeWitnessLeft.numericalRadius)
        ((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖dissipativeWitnessLeft j j‖) *
          dissipativeWitnessLeft.numericalRadius) <
      (dissipativeWitnessLeft ⊙ dissipativeWitnessLeft).numericalRadius := by
  rw [matSpectralRadius_cartesianRe_inv_mul_cartesianIm_dissipativeWitnessLeft, max_self, min_self]
  have hdiag_le :
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖dissipativeWitnessLeft j j‖) ≤ 9 := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    fin_cases j
    · simp
    · simp
  have hw_le : dissipativeWitnessLeft.numericalRadius ≤ 12 :=
    numericalRadius_dissipativeWitnessLeft_le.trans
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hmul_le :
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖dissipativeWitnessLeft j j‖) *
        dissipativeWitnessLeft.numericalRadius ≤ 108 := by
    calc (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖dissipativeWitnessLeft j j‖) *
          dissipativeWitnessLeft.numericalRadius
        ≤ 9 * 12 := mul_le_mul hdiag_le hw_le (numericalRadius_nonneg _) (by norm_num)
      _ = 108 := by norm_num
  have hlhs : (1 + (3 / 10 : ℝ) ^ 2) *
      ((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖dissipativeWitnessLeft j j‖) *
        dissipativeWitnessLeft.numericalRadius) ≤ 2943 / 25 := by
    linarith [mul_le_mul_of_nonneg_left hmul_le (by norm_num : (0 : ℝ) ≤ 1 + (3 / 10 : ℝ) ^ 2)]
  linarith [hadamard_self_numericalRadius_ge]

/-- Explicit `2`-factor counterexample to the literal dissipative Corollary 2.4 (`List.ofFn`): for
`X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![dissipativeWitnessLeft, dissipativeWitnessRight]`, every
`X j` is strictly dissipative with invertible `cartesianRe`, yet
`(1 + (sup'_j ρ((X j).cartesianRe⁻¹ * (X j).cartesianIm))^2)^(2/2) * ∏ j, w(X j) <
w((List.ofFn X).prod)`. -/
theorem dissipativeWitness_ofFn_prod_gt_one_add_sup'_re_inv_im_sq :
    let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![dissipativeWitnessLeft, dissipativeWitnessRight]
    (∀ j, (X j).IsStrictlyDissipativeIm) ∧ (∀ j, IsUnit (X j).cartesianRe) ∧
      (1 + (Finset.univ.sup' Finset.univ_nonempty fun j ↦
        ((X j).cartesianRe⁻¹ * (X j).cartesianIm).matSpectralRadius) ^ 2) ^ ((2 : ℝ) / 2) *
        ∏ j : Fin 2, (X j).numericalRadius < ((List.ofFn X).prod).numericalRadius := by
  dsimp only
  set X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![dissipativeWitnessLeft, dissipativeWitnessRight]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · fin_cases j
    · exact isStrictlyDissipativeIm_dissipativeWitnessLeft
    · exact isStrictlyDissipativeIm_dissipativeWitnessRight
  · fin_cases j
    · exact isUnit_cartesianRe_dissipativeWitnessLeft
    · exact isUnit_cartesianRe_dissipativeWitnessRight
  · have hsup : (Finset.univ.sup' Finset.univ_nonempty fun j ↦
        ((X j).cartesianRe⁻¹ * (X j).cartesianIm).matSpectralRadius) = 3 / 10 := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
      · fin_cases j
        · simp [X, matSpectralRadius_cartesianRe_inv_mul_cartesianIm_dissipativeWitnessLeft]
        · simp [X, matSpectralRadius_cartesianRe_inv_mul_cartesianIm_dissipativeWitnessRight]
      · calc (3 / 10 : ℝ)
            = ((X 0).cartesianRe⁻¹ * (X 0).cartesianIm).matSpectralRadius := by
              simp [X, matSpectralRadius_cartesianRe_inv_mul_cartesianIm_dissipativeWitnessLeft]
          _ ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦
              ((X j).cartesianRe⁻¹ * (X j).cartesianIm).matSpectralRadius :=
            Finset.le_sup' (fun j : Fin 2 ↦
              ((X j).cartesianRe⁻¹ * (X j).cartesianIm).matSpectralRadius) (Finset.mem_univ 0)
    have htwo : ((2 : ℝ) / 2) = 1 := by norm_num
    have hprod : ∏ j : Fin 2, (X j).numericalRadius =
        dissipativeWitnessLeft.numericalRadius * dissipativeWitnessRight.numericalRadius := by
      simp [X, Fin.prod_univ_two]
    have hlist : (List.ofFn X).prod = dissipativeWitnessLeft * dissipativeWitnessRight := by
      simp [X]
    rw [hsup, htwo, Real.rpow_one, hprod, hlist, ← mul_assoc]
    have hbase := dissipativeWitness_mul_gt_one_add_max_re_inv_im_sq
    rw [matSpectralRadius_cartesianRe_inv_mul_cartesianIm_dissipativeWitnessLeft,
      matSpectralRadius_cartesianRe_inv_mul_cartesianIm_dissipativeWitnessRight, max_self] at hbase
    exact hbase

/-- Explicit `2`-factor counterexample to the literal dissipative Corollary 2.6 (`hadamardFinProd`):
for `X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![dissipativeWitnessLeft, dissipativeWitnessLeft]`,
every `X j` is strictly dissipative with invertible `cartesianRe`, yet
`(1 + (sup'_j ρ((X j).cartesianRe⁻¹ * (X j).cartesianIm))^2)^(2/2) * ∏ j, w(X j) <
w(hadamardFinProd X)`. -/
theorem dissipativeWitness_hadamardFinProd_gt_one_add_sup'_re_inv_im_sq :
    let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![dissipativeWitnessLeft, dissipativeWitnessLeft]
    (∀ j, (X j).IsStrictlyDissipativeIm) ∧ (∀ j, IsUnit (X j).cartesianRe) ∧
      (1 + (Finset.univ.sup' Finset.univ_nonempty fun j ↦
        ((X j).cartesianRe⁻¹ * (X j).cartesianIm).matSpectralRadius) ^ 2) ^ ((2 : ℝ) / 2) *
        ∏ j : Fin 2, (X j).numericalRadius < (hadamardFinProd X).numericalRadius := by
  dsimp only
  set X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![dissipativeWitnessLeft, dissipativeWitnessLeft]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · fin_cases j <;> exact isStrictlyDissipativeIm_dissipativeWitnessLeft
  · fin_cases j <;> exact isUnit_cartesianRe_dissipativeWitnessLeft
  · have hsup : (Finset.univ.sup' Finset.univ_nonempty fun j ↦
        ((X j).cartesianRe⁻¹ * (X j).cartesianIm).matSpectralRadius) = 3 / 10 := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
      · fin_cases j <;>
          simp [X, matSpectralRadius_cartesianRe_inv_mul_cartesianIm_dissipativeWitnessLeft]
      · calc (3 / 10 : ℝ)
            = ((X 0).cartesianRe⁻¹ * (X 0).cartesianIm).matSpectralRadius := by
              simp [X, matSpectralRadius_cartesianRe_inv_mul_cartesianIm_dissipativeWitnessLeft]
          _ ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦
              ((X j).cartesianRe⁻¹ * (X j).cartesianIm).matSpectralRadius :=
            Finset.le_sup' (fun j : Fin 2 ↦
              ((X j).cartesianRe⁻¹ * (X j).cartesianIm).matSpectralRadius) (Finset.mem_univ 0)
    have htwo : ((2 : ℝ) / 2) = 1 := by norm_num
    have hprod : ∏ j : Fin 2, (X j).numericalRadius =
        dissipativeWitnessLeft.numericalRadius * dissipativeWitnessLeft.numericalRadius := by
      simp [X, Fin.prod_univ_two]
    have hhad : hadamardFinProd X = dissipativeWitnessLeft ⊙ dissipativeWitnessLeft := by
      rw [hadamardFinProd_two]
      rfl
    rw [hsup, htwo, Real.rpow_one, hprod, hhad, ← mul_assoc]
    have hbase := dissipativeWitness_hadamard_gt_one_add_max_re_inv_im_sq
    rw [matSpectralRadius_cartesianRe_inv_mul_cartesianIm_dissipativeWitnessLeft,
      max_self] at hbase
    exact hbase

end ProductCounterexamples

end Papers.arxiv_2207_08721

end

end
