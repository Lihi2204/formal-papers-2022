module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Vielma-Leal, Ademir Pastor,
   "Exact Controllability and Stabilization for Linear Dispersive PDE’s on the Two-Dimensional
   Torus", arXiv:2210.09130, https://arxiv.org/abs/2210.09130, DOI:
   https://doi.org/10.1137/22m1529361. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09130.MomentMethod

/-!
# Dispersive Model Operators, Symbols, and Eigenvalue Gaps

Periodic spatial differential and nonlocal operators (`partialX`, `partialY`, `laplacian2D`,
`hilbertTransformX`, `fracDerivX`), Fourier multiplier symbols `b`, operator-symbol bridge
identities (`L = -Δ`, `L = ℋ^{(x)} ∂_y`, `L = ℋ^{(x)} ∂_x - ∂_y²`, `L = D_x^α - ∂_y²`), order
bounds (`IsOrderMultiplier`), spectral symmetry/multiplicity hypotheses (`HypH2`, `HypH3`), and
uniform and asymptotic eigenvalue gaps (`eigenvalueGap`, `asymptoticEigenvalueGap`) for the four
two-dimensional periodic dispersive PDE models of Section 6 of `arXiv:2210.09130`:
1. Zakharov–Kuznetsov (`zkSymbol`, Subsection 6.1),
2. Two-dimensional Benjamin–Ono (`bo2dSymbol`, Subsection 6.2, including unbounded off-axis
   eigenvalue multiplicity),
3. Benjamin–Ono–Zakharov–Kuznetsov (`bozkSymbol`, Subsection 6.3),
4. Dispersion-generalized BOZK (`dgbozkSymbol`, Subsection 6.4), including exact gaps `γ = γ' = 1`
   at positive integer exponents `α = m ≥ 1`.

Non-integer `dgbozkSymbol` gap counterexamples and the superlinear infinite-gap witness for
Remark 4.8 live in `Papers.arxiv_2210_09130.ModelCounterexamples`.

## Main declarations

* Spatial differential operators: `Papers.arxiv_2210_09130.partialX`,
  `Papers.arxiv_2210_09130.partialY`, `Papers.arxiv_2210_09130.laplacian2D`,
  `Papers.arxiv_2210_09130.laplacian2D_eq_partialX_sq_add_partialY_sq`,
  `Papers.arxiv_2210_09130.dxL_eq_partialX_opL`.
* Zakharov–Kuznetsov (Subsection 6.1): `Papers.arxiv_2210_09130.zkSymbol`,
  `Papers.arxiv_2210_09130.opL_zkSymbol_eq_neg_laplacian2D`,
  `Papers.arxiv_2210_09130.dxL_zkSymbol_eq_neg_partialX_laplacian2D`,
  `Papers.arxiv_2210_09130.isOrderMultiplier_zkSymbol`,
  `Papers.arxiv_2210_09130.hypH3_zkSymbol`,
  `Papers.arxiv_2210_09130.eigenvalueGap_zkSymbol`,
  `Papers.arxiv_2210_09130.asymptoticEigenvalueGap_zkSymbol`.
* 2D Benjamin–Ono (Subsection 6.2): `Papers.arxiv_2210_09130.hilbertTransformX`,
  `Papers.arxiv_2210_09130.adjoint_hilbertTransformX`,
  `Papers.arxiv_2210_09130.bo2dSymbol`,
  `Papers.arxiv_2210_09130.opL_bo2dSymbol_eq_hilbertTransformX_partialY`,
  `Papers.arxiv_2210_09130.dxL_bo2dSymbol_eq_hilbertTransformX_partialX_partialY`,
  `Papers.arxiv_2210_09130.unbounded_multiplicity_bo2dSymbol`,
  `Papers.arxiv_2210_09130.isOrderMultiplier_bo2dSymbol`,
  `Papers.arxiv_2210_09130.hypH2_bo2dSymbol`,
  `Papers.arxiv_2210_09130.eigenvalueGap_bo2dSymbol`,
  `Papers.arxiv_2210_09130.asymptoticEigenvalueGap_bo2dSymbol`.
* Benjamin–Ono–Zakharov–Kuznetsov (Subsection 6.3): `Papers.arxiv_2210_09130.bozkSymbol`,
  `Papers.arxiv_2210_09130.opL_bozkSymbol_eq_hilbertTransformX_partialX_sub_partialY_sq`,
  `Papers.arxiv_2210_09130.dxL_bozkSymbol_eq_hilbertTransformX_partialX_sq_sub`,
  `Papers.arxiv_2210_09130.isOrderMultiplier_bozkSymbol`,
  `Papers.arxiv_2210_09130.hypH3_bozkSymbol`,
  `Papers.arxiv_2210_09130.eigenvalueGap_bozkSymbol`,
  `Papers.arxiv_2210_09130.asymptoticEigenvalueGap_bozkSymbol`.
* Dispersion-generalized BOZK (Subsection 6.4):
  `Papers.arxiv_2210_09130.fracDerivX`, `Papers.arxiv_2210_09130.dgbozkSymbol`,
  `Papers.arxiv_2210_09130.dgbozkSymbol_one`, `Papers.arxiv_2210_09130.dgbozkSymbol_two`,
  `Papers.arxiv_2210_09130.opL_dgbozkSymbol_eq_fracDerivX_sub_partialY_sq`,
  `Papers.arxiv_2210_09130.dxL_dgbozkSymbol_eq_fracDerivX_partialX_sub_partialX_partialY_sq`,
  `Papers.arxiv_2210_09130.isOrderMultiplier_dgbozkSymbol`,
  `Papers.arxiv_2210_09130.hypH3_dgbozkSymbol`,
  `Papers.arxiv_2210_09130.asymptoticEigenvalueGap_dgbozkSymbol_natCast`,
  `Papers.arxiv_2210_09130.eigenvalueGap_dgbozkSymbol_natCast`.

## Source correspondence

* `Control_Stab_2D_BO2022_submitted.tex`: Section 1 (`L216`,
  Remark 1.3) and Section 6: Subsection 6.1 (`\eqref{LZK}`, `L1453–1486`),
  Subsection 6.2 (`\label{BOexample}`, `\eqref{2DBO}`–`\eqref{2DBO1}`, `L1490–1531`),
  Subsection 6.3 (`\eqref{BOZK}`–`\eqref{BOZK1}`, `L1537–1580`), and Subsection 6.4
  (`\eqref{DGBOZK}`–`\eqref{key1}`, `L1585–1641`).

## Formalization Notes

None (see `Papers.arxiv_2210_09130.ModelCounterexamples` for non-integer `α > 0` gap
counterexamples in Subsection 6.4).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2210_09130

/-! ### 1. Spatial Partial Derivatives and Bidimensional Laplacian on `H_p^s(𝕋²)` -/

private theorem sobolevWeight_mul_partialX_le (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    sobolevWeight (s - 1) k * ‖Complex.I * (k.1 : ℂ) * u.coeff k‖ ≤
      1 * (sobolevWeight s k * ‖u.coeff k‖) := by
  have hpos : 0 < 1 + freqNorm k := zero_lt_one.trans_le (one_le_one_add_freqNorm k)
  have hk1 : |(k.1 : ℝ)| ≤ 1 + freqNorm k :=
    (abs_fst_le_freqNorm k).trans (by linarith [freqNorm_nonneg k])
  have hnorm_fst : ‖(k.1 : ℂ)‖ = |(k.1 : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  rw [one_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, hnorm_fst, sobolevWeight_def,
    sobolevWeight_def]
  calc 2 * Real.pi * (1 + freqNorm k) ^ (s - 1) * (|(k.1 : ℝ)| * ‖u.coeff k‖)
      ≤ 2 * Real.pi * (1 + freqNorm k) ^ (s - 1) * ((1 + freqNorm k) * ‖u.coeff k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk1 (norm_nonneg _))
          (mul_nonneg Real.two_pi_pos.le (Real.rpow_nonneg hpos.le _))
    _ = 2 * Real.pi * ((1 + freqNorm k) ^ (s - 1) * (1 + freqNorm k) ^ (1 : ℝ)) *
          ‖u.coeff k‖ := by rw [Real.rpow_one]; ring
    _ = 2 * Real.pi * (1 + freqNorm k) ^ s * ‖u.coeff k‖ := by
        rw [← Real.rpow_add hpos, sub_add_cancel]

/-- Periodic spatial partial derivative `∂_x : H_p^s(𝕋²) →L[ℂ] H_p^{s - 1}(𝕋²)` with Fourier
multiplier `i k₁`. -/
def partialX (s : ℝ) : TorusSobolev2 s →L[ℂ] TorusSobolev2 (s - 1) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ Complex.I * (k.1 : ℂ) * u.coeff k,
        memℓp_of_forall_le zero_le_one (sobolevWeight_mul_partialX_le s u)⟩
      map_add' := fun _ _ ↦ by ext k; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext k; simp [mul_left_comm] }
    1 fun u ↦ norm_le_of_forall_le zero_le_one (sobolevWeight_mul_partialX_le s u)

theorem partialX_def (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (partialX s u).coeff k = Complex.I * (k.1 : ℂ) * u.coeff k := by rfl

@[simp, grind =] theorem partialX_coeff (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (partialX s u).coeff k = Complex.I * (k.1 : ℂ) * u.coeff k := by rfl

/-- Action of `partialX` on Fourier basis modes `ψ_k`. -/
@[simp, grind =] theorem partialX_psiMode (s : ℝ) (k : ℤ × ℤ) :
    partialX s (psiMode s k) = (Complex.I * (k.1 : ℂ)) • psiMode (s - 1) k := by
  ext j
  simp only [partialX_coeff, smul_coeff, psiMode_coeff]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

private theorem sobolevWeight_mul_partialY_le (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    sobolevWeight (s - 1) k * ‖Complex.I * (k.2 : ℂ) * u.coeff k‖ ≤
      1 * (sobolevWeight s k * ‖u.coeff k‖) := by
  have hpos : 0 < 1 + freqNorm k := zero_lt_one.trans_le (one_le_one_add_freqNorm k)
  have hk2 : |(k.2 : ℝ)| ≤ 1 + freqNorm k :=
    (abs_snd_le_freqNorm k).trans (by linarith [freqNorm_nonneg k])
  have hnorm_snd : ‖(k.2 : ℂ)‖ = |(k.2 : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  rw [one_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, hnorm_snd, sobolevWeight_def,
    sobolevWeight_def]
  calc 2 * Real.pi * (1 + freqNorm k) ^ (s - 1) * (|(k.2 : ℝ)| * ‖u.coeff k‖)
      ≤ 2 * Real.pi * (1 + freqNorm k) ^ (s - 1) * ((1 + freqNorm k) * ‖u.coeff k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk2 (norm_nonneg _))
          (mul_nonneg Real.two_pi_pos.le (Real.rpow_nonneg hpos.le _))
    _ = 2 * Real.pi * ((1 + freqNorm k) ^ (s - 1) * (1 + freqNorm k) ^ (1 : ℝ)) *
          ‖u.coeff k‖ := by rw [Real.rpow_one]; ring
    _ = 2 * Real.pi * (1 + freqNorm k) ^ s * ‖u.coeff k‖ := by
        rw [← Real.rpow_add hpos, sub_add_cancel]

/-- Periodic spatial partial derivative `∂_y : H_p^s(𝕋²) →L[ℂ] H_p^{s - 1}(𝕋²)` with Fourier
multiplier `i k₂`. -/
def partialY (s : ℝ) : TorusSobolev2 s →L[ℂ] TorusSobolev2 (s - 1) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ Complex.I * (k.2 : ℂ) * u.coeff k,
        memℓp_of_forall_le zero_le_one (sobolevWeight_mul_partialY_le s u)⟩
      map_add' := fun _ _ ↦ by ext k; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext k; simp [mul_left_comm] }
    1 fun u ↦ norm_le_of_forall_le zero_le_one (sobolevWeight_mul_partialY_le s u)

theorem partialY_def (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (partialY s u).coeff k = Complex.I * (k.2 : ℂ) * u.coeff k := by rfl

@[simp, grind =] theorem partialY_coeff (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (partialY s u).coeff k = Complex.I * (k.2 : ℂ) * u.coeff k := by rfl

/-- Action of `partialY` on Fourier basis modes `ψ_k`. -/
@[simp, grind =] theorem partialY_psiMode (s : ℝ) (k : ℤ × ℤ) :
    partialY s (psiMode s k) = (Complex.I * (k.2 : ℂ)) • psiMode (s - 1) k := by
  ext j
  simp only [partialY_coeff, smul_coeff, psiMode_coeff]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

private theorem sobolevWeight_mul_laplacian2D_le (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    sobolevWeight (s - 2) k * ‖-((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2) * u.coeff k‖ ≤
      1 * (sobolevWeight s k * ‖u.coeff k‖) := by
  have hpos : 0 < 1 + freqNorm k := zero_lt_one.trans_le (one_le_one_add_freqNorm k)
  have hnorm_sq : ‖-((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2)‖ = freqNorm k ^ 2 := by
    have hcast : -((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2) = ((-(freqNorm k ^ 2) : ℝ) : ℂ) := by
      rw [freqNorm_sq]; push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _)]
  have hle_sq : freqNorm k ^ 2 ≤ (1 + freqNorm k) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (freqNorm_nonneg k) (by linarith [freqNorm_nonneg k]) 2
  rw [one_mul, norm_mul, hnorm_sq, sobolevWeight_def, sobolevWeight_def]
  calc 2 * Real.pi * (1 + freqNorm k) ^ (s - 2) * (freqNorm k ^ 2 * ‖u.coeff k‖)
      ≤ 2 * Real.pi * (1 + freqNorm k) ^ (s - 2) * ((1 + freqNorm k) ^ (2 : ℝ) * ‖u.coeff k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle_sq (norm_nonneg _))
          (mul_nonneg Real.two_pi_pos.le (Real.rpow_nonneg hpos.le _))
    _ = 2 * Real.pi * ((1 + freqNorm k) ^ (s - 2) * (1 + freqNorm k) ^ (2 : ℝ)) *
          ‖u.coeff k‖ := by ring
    _ = 2 * Real.pi * (1 + freqNorm k) ^ s * ‖u.coeff k‖ := by
        rw [← Real.rpow_add hpos, sub_add_cancel]

/-- Bidimensional periodic Laplacian `Δ = ∂_x² + ∂_y² : H_p^s(𝕋²) →L[ℂ] H_p^{s - 2}(𝕋²)` with
Fourier multiplier `-(k₁² + k₂²)`. -/
def laplacian2D (s : ℝ) : TorusSobolev2 s →L[ℂ] TorusSobolev2 (s - 2) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ -((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2) * u.coeff k,
        memℓp_of_forall_le zero_le_one (sobolevWeight_mul_laplacian2D_le s u)⟩
      map_add' := fun _ _ ↦ by ext k; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext k; simp [mul_left_comm] }
    1 fun u ↦ norm_le_of_forall_le zero_le_one (sobolevWeight_mul_laplacian2D_le s u)

theorem laplacian2D_def (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (laplacian2D s u).coeff k = -((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2) * u.coeff k := by rfl

@[simp, grind =] theorem laplacian2D_coeff (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (laplacian2D s u).coeff k = -((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2) * u.coeff k := by rfl

/-- Action of `laplacian2D` on Fourier basis modes `ψ_k`. -/
@[simp, grind =] theorem laplacian2D_psiMode (s : ℝ) (k : ℤ × ℤ) :
    laplacian2D s (psiMode s k) = (-((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2)) • psiMode (s - 2) k := by
  ext j
  simp only [laplacian2D_coeff, smul_coeff, psiMode_coeff]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

/-- Decomposition `Δ = ∂_x² + ∂_y²` of `laplacian2D` on periodic Sobolev spaces `H_p^s(𝕋²)`. -/
theorem laplacian2D_eq_partialX_sq_add_partialY_sq (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (laplacian2D s u).coeff k =
      (partialX (s - 1) (partialX s u)).coeff k + (partialY (s - 1) (partialY s u)).coeff k := by
  simp only [laplacian2D_coeff, partialX_coeff, partialY_coeff]
  calc -((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2) * u.coeff k
      = (-1 : ℂ) * (k.1 : ℂ) ^ 2 * u.coeff k + (-1 : ℂ) * (k.2 : ℂ) ^ 2 * u.coeff k := by ring
    _ = Complex.I ^ 2 * (k.1 : ℂ) ^ 2 * u.coeff k +
          Complex.I ^ 2 * (k.2 : ℂ) ^ 2 * u.coeff k := by rw [Complex.I_sq]
    _ = Complex.I * (k.1 : ℂ) * (Complex.I * (k.1 : ℂ) * u.coeff k) +
          Complex.I * (k.2 : ℂ) * (Complex.I * (k.2 : ℂ) * u.coeff k) := by ring

/-- For every multiplier `b` of order `r - 1`, `dxL` coincides modewise with the composition
`∂_x ∘ L` (`partialX ∘ opL`). -/
theorem dxL_eq_partialX_opL (b : ℤ × ℤ → ℝ) {r : ℝ} (hb : IsOrderMultiplier b r) (s : ℝ)
    (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (dxL b hb s u).coeff k = (partialX (s - (r - 1)) (opL b hb s u)).coeff k := by
  simp only [dxL_coeff, dispersionEigenvalue_def, partialX_coeff, opL_coeff]
  push_cast; ring

/-! ### 2. Zakharov–Kuznetsov (ZK) Equation (Subsection 6.1) -/

/-- Fourier multiplier symbol `b(k) = k₁² + k₂²` of `-Δ` for the linear Zakharov–Kuznetsov
equation on `𝕋²`. -/
def zkSymbol (k : ℤ × ℤ) : ℝ := (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2

theorem zkSymbol_def (k : ℤ × ℤ) : zkSymbol k = (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by rfl

theorem zkSymbol_eq_freqNorm_sq (k : ℤ × ℤ) : zkSymbol k = freqNorm k ^ 2 :=
  (freqNorm_sq k).symm

@[simp, grind =] theorem dispersionEigenvalue_zkSymbol (k : ℤ × ℤ) :
    dispersionEigenvalue zkSymbol k = (k.1 : ℝ) * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
  rw [dispersionEigenvalue_def, zkSymbol_def]

/-- `zkSymbol` is a multiplier symbol of order `3 - 1 = 2` (`|b(k)| ≤ |k|²`). -/
theorem isOrderMultiplier_zkSymbol : IsOrderMultiplier zkSymbol 3 := by
  refine ⟨by norm_num, 1, one_pos, 0, le_rfl, fun k _ ↦ ?_⟩
  rw [zkSymbol_eq_freqNorm_sq, abs_of_nonneg (sq_nonneg _), one_mul,
    show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Operator-symbol bridge `L = -Δ` for the linear Zakharov–Kuznetsov equation on `H_p^s(𝕋²)`. -/
theorem opL_zkSymbol_eq_neg_laplacian2D (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (opL zkSymbol isOrderMultiplier_zkSymbol s u).coeff k = (-laplacian2D s u).coeff k := by
  simp only [opL_coeff, zkSymbol_def, neg_coeff, laplacian2D_coeff]
  push_cast; ring

/-- Dispersive operator bridge `∂_x L = -∂_x Δ` for the linear Zakharov–Kuznetsov equation on
`H_p^s(𝕋²)`. -/
theorem dxL_zkSymbol_eq_neg_partialX_laplacian2D (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (dxL zkSymbol isOrderMultiplier_zkSymbol s u).coeff k =
      -(partialX (s - 2) (laplacian2D s u)).coeff k := by
  simp only [dxL_coeff, dispersionEigenvalue_zkSymbol, partialX_coeff, laplacian2D_coeff]
  push_cast; ring

/-- Spectral symmetry and off-axis multiplicity hypothesis `(H3)` for `zkSymbol`. -/
theorem hypH3_zkSymbol : HypH3 zkSymbol := by
  rw [hypH3_def]
  refine
    { odd_fst := fun k₁ k₂ ↦ by simp only [dispersionEigenvalue_zkSymbol, Int.cast_neg]; ring
      even_snd := fun k₁ k₂ ↦ by simp only [dispersionEigenvalue_zkSymbol, Int.cast_neg]; ring
      unique_snd := fun {k₁} k₂ j₂ hk₁ heq ↦ ?_
      unique_fst := fun k₁ {k₂} j₁ hk₂ heq ↦ ?_ }
  · simp only [dispersionEigenvalue_zkSymbol] at heq
    have hk₁' : (k₁ : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk₁
    have hsq_real : (j₂ : ℝ) ^ 2 = (k₂ : ℝ) ^ 2 := by
      linarith [mul_left_cancel₀ hk₁' heq]
    have hsq_int : j₂ ^ 2 = k₂ ^ 2 := by exact_mod_cast hsq_real
    exact sq_eq_sq_iff_eq_or_eq_neg.1 hsq_int
  · simp only [dispersionEigenvalue_zkSymbol] at heq
    have hk₂_pos : 0 < (k₂ : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.2 hk₂)
    have hfac : ((j₁ : ℝ) - k₁) *
        (((j₁ : ℝ) + (k₁ : ℝ) / 2) ^ 2 + 3 * (k₁ : ℝ) ^ 2 / 4 + (k₂ : ℝ) ^ 2) = 0 := by
      linarith
    have hpos : 0 < ((j₁ : ℝ) + (k₁ : ℝ) / 2) ^ 2 + 3 * (k₁ : ℝ) ^ 2 / 4 + (k₂ : ℝ) ^ 2 := by
      positivity
    have hj : (j₁ : ℝ) = (k₁ : ℝ) := sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_right hpos.ne')
    exact_mod_cast hj

private theorem one_le_gaps_zkSymbol :
    1 ≤ eigenvalueGap (dispersionEigenvalue zkSymbol) ∧
      1 ≤ asymptoticEigenvalueGap (dispersionEigenvalue zkSymbol) :=
  one_le_eigenvalueGap_of_int fun k ↦
    ⟨k.1 * (k.1 ^ 2 + k.2 ^ 2), by simp [dispersionEigenvalue_zkSymbol]⟩

/-- Asymptotic eigenvalue gap `γ' = 1` for the linear Zakharov–Kuznetsov symbol, witnessed along
`p_n = (4^n, 0)` and `q_n = (1, 8^n)` where `|64^n - (1 + 64^n)| = 1`. -/
theorem asymptoticEigenvalueGap_zkSymbol :
    asymptoticEigenvalueGap (dispersionEigenvalue zkSymbol) = 1 := by
  refine le_antisymm ?_ one_le_gaps_zkSymbol.2
  let p : ℕ → ℤ × ℤ := fun n ↦ ((4 : ℤ) ^ n, 0)
  let q : ℕ → ℤ × ℤ := fun n ↦ (1, (8 : ℤ) ^ n)
  have hp_val (n : ℕ) : dispersionEigenvalue zkSymbol (p n) = (64 : ℝ) ^ n := by
    simp only [p, dispersionEigenvalue_zkSymbol, Int.cast_pow, Int.cast_ofNat, Int.cast_zero]
    have hpow : ((4 : ℝ) ^ n) ^ 3 = (64 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linarith [hpow, show (4 : ℝ) ^ n * (((4 : ℝ) ^ n) ^ 2 + 0 ^ 2) = ((4 : ℝ) ^ n) ^ 3 by ring]
  have hq_val (n : ℕ) : dispersionEigenvalue zkSymbol (q n) = 1 + (64 : ℝ) ^ n := by
    simp only [q, dispersionEigenvalue_zkSymbol, Int.cast_one, Int.cast_pow, Int.cast_ofNat,
      one_mul]
    have hpow : ((8 : ℝ) ^ n) ^ 2 = (64 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hpow]; ring
  have hmono64 : StrictMono (fun n : ℕ ↦ (64 : ℝ) ^ n) :=
    pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 64)
  have hp_inj : Function.Injective (fun n : ℕ ↦ dispersionEigenvalue zkSymbol (p n)) := by
    simpa only [hp_val] using hmono64.injective
  have hq_inj : Function.Injective (fun n : ℕ ↦ dispersionEigenvalue zkSymbol (q n)) := by
    refine StrictMono.injective fun a b hab ↦ ?_
    rw [hq_val, hq_val]
    linarith [hmono64 hab]
  simpa using asymptoticEigenvalueGap_le_of_seq (δ := 1) hp_inj hq_inj
    (fun n ↦ by rw [hp_val, hq_val]; linarith)
    (fun n ↦ by rw [hp_val, hq_val]; norm_num)

/-- Uniform eigenvalue gap `γ = 1` for the linear Zakharov–Kuznetsov symbol. -/
theorem eigenvalueGap_zkSymbol : eigenvalueGap (dispersionEigenvalue zkSymbol) = 1 :=
  le_antisymm
    ((eigenvalueGap_le_asymptoticEigenvalueGap _).trans asymptoticEigenvalueGap_zkSymbol.le)
    one_le_gaps_zkSymbol.1

/-! ### 3. Two-Dimensional Benjamin–Ono (2D-BO) Equation (Subsection 6.2) -/

private theorem norm_int_sign_complex_le_one (m : ℤ) : ‖(Int.sign m : ℂ)‖ ≤ 1 := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [Int.sign_eq_neg_one_of_neg hm]; simp
  · simp
  · rw [Int.sign_eq_one_of_pos hm]; simp

private theorem abs_int_sign_real_le_one (m : ℤ) : |(Int.sign m : ℝ)| ≤ 1 := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [Int.sign_eq_neg_one_of_neg hm]; simp
  · simp
  · rw [Int.sign_eq_one_of_pos hm]; simp

private theorem cast_mul_sign_eq_abs (m : ℤ) : (m : ℝ) * (Int.sign m : ℝ) = |(m : ℝ)| := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [Int.sign_eq_neg_one_of_neg hm, abs_of_neg (Int.cast_lt_zero.2 hm)]
    simp
  · simp
  · rw [Int.sign_eq_one_of_pos hm, abs_of_pos (Int.cast_pos.2 hm)]
    simp

/-- Periodic `x`-Hilbert transform `ℋ^{(x)} : H_p^s(𝕋²) →L[ℂ] H_p^s(𝕋²)` with Fourier multiplier
symbol `-i sgn(k₁)`. -/
def hilbertTransformX (s : ℝ) : TorusSobolev2 s →L[ℂ] TorusSobolev2 s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ -Complex.I * (Int.sign k.1 : ℂ) * u.coeff k,
        memℓp_of_forall_le zero_le_one fun k ↦ by
          rw [one_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (norm_nonneg _) (norm_int_sign_complex_le_one k.1))
            (sobolevWeight_nonneg s k)⟩
      map_add' := fun _ _ ↦ by ext k; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext k; simp [mul_left_comm] }
    1 fun u ↦ norm_le_of_forall_le zero_le_one fun k ↦ by
      change sobolevWeight s k * ‖-Complex.I * (Int.sign k.1 : ℂ) * u.coeff k‖ ≤ _
      rw [one_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg _) (norm_int_sign_complex_le_one k.1))
        (sobolevWeight_nonneg s k)

theorem hilbertTransformX_def (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (hilbertTransformX s u).coeff k = -Complex.I * (Int.sign k.1 : ℂ) * u.coeff k := by rfl

@[simp, grind =] theorem hilbertTransformX_coeff (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (hilbertTransformX s u).coeff k = -Complex.I * (Int.sign k.1 : ℂ) * u.coeff k := by rfl

/-- Action of `hilbertTransformX` on Fourier basis modes `ψ_k`. -/
@[simp, grind =] theorem hilbertTransformX_psiMode (s : ℝ) (k : ℤ × ℤ) :
    hilbertTransformX s (psiMode s k) = (-Complex.I * (Int.sign k.1 : ℂ)) • psiMode s k := by
  ext j
  simp only [hilbertTransformX_coeff, smul_coeff, psiMode_coeff]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

/-- Skew-symmetry of `hilbertTransformX` on `H_p^s(𝕋²)` (including `L_p^2(𝕋²)` at `s = 0`). -/
theorem inner_hilbertTransformX_skew (s : ℝ) (u v : TorusSobolev2 s) :
    ⟪hilbertTransformX s u, v⟫_ℂ = -⟪u, hilbertTransformX s v⟫_ℂ := by
  rw [inner_eq_tsum, inner_eq_tsum, ← mul_neg, ← tsum_neg]
  congr 1; refine tsum_congr fun k ↦ ?_
  simp only [hilbertTransformX_coeff, map_mul, map_neg, Complex.conj_I, map_intCast]
  ring

/-- `hilbertTransformX s` is skew-adjoint on the Hilbert space `H_p^s(𝕋²)` (in particular on
`L_p^2(𝕋²) = TorusSobolev2 0`). -/
@[simp, grind =] theorem adjoint_hilbertTransformX (s : ℝ) :
    ContinuousLinearMap.adjoint (hilbertTransformX s) = -hilbertTransformX s := by
  ext1 u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left,
    inner_hilbertTransformX_skew, neg_neg]

/-- Fourier multiplier symbol `b(k) = k₂ sgn(k₁)` of `ℋ^{(x)} ∂_y` for the linear 2D Benjamin–Ono
equation on `𝕋²`. -/
def bo2dSymbol (k : ℤ × ℤ) : ℝ := (k.2 : ℝ) * (Int.sign k.1 : ℝ)

theorem bo2dSymbol_def (k : ℤ × ℤ) : bo2dSymbol k = (k.2 : ℝ) * (Int.sign k.1 : ℝ) := by rfl

@[simp, grind =] theorem dispersionEigenvalue_bo2dSymbol (k : ℤ × ℤ) :
    dispersionEigenvalue bo2dSymbol k = |(k.1 : ℝ)| * (k.2 : ℝ) := by
  rw [dispersionEigenvalue_def, bo2dSymbol_def, mul_left_comm, cast_mul_sign_eq_abs, mul_comm]

/-- Off-axis eigenvalue multiplicity growth for 2D Benjamin–Ono: at `k' = (2^M, 1)`, the nonzero
eigenvalue `λ_{k'} = 2^M` has multiplicity `m(k') ≥ M + 1`, so `m(k') → ∞` as `λ_{k'} → ∞`. -/
theorem unbounded_multiplicity_bo2dSymbol (M : ℕ) :
    dispersionEigenvalue bo2dSymbol ((2 : ℤ) ^ M, 1) = (2 : ℝ) ^ M ∧
      ((M + 1 : ℕ) : ℕ∞) ≤
        eigenvalueMultiplicity (dispersionEigenvalue bo2dSymbol) ((2 : ℤ) ^ M, 1) := by
  have hval : dispersionEigenvalue bo2dSymbol ((2 : ℤ) ^ M, 1) = (2 : ℝ) ^ M := by
    simp only [dispersionEigenvalue_bo2dSymbol, Int.cast_pow, Int.cast_ofNat, Int.cast_one,
      mul_one]
    exact abs_of_pos (by positivity)
  refine ⟨hval, ?_⟩
  let f : Fin (M + 1) → ℤ × ℤ := fun j ↦ ((2 : ℤ) ^ (j : ℕ), (2 : ℤ) ^ (M - (j : ℕ)))
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have h1 : (2 : ℤ) ^ (i : ℕ) = (2 : ℤ) ^ (j : ℕ) := congrArg Prod.fst hij
    have hnat : (2 : ℕ) ^ (i : ℕ) = (2 : ℕ) ^ (j : ℕ) := by exact_mod_cast h1
    exact Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) hnat)
  let S : Finset (ℤ × ℤ) := Finset.univ.image f
  have hsub : (S : Set (ℤ × ℤ)) ⊆
      eigenvalueFiber (dispersionEigenvalue bo2dSymbol) ((2 : ℤ) ^ M, 1) := by
    intro k hk
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hk) with ⟨j, _, rfl⟩
    rw [mem_eigenvalueFiber_iff, hval]
    simp only [f, dispersionEigenvalue_bo2dSymbol, Int.cast_pow, Int.cast_ofNat]
    rw [abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j : ℕ)), ← pow_add,
      Nat.add_sub_of_le (Nat.le_of_lt_succ j.2)]
  have hcard : S.card = M + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  rw [eigenvalueMultiplicity_def, ← hcard, ← Set.encard_coe_eq_coe_finsetCard]
  exact Set.encard_le_encard hsub

/-- `bo2dSymbol` is a multiplier symbol of order `2 - 1 = 1` (`|b(k)| ≤ |k|`). -/
theorem isOrderMultiplier_bo2dSymbol : IsOrderMultiplier bo2dSymbol 2 := by
  refine ⟨by norm_num, 1, one_pos, 0, le_rfl, fun k _ ↦ ?_⟩
  rw [bo2dSymbol_def, abs_mul, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_int_sign_real_le_one k.1)).trans
    (abs_snd_le_freqNorm k)

/-- Operator-symbol bridge `L = ℋ^{(x)} ∂_y` for the linear 2D Benjamin–Ono equation on
`H_p^s(𝕋²)`. -/
theorem opL_bo2dSymbol_eq_hilbertTransformX_partialY (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (opL bo2dSymbol isOrderMultiplier_bo2dSymbol s u).coeff k =
      (hilbertTransformX (s - 1) (partialY s u)).coeff k := by
  simp only [opL_coeff, bo2dSymbol_def, hilbertTransformX_coeff, partialY_coeff]
  push_cast
  calc (k.2 : ℂ) * (Int.sign k.1 : ℂ) * u.coeff k
      = -(-1 : ℂ) * (Int.sign k.1 : ℂ) * (k.2 : ℂ) * u.coeff k := by ring
    _ = -(Complex.I ^ 2) * (Int.sign k.1 : ℂ) * (k.2 : ℂ) * u.coeff k := by rw [Complex.I_sq]
    _ = -Complex.I * (Int.sign k.1 : ℂ) * (Complex.I * (k.2 : ℂ) * u.coeff k) := by ring

/-- Dispersive operator bridge `∂_x L = ℋ^{(x)} ∂_x ∂_y` for the linear 2D Benjamin–Ono equation on
`H_p^s(𝕋²)`. -/
theorem dxL_bo2dSymbol_eq_hilbertTransformX_partialX_partialY (s : ℝ) (u : TorusSobolev2 s)
    (k : ℤ × ℤ) :
    (dxL bo2dSymbol isOrderMultiplier_bo2dSymbol s u).coeff k =
      (hilbertTransformX (s - 1 - 1) (partialX (s - 1) (partialY s u))).coeff k := by
  simp only [dxL_coeff, dispersionEigenvalue_bo2dSymbol, hilbertTransformX_coeff, partialX_coeff,
    partialY_coeff]
  have habs : ((|(k.1 : ℝ)| : ℝ) : ℂ) = (k.1 : ℂ) * (Int.sign k.1 : ℂ) := by
    rw [← cast_mul_sign_eq_abs]; push_cast; rfl
  rw [Complex.ofReal_mul, habs]
  push_cast
  calc Complex.I * ((k.1 : ℂ) * (Int.sign k.1 : ℂ) * (k.2 : ℂ)) * u.coeff k
      = -(-1 : ℂ) * Complex.I * (Int.sign k.1 : ℂ) * (k.1 : ℂ) * (k.2 : ℂ) * u.coeff k := by ring
    _ = -(Complex.I ^ 2) * Complex.I * (Int.sign k.1 : ℂ) * (k.1 : ℂ) * (k.2 : ℂ) *
          u.coeff k := by rw [Complex.I_sq]
    _ = -Complex.I * (Int.sign k.1 : ℂ) *
          (Complex.I * (k.1 : ℂ) * (Complex.I * (k.2 : ℂ) * u.coeff k)) := by ring

/-- Spectral symmetry and off-axis multiplicity hypothesis `(H2)` for `bo2dSymbol`. -/
theorem hypH2_bo2dSymbol : HypH2 bo2dSymbol := by
  rw [hypH2_def]
  refine
    { even_fst := fun k₁ k₂ ↦ by simp [dispersionEigenvalue_bo2dSymbol]
      odd_snd := fun k₁ k₂ ↦ by simp [dispersionEigenvalue_bo2dSymbol]
      unique_snd := fun {k₁} k₂ j₂ hk₁ heq ↦ ?_
      unique_fst := fun k₁ {k₂} j₁ hk₂ heq ↦ ?_ }
  · simp only [dispersionEigenvalue_bo2dSymbol] at heq
    have hk₁' : |(k₁ : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 hk₁)
    exact_mod_cast mul_left_cancel₀ hk₁' heq
  · simp only [dispersionEigenvalue_bo2dSymbol] at heq
    have hk₂' : (k₂ : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk₂
    have habs_real : |(j₁ : ℝ)| = |(k₁ : ℝ)| := mul_right_cancel₀ hk₂' heq
    have habs_int : |j₁| = |k₁| := by exact_mod_cast habs_real
    exact abs_eq_abs.1 habs_int

private theorem one_le_gaps_bo2dSymbol :
    1 ≤ eigenvalueGap (dispersionEigenvalue bo2dSymbol) ∧
      1 ≤ asymptoticEigenvalueGap (dispersionEigenvalue bo2dSymbol) :=
  one_le_eigenvalueGap_of_int fun k ↦ ⟨|k.1| * k.2, by simp [dispersionEigenvalue_bo2dSymbol]⟩

/-- Asymptotic eigenvalue gap `γ' = 1` for the linear 2D Benjamin–Ono symbol, witnessed along
`p_n = (n + 2, 1)` and `q_n = (n + 1, 1)`. -/
theorem asymptoticEigenvalueGap_bo2dSymbol :
    asymptoticEigenvalueGap (dispersionEigenvalue bo2dSymbol) = 1 := by
  refine le_antisymm ?_ one_le_gaps_bo2dSymbol.2
  let p : ℕ → ℤ × ℤ := fun n ↦ ((n : ℤ) + 2, 1)
  let q : ℕ → ℤ × ℤ := fun n ↦ ((n : ℤ) + 1, 1)
  have hp_val (n : ℕ) : dispersionEigenvalue bo2dSymbol (p n) = (n : ℝ) + 2 := by
    simp only [p, dispersionEigenvalue_bo2dSymbol, Int.cast_add, Int.cast_natCast, Int.cast_ofNat,
      Int.cast_one, mul_one]
    exact abs_of_pos (by positivity)
  have hq_val (n : ℕ) : dispersionEigenvalue bo2dSymbol (q n) = (n : ℝ) + 1 := by
    simp only [q, dispersionEigenvalue_bo2dSymbol, Int.cast_add, Int.cast_natCast, Int.cast_one,
      mul_one]
    exact abs_of_pos (by positivity)
  have hp_inj : Function.Injective (fun n : ℕ ↦ dispersionEigenvalue bo2dSymbol (p n)) :=
    fun a b hab ↦ by
      dsimp only at hab; rw [hp_val, hp_val] at hab; exact_mod_cast add_right_cancel hab
  have hq_inj : Function.Injective (fun n : ℕ ↦ dispersionEigenvalue bo2dSymbol (q n)) :=
    fun a b hab ↦ by
      dsimp only at hab; rw [hq_val, hq_val] at hab; exact_mod_cast add_right_cancel hab
  simpa using asymptoticEigenvalueGap_le_of_seq (δ := 1) hp_inj hq_inj
    (fun n ↦ by rw [hp_val, hq_val]; linarith)
    (fun n ↦ by rw [hp_val, hq_val]; norm_num)

/-- Uniform eigenvalue gap `γ = 1` for the linear 2D Benjamin–Ono symbol. -/
theorem eigenvalueGap_bo2dSymbol : eigenvalueGap (dispersionEigenvalue bo2dSymbol) = 1 :=
  le_antisymm
    ((eigenvalueGap_le_asymptoticEigenvalueGap _).trans asymptoticEigenvalueGap_bo2dSymbol.le)
    one_le_gaps_bo2dSymbol.1

/-! ### 4. Benjamin–Ono–Zakharov–Kuznetsov (BOZK) Equation (Subsection 6.3) -/

/-- Fourier multiplier symbol `b(k) = |k₁| + k₂²` of `ℋ^{(x)} ∂_x - ∂_y²` for the linear
Benjamin–Ono–Zakharov–Kuznetsov equation on `𝕋²`. -/
def bozkSymbol (k : ℤ × ℤ) : ℝ := |(k.1 : ℝ)| + (k.2 : ℝ) ^ 2

theorem bozkSymbol_def (k : ℤ × ℤ) : bozkSymbol k = |(k.1 : ℝ)| + (k.2 : ℝ) ^ 2 := by rfl

@[simp, grind =] theorem dispersionEigenvalue_bozkSymbol (k : ℤ × ℤ) :
    dispersionEigenvalue bozkSymbol k = (k.1 : ℝ) * (|(k.1 : ℝ)| + (k.2 : ℝ) ^ 2) := by
  rw [dispersionEigenvalue_def, bozkSymbol_def]

/-- `bozkSymbol` is a multiplier symbol of order `3 - 1 = 2` (`|b(k)| ≤ 2 |k|²` for `|k| ≥ 1`). -/
theorem isOrderMultiplier_bozkSymbol : IsOrderMultiplier bozkSymbol 3 := by
  refine ⟨by norm_num, 2, two_pos, 1, zero_le_one, fun k hk ↦ ?_⟩
  rw [bozkSymbol_def, abs_of_nonneg (by positivity),
    show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hk1 : |(k.1 : ℝ)| ≤ freqNorm k ^ 2 :=
    (abs_fst_le_freqNorm k).trans (by nlinarith [hk])
  have hk2 : (k.2 : ℝ) ^ 2 ≤ freqNorm k ^ 2 := by
    rw [freqNorm_sq]; linarith [sq_nonneg (k.1 : ℝ)]
  linarith

/-- Operator-symbol bridge `L = ℋ^{(x)} ∂_x - ∂_y²` for the linear BOZK equation on `H_p^s(𝕋²)`. -/
theorem opL_bozkSymbol_eq_hilbertTransformX_partialX_sub_partialY_sq (s : ℝ)
    (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (opL bozkSymbol isOrderMultiplier_bozkSymbol s u).coeff k =
      (hilbertTransformX (s - 1) (partialX s u)).coeff k -
        (partialY (s - 1) (partialY s u)).coeff k := by
  simp only [opL_coeff, bozkSymbol_def, hilbertTransformX_coeff, partialX_coeff, partialY_coeff]
  have habs : ((|(k.1 : ℝ)| : ℝ) : ℂ) = (k.1 : ℂ) * (Int.sign k.1 : ℂ) := by
    rw [← cast_mul_sign_eq_abs]; push_cast; rfl
  rw [Complex.ofReal_add, habs]
  push_cast
  calc ((k.1 : ℂ) * (Int.sign k.1 : ℂ) + (k.2 : ℂ) ^ 2) * u.coeff k
      = (-(-1 : ℂ) * (Int.sign k.1 : ℂ) * (k.1 : ℂ) - (-1 : ℂ) * (k.2 : ℂ) ^ 2) *
          u.coeff k := by ring
    _ = (-(Complex.I ^ 2) * (Int.sign k.1 : ℂ) * (k.1 : ℂ) - Complex.I ^ 2 * (k.2 : ℂ) ^ 2) *
          u.coeff k := by rw [Complex.I_sq]
    _ = -Complex.I * (Int.sign k.1 : ℂ) * (Complex.I * (k.1 : ℂ) * u.coeff k) -
          Complex.I * (k.2 : ℂ) * (Complex.I * (k.2 : ℂ) * u.coeff k) := by ring

/-- Dispersive operator bridge `∂_x L = ℋ^{(x)} ∂_x² - ∂_x ∂_y²` for the linear BOZK equation on
`H_p^s(𝕋²)`. -/
theorem dxL_bozkSymbol_eq_hilbertTransformX_partialX_sq_sub (s : ℝ)
    (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (dxL bozkSymbol isOrderMultiplier_bozkSymbol s u).coeff k =
      (hilbertTransformX (s - 1 - 1) (partialX (s - 1) (partialX s u))).coeff k -
        (partialX (s - 1 - 1) (partialY (s - 1) (partialY s u))).coeff k := by
  simp only [dxL_coeff, dispersionEigenvalue_bozkSymbol, hilbertTransformX_coeff, partialX_coeff,
    partialY_coeff]
  have habs : ((|(k.1 : ℝ)| : ℝ) : ℂ) = (k.1 : ℂ) * (Int.sign k.1 : ℂ) := by
    rw [← cast_mul_sign_eq_abs]; push_cast; rfl
  rw [Complex.ofReal_mul, Complex.ofReal_add, habs]
  push_cast
  calc Complex.I * ((k.1 : ℂ) * ((k.1 : ℂ) * (Int.sign k.1 : ℂ) + (k.2 : ℂ) ^ 2)) * u.coeff k
      = (-(-1 : ℂ) * Complex.I * (Int.sign k.1 : ℂ) * (k.1 : ℂ) ^ 2 -
          (-1 : ℂ) * Complex.I * (k.1 : ℂ) * (k.2 : ℂ) ^ 2) * u.coeff k := by ring
    _ = (-(Complex.I ^ 2) * Complex.I * (Int.sign k.1 : ℂ) * (k.1 : ℂ) ^ 2 -
          Complex.I ^ 2 * Complex.I * (k.1 : ℂ) * (k.2 : ℂ) ^ 2) * u.coeff k := by
          rw [Complex.I_sq]
    _ = -Complex.I * (Int.sign k.1 : ℂ) *
          (Complex.I * (k.1 : ℂ) * (Complex.I * (k.1 : ℂ) * u.coeff k)) -
          Complex.I * (k.1 : ℂ) *
            (Complex.I * (k.2 : ℂ) * (Complex.I * (k.2 : ℂ) * u.coeff k)) := by ring

private theorem monotone_mul_rpow_abs {α : ℝ} (hα : 0 ≤ α) :
    Monotone (fun x : ℝ ↦ x * |x| ^ α) := by
  have hnonneg : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → u * |u| ^ α ≤ v * |v| ^ α := fun {u v} hu huv ↦ by
    rw [abs_of_nonneg hu, abs_of_nonneg (hu.trans huv)]
    exact mul_le_mul huv (Real.rpow_le_rpow hu huv hα) (Real.rpow_nonneg hu α) (hu.trans huv)
  intro x y hxy
  rcases le_or_gt 0 x with hx | hx
  · exact hnonneg hx hxy
  · rcases le_or_gt 0 y with hy | hy
    · exact (mul_nonpos_of_nonpos_of_nonneg hx.le (Real.rpow_nonneg (abs_nonneg x) α)).trans
        (mul_nonneg hy (Real.rpow_nonneg (abs_nonneg y) α))
    · have hle := hnonneg (neg_nonneg.2 hy.le) (neg_le_neg hxy)
      simpa only [abs_neg, neg_mul, neg_neg] using neg_le_neg hle

private theorem strictMono_mul_rpow_abs_add_pos {α c : ℝ} (hα : 0 ≤ α) (hc : 0 < c) :
    StrictMono (fun x : ℝ ↦ x * (|x| ^ α + c)) := fun x y hxy ↦ by
  dsimp only
  rw [mul_add, mul_add]
  exact add_lt_add_of_le_of_lt (monotone_mul_rpow_abs hα hxy.le) (mul_lt_mul_of_pos_right hxy hc)

/-- Spectral symmetry and off-axis multiplicity hypothesis `(H3)` for `bozkSymbol`. -/
theorem hypH3_bozkSymbol : HypH3 bozkSymbol := by
  rw [hypH3_def]
  refine
    { odd_fst := fun k₁ k₂ ↦ by
        simp only [dispersionEigenvalue_bozkSymbol, Int.cast_neg, abs_neg]; ring
      even_snd := fun k₁ k₂ ↦ by simp only [dispersionEigenvalue_bozkSymbol, Int.cast_neg]; ring
      unique_snd := fun {k₁} k₂ j₂ hk₁ heq ↦ ?_
      unique_fst := fun k₁ {k₂} j₁ hk₂ heq ↦ ?_ }
  · simp only [dispersionEigenvalue_bozkSymbol] at heq
    have hk₁' : (k₁ : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk₁
    have hsq_real : (j₂ : ℝ) ^ 2 = (k₂ : ℝ) ^ 2 := by linarith [mul_left_cancel₀ hk₁' heq]
    have hsq_int : j₂ ^ 2 = k₂ ^ 2 := by exact_mod_cast hsq_real
    exact sq_eq_sq_iff_eq_or_eq_neg.1 hsq_int
  · simp only [dispersionEigenvalue_bozkSymbol] at heq
    have hk₂_pos : 0 < (k₂ : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.2 hk₂)
    have hinj := (strictMono_mul_rpow_abs_add_pos zero_le_one hk₂_pos).injective
    have hj : (j₁ : ℝ) = (k₁ : ℝ) := hinj (by simpa only [Real.rpow_one] using heq)
    exact_mod_cast hj

private theorem one_le_gaps_bozkSymbol :
    1 ≤ eigenvalueGap (dispersionEigenvalue bozkSymbol) ∧
      1 ≤ asymptoticEigenvalueGap (dispersionEigenvalue bozkSymbol) :=
  one_le_eigenvalueGap_of_int fun k ↦
    ⟨k.1 * (|k.1| + k.2 ^ 2), by simp [dispersionEigenvalue_bozkSymbol]⟩

/-- Asymptotic eigenvalue gap `γ' = 1` for the linear BOZK symbol, witnessed along
`p_n = (n + 2, 0)` and `q_n = (1, n + 2)` where `|(n + 2)² - (1 + (n + 2)²)| = 1`. -/
theorem asymptoticEigenvalueGap_bozkSymbol :
    asymptoticEigenvalueGap (dispersionEigenvalue bozkSymbol) = 1 := by
  refine le_antisymm ?_ one_le_gaps_bozkSymbol.2
  let p : ℕ → ℤ × ℤ := fun n ↦ ((n : ℤ) + 2, 0)
  let q : ℕ → ℤ × ℤ := fun n ↦ (1, (n : ℤ) + 2)
  have hp_val (n : ℕ) : dispersionEigenvalue bozkSymbol (p n) = ((n : ℝ) + 2) ^ 2 := by
    simp only [p, dispersionEigenvalue_bozkSymbol, Int.cast_add, Int.cast_natCast, Int.cast_ofNat,
      Int.cast_zero]
    rw [abs_of_pos (by positivity)]
    ring
  have hq_val (n : ℕ) : dispersionEigenvalue bozkSymbol (q n) = 1 + ((n : ℝ) + 2) ^ 2 := by
    simp only [q, dispersionEigenvalue_bozkSymbol, Int.cast_one, Int.cast_add, Int.cast_natCast,
      Int.cast_ofNat, abs_one, one_mul]
  have hmono_sq : StrictMono (fun n : ℕ ↦ ((n : ℝ) + 2) ^ 2) := fun a b hab ↦ by
    have hab' : (a : ℝ) + 2 < (b : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hab 2
    exact pow_lt_pow_left₀ hab' (by positivity) two_ne_zero
  have hp_inj : Function.Injective (fun n : ℕ ↦ dispersionEigenvalue bozkSymbol (p n)) := by
    simpa only [hp_val] using hmono_sq.injective
  have hq_inj : Function.Injective (fun n : ℕ ↦ dispersionEigenvalue bozkSymbol (q n)) := by
    refine StrictMono.injective fun a b hab ↦ ?_
    rw [hq_val, hq_val]
    linarith [hmono_sq hab]
  simpa using asymptoticEigenvalueGap_le_of_seq (δ := 1) hp_inj hq_inj
    (fun n ↦ by rw [hp_val, hq_val]; linarith)
    (fun n ↦ by rw [hp_val, hq_val]; norm_num)

/-- Uniform eigenvalue gap `γ = 1` for the linear BOZK symbol. -/
theorem eigenvalueGap_bozkSymbol : eigenvalueGap (dispersionEigenvalue bozkSymbol) = 1 :=
  le_antisymm
    ((eigenvalueGap_le_asymptoticEigenvalueGap _).trans asymptoticEigenvalueGap_bozkSymbol.le)
    one_le_gaps_bozkSymbol.1

/-! ### 5. Dispersion-Generalized BOZK (dgBOZK) Equation (Subsection 6.4) -/

private theorem sobolevWeight_mul_fracDerivX_le {α : ℝ} (hα : 0 < α) (s : ℝ) (u : TorusSobolev2 s)
    (k : ℤ × ℤ) :
    sobolevWeight (s - α) k * ‖((|(k.1 : ℝ)| ^ α : ℝ) : ℂ) * u.coeff k‖ ≤
      1 * (sobolevWeight s k * ‖u.coeff k‖) := by
  have hpos : 0 < 1 + freqNorm k := zero_lt_one.trans_le (one_le_one_add_freqNorm k)
  have hrp : |(k.1 : ℝ)| ^ α ≤ (1 + freqNorm k) ^ α :=
    Real.rpow_le_rpow (abs_nonneg _)
      ((abs_fst_le_freqNorm k).trans (by linarith [freqNorm_nonneg k])) hα.le
  rw [one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α),
    sobolevWeight_def, sobolevWeight_def]
  calc 2 * Real.pi * (1 + freqNorm k) ^ (s - α) * (|(k.1 : ℝ)| ^ α * ‖u.coeff k‖)
      ≤ 2 * Real.pi * (1 + freqNorm k) ^ (s - α) * ((1 + freqNorm k) ^ α * ‖u.coeff k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrp (norm_nonneg _))
          (mul_nonneg Real.two_pi_pos.le (Real.rpow_nonneg hpos.le _))
    _ = 2 * Real.pi * ((1 + freqNorm k) ^ (s - α) * (1 + freqNorm k) ^ α) * ‖u.coeff k‖ := by ring
    _ = 2 * Real.pi * (1 + freqNorm k) ^ s * ‖u.coeff k‖ := by
        rw [← Real.rpow_add hpos, sub_add_cancel]

/-- Periodic fractional `x`-derivative `D_x^α : H_p^s(𝕋²) →L[ℂ] H_p^{s - α}(𝕋²)` (`α > 0`) with
Fourier multiplier symbol `|k₁|^α`. -/
def fracDerivX {α : ℝ} (hα : 0 < α) (s : ℝ) : TorusSobolev2 s →L[ℂ] TorusSobolev2 (s - α) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ ((|(k.1 : ℝ)| ^ α : ℝ) : ℂ) * u.coeff k,
        memℓp_of_forall_le zero_le_one (sobolevWeight_mul_fracDerivX_le hα s u)⟩
      map_add' := fun _ _ ↦ by ext k; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext k; simp [mul_left_comm] }
    1 fun u ↦ norm_le_of_forall_le zero_le_one (sobolevWeight_mul_fracDerivX_le hα s u)

theorem fracDerivX_def {α : ℝ} (hα : 0 < α) (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (fracDerivX hα s u).coeff k = ((|(k.1 : ℝ)| ^ α : ℝ) : ℂ) * u.coeff k := by rfl

@[simp, grind =] theorem fracDerivX_coeff {α : ℝ} (hα : 0 < α) (s : ℝ) (u : TorusSobolev2 s)
    (k : ℤ × ℤ) :
    (fracDerivX hα s u).coeff k = ((|(k.1 : ℝ)| ^ α : ℝ) : ℂ) * u.coeff k := by rfl

@[simp, grind =] theorem fracDerivX_psiMode {α : ℝ} (hα : 0 < α) (s : ℝ) (k : ℤ × ℤ) :
    fracDerivX hα s (psiMode s k) = ((|(k.1 : ℝ)| ^ α : ℝ) : ℂ) • psiMode (s - α) k := by
  ext j
  simp only [fracDerivX_coeff, smul_coeff, psiMode_coeff]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

/-- At `α = 1`, `fracDerivX` coincides with `ℋ^{(x)} ∂_x`. -/
theorem fracDerivX_one_eq_hilbertTransformX_partialX (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (fracDerivX one_pos s u).coeff k = (hilbertTransformX (s - 1) (partialX s u)).coeff k := by
  simp only [fracDerivX_coeff, Real.rpow_one, hilbertTransformX_coeff, partialX_coeff]
  have habs : ((|(k.1 : ℝ)| : ℝ) : ℂ) = (k.1 : ℂ) * (Int.sign k.1 : ℂ) := by
    rw [← cast_mul_sign_eq_abs]; push_cast; rfl
  rw [habs]
  calc (k.1 : ℂ) * (Int.sign k.1 : ℂ) * u.coeff k
      = -(-1 : ℂ) * (Int.sign k.1 : ℂ) * (k.1 : ℂ) * u.coeff k := by ring
    _ = -(Complex.I ^ 2) * (Int.sign k.1 : ℂ) * (k.1 : ℂ) * u.coeff k := by rw [Complex.I_sq]
    _ = -Complex.I * (Int.sign k.1 : ℂ) * (Complex.I * (k.1 : ℂ) * u.coeff k) := by ring

/-- At `α = 2`, `fracDerivX` coincides with `-∂_x²`. -/
theorem fracDerivX_two_eq_neg_partialX_sq (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (fracDerivX two_pos s u).coeff k = -(partialX (s - 1) (partialX s u)).coeff k := by
  simp only [fracDerivX_coeff, partialX_coeff]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  push_cast
  calc (k.1 : ℂ) ^ 2 * u.coeff k
      = -((-1 : ℂ) * (k.1 : ℂ) ^ 2 * u.coeff k) := by ring
    _ = -(Complex.I ^ 2 * (k.1 : ℂ) ^ 2 * u.coeff k) := by rw [Complex.I_sq]
    _ = -(Complex.I * (k.1 : ℂ) * (Complex.I * (k.1 : ℂ) * u.coeff k)) := by ring

/-- Fourier multiplier symbol `b_α(k) = |k₁|^α + k₂²` of `D_x^α - ∂_y²` for the linear
dispersion-generalized BOZK equation on `𝕋²`. -/
def dgbozkSymbol (α : ℝ) (k : ℤ × ℤ) : ℝ := |(k.1 : ℝ)| ^ α + (k.2 : ℝ) ^ 2

theorem dgbozkSymbol_def (α : ℝ) (k : ℤ × ℤ) :
    dgbozkSymbol α k = |(k.1 : ℝ)| ^ α + (k.2 : ℝ) ^ 2 := by rfl

theorem dispersionEigenvalue_dgbozkSymbol (α : ℝ) (k : ℤ × ℤ) :
    dispersionEigenvalue (dgbozkSymbol α) k = (k.1 : ℝ) * (|(k.1 : ℝ)| ^ α + (k.2 : ℝ) ^ 2) := by
  rw [dispersionEigenvalue_def, dgbozkSymbol_def]

/-- At `α = 1`, `dgbozkSymbol` reduces to `bozkSymbol`. -/
@[simp, grind =] theorem dgbozkSymbol_one : dgbozkSymbol 1 = bozkSymbol := by
  ext k; simp [dgbozkSymbol_def, bozkSymbol_def]

/-- At `α = 2`, `dgbozkSymbol` reduces to `zkSymbol`. -/
@[simp, grind =] theorem dgbozkSymbol_two : dgbozkSymbol 2 = zkSymbol := by
  ext k
  rw [dgbozkSymbol_def, zkSymbol_def, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    sq_abs]

/-- For `α > 0`, `dgbozkSymbol α` is a multiplier symbol of order `max 3 (α + 1) - 1 = max 2 α`. -/
theorem isOrderMultiplier_dgbozkSymbol {α : ℝ} (hα : 0 < α) :
    IsOrderMultiplier (dgbozkSymbol α) (max 3 (α + 1)) := by
  refine ⟨le_trans (by norm_num : (1 : ℝ) ≤ 3) (le_max_left _ _), 2, two_pos, 1, zero_le_one,
    fun k hk ↦ ?_⟩
  set m : ℝ := max 3 (α + 1) - 1
  have hm2 : 2 ≤ m := by dsimp [m]; linarith [le_max_left (3 : ℝ) (α + 1)]
  have hmα : α ≤ m := by dsimp [m]; linarith [le_max_right (3 : ℝ) (α + 1)]
  rw [dgbozkSymbol_def, abs_of_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg _) α)
    (sq_nonneg _))]
  have hk1 : |(k.1 : ℝ)| ^ α ≤ freqNorm k ^ m :=
    (Real.rpow_le_rpow (abs_nonneg _) (abs_fst_le_freqNorm k) hα.le).trans
      (Real.rpow_le_rpow_of_exponent_le hk hmα)
  have hk2 : (k.2 : ℝ) ^ 2 ≤ freqNorm k ^ m := by
    have hsq : (k.2 : ℝ) ^ 2 ≤ freqNorm k ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, freqNorm_sq]
      linarith [sq_nonneg (k.1 : ℝ)]
    exact hsq.trans (Real.rpow_le_rpow_of_exponent_le hk hm2)
  linarith

/-- Operator-symbol bridge `L = D_x^α - ∂_y²` for the linear dgBOZK equation on `H_p^s(𝕋²)`. -/
theorem opL_dgbozkSymbol_eq_fracDerivX_sub_partialY_sq {α : ℝ} (hα : 0 < α) (s : ℝ)
    (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (opL (dgbozkSymbol α) (isOrderMultiplier_dgbozkSymbol hα) s u).coeff k =
      (fracDerivX hα s u).coeff k - (partialY (s - 1) (partialY s u)).coeff k := by
  simp only [opL_coeff, dgbozkSymbol_def, fracDerivX_coeff, partialY_coeff]
  rw [Complex.ofReal_add]
  push_cast
  calc (((|(k.1 : ℝ)| ^ α : ℝ) : ℂ) + (k.2 : ℂ) ^ 2) * u.coeff k
      = ((|(k.1 : ℝ)| ^ α : ℝ) : ℂ) * u.coeff k - (-1 : ℂ) * (k.2 : ℂ) ^ 2 * u.coeff k := by ring
    _ = ((|(k.1 : ℝ)| ^ α : ℝ) : ℂ) * u.coeff k -
          Complex.I ^ 2 * (k.2 : ℂ) ^ 2 * u.coeff k := by rw [Complex.I_sq]
    _ = ((|(k.1 : ℝ)| ^ α : ℝ) : ℂ) * u.coeff k -
          Complex.I * (k.2 : ℂ) * (Complex.I * (k.2 : ℂ) * u.coeff k) := by ring

/-- Dispersive operator bridge `∂_x L = D_x^α ∂_x - ∂_x ∂_y²` for the linear dgBOZK equation on
`H_p^s(𝕋²)`. -/
theorem dxL_dgbozkSymbol_eq_fracDerivX_partialX_sub_partialX_partialY_sq {α : ℝ} (hα : 0 < α)
    (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (dxL (dgbozkSymbol α) (isOrderMultiplier_dgbozkSymbol hα) s u).coeff k =
      (fracDerivX hα (s - 1) (partialX s u)).coeff k -
        (partialX (s - 1 - 1) (partialY (s - 1) (partialY s u))).coeff k := by
  simp only [dxL_coeff, dispersionEigenvalue_dgbozkSymbol, fracDerivX_coeff, partialX_coeff,
    partialY_coeff]
  rw [Complex.ofReal_mul, Complex.ofReal_add]
  push_cast
  calc Complex.I * ((k.1 : ℂ) * (((|(k.1 : ℝ)| ^ α : ℝ) : ℂ) + (k.2 : ℂ) ^ 2)) * u.coeff k
      = ((|(k.1 : ℝ)| ^ α : ℝ) : ℂ) * (Complex.I * (k.1 : ℂ) * u.coeff k) -
          (-1 : ℂ) * Complex.I * (k.1 : ℂ) * (k.2 : ℂ) ^ 2 * u.coeff k := by ring
    _ = ((|(k.1 : ℝ)| ^ α : ℝ) : ℂ) * (Complex.I * (k.1 : ℂ) * u.coeff k) -
          Complex.I ^ 2 * Complex.I * (k.1 : ℂ) * (k.2 : ℂ) ^ 2 * u.coeff k := by rw [Complex.I_sq]
    _ = ((|(k.1 : ℝ)| ^ α : ℝ) : ℂ) * (Complex.I * (k.1 : ℂ) * u.coeff k) -
          Complex.I * (k.1 : ℂ) *
            (Complex.I * (k.2 : ℂ) * (Complex.I * (k.2 : ℂ) * u.coeff k)) := by ring

/-- For `α > 0`, `dgbozkSymbol α` satisfies spectral symmetry and multiplicity hypothesis `(H3)`. -/
theorem hypH3_dgbozkSymbol {α : ℝ} (hα : 0 < α) : HypH3 (dgbozkSymbol α) := by
  rw [hypH3_def]
  refine
    { odd_fst := fun k₁ k₂ ↦ by
        simp only [dispersionEigenvalue_dgbozkSymbol, Int.cast_neg, abs_neg]; ring
      even_snd := fun k₁ k₂ ↦ by
        simp only [dispersionEigenvalue_dgbozkSymbol, Int.cast_neg]; ring
      unique_snd := fun {k₁} k₂ j₂ hk₁ heq ↦ ?_
      unique_fst := fun k₁ {k₂} j₁ hk₂ heq ↦ ?_ }
  · simp only [dispersionEigenvalue_dgbozkSymbol] at heq
    have hk₁' : (k₁ : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk₁
    have hsq_real : (j₂ : ℝ) ^ 2 = (k₂ : ℝ) ^ 2 := by linarith [mul_left_cancel₀ hk₁' heq]
    have hsq_int : j₂ ^ 2 = k₂ ^ 2 := by exact_mod_cast hsq_real
    exact sq_eq_sq_iff_eq_or_eq_neg.1 hsq_int
  · simp only [dispersionEigenvalue_dgbozkSymbol] at heq
    have hk₂_pos : 0 < (k₂ : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.2 hk₂)
    have hj : (j₁ : ℝ) = (k₁ : ℝ) :=
      (strictMono_mul_rpow_abs_add_pos hα.le hk₂_pos).injective heq
    exact_mod_cast hj

/-- At natural-number exponents `α = m`, `dgbozkSymbol m` has exact asymptotic eigenvalue gap
`γ' = 1`. -/
theorem asymptoticEigenvalueGap_dgbozkSymbol_natCast (m : ℕ) :
    asymptoticEigenvalueGap (dispersionEigenvalue (dgbozkSymbol (m : ℝ))) = 1 := by
  have hint := one_le_eigenvalueGap_of_int (lam := dispersionEigenvalue (dgbozkSymbol (m : ℝ)))
    fun k ↦ ⟨k.1 * (|k.1| ^ m + k.2 ^ 2), by
      simp [dispersionEigenvalue_dgbozkSymbol, Real.rpow_natCast]⟩
  refine le_antisymm ?_ hint.2
  rcases Nat.even_or_odd m with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · let e : ℕ := d + d + 1
    let p : ℕ → ℤ × ℤ := fun n ↦ ((4 : ℤ) ^ (n + 1), 0)
    let q : ℕ → ℤ × ℤ := fun n ↦ (1, (2 : ℤ) ^ ((n + 1) * e))
    have hp_val (n : ℕ) : dispersionEigenvalue (dgbozkSymbol ((d + d : ℕ) : ℝ)) (p n) =
        ((2 : ℝ) ^ ((n + 1) * e)) ^ 2 := by
      simp only [p, dispersionEigenvalue_dgbozkSymbol, Int.cast_pow, Int.cast_ofNat, Int.cast_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.rpow_natCast]
      rw [abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ (n + 1)), ← pow_succ',
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1; dsimp [e]; ring
    have hq_val (n : ℕ) : dispersionEigenvalue (dgbozkSymbol ((d + d : ℕ) : ℝ)) (q n) =
        1 + ((2 : ℝ) ^ ((n + 1) * e)) ^ 2 := by
      simp [q, dispersionEigenvalue_dgbozkSymbol]
    have hmono : StrictMono (fun n : ℕ ↦ ((2 : ℝ) ^ ((n + 1) * e)) ^ 2) := fun a b hab ↦ by
      have hexp : (a + 1) * e < (b + 1) * e :=
        Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hab) (by dsimp [e]; omega)
      have hpow2 : (2 : ℝ) ^ ((a + 1) * e) < (2 : ℝ) ^ ((b + 1) * e) :=
        pow_right_strictMono₀ one_lt_two hexp
      exact pow_lt_pow_left₀ hpow2 (by positivity) two_ne_zero
    have hp_inj : Function.Injective
        (fun n : ℕ ↦ dispersionEigenvalue (dgbozkSymbol ((d + d : ℕ) : ℝ)) (p n)) := by
      simpa only [hp_val] using hmono.injective
    have hq_inj : Function.Injective
        (fun n : ℕ ↦ dispersionEigenvalue (dgbozkSymbol ((d + d : ℕ) : ℝ)) (q n)) := by
      refine StrictMono.injective fun a b hab ↦ ?_
      rw [hq_val, hq_val]; linarith [hmono hab]
    simpa using asymptoticEigenvalueGap_le_of_seq (δ := 1) hp_inj hq_inj
      (fun n ↦ by rw [hp_val, hq_val]; linarith)
      (fun n ↦ by rw [hp_val, hq_val]; norm_num)
  · let p : ℕ → ℤ × ℤ := fun n ↦ ((n : ℤ) + 2, 0)
    let q : ℕ → ℤ × ℤ := fun n ↦ (1, ((n : ℤ) + 2) ^ (d + 1))
    have hp_val (n : ℕ) : dispersionEigenvalue (dgbozkSymbol ((2 * d + 1 : ℕ) : ℝ)) (p n) =
        (((n : ℝ) + 2) ^ (d + 1)) ^ 2 := by
      simp only [p, dispersionEigenvalue_dgbozkSymbol, Int.cast_add, Int.cast_natCast,
        Int.cast_ofNat, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, Real.rpow_natCast]
      rw [abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2), ← pow_succ',
        show 2 * d + 1 + 1 = (d + 1) * 2 by omega, pow_mul]
    have hq_val (n : ℕ) : dispersionEigenvalue (dgbozkSymbol ((2 * d + 1 : ℕ) : ℝ)) (q n) =
        1 + (((n : ℝ) + 2) ^ (d + 1)) ^ 2 := by
      simp [q, dispersionEigenvalue_dgbozkSymbol]
    have hmono : StrictMono (fun n : ℕ ↦ (((n : ℝ) + 2) ^ (d + 1)) ^ 2) := fun a b hab ↦ by
      have hab' : (a : ℝ) + 2 < (b : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hab 2
      have hpowd : ((a : ℝ) + 2) ^ (d + 1) < ((b : ℝ) + 2) ^ (d + 1) :=
        pow_lt_pow_left₀ hab' (by positivity) (Nat.succ_ne_zero d)
      exact pow_lt_pow_left₀ hpowd (by positivity) two_ne_zero
    have hp_inj : Function.Injective
        (fun n : ℕ ↦ dispersionEigenvalue (dgbozkSymbol ((2 * d + 1 : ℕ) : ℝ)) (p n)) := by
      simpa only [hp_val] using hmono.injective
    have hq_inj : Function.Injective
        (fun n : ℕ ↦ dispersionEigenvalue (dgbozkSymbol ((2 * d + 1 : ℕ) : ℝ)) (q n)) := by
      refine StrictMono.injective fun a b hab ↦ ?_
      rw [hq_val, hq_val]; linarith [hmono hab]
    simpa using asymptoticEigenvalueGap_le_of_seq (δ := 1) hp_inj hq_inj
      (fun n ↦ by rw [hp_val, hq_val]; linarith)
      (fun n ↦ by rw [hp_val, hq_val]; norm_num)

/-- At positive integer exponents `α = m` (`m ≥ 1`), `dgbozkSymbol m` has integer eigenvalues with
exact uniform gap `γ = 1` and exact asymptotic gap `γ' = 1`, alongside `IsOrderMultiplier` and
`HypH3`. -/
theorem eigenvalueGap_dgbozkSymbol_natCast {m : ℕ} (hm : 1 ≤ m) :
    IsOrderMultiplier (dgbozkSymbol (m : ℝ)) (max 3 ((m : ℝ) + 1)) ∧
      HypH3 (dgbozkSymbol (m : ℝ)) ∧
      eigenvalueGap (dispersionEigenvalue (dgbozkSymbol (m : ℝ))) = 1 ∧
      asymptoticEigenvalueGap (dispersionEigenvalue (dgbozkSymbol (m : ℝ))) = 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hint := one_le_eigenvalueGap_of_int (lam := dispersionEigenvalue (dgbozkSymbol (m : ℝ)))
    fun k ↦ ⟨k.1 * (|k.1| ^ m + k.2 ^ 2), by
      simp [dispersionEigenvalue_dgbozkSymbol, Real.rpow_natCast]⟩
  have hasymp := asymptoticEigenvalueGap_dgbozkSymbol_natCast m
  exact ⟨isOrderMultiplier_dgbozkSymbol hm_pos, hypH3_dgbozkSymbol hm_pos,
    le_antisymm ((eigenvalueGap_le_asymptoticEigenvalueGap _).trans hasymp.le) hint.1, hasymp⟩

end Papers.arxiv_2210_09130
