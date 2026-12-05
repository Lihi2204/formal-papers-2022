module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinícius S. Borges, Marcio Eisencraft, "A
   filtered H\'enon map", arXiv:2211.16964, https://arxiv.org/abs/2211.16964, DOI:
   https://doi.org/10.1016/j.chaos.2022.112865. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16964.MapsAndFilter
public import Papers.arxiv_2211_16964.PlanarStability
public import Papers.arxiv_2211_16964.FixedPoints

/-!
# Jacobian, Eigenvalue Formula, and Fixed-Point Stability

Formalization of the stability analysis in Section 3.1 (`lines 155–180`) of Vinícius S. Borges
and Marcio Eisencraft, *A filtered Hénon map*
(`CSF-Vinicius-Marcio-Final.tex`, `arXiv:2211.16964`):

1. **Jacobian matrix and Fréchet derivative** (`lines 155–161`): `filteredHenonJacobian`, entry
   evaluation lemmas, trace and determinant (`trace_filteredHenonJacobian`,
   `det_filteredHenonJacobian`), sign invariance (`filteredHenonJacobian_neg_neg`), and the
   Fréchet derivative `hasFDerivAt_filteredHenonMap` / `fderiv_filteredHenonMap_eq`.
2. **Closed-form eigenvalue formula at diagonal points** (`\eqref{eq:eigvalues_1}`,
   `lines 162–167`): `eigDisc`, `eigPlus`, `eigMinus`, `maxEigModulus`, agreement with
   `matrixMaxEigModulus` (`maxEigModulus_eq_matrixMaxEigModulus`), complex-conjugate formula
   (`maxEigModulus_disc_neg`), and the degenerate-line modulus `Real.sqrt |β|`
   (`maxEigModulus_sum_eq_zero`).
3. **Universal instability of `P₁` and degenerate stability** (`line 169`):
   `eigDisc_fixedPoint1_pos`, `one_lt_maxEigModulus_fixedPoint1`,
   `not_isDiscreteLyapunovStable_fixedPoint1`, `fixedPoint1_always_unstable_paper`, and the
   `c₀ + c₁ = 0` boundary analysis `erratum_line169_degFixedPoint_stable_paper`.
4. **Exact Schur–Cohn stability region of `P₂`, symmetry, unboundedness, and examples**
   (`line 170`, Figure 1(a)–(c), `lines 173–180`): `inP2StabilityRegion`, central inversion
   invariance (`inP2StabilityRegion_neg_neg`), exact Schur–Cohn inequalities
   (`maxEigModulus_fixedPoint2_lt_one_iff`), nonlinear exponential stability and Lyapunov
   instability (`isDiscreteExpStable_fixedPoint2_of_mem_region`,
   `not_isDiscreteLyapunovStable_fixedPoint2_of_one_lt`), unboundedness along `c₀ + c₁ = 0`
   (`fixedPoint2Coord_lt_degFixedPointCoord`, `exists_inP2StabilityRegion_gt`,
   `exists_inP2StabilityRegion_lt`), Figure 1(b)–(c) witnesses at `(1 / 2, 1 / 2)` and `(1, 0)`,
   and the line 170 axial-symmetry counterexample `erratum_line170_not_symm_neg_snd`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2211_16964`:

* `filteredHenonJacobian`, `filteredHenonJacobian_def`, `filteredHenonJacobian_zero_zero`,
  `filteredHenonJacobian_zero_one`, `filteredHenonJacobian_one_zero`,
  `filteredHenonJacobian_one_one`, `trace_filteredHenonJacobian`, `det_filteredHenonJacobian`,
  `filteredHenonJacobian_neg_neg`, `hasFDerivAt_filteredHenonMap`, `fderiv_filteredHenonMap_eq`.
* `eigDisc`, `eigDisc_def`, `eigPlus`, `eigPlus_def`, `eigMinus`, `eigMinus_def`, `maxEigModulus`,
  `maxEigModulus_def`, `maxEigModulus_nonneg`, `eigPlus_eq_quadRootPlus`,
  `eigMinus_eq_quadRootMinus`, `maxEigModulus_eq_quadSpectralRadius`,
  `maxEigModulus_eq_matrixMaxEigModulus`, `maxEigModulus_neg_neg`, `maxEigModulus_disc_neg`,
  `maxEigModulus_sum_eq_zero`.
* `eigDisc_fixedPoint1_pos`, `one_lt_maxEigModulus_fixedPoint1`,
  `not_isDiscreteLyapunovStable_fixedPoint1`, `fixedPoint1_always_unstable_paper`,
  `erratum_line169_degFixedPoint_stable_paper`.
* `inP2StabilityRegion`, `inP2StabilityRegion_def`, `inP2StabilityRegion_iff`,
  `inP2StabilityRegion_neg_neg`, `maxEigModulus_fixedPoint2_lt_one_iff`,
  `isDiscreteExpStable_fixedPoint2_of_mem_region`,
  `not_isDiscreteLyapunovStable_fixedPoint2_of_one_lt`, `erratum_line170_not_symm_neg_snd`,
  `fixedPoint2Coord_lt_degFixedPointCoord`, `exists_inP2StabilityRegion_gt`,
  `exists_inP2StabilityRegion_lt`, `inP2StabilityRegion_half_half`,
  `isDiscreteExpStable_fixedPoint2_half_half`, `one_lt_maxEigModulus_fixedPoint2_one_zero`,
  `not_isDiscreteLyapunovStable_fixedPoint2_one_zero`.

## Source correspondence

* `CSF-Vinicius-Marcio-Final.tex`, Section 3.1 (`lines 155–180`):
  - Jacobian matrix (`lines 155–161`): `filteredHenonJacobian`, `hasFDerivAt_filteredHenonMap`,
    `fderiv_filteredHenonMap_eq`.
  - Eigenvalue formula `\eqref{eq:eigvalues_1}` (`lines 162–167`): `eigDisc`, `eigPlus`,
    `eigMinus`, `maxEigModulus`, `maxEigModulus_eq_matrixMaxEigModulus`.
  - Instability of `P₁` (`line 169`): `one_lt_maxEigModulus_fixedPoint1`,
    `not_isDiscreteLyapunovStable_fixedPoint1`, `fixedPoint1_always_unstable_paper`,
    `erratum_line169_degFixedPoint_stable_paper`.
  - Stability region of `P₂` and Figure 1(a)–(c) (`line 170`, `lines 173–180`):
    `inP2StabilityRegion`, `inP2StabilityRegion_neg_neg`, `maxEigModulus_fixedPoint2_lt_one_iff`,
    `isDiscreteExpStable_fixedPoint2_of_mem_region`,
    `not_isDiscreteLyapunovStable_fixedPoint2_of_one_lt`, `exists_inP2StabilityRegion_gt`,
    `exists_inP2StabilityRegion_lt`, `inP2StabilityRegion_half_half`,
    `isDiscreteExpStable_fixedPoint2_half_half`, `one_lt_maxEigModulus_fixedPoint2_one_zero`,
    `not_isDiscreteLyapunovStable_fixedPoint2_one_zero`, `erratum_line170_not_symm_neg_snd`.

## Formalization Notes

* Section 3.1 (`line 169`, `arXiv:2211.16964`): the statement that `λ > 1` for `P₁` and all
  values of `c₀` and `c₁` holds whenever `c₀ + c₁ ≠ 0` (`fixedPoint1_always_unstable_paper`). When
  `c₀ + c₁ = 0` (including both `(0, 0)` and nonzero pairs such as `(1, -1)`), `P₁` and `P₂` do
  not exist, and the unique fixed point `planeDiag 2 = (2, 2)` has
  `maxEigModulus paperBeta c₀ c₁ 2 = Real.sqrt (3 / 10) < 1` and is locally exponentially stable
  (`erratum_line169_degFixedPoint_stable_paper`).
* Section 3.1 (`line 170`, `arXiv:2211.16964`): the text describes the stability region of `P₂`
  as having odd symmetry with respect to the axis `c₁ = 0`. The actual invariance is central
  inversion `(c₀, c₁) ↦ (-c₀, -c₁)` (`inP2StabilityRegion_neg_neg`); reflection across `c₁ = 0`
  fails at `(c₀, c₁) = (3 / 5, 2 / 5)` (`erratum_line170_not_symm_neg_snd`).
-/

@[expose] public section

namespace Papers.arxiv_2211_16964

open Filter
open scoped Topology

/-! ### 1. Jacobian Matrix and Fréchet Derivative -/

section Jacobian

/-- Jacobian matrix of `filteredHenonMap α β c₀ c₁` evaluated at `x : EuclideanSpace ℝ (Fin 2)`. -/
def filteredHenonJacobian (β c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => -2 * c₀ * (c₀ * x 0 + c₁ * x 1)
    | 0, 1 => -2 * c₁ * (c₀ * x 0 + c₁ * x 1) + β
    | 1, 0 => 1
    | 1, 1 => 0

/-- Definitional unfolding of `filteredHenonJacobian`. -/
lemma filteredHenonJacobian_def (β c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    filteredHenonJacobian β c₀ c₁ x =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => -2 * c₀ * (c₀ * x 0 + c₁ * x 1)
        | 0, 1 => -2 * c₁ * (c₀ * x 0 + c₁ * x 1) + β
        | 1, 0 => 1
        | 1, 1 => 0 := rfl

@[simp, grind =] lemma filteredHenonJacobian_zero_zero (β c₀ c₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    filteredHenonJacobian β c₀ c₁ x 0 0 = -2 * c₀ * (c₀ * x 0 + c₁ * x 1) := rfl

@[simp, grind =] lemma filteredHenonJacobian_zero_one (β c₀ c₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    filteredHenonJacobian β c₀ c₁ x 0 1 = -2 * c₁ * (c₀ * x 0 + c₁ * x 1) + β := rfl

@[simp, grind =] lemma filteredHenonJacobian_one_zero (β c₀ c₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    filteredHenonJacobian β c₀ c₁ x 1 0 = 1 := rfl

@[simp, grind =] lemma filteredHenonJacobian_one_one (β c₀ c₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    filteredHenonJacobian β c₀ c₁ x 1 1 = 0 := rfl

/-- Trace of `filteredHenonJacobian β c₀ c₁ x`. -/
lemma trace_filteredHenonJacobian (β c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (filteredHenonJacobian β c₀ c₁ x).trace = -2 * c₀ * (c₀ * x 0 + c₁ * x 1) := by
  rw [Matrix.trace_fin_two]
  simp

/-- Determinant of `filteredHenonJacobian β c₀ c₁ x`. -/
lemma det_filteredHenonJacobian (β c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (filteredHenonJacobian β c₀ c₁ x).det = 2 * c₁ * (c₀ * x 0 + c₁ * x 1) - β := by
  rw [Matrix.det_fin_two, filteredHenonJacobian_zero_zero, filteredHenonJacobian_one_one,
    filteredHenonJacobian_zero_one, filteredHenonJacobian_one_zero]
  ring

/-- Negating both filter coefficients leaves `filteredHenonJacobian` unchanged. -/
@[simp] theorem filteredHenonJacobian_neg_neg (β c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    filteredHenonJacobian β (-c₀) (-c₁) x = filteredHenonJacobian β c₀ c₁ x := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, filteredHenonJacobian_zero_zero]
    ring
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, filteredHenonJacobian_zero_one]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, filteredHenonJacobian_one_zero]
  · simp only [Fin.mk_one, Fin.isValue, filteredHenonJacobian_one_one]

private lemma trace_filteredHenonJacobian_planeDiag (β c₀ c₁ p : ℝ) :
    (filteredHenonJacobian β c₀ c₁ (planeDiag p)).trace = -2 * (p * c₀ * (c₀ + c₁)) := by
  rw [trace_filteredHenonJacobian, planeDiag_zero, planeDiag_one]
  ring

private lemma det_filteredHenonJacobian_planeDiag (β c₀ c₁ p : ℝ) :
    (filteredHenonJacobian β c₀ c₁ (planeDiag p)).det = 2 * p * c₁ * (c₀ + c₁) - β := by
  rw [det_filteredHenonJacobian, planeDiag_zero, planeDiag_one]
  ring

/-- The reduced 2D filtered Hénon map has Fréchet derivative at `x` represented by
`filteredHenonJacobian β c₀ c₁ x`. -/
theorem hasFDerivAt_filteredHenonMap (α β c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (filteredHenonMap α β c₀ c₁)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (filteredHenonJacobian β c₀ c₁ x)) x := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (filteredHenonJacobian β c₀ c₁ x)
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  let K : ℝ := (|c₀| + |c₁|) ^ 2 + 1
  have hK : 0 < K := by positivity
  let δ : ℝ := c / K
  have hδ : 0 < δ := div_pos hc hK
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hy_lt : ‖y - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hT0 : (T (y - x)) 0 =
      -2 * c₀ * (c₀ * x 0 + c₁ * x 1) * (y 0 - x 0) +
        (-2 * c₁ * (c₀ * x 0 + c₁ * x 1) + β) * (y 1 - x 1) := by
    simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hT1 : (T (y - x)) 1 = y 0 - x 0 := by
    simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hr0 : (filteredHenonMap α β c₀ c₁ y - filteredHenonMap α β c₀ c₁ x - T (y - x)) 0 =
      -((c₀ * (y 0 - x 0) + c₁ * (y 1 - x 1)) ^ 2) := by
    simp only [PiLp.sub_apply, filteredHenonMap_zero, hT0]
    ring
  have hr1 : (filteredHenonMap α β c₀ c₁ y - filteredHenonMap α β c₀ c₁ x - T (y - x)) 1 = 0 := by
    simp only [PiLp.sub_apply, filteredHenonMap_one, hT1]
    ring
  have hnorm_sq :
      ‖filteredHenonMap α β c₀ c₁ y - filteredHenonMap α β c₀ c₁ x - T (y - x)‖ ^ 2 =
        ((c₀ * (y 0 - x 0) + c₁ * (y 1 - x 1)) ^ 2) ^ 2 := by
    rw [norm_sq_planeVec, hr0, hr1]
    ring
  have hlin : |c₀ * (y 0 - x 0) + c₁ * (y 1 - x 1)| ≤ (|c₀| + |c₁|) * ‖y - x‖ := by
    have h0 : |y 0 - x 0| ≤ ‖y - x‖ := by
      simpa [PiLp.sub_apply] using abs_apply_le_norm (y - x) 0
    have h1 : |y 1 - x 1| ≤ ‖y - x‖ := by
      simpa [PiLp.sub_apply] using abs_apply_le_norm (y - x) 1
    calc
      |c₀ * (y 0 - x 0) + c₁ * (y 1 - x 1)|
        ≤ |c₀ * (y 0 - x 0)| + |c₁ * (y 1 - x 1)| := abs_add_le _ _
      _ = |c₀| * |y 0 - x 0| + |c₁| * |y 1 - x 1| := by rw [abs_mul, abs_mul]
      _ ≤ |c₀| * ‖y - x‖ + |c₁| * ‖y - x‖ := by gcongr
      _ = (|c₀| + |c₁|) * ‖y - x‖ := by ring
  have hquad : (c₀ * (y 0 - x 0) + c₁ * (y 1 - x 1)) ^ 2 ≤ K * ‖y - x‖ ^ 2 := by
    calc
      (c₀ * (y 0 - x 0) + c₁ * (y 1 - x 1)) ^ 2
        = |c₀ * (y 0 - x 0) + c₁ * (y 1 - x 1)| ^ 2 := (sq_abs _).symm
      _ ≤ ((|c₀| + |c₁|) * ‖y - x‖) ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hlin
      _ = (|c₀| + |c₁|) ^ 2 * ‖y - x‖ ^ 2 := mul_pow _ _ _
      _ ≤ K * ‖y - x‖ ^ 2 := by
        gcongr
        dsimp [K]
        linarith
  have hnorm_le :
      ‖filteredHenonMap α β c₀ c₁ y - filteredHenonMap α β c₀ c₁ x - T (y - x)‖ ≤
        K * ‖y - x‖ ^ 2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hnorm_sq]
    exact pow_le_pow_left₀ (sq_nonneg _) hquad 2
  change ‖filteredHenonMap α β c₀ c₁ y - filteredHenonMap α β c₀ c₁ x - T (y - x)‖ ≤
    c * ‖y - x‖
  calc
    ‖filteredHenonMap α β c₀ c₁ y - filteredHenonMap α β c₀ c₁ x - T (y - x)‖
      ≤ K * ‖y - x‖ ^ 2 := hnorm_le
    _ = (K * ‖y - x‖) * ‖y - x‖ := by ring
    _ ≤ (K * δ) * ‖y - x‖ := by gcongr
    _ = c * ‖y - x‖ := by dsimp [δ]; field_simp [hK.ne']

/-- The Fréchet derivative `fderiv ℝ (filteredHenonMap α β c₀ c₁) x` equals the continuous linear
map induced by `filteredHenonJacobian β c₀ c₁ x`. -/
theorem fderiv_filteredHenonMap_eq (α β c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (filteredHenonMap α β c₀ c₁) x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (filteredHenonJacobian β c₀ c₁ x) :=
  (hasFDerivAt_filteredHenonMap α β c₀ c₁ x).fderiv

end Jacobian

/-! ### 2. Eigenvalue Formula at Diagonal Points -/

section Eigenvalues

/-- Discriminant `(p * c₀ * (c₀ + c₁)) ^ 2 - 2 * p * c₁ * (c₀ + c₁) + β` inside the eigenvalue
formula `\eqref{eq:eigvalues_1}` at a diagonal point `(p, p)`. -/
def eigDisc (β c₀ c₁ p : ℝ) : ℝ :=
  (p * c₀ * (c₀ + c₁)) ^ 2 - 2 * p * c₁ * (c₀ + c₁) + β

/-- Definitional unfolding of `eigDisc`. -/
lemma eigDisc_def (β c₀ c₁ p : ℝ) :
    eigDisc β c₀ c₁ p = (p * c₀ * (c₀ + c₁)) ^ 2 - 2 * p * c₁ * (c₀ + c₁) + β := rfl

/-- The `+`-branch eigenvalue in `\eqref{eq:eigvalues_1}` at `(p, p)`. -/
noncomputable def eigPlus (β c₀ c₁ p : ℝ) : ℂ :=
  -((p * c₀ * (c₀ + c₁) : ℝ) : ℂ) + Complex.sqrt ((eigDisc β c₀ c₁ p : ℝ) : ℂ)

/-- Definitional unfolding of `eigPlus`. -/
lemma eigPlus_def (β c₀ c₁ p : ℝ) :
    eigPlus β c₀ c₁ p =
      -((p * c₀ * (c₀ + c₁) : ℝ) : ℂ) + Complex.sqrt ((eigDisc β c₀ c₁ p : ℝ) : ℂ) := rfl

/-- The `-`-branch eigenvalue in `\eqref{eq:eigvalues_1}` at `(p, p)`. -/
noncomputable def eigMinus (β c₀ c₁ p : ℝ) : ℂ :=
  -((p * c₀ * (c₀ + c₁) : ℝ) : ℂ) - Complex.sqrt ((eigDisc β c₀ c₁ p : ℝ) : ℂ)

/-- Definitional unfolding of `eigMinus`. -/
lemma eigMinus_def (β c₀ c₁ p : ℝ) :
    eigMinus β c₀ c₁ p =
      -((p * c₀ * (c₀ + c₁) : ℝ) : ℂ) - Complex.sqrt ((eigDisc β c₀ c₁ p : ℝ) : ℂ) := rfl

/-- Maximum eigenvalue modulus `λ` in `\eqref{eq:eigvalues_1}` at `(p, p)`. -/
noncomputable def maxEigModulus (β c₀ c₁ p : ℝ) : ℝ :=
  max ‖eigPlus β c₀ c₁ p‖ ‖eigMinus β c₀ c₁ p‖

/-- Definitional unfolding of `maxEigModulus`. -/
lemma maxEigModulus_def (β c₀ c₁ p : ℝ) :
    maxEigModulus β c₀ c₁ p = max ‖eigPlus β c₀ c₁ p‖ ‖eigMinus β c₀ c₁ p‖ := rfl

/-- `maxEigModulus` is nonnegative. -/
theorem maxEigModulus_nonneg (β c₀ c₁ p : ℝ) : 0 ≤ maxEigModulus β c₀ c₁ p :=
  le_max_of_le_left (norm_nonneg _)

private lemma complex_sqrt_ofReal_nonneg {d : ℝ} (hd : 0 ≤ d) :
    Complex.sqrt (d : ℂ) = (Real.sqrt d : ℂ) := by
  open ComplexOrder in
  rw [Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hd), Complex.ofReal_re]

private lemma complex_sqrt_four_mul_ofReal (d : ℝ) :
    Complex.sqrt ((4 * d : ℝ) : ℂ) = 2 * Complex.sqrt (d : ℂ) := by
  open ComplexOrder in
  by_cases hd : 0 ≤ d
  · have h4 : Real.sqrt (4 * d) = 2 * Real.sqrt d := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [complex_sqrt_ofReal_nonneg (mul_nonneg (by norm_num) hd),
      complex_sqrt_ofReal_nonneg hd, h4]
    push_cast
    ring
  · have hd_neg : d < 0 := not_le.mp hd
    have h4 : Real.sqrt (4 * (-d)) = 2 * Real.sqrt (-d) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hd1 : (d : ℂ) = -((-d : ℝ) : ℂ) := by push_cast; ring
    have hd4 : ((4 * d : ℝ) : ℂ) = -((4 * (-d) : ℝ) : ℂ) := by push_cast; ring
    rw [hd4, Complex.sqrt_neg_of_nonneg (Complex.zero_le_real.mpr (by linarith)),
      complex_sqrt_ofReal_nonneg (by linarith), h4]
    rw [hd1, Complex.sqrt_neg_of_nonneg (Complex.zero_le_real.mpr (by linarith)),
      complex_sqrt_ofReal_nonneg (by linarith)]
    push_cast
    ring

private lemma jac_quad_disc_eq (β c₀ c₁ p : ℝ) :
    (-(filteredHenonJacobian β c₀ c₁ (planeDiag p)).trace) ^ 2 -
        4 * (filteredHenonJacobian β c₀ c₁ (planeDiag p)).det =
      4 * eigDisc β c₀ c₁ p := by
  rw [trace_filteredHenonJacobian_planeDiag, det_filteredHenonJacobian_planeDiag, eigDisc_def]
  ring

/-- `eigPlus β c₀ c₁ p` agrees with the `+`-branch quadratic root of the Jacobian characteristic
polynomial at `planeDiag p`. -/
theorem eigPlus_eq_quadRootPlus (β c₀ c₁ p : ℝ) :
    eigPlus β c₀ c₁ p =
      quadRootPlus (-(filteredHenonJacobian β c₀ c₁ (planeDiag p)).trace)
        (filteredHenonJacobian β c₀ c₁ (planeDiag p)).det := by
  rw [eigPlus_def, quadRootPlus_def]
  have hdisc :
      ((-(filteredHenonJacobian β c₀ c₁ (planeDiag p)).trace : ℝ) : ℂ) ^ 2 -
          4 * ((filteredHenonJacobian β c₀ c₁ (planeDiag p)).det : ℂ) =
        ((4 * eigDisc β c₀ c₁ p : ℝ) : ℂ) := by
    have hreal := jac_quad_disc_eq β c₀ c₁ p
    exact_mod_cast hreal
  rw [hdisc, complex_sqrt_four_mul_ofReal, trace_filteredHenonJacobian_planeDiag]
  push_cast
  ring

/-- `eigMinus β c₀ c₁ p` agrees with the `-`-branch quadratic root of the Jacobian characteristic
polynomial at `planeDiag p`. -/
theorem eigMinus_eq_quadRootMinus (β c₀ c₁ p : ℝ) :
    eigMinus β c₀ c₁ p =
      quadRootMinus (-(filteredHenonJacobian β c₀ c₁ (planeDiag p)).trace)
        (filteredHenonJacobian β c₀ c₁ (planeDiag p)).det := by
  rw [eigMinus_def, quadRootMinus_def]
  have hdisc :
      ((-(filteredHenonJacobian β c₀ c₁ (planeDiag p)).trace : ℝ) : ℂ) ^ 2 -
          4 * ((filteredHenonJacobian β c₀ c₁ (planeDiag p)).det : ℂ) =
        ((4 * eigDisc β c₀ c₁ p : ℝ) : ℂ) := by
    have hreal := jac_quad_disc_eq β c₀ c₁ p
    exact_mod_cast hreal
  rw [hdisc, complex_sqrt_four_mul_ofReal, trace_filteredHenonJacobian_planeDiag]
  push_cast
  ring

/-- `maxEigModulus β c₀ c₁ p` equals `quadSpectralRadius` of the Jacobian characteristic quadratic
at `planeDiag p`. -/
theorem maxEigModulus_eq_quadSpectralRadius (β c₀ c₁ p : ℝ) :
    maxEigModulus β c₀ c₁ p =
      quadSpectralRadius (-(filteredHenonJacobian β c₀ c₁ (planeDiag p)).trace)
        (filteredHenonJacobian β c₀ c₁ (planeDiag p)).det := by
  rw [maxEigModulus_def, quadSpectralRadius_def, eigPlus_eq_quadRootPlus, eigMinus_eq_quadRootMinus]

/-- `maxEigModulus β c₀ c₁ p` equals `matrixMaxEigModulus` of the Jacobian matrix at
`planeDiag p`. -/
theorem maxEigModulus_eq_matrixMaxEigModulus (β c₀ c₁ p : ℝ) :
    maxEigModulus β c₀ c₁ p =
      matrixMaxEigModulus (filteredHenonJacobian β c₀ c₁ (planeDiag p)) := by
  rw [matrixMaxEigModulus_def, maxEigModulus_eq_quadSpectralRadius]

@[simp] lemma eigDisc_neg_neg (β c₀ c₁ p : ℝ) :
    eigDisc β (-c₀) (-c₁) p = eigDisc β c₀ c₁ p := by
  simp only [eigDisc_def]
  ring

@[simp] lemma eigPlus_neg_neg (β c₀ c₁ p : ℝ) :
    eigPlus β (-c₀) (-c₁) p = eigPlus β c₀ c₁ p := by
  simp only [eigPlus_def, eigDisc_neg_neg]
  have h : -p * -c₀ * (-c₀ + -c₁) = -(p * c₀ * (c₀ + c₁)) := by ring
  rw [show ((p * -c₀ * (-c₀ + -c₁) : ℝ) : ℂ) = ((p * c₀ * (c₀ + c₁) : ℝ) : ℂ) by
    exact_mod_cast (by ring : p * -c₀ * (-c₀ + -c₁) = p * c₀ * (c₀ + c₁))]

@[simp] lemma eigMinus_neg_neg (β c₀ c₁ p : ℝ) :
    eigMinus β (-c₀) (-c₁) p = eigMinus β c₀ c₁ p := by
  simp only [eigMinus_def, eigDisc_neg_neg]
  rw [show ((p * -c₀ * (-c₀ + -c₁) : ℝ) : ℂ) = ((p * c₀ * (c₀ + c₁) : ℝ) : ℂ) by
    exact_mod_cast (by ring : p * -c₀ * (-c₀ + -c₁) = p * c₀ * (c₀ + c₁))]

/-- Negating both filter coefficients preserves `maxEigModulus`. -/
@[simp] theorem maxEigModulus_neg_neg (β c₀ c₁ p : ℝ) :
    maxEigModulus β (-c₀) (-c₁) p = maxEigModulus β c₀ c₁ p := by
  simp [maxEigModulus_def]

/-- When the eigenvalue discriminant `eigDisc β c₀ c₁ p` is strictly negative, the two eigenvalues
form a complex-conjugate pair with common modulus `Real.sqrt (2 * p * c₁ * (c₀ + c₁) - β)`. -/
theorem maxEigModulus_disc_neg {β c₀ c₁ p : ℝ} (h : eigDisc β c₀ c₁ p < 0) :
    maxEigModulus β c₀ c₁ p = Real.sqrt (2 * p * c₁ * (c₀ + c₁) - β) := by
  rw [maxEigModulus_eq_quadSpectralRadius, quadSpectralRadius_disc_neg,
    det_filteredHenonJacobian_planeDiag]
  rw [jac_quad_disc_eq]
  linarith

/-- Along the degenerate line `c₀ + c₁ = 0`, `maxEigModulus β c₀ c₁ p = Real.sqrt |β|`. -/
theorem maxEigModulus_sum_eq_zero {β c₀ c₁ p : ℝ} (hc : c₀ + c₁ = 0) :
    maxEigModulus β c₀ c₁ p = Real.sqrt |β| := by
  have hdisc : eigDisc β c₀ c₁ p = β := by simp [eigDisc_def, hc]
  have hp : eigPlus β c₀ c₁ p = Complex.sqrt (β : ℂ) := by
    simp [eigPlus_def, hc, hdisc]
  have hm : eigMinus β c₀ c₁ p = -Complex.sqrt (β : ℂ) := by
    simp [eigMinus_def, hc, hdisc]
  have hsq : ‖Complex.sqrt (β : ℂ)‖ ^ 2 = |β| := by
    calc
      ‖Complex.sqrt (β : ℂ)‖ ^ 2 = ‖Complex.sqrt (β : ℂ) ^ 2‖ := (norm_pow _ 2).symm
      _ = ‖(β : ℂ)‖ := by
        rw [show Complex.sqrt (β : ℂ) ^ 2 = (β : ℂ) by
          rw [Complex.sqrt]
          exact Complex.cpow_ofNat_inv_pow _ 2]
      _ = |β| := Complex.norm_real β
  have hnorm : ‖Complex.sqrt (β : ℂ)‖ = Real.sqrt |β| :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (hsq.trans (Real.sq_sqrt (abs_nonneg _)).symm)
  rw [maxEigModulus_def, hp, hm, norm_neg, max_self, hnorm]

end Eigenvalues

/-! ### 3. Universal Instability of `P₁` and Degenerate Stability -/

section FixedPoint1Instability

private lemma one_add_neg_trace_add_det_fixedPoint1 {α β c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0) :
    1 + -(filteredHenonJacobian β c₀ c₁ (planeDiag (fixedPoint1Coord α β c₀ c₁))).trace +
        (filteredHenonJacobian β c₀ c₁ (planeDiag (fixedPoint1Coord α β c₀ c₁))).det =
      -Real.sqrt (fixedPointDisc α β c₀ c₁) := by
  rw [trace_filteredHenonJacobian_planeDiag, det_filteredHenonJacobian_planeDiag]
  linear_combination two_mul_sq_mul_fixedPoint1Coord_add hc

/-- Whenever `c₀ + c₁ ≠ 0` and `0 < fixedPointDisc α β c₀ c₁`, the eigenvalue discriminant at `P₁`
is strictly positive. -/
theorem eigDisc_fixedPoint1_pos {α β c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0)
    (hd : 0 < fixedPointDisc α β c₀ c₁) :
    0 < eigDisc β c₀ c₁ (fixedPoint1Coord α β c₀ c₁) := by
  have heval : 1 + -(filteredHenonJacobian β c₀ c₁
      (planeDiag (fixedPoint1Coord α β c₀ c₁))).trace +
      (filteredHenonJacobian β c₀ c₁ (planeDiag (fixedPoint1Coord α β c₀ c₁))).det < 0 := by
    rw [one_add_neg_trace_add_det_fixedPoint1 hc]
    exact neg_lt_zero.mpr (Real.sqrt_pos.mpr hd)
  have hq := disc_pos_of_eval_one_neg heval
  rw [jac_quad_disc_eq] at hq
  linarith

/-- Whenever `c₀ + c₁ ≠ 0` and `0 < fixedPointDisc α β c₀ c₁`, the largest eigenvalue modulus at
`P₁` strictly exceeds `1`. -/
theorem one_lt_maxEigModulus_fixedPoint1 {α β c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0)
    (hd : 0 < fixedPointDisc α β c₀ c₁) :
    1 < maxEigModulus β c₀ c₁ (fixedPoint1Coord α β c₀ c₁) := by
  rw [maxEigModulus_eq_quadSpectralRadius]
  refine one_lt_quadSpectralRadius_of_eval_one_neg ?_
  rw [one_add_neg_trace_add_det_fixedPoint1 hc]
  exact neg_lt_zero.mpr (Real.sqrt_pos.mpr hd)

/-- Whenever `c₀ + c₁ ≠ 0` and `0 < fixedPointDisc α β c₀ c₁`, `P₁` is not discrete Lyapunov
stable for `filteredHenonMap α β c₀ c₁`. -/
theorem not_isDiscreteLyapunovStable_fixedPoint1 {α β c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0)
    (hd : 0 < fixedPointDisc α β c₀ c₁) :
    ¬ IsDiscreteLyapunovStable (filteredHenonMap α β c₀ c₁) (fixedPoint1 α β c₀ c₁) := by
  refine not_isDiscreteLyapunovStable_of_one_lt_matrixMaxEigModulus
    (fixedPoint1_mem_fixedPoints hc hd.le) (hasFDerivAt_filteredHenonMap α β c₀ c₁ _) ?_
  rw [fixedPoint1_def, ← maxEigModulus_eq_matrixMaxEigModulus]
  exact one_lt_maxEigModulus_fixedPoint1 hc hd

/-- At `(paperAlpha, paperBeta)`, `P₁` has eigenvalue modulus strictly greater than `1` and fails
discrete Lyapunov stability for every `(c₀, c₁)` with `c₀ + c₁ ≠ 0`. -/
theorem fixedPoint1_always_unstable_paper {c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0) :
    1 < maxEigModulus paperBeta c₀ c₁ (fixedPoint1Coord paperAlpha paperBeta c₀ c₁) ∧
      ¬ IsDiscreteLyapunovStable (filteredHenonMap paperAlpha paperBeta c₀ c₁)
        (fixedPoint1 paperAlpha paperBeta c₀ c₁) := by
  have hd := fixedPointDisc_paper_pos c₀ c₁
  exact ⟨one_lt_maxEigModulus_fixedPoint1 hc hd, not_isDiscreteLyapunovStable_fixedPoint1 hc hd⟩

private lemma degFixedPoint_stable_of_sum_eq_zero_paper {c₀ c₁ : ℝ} (hc : c₀ + c₁ = 0) :
    Function.fixedPoints (filteredHenonMap paperAlpha paperBeta c₀ c₁) = {planeDiag 2} ∧
      maxEigModulus paperBeta c₀ c₁ 2 = Real.sqrt (3 / 10) ∧
      maxEigModulus paperBeta c₀ c₁ 2 < 1 ∧
      IsDiscreteExpStable (filteredHenonMap paperAlpha paperBeta c₀ c₁) (planeDiag 2) := by
  have hfp : Function.fixedPoints (filteredHenonMap paperAlpha paperBeta c₀ c₁) = {planeDiag 2} :=
    (fixedPoints_filteredHenonMap_paper_iff c₀ c₁).2.2.mpr hc
  have hmod : maxEigModulus paperBeta c₀ c₁ 2 = Real.sqrt (3 / 10) := by
    rw [maxEigModulus_sum_eq_zero hc, paperBeta_def]
    norm_num
  have hlt : maxEigModulus paperBeta c₀ c₁ 2 < 1 := by
    rw [hmod, Real.sqrt_lt' one_pos]
    norm_num
  have hfix : filteredHenonMap paperAlpha paperBeta c₀ c₁ (planeDiag 2) = planeDiag 2 := by
    have hmem :
        planeDiag 2 ∈ Function.fixedPoints (filteredHenonMap paperAlpha paperBeta c₀ c₁) := by
      rw [hfp]
      exact Set.mem_singleton _
    exact Function.mem_fixedPoints_iff.mp hmem
  have hstab : IsDiscreteExpStable (filteredHenonMap paperAlpha paperBeta c₀ c₁) (planeDiag 2) := by
    refine isDiscreteExpStable_of_matrixMaxEigModulus_lt_one hfix
      (hasFDerivAt_filteredHenonMap paperAlpha paperBeta c₀ c₁ _) ?_
    rwa [← maxEigModulus_eq_matrixMaxEigModulus]
  exact ⟨hfp, hmod, hlt, hstab⟩

/-- Counterexample and sharp boundary analysis for Section 3.1, line 169 (`arXiv:2211.16964`):
whenever `c₀ + c₁ = 0` (witnessed at `(0, 0)` and `(1, -1)`), the unique fixed point `planeDiag 2`
has `maxEigModulus paperBeta c₀ c₁ 2 = Real.sqrt (3 / 10) < 1` and is locally exponentially
stable. -/
theorem erratum_line169_degFixedPoint_stable_paper :
    (∀ {c₀ c₁ : ℝ}, c₀ + c₁ = 0 →
      Function.fixedPoints (filteredHenonMap paperAlpha paperBeta c₀ c₁) = {planeDiag 2} ∧
        maxEigModulus paperBeta c₀ c₁ 2 = Real.sqrt (3 / 10) ∧
        maxEigModulus paperBeta c₀ c₁ 2 < 1 ∧
        IsDiscreteExpStable (filteredHenonMap paperAlpha paperBeta c₀ c₁) (planeDiag 2)) ∧
      (Function.fixedPoints (filteredHenonMap paperAlpha paperBeta 0 0) = {planeDiag 2} ∧
        maxEigModulus paperBeta 0 0 2 = Real.sqrt (3 / 10) ∧
        maxEigModulus paperBeta 0 0 2 < 1 ∧
        IsDiscreteExpStable (filteredHenonMap paperAlpha paperBeta 0 0) (planeDiag 2)) ∧
      (((1 : ℝ), (-1 : ℝ)) ≠ (0, 0) ∧
        Function.fixedPoints (filteredHenonMap paperAlpha paperBeta 1 (-1)) = {planeDiag 2} ∧
        maxEigModulus paperBeta 1 (-1) 2 = Real.sqrt (3 / 10) ∧
        maxEigModulus paperBeta 1 (-1) 2 < 1 ∧
        IsDiscreteExpStable (filteredHenonMap paperAlpha paperBeta 1 (-1)) (planeDiag 2)) :=
  ⟨fun hc ↦ degFixedPoint_stable_of_sum_eq_zero_paper hc,
    degFixedPoint_stable_of_sum_eq_zero_paper (by norm_num),
    by norm_num, degFixedPoint_stable_of_sum_eq_zero_paper (by norm_num)⟩

end FixedPoint1Instability

/-! ### 4. Stability Region of `P₂`, Symmetry, Unboundedness, and Examples -/

section FixedPoint2Stability

/-- Stability region of `P₂` in the `(c₀, c₁)` plane: `c₀ + c₁ ≠ 0`, `0 < fixedPointDisc α β c₀ c₁`,
and `maxEigModulus β c₀ c₁ (fixedPoint2Coord α β c₀ c₁) < 1`. -/
def inP2StabilityRegion (α β c₀ c₁ : ℝ) : Prop :=
  c₀ + c₁ ≠ 0 ∧ 0 < fixedPointDisc α β c₀ c₁ ∧
    maxEigModulus β c₀ c₁ (fixedPoint2Coord α β c₀ c₁) < 1

/-- Definitional unfolding of `inP2StabilityRegion`. -/
lemma inP2StabilityRegion_def (α β c₀ c₁ : ℝ) :
    inP2StabilityRegion α β c₀ c₁ =
      (c₀ + c₁ ≠ 0 ∧ 0 < fixedPointDisc α β c₀ c₁ ∧
        maxEigModulus β c₀ c₁ (fixedPoint2Coord α β c₀ c₁) < 1) := rfl

@[simp, grind =] lemma inP2StabilityRegion_iff (α β c₀ c₁ : ℝ) :
    inP2StabilityRegion α β c₀ c₁ ↔
      c₀ + c₁ ≠ 0 ∧ 0 < fixedPointDisc α β c₀ c₁ ∧
        maxEigModulus β c₀ c₁ (fixedPoint2Coord α β c₀ c₁) < 1 := Iff.rfl

/-- Central inversion symmetry `(c₀, c₁) ↦ (-c₀, -c₁)` preserves `inP2StabilityRegion`. -/
theorem inP2StabilityRegion_neg_neg (α β c₀ c₁ : ℝ) :
    inP2StabilityRegion α β (-c₀) (-c₁) ↔ inP2StabilityRegion α β c₀ c₁ := by
  have hsum : -c₀ + -c₁ ≠ 0 ↔ c₀ + c₁ ≠ 0 := by
    rw [show -c₀ + -c₁ = -(c₀ + c₁) by ring, neg_ne_zero]
  simp only [inP2StabilityRegion_iff, hsum, fixedPointDisc_neg_neg, fixedPoint2Coord_neg_neg,
    maxEigModulus_neg_neg]

/-- **Schur–Cohn characterization at `P₂`**: whenever `c₀ + c₁ ≠ 0` and
`0 < fixedPointDisc α β c₀ c₁`, the spectral radius at `P₂` is strictly less than `1` if and
only if `2 * fixedPoint2Coord α β c₀ c₁ * (c₀ ^ 2 - c₁ ^ 2) < 1 - β` and
`2 * fixedPoint2Coord α β c₀ c₁ * c₁ * (c₀ + c₁) < 1 + β`. -/
theorem maxEigModulus_fixedPoint2_lt_one_iff {α β c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0)
    (hd : 0 < fixedPointDisc α β c₀ c₁) :
    maxEigModulus β c₀ c₁ (fixedPoint2Coord α β c₀ c₁) < 1 ↔
      2 * fixedPoint2Coord α β c₀ c₁ * (c₀ ^ 2 - c₁ ^ 2) < 1 - β ∧
        2 * fixedPoint2Coord α β c₀ c₁ * c₁ * (c₀ + c₁) < 1 + β := by
  rw [maxEigModulus_eq_quadSpectralRadius, quadSpectralRadius_lt_one_iff]
  have h1 : 1 + -(filteredHenonJacobian β c₀ c₁ (planeDiag (fixedPoint2Coord α β c₀ c₁))).trace +
      (filteredHenonJacobian β c₀ c₁ (planeDiag (fixedPoint2Coord α β c₀ c₁))).det =
      Real.sqrt (fixedPointDisc α β c₀ c₁) := by
    rw [trace_filteredHenonJacobian_planeDiag, det_filteredHenonJacobian_planeDiag]
    linear_combination two_mul_sq_mul_fixedPoint2Coord_add hc
  have h1_pos : 0 < 1 + -(filteredHenonJacobian β c₀ c₁
      (planeDiag (fixedPoint2Coord α β c₀ c₁))).trace +
      (filteredHenonJacobian β c₀ c₁ (planeDiag (fixedPoint2Coord α β c₀ c₁))).det := by
    rw [h1]
    exact Real.sqrt_pos.mpr hd
  have h2 : 1 - -(filteredHenonJacobian β c₀ c₁ (planeDiag (fixedPoint2Coord α β c₀ c₁))).trace +
      (filteredHenonJacobian β c₀ c₁ (planeDiag (fixedPoint2Coord α β c₀ c₁))).det =
      (1 - β) - 2 * fixedPoint2Coord α β c₀ c₁ * (c₀ ^ 2 - c₁ ^ 2) := by
    rw [trace_filteredHenonJacobian_planeDiag, det_filteredHenonJacobian_planeDiag]
    ring
  have h3 : (filteredHenonJacobian β c₀ c₁ (planeDiag (fixedPoint2Coord α β c₀ c₁))).det =
      2 * fixedPoint2Coord α β c₀ c₁ * c₁ * (c₀ + c₁) - β :=
    det_filteredHenonJacobian_planeDiag β c₀ c₁ _
  rw [h2, h3]
  rw [h3] at h1_pos
  constructor
  · rintro ⟨_, hm, hb⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hm, hb⟩
    exact ⟨h1_pos, by linarith, by linarith⟩

/-- Every parameter pair in `inP2StabilityRegion α β c₀ c₁` makes `P₂` locally exponentially stable
for `filteredHenonMap α β c₀ c₁`. -/
theorem isDiscreteExpStable_fixedPoint2_of_mem_region {α β c₀ c₁ : ℝ}
    (h : inP2StabilityRegion α β c₀ c₁) :
    IsDiscreteExpStable (filteredHenonMap α β c₀ c₁) (fixedPoint2 α β c₀ c₁) := by
  obtain ⟨hc, hd, hmax⟩ := (inP2StabilityRegion_iff α β c₀ c₁).mp h
  refine isDiscreteExpStable_of_matrixMaxEigModulus_lt_one
    (fixedPoint2_mem_fixedPoints hc hd.le) (hasFDerivAt_filteredHenonMap α β c₀ c₁ _) ?_
  rwa [fixedPoint2_def, ← maxEigModulus_eq_matrixMaxEigModulus]

/-- Whenever `c₀ + c₁ ≠ 0`, `0 ≤ fixedPointDisc α β c₀ c₁`, and the spectral radius at `P₂`
strictly exceeds `1`, `P₂` is not discrete Lyapunov stable. -/
theorem not_isDiscreteLyapunovStable_fixedPoint2_of_one_lt {α β c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0)
    (hd : 0 ≤ fixedPointDisc α β c₀ c₁)
    (hmax : 1 < maxEigModulus β c₀ c₁ (fixedPoint2Coord α β c₀ c₁)) :
    ¬ IsDiscreteLyapunovStable (filteredHenonMap α β c₀ c₁) (fixedPoint2 α β c₀ c₁) := by
  refine not_isDiscreteLyapunovStable_of_one_lt_matrixMaxEigModulus
    (fixedPoint2_mem_fixedPoints hc hd) (hasFDerivAt_filteredHenonMap α β c₀ c₁ _) ?_
  rwa [fixedPoint2_def, ← maxEigModulus_eq_matrixMaxEigModulus]

private lemma one_lt_maxEigModulus_fixedPoint2_of_flip_eval_neg {α β c₀ c₁ : ℝ}
    (h : 1 - β < 2 * fixedPoint2Coord α β c₀ c₁ * (c₀ ^ 2 - c₁ ^ 2)) :
    1 < maxEigModulus β c₀ c₁ (fixedPoint2Coord α β c₀ c₁) := by
  rw [maxEigModulus_eq_quadSpectralRadius, ← quadSpectralRadius_neg_first, neg_neg]
  refine one_lt_quadSpectralRadius_of_eval_one_neg ?_
  rw [trace_filteredHenonJacobian_planeDiag, det_filteredHenonJacobian_planeDiag]
  linarith

/-- Counterexample to Section 3.1, line 170 (`arXiv:2211.16964`): at `(paperAlpha, paperBeta)`,
`(3 / 5, 2 / 5)` lies inside `inP2StabilityRegion`, whereas `(3 / 5, -2 / 5)` has
`1 < maxEigModulus` and lies outside `inP2StabilityRegion`, refuting symmetry across `c₁ = 0`. -/
theorem erratum_line170_not_symm_neg_snd :
    inP2StabilityRegion paperAlpha paperBeta (3 / 5) (2 / 5) ∧
      1 < maxEigModulus paperBeta (3 / 5) (-2 / 5)
        (fixedPoint2Coord paperAlpha paperBeta (3 / 5) (-2 / 5)) ∧
      ¬ inP2StabilityRegion paperAlpha paperBeta (3 / 5) (-2 / 5) := by
  have hc1 : (3 / 5 : ℝ) + (2 / 5 : ℝ) ≠ 0 := by norm_num
  have hd1 := fixedPointDisc_paper_pos (3 / 5 : ℝ) (2 / 5 : ℝ)
  have hp1_pos : 0 < fixedPoint2Coord paperAlpha paperBeta (3 / 5) (2 / 5) :=
    fixedPoint2Coord_paper_pos hc1
  have hp1_lt : fixedPoint2Coord paperAlpha paperBeta (3 / 5) (2 / 5) < 9 / 10 := by
    rw [fixedPoint2Coord_def, fixedPointDisc_def, paperAlpha_def, paperBeta_def]
    have hsqrt : Real.sqrt ((1 - 3 / 10) ^ 2 + 4 * (7 / 5) * (3 / 5 + 2 / 5) ^ 2) < 5 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hin : inP2StabilityRegion paperAlpha paperBeta (3 / 5) (2 / 5) := by
    rw [inP2StabilityRegion_iff]
    refine ⟨hc1, hd1, (maxEigModulus_fixedPoint2_lt_one_iff hc1 hd1).2 ⟨?_, ?_⟩⟩
    · rw [paperBeta_def] at hp1_lt ⊢
      nlinarith
    · rw [paperBeta_def] at hp1_lt ⊢
      nlinarith
  have hp2_gt : 7 / 4 < fixedPoint2Coord paperAlpha paperBeta (3 / 5) (-2 / 5) := by
    rw [fixedPoint2Coord_def, fixedPointDisc_def, paperAlpha_def, paperBeta_def]
    have hsqrt : 21 / 25 <
        Real.sqrt ((1 - 3 / 10) ^ 2 + 4 * (7 / 5) * (3 / 5 + -2 / 5) ^ 2) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      norm_num
    rw [lt_div_iff₀ (by norm_num)]
    have hnum : (7 / 4 : ℝ) * (2 * (3 / 5 + -2 / 5) ^ 2) = 7 / 50 := by norm_num
    linarith
  have hgt : 1 < maxEigModulus paperBeta (3 / 5) (-2 / 5)
      (fixedPoint2Coord paperAlpha paperBeta (3 / 5) (-2 / 5)) := by
    refine one_lt_maxEigModulus_fixedPoint2_of_flip_eval_neg ?_
    rw [paperBeta_def] at hp2_gt ⊢
    nlinarith
  have hnot : ¬ inP2StabilityRegion paperAlpha paperBeta (3 / 5) (-2 / 5) := by
    rw [inP2StabilityRegion_iff]
    rintro ⟨_, _, hlt⟩
    linarith
  exact ⟨hin, hgt, hnot⟩

/-- Whenever `0 < α`, `β < 1`, and `c₀ + c₁ ≠ 0`, the positive fixed-point coordinate `p₂`
satisfies `0 < p₂ < α / (1 - β)`. -/
theorem fixedPoint2Coord_lt_degFixedPointCoord {α β c₀ c₁ : ℝ} (hα : 0 < α) (hβ : β < 1)
    (hc : c₀ + c₁ ≠ 0) :
    0 < fixedPoint2Coord α β c₀ c₁ ∧ fixedPoint2Coord α β c₀ c₁ < α / (1 - β) := by
  have hd : 0 < fixedPointDisc α β c₀ c₁ := fixedPointDisc_pos_of_pos hα hc
  have hp_pos : 0 < fixedPoint2Coord α β c₀ c₁ := fixedPoint2Coord_pos_of_pos hα hc
  have hquad := sq_mul_fixedPoint2Coord_eq (α := α) (β := β) (c₀ := c₀) (c₁ := c₁) hc hd.le
  have hsq_pos : 0 < (c₀ + c₁) ^ 2 * fixedPoint2Coord α β c₀ c₁ ^ 2 :=
    mul_pos (sq_pos_of_ne_zero hc) (sq_pos_of_pos hp_pos)
  have hmul : (1 - β) * fixedPoint2Coord α β c₀ c₁ < α := by linarith
  exact ⟨hp_pos, (lt_div_iff₀' (sub_pos.mpr hβ)).mpr hmul⟩

/-- Unboundedness of `inP2StabilityRegion paperAlpha paperBeta` in the fourth quadrant near
`c₀ + c₁ = 0`: for every `R : ℝ`, there exist `(c₀, c₁)` with `R < c₀`, `0 < c₀ + c₁`, and
`inP2StabilityRegion paperAlpha paperBeta c₀ c₁`. -/
theorem exists_inP2StabilityRegion_gt (R : ℝ) :
    ∃ c₀ c₁ : ℝ, R < c₀ ∧ 0 < c₀ + c₁ ∧ inP2StabilityRegion paperAlpha paperBeta c₀ c₁ := by
  let c₀ : ℝ := max R 0 + 1
  let c₁ : ℝ := -c₀ + 1 / (20 * c₀)
  have hRc₀ : R < c₀ := by dsimp [c₀]; linarith [le_max_left R 0]
  have hc₀_ge : 1 ≤ c₀ := by dsimp [c₀]; linarith [le_max_right R 0]
  have hc₀_pos : 0 < c₀ := by linarith
  have hsum_eq : c₀ + c₁ = 1 / (20 * c₀) := by dsimp [c₁]; ring
  have hsum_pos : 0 < c₀ + c₁ := by rw [hsum_eq]; positivity
  have hsum_ne : c₀ + c₁ ≠ 0 := hsum_pos.ne'
  have hd : 0 < fixedPointDisc paperAlpha paperBeta c₀ c₁ := fixedPointDisc_paper_pos c₀ c₁
  have hα : 0 < paperAlpha := by rw [paperAlpha_def]; norm_num
  have hβ : paperBeta < 1 := by rw [paperBeta_def]; norm_num
  obtain ⟨hp_pos, hp_lt⟩ := fixedPoint2Coord_lt_degFixedPointCoord hα hβ hsum_ne
  have hp_lt2 : fixedPoint2Coord paperAlpha paperBeta c₀ c₁ < 2 := by
    simpa [paperAlpha_def, paperBeta_def, show (7 / 5 : ℝ) / (1 - 3 / 10) = 2 by norm_num] using
      hp_lt
  have hdiff_sq : c₀ ^ 2 - c₁ ^ 2 = 1 / 10 - 1 / (400 * c₀ ^ 2) := by
    dsimp [c₁]
    field_simp [hc₀_pos.ne']
    ring
  have hdiff_pos : 0 < c₀ ^ 2 - c₁ ^ 2 := by
    rw [hdiff_sq]
    have h400 : 10 < 400 * c₀ ^ 2 := by nlinarith
    linarith [show 1 / (400 * c₀ ^ 2) < 1 / 10 by
      exact one_div_lt_one_div_of_lt (by norm_num) h400]
  have hdiff_lt : c₀ ^ 2 - c₁ ^ 2 < 1 / 10 := by
    rw [hdiff_sq]
    have hterm : 0 < 1 / (400 * c₀ ^ 2) := by positivity
    linarith
  have hc₁_neg : c₁ < 0 := by
    dsimp [c₁]
    have hfrac : 1 / (20 * c₀) < c₀ := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have hcond1 : 2 * fixedPoint2Coord paperAlpha paperBeta c₀ c₁ * (c₀ ^ 2 - c₁ ^ 2) <
      1 - paperBeta := by
    have h1 : 2 * fixedPoint2Coord paperAlpha paperBeta c₀ c₁ * (c₀ ^ 2 - c₁ ^ 2) <
        2 * 2 * (1 / 10) := by
      nlinarith
    rw [paperBeta_def] at h1 ⊢
    linarith
  have hcond2 : 2 * fixedPoint2Coord paperAlpha paperBeta c₀ c₁ * c₁ * (c₀ + c₁) <
      1 + paperBeta := by
    have hneg : 2 * fixedPoint2Coord paperAlpha paperBeta c₀ c₁ * c₁ * (c₀ + c₁) < 0 := by
      nlinarith [mul_pos hp_pos hsum_pos]
    rw [paperBeta_def] at hneg ⊢
    linarith
  refine ⟨c₀, c₁, hRc₀, hsum_pos, ?_⟩
  rw [inP2StabilityRegion_iff]
  exact ⟨hsum_ne, hd, (maxEigModulus_fixedPoint2_lt_one_iff hsum_ne hd).2 ⟨hcond1, hcond2⟩⟩

/-- Unboundedness of `inP2StabilityRegion paperAlpha paperBeta` in the second quadrant near
`c₀ + c₁ = 0`: for every `R : ℝ`, there exist `(c₀, c₁)` with `c₀ < -R`, `c₀ + c₁ < 0`, and
`inP2StabilityRegion paperAlpha paperBeta c₀ c₁`. -/
theorem exists_inP2StabilityRegion_lt (R : ℝ) :
    ∃ c₀ c₁ : ℝ, c₀ < -R ∧ c₀ + c₁ < 0 ∧ inP2StabilityRegion paperAlpha paperBeta c₀ c₁ := by
  obtain ⟨c₀, c₁, hc₀, hsum, hin⟩ := exists_inP2StabilityRegion_gt R
  exact ⟨-c₀, -c₁, by linarith, by linarith, (inP2StabilityRegion_neg_neg _ _ _ _).2 hin⟩

/-- Figure 1(b) parameter witness: `(c₀, c₁) = (1 / 2, 1 / 2)` lies inside
`inP2StabilityRegion paperAlpha paperBeta`. -/
theorem inP2StabilityRegion_half_half :
    inP2StabilityRegion paperAlpha paperBeta (1 / 2) (1 / 2) := by
  have hc : (1 / 2 : ℝ) + (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hd := fixedPointDisc_paper_pos (1 / 2 : ℝ) (1 / 2 : ℝ)
  have hp_pos : 0 < fixedPoint2Coord paperAlpha paperBeta (1 / 2) (1 / 2) :=
    fixedPoint2Coord_paper_pos hc
  have hp_lt : fixedPoint2Coord paperAlpha paperBeta (1 / 2) (1 / 2) < 9 / 10 := by
    rw [fixedPoint2Coord_def, fixedPointDisc_def, paperAlpha_def, paperBeta_def]
    have hsqrt : Real.sqrt ((1 - 3 / 10) ^ 2 + 4 * (7 / 5) * (1 / 2 + 1 / 2) ^ 2) < 5 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  rw [inP2StabilityRegion_iff]
  refine ⟨hc, hd, (maxEigModulus_fixedPoint2_lt_one_iff hc hd).2 ⟨?_, ?_⟩⟩
  · rw [paperBeta_def]
    norm_num
  · rw [paperBeta_def] at hp_lt ⊢
    nlinarith

/-- Figure 1(b) dynamical witness: `P₂` is locally exponentially stable for
`filteredHenonMap paperAlpha paperBeta (1 / 2) (1 / 2)`. -/
theorem isDiscreteExpStable_fixedPoint2_half_half :
    IsDiscreteExpStable (filteredHenonMap paperAlpha paperBeta (1 / 2) (1 / 2))
      (fixedPoint2 paperAlpha paperBeta (1 / 2) (1 / 2)) :=
  isDiscreteExpStable_fixedPoint2_of_mem_region inP2StabilityRegion_half_half

/-- Figure 1(c) spectral witness (classical Hénon map `(c₀, c₁) = (1, 0)`): the spectral radius at
`P₂` strictly exceeds `1`. -/
theorem one_lt_maxEigModulus_fixedPoint2_one_zero :
    1 < maxEigModulus paperBeta 1 0 (fixedPoint2Coord paperAlpha paperBeta 1 0) := by
  refine one_lt_maxEigModulus_fixedPoint2_of_flip_eval_neg ?_
  have hp_gt : 17 / 20 < fixedPoint2Coord paperAlpha paperBeta 1 0 := by
    rw [fixedPoint2Coord_def, fixedPointDisc_def, paperAlpha_def, paperBeta_def]
    have hsqrt : 12 / 5 < Real.sqrt ((1 - 3 / 10) ^ 2 + 4 * (7 / 5) * (1 + 0) ^ 2) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      norm_num
    linarith
  rw [paperBeta_def] at hp_gt ⊢
  nlinarith

/-- Figure 1(c) dynamical witness (classical Hénon map `(c₀, c₁) = (1, 0)`): `P₂` is not
discrete Lyapunov stable for `filteredHenonMap paperAlpha paperBeta 1 0`. -/
theorem not_isDiscreteLyapunovStable_fixedPoint2_one_zero :
    ¬ IsDiscreteLyapunovStable (filteredHenonMap paperAlpha paperBeta 1 0)
      (fixedPoint2 paperAlpha paperBeta 1 0) :=
  not_isDiscreteLyapunovStable_fixedPoint2_of_one_lt (by norm_num)
    (fixedPointDisc_paper_pos 1 0).le one_lt_maxEigModulus_fixedPoint2_one_zero

end FixedPoint2Stability

end Papers.arxiv_2211_16964
