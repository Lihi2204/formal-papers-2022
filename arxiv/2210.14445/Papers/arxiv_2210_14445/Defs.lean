module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammed Olawale Fatoyinbo, David J. W.
   Simpson, "A synopsis of the non-invertible, two-dimensional, border-collision normal form
   with applications to power converters", arXiv:2210.14445 (v1),
   https://arxiv.org/abs/2210.14445, DOI: https://doi.org/10.1142/S0218127423300197. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import PaperLib.Dynamics.FixedPoint.MonotoneMap.QuadraticJury

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Non-Invertible Two-Dimensional Border-Collision Normal Form

This module provides the foundational definitions and `@[simp]` API for the two-dimensional
border-collision normal form (BCNF), its piecewise-linear matrix representation, Schur stability
of `2 × 2` real matrices, parameter-space bifurcation curves in the non-invertible fourth
quadrant, and the switched boost converter stroboscopic map.

## Main declarations

- `Papers.arxiv_2210_14445.bcnfMap`: the two-dimensional border-collision normal form
  (`\eqref{eq:bcnf}`).
- `Papers.arxiv_2210_14445.leftPieceMatrix`, `Papers.arxiv_2210_14445.rightPieceMatrix`:
  the companion-like `2 × 2` matrices `A_L` and `A_R`.
- `Papers.arxiv_2210_14445.IsSchurMatrix2`: asymptotic stability predicate requiring all
  complex eigenvalues of a `2 × 2` real matrix to lie in the open unit disk.
- `Papers.arxiv_2210_14445.fourthQuadrant`, `gammaTwoCurve`, `gammaThreeCurve`, `gammaPCurve`,
  `zetaThreeCubicPoly`, `zetaThreeDiscriminant`: parameter-space regions and boundary curves.
- `Papers.arxiv_2210_14445.BoostConverter`, `boostStroboscopicMap`, `deaneBoostParams`:
  boost converter parameters, closed/open flows, and stroboscopic return map (`\eqref{eq:gL}`,
  `\eqref{eq:gR}`).

## Source correspondence

- `NoninvertibleBCNF1.tex`: `\eqref{eq:bcnf}`, `\eqref{eq:Q4}`, `\eqref{eq:closedODEs}`,
  `\eqref{eq:powerConverterParameters}`, `\eqref{eq:openODEs}`, `\eqref{eq:stroboscopicMap}`,
  `\eqref{eq:gL}`, `\eqref{eq:gR}`, `\eqref{eq:tauL1}`, `\eqref{eq:tauL2}`, `\eqref{eq:cubic}`.
-/

noncomputable section

public section

namespace Papers.arxiv_2210_14445

open Matrix Polynomial Real PaperLib

/-! ### Border-Collision Normal Form and Piece Matrices -/

/-- The two-dimensional border-collision normal form (`\eqref{eq:bcnf}`) with trace and
determinant parameters `τL, δL, τR, δR : ℝ` and bifurcation parameter `μ : ℝ`. -/
def bcnfMap (τL δL τR δR μ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  if z.1 ≤ 0 then
    (τL * z.1 + z.2 + μ, -δL * z.1)
  else
    (τR * z.1 + z.2 + μ, -δR * z.1)

lemma bcnfMap_def (τL δL τR δR μ : ℝ) :
    bcnfMap τL δL τR δR μ = fun z ↦
      if z.1 ≤ 0 then (τL * z.1 + z.2 + μ, -δL * z.1) else (τR * z.1 + z.2 + μ, -δR * z.1) := by
  delta bcnfMap
  rfl

@[simp]
lemma bcnfMap_of_nonpos (τL δL τR δR μ : ℝ) {x y : ℝ} (hx : x ≤ 0) :
    bcnfMap τL δL τR δR μ (x, y) = (τL * x + y + μ, -δL * x) := by
  simp [bcnfMap_def, hx]

@[simp]
lemma bcnfMap_of_pos (τL δL τR δR μ : ℝ) {x y : ℝ} (hx : 0 < x) :
    bcnfMap τL δL τR δR μ (x, y) = (τR * x + y + μ, -δR * x) := by
  simp [bcnfMap_def, not_le.mpr hx]

lemma bcnfMap_of_nonneg (τL δL τR δR μ : ℝ) {x y : ℝ} (hx : 0 ≤ x) :
    bcnfMap τL δL τR δR μ (x, y) = (τR * x + y + μ, -δR * x) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · exact bcnfMap_of_pos τL δL τR δR μ hpos

/-- Continuity of `bcnfMap` across the switching manifold `x = 0` and on all of `ℝ × ℝ`. -/
theorem continuous_bcnfMap (τL δL τR δR μ : ℝ) : Continuous (bcnfMap τL δL τR δR μ) := by
  rw [bcnfMap_def]
  have hL : Continuous fun z : ℝ × ℝ ↦ (τL * z.1 + z.2 + μ, -δL * z.1) := by fun_prop
  have hR : Continuous fun z : ℝ × ℝ ↦ (τR * z.1 + z.2 + μ, -δR * z.1) := by fun_prop
  refine Continuous.if_le hL hR continuous_fst continuous_const ?_
  intro z hz
  simp [hz]

/-- In the non-invertible folding regime `0 ≤ δL` and `δR ≤ 0`, the border-collision normal
form maps every point of `ℝ × ℝ` into the closed upper half-plane `{z | 0 ≤ z.2}`. -/
theorem bcnfMap_snd_nonneg {τL δL τR δR μ : ℝ} (hδL : 0 ≤ δL) (hδR : δR ≤ 0) (z : ℝ × ℝ) :
    0 ≤ (bcnfMap τL δL τR δR μ z).2 := by
  by_cases hx : z.1 ≤ 0
  · rw [bcnfMap_of_nonpos τL δL τR δR μ hx]
    dsimp only
    nlinarith
  · push Not at hx
    rw [bcnfMap_of_pos τL δL τR δR μ hx]
    dsimp only
    nlinarith

/-- Left Jacobian matrix `A_L = [[τ_L, 1], [-δ_L, 0]]` of the border-collision normal form. -/
def leftPieceMatrix (τL δL : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then τL else 1) else (if j = 0 then -δL else 0)

/-- Right Jacobian matrix `A_R = [[τ_R, 1], [-δ_R, 0]]` of the border-collision normal form. -/
def rightPieceMatrix (τR δR : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then τR else 1) else (if j = 0 then -δR else 0)

@[simp]
lemma leftPieceMatrix_apply (τL δL : ℝ) (i j : Fin 2) :
    leftPieceMatrix τL δL i j =
      if i = 0 then (if j = 0 then τL else 1) else (if j = 0 then -δL else 0) := by
  delta leftPieceMatrix
  rfl

@[simp]
lemma rightPieceMatrix_apply (τR δR : ℝ) (i j : Fin 2) :
    rightPieceMatrix τR δR i j =
      if i = 0 then (if j = 0 then τR else 1) else (if j = 0 then -δR else 0) := by
  delta rightPieceMatrix
  rfl

@[simp]
theorem trace_leftPieceMatrix (τL δL : ℝ) : Matrix.trace (leftPieceMatrix τL δL) = τL := by
  simp [Matrix.trace, Fin.sum_univ_two]

@[simp]
theorem det_leftPieceMatrix (τL δL : ℝ) : Matrix.det (leftPieceMatrix τL δL) = δL := by
  simp [Matrix.det_fin_two]

@[simp]
theorem trace_rightPieceMatrix (τR δR : ℝ) : Matrix.trace (rightPieceMatrix τR δR) = τR := by
  simp [Matrix.trace, Fin.sum_univ_two]

@[simp]
theorem det_rightPieceMatrix (τR δR : ℝ) : Matrix.det (rightPieceMatrix τR δR) = δR := by
  simp [Matrix.det_fin_two]

/-! ### Schur Stability of 2 × 2 Real Matrices -/

/-- A `2 × 2` real matrix `M` is Schur-stable if every complex eigenvalue `λ` of `M` satisfies
`‖λ‖ < 1`. -/
def IsSchurMatrix2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ lam : ℂ, (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot lam → ‖lam‖ < 1

lemma isSchurMatrix2_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsSchurMatrix2 M = ∀ lam : ℂ, (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot lam → ‖lam‖ < 1 := by
  delta IsSchurMatrix2
  rfl

/-- Helper bridge identifying the characteristic polynomial of a `2 × 2` real matrix `M`
with `monicQuadraticPoly (-M.trace) M.det`. -/
private lemma charpoly_fin_two_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.charpoly = Dynamics.monicQuadraticPoly (-M.trace) M.det := by
  let W : ℝ × ℝ → ℝ × ℝ := fun z ↦
    (M 0 0 * z.1 + M 0 1 * z.2, M 1 0 * z.1 + M 1 1 * z.2)
  have hL : HasFDerivAt W
      ((M 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (M 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (0, 0) := by
    fun_prop
  have hjac : Dynamics.planarJacobianMatrix W (0, 0) = M := by
    rw [Dynamics.planarJacobianMatrix_of_hasFDerivAt hL]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hcp := Dynamics.charpoly_planarJacobianMatrix W (0, 0)
  rw [hjac] at hcp
  simpa [Dynamics.planarCharPolyB_def, Dynamics.planarCharPolyC_def, hjac] using hcp

/-- Classical Jury / trace-determinant characterization of Schur stability for `2 × 2` real
matrices: all complex eigenvalues lie strictly inside the unit circle iff `|det M| < 1` and
`|trace M| < 1 + det M`. -/
theorem isSchurMatrix2_iff_trace_det (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsSchurMatrix2 M ↔ |M.det| < 1 ∧ |M.trace| < 1 + M.det := by
  have hcp : (M.map (algebraMap ℝ ℂ)).charpoly =
      Polynomial.map (algebraMap ℝ ℂ) (Dynamics.monicQuadraticPoly (-M.trace) M.det) := by
    rw [Matrix.charpoly_map, charpoly_fin_two_eq]
  obtain ⟨z₁, z₂, hroots⟩ := Dynamics.exists_isQuadraticRootPair (-M.trace) M.det
  have hroot_iff : ∀ lam : ℂ,
      (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot lam ↔ lam = z₁ ∨ lam = z₂ := by
    intro lam
    rw [Polynomial.IsRoot, hcp, ← hroots.quad_eq_zero_iff]
    simp [Dynamics.monicQuadraticPoly_def]
  rw [isSchurMatrix2_def]
  have hall : (∀ lam : ℂ, (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot lam → ‖lam‖ < 1) ↔
      ‖z₁‖ < 1 ∧ ‖z₂‖ < 1 := by
    constructor
    · intro h
      exact ⟨h z₁ ((hroot_iff z₁).mpr (Or.inl rfl)), h z₂ ((hroot_iff z₂).mpr (Or.inr rfl))⟩
    · rintro ⟨h1, h2⟩ lam hlam
      rcases (hroot_iff lam).mp hlam with rfl | rfl <;> assumption
  rw [hall, Dynamics.jury_norm_lt_one_unconditional_iff hroots]
  simp only [Dynamics.monicQuadraticEval_one, Dynamics.monicQuadraticEval_neg_one]
  rw [abs_lt, abs_lt]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by linarith, h3⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨_, h3⟩, ⟨h2a, h2b⟩⟩
    exact ⟨by linarith, by linarith, h3⟩

/-- `1` is an eigenvalue of a `2 × 2` real matrix `M` iff `1 - M.trace + M.det = 0`. -/
theorem hasEigenvalue_one_iff_trace_det (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot 1 ↔ 1 - M.trace + M.det = 0 := by
  have hcp : (M.map (algebraMap ℝ ℂ)).charpoly =
      Polynomial.map (algebraMap ℝ ℂ) (Dynamics.monicQuadraticPoly (-M.trace) M.det) := by
    rw [Matrix.charpoly_map, charpoly_fin_two_eq]
  rw [Polynomial.IsRoot, hcp, Dynamics.monicQuadraticPoly_def, Polynomial.eval_map,
    Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C, one_pow, map_neg]
  have h1 : (1 : ℂ) + -(algebraMap ℝ ℂ M.trace) * 1 + algebraMap ℝ ℂ M.det =
      algebraMap ℝ ℂ (1 - M.trace + M.det) := by
    simp [sub_eq_add_neg]
  rw [h1, ← map_zero (algebraMap ℝ ℂ), (algebraMap ℝ ℂ).injective.eq_iff]

/-- `-1` is an eigenvalue of a `2 × 2` real matrix `M` iff `1 + M.trace + M.det = 0`. -/
theorem hasEigenvalue_neg_one_iff_trace_det (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot (-1) ↔ 1 + M.trace + M.det = 0 := by
  have hcp : (M.map (algebraMap ℝ ℂ)).charpoly =
      Polynomial.map (algebraMap ℝ ℂ) (Dynamics.monicQuadraticPoly (-M.trace) M.det) := by
    rw [Matrix.charpoly_map, charpoly_fin_two_eq]
  rw [Polynomial.IsRoot, hcp, Dynamics.monicQuadraticPoly_def, Polynomial.eval_map,
    Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C, map_neg]
  have h1 : (-1 : ℂ) ^ 2 + -(algebraMap ℝ ℂ M.trace) * (-1 : ℂ) + algebraMap ℝ ℂ M.det =
      algebraMap ℝ ℂ (1 + M.trace + M.det) := by
    simp only [map_add, map_one]
    ring
  rw [h1, ← map_zero (algebraMap ℝ ℂ), (algebraMap ℝ ℂ).injective.eq_iff]

/-! ### Parameter-Space Regions and Curves in the Fourth Quadrant -/

/-- Open fourth quadrant `Q_4 = {(δ_L, δ_R) | δ_L > 0 ∧ δ_R < 0}` (`\eqref{eq:Q4}`). -/
def fourthQuadrant : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.2 < 0}

@[simp]
lemma mem_fourthQuadrant_iff {p : ℝ × ℝ} : p ∈ fourthQuadrant ↔ 0 < p.1 ∧ p.2 < 0 := by
  delta fourthQuadrant
  exact Iff.rfl

/-- Boundary curve `γ_2` (`δ_L = -1 / δ_R`, equivalently `δ_R = -1 / δ_L`) where
`det(A_R A_L) = -1`. -/
def gammaTwoCurve (δL : ℝ) : ℝ :=
  -1 / δL

lemma gammaTwoCurve_def (δL : ℝ) : gammaTwoCurve δL = -1 / δL := by
  delta gammaTwoCurve
  rfl

/-- Boundary curve `γ_3` (`δ_L = 1 / δ_R^2`, equivalently `δ_R = -1 / √δ_L` in `Q_4`) where
`det(A_L A_R^2) = 1`. -/
def gammaThreeCurve (δL : ℝ) : ℝ :=
  -1 / Real.sqrt δL

lemma gammaThreeCurve_def (δL : ℝ) : gammaThreeCurve δL = -1 / Real.sqrt δL := by
  delta gammaThreeCurve
  rfl

/-- Existence boundary curve `γ_p` (`δ_R = -1 / δ_L^(p - 1)`) for stable `L^(p-1) R`-cycles
(`p ≥ 2`). -/
def gammaPCurve (p : ℕ) (δL : ℝ) : ℝ :=
  -1 / δL ^ (p - 1)

lemma gammaPCurve_def (p : ℕ) (δL : ℝ) : gammaPCurve p δL = -1 / δL ^ (p - 1) := by
  delta gammaPCurve
  rfl

/-- Coefficients `(a, b, c, d)` of the cubic `\eqref{eq:cubic}` determining the vertices of the
upper `LRR`-cycle region in Appendix A. -/
def zetaThreeCubicCoeffs (δL δR : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (1, δL * δR + δR + 1, -δL * δR ^ 2 + δL * δR + δR ^ 2 - δR - 1,
    -δL * δR ^ 3 - δL * δR ^ 2 + δL * δR - 2 * δR)

lemma zetaThreeCubicCoeffs_def (δL δR : ℝ) :
    zetaThreeCubicCoeffs δL δR =
      (1, δL * δR + δR + 1, -δL * δR ^ 2 + δL * δR + δR ^ 2 - δR - 1,
        -δL * δR ^ 3 - δL * δR ^ 2 + δL * δR - 2 * δR) := by
  delta zetaThreeCubicCoeffs
  rfl

/-- Cubic polynomial `a τ_R^3 + b τ_R^2 + c τ_R + d` from `\eqref{eq:cubic}`. -/
def zetaThreeCubicPoly (δL δR : ℝ) : Polynomial ℝ :=
  let (a, b, c, d) := zetaThreeCubicCoeffs δL δR
  Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 +
    Polynomial.C c * Polynomial.X + Polynomial.C d

lemma zetaThreeCubicPoly_def (δL δR : ℝ) :
    zetaThreeCubicPoly δL δR =
      let (a, b, c, d) := zetaThreeCubicCoeffs δL δR
      Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 +
        Polynomial.C c * Polynomial.X + Polynomial.C d := by
  delta zetaThreeCubicPoly
  rfl

/-- Cubic discriminant `Δ = 18abcd - 4b^3d + b^2c^2 - 4ac^3 - 27a^2d^2` defining the curve
`ζ_3` (`Δ = 0`) in Appendix A. -/
def zetaThreeDiscriminant (δL δR : ℝ) : ℝ :=
  let (a, b, c, d) := zetaThreeCubicCoeffs δL δR
  18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2

lemma zetaThreeDiscriminant_def (δL δR : ℝ) :
    zetaThreeDiscriminant δL δR =
      let (a, b, c, d) := zetaThreeCubicCoeffs δL δR
      18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2 := by
  delta zetaThreeDiscriminant
  rfl

/-! ### Boost Converter Model and Stroboscopic Map -/

/-- Circuit parameters `(R, L, C, T, V_I)` for the current-mode controlled boost converter
(`\eqref{eq:closedODEs}`, `\eqref{eq:powerConverterParameters}`, `\eqref{eq:openODEs}`) in the
underdamped oscillatory regime `1 / (L C) > (1 / (2 R C))^2`. -/
@[ext]
structure BoostConverter where
  /-- Load resistance `R > 0`. -/
  R : ℝ
  /-- Inductance `L > 0`. -/
  L : ℝ
  /-- Capacitance `C > 0`. -/
  C : ℝ
  /-- Switching clock period `T > 0`. -/
  T : ℝ
  /-- Input supply voltage `V_I > 0`. -/
  VI : ℝ
  hR : 0 < R
  hL : 0 < L
  hC : 0 < C
  hT : 0 < T
  hVI : 0 < VI
  hUnder : 0 < 1 / (L * C) - (1 / (2 * R * C)) ^ 2

/-- Damping rate `k = 1 / (2 R C)` of the open-switch boost converter (`\eqref{eq:gR}`). -/
def boostDamping (P : BoostConverter) : ℝ :=
  1 / (2 * P.R * P.C)

lemma boostDamping_def (P : BoostConverter) :
    boostDamping P = 1 / (2 * P.R * P.C) := by
  delta boostDamping
  rfl

/-- Damped natural frequency `ω = √(1 / (L C) - k^2)` of the open-switch boost converter. -/
def boostFreq (P : BoostConverter) : ℝ :=
  Real.sqrt (1 / (P.L * P.C) - boostDamping P ^ 2)

lemma boostFreq_def (P : BoostConverter) :
    boostFreq P = Real.sqrt (1 / (P.L * P.C) - boostDamping P ^ 2) := by
  delta boostFreq
  rfl

lemma boostFreq_pos (P : BoostConverter) : 0 < boostFreq P := by
  rw [boostFreq_def]
  exact Real.sqrt_pos.mpr P.hUnder

lemma boostFreq_sq (P : BoostConverter) :
    boostFreq P ^ 2 = 1 / (P.L * P.C) - boostDamping P ^ 2 := by
  rw [boostFreq_def]
  exact Real.sq_sqrt (le_of_lt P.hUnder)

/-- Switching time `t_sw = (L / V_I) (I_ref - u)` at which the inductor current reaches `I_ref`. -/
def boostSwitchTime (P : BoostConverter) (Iref u : ℝ) : ℝ :=
  (P.L / P.VI) * (Iref - u)

lemma boostSwitchTime_def (P : BoostConverter) (Iref u : ℝ) :
    boostSwitchTime P Iref u = (P.L / P.VI) * (Iref - u) := by
  delta boostSwitchTime
  rfl

/-- Switching manifold threshold `u_th = I_ref - V_I T / L` (`\eqref{eq:stroboscopicMap}`). -/
def boostThreshold (P : BoostConverter) (Iref : ℝ) : ℝ :=
  Iref - P.VI * P.T / P.L

lemma boostThreshold_def (P : BoostConverter) (Iref : ℝ) :
    boostThreshold P Iref = Iref - P.VI * P.T / P.L := by
  delta boostThreshold
  rfl

/-- Exact time-`t` flow of the closed-switch boost converter ODE (`\eqref{eq:closedODEs}`). -/
def boostClosedFlow (P : BoostConverter) (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + P.VI / P.L * t, Real.exp (-t / (P.R * P.C)) * z.2)

lemma boostClosedFlow_def (P : BoostConverter) (t : ℝ) (z : ℝ × ℝ) :
    boostClosedFlow P t z = (z.1 + P.VI / P.L * t, Real.exp (-t / (P.R * P.C)) * z.2) := by
  delta boostClosedFlow
  rfl

/-- Exact time-`t` flow of the open-switch boost converter ODE (`\eqref{eq:openODEs}`) starting
from `(u_*, v_*)`. -/
def boostOpenFlow (P : BoostConverter) (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let k := boostDamping P
  let ω := boostFreq P
  let a := z.1 - P.VI / P.R
  let b := P.VI - z.2
  (Real.exp (-k * t) * (a * Real.cos (ω * t) +
      (1 / (ω * P.L)) * (b + k * P.L * a) * Real.sin (ω * t)) + P.VI / P.R,
   Real.exp (-k * t) * ((1 / (ω * P.C)) * a * Real.sin (ω * t) +
      b * ((k / ω) * Real.sin (ω * t) - Real.cos (ω * t))) + P.VI)

lemma boostOpenFlow_def (P : BoostConverter) (t : ℝ) (z : ℝ × ℝ) :
    boostOpenFlow P t z =
      let k := boostDamping P
      let ω := boostFreq P
      let a := z.1 - P.VI / P.R
      let b := P.VI - z.2
      (Real.exp (-k * t) * (a * Real.cos (ω * t) +
          (1 / (ω * P.L)) * (b + k * P.L * a) * Real.sin (ω * t)) + P.VI / P.R,
       Real.exp (-k * t) * ((1 / (ω * P.C)) * a * Real.sin (ω * t) +
          b * ((k / ω) * Real.sin (ω * t) - Real.cos (ω * t))) + P.VI) := by
  delta boostOpenFlow
  rfl

/-- Left piece `g_L` (`\eqref{eq:gL}`) of the boost converter stroboscopic map when the switch
remains closed for the entire period `T`. -/
def boostMapLeft (P : BoostConverter) (u v : ℝ) : ℝ × ℝ :=
  (u + P.VI * P.T / P.L, Real.exp (-P.T / (P.R * P.C)) * v)

lemma boostMapLeft_def (P : BoostConverter) (u v : ℝ) :
    boostMapLeft P u v = (u + P.VI * P.T / P.L, Real.exp (-P.T / (P.R * P.C)) * v) := by
  delta boostMapLeft
  rfl

/-- Right piece `g_R` (`\eqref{eq:gR}`) of the boost converter stroboscopic map when the switch
opens at `t_sw = (L / V_I) (I_ref - u)` and remains open for `t = T - t_sw`. -/
def boostMapRight (P : BoostConverter) (Iref u v : ℝ) : ℝ × ℝ :=
  let k := boostDamping P
  let ω := boostFreq P
  let tsw := boostSwitchTime P Iref u
  let t := P.T - tsw
  let a := Iref - P.VI / P.R
  let b := P.VI - Real.exp (-2 * k * tsw) * v
  (Real.exp (-k * t) * (a * Real.cos (ω * t) +
      (1 / (ω * P.L)) * (b + k * P.L * a) * Real.sin (ω * t)) + P.VI / P.R,
   Real.exp (-k * t) * ((1 / (ω * P.C)) * a * Real.sin (ω * t) +
      b * ((k / ω) * Real.sin (ω * t) - Real.cos (ω * t))) + P.VI)

lemma boostMapRight_def (P : BoostConverter) (Iref u v : ℝ) :
    boostMapRight P Iref u v =
      let k := boostDamping P
      let ω := boostFreq P
      let tsw := boostSwitchTime P Iref u
      let t := P.T - tsw
      let a := Iref - P.VI / P.R
      let b := P.VI - Real.exp (-2 * k * tsw) * v
      (Real.exp (-k * t) * (a * Real.cos (ω * t) +
          (1 / (ω * P.L)) * (b + k * P.L * a) * Real.sin (ω * t)) + P.VI / P.R,
       Real.exp (-k * t) * ((1 / (ω * P.C)) * a * Real.sin (ω * t) +
          b * ((k / ω) * Real.sin (ω * t) - Real.cos (ω * t))) + P.VI) := by
  delta boostMapRight
  rfl

/-- Piecewise-smooth stroboscopic map `g` (`\eqref{eq:stroboscopicMap}`) of the boost converter. -/
def boostStroboscopicMap (P : BoostConverter) (Iref : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  if z.1 ≤ boostThreshold P Iref then
    boostMapLeft P z.1 z.2
  else
    boostMapRight P Iref z.1 z.2

lemma boostStroboscopicMap_def (P : BoostConverter) (Iref : ℝ) :
    boostStroboscopicMap P Iref = fun z ↦
      if z.1 ≤ boostThreshold P Iref then boostMapLeft P z.1 z.2
      else boostMapRight P Iref z.1 z.2 := by
  delta boostStroboscopicMap
  rfl

/-- Classical circuit parameter values (`\eqref{eq:powerConverterParameters}`) from Deane (1992):
`R = 20`, `L = 0.001`, `C = 0.000012`, `T = 0.0001`, `V_I = 10`. -/
def deaneBoostParams : BoostConverter where
  R := 20
  L := 1 / 1000
  C := 3 / 250000
  T := 1 / 10000
  VI := 10
  hR := by norm_num
  hL := by norm_num
  hC := by norm_num
  hT := by norm_num
  hVI := by norm_num
  hUnder := by norm_num

end Papers.arxiv_2210_14445
