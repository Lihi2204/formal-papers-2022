module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gustaaf B. Jacobs, Hareshram Natarajan,
Pavel Popov, and David A. Kopriva, "Analysis of an Explicit, High-Order Semi-Lagrangian Nodal
Method", arXiv:2212.11407 (v1), https://arxiv.org/abs/2212.11407. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11407.Defs

/-!
# Explicit High-Order Semi-Lagrangian Nodal Method: First-Order ($P = 1$) Stencils and Stability

Formalizes under standard Lean axioms the $P = 1$ explicit semi-Lagrangian nodal method, its
four-point least-squares system and errata, symmetric $\alpha$-grid upwind and weighted
Lax–Friedrichs stencils, and sharp Von Neumann stability at $\alpha = 1 / 4$ from Sections 3.2
and 3.3.3 of Jacobs, Natarajan, Popov, and Kopriva (`arXiv:2212.11407v1`).

## Main declarations
- `slFirstSlope`, `slFirstIntercept`, `slFirstMonomial`, `slFirstProjectedPoly`
- `slFirstFitError`, `slFirstE1`–`slFirstE4`, `slFirstFitError_le_forall_iff`, `slFirstOptC1`,
  `slFirstOptC2`, `slFirstPrintedC1_erratum_half`, `slFirstPrintedSymmetricE3_erratum_quarter`
- `slFirstStarPos`, `slFirstStarNeg`, `slFirstCenterUpdate`, `slFirstUpwindStencil`,
  `slFirstLFStencil`, `slFirstUpwindSampledStep`, `slFirstLFSampledStep`
- `slFirstAmplification`, `slFirst_fourierMode_action`, `slFirstUpwind_vonNeumann_allModes_iff`,
  `slFirstUpwind_vonNeumann_cellNyquist_iff`, `slFirstStdLF_vonNeumann_allModes_iff`,
  `slFirstStdLF_vonNeumann_cellNyquist_iff`

## Source correspondence
- `main.tex` (lines 378–470): Eqs. (28)–(42).
- `upwind_generalspacing_2order.tex` (1–37), `lf_generalspacing_2order.tex` (1–59), and
  `lf_generalspacing_Norder.tex` (line 727): Eq. (43), and $P = 1$
  ($\alpha = 1 / 4$) Von Neumann stability.

## Formalization Notes
- In `arXiv:2212.11407v1`, Eq. (39) (`main.tex` lines 444–445) prints $8 E_3 - E_3 E_4$
  (`slFirstPrintedC1`) for $8 E_3 - E_4^2$ (`slFirstOptC1`); Eq. (42) (`main.tex` lines 464–469)
  prints $\Delta x^2(1/2 + 2\alpha)$ (`slFirstPrintedSymmetricE3`) for
  $\Delta x^2(1 + 4\alpha^2)$ (`slFirstE3_symmetric`).
- In `lf_generalspacing_Norder.tex` line 727, the $P = 1$ ($\alpha = 1/4$) Von Neumann CFL limits
  $1 + \sqrt{2}$ (upwind) and $\sqrt{2}$ (standard Lax–Friedrichs) hold sharply on the cell-Nyquist
  phase band $\phi = k\,\Delta x / 4 \in [-\pi/4, \pi/4]$
  (`slFirstUpwind_vonNeumann_cellNyquist_iff`, `slFirstStdLF_vonNeumann_cellNyquist_iff`),
  whereas across all phases $\phi \in \mathbb{R}$ the sharp bounds are $\mathrm{cfl} \in [0, 2]$
  and $|\mathrm{cfl}| \le 4 / 3$ (`slFirstUpwind_vonNeumann_allModes_iff`,
  `slFirstStdLF_vonNeumann_allModes_iff`), with sub-cell Nyquist instability at $\phi = \pi / 2$
  (`norm_slFirstUpwindAmplification_one_add_sqrt_two_pi_div_two`,
  `norm_slFirstStdLFAmplification_sqrt_two_pi_div_two`).
-/

public section
open scoped Matrix Polynomial
noncomputable section
namespace Papers.arxiv_2212_11407
open NumericalAnalysis

section FirstOrderMonomialAndProjection
/-- Slope $C_2^n = (Q_1^n - Q_0^n) / (\xi_1 - \xi_0)$ of the two-node $P = 1$ element line. -/
def slFirstSlope (xi0 xi1 q0 q1 : ℝ) : ℝ := (q1 - q0) / (xi1 - xi0)
lemma slFirstSlope_def (a b q0 q1 : ℝ) : slFirstSlope a b q0 q1 = (q1 - q0) / (b - a) := by rfl
@[simp, grind =] lemma slFirstSlope_apply (a b q0 q1 : ℝ) :
    slFirstSlope a b q0 q1 = (q1 - q0) / (b - a) := by rfl
/-- Intercept $C_1^n = (Q_0^n\,\xi_1 - Q_1^n\,\xi_0) / (\xi_1 - \xi_0)$ of the $P = 1$ line. -/
def slFirstIntercept (xi0 xi1 q0 q1 : ℝ) : ℝ := (q0 * xi1 - q1 * xi0) / (xi1 - xi0)
lemma slFirstIntercept_def (a b c d : ℝ) :
    slFirstIntercept a b c d = (c * b - d * a) / (b - a) := by rfl
@[simp, grind =] lemma slFirstIntercept_apply (a b c d : ℝ) :
    slFirstIntercept a b c d = (c * b - d * a) / (b - a) := by rfl
/-- First-order element monomial $Q^n(x) = C_1^n + C_2^n\,x$ through two element nodes. -/
def slFirstMonomial (a b q0 q1 x : ℝ) : ℝ := slFirstIntercept a b q0 q1 + slFirstSlope a b q0 q1 * x
lemma slFirstMonomial_def (a b q0 q1 x : ℝ) :
    slFirstMonomial a b q0 q1 x = slFirstIntercept a b q0 q1 + slFirstSlope a b q0 q1 * x := by rfl
@[simp, grind =] lemma slFirstMonomial_apply (a b q0 q1 x : ℝ) :
    slFirstMonomial a b q0 q1 x = slFirstIntercept a b q0 q1 + slFirstSlope a b q0 q1 * x := by rfl
/-- For distinct nodes `xi0 ≠ xi1`, `slFirstMonomial` interpolates `q0` at `xi0`. -/
theorem slFirstMonomial_eval_left {x0 x1 : ℝ} (h : x0 ≠ x1) (q0 q1 : ℝ) :
    slFirstMonomial x0 x1 q0 q1 x0 = q0 := by
  simp [slFirstMonomial_apply]; field_simp [sub_ne_zero.mpr h.symm]; ring
/-- For distinct nodes `xi0 ≠ xi1`, `slFirstMonomial` interpolates `q1` at `xi1`. -/
theorem slFirstMonomial_eval_right {x0 x1 : ℝ} (h : x0 ≠ x1) (q0 q1 : ℝ) :
    slFirstMonomial x0 x1 q0 q1 x1 = q1 := by
  simp [slFirstMonomial_apply]; field_simp [sub_ne_zero.mpr h.symm]; ring
private lemma injective_vec2 {x0 x1 : ℝ} (h : x0 ≠ x1) : Function.Injective ![x0, x1] := by
  intro i j hij; fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd hij h | exact absurd hij h.symm
private lemma sum_fin_one_add_one {M : Type*} [AddCommMonoid M] (g : Fin (1 + 1) → M) :
    (∑ m : Fin (1 + 1), g m) = g 0 + g 1 := by rw [Fin.sum_univ_succ, Fin.sum_univ_one]; rfl
private lemma forall_fin_one_add_one (P : Fin (1 + 1) → Prop) :
    (∀ i : Fin (1 + 1), P i) ↔ P 0 ∧ P 1 :=
  ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩
private lemma slMonomialEval_pair (c d x : ℝ) : slMonomialEval (P := 1) ![c, d] x = c + d * x := by
  rw [slMonomialEval_def, sum_fin_one_add_one]; simp
/-- Exact equivalence between `slLagrangeInterp ![xi0, xi1]` and `slFirstMonomial` (`xi0 ≠ xi1`). -/
theorem slLagrangeInterp_two_eval {x0 x1 : ℝ} (h : x0 ≠ x1) (q0 q1 x : ℝ) :
    (slLagrangeInterp ![x0, x1] ![q0, q1]).eval x = slFirstMonomial x0 x1 q0 q1 x := by
  let p := slPolyOfCoeffs ![slFirstIntercept x0 x1 q0 q1, slFirstSlope x0 x1 q0 q1]
  have hp : ∀ y : ℝ, p.eval y = slFirstMonomial x0 x1 q0 q1 y := fun y ↦ by
    rw [eval_slPolyOfCoeffs, slMonomialEval_pair, slFirstMonomial_apply]
  have hdeg : p.degree < ↑(Finset.univ : Finset (Fin 2)).card :=
    degree_slPolyOfCoeffs_lt ![slFirstIntercept x0 x1 q0 q1, slFirstSlope x0 x1 q0 q1]
  have hp_eq : slLagrangeInterp ![x0, x1] ![q0, q1] = p := by
    rw [slLagrangeInterp_def, Lagrange.eq_interpolate (injective_vec2 h).injOn hdeg]
    congr 1; ext m; fin_cases m
    · exact (hp x0).trans (slFirstMonomial_eval_left h q0 q1) |>.symm
    · exact (hp x1).trans (slFirstMonomial_eval_right h q0 q1) |>.symm
  rw [hp_eq, hp]
/-- Back-projected $P = 1$ polynomial $Q^\star(x) = Q^n(x) - C_2^n\,a\,\Delta t$. -/
def slFirstProjectedPoly (x0 x1 q0 q1 a dt x : ℝ) : ℝ :=
  slFirstMonomial x0 x1 q0 q1 x - slFirstSlope x0 x1 q0 q1 * a * dt
@[simp, grind =] lemma slFirstProjectedPoly_apply (x0 x1 q0 q1 a t x : ℝ) :
    slFirstProjectedPoly x0 x1 q0 q1 a t x =
      slFirstMonomial x0 x1 q0 q1 x - slFirstSlope x0 x1 q0 q1 * a * t := by rfl
/-- Eulerian flux-difference form of `slFirstProjectedPoly` for `constAdvectionFlux a`. -/
theorem slFirstProjectedPoly_eq_sub_flux_diff (x0 x1 q0 q1 a dt x : ℝ) :
    slFirstProjectedPoly x0 x1 q0 q1 a dt x = slFirstMonomial x0 x1 q0 q1 x -
      dt * (constAdvectionFlux a q1 - constAdvectionFlux a q0) / (x1 - x0) := by
  simp only [slFirstProjectedPoly_apply, slFirstSlope_apply, constAdvectionFlux_apply]; ring
/-- Equivalence of `slAdvectedInterp ![xi0, xi1] ![q0, q1] (a * dt)` and `slFirstProjectedPoly`. -/
theorem slAdvectedInterp_two_eval {x0 x1 : ℝ} (h : x0 ≠ x1) (q0 q1 a dt x : ℝ) :
    (slAdvectedInterp ![x0, x1] ![q0, q1] (a * dt)).eval x =
      slFirstProjectedPoly x0 x1 q0 q1 a dt x := by
  rw [slAdvectedInterp_eval (injective_vec2 h), slLagrangeInterp_two_eval h]
  simp only [slFirstProjectedPoly_apply, slFirstMonomial_apply]; ring
end FirstOrderMonomialAndProjection

section FirstOrderLeastSquares
/-- Four-point least-squares residual $\epsilon(C_2, C_1)$ over `xLeft, xi0, xi1, xRight`. -/
def slFirstFitError (xL x0 x1 xR qL q0 q1 qR c2 c1 : ℝ) : ℝ := (qL - c2 * xL - c1) ^ 2 +
  (q0 - c2 * x0 - c1) ^ 2 + (q1 - c2 * x1 - c1) ^ 2 + (qR - c2 * xR - c1) ^ 2
/-- Exact bridge identifying `slFirstFitError` with `slBoundaryFitError` at $P = 1$. -/
theorem slFirstFitError_eq_slBoundaryFitError (xL x0 x1 xR qL q0 q1 qR c2 c1 : ℝ) :
    slFirstFitError xL x0 x1 xR qL q0 q1 qR c2 c1 = slBoundaryFitError
      (slExtendedNodes xL ![x0, x1] xR) (slExtendedValues qL ![q0, q1] qR) ![c1, c2] := by
  rw [slBoundaryFitError_def, sum_fin_slExtended (P := 1), sum_fin_one_add_one, slFirstFitError]
  simp only [slExtendedNodes_left, slExtendedValues_left, slExtendedNodes_interior,
    slExtendedValues_interior, slExtendedNodes_right, slExtendedValues_right, slMonomialEval_pair,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring
/-- First normal-equation moment $E_1$ over interfaces and interior nodes. -/
def slFirstE1 (l a b r ql q0 q1 qr : ℝ) : ℝ := ql * l + q0 * a + q1 * b + qr * r
@[simp, grind =] lemma slFirstE1_apply (l a b r ql q0 q1 qr : ℝ) :
    slFirstE1 l a b r ql q0 q1 qr = ql * l + q0 * a + q1 * b + qr * r := by rfl
/-- Zeroth normal-equation moment $E_2 = Q_{i-1/2}^+ + Q_0^\star + Q_1^\star + Q_{i+1/2}^+$. -/
def slFirstE2 (qL q0 q1 qR : ℝ) : ℝ := qL + q0 + q1 + qR
@[simp, grind =] lemma slFirstE2_apply (a b c d : ℝ) : slFirstE2 a b c d = a + b + c + d := by rfl
/-- Scaled second coordinate moment $E_3 = 2\,(x_{i-1/2}^2 + \xi_0^2 + \xi_1^2 + x_{i+1/2}^2)$. -/
def slFirstE3 (xL x0 x1 xR : ℝ) : ℝ := 2 * (xL ^ 2 + x0 ^ 2 + x1 ^ 2 + xR ^ 2)
@[simp, grind =] lemma slFirstE3_apply (a b c d : ℝ) :
    slFirstE3 a b c d = 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by rfl
/-- Scaled first coordinate moment $E_4 = 2\,(x_{i-1/2} + \xi_0 + \xi_1 + x_{i+1/2})$. -/
def slFirstE4 (xL x0 x1 xR : ℝ) : ℝ := 2 * (xL + x0 + x1 + xR)
@[simp, grind =] lemma slFirstE4_apply (a b c d : ℝ) : slFirstE4 a b c d = 2 * (a + b + c + d) := by
  rfl
/-- Exact variational normal-equation characterization for `slFirstFitError`. -/
theorem slFirstFitError_le_forall_iff (xL x0 x1 xR qL q0 q1 qR c2 c1 : ℝ) :
    (∀ d2 d1 : ℝ, slFirstFitError xL x0 x1 xR qL q0 q1 qR c2 c1 ≤
        slFirstFitError xL x0 x1 xR qL q0 q1 qR d2 d1) ↔
      (-2 * slFirstE1 xL x0 x1 xR qL q0 q1 qR + slFirstE3 xL x0 x1 xR * c2 +
          slFirstE4 xL x0 x1 xR * c1 = 0 ∧
        -2 * slFirstE2 qL q0 q1 qR + slFirstE4 xL x0 x1 xR * c2 + 8 * c1 = 0) := by
  let xb := slExtendedNodes xL ![x0, x1] xR; let qb := slExtendedValues qL ![q0, q1] qR
  trans (∀ d : Fin 2 → ℝ, slBoundaryFitError xb qb ![c1, c2] ≤ slBoundaryFitError xb qb d)
  · exact ⟨fun h d ↦ by
      rw [show d = ![d 0, d 1] by ext i; fin_cases i <;> rfl]; dsimp only [xb, qb]
      rw [← slFirstFitError_eq_slBoundaryFitError, ← slFirstFitError_eq_slBoundaryFitError]
      exact h (d 1) (d 0), fun h d2 d1 ↦ by
      rw [slFirstFitError_eq_slBoundaryFitError, slFirstFitError_eq_slBoundaryFitError]
      exact h ![d1, d2]⟩
  rw [slBoundaryFitError_le_forall_iff, funext_iff, forall_fin_one_add_one, and_comm]
  simp only [Matrix.mulVec, dotProduct, sum_fin_one_add_one, slNormalMatrix_apply,
    slMomentVec_apply, sum_fin_slExtended (P := 1), xb, qb, slExtendedNodes_left,
    slExtendedNodes_interior, slExtendedNodes_right, slExtendedValues_left,
    slExtendedValues_interior, slExtendedValues_right, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.val_zero, Fin.val_one, zero_add, add_zero, Nat.reduceAdd, pow_zero, pow_one,
    slFirstE1_apply, slFirstE2_apply, slFirstE3_apply, slFirstE4_apply]
  exact ⟨fun ⟨h1, h0⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h0⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- Closed-form least-squares intercept $C_1^{n+1} = (2 E_2 E_3 - 2 E_1 E_4) / (8 E_3 - E_4^2)$. -/
def slFirstOptC1 (xL x0 x1 xR qL q0 q1 qR : ℝ) : ℝ :=
  (2 * slFirstE2 qL q0 q1 qR * slFirstE3 xL x0 x1 xR -
    2 * slFirstE1 xL x0 x1 xR qL q0 q1 qR * slFirstE4 xL x0 x1 xR) /
    (8 * slFirstE3 xL x0 x1 xR - slFirstE4 xL x0 x1 xR ^ 2)
/-- Closed-form least-squares slope $C_2^{n+1} = (16 E_1 - 2 E_2 E_4) / (8 E_3 - E_4^2)$. -/
def slFirstOptC2 (xL x0 x1 xR qL q0 q1 qR : ℝ) : ℝ :=
  (16 * slFirstE1 xL x0 x1 xR qL q0 q1 qR - 2 * slFirstE2 qL q0 q1 qR * slFirstE4 xL x0 x1 xR) /
    (8 * slFirstE3 xL x0 x1 xR - slFirstE4 xL x0 x1 xR ^ 2)
/-- Strict positivity of the normal-equation determinant $8 E_3 - E_4^2$ whenever `xi0 ≠ xi1`. -/
theorem slFirstNormalDet_pos (xL : ℝ) {x0 x1 : ℝ} (h : x0 ≠ x1) (xR : ℝ) :
    0 < 8 * slFirstE3 xL x0 x1 xR - slFirstE4 xL x0 x1 xR ^ 2 := by
  rw [show 8 * slFirstE3 xL x0 x1 xR - slFirstE4 xL x0 x1 xR ^ 2 = 4 * ((xL - x0) ^ 2 +
    (xL - x1) ^ 2 + (xL - xR) ^ 2 + (x0 - x1) ^ 2 + (x0 - xR) ^ 2 + (x1 - xR) ^ 2) by
    simp only [slFirstE3_apply, slFirstE4_apply]; ring]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h), sq_nonneg (xL - x0), sq_nonneg (xL - x1),
    sq_nonneg (xL - xR), sq_nonneg (x0 - xR), sq_nonneg (x1 - xR)]
private lemma slFirst_opt_eq_slLeastSquaresCoeffs (xL : ℝ) {x0 x1 : ℝ} (h : x0 ≠ x1)
    (xR qL q0 q1 qR : ℝ) : ![slFirstOptC1 xL x0 x1 xR qL q0 q1 qR,
      slFirstOptC2 xL x0 x1 xR qL q0 q1 qR] = slLeastSquaresCoeffs (slExtendedNodes xL ![x0, x1] xR)
        (slExtendedValues qL ![q0, q1] qR) := by
  refine eq_slLeastSquaresCoeffs_of_min xL (injective_vec2 h) xR _ fun d ↦ ?_
  rw [show d = ![d 0, d 1] by ext i; fin_cases i <;> rfl, ← slFirstFitError_eq_slBoundaryFitError,
    ← slFirstFitError_eq_slBoundaryFitError]
  refine (slFirstFitError_le_forall_iff xL x0 x1 xR qL q0 q1 qR _ _).mpr ?_ (d 1) (d 0)
  let e1 := slFirstE1 xL x0 x1 xR qL q0 q1 qR; let e2 := slFirstE2 qL q0 q1 qR
  let e3 := slFirstE3 xL x0 x1 xR; let e4 := slFirstE4 xL x0 x1 xR; let det := 8 * e3 - e4 ^ 2
  have hdet : det ≠ 0 := (slFirstNormalDet_pos xL h xR).ne'
  change -2 * e1 + e3 * ((16 * e1 - 2 * e2 * e4) / det) + e4 * ((2 * e2 * e3 - 2 * e1 * e4) / det)
      = 0 ∧ -2 * e2 + e4 * ((16 * e1 - 2 * e2 * e4) / det) +
      8 * ((2 * e2 * e3 - 2 * e1 * e4) / det) = 0
  exact ⟨by field_simp [hdet]; dsimp [det]; ring, by field_simp [hdet]; dsimp [det]; ring⟩
/-- For `xi0 ≠ xi1`, index `0` of `slLeastSquaresCoeffs` equals `slFirstOptC1`. -/
theorem slFirst_slLeastSquaresCoeffs_zero (xL : ℝ) {x0 x1 : ℝ} (h : x0 ≠ x1) (xR qL q0 q1 qR : ℝ) :
    slLeastSquaresCoeffs (slExtendedNodes xL ![x0, x1] xR) (slExtendedValues qL ![q0, q1] qR) 0 =
      slFirstOptC1 xL x0 x1 xR qL q0 q1 qR := by
  simpa using (congrFun (slFirst_opt_eq_slLeastSquaresCoeffs xL h xR qL q0 q1 qR) 0).symm
/-- For `xi0 ≠ xi1`, index `1` of `slLeastSquaresCoeffs` equals `slFirstOptC2`. -/
theorem slFirst_slLeastSquaresCoeffs_one (xL : ℝ) {x0 x1 : ℝ} (h : x0 ≠ x1) (xR qL q0 q1 qR : ℝ) :
    slLeastSquaresCoeffs (slExtendedNodes xL ![x0, x1] xR) (slExtendedValues qL ![q0, q1] qR) 1 =
      slFirstOptC2 xL x0 x1 xR qL q0 q1 qR := by
  simpa using (congrFun (slFirst_opt_eq_slLeastSquaresCoeffs xL h xR qL q0 q1 qR) 1).symm
/-- Literal intercept expression printed with denominator $8 E_3 - E_3 E_4$. -/
def slFirstPrintedC1 (xL x0 x1 xR qL q0 q1 qR : ℝ) : ℝ :=
  (2 * slFirstE2 qL q0 q1 qR * slFirstE3 xL x0 x1 xR -
    2 * slFirstE1 xL x0 x1 xR qL q0 q1 qR * slFirstE4 xL x0 x1 xR) /
    (8 * slFirstE3 xL x0 x1 xR - slFirstE3 xL x0 x1 xR * slFirstE4 xL x0 x1 xR)
/-- Literal symmetric-$E_3$ expression $\Delta x^2\,(1 / 2 + 2\,\alpha)$. -/
def slFirstPrintedSymmetricE3 (dx alpha : ℝ) : ℝ := dx ^ 2 * (1 / 2 + 2 * alpha)
/-- On symmetric centered coordinates $\mp\Delta x / 2, \mp\alpha\,\Delta x$, $E_4 = 0$. -/
theorem slFirstE4_symmetric (dx alpha : ℝ) :
    slFirstE4 (-dx / 2) (-alpha * dx) (alpha * dx) (dx / 2) = 0 := by rw [slFirstE4_apply]; ring
/-- On symmetric centered coordinates, $E_3 = \Delta x^2\,(1 + 4\,\alpha^2)$. -/
theorem slFirstE3_symmetric (dx alpha : ℝ) :
    slFirstE3 (-dx / 2) (-alpha * dx) (alpha * dx) (dx / 2) = dx ^ 2 * (1 + 4 * alpha ^ 2) := by
  rw [slFirstE3_apply]; ring
/-- On symmetric centered coordinates (`dx ≠ 0`), `slFirstOptC1` simplifies to $E_2 / 4$. -/
theorem slFirstOptC1_symmetric {dx : ℝ} (hdx : dx ≠ 0) (alpha qL q0 q1 qR : ℝ) :
    slFirstOptC1 (-dx / 2) (-alpha * dx) (alpha * dx) (dx / 2) qL q0 q1 qR =
      slFirstE2 qL q0 q1 qR / 4 := by
  have he3 := (mul_pos (sq_pos_of_ne_zero hdx) (by positivity : 0 < 1 + 4 * alpha ^ 2)).ne'
  rw [slFirstOptC1, slFirstE4_symmetric, slFirstE3_symmetric]; field_simp [he3]; ring
/-- Symmetric-coordinate closed form for `slFirstOptC2` (`dx ≠ 0`). -/
theorem slFirstOptC2_symmetric {dx : ℝ} (hdx : dx ≠ 0) (alpha qL q0 q1 qR : ℝ) :
    slFirstOptC2 (-dx / 2) (-alpha * dx) (alpha * dx) (dx / 2) qL q0 q1 qR =
      2 * slFirstE1 (-dx / 2) (-alpha * dx) (alpha * dx) (dx / 2) qL q0 q1 qR /
        (dx ^ 2 * (1 + 4 * alpha ^ 2)) := by
  have he3 := (mul_pos (sq_pos_of_ne_zero hdx) (by positivity : 0 < 1 + 4 * alpha ^ 2)).ne'
  rw [slFirstOptC2, slFirstE4_symmetric, slFirstE3_symmetric]; field_simp [he3]; ring
/-- Degeneracy witness on $x_i = 1$ ($\Delta x = 1, \alpha = 1 / 4, E_4 = 8$) for $q(x) = x + 1$. -/
theorem slFirstPrintedC1_degenerate_shifted_one :
    slFirstE4 (1 / 2) (3 / 4) (5 / 4) (3 / 2) = 8 ∧ 8 * slFirstE3 (1 / 2) (3 / 4) (5 / 4) (3 / 2) -
        slFirstE3 (1 / 2) (3 / 4) (5 / 4) (3 / 2) * slFirstE4 (1 / 2) (3 / 4) (5 / 4) (3 / 2) = 0 ∧
      slFirstOptC1 (1 / 2) (3 / 4) (5 / 4) (3 / 2) (3 / 2) (7 / 4) (9 / 4) (5 / 2) = 1 ∧
      slFirstPrintedC1 (1 / 2) (3 / 4) (5 / 4) (3 / 2) (3 / 2) (7 / 4) (9 / 4) (5 / 2) ≠
        slFirstOptC1 (1 / 2) (3 / 4) (5 / 4) (3 / 2) (3 / 2) (7 / 4) (9 / 4) (5 / 2) := by
  simp only [slFirstOptC1, slFirstPrintedC1, slFirstE1_apply, slFirstE2_apply, slFirstE3_apply,
    slFirstE4_apply]; norm_num
/-- Non-degenerate counterexample on $x_i = 1 / 2$ ($8 E_3 - E_3 E_4 = 13$, $q(x) = x + 1$). -/
theorem slFirstPrintedC1_erratum_half :
    8 * slFirstE3 0 (1 / 4) (3 / 4) 1 - slFirstE3 0 (1 / 4) (3 / 4) 1 *
        slFirstE4 0 (1 / 4) (3 / 4) 1 = 13 ∧
      slFirstOptC1 0 (1 / 4) (3 / 4) 1 1 (5 / 4) (7 / 4) 2 = 1 ∧
      slFirstPrintedC1 0 (1 / 4) (3 / 4) 1 1 (5 / 4) (7 / 4) 2 = 10 / 13 ∧
      slFirstPrintedC1 0 (1 / 4) (3 / 4) 1 1 (5 / 4) (7 / 4) 2 ≠
        slFirstOptC1 0 (1 / 4) (3 / 4) 1 1 (5 / 4) (7 / 4) 2 := by
  simp only [slFirstOptC1, slFirstPrintedC1, slFirstE1_apply, slFirstE2_apply, slFirstE3_apply,
    slFirstE4_apply]; norm_num
/-- Counterexample refuting `slFirstPrintedSymmetricE3` at $\Delta x = 1$, $\alpha = 1 / 4$. -/
theorem slFirstPrintedSymmetricE3_erratum_quarter :
    slFirstE3 (-1 / 2) (-1 / 4) (1 / 4) (1 / 2) = 5 / 4 ∧ slFirstPrintedSymmetricE3 1 (1 / 4) = 1 ∧
      slFirstE3 (-1 / 2) (-1 / 4) (1 / 4) (1 / 2) ≠ slFirstPrintedSymmetricE3 1 (1 / 4) := by
  simp only [slFirstE3_apply, slFirstPrintedSymmetricE3]; norm_num
end FirstOrderLeastSquares

section FirstOrderSymmetricStencils
/-- Right interior projected value $Q_{i+\alpha_1}^\star$ on a symmetric $\alpha$-grid. -/
def slFirstStarPos (alpha a dt dx qp1 qm1 : ℝ) : ℝ :=
  qp1 * (1 - a * dt / (2 * alpha * dx)) + qm1 * (a * dt / (2 * alpha * dx))
@[simp, grind =] lemma slFirstStarPos_apply (al a dt dx qp qm : ℝ) : slFirstStarPos al a dt dx qp
    qm = qp * (1 - a * dt / (2 * al * dx)) + qm * (a * dt / (2 * al * dx)) := by rfl
/-- Left interior projected value $Q_{i-\alpha_1}^\star$ on a symmetric $\alpha$-grid. -/
def slFirstStarNeg (alpha a dt dx qp1 qm1 : ℝ) : ℝ :=
  qp1 * (-a * dt / (2 * alpha * dx)) + qm1 * (1 + a * dt / (2 * alpha * dx))
@[simp, grind =] lemma slFirstStarNeg_apply (al a dt dx qp qm : ℝ) : slFirstStarNeg al a dt dx qp
    qm = qp * (-a * dt / (2 * al * dx)) + qm * (1 + a * dt / (2 * al * dx)) := by rfl
private lemma symmetric_nodes_ne {alpha dx : ℝ} (halpha : alpha ≠ 0) (hdx : dx ≠ 0) :
    -alpha * dx ≠ alpha * dx := fun h ↦
  mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) halpha) hdx (by linarith)
/-- Evaluating `slFirstProjectedPoly` on $\mp\alpha\,\Delta x$ at $+\alpha\,\Delta x$. -/
theorem slFirstProjectedPoly_eval_pos {alpha dx : ℝ} (halpha : alpha ≠ 0) (hdx : dx ≠ 0)
    (a dt qp1 qm1 : ℝ) :
    slFirstProjectedPoly (-alpha * dx) (alpha * dx) qm1 qp1 a dt (alpha * dx) =
      slFirstStarPos alpha a dt dx qp1 qm1 := by
  rw [slFirstProjectedPoly_apply, slFirstMonomial_eval_right (symmetric_nodes_ne halpha hdx),
    slFirstSlope_apply, slFirstStarPos_apply]
  field_simp [halpha, hdx, sub_ne_zero.mpr (symmetric_nodes_ne halpha hdx).symm]; ring
/-- Evaluating `slFirstProjectedPoly` on $\mp\alpha\,\Delta x$ at $-\alpha\,\Delta x$. -/
theorem slFirstProjectedPoly_eval_neg {alpha dx : ℝ} (halpha : alpha ≠ 0) (hdx : dx ≠ 0)
    (a dt qp1 qm1 : ℝ) :
    slFirstProjectedPoly (-alpha * dx) (alpha * dx) qm1 qp1 a dt (-alpha * dx) =
      slFirstStarNeg alpha a dt dx qp1 qm1 := by
  rw [slFirstProjectedPoly_apply, slFirstMonomial_eval_left (symmetric_nodes_ne halpha hdx),
    slFirstSlope_apply, slFirstStarNeg_apply]
  field_simp [halpha, hdx, sub_ne_zero.mpr (symmetric_nodes_ne halpha hdx).symm]; ring
/-- Four-point arithmetic-mean update at the cell center on a symmetric nodal grid. -/
def slFirstCenterUpdate (qLeft qm1Star qp1Star qRight : ℝ) : ℝ :=
  (qLeft + qm1Star + qp1Star + qRight) / 4
@[simp, grind =] lemma slFirstCenterUpdate_apply (qL qm qp qR : ℝ) :
    slFirstCenterUpdate qL qm qp qR = (qL + qm + qp + qR) / 4 := by rfl
/-- Evaluating `slLeastSquaresPoly` at `0` on symmetric coordinates yields `slFirstCenterUpdate`. -/
theorem slFirst_eval_slLeastSquaresPoly_zero {alpha dx : ℝ} (halpha : alpha ≠ 0) (hdx : dx ≠ 0)
    (qL qm1 qp1 qR : ℝ) :
    (slLeastSquaresPoly (slExtendedNodes (-dx / 2) ![-alpha * dx, alpha * dx] (dx / 2))
        (slExtendedValues qL ![qm1, qp1] qR)).eval 0 = slFirstCenterUpdate qL qm1 qp1 qR := by
  rw [eval_slLeastSquaresPoly, slMonomialEval_def, sum_fin_one_add_one]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, mul_zero, add_zero]
  rw [slFirst_slLeastSquaresCoeffs_zero (-dx / 2) (symmetric_nodes_ne halpha hdx),
    slFirstOptC1_symmetric hdx, slFirstE2_apply, slFirstCenterUpdate_apply]
/-- Extrapolated right-interface trace $Q^r_k = Q^\star(+\Delta x / 2)$ on a symmetric grid. -/
def slFirstRightTrace (alpha a dt dx qRightNode qLeftNode : ℝ) : ℝ :=
  qRightNode * (1 / 2 + 1 / (4 * alpha) - a * dt / (2 * alpha * dx)) +
    qLeftNode * (1 / 2 - 1 / (4 * alpha) + a * dt / (2 * alpha * dx))
@[simp, grind =] lemma slFirstRightTrace_apply (al a dt dx qR qL : ℝ) :
    slFirstRightTrace al a dt dx qR qL = qR * (1 / 2 + 1 / (4 * al) - a * dt / (2 * al * dx)) +
      qL * (1 / 2 - 1 / (4 * al) + a * dt / (2 * al * dx)) := by rfl
/-- Extrapolated left-interface trace $Q^l_k = Q^\star(-\Delta x / 2)$ on a symmetric grid. -/
def slFirstLeftTrace (alpha a dt dx qLeftNode qRightNode : ℝ) : ℝ :=
  qLeftNode * (1 / 2 + 1 / (4 * alpha) + a * dt / (2 * alpha * dx)) +
    qRightNode * (1 / 2 - 1 / (4 * alpha) - a * dt / (2 * alpha * dx))
@[simp, grind =] lemma slFirstLeftTrace_apply (al a dt dx qL qR : ℝ) :
    slFirstLeftTrace al a dt dx qL qR = qL * (1 / 2 + 1 / (4 * al) + a * dt / (2 * al * dx)) +
      qR * (1 / 2 - 1 / (4 * al) - a * dt / (2 * al * dx)) := by rfl
/-- Evaluating `slFirstProjectedPoly` at $+\Delta x / 2$ yields `slFirstRightTrace`. -/
theorem slFirstProjectedPoly_eval_rightFace {alpha dx : ℝ} (halpha : alpha ≠ 0) (hdx : dx ≠ 0)
    (a dt qR qL : ℝ) : slFirstProjectedPoly (-alpha * dx) (alpha * dx) qL qR a dt (dx / 2) =
      slFirstRightTrace alpha a dt dx qR qL := by
  simp only [slFirstProjectedPoly_apply, slFirstMonomial_apply, slFirstIntercept_apply,
    slFirstSlope_apply, slFirstRightTrace_apply]
  field_simp [halpha, hdx, sub_ne_zero.mpr (symmetric_nodes_ne halpha hdx).symm]; ring
/-- Evaluating `slFirstProjectedPoly` at $-\Delta x / 2$ yields `slFirstLeftTrace`. -/
theorem slFirstProjectedPoly_eval_leftFace {alpha dx : ℝ} (halpha : alpha ≠ 0) (hdx : dx ≠ 0)
    (a dt qL qR : ℝ) : slFirstProjectedPoly (-alpha * dx) (alpha * dx) qL qR a dt (-dx / 2) =
      slFirstLeftTrace alpha a dt dx qL qR := by
  simp only [slFirstProjectedPoly_apply, slFirstMonomial_apply, slFirstIntercept_apply,
    slFirstSlope_apply, slFirstLeftTrace_apply]
  field_simp [halpha, hdx, sub_ne_zero.mpr (symmetric_nodes_ne halpha hdx).symm]; ring
/-- Four-point pure-upwind ($a > 0$) $P = 1$ center-node stencil on a symmetric $\alpha$-grid. -/
def slFirstUpwindStencil (alpha a dt dx qp1 qm1 qm2 qm3 : ℝ) : ℝ :=
  qp1 * (3 / 8 + 1 / (16 * alpha) - 3 * a * dt / (8 * alpha * dx)) +
    qm1 * (3 / 8 - 1 / (16 * alpha) + 3 * a * dt / (8 * alpha * dx)) +
    qm2 * (1 / 8 + 1 / (16 * alpha) - a * dt / (8 * alpha * dx)) +
    qm3 * (1 / 8 - 1 / (16 * alpha) + a * dt / (8 * alpha * dx))
lemma slFirstUpwindStencil_def (l a t h qp q1 q2 q3 : ℝ) : slFirstUpwindStencil l a t h qp q1 q2
    q3 = qp * (3 / 8 + 1 / (16 * l) - 3 * a * t / (8 * l * h)) +
      q1 * (3 / 8 - 1 / (16 * l) + 3 * a * t / (8 * l * h)) +
      q2 * (1 / 8 + 1 / (16 * l) - a * t / (8 * l * h)) +
      q3 * (1 / 8 - 1 / (16 * l) + a * t / (8 * l * h)) := by rfl
/-- Substituting pure-upwind traces and projected values into `slFirstCenterUpdate`. -/
theorem slFirstCenterUpdate_upwind_eq_stencil (alpha a dt dx qp1 qm1 qm2 qm3 : ℝ) :
    slFirstCenterUpdate (slFirstRightTrace alpha a dt dx qm2 qm3)
        (slFirstStarNeg alpha a dt dx qp1 qm1) (slFirstStarPos alpha a dt dx qp1 qm1)
        (slFirstRightTrace alpha a dt dx qp1 qm1) =
      slFirstUpwindStencil alpha a dt dx qp1 qm1 qm2 qm3 := by
  simp only [slFirstCenterUpdate_apply, slFirstRightTrace_apply, slFirstStarNeg_apply,
    slFirstStarPos_apply, slFirstUpwindStencil_def]; ring
/-- Weighted Lax–Friedrichs left-interface constraint $Q_{i-1/2}^+$ on four adjacent nodes. -/
def slFirstLFLeftPlus (omega alpha a dt dx qm3 qm2 qm1 qp1 : ℝ) : ℝ :=
  qm3 * (1 / 4 - 1 / (8 * alpha) + a * dt / (4 * alpha * dx) + omega * a * dt / (4 * dx) -
      omega * a * dt / (8 * alpha * dx) + omega * a ^ 2 * dt ^ 2 / (4 * alpha * dx ^ 2)) +
    qm2 * (1 / 4 + 1 / (8 * alpha) - a * dt / (4 * alpha * dx) + omega * a * dt / (4 * dx) +
      omega * a * dt / (8 * alpha * dx) - omega * a ^ 2 * dt ^ 2 / (4 * alpha * dx ^ 2)) +
    qm1 * (1 / 4 + 1 / (8 * alpha) + a * dt / (4 * alpha * dx) - omega * a * dt / (4 * dx) -
      omega * a * dt / (8 * alpha * dx) - omega * a ^ 2 * dt ^ 2 / (4 * alpha * dx ^ 2)) +
    qp1 * (1 / 4 - 1 / (8 * alpha) - a * dt / (4 * alpha * dx) - omega * a * dt / (4 * dx) +
      omega * a * dt / (8 * alpha * dx) + omega * a ^ 2 * dt ^ 2 / (4 * alpha * dx ^ 2))
/-- Weighted Lax–Friedrichs right-interface constraint $Q_{i+1/2}^+$ on four adjacent nodes. -/
def slFirstLFRightPlus (omega alpha a dt dx qm1 qp1 qp2 qp3 : ℝ) : ℝ :=
  qm1 * (1 / 4 - 1 / (8 * alpha) + a * dt / (4 * alpha * dx) + omega * a * dt / (4 * dx) -
      omega * a * dt / (8 * alpha * dx) + omega * a ^ 2 * dt ^ 2 / (4 * alpha * dx ^ 2)) +
    qp1 * (1 / 4 + 1 / (8 * alpha) - a * dt / (4 * alpha * dx) + omega * a * dt / (4 * dx) +
      omega * a * dt / (8 * alpha * dx) - omega * a ^ 2 * dt ^ 2 / (4 * alpha * dx ^ 2)) +
    qp2 * (1 / 4 + 1 / (8 * alpha) + a * dt / (4 * alpha * dx) - omega * a * dt / (4 * dx) -
      omega * a * dt / (8 * alpha * dx) - omega * a ^ 2 * dt ^ 2 / (4 * alpha * dx ^ 2)) +
    qp3 * (1 / 4 - 1 / (8 * alpha) - a * dt / (4 * alpha * dx) - omega * a * dt / (4 * dx) +
      omega * a * dt / (8 * alpha * dx) + omega * a ^ 2 * dt ^ 2 / (4 * alpha * dx ^ 2))
/-- Bridge equating `slFirstLFLeftPlus` with `weightedLFInterfaceValue (constAdvectionFlux a)`. -/
theorem slFirstLFLeftPlus_eq_weightedLFInterfaceValue {al dx : ℝ} (halpha : al ≠ 0) (hdx : dx ≠ 0)
    (w a dt qm3 qm2 qm1 qp1 : ℝ) : weightedLFInterfaceValue (constAdvectionFlux a) w dt dx
        (slFirstRightTrace al a dt dx qm2 qm3) (slFirstLeftTrace al a dt dx qm1 qp1) =
      slFirstLFLeftPlus w al a dt dx qm3 qm2 qm1 qp1 := by
  rw [weightedLFInterfaceValue_def, slFirstLFLeftPlus]
  simp only [constAdvectionFlux_apply, slFirstRightTrace_apply, slFirstLeftTrace_apply]
  field_simp [halpha, hdx]; ring
/-- Bridge equating `slFirstLFRightPlus` with `weightedLFInterfaceValue (constAdvectionFlux a)`. -/
theorem slFirstLFRightPlus_eq_weightedLFInterfaceValue {al dx : ℝ} (halpha : al ≠ 0) (hdx : dx ≠ 0)
    (w a dt qm1 qp1 qp2 qp3 : ℝ) : weightedLFInterfaceValue (constAdvectionFlux a) w dt dx
        (slFirstRightTrace al a dt dx qp1 qm1) (slFirstLeftTrace al a dt dx qp2 qp3) =
      slFirstLFRightPlus w al a dt dx qm1 qp1 qp2 qp3 :=
  slFirstLFLeftPlus_eq_weightedLFInterfaceValue halpha hdx w a dt qm1 qp1 qp2 qp3
/-- Six-point weighted Lax–Friedrichs $P = 1$ center-node stencil on a symmetric $\alpha$-grid. -/
def slFirstLFStencil (omega alpha a dt dx qp1 qm1 qm2 qm3 qp2 qp3 : ℝ) : ℝ :=
  qp1 * (3 / 8 - 3 * a * dt / (8 * alpha * dx) + omega * (a * dt / dx) * (1 / (16 * alpha))) +
    qm1 * (3 / 8 + 3 * a * dt / (8 * alpha * dx) + omega * (a * dt / dx) * (-1 / (16 * alpha))) +
    qm2 * (1 / 16 + 1 / (32 * alpha) - a * dt / (16 * alpha * dx) +
      omega * (a * dt / dx) * (1 / 16 + 1 / (32 * alpha) - a * dt / (16 * alpha * dx))) +
    qm3 * (1 / 16 - 1 / (32 * alpha) + a * dt / (16 * alpha * dx) +
      omega * (a * dt / dx) * (1 / 16 - 1 / (32 * alpha) + a * dt / (16 * alpha * dx))) +
    qp2 * (1 / 16 + 1 / (32 * alpha) + a * dt / (16 * alpha * dx) +
      omega * (a * dt / dx) * (-1 / 16 - 1 / (32 * alpha) - a * dt / (16 * alpha * dx))) +
    qp3 * (1 / 16 - 1 / (32 * alpha) - a * dt / (16 * alpha * dx) +
      omega * (a * dt / dx) * (-1 / 16 + 1 / (32 * alpha) + a * dt / (16 * alpha * dx)))
lemma slFirstLFStencil_def (w l a t h qp qm q2 q3 r2 r3 : ℝ) :
    slFirstLFStencil w l a t h qp qm q2 q3 r2 r3 =
      qp * (3 / 8 - 3 * a * t / (8 * l * h) + w * (a * t / h) * (1 / (16 * l))) +
      qm * (3 / 8 + 3 * a * t / (8 * l * h) + w * (a * t / h) * (-1 / (16 * l))) +
      q2 * (1 / 16 + 1 / (32 * l) - a * t / (16 * l * h) +
        w * (a * t / h) * (1 / 16 + 1 / (32 * l) - a * t / (16 * l * h))) +
      q3 * (1 / 16 - 1 / (32 * l) + a * t / (16 * l * h) +
        w * (a * t / h) * (1 / 16 - 1 / (32 * l) + a * t / (16 * l * h))) +
      r2 * (1 / 16 + 1 / (32 * l) + a * t / (16 * l * h) +
        w * (a * t / h) * (-1 / 16 - 1 / (32 * l) - a * t / (16 * l * h))) +
      r3 * (1 / 16 - 1 / (32 * l) - a * t / (16 * l * h) +
        w * (a * t / h) * (-1 / 16 + 1 / (32 * l) + a * t / (16 * l * h))) := by rfl
/-- Substituting weighted-LF constraints and projected values into `slFirstCenterUpdate`. -/
theorem slFirstCenterUpdate_lf_eq_stencil {al dx : ℝ} (halpha : al ≠ 0) (hdx : dx ≠ 0)
    (w a dt qp1 qm1 qm2 qm3 qp2 qp3 : ℝ) : slFirstCenterUpdate
        (slFirstLFLeftPlus w al a dt dx qm3 qm2 qm1 qp1) (slFirstStarNeg al a dt dx qp1 qm1)
        (slFirstStarPos al a dt dx qp1 qm1) (slFirstLFRightPlus w al a dt dx qm1 qp1 qp2 qp3) =
      slFirstLFStencil w al a dt dx qp1 qm1 qm2 qm3 qp2 qp3 := by
  rw [slFirstCenterUpdate_apply, slFirstLFLeftPlus, slFirstLFRightPlus, slFirstStarNeg_apply,
    slFirstStarPos_apply, slFirstLFStencil_def]; field_simp [halpha, hdx]; ring
/-- Exact upwind recovery at $\omega = \Delta x / (a\,\Delta t)$ (`a ≠ 0`, `dt ≠ 0`, `dx ≠ 0`). -/
theorem slFirstLFStencil_upwindWeight {a dt dx : ℝ} (ha : a ≠ 0) (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (al qp1 qm1 qm2 qm3 qp2 qp3 : ℝ) : slFirstLFStencil (dx / (a * dt)) al a dt dx qp1 qm1 qm2 qm3
      qp2 qp3 = slFirstUpwindStencil al a dt dx qp1 qm1 qm2 qm3 := by
  have hprod : dx / (a * dt) * (a * dt / dx) = 1 := by field_simp [ha, hdt, hdx]
  rw [slFirstLFStencil_def, slFirstUpwindStencil_def, hprod]; ring
/-- Spatial-profile one-step sampling operator for `slFirstUpwindStencil` centered at `xCenter`. -/
def slFirstUpwindSampledStep (al a dt dx : ℝ) (w : ℝ → ℝ) (xc : ℝ) : ℝ := slFirstUpwindStencil al a
  dt dx (w (xc + al * dx)) (w (xc - al * dx)) (w (xc - (1 - al) * dx)) (w (xc - (1 + al) * dx))
lemma slFirstUpwindSampledStep_def (l a t h : ℝ) (w : ℝ → ℝ) (x : ℝ) : slFirstUpwindSampledStep l a
    t h w x = slFirstUpwindStencil l a t h (w (x + l * h)) (w (x - l * h)) (w (x - (1 - l) * h))
      (w (x - (1 + l) * h)) := by rfl
@[simp, grind =] lemma slFirstUpwindSampledStep_apply (l a t h : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    slFirstUpwindSampledStep l a t h w x = slFirstUpwindStencil l a t h (w (x + l * h))
      (w (x - l * h)) (w (x - (1 - l) * h)) (w (x - (1 + l) * h)) := by rfl
/-- Constant spatial profiles are fixed points of `slFirstUpwindSampledStep`. -/
theorem slFirstUpwindSampledStep_const (alpha a dt dx c xCenter : ℝ) :
    slFirstUpwindSampledStep alpha a dt dx (fun _ ↦ c) xCenter = c := by
  rw [slFirstUpwindSampledStep_apply, slFirstUpwindStencil_def]; ring
/-- Spatial-profile one-step sampling operator for `slFirstLFStencil` centered at `xCenter`. -/
def slFirstLFSampledStep (om al a dt dx : ℝ) (w : ℝ → ℝ) (xc : ℝ) : ℝ :=
  slFirstLFStencil om al a dt dx (w (xc + al * dx)) (w (xc - al * dx)) (w (xc - (1 - al) * dx))
    (w (xc - (1 + al) * dx)) (w (xc + (1 - al) * dx)) (w (xc + (1 + al) * dx))
lemma slFirstLFSampledStep_def (m l a t h : ℝ) (w : ℝ → ℝ) (x : ℝ) : slFirstLFSampledStep m l a t h
    w x = slFirstLFStencil m l a t h (w (x + l * h)) (w (x - l * h)) (w (x - (1 - l) * h))
      (w (x - (1 + l) * h)) (w (x + (1 - l) * h)) (w (x + (1 + l) * h)) := by rfl
@[simp, grind =] lemma slFirstLFSampledStep_apply (m l a t h : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    slFirstLFSampledStep m l a t h w x = slFirstLFStencil m l a t h (w (x + l * h)) (w (x - l * h))
      (w (x - (1 - l) * h)) (w (x - (1 + l) * h)) (w (x + (1 - l) * h))
      (w (x + (1 + l) * h)) := by rfl
/-- Constant spatial profiles are fixed points of `slFirstLFSampledStep`. -/
theorem slFirstLFSampledStep_const (omega alpha a dt dx c xCenter : ℝ) :
    slFirstLFSampledStep omega alpha a dt dx (fun _ ↦ c) xCenter = c := by
  rw [slFirstLFSampledStep_apply, slFirstLFStencil_def]; ring
/-- Upwind recovery for `slFirstLFSampledStep` at weight $\omega = \Delta x / (a\,\Delta t)$. -/
theorem slFirstLFSampledStep_upwindWeight {a dt dx : ℝ} (ha : a ≠ 0) (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (al : ℝ) (w : ℝ → ℝ) (xc : ℝ) : slFirstLFSampledStep (dx / (a * dt)) al a dt dx w xc =
      slFirstUpwindSampledStep al a dt dx w xc := by
  rw [slFirstLFSampledStep_apply, slFirstUpwindSampledStep_apply,
    slFirstLFStencil_upwindWeight ha hdt hdx]
end FirstOrderSymmetricStencils

section FirstOrderVonNeumannStability
/-- At $\alpha = 1 / 4$ (`a ≠ 0`, `dx ≠ 0`), `slCflTimeStep` yields Courant ratio `cfl / 4`. -/
theorem courantNumber_slCflTimeStep_quarter {a dx : ℝ} (ha : a ≠ 0) (hdx : dx ≠ 0) (cfl : ℝ) :
    courantNumber a (slCflTimeStep cfl (dx * (1 / 2 - 1 / 4)) a) dx = cfl / 4 := by
  simp only [courantNumber_apply, slCflTimeStep_apply]; field_simp [ha, hdx]; ring
/-- Six-point $P = 1$ ($\alpha = 1 / 4$) weighted Lax–Friedrichs amplification factor. -/
def slFirstAmplification (omega r phi : ℝ) : ℂ :=
  ((3 / 8 - 3 * r / 2 + omega * r / 4 : ℝ) : ℂ) * Complex.exp ((1 : ℝ) * Complex.I * (phi : ℂ)) +
    ((3 / 8 + 3 * r / 2 - omega * r / 4 : ℝ) : ℂ) * Complex.exp ((-1 : ℝ) * Complex.I * (phi : ℂ)) +
    (((3 / 16 - r / 4) * (1 + omega * r) : ℝ) : ℂ) *
      Complex.exp ((-3 : ℝ) * Complex.I * (phi : ℂ)) +
    (((-1 / 16 + r / 4) * (1 + omega * r) : ℝ) : ℂ) *
      Complex.exp ((-5 : ℝ) * Complex.I * (phi : ℂ)) +
    (((3 / 16 + r / 4) * (1 - omega * r) : ℝ) : ℂ) * Complex.exp ((3 : ℝ) * Complex.I * (phi : ℂ)) +
    (((-1 / 16 - r / 4) * (1 - omega * r) : ℝ) : ℂ) * Complex.exp ((5 : ℝ) * Complex.I * (phi : ℂ))
private lemma exp_shift_quarter (k xc dx m : ℝ) :
    Complex.exp (((k * (xc + m * (dx / 4)) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((m : ℂ) * Complex.I * ((k * dx / 4 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((k * xc : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring
private lemma linear_cossin_six (w1 w2 w3 w4 w5 w6 y1 y2 y3 y4 y5 y6 : ℝ) :
    ((Real.cos y1 * w1 + Real.cos y2 * w2 + Real.cos y3 * w3 + Real.cos y4 * w4 +
        Real.cos y5 * w5 + Real.cos y6 * w6 : ℝ) : ℂ) +
      Complex.I * ((Real.sin y1 * w1 + Real.sin y2 * w2 + Real.sin y3 * w3 +
        Real.sin y4 * w4 + Real.sin y5 * w5 + Real.sin y6 * w6 : ℝ) : ℂ) =
    (w1 : ℂ) * Complex.exp ((y1 : ℂ) * Complex.I) + (w2 : ℂ) * Complex.exp ((y2 : ℂ) * Complex.I) +
      (w3 : ℂ) * Complex.exp ((y3 : ℂ) * Complex.I) +
      (w4 : ℂ) * Complex.exp ((y4 : ℂ) * Complex.I) +
      (w5 : ℂ) * Complex.exp ((y5 : ℂ) * Complex.I) +
      (w6 : ℂ) * Complex.exp ((y6 : ℂ) * Complex.I) := by
  simp only [Complex.exp_mul_I]; push_cast; ring
/-- Complex Fourier eigenmode action of `slFirstLFSampledStep` at $\alpha = 1 / 4$ (`dx ≠ 0`). -/
theorem slFirst_fourierMode_action (omega a dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (k xc : ℝ) :
    ((slFirstLFSampledStep omega (1 / 4) a dt dx (fun x ↦ Real.cos (k * x)) xc : ℝ) : ℂ) +
      Complex.I * ((slFirstLFSampledStep omega (1 / 4) a dt dx (fun x ↦ Real.sin (k * x))
        xc : ℝ) : ℂ) = slFirstAmplification omega (courantNumber a dt dx) (k * dx / 4) *
          Complex.exp (Complex.I * ((k * xc : ℝ) : ℂ)) := by
  rw [slFirstLFSampledStep_apply, slFirstLFSampledStep_apply, slFirstLFStencil_def,
    slFirstLFStencil_def, linear_cossin_six, show xc + (1 / 4) * dx = xc + 1 * (dx / 4) by ring,
    show xc - (1 / 4) * dx = xc + (-1) * (dx / 4) by ring,
    show xc - (1 - 1 / 4) * dx = xc + (-3) * (dx / 4) by ring,
    show xc - (1 + 1 / 4) * dx = xc + (-5) * (dx / 4) by ring,
    show xc + (1 - 1 / 4) * dx = xc + 3 * (dx / 4) by ring,
    show xc + (1 + 1 / 4) * dx = xc + 5 * (dx / 4) by ring]
  simp only [exp_shift_quarter, slFirstAmplification, courantNumber_apply]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hdx]; ring
/-- Action of `slFirstLFSampledStep` at $\alpha = 1 / 4$ on `x ↦ Real.cos (kappa * x)`. -/
theorem slFirstLFSampledStep_quarter_cos_eq_re (w a dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (k xc : ℝ) :
    slFirstLFSampledStep w (1 / 4) a dt dx (fun x ↦ Real.cos (k * x)) xc = (slFirstAmplification w
      (courantNumber a dt dx) (k * dx / 4) * Complex.exp (Complex.I * ((k * xc : ℝ) : ℂ))).re := by
  simpa [Complex.add_re, Complex.mul_re] using
    congrArg Complex.re (slFirst_fourierMode_action w a dt hdx k xc)
/-- Action of `slFirstLFSampledStep` at $\alpha = 1 / 4$ on `x ↦ Real.sin (kappa * x)`. -/
theorem slFirstLFSampledStep_quarter_sin_eq_im (w a dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (k xc : ℝ) :
    slFirstLFSampledStep w (1 / 4) a dt dx (fun x ↦ Real.sin (k * x)) xc = (slFirstAmplification w
      (courantNumber a dt dx) (k * dx / 4) * Complex.exp (Complex.I * ((k * xc : ℝ) : ℂ))).im := by
  simpa [Complex.add_im, Complex.mul_im] using
    congrArg Complex.im (slFirst_fourierMode_action w a dt hdx k xc)
/-- Four-point $P = 1$ ($\alpha = 1 / 4$) pure-upwind amplification factor. -/
def slFirstUpwindAmplification (cfl phi : ℝ) : ℂ :=
  ((5 / 8 - 3 * cfl / 8 : ℝ) : ℂ) * Complex.exp ((1 : ℝ) * Complex.I * (phi : ℂ)) +
    ((1 / 8 + 3 * cfl / 8 : ℝ) : ℂ) * Complex.exp ((-1 : ℝ) * Complex.I * (phi : ℂ)) +
    ((3 / 8 - cfl / 8 : ℝ) : ℂ) * Complex.exp ((-3 : ℝ) * Complex.I * (phi : ℂ)) +
    ((-1 / 8 + cfl / 8 : ℝ) : ℂ) * Complex.exp ((-5 : ℝ) * Complex.I * (phi : ℂ))
/-- At `omega = 4 / cfl` (`cfl ≠ 0`), `slFirstAmplification` equals `slFirstUpwindAmplification`. -/
theorem slFirstAmplification_upwind {cfl : ℝ} (hcfl : cfl ≠ 0) (phi : ℝ) :
    slFirstAmplification (4 / cfl) (cfl / 4) phi = slFirstUpwindAmplification cfl phi := by
  have hprod : (4 / cfl) * (cfl / 4) = 1 := by field_simp [hcfl]
  rw [slFirstAmplification, slFirstUpwindAmplification, hprod]; push_cast; ring
/-- Amplification factor of the $P = 1$ ($\alpha = 1 / 4$) standard Lax–Friedrichs stencil. -/
def slFirstStdLFAmplification (cfl phi : ℝ) : ℂ := slFirstAmplification 1 (cfl / 4) phi
private lemma re_exp_mul_I (m p : ℝ) : (Complex.exp ((m : ℂ) * Complex.I * (p : ℂ))).re =
    Real.cos (m * p) := by
  rw [show (m : ℂ) * Complex.I * (p : ℂ) = ((m * p : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re (m * p)
private lemma im_exp_mul_I (m p : ℝ) : (Complex.exp ((m : ℂ) * Complex.I * (p : ℂ))).im =
    Real.sin (m * p) := by
  rw [show (m : ℂ) * Complex.I * (p : ℂ) = ((m * p : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_im (m * p)
private lemma cos_three_mul (p : ℝ) : Real.cos (3 * p) = 4 * Real.cos p ^ 3 - 3 * Real.cos p := by
  rw [show 3 * p = 2 * p + p by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
  linear_combination -2 * Real.cos p * Real.sin_sq p
private lemma sin_three_mul (p : ℝ) : Real.sin (3 * p) = Real.sin p * (4 * Real.cos p ^ 2 - 1) := by
  rw [show 3 * p = 2 * p + p by ring, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul]; ring
private lemma cos_five_mul (p : ℝ) :
    Real.cos (5 * p) = 16 * Real.cos p ^ 5 - 20 * Real.cos p ^ 3 + 5 * Real.cos p := by
  rw [show 5 * p = 3 * p + 2 * p by ring, Real.cos_add, cos_three_mul, sin_three_mul,
    Real.cos_two_mul, Real.sin_two_mul]
  linear_combination -2 * Real.cos p * (4 * Real.cos p ^ 2 - 1) * Real.sin_sq p
private lemma sin_five_mul (p : ℝ) :
    Real.sin (5 * p) = Real.sin p * (16 * Real.cos p ^ 4 - 12 * Real.cos p ^ 2 + 1) := by
  rw [show 5 * p = 3 * p + 2 * p by ring, Real.sin_add, cos_three_mul, sin_three_mul,
    Real.cos_two_mul, Real.sin_two_mul]; ring
private lemma norm_sq_six_mode (c1 cm1 cm3 cm5 c3 c5 p : ℝ) :
    ‖(c1 : ℂ) * Complex.exp ((1 : ℝ) * Complex.I * (p : ℂ)) +
      (cm1 : ℂ) * Complex.exp ((-1 : ℝ) * Complex.I * (p : ℂ)) +
      (cm3 : ℂ) * Complex.exp ((-3 : ℝ) * Complex.I * (p : ℂ)) +
      (cm5 : ℂ) * Complex.exp ((-5 : ℝ) * Complex.I * (p : ℂ)) +
      (c3 : ℂ) * Complex.exp ((3 : ℝ) * Complex.I * (p : ℂ)) +
      (c5 : ℂ) * Complex.exp ((5 : ℝ) * Complex.I * (p : ℂ))‖ ^ 2 =
    ((c1 + cm1) * Real.cos p + (c3 + cm3) * (4 * Real.cos p ^ 3 - 3 * Real.cos p) +
      (c5 + cm5) * (16 * Real.cos p ^ 5 - 20 * Real.cos p ^ 3 + 5 * Real.cos p)) ^ 2 +
    (1 - Real.cos p ^ 2) * (c1 - cm1 + (c3 - cm3) * (4 * Real.cos p ^ 2 - 1) +
      (c5 - cm5) * (16 * Real.cos p ^ 4 - 12 * Real.cos p ^ 2 + 1)) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, ← Real.sin_sq]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, re_exp_mul_I, im_exp_mul_I]
  rw [one_mul, show (-1 : ℝ) * p = -p by ring, show (-3 : ℝ) * p = -(3 * p) by ring,
    show (-5 : ℝ) * p = -(5 * p) by ring, Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg,
    Real.cos_neg, Real.sin_neg, cos_three_mul, sin_three_mul, cos_five_mul, sin_five_mul]; ring
/-- Factored Von Neumann dissipation identity for `slFirstUpwindAmplification` in $\cos^2\phi$. -/
theorem one_sub_norm_sq_slFirstUpwindAmplification (cfl p : ℝ) :
    1 - ‖slFirstUpwindAmplification cfl p‖ ^ 2 = (1 - Real.cos p ^ 2) * (-(3 * cfl ^ 2 - 8 * cfl +
      5) * Real.cos p ^ 4 + (3 * cfl ^ 2 - 8 * cfl + 6) * Real.cos p ^ 2 + cfl * (2 - cfl)) := by
  rw [show slFirstUpwindAmplification cfl p = slFirstUpwindAmplification cfl p + ((0 : ℝ) : ℂ) *
      Complex.exp ((3 : ℝ) * Complex.I * (p : ℂ)) + ((0 : ℝ) : ℂ) *
      Complex.exp ((5 : ℝ) * Complex.I * (p : ℂ)) by simp,
    slFirstUpwindAmplification, norm_sq_six_mode]; ring
/-- Factored Von Neumann dissipation identity for `slFirstStdLFAmplification` in $\cos^2\phi$. -/
theorem one_sub_norm_sq_slFirstStdLFAmplification (cfl p : ℝ) :
    1 - ‖slFirstStdLFAmplification cfl p‖ ^ 2 = (1 - Real.cos p ^ 2) *
      ((4 * (Real.cos p ^ 2) ^ 4 - 8 * (Real.cos p ^ 2) ^ 3 + 5 * (Real.cos p ^ 2) ^ 2 -
        Real.cos p ^ 2) * cfl ^ 4 + (-68 * (Real.cos p ^ 2) ^ 4 + 140 * (Real.cos p ^ 2) ^ 3 -
        109 * (Real.cos p ^ 2) ^ 2 + 38 * Real.cos p ^ 2 - 9) * cfl ^ 2 +
      16 * (4 * (Real.cos p ^ 2) ^ 4 - 12 * (Real.cos p ^ 2) ^ 3 + 8 * (Real.cos p ^ 2) ^ 2 + 1)) /
      16 := by rw [slFirstStdLFAmplification, slFirstAmplification, norm_sq_six_mode]; ring
private lemma norm_le_one_iff_one_sub_sq_nonneg (z : ℂ) : ‖z‖ ≤ 1 ↔ 0 ≤ 1 - ‖z‖ ^ 2 :=
  ⟨fun h ↦ by nlinarith [norm_nonneg z], fun h ↦ (abs_le_of_sq_le_sq' (by linarith) zero_le_one).2⟩
private def upwindQuad (c u : ℝ) : ℝ := -(3 * c ^ 2 - 8 * c + 5) * u ^ 2 + (3 * c ^ 2 - 8 * c + 6) *
  u + c * (2 - c)
private def stdLFQuartic (s u : ℝ) : ℝ := (4 * u ^ 4 - 8 * u ^ 3 + 5 * u ^ 2 - u) * s ^ 2 +
  (-68 * u ^ 4 + 140 * u ^ 3 - 109 * u ^ 2 + 38 * u - 9) * s + 16 * (4 * u ^ 4 - 12 * u ^ 3 +
    8 * u ^ 2 + 1)
private lemma cos_sq_mem_Icc (p : ℝ) : Real.cos p ^ 2 ∈ Set.Icc 0 1 := ⟨sq_nonneg _, by
  nlinarith [Real.sin_sq_add_cos_sq p, sq_nonneg (Real.sin p)]⟩
private lemma cos_sq_ge_half_of_mem_Icc {phi : ℝ}
    (hphi : phi ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4)) : 1 / 2 ≤ Real.cos phi ^ 2 := by
  have hpi := Real.pi_pos; have hcos : Real.sqrt 2 / 2 ≤ Real.cos phi := by
    rw [← Real.cos_abs phi, ← Real.cos_pi_div_four]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg phi, by linarith [abs_le.mpr hphi]⟩
      ⟨by positivity, by linarith⟩ (abs_le.mpr hphi)
  have hsq := pow_le_pow_left₀ (by positivity) hcos 2
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq; linarith
private lemma nonneg_at_one_of_cellNyquist {P : ℝ → ℝ} (hP : Continuous P)
    (h : ∀ phi ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4),
      0 ≤ (1 - Real.cos phi ^ 2) * P (Real.cos phi ^ 2)) : 0 ≤ P 1 := by
  let s : ℕ → ℝ := fun n ↦ (Real.pi / 4) * (1 / ((n : ℝ) + 1))
  have hseq : ∀ n : ℕ, 0 ≤ P (Real.cos (s n) ^ 2) := fun n ↦ by
    have hpi := Real.pi_pos; have hpos : 0 < s n := by dsimp [s]; positivity
    have hf : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hle : s n ≤ Real.pi / 4 := by
      simpa only [s, mul_one] using mul_le_mul_of_nonneg_left hf (by positivity)
    have hlt : Real.cos (s n) < 1 := by
      simpa only [Real.cos_zero] using
        Real.strictAntiOn_cos (Set.left_mem_Icc.mpr hpi.le) ⟨hpos.le, by linarith⟩ hpos
    have hge := Real.cos_nonneg_of_mem_Icc (x := s n) ⟨by linarith, by linarith⟩
    exact nonneg_of_mul_nonneg_right (h (s n) ⟨by linarith, hle⟩) (by nlinarith)
  have hs : Filter.Tendsto s Filter.atTop (nhds 0) := by
    simpa only [s, mul_zero] using
      (tendsto_const_nhds (x := Real.pi / 4)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  exact ge_of_tendsto' ((hP.tendsto 1).comp (by simpa only [Function.comp_def, Real.cos_zero,
    one_pow] using ((Real.continuous_cos.tendsto 0).comp hs).pow 2)) hseq
private lemma stdLFQuartic_nonneg_of_endpt {s S u : ℝ} (hS : 0 < S) (hs0 : 0 ≤ s) (hsS : s ≤ S)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hend : 0 ≤ stdLFQuartic S u) : 0 ≤ stdLFQuartic s u := by
  let t : ℝ := s / S; have ht0 : 0 ≤ t := div_nonneg hs0 hS.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hS).mpr hsS)
  have h1u : 0 ≤ 1 - u := by linarith
  have h2u : 0 ≤ 2 - u := by linarith
  rw [show s = t * S by dsimp [t]; field_simp [hS.ne'], show stdLFQuartic (t * S) u =
    (1 - t) * (16 * (4 * u ^ 2 * (1 - u) * (2 - u) + 1)) + t * stdLFQuartic S u +
      t * (1 - t) * S ^ 2 * u * (1 - u) * (2 * u - 1) ^ 2 by dsimp [stdLFQuartic]; ring]; positivity
/-- **Sharp Full-Spectrum Von Neumann Stability Theorem** for $P = 1$ ($\alpha = 1 / 4$) upwind. -/
theorem slFirstUpwind_vonNeumann_allModes_iff (cfl : ℝ) :
    (∀ phi : ℝ, ‖slFirstUpwindAmplification cfl phi‖ ≤ 1) ↔ cfl ∈ Set.Icc 0 2 := by
  simp only [norm_le_one_iff_one_sub_sq_nonneg, one_sub_norm_sq_slFirstUpwindAmplification]
  refine ⟨fun h ↦ ?_, fun ⟨hcfl0, hcfl2⟩ phi ↦ ?_⟩
  · have h0 := h (Real.pi / 2); rw [Real.cos_pi_div_two] at h0
    exact ⟨by by_contra hlt; nlinarith, by by_contra hgt; nlinarith⟩
  · obtain ⟨hu0, hu1⟩ := cos_sq_mem_Icc phi
    have hcfl_prod : 0 ≤ cfl * (2 - cfl) := mul_nonneg hcfl0 (by linarith)
    have h1u : 0 ≤ 1 - Real.cos phi ^ 2 := by linarith
    rw [show (-(3 * cfl ^ 2 - 8 * cfl + 5) * Real.cos phi ^ 4 + (3 * cfl ^ 2 - 8 * cfl + 6) *
      Real.cos phi ^ 2 + cfl * (2 - cfl)) = (1 - Real.cos phi ^ 2) ^ 2 * (cfl * (2 - cfl)) +
      (1 - Real.cos phi ^ 2) * Real.cos phi ^ 2 * (2 * (cfl - 3 / 2) ^ 2 + 1 / 2) +
      Real.cos phi ^ 2 * (1 + cfl * (2 - cfl)) by ring]; positivity
/-- **Sharp Cell-Nyquist Von Neumann Stability Theorem** for $P = 1$ ($\alpha = 1 / 4$) upwind. -/
theorem slFirstUpwind_vonNeumann_cellNyquist_iff {cfl : ℝ} (hcfl : 0 ≤ cfl) :
    (∀ phi ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4), ‖slFirstUpwindAmplification cfl phi‖ ≤ 1) ↔
      cfl ≤ 1 + Real.sqrt 2 := by
  simp only [norm_le_one_iff_one_sub_sq_nonneg, one_sub_norm_sq_slFirstUpwindAmplification]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨fun h ↦ ?_, fun hcfl_le phi hphi ↦ ?_⟩
  · have hP1 : 0 ≤ upwindQuad cfl 1 := nonneg_at_one_of_cellNyquist (P := fun u ↦ upwindQuad cfl u)
      (by dsimp only [upwindQuad]; fun_prop) fun phi hphi ↦ by
      dsimp only [upwindQuad]; rw [show (Real.cos phi ^ 2) ^ 2 = Real.cos phi ^ 4 by ring]
      exact h phi hphi
    dsimp [upwindQuad] at hP1; linarith [(abs_le_of_sq_le_sq' (by rw [hsq2]; linarith :
      (cfl - 1) ^ 2 ≤ Real.sqrt 2 ^ 2) (Real.sqrt_nonneg 2)).2]
  · obtain ⟨hu0, hu1⟩ := cos_sq_mem_Icc phi; let w : ℝ := 1 - Real.cos phi ^ 2
    have hw0 : 0 ≤ w := by dsimp [w]; linarith
    have hw1 : 0 ≤ 1 - 2 * w := by dsimp [w]; linarith [cos_sq_ge_half_of_mem_Icc hphi]
    have h1s : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
    have hs3 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have h1cfl : 0 ≤ 1 + 2 * cfl - cfl ^ 2 := by
      rw [show 1 + 2 * cfl - cfl ^ 2 = (cfl + Real.sqrt 2 - 1) * (1 + Real.sqrt 2 - cfl) +
        (2 - Real.sqrt 2 ^ 2) by ring, hsq2]; exact add_nonneg (mul_nonneg (by linarith)
        (by linarith)) (by norm_num)
    have h7 : 0 ≤ 7 - cfl ^ 2 := by nlinarith
    rw [show (1 - Real.cos phi ^ 2) * (-(3 * cfl ^ 2 - 8 * cfl + 5) * Real.cos phi ^ 4 +
      (3 * cfl ^ 2 - 8 * cfl + 6) * Real.cos phi ^ 2 + cfl * (2 - cfl)) = w * ((1 - 2 * w) *
        (1 + 2 * cfl - cfl ^ 2) + w * (1 - 2 * w) * ((cfl - 2) ^ 2 + 2) + w ^ 2 * (7 - cfl ^ 2)) by
      dsimp [w]; ring]; positivity
/-- **Sharp Full-Spectrum Von Neumann Stability Theorem** for standard LF (`omega = 1`). -/
theorem slFirstStdLF_vonNeumann_allModes_iff (cfl : ℝ) :
    (∀ phi : ℝ, ‖slFirstStdLFAmplification cfl phi‖ ≤ 1) ↔ |cfl| ≤ 4 / 3 := by
  simp only [norm_le_one_iff_one_sub_sq_nonneg, one_sub_norm_sq_slFirstStdLFAmplification]
  refine ⟨fun h ↦ ?_, fun hcfl phi ↦ ?_⟩
  · have h0 := h (Real.pi / 2); rw [Real.cos_pi_div_two] at h0
    exact (abs_le_of_sq_le_sq' (by rw [sq_abs]; linarith : |cfl| ^ 2 ≤ (4 / 3 : ℝ) ^ 2)
      (by norm_num)).2
  · obtain ⟨hu0, hu1⟩ := cos_sq_mem_Icc phi; have h1u : 0 ≤ 1 - Real.cos phi ^ 2 := by linarith
    have hs := pow_le_pow_left₀ (abs_nonneg cfl) hcfl 2; rw [sq_abs] at hs
    have hend : 0 ≤ stdLFQuartic (16 / 9) (Real.cos phi ^ 2) := by
      rw [show stdLFQuartic (16 / 9) (Real.cos phi ^ 2) = (16 / 81) * Real.cos phi ^ 2 *
        (9 + 317 * (1 - Real.cos phi ^ 2) + 64 * Real.cos phi ^ 2 * (1 - Real.cos phi ^ 2) +
          224 * (Real.cos phi ^ 2) ^ 2 * (1 - Real.cos phi ^ 2)) by dsimp [stdLFQuartic]; ring]
      positivity
    rw [show cfl ^ 4 = (cfl ^ 2) ^ 2 by ring]; exact div_nonneg (mul_nonneg h1u
      (stdLFQuartic_nonneg_of_endpt (by norm_num) (sq_nonneg cfl) (by linarith) hu0 hu1 hend))
      (by norm_num)
/-- **Sharp Cell-Nyquist Von Neumann Stability Theorem** for standard LF (`omega = 1`). -/
theorem slFirstStdLF_vonNeumann_cellNyquist_iff (cfl : ℝ) :
    (∀ p ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4), ‖slFirstStdLFAmplification cfl p‖ ≤ 1) ↔
      |cfl| ≤ Real.sqrt 2 := by
  simp only [norm_le_one_iff_one_sub_sq_nonneg, one_sub_norm_sq_slFirstStdLFAmplification]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨fun h ↦ ?_, fun hcfl phi hphi ↦ ?_⟩
  · have hP1 : 0 ≤ stdLFQuartic (cfl ^ 2) 1 := nonneg_at_one_of_cellNyquist
      (P := fun u ↦ stdLFQuartic (cfl ^ 2) u) (by dsimp only [stdLFQuartic]; fun_prop) fun p hp ↦ by
      dsimp only [stdLFQuartic]; rw [show (cfl ^ 2) ^ 2 = cfl ^ 4 by ring]; linarith [h p hp]
    dsimp [stdLFQuartic] at hP1; exact (abs_le_of_sq_le_sq' (by rw [sq_abs, hsq2]; linarith)
      (Real.sqrt_nonneg 2)).2
  · obtain ⟨hu0, hu1⟩ := cos_sq_mem_Icc phi; let v : ℝ := Real.cos phi ^ 2 - 1 / 2
    have hs := pow_le_pow_left₀ (abs_nonneg cfl) hcfl 2; rw [sq_abs, hsq2] at hs
    have hv0 : 0 ≤ v := by dsimp [v]; linarith [cos_sq_ge_half_of_mem_Icc hphi]
    have hv1 : 0 ≤ 1 - 2 * v := by dsimp [v]; linarith
    have hend : 0 ≤ stdLFQuartic 2 (Real.cos phi ^ 2) := by
      rw [show stdLFQuartic 2 (Real.cos phi ^ 2) = 2 * (1 - 2 * v) *
        (14 * v ^ 3 + 21 * v ^ 2 + 28 * v + 10) by dsimp [stdLFQuartic, v]; ring]; positivity
    rw [show cfl ^ 4 = (cfl ^ 2) ^ 2 by ring]; exact div_nonneg (mul_nonneg (by linarith)
      (stdLFQuartic_nonneg_of_endpt (by norm_num) (sq_nonneg cfl) hs hu0 hu1 hend)) (by norm_num)
/-- Sub-cell Nyquist instability at $\phi = \pi / 2$ for upwind at `cfl = 1 + Real.sqrt 2`. -/
theorem norm_slFirstUpwindAmplification_one_add_sqrt_two_pi_div_two :
    ‖slFirstUpwindAmplification (1 + Real.sqrt 2) (Real.pi / 2)‖ = Real.sqrt 2 ∧
      1 < ‖slFirstUpwindAmplification (1 + Real.sqrt 2) (Real.pi / 2)‖ := by
  have hd := one_sub_norm_sq_slFirstUpwindAmplification (1 + Real.sqrt 2) (Real.pi / 2)
  rw [Real.cos_pi_div_two] at hd; have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have heq := (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp (by rw [hsq2]; nlinarith :
    ‖slFirstUpwindAmplification (1 + Real.sqrt 2) (Real.pi / 2)‖ ^ 2 = Real.sqrt 2 ^ 2)
  exact ⟨heq, by rw [heq, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two⟩
/-- Sub-cell Nyquist instability at $\phi = \pi / 2$ for `omega = 1` at `cfl = Real.sqrt 2`. -/
theorem norm_slFirstStdLFAmplification_sqrt_two_pi_div_two :
    ‖slFirstStdLFAmplification (Real.sqrt 2) (Real.pi / 2)‖ = 3 * Real.sqrt 2 / 4 ∧
      1 < ‖slFirstStdLFAmplification (Real.sqrt 2) (Real.pi / 2)‖ := by
  have hd := one_sub_norm_sq_slFirstStdLFAmplification (Real.sqrt 2) (Real.pi / 2)
  rw [Real.cos_pi_div_two] at hd; have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have heq := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith :
    ‖slFirstStdLFAmplification (Real.sqrt 2) (Real.pi / 2)‖ ^ 2 = (3 * Real.sqrt 2 / 4) ^ 2)
  refine ⟨heq, ?_⟩
  rw [heq]; by_contra hle; nlinarith [pow_le_pow_left₀ (by positivity) (not_lt.mp hle) 2]
/-- Super-unity CFL stability (`cfl = 3 / 2 > 1`) for upwind across all `phi : ℝ`. -/
theorem slFirstUpwind_stable_three_halves :
    (1 : ℝ) < 3 / 2 ∧ ∀ p : ℝ, ‖slFirstUpwindAmplification (3 / 2) p‖ ≤ 1 :=
  ⟨by norm_num, (slFirstUpwind_vonNeumann_allModes_iff (3 / 2)).mpr ⟨by norm_num, by norm_num⟩⟩
/-- Super-unity CFL stability (`cfl = 5 / 4 > 1`) for standard LF (`omega = 1`) across all `phi`. -/
theorem slFirstStdLF_stable_five_fourths :
    (1 : ℝ) < 5 / 4 ∧ ∀ p : ℝ, ‖slFirstStdLFAmplification (5 / 4) p‖ ≤ 1 :=
  ⟨by norm_num, (slFirstStdLF_vonNeumann_allModes_iff (5 / 4)).mpr (by norm_num)⟩
/-- Complex Fourier eigenmode action of `slFirstUpwindSampledStep` at $\alpha = 1 / 4$
(`dx ≠ 0`). -/
theorem slFirstUpwind_fourierMode_action (a dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (k xc : ℝ) :
    ((slFirstUpwindSampledStep (1 / 4) a dt dx (fun x ↦ Real.cos (k * x)) xc : ℝ) : ℂ) +
      Complex.I * ((slFirstUpwindSampledStep (1 / 4) a dt dx (fun x ↦ Real.sin (k * x))
        xc : ℝ) : ℂ) = slFirstUpwindAmplification (4 * courantNumber a dt dx) (k * dx / 4) *
          Complex.exp (Complex.I * ((k * xc : ℝ) : ℂ)) := by
  have h1 : ∀ w1 w2 w3 w4 y1 y2 y3 y4 : ℝ,
      ((Real.cos y1 * w1 + Real.cos y2 * w2 + Real.cos y3 * w3 + Real.cos y4 * w4 : ℝ) : ℂ) +
        Complex.I * ((Real.sin y1 * w1 + Real.sin y2 * w2 + Real.sin y3 * w3 +
          Real.sin y4 * w4 : ℝ) : ℂ) =
      (w1 : ℂ) * Complex.exp ((y1 : ℂ) * Complex.I) +
        (w2 : ℂ) * Complex.exp ((y2 : ℂ) * Complex.I) +
        (w3 : ℂ) * Complex.exp ((y3 : ℂ) * Complex.I) +
        (w4 : ℂ) * Complex.exp ((y4 : ℂ) * Complex.I) := fun _ _ _ _ _ _ _ _ ↦ by
    simp only [Complex.exp_mul_I]; push_cast; ring
  rw [slFirstUpwindSampledStep_apply, slFirstUpwindSampledStep_apply, slFirstUpwindStencil_def,
    slFirstUpwindStencil_def, h1, show xc + (1 / 4) * dx = xc + 1 * (dx / 4) by ring,
    show xc - (1 / 4) * dx = xc + (-1) * (dx / 4) by ring,
    show xc - (1 - 1 / 4) * dx = xc + (-3) * (dx / 4) by ring,
    show xc - (1 + 1 / 4) * dx = xc + (-5) * (dx / 4) by ring]
  simp only [exp_shift_quarter, slFirstUpwindAmplification, courantNumber_apply]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hdx]; ring
/-- Full-spectrum Von Neumann instability of $P = 1$ ($\alpha = 1 / 4$) upwind at
$\mathrm{cfl} = 1 + \sqrt{2}$ (`lf_generalspacing_Norder.tex` line 727). -/
theorem not_forall_norm_slFirstUpwindAmplification_le_one_one_add_sqrt_two :
    ¬ ∀ phi : ℝ, ‖slFirstUpwindAmplification (1 + Real.sqrt 2) phi‖ ≤ 1 := fun h ↦
  not_le.mpr norm_slFirstUpwindAmplification_one_add_sqrt_two_pi_div_two.2 (h (Real.pi / 2))
/-- Full-spectrum Von Neumann instability of $P = 1$ ($\alpha = 1 / 4$) standard LF ($\omega = 1$)
at $\mathrm{cfl} = \sqrt{2}$ (`lf_generalspacing_Norder.tex` line 727). -/
theorem not_forall_norm_slFirstStdLFAmplification_le_one_sqrt_two :
    ¬ ∀ phi : ℝ, ‖slFirstStdLFAmplification (Real.sqrt 2) phi‖ ≤ 1 := fun h ↦
  not_le.mpr norm_slFirstStdLFAmplification_sqrt_two_pi_div_two.2 (h (Real.pi / 2))
end FirstOrderVonNeumannStability
end Papers.arxiv_2212_11407
end
