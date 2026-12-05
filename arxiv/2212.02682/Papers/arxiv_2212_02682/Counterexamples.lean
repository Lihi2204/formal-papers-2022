module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Chertock, Alexander Kurganov, Michael
   Redle, Kailiang Wu, "A New Locally Divergence-Free Path-Conservative Central-Upwind Scheme
   for Ideal and Shallow Water Magnetohydrodynamics", arXiv:2212.02682,
   https://arxiv.org/abs/2212.02682, DOI: https://doi.org/10.1137/22m1539009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02682.IdealMHDReconstruction
public import Papers.arxiv_2212_02682.IdealMHDSpeeds
public import Papers.arxiv_2212_02682.ShallowWaterMHDPDE
public import Papers.arxiv_2212_02682.ShallowWaterMHDEigenstructure

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Counterexamples (`arXiv:2212.02682v1`)

Formal verification under standard Lean axioms of the four displayed-equation discrepancies
identified in `main.tex` (`arXiv:2212.02682v1`) and documented in
`README.md#formalization-notes`:

1. Subscript on the synchronized $y$-slope in Eq. (2.14) (line 473) and Eq. (2.16)
   (line 491): printed $((b_1)_y)_{j,k} = \sigma_{j,k}\bar B_{j,k}$ (`literalEq220fSlopeY`) fails
   discrete divergence-freeness `((b₁)_x) + ((b₂)_y) = 0` on a positive periodic `ZMod 4 × ZMod 4`
   state with $\bar A + \bar B = 0$.
2. Normal magnetic field component on line 590 (Section 2.2.2): printed
   $((b_1)^{\mathrm{N(S)}}_{j,k})^2$ in $(c^{\mathrm{N(S)}}_{j,k})^2$ (`literalLine590FastSpeedY`)
   strictly underestimates $c_y$, breaks interface speed enclosure, and breaks $(b_1, b_2)$ swap
   symmetry.
3. Reversed induction-flux signs in Eq. (3.1) (lines 872–873): `IsLiteralEq31SWMHD` is
   refuted by a smooth positive-depth divergence-free traveling Alfvén wave (`ContDiff ℝ 2`), and
   `literalEq31QuasilinearMatrixX` replaces the Alfvén factor $(\mu - u)^2 - a^2$ with
   $\mu^2 - u^2 + a^2$, eliminating real Alfvén eigenvalues whenever $|u| < |a|$.
4. Duplicated gravity factor in $F_2(\bm U)$ in Eq. (3.4) (line 910):
   $\frac{g}{2} g h^2$ (`literalLine910FluxX`) breaks compatibility with Eq. (3.1), breaks
   $90^\circ$ rotational symmetry, and shifts the magnetogravity eigenvalue from
   $u \pm \sqrt{a^2 + gh}$ to $u \pm \sqrt{a^2 + g^2 h}$ for all $g > 0$, $g \ne 1$, and $h > 0$.

## Main declarations

- `literalEq220fSlopeY`, `exists_divFree_violation_of_literal_eq220f_subscript`.
- `literalLine590FastSpeedY`, `literalLine590SpeedYPlus`,
  `exists_strict_underestimate_of_literal_line590_speed`.
- `IsLiteralEq31SWMHD`, `literalEq31PhysFluxX`, `literalEq31QuasilinearMatrixX`,
  `literalEq31QuasilinearMatrixX_eq_fderiv_sub`, `literalEq31QuasilinearMatrixX_char_det`,
  `exists_smooth_divFree_refuting_literal_eq31`.
- `literalLine910FluxX`, `literalLine910PhysFluxX`, `literalLine910QuasilinearMatrixX`,
  `literalLine910QuasilinearMatrixX_eq_fderiv_sub`, `literalLine910QuasilinearMatrixX_char_det`,
  `exists_flux_and_eigenvalue_mismatch_of_literal_line910`.

## Source correspondence

- `main.tex` lines 473, 491, 590, 872–873, and 910
  (`arXiv:2212.02682v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02682

open NumericalAnalysis.FiniteVolume
open scoped Matrix

section Erratum1Subscript220f

/-- Literal printed $y$-slope assignment from Eq. (2.14) / Eq. (2.16) (`main.tex`
lines 473, 491), assigning $\sigma_{j,k}\bar B_{j,k}$ to $b_1$ (index `4 : Fin 10`) instead of
$b_2$ (index `5 : Fin 10`), leaving index `5` to the generalized minmod fallback. -/
@[expose] def literalEq220fSlopeY {ιx ιy : Type*} [AddGroup ιx] [One ιx] [AddGroup ιy] [One ιy]
    (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) (i : Fin 10) : ℝ :=
  if i = 4 then idealMHDSyncSigma θ dx dy W j k * W j k 9
  else genMinmodSlope θ dy (W j (k - 1) i) (W j k i) (W j (k + 1) i)

theorem literalEq220fSlopeY_def {ιx ιy : Type*} [AddGroup ιx] [One ιx] [AddGroup ιy] [One ιy]
    (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) (i : Fin 10) :
    literalEq220fSlopeY θ dx dy W j k i =
      if i = 4 then idealMHDSyncSigma θ dx dy W j k * W j k 9
      else genMinmodSlope θ dy (W j (k - 1) i) (W j k i) (W j (k + 1) i) := rfl

@[simp, grind =]
lemma literalEq220fSlopeY_four {ιx ιy : Type*} [AddGroup ιx] [One ιx] [AddGroup ιy] [One ιy]
    (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    literalEq220fSlopeY θ dx dy W j k 4 = idealMHDSyncSigma θ dx dy W j k * W j k 9 := rfl

@[simp, grind =]
lemma literalEq220fSlopeY_five {ιx ιy : Type*} [AddGroup ιx] [One ιx] [AddGroup ιy] [One ιy]
    (θ dx dy : ℝ) (W : ιx → ιy → Fin 10 → ℝ) (j : ιx) (k : ιy) :
    literalEq220fSlopeY θ dx dy W j k 5 =
      genMinmodSlope θ dy (W j (k - 1) 5) (W j k 5) (W j (k + 1) 5) := rfl

private def erratum1B1 (j : ZMod 4) : ℝ :=
  if j = 0 then 0 else if j = 1 then 1 / 2 else if j = 2 then 1 else 1 / 2

private def erratum1B2 (k : ZMod 4) : ℝ :=
  if k = 0 then 0 else if k = 1 then -1 else if k = 2 then -2 else -1

/-- Concrete positive periodic counterexample on `ZMod 4 × ZMod 4` at $\gamma = 5 / 3$,
$\theta = 13 / 10$, $\Delta x = \Delta y = 1$: all densities and pressures are strictly positive and
$\bar A_{j,k} + \bar B_{j,k} = 0$ everywhere, yet at cell `(1, 1)` the literal Eq. (2.16)
subscript assignment gives $((b_1)_x)_{1,1} + ((b_2)_y)_{1,1} = -1 / 2 \ne 0$, whereas the
repaired `idealMHDSlopeY` satisfies $((b_1)_x)_{1,1} + ((b_2)_y)_{1,1} = 0$. -/
theorem exists_divFree_violation_of_literal_eq220f_subscript :
    ∃ U : ZMod 4 → ZMod 4 → Fin 10 → ℝ,
      (∀ j k, 0 < U j k 0 ∧ 0 < idealMHDPressure (5 / 3) (U j k) ∧ U j k 8 + U j k 9 = 0) ∧
      idealMHDSlopeX (13 / 10) 1 1 (idealMHDPrimGrid (5 / 3) U) 1 1 4 +
        literalEq220fSlopeY (13 / 10) 1 1 (idealMHDPrimGrid (5 / 3) U) 1 1 5 = -1 / 2 ∧
      idealMHDSlopeX (13 / 10) 1 1 (idealMHDPrimGrid (5 / 3) U) 1 1 4 +
        literalEq220fSlopeY (13 / 10) 1 1 (idealMHDPrimGrid (5 / 3) U) 1 1 5 ≠ 0 ∧
      idealMHDSlopeX (13 / 10) 1 1 (idealMHDPrimGrid (5 / 3) U) 1 1 4 +
        idealMHDSlopeY (13 / 10) 1 1 (idealMHDPrimGrid (5 / 3) U) 1 1 5 = 0 := by
  let U : ZMod 4 → ZMod 4 → Fin 10 → ℝ := fun j k ↦
    idealMHDOfPrim (5 / 3) ![1, 0, 0, 0, erratum1B1 j, erratum1B2 k, 0, 1, 2, -2]
  have hγ : (5 / 3 : ℝ) ≠ 1 := by norm_num
  have h0_1 : (1 - 1 : ZMod 4) = 0 := by decide
  have h2_1 : (1 + 1 : ZMod 4) = 2 := by decide
  have hb1_0 : erratum1B1 0 = 0 := by simp [erratum1B1]
  have hb1_1 : erratum1B1 1 = 1 / 2 := by
    simp [erratum1B1, show (1 : ZMod 4) ≠ 0 by decide]
  have hb1_2 : erratum1B1 2 = 1 := by
    simp [erratum1B1, show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide]
  have hb2_0 : erratum1B2 0 = 0 := by simp [erratum1B2]
  have hb2_1 : erratum1B2 1 = -1 := by
    simp [erratum1B2, show (1 : ZMod 4) ≠ 0 by decide]
  have hb2_2 : erratum1B2 2 = -2 := by
    simp [erratum1B2, show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide]
  have hcx : genMinmodSlope (13 / 10 : ℝ) 1 (erratum1B1 0) (erratum1B1 1) (erratum1B1 2) =
      1 / 2 := by
    rw [hb1_0, hb1_1, hb1_2, genMinmodSlope_def, minmod3_eq_ite]; norm_num
  have hcy : genMinmodSlope (13 / 10 : ℝ) 1 (erratum1B2 0) (erratum1B2 1) (erratum1B2 2) = -1 := by
    rw [hb2_0, hb2_1, hb2_2, genMinmodSlope_def, minmod3_eq_ite]; norm_num
  have hsig : idealMHDSyncSigma (13 / 10 : ℝ) 1 1 (idealMHDPrimGrid (5 / 3) U) 1 1 = 1 / 4 := by
    rw [idealMHDSyncSigma_def]
    simp only [idealMHDPrimGrid_apply, U, idealMHDToPrim_four, idealMHDToPrim_five,
      idealMHDToPrim_eight, idealMHDToPrim_nine, idealMHDOfPrim_four, idealMHDOfPrim_five,
      idealMHDOfPrim_eight, idealMHDOfPrim_nine, Matrix.cons_val, h0_1, h2_1, hcx, hcy,
      syncDivFreeFactor_def, syncSlopeRatio_def]
    norm_num
  have hslx : idealMHDSlopeX (13 / 10 : ℝ) 1 1 (idealMHDPrimGrid (5 / 3) U) 1 1 4 = 1 / 2 := by
    rw [idealMHDSlopeX_four, hsig]
    simp [idealMHDPrimGrid_apply, U]; norm_num
  have hsly : literalEq220fSlopeY (13 / 10 : ℝ) 1 1 (idealMHDPrimGrid (5 / 3) U) 1 1 5 = -1 := by
    rw [literalEq220fSlopeY_five]
    simp only [idealMHDPrimGrid_apply, U, idealMHDToPrim_five, idealMHDOfPrim_five,
      Matrix.cons_val, h0_1, h2_1, hcy]
  have hdiv : ∀ j k, U j k 8 + U j k 9 = 0 := fun j k ↦ by simp [U]
  refine ⟨U, fun j k ↦ ⟨by simp [U], ?_, hdiv j k⟩, ?_, ?_, ?_⟩
  · rw [show U j k = idealMHDOfPrim (5 / 3)
        ![1, 0, 0, 0, erratum1B1 j, erratum1B2 k, 0, 1, 2, -2] from rfl,
      idealMHDPressure_idealMHDOfPrim _ hγ]
    norm_num
  · rw [hslx, hsly]; norm_num
  · rw [hslx, hsly]; norm_num
  · exact idealMHDSlopeX_four_add_idealMHDSlopeY_five_eq_zero (13 / 10) 1 1 (hdiv 1 1)

end Erratum1Subscript220f

section Erratum2Line590Speed

/-- Literal line 590 printed formula (`main.tex` line 590, Section 2.2.2) for the $y$-direction
fast magneto-acoustic speed $(c_{j,k}^{\mathrm{N(S)}})$, erroneously passing `W 4` ($b_1$) instead
of `W 5` ($b_2$) as the normal magnetic component. -/
@[expose] def literalLine590FastSpeedY (γ : ℝ) (W : Fin 10 → ℝ) : ℝ :=
  Real.sqrt (idealMHDFastSpeedSq γ (W 0) (W 7) (W 4) (W 5) (W 6) (W 4))

theorem literalLine590FastSpeedY_def (γ : ℝ) (W : Fin 10 → ℝ) :
    literalLine590FastSpeedY γ W =
      Real.sqrt (idealMHDFastSpeedSq γ (W 0) (W 7) (W 4) (W 5) (W 6) (W 4)) := rfl

/-- Literal right-sided $y$-direction propagation speed $s_{j,k+1/2}^+$ induced by
`literalLine590FastSpeedY`. -/
@[expose] def literalLine590SpeedYPlus (γ : ℝ) (WN WS : Fin 10 → ℝ) : ℝ :=
  idealMHDSpeedPlus (WN 2) (WS 2) (idealMHDRoeVel (WN 0) (WN 2) (WS 0) (WS 2))
    (literalLine590FastSpeedY γ WN) (literalLine590FastSpeedY γ WS)
    (idealMHDBetaJump (WN 0) (WN 4) (WN 5) (WN 6) (WS 0) (WS 4) (WS 5) (WS 6))

theorem literalLine590SpeedYPlus_def (γ : ℝ) (WN WS : Fin 10 → ℝ) :
    literalLine590SpeedYPlus γ WN WS =
      idealMHDSpeedPlus (WN 2) (WS 2) (idealMHDRoeVel (WN 0) (WN 2) (WS 0) (WS 2))
        (literalLine590FastSpeedY γ WN) (literalLine590FastSpeedY γ WS)
        (idealMHDBetaJump (WN 0) (WN 4) (WN 5) (WN 6) (WS 0) (WS 4) (WS 5) (WS 6)) := rfl

/-- Concrete resting-state counterexample $(\rho, u, v, w, b_1, b_2, b_3, p) = (1, 0, 0, 0, 1, 0,
0, 1)$ at $\gamma = 5 / 3$ proving strict underestimation of the $y$-direction fast magneto-acoustic
speed ($\sqrt{5/3} < \sqrt{8/3}$), strict failure of one-sided speed enclosure at `(W, W)`, and
failure of $(b_1, b_2)$-swap symmetry. -/
theorem exists_strict_underestimate_of_literal_line590_speed :
    ∃ W : Fin 10 → ℝ, 0 < W 0 ∧ 0 < W 7 ∧
      literalLine590FastSpeedY (5 / 3) W = Real.sqrt (5 / 3) ∧
      idealMHDFastSpeedY (5 / 3) W = Real.sqrt (8 / 3) ∧
      literalLine590FastSpeedY (5 / 3) W < idealMHDFastSpeedY (5 / 3) W ∧
      literalLine590SpeedYPlus (5 / 3) W W < W 2 + idealMHDFastSpeedY (5 / 3) W ∧
      literalLine590FastSpeedY (5 / 3) (W ∘ Equiv.swap 4 5) ≠ idealMHDFastSpeedX (5 / 3) W := by
  let W : Fin 10 → ℝ := ![1, 0, 0, 0, 1, 0, 0, 1, 0, 0]
  have hW2 : W 2 = 0 := rfl
  have hlit : literalLine590FastSpeedY (5 / 3) W = Real.sqrt (5 / 3) := by
    rw [literalLine590FastSpeedY_def, idealMHDFastSpeedSq_def, idealMHDFastDiscr_def]
    simp only [W, Matrix.cons_val_zero, Matrix.cons_val]
    have hdisc : (5 / 3 * (1 : ℝ) + (1 ^ 2 + 0 ^ 2 + 0 ^ 2)) ^ 2 -
        4 * (5 / 3) * 1 * 1 ^ 2 = (2 / 3 : ℝ) ^ 2 := by norm_num
    rw [hdisc, Real.sqrt_sq (by norm_num)]
    congr 1; norm_num
  have htrue : idealMHDFastSpeedY (5 / 3) W = Real.sqrt (8 / 3) := by
    rw [idealMHDFastSpeedY_def, idealMHDFastSpeedSq_def, idealMHDFastDiscr_def]
    simp only [W, Matrix.cons_val_zero, Matrix.cons_val]
    have hdisc : (5 / 3 * (1 : ℝ) + (1 ^ 2 + 0 ^ 2 + 0 ^ 2)) ^ 2 -
        4 * (5 / 3) * 1 * 0 ^ 2 = (8 / 3 : ℝ) ^ 2 := by norm_num
    rw [hdisc, Real.sqrt_sq (by norm_num)]
    congr 1; norm_num
  have hlt : literalLine590FastSpeedY (5 / 3) W < idealMHDFastSpeedY (5 / 3) W := by
    rw [hlit, htrue]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsp : literalLine590SpeedYPlus (5 / 3) W W = Real.sqrt (5 / 3) := by
    rw [literalLine590SpeedYPlus_def, idealMHDSpeedPlus_def, hlit]
    have hroe : idealMHDRoeVel (W 0) (W 2) (W 0) (W 2) = 0 := by simp [idealMHDRoeVel_def, W]
    have hbeta : idealMHDBetaJump (W 0) (W 4) (W 5) (W 6) (W 0) (W 4) (W 5) (W 6) = 0 := by
      simp [idealMHDBetaJump_def, W]
    rw [hroe, hbeta, hW2]
    simp only [max_self, zero_add, add_zero]
    exact max_eq_left (Real.sqrt_nonneg _)
  have hnosym : literalLine590FastSpeedY (5 / 3) (W ∘ Equiv.swap 4 5) ≠
      idealMHDFastSpeedX (5 / 3) W := by
    have h1 : literalLine590FastSpeedY (5 / 3) (W ∘ Equiv.swap 4 5) = Real.sqrt (8 / 3) := by
      rw [literalLine590FastSpeedY_def, idealMHDFastSpeedSq_def, idealMHDFastDiscr_def]
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        show (Equiv.swap (4 : Fin 10) 5) 0 = 0 by decide,
        show (Equiv.swap (4 : Fin 10) 5) 7 = 7 by decide,
        show (Equiv.swap (4 : Fin 10) 5) 6 = 6 by decide, W, Matrix.cons_val_zero,
        Matrix.cons_val]
      have hdisc : (5 / 3 * (1 : ℝ) + (0 ^ 2 + 1 ^ 2 + 0 ^ 2)) ^ 2 -
          4 * (5 / 3) * 1 * 0 ^ 2 = (8 / 3 : ℝ) ^ 2 := by norm_num
      rw [hdisc, Real.sqrt_sq (by norm_num)]
      congr 1; norm_num
    have h2 : idealMHDFastSpeedX (5 / 3) W = Real.sqrt (5 / 3) := by
      rw [idealMHDFastSpeedX_def]; exact hlit
    rw [h1, h2]
    exact (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).ne'
  refine ⟨W, by simp [W], by simp [W], hlit, htrue, hlt, ?_, hnosym⟩
  rw [hsp, htrue, hW2, zero_add]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end Erratum2Line590Speed

section Erratum3Eq31Signs

/-- Literal printed predicate for Equation (3.1) (`main.tex` lines 872–873, `arXiv:2212.02682v1`)
on `(t, x, y) : ℝ × ℝ × ℝ`, reversing the induction-flux signs to $(h b u - h a v)_y$ and
$(h a v - h b u)_x$. -/
@[expose] def IsLiteralEq31SWMHD (g : ℝ) (h u v a b : (ℝ × ℝ × ℝ) → ℝ) : Prop :=
  Differentiable ℝ h ∧ Differentiable ℝ u ∧ Differentiable ℝ v ∧
    Differentiable ℝ a ∧ Differentiable ℝ b ∧ ∀ p : ℝ × ℝ × ℝ,
      let divB := fderiv ℝ (fun q ↦ h q * a q) p (0, 1, 0) +
        fderiv ℝ (fun q ↦ h q * b q) p (0, 0, 1)
      fderiv ℝ h p (1, 0, 0) + fderiv ℝ (fun q ↦ h q * u q) p (0, 1, 0) +
          fderiv ℝ (fun q ↦ h q * v q) p (0, 0, 1) = 0 ∧
        fderiv ℝ (fun q ↦ h q * u q) p (1, 0, 0) +
            fderiv ℝ (fun q ↦ h q * u q ^ 2 + (g / 2) * h q ^ 2 - h q * a q ^ 2) p (0, 1, 0) +
            fderiv ℝ (fun q ↦ h q * u q * v q - h q * a q * b q) p (0, 0, 1) = -a p * divB ∧
        fderiv ℝ (fun q ↦ h q * v q) p (1, 0, 0) +
            fderiv ℝ (fun q ↦ h q * u q * v q - h q * a q * b q) p (0, 1, 0) +
            fderiv ℝ (fun q ↦ h q * v q ^ 2 + (g / 2) * h q ^ 2 - h q * b q ^ 2) p (0, 0, 1) =
          -b p * divB ∧
        fderiv ℝ (fun q ↦ h q * a q) p (1, 0, 0) +
            fderiv ℝ (fun q ↦ h q * b q * u q - h q * a q * v q) p (0, 0, 1) = -u p * divB ∧
        fderiv ℝ (fun q ↦ h q * b q) p (1, 0, 0) +
            fderiv ℝ (fun q ↦ h q * a q * v q - h q * b q * u q) p (0, 1, 0) = -v p * divB

theorem isLiteralEq31SWMHD_def (g : ℝ) (h u v a b : (ℝ × ℝ × ℝ) → ℝ) :
    IsLiteralEq31SWMHD g h u v a b =
      (Differentiable ℝ h ∧ Differentiable ℝ u ∧ Differentiable ℝ v ∧
        Differentiable ℝ a ∧ Differentiable ℝ b ∧ ∀ p : ℝ × ℝ × ℝ,
          let divB := fderiv ℝ (fun q ↦ h q * a q) p (0, 1, 0) +
            fderiv ℝ (fun q ↦ h q * b q) p (0, 0, 1)
          fderiv ℝ h p (1, 0, 0) + fderiv ℝ (fun q ↦ h q * u q) p (0, 1, 0) +
              fderiv ℝ (fun q ↦ h q * v q) p (0, 0, 1) = 0 ∧
            fderiv ℝ (fun q ↦ h q * u q) p (1, 0, 0) +
                fderiv ℝ (fun q ↦ h q * u q ^ 2 + (g / 2) * h q ^ 2 - h q * a q ^ 2) p (0, 1, 0) +
                fderiv ℝ (fun q ↦ h q * u q * v q - h q * a q * b q) p (0, 0, 1) = -a p * divB ∧
            fderiv ℝ (fun q ↦ h q * v q) p (1, 0, 0) +
                fderiv ℝ (fun q ↦ h q * u q * v q - h q * a q * b q) p (0, 1, 0) +
                fderiv ℝ (fun q ↦ h q * v q ^ 2 + (g / 2) * h q ^ 2 - h q * b q ^ 2) p (0, 0, 1) =
              -b p * divB ∧
            fderiv ℝ (fun q ↦ h q * a q) p (1, 0, 0) +
                fderiv ℝ (fun q ↦ h q * b q * u q - h q * a q * v q) p (0, 0, 1) = -u p * divB ∧
            fderiv ℝ (fun q ↦ h q * b q) p (1, 0, 0) +
                fderiv ℝ (fun q ↦ h q * a q * v q - h q * b q * u q) p (0, 1, 0) =
              -v p * divB) := rfl

/-- Literal 5-component $x$-flux $\bm F_{\mathrm{lit}}$ corresponding to the reversed $h b$-flux
$(h a v - h b u)$ in Equation (3.1) (`main.tex` line 873). -/
@[expose] def literalEq31PhysFluxX (g : ℝ) (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![U 1, U 0 * (U 1 / U 0) ^ 2 + (g / 2) * U 0 ^ 2 - U 0 * (U 3 / U 0) ^ 2,
    U 0 * (U 1 / U 0) * (U 2 / U 0) - U 0 * (U 3 / U 0) * (U 4 / U 0), 0,
    U 3 * (U 2 / U 0) - U 4 * (U 1 / U 0)]

theorem literalEq31PhysFluxX_def (g : ℝ) (U : Fin 5 → ℝ) :
    literalEq31PhysFluxX g U =
      ![U 1, U 0 * (U 1 / U 0) ^ 2 + (g / 2) * U 0 ^ 2 - U 0 * (U 3 / U 0) ^ 2,
        U 0 * (U 1 / U 0) * (U 2 / U 0) - U 0 * (U 3 / U 0) * (U 4 / U 0), 0,
        U 3 * (U 2 / U 0) - U 4 * (U 1 / U 0)] := rfl

/-- Exact $5 \times 5$ quasilinear matrix $\frac{\partial \bm F_{\mathrm{lit}}}{\partial \bm U} -
Q_5(\bm U)$ induced by `literalEq31PhysFluxX`. Notice row `4` has `(4, 3) = 2 v` and
`(4, 4) = -u`. -/
@[expose] def literalEq31QuasilinearMatrixX (g : ℝ) (U : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![0, 1, 0, 0, 0],
    ![-(U 1 / U 0) ^ 2 + g * U 0 + (U 3 / U 0) ^ 2, 2 * (U 1 / U 0), 0, -(U 3 / U 0), 0],
    ![-(U 1 / U 0) * (U 2 / U 0) + (U 3 / U 0) * (U 4 / U 0), U 2 / U 0, U 1 / U 0, 0,
      -(U 3 / U 0)],
    ![0, 0, 0, U 1 / U 0, 0],
    ![-(U 3 / U 0) * (U 2 / U 0) + (U 1 / U 0) * (U 4 / U 0), -(U 4 / U 0), U 3 / U 0,
      2 * (U 2 / U 0), -(U 1 / U 0)]]

theorem literalEq31QuasilinearMatrixX_def (g : ℝ) (U : Fin 5 → ℝ) :
    literalEq31QuasilinearMatrixX g U = Matrix.of ![![0, 1, 0, 0, 0],
      ![-(U 1 / U 0) ^ 2 + g * U 0 + (U 3 / U 0) ^ 2, 2 * (U 1 / U 0), 0, -(U 3 / U 0), 0],
      ![-(U 1 / U 0) * (U 2 / U 0) + (U 3 / U 0) * (U 4 / U 0), U 2 / U 0, U 1 / U 0, 0,
        -(U 3 / U 0)],
      ![0, 0, 0, U 1 / U 0, 0],
      ![-(U 3 / U 0) * (U 2 / U 0) + (U 1 / U 0) * (U 4 / U 0), -(U 4 / U 0), U 3 / U 0,
        2 * (U 2 / U 0), -(U 1 / U 0)]] := rfl

@[simp, grind =]
lemma literalEq31QuasilinearMatrixX_apply (g : ℝ) (U : Fin 5 → ℝ) (i j : Fin 5) :
    literalEq31QuasilinearMatrixX g U i j = ![![0, 1, 0, 0, 0],
      ![-(U 1 / U 0) ^ 2 + g * U 0 + (U 3 / U 0) ^ 2, 2 * (U 1 / U 0), 0, -(U 3 / U 0), 0],
      ![-(U 1 / U 0) * (U 2 / U 0) + (U 3 / U 0) * (U 4 / U 0), U 2 / U 0, U 1 / U 0, 0,
        -(U 3 / U 0)],
      ![0, 0, 0, U 1 / U 0, 0],
      ![-(U 3 / U 0) * (U 2 / U 0) + (U 1 / U 0) * (U 4 / U 0), -(U 4 / U 0), U 3 / U 0,
        2 * (U 2 / U 0), -(U 1 / U 0)]] i j := rfl

private lemma lit31_diff_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p : E} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun q ↦ f q * g q) p := hf.mul hg

private lemma lit31_fd_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p v : E} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    fderiv ℝ (fun q ↦ f q * g q) p v = fderiv ℝ f p v * g p + f p * fderiv ℝ g p v := by
  rw [fderiv_fun_mul hf hg]; simp [add_comm, mul_comm]

private lemma lit31_fd_coord_div_zero {U : Fin 5 → ℝ} (hU : U 0 ≠ 0) (m n j : Fin 5) :
    fderiv ℝ (fun V : Fin 5 → ℝ ↦ (V m * V n) / V 0) U (Pi.single j 1) =
      (if m = j then U n / U 0 else 0) + (if n = j then U m / U 0 else 0) -
        (if (0 : Fin 5) = j then (U m / U 0) * (U n / U 0) else 0) := by
  have hm := (hasFDerivAt_apply (𝕜 := ℝ) m U).differentiableAt
  have hn := (hasFDerivAt_apply (𝕜 := ℝ) n U).differentiableAt
  have h0 := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 5) U).differentiableAt
  have heq : (fun V : Fin 5 → ℝ ↦ (V m * V n) / V 0) = fun V ↦ (V m * V n) * (V 0)⁻¹ := by
    ext V; exact div_eq_mul_inv _ _
  have hinv_fd : fderiv ℝ (fun V : Fin 5 → ℝ ↦ (V 0)⁻¹) U (Pi.single j 1) =
      -((U 0)⁻¹ * (Pi.single j (1 : ℝ) : Fin 5 → ℝ) 0 * (U 0)⁻¹) := by
    have h := (hasFDerivAt_inv' hU).comp U (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 5) U)
    change fderiv ℝ (Inv.inv ∘ fun V : Fin 5 → ℝ ↦ V 0) U (Pi.single j 1) = _
    rw [h.fderiv]; simp [ContinuousLinearMap.mulLeftRight_apply]
  rw [heq, lit31_fd_mul (lit31_diff_mul hm hn) (h0.fun_inv hU), lit31_fd_mul hm hn,
    (hasFDerivAt_apply (𝕜 := ℝ) m U).fderiv, (hasFDerivAt_apply (𝕜 := ℝ) n U).fderiv, hinv_fd]
  simp only [ContinuousLinearMap.proj_apply, Pi.single_apply, div_eq_mul_inv]
  split_ifs <;> ring

private lemma lit31_diff_coord_div {U : Fin 5 → ℝ} (hU : U 0 ≠ 0) (m n : Fin 5) :
    DifferentiableAt ℝ (fun V : Fin 5 → ℝ ↦ (V m * V n) / V 0) U := by
  have hm := (hasFDerivAt_apply (𝕜 := ℝ) m U).differentiableAt
  have hn := (hasFDerivAt_apply (𝕜 := ℝ) n U).differentiableAt
  have h0 := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 5) U).differentiableAt
  have heq : (fun V : Fin 5 → ℝ ↦ (V m * V n) / V 0) = fun V ↦ (V m * V n) * (V 0)⁻¹ := by
    ext V; exact div_eq_mul_inv _ _
  rw [heq]; exact lit31_diff_mul (lit31_diff_mul hm hn) (h0.fun_inv hU)

/-- Calculus bridge for `literalEq31QuasilinearMatrixX`: when `U 0 ≠ 0`, entry `(i, j)` equals
$\partial(\bm F_{\mathrm{lit}, i})/\partial U_j(\bm U) - Q_{5, i, j}(\bm U)$. -/
theorem literalEq31QuasilinearMatrixX_eq_fderiv_sub {g : ℝ} {U : Fin 5 → ℝ} (hU : U 0 ≠ 0)
    (i j : Fin 5) :
    literalEq31QuasilinearMatrixX g U i j =
      fderiv ℝ (fun V ↦ literalEq31PhysFluxX g V i) U (Pi.single j 1) - swmhdNonconsQ5 U i j := by
  have hi4 : i ≠ 4 → (fun V ↦ literalEq31PhysFluxX g V i) = fun V ↦ swmhdPhysFluxX g V i := by
    intro hi; fin_cases i <;> simp at hi ⊢ <;> rfl
  by_cases h4 : i = 4
  · subst h4
    have hev : (fun V ↦ literalEq31PhysFluxX g V 4) =ᶠ[nhds U]
        fun V ↦ (V 3 * V 2) / V 0 - (V 4 * V 1) / V 0 := by
      filter_upwards [(continuous_apply 0).continuousAt.eventually_ne hU] with V hV
      simp [literalEq31PhysFluxX_def]; field_simp [hV]
    rw [hev.fderiv_eq, fderiv_fun_sub (lit31_diff_coord_div hU 3 2) (lit31_diff_coord_div hU 4 1)]
    change _ = (fderiv ℝ (fun V : Fin 5 → ℝ ↦ (V 3 * V 2) / V 0) U (Pi.single j 1) -
      fderiv ℝ (fun V : Fin 5 → ℝ ↦ (V 4 * V 1) / V 0) U (Pi.single j 1)) - _
    rw [lit31_fd_coord_div_zero hU 3 2 j, lit31_fd_coord_div_zero hU 4 1 j]
    fin_cases j <;> simp <;> ring
  · rw [hi4 h4, ← swmhdQuasilinearMatrixX_eq_fderiv_sub hU i j]
    fin_cases i <;> fin_cases j <;> simp at h4 ⊢

/-- Exact $5 \times 5$ characteristic determinant of `literalEq31QuasilinearMatrixX`:
$\det(\mu I - A_{\mathrm{lit}}) = (\mu - u)(\mu^2 - u^2 + a^2)\bigl((\mu - u)^2 -
(a^2 + g h)\bigr)$, which reduces to $\mu(\mu^2 + a^2)\bigl(\mu^2 - (a^2 + g h)\bigr)$ at
$u = 0$ and has no real Alfvén roots whenever $|u| < |a|$. -/
theorem literalEq31QuasilinearMatrixX_char_det (g : ℝ) (U : Fin 5 → ℝ) (μ : ℝ) :
    Matrix.det (μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) - literalEq31QuasilinearMatrixX g U) =
      (μ - U 1 / U 0) * (μ ^ 2 - (U 1 / U 0) ^ 2 + (U 3 / U 0) ^ 2) *
        ((μ - U 1 / U 0) ^ 2 - ((U 3 / U 0) ^ 2 + g * U 0)) := by
  let M := μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) - literalEq31QuasilinearMatrixX g U
  rw [Matrix.det_succ_row M 3, Fin.sum_univ_five]
  let N := M.submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove
  have hrow3 : ∀ j : Fin 5, j ≠ 3 → M 3 j = 0 := fun j hj ↦ by fin_cases j <;> simp_all [M]
  have h33 : M 3 3 = μ - U 1 / U 0 := by simp [M]
  rw [hrow3 0 (by decide), hrow3 1 (by decide), hrow3 2 (by decide), hrow3 4 (by decide), h33]
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  have hpow6 : ((-1 : ℝ) ^ ((3 : ℕ) + 3)) = 1 := by norm_num
  rw [show ((3 : Fin 5) : ℕ) = 3 from rfl, hpow6, one_mul]
  change (μ - U 1 / U 0) * N.det = _
  rw [Matrix.det_succ_row_zero N, Fin.sum_univ_four]
  have hN00 : N 0 0 = μ := by simp [N, M, Fin.succAbove]
  have hN01 : N 0 1 = -1 := by simp [N, M, Fin.succAbove]
  have hN02 : N 0 2 = 0 := by simp [N, M, Fin.succAbove]
  have hN03 : N 0 3 = 0 := by simp [N, M, Fin.succAbove]
  rw [hN00, hN01, hN02, hN03]; simp only [mul_zero, zero_mul, add_zero]
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  dsimp [N, M]; simp [Fin.succAbove, Matrix.one_apply]; ring

/-- Concrete smooth (`ContDiff ℝ 2`) positive-depth divergence-free traveling Alfvén wave with
$g = 1$, $h = 2$, $u = 1$, $v = 1 + (x - 2t)^2$, $a = 1$, $b = -v$ solving the repaired systems
(`IsClassicalGodunovPowellSWMHD`, `IsClassicalConservativeSWMHD`, and `IsClassicalVectorSWMHD`)
while refuting the literal Eq. (3.1) system `IsLiteralEq31SWMHD` at $p = (0, 1, 0)$ (where
the literal 5th LHS evaluates to $16 \ne 0$), together with loss of real Alfvén roots in
`literalEq31QuasilinearMatrixX` whenever $|u| < |a|$. -/
theorem exists_smooth_divFree_refuting_literal_eq31 :
    ∃ (g : ℝ) (h u v a b : (ℝ × ℝ × ℝ) → ℝ),
      0 < g ∧ ContDiff ℝ 2 h ∧ ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧
      ContDiff ℝ 2 a ∧ ContDiff ℝ 2 b ∧ (∀ p, 0 < h p) ∧
      (∀ p, fderiv ℝ (fun q ↦ h q * a q) p (0, 1, 0) +
        fderiv ℝ (fun q ↦ h q * b q) p (0, 0, 1) = 0) ∧
      IsClassicalGodunovPowellSWMHD g h u v a b ∧
      IsClassicalConservativeSWMHD g h u v a b ∧
      IsClassicalVectorSWMHD g (swmhdAugmentedField h u v a b) ∧
      ¬ IsLiteralEq31SWMHD g h u v a b ∧
      ∀ (U : Fin 5 → ℝ) (μ : ℝ), |U 1 / U 0| < |U 3 / U 0| →
        μ ^ 2 - (U 1 / U 0) ^ 2 + (U 3 / U 0) ^ 2 ≠ 0 := by
  let h : (ℝ × ℝ × ℝ) → ℝ := fun _ ↦ 2
  let u : (ℝ × ℝ × ℝ) → ℝ := fun _ ↦ 1
  let v : (ℝ × ℝ × ℝ) → ℝ := fun p ↦ 1 + (p.2.1 - 2 * p.1) ^ 2
  let a : (ℝ × ℝ × ℝ) → ℝ := fun _ ↦ 1
  let b : (ℝ × ℝ × ℝ) → ℝ := fun p ↦ -(1 + (p.2.1 - 2 * p.1) ^ 2)
  have hv_cd : ContDiff ℝ 2 v := by fun_prop
  have hv_fd : ∀ p w : ℝ × ℝ × ℝ,
      fderiv ℝ v p w = 2 * (p.2.1 - 2 * p.1) * (w.2.1 - 2 * w.1) := fun p w ↦ by
    have hx : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
      hasFDerivAt_fst.comp p hasFDerivAt_snd
    have ht : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ 2 * q.1)
        ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
      hasFDerivAt_fst.const_mul 2
    have hlin := hx.sub ht
    have hv' := (hasFDerivAt_const (1 : ℝ) p).add (hlin.pow 2)
    change (fderiv ℝ ((fun _ ↦ (1 : ℝ)) +
      fun q ↦ ((fun r : ℝ × ℝ × ℝ ↦ r.2.1) - fun r : ℝ × ℝ × ℝ ↦ 2 * r.1) q ^ 2) p) w = _
    rw [hv'.fderiv]
    simp
  have hdiv : ∀ p, fderiv ℝ (fun q ↦ h q * a q) p (0, 1, 0) +
      fderiv ℝ (fun q ↦ h q * b q) p (0, 0, 1) = 0 := fun p ↦ by
    have hha : (fun q ↦ h q * a q) = fun _ ↦ 2 := by ext q; simp [h, a]
    have hfd : DifferentiableAt ℝ (fun q ↦ h q * b q) p :=
      (contDiff_const.mul hv_cd.neg).differentiable (by norm_num) p
    have hy0 : fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ h q * b q) p (0, 0, 1) = 0 := by
      have hpath : HasDerivAt (fun s : ℝ ↦ (p.1, p.2.1, s)) (0, 0, 1) p.2.2 :=
        (hasDerivAt_const p.2.2 p.1).prodMk
          ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
      have hd := hfd.hasFDerivAt.comp_hasDerivAt p.2.2 hpath
      rw [show ((fun q ↦ h q * b q) ∘ fun s : ℝ ↦ (p.1, p.2.1, s)) =
          fun _ ↦ h (p.1, p.2.1, 0) * b (p.1, p.2.1, 0) from funext fun _ ↦ rfl] at hd
      exact hd.unique (hasDerivAt_const _ _)
    rw [hha, fderiv_const_apply, zero_apply, hy0, add_zero]
  have hcons : IsClassicalConservativeSWMHD 1 h u v a b := by
    rw [isClassicalConservativeSWMHD_iff]
    refine ⟨differentiable_const _, differentiable_const _, hv_cd.differentiable (by norm_num),
      differentiable_const _, hv_cd.neg.differentiable (by norm_num), fun p ↦ ?_⟩
    have hvd := hv_cd.differentiable (by norm_num) p
    have hvt : fderiv ℝ v p (1, 0, 0) = -4 * (p.2.1 - 2 * p.1) := by rw [hv_fd]; ring
    have hvx : fderiv ℝ v p (0, 1, 0) = 2 * (p.2.1 - 2 * p.1) := by rw [hv_fd]; ring
    have hvy : fderiv ℝ v p (0, 0, 1) = 0 := by rw [hv_fd]; ring
    have hsm : ∀ (c : ℝ) (dir : ℝ × ℝ × ℝ),
        fderiv ℝ (fun q ↦ c * v q) p dir = c * fderiv ℝ v p dir := fun c dir ↦ by
      rw [(hvd.hasFDerivAt.const_mul c).fderiv]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h1 : (fun q ↦ h q * u q) = fun _ ↦ 2 := by ext q; simp [h, u]
      have h2 : (fun q ↦ h q * v q) = fun q ↦ 2 * v q := rfl
      rw [h1, h2, hsm 2 (0, 0, 1), hvy]; simp [h]
    · have h1 : (fun q ↦ h q * u q) = fun _ ↦ 2 := by ext q; simp [h, u]
      have h2 : (fun q ↦ h q * u q ^ 2 + 1 / 2 * h q ^ 2 - h q * a q ^ 2) = fun _ ↦ 2 := by
        ext q; simp [h, u, a]; ring
      have h3 : (fun q ↦ h q * u q * v q - h q * a q * b q) = fun q ↦ 4 * v q := by
        ext q; simp [h, u, a, b, v]; ring
      rw [h1, h2, h3, hsm 4 (0, 0, 1), hvy]; simp
    · have h1 : (fun q ↦ h q * v q) = fun q ↦ 2 * v q := rfl
      have h2 : (fun q ↦ h q * u q * v q - h q * a q * b q) = fun q ↦ 4 * v q := by
        ext q; simp [h, u, a, b, v]; ring
      have h3 : (fun q ↦ h q * v q ^ 2 + 1 / 2 * h q ^ 2 - h q * b q ^ 2) = fun _ ↦ 2 := by
        ext q; simp [h, v, b]; ring
      rw [h1, h2, h3, hsm 2 (1, 0, 0), hsm 4 (0, 1, 0), hvt, hvx]; simp; ring
    · have h1 : (fun q ↦ h q * a q) = fun _ ↦ 2 := by ext q; simp [h, a]
      have h2 : (fun q ↦ h q * a q * v q - h q * b q * u q) = fun q ↦ 4 * v q := by
        ext q; simp [h, u, a, b, v]; ring
      rw [h1, h2, hsm 4 (0, 0, 1), hvy]; simp
    · have h1 : (fun q ↦ h q * b q) = fun q ↦ -2 * v q := by ext q; simp [h, b, v]; ring
      have h2 : (fun q ↦ h q * b q * u q - h q * a q * v q) = fun q ↦ -4 * v q := by
        ext q; simp [h, b, u, a, v]; ring
      rw [h1, h2, hsm (-2) (1, 0, 0), hsm (-4) (0, 1, 0), hvt, hvx]; ring
  have hgp := (isClassicalGodunovPowellSWMHD_iff_conservative_of_divFree hdiv).mpr hcons
  have hvec := (isClassicalVectorSWMHD_iff_godunovPowell contDiff_const contDiff_const hv_cd
    contDiff_const hv_cd.neg (fun _ ↦ zero_lt_two)).mpr hgp
  have hnot31 : ¬ IsLiteralEq31SWMHD 1 h u v a b := by
    intro hlit
    have h5 := (hlit.2.2.2.2.2 (0, 1, 0)).2.2.2.2
    have hvd := hv_cd.differentiable (by norm_num) (0, 1, 0)
    have hvt : fderiv ℝ v (0, 1, 0) (1, 0, 0) = -4 := by rw [hv_fd]; norm_num
    have hvx : fderiv ℝ v (0, 1, 0) (0, 1, 0) = 2 := by rw [hv_fd]; norm_num
    have hsm : ∀ (c : ℝ) (dir : ℝ × ℝ × ℝ),
        fderiv ℝ (fun q ↦ c * v q) (0, 1, 0) dir = c * fderiv ℝ v (0, 1, 0) dir := fun c dir ↦ by
      rw [(hvd.hasFDerivAt.const_mul c).fderiv]; rfl
    have h1 : (fun q ↦ h q * b q) = fun q ↦ -2 * v q := by ext q; simp [h, b, v]; ring
    have h2 : (fun q ↦ h q * a q * v q - h q * b q * u q) = fun q ↦ 4 * v q := by
      ext q; simp [h, a, b, u, v]; ring
    have hdiv0 := hdiv (0, 1, 0)
    rw [hdiv0, mul_zero, h1, h2, hsm (-2) (1, 0, 0), hsm 4 (0, 1, 0), hvt, hvx] at h5
    norm_num at h5
  refine ⟨1, h, u, v, a, b, zero_lt_one, contDiff_const, contDiff_const, hv_cd, contDiff_const,
    hv_cd.neg, fun _ ↦ zero_lt_two, hdiv, hgp, hcons, hvec, hnot31, fun U μ hlt ↦ ?_⟩
  have hsq : (U 1 / U 0) ^ 2 < (U 3 / U 0) ^ 2 := by
    rw [← sq_abs (U 1 / U 0), ← sq_abs (U 3 / U 0)]
    exact sq_lt_sq' (by linarith [abs_nonneg (U 1 / U 0)]) hlt
  have hpos : 0 < μ ^ 2 - (U 1 / U 0) ^ 2 + (U 3 / U 0) ^ 2 := by linarith [sq_nonneg μ]
  exact hpos.ne'

end Erratum3Eq31Signs

section Erratum4Line910Gravity

/-- Literal printed $x$-flux $\bm F_{\mathrm{lit}}$ in Equation (3.4) (`main.tex` line 910,
`arXiv:2212.02682v1`), containing the duplicated gravity factor $\frac{g}{2} g h^2$. -/
@[expose] def literalLine910FluxX (g uy : ℝ) (U : Fin 7 → ℝ) : Fin 7 → ℝ :=
  let u := swmhdVelU U; let v := swmhdVelV U; let a := swmhdMagA U; let b := swmhdMagB U
  ![U 1, U 0 * u ^ 2 + (g / 2) * g * U 0 ^ 2 - U 0 * a ^ 2, U 0 * u * v - U 0 * a * b,
    0, U 4 * u - U 3 * v, u * U 5 - U 4 * uy, u * U 6 + U 4 * uy]

theorem literalLine910FluxX_def (g uy : ℝ) (U : Fin 7 → ℝ) :
    literalLine910FluxX g uy U =
      let u := swmhdVelU U; let v := swmhdVelV U; let a := swmhdMagA U; let b := swmhdMagB U
      ![U 1, U 0 * u ^ 2 + (g / 2) * g * U 0 ^ 2 - U 0 * a ^ 2, U 0 * u * v - U 0 * a * b,
        0, U 4 * u - U 3 * v, u * U 5 - U 4 * uy, u * U 6 + U 4 * uy] := rfl

private lemma forall_fin5 {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i : Fin 5, P i := by
  intro i; fin_cases i <;> assumption

private lemma forall_fin7 {P : Fin 7 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) :
    ∀ i : Fin 7, P i := by
  intro i; fin_cases i <;> assumption

lemma literalLine910FluxX_eq_swmhdFluxX_sq (g uy : ℝ) (U : Fin 7 → ℝ) :
    literalLine910FluxX g uy U = swmhdFluxX (g ^ 2) uy U := by
  ext i; revert i; refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [literalLine910FluxX_def, swmhdFluxX_def]; rfl
  · simp only [literalLine910FluxX_def, swmhdFluxX_def, Matrix.cons_val]; ring
  · rw [literalLine910FluxX_def, swmhdFluxX_def]; rfl
  · rw [literalLine910FluxX_def, swmhdFluxX_def]; rfl
  · rw [literalLine910FluxX_def, swmhdFluxX_def]; rfl
  · rw [literalLine910FluxX_def, swmhdFluxX_def]; rfl
  · rw [literalLine910FluxX_def, swmhdFluxX_def]; rfl

/-- Literal 5-component $x$-flux $\bm F_{\mathrm{lit}, 1..5}$ from Eq. (3.4) line 910. -/
@[expose] def literalLine910PhysFluxX (g : ℝ) (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![U 1, U 0 * (U 1 / U 0) ^ 2 + (g / 2) * g * U 0 ^ 2 - U 0 * (U 3 / U 0) ^ 2,
    U 0 * (U 1 / U 0) * (U 2 / U 0) - U 0 * (U 3 / U 0) * (U 4 / U 0), 0,
    U 4 * (U 1 / U 0) - U 3 * (U 2 / U 0)]

theorem literalLine910PhysFluxX_def (g : ℝ) (U : Fin 5 → ℝ) :
    literalLine910PhysFluxX g U =
      ![U 1, U 0 * (U 1 / U 0) ^ 2 + (g / 2) * g * U 0 ^ 2 - U 0 * (U 3 / U 0) ^ 2,
        U 0 * (U 1 / U 0) * (U 2 / U 0) - U 0 * (U 3 / U 0) * (U 4 / U 0), 0,
        U 4 * (U 1 / U 0) - U 3 * (U 2 / U 0)] := rfl

lemma literalLine910PhysFluxX_eq_swmhdPhysFluxX_sq (g : ℝ) (U : Fin 5 → ℝ) :
    literalLine910PhysFluxX g U = swmhdPhysFluxX (g ^ 2) U := by
  ext i; revert i; refine forall_fin5 ?_ ?_ ?_ ?_ ?_
  · rw [literalLine910PhysFluxX_def, swmhdPhysFluxX_def]; rfl
  · simp only [literalLine910PhysFluxX_def, swmhdPhysFluxX_def, Matrix.cons_val]; ring
  · rw [literalLine910PhysFluxX_def, swmhdPhysFluxX_def]; rfl
  · rw [literalLine910PhysFluxX_def, swmhdPhysFluxX_def]; rfl
  · rw [literalLine910PhysFluxX_def, swmhdPhysFluxX_def]; rfl

/-- Exact $5 \times 5$ quasilinear matrix
$\frac{\partial \bm F_{\mathrm{lit}}}{\partial \bm U} - Q_5(\bm U)$ induced by
`literalLine910PhysFluxX`. -/
@[expose] def literalLine910QuasilinearMatrixX (g : ℝ) (U : Fin 5 → ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  swmhdQuasilinearMatrixX (g ^ 2) U

theorem literalLine910QuasilinearMatrixX_def (g : ℝ) (U : Fin 5 → ℝ) :
    literalLine910QuasilinearMatrixX g U = swmhdQuasilinearMatrixX (g ^ 2) U := rfl

/-- Calculus bridge for `literalLine910QuasilinearMatrixX`: when `U 0 ≠ 0`, entry `(i, j)` equals
$\partial(\bm F_{\mathrm{lit}, i})/\partial U_j(\bm U) - Q_{5, i, j}(\bm U)$. -/
theorem literalLine910QuasilinearMatrixX_eq_fderiv_sub {g : ℝ} {U : Fin 5 → ℝ} (hU : U 0 ≠ 0)
    (i j : Fin 5) :
    literalLine910QuasilinearMatrixX g U i j =
      fderiv ℝ (fun V ↦ literalLine910PhysFluxX g V i) U (Pi.single j 1) -
        swmhdNonconsQ5 U i j := by
  rw [literalLine910QuasilinearMatrixX_def,
    show (fun V ↦ literalLine910PhysFluxX g V i) = fun V ↦ swmhdPhysFluxX (g ^ 2) V i from
      funext fun V ↦ congrFun (literalLine910PhysFluxX_eq_swmhdPhysFluxX_sq g V) i]
  exact swmhdQuasilinearMatrixX_eq_fderiv_sub hU i j

/-- Exact $5 \times 5$ characteristic determinant of `literalLine910QuasilinearMatrixX`, shifting
the magnetogravity wave speed from $\sqrt{a^2 + g h}$ to $\sqrt{a^2 + g^2 h}$. -/
theorem literalLine910QuasilinearMatrixX_char_det (g : ℝ) (U : Fin 5 → ℝ) (μ : ℝ) :
    Matrix.det (μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) - literalLine910QuasilinearMatrixX g U) =
      (μ - U 1 / U 0) * ((μ - U 1 / U 0) ^ 2 - (U 3 / U 0) ^ 2) *
        ((μ - U 1 / U 0) ^ 2 - ((U 3 / U 0) ^ 2 + g ^ 2 * U 0)) :=
  swmhdQuasilinearMatrixX_char_det (g ^ 2) U μ

/-- Universal and concrete ($g = 9.81$, $h = 1$) refutation of the literal line 910 flux:
for every $g > 0$ with $g \ne 1$, every $h > 0$, and arbitrary $(u, v, a, b, u_y)$,
`literalLine910FluxX` disagrees with `swmhdFluxX`, breaks $90^\circ$ rotational symmetry with
`swmhdFluxY`, and yields nonzero characteristic determinant at $\mu = u + \sqrt{a^2 + g h}$. -/
theorem exists_flux_and_eigenvalue_mismatch_of_literal_line910 :
    (∀ (g : ℝ), 0 < g → g ≠ 1 → ∀ (h : ℝ), 0 < h → ∀ (u v a b uy : ℝ),
      let U : Fin 7 → ℝ := ![h, h * u, h * v, h * a, h * b, 0, 0]
      let U5 : Fin 5 → ℝ := ![h, h * u, h * v, h * a, h * b]
      let μ := u + Real.sqrt (a ^ 2 + g * h)
      literalLine910FluxX g uy U 1 ≠ swmhdFluxX g uy U 1 ∧
      literalLine910FluxX g uy U ≠ swmhdSwapXY (swmhdFluxY g uy (swmhdSwapXY U)) ∧
      Matrix.det (μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) -
        literalLine910QuasilinearMatrixX g U5) ≠ 0) ∧
    (let g : ℝ := 981 / 100
     let h : ℝ := 1
     let U : Fin 7 → ℝ := ![h, 0, 0, 0, 0, 0, 0]
     let U5 : Fin 5 → ℝ := ![h, 0, 0, 0, 0]
     literalLine910FluxX g 0 U 1 ≠ swmhdFluxX g 0 U 1 ∧
       Matrix.det (Real.sqrt (g * h) • (1 : Matrix (Fin 5) (Fin 5) ℝ) -
         literalLine910QuasilinearMatrixX g U5) ≠ 0) := by
  have huniv : ∀ (g : ℝ), 0 < g → g ≠ 1 → ∀ (h : ℝ), 0 < h → ∀ (u v a b uy : ℝ),
      let U : Fin 7 → ℝ := ![h, h * u, h * v, h * a, h * b, 0, 0]
      let U5 : Fin 5 → ℝ := ![h, h * u, h * v, h * a, h * b]
      let μ := u + Real.sqrt (a ^ 2 + g * h)
      literalLine910FluxX g uy U 1 ≠ swmhdFluxX g uy U 1 ∧
      literalLine910FluxX g uy U ≠ swmhdSwapXY (swmhdFluxY g uy (swmhdSwapXY U)) ∧
      Matrix.det (μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) -
        literalLine910QuasilinearMatrixX g U5) ≠ 0 := by
    intro g hg0 hg1 h hh0 u v a b uy U U5 μ
    have hdiff : literalLine910FluxX g uy U 1 - swmhdFluxX g uy U 1 =
        (g * (g - 1) / 2) * h ^ 2 := by
      simp only [literalLine910FluxX_def, swmhdFluxX_def, swmhdVelU_def, swmhdMagA_def, U,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hne1 : literalLine910FluxX g uy U 1 ≠ swmhdFluxX g uy U 1 := by
      intro heq
      have hz : (g * (g - 1) / 2) * h ^ 2 = 0 := by rw [← hdiff, heq, sub_self]
      rcases mul_eq_zero.mp hz with hgg | hh2
      · have : g * (g - 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with rfl | hg1'
        · exact hg0.ne' rfl
        · exact hg1 (sub_eq_zero.mp hg1')
      · exact hh0.ne' (sq_eq_zero_iff.mp hh2)
    have hnosym : literalLine910FluxX g uy U ≠ swmhdSwapXY (swmhdFluxY g uy (swmhdSwapXY U)) := by
      intro heq; rw [← swmhdFluxX_eq_swapXY] at heq; exact hne1 (congrFun heq 1)
    have hdet : Matrix.det (μ • (1 : Matrix (Fin 5) (Fin 5) ℝ) -
        literalLine910QuasilinearMatrixX g U5) ≠ 0 := by
      rw [literalLine910QuasilinearMatrixX_char_det]
      have hu5 : U5 1 / U5 0 = u := by simp [U5, mul_div_cancel_left₀ _ hh0.ne']
      have ha5 : U5 3 / U5 0 = a := by simp [U5, mul_div_cancel_left₀ _ hh0.ne']
      have hh5 : U5 0 = h := rfl
      rw [hu5, ha5, hh5]
      have hgh : 0 < g * h := mul_pos hg0 hh0
      have ha2 : 0 ≤ a ^ 2 + g * h := by positivity
      have hsq : Real.sqrt (a ^ 2 + g * h) ^ 2 = a ^ 2 + g * h := Real.sq_sqrt ha2
      have hf1 : μ - u ≠ 0 := by
        dsimp [μ]; rw [add_sub_cancel_left]
        exact (Real.sqrt_pos.mpr (by linarith [sq_nonneg a])).ne'
      have hf2 : (μ - u) ^ 2 - a ^ 2 ≠ 0 := by
        dsimp [μ]; rw [add_sub_cancel_left, hsq]; linarith
      have hf3 : (μ - u) ^ 2 - (a ^ 2 + g ^ 2 * h) ≠ 0 := by
        dsimp [μ]; rw [add_sub_cancel_left, hsq]
        have hfac : a ^ 2 + g * h - (a ^ 2 + g ^ 2 * h) = g * (1 - g) * h := by ring
        rw [hfac]
        exact mul_ne_zero (mul_ne_zero hg0.ne' (sub_ne_zero.mpr hg1.symm)) hh0.ne'
      exact mul_ne_zero (mul_ne_zero hf1 hf2) hf3
    exact ⟨hne1, hnosym, hdet⟩
  have hc := huniv (981 / 100) (by norm_num) (by norm_num) 1 (by norm_num) 0 0 0 0 0
  refine ⟨huniv, ?_, ?_⟩
  · simpa using hc.1
  · simpa using hc.2.2

end Erratum4Line910Gravity

end Papers.arxiv_2212_02682
