module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, Laurent Saloff-Coste,
   "On-diagonal asymptotics for heat kernels of a class of inhomogeneous partial differential
   operators", arXiv:2206.05865, https://arxiv.org/abs/2206.05865, DOI:
   https://doi.org/10.1016/j.jde.2023.03.011. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Microlocal.EllipticRegularity
public import PaperLib.Analysis.Microlocal.Pseudolocal
public import Papers.arxiv_2206_05865.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Section 6: Non-Hypoellipticity of the Dual Operator `Λ̃`

Formalizes the non-hypoellipticity portion of Proposition 6.1 and its proof from
Randles–Saloff-Coste (arXiv:2206.05865, Section 6.1):

- The dual symbol `P̃(η, ζ) = η² + (η - ζ²)⁴` (`widetildeP`) and its complexification
  (`widetildePComplex`).
- The fourth `ζ`-derivative identity `∂_ζ⁴ P̃(η, ζ) = 384 ζ⁴ - 1152 ζ²(η - ζ²) + 144(η - ζ²)²`
  (`iteratedDeriv_zeta_widetildeP`) and the Hörmander ratio limit
  `lim_{ζ → ∞} ∂_ζ⁴ P̃(ζ², ζ) / P̃(ζ², ζ) = 384` (`tendsto_iteratedDeriv_zeta_widetildeP_div`).
- The dual constant-coefficient differential operator
  `Λ̃ = -∂₁² + ∂₁⁴ + 4i ∂₁³ ∂₂² - 6 ∂₁² ∂₂⁴ - 4i ∂₁ ∂₂⁶ + ∂₂⁸` (`widetildeLambda`)
  instantiated via `Distribution.constDiffOp`.
- Proof of non-hypoellipticity `¬ Distribution.IsHypoellipticOp widetildeLambda`
  (`not_isHypoellipticOp_widetildeLambda`) via an explicit Weierstrass-lacunary null distribution
  whose complex frequencies satisfy `P̃_ℂ(η_k, ζ_k) = 0` with uniformly bounded imaginary parts.

## Main declarations

* `widetildeP`, `widetildePComplex`: dual symbol `P̃` on `ℝ × ℝ` and its complexification on
  `ℂ × ℂ`.
* `iteratedDeriv_zeta_widetildeP`, `tendsto_iteratedDeriv_zeta_widetildeP_div`: fourth
  `ζ`-derivative of `P̃` and its parabolic limit `384`.
* `widetildeLambdaOn`, `widetildeLambda`: the dual differential operator `Λ̃` on `𝓓'(Ω, ℂ)` and
  `𝓓'(ℝ², ℂ)` via `Distribution.constDiffOp`.
* `lacunaryEta`, `lacunaryZeta`, `lacunaryNullFun`, `lacunaryNullDist`: explicit
  Weierstrass-lacunary null solution to `Λ̃ T = 0` that is non-smooth at the base point.
* `not_isHypoellipticOp_widetildeLambdaOn`, `not_isHypoellipticOp_widetildeLambda`: proof that `Λ̃`
  is not hypoelliptic (`¬ Distribution.IsHypoellipticOp widetildeLambda`).

## Source correspondence

* `InHomOnDiagEst_ArXiv.tex` (arXiv:2206.05865):
  * Section 6.1 (lines 1745–1782): `widetildeP`, `widetildeLambda`, Proposition (non-hypoellipticity
    of `Λ̃`), and proof (`iteratedDeriv_zeta_widetildeP`,
    `tendsto_iteratedDeriv_zeta_widetildeP_div`).

## Formalization Notes

* `InHomOnDiagEst_ArXiv.tex:1771`: the displayed formula for `∂_ζ⁴ P̃(η, ζ)` prints
  `+ 144(ζ - ζ²)²` in the third term instead of `+ 144(η - ζ²)²`. The formalization proves the
  exact identity `iteratedDeriv_zeta_widetildeP` with `144 * (η - ζ ^ 2) ^ 2` and records the
  discrepancy witness `iteratedDeriv_zeta_widetildeP_source_erratum`.
-/

namespace Papers.arxiv_2206_05865

open Filter MeasureTheory Topology LineDeriv Set TopologicalSpace
open scoped Distributions Topology RealInnerProductSpace ContDiff

public section

/-! ### Dual Symbol `P̃` and Hörmander Derivative Ratio -/

section DualSymbol

/-- The dual symbol `P̃(η, ζ) = η² + (η - ζ²)⁴` on `ℝ × ℝ` from Section 6.1. -/
def widetildeP (ξ : ℝ × ℝ) : ℝ :=
  ξ.1 ^ 2 + (ξ.1 - ξ.2 ^ 2) ^ 4

/-- Definitional equation for `widetildeP`. -/
theorem widetildeP_def :
    widetildeP = fun ξ : ℝ × ℝ ↦ ξ.1 ^ 2 + (ξ.1 - ξ.2 ^ 2) ^ 4 := by rfl

/-- Evaluation of `widetildeP` on `(η, ζ)`. -/
@[simp]
theorem widetildeP_apply (η ζ : ℝ) :
    widetildeP (η, ζ) = η ^ 2 + (η - ζ ^ 2) ^ 4 := by rfl

/-- `widetildeP` is everywhere nonnegative on `ℝ × ℝ`. -/
theorem widetildeP_nonneg (ξ : ℝ × ℝ) : 0 ≤ widetildeP ξ := by
  rw [widetildeP_def]; positivity

/-- `widetildeP ξ = 0` if and only if `ξ = 0`. -/
theorem widetildeP_eq_zero_iff (ξ : ℝ × ℝ) : widetildeP ξ = 0 ↔ ξ = 0 := by
  rcases ξ with ⟨η, ζ⟩
  rw [widetildeP_apply, Prod.mk_eq_zero]
  constructor
  · intro h
    have hη : η = 0 := sq_eq_zero_iff.mp <| by
      nlinarith [sq_nonneg (η - ζ ^ 2), sq_nonneg ((η - ζ ^ 2) ^ 2)]
    subst hη
    have h4 : ((-ζ ^ 2) ^ 2) ^ 2 = 0 := by linear_combination h
    have hζ : ζ = 0 :=
      sq_eq_zero_iff.mp (neg_eq_zero.mp (sq_eq_zero_iff.mp (sq_eq_zero_iff.mp h4)))
    exact ⟨rfl, hζ⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- `widetildeP` is positive-definite on `ℝ × ℝ`. -/
theorem isPositiveDefinite_widetildeP : IsPositiveDefinite widetildeP := by
  rw [isPositiveDefinite_iff]
  exact ⟨widetildeP_nonneg, widetildeP_eq_zero_iff⟩

/-- `widetildeP` is continuous on `ℝ × ℝ`. -/
theorem continuous_widetildeP : Continuous widetildeP := by
  rw [widetildeP_def]; fun_prop

/-- Along the parabola `η = ζ²`, `P̃(ζ², ζ) = ζ⁴`. -/
theorem widetildeP_parabola (ζ : ℝ) : widetildeP (ζ ^ 2, ζ) = ζ ^ 4 := by
  simp [widetildeP_apply]; ring

/-- Complexification `P̃_ℂ(η, ζ) = η² + (η - ζ²)⁴` on `ℂ × ℂ` of the dual symbol `P̃`. -/
def widetildePComplex (ξ : ℂ × ℂ) : ℂ :=
  ξ.1 ^ 2 + (ξ.1 - ξ.2 ^ 2) ^ 4

/-- Definitional equation for `widetildePComplex`. -/
theorem widetildePComplex_def :
    widetildePComplex = fun ξ : ℂ × ℂ ↦ ξ.1 ^ 2 + (ξ.1 - ξ.2 ^ 2) ^ 4 := by rfl

/-- Evaluation of `widetildePComplex` on `(η, ζ)`. -/
@[simp]
theorem widetildePComplex_apply (η ζ : ℂ) :
    widetildePComplex (η, ζ) = η ^ 2 + (η - ζ ^ 2) ^ 4 := by rfl

/-- Compatibility between `widetildePComplex` and `widetildeP` on real inputs. -/
theorem widetildePComplex_ofReal (η ζ : ℝ) :
    widetildePComplex (η, ζ) = (widetildeP (η, ζ) : ℂ) := by
  simp only [widetildePComplex_apply, widetildeP_apply]; push_cast; ring

/-- Fourth `ζ`-partial derivative of `P̃`:
`∂_ζ⁴ P̃(η, ζ) = 384 ζ⁴ - 1152 ζ²(η - ζ²) + 144 (η - ζ²)²`
(correcting the source typo `144(ζ - ζ²)²` in the third term at `InHomOnDiagEst_ArXiv.tex:1771`). -/
theorem iteratedDeriv_zeta_widetildeP (η ζ : ℝ) :
    iteratedDeriv 4 (fun t : ℝ ↦ widetildeP (η, t)) ζ =
      384 * ζ ^ 4 - 1152 * ζ ^ 2 * (η - ζ ^ 2) + 144 * (η - ζ ^ 2) ^ 2 := by
  let g₀ : ℝ → ℝ := fun t ↦ η ^ 2 + (η - t ^ 2) ^ 4
  let g₁ : ℝ → ℝ := fun t ↦ -8 * t * (η - t ^ 2) ^ 3
  let g₂ : ℝ → ℝ := fun t ↦ -8 * (η - t ^ 2) ^ 3 + 48 * t ^ 2 * (η - t ^ 2) ^ 2
  let g₃ : ℝ → ℝ := fun t ↦ 144 * t * (η - t ^ 2) ^ 2 - 192 * t ^ 3 * (η - t ^ 2)
  let g₄ : ℝ → ℝ := fun t ↦
    384 * t ^ 4 - 1152 * t ^ 2 * (η - t ^ 2) + 144 * (η - t ^ 2) ^ 2
  have hu (t : ℝ) : HasDerivAt (fun x : ℝ ↦ η - x ^ 2) (-2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_sub η
  have hg₀ (t : ℝ) : HasDerivAt g₀ (g₁ t) t :=
    (((hu t).fun_pow 4).const_add (η ^ 2)).congr_deriv (by dsimp only [g₁]; ring)
  have hg₁ (t : ℝ) : HasDerivAt g₁ (g₂ t) t := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -8 * x) (-8) t := by
      simpa using (hasDerivAt_id t).const_mul (-8 : ℝ)
    exact (hlin.mul ((hu t).fun_pow 3)).congr_deriv (by dsimp only [g₂]; ring)
  have hg₂ (t : ℝ) : HasDerivAt g₂ (g₃ t) t := by
    have ht2 : HasDerivAt (fun x : ℝ ↦ 48 * x ^ 2) (96 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (48 : ℝ) using 1; ring
    exact ((((hu t).fun_pow 3).const_mul (-8 : ℝ)).add
      (ht2.mul ((hu t).fun_pow 2))).congr_deriv (by dsimp only [g₃]; ring)
  have hg₃ (t : ℝ) : HasDerivAt g₃ (g₄ t) t := by
    have ht1 : HasDerivAt (fun x : ℝ ↦ 144 * x) 144 t := by
      simpa using (hasDerivAt_id t).const_mul (144 : ℝ)
    have ht3 : HasDerivAt (fun x : ℝ ↦ 192 * x ^ 3) (576 * t ^ 2) t := by
      convert (hasDerivAt_pow 3 t).const_mul (192 : ℝ) using 1; ring
    exact ((ht1.mul ((hu t).fun_pow 2)).sub (ht3.mul (hu t))).congr_deriv
      (by dsimp only [g₄]; ring)
  have hfun : (fun t : ℝ ↦ widetildeP (η, t)) = g₀ := funext fun _ ↦ rfl
  rw [hfun, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero, funext fun t ↦ (hg₀ t).deriv, funext fun t ↦ (hg₁ t).deriv,
    funext fun t ↦ (hg₂ t).deriv, funext fun t ↦ (hg₃ t).deriv]

/-- Discrepancy witness for the typo `144(ζ - ζ²)²` at `InHomOnDiagEst_ArXiv.tex:1771`,
evaluated at `(η, ζ) = (0, 2)`. -/
theorem iteratedDeriv_zeta_widetildeP_source_erratum :
    iteratedDeriv 4 (fun t : ℝ ↦ widetildeP (0, t)) 2 ≠
      384 * (2 : ℝ) ^ 4 - 1152 * 2 ^ 2 * (0 - 2 ^ 2) + 144 * (2 - 2 ^ 2) ^ 2 := by
  rw [iteratedDeriv_zeta_widetildeP]; norm_num

/-- On the parabola `η = ζ²`, the Hörmander ratio `∂_ζ⁴ P̃(ζ², ζ) / P̃(ζ², ζ)` equals `384` for
all `ζ ≠ 0`. -/
theorem iteratedDeriv_zeta_widetildeP_parabola_div {ζ : ℝ} (hζ : ζ ≠ 0) :
    iteratedDeriv 4 (fun t : ℝ ↦ widetildeP (ζ ^ 2, t)) ζ / widetildeP (ζ ^ 2, ζ) = 384 := by
  rw [iteratedDeriv_zeta_widetildeP, widetildeP_parabola]
  simp only [sub_self, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  have hζ4 : ζ ^ 4 ≠ 0 := pow_ne_zero 4 hζ
  field_simp [hζ4]

/-- Limit of the Hörmander ratio along the parabola `η = ζ²`:
`lim_{ζ → ∞} ∂_ζ⁴ P̃(ζ², ζ) / P̃(ζ², ζ) = 384`. -/
theorem tendsto_iteratedDeriv_zeta_widetildeP_div :
    Tendsto
      (fun ζ : ℝ ↦
        iteratedDeriv 4 (fun t : ℝ ↦ widetildeP (ζ ^ 2, t)) ζ / widetildeP (ζ ^ 2, ζ))
      atTop (𝓝 384) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ζ hζ
  exact (iteratedDeriv_zeta_widetildeP_parabola_div (by linarith)).symm

/-- The limit of `∂_ζ⁴ P̃(ζ², ζ) / P̃(ζ², ζ)` as `ζ → ∞` is nonzero, witnessing failure of
Hörmander's hypoellipticity ratio condition along the parabola `η = ζ²`. -/
theorem not_tendsto_iteratedDeriv_zeta_widetildeP_div_zero :
    ¬ Tendsto
      (fun ζ : ℝ ↦
        iteratedDeriv 4 (fun t : ℝ ↦ widetildeP (ζ ^ 2, t)) ζ / widetildeP (ζ ^ 2, ζ))
      atTop (𝓝 0) := by
  intro h0
  have hne : (384 : ℝ) = 0 := tendsto_nhds_unique tendsto_iteratedDeriv_zeta_widetildeP_div h0
  norm_num at hne

end DualSymbol

/-! ### The Constant-Coefficient Operator `Λ̃` -/

section DualOperator

private noncomputable abbrev e0 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private noncomputable abbrev e1 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Derivative orders of the six monomial terms in `Λ̃`. -/
def widetildeOrder : Fin 6 → ℕ
  | 0 => 2 | 1 => 4 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 8

/-- Complex coefficients of the six monomial terms in
`Λ̃ = -∂₁² + ∂₁⁴ + 4i ∂₁³ ∂₂² - 6 ∂₁² ∂₂⁴ - 4i ∂₁ ∂₂⁶ + ∂₂⁸`. -/
def widetildeCoeff : Fin 6 → ℂ
  | 0 => -1 | 1 => 1 | 2 => 4 * Complex.I | 3 => -6 | 4 => -4 * Complex.I | 5 => 1

/-- Number of `∂_{x₁}` derivatives in each of the six monomial terms of `Λ̃`. -/
def widetildeX1Count : Fin 6 → ℕ
  | 0 => 2 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 0

/-- Direction tuple (`e₀` repeated `widetildeX1Count i` times, then `e₁`) for each term of `Λ̃`. -/
noncomputable def widetildeDirs (i : Fin 6) (j : Fin (widetildeOrder i)) :
    EuclideanSpace ℝ (Fin 2) :=
  if j.1 < widetildeX1Count i then e0 else e1

/-- All six monomial terms in `Λ̃` have order at most `8`. -/
theorem widetildeOrder_le_eight (i : Fin 6) : widetildeOrder i ≤ 8 := by fin_cases i <;> decide

/-- The dual differential operator
`Λ̃ = -∂₁² + ∂₁⁴ + 4i ∂₁³ ∂₂² - 6 ∂₁² ∂₂⁴ - 4i ∂₁ ∂₂⁶ + ∂₂⁸` on `𝓓'(Ω, ℂ)`. -/
noncomputable def widetildeLambdaOn {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (T : 𝓓'(Ω, ℂ)) : 𝓓'(Ω, ℂ) :=
  Distribution.constDiffOp Finset.univ widetildeDirs widetildeCoeff T

/-- Definitional equation for `widetildeLambdaOn`. -/
theorem widetildeLambdaOn_def {Ω : Opens (EuclideanSpace ℝ (Fin 2))} :
    widetildeLambdaOn (Ω := Ω) =
      Distribution.constDiffOp Finset.univ widetildeDirs widetildeCoeff := by rfl

/-- Evaluation of `widetildeLambdaOn` via `Distribution.constDiffOp`. -/
@[simp]
theorem widetildeLambdaOn_apply {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (T : 𝓓'(Ω, ℂ)) :
    widetildeLambdaOn T = Distribution.constDiffOp Finset.univ widetildeDirs widetildeCoeff T := by
  rfl

/-- The dual differential operator `Λ̃` on `𝓓'(ℝ², ℂ)` via `Distribution.constDiffOp`. -/
noncomputable def widetildeLambda (T : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ)) :
    𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ) :=
  widetildeLambdaOn T

/-- Definitional equation for `widetildeLambda`. -/
theorem widetildeLambda_def :
    widetildeLambda = Distribution.constDiffOp (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin 2))))
      Finset.univ widetildeDirs widetildeCoeff := by rfl

/-- Evaluation of `widetildeLambda` via `Distribution.constDiffOp`. -/
@[simp]
theorem widetildeLambda_apply (T : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ)) :
    widetildeLambda T = Distribution.constDiffOp Finset.univ widetildeDirs widetildeCoeff T := by
  rfl

private theorem sum_widetildeCoeff_prod_pair (α β : ℂ) :
    (∑ i : Fin 6, widetildeCoeff i *
      ∏ j : Fin (widetildeOrder i), (if j.1 < widetildeX1Count i then α else β)) =
      -(α ^ 2) + α ^ 4 + 4 * Complex.I * α ^ 3 * β ^ 2 - 6 * α ^ 2 * β ^ 4 -
        4 * Complex.I * α * β ^ 6 + β ^ 8 := by
  have h0 : widetildeCoeff 0 *
      ∏ j : Fin (widetildeOrder 0), (if j.1 < widetildeX1Count 0 then α else β) = -(α ^ 2) := by
    change (-1 : ℂ) * ∏ j : Fin 2, _ = _
    rw [Fin.prod_univ_two]; dsimp only [widetildeX1Count]; norm_num; ring
  have h1 : widetildeCoeff 1 *
      ∏ j : Fin (widetildeOrder 1), (if j.1 < widetildeX1Count 1 then α else β) = α ^ 4 := by
    change (1 : ℂ) * ∏ j : Fin 4, _ = _
    rw [Fin.prod_univ_four]; dsimp only [widetildeX1Count]; norm_num; ring
  have h2 : widetildeCoeff 2 * ∏ j : Fin (widetildeOrder 2),
      (if j.1 < widetildeX1Count 2 then α else β) = 4 * Complex.I * α ^ 3 * β ^ 2 := by
    change (4 * Complex.I) * ∏ j : Fin 5, _ = _
    rw [Fin.prod_univ_five]; dsimp only [widetildeX1Count]; norm_num; ring
  have h3 : widetildeCoeff 3 * ∏ j : Fin (widetildeOrder 3),
      (if j.1 < widetildeX1Count 3 then α else β) = -(6 * α ^ 2 * β ^ 4) := by
    change (-6 : ℂ) * ∏ j : Fin 6, _ = _
    rw [Fin.prod_univ_six]; dsimp only [widetildeX1Count]; norm_num; ring
  have h4 : widetildeCoeff 4 * ∏ j : Fin (widetildeOrder 4),
      (if j.1 < widetildeX1Count 4 then α else β) = -(4 * Complex.I * α * β ^ 6) := by
    change (-4 * Complex.I) * ∏ j : Fin 7, _ = _
    rw [Fin.prod_univ_seven]; dsimp only [widetildeX1Count]; norm_num; ring
  have h5 : widetildeCoeff 5 *
      ∏ j : Fin (widetildeOrder 5), (if j.1 < widetildeX1Count 5 then α else β) = β ^ 8 := by
    change (1 : ℂ) * ∏ j : Fin 8, _ = _
    rw [Fin.prod_univ_eight]; dsimp only [widetildeX1Count]; norm_num; ring
  rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]; ring

private theorem sum_widetildeCoeff_prod_imag (η ζ : ℂ) :
    (∑ i : Fin 6, widetildeCoeff i *
      ∏ j : Fin (widetildeOrder i),
        (if j.1 < widetildeX1Count i then Complex.I * η else Complex.I * ζ)) =
      widetildePComplex (η, ζ) := by
  rw [sum_widetildeCoeff_prod_pair, widetildePComplex_apply]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hI2]; norm_num
  have hI6 : Complex.I ^ 6 = -1 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hI2]; norm_num
  have hI8 : Complex.I ^ 8 = 1 := by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, hI2]; norm_num
  linear_combination -(η ^ 2) * hI2 + η ^ 4 * hI4 + 4 * η ^ 3 * ζ ^ 2 * hI6 -
    6 * η ^ 2 * ζ ^ 4 * hI6 - 4 * η * ζ ^ 6 * hI8 + ζ ^ 8 * hI8

/-- The full `Distribution.constDiffSymbol` of `Λ̃` at frequency `ξ : EuclideanSpace ℝ (Fin 2)`
equals `P̃_ℂ(2π ξ₀, 2π ξ₁)`. -/
theorem constDiffSymbol_widetildeLambda (ξ : EuclideanSpace ℝ (Fin 2)) :
    Distribution.constDiffSymbol Finset.univ widetildeDirs widetildeCoeff ξ =
      widetildePComplex (2 * Real.pi * ξ 0, 2 * Real.pi * ξ 1) := by
  rw [Distribution.constDiffSymbol_apply]
  have hterm (i : Fin 6) (j : Fin (widetildeOrder i)) :
      2 * (Real.pi : ℂ) * Complex.I * (⟪widetildeDirs i j, ξ⟫ : ℂ) =
        if j.1 < widetildeX1Count i then Complex.I * (2 * Real.pi * ξ 0 : ℂ)
        else Complex.I * (2 * Real.pi * ξ 1 : ℂ) := by
    dsimp only [widetildeDirs]
    split_ifs <;>
      [simp only [e0, EuclideanSpace.inner_single_left, one_mul, RCLike.conj_to_real];
       simp only [e1, EuclideanSpace.inner_single_left, one_mul, RCLike.conj_to_real]] <;> ring
  simp_rw [hterm]
  exact sum_widetildeCoeff_prod_imag _ _

/-- The order-`8` principal symbol of `Λ̃` is `(2πi ξ₁)⁸ = (2π ξ₁)⁸`. -/
theorem constDiffPrincipalSymbol_widetildeLambda (ξ : EuclideanSpace ℝ (Fin 2)) :
    Distribution.constDiffPrincipalSymbol 8 Finset.univ widetildeDirs widetildeCoeff ξ =
      (2 * Real.pi * ξ 1 : ℂ) ^ 8 := by
  rw [Distribution.constDiffPrincipalSymbol_apply]
  have hfilt : (Finset.univ.filter fun i : Fin 6 ↦ widetildeOrder i = 8) = {5} := by
    ext i; fin_cases i <;> decide
  have hdirs (j : Fin (widetildeOrder 5)) : widetildeDirs 5 j = e1 := by
    simp [widetildeDirs, widetildeX1Count]
  rw [hfilt, Finset.sum_singleton]; simp_rw [hdirs]
  change (1 : ℂ) * ∏ _j : Fin 8, (2 * (Real.pi : ℂ) * Complex.I * (⟪e1, ξ⟫ : ℂ)) = _
  rw [one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [e1, EuclideanSpace.inner_single_left, one_mul, RCLike.conj_to_real]
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (ξ 1 : ℂ)) =
      Complex.I * (2 * Real.pi * ξ 1 : ℂ) by push_cast; ring, mul_pow]
  have hI8 : Complex.I ^ 8 = 1 := by
    rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, Complex.I_sq]; norm_num
  rw [hI8, one_mul]

/-- `Λ̃` is not elliptic of order `8` (its principal symbol vanishes along `ξ₁ = 0`). -/
theorem not_isConstDiffElliptic_widetildeLambda :
    ¬ Distribution.IsConstDiffElliptic 8 Finset.univ widetildeDirs widetildeCoeff := by
  intro hell
  have he0_ne : e0 ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0; simp [e0] at this
  have hne := hell e0 he0_ne
  rw [constDiffPrincipalSymbol_widetildeLambda] at hne; simp [e0] at hne

/-- `Λ̃` is microlocal on `𝓓'(Ω, ℂ)` for every open `Ω ⊆ ℝ²`. -/
theorem isMicrolocalOp_widetildeLambdaOn {Ω : Opens (EuclideanSpace ℝ (Fin 2))} :
    Distribution.IsMicrolocalOp (widetildeLambdaOn (Ω := Ω)) :=
  Distribution.isMicrolocalOp_constDiffOp Finset.univ widetildeDirs widetildeCoeff

/-- `Λ̃` is pseudolocal on `𝓓'(Ω, ℂ)` for every open `Ω ⊆ ℝ²`. -/
theorem isPseudolocalOp_widetildeLambdaOn {Ω : Opens (EuclideanSpace ℝ (Fin 2))} :
    Distribution.IsPseudolocalOp (widetildeLambdaOn (Ω := Ω)) :=
  Distribution.isPseudolocalOp_constDiffOp Finset.univ widetildeDirs widetildeCoeff

/-- `Λ̃` is microlocal on `𝓓'(ℝ², ℂ)`. -/
theorem isMicrolocalOp_widetildeLambda :
    Distribution.IsMicrolocalOp widetildeLambda :=
  isMicrolocalOp_widetildeLambdaOn

/-- `Λ̃` is pseudolocal on `𝓓'(ℝ², ℂ)`. -/
theorem isPseudolocalOp_widetildeLambda :
    Distribution.IsPseudolocalOp widetildeLambda :=
  isPseudolocalOp_widetildeLambdaOn

end DualOperator

/-! ### Explicit Weierstrass-Lacunary Null Distribution and Non-Hypoellipticity -/

section NonHypoellipticity

/-- Lacunary real frequency `η_k = 2 · (2^{k+1})² = 2 · 4^{k+1}`. -/
def lacunaryEta (k : ℕ) : ℝ :=
  2 * ((2 : ℝ) ^ (k + 1)) ^ 2

private def lacunaryScale (k : ℕ) : ℝ := (2 : ℝ) ^ (k + 1)

private theorem two_le_lacunaryScale (k : ℕ) : 2 ≤ lacunaryScale k := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  calc (2 : ℝ) = 2 * 1 := by norm_num
    _ ≤ 2 * (2 : ℝ) ^ k := by gcongr
    _ = lacunaryScale k := by simp [lacunaryScale, pow_succ']

private theorem lacunaryScale_pos (k : ℕ) : 0 < lacunaryScale k :=
  lt_of_lt_of_le (by norm_num) (two_le_lacunaryScale k)

private noncomputable def lacunaryZetaRe (k : ℕ) : ℝ :=
  let r := lacunaryScale k; let x := 2 * r ^ 2 - r; let y := -r
  Real.sqrt ((Real.sqrt (x ^ 2 + y ^ 2) + x) / 2)

private noncomputable def lacunaryZetaIm (k : ℕ) : ℝ :=
  -lacunaryScale k / (2 * lacunaryZetaRe k)

/-- Explicit complex root `ζ_k` solving `ζ_k² = 2 (2^{k+1})² - (1 + i) 2^{k+1}`, chosen in the
right half-plane so that `P̃_ℂ(η_k, ζ_k) = 0` and `|Im ζ_k| ≤ 1 / 2`. -/
noncomputable def lacunaryZeta (k : ℕ) : ℂ :=
  ⟨lacunaryZetaRe k, lacunaryZetaIm k⟩

private theorem lacunaryZeta_re_ge (k : ℕ) : lacunaryScale k ≤ (lacunaryZeta k).re := by
  change lacunaryScale k ≤ lacunaryZetaRe k
  unfold lacunaryZetaRe
  set r := lacunaryScale k; set x := 2 * r ^ 2 - r; set y := -r
  set s := Real.sqrt (x ^ 2 + y ^ 2)
  have hr2 : 2 ≤ r := two_le_lacunaryScale k
  have hx : r ^ 2 ≤ x := by nlinarith
  have hsx : x ≤ s := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg y])
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Uniform bound `|Im ζ_k| ≤ 1 / 2` on the imaginary parts of the lacunary roots. -/
theorem abs_im_lacunaryZeta_le (k : ℕ) : |(lacunaryZeta k).im| ≤ 1 / 2 := by
  have ha_ge : lacunaryScale k ≤ lacunaryZetaRe k := lacunaryZeta_re_ge k
  have hr_pos : 0 < lacunaryScale k := lacunaryScale_pos k
  have ha_pos : 0 < lacunaryZetaRe k := lt_of_lt_of_le hr_pos ha_ge
  change |lacunaryZetaIm k| ≤ 1 / 2
  rw [lacunaryZetaIm, abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos hr_pos, abs_of_pos ha_pos, div_le_iff₀ (by positivity)]
  linarith

/-- Explicit square identity `ζ_k² = 2 (2^{k+1})² - 2^{k+1} - i · 2^{k+1}`. -/
theorem lacunaryZeta_sq (k : ℕ) :
    lacunaryZeta k ^ 2 =
      ⟨2 * ((2 : ℝ) ^ (k + 1)) ^ 2 - (2 : ℝ) ^ (k + 1), -((2 : ℝ) ^ (k + 1))⟩ := by
  have hr2 : 2 ≤ lacunaryScale k := two_le_lacunaryScale k
  have hr_pos : 0 < lacunaryScale k := lacunaryScale_pos k
  have ha_pos : 0 < lacunaryZetaRe k := lt_of_lt_of_le hr_pos (lacunaryZeta_re_ge k)
  set r := lacunaryScale k; set x := 2 * r ^ 2 - r; set y := -r
  set s := Real.sqrt (x ^ 2 + y ^ 2)
  have hx : r ^ 2 ≤ x := by nlinarith
  have hsx : x ≤ s := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg y])
  have hsx_pos : 0 < s + x := by nlinarith
  have hs_sq : s ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have ha_sq : lacunaryZetaRe k ^ 2 = (s + x) / 2 := Real.sq_sqrt (by linarith)
  have hb_def : lacunaryZetaIm k = y / (2 * lacunaryZetaRe k) := rfl
  apply Complex.ext
  · conv_lhs => rw [sq, Complex.mul_re]
    change lacunaryZetaRe k * lacunaryZetaRe k - lacunaryZetaIm k * lacunaryZetaIm k = x
    rw [hb_def]
    have hy2 : y ^ 2 = s ^ 2 - x ^ 2 := by linarith
    calc lacunaryZetaRe k * lacunaryZetaRe k -
          y / (2 * lacunaryZetaRe k) * (y / (2 * lacunaryZetaRe k))
        = lacunaryZetaRe k ^ 2 - y ^ 2 / (4 * lacunaryZetaRe k ^ 2) := by ring
      _ = (s + x) / 2 - (s ^ 2 - x ^ 2) / (4 * ((s + x) / 2)) := by rw [ha_sq, hy2]
      _ = x := by field_simp [hsx_pos.ne']; ring
  · conv_lhs => rw [sq, Complex.mul_im]
    change lacunaryZetaRe k * lacunaryZetaIm k + lacunaryZetaIm k * lacunaryZetaRe k = y
    rw [hb_def]; field_simp [ha_pos.ne']; ring

/-- Every pair `(η_k, ζ_k)` lies on the complex zero locus `P̃_ℂ(η_k, ζ_k) = 0`. -/
theorem widetildePComplex_lacunary (k : ℕ) :
    widetildePComplex ((lacunaryEta k : ℂ), lacunaryZeta k) = 0 := by
  rw [widetildePComplex_apply, lacunaryZeta_sq]; simp only [lacunaryEta]
  have hsub : ((2 * ((2 : ℝ) ^ (k + 1)) ^ 2 : ℝ) : ℂ) -
      ⟨2 * ((2 : ℝ) ^ (k + 1)) ^ 2 - (2 : ℝ) ^ (k + 1), -((2 : ℝ) ^ (k + 1))⟩ =
      ((lacunaryScale k : ℝ) : ℂ) * (1 + Complex.I) := by
    apply Complex.ext <;>
    · simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, Complex.I_re, Complex.I_im]
      dsimp only [lacunaryScale]; ring
  rw [hsub, mul_pow]
  have h1I : (1 + Complex.I) ^ 4 = (-4 : ℂ) := by
    calc (1 + Complex.I) ^ 4 = (1 + 2 * Complex.I + Complex.I ^ 2) ^ 2 := by ring
      _ = (2 * Complex.I) ^ 2 := by rw [Complex.I_sq]; ring
      _ = -4 := by rw [mul_pow, show (2 : ℂ) ^ 2 = 4 by norm_num, Complex.I_sq]; ring
  rw [h1I]; dsimp only [lacunaryScale]; push_cast; ring

/-- Complex phase functional `L_k(y) = i (η_k y₀ + ζ_k y₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def lacunaryPhase (k : ℕ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  ((Complex.I * (lacunaryEta k : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ e0))) +
    ((Complex.I * lacunaryZeta k) • (Complex.ofRealCLM.comp (innerSL ℝ e1)))

/-- Evaluation of `lacunaryPhase k` at `y : EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem lacunaryPhase_apply (k : ℕ) (y : EuclideanSpace ℝ (Fin 2)) :
    lacunaryPhase k y =
      Complex.I * ((lacunaryEta k : ℂ) * (y 0 : ℂ) + lacunaryZeta k * (y 1 : ℂ)) := by
  simp only [lacunaryPhase, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, e0, e1, EuclideanSpace.inner_single_left,
    one_mul, RCLike.conj_to_real, smul_eq_mul]
  ring

private theorem lacunaryPhase_e0 (k : ℕ) :
    lacunaryPhase k e0 = Complex.I * (lacunaryEta k : ℂ) := by simp [e0]

private theorem lacunaryPhase_e1 (k : ℕ) :
    lacunaryPhase k e1 = Complex.I * lacunaryZeta k := by simp [e1]

/-- `k`-th lacunary plane-wave summand centered at `x₀`:
`u_k(x) = 2^{-k} exp(i (η_k (x₁ - x₀₁) + ζ_k (x₂ - x₀₂)))`. -/
noncomputable def lacunaryTerm (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (2 : ℂ)⁻¹ ^ k * Complex.exp (lacunaryPhase k (x - x₀))

/-- Uniform bound on `‖lacunaryTerm x₀ k x‖` on `closedBall x₀ R`. -/
theorem norm_lacunaryTerm_le (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) {R : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall x₀ R) :
    ‖lacunaryTerm x₀ k x‖ ≤ (2 : ℝ)⁻¹ ^ k * Real.exp (R / 2) := by
  rw [lacunaryTerm, norm_mul, norm_pow, norm_inv, Complex.norm_ofNat, Complex.norm_exp,
    lacunaryPhase_apply]
  have hre : (Complex.I * ((lacunaryEta k : ℂ) * ((x - x₀) 0 : ℂ) +
      lacunaryZeta k * ((x - x₀) 1 : ℂ))).re = -(lacunaryZeta k).im * (x - x₀) 1 := by
    simp [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
  have hx1 : |(x - x₀) 1| ≤ R :=
    ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (x - x₀) 1)).trans <|
      (dist_eq_norm x x₀).symm.trans_le (Metric.mem_closedBall.1 hx)
  have him : -(lacunaryZeta k).im * (x - x₀) 1 ≤ R / 2 := by
    calc -(lacunaryZeta k).im * (x - x₀) 1
        ≤ |(lacunaryZeta k).im| * |(x - x₀) 1| := by
          rw [← abs_neg (lacunaryZeta k).im, ← abs_mul]; exact le_abs_self _
      _ ≤ (1 / 2) * R := mul_le_mul (abs_im_lacunaryZeta_le k) hx1 (abs_nonneg _) (by norm_num)
      _ = R / 2 := by ring
  rw [hre]; gcongr

private theorem summable_lacunaryTerm (x₀ x : EuclideanSpace ℝ (Fin 2)) :
    Summable (fun k : ℕ ↦ lacunaryTerm x₀ k x) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
    fun k ↦ norm_lacunaryTerm_le x₀ k (Metric.mem_closedBall.2 (by rw [dist_eq_norm]))

/-- Explicit Weierstrass-lacunary continuous function `F(x) = ∑_{k=0}^∞ u_k(x)` centered at
`x₀ : EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def lacunaryNullFun (x₀ x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑' k : ℕ, lacunaryTerm x₀ k x

/-- `lacunaryNullFun x₀` is continuous on all of `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_lacunaryNullFun (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Continuous (lacunaryNullFun x₀) := by
  rw [continuous_iff_continuousAt]; intro x
  set R : ℝ := ‖x - x₀‖ + 1
  have hxR : x ∈ Metric.ball x₀ R := by rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hs : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k * Real.exp (R / 2)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have htc (k : ℕ) : Continuous (lacunaryTerm x₀ k) := by
    change Continuous (fun y ↦ (2 : ℂ)⁻¹ ^ k * Complex.exp (lacunaryPhase k (y - x₀))); fun_prop
  exact (continuousOn_tsum (fun k ↦ (htc k).continuousOn) hs fun k y hy ↦
    norm_lacunaryTerm_le x₀ k (Metric.ball_subset_closedBall hy)).continuousAt
    (Metric.isOpen_ball.mem_nhds hxR)

/-- The regular distribution on `Ω` defined by `lacunaryNullFun x₀`. -/
noncomputable def lacunaryNullDist {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (x₀ : EuclideanSpace ℝ (Fin 2)) : 𝓓'(Ω, ℂ) :=
  Distribution.ofFun Ω (lacunaryNullFun x₀) volume ⊤

private theorem lineDerivOp_ofFun_cexp_phase {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) (a : ℂ) (x₀ v : EuclideanSpace ℝ (Fin 2)) :
    ∂_{v} (Distribution.ofFun Ω (fun x ↦ a * Complex.exp (L (x - x₀))) volume ⊤) =
      L v • Distribution.ofFun Ω (fun x ↦ a * Complex.exp (L (x - x₀))) volume ⊤ := by
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ a * Complex.exp (L (x - x₀))
  have hL (x : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt (fun y ↦ L (y - x₀)) L x := by
    have h := L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)
    rwa [ContinuousLinearMap.comp_id] at h
  have hf_diff : Differentiable ℝ f := fun x ↦ ((hL x).cexp.const_mul a).differentiableAt
  have hf_deriv (x : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ f x v = L v * f x := by
    have h1 := ((hL x).cexp.const_mul a).fderiv
    change fderiv ℝ f x = a • (Complex.exp (L (x - x₀)) • L) at h1
    rw [h1, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    change a * (Complex.exp (L (x - x₀)) * L v) = L v * (a * Complex.exp (L (x - x₀)))
    ring
  have hf_cont : Continuous f := by change Continuous (fun x ↦ _); fun_prop
  have hloc : LocallyIntegrableOn f Ω volume := hf_cont.locallyIntegrable.locallyIntegrableOn _
  ext φ
  rw [Distribution.lineDerivOp_apply_apply, map_neg, Distribution.ofFun_apply hloc]
  change -∫ x, (∂_{v} φ) x • f x = (L v • Distribution.ofFun Ω f volume ⊤) φ
  rw [smul_apply, Distribution.ofFun_apply hloc]
  have h1 : Integrable (fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x v • f x) volume := by
    have h1' := (∂_{v} φ).integrable_smul hloc
    simp_rw [TestFunction.lineDerivOp_apply_eq_fderiv] at h1'; exact h1'
  have h2 : Integrable (fun x ↦ φ x • fderiv ℝ f x v) volume :=
    φ.integrable_smul (((hf_cont.const_mul (L v)).congr (fun x ↦
      (hf_deriv x).symm)).locallyIntegrable.locallyIntegrableOn _)
  have h3 : Integrable (fun x ↦ φ x • f x) volume := φ.integrable_smul hloc
  have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) (g := f) (v := v) h1 h2 h3
    (fun x _ ↦ φ.contDiff.differentiable (by simp) x) (fun x _ ↦ hf_diff x)
  have hlhs : (fun x ↦ (∂_{v} φ) x • f x) =
      fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x v • f x :=
    funext fun x ↦ by rw [TestFunction.lineDerivOp_apply_eq_fderiv]
  rw [hlhs, ← hibp, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  simp_rw [hf_deriv x, Complex.real_smul, smul_eq_mul]; ring

private theorem lineDerivOp_smul_complex {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (c : ℂ) (v : EuclideanSpace ℝ (Fin 2)) (T : 𝓓'(Ω, ℂ)) :
    ∂_{v} (c • T) = c • ∂_{v} T := by
  ext φ; simp only [Distribution.lineDerivOp_apply_apply, smul_apply]

private theorem iteratedLineDerivOp_ofFun_cexp_phase {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) (a : ℂ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∀ {n : ℕ} (m : Fin n → EuclideanSpace ℝ (Fin 2)),
      ∂^{m} (Distribution.ofFun Ω (fun x ↦ a * Complex.exp (L (x - x₀))) volume ⊤) =
        (∏ j : Fin n, L (m j)) •
          Distribution.ofFun Ω (fun x ↦ a * Complex.exp (L (x - x₀))) volume ⊤
  | 0, _ => by rw [iteratedLineDerivOp_fin_zero, Fin.prod_univ_zero, one_smul]
  | n + 1, m => by
    rw [iteratedLineDerivOp_succ_left, iteratedLineDerivOp_ofFun_cexp_phase L a x₀ (Fin.tail m),
      lineDerivOp_smul_complex, lineDerivOp_ofFun_cexp_phase, smul_smul, Fin.prod_univ_succ,
      mul_comm]
    rfl

private theorem iteratedLineDerivOp_lacunaryTerm_pairing {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) {n : ℕ} (m : Fin n → EuclideanSpace ℝ (Fin 2))
    (φ : 𝓓(Ω, ℝ)) :
    (-1 : ℂ) ^ n * ∫ x, (∂^{m ∘ Fin.rev} φ) x • lacunaryTerm x₀ k x =
      (∏ j : Fin n, lacunaryPhase k (m j)) * ∫ x, φ x • lacunaryTerm x₀ k x := by
  have hterm_eq : (fun x ↦ (2 : ℂ)⁻¹ ^ k * Complex.exp (lacunaryPhase k (x - x₀))) =
      lacunaryTerm x₀ k := rfl
  have hcont : Continuous (lacunaryTerm x₀ k) := by rw [← hterm_eq]; fun_prop
  have hloc : LocallyIntegrableOn (lacunaryTerm x₀ k) Ω volume :=
    hcont.locallyIntegrable.locallyIntegrableOn _
  have hdist := iteratedLineDerivOp_ofFun_cexp_phase (Ω := Ω) (lacunaryPhase k) ((2 : ℂ)⁻¹ ^ k)
    x₀ m
  rw [hterm_eq] at hdist
  have heval := congrArg (fun T : 𝓓'(Ω, ℂ) ↦ T φ) hdist
  rw [Distribution.iteratedLineDerivOp_apply_apply, smul_apply,
    Distribution.ofFun_apply hloc, Distribution.ofFun_apply hloc] at heval
  simpa only [Complex.real_smul, smul_eq_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one] using heval

private theorem sum_lacunaryTerm_pairing_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (φ : 𝓓(Ω, ℝ)) :
    ∑ i : Fin 6, widetildeCoeff i * (-1 : ℂ) ^ widetildeOrder i *
      ∫ x, (∂^{widetildeDirs i ∘ Fin.rev} φ) x • lacunaryTerm x₀ k x = 0 := by
  have hterm (i : Fin 6) : widetildeCoeff i * (-1 : ℂ) ^ widetildeOrder i *
      ∫ x, (∂^{widetildeDirs i ∘ Fin.rev} φ) x • lacunaryTerm x₀ k x =
      (widetildeCoeff i * ∏ j : Fin (widetildeOrder i), lacunaryPhase k (widetildeDirs i j)) *
        ∫ x, φ x • lacunaryTerm x₀ k x := by
    rw [mul_assoc, iteratedLineDerivOp_lacunaryTerm_pairing]; ring
  simp_rw [hterm, ← Finset.sum_mul]
  have hdir (i : Fin 6) (j : Fin (widetildeOrder i)) :
      lacunaryPhase k (widetildeDirs i j) =
        if j.1 < widetildeX1Count i then Complex.I * (lacunaryEta k : ℂ)
        else Complex.I * lacunaryZeta k := by
    dsimp only [widetildeDirs]; split_ifs <;> [exact lacunaryPhase_e0 k; exact lacunaryPhase_e1 k]
  have hsym : (∑ i : Fin 6, widetildeCoeff i *
      ∏ j : Fin (widetildeOrder i), lacunaryPhase k (widetildeDirs i j)) = 0 := by
    simp_rw [hdir]; rw [sum_widetildeCoeff_prod_imag, widetildePComplex_lacunary k]
  rw [hsym, zero_mul]

/-- The explicit Weierstrass-lacunary distribution satisfies `Λ̃ T = 0` on `Ω`. -/
theorem widetildeLambdaOn_lacunaryNullDist {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    widetildeLambdaOn (lacunaryNullDist (Ω := Ω) x₀) = 0 := by
  have hloc : LocallyIntegrableOn (lacunaryNullFun x₀) Ω volume :=
    (continuous_lacunaryNullFun x₀).locallyIntegrable.locallyIntegrableOn _
  have htc (k : ℕ) : Continuous (lacunaryTerm x₀ k) := by
    change Continuous (fun x ↦ (2 : ℂ)⁻¹ ^ k * Complex.exp (lacunaryPhase k (x - x₀))); fun_prop
  ext φ
  rw [widetildeLambdaOn_apply, Distribution.constDiffOp_apply, zero_apply]
  have hsum_apply :
      (∑ i : Fin 6, widetildeCoeff i •
        ∂^{widetildeDirs i} (lacunaryNullDist (Ω := Ω) x₀)) φ =
      ∑ i : Fin 6, widetildeCoeff i * (-1 : ℂ) ^ widetildeOrder i *
        ∫ x, (∂^{widetildeDirs i ∘ Fin.rev} φ) x • lacunaryNullFun x₀ x := by
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      Distribution.iteratedLineDerivOp_apply_apply, lacunaryNullDist,
      Distribution.ofFun_apply hloc, smul_eq_mul, Complex.real_smul, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, mul_assoc]
  rw [hsum_apply]
  let S : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ := fun N x ↦ ∑ k ∈ Finset.range N, lacunaryTerm x₀ k x
  have hS_zero (N : ℕ) :
      (∑ i : Fin 6, widetildeCoeff i * (-1 : ℂ) ^ widetildeOrder i *
        ∫ x, (∂^{widetildeDirs i ∘ Fin.rev} φ) x • S N x) = 0 := by
    have hsplit (i : Fin 6) :
        ∫ x, (∂^{widetildeDirs i ∘ Fin.rev} φ) x • S N x =
          ∑ k ∈ Finset.range N, ∫ x, (∂^{widetildeDirs i ∘ Fin.rev} φ) x • lacunaryTerm x₀ k x := by
      simp_rw [S, Finset.smul_sum]
      exact MeasureTheory.integral_finsetSum (Finset.range N) fun k _ ↦
        (∂^{widetildeDirs i ∘ Fin.rev} φ).integrable_smul
          ((htc k).locallyIntegrable.locallyIntegrableOn _)
    simp_rw [hsplit, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ ↦ sum_lacunaryTerm_pairing_zero x₀ k φ
  have hlim_i (i : Fin 6) :
      Tendsto (fun N : ℕ ↦ ∫ x, (∂^{widetildeDirs i ∘ Fin.rev} φ) x • S N x) atTop
        (𝓝 (∫ x, (∂^{widetildeDirs i ∘ Fin.rev} φ) x • lacunaryNullFun x₀ x)) := by
    let ψ : 𝓓(Ω, ℝ) := ∂^{widetildeDirs i ∘ Fin.rev} φ
    obtain ⟨R, hR⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall x₀
    let bound : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖ψ x‖ * (2 * Real.exp (R / 2))
    refine tendsto_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_
    · exact fun N ↦
        (ψ.continuous.smul (continuous_finsetSum _ fun k _ ↦ htc k)).aestronglyMeasurable
    · exact (ψ.continuous.norm.mul_const _).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.norm.mul_right
    · refine fun N ↦ Eventually.of_forall fun x ↦ ?_
      rw [norm_smul]
      by_cases hx : x ∈ tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
      · have hgeom : ∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ k ≤ 2 :=
          (sum_le_hasSum (Finset.range N) (fun _ _ ↦ by positivity)
            (hasSum_geometric_of_lt_one (by norm_num) (by norm_num))).trans_eq (by norm_num)
        have hSN_le : ‖S N x‖ ≤ 2 * Real.exp (R / 2) := calc
          ‖S N x‖ ≤ ∑ k ∈ Finset.range N, ‖lacunaryTerm x₀ k x‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ k * Real.exp (R / 2) :=
              Finset.sum_le_sum fun k _ ↦ norm_lacunaryTerm_le x₀ k (hR hx)
          _ = (∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ k) * Real.exp (R / 2) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ 2 * Real.exp (R / 2) := mul_le_mul_of_nonneg_right hgeom (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hSN_le (norm_nonneg _)
      · have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
        change ‖ψ x‖ * ‖S N x‖ ≤ ‖ψ x‖ * (2 * Real.exp (R / 2))
        simp [hψ0]
    · exact Eventually.of_forall fun x ↦
        Tendsto.const_smul (summable_lacunaryTerm x₀ x).hasSum.tendsto_sum_nat (ψ x)
  have hlim_sum := tendsto_finsetSum Finset.univ fun i _ ↦ (hlim_i i).const_mul
    (widetildeCoeff i * (-1 : ℂ) ^ widetildeOrder i)
  have hconst : (fun N : ℕ ↦ ∑ i : Fin 6, widetildeCoeff i * (-1 : ℂ) ^ widetildeOrder i *
      ∫ x, (∂^{widetildeDirs i ∘ Fin.rev} φ) x • S N x) = fun _ ↦ 0 := funext hS_zero
  rw [hconst] at hlim_sum
  exact tendsto_nhds_unique hlim_sum tendsto_const_nhds

/-- `lacunaryNullDist 0` is in the kernel of `widetildeLambda`. -/
theorem widetildeLambda_lacunaryNullDist : widetildeLambda (lacunaryNullDist 0) = 0 :=
  widetildeLambdaOn_lacunaryNullDist 0

private theorem re_lacunaryNullFun_sub_line_ge (x₀ : EuclideanSpace ℝ (Fin 2)) (N : ℕ) :
    2 * (2 : ℝ)⁻¹ ^ N ≤
      (lacunaryNullFun x₀ x₀ - lacunaryNullFun x₀ (x₀ + (Real.pi / lacunaryEta N) • e0)).re := by
  set t := Real.pi / lacunaryEta N
  have hη_pos : 0 < lacunaryEta N := by dsimp only [lacunaryEta]; positivity
  have hs_sub : Summable (fun k : ℕ ↦ lacunaryTerm x₀ k x₀ - lacunaryTerm x₀ k (x₀ + t • e0)) :=
    (summable_lacunaryTerm x₀ x₀).sub (summable_lacunaryTerm x₀ (x₀ + t • e0))
  have hdiff : (lacunaryNullFun x₀ x₀ - lacunaryNullFun x₀ (x₀ + t • e0)).re =
      ∑' k : ℕ, (lacunaryTerm x₀ k x₀ - lacunaryTerm x₀ k (x₀ + t • e0)).re := by
    rw [lacunaryNullFun, lacunaryNullFun,
      ← (summable_lacunaryTerm x₀ x₀).tsum_sub (summable_lacunaryTerm x₀ (x₀ + t • e0)),
      Complex.re_tsum hs_sub]
  have hterm_re (k : ℕ) : (lacunaryTerm x₀ k x₀ - lacunaryTerm x₀ k (x₀ + t • e0)).re =
      (2 : ℝ)⁻¹ ^ k * (1 - Real.cos (lacunaryEta k * t)) := by
    simp only [lacunaryTerm, sub_self, add_sub_cancel_left, map_zero, Complex.exp_zero, mul_one,
      map_smul, lacunaryPhase_e0, Complex.real_smul]
    have hpow : ((2 : ℂ)⁻¹ ^ k) = (((2 : ℝ)⁻¹ ^ k : ℝ) : ℂ) := by push_cast; rfl
    have hexp : (((2 : ℂ)⁻¹ ^ k) *
        Complex.exp ((t : ℂ) * (Complex.I * (lacunaryEta k : ℂ)))).re =
        (2 : ℝ)⁻¹ ^ k * Real.cos (lacunaryEta k * t) := by
      rw [hpow, show (t : ℂ) * (Complex.I * (lacunaryEta k : ℂ)) =
          ((lacunaryEta k * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [Complex.sub_re, hexp, hpow, Complex.ofReal_re]; ring
  rw [hdiff]; simp_rw [hterm_re]
  have hs_re : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k * (1 - Real.cos (lacunaryEta k * t))) := by
    rw [show (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k * (1 - Real.cos (lacunaryEta k * t))) =
        fun k ↦ (lacunaryTerm x₀ k x₀ - lacunaryTerm x₀ k (x₀ + t • e0)).re from
      funext fun k ↦ (hterm_re k).symm]
    exact Complex.reCLM.summable hs_sub
  have hle := Summable.le_tsum hs_re N fun k _ ↦
    mul_nonneg (by positivity) (sub_nonneg.2 (Real.cos_le_one _))
  have hN : (2 : ℝ)⁻¹ ^ N * (1 - Real.cos (lacunaryEta N * t)) = 2 * (2 : ℝ)⁻¹ ^ N := by
    dsimp only [t]; rw [mul_div_cancel₀ _ hη_pos.ne', Real.cos_pi]; ring
  linarith

/-- For any open set `Ω ⊆ ℝ²` and `x₀ ∈ Ω`, `x₀` lies in `singularSupport (lacunaryNullDist x₀)`. -/
theorem mem_singularSupport_lacunaryNullDist {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ Ω) :
    x₀ ∈ (lacunaryNullDist (Ω := Ω) x₀).singularSupport := by
  refine Distribution.mem_singularSupport_iff_not_isSmoothNear.2 ⟨hx₀, fun hs ↦ ?_⟩
  obtain ⟨U, hUo, hUΩ, hx₀U, g, hg_smooth, hg_rep⟩ := hs
  have hF_cont : Continuous (lacunaryNullFun x₀) := continuous_lacunaryNullFun x₀
  have hloc : LocallyIntegrableOn (lacunaryNullFun x₀) Ω volume :=
    hF_cont.locallyIntegrable.locallyIntegrableOn _
  have hdiff_loc : LocallyIntegrableOn (fun y ↦ lacunaryNullFun x₀ y - g y) U volume :=
    (hloc.mono_set hUΩ).sub (hg_smooth.continuousOn.locallyIntegrableOn hUo.measurableSet)
  have hae : ∀ᵐ y ∂(volume.restrict U), lacunaryNullFun x₀ y - g y = 0 :=
    (ae_restrict_iff' hUo.measurableSet).2 <|
      hUo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun ψ hψ hψc hψs ↦ by
        let φ : 𝓓(Ω, ℝ) := ⟨ψ, hψ, hψc, hψs.trans hUΩ⟩
        have h1 : (lacunaryNullDist (Ω := Ω) x₀) φ = ∫ y, φ y • lacunaryNullFun x₀ y :=
          Distribution.ofFun_apply hloc
        have h2 : (lacunaryNullDist (Ω := Ω) x₀) φ = ∫ y, φ y • g y := hg_rep φ hψs
        have hi1 : Integrable (fun y ↦ φ y • lacunaryNullFun x₀ y) volume := φ.integrable_smul hloc
        have hi2 : Integrable (fun y ↦ φ y • g y) volume :=
          TestFunction.integrable_smul (Ω := ⟨U, hUo⟩) ⟨ψ, hψ, hψc, hψs⟩
            (hg_smooth.continuousOn.locallyIntegrableOn hUo.measurableSet)
        have hsub : (fun y ↦ ψ y • (lacunaryNullFun x₀ y - g y)) =
            fun y ↦ φ y • lacunaryNullFun x₀ y - φ y • g y := funext fun y ↦ by simp [φ, smul_sub]
        rw [hsub, integral_sub hi1 hi2, ← h1, ← h2, sub_self]
  have hEqOn : EqOn (lacunaryNullFun x₀) g U := fun y hy ↦ sub_eq_zero.1 <|
    Measure.eqOn_open_of_ae_eq hae hUo
      ((hF_cont.continuousOn.mono (subset_univ U)).sub hg_smooth.continuousOn) continuousOn_const hy
  have hgd : DifferentiableAt ℝ g x₀ :=
    (hg_smooth.differentiableOn (by simp) x₀ hx₀U).differentiableAt (hUo.mem_nhds hx₀U)
  let γ : ℝ → ℂ := fun t ↦ g (x₀ + t • e0)
  let v : ℂ := fderiv ℝ g x₀ e0
  have hv : HasDerivAt γ v 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • e0) e0 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e0 |>.const_add x₀
    have hgd0 : HasFDerivAt g (fderiv ℝ g x₀) (x₀ + (0 : ℝ) • e0) := by
      rw [zero_smul, add_zero]; exact hgd.hasFDerivAt
    exact hgd0.comp_hasDerivAt 0 hline
  have hv_tend : Tendsto (fun t : ℝ ↦ (γ t - γ 0) / (t : ℂ)) (𝓝[≠] 0) (𝓝 v) := by
    rw [hasDerivAt_iff_tendsto_slope] at hv
    refine hv.congr fun t ↦ ?_
    simp [slope, vsub_eq_sub, Complex.real_smul, div_eq_inv_mul]
  have hsmall := hv_tend.eventually (Metric.ball_mem_nhds v one_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hsmall
  obtain ⟨δ, hδ_pos, hδ⟩ := hsmall
  obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.1 hUo x₀ hx₀U
  have hN_exists : ∃ N : ℕ, Real.pi / lacunaryEta N < min δ r ∧
      ‖v‖ + 1 < 16 / Real.pi * (2 : ℝ) ^ N := by
    have hpow : Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ (N + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_add_atTop_nat 1)
    have hη_tend : Tendsto lacunaryEta atTop atTop := by
      have hsq : Tendsto (fun N : ℕ ↦ ((2 : ℝ) ^ (N + 1)) ^ 2) atTop atTop := by
        simp_rw [sq]; exact hpow.atTop_mul_atTop₀ hpow
      exact hsq.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    exact (((tendsto_const_nhds.div_atTop hη_tend).eventually
        (gt_mem_nhds (lt_min hδ_pos hr_pos))).and
      (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
        (by positivity)).eventually (eventually_gt_atTop (‖v‖ + 1)))).exists
  obtain ⟨N, hN_small, hN_large⟩ := hN_exists
  set t := Real.pi / lacunaryEta N
  have ht_pos : 0 < t := div_pos Real.pi_pos (by dsimp only [lacunaryEta]; positivity)
  have hmemU : x₀ + t • e0 ∈ U := hrU <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le, show ‖e0‖ = 1 by simp [e0], mul_one]
    exact lt_of_lt_of_le hN_small (min_le_right _ _)
  have hbound : ‖(γ t - γ 0) / (t : ℂ)‖ ≤ ‖v‖ + 1 := by
    have hmem := hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_lt_of_le hN_small (min_le_left _ _)) ht_pos.ne'
    rw [dist_eq_norm] at hmem; linarith [norm_sub_norm_le ((γ t - γ 0) / (t : ℂ)) v]
  have hlower : 16 / Real.pi * (2 : ℝ) ^ N ≤ ‖(γ t - γ 0) / (t : ℂ)‖ := by
    have hγt : γ t = lacunaryNullFun x₀ (x₀ + t • e0) := (hEqOn hmemU).symm
    have hγ0 : γ 0 = lacunaryNullFun x₀ x₀ := by simpa [γ] using (hEqOn hx₀U).symm
    rw [hγt, hγ0, norm_div, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have h1 := (re_lacunaryNullFun_sub_line_ge x₀ N).trans <|
      (Complex.re_le_norm _).trans_eq (norm_sub_rev _ _)
    have hdiv : (2 * (2 : ℝ)⁻¹ ^ N) / t = 16 / Real.pi * (2 : ℝ) ^ N := by
      have hη_eq : lacunaryEta N = 8 * (2 : ℝ) ^ N * (2 : ℝ) ^ N := by
        dsimp only [lacunaryEta]; rw [pow_succ']; ring
      dsimp only [t]; rw [hη_eq, inv_pow]
      have h2N_ne : (2 : ℝ) ^ N ≠ 0 := by positivity
      field_simp [h2N_ne, Real.pi_ne_zero]; norm_num
    rw [← hdiv]; exact div_le_div_of_nonneg_right h1 ht_pos.le
  linarith

/-- For every nonempty open set `Ω ⊆ ℝ²`, `widetildeLambdaOn` is not hypoelliptic. -/
theorem not_isHypoellipticOp_widetildeLambdaOn {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ Ω) :
    ¬ Distribution.IsHypoellipticOp (widetildeLambdaOn (Ω := Ω)) := by
  intro hhypo
  have hmem := hhypo (lacunaryNullDist (Ω := Ω) x₀) (mem_singularSupport_lacunaryNullDist hx₀)
  rw [widetildeLambdaOn_lacunaryNullDist x₀, Distribution.singularSupport_zero] at hmem
  exact Set.notMem_empty _ hmem

/-- `Λ̃` is not hypoelliptic on `𝓓'(ℝ², ℂ)` (`¬ Distribution.IsHypoellipticOp widetildeLambda`),
witnessed by the Weierstrass-lacunary null distribution `lacunaryNullDist 0`. -/
theorem not_isHypoellipticOp_widetildeLambda :
    ¬ Distribution.IsHypoellipticOp widetildeLambda :=
  not_isHypoellipticOp_widetildeLambdaOn
    (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))) (x₀ := 0) trivial

end NonHypoellipticity

end

end Papers.arxiv_2206_05865
