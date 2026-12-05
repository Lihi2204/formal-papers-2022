module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando V. Ravelo, Pedro S. Peixoto,
   Martin Schreiber, "An explicit exponential time integrator based on Faber polynomials and its
   application to seismic wave modelling", arXiv:2211.00084, https://arxiv.org/abs/2211.00084.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.FaberSeries
public import PaperLib.NumericalAnalysis.Approximation.FaberEllipse
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normal

/-!
# Faber Polynomial Matrix Exponential Approximation & Error Bounds (Section 2.2)

Formalization of Section 2.2 of Ravelo, Peixoto, and Schreiber (`arXiv:2211.00084`), verified
under standard Lean axioms using `PaperLib.NumericalAnalysis.Approximation.FaberEllipse` and
`PaperLib.Analysis.Complex.FaberSeries`.

## Source correspondence (`manuscript_Faber_polynomials.tex`, ll. 160–311)

* `\label{eq_faber_pol_0}`, `\label{eq_faber_pol}` (Eqs. 4–6): `faberEllipseGamma`,
  `faberCoeffC0`, `faberCoeffC1`, `faberCoeffC1_eq_focalSq`, `faberMatrix`,
  `faberMatrix_eq_aeval`, `faberMatrix_eq_chebyshevT`, `faberMatrix_root_eq_zero`.
* `\label{eq_faber_sum}`, `\label{eq_intro_faber_coeff}` (Eqs. 7–8):
  `faberExpCoeff`, `faberExpCoeff_eq_integral`, `faberExpPartialSum`, `faberExpMatrixSum`,
  `faberExpMatrixSum_eq_sum`, `ellipseSupNorm`,
  `exists_mem_closedFaberEllipse_norm_eq_ellipseSupNorm`.
* `\label{eq_maximal_convergence}`: `norm_faberExpCoeff_le_of_one_lt`,
  `tendsto_ellipseSupNorm_exp_sub_faberPartialSum_root`, `bestPolyApproxError`,
  `limsup_faber_root_eq_limsup_bestPoly_root`, `tendsto_l2_opNorm_exp_sub_faberExpMatrixSum_root`.
* `\label{intro_ss}`, `\label{eq_error_1}` (ll. 243), `\label{eq_error_2}` (ll. 215–221, 263),
  Section 2.2.2 (`\label{sec_conics}`, ll. 289–310):
  `spectrum_inv_smul_subset_closedFaberEllipse_div`, `faberScalingSquaring_error_le`,
  `faberMatrixSum_error_le_of_diagonalizable`, `cond2_unitary_eq_one`,
  `faberMatrixSum_error_le_of_isStarNormal`, `ellipseSupNorm_faberEllipsePoly`,
  `ellipseSupNorm_exp_sub_faberExpPartialSum_le_bound_FA`, `faberMatrixSum_error_bound_FA`,
  `exists_faberExpPartialSum_ellipseSupNorm_le`, `bergamaschiVianelloBound`,
  `faberExpCoeff_circle`, `unitCircle_order_one_lt_bergamaschiVianello`,
  `faberMatrixSum_error_bound_FA_lt_bergamaschiVianello`, `closedFaberEllipse_mono`,
  `closedFaberEllipse_subset_circle_of_cap`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Polynomial Set Topology
open scoped Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2211_00084

/-! ### 1. Paper Parameters & Matrix Faber Recurrence -/

section ParametersAndMatrixFaber

/-- Logarithmic capacity $\gamma = (a + b) / 2$, reusing `Complex.faberCapacity`. -/
noncomputable def faberEllipseGamma (a b : ℝ) : ℝ := Complex.faberCapacity a b
/-- Definitional unfolding of `faberEllipseGamma`. -/
theorem faberEllipseGamma_def (a b : ℝ) : faberEllipseGamma a b = Complex.faberCapacity a b := rfl
/-- Evaluation formula for `faberEllipseGamma`. -/
@[simp, grind =] theorem faberEllipseGamma_apply (a b : ℝ) :
    faberEllipseGamma a b = Complex.faberCapacity a b := rfl

/-- Normalized center shift $c_0 = d / \gamma$, reusing `Complex.faberC0`. -/
noncomputable def faberCoeffC0 (d a b : ℝ) : ℝ := Complex.faberC0 d a b
/-- Definitional unfolding of `faberCoeffC0`. -/
theorem faberCoeffC0_def (d a b : ℝ) : faberCoeffC0 d a b = Complex.faberC0 d a b := rfl
/-- Evaluation formula for `faberCoeffC0`. -/
@[simp, grind =] theorem faberCoeffC0_apply (d a b : ℝ) :
    faberCoeffC0 d a b = Complex.faberC0 d a b := rfl

/-- Normalized eccentricity $c_1 = (a^2 - b^2) / (4\gamma^2)$, reusing `Complex.faberC1`. -/
noncomputable def faberCoeffC1 (a b : ℝ) : ℝ := Complex.faberC1 a b
/-- Definitional unfolding of `faberCoeffC1`. -/
theorem faberCoeffC1_def (a b : ℝ) : faberCoeffC1 a b = Complex.faberC1 a b := rfl
/-- Evaluation formula for `faberCoeffC1`. -/
@[simp, grind =] theorem faberCoeffC1_apply (a b : ℝ) :
    faberCoeffC1 a b = Complex.faberC1 a b := rfl

/-- Focal-distance identity $c_1 = c_f^2 / (4\gamma^2)$ when $c_f^2 = a^2 - b^2$. -/
theorem faberCoeffC1_eq_focalSq (a b : ℝ) {cf : ℂ} (hcf : cf ^ 2 = ((a ^ 2 - b ^ 2 : ℝ) : ℂ)) :
    (Complex.faberC1 a b : ℂ) = cf ^ 2 / (4 * (Complex.faberCapacity a b : ℂ) ^ 2) := by
  rw [Complex.faberC1_def, hcf]; push_cast; rfl

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix Faber polynomial $\boldsymbol{F}_j(\boldsymbol{H})$ defined by the three-term
recurrence for ellipse parameters $(d, \gamma, c_1)$. -/
noncomputable def faberMatrix (d γ c₁ : ℝ) (H : Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => 1
  | 1 => (γ⁻¹ : ℂ) • H - ((d / γ : ℝ) : ℂ) • 1
  | 2 => let F₁ := (γ⁻¹ : ℂ) • H - ((d / γ : ℝ) : ℂ) • 1; F₁ * F₁ - ((2 * c₁ : ℝ) : ℂ) • 1
  | j + 3 => let F₁ := (γ⁻¹ : ℂ) • H - ((d / γ : ℝ) : ℂ) • 1
    F₁ * faberMatrix d γ c₁ H (j + 2) - (c₁ : ℂ) • faberMatrix d γ c₁ H (j + 1)

/-- Definitional recurrence for `faberMatrix`. -/
theorem faberMatrix_def (d γ c₁ : ℝ) (H : Matrix n n ℂ) (j : ℕ) :
    faberMatrix d γ c₁ H j = match j with
      | 0 => 1 | 1 => (γ⁻¹ : ℂ) • H - ((d / γ : ℝ) : ℂ) • 1
      | 2 => let F₁ := (γ⁻¹ : ℂ) • H - ((d / γ : ℝ) : ℂ) • 1; F₁ * F₁ - ((2 * c₁ : ℝ) : ℂ) • 1
      | k + 3 => let F₁ := (γ⁻¹ : ℂ) • H - ((d / γ : ℝ) : ℂ) • 1
        F₁ * faberMatrix d γ c₁ H (k + 2) - (c₁ : ℂ) • faberMatrix d γ c₁ H (k + 1) := by
  rcases j with _ | _ | _ | _ <;> rfl
/-- Base case $\boldsymbol{F}_0(\boldsymbol{H}) = \boldsymbol{I}$. -/
@[simp, grind =] theorem faberMatrix_zero (d γ c₁ : ℝ) (H : Matrix n n ℂ) :
    faberMatrix d γ c₁ H 0 = 1 := rfl
/-- Degree-1 case $\boldsymbol{F}_1(\boldsymbol{H}) = \gamma^{-1}\boldsymbol{H} - (d/\gamma)I$. -/
@[simp, grind =] theorem faberMatrix_one (d γ c₁ : ℝ) (H : Matrix n n ℂ) :
    faberMatrix d γ c₁ H 1 = (γ⁻¹ : ℂ) • H - ((d / γ : ℝ) : ℂ) • 1 := rfl
/-- Degree-2 matrix Faber polynomial $\boldsymbol{F}_2(\boldsymbol{H})$. -/
@[simp, grind =] theorem faberMatrix_two (d γ c₁ : ℝ) (H : Matrix n n ℂ) :
    faberMatrix d γ c₁ H 2 = ((γ⁻¹ : ℂ) • H - ((d / γ : ℝ) : ℂ) • 1) *
      ((γ⁻¹ : ℂ) • H - ((d / γ : ℝ) : ℂ) • 1) - ((2 * c₁ : ℝ) : ℂ) • 1 := rfl
/-- Three-term recurrence $\boldsymbol{F}_{j+3} = \boldsymbol{F}_1\boldsymbol{F}_{j+2} -
c_1\boldsymbol{F}_{j+1}$. -/
@[simp, grind =] theorem faberMatrix_add_three (d γ c₁ : ℝ) (H : Matrix n n ℂ) (j : ℕ) :
    faberMatrix d γ c₁ H (j + 3) = ((γ⁻¹ : ℂ) • H - ((d / γ : ℝ) : ℂ) • 1) *
      faberMatrix d γ c₁ H (j + 2) - (c₁ : ℂ) • faberMatrix d γ c₁ H (j + 1) := rfl

/-- `faberMatrix` agrees with `Polynomial.aeval H` on `Polynomial.faberEllipsePoly`. -/
theorem faberMatrix_eq_aeval (d γ c₁ : ℝ) (H : Matrix n n ℂ) (j : ℕ) :
    faberMatrix d γ c₁ H j = Polynomial.aeval H (Polynomial.faberEllipsePoly d γ c₁ j) := by
  have h1 : Polynomial.aeval H (Polynomial.faberEllipsePoly d γ c₁ 1) =
      (γ⁻¹ : ℂ) • H - ((d / γ : ℝ) : ℂ) • 1 := by
    rw [Polynomial.aeval_faberEllipsePoly_one, Algebra.algebraMap_eq_smul_one, smul_sub,
      smul_smul, ← algebraMap_smul ℂ γ⁻¹ H, ← algebraMap_smul ℂ (γ⁻¹ * d) (1 : Matrix n n ℂ)]
    simp [inv_mul_eq_div]
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | _ | k
    · simp
    · rw [faberMatrix_one, h1]
    · rw [faberMatrix_two, Polynomial.aeval_faberEllipsePoly_two, h1, pow_two,
        ← algebraMap_smul ℂ (2 * c₁) 1]; rfl
    · rw [faberMatrix_add_three, Polynomial.aeval_faberEllipsePoly_recurrence, h1,
        ih (k + 2) (by omega), ih (k + 1) (by omega), ← algebraMap_smul ℂ c₁]; rfl

/-- Chebyshev bridge for `faberMatrix` ($\gamma \neq 0$, $c_f \neq 0$). -/
theorem faberMatrix_eq_chebyshevT (d : ℝ) {γ : ℝ} (hγ : γ ≠ 0) {c₁ : ℝ} {c_f : ℂ}
    (hc_f : c_f ≠ 0) (hc₁ : (c₁ : ℂ) = c_f ^ 2 / (4 * (γ : ℂ) ^ 2)) (H : Matrix n n ℂ) {j : ℕ}
    (hj : 1 ≤ j) :
    faberMatrix d γ c₁ H j = (2 * (c_f / (2 * (γ : ℂ))) ^ j) • Polynomial.aeval
      (c_f⁻¹ • (H - (d : ℂ) • (1 : Matrix n n ℂ))) (Chebyshev.T ℂ (j : ℤ)) := by
  have hpoly : (Polynomial.faberEllipsePoly d γ c₁ j).map (algebraMap ℝ ℂ) =
      Polynomial.C (2 * (c_f / (2 * (γ : ℂ))) ^ j) * (Chebyshev.T ℂ (j : ℤ)).comp
        (Polynomial.C c_f⁻¹ * (Polynomial.X - Polynomial.C (d : ℂ))) := by
    apply Polynomial.funext; intro z
    rw [Polynomial.eval_map, ← Polynomial.aeval_def,
      Polynomial.aeval_faberEllipsePoly_eq_chebyshevT d hγ hc_f hc₁ z hj, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, inv_mul_eq_div]
  have harg : Polynomial.aeval H (Polynomial.C c_f⁻¹ * (Polynomial.X - Polynomial.C (d : ℂ))) =
      c_f⁻¹ • (H - (d : ℂ) • (1 : Matrix n n ℂ)) := by
    rw [Polynomial.aeval_mul, Polynomial.aeval_C, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one]
  have haeval := congrArg (Polynomial.aeval H) hpoly
  rw [Polynomial.aeval_map_algebraMap, ← faberMatrix_eq_aeval] at haeval
  rw [haeval, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_comp, harg,
    ← Algebra.smul_def]

/-- Chebyshev roots $r_k = d + c_f \cos\bigl(\frac{1 + 2 k}{2 j}\pi\bigr)$ annihilate
`faberMatrix d γ c₁ (r_k • 1) j`. -/
theorem faberMatrix_root_eq_zero (d : ℝ) {γ : ℝ} (hγ : γ ≠ 0) {c₁ : ℝ} {c_f : ℂ} (hc_f : c_f ≠ 0)
    (hc₁ : (c₁ : ℂ) = c_f ^ 2 / (4 * (γ : ℂ) ^ 2)) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    faberMatrix d γ c₁ (((d : ℂ) + c_f *
      (Real.cos ((1 + 2 * (k : ℝ)) * Real.pi / (2 * (j : ℝ))) : ℂ)) • (1 : Matrix n n ℂ)) j =
      0 := by
  rw [faberMatrix_eq_aeval, ← Polynomial.aeval_map_algebraMap (R := ℝ) ℂ,
    ← Algebra.algebraMap_eq_smul_one (R := ℂ) (A := Matrix n n ℂ),
    Polynomial.aeval_algebraMap_apply, Polynomial.aeval_map_algebraMap,
    Polynomial.aeval_faberEllipsePoly_root_eq_zero d hγ hc_f hc₁ hj k, map_zero]

end ParametersAndMatrixFaber

/-! ### 2. Faber Partial Sums, Integral Coefficients & Ellipse Norm -/

section FaberPartialSumsAndNorm

/-- Faber coefficients $a_j$ of $\exp$ on $(d, a, b)$, reusing `Complex.faberCoeff`. -/
noncomputable def faberExpCoeff (d a b : ℝ) (j : ℕ) : ℂ :=
  Complex.faberCoeff Complex.exp (Complex.ellipseExteriorMap d a b) 1 j
/-- Definitional unfolding of `faberExpCoeff`. -/
theorem faberExpCoeff_def (d a b : ℝ) (j : ℕ) :
    faberExpCoeff d a b j =
      Complex.faberCoeff Complex.exp (Complex.ellipseExteriorMap d a b) 1 j := rfl
/-- Evaluation formula for `faberExpCoeff`. -/
@[simp, grind =] theorem faberExpCoeff_apply (d a b : ℝ) (j : ℕ) :
    faberExpCoeff d a b j =
      Complex.faberCoeff Complex.exp (Complex.ellipseExteriorMap d a b) 1 j := rfl

/-- Trigonometric integral representation of `faberExpCoeff d a b j` over $[0, 1]$ when
$a + b \neq 0$ and $c_f^2 = a^2 - b^2$. -/
theorem faberExpCoeff_eq_integral (d : ℝ) {a b : ℝ} (hab : a + b ≠ 0) {cf : ℂ}
    (hcf : cf ^ 2 = ((a ^ 2 - b ^ 2 : ℝ) : ℂ)) (j : ℕ) :
    let γ : ℂ := (Complex.faberCapacity a b : ℂ)
    faberExpCoeff d a b j = ∫ θ in (0 : ℝ)..1, Complex.exp
        (((γ + cf ^ 2 / (4 * γ)) * (Real.cos (2 * Real.pi * θ) : ℂ) + (d : ℂ)) +
          Complex.I * ((γ - cf ^ 2 / (4 * γ)) * (Real.sin (2 * Real.pi * θ) : ℂ))) *
      Complex.exp (-Complex.I * (j : ℂ) * ((2 * Real.pi * θ : ℝ) : ℂ)) := by
  intro γ; have habC : (a : ℂ) + (b : ℂ) ≠ 0 := by exact_mod_cast hab
  have hγC : γ ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    rw [Complex.faberCapacity_def]; exact div_ne_zero hab two_ne_zero)
  have ha : γ + cf ^ 2 / (4 * γ) = (a : ℂ) := by
    dsimp only [γ]; rw [hcf, Complex.faberCapacity_def]; push_cast; field_simp [hγC, habC]; ring
  have hb : γ - cf ^ 2 / (4 * γ) = (b : ℂ) := by
    dsimp only [γ]; rw [hcf, Complex.faberCapacity_def]; push_cast; field_simp [hγC, habC]; ring
  rw [faberExpCoeff_def, Complex.faberCoeff_ellipseExteriorMap_eq_integral d hab Complex.exp j]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_; rw [ha, hb]; push_cast; congr 2; ring

/-- Degree-$\le m$ Faber partial sum $S_m(z) = \sum_{j=0}^m a_j F_j(z)$ for $\exp$. -/
noncomputable def faberExpPartialSum (d a b : ℝ) (m : ℕ) : ℂ[X] :=
  Complex.faberPartialSum (fun j ↦ (Polynomial.faberEllipsePoly d (Complex.faberCapacity a b)
    (Complex.faberC1 a b) j).map (algebraMap ℝ ℂ)) (faberExpCoeff d a b) m
/-- Definitional unfolding of `faberExpPartialSum`. -/
theorem faberExpPartialSum_def (d a b : ℝ) (m : ℕ) :
    faberExpPartialSum d a b m = Complex.faberPartialSum (fun j ↦ (Polynomial.faberEllipsePoly
      d (Complex.faberCapacity a b) (Complex.faberC1 a b) j).map (algebraMap ℝ ℂ))
      (faberExpCoeff d a b) m := rfl
/-- Degree bound `(faberExpPartialSum d a b m).natDegree ≤ m`. -/
theorem natDegree_faberExpPartialSum_le (d a b : ℝ) (m : ℕ) :
    (faberExpPartialSum d a b m).natDegree ≤ m :=
  Complex.natDegree_faberPartialSum_le (fun j ↦
    Polynomial.natDegree_map_le.trans (Polynomial.natDegree_faberEllipsePoly_le _ _ _ j))
    (faberExpCoeff d a b) m
/-- Pointwise evaluation of `faberExpPartialSum`. -/
theorem eval_faberExpPartialSum (d a b : ℝ) (m : ℕ) (z : ℂ) :
    (faberExpPartialSum d a b m).eval z = ∑ j ∈ Finset.range (m + 1), faberExpCoeff d a b j *
      Polynomial.aeval z (Polynomial.faberEllipsePoly d (Complex.faberCapacity a b)
        (Complex.faberC1 a b) j) := by
  rw [faberExpPartialSum_def, Complex.eval_faberPartialSum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.eval_map, ← Polynomial.aeval_def]

/-- Degree-$\le m$ matrix Faber partial sum $\boldsymbol{S}_m(\boldsymbol{H})$ approximating
$\exp(\boldsymbol{H})$ on the ellipse $(d, a, b)$. -/
noncomputable def faberExpMatrixSum {n : Type*} [Fintype n] [DecidableEq n] (d a b : ℝ) (m : ℕ)
    (H : Matrix n n ℂ) : Matrix n n ℂ := Polynomial.aeval H (faberExpPartialSum d a b m)
/-- Definitional unfolding of `faberExpMatrixSum`. -/
theorem faberExpMatrixSum_def {n : Type*} [Fintype n] [DecidableEq n] (d a b : ℝ) (m : ℕ)
    (H : Matrix n n ℂ) :
    faberExpMatrixSum d a b m H = Polynomial.aeval H (faberExpPartialSum d a b m) := rfl
/-- Expansion $\boldsymbol{S}_m(\boldsymbol{H}) =
\sum_{j=0}^m a_j \boldsymbol{F}_j(\boldsymbol{H})$ of `faberExpMatrixSum` in the matrix Faber
basis. -/
theorem faberExpMatrixSum_eq_sum {n : Type*} [Fintype n] [DecidableEq n] (d a b : ℝ) (m : ℕ)
    (H : Matrix n n ℂ) :
    faberExpMatrixSum d a b m H = ∑ j ∈ Finset.range (m + 1), faberExpCoeff d a b j •
      faberMatrix d (Complex.faberCapacity a b) (Complex.faberC1 a b) H j := by
  rw [faberExpMatrixSum_def, faberExpPartialSum_def, Complex.faberPartialSum_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_map_algebraMap, ← faberMatrix_eq_aeval,
    Algebra.smul_def]

/-- Uniform supremum norm $\|h\|_{\mathcal{E}} = \sup_{z \in \mathcal{E}} |h(z)|$ on
`Complex.closedFaberEllipse (d : ℂ) a b`. -/
noncomputable def ellipseSupNorm (d a b : ℝ) (h : ℂ → ℂ) : ℝ :=
  sSup ((fun z ↦ ‖h z‖) '' Complex.closedFaberEllipse (d : ℂ) a b)
/-- Definitional unfolding of `ellipseSupNorm`. -/
theorem ellipseSupNorm_def (d a b : ℝ) (h : ℂ → ℂ) :
    ellipseSupNorm d a b h =
      sSup ((fun z ↦ ‖h z‖) '' Complex.closedFaberEllipse (d : ℂ) a b) := rfl
/-- Evaluation formula for `ellipseSupNorm`. -/
@[simp, grind =] theorem ellipseSupNorm_apply (d a b : ℝ) (h : ℂ → ℂ) :
    ellipseSupNorm d a b h =
      sSup ((fun z ↦ ‖h z‖) '' Complex.closedFaberEllipse (d : ℂ) a b) := rfl
/-- Unconditional nonnegativity of `ellipseSupNorm`. -/
theorem ellipseSupNorm_nonneg (d a b : ℝ) (h : ℂ → ℂ) : 0 ≤ ellipseSupNorm d a b h :=
  Real.sSup_nonneg fun _ ⟨z, _, hz⟩ ↦ hz ▸ norm_nonneg (h z)
/-- Upper bound criterion for `ellipseSupNorm`. -/
theorem ellipseSupNorm_le {d a b M : ℝ} {h : ℂ → ℂ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ Complex.closedFaberEllipse (d : ℂ) a b, ‖h z‖ ≤ M) :
    ellipseSupNorm d a b h ≤ M := Real.sSup_le (fun _ ⟨z, hz, hzx⟩ ↦ hzx ▸ hM z hz) hM0
/-- Pointwise bound by `ellipseSupNorm` for functions continuous on the closed ellipse. -/
theorem norm_le_ellipseSupNorm {d a b : ℝ} (ha : 0 < a) (hb : 0 < b) {h : ℂ → ℂ}
    (hcont : ContinuousOn (fun z ↦ ‖h z‖) (Complex.closedFaberEllipse (d : ℂ) a b)) {z : ℂ}
    (hz : z ∈ Complex.closedFaberEllipse (d : ℂ) a b) : ‖h z‖ ≤ ellipseSupNorm d a b h :=
  le_csSup ((Complex.isCompact_closedFaberEllipse ha hb).bddAbove_image hcont) ⟨z, hz, rfl⟩
/-- Every function continuous on `Complex.closedFaberEllipse (d : ℂ) a b` ($a, b > 0$) attains
`ellipseSupNorm d a b h` at some point of the closed ellipse. -/
theorem exists_mem_closedFaberEllipse_norm_eq_ellipseSupNorm {d a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {h : ℂ → ℂ} (hcont : ContinuousOn h (Complex.closedFaberEllipse (d : ℂ) a b)) :
    ∃ z ∈ Complex.closedFaberEllipse (d : ℂ) a b, ‖h z‖ = ellipseSupNorm d a b h := by
  obtain ⟨z₀, hz₀, hmax⟩ := (Complex.isCompact_closedFaberEllipse ha hb).exists_isMaxOn
    ⟨(d : ℂ), Complex.center_mem_closedFaberEllipse (d : ℂ) a b⟩ hcont.norm
  exact ⟨z₀, hz₀, le_antisymm (norm_le_ellipseSupNorm ha hb hcont.norm hz₀)
    (ellipseSupNorm_le (norm_nonneg (h z₀)) fun _ hz ↦ hmax hz)⟩

end FaberPartialSumsAndNorm

/-! ### 3. Maximal Convergence of `exp` on Ellipses -/

section MaximalConvergence

/-- Cauchy–Laurent decay of `faberExpCoeff` at any radius $R > 1$ when $a, b > 0$. -/
theorem norm_faberExpCoeff_le_of_one_lt (d : ℝ) {a b R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hR : 1 < R) (j : ℕ) :
    ‖faberExpCoeff d a b j‖ ≤
      Real.exp (|d| + a * (R + R⁻¹) / 2 + b * (R + R⁻¹) / 2) / R ^ j := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hdiff : DifferentiableOn ℂ (Complex.exp ∘ Complex.ellipseExteriorMap d a b)
      (eball (0 : ℂ) (ENNReal.ofReal (R + 1)) \ closedBall (0 : ℂ) 0) := fun w hw ↦
    (Complex.differentiable_exp.differentiableAt.comp w
      (Complex.differentiableAt_ellipseExteriorMap d a b
        fun h0 ↦ hw.2 (by simp [h0]))).differentiableWithinAt
  have hser := hdiff.hasLaurentSeriesOnAnnulus le_rfl zero_lt_one
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  have hcl (r : ℝ) (hr : 0 ≤ r) :
      Complex.faberCoeff Complex.exp (Complex.ellipseExteriorMap d a b) r j =
        TauCeti.circleLaurentCoeff (Complex.exp ∘ Complex.ellipseExteriorMap d a b) 0 r j := by
    rw [Complex.faberCoeff_def, TauCeti.circleLaurentCoeff_def]
    simp only [smul_eq_mul, Function.comp_apply, sub_zero]; congr 1
    refine circleIntegral.integral_congr hr fun w _ ↦ ?_
    rw [show -((j : ℤ)) - 1 = -((j + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      div_eq_mul_inv, mul_comm]
  rw [faberExpCoeff_def, hcl 1 zero_le_one, ← hser.circleLaurentCoeff_eq hR0
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)) (j : ℤ),
    ← hcl R hR0.le]
  refine Complex.norm_faberCoeff_le hR0 (fun w hw ↦ ?_) j
  have hwn : ‖w‖ = R := by simpa [mem_sphere_zero_iff_norm] using hw
  have hγ : 0 < Complex.faberCapacity a b := Complex.faberCapacity_pos ha hb
  rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
  rw [Complex.ellipseExteriorMap_apply]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  have h2 : ‖(d : ℂ)‖ = |d| := by simp [Real.norm_eq_abs]
  have h3 : ‖(Complex.faberCapacity a b : ℂ) * w‖ = Complex.faberCapacity a b * R := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ.le, hwn]
  have h4 : ‖((Complex.faberC1 a b * Complex.faberCapacity a b : ℝ) : ℂ) * w⁻¹‖ ≤
      Complex.faberCapacity a b * R⁻¹ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hγ, hwn]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hγ.le (Complex.abs_faberC1_lt_one ha hb).le) (inv_nonneg.mpr hR0.le)
  rw [Complex.faberCapacity_def] at h3 h4 ⊢; linarith

private theorem ellipseSupNorm_exp_sub_faberPartialSum_le_geometric (d : ℝ) {a b R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hR : 1 < R) (m : ℕ) :
    ellipseSupNorm d a b (fun z ↦ Complex.exp z - (faberExpPartialSum d a b m).eval z) ≤
      (2 * Real.exp (|d| + a * (R + R⁻¹) / 2 + b * (R + R⁻¹) / 2) * R⁻¹ / (1 - R⁻¹)) *
        (R⁻¹) ^ m := by
  have hRinv0 : 0 ≤ R⁻¹ := inv_nonneg.mpr (zero_lt_one.trans hR).le
  have hRinv1 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  refine ellipseSupNorm_le (mul_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr hRinv1.le))
    (pow_nonneg hRinv0 m)) fun z hz ↦ ?_
  have hgeom := Complex.norm_sub_eval_faberPartialSum_le_geometric
    (Complex.hasUniformFaberSeries_exp_closedFaberEllipse d ha hb)
    (fun j _ hz' ↦ by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def]
      exact Polynomial.norm_aeval_faberEllipsePoly_le_two d ha hb j hz')
    hRinv0 hRinv1 (fun j ↦ by simpa only [← faberExpCoeff_def, div_eq_mul_inv, inv_pow] using
      norm_faberExpCoeff_le_of_one_lt d ha hb hR j) m hz
  change ‖Complex.exp z - (faberExpPartialSum d a b m).eval z‖ ≤
    2 * Real.exp (|d| + a * (R + R⁻¹) / 2 + b * (R + R⁻¹) / 2) * (R⁻¹) ^ (m + 1) / (1 - R⁻¹)
    at hgeom
  exact hgeom.trans_eq (by rw [pow_succ']; ring)

/-- Superlinear root convergence $\|e^{\cdot} - S_m(\cdot)\|_{\mathcal{E}}^{1/m} \to 0$. -/
theorem tendsto_ellipseSupNorm_exp_sub_faberPartialSum_root (d : ℝ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    Tendsto (fun m : ℕ ↦ (ellipseSupNorm d a b
      (fun z ↦ Complex.exp z - (faberExpPartialSum d a b m).eval z)) ^ (1 / (m : ℝ)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let R : ℝ := max 2 (4 / ε)
  have hR : 1 < R := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr hR0
  have h2Rinv : 2 * R⁻¹ < ε := (by rw [div_eq_mul_inv]; linarith : 2 * R⁻¹ < 4 / R).trans_le
    ((div_le_iff₀ hR0).mpr (by rw [mul_comm]; exact (div_le_iff₀ hε).mp (le_max_right _ _)))
  let C : ℝ := 2 * Real.exp (|d| + a * (R + R⁻¹) / 2 + b * (R + R⁻¹) / 2) * R⁻¹ / (1 - R⁻¹)
  have hC_pos : 0 < C := div_pos (by positivity) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hR))
  have hpow : Tendsto (fun m : ℕ ↦ C ^ (1 / (m : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow hC_pos.ne').tendsto.comp (tendsto_const_nhds.div_atTop
        tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0))
  obtain ⟨N, hN⟩ := ((hpow.eventually (ge_mem_nhds one_lt_two)).and
    (eventually_ge_atTop (1 : ℕ))).exists_forall_of_atTop
  refine ⟨N, fun m hm ↦ ?_⟩; obtain ⟨hCm, hm1⟩ := hN m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hE0 := ellipseSupNorm_nonneg d a b
    (fun z ↦ Complex.exp z - (faberExpPartialSum d a b m).eval z)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hE0 _)]
  refine (Real.rpow_le_rpow hE0
    (ellipseSupNorm_exp_sub_faberPartialSum_le_geometric d ha hb hR m) (by positivity)).trans_lt
    (lt_of_le_of_lt ?_ h2Rinv)
  rw [Real.mul_rpow hC_pos.le (pow_nonneg (inv_nonneg.mpr hR0.le) m), ← Real.rpow_natCast,
    ← Real.rpow_mul (inv_nonneg.mpr hR0.le), mul_one_div_cancel hm_pos.ne', Real.rpow_one]
  exact mul_le_mul_of_nonneg_right hCm (inv_nonneg.mpr hR0.le)

/-- Best uniform polynomial approximation error of degree $\le m$ on the closed ellipse. -/
noncomputable def bestPolyApproxError (d a b : ℝ) (m : ℕ) (f : ℂ → ℂ) : ℝ :=
  sInf { e : ℝ | ∃ p : ℂ[X], p.natDegree ≤ m ∧
    ∀ z ∈ Complex.closedFaberEllipse (d : ℂ) a b, ‖f z - p.eval z‖ ≤ e }
/-- Definitional unfolding of `bestPolyApproxError`. -/
theorem bestPolyApproxError_def (d a b : ℝ) (m : ℕ) (f : ℂ → ℂ) :
    bestPolyApproxError d a b m f = sInf { e : ℝ | ∃ p : ℂ[X], p.natDegree ≤ m ∧
      ∀ z ∈ Complex.closedFaberEllipse (d : ℂ) a b, ‖f z - p.eval z‖ ≤ e } := rfl
/-- Evaluation formula for `bestPolyApproxError`. -/
@[simp, grind =] theorem bestPolyApproxError_apply (d a b : ℝ) (m : ℕ) (f : ℂ → ℂ) :
    bestPolyApproxError d a b m f = sInf { e : ℝ | ∃ p : ℂ[X], p.natDegree ≤ m ∧
      ∀ z ∈ Complex.closedFaberEllipse (d : ℂ) a b, ‖f z - p.eval z‖ ≤ e } := rfl
/-- Unconditional nonnegativity of `bestPolyApproxError`. -/
theorem bestPolyApproxError_nonneg (d a b : ℝ) (m : ℕ) (f : ℂ → ℂ) :
    0 ≤ bestPolyApproxError d a b m f :=
  Real.sInf_nonneg fun _ ⟨_, _, hp⟩ ↦
    (norm_nonneg _).trans (hp (d : ℂ) (Complex.center_mem_closedFaberEllipse (d : ℂ) a b))
/-- Every polynomial `p` of degree `≤ m` bounds `bestPolyApproxError` above. -/
theorem bestPolyApproxError_le_ellipseSupNorm {d a b : ℝ} (ha : 0 < a) (hb : 0 < b) {m : ℕ}
    {f : ℂ → ℂ} (hf : ContinuousOn f (Complex.closedFaberEllipse (d : ℂ) a b)) {p : ℂ[X]}
    (hp : p.natDegree ≤ m) :
    bestPolyApproxError d a b m f ≤ ellipseSupNorm d a b (fun z ↦ f z - p.eval z) :=
  csInf_le ⟨0, fun _ ⟨_, _, hq⟩ ↦
    (norm_nonneg _).trans (hq (d : ℂ) (Complex.center_mem_closedFaberEllipse (d : ℂ) a b))⟩
    ⟨p, hp, fun _ hz ↦ norm_le_ellipseSupNorm ha hb (hf.sub p.continuousOn).norm hz⟩

/-- **Maximal convergence of Faber partial sums for $\exp$**: on
`Complex.closedFaberEllipse (d : ℂ) a b` ($a, b > 0$), the $m$-th root asymptotic errors of
`faberExpPartialSum` and `bestPolyApproxError` both have `limsup` equal to $0$ and hence
coincide. -/
theorem limsup_faber_root_eq_limsup_bestPoly_root (d : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.limsup (fun m : ℕ ↦ (ellipseSupNorm d a b
        (fun z ↦ Complex.exp z - (faberExpPartialSum d a b m).eval z)) ^ (1 / (m : ℝ)))
        atTop = 0 ∧
      Filter.limsup (fun m : ℕ ↦ (bestPolyApproxError d a b m Complex.exp) ^ (1 / (m : ℝ)))
        atTop = 0 ∧
      Filter.limsup (fun m : ℕ ↦ (ellipseSupNorm d a b
        (fun z ↦ Complex.exp z - (faberExpPartialSum d a b m).eval z)) ^ (1 / (m : ℝ)))
        atTop =
      Filter.limsup (fun m : ℕ ↦ (bestPolyApproxError d a b m Complex.exp) ^ (1 / (m : ℝ)))
        atTop := by
  have hbest : Tendsto (fun m : ℕ ↦ (bestPolyApproxError d a b m Complex.exp) ^ (1 / (m : ℝ)))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_ellipseSupNorm_exp_sub_faberPartialSum_root d ha hb)
      (Eventually.of_forall fun m ↦ Real.rpow_nonneg (bestPolyApproxError_nonneg _ _ _ _ _) _)
      ((eventually_ge_atTop (1 : ℕ)).mono fun m _ ↦ Real.rpow_le_rpow
        (bestPolyApproxError_nonneg _ _ _ _ _) (bestPolyApproxError_le_ellipseSupNorm ha hb
          Complex.continuous_exp.continuousOn (natDegree_faberExpPartialSum_le d a b m))
        (by positivity))
  have h1 := (tendsto_ellipseSupNorm_exp_sub_faberPartialSum_root d ha hb).limsup_eq
  exact ⟨h1, hbest.limsup_eq, h1.trans hbest.limsup_eq.symm⟩

/-- Root convergence of matrix Faber error for normal `H` with spectrum in the closed ellipse. -/
theorem tendsto_l2_opNorm_exp_sub_faberExpMatrixSum_root {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) [IsStarNormal H] {d a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hspec : spectrum ℂ H ⊆ Complex.closedFaberEllipse (d : ℂ) a b) :
    Tendsto (fun m : ℕ ↦ ‖NormedSpace.exp H - faberExpMatrixSum d a b m H‖ ^ (1 / (m : ℝ)))
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_ellipseSupNorm_exp_sub_faberPartialSum_root d ha hb)
    (Eventually.of_forall fun m ↦ Real.rpow_nonneg (norm_nonneg _) _)
    ((eventually_ge_atTop (1 : ℕ)).mono fun m _ ↦ Real.rpow_le_rpow (norm_nonneg _)
      (Matrix.l2_opNorm_exp_sub_aeval_le_of_isStarNormal_closedFaberEllipse H hspec
        (faberExpPartialSum d a b m) fun _ hz ↦ norm_le_ellipseSupNorm ha hb
          (Complex.continuous_exp.continuousOn.sub
            (faberExpPartialSum d a b m).continuousOn).norm hz) (by positivity))

end MaximalConvergence

/-! ### 4. Scaling & Squaring, Error Bounds & Conic Comparisons -/

section ScalingSquaringAndErrorBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Scaling by $s^{-1}$ ($s > 0$) maps $\sigma(H) \subseteq \mathcal{E}(d, a, b)$ into
$\sigma(s^{-1}H) \subseteq \mathcal{E}(d/s, a/s, b/s)$. -/
theorem spectrum_inv_smul_subset_closedFaberEllipse_div (H : Matrix n n ℂ) {d a b s : ℝ}
    (hs : 0 < s) (hspec : spectrum ℂ H ⊆ Complex.closedFaberEllipse (d : ℂ) a b) :
    spectrum ℂ (((s : ℂ)⁻¹) • H) ⊆
      Complex.closedFaberEllipse ((d / s : ℝ) : ℂ) (a / s) (b / s) := by
  intro z hz; have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hsz : (s : ℂ) * z ∈ spectrum ℂ H := by
    rw [spectrum.mem_iff] at hz ⊢; intro hunit; apply hz
    have heq : algebraMap ℂ (Matrix n n ℂ) z - ((s : ℂ)⁻¹) • H =
        ((s : ℂ)⁻¹) • (algebraMap ℂ (Matrix n n ℂ) ((s : ℂ) * z) - H) := by
      simp only [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, inv_mul_cancel_left₀ hsC]
    exact heq ▸ hunit.smul ((Units.mk0 (s : ℂ) hsC)⁻¹)
  have hel := hspec hsz; rw [Complex.mem_closedFaberEllipse_iff] at hel ⊢
  rw [show z - ((d / s : ℝ) : ℂ) = ((s : ℂ) * z - (d : ℂ)) / (s : ℂ) by
    push_cast; field_simp [hsC], Complex.div_ofReal_re, Complex.div_ofReal_im,
    div_div_div_cancel_right₀ hs.ne', div_div_div_cancel_right₀ hs.ne']; exact hel

/-- **Scaling-and-squaring matrix exponential Faber error bound**: for normal $H$ with spectrum
in `Complex.closedFaberEllipse (d : ℂ) a b` ($a, b > 0$) and scaling factor $s \ge 1$,
$\|\exp(H) - S_m(s^{-1}H)^s\|_2$ is bounded by
$s \max(\|\exp(s^{-1}H)\|_2, \|S_m(s^{-1}H)\|_2)^{s-1}$ times the scaled Faber tail series. -/
theorem faberScalingSquaring_error_le (H : Matrix n n ℂ) [IsStarNormal H] {d a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hspec : spectrum ℂ H ⊆ Complex.closedFaberEllipse (d : ℂ) a b) {s : ℕ}
    (hs : 1 ≤ s) (m : ℕ) :
    let Hs : Matrix n n ℂ := ((s : ℂ)⁻¹) • H
    let Q : Matrix n n ℂ := faberExpMatrixSum (d / s) (a / s) (b / s) m Hs
    ‖NormedSpace.exp H - Q ^ s‖ ≤ (s : ℝ) * (max ‖NormedSpace.exp Hs‖ ‖Q‖) ^ (s - 1) *
      ∑' j : ℕ, ‖faberExpCoeff (d / s) (a / s) (b / s) (m + 1 + j)‖ *
        (1 + |Complex.faberC1 (a / s) (b / s)| ^ (m + 1 + j)) := by
  intro Hs Q; have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hHs : IsStarNormal Hs := ⟨by
    simp only [Hs, Commute, SemiconjBy, star_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      smul_smul, mul_comm (star ((s : ℂ)⁻¹)), IsStarNormal.star_comm_self.eq]⟩
  exact (Matrix.l2_opNorm_exp_sub_pow_le_of_scaling H Q hs).trans (mul_le_mul_of_nonneg_left
    (Matrix.l2_opNorm_exp_sub_faberPartialSum_le_of_isStarNormal Hs (div_pos ha hs_pos)
      (div_pos hb hs_pos) (spectrum_inv_smul_subset_closedFaberEllipse_div H hs_pos hspec) m)
    (mul_nonneg (Nat.cast_nonneg s) (pow_nonneg (le_trans (norm_nonneg _) (le_max_left _ _)) _)))

/-- **Diagonalizable matrix Faber error bound**: if $P^{-1} H P = \mathrm{diag}(\mu)$ with $P$
invertible and $\sigma(H) \subseteq \mathcal{E}(d, a, b)$ ($a, b > 0$), then
$\|\exp(H) - S_m(H)\|_2 \le \|P\|_2 \|P^{-1}\|_2 \|\exp - S_m\|_{\mathcal{E}}$. -/
theorem faberMatrixSum_error_le_of_diagonalizable {H P : Matrix n n ℂ} (hP : IsUnit P)
    {μ : n → ℂ} (hdiag : P⁻¹ * H * P = Matrix.diagonal μ) {d a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hspec : spectrum ℂ H ⊆ Complex.closedFaberEllipse (d : ℂ) a b) (m : ℕ) :
    ‖NormedSpace.exp H - faberExpMatrixSum d a b m H‖ ≤ ‖P‖ * ‖P⁻¹‖ *
      ellipseSupNorm d a b (fun z ↦ Complex.exp z - (faberExpPartialSum d a b m).eval z) := by
  refine Matrix.l2_opNorm_exp_sub_aeval_le_of_diagonalizable hP hdiag _ fun i ↦
    norm_le_ellipseSupNorm ha hb (Complex.continuous_exp.continuousOn.sub
      (faberExpPartialSum d a b m).continuousOn).norm (hspec ?_)
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; intro hunit
  have hdet := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPinv : IsUnit P⁻¹ :=
    ⟨⟨P⁻¹, P, Matrix.nonsing_inv_mul P hdet, Matrix.mul_nonsing_inv P hdet⟩, rfl⟩
  have heq : P⁻¹ * (μ i • (1 : Matrix n n ℂ) - H) * P = Matrix.diagonal (fun j ↦ μ i - μ j) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.nonsing_inv_mul P hdet, hdiag, Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_sub]
  have hprod := (hPinv.mul hunit).mul hP
  rw [heq, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal] at hprod
  exact hprod.ne_zero (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (μ i)))

/-- Every unitary matrix $U \in \mathrm{U}(n, \mathbb{C})$ on a nonempty finite index type
satisfies $\|U\|_2 \|U^{-1}\|_2 = 1$. -/
theorem cond2_unitary_eq_one [Nonempty n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : ‖U‖ * ‖U⁻¹‖ = 1 := by
  have hUU : Uᴴ * U = 1 := by
    simpa [show Uᴴ = star U from rfl] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hle1 : ‖U‖ ≤ 1 := by
    nlinarith [norm_nonneg U, show ‖U‖ * ‖U‖ ≤ 1 by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hUU]; exact Matrix.l2_opNorm_one_le]
  have h1le : 1 ≤ ‖U‖ := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have h1 : (1 : ℝ) ≤ ‖(1 : Matrix n n ℂ)‖ := by
      simpa only [Matrix.one_apply_eq, norm_one] using
        Matrix.norm_apply_le_l2_opNorm (1 : Matrix n n ℂ) i₀ i₀
    nlinarith [norm_nonneg U, (h1.trans_eq (congrArg norm hUU.symm)).trans
      ((Matrix.l2_opNorm_mul Uᴴ U).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose]))]
  rw [Matrix.inv_eq_right_inv (Matrix.mem_unitaryGroup_iff.mp hU), show star U = Uᴴ from rfl,
    Matrix.l2_opNorm_conjTranspose, le_antisymm hle1 h1le, one_mul]

/-- For any normal matrix $H$ with spectrum in `Complex.closedFaberEllipse (d : ℂ) a b`
($a, b > 0$), $\|\exp(H) - S_m(H)\|_2 \le \|\exp - S_m\|_{\mathcal{E}}$. -/
theorem faberMatrixSum_error_le_of_isStarNormal (H : Matrix n n ℂ) [IsStarNormal H] {d a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hspec : spectrum ℂ H ⊆ Complex.closedFaberEllipse (d : ℂ) a b)
    (m : ℕ) :
    ‖NormedSpace.exp H - faberExpMatrixSum d a b m H‖ ≤
      ellipseSupNorm d a b (fun z ↦ Complex.exp z - (faberExpPartialSum d a b m).eval z) :=
  Matrix.l2_opNorm_exp_sub_aeval_le_of_isStarNormal_closedFaberEllipse H hspec _ fun _ hz ↦
    norm_le_ellipseSupNorm ha hb
      (Complex.continuous_exp.continuousOn.sub (faberExpPartialSum d a b m).continuousOn).norm hz

/-- Sharp ellipse supremum norm $\|F_j\|_{\mathcal{E}} = 1 + |c_1|^j$ ($j \ge 1$), attained at the
ellipse vertices $d + a$ ($b \le a$) or $d + ib$ ($a \le b$). -/
theorem ellipseSupNorm_faberEllipsePoly (d : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {j : ℕ}
    (hj : 1 ≤ j) :
    ellipseSupNorm d a b (fun z ↦ Polynomial.aeval z (Polynomial.faberEllipsePoly d
      (Complex.faberCapacity a b) (Complex.faberC1 a b) j)) = 1 + |Complex.faberC1 a b| ^ j := by
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖Polynomial.aeval z (Polynomial.faberEllipsePoly d
      (Complex.faberCapacity a b) (Complex.faberC1 a b) j)‖)
      (Complex.closedFaberEllipse (d : ℂ) a b) :=
    ((Polynomial.faberEllipsePoly d (Complex.faberCapacity a b)
      (Complex.faberC1 a b) j).continuousOn_aeval).norm
  refine le_antisymm (ellipseSupNorm_le (by positivity)
    fun z hz ↦ Polynomial.norm_aeval_faberEllipsePoly_le d ha hb hj hz) ?_
  rcases le_total b a with hba | hab
  · exact (Polynomial.norm_aeval_faberEllipsePoly_vertex_horiz d ha hb hba hj).symm.trans_le
      (norm_le_ellipseSupNorm ha hb hcont (Complex.add_ofReal_mem_closedFaberEllipse _ ha b))
  · exact (Polynomial.norm_aeval_faberEllipsePoly_vertex_vert d ha hb hab hj).symm.trans_le
      (norm_le_ellipseSupNorm ha hb hcont
        (Complex.add_ofReal_mul_I_mem_closedFaberEllipse _ a hb))

/-- Scalar finite-truncation Faber error bound on `Complex.closedFaberEllipse (d : ℂ) a b`
($a, b > 0$) when $m \le m_{\epsilon/2}$ and the degree-$m_{\epsilon/2}$ remainder is at most
$\epsilon / 2$. -/
theorem ellipseSupNorm_exp_sub_faberExpPartialSum_le_bound_FA {d a b ε : ℝ} (ha : 0 < a)
    (hb : 0 < b) {m m_eps : ℕ} (hm : m ≤ m_eps)
    (hrem : ellipseSupNorm d a b
      (fun z ↦ Complex.exp z - (faberExpPartialSum d a b m_eps).eval z) ≤ ε / 2) :
    ellipseSupNorm d a b (fun z ↦ Complex.exp z - (faberExpPartialSum d a b m).eval z) ≤
      (∑ j ∈ Finset.Ico (m + 1) (m_eps + 1),
        ‖faberExpCoeff d a b j‖ * (1 + |Complex.faberC1 a b| ^ j)) + ε / 2 :=
  ellipseSupNorm_le (add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
      ((ellipseSupNorm_nonneg _ _ _ _).trans hrem))
    fun _ hz ↦ Complex.norm_sub_eval_faberPartialSum_closedFaberEllipse_le_finset_add Complex.exp
      (faberExpCoeff d a b) ha hb hm (fun _ hw ↦ (norm_le_ellipseSupNorm ha hb
        (Complex.continuous_exp.continuousOn.sub
          (faberExpPartialSum d a b m_eps).continuousOn).norm hw).trans hrem) hz

/-- **Normal-matrix finite-truncation Faber error bound**: for normal $H$ with spectrum in
`Complex.closedFaberEllipse (d : ℂ) a b` ($a, b > 0$) and $m \le m_{\epsilon/2}$,
$\|\exp(H) - S_m(H)\|_2 \le \sum_{j=m+1}^{m_{\epsilon/2}} |a_j|(1 + |c_1|^j) + \epsilon / 2$. -/
theorem faberMatrixSum_error_bound_FA (H : Matrix n n ℂ) [IsStarNormal H] {d a b ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hspec : spectrum ℂ H ⊆ Complex.closedFaberEllipse (d : ℂ) a b)
    {m m_eps : ℕ} (hm : m ≤ m_eps)
    (hrem : ellipseSupNorm d a b
      (fun z ↦ Complex.exp z - (faberExpPartialSum d a b m_eps).eval z) ≤ ε / 2) :
    ‖NormedSpace.exp H - faberExpMatrixSum d a b m H‖ ≤ (∑ j ∈ Finset.Ico (m + 1) (m_eps + 1),
      ‖faberExpCoeff d a b j‖ * (1 + |Complex.faberC1 a b| ^ j)) + ε / 2 :=
  (faberMatrixSum_error_le_of_isStarNormal H ha hb hspec m).trans
    (ellipseSupNorm_exp_sub_faberExpPartialSum_le_bound_FA ha hb hm hrem)

/-- Existence of the tail threshold $m_{\epsilon/2}$ for every $\epsilon > 0$. -/
theorem exists_faberExpPartialSum_ellipseSupNorm_le (d : ℝ) {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε : 0 < ε) :
    ∃ m_eps : ℕ, ellipseSupNorm d a b
      (fun z ↦ Complex.exp z - (faberExpPartialSum d a b m_eps).eval z) ≤ ε / 2 := by
  have hlim : Tendsto (fun m : ℕ ↦ (2 * Real.exp (|d| + a * (2 + 2⁻¹) / 2 +
      b * (2 + 2⁻¹) / 2) * 2⁻¹ / (1 - 2⁻¹)) * ((2⁻¹ : ℝ) ^ m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
  obtain ⟨m_eps, hm⟩ := (hlim.eventually (ge_mem_nhds (half_pos hε))).exists
  exact ⟨m_eps,
    (ellipseSupNorm_exp_sub_faberPartialSum_le_geometric d ha hb one_lt_two m_eps).trans hm⟩

/-- Piecewise closed-form Faber truncation bound of Bergamaschi and Vianello for ellipse
parameters $(d, a, b)$ and degree $m$. -/
noncomputable def bergamaschiVianelloBound (d a b : ℝ) (m : ℕ) : ℝ :=
  let γ := Complex.faberCapacity a b; let cSq := a ^ 2 - b ^ 2
  if (m : ℝ) ≤ 2 * γ then (8 * γ / (m : ℝ)) * Real.exp (4 * γ ^ 2 / (4 * γ - (m : ℝ)) + d -
    (m : ℝ) ^ 2 / (4 * γ) + cSq * (4 * γ - (m : ℝ)) / (16 * γ ^ 2))
  else 4 * Real.exp (d + cSq / (4 * (m : ℝ))) * (Real.exp 1 * γ / (m : ℝ)) ^ m
/-- Definitional unfolding of `bergamaschiVianelloBound`. -/
theorem bergamaschiVianelloBound_def (d a b : ℝ) (m : ℕ) :
    bergamaschiVianelloBound d a b m =
      let γ := Complex.faberCapacity a b; let cSq := a ^ 2 - b ^ 2
      if (m : ℝ) ≤ 2 * γ then (8 * γ / (m : ℝ)) * Real.exp (4 * γ ^ 2 / (4 * γ - (m : ℝ)) + d -
        (m : ℝ) ^ 2 / (4 * γ) + cSq * (4 * γ - (m : ℝ)) / (16 * γ ^ 2))
      else 4 * Real.exp (d + cSq / (4 * (m : ℝ))) * (Real.exp 1 * γ / (m : ℝ)) ^ m := rfl

/-- Exact circle reduction for `faberExpCoeff`: when $a = b = r > 0$, $a_j = e^d r^j / j!$. -/
theorem faberExpCoeff_circle (d : ℝ) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    faberExpCoeff d r r j = ((r : ℂ) ^ j / (j.factorial : ℂ)) * Complex.exp (d : ℂ) := by
  have hext : Complex.ellipseExteriorMap d r r = Complex.diskExteriorMap (d : ℂ) r :=
    funext (Complex.ellipseExteriorMap_self d r)
  rw [faberExpCoeff_def, hext, Complex.faberCoeff_diskExteriorMap_eq_iteratedDeriv (R := r) hr
    zero_lt_one (by linarith) Complex.differentiable_exp.differentiableOn j]
  simpa using congrArg (((r : ℂ) ^ j / (j.factorial : ℂ)) * ·)
    (congrFun (iteratedDeriv_cexp_const_mul j 1) (d : ℂ))

private theorem unitCircle_ellipseSupNorm_le (m : ℕ) :
    ellipseSupNorm 0 1 1 (fun z ↦ Complex.exp z - (faberExpPartialSum 0 1 1 m).eval z) ≤
      Real.exp 1 - ∑ j ∈ Finset.range (m + 1), (j.factorial : ℝ)⁻¹ := by
  have hterm : ∀ j : ℕ, ‖faberExpCoeff 0 1 1 (m + 1 + j)‖ *
      (1 + |Complex.faberC1 1 1| ^ (m + 1 + j)) = ((m + 1 + j).factorial : ℝ)⁻¹ := fun j ↦ by
    rw [faberExpCoeff_circle 0 one_pos (m + 1 + j), Complex.faberC1_self, abs_zero,
      zero_pow (by omega), add_zero, mul_one, Complex.ofReal_one, one_pow, one_div,
      Complex.ofReal_zero, Complex.exp_zero, mul_one, norm_inv, Complex.norm_natCast]
  have htsum : (∑' j : ℕ, ‖faberExpCoeff 0 1 1 (m + 1 + j)‖ *
      (1 + |Complex.faberC1 1 1| ^ (m + 1 + j))) =
      Real.exp 1 - ∑ j ∈ Finset.range (m + 1), (j.factorial : ℝ)⁻¹ := by
    simp_rw [hterm]
    have hsplit := (by simpa using Real.summable_pow_div_factorial 1 :
      Summable (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹)).sum_add_tsum_nat_add (m + 1)
    have hexp1 : ∑' k : ℕ, (k.factorial : ℝ)⁻¹ = Real.exp 1 := by
      have h := congrFun (NormedSpace.exp_eq_tsum ℝ) (1 : ℝ)
      rw [← Real.exp_eq_exp_ℝ] at h; simpa [div_eq_mul_inv] using h.symm
    rw [hexp1] at hsplit; simp_rw [add_comm (m + 1)]; linarith
  refine ellipseSupNorm_le (htsum ▸ tsum_nonneg fun _ ↦ by positivity) fun z hz ↦ ?_
  have hsub := Complex.norm_sub_eval_faberPartialSum_closedFaberEllipse_le one_pos one_pos
    (Complex.hasUniformFaberSeries_exp_closedFaberEllipse 0 one_pos one_pos)
    (Complex.summable_norm_faberCoeff_exp_closedFaberEllipse 0 one_pos one_pos) m hz
  change ‖Complex.exp z - (faberExpPartialSum 0 1 1 m).eval z‖ ≤ _ at hsub
  exact hsub.trans_eq htsum

/-- Unit-disk degree-$1$ Faber error versus `bergamaschiVianelloBound`
($d = 0, a = 1, b = 1, m = 1$): $S_1(z) = 1 + z$ and
$\|\exp(\cdot) - (1 + \cdot)\|_{\mathcal{E}} \le e - 2 < 1$, whereas
`bergamaschiVianelloBound 0 1 1 1 = 8 * Real.exp (13 / 12) > 20`. -/
theorem unitCircle_order_one_lt_bergamaschiVianello :
    (∀ z : ℂ, (faberExpPartialSum 0 1 1 1).eval z = 1 + z) ∧
      ellipseSupNorm 0 1 1 (fun z ↦ Complex.exp z - (1 + z)) ≤ Real.exp 1 - 2 ∧
      ellipseSupNorm 0 1 1 (fun z ↦ Complex.exp z - (1 + z)) < 1 ∧
      bergamaschiVianelloBound 0 1 1 1 = 8 * Real.exp (13 / 12) ∧
      (20 : ℝ) < bergamaschiVianelloBound 0 1 1 1 := by
  have heval : ∀ z : ℂ, (faberExpPartialSum 0 1 1 1).eval z = 1 + z := fun z ↦ by
    rw [eval_faberExpPartialSum, Finset.sum_range_succ, Finset.sum_range_one,
      faberExpCoeff_circle 0 one_pos 0, faberExpCoeff_circle 0 one_pos 1]; simp
  have hle : ellipseSupNorm 0 1 1 (fun z ↦ Complex.exp z - (1 + z)) ≤ Real.exp 1 - 2 := by
    simpa only [heval] using (unitCircle_ellipseSupNorm_le 1).trans_eq
      (by simp [Finset.sum_range_succ]; norm_num)
  have hbv : bergamaschiVianelloBound 0 1 1 1 = 8 * Real.exp (13 / 12) := by
    rw [bergamaschiVianelloBound_def]
    simp only [Complex.faberCapacity_self, Nat.cast_one, one_pow]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h]; norm_num
  have hexp_gt : Real.exp 1 < Real.exp (13 / 12) := Real.exp_lt_exp.mpr (by norm_num)
  exact ⟨heval, hle, hle.trans_lt (by linarith [Real.exp_one_lt_d9]), hbv,
    by rw [hbv]; linarith [Real.exp_one_gt_d9]⟩

/-- Comparison of `faberMatrixSum_error_bound_FA` against `bergamaschiVianelloBound` in the
pre-asymptotic regime $m \le 2\gamma$: on `Complex.closedFaberEllipse 0 1 1` at $m = 1$ with
$m_{\epsilon/2} = 2$ and $\epsilon = 1 / 2$, the finite-sum bound equals $3 / 4 < 1$ whereas
`20 < bergamaschiVianelloBound 0 1 1 1`. -/
theorem faberMatrixSum_error_bound_FA_lt_bergamaschiVianello (H : Matrix n n ℂ) [IsStarNormal H]
    (hspec : spectrum ℂ H ⊆ Complex.closedFaberEllipse 0 1 1) :
    let boundFA : ℝ := (∑ j ∈ Finset.Ico 2 3,
      ‖faberExpCoeff 0 1 1 j‖ * (1 + |Complex.faberC1 1 1| ^ j)) + (1 / 2 : ℝ) / 2
    ellipseSupNorm 0 1 1 (fun z ↦ Complex.exp z - (faberExpPartialSum 0 1 1 2).eval z) ≤
        (1 / 2 : ℝ) / 2 ∧
      ‖NormedSpace.exp H - faberExpMatrixSum 0 1 1 1 H‖ ≤ boundFA ∧ boundFA = 3 / 4 ∧
      boundFA < 1 ∧ (20 : ℝ) < bergamaschiVianelloBound 0 1 1 1 ∧
      boundFA < bergamaschiVianelloBound 0 1 1 1 := by
  intro boundFA
  have hrem2 : ellipseSupNorm 0 1 1
      (fun z ↦ Complex.exp z - (faberExpPartialSum 0 1 1 2).eval z) ≤ (1 / 2 : ℝ) / 2 :=
    (unitCircle_ellipseSupNorm_le 2).trans
      (by simp [Finset.sum_range_succ]; norm_num; linarith [Real.exp_one_lt_d9])
  have hbound : boundFA = 3 / 4 := by
    dsimp only [boundFA]
    rw [show Finset.Ico 2 3 = {2} by decide, Finset.sum_singleton,
      faberExpCoeff_circle 0 one_pos 2, Complex.faberC1_self, abs_zero, zero_pow (by omega),
      add_zero, mul_one, Complex.ofReal_one, one_pow, Complex.ofReal_zero, Complex.exp_zero,
      mul_one, norm_div, norm_one, Complex.norm_natCast]; norm_num
  have hbv := unitCircle_order_one_lt_bergamaschiVianello.2.2.2.2
  exact ⟨hrem2, faberMatrixSum_error_bound_FA H one_pos one_pos hspec (by omega : 1 ≤ 2) hrem2,
    hbound, by linarith, hbv, by linarith⟩

/-- Monotonicity of `Complex.closedFaberEllipse` in positive semi-axes $(a, b)$. -/
theorem closedFaberEllipse_mono (d : ℂ) {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂)
    (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) :
    Complex.closedFaberEllipse d a₁ b₁ ⊆ Complex.closedFaberEllipse d a₂ b₂ := fun z hz ↦ by
  rw [Complex.mem_closedFaberEllipse_iff] at hz ⊢; rw [div_pow, div_pow] at hz ⊢
  exact (add_le_add
    (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ha₁) (pow_le_pow_left₀ ha₁.le ha 2))
    (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hb₁)
      (pow_le_pow_left₀ hb₁.le hb 2))).trans hz

/-- Capacity bounds $\min(a, b) \le \gamma \le \max(a, b)$ and enclosing-circle comparison:
replacing $(a, b)$ ($a, b > 0$) by the circle ($c_1 = 0$) of radius $\max(a, b)$ encloses the
ellipse and strictly increases $\gamma$ whenever $a \neq b$. -/
theorem closedFaberEllipse_subset_circle_of_cap (d : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min a b ≤ faberEllipseGamma a b ∧
      faberEllipseGamma a b ≤ faberEllipseGamma (max a b) (max a b) ∧
      (a ≠ b → faberEllipseGamma a b < faberEllipseGamma (max a b) (max a b)) ∧
      Complex.closedFaberEllipse (d : ℂ) a b ⊆
        Complex.closedFaberEllipse (d : ℂ) (max a b) (max a b) ∧
      Complex.faberC1 (max a b) (max a b) = 0 := by
  have hm : 0 < max a b := lt_of_lt_of_le ha (le_max_left a b)
  simp only [faberEllipseGamma_def, Complex.faberCapacity_self, Complex.faberCapacity_def]
  refine ⟨by linarith [min_le_left a b, min_le_right a b],
    by linarith [le_max_left a b, le_max_right a b], fun hne ↦ ?_,
    by simpa only [Complex.closedFaberEllipse_self (d : ℂ) hm] using
      Complex.closedFaberEllipse_subset_closedBall (d := (d : ℂ)) ha hb,
    Complex.faberC1_self (max a b)⟩
  rcases lt_or_gt_of_ne hne with h | h <;>
    [rw [max_eq_right h.le]; rw [max_eq_left h.le]] <;> linarith

end ScalingSquaringAndErrorBounds

end Papers.arxiv_2211_00084
