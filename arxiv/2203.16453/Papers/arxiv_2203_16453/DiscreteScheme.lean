module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzaneh Nasresfahani, M. R. Eslahchi,
   "Numerical convergence and stability analysis for a nonlinear mathematical model of prostate
   cancer", arXiv:2203.16453, https://arxiv.org/abs/2203.16453. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.HpProjector
public import PaperLib.NumericalAnalysis.Quadrature.GaussLobattoLebesgue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Papers.arxiv_2203_16453.Model
public import Papers.arxiv_2203_16453.SpectralBasis
public import Papers.arxiv_2203_16453.TimeDiscretization

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Fully Discrete Legendre-Collocation Scheme, Solvability, and Convergence Order

Formalization of the fully discrete Legendre-collocation elliptic operator, its injectivity and
bijectivity under the CFL-type small-step condition, the full coupled discrete scheme, and the
order-of-convergence definitions and empirical log-log ratio identity, proven under standard Lean
axioms.

## Main declarations

* Fully discrete scheme and solvability: `discreteAdvectionCoeff`, `sphericalDiffPoly`,
  `natDegree_sphericalDiffPoly_le`, `eval_sphericalDiffPoly_eq`, `discreteEllipticOp`,
  `discreteEllipticOp_injective_of_small_step`, `discreteEllipticLM`,
  `discreteEllipticLM_bijective_of_small_step`, `gStarRhs`, `gStarRhs_eq_gaussLobattoInterp`,
  `IsDiscretePStep`, `existsUnique_isDiscretePStep_of_small_step`, `discreteV1`,
  `discreteV1_eq_of_elliptic`, `discreteV1_exact`, `rStepUpdate`, `IsDiscreteTumorSequence`.
* Convergence order definitions: `ConvergesWithOrder`, `empiricalOrderRatio`,
  `empiricalOrderRatio_pow`.

## Source correspondence

* `elsarticle-template.tex:243-289` (`\ref{pi}`-`\ref{gnstar}`, `\ref{wiera}`, Remark;
  `arXiv:2203.16453`): fully discrete Legendre-collocation scheme and linear system bijectivity
  under small time steps.
* `elsarticle-template.tex:519-526`: convergence order definition and
  empirical log-log ratio identity.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Polynomial

namespace Papers.arxiv_2203_16453

/-! ### Fully discrete scheme and small-step solvability -/

section FullyDiscreteScheme

/-- Discrete advection coefficient `g_n(ρ) = (ρ + 1) * (2 v₁ⁿ - v₁ⁿ⁻¹) / R_{n+1}`. -/
def discreteAdvectionCoeff (v1Curr v1Prev RNext : ℝ) (ρ : ℝ) : ℝ :=
  (ρ + 1) * (2 * v1Curr - v1Prev) / RNext

/-- Definitional equality for `discreteAdvectionCoeff`. -/
theorem discreteAdvectionCoeff_def :
    discreteAdvectionCoeff = fun v1Curr v1Prev RNext ρ ↦
      (ρ + 1) * (2 * v1Curr - v1Prev) / RNext := by rfl

/-- Application lemma for `discreteAdvectionCoeff`. -/
@[simp]
theorem discreteAdvectionCoeff_apply (v1Curr v1Prev RNext ρ : ℝ) :
    discreteAdvectionCoeff v1Curr v1Prev RNext ρ =
      (ρ + 1) * (2 * v1Curr - v1Prev) / RNext := by rfl

/-- Polynomial form of the spherical diffusion operator `φ'' + 2 * (φ' /ₘ (X + 1))`. -/
def sphericalDiffPoly (φ : ℝ[X]) : ℝ[X] :=
  φ.derivative.derivative + Polynomial.C 2 * (φ.derivative /ₘ (Polynomial.X + 1))

/-- Definitional equality for `sphericalDiffPoly`. -/
theorem sphericalDiffPoly_def (φ : ℝ[X]) :
    sphericalDiffPoly φ =
      φ.derivative.derivative + Polynomial.C 2 * (φ.derivative /ₘ (Polynomial.X + 1)) := by rfl

private lemma monic_X_add_one : (Polynomial.X + (1 : ℝ[X])).Monic := by
  simpa only [map_one] using Polynomial.monic_X_add_C (1 : ℝ)

/-- `sphericalDiffPoly` vanishes on `0`. -/
@[simp]
theorem sphericalDiffPoly_zero : sphericalDiffPoly 0 = 0 := by
  simp [sphericalDiffPoly_def, Polynomial.zero_divByMonic]

/-- `sphericalDiffPoly` vanishes on `1`. -/
@[simp]
theorem sphericalDiffPoly_one : sphericalDiffPoly 1 = 0 := by
  simp [sphericalDiffPoly_def, Polynomial.zero_divByMonic]

private lemma sphericalDiffPoly_add (φ ψ : ℝ[X]) :
    sphericalDiffPoly (φ + ψ) = sphericalDiffPoly φ + sphericalDiffPoly ψ := by
  simp only [sphericalDiffPoly_def, Polynomial.derivative_add, Polynomial.add_divByMonic]
  ring

private lemma sphericalDiffPoly_smul (c : ℝ) (φ : ℝ[X]) :
    sphericalDiffPoly (c • φ) = c • sphericalDiffPoly φ := by
  rw [sphericalDiffPoly_def, sphericalDiffPoly_def, Polynomial.smul_eq_C_mul,
    Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
  have hdiv : (Polynomial.C c * φ.derivative) /ₘ (Polynomial.X + 1) =
      Polynomial.C c * (φ.derivative /ₘ (Polynomial.X + 1)) := by
    rw [← Polynomial.smul_eq_C_mul, Polynomial.smul_divByMonic, Polynomial.smul_eq_C_mul]
  rw [hdiv, Polynomial.smul_eq_C_mul]
  ring

/-- Degree upper bound for `sphericalDiffPoly`:
`φ.natDegree ≤ N + 2 → (sphericalDiffPoly φ).natDegree ≤ N`. -/
theorem natDegree_sphericalDiffPoly_le {N : ℕ} {φ : ℝ[X]} (hφ : φ.natDegree ≤ N + 2) :
    (sphericalDiffPoly φ).natDegree ≤ N := by
  rw [sphericalDiffPoly_def]
  have hd1 : φ.derivative.natDegree ≤ N + 1 :=
    (Polynomial.natDegree_derivative_le φ).trans (by omega)
  have hd2 : φ.derivative.derivative.natDegree ≤ N :=
    (Polynomial.natDegree_derivative_le _).trans (by omega)
  have hdiv : (φ.derivative /ₘ (Polynomial.X + 1)).natDegree ≤ N := by
    rw [Polynomial.natDegree_divByMonic _ monic_X_add_one]
    have hdegX1 : (Polynomial.X + (1 : ℝ[X])).natDegree = 1 := by
      simpa only [map_one] using Polynomial.natDegree_X_add_C (1 : ℝ)
    omega
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le hd2 ((Polynomial.natDegree_C_mul_le _ _).trans hdiv))

/-- Pointwise evaluation identity for `sphericalDiffPoly` when `φ'(-1) = 0`. -/
theorem eval_sphericalDiffPoly_eq {φ : ℝ[X]} (hφ : φ.derivative.eval (-1) = 0) {ρ : ℝ}
    (hρ : ρ ≠ -1) :
    (sphericalDiffPoly φ).eval ρ =
      (1 / (ρ + 1) ^ 2) * deriv (fun x ↦ (x + 1) ^ 2 * φ.derivative.eval x) ρ := by
  set q : ℝ[X] := φ.derivative /ₘ (Polynomial.X + 1)
  have hfac : (Polynomial.X + 1) * q = φ.derivative := by
    have hX1 : (Polynomial.X + (1 : ℝ[X])) = Polynomial.X - Polynomial.C (-1 : ℝ) := by
      rw [map_neg, map_one, sub_neg_eq_add]
    dsimp only [q]
    rw [hX1]
    exact (Polynomial.mul_divByMonic_eq_iff_isRoot (a := -1) (p := φ.derivative)).mpr hφ
  have hq_eval : (ρ + 1) * q.eval ρ = φ.derivative.eval ρ := by
    have hev := congr_arg (Polynomial.eval ρ) hfac
    simpa only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one] using hev
  have hd_prod : HasDerivAt (fun x ↦ (x + 1) ^ 2 * φ.derivative.eval x)
      ((2 * (ρ + 1)) * φ.derivative.eval ρ +
        (ρ + 1) ^ 2 * φ.derivative.derivative.eval ρ) ρ := by
    have hlin : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ 2) (2 * (ρ + 1)) ρ := by
      simpa using ((hasDerivAt_id ρ).add_const 1).fun_pow 2
    exact (hlin.mul (φ.derivative.hasDerivAt ρ)).congr_deriv (by ring)
  rw [hd_prod.deriv, sphericalDiffPoly_def, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C]
  have hne : ρ + 1 ≠ 0 := by intro h; exact hρ (by linarith)
  rw [← hq_eval]
  field_simp [hne]; ring

/-- Fully discrete spatial Legendre-projection operator for the parabolic equation. -/
def discreteEllipticOp (N : ℕ) (hStar D_p v1Curr v1Prev RNext : ℝ) (φ : ℝ[X]) : ℝ[X] :=
  Approximation.legendreProjIcc N (fun ρ ↦ φ.eval ρ) -
    Polynomial.C hStar * Approximation.legendreProjIcc N
      (fun ρ ↦ discreteAdvectionCoeff v1Curr v1Prev RNext ρ * φ.derivative.eval ρ) -
    Polynomial.C (4 * hStar * D_p / RNext ^ 2) *
      Approximation.legendreProjIcc N (fun ρ ↦ (sphericalDiffPoly φ).eval ρ)

/-- Definitional equality for `discreteEllipticOp`. -/
theorem discreteEllipticOp_def (N : ℕ) (hStar D_p v1Curr v1Prev RNext : ℝ) (φ : ℝ[X]) :
    discreteEllipticOp N hStar D_p v1Curr v1Prev RNext φ =
      Approximation.legendreProjIcc N (fun ρ ↦ φ.eval ρ) -
        Polynomial.C hStar * Approximation.legendreProjIcc N
          (fun ρ ↦ discreteAdvectionCoeff v1Curr v1Prev RNext ρ * φ.derivative.eval ρ) -
        Polynomial.C (4 * hStar * D_p / RNext ^ 2) *
          Approximation.legendreProjIcc N (fun ρ ↦ (sphericalDiffPoly φ).eval ρ) := by rfl

/-- Application lemma for `discreteEllipticOp`. -/
@[simp]
theorem discreteEllipticOp_apply (N : ℕ) (hStar D_p v1Curr v1Prev RNext : ℝ) (φ : ℝ[X]) :
    discreteEllipticOp N hStar D_p v1Curr v1Prev RNext φ =
      Approximation.legendreProjIcc N (fun ρ ↦ φ.eval ρ) -
        Polynomial.C hStar * Approximation.legendreProjIcc N
          (fun ρ ↦ discreteAdvectionCoeff v1Curr v1Prev RNext ρ * φ.derivative.eval ρ) -
        Polynomial.C (4 * hStar * D_p / RNext ^ 2) *
          Approximation.legendreProjIcc N (fun ρ ↦ (sphericalDiffPoly φ).eval ρ) := by rfl

/-- `discreteEllipticOp` maps `0` to `0`. -/
theorem discreteEllipticOp_zero (N : ℕ) (hStar D_p v1Curr v1Prev RNext : ℝ) :
    discreteEllipticOp N hStar D_p v1Curr v1Prev RNext 0 = 0 := by
  simp [discreteEllipticOp_apply]

/-- `discreteEllipticOp` maps the constant polynomial `1` to `1`. -/
theorem discreteEllipticOp_one (N : ℕ) (hStar D_p v1Curr v1Prev RNext : ℝ) :
    discreteEllipticOp N hStar D_p v1Curr v1Prev RNext 1 = 1 := by
  simp [discreteEllipticOp_apply, legendreProjIcc_const_one]

/-- Degree upper bound `(discreteEllipticOp N ... φ).natDegree ≤ N`. -/
theorem natDegree_discreteEllipticOp_le (N : ℕ) (hStar D_p v1Curr v1Prev RNext : ℝ) (φ : ℝ[X]) :
    (discreteEllipticOp N hStar D_p v1Curr v1Prev RNext φ).natDegree ≤ N := by
  rw [discreteEllipticOp_apply]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_sub_le _ _).trans
      (max_le (Approximation.natDegree_legendreProjIcc_le N _) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (Approximation.natDegree_legendreProjIcc_le N _)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (Approximation.natDegree_legendreProjIcc_le N _)

/-- Additivity of `discreteEllipticOp`. -/
theorem discreteEllipticOp_add (N : ℕ) (hStar D_p v1Curr v1Prev RNext : ℝ) (φ ψ : ℝ[X]) :
    discreteEllipticOp N hStar D_p v1Curr v1Prev RNext (φ + ψ) =
      discreteEllipticOp N hStar D_p v1Curr v1Prev RNext φ +
        discreteEllipticOp N hStar D_p v1Curr v1Prev RNext ψ := by
  have hI_eval : ∀ p : ℝ[X], IntervalIntegrable (fun ρ ↦ p.eval ρ) volume (-1) 1 := fun p ↦
    p.continuous.intervalIntegrable (-1) 1
  have hI_adv : ∀ p : ℝ[X], IntervalIntegrable
      (fun ρ ↦ discreteAdvectionCoeff v1Curr v1Prev RNext ρ * p.derivative.eval ρ)
      volume (-1) 1 := fun p ↦
    ((((continuous_id.add continuous_const).mul continuous_const).div_const RNext).mul
      p.derivative.continuous).intervalIntegrable (-1) 1
  simp only [discreteEllipticOp_apply, Polynomial.eval_add, Polynomial.derivative_add,
    sphericalDiffPoly_add, mul_add]
  rw [legendreProjIcc_add N (hI_eval φ) (hI_eval ψ),
    legendreProjIcc_add N (hI_adv φ) (hI_adv ψ),
    legendreProjIcc_add N (hI_eval (sphericalDiffPoly φ)) (hI_eval (sphericalDiffPoly ψ))]
  ring

/-- Scalar homogeneity of `discreteEllipticOp`. -/
theorem discreteEllipticOp_smul (N : ℕ) (hStar D_p v1Curr v1Prev RNext c : ℝ) (φ : ℝ[X]) :
    discreteEllipticOp N hStar D_p v1Curr v1Prev RNext (c • φ) =
      c • discreteEllipticOp N hStar D_p v1Curr v1Prev RNext φ := by
  rw [discreteEllipticOp_apply, discreteEllipticOp_apply, sphericalDiffPoly_smul]
  have h1 : (fun ρ ↦ (c • φ).eval ρ) = fun ρ ↦ c * φ.eval ρ := by
    ext ρ; simp [Polynomial.smul_eq_C_mul]
  have h2 : (fun ρ ↦ discreteAdvectionCoeff v1Curr v1Prev RNext ρ *
        (c • φ).derivative.eval ρ) =
      fun ρ ↦ c * (discreteAdvectionCoeff v1Curr v1Prev RNext ρ * φ.derivative.eval ρ) := by
    ext ρ; simp [Polynomial.smul_eq_C_mul]; ring
  have h3 : (fun ρ ↦ (c • sphericalDiffPoly φ).eval ρ) =
      fun ρ ↦ c * (sphericalDiffPoly φ).eval ρ := by
    ext ρ; simp [Polynomial.smul_eq_C_mul]
  rw [h1, h2, h3, legendreProjIcc_smul, legendreProjIcc_smul, legendreProjIcc_smul,
    Polynomial.smul_eq_C_mul]
  ring

/-- Injectivity of `discreteEllipticOp` on `neumannPolySubspace N` under the CFL-type small-step
condition `hStar * |2 * v1Curr - v1Prev| / |RNext| < 2`. -/
theorem discreteEllipticOp_injective_of_small_step {N : ℕ}
    {hStar D_p v1Curr v1Prev RNext : ℝ} (hh : 0 < hStar) (hDp : 0 < D_p)
    (hR : RNext ≠ 0) (hCFL : hStar * |2 * v1Curr - v1Prev| / |RNext| < 2)
    {φ : ℝ[X]} (hφ : φ ∈ neumannPolySubspace N)
    (hL : discreteEllipticOp N hStar D_p v1Curr v1Prev RNext φ = 0) : φ = 0 := by
  rw [mem_neumannPolySubspace_iff] at hφ
  rcases hφ with ⟨hdeg, hneg, hone⟩
  have hd1_deg : φ.derivative.natDegree ≤ N + 1 :=
    (Polynomial.natDegree_derivative_le φ).trans (by omega)
  have hd2_deg : φ.derivative.derivative.natDegree ≤ N :=
    (Polynomial.natDegree_derivative_le φ.derivative).trans (by omega)
  set q : ℝ[X] := φ.derivative /ₘ (Polynomial.X + 1)
  have hfac : φ.derivative = (Polynomial.X + 1) * q := by
    have hX1 : (Polynomial.X + (1 : ℝ[X])) = Polynomial.X - Polynomial.C (-1 : ℝ) := by
      rw [map_neg, map_one, sub_neg_eq_add]
    dsimp only [q]
    rw [hX1]
    exact ((Polynomial.mul_divByMonic_eq_iff_isRoot (a := -1) (p := φ.derivative)).mpr hneg).symm
  have hsph : sphericalDiffPoly φ = φ.derivative.derivative + 2 * q := by
    rw [sphericalDiffPoly_def, show (Polynomial.C (2 : ℝ)) = 2 from map_ofNat _ 2]
  set p₁ := Approximation.legendreProjIcc N (fun ρ ↦ φ.eval ρ)
  set p₂ := Approximation.legendreProjIcc N
    (fun ρ ↦ discreteAdvectionCoeff v1Curr v1Prev RNext ρ * φ.derivative.eval ρ)
  set p₃ := Approximation.legendreProjIcc N (fun ρ ↦ (sphericalDiffPoly φ).eval ρ)
  have hp_eq : (fun ρ ↦ (discreteEllipticOp N hStar D_p v1Curr v1Prev RNext φ).eval ρ) =
      fun ρ ↦ (p₁.eval ρ + (-hStar) * p₂.eval ρ) +
        (-(4 * hStar * D_p / RNext ^ 2)) * p₃.eval ρ := by
    ext ρ
    rw [discreteEllipticOp_apply]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    dsimp only [p₁, p₂, p₃]; ring
  have hI1 : IntervalIntegrable
      (fun ρ ↦ p₁.eval ρ * φ.derivative.derivative.eval ρ) volume (-1) 1 :=
    (p₁.continuous.mul φ.derivative.derivative.continuous).intervalIntegrable (-1) 1
  have hI2 : IntervalIntegrable
      (fun ρ ↦ ((-hStar) * p₂.eval ρ) * φ.derivative.derivative.eval ρ) volume (-1) 1 :=
    ((continuous_const.mul p₂.continuous).mul
      φ.derivative.derivative.continuous).intervalIntegrable (-1) 1
  have hI3 : IntervalIntegrable
      (fun ρ ↦ ((-(4 * hStar * D_p / RNext ^ 2)) * p₃.eval ρ) *
        φ.derivative.derivative.eval ρ) volume (-1) 1 :=
    ((continuous_const.mul p₃.continuous).mul
      φ.derivative.derivative.continuous).intervalIntegrable (-1) 1
  have hI12 : IntervalIntegrable
      (fun ρ ↦ (p₁.eval ρ + (-hStar) * p₂.eval ρ) * φ.derivative.derivative.eval ρ)
      volume (-1) 1 := by
    simpa only [add_mul] using hI1.add hI2
  have hinner0 : -weightedInner 0 0
      (fun ρ ↦ (discreteEllipticOp N hStar D_p v1Curr v1Prev RNext φ).eval ρ)
      (fun ρ ↦ φ.derivative.derivative.eval ρ) = 0 := by
    rw [hL]; simp
  rw [hp_eq, weightedInner_zero_zero_add_left hI12 hI3,
    weightedInner_zero_zero_add_left hI1 hI2,
    weightedInner_zero_zero_smul_left (-hStar),
    weightedInner_zero_zero_smul_left (-(4 * hStar * D_p / RNext ^ 2))] at hinner0
  have hp1_ip : weightedInner 0 0 (fun ρ ↦ p₁.eval ρ) (fun ρ ↦ φ.derivative.derivative.eval ρ) =
      weightedInner 0 0 (fun ρ ↦ φ.eval ρ) (fun ρ ↦ φ.derivative.derivative.eval ρ) :=
    weightedInner_legendreProjIcc_eq N (φ.continuous.intervalIntegrable (-1) 1) hd2_deg
  have hadv_int : IntervalIntegrable
      (fun ρ ↦ discreteAdvectionCoeff v1Curr v1Prev RNext ρ * φ.derivative.eval ρ)
      volume (-1) 1 :=
    ((((continuous_id.add continuous_const).mul continuous_const).div_const RNext).mul
      φ.derivative.continuous).intervalIntegrable (-1) 1
  have hp2_ip : weightedInner 0 0 (fun ρ ↦ p₂.eval ρ) (fun ρ ↦ φ.derivative.derivative.eval ρ) =
      ((2 * v1Curr - v1Prev) / RNext) *
        weightedInner 0 0 (fun ρ ↦ (ρ + 1) * φ.derivative.eval ρ)
          (fun ρ ↦ φ.derivative.derivative.eval ρ) := by
    rw [weightedInner_legendreProjIcc_eq N hadv_int hd2_deg]
    have hfun : (fun ρ ↦ discreteAdvectionCoeff v1Curr v1Prev RNext ρ * φ.derivative.eval ρ) =
        fun ρ ↦ ((2 * v1Curr - v1Prev) / RNext) * ((ρ + 1) * φ.derivative.eval ρ) := by
      ext ρ; rw [discreteAdvectionCoeff_apply]; ring
    rw [hfun, weightedInner_zero_zero_smul_left]
  have hp3_ip : weightedInner 0 0 (fun ρ ↦ p₃.eval ρ) (fun ρ ↦ φ.derivative.derivative.eval ρ) =
      weightedInner 0 0 (fun ρ ↦ (φ.derivative.derivative + 2 * q).eval ρ)
        (fun ρ ↦ φ.derivative.derivative.eval ρ) := by
    rw [weightedInner_legendreProjIcc_eq N
      ((sphericalDiffPoly φ).continuous.intervalIntegrable (-1) 1) hd2_deg, hsph]
  rw [hp1_ip, hp2_ip, hp3_ip] at hinner0
  have he1 := weightedInner_neg_poly_deriv2_eq hneg hone
  have he2 := weightedInner_advection_deriv2_eq hone
  have he3 := weightedInner_sphericalDiv_deriv2_eq hfac hone
  set a : ℝ := (2 * v1Curr - v1Prev) / RNext
  set n1 : ℝ := weightedNormSq 0 0 (fun ρ ↦ φ.derivative.eval ρ)
  set n2 : ℝ := weightedNormSq 0 0 (fun ρ ↦ φ.derivative.derivative.eval ρ)
  set nq : ℝ := weightedNormSq 0 0 (fun ρ ↦ q.eval ρ)
  have hsum : (1 - hStar * a / 2) * n1 + (4 * hStar * D_p / RNext ^ 2) * (n2 + nq) = 0 := by
    have hlin : -weightedInner 0 0 (fun ρ ↦ φ.eval ρ)
          (fun ρ ↦ φ.derivative.derivative.eval ρ) +
        hStar * (a * weightedInner 0 0 (fun ρ ↦ (ρ + 1) * φ.derivative.eval ρ)
          (fun ρ ↦ φ.derivative.derivative.eval ρ)) +
        (4 * hStar * D_p / RNext ^ 2) *
          weightedInner 0 0 (fun ρ ↦ (φ.derivative.derivative + 2 * q).eval ρ)
            (fun ρ ↦ φ.derivative.derivative.eval ρ) = 0 := by
      dsimp only [a]; linarith
    rw [he1, he2, he3] at hlin
    dsimp only [n1, n2, nq] at hlin ⊢
    linarith
  have hcoeff1 : 0 < 1 - hStar * a / 2 := by
    have habs : |hStar * a| = hStar * |2 * v1Curr - v1Prev| / |RNext| := by
      dsimp only [a]
      rw [abs_mul, abs_of_pos hh, abs_div]; ring
    have hle : hStar * a ≤ |hStar * a| := le_abs_self _
    linarith
  have hcoeff2 : 0 < 4 * hStar * D_p / RNext ^ 2 := by positivity
  have hn1_nn : 0 ≤ n1 := weightedNormSq_nonneg 0 0 _
  have hn2_nn : 0 ≤ n2 := weightedNormSq_nonneg 0 0 _
  have hnq_nn : 0 ≤ nq := weightedNormSq_nonneg 0 0 _
  have ht1_nn : 0 ≤ (1 - hStar * a / 2) * n1 := mul_nonneg hcoeff1.le hn1_nn
  have ht2_nn : 0 ≤ (4 * hStar * D_p / RNext ^ 2) * (n2 + nq) :=
    mul_nonneg hcoeff2.le (add_nonneg hn2_nn hnq_nn)
  have hn1_0 : n1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hcoeff1.ne'
  have hdφ0 : φ.derivative = 0 :=
    (weightedNormSq_zero_zero_eq_zero_of_poly φ.derivative).mp hn1_0
  have hconst := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hdφ0)
  have hφ_eval : discreteEllipticOp N hStar D_p v1Curr v1Prev RNext φ =
      Polynomial.C (φ.coeff 0) := by
    nth_rw 1 [hconst]
    rw [← mul_one (Polynomial.C (φ.coeff 0)), ← Polynomial.smul_eq_C_mul,
      discreteEllipticOp_smul, discreteEllipticOp_one, Polynomial.smul_eq_C_mul, mul_one]
  rw [hL] at hφ_eval
  have hc0 : φ.coeff 0 = 0 := Polynomial.C_eq_zero.mp hφ_eval.symm
  rw [hconst, hc0, map_zero]

/-- Linear map packaging `discreteEllipticOp` from `neumannPolySubspace N` to
`Polynomial.degreeLE ℝ N`. -/
def discreteEllipticLM (N : ℕ) (hStar D_p v1Curr v1Prev RNext : ℝ) :
    neumannPolySubspace N →ₗ[ℝ] Polynomial.degreeLE ℝ N where
  toFun φ := ⟨discreteEllipticOp N hStar D_p v1Curr v1Prev RNext φ.1,
    Polynomial.mem_degreeLE.mpr
      (Polynomial.degree_le_of_natDegree_le
        (natDegree_discreteEllipticOp_le N hStar D_p v1Curr v1Prev RNext φ.1))⟩
  map_add' φ ψ := Subtype.ext (discreteEllipticOp_add N hStar D_p v1Curr v1Prev RNext φ.1 ψ.1)
  map_smul' c φ := Subtype.ext (discreteEllipticOp_smul N hStar D_p v1Curr v1Prev RNext c φ.1)

/-- Application lemma for `discreteEllipticLM`. -/
@[simp]
theorem discreteEllipticLM_apply (N : ℕ) (hStar D_p v1Curr v1Prev RNext : ℝ)
    (φ : neumannPolySubspace N) :
    (discreteEllipticLM N hStar D_p v1Curr v1Prev RNext φ).1 =
      discreteEllipticOp N hStar D_p v1Curr v1Prev RNext φ.1 := by rfl

/-- Bijectivity of `discreteEllipticLM` under the small-step condition (`\ref{pi}` solvability). -/
theorem discreteEllipticLM_bijective_of_small_step {N : ℕ}
    {hStar D_p v1Curr v1Prev RNext : ℝ} (hh : 0 < hStar) (hDp : 0 < D_p)
    (hR : RNext ≠ 0) (hCFL : hStar * |2 * v1Curr - v1Prev| / |RNext| < 2) :
    Function.Bijective (discreteEllipticLM N hStar D_p v1Curr v1Prev RNext) := by
  let bNeu : Module.Basis (Fin (N + 1)) ℝ (neumannPolySubspace N) :=
    (Module.Basis.span (linearIndependent_shenNeumannPoly N)).map
      (LinearEquiv.ofEq _ _ (span_shenNeumannPoly_eq N))
  let eDeg : Polynomial.degreeLE ℝ N ≃ₗ[ℝ] (Fin (N + 1) → ℝ) :=
    (LinearEquiv.ofEq _ _ Polynomial.degreeLT_succ_eq_degreeLE.symm).trans
      (Polynomial.degreeLTEquiv ℝ (N + 1))
  have hfin1 : FiniteDimensional ℝ (neumannPolySubspace N) :=
    Module.Finite.of_basis bNeu
  have hfin2 : FiniteDimensional ℝ (Polynomial.degreeLE ℝ N) :=
    eDeg.symm.finiteDimensional
  have hdim1 : Module.finrank ℝ (neumannPolySubspace N) = N + 1 := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis bNeu
  have hdim2 : Module.finrank ℝ (Polynomial.degreeLE ℝ N) = N + 1 := by
    rw [eDeg.finrank_eq, Module.finrank_fin_fun]
  have hinj : Function.Injective (discreteEllipticLM N hStar D_p v1Curr v1Prev RNext) := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ
    exact Subtype.ext (discreteEllipticOp_injective_of_small_step hh hDp hR hCFL φ.2
      (congrArg Subtype.val hφ))
  exact ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdim1.trans hdim2.symm)).mp hinj⟩

/-- Right-hand side polynomial `I_N^{0,0} g_n^*` of the fully discrete equation. -/
def gStarRhs (b a_s K δ₁ w₁ β₁ I : ℝ) (N : ℕ) (tCurr tPrev hStar : ℝ)
    (pCurr pPrev : ℝ → ℝ) : ℝ[X] :=
  Approximation.legendreProjIcc N (fun ρ ↦ pCurr ρ - (pPrev ρ - pCurr ρ) / 3) +
    Polynomial.C hStar * Quadrature.gaussLobattoInterp N (fun ρ ↦
      2 * tumorReaction b a_s K δ₁ w₁ β₁ I tCurr (pCurr ρ) -
        tumorReaction b a_s K δ₁ w₁ β₁ I tPrev (pPrev ρ))

/-- Definitional equality for `gStarRhs`. -/
theorem gStarRhs_def (b a_s K δ₁ w₁ β₁ I : ℝ) (N : ℕ) (tCurr tPrev hStar : ℝ)
    (pCurr pPrev : ℝ → ℝ) :
    gStarRhs b a_s K δ₁ w₁ β₁ I N tCurr tPrev hStar pCurr pPrev =
      Approximation.legendreProjIcc N (fun ρ ↦ pCurr ρ - (pPrev ρ - pCurr ρ) / 3) +
        Polynomial.C hStar * Quadrature.gaussLobattoInterp N (fun ρ ↦
          2 * tumorReaction b a_s K δ₁ w₁ β₁ I tCurr (pCurr ρ) -
            tumorReaction b a_s K δ₁ w₁ β₁ I tPrev (pPrev ρ)) := by rfl

/-- Equivalence between `gStarRhs` and applying `Quadrature.gaussLobattoInterp N` directly to
`g_n^* = Π_N^{0,0}(p_n - (p_{n-1} - p_n)/3) + h* (2 f(p_n) - f(p_{n-1}))`. -/
theorem gStarRhs_eq_gaussLobattoInterp (b a_s K δ₁ w₁ β₁ I : ℝ) (N : ℕ)
    (tCurr tPrev hStar : ℝ) (pCurr pPrev : ℝ → ℝ) :
    gStarRhs b a_s K δ₁ w₁ β₁ I N tCurr tPrev hStar pCurr pPrev =
      Quadrature.gaussLobattoInterp N (fun ρ ↦
        (Approximation.legendreProjIcc N
          (fun x ↦ pCurr x - (pPrev x - pCurr x) / 3)).eval ρ +
        hStar * (2 * tumorReaction b a_s K δ₁ w₁ β₁ I tCurr (pCurr ρ) -
          tumorReaction b a_s K δ₁ w₁ β₁ I tPrev (pPrev ρ))) := by
  rw [gStarRhs_def, Quadrature.gaussLobattoInterp_add,
    Quadrature.gaussLobattoInterp_smul, gaussLobattoInterp_legendreProjIcc]

/-- Degree upper bound `(gStarRhs ...).natDegree ≤ N`. -/
theorem natDegree_gStarRhs_le (b a_s K δ₁ w₁ β₁ I : ℝ) (N : ℕ) (tCurr tPrev hStar : ℝ)
    (pCurr pPrev : ℝ → ℝ) :
    (gStarRhs b a_s K δ₁ w₁ β₁ I N tCurr tPrev hStar pCurr pPrev).natDegree ≤ N := by
  rw [gStarRhs_def]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le (Approximation.natDegree_legendreProjIcc_le N _)
      ((Polynomial.natDegree_C_mul_le _ _).trans
        (Quadrature.natDegree_gaussLobattoInterp_le N _)))

/-- Constant-one evaluation of `gStarRhs` when `pCurr ≡ 1`, `pPrev ≡ 1`, and `I = 1`. -/
@[simp]
theorem gStarRhs_const_one (b a_s K δ₁ w₁ β₁ : ℝ) (N : ℕ) (tCurr tPrev hStar : ℝ) :
    gStarRhs b a_s K δ₁ w₁ β₁ 1 N tCurr tPrev hStar (fun _ ↦ 1) (fun _ ↦ 1) = 1 := by
  rw [gStarRhs_def]
  have h1 : (fun _ : ℝ ↦ (1 : ℝ) - ((1 : ℝ) - 1) / 3) = fun _ ↦ 1 := by ext _; ring
  have h2 : (fun _ : ℝ ↦
      2 * tumorReaction b a_s K δ₁ w₁ β₁ 1 tCurr 1 -
        tumorReaction b a_s K δ₁ w₁ β₁ 1 tPrev 1) = fun _ ↦ 0 := by
    ext _; simp [tumorReaction_apply]
  rw [h1, h2, legendreProjIcc_const_one, Quadrature.gaussLobattoInterp_zero]
  simp

/-- Predicate characterizing one fully discrete density step `p_{n+1}^N`. -/
def IsDiscretePStep (b a_s K δ₁ w₁ β₁ I D_p : ℝ) (N : ℕ)
    (tCurr tPrev hStar v1Curr v1Prev RNext : ℝ)
    (pCurr pPrev : ℝ → ℝ) (pNext : ℝ[X]) : Prop :=
  pNext ∈ neumannPolySubspace N ∧
    discreteEllipticOp N hStar D_p v1Curr v1Prev RNext pNext =
      gStarRhs b a_s K δ₁ w₁ β₁ I N tCurr tPrev hStar pCurr pPrev

/-- Definitional characterization for `IsDiscretePStep`. -/
theorem isDiscretePStep_def (b a_s K δ₁ w₁ β₁ I D_p : ℝ) (N : ℕ)
    (tCurr tPrev hStar v1Curr v1Prev RNext : ℝ) (pCurr pPrev : ℝ → ℝ) (pNext : ℝ[X]) :
    IsDiscretePStep b a_s K δ₁ w₁ β₁ I D_p N tCurr tPrev hStar v1Curr v1Prev RNext
        pCurr pPrev pNext ↔
      pNext ∈ neumannPolySubspace N ∧
        discreteEllipticOp N hStar D_p v1Curr v1Prev RNext pNext =
          gStarRhs b a_s K δ₁ w₁ β₁ I N tCurr tPrev hStar pCurr pPrev :=
  Iff.rfl

/-- Constant polynomial `1` solves `IsDiscretePStep` when `I = 1` and `pCurr ≡ pPrev ≡ 1`. -/
theorem isDiscretePStep_const_one (b a_s K δ₁ w₁ β₁ D_p : ℝ) (N : ℕ)
    (tCurr tPrev hStar v1Curr v1Prev RNext : ℝ) :
    IsDiscretePStep b a_s K δ₁ w₁ β₁ 1 D_p N tCurr tPrev hStar v1Curr v1Prev RNext
      (fun _ ↦ 1) (fun _ ↦ 1) 1 := by
  rw [isDiscretePStep_def, mem_neumannPolySubspace_iff]
  refine ⟨⟨by simp, by simp, by simp⟩, ?_⟩
  rw [discreteEllipticOp_one, gStarRhs_const_one]

/-- Existence and uniqueness of `IsDiscretePStep` under the small-step CFL condition. -/
theorem existsUnique_isDiscretePStep_of_small_step (b a_s K δ₁ w₁ β₁ I D_p : ℝ) {N : ℕ}
    {tCurr tPrev hStar v1Curr v1Prev RNext : ℝ} (hh : 0 < hStar) (hDp : 0 < D_p)
    (hR : RNext ≠ 0) (hCFL : hStar * |2 * v1Curr - v1Prev| / |RNext| < 2)
    (pCurr pPrev : ℝ → ℝ) :
    ∃! pNext : ℝ[X], IsDiscretePStep b a_s K δ₁ w₁ β₁ I D_p N
      tCurr tPrev hStar v1Curr v1Prev RNext pCurr pPrev pNext := by
  set rhsPoly := gStarRhs b a_s K δ₁ w₁ β₁ I N tCurr tPrev hStar pCurr pPrev
  let rhs : Polynomial.degreeLE ℝ N := ⟨rhsPoly, Polynomial.mem_degreeLE.mpr
    (Polynomial.degree_le_of_natDegree_le
      (natDegree_gStarRhs_le b a_s K δ₁ w₁ β₁ I N tCurr tPrev hStar pCurr pPrev))⟩
  have hbij := discreteEllipticLM_bijective_of_small_step (N := N) hh hDp hR hCFL
  obtain ⟨φ, hφ_eq, hφ_uniq⟩ := hbij.existsUnique rhs
  refine ⟨φ.1, ⟨φ.2, congrArg Subtype.val hφ_eq⟩, ?_⟩
  rintro ψ ⟨hψ_mem, hψ_eq⟩
  exact congrArg Subtype.val (hφ_uniq ⟨ψ, hψ_mem⟩ (Subtype.ext hψ_eq))

/-- Integrated boundary velocity `v^{ap}(1)` recovered from the spherical elliptic equation. -/
def discreteV1 (b a_s θ₁ K δ₁ δ₂ w₁ w₂ : ℝ) (t RVal : ℝ) (p : ℝ → ℝ) : ℝ :=
  (RVal / (8 * p 1)) *
    ∫ ρ in (-1 : ℝ)..1,
      (ρ + 1) ^ 2 * tumorVelocityRhs b a_s θ₁ K δ₁ δ₂ w₁ w₂ t (p ρ)

/-- Definitional equality for `discreteV1`. -/
theorem discreteV1_def (b a_s θ₁ K δ₁ δ₂ w₁ w₂ : ℝ) (t RVal : ℝ) (p : ℝ → ℝ) :
    discreteV1 b a_s θ₁ K δ₁ δ₂ w₁ w₂ t RVal p =
      (RVal / (8 * p 1)) *
        ∫ ρ in (-1 : ℝ)..1,
          (ρ + 1) ^ 2 * tumorVelocityRhs b a_s θ₁ K δ₁ δ₂ w₁ w₂ t (p ρ) := by rfl

/-- Recovery of `v 1 = discreteV1 ...` along any solution of the transformed velocity equation. -/
theorem discreteV1_eq_of_elliptic {b a_s θ₁ K δ₁ δ₂ w₁ w₂ t RVal : ℝ} {v p : ℝ → ℝ}
    (hp1 : p 1 ≠ 0)
    (hv : ∀ ρ ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x ↦ (x + 1) ^ 2 * v x * p x)
        ((RVal * (ρ + 1) ^ 2 / 2) * tumorVelocityRhs b a_s θ₁ K δ₁ δ₂ w₁ w₂ t (p ρ)) ρ)
    (hint : IntervalIntegrable
      (fun ρ ↦ (ρ + 1) ^ 2 * tumorVelocityRhs b a_s θ₁ K δ₁ δ₂ w₁ w₂ t (p ρ))
      volume (-1) 1) :
    v 1 = discreteV1 b a_s θ₁ K δ₁ δ₂ w₁ w₂ t RVal p := by
  have hint_scaled : IntervalIntegrable
      (fun ρ ↦ (RVal * (ρ + 1) ^ 2 / 2) * tumorVelocityRhs b a_s θ₁ K δ₁ δ₂ w₁ w₂ t (p ρ))
      volume (-1) 1 := by
    have hfun : (fun ρ ↦ (RVal * (ρ + 1) ^ 2 / 2) *
          tumorVelocityRhs b a_s θ₁ K δ₁ δ₂ w₁ w₂ t (p ρ)) =
        fun ρ ↦ (RVal / 2) * ((ρ + 1) ^ 2 * tumorVelocityRhs b a_s θ₁ K δ₁ δ₂ w₁ w₂ t (p ρ)) := by
      ext ρ; ring
    rw [hfun]
    exact hint.const_mul _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hv hint_scaled
  have hfun : (fun ρ ↦ (RVal * (ρ + 1) ^ 2 / 2) *
        tumorVelocityRhs b a_s θ₁ K δ₁ δ₂ w₁ w₂ t (p ρ)) =
      fun ρ ↦ (RVal / 2) * ((ρ + 1) ^ 2 * tumorVelocityRhs b a_s θ₁ K δ₁ δ₂ w₁ w₂ t (p ρ)) := by
    ext ρ; ring
  rw [hfun, intervalIntegral.integral_const_mul] at hftc
  have hbd : ((1 : ℝ) + 1) ^ 2 * v 1 * p 1 - ((-1 : ℝ) + 1) ^ 2 * v (-1) * p (-1) =
      4 * v 1 * p 1 := by ring
  rw [hbd] at hftc
  rw [discreteV1_def]
  have h8p : 8 * p 1 ≠ 0 := mul_ne_zero (by norm_num) hp1
  field_simp [hp1, h8p]
  linarith

/-- On the exact constant density `exactP`, `discreteV1` reproduces `exactV 1 t`. -/
theorem discreteV1_exact (t : ℝ) :
    discreteV1 (1 / 100) (1 / 2) (1 / 2) 1 (1 / 10) (1 / 5) 2 (1 / 2)
      t (exactR t) (fun ρ ↦ exactP ρ t) = exactV 1 t := by
  rw [discreteV1_def]
  simp only [exactP_apply, tumorVelocityRhs_apply]
  have hrhs : adProlifRate (1 / 2) 1 (androgenLevel (1 / 100) (1 / 2) t) * 1 + 1 - 1 -
      adApoptosisRate (1 / 10) 2 1 (androgenLevel (1 / 100) (1 / 2) t) * 1 -
      aiApoptosisRate (1 / 5) (1 / 2) 1 (androgenLevel (1 / 100) (1 / 2) t) * (1 - 1) =
      3 * exactGamma t := by
    rw [exactGamma_apply]; ring
  simp_rw [hrhs]
  have hfun : (fun ρ : ℝ ↦ (ρ + 1) ^ 2 * (3 * exactGamma t)) =
      fun ρ ↦ (3 * exactGamma t) * (ρ + 1) ^ 2 := by
    ext ρ; ring
  rw [hfun, intervalIntegral.integral_const_mul]
  have hd : ∀ ρ ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (x + 1) ^ 3 / 3) ((ρ + 1) ^ 2) ρ := fun ρ _ ↦ by
    have h := (((hasDerivAt_id ρ).add_const 1).pow 3).div_const 3
    exact h.congr_deriv (by simp only [id_eq]; ring)
  have hint : IntervalIntegrable (fun ρ : ℝ ↦ (ρ + 1) ^ 2) volume (-1) 1 :=
    (by fun_prop : Continuous fun ρ : ℝ ↦ (ρ + 1) ^ 2).intervalIntegrable (-1) 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have h83 : ((1 : ℝ) + 1) ^ 3 / 3 - ((-1 : ℝ) + 1) ^ 3 / 3 = 8 / 3 := by norm_num
  rw [hftc, h83, exactV_apply]
  ring

/-- Explicit BDF2 update formula
`R_{n+1}^{ap} = R_n^{ap} - (R_{n-1}^{ap} - R_n^{ap})/3 + h* v₁ⁿ`. -/
def rStepUpdate (hStar rPrev rCurr v1Curr : ℝ) : ℝ :=
  rCurr - (rPrev - rCurr) / 3 + hStar * v1Curr

/-- Definitional equality for `rStepUpdate`. -/
theorem rStepUpdate_def :
    rStepUpdate = fun hStar rPrev rCurr v1Curr ↦
      rCurr - (rPrev - rCurr) / 3 + hStar * v1Curr := by rfl

/-- Application lemma for `rStepUpdate`. -/
@[simp]
theorem rStepUpdate_apply (hStar rPrev rCurr v1Curr : ℝ) :
    rStepUpdate hStar rPrev rCurr v1Curr =
      rCurr - (rPrev - rCurr) / 3 + hStar * v1Curr := by rfl

/-- Full time-space discrete tumor trajectory predicate on mesh `0, ..., M`. -/
def IsDiscreteTumorSequence (a_s θ₁ b K δ₁ δ₂ w₁ w₂ β₁ D_p I T : ℝ)
    (M N : ℕ) (p₀ : ℝ → ℝ) (pPoly : ℕ → ℝ[X]) (pAp : ℕ → ℝ → ℝ)
    (v1Ap RAp : ℕ → ℝ) : Prop :=
  0 < T ∧ 1 ≤ M ∧ RAp 0 = 1 ∧ pAp 0 = p₀ ∧
    (∀ n, n ≤ M → v1Ap n = discreteV1 b a_s θ₁ K δ₁ δ₂ w₁ w₂
      (meshPoint T M n) (RAp n) (pAp n)) ∧
    (∀ n, 1 ≤ n → n < M →
      pAp (n + 1) = (fun ρ ↦ (pPoly (n + 1)).eval ρ) ∧
      RAp (n + 1) = rStepUpdate (halfModifiedStep (timeStep T M))
        (RAp (n - 1)) (RAp n) (v1Ap n) ∧
      IsDiscretePStep b a_s K δ₁ w₁ β₁ I D_p N
        (meshPoint T M n) (meshPoint T M (n - 1))
        (halfModifiedStep (timeStep T M))
        (v1Ap n) (v1Ap (n - 1)) (RAp (n + 1))
        (pAp n) (pAp (n - 1)) (pPoly (n + 1)))

/-- Definitional characterization for `IsDiscreteTumorSequence`. -/
theorem isDiscreteTumorSequence_def (a_s θ₁ b K δ₁ δ₂ w₁ w₂ β₁ D_p I T : ℝ)
    (M N : ℕ) (p₀ : ℝ → ℝ) (pPoly : ℕ → ℝ[X]) (pAp : ℕ → ℝ → ℝ) (v1Ap RAp : ℕ → ℝ) :
    IsDiscreteTumorSequence a_s θ₁ b K δ₁ δ₂ w₁ w₂ β₁ D_p I T M N p₀ pPoly pAp v1Ap RAp ↔
      0 < T ∧ 1 ≤ M ∧ RAp 0 = 1 ∧ pAp 0 = p₀ ∧
        (∀ n, n ≤ M → v1Ap n = discreteV1 b a_s θ₁ K δ₁ δ₂ w₁ w₂
          (meshPoint T M n) (RAp n) (pAp n)) ∧
        (∀ n, 1 ≤ n → n < M →
          pAp (n + 1) = (fun ρ ↦ (pPoly (n + 1)).eval ρ) ∧
          RAp (n + 1) = rStepUpdate (halfModifiedStep (timeStep T M))
            (RAp (n - 1)) (RAp n) (v1Ap n) ∧
          IsDiscretePStep b a_s K δ₁ w₁ β₁ I D_p N
            (meshPoint T M n) (meshPoint T M (n - 1))
            (halfModifiedStep (timeStep T M))
            (v1Ap n) (v1Ap (n - 1)) (RAp (n + 1))
            (pAp n) (pAp (n - 1)) (pPoly (n + 1))) :=
  Iff.rfl

end FullyDiscreteScheme

/-! ### Order of convergence and empirical ratio -/

section ConvergenceOrder

/-- Convergence of a sequence `x` to `xLim` with order `s`:
`∃ C > 0, ∀ n ≥ 1, |x n - xLim| ≤ C n^(-s)`. -/
def ConvergesWithOrder (x : ℕ → ℝ) (xLim s : ℝ) : Prop :=
  ∃ C > 0, ∀ n : ℕ, 1 ≤ n → |x n - xLim| ≤ C * (n : ℝ) ^ (-s)

/-- Definitional characterization for `ConvergesWithOrder`. -/
theorem convergesWithOrder_def (x : ℕ → ℝ) (xLim s : ℝ) :
    ConvergesWithOrder x xLim s ↔
      ∃ C > 0, ∀ n : ℕ, 1 ≤ n → |x n - xLim| ≤ C * (n : ℝ) ^ (-s) :=
  Iff.rfl

/-- Empirical order-of-convergence ratio `log(e₂ / e₁) / log(n₁ / n₂)`. -/
def empiricalOrderRatio (e1 e2 : ℝ) (n1 n2 : ℕ) : ℝ :=
  Real.log (e2 / e1) / Real.log ((n1 : ℝ) / n2)

/-- Definitional equality for `empiricalOrderRatio`. -/
theorem empiricalOrderRatio_def :
    empiricalOrderRatio = fun (e1 e2 : ℝ) (n1 n2 : ℕ) ↦
      Real.log (e2 / e1) / Real.log ((n1 : ℝ) / n2) := by rfl

/-- Application lemma for `empiricalOrderRatio`. -/
@[simp]
theorem empiricalOrderRatio_apply (e1 e2 : ℝ) (n1 n2 : ℕ) :
    empiricalOrderRatio e1 e2 n1 n2 = Real.log (e2 / e1) / Real.log ((n1 : ℝ) / n2) := by rfl

/-- Exact recovery of the order `s` from power-law errors `e_i = C * n_i^(-s)`. -/
theorem empiricalOrderRatio_pow {C s : ℝ} {n₁ n₂ : ℕ}
    (hC : 0 < C) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hne : n₁ ≠ n₂) :
    empiricalOrderRatio (C * (n₁ : ℝ) ^ (-s)) (C * (n₂ : ℝ) ^ (-s)) n₁ n₂ = s := by
  have hn1_pos : (0 : ℝ) < n₁ := by exact_mod_cast hn₁
  have hn2_pos : (0 : ℝ) < n₂ := by exact_mod_cast hn₂
  have hratio_pos : 0 < (n₁ : ℝ) / n₂ := div_pos hn1_pos hn2_pos
  have hratio_ne : (n₁ : ℝ) / n₂ ≠ 1 := by
    intro h
    have heq : (n₁ : ℝ) = n₂ := (div_eq_one_iff_eq hn2_pos.ne').mp h
    exact hne (Nat.cast_injective heq)
  have hlog_ne : Real.log ((n₁ : ℝ) / n₂) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hratio_pos hratio_ne
  have herr_eq : (C * (n₂ : ℝ) ^ (-s)) / (C * (n₁ : ℝ) ^ (-s)) = ((n₁ : ℝ) / n₂) ^ s := by
    rw [mul_div_mul_left _ _ hC.ne', Real.rpow_neg hn2_pos.le, Real.rpow_neg hn1_pos.le,
      inv_div_inv, Real.div_rpow hn1_pos.le hn2_pos.le]
  rw [empiricalOrderRatio_apply, herr_eq, Real.log_rpow hratio_pos,
    mul_div_cancel_right₀ _ hlog_ne]

end ConvergenceOrder

end Papers.arxiv_2203_16453
