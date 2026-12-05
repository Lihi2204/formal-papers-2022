module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh P. N. Le, Thuy T. Le, Loc H. Nguyen,
   "The Carleman convexification method for Hamilton-Jacobi equations on the whole space",
   arXiv:2206.09824, https://arxiv.org/abs/2206.09824, DOI:
   https://doi.org/10.1016/j.camwa.2024.02.021. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import PaperLib.Analysis.Viscosity.StationaryHJExt

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.Gradient

/-!
# Foundational Definitions, Radial Carleman Calculus, and Viscosity Solutions

Establishes the shared Euclidean objects, Carleman weight functions, radial differential
identities, polynomial Hamiltonian growth condition, and stationary Hamilton–Jacobi viscosity
solution predicates for `arXiv:2206.09824`:

* `carlemanRadius`, `carlemanWeight`, `carlemanHalfWeight`, `carlemanNegHalfWeight`: radial
  distance $r(\mathbf{x}) = \|\mathbf{x} - \mathbf{x}_0\|$ and Carleman exponential weights
  $e^{2\lambda r^{-\beta}}$, $e^{\pm \lambda r^{-\beta}}$.
* `domainRMin`, `domainRMax`: positive lower and upper bounds for $r(\mathbf{x})$ over
  $\overline{\Omega}$ when $\Omega$ is bounded, nonempty, and
  $\mathbf{x}_0 \notin \overline{\Omega}$.
* Radial calculus identities on $\mathbb{R}^d \setminus \{\mathbf{x}_0\}$ for $\nabla r$,
  $\nabla(r^p)$, $\nabla(e^{\pm \lambda r^{-\beta}})$,
  $\mathrm{div}(\mathbf{x} - \mathbf{x}_0)$, and
  $\mathrm{div}(r^p (\mathbf{x} - \mathbf{x}_0))$.
* `HasPolynomialGrowth`: Hamiltonian growth bound
  $|H(\mathbf{x}, \mathbf{p})| \le C \|\mathbf{p}\|^k$.
* `IsPaperViscositySubsolution`, `IsPaperViscositySupersolution`, `IsPaperViscositySolution`:
  the strict-extremum viscosity definitions, proved equivalent via
  `isPaperViscositySolution_iff_strictGlobal` to `Viscosity.IsStrictGlobalFirstOrderSolution`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.09824v1`):
* Section 1: equation `\eqref{growth}` (`HasPolynomialGrowth`), Problem 1.1, and Definition 1.1
  (`\label{def_viscos}`, `IsPaperViscositySolution`).
* Section 3: radial distance $r(\mathbf{x}) = |\mathbf{x} - \mathbf{x}_0|$ and
  Carleman weight derivatives in Theorem 3.1.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09824

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.PDE Topology Viscosity
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Carleman Radial Distance and Exponential Weights -/

section CarlemanWeights

variable {d : ℕ}

/-- Radial distance $r(\mathbf{x}) = \|\mathbf{x} - \mathbf{x}_0\|$ from an observation point
$\mathbf{x}_0 \in \mathbb{R}^d$. -/
@[expose]
def carlemanRadius (x₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x - x₀‖

/-- Carleman exponential weight function $e^{2\lambda r(\mathbf{x})^{-\beta}}$. -/
@[expose]
def carlemanWeight (lam β : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (2 * lam * (carlemanRadius x₀ x) ^ (-β))

/-- Half-exponent Carleman weight $e^{\lambda r(\mathbf{x})^{-\beta}}$. -/
@[expose]
def carlemanHalfWeight (lam β : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (lam * (carlemanRadius x₀ x) ^ (-β))

/-- Inverse half-exponent Carleman weight $e^{-\lambda r(\mathbf{x})^{-\beta}}$. -/
@[expose]
def carlemanNegHalfWeight (lam β : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-lam * (carlemanRadius x₀ x) ^ (-β))

@[simp]
theorem carlemanRadius_def (x₀ x : EuclideanSpace ℝ (Fin d)) :
    carlemanRadius x₀ x = ‖x - x₀‖ := rfl

@[simp]
theorem carlemanWeight_def (lam β : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    carlemanWeight lam β x₀ x = Real.exp (2 * lam * (carlemanRadius x₀ x) ^ (-β)) := rfl

@[simp]
theorem carlemanHalfWeight_def (lam β : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    carlemanHalfWeight lam β x₀ x = Real.exp (lam * (carlemanRadius x₀ x) ^ (-β)) := rfl

@[simp]
theorem carlemanNegHalfWeight_def (lam β : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    carlemanNegHalfWeight lam β x₀ x = Real.exp (-lam * (carlemanRadius x₀ x) ^ (-β)) := rfl

/-- Positivity of `carlemanRadius` away from `x₀`. -/
theorem carlemanRadius_pos {x₀ x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ x₀) :
    0 < carlemanRadius x₀ x :=
  norm_pos_iff.mpr (sub_ne_zero.mpr hx)

/-- Strict positivity of `carlemanWeight`. -/
theorem carlemanWeight_pos (lam β : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    0 < carlemanWeight lam β x₀ x :=
  Real.exp_pos _

/-- Strict positivity of `carlemanHalfWeight`. -/
theorem carlemanHalfWeight_pos (lam β : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    0 < carlemanHalfWeight lam β x₀ x :=
  Real.exp_pos _

/-- Strict positivity of `carlemanNegHalfWeight`. -/
theorem carlemanNegHalfWeight_pos (lam β : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    0 < carlemanNegHalfWeight lam β x₀ x :=
  Real.exp_pos _

/-- Square of `carlemanHalfWeight` equals `carlemanWeight`. -/
theorem carlemanHalfWeight_sq (lam β : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    (carlemanHalfWeight lam β x₀ x) ^ 2 = carlemanWeight lam β x₀ x := by
  simp only [carlemanHalfWeight_def, carlemanWeight_def, ← Real.exp_nat_mul]
  congr 1; ring

/-- Product of `carlemanHalfWeight` and `carlemanNegHalfWeight` is `1`. -/
theorem carlemanHalfWeight_mul_negHalfWeight (lam β : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    carlemanHalfWeight lam β x₀ x * carlemanNegHalfWeight lam β x₀ x = 1 := by
  simp only [carlemanHalfWeight_def, carlemanNegHalfWeight_def, ← Real.exp_add]
  have h0 : lam * carlemanRadius x₀ x ^ (-β) + -lam * carlemanRadius x₀ x ^ (-β) = 0 := by ring
  rw [h0, Real.exp_zero]

/-- Product of `carlemanWeight` and `carlemanNegHalfWeight` is `carlemanHalfWeight`. -/
theorem carlemanWeight_mul_negHalfWeight (lam β : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    carlemanWeight lam β x₀ x * carlemanNegHalfWeight lam β x₀ x =
      carlemanHalfWeight lam β x₀ x := by
  rw [← carlemanHalfWeight_sq, sq, mul_assoc, carlemanHalfWeight_mul_negHalfWeight, mul_one]

/-- Minimum radial distance
$r_{\min} = \inf_{\mathbf{x} \in \overline{\Omega}} \|\mathbf{x} - \mathbf{x}_0\|$. -/
def domainRMin (Ω : Set (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf (carlemanRadius x₀ '' closure Ω)

/-- Maximum radial distance
$R = \sup_{\mathbf{x} \in \overline{\Omega}} \|\mathbf{x} - \mathbf{x}_0\|$. -/
def domainRMax (Ω : Set (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup (carlemanRadius x₀ '' closure Ω)

/-- Continuity of `carlemanRadius x₀`. -/
theorem continuous_carlemanRadius (x₀ : EuclideanSpace ℝ (Fin d)) :
    Continuous (carlemanRadius x₀) :=
  continuous_norm.comp (continuous_id.sub continuous_const)

/-- Lower bound `domainRMin Ω x₀ ≤ carlemanRadius x₀ x` for `x ∈ closure Ω`. -/
theorem domainRMin_le (x₀ : EuclideanSpace ℝ (Fin d)) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    domainRMin Ω x₀ ≤ carlemanRadius x₀ x := by
  refine csInf_le ?_ ⟨x, hx, rfl⟩
  exact ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _⟩

/-- Upper bound `carlemanRadius x₀ x ≤ domainRMax Ω x₀` for `x ∈ closure Ω`. -/
theorem le_domainRMax {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    (x₀ : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    carlemanRadius x₀ x ≤ domainRMax Ω x₀ := by
  refine le_csSup ?_ ⟨x, hx, rfl⟩
  exact (hΩ_bdd.isCompact_closure.image (continuous_carlemanRadius x₀)).bddAbove

/-- Strict positivity of `domainRMin Ω x₀` when `Ω` is bounded, nonempty, and
`x₀ ∉ closure Ω`. -/
theorem domainRMin_pos {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω) :
    0 < domainRMin Ω x₀ := by
  have hne_img : (carlemanRadius x₀ '' closure Ω).Nonempty :=
    (hΩ_ne.mono subset_closure).image _
  obtain ⟨y, hy_cl, hy_eq⟩ :=
    (hΩ_bdd.isCompact_closure.image (continuous_carlemanRadius x₀)).sInf_mem hne_img
  rw [domainRMin, ← hy_eq]
  exact carlemanRadius_pos fun h ↦ hx₀ (h ▸ hy_cl)

/-- Upper bound `domainRMin Ω x₀ ≤ domainRMax Ω x₀` for nonempty bounded domains. -/
theorem domainRMin_le_domainRMax {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) (x₀ : EuclideanSpace ℝ (Fin d)) :
    domainRMin Ω x₀ ≤ domainRMax Ω x₀ := by
  obtain ⟨x, hx⟩ := hΩ_ne
  exact (domainRMin_le x₀ (subset_closure hx)).trans
    (le_domainRMax hΩ_bdd x₀ (subset_closure hx))

/-- Uniform lower bound on `carlemanWeight` over `closure Ω` for `lam ≥ 0` and `β ≥ 0`. -/
theorem carlemanWeight_ge_on_closure {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 ≤ β)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    Real.exp (2 * lam * (domainRMax Ω x₀) ^ (-β)) ≤ carlemanWeight lam β x₀ x := by
  have hr_pos : 0 < carlemanRadius x₀ x :=
    (domainRMin_pos hΩ_bdd hΩ_ne hx₀).trans_le (domainRMin_le x₀ hx)
  have hr_le : carlemanRadius x₀ x ≤ domainRMax Ω x₀ := le_domainRMax hΩ_bdd x₀ hx
  rw [carlemanWeight_def, Real.exp_le_exp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos hr_pos hr_le (neg_nonpos.mpr hβ)

/-- Uniform upper bound on `carlemanWeight` over `closure Ω` for `lam ≥ 0` and `β ≥ 0`. -/
theorem carlemanWeight_le_on_closure {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 ≤ β)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    carlemanWeight lam β x₀ x ≤ Real.exp (2 * lam * (domainRMin Ω x₀) ^ (-β)) := by
  have hrmin_pos : 0 < domainRMin Ω x₀ := domainRMin_pos hΩ_bdd hΩ_ne hx₀
  have hrmin_le : domainRMin Ω x₀ ≤ carlemanRadius x₀ x := domainRMin_le x₀ hx
  rw [carlemanWeight_def, Real.exp_le_exp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos hrmin_pos hrmin_le (neg_nonpos.mpr hβ)

end CarlemanWeights

/-! ### Section 2: Radial Differential Calculus on `ℝ^d \ {x₀}` -/

section RadialCalculus

variable {d : ℕ}

/-- Smoothness of `carlemanRadius x₀` away from `x₀`. -/
theorem contDiffAt_carlemanRadius {x₀ x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ x₀) :
    ContDiffAt ℝ ∞ (carlemanRadius x₀) x :=
  (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hx)

/-- Smoothness of `x ↦ (carlemanRadius x₀ x) ^ p` away from `x₀`. -/
theorem contDiffAt_carlemanRadius_rpow {x₀ x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ x₀) (p : ℝ) :
    ContDiffAt ℝ ∞ (fun y ↦ (carlemanRadius x₀ y) ^ p) x :=
  (contDiffAt_carlemanRadius hx).rpow contDiffAt_const (carlemanRadius_pos hx).ne'

/-- Smoothness of `carlemanNegHalfWeight lam β x₀` away from `x₀`. -/
theorem contDiffAt_carlemanNegHalfWeight (lam β : ℝ) {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ x₀) :
    ContDiffAt ℝ ∞ (carlemanNegHalfWeight lam β x₀) x :=
  ((contDiffAt_carlemanRadius_rpow hx (-β)).const_smul (-lam)).exp

/-- Smoothness of `carlemanWeight lam β x₀` away from `x₀`. -/
theorem contDiffAt_carlemanWeight (lam β : ℝ) {x₀ x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ x₀) :
    ContDiffAt ℝ ∞ (carlemanWeight lam β x₀) x :=
  ((contDiffAt_carlemanRadius_rpow hx (-β)).const_smul (2 * lam)).exp

private theorem hasDerivAt_comp_hasGradientAt {g : ℝ → ℝ} {g' : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {f' x : EuclideanSpace ℝ (Fin d)}
    (hg : HasDerivAt g g' (f x)) (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ g (f y)) (g' • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  refine (hg.hasFDerivAt.comp x hf).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, mul_comm]

/-- Gradient of `carlemanRadius x₀` at `x ≠ x₀`:
$\nabla r(\mathbf{x}) = r(\mathbf{x})^{-1}(\mathbf{x} - \mathbf{x}_0)$. -/
theorem gradient_carlemanRadius {x₀ x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ x₀) :
    gradient (carlemanRadius x₀) x = (carlemanRadius x₀ x)⁻¹ • (x - x₀) := by
  have hsub : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x₀‖ ^ (2 : ℕ))
      ((2 : ℝ) • (x - x₀)) x := by
    have hsq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x₀‖ ^ (2 : ℕ)) =
        fun y ↦ ⟪y - x₀, y - x₀⟫_ℝ :=
      funext fun y ↦ real_inner_self_eq_norm_sq (y - x₀) |>.symm
    rw [hsq, hasGradientAt_iff_hasFDerivAt]
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x₀)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
      (hasFDerivAt_id x).sub_const x₀
    convert hfd.inner ℝ hfd using 1
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply,
      real_inner_smul_right, real_inner_comm v]
    ring
  have hr_pos : 0 < carlemanRadius x₀ x := carlemanRadius_pos hx
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x - x₀‖ ^ (2 : ℕ))))
      (‖x - x₀‖ ^ (2 : ℕ)) :=
    Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)))
  have hcomp := hasDerivAt_comp_hasGradientAt hsqrt hsub
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (‖y - x₀‖ ^ (2 : ℕ))) =
      carlemanRadius x₀ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg _)
  rw [heq] at hcomp
  rw [hcomp.gradient, Real.sqrt_sq (norm_nonneg _), smul_smul]
  congr 1
  rw [← carlemanRadius_def]
  field_simp [hr_pos.ne']

/-- Gradient of `y ↦ (carlemanRadius x₀ y) ^ p` at `x ≠ x₀`:
$\nabla(r^p)(\mathbf{x}) = p\, r(\mathbf{x})^{p - 2}(\mathbf{x} - \mathbf{x}_0)$. -/
theorem gradient_carlemanRadius_rpow {x₀ x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ x₀) (p : ℝ) :
    gradient (fun y ↦ (carlemanRadius x₀ y) ^ p) x =
      (p * (carlemanRadius x₀ x) ^ (p - 2)) • (x - x₀) := by
  have hr : HasGradientAt (carlemanRadius x₀) ((carlemanRadius x₀ x)⁻¹ • (x - x₀)) x := by
    rw [← gradient_carlemanRadius hx]
    exact ((contDiffAt_carlemanRadius hx).differentiableAt (by simp)).hasGradientAt
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * (carlemanRadius x₀ x) ^ (p - 1))
      (carlemanRadius x₀ x) :=
    Real.hasDerivAt_rpow_const (Or.inl (carlemanRadius_pos hx).ne')
  have hcomp := hasDerivAt_comp_hasGradientAt hp hr
  rw [hcomp.gradient, smul_smul]
  congr 1
  have hr_pos : 0 < carlemanRadius x₀ x := carlemanRadius_pos hx
  have hrpow : (carlemanRadius x₀ x) ^ (p - 1) * (carlemanRadius x₀ x)⁻¹ =
      (carlemanRadius x₀ x) ^ (p - 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hr_pos]
    congr 1; ring
  calc p * (carlemanRadius x₀ x) ^ (p - 1) * (carlemanRadius x₀ x)⁻¹
      = p * ((carlemanRadius x₀ x) ^ (p - 1) * (carlemanRadius x₀ x)⁻¹) := by ring
    _ = p * (carlemanRadius x₀ x) ^ (p - 2) := by rw [hrpow]

/-- Gradient of `carlemanNegHalfWeight lam β x₀` at `x ≠ x₀`:
$\nabla(e^{-\lambda r^{-\beta}}) =
\lambda \beta r^{-\beta - 2} e^{-\lambda r^{-\beta}}(\mathbf{x} - \mathbf{x}_0)$. -/
theorem gradient_carlemanNegHalfWeight (lam β : ℝ) {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ x₀) :
    gradient (carlemanNegHalfWeight lam β x₀) x =
      (lam * β * (carlemanRadius x₀ x) ^ (-β - 2) *
        carlemanNegHalfWeight lam β x₀ x) • (x - x₀) := by
  have hrp : HasGradientAt (fun y ↦ (carlemanRadius x₀ y) ^ (-β))
      ((-β * (carlemanRadius x₀ x) ^ (-β - 2)) • (x - x₀)) x := by
    rw [← gradient_carlemanRadius_rpow hx (-β)]
    exact ((contDiffAt_carlemanRadius_rpow hx (-β)).differentiableAt (by simp)).hasGradientAt
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t))
      (Real.exp (-lam * (carlemanRadius x₀ x) ^ (-β)) * (-lam))
      ((carlemanRadius x₀ x) ^ (-β)) := by
    simpa using ((hasDerivAt_id ((carlemanRadius x₀ x) ^ (-β))).const_mul (-lam)).exp
  have hcomp := hasDerivAt_comp_hasGradientAt hexp hrp
  change gradient (fun y ↦ Real.exp (-lam * carlemanRadius x₀ y ^ (-β))) x = _
  rw [hcomp.gradient, smul_smul]
  congr 1
  simp only [carlemanNegHalfWeight_def]
  ring

/-- Gradient of `carlemanWeight lam β x₀` at `x ≠ x₀`:
$\nabla(e^{2\lambda r^{-\beta}}) =
-2\lambda \beta r^{-\beta - 2} e^{2\lambda r^{-\beta}}(\mathbf{x} - \mathbf{x}_0)$. -/
theorem gradient_carlemanWeight (lam β : ℝ) {x₀ x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ x₀) :
    gradient (carlemanWeight lam β x₀) x =
      (-2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2) *
        carlemanWeight lam β x₀ x) • (x - x₀) := by
  have h := gradient_carlemanNegHalfWeight (-2 * lam) β hx
  have heq : carlemanNegHalfWeight (-2 * lam) β x₀ = carlemanWeight lam β x₀ := by
    ext y
    simp only [carlemanNegHalfWeight_def, carlemanWeight_def]
    congr 1; ring
  rw [heq] at h
  rw [h]

/-- Divergence of the radial vector field `y ↦ y - x₀` on `ℝ^d` equals `d`. -/
theorem divVec_radial_sub (x₀ x : EuclideanSpace ℝ (Fin d)) :
    divVec (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x₀) x = (d : ℝ) := by
  rw [divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)]
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x₀) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
    ((hasFDerivAt_id x).sub_const x₀).fderiv
  simp [hfd]

/-- Divergence of `y ↦ (carlemanRadius x₀ y) ^ p • (y - x₀)` at `x ≠ x₀`:
$\mathrm{div}(r^p (\mathbf{x} - \mathbf{x}_0)) = (p + d) r(\mathbf{x})^p$. -/
theorem divVec_rpow_smul_radial_sub {x₀ x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ x₀) (p : ℝ) :
    divVec (fun y ↦ (carlemanRadius x₀ y) ^ p • (y - x₀)) x =
      (p + d) * (carlemanRadius x₀ x) ^ p := by
  have hf : DifferentiableAt ℝ (fun y ↦ (carlemanRadius x₀ y) ^ p) x :=
    (contDiffAt_carlemanRadius_rpow hx p).differentiableAt (by simp)
  have hV : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x₀) x :=
    differentiableAt_id.sub (differentiableAt_const x₀)
  rw [divVec_smul_fun hf hV, gradient_carlemanRadius_rpow hx p, divVec_radial_sub x₀ x,
    real_inner_smul_left, real_inner_self_eq_norm_sq, ← carlemanRadius_def]
  have hr_pos : 0 < carlemanRadius x₀ x := carlemanRadius_pos hx
  have hrpow : (carlemanRadius x₀ x) ^ (p - 2) * (carlemanRadius x₀ x) ^ 2 =
      (carlemanRadius x₀ x) ^ p := by
    rw [← Real.rpow_natCast (carlemanRadius x₀ x) 2, ← Real.rpow_add hr_pos]
    congr 1; norm_num
  calc p * (carlemanRadius x₀ x) ^ (p - 2) * (carlemanRadius x₀ x) ^ 2 +
        (carlemanRadius x₀ x) ^ p * (d : ℝ)
      = p * ((carlemanRadius x₀ x) ^ (p - 2) * (carlemanRadius x₀ x) ^ 2) +
        (d : ℝ) * (carlemanRadius x₀ x) ^ p := by ring
    _ = (p + d) * (carlemanRadius x₀ x) ^ p := by rw [hrpow]; ring

end RadialCalculus

/-! ### Section 2.5: Local Congruence and $C^n(\overline{\Omega})$ Cutoff Extension -/

section CutoffExtension

/-- Neighborhood congruence for `gradient` on Hilbert spaces. -/
theorem gradient_eq_of_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {f g : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] g) :
    gradient f x = gradient g x := by
  simp only [gradient]
  rw [h.fderiv_eq]

/-- Smooth cutoff extension of a function `f` satisfying `ContDiffAt ℝ n f x` at every point of
`closure Ω` (for bounded `Ω ⊂ ℝ^d`) to a globally `ContDiff ℝ n` function agreeing with `f` on a
neighborhood of every point of `closure Ω`. -/
theorem exists_global_contDiff_of_contDiffAt_closure {d n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ n f x) :
    ∃ f_ext : EuclideanSpace ℝ (Fin d) → F,
      ContDiff ℝ n f_ext ∧ ∀ x ∈ closure Ω, f_ext =ᶠ[𝓝 x] f := by
  classical
  rcases Set.eq_empty_or_nonempty (closure Ω) with hK_empty | hK_ne
  · refine ⟨fun _ ↦ 0, contDiff_const, fun x hx ↦ ?_⟩
    rw [hK_empty] at hx
    exact False.elim hx
  · let W : Set (EuclideanSpace ℝ (Fin d)) := {z | ContDiffAt ℝ (n : ℕ∞ω) f z}
    have hW_open : IsOpen W := isOpen_iff_mem_nhds.mpr fun z hz ↦ hz.eventually (by simp)
    have hKW : closure Ω ⊆ W := fun x hx ↦ hf x hx
    obtain ⟨g, hg_supp, hg_cd, hg_rng⟩ := hW_open.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
    have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ (hg_rng (Set.mem_range_self x)).1
    obtain ⟨x_min, hx_min_mem, hx_min_le⟩ :=
      hΩ_bdd.isCompact_closure.exists_isMinOn hK_ne hg_cd.continuous.continuousOn
    let m : ℝ := g x_min
    have hm_pos : 0 < m := by
      have hxW : x_min ∈ Function.support g := hg_supp.symm ▸ hKW hx_min_mem
      exact lt_of_le_of_ne (hg_nonneg x_min) (Ne.symm hxW)
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ Real.smoothTransition (3 * (g x / m) - 1)
    have hψ_cd : ContDiff ℝ (∞ : ℕ∞ω) ψ :=
      Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul (hg_cd.div_const m)).sub contDiff_const)
    let f_ext : EuclideanSpace ℝ (Fin d) → F := fun x ↦ ψ x • f x
    have hf_ext_cd : ContDiff ℝ n f_ext := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hxW : x ∈ W
      · exact (hψ_cd.contDiffAt.of_le (by simp)).smul hxW
      · have hgx0 : g x = 0 := by
          by_contra hne
          exact hxW (hg_supp ▸ hne)
        have hlt : g x < m / 3 := by linarith
        have hev0 : ∀ᶠ y in 𝓝 x, ψ y = 0 := by
          filter_upwards [hg_cd.continuous.continuousAt.eventually
            (Iio_mem_nhds hlt)] with y hy
          have harg : 3 * (g y / m) - 1 ≤ 0 := by
            have : g y / m < 1 / 3 := by
              rw [div_lt_iff₀ hm_pos]
              linarith
            linarith
          exact Real.smoothTransition.zero_of_nonpos harg
        have hev_zero : f_ext =ᶠ[𝓝 x] fun _ ↦ (0 : F) :=
          hev0.mono fun y hy ↦ by simp [f_ext, hy]
        exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq hev_zero
    refine ⟨f_ext, hf_ext_cd, fun x hx ↦ ?_⟩
    have hx_ge : m ≤ g x := hx_min_le hx
    have hlt : (2 / 3 : ℝ) * m < g x := by linarith
    have hev1 : ∀ᶠ y in 𝓝 x, ψ y = 1 := by
      filter_upwards [hg_cd.continuous.continuousAt.eventually
        (Ioi_mem_nhds hlt)] with y hy
      have harg : 1 ≤ 3 * (g y / m) - 1 := by
        have : 2 / 3 < g y / m := by
          rw [lt_div_iff₀ hm_pos]
          linarith
        linarith
      exact Real.smoothTransition.one_of_one_le harg
    exact hev1.mono fun y hy ↦ by simp [f_ext, hy]

end CutoffExtension

/-! ### Section 3: Polynomial Growth Condition and Viscosity Solutions -/

section ProblemAndViscosity

variable {d : ℕ}

/-- Polynomial growth condition for a Hamiltonian
$H \colon \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$:
$|H(\mathbf{x}, \mathbf{p})| \le C \|\mathbf{p}\|^k$
for all $\mathbf{x}, \mathbf{p} \in \mathbb{R}^d$. -/
@[expose]
def HasPolynomialGrowth (C k : ℝ)
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 ≤ C ∧ 0 < k ∧ ∀ x p : EuclideanSpace ℝ (Fin d), |H (x, p)| ≤ C * ‖p‖ ^ k

theorem hasPolynomialGrowth_def (C k : ℝ)
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    HasPolynomialGrowth C k H =
      (0 ≤ C ∧ 0 < k ∧ ∀ x p : EuclideanSpace ℝ (Fin d), |H (x, p)| ≤ C * ‖p‖ ^ k) := rfl

@[simp]
theorem hasPolynomialGrowth_iff {C k : ℝ}
    {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} :
    HasPolynomialGrowth C k H ↔
      0 ≤ C ∧ 0 < k ∧ ∀ x p : EuclideanSpace ℝ (Fin d), |H (x, p)| ≤ C * ‖p‖ ^ k :=
  Iff.rfl

/-- Stationary Hamilton–Jacobi operator
$F_H(\mathbf{x}, s, \mathbf{p}) = \lambda s + H(\mathbf{x}, \mathbf{p})$ on $\mathbb{R}^d$. -/
@[expose]
def stationaryHJOperator (lam : ℝ)
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  lam * z.2.1 + H (z.1, z.2.2)

@[simp]
theorem stationaryHJOperator_apply (lam : ℝ)
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    stationaryHJOperator lam H (x, s, p) = lam * s + H (x, p) := rfl

/-- Strict global viscosity subsolution: $u \in C(\mathbb{R}^d)$ is a viscosity subsolution of
$F(\mathbf{x}, u, \nabla u) = 0$ if for every $\varphi \in C^1(\mathbb{R}^d)$ and
$\mathbf{x}_0 \in \mathbb{R}^d$ at which $u - \varphi$ attains a strict global maximum,
$F(\mathbf{x}_0, u(\mathbf{x}_0), \nabla \varphi(\mathbf{x}_0)) \le 0$. -/
@[expose]
def IsPaperViscositySubsolution
    (F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Continuous u ∧
    ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)),
      ContDiff ℝ 1 φ →
      (∀ x : EuclideanSpace ℝ (Fin d), x ≠ x₀ → u x - φ x < u x₀ - φ x₀) →
      F (x₀, u x₀, gradient φ x₀) ≤ 0

/-- Strict global viscosity supersolution: $u \in C(\mathbb{R}^d)$ is a viscosity supersolution of
$F(\mathbf{x}, u, \nabla u) = 0$ if for every $\varphi \in C^1(\mathbb{R}^d)$ and
$\mathbf{x}_0 \in \mathbb{R}^d$ at which $u - \varphi$ attains a strict global minimum,
$F(\mathbf{x}_0, u(\mathbf{x}_0), \nabla \varphi(\mathbf{x}_0)) \ge 0$. -/
@[expose]
def IsPaperViscositySupersolution
    (F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Continuous u ∧
    ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)),
      ContDiff ℝ 1 φ →
      (∀ x : EuclideanSpace ℝ (Fin d), x ≠ x₀ → u x₀ - φ x₀ < u x - φ x) →
      0 ≤ F (x₀, u x₀, gradient φ x₀)

/-- Strict global viscosity solution: $u$ is both a viscosity subsolution and a viscosity
supersolution of $F(\mathbf{x}, u, \nabla u) = 0$ on $\mathbb{R}^d$. -/
@[expose]
def IsPaperViscositySolution
    (F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsPaperViscositySubsolution F u ∧ IsPaperViscositySupersolution F u

/-- Equivalence of `IsPaperViscositySubsolution` with
`Viscosity.IsStrictGlobalFirstOrderSubsolution`. -/
theorem isPaperViscositySubsolution_iff_strictGlobal
    {F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPaperViscositySubsolution F u ↔ IsStrictGlobalFirstOrderSubsolution F u := by
  rw [IsPaperViscositySubsolution, isStrictGlobalFirstOrderSubsolution_def]

/-- Equivalence of `IsPaperViscositySupersolution` with
`Viscosity.IsStrictGlobalFirstOrderSupersolution`. -/
theorem isPaperViscositySupersolution_iff_strictGlobal
    {F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPaperViscositySupersolution F u ↔ IsStrictGlobalFirstOrderSupersolution F u := by
  rw [IsPaperViscositySupersolution, isStrictGlobalFirstOrderSupersolution_def]

/-- Equivalence of `IsPaperViscositySolution` with
`Viscosity.IsStrictGlobalFirstOrderSolution`. -/
theorem isPaperViscositySolution_iff_strictGlobal
    {F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPaperViscositySolution F u ↔ IsStrictGlobalFirstOrderSolution F u := by
  rw [IsPaperViscositySolution, isStrictGlobalFirstOrderSolution_def,
    isPaperViscositySubsolution_iff_strictGlobal,
    isPaperViscositySupersolution_iff_strictGlobal]

end ProblemAndViscosity

end Papers.arxiv_2206_09824
