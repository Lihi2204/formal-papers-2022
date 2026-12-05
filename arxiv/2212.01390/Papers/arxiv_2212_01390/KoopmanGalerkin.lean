module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Pasiecznik, Simone Servadio, Richard
   Linares, "A Lambert's Problem Solution via the Koopman Operator with Orthogonal Polynomials",
   arXiv:2212.01390 (v1), https://arxiv.org/abs/2212.01390. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import PaperLib.Dynamics.Semigroup.Koopman
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2212_01390.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Koopman Operator Theory, Galerkin Legendre Projection, and State Transition Matrices

Formalizes Section 2 of Pasiecznik, Servadio, and Linares (*A Lambert's Problem Solution via the
Koopman Operator with Orthogonal Polynomials*, `arXiv:2212.01390v1`, Eqs. (1)–(20)):
1. Autonomous ODEs (`Defs.IsAutonomousOdeSol`), matrix-exponential ODE solutions
   `isAutonomousOdeSol_exp_mulVec`, infinitesimal Koopman generator `koopmanGenerator`
   (identified with `Dynamics.koopmanLieDeriv`), linearity, Leibniz rule, partial-derivative
   expansion, and bridge to `Dynamics.Semigroup.HasKoopmanGenerator`.
2. Scalar and vector complex/real Koopman eigenfunctions, bridge to
   `Dynamics.Semigroup.IsKoopmanGenEigenfunction`, and modal superposition.
3. Multivariate orthonormal Legendre basis `legendreBasis` on `[-1, 1]^d`, bridges to
   `Polynomial.tensorLebesgueLegendreFun` and `Dynamics.galerkinKoopmanMatrix` on `unitCube`,
   and exact matrix-exponential evolution on Koopman-invariant and semiflow subspaces.
4. Left-eigenvector diagonalization `P * K = Λ * P`, Koopman modes `B`, observable projections
   `A`, orthonormal coefficient recovery, modal evolution, Fréchet-derivative state transition
   matrix (STM), and concrete non-vacuity witnesses.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix MeasureTheory NormedSpace Polynomial TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2212_01390

/-! ### 1. Autonomous ODEs and the Infinitesimal Koopman Generator -/

section KoopmanGenerator

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The infinitesimal Koopman generator associated with an autonomous vector field `f : E → E`,
acting on a differentiable observable `g : E → F` by `𝒦(g)(x) = (∇ₓ g(x)) f(x)`. -/
noncomputable def koopmanGenerator (f : E → E) (g : E → F) (x : E) : F :=
  Dynamics.koopmanLieDeriv f g x

/-- Definitional equation for `koopmanGenerator`. -/
theorem koopmanGenerator_def (f : E → E) (g : E → F) (x : E) :
    koopmanGenerator f g x = fderiv ℝ g x (f x) := rfl

/-- Exact identification of `koopmanGenerator` with `Dynamics.koopmanLieDeriv`. -/
theorem koopmanGenerator_eq_koopmanLieDeriv (f : E → E) (g : E → F) :
    koopmanGenerator f g = Dynamics.koopmanLieDeriv f g := rfl

/-- Coordinate partial-derivative expansion of `koopmanGenerator` (Eq. (3)). -/
theorem koopmanGenerator_eq_sum_partial {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ))
    {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (hg : DifferentiableAt ℝ g x) :
    koopmanGenerator f g x =
      ∑ j : Fin d, deriv (fun s ↦ g (Function.update x j s)) (x j) * f x j :=
  Dynamics.koopmanLieDeriv_eq_sum_partial f hg

/-- Chain-rule evolution of an observable along an autonomous ODE solution:
`(d/dt) g(x(t)) = 𝒦(g)(x(t)) = (∇ₓ g(x(t))) f(x(t))`. -/
theorem hasDerivAt_comp_of_isAutonomousOdeSol {f : E → E} {x : ℝ → E}
    (hx : IsAutonomousOdeSol f x) {g : E → F} {t : ℝ} (hg : DifferentiableAt ℝ g (x t)) :
    HasDerivAt (fun s : ℝ ↦ g (x s)) (koopmanGenerator f g (x t)) t :=
  hg.hasFDerivAt.comp_hasDerivAt t (hx t)

/-- Additivity of the infinitesimal Koopman generator on differentiable observables. -/
theorem koopmanGenerator_add {f : E → E} {g₁ g₂ : E → F} {x : E}
    (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x) :
    koopmanGenerator f (g₁ + g₂) x = koopmanGenerator f g₁ x + koopmanGenerator f g₂ x := by
  rw [koopmanGenerator_def, (hg₁.hasFDerivAt.add hg₂.hasFDerivAt).fderiv]
  rfl

/-- Scalar homogeneity of the infinitesimal Koopman generator. -/
theorem koopmanGenerator_smul {f : E → E} {g : E → F} {x : E} (c : ℝ)
    (hg : DifferentiableAt ℝ g x) :
    koopmanGenerator f (c • g) x = c • koopmanGenerator f g x := by
  rw [koopmanGenerator_def, (hg.hasFDerivAt.const_smul c).fderiv]
  rfl

/-- Leibniz product rule for the infinitesimal Koopman generator on scalar real observables. -/
theorem koopmanGenerator_mul {f : E → E} {g₁ g₂ : E → ℝ} {x : E}
    (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x) :
    koopmanGenerator f (g₁ * g₂) x =
      koopmanGenerator f g₁ x * g₂ x + g₁ x * koopmanGenerator f g₂ x := by
  rw [koopmanGenerator_def, (hg₁.hasFDerivAt.mul hg₂.hasFDerivAt).fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    koopmanGenerator_def]
  ring

/-- Bridge to `Dynamics.Semigroup.HasKoopmanGenerator`: if `Φ` is a global flow of `f` with
`Φ 0 y = y`, then every differentiable observable `g` has Koopman generator
`koopmanGenerator f g`. -/
theorem hasKoopmanGenerator_of_isFlow {f : E → E} {Φ : ℝ → E → E}
    (hΦ₀ : ∀ y : E, Φ 0 y = y) (hΦ : ∀ y : E, IsAutonomousOdeSol f (fun t ↦ Φ t y))
    {g : E → F} (hg : Differentiable ℝ g) :
    Dynamics.Semigroup.HasKoopmanGenerator Φ g (koopmanGenerator f g) := by
  intro y
  have hd := (hasDerivAt_comp_of_isAutonomousOdeSol (hΦ y) (hg (Φ 0 y))).hasDerivWithinAt
    (s := Set.Ici (0 : ℝ))
  rwa [hΦ₀ y] at hd

/-- Matrix-exponential trajectories `t ↦ exp(t • A) *ᵥ x₀` are global solutions to the linear
autonomous ODE `x' = A *ᵥ x`. -/
theorem isAutonomousOdeSol_exp_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) :
    IsAutonomousOdeSol (A.mulVec) (fun t : ℝ ↦ NormedSpace.exp (t • A) *ᵥ x₀) := by
  open scoped Matrix.Norms.Operator in
  intro t
  let evalVec : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun M ↦ M *ᵥ x₀
      map_add' := fun M N ↦ Matrix.add_mulVec M N x₀
      map_smul' := fun r M ↦ Matrix.smul_mulVec r M x₀ }
  let evalCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ) :=
    evalVec.toContinuousLinearMap
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  have hcomp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ x₀)
      ((A * NormedSpace.exp (t • A)) *ᵥ x₀) t :=
    evalCLM.hasFDerivAt.comp_hasDerivAt t hexp
  exact hcomp.congr_deriv (Matrix.mulVec_mulVec x₀ A (NormedSpace.exp (t • A))).symm

end KoopmanGenerator

/-! ### 2. Koopman Eigenfunctions and Exponential Modal Evolution -/

section Eigenfunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A differentiable observable `φ : E → ℂ` is a complex Koopman eigenfunction of `f` with
eigenvalue `lam : ℂ` if `𝒦(φ)(x) = lam * φ(x)` everywhere. -/
def IsComplexKoopmanEigenfunction (f : E → E) (φ : E → ℂ) (lam : ℂ) : Prop :=
  ∀ x : E, koopmanGenerator f φ x = lam * φ x

/-- Definitional equation for `IsComplexKoopmanEigenfunction`. -/
theorem isComplexKoopmanEigenfunction_def (f : E → E) (φ : E → ℂ) (lam : ℂ) :
    IsComplexKoopmanEigenfunction f φ lam = ∀ x : E, koopmanGenerator f φ x = lam * φ x := rfl

/-- Bridge from `IsComplexKoopmanEigenfunction` along a global ODE flow `Φ` to
`Dynamics.Semigroup.IsKoopmanGenEigenfunction`. -/
theorem isKoopmanGenEigenfunction_of_isComplexKoopmanEigenfunction
    {f : E → E} {Φ : ℝ → E → E} {φ : E → ℂ} {lam : ℂ}
    (hΦ₀ : ∀ y : E, Φ 0 y = y) (hΦ : ∀ y : E, IsAutonomousOdeSol f (fun t ↦ Φ t y))
    (hφ_diff : Differentiable ℝ φ) (hφ_eig : IsComplexKoopmanEigenfunction f φ lam) :
    Dynamics.Semigroup.IsKoopmanGenEigenfunction Φ φ lam := by
  have hgen := hasKoopmanGenerator_of_isFlow hΦ₀ hΦ hφ_diff
  have heq : koopmanGenerator f φ = lam • φ := funext hφ_eig
  rwa [Dynamics.Semigroup.isKoopmanGenEigenfunction_iff, ← heq]

/-- Exact exponential evolution of a complex Koopman eigenfunction along an autonomous ODE
solution: `φ(x(t)) = exp(lam * (t - t₀)) * φ(x(t₀))`. -/
theorem eigenfunction_evol_complex {f : E → E} {x : ℝ → E} (hx : IsAutonomousOdeSol f x)
    {φ : E → ℂ} {lam : ℂ} (hφ_diff : Differentiable ℝ φ)
    (hφ_eig : IsComplexKoopmanEigenfunction f φ lam) (t t₀ : ℝ) :
    φ (x t) = Complex.exp (lam * ↑(t - t₀)) * φ (x t₀) := by
  let ψ : ℝ → ℂ := fun s ↦ Complex.exp (-lam * ((s : ℂ) - (t₀ : ℂ))) * φ (x s)
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ 0 s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) - (t₀ : ℂ)) 1 s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).sub_const (t₀ : ℂ)
    have h2 : HasDerivAt (fun u : ℝ ↦ -lam * ((u : ℂ) - (t₀ : ℂ))) (-lam) s := by
      simpa only [mul_one] using h1.const_mul (-lam)
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-lam * ((u : ℂ) - (t₀ : ℂ))))
        (Complex.exp (-lam * ((s : ℂ) - (t₀ : ℂ))) * (-lam)) s :=
      (Complex.hasDerivAt_exp _).comp s h2
    have hcomp : HasDerivAt (fun u : ℝ ↦ φ (x u)) (lam * φ (x s)) s := by
      have hc := hasDerivAt_comp_of_isAutonomousOdeSol hx (hφ_diff (x s))
      rwa [hφ_eig (x s)] at hc
    have hprod := hexp.mul hcomp
    convert hprod using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hψ_deriv s).differentiableAt)
    (fun s ↦ (hψ_deriv s).deriv) t t₀
  have h0 : ψ t₀ = φ (x t₀) := by simp [ψ]
  rw [h0] at hconst
  have hψt : ψ t = Complex.exp (-lam * ↑(t - t₀)) * φ (x t) := by
    simp [ψ, Complex.ofReal_sub]
  rw [hψt] at hconst
  calc
    φ (x t) = Complex.exp (lam * ↑(t - t₀)) * (Complex.exp (-lam * ↑(t - t₀)) * φ (x t)) := by
      rw [← mul_assoc, ← Complex.exp_add]
      have harg : lam * ↑(t - t₀) + -lam * ↑(t - t₀) = 0 := by ring
      rw [harg, Complex.exp_zero, one_mul]
    _ = Complex.exp (lam * ↑(t - t₀)) * φ (x t₀) := by rw [hconst]

/-- Vector-valued exponential evolution of complex Koopman eigenfunctions (Eq. (5)):
`Φ(x(t)) = exp((t - t₀) • diag(λ)) Φ(x(t₀))`. -/
theorem eigenfunction_vec_evol_complex {m : ℕ} {f : E → E} {x : ℝ → E}
    (hx : IsAutonomousOdeSol f x) (φ : Fin m → E → ℂ) (lam : Fin m → ℂ)
    (hdiff : ∀ i, Differentiable ℝ (φ i))
    (heig : ∀ i, IsComplexKoopmanEigenfunction f (φ i) (lam i)) (t t₀ : ℝ) :
    (fun i ↦ φ i (x t)) =
      NormedSpace.exp ((t - t₀) • Matrix.diagonal lam) *ᵥ (fun i ↦ φ i (x t₀)) := by
  have hsmul : (t - t₀) • Matrix.diagonal lam =
      Matrix.diagonal (fun i ↦ lam i * ↑(t - t₀)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.real_smul, mul_comm]
    · simp [hij]
  rw [hsmul, Matrix.exp_diagonal]
  ext i
  rw [Matrix.mulVec_diagonal, Pi.coe_exp]
  change φ i (x t) = NormedSpace.exp (lam i * ↑(t - t₀)) * φ i (x t₀)
  rw [← Complex.exp_eq_exp_ℂ]
  exact eigenfunction_evol_complex hx (hdiff i) (heig i) t t₀

/-- Finite modal superposition along an autonomous ODE solution. -/
theorem modal_superposition_evol_complex {ι : Type*} [Fintype ι] {f : E → E} {x : ℝ → E}
    (hx : IsAutonomousOdeSol f x) (w : ι → ℂ) (φ : ι → E → ℂ) (lam : ι → ℂ)
    (hdiff : ∀ i, Differentiable ℝ (φ i))
    (heig : ∀ i, IsComplexKoopmanEigenfunction f (φ i) (lam i)) (t t₀ : ℝ) :
    (∑ i : ι, w i * φ i (x t)) =
      ∑ i : ι, w i * (Complex.exp (lam i * ↑(t - t₀)) * φ i (x t₀)) :=
  Finset.sum_congr rfl fun i _ ↦ by
    rw [eigenfunction_evol_complex hx (hdiff i) (heig i) t t₀]

/-- Real-valued specialization of exponential Koopman eigenfunction evolution:
`φ(x(t)) = exp(lam * (t - t₀)) * φ(x(t₀))`. -/
theorem eigenfunction_evol_real {f : E → E} {x : ℝ → E} (hx : IsAutonomousOdeSol f x)
    {φ : E → ℝ} {lam : ℝ} (hφ_diff : Differentiable ℝ φ)
    (hφ_eig : ∀ y : E, koopmanGenerator f φ y = lam * φ y) (t t₀ : ℝ) :
    φ (x t) = Real.exp (lam * (t - t₀)) * φ (x t₀) := by
  let φc : E → ℂ := fun y ↦ (φ y : ℂ)
  have hdiffc : Differentiable ℝ φc := Complex.ofRealCLM.differentiable.comp hφ_diff
  have heigc : IsComplexKoopmanEigenfunction f φc (lam : ℂ) := by
    intro y
    have hcomp : HasFDerivAt φc (Complex.ofRealCLM.comp (fderiv ℝ φ y)) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y (hφ_diff y).hasFDerivAt
    rw [koopmanGenerator_def, hcomp.fderiv]
    change ((fderiv ℝ φ y (f y) : ℝ) : ℂ) = (lam : ℂ) * (φ y : ℂ)
    rw [← koopmanGenerator_def, hφ_eig y, Complex.ofReal_mul]
  have h := eigenfunction_evol_complex hx hdiffc heigc t t₀
  have hcast : ((φ (x t) : ℝ) : ℂ) = ((Real.exp (lam * (t - t₀)) * φ (x t₀) : ℝ) : ℂ) := by
    simpa only [φc, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_sub] using h
  exact Complex.ofReal_injective hcast

end Eigenfunctions

/-! ### 3. Multivariate Orthonormal Legendre Basis and Galerkin Koopman Matrix -/

section GalerkinLegendre

/-- Multivariate orthonormal Legendre polynomial basis function `L_α(x) = ∏_{j=1}^d P̃_{α_j}(x_j)`
on `[-1, 1]^d` indexed by multi-index `α : Fin d → ℕ`. -/
noncomputable def legendreBasis (d : ℕ) (α : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  tensorProbLegendreFun (fun _ ↦ -1) (fun _ ↦ 1) α x

/-- Definitional equation for `legendreBasis`. -/
theorem legendreBasis_def (d : ℕ) (α : Fin d → ℕ) (x : Fin d → ℝ) :
    legendreBasis d α x = tensorProbLegendreFun (fun _ ↦ -1) (fun _ ↦ 1) α x := rfl

/-- Bridge between probability-orthonormal `legendreBasis` and Lebesgue-orthonormal
`Polynomial.tensorLebesgueLegendreFun`: `L_α(x) = √(2^d) * Ψ̃_α(x)`. -/
theorem legendreBasis_eq_scaled_tensorLebesgueLegendreFun (d : ℕ) (α : Fin d → ℕ)
    (x : Fin d → ℝ) :
    legendreBasis d α x =
      Real.sqrt ((2 : ℝ) ^ d) * Polynomial.tensorLebesgueLegendreFun α x := by
  rw [legendreBasis_def, tensorProbLegendreFun_def, Polynomial.tensorLebesgueLegendreFun_apply]
  have h1d : ∀ j : Fin d,
      probLegendreFun (-1) 1 (α j) (x j) =
        Real.sqrt 2 * Polynomial.lebesgueLegendreFun (α j) (x j) := fun j ↦ by
    rw [probLegendreFun_def, Polynomial.lebesgueLegendreFun_apply]
    have harg : (2 * x j - (-1 + 1)) / (1 - (-1 : ℝ)) = x j := by ring
    have hsq : Real.sqrt (2 * (α j : ℝ) + 1) =
        Real.sqrt 2 * Real.sqrt ((2 * (α j : ℝ) + 1) / 2) := by
      rw [← Real.sqrt_mul (by norm_num)]
      congr 1
      ring
    rw [harg, hsq, mul_assoc]
  simp_rw [h1d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  congr 1
  rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg 2) d), pow_right_comm,
    Real.sq_sqrt (by norm_num)]

/-- Every multivariate Legendre basis function `legendreBasis d α` is differentiable on `ℝ^d`. -/
theorem differentiable_legendreBasis (d : ℕ) (α : Fin d → ℕ) :
    Differentiable ℝ (legendreBasis d α) := by
  have hfun : legendreBasis d α =
      fun x ↦ Real.sqrt ((2 : ℝ) ^ d) * Polynomial.tensorLebesgueLegendreFun α x :=
    funext (legendreBasis_eq_scaled_tensorLebesgueLegendreFun d α)
  rw [hfun]
  exact (Polynomial.differentiable_tensorLebesgueLegendreFun α).const_mul _

/-- Completeness of `legendreBasis`: every multivariate polynomial of total degree `≤ D`
evaluates to a linear combination of `legendreBasis d α` over `principalLatticeFinset d D`. -/
theorem exists_eq_sum_legendreBasis_of_totalDegree_le {d D : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p.totalDegree ≤ D) :
    ∃ c : (Fin d → ℕ) → ℝ, ∀ x : Fin d → ℝ,
      MvPolynomial.eval x p =
        ∑ α ∈ MvPolynomial.principalLatticeFinset d D, c α * legendreBasis d α x := by
  obtain ⟨c₀, hc₀⟩ := Polynomial.exists_eq_sum_tensorLebesgueLegendrePoly hp
  refine ⟨fun α ↦ c₀ α / Real.sqrt ((2 : ℝ) ^ d), fun x ↦ ?_⟩
  have hsq_ne : Real.sqrt ((2 : ℝ) ^ d) ≠ 0 := by positivity
  conv_lhs => rw [hc₀]
  simp only [map_sum, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
    Polynomial.eval_tensorLebesgueLegendrePoly]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [legendreBasis_eq_scaled_tensorLebesgueLegendreFun]
  field_simp [hsq_ne]

/-- Total polynomial order `c = ∑_{j=1}^d n_j` of a multivariate Legendre basis index `α`. -/
def legendreTotalOrder {d : ℕ} (α : Fin d → ℕ) : ℕ :=
  ∑ j : Fin d, α j

/-- Membership in `MvPolynomial.principalLatticeFinset d D` is equivalent to having total
Legendre polynomial order `≤ D`. -/
theorem legendreTotalOrder_le_iff_mem_principalLatticeFinset {d D : ℕ} (α : Fin d → ℕ) :
    legendreTotalOrder α ≤ D ↔ α ∈ MvPolynomial.principalLatticeFinset d D := by
  rw [legendreTotalOrder, MvPolynomial.mem_principalLatticeFinset_iff]

/-- Normalized uniform product measure `(2⁻¹ dx)` on the hypercube `[-1, 1]^d`. -/
noncomputable def hypercubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ uniformMeasure (-1) 1

private lemma hypercubeMeasure_eq_smul_unitCube (d : ℕ) :
    hypercubeMeasure d =
      ((2 : ℝ≥0∞)⁻¹ ^ d) • (volume : Measure (Fin d → ℝ)).restrict (Polynomial.unitCube d) := by
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (-1 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]; simp⟩
  have hu : uniformMeasure (-1) 1 = (2 : ℝ≥0∞)⁻¹ • ν := by
    rw [uniformMeasure_eq_smul, show (1 - (-1 : ℝ)) = 2 by norm_num, ENNReal.ofReal_ofNat]
  have hIcc : (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1) = ν :=
    (Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc).symm
  have huc : (volume : Measure (Fin d → ℝ)).restrict (Polynomial.unitCube d) =
      Measure.pi fun _ : Fin d ↦ ν := by
    rw [Polynomial.unitCube_def, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
    simp_rw [hIcc]
  rw [huc]
  have _ : ∀ _ : Fin d, IsProbabilityMeasure (uniformMeasure (-1) 1) :=
    fun _ ↦ isProbabilityMeasure_uniformMeasure (by norm_num)
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.pi_pi (fun _ ↦ ν) s]
  have hprod : (2 : ℝ≥0∞)⁻¹ ^ d * ∏ i : Fin d, ν (s i) =
      ∏ i : Fin d, (uniformMeasure (-1) 1) (s i) := by
    rw [show (2 : ℝ≥0∞)⁻¹ ^ d = ∏ _ : Fin d, (2 : ℝ≥0∞)⁻¹ by simp]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hu, smul_apply, smul_eq_mul]
  exact hprod

/-- Orthonormality of the multivariate Legendre polynomial basis on `[-1, 1]^d`:
`∫ L_α(x) L_β(x) dμ(x) = δ_{α, β}`. -/
theorem integral_legendreBasis_mul (d : ℕ) (α β : Fin d → ℕ) :
    ∫ x, legendreBasis d α x * legendreBasis d β x ∂(hypercubeMeasure d) =
      if α = β then 1 else 0 :=
  integral_tensorProbLegendreFun_mul_pi (fun _ ↦ by norm_num) α β

/-- The Galerkin Koopman matrix `K_{ij} = ⟨(∇ₓ L_i) · f, L_j⟩` projecting the infinitesimal
Koopman generator onto a finite basis `{L_{basis(0)}, …, L_{basis(m-1)}}`. -/
noncomputable def galerkinKoopmanMatrix {d m : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ))
    (basis : Fin m → (Fin d → ℕ)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    ∫ x, koopmanGenerator f (legendreBasis d (basis i)) x * legendreBasis d (basis j) x
      ∂(hypercubeMeasure d)

/-- Definitional entry formula for `galerkinKoopmanMatrix`. -/
theorem galerkinKoopmanMatrix_apply {d m : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ))
    (basis : Fin m → (Fin d → ℕ)) (i j : Fin m) :
    galerkinKoopmanMatrix f basis i j =
      ∫ x, koopmanGenerator f (legendreBasis d (basis i)) x * legendreBasis d (basis j) x
        ∂(hypercubeMeasure d) := rfl

/-- Bridge between `galerkinKoopmanMatrix` on `hypercubeMeasure d` and
`Dynamics.galerkinKoopmanMatrix` on `Polynomial.unitCube d`. -/
theorem galerkinKoopmanMatrix_eq_unitCube {d m : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ))
    (basis : Fin m → (Fin d → ℕ)) :
    galerkinKoopmanMatrix f basis =
      (2 : ℝ)⁻¹ ^ d •
        Dynamics.galerkinKoopmanMatrix f (fun i ↦ legendreBasis d (basis i))
          (Polynomial.unitCube d) := by
  ext i j
  rw [galerkinKoopmanMatrix_apply, hypercubeMeasure_eq_smul_unitCube, integral_smul_measure]
  simp only [Matrix.smul_apply, smul_eq_mul, Dynamics.galerkinKoopmanMatrix_apply,
    ← koopmanGenerator_eq_koopmanLieDeriv]
  congr 1
  simp [ENNReal.toReal_pow]

/-- When the finite Legendre basis spans a Koopman-invariant subspace with generator matrix `K`,
the Galerkin projection matrix equals `K` identically. -/
theorem galerkinKoopmanMatrix_eq_of_invariant {d m : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {basis : Fin m → (Fin d → ℕ)} (hinj : Function.Injective basis)
    (K : Matrix (Fin m) (Fin m) ℝ)
    (hinv : ∀ (i : Fin m) (x : Fin d → ℝ),
      koopmanGenerator f (legendreBasis d (basis i)) x =
        ∑ k : Fin m, K i k * legendreBasis d (basis k) x) :
    galerkinKoopmanMatrix f basis = K := by
  ext i j
  rw [galerkinKoopmanMatrix_apply]
  have heq : (fun x : Fin d → ℝ ↦
      koopmanGenerator f (legendreBasis d (basis i)) x * legendreBasis d (basis j) x) =
      fun x ↦ ∑ k : Fin m,
        K i k * (legendreBasis d (basis k) x * legendreBasis d (basis j) x) := by
    ext x
    rw [hinv i x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq, integral_finsetSum Finset.univ]
  · simp_rw [integral_const_mul, integral_legendreBasis_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      have hne : basis k ≠ basis j := fun h ↦ hkj (hinj h)
      simp [hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro k _
    exact (integrable_tensorProbLegendreFun_mul_pi _ _ (basis k) (basis j)).const_mul (K i k)

private lemma legendreVec_evol_of_ode {d m : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {x : ℝ → Fin d → ℝ} (hx : IsAutonomousOdeSol f x) (basis : Fin m → (Fin d → ℕ))
    (K : Matrix (Fin m) (Fin m) ℝ)
    (hinv : ∀ (i : Fin m) (y : Fin d → ℝ),
      koopmanGenerator f (legendreBasis d (basis i)) y =
        ∑ k : Fin m, K i k * legendreBasis d (basis k) y)
    (t t₀ : ℝ) :
    (fun i : Fin m ↦ legendreBasis d (basis i) (x t)) =
      exp ((t - t₀) • K) *ᵥ (fun i : Fin m ↦ legendreBasis d (basis i) (x t₀)) := by
  refine Dynamics.eq_exp_smul_mulVec_of_koopmanLieDeriv
    (Φ := fun y i ↦ legendreBasis d (basis i) y) hx
    (differentiable_pi.mpr fun i ↦ differentiable_legendreBasis d (basis i))
    (fun y i ↦ ?_) t t₀
  rw [← koopmanGenerator_eq_koopmanLieDeriv, hinv i y]
  rfl

/-- Exact matrix-exponential evolution of the Legendre basis vector `L(Φ(t, x₀))` along a flow `Φ`
when the basis spans a Koopman-invariant subspace with generator matrix `K`. -/
theorem legendreVec_evol_of_invariant {d m : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} (hΦ_semi : Dynamics.Semigroup.IsSemiflow Φ)
    (hΦ : ∀ y : (Fin d → ℝ), IsAutonomousOdeSol f (fun t ↦ Φ t y))
    (basis : Fin m → (Fin d → ℕ)) (K : Matrix (Fin m) (Fin m) ℝ)
    (hinv : ∀ (i : Fin m) (y : Fin d → ℝ),
      koopmanGenerator f (legendreBasis d (basis i)) y =
        ∑ k : Fin m, K i k * legendreBasis d (basis k) y)
    (t : ℝ) (x₀ : Fin d → ℝ) :
    (fun i : Fin m ↦ legendreBasis d (basis i) (Φ t x₀)) =
      (exp (t • K)).mulVec (fun i : Fin m ↦ legendreBasis d (basis i) x₀) := by
  have hev := legendreVec_evol_of_ode (hΦ x₀) basis K hinv t 0
  simpa only [sub_zero, hΦ_semi.map_zero x₀] using hev

/-- Semiflow-scoped matrix-exponential evolution of the Legendre basis vector `L(Φ(t, x₀))` for
`0 ≤ t`, assuming forward-orbit continuity and the matrix Koopman generator on `[0, ∞)`. -/
theorem legendreVec_evol_of_semiflow {d m : ℕ} {Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)}
    (hΦ_semi : Dynamics.Semigroup.IsSemiflow Φ)
    (basis : Fin m → (Fin d → ℕ)) (K : Matrix (Fin m) (Fin m) ℝ)
    (hcont : Dynamics.Semigroup.HasContinuousKoopmanOrbit Φ
      (fun y i ↦ legendreBasis d (basis i) y))
    (hgen : Dynamics.Semigroup.HasKoopmanGenerator Φ
      (fun y i ↦ legendreBasis d (basis i) y)
      (fun y ↦ K.mulVec (fun i ↦ legendreBasis d (basis i) y)))
    {t : ℝ} (ht : 0 ≤ t) (x₀ : Fin d → ℝ) :
    (fun i : Fin m ↦ legendreBasis d (basis i) (Φ t x₀)) =
      (exp (t • K)).mulVec (fun i : Fin m ↦ legendreBasis d (basis i) x₀) :=
  hΦ_semi.eq_exp_matrix_mulVec_of_hasKoopmanGenerator hcont hgen ht x₀

end GalerkinLegendre

/-! ### 4. Eigenvector Diagonalization and Koopman State Transition Matrix -/

section StateTransitionMatrix

/-- Diagonal eigenvalue matrix `Λ = diag(λ₁, …, λ_m)`. -/
def diagMatrix {m : ℕ} (lam : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal lam

/-- Matrix exponential of a scaled diagonal matrix:
`exp(t • diag(λ)) = diag(exp(t * λ_i))`. -/
theorem exp_diagMatrix_eq {m : ℕ} (lam : Fin m → ℝ) (t : ℝ) :
    exp (t • diagMatrix lam) = Matrix.diagonal (fun i ↦ Real.exp (t * lam i)) := by
  have hsmul : t • diagMatrix lam = Matrix.diagonal (fun i ↦ t * lam i) := by
    ext i j; simp [diagMatrix, Matrix.diagonal_apply]
  rw [hsmul, Matrix.exp_diagonal]
  ext i j; simp [Matrix.diagonal_apply, Real.exp_eq_exp_ℝ]

/-- Similarity conjugation of the exponential flow: if `P * K = Λ * P` with `P` invertible, then
`P⁻¹ * exp(t • Λ) * P = exp(t • K)`, so `A P⁻¹ exp(Λ t) P L₀ = A exp(t K) L₀`. -/
theorem conj_exp_diagMatrix_eq_exp {m : ℕ} (K P : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (hP_inv : P⁻¹ * P = 1) (hP_inv' : P * P⁻¹ = 1)
    (heig : P * K = diagMatrix lam * P) (t : ℝ) :
    P⁻¹ * exp (t • diagMatrix lam) * P = exp (t • K) := by
  have hK : P⁻¹ * (t • diagMatrix lam) * P = t • K := by
    calc
      P⁻¹ * (t • diagMatrix lam) * P = t • (P⁻¹ * (diagMatrix lam * P)) := by
        simp [Matrix.mul_assoc]
      _ = t • (P⁻¹ * (P * K)) := by rw [← heig]
      _ = t • ((P⁻¹ * P) * K) := by rw [Matrix.mul_assoc]
      _ = t • K := by rw [hP_inv, Matrix.one_mul]
  have hP_unit : IsUnit P := ⟨⟨P, P⁻¹, hP_inv', hP_inv⟩, rfl⟩
  rw [← Matrix.exp_conj' P (t • diagMatrix lam) hP_unit, hK]

/-- Koopman modes projection matrix `b_{iℓ} = ⟨g_i, φ_ℓ⟩` (Eq. (11)). -/
noncomputable def koopmanModesMatrix {d q m : ℕ} (g : Fin q → (Fin d → ℝ) → ℝ)
    (φ : Fin m → (Fin d → ℝ) → ℝ) : Matrix (Fin q) (Fin m) ℝ :=
  Matrix.of fun i ℓ ↦ ∫ x, g i x * φ ℓ x ∂(hypercubeMeasure d)

/-- Entrywise formula for `koopmanModesMatrix`. -/
@[simp]
theorem koopmanModesMatrix_apply {d q m : ℕ} (g : Fin q → (Fin d → ℝ) → ℝ)
    (φ : Fin m → (Fin d → ℝ) → ℝ) (i : Fin q) (ℓ : Fin m) :
    koopmanModesMatrix g φ i ℓ = ∫ x, g i x * φ ℓ x ∂(hypercubeMeasure d) := rfl

/-- Observable Legendre projection matrix `a_{iℓ} = ⟨g_i, L_ℓ⟩` (Eq. (17)). -/
noncomputable def observableProjectionMatrix {d q m : ℕ} (g : Fin q → (Fin d → ℝ) → ℝ)
    (basis : Fin m → (Fin d → ℕ)) : Matrix (Fin q) (Fin m) ℝ :=
  Matrix.of fun i ℓ ↦ ∫ x, g i x * legendreBasis d (basis ℓ) x ∂(hypercubeMeasure d)

/-- Entrywise formula for `observableProjectionMatrix`. -/
@[simp]
theorem observableProjectionMatrix_apply {d q m : ℕ} (g : Fin q → (Fin d → ℝ) → ℝ)
    (basis : Fin m → (Fin d → ℕ)) (i : Fin q) (ℓ : Fin m) :
    observableProjectionMatrix g basis i ℓ =
      ∫ x, g i x * legendreBasis d (basis ℓ) x ∂(hypercubeMeasure d) := rfl

/-- When `φ` is continuous and orthonormal on `hypercubeMeasure d`, expanding observables
`g i y = ∑ ℓ, B i ℓ * φ ℓ y` recovers the Koopman modes matrix `koopmanModesMatrix g φ = B`
(Eqs. (11)–(13)). -/
theorem koopmanModesMatrix_eq_coeff_of_orthonormal {d q m : ℕ}
    (g : Fin q → (Fin d → ℝ) → ℝ) (φ : Fin m → (Fin d → ℝ) → ℝ)
    (hφ_cont : ∀ ℓ : Fin m, Continuous (φ ℓ))
    (hφ_orth : ∀ ℓ₁ ℓ₂ : Fin m,
      ∫ x, φ ℓ₁ x * φ ℓ₂ x ∂(hypercubeMeasure d) = if ℓ₁ = ℓ₂ then 1 else 0)
    (B : Matrix (Fin q) (Fin m) ℝ)
    (hg : ∀ (i : Fin q) (y : Fin d → ℝ), g i y = ∑ ℓ : Fin m, B i ℓ * φ ℓ y) :
    koopmanModesMatrix g φ = B := by
  have hcompact : IsCompact (Polynomial.unitCube d) := by
    rw [Polynomial.unitCube_def]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  ext i j
  rw [koopmanModesMatrix_apply]
  have heq : (fun x : Fin d → ℝ ↦ g i x * φ j x) =
      fun x ↦ ∑ ℓ : Fin m, B i ℓ * (φ ℓ x * φ j x) := by
    ext x
    rw [hg i x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [heq, integral_finsetSum Finset.univ]
  · simp_rw [integral_const_mul, hφ_orth]
    rw [Finset.sum_eq_single j (fun ℓ _ hℓj ↦ by simp [hℓj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp
  · intro ℓ _
    have hint : Integrable (fun x ↦ φ ℓ x * φ j x) (hypercubeMeasure d) := by
      rw [hypercubeMeasure_eq_smul_unitCube]
      exact (((hφ_cont ℓ).mul (hφ_cont j)).continuousOn.integrableOn_compact
        hcompact).smul_measure (ENNReal.pow_ne_top (by simp))
    exact hint.const_mul (B i ℓ)

/-- Expanding observables `g i y = ∑ k, A i k * legendreBasis d (basis k) y` in an injective
Legendre basis recovers the observable projection matrix `observableProjectionMatrix g basis = A`
(Eqs. (17)–(18)). -/
theorem observableProjectionMatrix_eq_coeff {d q m : ℕ}
    (g : Fin q → (Fin d → ℝ) → ℝ) (basis : Fin m → (Fin d → ℕ))
    (hinj : Function.Injective basis) (A : Matrix (Fin q) (Fin m) ℝ)
    (hg : ∀ (i : Fin q) (y : Fin d → ℝ),
      g i y = ∑ k : Fin m, A i k * legendreBasis d (basis k) y) :
    observableProjectionMatrix g basis = A := by
  refine koopmanModesMatrix_eq_coeff_of_orthonormal g (fun k ↦ legendreBasis d (basis k))
    (fun k ↦ (differentiable_legendreBasis d (basis k)).continuous) (fun k₁ k₂ ↦ ?_) A hg
  rw [integral_legendreBasis_mul]
  by_cases h : k₁ = k₂
  · subst h; simp
  · simp [h, hinj.ne h]

private lemma left_mul_exp_of_similarity {m : ℕ} (K P : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (hP : IsUnit P) (heig : P * K = diagMatrix lam * P) (s : ℝ) :
    P * exp (s • K) = exp (s • diagMatrix lam) * P := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have h1 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdet
  have h2 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdet
  rw [← conj_exp_diagMatrix_eq_exp K P lam h1 h2 heig s, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, h2, Matrix.one_mul]

/-- Observable evolution via Koopman modes `B` and left-eigenvector matrix `P` (Eq. (16)):
`g(x(t)) = B exp(Λ (t - t₀)) P L(x(t₀))`. -/
theorem observable_evol_of_modes_and_eigenvectors {d q m : ℕ}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {x : ℝ → Fin d → ℝ} (hx : IsAutonomousOdeSol f x)
    (basis : Fin m → (Fin d → ℕ)) (K P : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (hinv : ∀ (i : Fin m) (y : Fin d → ℝ),
      koopmanGenerator f (legendreBasis d (basis i)) y =
        ∑ k : Fin m, K i k * legendreBasis d (basis k) y)
    (heig : P * K = diagMatrix lam * P) (hP : IsUnit P)
    (B : Matrix (Fin q) (Fin m) ℝ) (g : Fin q → (Fin d → ℝ) → ℝ)
    (hg : ∀ (i : Fin q) (y : Fin d → ℝ),
      g i y = ∑ ℓ : Fin m, B i ℓ * (P.mulVec (fun k ↦ legendreBasis d (basis k) y)) ℓ)
    (t t₀ : ℝ) :
    (fun i ↦ g i (x t)) =
      (B * exp ((t - t₀) • diagMatrix lam) * P).mulVec
        (fun k ↦ legendreBasis d (basis k) (x t₀)) := by
  have hg_vec : (fun i ↦ g i (x t)) =
      B.mulVec (P.mulVec (fun k ↦ legendreBasis d (basis k) (x t))) := by
    ext i
    exact hg i (x t)
  rw [hg_vec, legendreVec_evol_of_ode hx basis K hinv t t₀, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc B P _,
    left_mul_exp_of_similarity K P lam hP heig (t - t₀), ← Matrix.mul_assoc]

/-- Observable evolution via projection matrix `A` and similarity diagonalization (Eq. (19)):
`g(x(t)) = A P⁻¹ exp(Λ (t - t₀)) P L(x(t₀))`. -/
theorem observable_evol_of_projection_and_similarity {d q m : ℕ}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {x : ℝ → Fin d → ℝ} (hx : IsAutonomousOdeSol f x)
    (basis : Fin m → (Fin d → ℕ)) (K P : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (hinv : ∀ (i : Fin m) (y : Fin d → ℝ),
      koopmanGenerator f (legendreBasis d (basis i)) y =
        ∑ k : Fin m, K i k * legendreBasis d (basis k) y)
    (heig : P * K = diagMatrix lam * P) (hP_inv : P⁻¹ * P = 1) (hP_inv' : P * P⁻¹ = 1)
    (A : Matrix (Fin q) (Fin m) ℝ) (g : Fin q → (Fin d → ℝ) → ℝ)
    (hg : ∀ (i : Fin q) (y : Fin d → ℝ),
      g i y = ∑ ℓ : Fin m, A i ℓ * legendreBasis d (basis ℓ) y)
    (t t₀ : ℝ) :
    (fun i ↦ g i (x t)) =
      (A * P⁻¹ * exp ((t - t₀) • diagMatrix lam) * P).mulVec
        (fun k ↦ legendreBasis d (basis k) (x t₀)) := by
  have hg_vec : (fun i ↦ g i (x t)) =
      A.mulVec (fun k ↦ legendreBasis d (basis k) (x t)) := by
    ext i
    exact hg i (x t)
  rw [hg_vec, legendreVec_evol_of_ode hx basis K hinv t t₀,
    ← conj_exp_diagMatrix_eq_exp K P lam hP_inv hP_inv' heig (t - t₀), Matrix.mulVec_mulVec]
  simp [Matrix.mul_assoc]

/-- Observable evolution specialized directly to `galerkinKoopmanMatrix f basis` and
`observableProjectionMatrix g basis` when `basis` is injective and spans a Koopman-invariant
subspace (Eqs. (17)–(19)). -/
theorem observable_evol_of_galerkinMatrix {d q m : ℕ}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {x : ℝ → Fin d → ℝ} (hx : IsAutonomousOdeSol f x)
    (basis : Fin m → (Fin d → ℕ)) (hinj : Function.Injective basis)
    {K : Matrix (Fin m) (Fin m) ℝ} (P : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (hinv : ∀ (i : Fin m) (y : Fin d → ℝ),
      koopmanGenerator f (legendreBasis d (basis i)) y =
        ∑ k : Fin m, K i k * legendreBasis d (basis k) y)
    (heig : P * galerkinKoopmanMatrix f basis = diagMatrix lam * P)
    (hP_inv : P⁻¹ * P = 1) (hP_inv' : P * P⁻¹ = 1)
    {A : Matrix (Fin q) (Fin m) ℝ} (g : Fin q → (Fin d → ℝ) → ℝ)
    (hg : ∀ (i : Fin q) (y : Fin d → ℝ),
      g i y = ∑ ℓ : Fin m, A i ℓ * legendreBasis d (basis ℓ) y)
    (t t₀ : ℝ) :
    (fun i ↦ g i (x t)) =
      (observableProjectionMatrix g basis * P⁻¹ *
        exp ((t - t₀) • diagMatrix lam) * P).mulVec
          (fun k ↦ legendreBasis d (basis k) (x t₀)) := by
  have hK : galerkinKoopmanMatrix f basis = K :=
    galerkinKoopmanMatrix_eq_of_invariant hinj K hinv
  have hA : observableProjectionMatrix g basis = A :=
    observableProjectionMatrix_eq_coeff g basis hinj A hg
  exact observable_evol_of_projection_and_similarity hx basis (galerkinKoopmanMatrix f basis) P
    lam (fun i y ↦ by rw [hK]; exact hinv i y) heig hP_inv hP_inv'
    (observableProjectionMatrix g basis) g (fun i y ↦ by rw [hA]; exact hg i y) t t₀

/-- Exact algebraic equivalence between Koopman modal propagation (Eq. (16)) and observable
Galerkin projection propagation (Eq. (19)) under `B = A * P⁻¹` and `P * K = diagMatrix lam * P`. -/
theorem observable_evol_modes_eq_projection {q m : ℕ}
    (K P : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (A B : Matrix (Fin q) (Fin m) ℝ) (L : Fin m → ℝ)
    (heig : P * K = diagMatrix lam * P) (hP_inv : P⁻¹ * P = 1) (hP_inv' : P * P⁻¹ = 1)
    (hB : B = A * P⁻¹) (s : ℝ) :
    B * exp (s • diagMatrix lam) * P = A * P⁻¹ * exp (s • diagMatrix lam) * P ∧
      A * P⁻¹ * exp (s • diagMatrix lam) * P = A * exp (s • K) ∧
      B *ᵥ (P *ᵥ L) = A *ᵥ L := by
  refine ⟨by rw [hB], ?_, ?_⟩
  · rw [Matrix.mul_assoc A P⁻¹ _, Matrix.mul_assoc A (P⁻¹ * _) P,
      conj_exp_diagMatrix_eq_exp K P lam hP_inv hP_inv' heig s]
  · rw [hB, Matrix.mulVec_mulVec, Matrix.mul_assoc A P⁻¹ P, hP_inv, Matrix.mul_one]

/-- Koopman modal trajectory map `x₀ ↦ B exp(Λ t_f) P L(x₀)` propagating an initial state `x₀`
to final time `t_f` via the Koopman modes `B`, eigenvalues `lam`, left-eigenvector matrix `P`,
and basis map `L`. -/
noncomputable def koopmanStateTransitionMap {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ)
    (lam : Fin m → ℝ) (P : Matrix (Fin m) (Fin m) ℝ) (L : (Fin d → ℝ) → (Fin m → ℝ))
    (tf : ℝ) (x₀ : Fin d → ℝ) : Fin d → ℝ :=
  (B * exp (tf • diagMatrix lam) * P).mulVec (L x₀)

/-- Fréchet derivative of the Koopman state transition map with respect to `x₀`:
`Dₓ₀ (B exp(Λ t_f) P L(x₀)) = (B exp(Λ t_f) P) ∘ Dₓ₀ L(x₀)`. -/
theorem fderiv_koopmanStateTransitionMap {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ)
    (lam : Fin m → ℝ) (P : Matrix (Fin m) (Fin m) ℝ) (L : (Fin d → ℝ) → (Fin m → ℝ))
    (tf : ℝ) {x₀ : Fin d → ℝ} (hL : DifferentiableAt ℝ L x₀) :
    fderiv ℝ (koopmanStateTransitionMap B lam P L tf) x₀ =
      (Matrix.mulVecLin (B * exp (tf • diagMatrix lam) * P)).toContinuousLinearMap.comp
        (fderiv ℝ L x₀) := by
  let M := (Matrix.mulVecLin (B * exp (tf • diagMatrix lam) * P)).toContinuousLinearMap
  have hcomp : HasFDerivAt (fun x ↦ M (L x)) (M.comp (fderiv ℝ L x₀)) x₀ :=
    M.hasFDerivAt.comp x₀ hL.hasFDerivAt
  exact hcomp.fderiv

/-- Explicit State Transition Matrix (STM) formula (Eq. (20)):
`∂x(t_f)/∂x(t₀) = B diag(exp(λ_ℓ t_f)) P (∂L(x(t₀))/∂x(t₀))`. -/
theorem toMatrix_fderiv_koopmanStateTransitionMap {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ)
    (lam : Fin m → ℝ) (P : Matrix (Fin m) (Fin m) ℝ) (L : (Fin d → ℝ) → (Fin m → ℝ))
    (tf : ℝ) {x₀ : Fin d → ℝ} (hL : DifferentiableAt ℝ L x₀) :
    LinearMap.toMatrix'
        (fderiv ℝ (koopmanStateTransitionMap B lam P L tf) x₀).toLinearMap =
      B * Matrix.diagonal (fun l ↦ Real.exp (tf * lam l)) * P *
        LinearMap.toMatrix' (fderiv ℝ L x₀).toLinearMap := by
  rw [fderiv_koopmanStateTransitionMap B lam P L tf hL]
  change LinearMap.toMatrix'
      ((Matrix.mulVecLin (B * exp (tf • diagMatrix lam) * P)).comp
        (fderiv ℝ L x₀).toLinearMap) = _
  rw [LinearMap.toMatrix'_comp, exp_diagMatrix_eq]
  congr 1
  ext i j
  simp only [LinearMap.toMatrix'_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.diagonal_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc]

/-- Exact trajectory agreement between an ODE flow `Φ` and `koopmanStateTransitionMap` when the
identity observable `y ↦ y` is represented by `(B * P) *ᵥ L y` and `L` is `f`-invariant with
matrix `K` satisfying `P * K = diagMatrix lam * P`. -/
theorem state_eq_koopmanStateTransitionMap {d m : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} (hΦ₀ : ∀ y : Fin d → ℝ, Φ 0 y = y)
    (hΦ : ∀ y : Fin d → ℝ, IsAutonomousOdeSol f (fun t ↦ Φ t y))
    (B : Matrix (Fin d) (Fin m) ℝ) (lam : Fin m → ℝ) (K P : Matrix (Fin m) (Fin m) ℝ)
    (L : (Fin d → ℝ) → (Fin m → ℝ)) (hL : Differentiable ℝ L)
    (hL_inv : ∀ (y : Fin d → ℝ) (i : Fin m),
      koopmanGenerator f (fun z ↦ L z i) y = (K.mulVec (L y)) i)
    (heig : P * K = diagMatrix lam * P) (hP : IsUnit P)
    (hid : ∀ (y : Fin d → ℝ) (i : Fin d), y i = ((B * P).mulVec (L y)) i)
    (tf t₀ : ℝ) (x₀ : Fin d → ℝ) :
    Φ (tf - t₀) x₀ = koopmanStateTransitionMap B lam P L (tf - t₀) x₀ := by
  have hL_evol : L (Φ (tf - t₀) x₀) = exp ((tf - t₀) • K) *ᵥ L x₀ := by
    have hev := Dynamics.eq_exp_smul_mulVec_of_koopmanLieDeriv (Φ := L) (hΦ x₀) hL
      (fun y i ↦ by rw [← koopmanGenerator_eq_koopmanLieDeriv]; exact hL_inv y i) (tf - t₀) 0
    simpa only [sub_zero, hΦ₀ x₀] using hev
  have hid_vec : ∀ y : Fin d → ℝ, y = (B * P).mulVec (L y) := fun y ↦ funext (hid y)
  calc
    Φ (tf - t₀) x₀ = (B * P).mulVec (L (Φ (tf - t₀) x₀)) := hid_vec (Φ (tf - t₀) x₀)
    _ = (B * P).mulVec (exp ((tf - t₀) • K) *ᵥ L x₀) := by rw [hL_evol]
    _ = (B * (P * exp ((tf - t₀) • K))).mulVec (L x₀) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (B * exp ((tf - t₀) • diagMatrix lam) * P).mulVec (L x₀) := by
        rw [left_mul_exp_of_similarity K P lam hP heig (tf - t₀), ← Matrix.mul_assoc]
    _ = koopmanStateTransitionMap B lam P L (tf - t₀) x₀ := rfl

/-- Exact State Transition Matrix (STM) identity for the ODE flow `Φ` (Eq. (20)):
`∂Φ(t_f - t₀, x₀)/∂x₀ = B diag(exp(λ_ℓ (t_f - t₀))) P (∂L(x₀)/∂x₀)`. -/
theorem toMatrix_fderiv_state_eq_STM {d m : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} (hΦ₀ : ∀ y : Fin d → ℝ, Φ 0 y = y)
    (hΦ : ∀ y : Fin d → ℝ, IsAutonomousOdeSol f (fun t ↦ Φ t y))
    (B : Matrix (Fin d) (Fin m) ℝ) (lam : Fin m → ℝ) (K P : Matrix (Fin m) (Fin m) ℝ)
    (L : (Fin d → ℝ) → (Fin m → ℝ)) (hL : Differentiable ℝ L)
    (hL_inv : ∀ (y : Fin d → ℝ) (i : Fin m),
      koopmanGenerator f (fun z ↦ L z i) y = (K.mulVec (L y)) i)
    (heig : P * K = diagMatrix lam * P) (hP : IsUnit P)
    (hid : ∀ (y : Fin d → ℝ) (i : Fin d), y i = ((B * P).mulVec (L y)) i)
    (tf t₀ : ℝ) (x₀ : Fin d → ℝ) :
    LinearMap.toMatrix' (fderiv ℝ (fun y ↦ Φ (tf - t₀) y) x₀).toLinearMap =
      B * Matrix.diagonal (fun l ↦ Real.exp ((tf - t₀) * lam l)) * P *
        LinearMap.toMatrix' (fderiv ℝ L x₀).toLinearMap := by
  have hfun : (fun y ↦ Φ (tf - t₀) y) = koopmanStateTransitionMap B lam P L (tf - t₀) :=
    funext fun y ↦ state_eq_koopmanStateTransitionMap hΦ₀ hΦ B lam K P L hL hL_inv heig hP hid
      tf t₀ y
  rw [hfun]
  exact toMatrix_fderiv_koopmanStateTransitionMap B lam P L (tf - t₀) (hL x₀)

/-- Complex diagonal eigenvalue matrix `Λ = diag(λ₁, …, λ_m)`. -/
def diagMatrixC {m : ℕ} (lam : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal lam

/-- Matrix exponential of a complex-scaled diagonal matrix:
`exp(z • diag(λ)) = diag(exp(z * λ_i))`. -/
theorem exp_complex_smul_diagMatrixC_eq {m : ℕ} (lam : Fin m → ℂ) (z : ℂ) :
    exp (z • diagMatrixC lam) = Matrix.diagonal (fun i ↦ Complex.exp (z * lam i)) := by
  have hsmul : z • diagMatrixC lam = Matrix.diagonal (fun i ↦ z * lam i) := by
    ext i j; simp [diagMatrixC, Matrix.diagonal_apply]
  rw [hsmul, Matrix.exp_diagonal]
  ext i j; simp [Matrix.diagonal_apply, Complex.exp_eq_exp_ℂ]

/-- Matrix exponential of a real-scaled complex diagonal matrix:
`exp(t • diag(λ)) = diag(exp(t * λ_i))`. -/
theorem exp_diagMatrixC_eq {m : ℕ} (lam : Fin m → ℂ) (t : ℝ) :
    exp (t • diagMatrixC lam) = Matrix.diagonal (fun i ↦ Complex.exp ((t : ℂ) * lam i)) := by
  rw [← Complex.coe_smul]
  exact exp_complex_smul_diagMatrixC_eq lam (t : ℂ)

/-- Complex similarity conjugation of the exponential flow: if `P * K = Λ * P` over `ℂ` with `P`
invertible, then `P⁻¹ * exp(t • Λ) * P = exp(t • K)`. -/
theorem conj_exp_diagMatrixC_eq_exp {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℂ) (lam : Fin m → ℂ) (hP_inv : P⁻¹ * P = 1)
    (hP_inv' : P * P⁻¹ = 1) (heig : P * K.map Complex.ofReal = diagMatrixC lam * P) (t : ℝ) :
    P⁻¹ * exp (t • diagMatrixC lam) * P = exp (t • K.map Complex.ofReal) := by
  have hK : P⁻¹ * (t • diagMatrixC lam) * P = t • K.map Complex.ofReal := by
    calc
      P⁻¹ * (t • diagMatrixC lam) * P = t • (P⁻¹ * (diagMatrixC lam * P)) := by
        simp [Matrix.mul_assoc]
      _ = t • (P⁻¹ * (P * K.map Complex.ofReal)) := by rw [← heig]
      _ = t • ((P⁻¹ * P) * K.map Complex.ofReal) := by rw [Matrix.mul_assoc]
      _ = t • K.map Complex.ofReal := by rw [hP_inv, Matrix.one_mul]
  have hP_unit : IsUnit P := ⟨⟨P, P⁻¹, hP_inv', hP_inv⟩, rfl⟩
  rw [← Matrix.exp_conj' P (t • diagMatrixC lam) hP_unit, hK]

private lemma map_ofReal_exp {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    (exp A).map Complex.ofReal = exp (A.map Complex.ofReal) := by
  let g : Matrix (Fin m) (Fin m) ℝ →+ Matrix (Fin m) (Fin m) ℂ :=
    { toFun := fun M ↦ M.map Complex.ofReal
      map_zero' := by ext i j; simp
      map_add' := fun M N ↦ by ext i j; simp }
  have hg : Continuous g := continuous_id.matrix_map Complex.continuous_ofReal
  have hg' : Continuous (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M.map Complex.re) :=
    continuous_id.matrix_map Complex.continuous_re
  have hinv : Function.LeftInverse (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M.map Complex.re) g :=
    fun M ↦ by ext i j; simp [g]
  simp_rw [NormedSpace.exp_eq_tsum_rat]
  change g (∑' n : ℕ, ((n.factorial : ℚ)⁻¹) • A ^ n) =
    ∑' n : ℕ, ((n.factorial : ℚ)⁻¹) • (A.map Complex.ofReal) ^ n
  rw [Function.LeftInverse.map_tsum _ hg hg' hinv]
  refine tsum_congr fun n ↦ ?_
  have hpow : (A ^ n).map Complex.ofReal = (A.map Complex.ofReal) ^ n :=
    Matrix.map_pow A Complex.ofRealHom n
  ext i j
  simp [g, Rat.smul_def, ← hpow]

private lemma map_ofReal_exp_smul {m : ℕ} (s : ℝ) (K : Matrix (Fin m) (Fin m) ℝ) :
    (exp (s • K)).map Complex.ofReal = exp (s • K.map Complex.ofReal) := by
  rw [map_ofReal_exp]
  congr 1
  ext i j
  simp [Complex.real_smul]

private lemma map_ofReal_exp_smul_apply {m : ℕ} (s : ℝ) (K : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) :
    (exp (s • K) i j : ℂ) = exp (s • K.map Complex.ofReal) i j :=
  congrFun (congrFun (map_ofReal_exp_smul s K) i) j

private lemma left_mul_exp_of_similarityC {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℂ) (lam : Fin m → ℂ) (hP : IsUnit P)
    (heig : P * K.map Complex.ofReal = diagMatrixC lam * P) (s : ℝ) :
    P * exp (s • K.map Complex.ofReal) = exp (s • diagMatrixC lam) * P := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have h1 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdet
  have h2 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdet
  rw [← conj_exp_diagMatrixC_eq_exp K P lam h1 h2 heig s, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, h2, Matrix.one_mul]

/-- Complex-eigenvalue observable evolution via Koopman modes `B : Matrix (Fin q) (Fin m) ℂ`
and complex left-eigenvector matrix `P : Matrix (Fin m) (Fin m) ℂ` (Eqs. (15)–(16)):
`g(x(t)) = B exp(Λ (t - t₀)) P L(x(t₀))`. -/
theorem observable_evol_of_modes_and_eigenvectors_complex {d q m : ℕ}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {x : ℝ → Fin d → ℝ} (hx : IsAutonomousOdeSol f x)
    (basis : Fin m → (Fin d → ℕ)) (K : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℂ) (lam : Fin m → ℂ)
    (hinv : ∀ (i : Fin m) (y : Fin d → ℝ),
      koopmanGenerator f (legendreBasis d (basis i)) y =
        ∑ k : Fin m, K i k * legendreBasis d (basis k) y)
    (heig : P * K.map Complex.ofReal = diagMatrixC lam * P) (hP : IsUnit P)
    (B : Matrix (Fin q) (Fin m) ℂ) (g : Fin q → (Fin d → ℝ) → ℝ)
    (hg : ∀ (i : Fin q) (y : Fin d → ℝ),
      (g i y : ℂ) = ∑ ℓ : Fin m,
        B i ℓ * (P.mulVec (fun k ↦ (legendreBasis d (basis k) y : ℂ))) ℓ)
    (t t₀ : ℝ) :
    (fun i ↦ (g i (x t) : ℂ)) =
      (B * exp ((t - t₀) • diagMatrixC lam) * P).mulVec
        (fun k ↦ (legendreBasis d (basis k) (x t₀) : ℂ)) := by
  have hg_vec : (fun i ↦ (g i (x t) : ℂ)) =
      B.mulVec (P.mulVec (fun k ↦ (legendreBasis d (basis k) (x t) : ℂ))) := by
    ext i
    exact hg i (x t)
  have hL_evol : (fun k ↦ (legendreBasis d (basis k) (x t) : ℂ)) =
      exp ((t - t₀) • K.map Complex.ofReal) *ᵥ
        (fun k ↦ (legendreBasis d (basis k) (x t₀) : ℂ)) := by
    have hreal := legendreVec_evol_of_ode hx basis K hinv t t₀
    ext k
    have hk := congrArg Complex.ofReal (congrFun hreal k)
    simpa [Matrix.mulVec, dotProduct, map_ofReal_exp_smul_apply] using hk
  rw [hg_vec, hL_evol, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc B P _,
    left_mul_exp_of_similarityC K P lam hP heig (t - t₀), ← Matrix.mul_assoc]

/-- Complex-eigenvalue Koopman modal trajectory map `x₀ ↦ B exp(Λ t_f) P L(x₀)` propagating a
real initial state `x₀` to complexified state space via complex Koopman modes `B`, complex
eigenvalues `lam`, complex left-eigenvector matrix `P`, and real basis map `L`. -/
noncomputable def koopmanStateTransitionMapC {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℂ)
    (lam : Fin m → ℂ) (P : Matrix (Fin m) (Fin m) ℂ) (L : (Fin d → ℝ) → (Fin m → ℝ))
    (tf : ℝ) (x₀ : Fin d → ℝ) : Fin d → ℂ :=
  (B * exp (tf • diagMatrixC lam) * P).mulVec (fun k ↦ (L x₀ k : ℂ))

/-- Definitional equation for `koopmanStateTransitionMapC`. -/
theorem koopmanStateTransitionMapC_def {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℂ)
    (lam : Fin m → ℂ) (P : Matrix (Fin m) (Fin m) ℂ) (L : (Fin d → ℝ) → (Fin m → ℝ))
    (tf : ℝ) (x₀ : Fin d → ℝ) :
    koopmanStateTransitionMapC B lam P L tf x₀ =
      (B * exp (tf • diagMatrixC lam) * P).mulVec (fun k ↦ (L x₀ k : ℂ)) := rfl

/-- Complex-eigenvalue trajectory representation along any autonomous ODE solution `x`:
`(x t : Fin d → ℂ) = B exp(Λ (t - t₀)) P L(x t₀)` when `L` is `f`-invariant with real generator
matrix `K` satisfying `P * K.map Complex.ofReal = diagMatrixC lam * P`. -/
theorem state_eq_koopmanStateTransitionMapC_of_ode {d m : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {x : ℝ → Fin d → ℝ} (hx : IsAutonomousOdeSol f x)
    (B : Matrix (Fin d) (Fin m) ℂ) (lam : Fin m → ℂ) (K : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℂ) (L : (Fin d → ℝ) → (Fin m → ℝ)) (hL : Differentiable ℝ L)
    (hL_inv : ∀ (y : Fin d → ℝ) (i : Fin m),
      koopmanGenerator f (fun z ↦ L z i) y = (K.mulVec (L y)) i)
    (heig : P * K.map Complex.ofReal = diagMatrixC lam * P) (hP : IsUnit P)
    (hid : ∀ (y : Fin d → ℝ) (i : Fin d), (y i : ℂ) = ((B * P).mulVec (fun k ↦ (L y k : ℂ))) i)
    (t t₀ : ℝ) :
    (fun i ↦ (x t i : ℂ)) =
      (B * exp ((t - t₀) • diagMatrixC lam) * P).mulVec (fun k ↦ (L (x t₀) k : ℂ)) := by
  have hL_real : L (x t) = exp ((t - t₀) • K) *ᵥ L (x t₀) :=
    Dynamics.eq_exp_smul_mulVec_of_koopmanLieDeriv (Φ := L) hx hL
      (fun y i ↦ by rw [← koopmanGenerator_eq_koopmanLieDeriv]; exact hL_inv y i) t t₀
  have hL_evol : (fun k ↦ (L (x t) k : ℂ)) =
      exp ((t - t₀) • K.map Complex.ofReal) *ᵥ (fun k ↦ (L (x t₀) k : ℂ)) := by
    ext k
    have hk := congrArg Complex.ofReal (congrFun hL_real k)
    simpa [Matrix.mulVec, dotProduct, map_ofReal_exp_smul_apply] using hk
  have hid_vec : ∀ y : Fin d → ℝ, (fun i ↦ (y i : ℂ)) = (B * P).mulVec (fun k ↦ (L y k : ℂ)) :=
    fun y ↦ funext (hid y)
  calc
    (fun i ↦ (x t i : ℂ)) = (B * P).mulVec (fun k ↦ (L (x t) k : ℂ)) := hid_vec (x t)
    _ = (B * P).mulVec (exp ((t - t₀) • K.map Complex.ofReal) *ᵥ
        (fun k ↦ (L (x t₀) k : ℂ))) := by rw [hL_evol]
    _ = (B * (P * exp ((t - t₀) • K.map Complex.ofReal))).mulVec
        (fun k ↦ (L (x t₀) k : ℂ)) := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (B * exp ((t - t₀) • diagMatrixC lam) * P).mulVec (fun k ↦ (L (x t₀) k : ℂ)) := by
      rw [left_mul_exp_of_similarityC K P lam hP heig (t - t₀), ← Matrix.mul_assoc]

/-- Complex-eigenvalue trajectory agreement between an ODE flow `Φ` and
`koopmanStateTransitionMapC` (Eqs. (4), (15)–(16), (20)). -/
theorem state_eq_koopmanStateTransitionMapC {d m : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} (hΦ₀ : ∀ y : Fin d → ℝ, Φ 0 y = y)
    (hΦ : ∀ y : Fin d → ℝ, IsAutonomousOdeSol f (fun t ↦ Φ t y))
    (B : Matrix (Fin d) (Fin m) ℂ) (lam : Fin m → ℂ) (K : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℂ) (L : (Fin d → ℝ) → (Fin m → ℝ)) (hL : Differentiable ℝ L)
    (hL_inv : ∀ (y : Fin d → ℝ) (i : Fin m),
      koopmanGenerator f (fun z ↦ L z i) y = (K.mulVec (L y)) i)
    (heig : P * K.map Complex.ofReal = diagMatrixC lam * P) (hP : IsUnit P)
    (hid : ∀ (y : Fin d → ℝ) (i : Fin d), (y i : ℂ) = ((B * P).mulVec (fun k ↦ (L y k : ℂ))) i)
    (tf t₀ : ℝ) (x₀ : Fin d → ℝ) :
    (fun i ↦ (Φ (tf - t₀) x₀ i : ℂ)) = koopmanStateTransitionMapC B lam P L (tf - t₀) x₀ := by
  have hev := state_eq_koopmanStateTransitionMapC_of_ode (hΦ x₀) B lam K P L hL hL_inv heig hP hid
    (tf - t₀) 0
  simpa only [sub_zero, hΦ₀ x₀, koopmanStateTransitionMapC_def] using hev

end StateTransitionMatrix

/-! ### 5. Joint-Hypothesis Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete joint-hypothesis non-vacuity witness for `galerkinKoopmanMatrix_eq_of_invariant`
using the planar harmonic oscillator `Dynamics.harmonicOscMatrix` and degree-1 coordinate
Legendre basis on `d = 2, m = 2`. -/
theorem galerkin_harmonicOsc_witness :
    let basis : Fin 2 → (Fin 2 → ℕ) := ![Pi.single 0 1, Pi.single 1 1]
    Function.Injective basis ∧
      (∀ (i : Fin 2) (x : Fin 2 → ℝ),
        koopmanGenerator (Dynamics.harmonicOscMatrix.mulVec) (legendreBasis 2 (basis i)) x =
          ∑ k : Fin 2, Dynamics.harmonicOscMatrix i k * legendreBasis 2 (basis k) x) ∧
      galerkinKoopmanMatrix (Dynamics.harmonicOscMatrix.mulVec) basis =
        Dynamics.harmonicOscMatrix := by
  intro basis
  have hinj : Function.Injective basis := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 : basis 0 0 = basis 1 0 := congrFun hij 0
      simp [basis] at h0
    · have h0 : basis 1 0 = basis 0 0 := congrFun hij 0
      simp [basis] at h0
    · rfl
  have hL0 : ∀ x : Fin 2 → ℝ, legendreBasis 2 (basis 0) x = Real.sqrt 3 * x 0 := fun x ↦ by
    rw [legendreBasis_def, tensorProbLegendreFun_def, Fin.prod_univ_two]
    change probLegendreFun (-1) 1 (basis 0 0) (x 0) *
        probLegendreFun (-1) 1 (basis 0 1) (x 1) = Real.sqrt 3 * x 0
    have hb00 : basis 0 0 = 1 := rfl
    have hb01 : basis 0 1 = 0 := rfl
    rw [hb00, hb01, probLegendreFun_one, probLegendreFun_zero]
    ring
  have hL1 : ∀ x : Fin 2 → ℝ, legendreBasis 2 (basis 1) x = Real.sqrt 3 * x 1 := fun x ↦ by
    rw [legendreBasis_def, tensorProbLegendreFun_def, Fin.prod_univ_two]
    change probLegendreFun (-1) 1 (basis 1 0) (x 0) *
        probLegendreFun (-1) 1 (basis 1 1) (x 1) = Real.sqrt 3 * x 1
    have hb10 : basis 1 0 = 0 := rfl
    have hb11 : basis 1 1 = 1 := rfl
    rw [hb10, hb11, probLegendreFun_zero, probLegendreFun_one]
    ring
  have hinv : ∀ (i : Fin 2) (x : Fin 2 → ℝ),
      koopmanGenerator (Dynamics.harmonicOscMatrix.mulVec) (legendreBasis 2 (basis i)) x =
        ∑ k : Fin 2, Dynamics.harmonicOscMatrix i k * legendreBasis 2 (basis k) x := by
    intro i x
    have hvf : (Dynamics.harmonicOscMatrix.mulVec x) 0 = x 1 ∧
        (Dynamics.harmonicOscMatrix.mulVec x) 1 = -x 0 := by
      simp [Dynamics.harmonicOscMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i
    · change koopmanGenerator (Dynamics.harmonicOscMatrix.mulVec)
          (legendreBasis 2 (basis 0)) x =
        ∑ k : Fin 2, Dynamics.harmonicOscMatrix 0 k * legendreBasis 2 (basis k) x
      have hfun : legendreBasis 2 (basis 0) = fun z : Fin 2 → ℝ ↦ Real.sqrt 3 * z 0 :=
        funext hL0
      have hfderiv : HasFDerivAt (fun z : Fin 2 → ℝ ↦ Real.sqrt 3 * z 0)
          (Real.sqrt 3 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt).const_mul
          (Real.sqrt 3)
      rw [hfun, koopmanGenerator_def, hfderiv.fderiv, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, hvf.1, Fin.sum_univ_two]
      change Real.sqrt 3 * x 1 =
        Dynamics.harmonicOscMatrix 0 0 * legendreBasis 2 (basis 0) x +
          Dynamics.harmonicOscMatrix 0 1 * legendreBasis 2 (basis 1) x
      rw [hL1, Dynamics.harmonicOscMatrix_apply, Dynamics.harmonicOscMatrix_apply]
      norm_num
    · change koopmanGenerator (Dynamics.harmonicOscMatrix.mulVec)
          (legendreBasis 2 (basis 1)) x =
        ∑ k : Fin 2, Dynamics.harmonicOscMatrix 1 k * legendreBasis 2 (basis k) x
      have hfun : legendreBasis 2 (basis 1) = fun z : Fin 2 → ℝ ↦ Real.sqrt 3 * z 1 :=
        funext hL1
      have hfderiv : HasFDerivAt (fun z : Fin 2 → ℝ ↦ Real.sqrt 3 * z 1)
          (Real.sqrt 3 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).const_mul
          (Real.sqrt 3)
      rw [hfun, koopmanGenerator_def, hfderiv.fderiv, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, hvf.2, Fin.sum_univ_two]
      change Real.sqrt 3 * (-x 0) =
        Dynamics.harmonicOscMatrix 1 0 * legendreBasis 2 (basis 0) x +
          Dynamics.harmonicOscMatrix 1 1 * legendreBasis 2 (basis 1) x
      rw [hL0, Dynamics.harmonicOscMatrix_apply, Dynamics.harmonicOscMatrix_apply]
      norm_num
  exact ⟨hinj, hinv, galerkinKoopmanMatrix_eq_of_invariant hinj Dynamics.harmonicOscMatrix hinv⟩

/-- Concrete joint-hypothesis non-vacuity witness for `state_eq_koopmanStateTransitionMap` and
`toMatrix_fderiv_state_eq_STM` using a lower-triangular `2 × 2` linear ODE
`K = !![1, 0; 1, 2]` with left-eigenvector matrix `P = !![1, 0; 1, 1]`, distinct eigenvalues
`lam = ![1, 2]`, `B = P⁻¹`, and `L = id`. -/
theorem state_eq_koopmanStateTransitionMap_witness (tf t₀ : ℝ) (x₀ : Fin 2 → ℝ) :
    let K : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 2]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]
    let lam : Fin 2 → ℝ := ![1, 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := P⁻¹
    let Φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t y ↦ NormedSpace.exp (t • K) *ᵥ y
    (∀ y : Fin 2 → ℝ, Φ 0 y = y) ∧
      (∀ y : Fin 2 → ℝ, IsAutonomousOdeSol K.mulVec (fun t ↦ Φ t y)) ∧
      Differentiable ℝ (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) ∧
      (∀ (y : Fin 2 → ℝ) (i : Fin 2),
        koopmanGenerator K.mulVec (fun z ↦ id z i) y = (K.mulVec (id y)) i) ∧
      P * K = diagMatrix lam * P ∧
      IsUnit P ∧
      (∀ (y : Fin 2 → ℝ) (i : Fin 2), y i = ((B * P).mulVec (id y)) i) ∧
      Φ (tf - t₀) x₀ = koopmanStateTransitionMap B lam P id (tf - t₀) x₀ ∧
      LinearMap.toMatrix' (fderiv ℝ (fun y ↦ Φ (tf - t₀) y) x₀).toLinearMap =
        B * Matrix.diagonal (fun l ↦ Real.exp ((tf - t₀) * lam l)) * P *
          LinearMap.toMatrix' (fderiv ℝ (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) x₀).toLinearMap := by
  intro K P lam B Φ
  have hΦ₀ : ∀ y : Fin 2 → ℝ, Φ 0 y = y := fun y ↦ by
    simp [Φ]
  have hΦ : ∀ y : Fin 2 → ℝ, IsAutonomousOdeSol K.mulVec (fun t ↦ Φ t y) :=
    fun y ↦ isAutonomousOdeSol_exp_mulVec K y
  have hL : Differentiable ℝ (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) := differentiable_id
  have hL_inv : ∀ (y : Fin 2 → ℝ) (i : Fin 2),
      koopmanGenerator K.mulVec (fun z ↦ id z i) y = (K.mulVec (id y)) i := fun y i ↦ by
    have hd : HasFDerivAt (fun z : Fin 2 → ℝ ↦ id z i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt
    rw [koopmanGenerator_def, hd.fderiv]
    rfl
  have heig : P * K = diagMatrix lam * P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K, P, lam, diagMatrix, Matrix.mul_apply, Matrix.diagonal_apply,
        Fin.sum_univ_two]; norm_num
  have hdet_one : P.det = 1 := by
    rw [Matrix.det_fin_two]
    norm_num [P]
  have hdet_unit : IsUnit P.det := by
    rw [hdet_one]
    exact isUnit_one
  have hP : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr hdet_unit
  have hid : ∀ (y : Fin 2 → ℝ) (i : Fin 2), y i = ((B * P).mulVec (id y)) i := fun y i ↦ by
    have hBP : B * P = 1 := Matrix.nonsing_inv_mul P hdet_unit
    rw [hBP, Matrix.one_mulVec]
    rfl
  refine ⟨hΦ₀, hΦ, hL, hL_inv, heig, hP, hid, ?_, ?_⟩
  · exact state_eq_koopmanStateTransitionMap hΦ₀ hΦ B lam K P id hL hL_inv heig hP hid tf t₀ x₀
  · exact toMatrix_fderiv_state_eq_STM hΦ₀ hΦ B lam K P id hL hL_inv heig hP hid tf t₀ x₀

/-- Concrete joint-hypothesis non-vacuity witness for `observable_evol_of_galerkinMatrix` with
`d = 2, m = 2, q = 2`, `K = !![1, 0; 0, 2]`, `P = 1`, `A = (Real.sqrt 3)⁻¹ • 1`,
`basis = ![Pi.single 0 1, Pi.single 1 1]`, and `g i x = x i`. -/
theorem observable_evol_of_galerkinMatrix_witness (t t₀ : ℝ) (x₀ : Fin 2 → ℝ) :
    let K : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
    let x : ℝ → Fin 2 → ℝ := fun s ↦ NormedSpace.exp (s • K) *ᵥ x₀
    let basis : Fin 2 → (Fin 2 → ℕ) := ![Pi.single 0 1, Pi.single 1 1]
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let lam : Fin 2 → ℝ := ![1, 2]
    let A : Matrix (Fin 2) (Fin 2) ℝ := (Real.sqrt 3)⁻¹ • 1
    let g : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i y ↦ y i
    IsAutonomousOdeSol K.mulVec x ∧
      Function.Injective basis ∧
      (∀ (i : Fin 2) (y : Fin 2 → ℝ),
        koopmanGenerator K.mulVec (legendreBasis 2 (basis i)) y =
          ∑ k : Fin 2, K i k * legendreBasis 2 (basis k) y) ∧
      P * galerkinKoopmanMatrix K.mulVec basis = diagMatrix lam * P ∧
      P⁻¹ * P = 1 ∧
      P * P⁻¹ = 1 ∧
      (∀ (i : Fin 2) (y : Fin 2 → ℝ),
        g i y = ∑ ℓ : Fin 2, A i ℓ * legendreBasis 2 (basis ℓ) y) ∧
      (fun i ↦ g i (x t)) =
        (observableProjectionMatrix g basis * P⁻¹ *
          exp ((t - t₀) • diagMatrix lam) * P).mulVec
            (fun k ↦ legendreBasis 2 (basis k) (x t₀)) := by
  intro K x basis P lam A g
  have hx : IsAutonomousOdeSol K.mulVec x := isAutonomousOdeSol_exp_mulVec K x₀
  have hinj : Function.Injective basis := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 : basis 0 0 = basis 1 0 := congrFun hij 0
      simp [basis] at h0
    · have h0 : basis 1 0 = basis 0 0 := congrFun hij 0
      simp [basis] at h0
    · rfl
  have hL0 : ∀ y : Fin 2 → ℝ, legendreBasis 2 (basis 0) y = Real.sqrt 3 * y 0 := fun y ↦ by
    rw [legendreBasis_def, tensorProbLegendreFun_def, Fin.prod_univ_two]
    change probLegendreFun (-1) 1 (basis 0 0) (y 0) *
        probLegendreFun (-1) 1 (basis 0 1) (y 1) = Real.sqrt 3 * y 0
    have hb00 : basis 0 0 = 1 := rfl
    have hb01 : basis 0 1 = 0 := rfl
    rw [hb00, hb01, probLegendreFun_one, probLegendreFun_zero]
    ring
  have hL1 : ∀ y : Fin 2 → ℝ, legendreBasis 2 (basis 1) y = Real.sqrt 3 * y 1 := fun y ↦ by
    rw [legendreBasis_def, tensorProbLegendreFun_def, Fin.prod_univ_two]
    change probLegendreFun (-1) 1 (basis 1 0) (y 0) *
        probLegendreFun (-1) 1 (basis 1 1) (y 1) = Real.sqrt 3 * y 1
    have hb10 : basis 1 0 = 0 := rfl
    have hb11 : basis 1 1 = 1 := rfl
    rw [hb10, hb11, probLegendreFun_zero, probLegendreFun_one]
    ring
  have hinv : ∀ (i : Fin 2) (y : Fin 2 → ℝ),
      koopmanGenerator K.mulVec (legendreBasis 2 (basis i)) y =
        ∑ k : Fin 2, K i k * legendreBasis 2 (basis k) y := by
    intro i y
    have hvf : (K.mulVec y) 0 = y 0 ∧ (K.mulVec y) 1 = 2 * y 1 := by
      simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i
    · change koopmanGenerator K.mulVec (legendreBasis 2 (basis 0)) y =
        ∑ k : Fin 2, K 0 k * legendreBasis 2 (basis k) y
      have hfun : legendreBasis 2 (basis 0) = fun z : Fin 2 → ℝ ↦ Real.sqrt 3 * z 0 :=
        funext hL0
      have hfderiv : HasFDerivAt (fun z : Fin 2 → ℝ ↦ Real.sqrt 3 * z 0)
          (Real.sqrt 3 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) y :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt).const_mul
          (Real.sqrt 3)
      rw [hfun, koopmanGenerator_def, hfderiv.fderiv, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, hvf.1, Fin.sum_univ_two]
      change Real.sqrt 3 * y 0 =
        K 0 0 * legendreBasis 2 (basis 0) y + K 0 1 * legendreBasis 2 (basis 1) y
      rw [hL0, hL1]
      simp [K]
    · change koopmanGenerator K.mulVec (legendreBasis 2 (basis 1)) y =
        ∑ k : Fin 2, K 1 k * legendreBasis 2 (basis k) y
      have hfun : legendreBasis 2 (basis 1) = fun z : Fin 2 → ℝ ↦ Real.sqrt 3 * z 1 :=
        funext hL1
      have hfderiv : HasFDerivAt (fun z : Fin 2 → ℝ ↦ Real.sqrt 3 * z 1)
          (Real.sqrt 3 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) y :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).const_mul
          (Real.sqrt 3)
      rw [hfun, koopmanGenerator_def, hfderiv.fderiv, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, hvf.2, Fin.sum_univ_two]
      change Real.sqrt 3 * (2 * y 1) =
        K 1 0 * legendreBasis 2 (basis 0) y + K 1 1 * legendreBasis 2 (basis 1) y
      rw [hL0, hL1]
      simp only [K, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, zero_add]
      ring
  have hgal : galerkinKoopmanMatrix K.mulVec basis = K :=
    galerkinKoopmanMatrix_eq_of_invariant hinj K hinv
  have heig : P * galerkinKoopmanMatrix K.mulVec basis = diagMatrix lam * P := by
    rw [hgal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, K, lam, diagMatrix]
  have hP_inv : P⁻¹ * P = 1 := by simp [P]
  have hP_inv' : P * P⁻¹ = 1 := by simp [P]
  have hg : ∀ (i : Fin 2) (y : Fin 2 → ℝ),
      g i y = ∑ ℓ : Fin 2, A i ℓ * legendreBasis 2 (basis ℓ) y := by
    intro i y
    have hsq_ne : Real.sqrt 3 ≠ 0 := by positivity
    fin_cases i
    · change y 0 = ∑ ℓ : Fin 2, A 0 ℓ * legendreBasis 2 (basis ℓ) y
      rw [Fin.sum_univ_two, hL0, hL1]
      simp [A, hsq_ne]
    · change y 1 = ∑ ℓ : Fin 2, A 1 ℓ * legendreBasis 2 (basis ℓ) y
      rw [Fin.sum_univ_two, hL0, hL1]
      simp [A, hsq_ne]
  refine ⟨hx, hinj, hinv, heig, hP_inv, hP_inv', hg, ?_⟩
  exact observable_evol_of_galerkinMatrix hx basis hinj P lam hinv heig hP_inv hP_inv' g hg t t₀

/-- Concrete joint-hypothesis non-vacuity witness for `state_eq_koopmanStateTransitionMapC` using
the planar rotation `K = !![0, -1; 1, 0]` with complex eigenvalues `±i`, complex left-eigenvector
matrix `P = !![1, i; 1, -i]`, `B = (1 / 2) • !![1, 1; -i, i]`, and `L = id`. -/
theorem state_eq_koopmanStateTransitionMapC_witness (tf t₀ : ℝ) (x₀ : Fin 2 → ℝ) :
    let K : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 1, -Complex.I]
    let lam : Fin 2 → ℂ := ![Complex.I, -Complex.I]
    let B : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • !![1, 1; -Complex.I, Complex.I]
    let Φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t y ↦ NormedSpace.exp (t • K) *ᵥ y
    (∀ y : Fin 2 → ℝ, Φ 0 y = y) ∧
      (∀ y : Fin 2 → ℝ, IsAutonomousOdeSol K.mulVec (fun t ↦ Φ t y)) ∧
      Differentiable ℝ (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) ∧
      (∀ (y : Fin 2 → ℝ) (i : Fin 2),
        koopmanGenerator K.mulVec (fun z ↦ id z i) y = (K.mulVec (id y)) i) ∧
      P * K.map Complex.ofReal = diagMatrixC lam * P ∧
      IsUnit P ∧
      (∀ (y : Fin 2 → ℝ) (i : Fin 2),
        (y i : ℂ) = ((B * P).mulVec (fun k ↦ (id y k : ℂ))) i) ∧
      (fun i ↦ (Φ (tf - t₀) x₀ i : ℂ)) =
        koopmanStateTransitionMapC B lam P id (tf - t₀) x₀ := by
  intro K P lam B Φ
  have hΦ₀ : ∀ y : Fin 2 → ℝ, Φ 0 y = y := fun y ↦ by simp [Φ]
  have hΦ : ∀ y : Fin 2 → ℝ, IsAutonomousOdeSol K.mulVec (fun t ↦ Φ t y) :=
    fun y ↦ isAutonomousOdeSol_exp_mulVec K y
  have hL : Differentiable ℝ (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) := differentiable_id
  have hL_inv : ∀ (y : Fin 2 → ℝ) (i : Fin 2),
      koopmanGenerator K.mulVec (fun z ↦ id z i) y = (K.mulVec (id y)) i := fun y i ↦ by
    have hd : HasFDerivAt (fun z : Fin 2 → ℝ ↦ id z i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt
    rw [koopmanGenerator_def, hd.fderiv]
    rfl
  have heig : P * K.map Complex.ofReal = diagMatrixC lam * P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K, P, lam, diagMatrixC, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  have hBP : B * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, P, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]
    all_goals norm_num
  have hPB : P * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, P, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]
    all_goals norm_num
  have hP : IsUnit P := ⟨⟨P, B, hPB, hBP⟩, rfl⟩
  have hid : ∀ (y : Fin 2 → ℝ) (i : Fin 2),
      (y i : ℂ) = ((B * P).mulVec (fun k ↦ (id y k : ℂ))) i := fun y i ↦ by
    rw [hBP, Matrix.one_mulVec]
    rfl
  refine ⟨hΦ₀, hΦ, hL, hL_inv, heig, hP, hid, ?_⟩
  exact state_eq_koopmanStateTransitionMapC hΦ₀ hΦ B lam K P id hL hL_inv heig hP hid tf t₀ x₀

end Witnesses

end Papers.arxiv_2212_01390
