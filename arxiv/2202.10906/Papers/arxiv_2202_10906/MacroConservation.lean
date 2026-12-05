module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Mathiaud, Luc Mieussens, Marcel
   Pfeiffer, "An ES-BGK model for diatomic gases with correct relaxation rates for internal
   energies", arXiv:2202.10906 (v1), https://arxiv.org/abs/2202.10906, DOI:
   https://doi.org/10.1016/j.euromechflu.2022.07.003. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2202_10906.Distributions
public import Papers.arxiv_2202_10906.Thermodynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Spatial Differential Operators and Macroscopic Conservation Laws

Formalizes the spatial differential operators, total energy decomposition, and macroscopic
conservation laws (Section 5, `sec: chap`, `eq: conservation`) of Mathiaud, Mieussens, and
Pfeiffer (`arXiv:2202.10906v1`).

## Main declarations

- Spatial differential and tensor operators: `spatialGrad`, `spatialDiv`, `velGrad`, `matrixDiv`,
  `matrixMulVec`, `matrixDoubleDot`, `outerProduct`.
- Total energy decomposition and macroscopic conservation:
  `totalEnergyDensity_eq_kinetic_add_internal`, `macroscopic_conservation_laws`.

## Source correspondence

- `ms.tex` (`arXiv:2202.10906v1`):
  ,  (lines 1273–1307).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter Topology Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2202_10906

/-! ### 1. Spatial Differential and Matrix Operators -/

/-- Spatial gradient `∇φ(x)` of a scalar field `φ : ℝ³ → ℝ`. -/
def spatialGrad (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun a ↦ fderiv ℝ φ x (EuclideanSpace.single a 1)

@[simp, grind =] theorem spatialGrad_apply (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    spatialGrad φ x a = fderiv ℝ φ x (EuclideanSpace.single a 1) := by rfl

/-- Spatial divergence `∇ · F(x)` of a vector field `F : ℝ³ → ℝ³`. -/
def spatialDiv (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ a : Fin 3, fderiv ℝ (fun y ↦ F y a) x (EuclideanSpace.single a 1)

@[simp, grind =] theorem spatialDiv_apply (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv F x = ∑ a : Fin 3, fderiv ℝ (fun y ↦ F y a) x (EuclideanSpace.single a 1) := by rfl

/-- Velocity gradient matrix `(∇u(x))_{a,b} = ∂_{x_b} u_a(x)`. -/
def velGrad (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ fderiv ℝ (fun y ↦ u y a) x (EuclideanSpace.single b 1)

@[simp, grind =] theorem velGrad_apply (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) :
    velGrad u x a b = fderiv ℝ (fun y ↦ u y a) x (EuclideanSpace.single b 1) := by rfl

/-- Row-wise spatial divergence `(∇ · M(x))_a = ∑_b ∂_{x_b} M_{a,b}(x)` of a matrix field `M`. -/
def matrixDiv (M : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun a ↦ ∑ b : Fin 3, fderiv ℝ (fun y ↦ M y a b) x (EuclideanSpace.single b 1)

@[simp, grind =] theorem matrixDiv_apply (M : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    matrixDiv M x a = ∑ b : Fin 3, fderiv ℝ (fun y ↦ M y a b) x (EuclideanSpace.single b 1) := by
  rfl

/-- Matrix-vector product `(M u)_a = ∑_b M_{a,b} u_b`. -/
def matrixMulVec (M : Matrix (Fin 3) (Fin 3) ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun a ↦ ∑ b : Fin 3, M a b * u b

@[simp, grind =] theorem matrixMulVec_apply (M : Matrix (Fin 3) (Fin 3) ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    matrixMulVec M u a = ∑ b : Fin 3, M a b * u b := by rfl

/-- Frobenius double-dot product `A : B = ∑_{a,b} A_{a,b} B_{a,b}` on `3 × 3` real matrices. -/
def matrixDoubleDot (A B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, A a b * B a b

@[simp, grind =] theorem matrixDoubleDot_apply (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixDoubleDot A B = ∑ a : Fin 3, ∑ b : Fin 3, A a b * B a b := by rfl

/-- Outer product `(u ⊗ w)_{a,b} = u_a w_b` of two vectors in `ℝ³`. -/
def outerProduct (u w : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ u a * w b

@[simp, grind =] theorem outerProduct_apply (u w : EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) :
    outerProduct u w a b = u a * w b := by rfl

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)
private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- Coordinate differentiability of a differentiable vector field `ℝ³ → ℝ³`. -/
lemma diff_coord {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) (c : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ u y c) x :=
  ((EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt.comp x hu.hasFDerivAt).differentiableAt

/-- Coordinate differentiability of a matrix-vector product `M(y) u(y)`. -/
lemma diff_matVec {M : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hM : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ M y a b) x) (hu : DifferentiableAt ℝ u x)
    (b : Fin 3) : DifferentiableAt ℝ (fun y ↦ matrixMulVec (M y) (u y) b) x := by
  have hc := diff_coord hu
  simp only [matrixMulVec_apply, Fin.sum_univ_three]
  exact (((hM b 0).fun_mul (hc 0)).fun_add ((hM b 1).fun_mul (hc 1))).fun_add
    ((hM b 2).fun_mul (hc 2))

/-- Directional derivative of `‖u(y)‖²` along coordinate axis `b`. -/
lemma fderiv_norm_sq_apply {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) (b : Fin 3) :
    fderiv ℝ (fun y ↦ ‖u y‖ ^ 2) x (EuclideanSpace.single b 1) =
      2 * (u x 0 * fderiv ℝ (fun y ↦ u y 0) x (EuclideanSpace.single b 1) +
        u x 1 * fderiv ℝ (fun y ↦ u y 1) x (EuclideanSpace.single b 1) +
        u x 2 * fderiv ℝ (fun y ↦ u y 2) x (EuclideanSpace.single b 1)) := by
  have hc := diff_coord hu
  rw [show (fun y ↦ ‖u y‖ ^ 2) = fun y ↦ u y 0 * u y 0 + u y 1 * u y 1 + u y 2 * u y 2 by
        ext y; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; ring,
    fderiv_fun_add (((hc 0).fun_mul (hc 0)).fun_add ((hc 1).fun_mul (hc 1)))
      ((hc 2).fun_mul (hc 2)),
    fderiv_fun_add ((hc 0).fun_mul (hc 0)) ((hc 1).fun_mul (hc 1)),
    fderiv_fun_mul (hc 0) (hc 0), fderiv_fun_mul (hc 1) (hc 1), fderiv_fun_mul (hc 2) (hc 2)]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- Chain rule for `fderiv` of a scalar composition `g ∘ φ` along coordinate axis `b`. -/
lemma fderiv_comp_scalar_apply {g : ℝ → ℝ} {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} {g' : ℝ}
    (hg : HasDerivAt g g' (φ x)) (hφ : DifferentiableAt ℝ φ x) (b : Fin 3) :
    fderiv ℝ (fun y ↦ g (φ y)) x (EuclideanSpace.single b 1) =
      g' * fderiv ℝ φ x (EuclideanSpace.single b 1) := by
  have h := (hg.comp_hasFDerivAt x hφ.hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ g (φ y)) x = g' • fderiv ℝ φ x at h; rw [h]; simp [smul_eq_mul]

/-- Matrix divergence of an isotropic scalar matrix field `p(y) I` equals `∇p(x)`. -/
lemma matrixDiv_scalar_one (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    matrixDiv (fun y ↦ p y • (1 : Matrix (Fin 3) (Fin 3) ℝ)) x = spatialGrad p x := by
  ext a; rw [matrixDiv_apply, spatialGrad_apply, Fin.sum_univ_three]
  fin_cases a <;> simp [Matrix.smul_apply, fderiv_const_apply]

/-- Additivity of row-wise matrix divergence. -/
lemma matrixDiv_add {A B : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hA : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ A y a b) x)
    (hB : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ B y a b) x) :
    matrixDiv (fun y ↦ A y + B y) x = matrixDiv A x + matrixDiv B x := by
  ext a; simp only [matrixDiv_apply, PiLp.add_apply, Matrix.add_apply, Fin.sum_univ_three]
  rw [fderiv_fun_add (hA a 0) (hB a 0), fderiv_fun_add (hA a 1) (hB a 1),
    fderiv_fun_add (hA a 2) (hB a 2)]
  simp only [add_apply]; ring

/-- Subtraction law for row-wise matrix divergence. -/
lemma matrixDiv_sub {A B : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hA : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ A y a b) x)
    (hB : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ B y a b) x) :
    matrixDiv (fun y ↦ A y - B y) x = matrixDiv A x - matrixDiv B x := by
  ext a; simp only [matrixDiv_apply, PiLp.sub_apply, Matrix.sub_apply, Fin.sum_univ_three]
  rw [fderiv_fun_sub (hA a 0) (hB a 0), fderiv_fun_sub (hA a 1) (hB a 1),
    fderiv_fun_sub (hA a 2) (hB a 2)]
  simp only [sub_apply]; ring

/-- Scalar multiplication law for row-wise matrix divergence. -/
lemma matrixDiv_smul (c : ℝ) {A : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hA : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ A y a b) x) :
    matrixDiv (fun y ↦ c • A y) x = c • matrixDiv A x := by
  ext a; simp only [matrixDiv_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_three]
  rw [fderiv_const_mul (hA a 0) c, fderiv_const_mul (hA a 1) c,
    fderiv_const_mul (hA a 2) c]
  simp only [smul_apply, smul_eq_mul]; ring

/-- Additivity of spatial divergence. -/
lemma spatialDiv_add {F G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ b : Fin 3, DifferentiableAt ℝ (fun y ↦ F y b) x)
    (hG : ∀ b : Fin 3, DifferentiableAt ℝ (fun y ↦ G y b) x) :
    spatialDiv (fun y ↦ F y + G y) x = spatialDiv F x + spatialDiv G x := by
  simp only [spatialDiv_apply, PiLp.add_apply, Fin.sum_univ_three]
  rw [fderiv_fun_add (hF 0) (hG 0), fderiv_fun_add (hF 1) (hG 1), fderiv_fun_add (hF 2) (hG 2)]
  simp only [add_apply]; ring

/-- Subtraction law for spatial divergence. -/
lemma spatialDiv_sub {F G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ b : Fin 3, DifferentiableAt ℝ (fun y ↦ F y b) x)
    (hG : ∀ b : Fin 3, DifferentiableAt ℝ (fun y ↦ G y b) x) :
    spatialDiv (fun y ↦ F y - G y) x = spatialDiv F x - spatialDiv G x := by
  simp only [spatialDiv_apply, PiLp.sub_apply, Fin.sum_univ_three]
  rw [fderiv_fun_sub (hF 0) (hG 0), fderiv_fun_sub (hF 1) (hG 1), fderiv_fun_sub (hF 2) (hG 2)]
  simp only [sub_apply]; ring

/-- Scalar multiplication law for spatial divergence. -/
lemma spatialDiv_smul (c : ℝ) {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ b : Fin 3, DifferentiableAt ℝ (fun y ↦ F y b) x) :
    spatialDiv (fun y ↦ c • F y) x = c * spatialDiv F x := by
  simp only [spatialDiv_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  rw [fderiv_const_mul (hF 0) c, fderiv_const_mul (hF 1) c,
    fderiv_const_mul (hF 2) c]
  simp only [smul_apply, smul_eq_mul]; ring

/-- Product rule for spatial divergence `∇ · (φ u) = ⟨∇φ, u⟩ + φ (∇ · u)`. -/
lemma spatialDiv_scalar_smul {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    spatialDiv (fun y ↦ φ y • u y) x = ⟪spatialGrad φ x, u x⟫ + φ x * spatialDiv u x := by
  rw [spatialDiv_apply, spatialDiv_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial, spatialGrad_apply, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul]
  have hmul : ∀ a : Fin 3, fderiv ℝ (fun y ↦ φ y * u y a) x (EuclideanSpace.single a 1) =
      φ x * fderiv ℝ (fun y ↦ u y a) x (EuclideanSpace.single a 1) +
        fderiv ℝ φ x (EuclideanSpace.single a 1) * u x a := fun a ↦ by
    rw [fderiv_fun_mul hφ (diff_coord hu a)]
    simp [smul_eq_mul]; ring
  rw [hmul 0, hmul 1, hmul 2]; ring

/-! ### 2. Total Energy Identity and Macroscopic Conservation Laws -/

private lemma kineticIntegral_add₃ {f₁ f₂ f₃ : Vec3 → ℝ → ℕ → ℝ}
    (h₁ : HasKineticIntegrals f₁) (h₂ : HasKineticIntegrals f₂) (h₃ : HasKineticIntegrals f₃) :
    kineticIntegral (fun v ε i ↦ f₁ v ε i + f₂ v ε i + f₃ v ε i) =
      kineticIntegral f₁ + kineticIntegral f₂ + kineticIntegral f₃ := by
  rw [kineticIntegral_add (h₁.add h₂) h₃, kineticIntegral_add h₁ h₂]

private lemma kineticIntegral_add₄ {f₁ f₂ f₃ f₄ : Vec3 → ℝ → ℕ → ℝ}
    (h₁ : HasKineticIntegrals f₁) (h₂ : HasKineticIntegrals f₂)
    (h₃ : HasKineticIntegrals f₃) (h₄ : HasKineticIntegrals f₄) :
    kineticIntegral (fun v ε i ↦ f₁ v ε i + f₂ v ε i + f₃ v ε i + f₄ v ε i) =
      kineticIntegral f₁ + kineticIntegral f₂ + kineticIntegral f₃ + kineticIntegral f₄ := by
  rw [kineticIntegral_add ((h₁.add h₂).add h₃) h₄, kineticIntegral_add₃ h₁ h₂ h₃]

private lemma hasKineticIntegrals_centered_vel {f : Vec3 → ℝ → ℕ → ℝ} (hf : HasKineticIntegrals f)
    {a : Fin 3} (hva : HasKineticIntegrals (fun v ε i ↦ v a * f v ε i)) (c : ℝ) :
    HasKineticIntegrals (fun v ε i ↦ (v a - c) * f v ε i) := by
  rw [show (fun v ε i ↦ (v a - c) * f v ε i) = fun v ε i ↦ v a * f v ε i - c * f v ε i by
    ext v ε i; ring]
  exact hva.sub (hf.const_mul c)

private lemma kineticIntegral_centered_vel_zero {f : Vec3 → ℝ → ℕ → ℝ} (hf : HasKineticIntegrals f)
    (hvel : ∀ a : Fin 3, HasKineticIntegrals (fun v ε i ↦ v a * f v ε i))
    (hρ : massDensity f ≠ 0) (a : Fin 3) :
    kineticIntegral (fun v ε i ↦ (v a - bulkVelocity f a) * f v ε i) = 0 := by
  have hmom : kineticIntegral (fun v ε i ↦ v a * f v ε i) = massDensity f * bulkVelocity f a := by
    rw [bulkVelocity_apply, momentumDensity_apply, mul_inv_cancel_left₀ hρ]
  rw [show (fun v ε i ↦ (v a - bulkVelocity f a) * f v ε i) =
        fun v ε i ↦ v a * f v ε i - bulkVelocity f a * f v ε i by ext v ε i; ring,
    kineticIntegral_sub (hvel a) (hf.const_mul _), kineticIntegral_const_mul,
    hmom, massDensity_apply]; ring

private lemma norm_sq_centered_vel (v u : Vec3) : ‖v‖ ^ 2 = ‖v - u‖ ^ 2 + ‖u‖ ^ 2 +
    2 * (u 0 * (v 0 - u 0) + u 1 * (v 1 - u 1) + u 2 * (v 2 - u 2)) := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [PiLp.sub_apply]; ring

/-- Total energy density decomposition `ℰ(f) = (1/2) ρ(f) |u(f)|² + ρ(f) E(f)`
(Section 5, line 1287). -/
theorem totalEnergyDensity_eq_kinetic_add_internal {R T₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ} (hf : HasKineticIntegrals f)
    (hvel : ∀ a : Fin 3, HasKineticIntegrals (fun v ε i ↦ v a * f v ε i))
    (he : HasKineticIntegrals
      (fun v ε i ↦ ((1 / 2) * ‖v - bulkVelocity f‖ ^ 2 + ε + (i : ℝ) * R * T₀) * f v ε i))
    (hρ : massDensity f ≠ 0) :
    totalEnergyDensity R T₀ f =
      (1 / 2) * massDensity f * ‖bulkVelocity f‖ ^ 2 +
        massDensity f * specificInternalEnergy R T₀ f := by
  set u := bulkVelocity f; have hdiff := kineticIntegral_centered_vel_zero hf hvel hρ
  have h2 : ∀ a : Fin 3, HasKineticIntegrals (fun v ε i ↦ u a * ((v a - u a) * f v ε i)) :=
    fun a ↦ (hasKineticIntegrals_centered_vel hf (hvel a) (u a)).const_mul (u a)
  rw [totalEnergyDensity_apply,
    show (fun (v : Vec3) (ε : ℝ) (i : ℕ) ↦
          ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) * f v ε i) =
        fun (v : Vec3) (ε : ℝ) (i : ℕ) ↦
          ((1 / 2) * ‖v - u‖ ^ 2 + ε + (i : ℝ) * R * T₀) * f v ε i +
            ((1 / 2) * ‖u‖ ^ 2) * f v ε i +
            (u 0 * ((v 0 - u 0) * f v ε i) + u 1 * ((v 1 - u 1) * f v ε i) +
              u 2 * ((v 2 - u 2) * f v ε i)) by
      ext v ε i; rw [norm_sq_centered_vel v u]; ring,
    kineticIntegral_add₃ he (hf.const_mul ((1 / 2) * ‖u‖ ^ 2))
      ((h2 0).add (h2 1) |>.add (h2 2)),
    kineticIntegral_add₃ (h2 0) (h2 1) (h2 2), kineticIntegral_const_mul,
    kineticIntegral_const_mul, kineticIntegral_const_mul, kineticIntegral_const_mul,
    hdiff 0, hdiff 1, hdiff 2,
    show kineticIntegral (fun v ε i ↦ ((1 / 2) * ‖v - u‖ ^ 2 + ε + (i : ℝ) * R * T₀) * f v ε i) =
        massDensity f * specificInternalEnergy R T₀ f by
      rw [specificInternalEnergy_apply, mul_inv_cancel_left₀ hρ], ← massDensity_apply]; ring

private lemma momentum_flux_moment_eq {f : Vec3 → ℝ → ℕ → ℝ} (hf : HasKineticIntegrals f)
    (hvel : ∀ a : Fin 3, HasKineticIntegrals (fun v ε i ↦ v a * f v ε i))
    (hP : ∀ a b : Fin 3, HasKineticIntegrals
      (fun v ε i ↦ (v a - bulkVelocity f a) * (v b - bulkVelocity f b) * f v ε i))
    (hρ : massDensity f ≠ 0) (a b : Fin 3) :
    kineticIntegral (fun v ε i ↦ v a * v b * f v ε i) =
      massDensity f * bulkVelocity f a * bulkVelocity f b + pressureTensor f a b := by
  set u := bulkVelocity f; have hdiff := kineticIntegral_centered_vel_zero hf hvel hρ
  rw [show (fun v ε i ↦ v a * v b * f v ε i) = fun v ε i ↦
        (v a - u a) * (v b - u b) * f v ε i + u a * ((v b - u b) * f v ε i) +
          u b * ((v a - u a) * f v ε i) + (u a * u b) * f v ε i by ext v ε i; ring,
    kineticIntegral_add₄ (hP a b) ((hasKineticIntegrals_centered_vel hf (hvel b) (u b)).const_mul _)
      ((hasKineticIntegrals_centered_vel hf (hvel a) (u a)).const_mul _) (hf.const_mul _),
    kineticIntegral_const_mul, kineticIntegral_const_mul, kineticIntegral_const_mul,
    hdiff b, hdiff a, ← pressureTensor_apply, ← massDensity_apply]; ring

private lemma energy_flux_moment_eq {R T₀ : ℝ} {f : Vec3 → ℝ → ℕ → ℝ} (hf : HasKineticIntegrals f)
    (hvel : ∀ a : Fin 3, HasKineticIntegrals (fun v ε i ↦ v a * f v ε i))
    (hP : ∀ a b : Fin 3, HasKineticIntegrals
      (fun v ε i ↦ (v a - bulkVelocity f a) * (v b - bulkVelocity f b) * f v ε i))
    (he : HasKineticIntegrals (fun v ε i ↦ ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) * f v ε i))
    (hq : ∀ b : Fin 3, HasKineticIntegrals
      (fun v ε i ↦ ((1 / 2) * ‖v - bulkVelocity f‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
        (v b - bulkVelocity f b) * f v ε i))
    (hρ : massDensity f ≠ 0) (b : Fin 3) :
    kineticIntegral (fun v ε i ↦ ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) * v b * f v ε i) =
      totalEnergyDensity R T₀ f * bulkVelocity f b +
        matrixMulVec (pressureTensor f) (bulkVelocity f) b + heatFlux R T₀ f b := by
  set u := bulkVelocity f
  have h2 : ∀ a : Fin 3, HasKineticIntegrals
      (fun v ε i ↦ u a * ((v a - u a) * (v b - u b) * f v ε i)) := fun a ↦ (hP a b).const_mul (u a)
  rw [show (fun (v : Vec3) (ε : ℝ) (i : ℕ) ↦
          ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) * v b * f v ε i) =
        fun (v : Vec3) (ε : ℝ) (i : ℕ) ↦
          u b * (((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) * f v ε i) +
            ((1 / 2) * ‖v - u‖ ^ 2 + ε + (i : ℝ) * R * T₀) * (v b - u b) * f v ε i +
            (u 0 * ((v 0 - u 0) * (v b - u b) * f v ε i) +
              u 1 * ((v 1 - u 1) * (v b - u b) * f v ε i) +
              u 2 * ((v 2 - u 2) * (v b - u b) * f v ε i)) +
            ((1 / 2) * ‖u‖ ^ 2) * ((v b - u b) * f v ε i) by
      ext v ε i; rw [norm_sq_centered_vel v u]; ring,
    kineticIntegral_add₄ (he.const_mul (u b)) (hq b) ((h2 0).add (h2 1) |>.add (h2 2))
      ((hasKineticIntegrals_centered_vel hf (hvel b) (u b)).const_mul ((1 / 2) * ‖u‖ ^ 2)),
    kineticIntegral_add₃ (h2 0) (h2 1) (h2 2), kineticIntegral_const_mul, kineticIntegral_const_mul,
    kineticIntegral_const_mul, kineticIntegral_const_mul, kineticIntegral_const_mul,
    kineticIntegral_centered_vel_zero hf hvel hρ b, ← totalEnergyDensity_apply, ← heatFlux_apply]
  dsimp only [u]
  simp only [← pressureTensor_apply, matrixMulVec_apply, Fin.sum_univ_three]
  have hsym : ∀ a : Fin 3, pressureTensor f a b = pressureTensor f b a := fun a ↦ by
    simp only [pressureTensor_apply]; congr 1; ext v ε i; ring
  rw [hsym 0, hsym 1, hsym 2]; ring

private lemma kineticIntegral_transport_eq {f Q : ℝ → Vec3 → Vec3 → ℝ → ℕ → ℝ} {t : ℝ} {x : Vec3}
    (w : Vec3 → ℝ → ℕ → ℝ)
    (hkin : ∀ v ε i, deriv (fun s ↦ f s x v ε i) t +
      ∑ b : Fin 3, v b * fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single b 1) = Q t x v ε i)
    (hdt : HasKineticIntegrals (fun v ε i ↦ w v ε i * deriv (fun s ↦ f s x v ε i) t))
    (hdx : ∀ b : Fin 3, HasKineticIntegrals
      (fun v ε i ↦ w v ε i * v b * fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single b 1))) :
    kineticIntegral (fun v ε i ↦ w v ε i * Q t x v ε i) =
      kineticIntegral (fun v ε i ↦ w v ε i * deriv (fun s ↦ f s x v ε i) t) +
        ∑ b : Fin 3, kineticIntegral (fun v ε i ↦
          w v ε i * v b * fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single b 1)) := by
  rw [show (fun v ε i ↦ w v ε i * Q t x v ε i) = fun v ε i ↦
        w v ε i * deriv (fun s ↦ f s x v ε i) t +
          w v ε i * v 0 * fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single 0 1) +
          w v ε i * v 1 * fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single 1 1) +
          w v ε i * v 2 * fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single 2 1) by
        ext v ε i; rw [← hkin v ε i, Fin.sum_univ_three]; ring,
    kineticIntegral_add₄ hdt (hdx 0) (hdx 1) (hdx 2), Fin.sum_univ_three]; ring

/-- Macroscopic conservation laws of mass, momentum, and total energy derived from the kinetic
transport equation and collision conservation invariants (Eq. `eq: conservation`, lines 1278–1284).
-/
theorem macroscopic_conservation_laws {R T₀ : ℝ}
    {f Q : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hkin : ∀ v ε i, deriv (fun s ↦ f s x v ε i) t +
      ∑ b : Fin 3, v b * fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single b 1) = Q t x v ε i)
    (hρ_ne : ∀ y, massDensity (f t y) ≠ 0) (hf : ∀ y, HasKineticIntegrals (f t y))
    (hvel : ∀ y (a : Fin 3), HasKineticIntegrals (fun v ε i ↦ v a * f t y v ε i))
    (hP : ∀ y (a b : Fin 3), HasKineticIntegrals
      (fun v ε i ↦ (v a - bulkVelocity (f t y) a) * (v b - bulkVelocity (f t y) b) * f t y v ε i))
    (he : ∀ y, HasKineticIntegrals
      (fun v ε i ↦ ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) * f t y v ε i))
    (hq : ∀ y (b : Fin 3), HasKineticIntegrals
      (fun v ε i ↦ ((1 / 2) * ‖v - bulkVelocity (f t y)‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
        (v b - bulkVelocity (f t y) b) * f t y v ε i))
    (hdiff_ρ : DifferentiableAt ℝ (fun y ↦ massDensity (f t y)) x)
    (hdiff_u : DifferentiableAt ℝ (fun y ↦ bulkVelocity (f t y)) x)
    (hdiff_P : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ pressureTensor (f t y) a b) x)
    (hdiff_E : DifferentiableAt ℝ (fun y ↦ totalEnergyDensity R T₀ (f t y)) x)
    (hdiff_q : ∀ b : Fin 3, DifferentiableAt ℝ (fun y ↦ heatFlux R T₀ (f t y) b) x)
    (hdt_f : HasKineticIntegrals (fun v ε i ↦ deriv (fun s ↦ f s x v ε i) t))
    (hdx_f : ∀ b : Fin 3, HasKineticIntegrals
      (fun v ε i ↦ v b * fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single b 1)))
    (hdt_vf : ∀ a : Fin 3, HasKineticIntegrals (fun v ε i ↦ v a * deriv (fun s ↦ f s x v ε i) t))
    (hdx_vf : ∀ a b : Fin 3, HasKineticIntegrals
      (fun v ε i ↦ v a * v b * fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single b 1)))
    (hdt_ef : HasKineticIntegrals
      (fun v ε i ↦ ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) * deriv (fun s ↦ f s x v ε i) t))
    (hdx_ef : ∀ b : Fin 3, HasKineticIntegrals
      (fun v ε i ↦ ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
        v b * fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single b 1)))
    (hcomm_dt_ρ : deriv (fun s ↦ massDensity (f s x)) t =
      kineticIntegral (fun v ε i ↦ deriv (fun s ↦ f s x v ε i) t))
    (hcomm_dx_ρ : ∀ b : Fin 3,
      fderiv ℝ (fun y ↦ kineticIntegral (fun v ε i ↦ v b * f t y v ε i)) x
        (EuclideanSpace.single b 1) =
        kineticIntegral (fun v ε i ↦ v b * fderiv ℝ (fun y ↦ f t y v ε i) x
          (EuclideanSpace.single b 1)))
    (hcomm_dt_u : ∀ a : Fin 3, deriv (fun s ↦ momentumDensity (f s x) a) t =
      kineticIntegral (fun v ε i ↦ v a * deriv (fun s ↦ f s x v ε i) t))
    (hcomm_dx_u : ∀ a b : Fin 3,
      fderiv ℝ (fun y ↦ kineticIntegral (fun v ε i ↦ v a * v b * f t y v ε i)) x
        (EuclideanSpace.single b 1) =
        kineticIntegral (fun v ε i ↦ v a * v b * fderiv ℝ (fun y ↦ f t y v ε i) x
          (EuclideanSpace.single b 1)))
    (hcomm_dt_E : deriv (fun s ↦ totalEnergyDensity R T₀ (f s x)) t =
      kineticIntegral (fun v ε i ↦
        ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) * deriv (fun s ↦ f s x v ε i) t))
    (hcomm_dx_E : ∀ b : Fin 3,
      fderiv ℝ (fun y ↦ kineticIntegral (fun v ε i ↦
        ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) * v b * f t y v ε i)) x
        (EuclideanSpace.single b 1) =
        kineticIntegral (fun v ε i ↦ ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
          v b * fderiv ℝ (fun y ↦ f t y v ε i) x (EuclideanSpace.single b 1)))
    (hQ_mass : kineticIntegral (fun v ε i ↦ Q t x v ε i) = 0)
    (hQ_mom : ∀ a : Fin 3, kineticIntegral (fun v ε i ↦ v a * Q t x v ε i) = 0)
    (hQ_en : kineticIntegral
      (fun v ε i ↦ ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) * Q t x v ε i) = 0) :
    (deriv (fun s ↦ massDensity (f s x)) t +
        spatialDiv (fun y ↦ massDensity (f t y) • bulkVelocity (f t y)) x = 0) ∧
      (WithLp.toLp 2 (fun a ↦ deriv (fun s ↦ momentumDensity (f s x) a) t) +
        matrixDiv (fun y ↦
          massDensity (f t y) • outerProduct (bulkVelocity (f t y)) (bulkVelocity (f t y))) x +
        matrixDiv (fun y ↦ pressureTensor (f t y)) x = 0) ∧
      (deriv (fun s ↦ totalEnergyDensity R T₀ (f s x)) t +
        spatialDiv (fun y ↦ totalEnergyDensity R T₀ (f t y) • bulkVelocity (f t y)) x +
        spatialDiv (fun y ↦ matrixMulVec (pressureTensor (f t y)) (bulkVelocity (f t y))) x +
        spatialDiv (fun y ↦ heatFlux R T₀ (f t y)) x = 0) := by
  have hcomp_u := diff_coord hdiff_u
  refine ⟨?_, ?_, ?_⟩
  · have htr := kineticIntegral_transport_eq (fun _ _ _ ↦ 1) hkin
      (by simpa using hdt_f) (fun b ↦ by simpa using hdx_f b)
    simp only [one_mul, hQ_mass, ← hcomm_dt_ρ, ← hcomm_dx_ρ, Fin.sum_univ_three] at htr
    have hflux : ∀ b : Fin 3, (fun y ↦ kineticIntegral (fun v ε i ↦ v b * f t y v ε i)) =
        fun y ↦ (massDensity (f t y) • bulkVelocity (f t y)) b := fun b ↦ by
      ext y
      rw [PiLp.smul_apply, smul_eq_mul, bulkVelocity_apply, momentumDensity_apply,
        mul_inv_cancel_left₀ (hρ_ne y)]
    rw [hflux 0, hflux 1, hflux 2] at htr
    rw [spatialDiv_apply, Fin.sum_univ_three]; linarith
  · let M₁ : Vec3 → Mat3 :=
      fun y ↦ massDensity (f t y) • outerProduct (bulkVelocity (f t y)) (bulkVelocity (f t y))
    have hd1 : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ M₁ y a b) x := fun a b ↦ by
      rw [show (fun y ↦ M₁ y a b) =
          fun y ↦ massDensity (f t y) * (bulkVelocity (f t y) a * bulkVelocity (f t y) b) by
        ext y; simp [M₁, Matrix.smul_apply, outerProduct_apply, mul_assoc]]
      exact hdiff_ρ.fun_mul ((hcomp_u a).fun_mul (hcomp_u b))
    rw [add_assoc (WithLp.toLp 2 _), ← matrixDiv_add (A := M₁) hd1 hdiff_P]; ext a
    simp only [PiLp.add_apply, PiLp.zero_apply, matrixDiv_apply, Fin.sum_univ_three]
    have htr := kineticIntegral_transport_eq (fun v _ _ ↦ v a) hkin (hdt_vf a) (hdx_vf a)
    rw [hQ_mom a, ← hcomm_dt_u a, Fin.sum_univ_three, ← hcomm_dx_u a 0, ← hcomm_dx_u a 1,
      ← hcomm_dx_u a 2] at htr
    have hflux : ∀ b : Fin 3, (fun y ↦ kineticIntegral (fun v ε i ↦ v a * v b * f t y v ε i)) =
        fun y ↦ (M₁ y + pressureTensor (f t y)) a b := fun b ↦ by
      ext y; rw [momentum_flux_moment_eq (hf y) (hvel y) (hP y) (hρ_ne y) a b]
      simp [M₁, Matrix.add_apply, Matrix.smul_apply, outerProduct_apply, mul_assoc]
    rw [hflux 0, hflux 1, hflux 2] at htr; linarith
  · let F₁ : Vec3 → Vec3 := fun y ↦ totalEnergyDensity R T₀ (f t y) • bulkVelocity (f t y)
    let F₂ : Vec3 → Vec3 := fun y ↦ matrixMulVec (pressureTensor (f t y)) (bulkVelocity (f t y))
    have hd1 : ∀ b : Fin 3, DifferentiableAt ℝ (fun y ↦ F₁ y b) x := fun b ↦ by
      simpa [F₁, PiLp.smul_apply, smul_eq_mul] using hdiff_E.fun_mul (hcomp_u b)
    have hd2 := diff_matVec hdiff_P hdiff_u; simp only [add_assoc]
    rw [← spatialDiv_add (F := F₂) hd2 hdiff_q,
        ← spatialDiv_add (F := F₁) (G := fun y ↦ F₂ y + heatFlux R T₀ (f t y))
          hd1 (fun b ↦ (hd2 b).fun_add (hdiff_q b))]
    simp only [spatialDiv_apply, Fin.sum_univ_three]
    have htr := kineticIntegral_transport_eq
      (fun v ε i ↦ (1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) hkin hdt_ef hdx_ef
    rw [hQ_en, ← hcomm_dt_E, Fin.sum_univ_three, ← hcomm_dx_E 0, ← hcomm_dx_E 1,
      ← hcomm_dx_E 2] at htr
    have hflux : ∀ b : Fin 3, (fun y ↦ kineticIntegral (fun v ε i ↦
          ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) * v b * f t y v ε i)) =
        fun y ↦ (F₁ y + (F₂ y + heatFlux R T₀ (f t y))) b := fun b ↦ by
      ext y; rw [energy_flux_moment_eq (hf y) (hvel y) (hP y) (he y) (hq y) (hρ_ne y) b]
      simp [F₁, F₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_assoc]
    rw [hflux 0, hflux 1, hflux 2] at htr; linarith

end Papers.arxiv_2202_10906
