module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2202_08643.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2202_08643.CoordCalculus

/-!
# Periodic-Medium Two-Mode Helmholtz Slow-Envelope Dirac Reduction

Formalization of the slow-envelope two-mode Dirac reduction in Section VIII.C (`Periodic media`) of
S. A. R. Horsley, *Tutorial: Topology, waves, and the refractive index* (`arXiv:2202.08643v1`),
under standard Lean axioms.

## Main declarations

* `laplacian2D`, `helmholtzOp2D`: planar scalar Laplacian and 2D Helmholtz wave operator.
* `helmholtzOp2D_twoMode_expansion`, `helmholtzOp2D_twoMode_leading_iff`: exact $C^2$ two-mode
  Leibniz expansion and leading-order slow-envelope ansatz equation.
* `periodicDiracAlpha`, `periodicDiracMass`: effective Dirac velocity and mass matrices.
* `periodicDirac_projection_eq`, `periodicDirac_projection_eq_of_constOn`: unit-cell projection
  yielding the effective 2D Dirac equation.
* `periodicDiracMass_isHermitian`, `periodicDiracAlpha_isHermitian`: Hermiticity of the effective
  mass and velocity matrices.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`),
Section VIII.C (`\subsection{Periodic media}`, lines 1112--1154):
, , ,
, , and .
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Filter Matrix MeasureTheory Topology
open scoped ContDiff Matrix

/-! ### 1. Two-Mode Periodic Helmholtz Slow-Envelope Reduction -/

/-- Two-dimensional scalar Laplacian
$\nabla^2 \phi(x) = \partial_0^2 \phi(x) + \partial_1^2 \phi(x)$. -/
noncomputable def laplacian2D (φ : Vec2R → ℂ) (x : Vec2R) : ℂ :=
  coordDeriv 0 (coordDeriv 0 φ) x + coordDeriv 1 (coordDeriv 1 φ) x

lemma laplacian2D_def (φ : Vec2R → ℂ) :
    laplacian2D φ =
      fun x ↦ coordDeriv 0 (coordDeriv 0 φ) x + coordDeriv 1 (coordDeriv 1 φ) x := by rfl

@[simp, grind =]
lemma laplacian2D_apply (φ : Vec2R → ℂ) (x : Vec2R) :
    laplacian2D φ x = coordDeriv 0 (coordDeriv 0 φ) x + coordDeriv 1 (coordDeriv 1 φ) x := by rfl

/-- Two-dimensional Helmholtz operator $(\nabla^2 + k_0^2 \varepsilon(x))\phi(x)$
(`eq:periodic_helmholtz`). -/
noncomputable def helmholtzOp2D (k₀ : ℂ) (ε : Vec2R → ℂ) (φ : Vec2R → ℂ) (x : Vec2R) : ℂ :=
  laplacian2D φ x + k₀ ^ 2 * ε x * φ x

lemma helmholtzOp2D_def (k₀ : ℂ) (ε : Vec2R → ℂ) (φ : Vec2R → ℂ) :
    helmholtzOp2D k₀ ε φ = fun x ↦ laplacian2D φ x + k₀ ^ 2 * ε x * φ x := by rfl

@[simp, grind =]
lemma helmholtzOp2D_apply (k₀ : ℂ) (ε : Vec2R → ℂ) (φ : Vec2R → ℂ) (x : Vec2R) :
    helmholtzOp2D k₀ ε φ x = laplacian2D φ x + k₀ ^ 2 * ε x * φ x := by rfl

private lemma coordDeriv_sq_mul_complex (j : Fin 2) {f g : Vec2R → ℂ} {x : Vec2R}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    coordDeriv j (coordDeriv j (fun y ↦ f y * g y)) x =
      coordDeriv j (coordDeriv j f) x * g x + 2 * (coordDeriv j f x * coordDeriv j g x) +
        f x * coordDeriv j (coordDeriv j g) x := by
  have hev_f : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hev_g : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 g y := hg.eventually (by simp)
  have hev : coordDeriv j (fun z ↦ f z * g z) =ᶠ[𝓝 x]
      fun y ↦ coordDeriv j f y * g y + f y * coordDeriv j g y := by
    filter_upwards [hev_f, hev_g] with y hyf hyg
    exact coordDeriv_mul_complex j (hyf.differentiableAt (by simp))
      (hyg.differentiableAt (by simp))
  rw [coordDeriv_congr_nhds j hev]
  have hdf : DifferentiableAt ℝ (coordDeriv j f) x := differentiableAt_coordDeriv_of_contDiffAt j hf
  have hdg : DifferentiableAt ℝ (coordDeriv j g) x := differentiableAt_coordDeriv_of_contDiffAt j hg
  have hf1 : DifferentiableAt ℝ f x := hf.differentiableAt (by simp)
  have hg1 : DifferentiableAt ℝ g x := hg.differentiableAt (by simp)
  rw [coordDeriv_add j (hdf.fun_mul hg1) (hf1.fun_mul hdg),
    coordDeriv_mul_complex j hdf hg1, coordDeriv_mul_complex j hf1 hdg]
  ring

private lemma laplacian2D_mul_complex {f g : Vec2R → ℂ} {x : Vec2R}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacian2D (fun y ↦ f y * g y) x =
      laplacian2D f x * g x +
        2 * ∑ j : Fin 2, coordDeriv j g x * coordDeriv j f x +
        f x * laplacian2D g x := by
  rw [laplacian2D_apply, coordDeriv_sq_mul_complex 0 hf hg, coordDeriv_sq_mul_complex 1 hf hg,
    laplacian2D_apply, laplacian2D_apply, Fin.sum_univ_two]
  ring

private lemma laplacian2D_add_complex {f g : Vec2R → ℂ} {x : Vec2R}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacian2D (fun y ↦ f y + g y) x = laplacian2D f x + laplacian2D g x := by
  have hev : ∀ j : Fin 2, coordDeriv j (fun z ↦ f z + g z) =ᶠ[𝓝 x]
      fun y ↦ coordDeriv j f y + coordDeriv j g y := fun j ↦ by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hyf hyg
    exact coordDeriv_add j (hyf.differentiableAt (by simp)) (hyg.differentiableAt (by simp))
  rw [laplacian2D_apply, coordDeriv_congr_nhds 0 (hev 0), coordDeriv_congr_nhds 1 (hev 1),
    coordDeriv_add 0 (differentiableAt_coordDeriv_of_contDiffAt 0 hf)
      (differentiableAt_coordDeriv_of_contDiffAt 0 hg),
    coordDeriv_add 1 (differentiableAt_coordDeriv_of_contDiffAt 1 hf)
      (differentiableAt_coordDeriv_of_contDiffAt 1 hg),
    laplacian2D_apply, laplacian2D_apply]
  ring

/-- Exact two-mode $C^2$ Leibniz expansion of `helmholtzOp2D` around degenerate solutions
$\phi_0, \phi_1$ (`eq:periodic_helmholtz`--`eq:anzatz_equation`), separating the leading-order
first-derivative ansatz terms from the explicit higher-order remainder. -/
theorem helmholtzOp2D_twoMode_expansion (k₀ δk₀ : ℂ) (ε δε : Vec2R → ℂ)
    (φ a : Fin 2 → Vec2R → ℂ) {x : Vec2R}
    (ha : ∀ p : Fin 2, ContDiffAt ℝ 2 (a p) x)
    (hφ : ∀ p : Fin 2, ContDiffAt ℝ 2 (φ p) x)
    (hsol : ∀ p : Fin 2, helmholtzOp2D k₀ ε (φ p) x = 0) :
    helmholtzOp2D (k₀ + δk₀) (fun y ↦ ε y + δε y)
        (fun y ↦ a 0 y * φ 0 y + a 1 y * φ 1 y) x =
      (2 * ∑ p : Fin 2, ∑ j : Fin 2, coordDeriv j (φ p) x * coordDeriv j (a p) x +
        k₀ ^ 2 * δε x * (a 0 x * φ 0 x + a 1 x * φ 1 x) +
        2 * k₀ * δk₀ * ε x * (a 0 x * φ 0 x + a 1 x * φ 1 x)) +
      (∑ p : Fin 2, laplacian2D (a p) x * φ p x +
        δk₀ ^ 2 * ε x * (a 0 x * φ 0 x + a 1 x * φ 1 x) +
        (2 * k₀ * δk₀ + δk₀ ^ 2) * δε x * (a 0 x * φ 0 x + a 1 x * φ 1 x)) := by
  have hm0 : ContDiffAt ℝ 2 (fun y ↦ a 0 y * φ 0 y) x := (ha 0).mul (hφ 0)
  have hm1 : ContDiffAt ℝ 2 (fun y ↦ a 1 y * φ 1 y) x := (ha 1).mul (hφ 1)
  have hs0 : laplacian2D (φ 0) x = -(k₀ ^ 2 * ε x * φ 0 x) :=
    eq_neg_of_add_eq_zero_left (by simpa [helmholtzOp2D_apply] using hsol 0)
  have hs1 : laplacian2D (φ 1) x = -(k₀ ^ 2 * ε x * φ 1 x) :=
    eq_neg_of_add_eq_zero_left (by simpa [helmholtzOp2D_apply] using hsol 1)
  rw [helmholtzOp2D_apply, laplacian2D_add_complex hm0 hm1,
    laplacian2D_mul_complex (ha 0) (hφ 0), laplacian2D_mul_complex (ha 1) (hφ 1), hs0, hs1]
  simp only [Fin.sum_univ_two]
  ring

/-- Equivalence between the vanishing leading-order term of `helmholtzOp2D_twoMode_expansion` and
the slow-envelope ansatz equation `eq:anzatz_equation`. -/
theorem helmholtzOp2D_twoMode_leading_iff (k₀ δk₀ : ℂ) (ε δε : Vec2R → ℂ)
    (φ a : Fin 2 → Vec2R → ℂ) (x : Vec2R) :
    2 * ∑ p : Fin 2, ∑ j : Fin 2, coordDeriv j (φ p) x * coordDeriv j (a p) x +
        k₀ ^ 2 * δε x * (a 0 x * φ 0 x + a 1 x * φ 1 x) +
        2 * k₀ * δk₀ * ε x * (a 0 x * φ 0 x + a 1 x * φ 1 x) = 0 ↔
      2 * ∑ p : Fin 2, ∑ j : Fin 2, coordDeriv j (φ p) x * coordDeriv j (a p) x +
          k₀ ^ 2 * δε x * (a 0 x * φ 0 x + a 1 x * φ 1 x) =
        -2 * k₀ * δk₀ * ε x * (a 0 x * φ 0 x + a 1 x * φ 1 x) := by
  constructor <;> intro h <;> linear_combination h

/-- Effective Dirac velocity matrix $\alpha_j = -\frac{i}{k_0^2} \int_\Omega \phi_p^\star
\partial_j \phi_q\,d^2 x$ (`eq:alpha_matrix`). -/
noncomputable def periodicDiracAlpha (k₀ : ℂ) (φ : Fin 2 → Vec2R → ℂ) (Ω : Set Vec2R)
    (j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun p q ↦ (-Complex.I / k₀ ^ 2) * ∫ x in Ω, starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x

lemma periodicDiracAlpha_def (k₀ : ℂ) (φ : Fin 2 → Vec2R → ℂ) (Ω : Set Vec2R) (j : Fin 2) :
    periodicDiracAlpha k₀ φ Ω j =
      Matrix.of fun p q ↦
        (-Complex.I / k₀ ^ 2) * ∫ x in Ω, starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x := by rfl

@[simp, grind =]
lemma periodicDiracAlpha_apply (k₀ : ℂ) (φ : Fin 2 → Vec2R → ℂ) (Ω : Set Vec2R)
    (j p q : Fin 2) :
    periodicDiracAlpha k₀ φ Ω j p q =
      (-Complex.I / k₀ ^ 2) * ∫ x in Ω, starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x := by rfl

/-- Effective Dirac mass matrix $m = -\frac{1}{2} \int_\Omega \phi_p^\star \delta\varepsilon
\phi_q\,d^2 x$ (`eq:mass_matrix`). -/
noncomputable def periodicDiracMass (δε : Vec2R → ℂ) (φ : Fin 2 → Vec2R → ℂ)
    (Ω : Set Vec2R) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun p q ↦ -(2⁻¹ : ℂ) * ∫ x in Ω, starRingEnd ℂ (φ p x) * δε x * φ q x

lemma periodicDiracMass_def (δε : Vec2R → ℂ) (φ : Fin 2 → Vec2R → ℂ) (Ω : Set Vec2R) :
    periodicDiracMass δε φ Ω =
      Matrix.of fun p q ↦ -(2⁻¹ : ℂ) * ∫ x in Ω, starRingEnd ℂ (φ p x) * δε x * φ q x := by rfl

@[simp, grind =]
lemma periodicDiracMass_apply (δε : Vec2R → ℂ) (φ : Fin 2 → Vec2R → ℂ) (Ω : Set Vec2R)
    (p q : Fin 2) :
    periodicDiracMass δε φ Ω p q =
      -(2⁻¹ : ℂ) * ∫ x in Ω, starRingEnd ℂ (φ p x) * δε x * φ q x := by rfl

private lemma integrable_fin2_sum {Ω : Set Vec2R} {f : Fin 2 → Vec2R → ℂ}
    (hf : ∀ q : Fin 2, IntegrableOn (f q) Ω) :
    IntegrableOn (fun x ↦ ∑ q : Fin 2, f q x) Ω := by
  have heq : (fun x ↦ ∑ q : Fin 2, f q x) = fun x ↦ f 0 x + f 1 x := by
    ext x; exact Fin.sum_univ_two _
  rw [heq]; exact (hf 0).add (hf 1)

/-- Projection of `eq:anzatz_equation` onto the $\varepsilon$-orthonormal unit-cell modes yields
the effective 2D Dirac equation $-i \boldsymbol{\alpha} \cdot \nabla |\psi\rangle + m |\psi\rangle
= \frac{\delta k_0}{k_0} |\psi\rangle$ (`eq:periodic_dirac`). -/
theorem periodicDirac_projection_eq {k₀ δk₀ : ℂ} (hk₀ : k₀ ≠ 0)
    {ε δε : Vec2R → ℂ} {φ : Fin 2 → Vec2R → ℂ} {Ω : Set Vec2R} (hΩ : MeasurableSet Ω)
    {a : Fin 2 → ℂ} {da : Fin 2 → Fin 2 → ℂ}
    (horth : ∀ p q : Fin 2,
      ∫ x in Ω, starRingEnd ℂ (φ p x) * ε x * φ q x = if p = q then 1 else 0)
    (hint_eps : ∀ p q : Fin 2, IntegrableOn (fun x ↦ starRingEnd ℂ (φ p x) * ε x * φ q x) Ω)
    (hint_deps : ∀ p q : Fin 2, IntegrableOn (fun x ↦ starRingEnd ℂ (φ p x) * δε x * φ q x) Ω)
    (hint_dphi : ∀ p q j : Fin 2,
      IntegrableOn (fun x ↦ starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x) Ω)
    (hansatz : ∀ x ∈ Ω,
      2 * ∑ q : Fin 2, ∑ j : Fin 2, coordDeriv j (φ q) x * da q j +
        k₀ ^ 2 * δε x * (∑ q : Fin 2, a q * φ q x) =
      -2 * k₀ * δk₀ * ε x * (∑ q : Fin 2, a q * φ q x)) :
    (-Complex.I) • ∑ j : Fin 2, periodicDiracAlpha k₀ φ Ω j *ᵥ (fun q ↦ da q j) +
      periodicDiracMass δε φ Ω *ᵥ a = (δk₀ / k₀) • a := by
  ext p
  have hint_t1q : ∀ q : Fin 2, IntegrableOn (fun x ↦
      ∑ j : Fin 2, (2 * da q j) * (starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x)) Ω := fun q ↦
    integrable_fin2_sum fun j ↦ (hint_dphi p q j).const_mul _
  have hint_t1 : IntegrableOn (fun x ↦
      ∑ q : Fin 2, ∑ j : Fin 2, (2 * da q j) * (starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x))
      Ω := integrable_fin2_sum hint_t1q
  have hint_t2 : IntegrableOn (fun x ↦
      ∑ q : Fin 2, (k₀ ^ 2 * a q) * (starRingEnd ℂ (φ p x) * δε x * φ q x)) Ω :=
    integrable_fin2_sum fun q ↦ (hint_deps p q).const_mul _
  have hcongr : ∫ x in Ω,
      ((∑ q : Fin 2, ∑ j : Fin 2, (2 * da q j) * (starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x)) +
        (∑ q : Fin 2, (k₀ ^ 2 * a q) * (starRingEnd ℂ (φ p x) * δε x * φ q x))) =
      ∫ x in Ω,
        ∑ q : Fin 2, (-2 * k₀ * δk₀ * a q) * (starRingEnd ℂ (φ p x) * ε x * φ q x) := by
    refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
    have hpt := congrArg (starRingEnd ℂ (φ p x) * ·) (hansatz x hx)
    simp only [mul_add, Finset.mul_sum] at hpt ⊢
    calc (∑ q : Fin 2, ∑ j : Fin 2,
            2 * da q j * (starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x)) +
          ∑ q : Fin 2, k₀ ^ 2 * a q * (starRingEnd ℂ (φ p x) * δε x * φ q x)
        = (∑ q : Fin 2, ∑ j : Fin 2,
            starRingEnd ℂ (φ p x) * (2 * (coordDeriv j (φ q) x * da q j))) +
          ∑ q : Fin 2, starRingEnd ℂ (φ p x) * (k₀ ^ 2 * δε x * (a q * φ q x)) := by
          refine congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
            (Finset.sum_congr rfl fun q _ ↦ by ring)
      _ = ∑ q : Fin 2, starRingEnd ℂ (φ p x) * (-2 * k₀ * δk₀ * ε x * (a q * φ q x)) := hpt
      _ = ∑ q : Fin 2, -2 * k₀ * δk₀ * a q * (starRingEnd ℂ (φ p x) * ε x * φ q x) :=
          Finset.sum_congr rfl fun q _ ↦ by ring
  rw [integral_add hint_t1 hint_t2,
    integral_finsetSum Finset.univ fun q _ ↦ hint_t1q q,
    integral_finsetSum Finset.univ fun q _ ↦ (hint_deps p q).const_mul _,
    integral_finsetSum Finset.univ fun q _ ↦ (hint_eps p q).const_mul _] at hcongr
  have hl1 : ∑ q : Fin 2, ∫ x in Ω, ∑ j : Fin 2,
      (2 * da q j) * (starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x) =
      2 * ∑ j : Fin 2, ∑ q : Fin 2,
        (∫ x in Ω, starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x) * da q j := by
    simp only [Fin.sum_univ_two]
    rw [integral_add ((hint_dphi p 0 0).const_mul _) ((hint_dphi p 0 1).const_mul _),
      integral_add ((hint_dphi p 1 0).const_mul _) ((hint_dphi p 1 1).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hl2 : ∑ q : Fin 2, ∫ x in Ω, (k₀ ^ 2 * a q) * (starRingEnd ℂ (φ p x) * δε x * φ q x) =
      k₀ ^ 2 * ∑ q : Fin 2, (∫ x in Ω, starRingEnd ℂ (φ p x) * δε x * φ q x) * a q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [integral_const_mul]; ring
  have hr : ∑ q : Fin 2, ∫ x in Ω,
      (-2 * k₀ * δk₀ * a q) * (starRingEnd ℂ (φ p x) * ε x * φ q x) =
      -2 * k₀ * δk₀ * a p := by
    have hsum : ∑ q : Fin 2, (-2 * k₀ * δk₀ * a q) *
        ∫ x in Ω, starRingEnd ℂ (φ p x) * ε x * φ q x = -2 * k₀ * δk₀ * a p := by
      simp_rw [horth p, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← hsum]
    refine Finset.sum_congr rfl fun q _ ↦ integral_const_mul _ _
  rw [hl1, hl2, hr] at hcongr
  have hdiv := congrArg (· / (-2 * k₀ ^ 2)) hcongr
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Matrix.mulVec, dotProduct,
    periodicDiracAlpha_apply, periodicDiracMass_apply, smul_eq_mul]
  have hk2 : -2 * k₀ ^ 2 ≠ 0 := by
    intro hz
    have hsq : k₀ * k₀ = 0 := by linear_combination -hz / 2
    exact hk₀ (mul_self_eq_zero.mp hsq)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  calc (-Complex.I) * ∑ j : Fin 2, ∑ q : Fin 2,
          (-Complex.I / k₀ ^ 2 * ∫ x in Ω, starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x) *
            da q j +
        ∑ q : Fin 2, (-(2⁻¹ : ℂ) * ∫ x in Ω, starRingEnd ℂ (φ p x) * δε x * φ q x) * a q
      = (2 * ∑ j : Fin 2, ∑ q : Fin 2,
            (∫ x in Ω, starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x) * da q j +
          k₀ ^ 2 * ∑ q : Fin 2, (∫ x in Ω, starRingEnd ℂ (φ p x) * δε x * φ q x) * a q) /
          (-2 * k₀ ^ 2) := by
        simp only [Fin.sum_univ_two]
        field_simp [hk₀, hk2]
        ring_nf; simp only [hI2]; ring
    _ = (-2 * k₀ * δk₀ * a p) / (-2 * k₀ ^ 2) := hdiv
    _ = (δk₀ / k₀) * a p := by field_simp [hk₀]

/-- Pointwise slow-envelope variation remainder for `eq:anzatz_equation` (`line 1126`) relative to
reference unit-cell values $(a_0, \mathrm{da}_0)$: it measures the discrepancy introduced by
replacing spatially varying $a_q(x)$ and $\nabla a_q(x)$ with $(a_0)_q$ and $(\mathrm{da}_0)_{qj}$
across the unit cell $\Omega$. -/
noncomputable def periodicDiracSlowEnvelopeResidual (k₀ δk₀ : ℂ) (ε δε : Vec2R → ℂ)
    (φ a : Fin 2 → Vec2R → ℂ) (a₀ : Fin 2 → ℂ) (da₀ : Fin 2 → Fin 2 → ℂ) (x : Vec2R) : ℂ :=
  2 * ∑ q : Fin 2, ∑ j : Fin 2, coordDeriv j (φ q) x * (coordDeriv j (a q) x - da₀ q j) +
    (k₀ ^ 2 * δε x + 2 * k₀ * δk₀ * ε x) * (∑ q : Fin 2, (a q x - a₀ q) * φ q x)

/-- Unapplied expansion of `periodicDiracSlowEnvelopeResidual`. -/
lemma periodicDiracSlowEnvelopeResidual_def :
    periodicDiracSlowEnvelopeResidual = fun k₀ δk₀ ε δε φ a a₀ da₀ x ↦
      2 * ∑ q : Fin 2, ∑ j : Fin 2, coordDeriv j (φ q) x * (coordDeriv j (a q) x - da₀ q j) +
        (k₀ ^ 2 * δε x + 2 * k₀ * δk₀ * ε x) * (∑ q : Fin 2, (a q x - a₀ q) * φ q x) := by
  rfl

/-- Evaluation formula for `periodicDiracSlowEnvelopeResidual`. -/
@[simp]
lemma periodicDiracSlowEnvelopeResidual_apply (k₀ δk₀ : ℂ) (ε δε : Vec2R → ℂ)
    (φ a : Fin 2 → Vec2R → ℂ) (a₀ : Fin 2 → ℂ) (da₀ : Fin 2 → Fin 2 → ℂ) (x : Vec2R) :
    periodicDiracSlowEnvelopeResidual k₀ δk₀ ε δε φ a a₀ da₀ x =
      2 * ∑ q : Fin 2, ∑ j : Fin 2, coordDeriv j (φ q) x * (coordDeriv j (a q) x - da₀ q j) +
        (k₀ ^ 2 * δε x + 2 * k₀ * δk₀ * ε x) * (∑ q : Fin 2, (a q x - a₀ q) * φ q x) := by
  rfl

/-- Exact unit-cell projection residual identity (, lines 1128--1130):
for any spatially varying envelope `a : Fin 2 → Vec2R → ℂ` solving `eq:anzatz_equation` on $\Omega$,
the discrepancy in the effective 2D Dirac equation at reference values $(a_0, \mathrm{da}_0)$ equals
$(2 k_0^2)^{-1} \int_\Omega \phi_p^\star R(x)\,d^2 x$, where $R$ is
`periodicDiracSlowEnvelopeResidual`. -/
theorem periodicDirac_projection_residual_eq {k₀ δk₀ : ℂ} (hk₀ : k₀ ≠ 0)
    {ε δε : Vec2R → ℂ} {φ a : Fin 2 → Vec2R → ℂ} {Ω : Set Vec2R} (hΩ : MeasurableSet Ω)
    (a₀ : Fin 2 → ℂ) (da₀ : Fin 2 → Fin 2 → ℂ)
    (horth : ∀ p q : Fin 2,
      ∫ x in Ω, starRingEnd ℂ (φ p x) * ε x * φ q x = if p = q then 1 else 0)
    (hint_eps : ∀ p q : Fin 2, IntegrableOn (fun x ↦ starRingEnd ℂ (φ p x) * ε x * φ q x) Ω)
    (hint_deps : ∀ p q : Fin 2, IntegrableOn (fun x ↦ starRingEnd ℂ (φ p x) * δε x * φ q x) Ω)
    (hint_dphi : ∀ p q j : Fin 2,
      IntegrableOn (fun x ↦ starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x) Ω)
    (hansatz : ∀ x ∈ Ω,
      2 * ∑ q : Fin 2, ∑ j : Fin 2, coordDeriv j (φ q) x * coordDeriv j (a q) x +
        k₀ ^ 2 * δε x * (∑ q : Fin 2, a q x * φ q x) =
      -2 * k₀ * δk₀ * ε x * (∑ q : Fin 2, a q x * φ q x)) :
    ∀ p : Fin 2,
      ((-Complex.I) • ∑ j : Fin 2, periodicDiracAlpha k₀ φ Ω j *ᵥ (fun q ↦ da₀ q j) +
        periodicDiracMass δε φ Ω *ᵥ a₀ - (δk₀ / k₀) • a₀) p =
      (2 * k₀ ^ 2)⁻¹ * ∫ x in Ω,
        starRingEnd ℂ (φ p x) *
          periodicDiracSlowEnvelopeResidual k₀ δk₀ ε δε φ a a₀ da₀ x := by
  intro p
  have hint_t1q : ∀ q : Fin 2,
      IntegrableOn (fun x ↦ ∑ j : Fin 2,
        (2 * da₀ q j) * (starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x)) Ω := fun q ↦
    integrable_fin2_sum fun j ↦ (hint_dphi p q j).const_mul _
  have hint_t1 : IntegrableOn (fun x ↦ ∑ q : Fin 2, ∑ j : Fin 2,
      (2 * da₀ q j) * (starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x)) Ω :=
    integrable_fin2_sum hint_t1q
  have hint_t2 : IntegrableOn (fun x ↦ ∑ q : Fin 2,
      (k₀ ^ 2 * a₀ q) * (starRingEnd ℂ (φ p x) * δε x * φ q x)) Ω :=
    integrable_fin2_sum fun q ↦ (hint_deps p q).const_mul _
  have hint_t3 : IntegrableOn (fun x ↦ ∑ q : Fin 2,
      (2 * k₀ * δk₀ * a₀ q) * (starRingEnd ℂ (φ p x) * ε x * φ q x)) Ω :=
    integrable_fin2_sum fun q ↦ (hint_eps p q).const_mul _
  have hint_t12 : IntegrableOn (fun x ↦
      (∑ q : Fin 2, ∑ j : Fin 2,
        (2 * da₀ q j) * (starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x)) +
      (∑ q : Fin 2, (k₀ ^ 2 * a₀ q) * (starRingEnd ℂ (φ p x) * δε x * φ q x))) Ω :=
    hint_t1.add hint_t2
  have hcongr :
      ∫ x in Ω, (((∑ q : Fin 2, ∑ j : Fin 2,
          (2 * da₀ q j) * (starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x)) +
        (∑ q : Fin 2, (k₀ ^ 2 * a₀ q) * (starRingEnd ℂ (φ p x) * δε x * φ q x))) +
        (∑ q : Fin 2, (2 * k₀ * δk₀ * a₀ q) * (starRingEnd ℂ (φ p x) * ε x * φ q x))) =
      ∫ x in Ω, -(starRingEnd ℂ (φ p x) *
        periodicDiracSlowEnvelopeResidual k₀ δk₀ ε δε φ a a₀ da₀ x) := by
    refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
    have hpt := congrArg (fun z ↦ starRingEnd ℂ (φ p x) * z) (hansatz x hx)
    simp only [periodicDiracSlowEnvelopeResidual_apply, Fin.sum_univ_two] at hpt ⊢
    linear_combination hpt
  rw [integral_add hint_t12 hint_t3, integral_add hint_t1 hint_t2,
    integral_finsetSum Finset.univ fun q _ ↦ hint_t1q q,
    integral_finsetSum Finset.univ fun q _ ↦ (hint_deps p q).const_mul _,
    integral_finsetSum Finset.univ fun q _ ↦ (hint_eps p q).const_mul _,
    integral_neg] at hcongr
  have hl1 : ∑ q : Fin 2, ∫ x in Ω, ∑ j : Fin 2,
      (2 * da₀ q j) * (starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x) =
      2 * ∑ j : Fin 2, ∑ q : Fin 2,
        (∫ x in Ω, starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x) * da₀ q j := by
    simp only [Fin.sum_univ_two]
    rw [integral_add ((hint_dphi p 0 0).const_mul _) ((hint_dphi p 0 1).const_mul _),
      integral_add ((hint_dphi p 1 0).const_mul _) ((hint_dphi p 1 1).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hl2 : ∑ q : Fin 2, ∫ x in Ω, (k₀ ^ 2 * a₀ q) * (starRingEnd ℂ (φ p x) * δε x * φ q x) =
      k₀ ^ 2 * ∑ q : Fin 2, (∫ x in Ω, starRingEnd ℂ (φ p x) * δε x * φ q x) * a₀ q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [integral_const_mul]; ring
  have hl3 : ∑ q : Fin 2, ∫ x in Ω,
      (2 * k₀ * δk₀ * a₀ q) * (starRingEnd ℂ (φ p x) * ε x * φ q x) =
      2 * k₀ * δk₀ * a₀ p := by
    have hsum : ∑ q : Fin 2, (2 * k₀ * δk₀ * a₀ q) *
        ∫ x in Ω, starRingEnd ℂ (φ p x) * ε x * φ q x = 2 * k₀ * δk₀ * a₀ p := by
      simp_rw [horth p, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← hsum]
    refine Finset.sum_congr rfl fun q _ ↦ integral_const_mul _ _
  rw [hl1, hl2, hl3] at hcongr
  have hdiv := congrArg (· / (-2 * k₀ ^ 2)) hcongr
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Matrix.mulVec, dotProduct,
    periodicDiracAlpha_apply, periodicDiracMass_apply, smul_eq_mul]
  have hk2 : -2 * k₀ ^ 2 ≠ 0 := by
    intro hz
    have hsq : k₀ * k₀ = 0 := by linear_combination -hz / 2
    exact hk₀ (mul_self_eq_zero.mp hsq)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  calc (-Complex.I) * ∑ j : Fin 2, ∑ q : Fin 2,
          (-Complex.I / k₀ ^ 2 * ∫ x in Ω, starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x) *
            da₀ q j +
        ∑ q : Fin 2, (-(2⁻¹ : ℂ) * ∫ x in Ω, starRingEnd ℂ (φ p x) * δε x * φ q x) * a₀ q -
        δk₀ / k₀ * a₀ p
      = (2 * ∑ j : Fin 2, ∑ q : Fin 2,
            (∫ x in Ω, starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x) * da₀ q j +
          k₀ ^ 2 * ∑ q : Fin 2, (∫ x in Ω, starRingEnd ℂ (φ p x) * δε x * φ q x) * a₀ q +
          2 * k₀ * δk₀ * a₀ p) / (-2 * k₀ ^ 2) := by
        simp only [Fin.sum_univ_two]
        field_simp [hk₀, hk2]
        ring_nf; simp only [hI2]; ring
    _ = (-(∫ x in Ω, starRingEnd ℂ (φ p x) *
          periodicDiracSlowEnvelopeResidual k₀ δk₀ ε δε φ a a₀ da₀ x)) / (-2 * k₀ ^ 2) := hdiv
    _ = (2 * k₀ ^ 2)⁻¹ * ∫ x in Ω, starRingEnd ℂ (φ p x) *
          periodicDiracSlowEnvelopeResidual k₀ δk₀ ε δε φ a a₀ da₀ x := by
        field_simp [hk₀, hk2]

/-- Quantitative slow-envelope residual bound for `periodicDirac_projection_residual_eq`: if the
weighted slow-envelope remainder is uniformly bounded by $M \ge 0$ on a unit cell $\Omega$ of
finite measure, then each component of the effective 2D Dirac residual is bounded by
$(2 \|k_0\|^2)^{-1} M \cdot \mathrm{vol}(\Omega)$. -/
theorem periodicDirac_projection_residual_norm_le {k₀ δk₀ : ℂ} (hk₀ : k₀ ≠ 0)
    {ε δε : Vec2R → ℂ} {φ a : Fin 2 → Vec2R → ℂ} {Ω : Set Vec2R} (hΩ : MeasurableSet Ω)
    (hfin : volume Ω < ⊤)
    (a₀ : Fin 2 → ℂ) (da₀ : Fin 2 → Fin 2 → ℂ) {M : ℝ}
    (horth : ∀ p q : Fin 2,
      ∫ x in Ω, starRingEnd ℂ (φ p x) * ε x * φ q x = if p = q then 1 else 0)
    (hint_eps : ∀ p q : Fin 2, IntegrableOn (fun x ↦ starRingEnd ℂ (φ p x) * ε x * φ q x) Ω)
    (hint_deps : ∀ p q : Fin 2, IntegrableOn (fun x ↦ starRingEnd ℂ (φ p x) * δε x * φ q x) Ω)
    (hint_dphi : ∀ p q j : Fin 2,
      IntegrableOn (fun x ↦ starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x) Ω)
    (hansatz : ∀ x ∈ Ω,
      2 * ∑ q : Fin 2, ∑ j : Fin 2, coordDeriv j (φ q) x * coordDeriv j (a q) x +
        k₀ ^ 2 * δε x * (∑ q : Fin 2, a q x * φ q x) =
      -2 * k₀ * δk₀ * ε x * (∑ q : Fin 2, a q x * φ q x))
    (hbound : ∀ p : Fin 2, ∀ x ∈ Ω,
      ‖starRingEnd ℂ (φ p x) *
        periodicDiracSlowEnvelopeResidual k₀ δk₀ ε δε φ a a₀ da₀ x‖ ≤ M) :
    ∀ p : Fin 2,
      ‖((-Complex.I) • ∑ j : Fin 2, periodicDiracAlpha k₀ φ Ω j *ᵥ (fun q ↦ da₀ q j) +
        periodicDiracMass δε φ Ω *ᵥ a₀ - (δk₀ / k₀) • a₀) p‖ ≤
      (2 * ‖k₀‖ ^ 2)⁻¹ * (M * (volume Ω).toReal) := by
  intro p
  rw [periodicDirac_projection_residual_eq hk₀ hΩ a₀ da₀ horth hint_eps hint_deps hint_dphi
    hansatz p, norm_mul, norm_inv, norm_mul, norm_pow, Complex.norm_ofNat]
  have hint_le :
      ‖∫ x in Ω, starRingEnd ℂ (φ p x) *
        periodicDiracSlowEnvelopeResidual k₀ δk₀ ε δε φ a a₀ da₀ x‖ ≤
      M * (volume Ω).toReal := by
    have h1 := norm_setIntegral_le_of_norm_le_const_ae (μ := volume) (s := Ω)
      (f := fun x ↦ starRingEnd ℂ (φ p x) *
        periodicDiracSlowEnvelopeResidual k₀ δk₀ ε δε φ a a₀ da₀ x)
      (C := M) hfin ((ae_restrict_iff' hΩ).mpr (Filter.Eventually.of_forall (hbound p)))
    simpa [Measure.real, mul_comm] using h1
  exact mul_le_mul_of_nonneg_left hint_le (by positivity)

/-- Non-vacuity witness for spatially varying linear envelopes with nonzero gradient `da₀`:
for any reference values `a₀ : Fin 2 → ℂ` and `da₀ : Fin 2 → Fin 2 → ℂ`, the affine envelope
$a_q(x) = (a_0)_q + (\mathrm{da}_0)_{q,0} x_0 + (\mathrm{da}_0)_{q,1} x_1$ has exact constant
gradient `coordDeriv j (a q) x = da₀ q j` everywhere while varying spatially when `da₀ ≠ 0`. -/
theorem periodicDirac_linearEnvelope_nonvacuous (a₀ : Fin 2 → ℂ) (da₀ : Fin 2 → Fin 2 → ℂ) :
    let a : Fin 2 → Vec2R → ℂ := fun q x ↦ a₀ q + da₀ q 0 * (x 0 : ℂ) + da₀ q 1 * (x 1 : ℂ)
    (∀ q j : Fin 2, ∀ x : Vec2R, coordDeriv j (a q) x = da₀ q j) ∧
      (∀ q : Fin 2, a q 0 = a₀ q) ∧
      (∃ (a₀' : Fin 2 → ℂ) (da₀' : Fin 2 → Fin 2 → ℂ),
        da₀' 0 0 ≠ 0 ∧
        ∀ q j x, coordDeriv j (fun y : Vec2R ↦ a₀' q + da₀' q 0 * (y 0 : ℂ) +
          da₀' q 1 * (y 1 : ℂ)) x = da₀' q j) := by
  dsimp only
  have hlin : ∀ (b₀ : Fin 2 → ℂ) (db₀ : Fin 2 → Fin 2 → ℂ) (q j : Fin 2) (x : Vec2R),
      coordDeriv j (fun y : Vec2R ↦ b₀ q + db₀ q 0 * (y 0 : ℂ) + db₀ q 1 * (y 1 : ℂ)) x =
        db₀ q j := by
    intro b₀ db₀ q j x
    have hc0 : DifferentiableAt ℝ (fun _ : Vec2R ↦ b₀ q) x := differentiableAt_const _
    have hp0 : DifferentiableAt ℝ (fun y : Vec2R ↦ (y 0 : ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
    have hp1 : DifferentiableAt ℝ (fun y : Vec2R ↦ (y 1 : ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
    have hd0 : coordDeriv j (fun y : Vec2R ↦ (y 0 : ℂ)) x = if (0 : Fin 2) = j then 1 else 0 := by
      have h := coordDeriv_comp_proj j (0 : Fin 2) x
        (Complex.ofRealCLM.hasDerivAt (x := x 0))
      simpa using h
    have hd1 : coordDeriv j (fun y : Vec2R ↦ (y 1 : ℂ)) x = if (1 : Fin 2) = j then 1 else 0 := by
      have h := coordDeriv_comp_proj j (1 : Fin 2) x
        (Complex.ofRealCLM.hasDerivAt (x := x 1))
      simpa using h
    have hm0 : DifferentiableAt ℝ (fun y : Vec2R ↦ db₀ q 0 * (y 0 : ℂ)) x :=
      hp0.const_mul (db₀ q 0)
    have hm1 : DifferentiableAt ℝ (fun y : Vec2R ↦ db₀ q 1 * (y 1 : ℂ)) x :=
      hp1.const_mul (db₀ q 1)
    have hc0m0 : DifferentiableAt ℝ (fun y : Vec2R ↦ b₀ q + db₀ q 0 * (y 0 : ℂ)) x :=
      hc0.add hm0
    rw [coordDeriv_add j hc0m0 hm1, coordDeriv_add j hc0 hm0, coordDeriv_const,
      coordDeriv_mul_complex j (differentiableAt_const _) hp0,
      coordDeriv_mul_complex j (differentiableAt_const _) hp1,
      coordDeriv_const, coordDeriv_const, hd0, hd1]
    fin_cases j <;> simp
  refine ⟨hlin a₀ da₀, fun q ↦ by simp, fun _ ↦ 0, fun _ _ ↦ 1, one_ne_zero,
    hlin (fun _ ↦ 0) (fun _ _ ↦ 1)⟩

/-- Hermiticity of `periodicDiracMass` for real permittivity perturbations $\delta\varepsilon$. -/
theorem periodicDiracMass_isHermitian (δε : Vec2R → ℝ) (φ : Fin 2 → Vec2R → ℂ) (Ω : Set Vec2R) :
    (periodicDiracMass (fun x ↦ (δε x : ℂ)) φ Ω).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext p q
  simp only [Matrix.conjTranspose_apply, periodicDiracMass_apply, star_def, map_mul, map_neg,
    map_inv₀, map_ofNat]
  rw [← integral_conj]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change starRingEnd ℂ (starRingEnd ℂ (φ q x) * (δε x : ℂ) * φ p x) =
    starRingEnd ℂ (φ p x) * (δε x : ℂ) * φ q x
  simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- Hermiticity of `periodicDiracAlpha` for any real $k_0$ when the boundary divergence
integral $\int_\Omega \partial_j(\phi_p^\star \phi_q)\,d^2 x$ vanishes. -/
theorem periodicDiracAlpha_isHermitian (k₀ : ℝ) (φ : Fin 2 → Vec2R → ℂ)
    (Ω : Set Vec2R) (j : Fin 2)
    (hφ : ∀ p : Fin 2, ∀ x : Vec2R, DifferentiableAt ℝ (φ p) x)
    (hint : ∀ p q : Fin 2, IntegrableOn (fun x ↦ starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x) Ω)
    (hdiv : ∀ p q : Fin 2, ∫ x in Ω, coordDeriv j (fun y ↦ starRingEnd ℂ (φ p y) * φ q y) x = 0) :
    (periodicDiracAlpha (k₀ : ℂ) φ Ω j).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext p q
  have hstar_diff : ∀ r x, DifferentiableAt ℝ (fun y ↦ starRingEnd ℂ (φ r y)) x := fun r x ↦
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x (hφ r x)
  have hprod : ∫ x in Ω, (starRingEnd ℂ (coordDeriv j (φ p) x) * φ q x +
      starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x) = 0 := by
    have heq : (fun x ↦ starRingEnd ℂ (coordDeriv j (φ p) x) * φ q x +
        starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x) =
        fun x ↦ coordDeriv j (fun y ↦ starRingEnd ℂ (φ p y) * φ q y) x := by
      ext x
      rw [coordDeriv_mul_complex j (hstar_diff p x) (hφ q x), coordDeriv_star]
    rw [heq]; exact hdiv p q
  have hint_left : IntegrableOn (fun x ↦ starRingEnd ℂ (coordDeriv j (φ p) x) * φ q x) Ω := by
    have hcon := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (hint q p)
    refine hcon.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change starRingEnd ℂ (starRingEnd ℂ (φ q x) * coordDeriv j (φ p) x) =
      starRingEnd ℂ (coordDeriv j (φ p) x) * φ q x
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  rw [integral_add hint_left (hint p q)] at hprod
  have hswap : ∫ x in Ω, starRingEnd ℂ (coordDeriv j (φ p) x) * φ q x =
      -(∫ x in Ω, starRingEnd ℂ (φ p x) * coordDeriv j (φ q) x) :=
    eq_neg_of_add_eq_zero_left hprod
  have hconj_int : starRingEnd ℂ (∫ x in Ω, starRingEnd ℂ (φ q x) * coordDeriv j (φ p) x) =
      ∫ x in Ω, starRingEnd ℂ (coordDeriv j (φ p) x) * φ q x := by
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change starRingEnd ℂ (starRingEnd ℂ (φ q x) * coordDeriv j (φ p) x) =
      starRingEnd ℂ (coordDeriv j (φ p) x) * φ q x
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  simp only [Matrix.conjTranspose_apply, periodicDiracAlpha_apply, star_def, map_mul, map_div₀,
    map_neg, Complex.conj_I, map_pow, Complex.conj_ofReal, hconj_int, hswap]
  ring

end Papers.arxiv_2202_08643
