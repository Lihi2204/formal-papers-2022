module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. M. S. Lima, "Lecture notes on Legendre
   polynomials: their origin and main properties", arXiv:2210.10942 (v2),
   https://arxiv.org/abs/2210.10942. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10942.SphericalLaplacian
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Separation of Variables, Radial Cauchy ODE, and Legendre ODE

This module formalizes the separation of variables for axisymmetric harmonic functions in
spherical coordinates, the exponential substitution for the radial Cauchy equation (both the
repaired `S'' + S' - λ S = 0` form and the shifted literal text equation), boundedness at
infinity forcing the growing radial mode to vanish for positive separation constants, the
trigonometric substitution `x = cos θ` transforming the angular equation into Legendre's
differential equation, and the reduced first-order equations at the poles `x = ±1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2210_10942

open Filter InnerProductSpace Laplacian
open scoped Topology

/-!
## Separation of Variables in Spherical Coordinates
-/

/-- Radial Cauchy ordinary differential equation `r * (r * R)''(r) - lam * R(r) = 0`. -/
def radialCauchyODE (lam : ℝ) (R : ℝ → ℝ) (r : ℝ) : Prop :=
  r * iteratedDeriv 2 (fun s ↦ s * R s) r - lam * R r = 0

/-- Definitional expansion of `radialCauchyODE`. -/
theorem radialCauchyODE_def :
    radialCauchyODE = fun (lam : ℝ) (R : ℝ → ℝ) (r : ℝ) ↦
      r * iteratedDeriv 2 (fun s ↦ s * R s) r - lam * R r = 0 := by
  rfl

/-- Unfolded characterization of `radialCauchyODE`. -/
@[simp]
theorem radialCauchyODE_iff (lam : ℝ) (R : ℝ → ℝ) (r : ℝ) :
    radialCauchyODE lam R r ↔
      r * iteratedDeriv 2 (fun s ↦ s * R s) r - lam * R r = 0 :=
  Iff.rfl

/-- Angular Legendre ordinary differential equation
`d/dθ (sin θ * W'(θ)) + lam * sin θ * W(θ) = 0`. -/
def angularLegendreODE (lam : ℝ) (W : ℝ → ℝ) (θ : ℝ) : Prop :=
  deriv (fun t ↦ Real.sin t * deriv W t) θ + lam * Real.sin θ * W θ = 0

/-- Definitional expansion of `angularLegendreODE`. -/
theorem angularLegendreODE_def :
    angularLegendreODE = fun (lam : ℝ) (W : ℝ → ℝ) (θ : ℝ) ↦
      deriv (fun t ↦ Real.sin t * deriv W t) θ + lam * Real.sin θ * W θ = 0 := by
  rfl

/-- Unfolded characterization of `angularLegendreODE`. -/
@[simp]
theorem angularLegendreODE_iff (lam : ℝ) (W : ℝ → ℝ) (θ : ℝ) :
    angularLegendreODE lam W θ ↔
      deriv (fun t ↦ Real.sin t * deriv W t) θ + lam * Real.sin θ * W θ = 0 :=
  Iff.rfl

private noncomputable def sphericalJacobianLin (r θ φ : ℝ) :
    (ℝ × ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun c :=
    WithLp.toLp 2
      ![c.1 * (Real.sin θ * Real.cos φ) + r * c.2.1 * (Real.cos θ * Real.cos φ) -
          r * Real.sin θ * Real.sin φ * c.2.2,
        c.1 * (Real.sin θ * Real.sin φ) + r * c.2.1 * (Real.cos θ * Real.sin φ) +
          r * Real.sin θ * Real.cos φ * c.2.2,
        c.1 * Real.cos θ - r * c.2.1 * Real.sin θ]
  map_add' c d := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a c := by ext i; fin_cases i <;> simp <;> ring

private noncomputable def sphericalJacobianEquiv (r θ φ : ℝ) (hr : r ≠ 0)
    (hθ : Real.sin θ ≠ 0) :
    (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearMap := sphericalJacobianLin r θ φ
  invFun v :=
    (v 0 * (Real.sin θ * Real.cos φ) + v 1 * (Real.sin θ * Real.sin φ) + v 2 * Real.cos θ,
     (v 0 * (Real.cos θ * Real.cos φ) + v 1 * (Real.cos θ * Real.sin φ) -
       v 2 * Real.sin θ) / r,
     (-v 0 * Real.sin φ + v 1 * Real.cos φ) / (r * Real.sin θ))
  left_inv c := by
    rcases c with ⟨dr, dθ, dφ⟩
    have h1 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have h2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith [Real.cos_sq_add_sin_sq φ]
    ext <;> simp only [sphericalJacobianLin, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · ring_nf; rw [h2]; ring_nf; rw [h1]; ring
    · field_simp [hr]; ring_nf; rw [h2]; ring_nf; rw [h1]; ring
    · field_simp [hr, hθ]; ring_nf; rw [h2]; ring
  right_inv v := by
    have h1 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have h2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith [Real.cos_sq_add_sin_sq φ]
    ext i
    fin_cases i
    · change (sphericalJacobianLin r θ φ _).ofLp 0 = v 0
      simp only [sphericalJacobianLin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
        Matrix.cons_val_zero]
      field_simp [hr, hθ]; ring_nf; rw [h1, h2]; ring
    · change (sphericalJacobianLin r θ φ _).ofLp 1 = v 1
      simp only [sphericalJacobianLin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [hr, hθ]; ring_nf; rw [h1, h2]; ring
    · change (sphericalJacobianLin r θ φ _).ofLp 2 = v 2
      simp only [sphericalJacobianLin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
        Matrix.cons_val]
      field_simp [hr]; ring_nf; rw [h1]; ring
  continuous_toFun := by
    change Continuous (sphericalJacobianLin r θ φ)
    rw [show (sphericalJacobianLin r θ φ : (ℝ × ℝ × ℝ) → EuclideanSpace ℝ (Fin 3)) = fun c ↦
        (c.1 * (Real.sin θ * Real.cos φ) + r * c.2.1 * (Real.cos θ * Real.cos φ) -
          r * Real.sin θ * Real.sin φ * c.2.2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (c.1 * (Real.sin θ * Real.sin φ) + r * c.2.1 * (Real.cos θ * Real.sin φ) +
          r * Real.sin θ * Real.cos φ * c.2.2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (c.1 * Real.cos θ - r * c.2.1 * Real.sin θ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) by
      ext c i; fin_cases i <;> simp [sphericalJacobianLin]]
    refine (((((continuous_fst.mul continuous_const).add
      ((continuous_const.mul (continuous_fst.comp continuous_snd)).mul continuous_const)).sub
      (continuous_const.mul (continuous_snd.comp continuous_snd))).smul continuous_const).add
      ((((continuous_fst.mul continuous_const).add
        ((continuous_const.mul (continuous_fst.comp continuous_snd)).mul continuous_const)).add
        (continuous_const.mul (continuous_snd.comp continuous_snd))).smul continuous_const)).add
      (((continuous_fst.mul continuous_const).sub
        ((continuous_const.mul (continuous_fst.comp continuous_snd)).mul continuous_const)).smul
        continuous_const)
  continuous_invFun := by
    have hv : ∀ i : Fin 3, Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) :=
      fun i ↦ (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact (((hv 0).mul continuous_const).add ((hv 1).mul continuous_const)).add
        ((hv 2).mul continuous_const)
    · exact ((((hv 0).mul continuous_const).add ((hv 1).mul continuous_const)).sub
        ((hv 2).mul continuous_const)).div_const r
    · exact ((((hv 0).neg.mul continuous_const).add ((hv 1).mul continuous_const))).div_const
        (r * Real.sin θ)

private lemma sphericalToCartesian_prod_eq :
    (fun c : ℝ × ℝ × ℝ ↦ sphericalToCartesian c.1 c.2.1 c.2.2) = fun c ↦
      (c.1 * Real.sin c.2.1 * Real.cos c.2.2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (c.1 * Real.sin c.2.1 * Real.sin c.2.2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (c.1 * Real.cos c.2.1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext c i
  fin_cases i <;> simp [sphericalToCartesian_zero, sphericalToCartesian_one,
    sphericalToCartesian_two]

private lemma contDiff_sphericalToCartesian_prod :
    ContDiff ℝ 2 (fun c : ℝ × ℝ × ℝ ↦ sphericalToCartesian c.1 c.2.1 c.2.2) := by
  rw [sphericalToCartesian_prod_eq]
  have hf1 : ContDiff ℝ 2 (fun c : ℝ × ℝ × ℝ ↦ c.1) := contDiff_fst
  have hf2 : ContDiff ℝ 2 (fun c : ℝ × ℝ × ℝ ↦ c.2.1) := contDiff_fst.comp contDiff_snd
  have hf3 : ContDiff ℝ 2 (fun c : ℝ × ℝ × ℝ ↦ c.2.2) := contDiff_snd.comp contDiff_snd
  exact (((hf1.mul (Real.contDiff_sin.comp hf2)).mul (Real.contDiff_cos.comp hf3)).smul
      contDiff_const).add
    (((hf1.mul (Real.contDiff_sin.comp hf2)).mul (Real.contDiff_sin.comp hf3)).smul
      contDiff_const) |>.add
    ((hf1.mul (Real.contDiff_cos.comp hf2)).smul contDiff_const)

private lemma hasFDerivAt_sphericalToCartesian_prod {r θ φ : ℝ} (hr : r ≠ 0)
    (hθ : Real.sin θ ≠ 0) :
    HasFDerivAt (fun c : ℝ × ℝ × ℝ ↦ sphericalToCartesian c.1 c.2.1 c.2.2)
      ((sphericalJacobianEquiv r θ φ hr hθ : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (r, θ, φ) := by
  rw [sphericalToCartesian_prod_eq]
  have hd1 : HasFDerivAt (fun c : ℝ × ℝ × ℝ ↦ c.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
      (r, θ, φ) := hasFDerivAt_fst
  have hd2 : HasFDerivAt (fun c : ℝ × ℝ × ℝ ↦ c.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (r, θ, φ) := hasFDerivAt_fst.comp (r, θ, φ) hasFDerivAt_snd
  have hd3 : HasFDerivAt (fun c : ℝ × ℝ × ℝ ↦ c.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (r, θ, φ) := hasFDerivAt_snd.comp (r, θ, φ) hasFDerivAt_snd
  have hsin : HasFDerivAt (Real.sin ∘ fun c : ℝ × ℝ × ℝ ↦ c.2.1)
      (Real.cos θ • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (r, θ, φ) :=
    HasDerivAt.comp_hasFDerivAt (r, θ, φ) (Real.hasDerivAt_sin θ) hd2
  have hcosθ : HasFDerivAt (Real.cos ∘ fun c : ℝ × ℝ × ℝ ↦ c.2.1)
      ((-Real.sin θ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (r, θ, φ) :=
    HasDerivAt.comp_hasFDerivAt (r, θ, φ) (Real.hasDerivAt_cos θ) hd2
  have hsinφ : HasFDerivAt (Real.sin ∘ fun c : ℝ × ℝ × ℝ ↦ c.2.2)
      (Real.cos φ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (r, θ, φ) :=
    HasDerivAt.comp_hasFDerivAt (r, θ, φ) (Real.hasDerivAt_sin φ) hd3
  have hcosφ : HasFDerivAt (Real.cos ∘ fun c : ℝ × ℝ × ℝ ↦ c.2.2)
      ((-Real.sin φ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (r, θ, φ) :=
    HasDerivAt.comp_hasFDerivAt (r, θ, φ) (Real.hasDerivAt_cos φ) hd3
  have hx := (hd1.mul hsin).mul hcosφ
  have hy := (hd1.mul hsin).mul hsinφ
  have hz := hd1.mul hcosθ
  have htot := ((hx.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    (hy.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
    (hz.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  dsimp only [Pi.mul_def, Function.comp_def] at htot
  refine htot.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dr, dθ, dφ⟩ ↦ PiLp.ext fun i ↦ ?_
  fin_cases i <;>
    simp [sphericalJacobianEquiv, sphericalJacobianLin, smul_eq_mul] <;> ring

private lemma contDiffAt_of_sphericalToCartesian_eq {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {R W : ℝ → ℝ} {r θ φ : ℝ} (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0)
    (hR : ContDiffAt ℝ 2 R r) (hW : ContDiffAt ℝ 2 W θ)
    (hg : ∀ᶠ c in 𝓝 (r, θ, φ), f (sphericalToCartesian c.1 c.2.1 c.2.2) = R c.1 * W c.2.1) :
    ContDiffAt ℝ 2 f (sphericalToCartesian r θ φ) := by
  let Φ : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun c ↦ sphericalToCartesian c.1 c.2.1 c.2.2
  have hΦ_cd : ContDiffAt ℝ 2 Φ (r, θ, φ) := contDiff_sphericalToCartesian_prod.contDiffAt
  have hΦ_fd := hasFDerivAt_sphericalToCartesian_prod hr hθ (φ := φ)
  have hne : (2 : WithTop ℕ∞) ≠ 0 := by simp
  let Ψ := hΦ_cd.localInverse hΦ_fd hne
  have hΨ_cd : ContDiffAt ℝ 2 Ψ (Φ (r, θ, φ)) := hΦ_cd.to_localInverse hΦ_fd hne
  have hΨ_strict := hΦ_cd.hasStrictFDerivAt hΦ_fd hne
  have hΨ_rinv : ∀ᶠ q in 𝓝 (Φ (r, θ, φ)), Φ (Ψ q) = q := hΨ_strict.eventually_right_inverse
  have hΨ_tend : Tendsto Ψ (𝓝 (Φ (r, θ, φ))) (𝓝 (r, θ, φ)) := hΨ_strict.localInverse_tendsto
  have hΨ_img : Ψ (Φ (r, θ, φ)) = (r, θ, φ) := hΦ_cd.localInverse_apply_image hΦ_fd hne
  have hf_eq : f =ᶠ[𝓝 (Φ (r, θ, φ))] fun q ↦ R (Ψ q).1 * W (Ψ q).2.1 := by
    filter_upwards [hΨ_rinv, hΨ_tend.eventually hg] with q hq1 hq2
    calc f q = f (Φ (Ψ q)) := by rw [hq1]
      _ = R (Ψ q).1 * W (Ψ q).2.1 := hq2
  have hR_comp : ContDiffAt ℝ 2 (fun q ↦ R (Ψ q).1) (Φ (r, θ, φ)) :=
    (show ContDiffAt ℝ 2 R (Ψ (Φ (r, θ, φ))).1 by simpa [hΨ_img] using hR).comp
      (Φ (r, θ, φ)) (ContDiffAt.comp (Φ (r, θ, φ)) contDiffAt_fst hΨ_cd)
  have hW_comp : ContDiffAt ℝ 2 (fun q ↦ W (Ψ q).2.1) (Φ (r, θ, φ)) :=
    (show ContDiffAt ℝ 2 W (Ψ (Φ (r, θ, φ))).2.1 by simpa [hΨ_img] using hW).comp
      (Φ (r, θ, φ)) (ContDiffAt.comp (Φ (r, θ, φ)) contDiffAt_fst
        (ContDiffAt.comp (Φ (r, θ, φ)) contDiffAt_snd hΨ_cd))
  exact (hR_comp.mul hW_comp).congr_of_eventuallyEq hf_eq

/-- Laplacian in spherical coordinates for a separated product profile `R(r) * W(θ)`:
`Δ f = (1 / r) * (r * R)''(r) * W(θ) + (1 / (r² * sin θ)) * R(r) * (sin θ * W'(θ))'`. -/
theorem laplacian_mul_sep {f : EuclideanSpace ℝ (Fin 3) → ℝ} {R W : ℝ → ℝ}
    {r θ φ : ℝ} (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0)
    (hR : ContDiffAt ℝ 2 R r) (hW : ContDiffAt ℝ 2 W θ)
    (hg : ∀ᶠ c in 𝓝 (r, θ, φ), f (sphericalToCartesian c.1 c.2.1 c.2.2) = R c.1 * W c.2.1) :
    Δ f (sphericalToCartesian r θ φ) =
      (1 / r) * iteratedDeriv 2 (fun s ↦ s * R s) r * W θ +
      (1 / (r ^ 2 * Real.sin θ)) * R r * deriv (fun t ↦ Real.sin t * deriv W t) θ := by
  have hf : ContDiffAt ℝ 2 f (sphericalToCartesian r θ φ) :=
    contDiffAt_of_sphericalToCartesian_eq hr hθ hR hW hg
  rw [laplacian_sphericalToCartesian_of_axisymmetric (g := fun s t ↦ R s * W t) hr hθ hf hg]
  have hrad : iteratedDeriv 2 (fun r' ↦ r' * (R r' * W θ)) r =
      iteratedDeriv 2 (fun s ↦ s * R s) r * W θ := by
    have heq : (fun r' ↦ r' * (R r' * W θ)) = fun r' ↦ W θ * (r' * R r') := by
      ext r'; ring
    rw [heq, iteratedDeriv_const_mul_field, mul_comm (W θ)]
  have hW_nhds : ∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ W t :=
    (hW.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by simp)
  have hW_diff1 : DifferentiableAt ℝ (deriv W) θ :=
    (hW.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hang_eq : (fun θ' ↦ Real.sin θ' * deriv (fun t ↦ R r * W t) θ') =ᶠ[𝓝 θ]
      fun θ' ↦ R r * (Real.sin θ' * deriv W θ') := by
    filter_upwards [hW_nhds] with θ' hθ'
    rw [deriv_const_mul (R r) hθ']
    ring
  have hsin_dW : DifferentiableAt ℝ (fun t ↦ Real.sin t * deriv W t) θ :=
    Real.differentiableAt_sin.mul hW_diff1
  have hang : deriv (fun θ' ↦ Real.sin θ' * deriv (fun t ↦ R r * W t) θ') θ =
      R r * deriv (fun t ↦ Real.sin t * deriv W t) θ := by
    rw [hang_eq.deriv_eq, deriv_const_mul (R r) hsin_dW]
  rw [hrad, hang]
  ring

/-- Separation-of-variables quotient identity for a harmonic separated product `R(r) * W(θ)`:
`r * (r * R)''(r) / R(r) = -(sin θ * W'(θ))' / (sin θ * W(θ))`. -/
theorem separation_quotient_eq {f : EuclideanSpace ℝ (Fin 3) → ℝ} {R W : ℝ → ℝ}
    {r θ φ : ℝ} (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0) (hR_ne : R r ≠ 0) (hW_ne : W θ ≠ 0)
    (hR : ContDiffAt ℝ 2 R r) (hW : ContDiffAt ℝ 2 W θ)
    (hg : ∀ᶠ c in 𝓝 (r, θ, φ), f (sphericalToCartesian c.1 c.2.1 c.2.2) = R c.1 * W c.2.1)
    (hlap : Δ f (sphericalToCartesian r θ φ) = 0) :
    r * iteratedDeriv 2 (fun s ↦ s * R s) r / R r =
      -(deriv (fun t ↦ Real.sin t * deriv W t) θ / (Real.sin θ * W θ)) := by
  have hsep := laplacian_mul_sep hr hθ hR hW hg
  rw [hlap] at hsep
  field_simp [hr, hθ, hR_ne, hW_ne] at hsep ⊢
  linarith

/-- Pointwise separation of variables: if `Δ (R(r) * W(θ)) = 0` at `(r, θ, φ)` with
nonvanishing `r`, `sin θ`, `R(r)`, `W(θ)`, and the radial quotient equals `lam`, then `R`
satisfies `radialCauchyODE lam` at `r` and `W` satisfies `angularLegendreODE lam` at `θ`. -/
theorem radialCauchyODE_and_angularLegendreODE_of_laplacian_eq_zero
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} {R W : ℝ → ℝ} {lam r θ φ : ℝ}
    (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0) (hR_ne : R r ≠ 0) (hW_ne : W θ ≠ 0)
    (hR : ContDiffAt ℝ 2 R r) (hW : ContDiffAt ℝ 2 W θ)
    (hg : ∀ᶠ c in 𝓝 (r, θ, φ), f (sphericalToCartesian c.1 c.2.1 c.2.2) = R c.1 * W c.2.1)
    (hlap : Δ f (sphericalToCartesian r θ φ) = 0)
    (hlam : r * iteratedDeriv 2 (fun s ↦ s * R s) r / R r = lam) :
    radialCauchyODE lam R r ∧ angularLegendreODE lam W θ := by
  have hquot := separation_quotient_eq hr hθ hR_ne hW_ne hR hW hg hlap
  rw [hlam] at hquot
  refine ⟨?_, ?_⟩
  · rw [radialCauchyODE_iff]
    field_simp [hR_ne] at hlam
    linarith
  · rw [angularLegendreODE_iff]
    have hsw : Real.sin θ * W θ ≠ 0 := mul_ne_zero hθ hW_ne
    field_simp [hsw] at hquot
    linarith

/-- Domain separation of variables: on nonempty radial and polar sets `S_r`, `S_θ` where `r`,
`sin θ`, `R(r)`, and `W(θ)` are nonzero and `Δ f = 0`, there exists a single separation
constant `lam : ℝ` such that `radialCauchyODE lam R r` holds on `S_r` and
`angularLegendreODE lam W θ` holds on `S_θ`. -/
theorem separation_of_variables {f : EuclideanSpace ℝ (Fin 3) → ℝ} {R W : ℝ → ℝ}
    {S_r S_θ : Set ℝ} (hr_ne : S_r.Nonempty) (hθ_ne : S_θ.Nonempty) (φ : ℝ)
    (hR_dom : ∀ r ∈ S_r, r ≠ 0 ∧ R r ≠ 0 ∧ ContDiffAt ℝ 2 R r)
    (hW_dom : ∀ θ ∈ S_θ, Real.sin θ ≠ 0 ∧ W θ ≠ 0 ∧ ContDiffAt ℝ 2 W θ)
    (hg : ∀ r ∈ S_r, ∀ θ ∈ S_θ,
      ∀ᶠ c in 𝓝 (r, θ, φ), f (sphericalToCartesian c.1 c.2.1 c.2.2) = R c.1 * W c.2.1)
    (hlap : ∀ r ∈ S_r, ∀ θ ∈ S_θ, Δ f (sphericalToCartesian r θ φ) = 0) :
    ∃ lam : ℝ,
      (∀ r ∈ S_r, radialCauchyODE lam R r) ∧
      (∀ θ ∈ S_θ, angularLegendreODE lam W θ) := by
  rcases hr_ne with ⟨r₀, hr₀⟩
  rcases hθ_ne with ⟨θ₀, hθ₀⟩
  rcases hR_dom r₀ hr₀ with ⟨hr₀_ne, hR₀_ne, hR₀⟩
  rcases hW_dom θ₀ hθ₀ with ⟨hθ₀_ne, hW₀_ne, hW₀⟩
  let lam : ℝ := r₀ * iteratedDeriv 2 (fun s ↦ s * R s) r₀ / R r₀
  refine ⟨lam, fun r hr ↦ ?_, fun θ hθ ↦ ?_⟩
  · rcases hR_dom r hr with ⟨hr_ne', hR_ne', hR⟩
    have hq_r : r * iteratedDeriv 2 (fun s ↦ s * R s) r / R r =
        -(deriv (fun t ↦ Real.sin t * deriv W t) θ₀ / (Real.sin θ₀ * W θ₀)) :=
      separation_quotient_eq hr_ne' hθ₀_ne hR_ne' hW₀_ne hR hW₀ (hg r hr θ₀ hθ₀)
        (hlap r hr θ₀ hθ₀)
    have hq_0 : lam =
        -(deriv (fun t ↦ Real.sin t * deriv W t) θ₀ / (Real.sin θ₀ * W θ₀)) :=
      separation_quotient_eq hr₀_ne hθ₀_ne hR₀_ne hW₀_ne hR₀ hW₀ (hg r₀ hr₀ θ₀ hθ₀)
        (hlap r₀ hr₀ θ₀ hθ₀)
    have hlam_r : r * iteratedDeriv 2 (fun s ↦ s * R s) r / R r = lam := hq_r.trans hq_0.symm
    rw [radialCauchyODE_iff]
    field_simp [hR_ne'] at hlam_r
    linarith
  · rcases hW_dom θ hθ with ⟨hθ_ne', hW_ne', hW⟩
    exact (radialCauchyODE_and_angularLegendreODE_of_laplacian_eq_zero hr₀_ne hθ_ne' hR₀_ne
      hW_ne' hR₀ hW (hg r₀ hr₀ θ hθ) (hlap r₀ hr₀ θ hθ) rfl).2

/-- Converse of separation of variables: if `R` solves `radialCauchyODE lam` at `r` and `W`
solves `angularLegendreODE lam` at `θ`, then any `f` locally equal to `R * W` satisfies
`Δ f (sphericalToCartesian r θ φ) = 0`. -/
theorem laplacian_eq_zero_of_radialCauchyODE_angularLegendreODE
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} {R W : ℝ → ℝ} {lam r θ φ : ℝ}
    (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0)
    (hR : ContDiffAt ℝ 2 R r) (hW : ContDiffAt ℝ 2 W θ)
    (hg : ∀ᶠ c in 𝓝 (r, θ, φ), f (sphericalToCartesian c.1 c.2.1 c.2.2) = R c.1 * W c.2.1)
    (hrad : radialCauchyODE lam R r) (hang : angularLegendreODE lam W θ) :
    Δ f (sphericalToCartesian r θ φ) = 0 := by
  rw [laplacian_mul_sep hr hθ hR hW hg]
  rw [radialCauchyODE_iff] at hrad
  rw [angularLegendreODE_iff] at hang
  have h1 : iteratedDeriv 2 (fun s ↦ s * R s) r = lam * R r / r := by
    field_simp [hr]
    linarith
  have h2 : deriv (fun t ↦ Real.sin t * deriv W t) θ = -(lam * Real.sin θ * W θ) := by
    linarith
  rw [h1, h2]
  field_simp [hr, hθ]
  ring

/-!
## Radial Cauchy ODE, Exponential Substitution, and Boundedness
-/

/-- Exact transformation of the radial differential expression under `r = exp ρ` and
`S(ρ) = R(exp ρ)`: `exp ρ * (s * R(s))''(exp ρ) - lam * R(exp ρ) = S''(ρ) + S'(ρ) - lam * S(ρ)`. -/
theorem radialCauchyODE_exp_eq {R : ℝ → ℝ} (lam ρ : ℝ)
    (hR : ContDiffAt ℝ 2 R (Real.exp ρ)) :
    Real.exp ρ * iteratedDeriv 2 (fun s ↦ s * R s) (Real.exp ρ) - lam * R (Real.exp ρ) =
      iteratedDeriv 2 (fun t ↦ R (Real.exp t)) ρ + deriv (fun t ↦ R (Real.exp t)) ρ -
        lam * R (Real.exp ρ) := by
  set r : ℝ := Real.exp ρ
  have hR_nhds : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ R s :=
    (hR.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by simp)
  have hR1 : DifferentiableAt ℝ R r := hR_nhds.self_of_nhds
  have hR2 : DifferentiableAt ℝ (deriv R) r :=
    (hR.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd_mul : deriv (fun u ↦ u * R u) =ᶠ[𝓝 r] fun s ↦ R s + s * deriv R s := by
    filter_upwards [hR_nhds] with s hs
    rw [((hasDerivAt_id' s).fun_mul hs.hasDerivAt).deriv]
    ring
  have hrad2 : iteratedDeriv 2 (fun s ↦ s * R s) r =
      2 * deriv R r + r * deriv (deriv R) r := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd_mul.deriv_eq]
    have hsum := (hR1.hasDerivAt.fun_add ((hasDerivAt_id' r).fun_mul hR2.hasDerivAt)).deriv
    rw [hsum]
    ring
  have hS1 : deriv (fun t ↦ R (Real.exp t)) ρ = r * deriv R r := by
    have h := (hR1.hasDerivAt.comp ρ (Real.hasDerivAt_exp ρ)).deriv
    dsimp only [Function.comp_def] at h
    rw [h]
    ring
  have hS2 : iteratedDeriv 2 (fun t ↦ R (Real.exp t)) ρ =
      r * deriv R r + r ^ 2 * deriv (deriv R) r := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact TauCeti.deriv_deriv_comp_exp hR2
  rw [hrad2, hS1, hS2]
  ring

/-- Repaired exponential substitution equivalence for the radial Cauchy ODE: under `r = exp ρ`
and `S(ρ) = R(exp ρ)`, `radialCauchyODE lam R (exp ρ)` is equivalent to
`S''(ρ) + S'(ρ) - lam * S(ρ) = 0`. -/
theorem radialCauchyODE_exp_iff {R : ℝ → ℝ} (lam ρ : ℝ)
    (hR : ContDiffAt ℝ 2 R (Real.exp ρ)) :
    radialCauchyODE lam R (Real.exp ρ) ↔
      iteratedDeriv 2 (fun t ↦ R (Real.exp t)) ρ + deriv (fun t ↦ R (Real.exp t)) ρ -
        lam * R (Real.exp ρ) = 0 := by
  rw [radialCauchyODE_iff, radialCauchyODE_exp_eq lam ρ hR]

private lemma deriv_exp_comb (A B α β ρ : ℝ) :
    deriv (fun t ↦ A * Real.exp (α * t) + B * Real.exp (β * t)) ρ =
      A * α * Real.exp (α * ρ) + B * β * Real.exp (β * ρ) := by
  have h1 : HasDerivAt (fun t ↦ A * Real.exp (α * t)) (A * (α * Real.exp (α * ρ))) ρ := by
    have he := ((hasDerivAt_id' ρ).const_mul α).exp
    simpa [mul_comm α] using he.const_mul A
  have h2 : HasDerivAt (fun t ↦ B * Real.exp (β * t)) (B * (β * Real.exp (β * ρ))) ρ := by
    have he := ((hasDerivAt_id' ρ).const_mul β).exp
    simpa [mul_comm β] using he.const_mul B
  rw [(h1.fun_add h2).deriv]
  ring

private lemma iteratedDeriv_two_exp_comb (A B α β ρ : ℝ) :
    iteratedDeriv 2 (fun t ↦ A * Real.exp (α * t) + B * Real.exp (β * t)) ρ =
      A * α ^ 2 * Real.exp (α * ρ) + B * β ^ 2 * Real.exp (β * ρ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hf : deriv (fun t ↦ A * Real.exp (α * t) + B * Real.exp (β * t)) =
      fun t ↦ (A * α) * Real.exp (α * t) + (B * β) * Real.exp (β * t) := by
    funext t
    exact deriv_exp_comb A B α β t
  rw [hf, deriv_exp_comb]
  ring

private lemma exp_comb_ode_eq_zero {a lam A B α β : ℝ}
    (hα : α ^ 2 + a * α - lam = 0) (hβ : β ^ 2 + a * β - lam = 0) (ρ : ℝ) :
    let S : ℝ → ℝ := fun t ↦ A * Real.exp (α * t) + B * Real.exp (β * t)
    iteratedDeriv 2 S ρ + a * deriv S ρ - lam * S ρ = 0 := by
  intro S
  rw [show iteratedDeriv 2 S ρ = A * α ^ 2 * Real.exp (α * ρ) + B * β ^ 2 * Real.exp (β * ρ) from
      iteratedDeriv_two_exp_comb A B α β ρ,
    show deriv S ρ = A * α * Real.exp (α * ρ) + B * β * Real.exp (β * ρ) from
      deriv_exp_comb A B α β ρ]
  dsimp only [S]
  calc (A * α ^ 2 * Real.exp (α * ρ) + B * β ^ 2 * Real.exp (β * ρ)) +
        a * (A * α * Real.exp (α * ρ) + B * β * Real.exp (β * ρ)) -
        lam * (A * Real.exp (α * ρ) + B * Real.exp (β * ρ))
      = A * Real.exp (α * ρ) * (α ^ 2 + a * α - lam) +
          B * Real.exp (β * ρ) * (β ^ 2 + a * β - lam) := by ring
    _ = 0 := by rw [hα, hβ]; ring

/-- Exponential solution of the literal shifted equation `S'' + 2 * S' - lam * S = 0`:
for `0 ≤ 1 + lam` and `k = √(1 + lam)`, `S(ρ) = A * exp ((-1 + k) * ρ) + B * exp ((-1 - k) * ρ)`
solves the shifted constant-coefficient equation everywhere. -/
theorem radial_exp_literal_solution {lam : ℝ} (hlam : 0 ≤ 1 + lam) (A B ρ : ℝ) :
    let k : ℝ := Real.sqrt (1 + lam)
    let S : ℝ → ℝ := fun t ↦ A * Real.exp ((-1 + k) * t) + B * Real.exp ((-1 - k) * t)
    iteratedDeriv 2 S ρ + 2 * deriv S ρ - lam * S ρ = 0 := by
  intro k S
  have hk : k ^ 2 = 1 + lam := Real.sq_sqrt hlam
  have h1 : (-1 + k) ^ 2 + 2 * (-1 + k) - lam = 0 := by linear_combination hk
  have h2 : (-1 - k) ^ 2 + 2 * (-1 - k) - lam = 0 := by linear_combination hk
  exact exp_comb_ode_eq_zero h1 h2 ρ

/-- Exponential solution of the repaired radial equation `S'' + S' - lam * S = 0`:
for `0 ≤ 1 + 4 * lam` and `κ = √(1 + 4 * lam)`,
`S(ρ) = A * exp (((-1 + κ) / 2) * ρ) + B * exp (((-1 - κ) / 2) * ρ)` solves the equation
everywhere. -/
theorem radial_exp_true_solution {lam : ℝ} (hlam : 0 ≤ 1 + 4 * lam) (A B ρ : ℝ) :
    let κ : ℝ := Real.sqrt (1 + 4 * lam)
    let S : ℝ → ℝ :=
      fun t ↦ A * Real.exp (((-1 + κ) / 2) * t) + B * Real.exp (((-1 - κ) / 2) * t)
    iteratedDeriv 2 S ρ + deriv S ρ - lam * S ρ = 0 := by
  intro κ S
  have hκ : κ ^ 2 = 1 + 4 * lam := Real.sq_sqrt hlam
  have h1 : ((-1 + κ) / 2) ^ 2 + 1 * ((-1 + κ) / 2) - lam = 0 := by
    linear_combination (1 / 4 : ℝ) * hκ
  have h2 : ((-1 - κ) / 2) ^ 2 + 1 * ((-1 - κ) / 2) - lam = 0 := by
    linear_combination (1 / 4 : ℝ) * hκ
  simpa using exp_comb_ode_eq_zero h1 h2 ρ

/-- General power-law solution of the radial Cauchy ODE: for `0 ≤ 1 + 4 * lam`,
`κ = √(1 + 4 * lam)`, and `0 < r`, `R(r) = A * r ^ ((-1 + κ) / 2) + B * r ^ ((-1 - κ) / 2)`
satisfies `radialCauchyODE lam R r`. -/
theorem radialCauchyODE_rpow_solution {lam : ℝ} (hlam : 0 ≤ 1 + 4 * lam) (A B : ℝ)
    {r : ℝ} (hr : 0 < r) :
    let κ : ℝ := Real.sqrt (1 + 4 * lam)
    let R : ℝ → ℝ := fun s ↦ A * s ^ ((-1 + κ) / 2) + B * s ^ ((-1 - κ) / 2)
    radialCauchyODE lam R r := by
  intro κ R
  have hR_cd : ContDiffAt ℝ 2 R r :=
    (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hr.ne')).add
      (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hr.ne'))
  have hexp : Real.exp (Real.log r) = r := Real.exp_log hr
  rw [← hexp]
  rw [radialCauchyODE_exp_iff lam (Real.log r) (by simpa [hexp] using hR_cd)]
  have hR_exp : (fun t ↦ R (Real.exp t)) =
      fun t ↦ A * Real.exp (((-1 + κ) / 2) * t) + B * Real.exp (((-1 - κ) / 2) * t) := by
    funext t
    simp only [R, Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp]
    ring_nf
  have hval : R (Real.exp (Real.log r)) = (fun t ↦ R (Real.exp t)) (Real.log r) := rfl
  rw [hval, hR_exp]
  exact radial_exp_true_solution hlam A B (Real.log r)

/-- Eigenvalue instantiation of the radial Cauchy ODE solution at `lam = n * (n + 1)`:
`R(r) = A * r ^ n + B * r ^ (-(n + 1))` solves `radialCauchyODE (n * (n + 1)) R r` for all
`r > 0`. -/
theorem radialCauchyODE_nat_eigenvalue_solution (n : ℕ) (A B : ℝ) {r : ℝ} (hr : 0 < r) :
    let R : ℝ → ℝ := fun s ↦ A * s ^ n + B * s ^ (-(n + 1 : ℝ))
    radialCauchyODE ((n : ℝ) * (n + 1)) R r := by
  intro R
  have hlam : 0 ≤ 1 + 4 * ((n : ℝ) * (n + 1)) := by positivity
  have hκ : Real.sqrt (1 + 4 * ((n : ℝ) * (n + 1))) = 2 * (n : ℝ) + 1 := by
    rw [show 1 + 4 * ((n : ℝ) * (n + 1)) = (2 * (n : ℝ) + 1) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hexp1 : (-1 + Real.sqrt (1 + 4 * ((n : ℝ) * (n + 1)))) / 2 = (n : ℝ) := by
    rw [hκ]; ring
  have hexp2 : (-1 - Real.sqrt (1 + 4 * ((n : ℝ) * (n + 1)))) / 2 = -(n + 1 : ℝ) := by
    rw [hκ]; ring
  have hsol := radialCauchyODE_rpow_solution hlam A B hr
  dsimp only at hsol
  rw [hexp1, hexp2] at hsol
  have hReq : (fun s : ℝ ↦ A * s ^ (n : ℝ) + B * s ^ (-(n + 1 : ℝ))) = R := by
    funext s
    simp only [R, Real.rpow_natCast]
  rwa [hReq] at hsol

/-- Boundedness as `r → ∞` forces the growing radial mode to vanish: for `0 < lam`, if
`R(r) = A * r ^ ((-1 + κ) / 2) + B * r ^ ((-1 - κ) / 2)` (`κ = √(1 + 4 * lam)`) is bounded on
`(a, ∞)`, then `A = 0` and `R(r) = B / r ^ ((1 + κ) / 2)` for all `r > max a 0`. -/
theorem radial_true_bounded_atTop_eq_zero {lam : ℝ} (hlam : 0 < lam) (a A B : ℝ) :
    let κ : ℝ := Real.sqrt (1 + 4 * lam)
    let R : ℝ → ℝ := fun r ↦ A * r ^ ((-1 + κ) / 2) + B * r ^ ((-1 - κ) / 2)
    (∃ C : ℝ, ∀ r : ℝ, a < r → |R r| ≤ C) →
    A = 0 ∧ ∀ r : ℝ, max a 0 < r → R r = B / r ^ ((1 + κ) / 2) := by
  intro κ R ⟨C, hC⟩
  have h1_lt : 1 < κ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hα_pos : 0 < (-1 + κ) / 2 := by linarith
  have hβ_neg : (-1 - κ) / 2 ≤ 0 := by linarith
  have hA : A = 0 := by
    by_contra hAne
    have hApos : 0 < |A| := abs_pos.mpr hAne
    have htend : Tendsto (fun r : ℝ ↦ r ^ ((-1 + κ) / 2)) atTop atTop :=
      tendsto_rpow_atTop hα_pos
    rcases (tendsto_atTop_atTop.mp htend) ((C + |B|) / |A| + 1) with ⟨r₀, hr₀⟩
    set r : ℝ := max r₀ (max a 1 + 1)
    have hr_r₀ : r₀ ≤ r := le_max_left _ _
    have hr_gt_a1 : max a 1 < r := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hr_gt_a : a < r := lt_of_le_of_lt (le_max_left _ _) hr_gt_a1
    have hr_gt_1 : 1 < r := lt_of_le_of_lt (le_max_right _ _) hr_gt_a1
    have hr_pos : 0 < r := zero_lt_one.trans hr_gt_1
    have hpow_α : (C + |B|) / |A| + 1 ≤ r ^ ((-1 + κ) / 2) := hr₀ r hr_r₀
    have hpow_β_nonneg : 0 ≤ r ^ ((-1 - κ) / 2) := Real.rpow_nonneg hr_pos.le _
    have hpow_β_le : r ^ ((-1 - κ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hr_gt_1.le hβ_neg
    have hR_le : |R r| ≤ C := hC r hr_gt_a
    have htri : |A * r ^ ((-1 + κ) / 2)| ≤ |R r| + |B * r ^ ((-1 - κ) / 2)| := by
      simpa [R, sub_eq_add_neg, add_sub_cancel_right] using
        abs_sub_le (R r) 0 (B * r ^ ((-1 - κ) / 2))
    have h1 : |A| * r ^ ((-1 + κ) / 2) ≤ C + |B| := by
      have hB_le : |B * r ^ ((-1 - κ) / 2)| ≤ |B| := by
        rw [abs_mul, abs_of_nonneg hpow_β_nonneg]
        exact mul_le_of_le_one_right (abs_nonneg B) hpow_β_le
      have hA_eq : |A * r ^ ((-1 + κ) / 2)| = |A| * r ^ ((-1 + κ) / 2) := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hr_pos.le _)]
      linarith
    have h2 : r ^ ((-1 + κ) / 2) ≤ (C + |B|) / |A| := (le_div_iff₀' hApos).mpr h1
    linarith
  refine ⟨hA, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_right a 0) hr
  simp only [R, hA, zero_mul, zero_add]
  rw [show (-1 - κ) / 2 = -((1 + κ) / 2) by ring, Real.rpow_neg hr_pos.le,
    (div_eq_mul_inv B _).symm]

/-- Sharpness witness at `lam = 0`: taking `A = 1` and `B = 0` gives the constant bounded
function `R(r) = 1` solving `radialCauchyODE 0 R r` for all `r > 0`. -/
theorem radial_zero_eigenvalue_bounded_witness (a : ℝ) :
    let κ : ℝ := Real.sqrt (1 + 4 * (0 : ℝ))
    let R : ℝ → ℝ := fun r ↦ 1 * r ^ ((-1 + κ) / 2) + 0 * r ^ ((-1 - κ) / 2)
    (∀ r : ℝ, R r = 1) ∧
    (∀ r : ℝ, a < r → |R r| ≤ 1) ∧
    (∀ r : ℝ, 0 < r → radialCauchyODE 0 R r) := by
  intro κ R
  have hκ : κ = 1 := by simp [κ]
  have hReq : ∀ r : ℝ, R r = 1 := by
    intro r
    simp [R, hκ]
  refine ⟨hReq, fun r _ ↦ by rw [hReq r]; norm_num, fun r hr ↦ ?_⟩
  exact radialCauchyODE_rpow_solution (by norm_num : (0 : ℝ) ≤ 1 + 4 * 0) 1 0 hr

/-!
## Trigonometric Substitution `x = cos θ` and Legendre's Differential Equation
-/

/-- Legendre's ordinary differential equation `(1 - x²) * y''(x) - 2 x * y'(x) + lam * y(x) = 0`. -/
def legendreODE (lam : ℝ) (y : ℝ → ℝ) (x : ℝ) : Prop :=
  (1 - x ^ 2) * iteratedDeriv 2 y x - 2 * x * deriv y x + lam * y x = 0

/-- Definitional expansion of `legendreODE`. -/
theorem legendreODE_def :
    legendreODE = fun (lam : ℝ) (y : ℝ → ℝ) (x : ℝ) ↦
      (1 - x ^ 2) * iteratedDeriv 2 y x - 2 * x * deriv y x + lam * y x = 0 := by
  rfl

/-- Unfolded characterization of `legendreODE`. -/
@[simp]
theorem legendreODE_iff (lam : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    legendreODE lam y x ↔
      (1 - x ^ 2) * iteratedDeriv 2 y x - 2 * x * deriv y x + lam * y x = 0 :=
  Iff.rfl

/-- Self-adjoint expansion `((1 - x²) * y'(x))' = (1 - x²) * y''(x) - 2 x * y'(x)`. -/
theorem deriv_one_sub_sq_mul_deriv {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y x) :
    deriv (fun u ↦ (1 - u ^ 2) * deriv y u) x =
      (1 - x ^ 2) * iteratedDeriv 2 y x - 2 * x * deriv y x := by
  have hy' : DifferentiableAt ℝ (deriv y) x :=
    (hy.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (0 - 2 * x ^ (2 - 1)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
  have hmul := (h1.fun_mul hy'.hasDerivAt).deriv
  rw [hmul, iteratedDeriv_succ, iteratedDeriv_one]
  norm_num
  ring

/-- Equivalence between the self-adjoint form `((1 - x²) * y')' + lam * y = 0` and
`legendreODE lam y x` for `C²` functions. -/
theorem legendreODE_selfAdjoint_iff {lam : ℝ} {y : ℝ → ℝ} {x : ℝ}
    (hy : ContDiffAt ℝ 2 y x) :
    deriv (fun u ↦ (1 - u ^ 2) * deriv y u) x + lam * y x = 0 ↔ legendreODE lam y x := by
  rw [deriv_one_sub_sq_mul_deriv hy, legendreODE_iff]

/-- Chain rule for `x = cos θ`: `d/dθ (y (cos θ)) = -sin θ * y'(cos θ)`. -/
theorem deriv_comp_cos {y : ℝ → ℝ} {θ : ℝ} (hy : DifferentiableAt ℝ y (Real.cos θ)) :
    deriv (fun t ↦ y (Real.cos t)) θ = -Real.sin θ * deriv y (Real.cos θ) := by
  have h := (hy.hasDerivAt.comp θ (Real.hasDerivAt_cos θ)).deriv
  dsimp only [Function.comp_def] at h
  rw [h]
  ring

/-- Chain rule on `[0, π]` in terms of `x = cos θ`:
`d/dθ (y (cos θ)) = -√(1 - cos² θ) * y'(cos θ)`. -/
theorem deriv_comp_cos_Icc {y : ℝ → ℝ} {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hy : DifferentiableAt ℝ y (Real.cos θ)) :
    deriv (fun t ↦ y (Real.cos t)) θ =
      -Real.sqrt (1 - Real.cos θ ^ 2) * deriv y (Real.cos θ) := by
  have hsin : Real.sin θ = Real.sqrt (1 - Real.cos θ ^ 2) := by
    rw [← Real.sin_sq θ, Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hθ)]
  rw [deriv_comp_cos hy, hsin]

/-- Exact transformation of the angular Legendre operator under `W(θ) = y(cos θ)`:
`(sin θ * W'(θ))' + lam * sin θ * W(θ) = sin θ * ((1 - cos² θ) y''(cos θ) - 2 cos θ y'(cos θ)
+ lam y(cos θ))`. -/
theorem angularLegendre_lhs_comp_cos (lam : ℝ) {y : ℝ → ℝ} {θ : ℝ}
    (hy : ContDiffAt ℝ 2 y (Real.cos θ)) :
    let W : ℝ → ℝ := fun t ↦ y (Real.cos t)
    deriv (fun t ↦ Real.sin t * deriv W t) θ + lam * Real.sin θ * W θ =
      Real.sin θ *
        ((1 - Real.cos θ ^ 2) * iteratedDeriv 2 y (Real.cos θ) -
          2 * Real.cos θ * deriv y (Real.cos θ) + lam * y (Real.cos θ)) := by
  intro W
  have hy_nhds : ∀ᶠ x in 𝓝 (Real.cos θ), DifferentiableAt ℝ y x :=
    (hy.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt (by simp)
  have hcos_nhds : ∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ y (Real.cos t) :=
    Real.continuous_cos.continuousAt.eventually hy_nhds
  have hy' : DifferentiableAt ℝ (deriv y) (Real.cos θ) :=
    (hy.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hW_eq : (fun t ↦ Real.sin t * deriv W t) =ᶠ[𝓝 θ]
      fun t ↦ -(Real.sin t ^ 2 * deriv y (Real.cos t)) := by
    filter_upwards [hcos_nhds] with t ht
    rw [show W = fun s ↦ y (Real.cos s) from rfl, deriv_comp_cos ht]
    ring
  have hsin2 : HasDerivAt (fun t ↦ Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    have h := (Real.hasDerivAt_sin θ).fun_pow 2
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  have hd_cos : HasDerivAt (fun t ↦ deriv y (Real.cos t))
      (iteratedDeriv 2 y (Real.cos θ) * (-Real.sin θ)) θ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hy'.hasDerivAt.comp θ (Real.hasDerivAt_cos θ)
  have hd_prod : deriv (fun t ↦ Real.sin t * deriv W t) θ =
      -(2 * Real.sin θ * Real.cos θ * deriv y (Real.cos θ) +
        Real.sin θ ^ 2 * (iteratedDeriv 2 y (Real.cos θ) * (-Real.sin θ))) := by
    rw [hW_eq.deriv_eq, (hsin2.fun_mul hd_cos).fun_neg.deriv]
  rw [hd_prod]
  have htrig : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  calc -(2 * Real.sin θ * Real.cos θ * deriv y (Real.cos θ) +
          Real.sin θ ^ 2 * (iteratedDeriv 2 y (Real.cos θ) * (-Real.sin θ))) +
        lam * Real.sin θ * W θ
      = Real.sin θ * (Real.sin θ ^ 2 * iteratedDeriv 2 y (Real.cos θ) -
          2 * Real.cos θ * deriv y (Real.cos θ) + lam * y (Real.cos θ)) := by
        dsimp only [W]; ring
    _ = Real.sin θ * ((1 - Real.cos θ ^ 2) * iteratedDeriv 2 y (Real.cos θ) -
          2 * Real.cos θ * deriv y (Real.cos θ) + lam * y (Real.cos θ)) := by
        rw [htrig]

/-- Equivalence of the angular Legendre ODE for `W(θ) = y(cos θ)` and Legendre's ODE at `cos θ`
for all `θ ∈ (0, π)` and `y` of class `C²` at `cos θ`. -/
theorem angularLegendreODE_comp_cos_iff (lam : ℝ) {y : ℝ → ℝ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hy : ContDiffAt ℝ 2 y (Real.cos θ)) :
    angularLegendreODE lam (fun t ↦ y (Real.cos t)) θ ↔ legendreODE lam y (Real.cos θ) := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  rw [angularLegendreODE_iff, angularLegendre_lhs_comp_cos lam hy, mul_eq_zero,
    or_iff_right hsin, legendreODE_iff]

/-- Reduction of Legendre's ODE at the north pole `x = 1` to `-2 y'(1) + lam y(1) = 0`. -/
theorem legendreODE_at_one_iff (lam : ℝ) (y : ℝ → ℝ) :
    legendreODE lam y 1 ↔ -2 * deriv y 1 + lam * y 1 = 0 := by
  rw [legendreODE_iff]
  ring_nf

/-- Reduction of Legendre's ODE at the south pole `x = -1` to `2 y'(-1) + lam y(-1) = 0`. -/
theorem legendreODE_at_neg_one_iff (lam : ℝ) (y : ℝ → ℝ) :
    legendreODE lam y (-1) ↔ 2 * deriv y (-1) + lam * y (-1) = 0 := by
  rw [legendreODE_iff]
  ring_nf

/-- Exponential solution `y(x) = exp ((lam / 2) * x)` of the reduced first-order equation at the
north pole `-2 y' + lam y = 0` everywhere, and hence of `legendreODE lam y 1`. -/
theorem exp_pole_pos_sol (lam : ℝ) :
    let y : ℝ → ℝ := fun x ↦ Real.exp ((lam / 2) * x)
    (∀ x : ℝ, -2 * deriv y x + lam * y x = 0) ∧ legendreODE lam y 1 := by
  intro y
  have hode : ∀ x : ℝ, -2 * deriv y x + lam * y x = 0 := by
    intro x
    have hd : HasDerivAt y ((lam / 2) * Real.exp ((lam / 2) * x)) x := by
      simpa [y, mul_comm] using ((hasDerivAt_id' x).const_mul (lam / 2)).exp
    rw [hd.deriv]
    dsimp only [y]
    ring
  exact ⟨hode, (legendreODE_at_one_iff lam y).mpr (hode 1)⟩

/-- Exponential solution `y(x) = exp (-(lam / 2) * x)` of the reduced first-order equation at the
south pole `2 y' + lam y = 0` everywhere, and hence of `legendreODE lam y (-1)`. -/
theorem exp_pole_neg_sol (lam : ℝ) :
    let y : ℝ → ℝ := fun x ↦ Real.exp (-(lam / 2) * x)
    (∀ x : ℝ, 2 * deriv y x + lam * y x = 0) ∧ legendreODE lam y (-1) := by
  intro y
  have hode : ∀ x : ℝ, 2 * deriv y x + lam * y x = 0 := by
    intro x
    have hd : HasDerivAt y ((-(lam / 2)) * Real.exp (-(lam / 2) * x)) x := by
      simpa [y, mul_comm] using ((hasDerivAt_id' x).const_mul (-(lam / 2))).exp
    rw [hd.deriv]
    dsimp only [y]
    ring
  exact ⟨hode, (legendreODE_at_neg_one_iff lam y).mpr (hode (-1))⟩

end Papers.arxiv_2210_10942
