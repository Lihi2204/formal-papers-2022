module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucy E. Barnes and Andrew N. W. Hone,
"Similarity reductions of peakon equations: the $b$-family", arXiv:2201.00265 (v1),
https://arxiv.org/abs/2201.00265 (DOI: 10.1134/S0040577922080104). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Variational.NullLagrangian
public import Papers.arxiv_2201_00265.ReciprocalTransform

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2201_00265.Variational

/-!
# Section 2 (Part I): Travelling Waves, Leftons, and Reduced Lagrangians

This module formalizes Sections 2.1–2.4 (lines 417–508) of Lucy E. Barnes and Andrew N. W. Hone,
*"Similarity reductions of peakon equations: the $b$-family"* (`arXiv:2201.00265v1`), covering the
travelling-wave ansatz, conservation integral, second-order ODE and first-order quadratures
(including $b = 1$), non-existence of decaying waves for $b > 0$, stationary leftons, and the
reduced variational Lagrangians and Legendre Hamiltonian.

## Main declarations

* `Papers.arxiv_2201_00265.travellingWaveField`,
  `Papers.arxiv_2201_00265.travellingWaveMomentum_eq`,
  `Papers.arxiv_2201_00265.travellingWave_conservation_deriv`,
  `Papers.arxiv_2201_00265.IsTravellingWaveConservationIntegral`,
  `Papers.arxiv_2201_00265.travellingWave_d_eq_zero_dichotomy`,
  `Papers.arxiv_2201_00265.travellingWave_U_eq_sub_div`: travelling wave ansatz
  $u(x, t) = U(x - c t)$, conservation law reduction to $(U - c) P + d = 0$,
  the $d = 0$ dichotomy ($U = c$ or $P = 0$), and $U = c - d / P$.
* `Papers.arxiv_2201_00265.travellingWaveVelocityODE`,
  `Papers.arxiv_2201_00265.travellingWaveSecondOrderODE`,
  `Papers.arxiv_2201_00265.travellingWaveVelocityODE_eq_zero_iff_secondOrderODE`,
  `Papers.arxiv_2201_00265.travellingWavePolyF`,
  `Papers.arxiv_2201_00265.travellingWave_first_integral_of_secondOrderODE`,
  `Papers.arxiv_2201_00265.travellingWaveSecondOrderODE_of_first_integral`,
  `Papers.arxiv_2201_00265.travellingWavePolyFBOne`,
  `Papers.arxiv_2201_00265.travellingWave_first_integral_b_one`,
  `no_decaying_travellingWave_of_b_pos`: second-order ODE for $P(z)$ derived from $U_{zz} - U +
  P^b = 0$, first-order quadratures
  for $b \ne 1$ and $b = 1$, and non-existence of decaying smooth solutions
  for $b > 0, d \ne 0$.
* `Papers.arxiv_2201_00265.leftonGamma`, `Papers.arxiv_2201_00265.leftonVelocity`,
  `Papers.arxiv_2201_00265.leftonMomentum`, `Papers.arxiv_2201_00265.leftonProfileP`,
  `Papers.arxiv_2201_00265.leftonVelocity_travellingWaveVelocityODE_eq_zero`,
  `Papers.arxiv_2201_00265.leftonVelocity_isBFamilySol`,
  `Papers.arxiv_2201_00265.tendsto_leftonVelocity_atTop`,
  `Papers.arxiv_2201_00265.tendsto_leftonVelocity_atBot`,
  `tendsto_leftonProfileP_atTop`: stationary lefton solution for $b < -1$ and $c = 0$, PDE lift,
  and decay limits.
* `Papers.arxiv_2201_00265.reducedFullLagrangian`,
  `Papers.arxiv_2201_00265.reducedFullLagrangian_sub_reducedPotentialLagrangian`,
  `Papers.arxiv_2201_00265.reducedPotentialLagrangian`,
  `Papers.arxiv_2201_00265.reducedProfileLagrangian`,
  `Papers.arxiv_2201_00265.reducedProfileJetLagrangian`,
  `Papers.arxiv_2201_00265.eulerLagrange1D_reducedProfileJetLagrangian`,
  `Papers.arxiv_2201_00265.eulerLagrange1D_reducedProfileJetLagrangian_ne_secondOrderODE`,
  `Papers.arxiv_2201_00265.reducedProfileHamiltonian`,
  `Papers.arxiv_2201_00265.hasDerivAt_reducedProfileHamiltonian_of_eulerLagrange`,
  `Papers.arxiv_2201_00265.reducedProfileHamiltonian_eq_neg_c_iff`: reduced Lagrangians
  $L$, $\bar{L}$, and $\hat{L}$, `TauCeti.eulerLagrange1D`
  inequivalence with, and Legendre Hamiltonian conservation with $c = -h$ and
  $e = 2 C / d$.

## Source correspondence

* `main.tex` (`arXiv:2201.00265v1`, Section 2, lines 417–508):
  -  (eq. 2.1): `travellingWaveField`, `travellingWaveMomentum_eq`,
    `travellingWave_conservation_deriv`, `IsTravellingWaveConservationIntegral`,
    `travellingWave_d_eq_zero_dichotomy`, `travellingWave_U_eq_sub_div`.
  -  (eq. 2.2),  (eq. 2.3),  (eq. 2.4), and
    lines 452–457: `travellingWaveVelocityODE`, `travellingWaveSecondOrderODE`,
    `travellingWaveVelocityODE_eq_zero_iff_secondOrderODE`, `travellingWavePolyF`,
    `hasDerivAt_travellingWaveIntegratingFactor`, `travellingWave_first_integral_of_secondOrderODE`,
    `travellingWaveSecondOrderODE_of_first_integral`, `travellingWavePolyFBOne`,
    `hasDerivAt_travellingWaveIntegratingFactor_b_one`, `travellingWave_first_integral_b_one`,
    `no_decaying_travellingWave_of_b_pos`.
  -  (eq. 2.5): `leftonGamma`, `leftonVelocity`, `leftonMomentum`,
    `leftonProfileP`, `momentumDensity_leftonVelocity_eq`, `leftonVelocity_mul_leftonProfileP`,
    `deriv_leftonProfileP_sq_eq_travellingWavePolyF`,
    `leftonVelocity_travellingWaveVelocityODE_eq_zero`, `leftonVelocity_isBFamilySol`,
    `tendsto_leftonVelocity_atTop`, `tendsto_leftonVelocity_atBot`,
    `tendsto_leftonProfileP_atTop`.
  -  (eq. 2.6) and  (eq. 2.7): `reducedFullLagrangian`,
    `reducedFullLagrangian_sub_reducedPotentialLagrangian`, `reducedPotentialLagrangian`,
    `reducedProfileLagrangian`, `reducedProfileLagrangian_diff_total_deriv`,
    `reducedProfileJetLagrangian`, `eulerLagrange1D_reducedProfileJetLagrangian`,
    `eulerLagrange1D_reducedProfileJetLagrangian_ne_secondOrderODE`, `reducedProfileMomentum`,
    `reducedProfileHamiltonian`, `hasDerivAt_reducedProfileHamiltonian_of_eulerLagrange`,
    `reducedProfileHamiltonian_eq_neg_c_iff`.

## Formalization Notes

None in Sections 2.1–2.4. (See `TravellingWaveHodograph.lean` for Theorem 2.1.)
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2201_00265

private lemma hasDerivAt_deriv_comp {f g : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 (g x), DifferentiableAt ℝ f y)
    (hdf : DifferentiableAt ℝ (deriv f) (g x))
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hdg : DifferentiableAt ℝ (deriv g) x) :
    HasDerivAt (deriv (fun y ↦ f (g y)))
      (deriv (deriv f) (g x) * (deriv g x) ^ 2 + deriv f (g x) * deriv (deriv g) x) x := by
  have h1 : deriv (fun y ↦ f (g y)) =ᶠ[𝓝 x] fun y ↦ deriv f (g y) * deriv g y := by
    have hmem : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f (g y) :=
      hg.self_of_nhds.continuousAt.eventually hf
    filter_upwards [hmem, hg] with y hfy hgy
    exact (hfy.hasDerivAt.comp y hgy.hasDerivAt).deriv
  have h2 : HasDerivAt (fun y ↦ deriv f (g y) * deriv g y)
      ((deriv (deriv f) (g x) * deriv g x) * deriv g x +
        deriv f (g x) * deriv (deriv g) x) x :=
    (hdf.hasDerivAt.comp x hg.self_of_nhds.hasDerivAt).fun_mul hdg.hasDerivAt
  refine (h2.congr_of_eventuallyEq h1).congr_deriv ?_
  ring

/-! ### 2.1 Travelling wave ansatz and conservation first integral -/

/-- The travelling wave spacetime profile $u(x, t) = U(x - c t)$ moving at velocity $c$. -/
def travellingWaveField (c : ℝ) (U : ℝ → ℝ) (x t : ℝ) : ℝ :=
  U (x - c * t)

/-- Definitional formula for `travellingWaveField`. -/
theorem travellingWaveField_def (c : ℝ) (U : ℝ → ℝ) (x t : ℝ) :
    travellingWaveField c U x t = U (x - c * t) := by rfl

@[simp, grind =]
theorem travellingWaveField_apply (c : ℝ) (U : ℝ → ℝ) (x t : ℝ) :
    travellingWaveField c U x t = U (x - c * t) := by rfl

/-- Evaluating the spacetime momentum density $m = u - u_{xx}$ on a travelling wave
$u(x, t) = U(x - c t)$ yields $M(x - c t) = U(z) - U_{zz}(z)$ at $z = x - c t$. -/
theorem travellingWaveMomentum_eq (c : ℝ) (U : ℝ → ℝ) (x t : ℝ)
    (hU : ∀ᶠ z in 𝓝 (x - c * t), DifferentiableAt ℝ U z)
    (hdU : DifferentiableAt ℝ (deriv U) (x - c * t)) :
    spacetimeMomentum (travellingWaveField c U) x t = momentumDensity U (x - c * t) := by
  have hg : ∀ y : ℝ, DifferentiableAt ℝ (fun w ↦ w - c * t) y := fun y ↦
    differentiableAt_id.sub_const (c * t)
  have hdg : deriv (fun w : ℝ ↦ w - c * t) = fun _ ↦ 1 := by
    ext y
    exact ((hasDerivAt_id' y).sub_const (c * t)).deriv
  have hcomp := hasDerivAt_deriv_comp (g := fun w ↦ w - c * t) hU hdU
    (Eventually.of_forall hg) (by rw [hdg]; exact differentiableAt_const 1)
  simp only [spacetimeMomentum_def, momentumDensity_def, travellingWaveField_apply]
  rw [hcomp.deriv, hdg]
  have hddg : deriv (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := deriv_const x (1 : ℝ)
  rw [hddg]
  ring

/-- **Conservation law reduction**: for $u(x, t) = U(x - c t)$ and
$p(x, t) = P(x - c t)$, the conservation law $p_t + (u p)_x$ reduces to the total $z$-derivative
$\frac{\mathrm{d}}{\mathrm{d}z}\big((U(z) - c) P(z)\big)$ at $z = x - c t$. -/
theorem travellingWave_conservation_deriv (c : ℝ) (U P : ℝ → ℝ) (x t : ℝ)
    (hU : DifferentiableAt ℝ U (x - c * t))
    (hP : DifferentiableAt ℝ P (x - c * t)) :
    deriv (travellingWaveField c P x) t +
      deriv (fun y ↦ travellingWaveField c U y t * travellingWaveField c P y t) x =
      deriv (fun z ↦ (U z - c) * P z) (x - c * t) := by
  have hPt : HasDerivAt (travellingWaveField c P x) (deriv P (x - c * t) * (-c)) t := by
    have hg : HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) t :=
      ((hasDerivAt_const t x).sub ((hasDerivAt_id' t).const_mul c)).congr_deriv (by ring)
    exact hP.hasDerivAt.comp t hg
  have hUx : HasDerivAt (fun y ↦ travellingWaveField c U y t) (deriv U (x - c * t)) x := by
    have hg : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 x := (hasDerivAt_id' x).sub_const (c * t)
    exact (hU.hasDerivAt.comp x hg).congr_deriv (mul_one _)
  have hPx : HasDerivAt (fun y ↦ travellingWaveField c P y t) (deriv P (x - c * t)) x := by
    have hg : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 x := (hasDerivAt_id' x).sub_const (c * t)
    exact (hP.hasDerivAt.comp x hg).congr_deriv (mul_one _)
  have hz : HasDerivAt (fun z ↦ (U z - c) * P z)
      (deriv U (x - c * t) * P (x - c * t) + (U (x - c * t) - c) * deriv P (x - c * t))
      (x - c * t) :=
    (hU.hasDerivAt.sub_const c).fun_mul hP.hasDerivAt
  rw [hPt.deriv, (hUx.fun_mul hPx).deriv, hz.deriv, travellingWaveField_apply,
    travellingWaveField_apply]
  ring

/-- For $b \ne 0$ and $P(x - c t) > 0$, a travelling wave $(U(x - c t), P(x - c t)^b)$ satisfies
the momentum density PDE (\ref{meq}) at $(x, t)$ if and only if
$\frac{\mathrm{d}}{\mathrm{d}z}\big((U(z) - c) P(z)\big)\big|_{z = x - c t} = 0$. -/
theorem travellingWave_momentum_iff_conservation_deriv {b c : ℝ} (hb : b ≠ 0)
    (U P : ℝ → ℝ) (x t : ℝ)
    (hP_pos : 0 < P (x - c * t))
    (hU : DifferentiableAt ℝ U (x - c * t))
    (hP : DifferentiableAt ℝ P (x - c * t)) :
    momentumEquationResidual b (travellingWaveField c U)
      (travellingWaveField c (fun z ↦ (P z) ^ b)) x t = 0 ↔
      deriv (fun z ↦ (U z - c) * P z) (x - c * t) = 0 := by
  have hPt : DifferentiableAt ℝ (travellingWaveField c P x) t := by
    have hg : HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) t :=
      ((hasDerivAt_const t x).sub ((hasDerivAt_id' t).const_mul c)).congr_deriv (by ring)
    exact (hP.hasDerivAt.comp t hg).differentiableAt
  have hPx : DifferentiableAt ℝ (fun y ↦ travellingWaveField c P y t) x := by
    have hg : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 x := (hasDerivAt_id' x).sub_const (c * t)
    exact (hP.hasDerivAt.comp x hg).differentiableAt
  have hUx : DifferentiableAt ℝ (fun y ↦ travellingWaveField c U y t) x := by
    have hg : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 x := (hasDerivAt_id' x).sub_const (c * t)
    exact (hU.hasDerivAt.comp x hg).differentiableAt
  rw [← travellingWave_conservation_deriv c U P x t hU hP]
  exact momentum_eq_iff_conservation_law hb (travellingWaveField c U)
    (travellingWaveField c P) x t hP_pos hPt hPx hUx

/-- Predicate expressing the integrated travelling-wave conservation law
$(U(z) - c) P(z) + d = 0$ for all $z \in \mathbb{R}$. -/
def IsTravellingWaveConservationIntegral (c d : ℝ) (U P : ℝ → ℝ) : Prop :=
  ∀ z : ℝ, (U z - c) * P z + d = 0

/-- Definitional formula for `IsTravellingWaveConservationIntegral`. -/
theorem isTravellingWaveConservationIntegral_def (c d : ℝ) (U P : ℝ → ℝ) :
    IsTravellingWaveConservationIntegral c d U P =
      (∀ z : ℝ, (U z - c) * P z + d = 0) := by rfl

@[simp, grind =]
theorem isTravellingWaveConservationIntegral_iff {c d : ℝ} {U P : ℝ → ℝ} :
    IsTravellingWaveConservationIntegral c d U P ↔
      ∀ z : ℝ, (U z - c) * P z + d = 0 := by rfl

/-- Integrating $\frac{\mathrm{d}}{\mathrm{d}z}\big((U(z) - c) P(z)\big) = 0$ on $\mathbb{R}$
produces an integration constant $d \in \mathbb{R}$ such that $(U(z) - c) P(z) + d = 0$. -/
theorem exists_travellingWaveConservationIntegral (c : ℝ) (U P : ℝ → ℝ)
    (hdiff : ∀ z : ℝ, DifferentiableAt ℝ (fun y ↦ (U y - c) * P y) z)
    (hderiv : ∀ z : ℝ, deriv (fun y ↦ (U y - c) * P y) z = 0) :
    ∃ d : ℝ, IsTravellingWaveConservationIntegral c d U P := by
  refine ⟨-((U 0 - c) * P 0), fun z ↦ ?_⟩
  have hconst := is_const_of_deriv_eq_zero hdiff hderiv z 0
  linarith

/-- **Zero-constant dichotomy (, line 432)**: when $d = 0$, the conservation relation
$(U(z) - c) P(z) + 0 = 0$ implies that either $U(z) = c$ or $P(z) = 0$. -/
theorem travellingWave_d_eq_zero_dichotomy {c : ℝ} {U P : ℝ → ℝ} {z : ℝ}
    (h : (U z - c) * P z + 0 = 0) :
    U z = c ∨ P z = 0 := by
  rw [add_zero, mul_eq_zero, sub_eq_zero] at h
  exact h

/-- Solving $(U(z) - c) P(z) + d = 0$ for $U(z)$ when $P(z) \ne 0$ gives
$U(z) = c - d / P(z)$. -/
theorem travellingWave_U_eq_sub_div {c d : ℝ} {U P : ℝ → ℝ} {z : ℝ}
    (h : (U z - c) * P z + d = 0) (hP : P z ≠ 0) :
    U z = c - d / P z := by
  have hmul : (U z - c) * P z = -d := eq_neg_of_add_eq_zero_left h
  have hsub : U z - c = -d / P z := (eq_div_iff hP).mpr hmul
  linarith [show -d / P z = -(d / P z) by ring]

/-- Conversely, $U(z) = c - d / P(z)$ with $P(z) \ne 0$ satisfies $(U(z) - c) P(z) + d = 0$. -/
theorem travellingWave_conservation_of_U_eq_sub_div {c d : ℝ} {U P : ℝ → ℝ} {z : ℝ}
    (hP : P z ≠ 0) (hU : U z = c - d / P z) :
    (U z - c) * P z + d = 0 := by
  rw [hU]
  have hsub : c - d / P z - c = -(d / P z) := by ring
  rw [hsub, neg_mul, div_mul_cancel₀ _ hP, neg_add_cancel]

/-! ### 2.2 Second-order ODE and first-order quadrature for $P(z)$ -/

/-- Pointwise residual $U_{zz}(z) - U(z) + P(z)^b$ of the travelling wave velocity ODE
(, eq. 2.2). -/
def travellingWaveVelocityODE (b : ℝ) (U P : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (deriv U) z - U z + (P z) ^ b

/-- Definitional formula for `travellingWaveVelocityODE`. -/
theorem travellingWaveVelocityODE_def (b : ℝ) (U P : ℝ → ℝ) (z : ℝ) :
    travellingWaveVelocityODE b U P z = deriv (deriv U) z - U z + (P z) ^ b := by rfl

@[simp, grind =]
theorem travellingWaveVelocityODE_apply (b : ℝ) (U P : ℝ → ℝ) (z : ℝ) :
    travellingWaveVelocityODE b U P z = deriv (deriv U) z - U z + (P z) ^ b := by rfl

/-- Pointwise residual
$P_{zz} - 2 \frac{P_z^2}{P} - c d^{-1} P^2 + P + d^{-1} P^{b+2}$
of the second-order travelling wave ODE for $P(z)$ (, eq. 2.3). -/
def travellingWaveSecondOrderODE (b c d : ℝ) (P : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (deriv P) z - 2 * (deriv P z) ^ 2 / P z -
    c * d⁻¹ * (P z) ^ 2 + P z + d⁻¹ * (P z) ^ (b + 2)

/-- Definitional formula for `travellingWaveSecondOrderODE`. -/
theorem travellingWaveSecondOrderODE_def (b c d : ℝ) (P : ℝ → ℝ) (z : ℝ) :
    travellingWaveSecondOrderODE b c d P z =
      deriv (deriv P) z - 2 * (deriv P z) ^ 2 / P z -
        c * d⁻¹ * (P z) ^ 2 + P z + d⁻¹ * (P z) ^ (b + 2) := by rfl

@[simp, grind =]
theorem travellingWaveSecondOrderODE_apply (b c d : ℝ) (P : ℝ → ℝ) (z : ℝ) :
    travellingWaveSecondOrderODE b c d P z =
      deriv (deriv P) z - 2 * (deriv P z) ^ 2 / P z -
        c * d⁻¹ * (P z) ^ 2 + P z + d⁻¹ * (P z) ^ (b + 2) := by rfl

/-- Substituting $U(z) = c - d / P(z)$ into $U_{zz} - U + P^b$ factors out
$d / P(z)^2$ times the second-order ODE for $P(z)$. -/
theorem travellingWaveVelocityODE_eq_mul_secondOrderODE (b c d : ℝ) (hd : d ≠ 0)
    (U P : ℝ → ℝ) (z : ℝ)
    (hPz : P z ≠ 0)
    (hP_diff : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ P y)
    (hdP_diff : DifferentiableAt ℝ (deriv P) z)
    (hU : U =ᶠ[𝓝 z] fun y ↦ c - d / P y) :
    travellingWaveVelocityODE b U P z =
      d / (P z) ^ 2 * travellingWaveSecondOrderODE b c d P z := by
  let f : ℝ → ℝ := fun p ↦ c - d / p
  have hf_diff : ∀ᶠ p in 𝓝 (P z), DifferentiableAt ℝ f p := by
    filter_upwards [isOpen_ne.mem_nhds hPz] with p hp
    exact (differentiableAt_const c).sub ((differentiableAt_const d).div differentiableAt_id hp)
  have hf_deriv_eq : deriv f =ᶠ[𝓝 (P z)] fun p ↦ d / p ^ 2 := by
    filter_upwards [isOpen_ne.mem_nhds hPz] with p hp
    have hd_p : HasDerivAt f (d / p ^ 2) p := by
      refine ((hasDerivAt_const p c).sub
        ((hasDerivAt_const p d).div (hasDerivAt_id' p) hp)).congr_deriv ?_
      ring
    exact hd_p.deriv
  have hdf_diff : DifferentiableAt ℝ (deriv f) (P z) := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hf_deriv_eq
    exact (differentiableAt_const d).div (differentiableAt_id.pow 2) (pow_ne_zero 2 hPz)
  have hddf : deriv (deriv f) (P z) = -2 * d / (P z) ^ 3 := by
    rw [hf_deriv_eq.deriv_eq]
    have hp_sq : HasDerivAt (fun p : ℝ ↦ p ^ 2) (2 * P z) (P z) := by
      refine (((hasDerivAt_id' (P z)).fun_mul (hasDerivAt_id' (P z))).congr_deriv
        (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ sq p)
    have hd_quot : HasDerivAt (fun p : ℝ ↦ d / p ^ 2) (-2 * d / (P z) ^ 3) (P z) := by
      have hp2 : (P z) ^ 2 ≠ 0 := pow_ne_zero 2 hPz
      refine ((hasDerivAt_const (P z) d).div hp_sq hp2).congr_deriv ?_
      field_simp [hPz]
      ring
    exact hd_quot.deriv
  have hcomp := hasDerivAt_deriv_comp (g := P) hf_diff hdf_diff hP_diff hdP_diff
  have hU_deriv_ev : deriv U =ᶠ[𝓝 z] deriv (fun y ↦ f (P y)) := by
    filter_upwards [hU.eventually_nhds] with y hy
    exact EventuallyEq.deriv_eq hy
  have hU_deriv2 : deriv (deriv U) z = deriv (deriv (fun y ↦ f (P y))) z :=
    hU_deriv_ev.deriv_eq
  have hUz : U z = c - d / P z := hU.self_of_nhds
  have hrpow2 : (P z) ^ (b + 2) = (P z) ^ b * (P z) ^ 2 := by
    have h1 : (P z) ^ (b + (2 : ℕ)) = (P z) ^ b * (P z) ^ (2 : ℕ) :=
      Real.rpow_add_natCast hPz b 2
    simpa using h1
  rw [travellingWaveVelocityODE_def, travellingWaveSecondOrderODE_def, hU_deriv2, hcomp.deriv,
    hddf, hf_deriv_eq.self_of_nhds, hUz, hrpow2]
  field_simp [hd, hPz]
  ring

/-- For $d \ne 0$ and $P(z) \ne 0$ with $U = c - d / P$ near $z$, $U_{zz} - U + P^b = 0$ holds
at $z$ if and only if $P(z)$ satisfies (\ref{trav1}). -/
theorem travellingWaveVelocityODE_eq_zero_iff_secondOrderODE {b c d : ℝ} (hd : d ≠ 0)
    (U P : ℝ → ℝ) (z : ℝ)
    (hPz : P z ≠ 0)
    (hP_diff : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ P y)
    (hdP_diff : DifferentiableAt ℝ (deriv P) z)
    (hU : U =ᶠ[𝓝 z] fun y ↦ c - d / P y) :
    travellingWaveVelocityODE b U P z = 0 ↔ travellingWaveSecondOrderODE b c d P z = 0 := by
  rw [travellingWaveVelocityODE_eq_mul_secondOrderODE b c d hd U P z hPz hP_diff hdP_diff hU,
    mul_eq_zero, or_iff_right (div_ne_zero hd (pow_ne_zero 2 hPz))]

/-- The quadrature polynomial/power function
$F(P) = P^2 - 2 c d^{-1} P^3 + e P^4 - \frac{2 P^{b+3}}{d(b - 1)}$
in the first-order travelling wave ODE $P_z^2 = F(P)$ (, eq. 2.4). -/
def travellingWavePolyF (b c d e P : ℝ) : ℝ :=
  P ^ 2 - 2 * c * d⁻¹ * P ^ 3 + e * P ^ 4 - 2 * P ^ (b + 3) / (d * (b - 1))

/-- Definitional formula for `travellingWavePolyF`. -/
theorem travellingWavePolyF_def (b c d e P : ℝ) :
    travellingWavePolyF b c d e P =
      P ^ 2 - 2 * c * d⁻¹ * P ^ 3 + e * P ^ 4 - 2 * P ^ (b + 3) / (d * (b - 1)) := by rfl

@[simp, grind =]
theorem travellingWavePolyF_apply (b c d e P : ℝ) :
    travellingWavePolyF b c d e P =
      P ^ 2 - 2 * c * d⁻¹ * P ^ 3 + e * P ^ 4 - 2 * P ^ (b + 3) / (d * (b - 1)) := by rfl

/-- **Integrating-factor identity for (\ref{trav1}) $\to$ (\ref{trav1st})**: for $b \ne 1$,
$d \ne 0$, and $P(z) > 0$,
$\frac{\mathrm{d}}{\mathrm{d}z}\Bigl(\frac{P_z(z)^2 - F(P(z))}{P(z)^4}\Bigr) =
\frac{2 P_z(z)}{P(z)^4}\,\mathrm{travellingWaveSecondOrderODE}\;b\;c\;d\;P\;z$. -/
theorem hasDerivAt_travellingWaveIntegratingFactor (b c d e : ℝ) (hb : b ≠ 1) (hd : d ≠ 0)
    (P : ℝ → ℝ) (z : ℝ)
    (hP_pos : 0 < P z)
    (hP_diff : DifferentiableAt ℝ P z)
    (hdP_diff : DifferentiableAt ℝ (deriv P) z) :
    HasDerivAt (fun y ↦ ((deriv P y) ^ 2 - travellingWavePolyF b c d e (P y)) / (P y) ^ 4)
      (2 * deriv P z / (P z) ^ 4 * travellingWaveSecondOrderODE b c d P z) z := by
  have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb
  have hPz : P z ≠ 0 := hP_pos.ne'
  have hF_deriv : HasDerivAt (fun y ↦ travellingWavePolyF b c d e (P y))
      ((2 * P z - 6 * c * d⁻¹ * (P z) ^ 2 + 4 * e * (P z) ^ 3 -
        2 * (b + 3) * (P z) ^ (b + 2) / (d * (b - 1))) * deriv P z) z := by
    unfold travellingWavePolyF
    have hp1 : HasDerivAt (fun y ↦ (P y) ^ 2) (2 * P z * deriv P z) z :=
      (hP_diff.hasDerivAt.pow 2).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun y ↦ 2 * c * d⁻¹ * (P y) ^ 3)
        (6 * c * d⁻¹ * (P z) ^ 2 * deriv P z) z :=
      ((hP_diff.hasDerivAt.pow 3).const_mul (2 * c * d⁻¹)).congr_deriv (by ring)
    have hp3 : HasDerivAt (fun y ↦ e * (P y) ^ 4) (4 * e * (P z) ^ 3 * deriv P z) z :=
      ((hP_diff.hasDerivAt.pow 4).const_mul e).congr_deriv (by ring)
    have hp4 : HasDerivAt (fun y ↦ 2 * (P y) ^ (b + 3) / (d * (b - 1)))
        (2 * (b + 3) * (P z) ^ (b + 2) / (d * (b - 1)) * deriv P z) z := by
      have hr : HasDerivAt (fun y ↦ (P y) ^ (b + 3))
          ((b + 3) * (P z) ^ (b + 3 - 1) * deriv P z) z :=
        (hP_diff.hasDerivAt.rpow_const (p := b + 3) (Or.inl hPz)).congr_deriv (by ring)
      have hexp : b + 3 - 1 = b + 2 := by ring
      rw [hexp] at hr
      refine ((hr.const_mul 2).div_const (d * (b - 1))).congr_deriv ?_
      ring
    refine (((hp1.sub hp2).add hp3).sub hp4).congr_deriv ?_
    ring
  have hnum : HasDerivAt (fun y ↦ (deriv P y) ^ 2 - travellingWavePolyF b c d e (P y))
      (2 * deriv P z * deriv (deriv P) z -
        (2 * P z - 6 * c * d⁻¹ * (P z) ^ 2 + 4 * e * (P z) ^ 3 -
          2 * (b + 3) * (P z) ^ (b + 2) / (d * (b - 1))) * deriv P z) z := by
    have hd2 : HasDerivAt (fun y ↦ (deriv P y) ^ 2) (2 * deriv P z * deriv (deriv P) z) z :=
      (hdP_diff.hasDerivAt.pow 2).congr_deriv (by ring)
    exact hd2.sub hF_deriv
  have hden : HasDerivAt (fun y ↦ (P y) ^ 4) (4 * (P z) ^ 3 * deriv P z) z :=
    (hP_diff.hasDerivAt.pow 4).congr_deriv (by ring)
  have hp4_ne : (P z) ^ 4 ≠ 0 := pow_ne_zero 4 hPz
  refine (hnum.fun_div hden hp4_ne).congr_deriv ?_
  have hrpow3 : (P z) ^ (b + 3) = (P z) ^ (b + 2) * P z := by
    rw [show b + 3 = (b + 2) + 1 by ring, Real.rpow_add_one hPz]
  rw [travellingWaveSecondOrderODE_def, travellingWavePolyF_def, hrpow3]
  field_simp [hb1, hd, hPz]
  ring

/-- **First-order quadrature integration (, eq. 2.4)**: if $P(z) > 0$ solves
the second-order travelling wave ODE (\ref{trav1}) on $\mathbb{R}$ with $b \ne 1$ and $d \ne 0$,
then there exists an integration constant $e \in \mathbb{R}$ such that
$P_z(z)^2 = F(P(z))$ for all $z \in \mathbb{R}$. -/
theorem travellingWave_first_integral_of_secondOrderODE {b c d : ℝ} (hb : b ≠ 1) (hd : d ≠ 0)
    (P : ℝ → ℝ)
    (hP_pos : ∀ z : ℝ, 0 < P z)
    (hP_diff : ∀ z : ℝ, DifferentiableAt ℝ P z)
    (hdP_diff : ∀ z : ℝ, DifferentiableAt ℝ (deriv P) z)
    (hode : ∀ z : ℝ, travellingWaveSecondOrderODE b c d P z = 0) :
    ∃ e : ℝ, ∀ z : ℝ, (deriv P z) ^ 2 = travellingWavePolyF b c d e (P z) := by
  let e₀ : ℝ := ((deriv P 0) ^ 2 - travellingWavePolyF b c d 0 (P 0)) / (P 0) ^ 4
  refine ⟨e₀, fun z ↦ ?_⟩
  let Q : ℝ → ℝ := fun y ↦ ((deriv P y) ^ 2 - travellingWavePolyF b c d e₀ (P y)) / (P y) ^ 4
  have hQ_deriv : ∀ y : ℝ, HasDerivAt Q 0 y := fun y ↦ by
    have h1 := hasDerivAt_travellingWaveIntegratingFactor
      b c d e₀ hb hd P y (hP_pos y) (hP_diff y) (hdP_diff y)
    rw [hode y, mul_zero] at h1
    exact h1
  have hconst : Q z = Q 0 := is_const_of_deriv_eq_zero
    (fun y ↦ (hQ_deriv y).differentiableAt)
    (fun y ↦ (hQ_deriv y).deriv) z 0
  have hQ0 : Q 0 = 0 := by
    have hP0_ne : P 0 ≠ 0 := (hP_pos 0).ne'
    dsimp only [Q, e₀]
    rw [travellingWavePolyF_def, travellingWavePolyF_def]
    field_simp [hP0_ne]
    ring
  rw [hQ0] at hconst
  dsimp only [Q] at hconst
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hconst).resolve_right (pow_ne_zero 4 (hP_pos z).ne'))

/-- Conversely, if $P(z) > 0$ satisfies $P_z(y)^2 = F(P(y))$ near $z$ with $P_z(z) \ne 0$,
$b \ne 1$, and $d \ne 0$, then $P$ satisfies the second-order ODE (\ref{trav1}) at $z$. -/
theorem travellingWaveSecondOrderODE_of_first_integral {b c d e : ℝ} (hb : b ≠ 1) (hd : d ≠ 0)
    (P : ℝ → ℝ) (z : ℝ)
    (hP_pos : 0 < P z)
    (hdP_ne : deriv P z ≠ 0)
    (hP_diff : DifferentiableAt ℝ P z)
    (hdP_diff : DifferentiableAt ℝ (deriv P) z)
    (hfirst : ∀ᶠ y in 𝓝 z, (deriv P y) ^ 2 = travellingWavePolyF b c d e (P y)) :
    travellingWaveSecondOrderODE b c d P z = 0 := by
  have hQ_ev : (fun y ↦ ((deriv P y) ^ 2 - travellingWavePolyF b c d e (P y)) / (P y) ^ 4) =ᶠ[𝓝 z]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hfirst] with y hy
    rw [hy, sub_self, zero_div]
  have hd_zero :
      deriv (fun y ↦ ((deriv P y) ^ 2 - travellingWavePolyF b c d e (P y)) / (P y) ^ 4) z = 0 := by
    rw [hQ_ev.deriv_eq, deriv_const]
  have hd_val := (hasDerivAt_travellingWaveIntegratingFactor
    b c d e hb hd P z hP_pos hP_diff hdP_diff).deriv
  rw [hd_zero] at hd_val
  have hfac : 2 * deriv P z / (P z) ^ 4 ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hdP_ne) (pow_ne_zero 4 hP_pos.ne')
  exact (mul_eq_zero.mp hd_val.symm).resolve_left hfac

/-- The $b = 1$ logarithmic quadrature function
$F_1(P) = P^2 - 2 c d^{-1} P^3 + e P^4 - 2 d^{-1} P^4 \log P$ (`main.tex`, line 452). -/
def travellingWavePolyFBOne (c d e P : ℝ) : ℝ :=
  P ^ 2 - 2 * c * d⁻¹ * P ^ 3 + e * P ^ 4 - 2 * d⁻¹ * P ^ 4 * Real.log P

/-- Definitional formula for `travellingWavePolyFBOne`. -/
theorem travellingWavePolyFBOne_def (c d e P : ℝ) :
    travellingWavePolyFBOne c d e P =
      P ^ 2 - 2 * c * d⁻¹ * P ^ 3 + e * P ^ 4 - 2 * d⁻¹ * P ^ 4 * Real.log P := by rfl

@[simp, grind =]
theorem travellingWavePolyFBOne_apply (c d e P : ℝ) :
    travellingWavePolyFBOne c d e P =
      P ^ 2 - 2 * c * d⁻¹ * P ^ 3 + e * P ^ 4 - 2 * d⁻¹ * P ^ 4 * Real.log P := by rfl

/-- **Integrating-factor identity for the $b = 1$ logarithmic quadrature (`main.tex`,
line 452)**: for $d \ne 0$ and $P(z) > 0$,
$\frac{\mathrm{d}}{\mathrm{d}z}\Bigl(\frac{P_z(z)^2 - F_1(P(z))}{P(z)^4}\Bigr) =
\frac{2 P_z(z)}{P(z)^4}\,\mathrm{travellingWaveSecondOrderODE}\;1\;c\;d\;P\;z$. -/
theorem hasDerivAt_travellingWaveIntegratingFactor_b_one (c d e : ℝ) (hd : d ≠ 0)
    (P : ℝ → ℝ) (z : ℝ)
    (hP_pos : 0 < P z)
    (hP_diff : DifferentiableAt ℝ P z)
    (hdP_diff : DifferentiableAt ℝ (deriv P) z) :
    HasDerivAt (fun y ↦ ((deriv P y) ^ 2 - travellingWavePolyFBOne c d e (P y)) / (P y) ^ 4)
      (2 * deriv P z / (P z) ^ 4 * travellingWaveSecondOrderODE 1 c d P z) z := by
  have hPz : P z ≠ 0 := hP_pos.ne'
  have hF_deriv : HasDerivAt (fun y ↦ travellingWavePolyFBOne c d e (P y))
      ((2 * P z - 6 * c * d⁻¹ * (P z) ^ 2 + 4 * e * (P z) ^ 3 -
        2 * d⁻¹ * (4 * (P z) ^ 3 * Real.log (P z) + (P z) ^ 3)) * deriv P z) z := by
    rw [show (fun y ↦ travellingWavePolyFBOne c d e (P y)) = fun y ↦
        (P y) ^ 2 - 2 * c * d⁻¹ * (P y) ^ 3 + e * (P y) ^ 4 -
          2 * d⁻¹ * (P y) ^ 4 * Real.log (P y) from
      funext fun y ↦ travellingWavePolyFBOne_def c d e (P y)]
    have hp1 : HasDerivAt (fun y ↦ (P y) ^ 2) (2 * P z * deriv P z) z :=
      (hP_diff.hasDerivAt.pow 2).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun y ↦ 2 * c * d⁻¹ * (P y) ^ 3)
        (6 * c * d⁻¹ * (P z) ^ 2 * deriv P z) z :=
      ((hP_diff.hasDerivAt.pow 3).const_mul (2 * c * d⁻¹)).congr_deriv (by ring)
    have hp3 : HasDerivAt (fun y ↦ e * (P y) ^ 4) (4 * e * (P z) ^ 3 * deriv P z) z :=
      ((hP_diff.hasDerivAt.pow 4).const_mul e).congr_deriv (by ring)
    have hp4_pow : HasDerivAt (fun y ↦ 2 * d⁻¹ * (P y) ^ 4)
        (2 * d⁻¹ * (4 * (P z) ^ 3 * deriv P z)) z :=
      ((hP_diff.hasDerivAt.pow 4).const_mul (2 * d⁻¹)).congr_deriv (by ring)
    have hp4 : HasDerivAt (fun y ↦ 2 * d⁻¹ * (P y) ^ 4 * Real.log (P y))
        (2 * d⁻¹ * (4 * (P z) ^ 3 * Real.log (P z) + (P z) ^ 3) * deriv P z) z := by
      refine (hp4_pow.fun_mul (hP_diff.hasDerivAt.log hPz)).congr_deriv ?_
      field_simp [hPz]
    exact (((hp1.sub hp2).add hp3).sub hp4).congr_deriv (by ring)
  have hnum : HasDerivAt (fun y ↦ (deriv P y) ^ 2 - travellingWavePolyFBOne c d e (P y))
      (2 * deriv P z * deriv (deriv P) z -
        (2 * P z - 6 * c * d⁻¹ * (P z) ^ 2 + 4 * e * (P z) ^ 3 -
          2 * d⁻¹ * (4 * (P z) ^ 3 * Real.log (P z) + (P z) ^ 3)) * deriv P z) z :=
    ((hdP_diff.hasDerivAt.pow 2).congr_deriv (by ring)).sub hF_deriv
  have hden : HasDerivAt (fun y ↦ (P y) ^ 4) (4 * (P z) ^ 3 * deriv P z) z :=
    (hP_diff.hasDerivAt.pow 4).congr_deriv (by ring)
  refine (hnum.fun_div hden (pow_ne_zero 4 hPz)).congr_deriv ?_
  have hp3 : (P z) ^ ((1 : ℝ) + 2) = (P z) ^ 3 := by
    rw [show (1 : ℝ) + 2 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  rw [travellingWaveSecondOrderODE_def, travellingWavePolyFBOne_def, hp3]
  field_simp [hd, hPz]
  ring

/-- **First-order $b = 1$ quadrature integration (`main.tex`, line 452)**: if $P(z) > 0$
solves the second-order travelling wave ODE (\ref{trav1}) on $\mathbb{R}$ with $b = 1$ and
$d \ne 0$, then there exists an integration constant $e \in \mathbb{R}$ such that
$P_z(z)^2 = F_1(P(z))$ for all $z \in \mathbb{R}$. -/
theorem travellingWave_first_integral_b_one {c d : ℝ} (hd : d ≠ 0) (P : ℝ → ℝ)
    (hP_pos : ∀ z : ℝ, 0 < P z)
    (hP_diff : ∀ z : ℝ, DifferentiableAt ℝ P z)
    (hdP_diff : ∀ z : ℝ, DifferentiableAt ℝ (deriv P) z)
    (hode : ∀ z : ℝ, travellingWaveSecondOrderODE 1 c d P z = 0) :
    ∃ e : ℝ, ∀ z : ℝ, (deriv P z) ^ 2 = travellingWavePolyFBOne c d e (P z) := by
  let e₀ : ℝ := ((deriv P 0) ^ 2 - travellingWavePolyFBOne c d 0 (P 0)) / (P 0) ^ 4
  refine ⟨e₀, fun z ↦ ?_⟩
  let Q : ℝ → ℝ := fun y ↦ ((deriv P y) ^ 2 - travellingWavePolyFBOne c d e₀ (P y)) / (P y) ^ 4
  have hQ_deriv : ∀ y : ℝ, HasDerivAt Q 0 y := fun y ↦ by
    have h1 := hasDerivAt_travellingWaveIntegratingFactor_b_one
      c d e₀ hd P y (hP_pos y) (hP_diff y) (hdP_diff y)
    rwa [hode y, mul_zero] at h1
  have hconst : Q z = Q 0 := is_const_of_deriv_eq_zero
    (fun y ↦ (hQ_deriv y).differentiableAt) (fun y ↦ (hQ_deriv y).deriv) z 0
  have hQ0 : Q 0 = 0 := by
    have hP0_ne : P 0 ≠ 0 := (hP_pos 0).ne'
    dsimp only [Q, e₀]
    rw [travellingWavePolyFBOne_def, travellingWavePolyFBOne_def]
    field_simp [hP0_ne]
    ring
  rw [hQ0] at hconst
  dsimp only [Q] at hconst
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hconst).resolve_right (pow_ne_zero 4 (hP_pos z).ne'))

/-- **Non-existence of smooth decaying travelling waves for $b > 0$ and $d \ne 0$
(`main.tex`, lines 455–457)**: if $b > 0$, $d \ne 0$, $P(z) > 0$, $U$ is twice differentiable on
$\mathbb{R}$, $(U - c) P + d = 0$, and $U_{zz} - U + P^b = 0$, then $U(z)$ cannot tend to $0$ as
$z \to +\infty$. -/
theorem no_decaying_travellingWave_of_b_pos {b c d : ℝ} (hb : 0 < b) (hd : d ≠ 0)
    (U P : ℝ → ℝ)
    (hP_pos : ∀ z : ℝ, 0 < P z)
    (hU_diff : ∀ z : ℝ, DifferentiableAt ℝ U z)
    (hdU_diff : ∀ z : ℝ, DifferentiableAt ℝ (deriv U) z)
    (hcons : ∀ z : ℝ, (U z - c) * P z + d = 0)
    (hode : ∀ z : ℝ, travellingWaveVelocityODE b U P z = 0) :
    ¬ Tendsto U atTop (𝓝 0) := by
  intro hU_lim
  have hddU_eq : ∀ z : ℝ, deriv (deriv U) z = U z - (P z) ^ b := fun z ↦ by
    have h := hode z
    rw [travellingWaveVelocityODE_def] at h
    linarith
  have hbound : ∃ δ > 0, ∃ Z₀ : ℝ, ∀ z ≥ Z₀, deriv (deriv U) z ≤ -δ := by
    by_cases hc : c = 0
    · have hP_atTop : Tendsto P atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro M
        have hM1 : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
        obtain ⟨Z₀, hZ₀⟩ := (Metric.tendsto_atTop.mp hU_lim) (|d| / max M 1)
          (div_pos (abs_pos.mpr hd) hM1)
        refine ⟨Z₀, fun z hz ↦ ?_⟩
        have h1 := hcons z
        rw [hc, sub_zero] at h1
        have hUz_ne : U z ≠ 0 := fun h0 ↦ hd (by simpa [h0] using h1)
        have hUz_abs : |U z| < |d| / max M 1 := by simpa [Real.dist_eq] using hZ₀ z hz
        have hPz_eq : P z = |d| / |U z| := by
          have hp : P z = -d / U z := eq_div_of_mul_eq hUz_ne (by linarith)
          rw [← abs_of_pos (hP_pos z), hp, abs_div, abs_neg]
        have hle : max M 1 ≤ |d| / |U z| := by
          rw [le_div_iff₀ (abs_pos.mpr hUz_ne)]
          have hlt := (lt_div_iff₀ hM1).mp hUz_abs
          linarith [mul_comm |U z| (max M 1)]
        exact hPz_eq ▸ le_trans (le_max_left M 1) hle
      have hU_ev : ∀ᶠ z in atTop, U z ≤ 1 := hU_lim (Iic_mem_nhds zero_lt_one)
      have hPb_ev : ∀ᶠ z in atTop, 2 ≤ (P z) ^ b :=
        ((tendsto_rpow_atTop hb).comp hP_atTop) (Ici_mem_atTop 2)
      obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp (hU_ev.and hPb_ev)
      exact ⟨1, zero_lt_one, Z₀, fun z hz ↦ by
        rw [hddU_eq z]; linarith [(hZ₀ z hz).1, (hZ₀ z hz).2]⟩
    · have hsub_lim : Tendsto (fun z ↦ U z - c) atTop (𝓝 (-c)) := by
        simpa [sub_eq_add_neg] using hU_lim.sub_const c
      have hP_ev_eq : P =ᶠ[atTop] fun z ↦ -d / (U z - c) := by
        filter_upwards [hsub_lim (isOpen_ne.mem_nhds (neg_ne_zero.mpr hc))] with z hz
        exact eq_div_of_mul_eq hz (by linarith [hcons z])
      have hP_lim : Tendsto P atTop (𝓝 (d / c)) := by
        have hquot : Tendsto (fun z ↦ -d / (U z - c)) atTop (𝓝 (-d / (-c))) :=
          tendsto_const_nhds.div hsub_lim (neg_ne_zero.mpr hc)
        rw [neg_div_neg_eq] at hquot
        exact hquot.congr' hP_ev_eq.symm
      have hdc_nonneg : 0 ≤ d / c :=
        ge_of_tendsto hP_lim (Eventually.of_forall fun z ↦ (hP_pos z).le)
      have hdc_pos : 0 < d / c := lt_of_le_of_ne hdc_nonneg (Ne.symm (div_ne_zero hd hc))
      have hddU_lim : Tendsto (fun z ↦ deriv (deriv U) z) atTop (𝓝 (-((d / c) ^ b))) := by
        rw [show (fun z ↦ deriv (deriv U) z) = fun z ↦ U z - (P z) ^ b from funext hddU_eq]
        simpa using hU_lim.sub (hP_lim.rpow_const (Or.inl hdc_pos.ne'))
      have hpow_pos : 0 < (d / c) ^ b := Real.rpow_pos_of_pos hdc_pos b
      obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp (hddU_lim (gt_mem_nhds (by linarith :
        -((d / c) ^ b) < -((d / c) ^ b / 2))))
      exact ⟨(d / c) ^ b / 2, half_pos hpow_pos, Z₀, fun z hz ↦ (hZ₀ z hz).le⟩
  rcases hbound with ⟨δ, hδ_pos, Z₀, hZ₀⟩
  have hU_cont : Continuous U := continuous_iff_continuousAt.mpr fun x ↦ (hU_diff x).continuousAt
  have hdU_cont : Continuous (deriv U) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hdU_diff x).continuousAt
  let Z₁ : ℝ := max Z₀ (Z₀ + (deriv U Z₀ + 1) / δ) + 1
  have hdU_le_neg1 : ∀ z : ℝ, Z₁ ≤ z → deriv U z ≤ -1 := fun z hz ↦ by
    have hZ₀_lt_z : Z₀ < z := by linarith [le_max_left Z₀ (Z₀ + (deriv U Z₀ + 1) / δ)]
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (deriv U) hZ₀_lt_z
      hdU_cont.continuousOn (fun y _ ↦ (hdU_diff y).differentiableWithinAt)
    have hdiff_pos : 0 < z - Z₀ := sub_pos.mpr hZ₀_lt_z
    have hstep : deriv U z - deriv U Z₀ ≤ -δ * (z - Z₀) := by
      have hm := mul_le_mul_of_nonneg_right (hslope.symm ▸ hZ₀ ξ hξ.1.le) hdiff_pos.le
      rwa [div_mul_cancel₀ _ hdiff_pos.ne'] at hm
    have hdiv : (deriv U Z₀ + 1) / δ ≤ z - Z₀ := by
      linarith [le_max_right Z₀ (Z₀ + (deriv U Z₀ + 1) / δ)]
    have hlarge : deriv U Z₀ + 1 ≤ δ * (z - Z₀) := by
      calc deriv U Z₀ + 1 = δ * ((deriv U Z₀ + 1) / δ) := by field_simp [hδ_pos.ne']
        _ ≤ δ * (z - Z₀) := mul_le_mul_of_nonneg_left hdiv hδ_pos.le
    linarith
  obtain ⟨Z₂, hZ₂⟩ := eventually_atTop.mp (hU_lim (lt_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)))
  let z_big : ℝ := max (Z₁ + 1) (max Z₂ (Z₁ + U Z₁ + 1))
  have hz_gt_Z₁ : Z₁ < z_big := by linarith [le_max_left (Z₁ + 1) (max Z₂ (Z₁ + U Z₁ + 1))]
  obtain ⟨η, hη, hslope_U⟩ := exists_deriv_eq_slope U hz_gt_Z₁
    hU_cont.continuousOn (fun y _ ↦ (hU_diff y).differentiableWithinAt)
  have hdiff_pos : 0 < z_big - Z₁ := sub_pos.mpr hz_gt_Z₁
  have hU_le : U z_big - U Z₁ ≤ -1 * (z_big - Z₁) := by
    have hm := mul_le_mul_of_nonneg_right (hslope_U.symm ▸ hdU_le_neg1 η hη.1.le) hdiff_pos.le
    rwa [div_mul_cancel₀ _ hdiff_pos.ne'] at hm
  have hz_ge_Z₂ : Z₂ ≤ z_big := le_trans (le_max_left _ _) (le_max_right _ _)
  have hz_ge_U : Z₁ + U Z₁ + 1 ≤ z_big := le_trans (le_max_right _ _) (le_max_right _ _)
  have hU_lt : (-1 / 2 : ℝ) < U z_big := hZ₂ z_big hz_ge_Z₂
  linarith

/-! ### 2.3 Stationary lefton solutions (, eq. 2.5) -/

/-- The lefton decay parameter $\gamma = -\frac{b + 1}{2}$ (, eq. 2.5). -/
def leftonGamma (b : ℝ) : ℝ :=
  -(b + 1) / 2

/-- Definitional formula for `leftonGamma`. -/
theorem leftonGamma_def (b : ℝ) :
    leftonGamma b = -(b + 1) / 2 := by rfl

/-- For $b < -1$, the lefton exponent parameter $\gamma = -(b + 1)/2$ is strictly positive. -/
theorem leftonGamma_pos {b : ℝ} (hb : b < -1) :
    0 < leftonGamma b := by
  rw [leftonGamma_def]
  linarith

/-- The stationary lefton velocity profile
$U(z) = A \big(\cosh(\gamma (z - z_0))\big)^{-1/\gamma}$ (, eq. 2.5). -/
def leftonVelocity (b A z₀ z : ℝ) : ℝ :=
  A * (Real.cosh (leftonGamma b * (z - z₀))) ^ (-(1 / leftonGamma b))

/-- Definitional formula for `leftonVelocity`. -/
theorem leftonVelocity_def (b A z₀ z : ℝ) :
    leftonVelocity b A z₀ z =
      A * (Real.cosh (leftonGamma b * (z - z₀))) ^ (-(1 / leftonGamma b)) := by rfl

/-- The stationary lefton momentum density profile
$M(z) = \frac{A(1 - b)}{2} \big(\cosh(\gamma (z - z_0))\big)^{b/\gamma}$
(, eq. 2.5). -/
def leftonMomentum (b A z₀ z : ℝ) : ℝ :=
  A * (1 - b) / 2 * (Real.cosh (leftonGamma b * (z - z₀))) ^ (b / leftonGamma b)

/-- Definitional formula for `leftonMomentum`. -/
theorem leftonMomentum_def (b A z₀ z : ℝ) :
    leftonMomentum b A z₀ z =
      A * (1 - b) / 2 * (Real.cosh (leftonGamma b * (z - z₀))) ^ (b / leftonGamma b) := by rfl

/-- The stationary lefton density $P(z) = M(z)^{1/b} =
\bigl(\frac{A(1 - b)}{2}\bigr)^{1/b} \big(\cosh(\gamma (z - z_0))\big)^{1/\gamma}$. -/
def leftonProfileP (b A z₀ z : ℝ) : ℝ :=
  (A * (1 - b) / 2) ^ (1 / b) * (Real.cosh (leftonGamma b * (z - z₀))) ^ (1 / leftonGamma b)

/-- Definitional formula for `leftonProfileP`. -/
theorem leftonProfileP_def (b A z₀ z : ℝ) :
    leftonProfileP b A z₀ z =
      (A * (1 - b) / 2) ^ (1 / b) *
        (Real.cosh (leftonGamma b * (z - z₀))) ^ (1 / leftonGamma b) := by rfl

/-- For $b < -1$ and $A > 0$, the lefton density profile $P(z)$ is strictly positive everywhere. -/
theorem leftonProfileP_pos {b A z₀ : ℝ} (hb : b < -1) (hA : 0 < A) (z : ℝ) :
    0 < leftonProfileP b A z₀ z := by
  rw [leftonProfileP_def]
  have h1 : 0 < A * (1 - b) / 2 := by
    have : 0 < 1 - b := by linarith
    positivity
  have h2 : 0 < Real.cosh (leftonGamma b * (z - z₀)) := Real.cosh_pos _
  exact mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _)

/-- For $b < -1$ and $A > 0$, $P(z)^b = M(z)$ holds identically for the stationary lefton. -/
theorem leftonProfileP_rpow_b_eq_leftonMomentum {b A z₀ : ℝ} (hb : b < -1) (hA : 0 < A) (z : ℝ) :
    (leftonProfileP b A z₀ z) ^ b = leftonMomentum b A z₀ z := by
  have hb0 : b ≠ 0 := by linarith
  have h1 : 0 < A * (1 - b) / 2 := by
    have : 0 < 1 - b := by linarith
    positivity
  have h2 : 0 < Real.cosh (leftonGamma b * (z - z₀)) := Real.cosh_pos _
  rw [leftonProfileP_def, leftonMomentum_def,
    Real.mul_rpow (Real.rpow_pos_of_pos h1 _).le (Real.rpow_pos_of_pos h2 _).le,
    ← Real.rpow_mul h1.le, ← Real.rpow_mul h2.le,
    one_div_mul_cancel hb0, Real.rpow_one, one_div_mul_eq_div]

private lemma hasDerivAt_cosh_rpow {γ α z₀ z : ℝ} :
    HasDerivAt (fun y ↦ (Real.cosh (γ * (y - z₀))) ^ α)
      (α * γ * (Real.cosh (γ * (z - z₀))) ^ (α - 1) * Real.sinh (γ * (z - z₀))) z := by
  have hc_pos : Real.cosh (γ * (z - z₀)) ≠ 0 := (Real.cosh_pos _).ne'
  have harg : HasDerivAt (fun y ↦ γ * (y - z₀)) γ z :=
    (((hasDerivAt_id' z).sub_const z₀).const_mul γ).congr_deriv (mul_one γ)
  have hcosh : HasDerivAt (fun y ↦ Real.cosh (γ * (y - z₀)))
      (Real.sinh (γ * (z - z₀)) * γ) z :=
    show HasDerivAt (Real.cosh ∘ fun y ↦ γ * (y - z₀)) (Real.sinh (γ * (z - z₀)) * γ) z from
      (Real.hasDerivAt_cosh (γ * (z - z₀))).comp z harg
  refine (hcosh.rpow_const (p := α) (Or.inl hc_pos)).congr_deriv ?_
  ring

/-- **Momentum identity for the stationary lefton (, eq. 2.5)**: for $b < -1$,
$U(z) - U_{zz}(z) = M(z)$ holds identically on $\mathbb{R}$. -/
theorem momentumDensity_leftonVelocity_eq {b A z₀ : ℝ} (hb : b < -1) (z : ℝ) :
    momentumDensity (leftonVelocity b A z₀) z = leftonMomentum b A z₀ z := by
  set γ := leftonGamma b
  set α := -(1 / γ)
  have hb1_0 : b + 1 ≠ 0 := by linarith
  have hγ : γ ≠ 0 := (leftonGamma_pos hb).ne'
  have hαγ : α * γ = -1 := by
    dsimp only [α]
    field_simp [hγ]
  have hd1 : ∀ y : ℝ, HasDerivAt (leftonVelocity b A z₀)
      (-A * (Real.cosh (γ * (y - z₀))) ^ (α - 1) * Real.sinh (γ * (y - z₀))) y := by
    intro y
    unfold leftonVelocity
    refine ((hasDerivAt_cosh_rpow (γ := γ) (α := α) (z₀ := z₀) (z := y)).const_mul A).congr_deriv
      ?_
    calc
      A * (α * γ * Real.cosh (γ * (y - z₀)) ^ (α - 1) * Real.sinh (γ * (y - z₀)))
          = A * (α * γ) * Real.cosh (γ * (y - z₀)) ^ (α - 1) * Real.sinh (γ * (y - z₀)) := by ring
      _ = -A * Real.cosh (γ * (y - z₀)) ^ (α - 1) * Real.sinh (γ * (y - z₀)) := by
          rw [hαγ]; ring
  have hev1 : deriv (leftonVelocity b A z₀) =
      fun y ↦ -A * (Real.cosh (γ * (y - z₀))) ^ (α - 1) * Real.sinh (γ * (y - z₀)) := by
    ext y
    exact (hd1 y).deriv
  have hsinh : HasDerivAt (fun y ↦ Real.sinh (γ * (y - z₀)))
      (Real.cosh (γ * (z - z₀)) * γ) z := by
    have harg : HasDerivAt (fun y ↦ γ * (y - z₀)) γ z :=
      (((hasDerivAt_id' z).sub_const z₀).const_mul γ).congr_deriv (mul_one γ)
    exact show HasDerivAt (Real.sinh ∘ fun y ↦ γ * (y - z₀)) (Real.cosh (γ * (z - z₀)) * γ) z from
      (Real.hasDerivAt_sinh (γ * (z - z₀))).comp z harg
  have hd2 : HasDerivAt (fun y ↦ -A * (Real.cosh (γ * (y - z₀))) ^ (α - 1) *
      Real.sinh (γ * (y - z₀)))
      ((-A * ((α - 1) * γ * (Real.cosh (γ * (z - z₀))) ^ (α - 1 - 1) *
        Real.sinh (γ * (z - z₀)))) * Real.sinh (γ * (z - z₀)) +
        (-A * (Real.cosh (γ * (z - z₀))) ^ (α - 1)) * (Real.cosh (γ * (z - z₀)) * γ)) z :=
    ((hasDerivAt_cosh_rpow (γ := γ) (α := α - 1) (z₀ := z₀) (z := z)).const_mul (-A)).fun_mul hsinh
  set c := Real.cosh (γ * (z - z₀))
  set s := Real.sinh (γ * (z - z₀))
  have hc_pos : 0 < c := Real.cosh_pos _
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hsinh_sq : s ^ 2 = c ^ 2 - 1 := by
    have h := Real.cosh_sq_sub_sinh_sq (γ * (z - z₀))
    dsimp only [c, s]
    linarith
  have hpow1 : c ^ (α - 1 - 1) * c ^ 2 = c ^ α := by
    have h2 : c ^ (2 : ℝ) = c ^ 2 := Real.rpow_two c
    rw [← h2, ← Real.rpow_add hc_pos]
    congr 1
    ring
  have hpow2 : c ^ (α - 1) * c = c ^ α := by
    rw [← Real.rpow_add_one hc_ne, sub_add_cancel]
  have hexp_b : α - 1 - 1 = b / γ := by
    dsimp only [α, γ]
    rw [leftonGamma_def]
    field_simp [hb1_0]
    ring
  have hcoeff_b : A * ((α - 1) * γ) = -(A * (1 - b) / 2) := by
    have h1 : (α - 1) * γ = α * γ - γ := by ring
    rw [h1, hαγ]
    dsimp only [γ]
    rw [leftonGamma_def]
    ring
  rw [momentumDensity_def, hev1, hd2.deriv, leftonVelocity_def, leftonMomentum_def]
  change A * c ^ α -
    ((-A * ((α - 1) * γ * c ^ (α - 1 - 1) * s)) * s + (-A * c ^ (α - 1)) * (c * γ)) =
    A * (1 - b) / 2 * c ^ (b / γ)
  have hstep :
      (-A * ((α - 1) * γ * c ^ (α - 1 - 1) * s)) * s + (-A * c ^ (α - 1)) * (c * γ) =
      -A * ((α - 1) * γ) * (c ^ (α - 1 - 1) * s ^ 2) - A * γ * (c ^ (α - 1) * c) := by ring
  rw [hstep, hsinh_sq]
  have hstep2 :
      -A * ((α - 1) * γ) * (c ^ (α - 1 - 1) * (c ^ 2 - 1)) - A * γ * (c ^ (α - 1) * c) =
      -A * (α * γ) * (c ^ (α - 1 - 1) * c ^ 2) + A * γ * (c ^ (α - 1 - 1) * c ^ 2) -
        A * γ * (c ^ (α - 1) * c) + A * ((α - 1) * γ) * c ^ (α - 1 - 1) := by ring
  rw [hstep2, hpow1, hpow2, hαγ, hexp_b, hcoeff_b]
  ring

/-- For $b < -1$, the stationary lefton satisfies the conservation relation $U(z) P(z) + d = 0$
with wave speed $c = 0$ and $d = -A \bigl(\frac{A(1 - b)}{2}\bigr)^{1/b}$. -/
theorem leftonVelocity_mul_leftonProfileP (b A z₀ z : ℝ) :
    leftonVelocity b A z₀ z * leftonProfileP b A z₀ z =
      A * (A * (1 - b) / 2) ^ (1 / b) := by
  have hc_pos : 0 < Real.cosh (leftonGamma b * (z - z₀)) := Real.cosh_pos _
  rw [leftonVelocity_def, leftonProfileP_def]
  calc
    A * Real.cosh (leftonGamma b * (z - z₀)) ^ (-(1 / leftonGamma b)) *
        ((A * (1 - b) / 2) ^ (1 / b) *
          Real.cosh (leftonGamma b * (z - z₀)) ^ (1 / leftonGamma b))
        = A * (A * (1 - b) / 2) ^ (1 / b) *
            (Real.cosh (leftonGamma b * (z - z₀)) ^ (-(1 / leftonGamma b)) *
              Real.cosh (leftonGamma b * (z - z₀)) ^ (1 / leftonGamma b)) := by ring
    _ = A * (A * (1 - b) / 2) ^ (1 / b) *
          Real.cosh (leftonGamma b * (z - z₀)) ^ (-(1 / leftonGamma b) + 1 / leftonGamma b) := by
          rw [← Real.rpow_add hc_pos]
    _ = A * (A * (1 - b) / 2) ^ (1 / b) := by
          rw [neg_add_cancel, Real.rpow_zero, mul_one]

/-- **First-order quadrature for the stationary lefton (, line 466)**: for
$b < -1$ and $A > 0$, the lefton density $P(z)$ satisfies $P_z(z)^2 = F(P(z))$ with $c = 0$,
$e = 0$, and $d = -A \bigl(\frac{A(1 - b)}{2}\bigr)^{1/b}$. -/
theorem deriv_leftonProfileP_sq_eq_travellingWavePolyF {b A z₀ : ℝ} (hb : b < -1) (hA : 0 < A)
    (z : ℝ) :
    let d := -(A * (A * (1 - b) / 2) ^ (1 / b))
    (deriv (leftonProfileP b A z₀) z) ^ 2 =
      travellingWavePolyF b 0 d 0 (leftonProfileP b A z₀ z) := by
  intro d
  set γ := leftonGamma b
  set K := (A * (1 - b) / 2) ^ (1 / b)
  set c := Real.cosh (γ * (z - z₀))
  set s := Real.sinh (γ * (z - z₀))
  have hb0 : b ≠ 0 := by linarith
  have hb1 : b - 1 ≠ 0 := by linarith
  have hb1_0 : b + 1 ≠ 0 := by linarith
  have hγ : γ ≠ 0 := (leftonGamma_pos hb).ne'
  have hc_pos : 0 < c := Real.cosh_pos _
  have hbase_pos : 0 < A * (1 - b) / 2 := by
    have : 0 < 1 - b := by linarith
    positivity
  have hK_pos : 0 < K := Real.rpow_pos_of_pos hbase_pos _
  have hK_ne : K ≠ 0 := hK_pos.ne'
  have hd_eq : d = -A * K := by
    dsimp only [d, K]
    ring
  have hd_ne : d ≠ 0 := by
    rw [hd_eq]
    exact mul_ne_zero (neg_ne_zero.mpr hA.ne') hK_ne
  have hKb : K ^ b = A * (1 - b) / 2 := by
    dsimp only [K]
    rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hb0, Real.rpow_one]
  have hd_mul : d * (b - 1) = 2 * K ^ (b + 1) := by
    rw [hd_eq, Real.rpow_add_one hK_ne, hKb]
    ring
  have hdP : HasDerivAt (leftonProfileP b A z₀)
      (K * c ^ (1 / γ - 1) * s) z := by
    unfold leftonProfileP
    refine ((hasDerivAt_cosh_rpow (γ := γ) (α := 1 / γ) (z₀ := z₀) (z := z)).const_mul
      K).congr_deriv ?_
    have h1 : (1 / γ) * γ = 1 := one_div_mul_cancel hγ
    calc
      K * ((1 / γ) * γ * c ^ (1 / γ - 1) * s) = K * ((1 / γ) * γ) * c ^ (1 / γ - 1) * s := by ring
      _ = K * c ^ (1 / γ - 1) * s := by rw [h1, mul_one]
  have hsinh_sq : s ^ 2 = c ^ 2 - 1 := by
    have h := Real.cosh_sq_sub_sinh_sq (γ * (z - z₀))
    dsimp only [c, s]
    linarith
  have hP_sq : (leftonProfileP b A z₀ z) ^ 2 = K ^ 2 * c ^ (2 / γ) := by
    rw [leftonProfileP_def]
    change (K * c ^ (1 / γ)) ^ 2 = K ^ 2 * c ^ (2 / γ)
    have hc2 : (c ^ (1 / γ)) ^ 2 = c ^ (2 / γ) := by
      rw [← Real.rpow_two (c ^ (1 / γ)), ← Real.rpow_mul hc_pos.le]
      congr 1
      ring
    calc
      (K * c ^ (1 / γ)) ^ 2 = K ^ 2 * (c ^ (1 / γ)) ^ 2 := by ring
      _ = K ^ 2 * c ^ (2 / γ) := by rw [hc2]
  have hdP_sq : (deriv (leftonProfileP b A z₀) z) ^ 2 =
      K ^ 2 * c ^ (2 / γ) - K ^ 2 * c ^ (2 / γ - 2) := by
    rw [hdP.deriv]
    have hc2 : (c ^ (1 / γ - 1)) ^ 2 = c ^ (2 / γ - 2) := by
      rw [← Real.rpow_two (c ^ (1 / γ - 1)), ← Real.rpow_mul hc_pos.le]
      congr 1
      ring
    have hc_prod : c ^ (2 / γ - 2) * c ^ 2 = c ^ (2 / γ) := by
      rw [← Real.rpow_two c, ← Real.rpow_add hc_pos]
      congr 1
      ring
    calc
      (K * c ^ (1 / γ - 1) * s) ^ 2 = K ^ 2 * (c ^ (1 / γ - 1)) ^ 2 * s ^ 2 := by ring
      _ = K ^ 2 * c ^ (2 / γ - 2) * (c ^ 2 - 1) := by rw [hc2, hsinh_sq]
      _ = K ^ 2 * (c ^ (2 / γ - 2) * c ^ 2) - K ^ 2 * c ^ (2 / γ - 2) := by ring
      _ = K ^ 2 * c ^ (2 / γ) - K ^ 2 * c ^ (2 / γ - 2) := by rw [hc_prod]
  have hPb3 : (leftonProfileP b A z₀ z) ^ (b + 3) = K ^ (b + 3) * c ^ (2 / γ - 2) := by
    rw [leftonProfileP_def]
    change (K * c ^ (1 / γ)) ^ (b + 3) = K ^ (b + 3) * c ^ (2 / γ - 2)
    rw [Real.mul_rpow hK_pos.le (Real.rpow_pos_of_pos hc_pos _).le, ← Real.rpow_mul hc_pos.le]
    congr 2
    dsimp only [γ]
    rw [leftonGamma_def]
    field_simp [hb1_0]
    ring
  rw [hdP_sq, travellingWavePolyF_def, hP_sq, hPb3, hd_mul]
  have hK_split : K ^ (b + 3) = K ^ (b + 1) * K ^ 2 := by
    rw [← Real.rpow_two K, ← Real.rpow_add hK_pos]
    congr 1
    ring
  have hKb1_ne : K ^ (b + 1) ≠ 0 := (Real.rpow_pos_of_pos hK_pos (b + 1)).ne'
  rw [hK_split]
  field_simp [hd_ne, hKb1_ne]
  ring

/-- **Velocity ODE for the stationary lefton (, eq. 2.5)**: for $b < -1$ and
$A > 0$, `leftonVelocity b A z₀` and `leftonProfileP b A z₀` satisfy
$U_{zz} - U + P^b = 0$. -/
theorem leftonVelocity_travellingWaveVelocityODE_eq_zero {b A z₀ : ℝ} (hb : b < -1) (hA : 0 < A)
    (z : ℝ) :
    travellingWaveVelocityODE b (leftonVelocity b A z₀) (leftonProfileP b A z₀) z = 0 := by
  have hm := momentumDensity_leftonVelocity_eq (A := A) (z₀ := z₀) hb z
  have hp := leftonProfileP_rpow_b_eq_leftonMomentum (z₀ := z₀) hb hA z
  rw [momentumDensity_def] at hm
  rw [travellingWaveVelocityODE_def]
  linarith

private lemma differentiableAt_leftonVelocity (b A z₀ z : ℝ) (hb : b < -1) :
    DifferentiableAt ℝ (leftonVelocity b A z₀) z ∧
      DifferentiableAt ℝ (deriv (leftonVelocity b A z₀)) z := by
  set γ := leftonGamma b
  set α := -(1 / γ)
  have hγ : γ ≠ 0 := (leftonGamma_pos hb).ne'
  have hαγ : α * γ = -1 := by
    dsimp only [α]
    field_simp [hγ]
  have hd1 : ∀ y : ℝ, HasDerivAt (leftonVelocity b A z₀)
      (-A * (Real.cosh (γ * (y - z₀))) ^ (α - 1) * Real.sinh (γ * (y - z₀))) y := by
    intro y
    rw [show leftonVelocity b A z₀ = fun w ↦ A * (Real.cosh (γ * (w - z₀))) ^ α from
      funext (leftonVelocity_def b A z₀)]
    refine ((hasDerivAt_cosh_rpow (γ := γ) (α := α) (z₀ := z₀) (z := y)).const_mul A).congr_deriv
      ?_
    calc
      A * (α * γ * Real.cosh (γ * (y - z₀)) ^ (α - 1) * Real.sinh (γ * (y - z₀)))
          = A * (α * γ) * Real.cosh (γ * (y - z₀)) ^ (α - 1) * Real.sinh (γ * (y - z₀)) := by ring
      _ = -A * Real.cosh (γ * (y - z₀)) ^ (α - 1) * Real.sinh (γ * (y - z₀)) := by
          rw [hαγ]; ring
  have hev1 : deriv (leftonVelocity b A z₀) =
      fun y ↦ -A * (Real.cosh (γ * (y - z₀))) ^ (α - 1) * Real.sinh (γ * (y - z₀)) :=
    funext fun y ↦ (hd1 y).deriv
  have hsinh : DifferentiableAt ℝ (fun y ↦ Real.sinh (γ * (y - z₀))) z := by
    have harg : HasDerivAt (fun y ↦ γ * (y - z₀)) γ z :=
      (((hasDerivAt_id' z).sub_const z₀).const_mul γ).congr_deriv (mul_one γ)
    exact ((Real.hasDerivAt_sinh (γ * (z - z₀))).comp z harg).differentiableAt
  refine ⟨(hd1 z).differentiableAt, ?_⟩
  rw [hev1]
  exact ((hasDerivAt_cosh_rpow (γ := γ) (α := α - 1) (z₀ := z₀) (z := z)).differentiableAt.const_mul
    (-A)).mul hsinh

private lemma differentiableAt_leftonProfileP (b A z₀ z : ℝ) :
    DifferentiableAt ℝ (leftonProfileP b A z₀) z := by
  rw [show leftonProfileP b A z₀ = fun w ↦ (A * (1 - b) / 2) ^ (1 / b) *
      (Real.cosh (leftonGamma b * (w - z₀))) ^ (1 / leftonGamma b) from
    funext (leftonProfileP_def b A z₀)]
  exact (hasDerivAt_cosh_rpow (γ := leftonGamma b) (α := 1 / leftonGamma b) (z₀ := z₀)
    (z := z)).differentiableAt.const_mul _

private lemma differentiableAt_leftonMomentum (b A z₀ z : ℝ) :
    DifferentiableAt ℝ (leftonMomentum b A z₀) z := by
  rw [show leftonMomentum b A z₀ = fun w ↦ A * (1 - b) / 2 *
      (Real.cosh (leftonGamma b * (w - z₀))) ^ (b / leftonGamma b) from
    funext (leftonMomentum_def b A z₀)]
  exact (hasDerivAt_cosh_rpow (γ := leftonGamma b) (α := b / leftonGamma b) (z₀ := z₀)
    (z := z)).differentiableAt.const_mul _

/-- **Stationary lefton PDE solution (, eq. 2.5)**: for $b < -1$ and $A > 0$,
the stationary ($c = 0$) travelling wave $(u, m)$ given by `leftonVelocity b A z₀` and
`leftonMomentum b A z₀` is a global solution to both the momentum density PDE (\ref{meq}) and the
dispersionless $b$-family PDE (\ref{bfam}). -/
theorem leftonVelocity_isBFamilySol {b A z₀ : ℝ} (hb : b < -1) (hA : 0 < A) :
    IsMomentumDensitySol b (travellingWaveField 0 (leftonVelocity b A z₀))
        (travellingWaveField 0 (leftonMomentum b A z₀)) ∧
      IsBFamilySol b (travellingWaveField 0 (leftonVelocity b A z₀)) := by
  set U := leftonVelocity b A z₀
  set M := leftonMomentum b A z₀
  set P := leftonProfileP b A z₀
  set u := travellingWaveField 0 U
  set m := travellingWaveField 0 M
  have hb0 : b ≠ 0 := by linarith
  have hu_eq : ∀ x t : ℝ, u x t = U x := fun x t ↦ by simp [u, travellingWaveField_apply]
  have hm_eq : ∀ x t : ℝ, m x t = M x := fun x t ↦ by simp [m, travellingWaveField_apply]
  have hu_fn : ∀ t : ℝ, (fun y ↦ u y t) = U := fun t ↦ funext fun y ↦ hu_eq y t
  have hm_fn : ∀ t : ℝ, (fun y ↦ m y t) = M := fun t ↦ funext fun y ↦ hm_eq y t
  have hU_diff := fun z ↦ (differentiableAt_leftonVelocity b A z₀ z hb).1
  have hdU_diff := fun z ↦ (differentiableAt_leftonVelocity b A z₀ z hb).2
  have hddU_diff : ∀ z : ℝ, DifferentiableAt ℝ (deriv (deriv U)) z := fun z ↦ by
    have heq : deriv (deriv U) = fun w ↦ U w - M w := funext fun w ↦ by
      have h := momentumDensity_leftonVelocity_eq (A := A) (z₀ := z₀) hb w
      rw [momentumDensity_def] at h
      linarith
    rw [heq]
    exact (hU_diff z).sub (differentiableAt_leftonMomentum b A z₀ z)
  have hm_spacetime : m = spacetimeMomentum u := by
    ext x t
    rw [hm_eq x t, show spacetimeMomentum u x t = momentumDensity (fun y ↦ u y t) x from rfl,
      hu_fn t, momentumDensity_leftonVelocity_eq (A := A) (z₀ := z₀) hb x]
  have hut : ∀ x t : ℝ, DifferentiableAt ℝ (u x) t := fun x _ ↦
    (differentiableAt_const (U x)).congr_of_eventuallyEq (Eventually.of_forall (hu_eq x))
  have hux : ∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ u y t) x :=
    fun x t ↦ by rw [hu_fn t]; exact hU_diff x
  have huxx : ∀ x t : ℝ, DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x :=
    fun x t ↦ by rw [hu_fn t]; exact hdU_diff x
  have huxxx : ∀ x t : ℝ, DifferentiableAt ℝ (deriv (deriv (fun y ↦ u y t))) x :=
    fun x t ↦ by rw [hu_fn t]; exact hddU_diff x
  have huxxt : ∀ x t : ℝ,
      DifferentiableAt ℝ (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t :=
    fun x _ ↦ by simp_rw [hu_fn]; exact differentiableAt_const _
  have hm_p : m = travellingWaveField 0 (fun z ↦ (P z) ^ b) := by
    ext x t
    simp only [hm_eq x t, travellingWaveField_apply, zero_mul, sub_zero]
    exact (leftonProfileP_rpow_b_eq_leftonMomentum (z₀ := z₀) hb hA x).symm
  have hmom_sol : IsMomentumDensitySol b u m := by
    refine ⟨fun x t ↦ ⟨hux x t, huxx x t, by rw [hm_spacetime]⟩, fun x t ↦ ?_⟩
    have hmt : DifferentiableAt ℝ (m x) t :=
      (differentiableAt_const (M x)).congr_of_eventuallyEq (Eventually.of_forall (hm_eq x))
    have hmx : DifferentiableAt ℝ (fun y ↦ m y t) x :=
      by rw [hm_fn t]; exact differentiableAt_leftonMomentum b A z₀ x
    refine ⟨hmt, hmx, ?_⟩
    rw [hm_p]
    refine (travellingWave_momentum_iff_conservation_deriv hb0 U P x t
      (leftonProfileP_pos hb hA (x - 0 * t)) (hU_diff _)
      (differentiableAt_leftonProfileP b A z₀ _)).mpr ?_
    have hconst : (fun z ↦ (U z - 0) * P z) = fun _ ↦ A * (A * (1 - b) / 2) ^ (1 / b) :=
      funext fun z ↦ by rw [sub_zero]; exact leftonVelocity_mul_leftonProfileP b A z₀ z
    rw [hconst, deriv_const]
  refine ⟨hmom_sol, ?_⟩
  rw [hm_spacetime] at hmom_sol
  exact (isMomentumDensitySol_iff_isBFamilySol b u hut huxxt hux huxx huxxx).mp hmom_sol

private lemma tendsto_cosh_atTop : Tendsto Real.cosh atTop atTop := by
  refine tendsto_atTop_mono (fun x ↦ ?_) (Real.tendsto_exp_atTop.atTop_div_const zero_lt_two)
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-x)]

private lemma tendsto_cosh_atBot : Tendsto Real.cosh atBot atTop := by
  have hneg : Tendsto (fun x : ℝ ↦ Real.cosh (-x)) atBot atTop :=
    tendsto_cosh_atTop.comp tendsto_neg_atBot_atTop
  simpa [Real.cosh_neg] using hneg

private lemma tendsto_leftonVelocity_of_tendsto_cosh {b A z₀ : ℝ} {l : Filter ℝ}
    (hb : b < -1)
    (hcosh : Tendsto (fun z : ℝ ↦ Real.cosh (leftonGamma b * (z - z₀))) l atTop) :
    Tendsto (leftonVelocity b A z₀) l (𝓝 0) := by
  have hγ : 0 < leftonGamma b := leftonGamma_pos hb
  have hrpow := (tendsto_rpow_atTop (one_div_pos.mpr hγ)).comp hcosh
  have hinv : Tendsto
      (fun z : ℝ ↦ (Real.cosh (leftonGamma b * (z - z₀))) ^ (-(1 / leftonGamma b))) l (𝓝 0) := by
    rw [show (fun z ↦ (Real.cosh (leftonGamma b * (z - z₀))) ^ (-(1 / leftonGamma b))) =
        fun z ↦ ((Real.cosh (leftonGamma b * (z - z₀))) ^ (1 / leftonGamma b))⁻¹ from
      funext fun z ↦ Real.rpow_neg (Real.cosh_pos _).le _]
    exact tendsto_inv_atTop_zero.comp hrpow
  rw [show leftonVelocity b A z₀ =
      fun z ↦ A * (Real.cosh (leftonGamma b * (z - z₀))) ^ (-(1 / leftonGamma b)) from
    funext (leftonVelocity_def b A z₀), ← mul_zero A]
  exact hinv.const_mul A

/-- **Asymptotic decay of the lefton velocity as $z \to +\infty$ (, line 459)**:
for $b < -1$, `leftonVelocity b A z₀ z` tends to $0$ as $z \to +\infty$. -/
theorem tendsto_leftonVelocity_atTop {b A z₀ : ℝ} (hb : b < -1) :
    Tendsto (leftonVelocity b A z₀) atTop (𝓝 0) :=
  tendsto_leftonVelocity_of_tendsto_cosh hb
    (tendsto_cosh_atTop.comp
      ((tendsto_atTop_add_const_right atTop (-z₀) tendsto_id).const_mul_atTop
        (leftonGamma_pos hb)))

/-- **Asymptotic decay of the lefton velocity as $z \to -\infty$ (, line 459)**:
for $b < -1$, `leftonVelocity b A z₀ z` tends to $0$ as $z \to -\infty$. -/
theorem tendsto_leftonVelocity_atBot {b A z₀ : ℝ} (hb : b < -1) :
    Tendsto (leftonVelocity b A z₀) atBot (𝓝 0) :=
  tendsto_leftonVelocity_of_tendsto_cosh hb
    (tendsto_cosh_atBot.comp
      ((tendsto_atBot_add_const_right atBot (-z₀) tendsto_id).const_mul_atBot
        (leftonGamma_pos hb)))

/-- **Divergence of the lefton density as $z \to +\infty$ (, line 459)**:
for $b < -1$ and $A > 0$, `leftonProfileP b A z₀ z` tends to $+\infty$ as $z \to +\infty$. -/
theorem tendsto_leftonProfileP_atTop {b A z₀ : ℝ} (hb : b < -1) (hA : 0 < A) :
    Tendsto (leftonProfileP b A z₀) atTop atTop := by
  have hγ : 0 < leftonGamma b := leftonGamma_pos hb
  have hK_pos : 0 < (A * (1 - b) / 2) ^ (1 / b) := by
    have : 0 < 1 - b := by linarith
    exact Real.rpow_pos_of_pos (by positivity) _
  have hcosh := tendsto_cosh_atTop.comp
    ((tendsto_atTop_add_const_right atTop (-z₀) tendsto_id).const_mul_atTop hγ)
  have hrpow := (tendsto_rpow_atTop (one_div_pos.mpr hγ)).comp hcosh
  rw [show leftonProfileP b A z₀ = fun z ↦ (A * (1 - b) / 2) ^ (1 / b) *
      (Real.cosh (leftonGamma b * (z - z₀))) ^ (1 / leftonGamma b) from
    funext (leftonProfileP_def b A z₀)]
  exact hrpow.const_mul_atTop hK_pos

/-! ### 2.4 Reduced Lagrangians and Legendre Hamiltonian -/

/-- The full travelling-wave reduced potential Lagrangian
$L = -\frac{1}{2}\left(c - \frac{d}{\phi_z}\right)\big((\log \phi_z)_{zz} + 1\big) -
\frac{\phi_z^b}{b - 1}$ (`main.tex`, line 473). -/
def reducedFullLagrangian (b c d : ℝ) (φ : ℝ → ℝ) (z : ℝ) : ℝ :=
  -(1 / 2) * (c - d / deriv φ z) * (deriv (deriv (fun y ↦ Real.log (deriv φ y))) z + 1) -
    (deriv φ z) ^ b / (b - 1)

/-- Definitional formula for `reducedFullLagrangian`. -/
theorem reducedFullLagrangian_def (b c d : ℝ) (φ : ℝ → ℝ) (z : ℝ) :
    reducedFullLagrangian b c d φ z =
      -(1 / 2) * (c - d / deriv φ z) * (deriv (deriv (fun y ↦ Real.log (deriv φ y))) z + 1) -
        (deriv φ z) ^ b / (b - 1) := by rfl

/-- The reduced potential Lagrangian
$\bar{L} = \frac{d}{2 \phi_z}\bigl((\log \phi_z)_{zz} + 1\bigr) - \frac{\phi_z^b}{b - 1}$
(, eq. 2.6). -/
def reducedPotentialLagrangian (b d : ℝ) (φ : ℝ → ℝ) (z : ℝ) : ℝ :=
  let φz := deriv φ
  (d / (2 * φz z)) * (deriv (deriv (fun y ↦ Real.log (φz y))) z + 1) -
    (φz z) ^ b / (b - 1)

/-- Definitional formula for `reducedPotentialLagrangian`. -/
theorem reducedPotentialLagrangian_def (b d : ℝ) (φ : ℝ → ℝ) (z : ℝ) :
    reducedPotentialLagrangian b d φ z =
      (d / (2 * deriv φ z)) * (deriv (deriv (fun y ↦ Real.log (deriv φ y))) z + 1) -
        (deriv φ z) ^ b / (b - 1) := by rfl

/-- **Constant plus total-derivative equivalence of $L$ and $\bar{L}$ (`main.tex`,
lines 473–476)**: when $\phi_z(z) \ne 0$ and $\phi_z$ is twice differentiable near $z$,
$L - \bar{L} + \frac{c}{2} =
\frac{\mathrm{d}}{\mathrm{d}z}\big(-\frac{c}{2}(\log \phi_z)_z\big)$. -/
theorem reducedFullLagrangian_sub_reducedPotentialLagrangian (b c d : ℝ) (φ : ℝ → ℝ) (z : ℝ)
    (hP_ne : deriv φ z ≠ 0)
    (hP_diff : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ (deriv φ) y)
    (hdP_diff : DifferentiableAt ℝ (deriv (deriv φ)) z) :
    HasDerivAt (fun y ↦ -(c / 2) * deriv (fun w ↦ Real.log (deriv φ w)) y)
      (reducedFullLagrangian b c d φ z - reducedPotentialLagrangian b d φ z + c / 2) z := by
  set P := deriv φ
  have hlog_ev : deriv (fun w ↦ Real.log (P w)) =ᶠ[𝓝 z] fun y ↦ deriv P y / P y := by
    filter_upwards [hP_diff, (hP_diff.self_of_nhds.continuousAt.eventually
      (isOpen_ne.mem_nhds hP_ne))] with y hy_diff hy_ne
    exact (hy_diff.hasDerivAt.log hy_ne).deriv
  have hd_log : DifferentiableAt ℝ (deriv (fun w ↦ Real.log (P w))) z :=
    (hdP_diff.div hP_diff.self_of_nhds hP_ne).congr_of_eventuallyEq hlog_ev
  refine (hd_log.hasDerivAt.const_mul (-(c / 2))).congr_deriv ?_
  rw [reducedFullLagrangian_def, reducedPotentialLagrangian_def]
  change -(c / 2) * deriv (deriv (fun y ↦ Real.log (P y))) z =
    -(1 / 2) * (c - d / P z) * (deriv (deriv (fun y ↦ Real.log (P y))) z + 1) -
      (P z) ^ b / (b - 1) -
      ((d / (2 * P z)) * (deriv (deriv (fun y ↦ Real.log (P y))) z + 1) -
        (P z) ^ b / (b - 1)) + c / 2
  field_simp [hP_ne]
  ring

/-- The equivalent first-order profile Lagrangian
$\hat{L} = \frac{d}{2}\Bigl(\frac{P_z^2}{P^3} + \frac{1}{P}\Bigr) - \frac{P^b}{b - 1} + C P$
(, eq. 2.7). -/
def reducedProfileLagrangian (b d C : ℝ) (P : ℝ → ℝ) (z : ℝ) : ℝ :=
  (d / 2) * ((deriv P z) ^ 2 / (P z) ^ 3 + 1 / P z) - (P z) ^ b / (b - 1) + C * P z

/-- Definitional formula for `reducedProfileLagrangian`. -/
theorem reducedProfileLagrangian_def (b d C : ℝ) (P : ℝ → ℝ) (z : ℝ) :
    reducedProfileLagrangian b d C P z =
      (d / 2) * ((deriv P z) ^ 2 / (P z) ^ 3 + 1 / P z) - (P z) ^ b / (b - 1) + C * P z := by rfl

/-- **Total-derivative equivalence of $\bar{L}$ and $\hat{L}$**:
with $P = \phi_z > 0$, $(\bar{L} + C P) - \hat{L} = \frac{d}{2}\frac{\mathrm{d}}{\mathrm{d}z}
\bigl(\frac{P_z}{P^2}\bigr)$. -/
theorem reducedProfileLagrangian_diff_total_deriv (b d C : ℝ) (φ : ℝ → ℝ) (z : ℝ)
    (hP_pos : 0 < deriv φ z)
    (hP_diff : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ (deriv φ) y)
    (hdP_diff : DifferentiableAt ℝ (deriv (deriv φ)) z) :
    HasDerivAt (fun y ↦ (d / 2) * (deriv (deriv φ) y / (deriv φ y) ^ 2))
      (reducedPotentialLagrangian b d φ z + C * deriv φ z -
        reducedProfileLagrangian b d C (deriv φ) z) z := by
  set P := deriv φ
  have hPz : P z ≠ 0 := hP_pos.ne'
  have hlog_ev : deriv (fun y ↦ Real.log (P y)) =ᶠ[𝓝 z] fun y ↦ deriv P y / P y := by
    filter_upwards [hP_diff, (hP_diff.self_of_nhds.continuousAt.eventually
      (isOpen_ne.mem_nhds hPz))] with y hy_diff hy_ne
    exact (hy_diff.hasDerivAt.log hy_ne).deriv
  have hlog2 : deriv (deriv (fun y ↦ Real.log (P y))) z =
      (deriv (deriv P) z * P z - (deriv P z) ^ 2) / (P z) ^ 2 := by
    rw [hlog_ev.deriv_eq]
    have hd : HasDerivAt (fun y ↦ deriv P y / P y)
        ((deriv (deriv P) z * P z - deriv P z * deriv P z) / (P z) ^ 2) z :=
      hdP_diff.hasDerivAt.fun_div hP_diff.self_of_nhds.hasDerivAt hPz
    rw [hd.deriv]
    ring
  have htot : HasDerivAt (fun y ↦ (d / 2) * (deriv P y / (P y) ^ 2))
      ((d / 2) * ((deriv (deriv P) z * (P z) ^ 2 - deriv P z * (2 * P z * deriv P z)) /
        (P z) ^ 4)) z := by
    have hden : HasDerivAt (fun y ↦ (P y) ^ 2) (2 * P z * deriv P z) z :=
      (hP_diff.self_of_nhds.hasDerivAt.pow 2).congr_deriv (by ring)
    refine ((hdP_diff.hasDerivAt.fun_div hden (pow_ne_zero 2 hPz)).const_mul (d / 2)).congr_deriv ?_
    ring
  refine htot.congr_deriv ?_
  rw [reducedPotentialLagrangian_def, reducedProfileLagrangian_def]
  change (d / 2) * ((deriv (deriv P) z * (P z) ^ 2 - deriv P z * (2 * P z * deriv P z)) /
      (P z) ^ 4) =
    (d / (2 * P z)) * (deriv (deriv (fun y ↦ Real.log (P y))) z + 1) -
      (P z) ^ b / (b - 1) + C * P z -
      ((d / 2) * ((deriv P z) ^ 2 / (P z) ^ 3 + 1 / P z) - (P z) ^ b / (b - 1) + C * P z)
  rw [hlog2]
  field_simp [hPz]
  ring

/-- The conjugate momentum $\pi = \frac{\partial \hat{L}}{\partial P_z} = \frac{d P_z}{P^3}$
associated with the reduced profile Lagrangian $\hat{L}$ (, line 501). -/
def reducedProfileMomentum (d P Pz : ℝ) : ℝ :=
  d * Pz / P ^ 3

/-- Definitional formula for `reducedProfileMomentum`. -/
theorem reducedProfileMomentum_def (d P Pz : ℝ) :
    reducedProfileMomentum d P Pz = d * Pz / P ^ 3 := by rfl

/-- The Legendre Hamiltonian $h = \pi P_z - \hat{L}$ associated with $\hat{L}$
(, line 501). -/
def reducedProfileHamiltonian (b d C P Pz : ℝ) : ℝ :=
  reducedProfileMomentum d P Pz * Pz -
    ((d / 2) * (Pz ^ 2 / P ^ 3 + 1 / P) - P ^ b / (b - 1) + C * P)

/-- Definitional formula for `reducedProfileHamiltonian`. -/
theorem reducedProfileHamiltonian_def (b d C P Pz : ℝ) :
    reducedProfileHamiltonian b d C P Pz =
      reducedProfileMomentum d P Pz * Pz -
        ((d / 2) * (Pz ^ 2 / P ^ 3 + 1 / P) - P ^ b / (b - 1) + C * P) := by rfl

/-- Explicit expansion $h = \frac{d}{2}\Bigl(\frac{P_z^2}{P^3} - \frac{1}{P}\Bigr) +
\frac{P^b}{b - 1} - C P$ of the reduced Hamiltonian (line 505). -/
theorem reducedProfileHamiltonian_eq (b d C P Pz : ℝ) :
    reducedProfileHamiltonian b d C P Pz =
      (d / 2) * (Pz ^ 2 / P ^ 3 - 1 / P) + P ^ b / (b - 1) - C * P := by
  rw [reducedProfileHamiltonian_def, reducedProfileMomentum_def]
  ring

/-- **Hamiltonian energy level equivalence (line 507)**: for $b \ne 1$, $d \ne 0$, and $P \ne 0$,
the energy level $h = -c$ reproduces $P_z^2 = F(P)$ with $e = 2 C / d$. -/
theorem reducedProfileHamiltonian_eq_neg_c_iff {b c d C P Pz : ℝ}
    (hb : b ≠ 1) (hd : d ≠ 0) (hP : P ≠ 0) :
    reducedProfileHamiltonian b d C P Pz = -c ↔
      Pz ^ 2 = travellingWavePolyF b c d (2 * C / d) P := by
  have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb
  have hrpow : P ^ (b + 3) = P ^ b * P ^ 3 := by
    have h1 : P ^ (b + (3 : ℕ)) = P ^ b * P ^ (3 : ℕ) := Real.rpow_add_natCast hP b 3
    simpa using h1
  rw [reducedProfileHamiltonian_eq, travellingWavePolyF_def, hrpow]
  constructor
  · intro hh
    have hmul : (2 * P ^ 3 / d) *
        ((d / 2) * (Pz ^ 2 / P ^ 3 - 1 / P) + P ^ b / (b - 1) - C * P) =
        (2 * P ^ 3 / d) * (-c) := congrArg (fun x ↦ (2 * P ^ 3 / d) * x) hh
    have hsimp : Pz ^ 2 - P ^ 2 + 2 * (P ^ b * P ^ 3) / (d * (b - 1)) - 2 * C / d * P ^ 4 =
        -2 * c * d⁻¹ * P ^ 3 := by
      calc
        Pz ^ 2 - P ^ 2 + 2 * (P ^ b * P ^ 3) / (d * (b - 1)) - 2 * C / d * P ^ 4
            = (2 * P ^ 3 / d) * ((d / 2) * (Pz ^ 2 / P ^ 3 - 1 / P) +
                P ^ b / (b - 1) - C * P) := by
              field_simp [hb1, hd, hP]
        _ = (2 * P ^ 3 / d) * (-c) := hmul
        _ = -2 * c * d⁻¹ * P ^ 3 := by field_simp [hd]
    linarith
  · intro hPz
    rw [hPz]
    field_simp [hb1, hd, hP]
    ring

/-- Jet-coordinate form of the first-order profile Lagrangian $\hat{L}$ (,
eq. 2.7), taking `(Pz, P, z)` in `ℝ × ℝ × ℝ` for use with `TauCeti.eulerLagrange1D`. -/
def reducedProfileJetLagrangian (b d C : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun (Pz, P, _) ↦ (d / 2) * (Pz ^ 2 / P ^ 3 + 1 / P) - P ^ b / (b - 1) + C * P

/-- Definitional formula for `reducedProfileJetLagrangian`. -/
theorem reducedProfileJetLagrangian_def (b d C : ℝ) (Pz P z : ℝ) :
    reducedProfileJetLagrangian b d C (Pz, P, z) =
      (d / 2) * (Pz ^ 2 / P ^ 3 + 1 / P) - P ^ b / (b - 1) + C * P := by rfl

@[simp, grind =]
theorem reducedProfileJetLagrangian_apply (b d C : ℝ) (Pz P z : ℝ) :
    reducedProfileJetLagrangian b d C (Pz, P, z) =
      (d / 2) * (Pz ^ 2 / P ^ 3 + 1 / P) - P ^ b / (b - 1) + C * P := by rfl

/-- Evaluating `reducedProfileJetLagrangian` on the 1-jet `(deriv P z, P z, z)` reproduces
`reducedProfileLagrangian`. -/
theorem reducedProfileJetLagrangian_eval_eq (b d C : ℝ) (P : ℝ → ℝ) (z : ℝ) :
    reducedProfileJetLagrangian b d C (deriv P z, P z, z) =
      reducedProfileLagrangian b d C P z := by
  rw [reducedProfileJetLagrangian_def, reducedProfileLagrangian_def]

/-- **Euler–Lagrange expression of $\hat{L}$ (, line 496)**: for $b \ne 1$,
$P(z) > 0$, and $P$ twice differentiable at $z$,
`TauCeti.eulerLagrange1D (reducedProfileJetLagrangian b d C) P z` equals
$\frac{d P_{zz}}{P^3} - \frac{3 d P_z^2}{2 P^4} + \frac{d}{2 P^2} +
\frac{b P^{b - 1}}{b - 1} - C$. -/
theorem eulerLagrange1D_reducedProfileJetLagrangian (b d C : ℝ) (hb : b ≠ 1)
    (P : ℝ → ℝ) (z : ℝ)
    (hP_pos : 0 < P z)
    (hP_diff : DifferentiableAt ℝ P z)
    (hdP_diff : DifferentiableAt ℝ (deriv P) z) :
    TauCeti.eulerLagrange1D (reducedProfileJetLagrangian b d C) P z =
      d * deriv (deriv P) z / (P z) ^ 3 -
        (3 / 2 : ℝ) * d * (deriv P z) ^ 2 / (P z) ^ 4 +
        d / (2 * (P z) ^ 2) + b * (P z) ^ (b - 1) / (b - 1) - C := by
  have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb
  have hPz : P z ≠ 0 := hP_pos.ne'
  have hmom_fun :
      TauCeti.lagrangianMomentum (reducedProfileJetLagrangian b d C) P =
        fun y ↦ d * deriv P y / (P y) ^ 3 := by
    ext y
    rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    simp only [reducedProfileJetLagrangian_apply]
    have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * deriv P y) (deriv P y) :=
      (hasDerivAt_pow 2 (deriv P y)).congr_deriv (by ring)
    exact (((((hsq.div_const ((P y) ^ 3)).add_const (1 / P y)).const_mul (d / 2)).sub_const
      ((P y) ^ b / (b - 1))).add_const (C * P y)).congr_deriv (by ring) |>.deriv
  have hd_mom : HasDerivAt
      (TauCeti.lagrangianMomentum (reducedProfileJetLagrangian b d C) P)
      ((d * deriv (deriv P) z * (P z) ^ 3 -
        d * deriv P z * (3 * (P z) ^ 2 * deriv P z)) / ((P z) ^ 3) ^ 2) z := by
    rw [hmom_fun]
    have hpow3 : HasDerivAt (fun y ↦ (P y) ^ 3) (3 * (P z) ^ 2 * deriv P z) z :=
      (hP_diff.hasDerivAt.pow 3).congr_deriv (by ring)
    exact (hdP_diff.hasDerivAt.const_mul d).fun_div hpow3 (pow_ne_zero 3 hPz)
  have hd_pos : HasDerivAt
      (fun q ↦ reducedProfileJetLagrangian b d C (deriv P z, q, z))
      ((d / 2) * (-((deriv P z) ^ 2 * (3 * (P z) ^ 2)) / ((P z) ^ 3) ^ 2 +
        (-1) / (P z) ^ 2) - b * (P z) ^ (b - 1) / (b - 1) + C) (P z) := by
    simp only [reducedProfileJetLagrangian_apply]
    have hq3 : HasDerivAt (fun q : ℝ ↦ (deriv P z) ^ 2 / q ^ 3)
        (-((deriv P z) ^ 2 * (3 * (P z) ^ 2)) / ((P z) ^ 3) ^ 2) (P z) := by
      have h3 : HasDerivAt (fun q : ℝ ↦ q ^ 3) (3 * (P z) ^ 2) (P z) :=
        (hasDerivAt_pow 3 (P z)).congr_deriv (by ring)
      simpa using (hasDerivAt_const (P z) ((deriv P z) ^ 2)).fun_div h3 (pow_ne_zero 3 hPz)
    have hq1 : HasDerivAt (fun q : ℝ ↦ 1 / q) ((-1) / (P z) ^ 2) (P z) := by
      simpa using (hasDerivAt_const (P z) (1 : ℝ)).fun_div (hasDerivAt_id' (P z)) hPz
    have hqb : HasDerivAt (fun q : ℝ ↦ q ^ b / (b - 1)) (b * (P z) ^ (b - 1) / (b - 1)) (P z) :=
      ((Real.hasDerivAt_rpow_const (p := b) (Or.inl hPz)).div_const (b - 1)).congr_deriv (by ring)
    have hqC : HasDerivAt (fun q : ℝ ↦ C * q) C (P z) := by
      simpa using (hasDerivAt_id' (P z)).const_mul C
    exact (((hq3.add hq1).const_mul (d / 2)).sub hqb).add hqC
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def, hd_mom.deriv, hd_pos.deriv]
  field_simp [hb1, hPz]
  ring

/-- **Inequivalence of the $\hat{L}$ Euler–Lagrange equation and (\ref{trav1}) (`main.tex`,
line 496)**: for $b = 2$, $c = 0$, $d = 1$, $C = 2$, and $P(z) = \mathrm{e}^z$ at $z = 0$,
`TauCeti.eulerLagrange1D (reducedProfileJetLagrangian b d C) P z = 0`, whereas
`travellingWaveSecondOrderODE b c d P z ≠ 0`. -/
theorem eulerLagrange1D_reducedProfileJetLagrangian_ne_secondOrderODE :
    ∃ (b c d C : ℝ) (P : ℝ → ℝ) (z : ℝ),
      b ≠ 1 ∧ d ≠ 0 ∧ (∀ y : ℝ, 0 < P y) ∧ ContDiff ℝ ⊤ P ∧
        TauCeti.eulerLagrange1D (reducedProfileJetLagrangian b d C) P z = 0 ∧
        travellingWaveSecondOrderODE b c d P z ≠ 0 := by
  refine ⟨2, 0, 1, 2, Real.exp, 0, by norm_num, by norm_num, Real.exp_pos,
    Real.contDiff_exp, ?_, ?_⟩
  · have hdexp : DifferentiableAt ℝ (deriv Real.exp) 0 := by
      rw [Real.deriv_exp]; exact Real.differentiableAt_exp
    have hel := eulerLagrange1D_reducedProfileJetLagrangian 2 1 2 (by norm_num) Real.exp 0
      (Real.exp_pos 0) Real.differentiableAt_exp hdexp
    rw [hel, Real.deriv_exp, Real.deriv_exp, Real.exp_zero]
    norm_num
  · rw [travellingWaveSecondOrderODE_def, Real.deriv_exp, Real.deriv_exp, Real.exp_zero]
    norm_num

/-- **Legendre Hamiltonian conservation along solutions of the $\hat{L}$ Euler–Lagrange equation
(`main.tex`, lines 497–502)**: if $b \ne 1$, $P(z) > 0$, $P$ is twice differentiable at $z$,
and $P$ satisfies `TauCeti.eulerLagrange1D (reducedProfileJetLagrangian b d C) P z = 0`, then
$h(P(z), P_z(z))$ has zero derivative at $z$. -/
theorem hasDerivAt_reducedProfileHamiltonian_of_eulerLagrange {b d C : ℝ} (hb : b ≠ 1)
    (P : ℝ → ℝ) (z : ℝ)
    (hP_pos : 0 < P z)
    (hP_diff : DifferentiableAt ℝ P z)
    (hdP_diff : DifferentiableAt ℝ (deriv P) z)
    (hEL : TauCeti.eulerLagrange1D (reducedProfileJetLagrangian b d C) P z = 0) :
    HasDerivAt (fun y ↦ reducedProfileHamiltonian b d C (P y) (deriv P y)) 0 z := by
  have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb
  have hPz : P z ≠ 0 := hP_pos.ne'
  have hfn : (fun y ↦ reducedProfileHamiltonian b d C (P y) (deriv P y)) =
      fun y ↦ (d / 2) * ((deriv P y) ^ 2 / (P y) ^ 3 - 1 / P y) +
        (P y) ^ b / (b - 1) - C * P y :=
    funext fun y ↦ reducedProfileHamiltonian_eq b d C (P y) (deriv P y)
  have hd_num : HasDerivAt (fun y ↦ (deriv P y) ^ 2) (2 * deriv P z * deriv (deriv P) z) z :=
    (hdP_diff.hasDerivAt.pow 2).congr_deriv (by ring)
  have hd_den : HasDerivAt (fun y ↦ (P y) ^ 3) (3 * (P z) ^ 2 * deriv P z) z :=
    (hP_diff.hasDerivAt.pow 3).congr_deriv (by ring)
  have hd_term1 : HasDerivAt (fun y ↦ (deriv P y) ^ 2 / (P y) ^ 3)
      ((2 * deriv P z * deriv (deriv P) z * (P z) ^ 3 -
        (deriv P z) ^ 2 * (3 * (P z) ^ 2 * deriv P z)) / ((P z) ^ 3) ^ 2) z :=
    hd_num.fun_div hd_den (pow_ne_zero 3 hPz)
  have hd_term2 : HasDerivAt (fun y ↦ 1 / P y) (-(deriv P z) / (P z) ^ 2) z := by
    simpa using (hasDerivAt_const z (1 : ℝ)).fun_div hP_diff.hasDerivAt hPz
  have hd_term3 : HasDerivAt (fun y ↦ (P y) ^ b / (b - 1))
      (b * (P z) ^ (b - 1) * deriv P z / (b - 1)) z :=
    ((hP_diff.hasDerivAt.rpow_const (p := b) (Or.inl hPz)).div_const (b - 1)).congr_deriv (by ring)
  have hd_term4 : HasDerivAt (fun y ↦ C * P y) (C * deriv P z) z :=
    hP_diff.hasDerivAt.const_mul C
  have hd_all := (((hd_term1.sub hd_term2).const_mul (d / 2)).add hd_term3).sub hd_term4
  rw [hfn]
  refine hd_all.congr_deriv ?_
  have hel := eulerLagrange1D_reducedProfileJetLagrangian b d C hb P z hP_pos hP_diff hdP_diff
  rw [hEL] at hel
  have hel_mul : deriv P z * (d * deriv (deriv P) z / (P z) ^ 3 -
      (3 / 2 : ℝ) * d * (deriv P z) ^ 2 / (P z) ^ 4 +
      d / (2 * (P z) ^ 2) + b * (P z) ^ (b - 1) / (b - 1) - C) = 0 := by
    rw [← hel, mul_zero]
  rw [← hel_mul]
  field_simp [hb1, hPz]
  ring

end Papers.arxiv_2201_00265

end
