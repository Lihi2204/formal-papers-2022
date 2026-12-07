module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Antonio García, R. Abraham
   Sánchez-Isidro, "$\sqrt{T\bar{T}}$-deformed oscillator inspired by ModMax", arXiv:2209.06296
   (v1), https://arxiv.org/abs/2209.06296. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06296.Basic
public import Papers.arxiv_2209_06296.HamiltonianSymmetries
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
public import TauCeti.Geometry.Symplectic.Hamiltonian.Noether
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Legendre Transform, Noether Charges, and Homogeneous Lagrangian Structure

Formalizes the degree-$1$ homogeneous Lagrangian core in $(\sigma, \rho)$, Riesz gradient
cancellations for $(C_1, C_2)$, the Fréchet derivative and canonical Legendre map of
`deformedLagrangian`, Noether energy and angular momentum conservation via `TauCeti`, and the
nonlinear Legendre inversion relating $(C_1, C_2)$ and $(A, B)$ (`arXiv:2209.06296v2`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_06296.homogLagrangian`, `euler_homogLagrangian`, `gradQCoeffC1`,
  `gradVCoeffC1`, `gradQCoeffC2`, `gradVCoeffC2`: homogeneous core and gradient cancellations.
* `Papers.arxiv_2209_06296.lagrangianPair`, `lagrangianMomentum`, `lagrangianForce`,
  `linearLegendreMap_lagrangianPair`: Fréchet derivatives and canonical Legendre map of $L$.
* `Papers.arxiv_2209_06296.deformedLagrangian_so2Rot`, `deformedHamiltonian_so2Rot`,
  `deformedEnergy_eq_of_eulerLagrange`, `noetherCharge_lagrangianPair_rot90`,
  `hasDerivAt_deformedAngMom_of_eulerLagrange`: `SO(2)` symmetries, time-translation and `SO(2)`
  Noether charges, and Euler–Lagrange conservation.
* `Papers.arxiv_2209_06296.quadMomentum`, `quadMomentum_linear_inv`, `quadLagrangian`,
  `hamiltonianVelocity`, `cotangentVelocity`, `legendreHamiltonian_lagrangianPair`: quadratic
  $(A, B)$ model, linear and nonlinear Legendre inversion, and equivalence with
  `deformedHamiltonian`.

## Source correspondence

* Section 1 (`2209.06296v2.tex:59`): spatial $SO(2)$ invariance of the deformed oscillator.
* Section 2.1 (`2209.06296v2.tex:106-114, 167-177`).
* Section 4 (`2209.06296v2.tex:447-507`).
* Appendix A (`2209.06296v2.tex:852-894, 908-911`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_06296

open scoped RealInnerProductSpace Topology

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)
local notation "Cotangent2" =>
  EuclideanSpace ℝ (Fin 2) × StrongDual ℝ (EuclideanSpace ℝ (Fin 2))

private lemma energy0_eq_dualityCharge (q v : Vec2) : energy0 q v = dualityCharge q v := by
  rw [energy0_apply, dualityCharge_apply]
private lemma angMom0_eq_rotCharge (q v : Vec2) : angMom0 q v = rotCharge q v := by
  rw [angMom0_apply, rotCharge_apply]
private lemma pos_to_phase {q v : Vec2} (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    0 < dualityCharge q v ^ 2 - rotCharge q v ^ 2 := by
  rwa [← energy0_eq_dualityCharge, ← angMom0_eq_rotCharge]

/-! ### Appendix A: Homogeneous Lagrangian core and gradient cancellations -/

/-- Homogeneous bivariate Lagrangian $\bar{L}(\gamma, \sigma, \rho) = \sigma \cosh\gamma +
\sqrt{\sigma^2 - \rho^2} \sinh\gamma$. -/
noncomputable def homogLagrangian (γ σ ρ : ℝ) : ℝ :=
  σ * Real.cosh γ + Real.sqrt (σ ^ 2 - ρ ^ 2) * Real.sinh γ
theorem homogLagrangian_def :
    homogLagrangian = fun γ σ ρ ↦ σ * Real.cosh γ + Real.sqrt (σ ^ 2 - ρ ^ 2) * Real.sinh γ :=
  (rfl)
@[simp] theorem homogLagrangian_apply (γ σ ρ : ℝ) :
    homogLagrangian γ σ ρ = σ * Real.cosh γ + Real.sqrt (σ ^ 2 - ρ ^ 2) * Real.sinh γ := (rfl)

/-- Decomposition $L(\gamma, q, v) = \bar{L}(\gamma, \sigma, \rho) - \|q\|^2 \cosh\gamma$. -/
theorem deformedLagrangian_eq_homogLagrangian (γ : ℝ) (q v : Vec2) :
    deformedLagrangian γ q v =
      homogLagrangian γ (energy0 q v) (angMom0 q v) - ‖q‖ ^ 2 * Real.cosh γ := by
  rw [deformedLagrangian_eq_energy0, homogLagrangian_apply]; ring

/-- Positive degree-$1$ homogeneity of `homogLagrangian` in $(\sigma, \rho)$ for $c \ge 0$. -/
theorem homogLagrangian_smul (γ : ℝ) {c : ℝ} (hc : 0 ≤ c) (σ ρ : ℝ) :
    homogLagrangian γ (c * σ) (c * ρ) = c * homogLagrangian γ σ ρ := by
  rw [homogLagrangian_apply, homogLagrangian_apply]
  have hfac : (c * σ) ^ 2 - (c * ρ) ^ 2 = c ^ 2 * (σ ^ 2 - ρ ^ 2) := by ring
  rw [hfac, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]; ring

/-- Partial derivative of `homogLagrangian` in $\sigma$ on $\sigma^2 - \rho^2 > 0$. -/
theorem hasDerivAt_homogLagrangian_sigma (γ : ℝ) {σ ρ : ℝ} (hpos : 0 < σ ^ 2 - ρ ^ 2) :
    HasDerivAt (fun σ' ↦ homogLagrangian γ σ' ρ)
      (Real.cosh γ + σ * Real.sinh γ / Real.sqrt (σ ^ 2 - ρ ^ 2)) σ := by
  simp only [homogLagrangian_def]
  have hsq : HasDerivAt (fun σ' ↦ σ' ^ 2 - ρ ^ 2) (2 * σ) σ := by
    simpa using (hasDerivAt_pow 2 σ).sub_const (ρ ^ 2)
  have h2 := ((Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp σ hsq).mul_const (Real.sinh γ)
  refine (((hasDerivAt_id σ).mul_const (Real.cosh γ)).add h2).congr_deriv ?_
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]

/-- Partial derivative of `homogLagrangian` in $\rho$ on $\sigma^2 - \rho^2 > 0$. -/
theorem hasDerivAt_homogLagrangian_rho (γ : ℝ) {σ ρ : ℝ} (hpos : 0 < σ ^ 2 - ρ ^ 2) :
    HasDerivAt (fun ρ' ↦ homogLagrangian γ σ ρ')
      (-(ρ * Real.sinh γ / Real.sqrt (σ ^ 2 - ρ ^ 2))) ρ := by
  simp only [homogLagrangian_def]
  have hsq : HasDerivAt (fun ρ' ↦ σ ^ 2 - ρ' ^ 2) (0 - 2 * ρ ^ 1) ρ :=
    (hasDerivAt_const ρ (σ ^ 2)).sub (hasDerivAt_pow 2 ρ)
  have h2 := ((Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp ρ hsq).mul_const (Real.sinh γ)
  refine ((hasDerivAt_const ρ (σ * Real.cosh γ)).add h2).congr_deriv ?_
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]; ring

/-- Identification $C_1 = \partial_\sigma \bar{L}$ on $E_0^2 - J_0^2 > 0$. -/
theorem deriv_homogLagrangian_sigma_eq_coeffC1 (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    deriv (fun σ' ↦ homogLagrangian γ σ' (angMom0 q v)) (energy0 q v) = coeffC1 γ q v := by
  rw [(hasDerivAt_homogLagrangian_sigma γ hpos).deriv, coeffC1_apply]

/-- Identification $C_2 = \partial_\rho \bar{L}$ on $E_0^2 - J_0^2 > 0$. -/
theorem deriv_homogLagrangian_rho_eq_coeffC2 (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    deriv (fun ρ' ↦ homogLagrangian γ (energy0 q v) ρ') (angMom0 q v) = coeffC2 γ q v := by
  rw [(hasDerivAt_homogLagrangian_rho γ hpos).deriv, coeffC2_apply]

/-- Euler's homogeneous function identity for `homogLagrangian` on $\sigma^2 - \rho^2 > 0$. -/
theorem euler_homogLagrangian (γ : ℝ) {σ ρ : ℝ} (hpos : 0 < σ ^ 2 - ρ ^ 2) :
    deriv (fun σ' ↦ homogLagrangian γ σ' ρ) σ * σ +
      deriv (fun ρ' ↦ homogLagrangian γ σ ρ') ρ * ρ = homogLagrangian γ σ ρ := by
  rw [(hasDerivAt_homogLagrangian_sigma γ hpos).deriv,
    (hasDerivAt_homogLagrangian_rho γ hpos).deriv, homogLagrangian_apply]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
  linear_combination -Real.sinh γ * Real.sq_sqrt (le_of_lt hpos)

/-- Decomposition $L = \partial_\sigma \bar{L}\,\sigma + \partial_\rho \bar{L}\,\rho -
\|q\|^2 \cosh\gamma$ on $E_0^2 - J_0^2 > 0$. -/
theorem deformedLagrangian_eq_deriv_homogLagrangian (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    deformedLagrangian γ q v =
      deriv (fun σ' ↦ homogLagrangian γ σ' (angMom0 q v)) (energy0 q v) * energy0 q v +
        deriv (fun ρ' ↦ homogLagrangian γ (energy0 q v) ρ') (angMom0 q v) * angMom0 q v -
        ‖q‖ ^ 2 * Real.cosh γ := by
  rw [deformedLagrangian_eq_homogLagrangian, ← euler_homogLagrangian γ hpos]

/-- Position Riesz gradient of `coeffC1`. -/
noncomputable def gradQCoeffC1 (γ : ℝ) (q v : Vec2) : Vec2 := gradQFreqA (-γ) q v
theorem gradQCoeffC1_def : gradQCoeffC1 = fun γ q v ↦ gradQFreqA (-γ) q v := (rfl)
@[simp] theorem gradQCoeffC1_apply (γ : ℝ) (q v : Vec2) :
    gradQCoeffC1 γ q v =
      -(angMom0 q v * Real.sinh γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) ^ 3) •
        (angMom0 q v • q + energy0 q v • rot90 v) := by
  rw [gradQCoeffC1, gradQFreqA_apply, ← energy0_eq_dualityCharge, ← angMom0_eq_rotCharge,
    Real.sinh_neg, mul_neg, neg_div]

/-- Velocity Riesz gradient of `coeffC1`. -/
noncomputable def gradVCoeffC1 (γ : ℝ) (q v : Vec2) : Vec2 := gradPFreqA (-γ) q v
theorem gradVCoeffC1_def : gradVCoeffC1 = fun γ q v ↦ gradPFreqA (-γ) q v := (rfl)
@[simp] theorem gradVCoeffC1_apply (γ : ℝ) (q v : Vec2) :
    gradVCoeffC1 γ q v =
      -(angMom0 q v * Real.sinh γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) ^ 3) •
        (angMom0 q v • v - energy0 q v • rot90 q) := by
  rw [gradVCoeffC1, gradPFreqA_apply, ← energy0_eq_dualityCharge, ← angMom0_eq_rotCharge,
    Real.sinh_neg, mul_neg, neg_div]

/-- Position Riesz gradient of `coeffC2`. -/
noncomputable def gradQCoeffC2 (γ : ℝ) (q v : Vec2) : Vec2 := gradQFreqB (-γ) q v
theorem gradQCoeffC2_def : gradQCoeffC2 = fun γ q v ↦ gradQFreqB (-γ) q v := (rfl)
@[simp] theorem gradQCoeffC2_apply (γ : ℝ) (q v : Vec2) :
    gradQCoeffC2 γ q v =
      (energy0 q v * Real.sinh γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) ^ 3) •
        (angMom0 q v • q + energy0 q v • rot90 v) := by
  rw [gradQCoeffC2, gradQFreqB_apply, ← energy0_eq_dualityCharge, ← angMom0_eq_rotCharge,
    Real.sinh_neg, mul_neg, neg_div, neg_neg]

/-- Velocity Riesz gradient of `coeffC2`. -/
noncomputable def gradVCoeffC2 (γ : ℝ) (q v : Vec2) : Vec2 := gradPFreqB (-γ) q v
theorem gradVCoeffC2_def : gradVCoeffC2 = fun γ q v ↦ gradPFreqB (-γ) q v := (rfl)
@[simp] theorem gradVCoeffC2_apply (γ : ℝ) (q v : Vec2) :
    gradVCoeffC2 γ q v =
      (energy0 q v * Real.sinh γ / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) ^ 3) •
        (angMom0 q v • v - energy0 q v • rot90 q) := by
  rw [gradVCoeffC2, gradPFreqB_apply, ← energy0_eq_dualityCharge, ← angMom0_eq_rotCharge,
    Real.sinh_neg, mul_neg, neg_div, neg_neg]

/-- Joint Fréchet derivative of `coeffC1` in $(q, v)$ on $E_0^2 - J_0^2 > 0$. -/
theorem phaseGrad_coeffC1 (γ : ℝ) {q v : Vec2} (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    HasFDerivAt (fun x : Vec2 × Vec2 ↦ coeffC1 γ x.1 x.2)
      (phaseGradCLM (gradQCoeffC1 γ q v) (gradVCoeffC1 γ q v)) (q, v) := by
  have heq : (fun x : Vec2 × Vec2 ↦ coeffC1 γ x.1 x.2) = fun x ↦ freqA (-γ) x.1 x.2 :=
    funext fun x ↦ coeffC1_eq_freqA_neg γ x.1 x.2
  rw [heq]; exact phaseGrad_freqA (-γ) (pos_to_phase hpos)

/-- Joint Fréchet derivative of `coeffC2` in $(q, v)$ on $E_0^2 - J_0^2 > 0$. -/
theorem phaseGrad_coeffC2 (γ : ℝ) {q v : Vec2} (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    HasFDerivAt (fun x : Vec2 × Vec2 ↦ coeffC2 γ x.1 x.2)
      (phaseGradCLM (gradQCoeffC2 γ q v) (gradVCoeffC2 γ q v)) (q, v) := by
  have heq : (fun x : Vec2 × Vec2 ↦ coeffC2 γ x.1 x.2) = fun x ↦ freqB (-γ) x.1 x.2 :=
    funext fun x ↦ coeffC2_eq_freqB_neg γ x.1 x.2
  rw [heq]; exact phaseGrad_freqB (-γ) (pos_to_phase hpos)

/-- Position-slice Fréchet derivative of `coeffC1` on $E_0^2 - J_0^2 > 0$. -/
theorem hasFDerivAt_coeffC1_q (γ : ℝ) {q v : Vec2} (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    HasFDerivAt (fun y ↦ coeffC1 γ y v) (InnerProductSpace.toDual ℝ Vec2 (gradQCoeffC1 γ q v)) q :=
  hasFDerivAt_slice_q_of_phaseGrad (phaseGrad_coeffC1 γ hpos)

/-- Velocity-slice Fréchet derivative of `coeffC1` on $E_0^2 - J_0^2 > 0$. -/
theorem hasFDerivAt_coeffC1_v (γ : ℝ) {q v : Vec2} (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    HasFDerivAt (fun u ↦ coeffC1 γ q u) (InnerProductSpace.toDual ℝ Vec2 (gradVCoeffC1 γ q v)) v :=
  hasFDerivAt_slice_p_of_phaseGrad (phaseGrad_coeffC1 γ hpos)

/-- Position-slice Fréchet derivative of `coeffC2` on $E_0^2 - J_0^2 > 0$. -/
theorem hasFDerivAt_coeffC2_q (γ : ℝ) {q v : Vec2} (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    HasFDerivAt (fun y ↦ coeffC2 γ y v) (InnerProductSpace.toDual ℝ Vec2 (gradQCoeffC2 γ q v)) q :=
  hasFDerivAt_slice_q_of_phaseGrad (phaseGrad_coeffC2 γ hpos)

/-- Velocity-slice Fréchet derivative of `coeffC2` on $E_0^2 - J_0^2 > 0$. -/
theorem hasFDerivAt_coeffC2_v (γ : ℝ) {q v : Vec2} (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    HasFDerivAt (fun u ↦ coeffC2 γ q u) (InnerProductSpace.toDual ℝ Vec2 (gradVCoeffC2 γ q v)) v :=
  hasFDerivAt_slice_p_of_phaseGrad (phaseGrad_coeffC2 γ hpos)

/-- Velocity-gradient cancellation $\sigma \nabla_v C_1 + \rho \nabla_v C_2 = 0$. -/
theorem energy0_smul_gradVCoeffC1_add_angMom0_smul_gradVCoeffC2 (γ : ℝ) (q v : Vec2) :
    energy0 q v • gradVCoeffC1 γ q v + angMom0 q v • gradVCoeffC2 γ q v = 0 := by
  rw [energy0_eq_dualityCharge, angMom0_eq_rotCharge]
  exact dualityCharge_smul_gradPFreqA_add_rotCharge_smul_gradPFreqB (-γ) q v

/-- Position-gradient cancellation $\sigma \nabla_q C_1 + \rho \nabla_q C_2 = 0$. -/
theorem energy0_smul_gradQCoeffC1_add_angMom0_smul_gradQCoeffC2 (γ : ℝ) (q v : Vec2) :
    energy0 q v • gradQCoeffC1 γ q v + angMom0 q v • gradQCoeffC2 γ q v = 0 := by
  rw [energy0_eq_dualityCharge, angMom0_eq_rotCharge]
  exact dualityCharge_smul_gradQFreqA_add_rotCharge_smul_gradQFreqB (-γ) q v

/-! ### Fréchet derivatives of `deformedLagrangian` and canonical Legendre map -/

/-- Uncurried deformed Lagrangian on `Vec2 × Vec2`. -/
noncomputable def lagrangianPair (γ : ℝ) (x : Vec2 × Vec2) : ℝ := deformedLagrangian γ x.1 x.2
theorem lagrangianPair_def :
    lagrangianPair = fun γ (x : Vec2 × Vec2) ↦ deformedLagrangian γ x.1 x.2 := (rfl)
@[simp] theorem lagrangianPair_apply (γ : ℝ) (x : Vec2 × Vec2) :
    lagrangianPair γ x = deformedLagrangian γ x.1 x.2 := (rfl)

/-- Uncurried undeformed 2D harmonic oscillator Lagrangian on `Vec2 × Vec2`. -/
noncomputable def lagrangian0Pair (x : Vec2 × Vec2) : ℝ := lagrangian0 x.1 x.2
theorem lagrangian0Pair_def : lagrangian0Pair = fun x : Vec2 × Vec2 ↦ lagrangian0 x.1 x.2 := (rfl)
@[simp] theorem lagrangian0Pair_apply (x : Vec2 × Vec2) :
    lagrangian0Pair x = lagrangian0 x.1 x.2 := (rfl)

theorem lagrangianPair_zero : lagrangianPair 0 = lagrangian0Pair := by ext ⟨q, v⟩; simp

/-- Conjugate momentum map $p(q, v) = C_1(\gamma, q, v) v + C_2(\gamma, q, v) J_2 q$. -/
noncomputable def lagrangianMomentum (γ : ℝ) (q v : Vec2) : Vec2 :=
  coeffC1 γ q v • v + coeffC2 γ q v • rot90 q
theorem lagrangianMomentum_def :
    lagrangianMomentum = fun γ q v ↦ coeffC1 γ q v • v + coeffC2 γ q v • rot90 q := (rfl)
@[simp] theorem lagrangianMomentum_apply (γ : ℝ) (q v : Vec2) :
    lagrangianMomentum γ q v = coeffC1 γ q v • v + coeffC2 γ q v • rot90 q := (rfl)

/-- Generalized force $\frac{C_2^2 - 1}{C_1} q - C_2 J_2 v$ (when $C_1 \neq 0$). -/
noncomputable def lagrangianForce (γ : ℝ) (q v : Vec2) : Vec2 :=
  ((coeffC2 γ q v ^ 2 - 1) / coeffC1 γ q v) • q - coeffC2 γ q v • rot90 v
theorem lagrangianForce_def :
    lagrangianForce = fun γ q v ↦
      ((coeffC2 γ q v ^ 2 - 1) / coeffC1 γ q v) • q - coeffC2 γ q v • rot90 v := (rfl)
@[simp] theorem lagrangianForce_apply (γ : ℝ) (q v : Vec2) :
    lagrangianForce γ q v =
      ((coeffC2 γ q v ^ 2 - 1) / coeffC1 γ q v) • q - coeffC2 γ q v • rot90 v := (rfl)

/-- Joint Fréchet derivative of `lagrangianPair γ` at $(q, v)$ on $E_0^2 - J_0^2 > 0$. -/
theorem hasFDerivAt_lagrangianPair (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    HasFDerivAt (lagrangianPair γ)
      (phaseGradCLM ((coeffC1 γ q v - 2 * Real.cosh γ) • q - coeffC2 γ q v • rot90 v)
        (lagrangianMomentum γ q v)) (q, v) := by
  have hΨ : HasFDerivAt (fun z : ℝ × ℝ ↦ homogLagrangian γ z.1 z.2)
      (sjCLM (coeffC1 γ q v) (coeffC2 γ q v)) (dualityCharge q v, rotCharge q v) := by
    have heq : (fun z : ℝ × ℝ ↦ homogLagrangian γ z.1 z.2) =
        (fun z ↦ z.1 * Real.cosh γ) + fun z ↦ Real.sinh γ * Real.sqrt (z.1 ^ 2 - z.2 ^ 2) :=
      funext fun z ↦ by simp [homogLagrangian_apply, mul_comm]
    refine heq ▸ (((hasFDerivAt_fst (𝕜 := ℝ)).mul_const (Real.cosh γ)).add
      ((hasFDerivAt_sj_sqrt (pos_to_phase hpos)).const_mul (Real.sinh γ))).congr_fderiv
        (ContinuousLinearMap.ext fun z ↦ by simp; ring)
  have hhom : HasFDerivAt
      (fun x : Vec2 × Vec2 ↦ homogLagrangian γ (energy0 x.1 x.2) (angMom0 x.1 x.2))
      (phaseGradCLM (coeffC1 γ q v • q - coeffC2 γ q v • rot90 v)
        (coeffC1 γ q v • v + coeffC2 γ q v • rot90 q)) (q, v) := by
    have heq : (fun x : Vec2 × Vec2 ↦ homogLagrangian γ (energy0 x.1 x.2) (angMom0 x.1 x.2)) =
        fun x ↦ homogLagrangian γ (dualityCharge x.1 x.2) (rotCharge x.1 x.2) :=
      funext fun x ↦ by rw [energy0_eq_dualityCharge, angMom0_eq_rotCharge]
    exact heq ▸ phaseGrad_of_sj hΨ
  have hqnorm : HasFDerivAt (fun x : Vec2 × Vec2 ↦ ‖x.1‖ ^ 2 * Real.cosh γ)
      (phaseGradCLM ((2 * Real.cosh γ) • q) 0) (q, v) :=
    ((hasFDerivAt_fst.norm_sq).mul_const (Real.cosh γ)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [real_inner_smul_left]; ring)
  have hL : lagrangianPair γ = fun x : Vec2 × Vec2 ↦
      homogLagrangian γ (energy0 x.1 x.2) (angMom0 x.1 x.2) - ‖x.1‖ ^ 2 * Real.cosh γ :=
    funext fun x ↦ deformedLagrangian_eq_homogLagrangian γ x.1 x.2
  refine hL ▸ (hhom.sub hqnorm).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [sub_apply, phaseGradCLM_apply, lagrangianMomentum_apply, inner_zero_left, add_zero,
    inner_sub_left, real_inner_smul_left]; ring

/-- Equality of `lagrangianForce` and the position gradient when $C_1 \neq 0$. -/
theorem lagrangianForce_eq (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : coeffC1 γ q v ≠ 0) :
    lagrangianForce γ q v = (coeffC1 γ q v - 2 * Real.cosh γ) • q - coeffC2 γ q v • rot90 v := by
  have hid := coeffC1_sq_sub_coeffC2_sq_add_one γ hpos
  have hdiv : (coeffC2 γ q v ^ 2 - 1) / coeffC1 γ q v = coeffC1 γ q v - 2 * Real.cosh γ := by
    field_simp [hc1]; linear_combination -hid
  rw [lagrangianForce_apply, hdiv]

/-- Joint Fréchet derivative of `lagrangianPair γ` with `lagrangianForce` when $C_1 \neq 0$. -/
theorem hasFDerivAt_lagrangianPair_force (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : coeffC1 γ q v ≠ 0) :
    HasFDerivAt (lagrangianPair γ)
      (phaseGradCLM (lagrangianForce γ q v) (lagrangianMomentum γ q v)) (q, v) := by
  rw [lagrangianForce_eq γ hpos hc1]; exact hasFDerivAt_lagrangianPair γ hpos

/-- Joint Fréchet derivative of `lagrangianPair γ` with `lagrangianForce` for $\gamma \ge 0$. -/
theorem hasFDerivAt_lagrangianPair_force_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    HasFDerivAt (lagrangianPair γ)
      (phaseGradCLM (lagrangianForce γ q v) (lagrangianMomentum γ q v)) (q, v) :=
  hasFDerivAt_lagrangianPair_force γ hpos (ne_of_gt (coeffC1_pos_of_nonneg hγ q v))

/-- Velocity-slice Fréchet derivative of `lagrangianPair γ` on $E_0^2 - J_0^2 > 0$. -/
theorem hasFDerivAt_lagrangianPair_v (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    HasFDerivAt (fun u ↦ lagrangianPair γ (q, u))
      (InnerProductSpace.toDual ℝ Vec2 (lagrangianMomentum γ q v)) v :=
  hasFDerivAt_slice_p_of_phaseGrad (hasFDerivAt_lagrangianPair γ hpos)

/-- Position-slice Fréchet derivative of `lagrangianPair γ` on $E_0^2 - J_0^2 > 0$. -/
theorem hasFDerivAt_lagrangianPair_q (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    HasFDerivAt (fun y ↦ lagrangianPair γ (y, v))
      (InnerProductSpace.toDual ℝ Vec2
        ((coeffC1 γ q v - 2 * Real.cosh γ) • q - coeffC2 γ q v • rot90 v)) q :=
  hasFDerivAt_slice_q_of_phaseGrad (hasFDerivAt_lagrangianPair γ hpos)

/-- Position-slice Fréchet derivative with `lagrangianForce` when $C_1 \neq 0$. -/
theorem hasFDerivAt_lagrangianPair_q_force (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : coeffC1 γ q v ≠ 0) :
    HasFDerivAt (fun y ↦ lagrangianPair γ (y, v))
      (InnerProductSpace.toDual ℝ Vec2 (lagrangianForce γ q v)) q := by
  rw [lagrangianForce_eq γ hpos hc1]; exact hasFDerivAt_lagrangianPair_q γ hpos

/-- Canonical Legendre map of `lagrangianPair γ` on $E_0^2 - J_0^2 > 0$. -/
theorem linearLegendreMap_lagrangianPair (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    TauCeti.linearLegendreMap (lagrangianPair γ) (q, v) =
      toCotangent q (lagrangianMomentum γ q v) := by
  rw [Prod.ext_iff, TauCeti.linearLegendreMap_fst, TauCeti.linearLegendreMap_snd, toCotangent_apply]
  exact ⟨rfl, (hasFDerivAt_lagrangianPair_v γ hpos).fderiv⟩

/-- Global Fréchet derivative of the undeformed Lagrangian `lagrangian0Pair`. -/
theorem hasFDerivAt_lagrangian0Pair (q v : Vec2) :
    HasFDerivAt lagrangian0Pair (phaseGradCLM (-q) v) (q, v) := by
  simp only [lagrangian0Pair_def, lagrangian0_def]
  exact ((hasFDerivAt_snd.norm_sq.sub hasFDerivAt_fst.norm_sq).const_mul
    (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp [inner_neg_left]; ring)

/-- Canonical Legendre map of the undeformed Lagrangian `lagrangian0Pair`. -/
theorem linearLegendreMap_lagrangian0Pair (q v : Vec2) :
    TauCeti.linearLegendreMap lagrangian0Pair (q, v) = toCotangent q v := by
  have hv := (hasFDerivAt_slice_p_of_phaseGrad (F := fun a b ↦ lagrangian0Pair (a, b))
    (hasFDerivAt_lagrangian0Pair q v)).fderiv
  rw [Prod.ext_iff, TauCeti.linearLegendreMap_fst, TauCeti.linearLegendreMap_snd, toCotangent_apply]
  exact ⟨rfl, hv⟩

/-! ### Noether charges for time translation and spatial rotation -/

/-- Canonical Lagrangian energy $\partial_v L(q, v)(v) - L(q, v) = E(\gamma, q, v)$. -/
theorem energy_lagrangianPair_eq_deformedEnergy (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    fderiv ℝ (fun u ↦ lagrangianPair γ (q, u)) v v - lagrangianPair γ (q, v) =
      deformedEnergy γ q v := by
  rw [(hasFDerivAt_lagrangianPair_v γ hpos).fderiv, InnerProductSpace.toDual_apply_apply,
    lagrangianPair_apply, lagrangianMomentum_apply, deformedLagrangian_eq_coeffC1_coeffC2 γ hpos,
    deformedEnergy_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm v (rot90 q), ← angMom0_apply, coeffC1_apply,
    energy0_apply, lagrangian0_apply]; ring

/-- Canonical energy of the undeformed Lagrangian equals `energy0`. -/
theorem energy_lagrangian0Pair_eq_energy0 (q v : Vec2) :
    fderiv ℝ (fun u ↦ lagrangian0Pair (q, u)) v v - lagrangian0Pair (q, v) = energy0 q v := by
  have hv := (hasFDerivAt_slice_p_of_phaseGrad (F := fun a b ↦ lagrangian0Pair (a, b))
    (hasFDerivAt_lagrangian0Pair q v)).fderiv
  rw [hv, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq, lagrangian0Pair_apply,
    lagrangian0_apply, energy0_apply]; ring

/-- Conservation of `deformedEnergy` along Euler–Lagrange curves. -/
theorem deformedEnergy_eq_of_eulerLagrange (γ : ℝ) {q v : ℝ → Vec2}
    (hpos : ∀ r, 0 < energy0 (q r) (v r) ^ 2 - angMom0 (q r) (v r) ^ 2)
    (hq : ∀ t, HasDerivAt q (v t) t)
    (hEL : ∀ t, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ lagrangianPair γ (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ lagrangianPair γ (y, v t)) (q t)) t)
    (hv : ∀ t, DifferentiableAt ℝ v t) (s t : ℝ) :
    deformedEnergy γ (q s) (v s) = deformedEnergy γ (q t) (v t) := by
  rw [← energy_lagrangianPair_eq_deformedEnergy γ (hpos s),
    ← energy_lagrangianPair_eq_deformedEnergy γ (hpos t)]
  exact TauCeti.energy_eq_of_eulerLagrange hq hEL
    (fun r ↦ (hasFDerivAt_lagrangianPair γ (hpos r)).differentiableAt) hv s t

/-- Conservation of `energy0` along undeformed Euler–Lagrange curves. -/
theorem energy0_eq_of_eulerLagrange {q v : ℝ → Vec2} (hq : ∀ t, HasDerivAt q (v t) t)
    (hEL : ∀ t, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ lagrangian0Pair (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ lagrangian0Pair (y, v t)) (q t)) t)
    (hv : ∀ t, DifferentiableAt ℝ v t) (s t : ℝ) : energy0 (q s) (v s) = energy0 (q t) (v t) := by
  rw [← energy_lagrangian0Pair_eq_energy0, ← energy_lagrangian0Pair_eq_energy0]
  exact TauCeti.energy_eq_of_eulerLagrange hq hEL
    (fun r ↦ (hasFDerivAt_lagrangian0Pair (q r) (v r)).differentiableAt) hv s t

/-- Planar `SO(2)` rotation $q \mapsto \cos\theta \, q + \sin\theta \, J_2 q$. -/
noncomputable def so2Rot (θ : ℝ) : Vec2 →L[ℝ] Vec2 :=
  Real.cos θ • ContinuousLinearMap.id ℝ Vec2 + Real.sin θ • rot90.toContinuousLinearMap
theorem so2Rot_def : so2Rot = fun θ ↦
    Real.cos θ • ContinuousLinearMap.id ℝ Vec2 + Real.sin θ • rot90.toContinuousLinearMap := (rfl)
@[simp] theorem so2Rot_apply (θ : ℝ) (q : Vec2) :
    so2Rot θ q = Real.cos θ • q + Real.sin θ • rot90 q := (rfl)

private lemma so2Rot_zero : so2Rot 0 = 1 := by ext q i; simp [so2Rot]

private lemma hasDerivAt_so2Rot : HasDerivAt so2Rot rot90.toContinuousLinearMap 0 :=
  (((Real.hasDerivAt_cos 0).smul_const (ContinuousLinearMap.id ℝ Vec2)).add
    ((Real.hasDerivAt_sin 0).smul_const rot90.toContinuousLinearMap)).congr_deriv (by simp)

private lemma inner_so2Rot (θ : ℝ) (u w : Vec2) : ⟪so2Rot θ u, so2Rot θ w⟫ = ⟪u, w⟫ := by
  simp only [so2Rot_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_rot90_rot90, inner_rot90_left u w]
  linear_combination ⟪u, w⟫ * Real.cos_sq_add_sin_sq θ

/-- Exact `SO(2)` rotational invariance of `deformedLagrangian`. -/
theorem deformedLagrangian_so2Rot (γ θ : ℝ) (q v : Vec2) :
    deformedLagrangian γ (so2Rot θ q) (so2Rot θ v) = deformedLagrangian γ q v := by
  have hnorm (u : Vec2) : ‖so2Rot θ u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_so2Rot]
  have hang : angMom0 (so2Rot θ q) (so2Rot θ v) = angMom0 q v := by
    have hr : rot90 (so2Rot θ q) = so2Rot θ (rot90 q) := by simp [so2Rot_apply, map_add, map_smul]
    rw [angMom0_apply, angMom0_apply, hr, inner_so2Rot]
  simp only [deformedLagrangian_apply, lagrangian0_apply, energy0_apply, hnorm, hang]

/-- Exact `SO(2)` spatial rotational invariance of `dualityCharge`. -/
theorem dualityCharge_so2Rot (θ : ℝ) (q p : Vec2) :
    dualityCharge (so2Rot θ q) (so2Rot θ p) = dualityCharge q p := by
  have hnorm (u : Vec2) : ‖so2Rot θ u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_so2Rot]
  simp only [dualityCharge_apply, hnorm]

/-- Exact `SO(2)` spatial rotational invariance of `rotCharge`. -/
theorem rotCharge_so2Rot (θ : ℝ) (q p : Vec2) :
    rotCharge (so2Rot θ q) (so2Rot θ p) = rotCharge q p := by
  have hr : rot90 (so2Rot θ q) = so2Rot θ (rot90 q) := by simp [so2Rot_apply, map_add, map_smul]
  rw [rotCharge_apply, rotCharge_apply, hr, inner_so2Rot]

/-- Exact `SO(2)` spatial rotational invariance of `deformedHamiltonian`
(`2209.06296v2.tex:59`). -/
theorem deformedHamiltonian_so2Rot (γ θ : ℝ) (q p : Vec2) :
    deformedHamiltonian γ (so2Rot θ q) (so2Rot θ p) = deformedHamiltonian γ q p := by
  simp only [deformedHamiltonian_apply, dualityCharge_so2Rot, rotCharge_so2Rot]

/-- Vanishing of `TauCeti.lagrangianVariation` under infinitesimal `SO(2)` rotation. -/
theorem lagrangianVariation_lagrangianPair_rot90 (γ t : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    TauCeti.lagrangianVariation (fun _ ↦ lagrangianPair γ)
      (rot90.toContinuousLinearMap ∘ Prod.snd) t (q, v) = 0 :=
  TauCeti.lagrangianVariation_comp_snd_eq_zero so2Rot_zero hasDerivAt_so2Rot
    (hasFDerivAt_lagrangianPair γ hpos).differentiableAt
    (Filter.Eventually.of_forall fun θ ↦ deformedLagrangian_so2Rot γ θ q v)

/-- Rotational Noether charge equals `deformedAngMom` on $E_0^2 - J_0^2 > 0$. -/
theorem noetherCharge_lagrangianPair_rot90 (γ t : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    TauCeti.noetherCharge (fun _ ↦ lagrangianPair γ)
      (rot90.toContinuousLinearMap ∘ Prod.snd) 0 t (q, v) = deformedAngMom γ q v := by
  rw [TauCeti.noetherCharge_apply, Pi.zero_apply, sub_zero, Function.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, (hasFDerivAt_lagrangianPair_v γ hpos).fderiv,
    InnerProductSpace.toDual_apply_apply, lagrangianMomentum_apply, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_rot90,
    ← angMom0_apply, coeffC1_apply, coeffC2_apply, deformedAngMom_apply, lagrangian0_apply,
    energy0_apply]; ring

/-- Rotational Noether charge of the undeformed oscillator equals `angMom0`. -/
theorem noetherCharge_lagrangian0Pair_rot90 (t : ℝ) (q v : Vec2) :
    TauCeti.noetherCharge (fun _ ↦ lagrangian0Pair)
      (rot90.toContinuousLinearMap ∘ Prod.snd) 0 t (q, v) = angMom0 q v := by
  have hv := (hasFDerivAt_slice_p_of_phaseGrad (F := fun a b ↦ lagrangian0Pair (a, b))
    (hasFDerivAt_lagrangian0Pair q v)).fderiv
  rw [TauCeti.noetherCharge_apply, Pi.zero_apply, sub_zero, Function.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, hv, InnerProductSpace.toDual_apply_apply,
    angMom0_apply]

/-- Derivative zero of `deformedAngMom` along Euler–Lagrange curves. -/
theorem hasDerivAt_deformedAngMom_of_eulerLagrange (γ : ℝ) {q v : ℝ → Vec2} {t : ℝ}
    (hpos : ∀ᶠ s in 𝓝 t, 0 < energy0 (q s) (v s) ^ 2 - angMom0 (q s) (v s) ^ 2)
    (hq : HasDerivAt q (v t) t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ lagrangianPair γ (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ lagrangianPair γ (y, v t)) (q t)) t) :
    HasDerivAt (fun s ↦ deformedAngMom γ (q s) (v s)) 0 t := by
  have hξ : DifferentiableAt ℝ (rot90.toContinuousLinearMap ∘ Prod.snd : ℝ × Vec2 → Vec2)
      (t, q t) :=
    (rot90.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ Vec2)).differentiableAt
  have hsym : TauCeti.lagrangianVariation (fun _ ↦ lagrangianPair γ)
      (rot90.toContinuousLinearMap ∘ Prod.snd) t (q t, v t) =
      fderiv ℝ (0 : ℝ × Vec2 → ℝ) (t, q t) (1, v t) := by
    rw [lagrangianVariation_lagrangianPair_rot90 γ t hpos.self_of_nhds]; simp
  refine (TauCeti.hasDerivAt_noetherCharge hq hEL
    (hasFDerivAt_lagrangianPair γ hpos.self_of_nhds).differentiableAt hξ (differentiableAt_const 0)
    hsym).congr_of_eventuallyEq
      (hpos.mono fun s hs ↦ (noetherCharge_lagrangianPair_rot90 γ s hs).symm)

/-- Global conservation of `deformedAngMom` along Euler–Lagrange curves. -/
theorem deformedAngMom_eq_of_eulerLagrange (γ : ℝ) {q v : ℝ → Vec2}
    (hpos : ∀ r, 0 < energy0 (q r) (v r) ^ 2 - angMom0 (q r) (v r) ^ 2)
    (hq : ∀ t, HasDerivAt q (v t) t)
    (hEL : ∀ t, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ lagrangianPair γ (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ lagrangianPair γ (y, v t)) (q t)) t) (s t : ℝ) :
    deformedAngMom γ (q s) (v s) = deformedAngMom γ (q t) (v t) := by
  have hd (r : ℝ) : HasDerivAt (fun u ↦ deformedAngMom γ (q u) (v u)) 0 r :=
    hasDerivAt_deformedAngMom_of_eulerLagrange γ (Filter.Eventually.of_forall hpos) (hq r) (hEL r)
  exact is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) s t

private lemma coeffC1_eq_deformedEnergy_div_flowOp (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    coeffC1 γ q v =
      Real.cosh γ + (deformedEnergy γ q v / lagrangianFlowOp γ q v) * Real.sinh γ := by
  set Δ := Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)
  have hΔ : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hO : lagrangianFlowOp γ q v ≠ 0 := ne_of_gt (lagrangianFlowOp_pos γ hpos)
  have hE : deformedEnergy γ q v = energy0 q v * lagrangianFlowOp γ q v / Δ := by
    rw [deformedEnergy_apply, lagrangianFlowOp_apply]
    field_simp [hΔ]
    ring
  rw [hE, div_div, mul_comm Δ _, ← div_div, mul_div_cancel_right₀ _ hO, coeffC1_apply]
  dsimp only [Δ]
  ring

private lemma coeffC2_eq_deformedAngMom_div_flowOp (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    coeffC2 γ q v = -(deformedAngMom γ q v / lagrangianFlowOp γ q v) * Real.sinh γ := by
  set Δ := Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)
  have hΔ : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hO : lagrangianFlowOp γ q v ≠ 0 := ne_of_gt (lagrangianFlowOp_pos γ hpos)
  have hJ : deformedAngMom γ q v = angMom0 q v * lagrangianFlowOp γ q v / Δ := by
    rw [deformedAngMom_apply, lagrangianFlowOp_apply]
    field_simp [hΔ]
    ring
  rw [hJ, div_div, mul_comm Δ _, ← div_div, mul_div_cancel_right₀ _ hO, coeffC2_apply]
  ring

/-- Direct Lagrangian-formalism conservation of `coeffC1` along Euler–Lagrange curves
(`2209.06296v2.tex:506`). -/
theorem coeffC1_eq_of_eulerLagrange (γ : ℝ) {q v : ℝ → Vec2}
    (hpos : ∀ r, 0 < energy0 (q r) (v r) ^ 2 - angMom0 (q r) (v r) ^ 2)
    (hq : ∀ t, HasDerivAt q (v t) t)
    (hEL : ∀ t, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ lagrangianPair γ (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ lagrangianPair γ (y, v t)) (q t)) t)
    (hv : ∀ t, DifferentiableAt ℝ v t) (s t : ℝ) :
    coeffC1 γ (q s) (v s) = coeffC1 γ (q t) (v t) := by
  have hE : deformedEnergy γ (q s) (v s) = deformedEnergy γ (q t) (v t) :=
    deformedEnergy_eq_of_eulerLagrange γ hpos hq hEL hv s t
  have hJ : deformedAngMom γ (q s) (v s) = deformedAngMom γ (q t) (v t) :=
    deformedAngMom_eq_of_eulerLagrange γ hpos hq hEL s t
  have hO : lagrangianFlowOp γ (q s) (v s) = lagrangianFlowOp γ (q t) (v t) := by
    rw [← sqrt_deformedEnergy_sq_sub_deformedAngMom_sq γ (hpos s),
      ← sqrt_deformedEnergy_sq_sub_deformedAngMom_sq γ (hpos t), hE, hJ]
  rw [coeffC1_eq_deformedEnergy_div_flowOp γ (hpos s),
    coeffC1_eq_deformedEnergy_div_flowOp γ (hpos t), hE, hO]

/-- Direct Lagrangian-formalism conservation of `coeffC2` along Euler–Lagrange curves
(`2209.06296v2.tex:506`). -/
theorem coeffC2_eq_of_eulerLagrange (γ : ℝ) {q v : ℝ → Vec2}
    (hpos : ∀ r, 0 < energy0 (q r) (v r) ^ 2 - angMom0 (q r) (v r) ^ 2)
    (hq : ∀ t, HasDerivAt q (v t) t)
    (hEL : ∀ t, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ lagrangianPair γ (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ lagrangianPair γ (y, v t)) (q t)) t)
    (hv : ∀ t, DifferentiableAt ℝ v t) (s t : ℝ) :
    coeffC2 γ (q s) (v s) = coeffC2 γ (q t) (v t) := by
  have hE : deformedEnergy γ (q s) (v s) = deformedEnergy γ (q t) (v t) :=
    deformedEnergy_eq_of_eulerLagrange γ hpos hq hEL hv s t
  have hJ : deformedAngMom γ (q s) (v s) = deformedAngMom γ (q t) (v t) :=
    deformedAngMom_eq_of_eulerLagrange γ hpos hq hEL s t
  have hO : lagrangianFlowOp γ (q s) (v s) = lagrangianFlowOp γ (q t) (v t) := by
    rw [← sqrt_deformedEnergy_sq_sub_deformedAngMom_sq γ (hpos s),
      ← sqrt_deformedEnergy_sq_sub_deformedAngMom_sq γ (hpos t), hE, hJ]
  rw [coeffC2_eq_deformedAngMom_div_flowOp γ (hpos s),
    coeffC2_eq_deformedAngMom_div_flowOp γ (hpos t), hJ, hO]

/-! ### Nonlinear Legendre inversion and equivalence of Lagrangians and Hamiltonians -/

/-- Constant-$(A, B)$ canonical momentum $p = A^{-1} v - (B / A) J_2 q$. -/
noncomputable def quadMomentum (A B : ℝ) (q v : Vec2) : Vec2 := A⁻¹ • v - (B / A) • rot90 q
theorem quadMomentum_def : quadMomentum = fun A B q v ↦ A⁻¹ • v - (B / A) • rot90 q := (rfl)
@[simp] theorem quadMomentum_apply (A B : ℝ) (q v : Vec2) :
    quadMomentum A B q v = A⁻¹ • v - (B / A) • rot90 q := (rfl)

/-- Linear inversion $A^{-1}(A p + B J_2 q) - (B / A) J_2 q = p$ when $A \ne 0$
(`2209.06296v2.tex:467`). -/
theorem quadMomentum_linear_inv (A B : ℝ) (hA : A ≠ 0) (q p : Vec2) :
    quadMomentum A B q (A • p + B • rot90 q) = p := by
  rw [quadMomentum_apply, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hA, one_smul,
    inv_mul_eq_div, add_sub_cancel_right]

/-- Constant-$(A, B)$ quadratic Lagrangian
$L_{A,B}(q, v) = \frac{1}{2A}(\|v\|^2 - (A^2 - B^2)\|q\|^2) - \frac{B}{A} J_0(q, v)$. -/
noncomputable def quadLagrangian (A B : ℝ) (q v : Vec2) : ℝ :=
  (1 / (2 * A)) * (‖v‖ ^ 2 - (A ^ 2 - B ^ 2) * ‖q‖ ^ 2) - (B / A) * angMom0 q v
theorem quadLagrangian_def :
    quadLagrangian = fun A B q v ↦
      (1 / (2 * A)) * (‖v‖ ^ 2 - (A ^ 2 - B ^ 2) * ‖q‖ ^ 2) - (B / A) * angMom0 q v := (rfl)
@[simp] theorem quadLagrangian_apply (A B : ℝ) (q v : Vec2) :
    quadLagrangian A B q v =
      (1 / (2 * A)) * (‖v‖ ^ 2 - (A ^ 2 - B ^ 2) * ‖q‖ ^ 2) - (B / A) * angMom0 q v := (rfl)

/-- Velocity derivative of `quadLagrangian A B` recovers `quadMomentum A B` when $A \neq 0$. -/
theorem hasFDerivAt_quadLagrangian_v (A B : ℝ) (hA : A ≠ 0) (q v : Vec2) :
    HasFDerivAt (fun u ↦ quadLagrangian A B q u)
      (InnerProductSpace.toDual ℝ Vec2 (quadMomentum A B q v)) v := by
  have heq_f : (fun u ↦ quadLagrangian A B q u) =
      fun u ↦ (1 / (2 * A)) * (‖u‖ ^ 2 - (A ^ 2 - B ^ 2) * ‖q‖ ^ 2) - (B / A) * ⟪u, rot90 q⟫ :=
    funext fun u ↦ by rw [quadLagrangian_apply, angMom0_apply]
  have h1 : HasFDerivAt (fun u : Vec2 ↦ (1 / (2 * A)) * (‖u‖ ^ 2 - (A ^ 2 - B ^ 2) * ‖q‖ ^ 2))
      (InnerProductSpace.toDual ℝ Vec2 (A⁻¹ • v)) v :=
    (((hasFDerivAt_id v).norm_sq.sub_const _).const_mul (1 / (2 * A))).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp; field_simp [hA])
  have h2 : HasFDerivAt (fun u : Vec2 ↦ (B / A) * ⟪u, rot90 q⟫)
      (InnerProductSpace.toDual ℝ Vec2 ((B / A) • rot90 q)) v :=
    (((hasFDerivAt_id v).inner ℝ (hasFDerivAt_const (rot90 q) v)).const_mul (B / A)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [real_inner_comm])
  exact heq_f ▸ (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp)

/-- Canonical Legendre map of `quadLagrangian A B` when $A \neq 0$. -/
theorem linearLegendreMap_quadLagrangian (A B : ℝ) (hA : A ≠ 0) (q v : Vec2) :
    TauCeti.linearLegendreMap (fun x : Vec2 × Vec2 ↦ quadLagrangian A B x.1 x.2) (q, v) =
      toCotangent q (quadMomentum A B q v) := by
  rw [Prod.ext_iff, TauCeti.linearLegendreMap_fst, TauCeti.linearLegendreMap_snd, toCotangent_apply]
  exact ⟨rfl, (hasFDerivAt_quadLagrangian_v A B hA q v).fderiv⟩

/-- Inverse velocity map $v(q, p) = A(\gamma, q, p) p + B(\gamma, q, p) J_2 q$. -/
noncomputable def hamiltonianVelocity (γ : ℝ) (q p : Vec2) : Vec2 :=
  freqA γ q p • p + freqB γ q p • rot90 q
theorem hamiltonianVelocity_def :
    hamiltonianVelocity = fun γ q p ↦ freqA γ q p • p + freqB γ q p • rot90 q := (rfl)
@[simp] theorem hamiltonianVelocity_apply (γ : ℝ) (q p : Vec2) :
    hamiltonianVelocity γ q p = freqA γ q p • p + freqB γ q p • rot90 q := (rfl)

/-- Algebraic consistency `quadMomentum A B q (hamiltonianVelocity γ q p) = p` when
$A(\gamma, q, p) \ne 0$. -/
theorem quadMomentum_freq_hamiltonianVelocity (γ : ℝ) {q p : Vec2} (hA : freqA γ q p ≠ 0) :
    quadMomentum (freqA γ q p) (freqB γ q p) q (hamiltonianVelocity γ q p) = p := by
  rw [hamiltonianVelocity_apply]
  exact quadMomentum_linear_inv (freqA γ q p) (freqB γ q p) hA q p

/-- Cotangent-bundle velocity lift $w_\gamma(q, p)$ used in `TauCeti.legendreHamiltonian`. -/
noncomputable def cotangentVelocity (γ : ℝ) (z : Cotangent2) : Vec2 :=
  hamiltonianVelocity γ z.1 (fromCotangentP z)
theorem cotangentVelocity_def :
    cotangentVelocity = fun γ z ↦ hamiltonianVelocity γ z.1 (fromCotangentP z) := (rfl)
@[simp] theorem cotangentVelocity_apply (γ : ℝ) (z : Cotangent2) :
    cotangentVelocity γ z = hamiltonianVelocity γ z.1 (fromCotangentP z) := (rfl)
theorem cotangentVelocity_toCotangent (γ : ℝ) (q p : Vec2) :
    cotangentVelocity γ (toCotangent q p) = hamiltonianVelocity γ q p := by simp

/-- $\gamma \leftrightarrow -\gamma$ duality of `hamiltonianVelocity` and `lagrangianMomentum`. -/
theorem hamiltonianVelocity_eq_lagrangianMomentum_neg (γ : ℝ) (q p : Vec2) :
    hamiltonianVelocity γ q p = lagrangianMomentum (-γ) q p := by
  rw [hamiltonianVelocity_apply, lagrangianMomentum_apply, coeffC1_eq_freqA_neg,
    coeffC2_eq_freqB_neg, neg_neg]

/-- Rotational charge of $p = \mathrm{lagrangianMomentum}\,\gamma\,q\,v$ equals
`deformedAngMom γ q v`. -/
theorem rotCharge_lagrangianMomentum (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    rotCharge q (lagrangianMomentum γ q v) = deformedAngMom γ q v := by
  rw [← noetherCharge_lagrangianPair_rot90 γ 0 hpos, TauCeti.noetherCharge_apply, Pi.zero_apply,
    sub_zero, Function.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    (hasFDerivAt_lagrangianPair_v γ hpos).fderiv, InnerProductSpace.toDual_apply_apply,
    rotCharge_apply]

private lemma rotCharge_lagrangianMomentum_eq_flowOp (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    rotCharge q (lagrangianMomentum γ q v) =
      angMom0 q v * lagrangianFlowOp γ q v / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) := by
  rw [rotCharge_lagrangianMomentum γ hpos, deformedAngMom_apply, lagrangianFlowOp_apply]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]; ring

/-- Duality charge of $p = \mathrm{lagrangianMomentum}\,\gamma\,q\,v$ on $E_0^2 - J_0^2 > 0$. -/
theorem dualityCharge_lagrangianMomentum (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    dualityCharge q (lagrangianMomentum γ q v) =
      (energy0 q v * Real.cosh γ + Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) * Real.sinh γ) *
        lagrangianFlowOp γ q v / Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) := by
  have hv2 : ‖v‖ ^ 2 = energy0 q v + lagrangian0 q v := by simp; ring
  have hq2 : ‖q‖ ^ 2 = energy0 q v - lagrangian0 q v := by simp; ring
  have hnormp : ‖lagrangianMomentum γ q v‖ ^ 2 =
      coeffC1 γ q v ^ 2 * (energy0 q v + lagrangian0 q v) +
        2 * coeffC1 γ q v * coeffC2 γ q v * angMom0 q v +
        coeffC2 γ q v ^ 2 * (energy0 q v - lagrangian0 q v) := by
    rw [lagrangianMomentum_apply, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, norm_rot90, real_inner_smul_left,
      real_inner_smul_right, ← angMom0_apply, hv2, hq2]; ring
  rw [dualityCharge_apply, hnormp, hq2, coeffC1_apply, coeffC2_apply, lagrangianFlowOp_apply]
  set σ := energy0 q v; set ρ := angMom0 q v; set Δ := Real.sqrt (σ ^ 2 - ρ ^ 2)
  have hΔ_ne : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hcosh2 : Real.cosh γ ^ 2 = 1 + Real.sinh γ ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq γ]
  have hρ2 : ρ ^ 2 = σ ^ 2 - Δ ^ 2 := by linarith [Real.sq_sqrt (le_of_lt hpos)]
  field_simp [hΔ_ne]; ring_nf; rw [hcosh2, hρ2]; ring

/-- Phase-space discriminant $\sqrt{s^2 - j^2}$ at $p = \mathrm{lagrangianMomentum}$. -/
theorem sqrt_dualityCharge_sq_sub_rotCharge_sq_lagrangianMomentum (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : 0 < coeffC1 γ q v) :
    Real.sqrt (dualityCharge q (lagrangianMomentum γ q v) ^ 2 -
        rotCharge q (lagrangianMomentum γ q v) ^ 2) = coeffC1 γ q v * lagrangianFlowOp γ q v := by
  have hsq : dualityCharge q (lagrangianMomentum γ q v) ^ 2 -
      rotCharge q (lagrangianMomentum γ q v) ^ 2 =
      (coeffC1 γ q v * lagrangianFlowOp γ q v) ^ 2 := by
    rw [dualityCharge_lagrangianMomentum γ hpos, rotCharge_lagrangianMomentum_eq_flowOp γ hpos,
      coeffC1_apply]
    set σ := energy0 q v; set ρ := angMom0 q v; set Δ := Real.sqrt (σ ^ 2 - ρ ^ 2)
    have hΔ_ne : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hcosh2 : Real.cosh γ ^ 2 = 1 + Real.sinh γ ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq γ]
    have hρ2 : ρ ^ 2 = σ ^ 2 - Δ ^ 2 := by linarith [Real.sq_sqrt (le_of_lt hpos)]
    field_simp [hΔ_ne]; ring_nf; rw [hcosh2, hρ2]; ring
  rw [hsq, Real.sqrt_sq (mul_nonneg (le_of_lt hc1) (le_of_lt (lagrangianFlowOp_pos γ hpos)))]

/-- Non-degeneracy $s^2 - j^2 > 0$ at $p = \mathrm{lagrangianMomentum}\,\gamma\,q\,v$. -/
theorem dualityCharge_sq_sub_rotCharge_sq_lagrangianMomentum_pos (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : 0 < coeffC1 γ q v) :
    0 < dualityCharge q (lagrangianMomentum γ q v) ^ 2 -
      rotCharge q (lagrangianMomentum γ q v) ^ 2 := by
  have h := mul_pos hc1 (lagrangianFlowOp_pos γ hpos)
  rwa [← sqrt_dualityCharge_sq_sub_rotCharge_sq_lagrangianMomentum γ hpos hc1, Real.sqrt_pos] at h

/-- Legendre relation $A(\gamma, q, p) = C_1(\gamma, q, v)^{-1}$. -/
theorem freqA_lagrangianMomentum (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : 0 < coeffC1 γ q v) :
    freqA γ q (lagrangianMomentum γ q v) = (coeffC1 γ q v)⁻¹ := by
  have hΔ_ne := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hO_ne := ne_of_gt (lagrangianFlowOp_pos γ hpos)
  have hC1 : coeffC1 γ q v * Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) =
      Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2) * Real.cosh γ + energy0 q v * Real.sinh γ := by
    rw [coeffC1_apply]; field_simp [hΔ_ne]
  rw [freqA_apply, sqrt_dualityCharge_sq_sub_rotCharge_sq_lagrangianMomentum γ hpos hc1,
    dualityCharge_lagrangianMomentum γ hpos]
  set Δ := Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)
  field_simp [hΔ_ne, hO_ne, ne_of_gt hc1]
  linear_combination Real.cosh γ * hC1 + Δ * Real.cosh_sq_sub_sinh_sq γ

/-- Legendre relation $C_1 = 1 / A$. -/
theorem coeffC1_eq_one_div_freqA_lagrangianMomentum (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : 0 < coeffC1 γ q v) :
    coeffC1 γ q v = 1 / freqA γ q (lagrangianMomentum γ q v) := by
  rw [freqA_lagrangianMomentum γ hpos hc1, one_div, inv_inv]

/-- Positivity $A(\gamma, q, p) > 0$ at $p = \mathrm{lagrangianMomentum}\,\gamma\,q\,v$. -/
theorem freqA_lagrangianMomentum_pos (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : 0 < coeffC1 γ q v) :
    0 < freqA γ q (lagrangianMomentum γ q v) := by
  rw [freqA_lagrangianMomentum γ hpos hc1]; exact inv_pos.mpr hc1

/-- Legendre relation $B(\gamma, q, p) = -C_2(\gamma, q, v) / C_1(\gamma, q, v)$. -/
theorem freqB_lagrangianMomentum (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : 0 < coeffC1 γ q v) :
    freqB γ q (lagrangianMomentum γ q v) = -coeffC2 γ q v / coeffC1 γ q v := by
  have hΔ_ne := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hO_ne := ne_of_gt (lagrangianFlowOp_pos γ hpos)
  rw [freqB_apply, sqrt_dualityCharge_sq_sub_rotCharge_sq_lagrangianMomentum γ hpos hc1,
    rotCharge_lagrangianMomentum_eq_flowOp γ hpos, coeffC2_apply]
  field_simp [hΔ_ne, hO_ne, ne_of_gt hc1]

/-- Legendre relation $C_2 = -B / A$. -/
theorem coeffC2_eq_neg_freqB_div_freqA_lagrangianMomentum (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : 0 < coeffC1 γ q v) :
    coeffC2 γ q v =
      -freqB γ q (lagrangianMomentum γ q v) / freqA γ q (lagrangianMomentum γ q v) := by
  rw [freqB_lagrangianMomentum γ hpos hc1, freqA_lagrangianMomentum γ hpos hc1]
  field_simp [ne_of_gt hc1]

/-- Left inversion: `hamiltonianVelocity γ q (lagrangianMomentum γ q v) = v`. -/
theorem hamiltonianVelocity_lagrangianMomentum (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : 0 < coeffC1 γ q v) :
    hamiltonianVelocity γ q (lagrangianMomentum γ q v) = v := by
  rw [hamiltonianVelocity_apply, freqA_lagrangianMomentum γ hpos hc1,
    freqB_lagrangianMomentum γ hpos hc1, lagrangianMomentum_apply, smul_add, smul_smul, smul_smul,
    add_assoc, ← add_smul, inv_mul_cancel₀ (ne_of_gt hc1), one_smul]
  have h0 : (coeffC1 γ q v)⁻¹ * coeffC2 γ q v + -coeffC2 γ q v / coeffC1 γ q v = 0 := by ring
  rw [h0, zero_smul, add_zero]

private lemma neg_gamma_hyp {γ : ℝ} {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) (hA : 0 < freqA γ q p) :
    0 < energy0 q p ^ 2 - angMom0 q p ^ 2 ∧ 0 < coeffC1 (-γ) q p :=
  ⟨by rwa [energy0_eq_dualityCharge, angMom0_eq_rotCharge],
    by rw [coeffC1_eq_freqA_neg, neg_neg]; exact hA⟩

/-- Phase-space to configuration-space discriminant transfer for `hamiltonianVelocity`. -/
theorem energy0_sq_sub_angMom0_sq_hamiltonianVelocity_pos (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) (hA : 0 < freqA γ q p) :
    0 < energy0 q (hamiltonianVelocity γ q p) ^ 2 - angMom0 q (hamiltonianVelocity γ q p) ^ 2 := by
  have ⟨h1, h2⟩ := neg_gamma_hyp hpos hA
  have h := dualityCharge_sq_sub_rotCharge_sq_lagrangianMomentum_pos (-γ) h1 h2
  rwa [← hamiltonianVelocity_eq_lagrangianMomentum_neg, ← energy0_eq_dualityCharge,
    ← angMom0_eq_rotCharge] at h

/-- Inverse frequency relation $C_1(\gamma, q, v(q, p)) = A(\gamma, q, p)^{-1}$. -/
theorem coeffC1_hamiltonianVelocity (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) (hA : 0 < freqA γ q p) :
    coeffC1 γ q (hamiltonianVelocity γ q p) = (freqA γ q p)⁻¹ := by
  have ⟨h1, h2⟩ := neg_gamma_hyp hpos hA
  have h := freqA_lagrangianMomentum (-γ) h1 h2
  rwa [← hamiltonianVelocity_eq_lagrangianMomentum_neg, ← coeffC1_eq_freqA_neg,
    coeffC1_eq_freqA_neg (-γ) q p, neg_neg] at h

/-- Positivity $C_1(\gamma, q, v(q, p)) > 0$ on $s^2 - j^2 > 0$, $A > 0$. -/
theorem coeffC1_hamiltonianVelocity_pos (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) (hA : 0 < freqA γ q p) :
    0 < coeffC1 γ q (hamiltonianVelocity γ q p) := by
  rw [coeffC1_hamiltonianVelocity γ hpos hA]; exact inv_pos.mpr hA

/-- Inverse frequency relation $C_2(\gamma, q, v(q, p)) = -B(\gamma, q, p) / A(\gamma, q, p)$. -/
theorem coeffC2_hamiltonianVelocity (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) (hA : 0 < freqA γ q p) :
    coeffC2 γ q (hamiltonianVelocity γ q p) = -freqB γ q p / freqA γ q p := by
  have ⟨h1, h2⟩ := neg_gamma_hyp hpos hA
  have h := freqB_lagrangianMomentum (-γ) h1 h2
  rwa [← hamiltonianVelocity_eq_lagrangianMomentum_neg, ← coeffC2_eq_freqB_neg,
    coeffC2_eq_freqB_neg (-γ) q p, coeffC1_eq_freqA_neg (-γ) q p, neg_neg] at h

/-- Right inversion: `lagrangianMomentum γ q (hamiltonianVelocity γ q p) = p`. -/
theorem lagrangianMomentum_hamiltonianVelocity (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) (hA : 0 < freqA γ q p) :
    lagrangianMomentum γ q (hamiltonianVelocity γ q p) = p := by
  have ⟨h1, h2⟩ := neg_gamma_hyp hpos hA
  have h := hamiltonianVelocity_lagrangianMomentum (-γ) h1 h2
  rwa [← hamiltonianVelocity_eq_lagrangianMomentum_neg,
    hamiltonianVelocity_eq_lagrangianMomentum_neg, neg_neg] at h

/-- Right inversion of `TauCeti.linearLegendreMap` on $s^2 - j^2 > 0$, $A > 0$. -/
theorem linearLegendreMap_lagrangianPair_hamiltonianVelocity (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) (hA : 0 < freqA γ q p) :
    TauCeti.linearLegendreMap (lagrangianPair γ) (q, hamiltonianVelocity γ q p) =
      toCotangent q p := by
  rw [linearLegendreMap_lagrangianPair γ
      (energy0_sq_sub_angMom0_sq_hamiltonianVelocity_pos γ hpos hA),
    lagrangianMomentum_hamiltonianVelocity γ hpos hA]

/-- Equivalence of `quadLagrangian` at $(A, B)$ with `deformedLagrangian`. -/
theorem quadLagrangian_eq_deformedLagrangian (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : 0 < coeffC1 γ q v) :
    quadLagrangian (freqA γ q (lagrangianMomentum γ q v))
        (freqB γ q (lagrangianMomentum γ q v)) q v = deformedLagrangian γ q v := by
  have hid := coeffC1_sq_sub_coeffC2_sq_add_one γ hpos
  rw [quadLagrangian_apply, freqA_lagrangianMomentum γ hpos hc1,
    freqB_lagrangianMomentum γ hpos hc1, deformedLagrangian_eq_coeffC1_coeffC2 γ hpos,
    energy0_apply]
  field_simp [ne_of_gt hc1]; linear_combination -‖q‖ ^ 2 * hid

/-- Equality of deformed Noether energy and deformed Hamiltonian at $p = \partial_v L(q, v)$. -/
theorem deformedEnergy_eq_deformedHamiltonian (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) (hc1 : 0 < coeffC1 γ q v) :
    deformedEnergy γ q v = deformedHamiltonian γ q (lagrangianMomentum γ q v) := by
  rw [deformedHamiltonian_apply,
    sqrt_dualityCharge_sq_sub_rotCharge_sq_lagrangianMomentum γ hpos hc1,
    dualityCharge_lagrangianMomentum γ hpos, deformedEnergy_apply, coeffC1_apply,
    lagrangianFlowOp_apply]
  set σ := energy0 q v; set L₀ := lagrangian0 q v; set Δ := Real.sqrt (σ ^ 2 - angMom0 q v ^ 2)
  have hΔ_ne : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  field_simp [hΔ_ne]
  linear_combination -(L₀ * Real.sinh γ + Real.cosh γ * Δ) * σ * Real.cosh_sq_sub_sinh_sq γ

/-- Canonical `TauCeti.legendreHamiltonian` of `lagrangianPair γ` with velocity inverse
`cotangentVelocity γ` equals `deformedHamiltonian γ` on $s^2 - j^2 > 0$, $A > 0$. -/
theorem legendreHamiltonian_lagrangianPair (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) (hA : 0 < freqA γ q p) :
    TauCeti.legendreHamiltonian (lagrangianPair γ) (cotangentVelocity γ) (toCotangent q p) =
      deformedHamiltonian γ q p := by
  set v := hamiltonianVelocity γ q p
  have hpos_v := energy0_sq_sub_angMom0_sq_hamiltonianVelocity_pos γ hpos hA
  have hleg := linearLegendreMap_lagrangianPair_hamiltonianVelocity γ hpos hA
  have hw : cotangentVelocity γ (TauCeti.linearLegendreMap (lagrangianPair γ) (q, v)) = v := by
    rw [hleg, cotangentVelocity_toCotangent]
  rw [← hleg, TauCeti.legendreHamiltonian_linearLegendreMap hw,
    energy_lagrangianPair_eq_deformedEnergy γ hpos_v,
    deformedEnergy_eq_deformedHamiltonian γ hpos_v (coeffC1_hamiltonianVelocity_pos γ hpos hA),
    lagrangianMomentum_hamiltonianVelocity γ hpos hA]

/-! ### Finite-order Lagrangian Noether derivations -/

/-- Uncurried $k$-th order deformed Lagrangian on `Vec2 × Vec2`. -/
noncomputable def lagrangianOrderPair (k : ℕ) (γ : ℝ) (x : Vec2 × Vec2) : ℝ :=
  lagrangianOrder k γ x.1 x.2

theorem lagrangianOrderPair_def :
    lagrangianOrderPair = fun k γ (x : Vec2 × Vec2) ↦ lagrangianOrder k γ x.1 x.2 := (rfl)

@[simp] theorem lagrangianOrderPair_apply (k : ℕ) (γ : ℝ) (x : Vec2 × Vec2) :
    lagrangianOrderPair k γ x = lagrangianOrder k γ x.1 x.2 := (rfl)

/-- Exact `SO(2)` rotational invariance of `lagrangianOrder k` for every order $k$. -/
theorem lagrangianOrder_so2Rot (k : ℕ) (γ θ : ℝ) (q v : Vec2) :
    lagrangianOrder k γ (so2Rot θ q) (so2Rot θ v) = lagrangianOrder k γ q v := by
  have hnorm (u : Vec2) : ‖so2Rot θ u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_so2Rot]
  have hang : angMom0 (so2Rot θ q) (so2Rot θ v) = angMom0 q v := by
    have hr : rot90 (so2Rot θ q) = so2Rot θ (rot90 q) := by simp [so2Rot_apply, map_add, map_smul]
    rw [angMom0_apply, angMom0_apply, hr, inner_so2Rot]
  simp only [lagrangianOrder_apply, lagrangian0_apply, energy0_apply, hnorm, hang]

/-- Joint Fréchet derivative of `lagrangianOrderPair k γ` at $(q, v)$ on $E_0^2 - J_0^2 > 0$. -/
theorem hasFDerivAt_lagrangianOrderPair (k : ℕ) (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    let cE := evenHyperbolicTrunc k γ
    let cO := oddHyperbolicTrunc k γ
    let Δ := Real.sqrt (energy0 q v ^ 2 - angMom0 q v ^ 2)
    let a := cE + cO * energy0 q v / Δ
    let b := -cO * angMom0 q v / Δ
    HasFDerivAt (lagrangianOrderPair k γ)
      (phaseGradCLM ((a - 2 * cE) • q - b • rot90 v) (a • v + b • rot90 q)) (q, v) := by
  intro cE cO Δ a b
  have hΨ : HasFDerivAt
      (fun z : ℝ × ℝ ↦ cE * z.1 + cO * Real.sqrt (z.1 ^ 2 - z.2 ^ 2))
      (sjCLM a b) (dualityCharge q v, rotCharge q v) := by
    have hs := (((hasFDerivAt_fst (𝕜 := ℝ)).const_mul cE).add
      ((hasFDerivAt_sj_sqrt (pos_to_phase hpos)).const_mul cO))
    refine hs.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', sjCLM_apply,
      ← energy0_eq_dualityCharge, ← angMom0_eq_rotCharge, a, b, div_eq_mul_inv]
    dsimp only [Δ]
    ring
  have hhom := phaseGrad_of_sj hΨ
  have hqnorm : HasFDerivAt (fun x : Vec2 × Vec2 ↦ cE * ‖x.1‖ ^ 2)
      (phaseGradCLM ((2 * cE) • q) 0) (q, v) :=
    ((hasFDerivAt_fst.norm_sq).const_mul cE).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [real_inner_smul_left]; ring)
  have hL : lagrangianOrderPair k γ = fun x : Vec2 × Vec2 ↦
      (cE * dualityCharge x.1 x.2 +
        cO * Real.sqrt (dualityCharge x.1 x.2 ^ 2 - rotCharge x.1 x.2 ^ 2)) -
      cE * ‖x.1‖ ^ 2 := funext fun x ↦ by
    rw [lagrangianOrderPair_apply, lagrangianOrder_apply, ← energy0_eq_dualityCharge,
      ← angMom0_eq_rotCharge, lagrangian0_apply, energy0_apply]
    ring
  refine hL ▸ (hhom.sub hqnorm).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [sub_apply, phaseGradCLM_apply, inner_zero_left, add_zero, inner_sub_left,
    real_inner_smul_left]
  ring

/-- Vanishing of `TauCeti.lagrangianVariation` of `lagrangianOrderPair k γ` under infinitesimal
`SO(2)` rotation. -/
theorem lagrangianVariation_lagrangianOrderPair_rot90 (k : ℕ) (γ t : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    TauCeti.lagrangianVariation (fun _ ↦ lagrangianOrderPair k γ)
      (rot90.toContinuousLinearMap ∘ Prod.snd) t (q, v) = 0 :=
  TauCeti.lagrangianVariation_comp_snd_eq_zero so2Rot_zero hasDerivAt_so2Rot
    (hasFDerivAt_lagrangianOrderPair k γ hpos).differentiableAt
    (Filter.Eventually.of_forall fun θ ↦ lagrangianOrder_so2Rot k γ θ q v)

/-- Canonical Noether energy $\partial_v L_k(q, v)(v) - L_k(q, v)$ equals `energyOrder k γ q v`
on $E_0^2 - J_0^2 > 0$. -/
theorem energy_lagrangianOrderPair_eq_energyOrder (k : ℕ) (γ : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    fderiv ℝ (fun u ↦ lagrangianOrderPair k γ (q, u)) v v - lagrangianOrderPair k γ (q, v) =
      energyOrder k γ q v := by
  have hv := (hasFDerivAt_slice_p_of_phaseGrad (F := fun a b ↦ lagrangianOrderPair k γ (a, b))
    (hasFDerivAt_lagrangianOrderPair k γ hpos)).fderiv
  rw [hv, InnerProductSpace.toDual_apply_apply, lagrangianOrderPair_apply, lagrangianOrder_apply,
    energyOrder_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm v (rot90 q), ← angMom0_apply, lagrangian0_apply,
    energy0_apply]
  set Δ := Real.sqrt (((1 / 2 : ℝ) * (‖v‖ ^ 2 + ‖q‖ ^ 2)) ^ 2 - angMom0 q v ^ 2)
  have hpos' : 0 < ((1 / 2 : ℝ) * (‖v‖ ^ 2 + ‖q‖ ^ 2)) ^ 2 - angMom0 q v ^ 2 := by
    simpa [energy0_apply] using hpos
  have hΔ_ne : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos')
  have hΔ2 : Δ ^ 2 = ((1 / 2 : ℝ) * (‖v‖ ^ 2 + ‖q‖ ^ 2)) ^ 2 - angMom0 q v ^ 2 :=
    Real.sq_sqrt (le_of_lt hpos')
  field_simp [hΔ_ne]
  ring_nf
  rw [hΔ2]
  ring

/-- Conservation of `energyOrder k` along Euler–Lagrange curves of `lagrangianOrderPair k γ`. -/
theorem energyOrder_eq_of_eulerLagrange (k : ℕ) (γ : ℝ) {q v : ℝ → Vec2}
    (hpos : ∀ r, 0 < energy0 (q r) (v r) ^ 2 - angMom0 (q r) (v r) ^ 2)
    (hq : ∀ t, HasDerivAt q (v t) t)
    (hEL : ∀ t, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ lagrangianOrderPair k γ (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ lagrangianOrderPair k γ (y, v t)) (q t)) t)
    (hv : ∀ t, DifferentiableAt ℝ v t) (s t : ℝ) :
    energyOrder k γ (q s) (v s) = energyOrder k γ (q t) (v t) := by
  rw [← energy_lagrangianOrderPair_eq_energyOrder k γ (hpos s),
    ← energy_lagrangianOrderPair_eq_energyOrder k γ (hpos t)]
  exact TauCeti.energy_eq_of_eulerLagrange hq hEL
    (fun r ↦ (hasFDerivAt_lagrangianOrderPair k γ (hpos r)).differentiableAt) hv s t

/-- Rotational `TauCeti.noetherCharge` of `lagrangianOrderPair k γ` equals `angMomOrder k γ q v`
on $E_0^2 - J_0^2 > 0$. -/
theorem noetherCharge_lagrangianOrderPair_rot90 (k : ℕ) (γ t : ℝ) {q v : Vec2}
    (hpos : 0 < energy0 q v ^ 2 - angMom0 q v ^ 2) :
    TauCeti.noetherCharge (fun _ ↦ lagrangianOrderPair k γ)
      (rot90.toContinuousLinearMap ∘ Prod.snd) 0 t (q, v) = angMomOrder k γ q v := by
  have hv := (hasFDerivAt_slice_p_of_phaseGrad (F := fun a b ↦ lagrangianOrderPair k γ (a, b))
    (hasFDerivAt_lagrangianOrderPair k γ hpos)).fderiv
  rw [TauCeti.noetherCharge_apply, Pi.zero_apply, sub_zero, Function.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  dsimp only
  rw [hv, InnerProductSpace.toDual_apply_apply,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_rot90, ← angMom0_apply, angMomOrder_apply, lagrangian0_apply, energy0_apply]
  ring

/-- Derivative zero of `angMomOrder k` along Euler–Lagrange curves of `lagrangianOrderPair k γ`. -/
theorem hasDerivAt_angMomOrder_of_eulerLagrange (k : ℕ) (γ : ℝ) {q v : ℝ → Vec2} {t : ℝ}
    (hpos : ∀ᶠ s in 𝓝 t, 0 < energy0 (q s) (v s) ^ 2 - angMom0 (q s) (v s) ^ 2)
    (hq : HasDerivAt q (v t) t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ lagrangianOrderPair k γ (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ lagrangianOrderPair k γ (y, v t)) (q t)) t) :
    HasDerivAt (fun s ↦ angMomOrder k γ (q s) (v s)) 0 t := by
  have hξ : DifferentiableAt ℝ (rot90.toContinuousLinearMap ∘ Prod.snd : ℝ × Vec2 → Vec2)
      (t, q t) :=
    (rot90.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ Vec2)).differentiableAt
  have hsym : TauCeti.lagrangianVariation (fun _ ↦ lagrangianOrderPair k γ)
      (rot90.toContinuousLinearMap ∘ Prod.snd) t (q t, v t) =
      fderiv ℝ (0 : ℝ × Vec2 → ℝ) (t, q t) (1, v t) := by
    rw [lagrangianVariation_lagrangianOrderPair_rot90 k γ t hpos.self_of_nhds]; simp
  refine (TauCeti.hasDerivAt_noetherCharge hq hEL
    (hasFDerivAt_lagrangianOrderPair k γ hpos.self_of_nhds).differentiableAt hξ
    (differentiableAt_const 0) hsym).congr_of_eventuallyEq
      (hpos.mono fun s hs ↦ (noetherCharge_lagrangianOrderPair_rot90 k γ s hs).symm)

/-- Global conservation of `angMomOrder k` along Euler–Lagrange curves of
`lagrangianOrderPair k γ`. -/
theorem angMomOrder_eq_of_eulerLagrange (k : ℕ) (γ : ℝ) {q v : ℝ → Vec2}
    (hpos : ∀ r, 0 < energy0 (q r) (v r) ^ 2 - angMom0 (q r) (v r) ^ 2)
    (hq : ∀ t, HasDerivAt q (v t) t)
    (hEL : ∀ t, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ lagrangianOrderPair k γ (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ lagrangianOrderPair k γ (y, v t)) (q t)) t) (s t : ℝ) :
    angMomOrder k γ (q s) (v s) = angMomOrder k γ (q t) (v t) := by
  have hd (r : ℝ) : HasDerivAt (fun u ↦ angMomOrder k γ (q u) (v u)) 0 r :=
    hasDerivAt_angMomOrder_of_eulerLagrange k γ (Filter.Eventually.of_forall hpos) (hq r) (hEL r)
  exact is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) s t

end Papers.arxiv_2209_06296
