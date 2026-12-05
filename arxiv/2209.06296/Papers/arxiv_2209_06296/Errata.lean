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

public import Papers.arxiv_2209_06296.DynamicalProperties
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2209.06296v1`

This module formalizes compiling counterexamples on genuine canonical carriers satisfying all
standing paper assumptions for every statement discrepancy identified in `arXiv:2209.06296v1`
(`2209.06296v1.tex`) under standard Lean axioms. See
`Papers/arxiv_2209_06296/README.md` for line-by-line documentation and cross-references to the
repaired theorems.

## Main declarations

* `Papers.arxiv_2209_06296.erratum_L224_mom_rotCharge_sign`: sign discrepancy in
  $[p^i, j_0]$ (`2209.06296v1.tex:224`).
* `Papers.arxiv_2209_06296.erratum_L397_linearized_ode_dot`: extraneous time-derivative dot in
  $\dot{z}^a = D^{ab} z_0^b$ (`2209.06296v1.tex:397`).
* `Papers.arxiv_2209_06296.erratum_L604_lagrangian_two_mul_sign`: sign discrepancy in the
  $2\gamma$ Lagrangian gradient-norm identity (`2209.06296v1.tex:604`, Footnote 2).
* `Papers.arxiv_2209_06296.erratum_L818_hannay_angle_sign`,
  `erratum_L818_hannay_angle_sign_witness`: sign discrepancy in the configuration-space Hannay
  angle $\Theta_H$ (`2209.06296v1.tex:818`).
* `Papers.arxiv_2209_06296.erratum_L822_covDeriv_connection_arg`,
  `erratum_L826_covDeriv_lagrangian_factor`: connection vector argument in $Dv^i$ and missing
  $\frac{1}{2}$ factors in $L$ (`2209.06296v1.tex:822, 826`).
* `Papers.arxiv_2209_06296.erratum_L974_momentum_continuity_missing_dot`: omitted time-derivative
  dot on $\mathcal{P}_i$ (`2209.06296v1.tex:974`).
* `Papers.arxiv_2209_06296.erratum_L979_stress_tensor_index_swap`,
  `erratum_L979_momentum_continuity_fails`: asymmetric $H^i B_j$ index placement breaking symmetry
  and momentum continuity (`2209.06296v1.tex:979`).
* `Papers.arxiv_2209_06296.erratum_L1094_gaillard_zumino_factor`,
  `erratum_L1099_factorized_gaillard_zumino_factor`: extraneous factor of $4$ in the 4D
  Gaillard–Zumino duality PDEs (`2209.06296v1.tex:1094, 1099`).
-/

public section

namespace Papers.arxiv_2209_06296

open scoped RealInnerProductSpace Matrix
open ContinuousLinearMap (fst snd)

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)

private theorem norm_sq_eq_three_err (u : Vec3) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

private theorem inner_eq_three_err (u v : Vec3) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, mul_comm, add_assoc]

/-- Discrepancy 1 (`2209.06296v1.tex:224`): `[p^i, j_0]` is printed as `-\epsilon^{ij} p^j`,
whereas `poissonBracket_momObs_rotCharge` proves `[p^i, j_0] = +\epsilon^{ij} p^j`. Counterexample
on the regular locus $s_0^2 - j_0^2 > 0$. -/
theorem erratum_L224_mom_rotCharge_sign :
    let q₀ : Vec2 := !₂[2, 0]
    let p₀ : Vec2 := !₂[0, 1]
    0 < dualityCharge q₀ p₀ ^ 2 - rotCharge q₀ p₀ ^ 2 ∧
      TauCeti.strongDualCotangentSymplecticForm.poissonBracket
          (momObs 0) (cotangentObs rotCharge) (toCotangent q₀ p₀) ≠
        -(rot90 p₀ 0) := by
  intro q₀ p₀
  have hs : dualityCharge q₀ p₀ = 5 / 2 := by
    rw [dualityCharge_apply, norm_sq_eq_two, norm_sq_eq_two]; simp [q₀, p₀]; norm_num
  have hj : rotCharge q₀ p₀ = -2 := by
    rw [rotCharge_apply, inner_rot90_eq_two]; simp [q₀, p₀]
  refine ⟨by rw [hs, hj]; norm_num, ?_⟩
  rw [poissonBracket_momObs_rotCharge]
  simp [p₀]; norm_num

/-- Discrepancy 2 (`2209.06296v1.tex:397`): $\dot{z}^a = D^{ab} z_0^b$ with $D = e^{Ct}$ has an
extraneous time-derivative dot on the left-hand side; $z(t) = D(t) z_0$ satisfies
$\dot{z}(t) = C D(t) z_0$ (`hasDerivAt_hamPropD_mulVec`). Counterexample at $t = 0$ on regular
phase-space data for every $\gamma \in \mathbb{R}$. -/
theorem erratum_L397_linearized_ode_dot (γ : ℝ) :
    let q₀ : Vec2 := !₂[2, 0]
    let p₀ : Vec2 := !₂[0, 1]
    let z₀ := phaseVec p₀ q₀
    let D := fun t ↦ hamPropD (freqA γ q₀ p₀) (freqB γ q₀ p₀) t
    0 < dualityCharge q₀ p₀ ^ 2 - rotCharge q₀ p₀ ^ 2 ∧
      deriv (fun t ↦ (D t *ᵥ z₀) (Sum.inr 0)) 0 ≠ (D 0 *ᵥ z₀) (Sum.inr 0) := by
  intro q₀ p₀ z₀ D
  have hs : dualityCharge q₀ p₀ = 5 / 2 := by
    rw [dualityCharge_apply, norm_sq_eq_two, norm_sq_eq_two]; simp [q₀, p₀]; norm_num
  have hj : rotCharge q₀ p₀ = -2 := by
    rw [rotCharge_apply, inner_rot90_eq_two]; simp [q₀, p₀]
  refine ⟨by rw [hs, hj]; norm_num, ?_⟩
  have hz : HasDerivAt (fun t ↦ (D t *ᵥ z₀) (Sum.inr 0))
      ((hamMatrixC (freqA γ q₀ p₀) (freqB γ q₀ p₀) *ᵥ (D 0 *ᵥ z₀)) (Sum.inr 0)) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)
      (Sum.inr 0)).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_hamPropD_mulVec (freqA γ q₀ p₀) (freqB γ q₀ p₀) z₀ 0)
  have hrhs : (D 0 *ᵥ z₀) (Sum.inr 0) = 2 := by
    dsimp only [D]
    rw [hamPropD_zero, Matrix.one_mulVec]
    simp [z₀, q₀]
  have hlhs : deriv (fun t ↦ (D t *ᵥ z₀) (Sum.inr 0)) 0 = 0 := by
    dsimp only [D]
    rw [hz.deriv]
    dsimp only [D]
    rw [hamPropD_zero, Matrix.one_mulVec]
    dsimp only [z₀]
    rw [hamMatrixC_mulVec_phaseVec, phaseVec_inr]
    simp [q₀, p₀]
  rw [hlhs, hrhs]
  norm_num

/-- Discrepancy 3 (`2209.06296v1.tex:604`, Footnote 2): the Lagrangian $2\gamma$ gradient-norm
identity is printed with leading coefficient $-1/2$, whereas the exact formula proved in
`deformedLagrangian_two_mul_eq_norm_grad` has $+1/2$. Counterexample for every $\gamma \ge 0$ on
$E_0^2 - J_0^2 > 0$. -/
theorem erratum_L604_lagrangian_two_mul_sign {γ : ℝ} (hγ : 0 ≤ γ) :
    let q₀ : Vec2 := !₂[1, 0]
    let v₀ : Vec2 := !₂[0, 2]
    0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2 ∧ 0 < coeffC1 γ q₀ v₀ ∧
      deformedLagrangian (2 * γ) q₀ v₀ ≠
        -(1 / 2 : ℝ) *
          (‖(InnerProductSpace.toDual ℝ Vec2).symm
              (fderiv ℝ (fun u ↦ deformedLagrangian γ q₀ u) v₀)‖ ^ 2 -
            ‖(InnerProductSpace.toDual ℝ Vec2).symm
              (fderiv ℝ (fun y ↦ deformedLagrangian γ y v₀) q₀)‖ ^ 2) := by
  intro q₀ v₀
  have hE0 : energy0 q₀ v₀ = 5 / 2 := by
    rw [energy0_apply, norm_sq_eq_two, norm_sq_eq_two]; simp [q₀, v₀]; norm_num
  have hJ0 : angMom0 q₀ v₀ = -2 := by
    rw [angMom0_apply, inner_rot90_eq_two]; simp [q₀, v₀]
  have hL0 : lagrangian0 q₀ v₀ = 3 / 2 := by
    rw [lagrangian0_apply, norm_sq_eq_two, norm_sq_eq_two]; simp [q₀, v₀]; norm_num
  have hpos : 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2 := by rw [hE0, hJ0]; norm_num
  have hc1 : 0 < coeffC1 γ q₀ v₀ := coeffC1_pos_of_nonneg hγ q₀ v₀
  refine ⟨hpos, hc1, ?_⟩
  have hgrad := deformedLagrangian_two_mul_eq_norm_grad γ hpos
  have hL_pos : 0 < deformedLagrangian (2 * γ) q₀ v₀ := by
    have hΔ : Real.sqrt (energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2) = 3 / 2 := by
      rw [hE0, hJ0, show (5 / 2 : ℝ) ^ 2 - (-2) ^ 2 = (3 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [deformedLagrangian_apply, hΔ, hL0]
    have hsum : Real.cosh (2 * γ) + Real.sinh (2 * γ) = Real.exp (2 * γ) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    linarith [Real.exp_pos (2 * γ)]
  intro heq
  have hneg : -(1 / 2 : ℝ) *
      (‖(InnerProductSpace.toDual ℝ Vec2).symm
          (fderiv ℝ (fun u ↦ deformedLagrangian γ q₀ u) v₀)‖ ^ 2 -
        ‖(InnerProductSpace.toDual ℝ Vec2).symm
          (fderiv ℝ (fun y ↦ deformedLagrangian γ y v₀) q₀)‖ ^ 2) =
      -deformedLagrangian (2 * γ) q₀ v₀ := by
    linarith [hgrad]
  linarith

/-- Discrepancy 4 (`2209.06296v1.tex:818`): the configuration-space Hannay angle is printed as
$2\pi(1 - \frac{\rho\sinh\gamma}{\sqrt{\sigma^2-\rho^2}})$, whereas $C_2 = -B/A$ implies
$\Theta_H = 2\pi(1 + \frac{\rho\sinh\gamma}{\sqrt{\sigma^2-\rho^2}})$
(`hannayAngle_lagrangianMomentum`). Disproved for every $\gamma \ne 0$ and every regular pair with
$C_1 > 0$ and $\rho \ne 0$. -/
theorem erratum_L818_hannay_angle_sign {γ : ℝ} (hγ : γ ≠ 0) {q₀ v₀ : Vec2}
    (hpos : 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2) (hc1 : 0 < coeffC1 γ q₀ v₀)
    (hJ : angMom0 q₀ v₀ ≠ 0) :
    hannayAngle γ q₀ (lagrangianMomentum γ q₀ v₀) ≠
      2 * Real.pi * (1 - angMom0 q₀ v₀ * Real.sinh γ /
        Real.sqrt (energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2)) := by
  rw [(hannayAngle_lagrangianMomentum γ hpos hc1).2]
  intro heq
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h1 := mul_left_cancel₀ hpi heq
  have hsh : Real.sinh γ ≠ 0 := by simpa [Real.sinh_eq_zero] using hγ
  have hΔ : Real.sqrt (energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hpos)
  exact div_ne_zero (mul_ne_zero hJ hsh) hΔ (by linarith)

/-- Concrete intended-domain witness of Discrepancy 4 (`2209.06296v1.tex:818`) for all $\gamma > 0$
at $(q_0, v_0) = ((1, 0), (0, 1/2))$. -/
theorem erratum_L818_hannay_angle_sign_witness {γ : ℝ} (hγ : 0 < γ) :
    let q₀ : Vec2 := !₂[1, 0]
    let v₀ : Vec2 := !₂[0, 1 / 2]
    0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2 ∧ 0 < coeffC1 γ q₀ v₀ ∧
      angMom0 q₀ v₀ ≠ 0 ∧
      hannayAngle γ q₀ (lagrangianMomentum γ q₀ v₀) ≠
        2 * Real.pi * (1 - angMom0 q₀ v₀ * Real.sinh γ /
          Real.sqrt (energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2)) := by
  intro q₀ v₀
  have hE0 : energy0 q₀ v₀ = 5 / 8 := by
    rw [energy0_apply, norm_sq_eq_two, norm_sq_eq_two]; simp [q₀, v₀]; norm_num
  have hJ0 : angMom0 q₀ v₀ = -1 / 2 := by
    rw [angMom0_apply, inner_rot90_eq_two]; simp [q₀, v₀]; norm_num
  have hpos : 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2 := by rw [hE0, hJ0]; norm_num
  have hc1 : 0 < coeffC1 γ q₀ v₀ := coeffC1_pos_of_nonneg (le_of_lt hγ) q₀ v₀
  have hJ : angMom0 q₀ v₀ ≠ 0 := by rw [hJ0]; norm_num
  exact ⟨hpos, hc1, hJ, erratum_L818_hannay_angle_sign (ne_of_gt hγ) hpos hc1 hJ⟩

/-- Discrepancy 5 (`2209.06296v1.tex:822`): the covariant derivative formula prints
$Dv^i = \dot{v}^i + \frac{C_2}{C_1}\epsilon^{ij} q^j$ with $q^j$ in place of the differentiated
vector $v^j$. Along the exact nonlinear solution `(lagrangianSolQ, lagrangianSolV)` from
$(q_0, v_0) = ((1, 0), (0, 1/2))$ for any $\gamma > 0$, this expression differs from
`covDerivCurve C₁ C₂ v 0` and fails $D(Dq) = -(C_1^2)^{-1} q$ when applied to $Dq$. -/
theorem erratum_L822_covDeriv_connection_arg {γ : ℝ} (hγ : 0 < γ) :
    let q₀ : Vec2 := !₂[1, 0]
    let v₀ : Vec2 := !₂[0, 1 / 2]
    let C₁ := coeffC1 γ q₀ v₀
    let C₂ := coeffC2 γ q₀ v₀
    let q := lagrangianSolQ γ q₀ v₀
    let v := lagrangianSolV γ q₀ v₀
    0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2 ∧ 0 < C₁ ∧ C₂ ≠ 0 ∧
      deriv v 0 + (C₂ / C₁) • rot90 (q 0) ≠ covDerivCurve C₁ C₂ v 0 ∧
      deriv (covDerivCurve C₁ C₂ q) 0 + (C₂ / C₁) • rot90 (q 0) ≠ -((C₁ ^ 2)⁻¹ • q 0) := by
  intro q₀ v₀ C₁ C₂ q v
  have hE0 : energy0 q₀ v₀ = 5 / 8 := by
    rw [energy0_apply, norm_sq_eq_two, norm_sq_eq_two]; simp [q₀, v₀]; norm_num
  have hJ0 : angMom0 q₀ v₀ = -1 / 2 := by
    rw [angMom0_apply, inner_rot90_eq_two]; simp [q₀, v₀]; norm_num
  have hpos : 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2 := by rw [hE0, hJ0]; norm_num
  have hc1 : 0 < C₁ := coeffC1_pos_of_nonneg (le_of_lt hγ) q₀ v₀
  have hsh : Real.sinh γ ≠ 0 := by simpa [Real.sinh_eq_zero] using ne_of_gt hγ
  have hc2 : C₂ ≠ 0 := by
    dsimp only [C₂]
    rw [coeffC2_apply, hJ0, neg_ne_zero]
    have hpos' : 0 < energy0 q₀ v₀ ^ 2 - (-1 / 2 : ℝ) ^ 2 := by rw [← hJ0]; exact hpos
    exact div_ne_zero (mul_ne_zero (by norm_num) hsh) (ne_of_gt (Real.sqrt_pos.mpr hpos'))
  have hratio : C₂ / C₁ ≠ 0 := div_ne_zero hc2 (ne_of_gt hc1)
  have hq0 : q 0 = q₀ := lagrangianSolQ_zero γ q₀ v₀
  have hv0 : v 0 = v₀ := lagrangianSolV_zero γ (ne_of_gt hc1)
  refine ⟨hpos, hc1, hc2, ?_, ?_⟩
  · intro heq
    rw [covDerivCurve_apply] at heq
    have hsm := add_left_cancel heq
    have hrot : rot90 (q 0) = rot90 (v 0) := smul_right_injective Vec2 hratio hsm
    have hqv : q 0 = v 0 := rot90.injective hrot
    have h0 := congr_arg (fun w : Vec2 ↦ w 0) hqv
    rw [hq0, hv0] at h0
    simp [q₀, v₀] at h0
  · intro heq
    have htrue := covDeriv_twice_lagrangianSolQ γ (ne_of_gt hc1) 0
    rw [covDerivCurve_apply] at htrue
    have hsm : (C₂ / C₁) • rot90 (q 0) = (C₂ / C₁) • rot90 (covDerivCurve C₁ C₂ q 0) := by
      have := heq.trans htrue.symm
      exact add_left_cancel this
    have hqcov : q 0 = covDerivCurve C₁ C₂ q 0 :=
      rot90.injective (smul_right_injective Vec2 hratio hsm)
    rw [covDerivCurve_lagrangianSolQ, covDerivVec_apply, lagrangianSolQ_zero,
      lagrangianSolV_zero γ (ne_of_gt hc1)] at hqcov
    have h0 := congr_arg (fun w : Vec2 ↦ w 0) hqcov
    rw [hq0] at h0
    simp [q₀, v₀] at h0

/-- Discrepancy 6 (`2209.06296v1.tex:826`): the covariant-derivative Lagrangian formula prints
$L = C_1 \|Dq\|^2 - \frac{1}{C_1} \|q\|^2$, omitting the factor $\frac{1}{2}$ from
`deformedLagrangian_eq_covDerivVec`. Counterexample for every $\gamma \ge 0$. -/
theorem erratum_L826_covDeriv_lagrangian_factor {γ : ℝ} (hγ : 0 ≤ γ) :
    let q₀ : Vec2 := !₂[1, 0]
    let v₀ : Vec2 := !₂[0, 2]
    0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2 ∧ 0 < coeffC1 γ q₀ v₀ ∧
      deformedLagrangian γ q₀ v₀ ≠
        coeffC1 γ q₀ v₀ * ‖covDerivVec (coeffC1 γ q₀ v₀) (coeffC2 γ q₀ v₀) q₀ v₀‖ ^ 2 -
          (coeffC1 γ q₀ v₀)⁻¹ * ‖q₀‖ ^ 2 := by
  intro q₀ v₀
  have hE0 : energy0 q₀ v₀ = 5 / 2 := by
    rw [energy0_apply, norm_sq_eq_two, norm_sq_eq_two]; simp [q₀, v₀]; norm_num
  have hJ0 : angMom0 q₀ v₀ = -2 := by
    rw [angMom0_apply, inner_rot90_eq_two]; simp [q₀, v₀]
  have hL0 : lagrangian0 q₀ v₀ = 3 / 2 := by
    rw [lagrangian0_apply, norm_sq_eq_two, norm_sq_eq_two]; simp [q₀, v₀]; norm_num
  have hpos : 0 < energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2 := by rw [hE0, hJ0]; norm_num
  have hc1 : 0 < coeffC1 γ q₀ v₀ := coeffC1_pos_of_nonneg hγ q₀ v₀
  refine ⟨hpos, hc1, ?_⟩
  have hcov := deformedLagrangian_eq_covDerivVec γ hpos (ne_of_gt hc1)
  have hL_pos : 0 < deformedLagrangian γ q₀ v₀ := by
    have hΔ : Real.sqrt (energy0 q₀ v₀ ^ 2 - angMom0 q₀ v₀ ^ 2) = 3 / 2 := by
      rw [hE0, hJ0, show (5 / 2 : ℝ) ^ 2 - (-2) ^ 2 = (3 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [deformedLagrangian_apply, hΔ, hL0]
    have hsum : Real.cosh γ + Real.sinh γ = Real.exp γ := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    linarith [Real.exp_pos γ]
  intro heq
  have h2 : coeffC1 γ q₀ v₀ * ‖covDerivVec (coeffC1 γ q₀ v₀) (coeffC2 γ q₀ v₀) q₀ v₀‖ ^ 2 -
      (coeffC1 γ q₀ v₀)⁻¹ * ‖q₀‖ ^ 2 = 2 * deformedLagrangian γ q₀ v₀ := by
    rw [hcov]
    field_simp [ne_of_gt hc1]
  linarith

/-- Discrepancy 7 (`2209.06296v1.tex:974`): the momentum continuity law omits the time-derivative
dot on $\mathcal{P}_i$. On any constant uniform non-collinear solution of sourceless 3D ModMax
electrodynamics, the spatial stress divergence vanishes identically while $\mathcal{P}_2 = 2 \ne 0$,
disproving $\mathcal{P}_i = -\partial_j T^j_{\ i}$ for both `emStressTensor` and
`canonicalEmStressTensor`. -/
theorem erratum_L974_momentum_continuity_missing_dot (γ : ℝ) :
    let D₀ : Vec3 := WithLp.toLp 2 ![1, 0, 0]
    let B₀ : Vec3 := WithLp.toLp 2 ![0, 2, 0]
    let D : ℝ → Vec3 → Vec3 := fun _ _ ↦ D₀
    let B : ℝ → Vec3 → Vec3 := fun _ _ ↦ B₀
    0 < modMaxS D₀ B₀ ^ 2 - modMaxP D₀ B₀ ^ 2 ∧ 0 < modMaxP D₀ B₀ ∧
      SatisfiesSourcelessMaxwell (modMaxHamiltonian3D γ) D B ∧
      emMomentumDensity (D 0 0) (B 0 0) 2 ≠
        -∑ j : Fin 3,
          fderiv ℝ (fun y ↦ emStressTensor (modMaxHamiltonian3D γ) (D 0 y) (B 0 y) j 2) 0
            (EuclideanSpace.single j 1) ∧
      emMomentumDensity (D 0 0) (B 0 0) 2 ≠
        -∑ j : Fin 3,
          fderiv ℝ (fun y ↦ canonicalEmStressTensor (modMaxHamiltonian3D γ) (D 0 y) (B 0 y) j 2) 0
            (EuclideanSpace.single j 1) := by
  intro D₀ B₀ D B
  have hD : ‖D₀‖ ^ 2 = 1 := by
    rw [norm_sq_eq_three_err]; simp [D₀]
  have hB : ‖B₀‖ ^ 2 = 4 := by
    rw [norm_sq_eq_three_err]; simp [B₀]; norm_num
  have hP0 : ‖cross3 D₀ B₀‖ ^ 2 = 4 := by
    rw [norm_sq_eq_three_err]
    simp [D₀, B₀, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; norm_num
  have hS : modMaxS D₀ B₀ = 5 / 2 := by rw [modMaxS_apply, hD, hB]; norm_num
  have hP : modMaxP D₀ B₀ = 2 := by
    rw [modMaxP_apply, ← Real.sqrt_sq (norm_nonneg _), hP0, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hreg : 0 < modMaxS D₀ B₀ ^ 2 - modMaxP D₀ B₀ ^ 2 := by rw [hS, hP]; norm_num
  have hp : 0 < modMaxP D₀ B₀ := by rw [hP]; norm_num
  have hMax : SatisfiesSourcelessMaxwell (modMaxHamiltonian3D γ) D B := by
    rw [satisfiesSourcelessMaxwell_iff]
    intro t x
    have hzero : ∀ (v : Vec3) (y : Vec3),
        spatialDiv (fun _ ↦ v) y = 0 ∧ spatialCurl (fun _ ↦ v) y = 0 := fun v y ↦ by
      refine ⟨by simp [spatialDiv_apply], ?_⟩
      ext k; fin_cases k <;> simp [spatialCurl_apply_zero, spatialCurl_apply_one,
        spatialCurl_apply_two]
    simp only [D, B, deriv_const]
    exact ⟨by simp [(hzero _ x).2], (hzero _ x).1, by simp [(hzero _ x).2], (hzero _ x).1⟩
  have hMom : emMomentumDensity (D 0 0) (B 0 0) 2 = 2 := by
    simp [D, B, D₀, B₀, emMomentumDensity_apply, cross3_apply_two]
  refine ⟨hreg, hp, hMax, ?_, ?_⟩ <;>
  · rw [hMom]; simp [D, B]

/-- Discrepancy 8a (`2209.06296v1.tex:979`): replacing $B^i H_j$ by $H^i B_j$ in $T^i_{\ j}$ makes
the stress tensor asymmetric for rotation-invariant `modMaxHamiltonian3D γ` whenever $\gamma \ne 0$,
whereas `canonicalEmStressTensor` is always symmetric (`canonicalEmStressTensor_isSymm_iff` and
`cross3_add_eq_zero_of_isRotationInvariantH`). -/
theorem erratum_L979_stress_tensor_index_swap {γ : ℝ} (hγ : γ ≠ 0) :
    let D₀ : Vec3 := WithLp.toLp 2 ![1, 0, 0]
    let B₀ : Vec3 := WithLp.toLp 2 ![1, 1, 0]
    0 < modMaxS D₀ B₀ ^ 2 - modMaxP D₀ B₀ ^ 2 ∧ 0 < modMaxP D₀ B₀ ∧
      IsRotationInvariantH (modMaxHamiltonian3D γ) ∧
      ¬ (emStressTensor (modMaxHamiltonian3D γ) D₀ B₀).IsSymm := by
  intro D₀ B₀
  have hD : ‖D₀‖ ^ 2 = 1 := by
    rw [norm_sq_eq_three_err]; simp [D₀]
  have hB : ‖B₀‖ ^ 2 = 2 := by
    rw [norm_sq_eq_three_err]; simp [B₀]; norm_num
  have hP0 : ‖cross3 D₀ B₀‖ ^ 2 = 1 := by
    rw [norm_sq_eq_three_err]
    simp [D₀, B₀, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  have hS : modMaxS D₀ B₀ = 3 / 2 := by rw [modMaxS_apply, hD, hB]; norm_num
  have hP : modMaxP D₀ B₀ = 1 := by
    rw [modMaxP_apply, ← Real.sqrt_sq (norm_nonneg _), hP0, Real.sqrt_one]
  have hreg : 0 < modMaxS D₀ B₀ ^ 2 - modMaxP D₀ B₀ ^ 2 := by rw [hS, hP]; norm_num
  have hp : 0 < modMaxP D₀ B₀ := by rw [hP]; norm_num
  have hrot : IsRotationInvariantH (modMaxHamiltonian3D γ) := by
    rw [isRotationInvariantH_iff]
    intro Q hQ D B
    have hmS : modMaxS (Q D) (Q B) = modMaxS D B := by
      simp [modMaxS_apply, Q.norm_map]
    have hmP : modMaxP (Q D) (Q B) = modMaxP D B := by
      simp [modMaxP_apply, ← hQ D B, Q.norm_map]
    rw [modMaxHamiltonian3D_apply, hmS, hmP, modMaxHamiltonian3D_apply]
  refine ⟨hreg, hp, hrot, ?_⟩
  have hdiff : DifferentiableAt ℝ (Function.uncurry (modMaxHamiltonian3D γ)) (D₀, B₀) := by
    have heq : Function.uncurry (modMaxHamiltonian3D γ) = fun x : Vec3 × Vec3 ↦
        (1 / 2 : ℝ) * Real.cosh γ * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) -
          (1 / 2 : ℝ) * Real.sinh γ *
            Real.sqrt ((‖x.1‖ ^ 2 - ‖x.2‖ ^ 2) ^ 2 + 4 * ⟪x.1, x.2⟫ ^ 2) := by
      ext ⟨D, B⟩; exact modMaxHamiltonian3D_eq_inner_form γ D B
    rw [heq]
    have h1 : DifferentiableAt ℝ (fun x : Vec3 × Vec3 ↦ ‖x.1‖ ^ 2) (D₀, B₀) :=
      ((hasStrictFDerivAt_norm_sq D₀).comp (D₀, B₀)
        (fst ℝ Vec3 Vec3).hasStrictFDerivAt).differentiableAt
    have h2 : DifferentiableAt ℝ (fun x : Vec3 × Vec3 ↦ ‖x.2‖ ^ 2) (D₀, B₀) :=
      ((hasStrictFDerivAt_norm_sq B₀).comp (D₀, B₀)
        (snd ℝ Vec3 Vec3).hasStrictFDerivAt).differentiableAt
    have h3 : DifferentiableAt ℝ (fun x : Vec3 × Vec3 ↦ ⟪x.1, x.2⟫) (D₀, B₀) :=
      ((fst ℝ Vec3 Vec3).differentiableAt.inner ℝ (snd ℝ Vec3 Vec3).differentiableAt)
    have hrad : (‖D₀‖ ^ 2 - ‖B₀‖ ^ 2) ^ 2 + 4 * ⟪D₀, B₀⟫ ^ 2 ≠ 0 := by
      have hinn : ⟪D₀, B₀⟫ = 1 := by rw [inner_eq_three_err]; simp [D₀, B₀]
      rw [hD, hB, hinn]; norm_num
    exact (((h1.add h2).const_mul _).sub
      (((((h1.sub h2).pow 2).add ((h3.pow 2).const_mul 4)).sqrt hrad).const_mul _))
  intro hsym
  rw [emStressTensor_isSymm_iff] at hsym
  have hadd := cross3_add_eq_zero_of_isRotationInvariantH hrot hdiff
  have hDE : cross3 D₀ (constitutiveE (modMaxHamiltonian3D γ) D₀ B₀) = 0 := by
    have h2 : (2 : ℝ) • cross3 D₀ (constitutiveE (modMaxHamiltonian3D γ) D₀ B₀) = 0 := by
      rw [hsym] at hadd
      rw [two_smul, hadd]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hE1 : constitutiveE (modMaxHamiltonian3D γ) D₀ B₀ 1 = 0 := by
    have hz := congr_arg (fun v : Vec3 ↦ v 2) hDE
    simpa [cross3_apply_two, D₀] using hz
  let e₁ : Vec3 := WithLp.toLp 2 ![0, 1, 0]
  have he1_inner : ⟪constitutiveE (modMaxHamiltonian3D γ) D₀ B₀, e₁⟫ = 0 := by
    rw [inner_eq_three_err, hE1]; simp [e₁]
  have hline : HasDerivAt (fun t : ℝ ↦ modMaxHamiltonian3D γ (D₀ + t • e₁) B₀)
      ⟪constitutiveE (modMaxHamiltonian3D γ) D₀ B₀, e₁⟫ 0 := by
    have hf1 : DifferentiableAt ℝ (fun D' ↦ modMaxHamiltonian3D γ D' B₀) D₀ :=
      (hdiff.hasFDerivAt.comp D₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) D₀ B₀) :
        HasFDerivAt (Function.uncurry (modMaxHamiltonian3D γ) ∘ fun e : Vec3 ↦ (e, B₀)) _
          D₀).differentiableAt
    have hf1_at : HasFDerivAt (fun D' ↦ modMaxHamiltonian3D γ D' B₀)
        (fderiv ℝ (fun D' ↦ modMaxHamiltonian3D γ D' B₀) D₀) (D₀ + (0 : ℝ) • e₁) := by
      rw [zero_smul, add_zero]
      exact hf1.hasFDerivAt
    have hlin : HasDerivAt (fun t : ℝ ↦ D₀ + t • e₁) e₁ 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_add D₀).congr_deriv (one_smul ℝ e₁)
    have hc := hf1_at.comp_hasDerivAt (0 : ℝ) hlin
    rw [inner_constitutiveE]
    exact hc
  have hcurve : (fun t : ℝ ↦ modMaxHamiltonian3D γ (D₀ + t • e₁) B₀) = fun t : ℝ ↦
      (1 / 2 : ℝ) * Real.cosh γ * (3 + t ^ 2) -
        (1 / 2 : ℝ) * Real.sinh γ * Real.sqrt ((t ^ 2 - 1) ^ 2 + 4 * (1 + t) ^ 2) := by
    ext t
    rw [modMaxHamiltonian3D_eq_inner_form]
    have hnt : ‖D₀ + t • e₁‖ ^ 2 = 1 + t ^ 2 := by
      rw [norm_sq_eq_three_err]; simp [D₀, e₁]
    have hit : ⟪D₀ + t • e₁, B₀⟫ = 1 + t := by
      rw [inner_eq_three_err]; simp [D₀, e₁, B₀]
    rw [hnt, hB, hit]
    ring_nf
  have hderiv_calc : HasDerivAt (fun t : ℝ ↦
      (1 / 2 : ℝ) * Real.cosh γ * (3 + t ^ 2) -
        (1 / 2 : ℝ) * Real.sinh γ * Real.sqrt ((t ^ 2 - 1) ^ 2 + 4 * (1 + t) ^ 2))
      (-(2 * Real.sinh γ / Real.sqrt 5)) 0 := by
    have harg : HasDerivAt (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2 + 4 * (1 + t) ^ 2) 8 0 := by
      have ha : HasDerivAt (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) 0 0 :=
        (((hasDerivAt_pow 2 (0 : ℝ)).sub_const 1).pow 2).congr_deriv (by norm_num)
      have hb : HasDerivAt (fun t : ℝ ↦ 4 * (1 + t) ^ 2) 8 0 :=
        ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).const_mul 4).congr_deriv (by norm_num)
      exact (ha.add hb).congr_deriv (by norm_num)
    have hsq : HasDerivAt (fun t : ℝ ↦ Real.sqrt ((t ^ 2 - 1) ^ 2 + 4 * (1 + t) ^ 2))
        (4 / Real.sqrt 5) 0 := by
      have h5 : ((0 : ℝ) ^ 2 - 1) ^ 2 + 4 * (1 + 0) ^ 2 = 5 := by norm_num
      have hs := (Real.hasDerivAt_sqrt (by rw [h5]; norm_num)).comp (0 : ℝ) harg
      rw [h5] at hs
      refine hs.congr_deriv ?_
      ring
    have hq : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cosh γ * (3 + t ^ 2)) 0 0 := by
      simpa using (((hasDerivAt_pow 2 (0 : ℝ)).const_add 3).const_mul ((1 / 2 : ℝ) * Real.cosh γ))
    refine (hq.sub (hsq.const_mul ((1 / 2 : ℝ) * Real.sinh γ))).congr_deriv ?_
    ring
  rw [hcurve, he1_inner] at hline
  have hval := hline.unique hderiv_calc
  have hsh : Real.sinh γ ≠ 0 := by simpa [Real.sinh_eq_zero] using hγ
  have h5_ne : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  exact div_ne_zero (mul_ne_zero two_ne_zero hsh) h5_ne (by linarith)

/-- Discrepancy 8b (`2209.06296v1.tex:979`): replacing $B^i H_j$ by $H^i B_j$ breaks momentum
continuity $\dot{\mathcal{P}}_i = -\partial_j T^j_{\ i}$ even on static solutions of smooth
rotation-invariant sourceless Maxwell theories (whereas `momentum_continuity_canonical` holds for
`canonicalEmStressTensor`). -/
theorem erratum_L979_momentum_continuity_fails :
    let ℋ : Vec3 → Vec3 → ℝ := fun D B ↦ (1 / 2 : ℝ) * ‖D + B‖ ^ 2
    let D : ℝ → Vec3 → Vec3 := fun _ x ↦ WithLp.toLp 2 ![x 1, x 0, 0]
    let B : ℝ → Vec3 → Vec3 := fun _ x ↦ WithLp.toLp 2 ![0, x 2, x 1]
    let x₀ : Vec3 := WithLp.toLp 2 ![0, 0, 1]
    IsRotationInvariantH ℋ ∧ ContDiff ℝ 2 (Function.uncurry ℋ) ∧
      SatisfiesSourcelessMaxwell ℋ D B ∧
      deriv (fun s ↦ emMomentumDensity (D s x₀) (B s x₀) 0) 0 ≠
        -∑ j : Fin 3, fderiv ℝ (fun y ↦ emStressTensor ℋ (D 0 y) (B 0 y) j 0) x₀
          (EuclideanSpace.single j 1) := by
  intro ℋ D B x₀
  have hrot : IsRotationInvariantH ℋ := by
    rw [isRotationInvariantH_iff]
    intro Q _ D' B'
    simp [ℋ, ← map_add, Q.norm_map]
  have hsm : ContDiff ℝ 2 (Function.uncurry ℋ) := by
    have heq : Function.uncurry ℋ = fun x : Vec3 × Vec3 ↦ (1 / 2 : ℝ) * ‖x.1 + x.2‖ ^ 2 := rfl
    rw [heq]
    exact contDiff_const.mul ((contDiff_fst.add contDiff_snd).norm_sq ℝ)
  have hEH : ∀ D' B', constitutiveE ℋ D' B' = D' + B' ∧ constitutiveH ℋ D' B' = D' + B' := by
    intro D' B'
    have hE' : HasFDerivAt (fun u ↦ ℋ u B') (InnerProductSpace.toDual ℝ Vec3 (D' + B')) D' := by
      have h1 : HasFDerivAt (fun u : Vec3 ↦ u + B') (ContinuousLinearMap.id ℝ Vec3) D' :=
        (hasFDerivAt_id D').add_const B'
      refine (((hasStrictFDerivAt_norm_sq (D' + B')).hasFDerivAt.comp D' h1).const_mul
        (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [smul_eq_mul]
    have hH' : HasFDerivAt (fun u ↦ ℋ D' u) (InnerProductSpace.toDual ℝ Vec3 (D' + B')) B' := by
      have h1 : HasFDerivAt (fun u : Vec3 ↦ D' + u) (ContinuousLinearMap.id ℝ Vec3) B' :=
        (hasFDerivAt_id B').const_add D'
      refine (((hasStrictFDerivAt_norm_sq (D' + B')).hasFDerivAt.comp B' h1).const_mul
        (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [smul_eq_mul]
    refine ⟨?_, ?_⟩
    · rw [constitutiveE_def]; dsimp only; rw [hE'.fderiv]
      exact (InnerProductSpace.toDual ℝ Vec3).symm_apply_apply _
    · rw [constitutiveH_def]; dsimp only; rw [hH'.fderiv]
      exact (InnerProductSpace.toDual ℝ Vec3).symm_apply_apply _
  have hproj (k : Fin 3) (x : Vec3) :
      HasFDerivAt (fun y : Vec3 ↦ y k) (EuclideanSpace.proj (𝕜 := ℝ) k) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  let L02 : Vec3 →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) 0 + EuclideanSpace.proj (𝕜 := ℝ) 2
  have hMax : SatisfiesSourcelessMaxwell ℋ D B := by
    rw [satisfiesSourcelessMaxwell_iff]
    intro t x
    have hcurl (f : Vec3 → Vec3) (h0 : f = fun y ↦ WithLp.toLp 2 ![y 1, y 0 + y 2, y 1]) :
        spatialCurl f x = 0 := by
      subst h0
      have hd02 : fderiv ℝ (fun y : Vec3 ↦ y 1) x (EuclideanSpace.single 2 1) = 0 := by
        rw [(hproj 1 x).fderiv]; simp
      have hd20 : fderiv ℝ (fun y : Vec3 ↦ y 1) x (EuclideanSpace.single 0 1) = 0 := by
        rw [(hproj 1 x).fderiv]; simp
      have hd21 : fderiv ℝ (fun y : Vec3 ↦ y 1) x (EuclideanSpace.single 1 1) = 1 := by
        rw [(hproj 1 x).fderiv]; simp
      have hd12 : fderiv ℝ (fun y : Vec3 ↦ y 0 + y 2) x (EuclideanSpace.single 2 1) = 1 := by
        change fderiv ℝ L02 x (EuclideanSpace.single 2 1) = 1
        rw [L02.hasFDerivAt.fderiv]; simp [L02]
      have hd10 : fderiv ℝ (fun y : Vec3 ↦ y 0 + y 2) x (EuclideanSpace.single 0 1) = 1 := by
        change fderiv ℝ L02 x (EuclideanSpace.single 0 1) = 1
        rw [L02.hasFDerivAt.fderiv]; simp [L02]
      ext k; fin_cases k
      · simp [spatialCurl_apply_zero, hd21, hd12]
      · simp [spatialCurl_apply_one, hd02, hd20]
      · simp [spatialCurl_apply_two, hd10, hd21]
    have hdivB : spatialDiv (B t) x = 0 := by
      simp [spatialDiv_apply, Fin.sum_univ_three, B, (hproj 2 x).fderiv, (hproj 1 x).fderiv]
    have hdivD : spatialDiv (D t) x = 0 := by
      simp [spatialDiv_apply, Fin.sum_univ_three, D, (hproj 1 x).fderiv, (hproj 0 x).fderiv]
    have hEeq : (fun y ↦ constitutiveE ℋ (D t y) (B t y)) =
        fun y ↦ WithLp.toLp 2 ![y 1, y 0 + y 2, y 1] := funext fun y ↦ by
      rw [(hEH _ _).1]; ext k; fin_cases k <;> simp [D, B]
    have hHeq : (fun y ↦ constitutiveH ℋ (D t y) (B t y)) =
        fun y ↦ WithLp.toLp 2 ![y 1, y 0 + y 2, y 1] := funext fun y ↦ by
      rw [(hEH _ _).2]; ext k; fin_cases k <;> simp [D, B]
    simp only [D, B, deriv_const]
    exact ⟨by rw [hEeq, hcurl _ rfl, neg_zero], hdivB, by rw [hHeq, hcurl _ rfl], hdivD⟩
  have hlhs : deriv (fun s ↦ emMomentumDensity (D s x₀) (B s x₀) 0) 0 = 0 := by
    simp [D, B, deriv_const]
  have hstress (j : Fin 3) (y : Vec3) :
      emStressTensor ℋ (D 0 y) (B 0 y) j 0 =
        if j = 0 then (1 / 2 : ℝ) * (y 0 + y 2) ^ 2
        else if j = 1 then -(y 0 * y 1) else 0 := by
    rw [emStressTensor_apply, (hEH (D 0 y) (B 0 y)).1, (hEH (D 0 y) (B 0 y)).2]
    have hdiag : ⟪D 0 y, D 0 y + B 0 y⟫ + ⟪D 0 y + B 0 y, B 0 y⟫ - ℋ (D 0 y) (B 0 y) =
        y 1 ^ 2 + (1 / 2 : ℝ) * (y 0 + y 2) ^ 2 := by
      rw [inner_eq_three_err, inner_eq_three_err, show ℋ (D 0 y) (B 0 y) =
        (1 / 2 : ℝ) * ‖D 0 y + B 0 y‖ ^ 2 from rfl, norm_sq_eq_three_err]
      simp [D, B]; ring
    fin_cases j
    · simp only [hdiag]; simp [D, B]; ring
    · simp [D, B]
    · simp [D, B]
  have h0 : fderiv ℝ (fun y ↦ emStressTensor ℋ (D 0 y) (B 0 y) 0 0) x₀
      (EuclideanSpace.single 0 1) = 1 := by
    have heq : (fun y ↦ emStressTensor ℋ (D 0 y) (B 0 y) 0 0) =
        fun y ↦ (1 / 2 : ℝ) * (L02 y) ^ 2 := funext fun y ↦ by
      rw [hstress 0 y]; simp [L02]
    have hf : HasFDerivAt (fun y : Vec3 ↦ (1 / 2 : ℝ) * (L02 y) ^ 2) ((L02 x₀) • L02) x₀ := by
      convert (((L02.hasFDerivAt (x := x₀)).pow 2).const_mul (1 / 2 : ℝ)) using 1
      ext v; simp [L02]; ring
    rw [heq, hf.fderiv]
    simp [L02, x₀]
  have h1 : fderiv ℝ (fun y ↦ emStressTensor ℋ (D 0 y) (B 0 y) 1 0) x₀
      (EuclideanSpace.single 1 1) = 0 := by
    have heq : (fun y ↦ emStressTensor ℋ (D 0 y) (B 0 y) 1 0) =
        fun y ↦ -(y 0 * y 1) := funext fun y ↦ by rw [hstress 1 y]; simp
    have hf : HasFDerivAt (fun y : Vec3 ↦ -(y 0 * y 1))
        (-(x₀ 0 • EuclideanSpace.proj (𝕜 := ℝ) 1 +
          x₀ 1 • EuclideanSpace.proj (𝕜 := ℝ) 0)) x₀ := by
      simpa only [Pi.neg_def, Pi.mul_def] using ((hproj 0 x₀).mul (hproj 1 x₀)).neg
    rw [heq, hf.fderiv]
    simp [x₀]
  have h2 : fderiv ℝ (fun y ↦ emStressTensor ℋ (D 0 y) (B 0 y) 2 0) x₀
      (EuclideanSpace.single 2 1) = 0 := by
    have heq : (fun y ↦ emStressTensor ℋ (D 0 y) (B 0 y) 2 0) = fun _ ↦ 0 :=
      funext fun y ↦ by rw [hstress 2 y]; simp
    rw [heq]; simp
  refine ⟨hrot, hsm, hMax, ?_⟩
  rw [hlhs, Fin.sum_univ_three, h0, h1, h2]
  norm_num

/-- Discrepancy 9 (`2209.06296v1.tex:1094`): the 4D Gaillard–Zumino duality PDE is printed with
an extraneous factor of $4$: $4(\mathcal{L}_S^2 - \mathcal{L}_P^2) P - 8\mathcal{L}_S
\mathcal{L}_P S = P$. Counterexample for every $\gamma \in \mathbb{R}$ at the dyonic skew-symmetric
tensor $F_0$ with $S = 0$, $P = -1$. -/
theorem erratum_L1094_gaillard_zumino_factor (γ : ℝ) :
    let F₀ : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]]
    let S := faradayS F₀
    let P := faradayP F₀
    let L_S := deriv (fun s ↦ modMaxLagrangian4D γ s P) S
    let L_P := deriv (fun p ↦ modMaxLagrangian4D γ S p) P
    let E := excitationTensor L_S L_P F₀
    F₀.transpose = -F₀ ∧ 0 < S ^ 2 + P ^ 2 ∧
      ∑ μ : Fin 4, ∑ ν : Fin 4, hodgeDual4D E μ ν * raiseIdx E μ ν =
        ∑ μ : Fin 4, ∑ ν : Fin 4, hodgeDual4D F₀ μ ν * raiseIdx F₀ μ ν ∧
      4 * (L_S ^ 2 - L_P ^ 2) * P - 8 * L_S * L_P * S ≠ P := by
  intro F₀ S P L_S L_P E
  have hF0_skew : F₀.transpose = -F₀ := by
    ext μ ν; fin_cases μ <;> fin_cases ν <;> simp [F₀]
  have hS : S = 0 := by simp [S, faradayS_apply, Fin.sum_univ_four, raiseIdx_apply, F₀]
  have hP : P = -1 := by
    rw [show P = faradayP F₀ from rfl, faradayP_apply, hodgeDual4D_def]
    simp [Fin.sum_univ_four, raiseIdx_apply, F₀]
    norm_num
  have hreg : 0 < S ^ 2 + P ^ 2 := by rw [hS, hP]; norm_num
  obtain ⟨_, _, hgz_int⟩ := modMaxLagrangian4D_conformal_and_duality γ hF0_skew hreg
  have hgz := (gaillard_zumino_duality_iff L_S L_P hF0_skew).mp hgz_int
  refine ⟨hF0_skew, hreg, hgz_int, ?_⟩
  have hP_ne : P ≠ 0 := by rw [hP]; norm_num
  intro h4
  have h1 : 4 * ((L_S ^ 2 - L_P ^ 2) * P - 2 * L_S * L_P * S) = P := by linarith
  rw [hgz] at h1
  exact hP_ne (by linarith)

/-- Discrepancy 10 (`2209.06296v1.tex:1099`): the conformal factorized Gaillard–Zumino PDE also
carries an extraneous factor of $4$:
$4(\sqrt{S^2 + P^2}\,\mathcal{L}_S - \mathcal{L})(\sqrt{S^2 + P^2}\,\mathcal{L}_S + \mathcal{L})
= P^2$. Counterexample for every $\gamma \in \mathbb{R}$ at the same dyonic tensor $F_0$. -/
theorem erratum_L1099_factorized_gaillard_zumino_factor (γ : ℝ) :
    let F₀ : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]]
    let S := faradayS F₀
    let P := faradayP F₀
    let L := modMaxLagrangian4D γ S P
    let L_S := deriv (fun s ↦ modMaxLagrangian4D γ s P) S
    F₀.transpose = -F₀ ∧ 0 < S ^ 2 + P ^ 2 ∧
      4 * (Real.sqrt (S ^ 2 + P ^ 2) * L_S - L) *
        (Real.sqrt (S ^ 2 + P ^ 2) * L_S + L) ≠ P ^ 2 := by
  intro F₀ S P L L_S
  have hF0_skew : F₀.transpose = -F₀ := by
    ext μ ν; fin_cases μ <;> fin_cases ν <;> simp [F₀]
  have hS : S = 0 := by simp [S, faradayS_apply, Fin.sum_univ_four, raiseIdx_apply, F₀]
  have hP : P = -1 := by
    rw [show P = faradayP F₀ from rfl, faradayP_apply, hodgeDual4D_def]
    simp [Fin.sum_univ_four, raiseIdx_apply, F₀]
    norm_num
  have hreg : 0 < S ^ 2 + P ^ 2 := by rw [hS, hP]; norm_num
  obtain ⟨hconf, _, hgz_int⟩ := modMaxLagrangian4D_conformal_and_duality γ hF0_skew hreg
  have hgz := (gaillard_zumino_duality_iff L_S _ hF0_skew).mp hgz_int
  have hfac := ((conformal_gaillard_zumino_factorized_iff hconf).1) hgz
  refine ⟨hF0_skew, hreg, ?_⟩
  have hP2_ne : P ^ 2 ≠ 0 := by rw [hP]; norm_num
  intro h4
  have hmul : 4 * ((Real.sqrt (S ^ 2 + P ^ 2) * L_S - L) *
      (Real.sqrt (S ^ 2 + P ^ 2) * L_S + L)) = P ^ 2 := by linarith
  rw [hfac] at hmul
  exact hP2_ne (by linarith)

end Papers.arxiv_2209_06296
