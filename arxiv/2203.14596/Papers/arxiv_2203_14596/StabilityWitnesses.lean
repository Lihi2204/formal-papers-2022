module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Bourgeois, Pascal Tremblin, Samuel
   Kokh, Thomas Padioleau, "Recasting an operator splitting solver into a standard finite volume
   flux-based algorithm. The case of a Lagrange-Projection-type method for gas dynamics",
   arXiv:2203.14596v2, https://arxiv.org/abs/2203.14596v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14596.Stability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Order FSLP Stability Counterexamples and Intended-Domain Witness

Companion witness module to `Papers.«arxiv-2203.14596».Stability` providing compiling
counterexamples for the source discrepancies in Sections 5.3 and 5.4 and a concrete non-degenerate
ideal-gas realization satisfying every hypothesis of `fslp_stability` simultaneously.

## Main declarations

* `Papers.«arxiv-2203.14596».not_pressureStep_entropy_without_subchar`: ideal-gas strong
  compression counterexample showing that `\eqref{def a}` with $K = 11/10$ does not imply the
  interval subcharacteristic bound or discrete entropy stability for the pressure substep.
* `Papers.«arxiv-2203.14596».not_advectionStep_pos_of_printed_cfl`: ideal-gas counterexample
  showing that the printed advection CFL condition with swapped interface indices allows negative
  updated densities.
* `Papers.«arxiv-2203.14596».fslp_stability_intended_domain_witness`: non-degenerate ideal-gas
  ($\gamma = 5/3$) realization with non-constant velocity, pressure, and gravitational potential
  and $\theta = 1/2$ satisfying every hypothesis of `fslp_stability` simultaneously.

## Source correspondence

Corresponds to `main.tex`, Sections 5.3, 5.4, and 5.5
(`\label{prop:stab pressure}`, `\label{CFL Advection}`, `\label{entropy inequality bla}`).

## Formalization notes

* Section 5.3 (`\label{prop:stab pressure}`): `not_pressureStep_entropy_without_subchar`.
* Section 5.4 (`\label{CFL Advection}`): `not_advectionStep_pos_of_printed_cfl`.
-/

public section

namespace Papers.arxiv_2203_14596

private lemma idealGas53_sqrt_bounds :
    (142 / 100 : ℝ) < (11 / 10 : ℝ) * Real.sqrt (5 / 3) ∧
      (11 / 10 : ℝ) * Real.sqrt (5 / 3) < (1421 / 1000 : ℝ) := by
  have hs_pos : 0 < Real.sqrt (5 / 3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsq : ((11 / 10 : ℝ) * Real.sqrt (5 / 3)) ^ 2 = 121 / 60 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have ha_pos : 0 < (11 / 10 : ℝ) * Real.sqrt (5 / 3) := by positivity
  constructor <;> nlinarith

/-- Counterexample showing that the local interface acoustic impedance formula with $K = 11/10$
does not imply pressure-substep discrete entropy stability: for an ideal gas ($\gamma = 5/3$)
with constant density $\rho \equiv 1$, constant pressure $p \equiv 1$, $\phi \equiv 0$,
$\theta \equiv 1$, and $a_{j+1/2} = \frac{11}{10} \max(\rho_j c_j, \rho_{j+1} c_{j+1})$, positive
star specific volumes $\mathcal{T}_L^* > 0$, $\mathcal{T}_R^* > 0$, low-Mach compatibility, and
exact equality in the pressure CFL bound at $\alpha = 1/2$, strong compression ($u_j = 12/5$ for
$j \le -1$, $u_0 = 0$, $u_j = -12/5$ for $j \ge 1$) violates the subcharacteristic bound across
the compression wave and yields strictly negative total discrete entropy production on
$\{-1, 0, 1\}$, ruling out any consistent entropy flux $q_\Delta$. -/
theorem not_pressureStep_entropy_without_subchar :
    let eos := idealGasEOS (5 / 3) (by norm_num)
    let u : ℤ → ℝ := fun j ↦ if j ≤ -1 then 12 / 5 else if j = 0 then 0 else -12 / 5
    let U : ℤ → ℝ × ℝ × ℝ := fun j ↦ (1, u j, 3 / 2 + u j ^ 2 / 2)
    let p : ℤ → ℝ := fun _ ↦ 1
    let φ : ℤ → ℝ := fun _ ↦ 0
    let θ : ℤ → ℝ := fun _ ↦ 1
    let a : ℤ → ℝ := fun j ↦
      interfaceAcousticImpedance (11 / 10) (stateSoundSpeed eos (U j))
        (stateSoundSpeed eos (U (j + 1))) (U j).1 (U (j + 1)).1
    let α : ℝ := 1 / 2
    let dx : ℝ := 1
    let dt : ℝ := 1 / (4 * a 0)
    (0 < α ∧ 0 < dt ∧ 0 < dx) ∧
      (∀ j, U j ∈ admissibleSet) ∧
      (∀ j, p j = statePressure eos (U j)) ∧
      (∀ j, 0 < a j) ∧
      (∀ j,
        0 < rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
            (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j) ∧
          0 < rpTauRStar (U j).1 (velocity (U j)) (p j) (φ j)
            (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j)) ∧
      (∀ j, (1 - θ j) ^ 2 * (velocity (U (j + 1)) - velocity (U j)) ^ 2 / 8 ≤
        (eos.pEOS (rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
            (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j))
            (stateEntropy eos (U j)) -
          rpPiLStar (velocity (U j)) (p j) (U j).1 (φ j)
            (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j)) ^ 2 /
          (2 * a j ^ 2)) ∧
      (∀ j, (1 - θ j) ^ 2 * (velocity (U (j + 1)) - velocity (U j)) ^ 2 / 8 ≤
        (eos.pEOS (rpTauRStar (U j).1 (velocity (U j)) (p j) (φ j)
            (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j))
            (stateEntropy eos (U (j + 1))) -
          rpPiRStar (velocity (U j)) (p j) (U j).1 (φ j)
            (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j)) ^ 2 /
          (2 * a j ^ 2)) ∧
      (∀ j, α⁻¹ * (dt / dx) * max (1 / (U j).1) (1 / (U (j + 1)).1) * a j ≤ 1 / 2) ∧
      (∑ j ∈ Finset.Icc (-1 : ℤ) 1,
        ((pressureStepState α dt dx U p φ a θ j).1 *
            eos.sEOS (pressureStepRhoTau α dt dx (interfaceVelAt U p φ a (j - 1))
              (interfaceVelAt U p φ a j) / (U j).1)
              (specificInternalEnergy (pressureStepState α dt dx U p φ a θ j)) -
          (U j).1 * stateEntropy eos (U j))) < 0 ∧
      ¬ ∃ qDelta : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ, (∀ W, qDelta W W = 0) ∧
        ∀ j ∈ Finset.Icc (-1 : ℤ) 1,
          0 ≤ (pressureStepState α dt dx U p φ a θ j).1 *
              eos.sEOS (pressureStepRhoTau α dt dx (interfaceVelAt U p φ a (j - 1))
                (interfaceVelAt U p φ a j) / (U j).1)
                (specificInternalEnergy (pressureStepState α dt dx U p φ a θ j)) -
            (U j).1 * stateEntropy eos (U j) +
            α⁻¹ * (dt / dx) * (qDelta (U j) (U (j + 1)) - qDelta (U (j - 1)) (U j)) := by
  dsimp only
  let eos := idealGasEOS (5 / 3) (by norm_num)
  let u : ℤ → ℝ := fun j ↦ if j ≤ -1 then 12 / 5 else if j = 0 then 0 else -12 / 5
  let U : ℤ → ℝ × ℝ × ℝ := fun j ↦ (1, u j, 3 / 2 + u j ^ 2 / 2)
  let p : ℤ → ℝ := fun _ ↦ 1
  let φ : ℤ → ℝ := fun _ ↦ 0
  let θ : ℤ → ℝ := fun _ ↦ 1
  let a : ℤ → ℝ := fun j ↦
    interfaceAcousticImpedance (11 / 10) (stateSoundSpeed eos (U j))
      (stateSoundSpeed eos (U (j + 1))) (U j).1 (U (j + 1)).1
  have hU_adm : ∀ j, U j ∈ admissibleSet := fun j ↦ by
    rw [mem_admissibleSet_iff, internalEnergyDensity_mk]
    norm_num [U]
  have he_val : ∀ j, specificInternalEnergy (U j) = 3 / 2 := fun j ↦ by
    rw [specificInternalEnergy_def, internalEnergyDensity_mk]
    dsimp [U]
    ring
  have hs_val : ∀ j, stateEntropy eos (U j) = eos.sEOS 1 (3 / 2) := fun j ↦ by
    rw [stateEntropy_def, he_val j]
    norm_num [U]
  have hs_e : eos.eEOS 1 (eos.sEOS 1 (3 / 2)) = 3 / 2 :=
    eos.eEOS_sEOS 1 (3 / 2) (by norm_num) (by norm_num)
  have hp_val : ∀ j, p j = statePressure eos (U j) := fun j ↦ by
    rw [statePressure_def, hs_val j]
    have hdiv1 : (1 / (U j).1 : ℝ) = 1 := by norm_num [U]
    rw [hdiv1, idealGasEOS_pEOS_apply (5 / 3) (by norm_num) _ (by norm_num), hs_e]
    norm_num [p]
  have hc_val : ∀ j, stateSoundSpeed eos (U j) = Real.sqrt (5 / 3) := fun j ↦ by
    rw [stateSoundSpeed_def, hs_val j]
    have hdiv1 : (1 / (U j).1 : ℝ) = 1 := by norm_num [U]
    rw [hdiv1]
    have hsq : eos.soundSpeed 1 (eos.sEOS 1 (3 / 2)) ^ 2 = 5 / 3 := by
      rw [idealGasEOS_soundSpeed_sq (5 / 3) (by norm_num) _ (by norm_num), hs_e]
      norm_num
    have hpos := eos.soundSpeed_pos (τ := 1) (eos.sEOS 1 (3 / 2)) (by norm_num)
    rw [← hsq, Real.sqrt_sq hpos.le]
  have ha_val : ∀ j, a j = (11 / 10 : ℝ) * Real.sqrt (5 / 3) := fun j ↦ by
    simp only [a, interfaceAcousticImpedance_def, hc_val]
    norm_num [U]
  let a0 : ℝ := (11 / 10 : ℝ) * Real.sqrt (5 / 3)
  have ha_bnds := idealGas53_sqrt_bounds
  have ha0_lo : (142 / 100 : ℝ) < a0 := ha_bnds.1
  have ha0_hi : a0 < (1421 / 1000 : ℝ) := ha_bnds.2
  have ha0_pos : 0 < a0 := by linarith
  have hdt_pos : 0 < 1 / (4 * a 0) := by rw [ha_val 0]; positivity
  have hcfl : ∀ j, (1 / 2 : ℝ)⁻¹ * (1 / (4 * a 0) / 1) *
      max (1 / (U j).1) (1 / (U (j + 1)).1) * a j ≤ 1 / 2 := fun j ↦ by
    rw [ha_val 0, ha_val j]
    have hmax : max (1 / (U j).1) (1 / (U (j + 1)).1) = 1 := by norm_num [U]
    rw [hmax]
    field_simp [ha0_pos.ne']
    norm_num
  have hvel : ∀ j, velocity (U j) = u j := fun j ↦ by
    rw [velocity_def]; norm_num [U]
  have htau : ∀ j,
      0 < rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j) ∧
        0 < rpTauRStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j) := fun j ↦ by
    simp only [rpTauLStar_def, rpTauRStar_def, rpUStar_def, rpPiJump_def, hvel, ha_val j]
    have hU1 : ∀ k, (U k).1 = 1 := fun _ ↦ rfl
    have hp1 : ∀ k, p k = 1 := fun _ ↦ rfl
    have hφ0 : ∀ k, φ k = 0 := fun _ ↦ rfl
    simp only [hU1, hp1, hφ0, sub_self, zero_div, mul_zero, sub_zero, one_div, inv_one]
    have hid1 : 1 + a0⁻¹ * ((u (j + 1) + u j) / 2 - u j) =
        1 + (u (j + 1) - u j) / (2 * a0) := by field_simp [ha0_pos.ne']; ring
    have hid2 : 1 - a0⁻¹ * ((u (j + 1) + u j) / 2 - u (j + 1)) =
        1 + (u (j + 1) - u j) / (2 * a0) := by field_simp [ha0_pos.ne']; ring
    have hu_diff : -(12 / 5 : ℝ) ≤ u (j + 1) - u j := by
      dsimp [u]; split_ifs <;> first | linarith | omega
    have hid_pos : 0 < 1 + (u (j + 1) - u j) / (2 * a0) := by
      have hdiv : -(6 / 5 / a0) ≤ (u (j + 1) - u j) / (2 * a0) := by
        have h1 := div_le_div_of_nonneg_right hu_diff (mul_pos two_pos ha0_pos).le
        rw [show -(12 / 5 : ℝ) / (2 * a0) = -(6 / 5 / a0) by ring] at h1
        exact h1
      have hlt : 6 / 5 / a0 < 1 := by
        rw [div_lt_one ha0_pos]; linarith
      linarith
    rw [hid1, hid2]
    exact ⟨hid_pos, hid_pos⟩
  have hCoL : ∀ j, (1 - θ j) ^ 2 * (velocity (U (j + 1)) - velocity (U j)) ^ 2 / 8 ≤
      (eos.pEOS (rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j))
          (stateEntropy eos (U j)) -
        rpPiLStar (velocity (U j)) (p j) (U j).1 (φ j)
          (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j)) ^ 2 /
        (2 * a j ^ 2) := fun j ↦ by
    dsimp [θ]; norm_num; positivity
  have hCoR : ∀ j, (1 - θ j) ^ 2 * (velocity (U (j + 1)) - velocity (U j)) ^ 2 / 8 ≤
      (eos.pEOS (rpTauRStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j))
          (stateEntropy eos (U (j + 1))) -
        rpPiRStar (velocity (U j)) (p j) (U j).1 (φ j)
          (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j)) ^ 2 /
        (2 * a j ^ 2) := fun j ↦ by
    dsimp [θ]; norm_num; positivity
  have hsum_neg :
      (∑ j ∈ Finset.Icc (-1 : ℤ) 1,
        ((pressureStepState (1 / 2) (1 / (4 * a 0)) 1 U p φ a θ j).1 *
            eos.sEOS (pressureStepRhoTau (1 / 2) (1 / (4 * a 0)) 1
              (interfaceVelAt U p φ a (j - 1)) (interfaceVelAt U p φ a j) / (U j).1)
              (specificInternalEnergy (pressureStepState (1 / 2) (1 / (4 * a 0)) 1 U p φ a θ j)) -
          (U j).1 * stateEntropy eos (U j))) < 0 := by
    have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have huL2 : interfaceVelAt U p φ a (-2) = 12 / 5 := by
      rw [interfaceVelAt_def, interfaceVel_def, hvel, hvel]
      have hu2 : u (-2) = 12 / 5 := by simp [u]
      have hu1 : u (-2 + 1) = 12 / 5 := by simp [u]
      rw [hu2, hu1]; norm_num [p, φ]
    have huL1 : interfaceVelAt U p φ a (-1) = 6 / 5 := by
      rw [interfaceVelAt_def, interfaceVel_def, hvel, hvel]
      have hu1 : u (-1) = 12 / 5 := by simp [u]
      have hu0 : u (-1 + 1) = 0 := by simp [u]
      rw [hu1, hu0]; norm_num [p, φ]
    have hu0 : interfaceVelAt U p φ a 0 = -(6 / 5) := by
      rw [interfaceVelAt_def, interfaceVel_def, hvel, hvel]
      have hu0' : u 0 = 0 := by simp [u]
      have hu1 : u (0 + 1) = -12 / 5 := by simp [u]
      rw [hu0', hu1]; norm_num [p, φ]
    have hu1 : interfaceVelAt U p φ a 1 = -(12 / 5) := by
      rw [interfaceVelAt_def, interfaceVel_def, hvel, hvel]
      have hu1' : u 1 = -12 / 5 := by simp [u]
      have hu2 : u (1 + 1) = -12 / 5 := by simp [u]
      rw [hu1', hu2]; norm_num [p, φ]
    have hpL2 : interfacePressAt U p a θ (-2) = 1 := by
      rw [interfacePressAt_def, interfacePress_def, hvel, hvel]
      have hu2 : u (-2) = 12 / 5 := by simp [u]
      have hu1 : u (-2 + 1) = 12 / 5 := by simp [u]
      rw [hu2, hu1]; norm_num [p]
    have hpL1 : interfacePressAt U p a θ (-1) = 1 + 6 * a0 / 5 := by
      rw [interfacePressAt_def, interfacePress_def, hvel, hvel, ha_val (-1)]
      have hu1 : u (-1) = 12 / 5 := by simp [u]
      have hu0' : u (-1 + 1) = 0 := by simp [u]
      rw [hu1, hu0']; dsimp [θ, p]; ring
    have hp0 : interfacePressAt U p a θ 0 = 1 + 6 * a0 / 5 := by
      rw [interfacePressAt_def, interfacePress_def, hvel, hvel, ha_val 0]
      have hu0' : u 0 = 0 := by simp [u]
      have hu1' : u (0 + 1) = -12 / 5 := by simp [u]
      rw [hu0', hu1']; dsimp [θ, p]; ring
    have hp1 : interfacePressAt U p a θ 1 = 1 := by
      rw [interfacePressAt_def, interfacePress_def, hvel, hvel]
      have hu1' : u 1 = -12 / 5 := by simp [u]
      have hu2 : u (1 + 1) = -12 / 5 := by simp [u]
      rw [hu1', hu2]; norm_num [p]
    have hcoeff : (1 / 2 : ℝ)⁻¹ * (1 / (4 * a 0) / 1) = 1 / (2 * a0) := by
      rw [ha_val 0]; field_simp [ha0_pos.ne']; ring
    have hstep_m1 :
        pressureStepRhoTau (1 / 2) (1 / (4 * a 0)) 1 (interfaceVelAt U p φ a (-1 - 1))
            (interfaceVelAt U p φ a (-1)) / (U (-1)).1 = 1 - 3 / (5 * a0) ∧
          (pressureStepState (1 / 2) (1 / (4 * a 0)) 1 U p φ a θ (-1)).1 = 1 ∧
          specificInternalEnergy
            (pressureStepState (1 / 2) (1 / (4 * a 0)) 1 U p φ a θ (-1)) =
              51 / 25 + 3 / (5 * a0) := by
      rw [show (-1 - 1 : ℤ) = -2 by norm_num, huL2, huL1]
      refine ⟨?_, by simp [pressureStepState_fst, U], ?_⟩
      · rw [pressureStepRhoTau_def, hcoeff]
        norm_num [U]; field_simp [ha0_pos.ne']; ring
      · simp only [specificInternalEnergy_def, internalEnergyDensity_def, pressureStepState_def,
          acousticInterfaceFlux_def, cellGravitySource_def, interfaceGravityFlux_def]
        rw [show (-1 - 1 : ℤ) = -2 by norm_num, huL2, huL1, hpL2, hpL1, hcoeff]
        have hU_m1 : U (-1) = (1, 12 / 5, 3 / 2 + (12 / 5 : ℝ) ^ 2 / 2) := by simp [U, u]
        rw [hU_m1]
        simp only [φ, sub_self, zero_div, mul_zero, add_zero, neg_zero, Prod.smul_mk,
          Prod.mk_sub_mk, Prod.mk_add_mk, smul_eq_mul, sub_zero]
        field_simp [ha0_pos.ne']
        ring
    have hstep_0 :
        pressureStepRhoTau (1 / 2) (1 / (4 * a 0)) 1 (interfaceVelAt U p φ a (0 - 1))
            (interfaceVelAt U p φ a 0) / (U 0).1 = 1 - 6 / (5 * a0) ∧
          (pressureStepState (1 / 2) (1 / (4 * a 0)) 1 U p φ a θ 0).1 = 1 ∧
          specificInternalEnergy
            (pressureStepState (1 / 2) (1 / (4 * a 0)) 1 U p φ a θ 0) =
              147 / 50 + 6 / (5 * a0) := by
      rw [show (0 - 1 : ℤ) = -1 by norm_num, huL1, hu0]
      refine ⟨?_, by simp [pressureStepState_fst, U], ?_⟩
      · rw [pressureStepRhoTau_def, hcoeff]
        norm_num [U]; field_simp [ha0_pos.ne']; ring
      · simp only [specificInternalEnergy_def, internalEnergyDensity_def, pressureStepState_def,
          acousticInterfaceFlux_def, cellGravitySource_def, interfaceGravityFlux_def]
        rw [show (0 - 1 : ℤ) = -1 by norm_num, huL1, hu0, hpL1, hp0, hcoeff]
        have hU_0 : U 0 = (1, 0, 3 / 2) := by simp [U, u]
        rw [hU_0]
        simp only [φ, sub_self, zero_div, mul_zero, add_zero, neg_zero, Prod.smul_mk,
          Prod.mk_sub_mk, Prod.mk_add_mk, smul_eq_mul, sub_zero]
        field_simp [ha0_pos.ne']
        ring
    have hstep_1 :
        pressureStepRhoTau (1 / 2) (1 / (4 * a 0)) 1 (interfaceVelAt U p φ a (1 - 1))
            (interfaceVelAt U p φ a 1) / (U 1).1 = 1 - 3 / (5 * a0) ∧
          (pressureStepState (1 / 2) (1 / (4 * a 0)) 1 U p φ a θ 1).1 = 1 ∧
          specificInternalEnergy
            (pressureStepState (1 / 2) (1 / (4 * a 0)) 1 U p φ a θ 1) =
              51 / 25 + 3 / (5 * a0) := by
      rw [show (1 - 1 : ℤ) = 0 by norm_num, hu0, hu1]
      refine ⟨?_, by simp [pressureStepState_fst, U], ?_⟩
      · rw [pressureStepRhoTau_def, hcoeff]
        norm_num [U]; field_simp [ha0_pos.ne']; ring
      · simp only [specificInternalEnergy_def, internalEnergyDensity_def, pressureStepState_def,
          acousticInterfaceFlux_def, cellGravitySource_def, interfaceGravityFlux_def]
        rw [show (1 - 1 : ℤ) = 0 by norm_num, hu0, hu1, hp0, hp1, hcoeff]
        have hU_1 : U 1 = (1, -12 / 5, 3 / 2 + (-12 / 5 : ℝ) ^ 2 / 2) := by simp [U, u]
        rw [hU_1]
        simp only [φ, sub_self, zero_div, mul_zero, add_zero, neg_zero, Prod.smul_mk,
          Prod.mk_sub_mk, Prod.mk_add_mk, smul_eq_mul, sub_zero]
        field_simp [ha0_pos.ne']
        ring
    rw [hstep_m1.1, hstep_m1.2.1, hstep_m1.2.2, hstep_0.1, hstep_0.2.1, hstep_0.2.2,
      hstep_1.1, hstep_1.2.1, hstep_1.2.2, hs_val (-1), hs_val 0, hs_val 1]
    simp only [eos, idealGasEOS_sEOS_apply, Real.log_one, mul_zero, add_zero, one_mul]
    have hT1_lo : 0 < 1 - 3 / (5 * a0) := by
      have : 3 / (5 * a0) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    have hT1_hi : 1 - 3 / (5 * a0) < 58 / 100 := by
      have : 42 / 100 < 3 / (5 * a0) := by rw [lt_div_iff₀ (by positivity)]; linarith
      linarith
    have hE1_lo : 0 < 51 / 25 + 3 / (5 * a0) := by positivity
    have hE1_hi : 51 / 25 + 3 / (5 * a0) < 247 / 100 := by
      have : 3 / (5 * a0) < 43 / 100 := by rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    have hT0_lo : 0 < 1 - 6 / (5 * a0) := by
      have : 6 / (5 * a0) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    have hT0_hi : 1 - 6 / (5 * a0) < 16 / 100 := by
      have : 84 / 100 < 6 / (5 * a0) := by rw [lt_div_iff₀ (by positivity)]; linarith
      linarith
    have hE0_lo : 0 < 147 / 50 + 6 / (5 * a0) := by positivity
    have hE0_hi : 147 / 50 + 6 / (5 * a0) < 38 / 10 := by
      have : 6 / (5 * a0) < 86 / 100 := by rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    have hs1_lt : Real.log (51 / 25 + 3 / (5 * a0)) + (5 / 3 - 1) * Real.log (1 - 3 / (5 * a0)) -
        Real.log (3 / 2) <
        Real.log (247 / 100) + (2 / 3) * Real.log (58 / 100) - Real.log (3 / 2) := by
      have hlogE := Real.log_lt_log hE1_lo hE1_hi
      have hlogT := Real.log_lt_log hT1_lo hT1_hi
      linarith
    have hs0_lt : Real.log (147 / 50 + 6 / (5 * a0)) + (5 / 3 - 1) * Real.log (1 - 6 / (5 * a0)) -
        Real.log (3 / 2) <
        Real.log (38 / 10) + (2 / 3) * Real.log (16 / 100) - Real.log (3 / 2) := by
      have hlogE := Real.log_lt_log hE0_lo hE0_hi
      have hlogT := Real.log_lt_log hT0_lo hT0_hi
      linarith
    have hnum_neg :
        2 * (Real.log (247 / 100) + (2 / 3) * Real.log (58 / 100) - Real.log (3 / 2)) +
          (Real.log (38 / 10) + (2 / 3) * Real.log (16 / 100) - Real.log (3 / 2)) < 0 := by
      have hdiv1 : Real.log (247 / 100 : ℝ) - Real.log (3 / 2) = Real.log (247 / 150) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        norm_num
      have hdiv0 : Real.log (38 / 10 : ℝ) - Real.log (3 / 2) = Real.log (38 / 15) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        norm_num
      have heq : 2 * (Real.log (247 / 100) + (2 / 3) * Real.log (58 / 100) - Real.log (3 / 2)) +
            (Real.log (38 / 10) + (2 / 3) * Real.log (16 / 100) - Real.log (3 / 2)) =
          (1 / 3) * Real.log (((247 / 150 : ℝ) ^ 3 * (58 / 100) ^ 2) ^ 2 *
            ((38 / 15) ^ 3 * (16 / 100) ^ 2)) := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, ← hdiv1, ← hdiv0]
        push_cast
        ring
      rw [heq]
      exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by positivity) (by norm_num))
    linarith
  have ha_pos : ∀ j, 0 < a j := fun j ↦ by rw [ha_val j]; exact ha0_pos
  refine ⟨⟨by norm_num, hdt_pos, by norm_num⟩, hU_adm, hp_val, ha_pos, htau, hCoL, hCoR, hcfl,
    hsum_neg, ?_⟩
  rintro ⟨qDelta, hq_cons, hq_ineq⟩
  have hsum_nonneg :
      0 ≤ ∑ j ∈ Finset.Icc (-1 : ℤ) 1,
        ((pressureStepState (1 / 2) (1 / (4 * a 0)) 1 U p φ a θ j).1 *
            eos.sEOS (pressureStepRhoTau (1 / 2) (1 / (4 * a 0)) 1
              (interfaceVelAt U p φ a (j - 1)) (interfaceVelAt U p φ a j) / (U j).1)
              (specificInternalEnergy (pressureStepState (1 / 2) (1 / (4 * a 0)) 1 U p φ a θ j)) -
          (U j).1 * stateEntropy eos (U j) +
          (1 / 2 : ℝ)⁻¹ * (1 / (4 * a 0) / 1) *
            (qDelta (U j) (U (j + 1)) - qDelta (U (j - 1)) (U j))) :=
    Finset.sum_nonneg hq_ineq
  have htel :
      ∑ j ∈ Finset.Icc (-1 : ℤ) 1, (qDelta (U j) (U (j + 1)) - qDelta (U (j - 1)) (U j)) = 0 := by
    have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have hUm : U (-1 - 1) = U (-1) := by simp [U, u]
    have hU2 : U (1 + 1) = U 1 := by simp [U, u]
    rw [show (-1 + 1 : ℤ) = 0 by norm_num, show (0 + 1 : ℤ) = 1 by norm_num,
      show (0 - 1 : ℤ) = -1 by norm_num, show (1 - 1 : ℤ) = 0 by norm_num,
      hUm, hU2, hq_cons, hq_cons]
    ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, htel, mul_zero, add_zero] at hsum_nonneg
  linarith

/-- Counterexample showing that the swapped-index advection CFL condition
$\frac{1}{1-\alpha}\frac{\Delta t}{\Delta x}((u_{j-1/2}^*)^+ - (u_{j+1/2}^*)^-) < 1$ does not
preserve positivity of density: on an ideal gas ($\gamma = 5/3$) with $\rho_0 = 1$,
$\rho_j = 1/10$ ($j \ne 0$), $u_{-1} = -10$, $u_0 = 0$, $u_1 = 10$, $u_j = 0$ ($|j| \ge 2$),
$p \equiv 1$, $\phi \equiv 0$, $\alpha = 1/2$, $\Delta x = 1$, and $\Delta t = 2/25$, the
swapped-index CFL inequality holds strictly at every cell yet $\rho_0^A < 0$. -/
theorem not_advectionStep_pos_of_printed_cfl :
    let eos := idealGasEOS (5 / 3) (by norm_num)
    let ρ : ℤ → ℝ := fun j ↦ if j = 0 then 1 else 1 / 10
    let u : ℤ → ℝ := fun j ↦ if j = -1 then -10 else if j = 1 then 10 else 0
    let U : ℤ → ℝ × ℝ × ℝ := fun j ↦ (ρ j, ρ j * u j, 3 / 2 + ρ j * u j ^ 2 / 2)
    let p : ℤ → ℝ := fun _ ↦ 1
    let φ : ℤ → ℝ := fun _ ↦ 0
    let a : ℤ → ℝ := fun j ↦
      interfaceAcousticImpedance (11 / 10) (stateSoundSpeed eos (U j))
        (stateSoundSpeed eos (U (j + 1))) (U j).1 (U (j + 1)).1
    let uStar := interfaceVelAt U p φ a
    let α : ℝ := 1 / 2
    let dx : ℝ := 1
    let dt : ℝ := 2 / 25
    (0 < α ∧ α < 1 ∧ 0 < dt ∧ 0 < dx) ∧
      (∀ j, U j ∈ admissibleSet) ∧
      (∀ j, p j = statePressure eos (U j)) ∧
      (∀ j, 0 < a j) ∧
      (∀ j, (1 - α)⁻¹ * (dt / dx) * (uPos (uStar (j - 1)) - uNeg (uStar j)) < 1) ∧
      (advectionStepState α dt dx U uStar 0).1 < 0 := by
  dsimp only
  let eos := idealGasEOS (5 / 3) (by norm_num)
  let ρ : ℤ → ℝ := fun j ↦ if j = 0 then 1 else 1 / 10
  let u : ℤ → ℝ := fun j ↦ if j = -1 then -10 else if j = 1 then 10 else 0
  let U : ℤ → ℝ × ℝ × ℝ := fun j ↦ (ρ j, ρ j * u j, 3 / 2 + ρ j * u j ^ 2 / 2)
  let p : ℤ → ℝ := fun _ ↦ 1
  let φ : ℤ → ℝ := fun _ ↦ 0
  let a : ℤ → ℝ := fun j ↦
    interfaceAcousticImpedance (11 / 10) (stateSoundSpeed eos (U j))
      (stateSoundSpeed eos (U (j + 1))) (U j).1 (U (j + 1)).1
  let uStar := interfaceVelAt U p φ a
  have hρ_pos : ∀ j, 0 < ρ j := fun j ↦ by dsimp [ρ]; split_ifs <;> norm_num
  have hU_adm : ∀ j, U j ∈ admissibleSet := fun j ↦ by
    rw [mem_admissibleSet_iff, internalEnergyDensity_mk]
    refine ⟨hρ_pos j, ?_⟩
    have hid : 3 / 2 + ρ j * u j ^ 2 / 2 - (ρ j * u j) ^ 2 / (2 * ρ j) = 3 / 2 := by
      field_simp [(hρ_pos j).ne']
      ring
    change 0 < 3 / 2 + ρ j * u j ^ 2 / 2 - (ρ j * u j) ^ 2 / (2 * ρ j)
    rw [hid]
    norm_num
  have hp_val : ∀ j, p j = statePressure eos (U j) := fun j ↦ by
    rw [statePressure_def, stateEntropy_def, specificInternalEnergy_def, internalEnergyDensity_mk]
    have hid : 3 / 2 + ρ j * u j ^ 2 / 2 - (ρ j * u j) ^ 2 / (2 * ρ j) = 3 / 2 := by
      field_simp [(hρ_pos j).ne']
      ring
    dsimp [U]
    rw [hid]
    have he_eq : eos.eEOS (1 / ρ j) (eos.sEOS (1 / ρ j) ((3 / 2 : ℝ) / ρ j)) = (3 / 2) / ρ j :=
      eos.eEOS_sEOS _ _ (div_pos one_pos (hρ_pos j)) (div_pos (by norm_num) (hρ_pos j))
    rw [idealGasEOS_pEOS_apply (5 / 3) (by norm_num) _ (div_pos one_pos (hρ_pos j)), he_eq]
    field_simp [(hρ_pos j).ne']
    norm_num [p]
  have hc_pos : ∀ j, 0 < stateSoundSpeed eos (U j) := fun j ↦
    eos.soundSpeed_pos _ (div_pos one_pos (hρ_pos j))
  have ha_pos : ∀ j, 0 < a j := fun j ↦ by
    dsimp only [a]
    rw [interfaceAcousticImpedance_def]
    exact mul_pos (by norm_num) (lt_max_of_lt_left (mul_pos (hρ_pos j) (hc_pos j)))
  have hvel : ∀ j, velocity (U j) = u j := fun j ↦ by
    rw [velocity_def]
    dsimp [U]
    field_simp [(hρ_pos j).ne']
  have huStar_eq : ∀ j, uStar j = (u (j + 1) + u j) / 2 := fun j ↦ by
    rw [show uStar j = interfaceVelAt U p φ a j from rfl, interfaceVelAt_def, interfaceVel_def,
      hvel, hvel]
    simp only [p, φ, sub_self, mul_zero, zero_div, sub_zero, add_zero]
  have hcfl : ∀ j, (1 - (1 / 2 : ℝ))⁻¹ * ((2 / 25 : ℝ) / 1) *
      (uPos (uStar (j - 1)) - uNeg (uStar j)) < 1 := fun j ↦ by
    rw [huStar_eq (j - 1), huStar_eq j, sub_add_cancel]
    have hcoeff : (1 - (1 / 2 : ℝ))⁻¹ * ((2 / 25 : ℝ) / 1) = 4 / 25 := by norm_num
    rw [hcoeff]
    rw [uPos_def, uNeg_def]
    dsimp [u]
    split_ifs <;> norm_num <;> omega
  have hstep_neg : (advectionStepState (1 / 2) (2 / 25) 1 U uStar 0).1 < 0 := by
    have hu0 : uStar 0 = 5 := by rw [huStar_eq 0]; dsimp [u]; norm_num
    have huL : uStar (-1) = -5 := by rw [huStar_eq (-1)]; dsimp [u]; norm_num
    rw [advectionStepState_def, show (0 - 1 : ℤ) = -1 by norm_num, hu0, huL, upwindSelect_def,
      upwindSelect_def]
    norm_num [U, ρ]
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, hU_adm, hp_val, ha_pos, hcfl,
    hstep_neg⟩

/-- Non-degenerate intended-domain witness for `fslp_stability`: an ideal gas ($\gamma = 5/3$)
Riemann step with non-constant velocity ($0$ vs $1/10$), non-constant pressure ($1$ vs $2$),
non-constant gravitational potential ($0$ vs $1$), and intermediate low-Mach parameter
$\theta = 1/2 \in (0, 1)$ satisfies every hypothesis of `fslp_stability` simultaneously, and hence
admissibility preservation and the full discrete entropy inequality hold. -/
theorem fslp_stability_intended_domain_witness :
    let eos := idealGasEOS (5 / 3) (by norm_num)
    let u : ℤ → ℝ := fun j ↦ if j ≤ 0 then 0 else 1 / 10
    let e0 : ℤ → ℝ := fun j ↦ if j ≤ 0 then 3 / 2 else 3
    let U : ℤ → ℝ × ℝ × ℝ := fun j ↦ (1, u j, e0 j + u j ^ 2 / 2)
    let p : ℤ → ℝ := fun j ↦ if j ≤ 0 then 1 else 2
    let φ : ℤ → ℝ := fun j ↦ if j ≤ 0 then 0 else 1
    let a : ℤ → ℝ := fun _ ↦ 4
    let θ : ℤ → ℝ := fun _ ↦ 1 / 2
    let dt : ℝ := 1 / 10
    let dx : ℝ := 1
    (0 < dt ∧ 0 < dx) ∧
      (velocity (U 0) ≠ velocity (U 1) ∧ p 0 ≠ p 1 ∧ φ 0 ≠ φ 1 ∧
        ∀ j, 0 < θ j ∧ θ j < 1) ∧
      (∀ j, U j ∈ admissibleSet) ∧
      (∀ j, p j = statePressure eos (U j)) ∧
      (∀ j, 0 < a j) ∧
      (∀ j,
        0 < rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
            (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j) ∧
          0 < rpTauRStar (U j).1 (velocity (U j)) (p j) (φ j)
            (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j)) ∧
      (∀ j, ∀ τ ∈ Set.uIcc (1 / (U j).1)
          (rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
            (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j)),
        -eos.dpdTau τ (stateEntropy eos (U j)) ≤ a j ^ 2) ∧
      (∀ j, ∀ τ ∈ Set.uIcc (1 / (U (j + 1)).1)
          (rpTauRStar (U j).1 (velocity (U j)) (p j) (φ j)
            (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j)),
        -eos.dpdTau τ (stateEntropy eos (U (j + 1))) ≤ a j ^ 2) ∧
      (∀ j, (1 - θ j) ^ 2 * (velocity (U (j + 1)) - velocity (U j)) ^ 2 / 8 ≤
        (eos.pEOS (rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
            (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j))
            (stateEntropy eos (U j)) -
          rpPiLStar (velocity (U j)) (p j) (U j).1 (φ j)
            (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j)) ^ 2 /
          (2 * a j ^ 2)) ∧
      (∀ j, (1 - θ j) ^ 2 * (velocity (U (j + 1)) - velocity (U j)) ^ 2 / 8 ≤
        (eos.pEOS (rpTauRStar (U j).1 (velocity (U j)) (p j) (φ j)
            (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j))
            (stateEntropy eos (U (j + 1))) -
          rpPiRStar (velocity (U j)) (p j) (U j).1 (φ j)
            (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j)) ^ 2 /
          (2 * a j ^ 2)) ∧
      (∀ j, (dt / dx) *
        (2 * max (max (1 / (U (j - 1)).1) (1 / (U j).1) * a (j - 1))
            (max (1 / (U j).1) (1 / (U (j + 1)).1) * a j) +
          (uPos (interfaceVelAt U p φ a j) - uNeg (interfaceVelAt U p φ a (j - 1)))) < 1) ∧
      ((∀ j, fslpStep dt dx U p φ a θ j ∈ admissibleSet) ∧
        ∃ qDelta : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ, (∀ W, qDelta W W = 0) ∧
          ∀ j,
            let Q := fun k ↦
              interfaceVelAt U p φ a k *
                upwindSelect (interfaceVelAt U p φ a k)
                  ((U k).1 * stateEntropy eos (U k))
                  ((U (k + 1)).1 * stateEntropy eos (U (k + 1))) +
                qDelta (U k) (U (k + 1))
            0 ≤ (fslpStep dt dx U p φ a θ j).1 *
                stateEntropy eos (fslpStep dt dx U p φ a θ j) -
              (U j).1 * stateEntropy eos (U j) + (dt / dx) * (Q j - Q (j - 1))) := by
  dsimp only
  let eos := idealGasEOS (5 / 3) (by norm_num)
  let u : ℤ → ℝ := fun j ↦ if j ≤ 0 then 0 else 1 / 10
  let e0 : ℤ → ℝ := fun j ↦ if j ≤ 0 then 3 / 2 else 3
  let U : ℤ → ℝ × ℝ × ℝ := fun j ↦ (1, u j, e0 j + u j ^ 2 / 2)
  let p : ℤ → ℝ := fun j ↦ if j ≤ 0 then 1 else 2
  let φ : ℤ → ℝ := fun j ↦ if j ≤ 0 then 0 else 1
  let a : ℤ → ℝ := fun _ ↦ 4
  let θ : ℤ → ℝ := fun _ ↦ 1 / 2
  let dt : ℝ := 1 / 10
  let dx : ℝ := 1
  have he0_pos : ∀ j, 0 < e0 j := fun j ↦ by dsimp [e0]; split_ifs <;> norm_num
  have hU_adm : ∀ j, U j ∈ admissibleSet := fun j ↦ by
    rw [mem_admissibleSet_iff, internalEnergyDensity_mk]
    refine ⟨by norm_num [U], ?_⟩
    have hid : e0 j + u j ^ 2 / 2 - u j ^ 2 / (2 * 1) = e0 j := by ring
    change 0 < e0 j + u j ^ 2 / 2 - u j ^ 2 / (2 * 1)
    rw [hid]
    exact he0_pos j
  have hvel : ∀ j, velocity (U j) = u j := fun j ↦ by
    rw [velocity_def]; norm_num [U]
  have he_eq : ∀ j, specificInternalEnergy (U j) = e0 j := fun j ↦ by
    rw [specificInternalEnergy_def, internalEnergyDensity_mk]
    dsimp [U]; ring
  have hs_eq : ∀ j, stateEntropy eos (U j) = eos.sEOS 1 (e0 j) := fun j ↦ by
    rw [stateEntropy_def, he_eq j]; norm_num [U]
  have hexp_s : ∀ j, Real.exp (stateEntropy eos (U j)) = e0 j := fun j ↦ by
    have he := eos.eEOS_sEOS 1 (e0 j) one_pos (he0_pos j)
    rw [← hs_eq j, idealGasEOS_eEOS_apply] at he
    simpa using he
  have hp_val : ∀ j, p j = statePressure eos (U j) := fun j ↦ by
    rw [statePressure_def, hs_eq j]
    have hdiv1 : (1 / (U j).1 : ℝ) = 1 := by norm_num [U]
    have he := eos.eEOS_sEOS 1 (e0 j) one_pos (he0_pos j)
    rw [hdiv1, idealGasEOS_pEOS_apply (5 / 3) (by norm_num) _ one_pos, he]
    dsimp [p, e0]; split_ifs <;> norm_num
  have ha_pos : ∀ j, 0 < a j := fun _ ↦ by norm_num [a]
  have hnondeg : velocity (U 0) ≠ velocity (U 1) ∧ p 0 ≠ p 1 ∧ φ 0 ≠ φ 1 ∧
      ∀ j, 0 < θ j ∧ θ j < 1 := by
    rw [hvel 0, hvel 1]
    refine ⟨by dsimp [u]; norm_num, by dsimp [p]; norm_num, by dsimp [φ]; norm_num,
      fun _ ↦ by dsimp [θ]; constructor <;> norm_num⟩
  have htau_val : ∀ j,
      rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j) =
          (if j = 0 then 19 / 20 else 1) ∧
        rpTauRStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j) =
          (if j = 0 then 43 / 40 else 1) := fun j ↦ by
    simp only [rpTauLStar_def, rpTauRStar_def, rpUStar_def, rpPiJump_def, hvel]
    rcases lt_trichotomy j 0 with hj_neg | rfl | hj_pos
    · have hj0 : j ≤ 0 := hj_neg.le
      have hj1 : j + 1 ≤ 0 := by omega
      have hne : j ≠ 0 := hj_neg.ne
      dsimp [U, u, p, φ, a]
      simp [hj0, hj1, hne]
    · dsimp [U, u, p, φ, a]
      norm_num
    · have hj0 : ¬(j ≤ 0) := by omega
      have hj1 : ¬(j + 1 ≤ 0) := by omega
      have hne : j ≠ 0 := hj_pos.ne'
      dsimp [U, u, p, φ, a]
      simp [hj0, hj1, hne]
  have htau : ∀ j,
      0 < rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j) ∧
        0 < rpTauRStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j) := fun j ↦ by
    rw [(htau_val j).1, (htau_val j).2]
    split_ifs <;> norm_num
  have hdp_bd : ∀ k : ℤ, ∀ {τ : ℝ}, 19 / 20 ≤ τ →
      -eos.dpdTau τ (stateEntropy eos (U k)) ≤ 16 := by
    intro k τ hτ_lo
    have hdp : -eos.dpdTau τ (stateEntropy eos (U k)) =
        (10 / 9 : ℝ) * e0 k * τ ^ (-8 / 3 : ℝ) := by
      change -((idealGasEOS (5 / 3) (by norm_num)).dpdTau τ (stateEntropy eos (U k))) = _
      rw [idealGasEOS_dpdTau_apply (5 / 3) (by norm_num), hexp_s k]
      have hexp : -(5 / 3 : ℝ) - 1 = -8 / 3 := by norm_num
      rw [hexp]
      ring
    have hrpow_le : τ ^ (-8 / 3 : ℝ) ≤ (19 / 20 : ℝ) ^ (-3 : ℝ) := by
      have h1 : τ ^ (-8 / 3 : ℝ) ≤ (19 / 20 : ℝ) ^ (-8 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hτ_lo (by norm_num)
      have h2 : (19 / 20 : ℝ) ^ (-8 / 3 : ℝ) ≤ (19 / 20 : ℝ) ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      exact le_trans h1 h2
    have hpow3 : (19 / 20 : ℝ) ^ (-3 : ℝ) = (20 / 19 : ℝ) ^ 3 := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    rw [hpow3] at hrpow_le
    have he0_hi : e0 k ≤ 3 := by dsimp [e0]; split_ifs <;> norm_num
    rw [hdp]
    have hmul : (10 / 9 : ℝ) * e0 k * τ ^ (-8 / 3 : ℝ) ≤
        (10 / 9 : ℝ) * 3 * (20 / 19 : ℝ) ^ 3 := by
      gcongr
    linarith [show (10 / 9 : ℝ) * 3 * (20 / 19 : ℝ) ^ 3 ≤ 16 by norm_num]
  have hsubL : ∀ j, ∀ τ ∈ Set.uIcc (1 / (U j).1)
      (rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
        (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j)),
      -eos.dpdTau τ (stateEntropy eos (U j)) ≤ a j ^ 2 := by
    intro j τ hτ_mem
    rw [(htau_val j).1] at hτ_mem
    have hU1 : (1 / (U j).1 : ℝ) = 1 := by norm_num [U]
    rw [hU1] at hτ_mem
    have hτ_lo : 19 / 20 ≤ τ := by
      by_cases hj : j = 0
      · subst hj; simp only [ite_true] at hτ_mem
        rw [Set.uIcc_of_ge (by norm_num)] at hτ_mem
        exact hτ_mem.1
      · simp only [hj, ite_false, Set.uIcc_self, Set.mem_singleton_iff] at hτ_mem
        linarith
    have ha2 : a j ^ 2 = 16 := by norm_num [a]
    rw [ha2]
    exact hdp_bd j hτ_lo
  have hsubR : ∀ j, ∀ τ ∈ Set.uIcc (1 / (U (j + 1)).1)
      (rpTauRStar (U j).1 (velocity (U j)) (p j) (φ j)
        (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j)),
      -eos.dpdTau τ (stateEntropy eos (U (j + 1))) ≤ a j ^ 2 := by
    intro j τ hτ_mem
    rw [(htau_val j).2] at hτ_mem
    have hU1 : (1 / (U (j + 1)).1 : ℝ) = 1 := by norm_num [U]
    rw [hU1] at hτ_mem
    have hτ_lo : 19 / 20 ≤ τ := by
      by_cases hj : j = 0
      · subst hj; simp only [ite_true] at hτ_mem
        rw [Set.uIcc_of_le (by norm_num)] at hτ_mem
        linarith [hτ_mem.1]
      · simp only [hj, ite_false, Set.uIcc_self, Set.mem_singleton_iff] at hτ_mem
        linarith
    have ha2 : a j ^ 2 = 16 := by norm_num [a]
    rw [ha2]
    exact hdp_bd (j + 1) hτ_lo
  have hCoL : ∀ j, (1 - θ j) ^ 2 * (velocity (U (j + 1)) - velocity (U j)) ^ 2 / 8 ≤
      (eos.pEOS (rpTauLStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j))
          (stateEntropy eos (U j)) -
        rpPiLStar (velocity (U j)) (p j) (U j).1 (φ j)
          (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j)) ^ 2 /
        (2 * a j ^ 2) := fun j ↦ by
    by_cases hj : j = 0
    · subst hj
      have hLHS : (1 - θ 0) ^ 2 * (velocity (U (0 + 1)) - velocity (U 0)) ^ 2 / 8 =
          1 / 3200 := by
        rw [show (0 + 1 : ℤ) = 1 by norm_num, hvel 0, hvel 1]
        dsimp [θ, u]
        norm_num
      have htau0 := (htau_val 0).1
      simp only [ite_true] at htau0
      have hpiL : rpPiLStar (velocity (U 0)) (p 0) (U 0).1 (φ 0)
          (velocity (U (0 + 1))) (p (0 + 1)) (U (0 + 1)).1 (φ (0 + 1)) (a 0) = 9 / 5 := by
        rw [rpPiLStar_def, rpPiStar_def, rpPiJump_def, show (0 + 1 : ℤ) = 1 by norm_num,
          hvel 0, hvel 1]
        dsimp [U, u, p, φ, a]
        norm_num
      have hpEOS_hi : eos.pEOS (19 / 20) (stateEntropy eos (U 0)) ≤ 400 / 361 := by
        change (idealGasEOS (5 / 3) (by norm_num)).pEOS (19 / 20) (stateEntropy eos (U 0)) ≤ _
        rw [idealGasEOS_pEOS_apply (5 / 3) (by norm_num) _ (by norm_num),
          idealGasEOS_eEOS_apply, hexp_s 0]
        have he0_0 : e0 0 = 3 / 2 := rfl
        rw [he0_0, show (1 - 5 / 3 : ℝ) = -2 / 3 by norm_num]
        have hrpow : (19 / 20 : ℝ) ^ (-2 / 3 : ℝ) / (19 / 20) =
            (19 / 20 : ℝ) ^ (-5 / 3 : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one (19 / 20), ← Real.rpow_add (by norm_num)]
          congr 1; norm_num
        have hrpow_le : (19 / 20 : ℝ) ^ (-5 / 3 : ℝ) ≤ (19 / 20 : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        have hpow2 : (19 / 20 : ℝ) ^ (-2 : ℝ) = 400 / 361 := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
            Real.rpow_natCast]
          norm_num
        calc
          (5 / 3 - 1) * ((19 / 20 : ℝ) ^ (-2 / 3 : ℝ) * (3 / 2)) / (19 / 20)
            = (19 / 20 : ℝ) ^ (-2 / 3 : ℝ) / (19 / 20) := by ring
          _ = (19 / 20 : ℝ) ^ (-5 / 3 : ℝ) := hrpow
          _ ≤ (19 / 20 : ℝ) ^ (-2 : ℝ) := hrpow_le
          _ = 400 / 361 := hpow2
      rw [hLHS, htau0, hpiL]
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ (eos.pEOS (19 / 20) (stateEntropy eos (U 0)) - 9 / 5) ^ 2 := by
        nlinarith
      have ha2 : 2 * a 0 ^ 2 = 32 := by norm_num [a]
      rw [ha2]
      linarith
    · have hzero : velocity (U (j + 1)) - velocity (U j) = 0 := by
        rw [hvel, hvel]
        rcases lt_or_gt_of_ne hj with hj_neg | hj_pos
        · have hj0 : j ≤ 0 := hj_neg.le
          have hj1 : j + 1 ≤ 0 := by omega
          dsimp [u]; simp [hj0, hj1]
        · have hj0 : ¬(j ≤ 0) := by omega
          have hj1 : ¬(j + 1 ≤ 0) := by omega
          dsimp [u]; simp [hj0, hj1]
      rw [hzero]
      norm_num
      positivity
  have hCoR : ∀ j, (1 - θ j) ^ 2 * (velocity (U (j + 1)) - velocity (U j)) ^ 2 / 8 ≤
      (eos.pEOS (rpTauRStar (U j).1 (velocity (U j)) (p j) (φ j)
          (U (j + 1)).1 (velocity (U (j + 1))) (p (j + 1)) (φ (j + 1)) (a j))
          (stateEntropy eos (U (j + 1))) -
        rpPiRStar (velocity (U j)) (p j) (U j).1 (φ j)
          (velocity (U (j + 1))) (p (j + 1)) (U (j + 1)).1 (φ (j + 1)) (a j)) ^ 2 /
        (2 * a j ^ 2) := fun j ↦ by
    by_cases hj : j = 0
    · subst hj
      have hLHS : (1 - θ 0) ^ 2 * (velocity (U (0 + 1)) - velocity (U 0)) ^ 2 / 8 =
          1 / 3200 := by
        rw [show (0 + 1 : ℤ) = 1 by norm_num, hvel 0, hvel 1]
        dsimp [θ, u]
        norm_num
      have htau0 := (htau_val 0).2
      simp only [ite_true] at htau0
      have hpiR : rpPiRStar (velocity (U 0)) (p 0) (U 0).1 (φ 0)
          (velocity (U (0 + 1))) (p (0 + 1)) (U (0 + 1)).1 (φ (0 + 1)) (a 0) = 4 / 5 := by
        rw [rpPiRStar_def, rpPiStar_def, rpPiJump_def, show (0 + 1 : ℤ) = 1 by norm_num,
          hvel 0, hvel 1]
        dsimp [U, u, p, φ, a]
        norm_num
      have hpEOS_lo : 3 / 2 ≤ eos.pEOS (43 / 40) (stateEntropy eos (U 1)) := by
        change _ ≤ (idealGasEOS (5 / 3) (by norm_num)).pEOS (43 / 40) (stateEntropy eos (U 1))
        rw [idealGasEOS_pEOS_apply (5 / 3) (by norm_num) _ (by norm_num),
          idealGasEOS_eEOS_apply, hexp_s 1]
        have he0_1 : e0 1 = 3 := rfl
        rw [he0_1, show (1 - 5 / 3 : ℝ) = -2 / 3 by norm_num]
        have hrpow : (43 / 40 : ℝ) ^ (-2 / 3 : ℝ) / (43 / 40) =
            (43 / 40 : ℝ) ^ (-5 / 3 : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one (43 / 40), ← Real.rpow_add (by norm_num)]
          congr 1; norm_num
        have hrpow_ge : (43 / 40 : ℝ) ^ (-2 : ℝ) ≤ (43 / 40 : ℝ) ^ (-5 / 3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have hpow2 : (43 / 40 : ℝ) ^ (-2 : ℝ) = 1600 / 1849 := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
            Real.rpow_natCast]
          norm_num
        calc
          (3 / 2 : ℝ) ≤ 2 * (1600 / 1849) := by norm_num
          _ = 2 * ((43 / 40 : ℝ) ^ (-2 : ℝ)) := by rw [hpow2]
          _ ≤ 2 * ((43 / 40 : ℝ) ^ (-5 / 3 : ℝ)) := by linarith
          _ = 2 * ((43 / 40 : ℝ) ^ (-2 / 3 : ℝ) / (43 / 40)) := by rw [hrpow]
          _ = (5 / 3 - 1) * ((43 / 40 : ℝ) ^ (-2 / 3 : ℝ) * 3) / (43 / 40) := by ring
      rw [hLHS, htau0, hpiR]
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ (eos.pEOS (43 / 40) (stateEntropy eos (U 1)) - 4 / 5) ^ 2 := by
        nlinarith
      have ha2 : 2 * a 0 ^ 2 = 32 := by norm_num [a]
      rw [ha2]
      linarith
    · have hzero : velocity (U (j + 1)) - velocity (U j) = 0 := by
        rw [hvel, hvel]
        rcases lt_or_gt_of_ne hj with hj_neg | hj_pos
        · have hj0 : j ≤ 0 := hj_neg.le
          have hj1 : j + 1 ≤ 0 := by omega
          dsimp [u]; simp [hj0, hj1]
        · have hj0 : ¬(j ≤ 0) := by omega
          have hj1 : ¬(j + 1 ≤ 0) := by omega
          dsimp [u]; simp [hj0, hj1]
      rw [hzero]
      norm_num
      positivity
  have huStar_val : ∀ k, interfaceVelAt U p φ a k =
      if k < 0 then 0 else if k = 0 then -1 / 5 else 1 / 10 := fun k ↦ by
    rw [interfaceVelAt_def, interfaceVel_def, hvel, hvel]
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · have hk0 : k ≤ 0 := hk_neg.le
      have hk1 : k + 1 ≤ 0 := by omega
      dsimp [U, u, p, φ, a]
      simp [hk_neg, hk0, hk1]
    · dsimp [U, u, p, φ, a]
      norm_num
    · have hk0 : ¬(k ≤ 0) := by omega
      have hk1 : ¬(k + 1 ≤ 0) := by omega
      have hne : ¬(k < 0) := by omega
      have hne0 : k ≠ 0 := hk_pos.ne'
      dsimp [U, u, p, φ, a]
      simp [hk0, hk1, hne, hne0]
  have hcfl : ∀ j, (dt / dx) *
      (2 * max (max (1 / (U (j - 1)).1) (1 / (U j).1) * a (j - 1))
          (max (1 / (U j).1) (1 / (U (j + 1)).1) * a j) +
        (uPos (interfaceVelAt U p φ a j) - uNeg (interfaceVelAt U p φ a (j - 1)))) < 1 :=
    fun j ↦ by
      rw [huStar_val j, huStar_val (j - 1), uPos_def, uNeg_def]
      dsimp [U, a, dt, dx]
      split_ifs <;> norm_num
  have hfslp_res := fslp_stability eos (by dsimp [dt]; norm_num) (by dsimp [dx]; norm_num)
    hU_adm hp_val ha_pos htau hsubL hsubR hCoL hCoR hcfl
  exact ⟨⟨by norm_num, by norm_num⟩, hnondeg, hU_adm, hp_val, ha_pos, htau, hsubL, hsubR,
    hCoL, hCoR, hcfl, hfslp_res⟩

end Papers.arxiv_2203_14596
