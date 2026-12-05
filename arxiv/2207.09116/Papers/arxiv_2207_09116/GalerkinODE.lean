module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huimin Yu, Xiaomin Zhang, Jiawei Sun,
   "Time-periodic solution to nonhomogeneous isentropic compressible Euler equations with
   time-periodic boundary conditions", arXiv:2207.09116, https://arxiv.org/abs/2207.09116.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2207_09116.GalerkinVecField

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Spectral Galerkin ODE Flow, Two-Sided $H^2$ Grönwall Bound, and $L^2$ Cauchy Estimate

Finite-dimensional Fourier Galerkin ODE approximation on `GalerkinState N` for `(4.1)` /
`(4.3)`, solved globally forward and backward from arbitrary `x₀ ∈ [0, L]` via `ODE.nonautFlow`,
with unconditional two-sided $H^2$ Grönwall bound and uniform $L^2$ Cauchy estimate
(`arXiv:2207.09116v1`).

## Main declarations

- `Papers.arxiv_2207_09116.exists_galerkin_ode_family`: global existence on `[0, L]`, two-sided
  $H^2$ exponential bound, exact ODE derivative identity, uniform $H^1$ RHS bound, and uniform
  $L^2$ Cauchy decay as `N → ∞`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09116

open Complex CompressibleEuler Filter MeasureTheory Set TauCeti
open scoped ContDiff Real Topology

section GalerkinODEEstimate

private lemma inclusion_real_smul {r s : ℝ} (h : r ≤ s) (c : ℝ) (u : CircleSobolev s ℂ) :
    CircleSobolev.inclusion h (c • u) = c • CircleSobolev.inclusion h u :=
  CircleSobolev.ext (funext fun n ↦ by
    simp only [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_real_smul, Pi.smul_apply])

private lemma derivative_real_smul (P : ℝ) [Fact (0 < P)] {r s : ℝ} (h : r + 1 ≤ s) (c : ℝ)
    (u : CircleSobolev s ℂ) :
    CircleSobolev.derivative P (s := r) h (c • u) =
      c • CircleSobolev.derivative P (s := r) h u :=
  CircleSobolev.ext (funext fun n ↦ by
    simp only [CircleSobolev.coeff_derivative, CircleSobolev.coeff_real_smul, Pi.smul_apply,
      real_smul, smul_eq_mul]
    ring)

private lemma galerkin_slice_energy_eq_integral (P : ℝ) [Fact (0 < P)] (N : ℕ)
    (w : GalerkinState N) :
    let f₁ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
      (trigPolyToSobolev 4 N w.1)
    let f₂ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
      (trigPolyToSobolev 4 N w.2)
    galerkinH2EnergySq P w = ∫ t in (0 : ℝ)..P,
      (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
        f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2) := by
  dsimp only
  let w14 := trigPolyToSobolev 4 N w.1; let w24 := trigPolyToSobolev 4 N w.2
  let w12 := trigPolyToSobolev 2 N w.1; let w22 := trigPolyToSobolev 2 N w.2
  have h1_eq : ∀ t, realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) w12 t =
      realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) w14 t := fun t ↦ by
    dsimp only [w12, w14]
    rw [← inclusion_trigPolyToSobolev (by norm_num : (2 : ℝ) ≤ 4) N w.1,
      realToContinuousMap_inclusion]
  have h2_eq : ∀ t, realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) w22 t =
      realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) w24 t := fun t ↦ by
    dsimp only [w22, w24]
    rw [← inclusion_trigPolyToSobolev (by norm_num : (2 : ℝ) ≤ 4) N w.2,
      realToContinuousMap_inclusion]
  have hf1_cd := (contDiff_three_of_four P w14).1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hf2_cd := (contDiff_three_of_four P w24).1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hi1 : IntervalIntegrable (fun t ↦ realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
      w14 t ^ 2 + deriv (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) w14) t ^ 2 +
      iteratedDeriv 2 (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) w14) t ^ 2)
      volume 0 P :=
    (((hf1_cd.continuous.pow 2).add ((hf1_cd.continuous_deriv one_le_two).pow 2)).add
      ((hf1_cd.continuous_iteratedDeriv 2 le_rfl).pow 2)).intervalIntegrable 0 P
  have hi2 : IntervalIntegrable (fun t ↦ realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
      w24 t ^ 2 + deriv (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) w24) t ^ 2 +
      iteratedDeriv 2 (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) w24) t ^ 2)
      volume 0 P :=
    (((hf2_cd.continuous.pow 2).add ((hf2_cd.continuous_deriv one_le_two).pow 2)).add
      ((hf2_cd.continuous_iteratedDeriv 2 le_rfl).pow 2)).intervalIntegrable 0 P
  rw [galerkinH2EnergySq_def,
    periodicH2EnergySq_eq_integral P 0 hf1_cd (isRealValued_trigPolyToSobolev 2 N w.1) h1_eq,
    periodicH2EnergySq_eq_integral P 0 hf2_cd (isRealValued_trigPolyToSobolev 2 N w.2) h2_eq,
    zero_add, ← intervalIntegral.integral_add hi1 hi2]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

private lemma galerkin_ode_h2_and_ode {a γ L P ρBar uBar : ℝ} [hP : Fact (0 < P)]
    (ha : 0 < a) (hγ : 1 < γ) (hρBar : 0 < ρBar)
    (hsnc : isenSoundSpeed a γ ρBar < uBar) {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α)
    {δ C C_rhs : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hpair : ∀ (c : ℝ) (f₁ f₂ : ℝ → ℝ),
      ContDiff ℝ 3 f₁ → ContDiff ℝ 3 f₂ →
      Function.Periodic f₁ P → Function.Periodic f₂ P →
      ∫ t in c..c + P,
        (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
         f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2) ≤ δ ^ 2 →
      let R₁ := pertRhs1 a γ ρBar uBar α f₁ f₂
      let R₂ := pertRhs2 a γ ρBar uBar α f₁ f₂
      (∀ t : ℝ, (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda1 a γ ρBar uBar α f₁ f₂ t ∧
          (uBar + isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda2 a γ ρBar uBar α f₁ f₂ t) ∧
        ContDiff ℝ 2 R₁ ∧ ContDiff ℝ 2 R₂ ∧
        Function.Periodic R₁ P ∧ Function.Periodic R₂ P ∧
        |∫ t in c..c + P,
          (f₁ t * R₁ t + deriv f₁ t * deriv R₁ t + iteratedDeriv 2 f₁ t * iteratedDeriv 2 R₁ t +
           f₂ t * R₂ t + deriv f₂ t * deriv R₂ t + iteratedDeriv 2 f₂ t * iteratedDeriv 2 R₂ t)| ≤
          (C / 2) * ∫ t in c..c + P,
            (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
             f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2) ∧
        ∫ t in c..c + P, (R₁ t ^ 2 + deriv R₁ t ^ 2 + R₂ t ^ 2 + deriv R₂ t ^ 2) ≤
          C_rhs * ∫ t in c..c + P,
            (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
             f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 L) {a₀₁ a₀₂ : CircleSobolev 2 ℂ}
    (ha₀₁ : IsRealValued a₀₁) (ha₀₂ : IsRealValued a₀₂)
    (hE₀_exp : (periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂) * Real.exp (C * L) ≤
      (δ / 2) ^ 2) :
    let hF_p := forcingIntegral_periodic hα
    let F_vec := fun N ↦
      galerkinVecField a γ P ρBar uBar hγ hsnc hα.continuous hα.periodic hF_p δ N
    let v₀ : (N : ℕ) → GalerkinState N := fun N ↦
      (projToTrigPoly N (CircleSobolev.inclusion (by norm_num) a₀₁)
          (isRealValued_inclusion (by norm_num) ha₀₁),
        projToTrigPoly N (CircleSobolev.inclusion (by norm_num) a₀₂)
          (isRealValued_inclusion (by norm_num) ha₀₂))
    let v : (N : ℕ) → ℝ → GalerkinState N := fun N ↦
      ODE.nonautFlow (fun _ ↦ F_vec N) 0 L x₀ (v₀ N)
    (∀ N, v N x₀ = v₀ N) ∧
    (∀ N, ContinuousOn (v N) (Icc 0 L)) ∧
    (∀ N, ∀ x ∈ Icc 0 L, galerkinH2EnergySq P (v N x) ≤
      (periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂) * Real.exp (C * |x - x₀|)) ∧
    (∀ N, ∀ x ∈ Icc 0 L,
      let f₁ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
        (trigPolyToSobolev 4 N (v N x).1)
      let f₂ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
        (trigPolyToSobolev 4 N (v N x).2)
      ∃ (v' : GalerkinState N) (R₁_s R₂_s : CircleSobolev 1 ℂ),
        HasDerivWithinAt (v N) v' (Icc 0 L) x ∧
        (v'.1 : CircleSobolev 0 ℂ) =
          projN 0 N (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) R₁_s) ∧
        (v'.2 : CircleSobolev 0 ℂ) =
          projN 0 N (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) R₂_s) ∧
        IsRealValued R₁_s ∧ IsRealValued R₂_s ∧
        (∀ t : ℝ, realToContinuousMap P (by norm_num) R₁_s t = pertRhs1 a γ ρBar uBar α f₁ f₂ t) ∧
        (∀ t : ℝ, realToContinuousMap P (by norm_num) R₂_s t = pertRhs2 a γ ρBar uBar α f₁ f₂ t) ∧
        periodicH1EnergySq P R₁_s + periodicH1EnergySq P R₂_s ≤
          C_rhs * galerkinH2EnergySq P (v N x) ∧
        ∀ t : ℝ,
          (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda1 a γ ρBar uBar α f₁ f₂ t ∧
          (uBar + isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda2 a γ ρBar uBar α f₁ f₂ t) := by
  have hF_p := forcingIntegral_periodic hα
  let F_vec : (N : ℕ) → GalerkinState N → GalerkinState N := fun N ↦
    galerkinVecField a γ P ρBar uBar hγ hsnc hα.continuous hα.periodic hF_p δ N
  let v₀ : (N : ℕ) → GalerkinState N := fun N ↦
    (projToTrigPoly N (CircleSobolev.inclusion (by norm_num) a₀₁)
        (isRealValued_inclusion (by norm_num) ha₀₁),
      projToTrigPoly N (CircleSobolev.inclusion (by norm_num) a₀₂)
        (isRealValued_inclusion (by norm_num) ha₀₂))
  let v : (N : ℕ) → ℝ → GalerkinState N := fun N ↦
    ODE.nonautFlow (fun _ ↦ F_vec N) 0 L x₀ (v₀ N)
  have hF_prop : ∀ N, Continuous (F_vec N) ∧
      ∃ K : ℝ, ∀ x y, ‖F_vec N x - F_vec N y‖ ≤ K * ‖x - y‖ :=
    fun N ↦ galerkinVecField_continuous_and_lipschitz hγ hsnc hα hδ N
  have hv_cont : ∀ N, ContinuousOn (v N) (Icc 0 L) := fun N ↦ by
    have : FiniteDimensional ℝ (trigPolySubmodule N) := finiteDimensional_trigPolySubmodule N
    obtain ⟨hFc, K, hFl⟩ := hF_prop N
    have hFc2 : ContinuousOn (Function.uncurry fun (_ : ℝ) ↦ F_vec N) (Icc 0 L ×ˢ Set.univ) :=
      hFc.continuousOn.comp continuousOn_snd fun _ _ ↦ Set.mem_univ _
    exact ODE.continuousOn_nonautFlow hx₀ hFc2 (fun _ _ ↦ hFl) (v₀ N)
  have hv_deriv : ∀ N, ∀ x ∈ Icc 0 L,
      HasDerivWithinAt (v N) (F_vec N (v N x)) (Icc 0 L) x := fun N x hx ↦ by
    have : FiniteDimensional ℝ (trigPolySubmodule N) := finiteDimensional_trigPolySubmodule N
    obtain ⟨hFc, K, hFl⟩ := hF_prop N
    have hFc2 : ContinuousOn (Function.uncurry fun (_ : ℝ) ↦ F_vec N) (Icc 0 L ×ˢ Set.univ) :=
      hFc.continuousOn.comp continuousOn_snd fun _ _ ↦ Set.mem_univ _
    exact ODE.hasDerivWithinAt_nonautFlow hx₀ hFc2 (fun _ _ ↦ hFl) (v₀ N) hx
  have hv_init : ∀ N, v N x₀ = v₀ N := fun N ↦ ODE.nonautFlow_init _ hx₀ (v₀ N)
  have hv₀_energy : ∀ N, galerkinH2EnergySq P (v₀ N) ≤
      periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂ := fun N ↦ by
    have h1 : trigPolyToSobolev 2 N (v₀ N).1 = projN 2 N a₀₁ :=
      CircleSobolev.ext (funext fun n ↦ by simp [v₀])
    have h2 : trigPolyToSobolev 2 N (v₀ N).2 = projN 2 N a₀₂ :=
      CircleSobolev.ext (funext fun n ↦ by simp [v₀])
    rw [galerkinH2EnergySq_def, h1, h2]
    exact add_le_add (periodicH2EnergySq_projN_le P N a₀₁) (periodicH2EnergySq_projN_le P N a₀₂)
  have hv_h2_gron : ∀ N, ∀ x ∈ Icc 0 L, galerkinH2EnergySq P (v N x) ≤
      (periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂) * Real.exp (C * |x - x₀|) :=
    fun N ↦ by
      let E : ℝ → ℝ := fun x ↦ galerkinH2EnergySq P (v N x)
      let E' : ℝ → ℝ := fun x ↦
        2 * P *
          ((realInner (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
              (trigPolyToSobolev 2 N (v N x).1))
              (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
                (trigPolyToSobolev 2 N (F_vec N (v N x)).1)) +
            realInner (CircleSobolev.derivative P (s := 0) (by norm_num)
              (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
                (trigPolyToSobolev 2 N (v N x).1)))
              (CircleSobolev.derivative P (s := 0) (by norm_num)
              (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
                (trigPolyToSobolev 2 N (F_vec N (v N x)).1))) +
            realInner (CircleSobolev.derivative P (s := 0) (by norm_num)
              (CircleSobolev.derivative P (s := 1) (by norm_num)
                (trigPolyToSobolev 2 N (v N x).1)))
              (CircleSobolev.derivative P (s := 0) (by norm_num)
              (CircleSobolev.derivative P (s := 1) (by norm_num)
                (trigPolyToSobolev 2 N (F_vec N (v N x)).1)))) +
           (realInner (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
              (trigPolyToSobolev 2 N (v N x).2))
              (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
                (trigPolyToSobolev 2 N (F_vec N (v N x)).2)) +
            realInner (CircleSobolev.derivative P (s := 0) (by norm_num)
              (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
                (trigPolyToSobolev 2 N (v N x).2)))
              (CircleSobolev.derivative P (s := 0) (by norm_num)
              (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
                (trigPolyToSobolev 2 N (F_vec N (v N x)).2))) +
            realInner (CircleSobolev.derivative P (s := 0) (by norm_num)
              (CircleSobolev.derivative P (s := 1) (by norm_num)
                (trigPolyToSobolev 2 N (v N x).2)))
              (CircleSobolev.derivative P (s := 0) (by norm_num)
              (CircleSobolev.derivative P (s := 1) (by norm_num)
                (trigPolyToSobolev 2 N (F_vec N (v N x)).2)))))
      have hEd : ∀ x ∈ Icc 0 L, HasDerivWithinAt E (E' x) (Icc 0 L) x := fun x hx ↦
        galerkinDerivH2HasDeriv (hv_deriv N x hx)
      have hEbd : ∀ x ∈ Icc 0 L, |E' x| ≤ C * E x + 0 := fun x _ ↦ by
        rw [add_zero]
        by_cases hhi : (7 * δ / 8) ^ 2 ≤ E x
        · have hcut : galerkinCutoff δ (E x) = 0 := galerkinCutoff_eq_zero_of_ge hδ hhi
          have hF0 : F_vec N (v N x) = 0 := by
            dsimp only [F_vec]; rw [galerkinVecField_def]; dsimp only
            rw [show galerkinH2EnergySq P (v N x) = E x from rfl, hcut, zero_smul]
          have hri0 : ∀ u : CircleSobolev 0 ℂ, realInner u 0 = 0 := fun u ↦
            abs_nonpos_iff.mp ((abs_realInner_le u 0).trans (by simp))
          have hE'0 : E' x = 0 := by
            dsimp only [E']; rw [hF0]
            simp only [Prod.fst_zero, Prod.snd_zero, map_zero, hri0, add_zero, mul_zero]
          rw [hE'0, abs_zero]
          exact mul_nonneg hC.le (galerkinH2EnergySq_nonneg P _)
        · have hlt_d : E x ≤ δ ^ 2 := by
            have hlt := not_le.mp hhi
            have : (7 * δ / 8) ^ 2 ≤ δ ^ 2 := by nlinarith
            exact hlt.le.trans this
          let f₁ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
            (trigPolyToSobolev 4 N (v N x).1)
          let f₂ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
            (trigPolyToSobolev 4 N (v N x).2)
          have hEn_f : ∫ t in (0 : ℝ)..(0 + P),
              (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
                f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2) ≤ δ ^ 2 := by
            rw [zero_add, ← galerkin_slice_energy_eq_integral P N (v N x)]; exact hlt_d
          have hpr := hpair 0 f₁ f₂ (contDiff_three_of_four P _).1 (contDiff_three_of_four P _).1
            (realToContinuousMap_periodic P _ _) (realToContinuousMap_periodic P _ _) hEn_f
          have hcl1 : galerkinClampedRhs1 a γ P ρBar uBar α (v N x) =
              pertRhs1 a γ ρBar uBar α f₁ f₂ := funext fun t ↦ by
            rw [galerkinClampedRhs1_def, pertRhs1_def]; dsimp only; rw [max_eq_right (hpr.1 t).1]
          have hcl2 : galerkinClampedRhs2 a γ P ρBar uBar α (v N x) =
              pertRhs2 a γ ρBar uBar α f₁ f₂ := funext fun t ↦ by
            rw [galerkinClampedRhs2_def, pertRhs2_def]; dsimp only
            have hc_nn : 0 ≤ isenSoundSpeed a γ ρBar :=
              (isenSoundSpeed_pos ha (by linarith) hρBar).le
            rw [max_eq_right (le_trans (by linarith) (hpr.1 t).2)]
          let hcp := continuous_periodic_galerkinClampedRhs hγ hsnc hα.continuous hα.periodic hF_p
            (v N x)
          let s₁ := CircleSobolev.ofContinuousMap P (periodicRealToCircleC hcp.1 hcp.2.1)
          let s₂ := CircleSobolev.ofContinuousMap P (periodicRealToCircleC hcp.2.2.1 hcp.2.2.2)
          have hs₁ : IsRealValued s₁ := isRealValued_ofContinuousMap P _ fun y ↦ by
            obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y; simp
          have hs₂ : IsRealValued s₂ := isRealValued_ofContinuousMap P _ fun y ↦ by
            obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y; simp
          let r₁ := projToTrigPoly N s₁ hs₁; let r₂ := projToTrigPoly N s₂ hs₂
          let ψ := galerkinCutoff δ (E x)
          have hF1_eq : (F_vec N (v N x)).1 = ψ • r₁ := rfl
          have hF2_eq : (F_vec N (v N x)).2 = ψ • r₂ := rfl
          have hI1 := realInner_trigPoly_derivative_eq_integral (v N x).1
            hpr.2.1 hpr.2.2.2.1 r₁ (by
              simp only [r₁, coe_projToTrigPoly]
              have heq1 : periodicRealToCircleC hcp.1 hcp.2.1 =
                  periodicRealToCircleC hpr.2.1.continuous hpr.2.2.2.1 :=
                ContinuousMap.ext fun y ↦ by
                  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
                  change (galerkinClampedRhs1 a γ P ρBar uBar α (v N x) t : ℂ) =
                    (pertRhs1 a γ ρBar uBar α f₁ f₂ t : ℂ)
                  rw [hcl1]
              exact congrArg (projN 0 N ∘ CircleSobolev.ofContinuousMap P) heq1)
          have hI2 := realInner_trigPoly_derivative_eq_integral (v N x).2
            hpr.2.2.1 hpr.2.2.2.2.1 r₂ (by
              simp only [r₂, coe_projToTrigPoly]
              have heq2 : periodicRealToCircleC hcp.2.2.1 hcp.2.2.2 =
                  periodicRealToCircleC hpr.2.2.1.continuous hpr.2.2.2.2.1 :=
                ContinuousMap.ext fun y ↦ by
                  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
                  change (galerkinClampedRhs2 a γ P ρBar uBar α (v N x) t : ℂ) =
                    (pertRhs2 a γ ρBar uBar α f₁ f₂ t : ℂ)
                  rw [hcl2]
              exact congrArg (projN 0 N ∘ CircleSobolev.ofContinuousMap P) heq2)
          have hic1 : IntervalIntegrable (fun t ↦ f₁ t * pertRhs1 a γ ρBar uBar α f₁ f₂ t +
              deriv f₁ t * deriv (pertRhs1 a γ ρBar uBar α f₁ f₂) t +
              iteratedDeriv 2 f₁ t * iteratedDeriv 2 (pertRhs1 a γ ρBar uBar α f₁ f₂) t)
              volume 0 P := by
            have hcf := (contDiff_three_of_four P (trigPolyToSobolev 4 N (v N x).1)).1
            have hcr := hpr.2.1
            exact (((hcf.continuous.mul hcr.continuous).add
              ((hcf.continuous_deriv (by norm_num)).mul
                (hcr.continuous_deriv one_le_two))).add
              ((hcf.continuous_iteratedDeriv 2 (by norm_num)).mul
                (hcr.continuous_iteratedDeriv 2 le_rfl))).intervalIntegrable 0 P
          have hic2 : IntervalIntegrable (fun t ↦ f₂ t * pertRhs2 a γ ρBar uBar α f₁ f₂ t +
              deriv f₂ t * deriv (pertRhs2 a γ ρBar uBar α f₁ f₂) t +
              iteratedDeriv 2 f₂ t * iteratedDeriv 2 (pertRhs2 a γ ρBar uBar α f₁ f₂) t)
              volume 0 P := by
            have hcf := (contDiff_three_of_four P (trigPolyToSobolev 4 N (v N x).2)).1
            have hcr := hpr.2.2.1
            exact (((hcf.continuous.mul hcr.continuous).add
              ((hcf.continuous_deriv (by norm_num)).mul
                (hcr.continuous_deriv one_le_two))).add
              ((hcf.continuous_iteratedDeriv 2 (by norm_num)).mul
                (hcr.continuous_iteratedDeriv 2 le_rfl))).intervalIntegrable 0 P
          have hE'eq : E' x = 2 * ψ * ∫ t in (0 : ℝ)..P,
              (f₁ t * pertRhs1 a γ ρBar uBar α f₁ f₂ t +
               deriv f₁ t * deriv (pertRhs1 a γ ρBar uBar α f₁ f₂) t +
               iteratedDeriv 2 f₁ t * iteratedDeriv 2 (pertRhs1 a γ ρBar uBar α f₁ f₂) t +
               f₂ t * pertRhs2 a γ ρBar uBar α f₁ f₂ t +
               deriv f₂ t * deriv (pertRhs2 a γ ρBar uBar α f₁ f₂) t +
               iteratedDeriv 2 f₂ t * iteratedDeriv 2 (pertRhs2 a γ ρBar uBar α f₁ f₂) t) := by
            dsimp only [E']
            rw [hF1_eq, hF2_eq]
            simp only [map_smul, inclusion_real_smul, derivative_real_smul, realInner_smul_right]
            have hfac : ∀ p11 p12 p13 p21 p22 p23 : ℝ,
                2 * P * ((ψ * p11 + ψ * p12 + ψ * p13) + (ψ * p21 + ψ * p22 + ψ * p23)) =
                  2 * ψ * (P * (p11 + p12 + p13) + P * (p21 + p22 + p23)) := fun _ _ _ _ _ _ ↦ by
              ring
            rw [hfac, hI1, hI2, ← intervalIntegral.integral_add hic1 hic2]
            congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by ring
          rw [hE'eq, abs_mul, abs_mul, abs_two, abs_of_nonneg galerkinCutoff_bounds.1]
          have hpair_b := hpr.2.2.2.2.2.1
          rw [zero_add] at hpair_b
          change |∫ t in (0 : ℝ)..P, _| ≤ (C / 2) * ∫ t in (0 : ℝ)..P, _ at hpair_b
          rw [← galerkin_slice_energy_eq_integral P N (v N x)] at hpair_b
          have h2ψ : 2 * ψ ≤ 2 := by linarith [galerkinCutoff_bounds (δ := δ) (E := E x).2]
          calc 2 * ψ * |∫ t in (0 : ℝ)..P, _|
              ≤ 2 * ((C / 2) * E x) := mul_le_mul h2ψ hpair_b (abs_nonneg _) zero_le_two
            _ = C * E x := by ring
      have hgr := two_sided_affine_gronwall hx₀ hC le_rfl hEd hEbd
      intro x hx
      calc galerkinH2EnergySq P (v N x) ≤ (galerkinH2EnergySq P (v N x₀) + 0 / C) *
            Real.exp (C * |x - x₀|) := hgr x hx
        _ = galerkinH2EnergySq P (v₀ N) * Real.exp (C * |x - x₀|) := by
            rw [hv_init N, zero_div, add_zero]
        _ ≤ (periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂) * Real.exp (C * |x - x₀|) :=
            mul_le_mul_of_nonneg_right (hv₀_energy N) (Real.exp_pos _).le
  have hv_small : ∀ N, ∀ x ∈ Icc 0 L, galerkinH2EnergySq P (v N x) ≤ (δ / 2) ^ 2 :=
    fun N x hx ↦ by
      have habs : |x - x₀| ≤ L :=
        abs_sub_le_iff.mpr ⟨by linarith [hx.2, hx₀.1], by linarith [hx.1, hx₀.2]⟩
      calc galerkinH2EnergySq P (v N x)
          ≤ (periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂) * Real.exp (C * |x - x₀|) :=
            hv_h2_gron N x hx
        _ ≤ (periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂) * Real.exp (C * L) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hC.le))
              (add_nonneg (periodicH2EnergySq_nonneg P _) (periodicH2EnergySq_nonneg P _))
        _ ≤ (δ / 2) ^ 2 := hE₀_exp
  refine ⟨hv_init, hv_cont, hv_h2_gron, fun N x hx ↦ ?_⟩
  dsimp only
  let f₁ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
    (trigPolyToSobolev 4 N (v N x).1)
  let f₂ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
    (trigPolyToSobolev 4 N (v N x).2)
  have hEn_d : galerkinH2EnergySq P (v N x) ≤ δ ^ 2 := (hv_small N x hx).trans (by nlinarith)
  have hEn_int : ∫ t in (0 : ℝ)..(0 + P),
      (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
        f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2) ≤ δ ^ 2 := by
    rw [zero_add, ← galerkin_slice_energy_eq_integral P N (v N x)]; exact hEn_d
  have hpr := hpair 0 f₁ f₂ (contDiff_three_of_four P _).1 (contDiff_three_of_four P _).1
    (realToContinuousMap_periodic P _ _) (realToContinuousMap_periodic P _ _) hEn_int
  obtain ⟨R₁_s, hR1_r, hR1_eq, hR1_en⟩ :=
    periodicH1EnergySq_of_contDiff (hpr.2.1.of_le one_le_two) hpr.2.2.2.1
  obtain ⟨R₂_s, hR2_r, hR2_eq, hR2_en⟩ :=
    periodicH1EnergySq_of_contDiff (hpr.2.2.1.of_le one_le_two) hpr.2.2.2.2.1
  have hcl1 : galerkinClampedRhs1 a γ P ρBar uBar α (v N x) =
      pertRhs1 a γ ρBar uBar α f₁ f₂ := funext fun t ↦ by
    rw [galerkinClampedRhs1_def, pertRhs1_def]; dsimp only; rw [max_eq_right (hpr.1 t).1]
  have hcl2 : galerkinClampedRhs2 a γ P ρBar uBar α (v N x) =
      pertRhs2 a γ ρBar uBar α f₁ f₂ := funext fun t ↦ by
    rw [galerkinClampedRhs2_def, pertRhs2_def]; dsimp only
    have hc_nn : 0 ≤ isenSoundSpeed a γ ρBar := (isenSoundSpeed_pos ha (by linarith) hρBar).le
    rw [max_eq_right (le_trans (by linarith) (hpr.1 t).2)]
  have hcut : galerkinCutoff δ (galerkinH2EnergySq P (v N x)) = 1 :=
    galerkinCutoff_eq_one_of_le hδ ((hv_small N x hx).trans (by nlinarith))
  refine ⟨F_vec N (v N x), R₁_s, R₂_s, hv_deriv N x hx, ?_, ?_, hR1_r, hR2_r,
    hR1_eq, hR2_eq, ?_, hpr.1⟩
  · dsimp only [F_vec]; rw [galerkinVecField_def]; dsimp only; rw [hcut, one_smul]
    simp only [coe_projToTrigPoly]
    congr 1
    rw [← ofContinuousMap_periodicReal_eq_inclusion (by norm_num) hR1_r
      (hpr.2.1.of_le one_le_two).continuous hpr.2.2.2.1 (funext hR1_eq)]
    exact congrArg (CircleSobolev.ofContinuousMap P) (ContinuousMap.ext fun y ↦ by
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y; simp [hcl1])
  · dsimp only [F_vec]; rw [galerkinVecField_def]; dsimp only; rw [hcut, one_smul]
    simp only [coe_projToTrigPoly]
    congr 1
    rw [← ofContinuousMap_periodicReal_eq_inclusion (by norm_num) hR2_r
      (hpr.2.2.1.of_le one_le_two).continuous hpr.2.2.2.2.1 (funext hR2_eq)]
    exact congrArg (CircleSobolev.ofContinuousMap P) (ContinuousMap.ext fun y ↦ by
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y; simp [hcl2])
  · have hic1 : IntervalIntegrable
        (fun t ↦ pertRhs1 a γ ρBar uBar α f₁ f₂ t ^ 2 +
          deriv (pertRhs1 a γ ρBar uBar α f₁ f₂) t ^ 2) volume 0 P :=
      ((hpr.2.1.continuous.pow 2).add
        ((hpr.2.1.continuous_deriv one_le_two).pow 2)).intervalIntegrable 0 P
    have hic2 : IntervalIntegrable
        (fun t ↦ pertRhs2 a γ ρBar uBar α f₁ f₂ t ^ 2 +
          deriv (pertRhs2 a γ ρBar uBar α f₁ f₂) t ^ 2) volume 0 P :=
      ((hpr.2.2.1.continuous.pow 2).add
        ((hpr.2.2.1.continuous_deriv one_le_two).pow 2)).intervalIntegrable 0 P
    rw [hR1_en, hR2_en, ← intervalIntegral.integral_add hic1 hic2,
      galerkin_slice_energy_eq_integral P N (v N x)]
    have hrhs := hpr.2.2.2.2.2.2
    rw [zero_add] at hrhs
    change ∫ t in (0 : ℝ)..P, _ ≤ C_rhs * ∫ t in (0 : ℝ)..P, _ at hrhs
    refine le_trans (le_of_eq (intervalIntegral.integral_congr fun t _ ↦ ?_)) hrhs
    dsimp only [f₁, f₂]; ring

private lemma galerkin_ode_l2_cauchy {a γ L P ρBar uBar δ C C_rhs : ℝ} [hP : Fact (0 < P)]
    (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) (hρBar : 0 < ρBar) {α : ℝ → ℝ}
    (hδ : 0 < δ) (hC : 0 < C) (hCrhs : 0 < C_rhs)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 L) {a₀₁ a₀₂ : CircleSobolev 2 ℂ}
    (ha₀₁ : IsRealValued a₀₁) (ha₀₂ : IsRealValued a₀₂)
    (hE₀_exp : (periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂) * Real.exp (C * L) ≤
      (δ / 2) ^ 2)
    {v : (N : ℕ) → ℝ → GalerkinState N}
    (hv_init : ∀ N, (v N x₀).1 =
        projToTrigPoly N (CircleSobolev.inclusion (by norm_num) a₀₁)
          (isRealValued_inclusion (by norm_num) ha₀₁) ∧
      (v N x₀).2 =
        projToTrigPoly N (CircleSobolev.inclusion (by norm_num) a₀₂)
          (isRealValued_inclusion (by norm_num) ha₀₂))
    (hv_h2_gron : ∀ N, ∀ x ∈ Icc 0 L, galerkinH2EnergySq P (v N x) ≤
      (periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂) * Real.exp (C * |x - x₀|))
    (hv_ode : ∀ N, ∀ x ∈ Icc 0 L,
      let f₁ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
        (trigPolyToSobolev 4 N (v N x).1)
      let f₂ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
        (trigPolyToSobolev 4 N (v N x).2)
      ∃ (v' : GalerkinState N) (R₁_s R₂_s : CircleSobolev 1 ℂ),
        HasDerivWithinAt (v N) v' (Icc 0 L) x ∧
        (v'.1 : CircleSobolev 0 ℂ) =
          projN 0 N (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) R₁_s) ∧
        (v'.2 : CircleSobolev 0 ℂ) =
          projN 0 N (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) R₂_s) ∧
        IsRealValued R₁_s ∧ IsRealValued R₂_s ∧
        (∀ t : ℝ, realToContinuousMap P (by norm_num) R₁_s t = pertRhs1 a γ ρBar uBar α f₁ f₂ t) ∧
        (∀ t : ℝ, realToContinuousMap P (by norm_num) R₂_s t = pertRhs2 a γ ρBar uBar α f₁ f₂ t) ∧
        periodicH1EnergySq P R₁_s + periodicH1EnergySq P R₂_s ≤
          C_rhs * galerkinH2EnergySq P (v N x) ∧
        ∀ t : ℝ,
          (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda1 a γ ρBar uBar α f₁ f₂ t ∧
          (uBar + isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda2 a γ ρBar uBar α f₁ f₂ t)
    {C_diff c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hCdiff : 0 < C_diff)
    (hequiv₁ : ∀ a : CircleSobolev 1 ℂ, c₁ * ‖a‖ ^ 2 ≤ periodicH1EnergySq P a)
    (hequiv₂ : ∀ a : CircleSobolev 2 ℂ, c₂ * ‖a‖ ^ 2 ≤ periodicH2EnergySq P a)
    (hL2pair : ∀ (c : ℝ) (f₁ f₂ g₁ g₂ : ℝ → ℝ),
      ContDiff ℝ 1 f₁ → ContDiff ℝ 1 f₂ → ContDiff ℝ 1 g₁ → ContDiff ℝ 1 g₂ →
      Function.Periodic f₁ P → Function.Periodic f₂ P →
      Function.Periodic g₁ P → Function.Periodic g₂ P →
      (∀ t : ℝ, (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda1 a γ ρBar uBar α f₁ f₂ t ∧
        (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda2 a γ ρBar uBar α f₁ f₂ t ∧
        (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda1 a γ ρBar uBar α g₁ g₂ t ∧
        (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda2 a γ ρBar uBar α g₁ g₂ t) →
      (∀ t : ℝ, |f₁ t| ≤ circleEmbedConst 2 * Real.sqrt ((δ / 2) ^ 2 / c₂) ∧
        |f₂ t| ≤ circleEmbedConst 2 * Real.sqrt ((δ / 2) ^ 2 / c₂) ∧
        |g₁ t| ≤ circleEmbedConst 2 * Real.sqrt ((δ / 2) ^ 2 / c₂) ∧
        |g₂ t| ≤ circleEmbedConst 2 * Real.sqrt ((δ / 2) ^ 2 / c₂)) →
      (∀ t : ℝ, |deriv f₁ t| ≤ circleEmbedConst 1 * (2 * π / P) * Real.sqrt ((δ / 2) ^ 2 / c₂) ∧
        |deriv f₂ t| ≤ circleEmbedConst 1 * (2 * π / P) * Real.sqrt ((δ / 2) ^ 2 / c₂) ∧
        |deriv g₁ t| ≤ circleEmbedConst 1 * (2 * π / P) * Real.sqrt ((δ / 2) ^ 2 / c₂) ∧
        |deriv g₂ t| ≤ circleEmbedConst 1 * (2 * π / P) * Real.sqrt ((δ / 2) ^ 2 / c₂)) →
      |∫ t in c..c + P,
        ((f₁ t - g₁ t) * (pertRhs1 a γ ρBar uBar α f₁ f₂ t - pertRhs1 a γ ρBar uBar α g₁ g₂ t) +
         (f₂ t - g₂ t) * (pertRhs2 a γ ρBar uBar α f₁ f₂ t - pertRhs2 a γ ρBar uBar α g₁ g₂ t))| ≤
        C_diff * ∫ t in c..c + P, ((f₁ t - g₁ t) ^ 2 + (f₂ t - g₂ t) ^ 2)) :
    let K_diff := 2 * C_diff + 1
    let C_init := 2 * P * ((δ / 2) ^ 2 / c₂)
    let C_tail := P * (C_rhs * (δ / 2) ^ 2 / c₁)
    let C_L2 := ((C_init + C_tail / K_diff) * Real.exp (K_diff * L)) / P + 1
    ∀ N M, N ≤ M → ∀ x ∈ Icc 0 L,
      ‖((v M x).1 : CircleSobolev 0 ℂ) - ((v N x).1 : CircleSobolev 0 ℂ)‖ ^ 2 +
        ‖((v M x).2 : CircleSobolev 0 ℂ) - ((v N x).2 : CircleSobolev 0 ℂ)‖ ^ 2 ≤
        C_L2 * (1 + (N : ℝ)) ^ (-2 : ℝ) := by
  have hP0 := hP.out
  let K_diff : ℝ := 2 * C_diff + 1
  have hKdiff : 0 < K_diff := by dsimp only [K_diff]; positivity
  let C_init : ℝ := 2 * P * ((δ / 2) ^ 2 / c₂)
  let C_tail : ℝ := P * (C_rhs * (δ / 2) ^ 2 / c₁)
  have hCtail_nn : 0 ≤ C_tail := by dsimp only [C_tail]; positivity
  let C_L2 : ℝ := ((C_init + C_tail / K_diff) * Real.exp (K_diff * L)) / P + 1
  let B_f : ℝ := Real.sqrt ((δ / 2) ^ 2 / c₂)
  let M₀ : ℝ := circleEmbedConst 2 * B_f
  let M₁ : ℝ := circleEmbedConst 1 * (2 * π / P) * B_f
  have hv_small : ∀ N, ∀ x ∈ Icc 0 L, galerkinH2EnergySq P (v N x) ≤ (δ / 2) ^ 2 :=
    fun N x hx ↦ by
      have habs : |x - x₀| ≤ L :=
        abs_sub_le_iff.mpr ⟨by linarith [hx.2, hx₀.1], by linarith [hx.1, hx₀.2]⟩
      calc galerkinH2EnergySq P (v N x)
          ≤ (periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂) * Real.exp (C * |x - x₀|) :=
            hv_h2_gron N x hx
        _ ≤ (periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂) * Real.exp (C * L) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hC.le))
              (add_nonneg (periodicH2EnergySq_nonneg P _) (periodicH2EnergySq_nonneg P _))
        _ ≤ (δ / 2) ^ 2 := hE₀_exp
  have hslice_bd : ∀ {K : ℕ} (uK : trigPolySubmodule K),
      periodicH2EnergySq P (trigPolyToSobolev 2 K uK) ≤ (δ / 2) ^ 2 →
      let f := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 K uK)
      ∀ t : ℝ, |f t| ≤ M₀ ∧ |deriv f t| ≤ M₁ := fun {K} uK hEu t ↦ by
    let u2 := trigPolyToSobolev 2 K uK
    have hu2_n : ‖u2‖ ≤ B_f := by
      have hsq : ‖u2‖ ^ 2 ≤ (δ / 2) ^ 2 / c₂ := by
        rw [le_div_iff₀ hc₂, mul_comm]; exact (hequiv₂ u2).trans hEu
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1
        (by rw [Real.sq_sqrt (by positivity)]; exact hsq)
    have hfeq : realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 K uK) =
        realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) u2 := funext fun τ ↦ by
      dsimp only [u2]
      rw [← inclusion_trigPolyToSobolev (by norm_num : (2 : ℝ) ≤ 4) K uK,
        realToContinuousMap_inclusion]
    have hder : deriv (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
        (trigPolyToSobolev 4 K uK)) t =
        realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1)
          (CircleSobolev.derivative P (s := 1) (by norm_num) u2) t := by
      rw [hfeq]
      exact (hasDerivAt_realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1)
        (by norm_num : (1 : ℝ) + 1 ≤ 2) u2 t).deriv
    refine ⟨?_, ?_⟩
    · rw [hfeq]
      exact (abs_realToContinuousMap_le P (by norm_num) u2 t).trans
        (mul_le_mul_of_nonneg_left hu2_n (circleEmbedConst_nonneg 2))
    · rw [hder]
      calc |realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1)
              (CircleSobolev.derivative P (s := 1) (by norm_num) u2) t|
          ≤ circleEmbedConst 1 * ‖CircleSobolev.derivative P (s := 1) (by norm_num) u2‖ :=
            abs_realToContinuousMap_le P (by norm_num) _ t
        _ ≤ circleEmbedConst 1 * (2 * π / P * ‖u2‖) := mul_le_mul_of_nonneg_left
            (CircleSobolev.norm_derivative_le P (by norm_num) u2) (circleEmbedConst_nonneg 1)
        _ ≤ circleEmbedConst 1 * (2 * π / P * B_f) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hu2_n (by positivity)) (circleEmbedConst_nonneg 1)
        _ = M₁ := by dsimp only [M₁]; ring
  dsimp only
  intro N M hNM
  let u₁ : ℝ → CircleSobolev 0 ℂ := fun ξ ↦
    ((v M ξ).1 : CircleSobolev 0 ℂ) - ((v N ξ).1 : CircleSobolev 0 ℂ)
  let u₂ : ℝ → CircleSobolev 0 ℂ := fun ξ ↦
    ((v M ξ).2 : CircleSobolev 0 ℂ) - ((v N ξ).2 : CircleSobolev 0 ℂ)
  let D : ℝ → ℝ := fun ξ ↦ P * (‖u₁ ξ‖ ^ 2 + ‖u₂ ξ‖ ^ 2)
  let LM1 : GalerkinState M →L[ℝ] CircleSobolev 0 ℂ :=
    (Submodule.subtypeL (trigPolySubmodule M)).comp
      (ContinuousLinearMap.fst ℝ (trigPolySubmodule M) (trigPolySubmodule M))
  let LM2 : GalerkinState M →L[ℝ] CircleSobolev 0 ℂ :=
    (Submodule.subtypeL (trigPolySubmodule M)).comp
      (ContinuousLinearMap.snd ℝ (trigPolySubmodule M) (trigPolySubmodule M))
  let LN1 : GalerkinState N →L[ℝ] CircleSobolev 0 ℂ :=
    (Submodule.subtypeL (trigPolySubmodule N)).comp
      (ContinuousLinearMap.fst ℝ (trigPolySubmodule N) (trigPolySubmodule N))
  let LN2 : GalerkinState N →L[ℝ] CircleSobolev 0 ℂ :=
    (Submodule.subtypeL (trigPolySubmodule N)).comp
      (ContinuousLinearMap.snd ℝ (trigPolySubmodule N) (trigPolySubmodule N))
  let rN : ℝ := (1 + (N : ℝ)) ^ (-2 : ℝ)
  have hrN_nn : 0 ≤ rN := by dsimp only [rN]; positivity
  have hrN_le1 : rN ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by norm_num)
  have hD_step : ∀ x ∈ Icc 0 L, ∃ D' : ℝ,
      HasDerivWithinAt D D' (Icc 0 L) x ∧
      |D'| ≤ K_diff * D x + C_tail * rN := fun x hx ↦ by
    obtain ⟨v'M, RM1, RM2, hdM, hM1, hM2, hRM1_r, hRM2_r, hRM1_eq, hRM2_eq, _, hlamM⟩ :=
      hv_ode M x hx
    obtain ⟨v'N, RN1, RN2, hdN, hN1, hN2, hRN1_r, hRN2_r, hRN1_eq, hRN2_eq, hRN_en, hlamN⟩ :=
      hv_ode N x hx
    let d1 : CircleSobolev 0 ℂ :=
      projN 0 M (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) RM1) -
      projN 0 N (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) RN1)
    let d2 : CircleSobolev 0 ℂ :=
      projN 0 M (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) RM2) -
      projN 0 N (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) RN2)
    have hu₁_d : HasDerivWithinAt u₁ d1 (Icc 0 L) x := by
      have h1 := LM1.hasFDerivAt.comp_hasDerivWithinAt x hdM
      have h2 := LN1.hasFDerivAt.comp_hasDerivWithinAt x hdN
      have heq1 : LM1 v'M =
          projN 0 M (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) RM1) := hM1
      have heq2 : LN1 v'N =
          projN 0 N (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) RN1) := hN1
      rw [heq1] at h1; rw [heq2] at h2; exact h1.sub h2
    have hu₂_d : HasDerivWithinAt u₂ d2 (Icc 0 L) x := by
      have h1 := LM2.hasFDerivAt.comp_hasDerivWithinAt x hdM
      have h2 := LN2.hasFDerivAt.comp_hasDerivWithinAt x hdN
      have heq1 : LM2 v'M =
          projN 0 M (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) RM2) := hM2
      have heq2 : LN2 v'N =
          projN 0 N (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) RN2) := hN2
      rw [heq1] at h1; rw [heq2] at h2; exact h1.sub h2
    let idL := ContinuousLinearMap.id ℝ (CircleSobolev 0 ℂ)
    have hD_der : HasDerivWithinAt D (2 * P * (realInner (u₁ x) d1 + realInner (u₂ x) d2))
        (Icc 0 L) x := by
      have h1 := hasDerivWithinAt_norm_sq_clm_comp idL hu₁_d
      have h2 := hasDerivWithinAt_norm_sq_clm_comp idL hu₂_d
      exact ((h1.add h2).const_mul P).congr_deriv
        (by dsimp only [idL, ContinuousLinearMap.id_apply]; ring)
    refine ⟨2 * P * (realInner (u₁ x) d1 + realInner (u₂ x) d2), hD_der, ?_⟩
    let tail1 := projN 0 M (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) RN1) -
      projN 0 N (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) RN1)
    let tail2 := projN 0 M (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) RN2) -
      projN 0 N (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) RN2)
    let main1 := projN 0 M (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (RM1 - RN1))
    let main2 := projN 0 M (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (RM2 - RN2))
    have hd1_eq : d1 = main1 + tail1 := by dsimp only [d1, main1, tail1]; simp only [map_sub]; abel
    have hd2_eq : d2 = main2 + tail2 := by dsimp only [d2, main2, tail2]; simp only [map_sub]; abel
    have hsplit : 2 * P * (realInner (u₁ x) d1 + realInner (u₂ x) d2) =
        2 * (P * (realInner (u₁ x) main1 + realInner (u₂ x) main2)) +
        2 * (P * (realInner (u₁ x) tail1 + realInner (u₂ x) tail2)) := by
      rw [hd1_eq, hd2_eq, realInner_add_right, realInner_add_right]; ring
    let fM₁ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
      (trigPolyToSobolev 4 M (v M x).1)
    let fM₂ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
      (trigPolyToSobolev 4 M (v M x).2)
    let fN₁ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
      (trigPolyToSobolev 4 N (v N x).1)
    let fN₂ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
      (trigPolyToSobolev 4 N (v N x).2)
    have hfM1_cd := (contDiff_three_of_four P (trigPolyToSobolev 4 M (v M x).1)).1.of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
    have hfM2_cd := (contDiff_three_of_four P (trigPolyToSobolev 4 M (v M x).2)).1.of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
    have hfN1_cd := (contDiff_three_of_four P (trigPolyToSobolev 4 N (v N x).1)).1.of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
    have hfN2_cd := (contDiff_three_of_four P (trigPolyToSobolev 4 N (v N x).2)).1.of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
    have hfM1_p : Function.Periodic fM₁ P := realToContinuousMap_periodic P _ _
    have hfM2_p : Function.Periodic fM₂ P := realToContinuousMap_periodic P _ _
    have hfN1_p : Function.Periodic fN₁ P := realToContinuousMap_periodic P _ _
    have hfN2_p : Function.Periodic fN₂ P := realToContinuousMap_periodic P _ _
    have hR1d_eq : (fun t ↦ pertRhs1 a γ ρBar uBar α fM₁ fM₂ t -
        pertRhs1 a γ ρBar uBar α fN₁ fN₂ t) =
        realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) (RM1 - RN1) :=
      funext fun t ↦ by rw [realToContinuousMap_sub, hRM1_eq t, hRN1_eq t]
    have hR2d_eq : (fun t ↦ pertRhs2 a γ ρBar uBar α fM₁ fM₂ t -
        pertRhs2 a γ ρBar uBar α fN₁ fN₂ t) =
        realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) (RM2 - RN2) :=
      funext fun t ↦ by rw [realToContinuousMap_sub, hRM2_eq t, hRN2_eq t]
    have hR1d_c : Continuous fun t ↦ pertRhs1 a γ ρBar uBar α fM₁ fM₂ t -
        pertRhs1 a γ ρBar uBar α fN₁ fN₂ t := by
      rw [hR1d_eq]; exact continuous_realToContinuousMap P _ _
    have hR2d_c : Continuous fun t ↦ pertRhs2 a γ ρBar uBar α fM₁ fM₂ t -
        pertRhs2 a γ ρBar uBar α fN₁ fN₂ t := by
      rw [hR2d_eq]; exact continuous_realToContinuousMap P _ _
    have hR1d_p : Function.Periodic (fun t ↦ pertRhs1 a γ ρBar uBar α fM₁ fM₂ t -
        pertRhs1 a γ ρBar uBar α fN₁ fN₂ t) P := by
      rw [hR1d_eq]; exact realToContinuousMap_periodic P _ _
    have hR2d_p : Function.Periodic (fun t ↦ pertRhs2 a γ ρBar uBar α fM₁ fM₂ t -
        pertRhs2 a γ ρBar uBar α fN₁ fN₂ t) P := by
      rw [hR2d_eq]; exact realToContinuousMap_periodic P _ _
    have hsub1_c : Continuous fun t ↦ fM₁ t - fN₁ t := hfM1_cd.continuous.sub hfN1_cd.continuous
    have hsub2_c : Continuous fun t ↦ fM₂ t - fN₂ t := hfM2_cd.continuous.sub hfN2_cd.continuous
    have hu1_eq : u₁ x = CircleSobolev.ofContinuousMap P
        (periodicRealToCircleC hsub1_c (hfM1_p.sub hfN1_p)) := by
      have hm1 := ofContinuousMap_periodicReal_eq_inclusion (P := P)
        (by norm_num : (1 : ℝ) / 2 < 4)
        (isRealValued_sub (isRealValued_trigPolyToSobolev 4 M (v M x).1)
          (isRealValued_trigPolyToSobolev 4 N (v N x).1))
        hsub1_c (hfM1_p.sub hfN1_p) (funext fun t ↦ realToContinuousMap_sub P _ _ _ t)
      rw [hm1]
      exact CircleSobolev.ext (funext fun n ↦ by simp [u₁])
    have hu2_eq : u₂ x = CircleSobolev.ofContinuousMap P
        (periodicRealToCircleC hsub2_c (hfM2_p.sub hfN2_p)) := by
      have hm2 := ofContinuousMap_periodicReal_eq_inclusion (P := P)
        (by norm_num : (1 : ℝ) / 2 < 4)
        (isRealValued_sub (isRealValued_trigPolyToSobolev 4 M (v M x).2)
          (isRealValued_trigPolyToSobolev 4 N (v N x).2))
        hsub2_c (hfM2_p.sub hfN2_p) (funext fun t ↦ realToContinuousMap_sub P _ _ _ t)
      rw [hm2]
      exact CircleSobolev.ext (funext fun n ↦ by simp [u₂])
    have hmain1_eq : main1 = projN 0 M (CircleSobolev.ofContinuousMap P
        (periodicRealToCircleC hR1d_c hR1d_p)) := by
      rw [ofContinuousMap_periodicReal_eq_inclusion (P := P) (by norm_num : (1 : ℝ) / 2 < 1)
        (isRealValued_sub hRM1_r hRN1_r) hR1d_c hR1d_p hR1d_eq.symm]
    have hmain2_eq : main2 = projN 0 M (CircleSobolev.ofContinuousMap P
        (periodicRealToCircleC hR2d_c hR2d_p)) := by
      rw [ofContinuousMap_periodicReal_eq_inclusion (P := P) (by norm_num : (1 : ℝ) / 2 < 1)
        (isRealValued_sub hRM2_r hRN2_r) hR2d_c hR2d_p hR2d_eq.symm]
    have hu1_coeff : ∀ n : ℤ, (M : ℤ) < |n| → (u₁ x).coeff n = 0 := fun n hn ↦ by
      have hnN : (N : ℤ) < |n| := lt_of_le_of_lt (by exact_mod_cast hNM) hn
      simp [u₁, (v M x).1.2.2 n hn, (v N x).1.2.2 n hnN]
    have hu2_coeff : ∀ n : ℤ, (M : ℤ) < |n| → (u₂ x).coeff n = 0 := fun n hn ↦ by
      have hnN : (N : ℤ) < |n| := lt_of_le_of_lt (by exact_mod_cast hNM) hn
      simp [u₂, ((v M x).2.2).2 n hn, ((v N x).2.2).2 n hnN]
    have hP_m1 := realInner_trigPoly_eq_integral_of_coeff M (u₁ x) hu1_coeff
      hsub1_c hR1d_c (hfM1_p.sub hfN1_p) hR1d_p main1 hu1_eq hmain1_eq
    have hP_m2 := realInner_trigPoly_eq_integral_of_coeff M (u₂ x) hu2_coeff
      hsub2_c hR2d_c (hfM2_p.sub hfN2_p) hR2d_p main2 hu2_eq hmain2_eq
    have hci1 : IntervalIntegrable
        (fun t ↦ (fM₁ t - fN₁ t) * (pertRhs1 a γ ρBar uBar α fM₁ fM₂ t -
          pertRhs1 a γ ρBar uBar α fN₁ fN₂ t)) volume 0 P :=
      (hsub1_c.mul hR1d_c).intervalIntegrable 0 P
    have hci2 : IntervalIntegrable
        (fun t ↦ (fM₂ t - fN₂ t) * (pertRhs2 a γ ρBar uBar α fM₁ fM₂ t -
          pertRhs2 a γ ρBar uBar α fN₁ fN₂ t)) volume 0 P :=
      (hsub2_c.mul hR2d_c).intervalIntegrable 0 P
    have hPm_eq : P * (realInner (u₁ x) main1 + realInner (u₂ x) main2) =
        ∫ t in (0 : ℝ)..P, ((fM₁ t - fN₁ t) * (pertRhs1 a γ ρBar uBar α fM₁ fM₂ t -
          pertRhs1 a γ ρBar uBar α fN₁ fN₂ t) +
          (fM₂ t - fN₂ t) * (pertRhs2 a γ ρBar uBar α fM₁ fM₂ t -
          pertRhs2 a γ ρBar uBar α fN₁ fN₂ t)) := by
      rw [mul_add, hP_m1, hP_m2, ← intervalIntegral.integral_add hci1 hci2]
    have hD_int : ∫ t in (0 : ℝ)..P, ((fM₁ t - fN₁ t) ^ 2 + (fM₂ t - fN₂ t) ^ 2) = D x := by
      have hd1_int : ∫ t in (0 : ℝ)..P, (fM₁ t - fN₁ t) ^ 2 = P * ‖u₁ x‖ ^ 2 := by
        have hc := circleIntegral_eq_mul_realInner P 0 hsub1_c hsub1_c
          (hfM1_p.sub hfN1_p) (hfM1_p.sub hfN1_p)
        rw [zero_add, ← hu1_eq, realInner_self] at hc
        rw [← hc]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      have hd2_int : ∫ t in (0 : ℝ)..P, (fM₂ t - fN₂ t) ^ 2 = P * ‖u₂ x‖ ^ 2 := by
        have hc := circleIntegral_eq_mul_realInner P 0 hsub2_c hsub2_c
          (hfM2_p.sub hfN2_p) (hfM2_p.sub hfN2_p)
        rw [zero_add, ← hu2_eq, realInner_self] at hc
        rw [← hc]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [intervalIntegral.integral_add
          ((by fun_prop : Continuous fun t ↦ (fM₁ t - fN₁ t) ^ 2).intervalIntegrable 0 P)
          ((by fun_prop : Continuous fun t ↦ (fM₂ t - fN₂ t) ^ 2).intervalIntegrable 0 P),
        hd1_int, hd2_int]
      dsimp only [D]; ring
    have hEM1 : periodicH2EnergySq P (trigPolyToSobolev 2 M (v M x).1) ≤ (δ / 2) ^ 2 :=
      (le_add_of_nonneg_right (periodicH2EnergySq_nonneg P _)).trans (hv_small M x hx)
    have hEM2 : periodicH2EnergySq P (trigPolyToSobolev 2 M (v M x).2) ≤ (δ / 2) ^ 2 :=
      (le_add_of_nonneg_left (periodicH2EnergySq_nonneg P _)).trans (hv_small M x hx)
    have hEN1 : periodicH2EnergySq P (trigPolyToSobolev 2 N (v N x).1) ≤ (δ / 2) ^ 2 :=
      (le_add_of_nonneg_right (periodicH2EnergySq_nonneg P _)).trans (hv_small N x hx)
    have hEN2 : periodicH2EnergySq P (trigPolyToSobolev 2 N (v N x).2) ≤ (δ / 2) ^ 2 :=
      (le_add_of_nonneg_left (periodicH2EnergySq_nonneg P _)).trans (hv_small N x hx)
    have hc_nn : 0 ≤ isenSoundSpeed a γ ρBar :=
      (isenSoundSpeed_pos ha (by linarith) hρBar).le
    have hpairL2 := hL2pair 0 fM₁ fM₂ fN₁ fN₂ hfM1_cd hfM2_cd hfN1_cd hfN2_cd
      hfM1_p hfM2_p hfN1_p hfN2_p
      (fun t ↦ ⟨(hlamM t).1, le_trans (by linarith) (hlamM t).2,
        (hlamN t).1, le_trans (by linarith) (hlamN t).2⟩)
      (fun t ↦ ⟨(hslice_bd (v M x).1 hEM1 t).1, (hslice_bd (v M x).2 hEM2 t).1,
        (hslice_bd (v N x).1 hEN1 t).1, (hslice_bd (v N x).2 hEN2 t).1⟩)
      (fun t ↦ ⟨(hslice_bd (v M x).1 hEM1 t).2, (hslice_bd (v M x).2 hEM2 t).2,
        (hslice_bd (v N x).1 hEN1 t).2, (hslice_bd (v N x).2 hEN2 t).2⟩)
    rw [zero_add, ← hPm_eq, hD_int] at hpairL2
    have hmain_bd : |2 * (P * (realInner (u₁ x) main1 + realInner (u₂ x) main2))| ≤
        2 * C_diff * D x := by
      rw [abs_mul, abs_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left hpairL2 zero_le_two
    have ht1_n : ‖tail1‖ ≤ (1 + (N : ℝ)) ^ (-1 : ℝ) * ‖RN1‖ := by
      simpa only [zero_sub] using norm_projN_sub_projN_le (by norm_num : (0 : ℝ) ≤ 1) hNM RN1
    have ht2_n : ‖tail2‖ ≤ (1 + (N : ℝ)) ^ (-1 : ℝ) * ‖RN2‖ := by
      simpa only [zero_sub] using norm_projN_sub_projN_le (by norm_num : (0 : ℝ) ≤ 1) hNM RN2
    have hrpow_sq : ((1 + (N : ℝ)) ^ (-1 : ℝ)) ^ 2 = rN := by
      dsimp only [rN]
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity),
        show (-1 : ℝ) * (2 : ℝ) = -2 by norm_num]
    have ht1_sq : ‖tail1‖ ^ 2 ≤ rN * ‖RN1‖ ^ 2 := by
      calc ‖tail1‖ ^ 2 ≤ ((1 + (N : ℝ)) ^ (-1 : ℝ) * ‖RN1‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ht1_n 2
        _ = rN * ‖RN1‖ ^ 2 := by rw [mul_pow, hrpow_sq]
    have ht2_sq : ‖tail2‖ ^ 2 ≤ rN * ‖RN2‖ ^ 2 := by
      calc ‖tail2‖ ^ 2 ≤ ((1 + (N : ℝ)) ^ (-1 : ℝ) * ‖RN2‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ht2_n 2
        _ = rN * ‖RN2‖ ^ 2 := by rw [mul_pow, hrpow_sq]
    have hRN_n : ‖RN1‖ ^ 2 + ‖RN2‖ ^ 2 ≤ C_rhs * (δ / 2) ^ 2 / c₁ := by
      rw [le_div_iff₀ hc₁, mul_comm]
      have h1 := add_le_add (hequiv₁ RN1) (hequiv₁ RN2)
      rw [← mul_add] at h1
      exact h1.trans (hRN_en.trans (mul_le_mul_of_nonneg_left (hv_small N x hx) hCrhs.le))
    have htail_sq : P * (‖tail1‖ ^ 2 + ‖tail2‖ ^ 2) ≤ C_tail * rN := by
      have hsum := add_le_add ht1_sq ht2_sq
      rw [← mul_add] at hsum
      have hmul : P * (‖tail1‖ ^ 2 + ‖tail2‖ ^ 2) ≤ P * (rN * (C_rhs * (δ / 2) ^ 2 / c₁)) :=
        mul_le_mul_of_nonneg_left
          (hsum.trans (mul_le_mul_of_nonneg_left hRN_n hrN_nn)) hP0.le
      exact hmul.trans_eq (by dsimp only [C_tail]; ring)
    have htail_bd : |2 * (P * (realInner (u₁ x) tail1 + realInner (u₂ x) tail2))| ≤
        D x + C_tail * rN := by
      have hcs : |realInner (u₁ x) tail1 + realInner (u₂ x) tail2| ≤
          ‖u₁ x‖ * ‖tail1‖ + ‖u₂ x‖ * ‖tail2‖ :=
        (abs_add_le _ _).trans (add_le_add (abs_realInner_le _ _) (abs_realInner_le _ _))
      have h2ab : 2 * (‖u₁ x‖ * ‖tail1‖ + ‖u₂ x‖ * ‖tail2‖) ≤
          (‖u₁ x‖ ^ 2 + ‖u₂ x‖ ^ 2) + (‖tail1‖ ^ 2 + ‖tail2‖ ^ 2) := by
        have h1 := two_mul_le_add_sq ‖u₁ x‖ ‖tail1‖
        have h2 := two_mul_le_add_sq ‖u₂ x‖ ‖tail2‖
        linarith
      calc |2 * (P * (realInner (u₁ x) tail1 + realInner (u₂ x) tail2))|
          = P * (2 * |realInner (u₁ x) tail1 + realInner (u₂ x) tail2|) := by
            rw [abs_mul, abs_mul, abs_two, abs_of_pos hP0]; ring
        _ ≤ P * (2 * (‖u₁ x‖ * ‖tail1‖ + ‖u₂ x‖ * ‖tail2‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs zero_le_two) hP0.le
        _ ≤ P * ((‖u₁ x‖ ^ 2 + ‖u₂ x‖ ^ 2) + (‖tail1‖ ^ 2 + ‖tail2‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h2ab hP0.le
        _ = D x + P * (‖tail1‖ ^ 2 + ‖tail2‖ ^ 2) := by dsimp only [D]; ring
        _ ≤ D x + C_tail * rN := add_le_add (le_refl (D x)) htail_sq
    rw [hsplit]
    exact (abs_add_le _ _).trans
      ((add_le_add hmain_bd htail_bd).trans_eq (by dsimp only [K_diff]; ring))
  have hD_x0 : D x₀ ≤ C_init * rN := by
    have hu1_0 : u₁ x₀ = projN 0 M (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a₀₁) -
        projN 0 N (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a₀₁) := by
      dsimp only [u₁]
      rw [(hv_init M).1, (hv_init N).1, coe_projToTrigPoly, coe_projToTrigPoly]
    have hu2_0 : u₂ x₀ = projN 0 M (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a₀₂) -
        projN 0 N (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a₀₂) := by
      dsimp only [u₂]
      rw [(hv_init M).2, (hv_init N).2, coe_projToTrigPoly, coe_projToTrigPoly]
    have hn1 : ‖u₁ x₀‖ ≤ rN * ‖a₀₁‖ := by
      rw [hu1_0]
      simpa only [rN, zero_sub] using norm_projN_sub_projN_le (by norm_num : (0 : ℝ) ≤ 2) hNM a₀₁
    have hn2 : ‖u₂ x₀‖ ≤ rN * ‖a₀₂‖ := by
      rw [hu2_0]
      simpa only [rN, zero_sub] using norm_projN_sub_projN_le (by norm_num : (0 : ℝ) ≤ 2) hNM a₀₂
    have hrN_sq : rN ^ 2 ≤ rN := by rw [sq]; exact mul_le_of_le_one_left hrN_nn hrN_le1
    have hE₀_le : periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂ ≤ (δ / 2) ^ 2 := by
      have hexp1 : 1 ≤ Real.exp (C * L) := Real.one_le_exp (mul_nonneg hC.le hL.le)
      exact (le_mul_of_one_le_right (add_nonneg (periodicH2EnergySq_nonneg P _)
        (periodicH2EnergySq_nonneg P _)) hexp1).trans hE₀_exp
    have ha_n : ‖a₀₁‖ ^ 2 + ‖a₀₂‖ ^ 2 ≤ (δ / 2) ^ 2 / c₂ := by
      rw [le_div_iff₀ hc₂, mul_comm]
      have h1 := add_le_add (hequiv₂ a₀₁) (hequiv₂ a₀₂)
      rw [← mul_add] at h1
      exact h1.trans hE₀_le
    have hu1_sq : ‖u₁ x₀‖ ^ 2 ≤ rN * ‖a₀₁‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hn1 2).trans
        (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hrN_sq (sq_nonneg _))
    have hu2_sq : ‖u₂ x₀‖ ^ 2 ≤ rN * ‖a₀₂‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hn2 2).trans
        (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hrN_sq (sq_nonneg _))
    have hsum_0 : ‖u₁ x₀‖ ^ 2 + ‖u₂ x₀‖ ^ 2 ≤ rN * ((δ / 2) ^ 2 / c₂) :=
      (add_le_add hu1_sq hu2_sq).trans
        (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left ha_n hrN_nn)
    have hD_le1 : D x₀ ≤ (P * ((δ / 2) ^ 2 / c₂)) * rN :=
      (mul_le_mul_of_nonneg_left hsum_0 hP0.le).trans_eq (by ring)
    have hD_le2 : P * ((δ / 2) ^ 2 / c₂) ≤ C_init := by
      dsimp only [C_init]; linarith [show 0 ≤ P * ((δ / 2) ^ 2 / c₂) by positivity]
    exact hD_le1.trans (mul_le_mul_of_nonneg_right hD_le2 hrN_nn)
  let D' : ℝ → ℝ := fun x ↦ if hx : x ∈ Icc 0 L then (hD_step x hx).choose else 0
  have hgr := two_sided_affine_gronwall (E := D) (E' := D') hx₀ hKdiff (mul_nonneg hCtail_nn hrN_nn)
    (fun x hx ↦ by
      have h1 := (hD_step x hx).choose_spec.1
      have hD'x : D' x = (hD_step x hx).choose := by dsimp only [D']; split_ifs; rfl
      rwa [hD'x])
    (fun x hx ↦ by
      have h2 := (hD_step x hx).choose_spec.2
      have hD'x : D' x = (hD_step x hx).choose := by dsimp only [D']; split_ifs; rfl
      rwa [hD'x])
  intro x hx
  have habs : |x - x₀| ≤ L :=
    abs_sub_le_iff.mpr ⟨by linarith [hx.2, hx₀.1], by linarith [hx.1, hx₀.2]⟩
  have hexp_le : Real.exp (K_diff * |x - x₀|) ≤ Real.exp (K_diff * L) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hKdiff.le)
  have hD_x : D x ≤ ((C_init + C_tail / K_diff) * Real.exp (K_diff * L)) * rN := by
    calc D x ≤ (D x₀ + C_tail * rN / K_diff) * Real.exp (K_diff * |x - x₀|) := hgr x hx
      _ ≤ (C_init * rN + (C_tail / K_diff) * rN) * Real.exp (K_diff * L) :=
          mul_le_mul (by rw [mul_div_right_comm]; linarith [hD_x0])
            hexp_le (Real.exp_pos _).le (by dsimp only [C_init]; positivity)
      _ = ((C_init + C_tail / K_diff) * Real.exp (K_diff * L)) * rN := by ring
  have hnorm_le : ‖u₁ x‖ ^ 2 + ‖u₂ x‖ ^ 2 = D x / P := by
    dsimp only [D]; field_simp [hP0.ne']
  rw [show ‖((v M x).1 : CircleSobolev 0 ℂ) - ((v N x).1 : CircleSobolev 0 ℂ)‖ ^ 2 +
      ‖((v M x).2 : CircleSobolev 0 ℂ) - ((v N x).2 : CircleSobolev 0 ℂ)‖ ^ 2 = D x / P from
    hnorm_le]
  calc D x / P ≤ (((C_init + C_tail / K_diff) * Real.exp (K_diff * L)) * rN) / P :=
        div_le_div_of_nonneg_right hD_x hP0.le
    _ = (((C_init + C_tail / K_diff) * Real.exp (K_diff * L)) / P) * rN := by ring
    _ ≤ C_L2 * rN :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_L2]; linarith) hrN_nn

/-- Global Spectral Galerkin ODE approximation on `GalerkinState N` anchored at an arbitrary
`x₀ ∈ [0, L]`: existence on `[0, L]`, two-sided $H^2$ exponential bound, exact ODE derivative
identity, uniform $H^1$ RHS bound, and uniform $L^2$ Cauchy decay as `N → ∞`. -/
theorem exists_galerkin_ode_family {a γ L P ρBar uBar : ℝ} [hP : Fact (0 < P)]
    (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) (hρBar : 0 < ρBar) (huBar : 0 < uBar)
    (hsnc : isenSoundSpeed a γ ρBar < uBar) {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α) :
    ∃ δ > 0, ∃ C > 0, ∃ C_rhs > 0, ∃ C_L2 > 0,
      ∀ {x₀ : ℝ}, x₀ ∈ Icc 0 L → ∀ {a₀₁ a₀₂ : CircleSobolev 2 ℂ},
        (ha₀₁ : IsRealValued a₀₁) → (ha₀₂ : IsRealValued a₀₂) →
        (periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂) * Real.exp (C * L) ≤
          (δ / 2) ^ 2 →
        ∃ v : (N : ℕ) → ℝ → GalerkinState N,
          (∀ N, (v N x₀).1 = projToTrigPoly N (CircleSobolev.inclusion (by norm_num) a₀₁)
              (isRealValued_inclusion (by norm_num) ha₀₁) ∧
            (v N x₀).2 = projToTrigPoly N (CircleSobolev.inclusion (by norm_num) a₀₂)
              (isRealValued_inclusion (by norm_num) ha₀₂)) ∧
          (∀ N, ContinuousOn (v N) (Icc 0 L)) ∧
          (∀ N, ∀ x ∈ Icc 0 L, galerkinH2EnergySq P (v N x) ≤
            (periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂) * Real.exp (C * |x - x₀|)) ∧
          (∀ N, ∀ x ∈ Icc 0 L,
            let f₁ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
              (trigPolyToSobolev 4 N (v N x).1)
            let f₂ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
              (trigPolyToSobolev 4 N (v N x).2)
            ∃ (v' : GalerkinState N) (R₁_s R₂_s : CircleSobolev 1 ℂ),
              HasDerivWithinAt (v N) v' (Icc 0 L) x ∧
              (v'.1 : CircleSobolev 0 ℂ) =
                projN 0 N (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) R₁_s) ∧
              (v'.2 : CircleSobolev 0 ℂ) =
                projN 0 N (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) R₂_s) ∧
              IsRealValued R₁_s ∧ IsRealValued R₂_s ∧
              (∀ t : ℝ, realToContinuousMap P (by norm_num) R₁_s t =
                pertRhs1 a γ ρBar uBar α f₁ f₂ t) ∧
              (∀ t : ℝ, realToContinuousMap P (by norm_num) R₂_s t =
                pertRhs2 a γ ρBar uBar α f₁ f₂ t) ∧
              periodicH1EnergySq P R₁_s + periodicH1EnergySq P R₂_s ≤
                C_rhs * galerkinH2EnergySq P (v N x) ∧
              ∀ t : ℝ,
                (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda1 a γ ρBar uBar α f₁ f₂ t ∧
                (uBar + isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda2 a γ ρBar uBar α f₁ f₂ t) ∧
          (∀ N M, N ≤ M → ∀ x ∈ Icc 0 L,
            ‖((v M x).1 : CircleSobolev 0 ℂ) - ((v N x).1 : CircleSobolev 0 ℂ)‖ ^ 2 +
              ‖((v M x).2 : CircleSobolev 0 ℂ) - ((v N x).2 : CircleSobolev 0 ℂ)‖ ^ 2 ≤
              C_L2 * (1 + (N : ℝ)) ^ (-2 : ℝ)) := by
  have hP0 := hP.out
  obtain ⟨δ, hδ, C, hC, C_rhs, hCrhs, hpair⟩ :=
    exists_periodicH2_rhs_pairing_le ha hγ hP0 hρBar huBar hsnc hα
  obtain ⟨c₁, _, hc₁, _, hequiv₁⟩ := exists_periodicH1EnergySq_equiv P
  obtain ⟨c₂, _, hc₂, _, hequiv₂⟩ := exists_periodicH2EnergySq_equiv P
  let lamMin : ℝ := (uBar - isenSoundSpeed a γ ρBar) / 2
  have hlamMin : 0 < lamMin := half_pos (sub_pos.mpr hsnc)
  let M₀ : ℝ := circleEmbedConst 2 * Real.sqrt ((δ / 2) ^ 2 / c₂)
  let M₁ : ℝ := circleEmbedConst 1 * (2 * π / P) * Real.sqrt ((δ / 2) ^ 2 / c₂)
  have hM₀ : 0 ≤ M₀ := mul_nonneg (circleEmbedConst_nonneg 2) (Real.sqrt_nonneg _)
  have hM₁ : 0 ≤ M₁ := mul_nonneg (mul_nonneg (circleEmbedConst_nonneg 1) (by positivity))
    (Real.sqrt_nonneg _)
  obtain ⟨C_diff, hCdiff, hL2pair⟩ :=
    exists_periodicL2_diff_pairing_le (a := a) (ρBar := ρBar) hγ hP0 hlamMin hM₀ hM₁ huBar hα
  let K_diff : ℝ := 2 * C_diff + 1
  let C_init : ℝ := 2 * P * ((δ / 2) ^ 2 / c₂)
  let C_tail : ℝ := P * (C_rhs * (δ / 2) ^ 2 / c₁)
  let C_L2 : ℝ := ((C_init + C_tail / K_diff) * Real.exp (K_diff * L)) / P + 1
  have hCL2 : 0 < C_L2 := by dsimp only [C_L2, K_diff, C_init, C_tail]; positivity
  refine ⟨δ, hδ, C, hC, C_rhs, hCrhs, C_L2, hCL2,
    fun {x₀} hx₀ {a₀₁ a₀₂} ha₀₁ ha₀₂ hE₀_exp ↦ ?_⟩
  have hF_p := forcingIntegral_periodic hα
  let F_vec := fun N ↦ galerkinVecField a γ P ρBar uBar hγ hsnc hα.continuous hα.periodic hF_p δ N
  let v₀ : (N : ℕ) → GalerkinState N := fun N ↦
    (projToTrigPoly N (CircleSobolev.inclusion (by norm_num) a₀₁)
        (isRealValued_inclusion (by norm_num) ha₀₁),
      projToTrigPoly N (CircleSobolev.inclusion (by norm_num) a₀₂)
        (isRealValued_inclusion (by norm_num) ha₀₂))
  let v : (N : ℕ) → ℝ → GalerkinState N := fun N ↦ ODE.nonautFlow (fun _ ↦ F_vec N) 0 L x₀ (v₀ N)
  have hcore := galerkin_ode_h2_and_ode ha hγ hρBar hsnc hα hδ hC hpair hx₀
    ha₀₁ ha₀₂ hE₀_exp
  have hv_init_pair : ∀ N, (v N x₀).1 = (v₀ N).1 ∧ (v N x₀).2 = (v₀ N).2 := fun N ↦
    ⟨congrArg Prod.fst (hcore.1 N), congrArg Prod.snd (hcore.1 N)⟩
  refine ⟨v, hv_init_pair, hcore.2.1, hcore.2.2.1, hcore.2.2.2, ?_⟩
  exact galerkin_ode_l2_cauchy ha hγ hL hρBar hδ hC hCrhs hx₀ ha₀₁ ha₀₂ hE₀_exp
    hv_init_pair hcore.2.2.1 hcore.2.2.2 hc₁ hc₂ hCdiff (fun u ↦ (hequiv₁ u).1)
    (fun u ↦ (hequiv₂ u).1) hL2pair

end GalerkinODEEstimate

end Papers.arxiv_2207_09116

end
