module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Pratik Rai, Florent Renac, "A
   discontinuous Galerkin spectral element method for a nonconservative compressible
   multicomponent flow model", arXiv:2203.11184, https://arxiv.org/abs/2203.11184, DOI:
   https://doi.org/10.1016/j.jcp.2022.111693. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11184.FullyDiscreteDGSEM

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2: Fully Discrete DGSEM Properties, SSP-RK3, and Joint Non-Vacuity Witness

Formalization of the main fully discrete DGSEM properties from Section 6.2 of Abgrall, Rai, Renac
(`arXiv:2203.11184`, Theorem 3 / `th:properties_discr_DGSEM`, `main.tex:1533–1635`) under standard
Lean axioms:
- `exists_pseudoEquilibrium_purePhase_entropy`: strengthened Carlier–Renac pseudo-equilibrium
  existence on pure phases guaranteeing `s₀ ≤ s(u^*_κ)` and `s₀ ≤ s(u^{mid}_{e,k})` on all Rusanov
  intermediate states via strict concavity of specific entropy superlevel sets.
- `thm_dgsem_fullyDiscrete_purePhase` and `thm_dgsem_fullyDiscrete_purePhase_exists_params`:
  pure-phase Theorem 3 establishing cell-average admissibility, the discrete specific entropy
  minimum principle (`main.tex:1570`), and EOS parameter preservation (`main.tex:1575`).
- `thm_dgsem_fullyDiscrete_of_upper_pInf`: repaired multicomponent Theorem 3 under the sharp
  uniform internal-energy margin `MPi / (mΓ + 1) < ρe`, establishing `⟨U^{n+1}⟩_κ ∈ Ω_GM` and
  full discrete maximum principles on `Γ` and `Π`.
- `sspRK3Step`, `sspRK3_preserves_convex`, and `sspRK3_preserves_purePhase_entropy`: Shu–Osher
  3-stage SSP-RK3 time integration (`main.tex:1535`) preserving convex invariant sets and
  pure-phase specific entropy lower bounds.
- `thm_dgsem_fullyDiscrete_purePhase_witness`: unconditional non-degenerate `P = 2`, `d = 2`
  joint-hypothesis witness on `[0, 1]^2` with GLL weights/differentiation matrix, nonzero velocity,
  `Π₀ = 1 > 0`, and non-constant pure-phase states.
-/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

open Filter Topology NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### 1. Strengthened Pure-Phase Carlier–Renac Pseudo-Equilibrium with Entropy Bound -/

private lemma specificEntropyState_purePhase_eq {d : ℕ} {Cv Γ₀ pi₀ : ℝ} (hΓ : 0 < Γ₀)
    {u : Fin (d + 4) → ℝ} (hu : u ∈ purePhaseSet d Γ₀ pi₀) :
    specificEntropyState Cv u =
      Cv * Real.log ((internalEnergyDensity u - pi₀ / (Γ₀ + 1)) /
        (Γ₀ * (density u) ^ (1 + Γ₀⁻¹))) := by
  obtain ⟨ha, hΓu, hPiu⟩ := (mem_purePhaseSet_iff).mp hu
  have hρ := ha.density_pos
  have hΓ1 : Γ₀ + 1 ≠ 0 := by linarith
  have hy : 0 < internalEnergyDensity u - pi₀ / (Γ₀ + 1) := by
    have hlt := ha.pInf_lt_internalEnergyDensity
    rw [pInf_def, pInfOfParams_def, hΓu, hPiu] at hlt; linarith
  have hpp : pressure u + pInf u = (internalEnergyDensity u - pi₀ / (Γ₀ + 1)) / Γ₀ := by
    rw [pressure_add_pInf_eq (hΓu ▸ hΓ.ne') (hΓu ▸ hΓ1), pInf_def, pInfOfParams_def, hΓu, hPiu]
  have hγ : gamma u = 1 + Γ₀⁻¹ := by rw [gamma_def, gammaOfGamma_def, hΓu]
  have hrpow : 0 < (density u) ^ (1 + Γ₀⁻¹) := Real.rpow_pos_of_pos hρ _
  rw [specificEntropyState_eq_log_pressure ha, hpp, hγ, Real.log_div hy.ne' hΓ.ne',
    Real.log_div hy.ne' (mul_pos hΓ hrpow).ne', Real.log_mul hΓ.ne' hrpow.ne', Real.log_rpow hρ]
  congr 1; ring

private lemma le_specificEntropyState_pure_iff {d : ℕ} {Cv Γ₀ pi₀ s₀ : ℝ}
    (hCv : 0 < Cv) (hΓ : 0 < Γ₀) {u : Fin (d + 4) → ℝ} (hu : u ∈ purePhaseSet d Γ₀ pi₀) :
    s₀ ≤ specificEntropyState Cv u ↔
      Γ₀ * Real.exp (s₀ / Cv) * (density u) ^ (1 + Γ₀⁻¹) ≤
        internalEnergyDensity u - pi₀ / (Γ₀ + 1) := by
  obtain ⟨ha, hΓu, hPiu⟩ := (mem_purePhaseSet_iff).mp hu
  have hy : 0 < internalEnergyDensity u - pi₀ / (Γ₀ + 1) := by
    have hlt := ha.pInf_lt_internalEnergyDensity
    rw [pInf_def, pInfOfParams_def, hΓu, hPiu] at hlt; linarith
  have hden : 0 < Γ₀ * (density u) ^ (1 + Γ₀⁻¹) :=
    mul_pos hΓ (Real.rpow_pos_of_pos ha.density_pos _)
  rw [specificEntropyState_purePhase_eq hΓ hu, ← div_le_iff₀' hCv,
    Real.le_log_iff_exp_le (div_pos hy hden),
      le_div_iff₀ hden]; constructor <;> intro h <;> linarith

private lemma lt_specificEntropyState_pure_iff {d : ℕ} {Cv Γ₀ pi₀ s₀ : ℝ}
    (hCv : 0 < Cv) (hΓ : 0 < Γ₀) {u : Fin (d + 4) → ℝ} (hu : u ∈ purePhaseSet d Γ₀ pi₀) :
    s₀ < specificEntropyState Cv u ↔
      Γ₀ * Real.exp (s₀ / Cv) * (density u) ^ (1 + Γ₀⁻¹) <
        internalEnergyDensity u - pi₀ / (Γ₀ + 1) := by
  obtain ⟨ha, hΓu, hPiu⟩ := (mem_purePhaseSet_iff).mp hu
  have hy : 0 < internalEnergyDensity u - pi₀ / (Γ₀ + 1) := by
    have hlt := ha.pInf_lt_internalEnergyDensity
    rw [pInf_def, pInfOfParams_def, hΓu, hPiu] at hlt; linarith
  have hden : 0 < Γ₀ * (density u) ^ (1 + Γ₀⁻¹) :=
    mul_pos hΓ (Real.rpow_pos_of_pos ha.density_pos _)
  rw [specificEntropyState_purePhase_eq hΓ hu, ← div_lt_iff₀' hCv,
    Real.lt_log_iff_exp_lt (div_pos hy hden),
      lt_div_iff₀ hden]; constructor <;> intro h <;> linarith

private lemma internalEnergyDensity_comb_sub {d : ℕ} {u₁ u₂ : Fin (d + 4) → ℝ} {a b : ℝ}
    (hρ₁ : 0 < density u₁) (hρ₂ : 0 < density u₂) (hρab : 0 < a * density u₁ + b * density u₂) :
    internalEnergyDensity (a • u₁ + b • u₂) -
        (a * internalEnergyDensity u₁ + b * internalEnergyDensity u₂) =
      (a * density u₁ * (b * density u₂) / (2 * (a * density u₁ + b * density u₂))) *
        ∑ i : Fin d, (velocity u₁ i - velocity u₂ i) ^ 2 := by
  have hρ_eq : density (a • u₁ + b • u₂) = a * density u₁ + b * density u₂ := by
    rw [density_add, density_smul, density_smul]
  rw [internalEnergyDensity_def, internalEnergyDensity_def, internalEnergyDensity_def,
    totalEnergy_add, totalEnergy_smul, totalEnergy_smul, hρ_eq]
  have hMom : ∀ i : Fin d, momentum (a • u₁ + b • u₂) i =
      a * density u₁ * velocity u₁ i + b * density u₂ * velocity u₂ i := fun i => by
    rw [momentum_add, momentum_smul, momentum_smul,
      momentum_eq_density_mul_velocity hρ₁.ne' i, momentum_eq_density_mul_velocity hρ₂.ne' i]; ring
  simp_rw [hMom, momentum_eq_density_mul_velocity hρ₁.ne',
    momentum_eq_density_mul_velocity hρ₂.ne', Finset.mul_sum]
  have hSub : a * totalEnergy u₁ + b * totalEnergy u₂ -
        (∑ i : Fin d, (a * density u₁ * velocity u₁ i + b * density u₂ * velocity u₂ i) ^ 2) /
          (2 * (a * density u₁ + b * density u₂)) -
      (a * (totalEnergy u₁ - (∑ i : Fin d, (density u₁ * velocity u₁ i) ^ 2) / (2 * density u₁)) +
       b * (totalEnergy u₂ - (∑ i : Fin d, (density u₂ * velocity u₂ i) ^ 2) / (2 * density u₂))) =
      ∑ i : Fin d, (a * (density u₁ * velocity u₁ i) ^ 2 / (2 * density u₁) +
         b * (density u₂ * velocity u₂ i) ^ 2 / (2 * density u₂) -
         (a * density u₁ * velocity u₁ i + b * density u₂ * velocity u₂ i) ^ 2 /
           (2 * (a * density u₁ + b * density u₂))) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  rw [hSub]; refine Finset.sum_congr rfl fun i _ => ?_
  field_simp [hρ₁.ne', hρ₂.ne', hρab.ne']; ring

private lemma lt_specificEntropyState_comb_left {d : ℕ} {Cv Γ₀ pi₀ s₀ a b : ℝ}
    (hCv : 0 < Cv) (hΓ : 0 < Γ₀) (hPi : 0 ≤ pi₀)
    {u₁ u₂ : Fin (d + 4) → ℝ} (hu₁ : u₁ ∈ purePhaseSet d Γ₀ pi₀)
    (hu₂ : u₂ ∈ purePhaseSet d Γ₀ pi₀) (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hs₁ : s₀ < specificEntropyState Cv u₁) (hs₂ : s₀ ≤ specificEntropyState Cv u₂) :
    s₀ < specificEntropyState Cv (a • u₁ + b • u₂) := by
  have hpab := convex_purePhaseSet hΓ hPi hu₁ hu₂ ha.le hb hab
  rw [lt_specificEntropyState_pure_iff hCv hΓ hu₁] at hs₁
  rw [le_specificEntropyState_pure_iff hCv hΓ hu₂] at hs₂
  rw [lt_specificEntropyState_pure_iff hCv hΓ hpab]
  have hρ₁ := (mem_purePhaseSet_iff.mp hu₁).1.density_pos
  have hρ₂ := (mem_purePhaseSet_iff.mp hu₂).1.density_pos
  have hrpow := (convexOn_rpow (by linarith [inv_pos.mpr hΓ] : 1 ≤ 1 + Γ₀⁻¹)).2
    hρ₁.le hρ₂.le ha.le hb hab
  have hconc := (concaveOn_internalEnergyDensity d).2 hρ₁ hρ₂ ha.le hb hab
  simp only [smul_eq_mul, ← density_smul, ← density_add] at hrpow hconc
  have hc_pos : 0 < Γ₀ * Real.exp (s₀ / Cv) := mul_pos hΓ (Real.exp_pos _)
  linarith [mul_le_mul_of_nonneg_left hrpow hc_pos.le, mul_lt_mul_of_pos_left hs₁ ha,
    mul_le_mul_of_nonneg_left hs₂ hb,
    show a * (pi₀ / (Γ₀ + 1)) + b * (pi₀ / (Γ₀ + 1)) = pi₀ / (Γ₀ + 1) by
      linear_combination (pi₀ / (Γ₀ + 1)) * hab]

private lemma strict_specificEntropyState_comb {d : ℕ} {Cv Γ₀ pi₀ s₀ a b : ℝ}
    (hCv : 0 < Cv) (hΓ : 0 < Γ₀) (hPi : 0 ≤ pi₀)
    {u₁ u₂ : Fin (d + 4) → ℝ} (hu₁ : u₁ ∈ purePhaseSet d Γ₀ pi₀)
    (hu₂ : u₂ ∈ purePhaseSet d Γ₀ pi₀) (hne : u₁ ≠ u₂)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hs₁ : s₀ ≤ specificEntropyState Cv u₁) (hs₂ : s₀ ≤ specificEntropyState Cv u₂) :
    s₀ < specificEntropyState Cv (a • u₁ + b • u₂) := by
  have hpab := convex_purePhaseSet hΓ hPi hu₁ hu₂ ha.le hb.le hab
  rw [le_specificEntropyState_pure_iff hCv hΓ hu₁] at hs₁
  rw [le_specificEntropyState_pure_iff hCv hΓ hu₂] at hs₂
  rw [lt_specificEntropyState_pure_iff hCv hΓ hpab]
  obtain ⟨ha₁, hΓ₁, hPi₁⟩ := (mem_purePhaseSet_iff).mp hu₁
  obtain ⟨ha₂, hΓ₂, hPi₂⟩ := (mem_purePhaseSet_iff).mp hu₂
  have hρ₁ := ha₁.density_pos; have hρ₂ := ha₂.density_pos
  have hρab : 0 < a * density u₁ + b * density u₂ := by positivity
  have hc_pos : 0 < Γ₀ * Real.exp (s₀ / Cv) := mul_pos hΓ (Real.exp_pos _)
  have hpiComb : a * (pi₀ / (Γ₀ + 1)) + b * (pi₀ / (Γ₀ + 1)) = pi₀ / (Γ₀ + 1) := by
    linear_combination (pi₀ / (Γ₀ + 1)) * hab
  have hrpow := (convexOn_rpow (by linarith [inv_pos.mpr hΓ] : 1 ≤ 1 + Γ₀⁻¹)).2
    hρ₁.le hρ₂.le ha.le hb.le hab
  have hconc := (concaveOn_internalEnergyDensity d).2 hρ₁ hρ₂ ha.le hb.le hab
  simp only [smul_eq_mul, ← density_smul, ← density_add] at hrpow hconc
  by_cases hρeq : density u₁ = density u₂
  · by_cases hveq : velocity u₁ = velocity u₂
    · have hmomeq : momentum u₁ = momentum u₂ := by
        ext i; rw [momentum_eq_density_mul_velocity hρ₁.ne' i,
          momentum_eq_density_mul_velocity hρ₂.ne' i, hρeq, hveq]
      have hEne : totalEnergy u₁ ≠ totalEnergy u₂ := fun hE => hne <|
        state_ext hρeq hmomeq hE (hΓ₁.trans hΓ₂.symm) (hPi₁.trans hPi₂.symm)
      have hene : internalEnergyDensity u₁ ≠ internalEnergyDensity u₂ := fun he => hEne <| by
        rw [internalEnergyDensity_def, internalEnergyDensity_def, hρeq, hmomeq] at he; linarith
      rcases hs₁.eq_or_lt with h1 | h1
      · have h2 : Γ₀ * Real.exp (s₀ / Cv) * (density u₂) ^ (1 + Γ₀⁻¹) <
            internalEnergyDensity u₂ - pi₀ / (Γ₀ + 1) :=
          lt_of_le_of_ne hs₂ fun h2 => hene (by rw [hρeq] at h1; linarith)
        linarith [mul_le_mul_of_nonneg_left hrpow hc_pos.le,
          mul_le_mul_of_nonneg_left hs₁ ha.le, mul_lt_mul_of_pos_left h2 hb]
      · linarith [mul_le_mul_of_nonneg_left hrpow hc_pos.le,
          mul_lt_mul_of_pos_left h1 ha, mul_le_mul_of_nonneg_left hs₂ hb.le]
    · have hDiff := internalEnergyDensity_comb_sub hρ₁ hρ₂ hρab
      have ⟨i₀, hi₀⟩ : ∃ i : Fin d, velocity u₁ i ≠ velocity u₂ i := by
        by_contra hall; push Not at hall; exact hveq (funext hall)
      have hSumPos : 0 < ∑ i : Fin d, (velocity u₁ i - velocity u₂ i) ^ 2 :=
        Finset.sum_pos' (fun i _ => sq_nonneg _)
          ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)⟩
      have hpos : 0 < (a * density u₁ * (b * density u₂) /
          (2 * (a * density u₁ + b * density u₂))) *
          ∑ i : Fin d, (velocity u₁ i - velocity u₂ i) ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left hrpow hc_pos.le,
        mul_le_mul_of_nonneg_left hs₁ ha.le, mul_le_mul_of_nonneg_left hs₂ hb.le]
  · have hrpowStrict := (strictConvexOn_rpow (by linarith [inv_pos.mpr hΓ] : 1 < 1 + Γ₀⁻¹)).2
      hρ₁.le hρ₂.le hρeq ha hb hab
    simp only [smul_eq_mul, ← density_smul, ← density_add] at hrpowStrict
    linarith [mul_lt_mul_of_pos_left hrpowStrict hc_pos,
      mul_le_mul_of_nonneg_left hs₁ ha.le, mul_le_mul_of_nonneg_left hs₂ hb.le]

private lemma continuousAt_finset_sum_r {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (f : ι → X → ℝ) (x : X) (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  induction s using Finset.cons_induction with
  | empty => simp [continuousAt_const]
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private lemma continuousAt_internalEnergyDensity_local {d : ℕ} {u : Fin (d + 4) → ℝ}
    (hρ : density u ≠ 0) : ContinuousAt (internalEnergyDensity (d := d)) u := by
  have hEq : internalEnergyDensity (d := d) = fun x => x ⟨d + 1, by omega⟩ -
      (∑ i : Fin d, (x ⟨i.1 + 1, by omega⟩) ^ 2) / (2 * x ⟨0, Nat.zero_lt_succ (d + 3)⟩) := by
    ext x; rw [internalEnergyDensity_def, totalEnergy_def, density_def]; simp only [momentum_def]
  rw [hEq, density_def] at *
  exact (continuous_apply (⟨d + 1, by omega⟩ : Fin (d + 4))).continuousAt.sub
    (ContinuousAt.div (continuousAt_finset_sum_r Finset.univ _ u fun i _ =>
      (continuous_apply (⟨i.1 + 1, by omega⟩ : Fin (d + 4))).continuousAt.pow 2)
      (continuousAt_const.mul (continuous_apply (0 : Fin (d + 4))).continuousAt)
      (mul_ne_zero two_ne_zero hρ))

private lemma continuousAt_waveSpeeds_local {d : ℕ} {u : Fin (d + 4) → ℝ} (hu : Admissible u)
    (n : Fin d → ℝ) :
    ContinuousAt (fun x => minWaveSpeed x n) u ∧ ContinuousAt (fun x => maxWaveSpeed x n) u := by
  have hDensEq : density (d := d) = fun x => x ⟨0, Nat.zero_lt_succ (d + 3)⟩ := funext density_def
  have hVelEq : (fun x : Fin (d + 4) → ℝ => velocity x ⬝ᵥ n) =
      fun x => ∑ i : Fin d, (x ⟨i.1 + 1, by omega⟩ / x ⟨0, Nat.zero_lt_succ (d + 3)⟩) * n i := by
    ext x; simp only [dotProduct, velocity_def, momentum_def, density_def]
  have hVel : ContinuousAt (fun x => velocity x ⬝ᵥ n) u :=
    hVelEq ▸ continuousAt_finset_sum_r Finset.univ _ u fun i _ =>
      ((continuous_apply (⟨i.1 + 1, by omega⟩ : Fin (d + 4))).continuousAt.div
        (continuous_apply (0 : Fin (d + 4))).continuousAt
        (by simpa [hDensEq] using hu.density_ne_zero)).mul continuousAt_const
  have hGammaEq : gamma (d := d) = fun x => 1 + (x ⟨d + 2, by omega⟩)⁻¹ :=
    funext fun x => by simp only [gamma_def, gammaOfGamma_def, gammaParam_def]
  have hGamma : ContinuousAt (gamma (d := d)) u :=
    hGammaEq ▸ continuousAt_const.add ((continuous_apply (⟨d + 2, by omega⟩ :
      Fin (d + 4))).continuousAt.inv₀ (by simpa [gammaParam_def] using hu.gammaParam_ne_zero))
  have hPInfEq : pInf (d := d) = fun x => x ⟨d + 3, by omega⟩ / (x ⟨d + 2, by omega⟩ + 1) :=
    funext fun x => by simp only [pInf_def, pInfOfParams_def, gammaParam_def, piParam_def]
  have hPInf : ContinuousAt (pInf (d := d)) u :=
    hPInfEq ▸ (continuous_apply (⟨d + 3, by omega⟩ : Fin (d + 4))).continuousAt.div
      ((continuous_apply (⟨d + 2, by omega⟩ : Fin (d + 4))).continuousAt.add continuousAt_const)
      (by simpa [gammaParam_def] using hu.gammaParam_add_one_pos.ne')
  have hSound : ContinuousAt (soundSpeed (d := d)) u :=
    (funext soundSpeed_def) ▸ Real.continuous_sqrt.continuousAt.comp
      (((hGamma.mul (hGamma.sub continuousAt_const)).mul
        ((continuousAt_internalEnergyDensity_local hu.density_ne_zero).sub hPInf)).div
        (hDensEq ▸ (continuous_apply (0 : Fin (d + 4))).continuousAt) hu.density_ne_zero)
  exact ⟨(funext fun x => minWaveSpeed_def x n) ▸ hVel.sub hSound,
    (funext fun x => maxWaveSpeed_def x n) ▸ hVel.add hSound⟩

private lemma continuousAt_specificEntropyState_local {d : ℕ} (Cv : ℝ) {u : Fin (d + 4) → ℝ}
    (hu : Admissible u) : ContinuousAt (specificEntropyState Cv) u := by
  have hDensEq : density (d := d) = fun x => x ⟨0, Nat.zero_lt_succ (d + 3)⟩ := funext density_def
  have hDens : ContinuousAt (density (d := d)) u :=
    hDensEq ▸ (continuous_apply (0 : Fin (d + 4))).continuousAt
  have hΓ : ContinuousAt (gammaParam (d := d)) u :=
    (funext gammaParam_def) ▸ (continuous_apply (⟨d + 2, by omega⟩ : Fin (d + 4))).continuousAt
  have hPi : ContinuousAt (piParam (d := d)) u :=
    (funext piParam_def) ▸ (continuous_apply (⟨d + 3, by omega⟩ : Fin (d + 4))).continuousAt
  have hInt : ContinuousAt (internalEnergyDensity (d := d)) u :=
    continuousAt_internalEnergyDensity_local hu.density_ne_zero
  have hSpecE : ContinuousAt (specificInternalEnergy (d := d)) u :=
    (funext specificInternalEnergy_def) ▸ hInt.div hDens hu.density_ne_zero
  have hTau : ContinuousAt (fun x : Fin (d + 4) → ℝ => (density x)⁻¹) u :=
    hDens.inv₀ hu.density_ne_zero
  have hPInf : ContinuousAt (fun x : Fin (d + 4) → ℝ => piParam x / (gammaParam x + 1)) u :=
    hPi.div (hΓ.add continuousAt_const) hu.gammaParam_add_one_pos.ne'
  have hArg : 0 < specificInternalEnergy u - piParam u / (gammaParam u + 1) * (density u)⁻¹ := by
    have hlt := hu.pInf_lt_internalEnergyDensity
    rw [pInf_def, pInfOfParams_def] at hlt
    rw [show specificInternalEnergy u - piParam u / (gammaParam u + 1) * (density u)⁻¹ =
      (internalEnergyDensity u - piParam u / (gammaParam u + 1)) / density u by
      rw [specificInternalEnergy_def]; ring]
    exact div_pos (sub_pos.mpr hlt) hu.density_pos
  have hEq : specificEntropyState (d := d) Cv = fun x =>
      Cv * (Real.log (specificInternalEnergy x - piParam x / (gammaParam x + 1) * (density x)⁻¹) +
        (gammaParam x)⁻¹ * Real.log (density x)⁻¹ - Real.log (gammaParam x)) := by
    ext x; rw [specificEntropyState_def, specificEntropy_def]
  rw [hEq]
  exact continuousAt_const.mul
    ((((hSpecE.sub (hPInf.mul hTau)).log hArg.ne').add
      ((hΓ.inv₀ hu.gammaParam_ne_zero).mul
        (hTau.log (inv_pos.mpr hu.density_pos).ne'))).sub
      (hΓ.log hu.gammaParam_pos.ne'))

/-- Strengthened pure-phase Carlier–Renac pseudo-equilibrium existence (`main.tex:1542`):
whenever all boundary traces lie in `purePhaseSet d Γ₀ pi₀` and satisfy `s₀ ≤ s(u_e^k)`, there
exist `u^*_κ ∈ purePhaseSet d Γ₀ pi₀` and `λ^*_κ > 0` satisfying `IsPseudoEquilibrium`,
`s₀ ≤ s(u^*_κ)`, and `rusanovMidState λ^*_κ u^*_κ u_e^k n_e^k ∈ purePhaseSet d Γ₀ pi₀` with
`s₀ ≤ s(rusanovMidState λ^*_κ u^*_κ u_e^k n_e^k)` at every boundary node `(e, k)`. -/
theorem exists_pseudoEquilibrium_purePhase_entropy {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1), w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
      (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) - (if k = 0 ∧ l = 0 then 1 else 0))
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hLink : EdgeMetricLink metricXi metricEta JEdge nEdge)
    (hMet20 : ∀ i j : Fin (P + 1), ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    (hw : ∀ k : Fin (P + 1), 0 ≤ w k) (hJEdge : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 ≤ JEdge e k)
    (hS : 0 < ∑ e : QuadEdge, ∑ k : Fin (P + 1), w k * JEdge e k)
    {Cv Γ₀ pi₀ s₀ : ℝ} (hCv : 0 < Cv) (hΓ₀ : 0 < Γ₀) (hpi₀ : 0 ≤ pi₀)
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (hBnd : ∀ e : QuadEdge, ∀ k : Fin (P + 1), edgeState P U e k ∈ purePhaseSet d Γ₀ pi₀)
    (hEnt : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      s₀ ≤ specificEntropyState Cv (edgeState P U e k)) :
    ∃ uStar ∈ purePhaseSet d Γ₀ pi₀, ∃ lamStar : ℝ,
      IsPseudoEquilibrium w JEdge nEdge U uStar lamStar ∧
      s₀ ≤ specificEntropyState Cv uStar ∧
      ∀ e : QuadEdge, ∀ k : Fin (P + 1),
        rusanovMidState lamStar uStar (edgeState P U e k) (nEdge e k) ∈ purePhaseSet d Γ₀ pi₀ ∧
        s₀ ≤ specificEntropyState Cv
          (rusanovMidState lamStar uStar (edgeState P U e k) (nEdge e k)) := by
  set S := ∑ e : QuadEdge, ∑ k : Fin (P + 1), w k * JEdge e k
  let α : QuadEdge × Fin (P + 1) → ℝ := fun ek => (w ek.2 * JEdge ek.1 ek.2) / S
  let uAvg : Fin (d + 4) → ℝ := ∑ ek, α ek • edgeState P U ek.1 ek.2
  let δ : Fin (d + 4) → ℝ := ∑ ek, α ek • physFluxDot (edgeState P U ek.1 ek.2) (nEdge ek.1 ek.2)
  have hα_nn : ∀ ek ∈ (Finset.univ : Finset (QuadEdge × Fin (P + 1))), 0 ≤ α ek :=
    fun ek _ => div_nonneg (mul_nonneg (hw ek.2) (hJEdge ek.1 ek.2)) hS.le
  have hα_sum : ∑ ek ∈ (Finset.univ : Finset (QuadEdge × Fin (P + 1))), α ek = 1 := by
    simp_rw [α, ← Finset.sum_div, Fintype.sum_prod_type]; exact div_self hS.ne'
  have hKconv := convex_specificEntropy_superlevel (d := d) (s₀ := s₀) hCv hΓ₀ hpi₀
  have huAvgK : uAvg ∈ purePhaseSet d Γ₀ pi₀ ∧ s₀ ≤ specificEntropyState Cv uAvg :=
    hKconv.sum_mem hα_nn hα_sum fun ek _ => ⟨hBnd ek.1 ek.2, hEnt ek.1 ek.2⟩
  have huAvgAdm : Admissible uAvg := (mem_purePhaseSet_iff.mp huAvgK.1).1
  have hρAvg : 0 < density uAvg := huAvgAdm.density_pos
  have heAvg : pi₀ / (Γ₀ + 1) < internalEnergyDensity uAvg := by
    have hlt := huAvgAdm.pInf_lt_internalEnergyDensity
    rw [pInf_def, pInfOfParams_def, (mem_purePhaseSet_iff.mp huAvgK.1).2.1,
      (mem_purePhaseSet_iff.mp huAvgK.1).2.2] at hlt; exact hlt
  have hγδ : gammaParam δ = 0 := by
    simp [δ, gammaParam_sum, gammaParam_smul, gammaParam_physFluxDot]
  have hPiδ : piParam δ = 0 := by
    simp [δ, piParam_sum, piParam_smul, piParam_physFluxDot]
  let uStarOf : ℝ → Fin (d + 4) → ℝ := fun lam => uAvg - lam⁻¹ • δ
  have huStarTendsto : Tendsto uStarOf atTop (𝓝 uAvg) := by
    simpa [uStarOf] using tendsto_const_nhds.sub ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const δ)
  have hDensEq : density (d := d) = fun x => x ⟨0, Nat.zero_lt_succ (d + 3)⟩ := funext density_def
  have hEvWaves : ∀ᶠ lam : ℝ in atTop, ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      |minWaveSpeed (uStarOf lam) (nEdge e k)| ≤ lam ∧
      |maxWaveSpeed (uStarOf lam) (nEdge e k)| ≤ lam ∧
      |minWaveSpeed (edgeState P U e k) (nEdge e k)| ≤ lam ∧
      |maxWaveSpeed (edgeState P U e k) (nEdge e k)| ≤ lam := by
    rw [Filter.eventually_all]; intro e; rw [Filter.eventually_all]; intro k
    obtain ⟨hcMin, hcMax⟩ := continuousAt_waveSpeeds_local huAvgAdm (nEdge e k)
    filter_upwards
      [((continuous_abs.continuousAt.comp hcMin).tendsto.comp huStarTendsto).eventually
        (eventually_lt_nhds (lt_add_one _)),
       ((continuous_abs.continuousAt.comp hcMax).tendsto.comp huStarTendsto).eventually
        (eventually_lt_nhds (lt_add_one _)),
       eventually_ge_atTop (max (|minWaveSpeed uAvg (nEdge e k)| + 1)
         (|maxWaveSpeed uAvg (nEdge e k)| + 1)),
       eventually_ge_atTop (max |minWaveSpeed (edgeState P U e k) (nEdge e k)|
         |maxWaveSpeed (edgeState P U e k) (nEdge e k)|)] with lam hl1 hl2 hl3 hl4
    exact ⟨hl1.le.trans ((le_max_left _ _).trans hl3), hl2.le.trans ((le_max_right _ _).trans hl3),
      (le_max_left _ _).trans hl4, (le_max_right _ _).trans hl4⟩
  have hInv2 : Tendsto (fun lam : ℝ => (1 : ℝ) / (2 * lam)) atTop (𝓝 0) := by
    have h : (fun lam : ℝ => (1 : ℝ) / (2 * lam)) = fun lam => lam⁻¹ * (2 : ℝ)⁻¹ := by ext; ring
    rw [h]; simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul (tendsto_const_nhds (x := (2 : ℝ)⁻¹))
  have hMidTendsto : ∀ e k, Tendsto
      (fun lam => rusanovMidState lam (uStarOf lam) (edgeState P U e k) (nEdge e k))
      atTop (𝓝 ((1 / 2 : ℝ) • (uAvg + edgeState P U e k))) := fun e k => by
    have hFluxCont : ContinuousAt (fun x => physFluxDot x (nEdge e k)) uAvg :=
      (hasFDerivAt_physFluxDot hρAvg.ne' huAvgAdm.gammaParam_ne_zero (nEdge e k)).continuousAt
    have hmEq : (1 / 2 : ℝ) • (uAvg + edgeState P U e k) - (0 : Fin (d + 4) → ℝ) =
        (1 / 2 : ℝ) • (uAvg + edgeState P U e k) := sub_zero _
    simp_rw [rusanovMidState_apply]
    exact hmEq ▸ ((tendsto_const_nhds (x := (1 / 2 : ℝ))).smul
      (huStarTendsto.add (tendsto_const_nhds (x := edgeState P U e k)))).sub
      (by simpa using hInv2.smul (tendsto_const_nhds.sub (hFluxCont.tendsto.comp huStarTendsto)))
  have hMidOfStrict : ∀ e k,
      s₀ < specificEntropyState Cv ((1 / 2 : ℝ) • (uAvg + edgeState P U e k)) →
      ∀ᶠ lam : ℝ in atTop,
        rusanovMidState lam (uStarOf lam) (edgeState P U e k) (nEdge e k) ∈
          purePhaseSet d Γ₀ pi₀ ∧
        s₀ ≤ specificEntropyState Cv
          (rusanovMidState lam (uStarOf lam) (edgeState P U e k) (nEdge e k)) := by
    intro e k hmEnt
    set mAvg := (1 / 2 : ℝ) • (uAvg + edgeState P U e k)
    have hmPure : mAvg ∈ purePhaseSet d Γ₀ pi₀ := by
      have hmEq : (1 / 2 : ℝ) • uAvg + (1 / 2 : ℝ) • edgeState P U e k = mAvg := by
        simp [mAvg, smul_add]
      rw [← hmEq]
      exact convex_purePhaseSet hΓ₀ hpi₀ huAvgK.1 (hBnd e k) (by norm_num) (by norm_num) (by ring)
    obtain ⟨hmAdm, hmΓ, hmPi⟩ := (mem_purePhaseSet_iff).mp hmPure
    have hρm : 0 < density mAvg := hmAdm.density_pos
    have hem : pi₀ / (Γ₀ + 1) < internalEnergyDensity mAvg := by
      have hlt := hmAdm.pInf_lt_internalEnergyDensity
      rw [pInf_def, pInfOfParams_def, hmΓ, hmPi] at hlt; exact hlt
    have hDensM : ContinuousAt (density (d := d)) mAvg :=
      hDensEq ▸ (continuous_apply (0 : Fin (d + 4))).continuousAt
    filter_upwards
      [(hDensM.tendsto.comp (hMidTendsto e k)).eventually (eventually_gt_nhds hρm),
       ((continuousAt_internalEnergyDensity_local hρm.ne').tendsto.comp
         (hMidTendsto e k)).eventually (eventually_gt_nhds hem),
       ((continuousAt_specificEntropyState_local Cv hmAdm).tendsto.comp
         (hMidTendsto e k)).eventually (eventually_gt_nhds hmEnt)] with lam hρl hel hsl
    have hΓl : gammaParam (rusanovMidState lam (uStarOf lam) (edgeState P U e k) (nEdge e k)) =
        Γ₀ := by
      simp only [rusanovMidState_apply, uStarOf, gammaParam_sub, gammaParam_smul, gammaParam_add,
        gammaParam_physFluxDot, hγδ, (mem_purePhaseSet_iff.mp huAvgK.1).2.1,
        (mem_purePhaseSet_iff.mp (hBnd e k)).2.1]; ring
    have hPil : piParam (rusanovMidState lam (uStarOf lam) (edgeState P U e k) (nEdge e k)) =
        pi₀ := by
      simp only [rusanovMidState_apply, uStarOf, piParam_sub, piParam_smul, piParam_add,
        piParam_physFluxDot, hPiδ, (mem_purePhaseSet_iff.mp huAvgK.1).2.2,
        (mem_purePhaseSet_iff.mp (hBnd e k)).2.2]; ring
    refine ⟨(mem_purePhaseSet_iff).mpr ⟨admissible_iff.mpr ⟨hρl, ?_, hΓl ▸ hΓ₀, hPil ▸ hpi₀⟩,
      hΓl, hPil⟩, hsl.le⟩
    rw [pInf_def, pInfOfParams_def, hΓl, hPil]; exact hel
  have hBalOf : ∀ {lamStar : ℝ}, 0 < lamStar →
      ∑ e, ∑ k, (w k * JEdge e k) •
        rusanovFlux lamStar (uStarOf lamStar) (edgeState P U e k) (nEdge e k) = 0 := by
    intro lamStar hlamPos
    rw [pseudoEquilibrium_char w hSBP metricXi metricEta JEdge nEdge hLink hMet20 hS.ne' U
      (uStarOf lamStar) hlamPos.ne']
    simp only [uStarOf, δ, uAvg, α]; ext c
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_; ring
  have hExistsPos : ∃ ek₀ : QuadEdge × Fin (P + 1), 0 < α ek₀ := by
    by_contra hall; push Not at hall
    have h0 : ∑ ek : QuadEdge × Fin (P + 1), α ek = 0 :=
      Finset.sum_eq_zero fun ek _ => le_antisymm (hall ek) (hα_nn ek (Finset.mem_univ ek))
    linarith
  rcases hExistsPos with ⟨ek₀, hα₀⟩
  by_cases hConst : ∀ ek : QuadEdge × Fin (P + 1), 0 < α ek →
      edgeState P U ek.1 ek.2 = edgeState P U ek₀.1 ek₀.2
  · set u₀ := edgeState P U ek₀.1 ek₀.2
    have huAvgEq : uAvg = u₀ := by
      have hTerm : ∀ ek : QuadEdge × Fin (P + 1),
          α ek • edgeState P U ek.1 ek.2 = α ek • u₀ := fun ek => by
        rcases (hα_nn ek (Finset.mem_univ ek)).eq_or_lt with h0 | hpos
        · rw [← h0, zero_smul, zero_smul]
        · rw [hConst ek hpos]
      simp_rw [uAvg, hTerm, ← Finset.sum_smul, hα_sum, one_smul]
    have hδZero : δ = 0 := by
      have hTerm : ∀ ek : QuadEdge × Fin (P + 1),
          α ek • physFluxDot (edgeState P U ek.1 ek.2) (nEdge ek.1 ek.2) =
            S⁻¹ • ((w ek.2 * JEdge ek.1 ek.2) • physFluxDot u₀ (nEdge ek.1 ek.2)) := fun ek => by
        rcases (hα_nn ek (Finset.mem_univ ek)).eq_or_lt with h0 | hpos
        · have hwJ0 : w ek.2 * JEdge ek.1 ek.2 = 0 := by
            dsimp only [α] at h0; exact (div_eq_zero_iff.mp h0.symm).resolve_right hS.ne'
          rw [← h0, zero_smul, hwJ0, zero_smul, smul_zero]
        · rw [hConst ek hpos, smul_smul]; dsimp only [α]; ring_nf
      simp_rw [δ, hTerm, ← Finset.smul_sum, Fintype.sum_prod_type,
        sum_edge_physFluxDot_const_eq_zero w hSBP metricXi metricEta JEdge nEdge hLink hMet20 u₀,
        smul_zero]
    have huStarEq : ∀ lam : ℝ, uStarOf lam = u₀ := fun lam => by
      simp [uStarOf, huAvgEq, hδZero]
    have hEvMid : ∀ᶠ lam : ℝ in atTop, ∀ e : QuadEdge, ∀ k : Fin (P + 1),
        rusanovMidState lam (uStarOf lam) (edgeState P U e k) (nEdge e k) ∈
          purePhaseSet d Γ₀ pi₀ ∧
        s₀ ≤ specificEntropyState Cv
          (rusanovMidState lam (uStarOf lam) (edgeState P U e k) (nEdge e k)) := by
      rw [Filter.eventually_all]; intro e; rw [Filter.eventually_all]; intro k
      by_cases heq : edgeState P U e k = u₀
      · filter_upwards with lam
        have hId : rusanovMidState lam (uStarOf lam) (edgeState P U e k) (nEdge e k) = u₀ := by
          rw [huStarEq lam, heq, rusanovMidState_apply, sub_self, smul_zero, sub_zero,
            ← two_smul ℝ u₀, smul_smul]; norm_num
        rw [hId]; exact ⟨hBnd ek₀.1 ek₀.2, hEnt ek₀.1 ek₀.2⟩
      · refine hMidOfStrict e k ?_
        have hEq1 : (1 / 2 : ℝ) • (uAvg + edgeState P U e k) =
            (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • edgeState P U e k := by rw [huAvgEq, smul_add]
        rw [hEq1]
        exact strict_specificEntropyState_comb hCv hΓ₀ hpi₀ (hBnd ek₀.1 ek₀.2) (hBnd e k)
          (Ne.symm heq) (by norm_num) (by norm_num) (by ring) (hEnt ek₀.1 ek₀.2) (hEnt e k)
    obtain ⟨lamStar, hlamPos, hWaves, hMid⟩ :=
      ((eventually_gt_atTop (0 : ℝ)).and (hEvWaves.and hEvMid)).exists
    refine ⟨uStarOf lamStar, by rw [huStarEq]; exact hBnd ek₀.1 ek₀.2, lamStar,
      (IsPseudoEquilibrium_def _ _ _ _ _ _).mpr ⟨hlamPos, hBalOf hlamPos, hWaves⟩,
      by rw [huStarEq]; exact hEnt ek₀.1 ek₀.2, hMid⟩
  · push Not at hConst
    rcases hConst with ⟨ek₁, hα₁, hne⟩
    have hekNe : ek₁ ≠ ek₀ := fun h => hne (by rw [h])
    have huAvgStrict : s₀ < specificEntropyState Cv uAvg := by
      set t := α ek₀ + α ek₁
      have htPos : 0 < t := add_pos hα₀ hα₁
      set u12 := (α ek₀ / t) • edgeState P U ek₀.1 ek₀.2 +
        (α ek₁ / t) • edgeState P U ek₁.1 ek₁.2
      have hu12Pure : u12 ∈ purePhaseSet d Γ₀ pi₀ :=
        convex_purePhaseSet hΓ₀ hpi₀ (hBnd ek₀.1 ek₀.2) (hBnd ek₁.1 ek₁.2)
          (div_nonneg hα₀.le htPos.le) (div_nonneg hα₁.le htPos.le)
          (by rw [← add_div, div_self htPos.ne'])
      have hu12Strict : s₀ < specificEntropyState Cv u12 :=
        strict_specificEntropyState_comb hCv hΓ₀ hpi₀ (hBnd ek₀.1 ek₀.2) (hBnd ek₁.1 ek₁.2)
          hne.symm (div_pos hα₀ htPos) (div_pos hα₁ htPos)
          (by rw [← add_div, div_self htPos.ne']) (hEnt ek₀.1 ek₀.2) (hEnt ek₁.1 ek₁.2)
      set rest : Finset (QuadEdge × Fin (P + 1)) :=
        (Finset.univ.erase ek₀).erase ek₁
      have hSplit : ∀ {E : Type} [AddCommMonoid E] (f : QuadEdge × Fin (P + 1) → E),
          ∑ ek : QuadEdge × Fin (P + 1), f ek = f ek₀ + f ek₁ + ∑ ek ∈ rest, f ek := fun f => by
        have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ ek₀)
        have hmem : ek₁ ∈ Finset.univ.erase ek₀ := Finset.mem_erase.mpr ⟨hekNe, Finset.mem_univ _⟩
        have h2 := Finset.add_sum_erase (Finset.univ.erase ek₀) f hmem
        rw [← h1, ← h2, add_assoc]
      have hRestSum : ∑ ek ∈ rest, α ek = 1 - t := by
        have h1 := hSplit α; rw [hα_sum] at h1; linarith
      have hRestNN : 0 ≤ 1 - t := by
        rw [← hRestSum]; exact Finset.sum_nonneg fun ek _ => hα_nn ek (Finset.mem_univ ek)
      have huAvgSplit : uAvg = t • u12 + ∑ ek ∈ rest, α ek • edgeState P U ek.1 ek.2 := by
        dsimp only [uAvg]; rw [hSplit]
        have ht12 : t • u12 = α ek₀ • edgeState P U ek₀.1 ek₀.2 +
            α ek₁ • edgeState P U ek₁.1 ek₁.2 := by
          dsimp only [u12]; rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ htPos.ne',
            mul_div_cancel₀ _ htPos.ne']
        rw [ht12]
      rcases hRestNN.eq_or_lt with ht1 | hRestPos
      · have hZero : ∀ ek ∈ rest, α ek = 0 := fun ek hek =>
          (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hα_nn x (Finset.mem_univ x)).mp
            (by linarith) ek hek
        have hSum0 : ∑ ek ∈ rest, α ek • edgeState P U ek.1 ek.2 = 0 :=
          Finset.sum_eq_zero fun ek hek => by rw [hZero ek hek, zero_smul]
        have htEq : t = 1 := by linarith
        rw [huAvgSplit, hSum0, add_zero, htEq, one_smul]; exact hu12Strict
      · set uRest := ∑ ek ∈ rest, (α ek / (1 - t)) • edgeState P U ek.1 ek.2
        have huRestK : uRest ∈ purePhaseSet d Γ₀ pi₀ ∧ s₀ ≤ specificEntropyState Cv uRest :=
          hKconv.sum_mem (fun ek _ => div_nonneg (hα_nn ek (Finset.mem_univ ek)) hRestPos.le)
            (by rw [← Finset.sum_div, hRestSum, div_self hRestPos.ne'])
            (fun ek _ => ⟨hBnd ek.1 ek.2, hEnt ek.1 ek.2⟩)
        have hComb : uAvg = t • u12 + (1 - t) • uRest := by
          rw [huAvgSplit]; congr 1
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun ek _ => ?_
          rw [smul_smul, mul_div_cancel₀ _ hRestPos.ne']
        rw [hComb]
        exact lt_specificEntropyState_comb_left hCv hΓ₀ hpi₀ hu12Pure huRestK.1 htPos hRestPos.le
          (by ring) hu12Strict huRestK.2
    have hEvMid : ∀ᶠ lam : ℝ in atTop, ∀ e : QuadEdge, ∀ k : Fin (P + 1),
        rusanovMidState lam (uStarOf lam) (edgeState P U e k) (nEdge e k) ∈
          purePhaseSet d Γ₀ pi₀ ∧
        s₀ ≤ specificEntropyState Cv
          (rusanovMidState lam (uStarOf lam) (edgeState P U e k) (nEdge e k)) := by
      rw [Filter.eventually_all]; intro e; rw [Filter.eventually_all]; intro k
      refine hMidOfStrict e k ?_
      have hEq1 : (1 / 2 : ℝ) • (uAvg + edgeState P U e k) =
          (1 / 2 : ℝ) • uAvg + (1 / 2 : ℝ) • edgeState P U e k := smul_add _ _ _
      rw [hEq1]
      exact lt_specificEntropyState_comb_left hCv hΓ₀ hpi₀ huAvgK.1 (hBnd e k)
        (by norm_num) (by norm_num) (by ring) huAvgStrict (hEnt e k)
    have hDensAvg : ContinuousAt (density (d := d)) uAvg :=
      hDensEq ▸ (continuous_apply (0 : Fin (d + 4))).continuousAt
    obtain ⟨lamStar, hlamPos, hρStar, heStar, hsStar, hWaves, hMid⟩ :=
      ((eventually_gt_atTop (0 : ℝ)).and
        (((hDensAvg.tendsto.comp huStarTendsto).eventually (eventually_gt_nhds hρAvg)).and
        (((continuousAt_internalEnergyDensity_local hρAvg.ne').tendsto.comp
          huStarTendsto).eventually (eventually_gt_nhds heAvg) |>.and
        (((continuousAt_specificEntropyState_local Cv huAvgAdm).tendsto.comp
          huStarTendsto).eventually (eventually_gt_nhds huAvgStrict) |>.and
        (hEvWaves.and hEvMid))))).exists
    have hΓStar : gammaParam (uStarOf lamStar) = Γ₀ := by
      simp [uStarOf, hγδ, (mem_purePhaseSet_iff.mp huAvgK.1).2.1]
    have hPiStar : piParam (uStarOf lamStar) = pi₀ := by
      simp [uStarOf, hPiδ, (mem_purePhaseSet_iff.mp huAvgK.1).2.2]
    have huStarPure : uStarOf lamStar ∈ purePhaseSet d Γ₀ pi₀ := by
      refine (mem_purePhaseSet_iff).mpr ⟨admissible_iff.mpr ⟨hρStar, ?_, hΓStar ▸ hΓ₀,
        hPiStar ▸ hpi₀⟩, hΓStar, hPiStar⟩
      rw [pInf_def, pInfOfParams_def, hΓStar, hPiStar]; exact heStar
    exact ⟨uStarOf lamStar, huStarPure, lamStar,
      (IsPseudoEquilibrium_def _ _ _ _ _ _).mpr ⟨hlamPos, hBalOf hlamPos, hWaves⟩,
      hsStar.le, hMid⟩

/-! ### 2. Theorem 3 (`th:properties_discr_DGSEM`): Pure-Phase Version -/

private lemma convex_sum_mem_dgsem {P d : ℕ} {S : Set (Fin (d + 4) → ℝ)} (hS : Convex ℝ S)
    {wInt : Fin (P + 1) → Fin (P + 1) → ℝ}
    {w₁ w₂ w₃ w₄ w₅ : QuadEdge → Fin (P + 1) → ℝ}
    {U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ}
    {V₁ V₂ V₃ V₄ V₅ : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ}
    (hwInt : ∀ i j, 0 ≤ wInt i j)
    (hwE : ∀ e k, 0 ≤ w₁ e k ∧ 0 ≤ w₂ e k ∧ 0 ≤ w₃ e k ∧ 0 ≤ w₄ e k ∧ 0 ≤ w₅ e k)
    (hSum : (∑ i, ∑ j, wInt i j) +
      ∑ e, ∑ k, (w₁ e k + w₂ e k + w₃ e k + w₄ e k + w₅ e k) = 1)
    (hU : ∀ i j, U i j ∈ S)
    (hV : ∀ e k, V₁ e k ∈ S ∧ V₂ e k ∈ S ∧ V₃ e k ∈ S ∧ V₄ e k ∈ S ∧ V₅ e k ∈ S) :
    (∑ i, ∑ j, wInt i j • U i j) +
      ∑ e, ∑ k, (w₁ e k • V₁ e k + w₂ e k • V₂ e k + w₃ e k • V₃ e k +
        w₄ e k • V₄ e k + w₅ e k • V₅ e k) ∈ S := by
  let ι := Sum (Fin (P + 1) × Fin (P + 1)) (QuadEdge × Fin (P + 1) × Fin 5)
  let wt : ι → ℝ := fun x => match x with
    | .inl ij => wInt ij.1 ij.2
    | .inr ⟨e, k, 0⟩ => w₁ e k
    | .inr ⟨e, k, 1⟩ => w₂ e k
    | .inr ⟨e, k, 2⟩ => w₃ e k
    | .inr ⟨e, k, 3⟩ => w₄ e k
    | .inr ⟨e, k, 4⟩ => w₅ e k
  let val : ι → Fin (d + 4) → ℝ := fun x => match x with
    | .inl ij => U ij.1 ij.2
    | .inr ⟨e, k, 0⟩ => V₁ e k
    | .inr ⟨e, k, 1⟩ => V₂ e k
    | .inr ⟨e, k, 2⟩ => V₃ e k
    | .inr ⟨e, k, 3⟩ => V₄ e k
    | .inr ⟨e, k, 4⟩ => V₅ e k
  have hwt_nn : ∀ x ∈ (Finset.univ : Finset ι), 0 ≤ wt x := by
    rintro (⟨i, j⟩ | ⟨e, k, m⟩) _
    · exact hwInt i j
    · fin_cases m
      · exact (hwE e k).1
      · exact (hwE e k).2.1
      · exact (hwE e k).2.2.1
      · exact (hwE e k).2.2.2.1
      · exact (hwE e k).2.2.2.2
  have hwt_sum : ∑ x ∈ (Finset.univ : Finset ι), wt x = 1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hE : ∀ e : QuadEdge, ∑ x : Fin (P + 1) × Fin 5, wt (.inr ⟨e, x⟩) =
        ∑ k : Fin (P + 1), (w₁ e k + w₂ e k + w₃ e k + w₄ e k + w₅ e k) := fun e => by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [wt, Fin.sum_univ_five]
    simp_rw [hE]; exact hSum
  have hval_mem : ∀ x ∈ (Finset.univ : Finset ι), val x ∈ S := by
    rintro (⟨i, j⟩ | ⟨e, k, m⟩) _
    · exact hU i j
    · fin_cases m
      · exact (hV e k).1
      · exact (hV e k).2.1
      · exact (hV e k).2.2.1
      · exact (hV e k).2.2.2.1
      · exact (hV e k).2.2.2.2
  have hMem := hS.sum_mem hwt_nn hwt_sum hval_mem
  have hEq : ∑ x ∈ (Finset.univ : Finset ι), wt x • val x =
      (∑ i, ∑ j, wInt i j • U i j) +
      ∑ e, ∑ k, (w₁ e k • V₁ e k + w₂ e k • V₂ e k + w₃ e k • V₃ e k +
        w₄ e k • V₄ e k + w₅ e k • V₅ e k) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1; refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ => ?_
    simp [wt, val, Fin.sum_univ_five]
  rwa [hEq] at hMem

/-- Pure-phase Theorem 3 (`th:properties_discr_DGSEM`, `main.tex:1550–1577`): under pure-phase
nodal and exterior states, consistent structural volume fluctuations, pseudo-equilibrium with
entropy-preserving Rusanov mid-states, entropy-satisfying HLLC wave speeds `(sL, sR)`, and both
CFL conditions (67a)–(67b), the updated cell average `⟨U^{n+1}⟩_κ` lies in `purePhaseSet d Γ₀ pi₀`
(hence is admissible), satisfies the discrete specific entropy minimum principle (`main.tex:1570`),
and preserves `Γ = Γ₀` and `Π = pi₀` (`main.tex:1575`). -/
theorem thm_dgsem_fullyDiscrete_purePhase {P d : ℕ} (hP : 1 ≤ P)
    {w : Fin (P + 1) → ℝ} {jac : Fin (P + 1) → Fin (P + 1) → ℝ}
    (hw : ∀ i : Fin (P + 1), 0 < w i) (hjac : ∀ i j : Fin (P + 1), 0 < jac i j)
    (hSBP : ∀ k l : Fin (P + 1), w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
      (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) - (if k = 0 ∧ l = 0 then 1 else 0))
    (hVol dVolMinus dVolPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    (cMinus cPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Matrix (Fin (d + 4)) (Fin (d + 4)) ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hJEdge : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 ≤ JEdge e k)
    (hLink : EdgeMetricLink metricXi metricEta JEdge nEdge)
    (hMet20 : ∀ i j : Fin (P + 1), ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    (wJacPlus : QuadEdge → Fin (P + 1) → ℝ)
    (hwJacPlus : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 < wJacPlus e k)
    {Cv Γ₀ pi₀ : ℝ} (hCv : 0 < Cv) (hΓ₀ : 0 < Γ₀) (hpi₀ : 0 ≤ pi₀)
    (hConsVol : ConsistentFluctuations (purePhaseSet d Γ₀ pi₀) hVol dVolMinus dVolPlus)
    (hStruct : StructuralMatrixCondition (purePhaseSet d Γ₀ pi₀) dVolMinus dVolPlus cMinus cPlus)
    (hEOSVol : ∀ uL ∈ purePhaseSet d Γ₀ pi₀, ∀ uR ∈ purePhaseSet d Γ₀ pi₀, ∀ n : Fin d → ℝ,
      gammaParam (fluctTildeRed hVol dVolMinus dVolPlus uL uR n) =
        (velocity uL ⬝ᵥ n) * (gammaParam uR - gammaParam uL) ∧
      piParam (fluctTildeRed hVol dVolMinus dVolPlus uL uR n) =
        (velocity uL ⬝ᵥ n) * (piParam uR - piParam uL))
    {dt : ℝ} (hdt : 0 < dt) (U Unext : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (hU : ∀ i j : Fin (P + 1), U i j ∈ purePhaseSet d Γ₀ pi₀)
    (huPlus : ∀ e : QuadEdge, ∀ k : Fin (P + 1), uPlus e k ∈ purePhaseSet d Γ₀ pi₀)
    (uStar : Fin (d + 4) → ℝ) (lamStar : ℝ) (lamStarPlus : QuadEdge → ℝ)
    (huStar : uStar ∈ purePhaseSet d Γ₀ pi₀)
    (hPseudo : IsPseudoEquilibrium w JEdge nEdge U uStar lamStar)
    (hMid : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      let S_s : Finset ℝ :=
        Finset.univ.image (fun ij : Fin (P + 1) × Fin (P + 1) =>
          specificEntropyState Cv (U ij.1 ij.2)) ∪
        Finset.univ.image (fun ek : QuadEdge × Fin (P + 1) =>
          specificEntropyState Cv (uPlus ek.1 ek.2))
      have hne : S_s.Nonempty :=
        ⟨specificEntropyState Cv (U 0 0),
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (0, 0)))⟩
      rusanovMidState lamStar uStar (edgeState P U e k) (nEdge e k) ∈ purePhaseSet d Γ₀ pi₀ ∧
      S_s.min' hne ≤ specificEntropyState Cv
        (rusanovMidState lamStar uStar (edgeState P U e k) (nEdge e k)))
    (sL sR : QuadEdge → Fin (P + 1) → ℝ)
    (dBndMinus : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    (hdBnd : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      dBndMinus (edgeState P U e k) (uPlus e k) (nEdge e k) =
        dHLLCMinusOfSpeeds (edgeState P U e k) (uPlus e k) (nEdge e k) (sL e k) (sR e k))
    (hStar : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      let uM := edgeState P U e k; let uP := uPlus e k; let n := nEdge e k
      let sStar := hllcStarSpeed uM uP n (sL e k) (sR e k)
      sL e k < sStar ∧ sStar < sR e k ∧
        0 < hllcMassFluxLeft uM n (sL e k) ∧ 0 < hllcMassFluxRight uP n (sR e k) ∧
        Admissible (hllcStarStateLeft uM uP n (sL e k) (sR e k)) ∧
        Admissible (hllcStarStateRight uM uP n (sL e k) (sR e k)) ∧
        specificEntropyState Cv uM ≤
          specificEntropyState Cv (hllcStarStateLeft uM uP n (sL e k) (sR e k)) ∧
        specificEntropyState Cv uP ≤
          specificEntropyState Cv (hllcStarStateRight uM uP n (sL e k) (sR e k)))
    (hcflA : dgsemCFL_AOfSpeeds w jac JEdge nEdge U uPlus wJacPlus lamStar lamStarPlus sL sR dt)
    (hcflB : dgsemCFL_BOfSpeeds w jac metricXi metricEta JEdge nEdge U uPlus sL sR dt)
    (hDisc : dgsemFullyDiscrete w jac hVol dVolMinus dVolPlus
      (fun uMinus _ n => physFluxDot uMinus n) dBndMinus metricXi metricEta JEdge nEdge
      dt U Unext uPlus) :
    let S_s : Finset ℝ :=
      Finset.univ.image (fun ij : Fin (P + 1) × Fin (P + 1) =>
        specificEntropyState Cv (U ij.1 ij.2)) ∪
      Finset.univ.image (fun ek : QuadEdge × Fin (P + 1) =>
        specificEntropyState Cv (uPlus ek.1 ek.2))
    have hne : S_s.Nonempty :=
      ⟨specificEntropyState Cv (U 0 0),
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (0, 0)))⟩
    cellAverage w jac Unext ∈ purePhaseSet d Γ₀ pi₀ ∧
    S_s.min' hne ≤ specificEntropyState Cv (cellAverage w jac Unext) ∧
    gammaParam (cellAverage w jac Unext) = Γ₀ ∧
    piParam (cellAverage w jac Unext) = pi₀ := by
  intro S_s hne
  obtain ⟨wInt, w₁, w₂, w₃, w₄, w₅, hwInt, hwE, hSum, hComb⟩ :=
    dgsem_cellAverage_eq_convexComb_purePhase_of_speeds hP hw hjac hSBP hVol dVolMinus dVolPlus
      cMinus cPlus metricXi metricEta JEdge nEdge hJEdge hLink hMet20 wJacPlus hwJacPlus
      hConsVol hStruct hEOSVol hdt U Unext uPlus hU huPlus uStar lamStar lamStarPlus huStar hPseudo
      sL sR dBndMinus hdBnd
      (fun e k => ⟨(hStar e k).1, (hStar e k).2.1, (hStar e k).2.2.1, (hStar e k).2.2.2.1⟩)
      hcflA hcflB hDisc
  set sMin := S_s.min' hne
  have hsU : ∀ i j, sMin ≤ specificEntropyState Cv (U i j) := fun i j =>
    Finset.min'_le S_s _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))
  have hsP : ∀ e k, sMin ≤ specificEntropyState Cv (uPlus e k) := fun e k =>
    Finset.min'_le S_s _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (e, k))))
  have hMem : cellAverage w jac Unext ∈
      {u ∈ purePhaseSet d Γ₀ pi₀ | sMin ≤ specificEntropyState Cv u} := by
    rw [hComb]
    refine convex_sum_mem_dgsem (convex_specificEntropy_superlevel hCv hΓ₀ hpi₀)
      hwInt hwE hSum (fun i j => ⟨hU i j, hsU i j⟩) (fun e k => ?_)
    have hs := hStar e k
    have hMpure : edgeState P U e k ∈ purePhaseSet d Γ₀ pi₀ := by
      rw [edgeState_apply]; exact hU _ _
    have hMs : sMin ≤ specificEntropyState Cv (edgeState P U e k) := by
      rw [edgeState_apply]; exact hsU _ _
    have hSLpure : hllcStarStateLeft (edgeState P U e k) (uPlus e k) (nEdge e k)
        (sL e k) (sR e k) ∈ purePhaseSet d Γ₀ pi₀ :=
      (mem_purePhaseSet_iff).mpr ⟨hs.2.2.2.2.1,
        by rw [gammaParam_hllcStarStateLeft]; exact (mem_purePhaseSet_iff.mp hMpure).2.1,
        by rw [piParam_hllcStarStateLeft]; exact (mem_purePhaseSet_iff.mp hMpure).2.2⟩
    have hSRpure : hllcStarStateRight (edgeState P U e k) (uPlus e k) (nEdge e k)
        (sL e k) (sR e k) ∈ purePhaseSet d Γ₀ pi₀ :=
      (mem_purePhaseSet_iff).mpr ⟨hs.2.2.2.2.2.1,
        by rw [gammaParam_hllcStarStateRight]; exact (mem_purePhaseSet_iff.mp (huPlus e k)).2.1,
        by rw [piParam_hllcStarStateRight]; exact (mem_purePhaseSet_iff.mp (huPlus e k)).2.2⟩
    exact ⟨⟨hMpure, hMs⟩, ⟨hSLpure, hMs.trans hs.2.2.2.2.2.2.1⟩,
      ⟨hSRpure, (hsP e k).trans hs.2.2.2.2.2.2.2⟩, ⟨huPlus e k, hsP e k⟩, hMid e k⟩
  exact ⟨hMem.1, hMem.2, (mem_purePhaseSet_iff.mp hMem.1).2.1,
    (mem_purePhaseSet_iff.mp hMem.1).2.2⟩

/-- Existential pure-phase Theorem 3 (`th:properties_discr_DGSEM`, `main.tex:1550–1577`): for any
pure-phase nodal and exterior states on a valid curvilinear DGSEM element with unit edge normals,
there exist a Carlier–Renac pseudo-equilibrium `(u^*_κ, λ^*_κ)`, entropy-satisfying HLLC wave
speeds `(sL, sR)`, and a positive time-step ceiling `dtMax > 0` such that every forward-Euler step
with `0 < dt ≤ dtMax` satisfies CFL conditions (67a)–(67b), preserves `purePhaseSet d Γ₀ pi₀`,
satisfies the discrete specific entropy minimum principle (`main.tex:1570`), and preserves
`(Γ₀, pi₀)`. -/
theorem thm_dgsem_fullyDiscrete_purePhase_exists_params {P d : ℕ} (hP : 1 ≤ P)
    {w : Fin (P + 1) → ℝ} {jac : Fin (P + 1) → Fin (P + 1) → ℝ}
    (hw : ∀ i : Fin (P + 1), 0 < w i) (hjac : ∀ i j : Fin (P + 1), 0 < jac i j)
    (hSBP : ∀ k l : Fin (P + 1), w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
      (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) - (if k = 0 ∧ l = 0 then 1 else 0))
    (hVol dVolMinus dVolPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    (cMinus cPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Matrix (Fin (d + 4)) (Fin (d + 4)) ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hJEdge : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 ≤ JEdge e k)
    (hS : 0 < ∑ e : QuadEdge, ∑ k : Fin (P + 1), w k * JEdge e k)
    (hLink : EdgeMetricLink metricXi metricEta JEdge nEdge)
    (hMet20 : ∀ i j : Fin (P + 1), ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    (hnUnit : ∀ e : QuadEdge, ∀ k : Fin (P + 1), nEdge e k ⬝ᵥ nEdge e k = 1)
    (wJacPlus : QuadEdge → Fin (P + 1) → ℝ)
    (hwJacPlus : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 < wJacPlus e k)
    (lamStarPlus : QuadEdge → ℝ)
    {Cv Γ₀ pi₀ : ℝ} (hCv : 0 < Cv) (hΓ₀ : 0 < Γ₀) (hpi₀ : 0 ≤ pi₀)
    (hConsVol : ConsistentFluctuations (purePhaseSet d Γ₀ pi₀) hVol dVolMinus dVolPlus)
    (hStruct : StructuralMatrixCondition (purePhaseSet d Γ₀ pi₀) dVolMinus dVolPlus cMinus cPlus)
    (hEOSVol : ∀ uL ∈ purePhaseSet d Γ₀ pi₀, ∀ uR ∈ purePhaseSet d Γ₀ pi₀, ∀ n : Fin d → ℝ,
      gammaParam (fluctTildeRed hVol dVolMinus dVolPlus uL uR n) =
        (velocity uL ⬝ᵥ n) * (gammaParam uR - gammaParam uL) ∧
      piParam (fluctTildeRed hVol dVolMinus dVolPlus uL uR n) =
        (velocity uL ⬝ᵥ n) * (piParam uR - piParam uL))
    (U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (hU : ∀ i j : Fin (P + 1), U i j ∈ purePhaseSet d Γ₀ pi₀)
    (huPlus : ∀ e : QuadEdge, ∀ k : Fin (P + 1), uPlus e k ∈ purePhaseSet d Γ₀ pi₀) :
    let S_s : Finset ℝ :=
      Finset.univ.image (fun ij : Fin (P + 1) × Fin (P + 1) =>
        specificEntropyState Cv (U ij.1 ij.2)) ∪
      Finset.univ.image (fun ek : QuadEdge × Fin (P + 1) =>
        specificEntropyState Cv (uPlus ek.1 ek.2))
    have hne : S_s.Nonempty :=
      ⟨specificEntropyState Cv (U 0 0),
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (0, 0)))⟩
    ∃ (uStar : Fin (d + 4) → ℝ) (lamStar : ℝ)
      (sL sR : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → ℝ) (dtMax : ℝ),
      uStar ∈ purePhaseSet d Γ₀ pi₀ ∧
      IsPseudoEquilibrium w JEdge nEdge U uStar lamStar ∧
      0 < dtMax ∧
      ∀ dt : ℝ, 0 < dt → dt ≤ dtMax →
        let dBndMinus := fun uM uP n => dHLLCMinusOfSpeeds uM uP n (sL uM uP n) (sR uM uP n)
        let Unext := dgsemEulerUpdate w jac hVol dVolMinus dVolPlus
          (fun uMinus _ n => physFluxDot uMinus n) dBndMinus metricXi metricEta JEdge nEdge
          dt U uPlus
        let sLEdge := fun e k => sL (edgeState P U e k) (uPlus e k) (nEdge e k)
        let sREdge := fun e k => sR (edgeState P U e k) (uPlus e k) (nEdge e k)
        dgsemCFL_AOfSpeeds w jac JEdge nEdge U uPlus wJacPlus lamStar lamStarPlus
          sLEdge sREdge dt ∧
        dgsemCFL_BOfSpeeds w jac metricXi metricEta JEdge nEdge U uPlus sLEdge sREdge dt ∧
        cellAverage w jac Unext ∈ purePhaseSet d Γ₀ pi₀ ∧
        S_s.min' hne ≤ specificEntropyState Cv (cellAverage w jac Unext) ∧
        gammaParam (cellAverage w jac Unext) = Γ₀ ∧
        piParam (cellAverage w jac Unext) = pi₀ := by
  intro S_s hne
  set sMin := S_s.min' hne
  have hBndPure : ∀ e k, edgeState P U e k ∈ purePhaseSet d Γ₀ pi₀ := fun e k => by
    rw [edgeState_apply]; exact hU _ _
  have hBndEnt : ∀ e k, sMin ≤ specificEntropyState Cv (edgeState P U e k) := fun e k => by
    rw [edgeState_apply]
    exact Finset.min'_le S_s _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  obtain ⟨uStar, huStar, lamStar, hPseudo, _, hMid⟩ :=
    exists_pseudoEquilibrium_purePhase_entropy w hSBP metricXi metricEta JEdge nEdge hLink hMet20
      (fun k => (hw k).le) hJEdge hS hCv hΓ₀ hpi₀ U hBndPure hBndEnt
  classical
  let wavePair : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → ℝ × ℝ := fun uM uP n =>
    if h : Admissible uM ∧ Admissible uP ∧ n ⬝ᵥ n = 1 then
      let hex := lemma_hllc_wave_speeds_exist hCv h.1 h.2.1 n h.2.2 0
      (hex.choose, hex.choose_spec.choose)
    else (0, 0)
  let sL : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → ℝ := fun uM uP n =>
    (wavePair uM uP n).1
  let sR : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → ℝ := fun uM uP n =>
    (wavePair uM uP n).2
  let sLEdge : QuadEdge → Fin (P + 1) → ℝ := fun e k =>
    sL (edgeState P U e k) (uPlus e k) (nEdge e k)
  let sREdge : QuadEdge → Fin (P + 1) → ℝ := fun e k =>
    sR (edgeState P U e k) (uPlus e k) (nEdge e k)
  have hStar : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      let uM := edgeState P U e k; let uP := uPlus e k; let n := nEdge e k
      let sStar := hllcStarSpeed uM uP n (sLEdge e k) (sREdge e k)
      sLEdge e k < sStar ∧ sStar < sREdge e k ∧
        0 < hllcMassFluxLeft uM n (sLEdge e k) ∧ 0 < hllcMassFluxRight uP n (sREdge e k) ∧
        Admissible (hllcStarStateLeft uM uP n (sLEdge e k) (sREdge e k)) ∧
        Admissible (hllcStarStateRight uM uP n (sLEdge e k) (sREdge e k)) ∧
        specificEntropyState Cv uM ≤
          specificEntropyState Cv (hllcStarStateLeft uM uP n (sLEdge e k) (sREdge e k)) ∧
        specificEntropyState Cv uP ≤
          specificEntropyState Cv (hllcStarStateRight uM uP n (sLEdge e k) (sREdge e k)) := by
    intro e k
    have hcond : Admissible (edgeState P U e k) ∧ Admissible (uPlus e k) ∧
        nEdge e k ⬝ᵥ nEdge e k = 1 :=
      ⟨(mem_purePhaseSet_iff.mp (hBndPure e k)).1, (mem_purePhaseSet_iff.mp (huPlus e k)).1,
        hnUnit e k⟩
    have hspec := (lemma_hllc_wave_speeds_exist hCv hcond.1 hcond.2.1 (nEdge e k)
      hcond.2.2 0).choose_spec.choose_spec
    have hL : sLEdge e k = (lemma_hllc_wave_speeds_exist hCv hcond.1 hcond.2.1 (nEdge e k)
        hcond.2.2 0).choose := by dsimp only [sLEdge, sL, wavePair]; split_ifs; rfl
    have hR : sREdge e k = (lemma_hllc_wave_speeds_exist hCv hcond.1 hcond.2.1 (nEdge e k)
        hcond.2.2 0).choose_spec.choose := by dsimp only [sREdge, sR, wavePair]; split_ifs; rfl
    rw [hL, hR]
    exact ⟨hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2.2⟩
  let A : QuadEdge → Fin (P + 1) → ℝ := fun e k =>
    let ij := edgeNode P e k
    let wJacMin := min (boundaryNodeWeight w ij.1 ij.2 * jac ij.1 ij.2) (wJacPlus e k)
    let lamMax := max (max |sLEdge e k| |sREdge e k|) (max lamStar (lamStarPlus e))
    (w k * JEdge e k / wJacMin) * lamMax
  have hA_nn : ∀ e k, 0 ≤ A e k := fun e k => by
    dsimp only [A]
    have hOr : ((edgeNode P e k).1 = 0 ∨ (edgeNode P e k).1 = Fin.last P) ∨
        ((edgeNode P e k).2 = 0 ∨ (edgeNode P e k).2 = Fin.last P) := by
      rcases e with _ | _ | _ | _ <;> simp [edgeNode_xiNeg, edgeNode_xiPos,
        edgeNode_etaNeg, edgeNode_etaPos]
    have hwBnd : 0 < boundaryNodeWeight w (edgeNode P e k).1 (edgeNode P e k).2 := by
      rw [boundaryNodeWeight_apply]; split_ifs
      · exact half_pos (mul_pos (hw _) (hw _))
      · exact mul_pos (hw _) (hw _)
    have hwMin : 0 < min (boundaryNodeWeight w (edgeNode P e k).1 (edgeNode P e k).2 *
        jac (edgeNode P e k).1 (edgeNode P e k).2) (wJacPlus e k) :=
      lt_min (mul_pos hwBnd (hjac _ _)) (hwJacPlus e k)
    have hlamMax : 0 ≤ max (max |sLEdge e k| |sREdge e k|) (max lamStar (lamStarPlus e)) :=
      le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
    exact mul_nonneg (div_nonneg (mul_nonneg (hw k).le (hJEdge e k)) hwMin.le) hlamMax
  let B : Fin (P + 1) → Fin (P + 1) → ℝ := fun i j => ∑ k : Fin (P + 1),
    (w k * (w j * gllDiffMatrix P k i * (velocity (U k j) ⬝ᵥ normalAvgXi metricXi i k j) +
      w i * gllDiffMatrix P k j * (velocity (U i k) ⬝ᵥ normalAvgEta metricEta i j k) -
      ∑ e : QuadEdge, phiEdge P e i j k * JEdge e k *
        min (hllcStarSpeed (edgeState P U e k) (uPlus e k) (nEdge e k)
          (sLEdge e k) (sREdge e k)) 0)) /
    (w i * w j * jac i j)
  let M : ℝ := max (1 : ℝ) (max (2 * ∑ e : QuadEdge, ∑ k : Fin (P + 1), A e k)
    (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), max (B i j) 0))
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨uStar, lamStar, sL, sR, M⁻¹, huStar, hPseudo, inv_pos.mpr hM_pos, fun dt hdt hdtLe => ?_⟩
  dsimp only
  have hcflA : dgsemCFL_AOfSpeeds w jac JEdge nEdge U uPlus wJacPlus lamStar lamStarPlus
      sLEdge sREdge dt := by
    rw [dgsemCFL_AOfSpeeds_def]; intro e k; dsimp only
    have hAle : A e k ≤ ∑ e' : QuadEdge, ∑ k' : Fin (P + 1), A e' k' :=
      le_trans (Finset.single_le_sum (fun k' _ => hA_nn e k') (Finset.mem_univ k))
        (Finset.single_le_sum (fun e' _ => Finset.sum_nonneg fun k' _ => hA_nn e' k')
          (Finset.mem_univ e))
    have h2A : 2 * A e k ≤ M :=
      le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hMul : dt * A e k ≤ M⁻¹ * (M / 2) :=
      mul_le_mul hdtLe (by linarith) (hA_nn e k) (inv_nonneg.mpr hM_pos.le)
    have hEq : M⁻¹ * (M / 2) = 1 / 2 := by field_simp [hM_pos.ne']
    have hLhs : dt * (w k * JEdge e k / min (boundaryNodeWeight w (edgeNode P e k).1
        (edgeNode P e k).2 * jac (edgeNode P e k).1 (edgeNode P e k).2) (wJacPlus e k)) *
        max (max |sLEdge e k| |sREdge e k|) (max lamStar (lamStarPlus e)) = dt * A e k := by
      dsimp only [A]; ring
    rw [hLhs]; linarith
  have hcflB : dgsemCFL_BOfSpeeds w jac metricXi metricEta JEdge nEdge U uPlus
      sLEdge sREdge dt := by
    rw [dgsemCFL_BOfSpeeds_def]; intro i j
    have hBle : B i j ≤ ∑ i' : Fin (P + 1), ∑ j' : Fin (P + 1), max (B i' j') 0 :=
      le_trans (le_max_left _ 0)
        (le_trans (Finset.single_le_sum (fun j' _ => le_max_right _ 0) (Finset.mem_univ j))
          (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => le_max_right _ 0)
            (Finset.mem_univ i)))
    have hBM : B i j ≤ M := le_trans hBle (le_trans (le_max_right _ _) (le_max_right _ _))
    have h1 : dt * B i j ≤ dt * M := mul_le_mul_of_nonneg_left hBM hdt.le
    have h2 : dt * M ≤ M⁻¹ * M := mul_le_mul_of_nonneg_right hdtLe hM_pos.le
    rw [inv_mul_cancel₀ hM_pos.ne'] at h2
    exact le_trans h1 h2
  have hDisc : dgsemFullyDiscrete w jac hVol dVolMinus dVolPlus
      (fun uMinus _ n => physFluxDot uMinus n)
      (fun uM uP n => dHLLCMinusOfSpeeds uM uP n (sL uM uP n) (sR uM uP n))
      metricXi metricEta JEdge nEdge dt U
      (dgsemEulerUpdate w jac hVol dVolMinus dVolPlus (fun uMinus _ n => physFluxDot uMinus n)
        (fun uM uP n => dHLLCMinusOfSpeeds uM uP n (sL uM uP n) (sR uM uP n))
        metricXi metricEta JEdge nEdge dt U uPlus) uPlus :=
    (dgsemFullyDiscrete_iff_eq_eulerUpdate
      (fun i j => (mul_pos (mul_pos (hw i) (hw j)) (hjac i j)).ne')
      hVol dVolMinus dVolPlus (fun uMinus _ n => physFluxDot uMinus n)
      (fun uM uP n => dHLLCMinusOfSpeeds uM uP n (sL uM uP n) (sR uM uP n))
      metricXi metricEta JEdge nEdge hdt.ne' U _ uPlus).mpr rfl
  have hMain := thm_dgsem_fullyDiscrete_purePhase hP hw hjac hSBP hVol dVolMinus dVolPlus
    cMinus cPlus metricXi metricEta JEdge nEdge hJEdge hLink hMet20 wJacPlus hwJacPlus
    hCv hΓ₀ hpi₀ hConsVol hStruct hEOSVol hdt U _ uPlus hU huPlus uStar lamStar lamStarPlus
    huStar hPseudo hMid sLEdge sREdge
    (fun uM uP n => dHLLCMinusOfSpeeds uM uP n (sL uM uP n) (sR uM uP n))
    (fun _ _ => rfl) hStar hcflA hcflB hDisc
  exact ⟨hcflA, hcflB, hMain⟩

/-! ### 3. Repaired Multicomponent Theorem 3 under Uniform Internal-Energy Margin -/

private lemma convex_sum_internalEnergy_dgsem {P d : ℕ} {M : ℝ}
    {wInt : Fin (P + 1) → Fin (P + 1) → ℝ}
    {w₁ w₂ w₃ w₄ w₅ : QuadEdge → Fin (P + 1) → ℝ}
    {U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ}
    {V₁ V₂ V₃ V₄ V₅ : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ}
    (hwInt : ∀ i j, 0 ≤ wInt i j)
    (hwE : ∀ e k, 0 ≤ w₁ e k ∧ 0 ≤ w₂ e k ∧ 0 ≤ w₃ e k ∧ 0 ≤ w₄ e k ∧ 0 ≤ w₅ e k)
    (hSum : (∑ i, ∑ j, wInt i j) +
      ∑ e, ∑ k, (w₁ e k + w₂ e k + w₃ e k + w₄ e k + w₅ e k) = 1)
    (hU : ∀ i j, 0 < density (U i j) ∧ M < internalEnergyDensity (U i j))
    (hV : ∀ e k,
      (0 < density (V₁ e k) ∧ M < internalEnergyDensity (V₁ e k)) ∧
      (0 < density (V₂ e k) ∧ M < internalEnergyDensity (V₂ e k)) ∧
      (0 < density (V₃ e k) ∧ M < internalEnergyDensity (V₃ e k)) ∧
      (0 < density (V₄ e k) ∧ M < internalEnergyDensity (V₄ e k)) ∧
      (0 < density (V₅ e k) ∧ M < internalEnergyDensity (V₅ e k))) :
    let uC := (∑ i, ∑ j, wInt i j • U i j) +
      ∑ e, ∑ k, (w₁ e k • V₁ e k + w₂ e k • V₂ e k + w₃ e k • V₃ e k +
        w₄ e k • V₄ e k + w₅ e k • V₅ e k)
    0 < density uC ∧ M < internalEnergyDensity uC := by
  have hConv : Convex ℝ {u : Fin (d + 4) → ℝ | 0 < density u ∧ M < internalEnergyDensity u} := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    have hρ : 0 < density (a • u₁ + b • u₂) := by
      rw [density_add, density_smul, density_smul]
      rcases ha.eq_or_lt with rfl | ha'
      · have : b = 1 := by linarith
        subst this; linarith [hu₂.1]
      · nlinarith [hu₁.1, hu₂.1]
    have hconc := (concaveOn_internalEnergyDensity d).2 hu₁.1 hu₂.1 ha hb hab
    simp only [smul_eq_mul] at hconc
    have hlt : M < a * internalEnergyDensity u₁ + b * internalEnergyDensity u₂ := by
      rcases ha.eq_or_lt with rfl | ha'
      · have : b = 1 := by linarith
        subst this; linarith [hu₂.2]
      · linarith [mul_lt_mul_of_pos_left hu₁.2 ha', mul_le_mul_of_nonneg_left hu₂.2.le hb,
          show a * M + b * M = M by linear_combination M * hab]
    exact ⟨hρ, lt_of_lt_of_le hlt hconc⟩
  exact convex_sum_mem_dgsem hConv hwInt hwE hSum hU hV

/-- Repaired multicomponent Theorem 3 (`th:properties_discr_DGSEM`, `main.tex:1550–1577`):
companion to the counterexample `not_dgsem_cellAverage_admissible_multicomp`. Under uniform EOS
bounds `0 < mΓ ≤ Γ ≤ MΓ`, `0 ≤ mPi ≤ Π ≤ MPi` and the sharp uniform internal-energy margin
`MPi / (mΓ + 1) < ρe` on all nodal states, exterior traces, boundary HLLC star states, and Rusanov
mid-states (with `0 < ρ` on Rusanov mid-states), together with CFL conditions (67a)–(67b), the
updated cell average lies in `Ω_GM` (`Admissible (cellAverage w jac Unext)`) and satisfies the full
discrete maximum principles on `Γ` and `Π` (`main.tex:1575`). -/
theorem thm_dgsem_fullyDiscrete_of_upper_pInf {P d : ℕ} (hP : 1 ≤ P)
    {w : Fin (P + 1) → ℝ} {jac : Fin (P + 1) → Fin (P + 1) → ℝ}
    (hw : ∀ i : Fin (P + 1), 0 < w i) (hjac : ∀ i j : Fin (P + 1), 0 < jac i j)
    (hSBP : ∀ k l : Fin (P + 1), w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
      (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) - (if k = 0 ∧ l = 0 then 1 else 0))
    (hVol : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Fin (d + 4) → ℝ)
    (cMinus cPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Matrix (Fin (d + 4)) (Fin (d + 4)) ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → Fin d → ℝ)
    (JEdge : QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → Fin d → ℝ)
    (hJEdge : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 ≤ JEdge e k)
    (hLink : EdgeMetricLink metricXi metricEta JEdge nEdge)
    (hMet20 : ∀ i j : Fin (P + 1), ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    (wJacPlus : QuadEdge → Fin (P + 1) → ℝ)
    (hwJacPlus : ∀ e : QuadEdge, ∀ k : Fin (P + 1), 0 < wJacPlus e k)
    (hConsVol : ConsistentFluctuations (admissibleSet d) hVol dCPMinus dCPPlus)
    (hStruct : StructuralMatrixCondition (admissibleSet d) dCPMinus dCPPlus cMinus cPlus)
    (hYVol : ∀ uL uR : Fin (d + 4) → ℝ, ∀ n : Fin d → ℝ,
      gammaParam (hVol uL uR n) = 0 ∧ piParam (hVol uL uR n) = 0)
    {dt mΓ MΓ mPi MPi : ℝ} (hdt : 0 < dt) (hmΓ : 0 < mΓ) (hmPi : 0 ≤ mPi)
    (U Unext : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)
    (uPlus : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ)
    (hU : ∀ i j : Fin (P + 1), Admissible (U i j))
    (huPlus : ∀ e : QuadEdge, ∀ k : Fin (P + 1), Admissible (uPlus e k))
    (hNodeBnd : ∀ i j : Fin (P + 1),
      mΓ ≤ gammaParam (U i j) ∧ gammaParam (U i j) ≤ MΓ ∧
      mPi ≤ piParam (U i j) ∧ piParam (U i j) ≤ MPi ∧
      MPi / (mΓ + 1) < internalEnergyDensity (U i j))
    (hEdgeBnd : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      mΓ ≤ gammaParam (uPlus e k) ∧ gammaParam (uPlus e k) ≤ MΓ ∧
      mPi ≤ piParam (uPlus e k) ∧ piParam (uPlus e k) ≤ MPi ∧
      MPi / (mΓ + 1) < internalEnergyDensity (uPlus e k))
    (uStar : Fin (d + 4) → ℝ) (lamStar : ℝ) (lamStarPlus : QuadEdge → ℝ)
    (hPseudo : IsPseudoEquilibrium w JEdge nEdge U uStar lamStar)
    (hStarEnergy : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      let uM := edgeState P U e k; let uP := uPlus e k; let n := nEdge e k
      let sL := hllcWaveSpeedLeft uM uP n; let sR := hllcWaveSpeedRight uM uP n
      MPi / (mΓ + 1) < internalEnergyDensity (hllcStarStateLeft uM uP n sL sR) ∧
      MPi / (mΓ + 1) < internalEnergyDensity (hllcStarStateRight uM uP n sL sR))
    (hMid : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      let uMid := rusanovMidState lamStar uStar (edgeState P U e k) (nEdge e k)
      0 < density uMid ∧ MPi / (mΓ + 1) < internalEnergyDensity uMid)
    (hcflA : dgsemCFL_A w jac JEdge nEdge U uPlus wJacPlus lamStar lamStarPlus dt)
    (hcflB : dgsemCFL_B w jac metricXi metricEta JEdge nEdge U uPlus dt)
    (hDisc : dgsemFullyDiscrete w jac hVol dCPMinus dCPPlus
      (fun uMinus _ n => physFluxDot uMinus n) dHLLCMinus metricXi metricEta JEdge nEdge
      dt U Unext uPlus) :
    let stencil : ((Fin (d + 4) → ℝ) → ℝ) → Finset ℝ := fun Y =>
      Finset.univ.image (fun ij : Fin (P + 1) × Fin (P + 1) => Y (U ij.1 ij.2)) ∪
      Finset.univ.image (fun ek : QuadEdge × Fin (P + 1) => Y (uPlus ek.1 ek.2))
    let hne : ∀ Y, (stencil Y).Nonempty := fun Y =>
      ⟨Y (U 0 0), Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (0, 0)))⟩
    Admissible (cellAverage w jac Unext) ∧
    ((stencil gammaParam).min' (hne gammaParam) ≤ gammaParam (cellAverage w jac Unext) ∧
      gammaParam (cellAverage w jac Unext) ≤ (stencil gammaParam).max' (hne gammaParam)) ∧
    ((stencil piParam).min' (hne piParam) ≤ piParam (cellAverage w jac Unext) ∧
      piParam (cellAverage w jac Unext) ≤ (stencil piParam).max' (hne piParam)) := by
  intro stencil hne
  have hVolPos : 0 < elementVolume w jac := elementVolume_pos hw hjac
  have hVolNe : elementVolume w jac ≠ 0 := hVolPos.ne'
  have hEOS := dgsem_eos_convexComb_and_max_principle hw hjac metricXi metricEta JEdge nEdge
    hJEdge hMet20 hVol (fun uMinus _ n => physFluxDot uMinus n) hYVol
    (fun u _ n => ⟨gammaParam_physFluxDot u n, piParam_physFluxDot u n⟩)
    hdt U Unext uPlus hU huPlus hcflB hDisc
  have hΓBounds := dgsem_eos_bounds_of_nodal_and_edge_bounds hw hjac metricXi metricEta JEdge nEdge
    hJEdge hMet20 hVol (fun uMinus _ n => physFluxDot uMinus n) hYVol
    (fun u _ n => ⟨gammaParam_physFluxDot u n, piParam_physFluxDot u n⟩)
    hdt U Unext uPlus hU huPlus
    (fun i j => ⟨(hNodeBnd i j).1, (hNodeBnd i j).2.1, (hNodeBnd i j).2.2.1,
      (hNodeBnd i j).2.2.2.1⟩)
    (fun e k => ⟨(hEdgeBnd e k).1, (hEdgeBnd e k).2.1, (hEdgeBnd e k).2.2.1,
      (hEdgeBnd e k).2.2.2.1⟩)
    hcflB hDisc
  have hConserv := dgsem_cellAverage_conserv_decomp hP hw hjac hSBP hVol dCPMinus dCPPlus
    cMinus cPlus metricXi metricEta JEdge nEdge hLink hMet20 hConsVol hStruct hdt.ne'
    U Unext uPlus (fun i j => mem_admissibleSet_iff.mpr (hU i j)) uStar lamStar hPseudo hDisc
  dsimp only at hConserv
  have hBndComb : ∀ e : QuadEdge, ∀ k : Fin (P + 1),
      let uM := edgeState P U e k
      let sL := hllcWaveSpeedLeft uM (uPlus e k) (nEdge e k)
      let sR := hllcWaveSpeedRight uM (uPlus e k) (nEdge e k)
      ∃ α₁ α₂ α₃ α₄ α₅ : ℝ, 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ 0 ≤ α₃ ∧ 0 ≤ α₄ ∧ 0 ≤ α₅ ∧
        α₁ + α₂ + α₃ + α₄ + α₅ = 1 ∧
        dgsemBoundaryUpdateState w jac JEdge nEdge dt U uPlus uStar lamStar e k =
          α₁ • uM + α₂ • hllcStarStateLeft uM (uPlus e k) (nEdge e k) sL sR +
          α₃ • hllcStarStateRight uM (uPlus e k) (nEdge e k) sL sR +
          α₄ • uPlus e k + α₅ • rusanovMidState lamStar uStar uM (nEdge e k) := fun e k => by
    have huM : Admissible (edgeState P U e k) := by rw [edgeState_apply]; exact hU _ _
    exact dgsemBoundaryUpdateState_eq_convexComb hw hjac JEdge nEdge hJEdge hdt.le U uPlus
      wJacPlus hwJacPlus uStar
      ((IsPseudoEquilibrium_def w JEdge nEdge U uStar lamStar).mp hPseudo).1
      lamStarPlus hcflA e k huM (huPlus e k)
  choose α₁ α₂ α₃ α₄ α₅ hα₁ hα₂ hα₃ hα₄ hα₅ hαSum hBndEq using hBndComb
  let wInt : Fin (P + 1) → Fin (P + 1) → ℝ := fun i j =>
    if 0 < i.1 ∧ i.1 < P ∧ 0 < j.1 ∧ j.1 < P then w i * w j * jac i j / elementVolume w jac else 0
  let wb : QuadEdge → Fin (P + 1) → ℝ := fun e k =>
    boundaryNodeWeight w (edgeNode P e k).1 (edgeNode P e k).2 *
      jac (edgeNode P e k).1 (edgeNode P e k).2 / elementVolume w jac
  have hwb_nn : ∀ e k, 0 ≤ wb e k := fun e k => by
    dsimp only [wb]; refine div_nonneg (mul_nonneg ?_ (hjac _ _).le) hVolPos.le
    rw [boundaryNodeWeight_apply]; split_ifs
    · exact (half_pos (mul_pos (hw _) (hw _))).le
    · exact (mul_pos (hw _) (hw _)).le
    · exact le_rfl
  have hwInt_nn : ∀ i j, 0 ≤ wInt i j := fun i j => by
    dsimp only [wInt]; split_ifs
    · exact div_nonneg (mul_nonneg (mul_nonneg (hw i).le (hw j).le) (hjac i j).le) hVolPos.le
    · exact le_rfl
  have hSum1 := cellAverage_boundary_decomp hP w jac (fun _ _ => (1 : ℝ))
  rw [cellAverage_const hVolNe (1 : ℝ)] at hSum1
  simp only [smul_eq_mul, edgeState_apply, mul_one] at hSum1
  have hTotalSum : (∑ i, ∑ j, wInt i j) + ∑ e, ∑ k,
      (wb e k * α₁ e k + wb e k * α₂ e k + wb e k * α₃ e k + wb e k * α₄ e k + wb e k * α₅ e k) =
      1 := by
    have hE : ∀ e k, wb e k * α₁ e k + wb e k * α₂ e k + wb e k * α₃ e k +
        wb e k * α₄ e k + wb e k * α₅ e k = wb e k := fun e k => by
      have hs := hαSum e k; linear_combination wb e k * hs
    simp_rw [hE]; exact hSum1.symm
  let V₂ : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ := fun e k =>
    hllcStarStateLeft (edgeState P U e k) (uPlus e k) (nEdge e k)
      (hllcWaveSpeedLeft (edgeState P U e k) (uPlus e k) (nEdge e k))
      (hllcWaveSpeedRight (edgeState P U e k) (uPlus e k) (nEdge e k))
  let V₃ : QuadEdge → Fin (P + 1) → Fin (d + 4) → ℝ := fun e k =>
    hllcStarStateRight (edgeState P U e k) (uPlus e k) (nEdge e k)
      (hllcWaveSpeedLeft (edgeState P U e k) (uPlus e k) (nEdge e k))
      (hllcWaveSpeedRight (edgeState P U e k) (uPlus e k) (nEdge e k))
  let uC : Fin (d + 4) → ℝ := (∑ i, ∑ j, wInt i j • U i j) + ∑ e, ∑ k,
    ((wb e k * α₁ e k) • edgeState P U e k + (wb e k * α₂ e k) • V₂ e k +
      (wb e k * α₃ e k) • V₃ e k + (wb e k * α₄ e k) • uPlus e k +
      (wb e k * α₅ e k) • rusanovMidState lamStar uStar (edgeState P U e k) (nEdge e k))
  have huCEq : uC = (∑ i, ∑ j, wInt i j • U i j) + ∑ e, ∑ k, wb e k •
      dgsemBoundaryUpdateState w jac JEdge nEdge dt U uPlus uStar lamStar e k := by
    dsimp only [uC, V₂, V₃]; congr 1
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hBndEq e k]; simp only [smul_add, smul_smul]
  have hLin : ∀ (Y : (Fin (d + 4) → ℝ) → ℝ),
      (∀ u v, Y (u + v) = Y u + Y v) → (∀ c u, Y (c • u) = c * Y u) →
      Y uC = (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
          if 0 < i.1 ∧ i.1 < P ∧ 0 < j.1 ∧ j.1 < P then
            w i * w j * jac i j / elementVolume w jac * Y (U i j) else 0) +
        ∑ e : QuadEdge, ∑ k : Fin (P + 1), wb e k *
          Y (dgsemBoundaryUpdateState w jac JEdge nEdge dt U uPlus uStar lamStar e k) := by
    intro Y hYa hYs
    have hYsum : ∀ {ι : Type} (s : Finset ι) (f : ι → Fin (d + 4) → ℝ),
        Y (∑ x ∈ s, f x) = ∑ x ∈ s, Y (f x) := fun s f => by
      induction s using Finset.cons_induction with
      | empty => simpa using hYs 0 0
      | cons a s _ ih => rw [Finset.sum_cons, hYa, ih, Finset.sum_cons]
    rw [huCEq, hYa, hYsum, hYsum]; congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hYsum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [hYs]; dsimp only [wInt]; split_ifs <;> simp
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [hYsum]; exact Finset.sum_congr rfl fun k _ => hYs _ _
  have hDensEq : density (cellAverage w jac Unext) = density uC := by
    rw [hConserv.1, hLin density density_add density_smul]
  have hMomEq : ∀ dir : Fin d, momentum (cellAverage w jac Unext) dir = momentum uC dir :=
    fun dir => by
      rw [hConserv.2.1 dir, hLin (fun u => momentum u dir)
        (fun u v => momentum_add u v dir) (fun c u => momentum_smul c u dir)]
  have hEnEq : totalEnergy (cellAverage w jac Unext) = totalEnergy uC := by
    rw [hConserv.2.2, hLin totalEnergy totalEnergy_add totalEnergy_smul]
  have hIntEq : internalEnergyDensity (cellAverage w jac Unext) = internalEnergyDensity uC := by
    rw [internalEnergyDensity_def, internalEnergyDensity_def, hEnEq, hDensEq]
    congr 2; exact Finset.sum_congr rfl fun dir _ => by rw [hMomEq dir]
  have hCombProps : 0 < density uC ∧ MPi / (mΓ + 1) < internalEnergyDensity uC := by
    refine convex_sum_internalEnergy_dgsem hwInt_nn
      (fun e k => ⟨mul_nonneg (hwb_nn e k) (hα₁ e k), mul_nonneg (hwb_nn e k) (hα₂ e k),
        mul_nonneg (hwb_nn e k) (hα₃ e k), mul_nonneg (hwb_nn e k) (hα₄ e k),
        mul_nonneg (hwb_nn e k) (hα₅ e k)⟩)
      hTotalSum (fun i j => ⟨(hU i j).density_pos, (hNodeBnd i j).2.2.2.2⟩) (fun e k => ?_)
    have huM : Admissible (edgeState P U e k) := by rw [edgeState_apply]; exact hU _ _
    have hint := hllcStarSpeed_interlacing huM (huPlus e k) (nEdge e k)
    have hρL : 0 < density (V₂ e k) := density_hllcStarStateLeft_pos huM.density_pos (nEdge e k)
      (by linarith [hllcWaveSpeedLeft_le_minWaveSpeed huM (huPlus e k) (nEdge e k),
        huM.soundSpeed_pos]) hint.1
    have hρR : 0 < density (V₃ e k) := density_hllcStarStateRight_pos (huPlus e k).density_pos
      (nEdge e k)
      (by linarith [maxWaveSpeed_le_hllcWaveSpeedRight huM (huPlus e k) (nEdge e k),
        (huPlus e k).soundSpeed_pos]) hint.2
    exact ⟨⟨huM.density_pos, by rw [edgeState_apply]; exact (hNodeBnd _ _).2.2.2.2⟩,
      ⟨hρL, (hStarEnergy e k).1⟩, ⟨hρR, (hStarEnergy e k).2⟩,
      ⟨(huPlus e k).density_pos, (hEdgeBnd e k).2.2.2.2⟩, hMid e k⟩
  have hpInfLe : pInf (cellAverage w jac Unext) ≤ MPi / (mΓ + 1) := by
    rw [pInf_def, pInfOfParams_def]
    exact div_le_div₀ (le_trans hmPi (le_trans hΓBounds.2.2.1 hΓBounds.2.2.2))
      hΓBounds.2.2.2 (by linarith) (by linarith [hΓBounds.1])
  refine ⟨admissible_iff.mpr ⟨hDensEq.symm ▸ hCombProps.1,
    lt_of_le_of_lt hpInfLe (hIntEq.symm ▸ hCombProps.2),
    lt_of_lt_of_le hmΓ hΓBounds.1, le_trans hmPi hΓBounds.2.2.1⟩, hEOS.2.2.2.2.2.1,
    hEOS.2.2.2.2.2.2⟩

/-! ### 4. Shu–Osher 3-Stage SSP-RK3 Time Integration (`main.tex:1535`) -/

/-- Shu–Osher 3-stage strong-stability-preserving Runge–Kutta step (`main.tex:1535`):
`U^(1) = F(U^n)`, `U^(2) = (3/4) U^n + (1/4) F(U^(1))`, `U^{n+1} = (1/3) U^n + (2/3) F(U^(2))`. -/
def sspRK3Step {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → E) (u : E) : E :=
  let u1 := F u
  let u2 := (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • F u1
  (1 / 3 : ℝ) • u + (2 / 3 : ℝ) • F u2

lemma sspRK3Step_def {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → E) :
    sspRK3Step F = fun u =>
      (1 / 3 : ℝ) • u + (2 / 3 : ℝ) • F ((3 / 4 : ℝ) • u + (1 / 4 : ℝ) • F (F u)) := by
  rfl

@[simp]
lemma sspRK3Step_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → E) (u : E) :
    sspRK3Step F u =
      (1 / 3 : ℝ) • u + (2 / 3 : ℝ) • F ((3 / 4 : ℝ) • u + (1 / 4 : ℝ) • F (F u)) := by
  rfl

/-- Any convex invariant set `S` of a forward-Euler step `F` is preserved by the Shu–Osher 3-stage
SSP-RK3 step `sspRK3Step F` (`main.tex:1535`). -/
theorem sspRK3_preserves_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {F : E → E} (hF : ∀ u ∈ S, F u ∈ S)
    {u : E} (hu : u ∈ S) : sspRK3Step F u ∈ S := by
  rw [sspRK3Step_apply]
  have hu1 : F u ∈ S := hF u hu
  have hu2 : (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • F (F u) ∈ S :=
    hS hu (hF (F u) hu1) (by norm_num) (by norm_num) (by norm_num)
  exact hS hu (hF _ hu2) (by norm_num) (by norm_num) (by norm_num)

private lemma cellAverage_linear_comb {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (a b : ℝ)
    (U V : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ) :
    cellAverage w jac (a • U + b • V) = a • cellAverage w jac U + b • cellAverage w jac V := by
  rw [cellAverage_apply, cellAverage_apply, cellAverage_apply, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_smul]
  rw [mul_comm a, mul_comm b]

/-- Specialization of Shu–Osher SSP-RK3 preservation (`main.tex:1535`) to pure-phase cell-average
admissibility and specific entropy lower bounds: if a forward-Euler (+ limiter) stage `F` preserves
`{U | ⟨U⟩_κ ∈ purePhaseSet d Γ₀ pi₀ ∧ s₀ ≤ s(⟨U⟩_κ)}`, then `sspRK3Step F` preserves the same
admissibility and specific entropy lower bound. -/
theorem sspRK3_preserves_purePhase_entropy {P d : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) {Cv Γ₀ pi₀ s₀ : ℝ}
    (hCv : 0 < Cv) (hΓ₀ : 0 < Γ₀) (hpi₀ : 0 ≤ pi₀)
    {F : (Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ) →
      (Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ)}
    (hF : ∀ U, cellAverage w jac U ∈ purePhaseSet d Γ₀ pi₀ →
      s₀ ≤ specificEntropyState Cv (cellAverage w jac U) →
      cellAverage w jac (F U) ∈ purePhaseSet d Γ₀ pi₀ ∧
        s₀ ≤ specificEntropyState Cv (cellAverage w jac (F U)))
    {U : Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ}
    (hU : cellAverage w jac U ∈ purePhaseSet d Γ₀ pi₀)
    (hEnt : s₀ ≤ specificEntropyState Cv (cellAverage w jac U)) :
    cellAverage w jac (sspRK3Step F U) ∈ purePhaseSet d Γ₀ pi₀ ∧
      s₀ ≤ specificEntropyState Cv (cellAverage w jac (sspRK3Step F U)) := by
  let S : Set (Fin (P + 1) → Fin (P + 1) → Fin (d + 4) → ℝ) :=
    {V | cellAverage w jac V ∈ purePhaseSet d Γ₀ pi₀ ∧
      s₀ ≤ specificEntropyState Cv (cellAverage w jac V)}
  have hS : Convex ℝ S := fun U₁ hU₁ U₂ hU₂ a b ha hb hab => by
    change cellAverage w jac (a • U₁ + b • U₂) ∈ purePhaseSet d Γ₀ pi₀ ∧
      s₀ ≤ specificEntropyState Cv (cellAverage w jac (a • U₁ + b • U₂))
    rw [cellAverage_linear_comb]
    exact convex_specificEntropy_superlevel hCv hΓ₀ hpi₀ hU₁ hU₂ ha hb hab
  exact sspRK3_preserves_convex hS (fun V hV => hF V hV.1 hV.2) ⟨hU, hEnt⟩

/-! ### 5. Joint Non-Vacuity Witness for Theorem 3 (`P = 2`, `d = 2`) -/

/-- Unconditional non-degenerate `P = 2`, `d = 2` joint-hypothesis witness for Theorem 3
(`th:properties_discr_DGSEM`, `main.tex:1550–1577`) on `[0, 1]^2` with real GLL weights
`gllRefWeights 2`, GLL differentiation matrix `gllDiffMatrix 2`, nonzero velocity `![1, 2]`,
stiffened-gas parameter `Π₀ = 1 > 0`, and non-constant admissible pure-phase states
`U 0 0 ≠ U 2 0`. -/
theorem thm_dgsem_fullyDiscrete_purePhase_witness :
    let w : Fin 3 → ℝ := NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights 2
    let jac : Fin 3 → Fin 3 → ℝ := fun _ _ => (1 / 4 : ℝ)
    let metricXi : Fin 3 → Fin 3 → Fin 2 → ℝ := fun _ _ => ![(1 / 2 : ℝ), 0]
    let metricEta : Fin 3 → Fin 3 → Fin 2 → ℝ := fun _ _ => ![0, (1 / 2 : ℝ)]
    let JEdge : QuadEdge → Fin 3 → ℝ := fun _ _ => (1 / 2 : ℝ)
    let nEdge : QuadEdge → Fin 3 → Fin 2 → ℝ := fun e _ => match e with
      | .xiNeg => ![-1, 0] | .xiPos => ![1, 0] | .etaNeg => ![0, -1] | .etaPos => ![0, 1]
    let wJacPlus : QuadEdge → Fin 3 → ℝ := fun _ _ => (1 / 8 : ℝ)
    let lamStarPlus : QuadEdge → ℝ := fun _ => (1 : ℝ)
    let U : Fin 3 → Fin 3 → Fin 6 → ℝ := fun i _ =>
      mkState (2 + gllRefNodes 2 i) ((2 + gllRefNodes 2 i) • ![1, 2]) 20 1 1
    let uPlus : QuadEdge → Fin 3 → Fin 6 → ℝ := fun _ k =>
      mkState (2 + gllRefNodes 2 k) ((2 + gllRefNodes 2 k) • ![1, 2]) 20 1 1
    let S_s : Finset ℝ :=
      Finset.univ.image (fun ij : Fin 3 × Fin 3 => specificEntropyState 1 (U ij.1 ij.2)) ∪
      Finset.univ.image (fun ek : QuadEdge × Fin 3 => specificEntropyState 1 (uPlus ek.1 ek.2))
    have hne : S_s.Nonempty :=
      ⟨specificEntropyState 1 (U 0 0),
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (0, 0)))⟩
    U 0 0 ≠ U 2 0 ∧ velocity (U 0 0) ≠ 0 ∧ 0 < piParam (U 0 0) ∧
    (∀ i j : Fin 3, U i j ∈ purePhaseSet 2 1 1) ∧
    (∀ e : QuadEdge, ∀ k : Fin 3, uPlus e k ∈ purePhaseSet 2 1 1) ∧
    ∃ (uStar : Fin 6 → ℝ) (lamStar dt : ℝ)
      (sL sR : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → ℝ),
      uStar ∈ purePhaseSet 2 1 1 ∧
      IsPseudoEquilibrium w JEdge nEdge U uStar lamStar ∧
      0 < dt ∧
      let dBndMinus := fun uM uP n => dHLLCMinusOfSpeeds uM uP n (sL uM uP n) (sR uM uP n)
      let Unext := dgsemEulerUpdate w jac hCP dCPMinus dCPPlus
        (fun uMinus _ n => physFluxDot uMinus n) dBndMinus metricXi metricEta JEdge nEdge
        dt U uPlus
      let sLEdge := fun e k => sL (edgeState 2 U e k) (uPlus e k) (nEdge e k)
      let sREdge := fun e k => sR (edgeState 2 U e k) (uPlus e k) (nEdge e k)
      dgsemCFL_AOfSpeeds w jac JEdge nEdge U uPlus wJacPlus lamStar lamStarPlus
        sLEdge sREdge dt ∧
      dgsemCFL_BOfSpeeds w jac metricXi metricEta JEdge nEdge U uPlus sLEdge sREdge dt ∧
      cellAverage w jac Unext ∈ purePhaseSet 2 1 1 ∧
      S_s.min' hne ≤ specificEntropyState 1 (cellAverage w jac Unext) ∧
      gammaParam (cellAverage w jac Unext) = 1 ∧
      piParam (cellAverage w jac Unext) = 1 := by
  intro w jac metricXi metricEta JEdge nEdge wJacPlus lamStarPlus U uPlus S_s hne
  have hwPos : ∀ i : Fin 3, 0 < w i :=
    NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights_pos (by omega : 1 ≤ 2)
  have hSBP := gllSBP (by omega : 1 ≤ 2)
  have hLink : EdgeMetricLink metricXi metricEta JEdge nEdge := by
    rw [EdgeMetricLink_iff]; refine ⟨fun j => ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩ <;>
      ext dir <;> fin_cases dir <;> simp [metricXi, metricEta, JEdge, nEdge]
  have hMet20 : ∀ i j : Fin 3, ∑ k : Fin 3,
      (gllDiffMatrix 2 i k • metricXi k j + gllDiffMatrix 2 j k • metricEta i k) = 0 :=
    fun i j => by rw [Finset.sum_add_distrib, ← Finset.sum_smul, sum_gllDiffMatrix_row, zero_smul,
      zero_add, ← Finset.sum_smul, sum_gllDiffMatrix_row, zero_smul]
  have hnUnit : ∀ e : QuadEdge, ∀ k : Fin 3, nEdge e k ⬝ᵥ nEdge e k = 1 := fun e k => by
    cases e <;> simp [nEdge, dotProduct, Fin.sum_univ_two]
  have hS : 0 < ∑ e : QuadEdge, ∑ k : Fin 3, w k * JEdge e k :=
    Finset.sum_pos (fun e _ => Finset.sum_pos (fun k _ => mul_pos (hwPos k) (by norm_num))
      Finset.univ_nonempty) ⟨QuadEdge.xiNeg, Finset.mem_univ QuadEdge.xiNeg⟩
  have hStatePure : ∀ i : Fin 3,
      mkState (2 + gllRefNodes 2 i) ((2 + gllRefNodes 2 i) • ![1, 2]) 20 1 1 ∈
        purePhaseSet 2 1 1 := by
    intro i
    have hMem := gllRefNodes_mem_Icc 2 i
    have hρPos : 0 < 2 + gllRefNodes 2 i := by linarith [hMem.1]
    have hInt : internalEnergyDensity
        (mkState (2 + gllRefNodes 2 i) ((2 + gllRefNodes 2 i) • ![1, 2]) 20 1 1) =
        20 - (5 / 2 : ℝ) * (2 + gllRefNodes 2 i) := by
      rw [internalEnergyDensity_def, Fin.sum_univ_two]
      simp only [density_mkState, momentum_mkState, totalEnergy_mkState, Pi.smul_apply,
        smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hρPos.ne']; ring
    refine (mem_purePhaseSet_iff).mpr ⟨admissible_iff.mpr ⟨by simp [hρPos], ?_,
      by simp, by simp⟩, by simp, by simp⟩
    rw [pInf_def, pInfOfParams_def, hInt]; simp; linarith [hMem.2]
  have hU : ∀ i j : Fin 3, U i j ∈ purePhaseSet 2 1 1 := fun i _ => hStatePure i
  have huPlus : ∀ e : QuadEdge, ∀ k : Fin 3, uPlus e k ∈ purePhaseSet 2 1 1 := fun _ k =>
    hStatePure k
  have hNonconst : U 0 0 ≠ U 2 0 := fun h => by
    have hd := congrArg density h
    have hLast : gllRefNodes 2 2 = 1 := gllRefNodes_last (P := 2) (by omega : 1 ≤ 2)
    simp only [U, density_mkState, gllRefNodes_zero, hLast] at hd; norm_num at hd
  have hv0 : velocity (U 0 0) ≠ 0 := fun h => by
    have h0 := congrFun h 0
    have hρ : density (U 0 0) ≠ 0 := (mem_purePhaseSet_iff.mp (hU 0 0)).1.density_ne_zero
    simp only [U, velocity_def, momentum_mkState, density_mkState, Pi.smul_apply, smul_eq_mul,
      Fin.isValue, Matrix.cons_val_zero, Pi.zero_apply] at h0 hρ
    rw [mul_div_cancel_left₀ _ hρ] at h0; norm_num at h0
  have hConsVol : ConsistentFluctuations (purePhaseSet 2 1 1) hCP dCPMinus dCPPlus :=
    fun u hu n => ⟨isConsistentFlux_hCP 2 n u (mem_admissibleSet_iff.mpr
      (mem_purePhaseSet_iff.mp hu).1), dCPMinus_self u n, dCPPlus_self u n⟩
  have hStruct : StructuralMatrixCondition (purePhaseSet 2 1 1) dCPMinus dCPPlus
      nonconsSplitMinus nonconsSplitPlus := by
    refine ⟨fun uM uP n => ⟨dCPMinus_eq_split uM uP n, dCPPlus_eq_split uM uP n⟩,
      fun uM uP n => ?_, fun u _ n => ?_⟩
    · simpa only [← nonconsSplitSum_def] using nonconsSplitSum_add_swap uM uP n
    · simpa only [← nonconsSplitSum_def] using nonconsSplitSum_self u n
  have hEOSVol : ∀ uL ∈ purePhaseSet 2 1 1, ∀ uR ∈ purePhaseSet 2 1 1, ∀ n : Fin 2 → ℝ,
      gammaParam (fluctTildeRed hCP dCPMinus dCPPlus uL uR n) =
        (velocity uL ⬝ᵥ n) * (gammaParam uR - gammaParam uL) ∧
      piParam (fluctTildeRed hCP dCPMinus dCPPlus uL uR n) =
        (velocity uL ⬝ᵥ n) * (piParam uR - piParam uL) := fun uL _ uR _ n => by
    refine ⟨?_, ?_⟩
    · rw [fluctTildeRed_def, gammaParam_sub, gammaParam_add, gammaParam_add, gammaParam_hCP,
        gammaParam_hCP, gammaParam_dCPMinus, gammaParam_dCPPlus, jump_def, jump_def]; ring
    · rw [fluctTildeRed_def, piParam_sub, piParam_add, piParam_add, piParam_hCP, piParam_hCP,
        piParam_dCPMinus, piParam_dCPPlus, jump_def, jump_def]; ring
  obtain ⟨uStar, lamStar, sL, sR, dtMax, huStar, hPseudo, hdtMax, hStep⟩ :=
    thm_dgsem_fullyDiscrete_purePhase_exists_params (by omega : 1 ≤ 2) hwPos
      (fun _ _ => by norm_num : ∀ i j : Fin 3, 0 < jac i j) hSBP hCP dCPMinus dCPPlus
      nonconsSplitMinus nonconsSplitPlus metricXi metricEta JEdge nEdge
      (fun _ _ => by norm_num) hS hLink hMet20 hnUnit wJacPlus (fun _ _ => by norm_num)
      lamStarPlus one_pos one_pos zero_le_one hConsVol hStruct hEOSVol U uPlus hU huPlus
  exact ⟨hNonconst, hv0, by simp [U], hU, huPlus, uStar, lamStar, dtMax, sL, sR,
    huStar, hPseudo, hdtMax, hStep dtMax hdtMax le_rfl⟩

end

end Papers.arxiv_2203_11184
