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

public import Papers.arxiv_2203_11184.Entropy
public import Papers.arxiv_2203_11184.HLLCSolver

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.2 & 5.3: Pure-Phase Entropy Convexity and HLLC Wave Speed Existence

Formalization of pure-phase convexity of mathematical entropy `η(u) = -ρ s(u)`, convexity of
specific entropy superlevel sets, directional differentiability of `η`, and Lemma 5.1 (HLLC
invariance relations and existence of entropy-satisfying wave speed estimates) from Abgrall, Rai,
Renac (`arXiv:2203.11184`).
-/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

open scoped Matrix

/-! ### Pure-Phase Set and Convexity of Mathematical Entropy -/

/-- Pure-phase admissible subset `{u ∈ Ω_GM | Γ(u) = Γ₀ ∧ Π(u) = Π₀}` with frozen EOS
parameters. -/
def purePhaseSet (d : ℕ) (Γ₀ pi₀ : ℝ) : Set (Fin (d + 4) → ℝ) :=
  {u ∈ admissibleSet d | gammaParam u = Γ₀ ∧ piParam u = pi₀}

lemma purePhaseSet_def (d : ℕ) (Γ₀ pi₀ : ℝ) :
    purePhaseSet d Γ₀ pi₀ = {u ∈ admissibleSet d | gammaParam u = Γ₀ ∧ piParam u = pi₀} := by
  rfl

@[simp]
lemma mem_purePhaseSet_iff {d : ℕ} {Γ₀ pi₀ : ℝ} {u : Fin (d + 4) → ℝ} :
    u ∈ purePhaseSet d Γ₀ pi₀ ↔ Admissible u ∧ gammaParam u = Γ₀ ∧ piParam u = pi₀ := by
  simp [purePhaseSet, mem_admissibleSet_iff]

/-- Every pure-phase slice `{u ∈ Ω_GM | Γ(u) = Γ₀ ∧ Π(u) = Π₀}` is convex (Section 2.2). -/
theorem convex_purePhaseSet {d : ℕ} {Γ₀ pi₀ : ℝ} (hΓ : 0 < Γ₀) (hPi : 0 ≤ pi₀) :
    Convex ℝ (purePhaseSet d Γ₀ pi₀) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rw [mem_purePhaseSet_iff] at hu₁ hu₂ ⊢
  rcases hu₁ with ⟨ha₁, hΓ₁, hPi₁⟩; rcases hu₂ with ⟨ha₂, hΓ₂, hPi₂⟩
  have hρ₁ := ha₁.density_pos; have hρ₂ := ha₂.density_pos
  have hρ : 0 < density (a • u₁ + b • u₂) := by
    rw [density_add, density_smul, density_smul]
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      subst this; linarith
    · nlinarith
  have hΓab : gammaParam (a • u₁ + b • u₂) = Γ₀ := by
    rw [gammaParam_add, gammaParam_smul, gammaParam_smul, hΓ₁, hΓ₂]; linear_combination Γ₀ * hab
  have hPiab : piParam (a • u₁ + b • u₂) = pi₀ := by
    rw [piParam_add, piParam_smul, piParam_smul, hPi₁, hPi₂]; linear_combination pi₀ * hab
  have hconc := (concaveOn_internalEnergyDensity d).2 hρ₁ hρ₂ ha hb hab
  simp only [smul_eq_mul] at hconc
  have hlt1 := ha₁.pInf_lt_internalEnergyDensity; have hlt2 := ha₂.pInf_lt_internalEnergyDensity
  rw [pInf_def, pInfOfParams_def, hΓ₁, hPi₁] at hlt1
  rw [pInf_def, pInfOfParams_def, hΓ₂, hPi₂] at hlt2
  have hcomb_lt : pi₀ / (Γ₀ + 1) < a * internalEnergyDensity u₁ + b * internalEnergyDensity u₂ := by
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      subst this; linarith
    · have h1 := mul_lt_mul_of_pos_left hlt1 ha'
      have h2 := mul_le_mul_of_nonneg_left hlt2.le hb
      linarith [show a * (pi₀ / (Γ₀ + 1)) + b * (pi₀ / (Γ₀ + 1)) = pi₀ / (Γ₀ + 1) by
        linear_combination (pi₀ / (Γ₀ + 1)) * hab]
  refine ⟨admissible_iff.mpr ⟨hρ, ?_, hΓab ▸ hΓ, hPiab ▸ hPi⟩, hΓab, hPiab⟩
  rw [pInf_def, pInfOfParams_def, hΓab, hPiab]; exact lt_of_lt_of_le hcomb_lt hconc

private lemma entropy_eq_purePhase {d : ℕ} {Cv Γ₀ pi₀ : ℝ} (hΓ : 0 < Γ₀) {u : Fin (d + 4) → ℝ}
    (hu : u ∈ purePhaseSet d Γ₀ pi₀) :
    entropy Cv u =
      Cv * (Γ₀⁻¹ * (density u * Real.log (density u)) +
        density u * Real.log (density u / (internalEnergyDensity u - pi₀ / (Γ₀ + 1))) +
        Real.log Γ₀ * density u) := by
  rw [mem_purePhaseSet_iff] at hu
  rcases hu with ⟨ha, hΓu, hPiu⟩
  have hρ := ha.density_pos
  have hΓ1 : Γ₀ + 1 ≠ 0 := by linarith
  have hy : 0 < internalEnergyDensity u - pi₀ / (Γ₀ + 1) := by
    have hlt := ha.pInf_lt_internalEnergyDensity
    rw [pInf_def, pInfOfParams_def, hΓu, hPiu] at hlt
    linarith
  have hpp : pressure u + pInf u = (internalEnergyDensity u - pi₀ / (Γ₀ + 1)) / Γ₀ := by
    rw [pressure_add_pInf_eq (hΓu ▸ hΓ.ne') (hΓu ▸ hΓ1), pInf_def, pInfOfParams_def, hΓu, hPiu]
  have hγ : gamma u = 1 + Γ₀⁻¹ := by rw [gamma_def, gammaOfGamma_def, hΓu]
  rw [entropy_def, specificEntropyState_eq_log_pressure ha, hpp, hγ,
    Real.log_div hy.ne' hΓ.ne', Real.log_div hρ.ne' hy.ne']
  ring

private lemma log_sum_ineq_two {ρ₁ ρ₂ y₁ y₂ a b : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 < a * y₁ + b * y₂) :
    (a * ρ₁ + b * ρ₂) * Real.log ((a * ρ₁ + b * ρ₂) / (a * y₁ + b * y₂)) ≤
      a * (ρ₁ * Real.log (ρ₁ / y₁)) + b * (ρ₂ * Real.log (ρ₂ / y₂)) := by
  set Y := a * y₁ + b * y₂
  have hw₁ : 0 ≤ a * y₁ / Y := div_nonneg (mul_nonneg ha hy₁.le) hy.le
  have hw₂ : 0 ≤ b * y₂ / Y := div_nonneg (mul_nonneg hb hy₂.le) hy.le
  have hw : a * y₁ / Y + b * y₂ / Y = 1 := by rw [← add_div, div_self hy.ne']
  have hconv := Real.convexOn_mul_log.2
    (show (ρ₁ / y₁) ∈ Set.Ici 0 from div_nonneg hρ₁ hy₁.le)
    (show (ρ₂ / y₂) ∈ Set.Ici 0 from div_nonneg hρ₂ hy₂.le) hw₁ hw₂ hw
  simp only [smul_eq_mul] at hconv
  have hcomb : a * y₁ / Y * (ρ₁ / y₁) + b * y₂ / Y * (ρ₂ / y₂) = (a * ρ₁ + b * ρ₂) / Y := by
    field_simp [hy₁.ne', hy₂.ne', hy.ne']
  rw [hcomb] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hy.le
  have hlhs : Y * ((a * ρ₁ + b * ρ₂) / Y * Real.log ((a * ρ₁ + b * ρ₂) / Y)) =
      (a * ρ₁ + b * ρ₂) * Real.log ((a * ρ₁ + b * ρ₂) / Y) := by field_simp [hy.ne']
  have hrhs : Y * (a * y₁ / Y * (ρ₁ / y₁ * Real.log (ρ₁ / y₁)) +
        b * y₂ / Y * (ρ₂ / y₂ * Real.log (ρ₂ / y₂))) =
      a * (ρ₁ * Real.log (ρ₁ / y₁)) + b * (ρ₂ * Real.log (ρ₂ / y₂)) := by
    field_simp [hy₁.ne', hy₂.ne', hy.ne']
  linarith [hmul, hlhs, hrhs]

/-- Mathematical entropy `η(u) = -ρ s(u)` is convex on every pure-phase slice
`{u ∈ Ω_GM | Γ(u) = Γ₀ ∧ Π(u) = Π₀}` (Section 2.2). -/
theorem convexOn_entropy_purePhase {d : ℕ} {Cv Γ₀ pi₀ : ℝ}
    (hCv : 0 < Cv) (hΓ : 0 < Γ₀) (hPi : 0 ≤ pi₀) :
    ConvexOn ℝ (purePhaseSet d Γ₀ pi₀) (entropy Cv) := by
  refine ⟨convex_purePhaseSet hΓ hPi, ?_⟩
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  have hu := convex_purePhaseSet hΓ hPi hu₁ hu₂ ha hb hab
  rw [entropy_eq_purePhase hΓ hu₁, entropy_eq_purePhase hΓ hu₂, entropy_eq_purePhase hΓ hu]
  rw [mem_purePhaseSet_iff] at hu₁ hu₂ hu
  rcases hu₁ with ⟨ha₁, hΓ₁, hPi₁⟩; rcases hu₂ with ⟨ha₂, hΓ₂, hPi₂⟩; rcases hu with ⟨haab, _, _⟩
  have hρ₁ := ha₁.density_pos; have hρ₂ := ha₂.density_pos; have hρ := haab.density_pos
  set pInf₀ := pi₀ / (Γ₀ + 1)
  have hy₁ : 0 < internalEnergyDensity u₁ - pInf₀ := by
    have := ha₁.pInf_lt_internalEnergyDensity; rw [pInf_def, pInfOfParams_def, hΓ₁,
      hPi₁] at this; linarith
  have hy₂ : 0 < internalEnergyDensity u₂ - pInf₀ := by
    have := ha₂.pInf_lt_internalEnergyDensity; rw [pInf_def, pInfOfParams_def, hΓ₂,
      hPi₂] at this; linarith
  have hconc := (concaveOn_internalEnergyDensity d).2 hρ₁ hρ₂ ha hb hab
  simp only [smul_eq_mul] at hconc
  have hy_comb : 0 < a * (internalEnergyDensity u₁ - pInf₀) +
    b * (internalEnergyDensity u₂ - pInf₀) := by
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      subst this; linarith
    · nlinarith
  have hy_le : a * (internalEnergyDensity u₁ - pInf₀) + b * (internalEnergyDensity u₂ - pInf₀) ≤
      internalEnergyDensity (a • u₁ + b • u₂) - pInf₀ := by
    linarith [show a * pInf₀ + b * pInf₀ = pInf₀ by linear_combination pInf₀ * hab]
  have hy : 0 < internalEnergyDensity (a • u₁ + b • u₂) - pInf₀ := lt_of_lt_of_le hy_comb hy_le
  have hρ_eq : density (a • u₁ + b • u₂) = a * density u₁ + b * density u₂ := by
    rw [density_add, density_smul, density_smul]
  have hterm1 : density (a • u₁ + b • u₂) * Real.log (density (a • u₁ + b • u₂)) ≤
      a * (density u₁ * Real.log (density u₁)) + b * (density u₂ * Real.log (density u₂)) := by
    simpa [hρ_eq, smul_eq_mul] using Real.convexOn_mul_log.2 hρ₁.le hρ₂.le ha hb hab
  have hterm2_mono : density (a • u₁ + b • u₂) *
        Real.log (density (a • u₁ + b • u₂) / (internalEnergyDensity (a • u₁ + b • u₂) - pInf₀)) ≤
      density (a • u₁ + b • u₂) * Real.log (density (a • u₁ + b • u₂) /
        (a * (internalEnergyDensity u₁ - pInf₀) + b * (internalEnergyDensity u₂ - pInf₀))) := by
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hρ hy) ?_) hρ.le
    exact div_le_div_of_nonneg_left hρ.le hy_comb hy_le
  have hterm2_jensen := log_sum_ineq_two hρ₁.le hρ₂.le hy₁ hy₂ ha hb hy_comb
  rw [← hρ_eq] at hterm2_jensen
  have hterm2 := le_trans hterm2_mono hterm2_jensen
  have hterm1_s := mul_le_mul_of_nonneg_left hterm1 (inv_nonneg.mpr hΓ.le)
  have hterm3 : Real.log Γ₀ * density (a • u₁ + b • u₂) =
      a * (Real.log Γ₀ * density u₁) + b * (Real.log Γ₀ * density u₂) := by rw [hρ_eq]; ring
  have hsum : Γ₀⁻¹ * (density (a • u₁ + b • u₂) * Real.log (density (a • u₁ + b • u₂))) +
        density (a • u₁ + b • u₂) * Real.log (density (a • u₁ + b • u₂) /
          (internalEnergyDensity (a • u₁ + b • u₂) - pInf₀)) +
        Real.log Γ₀ * density (a • u₁ + b • u₂) ≤
      a * (Γ₀⁻¹ * (density u₁ * Real.log (density u₁)) + density u₁ *
          Real.log (density u₁ / (internalEnergyDensity u₁ - pInf₀)) + Real.log Γ₀ * density u₁) +
      b * (Γ₀⁻¹ * (density u₂ * Real.log (density u₂)) + density u₂ *
          Real.log (density u₂ / (internalEnergyDensity u₂ - pInf₀)) +
            Real.log Γ₀ * density u₂) := by
    linarith [hterm1_s, hterm2, hterm3]
  have hCv_mul := mul_le_mul_of_nonneg_left hsum hCv.le
  simp only [smul_eq_mul]; linarith

private lemma le_specificEntropyState_iff {d : ℕ} {Cv Γ₀ pi₀ s₀ : ℝ}
    (hCv : 0 < Cv) (hΓ : 0 < Γ₀) {u : Fin (d + 4) → ℝ} (hu : u ∈ purePhaseSet d Γ₀ pi₀) :
    s₀ ≤ specificEntropyState Cv u ↔
      Γ₀ * Real.exp (s₀ / Cv) * (density u) ^ (1 + Γ₀⁻¹) ≤
        internalEnergyDensity u - pi₀ / (Γ₀ + 1) := by
  rw [mem_purePhaseSet_iff] at hu
  rcases hu with ⟨ha, hΓu, hPiu⟩
  have hρ := ha.density_pos
  have hΓ1 : Γ₀ + 1 ≠ 0 := by linarith
  have hy : 0 < internalEnergyDensity u - pi₀ / (Γ₀ + 1) := by
    have := ha.pInf_lt_internalEnergyDensity
    rw [pInf_def, pInfOfParams_def, hΓu, hPiu] at this; linarith
  have hpp : pressure u + pInf u = (internalEnergyDensity u - pi₀ / (Γ₀ + 1)) / Γ₀ := by
    rw [pressure_add_pInf_eq (hΓu ▸ hΓ.ne') (hΓu ▸ hΓ1), pInf_def, pInfOfParams_def, hΓu, hPiu]
  have hγ : gamma u = 1 + Γ₀⁻¹ := by rw [gamma_def, gammaOfGamma_def, hΓu]
  have hrpow : 0 < (density u) ^ (1 + Γ₀⁻¹) := Real.rpow_pos_of_pos hρ _
  have hs_eq : specificEntropyState Cv u =
      Cv * Real.log ((internalEnergyDensity u - pi₀ / (Γ₀ + 1)) /
        (Γ₀ * (density u) ^ (1 + Γ₀⁻¹))) := by
    rw [specificEntropyState_eq_log_pressure ha, hpp, hγ, Real.log_div hy.ne' hΓ.ne',
      Real.log_div hy.ne' (mul_pos hΓ hrpow).ne', Real.log_mul hΓ.ne' hrpow.ne',
      Real.log_rpow hρ]
    congr 1; ring
  rw [hs_eq]
  constructor
  · intro h
    have hdiv : s₀ / Cv ≤
        Real.log ((internalEnergyDensity u - pi₀ / (Γ₀ + 1)) /
          (Γ₀ * (density u) ^ (1 + Γ₀⁻¹))) := (div_le_iff₀ hCv).mpr (by linarith)
    have hexp := Real.exp_le_exp.mpr hdiv
    rw [Real.exp_log (div_pos hy (mul_pos hΓ hrpow))] at hexp
    have hmul := (le_div_iff₀ (mul_pos hΓ hrpow)).mp hexp
    linarith
  · intro h
    have hexp : Real.exp (s₀ / Cv) ≤
        (internalEnergyDensity u - pi₀ / (Γ₀ + 1)) / (Γ₀ * (density u) ^ (1 + Γ₀⁻¹)) :=
      (le_div_iff₀ (mul_pos hΓ hrpow)).mpr (by linarith)
    have hlog := (Real.le_log_iff_exp_le (div_pos hy (mul_pos hΓ hrpow))).mpr hexp
    have hmul := mul_le_mul_of_nonneg_left hlog hCv.le
    rwa [mul_div_cancel₀ _ hCv.ne'] at hmul

/-- Superlevel sets `{u ∈ purePhaseSet d Γ₀ pi₀ | s₀ ≤ s(u)}` of specific physical entropy are
convex on pure phases (used in minimum-entropy-principle preservation, Section 2.2 / 7). -/
theorem convex_specificEntropy_superlevel {d : ℕ} {Cv Γ₀ pi₀ s₀ : ℝ}
    (hCv : 0 < Cv) (hΓ : 0 < Γ₀) (hPi : 0 ≤ pi₀) :
    Convex ℝ {u ∈ purePhaseSet d Γ₀ pi₀ | s₀ ≤ specificEntropyState Cv u} := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rcases hu₁ with ⟨hp₁, hs₁⟩
  rcases hu₂ with ⟨hp₂, hs₂⟩
  have hpab := convex_purePhaseSet hΓ hPi hp₁ hp₂ ha hb hab
  refine ⟨hpab, ?_⟩
  rw [le_specificEntropyState_iff hCv hΓ hp₁] at hs₁
  rw [le_specificEntropyState_iff hCv hΓ hp₂] at hs₂
  rw [le_specificEntropyState_iff hCv hΓ hpab]
  have hρ₁ := (mem_purePhaseSet_iff.mp hp₁).1.density_pos
  have hρ₂ := (mem_purePhaseSet_iff.mp hp₂).1.density_pos
  have hpow_exp : 1 ≤ 1 + Γ₀⁻¹ := by linarith [inv_pos.mpr hΓ]
  have hrpow_conv := (convexOn_rpow hpow_exp).2 hρ₁.le hρ₂.le ha hb hab
  simp only [smul_eq_mul] at hrpow_conv
  have hρ_eq : density (a • u₁ + b • u₂) = a * density u₁ + b * density u₂ := by
    rw [density_add, density_smul, density_smul]
  rw [← hρ_eq] at hrpow_conv
  have hc_nonneg : 0 ≤ Γ₀ * Real.exp (s₀ / Cv) := mul_nonneg hΓ.le (Real.exp_pos _).le
  have h1 : Γ₀ * Real.exp (s₀ / Cv) * (density (a • u₁ + b • u₂)) ^ (1 + Γ₀⁻¹) ≤
      a * (Γ₀ * Real.exp (s₀ / Cv) * (density u₁) ^ (1 + Γ₀⁻¹)) +
        b * (Γ₀ * Real.exp (s₀ / Cv) * (density u₂) ^ (1 + Γ₀⁻¹)) := by
    have hmul := mul_le_mul_of_nonneg_left hrpow_conv hc_nonneg
    linarith
  have hconc := (concaveOn_internalEnergyDensity d).2 hρ₁ hρ₂ ha hb hab
  simp only [smul_eq_mul] at hconc
  have h2 : a * (Γ₀ * Real.exp (s₀ / Cv) * (density u₁) ^ (1 + Γ₀⁻¹)) +
        b * (Γ₀ * Real.exp (s₀ / Cv) * (density u₂) ^ (1 + Γ₀⁻¹)) ≤
      a * (internalEnergyDensity u₁ - pi₀ / (Γ₀ + 1)) +
        b * (internalEnergyDensity u₂ - pi₀ / (Γ₀ + 1)) := by nlinarith
  have h3 : a * (internalEnergyDensity u₁ - pi₀ / (Γ₀ + 1)) +
        b * (internalEnergyDensity u₂ - pi₀ / (Γ₀ + 1)) ≤
      internalEnergyDensity (a • u₁ + b • u₂) - pi₀ / (Γ₀ + 1) := by
    linarith [show a * (pi₀ / (Γ₀ + 1)) + b * (pi₀ / (Γ₀ + 1)) = pi₀ / (Γ₀ + 1) by
      linear_combination (pi₀ / (Γ₀ + 1)) * hab]
  exact le_trans h1 (le_trans h2 h3)

/-! ### Directional Derivative of Mathematical Entropy along Pure-Phase Increments -/

/-- Directional derivative of `η(u) = -ρ s(u)` along any pure-phase increment `dU` with
`Γ(dU) = 0` and `Π(dU) = 0` equals `ϑ(u) · dU` (Section 2.2, eq. (12)). -/
theorem hasDerivAt_entropy_purePhase_dir {d : ℕ} {Cv : ℝ} (_hCv : 0 < Cv)
    {u dU : Fin (d + 4) → ℝ} (hu : Admissible u)
    (hΓ : gammaParam dU = 0) (hPi : piParam dU = 0) :
    HasDerivAt (fun t : ℝ => entropy Cv (u + t • dU)) (entropyVars Cv u ⬝ᵥ dU) 0 := by
  let ρ : ℝ → ℝ := fun t => density u + t * density dU
  let ρv : ℝ → Fin d → ℝ := fun t => momentum u + t • momentum dU
  let ρE : ℝ → ℝ := fun t => totalEnergy u + t * totalEnergy dU
  have hρ : HasDerivAt ρ (density dU) 0 := by
    simpa [ρ] using ((hasDerivAt_id (0 : ℝ)).mul_const (density dU)).const_add (density u)
  have hρv : ∀ i : Fin d, HasDerivAt (fun s => ρv s i) (momentum dU i) 0 := fun i => by
    simpa [ρv] using ((hasDerivAt_id (0 : ℝ)).mul_const (momentum dU i)).const_add (momentum u i)
  have hρE : HasDerivAt ρE (totalEnergy dU) 0 := by
    simpa [ρE] using ((hasDerivAt_id (0 : ℝ)).mul_const (totalEnergy dU)).const_add (totalEnergy u)
  have hmk_eq : ∀ t : ℝ, mkState (ρ t) (ρv t) (ρE t) (gammaParam u) (piParam u) = u + t • dU := by
    intro t
    apply state_ext
    · simp [ρ]
    · ext i; simp [ρv]
    · simp [ρE]
    · simp [hΓ]
    · simp [hPi]
  have hmk0 : mkState (ρ 0) (ρv 0) (ρE 0) (gammaParam u) (piParam u) = u := by
    simpa using hmk_eq 0
  have hdU_eq : mkState (density dU) (momentum dU) (totalEnergy dU) 0 0 = dU := by
    apply state_ext
    · simp
    · ext i; simp
    · simp
    · simp [hΓ]
    · simp [hPi]
  have hmain := hasDerivAt_entropy_purePhase (Cv := Cv) hu.gammaParam_pos hρ hρv hρE (hmk0 ▸ hu)
  dsimp only at hmain
  rw [hmk0, hdU_eq] at hmain
  simpa [hmk_eq] using hmain

/-! ### Section 5.3 (Lemma 5.1): HLLC Invariance Relations and Wave Speed Existence -/

private lemma dot_add_smul_unit {d : ℕ} (v n : Fin d → ℝ) (hn : n ⬝ᵥ n = 1) (α : ℝ) :
    (v + α • n) ⬝ᵥ (v + α • n) = v ⬝ᵥ v + 2 * α * (v ⬝ᵥ n) + α ^ 2 := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    hn, dotProduct_comm n v]
  ring

private lemma specificInternalEnergy_hllcStarStateLeft_ne {d : ℕ}
    (uL uR : Fin (d + 4) → ℝ) {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) {sL sR : ℝ}
    (hρL : density uL ≠ 0) (hQL : hllcMassFluxLeft uL n sL ≠ 0)
    (hsLs : hllcStarSpeed uL uR n sL sR ≠ sL) :
    let sStar := hllcStarSpeed uL uR n sL sR
    specificInternalEnergy (hllcStarStateLeft uL uR n sL sR) =
      specificInternalEnergy uL + (sStar - normalVel uL n) *
        ((sStar - normalVel uL n) / 2 - pressure uL / hllcMassFluxLeft uL n sL) := by
  dsimp only
  have hmul := density_hllcStarStateLeft_mul uL uR n hsLs
  have hρStar : density (hllcStarStateLeft uL uR n sL sR) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hmul; exact hQL hmul.symm
  have hvStar : velocity (hllcStarStateLeft uL uR n sL sR) =
      velocity uL + (hllcStarSpeed uL uR n sL sR - normalVel uL n) • n := by
    ext i; rw [velocity_def, momentum_hllcStarStateLeft, mul_div_cancel_left₀ _ hρStar]
    simp
  rw [specificInternalEnergy_def, internalEnergyDensity_eq_sub_velocity hρStar, sub_div,
    totalEnergy_hllcStarStateLeft, mul_div_cancel_left₀ _ hρStar, hvStar,
    specificInternalEnergy_def, internalEnergyDensity_eq_sub_velocity hρL, sub_div,
    dot_add_smul_unit (velocity uL) n hn, ← normalVel_def uL n]
  field_simp [hρStar, hρL]; ring

private lemma specificInternalEnergy_hllcStarStateRight_ne {d : ℕ}
    (uL uR : Fin (d + 4) → ℝ) {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) {sL sR : ℝ}
    (hρR : density uR ≠ 0) (hQR : hllcMassFluxRight uR n sR ≠ 0)
    (hssR : sR ≠ hllcStarSpeed uL uR n sL sR) :
    let sStar := hllcStarSpeed uL uR n sL sR
    specificInternalEnergy (hllcStarStateRight uL uR n sL sR) =
      specificInternalEnergy uR + (sStar - normalVel uR n) *
        ((sStar - normalVel uR n) / 2 + pressure uR / hllcMassFluxRight uR n sR) := by
  dsimp only
  have hmul := density_hllcStarStateRight_mul uL uR n hssR
  have hρStar : density (hllcStarStateRight uL uR n sL sR) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hmul; exact hQR hmul.symm
  have hvStar : velocity (hllcStarStateRight uL uR n sL sR) =
      velocity uR + (hllcStarSpeed uL uR n sL sR - normalVel uR n) • n := by
    ext i; rw [velocity_def, momentum_hllcStarStateRight, mul_div_cancel_left₀ _ hρStar]
    simp
  rw [specificInternalEnergy_def, internalEnergyDensity_eq_sub_velocity hρStar, sub_div,
    totalEnergy_hllcStarStateRight, mul_div_cancel_left₀ _ hρStar, hvStar,
    specificInternalEnergy_def, internalEnergyDensity_eq_sub_velocity hρR, sub_div,
    dot_add_smul_unit (velocity uR) n hn, ← normalVel_def uR n]
  field_simp [hρStar, hρR]; ring

/-- Left HLLC Rankine-Hugoniot invariance relations (`main.tex:1406–1407`, Lemma 5.1):
`p_L^\star + Q_L^2 / ρ_L^\star = p_L + Q_L^2 / ρ_L` and
`e_L^\star - (p_L^\star)^2 / (2 Q_L^2) = e_L - p_L^2 / (2 Q_L^2)`.
Note: `main.tex:1417` omits `e_X` on the LHS and the square in `2 Q_X^2` in its intermediate
display, whereas `main.tex:1407` states the exact identity proved here. -/
theorem hllc_invariance_left {d : ℕ} (uL uR : Fin (d + 4) → ℝ) {n : Fin d → ℝ}
    (hn : n ⬝ᵥ n = 1) {sL sR : ℝ}
    (hρL : density uL ≠ 0) (hQL : hllcMassFluxLeft uL n sL ≠ 0)
    (hsLs : hllcStarSpeed uL uR n sL sR ≠ sL) :
    let qL := hllcMassFluxLeft uL n sL
    let sStar := hllcStarSpeed uL uR n sL sR
    let pStarL := pressure uL + qL * (normalVel uL n - sStar)
    let uStarL := hllcStarStateLeft uL uR n sL sR
    pStarL + qL ^ 2 / density uStarL = pressure uL + qL ^ 2 / density uL ∧
      specificInternalEnergy uStarL - pStarL ^ 2 / (2 * qL ^ 2) =
        specificInternalEnergy uL - (pressure uL) ^ 2 / (2 * qL ^ 2) := by
  dsimp only
  have hmul := density_hllcStarStateLeft_mul uL uR n hsLs
  have hρStar : density (hllcStarStateLeft uL uR n sL sR) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hmul; exact hQL hmul.symm
  have heStar := specificInternalEnergy_hllcStarStateLeft_ne uL uR hn hρL hQL hsLs
  dsimp only at heStar
  refine ⟨?_, by rw [heStar]; field_simp [hQL]; ring⟩
  have hq_inv : hllcMassFluxLeft uL n sL ^ 2 / density (hllcStarStateLeft uL uR n sL sR) =
      hllcMassFluxLeft uL n sL * (hllcStarSpeed uL uR n sL sR - sL) := by
    rw [← hmul]; field_simp [hρStar, sub_ne_zero.mpr hsLs]
  have hq_invL : hllcMassFluxLeft uL n sL ^ 2 / density uL =
      hllcMassFluxLeft uL n sL * (normalVel uL n - sL) := by
    rw [hllcMassFluxLeft_def]; field_simp [hρL]
  rw [hq_inv, hq_invL]; ring

/-- Right HLLC Rankine-Hugoniot invariance relations (`main.tex:1406–1407`, Lemma 5.1):
`p_R^\star + Q_R^2 / ρ_R^\star = p_R + Q_R^2 / ρ_R` and
`e_R^\star - (p_R^\star)^2 / (2 Q_R^2) = e_R - p_R^2 / (2 Q_R^2)`.
Note: `main.tex:1417` omits `e_X` on the LHS and the square in `2 Q_X^2` in its intermediate
display, whereas `main.tex:1407` states the exact identity proved here. -/
theorem hllc_invariance_right {d : ℕ} (uL uR : Fin (d + 4) → ℝ) {n : Fin d → ℝ}
    (hn : n ⬝ᵥ n = 1) {sL sR : ℝ}
    (hρR : density uR ≠ 0) (hQR : hllcMassFluxRight uR n sR ≠ 0)
    (hssR : sR ≠ hllcStarSpeed uL uR n sL sR) :
    let qR := hllcMassFluxRight uR n sR
    let sStar := hllcStarSpeed uL uR n sL sR
    let pStarR := pressure uR + qR * (sStar - normalVel uR n)
    let uStarR := hllcStarStateRight uL uR n sL sR
    pStarR + qR ^ 2 / density uStarR = pressure uR + qR ^ 2 / density uR ∧
      specificInternalEnergy uStarR - pStarR ^ 2 / (2 * qR ^ 2) =
        specificInternalEnergy uR - (pressure uR) ^ 2 / (2 * qR ^ 2) := by
  dsimp only
  have hmul := density_hllcStarStateRight_mul uL uR n hssR
  have hρStar : density (hllcStarStateRight uL uR n sL sR) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hmul; exact hQR hmul.symm
  have heStar := specificInternalEnergy_hllcStarStateRight_ne uL uR hn hρR hQR hssR
  dsimp only at heStar
  refine ⟨?_, by rw [heStar]; field_simp [hQR]; ring⟩
  have hq_inv : hllcMassFluxRight uR n sR ^ 2 / density (hllcStarStateRight uL uR n sL sR) =
      hllcMassFluxRight uR n sR * (sR - hllcStarSpeed uL uR n sL sR) := by
    rw [← hmul]; field_simp [hρStar, sub_ne_zero.mpr hssR]
  have hq_invR : hllcMassFluxRight uR n sR ^ 2 / density uR =
      hllcMassFluxRight uR n sR * (sR - normalVel uR n) := by
    rw [hllcMassFluxRight_def]; field_simp [hρR]
  rw [hq_inv, hq_invR]; ring

private lemma tendsto_inv_sq_atTop :
    Filter.Tendsto (fun M : ℝ => (M ^ 2)⁻¹) Filter.atTop (nhds 0) := by
  simpa [sq, mul_inv_rev] using
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))

private lemma tendsto_linear_inv_atTop (a b c : ℝ) :
    Filter.Tendsto (fun M : ℝ => a + b * M⁻¹ + c * (M ^ 2)⁻¹) Filter.atTop (nhds a) := by
  simpa using ((tendsto_const_nhds (x := a)).add
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul b)).add (tendsto_inv_sq_atTop.const_mul c)

private lemma specificEntropy_add_sq_gt {d : ℕ} {Cv : ℝ} (hCv : 0 < Cv)
    {u : Fin (d + 4) → ℝ} (hu : Admissible u) {δ : ℝ} (hδ : 0 < δ) :
    specificEntropyState Cv u <
      specificEntropy (density u)⁻¹ (specificInternalEnergy u + δ) Cv
        (gammaParam u) (piParam u) := by
  have hρ := hu.density_pos
  have hinf : piParam u / (gammaParam u + 1) * (density u)⁻¹ < specificInternalEnergy u := by
    have hlt := hu.pInf_lt_internalEnergyDensity
    rw [pInf_def, pInfOfParams_def] at hlt
    rw [specificInternalEnergy_def, show piParam u / (gammaParam u + 1) * (density u)⁻¹ =
      (piParam u / (gammaParam u + 1)) / density u by ring]
    exact div_lt_div_of_pos_right hlt hρ
  rw [specificEntropyState_def, specificEntropy_def, specificEntropy_def]
  refine mul_lt_mul_of_pos_left ?_ hCv
  have hlog := Real.log_lt_log (sub_pos.mpr hinf) (by linarith :
    specificInternalEnergy u - piParam u / (gammaParam u + 1) * (density u)⁻¹ <
      specificInternalEnergy u + δ - piParam u / (gammaParam u + 1) * (density u)⁻¹)
  linarith

private lemma specificEntropy_linear_z_pos_eventually {d : ℕ} {Cv : ℝ} (hCv : 0 < Cv)
    {u : Fin (d + 4) → ℝ} (hu : Admissible u) {c₂ d₂ : ℝ} (hd : 0 < d₂ + pressure u * c₂) :
    ∀ᶠ M : ℝ in Filter.atTop,
      specificEntropyState Cv u <
        specificEntropy ((density u)⁻¹ + c₂ * (M ^ 2)⁻¹)
          (specificInternalEnergy u + d₂ * (M ^ 2)⁻¹) Cv (gammaParam u) (piParam u) := by
  set τ₀ := (density u)⁻¹; set e₀ := specificInternalEnergy u
  set Γ := gammaParam u; set piP := piParam u; set pInf₀ := piP / (Γ + 1)
  have hρ := hu.density_pos; have hΓ := hu.gammaParam_pos; have hΓ1 := hu.gammaParam_add_one_pos
  have hτ₀ : 0 < τ₀ := inv_pos.mpr hρ
  have hden₀ : 0 < e₀ - pInf₀ * τ₀ := by
    have hlt := hu.pInf_lt_internalEnergyDensity
    rw [pInf_def, pInfOfParams_def] at hlt
    rw [show e₀ - pInf₀ * τ₀ = (internalEnergyDensity u - pInf₀) / density u by
      simp [e₀, τ₀, specificInternalEnergy_def]; ring]
    exact div_pos (sub_pos.mpr hlt) hρ
  let g : ℝ → ℝ := fun z => specificEntropy (τ₀ + c₂ * z) (e₀ + d₂ * z) Cv Γ piP
  have h1a : HasDerivAt (fun z => e₀ + d₂ * z) d₂ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul d₂).const_add e₀
  have h1b : HasDerivAt (fun z => pInf₀ * (τ₀ + c₂ * z)) (pInf₀ * c₂) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul c₂).const_add τ₀).const_mul pInf₀
  have hlog1 : HasDerivAt (fun z => Real.log ((e₀ + d₂ * z) - pInf₀ * (τ₀ + c₂ * z)))
      ((d₂ - pInf₀ * c₂) / (e₀ - pInf₀ * τ₀)) 0 := by
    simpa using (h1a.sub h1b).log (by simpa using hden₀.ne')
  have h2 : HasDerivAt (fun z => τ₀ + c₂ * z) c₂ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c₂).const_add τ₀
  have hlog2 : HasDerivAt (fun z => Real.log (τ₀ + c₂ * z)) (c₂ / τ₀) 0 := by
    simpa using h2.log (by simpa using hτ₀.ne')
  have hg : HasDerivAt g (Cv * ((d₂ - pInf₀ * c₂) / (e₀ - pInf₀ * τ₀) + Γ⁻¹ * (c₂ / τ₀))) 0 := by
    have hg_eq : g = fun z => Cv * (Real.log ((e₀ + d₂ * z) - pInf₀ * (τ₀ + c₂ * z)) +
        Γ⁻¹ * Real.log (τ₀ + c₂ * z) - Real.log Γ) := by
      ext z; simp [g, specificEntropy_def, pInf₀]
    rw [hg_eq]
    exact ((hlog1.fun_add (hlog2.const_mul Γ⁻¹)).sub_const (Real.log Γ)).const_mul Cv
  set deriv₀ := Cv * ((d₂ - pInf₀ * c₂) / (e₀ - pInf₀ * τ₀) + Γ⁻¹ * (c₂ / τ₀))
  have hp_eq : pressure u = (e₀ - pInf₀ * τ₀) / (Γ * τ₀) - pInf₀ := by
    rw [pressure_def]; simp only [e₀, τ₀, Γ, piP, pInf₀, specificInternalEnergy_def]
    field_simp [hρ.ne', hΓ.ne', hΓ1.ne']; ring
  have hderiv_eq : deriv₀ = Cv * ((d₂ + pressure u * c₂) / (e₀ - pInf₀ * τ₀)) := by
    simp only [deriv₀]; rw [hp_eq]; field_simp [hΓ.ne', hτ₀.ne', hden₀.ne']; ring
  have hderiv_pos : 0 < deriv₀ := by rw [hderiv_eq]; exact mul_pos hCv (div_pos hd hden₀)
  have hev_z : ∀ᶠ z in nhdsWithin 0 {0}ᶜ, 0 < slope g 0 z :=
    (hasDerivAt_iff_tendsto_slope.mp hg).eventually (lt_mem_nhds hderiv_pos)
  have htend_inv : Filter.Tendsto (fun M : ℝ => (M ^ 2)⁻¹) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_sq_atTop, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop 0] with M hM
    exact Set.mem_compl_singleton_iff.mpr (inv_pos.mpr (sq_pos_of_pos hM)).ne'
  filter_upwards [htend_inv.eventually hev_z, Filter.eventually_gt_atTop 0] with M hslope hM
  have hz_pos : 0 < (M ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hM)
  rw [slope_def_field, sub_zero] at hslope
  have hgt : g 0 < g (M ^ 2)⁻¹ := by
    have := mul_pos hz_pos hslope
    rw [mul_div_cancel₀ _ hz_pos.ne'] at this; linarith
  have hg0 : g 0 = specificEntropyState Cv u := by
    simp [g, specificEntropyState_def, τ₀, e₀, Γ, piP]
  rwa [hg0] at hgt

private lemma specificEntropy_asymp_eventually {d : ℕ} {Cv : ℝ} (hCv : 0 < Cv)
    {u : Fin (d + 4) → ℝ} (hu : Admissible u) {Δu Δp c₁ c₂ d₁ d₂ : ℝ}
    (hflat : Δu = 0 → c₁ = 0 ∧ d₁ = 0 ∧ d₂ + pressure u * c₂ = Δp ^ 2 / 8 ∧
      (Δp = 0 → c₂ = 0)) :
    ∀ᶠ M : ℝ in Filter.atTop,
      specificEntropyState Cv u ≤
        specificEntropy ((density u)⁻¹ + c₁ * M⁻¹ + c₂ * (M ^ 2)⁻¹)
          (specificInternalEnergy u + Δu ^ 2 / 8 + d₁ * M⁻¹ + d₂ * (M ^ 2)⁻¹)
          Cv (gammaParam u) (piParam u) := by
  by_cases hdu : Δu = 0
  · rcases hflat hdu with ⟨hc₁, hd₁, hflat_eq, hc₂_zero⟩
    subst hdu; subst hc₁; subst hd₁
    by_cases hdp : Δp = 0
    · have hc₂ : c₂ = 0 := hc₂_zero hdp
      have hd₂ : d₂ = 0 := by rw [hdp, hc₂] at hflat_eq; norm_num at hflat_eq; exact hflat_eq
      filter_upwards with M; simp [hc₂, hd₂, specificEntropyState_def]
    · have hdpos : 0 < d₂ + pressure u * c₂ := by rw [hflat_eq]; positivity
      filter_upwards [specificEntropy_linear_z_pos_eventually hCv hu hdpos] with M hlt
      simpa using hlt.le
  · have hlt_lim := specificEntropy_add_sq_gt hCv hu (by positivity : 0 < Δu ^ 2 / 8)
    have hρ := hu.density_pos
    let τ₀ := (density u)⁻¹; let eLim := specificInternalEnergy u + Δu ^ 2 / 8
    let Γ := gammaParam u; let piP := piParam u; let pInf₀ := piP / (Γ + 1)
    have hτ₀ : 0 < τ₀ := inv_pos.mpr hρ
    have hden_lim : 0 < eLim - pInf₀ * τ₀ := by
      have hlt := hu.pInf_lt_internalEnergyDensity
      rw [pInf_def, pInfOfParams_def] at hlt
      have h0 : 0 < specificInternalEnergy u - pInf₀ * τ₀ := by
        rw [show specificInternalEnergy u - pInf₀ * τ₀ =
          (internalEnergyDensity u - pInf₀) / density u by
          simp [τ₀, specificInternalEnergy_def]; ring]
        exact div_pos (sub_pos.mpr hlt) hρ
      have : 0 ≤ Δu ^ 2 / 8 := by positivity
      linarith [show eLim = specificInternalEnergy u + Δu ^ 2 / 8 from rfl]
    let τFun : ℝ → ℝ := fun M => τ₀ + c₁ * M⁻¹ + c₂ * (M ^ 2)⁻¹
    let eFun : ℝ → ℝ := fun M => eLim + d₁ * M⁻¹ + d₂ * (M ^ 2)⁻¹
    have hτ_tend := tendsto_linear_inv_atTop τ₀ c₁ c₂
    have he_tend := tendsto_linear_inv_atTop eLim d₁ d₂
    have hlog1 := (Real.continuousAt_log hden_lim.ne').tendsto.comp
      (he_tend.sub (hτ_tend.const_mul pInf₀))
    have hlog2 := (Real.continuousAt_log hτ₀.ne').tendsto.comp hτ_tend
    have hs_tend : Filter.Tendsto (fun M => specificEntropy (τFun M) (eFun M) Cv Γ piP)
        Filter.atTop (nhds (specificEntropy τ₀ eLim Cv Γ piP)) := by
      have hsum := (hlog1.add (hlog2.const_mul Γ⁻¹)).sub_const (Real.log Γ)
      simpa [specificEntropy_def, pInf₀] using hsum.const_mul Cv
    filter_upwards [hs_tend.eventually (lt_mem_nhds hlt_lim)] with M hM
    simpa [τFun, eFun, τ₀, eLim, Γ, piP, add_assoc] using hM.le

private lemma pInf_lt_specificInternalEnergy_asymp {d : ℕ} {u : Fin (d + 4) → ℝ}
    (hu : Admissible u) (Δu c₁ c₂ d₁ d₂ : ℝ) :
    ∀ᶠ M : ℝ in Filter.atTop,
      pInf u * ((density u)⁻¹ + c₁ * M⁻¹ + c₂ * (M ^ 2)⁻¹) <
        specificInternalEnergy u + Δu ^ 2 / 8 + d₁ * M⁻¹ + d₂ * (M ^ 2)⁻¹ := by
  have hρ := hu.density_pos
  have hden_lim : 0 < specificInternalEnergy u + Δu ^ 2 / 8 - pInf u * (density u)⁻¹ := by
    have h0 : 0 < specificInternalEnergy u - pInf u * (density u)⁻¹ := by
      rw [show specificInternalEnergy u - pInf u * (density u)⁻¹ =
        (internalEnergyDensity u - pInf u) / density u by simp [specificInternalEnergy_def]; ring]
      exact div_pos (sub_pos.mpr hu.pInf_lt_internalEnergyDensity) hρ
    linarith [sq_nonneg Δu]
  have ht_diff := (tendsto_linear_inv_atTop (specificInternalEnergy u + Δu ^ 2 / 8) d₁ d₂).sub
    ((tendsto_linear_inv_atTop (density u)⁻¹ c₁ c₂).const_mul (pInf u))
  filter_upwards [ht_diff.eventually (lt_mem_nhds hden_lim)] with M hdiff
  linarith

private lemma admissible_of_pInf_inv_lt {d : ℕ} {u uStar : Fin (d + 4) → ℝ} (hu : Admissible u)
    (hρStar : 0 < density uStar) (hΓ : gammaParam uStar = gammaParam u)
    (hPi : piParam uStar = piParam u)
    (hlt : pInf u * (density uStar)⁻¹ < specificInternalEnergy uStar) : Admissible uStar := by
  refine admissible_iff.mpr ⟨hρStar, ?_, hΓ ▸ hu.gammaParam_pos, hPi ▸ hu.piParam_nonneg⟩
  rw [pInf_def, pInfOfParams_def, hΓ, hPi, ← pInfOfParams_def, ← pInf_def]
  have hmul := mul_lt_mul_of_pos_right hlt hρStar
  rwa [mul_assoc, inv_mul_cancel₀ hρStar.ne', mul_one,
    specificInternalEnergy_def, div_mul_cancel₀ _ hρStar.ne'] at hmul

private lemma tendsto_div_add_inv_atTop {ρ : ℝ} (hρ : 0 < ρ) (a b : ℝ) :
    Filter.Tendsto (fun M : ℝ => M / ρ + a + b / (2 * M)) Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun M : ℝ => M / ρ) Filter.atTop Filter.atTop := by
    simpa [div_eq_mul_inv] using
      Filter.Tendsto.atTop_mul_const (inv_pos.mpr hρ) Filter.tendsto_id
  have h2 : Filter.Tendsto (fun M : ℝ => a + b / (2 * M)) Filter.atTop (nhds a) := by
    have ht := (tendsto_const_nhds (x := a)).add (tendsto_inv_atTop_zero.const_mul (b / 2))
    simp only [mul_zero, add_zero] at ht
    exact ht.congr fun M => by ring
  simpa [add_assoc] using h1.atTop_add h2

/-- Existence of HLLC wave speed estimates satisfying interlacing, CFL lower/upper bounds,
admissibility of intermediate states, and local minimum entropy principles (`main.tex:1399–1401`,
Lemma 5.1). -/
theorem lemma_hllc_wave_speeds_exist {d : ℕ} {Cv : ℝ} (hCv : 0 < Cv)
    {uL uR : Fin (d + 4) → ℝ} (huL : Admissible uL) (huR : Admissible uR)
    (n : Fin d → ℝ) (hn : n ⬝ᵥ n = 1) (Λ : ℝ) :
    ∃ sL sR : ℝ, sL ≤ -Λ ∧ Λ ≤ sR ∧
      sL < hllcStarSpeed uL uR n sL sR ∧ hllcStarSpeed uL uR n sL sR < sR ∧
      0 < hllcMassFluxLeft uL n sL ∧ 0 < hllcMassFluxRight uR n sR ∧
      Admissible (hllcStarStateLeft uL uR n sL sR) ∧
      Admissible (hllcStarStateRight uL uR n sL sR) ∧
      specificEntropyState Cv uL ≤ specificEntropyState Cv (hllcStarStateLeft uL uR n sL sR) ∧
      specificEntropyState Cv uR ≤ specificEntropyState Cv (hllcStarStateRight uL uR n sL sR) := by
  set uLn := normalVel uL n; set uRn := normalVel uR n
  set pL := pressure uL; set pR := pressure uR
  set ρL := density uL; set ρR := density uR
  set Δu := uRn - uLn; set Δp := pL - pR
  have hρL := huL.density_pos; have hρR := huR.density_pos
  let sLFun : ℝ → ℝ := fun M => uLn - M / ρL
  let sRFun : ℝ → ℝ := fun M => uRn + M / ρR
  have hsL_bound : ∀ᶠ M in Filter.atTop, sLFun M ≤ -Λ := by
    filter_upwards [Filter.eventually_ge_atTop ((uLn + Λ) * ρL)] with M hM
    have := (le_div_iff₀ hρL).mpr hM; simp only [sLFun]; linarith
  have hsR_bound : ∀ᶠ M in Filter.atTop, Λ ≤ sRFun M := by
    filter_upwards [Filter.eventually_ge_atTop ((Λ - uRn) * ρR)] with M hM
    have := (le_div_iff₀ hρR).mpr hM; simp only [sRFun]; linarith
  have hqL_eq : ∀ M, hllcMassFluxLeft uL n (sLFun M) = M := fun M => by
    rw [hllcMassFluxLeft_def]; simp only [sLFun, uLn, ρL]; field_simp [hρL.ne']; ring
  have hqR_eq : ∀ M, hllcMassFluxRight uR n (sRFun M) = M := fun M => by
    rw [hllcMassFluxRight_def]; simp only [sRFun, uRn, ρR]; field_simp [hρR.ne']; ring
  have hsStar_eq : ∀ {M : ℝ}, 0 < M →
      hllcStarSpeed uL uR n (sLFun M) (sRFun M) = (uLn + uRn) / 2 + Δp / (2 * M) := by
    intro M hM; rw [hllcStarSpeed_def, hqL_eq, hqR_eq]; field_simp [hM.ne']; ring
  have hsLs_ev : ∀ᶠ M in Filter.atTop, sLFun M < hllcStarSpeed uL uR n (sLFun M) (sRFun M) := by
    filter_upwards [Filter.eventually_gt_atTop 0,
      (tendsto_div_add_inv_atTop hρL (Δu / 2) Δp).eventually_gt_atTop 0] with M hM hpos
    rw [hsStar_eq hM]; simp only [sLFun, Δu, Δp] at hpos ⊢; linarith
  have hssR_ev : ∀ᶠ M in Filter.atTop, hllcStarSpeed uL uR n (sLFun M) (sRFun M) < sRFun M := by
    filter_upwards [Filter.eventually_gt_atTop 0,
      (tendsto_div_add_inv_atTop hρR (Δu / 2) (-Δp)).eventually_gt_atTop 0] with M hM hpos
    rw [hsStar_eq hM]
    have hpos' : 0 < M / ρR + Δu / 2 - Δp / (2 * M) := by simpa [neg_div] using hpos
    simp only [sRFun, Δu, Δp] at hpos' ⊢; linarith
  have hτL_eq : ∀ {M : ℝ}, 0 < M → sLFun M < hllcStarSpeed uL uR n (sLFun M) (sRFun M) →
      (density (hllcStarStateLeft uL uR n (sLFun M) (sRFun M)))⁻¹ =
        ρL⁻¹ + (Δu / 2) * M⁻¹ + (Δp / 2) * (M ^ 2)⁻¹ := by
    intro M hM hsLs
    have hmul := density_hllcStarStateLeft_mul uL uR n hsLs.ne'
    rw [hqL_eq, hsStar_eq hM] at hmul
    have hρeq := eq_div_of_mul_eq (sub_ne_zero.mpr (by rw [← hsStar_eq hM]; exact hsLs.ne')) hmul
    rw [hρeq, inv_div]; simp only [sLFun]; field_simp [hρL.ne', hM.ne']; ring
  have heL_eq : ∀ {M : ℝ}, 0 < M → sLFun M < hllcStarSpeed uL uR n (sLFun M) (sRFun M) →
      specificInternalEnergy (hllcStarStateLeft uL uR n (sLFun M) (sRFun M)) =
        specificInternalEnergy uL + Δu ^ 2 / 8 +
          (Δu * (Δp - 2 * pL) / 4) * M⁻¹ + (Δp * (Δp - 4 * pL) / 8) * (M ^ 2)⁻¹ := by
    intro M hM hsLs
    have hsLu : sLFun M < uLn := by simp only [sLFun]; linarith [div_pos hM hρL]
    rw [specificInternalEnergy_hllcStarStateLeft hρL hn hsLu hsLs, hqL_eq, hsStar_eq hM]
    simp only [uLn, pL, Δu, Δp]; field_simp [hM.ne']; ring
  have hτR_eq : ∀ {M : ℝ}, 0 < M → hllcStarSpeed uL uR n (sLFun M) (sRFun M) < sRFun M →
      (density (hllcStarStateRight uL uR n (sLFun M) (sRFun M)))⁻¹ =
        ρR⁻¹ + (Δu / 2) * M⁻¹ + (-Δp / 2) * (M ^ 2)⁻¹ := by
    intro M hM hssR
    have hmul := density_hllcStarStateRight_mul uL uR n hssR.ne'
    rw [hqR_eq, hsStar_eq hM] at hmul
    have hρeq := eq_div_of_mul_eq (sub_ne_zero.mpr (by rw [← hsStar_eq hM]; exact hssR.ne')) hmul
    rw [hρeq, inv_div]; simp only [sRFun]; field_simp [hρR.ne', hM.ne']; ring
  have heR_eq : ∀ {M : ℝ}, 0 < M → hllcStarSpeed uL uR n (sLFun M) (sRFun M) < sRFun M →
      specificInternalEnergy (hllcStarStateRight uL uR n (sLFun M) (sRFun M)) =
        specificInternalEnergy uR + Δu ^ 2 / 8 +
          (-Δu * (Δp + 2 * pR) / 4) * M⁻¹ + (Δp * (Δp + 4 * pR) / 8) * (M ^ 2)⁻¹ := by
    intro M hM hssR
    have huRs : uRn < sRFun M := by simp only [sRFun]; linarith [div_pos hM hρR]
    rw [specificInternalEnergy_hllcStarStateRight hρR hn huRs hssR, hqR_eq, hsStar_eq hM]
    simp only [uRn, pR, Δu, Δp]; field_simp [hM.ne']; ring
  have hadmL_ev : ∀ᶠ M in Filter.atTop,
      Admissible (hllcStarStateLeft uL uR n (sLFun M) (sRFun M)) := by
    filter_upwards [Filter.eventually_gt_atTop 0, hsLs_ev,
      pInf_lt_specificInternalEnergy_asymp huL Δu (Δu / 2) (Δp / 2)
        (Δu * (Δp - 2 * pL) / 4) (Δp * (Δp - 4 * pL) / 8)] with M hM hsLs hdiff
    have hsLu : sLFun M < uLn := by simp only [sLFun]; linarith [div_pos hM hρL]
    refine admissible_of_pInf_inv_lt huL (density_hllcStarStateLeft_pos hρL n hsLu hsLs)
      (gammaParam_hllcStarStateLeft _ _ _ _ _) (piParam_hllcStarStateLeft _ _ _ _ _) ?_
    rw [hτL_eq hM hsLs, heL_eq hM hsLs]; exact hdiff
  have hadmR_ev : ∀ᶠ M in Filter.atTop,
      Admissible (hllcStarStateRight uL uR n (sLFun M) (sRFun M)) := by
    filter_upwards [Filter.eventually_gt_atTop 0, hssR_ev,
      pInf_lt_specificInternalEnergy_asymp huR Δu (Δu / 2) (-Δp / 2)
        (-Δu * (Δp + 2 * pR) / 4) (Δp * (Δp + 4 * pR) / 8)] with M hM hssR hdiff
    have huRs : uRn < sRFun M := by simp only [sRFun]; linarith [div_pos hM hρR]
    refine admissible_of_pInf_inv_lt huR (density_hllcStarStateRight_pos hρR n huRs hssR)
      (gammaParam_hllcStarStateRight _ _ _ _ _) (piParam_hllcStarStateRight _ _ _ _ _) ?_
    rw [hτR_eq hM hssR, heR_eq hM hssR]; exact hdiff
  have hentL_ev : ∀ᶠ M in Filter.atTop, specificEntropyState Cv uL ≤
      specificEntropyState Cv (hllcStarStateLeft uL uR n (sLFun M) (sRFun M)) := by
    have hasymp := specificEntropy_asymp_eventually hCv huL
      (Δu := Δu) (Δp := Δp) (c₁ := Δu / 2) (c₂ := Δp / 2)
      (d₁ := Δu * (Δp - 2 * pL) / 4) (d₂ := Δp * (Δp - 4 * pL) / 8)
      (fun h => ⟨by simp [h], by simp [h], by ring, fun hp => by simp [hp]⟩)
    filter_upwards [Filter.eventually_gt_atTop 0, hsLs_ev, hasymp] with M hM hsLs hle
    rw [specificEntropyState_def (u := hllcStarStateLeft uL uR n (sLFun M) (sRFun M)),
      gammaParam_hllcStarStateLeft, piParam_hllcStarStateLeft, hτL_eq hM hsLs, heL_eq hM hsLs]
    simpa [ρL, pL] using hle
  have hentR_ev : ∀ᶠ M in Filter.atTop, specificEntropyState Cv uR ≤
      specificEntropyState Cv (hllcStarStateRight uL uR n (sLFun M) (sRFun M)) := by
    have hasymp := specificEntropy_asymp_eventually hCv huR
      (Δu := Δu) (Δp := Δp) (c₁ := Δu / 2) (c₂ := -Δp / 2)
      (d₁ := -Δu * (Δp + 2 * pR) / 4) (d₂ := Δp * (Δp + 4 * pR) / 8)
      (fun h => ⟨by simp [h], by simp [h], by ring, fun hp => by simp [hp]⟩)
    filter_upwards [Filter.eventually_gt_atTop 0, hssR_ev, hasymp] with M hM hssR hle
    rw [specificEntropyState_def (u := hllcStarStateRight uL uR n (sLFun M) (sRFun M)),
      gammaParam_hllcStarStateRight, piParam_hllcStarStateRight, hτR_eq hM hssR, heR_eq hM hssR]
    simpa [ρR, pR] using hle
  have hall := (Filter.eventually_gt_atTop 0).and <| hsL_bound.and <| hsR_bound.and <|
    hsLs_ev.and <| hssR_ev.and <| hadmL_ev.and <| hadmR_ev.and <| hentL_ev.and hentR_ev
  rcases hall.exists with ⟨M, hM, hsL, hsR, hsLs, hssR, hadmL, hadmR, hentL, hentR⟩
  exact ⟨sLFun M, sRFun M, hsL, hsR, hsLs, hssR,
    by rw [hqL_eq]; exact hM, by rw [hqR_eq]; exact hM, hadmL, hadmR, hentL, hentR⟩

end

end Papers.arxiv_2203_11184
