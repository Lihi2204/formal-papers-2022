module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric J. Ching, Ryan F. Johnson, Andrew D.
   Kercher, "Positivity-preserving and entropy-bounded discontinuous Galerkin method for the
   chemically reacting, compressible Euler equations. Part I: The one-dimensional case",
   arXiv:2211.16254, https://arxiv.org/abs/2211.16254, DOI:
   https://doi.org/10.1016/j.jcp.2024.112881. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2211_16254.EntropyVariables

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convexity of Mathematical Entropy and Entropy Constraint Function

Formalizes the Bregman divergence representation and convexity of mathematical entropy
$U(y) = -\rho s(y)$ and concavity of the entropy constraint
$\chi_\sigma(y) = \rho s(y) - \rho \sigma$
for thermally perfect gas mixtures with possibly vanishing species concentrations
(`arXiv:2211.16254`, *J. Comput. Phys.* 505 (2024) 112881) under standard Lean axioms.

## Main declarations

* `speciesThermalBregman`, `concRelEntropyTerm`: thermal and molar-concentration Bregman
  components for $U = -\rho s$.
* `mathEntropy_bregman_eq`, `mathEntropy_bregman_nonneg`: exact nonnegativity of the Bregman
  divergence $U(y_1) - U(y_2) - \mathsf{v}(y_2) \cdot (y_1 - y_2)$ using `entropyVars`.
* `convexOn_mathEntropy`: convexity of $U(y) = -\rho s(y)$ on the boundary-inclusive admissible
  domain `IsAdmissibleState`.
* `strictConvexOn_mathEntropy`: strict convexity of $U(y) = -\rho s(y)$ on the strict interior
  domain `IsStrictAdmissibleState` ($n_s \ge 1$).
* `entropyConstraint`, `entropyConstraint_eq_density_mul_sub`, `concaveOn_entropyConstraint`:
  concavity of $\chi_\sigma(y) = \rho s(y) - \rho(y)\sigma$ on `IsAdmissibleState`.

## Source correspondence

* `manuscript_pt1.tex`:
  - Section 4: `convexOn_mathEntropy`,
    `strictConvexOn_mathEntropy`.
  - Section 5.2 (, line 1366):
    `entropyConstraint`, `concaveOn_entropyConstraint`.
  - Appendix A: strict convexity of $U$.

## Formalization notes

None.
-/

public section

open Filter Set
open scoped BigOperators

namespace Papers.arxiv_2211_16254

section MathEntropyConvexity

variable {d n_s : ℕ} (mix : ThermallyPerfectMixture n_s)

/-- Thermal Bregman integral $\int_{T_2}^{T_1} c_{v,i}(\tau)(1 - T_2/\tau)\,d\tau$. -/
noncomputable def speciesThermalBregman (i : Fin n_s) (T₁ T₂ : ℝ) : ℝ :=
  ∫ τ in T₂..T₁, speciesCv mix i τ * (1 - T₂ / τ)

private theorem speciesThermalBregman_def (i : Fin n_s) (T₁ T₂ : ℝ) :
    speciesThermalBregman mix i T₁ T₂ =
      ∫ τ in T₂..T₁, speciesCv mix i τ * (1 - T₂ / τ) := rfl

private theorem continuous_speciesCv (i : Fin n_s) :
    Continuous (fun τ : ℝ ↦ speciesCv mix i τ) := by
  have h : (fun τ : ℝ ↦ speciesCv mix i τ) =
      fun τ : ℝ ↦ (∑ k, mix.cpCoeff i k * τ ^ (k : ℕ)) - speciesGasConst mix i := by
    ext τ; rw [speciesCv_def, speciesCp_def]
  rw [h]
  fun_prop

private theorem speciesThermalBregman_eq (i : Fin n_s) {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    speciesThermalBregman mix i T₁ T₂ =
      (speciesInternalEnergy mix i T₁ - speciesInternalEnergy mix i T₂) -
        T₂ * (speciesStandardEntropy mix i T₁ - speciesStandardEntropy mix i T₂ -
          speciesGasConst mix i * Real.log (T₁ / T₂)) := by
  let F : ℝ → ℝ := fun τ ↦
    (speciesInternalEnergy mix i τ - speciesInternalEnergy mix i T₂) -
      T₂ * (speciesStandardEntropy mix i τ - speciesStandardEntropy mix i T₂ -
        speciesGasConst mix i * Real.log (τ / T₂))
  have hcont : ContinuousOn (fun τ : ℝ ↦ speciesCv mix i τ * (1 - T₂ / τ)) (Set.uIcc T₂ T₁) := by
    refine ContinuousOn.mul ?_ (continuousOn_const.sub (continuousOn_const.div continuousOn_id ?_))
    · exact (continuous_speciesCv mix i).continuousOn
    · intro τ hτ
      rw [Set.mem_uIcc] at hτ
      rcases hτ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hT₂.trans_le h1).ne'
      · exact (hT₁.trans_le h1).ne'
  have hderiv : ∀ τ ∈ Set.uIcc T₂ T₁,
      HasDerivAt F (speciesCv mix i τ * (1 - T₂ / τ)) τ := by
    intro τ hτ
    rw [Set.mem_uIcc] at hτ
    have hτpos : 0 < τ := by
      rcases hτ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hT₂.trans_le h1
      · exact hT₁.trans_le h1
    have h1 : HasDerivAt (fun t ↦ speciesInternalEnergy mix i t - speciesInternalEnergy mix i T₂)
        (speciesCv mix i τ) τ := (hasDerivAt_speciesInternalEnergy mix i τ).sub_const _
    have hlog : HasDerivAt (fun t ↦ Real.log (t / T₂)) (τ⁻¹) τ := by
      have hdiv : HasDerivAt (fun t ↦ t / T₂) (1 / T₂) τ := (hasDerivAt_id τ).div_const T₂
      refine ((Real.hasDerivAt_log (div_pos hτpos hT₂).ne').comp τ hdiv).congr_deriv ?_
      field_simp [hτpos.ne', hT₂.ne']
    have h2 : HasDerivAt
        (fun t ↦ T₂ * (speciesStandardEntropy mix i t - speciesStandardEntropy mix i T₂ -
          speciesGasConst mix i * Real.log (t / T₂)))
        (T₂ * (speciesCp mix i τ / τ - speciesGasConst mix i * τ⁻¹)) τ :=
      (((hasDerivAt_speciesStandardEntropy mix i hτpos).sub_const _).sub
        (hlog.const_mul (speciesGasConst mix i))).const_mul T₂
    refine (h1.sub h2).congr_deriv ?_
    rw [speciesCv_def]
    field_simp [hτpos.ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [speciesThermalBregman_def, hftc]
  dsimp only [F]
  rw [div_self hT₂.ne', Real.log_one]
  ring

private theorem speciesThermalBregman_nonneg (i : Fin n_s) {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    0 ≤ speciesThermalBregman mix i T₁ T₂ := by
  rw [speciesThermalBregman_def]
  rcases le_total T₂ T₁ with hle | hle
  · refine intervalIntegral.integral_nonneg hle fun τ hτ ↦ ?_
    have hτpos : 0 < τ := hT₂.trans_le hτ.1
    exact mul_nonneg (speciesCv_pos mix i hτpos.le).le
      (sub_nonneg.mpr ((div_le_one hτpos).mpr hτ.1))
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hle fun τ hτ ↦ ?_
    have hτpos : 0 < τ := hT₁.trans_le hτ.1
    have heq : -(speciesCv mix i τ * (1 - T₂ / τ)) = speciesCv mix i τ * (T₂ / τ - 1) := by ring
    rw [heq]
    exact mul_nonneg (speciesCv_pos mix i hτpos.le).le
      (sub_nonneg.mpr ((one_le_div hτpos).mpr hτ.2))

private theorem speciesThermalBregman_eq_zero_iff (i : Fin n_s) {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    speciesThermalBregman mix i T₁ T₂ = 0 ↔ T₁ = T₂ := by
  constructor
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < speciesThermalBregman mix i T₁ T₂ := by
        rw [speciesThermalBregman_def, intervalIntegral.integral_symm,
          ← intervalIntegral.integral_neg]
        have hcont : ContinuousOn (fun τ : ℝ ↦ -(speciesCv mix i τ * (1 - T₂ / τ)))
            (Set.Icc T₁ T₂) := by
          refine (ContinuousOn.mul ?_
            (continuousOn_const.sub (continuousOn_const.div continuousOn_id ?_))).neg
          · exact (continuous_speciesCv mix i).continuousOn
          · intro τ hτ; exact (hT₁.trans_le hτ.1).ne'
        refine intervalIntegral.intervalIntegral_pos_of_pos_on
          (hcont.intervalIntegrable_of_Icc hlt.le) ?_ hlt
        intro τ hτ
        have hτpos : 0 < τ := hT₁.trans hτ.1
        have hrew : -(speciesCv mix i τ * (1 - T₂ / τ)) = speciesCv mix i τ * (T₂ / τ - 1) := by
          ring
        rw [hrew]
        exact mul_pos (speciesCv_pos mix i hτpos.le) (sub_pos.mpr ((one_lt_div hτpos).mpr hτ.2))
      linarith
    · have hpos : 0 < speciesThermalBregman mix i T₁ T₂ := by
        rw [speciesThermalBregman_def]
        have hcont : ContinuousOn (fun τ : ℝ ↦ speciesCv mix i τ * (1 - T₂ / τ))
            (Set.Icc T₂ T₁) := by
          refine ContinuousOn.mul ?_
            (continuousOn_const.sub (continuousOn_const.div continuousOn_id ?_))
          · exact (continuous_speciesCv mix i).continuousOn
          · intro τ hτ; exact (hT₂.trans_le hτ.1).ne'
        refine intervalIntegral.intervalIntegral_pos_of_pos_on
          (hcont.intervalIntegrable_of_Icc hgt.le) ?_ hgt
        intro τ hτ
        have hτpos : 0 < τ := hT₂.trans hτ.1
        exact mul_pos (speciesCv_pos mix i hτpos.le) (sub_pos.mpr ((div_lt_one hτpos).mpr hτ.1))
      linarith
  · rintro rfl
    simp [speciesThermalBregman_def]

/-- Concentration relative-entropy summand
$R^0 C_{1,i}(C_{2,i}/C_{1,i} - 1 - \log(C_{2,i}/C_{1,i}))$ (with limit $R^0 C_{2,i}$ at
$C_{1,i} = 0$). -/
noncomputable def concRelEntropyTerm (R0 c₁ c₂ : ℝ) : ℝ :=
  if c₁ = 0 then R0 * c₂ else R0 * c₁ * (c₂ / c₁ - 1 - Real.log (c₂ / c₁))

private theorem concRelEntropyTerm_def (R0 c₁ c₂ : ℝ) :
    concRelEntropyTerm R0 c₁ c₂ =
      if c₁ = 0 then R0 * c₂ else R0 * c₁ * (c₂ / c₁ - 1 - Real.log (c₂ / c₁)) := rfl

private theorem concRelEntropyTerm_nonneg {R0 c₁ c₂ : ℝ}
    (hR0 : 0 < R0) (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂) :
    0 ≤ concRelEntropyTerm R0 c₁ c₂ := by
  rw [concRelEntropyTerm_def]
  split_ifs with h0
  · exact mul_nonneg hR0.le hc₂.le
  · have hc₁pos : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm h0)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hc₂ hc₁pos)
    exact mul_nonneg (mul_nonneg hR0.le hc₁pos.le) (by linarith)

private theorem concRelEntropyTerm_eq_zero_iff {R0 c₁ c₂ : ℝ}
    (hR0 : 0 < R0) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    concRelEntropyTerm R0 c₁ c₂ = 0 ↔ c₁ = c₂ := by
  simp only [concRelEntropyTerm_def, hc₁.ne', ↓reduceIte]
  have hrc : 0 < R0 * c₁ := mul_pos hR0 hc₁
  have hdiv : 0 < c₂ / c₁ := div_pos hc₂ hc₁
  constructor
  · intro heq
    have h0 : c₂ / c₁ - 1 - Real.log (c₂ / c₁) = 0 := (mul_eq_zero.mp heq).resolve_left hrc.ne'
    have hdiv_eq : c₂ / c₁ = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos hdiv hne
      linarith
    exact ((div_eq_one_iff_eq hc₁.ne').mp hdiv_eq).symm
  · rintro rfl
    rw [div_self hc₁.ne', Real.log_one]
    ring

/-- Exact Bregman divergence identity for $U(y) = -\rho s(y)$ and $\mathsf{v}(y)$ (`entropyVars`)
on admissible states $y_1$ and strict interior states $y_2$. -/
theorem mathEntropy_bregman_eq
    {y₁ y₂ : State d n_s} (hy₁ : IsAdmissibleState mix y₁)
    (hy₂ : IsStrictAdmissibleState mix y₂) :
    mathEntropy mix y₁ - mathEntropy mix y₂ - entropyVars mix y₂ ⬝ᵥ (y₁ - y₂) =
      density mix y₁ / (2 * temperature mix y₂) *
        ∑ k : Fin d, (velocity mix y₁ k - velocity mix y₂ k) ^ 2 +
      ∑ i : Fin n_s, partialDensity mix y₁ i / temperature mix y₂ *
        speciesThermalBregman mix i (temperature mix y₁) (temperature mix y₂) +
      ∑ i : Fin n_s, concRelEntropyTerm mix.R0 (stateConc y₁ i) (stateConc y₂ i) := by
  obtain ⟨hC₁, hρ₁, hu₁⟩ := (isAdmissibleState_iff mix y₁).mp hy₁
  obtain ⟨hC₂, _⟩ := (isStrictAdmissibleState_iff mix y₂).mp hy₂
  have hy₂_adm := hy₂.isAdmissibleState mix
  obtain ⟨hC₂', hρ₂, hu₂⟩ := (isAdmissibleState_iff mix y₂).mp hy₂_adm
  set T₁ := temperature mix y₁
  set T₂ := temperature mix y₂
  have hT₁ : 0 < T₁ := hy₁.temperature_pos mix
  have hT₂ : 0 < T₂ := hy₂_adm.temperature_pos mix
  have hv_dot :
      entropyVars mix y₂ ⬝ᵥ (y₁ - y₂) =
        (∑ k : Fin d, (velocity mix y₂ k / T₂) * (stateMomentum y₁ k - stateMomentum y₂ k)) +
        (-T₂⁻¹) * (stateTotalEnergy y₁ - stateTotalEnergy y₂) +
        ∑ i : Fin n_s,
          (mix.W i * ((speciesGibbs mix y₂ i - (1 / 2 : ℝ) * ∑ k : Fin d, velocity mix y₂ k ^ 2) /
            T₂)) * (stateConc y₁ i - stateConc y₂ i) := by
    rw [state_dotProduct_eq]
    simp only [stateMomentum_entropyVars, stateTotalEnergy_entropyVars, stateConc_entropyVars]
    simp only [stateMomentum_apply, stateTotalEnergy_apply, stateConc_apply, Pi.sub_apply]
    rfl
  have hE₁ : stateTotalEnergy y₁ =
      (∑ i : Fin n_s, partialDensity mix y₁ i * speciesInternalEnergy mix i T₁) +
        (∑ k : Fin d, stateMomentum y₁ k ^ 2) / (2 * density mix y₁) := by
    have h1 := internalEnergyDensity_eq_sum mix hC₁ hρ₁ hu₁
    rw [internalEnergyDensity_def, kineticEnergyDensity_def] at h1
    linarith
  have hE₂ : stateTotalEnergy y₂ =
      (∑ i : Fin n_s, partialDensity mix y₂ i * speciesInternalEnergy mix i T₂) +
        (∑ k : Fin d, stateMomentum y₂ k ^ 2) / (2 * density mix y₂) := by
    have h2 := internalEnergyDensity_eq_sum mix hC₂' hρ₂ hu₂
    rw [internalEnergyDensity_def, kineticEnergyDensity_def] at h2
    linarith
  have hMom₁ : ∀ k : Fin d, stateMomentum y₁ k = density mix y₁ * velocity mix y₁ k := fun k ↦ by
    rw [velocity_apply, mul_div_cancel₀ _ hρ₁.ne']
  have hMom₂ : ∀ k : Fin d, stateMomentum y₂ k = density mix y₂ * velocity mix y₂ k := fun k ↦ by
    rw [velocity_apply, mul_div_cancel₀ _ hρ₂.ne']
  have hKin₁ : (∑ k : Fin d, stateMomentum y₁ k ^ 2) / (2 * density mix y₁) =
      (1 / 2 : ℝ) * density mix y₁ * ∑ k : Fin d, velocity mix y₁ k ^ 2 := by
    simp_rw [hMom₁, mul_pow, ← Finset.mul_sum]
    field_simp [hρ₁.ne']
  have hKin₂ : (∑ k : Fin d, stateMomentum y₂ k ^ 2) / (2 * density mix y₂) =
      (1 / 2 : ℝ) * density mix y₂ * ∑ k : Fin d, velocity mix y₂ k ^ 2 := by
    simp_rw [hMom₂, mul_pow, ← Finset.mul_sum]
    field_simp [hρ₂.ne']
  rw [mathEntropy_def, volumetricEntropy_def, mathEntropy_def, volumetricEntropy_def, hv_dot,
    hE₁, hE₂, hKin₁, hKin₂]
  simp_rw [hMom₁, hMom₂]
  have hvel_part :
      (∑ k : Fin d, (velocity mix y₂ k / T₂) *
        (density mix y₁ * velocity mix y₁ k - density mix y₂ * velocity mix y₂ k)) -
      T₂⁻¹ * ((1 / 2 : ℝ) * density mix y₁ * ∑ k : Fin d, velocity mix y₁ k ^ 2 -
        (1 / 2 : ℝ) * density mix y₂ * ∑ k : Fin d, velocity mix y₂ k ^ 2) -
      (∑ i : Fin n_s, (mix.W i * (((1 / 2 : ℝ) * ∑ k : Fin d, velocity mix y₂ k ^ 2) / T₂)) *
        (stateConc y₁ i - stateConc y₂ i)) =
      -(density mix y₁ / (2 * T₂) * ∑ k : Fin d, (velocity mix y₁ k - velocity mix y₂ k) ^ 2) := by
    have hconc_sum :
        (∑ i : Fin n_s, (mix.W i * (((1 / 2 : ℝ) * ∑ k : Fin d, velocity mix y₂ k ^ 2) / T₂)) *
          (stateConc y₁ i - stateConc y₂ i)) =
        ((1 / 2 : ℝ) * ∑ k : Fin d, velocity mix y₂ k ^ 2) / T₂ *
          (density mix y₁ - density mix y₂) := by
      simp only [density_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_v :
        (∑ k : Fin d, (velocity mix y₂ k / T₂) *
          (density mix y₁ * velocity mix y₁ k - density mix y₂ * velocity mix y₂ k)) =
        (density mix y₁ / T₂) * (∑ k : Fin d, velocity mix y₁ k * velocity mix y₂ k) -
          (density mix y₂ / T₂) * (∑ k : Fin d, velocity mix y₂ k ^ 2) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hsq :
        (∑ k : Fin d, (velocity mix y₁ k - velocity mix y₂ k) ^ 2) =
        (∑ k : Fin d, velocity mix y₁ k ^ 2) -
          2 * (∑ k : Fin d, velocity mix y₁ k * velocity mix y₂ k) +
          (∑ k : Fin d, velocity mix y₂ k ^ 2) := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
        ← Finset.mul_sum]
    rw [hconc_sum, hsum_v, hsq]
    field_simp [hT₂.ne']
    ring
  have hspec_part :
      (-∑ i : Fin n_s, partialDensity mix y₁ i * speciesEntropy mix y₁ i) -
      (-∑ i : Fin n_s, partialDensity mix y₂ i * speciesEntropy mix y₂ i) +
      T₂⁻¹ * ((∑ i : Fin n_s, partialDensity mix y₁ i * speciesInternalEnergy mix i T₁) -
        (∑ i : Fin n_s, partialDensity mix y₂ i * speciesInternalEnergy mix i T₂)) -
      (∑ i : Fin n_s, (mix.W i * (speciesGibbs mix y₂ i / T₂)) * (stateConc y₁ i -
        stateConc y₂ i)) =
      (∑ i : Fin n_s, partialDensity mix y₁ i / T₂ * speciesThermalBregman mix i T₁ T₂) +
      (∑ i : Fin n_s, concRelEntropyTerm mix.R0 (stateConc y₁ i) (stateConc y₂ i)) := by
    have hterm : ∀ i : Fin n_s,
        -(partialDensity mix y₁ i * speciesEntropy mix y₁ i) +
          partialDensity mix y₂ i * speciesEntropy mix y₂ i +
          (T₂⁻¹ * (partialDensity mix y₁ i * speciesInternalEnergy mix i T₁) -
            T₂⁻¹ * (partialDensity mix y₂ i * speciesInternalEnergy mix i T₂)) -
          mix.W i * (speciesGibbs mix y₂ i / T₂) * (stateConc y₁ i - stateConc y₂ i) =
        partialDensity mix y₁ i / T₂ * speciesThermalBregman mix i T₁ T₂ +
          concRelEntropyTerm mix.R0 (stateConc y₁ i) (stateConc y₂ i) := by
      intro i
      rw [speciesThermalBregman_eq mix i hT₁ hT₂]
      have hWgas : mix.W i * speciesGasConst mix i = mix.R0 := weight_mul_speciesGasConst mix i
      have hGibbs₂ : speciesGibbs mix y₂ i =
          speciesEnthalpy mix i T₂ - T₂ * speciesEntropy mix y₂ i := speciesGibbs_apply mix y₂ i
      have hEnth₂ : speciesEnthalpy mix i T₂ =
          speciesInternalEnergy mix i T₂ + speciesGasConst mix i * T₂ := by
        rw [speciesInternalEnergy_def]; ring
      by_cases hc₁ : stateConc y₁ i = 0
      · simp only [partialDensity_apply, hc₁, mul_zero, zero_mul, neg_zero, zero_div,
          concRelEntropyTerm_def, ↓reduceIte]
        rw [hGibbs₂, hEnth₂]
        have hR0' : mix.W i * (speciesGasConst mix i * T₂) / T₂ = mix.R0 := by
          calc mix.W i * (speciesGasConst mix i * T₂) / T₂
              = (mix.W i * speciesGasConst mix i) * (T₂ / T₂) := by ring
            _ = mix.R0 * 1 := by rw [hWgas, div_self hT₂.ne']
            _ = mix.R0 := mul_one _
        calc (0 : ℝ) + mix.W i * stateConc y₂ i * speciesEntropy mix y₂ i +
              (0 - T₂⁻¹ * (mix.W i * stateConc y₂ i * speciesInternalEnergy mix i T₂)) -
              mix.W i * ((speciesInternalEnergy mix i T₂ + speciesGasConst mix i * T₂ -
                T₂ * speciesEntropy mix y₂ i) / T₂) * (0 - stateConc y₂ i)
            = (mix.W i * (speciesGasConst mix i * T₂) / T₂) * stateConc y₂ i +
                (T₂ / T₂ - 1) * (mix.W i * stateConc y₂ i * speciesEntropy mix y₂ i) := by
                  field_simp [hT₂.ne']; ring
          _ = 0 + mix.R0 * stateConc y₂ i := by rw [hR0', div_self hT₂.ne']; ring
      · have hc₁pos : 0 < stateConc y₁ i := lt_of_le_of_ne (hC₁ i) (Ne.symm hc₁)
        have hc₂pos : 0 < stateConc y₂ i := hC₂ i
        simp only [concRelEntropyTerm_def, hc₁, ↓reduceIte, partialDensity_apply]
        have hlog_rel :
            speciesEntropy mix y₂ i - speciesEntropy mix y₁ i =
              -(speciesStandardEntropy mix i T₁ - speciesStandardEntropy mix i T₂ -
                speciesGasConst mix i * Real.log (T₁ / T₂)) -
              speciesGasConst mix i * Real.log (stateConc y₂ i / stateConc y₁ i) := by
          simp_rw [speciesEntropy_apply]
          have h1 : Real.log (stateConc y₂ i * mix.R0 * T₂ / mix.Pref) =
              Real.log (stateConc y₂ i) + Real.log mix.R0 + Real.log T₂ - Real.log mix.Pref := by
            rw [Real.log_div (mul_pos (mul_pos hc₂pos mix.hR0) hT₂).ne' mix.hPref.ne',
              Real.log_mul (mul_pos hc₂pos mix.hR0).ne' hT₂.ne',
              Real.log_mul hc₂pos.ne' mix.hR0.ne']
          have h2 : Real.log (stateConc y₁ i * mix.R0 * T₁ / mix.Pref) =
              Real.log (stateConc y₁ i) + Real.log mix.R0 + Real.log T₁ - Real.log mix.Pref := by
            rw [Real.log_div (mul_pos (mul_pos hc₁pos mix.hR0) hT₁).ne' mix.hPref.ne',
              Real.log_mul (mul_pos hc₁pos mix.hR0).ne' hT₁.ne',
              Real.log_mul hc₁pos.ne' mix.hR0.ne']
          rw [h1, h2, Real.log_div hT₁.ne' hT₂.ne', Real.log_div hc₂pos.ne' hc₁pos.ne']
          ring
        rw [hGibbs₂, hEnth₂]
        calc -(mix.W i * stateConc y₁ i * speciesEntropy mix y₁ i) +
              mix.W i * stateConc y₂ i * speciesEntropy mix y₂ i +
              (T₂⁻¹ * (mix.W i * stateConc y₁ i * speciesInternalEnergy mix i T₁) -
                T₂⁻¹ * (mix.W i * stateConc y₂ i * speciesInternalEnergy mix i T₂)) -
              mix.W i * ((speciesInternalEnergy mix i T₂ + speciesGasConst mix i * T₂ -
                T₂ * speciesEntropy mix y₂ i) / T₂) * (stateConc y₁ i - stateConc y₂ i)
            = mix.W i * stateConc y₁ i * (speciesEntropy mix y₂ i - speciesEntropy mix y₁ i) +
                mix.W i * stateConc y₁ i / T₂ *
                  (speciesInternalEnergy mix i T₁ - speciesInternalEnergy mix i T₂) +
                (mix.W i * speciesGasConst mix i) * (stateConc y₂ i - stateConc y₁ i) := by
                field_simp [hT₂.ne']; ring
          _ = mix.W i * stateConc y₁ i / T₂ *
                ((speciesInternalEnergy mix i T₁ - speciesInternalEnergy mix i T₂) -
                  T₂ * (speciesStandardEntropy mix i T₁ - speciesStandardEntropy mix i T₂ -
                    speciesGasConst mix i * Real.log (T₁ / T₂))) +
                mix.R0 * stateConc y₁ i *
                  (stateConc y₂ i / stateConc y₁ i - 1 -
                    Real.log (stateConc y₂ i / stateConc y₁ i)) := by
                rw [hlog_rel, ← hWgas]
                field_simp [hT₂.ne', hc₁pos.ne']
                ring
    rw [sub_neg_eq_add, ← Finset.sum_neg_distrib, mul_sub, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hterm i
  have hsum_gibbs :
      (∑ i : Fin n_s,
        mix.W i * ((speciesGibbs mix y₂ i - (1 / 2 : ℝ) * ∑ k : Fin d, velocity mix y₂ k ^ 2) /
          T₂) * (stateConc y₁ i - stateConc y₂ i)) =
      (∑ i : Fin n_s, (mix.W i * (speciesGibbs mix y₂ i / T₂)) *
          (stateConc y₁ i - stateConc y₂ i)) -
        (∑ i : Fin n_s, (mix.W i * (((1 / 2 : ℝ) * ∑ k : Fin d, velocity mix y₂ k ^ 2) / T₂)) *
          (stateConc y₁ i - stateConc y₂ i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [hvel_part, hspec_part, hsum_gibbs]

/-- Nonnegativity of the Bregman divergence of $U = -\rho s$ for
$y_1 \in \mathrm{IsAdmissibleState}$ and $y_2 \in \mathrm{IsStrictAdmissibleState}$. -/
theorem mathEntropy_bregman_nonneg
    {y₁ y₂ : State d n_s} (hy₁ : IsAdmissibleState mix y₁)
    (hy₂ : IsStrictAdmissibleState mix y₂) :
    0 ≤ mathEntropy mix y₁ - mathEntropy mix y₂ - entropyVars mix y₂ ⬝ᵥ (y₁ - y₂) := by
  obtain ⟨hC₁, hρ₁, _⟩ := (isAdmissibleState_iff mix y₁).mp hy₁
  obtain ⟨hC₂, _⟩ := (isStrictAdmissibleState_iff mix y₂).mp hy₂
  rw [mathEntropy_bregman_eq mix hy₁ hy₂]
  have hT₁ : 0 < temperature mix y₁ := hy₁.temperature_pos mix
  have hT₂ : 0 < temperature mix y₂ := (hy₂.isAdmissibleState mix).temperature_pos mix
  have h1 : 0 ≤ density mix y₁ / (2 * temperature mix y₂) *
      ∑ k : Fin d, (velocity mix y₁ k - velocity mix y₂ k) ^ 2 :=
    mul_nonneg (div_nonneg hρ₁.le (by positivity)) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
  have h2 : 0 ≤ ∑ i : Fin n_s, partialDensity mix y₁ i / temperature mix y₂ *
      speciesThermalBregman mix i (temperature mix y₁) (temperature mix y₂) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (div_nonneg (mul_nonneg (mix.hW i).le (hC₁ i)) hT₂.le)
      (speciesThermalBregman_nonneg mix i hT₁ hT₂)
  have h3 : 0 ≤ ∑ i : Fin n_s, concRelEntropyTerm mix.R0 (stateConc y₁ i) (stateConc y₂ i) :=
    Finset.sum_nonneg fun i _ ↦ concRelEntropyTerm_nonneg mix.hR0 (hC₁ i) (hC₂ i)
  linarith

private def restrictMixture {m : ℕ} (e : Fin m ↪ Fin n_s) : ThermallyPerfectMixture m where
  R0 := mix.R0
  Tref := mix.Tref
  Pref := mix.Pref
  W j := mix.W (e j)
  href j := mix.href (e j)
  sref j := mix.sref (e j)
  np := mix.np
  cpCoeff j k := mix.cpCoeff (e j) k
  hR0 := mix.hR0
  hTref := mix.hTref
  hPref := mix.hPref
  hW j := mix.hW (e j)
  hCv j := mix.hCv (e j)

private def restrictState {m : ℕ} (e : Fin m ↪ Fin n_s) (y : State d n_s) : State d m :=
  mkState (stateMomentum y) (stateTotalEnergy y) (fun j ↦ stateConc y (e j))

private theorem stateMomentum_restrictState {m : ℕ} (e : Fin m ↪ Fin n_s) (y : State d n_s)
    (k : Fin d) : stateMomentum (restrictState e y) k = stateMomentum y k :=
  stateMomentum_mkState _ _ _ k

private theorem stateTotalEnergy_restrictState {m : ℕ} (e : Fin m ↪ Fin n_s) (y : State d n_s) :
    stateTotalEnergy (restrictState e y) = stateTotalEnergy y :=
  stateTotalEnergy_mkState _ _ _

private theorem stateConc_restrictState {m : ℕ} (e : Fin m ↪ Fin n_s) (y : State d n_s)
    (j : Fin m) : stateConc (restrictState e y) j = stateConc y (e j) :=
  stateConc_mkState _ _ _ j

private theorem restrictState_add {m : ℕ} (e : Fin m ↪ Fin n_s) (y₁ y₂ : State d n_s) :
    restrictState e (y₁ + y₂) = restrictState e y₁ + restrictState e y₂ := by
  have hmom {k : ℕ} (a b : State d k) (i : Fin d) :
      stateMomentum (a + b) i = stateMomentum a i + stateMomentum b i := by
    simp only [stateMomentum_apply, Pi.add_apply]
  have hetot {k : ℕ} (a b : State d k) :
      stateTotalEnergy (a + b) = stateTotalEnergy a + stateTotalEnergy b := by
    simp only [stateTotalEnergy_apply, Pi.add_apply]
  have hconc {k : ℕ} (a b : State d k) (i : Fin k) :
      stateConc (a + b) i = stateConc a i + stateConc b i := by
    simp only [stateConc_apply, Pi.add_apply]
  refine state_ext (fun k ↦ ?_) ?_ (fun j ↦ ?_)
  · rw [stateMomentum_restrictState, hmom, hmom, stateMomentum_restrictState,
      stateMomentum_restrictState]
  · rw [stateTotalEnergy_restrictState, hetot, hetot, stateTotalEnergy_restrictState,
      stateTotalEnergy_restrictState]
  · rw [stateConc_restrictState, hconc, hconc, stateConc_restrictState, stateConc_restrictState]

private theorem restrictState_smul {m : ℕ} (e : Fin m ↪ Fin n_s) (a : ℝ) (y : State d n_s) :
    restrictState e (a • y) = a • restrictState e y := by
  have hmom {k : ℕ} (c : ℝ) (b : State d k) (i : Fin d) :
      stateMomentum (c • b) i = c * stateMomentum b i := by
    simp only [stateMomentum_apply, Pi.smul_apply, smul_eq_mul]
  have hetot {k : ℕ} (c : ℝ) (b : State d k) :
      stateTotalEnergy (c • b) = c * stateTotalEnergy b := by
    simp only [stateTotalEnergy_apply, Pi.smul_apply, smul_eq_mul]
  have hconc {k : ℕ} (c : ℝ) (b : State d k) (i : Fin k) :
      stateConc (c • b) i = c * stateConc b i := by
    simp only [stateConc_apply, Pi.smul_apply, smul_eq_mul]
  refine state_ext (fun k ↦ ?_) ?_ (fun j ↦ ?_)
  · rw [stateMomentum_restrictState, hmom, hmom, stateMomentum_restrictState]
  · rw [stateTotalEnergy_restrictState, hetot, hetot, stateTotalEnergy_restrictState]
  · rw [stateConc_restrictState, hconc, hconc, stateConc_restrictState]

private theorem density_restrictState {m : ℕ} (e : Fin m ↪ Fin n_s) {y : State d n_s}
    (hzero : ∀ i : Fin n_s, i ∉ Finset.univ.map e → stateConc y i = 0) :
    density (restrictMixture mix e) (restrictState e y) = density mix y := by
  simp only [density_apply, stateConc_restrictState]
  have hW : ∀ j : Fin m, (restrictMixture mix e).W j = mix.W (e j) := fun _ ↦ rfl
  simp_rw [hW]
  rw [← Finset.sum_map Finset.univ e (fun i ↦ mix.W i * stateConc y i)]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  simp [hzero i hi]

private theorem shiftedInternalEnergyDensity_restrictState {m : ℕ} (e : Fin m ↪ Fin n_s)
    {y : State d n_s} (hzero : ∀ i : Fin n_s, i ∉ Finset.univ.map e → stateConc y i = 0) :
    shiftedInternalEnergyDensity (restrictMixture mix e) (restrictState e y) =
      shiftedInternalEnergyDensity mix y := by
  rw [shiftedInternalEnergyDensity_def, shiftedInternalEnergyDensity_def,
    density_restrictState mix e hzero]
  simp only [stateTotalEnergy_restrictState, stateMomentum_restrictState, stateConc_restrictState]
  congr 1
  have hterm : ∀ j : Fin m,
      (restrictMixture mix e).W j * stateConc y (e j) *
        internalEnergyCoeff (restrictMixture mix e) j 0 =
      mix.W (e j) * stateConc y (e j) * internalEnergyCoeff mix (e j) 0 := fun _ ↦ rfl
  simp_rw [hterm]
  rw [← Finset.sum_map Finset.univ e
    (fun i ↦ mix.W i * stateConc y i * internalEnergyCoeff mix i 0)]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  simp [hzero i hi]

private theorem temperature_restrictState {m : ℕ} (e : Fin m ↪ Fin n_s)
    {y : State d n_s} (hy : IsAdmissibleState mix y)
    (hzero : ∀ i : Fin n_s, i ∉ Finset.univ.map e → stateConc y i = 0) :
    temperature (restrictMixture mix e) (restrictState e y) = temperature mix y := by
  obtain ⟨hC, hρ, hu⟩ := (isAdmissibleState_iff mix y).mp hy
  have hC' : ∀ j : Fin m, 0 ≤ stateConc (restrictState e y) j := fun j ↦ by
    rw [stateConc_restrictState]; exact hC (e j)
  have hρ' : 0 < density (restrictMixture mix e) (restrictState e y) := by
    rw [density_restrictState mix e hzero]; exact hρ
  have hu' : 0 < shiftedInternalEnergyDensity (restrictMixture mix e) (restrictState e y) := by
    rw [shiftedInternalEnergyDensity_restrictState mix e hzero]; exact hu
  refine temperature_eq_of_sensibleEnergy (restrictMixture mix e) hC' hρ' hu'
    (hy.temperature_pos mix) ?_
  rw [shiftedInternalEnergyDensity_restrictState mix e hzero,
    ← sensibleEnergyAtTemp_temperature mix hC hρ hu]
  simp only [sensibleEnergyAtTemp_def, partialDensity_apply, stateConc_restrictState]
  have hu_eq : ∀ j : Fin m,
      (restrictMixture mix e).W j * stateConc y (e j) *
        (speciesInternalEnergy (restrictMixture mix e) j (temperature mix y) -
          internalEnergyCoeff (restrictMixture mix e) j 0) =
      mix.W (e j) * stateConc y (e j) *
        (speciesInternalEnergy mix (e j) (temperature mix y) -
          internalEnergyCoeff mix (e j) 0) := fun _ ↦ rfl
  simp_rw [hu_eq]
  rw [← Finset.sum_map Finset.univ e
    (fun i ↦ mix.W i * stateConc y i *
      (speciesInternalEnergy mix i (temperature mix y) - internalEnergyCoeff mix i 0))]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  simp [hzero i hi]

private theorem mathEntropy_restrictState {m : ℕ} (e : Fin m ↪ Fin n_s)
    {y : State d n_s} (hy : IsAdmissibleState mix y)
    (hzero : ∀ i : Fin n_s, i ∉ Finset.univ.map e → stateConc y i = 0) :
    mathEntropy (restrictMixture mix e) (restrictState e y) = mathEntropy mix y := by
  have hT := temperature_restrictState mix e hy hzero
  simp only [mathEntropy_def, volumetricEntropy_def, partialDensity_apply, speciesEntropy_apply,
    stateConc_restrictState]
  rw [hT]
  congr 1
  have hs_eq : ∀ j : Fin m,
      (restrictMixture mix e).W j * stateConc y (e j) *
        (speciesStandardEntropy (restrictMixture mix e) j (temperature mix y) -
          speciesGasConst (restrictMixture mix e) j *
            Real.log (stateConc y (e j) * (restrictMixture mix e).R0 * temperature mix y /
              (restrictMixture mix e).Pref)) =
      mix.W (e j) * stateConc y (e j) *
        (speciesStandardEntropy mix (e j) (temperature mix y) -
          speciesGasConst mix (e j) *
            Real.log (stateConc y (e j) * mix.R0 * temperature mix y / mix.Pref)) := fun _ ↦ rfl
  simp_rw [hs_eq]
  rw [← Finset.sum_map Finset.univ e
    (fun i ↦ mix.W i * stateConc y i *
      (speciesStandardEntropy mix i (temperature mix y) -
        speciesGasConst mix i *
          Real.log (stateConc y i * mix.R0 * temperature mix y / mix.Pref)))]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  simp [hzero i hi]

/-- Mathematical entropy $U(y) = -\rho s(y)$ is convex on the boundary-inclusive admissible
domain $\{y \mid C_i \ge 0,\; \rho > 0,\; \rho u^* > 0\}$. -/
theorem convexOn_mathEntropy :
    ConvexOn ℝ {y : State d n_s | IsAdmissibleState mix y} (mathEntropy mix) := by
  refine ⟨convex_isAdmissibleState mix, fun y₁ hy₁ y₃ hy₃ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | hapos
  · simp only [zero_add] at hab; subst hab; simp
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · simp only [add_zero] at hab; subst hab; simp
  obtain ⟨hC₁, hρ₁, hu₁⟩ := (isAdmissibleState_iff mix y₁).mp hy₁
  obtain ⟨hC₃, hρ₃, hu₃⟩ := (isAdmissibleState_iff mix y₃).mp hy₃
  set y₂ := a • y₁ + b • y₃
  have hy₂ : IsAdmissibleState mix y₂ := convex_isAdmissibleState mix hy₁ hy₃ ha hb hab
  obtain ⟨_, hρ₂, hu₂⟩ := (isAdmissibleState_iff mix y₂).mp hy₂
  let S : Finset (Fin n_s) :=
    Finset.univ.filter (fun i : Fin n_s ↦ 0 < stateConc y₁ i ∨ 0 < stateConc y₃ i)
  let e : Fin S.card ↪ Fin n_s := (S.orderEmbOfFin rfl).toEmbedding
  have hmapS : Finset.univ.map e = S := Finset.map_orderEmbOfFin_univ S rfl
  have hz₁ : ∀ i : Fin n_s, i ∉ Finset.univ.map e → stateConc y₁ i = 0 := by
    intro i hi
    rw [hmapS] at hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hi
    exact le_antisymm hi.1 (hC₁ i)
  have hz₃ : ∀ i : Fin n_s, i ∉ Finset.univ.map e → stateConc y₃ i = 0 := by
    intro i hi
    rw [hmapS] at hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hi
    exact le_antisymm hi.2 (hC₃ i)
  have hz₂ : ∀ i : Fin n_s, i ∉ Finset.univ.map e → stateConc y₂ i = 0 := by
    intro i hi
    dsimp only [y₂]
    rw [stateConc_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ← stateConc_apply y₁ i, ← stateConc_apply y₃ i, hz₁ i hi, hz₃ i hi]
    ring
  let mixS := restrictMixture mix e
  let y₁S := restrictState e y₁
  let y₂S := restrictState e y₂
  let y₃S := restrictState e y₃
  have hy₁S : IsAdmissibleState mixS y₁S := by
    refine (isAdmissibleState_iff mixS y₁S).mpr ⟨fun j ↦ ?_, ?_, ?_⟩
    · simp only [y₁S, restrictState, stateConc_mkState]; exact hC₁ (e j)
    · rw [density_restrictState mix e hz₁]; exact hρ₁
    · rw [shiftedInternalEnergyDensity_restrictState mix e hz₁]; exact hu₁
  have hy₃S : IsAdmissibleState mixS y₃S := by
    refine (isAdmissibleState_iff mixS y₃S).mpr ⟨fun j ↦ ?_, ?_, ?_⟩
    · simp only [y₃S, restrictState, stateConc_mkState]; exact hC₃ (e j)
    · rw [density_restrictState mix e hz₃]; exact hρ₃
    · rw [shiftedInternalEnergyDensity_restrictState mix e hz₃]; exact hu₃
  have hy₂S : IsStrictAdmissibleState mixS y₂S := by
    refine (isStrictAdmissibleState_iff mixS y₂S).mpr ⟨fun j ↦ ?_, ?_, ?_⟩
    · have hjmem : e j ∈ S := by
        have h : e j ∈ Finset.univ.map e := Finset.mem_map_of_mem e (Finset.mem_univ j)
        rwa [hmapS] at h
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjmem
      have hconc_eq : stateConc y₂S j = a * stateConc y₁ (e j) + b * stateConc y₃ (e j) := by
        dsimp only [y₂S, y₂]
        rw [stateConc_restrictState, stateConc_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, ← stateConc_apply y₁ (e j), ← stateConc_apply y₃ (e j)]
      rw [hconc_eq]
      rcases hjmem with h1 | h3
      · exact add_pos_of_pos_of_nonneg (mul_pos hapos h1) (mul_nonneg hb (hC₃ (e j)))
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hC₁ (e j))) (mul_pos hbpos h3)
    · rw [density_restrictState mix e hz₂]; exact hρ₂
    · rw [shiftedInternalEnergyDensity_restrictState mix e hz₂]; exact hu₂
  have hb1 := mathEntropy_bregman_nonneg mixS hy₁S hy₂S
  have hb3 := mathEntropy_bregman_nonneg mixS hy₃S hy₂S
  have hy₂S_eq : y₂S = a • y₁S + b • y₃S := by
    dsimp only [y₂S, y₂, y₁S, y₃S]
    rw [restrictState_add, restrictState_smul, restrictState_smul]
  have hlin : entropyVars mixS y₂S ⬝ᵥ (a • (y₁S - y₂S) + b • (y₃S - y₂S)) = 0 := by
    have hvec : a • (y₁S - y₂S) + b • (y₃S - y₂S) = 0 := by
      ext idx
      have hidx : y₂S idx = a * y₁S idx + b * y₃S idx := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hy₂S_eq idx
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      calc a * (y₁S idx - y₂S idx) + b * (y₃S idx - y₂S idx)
          = (a * y₁S idx + b * y₃S idx) - (a + b) * y₂S idx := by ring
        _ = y₂S idx - 1 * y₂S idx := by rw [← hidx, hab]
        _ = 0 := by ring
    rw [hvec, dotProduct_zero]
  have hcomb_breg :
      0 ≤ a * (mathEntropy mixS y₁S - mathEntropy mixS y₂S -
          entropyVars mixS y₂S ⬝ᵥ (y₁S - y₂S)) +
        b * (mathEntropy mixS y₃S - mathEntropy mixS y₂S -
          entropyVars mixS y₂S ⬝ᵥ (y₃S - y₂S)) :=
    add_nonneg (mul_nonneg ha hb1) (mul_nonneg hb hb3)
  have hdot_comb :
      a * (entropyVars mixS y₂S ⬝ᵥ (y₁S - y₂S)) +
        b * (entropyVars mixS y₂S ⬝ᵥ (y₃S - y₂S)) =
      entropyVars mixS y₂S ⬝ᵥ (a • (y₁S - y₂S) + b • (y₃S - y₂S)) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hfinal :
      0 ≤ a * mathEntropy mixS y₁S + b * mathEntropy mixS y₃S - mathEntropy mixS y₂S := by
    calc 0 ≤ a * (mathEntropy mixS y₁S - mathEntropy mixS y₂S -
              entropyVars mixS y₂S ⬝ᵥ (y₁S - y₂S)) +
            b * (mathEntropy mixS y₃S - mathEntropy mixS y₂S -
              entropyVars mixS y₂S ⬝ᵥ (y₃S - y₂S)) := hcomb_breg
      _ = a * mathEntropy mixS y₁S + b * mathEntropy mixS y₃S - (a + b) * mathEntropy mixS y₂S -
            (a * (entropyVars mixS y₂S ⬝ᵥ (y₁S - y₂S)) +
              b * (entropyVars mixS y₂S ⬝ᵥ (y₃S - y₂S))) := by ring
      _ = a * mathEntropy mixS y₁S + b * mathEntropy mixS y₃S - mathEntropy mixS y₂S := by
            rw [hab, one_mul, hdot_comb, hlin, sub_zero]
  rw [mathEntropy_restrictState mix e hy₁ hz₁, mathEntropy_restrictState mix e hy₃ hz₃,
    mathEntropy_restrictState mix e hy₂ hz₂] at hfinal
  simp only [smul_eq_mul]
  linarith

/-- Mathematical entropy $U(y) = -\rho s(y)$ is strictly convex on the strict interior domain
$\{y \mid C_i > 0,\; \rho > 0,\; \rho u^* > 0\}$. -/
theorem strictConvexOn_mathEntropy [NeZero n_s] :
    StrictConvexOn ℝ {y : State d n_s | IsStrictAdmissibleState mix y} (mathEntropy mix) := by
  refine ⟨convex_isStrictAdmissibleState mix, fun y₁ hy₁ y₃ hy₃ hne a b ha hb hab ↦ ?_⟩
  obtain ⟨hC₁_pos, _⟩ := (isStrictAdmissibleState_iff mix y₁).mp hy₁
  set y₂ := a • y₁ + b • y₃
  have hy₂ : IsStrictAdmissibleState mix y₂ :=
    convex_isStrictAdmissibleState mix hy₁ hy₃ ha.le hb.le hab
  obtain ⟨hC₂_pos, _⟩ := (isStrictAdmissibleState_iff mix y₂).mp hy₂
  have hy₁_adm : IsAdmissibleState mix y₁ := hy₁.isAdmissibleState mix
  have hy₃_adm : IsAdmissibleState mix y₃ := hy₃.isAdmissibleState mix
  have hy₂_adm : IsAdmissibleState mix y₂ := hy₂.isAdmissibleState mix
  obtain ⟨hC₁, hρ₁, hu₁⟩ := (isAdmissibleState_iff mix y₁).mp hy₁_adm
  obtain ⟨_, hρ₂, hu₂⟩ := (isAdmissibleState_iff mix y₂).mp hy₂_adm
  have hb1 := mathEntropy_bregman_nonneg mix hy₁_adm hy₂
  have hb3 := mathEntropy_bregman_nonneg mix hy₃_adm hy₂
  have hlin : entropyVars mix y₂ ⬝ᵥ (a • (y₁ - y₂) + b • (y₃ - y₂)) = 0 := by
    have hvec : a • (y₁ - y₂) + b • (y₃ - y₂) = 0 := by
      ext idx
      have hidx : y₂ idx = a * y₁ idx + b * y₃ idx := rfl
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      calc a * (y₁ idx - y₂ idx) + b * (y₃ idx - y₂ idx)
          = (a * y₁ idx + b * y₃ idx) - (a + b) * y₂ idx := by ring
        _ = y₂ idx - 1 * y₂ idx := by rw [← hidx, hab]
        _ = 0 := by ring
    rw [hvec, dotProduct_zero]
  by_contra hle
  push Not at hle
  simp only [smul_eq_mul] at hle
  have hdot_comb :
      a * (entropyVars mix y₂ ⬝ᵥ (y₁ - y₂)) + b * (entropyVars mix y₂ ⬝ᵥ (y₃ - y₂)) =
        entropyVars mix y₂ ⬝ᵥ (a • (y₁ - y₂) + b • (y₃ - y₂)) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hsum_le :
      a * (mathEntropy mix y₁ - mathEntropy mix y₂ - entropyVars mix y₂ ⬝ᵥ (y₁ - y₂)) +
        b * (mathEntropy mix y₃ - mathEntropy mix y₂ - entropyVars mix y₂ ⬝ᵥ (y₃ - y₂)) ≤ 0 := by
    have hrew :
        a * (mathEntropy mix y₁ - mathEntropy mix y₂ - entropyVars mix y₂ ⬝ᵥ (y₁ - y₂)) +
          b * (mathEntropy mix y₃ - mathEntropy mix y₂ - entropyVars mix y₂ ⬝ᵥ (y₃ - y₂)) =
        a * mathEntropy mix y₁ + b * mathEntropy mix y₃ - (a + b) * mathEntropy mix y₂ -
          (a * (entropyVars mix y₂ ⬝ᵥ (y₁ - y₂)) +
            b * (entropyVars mix y₂ ⬝ᵥ (y₃ - y₂))) := by ring
    rw [hrew, hab, one_mul, hdot_comb, hlin, sub_zero]
    linarith
  have hb1_zero : mathEntropy mix y₁ - mathEntropy mix y₂ -
      entropyVars mix y₂ ⬝ᵥ (y₁ - y₂) = 0 := by
    have hmul0 : a * (mathEntropy mix y₁ - mathEntropy mix y₂ -
        entropyVars mix y₂ ⬝ᵥ (y₁ - y₂)) = 0 := by
      have : 0 ≤ b * (mathEntropy mix y₃ - mathEntropy mix y₂ -
          entropyVars mix y₂ ⬝ᵥ (y₃ - y₂)) := mul_nonneg hb.le hb3
      have : 0 ≤ a * (mathEntropy mix y₁ - mathEntropy mix y₂ -
          entropyVars mix y₂ ⬝ᵥ (y₁ - y₂)) := mul_nonneg ha.le hb1
      linarith
    exact (mul_eq_zero.mp hmul0).resolve_left ha.ne'
  rw [mathEntropy_bregman_eq mix hy₁_adm hy₂] at hb1_zero
  have hT₁ := hy₁_adm.temperature_pos mix
  have hT₂ := hy₂_adm.temperature_pos mix
  have ht1_nn : 0 ≤ density mix y₁ / (2 * temperature mix y₂) *
      ∑ k : Fin d, (velocity mix y₁ k - velocity mix y₂ k) ^ 2 :=
    mul_nonneg (div_nonneg hρ₁.le (by positivity)) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
  have ht2_nn : 0 ≤ ∑ i : Fin n_s, partialDensity mix y₁ i / temperature mix y₂ *
      speciesThermalBregman mix i (temperature mix y₁) (temperature mix y₂) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (div_nonneg (mul_nonneg (mix.hW i).le (hC₁ i)) hT₂.le)
      (speciesThermalBregman_nonneg mix i hT₁ hT₂)
  have ht3_nn : 0 ≤ ∑ i : Fin n_s, concRelEntropyTerm mix.R0 (stateConc y₁ i) (stateConc y₂ i) :=
    Finset.sum_nonneg fun i _ ↦ concRelEntropyTerm_nonneg mix.hR0 (hC₁ i) (hC₂_pos i)
  have ht1_0 : density mix y₁ / (2 * temperature mix y₂) *
      ∑ k : Fin d, (velocity mix y₁ k - velocity mix y₂ k) ^ 2 = 0 := by linarith
  have ht2_0 : ∑ i : Fin n_s, partialDensity mix y₁ i / temperature mix y₂ *
      speciesThermalBregman mix i (temperature mix y₁) (temperature mix y₂) = 0 := by linarith
  have ht3_0 : ∑ i : Fin n_s, concRelEntropyTerm mix.R0 (stateConc y₁ i) (stateConc y₂ i) = 0 := by
    linarith
  have hC_eq : ∀ i : Fin n_s, stateConc y₁ i = stateConc y₂ i := fun i ↦ by
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      concRelEntropyTerm_nonneg mix.hR0 (hC₁ j) (hC₂_pos j)).mp ht3_0 i (Finset.mem_univ i)
    exact (concRelEntropyTerm_eq_zero_iff mix.hR0 (hC₁_pos i) (hC₂_pos i)).mp hi0
  have hvel_eq : ∀ k : Fin d, velocity mix y₁ k = velocity mix y₂ k := fun k ↦ by
    have hsum0 : (∑ m : Fin d, (velocity mix y₁ m - velocity mix y₂ m) ^ 2) = 0 :=
      (mul_eq_zero.mp ht1_0).resolve_left (div_pos hρ₁ (by positivity)).ne'
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sq_nonneg _).mp hsum0 k
      (Finset.mem_univ k)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hk0)
  have hT_eq : temperature mix y₁ = temperature mix y₂ := by
    obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin n_s))
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (div_nonneg (mul_nonneg (mix.hW j).le (hC₁ j)) hT₂.le)
        (speciesThermalBregman_nonneg mix j hT₁ hT₂)).mp ht2_0 i₀ (Finset.mem_univ i₀)
    have hρi₀ : 0 < partialDensity mix y₁ i₀ / temperature mix y₂ :=
      div_pos (mul_pos (mix.hW i₀) (hC₁_pos i₀)) hT₂
    have hbreg0 : speciesThermalBregman mix i₀ (temperature mix y₁) (temperature mix y₂) = 0 :=
      (mul_eq_zero.mp hi0).resolve_left hρi₀.ne'
    exact (speciesThermalBregman_eq_zero_iff mix i₀ hT₁ hT₂).mp hbreg0
  have hy₁_eq_y₂ : y₁ = y₂ := by
    have hρeq : density mix y₁ = density mix y₂ := by
      simp only [density_apply]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hC_eq i]
    have hmom_eq : ∀ k : Fin d, stateMomentum y₁ k = stateMomentum y₂ k := fun k ↦ by
      have hk := hvel_eq k
      rw [velocity_apply, velocity_apply, hρeq] at hk
      calc stateMomentum y₁ k
          = stateMomentum y₁ k / density mix y₂ * density mix y₂ :=
              (div_mul_cancel₀ _ hρ₂.ne').symm
        _ = stateMomentum y₂ k / density mix y₂ * density mix y₂ := by rw [hk]
        _ = stateMomentum y₂ k := div_mul_cancel₀ _ hρ₂.ne'
    refine state_ext hmom_eq ?_ hC_eq
    have hu1 := internalEnergyDensity_eq_sum mix hC₁ hρ₁ hu₁
    have hu2 := internalEnergyDensity_eq_sum mix
      ((isAdmissibleState_iff mix y₂).mp hy₂_adm).1 hρ₂ hu₂
    have hueq : internalEnergyDensity mix y₁ = internalEnergyDensity mix y₂ := by
      rw [hu1, hu2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [partialDensity_apply, hC_eq i, hT_eq]
    rw [internalEnergyDensity_def, internalEnergyDensity_def, kineticEnergyDensity_def,
      kineticEnergyDensity_def] at hueq
    simp_rw [hmom_eq, hρeq] at hueq
    linarith
  apply hne
  ext idx
  have hidx : y₁ idx - (a * y₁ idx + b * y₃ idx) = 0 :=
    congrFun (sub_eq_zero.mpr hy₁_eq_y₂) idx
  have hb0 : b * (y₁ idx - y₃ idx) = 0 := by linear_combination hidx + y₁ idx * hab
  exact eq_of_sub_eq_zero ((mul_eq_zero.mp hb0).resolve_left hb.ne')

/-- Entropy constraint function $\chi_\sigma(y) = \rho(y) s(y) - \rho(y) \sigma$
(Section 5.2, line 1366). -/
noncomputable def entropyConstraint (σ : ℝ) (y : State d n_s) : ℝ :=
  volumetricEntropy mix y - density mix y * σ

theorem entropyConstraint_def (σ : ℝ) (y : State d n_s) :
    entropyConstraint mix σ y = volumetricEntropy mix y - density mix y * σ := by rfl

theorem entropyConstraint_eq_density_mul_sub {σ : ℝ} {y : State d n_s}
    (hρ : density mix y ≠ 0) :
    entropyConstraint mix σ y = density mix y * (specificEntropy mix y - σ) := by
  rw [entropyConstraint_def, volumetricEntropy_eq_density_mul_specificEntropy mix hρ]
  ring

/-- Concavity of $\chi_\sigma(y) = \rho s(y) - \rho(y)\sigma$ on the boundary-inclusive admissible
domain $\{y \mid C_i \ge 0,\; \rho > 0,\; \rho u^* > 0\}$. -/
theorem concaveOn_entropyConstraint (σ : ℝ) :
    ConcaveOn ℝ {y : State d n_s | IsAdmissibleState mix y} (entropyConstraint mix σ) := by
  refine ⟨convex_isAdmissibleState mix, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  have hconv := (convexOn_mathEntropy mix).2 hy₁ hy₂ ha hb hab
  simp only [entropyConstraint_def, mathEntropy_def, density_add, density_smul,
    smul_eq_mul] at hconv ⊢
  linarith

end MathEntropyConvexity

end Papers.arxiv_2211_16254
