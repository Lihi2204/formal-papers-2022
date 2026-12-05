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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2211_16254.Thermodynamics
public import Papers.arxiv_2211_16254.EntropyVariables
public import Papers.arxiv_2211_16254.EntropyConvexity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Supporting Lemmas on Specific Entropy (Appendix A)

Formalizes Appendix A of Eric J. Ching,
Ryan F. Johnson, and Andrew D. Kercher, *"Positivity-preserving and entropy-bounded discontinuous
Galerkin method for the chemically reacting, compressible Euler equations. Part I: The
one-dimensional case"* (`arXiv:2211.16254`, *J. Comput. Phys.* 505 (2024) 112881) under standard
Lean axioms.

## Main declarations

* `continuousOn_temperature_of_admissible`: continuity of the implicit mixture temperature $T(y)$
  on the boundary-inclusive admissible domain `IsAdmissibleState`.
* `continuousOn_entropyConstraint_of_admissible`: continuity of the entropy constraint function
  $\chi_\sigma(y) = \rho s(y) - \rho(y)\sigma$ on `IsAdmissibleState` (including boundary states
  where species concentrations $C_i$ vanish).
* `quasi_concavity_specificEntropy`: Lemma 1,
  strict quasi-concavity of $s(y)$ on `IsStrictAdmissibleState`.
* `specificEntropy_convexComb_ge_min`: boundary-inclusive quasi-concavity bound for $s(y)$ on
  `IsAdmissibleState`.
* `specificEntropy_finset_sum_ge_min`: discrete weighted quadrature form of Lemma 2.
* `specificEntropy_intervalAverage_ge_min`: continuous interval-average form of Lemma 2.

## Source correspondence

* `manuscript_pt1.tex`:
  - Appendix A:
    - Lemma  (lines 2907–2933):
      `quasi_concavity_specificEntropy`, `specificEntropy_convexComb_ge_min`.
    - Lemma  (lines 2934–2954):
      `specificEntropy_finset_sum_ge_min`, `specificEntropy_intervalAverage_ge_min`.

## Formalization Notes

None.
-/

public section

open Filter Set MeasureTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2211_16254

section SpecificEntropyLemmas

variable {d n_s : ℕ} (mix : ThermallyPerfectMixture n_s)

/-! ### 1. Continuity of Temperature and Entropy Constraint on Admissible States -/

private theorem continuous_stateConc (i : Fin n_s) :
    Continuous (fun z : State d n_s ↦ stateConc z i) := by
  simp_rw [stateConc_apply]
  fun_prop

private theorem continuous_density :
    Continuous (density mix : State d n_s → ℝ) := by
  have heq : (density mix : State d n_s → ℝ) =
      fun z ↦ ∑ i : Fin n_s, mix.W i * z ⟨d + 1 + (i : ℕ), by omega⟩ := by
    ext z
    simp only [density_apply, stateConc_apply]
  rw [heq]
  fun_prop

private theorem continuous_sensibleEnergyAtTemp_left (T : ℝ) :
    Continuous (fun z : State d n_s ↦ sensibleEnergyAtTemp mix z T) := by
  simp_rw [sensibleEnergyAtTemp_def, partialDensity_apply, stateConc_apply]
  fun_prop

private theorem continuousOn_shiftedInternalEnergyDensity_of_density_ne
    (S : Set (State d n_s)) (hS : ∀ z ∈ S, density mix z ≠ 0) :
    ContinuousOn (shiftedInternalEnergyDensity mix) S := by
  have heq : (shiftedInternalEnergyDensity mix : State d n_s → ℝ) = fun z ↦
      z ⟨d, by omega⟩ - (∑ k : Fin d, (z ⟨(k : ℕ), by omega⟩) ^ 2) /
        (2 * ∑ i : Fin n_s, mix.W i * z ⟨d + 1 + (i : ℕ), by omega⟩) -
        ∑ i : Fin n_s, mix.W i * z ⟨d + 1 + (i : ℕ), by omega⟩ *
          internalEnergyCoeff mix i 0 := by
    ext z
    simp only [shiftedInternalEnergyDensity_def, stateTotalEnergy_apply, stateMomentum_apply,
      stateConc_apply, density_apply]
  have hρ_ne : ∀ z ∈ S, 2 * ∑ i : Fin n_s, mix.W i * z ⟨d + 1 + (i : ℕ), by omega⟩ ≠ 0 := by
    intro z hz
    simpa only [density_apply, stateConc_apply] using mul_ne_zero two_ne_zero (hS z hz)
  rw [heq]
  fun_prop (disch := assumption)

private theorem continuousOn_shiftedInternalEnergyDensity_of_admissible :
    ContinuousOn (shiftedInternalEnergyDensity mix)
      {z : State d n_s | IsAdmissibleState mix z} :=
  continuousOn_shiftedInternalEnergyDensity_of_density_ne mix _ fun z hz ↦
    ((isAdmissibleState_iff mix z).mp hz).2.1.ne'

/-- Continuity of the implicitly defined mixture temperature $T(y)$ on the boundary-inclusive
admissible domain $\{y \mid C_i \ge 0,\; \rho > 0,\; \rho u^* > 0\}$. -/
theorem continuousOn_temperature_of_admissible :
    ContinuousOn (temperature mix) {z : State d n_s | IsAdmissibleState mix z} := by
  let S : Set (State d n_s) := {z : State d n_s | IsAdmissibleState mix z}
  intro z₀ hz₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨hC₀, hρ₀, hu₀⟩ := (isAdmissibleState_iff mix z₀).mp hz₀
  set T₀ := temperature mix z₀
  have hT₀ : 0 < T₀ := temperature_pos_of_admissible mix hC₀ hρ₀ hu₀
  set T₁ := max (T₀ / 2) (T₀ - ε)
  set T₂ := T₀ + ε
  have hT₁_pos : 0 < T₁ := lt_of_lt_of_le (half_pos hT₀) (le_max_left _ _)
  have hT₁_lt : T₁ < T₀ := max_lt (half_lt_self hT₀) (sub_lt_self T₀ hε)
  have hT₀_lt : T₀ < T₂ := lt_add_of_pos_right T₀ hε
  have hT₂_pos : 0 < T₂ := hT₀.trans hT₀_lt
  have hmono₀ := strictMonoOn_sensibleEnergyAtTemp mix hC₀ hρ₀
  have hu₁ : sensibleEnergyAtTemp mix z₀ T₁ < shiftedInternalEnergyDensity mix z₀ := by
    rw [← sensibleEnergyAtTemp_temperature mix hC₀ hρ₀ hu₀]
    exact hmono₀ hT₁_pos.le hT₀.le hT₁_lt
  have hu₂ : shiftedInternalEnergyDensity mix z₀ < sensibleEnergyAtTemp mix z₀ T₂ := by
    rw [← sensibleEnergyAtTemp_temperature mix hC₀ hρ₀ hu₀]
    exact hmono₀ hT₀.le hT₂_pos.le hT₀_lt
  have hcont_u : ContinuousWithinAt (shiftedInternalEnergyDensity mix) S z₀ :=
    continuousOn_shiftedInternalEnergyDensity_of_admissible mix z₀ hz₀
  have hcont_e₁ : ContinuousWithinAt (fun z ↦ sensibleEnergyAtTemp mix z T₁) S z₀ :=
    (continuous_sensibleEnergyAtTemp_left mix T₁).continuousWithinAt
  have hcont_e₂ : ContinuousWithinAt (fun z ↦ sensibleEnergyAtTemp mix z T₂) S z₀ :=
    (continuous_sensibleEnergyAtTemp_left mix T₂).continuousWithinAt
  have hev₁ : ∀ᶠ z in 𝓝[S] z₀,
      sensibleEnergyAtTemp mix z T₁ < shiftedInternalEnergyDensity mix z :=
    hcont_e₁.tendsto.eventually_lt hcont_u.tendsto hu₁
  have hev₂ : ∀ᶠ z in 𝓝[S] z₀,
      shiftedInternalEnergyDensity mix z < sensibleEnergyAtTemp mix z T₂ :=
    hcont_u.tendsto.eventually_lt hcont_e₂.tendsto hu₂
  filter_upwards [self_mem_nhdsWithin, hev₁, hev₂] with z hz hlt₁ hlt₂
  obtain ⟨hC, hρ, hu⟩ := (isAdmissibleState_iff mix z).mp hz
  set T := temperature mix z
  have hT : 0 < T := temperature_pos_of_admissible mix hC hρ hu
  have hTeq : sensibleEnergyAtTemp mix z T = shiftedInternalEnergyDensity mix z :=
    sensibleEnergyAtTemp_temperature mix hC hρ hu
  have hmono := strictMonoOn_sensibleEnergyAtTemp mix hC hρ
  have hT_gt : T₁ < T := by
    by_contra hle
    exact (hlt₁.trans_eq hTeq.symm).not_ge (hmono.monotoneOn hT.le hT₁_pos.le (not_lt.mp hle))
  have hT_lt : T < T₂ := by
    by_contra hle
    exact (hTeq.symm ▸ hlt₂).not_ge (hmono.monotoneOn hT₂_pos.le hT.le (not_lt.mp hle))
  rw [Real.dist_eq, abs_sub_lt_iff]
  have hT₁_ge : T₀ - ε ≤ T₁ := le_max_right _ _
  exact ⟨by linarith, by linarith⟩

private theorem continuousOn_speciesStandardEntropy (i : Fin n_s) :
    ContinuousOn (speciesStandardEntropy mix i) (Set.Ioi 0) := by
  have hlog : ContinuousOn (fun T : ℝ ↦ Real.log (T / mix.Tref)) (Set.Ioi 0) := by
    refine Real.continuousOn_log.comp (continuousOn_id.div_const mix.Tref) fun T hT ↦ ?_
    exact (div_pos hT mix.hTref).ne'
  have hsum : Continuous (fun T : ℝ ↦ ∑ k ∈ Finset.Ico 1 (mix.np + 1),
      if h : k < mix.np + 1 then mix.cpCoeff i ⟨k, h⟩ / (k : ℝ) * (T ^ k - mix.Tref ^ k)
      else 0) := by
    refine Finset.induction_on (Finset.Ico 1 (mix.np + 1)) (by simp [continuous_const]) ?_
    intro k s hk hs
    simp only [Finset.sum_insert hk]
    refine Continuous.add ?_ hs
    split_ifs <;> fun_prop
  have heq : speciesStandardEntropy mix i = fun T : ℝ ↦
      mix.sref i + mix.cpCoeff i ⟨0, Nat.succ_pos _⟩ * Real.log (T / mix.Tref) +
        ∑ k ∈ Finset.Ico 1 (mix.np + 1),
          if h : k < mix.np + 1 then mix.cpCoeff i ⟨k, h⟩ / (k : ℝ) * (T ^ k - mix.Tref ^ k)
          else 0 := by
    ext T
    exact speciesStandardEntropy_def mix i T
  rw [heq]
  exact ((continuousOn_const.add (continuousOn_const.mul hlog)).add hsum.continuousOn)

private theorem partialDensity_mul_speciesEntropy_eq {z : State d n_s}
    (hz : IsAdmissibleState mix z) (i : Fin n_s) :
    partialDensity mix z i * speciesEntropy mix z i =
      mix.W i * stateConc z i * speciesStandardEntropy mix i (temperature mix z) -
        mix.R0 * (stateConc z i * Real.log (stateConc z i) +
          stateConc z i * Real.log (mix.R0 * temperature mix z / mix.Pref)) := by
  obtain ⟨hC, hρ, hu⟩ := (isAdmissibleState_iff mix z).mp hz
  have hT : 0 < temperature mix z := temperature_pos_of_admissible mix hC hρ hu
  have ha : 0 < mix.R0 * temperature mix z / mix.Pref :=
    div_pos (mul_pos mix.hR0 hT) mix.hPref
  rw [partialDensity_apply, speciesEntropy_apply]
  by_cases hc : stateConc z i = 0
  · simp [hc]
  · have hmul : stateConc z i * mix.R0 * temperature mix z / mix.Pref =
        stateConc z i * (mix.R0 * temperature mix z / mix.Pref) := by ring
    rw [hmul, Real.log_mul hc ha.ne']
    have hW : mix.W i * speciesGasConst mix i = mix.R0 := weight_mul_speciesGasConst mix i
    calc mix.W i * stateConc z i *
          (speciesStandardEntropy mix i (temperature mix z) -
            speciesGasConst mix i *
              (Real.log (stateConc z i) + Real.log (mix.R0 * temperature mix z / mix.Pref)))
        = mix.W i * stateConc z i * speciesStandardEntropy mix i (temperature mix z) -
            (mix.W i * speciesGasConst mix i) * (stateConc z i * Real.log (stateConc z i) +
              stateConc z i * Real.log (mix.R0 * temperature mix z / mix.Pref)) := by ring
      _ = mix.W i * stateConc z i * speciesStandardEntropy mix i (temperature mix z) -
            mix.R0 * (stateConc z i * Real.log (stateConc z i) +
              stateConc z i * Real.log (mix.R0 * temperature mix z / mix.Pref)) := by rw [hW]

/-- Continuity of the entropy constraint function $\chi_\sigma(y) = \rho s(y) - \rho(y)\sigma$ on
the boundary-inclusive admissible domain $\{y \mid C_i \ge 0,\; \rho > 0,\; \rho u^* > 0\}$,
including boundary states where some species concentrations $C_i$ vanish. -/
theorem continuousOn_entropyConstraint_of_admissible (m_s : ℝ) :
    ContinuousOn (entropyConstraint mix m_s) {z : State d n_s | IsAdmissibleState mix z} := by
  let S : Set (State d n_s) := {z : State d n_s | IsAdmissibleState mix z}
  have hT_cont : ContinuousOn (temperature mix) S := continuousOn_temperature_of_admissible mix
  have hT_pos : ∀ z ∈ S, temperature mix z ∈ Set.Ioi 0 := fun z hz ↦ by
    obtain ⟨hC, hρ, hu⟩ := (isAdmissibleState_iff mix z).mp hz
    exact temperature_pos_of_admissible mix hC hρ hu
  have hlogT_cont : ContinuousOn
      (fun z : State d n_s ↦ Real.log (mix.R0 * temperature mix z / mix.Pref)) S := by
    refine Real.continuousOn_log.comp
      (((continuousOn_const.mul hT_cont).div_const mix.Pref)) fun z hz ↦ ?_
    exact (div_pos (mul_pos mix.hR0 (hT_pos z hz)) mix.hPref).ne'
  let g : State d n_s → ℝ := fun z ↦
    (∑ i : Fin n_s,
      (mix.W i * stateConc z i * speciesStandardEntropy mix i (temperature mix z) -
        mix.R0 * (stateConc z i * Real.log (stateConc z i) +
          stateConc z i * Real.log (mix.R0 * temperature mix z / mix.Pref)))) -
      density mix z * m_s
  have hg_cont : ContinuousOn g S := by
    refine ContinuousOn.sub ?_ ((continuous_density mix).continuousOn.mul continuousOn_const)
    refine Finset.induction_on (Finset.univ : Finset (Fin n_s))
      (by simp [continuousOn_const]) ?_
    intro i s hi hs
    simp only [Finset.sum_insert hi]
    refine ContinuousOn.add ?_ hs
    have hs_cont : ContinuousOn
        (fun z : State d n_s ↦ speciesStandardEntropy mix i (temperature mix z)) S :=
      (continuousOn_speciesStandardEntropy mix i).comp hT_cont hT_pos
    have hmul_log_cont : ContinuousOn
        (fun z : State d n_s ↦ stateConc z i * Real.log (stateConc z i)) S :=
      (Real.continuous_mul_log.comp (continuous_stateConc i)).continuousOn
    have hCi_cont : ContinuousOn (fun z : State d n_s ↦ stateConc z i) S :=
      (continuous_stateConc i).continuousOn
    exact ((continuousOn_const.mul hCi_cont).mul hs_cont).sub
      (continuousOn_const.mul (hmul_log_cont.add (hCi_cont.mul hlogT_cont)))
  refine hg_cont.congr fun z hz ↦ ?_
  rw [entropyConstraint_def, volumetricEntropy_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ partialDensity_mul_speciesEntropy_eq mix hz i

/-! ### 2. Lemma 1: Quasi-Concavity of Specific Entropy -/

/-- Lemma 1: strict quasi-concavity of specific
entropy $s(y)$ on the strict interior admissible domain $\{y \mid C_i > 0,\; \rho u^* > 0\}$. -/
theorem quasi_concavity_specificEntropy [NeZero n_s]
    {y₁ y₂ : State d n_s} (hy₁ : IsStrictAdmissibleState mix y₁)
    (hy₂ : IsStrictAdmissibleState mix y₂) (hne : y₁ ≠ y₂)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    min (specificEntropy mix y₁) (specificEntropy mix y₂) <
      specificEntropy mix (β • y₁ + (1 - β) • y₂) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hy₁_adm := (isAdmissibleState_iff mix y₁).mp (hy₁.isAdmissibleState mix)
  have hy₂_adm := (isAdmissibleState_iff mix y₂).mp (hy₂.isAdmissibleState mix)
  have hyβ := (isAdmissibleState_iff mix (β • y₁ + (1 - β) • y₂)).mp
    ((convex_isStrictAdmissibleState mix hy₁ hy₂ hβ₀.le h1β.le (by ring)).isAdmissibleState mix)
  have hstrict := (strictConvexOn_mathEntropy mix).2 hy₁ hy₂ hne hβ₀ h1β (by ring)
  simp only [mathEntropy_def, smul_eq_mul] at hstrict
  rw [volumetricEntropy_eq_density_mul_specificEntropy mix hy₁_adm.2.1.ne',
    volumetricEntropy_eq_density_mul_specificEntropy mix hy₂_adm.2.1.ne',
    volumetricEntropy_eq_density_mul_specificEntropy mix hyβ.2.1.ne'] at hstrict
  set m := min (specificEntropy mix y₁) (specificEntropy mix y₂)
  have hm₁ : m ≤ specificEntropy mix y₁ := min_le_left _ _
  have hm₂ : m ≤ specificEntropy mix y₂ := min_le_right _ _
  have hρβ : density mix (β • y₁ + (1 - β) • y₂) =
      β * density mix y₁ + (1 - β) * density mix y₂ := by
    rw [density_add, density_smul, density_smul]
  have h1 : β * (density mix y₁ * m) ≤ β * (density mix y₁ * specificEntropy mix y₁) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm₁ hy₁_adm.2.1.le) hβ₀.le
  have h2 : (1 - β) * (density mix y₂ * m) ≤
      (1 - β) * (density mix y₂ * specificEntropy mix y₂) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm₂ hy₂_adm.2.1.le) h1β.le
  have hlt : density mix (β • y₁ + (1 - β) • y₂) * m <
      density mix (β • y₁ + (1 - β) • y₂) * specificEntropy mix (β • y₁ + (1 - β) • y₂) := by
    rw [hρβ] at hstrict ⊢
    linarith
  exact lt_of_mul_lt_mul_left hlt hyβ.2.1.le

/-- Boundary-inclusive quasi-concavity bound for specific entropy $s(y)$ on
`IsAdmissibleState`. -/
theorem specificEntropy_convexComb_ge_min
    {y₁ y₂ : State d n_s} (hy₁ : IsAdmissibleState mix y₁)
    (hy₂ : IsAdmissibleState mix y₂) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    min (specificEntropy mix y₁) (specificEntropy mix y₂) ≤
      specificEntropy mix (β • y₁ + (1 - β) • y₂) := by
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁
  have hy₁' := (isAdmissibleState_iff mix y₁).mp hy₁
  have hy₂' := (isAdmissibleState_iff mix y₂).mp hy₂
  have hyβ := (isAdmissibleState_iff mix (β • y₁ + (1 - β) • y₂)).mp
    (convex_isAdmissibleState mix hy₁ hy₂ hβ₀ h1β (by ring))
  set σ := min (specificEntropy mix y₁) (specificEntropy mix y₂)
  have hχ₁ : 0 ≤ entropyConstraint mix σ y₁ := by
    rw [entropyConstraint_eq_density_mul_sub mix hy₁'.2.1.ne']
    exact mul_nonneg hy₁'.2.1.le (sub_nonneg.mpr (min_le_left _ _))
  have hχ₂ : 0 ≤ entropyConstraint mix σ y₂ := by
    rw [entropyConstraint_eq_density_mul_sub mix hy₂'.2.1.ne']
    exact mul_nonneg hy₂'.2.1.le (sub_nonneg.mpr (min_le_right _ _))
  have hconc := (concaveOn_entropyConstraint mix σ).2 hy₁ hy₂ hβ₀ h1β (by ring)
  simp only [smul_eq_mul] at hconc
  rw [entropyConstraint_eq_density_mul_sub mix hyβ.2.1.ne'] at hconc
  have hnonneg : 0 ≤ density mix (β • y₁ + (1 - β) • y₂) *
      (specificEntropy mix (β • y₁ + (1 - β) • y₂) - σ) := by
    nlinarith
  have hsub : 0 ≤ specificEntropy mix (β • y₁ + (1 - β) • y₂) - σ :=
    nonneg_of_mul_nonneg_right hnonneg hyβ.2.1
  linarith

/-! ### 3. Lemma 2: Specific Entropy of Solution Average -/

/-- Discrete quadrature form of Lemma 2:
if $w_q \ge 0$, $\sum_{q \in s} w_q = 1$, $y_q \in \mathrm{IsAdmissibleState}$, and
$m_s \le s(y_q)$ for all $q \in s$, then $\sum_{q \in s} w_q y_q \in \mathrm{IsAdmissibleState}$
and $m_s \le s(\sum_{q \in s} w_q y_q)$. -/
theorem specificEntropy_finset_sum_ge_min {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (y : ι → State d n_s) (m_s : ℝ)
    (hw₀ : ∀ q ∈ s, 0 ≤ w q) (hw₁ : ∑ q ∈ s, w q = 1)
    (hy : ∀ q ∈ s, IsAdmissibleState mix (y q))
    (hm : ∀ q ∈ s, m_s ≤ specificEntropy mix (y q)) :
    IsAdmissibleState mix (∑ q ∈ s, w q • y q) ∧
      m_s ≤ specificEntropy mix (∑ q ∈ s, w q • y q) := by
  have hyAvg : IsAdmissibleState mix (∑ q ∈ s, w q • y q) :=
    (convex_isAdmissibleState mix).sum_mem hw₀ hw₁ hy
  have hyAvg' := (isAdmissibleState_iff mix (∑ q ∈ s, w q • y q)).mp hyAvg
  have hconv := (ConcaveOn.neg (concaveOn_entropyConstraint mix m_s)).map_sum_le hw₀ hw₁ hy
  simp only [Pi.neg_apply, smul_eq_mul, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at hconv
  have hsum_nn : 0 ≤ ∑ q ∈ s, w q * entropyConstraint mix m_s (y q) := by
    refine Finset.sum_nonneg fun q hq ↦ ?_
    have hyq := (isAdmissibleState_iff mix (y q)).mp (hy q hq)
    rw [entropyConstraint_eq_density_mul_sub mix hyq.2.1.ne']
    exact mul_nonneg (hw₀ q hq) (mul_nonneg hyq.2.1.le (sub_nonneg.mpr (hm q hq)))
  have hχ_nn : 0 ≤ entropyConstraint mix m_s (∑ q ∈ s, w q • y q) := hsum_nn.trans hconv
  rw [entropyConstraint_eq_density_mul_sub mix hyAvg'.2.1.ne'] at hχ_nn
  exact ⟨hyAvg, sub_nonneg.mp (nonneg_of_mul_nonneg_right hχ_nn hyAvg'.2.1)⟩

/-- Continuous interval-average form of Lemma 2: for $a < b$ and continuous
$y : \mathbb{R} \to \mathrm{State}\ d\ n_s$ on $[a, b]$ with $y(x) \in \mathrm{IsAdmissibleState}$
and $m_s \le s(y(x))$ for all $x \in [a, b]$, the cell average
$\bar{y} = (b - a)^{-1} \int_a^b y(x)\,dx$ belongs to $\mathrm{IsAdmissibleState}$ and satisfies
$m_s \le s(\bar{y})$. -/
theorem specificEntropy_intervalAverage_ge_min {a b : ℝ} (hab : a < b)
    (y : ℝ → State d n_s) (m_s : ℝ)
    (hcont : ContinuousOn y (Set.Icc a b))
    (hy : ∀ x ∈ Set.Icc a b, IsAdmissibleState mix (y x))
    (hm : ∀ x ∈ Set.Icc a b, m_s ≤ specificEntropy mix (y x)) :
    IsAdmissibleState mix ((b - a)⁻¹ • ∫ x in a..b, y x) ∧
      m_s ≤ specificEntropy mix ((b - a)⁻¹ • ∫ x in a..b, y x) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hne_cc : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab.le⟩
  have hρ_cont : ContinuousOn (fun x ↦ density mix (y x)) (Set.Icc a b) :=
    (continuous_density mix).comp_continuousOn hcont
  obtain ⟨xρ, hxρ_mem, hxρ_min⟩ := isCompact_Icc.exists_isMinOn hne_cc hρ_cont
  set ρMin := density mix (y xρ)
  have hρMin_pos : 0 < ρMin := ((isAdmissibleState_iff mix (y xρ)).mp (hy xρ hxρ_mem)).2.1
  have hu_cont : ContinuousOn (fun x ↦ shiftedInternalEnergyDensity mix (y x)) (Set.Icc a b) :=
    (continuousOn_shiftedInternalEnergyDensity_of_admissible mix).comp hcont fun x hx ↦ hy x hx
  obtain ⟨xu, hxu_mem, hxu_min⟩ := isCompact_Icc.exists_isMinOn hne_cc hu_cont
  set uMin := shiftedInternalEnergyDensity mix (y xu)
  have huMin_pos : 0 < uMin := ((isAdmissibleState_iff mix (y xu)).mp (hy xu hxu_mem)).2.2
  let S_closed : Set (State d n_s) :=
    {z | (∀ i, 0 ≤ stateConc z i) ∧ ρMin ≤ density mix z ∧
      uMin ≤ shiftedInternalEnergyDensity mix z}
  have hS_sub : S_closed ⊆ {z : State d n_s | IsAdmissibleState mix z} := fun z hz ↦
    (isAdmissibleState_iff mix z).mpr ⟨hz.1, hρMin_pos.trans_le hz.2.1, huMin_pos.trans_le hz.2.2⟩
  have hS_closed : IsClosed S_closed := by
    have h1 : IsClosed {z : State d n_s | ∀ i, 0 ≤ stateConc z i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_stateConc i)
    have h2 : IsClosed {z : State d n_s | ρMin ≤ density mix z} :=
      isClosed_le continuous_const (continuous_density mix)
    have h3 : IsClosed {z : State d n_s | ρMin ≤ density mix z ∧
        uMin ≤ shiftedInternalEnergyDensity mix z} := by
      have hcont_u : ContinuousOn (shiftedInternalEnergyDensity mix)
          {z : State d n_s | ρMin ≤ density mix z} :=
        continuousOn_shiftedInternalEnergyDensity_of_density_ne mix _ fun _ hz ↦
          (hρMin_pos.trans_le hz).ne'
      exact h2.isClosed_le continuousOn_const hcont_u
    exact h1.inter h3
  have hS_conv : Convex ℝ S_closed := by
    intro z₁ hz₁ z₂ hz₂ α β hα hβ hαβ
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · simp only [stateConc_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hα (hz₁.1 i)) (mul_nonneg hβ (hz₂.1 i))
    · simp only [density_add, density_smul]
      calc ρMin = (α + β) * ρMin := by rw [hαβ, one_mul]
        _ = α * ρMin + β * ρMin := by ring
        _ ≤ α * density mix z₁ + β * density mix z₂ :=
            add_le_add (mul_le_mul_of_nonneg_left hz₁.2.1 hα) (mul_le_mul_of_nonneg_left hz₂.2.1 hβ)
    · have hρ₁ : 0 < density mix z₁ := hρMin_pos.trans_le hz₁.2.1
      have hρ₂ : 0 < density mix z₂ := hρMin_pos.trans_le hz₂.2.1
      have hconc := (concaveOn_shiftedInternalEnergyDensity mix).2 hρ₁ hρ₂ hα hβ hαβ
      simp only [smul_eq_mul] at hconc
      calc uMin = (α + β) * uMin := by rw [hαβ, one_mul]
        _ = α * uMin + β * uMin := by ring
        _ ≤ α * shiftedInternalEnergyDensity mix z₁ + β * shiftedInternalEnergyDensity mix z₂ :=
            add_le_add (mul_le_mul_of_nonneg_left hz₁.2.2 hα) (mul_le_mul_of_nonneg_left hz₂.2.2 hβ)
        _ ≤ shiftedInternalEnergyDensity mix (α • z₁ + β • z₂) := hconc
  let c : ENNReal := (ENNReal.ofReal (b - a))⁻¹
  have hc₀ : c ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hc_top : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hba).ne'
  let μ : Measure ℝ := c • volume.restrict (Set.Ioc a b)
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hba).ne' ENNReal.ofReal_ne_top
  have hy_mem_S : ∀ x ∈ Set.Icc a b, y x ∈ S_closed :=
    fun x hx ↦ ⟨((isAdmissibleState_iff mix (y x)).mp (hy x hx)).1, hxρ_min hx, hxu_min hx⟩
  have hy_ae_Icc : ∀ᵐ x ∂μ, x ∈ Set.Icc a b := by
    refine Measure.ae_smul_measure ?_ c
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun x hx ↦ Set.Ioc_subset_Icc_self hx
  have hy_ae_S : ∀ᵐ x ∂μ, y x ∈ S_closed :=
    hy_ae_Icc.mono fun x hx ↦ hy_mem_S x hx
  have hy_int : Integrable y μ := by
    rw [integrable_smul_measure hc₀ hc_top]
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hyAvg_eq : ∫ x, y x ∂μ = (b - a)⁻¹ • ∫ x in a..b, y x := by
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hba.le,
      intervalIntegral.integral_of_le hab.le]
  have hyAvg_in_S : (b - a)⁻¹ • ∫ x in a..b, y x ∈ S_closed := by
    rw [← hyAvg_eq]
    exact hS_conv.integral_mem hS_closed hy_ae_S hy_int
  have hyAvg_adm : IsAdmissibleState mix ((b - a)⁻¹ • ∫ x in a..b, y x) :=
    hS_sub hyAvg_in_S
  have hyAvg_ρ : 0 < density mix ((b - a)⁻¹ • ∫ x in a..b, y x) :=
    ((isAdmissibleState_iff mix _).mp hyAvg_adm).2.1
  have hχ_cont : ContinuousOn (entropyConstraint mix m_s) S_closed :=
    (continuousOn_entropyConstraint_of_admissible mix m_s).mono hS_sub
  have hχ_neg_conv : ConvexOn ℝ S_closed (fun z ↦ -entropyConstraint mix m_s z) :=
    ConcaveOn.neg (ConcaveOn.subset (concaveOn_entropyConstraint mix m_s) hS_sub hS_conv)
  have hχ_neg_cont : ContinuousOn (fun z ↦ -entropyConstraint mix m_s z) S_closed :=
    hχ_cont.neg
  have hχ_neg_int : Integrable (fun x ↦ -entropyConstraint mix m_s (y x)) μ := by
    rw [integrable_smul_measure hc₀ hc_top]
    have hcomp : ContinuousOn (fun x ↦ -entropyConstraint mix m_s (y x)) (Set.Icc a b) :=
      hχ_neg_cont.comp hcont hy_mem_S
    exact hcomp.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hjensen : -entropyConstraint mix m_s (∫ x, y x ∂μ) ≤
      ∫ x, -entropyConstraint mix m_s (y x) ∂μ :=
    hχ_neg_conv.map_integral_le hχ_neg_cont hS_closed hy_ae_S hy_int hχ_neg_int
  rw [hyAvg_eq, integral_neg] at hjensen
  have hχ_ae_nn : ∀ᵐ x ∂μ, 0 ≤ entropyConstraint mix m_s (y x) := by
    refine hy_ae_Icc.mono fun x hx ↦ ?_
    have hyx := (isAdmissibleState_iff mix (y x)).mp (hy x hx)
    rw [entropyConstraint_eq_density_mul_sub mix hyx.2.1.ne']
    exact mul_nonneg hyx.2.1.le (sub_nonneg.mpr (hm x hx))
  have hint_nn : 0 ≤ ∫ x, entropyConstraint mix m_s (y x) ∂μ :=
    integral_nonneg_of_ae hχ_ae_nn
  have hχ_avg_nn : 0 ≤ entropyConstraint mix m_s ((b - a)⁻¹ • ∫ x in a..b, y x) := by
    linarith
  rw [entropyConstraint_eq_density_mul_sub mix hyAvg_ρ.ne'] at hχ_avg_nn
  exact ⟨hyAvg_adm, sub_nonneg.mp (nonneg_of_mul_nonneg_right hχ_avg_nn hyAvg_ρ)⟩

end SpecificEntropyLemmas

end Papers.arxiv_2211_16254
