module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08815.FiniteN
public import Papers.arxiv_2206_08815.LaplaceEngine
public import Papers.arxiv_2206_08815.SpecialAsymptotics
public import Papers.arxiv_2206_08815.TruncatedUnitary.Weak
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Truncated Unitary Ensembles at Strong Non-Unitarity (Proposition 1.7)

This module formalizes under standard Lean axioms the strong non-unitarity regime of the
truncated complex ($\beta = 2$) and symplectic ($\beta = 4$) unitary ensembles:

1. **Potential, radial Laplacian, and suitability**: definitions `strongTruncatedProfile` and
   `strongTruncatedPotential` (`\eqref{Q truncated unitary strong}`), the radial Laplacian
   density identity (`\eqref{rho strong non-unitary}`), suitability verification
   `isSuitablePotential_strongTruncated`, and the $\tilde{c} \to \infty$ Ginibre limits.
2. **Bulk and edge Theorem 1.2 specializations**:
   `tendsto_strongTruncated_complexNumberVariance_bulk`,
   `tendsto_strongTruncated_symplecticNumberVariance_bulk`,
   `tendsto_strongTruncated_complexNumberVariance_edge`, and
   `tendsto_strongTruncated_symplecticNumberVariance_edge`.
3. **Microscopic origin limits (Proposition 1.7)**: the exact finite-$N$ incomplete Beta moment
   ratio `lowerTruncMoment_div_planarMoment_strongTruncated` and the $N \to \infty$ origin scaling
   limits at radius $a = \sqrt{(1 + \tilde{c}) / (N \tilde{c})}\,\mathcal{T}$
   (`\eqref{EN trunc strong micro}`, `\eqref{VN trunc strong micro}`).

## Main declarations

* `Papers.arxiv_2206_08815.strongTruncatedProfile`,
  `Papers.arxiv_2206_08815.strongTruncatedPotential`,
  `Papers.arxiv_2206_08815.radialLaplacian_strongTruncatedProfile`,
  `Papers.arxiv_2206_08815.isSuitablePotential_strongTruncated`,
  `Papers.arxiv_2206_08815.tendsto_strongTruncatedProfile_atTop`,
  `Papers.arxiv_2206_08815.tendsto_strongTruncatedPotential_atTop`,
  `Papers.arxiv_2206_08815.tendsto_radialLaplacian_strongTruncatedProfile_atTop`
* `Papers.arxiv_2206_08815.tendsto_strongTruncated_complexNumberVariance_bulk`,
  `Papers.arxiv_2206_08815.tendsto_strongTruncated_symplecticNumberVariance_bulk`,
  `Papers.arxiv_2206_08815.tendsto_strongTruncated_complexNumberVariance_edge`,
  `Papers.arxiv_2206_08815.tendsto_strongTruncated_symplecticNumberVariance_edge`
* `Papers.arxiv_2206_08815.lowerTruncMoment_div_planarMoment_strongTruncated`,
  `Papers.arxiv_2206_08815.tendsto_strongTruncated_complexExpectedCount_micro`,
  `Papers.arxiv_2206_08815.tendsto_strongTruncated_complexNumberVariance_micro`,
  `Papers.arxiv_2206_08815.tendsto_strongTruncated_symplecticExpectedCount_micro`,
  `Papers.arxiv_2206_08815.tendsto_strongTruncated_symplecticNumberVariance_micro`

## Source correspondence

* `ABEv2.tex`, Section 1.4 (`\eqref{Q truncated unitary strong}`,
  line 772, `\eqref{rho strong non-unitary}`, Fig. 3 line 842, Proposition 1.7,
  `\eqref{EN trunc strong micro}`, `\eqref{VN trunc strong micro}`, lines 762–856) and
  Section 4.3 (lines 1757–1777).

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set ProbabilityTheory
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2206_08815

/-! ### 1. Strong non-unitarity potential, radial Laplacian, and suitability -/

/-- Real-valued radial profile of the strong non-unitarity truncated unitary ensemble
(`\eqref{Q truncated unitary strong}`):
$g_{\mathrm{trunc,s}}(r) =
-\frac{\beta \tilde{c}}{2} \log\left(1 - \frac{r^2}{1 + \tilde{c}}\right)$. -/
def strongTruncatedProfile (β cTilde : ℝ) (r : ℝ) : ℝ :=
  -(β * cTilde / 2) * Real.log (1 - r ^ 2 / (1 + cTilde))

/-- Unfolding lemma for `strongTruncatedProfile`. -/
theorem strongTruncatedProfile_def (β cTilde r : ℝ) :
    strongTruncatedProfile β cTilde r =
      -(β * cTilde / 2) * Real.log (1 - r ^ 2 / (1 + cTilde)) := by rfl

/-- Extended-real radial potential of the strong non-unitarity truncated unitary ensemble
(`\eqref{Q truncated unitary strong}`): finite `strongTruncatedProfile β cTilde r` for
$r < \sqrt{1 + \tilde{c}}$ and $\top$ otherwise. -/
def strongTruncatedPotential (β cTilde : ℝ) (r : ℝ) : EReal :=
  if r < Real.sqrt (1 + cTilde) then (strongTruncatedProfile β cTilde r : EReal) else ⊤

/-- Unfolding lemma for `strongTruncatedPotential`. -/
theorem strongTruncatedPotential_def (β cTilde r : ℝ) :
    strongTruncatedPotential β cTilde r =
      if r < Real.sqrt (1 + cTilde) then (strongTruncatedProfile β cTilde r : EReal) else ⊤ := by
  rfl

private lemma hasDerivAt_strongTruncatedProfile {β cTilde r : ℝ} (hc : 0 < cTilde)
    (hr : r ^ 2 < 1 + cTilde) :
    HasDerivAt (strongTruncatedProfile β cTilde) (β * cTilde * r / (1 + cTilde - r ^ 2)) r := by
  have hR_pos : 0 < 1 + cTilde := by linarith
  have h1_pos : 0 < 1 - r ^ 2 / (1 + cTilde) := sub_pos.mpr ((div_lt_one hR_pos).mpr hr)
  have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / (1 + cTilde)) (-(2 * r / (1 + cTilde))) r := by
    have h1 := ((hasDerivAt_pow 2 r).div_const (1 + cTilde)).const_sub 1
    exact h1.congr_deriv (by ring)
  have hlog := (hsub.log h1_pos.ne').const_mul (-(β * cTilde / 2))
  refine hlog.congr_deriv ?_
  have hden : 1 + cTilde - r ^ 2 ≠ 0 := by linarith
  field_simp [hR_pos.ne', hden]

/-- Macroscopic density formula (`\eqref{rho strong non-unitary}`): for $\beta \ne 0$,
$\tilde{c} > 0$, and $r \in (0, \sqrt{1 + \tilde{c}})$,
$\frac{2}{\beta} \Delta Q^{\mathrm{trunc,s}}(r) =
\frac{\tilde{c}(1 + \tilde{c})}{(1 + \tilde{c} - r^2)^2}$. -/
theorem radialLaplacian_strongTruncatedProfile {β cTilde r : ℝ} (hβ : β ≠ 0) (hc : 0 < cTilde)
    (hr : r ∈ Set.Ioo 0 (Real.sqrt (1 + cTilde))) :
    2 / β * radialLaplacian (strongTruncatedProfile β cTilde) r =
      cTilde * (1 + cTilde) / (1 + cTilde - r ^ 2) ^ 2 := by
  have hr2 : r ^ 2 < 1 + cTilde := by
    have h := pow_lt_pow_left₀ hr.2 hr.1.le two_ne_zero
    rwa [Real.sq_sqrt (by linarith)] at h
  have hden : 1 + cTilde - r ^ 2 ≠ 0 := by linarith
  have hderiv1 : deriv (strongTruncatedProfile β cTilde) r =
      β * cTilde * r / (1 + cTilde - r ^ 2) :=
    (hasDerivAt_strongTruncatedProfile hc hr2).deriv
  have hev : deriv (strongTruncatedProfile β cTilde) =ᶠ[𝓝 r]
      fun u : ℝ ↦ β * cTilde * u / (1 + cTilde - u ^ 2) := by
    have hopen : IsOpen {u : ℝ | u ^ 2 < 1 + cTilde} :=
      isOpen_lt (continuous_pow 2) continuous_const
    filter_upwards [hopen.mem_nhds hr2] with u hu
    exact (hasDerivAt_strongTruncatedProfile hc hu).deriv
  have hd2 : HasDerivAt (fun u : ℝ ↦ β * cTilde * u / (1 + cTilde - u ^ 2))
      (β * cTilde * (1 + cTilde + r ^ 2) / (1 + cTilde - r ^ 2) ^ 2) r := by
    have hnum : HasDerivAt (fun u : ℝ ↦ β * cTilde * u) (β * cTilde) r := by
      simpa using (hasDerivAt_id r).const_mul (β * cTilde)
    have hdenom : HasDerivAt (fun u : ℝ ↦ 1 + cTilde - u ^ 2) (-(2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_sub (1 + cTilde)
    exact (hnum.div hdenom hden).congr_deriv (by field_simp [hden]; ring)
  have hderiv2 : deriv (deriv (strongTruncatedProfile β cTilde)) r =
      β * cTilde * (1 + cTilde + r ^ 2) / (1 + cTilde - r ^ 2) ^ 2 :=
    (hd2.congr_of_eventuallyEq hev).deriv
  rw [radialLaplacian_def, hderiv2, hderiv1]
  field_simp [hβ, hr.1.ne', hden]; ring

/-- Suitability of `strongTruncatedPotential β cTilde` for every $\beta > 0$ and $\tilde{c} > 0$. -/
theorem isSuitablePotential_strongTruncated {β cTilde : ℝ} (hβ : 0 < β) (hc : 0 < cTilde) :
    IsSuitablePotential β (fun _ ↦ strongTruncatedPotential β cTilde)
      (strongTruncatedProfile β cTilde) := by
  let R₀ : ℝ := Real.sqrt (1 + cTilde)
  have hR₀_gt1 : 1 < R₀ :=
    Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one (by linarith))
  have hR₀_sq : R₀ ^ 2 = 1 + cTilde := Real.sq_sqrt (by linarith)
  have hmeas : Measurable (strongTruncatedPotential β cTilde) := by
    rw [funext (strongTruncatedPotential_def β cTilde)]
    refine Measurable.ite measurableSet_Iio ?_ measurable_const
    exact measurable_coe_real_ereal.comp
      (measurable_const.mul (Real.measurable_log.comp (by fun_prop)))
  refine IsSuitablePotential.of_stationary (R₀ : EReal) (EReal.coe_lt_coe_iff.mpr hR₀_gt1) hmeas
    (fun r _ hr ↦ by
      rw [strongTruncatedPotential_def, ite_eq_left_iff]
      exact fun h ↦ absurd (EReal.coe_lt_coe_iff.mp hr) h)
    (fun r _ hr ↦ by
      rw [strongTruncatedPotential_def, ite_eq_right_iff]
      exact fun h ↦ absurd (EReal.coe_le_coe_iff.mp hr) (not_le.mpr h))
    (fun htop ↦ absurd htop (EReal.coe_ne_top R₀))
    (fun N _ ↦ ?_) ?_ (fun r hr0 hrR ↦ ?_) ?_ ?_
  · have hcont : ContinuousOn
        (fun r : ℝ ↦ r * Real.exp (-(N : ℝ) * strongTruncatedProfile β cTilde r)) (Icc 0 1) := by
      refine Continuous.continuousOn continuous_id |>.mul (ContinuousOn.rexp ?_)
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul continuousOn_const ?_)
      refine ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun r hr ↦ ?_
      have hr2 : r ^ 2 < 1 + cTilde := by nlinarith [hr.1, hr.2]
      exact (sub_pos.mpr ((div_lt_one (by linarith)).mpr hr2)).ne'
    refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun r hr ↦ ?_) measurableSet_Ioo
    dsimp only
    have hg : strongTruncatedPotential β cTilde r =
        (strongTruncatedProfile β cTilde r : EReal) := by
      rw [strongTruncatedPotential_def, ite_eq_left_iff]
      exact fun h ↦ absurd (hr.2.trans hR₀_gt1) h
    rw [radialWeight_coe hg]
  · have hD : {r : ℝ | 0 < r ∧ (r : EReal) < (R₀ : EReal)} = Ioo 0 R₀ := by
      ext r; simp [EReal.coe_lt_coe_iff]
    rw [hD, funext (strongTruncatedProfile_def β cTilde)]
    have hf_c2 : ContDiff ℝ 2 (fun r : ℝ ↦ 1 - r ^ 2 / (1 + cTilde)) := by fun_prop
    refine contDiffOn_const.mul (ContDiffOn.log hf_c2.contDiffOn fun r hr ↦ ?_)
    have hr2 : r ^ 2 < 1 + cTilde := by
      have h1 := pow_lt_pow_left₀ hr.2 hr.1.le two_ne_zero
      rwa [hR₀_sq] at h1
    exact (sub_pos.mpr ((div_lt_one (by linarith)).mpr hr2)).ne'
  · have h := radialLaplacian_strongTruncatedProfile hβ.ne' hc
      ⟨hr0, EReal.coe_lt_coe_iff.mp hrR⟩
    have hr2 : r ^ 2 < 1 + cTilde := by
      have h1 := pow_lt_pow_left₀ (EReal.coe_lt_coe_iff.mp hrR) hr0.le two_ne_zero
      rwa [hR₀_sq] at h1
    have hpos : 0 < 2 / β * radialLaplacian (strongTruncatedProfile β cTilde) r := by
      rw [h]; positivity
    exact pos_of_mul_pos_right hpos (by positivity)
  · have hev : (fun r : ℝ ↦ r * deriv (strongTruncatedProfile β cTilde) r) =ᶠ[𝓝[>] 0]
        fun r : ℝ ↦ r * (β * cTilde * r / (1 + cTilde - r ^ 2)) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      have hr2 : r ^ 2 < 1 + cTilde := by nlinarith [hr.1, hr.2]
      rw [(hasDerivAt_strongTruncatedProfile hc hr2).deriv]
    refine Tendsto.congr' hev.symm ?_
    have hcont : ContinuousAt (fun r : ℝ ↦ r * (β * cTilde * r / (1 + cTilde - r ^ 2))) 0 :=
      continuousAt_id.mul
        ((continuousAt_const.mul continuousAt_id).div
          (continuousAt_const.sub (continuousAt_id.pow 2)) (by linarith))
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · rw [(hasDerivAt_strongTruncatedProfile hc (by linarith : (1 : ℝ) ^ 2 < 1 + cTilde)).deriv]
    field_simp [hc.ne']; ring

/-! ### 2. Bulk and edge specializations of Theorem 1.2 -/

/-- Bulk number variance limit for the strong non-unitarity complex ($\beta = 2$) truncated unitary
ensemble (`\eqref{VN bulk}` + `\eqref{rho strong non-unitary}`): for $\tilde{c} > 0$ and
$a \in (0, 1)$,
$\frac{2}{\sqrt{N \Delta Q(a)}} V_N^{(2)}(a) \to \frac{2 a}{\sqrt{\pi}}$. -/
theorem tendsto_strongTruncated_complexNumberVariance_bulk {cTilde a : ℝ} (hc : 0 < cTilde)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦
        2 / Real.sqrt ((N : ℝ) * (cTilde * (1 + cTilde) / (1 + cTilde - a ^ 2) ^ 2)) *
          complexNumberVariance N (strongTruncatedPotential 2 cTilde) a)
      atTop (𝓝 (2 * a / Real.sqrt Real.pi)) := by
  have hsuit := isSuitablePotential_strongTruncated two_pos hc
  have h1_lt : 1 < Real.sqrt (1 + cTilde) :=
    Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one (by linarith))
  have hlap : radialLaplacian (strongTruncatedProfile 2 cTilde) a =
      cTilde * (1 + cTilde) / (1 + cTilde - a ^ 2) ^ 2 := by
    simpa using radialLaplacian_strongTruncatedProfile two_ne_zero hc ⟨ha.1, ha.2.trans h1_lt⟩
  have hbulk := tendsto_momentVarianceSum_bulk (d := 1) le_rfl
    (by norm_num; exact hsuit : IsSuitablePotential (2 * ((1 : ℕ) : ℝ)) _ _) ha
  rw [hlap] at hbulk
  refine hbulk.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [complexNumberVariance_eq_sum (hsuit.hasFiniteMoments hN N), momentVarianceSum_one]
  norm_num

/-- Bulk number variance limit for the strong non-unitarity symplectic ($\beta = 4$) truncated
unitary ensemble (`\eqref{VN bulk}` + `\eqref{rho strong non-unitary}`): for $\tilde{c} > 0$ and
$a \in (0, 1)$,
$\frac{4}{\sqrt{N \Delta Q(a)}} V_N^{(4)}(a) \to \frac{2 a}{\sqrt{\pi}}$. -/
theorem tendsto_strongTruncated_symplecticNumberVariance_bulk {cTilde a : ℝ} (hc : 0 < cTilde)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦
        4 / Real.sqrt ((N : ℝ) * (2 * cTilde * (1 + cTilde) / (1 + cTilde - a ^ 2) ^ 2)) *
          symplecticNumberVariance N (strongTruncatedPotential 4 cTilde) a)
      atTop (𝓝 (2 * a / Real.sqrt Real.pi)) := by
  have hsuit := isSuitablePotential_strongTruncated (by norm_num : (0 : ℝ) < 4) hc
  have h1_lt : 1 < Real.sqrt (1 + cTilde) :=
    Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one (by linarith))
  have hlap : radialLaplacian (strongTruncatedProfile 4 cTilde) a =
      2 * cTilde * (1 + cTilde) / (1 + cTilde - a ^ 2) ^ 2 := by
    linear_combination 2 * radialLaplacian_strongTruncatedProfile (by norm_num : (4 : ℝ) ≠ 0) hc
      ⟨ha.1, ha.2.trans h1_lt⟩
  have hbulk := tendsto_momentVarianceSum_bulk (d := 2) (by omega)
    (by norm_num; exact hsuit : IsSuitablePotential (2 * ((2 : ℕ) : ℝ)) _ _) ha
  rw [hlap] at hbulk
  refine hbulk.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [symplecticNumberVariance_eq_sum (hsuit.hasFiniteMoments hN (2 * N)), momentVarianceSum_two]
  norm_num

/-- Edge number variance limit for the strong non-unitarity complex ($\beta = 2$) truncated unitary
ensemble (`\eqref{VN edge}` + `\eqref{rho strong non-unitary}`): for $\tilde{c} > 0$ and
$\mathcal{S} \in \mathbb{R}$,
$\frac{2}{\sqrt{N \Delta Q(1)}} V_N^{(2)}(1 - \frac{\mathcal{S}}{\sqrt{2 \Delta Q(1) N}}) \to
\frac{2}{\sqrt{\pi}} f(\mathcal{S})$. -/
theorem tendsto_strongTruncated_complexNumberVariance_edge {cTilde : ℝ} (hc : 0 < cTilde)
    (S : ℝ) :
    Tendsto (fun N : ℕ ↦
        2 / Real.sqrt ((N : ℝ) * ((1 + cTilde) / cTilde)) *
          complexNumberVariance N (strongTruncatedPotential 2 cTilde)
            (1 - S / Real.sqrt (2 * ((1 + cTilde) / cTilde) * (N : ℝ))))
      atTop (𝓝 (2 / Real.sqrt Real.pi * edgeScalingFun S)) := by
  have hsuit := isSuitablePotential_strongTruncated two_pos hc
  have h1_lt : 1 < Real.sqrt (1 + cTilde) :=
    Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one (by linarith))
  have hlap : radialLaplacian (strongTruncatedProfile 2 cTilde) 1 = (1 + cTilde) / cTilde := by
    have h := radialLaplacian_strongTruncatedProfile two_ne_zero hc ⟨zero_lt_one, h1_lt⟩
    rw [one_pow, show 1 + cTilde - 1 = cTilde by ring, sq, mul_div_mul_left _ _ hc.ne'] at h
    simpa using h
  have hedge := tendsto_momentVarianceSum_edge (d := 1) le_rfl
    (by norm_num; exact hsuit : IsSuitablePotential (2 * ((1 : ℕ) : ℝ)) _ _) S
  rw [hlap] at hedge
  refine hedge.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [complexNumberVariance_eq_sum (hsuit.hasFiniteMoments hN N), momentVarianceSum_one]; norm_num

/-- Edge number variance limit for the strong non-unitarity symplectic ($\beta = 4$) truncated
unitary ensemble (`\eqref{VN edge}` + `\eqref{rho strong non-unitary}`): for $\tilde{c} > 0$ and
$\mathcal{S} \in \mathbb{R}$,
$\frac{4}{\sqrt{N \Delta Q(1)}} V_N^{(4)}(1 - \frac{\mathcal{S}}{\sqrt{2 \Delta Q(1) N}}) \to
\frac{2}{\sqrt{\pi}} f(\mathcal{S})$. -/
theorem tendsto_strongTruncated_symplecticNumberVariance_edge {cTilde : ℝ} (hc : 0 < cTilde)
    (S : ℝ) :
    Tendsto (fun N : ℕ ↦
        4 / Real.sqrt ((N : ℝ) * (2 * (1 + cTilde) / cTilde)) *
          symplecticNumberVariance N (strongTruncatedPotential 4 cTilde)
            (1 - S / Real.sqrt (2 * (2 * (1 + cTilde) / cTilde) * (N : ℝ))))
      atTop (𝓝 (2 / Real.sqrt Real.pi * edgeScalingFun S)) := by
  have hsuit := isSuitablePotential_strongTruncated (by norm_num : (0 : ℝ) < 4) hc
  have h1_lt : 1 < Real.sqrt (1 + cTilde) :=
    Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one (by linarith))
  have hlap : radialLaplacian (strongTruncatedProfile 4 cTilde) 1 =
      2 * (1 + cTilde) / cTilde := by
    have h := radialLaplacian_strongTruncatedProfile (by norm_num : (4 : ℝ) ≠ 0) hc
      ⟨zero_lt_one, h1_lt⟩
    rw [one_pow, show 1 + cTilde - 1 = cTilde by ring, sq, mul_div_mul_left _ _ hc.ne',
      show (2 : ℝ) / 4 = 1 / 2 by norm_num] at h
    linear_combination 2 * h
  have hedge := tendsto_momentVarianceSum_edge (d := 2) (by omega)
    (by norm_num; exact hsuit : IsSuitablePotential (2 * ((2 : ℕ) : ℝ)) _ _) S
  rw [hlap] at hedge
  refine hedge.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [symplecticNumberVariance_eq_sum (hsuit.hasFiniteMoments hN (2 * N)), momentVarianceSum_two]
  norm_num

/-! ### 3. Proposition 1.7: Microscopic origin limits at strong non-unitarity -/

/-- Exact lower truncated moment ratio for `strongTruncatedPotential β cTilde`
($a \in [0, \sqrt{1 + \tilde{c}}]$):
$h_{j,1}(a) / h_j = I_{a^2 / (1 + \tilde{c})}(j + 1, \frac{\beta}{2} \tilde{c} N + 1)$. -/
theorem lowerTruncMoment_div_planarMoment_strongTruncated {β cTilde : ℝ} (hβ : 0 < β)
    (hc : 0 < cTilde) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) (Real.sqrt (1 + cTilde))) :
    lowerTruncMoment N (strongTruncatedPotential β cTilde) j a /
        planarMoment N (strongTruncatedPotential β cTilde) j =
      TauCeti.regularizedIncompleteBeta (j + 1) (β / 2 * cTilde * N + 1)
        (a ^ 2 / (1 + cTilde)) := by
  let R : ℝ := 1 + cTilde
  let sR : ℝ := Real.sqrt R
  have hR : 0 < R := by dsimp [R]; linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hb : -1 < β / 2 * cTilde * (N : ℝ) := by
    have h0 : 0 ≤ β / 2 * cTilde * (N : ℝ) := by positivity
    linarith
  have hw_lt : ∀ r ∈ Ioo 0 sR,
      radialWeight N (strongTruncatedPotential β cTilde) r =
        (1 - r ^ 2 / R) ^ (β / 2 * cTilde * (N : ℝ)) := fun r hr ↦ by
    have hr2 : r ^ 2 < R := by
      have h1 := pow_lt_pow_left₀ hr.2 hr.1.le two_ne_zero
      rwa [Real.sq_sqrt hR.le] at h1
    have h1r : 0 < 1 - r ^ 2 / R := sub_pos.mpr ((div_lt_one hR).mpr hr2)
    have hg : strongTruncatedPotential β cTilde r =
        (strongTruncatedProfile β cTilde r : EReal) := by
      rw [strongTruncatedPotential_def, ite_eq_left_iff]; exact fun h ↦ absurd hr.2 h
    rw [radialWeight_coe hg, strongTruncatedProfile_def,
      show -(N : ℝ) * (-(β * cTilde / 2) * Real.log (1 - r ^ 2 / R)) =
        (β / 2 * cTilde * (N : ℝ)) * Real.log (1 - r ^ 2 / R) by ring,
      mul_comm, ← Real.rpow_def_of_pos h1r]
  have hw_ge : ∀ r ∈ Ici sR, radialWeight N (strongTruncatedPotential β cTilde) r = 0 :=
    fun r hr ↦ radialWeight_eq_zero_of_eq_top (by omega)
      (by
        rw [strongTruncatedPotential_def, ite_eq_right_iff]
        exact fun h ↦ absurd hr (not_le.mpr h))
  have hmom := (hasFiniteMoments_iff _ _ _).mp
    ((isSuitablePotential_strongTruncated hβ hc).hasFiniteMoments hN (j + 1))
  have hint_all := (hmom.2 j (Nat.lt_succ_self j)).1
  have hpm : planarMoment N (strongTruncatedPotential β cTilde) j =
      R ^ (j + 1) * ProbabilityTheory.beta (j + 1) (β / 2 * cTilde * N + 1) := by
    rw [planarMoment_eq_radial, ← Ioo_union_Ici_eq_Ioi (Real.sqrt_pos.mpr hR)]
    have hdisj : Disjoint (Ioo 0 sR) (Ici sR) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
    rw [setIntegral_union hdisj measurableSet_Ici (hint_all.mono_set Ioo_subset_Ioi_self)
        (hint_all.mono_set (Ici_subset_Ioi.mpr (Real.sqrt_pos.mpr hR))),
      setIntegral_congr_fun measurableSet_Ici (fun r hr ↦ by rw [hw_ge r hr, mul_zero]),
      integral_zero, add_zero,
      setIntegral_congr_fun measurableSet_Ioo (fun r hr ↦ by rw [hw_lt r hr])]
    have hval := two_mul_integral_Ioo_pow_mul_one_sub_sq_div hR hb j
      (Real.sqrt_nonneg R) le_rfl
    rw [Real.sq_sqrt hR.le, div_self hR.ne',
      TauCeti.regularizedIncompleteBeta_eq_one_of_one_le (by positivity) (by positivity) le_rfl,
      mul_one] at hval
    exact hval
  rw [lowerTruncMoment_eq_radial N _ j a,
    setIntegral_congr_fun measurableSet_Ioo
      (fun r hr ↦ by rw [hw_lt r ⟨hr.1, hr.2.trans_le ha.2⟩]),
    two_mul_integral_Ioo_pow_mul_one_sub_sq_div hR hb j ha.1 ha.2, hpm,
    mul_div_cancel_left₀ _
      (mul_pos (pow_pos hR _) (ProbabilityTheory.beta_pos (by positivity) (by positivity))).ne']

private lemma tendsto_strongTruncated_micro_aux {d : ℕ} (hd : 1 ≤ d) {cTilde T : ℝ}
    (hc : 0 < cTilde) (hT : 0 ≤ T) :
    Tendsto (fun N : ℕ ↦
        momentMeanSum d N (strongTruncatedPotential (2 * (d : ℝ)) cTilde)
          (Real.sqrt ((1 + cTilde) / ((N : ℝ) * cTilde)) * T))
      atTop (𝓝 (∑' j : ℕ, TauCeti.regularizedGamma ((d : ℝ) * ((j : ℝ) + 1)) ((d : ℝ) * T ^ 2))) ∧
    Tendsto (fun N : ℕ ↦
        momentVarianceSum d N (strongTruncatedPotential (2 * (d : ℝ)) cTilde)
          (Real.sqrt ((1 + cTilde) / ((N : ℝ) * cTilde)) * T))
      atTop
      (𝓝 (∑' j : ℕ, TauCeti.regularizedGamma ((d : ℝ) * ((j : ℝ) + 1)) ((d : ℝ) * T ^ 2) *
        Real.regularizedUpperGamma ((d : ℝ) * ((j : ℝ) + 1)) ((d : ℝ) * T ^ 2))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hβ_pos : 0 < 2 * (d : ℝ) := by positivity
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp only [mul_zero, sq, TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl, zero_mul,
      tsum_zero]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N _
      rw [momentMeanSum_def]; symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : lowerTruncMoment N (strongTruncatedPotential (2 * (d : ℝ)) cTilde)
          (d * j + (d - 1)) 0 = 0 := by
        rw [lowerTruncMoment_eq_radial N _ _ 0]; simp
      simp [h0]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N _
      rw [momentVarianceSum_def]; symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : lowerTruncMoment N (strongTruncatedPotential (2 * (d : ℝ)) cTilde)
          (d * j + (d - 1)) 0 = 0 := by
        rw [lowerTruncMoment_eq_radial N _ _ 0]; simp
      simp [h0]
  · let a_seq : ℕ → ℝ := fun N ↦ Real.sqrt ((1 + cTilde) / ((N : ℝ) * cTilde)) * T
    let Λ : ℝ := (d : ℝ) * T ^ 2
    have hΛ : 0 < Λ := by positivity
    let bound : ℕ → ℝ := fun j ↦ ∏ r ∈ Finset.Icc 1 (d * (j + 1)), (Λ / (r : ℝ) + 1 / 4)
    have hsum_bound : Summable bound := by
      let idx : ℕ → ℕ := fun j ↦ d * (j + 1)
      have hidx : Function.Injective idx := fun j₁ j₂ h ↦
        Nat.succ_injective (mul_left_cancel₀ (by omega : d ≠ 0) h)
      exact (summable_prod_div_add_quarter hΛ).comp_injective hidx
    let M_seq : ℕ → ℝ := fun N ↦ (d : ℝ) * cTilde * (N : ℝ)
    let x_seq : ℕ → ℝ := fun N ↦ T ^ 2 / (cTilde * (N : ℝ))
    have hev_N : ∀ᶠ N : ℕ in atTop,
        1 ≤ N ∧ a_seq N ∈ Icc 0 (Real.sqrt (1 + cTilde)) ∧ 4 * Λ ≤ M_seq N := by
      filter_upwards [eventually_ge_atTop (Nat.ceil (4 * T ^ 2 / cTilde) + 1)] with N hN
      have hN1 : 1 ≤ N := by omega
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have h4 : 4 * T ^ 2 ≤ (N : ℝ) * cTilde := by
        have hN_ceil : (Nat.ceil (4 * T ^ 2 / cTilde) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (4 * T ^ 2 / cTilde) ≤ N)
        exact (div_le_iff₀ hc).mp ((Nat.le_ceil (4 * T ^ 2 / cTilde)).trans hN_ceil)
      have ha_nn : 0 ≤ a_seq N := by dsimp [a_seq]; positivity
      have ha_sq : a_seq N ^ 2 ≤ 1 + cTilde := by
        dsimp [a_seq]
        rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg T]
      have ha_mem : a_seq N ∈ Icc 0 (Real.sqrt (1 + cTilde)) :=
        ⟨ha_nn, by rw [← Real.sqrt_sq ha_nn]; exact Real.sqrt_le_sqrt ha_sq⟩
      refine ⟨hN1, ha_mem, ?_⟩
      dsimp [Λ, M_seq]; nlinarith
    have hx_eq : ∀ N ≥ 1, a_seq N ^ 2 / (1 + cTilde) = x_seq N := fun N hN ↦ by
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      dsimp [a_seq, x_seq]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hc.ne', hN_pos.ne', (by linarith : 1 + cTilde ≠ 0)]
    have hp_lim : ∀ j : ℕ, Tendsto (fun N : ℕ ↦
        TauCeti.regularizedIncompleteBeta ((d : ℝ) * ((j : ℝ) + 1)) (M_seq N + 1) (x_seq N))
        atTop (𝓝 (TauCeti.regularizedGamma ((d : ℝ) * ((j : ℝ) + 1)) Λ)) := fun j ↦ by
      refine tendsto_regularizedIncompleteBeta_of_tendsto_mul (by positivity)
        (Eventually.of_forall fun _ ↦ by dsimp [x_seq]; positivity)
        (((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
          (by positivity : 0 < (d : ℝ) * cTilde)).atTop_add tendsto_const_nhds |>.congr
          fun N ↦ by dsimp [M_seq]) ?_
      have hx_zero : Tendsto x_seq atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
      have hlin : Tendsto (fun N : ℕ ↦ Λ + x_seq N) atTop (𝓝 Λ) := by
        simpa using tendsto_const_nhds.add hx_zero
      refine hlin.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      dsimp [M_seq, x_seq, Λ]; field_simp [hc.ne', hN_ne]
    have hterm_bound : ∀ᶠ N : ℕ in atTop, ∀ j : ℕ,
        TauCeti.regularizedIncompleteBeta ((d : ℝ) * ((j : ℝ) + 1)) (M_seq N + 1) (x_seq N) ≤
          bound j := by
      filter_upwards [hev_N] with N ⟨hN1, _, h4Λ⟩ j
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hxM : x_seq N = Λ / M_seq N := by
        dsimp [x_seq, Λ, M_seq]; field_simp [hc.ne', hd_pos.ne', hN_pos.ne']
      have hle := regularizedIncompleteBeta_natCast_le_prod_quarter hΛ h4Λ
        (by dsimp [x_seq]; positivity) hxM.le (Nat.mul_pos hd (Nat.succ_pos j))
      simpa [bound, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hle
    let fE (N j : ℕ) : ℝ := if j < N then
      TauCeti.regularizedIncompleteBeta ((d : ℝ) * ((j : ℝ) + 1)) (M_seq N + 1) (x_seq N) else 0
    let fV (N j : ℕ) : ℝ := if j < N then
      TauCeti.regularizedIncompleteBeta ((d : ℝ) * ((j : ℝ) + 1)) (M_seq N + 1) (x_seq N) *
        (1 - TauCeti.regularizedIncompleteBeta ((d : ℝ) * ((j : ℝ) + 1)) (M_seq N + 1) (x_seq N))
      else 0
    have hdctE : Tendsto (fun N : ℕ ↦ ∑' j : ℕ, fE N j) atTop
        (𝓝 (∑' j : ℕ, TauCeti.regularizedGamma ((d : ℝ) * ((j : ℝ) + 1)) Λ)) := by
      refine tendsto_tsum_of_dominated_convergence hsum_bound (fun j ↦ ?_) ?_
      · exact (hp_lim j).congr' (by
          filter_upwards [eventually_gt_atTop j] with N hj
          dsimp [fE]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)])
      · filter_upwards [hterm_bound] with N hNb j
        dsimp [fE]; split_ifs
        · rw [abs_of_nonneg (TauCeti.regularizedIncompleteBeta_nonneg _ _ _)]
          exact hNb j
        · rw [abs_zero]
          exact Finset.prod_nonneg fun r hr ↦ by
            have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hr).1
            positivity
    have hdctV : Tendsto (fun N : ℕ ↦ ∑' j : ℕ, fV N j) atTop
        (𝓝 (∑' j : ℕ, TauCeti.regularizedGamma ((d : ℝ) * ((j : ℝ) + 1)) Λ *
          Real.regularizedUpperGamma ((d : ℝ) * ((j : ℝ) + 1)) Λ)) := by
      refine tendsto_tsum_of_dominated_convergence hsum_bound (fun j ↦ ?_) ?_
      · have hQ : Tendsto (fun N : ℕ ↦ 1 -
            TauCeti.regularizedIncompleteBeta ((d : ℝ) * ((j : ℝ) + 1)) (M_seq N + 1) (x_seq N))
            atTop (𝓝 (Real.regularizedUpperGamma ((d : ℝ) * ((j : ℝ) + 1)) Λ)) := by
          rw [Real.regularizedUpperGamma_eq_one_sub (by positivity)]
          exact tendsto_const_nhds.sub (hp_lim j)
        exact ((hp_lim j).mul hQ).congr' (by
          filter_upwards [eventually_gt_atTop j] with N hj
          dsimp [fV]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)])
      · filter_upwards [hterm_bound] with N hNb j
        dsimp [fV]; split_ifs
        · rw [abs_of_nonneg (mul_nonneg
            (TauCeti.regularizedIncompleteBeta_nonneg _ _ _)
            (sub_nonneg.mpr (TauCeti.regularizedIncompleteBeta_le_one _ _ _)))]
          exact (mul_le_of_le_one_right (TauCeti.regularizedIncompleteBeta_nonneg _ _ _)
            (sub_le_self 1 (TauCeti.regularizedIncompleteBeta_nonneg _ _ _))).trans (hNb j)
        · rw [abs_zero]
          exact Finset.prod_nonneg fun r hr ↦ by
            have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hr).1
            positivity
    have hidx (j : ℕ) : ((d * j + (d - 1) : ℕ) : ℝ) + 1 = (d : ℝ) * ((j : ℝ) + 1) := by
      have hnat : d * j + (d - 1) + 1 = d * (j + 1) := by
        have : d - 1 + 1 = d := Nat.sub_add_cancel hd
        nlinarith
      rw [← Nat.cast_add_one, hnat]; push_cast; ring
    have hM_eq (N : ℕ) : 2 * (d : ℝ) / 2 * cTilde * (N : ℝ) + 1 = M_seq N + 1 := by
      dsimp [M_seq]; ring
    constructor
    · refine hdctE.congr' ?_
      filter_upwards [hev_N] with N ⟨hN1, ha_mem, _⟩
      rw [tsum_eq_sum (s := Finset.range N) (fun j hj ↦ by
          dsimp [fE]; rw [ite_eq_right_iff]; exact fun h ↦ absurd (Finset.mem_range.mpr h) hj),
        momentMeanSum_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : j < N := Finset.mem_range.mp hj
      dsimp [fE]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjN h),
        lowerTruncMoment_div_planarMoment_strongTruncated hβ_pos hc hN1 (d * j + (d - 1)) ha_mem,
        hx_eq N hN1, hidx j, hM_eq N]
    · refine hdctV.congr' ?_
      filter_upwards [hev_N] with N ⟨hN1, ha_mem, _⟩
      rw [tsum_eq_sum (s := Finset.range N) (fun j hj ↦ by
          dsimp [fV]; rw [ite_eq_right_iff]; exact fun h ↦ absurd (Finset.mem_range.mpr h) hj),
        momentVarianceSum_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : j < N := Finset.mem_range.mp hj
      let m := d * j + (d - 1)
      have hmom := (isSuitablePotential_strongTruncated hβ_pos hc).hasFiniteMoments hN1 (m + 1)
      have hint := (((hasFiniteMoments_iff _ _ _).mp hmom).2 m (Nat.lt_succ_self m)).1
      have hpos := hmom.planarMoment_pos (Nat.lt_succ_self m)
      have hsum := planarMoment_eq_lowerTruncMoment_add_upperTruncMoment
        (a := a_seq N) ha_mem.1 hint
      have hup : upperTruncMoment N (strongTruncatedPotential (2 * (d : ℝ)) cTilde) m (a_seq N) /
          planarMoment N (strongTruncatedPotential (2 * (d : ℝ)) cTilde) m =
          1 - lowerTruncMoment N (strongTruncatedPotential (2 * (d : ℝ)) cTilde) m (a_seq N) /
            planarMoment N (strongTruncatedPotential (2 * (d : ℝ)) cTilde) m := by
        rw [eq_sub_iff_add_eq, ← add_div, add_comm, ← hsum, div_self hpos.ne']
      have hsq := sq (planarMoment N (strongTruncatedPotential (2 * (d : ℝ)) cTilde) m)
      dsimp [fV]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjN h), hsq, ← div_mul_div_comm, hup,
        lowerTruncMoment_div_planarMoment_strongTruncated hβ_pos hc hN1 m ha_mem,
        hx_eq N hN1, hidx j, hM_eq N]

/-- Microscopic origin limit of the complex ($\beta = 2$) strong non-unitarity expected disc count
(`\eqref{EN trunc strong micro}`): for $\tilde{c} > 0$ and $\mathcal{T} \ge 0$,
$\lim_{N \to \infty} E_N^{(2)}(\sqrt{\frac{1 + \tilde{c}}{N \tilde{c}}} \mathcal{T}) =
\sum_{j=0}^\infty P(j + 1, \mathcal{T}^2)$. -/
theorem tendsto_strongTruncated_complexExpectedCount_micro {cTilde T : ℝ} (hc : 0 < cTilde)
    (hT : 0 ≤ T) :
    Tendsto (fun N : ℕ ↦ complexExpectedCount N (strongTruncatedPotential 2 cTilde)
        (Real.sqrt ((1 + cTilde) / ((N : ℝ) * cTilde)) * T))
      atTop (𝓝 (∑' j : ℕ, TauCeti.regularizedGamma (j + 1) (T ^ 2))) := by
  have hsuit := isSuitablePotential_strongTruncated two_pos hc
  have h := (tendsto_strongTruncated_micro_aux (d := 1) le_rfl hc hT).1
  simp only [Nat.cast_one, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [complexExpectedCount_eq_sum (hsuit.hasFiniteMoments hN N), momentMeanSum_one]
  norm_num

/-- Microscopic origin limit of the complex ($\beta = 2$) strong non-unitarity number variance
(`\eqref{VN trunc strong micro}`): for $\tilde{c} > 0$ and $\mathcal{T} \ge 0$,
$\lim_{N \to \infty} V_N^{(2)}(\sqrt{\frac{1 + \tilde{c}}{N \tilde{c}}} \mathcal{T}) =
\sum_{j=0}^\infty P(j + 1, \mathcal{T}^2) Q(j + 1, \mathcal{T}^2)$. -/
theorem tendsto_strongTruncated_complexNumberVariance_micro {cTilde T : ℝ} (hc : 0 < cTilde)
    (hT : 0 ≤ T) :
    Tendsto (fun N : ℕ ↦ complexNumberVariance N (strongTruncatedPotential 2 cTilde)
        (Real.sqrt ((1 + cTilde) / ((N : ℝ) * cTilde)) * T))
      atTop
      (𝓝 (∑' j : ℕ, TauCeti.regularizedGamma (j + 1) (T ^ 2) *
        Real.regularizedUpperGamma (j + 1) (T ^ 2))) := by
  have hsuit := isSuitablePotential_strongTruncated two_pos hc
  have h := (tendsto_strongTruncated_micro_aux (d := 1) le_rfl hc hT).2
  simp only [Nat.cast_one, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [complexNumberVariance_eq_sum (hsuit.hasFiniteMoments hN N), momentVarianceSum_one]
  norm_num

/-- Microscopic origin limit of the symplectic ($\beta = 4$) strong non-unitarity expected disc
count (`\eqref{EN trunc strong micro}`): for $\tilde{c} > 0$ and $\mathcal{T} \ge 0$,
$\lim_{N \to \infty} E_N^{(4)}(\sqrt{\frac{1 + \tilde{c}}{N \tilde{c}}} \mathcal{T}) =
\sum_{j=0}^\infty P(2 j + 2, 2 \mathcal{T}^2)$. -/
theorem tendsto_strongTruncated_symplecticExpectedCount_micro {cTilde T : ℝ} (hc : 0 < cTilde)
    (hT : 0 ≤ T) :
    Tendsto (fun N : ℕ ↦ symplecticExpectedCount N (strongTruncatedPotential 4 cTilde)
        (Real.sqrt ((1 + cTilde) / ((N : ℝ) * cTilde)) * T))
      atTop (𝓝 (∑' j : ℕ, TauCeti.regularizedGamma (2 * j + 2) (2 * T ^ 2))) := by
  have hsuit := isSuitablePotential_strongTruncated (by norm_num : (0 : ℝ) < 4) hc
  have h := (tendsto_strongTruncated_micro_aux (d := 2) (by omega) hc hT).1
  simp only [Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num] at h
  rw [tsum_congr fun j : ℕ ↦ show TauCeti.regularizedGamma (2 * ((j : ℝ) + 1)) (2 * T ^ 2) =
      TauCeti.regularizedGamma (2 * (j : ℝ) + 2) (2 * T ^ 2) by ring_nf] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [symplecticExpectedCount_eq_sum (hsuit.hasFiniteMoments hN (2 * N)), momentMeanSum_two]

/-- Microscopic origin limit of the symplectic ($\beta = 4$) strong non-unitarity number variance
(`\eqref{VN trunc strong micro}`): for $\tilde{c} > 0$ and $\mathcal{T} \ge 0$,
$\lim_{N \to \infty} V_N^{(4)}(\sqrt{\frac{1 + \tilde{c}}{N \tilde{c}}} \mathcal{T}) =
\sum_{j=0}^\infty P(2 j + 2, 2 \mathcal{T}^2) Q(2 j + 2, 2 \mathcal{T}^2)$. -/
theorem tendsto_strongTruncated_symplecticNumberVariance_micro {cTilde T : ℝ}
    (hc : 0 < cTilde) (hT : 0 ≤ T) :
    Tendsto (fun N : ℕ ↦ symplecticNumberVariance N (strongTruncatedPotential 4 cTilde)
        (Real.sqrt ((1 + cTilde) / ((N : ℝ) * cTilde)) * T))
      atTop
      (𝓝 (∑' j : ℕ, TauCeti.regularizedGamma (2 * j + 2) (2 * T ^ 2) *
        Real.regularizedUpperGamma (2 * j + 2) (2 * T ^ 2))) := by
  have hsuit := isSuitablePotential_strongTruncated (by norm_num : (0 : ℝ) < 4) hc
  have h := (tendsto_strongTruncated_micro_aux (d := 2) (by omega) hc hT).2
  simp only [Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num] at h
  rw [tsum_congr fun j : ℕ ↦ show
      TauCeti.regularizedGamma (2 * ((j : ℝ) + 1)) (2 * T ^ 2) *
        Real.regularizedUpperGamma (2 * ((j : ℝ) + 1)) (2 * T ^ 2) =
      TauCeti.regularizedGamma (2 * (j : ℝ) + 2) (2 * T ^ 2) *
        Real.regularizedUpperGamma (2 * (j : ℝ) + 2) (2 * T ^ 2) by ring_nf] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [symplecticNumberVariance_eq_sum (hsuit.hasFiniteMoments hN (2 * N)), momentVarianceSum_two]

/-! ### 4. Large-$\tilde{c}$ Ginibre limit (`ABEv2.tex`, lines 772, 842) -/

/-- Pointwise $\tilde{c} \to \infty$ convergence of `strongTruncatedProfile` to the Ginibre radial
profile `ginibreRadialProfile` (`ABEv2.tex`, line 772). -/
theorem tendsto_strongTruncatedProfile_atTop (β r : ℝ) :
    Tendsto (fun cTilde : ℝ ↦ strongTruncatedProfile β cTilde r) atTop
      (𝓝 (ginibreRadialProfile β r)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun cTilde : ℝ ↦ (|β| * r ^ 4 + |β| / 2 * r ^ 2) / (1 + cTilde))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_id)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (max 1 (2 * r ^ 2))] with cTilde hc
  have hc1 : 1 ≤ cTilde := (le_max_left _ _).trans hc
  have hcr : 2 * r ^ 2 ≤ cTilde := (le_max_right _ _).trans hc
  have hcR_pos : 0 < 1 + cTilde := by linarith
  let w : ℝ := r ^ 2 / (1 + cTilde)
  have hw0 : 0 ≤ w := div_nonneg (sq_nonneg r) hcR_pos.le
  have hw_half : w ≤ 1 / 2 := (div_le_div_iff₀ hcR_pos two_pos).mpr (by linarith)
  have h1w : 0 < 1 - w := by linarith
  have hlog := Real.abs_log_sub_add_sum_range_le (x := w)
    (by rw [abs_of_nonneg hw0]; linarith) 1
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero, div_one,
    abs_of_nonneg hw0] at hlog
  rw [add_comm, show w ^ (1 + 1) = w ^ 2 by ring] at hlog
  have hlog_bd : |Real.log (1 - w) + w| ≤ 2 * w ^ 2 :=
    hlog.trans ((div_le_iff₀ h1w).mpr (by nlinarith [sq_nonneg w, hw_half]))
  have hdiff : strongTruncatedProfile β cTilde r - ginibreRadialProfile β r =
      -(β * cTilde / 2) * (Real.log (1 - w) + w) - (β / 2 * r ^ 2) / (1 + cTilde) := by
    rw [strongTruncatedProfile_def, ginibreRadialProfile_def]
    change -(β * cTilde / 2) * Real.log (1 - w) - β / 2 * r ^ 2 = _
    dsimp only [w]
    field_simp [hcR_pos.ne']; ring
  rw [Real.norm_eq_abs, hdiff]
  refine (abs_sub _ _).trans ?_
  have hterm1 : |-(β * cTilde / 2) * (Real.log (1 - w) + w)| =
      |β| * cTilde / 2 * |Real.log (1 - w) + w| := by
    have hc_pos : 0 < cTilde := by linarith
    rw [neg_mul, abs_neg, abs_mul, abs_div, abs_mul, abs_of_pos hc_pos,
      abs_of_pos (a := (2 : ℝ)) two_pos]
  have hterm2 : |β / 2 * r ^ 2 / (1 + cTilde)| = |β| / 2 * r ^ 2 / (1 + cTilde) := by
    rw [abs_div, abs_mul, abs_div, abs_of_pos (a := (2 : ℝ)) two_pos,
      abs_of_nonneg (sq_nonneg r), abs_of_pos hcR_pos]
  rw [hterm1, hterm2]
  have hc_le : cTilde * w ^ 2 ≤ r ^ 4 / (1 + cTilde) := by
    dsimp only [w]
    rw [div_pow, mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hcR_pos) hcR_pos]
    nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
  have h1 : |β| * cTilde / 2 * |Real.log (1 - w) + w| ≤ |β| * r ^ 4 / (1 + cTilde) := by
    calc |β| * cTilde / 2 * |Real.log (1 - w) + w|
        ≤ |β| * cTilde / 2 * (2 * w ^ 2) := mul_le_mul_of_nonneg_left hlog_bd (by positivity)
      _ = |β| * (cTilde * w ^ 2) := by ring
      _ ≤ |β| * (r ^ 4 / (1 + cTilde)) := mul_le_mul_of_nonneg_left hc_le (abs_nonneg β)
      _ = |β| * r ^ 4 / (1 + cTilde) := by ring
  linarith [show |β| * r ^ 4 / (1 + cTilde) + |β| / 2 * r ^ 2 / (1 + cTilde) =
    (|β| * r ^ 4 + |β| / 2 * r ^ 2) / (1 + cTilde) by ring]

/-- Pointwise $\tilde{c} \to \infty$ convergence of `strongTruncatedPotential` to
`ginibrePotential` (`ABEv2.tex`, line 772). -/
theorem tendsto_strongTruncatedPotential_atTop (β r : ℝ) :
    Tendsto (fun cTilde : ℝ ↦ strongTruncatedPotential β cTilde r) atTop
      (𝓝 (ginibrePotential β r)) := by
  have hsqrt : Tendsto (fun cTilde : ℝ ↦ Real.sqrt (1 + cTilde)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)
  have hcoe : Tendsto (fun cTilde : ℝ ↦ (strongTruncatedProfile β cTilde r : EReal)) atTop
      (𝓝 (ginibrePotential β r)) := by
    rw [ginibrePotential_def]
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp
      (tendsto_strongTruncatedProfile_atTop β r)
  refine hcoe.congr' ?_
  filter_upwards [hsqrt.eventually_gt_atTop r] with cTilde hc
  rw [strongTruncatedPotential_def]
  exact (ite_eq_left_iff.mpr fun h ↦ absurd hc h).symm

/-- Macroscopic density convergence as $\tilde{c} \to \infty$ (`ABEv2.tex`, Fig. 3 caption,
line 842): for $\beta \ne 0$ and $r > 0$,
$\frac{2}{\beta} \Delta Q^{\mathrm{trunc,s}}(r) \to 1$. -/
theorem tendsto_radialLaplacian_strongTruncatedProfile_atTop {β : ℝ} (hβ : β ≠ 0) {r : ℝ}
    (hr : 0 < r) :
    Tendsto (fun cTilde : ℝ ↦ 2 / β * radialLaplacian (strongTruncatedProfile β cTilde) r)
      atTop (𝓝 1) := by
  have hinv : Tendsto (fun cTilde : ℝ ↦ (1 : ℝ) / cTilde) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hinv2 : Tendsto (fun cTilde : ℝ ↦ (1 - r ^ 2) / cTilde) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hrat : Tendsto (fun cTilde : ℝ ↦
      (1 + (1 : ℝ) / cTilde) / (1 + (1 - r ^ 2) / cTilde) ^ 2) atTop (𝓝 1) := by
    have hnum : Tendsto (fun cTilde : ℝ ↦ (1 : ℝ) + (1 : ℝ) / cTilde) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv
    have hden : Tendsto (fun cTilde : ℝ ↦ ((1 : ℝ) + (1 - r ^ 2) / cTilde) ^ 2) atTop
        (𝓝 ((1 + 0) ^ 2)) :=
      (tendsto_const_nhds.add hinv2).pow 2
    have hdiv := hnum.div hden (by norm_num)
    simp only [add_zero, one_pow, div_one] at hdiv
    exact hdiv.congr fun _ ↦ rfl
  refine hrat.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (r ^ 2))] with cTilde hc
  have hc0 : 0 < cTilde := (le_max_left _ _).trans_lt hc
  have hcr : r ^ 2 < 1 + cTilde := by linarith [(le_max_right (0 : ℝ) (r ^ 2)).trans_lt hc]
  have hlt : r < Real.sqrt (1 + cTilde) := by
    rw [← Real.sqrt_sq hr.le]; exact Real.sqrt_lt_sqrt (sq_nonneg r) hcr
  rw [radialLaplacian_strongTruncatedProfile hβ hc0 ⟨hr, hlt⟩]
  have hden : 1 + cTilde - r ^ 2 ≠ 0 := by linarith
  have hc_ne : cTilde ≠ 0 := hc0.ne'
  rw [show (1 : ℝ) + (1 : ℝ) / cTilde = (1 + cTilde) / cTilde by field_simp [hc_ne]; ring,
    show (1 : ℝ) + (1 - r ^ 2) / cTilde = (1 + cTilde - r ^ 2) / cTilde by
      field_simp [hc_ne]; ring]
  field_simp [hc_ne, hden]

end Papers.arxiv_2206_08815
