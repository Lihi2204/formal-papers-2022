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

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Mittag-Leffler Ensembles: Suitability, Bulk/Edge Universality, and Origin Scaling

Formalizes under standard Lean axioms the Mittag-Leffler potential
$Q_N^{\mathrm{ML}}(z) = \frac{\beta}{2b} |z|^{2b} - \frac{2c}{N} \log |z|$ ($b > 0$, $c > -1$)
for $\beta \in \{2, 4\}$: definitions and Ginibre reduction at $(b, c) = (1, 0)$, radial Laplacian
and `IsSuitablePotential` verification with Theorem 1.2 bulk/edge limits, exact moments and
finite-$N$ incomplete Gamma formulas, and Proposition 1.4 origin limits with small-$\mathcal{T}$
power-law asymptotics.

## Main declarations (in `Papers.arxiv_2206_08815`)

* `mittagLefflerLimProfile`, `mittagLefflerPotential`, `mittagLefflerLimProfile_one`,
  `mittagLefflerPotential_one_zero`, `radialLaplacian_mittagLefflerLimProfile`,
  `isSuitablePotential_mittagLeffler`
* `tendsto_mittagLeffler_complexNumberVariance_bulk`,
  `tendsto_mittagLeffler_complexNumberVariance_edge`,
  `tendsto_mittagLeffler_symplecticNumberVariance_bulk`,
  `tendsto_mittagLeffler_symplecticNumberVariance_edge`
* `planarMoment_mittagLeffler`, `lowerTruncMoment_div_planarMoment_mittagLeffler`,
  `upperTruncMoment_div_planarMoment_mittagLeffler`, `complexExpectedCount_mittagLeffler`,
  `complexNumberVariance_mittagLeffler`, `symplecticExpectedCount_mittagLeffler`,
  `symplecticNumberVariance_mittagLeffler`
* `tendsto_mittagLeffler_complexExpectedCount_micro`,
  `tendsto_mittagLeffler_complexNumberVariance_micro`,
  `tendsto_mittagLeffler_symplecticExpectedCount_micro`,
  `tendsto_mittagLeffler_symplecticNumberVariance_micro`,
  `isEquivalent_mittagLeffler_expected_nhdsGT_zero`,
  `isEquivalent_mittagLeffler_variance_nhdsGT_zero`,
  `isEquivalent_finite_mittagLeffler_complexExpected_nhdsGT_zero`,
  `isEquivalent_finite_mittagLeffler_complexVariance_nhdsGT_zero`,
  `isEquivalent_finite_mittagLeffler_symplecticExpected_nhdsGT_zero`,
  `isEquivalent_finite_mittagLeffler_symplecticVariance_nhdsGT_zero`

## Source correspondence

* `ABEv2.tex`: Section 1.3 (`\eqref{g ML potential}`,
  `\eqref{ML macro density}`, lines 478–492), Proposition 1.4 (`\label{Prop_number variance ML
  ensemble}`, `\eqref{EN ML micro}`, `\eqref{VN ML micro}`, `\eqref{EVMLsmallT}`, lines 501–520),
  and Section 4.2 (`\eqref{EN ML}`, `\eqref{VN ML}`, lines 1614–1643).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_08815

open Asymptotics Filter MeasureTheory Set
open scoped Nat Real Topology

/-! ### 1. Mittag-Leffler potential, macroscopic density, and suitability -/

/-- Limiting radial profile $g^{\mathrm{ML}}(r) = \frac{\beta}{2b} r^{2b}$ (`\eqref{g ML
potential}`). -/
def mittagLefflerLimProfile (β b r : ℝ) : ℝ := β / (2 * b) * r ^ (2 * b)

theorem mittagLefflerLimProfile_def (β b r : ℝ) :
    mittagLefflerLimProfile β b r = β / (2 * b) * r ^ (2 * b) := by rfl

/-- Extended-real potential $Q_N^{\mathrm{ML}}(r) = \frac{\beta}{2b} r^{2b} - \frac{2c}{N} \log r$
(`\eqref{g ML potential}`). -/
def mittagLefflerPotential (β b c : ℝ) (N : ℕ) (r : ℝ) : EReal :=
  (mittagLefflerLimProfile β b r - (2 * c / (N : ℝ)) * Real.log r : EReal)

theorem mittagLefflerPotential_def (β b c : ℝ) (N : ℕ) (r : ℝ) :
    mittagLefflerPotential β b c N r =
      (mittagLefflerLimProfile β b r - (2 * c / (N : ℝ)) * Real.log r : EReal) := by rfl

/-- At `b = 1`, `mittagLefflerLimProfile` reduces everywhere to `ginibreRadialProfile`. -/
theorem mittagLefflerLimProfile_one (β r : ℝ) :
    mittagLefflerLimProfile β 1 r = ginibreRadialProfile β r := by
  rw [mittagLefflerLimProfile_def, ginibreRadialProfile_def, mul_one, Real.rpow_two]

/-- At `b = 1` and `c = 0`, `mittagLefflerPotential` reduces everywhere to `ginibrePotential`. -/
theorem mittagLefflerPotential_one_zero (β : ℝ) (N : ℕ) (r : ℝ) :
    mittagLefflerPotential β 1 0 N r = ginibrePotential β r := by
  rw [mittagLefflerPotential_def, mittagLefflerLimProfile_one, ginibrePotential_def]; simp

private def mittagLefflerSeq (β b c : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  mittagLefflerLimProfile β b r - (2 * c / (N : ℝ)) * Real.log r

private lemma hasDerivAt_mittagLefflerLimProfile {β b r : ℝ} (hb : b ≠ 0) (hr : 0 < r) :
    HasDerivAt (mittagLefflerLimProfile β b) (β * r ^ (2 * b - 1)) r :=
  ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul (β / (2 * b))).congr_deriv
    (by have : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb; field_simp [this])

private lemma deriv_mittagLefflerLimProfile {β b r : ℝ} (hb : b ≠ 0) (hr : 0 < r) :
    deriv (mittagLefflerLimProfile β b) r = β * r ^ (2 * b - 1) :=
  (hasDerivAt_mittagLefflerLimProfile hb hr).deriv

private lemma deriv2_mittagLefflerLimProfile {β b r : ℝ} (hb : b ≠ 0) (hr : 0 < r) :
    deriv (deriv (mittagLefflerLimProfile β b)) r = β * (2 * b - 1) * r ^ (2 * b - 2) := by
  have heq : deriv (mittagLefflerLimProfile β b) =ᶠ[𝓝 r] fun u ↦ β * u ^ (2 * b - 1) :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun u hu ↦ deriv_mittagLefflerLimProfile hb hu
  have hd := ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul β).congr_of_eventuallyEq heq
  rw [hd.deriv, show 2 * b - 1 - 1 = 2 * b - 2 by ring]; ring

private lemma radialLaplacian_mittagLefflerLimProfile_eq {β b r : ℝ} (hb : b ≠ 0) (hr : 0 < r) :
    radialLaplacian (mittagLefflerLimProfile β b) r = β * b / 2 * r ^ (2 * b - 2) := by
  rw [radialLaplacian_def, deriv2_mittagLefflerLimProfile hb hr,
    deriv_mittagLefflerLimProfile hb hr, mul_div_assoc, ← Real.rpow_sub_one hr.ne' (2 * b - 1),
    show 2 * b - 1 - 1 = 2 * b - 2 by ring]; ring

/-- Macroscopic radial Laplacian identity (`\eqref{ML macro density}`):
$\frac{2}{\beta} \Delta Q^{\mathrm{ML}}(r) = b r^{2b - 2}$ for $\beta \ne 0$, $b > 0$, $r > 0$. -/
theorem radialLaplacian_mittagLefflerLimProfile {β b r : ℝ} (hβ : β ≠ 0) (hb : 0 < b)
    (hr : 0 < r) :
    2 / β * radialLaplacian (mittagLefflerLimProfile β b) r = b * r ^ (2 * b - 2) := by
  rw [radialLaplacian_mittagLefflerLimProfile_eq hb.ne' hr]; field_simp [hβ]

private lemma deriv_mittagLefflerSeq {β b c : ℝ} (hb : b ≠ 0) (N : ℕ) {r : ℝ} (hr : 0 < r) :
    deriv (mittagLefflerSeq β b c N) r =
      deriv (mittagLefflerLimProfile β b) r - (2 * c / (N : ℝ)) / r := by
  have hd : HasDerivAt (mittagLefflerSeq β b c N)
      (β * r ^ (2 * b - 1) - (2 * c / (N : ℝ)) * r⁻¹) r :=
    (hasDerivAt_mittagLefflerLimProfile (β := β) hb hr).sub
      ((Real.hasDerivAt_log hr.ne').const_mul (2 * c / (N : ℝ)))
  rw [hd.deriv, deriv_mittagLefflerLimProfile hb hr]; ring

private lemma deriv2_mittagLefflerSeq {β b c : ℝ} (hb : b ≠ 0) (N : ℕ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (mittagLefflerSeq β b c N)) r =
      deriv (deriv (mittagLefflerLimProfile β b)) r + (2 * c / (N : ℝ)) / r ^ 2 := by
  have heq : deriv (mittagLefflerSeq β b c N) =ᶠ[𝓝 r]
      fun u ↦ β * u ^ (2 * b - 1) - (2 * c / (N : ℝ)) * u⁻¹ :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun u hu ↦ by
      rw [deriv_mittagLefflerSeq hb N hu, deriv_mittagLefflerLimProfile hb hu, div_eq_mul_inv]
  have hd1 := (Real.hasDerivAt_rpow_const (p := 2 * b - 1) (Or.inl hr.ne')).const_mul β
  have hd2 := (hasDerivAt_inv hr.ne').const_mul (2 * c / (N : ℝ))
  rw [((hd1.sub hd2).congr_of_eventuallyEq heq).deriv, deriv2_mittagLefflerLimProfile hb hr,
    show 2 * b - 1 - 1 = 2 * b - 2 by ring]; ring

private lemma radialWeight_mittagLeffler {β b c : ℝ} {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr : 0 < r) :
    radialWeight N (mittagLefflerPotential β b c N) r =
      r ^ (2 * c) * Real.exp (-(β * (N : ℝ) / (2 * b) * r ^ (2 * b))) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [radialWeight_coe (mittagLefflerPotential_def β b c N r), Real.rpow_def_of_pos hr,
    ← Real.exp_add]
  congr 1; rw [mittagLefflerLimProfile_def]; field_simp [hN_ne]; ring

/-- The Mittag-Leffler potential `mittagLefflerPotential β b c` is suitable in the sense of
`IsSuitablePotential` for all $\beta > 0$, $b > 0$, and $c > -1$. -/
theorem isSuitablePotential_mittagLeffler {β b c : ℝ} (hβ : 0 < β) (hb : 0 < b) (hc : -1 < c) :
    IsSuitablePotential β (mittagLefflerPotential β b c) (mittagLefflerLimProfile β b) := by
  rw [isSuitablePotential_iff]
  refine ⟨⊤, mittagLefflerSeq β b c, EReal.coe_lt_top 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N _
    rw [show mittagLefflerPotential β b c N = fun r ↦
        ((β / (2 * b) * r ^ (2 * b) - 2 * c / (N : ℝ) * Real.log r : ℝ) : EReal) from rfl]
    exact measurable_coe_real_ereal.comp ((measurable_const.mul (measurable_id.pow_const _)).sub
      (measurable_const.mul Real.measurable_log))
  · intro N _ r _; rfl
  · intro N _ r _ hge; exact absurd hge (not_le.mpr (EReal.coe_lt_top r))
  · intro _ N hN
    have hgt : Tendsto (fun r : ℝ ↦ Real.log r / r ^ (2 * b)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (isLittleO_log_rpow_atTop (by positivity : 0 < 2 * b)).tendsto_div_nhds_zero
        (eventually_gt_atTop 1 |>.mono fun r hr ↦
          div_pos (Real.log_pos hr) (Real.rpow_pos_of_pos (zero_lt_one.trans hr) _))
    have hinv : Tendsto (fun r : ℝ ↦ r ^ (2 * b) / Real.log r) atTop atTop :=
      hgt.inv_tendsto_nhdsGT_zero.congr fun _ ↦ by simp only [Pi.inv_apply, inv_div]
    have hlim := tendsto_atTop_add_const_right _ (-(2 * c / (N : ℝ)))
      (hinv.const_mul_atTop (by positivity : 0 < β / (2 * b)))
    refine hlim.congr' (eventually_gt_atTop (1 : ℝ) |>.mono fun r hr ↦ ?_)
    dsimp only [mittagLefflerSeq, mittagLefflerLimProfile]
    field_simp [(Real.log_pos hr).ne']; ring
  · intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hint := (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < 2 * c + 1)
      (by positivity : 0 < 2 * b) (by positivity : 0 < β * (N : ℝ) / (2 * b))).mono_set
      (Ioo_subset_Ioi_self : Ioo (0 : ℝ) 1 ⊆ Ioi 0)
    refine hint.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
    dsimp only; rw [radialWeight_mittagLeffler hN hr.1, ← mul_assoc, mul_comm r,
      ← Real.rpow_add_one hr.1.ne', neg_mul]
  · have hD : {r : ℝ | 0 < r ∧ (r : EReal) < ⊤} = Ioi 0 := Set.ext fun _ ↦ by simp
    have hc2 : ContDiffOn ℝ 2 (mittagLefflerLimProfile β b) (Ioi 0) :=
      contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun _ hr ↦ hr.ne')
    rw [hD]
    exact ⟨hc2, fun N _ ↦ hc2.sub (contDiffOn_const.mul (contDiffOn_id.log fun _ hr ↦ hr.ne'))⟩
  · intro r hr
    rw [radialLaplacian_mittagLefflerLimProfile_eq hb.ne' hr.1]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos hr.1 _)
  · intro N _ r hr
    have hlap : radialLaplacian (mittagLefflerSeq β b c N) r =
        radialLaplacian (mittagLefflerLimProfile β b) r := by
      rw [radialLaplacian_def, radialLaplacian_def, deriv2_mittagLefflerSeq hb.ne' N hr.1,
        deriv_mittagLefflerSeq hb.ne' N hr.1]; field_simp [hr.1.ne']; ring
    rw [hlap, radialLaplacian_mittagLefflerLimProfile_eq hb.ne' hr.1]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos hr.1 _)
  · refine ⟨?_, by rw [deriv_mittagLefflerLimProfile hb.ne' zero_lt_one, Real.one_rpow, mul_one]⟩
    have hlim : Tendsto (fun r : ℝ ↦ β * r ^ (2 * b)) (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto (fun r : ℝ ↦ β * r ^ (2 * b)) (𝓝[>] 0) (𝓝 (β * (0 : ℝ) ^ (2 * b))) :=
        tendsto_nhdsWithin_of_tendsto_nhds (continuous_const.mul
          (Real.continuous_rpow_const (by positivity))).continuousAt.tendsto
      rwa [Real.zero_rpow (by positivity), mul_zero] at ht
    refine hlim.congr' (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ ?_)
    dsimp only; rw [deriv_mittagLefflerLimProfile hb.ne' hr, mul_left_comm, mul_comm r,
      ← Real.rpow_add_one hr.ne', sub_add_cancel]
  · intro r₁ r₂ hr₁ _ _
    constructor
    · rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      have ht : Tendsto (fun N : ℕ ↦ (2 * |c| / r₁) / Real.sqrt (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_lt_nhds hε)]
        with N hN hlt r hr
      have hr_pos : 0 < r := hr₁.trans_le hr.1
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
      have hsq_eq : Real.sqrt (N : ℝ) * (2 * |c| / (N : ℝ) / r) =
          (2 * |c| / r) / Real.sqrt (N : ℝ) := by
        rw [eq_div_iff hsq_pos.ne', mul_right_comm, Real.mul_self_sqrt hN_pos.le]
        field_simp [hN_pos.ne', hr_pos.ne']
      rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, deriv_mittagLefflerSeq hb.ne' N hr_pos,
        sub_sub_cancel_left, abs_mul, abs_neg, abs_div, abs_div, abs_mul, abs_of_pos hsq_pos,
        abs_of_pos two_pos, abs_of_pos hN_pos, abs_of_pos hr_pos, hsq_eq]
      exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hr₁ hr.1)
        hsq_pos.le).trans_lt hlt
    · rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      have ht : Tendsto (fun N : ℕ ↦ (2 * |c| / r₁ ^ 2) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
      filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_lt_nhds hε)]
        with N hN hlt r hr
      have hr_pos : 0 < r := hr₁.trans_le hr.1
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.dist_eq, deriv2_mittagLefflerSeq hb.ne' N hr_pos, sub_add_cancel_left, abs_neg,
        abs_div, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hN_pos,
        abs_of_pos (sq_pos_of_pos hr_pos), div_div, mul_comm (N : ℝ), ← div_div]
      exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
        (sq_pos_of_pos hr₁) (pow_le_pow_left₀ hr₁.le hr.1 2)) hN_pos.le).trans_lt hlt

/-- Bulk number-variance limit (`\eqref{VN bulk}`) for the complex Mittag-Leffler ensemble
($\beta = 2$, $b > 0$, $c > -1$, $a \in (0, 1)$). -/
theorem tendsto_mittagLeffler_complexNumberVariance_bulk {b c : ℝ} (hb : 0 < b) (hc : -1 < c)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦
        2 / Real.sqrt ((N : ℝ) * (b * a ^ (2 * b - 2))) *
          complexNumberVariance N (mittagLefflerPotential 2 b c N) a)
      atTop (𝓝 (2 * a / Real.sqrt Real.pi)) := by
  have hsuit := isSuitablePotential_mittagLeffler two_pos hb hc
  have hlim := tendsto_momentVarianceSum_bulk (d := 1) le_rfl (by simpa using hsuit) ha
  have hlap : radialLaplacian (mittagLefflerLimProfile 2 b) a = b * a ^ (2 * b - 2) := by
    rw [radialLaplacian_mittagLefflerLimProfile_eq hb.ne' ha.1]; ring
  refine hlim.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
  dsimp only; rw [complexNumberVariance_eq_sum (hsuit.hasFiniteMoments hN N) a,
    ← momentVarianceSum_one, hlap]; norm_num

/-- Edge number-variance limit (`\eqref{VN edge}`) for the complex Mittag-Leffler ensemble
($\beta = 2$, $b > 0$, $c > -1$, $S \in \mathbb{R}$). -/
theorem tendsto_mittagLeffler_complexNumberVariance_edge {b c : ℝ} (hb : 0 < b) (hc : -1 < c)
    (S : ℝ) :
    Tendsto (fun N : ℕ ↦
        2 / Real.sqrt ((N : ℝ) * b) *
          complexNumberVariance N (mittagLefflerPotential 2 b c N)
            (1 - S / Real.sqrt (2 * b * (N : ℝ))))
      atTop (𝓝 (2 / Real.sqrt Real.pi * edgeScalingFun S)) := by
  have hsuit := isSuitablePotential_mittagLeffler two_pos hb hc
  have hlim := tendsto_momentVarianceSum_edge (d := 1) le_rfl (by simpa using hsuit) S
  have hlap : radialLaplacian (mittagLefflerLimProfile 2 b) 1 = b := by
    rw [radialLaplacian_mittagLefflerLimProfile_eq hb.ne' zero_lt_one, Real.one_rpow]; ring
  refine hlim.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
  dsimp only; rw [complexNumberVariance_eq_sum (hsuit.hasFiniteMoments hN N) _,
    ← momentVarianceSum_one, hlap]; norm_num

/-- Bulk number-variance limit (`\eqref{VN bulk}`) for the symplectic Mittag-Leffler ensemble
($\beta = 4$, $b > 0$, $c > -1$, $a \in (0, 1)$). -/
theorem tendsto_mittagLeffler_symplecticNumberVariance_bulk {b c : ℝ} (hb : 0 < b) (hc : -1 < c)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦
        4 / Real.sqrt ((N : ℝ) * (2 * b * a ^ (2 * b - 2))) *
          symplecticNumberVariance N (mittagLefflerPotential 4 b c N) a)
      atTop (𝓝 (2 * a / Real.sqrt Real.pi)) := by
  have hsuit := isSuitablePotential_mittagLeffler (β := 4) (by norm_num) hb hc
  have hlim := tendsto_momentVarianceSum_bulk (d := 2) (by omega) (by norm_num; exact hsuit) ha
  have hlap : radialLaplacian (mittagLefflerLimProfile 4 b) a = 2 * b * a ^ (2 * b - 2) := by
    rw [radialLaplacian_mittagLefflerLimProfile_eq hb.ne' ha.1]; ring
  refine hlim.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
  dsimp only; rw [symplecticNumberVariance_eq_sum (hsuit.hasFiniteMoments hN (2 * N)) a,
    ← momentVarianceSum_two, hlap]; norm_num

/-- Edge number-variance limit (`\eqref{VN edge}`) for the symplectic Mittag-Leffler ensemble
($\beta = 4$, $b > 0$, $c > -1$, $S \in \mathbb{R}$). -/
theorem tendsto_mittagLeffler_symplecticNumberVariance_edge {b c : ℝ} (hb : 0 < b) (hc : -1 < c)
    (S : ℝ) :
    Tendsto (fun N : ℕ ↦
        4 / Real.sqrt ((N : ℝ) * (2 * b)) *
          symplecticNumberVariance N (mittagLefflerPotential 4 b c N)
            (1 - S / Real.sqrt (4 * b * (N : ℝ))))
      atTop (𝓝 (2 / Real.sqrt Real.pi * edgeScalingFun S)) := by
  have hsuit := isSuitablePotential_mittagLeffler (β := 4) (by norm_num) hb hc
  have hlim := tendsto_momentVarianceSum_edge (d := 2) (by omega) (by norm_num; exact hsuit) S
  have hlap : radialLaplacian (mittagLefflerLimProfile 4 b) 1 = 2 * b := by
    rw [radialLaplacian_mittagLefflerLimProfile_eq hb.ne' zero_lt_one, Real.one_rpow]; ring
  refine hlim.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
  dsimp only; rw [symplecticNumberVariance_eq_sum (hsuit.hasFiniteMoments hN (2 * N)) _,
    ← momentVarianceSum_two, hlap, show 2 * (2 * b) * (N : ℝ) = 4 * b * (N : ℝ) by ring]; norm_num

/-! ### 2. Exact radial moments and finite-$N$ formulas -/

private lemma two_mul_integral_Ioi_mittagLeffler {β b c : ℝ} (hβ : 0 < β) (hb : 0 < b)
    (hc : -1 < c) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    2 * ∫ r in Ioi a, r ^ (2 * j + 1) * radialWeight N (mittagLefflerPotential β b c N) r =
      (1 / b) * (2 * b / (β * (N : ℝ))) ^ (((j : ℝ) + c + 1) / b) *
        Real.upperIncompleteGamma (((j : ℝ) + c + 1) / b)
          (β * (N : ℝ) / (2 * b) * a ^ (2 * b)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let K : ℝ := β * (N : ℝ) / (2 * b)
  let s : ℝ := ((j : ℝ) + c + 1) / b
  have hK : 0 < K := by dsimp [K]; positivity
  have hs : 0 < s := by dsimp [s]; exact div_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]) hb
  have hb2 : 0 < 2 * b := by positivity
  let ψ : ℝ → ℝ := fun t ↦ (t / K) ^ (1 / (2 * b))
  have himg : ψ '' Ioi (K * a ^ (2 * b)) = Ioi a := by
    ext r; simp only [mem_image, mem_Ioi, ψ]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hr := Real.rpow_lt_rpow (Real.rpow_nonneg ha _) ((lt_div_iff₀' hK).mpr ht)
        (by positivity : 0 < 1 / (2 * b))
      rwa [← Real.rpow_mul ha, mul_one_div_cancel hb2.ne', Real.rpow_one] at hr
    · intro hr
      refine ⟨K * r ^ (2 * b), mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha hr hb2) hK, ?_⟩
      rw [mul_div_cancel_left₀ _ hK.ne', ← Real.rpow_mul (ha.trans hr.le),
        mul_one_div_cancel hb2.ne', Real.rpow_one]
  have hpos : ∀ t ∈ Ioi (K * a ^ (2 * b)), 0 < t :=
    fun _ ht ↦ lt_of_le_of_lt (mul_nonneg hK.le (Real.rpow_nonneg ha _)) ht
  have hderiv : ∀ t ∈ Ioi (K * a ^ (2 * b)), HasDerivWithinAt ψ
      (1 / (2 * b) * (t / K) ^ (1 / (2 * b) - 1) * K⁻¹) (Ioi (K * a ^ (2 * b))) t := fun t ht ↦ by
    dsimp only [ψ]
    exact (((Real.hasDerivAt_rpow_const (p := 1 / (2 * b))
      (Or.inl (div_pos (hpos t ht) hK).ne')).comp t ((hasDerivAt_id' t).div_const K)).congr_deriv
      (by rw [one_div K])).hasDerivWithinAt
  have hinj : InjOn ψ (Ioi (K * a ^ (2 * b))) := fun t₁ ht₁ t₂ ht₂ h ↦ by
    have hpow := congrArg (fun x : ℝ ↦ x ^ (2 * b)) h
    dsimp [ψ] at hpow
    rw [← Real.rpow_mul (div_pos (hpos t₁ ht₁) hK).le,
      ← Real.rpow_mul (div_pos (hpos t₂ ht₂) hK).le,
      one_div_mul_cancel hb2.ne', Real.rpow_one, Real.rpow_one] at hpow
    exact mul_right_cancel₀ (inv_ne_zero hK.ne') hpow
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
    ← integral_const_mul]
  have hcongr : EqOn
      (fun t : ℝ ↦ 2 * (|1 / (2 * b) * (t / K) ^ (1 / (2 * b) - 1) * K⁻¹| •
        (ψ t ^ (2 * j + 1) * radialWeight N (mittagLefflerPotential β b c N) (ψ t))))
      (fun t : ℝ ↦ ((1 / b) * (2 * b / (β * (N : ℝ))) ^ s) * (t ^ (s - 1) * Real.exp (-t)))
      (Ioi (K * a ^ (2 * b))) := fun t ht ↦ by
    have ht_pos : 0 < t := hpos t ht
    have htk_pos : 0 < t / K := div_pos ht_pos hK
    have hr_pos : 0 < ψ t := Real.rpow_pos_of_pos htk_pos _
    have hr2b : (ψ t) ^ (2 * b) = t / K := by
      dsimp [ψ]; rw [← Real.rpow_mul htk_pos.le, one_div_mul_cancel hb2.ne', Real.rpow_one]
    have hpow_comb : (ψ t) ^ (2 * j + 1) * (ψ t) ^ (2 * c) =
        (t / K) ^ ((2 * (j : ℝ) + 2 * c + 1) / (2 * b)) := by
      rw [← Real.rpow_natCast (ψ t) (2 * j + 1), ← Real.rpow_add hr_pos]
      dsimp [ψ]; rw [← Real.rpow_mul htk_pos.le]; congr 1; push_cast; ring
    have htk_pow : (t / K) ^ (1 / (2 * b) - 1) * (t / K) ^ ((2 * (j : ℝ) + 2 * c + 1) / (2 * b)) =
        (t / K) ^ (s - 1) := by
      rw [← Real.rpow_add htk_pos]; congr 1; dsimp [s]; field_simp [hb.ne']; ring
    have hinv_k : K⁻¹ * (t / K) ^ (s - 1) = (2 * b / (β * (N : ℝ))) ^ s * t ^ (s - 1) := by
      rw [div_eq_mul_inv, show K⁻¹ = 2 * b / (β * (N : ℝ)) by dsimp [K]; rw [inv_div],
        mul_comm t, Real.mul_rpow (by positivity) ht_pos.le, ← mul_assoc,
        mul_comm (2 * b / (β * (N : ℝ))), ← Real.rpow_add_one (by positivity), sub_add_cancel]
    change 2 * (|1 / (2 * b) * (t / K) ^ (1 / (2 * b) - 1) * K⁻¹| *
        (ψ t ^ (2 * j + 1) * radialWeight N (mittagLefflerPotential β b c N) (ψ t))) = _
    rw [abs_of_pos (by positivity), radialWeight_mittagLeffler hN hr_pos,
      show -(β * (N : ℝ) / (2 * b) * ψ t ^ (2 * b)) = -t by
        change -(K * ψ t ^ (2 * b)) = -t; rw [hr2b, mul_div_cancel₀ _ hK.ne'],
      ← mul_assoc _ ((ψ t) ^ (2 * c)), hpow_comb,
      show 2 * (1 / (2 * b) * (t / K) ^ (1 / (2 * b) - 1) * K⁻¹ *
          ((t / K) ^ ((2 * (j : ℝ) + 2 * c + 1) / (2 * b)) * Real.exp (-t))) =
        (2 * (1 / (2 * b))) * (K⁻¹ * ((t / K) ^ (1 / (2 * b) - 1) *
          (t / K) ^ ((2 * (j : ℝ) + 2 * c + 1) / (2 * b)))) * Real.exp (-t) by ring,
      htk_pow, hinv_k, show 2 * (1 / (2 * b)) = 1 / b by field_simp [hb.ne']]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.upperIncompleteGamma_eq_integral (by positivity)]

/-- Exact full planar moment of `mittagLefflerPotential β b c N` ($\beta > 0$, $b > 0$, $c > -1$,
$N \ge 1$): $h_j = \frac{1}{b} \left(\frac{2b}{\beta N}\right)^{\frac{j+c+1}{b}}
\Gamma\!\left(\frac{j+c+1}{b}\right)$ (`ABEv2.tex`, line 1618). -/
theorem planarMoment_mittagLeffler {β b c : ℝ} (hβ : 0 < β) (hb : 0 < b) (hc : -1 < c)
    {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    planarMoment N (mittagLefflerPotential β b c N) j =
      (1 / b) * (2 * b / (β * (N : ℝ))) ^ (((j : ℝ) + c + 1) / b) *
        Real.Gamma (((j : ℝ) + c + 1) / b) := by
  rw [planarMoment_eq_radial, two_mul_integral_Ioi_mittagLeffler hβ hb hc hN j le_rfl,
    Real.zero_rpow (by positivity), mul_zero,
    Real.upperIncompleteGamma_zero_right (div_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]) hb)]

/-- Ratio of the upper truncated moment to the full planar moment for `mittagLefflerPotential`:
$h_{j,2}(a) / h_j = Q\!\left(\frac{j+c+1}{b}, \frac{\beta N}{2b} a^{2b}\right)$. -/
theorem upperTruncMoment_div_planarMoment_mittagLeffler {β b c : ℝ} (hβ : 0 < β) (hb : 0 < b)
    (hc : -1 < c) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    upperTruncMoment N (mittagLefflerPotential β b c N) j a /
        planarMoment N (mittagLefflerPotential β b c N) j =
      Real.regularizedUpperGamma (((j : ℝ) + c + 1) / b)
        (β * (N : ℝ) / (2 * b) * a ^ (2 * b)) := by
  have hs : 0 < ((j : ℝ) + c + 1) / b := div_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]) hb
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hG_ne : Real.Gamma (((j : ℝ) + c + 1) / b) ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have hpre_ne : (1 / b) * (2 * b / (β * (N : ℝ))) ^ (((j : ℝ) + c + 1) / b) ≠ 0 := by positivity
  rw [upperTruncMoment_eq_radial N _ j ha, two_mul_integral_Ioi_mittagLeffler hβ hb hc hN j ha,
    planarMoment_mittagLeffler hβ hb hc hN j, Real.regularizedUpperGamma_of_pos_left hs]
  field_simp [hpre_ne, hG_ne]

/-- Ratio of the lower truncated moment to the full planar moment for `mittagLefflerPotential`:
$h_{j,1}(a) / h_j = P\!\left(\frac{j+c+1}{b}, \frac{\beta N}{2b} a^{2b}\right)$. -/
theorem lowerTruncMoment_div_planarMoment_mittagLeffler {β b c : ℝ} (hβ : 0 < β) (hb : 0 < b)
    (hc : -1 < c) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    lowerTruncMoment N (mittagLefflerPotential β b c N) j a /
        planarMoment N (mittagLefflerPotential β b c N) j =
      TauCeti.regularizedGamma (((j : ℝ) + c + 1) / b)
        (β * (N : ℝ) / (2 * b) * a ^ (2 * b)) := by
  have hmom := (isSuitablePotential_mittagLeffler hβ hb hc).hasFiniteMoments hN (j + 1)
  have hint := ((hasFiniteMoments_iff N (j + 1) _).mp hmom).2 j (Nat.lt_succ_self j) |>.1
  have hs : 0 < ((j : ℝ) + c + 1) / b := div_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]) hb
  have hpart := Real.regularizedGamma_add_regularizedUpperGamma hs
    (β * (N : ℝ) / (2 * b) * a ^ (2 * b))
  have hup := upperTruncMoment_div_planarMoment_mittagLeffler hβ hb hc hN j ha
  have h1 := congrArg (· / planarMoment N (mittagLefflerPotential β b c N) j)
    (planarMoment_eq_lowerTruncMoment_add_upperTruncMoment ha hint).symm
  rw [div_self (hmom.planarMoment_pos (Nat.lt_succ_self j)).ne', add_div] at h1; linarith

/-- Finite-$N$ expected disc count for the complex Mittag-Leffler ensemble ($\beta = 2$,
`\eqref{EN ML}`). -/
theorem complexExpectedCount_mittagLeffler {b c : ℝ} (hb : 0 < b) (hc : -1 < c) {N : ℕ}
    (hN : 1 ≤ N) {a : ℝ} (ha : 0 ≤ a) :
    complexExpectedCount N (mittagLefflerPotential 2 b c N) a =
      ∑ j ∈ Finset.range N,
        TauCeti.regularizedGamma (((j : ℝ) + c + 1) / b) ((N : ℝ) * a ^ (2 * b) / b) := by
  rw [complexExpectedCount_eq_sum
    ((isSuitablePotential_mittagLeffler two_pos hb hc).hasFiniteMoments hN N) a]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lowerTruncMoment_div_planarMoment_mittagLeffler two_pos hb hc hN j ha]; congr 1; ring

/-- Finite-$N$ number variance for the complex Mittag-Leffler ensemble ($\beta = 2$,
`\eqref{VN ML}`). -/
theorem complexNumberVariance_mittagLeffler {b c : ℝ} (hb : 0 < b) (hc : -1 < c) {N : ℕ}
    (hN : 1 ≤ N) {a : ℝ} (ha : 0 ≤ a) :
    complexNumberVariance N (mittagLefflerPotential 2 b c N) a =
      ∑ j ∈ Finset.range N,
        TauCeti.regularizedGamma (((j : ℝ) + c + 1) / b) ((N : ℝ) * a ^ (2 * b) / b) *
          Real.regularizedUpperGamma (((j : ℝ) + c + 1) / b) ((N : ℝ) * a ^ (2 * b) / b) := by
  rw [complexNumberVariance_eq_sum
    ((isSuitablePotential_mittagLeffler two_pos hb hc).hasFiniteMoments hN N) a]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sq, mul_div_mul_comm, lowerTruncMoment_div_planarMoment_mittagLeffler two_pos hb hc hN j ha,
    upperTruncMoment_div_planarMoment_mittagLeffler two_pos hb hc hN j ha]; congr 2 <;> ring

/-- Finite-$N$ expected disc count for the symplectic Mittag-Leffler ensemble ($\beta = 4$,
`ABEv2.tex`, line 1635). -/
theorem symplecticExpectedCount_mittagLeffler {b c : ℝ} (hb : 0 < b) (hc : -1 < c) {N : ℕ}
    (hN : 1 ≤ N) {a : ℝ} (ha : 0 ≤ a) :
    symplecticExpectedCount N (mittagLefflerPotential 4 b c N) a =
      ∑ j ∈ Finset.range N,
        TauCeti.regularizedGamma ((2 * (j : ℝ) + c + 2) / b) (2 * (N : ℝ) * a ^ (2 * b) / b) := by
  have hmom := (isSuitablePotential_mittagLeffler (β := 4) (by norm_num) hb hc).hasFiniteMoments hN
  rw [symplecticExpectedCount_eq_sum (hmom (2 * N)) a]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lowerTruncMoment_div_planarMoment_mittagLeffler (β := 4) (by norm_num) hb hc hN _ ha]
  push_cast; congr 1 <;> ring

/-- Finite-$N$ number variance for the symplectic Mittag-Leffler ensemble ($\beta = 4$,
`ABEv2.tex`, line 1636). -/
theorem symplecticNumberVariance_mittagLeffler {b c : ℝ} (hb : 0 < b) (hc : -1 < c) {N : ℕ}
    (hN : 1 ≤ N) {a : ℝ} (ha : 0 ≤ a) :
    symplecticNumberVariance N (mittagLefflerPotential 4 b c N) a =
      ∑ j ∈ Finset.range N,
        TauCeti.regularizedGamma ((2 * (j : ℝ) + c + 2) / b) (2 * (N : ℝ) * a ^ (2 * b) / b) *
          Real.regularizedUpperGamma ((2 * (j : ℝ) + c + 2) / b)
            (2 * (N : ℝ) * a ^ (2 * b) / b) := by
  have hmom := (isSuitablePotential_mittagLeffler (β := 4) (by norm_num) hb hc).hasFiniteMoments hN
  rw [symplecticNumberVariance_eq_sum (hmom (2 * N)) a]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sq, mul_div_mul_comm,
    lowerTruncMoment_div_planarMoment_mittagLeffler (β := 4) (by norm_num) hb hc hN (2 * j + 1) ha,
    upperTruncMoment_div_planarMoment_mittagLeffler (β := 4) (by norm_num) hb hc hN (2 * j + 1) ha]
  push_cast; congr 2 <;> ring

/-! ### 3. Microscopic origin limits (Proposition 1.4) and small-$\mathcal{T}$ asymptotics -/

private lemma natCast_mul_scaled_rpow {b T : ℝ} (hb : 0 < b) (hT : 0 ≤ T) {N : ℕ}
    (hN : 1 ≤ N) :
    (N : ℝ) * (T / (N : ℝ) ^ (1 / (2 * b))) ^ (2 * b) / b = T ^ (2 * b) / b := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.div_rpow hT (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le,
    one_div_mul_cancel (by positivity : 2 * b ≠ 0), Real.rpow_one, mul_div_cancel₀ _ hN_pos.ne']

/-- Microscopic origin limit of the complex Mittag-Leffler expected disc count (Proposition 1.4,
`\eqref{EN ML micro}` at $\beta = 2$). -/
theorem tendsto_mittagLeffler_complexExpectedCount_micro {b c T : ℝ} (hb : 0 < b) (hc : -1 < c)
    (hT : 0 ≤ T) :
    Tendsto (fun N : ℕ ↦
        complexExpectedCount N (mittagLefflerPotential 2 b c N) (T / (N : ℝ) ^ (1 / (2 * b))))
      atTop (𝓝 (∑' k : ℕ, TauCeti.regularizedGamma ((2 * ((k + 1 : ℕ) : ℝ) + 2 * c) / (2 * b))
        (2 / (2 * b) * T ^ (2 * b)))) := by
  have hsum := (summable_regularizedGamma_add_mul (α₀ := (2 + 2 * c) / (2 * b)) (δ := 2 / (2 * b))
    (div_pos (by linarith) (by positivity)) (by positivity) (2 / (2 * b) * T ^ (2 * b))).hasSum
  refine (hsum.tendsto_sum_nat.congr' ?_).trans_eq
    (congrArg 𝓝 (tsum_congr fun k ↦ by push_cast; congr 1; ring))
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [complexExpectedCount_mittagLeffler hb hc hN (by positivity),
    natCast_mul_scaled_rpow hb hT hN]
  exact Finset.sum_congr rfl fun k _ ↦ by congr 1 <;> ring

/-- Microscopic origin limit of the complex Mittag-Leffler number variance (Proposition 1.4,
`\eqref{VN ML micro}` at $\beta = 2$). -/
theorem tendsto_mittagLeffler_complexNumberVariance_micro {b c T : ℝ} (hb : 0 < b) (hc : -1 < c)
    (hT : 0 ≤ T) :
    Tendsto (fun N : ℕ ↦
        complexNumberVariance N (mittagLefflerPotential 2 b c N) (T / (N : ℝ) ^ (1 / (2 * b))))
      atTop (𝓝 (∑' k : ℕ,
        TauCeti.regularizedGamma ((2 * ((k + 1 : ℕ) : ℝ) + 2 * c) / (2 * b))
          (2 / (2 * b) * T ^ (2 * b)) *
        Real.regularizedUpperGamma ((2 * ((k + 1 : ℕ) : ℝ) + 2 * c) / (2 * b))
          (2 / (2 * b) * T ^ (2 * b)))) := by
  have hsum := (summable_regularizedGamma_mul_regularizedUpperGamma_add_mul
    (α₀ := (2 + 2 * c) / (2 * b)) (δ := 2 / (2 * b))
    (div_pos (by linarith) (by positivity)) (by positivity) (2 / (2 * b) * T ^ (2 * b))).hasSum
  refine (hsum.tendsto_sum_nat.congr' ?_).trans_eq
    (congrArg 𝓝 (tsum_congr fun k ↦ by push_cast; congr 2 <;> ring))
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [complexNumberVariance_mittagLeffler hb hc hN (by positivity),
    natCast_mul_scaled_rpow hb hT hN]
  exact Finset.sum_congr rfl fun k _ ↦ by congr 2 <;> ring

/-- Microscopic origin limit of the symplectic Mittag-Leffler expected disc count (Proposition 1.4,
`\eqref{EN ML micro}` at $\beta = 4$). -/
theorem tendsto_mittagLeffler_symplecticExpectedCount_micro {b c T : ℝ} (hb : 0 < b) (hc : -1 < c)
    (hT : 0 ≤ T) :
    Tendsto (fun N : ℕ ↦
        symplecticExpectedCount N (mittagLefflerPotential 4 b c N) (T / (N : ℝ) ^ (1 / (2 * b))))
      atTop (𝓝 (∑' k : ℕ, TauCeti.regularizedGamma ((4 * ((k + 1 : ℕ) : ℝ) + 2 * c) / (2 * b))
        (4 / (2 * b) * T ^ (2 * b)))) := by
  have hsum := (summable_regularizedGamma_add_mul (α₀ := (4 + 2 * c) / (2 * b)) (δ := 4 / (2 * b))
    (div_pos (by linarith) (by positivity)) (by positivity) (4 / (2 * b) * T ^ (2 * b))).hasSum
  refine (hsum.tendsto_sum_nat.congr' ?_).trans_eq
    (congrArg 𝓝 (tsum_congr fun k ↦ by push_cast; congr 1; ring))
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [symplecticExpectedCount_mittagLeffler hb hc hN (by positivity), mul_assoc 2 (N : ℝ),
    mul_div_assoc 2 _ b, natCast_mul_scaled_rpow hb hT hN]
  exact Finset.sum_congr rfl fun k _ ↦ by congr 1 <;> ring

/-- Microscopic origin limit of the symplectic Mittag-Leffler number variance (Proposition 1.4,
`\eqref{VN ML micro}` at $\beta = 4$). -/
theorem tendsto_mittagLeffler_symplecticNumberVariance_micro {b c T : ℝ} (hb : 0 < b)
    (hc : -1 < c) (hT : 0 ≤ T) :
    Tendsto (fun N : ℕ ↦
        symplecticNumberVariance N (mittagLefflerPotential 4 b c N) (T / (N : ℝ) ^ (1 / (2 * b))))
      atTop (𝓝 (∑' k : ℕ,
        TauCeti.regularizedGamma ((4 * ((k + 1 : ℕ) : ℝ) + 2 * c) / (2 * b))
          (4 / (2 * b) * T ^ (2 * b)) *
        Real.regularizedUpperGamma ((4 * ((k + 1 : ℕ) : ℝ) + 2 * c) / (2 * b))
          (4 / (2 * b) * T ^ (2 * b)))) := by
  have hsum := (summable_regularizedGamma_mul_regularizedUpperGamma_add_mul
    (α₀ := (4 + 2 * c) / (2 * b)) (δ := 4 / (2 * b))
    (div_pos (by linarith) (by positivity)) (by positivity) (4 / (2 * b) * T ^ (2 * b))).hasSum
  refine (hsum.tendsto_sum_nat.congr' ?_).trans_eq
    (congrArg 𝓝 (tsum_congr fun k ↦ by push_cast; congr 2 <;> ring))
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [symplecticNumberVariance_mittagLeffler hb hc hN (by positivity), mul_assoc 2 (N : ℝ),
    mul_div_assoc 2 _ b, natCast_mul_scaled_rpow hb hT hN]
  exact Finset.sum_congr rfl fun k _ ↦ by congr 2 <;> ring

private lemma tendsto_scaled_rpow_nhdsGT_zero {δ b : ℝ} (hδ : 0 < δ) (hb : 0 < b) :
    Tendsto (fun T : ℝ ↦ δ * T ^ (2 * b)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hc : Continuous (fun T : ℝ ↦ δ * T ^ (2 * b)) :=
    continuous_const.mul (Real.continuous_rpow_const (by positivity))
  have ht : Tendsto (fun T : ℝ ↦ δ * T ^ (2 * b)) (𝓝[>] 0) (𝓝 0) := by
    have h0 := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
      (hc.continuousAt (x := 0)).tendsto
    rwa [Real.zero_rpow (by positivity), mul_zero] at h0
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
    (eventually_mem_nhdsWithin.mono fun T (hT : 0 < T) ↦ mul_pos hδ (Real.rpow_pos_of_pos hT _))

private lemma scaled_rpow_eq {β b c T : ℝ} (hβ : 0 < β) (hb : 0 < b) (hT : 0 < T) :
    (β / (2 * b) * T ^ (2 * b)) ^ ((β + 2 * c) / (2 * b)) /
        Real.Gamma ((β + 2 * c) / (2 * b) + 1) =
      (β / (2 * b)) ^ ((β + 2 * c) / (2 * b)) /
        Real.Gamma ((β + 2 * c) / (2 * b) + 1) * T ^ (β + 2 * c) := by
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hT.le _), ← Real.rpow_mul hT.le,
    show 2 * b * ((β + 2 * c) / (2 * b)) = β + 2 * c by field_simp [hb.ne']]
  ring

/-- Small-$\mathcal{T}$ asymptotic equivalence (`\eqref{EVMLsmallT}`) for the microscopic
expected disc count $E^{(\beta)}(\mathcal{T})$ ($\beta \in \{2, 4\}$, $b > 0$, $c > -1$). -/
theorem isEquivalent_mittagLeffler_expected_nhdsGT_zero {β b c : ℝ} (hβ : β = 2 ∨ β = 4)
    (hb : 0 < b) (hc : -1 < c) :
    (fun T : ℝ ↦ ∑' k : ℕ,
      TauCeti.regularizedGamma ((β * ((k + 1 : ℕ) : ℝ) + 2 * c) / (2 * b))
        (β / (2 * b) * T ^ (2 * b))) ~[𝓝[>] 0]
      (fun T : ℝ ↦
        (β / (2 * b)) ^ ((β + 2 * c) / (2 * b)) /
          Real.Gamma ((β + 2 * c) / (2 * b) + 1) * T ^ (β + 2 * c)) := by
  have hβ2 : 2 ≤ β := by rcases hβ with rfl | rfl <;> norm_num
  have hα₀ : 0 < (β + 2 * c) / (2 * b) := div_pos (by linarith) (by positivity)
  have hδ : 0 < β / (2 * b) := div_pos (by linarith) (by positivity)
  have hcomp := (isEquivalent_tsum_regularizedGamma_nhdsGT_zero hα₀ hδ).comp_tendsto
    (tendsto_scaled_rpow_nhdsGT_zero hδ hb)
  refine (hcomp.congr_left (Eventually.of_forall fun T ↦ ?_)).congr_right
    (eventually_mem_nhdsWithin.mono fun T (hT : 0 < T) ↦ scaled_rpow_eq (by linarith) hb hT)
  dsimp only [Function.comp_apply]; exact tsum_congr fun k ↦ by congr 1; push_cast; ring

/-- Small-$\mathcal{T}$ asymptotic equivalence (`\eqref{EVMLsmallT}`) for the microscopic
number variance $V^{(\beta)}(\mathcal{T})$ ($\beta \in \{2, 4\}$, $b > 0$, $c > -1$). -/
theorem isEquivalent_mittagLeffler_variance_nhdsGT_zero {β b c : ℝ} (hβ : β = 2 ∨ β = 4)
    (hb : 0 < b) (hc : -1 < c) :
    (fun T : ℝ ↦ ∑' k : ℕ,
      TauCeti.regularizedGamma ((β * ((k + 1 : ℕ) : ℝ) + 2 * c) / (2 * b))
        (β / (2 * b) * T ^ (2 * b)) *
      Real.regularizedUpperGamma ((β * ((k + 1 : ℕ) : ℝ) + 2 * c) / (2 * b))
        (β / (2 * b) * T ^ (2 * b))) ~[𝓝[>] 0]
      (fun T : ℝ ↦
        (β / (2 * b)) ^ ((β + 2 * c) / (2 * b)) /
          Real.Gamma ((β + 2 * c) / (2 * b) + 1) * T ^ (β + 2 * c)) := by
  have hβ2 : 2 ≤ β := by rcases hβ with rfl | rfl <;> norm_num
  have hα₀ : 0 < (β + 2 * c) / (2 * b) := div_pos (by linarith) (by positivity)
  have hδ : 0 < β / (2 * b) := div_pos (by linarith) (by positivity)
  have hcomp :=
    (isEquivalent_tsum_regularizedGamma_mul_regularizedUpperGamma_nhdsGT_zero hα₀ hδ).comp_tendsto
      (tendsto_scaled_rpow_nhdsGT_zero hδ hb)
  refine (hcomp.congr_left (Eventually.of_forall fun T ↦ ?_)).congr_right
    (eventually_mem_nhdsWithin.mono fun T (hT : 0 < T) ↦ scaled_rpow_eq (by linarith) hb hT)
  dsimp only [Function.comp_apply]; exact tsum_congr fun k ↦ by congr 2 <;> (push_cast; ring)

private lemma isEquivalent_squeeze {l : Filter ℝ} {lo mid hi g : ℝ → ℝ}
    (hlo : lo ~[l] g) (hhi : hi ~[l] g) (hg : ∀ᶠ z in l, 0 < g z)
    (hle : ∀ᶠ z in l, lo z ≤ mid z ∧ mid z ≤ hi z) : mid ~[l] g := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h1 := (Asymptotics.isEquivalent_iff_tendsto_one
    (hg.mono fun z hz h0 ↦ absurd h0 hz.ne')).mp hlo
  have h2 := (Asymptotics.isEquivalent_iff_tendsto_one
    (hg.mono fun z hz h0 ↦ absurd h0 hz.ne')).mp hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [hg, hle] with z hz hle_z
    exact div_le_div_of_nonneg_right hle_z.1 hz.le
  · filter_upwards [hg, hle] with z hz hle_z
    exact div_le_div_of_nonneg_right hle_z.2 hz.le

private lemma finite_regularizedGamma_sum_equiv {α₀ δ : ℝ} (hα₀ : 0 < α₀) (hδ : 0 < δ)
    {N : ℕ} (hN : 1 ≤ N) :
    (fun z : ℝ ↦ ∑ j ∈ Finset.range N, TauCeti.regularizedGamma (α₀ + δ * (j : ℝ)) z)
      ~[𝓝[>] 0] fun z : ℝ ↦ z ^ α₀ / Real.Gamma (α₀ + 1) := by
  refine isEquivalent_squeeze (isEquivalent_regularizedGamma_nhdsGT_zero hα₀)
    (isEquivalent_tsum_regularizedGamma_nhdsGT_zero hα₀ hδ)
    (eventually_mem_nhdsWithin.mono fun z (hz : 0 < z) ↦
      div_pos (Real.rpow_pos_of_pos hz α₀) (Real.Gamma_pos_of_pos (by linarith)))
    (Eventually.of_forall fun z ↦ ⟨?_, ?_⟩)
  · simpa using Finset.single_le_sum
      (f := fun j : ℕ ↦ TauCeti.regularizedGamma (α₀ + δ * (j : ℝ)) z)
      (fun _ _ ↦ TauCeti.regularizedGamma_nonneg _ _) (Finset.mem_range.mpr hN)
  · exact (summable_regularizedGamma_add_mul hα₀ hδ z).sum_le_tsum (Finset.range N)
      fun _ _ ↦ TauCeti.regularizedGamma_nonneg _ _

private lemma finite_regularizedGamma_mul_upper_sum_equiv {α₀ δ : ℝ} (hα₀ : 0 < α₀) (hδ : 0 < δ)
    {N : ℕ} (hN : 1 ≤ N) :
    (fun z : ℝ ↦ ∑ j ∈ Finset.range N, TauCeti.regularizedGamma (α₀ + δ * (j : ℝ)) z *
        Real.regularizedUpperGamma (α₀ + δ * (j : ℝ)) z)
      ~[𝓝[>] 0] fun z : ℝ ↦ z ^ α₀ / Real.Gamma (α₀ + 1) := by
  have hQ_one : (fun z : ℝ ↦ Real.regularizedUpperGamma α₀ z) ~[𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have ht := (Real.continuous_regularizedUpperGamma α₀).continuousAt (x := 0) |>.tendsto
      |>.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [Real.regularizedUpperGamma_zero_right hα₀] at ht
    exact ht.congr fun _ ↦ (div_one _).symm
  have h0_eq :
      (fun z : ℝ ↦ TauCeti.regularizedGamma α₀ z * Real.regularizedUpperGamma α₀ z) ~[𝓝[>] 0]
        fun z : ℝ ↦ z ^ α₀ / Real.Gamma (α₀ + 1) :=
    ((isEquivalent_regularizedGamma_nhdsGT_zero hα₀).mul hQ_one).congr_right
      (Eventually.of_forall fun _ ↦ mul_one _)
  refine isEquivalent_squeeze h0_eq
    (isEquivalent_tsum_regularizedGamma_mul_regularizedUpperGamma_nhdsGT_zero hα₀ hδ)
    (eventually_mem_nhdsWithin.mono fun z (hz : 0 < z) ↦
      div_pos (Real.rpow_pos_of_pos hz α₀) (Real.Gamma_pos_of_pos (by linarith)))
    (Eventually.of_forall fun z ↦ ⟨?_, ?_⟩)
  · simpa using Finset.single_le_sum
      (f := fun j : ℕ ↦ TauCeti.regularizedGamma (α₀ + δ * (j : ℝ)) z *
        Real.regularizedUpperGamma (α₀ + δ * (j : ℝ)) z)
      (fun _ _ ↦ mul_nonneg (TauCeti.regularizedGamma_nonneg _ _)
        (Real.regularizedUpperGamma_nonneg _ _))
      (Finset.mem_range.mpr hN)
  · exact (summable_regularizedGamma_mul_regularizedUpperGamma_add_mul hα₀ hδ z).sum_le_tsum
      (Finset.range N) fun _ _ ↦ mul_nonneg (TauCeti.regularizedGamma_nonneg _ _)
        (Real.regularizedUpperGamma_nonneg _ _)

/-- Finite-$N$ small-$\mathcal{T}$ asymptotic equivalence (`ABEv2.tex`, line 519,
`\eqref{EVMLsmallT}`) for the complex ($\beta = 2$) Mittag-Leffler expected disc count at
arbitrary fixed $N \ge 1$. -/
theorem isEquivalent_finite_mittagLeffler_complexExpected_nhdsGT_zero {b c : ℝ} (hb : 0 < b)
    (hc : -1 < c) {N : ℕ} (hN : 1 ≤ N) :
    (fun T : ℝ ↦
        complexExpectedCount N (mittagLefflerPotential 2 b c N) (T / (N : ℝ) ^ (1 / (2 * b))))
      ~[𝓝[>] 0]
      (fun T : ℝ ↦
        (2 / (2 * b)) ^ ((2 + 2 * c) / (2 * b)) /
          Real.Gamma ((2 + 2 * c) / (2 * b) + 1) * T ^ (2 + 2 * c)) := by
  have hα₀ : 0 < (2 + 2 * c) / (2 * b) := div_pos (by linarith) (by positivity)
  have hδ : 0 < 2 / (2 * b) := div_pos two_pos (by positivity)
  have hcomp := (finite_regularizedGamma_sum_equiv hα₀ hδ hN).comp_tendsto
    (tendsto_scaled_rpow_nhdsGT_zero hδ hb)
  refine (hcomp.congr_left ?_).congr_right
    (eventually_mem_nhdsWithin.mono fun T (hT : 0 < T) ↦ scaled_rpow_eq two_pos hb hT)
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  dsimp only [Function.comp_apply]
  rw [complexExpectedCount_mittagLeffler hb hc hN (by positivity),
    natCast_mul_scaled_rpow hb hT.le hN]
  exact Finset.sum_congr rfl fun j _ ↦ by congr 1 <;> ring

/-- Finite-$N$ small-$\mathcal{T}$ asymptotic equivalence (`ABEv2.tex`, line 519,
`\eqref{EVMLsmallT}`) for the complex ($\beta = 2$) Mittag-Leffler number variance at arbitrary
fixed $N \ge 1$. -/
theorem isEquivalent_finite_mittagLeffler_complexVariance_nhdsGT_zero {b c : ℝ} (hb : 0 < b)
    (hc : -1 < c) {N : ℕ} (hN : 1 ≤ N) :
    (fun T : ℝ ↦
        complexNumberVariance N (mittagLefflerPotential 2 b c N) (T / (N : ℝ) ^ (1 / (2 * b))))
      ~[𝓝[>] 0]
      (fun T : ℝ ↦
        (2 / (2 * b)) ^ ((2 + 2 * c) / (2 * b)) /
          Real.Gamma ((2 + 2 * c) / (2 * b) + 1) * T ^ (2 + 2 * c)) := by
  have hα₀ : 0 < (2 + 2 * c) / (2 * b) := div_pos (by linarith) (by positivity)
  have hδ : 0 < 2 / (2 * b) := div_pos two_pos (by positivity)
  have hcomp := (finite_regularizedGamma_mul_upper_sum_equiv hα₀ hδ hN).comp_tendsto
    (tendsto_scaled_rpow_nhdsGT_zero hδ hb)
  refine (hcomp.congr_left ?_).congr_right
    (eventually_mem_nhdsWithin.mono fun T (hT : 0 < T) ↦ scaled_rpow_eq two_pos hb hT)
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  dsimp only [Function.comp_apply]
  rw [complexNumberVariance_mittagLeffler hb hc hN (by positivity),
    natCast_mul_scaled_rpow hb hT.le hN]
  exact Finset.sum_congr rfl fun j _ ↦ by congr 2 <;> ring

/-- Finite-$N$ small-$\mathcal{T}$ asymptotic equivalence (`ABEv2.tex`, line 519,
`\eqref{EVMLsmallT}`) for the symplectic ($\beta = 4$) Mittag-Leffler expected disc count at
arbitrary fixed $N \ge 1$. -/
theorem isEquivalent_finite_mittagLeffler_symplecticExpected_nhdsGT_zero {b c : ℝ} (hb : 0 < b)
    (hc : -1 < c) {N : ℕ} (hN : 1 ≤ N) :
    (fun T : ℝ ↦
        symplecticExpectedCount N (mittagLefflerPotential 4 b c N) (T / (N : ℝ) ^ (1 / (2 * b))))
      ~[𝓝[>] 0]
      (fun T : ℝ ↦
        (4 / (2 * b)) ^ ((4 + 2 * c) / (2 * b)) /
          Real.Gamma ((4 + 2 * c) / (2 * b) + 1) * T ^ (4 + 2 * c)) := by
  have hα₀ : 0 < (4 + 2 * c) / (2 * b) := div_pos (by linarith) (by positivity)
  have hδ : 0 < 4 / (2 * b) := div_pos (by norm_num) (by positivity)
  have hcomp := (finite_regularizedGamma_sum_equiv hα₀ hδ hN).comp_tendsto
    (tendsto_scaled_rpow_nhdsGT_zero hδ hb)
  refine (hcomp.congr_left ?_).congr_right
    (eventually_mem_nhdsWithin.mono fun T (hT : 0 < T) ↦
      scaled_rpow_eq (by norm_num) hb hT)
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  dsimp only [Function.comp_apply]
  rw [symplecticExpectedCount_mittagLeffler hb hc hN (by positivity), mul_assoc 2 (N : ℝ),
    mul_div_assoc 2 _ b, natCast_mul_scaled_rpow hb hT.le hN]
  exact Finset.sum_congr rfl fun j _ ↦ by congr 1 <;> ring

/-- Finite-$N$ small-$\mathcal{T}$ asymptotic equivalence (`ABEv2.tex`, line 519,
`\eqref{EVMLsmallT}`) for the symplectic ($\beta = 4$) Mittag-Leffler number variance at arbitrary
fixed $N \ge 1$. -/
theorem isEquivalent_finite_mittagLeffler_symplecticVariance_nhdsGT_zero {b c : ℝ} (hb : 0 < b)
    (hc : -1 < c) {N : ℕ} (hN : 1 ≤ N) :
    (fun T : ℝ ↦
        symplecticNumberVariance N (mittagLefflerPotential 4 b c N) (T / (N : ℝ) ^ (1 / (2 * b))))
      ~[𝓝[>] 0]
      (fun T : ℝ ↦
        (4 / (2 * b)) ^ ((4 + 2 * c) / (2 * b)) /
          Real.Gamma ((4 + 2 * c) / (2 * b) + 1) * T ^ (4 + 2 * c)) := by
  have hα₀ : 0 < (4 + 2 * c) / (2 * b) := div_pos (by linarith) (by positivity)
  have hδ : 0 < 4 / (2 * b) := div_pos (by norm_num) (by positivity)
  have hcomp := (finite_regularizedGamma_mul_upper_sum_equiv hα₀ hδ hN).comp_tendsto
    (tendsto_scaled_rpow_nhdsGT_zero hδ hb)
  refine (hcomp.congr_left ?_).congr_right
    (eventually_mem_nhdsWithin.mono fun T (hT : 0 < T) ↦
      scaled_rpow_eq (by norm_num) hb hT)
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  dsimp only [Function.comp_apply]
  rw [symplecticNumberVariance_mittagLeffler hb hc hN (by positivity), mul_assoc 2 (N : ℝ),
    mul_div_assoc 2 _ b, natCast_mul_scaled_rpow hb hT.le hN]
  exact Finset.sum_congr rfl fun j _ ↦ by congr 2 <;> ring

end Papers.arxiv_2206_08815
