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
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Truncated Unitary Ensembles at Weak Non-Unitarity: Moments and Bulk Limit

This module formalizes under standard Lean axioms the weak non-unitarity potential
`weakTruncatedPotential`, its finite radial moments in terms of Beta and regularized incomplete
Beta functions, and the bulk summability and $N \to \infty$ expected-count and number-variance
limits of Proposition 1.6(i), together with the shared radial Beta-substitution integral lemmas
used for both weak and strong non-unitarity.

## Main declarations

* `Papers.arxiv_2206_08815.weakTruncatedPotential`,
  `Papers.arxiv_2206_08815.hasFiniteMoments_weakTruncated`,
  `Papers.arxiv_2206_08815.planarMoment_weakTruncated`,
  `Papers.arxiv_2206_08815.lowerTruncMoment_div_planarMoment_weakTruncated`,
  `Papers.arxiv_2206_08815.upperTruncMoment_div_planarMoment_weakTruncated`
* `Papers.arxiv_2206_08815.summable_weakTruncated_expected`,
  `Papers.arxiv_2206_08815.summable_weakTruncated_variance`,
  `Papers.arxiv_2206_08815.tendsto_weakTruncated_complexExpectedCount_bulk`,
  `Papers.arxiv_2206_08815.tendsto_weakTruncated_symplecticExpectedCount_bulk`,
  `Papers.arxiv_2206_08815.tendsto_weakTruncated_complexNumberVariance_bulk`,
  `Papers.arxiv_2206_08815.tendsto_weakTruncated_symplecticNumberVariance_bulk`

## Source correspondence

* `ABEv2.tex`, Section 1.4 (`\eqref{Q truncated unitary}`, line
  667; Proposition 1.6(i), `\eqref{VN truncated weak bulk}`, lines 689–695 and 708) and Section 4.3
  (lines 1720–1738).

## Formalization Notes

None in this module (the small-$a$ erratum at line 712 is formalized in `TruncatedUnitary`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set ProbabilityTheory
open scoped Nat Real Topology

namespace Papers.arxiv_2206_08815

/-! ### Shared radial Beta-substitution integral lemmas -/

/-- Radial integrability of $r^{2j+1} (1 - r^2 / R)^b$ on $(0, \sqrt{R})$ for $R > 0$ and
$b > -1$. -/
theorem integrableOn_pow_mul_one_sub_sq_div_rpow {R b : ℝ} (hR : 0 < R) (hb : -1 < b) (j : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ (2 * j + 1) * (1 - r ^ 2 / R) ^ b)
      (Ioo 0 (Real.sqrt R)) volume := by
  let sR : ℝ := Real.sqrt R
  have hsR : 0 < sR := Real.sqrt_pos.mpr hR
  have hsR_sq : sR ^ 2 = R := Real.sq_sqrt hR.le
  have hbase : IntegrableOn (fun r : ℝ ↦ (sR - r) ^ b) (Ioo 0 sR) volume := by
    have hii := (intervalIntegrable_iff_integrableOn_Ioo_of_le hsR.le).mp
      (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := 0) (q := sR)
        (α := (0 : ℝ)) (β := b) (by norm_num) hb)
    refine hii.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [sub_zero, abs_of_pos hr.1, Real.rpow_zero, one_mul, abs_of_neg (sub_neg.mpr hr.2), neg_sub]
  let C : ℝ := sR ^ (2 * j + 1) * max ((sR / R) ^ b) ((2 * sR / R) ^ b)
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (2 * j + 1) * (1 - r ^ 2 / R) ^ b) (Ioo 0 sR) := by
    refine (Continuous.continuousOn (by fun_prop)).mul ?_
    refine ContinuousOn.rpow_const (Continuous.continuousOn (by fun_prop)) fun r hr ↦ Or.inl ?_
    have hr2 : r ^ 2 < R := by
      have h1 : r ^ 2 < sR ^ 2 := pow_lt_pow_left₀ hr.2 hr.1.le two_ne_zero
      rwa [hsR_sq] at h1
    exact (sub_pos.mpr ((div_lt_one hR).mpr hr2)).ne'
  refine (hbase.const_mul C).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with r hr
  have hr2 : r ^ 2 < R := by
    have h1 : r ^ 2 < sR ^ 2 := pow_lt_pow_left₀ hr.2 hr.1.le two_ne_zero
    rwa [hsR_sq] at h1
  have h1sub : 0 < 1 - r ^ 2 / R := sub_pos.mpr ((div_lt_one hR).mpr hr2)
  have hfac : 1 - r ^ 2 / R = (sR - r) * ((sR + r) / R) := by
    rw [← hsR_sq]; field_simp [hR.ne']; ring
  have hsr_pos : 0 < sR - r := sub_pos.mpr hr.2
  have hquot_pos : 0 < (sR + r) / R := div_pos (by linarith [hr.1]) hR
  have hquot_le : ((sR + r) / R) ^ b ≤ max ((sR / R) ^ b) ((2 * sR / R) ^ b) := by
    rcases le_total 0 b with hb0 | hb0
    · exact (Real.rpow_le_rpow hquot_pos.le
        (div_le_div_of_nonneg_right (by linarith [hr.2]) hR.le) hb0).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (div_pos hsR hR)
        (div_le_div_of_nonneg_right (by linarith [hr.1]) hR.le) hb0).trans (le_max_left _ _)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.1.le _) (Real.rpow_nonneg h1sub.le _)), hfac,
    Real.mul_rpow hsr_pos.le hquot_pos.le]
  calc
    r ^ (2 * j + 1) * ((sR - r) ^ b * ((sR + r) / R) ^ b)
      ≤ sR ^ (2 * j + 1) * ((sR - r) ^ b * max ((sR / R) ^ b) ((2 * sR / R) ^ b)) :=
        mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2.le _)
          (mul_le_mul_of_nonneg_left hquot_le (Real.rpow_nonneg hsr_pos.le _))
          (by positivity) (by positivity)
    _ = C * (sR - r) ^ b := by dsimp [C]; ring

/-- Beta change-of-variables formula
$2 \int_0^a r^{2j+1} (1 - r^2 / R)^b \, dr = R^{j+1} B(j+1, b+1) I_{a^2/R}(j+1, b+1)$
for $R > 0$, $b > -1$, and $a \in [0, \sqrt{R}]$. -/
theorem two_mul_integral_Ioo_pow_mul_one_sub_sq_div {R b : ℝ} (hR : 0 < R) (hb : -1 < b) (j : ℕ)
    {a : ℝ} (ha0 : 0 ≤ a) (haR : a ≤ Real.sqrt R) :
    2 * ∫ r in Ioo 0 a, r ^ (2 * j + 1) * (1 - r ^ 2 / R) ^ b =
      R ^ (j + 1) * ProbabilityTheory.beta (j + 1) (b + 1) *
        TauCeti.regularizedIncompleteBeta (j + 1) (b + 1) (a ^ 2 / R) := by
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · simp only [Ioo_self, setIntegral_empty, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div]
    rw [TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos (by positivity) _ le_rfl, mul_zero]
  · let x : ℝ := a ^ 2 / R
    have hx_pos : 0 < x := div_pos (sq_pos_of_pos ha_pos) hR
    have hx_le1 : x ≤ 1 := (div_le_one hR).mpr <| by
      have hsq := pow_le_pow_left₀ ha0 haR 2
      rwa [Real.sq_sqrt hR.le] at hsq
    let ψ : ℝ → ℝ := fun t ↦ Real.sqrt (R * t)
    have himg : ψ '' Ioo 0 x = Ioo 0 a := by
      ext r; simp only [mem_image, mem_Ioo, ψ]
      constructor
      · rintro ⟨t, ⟨ht0, htx⟩, rfl⟩
        have hRt : R * t < a ^ 2 := by
          have := mul_lt_mul_of_pos_left htx hR
          rwa [mul_div_cancel₀ _ hR.ne'] at this
        exact ⟨Real.sqrt_pos.mpr (mul_pos hR ht0),
          (Real.sqrt_lt_sqrt (mul_pos hR ht0).le hRt).trans_eq (Real.sqrt_sq ha0)⟩
      · intro hr
        refine ⟨r ^ 2 / R, ⟨div_pos (sq_pos_of_pos hr.1) hR, ?_⟩, ?_⟩
        · exact div_lt_div_of_pos_right (pow_lt_pow_left₀ hr.2 hr.1.le two_ne_zero) hR
        · rw [mul_div_cancel₀ _ hR.ne', Real.sqrt_sq hr.1.le]
    have hderiv : ∀ t ∈ Ioo 0 x, HasDerivWithinAt ψ (R / (2 * Real.sqrt (R * t))) (Ioo 0 x) t :=
      fun t ht ↦ by
        have h1 := (Real.hasDerivAt_sqrt (mul_pos hR ht.1).ne').comp t
          ((hasDerivAt_id t).const_mul R)
        exact (h1.congr_deriv (by simp; ring)).hasDerivWithinAt
    have hinj : InjOn ψ (Ioo 0 x) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
      have hsq : ψ t₁ ^ 2 = ψ t₂ ^ 2 := by rw [heq]
      dsimp [ψ] at hsq
      rw [Real.sq_sqrt (mul_pos hR ht₁.1).le, Real.sq_sqrt (mul_pos hR ht₂.1).le] at hsq
      exact mul_left_cancel₀ hR.ne' hsq
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
      ← integral_const_mul]
    have hcongr : EqOn
        (fun t : ℝ ↦ 2 * (|R / (2 * Real.sqrt (R * t))| •
          (ψ t ^ (2 * j + 1) * (1 - ψ t ^ 2 / R) ^ b)))
        (fun t : ℝ ↦ R ^ (j + 1) * (t ^ ((j : ℝ) + 1 - 1) * (1 - t) ^ ((b + 1) - 1)))
        (Ioo 0 x) := fun t ht ↦ by
      have hRt_pos : 0 < R * t := mul_pos hR ht.1
      have hrt_pos : 0 < Real.sqrt (R * t) := Real.sqrt_pos.mpr hRt_pos
      dsimp only [ψ]
      rw [smul_eq_mul, abs_of_pos (by positivity), pow_add, pow_one, pow_mul,
        Real.sq_sqrt hRt_pos.le, mul_div_cancel_left₀ _ hR.ne', add_sub_cancel_right,
        add_sub_cancel_right, Real.rpow_natCast, mul_pow, pow_succ R j]
      field_simp [hrt_pos.ne']
    have hβ_ne : ProbabilityTheory.beta ((j : ℝ) + 1) (b + 1) ≠ 0 :=
      (ProbabilityTheory.beta_pos (by positivity) (by linarith)).ne'
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx_pos.le,
      TauCeti.regularizedIncompleteBeta_def_of_mem_Icc (by positivity) (by linarith)
        ⟨hx_pos.le, hx_le1⟩,
      mul_assoc, mul_div_cancel₀ _ hβ_ne]

/-! ### 1. Weak non-unitarity potential and exact moments (`\eqref{Q truncated unitary}`) -/

/-- Weak non-unitarity truncated unitary potential (`\eqref{Q truncated unitary}`):
$Q_N^{\mathrm{trunc,w}}(r) = -\frac{c}{N} \log(1 - r^2)$ for $r < 1$ and $\infty$ otherwise. -/
def weakTruncatedPotential (c : ℝ) (N : ℕ) (r : ℝ) : EReal :=
  if r < 1 then (-(c / (N : ℝ) * Real.log (1 - r ^ 2)) : EReal) else ⊤

/-- Unfolding lemma for `weakTruncatedPotential`. -/
theorem weakTruncatedPotential_def (c : ℝ) (N : ℕ) (r : ℝ) :
    weakTruncatedPotential c N r =
      if r < 1 then (-(c / (N : ℝ) * Real.log (1 - r ^ 2)) : EReal) else ⊤ := by rfl

private lemma measurable_weakTruncatedPotential (c : ℝ) (N : ℕ) :
    Measurable (weakTruncatedPotential c N) := by
  rw [funext (weakTruncatedPotential_def c N)]
  refine Measurable.ite measurableSet_Iio ?_ measurable_const
  exact measurable_coe_real_ereal.comp
    (measurable_const.mul (Real.measurable_log.comp (by fun_prop))).neg

private lemma radialWeight_weakTruncated_lt_one (c : ℝ) {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    radialWeight N (weakTruncatedPotential c N) r = (1 - r ^ 2) ^ c := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1r : 0 < 1 - r ^ 2 := sub_pos.mpr (by nlinarith)
  have hg : weakTruncatedPotential c N r = (-(c / (N : ℝ) * Real.log (1 - r ^ 2)) : EReal) := by
    rw [weakTruncatedPotential_def, ite_eq_left_iff]; exact fun h ↦ absurd hr1 h
  rw [radialWeight_coe hg, Real.rpow_def_of_pos h1r]
  congr 1
  field_simp [hN_ne]

private lemma radialWeight_weakTruncated_ge_one (c : ℝ) {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr : 1 ≤ r) : radialWeight N (weakTruncatedPotential c N) r = 0 :=
  radialWeight_eq_zero_of_eq_top (by omega)
    (by rw [weakTruncatedPotential_def, ite_eq_right_iff]; exact fun h ↦ absurd hr (not_le.mpr h))

/-- The weak truncated unitary potential `weakTruncatedPotential c N` has finite, strictly positive
radial moments of all orders for every $c > -1$ and $N \ge 1$. -/
theorem hasFiniteMoments_weakTruncated {c : ℝ} (hc : -1 < c) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) :
    HasFiniteMoments N M (weakTruncatedPotential c N) := by
  rw [hasFiniteMoments_iff]
  refine ⟨measurable_weakTruncatedPotential c N, fun j _ ↦ ?_⟩
  have hint_low : IntegrableOn
      (fun r : ℝ ↦ r ^ (2 * j + 1) * radialWeight N (weakTruncatedPotential c N) r)
      (Ioo 0 1) volume := by
    have hii := integrableOn_pow_mul_one_sub_sq_div_rpow one_pos hc j
    simp only [div_one, Real.sqrt_one] at hii
    exact hii.congr_fun (fun r hr ↦ by rw [radialWeight_weakTruncated_lt_one c hN hr.1.le hr.2])
      measurableSet_Ioo
  have hint_high : IntegrableOn
      (fun r : ℝ ↦ r ^ (2 * j + 1) * radialWeight N (weakTruncatedPotential c N) r)
      (Ici 1) volume :=
    (integrableOn_zero (s := Ici (1 : ℝ)) (μ := volume)).congr_fun
      (fun r hr ↦ by dsimp only; rw [radialWeight_weakTruncated_ge_one c hN hr, mul_zero])
      measurableSet_Ici
  have hint_all : IntegrableOn
      (fun r : ℝ ↦ r ^ (2 * j + 1) * radialWeight N (weakTruncatedPotential c N) r)
      (Ioi 0) volume := by
    rw [← Ioo_union_Ici_eq_Ioi zero_lt_one]
    exact hint_low.union hint_high
  refine ⟨hint_all, ?_⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
  have hunion :
      (∫ r in Ioi (0 : ℝ), r ^ (2 * j + 1) * radialWeight N (weakTruncatedPotential c N) r) =
      ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * j + 1) * (1 - r ^ 2) ^ c := by
    rw [← Ioo_union_Ici_eq_Ioi zero_lt_one,
      setIntegral_union hdisj measurableSet_Ici hint_low hint_high,
      setIntegral_congr_fun measurableSet_Ici
        (fun r hr ↦ by rw [radialWeight_weakTruncated_ge_one c hN hr, mul_zero]),
      integral_zero, add_zero]
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      rw [radialWeight_weakTruncated_lt_one c hN hr.1.le hr.2]
  have hval := two_mul_integral_Ioo_pow_mul_one_sub_sq_div one_pos hc j zero_le_one
    (by simp : (1 : ℝ) ≤ Real.sqrt 1)
  simp only [div_one, one_pow, one_mul] at hval
  rw [TauCeti.regularizedIncompleteBeta_eq_one_of_one_le (by positivity) (by linarith) le_rfl,
    mul_one] at hval
  rw [hunion]
  have hbeta_pos : 0 < ProbabilityTheory.beta (j + 1) (c + 1) :=
    ProbabilityTheory.beta_pos (by positivity) (by linarith)
  linarith

/-- Exact full planar moment of `weakTruncatedPotential c N` ($c > -1$, $N \ge 1$):
$h_j = B(j + 1, c + 1)$. -/
theorem planarMoment_weakTruncated {c : ℝ} (hc : -1 < c) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    planarMoment N (weakTruncatedPotential c N) j = ProbabilityTheory.beta (j + 1) (c + 1) := by
  rw [planarMoment_eq_radial]
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
  have hmom := (hasFiniteMoments_iff _ _ _).mp (hasFiniteMoments_weakTruncated hc hN (j + 1))
  have hint_low : IntegrableOn
      (fun r : ℝ ↦ r ^ (2 * j + 1) * radialWeight N (weakTruncatedPotential c N) r)
      (Ioo 0 1) volume :=
    (hmom.2 j (Nat.lt_succ_self j)).1.mono_set Ioo_subset_Ioi_self
  have hint_high : IntegrableOn
      (fun r : ℝ ↦ r ^ (2 * j + 1) * radialWeight N (weakTruncatedPotential c N) r)
      (Ici 1) volume :=
    (hmom.2 j (Nat.lt_succ_self j)).1.mono_set (Ici_subset_Ioi.mpr zero_lt_one)
  rw [← Ioo_union_Ici_eq_Ioi zero_lt_one,
    setIntegral_union hdisj measurableSet_Ici hint_low hint_high,
    setIntegral_congr_fun measurableSet_Ici
      (fun r hr ↦ by rw [radialWeight_weakTruncated_ge_one c hN hr, mul_zero]),
    integral_zero, add_zero,
    setIntegral_congr_fun measurableSet_Ioo
      (fun r hr ↦ by rw [radialWeight_weakTruncated_lt_one c hN hr.1.le hr.2])]
  have hval := two_mul_integral_Ioo_pow_mul_one_sub_sq_div one_pos hc j zero_le_one
    (by simp : (1 : ℝ) ≤ Real.sqrt 1)
  simp only [div_one, one_pow, one_mul] at hval
  rwa [TauCeti.regularizedIncompleteBeta_eq_one_of_one_le (by positivity) (by linarith) le_rfl,
    mul_one] at hval

/-- Exact lower truncated moment ratio for `weakTruncatedPotential c N` ($a \in [0, 1]$):
$h_{j,1}(a) / h_j = I_{a^2}(j + 1, c + 1)$. -/
theorem lowerTruncMoment_div_planarMoment_weakTruncated {c : ℝ} (hc : -1 < c) {N : ℕ}
    (hN : 1 ≤ N) (j : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    lowerTruncMoment N (weakTruncatedPotential c N) j a /
        planarMoment N (weakTruncatedPotential c N) j =
      TauCeti.regularizedIncompleteBeta (j + 1) (c + 1) (a ^ 2) := by
  rw [lowerTruncMoment_eq_radial N _ j a,
    setIntegral_congr_fun measurableSet_Ioo
      (fun r hr ↦ by
        rw [radialWeight_weakTruncated_lt_one c hN hr.1.le (hr.2.trans_le ha.2)]),
    planarMoment_weakTruncated hc hN j]
  have hval := two_mul_integral_Ioo_pow_mul_one_sub_sq_div one_pos hc j ha.1
    (by simpa using ha.2)
  simp only [div_one, one_pow, one_mul] at hval
  rw [hval, mul_div_cancel_left₀ _ (ProbabilityTheory.beta_pos (by positivity) (by linarith)).ne']

/-- Exact upper truncated moment ratio for `weakTruncatedPotential c N` ($a \in [0, 1]$):
$h_{j,2}(a) / h_j = I_{1 - a^2}(c + 1, j + 1)$. -/
theorem upperTruncMoment_div_planarMoment_weakTruncated {c : ℝ} (hc : -1 < c) {N : ℕ}
    (hN : 1 ≤ N) (j : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    upperTruncMoment N (weakTruncatedPotential c N) j a /
        planarMoment N (weakTruncatedPotential c N) j =
      TauCeti.regularizedIncompleteBeta (c + 1) (j + 1) (1 - a ^ 2) := by
  have hmom := hasFiniteMoments_weakTruncated hc hN (j + 1)
  have hint := (((hasFiniteMoments_iff _ _ _).mp hmom).2 j (Nat.lt_succ_self j)).1
  have hpos := hmom.planarMoment_pos (Nat.lt_succ_self j)
  have hsum := planarMoment_eq_lowerTruncMoment_add_upperTruncMoment ha.1 hint
  have hlow := lowerTruncMoment_div_planarMoment_weakTruncated hc hN j ha
  have hup : upperTruncMoment N (weakTruncatedPotential c N) j a /
      planarMoment N (weakTruncatedPotential c N) j =
      1 - TauCeti.regularizedIncompleteBeta (j + 1) (c + 1) (a ^ 2) := by
    rw [← hlow, eq_sub_iff_add_eq, ← add_div, add_comm, ← hsum, div_self hpos.ne']
  rw [hup, TauCeti.regularizedIncompleteBeta_symm (by positivity) (by linarith) (a ^ 2)]; ring_nf

/-! ### 2. Weak bulk summability and bulk limits (Proposition 1.6(i)) -/

/-- Summability of the Beta-ratio dominating sequence $x^{k+1} / ((k + 1) B(k + 1, c + 1))$
for $c > -1$ and $x \in (0, 1)$. -/
theorem summable_pow_div_mul_beta {c x : ℝ} (hc : -1 < c) (hx0 : 0 < x) (hx1 : x < 1) :
    Summable fun k : ℕ ↦
      x ^ (k + 1) / (((k : ℝ) + 1) * ProbabilityTheory.beta (k + 1) (c + 1)) := by
  let u : ℕ → ℝ := fun k ↦
    x ^ (k + 1) / (((k : ℝ) + 1) * ProbabilityTheory.beta (k + 1) (c + 1))
  have hu_pos : ∀ k : ℕ, 0 < u k := fun k ↦
    div_pos (pow_pos hx0 _)
      (mul_pos (by positivity) (ProbabilityTheory.beta_pos (by positivity) (by linarith)))
  have hrat : Tendsto (fun k : ℕ ↦ u (k + 1) / u k) atTop (𝓝 x) := by
    have hfrac : Tendsto (fun k : ℕ ↦ ((k : ℝ) + c + 2) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun k : ℕ ↦ 1 + c / ((k : ℝ) + 2)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at hsub
      refine hsub.congr fun k ↦ ?_
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hk2]; ring
    have hlim := hfrac.const_mul x; rw [mul_one] at hlim
    refine hlim.congr fun k ↦ ?_
    dsimp [u]
    have hbeta := ProbabilityTheory.beta_add_one_left (a := (k : ℝ) + 1) (b := c + 1)
      (by positivity) (by linarith)
    have hbk : ProbabilityTheory.beta ((k : ℝ) + 1) (c + 1) ≠ 0 :=
      (ProbabilityTheory.beta_pos (by positivity) (by linarith)).ne'
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 1 + 1 := by push_cast; ring
    rw [hcast, hbeta, pow_succ x (k + 1)]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hkc : (k : ℝ) + 1 + (c + 1) ≠ 0 := by linarith
    field_simp [hx0.ne', hbk, hk1, hk2, hkc]; ring
  refine summable_of_ratio_norm_eventually_le (r := (1 + x) / 2) (by linarith) ?_
  filter_upwards [hrat.eventually (gt_mem_nhds (by linarith : x < (1 + x) / 2))] with k hk
  rw [Real.norm_of_nonneg (hu_pos (k + 1)).le, Real.norm_of_nonneg (hu_pos k).le]
  exact ((div_lt_iff₀ (hu_pos k)).mp hk).le

/-- Upper bound $I_x(k, c + 1) \le \max(1, (1 - x)^c) \frac{x^k}{k B(k, c + 1)}$ for $c > -1$,
$x \in (0, 1)$, and $k \ge 1$. -/
theorem regularizedIncompleteBeta_le_const_mul {c x : ℝ} (hc : -1 < c) (hx0 : 0 < x)
    (hx1 : x < 1) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.regularizedIncompleteBeta (k : ℝ) (c + 1) x ≤
      max 1 ((1 - x) ^ c) * (x ^ k / ((k : ℝ) * ProbabilityTheory.beta (k : ℝ) (c + 1))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hc1_pos : 0 < c + 1 := by linarith
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hk_pos hc1_pos ⟨hx0.le, hx1.le⟩]
  have hii1 := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hk_pos hc1_pos
    (u := 0) (v := x) ⟨le_rfl, zero_le_one⟩ ⟨hx0.le, hx1.le⟩
  have hii2 := (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < (k : ℝ) - 1)
    (a := 0) (b := x)).const_mul (max 1 ((1 - x) ^ c))
  have hint : (∫ t in (0 : ℝ)..x, t ^ ((k : ℝ) - 1) * (1 - t) ^ (c + 1 - 1)) ≤
      max 1 ((1 - x) ^ c) * (x ^ k / (k : ℝ)) := by
    have hle := intervalIntegral.integral_mono_on hx0.le hii1 hii2 fun t ht ↦ by
      have h1t_le : (1 - t) ^ c ≤ max 1 ((1 - x) ^ c) := by
        rcases le_total 0 c with hc0 | hc0
        · exact (Real.rpow_le_one (by linarith [ht.2]) (by linarith [ht.1]) hc0).trans
            (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_nonpos h1x_pos (by linarith [ht.2]) hc0).trans
            (le_max_right _ _)
      rw [add_sub_cancel_right, mul_comm (max 1 ((1 - x) ^ c))]
      exact mul_le_mul_of_nonneg_left h1t_le (Real.rpow_nonneg ht.1 _)
    rwa [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < (k : ℝ) - 1)), sub_add_cancel,
      Real.zero_rpow hk_pos.ne', sub_zero, Real.rpow_natCast] at hle
  have hβ_pos := ProbabilityTheory.beta_pos hk_pos hc1_pos
  refine (div_le_div_of_nonneg_right hint hβ_pos.le).trans_eq ?_
  ring

/-- Summability of `j ↦ I_{a^2}(d * (j + 1), c + 1)` for `c > -1`, `a ∈ (0, 1)`, and `d ≥ 1`. -/
theorem summable_weakTruncated_expected {c a : ℝ} (hc : -1 < c) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {d : ℕ} (hd : 1 ≤ d) :
    Summable fun j : ℕ ↦
      TauCeti.regularizedIncompleteBeta ((d : ℝ) * ((j : ℝ) + 1)) (c + 1) (a ^ 2) := by
  have hx0 : 0 < a ^ 2 := sq_pos_of_pos ha.1
  have hx1 : a ^ 2 < 1 := by nlinarith [ha.1, ha.2]
  have hsum_all : Summable fun k : ℕ ↦
      TauCeti.regularizedIncompleteBeta (k + 1) (c + 1) (a ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ TauCeti.regularizedIncompleteBeta_nonneg _ _ _)
      (fun k ↦ by
        have h := regularizedIncompleteBeta_le_const_mul hc hx0 hx1 (Nat.succ_pos k)
        simpa [Nat.cast_add, Nat.cast_one] using h)
      ((summable_pow_div_mul_beta hc hx0 hx1).mul_left (max 1 ((1 - a ^ 2) ^ c)))
  let idx : ℕ → ℕ := fun j ↦ d * (j + 1) - 1
  have hidx : Function.Injective idx := fun j₁ j₂ h ↦ by
    dsimp [idx] at h
    have h1 : 1 ≤ d * (j₁ + 1) := Nat.mul_pos hd (Nat.succ_pos j₁)
    have h2 : 1 ≤ d * (j₂ + 1) := Nat.mul_pos hd (Nat.succ_pos j₂)
    have hmul : d * (j₁ + 1) = d * (j₂ + 1) := by omega
    exact Nat.succ_injective (mul_left_cancel₀ (by omega : d ≠ 0) hmul)
  refine (hsum_all.comp_injective hidx).congr fun j ↦ ?_
  dsimp [idx]
  have h1 : 1 ≤ d * (j + 1) := Nat.mul_pos hd (Nat.succ_pos j)
  have hcast : ((d * (j + 1) - 1 : ℕ) : ℝ) + 1 = (d : ℝ) * ((j : ℝ) + 1) := by
    have hnat : d * (j + 1) - 1 + 1 = d * (j + 1) := Nat.sub_add_cancel h1
    rw [← Nat.cast_add_one, hnat]; push_cast; ring
  rw [hcast]

/-- Summability of `j ↦ I_{a^2}(d * (j + 1), c + 1) * I_{1 - a^2}(c + 1, d * (j + 1))`
for `c > -1`, `a ∈ (0, 1)`, and `d ≥ 1`. -/
theorem summable_weakTruncated_variance {c a : ℝ} (hc : -1 < c) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {d : ℕ} (hd : 1 ≤ d) :
    Summable fun j : ℕ ↦
      TauCeti.regularizedIncompleteBeta ((d : ℝ) * ((j : ℝ) + 1)) (c + 1) (a ^ 2) *
        TauCeti.regularizedIncompleteBeta (c + 1) ((d : ℝ) * ((j : ℝ) + 1)) (1 - a ^ 2) :=
  Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (TauCeti.regularizedIncompleteBeta_nonneg _ _ _)
      (TauCeti.regularizedIncompleteBeta_nonneg _ _ _))
    (fun _ ↦ mul_le_of_le_one_right (TauCeti.regularizedIncompleteBeta_nonneg _ _ _)
      (TauCeti.regularizedIncompleteBeta_le_one _ _ _))
    (summable_weakTruncated_expected hc ha hd)

/-- Bulk limit of the complex ($\beta = 2$) weak truncated unitary expected disc count
(Proposition 1.6): $\lim_{N \to \infty} E_N^{(2)}(a) = \sum_{j=0}^\infty I_{a^2}(j + 1, c + 1)$. -/
theorem tendsto_weakTruncated_complexExpectedCount_bulk {c a : ℝ} (hc : -1 < c)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ complexExpectedCount N (weakTruncatedPotential c N) a) atTop
      (𝓝 (∑' j : ℕ, TauCeti.regularizedIncompleteBeta (j + 1) (c + 1) (a ^ 2))) := by
  have hsum : Summable fun j : ℕ ↦ TauCeti.regularizedIncompleteBeta (j + 1) (c + 1) (a ^ 2) :=
    (summable_weakTruncated_expected hc ha le_rfl).congr fun j ↦ by simp
  refine hsum.hasSum.tendsto_sum_nat.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [complexExpectedCount_eq_sum (hasFiniteMoments_weakTruncated hc hN N) a]
  exact Finset.sum_congr rfl fun j _ ↦
    (lowerTruncMoment_div_planarMoment_weakTruncated hc hN j ⟨ha.1.le, ha.2.le⟩).symm

/-- Bulk limit of the symplectic ($\beta = 4$) weak truncated unitary expected disc count
(Proposition 1.6): $\lim_{N \to \infty} E_N^{(4)}(a) = \sum_{j=0}^\infty I_{a^2}(2j + 2, c + 1)$. -/
theorem tendsto_weakTruncated_symplecticExpectedCount_bulk {c a : ℝ} (hc : -1 < c)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ symplecticExpectedCount N (weakTruncatedPotential c N) a) atTop
      (𝓝 (∑' j : ℕ, TauCeti.regularizedIncompleteBeta (2 * j + 2) (c + 1) (a ^ 2))) := by
  have hsum : Summable fun j : ℕ ↦
      TauCeti.regularizedIncompleteBeta (2 * j + 2) (c + 1) (a ^ 2) :=
    (summable_weakTruncated_expected hc ha (by omega : 1 ≤ 2)).congr fun j ↦ by
      congr 1; push_cast; ring
  refine hsum.hasSum.tendsto_sum_nat.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [symplecticExpectedCount_eq_sum (hasFiniteMoments_weakTruncated hc hN (2 * N)) a]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lowerTruncMoment_div_planarMoment_weakTruncated hc hN (2 * j + 1) ⟨ha.1.le, ha.2.le⟩]
  congr 1; push_cast; ring

/-- Bulk limit of the complex ($\beta = 2$) weak truncated unitary number variance
(`\eqref{VN truncated weak bulk}`):
$\lim_{N \to \infty} V_N^{(2)}(a) = \sum_{j=0}^\infty I_{a^2}(j+1, c+1) I_{1-a^2}(c+1, j+1)$. -/
theorem tendsto_weakTruncated_complexNumberVariance_bulk {c a : ℝ} (hc : -1 < c)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ complexNumberVariance N (weakTruncatedPotential c N) a) atTop
      (𝓝 (∑' j : ℕ, TauCeti.regularizedIncompleteBeta (j + 1) (c + 1) (a ^ 2) *
        TauCeti.regularizedIncompleteBeta (c + 1) (j + 1) (1 - a ^ 2))) := by
  have hsum : Summable fun j : ℕ ↦ TauCeti.regularizedIncompleteBeta (j + 1) (c + 1) (a ^ 2) *
      TauCeti.regularizedIncompleteBeta (c + 1) (j + 1) (1 - a ^ 2) :=
    (summable_weakTruncated_variance hc ha le_rfl).congr fun j ↦ by simp
  refine hsum.hasSum.tendsto_sum_nat.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [complexNumberVariance_eq_sum (hasFiniteMoments_weakTruncated hc hN N) a]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq := sq (planarMoment N (weakTruncatedPotential c N) j)
  rw [hsq, ← div_mul_div_comm,
    lowerTruncMoment_div_planarMoment_weakTruncated hc hN j ⟨ha.1.le, ha.2.le⟩,
    upperTruncMoment_div_planarMoment_weakTruncated hc hN j ⟨ha.1.le, ha.2.le⟩]

/-- Bulk limit of the symplectic ($\beta = 4$) weak truncated unitary number variance
(`\eqref{VN truncated weak bulk}`):
$\lim_{N \to \infty} V_N^{(4)}(a) = \sum_{j=0}^\infty I_{a^2}(2j+2, c+1) I_{1-a^2}(c+1, 2j+2)$. -/
theorem tendsto_weakTruncated_symplecticNumberVariance_bulk {c a : ℝ} (hc : -1 < c)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ symplecticNumberVariance N (weakTruncatedPotential c N) a) atTop
      (𝓝 (∑' j : ℕ, TauCeti.regularizedIncompleteBeta (2 * j + 2) (c + 1) (a ^ 2) *
        TauCeti.regularizedIncompleteBeta (c + 1) (2 * j + 2) (1 - a ^ 2))) := by
  have hsum : Summable fun j : ℕ ↦
      TauCeti.regularizedIncompleteBeta (2 * j + 2) (c + 1) (a ^ 2) *
        TauCeti.regularizedIncompleteBeta (c + 1) (2 * j + 2) (1 - a ^ 2) :=
    (summable_weakTruncated_variance hc ha (by omega : 1 ≤ 2)).congr fun j ↦ by
      rw [show ((2 : ℕ) : ℝ) * ((j : ℝ) + 1) = 2 * (j : ℝ) + 2 by push_cast; ring]
  refine hsum.hasSum.tendsto_sum_nat.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [symplecticNumberVariance_eq_sum (hasFiniteMoments_weakTruncated hc hN (2 * N)) a]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq := sq (planarMoment N (weakTruncatedPotential c N) (2 * j + 1))
  rw [hsq, ← div_mul_div_comm,
    lowerTruncMoment_div_planarMoment_weakTruncated hc hN (2 * j + 1) ⟨ha.1.le, ha.2.le⟩,
    upperTruncMoment_div_planarMoment_weakTruncated hc hN (2 * j + 1) ⟨ha.1.le, ha.2.le⟩,
    show ((2 * j + 1 : ℕ) : ℝ) + 1 = 2 * (j : ℝ) + 2 by push_cast; ring]

end Papers.arxiv_2206_08815
