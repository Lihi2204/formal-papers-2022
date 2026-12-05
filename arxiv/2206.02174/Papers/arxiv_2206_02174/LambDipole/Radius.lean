module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v1),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.BesselZero
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Turan
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Matching Equation and Radius of the QGSW Lamb Dipole

Transcendental matching equation `(1.8)` / `(4.10)` (`\label{1.99}`, `\label{eq:3.12}`) and Section
4 Remark `4.5` (`\label{remark:3.5}`) for the quasi-geostrophic shallow-water Lamb dipole (`1 < λ`)
from Shanfa Lai, Guolin Qin, and Weicheng Zhan (`main.tex`,
`arXiv:2206.02174v1`): logarithmic barrier `lambW`, asymptotic divergence at `0⁺`, strict
monotonicity of the matching gap on `(j_{1,1}/k, j_{2,1}/k]` (`k = √(λ - 1)`), existence and
uniqueness of the dipole radius `lambRadius lam ∈ (j_{1,1}/k, j_{2,1}/k)`, proof that
`lambRadius lam` is the least positive root, Bessel `J₁(u) / u` Lyapunov estimates, and
1D piecewise-`C²` / Bessel ODE uniqueness lemmas for the dipole profile.

## Main declarations

* `Papers.«arxiv-2206.02174».besselJOneDiv`, `Papers.«arxiv-2206.02174».abs_besselJOneDiv_lt_half`,
  `Papers.«arxiv-2206.02174».besselJOneDiv_lt_of_gt_zero_two_one`: smooth extension of `J₁(u) / u`
  and its Lyapunov estimate `((J₁(u)/u)² + ((J₁(u)/u)')²)' = -(6/u) ((J₁(u)/u)')² ≤ 0`.
* `Papers.«arxiv-2206.02174».lambMatchingLHS`, `Papers.«arxiv-2206.02174».lambMatchingGap`,
  `Papers.«arxiv-2206.02174».lambMatchingLHS_sub_eq`: transcendental matching equation `(1.8)` /
  `(4.10)` (`\label{1.99}`, `\label{eq:3.12}`).
* `Papers.«arxiv-2206.02174».lambW`, `Papers.«arxiv-2206.02174».hasDerivAt_lambW`,
  `Papers.«arxiv-2206.02174».tendsto_deriv_lambW_nhdsGT_zero`: Remark `4.5` (`\label{remark:3.5}`)
  logarithmic functional and its divergence to `-∞` at `0⁺`.
* `Papers.«arxiv-2206.02174».lambRadius`, `Papers.«arxiv-2206.02174».lambRadius_mem_Ioo`,
  `Papers.«arxiv-2206.02174».lambMatchingLHS_lambRadius`,
  `Papers.«arxiv-2206.02174».lambRadius_isLeast_pos_root`:
  unique root in `(j_{1,1}/√(λ - 1), j_{2,1}/√(λ - 1))` and least-positive-root property.
* `Papers.«arxiv-2206.02174».tendsto_besselK_one_atTop`,
  `Papers.«arxiv-2206.02174».contDiffOn_piecewise_two`,
  `Papers.«arxiv-2206.02174».ode_zero_of_init_zero_Ico`,
  `Papers.«arxiv-2206.02174».exterior_besselK_uniqueness`:
  1D `K₁` decay, piecewise-`C²` gluing, interior energy uniqueness, and exterior maximum-principle
  uniqueness.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v1`):
  - Section 1.2, equation `(1.8)` (`\label{1.99}`): `Papers.«arxiv-2206.02174».lambMatchingLHS`.
  - Section 4 (`\label{sect3}`), equation `(4.10)` (`\label{eq:3.12}`) and Remark `4.5`
    (`\label{remark:3.5}`):
    `Papers.«arxiv-2206.02174».lambW`, `Papers.«arxiv-2206.02174».hasDerivAt_lambW`,
    `Papers.«arxiv-2206.02174».tendsto_deriv_lambW_nhdsGT_zero`,
    `Papers.«arxiv-2206.02174».lambRadius`,
    `Papers.«arxiv-2206.02174».lambRadius_isLeast_pos_root`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2206_02174

/-! ### Bessel sign intervals, ratio monotonicity, and the `J₁(u) / u` Lyapunov function -/

/-- For every `n : ℕ`, `Real.besselJ (n : ℝ) r > 0` on `(0, Real.besselJNatZero n 1)`. -/
theorem besselJ_natCast_pos_of_lt_firstZero {n : ℕ} {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < Real.besselJNatZero n 1) : 0 < Real.besselJ (n : ℝ) r := by
  rw [Real.besselJ_natCast_eq_pow_mul_besselJReduced]
  refine mul_pos (pow_pos (half_pos hr0) n) ?_
  by_contra! hle
  have h0 : 0 < Real.besselJReduced n (0 ^ 2) := by
    rw [zero_pow two_ne_zero, Real.besselJReduced_zero]
    positivity
  have hcont : ContinuousOn (fun y : ℝ ↦ Real.besselJReduced n (y ^ 2)) (Icc 0 r) :=
    ((Real.contDiff_besselJReduced n).continuous.comp (continuous_pow 2)).continuousOn
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hr0.le hcont ⟨hle, h0.le⟩
  rcases eq_or_lt_of_le hc.1 with rfl | hc0
  · exact h0.ne' hfc
  · have hzc : Real.besselJ (n : ℝ) c = 0 := by
      dsimp only at hfc
      rw [Real.besselJ_natCast_eq_pow_mul_besselJReduced, hfc, mul_zero]
    obtain ⟨m, hm1, hcm⟩ := (Real.besselJ_natCast_eq_zero_iff_exists_besselJNatZero n hc0).mp hzc
    have hm_le : Real.besselJNatZero n 1 ≤ Real.besselJNatZero n m :=
      (Real.strictMono_besselJNatZero n).monotone hm1
    linarith [hc.2]

/-- On `(0, j_{1,1})`, `Real.besselJ 1 u > 0`. -/
theorem besselJ_one_pos_of_lt {u : ℝ} (hu0 : 0 < u) (hu1 : u < Real.besselJNatZero 1 1) :
    0 < Real.besselJ 1 u := by
  simpa using besselJ_natCast_pos_of_lt_firstZero (n := 1) hu0 hu1

/-- On `(0, j_{2,1})`, `Real.besselJ 2 u > 0`. -/
theorem besselJ_two_pos_of_lt {u : ℝ} (hu0 : 0 < u) (hu2 : u < Real.besselJNatZero 2 1) :
    0 < Real.besselJ 2 u := by
  simpa using besselJ_natCast_pos_of_lt_firstZero (n := 2) hu0 hu2

private lemma besselJ_natCast_ne_zero_of_Ioo {n m : ℕ} {u : ℝ}
    (hu1 : Real.besselJNatZero n m < u) (hu2 : u < Real.besselJNatZero n (m + 1)) :
    Real.besselJ (n : ℝ) u ≠ 0 := by
  intro hz
  have hu0 : 0 < u := (Real.strictMono_besselJNatZero n).monotone (Nat.zero_le m) |>.trans_lt hu1
  obtain ⟨k, _, rfl⟩ := (Real.besselJ_natCast_eq_zero_iff_exists_besselJNatZero n hu0).mp hz
  rcases le_or_gt k m with hkm | hmk
  · exact hu1.not_ge ((Real.strictMono_besselJNatZero n).monotone hkm)
  · exact hu2.not_ge ((Real.strictMono_besselJNatZero n).monotone (Nat.succ_le_of_lt hmk))

private lemma besselJ_natCast_neg_first_interval {n : ℕ} {u : ℝ}
    (hu1 : Real.besselJNatZero n 1 < u) (hu2 : u < Real.besselJNatZero n 2) :
    Real.besselJ (n : ℝ) u < 0 := by
  set j1 := Real.besselJNatZero n 1
  have hj1_pos : 0 < j1 := Real.besselJNatZero_pos n le_rfl
  have hzj1 : Real.besselJ (n : ℝ) j1 = 0 := Real.besselJ_besselJNatZero n le_rfl
  have hd := Real.hasDerivAt_besselJ (n : ℝ) hj1_pos
  have hd_le : deriv (Real.besselJ (n : ℝ)) j1 ≤ 0 := by
    rw [hd.deriv]
    refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1 ?_
    filter_upwards [Ioo_mem_nhdsLT hj1_pos] with x hx
    rw [slope_def_field, hzj1, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos
      (besselJ_natCast_pos_of_lt_firstZero hx.1 hx.2).le (sub_nonpos.mpr hx.2.le)
  have hd_lt : deriv (Real.besselJ (n : ℝ)) j1 < 0 :=
    lt_of_le_of_ne hd_le (Real.deriv_besselJ_besselJNatZero_ne_zero n le_rfl)
  have hslope : Tendsto (slope (Real.besselJ (n : ℝ)) j1) (𝓝[>] j1)
      (𝓝 (deriv (Real.besselJ (n : ℝ)) j1)) := by
    rw [hd.deriv]
    exact (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  obtain ⟨v, hv_mem, hv_neg⟩ :=
    Filter.Eventually.exists (Filter.inter_mem (Ioo_mem_nhdsGT hu1)
      (hslope.eventually (Iio_mem_nhds hd_lt)))
  change slope (Real.besselJ (n : ℝ)) j1 v < 0 at hv_neg
  have hJv_neg : Real.besselJ (n : ℝ) v < 0 := by
    rw [slope_def_field, hzj1, sub_zero] at hv_neg
    simpa [div_mul_cancel₀ _ (sub_pos.mpr hv_mem.1).ne'] using
      mul_neg_of_neg_of_pos hv_neg (sub_pos.mpr hv_mem.1)
  by_contra! hu_nn
  have hcont : ContinuousOn (Real.besselJ (n : ℝ)) (Icc v u) :=
    (Real.continuous_besselJ_natCast n).continuousOn
  obtain ⟨c, hc, hzc⟩ := intermediate_value_Icc hv_mem.2.le hcont ⟨hJv_neg.le, hu_nn⟩
  exact besselJ_natCast_ne_zero_of_Ioo (hv_mem.1.trans_le hc.1) (hc.2.trans_lt hu2) hzc

/-- On `(j_{1,1}, j_{1,2})`, `Real.besselJ 1 u < 0`. -/
theorem besselJ_one_neg_of_mem_Ioo {u : ℝ} (hu1 : Real.besselJNatZero 1 1 < u)
    (hu2 : u < Real.besselJNatZero 1 2) : Real.besselJ 1 u < 0 := by
  simpa using besselJ_natCast_neg_first_interval (n := 1) hu1 hu2

/-- On `[j_{2,1}, j_{2,2})`, `Real.besselJ 2 u ≤ 0`. -/
theorem besselJ_two_nonpos_of_mem_Ico {u : ℝ} (hu1 : Real.besselJNatZero 2 1 ≤ u)
    (hu2 : u < Real.besselJNatZero 2 2) : Real.besselJ 2 u ≤ 0 := by
  rcases hu1.eq_or_lt with rfl | hlt
  · exact le_of_eq (by simpa using Real.besselJ_besselJNatZero 2 le_rfl)
  · exact le_of_lt (by simpa using besselJ_natCast_neg_first_interval (n := 2) hlt hu2)

/-- On `(j_{2,1}, j_{2,2})`, `Real.besselJ 2 u < 0`. -/
theorem besselJ_two_neg_of_mem_Ioo {u : ℝ} (hu1 : Real.besselJNatZero 2 1 < u)
    (hu2 : u < Real.besselJNatZero 2 2) : Real.besselJ 2 u < 0 := by
  simpa using besselJ_natCast_neg_first_interval (n := 2) hu1 hu2

private lemma continuous_besselJ_one : Continuous (fun u : ℝ ↦ Real.besselJ 1 u) := by
  simpa using Real.continuous_besselJ_natCast 1

private lemma continuous_besselJ_two : Continuous (fun u : ℝ ↦ Real.besselJ 2 u) := by
  simpa using Real.continuous_besselJ_natCast 2

private lemma besselJ_one_j11 : Real.besselJ 1 (Real.besselJNatZero 1 1) = 0 := by
  simpa using Real.besselJ_besselJNatZero 1 le_rfl

private lemma besselJ_two_j21 : Real.besselJ 2 (Real.besselJNatZero 2 1) = 0 := by
  simpa using Real.besselJ_besselJNatZero 2 le_rfl

/-- Smooth global extension `u ↦ J₁(u) / u` on `ℝ`,
defined by `(1 / 2) * besselJReduced 1 (u ^ 2)`. -/
def besselJOneDiv (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.besselJReduced 1 (u ^ 2)

/-- Unfolds `Papers.«arxiv-2206.02174».besselJOneDiv`. -/
lemma besselJOneDiv_def (u : ℝ) :
    besselJOneDiv u = (1 / 2 : ℝ) * Real.besselJReduced 1 (u ^ 2) := rfl

/-- Value of `Papers.«arxiv-2206.02174».besselJOneDiv` at `0`: `besselJOneDiv 0 = 1 / 2`. -/
@[simp, grind =]
theorem besselJOneDiv_zero : besselJOneDiv 0 = 1 / 2 := by
  simp [besselJOneDiv_def]

/-- For `u ≠ 0`, `besselJOneDiv u = Real.besselJ 1 u / u`. -/
theorem besselJOneDiv_eq_div {u : ℝ} (hu : u ≠ 0) :
    besselJOneDiv u = Real.besselJ 1 u / u := by
  have h := Real.besselJ_natCast_eq_pow_mul_besselJReduced 1 u
  simp only [Nat.cast_one, pow_one] at h
  rw [h, besselJOneDiv_def]
  field_simp [hu]

/-- Smoothness (`C^∞`) of `Papers.«arxiv-2206.02174».besselJOneDiv` on `ℝ`. -/
@[fun_prop]
theorem contDiff_besselJOneDiv : ContDiff ℝ ∞ besselJOneDiv := by
  rw [show besselJOneDiv = fun u : ℝ ↦ (1 / 2 : ℝ) * Real.besselJReduced 1 (u ^ 2) from rfl]
  exact contDiff_const.mul ((Real.contDiff_besselJReduced 1).comp (contDiff_id.pow 2))

/-- Evenness of `Papers.«arxiv-2206.02174».besselJOneDiv`: `besselJOneDiv (-u) = besselJOneDiv u`.
-/
@[simp, grind =]
theorem besselJOneDiv_neg (u : ℝ) : besselJOneDiv (-u) = besselJOneDiv u := by
  simp [besselJOneDiv_def]

/-- Derivative of `u ↦ J₁(u) / u` on `(0, ∞)`: `(J₁(u) / u)' = -J₂(u) / u`. -/
theorem hasDerivAt_besselJ_one_div {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ Real.besselJ 1 x / x) (-Real.besselJ 2 u / u) u := by
  have h := (Real.hasDerivAt_rpow_neg_mul_besselJ 1 hu).const_mul (1 / 2 : ℝ)
  have heq : (fun y : ℝ ↦ (1 / 2 : ℝ) * ((y / 2) ^ (-(1 : ℝ)) * Real.besselJ 1 y)) =ᶠ[𝓝 u]
      fun y : ℝ ↦ Real.besselJ 1 y / y := by
    filter_upwards [eventually_gt_nhds hu] with y hy
    rw [Real.rpow_neg (half_pos hy).le, Real.rpow_one]
    field_simp [hy.ne']
  refine (h.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [Real.rpow_neg (half_pos hu).le, Real.rpow_one, show (1 : ℝ) + 1 = 2 by ring]
  field_simp [hu.ne']

/-- Derivative of `Papers.«arxiv-2206.02174».besselJOneDiv` at `0`: `deriv besselJOneDiv 0 = 0`. -/
@[simp, grind =]
theorem deriv_besselJOneDiv_zero : deriv besselJOneDiv 0 = 0 := by
  have heven : Function.Even besselJOneDiv := fun u ↦ besselJOneDiv_neg u
  have hd : HasDerivAt besselJOneDiv (deriv besselJOneDiv 0) 0 :=
    (contDiff_besselJOneDiv.differentiable (by simp) 0).hasDerivAt
  have hd0 : HasDerivAt besselJOneDiv (deriv besselJOneDiv 0) (-0) := by
    simpa only [neg_zero] using hd
  have hneg : HasDerivAt (fun u ↦ besselJOneDiv (-u)) (-deriv besselJOneDiv 0) 0 := by
    have h := hd0.comp 0 (hasDerivAt_neg (0 : ℝ))
    simpa only [Function.comp_def, mul_neg_one] using h
  have heq : (fun u ↦ besselJOneDiv (-u)) = besselJOneDiv := funext heven
  rw [heq] at hneg
  linarith [hd.unique hneg]

/-- Derivative of `Papers.«arxiv-2206.02174».besselJOneDiv` on `(0, ∞)`:
`deriv besselJOneDiv u = -Real.besselJ 2 u / u`. -/
theorem hasDerivAt_besselJOneDiv {u : ℝ} (hu : 0 < u) :
    HasDerivAt besselJOneDiv (-Real.besselJ 2 u / u) u := by
  have hev : (fun x : ℝ ↦ Real.besselJ 1 x / x) =ᶠ[𝓝 u] besselJOneDiv := by
    filter_upwards [eventually_gt_nhds hu] with x hx
    exact (besselJOneDiv_eq_div hx.ne').symm
  exact (hasDerivAt_besselJ_one_div hu).congr_of_eventuallyEq hev.symm

/-- Second-order ODE satisfied by `φ = besselJOneDiv` on `(0, ∞)`:
`u * φ''(u) + 3 * φ'(u) + u * φ(u) = 0`. -/
theorem besselJOneDiv_ode {u : ℝ} (hu : 0 < u) :
    u * deriv (deriv besselJOneDiv) u + 3 * deriv besselJOneDiv u + u * besselJOneDiv u = 0 := by
  have h1 : deriv besselJOneDiv =ᶠ[𝓝 u] fun x : ℝ ↦ -Real.besselJ 2 x / x := by
    filter_upwards [eventually_gt_nhds hu] with x hx
    exact (hasDerivAt_besselJOneDiv hx).deriv
  have hdJ2 : HasDerivAt (Real.besselJ 2) (Real.besselJ 1 u - 2 / u * Real.besselJ 2 u) u := by
    refine (Real.hasDerivAt_besselJ_div 2 hu).congr_deriv ?_
    have hrec := Real.two_mul_self_mul_besselJ 2 u
    rw [show (2 : ℝ) - 1 = 1 by ring, show (2 : ℝ) + 1 = 3 by ring] at hrec ⊢
    field_simp [hu.ne']; linarith
  have hd2 : HasDerivAt (fun x : ℝ ↦ -Real.besselJ 2 x / x)
      ((-(Real.besselJ 1 u - 2 / u * Real.besselJ 2 u) * u - (-Real.besselJ 2 u) * 1) / u ^ 2)
      u :=
    (hdJ2.neg).div (hasDerivAt_id' u) hu.ne'
  rw [(hd2.congr_of_eventuallyEq h1).deriv, (hasDerivAt_besselJOneDiv hu).deriv,
    besselJOneDiv_eq_div hu.ne']
  field_simp [hu.ne']
  ring

/-- `u ↦ Real.besselJ 1 u / u` is strictly decreasing on `(0, j_{2,1}]`. -/
theorem strictAntiOn_besselJ_one_div :
    StrictAntiOn (fun u : ℝ ↦ Real.besselJ 1 u / u) (Ioc 0 (Real.besselJNatZero 2 1)) := by
  have hcontJ1 : Continuous (fun u : ℝ ↦ Real.besselJ 1 u) := by
    simpa using Real.continuous_besselJ_natCast 1
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (Real.besselJNatZero 2 1)) ?_ fun u hu ↦ ?_
  · exact (hcontJ1.continuousOn).div continuousOn_id fun u hu ↦ hu.1.ne'
  · rw [interior_Ioc] at hu
    rw [(hasDerivAt_besselJ_one_div hu.1).deriv, neg_div]
    exact neg_neg_iff_pos.mpr (div_pos (besselJ_two_pos_of_lt hu.1 hu.2) hu.1)

/-- `r ↦ Real.besselK 1 r / r` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_besselK_one_div :
    StrictAntiOn (fun r : ℝ ↦ Real.besselK 1 r / r) (Ioi 0) := by
  intro r hr s hs hrs
  have hk_le : Real.besselK 1 s ≤ Real.besselK 1 r := Real.besselK_anti_right 1 hr hrs.le
  have hk_pos : 0 < Real.besselK 1 s := Real.besselK_pos 1 hs
  calc Real.besselK 1 s / s
      < Real.besselK 1 s / r := div_lt_div_of_pos_left hk_pos hr hrs
    _ ≤ Real.besselK 1 r / r := div_le_div_of_nonneg_right hk_le hr.le

private def besselJOneDivEnergy (u : ℝ) : ℝ :=
  besselJOneDiv u ^ 2 + deriv besselJOneDiv u ^ 2

private lemma contDiff_besselJOneDivEnergy : ContDiff ℝ 2 besselJOneDivEnergy := by
  have hd : ContDiff ℝ 2 (deriv besselJOneDiv) :=
    (contDiff_besselJOneDiv.of_le (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ ∞)).deriv'
  exact ((contDiff_besselJOneDiv.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)).pow 2).add
    (hd.pow 2)

private lemma hasDerivAt_besselJOneDivEnergy {u : ℝ} (hu : 0 < u) :
    HasDerivAt besselJOneDivEnergy (-(6 / u) * deriv besselJOneDiv u ^ 2) u := by
  have h1 : HasDerivAt besselJOneDiv (deriv besselJOneDiv u) u :=
    (contDiff_besselJOneDiv.differentiable (by simp) u).hasDerivAt
  have h2 : HasDerivAt (deriv besselJOneDiv) (deriv (deriv besselJOneDiv) u) u :=
    ((contDiff_besselJOneDiv.of_le (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ ∞)).deriv'.differentiable
      (by norm_num) u).hasDerivAt
  refine ((h1.pow 2).add (h2.pow 2)).congr_deriv ?_
  have hode := besselJOneDiv_ode hu
  field_simp [hu.ne']
  linear_combination 2 * deriv besselJOneDiv u * hode

private lemma antitoneOn_besselJOneDivEnergy : AntitoneOn besselJOneDivEnergy (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    contDiff_besselJOneDivEnergy.continuous.continuousOn
    (contDiff_besselJOneDivEnergy.differentiable (by norm_num)).differentiableOn fun u hu ↦ ?_
  rw [interior_Ici] at hu
  rw [(hasDerivAt_besselJOneDivEnergy hu).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg (by norm_num) hu.le))
    (sq_nonneg _)

/-- Lyapunov bound on `besselJOneDiv`: `|J₁(u) / u| < 1 / 2` for every `u > 0`. -/
theorem abs_besselJOneDiv_lt_half {u : ℝ} (hu : 0 < u) : |besselJOneDiv u| < 1 / 2 := by
  set u₁ : ℝ := min u (Real.besselJNatZero 2 1 / 2)
  have hj2_pos : 0 < Real.besselJNatZero 2 1 := Real.besselJNatZero_pos 2 le_rfl
  have hu₁_pos : 0 < u₁ := lt_min hu (half_pos hj2_pos)
  have hu₁_lt : u₁ < Real.besselJNatZero 2 1 :=
    (min_le_right _ _).trans_lt (half_lt_self hj2_pos)
  have hE_u : besselJOneDivEnergy u ≤ besselJOneDivEnergy u₁ :=
    antitoneOn_besselJOneDivEnergy hu₁_pos.le hu.le (min_le_left _ _)
  have hstrict : besselJOneDivEnergy u₁ < besselJOneDivEnergy 0 := by
    have hle := antitoneOn_besselJOneDivEnergy (le_rfl : (0 : ℝ) ∈ Ici 0) hu₁_pos.le hu₁_pos.le
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hconst : ∀ x ∈ Icc 0 u₁, besselJOneDivEnergy x = besselJOneDivEnergy 0 := fun x hx ↦
      le_antisymm (antitoneOn_besselJOneDivEnergy le_rfl hx.1 hx.1)
        (heq ▸ antitoneOn_besselJOneDivEnergy hx.1 hu₁_pos.le hx.2)
    have hmid : u₁ / 2 ∈ Ioo 0 u₁ := ⟨half_pos hu₁_pos, half_lt_self hu₁_pos⟩
    have hd0 : deriv besselJOneDivEnergy (u₁ / 2) = 0 := by
      have hev : besselJOneDivEnergy =ᶠ[𝓝 (u₁ / 2)] fun _ ↦ besselJOneDivEnergy 0 := by
        filter_upwards [Ioo_mem_nhds hmid.1 hmid.2] with x hx
        exact hconst x (Ioo_subset_Icc_self hx)
      rw [hev.deriv_eq, deriv_const]
    rw [(hasDerivAt_besselJOneDivEnergy hmid.1).deriv] at hd0
    have hderiv_nz : deriv besselJOneDiv (u₁ / 2) ≠ 0 := by
      rw [(hasDerivAt_besselJOneDiv hmid.1).deriv, neg_div, neg_ne_zero]
      exact div_ne_zero (besselJ_two_pos_of_lt hmid.1 (hmid.2.trans hu₁_lt)).ne' hmid.1.ne'
    have h6_nz : -(6 / (u₁ / 2)) ≠ 0 := neg_ne_zero.mpr (div_ne_zero (by norm_num) hmid.1.ne')
    exact (mul_ne_zero h6_nz (pow_ne_zero 2 hderiv_nz)) hd0
  have hE0 : besselJOneDivEnergy 0 = (1 / 2 : ℝ) ^ 2 := by
    simp [besselJOneDivEnergy]
  have hsq : besselJOneDiv u ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    have h1 : besselJOneDiv u ^ 2 ≤ besselJOneDivEnergy u :=
      le_add_of_nonneg_right (sq_nonneg _)
    linarith [h1.trans_lt (hE_u.trans_lt hstrict)]
  rw [← sq_abs] at hsq
  exact (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp hsq

/-- Lyapunov comparison beyond `j_{2,1}`: if `j_{2,1} < u`, then
`|besselJOneDiv u| < |besselJOneDiv j_{2,1}|`. -/
theorem besselJOneDiv_lt_of_gt_zero_two_one {u : ℝ} (hu : Real.besselJNatZero 2 1 < u) :
    |besselJOneDiv u| < |besselJOneDiv (Real.besselJNatZero 2 1)| := by
  set j21 := Real.besselJNatZero 2 1
  set j22 := Real.besselJNatZero 2 2
  have hj21_pos : 0 < j21 := Real.besselJNatZero_pos 2 le_rfl
  have hj21_lt_j22 : j21 < j22 := Real.strictMono_besselJNatZero 2 (by norm_num)
  set u₁ : ℝ := min u ((j21 + j22) / 2)
  have hj21_lt_u₁ : j21 < u₁ := lt_min hu (by linarith)
  have hu₁_lt_j22 : u₁ < j22 := (min_le_right _ _).trans_lt (by linarith)
  have hE_u : besselJOneDivEnergy u ≤ besselJOneDivEnergy u₁ :=
    antitoneOn_besselJOneDivEnergy (hj21_pos.le.trans hj21_lt_u₁.le) (hj21_pos.le.trans hu.le)
      (min_le_left _ _)
  have hstrict : besselJOneDivEnergy u₁ < besselJOneDivEnergy j21 := by
    have hle := antitoneOn_besselJOneDivEnergy hj21_pos.le (hj21_pos.le.trans hj21_lt_u₁.le)
      hj21_lt_u₁.le
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hconst : ∀ x ∈ Icc j21 u₁, besselJOneDivEnergy x = besselJOneDivEnergy j21 := fun x hx ↦
      le_antisymm (antitoneOn_besselJOneDivEnergy hj21_pos.le (hj21_pos.le.trans hx.1) hx.1)
        (heq ▸ antitoneOn_besselJOneDivEnergy (hj21_pos.le.trans hx.1)
          (hj21_pos.le.trans hj21_lt_u₁.le) hx.2)
    set m : ℝ := (j21 + u₁) / 2
    have hm : m ∈ Ioo j21 u₁ := by dsimp [m]; exact ⟨by linarith, by linarith⟩
    have hm0 : 0 < m := hj21_pos.trans hm.1
    have hd0 : deriv besselJOneDivEnergy m = 0 := by
      have hev : besselJOneDivEnergy =ᶠ[𝓝 m] fun _ ↦ besselJOneDivEnergy j21 := by
        filter_upwards [Ioo_mem_nhds hm.1 hm.2] with x hx
        exact hconst x (Ioo_subset_Icc_self hx)
      rw [hev.deriv_eq, deriv_const]
    rw [(hasDerivAt_besselJOneDivEnergy hm0).deriv] at hd0
    have hderiv_nz : deriv besselJOneDiv m ≠ 0 := by
      rw [(hasDerivAt_besselJOneDiv hm0).deriv, neg_div, neg_ne_zero]
      exact div_ne_zero (besselJ_two_neg_of_mem_Ioo hm.1 (hm.2.trans hu₁_lt_j22)).ne (hm0.ne')
    have h6_nz : -(6 / m) ≠ 0 := neg_ne_zero.mpr (div_ne_zero (by norm_num) hm0.ne')
    exact (mul_ne_zero h6_nz (pow_ne_zero 2 hderiv_nz)) hd0
  have hEj21 : besselJOneDivEnergy j21 = besselJOneDiv j21 ^ 2 := by
    have hd_j21 : deriv besselJOneDiv j21 = 0 := by
      rw [(hasDerivAt_besselJOneDiv hj21_pos).deriv, besselJ_two_j21, neg_zero, zero_div]
    simp [besselJOneDivEnergy, hd_j21]
  have hsq : besselJOneDiv u ^ 2 < besselJOneDiv j21 ^ 2 := by
    have h1 : besselJOneDiv u ^ 2 ≤ besselJOneDivEnergy u :=
      le_add_of_nonneg_right (sq_nonneg _)
    linarith [h1.trans_lt (hE_u.trans_lt hstrict)]
  rw [← sq_abs, ← sq_abs (besselJOneDiv j21)] at hsq
  exact (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hsq

/-! ### Transcendental matching equation `(1.8)` / `(4.10)` and Remark `4.5` -/

/-- Left-hand side `t * (K₁'(t)/K₁(t) + k⁻¹ * J₁'(k t)/J₁(k t))` (`k = √(λ - 1)`) of the Bessel
matching relation `lambMatchingLHS lam t = lam / (lam - 1)` for the QGSW Lamb dipole radius. -/
def lambMatchingLHS (lam t : ℝ) : ℝ :=
  t * (deriv (Real.besselK 1) t / Real.besselK 1 t +
    (Real.sqrt (lam - 1))⁻¹ * deriv (Real.besselJ 1) (Real.sqrt (lam - 1) * t) /
      Real.besselJ 1 (Real.sqrt (lam - 1) * t))

/-- Unfolds `Papers.«arxiv-2206.02174».lambMatchingLHS`. -/
lemma lambMatchingLHS_def (lam t : ℝ) :
    lambMatchingLHS lam t = t * (deriv (Real.besselK 1) t / Real.besselK 1 t +
      (Real.sqrt (lam - 1))⁻¹ * deriv (Real.besselJ 1) (Real.sqrt (lam - 1) * t) /
        Real.besselJ 1 (Real.sqrt (lam - 1) * t)) := rfl

/-- Reduced matching gap `t * K₂(t)/K₁(t) + (λ - 1)⁻¹ * (k t) * J₂(k t)/J₁(k t)` with
`k = √(λ - 1)`. -/
def lambMatchingGap (lam t : ℝ) : ℝ :=
  t * Real.besselK 2 t / Real.besselK 1 t +
    (lam - 1)⁻¹ * (Real.sqrt (lam - 1) * t * Real.besselJ 2 (Real.sqrt (lam - 1) * t) /
      Real.besselJ 1 (Real.sqrt (lam - 1) * t))

/-- Unfolds `Papers.«arxiv-2206.02174».lambMatchingGap`. -/
lemma lambMatchingGap_def (lam t : ℝ) :
    lambMatchingGap lam t = t * Real.besselK 2 t / Real.besselK 1 t +
      (lam - 1)⁻¹ * (Real.sqrt (lam - 1) * t * Real.besselJ 2 (Real.sqrt (lam - 1) * t) /
        Real.besselJ 1 (Real.sqrt (lam - 1) * t)) := rfl

/-- Matching identity: for `1 < λ`, `0 < t`, and `J₁(√(λ - 1) * t) ≠ 0`,
`lambMatchingLHS lam t - lam / (lam - 1) =
  -t * (K₂(t)/K₁(t) + (√(λ - 1))⁻¹ * J₂(√(λ - 1) * t)/J₁(√(λ - 1) * t))`. -/
theorem lambMatchingLHS_sub_eq {lam t : ℝ} (hlam : 1 < lam) (ht : 0 < t)
    (hJ : Real.besselJ 1 (Real.sqrt (lam - 1) * t) ≠ 0) :
    lambMatchingLHS lam t - lam / (lam - 1) =
      -t * (Real.besselK 2 t / Real.besselK 1 t +
        (Real.sqrt (lam - 1))⁻¹ * Real.besselJ 2 (Real.sqrt (lam - 1) * t) /
          Real.besselJ 1 (Real.sqrt (lam - 1) * t)) := by
  set k := Real.sqrt (lam - 1)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by linarith)
  have hk_sq : k ^ 2 = lam - 1 := Real.sq_sqrt (by linarith)
  have hK1_pos : 0 < Real.besselK 1 t := Real.besselK_pos 1 ht
  have hdK := Real.deriv_besselK 1 ht
  have hdJ := Real.deriv_besselJ 1 (mul_pos hk_pos ht)
  rw [show (1 : ℝ) + 1 = 2 by ring] at hdK hdJ
  set J1 := Real.besselJ 1 (k * t)
  set J2 := Real.besselJ 2 (k * t)
  set K1 := Real.besselK 1 t
  set K2 := Real.besselK 2 t
  have hJ' : J1 ≠ 0 := hJ
  rw [lambMatchingLHS_def]
  change t * (deriv (Real.besselK 1) t / K1 + k⁻¹ * deriv (Real.besselJ 1) (k * t) / J1) -
      lam / (lam - 1) =
    -t * (K2 / K1 + k⁻¹ * J2 / J1)
  rw [hdK, hdJ]
  change t * ((1 / t * K1 - K2) / K1 + k⁻¹ * (1 / (k * t) * J1 - J2) / J1) - lam / (lam - 1) =
    -t * (K2 / K1 + k⁻¹ * J2 / J1)
  have hlam1 : lam - 1 ≠ 0 := by linarith
  field_simp [ht.ne', hk_pos.ne', hK1_pos.ne', hJ', hlam1]
  linear_combination -(K1 * J1 * hk_sq)

/-- Gap relation: for `1 < λ`, `0 < t`, and `J₁(√(λ - 1) * t) ≠ 0`,
`lambMatchingLHS lam t - lam / (lam - 1) = -lambMatchingGap lam t`. -/
theorem lambMatchingLHS_sub_eq_neg_lambMatchingGap {lam t : ℝ} (hlam : 1 < lam) (ht : 0 < t)
    (hJ : Real.besselJ 1 (Real.sqrt (lam - 1) * t) ≠ 0) :
    lambMatchingLHS lam t - lam / (lam - 1) = -lambMatchingGap lam t := by
  rw [lambMatchingLHS_sub_eq hlam ht hJ, lambMatchingGap_def]
  set k := Real.sqrt (lam - 1)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by linarith)
  have hk_sq : k ^ 2 = lam - 1 := Real.sq_sqrt (by linarith)
  have hlam1 : lam - 1 ≠ 0 := by linarith
  set J1 := Real.besselJ 1 (k * t)
  set J2 := Real.besselJ 2 (k * t)
  set K1 := Real.besselK 1 t
  set K2 := Real.besselK 2 t
  change -t * (K2 / K1 + k⁻¹ * J2 / J1) = -(t * K2 / K1 + (lam - 1)⁻¹ * (k * t * J2 / J1))
  field_simp [hk_pos.ne', hlam1]
  rw [← hk_sq]
  ring

/-- Auxiliary logarithmic Bessel functional
`lambW lam t = log (K₁(t) * |J₁(√(λ - 1) * t)|^((λ - 1)⁻¹) / t^(λ / (λ - 1)))` whose critical
points on `{t > 0 | J₁(√(λ - 1) * t) ≠ 0}` solve `lambMatchingLHS lam t = lam / (lam - 1)`. -/
def lambW (lam t : ℝ) : ℝ :=
  Real.log (Real.besselK 1 t * |Real.besselJ 1 (Real.sqrt (lam - 1) * t)| ^ ((lam - 1)⁻¹) /
    t ^ (lam / (lam - 1)))

/-- Unfolds `Papers.«arxiv-2206.02174».lambW`. -/
lemma lambW_def (lam t : ℝ) :
    lambW lam t = Real.log (Real.besselK 1 t *
      |Real.besselJ 1 (Real.sqrt (lam - 1) * t)| ^ ((lam - 1)⁻¹) / t ^ (lam / (lam - 1))) := rfl

private lemma lambW_eventuallyEq_add {lam t : ℝ} (ht : 0 < t)
    (hJ : Real.besselJ 1 (Real.sqrt (lam - 1) * t) ≠ 0) :
    lambW lam =ᶠ[𝓝 t] fun s : ℝ ↦ Real.log (Real.besselK 1 s) +
      (lam - 1)⁻¹ * Real.log |Real.besselJ 1 (Real.sqrt (lam - 1) * s)| -
      (lam / (lam - 1)) * Real.log s := by
  have hcontJ : Continuous (fun s : ℝ ↦ Real.besselJ 1 (Real.sqrt (lam - 1) * s)) :=
    continuous_besselJ_one.comp (continuous_const.mul continuous_id)
  have hne : ∀ᶠ s in 𝓝 t, Real.besselJ 1 (Real.sqrt (lam - 1) * s) ≠ 0 :=
    hcontJ.continuousAt.eventually_ne hJ
  filter_upwards [eventually_gt_nhds ht, hne] with s hs hJs
  have hKs : 0 < Real.besselK 1 s := Real.besselK_pos 1 hs
  have hJs_abs : 0 < |Real.besselJ 1 (Real.sqrt (lam - 1) * s)| := abs_pos.mpr hJs
  have hpow_pos : 0 < s ^ (lam / (lam - 1)) := Real.rpow_pos_of_pos hs _
  rw [lambW_def, Real.log_div (mul_pos hKs (Real.rpow_pos_of_pos hJs_abs _)).ne' hpow_pos.ne',
    Real.log_mul hKs.ne' (Real.rpow_pos_of_pos hJs_abs _).ne', Real.log_rpow hJs_abs,
    Real.log_rpow hs]

/-- Derivative of `lambW lam` at `t > 0` with `J₁(√(λ - 1) * t) ≠ 0` in logarithmic-derivative
form: `K₁'(t)/K₁(t) + (√(λ - 1))⁻¹ * J₁'(√(λ - 1) * t)/J₁(√(λ - 1) * t) - (λ/(λ - 1))/t`. -/
theorem hasDerivAt_lambW_logDeriv {lam t : ℝ} (hlam : 1 < lam) (ht : 0 < t)
    (hJ : Real.besselJ 1 (Real.sqrt (lam - 1) * t) ≠ 0) :
    HasDerivAt (lambW lam)
      (deriv (Real.besselK 1) t / Real.besselK 1 t +
        (Real.sqrt (lam - 1))⁻¹ * deriv (Real.besselJ 1) (Real.sqrt (lam - 1) * t) /
          Real.besselJ 1 (Real.sqrt (lam - 1) * t) -
        (lam / (lam - 1)) / t) t := by
  set k := Real.sqrt (lam - 1)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by linarith)
  have hk_sq : k ^ 2 = lam - 1 := Real.sq_sqrt (by linarith)
  have hK_pos : 0 < Real.besselK 1 t := Real.besselK_pos 1 ht
  have hdK : HasDerivAt (Real.besselK 1) (deriv (Real.besselK 1) t) t :=
    ((Real.hasDerivAt_besselK 1 ht).differentiableAt).hasDerivAt
  have hd_logK : HasDerivAt (fun s ↦ Real.log (Real.besselK 1 s))
      (deriv (Real.besselK 1) t / Real.besselK 1 t) t :=
    hdK.log hK_pos.ne'
  have hdJ : HasDerivAt (fun s ↦ Real.besselJ 1 (k * s))
      (k * deriv (Real.besselJ 1) (k * t)) t := by
    have h := (Real.hasDerivAt_besselJ 1 (mul_pos hk_pos ht)).differentiableAt.hasDerivAt.comp t
      ((hasDerivAt_id' t).const_mul k)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp)
      |>.congr_deriv ?_
    ring
  have hd_logJ : HasDerivAt (fun s ↦ Real.log |Real.besselJ 1 (k * s)|)
      (k * deriv (Real.besselJ 1) (k * t) / Real.besselJ 1 (k * t)) t := by
    rcases lt_or_gt_of_ne hJ with hneg | hpos
    · have hev : (fun s ↦ Real.log |Real.besselJ 1 (k * s)|) =ᶠ[𝓝 t]
          fun s ↦ Real.log (-Real.besselJ 1 (k * s)) := by
        filter_upwards [hdJ.continuousAt.eventually (Iio_mem_nhds hneg)] with s hs
        rw [abs_of_neg hs]
      refine ((hdJ.neg.log (neg_ne_zero.mpr hJ)).congr_of_eventuallyEq hev).congr_deriv ?_
      simp [div_eq_mul_inv]
    · have hev : (fun s ↦ Real.log |Real.besselJ 1 (k * s)|) =ᶠ[𝓝 t]
          fun s ↦ Real.log (Real.besselJ 1 (k * s)) := by
        filter_upwards [hdJ.continuousAt.eventually (Ioi_mem_nhds hpos)] with s hs
        rw [abs_of_pos hs]
      exact (hdJ.log hJ).congr_of_eventuallyEq hev
  have hd_logs : HasDerivAt (fun s : ℝ ↦ (lam / (lam - 1)) * Real.log s)
      ((lam / (lam - 1)) / t) t := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log ht.ne').const_mul (lam / (lam - 1))
  have hcomb := (hd_logK.add (hd_logJ.const_mul (lam - 1)⁻¹)).sub hd_logs
  refine (hcomb.congr_of_eventuallyEq (lambW_eventuallyEq_add ht hJ)).congr_deriv ?_
  have hlam1 : lam - 1 ≠ 0 := by linarith
  set dJ := deriv (Real.besselJ 1) (k * t)
  set J1 := Real.besselJ 1 (k * t)
  change deriv (Real.besselK 1) t / Real.besselK 1 t + (lam - 1)⁻¹ * (k * dJ / J1) -
      lam / (lam - 1) / t =
    deriv (Real.besselK 1) t / Real.besselK 1 t + k⁻¹ * dJ / J1 - lam / (lam - 1) / t
  field_simp [hk_pos.ne', hlam1]
  rw [← hk_sq]
  ring

/-- Derivative of `lambW lam` at `t > 0` with `J₁(√(λ - 1) * t) ≠ 0` in second-order form:
`-(K₂(t)/K₁(t) + (√(λ - 1))⁻¹ * J₂(√(λ - 1) * t)/J₁(√(λ - 1) * t))`. -/
theorem hasDerivAt_lambW {lam t : ℝ} (hlam : 1 < lam) (ht : 0 < t)
    (hJ : Real.besselJ 1 (Real.sqrt (lam - 1) * t) ≠ 0) :
    HasDerivAt (lambW lam) (-(Real.besselK 2 t / Real.besselK 1 t +
      (Real.sqrt (lam - 1))⁻¹ * Real.besselJ 2 (Real.sqrt (lam - 1) * t) /
        Real.besselJ 1 (Real.sqrt (lam - 1) * t))) t := by
  refine (hasDerivAt_lambW_logDeriv hlam ht hJ).congr_deriv ?_
  have hsub := lambMatchingLHS_sub_eq hlam ht hJ
  have heq : deriv (Real.besselK 1) t / Real.besselK 1 t +
      (Real.sqrt (lam - 1))⁻¹ * deriv (Real.besselJ 1) (Real.sqrt (lam - 1) * t) /
        Real.besselJ 1 (Real.sqrt (lam - 1) * t) - (lam / (lam - 1)) / t =
      (lambMatchingLHS lam t - lam / (lam - 1)) / t := by
    rw [lambMatchingLHS_def]; field_simp [ht.ne']
  rw [heq, hsub]; field_simp [ht.ne']

/-- Formula for `deriv (lambW lam) t` when `1 < lam`, `0 < t`, and `J₁(√(λ - 1) * t) ≠ 0`. -/
theorem deriv_lambW_eq_neg {lam t : ℝ} (hlam : 1 < lam) (ht : 0 < t)
    (hJ : Real.besselJ 1 (Real.sqrt (lam - 1) * t) ≠ 0) :
    deriv (lambW lam) t = -(Real.besselK 2 t / Real.besselK 1 t +
      (Real.sqrt (lam - 1))⁻¹ * Real.besselJ 2 (Real.sqrt (lam - 1) * t) /
        Real.besselJ 1 (Real.sqrt (lam - 1) * t)) :=
  (hasDerivAt_lambW hlam ht hJ).deriv

/-- Formula `deriv (lambW lam) t = (lambMatchingLHS lam t - lam / (lam - 1)) / t`. -/
theorem deriv_lambW_eq_matching_sub_div {lam t : ℝ} (hlam : 1 < lam) (ht : 0 < t)
    (hJ : Real.besselJ 1 (Real.sqrt (lam - 1) * t) ≠ 0) :
    deriv (lambW lam) t = (lambMatchingLHS lam t - lam / (lam - 1)) / t := by
  rw [(hasDerivAt_lambW_logDeriv hlam ht hJ).deriv, lambMatchingLHS_def]
  field_simp [ht.ne']

/-- Right-hand derivative divergence at the origin: for `1 < lam`, `deriv (lambW lam) t → -∞` as
`t → 0⁺`. -/
theorem tendsto_deriv_lambW_nhdsGT_zero {lam : ℝ} (hlam : 1 < lam) :
    Tendsto (deriv (lambW lam)) (𝓝[>] 0) atBot := by
  set k := Real.sqrt (lam - 1)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by linarith)
  have hj1_pos : 0 < Real.besselJNatZero 1 1 := Real.besselJNatZero_pos 1 le_rfl
  have hj1_lt_j2 : Real.besselJNatZero 1 1 < Real.besselJNatZero 2 1 :=
    (Real.besselJNatZero_lt_succ_order_lt_succ 1 le_rfl).1
  have hlim : Tendsto (fun t : ℝ ↦ -(2 / t)) (𝓝[>] 0) atBot := by
    have htop := tendsto_inv_nhdsGT_zero.const_mul_atTop (two_pos : (0 : ℝ) < 2)
    exact (tendsto_neg_atTop_atBot.comp htop).congr' (Eventually.of_forall fun t ↦ by
      simp [div_eq_mul_inv])
  refine tendsto_atBot_mono' (𝓝[>] 0) ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (div_pos hj1_pos hk_pos)] with t ⟨ht0, ht1⟩
  have hkt0 : 0 < k * t := mul_pos hk_pos ht0
  have hkt1 : k * t < Real.besselJNatZero 1 1 := by
    simpa [mul_comm] using (lt_div_iff₀ hk_pos).mp ht1
  have hkt2 : k * t < Real.besselJNatZero 2 1 := hkt1.trans hj1_lt_j2
  have hJ1 : 0 < Real.besselJ 1 (k * t) := besselJ_one_pos_of_lt hkt0 hkt1
  have hJ2 : 0 < Real.besselJ 2 (k * t) := besselJ_two_pos_of_lt hkt0 hkt2
  have hK : 2 / t < Real.besselK 2 t / Real.besselK 1 t := by
    have hlog := Real.abs_lt_besselKLogDeriv 1 ht0
    rw [Real.besselKLogDeriv_eq_add_one 1 ht0, show (1 : ℝ) + 1 = 2 by ring, abs_one] at hlog
    have h2 : 2 < t * Real.besselK 2 t / Real.besselK 1 t := by linarith
    have hdiv := div_lt_div_of_pos_right h2 ht0
    rwa [mul_div_assoc, mul_div_cancel_left₀ _ ht0.ne'] at hdiv
  have hJterm : 0 ≤ k⁻¹ * Real.besselJ 2 (k * t) / Real.besselJ 1 (k * t) := by positivity
  rw [(hasDerivAt_lambW hlam ht0 hJ1.ne').deriv]
  linarith

private lemma strictMonoOn_besselK_two_div_one :
    StrictMonoOn (fun t : ℝ ↦ t * Real.besselK 2 t / Real.besselK 1 t) (Ioi 0) := by
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ s * Real.besselK 2 s / Real.besselK 1 s)
        ((Real.besselKLogDeriv 1 t ^ 2 - (t ^ 2 + 1 ^ 2)) / t) t := by
    intro t (ht : 0 < t)
    have hev : (fun s : ℝ ↦ Real.besselKLogDeriv 1 s + 1) =ᶠ[𝓝 t]
        fun s : ℝ ↦ s * Real.besselK 2 s / Real.besselK 1 s := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      rw [Real.besselKLogDeriv_eq_add_one 1 hs, show (1 : ℝ) + 1 = 2 by ring]
      ring
    exact ((Real.hasDerivAt_besselKLogDeriv 1 ht).add_const 1).congr_of_eventuallyEq hev.symm
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ fun t ht ↦ ?_
  · intro t ht
    exact (hderiv t ht).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at ht
    rw [(hderiv t ht).deriv]
    have hlb := Real.sqrt_sq_add_sq_lt_besselKLogDeriv 1 ht
    have hsq : t ^ 2 + (1 : ℝ) ^ 2 < Real.besselKLogDeriv 1 t ^ 2 := by
      have h1 := sq_lt_sq₀ (Real.sqrt_nonneg _) (Real.besselKLogDeriv_pos 1 ht).le |>.mpr hlb
      rwa [Real.sq_sqrt (by positivity)] at h1
    exact div_pos (sub_pos.mpr hsq) ht

private lemma strictMonoOn_besselJ_two_div_one :
    StrictMonoOn (fun u : ℝ ↦ u * Real.besselJ 2 u / Real.besselJ 1 u)
      (Ioc (Real.besselJNatZero 1 1) (Real.besselJNatZero 2 1)) := by
  set j11 := Real.besselJNatZero 1 1
  set j21 := Real.besselJNatZero 2 1
  set j12 := Real.besselJNatZero 1 2
  have hj11_pos : 0 < j11 := Real.besselJNatZero_pos 1 le_rfl
  have hj11_lt_j21 : j11 < j21 := (Real.besselJNatZero_lt_succ_order_lt_succ 1 le_rfl).1
  have hj21_lt_j12 : j21 < j12 := (Real.besselJNatZero_lt_succ_order_lt_succ 1 le_rfl).2
  have hJ1_neg : ∀ u ∈ Ioc j11 j21, Real.besselJ 1 u < 0 := fun u hu ↦
    besselJ_one_neg_of_mem_Ioo hu.1 (hu.2.trans_lt hj21_lt_j12)
  refine strictMonoOn_of_deriv_pos (convex_Ioc j11 j21) ?_ fun u hu ↦ ?_
  · refine (((continuousOn_id.mul (Real.continuous_besselJ_natCast 2).continuousOn).div
      (Real.continuous_besselJ_natCast 1).continuousOn)
      fun u hu ↦ by simpa using (hJ1_neg u hu).ne).congr fun u _ ↦ by simp
  · rw [interior_Ioc] at hu
    have hu0 : 0 < u := hj11_pos.trans hu.1
    have hJ1u : Real.besselJ 1 u < 0 := hJ1_neg u (Ioo_subset_Ioc_self hu)
    have hJ2u : 0 < Real.besselJ 2 u := besselJ_two_pos_of_lt hu0 hu.2
    have hdJ1 : HasDerivAt (Real.besselJ 1) (1 / u * Real.besselJ 1 u - Real.besselJ 2 u) u := by
      simpa [show (1 : ℝ) + 1 = 2 by ring] using Real.hasDerivAt_besselJ 1 hu0
    have hdJ2 : HasDerivAt (Real.besselJ 2) (Real.besselJ 1 u - 2 / u * Real.besselJ 2 u) u := by
      refine (Real.hasDerivAt_besselJ_div 2 hu0).congr_deriv ?_
      have hrec := Real.two_mul_self_mul_besselJ 2 u
      rw [show (2 : ℝ) - 1 = 1 by ring, show (2 : ℝ) + 1 = 3 by ring] at hrec ⊢
      field_simp [hu0.ne']; linarith
    have hd_num : HasDerivAt (fun x : ℝ ↦ x * Real.besselJ 2 x)
        (u * Real.besselJ 1 u - Real.besselJ 2 u) u := by
      refine ((hasDerivAt_id' u).mul hdJ2).congr_deriv ?_
      field_simp [hu0.ne']; ring
    have hd : HasDerivAt (fun x : ℝ ↦ x * Real.besselJ 2 x / Real.besselJ 1 x)
        (u * (1 + (Real.besselJ 2 u / Real.besselJ 1 u) ^ 2) -
          2 * (Real.besselJ 2 u / Real.besselJ 1 u)) u := by
      refine (hd_num.div hdJ1 hJ1u.ne).congr_deriv ?_
      field_simp [hu0.ne', hJ1u.ne]; ring
    rw [hd.deriv]
    have hratio_neg : Real.besselJ 2 u / Real.besselJ 1 u < 0 := div_neg_of_pos_of_neg hJ2u hJ1u
    have h1 : 0 < u * (1 + (Real.besselJ 2 u / Real.besselJ 1 u) ^ 2) := by positivity
    linarith

/-- On `(j_{1,1}/√(λ - 1), j_{2,1}/√(λ - 1)]`, `lambMatchingGap lam` is strictly increasing. -/
theorem strictMonoOn_lambMatchingGap {lam : ℝ} (hlam : 1 < lam) :
    StrictMonoOn (lambMatchingGap lam)
      (Ioc (Real.besselJNatZero 1 1 / Real.sqrt (lam - 1))
        (Real.besselJNatZero 2 1 / Real.sqrt (lam - 1))) := by
  set k := Real.sqrt (lam - 1)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by linarith)
  have hj1_pos : 0 < Real.besselJNatZero 1 1 := Real.besselJNatZero_pos 1 le_rfl
  intro t₁ ht₁ t₂ ht₂ ht
  have ht₁_pos : 0 < t₁ := (div_pos hj1_pos hk_pos).trans ht₁.1
  have ht₂_pos : 0 < t₂ := ht₁_pos.trans ht
  have hK : t₁ * Real.besselK 2 t₁ / Real.besselK 1 t₁ <
      t₂ * Real.besselK 2 t₂ / Real.besselK 1 t₂ :=
    strictMonoOn_besselK_two_div_one ht₁_pos ht₂_pos ht
  have hJ : k * t₁ * Real.besselJ 2 (k * t₁) / Real.besselJ 1 (k * t₁) <
      k * t₂ * Real.besselJ 2 (k * t₂) / Real.besselJ 1 (k * t₂) := by
    refine strictMonoOn_besselJ_two_div_one ?_ ?_ (mul_lt_mul_of_pos_left ht hk_pos)
    · exact ⟨(div_lt_iff₀' hk_pos).mp ht₁.1, (le_div_iff₀' hk_pos).mp ht₁.2⟩
    · exact ⟨(div_lt_iff₀' hk_pos).mp ht₂.1, (le_div_iff₀' hk_pos).mp ht₂.2⟩
  have hinv : 0 < (lam - 1)⁻¹ := inv_pos.mpr (by linarith)
  simp only [lambMatchingGap_def]
  exact add_lt_add hK (mul_lt_mul_of_pos_left hJ hinv)

private lemma tendsto_lambMatchingGap_nhdsGT {lam : ℝ} (hlam : 1 < lam) :
    Tendsto (lambMatchingGap lam)
      (𝓝[>] (Real.besselJNatZero 1 1 / Real.sqrt (lam - 1))) atBot := by
  set k := Real.sqrt (lam - 1)
  set j11 := Real.besselJNatZero 1 1
  set j21 := Real.besselJNatZero 2 1
  set j12 := Real.besselJNatZero 1 2
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by linarith)
  have hj11_pos : 0 < j11 := Real.besselJNatZero_pos 1 le_rfl
  have hj11_lt_j21 : j11 < j21 := (Real.besselJNatZero_lt_succ_order_lt_succ 1 le_rfl).1
  have hj21_lt_j12 : j21 < j12 := (Real.besselJNatZero_lt_succ_order_lt_succ 1 le_rfl).2
  have ha0 : 0 < j11 / k := div_pos hj11_pos hk_pos
  have hK_tend : Tendsto (fun t : ℝ ↦ t * Real.besselK 2 t / Real.besselK 1 t)
      (𝓝[>] (j11 / k)) (𝓝 ((j11 / k) * Real.besselK 2 (j11 / k) / Real.besselK 1 (j11 / k))) := by
    have hc2 := ((Real.contDiffOn_besselK_Ioi 2).continuousOn.continuousAt
      (isOpen_Ioi.mem_nhds ha0))
    have hc1 := ((Real.contDiffOn_besselK_Ioi 1).continuousOn.continuousAt
      (isOpen_Ioi.mem_nhds ha0))
    exact (((continuousAt_id.mul hc2).div hc1 (Real.besselK_pos 1 ha0).ne').tendsto).mono_left
      nhdsWithin_le_nhds
  have hkt_tend : Tendsto (fun t : ℝ ↦ k * t) (𝓝[>] (j11 / k)) (𝓝[>] j11) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Tendsto (fun t : ℝ ↦ k * t) (𝓝 (j11 / k)) (𝓝 (k * (j11 / k))) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto
      rw [mul_div_cancel₀ _ hk_pos.ne'] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : j11 / k < t)
      change j11 < k * t
      exact (div_lt_iff₀' hk_pos).mp ht
  have hnum_tend : Tendsto (fun u : ℝ ↦ u * Real.besselJ 2 u) (𝓝[>] j11)
      (𝓝 (j11 * Real.besselJ 2 j11)) :=
    ((continuous_id.mul (Real.continuous_besselJ_natCast 2)).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  have hnum_pos : 0 < j11 * Real.besselJ 2 j11 :=
    mul_pos hj11_pos (besselJ_two_pos_of_lt hj11_pos hj11_lt_j21)
  have hJ1_neg_tend : Tendsto (fun u : ℝ ↦ -Real.besselJ 1 u) (𝓝[>] j11) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcontJ1 : Continuous (fun u : ℝ ↦ -Real.besselJ 1 u) :=
        continuous_besselJ_one.neg
      have hcont := (hcontJ1.continuousAt (x := j11)).tendsto
      rw [besselJ_one_j11, neg_zero] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hj11_lt_j21] with u hu
      change 0 < -Real.besselJ 1 u
      exact neg_pos.mpr (besselJ_one_neg_of_mem_Ioo hu.1 (hu.2.trans hj21_lt_j12))
  have hinv_tend : Tendsto (fun u : ℝ ↦ (Real.besselJ 1 u)⁻¹) (𝓝[>] j11) atBot := by
    have htop := tendsto_inv_nhdsGT_zero.comp hJ1_neg_tend
    exact (tendsto_neg_atTop_atBot.comp htop).congr' (Eventually.of_forall fun u ↦ by
      simp [Function.comp_def, inv_neg])
  have hfJ_tend : Tendsto (fun u : ℝ ↦ u * Real.besselJ 2 u / Real.besselJ 1 u)
      (𝓝[>] j11) atBot := by
    simpa [div_eq_mul_inv] using hnum_tend.pos_mul_atBot hnum_pos hinv_tend
  have hJterm_tend : Tendsto (fun t : ℝ ↦ (lam - 1)⁻¹ *
      (k * t * Real.besselJ 2 (k * t) / Real.besselJ 1 (k * t))) (𝓝[>] (j11 / k)) atBot :=
    (hfJ_tend.comp hkt_tend).const_mul_atBot (inv_pos.mpr (by linarith))
  have hsum := hK_tend.add_atBot hJterm_tend
  exact hsum.congr' (Eventually.of_forall fun t ↦ (lambMatchingGap_def lam t).symm)

/-- Existence and uniqueness of the QGSW Lamb dipole radius `a` in
`(j_{1,1}/√(λ - 1), j_{2,1}/√(λ - 1))` solving `lambMatchingLHS lam a = lam / (lam - 1)`. -/
theorem existsUnique_lambRadius {lam : ℝ} (hlam : 1 < lam) :
    ∃! a ∈ Ioo (Real.besselJNatZero 1 1 / Real.sqrt (lam - 1))
        (Real.besselJNatZero 2 1 / Real.sqrt (lam - 1)),
      lambMatchingLHS lam a = lam / (lam - 1) := by
  set k := Real.sqrt (lam - 1)
  set j11 := Real.besselJNatZero 1 1
  set j21 := Real.besselJNatZero 2 1
  set j12 := Real.besselJNatZero 1 2
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by linarith)
  have hj11_pos : 0 < j11 := Real.besselJNatZero_pos 1 le_rfl
  have hj11_lt_j21 : j11 < j21 := (Real.besselJNatZero_lt_succ_order_lt_succ 1 le_rfl).1
  have hj21_lt_j12 : j21 < j12 := (Real.besselJNatZero_lt_succ_order_lt_succ 1 le_rfl).2
  set b := j21 / k
  have hb_pos : 0 < b := div_pos (Real.besselJNatZero_pos 2 le_rfl) hk_pos
  have hlt_b : j11 / k < b := div_lt_div_of_pos_right hj11_lt_j21 hk_pos
  obtain ⟨t₀, ht₀_mem, ht₀_neg⟩ :=
    Filter.Eventually.exists (Filter.inter_mem (Ioo_mem_nhdsGT hlt_b)
      ((tendsto_lambMatchingGap_nhdsGT hlam).eventually (eventually_lt_atBot 0)))
  change lambMatchingGap lam t₀ < 0 at ht₀_neg
  have hb_val : 0 < lambMatchingGap lam b := by
    have hkb : k * b = j21 := mul_div_cancel₀ _ hk_pos.ne'
    rw [lambMatchingGap_def, hkb, besselJ_two_j21, mul_zero, zero_div, mul_zero, add_zero]
    exact div_pos (mul_pos hb_pos (Real.besselK_pos 2 hb_pos)) (Real.besselK_pos 1 hb_pos)
  have hcont : ContinuousOn (lambMatchingGap lam) (Icc t₀ b) := by
    have hsub : Icc t₀ b ⊆ Ioc (j11 / k) b := fun t ht ↦ ⟨ht₀_mem.1.trans_le ht.1, ht.2⟩
    refine ContinuousOn.add ?_ (ContinuousOn.const_mul ?_ _)
    · refine ((continuousOn_id.mul ((Real.contDiffOn_besselK_Ioi 2).continuousOn.mono
        fun t ht ↦ (div_pos hj11_pos hk_pos).trans (hsub ht).1)).div
        ((Real.contDiffOn_besselK_Ioi 1).continuousOn.mono
          fun t ht ↦ (div_pos hj11_pos hk_pos).trans (hsub ht).1)) fun t ht ↦
        (Real.besselK_pos 1 ((div_pos hj11_pos hk_pos).trans (hsub ht).1)).ne'
    · refine ((continuousOn_const.mul continuousOn_id).mul
        (continuous_besselJ_two.comp
          (continuous_const.mul continuous_id)).continuousOn).div
        (continuous_besselJ_one.comp
          (continuous_const.mul continuous_id)).continuousOn fun t ht ↦ ?_
      have hkt1 : j11 < k * t := (div_lt_iff₀' hk_pos).mp (hsub ht).1
      have hkt2 : k * t < j12 := ((le_div_iff₀' hk_pos).mp (hsub ht).2).trans_lt hj21_lt_j12
      exact (besselJ_one_neg_of_mem_Ioo hkt1 hkt2).ne
  obtain ⟨a, ha_icc, ha_eq⟩ := intermediate_value_Icc ht₀_mem.2.le hcont ⟨ht₀_neg.le, hb_val.le⟩
  have ha_ne_t₀ : a ≠ t₀ := fun h ↦ by linarith [h ▸ ha_eq]
  have ha_ne_b : a ≠ b := fun h ↦ by linarith [h ▸ ha_eq]
  have ha_ioo : a ∈ Ioo (j11 / k) b :=
    ⟨ht₀_mem.1.trans_le ha_icc.1, lt_of_le_of_ne ha_icc.2 ha_ne_b⟩
  have ha_pos : 0 < a := (div_pos hj11_pos hk_pos).trans ha_ioo.1
  have ha_J1_ne : Real.besselJ 1 (k * a) ≠ 0 := by
    have hkt1 : j11 < k * a := (div_lt_iff₀' hk_pos).mp ha_ioo.1
    have hkt2 : k * a < j12 := ((lt_div_iff₀' hk_pos).mp ha_ioo.2).trans hj21_lt_j12
    exact (besselJ_one_neg_of_mem_Ioo hkt1 hkt2).ne
  refine ⟨a, ⟨ha_ioo, ?_⟩, fun y ⟨hy_ioo, hy_eq⟩ ↦ ?_⟩
  · have hgap := lambMatchingLHS_sub_eq_neg_lambMatchingGap hlam ha_pos ha_J1_ne
    linarith
  · have hy_pos : 0 < y := (div_pos hj11_pos hk_pos).trans hy_ioo.1
    have hy_J1_ne : Real.besselJ 1 (k * y) ≠ 0 := by
      have hkt1 : j11 < k * y := (div_lt_iff₀' hk_pos).mp hy_ioo.1
      have hkt2 : k * y < j12 := ((lt_div_iff₀' hk_pos).mp hy_ioo.2).trans hj21_lt_j12
      exact (besselJ_one_neg_of_mem_Ioo hkt1 hkt2).ne
    have hy_gap : lambMatchingGap lam y = 0 := by
      have hgap := lambMatchingLHS_sub_eq_neg_lambMatchingGap hlam hy_pos hy_J1_ne
      linarith
    exact (strictMonoOn_lambMatchingGap hlam).injOn ⟨hy_ioo.1, hy_ioo.2.le⟩
      ⟨ha_ioo.1, ha_ioo.2.le⟩ (hy_gap.trans ha_eq.symm)

/-- The canonical QGSW Lamb dipole radius `a(λ)` for `1 < λ`, defined as the unique solution to
`lambMatchingLHS lam a = lam / (lam - 1)` in `(j_{1,1}/√(λ - 1), j_{2,1}/√(λ - 1))` (and `0` for
`λ ≤ 1`). -/
def lambRadius (lam : ℝ) : ℝ :=
  if h : 1 < lam then Classical.choose (existsUnique_lambRadius h).exists else 0

/-- Unfolds `Papers.«arxiv-2206.02174».lambRadius`. -/
lemma lambRadius_def (lam : ℝ) :
    lambRadius lam =
      if h : 1 < lam then Classical.choose (existsUnique_lambRadius h).exists else 0 := rfl

/-- For `1 < λ`, `lambRadius lam ∈ (j_{1,1}/√(λ - 1), j_{2,1}/√(λ - 1))`. -/
theorem lambRadius_mem_Ioo {lam : ℝ} (hlam : 1 < lam) :
    lambRadius lam ∈ Ioo (Real.besselJNatZero 1 1 / Real.sqrt (lam - 1))
      (Real.besselJNatZero 2 1 / Real.sqrt (lam - 1)) := by
  simp only [lambRadius_def, hlam, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_lambRadius hlam).exists).1

/-- For `1 < λ`, `0 < lambRadius lam`. -/
theorem lambRadius_pos {lam : ℝ} (hlam : 1 < lam) : 0 < lambRadius lam := by
  have hk_pos : 0 < Real.sqrt (lam - 1) := Real.sqrt_pos.mpr (by linarith)
  exact (div_pos (Real.besselJNatZero_pos 1 le_rfl) hk_pos).trans (lambRadius_mem_Ioo hlam).1

/-- For `1 < λ`, `Real.besselJ 1 (√(λ - 1) * lambRadius lam) < 0`. -/
theorem besselJ_one_lambRadius_neg {lam : ℝ} (hlam : 1 < lam) :
    Real.besselJ 1 (Real.sqrt (lam - 1) * lambRadius lam) < 0 := by
  have hk_pos : 0 < Real.sqrt (lam - 1) := Real.sqrt_pos.mpr (by linarith)
  have hmem := lambRadius_mem_Ioo hlam
  have h1 : Real.besselJNatZero 1 1 < Real.sqrt (lam - 1) * lambRadius lam :=
    (div_lt_iff₀' hk_pos).mp hmem.1
  have h2 : Real.sqrt (lam - 1) * lambRadius lam < Real.besselJNatZero 1 2 :=
    ((lt_div_iff₀' hk_pos).mp hmem.2).trans
      (Real.besselJNatZero_lt_succ_order_lt_succ 1 le_rfl).2
  exact besselJ_one_neg_of_mem_Ioo h1 h2

/-- For `1 < λ`, `Real.besselJ 1 (√(λ - 1) * lambRadius lam) ≠ 0`. -/
theorem besselJ_one_lambRadius_ne_zero {lam : ℝ} (hlam : 1 < lam) :
    Real.besselJ 1 (Real.sqrt (lam - 1) * lambRadius lam) ≠ 0 :=
  (besselJ_one_lambRadius_neg hlam).ne

/-- For `1 < λ`, `lambRadius lam` satisfies the matching identity
`lambMatchingLHS lam (lambRadius lam) = lam / (lam - 1)`. -/
theorem lambMatchingLHS_lambRadius {lam : ℝ} (hlam : 1 < lam) :
    lambMatchingLHS lam (lambRadius lam) = lam / (lam - 1) := by
  simp only [lambRadius_def, hlam, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_lambRadius hlam).exists).2

/-- For `1 < λ`, `lambMatchingGap lam (lambRadius lam) = 0`. -/
theorem lambMatchingGap_lambRadius {lam : ℝ} (hlam : 1 < lam) :
    lambMatchingGap lam (lambRadius lam) = 0 := by
  have h := lambMatchingLHS_sub_eq_neg_lambMatchingGap hlam (lambRadius_pos hlam)
    (besselJ_one_lambRadius_ne_zero hlam)
  linarith [lambMatchingLHS_lambRadius hlam]

/-- Critical point of `lambW lam`: `deriv (lambW lam) (lambRadius lam) = 0`. -/
theorem deriv_lambW_lambRadius {lam : ℝ} (hlam : 1 < lam) :
    deriv (lambW lam) (lambRadius lam) = 0 := by
  rw [deriv_lambW_eq_matching_sub_div hlam (lambRadius_pos hlam)
    (besselJ_one_lambRadius_ne_zero hlam), lambMatchingLHS_lambRadius hlam, sub_self, zero_div]

/-- Uniqueness characterization inside `(j_{1,1}/√(λ - 1), j_{2,1}/√(λ - 1))`: any solution in
that interval equals `lambRadius lam`. -/
theorem lambRadius_eq_of_mem_Ioo {lam a : ℝ} (hlam : 1 < lam)
    (ha_mem : a ∈ Ioo (Real.besselJNatZero 1 1 / Real.sqrt (lam - 1))
      (Real.besselJNatZero 2 1 / Real.sqrt (lam - 1)))
    (ha_eq : lambMatchingLHS lam a = lam / (lam - 1)) :
    a = lambRadius lam :=
  (existsUnique_lambRadius hlam).unique ⟨ha_mem, ha_eq⟩
    ⟨lambRadius_mem_Ioo hlam, lambMatchingLHS_lambRadius hlam⟩

/-- On `(0, j_{1,1}/√(λ - 1))`, `deriv (lambW lam) t < 0` and
`lambMatchingLHS lam t ≠ lam / (lam - 1)`. -/
theorem deriv_lambW_neg_of_lt {lam t : ℝ} (hlam : 1 < lam) (ht0 : 0 < t)
    (ht1 : t < Real.besselJNatZero 1 1 / Real.sqrt (lam - 1)) :
    deriv (lambW lam) t < 0 ∧ lambMatchingLHS lam t ≠ lam / (lam - 1) := by
  set k := Real.sqrt (lam - 1)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by linarith)
  have hkt0 : 0 < k * t := mul_pos hk_pos ht0
  have hkt1 : k * t < Real.besselJNatZero 1 1 := (lt_div_iff₀' hk_pos).mp ht1
  have hkt2 : k * t < Real.besselJNatZero 2 1 :=
    hkt1.trans (Real.besselJNatZero_lt_succ_order_lt_succ 1 le_rfl).1
  have hJ1 : 0 < Real.besselJ 1 (k * t) := besselJ_one_pos_of_lt hkt0 hkt1
  have hJ2 : 0 < Real.besselJ 2 (k * t) := besselJ_two_pos_of_lt hkt0 hkt2
  have hK1 : 0 < Real.besselK 1 t := Real.besselK_pos 1 ht0
  have hK2 : 0 < Real.besselK 2 t := Real.besselK_pos 2 ht0
  have hpos_sum : 0 < Real.besselK 2 t / Real.besselK 1 t +
      k⁻¹ * Real.besselJ 2 (k * t) / Real.besselJ 1 (k * t) := by positivity
  have hd : deriv (lambW lam) t < 0 := by
    rw [(hasDerivAt_lambW hlam ht0 hJ1.ne').deriv]
    exact neg_lt_zero.mpr hpos_sum
  refine ⟨hd, fun heq ↦ ?_⟩
  have hderiv_zero : deriv (lambW lam) t = 0 := by
    rw [deriv_lambW_eq_matching_sub_div hlam ht0 hJ1.ne', heq, sub_self, zero_div]
  exact hd.ne hderiv_zero

/-- On `[j_{2,1}/√(λ - 1), j_{1,2}/√(λ - 1))`, `lambMatchingLHS lam t ≠ lam / (lam - 1)`. -/
theorem lambMatchingLHS_ne_of_mem_Ico {lam t : ℝ} (hlam : 1 < lam)
    (ht1 : Real.besselJNatZero 2 1 / Real.sqrt (lam - 1) ≤ t)
    (ht2 : t < Real.besselJNatZero 1 2 / Real.sqrt (lam - 1)) :
    lambMatchingLHS lam t ≠ lam / (lam - 1) := by
  set k := Real.sqrt (lam - 1)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by linarith)
  have ht0 : 0 < t := (div_pos (Real.besselJNatZero_pos 2 le_rfl) hk_pos).trans_le ht1
  have h12 : Real.besselJNatZero 1 1 < Real.besselJNatZero 2 1 :=
    (Real.besselJNatZero_lt_succ_order_lt_succ 1 le_rfl).1
  have hkt_ge : Real.besselJNatZero 2 1 ≤ k * t := (div_le_iff₀' hk_pos).mp ht1
  have hkt1 : Real.besselJNatZero 1 1 < k * t := h12.trans_le hkt_ge
  have hkt2 : k * t < Real.besselJNatZero 1 2 := (lt_div_iff₀' hk_pos).mp ht2
  have hkt_lt : k * t < Real.besselJNatZero 2 2 :=
    hkt2.trans (Real.besselJNatZero_lt_succ_order_lt_succ 1 (by norm_num : 1 ≤ 2)).1
  have hJ1 : Real.besselJ 1 (k * t) < 0 := besselJ_one_neg_of_mem_Ioo hkt1 hkt2
  have hJ2 : Real.besselJ 2 (k * t) ≤ 0 := besselJ_two_nonpos_of_mem_Ico hkt_ge hkt_lt
  have hK1 : 0 < Real.besselK 1 t := Real.besselK_pos 1 ht0
  have hK2 : 0 < Real.besselK 2 t := Real.besselK_pos 2 ht0
  have hJ_nn : 0 ≤ (lam - 1)⁻¹ * (k * t * Real.besselJ 2 (k * t) / Real.besselJ 1 (k * t)) := by
    have hinv : 0 < (lam - 1)⁻¹ := inv_pos.mpr (by linarith)
    have hnum : k * t * Real.besselJ 2 (k * t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hk_pos ht0).le hJ2
    exact mul_nonneg hinv.le (div_nonneg_of_nonpos hnum hJ1.le)
  have hgap_pos : 0 < lambMatchingGap lam t := by
    rw [lambMatchingGap_def]
    have hK_pos : 0 < t * Real.besselK 2 t / Real.besselK 1 t := by positivity
    linarith
  intro heq
  have hgap := lambMatchingLHS_sub_eq_neg_lambMatchingGap hlam ht0 hJ1.ne
  linarith

/-- For `1 < λ`, `lambRadius lam` is the least positive solution of
`lambMatchingLHS lam t = lam / (lam - 1)` in `{t > 0 | Real.besselJ 1 (√(λ - 1) * t) ≠ 0}`. -/
theorem lambRadius_isLeast_pos_root {lam : ℝ} (hlam : 1 < lam) :
    IsLeast {t : ℝ | 0 < t ∧ Real.besselJ 1 (Real.sqrt (lam - 1) * t) ≠ 0 ∧
      lambMatchingLHS lam t = lam / (lam - 1)} (lambRadius lam) := by
  refine ⟨⟨lambRadius_pos hlam, besselJ_one_lambRadius_ne_zero hlam,
    lambMatchingLHS_lambRadius hlam⟩, fun t ⟨ht0, htJ, hteq⟩ ↦ ?_⟩
  set k := Real.sqrt (lam - 1)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by linarith)
  rcases lt_trichotomy t (Real.besselJNatZero 1 1 / k) with hlt | heq | hgt
  · exact absurd hteq (deriv_lambW_neg_of_lt hlam ht0 hlt).2
  · exfalso
    apply htJ
    rw [heq, mul_div_cancel₀ _ hk_pos.ne']
    simpa using Real.besselJ_besselJNatZero 1 le_rfl
  · by_contra! hta
    have hmem := lambRadius_mem_Ioo hlam
    have ht_mem : t ∈ Ioc (Real.besselJNatZero 1 1 / k) (Real.besselJNatZero 2 1 / k) :=
      ⟨hgt, hta.le.trans hmem.2.le⟩
    have ha_mem : lambRadius lam ∈
        Ioc (Real.besselJNatZero 1 1 / k) (Real.besselJNatZero 2 1 / k) :=
      ⟨hmem.1, hmem.2.le⟩
    have ht_gap : lambMatchingGap lam t = 0 := by
      have hgap := lambMatchingLHS_sub_eq_neg_lambMatchingGap hlam ht0 htJ
      linarith
    have ha_gap := lambMatchingGap_lambRadius hlam
    have hlt := strictMonoOn_lambMatchingGap hlam ht_mem ha_mem hta
    linarith

/-! ### 1D `K₁` decay, piecewise-`C²` gluing, and radial ODE uniqueness helpers -/

/-- Decay at infinity: `Real.besselK 1 r → 0` as `r → ∞`. -/
theorem tendsto_besselK_one_atTop : Tendsto (Real.besselK 1) atTop (𝓝 0) := by
  have hlim : Tendsto (fun r : ℝ ↦ Real.sqrt (2 * Real.pi) * Real.exp (1 / 2) * Real.exp (-r))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.sqrt (2 * Real.pi) * Real.exp (1 / 2))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  rw [Real.norm_eq_abs, abs_of_pos (Real.besselK_pos 1 hr0)]
  have h := Real.besselK_le_sqrt_two_mul_pi_div_mul_exp 1 hr0
  have hs : Real.sqrt (2 * Real.pi / r) ≤ Real.sqrt (2 * Real.pi) :=
    Real.sqrt_le_sqrt (div_le_self (by positivity) hr1)
  have he : Real.exp (-r + 1 ^ 2 / (2 * r)) ≤ Real.exp (1 / 2) * Real.exp (-r) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : 1 ^ 2 / (2 * r) ≤ 1 / 2 := by
      rw [one_pow, div_le_div_iff₀ (by positivity) two_pos]; linarith
    linarith
  calc Real.besselK 1 r
      ≤ Real.sqrt (2 * Real.pi / r) * Real.exp (-r + 1 ^ 2 / (2 * r)) := h
    _ ≤ Real.sqrt (2 * Real.pi) * (Real.exp (1 / 2) * Real.exp (-r)) :=
        mul_le_mul hs he (Real.exp_pos _).le (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 * Real.pi) * Real.exp (1 / 2) * Real.exp (-r) := by ring

/-- Piecewise-`C²` gluing across `r = a > 0` when value, first derivative, and second derivative
agree at `a`. -/
theorem contDiffOn_piecewise_two {a : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiffOn ℝ 2 f₁ (Ioi 0)) (hf₂ : ContDiffOn ℝ 2 f₂ (Ioi 0)) (ha : 0 < a)
    (h0 : f₁ a = f₂ a) (h1 : deriv f₁ a = deriv f₂ a)
    (h2 : deriv (deriv f₁) a = deriv (deriv f₂) a) :
    ContDiffOn ℝ 2 (fun r ↦ if r ≤ a then f₁ r else f₂ r) (Ioi 0) := by
  let g₀ : ℝ → ℝ := fun r ↦ if r ≤ a then f₁ r else f₂ r
  let g₁ : ℝ → ℝ := fun r ↦ if r ≤ a then deriv f₁ r else deriv f₂ r
  let g₂ : ℝ → ℝ := fun r ↦ if r ≤ a then deriv (deriv f₁) r else deriv (deriv f₂) r
  have hf₁_d1 : ∀ r > 0, HasDerivAt f₁ (deriv f₁ r) r := fun r hr ↦
    ((hf₁.contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt (by norm_num)).hasDerivAt
  have hf₂_d1 : ∀ r > 0, HasDerivAt f₂ (deriv f₂ r) r := fun r hr ↦
    ((hf₂.contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt (by norm_num)).hasDerivAt
  have hf₁_d2 : ∀ r > 0, HasDerivAt (deriv f₁) (deriv (deriv f₁) r) r := fun r hr ↦
    (((hf₁.contDiffAt (isOpen_Ioi.mem_nhds hr)).derivWithin (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasDerivAt
  have hf₂_d2 : ∀ r > 0, HasDerivAt (deriv f₂) (deriv (deriv f₂) r) r := fun r hr ↦
    (((hf₂.contDiffAt (isOpen_Ioi.mem_nhds hr)).derivWithin (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasDerivAt
  have hf₁_c2 : ∀ r > 0, ContinuousAt (deriv (deriv f₁)) r := fun r hr ↦
    (((hf₁.contDiffAt (isOpen_Ioi.mem_nhds hr)).derivWithin (m := 1) (by norm_num)).derivWithin
      (m := 0) (by norm_num)).continuousAt
  have hf₂_c2 : ∀ r > 0, ContinuousAt (deriv (deriv f₂)) r := fun r hr ↦
    (((hf₂.contDiffAt (isOpen_Ioi.mem_nhds hr)).derivWithin (m := 1) (by norm_num)).derivWithin
      (m := 0) (by norm_num)).continuousAt
  have hg₂_cont : ContinuousOn g₂ (Ioi 0) := by
    intro r (hr : 0 < r)
    rcases lt_trichotomy r a with hlt | h_eq | hgt
    · have hev : deriv (deriv f₁) =ᶠ[𝓝 r] g₂ := by
        filter_upwards [Iio_mem_nhds hlt] with x (hx : x < a)
        simp only [g₂, hx.le, ↓reduceIte]
      exact ((hf₁_c2 r hr).congr hev).continuousWithinAt
    · rw [h_eq]
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, ← nhdsLE_sup_nhdsGE a, tendsto_sup]
      refine ⟨?_, ?_⟩
      · have hev : deriv (deriv f₁) =ᶠ[𝓝[≤] a] g₂ := by
          filter_upwards [self_mem_nhdsWithin] with x (hx : x ≤ a)
          simp only [g₂, hx, ↓reduceIte]
        simpa [g₂] using ((hf₁_c2 a ha).tendsto.mono_left nhdsWithin_le_nhds).congr' hev
      · have hev : deriv (deriv f₂) =ᶠ[𝓝[≥] a] g₂ := by
          filter_upwards [self_mem_nhdsWithin] with x (hx : a ≤ x)
          rcases hx.eq_or_lt with rfl | hlt
          · simp [g₂, h2]
          · simp only [g₂, hlt.not_ge, ↓reduceIte]
        simpa [g₂, h2] using ((hf₂_c2 a ha).tendsto.mono_left nhdsWithin_le_nhds).congr' hev
    · have hev : deriv (deriv f₂) =ᶠ[𝓝 r] g₂ := by
        filter_upwards [Ioi_mem_nhds hgt] with x (hx : a < x)
        simp only [g₂, hx.not_ge, ↓reduceIte]
      exact ((hf₂_c2 r hr).congr hev).continuousWithinAt
  have hg₁_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt g₁ (g₂ r) r := by
    intro r (hr : 0 < r)
    rcases lt_trichotomy r a with hlt | h_eq | hgt
    · have hev : g₁ =ᶠ[𝓝 r] deriv f₁ := by
        filter_upwards [Iio_mem_nhds hlt] with x (hx : x < a)
        simp only [g₁, hx.le, ↓reduceIte]
      simpa [g₂, hlt.le] using (hf₁_d2 r hr).congr_of_eventuallyEq hev
    · rw [h_eq, hasDerivAt_iff_tendsto_slope, ← nhdsLT_sup_nhdsGT a, tendsto_sup]
      refine ⟨?_, ?_⟩
      · have hev : slope (deriv f₁) a =ᶠ[𝓝[<] a] slope g₁ a := by
          filter_upwards [self_mem_nhdsWithin] with x (hx : x < a)
          simp only [slope_def_field, g₁, hx.le, le_rfl, ↓reduceIte]
        simpa [g₂] using ((hasDerivAt_iff_tendsto_slope_left_right.mp (hf₁_d2 a ha)).1).congr' hev
      · have hev : slope (deriv f₂) a =ᶠ[𝓝[>] a] slope g₁ a := by
          filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
          simp only [slope_def_field, g₁, hx.not_ge, le_rfl, ↓reduceIte, h1]
        simpa [g₂, h2] using
          ((hasDerivAt_iff_tendsto_slope_left_right.mp (hf₂_d2 a ha)).2).congr' hev
    · have hev : g₁ =ᶠ[𝓝 r] deriv f₂ := by
        filter_upwards [Ioi_mem_nhds hgt] with x (hx : a < x)
        simp only [g₁, hx.not_ge, ↓reduceIte]
      simpa [g₂, hgt.not_ge] using (hf₂_d2 r hr).congr_of_eventuallyEq hev
  have hg₀_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt g₀ (g₁ r) r := by
    intro r (hr : 0 < r)
    rcases lt_trichotomy r a with hlt | h_eq | hgt
    · have hev : g₀ =ᶠ[𝓝 r] f₁ := by
        filter_upwards [Iio_mem_nhds hlt] with x (hx : x < a)
        simp only [g₀, hx.le, ↓reduceIte]
      simpa [g₁, hlt.le] using (hf₁_d1 r hr).congr_of_eventuallyEq hev
    · rw [h_eq, hasDerivAt_iff_tendsto_slope, ← nhdsLT_sup_nhdsGT a, tendsto_sup]
      refine ⟨?_, ?_⟩
      · have hev : slope f₁ a =ᶠ[𝓝[<] a] slope g₀ a := by
          filter_upwards [self_mem_nhdsWithin] with x (hx : x < a)
          simp only [slope_def_field, g₀, hx.le, le_rfl, ↓reduceIte]
        simpa [g₁] using ((hasDerivAt_iff_tendsto_slope_left_right.mp (hf₁_d1 a ha)).1).congr' hev
      · have hev : slope f₂ a =ᶠ[𝓝[>] a] slope g₀ a := by
          filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
          simp only [slope_def_field, g₀, hx.not_ge, le_rfl, ↓reduceIte, h0]
        simpa [g₁, h1] using
          ((hasDerivAt_iff_tendsto_slope_left_right.mp (hf₂_d1 a ha)).2).congr' hev
    · have hev : g₀ =ᶠ[𝓝 r] f₂ := by
        filter_upwards [Ioi_mem_nhds hgt] with x (hx : a < x)
        simp only [g₀, hx.not_ge, ↓reduceIte]
      simpa [g₁, hgt.not_ge] using (hf₂_d1 r hr).congr_of_eventuallyEq hev
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
  have hg₁_cd : ContDiffOn ℝ 1 g₁ (Ioi 0) := fun r (hr : 0 < r) ↦
    (contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fun x ↦ L (g₂ x),
      ⟨Ioi 0, isOpen_Ioi.mem_nhds hr, fun x hx ↦ (hg₁_deriv x hx).hasFDerivAt⟩,
      L.contDiff.contDiffAt.comp r (contDiffAt_zero.mpr ⟨Ioi 0, isOpen_Ioi.mem_nhds hr,
        hg₂_cont⟩)⟩).contDiffWithinAt
  intro r (hr : 0 < r)
  refine (contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fun x ↦ L (g₁ x),
    ⟨Ioi 0, isOpen_Ioi.mem_nhds hr, fun x hx ↦ (hg₀_deriv x hx).hasFDerivAt⟩,
    L.contDiff.contDiffAt.comp r (hg₁_cd.contDiffAt (isOpen_Ioi.mem_nhds hr))⟩).contDiffWithinAt

/-- Interior Bessel ODE energy uniqueness: if `h(r₁) = h'(r₁) = 0` for `0 < r₁ ≤ b < a` and
`r² h'' + r h' + ((λ - 1) r² - 1) h = 0` on `[r₁, b)`, then `h = 0` on `[r₁, b)`. -/
theorem ode_zero_of_init_zero_Ico {h : ℝ → ℝ} {lam r₁ b a : ℝ} (hr₁ : 0 < r₁)
    (hr₁b : r₁ ≤ b) (hba : b < a) (hcd : ContDiffOn ℝ 2 h (Ioo 0 a))
    (hode : ∀ r ∈ Ico r₁ b, r ^ 2 * deriv (deriv h) r + r * deriv h r +
      ((lam - 1) * r ^ 2 - 1) * h r = 0)
    (hz0 : h r₁ = 0) (hz1 : deriv h r₁ = 0) :
    ∀ r ∈ Ico r₁ b, h r = 0 := by
  let E : ℝ → ℝ := fun r ↦ h r ^ 2 + deriv h r ^ 2
  set C : ℝ := |lam - 2| + 1 / r₁ ^ 2 + 1
  have hC : 0 < C := by positivity
  let F : ℝ → ℝ := fun r ↦ Real.exp (-C * r) * E r
  have hF_deriv : ∀ r ∈ Ico r₁ b, HasDerivAt F
      (Real.exp (-C * r) * (-2 * deriv h r ^ 2 / r +
        2 * (2 - lam + 1 / r ^ 2) * h r * deriv h r - C * E r)) r := fun r hr ↦ by
    have hr_pos : 0 < r := hr₁.trans_le hr.1
    have hcd_r := hcd.contDiffAt (isOpen_Ioo.mem_nhds ⟨hr_pos, hr.2.trans hba⟩)
    have hd1 : HasDerivAt h (deriv h r) r := (hcd_r.differentiableAt (by norm_num)).hasDerivAt
    have hd2 : HasDerivAt (deriv h) (deriv (deriv h) r) r :=
      ((hcd_r.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
    have hE : HasDerivAt E (-2 * deriv h r ^ 2 / r +
        2 * (2 - lam + 1 / r ^ 2) * h r * deriv h r) r := by
      refine ((hd1.pow 2).add (hd2.pow 2)).congr_deriv ?_
      have ho := hode r hr
      field_simp [hr_pos.ne']
      linear_combination 2 * deriv h r * ho
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-C * y)) (-C * Real.exp (-C * r)) r :=
      (((hasDerivAt_id' r).const_mul (-C)).exp).congr_deriv (by ring)
    exact (hexp.mul hE).congr_deriv (by dsimp only [E]; ring)
  have hcont : ContinuousOn F (Icc r₁ b) := by
    have hsub : Icc r₁ b ⊆ Ioo 0 a := fun r hr ↦ ⟨hr₁.trans_le hr.1, hr.2.trans_lt hba⟩
    refine (Continuous.continuousOn (by fun_prop)).mul (((hcd.continuousOn.mono hsub).pow 2).add
      (((hcd.continuousOn_derivWithin (uniqueDiffOn_Ioo 0 a) (by norm_num)).congr
        fun r hr ↦ (derivWithin_of_isOpen isOpen_Ioo hr).symm).mono hsub |>.pow 2))
  have hanti : AntitoneOn F (Icc r₁ b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc r₁ b) hcont ?_ fun r hr ↦ ?_
    · rw [interior_Icc]
      intro r hr
      exact (hF_deriv r (Ioo_subset_Ico_self hr)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hr
      have hr_pos : 0 < r := hr₁.trans hr.1
      rw [(hF_deriv r (Ioo_subset_Ico_self hr)).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      have h1 : -2 * deriv h r ^ 2 / r ≤ 0 := by
        rw [neg_mul, neg_div]
        exact neg_nonpos.mpr (by positivity)
      have h_abs : |2 - lam + 1 / r ^ 2| ≤ C := by
        have hinv : 1 / r ^ 2 ≤ 1 / r₁ ^ 2 := div_le_div_of_nonneg_left zero_le_one
          (sq_pos_of_pos hr₁) (sq_le_sq' (by linarith) hr.1.le)
        calc |2 - lam + 1 / r ^ 2| ≤ |2 - lam| + |1 / r ^ 2| := abs_add_le _ _
          _ = |lam - 2| + 1 / r ^ 2 := by
              rw [abs_sub_comm 2 lam, abs_of_nonneg (by positivity : 0 ≤ 1 / r ^ 2)]
          _ ≤ C := by dsimp [C]; linarith
      have h_xy : 2 * |h r| * |deriv h r| ≤ E r := by
        dsimp [E]; nlinarith [sq_nonneg (|h r| - |deriv h r|), sq_abs (h r), sq_abs (deriv h r)]
      have h2 : 2 * (2 - lam + 1 / r ^ 2) * h r * deriv h r ≤ C * E r := by
        calc 2 * (2 - lam + 1 / r ^ 2) * h r * deriv h r
            ≤ |2 - lam + 1 / r ^ 2| * (2 * |h r| * |deriv h r|) := by
              have hle := le_abs_self (2 * (2 - lam + 1 / r ^ 2) * h r * deriv h r)
              simpa [abs_mul, mul_assoc, mul_left_comm, mul_comm] using hle
          _ ≤ C * E r := mul_le_mul h_abs h_xy (by positivity) hC.le
      linarith
  intro r hr
  have hle : F r ≤ F r₁ := hanti (left_mem_Icc.mpr hr₁b) (Ico_subset_Icc_self hr) hr.1
  have hFr₁ : F r₁ = 0 := by simp [F, E, hz0, hz1]
  rw [hFr₁] at hle
  have hEr : E r ≤ 0 := nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
  nlinarith [sq_nonneg (h r), sq_nonneg (deriv h r)]

/-- Exterior modified Bessel ODE uniqueness via 1D maximum principle on `[a, ∞)`:
if `η(a) = 0`, `r² η'' + r η' - (r² + 1) η = W r³` on `(a, ∞)`, and `η(r) + W r → 0` as `r → ∞`,
then `η(r) + W r = (W a / K₁(a)) K₁(r)` for all `r ≥ a`. -/
theorem exterior_besselK_uniqueness {a W : ℝ} {η : ℝ → ℝ} (ha : 0 < a)
    (hcd1 : ContDiffOn ℝ 1 η (Ioi 0)) (hcd2 : ContDiffOn ℝ 2 η (Ioi a))
    (hode : ∀ r ∈ Ioi a, r ^ 2 * deriv (deriv η) r + r * deriv η r -
      (r ^ 2 + 1) * η r - W * r ^ 3 = 0)
    (ha0 : η a = 0) (htend : Tendsto (fun r ↦ η r + W * r) atTop (𝓝 0)) :
    ∀ r ≥ a, η r + W * r = (W * a / Real.besselK 1 a) * Real.besselK 1 r := by
  have hKa : Real.besselK 1 a ≠ 0 := (Real.besselK_pos 1 ha).ne'
  let q : ℝ → ℝ := fun r ↦ η r + W * r - (W * a / Real.besselK 1 a) * Real.besselK 1 r
  have hqa : q a = 0 := by dsimp only [q]; rw [ha0, zero_add, div_mul_cancel₀ _ hKa, sub_self]
  have hqtend : Tendsto q atTop (𝓝 0) := by
    simpa [q] using htend.sub (tendsto_besselK_one_atTop.const_mul _)
  have hq_cont : ContinuousOn q (Ioi 0) :=
    (hcd1.continuousOn.add (continuous_const.mul continuous_id).continuousOn).sub
      (continuousOn_const.mul (Real.contDiffOn_besselK_Ioi 1).continuousOn)
  have hq_ode : ∀ r > a, r ^ 2 * deriv (deriv q) r + r * deriv q r - (r ^ 2 + 1) * q r = 0 := by
    intro r (hr : a < r)
    have hr0 : 0 < r := ha.trans hr
    have hη_at : ContDiffAt ℝ 2 η r := hcd2.contDiffAt (isOpen_Ioi.mem_nhds hr)
    have hK_at : ContDiffAt ℝ 2 (Real.besselK 1) r :=
      ((Real.contDiffOn_besselK_Ioi 1).contDiffAt (isOpen_Ioi.mem_nhds hr0)).of_le (by norm_num)
    have hq_d1 : ∀ s ∈ Ioi a, HasDerivAt q
        (deriv η s + W - (W * a / Real.besselK 1 a) * deriv (Real.besselK 1) s) s := by
      intro s (hs : a < s)
      have hηs := ((hcd2.contDiffAt (isOpen_Ioi.mem_nhds hs)).differentiableAt
        (by norm_num)).hasDerivAt
      have hKs := (Real.hasDerivAt_besselK 1 (ha.trans hs)).differentiableAt.hasDerivAt
      exact (hηs.add (by simpa using (hasDerivAt_id' s).const_mul W)).sub (hKs.const_mul _)
    have hq_d1_ev : deriv q =ᶠ[𝓝 r] fun s ↦
        deriv η s + W - (W * a / Real.besselK 1 a) * deriv (Real.besselK 1) s := by
      filter_upwards [Ioi_mem_nhds hr] with s hs; exact (hq_d1 s hs).deriv
    have hη_d2 : HasDerivAt (deriv η) (deriv (deriv η) r) r :=
      ((hη_at.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
    have hK_d2 : HasDerivAt (deriv (Real.besselK 1)) (deriv (deriv (Real.besselK 1)) r) r :=
      ((hK_at.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
    have hq_d2 : deriv (deriv q) r =
        deriv (deriv η) r - (W * a / Real.besselK 1 a) * deriv (deriv (Real.besselK 1)) r :=
      (((hη_d2.add_const W).sub (hK_d2.const_mul _)).congr_of_eventuallyEq hq_d1_ev).deriv
    rw [hq_d2, (hq_d1 r hr).deriv]
    have hoK := Real.sq_mul_deriv_deriv_besselK_sub 1 hr0
    simp only [one_pow] at hoK
    dsimp only [q]
    linear_combination hode r hr - (W * a / Real.besselK 1 a) * hoK
  have hno_pos : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ioi 0) →
      (∀ r > a, ContDiffAt ℝ 2 g r) → g a = 0 → Tendsto g atTop (𝓝 0) →
      (∀ r > a, r ^ 2 * deriv (deriv g) r + r * deriv g r - (r ^ 2 + 1) * g r = 0) →
      ∀ r ≥ a, g r ≤ 0 := by
    intro g hg_cont hg_cd hga hgtend hg_ode r hr
    rcases hr.eq_or_lt with rfl | hgt
    · exact hga.le
    · by_contra! hg_pos
      obtain ⟨R₀, hR₀⟩ :=
        eventually_atTop.mp (hgtend.eventually (Iio_mem_nhds (half_pos hg_pos)))
      set R := max R₀ (r + 1)
      have hrR : r < R := by dsimp [R]; linarith [le_max_right R₀ (r + 1)]
      have hR_lt : g R < g r := (hR₀ R (le_max_left _ _)).trans (by linarith)
      obtain ⟨c, hc_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn ⟨r, hgt.le, hrR.le⟩
        (hg_cont.mono fun x hx ↦ ha.trans_le hx.1)
      have hcr : g r ≤ g c := hc_max ⟨hgt.le, hrR.le⟩
      have hc_ioo : c ∈ Ioo a R := ⟨lt_of_le_of_ne hc_mem.1 (fun h ↦ by linarith [h ▸ hcr, hga]),
        lt_of_le_of_ne hc_mem.2 (fun h ↦ by linarith [h ▸ hcr, hR_lt])⟩
      have hloc_max : IsLocalMax g c := hc_max.isLocalMax (Icc_mem_nhds hc_ioo.1 hc_ioo.2)
      have hd2 : deriv (deriv g) c ≤ 0 :=
        TauCeti.deriv_deriv_nonpos_of_isLocalMax (hg_cd c hc_ioo.1).continuousAt hloc_max
      have ho := hg_ode c hc_ioo.1
      rw [hloc_max.deriv_eq_zero, mul_zero, add_zero] at ho
      have hlhs : c ^ 2 * deriv (deriv g) c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hd2
      have hrhs : 0 < (c ^ 2 + 1) * g c := mul_pos (by positivity) (hg_pos.trans_le hcr)
      linarith
  have hq_cd : ∀ r > a, ContDiffAt ℝ 2 q r := fun r hr ↦ by
    have hK_cd : ContDiffAt ℝ 2 (Real.besselK 1) r :=
      ((Real.contDiffOn_besselK_Ioi 1).contDiffAt (isOpen_Ioi.mem_nhds (ha.trans hr))).of_le
        (by norm_num)
    exact ((hcd2.contDiffAt (isOpen_Ioi.mem_nhds hr)).add
      (contDiff_const.mul contDiff_id).contDiffAt).sub (contDiffAt_const.mul hK_cd)
  have hle := hno_pos hq_cont hq_cd hqa hqtend hq_ode
  have hge := hno_pos hq_cont.neg (fun r hr ↦ (hq_cd r hr).neg) (by simp [hqa])
    (by convert hqtend.neg using 1; simp) (fun r hr ↦ by
      have heq1 : deriv (-q) = -deriv q := funext fun x ↦ deriv.neg
      have heq2 : deriv (deriv (-q)) r = -deriv (deriv q) r := by rw [heq1, deriv.neg]
      rw [heq2, heq1, Pi.neg_apply, Pi.neg_apply]
      linear_combination -(hq_ode r hr))
  intro r hr
  have hqr_ge : 0 ≤ q r := by simpa using hge r hr
  have hqr : q r = 0 := le_antisymm (hle r hr) hqr_ge
  dsimp only [q] at hqr; linarith

end Papers.arxiv_2206_02174

end

