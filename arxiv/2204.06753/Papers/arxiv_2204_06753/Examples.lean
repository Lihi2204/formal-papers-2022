module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuen-Wai Ng, Xiao Yao, "Rationality of
   meromorphic functions between real algebraic sets in the plane", arXiv:2204.06753,
   https://arxiv.org/abs/2204.06753, DOI: https://doi.org/10.1090/proc/16109. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06753.Defs
public import PaperLib.Analysis.Complex.AlgebraicSchwarzFunction.DavisPollak

import PaperLib.Analysis.Complex.PolynomialRootBounds
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import TauCeti.Analysis.Polynomial.SimpleRoots.Covering
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification

/-!
# Examples and Concrete Schwarz Function Witnesses for `arXiv:2204.06753`

Formalization of the Section 1 examples and explicit algebraic Schwarz function witnesses from
Tuen-Wai Ng and Xiao Yao, *Rationality of meromorphic functions between real algebraic sets in the
plane* (`arXiv:2204.06753`, Proc. Amer. Math. Soc., DOI `10.1090/proc/16109`).

## Main declarations

* Example 1.2: `exampleF1`, `exampleF2`, `example_C0` (holomorphic on `ℂ \ {0}`
  with essential singularities at `0`, mapping the unit circle to the real axis and unit circle).
* Circle and line Schwarz functions: `circlePoly`, `circleSchwarz`,
  `mem_realPolyZeroLocus_circlePoly`, `eval_complexifyRealPoly_circlePoly`,
  `isSchwarzFunctionOn_circleSchwarz`, `hasFiniteSchwarzLimitAtInfty_circlePoly`,
  `isSchwarzFunctionOn_lineThroughSchwarz`, `not_hasFiniteSchwarzLimitAtInfty_lineThroughPoly`.
* Example 1.4 (Rose curves `R_{2m}`): `roseCurvePoly`, `eval_roseCurvePoly`,
  `mem_realPolyZeroLocus_roseCurvePoly_polar`, `complexifyRealPoly_roseCurvePoly`,
  `eval_complexifyRealPoly_roseCurvePoly_of_root`, `hasFiniteSchwarzLimitAtInfty_roseCurvePoly`,
  `irreducible_roseCurvePoly_one`.
* Example 1.5 (`\label{exp}` and Weierstrass `℘`):
  `not_hasFiniteSchwarzLimitAtInfty_realAxisPoly`, `example_exp_realAxis`,
  `weierstrassP_conj_of_real_invariants`, `weierstrassP_maps_realAxis_of_real_invariants`,
  `isTranscendentalMeromorphic_weierstrassP`, `isInClassW_weierstrassP`, `squarePeriodPair`,
  `squarePeriodPair_g₂_im`, `squarePeriodPair_g₃_im`, `example_weierstrassP_realAxis`.

## Source correspondence

Formalizes the compiled Section 1 examples and remarks in
`arxiv_version.tex` (`arXiv:2204.06753`): Example 1.2
(`\label{C-0}`, lines 111–113), circle/line Schwarz remarks (lines 123–124, 162), Example 1.4
(Rose curves `R_{2m}`, lines 152–159), and Example 1.5 (`\label{exp}` and Weierstrass `℘`,
lines 164–166).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_06753

open Bornology Complex Filter Metric MvPolynomial Polynomial Set Topology

/-! ### Private Filter Utilities -/

private lemma eventually_cobounded_iff_norm_gt {p : ℂ → Prop} :
    (∀ᶠ z : ℂ in cobounded ℂ, p z) ↔ ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → p z := by
  rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff]
  simp only [true_and, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]

private lemma tendsto_cobounded_of_norm_gt {f : ℂ → ℂ}
    (hf : ∀ B : ℝ, ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → B < ‖f z‖) :
    Tendsto f (cobounded ℂ) (cobounded ℂ) := by
  rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).tendsto_iff
    (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ))]
  intro B _
  obtain ⟨R, hR⟩ := hf B
  exact ⟨R, trivial, fun z hz ↦ by
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz ⊢
    exact hR z hz⟩

/-! ### Section 1: Punctured-Plane Essential Singularity Examples -/

/-- The punctured-plane holomorphic map `f₁(z) = exp (z + z⁻¹)`. -/
noncomputable def exampleF1 (z : ℂ) : ℂ := Complex.exp (z + z⁻¹)

/-- Definitional unfolding of `exampleF1`. -/
theorem exampleF1_def (z : ℂ) : exampleF1 z = Complex.exp (z + z⁻¹) := by rfl

/-- The punctured-plane holomorphic map `f₂(z) = exp (-I * z - I * z⁻¹)`. -/
noncomputable def exampleF2 (z : ℂ) : ℂ := Complex.exp (-Complex.I * z - Complex.I * z⁻¹)

/-- Definitional unfolding of `exampleF2`. -/
theorem exampleF2_def (z : ℂ) :
    exampleF2 z = Complex.exp (-Complex.I * z - Complex.I * z⁻¹) := by rfl

private lemma not_meromorphicAt_zero_of_exp_growth {f : ℂ → ℂ} {u : ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (hu_tend : Tendsto u atTop (𝓝 0))
    (hu_norm : ∀ᶠ t : ℝ in atTop, ‖u t‖ = t⁻¹)
    (hf_lb : ∀ᶠ t : ℝ in atTop, c * Real.exp t ≤ ‖f (u t)‖) :
    ¬ MeromorphicAt f 0 := by
  rintro ⟨n, hn⟩
  set g : ℂ → ℂ := fun z ↦ (z - 0) ^ n • f z
  have hlim : Tendsto (fun t : ℝ ↦ ‖g (u t)‖) atTop (𝓝 ‖g 0‖) :=
    continuous_norm.continuousAt.tendsto.comp (hn.continuousAt.tendsto.comp hu_tend)
  have hbdd : ∀ᶠ t : ℝ in atTop, ‖g (u t)‖ ≤ ‖g 0‖ + 1 :=
    hlim.eventually (ge_mem_nhds (lt_add_one _))
  have hlarge : ∀ᶠ t : ℝ in atTop, ‖g 0‖ + 1 < c * (Real.exp t / t ^ n) :=
    (Filter.Tendsto.const_mul_atTop hc (Real.tendsto_exp_div_pow_atTop n)).eventually
      (eventually_gt_atTop _)
  have hcontr : ∀ᶠ t : ℝ in atTop, False := by
    filter_upwards [hu_norm, hf_lb, hbdd, hlarge, eventually_gt_atTop (0 : ℝ)] with
      t htn hfl hbu hlg ht0
    have hlhs : c * (Real.exp t / t ^ n) ≤ ‖g (u t)‖ := by
      dsimp only [g]
      rw [sub_zero, smul_eq_mul, norm_mul, norm_pow, htn, inv_pow, inv_mul_eq_div]
      calc c * (Real.exp t / t ^ n) = (c * Real.exp t) / t ^ n := by ring
        _ ≤ ‖f (u t)‖ / t ^ n := div_le_div_of_nonneg_right hfl (pow_nonneg ht0.le n)
    exact (hlhs.trans hbu).not_gt hlg
  obtain ⟨_, hfalse⟩ := hcontr.exists
  exact hfalse

/-- Holomorphic maps `f₁(z) = exp (z + z⁻¹)` and `f₂(z) = exp (-I * z - I * z⁻¹)` on `ℂ \ {0}`
map the unit circle into the real axis and unit circle respectively, and both have an essential
singularity (are not meromorphic) at `0`. -/
theorem example_C0 :
    AnalyticOnNhd ℂ exampleF1 ({(0 : ℂ)}ᶜ) ∧
    AnalyticOnNhd ℂ exampleF2 ({(0 : ℂ)}ᶜ) ∧
    (∀ z : ℂ, ‖z‖ = 1 → exampleF1 z ∈ Complex.realPolyZeroLocus Complex.realAxisPoly) ∧
    (∀ z : ℂ, ‖z‖ = 1 → exampleF2 z ∈ Complex.realPolyZeroLocus Complex.unitCirclePoly) ∧
    ¬ MeromorphicAt exampleF1 0 ∧
    ¬ MeromorphicAt exampleF2 0 := by
  have hinv_unit : ∀ {z : ℂ}, ‖z‖ = 1 → z⁻¹ = starRingEnd ℂ z := fun {z} hz ↦
    (Complex.eval_unitCirclePoly_schwarz (fun h0 ↦ by rw [h0, norm_zero] at hz; norm_num at hz)).2.1
      (Complex.mem_realPolyZeroLocus_unitCirclePoly.mpr hz)
  have hinv_lim : Tendsto (fun t : ℝ ↦ ((t : ℂ))⁻¹) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  refine ⟨fun z hz ↦ (analyticAt_id.add (analyticAt_id.inv (by simpa using hz))).cexp,
    fun z hz ↦ ((analyticAt_const.mul analyticAt_id).sub
      (analyticAt_const.mul (analyticAt_id.inv (by simpa using hz)))).cexp, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [Complex.mem_realPolyZeroLocus_realAxisPoly, exampleF1_def]
    have hsum : z + z⁻¹ = ((2 * z.re : ℝ) : ℂ) := by rw [hinv_unit hz, Complex.add_conj]
    rw [hsum, ← Complex.ofReal_exp, Complex.ofReal_im]
  · intro z hz
    rw [Complex.mem_realPolyZeroLocus_unitCirclePoly, exampleF2_def]
    have harg : (-Complex.I * z - Complex.I * z⁻¹).re = 0 := by
      rw [show -Complex.I * z - Complex.I * z⁻¹ = -Complex.I * (z + starRingEnd ℂ z) by
        rw [hinv_unit hz]; ring, Complex.add_conj]
      simp
    rw [Complex.norm_exp, harg, Real.exp_zero]
  · refine not_meromorphicAt_zero_of_exp_growth (u := fun t : ℝ ↦ ((t : ℂ))⁻¹) zero_lt_one
      hinv_lim
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le]) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [exampleF1_def, inv_inv, Complex.norm_exp, one_mul,
      show ((t : ℂ)⁻¹ + (t : ℂ)).re = t⁻¹ + t by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_add, Complex.ofReal_re]]
    exact Real.exp_le_exp.mpr (by linarith [inv_pos.mpr ht])
  · refine not_meromorphicAt_zero_of_exp_growth (u := fun t : ℝ ↦ -Complex.I / (t : ℂ))
      (c := Real.exp (-1)) (Real.exp_pos (-1))
      (by simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := -Complex.I)).mul hinv_lim)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg ht.le,
            one_div]) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le ht).ne'
    rw [exampleF2_def, Complex.norm_exp]
    have hval : -Complex.I * (-Complex.I / (t : ℂ)) -
        Complex.I * (-Complex.I / (t : ℂ))⁻¹ = ((t - t⁻¹ : ℝ) : ℂ) := by
      push_cast; rw [inv_div]; field_simp [ht_c, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    rw [hval, Complex.ofReal_re, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [inv_le_one_of_one_le₀ ht])

/-! ### Section 2: Explicit Circle and Line Schwarz Functions -/

/-- Defining polynomial `(x - Re z₀) ^ 2 + (y - Im z₀) ^ 2 - r ^ 2` of the circle with center
`z₀ : ℂ` and radius `r : ℝ`. -/
noncomputable def circlePoly (z₀ : ℂ) (r : ℝ) : MvPolynomial (Fin 2) ℝ :=
  (MvPolynomial.X 0 - MvPolynomial.C z₀.re) ^ 2 +
    (MvPolynomial.X 1 - MvPolynomial.C z₀.im) ^ 2 - MvPolynomial.C (r ^ 2)

/-- Definitional unfolding of `circlePoly`. -/
theorem circlePoly_def (z₀ : ℂ) (r : ℝ) :
    circlePoly z₀ r =
      (MvPolynomial.X 0 - MvPolynomial.C z₀.re) ^ 2 +
        (MvPolynomial.X 1 - MvPolynomial.C z₀.im) ^ 2 - MvPolynomial.C (r ^ 2) := by rfl

/-- Explicit Schwarz reflection function `S(z) = conj z₀ + r ^ 2 / (z - z₀)` for the circle
centered at `z₀` of radius `r`. -/
noncomputable def circleSchwarz (z₀ : ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  starRingEnd ℂ z₀ + (r : ℂ) ^ 2 / (z - z₀)

/-- Definitional unfolding of `circleSchwarz`. -/
theorem circleSchwarz_def (z₀ : ℂ) (r : ℝ) (z : ℂ) :
    circleSchwarz z₀ r z = starRingEnd ℂ z₀ + (r : ℂ) ^ 2 / (z - z₀) := by rfl

/-- For `0 < r`, the zero locus of `circlePoly z₀ r` is the Euclidean circle
`{z : ℂ | ‖z - z₀‖ = r}`. -/
theorem mem_realPolyZeroLocus_circlePoly {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {z : ℂ} :
    z ∈ Complex.realPolyZeroLocus (circlePoly z₀ r) ↔ ‖z - z₀‖ = r := by
  rw [Complex.mem_realPolyZeroLocus, circlePoly_def]
  have hev : MvPolynomial.eval ![z.re, z.im]
      ((MvPolynomial.X (0 : Fin 2) - MvPolynomial.C z₀.re) ^ 2 +
        (MvPolynomial.X 1 - MvPolynomial.C z₀.im) ^ 2 - MvPolynomial.C (r ^ 2)) =
      (z - z₀).re * (z - z₀).re + (z - z₀).im * (z - z₀).im - r ^ 2 := by
    simp [sq]
  rw [hev, sub_eq_zero, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg (z - z₀), hr], fun h ↦ by rw [h]⟩

/-- Complexification evaluation of `circlePoly z₀ r` is
`(z - z₀) * (w - conj z₀) - r ^ 2`. -/
theorem eval_complexifyRealPoly_circlePoly (z₀ : ℂ) (r : ℝ) (z w : ℂ) :
    MvPolynomial.eval ![z, w] (Complex.complexifyRealPoly (circlePoly z₀ r)) =
      (z - z₀) * (w - starRingEnd ℂ z₀) - (r : ℂ) ^ 2 := by
  rw [circlePoly_def]
  simp only [Complex.complexifyRealPoly_sub, Complex.complexifyRealPoly_add, sq,
    Complex.complexifyRealPoly_mul, Complex.complexifyRealPoly_X_zero,
    Complex.complexifyRealPoly_X_one, Complex.complexifyRealPoly_C,
    map_sub, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hre : (z₀.re : ℂ) = (z₀ + starRingEnd ℂ z₀) / 2 := by
    rw [Complex.add_conj]; push_cast; ring
  have him : (z₀.im : ℂ) = (z₀ - starRingEnd ℂ z₀) / (2 * Complex.I) := by
    rw [Complex.sub_conj]; push_cast; field_simp [h2i]
  rw [hre, him]
  field_simp [h2i]
  linear_combination ((z - z₀) - (w - starRingEnd ℂ z₀)) ^ 2 * Complex.I_sq

/-- `circleSchwarz z₀ r` is a holomorphic Schwarz function for the circle `circlePoly z₀ r`
(`0 < r`) on `ℂ \ {z₀}`. -/
theorem isSchwarzFunctionOn_circleSchwarz (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    IsSchwarzFunctionOn (circlePoly z₀ r) ({z₀}ᶜ) (circleSchwarz z₀ r) := by
  rw [isSchwarzFunctionOn_iff]
  refine ⟨isClosed_singleton.isOpen_compl, ?_, ?_, ?_⟩
  · intro z hz
    have hfun : circleSchwarz z₀ r = fun w : ℂ ↦ starRingEnd ℂ z₀ + (r : ℂ) ^ 2 / (w - z₀) :=
      funext (circleSchwarz_def z₀ r)
    rw [hfun]
    exact analyticAt_const.add
      (analyticAt_const.div (analyticAt_id.sub analyticAt_const)
        (sub_ne_zero.mpr (by simpa using hz)))
  · intro z hz
    have hne : z - z₀ ≠ 0 := sub_ne_zero.mpr (by simpa using hz)
    rw [eval_complexifyRealPoly_circlePoly, circleSchwarz_def]; field_simp [hne]; ring
  · intro z ⟨_, hz_loc⟩
    have hnorm : ‖z - z₀‖ = r := (mem_realPolyZeroLocus_circlePoly hr).mp hz_loc
    have hne : z - z₀ ≠ 0 := norm_ne_zero_iff.mp (hnorm.trans_ne hr.ne')
    have hmul : (z - z₀) * starRingEnd ℂ (z - z₀) = (r : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; push_cast; rfl
    have hdiv : (r : ℂ) ^ 2 / (z - z₀) = starRingEnd ℂ z - starRingEnd ℂ z₀ := by
      rw [div_eq_iff hne, ← map_sub, mul_comm, hmul]
    rw [circleSchwarz_def, hdiv]; ring

/-- Every circle (`0 < r`) satisfies `HasFiniteSchwarzLimitAtInfty`, with finite limit `conj z₀`
at infinity along the complement of a horizontal ray starting at `z₀`. -/
theorem hasFiniteSchwarzLimitAtInfty_circlePoly (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    HasFiniteSchwarzLimitAtInfty (circlePoly z₀ r) := by
  rw [hasFiniteSchwarzLimitAtInfty_iff]
  let γ : ℝ → ℂ := fun t ↦ z₀ + (t : ℂ)
  have hγ_slit : Complex.IsSlit γ := by
    rw [Complex.isSlit_def]
    refine ⟨(continuous_const.add Complex.continuous_ofReal).continuousOn,
      fun _ _ _ _ heq ↦ Complex.ofReal_injective (add_left_cancel heq), ?_⟩
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [eventually_ge_atTop (max 0 (B + ‖z₀‖))] with t ht
    have h1 : ‖(t : ℂ)‖ ≤ ‖z₀ + (t : ℂ)‖ + ‖z₀‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (z₀ + (t : ℂ)) z₀
    rw [Complex.norm_real, Real.norm_of_nonneg ((le_max_left _ _).trans ht)] at h1
    linarith [(le_max_right (0 : ℝ) (B + ‖z₀‖)).trans ht]
  have hsub : (Complex.slitRange γ)ᶜ ⊆ ({z₀}ᶜ : Set ℂ) := fun z hz hzz₀ ↦
    hz (Complex.mem_slitRange.mpr ⟨0, le_rfl, by simp [γ, Set.mem_singleton_iff.mp hzz₀]⟩)
  have hS := (isSchwarzFunctionOn_iff _ _ _).mp (isSchwarzFunctionOn_circleSchwarz z₀ hr)
  refine ⟨γ, circleSchwarz z₀ r, starRingEnd ℂ z₀, hγ_slit, hS.2.1.mono hsub,
    fun z hz ↦ hS.2.2.1 z (hsub hz), ?_⟩
  have hlim_cob : Tendsto (circleSchwarz z₀ r) (cobounded ℂ) (𝓝 (starRingEnd ℂ z₀)) := by
    rw [show circleSchwarz z₀ r = fun z : ℂ ↦ starRingEnd ℂ z₀ + (r : ℂ) ^ 2 / (z - z₀) from
      funext (circleSchwarz_def z₀ r)]
    have hshift : Tendsto (fun z : ℂ ↦ z - z₀) (cobounded ℂ) (cobounded ℂ) :=
      tendsto_cobounded_of_norm_gt fun B ↦ ⟨B + ‖z₀‖, fun z hz ↦ by
        have h1 : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (z - z₀) z₀
        linarith⟩
    have hdiv : Tendsto (fun z : ℂ ↦ (r : ℂ) ^ 2 / (z - z₀)) (cobounded ℂ) (𝓝 0) := by
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := (r : ℂ) ^ 2)).mul (tendsto_inv₀_cobounded.comp hshift)
    simpa only [add_zero] using (tendsto_const_nhds (x := starRingEnd ℂ z₀)).add hdiv
  exact hlim_cob.mono_left inf_le_left

/-- The explicit affine Schwarz function `Complex.lineThroughSchwarz z₁ z₂` is a global entire
Schwarz function for the Euclidean line `Complex.lineThroughPoly z₁ z₂`. -/
theorem isSchwarzFunctionOn_lineThroughSchwarz {z₁ z₂ : ℂ} (h12 : z₁ ≠ z₂) :
    IsSchwarzFunctionOn (Complex.lineThroughPoly z₁ z₂) Set.univ
      (Complex.lineThroughSchwarz z₁ z₂) := by
  rw [isSchwarzFunctionOn_iff]
  refine ⟨isOpen_univ, ?_, fun z _ ↦ Complex.eval_lineThroughPoly_schwarz h12 z,
    fun z hz ↦ (Complex.lineThroughSchwarz_eq_conj_iff h12 z).mpr hz.2⟩
  intro z _
  rw [show Complex.lineThroughSchwarz z₁ z₂ =
      fun w : ℂ ↦ starRingEnd ℂ z₁ + (starRingEnd ℂ (z₂ - z₁) / (z₂ - z₁)) * (w - z₁) from
    funext (Complex.lineThroughSchwarz_def z₁ z₂)]
  exact analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))

/-- No Euclidean straight line satisfies `HasFiniteSchwarzLimitAtInfty`. -/
theorem not_hasFiniteSchwarzLimitAtInfty_lineThroughPoly {z₁ z₂ : ℂ} (h12 : z₁ ≠ z₂) :
    ¬ HasFiniteSchwarzLimitAtInfty (Complex.lineThroughPoly z₁ z₂) := by
  rw [hasFiniteSchwarzLimitAtInfty_iff]
  rintro ⟨γ, S, c, hγ, -, hQ, hlim⟩
  have hδ : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have h2i : (1 / (2 * Complex.I) : ℂ) ≠ 0 :=
    one_div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hS_norm : ∀ z ∈ (Complex.slitRange γ)ᶜ, ‖z‖ - 2 * ‖z₁‖ ≤ ‖S z‖ := by
    intro z hz
    have h0 := hQ z hz
    rw [Complex.eval_complexifyRealPoly_lineThroughPoly] at h0
    have hlin := (mul_eq_zero.mp h0).resolve_left h2i
    have hSz : S z = starRingEnd ℂ z₁ + (starRingEnd ℂ (z₂ - z₁) / (z₂ - z₁)) * (z - z₁) := by
      have hdiv : S z - starRingEnd ℂ z₁ = (starRingEnd ℂ (z₂ - z₁) / (z₂ - z₁)) * (z - z₁) := by
        rw [div_mul_eq_mul_div, eq_div_iff hδ]; linear_combination hlin
      linear_combination hdiv
    rw [hSz]
    have hmul : ‖(starRingEnd ℂ (z₂ - z₁) / (z₂ - z₁)) * (z - z₁)‖ = ‖z - z₁‖ := by
      rw [norm_mul, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hδ), one_mul]
    have h1 : ‖z - z₁‖ ≤ ‖starRingEnd ℂ z₁ +
        (starRingEnd ℂ (z₂ - z₁) / (z₂ - z₁)) * (z - z₁)‖ + ‖z₁‖ := by
      rw [← hmul, ← Complex.norm_conj z₁]
      simpa [add_sub_cancel_left] using
        norm_sub_le (starRingEnd ℂ z₁ + (starRingEnd ℂ (z₂ - z₁) / (z₂ - z₁)) * (z - z₁))
          (starRingEnd ℂ z₁)
    have h2 : ‖z‖ ≤ ‖z - z₁‖ + ‖z₁‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - z₁) z₁
    linarith
  have hev : ∀ᶠ z in cobounded ℂ ⊓ Filter.principal (Complex.slitRange γ)ᶜ, dist (S z) c < 1 :=
    hlim.eventually (Metric.ball_mem_nhds c zero_lt_one)
  rw [Filter.eventually_inf_principal] at hev
  obtain ⟨R, hR⟩ := eventually_cobounded_iff_norm_gt.mp hev
  let M : ℝ := max (max R 0) (‖c‖ + 2 * ‖z₁‖ + 3)
  have hM0 : 0 ≤ M := (le_max_right R 0).trans (le_max_left _ _)
  have hRM : R ≤ M := (le_max_left R 0).trans (le_max_left _ _)
  let w₀ : ℂ := ((M + 2 : ℝ) : ℂ)
  obtain ⟨w, hw_ball, hw_compl⟩ :=
    hγ.dense_compl_slitRange.inter_open_nonempty (Metric.ball w₀ (1 / 2)) Metric.isOpen_ball
      ⟨w₀, Metric.mem_ball_self (by norm_num)⟩
  have hw₀_norm : ‖w₀‖ = M + 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hw_norm_gt : M + 1 < ‖w‖ := by
    rw [Metric.mem_ball, dist_eq_norm] at hw_ball
    have htri : ‖w₀‖ ≤ ‖w‖ + ‖w - w₀‖ := by
      calc ‖w₀‖ = ‖w - (w - w₀)‖ := congrArg norm (by ring)
        _ ≤ ‖w‖ + ‖w - w₀‖ := norm_sub_le _ _
    linarith
  have hSw_close : ‖S w - c‖ < 1 := by
    simpa only [dist_eq_norm] using hR w (by linarith) hw_compl
  have hSw_ub : ‖S w‖ < ‖c‖ + 1 := by
    linarith [show ‖S w‖ ≤ ‖S w - c‖ + ‖c‖ by simpa [sub_add_cancel] using norm_add_le (S w - c) c]
  linarith [hS_norm w hw_compl, le_max_right (max R 0) (‖c‖ + 2 * ‖z₁‖ + 3)]

/-! ### Section 3: Rose Curves `R_{2m}` -/

/-- The real bivariate polynomial defining the Rose curve `R_{2m} : r ^ (2m) = a + b cos (2m θ)`:
`(x ^ 2 + y ^ 2) ^ (2m) - a (x ^ 2 + y ^ 2) ^ m - b Re ((x + i y) ^ (2m))`. -/
noncomputable def roseCurvePoly (a b : ℝ) (m : ℕ) : MvPolynomial (Fin 2) ℝ :=
  (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) ^ (2 * m) -
    MvPolynomial.C a * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) ^ m -
    MvPolynomial.C b *
      ∑ k ∈ Finset.range (m + 1),
        MvPolynomial.C ((-1 : ℝ) ^ k * (Nat.choose (2 * m) (2 * k) : ℝ)) *
          MvPolynomial.X 0 ^ (2 * m - 2 * k) * MvPolynomial.X 1 ^ (2 * k)

/-- Definitional unfolding of `roseCurvePoly`. -/
theorem roseCurvePoly_def (a b : ℝ) (m : ℕ) :
    roseCurvePoly a b m =
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) ^ (2 * m) -
        MvPolynomial.C a * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) ^ m -
        MvPolynomial.C b *
          ∑ k ∈ Finset.range (m + 1),
            MvPolynomial.C ((-1 : ℝ) ^ k * (Nat.choose (2 * m) (2 * k) : ℝ)) *
              MvPolynomial.X 0 ^ (2 * m - 2 * k) * MvPolynomial.X 1 ^ (2 * k) := by
  rfl

/-- Explicit Wirtinger complexification of the Rose curve polynomial `roseCurvePoly a b m`. -/
theorem complexifyRealPoly_roseCurvePoly (a b : ℝ) (m : ℕ) :
    2 * Complex.complexifyRealPoly (roseCurvePoly a b m) =
      (2 * MvPolynomial.X 0 ^ (2 * m) - MvPolynomial.C (b : ℂ)) * MvPolynomial.X 1 ^ (2 * m) -
        MvPolynomial.C (2 * a : ℂ) * MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ m -
        MvPolynomial.C (b : ℂ) * MvPolynomial.X 0 ^ (2 * m) := by
  let U : MvPolynomial (Fin 2) ℂ := Complex.complexifyRealPoly (MvPolynomial.X 0)
  let V : MvPolynomial (Fin 2) ℂ := Complex.complexifyRealPoly (MvPolynomial.X 1)
  have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hI_half : (MvPolynomial.C Complex.I : MvPolynomial (Fin 2) ℂ) *
      MvPolynomial.C (1 / (2 * Complex.I) : ℂ) = MvPolynomial.C (1 / 2 : ℂ) := by
    rw [← map_mul]; congr 1; field_simp [h2i]
  have h1 : (MvPolynomial.C (1 / 2 : ℂ) : MvPolynomial (Fin 2) ℂ) +
      MvPolynomial.C (1 / 2 : ℂ) = 1 := by rw [← map_add]; norm_num
  have hUV_add : U + MvPolynomial.C Complex.I * V = MvPolynomial.X 0 := by
    simp only [U, V, Complex.complexifyRealPoly_X_zero, Complex.complexifyRealPoly_X_one]
    linear_combination (MvPolynomial.X 0 - MvPolynomial.X 1) * hI_half + MvPolynomial.X 0 * h1
  have hUV_sub : U - MvPolynomial.C Complex.I * V = MvPolynomial.X 1 := by
    simp only [U, V, Complex.complexifyRealPoly_X_zero, Complex.complexifyRealPoly_X_one]
    linear_combination -(MvPolynomial.X 0 - MvPolynomial.X 1) * hI_half + MvPolynomial.X 1 * h1
  have hsq : U ^ 2 + V ^ 2 = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    rw [← hUV_add, ← hUV_sub]
    have hI2 : (MvPolynomial.C Complex.I : MvPolynomial (Fin 2) ℂ) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    linear_combination V ^ 2 * hI2
  have hre_sum : 2 * ∑ k ∈ Finset.range (m + 1),
      MvPolynomial.C (((-1 : ℝ) ^ k * (Nat.choose (2 * m) (2 * k) : ℝ) : ℝ) : ℂ) *
        U ^ (2 * m - 2 * k) * V ^ (2 * k) =
      MvPolynomial.X 0 ^ (2 * m) + MvPolynomial.X 1 ^ (2 * m) := by
    have h1 : MvPolynomial.X (0 : Fin 2) ^ (2 * m) =
        (MvPolynomial.C Complex.I * V + U) ^ (2 * m) := by rw [add_comm, hUV_add]
    have h2 : MvPolynomial.X (1 : Fin 2) ^ (2 * m) =
        (-(MvPolynomial.C Complex.I * V) + U) ^ (2 * m) := by rw [← sub_eq_neg_add, hUV_sub]
    rw [h1, h2, add_pow, add_pow, ← Finset.sum_add_distrib]
    have hcombine : ∀ j ∈ Finset.range (2 * m + 1),
        (MvPolynomial.C Complex.I * V) ^ j * U ^ (2 * m - j) *
            (Nat.choose (2 * m) j : MvPolynomial (Fin 2) ℂ) +
        (-(MvPolynomial.C Complex.I * V)) ^ j * U ^ (2 * m - j) *
            (Nat.choose (2 * m) j : MvPolynomial (Fin 2) ℂ) =
        (1 + (-1 : MvPolynomial (Fin 2) ℂ) ^ j) * (MvPolynomial.C Complex.I * V) ^ j *
          U ^ (2 * m - j) * (Nat.choose (2 * m) j : MvPolynomial (Fin 2) ℂ) := fun j _ ↦ by
      rw [neg_eq_neg_one_mul, mul_pow]; ring
    rw [Finset.sum_congr rfl hcombine,
      ← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * m + 1)) Even]
    have hodd : ∑ j ∈ (Finset.range (2 * m + 1)).filter (fun j ↦ ¬ Even j),
        (1 + (-1 : MvPolynomial (Fin 2) ℂ) ^ j) * (MvPolynomial.C Complex.I * V) ^ j *
          U ^ (2 * m - j) * (Nat.choose (2 * m) j : MvPolynomial (Fin 2) ℂ) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [(Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hj).2).neg_one_pow,
          add_neg_cancel, zero_mul, zero_mul, zero_mul]
    rw [hodd, add_zero, Finset.mul_sum]
    refine Finset.sum_nbij (fun k ↦ 2 * k)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hk; omega), ⟨k, by omega⟩⟩)
      (fun _ _ _ _ h ↦ by dsimp only at h; omega)
      (fun j hj ↦ by
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
        obtain ⟨k, rfl⟩ := hj.2
        exact ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩)
      (fun k _ ↦ ?_)
    have hev : (-1 : MvPolynomial (Fin 2) ℂ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have hI2k : (MvPolynomial.C Complex.I : MvPolynomial (Fin 2) ℂ) ^ (2 * k) =
        MvPolynomial.C ((-1 : ℂ) ^ k) := by
      rw [pow_mul, ← map_pow, Complex.I_sq, ← map_pow]
    have hC : MvPolynomial.C (((-1 : ℝ) ^ k * (Nat.choose (2 * m) (2 * k) : ℝ) : ℝ) : ℂ) =
        MvPolynomial.C ((-1 : ℂ) ^ k) *
          (Nat.choose (2 * m) (2 * k) : MvPolynomial (Fin 2) ℂ) := by
      push_cast; rw [map_mul, map_natCast]
    rw [hev, mul_pow, hI2k, hC]; ring
  have hcomp_rose : Complex.complexifyRealPoly (roseCurvePoly a b m) =
      (U ^ 2 + V ^ 2) ^ (2 * m) - MvPolynomial.C (a : ℂ) * (U ^ 2 + V ^ 2) ^ m -
        MvPolynomial.C (b : ℂ) *
          ∑ k ∈ Finset.range (m + 1),
            MvPolynomial.C (((-1 : ℝ) ^ k * (Nat.choose (2 * m) (2 * k) : ℝ) : ℝ) : ℂ) *
              U ^ (2 * m - 2 * k) * V ^ (2 * k) := by
    rw [roseCurvePoly_def, ← Complex.complexifyRealPolyHom_apply]
    simp only [map_sub, map_mul, map_pow, map_add, map_sum, Complex.complexifyRealPolyHom_apply,
      Complex.complexifyRealPoly_C]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [U, V, map_mul, map_pow, map_neg, map_one, map_natCast, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast]
  rw [hcomp_rose, hsq, mul_pow, mul_pow]
  have h2a : (MvPolynomial.C (2 * (a : ℂ)) : MvPolynomial (Fin 2) ℂ) =
      2 * MvPolynomial.C (a : ℂ) := by rw [map_mul, map_ofNat]
  rw [show (MvPolynomial.C (2 * a : ℂ) : MvPolynomial (Fin 2) ℂ) =
      2 * MvPolynomial.C (a : ℂ) by exact_mod_cast h2a]
  linear_combination -MvPolynomial.C (b : ℂ) * hre_sum

/-- Evaluation of `roseCurvePoly a b m` at `(z.re, z.im)` equals
`‖z‖ ^ (4 * m) - a * ‖z‖ ^ (2 * m) - b * (z ^ (2 * m)).re`. -/
theorem eval_roseCurvePoly (a b : ℝ) (m : ℕ) (z : ℂ) :
    MvPolynomial.eval ![z.re, z.im] (roseCurvePoly a b m) =
      ‖z‖ ^ (4 * m) - a * ‖z‖ ^ (2 * m) - b * (z ^ (2 * m)).re := by
  apply Complex.ofReal_injective
  have h2 : (2 : ℂ) * (MvPolynomial.eval ![z.re, z.im] (roseCurvePoly a b m) : ℂ) =
      (2 : ℂ) * ((‖z‖ ^ (4 * m) - a * ‖z‖ ^ (2 * m) - b * (z ^ (2 * m)).re : ℝ) : ℂ) := by
    rw [← Complex.eval_complexifyRealPoly]
    have hcomp := congrArg (MvPolynomial.eval ![z, starRingEnd ℂ z])
      (complexifyRealPoly_roseCurvePoly a b m)
    simp only [map_mul, map_sub, map_pow, map_ofNat, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hcomp
    rw [hcomp]
    have hzc : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hpow2m : z ^ (2 * m) * (starRingEnd ℂ z) ^ (2 * m) = ((‖z‖ ^ (4 * m) : ℝ) : ℂ) := by
      rw [← mul_pow, hzc, ← Complex.ofReal_pow, ← pow_mul, show 2 * (2 * m) = 4 * m by ring]
    have hpowm : z ^ m * (starRingEnd ℂ z) ^ m = ((‖z‖ ^ (2 * m) : ℝ) : ℂ) := by
      rw [← mul_pow, hzc, ← Complex.ofReal_pow, ← pow_mul]
    have hre : z ^ (2 * m) + (starRingEnd ℂ z) ^ (2 * m) = 2 * ((z ^ (2 * m)).re : ℂ) := by
      rw [← map_pow, Complex.add_conj]; push_cast; rfl
    push_cast at hpow2m hpowm ⊢
    linear_combination 2 * hpow2m - 2 * (a : ℂ) * hpowm - (b : ℂ) * hre
  exact mul_left_cancel₀ two_ne_zero h2

/-- Polar equation of the Rose curve `R_{2m}`: for `r > 0`, `r * exp (θ * I)` lies on
`realPolyZeroLocus (roseCurvePoly a b m)` iff `r ^ (2 * m) = a + b * cos (2 * m * θ)`. -/
theorem mem_realPolyZeroLocus_roseCurvePoly_polar {a b : ℝ} {m : ℕ} {r θ : ℝ} (hr : 0 < r) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈
      Complex.realPolyZeroLocus (roseCurvePoly a b m) ↔
      r ^ (2 * m) = a + b * Real.cos (2 * m * θ) := by
  rw [Complex.mem_realPolyZeroLocus, eval_roseCurvePoly]
  have hnorm : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hre : (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * m)).re =
      r ^ (2 * m) * Real.cos (2 * m * θ) := by
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hcast : ((2 * m : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
        (((2 * m * θ : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [hcast, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [hnorm, hre]
  have hfac : r ^ (4 * m) - a * r ^ (2 * m) - b * (r ^ (2 * m) * Real.cos (2 * m * θ)) =
      r ^ (2 * m) * (r ^ (2 * m) - (a + b * Real.cos (2 * m * θ))) := by
    have h4 : r ^ (4 * m) = r ^ (2 * m) * r ^ (2 * m) := by rw [← pow_add]; congr 1; omega
    rw [h4]; ring
  rw [hfac, mul_eq_zero, or_iff_right (pow_pos hr (2 * m)).ne', sub_eq_zero]

/-- Algebraic verification of the closed-form Rose curve Schwarz function formula
`w = z * ((a + s) / (2 * z ^ (2 * m) - b)) ^ (1 / m)` where
`s ^ 2 = a ^ 2 - b ^ 2 + 2 * b * z ^ (2 * m)`. -/
theorem eval_complexifyRealPoly_roseCurvePoly_of_root {a b : ℝ} {m : ℕ} {z s u : ℂ}
    (hden : 2 * z ^ (2 * m) - (b : ℂ) ≠ 0)
    (hs : s ^ 2 = (a : ℂ) ^ 2 - (b : ℂ) ^ 2 + 2 * (b : ℂ) * z ^ (2 * m))
    (hu : u ^ m = ((a : ℂ) + s) / (2 * z ^ (2 * m) - (b : ℂ))) :
    MvPolynomial.eval ![z, z * u] (Complex.complexifyRealPoly (roseCurvePoly a b m)) = 0 := by
  have h2 : 2 * MvPolynomial.eval ![z, z * u]
      (Complex.complexifyRealPoly (roseCurvePoly a b m)) = 0 := by
    have hcomp := congrArg (MvPolynomial.eval ![z, z * u]) (complexifyRealPoly_roseCurvePoly a b m)
    simp only [map_mul, map_sub, map_pow, map_ofNat, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hcomp
    rw [hcomp]
    have hpow2m : (z * u) ^ (2 * m) = z ^ (2 * m) * (u ^ m) ^ 2 := by
      rw [mul_pow]; congr 1; rw [mul_comm 2 m, pow_mul]
    have hz2m : z ^ m * z ^ m = z ^ (2 * m) := by rw [← pow_add]; congr 1; omega
    rw [hpow2m, mul_pow, hu]
    field_simp [hden]
    linear_combination z ^ (2 * m) * hs -
      (2 * (a : ℂ) * ((a : ℂ) + s) * (2 * z ^ (2 * m) - (b : ℂ))) *
        (by linear_combination -hz2m : z ^ (2 * m) - z ^ m * z ^ m = 0)
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma exists_unit_mul_im_injOn_finset (S : Finset ℂ) :
    ∃ u : ℂ, u ≠ 0 ∧ Set.InjOn (fun z : ℂ ↦ (u * z).im) (S : Set ℂ) := by
  classical
  let bad : Set ℝ :=
    ⋃ p ∈ (S ×ˢ S).filter (fun p : ℂ × ℂ ↦ p.1 ≠ p.2),
      {s : ℝ | ((1 + (s : ℂ) * Complex.I) * (p.1 - p.2)).im = 0}
  have hbad_fin : bad.Finite := Finite.biUnion (Finset.finite_toSet _) fun p hp ↦ by
    have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hp).2
    set d : ℂ := p.1 - p.2
    by_cases hd_re : d.re = 0
    · have hd_im : d.im ≠ 0 := fun him ↦ hne (Complex.ext hd_re him)
      rw [show {s : ℝ | ((1 + (s : ℂ) * Complex.I) * d).im = 0} = ∅ by ext s; simp [hd_re, hd_im]]
      exact Set.finite_empty
    · refine (Set.finite_singleton (-d.im / d.re)).subset fun s hs ↦ ?_
      simp only [Set.mem_ofPred_eq, Complex.mul_im, Complex.add_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_zero, add_zero, one_mul, Complex.add_im, Complex.one_im,
        zero_add] at hs
      rw [Set.mem_singleton_iff, eq_div_iff hd_re]; linarith
  obtain ⟨s, -, hs_not⟩ := Set.Infinite.exists_notMem_finite Set.infinite_univ hbad_fin
  set u : ℂ := 1 + (s : ℂ) * Complex.I
  refine ⟨u, fun h0 ↦ by have hre := congrArg Complex.re h0; simp [u] at hre,
    fun z₁ hz₁ z₂ hz₂ him_eq ↦ ?_⟩
  by_contra hne
  have hp_mem : (z₁, z₂) ∈ (S ×ˢ S).filter (fun p : ℂ × ℂ ↦ p.1 ≠ p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz₁, hz₂⟩, hne⟩
  exact hs_not (Set.mem_biUnion hp_mem (by
    simp only [Set.mem_ofPred_eq, mul_sub, Complex.sub_im]; exact sub_eq_zero.mpr him_eq))

private lemma isSimplyConnected_compl_posImaginaryAxis :
    IsSimplyConnected ({w : ℂ | w.re = 0 ∧ 0 ≤ w.im}ᶜ) := by
  let R_pos : Set ℂ := {w : ℂ | w.re = 0 ∧ 0 ≤ w.im}
  have hstar : StarConvex ℝ (-Complex.I) R_posᶜ := by
    intro w hw a b ha hb hab ⟨hre0, him0⟩
    rw [show ((a : ℝ) • (-Complex.I) + b • w).re = b * w.re by
      simp [Complex.real_smul]] at hre0
    rw [show ((a : ℝ) • (-Complex.I) + b • w).im = -a + b * w.im by
      simp [Complex.real_smul]] at him0
    have hb_pos : 0 < b := lt_of_le_of_ne hb fun h0 ↦ by
      rw [← h0] at him0 hab; linarith
    exact hw ⟨(mul_eq_zero.mp hre0).resolve_left hb_pos.ne',
      nonneg_of_mul_nonneg_right (by linarith) hb_pos⟩
  have : ContractibleSpace ↥R_posᶜ := hstar.contractibleSpace ⟨-Complex.I, by simp [R_pos]⟩
  exact SimplyConnectedSpace.ofContractible ↥R_posᶜ

private lemma isConnected_exterior_compl_posImaginaryAxis {R' : ℝ} (hR' : 0 < R') :
    IsConnected {w : ℂ | R' < ‖w‖ ∧ ¬ (w.re = 0 ∧ 0 ≤ w.im)} := by
  let H : Set ℂ :=
    {ζ : ℂ | Real.log R' < ζ.re ∧ -(3 * Real.pi / 2) < ζ.im ∧ ζ.im < Real.pi / 2}
  have hH_ne : H.Nonempty :=
    ⟨((Real.log R' + 1 : ℝ) : ℂ),
      ⟨by simp, by rw [Complex.ofReal_im]; linarith [Real.pi_pos],
       by rw [Complex.ofReal_im]; linarith [Real.pi_pos]⟩⟩
  have hH_conv : Convex ℝ H := by
    intro ζ₁ h₁ ζ₂ h₂ a b ha hb hab
    have hcl : ∀ {x y t : ℝ}, t < x → t < y → t < a * x + b * y := fun {x y t} hx hy ↦ by
      have ht : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · rw [zero_mul, zero_add, show b = 1 by linarith, one_mul]; exact hy
      · linarith [mul_pos ha' (sub_pos.mpr hx), mul_nonneg hb (sub_nonneg.mpr hy.le)]
    have hcu : ∀ {x y t : ℝ}, x < t → y < t → a * x + b * y < t := fun {x y t} hx hy ↦ by
      have ht : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · rw [zero_mul, zero_add, show b = 1 by linarith, one_mul]; exact hy
      · linarith [mul_pos ha' (sub_pos.mpr hx), mul_nonneg hb (sub_nonneg.mpr hy.le)]
    have hre : (a • ζ₁ + b • ζ₂).re = a * ζ₁.re + b * ζ₂.re := by simp [Complex.real_smul]
    have him : (a • ζ₁ + b • ζ₂).im = a * ζ₁.im + b * ζ₂.im := by simp [Complex.real_smul]
    exact ⟨hre ▸ hcl h₁.1 h₂.1, him ▸ hcl h₁.2.1 h₂.2.1, him ▸ hcu h₁.2.2 h₂.2.2⟩
  have himg : Complex.exp '' H = {w : ℂ | R' < ‖w‖ ∧ ¬ (w.re = 0 ∧ 0 ≤ w.im)} := by
    ext w; constructor
    · rintro ⟨ζ, ⟨hre, him₁, him₂⟩, rfl⟩
      refine ⟨by rw [Complex.norm_exp]; calc R' = Real.exp (Real.log R') := (Real.exp_log hR').symm
          _ < Real.exp ζ.re := Real.exp_lt_exp.mpr hre, ?_⟩
      rintro ⟨hwre, hwim⟩
      rw [Complex.exp_re] at hwre; rw [Complex.exp_im] at hwim
      have hexp_pos : 0 < Real.exp ζ.re := Real.exp_pos ζ.re
      have hcos : Real.cos ζ.im = 0 := (mul_eq_zero.mp hwre).resolve_left hexp_pos.ne'
      have hsin : 0 ≤ Real.sin ζ.im := nonneg_of_mul_nonneg_right hwim hexp_pos
      have hsin_θ : Real.sin (ζ.im + Real.pi / 2) = 0 := by rw [Real.sin_add_pi_div_two]; exact hcos
      have hcos_θ : Real.cos (ζ.im + Real.pi / 2) ≤ 0 := by rw [Real.cos_add_pi_div_two]; linarith
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_θ
      have hk0 : k = 0 := by
        have h1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos, hk, him₁]
        have h2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, hk, him₂]
        have h1z : (-1 : ℤ) < k := by exact_mod_cast h1
        have h2z : k < (1 : ℤ) := by exact_mod_cast h2
        omega
      rw [hk0, Int.cast_zero, zero_mul] at hk
      rw [← hk, Real.cos_zero] at hcos_θ; linarith
    · rintro ⟨hnorm, hnot⟩
      have hIw_ne : Complex.I * w ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith
      have hIw_slit : Complex.I * w ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        by_cases hwre : w.re = 0
        · left; simp [(by by_contra hge; exact hnot ⟨hwre, not_lt.mp hge⟩ : w.im < 0)]
        · right; simp [hwre]
      let ζ : ℂ := Complex.log (Complex.I * w) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
      refine ⟨ζ, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [show ζ.re = Real.log ‖w‖ by simp [ζ, Complex.log_re, Complex.norm_I]]
        exact Real.log_lt_log hR' hnorm
      · rw [show ζ.im = Complex.arg (Complex.I * w) - Real.pi / 2 by simp [ζ, Complex.log_im]]
        linarith [Complex.neg_pi_lt_arg (Complex.I * w)]
      · rw [show ζ.im = Complex.arg (Complex.I * w) - Real.pi / 2 by simp [ζ, Complex.log_im]]
        have hlt : Complex.arg (Complex.I * w) < Real.pi :=
          lt_of_le_of_ne (Complex.arg_le_pi _) fun heq ↦ by
            have hpi := Complex.arg_eq_pi_iff.mp heq
            rcases Complex.mem_slitPlane_iff.mp hIw_slit with hpos | himne <;>
              [linarith; exact himne hpi.2]
        linarith
      · have hexp_pi : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
          rw [Complex.ofReal_div, Complex.ofReal_ofNat]; exact Complex.exp_pi_div_two_mul_I
        simp only [ζ, Complex.exp_sub, Complex.exp_log hIw_ne, hexp_pi]
        field_simp [Complex.I_ne_zero]
  rw [← himg]
  exact (hH_conv.isConnected hH_ne).image Complex.exp Complex.continuous_exp.continuousOn

private lemma exists_bounded_interp_zero_large (F' : Finset ℂ)
    (hinj : Set.InjOn Complex.im (F' : Set ℂ)) :
    ∃ (q : ℝ → ℝ) (M_y M_q : ℝ),
      Continuous q ∧ (∀ w ∈ F', q w.im = w.re) ∧
      (∀ y : ℝ, M_y ≤ y → q y = 0) ∧ (0 ≤ M_q ∧ ∀ y : ℝ, |q y| ≤ M_q) := by
  classical
  set y_max : ℝ := if h : F'.Nonempty then (F'.image Complex.im).max' (h.image _) else 0
  have hy_le_max : ∀ w ∈ F', w.im ≤ y_max := fun w hw ↦ by
    have hne : F'.Nonempty := ⟨w, hw⟩
    simp only [y_max, dite_eq_left hne]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hw)
  let D : Finset ℝ :=
    ((F' ×ˢ F').filter (fun p : ℂ × ℂ ↦ p.1 ≠ p.2)).image (fun p ↦ |p.1.im - p.2.im|)
  set δ : ℝ := if hD : D.Nonempty then D.min' hD / 2 else 1
  have hδ_pos : 0 < δ := by
    by_cases hD : D.Nonempty
    · simp only [δ, dite_eq_left hD]
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem D hD)
      obtain ⟨hp_prod, hp_ne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
      have hpos : 0 < |p.1.im - p.2.im| :=
        abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hp_ne (hinj hp1 hp2 h))
      rw [← hpeq]; linarith
    · simp [δ, hD]
  have hδ_sep : ∀ w₁ ∈ F', ∀ w₂ ∈ F', w₁ ≠ w₂ → δ < |w₁.im - w₂.im| := by
    intro w₁ hw₁ w₂ hw₂ hne
    have hmem : |w₁.im - w₂.im| ∈ D := Finset.mem_image.mpr
      ⟨(w₁, w₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw₁, hw₂⟩, hne⟩, rfl⟩
    have hD : D.Nonempty := ⟨_, hmem⟩
    have hle : D.min' hD ≤ |w₁.im - w₂.im| := Finset.min'_le D _ hmem
    have : δ = D.min' hD / 2 := by simp [δ, hD]
    linarith
  let q : ℝ → ℝ := fun y ↦ ∑ w ∈ F', w.re * max 0 (1 - |y - w.im| / δ)
  refine ⟨q, y_max + δ, ∑ w ∈ F', |w.re|, by fun_prop, ?_, ?_,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  · intro w hw
    dsimp only [q]
    rw [Finset.sum_eq_single w]
    · simp
    · intro w' hw' hne
      have hdiv : 1 < |w.im - w'.im| / δ := (one_lt_div hδ_pos).mpr (hδ_sep w hw w' hw' hne.symm)
      rw [max_eq_left (by linarith), mul_zero]
    · exact fun hnot ↦ absurd hw hnot
  · intro y hy
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hdiff : δ ≤ |y - w.im| := by
      rw [abs_of_nonneg (by linarith [hy_le_max w hw])]; linarith [hy_le_max w hw]
    rw [max_eq_left (by linarith [(one_le_div hδ_pos).mpr hdiff]), mul_zero]
  · intro y
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (le_max_left (0 : ℝ) (1 - |y - w.im| / δ))]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (max_le zero_le_one (by linarith [div_nonneg (abs_nonneg (y - w.im)) hδ_pos.le]))

private lemma exists_raySlit_containing_finset (F : Finset ℂ) :
    ∃ γ : ℝ → ℂ,
      Complex.IsSlit γ ∧
      (F : Set ℂ) ⊆ Complex.slitRange γ ∧
      IsOpen (Complex.slitRange γ)ᶜ ∧
      IsSimplyConnected (Complex.slitRange γ)ᶜ ∧
      ∀ R₀ : ℝ, ∃ R ≥ R₀, IsConnected ((Complex.slitRange γ)ᶜ ∩ {z : ℂ | R < ‖z‖}) := by
  classical
  obtain ⟨u, hu_ne, hinj_im⟩ := exists_unit_mul_im_injOn_finset F
  let F' : Finset ℂ := F.image (fun z ↦ u * z)
  have hinj_F' : Set.InjOn Complex.im (F' : Set ℂ) := by
    intro a ha b hb hab
    obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp hb
    exact congrArg (u * ·) (hinj_im hz₁ hz₂ hab)
  set y₀ : ℝ := if h : F'.Nonempty then (F'.image Complex.im).min' (h.image _) else 0
  have hy₀_le : ∀ w ∈ F', y₀ ≤ w.im := fun w hw ↦ by
    have hne : F'.Nonempty := ⟨w, hw⟩
    simp only [y₀, dite_eq_left hne]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hw)
  obtain ⟨q, M_y, M_q, hq_cont, hq_interp, hq_zero_large, hMq_nonneg, hq_bound⟩ :=
    exists_bounded_interp_zero_large F' hinj_F'
  let γ' : ℝ → ℂ := fun t ↦ ((q (y₀ + t) : ℝ) : ℂ) + ((y₀ + t : ℝ) : ℂ) * Complex.I
  let γ : ℝ → ℂ := fun t ↦ u⁻¹ * γ' t
  have hγ'_re : ∀ t, (γ' t).re = q (y₀ + t) := fun t ↦ by simp [γ']
  have hγ'_im : ∀ t, (γ' t).im = y₀ + t := fun t ↦ by simp [γ']
  have hγ_slit : Complex.IsSlit γ := by
    rw [Complex.isSlit_def]
    refine ⟨(by fun_prop : Continuous γ).continuousOn, fun t₁ _ t₂ _ heq ↦ ?_, ?_⟩
    · have him := congrArg Complex.im (mul_left_cancel₀ (inv_ne_zero hu_ne) heq)
      rw [hγ'_im, hγ'_im] at him; linarith
    · rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [Filter.eventually_ge_atTop (max 0 (B * ‖u‖ - y₀))] with t ht
      have ht_im : B * ‖u‖ ≤ y₀ + t := by linarith [(le_max_right 0 (B * ‖u‖ - y₀)).trans ht]
      have hnorm_γ' : y₀ + t ≤ ‖γ' t‖ :=
        ((hγ'_im t).symm.trans_le (le_abs_self _)).trans (Complex.abs_im_le_norm _)
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      calc B = (B * ‖u‖) / ‖u‖ := by field_simp [hu_pos.ne']
        _ ≤ ‖γ' t‖ / ‖u‖ := div_le_div_of_nonneg_right (ht_im.trans hnorm_γ') hu_pos.le
        _ = ‖γ t‖ := by simp [γ, div_eq_inv_mul]
  have hF_sub : (F : Set ℂ) ⊆ Complex.slitRange γ := fun z hz ↦ by
    have hwF' : u * z ∈ F' := Finset.mem_image_of_mem _ hz
    refine Complex.mem_slitRange.mpr ⟨(u * z).im - y₀, sub_nonneg.mpr (hy₀_le _ hwF'), ?_⟩
    have hγ'_eq : γ' ((u * z).im - y₀) = u * z :=
      Complex.ext (by rw [hγ'_re, add_sub_cancel, hq_interp _ hwF'])
        (by rw [hγ'_im, add_sub_cancel])
    change u⁻¹ * γ' ((u * z).im - y₀) = z
    rw [hγ'_eq, inv_mul_cancel_left₀ hu_ne]
  let R_pos : Set ℂ := {w : ℂ | w.re = 0 ∧ 0 ≤ w.im}
  have hri : ∀ x y : ℝ,
      (((x : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I).re = x ∧
      (((x : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I).im = y := fun _ _ ↦ by simp
  let Φ : ℂ ≃ₜ ℂ :=
    { toFun := fun z ↦ (((u * z).re - q (u * z).im : ℝ) : ℂ) +
        (((u * z).im - y₀ : ℝ) : ℂ) * Complex.I
      invFun := fun ζ ↦ u⁻¹ * (((ζ.re + q (ζ.im + y₀) : ℝ) : ℂ) +
        ((ζ.im + y₀ : ℝ) : ℂ) * Complex.I)
      left_inv := fun z ↦ by
        dsimp only
        rw [(hri _ _).1, (hri _ _).2, sub_add_cancel, sub_add_cancel, Complex.re_add_im,
          inv_mul_cancel_left₀ hu_ne]
      right_inv := fun ζ ↦ by
        dsimp only
        rw [mul_inv_cancel_left₀ hu_ne, (hri _ _).1, (hri _ _).2, add_sub_cancel_right,
          add_sub_cancel_right, Complex.re_add_im]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hΦ_slit : Φ.symm '' R_posᶜ = (Complex.slitRange γ)ᶜ := by
    ext z
    have hiff : z ∈ Φ.symm '' R_posᶜ ↔ Φ z ∈ R_posᶜ :=
      ⟨by rintro ⟨ζ, hζ, rfl⟩; simpa using hζ, fun hz ↦ ⟨Φ z, hz, Φ.symm_apply_apply z⟩⟩
    rw [hiff]
    simp only [Set.mem_compl_iff, Complex.mem_slitRange, R_pos, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨hre, him⟩
      refine ⟨(u * z).im - y₀, by simpa [Φ] using him, ?_⟩
      have hre' : (u * z).re - q (u * z).im = 0 := by simpa [Φ] using hre
      have hγ'_eq : γ' ((u * z).im - y₀) = u * z :=
        Complex.ext (by rw [hγ'_re, add_sub_cancel]; linarith) (by rw [hγ'_im, add_sub_cancel])
      change u⁻¹ * γ' ((u * z).im - y₀) = z
      rw [hγ'_eq, inv_mul_cancel_left₀ hu_ne]
    · rintro ⟨t, ht0, rfl⟩
      have hΦ_eq : Φ (γ t) = ((t : ℝ) : ℂ) * Complex.I := by
        change (((u * (u⁻¹ * γ' t)).re - q (u * (u⁻¹ * γ' t)).im : ℝ) : ℂ) +
          (((u * (u⁻¹ * γ' t)).im - y₀ : ℝ) : ℂ) * Complex.I = ((t : ℝ) : ℂ) * Complex.I
        rw [mul_inv_cancel_left₀ hu_ne, hγ'_re, hγ'_im]
        simp
      rw [hΦ_eq]; simp [ht0]
  have hsc : IsSimplyConnected (Complex.slitRange γ)ᶜ := by
    rw [← hΦ_slit, Φ.symm.isSimplyConnected_image]; exact isSimplyConnected_compl_posImaginaryAxis
  refine ⟨γ, hγ_slit, hF_sub, hγ_slit.isOpen_compl_slitRange, hsc, fun R₀ ↦ ?_⟩
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let R : ℝ := max (max R₀ 1) ((max (|M_y| + 1) (|y₀| + 1) + M_q + 1) / ‖u‖)
  refine ⟨R, (le_max_left R₀ 1).trans (le_max_left _ _), ?_⟩
  let R' : ℝ := R * ‖u‖
  have hR'_pos : 0 < R' :=
    mul_pos (zero_lt_one.trans_le ((le_max_right R₀ 1).trans (le_max_left _ _))) hu_pos
  have hR'_large : max (|M_y| + 1) (|y₀| + 1) + M_q + 1 ≤ R' :=
    (div_le_iff₀ hu_pos).mp (le_max_right _ _)
  have hset_eq : (Complex.slitRange γ)ᶜ ∩ {z : ℂ | R < ‖z‖} =
      (fun w : ℂ ↦ u⁻¹ * w) '' {w : ℂ | R' < ‖w‖ ∧ ¬ (w.re = 0 ∧ 0 ≤ w.im)} := by
    ext z; constructor
    · rintro ⟨hz_compl, hz_norm⟩
      have hwnorm : R' < ‖u * z‖ := by
        rw [norm_mul, mul_comm ‖u‖]; exact mul_lt_mul_of_pos_right hz_norm hu_pos
      refine ⟨u * z, ⟨hwnorm, fun ⟨hwre, hwim⟩ ↦ hz_compl ?_⟩, inv_mul_cancel_left₀ hu_ne z⟩
      have hwim_eq : (u * z).im = ‖u * z‖ := by
        have h1 : ‖u * z‖ ^ 2 = (u * z).re ^ 2 + (u * z).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
        rw [hwre, zero_pow two_ne_zero, zero_add] at h1
        nlinarith [norm_nonneg (u * z), hwim]
      have hy_gt_y0 : y₀ ≤ (u * z).im := by
        linarith [le_max_right (|M_y| + 1) (|y₀| + 1), le_abs_self y₀]
      have hy_gt_My : M_y ≤ (u * z).im := by
        linarith [le_max_left (|M_y| + 1) (|y₀| + 1), le_abs_self M_y]
      refine Complex.mem_slitRange.mpr ⟨(u * z).im - y₀, sub_nonneg.mpr hy_gt_y0, ?_⟩
      have hγ'_eq : γ' ((u * z).im - y₀) = u * z :=
        Complex.ext (by rw [hγ'_re, add_sub_cancel, hq_zero_large _ hy_gt_My, hwre])
          (by rw [hγ'_im, add_sub_cancel])
      change u⁻¹ * γ' ((u * z).im - y₀) = z
      rw [hγ'_eq, inv_mul_cancel_left₀ hu_ne]
    · rintro ⟨w, ⟨hwnorm, hwnot⟩, rfl⟩
      refine ⟨fun hmem ↦ ?_, by
        simp only [Set.mem_ofPred_eq, norm_mul, norm_inv]
        rw [inv_mul_eq_div, lt_div_iff₀ hu_pos]; exact hwnorm⟩
      obtain ⟨t, ht0, ht_eq⟩ := Complex.mem_slitRange.mp hmem
      have hweq : w = γ' t := by
        simpa [γ, mul_inv_cancel_left₀ hu_ne] using (congrArg (u * ·) ht_eq).symm
      have hnorm_le : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      have hre_le : |w.re| ≤ M_q := by rw [hweq, hγ'_re]; exact hq_bound _
      have hwim_eq : w.im = y₀ + t := by rw [hweq, hγ'_im]
      rw [hwim_eq] at hnorm_le
      have him_big : max (|M_y| + 1) (|y₀| + 1) + 1 < |y₀ + t| := by linarith
      have hy_nonneg : 0 ≤ y₀ + t := by
        by_contra hlt; push Not at hlt
        rw [abs_of_neg hlt] at him_big
        linarith [le_max_right (|M_y| + 1) (|y₀| + 1), neg_abs_le y₀]
      rw [abs_of_nonneg hy_nonneg] at him_big
      have hy_ge : M_y ≤ y₀ + t := by
        linarith [le_max_left (|M_y| + 1) (|y₀| + 1), le_abs_self M_y]
      exact hwnot ⟨by rw [hweq, hγ'_re]; exact hq_zero_large _ hy_ge,
        by rw [hwim_eq]; exact hy_nonneg⟩
  rw [hset_eq]
  exact (isConnected_exterior_compl_posImaginaryAxis hR'_pos).image _
    (continuous_const.mul continuous_id).continuousOn

/-- Extraction of a single-valued analytic `n`-th root with a finite limit at infinity on a simply
connected ray-slit complement via covering-space lifting of `z ↦ z ^ n`. -/
private lemma exists_analytic_root_tendsto_on_raySlit
    {γ : ℝ → ℂ} (hγ : Complex.IsSlit γ)
    (hUsc : IsSimplyConnected (Complex.slitRange γ)ᶜ)
    (hExtConn : ∀ R₀ : ℝ, ∃ R ≥ R₀, IsConnected ((Complex.slitRange γ)ᶜ ∩ {z : ℂ | R < ‖z‖}))
    {F : ℂ → ℂ} (hFan : AnalyticOnNhd ℂ F (Complex.slitRange γ)ᶜ)
    (hFne : ∀ z ∈ (Complex.slitRange γ)ᶜ, F z ≠ 0)
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (hFlim : Tendsto F (cobounded ℂ ⊓ Filter.principal (Complex.slitRange γ)ᶜ) (𝓝 c₀))
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ (h : ℂ → ℂ) (c : ℂ),
      AnalyticOnNhd ℂ h (Complex.slitRange γ)ᶜ ∧
      (∀ z ∈ (Complex.slitRange γ)ᶜ, h z ^ n = F z) ∧
      c ^ n = c₀ ∧
      Tendsto h (cobounded ℂ ⊓ Filter.principal (Complex.slitRange γ)ᶜ) (𝓝 c) := by
  classical
  set U : Set ℂ := (Complex.slitRange γ)ᶜ
  have hUo : IsOpen U := hγ.isOpen_compl_slitRange
  have hn_ne : n ≠ 0 := by omega
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
  obtain ⟨z₀, hz₀⟩ := hUsc.isPathConnected.nonempty
  let F_sub : C(↥U, {w : ℂ // w ≠ 0}) :=
    ⟨fun z ↦ ⟨F z.1, hFne z.1 z.2⟩,
      Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hFan.continuousOn) _⟩
  let e₀ : {w : ℂ // w ≠ 0} :=
    ⟨Complex.exp (Complex.log (F z₀) / (n : ℂ)), Complex.exp_ne_zero _⟩
  have he₀ : (⟨e₀.1 ^ n, pow_ne_zero n e₀.2⟩ : {w : ℂ // w ≠ 0}) = F_sub ⟨z₀, hz₀⟩ :=
    Subtype.ext (by
      change Complex.exp (Complex.log (F z₀) / (n : ℂ)) ^ n = F z₀
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hn_c, Complex.exp_log (hFne z₀ hz₀)])
  have : SimplyConnectedSpace ↥U := hUsc
  have : LocallyPathConnectedSpace ↥U := hUo.locallyPathConnectedSpace
  obtain ⟨h_map, ⟨_, hhproj⟩, _⟩ :=
    (isCoveringMap_npow (𝕜 := ℂ) n hn_c).existsUnique_continuousMap_lifts F_sub ⟨z₀, hz₀⟩ e₀ he₀
  let h : ℂ → ℂ := fun z ↦ if hz : z ∈ U then (h_map ⟨z, hz⟩).1 else 0
  have hh_pow : ∀ z ∈ U, h z ^ n = F z := fun z hz ↦ by
    simp only [h, dite_eq_left hz]
    exact congrArg Subtype.val (congrFun hhproj ⟨z, hz⟩)
  have hh_ne : ∀ z ∈ U, h z ≠ 0 := fun z hz ↦ by
    simp only [h, dite_eq_left hz]; exact (h_map ⟨z, hz⟩).2
  have hh_cont : ContinuousOn h U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp h_map.continuous).congr fun z ↦ by simp [h, z.2]
  have hh_an : AnalyticOnNhd ℂ h U := by
    let P_fam : ℂ → Polynomial ℂ := fun z ↦ Polynomial.X ^ n - Polynomial.C (F z)
    refine TauCeti.Polynomial.analyticOnNhd_of_continuousOn_isRoot (F := P_fam) (d := n) hUo
      ?_ ?_ hh_cont ?_ ?_
    · intro i _
      by_cases hi0 : i = 0
      · subst hi0
        rw [show (fun z ↦ (P_fam z).coeff 0) = fun z ↦ -F z from
          funext fun z ↦ by simp [P_fam, Polynomial.coeff_X_pow, hn_ne.symm]]
        exact fun z hz ↦ (hFan z hz).neg
      · rw [show (fun z ↦ (P_fam z).coeff i) = fun _ ↦ if i = n then (1 : ℂ) else 0 from
          funext fun z ↦ by simp [P_fam, Polynomial.coeff_X_pow, Polynomial.coeff_C, hi0]]
        exact analyticOnNhd_const
    · intro z _; exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    · intro z hz; simp [P_fam, Polynomial.IsRoot, hh_pow z hz]
    · intro z hz
      rw [show (Polynomial.derivative (P_fam z)).eval (h z) = (n : ℂ) * h z ^ (n - 1) by
        simp [P_fam, Polynomial.derivative_X_pow]]
      exact mul_ne_zero hn_c (pow_ne_zero (n - 1) (hh_ne z hz))
  have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀
  have hclose : ∀ᶠ z in cobounded ℂ ⊓ Filter.principal U, dist (F z) c₀ < ‖c₀‖ :=
    hFlim.eventually (Metric.ball_mem_nhds c₀ hc₀_pos)
  rw [Filter.eventually_inf_principal] at hclose
  obtain ⟨R₀, hR₀⟩ := eventually_cobounded_iff_norm_gt.mp hclose
  obtain ⟨R, hR_ge, hV_conn⟩ := hExtConn R₀
  set V : Set ℂ := U ∩ {z : ℂ | R < ‖z‖}
  have hV_slit : ∀ z ∈ V, F z / c₀ ∈ Complex.slitPlane := fun z ⟨hzU, hzR⟩ ↦ by
    have hlt : ‖F z / c₀ - 1‖ < 1 := by
      rw [show F z / c₀ - 1 = (F z - c₀) / c₀ by field_simp [hc₀], norm_div, div_lt_one hc₀_pos]
      simpa only [dist_eq_norm] using hR₀ z (hR_ge.trans_lt hzR) hzU
    rw [Complex.mem_slitPlane_iff]; left
    have hre_lt : |(F z / c₀ - 1).re| < 1 := (Complex.abs_re_le_norm _).trans_lt hlt
    have hsub_re : (F z / c₀ - 1).re = (F z / c₀).re - 1 := by simp
    linarith [(abs_lt.mp hre_lt).1]
  let c₁ : ℂ := Complex.exp (Complex.log c₀ / (n : ℂ))
  have hc₁_pow : c₁ ^ n = c₀ := by
    dsimp only [c₁]; rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hn_c, Complex.exp_log hc₀]
  let g : ℂ → ℂ := fun z ↦ c₁ * Complex.exp (Complex.log (F z / c₀) / (n : ℂ))
  have hg_ne : ∀ z : ℂ, g z ≠ 0 :=
    fun _ ↦ mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hg_pow : ∀ z ∈ V, g z ^ n = F z := fun z hz ↦ by
    dsimp only [g]
    rw [mul_pow, hc₁_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn_c,
      Complex.exp_log (div_ne_zero (hFne z hz.1) hc₀), mul_div_cancel₀ _ hc₀]
  have hg_cont : ContinuousOn g V := fun z hz ↦ by
    have hlog : AnalyticAt ℂ (Complex.log ∘ fun w ↦ F w / c₀) z :=
      AnalyticAt.comp (g := Complex.log) (f := fun w ↦ F w / c₀)
        (analyticAt_clog (hV_slit z hz)) ((hFan z hz.1).div analyticAt_const hc₀)
    exact (continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
      (hlog.continuousAt.div_const (n : ℂ)))).continuousWithinAt
  let q : ℂ → ℂ := fun z ↦ h z / g z
  have hq_cont : ContinuousOn q V :=
    (hh_cont.mono Set.inter_subset_left).div hg_cont (fun z _ ↦ hg_ne z)
  have hq_pow : ∀ z ∈ V, q z ^ n = 1 := fun z hz ↦ by
    dsimp only [q]; rw [div_pow, hh_pow z hz.1, hg_pow z hz, div_self (hFne z hz.1)]
  obtain ⟨z₁, hz₁V⟩ := hV_conn.nonempty
  set ζ₀ : ℂ := q z₁
  have hq_const : ∀ z ∈ V, q z = ζ₀ := by
    let S_sub : Set ↥V := (fun x : ↥V ↦ q x.1) ⁻¹' {ζ₀}
    have hclosed : IsClosed S_sub :=
      isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hq_cont)
    have hopen : IsOpen S_sub := by
      let R_fin : Finset ℂ := (Polynomial.X ^ n - 1 : Polynomial ℂ).roots.toFinset
      have hne_poly : (Polynomial.X ^ n - 1 : Polynomial ℂ) ≠ 0 := fun h0 ↦ by
        have := congrArg (Polynomial.eval 0) h0; simp [zero_pow hn_ne] at this
      have h1 : S_sub = (fun x : ↥V ↦ q x.1) ⁻¹' (((R_fin.erase ζ₀ : Finset ℂ) : Set ℂ)ᶜ) := by
        ext x
        simp only [S_sub, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
          Finset.mem_coe, Finset.mem_erase, R_fin, Multiset.mem_toFinset,
          Polynomial.mem_roots hne_poly, Polynomial.IsRoot, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        have hqx : q x.1 ^ n - 1 = 0 := sub_eq_zero.mpr (hq_pow x.1 x.2)
        tauto
      rw [h1]
      exact (Finset.finite_toSet _).isClosed.isOpen_compl.preimage
        (continuousOn_iff_continuous_domRestrict.mp hq_cont)
    have : ConnectedSpace ↥V := isConnected_iff_connectedSpace.mp hV_conn
    rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with hemp | huniv
    · exfalso; exact Set.notMem_empty (⟨z₁, hz₁V⟩ : ↥V) (hemp ▸ (rfl : q z₁ = ζ₀))
    · exact fun z hz ↦ show (⟨z, hz⟩ : ↥V) ∈ S_sub by rw [huniv]; trivial
  refine ⟨h, ζ₀ * c₁, hh_an, hh_pow, by rw [mul_pow, hq_pow z₁ hz₁V, hc₁_pow, one_mul], ?_⟩
  have hg_lim : Tendsto (fun z ↦ ζ₀ * g z) (cobounded ℂ ⊓ Filter.principal U) (𝓝 (ζ₀ * c₁)) := by
    have hdiv_lim : Tendsto (fun z ↦ F z / c₀) (cobounded ℂ ⊓ Filter.principal U) (𝓝 1) := by
      simpa only [div_self hc₀] using hFlim.div_const c₀
    have h1_slit : (1 : ℂ) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
    have hexp_lim : Tendsto (fun z ↦ Complex.exp (Complex.log (F z / c₀) / (n : ℂ)))
        (cobounded ℂ ⊓ Filter.principal U) (𝓝 1) := by
      simpa only [Function.comp_def, Complex.log_one, zero_div, Complex.exp_zero] using
        Complex.continuous_exp.continuousAt.tendsto.comp
          ((((analyticAt_clog h1_slit).continuousAt).tendsto.comp hdiv_lim).div_const (n : ℂ))
    simpa only [g, mul_one] using
      (tendsto_const_nhds (x := ζ₀)).mul ((tendsto_const_nhds (x := c₁)).mul hexp_lim)
  refine hg_lim.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_inf_principal]
  filter_upwards [eventually_cobounded_iff_norm_gt.mpr ⟨R, fun _ hz ↦ hz⟩] with z hzR hzU
  exact ((div_eq_iff (hg_ne z)).mp (hq_const z ⟨hzU, hzR⟩)).symm

/-- Every Rose curve `R_{2m}` (`0 < |b| < a`, `m ≥ 1`) satisfies `HasFiniteSchwarzLimitAtInfty`,
with a single-valued analytic Schwarz branch on a slit complement converging to a finite complex
limit. -/
theorem hasFiniteSchwarzLimitAtInfty_roseCurvePoly {a b : ℝ} {m : ℕ}
    (hb : 0 < |b|) (hba : |b| < a) (hm : 1 ≤ m) :
    HasFiniteSchwarzLimitAtInfty (roseCurvePoly a b m) := by
  classical
  have hbc_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp hb)
  have h2m_pos : 0 < 2 * m := by omega
  let p₁ : Polynomial ℂ := Polynomial.C 2 * Polynomial.X ^ (2 * m) - Polynomial.C (b : ℂ)
  let p₂ : Polynomial ℂ :=
    Polynomial.C ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) + Polynomial.C (2 * (b : ℂ)) * Polynomial.X ^ (2 * m)
  have hp₁_ne : p₁ ≠ 0 := fun h0 ↦ by
    have h := congrArg (Polynomial.eval 0) h0; simp [p₁, zero_pow h2m_pos.ne', hbc_ne] at h
  have hp₂_ne : p₂ ≠ 0 := fun h0 ↦ by
    have h := congrArg (Polynomial.eval 0) h0
    simp only [p₂, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, zero_pow h2m_pos.ne', mul_zero, add_zero, Polynomial.eval_zero] at h
    have hab_pos : (0 : ℝ) < a ^ 2 - b ^ 2 := by
      have h1 : |b| ^ 2 < a ^ 2 := by nlinarith [abs_nonneg b]
      rw [sq_abs] at h1; linarith
    exact hab_pos.ne'
      (Complex.ofReal_eq_zero.mp (by simpa using h : (((a ^ 2 - b ^ 2 : ℝ) : ℂ)) = 0))
  let F_bad : Finset ℂ := insert 0 (p₁.roots.toFinset ∪ p₂.roots.toFinset)
  obtain ⟨γ, hγ_slit, hF_sub, _, hUsc, hExtConn⟩ := exists_raySlit_containing_finset F_bad
  set U : Set ℂ := (Complex.slitRange γ)ᶜ
  have hz_ne_zero : ∀ z ∈ U, z ≠ 0 := fun z hz h0 ↦
    hz (hF_sub (Finset.mem_coe.mpr (by rw [h0]; exact Finset.mem_insert_self 0 _)))
  have hden_ne : ∀ z ∈ U, 2 * z ^ (2 * m) - (b : ℂ) ≠ 0 := fun z hz h0 ↦
    hz (hF_sub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (by rw [Multiset.mem_toFinset, Polynomial.mem_roots hp₁_ne, Polynomial.IsRoot]
          simpa [p₁] using h0)))))
  have hrad_ne : ∀ z ∈ U, (a : ℂ) ^ 2 - (b : ℂ) ^ 2 + 2 * (b : ℂ) * z ^ (2 * m) ≠ 0 := fun z hz h0 ↦
    hz (hF_sub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (by rw [Multiset.mem_toFinset, Polynomial.mem_roots hp₂_ne, Polynomial.IsRoot]
          simpa [p₂] using h0)))))
  let F₁ : ℂ → ℂ := fun z ↦ 2 * (b : ℂ) + ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) / z ^ (2 * m)
  have hF₁_an : AnalyticOnNhd ℂ F₁ U := fun z hz ↦
    analyticAt_const.add (analyticAt_const.div (analyticAt_id.pow (2 * m))
      (pow_ne_zero (2 * m) (hz_ne_zero z hz)))
  have hF₁_ne : ∀ z ∈ U, F₁ z ≠ 0 := fun z hz h0 ↦ by
    have hmul : F₁ z * z ^ (2 * m) = 0 := by rw [h0, zero_mul]
    dsimp only [F₁] at hmul
    rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero (2 * m) (hz_ne_zero z hz))] at hmul
    exact hrad_ne z hz (by linear_combination hmul)
  have hdiv_lim : ∀ (c₀ : ℂ) (k : ℕ), 1 ≤ k →
      Tendsto (fun z : ℂ ↦ c₀ / z ^ k) (cobounded ℂ ⊓ Filter.principal U) (𝓝 0) := fun c₀ k hk ↦ by
    have hpow : Tendsto (fun z : ℂ ↦ (z ^ k)⁻¹) (cobounded ℂ ⊓ Filter.principal U) (𝓝 0) :=
      (tendsto_inv₀_cobounded.comp (tendsto_cobounded_of_norm_gt (f := fun z : ℂ ↦ z ^ k)
        fun B ↦ ⟨max B 1, fun z hz ↦ by
          rw [norm_pow]
          exact ((le_max_left B 1).trans_lt hz).trans_le
            (le_self_pow₀ ((le_max_right B 1).trans hz.le) (by omega))⟩)).mono_left inf_le_left
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := c₀)).mul hpow
  have hF₁_lim : Tendsto F₁ (cobounded ℂ ⊓ Filter.principal U) (𝓝 (2 * (b : ℂ))) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := 2 * (b : ℂ))).add (hdiv_lim _ (2 * m) (by omega))
  obtain ⟨r₁, c₁, hr₁_an, hr₁_sq, hc₁_sq, hr₁_lim⟩ :=
    exists_analytic_root_tendsto_on_raySlit hγ_slit hUsc hExtConn hF₁_an hF₁_ne
      (mul_ne_zero two_ne_zero hbc_ne) hF₁_lim (by omega : 1 ≤ 2)
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hc₁_sq; exact mul_ne_zero two_ne_zero hbc_ne hc₁_sq.symm
  let F₂ : ℂ → ℂ := fun z ↦ ((a : ℂ) / z ^ m + r₁ z) / (2 - (b : ℂ) / z ^ (2 * m))
  have hF₂_den_ne : ∀ z ∈ U, 2 - (b : ℂ) / z ^ (2 * m) ≠ 0 := fun z hz h0 ↦ by
    have h1 : (2 - (b : ℂ) / z ^ (2 * m)) * z ^ (2 * m) = 0 := by rw [h0, zero_mul]
    rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero (2 * m) (hz_ne_zero z hz))] at h1
    exact hden_ne z hz h1
  have hF₂_an : AnalyticOnNhd ℂ F₂ U := fun z hz ↦
    ((analyticAt_const.div (analyticAt_id.pow m) (pow_ne_zero m (hz_ne_zero z hz))).add
      (hr₁_an z hz)).div
      (analyticAt_const.sub (analyticAt_const.div (analyticAt_id.pow (2 * m))
        (pow_ne_zero (2 * m) (hz_ne_zero z hz)))) (hF₂_den_ne z hz)
  have hF₂_ne : ∀ z ∈ U, F₂ z ≠ 0 := fun z hz h0 ↦ by
    have hnum : (a : ℂ) / z ^ m + r₁ z = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right (hF₂_den_ne z hz)
    have hsq := hr₁_sq z hz
    rw [show r₁ z = -(a : ℂ) / z ^ m by linear_combination hnum] at hsq
    have hzm : z ^ m ≠ 0 := pow_ne_zero m (hz_ne_zero z hz)
    have hmul : (-(a : ℂ) / z ^ m) ^ 2 * z ^ (2 * m) = F₁ z * z ^ (2 * m) :=
      congrArg (· * z ^ (2 * m)) hsq
    have hlhs : (-(a : ℂ) / z ^ m) ^ 2 * z ^ (2 * m) = (a : ℂ) ^ 2 := by
      rw [show z ^ (2 * m) = (z ^ m) ^ 2 by rw [show 2 * m = m * 2 by ring, pow_mul],
        div_pow, neg_sq, div_mul_cancel₀ _ (pow_ne_zero 2 hzm)]
    have hrhs : F₁ z * z ^ (2 * m) = 2 * (b : ℂ) * z ^ (2 * m) + ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) := by
      dsimp only [F₁]; rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero (2 * m) (hz_ne_zero z hz))]
    rw [hlhs, hrhs] at hmul
    exact hden_ne z hz ((mul_eq_zero.mp (by linear_combination -hmul :
      (b : ℂ) * (2 * z ^ (2 * m) - (b : ℂ)) = 0)).resolve_left hbc_ne)
  have hF₂_lim : Tendsto F₂ (cobounded ℂ ⊓ Filter.principal U) (𝓝 (c₁ / 2)) :=
    Tendsto.div (by simpa only [zero_add] using (hdiv_lim (a : ℂ) m hm).add hr₁_lim)
      (by simpa only [sub_zero] using
        (tendsto_const_nhds (x := (2 : ℂ))).sub (hdiv_lim (b : ℂ) (2 * m) (by omega)))
      two_ne_zero
  obtain ⟨S, c, hS_an, hS_pow, _, hS_lim⟩ :=
    exists_analytic_root_tendsto_on_raySlit hγ_slit hUsc hExtConn hF₂_an hF₂_ne
      (div_ne_zero hc₁_ne two_ne_zero) hF₂_lim hm
  rw [hasFiniteSchwarzLimitAtInfty_iff]
  refine ⟨γ, S, c, hγ_slit, hS_an, fun z hz ↦ ?_, hS_lim⟩
  have hz0 : z ≠ 0 := hz_ne_zero z hz
  have hzm : z ^ m ≠ 0 := pow_ne_zero m hz0
  have hz2m : z ^ (2 * m) ≠ 0 := pow_ne_zero (2 * m) hz0
  rw [← mul_div_cancel₀ (S z) hz0]
  refine eval_complexifyRealPoly_roseCurvePoly_of_root (hden_ne z hz) (s := z ^ m * r₁ z) ?_ ?_
  · rw [mul_pow, ← pow_mul, show m * 2 = 2 * m by ring, hr₁_sq z hz]
    dsimp only [F₁]; rw [mul_add, mul_div_cancel₀ _ hz2m]; ring
  · rw [div_pow, hS_pow z hz]
    dsimp only [F₂]
    have hpow2 : z ^ (2 * m) = z ^ m * z ^ m := by rw [← pow_add]; congr 1; omega
    field_simp [hzm, hz2m, hden_ne z hz, hF₂_den_ne z hz]
    rw [hpow2]; ring

private lemma eq_C_mul_X_add_C_of_natDegree_le_one {R : Type*} [Semiring R] {f : Polynomial R}
    (hf : f.natDegree ≤ 1) :
    f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show f.natDegree < n + 2 by omega)]

private lemma coeff_quad_poly {R : Type*} [Semiring R] (c₂ c₁ c₀ : R) :
    (Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X +
      Polynomial.C c₀).coeff 2 = c₂ ∧
    (Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X +
      Polynomial.C c₀).coeff 1 = c₁ ∧
    (Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X +
      Polynomial.C c₀).coeff 0 = c₀ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp)

private lemma natDegree_quad_poly_le_two {R : Type*} [Semiring R] (c₂ c₁ c₀ : R) :
    (Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X +
      Polynomial.C c₀).natDegree ≤ 2 :=
  (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2))
      ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (by omega)))))
    (by rw [Polynomial.natDegree_C]; omega))

private lemma irreducible_toPolyInSecond_roseCurvePoly_one {a b : ℝ}
    (hb : 0 < |b|) (hba : |b| < a) :
    Irreducible
      (Complex.toPolyInSecond (2 * Complex.complexifyRealPoly (roseCurvePoly a b 1))) := by
  have hbc_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp hb)
  have hab_ne : (a : ℂ) ^ 2 - (b : ℂ) ^ 2 ≠ 0 := fun h0 ↦ by
    have h1 : (0 : ℝ) < a ^ 2 - b ^ 2 := by
      have : |b| ^ 2 < a ^ 2 := by nlinarith [abs_nonneg b]
      rw [sq_abs] at this; linarith
    exact h1.ne' (Complex.ofReal_eq_zero.mp (by simpa using h0 : (((a ^ 2 - b ^ 2 : ℝ) : ℂ)) = 0))
  set P : Polynomial (Polynomial ℂ) :=
    Complex.toPolyInSecond (2 * Complex.complexifyRealPoly (roseCurvePoly a b 1))
  set p₂ : Polynomial ℂ := Polynomial.C (2 : ℂ) * Polynomial.X ^ 2 - Polynomial.C (b : ℂ)
  set p₁ : Polynomial ℂ := Polynomial.C (-2 * (a : ℂ)) * Polynomial.X
  set p₀ : Polynomial ℂ := Polynomial.C (-(b : ℂ)) * Polynomial.X ^ 2
  have hP_eq : P = Polynomial.C p₂ * Polynomial.X ^ 2 + Polynomial.C p₁ * Polynomial.X +
      Polynomial.C p₀ := by
    dsimp only [P, p₂, p₁, p₀]; rw [complexifyRealPoly_roseCurvePoly a b 1]
    simp only [mul_one, pow_one, map_sub, map_mul, map_pow, map_ofNat, map_neg,
      Complex.toPolyInSecond_X_zero, Complex.toPolyInSecond_X_one, Complex.toPolyInSecond_C]
    ring
  obtain ⟨hP_c2, hP_c1, hP_c0⟩ := coeff_quad_poly p₂ p₁ p₀
  rw [← hP_eq] at hP_c2 hP_c1 hP_c0
  have hP_c2_ne : P.coeff 2 ≠ 0 := fun h0 ↦ by
    rw [hP_c2] at h0; have h := congrArg (Polynomial.eval 0) h0; simp [p₂, hbc_ne] at h
  have hP_deg : P.natDegree = 2 :=
    le_antisymm (hP_eq ▸ natDegree_quad_poly_le_two p₂ p₁ p₀)
      (Polynomial.le_natDegree_of_ne_zero hP_c2_ne)
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun A B hAB ↦ ?_⟩
  have hdeg_sum : A.natDegree + B.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul (fun h0 ↦ hP_ne (by rw [hAB, h0, zero_mul]))
      (fun h0 ↦ hP_ne (by rw [hAB, h0, mul_zero])), ← hAB, hP_deg]
  have hunit_of_deg0 : ∀ {F G : Polynomial (Polynomial ℂ)},
      P = F * G → F.natDegree = 0 → IsUnit F := fun {F G} hFG hF0 ↦ by
    have hFq : F = Polynomial.C (F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hF0
    set q : Polynomial ℂ := F.coeff 0
    have hq_c2 : q ∣ p₂ := ⟨G.coeff 2, by rw [← hP_c2, hFG, hFq, Polynomial.coeff_C_mul]⟩
    have hq_x2 : q ∣ Polynomial.X ^ 2 := by
      obtain ⟨r, hr⟩ := (⟨G.coeff 0, by rw [← hP_c0, hFG, hFq, Polynomial.coeff_C_mul]⟩ : q ∣ p₀)
      refine ⟨Polynomial.C (-(b : ℂ)⁻¹) * r, ?_⟩
      have h1 : Polynomial.C (-(b : ℂ)⁻¹) * p₀ = Polynomial.C (-(b : ℂ)⁻¹) * (q * r) :=
        congrArg _ hr
      dsimp only [p₀] at h1
      rw [← mul_assoc, ← map_mul, show -(b : ℂ)⁻¹ * -(b : ℂ) = 1 by field_simp [hbc_ne],
        map_one, one_mul] at h1
      rw [h1]; ring
    have hq_b : q ∣ Polynomial.C (b : ℂ) := by
      rw [show Polynomial.C (b : ℂ) = Polynomial.C (2 : ℂ) * Polynomial.X ^ 2 - p₂ by
        dsimp only [p₂]; ring]
      exact dvd_sub (dvd_mul_of_dvd_right hq_x2 _) hq_c2
    rw [hFq]
    exact (isUnit_of_dvd_unit hq_b (Polynomial.isUnit_C.mpr (IsUnit.mk0 (b : ℂ) hbc_ne))).map _
  by_cases hA0 : A.natDegree = 0
  · exact Or.inl (hunit_of_deg0 hAB hA0)
  by_cases hB0 : B.natDegree = 0
  · exact Or.inr (hunit_of_deg0 (by rw [hAB, mul_comm]) hB0)
  exfalso
  set a₁ := A.coeff 1; set a₀ := A.coeff 0; set b₁ := B.coeff 1; set b₀ := B.coeff 0
  have hmul_eq : P = Polynomial.C (a₁ * b₁) * Polynomial.X ^ 2 +
      Polynomial.C (a₁ * b₀ + a₀ * b₁) * Polynomial.X + Polynomial.C (a₀ * b₀) := by
    rw [hAB]; conv_lhs =>
      rw [eq_C_mul_X_add_C_of_natDegree_le_one (by omega : A.natDegree ≤ 1),
        eq_C_mul_X_add_C_of_natDegree_le_one (by omega : B.natDegree ≤ 1)]
    simp only [map_mul, map_add]; ring
  obtain ⟨hc2, hc1, hc0⟩ := coeff_quad_poly (a₁ * b₁) (a₁ * b₀ + a₀ * b₁) (a₀ * b₀)
  rw [← hmul_eq, hP_c2] at hc2; rw [← hmul_eq, hP_c1] at hc1; rw [← hmul_eq, hP_c0] at hc0
  set D : Polynomial ℂ := a₁ * b₀ - a₀ * b₁
  have hD_sq : D ^ 2 = Polynomial.X ^ 2 *
      (Polynomial.C (8 * (b : ℂ)) * Polynomial.X ^ 2 +
        Polynomial.C (4 * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2))) := by
    rw [show D ^ 2 = (a₁ * b₀ + a₀ * b₁) ^ 2 - 4 * (a₁ * b₁) * (a₀ * b₀) by dsimp only [D]; ring,
      ← hc1, ← hc2, ← hc0]
    dsimp only [p₂, p₁, p₀]; simp only [map_mul, map_sub, map_pow, map_neg, map_ofNat]; ring
  have hD0 : D.eval 0 = 0 := sq_eq_zero_iff.mp (by
    simpa [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, zero_pow two_ne_zero] using
      congrArg (Polynomial.eval 0) hD_sq)
  obtain ⟨E, hE⟩ := Polynomial.dvd_iff_isRoot.mpr hD0
  rw [Polynomial.C_0, sub_zero] at hE
  have hE_sq : E ^ 2 = Polynomial.C (8 * (b : ℂ)) * Polynomial.X ^ 2 +
      Polynomial.C (0 : ℂ) * Polynomial.X + Polynomial.C (4 * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2)) := by
    rw [hE, mul_pow] at hD_sq
    simpa [Polynomial.C_0] using mul_left_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero) hD_sq
  obtain ⟨hE2_c2, hE2_c1, hE2_c0⟩ :=
    coeff_quad_poly (8 * (b : ℂ)) (0 : ℂ) (4 * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2))
  rw [← hE_sq] at hE2_c2 hE2_c1 hE2_c0
  have hE2_deg : (E ^ 2).natDegree = 2 :=
    le_antisymm (hE_sq ▸ natDegree_quad_poly_le_two _ _ _)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hE2_c2]; exact mul_ne_zero (by norm_num) hbc_ne))
  rw [Polynomial.natDegree_pow] at hE2_deg
  have hE2_exp : E ^ 2 = Polynomial.C (E.coeff 1 ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (2 * E.coeff 1 * E.coeff 0) * Polynomial.X + Polynomial.C (E.coeff 0 ^ 2) := by
    conv_lhs => rw [eq_C_mul_X_add_C_of_natDegree_le_one (by omega : E.natDegree ≤ 1)]
    simp only [map_pow, map_mul, map_ofNat]; ring
  obtain ⟨he2, he1, he0⟩ :=
    coeff_quad_poly (E.coeff 1 ^ 2) (2 * E.coeff 1 * E.coeff 0) (E.coeff 0 ^ 2)
  rw [← hE2_exp, hE2_c2] at he2; rw [← hE2_exp, hE2_c1] at he1; rw [← hE2_exp, hE2_c0] at he0
  have he1_ne : E.coeff 1 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at he2; exact mul_ne_zero (by norm_num) hbc_ne he2
  have he0_ne : E.coeff 0 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at he0; exact mul_ne_zero (by norm_num) hab_ne he0
  exact mul_ne_zero (mul_ne_zero two_ne_zero he1_ne) he0_ne he1.symm

/-- The Rose curve `R_2 : (x ^ 2 + y ^ 2) ^ 2 - a (x ^ 2 + y ^ 2) - b (x ^ 2 - y ^ 2) = 0` is
defined by an irreducible real polynomial for all `0 < |b| < a`. -/
theorem irreducible_roseCurvePoly_one {a b : ℝ} (hb : 0 < |b|) (hba : |b| < a) :
    Irreducible (roseCurvePoly a b 1) := by
  have h2Q_irr : Irreducible (2 * Complex.complexifyRealPoly (roseCurvePoly a b 1)) :=
    (MulEquiv.irreducible_iff Complex.toPolyInSecond.toMulEquiv).mp
      (irreducible_toPolyInSecond_roseCurvePoly_one hb hba)
  have h2_unit : IsUnit (2 : MvPolynomial (Fin 2) ℂ) := by
    simpa only [map_ofNat] using
      (IsUnit.mk0 (2 : ℂ) two_ne_zero).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)
  have hassoc : Associated (Complex.complexifyRealPoly (roseCurvePoly a b 1))
      (2 * Complex.complexifyRealPoly (roseCurvePoly a b 1)) :=
    ⟨h2_unit.unit, by rw [IsUnit.unit_spec, mul_comm]⟩
  have hQ_irr : Irreducible (Complex.complexifyRealPoly (roseCurvePoly a b 1)) :=
    hassoc.irreducible_iff.mpr h2Q_irr
  have hunit_of_comp : ∀ {R : MvPolynomial (Fin 2) ℝ},
      IsUnit (Complex.complexifyRealPoly R) → IsUnit R := fun {R} hu ↦ by
    obtain ⟨c, hc_unit, hceq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    let r₀ : ℝ := MvPolynomial.eval ![0, 0] R
    have hcr₀ : c = (r₀ : ℂ) := by
      have h1 := congrArg (MvPolynomial.eval ![0, 0]) hceq
      have h2 := Complex.eval_complexifyRealPoly R 0
      simp only [map_zero, Complex.zero_re, Complex.zero_im] at h2
      rw [h2, MvPolynomial.eval_C] at h1; exact h1.symm
    have hR_eq : R = MvPolynomial.C r₀ :=
      Complex.complexifyRealPoly_injective (by rw [hceq, hcr₀, Complex.complexifyRealPoly_C])
    rw [hR_eq]
    exact (IsUnit.mk0 r₀ fun h0 ↦ hc_unit.ne_zero (by rw [hcr₀, h0, Complex.ofReal_zero])).map _
  refine ⟨fun hu ↦ hQ_irr.not_isUnit (hu.map Complex.complexifyRealPolyHom), fun F G hFG ↦ ?_⟩
  rcases hQ_irr.isUnit_or_isUnit (by rw [hFG, Complex.complexifyRealPoly_mul]) with hF | hG
  · exact Or.inl (hunit_of_comp hF)
  · exact Or.inr (hunit_of_comp hG)

/-! ### Section 4: Exponential and Weierstrass `℘` Examples -/

/-- The real axis does not satisfy condition `(1.1)` (`HasFiniteSchwarzLimitAtInfty`). -/
theorem not_hasFiniteSchwarzLimitAtInfty_realAxisPoly :
    ¬ HasFiniteSchwarzLimitAtInfty Complex.realAxisPoly := by
  intro h
  apply not_hasFiniteSchwarzLimitAtInfty_lineThroughPoly (z₁ := 0) (z₂ := 1) zero_ne_one
  rw [hasFiniteSchwarzLimitAtInfty_iff] at h ⊢
  obtain ⟨γ, S, c, hγ, hSan, hQ, hlim⟩ := h
  refine ⟨γ, S, c, hγ, hSan, fun z hz ↦ ?_, hlim⟩
  have hpoly : Complex.lineThroughPoly 0 1 = -Complex.realAxisPoly := by
    rw [Complex.lineThroughPoly_def, Complex.realAxisPoly_def]; simp
  rw [hpoly, ← Complex.complexifyRealPolyHom_apply, map_neg, Complex.complexifyRealPolyHom_apply,
    map_neg, hQ z hz, neg_zero]

/-- The exponential function `Complex.exp` is a transcendental meromorphic function in class `W`
mapping the real axis into the positive real half-line (contained in `realAxisPoly`), while the
real axis fails `HasFiniteSchwarzLimitAtInfty`. -/
theorem example_exp_realAxis :
    IsTranscendentalMeromorphic Complex.exp ∧
    IsInClassW Complex.exp ∧
    (∀ z ∈ Complex.realPolyZeroLocus Complex.realAxisPoly,
      Complex.exp z ∈ Complex.realPolyZeroLocus Complex.realAxisPoly ∧ 0 < (Complex.exp z).re) ∧
    ¬ HasFiniteSchwarzLimitAtInfty Complex.realAxisPoly := by
  refine ⟨?_, ?_, ?_, not_hasFiniteSchwarzLimitAtInfty_realAxisPoly⟩
  · rw [isTranscendentalMeromorphic_iff]
    exact ⟨fun z ↦ (analyticAt_id.cexp).meromorphicAt, Complex.not_isRationalFunction_exp⟩
  · rw [isInClassW_iff]
    refine Or.inr (Or.inl ?_)
    rw [isRationalOfExp_iff]
    exact ⟨RatFunc.X, 1, one_ne_zero,
      Filter.Eventually.of_forall fun z ↦ by simp [ValueDistribution.evalRatFunc_X]⟩
  · intro z hz
    rw [Complex.mem_realPolyZeroLocus_realAxisPoly] at hz ⊢
    rw [show z = (z.re : ℂ) from Complex.ext rfl hz, ← Complex.ofReal_exp, Complex.ofReal_im,
      Complex.ofReal_re]
    exact ⟨rfl, Real.exp_pos z.re⟩

private noncomputable def conjPeriodPair (L : PeriodPair) : PeriodPair where
  ω₁ := starRingEnd ℂ L.ω₁
  ω₂ := starRingEnd ℂ L.ω₂
  indep := by
    have hcomp : (Complex.conjAe.toLinearEquiv : ℂ → ℂ) ∘ ![L.ω₁, L.ω₂] =
        ![starRingEnd ℂ L.ω₁, starRingEnd ℂ L.ω₂] := by ext i; fin_cases i <;> rfl
    rw [← hcomp]
    exact L.indep.map' Complex.conjAe.toLinearMap Complex.conjAe.toLinearEquiv.ker

private lemma mem_lattice_conjPeriodPair_iff (L : PeriodPair) (x : ℂ) :
    x ∈ (conjPeriodPair L).lattice ↔ starRingEnd ℂ x ∈ L.lattice := by
  rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  constructor <;> rintro ⟨m, n, h⟩ <;> refine ⟨m, n, ?_⟩ <;>
    simpa [conjPeriodPair, map_add, map_mul, map_intCast] using congrArg (starRingEnd ℂ) h

private noncomputable def conjLatticeEquiv (L : PeriodPair) :
    L.lattice ≃ (conjPeriodPair L).lattice where
  toFun := fun l ↦ ⟨starRingEnd ℂ l.1, (mem_lattice_conjPeriodPair_iff L _).mpr (by simp)⟩
  invFun := fun l ↦ ⟨starRingEnd ℂ l.1, (mem_lattice_conjPeriodPair_iff L _).mp l.2⟩
  left_inv := fun l ↦ Subtype.ext (Complex.conj_conj l.1)
  right_inv := fun l ↦ Subtype.ext (Complex.conj_conj l.1)

private lemma conjPeriodPair_G (L : PeriodPair) (n : ℕ) :
    (conjPeriodPair L).G n = starRingEnd ℂ (L.G n) := by
  change ∑' l : (conjPeriodPair L).lattice, (l.1 ^ n)⁻¹ =
    Complex.conjCLE (∑' l : L.lattice, (l.1 ^ n)⁻¹)
  rw [Complex.conjCLE.map_tsum, ← (conjLatticeEquiv L).tsum_eq]
  congr 1 with l; simp [conjLatticeEquiv]

private lemma conjPeriodPair_g₂ (L : PeriodPair) :
    (conjPeriodPair L).g₂ = starRingEnd ℂ L.g₂ := by
  change 60 * (conjPeriodPair L).G 4 = starRingEnd ℂ (60 * L.G 4)
  rw [conjPeriodPair_G, map_mul, map_ofNat]

private lemma conjPeriodPair_g₃ (L : PeriodPair) :
    (conjPeriodPair L).g₃ = starRingEnd ℂ L.g₃ := by
  change 140 * (conjPeriodPair L).G 6 = starRingEnd ℂ (140 * L.G 6)
  rw [conjPeriodPair_G, map_mul, map_ofNat]

private lemma conjPeriodPair_weierstrassP (L : PeriodPair) (z : ℂ) :
    (conjPeriodPair L).weierstrassP (starRingEnd ℂ z) = starRingEnd ℂ (L.weierstrassP z) := by
  have h1 : HasSum (fun l : L.lattice ↦ Complex.conjCLE (1 / (z - l.1) ^ 2 - 1 / l.1 ^ 2))
      (Complex.conjCLE (L.weierstrassP z)) :=
    (L.hasSum_weierstrassP z).map Complex.conjCLE.toAddMonoidHom Complex.conjCLE.continuous
  have h2 : HasSum (fun l : (conjPeriodPair L).lattice ↦
      1 / (starRingEnd ℂ z - l.1) ^ 2 - 1 / l.1 ^ 2)
      (starRingEnd ℂ (L.weierstrassP z)) := by
    rw [← (conjLatticeEquiv L).hasSum_iff]
    exact h1.congr_fun fun l ↦ by simp [conjLatticeEquiv]
  exact ((conjPeriodPair L).hasSum_weierstrassP (starRingEnd ℂ z)).unique h2

/-- If a `PeriodPair` has real invariants `g₂, g₃ ∈ ℝ`, then its Weierstrass `℘` function is a
real function: `℘[L](conj z) = conj (℘[L](z))` for all `z : ℂ`. -/
theorem weierstrassP_conj_of_real_invariants (L : PeriodPair)
    (hg₂ : L.g₂.im = 0) (hg₃ : L.g₃.im = 0) (z : ℂ) :
    L.weierstrassP (starRingEnd ℂ z) = starRingEnd ℂ (L.weierstrassP z) := by
  have hP_eq : (conjPeriodPair L).weierstrassP = L.weierstrassP :=
    PeriodPair.weierstrassP_eq_of_lattice_eq (PeriodPair.lattice_eq_iff_g₂_eq_and_g₃_eq.mpr
      ⟨by rw [conjPeriodPair_g₂, Complex.conj_eq_iff_im.mpr hg₂],
       by rw [conjPeriodPair_g₃, Complex.conj_eq_iff_im.mpr hg₃]⟩)
  conv_lhs => rw [← hP_eq]
  exact conjPeriodPair_weierstrassP L z

/-- A Weierstrass `℘` function with real invariants `g₂, g₃ ∈ ℝ` maps the real axis into the real
axis. -/
theorem weierstrassP_maps_realAxis_of_real_invariants (L : PeriodPair)
    (hg₂ : L.g₂.im = 0) (hg₃ : L.g₃.im = 0) :
    ∀ z ∈ Complex.realPolyZeroLocus Complex.realAxisPoly,
      L.weierstrassP z ∈ Complex.realPolyZeroLocus Complex.realAxisPoly := by
  intro z hz
  rw [Complex.mem_realPolyZeroLocus_realAxisPoly] at hz ⊢
  exact Complex.conj_eq_iff_im.mp (by
    rw [← weierstrassP_conj_of_real_invariants L hg₂ hg₃ z, Complex.conj_eq_iff_im.mpr hz])

/-- Every Weierstrass `℘` function is a transcendental meromorphic function on `ℂ` (it has
infinitely many poles, namely the lattice `L.lattice`). -/
theorem isTranscendentalMeromorphic_weierstrassP (L : PeriodPair) :
    IsTranscendentalMeromorphic L.weierstrassP := by
  rw [isTranscendentalMeromorphic_iff]
  refine ⟨L.meromorphic_weierstrassP, fun hrat ↦ ?_⟩
  rw [ValueDistribution.isRationalFunction_def] at hrat
  obtain ⟨r, hr⟩ := hrat
  have hsub : (L.lattice : Set ℂ) ⊆
      {z : ℂ | meromorphicOrderAt (ValueDistribution.evalRatFunc r) z < 0} := fun l hl ↦ by
    change meromorphicOrderAt (ValueDistribution.evalRatFunc r) l < 0
    rw [← meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hr l),
      L.order_weierstrassP l hl]
    decide
  have hfin : (L.lattice : Set ℂ).Finite :=
    (ValueDistribution.finite_poles_evalRatFunc r).subset hsub
  have hω₁_ne : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero (0 : Fin 2)
  have hinj : Function.Injective (fun n : ℤ ↦ (n : ℂ) * L.ω₁) := fun _ _ hmn ↦
    Int.cast_injective (mul_right_cancel₀ hω₁_ne hmn)
  exact (Set.infinite_range_of_injective hinj) (hfin.subset (by
    rintro _ ⟨n, rfl⟩; exact PeriodPair.mem_lattice.mpr ⟨n, 0, by simp⟩))

/-- Every Weierstrass `℘` function belongs to Weierstrass's class `W`. -/
theorem isInClassW_weierstrassP (L : PeriodPair) :
    IsInClassW L.weierstrassP := by
  rw [isInClassW_iff]
  exact Or.inl (isEllipticFunction_of_periodic L.meromorphic_weierstrassP L
    fun ω hω ↦ L.periodic_weierstrassP ⟨ω, hω⟩)

/-- The canonical square period lattice `ℤ + i ℤ` generated by `ω₁ = 1` and `ω₂ = I`. -/
noncomputable def squarePeriodPair : PeriodPair where
  ω₁ := 1
  ω₂ := Complex.I
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    exact ⟨by simpa [Complex.real_smul] using congrArg Complex.re hab,
      by simpa [Complex.real_smul] using congrArg Complex.im hab⟩

/-- First period of `squarePeriodPair` is `1`. -/
@[simp]
theorem squarePeriodPair_ω₁ : squarePeriodPair.ω₁ = 1 := by rfl

/-- Second period of `squarePeriodPair` is `Complex.I`. -/
@[simp]
theorem squarePeriodPair_ω₂ : squarePeriodPair.ω₂ = Complex.I := by rfl

private lemma conjPeriodPair_squarePeriodPair_lattice :
    (conjPeriodPair squarePeriodPair).lattice = squarePeriodPair.lattice := by
  ext x
  rw [mem_lattice_conjPeriodPair_iff, PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  constructor <;> rintro ⟨m, n, h⟩ <;> refine ⟨m, -n, ?_⟩ <;>
    simpa [map_add, map_mul, map_intCast, Complex.conj_I] using congrArg (starRingEnd ℂ) h

/-- The invariant `g₂` of the square lattice `ℤ + i ℤ` is real (`g₂.im = 0`). -/
theorem squarePeriodPair_g₂_im : squarePeriodPair.g₂.im = 0 :=
  Complex.conj_eq_iff_im.mp ((conjPeriodPair_g₂ squarePeriodPair).symm.trans
    (PeriodPair.g₂_eq_and_g₃_eq_of_lattice_eq conjPeriodPair_squarePeriodPair_lattice).1)

/-- The invariant `g₃` of the square lattice `ℤ + i ℤ` is real (`g₃.im = 0`). -/
theorem squarePeriodPair_g₃_im : squarePeriodPair.g₃.im = 0 :=
  Complex.conj_eq_iff_im.mp ((conjPeriodPair_g₃ squarePeriodPair).symm.trans
    (PeriodPair.g₂_eq_and_g₃_eq_of_lattice_eq conjPeriodPair_squarePeriodPair_lattice).2)

/-- Concrete Weierstrass elliptic witness: `℘[squarePeriodPair]` is a transcendental meromorphic
function in class `W` mapping the real axis into the real axis, with analytic points on the real
axis (such as `1 / 2`). -/
theorem example_weierstrassP_realAxis :
    IsTranscendentalMeromorphic squarePeriodPair.weierstrassP ∧
    IsInClassW squarePeriodPair.weierstrassP ∧
    (∀ z ∈ Complex.realPolyZeroLocus Complex.realAxisPoly,
      squarePeriodPair.weierstrassP z ∈ Complex.realPolyZeroLocus Complex.realAxisPoly) ∧
    (∃ z ∈ Complex.realPolyZeroLocus Complex.realAxisPoly,
      AnalyticAt ℂ squarePeriodPair.weierstrassP z) := by
  refine ⟨isTranscendentalMeromorphic_weierstrassP squarePeriodPair,
    isInClassW_weierstrassP squarePeriodPair,
    weierstrassP_maps_realAxis_of_real_invariants squarePeriodPair
      squarePeriodPair_g₂_im squarePeriodPair_g₃_im,
    ⟨1 / 2, by rw [Complex.mem_realPolyZeroLocus_realAxisPoly]; simp,
      squarePeriodPair.analyticOnNhd_weierstrassP (1 / 2)
        (by simpa [squarePeriodPair_ω₁] using squarePeriodPair.ω₁_div_two_notMem_lattice)⟩⟩

end Papers.arxiv_2204_06753
