module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahim Kargar, Oona Rainio, Matti Vuorinen,
   "Landen transformations applied to approximation", arXiv:2212.09336,
   https://arxiv.org/abs/2212.09336. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2212_09336.LandenSequence
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import PaperLib.Analysis.Calculus.MonotoneRatio.LHopital
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Relation

/-!
# The Grötzsch Ring Modulus, Functional Identities, and Elementary Bounds

This module formalizes the Grötzsch ring modulus $\mu(r)$, its inverse $\mu^{-1}(y)$, its
Landen and complementary functional identities, its derivative and monotonicity properties, and
the tabulated elementary lower and upper bounds $u_j, v_k$ and their inverses from Section 2
(and Lemma 3.1(1)) of Rahim Kargar, Oona Rainio, and Matti Vuorinen, *Landen transformations
applied to approximation* (`arXiv:2212.09336`).

## Main declarations

* `Papers.arxiv_2212_09336.grotzschMu`: the Grötzsch ring modulus
  $\mu(r) = \frac{\pi}{2}\frac{\mathcal{K}(r')}{\mathcal{K}(r)}$ for $r' = \sqrt{1 - r^2}$
  (`\eqref{muDef}`).
* `Papers.arxiv_2212_09336.grotzschMu_pos`,
  `Papers.arxiv_2212_09336.strictAntiOn_grotzschMu`,
  `Papers.arxiv_2212_09336.continuousOn_grotzschMu`,
  `Papers.arxiv_2212_09336.tendsto_grotzschMu_nhdsGT_zero`,
  `Papers.arxiv_2212_09336.tendsto_grotzschMu_nhdsLT_one`,
  `Papers.arxiv_2212_09336.grotzschMuHomeomorph`,
  `Papers.arxiv_2212_09336.grotzschMuInv`: basic order, continuity, boundary limits, the
  decreasing homeomorphism $\mu : (0, 1) \simeq_t (0, \infty)$, and its inverse $\mu^{-1}$.
* `Papers.arxiv_2212_09336.grotzschMu_landenStepUp`,
  `Papers.arxiv_2212_09336.grotzschMu_landenStepDown`,
  `Papers.arxiv_2212_09336.grotzschMu_eq_two_zpow_mul`,
  `Papers.arxiv_2212_09336.grotzschMu_mul_compl`,
  `Papers.arxiv_2212_09336.grotzschMuInv_sq_add_sq`: Landen functional identities
  (`\eqref{two iden for mu}`, `\eqref{mu(r)=2 p mu}`) and complementary identities
  $\mu(r)\mu(r') = \pi^2 / 4$ and $\mu^{-1}(y)^2 + \mu^{-1}(\pi^2 / (4y))^2 = 1$.
* `Papers.arxiv_2212_09336.hasDerivAt_grotzschMu`,
  `Papers.arxiv_2212_09336.strictAntiOn_grotzschMu_add_log`,
  `Papers.arxiv_2212_09336.strictMonoOn_grotzschMu_div_log_inv`: derivative
  $\mu'(r) = -\pi^2 / (4 r (1 - r^2) \mathcal{K}(r)^2)$, strict antitonicity of
  $\mu(r) + \log r$ onto $(0, \log 4)$ (Lemma 3.1(1)), and strict monotonicity of
  $\mu(r) / \log(1 / r)$.
* `Papers.arxiv_2212_09336.lowerBoundU1`–`lowerBoundU5`,
  `Papers.arxiv_2212_09336.upperBoundV1`–`upperBoundV3`, and their tabulated inverses
  `lowerBoundU1Inv`, `lowerBoundU3Inv`–`lowerBoundU5Inv`, `upperBoundV1Inv`–`upperBoundV3Inv`:
  the inequalities `\eqref{bounds for mu-1}`, `\eqref{bounds for mu-2}`, and Tables 2–4.
* `Papers.arxiv_2212_09336.strictMonoOn_upperBoundV2_div_grotzschMu`,
  `Papers.arxiv_2212_09336.strictMonoOn_grotzschMu_div_lowerBoundU1`: monotonicity of the ratios
  $v_2(r) / \mu(r)$ and $\mu(r) / u_1(r)$ on $(0, 1)$.

## Source correspondence

* `pafa-KRV20240520.tex`:
  * Lines 418–436 (`\eqref{muDef}`, `\eqref{two iden for mu}`, `\eqref{mu(r)=2 p mu}`):
    `grotzschMu`, `grotzschMuHomeomorph`, `grotzschMuInv`, `grotzschMu_landenStepUp`,
    `grotzschMu_landenStepDown`, `grotzschMu_eq_two_zpow_mul`, `grotzschMu_mul_compl`.
  * Line 467: `grotzschMuInv_sq_add_sq`.
  * Lines 472–554 (`\eqref{bounds for mu-1}`, `\eqref{bounds for mu-2}`, Tables 2–4):
    `lowerBoundU1`–`lowerBoundU5`, `upperBoundV1`–`upperBoundV3`, tabulated inverses, and
    inequalities.
  * Lines 618–621: `strictMonoOn_upperBoundV2_div_grotzschMu`,
    `strictMonoOn_grotzschMu_div_lowerBoundU1`.
  * Lines 664–678 (Lemma 3.1(1)): `strictAntiOn_grotzschMu_add_log`, `image_grotzschMu_add_log`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_09336

open _root_.Real Filter Set TauCeti.Real
open scoped Topology

private lemma sq_lt_one_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : r ^ 2 < 1 := by
  nlinarith [hr.1, hr.2]

private lemma compl_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : √(1 - r ^ 2) ∈ Ioo (0 : ℝ) 1 := by
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  refine ⟨sqrt_pos.2 h1r2, ?_⟩
  calc √(1 - r ^ 2) < √1 := sqrt_lt_sqrt h1r2.le (by nlinarith [hr.1])
    _ = 1 := sqrt_one

private lemma compl_compl {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : √(1 - √(1 - r ^ 2) ^ 2) = r := by
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  rw [sq_sqrt h1r2.le, sub_sub_cancel, sqrt_sq hr.1.le]

/-! ### Definition, order properties, continuity, and homeomorphism -/

/-- The Grötzsch ring modulus $\mu(r) = \frac{\pi}{2}\frac{\mathcal{K}(r')}{\mathcal{K}(r)}$,
where $r' = \sqrt{1 - r^2}$ (`\eqref{muDef}`). -/
noncomputable def grotzschMu (r : ℝ) : ℝ :=
  (π / 2) * (legendreK √(1 - r ^ 2) / legendreK r)

theorem grotzschMu_def (r : ℝ) :
    grotzschMu r = (π / 2) * (legendreK √(1 - r ^ 2) / legendreK r) := rfl

/-- $\mu(r) > 0$ for all $r \in (0, 1)$. -/
theorem grotzschMu_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < grotzschMu r := by
  have hK : 0 < legendreK r := legendreK_pos (sq_lt_one_of_mem_Ioo hr)
  have hK' : 0 < legendreK √(1 - r ^ 2) := legendreK_pos (sq_lt_one_of_mem_Ioo (compl_mem_Ioo hr))
  rw [grotzschMu_def]; positivity

/-- $\mu$ is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_grotzschMu : StrictAntiOn grotzschMu (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy; have hx' := compl_mem_Ioo hx; have hy' := compl_mem_Ioo hy
  have hKx : 0 < legendreK x := legendreK_pos (sq_lt_one_of_mem_Ioo hx)
  have hKx' : 0 < legendreK √(1 - x ^ 2) := legendreK_pos (sq_lt_one_of_mem_Ioo hx')
  have hK_lt : legendreK x < legendreK y :=
    strictMonoOn_legendreK ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy
  have hc_lt : √(1 - y ^ 2) < √(1 - x ^ 2) :=
    sqrt_lt_sqrt (by nlinarith [hy.1, hy.2]) (by nlinarith [hx.1, hy.1])
  have hK'_lt : legendreK √(1 - y ^ 2) < legendreK √(1 - x ^ 2) :=
    strictMonoOn_legendreK ⟨hy'.1.le, hy'.2⟩ ⟨hx'.1.le, hx'.2⟩ hc_lt
  rw [grotzschMu_def, grotzschMu_def]
  exact mul_lt_mul_of_pos_left (div_lt_div₀ hK'_lt hK_lt.le hKx'.le hKx) (by positivity)

private lemma grotzschMu_lt_grotzschMu_iff {a b : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    grotzschMu a < grotzschMu b ↔ b < a :=
  ⟨fun h ↦ not_le.1 fun hle ↦ hle.eq_or_lt.elim (fun e ↦ by subst e; exact lt_irrefl _ h)
    (fun hlt ↦ lt_asymm h (strictAntiOn_grotzschMu ha hb hlt)),
   fun h ↦ strictAntiOn_grotzschMu hb ha h⟩

/-- $\mu$ is continuous on $(0, 1)$. -/
theorem continuousOn_grotzschMu : ContinuousOn grotzschMu (Ioo (0 : ℝ) 1) := by
  unfold grotzschMu
  have hK : ContinuousOn legendreK (Ioo (0 : ℝ) 1) :=
    continuousOn_legendreK.mono fun r hr ↦ sq_lt_one_of_mem_Ioo hr
  have hc : ContinuousOn (fun r : ℝ ↦ √(1 - r ^ 2)) (Ioo (0 : ℝ) 1) := by fun_prop
  have hK' : ContinuousOn (fun r : ℝ ↦ legendreK √(1 - r ^ 2)) (Ioo (0 : ℝ) 1) :=
    continuousOn_legendreK.comp hc fun r hr ↦ sq_lt_one_of_mem_Ioo (compl_mem_Ioo hr)
  exact continuousOn_const.mul
    (hK'.div hK fun r hr ↦ (legendreK_pos (sq_lt_one_of_mem_Ioo hr)).ne')

private lemma tendsto_compl_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝 0) (𝓝 √(1 - 0 ^ 2)) :=
      (by fun_prop : Continuous fun r : ℝ ↦ √(1 - r ^ 2)).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr; exact (compl_mem_Ioo hr).2

private lemma tendsto_compl_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝[<] 1) (𝓝 0) := by
  have h : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2)) (𝓝 1) (𝓝 √(1 - 1 ^ 2)) :=
    (by fun_prop : Continuous fun r : ℝ ↦ √(1 - r ^ 2)).tendsto 1
  simpa using h.mono_left nhdsWithin_le_nhds

private lemma tendsto_legendreK_nhdsGT_zero : Tendsto legendreK (𝓝[>] 0) (𝓝 (π / 2)) := by
  have hc : ContinuousAt legendreK 0 := continuousOn_legendreK.continuousAt
    (isOpen_lt (continuous_pow 2) continuous_const |>.mem_nhds (by norm_num : (0 : ℝ) ^ 2 < 1))
  simpa [legendreK_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- $\lim_{r \to 0^+} \mu(r) = +\infty$. -/
theorem tendsto_grotzschMu_nhdsGT_zero : Tendsto grotzschMu (𝓝[>] 0) atTop := by
  have hK' : Tendsto (fun r : ℝ ↦ legendreK √(1 - r ^ 2)) (𝓝[>] 0) atTop :=
    tendsto_legendreK_nhdsLT_one.comp tendsto_compl_nhdsGT_zero
  have hdiv : Tendsto (fun r : ℝ ↦ legendreK √(1 - r ^ 2) / legendreK r) (𝓝[>] 0) atTop := by
    simp_rw [div_eq_mul_inv]
    exact Tendsto.atTop_mul_pos (inv_pos.2 pi_div_two_pos) hK'
      (tendsto_legendreK_nhdsGT_zero.inv₀ pi_div_two_pos.ne')
  unfold grotzschMu; exact hdiv.const_mul_atTop pi_div_two_pos

/-- $\lim_{r \to 1^-} \mu(r) = 0$. -/
theorem tendsto_grotzschMu_nhdsLT_one : Tendsto grotzschMu (𝓝[<] 1) (𝓝 0) := by
  have hK'0 : Tendsto (fun r : ℝ ↦ legendreK √(1 - r ^ 2)) (𝓝[<] 1) (𝓝 (π / 2)) := by
    have hc : ContinuousAt legendreK 0 := continuousOn_legendreK.continuousAt
      (isOpen_lt (continuous_pow 2) continuous_const |>.mem_nhds (by norm_num : (0 : ℝ) ^ 2 < 1))
    simpa [legendreK_zero, Function.comp_def] using hc.tendsto.comp tendsto_compl_nhdsLT_one
  have hKinv : Tendsto (fun r : ℝ ↦ (legendreK r)⁻¹) (𝓝[<] 1) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_legendreK_nhdsLT_one
  have hmul : Tendsto (fun r : ℝ ↦ (π / 2) * (legendreK √(1 - r ^ 2) * (legendreK r)⁻¹))
      (𝓝[<] 1) (𝓝 ((π / 2) * ((π / 2) * 0))) := tendsto_const_nhds.mul (hK'0.mul hKinv)
  unfold grotzschMu; simpa [div_eq_mul_inv, mul_assoc] using hmul

/-- Surjectivity of $\mu$ onto $(0, \infty)$. -/
theorem exists_grotzschMu_eq {y : ℝ} (hy : 0 < y) : ∃ r ∈ Ioo (0 : ℝ) 1, grotzschMu r = y := by
  obtain ⟨a, ha_gt, ha_mem⟩ :=
    ((tendsto_grotzschMu_nhdsGT_zero.eventually (eventually_gt_atTop y)).and
      (Ioo_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨b, hb_lt, hb_mem⟩ :=
    ((tendsto_grotzschMu_nhdsLT_one.eventually (eventually_lt_nhds hy)).and
      (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hab : a ≤ b := by
    by_contra hlt; push Not at hlt; linarith [strictAntiOn_grotzschMu hb_mem ha_mem hlt]
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 :=
    fun x hx ↦ ⟨ha_mem.1.trans_le hx.1, hx.2.trans_lt hb_mem.2⟩
  obtain ⟨r, hr_ab, hr_eq⟩ := intermediate_value_Icc' hab (continuousOn_grotzschMu.mono hsub)
    ⟨hb_lt.le, ha_gt.le⟩
  exact ⟨r, hsub hr_ab, hr_eq⟩

/-- The Grötzsch ring modulus as an order-reversing homeomorphism
$\mu : (0, 1) \simeq_t (0, \infty)$. -/
noncomputable def grotzschMuHomeomorph : Ioo (0 : ℝ) 1 ≃ₜ Ioi (0 : ℝ) where
  toFun r := ⟨grotzschMu r.1, grotzschMu_pos r.2⟩
  invFun y := ⟨Classical.choose (exists_grotzschMu_eq y.2),
    (Classical.choose_spec (exists_grotzschMu_eq y.2)).1⟩
  left_inv r := by
    ext; dsimp only; set y : Ioi (0 : ℝ) := ⟨grotzschMu r.1, grotzschMu_pos r.2⟩
    have hspec := Classical.choose_spec (exists_grotzschMu_eq y.2)
    exact strictAntiOn_grotzschMu.injOn hspec.1 r.2 hspec.2
  right_inv y := by ext; dsimp only; exact (Classical.choose_spec (exists_grotzschMu_eq y.2)).2
  continuous_toFun :=
    (continuousOn_iff_continuous_domRestrict.mp continuousOn_grotzschMu).subtype_mk _
  continuous_invFun := by
    rw [continuous_iff_continuousAt]; intro y; set r0 := Classical.choose (exists_grotzschMu_eq y.2)
    obtain ⟨hr0, hmu0⟩ := Classical.choose_spec (exists_grotzschMu_eq y.2)
    rw [Metric.continuousAt_iff]; intro ε hε; set δr := min (ε / 2) (min (r0 / 2) ((1 - r0) / 2))
    have hδ1 : δr ≤ r0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ2 : δr ≤ (1 - r0) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hδr : 0 < δr := lt_min (by positivity) (lt_min (by linarith [hr0.1]) (by linarith [hr0.2]))
    have hu : r0 - δr ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr0.1], by linarith [hr0.2]⟩
    have hv : r0 + δr ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr0.1], by linarith [hr0.2]⟩
    have hlt_u : y.1 < grotzschMu (r0 - δr) := hmu0 ▸ strictAntiOn_grotzschMu hu hr0 (by linarith)
    have hgt_v : grotzschMu (r0 + δr) < y.1 := hmu0 ▸ strictAntiOn_grotzschMu hr0 hv (by linarith)
    refine ⟨min (grotzschMu (r0 - δr) - y.1) (y.1 - grotzschMu (r0 + δr)),
      lt_min (sub_pos.2 hlt_u) (sub_pos.2 hgt_v), fun z hz ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hz ⊢
    set rz := Classical.choose (exists_grotzschMu_eq z.2)
    obtain ⟨hrz, hmuz⟩ := Classical.choose_spec (exists_grotzschMu_eq z.2)
    have hz_gt : grotzschMu (r0 + δr) < grotzschMu rz := by
      linarith [hz.1, min_le_right (grotzschMu (r0 - δr) - y.1) (y.1 - grotzschMu (r0 + δr))]
    have hz_lt : grotzschMu rz < grotzschMu (r0 - δr) := by
      linarith [hz.2, min_le_left (grotzschMu (r0 - δr) - y.1) (y.1 - grotzschMu (r0 + δr))]
    have hrz_gt : r0 - δr < rz := (grotzschMu_lt_grotzschMu_iff hrz hu).1 hz_lt
    have hrz_lt : rz < r0 + δr := (grotzschMu_lt_grotzschMu_iff hv hrz).1 hz_gt
    have hδr_eps : δr ≤ ε / 2 := min_le_left _ _; exact ⟨by linarith, by linarith⟩

/-- The inverse $\mu^{-1} : (0, \infty) \to (0, 1)$ of the Grötzsch ring modulus, extended by
$0$ for $y \le 0$. -/
noncomputable def grotzschMuInv (y : ℝ) : ℝ :=
  if hy : 0 < y then (grotzschMuHomeomorph.symm ⟨y, hy⟩).1 else 0

theorem grotzschMuInv_mem_Ioo {y : ℝ} (hy : 0 < y) : grotzschMuInv y ∈ Ioo (0 : ℝ) 1 := by
  simp only [grotzschMuInv, hy, ↓reduceDIte]; exact (grotzschMuHomeomorph.symm ⟨y, hy⟩).2

@[simp]
theorem grotzschMu_grotzschMuInv {y : ℝ} (hy : 0 < y) : grotzschMu (grotzschMuInv y) = y := by
  have h := congrArg Subtype.val (grotzschMuHomeomorph.apply_symm_apply ⟨y, hy⟩)
  simpa [grotzschMuInv, hy, grotzschMuHomeomorph] using h

@[simp]
theorem grotzschMuInv_grotzschMu {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    grotzschMuInv (grotzschMu r) = r := by
  have hy : 0 < grotzschMu r := grotzschMu_pos hr
  have h := congrArg Subtype.val (grotzschMuHomeomorph.symm_apply_apply ⟨r, hr⟩)
  simpa [grotzschMuInv, hy, grotzschMuHomeomorph] using h

/-- $\mu^{-1}$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_grotzschMuInv : StrictAntiOn grotzschMuInv (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have h1 : grotzschMu (grotzschMuInv x) < grotzschMu (grotzschMuInv y) := by
    rw [grotzschMu_grotzschMuInv hx, grotzschMu_grotzschMuInv hy]; exact hxy
  exact (grotzschMu_lt_grotzschMu_iff (grotzschMuInv_mem_Ioo hx) (grotzschMuInv_mem_Ioo hy)).1 h1

private lemma grotzschMu_lt_iff {r y : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hy : 0 < y) :
    grotzschMu r < y ↔ grotzschMuInv y < r := by
  conv_lhs => rw [← grotzschMu_grotzschMuInv hy]
  exact grotzschMu_lt_grotzschMu_iff hr (grotzschMuInv_mem_Ioo hy)

private lemma lt_grotzschMu_iff {r y : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hy : 0 < y) :
    y < grotzschMu r ↔ r < grotzschMuInv y := by
  conv_lhs => rw [← grotzschMu_grotzschMuInv hy]
  exact grotzschMu_lt_grotzschMu_iff (grotzschMuInv_mem_Ioo hy) hr

/-! ### Functional identities for $\mu$ and $\mu^{-1}$ -/

/-- Complementary modulus identity (line 435): $\mu(r)\mu(r') = \frac{\pi^2}{4}$ for
$r \in (0, 1)$, where $r' = \sqrt{1 - r^2}$. -/
theorem grotzschMu_mul_compl {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    grotzschMu r * grotzschMu √(1 - r ^ 2) = π ^ 2 / 4 := by
  have hK : legendreK r ≠ 0 := (legendreK_pos (sq_lt_one_of_mem_Ioo hr)).ne'
  have hK' : legendreK √(1 - r ^ 2) ≠ 0 :=
    (legendreK_pos (sq_lt_one_of_mem_Ioo (compl_mem_Ioo hr))).ne'
  rw [grotzschMu_def, grotzschMu_def, compl_compl hr]; field_simp [hK, hK']; ring

/-- Ascending Landen identity (`\eqref{two iden for mu}`):
$\mu(L(r, 1)) = \frac{1}{2}\mu(r)$ for $r \in (0, 1)$. -/
theorem grotzschMu_landenStepUp {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    grotzschMu (landenStepUp r) = (1 / 2) * grotzschMu r := by
  have h1r : 0 < 1 + r := by linarith [hr.1]
  have h1mr : 0 < 1 - r := by linarith [hr.2]
  have hKu : legendreK (landenStepUp r) = (1 + r) * legendreK r :=
    legendreK_two_mul_sqrt_div_one_add hr.1.le hr.2
  have hcu : √(1 - landenStepUp r ^ 2) = (1 - r) / (1 + r) := by
    rw [landenStepUp_def, one_sub_sq_two_mul_sqrt_div_one_add hr.1.le,
      sqrt_sq (div_nonneg h1mr.le h1r.le)]
  have hKd : legendreK √(1 - r ^ 2) = (2 / (1 + r)) * legendreK ((1 - r) / (1 + r)) := by
    have h := legendreK_eq_one_add_mul_legendreK (sq_lt_one_of_mem_Ioo (compl_mem_Ioo hr))
    rw [compl_compl hr] at h
    have h1 : 1 + (1 - r) / (1 + r) = 2 / (1 + r) := by field_simp [h1r.ne']; ring
    rwa [h1] at h
  have hK : legendreK r ≠ 0 := (legendreK_pos (sq_lt_one_of_mem_Ioo hr)).ne'
  rw [grotzschMu_def, grotzschMu_def, hKu, hcu, hKd]; field_simp [h1r.ne', hK]

/-- Explicit ascending Landen identity (`\eqref{two iden for mu}`):
$\mu\left(\frac{2\sqrt{r}}{1 + r}\right) = \frac{1}{2}\mu(r)$ for $r \in (0, 1)$. -/
theorem grotzschMu_two_mul_sqrt_div_one_add {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    grotzschMu (2 * √r / (1 + r)) = (1 / 2) * grotzschMu r :=
  grotzschMu_landenStepUp hr

/-- Descending Landen identity (`\eqref{two iden for mu}`):
$\mu(L(r, -1)) = 2\mu(r)$ for $r \in (0, 1)$. -/
theorem grotzschMu_landenStepDown {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    grotzschMu (landenStepDown r) = 2 * grotzschMu r := by
  have h := grotzschMu_landenStepUp (landenStepDown_mem_Ioo hr)
  rw [landenStepUp_landenStepDown hr] at h; linarith

/-- Explicit descending Landen identity (`\eqref{two iden for mu}`):
$\mu\left(\frac{1 - r'}{1 + r'}\right) = 2\mu(r)$ for $r \in (0, 1)$. -/
theorem grotzschMu_one_sub_div_one_add {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    grotzschMu ((1 - √(1 - r ^ 2)) / (1 + √(1 - r ^ 2))) = 2 * grotzschMu r := by
  rw [← landenStepDown_eq_one_sub_div_one_add hr.1 hr.2]; exact grotzschMu_landenStepDown hr

/-- Iterated Landen identity (`\eqref{mu(r)=2 p mu}`):
$\mu(r) = 2^p \mu(L(r, p))$ for $r \in (0, 1)$ and $p \in \mathbb{Z}$. -/
theorem grotzschMu_eq_two_zpow_mul {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (p : ℤ) :
    grotzschMu r = (2 : ℝ) ^ p * grotzschMu (landenSeq r p) := by
  induction p using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [landenSeq_add_one hr k, grotzschMu_landenStepUp (landenSeq_mem_Ioo hr k),
      zpow_add_one₀ two_ne_zero]; linarith
  | pred k ih =>
    rw [landenSeq_sub_one hr (-(k : ℤ)),
      grotzschMu_landenStepDown (landenSeq_mem_Ioo hr (-(k : ℤ))),
      zpow_sub_one₀ two_ne_zero]; linarith

/-- Pythagorean identity for $\mu^{-1}$ (line 467):
$\mu^{-1}(y)^2 + \mu^{-1}\left(\frac{\pi^2}{4y}\right)^2 = 1$ for $y > 0$. -/
theorem grotzschMuInv_sq_add_sq {y : ℝ} (hy : 0 < y) :
    grotzschMuInv y ^ 2 + grotzschMuInv (π ^ 2 / (4 * y)) ^ 2 = 1 := by
  set r := grotzschMuInv y; have hr : r ∈ Ioo (0 : ℝ) 1 := grotzschMuInv_mem_Ioo hy
  have hr' : √(1 - r ^ 2) ∈ Ioo (0 : ℝ) 1 := compl_mem_Ioo hr
  have hmul := grotzschMu_mul_compl hr; rw [grotzschMu_grotzschMuInv hy] at hmul
  have hcompl : grotzschMu √(1 - r ^ 2) = π ^ 2 / (4 * y) := by field_simp [hy.ne']; linarith
  rw [← hcompl, grotzschMuInv_grotzschMu hr', sq_sqrt (by nlinarith [hr.1, hr.2])]; ring

/-! ### Derivative of $\mu$, Lemma 3.1(1), and monotonicity of $\mu(r) / \log(1/r)$ -/

/-- Derivative formula for $\mu(r)$ on $(0, 1)$:
$\mu'(r) = -\frac{\pi^2}{4 r (1 - r^2) \mathcal{K}(r)^2}$. -/
theorem hasDerivAt_grotzschMu {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt grotzschMu (-(π ^ 2 / (4 * r * (1 - r ^ 2) * legendreK r ^ 2))) r := by
  have hk : r ^ 2 < 1 := sq_lt_one_of_mem_Ioo hr
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hr' := compl_mem_Ioo hr; have hk' : √(1 - r ^ 2) ^ 2 < 1 := sq_lt_one_of_mem_Ioo hr'
  have hc_sq : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := sq_sqrt h1r2.le
  have hK_pos : 0 < legendreK r := legendreK_pos hk
  have hd_inner : HasDerivAt (fun x : ℝ ↦ √(1 - x ^ 2)) (-(2 * r) / (2 * √(1 - r ^ 2))) r := by
    simpa using (((hasDerivAt_id' r).pow 2).const_sub 1).sqrt h1r2.ne'
  have hd_K' : HasDerivAt (fun x : ℝ ↦ legendreK √(1 - x ^ 2))
      (((legendreEc √(1 - r ^ 2) - (1 - √(1 - r ^ 2) ^ 2) * legendreK √(1 - r ^ 2)) /
        (√(1 - r ^ 2) * (1 - √(1 - r ^ 2) ^ 2))) *
        (-(2 * r) / (2 * √(1 - r ^ 2)))) r :=
    (hasDerivAt_legendreK hk').comp r hd_inner
  have hd_quot := (hd_K'.div (hasDerivAt_legendreK hk) hK_pos.ne').const_mul (π / 2)
  have hrel := legendre_relation hr.1 hr.2; refine hd_quot.congr_deriv ?_
  have h1c_sq : 1 - √(1 - r ^ 2) ^ 2 = r ^ 2 := by linarith
  rw [h1c_sq]; field_simp [hr.1.ne', hr'.1.ne', h1r2.ne', hK_pos.ne']; rw [hc_sq]
  linear_combination (4 * r ^ 2 - 4) * hrel

theorem deriv_grotzschMu {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    deriv grotzschMu r = -(π ^ 2 / (4 * r * (1 - r ^ 2) * legendreK r ^ 2)) :=
  (hasDerivAt_grotzschMu hr).deriv

/-- Strict upper bound $\mathcal{K}(r) < \frac{\pi / 2}{\sqrt{1 - r^2}}$ for $r \in (0, 1)$. -/
private lemma legendreK_lt_pi_div_two_div_sqrt {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    legendreK r < (π / 2) / √(1 - r ^ 2) := by
  have hk : r ^ 2 < 1 := sq_lt_one_of_mem_Ioo hr
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hinv_eq : (1 - r ^ 2) ^ (-1 / 2 : ℝ) = (√(1 - r ^ 2))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, rpow_neg h1r2.le, ← sqrt_eq_rpow]
  have hconst : ∫ _ in (0 : ℝ)..π / 2, (1 - r ^ 2) ^ (-1 / 2 : ℝ) =
      (π / 2) / √(1 - r ^ 2) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hinv_eq, ← div_eq_mul_inv]
  rw [legendreK_def, legendreF_def, ← hconst]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    pi_div_two_pos (continuous_legendreF_integrand hk).continuousOn
    continuousOn_const (fun θ _ ↦ legendreF_integrand_le hk θ) ?_
  refine ⟨0, left_mem_Icc.2 pi_div_two_pos.le, ?_⟩
  simp only [sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero, one_rpow]
  exact one_lt_rpow_of_pos_of_lt_one_of_neg h1r2 (by nlinarith [hr.1]) (by norm_num)

/-- Lemma 3.1(1) (first part): $r \mapsto \mu(r) + \log r$ is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_grotzschMu_add_log :
    StrictAntiOn (fun r : ℝ ↦ grotzschMu r + log r) (Ioo (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo (0 : ℝ) 1)
    (continuousOn_grotzschMu.add (continuousOn_log.mono fun r hr ↦ hr.1.ne')) ?_
  intro r hr; rw [interior_Ioo] at hr; obtain ⟨hr0, hr1⟩ := hr
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hK_pos : 0 < legendreK r := legendreK_pos (sq_lt_one_of_mem_Ioo ⟨hr0, hr1⟩)
  have hd : HasDerivAt (fun x : ℝ ↦ grotzschMu x + log x)
      (-(π ^ 2 / (4 * r * (1 - r ^ 2) * legendreK r ^ 2)) + r⁻¹) r :=
    (hasDerivAt_grotzschMu ⟨hr0, hr1⟩).add (hasDerivAt_log hr0.ne')
  rw [hd.deriv]
  have hK_sq : legendreK r ^ 2 < ((π / 2) / √(1 - r ^ 2)) ^ 2 :=
    pow_lt_pow_left₀ (legendreK_lt_pi_div_two_div_sqrt ⟨hr0, hr1⟩) hK_pos.le (by norm_num)
  rw [div_pow, sq_sqrt h1r2.le] at hK_sq
  have hprod : 4 * (1 - r ^ 2) * legendreK r ^ 2 < π ^ 2 := by
    have h1 := (lt_div_iff₀ h1r2).1 hK_sq; linarith
  have heq : -(π ^ 2 / (4 * r * (1 - r ^ 2) * legendreK r ^ 2)) + r⁻¹ =
      (4 * (1 - r ^ 2) * legendreK r ^ 2 - π ^ 2) /
        (4 * r * (1 - r ^ 2) * legendreK r ^ 2) := by
    field_simp [hr0.ne', h1r2.ne', hK_pos.ne']; ring
  rw [heq]; exact div_neg_of_neg_of_pos (sub_neg.2 hprod) (by positivity)

/-- $\lim_{r \to 1^-} (\mu(r) + \log r) = 0$. -/
theorem tendsto_grotzschMu_add_log_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ grotzschMu r + log r) (𝓝[<] 1) (𝓝 0) := by
  have hlog : Tendsto log (𝓝[<] 1) (𝓝 (log 1)) :=
    (continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
  simpa using tendsto_grotzschMu_nhdsLT_one.add hlog

private lemma tendsto_legendreK_sub_pi_div_two_mul_log_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ (legendreK r - π / 2) * log (4 / r)) (𝓝[>] 0) (𝓝 0) := by
  have hlim_zero : Tendsto (fun r : ℝ ↦ 4 * π * r) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ ↦ 4 * π * r) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim_zero
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with r hr
  have hk : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hc_pos : 0 < √(1 - r ^ 2) := sqrt_pos.2 h1r2
  have hc_ge : 1 / 2 ≤ √(1 - r ^ 2) := by rw [le_sqrt (by norm_num) h1r2.le]; nlinarith [hr.1, hr.2]
  have hK_ge : π / 2 ≤ legendreK r := pi_div_two_le_legendreK hk
  have hK_le : legendreK r ≤ (π / 2) / √(1 - r ^ 2) := legendreK_le_pi_div_two_div_sqrt hk
  have hdiff : legendreK r - π / 2 ≤ π * r ^ 2 := by
    have h1 : 1 - √(1 - r ^ 2) ≤ r ^ 2 := by
      have hsq : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := sq_sqrt h1r2.le; nlinarith [hc_pos]
    have h2 : (π / 2) / √(1 - r ^ 2) - π / 2 =
        (π / 2) * (1 - √(1 - r ^ 2)) / √(1 - r ^ 2) := by field_simp [hc_pos.ne']
    calc legendreK r - π / 2 ≤ (π / 2) * (1 - √(1 - r ^ 2)) / √(1 - r ^ 2) := by linarith
      _ ≤ (π / 2) * r ^ 2 / (1 / 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1 (by positivity))
          (by norm_num) hc_ge
      _ = π * r ^ 2 := by ring
  have hlog_pos : 0 ≤ log (4 / r) := log_nonneg (by rw [le_div_iff₀ hr.1]; linarith [hr.2])
  have hlog_le : log (4 / r) ≤ 4 / r := by
    linarith [Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 4) hr.1)]
  rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 hK_ge) hlog_pos)]
  calc (legendreK r - π / 2) * log (4 / r) ≤ (π * r ^ 2) * (4 / r) :=
        mul_le_mul hdiff hlog_le hlog_pos (by positivity)
    _ = 4 * π * r := by field_simp [hr.1.ne']

/-- $\lim_{r \to 0^+} (\mu(r) + \log r) = \log 4$. -/
theorem tendsto_grotzschMu_add_log_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ grotzschMu r + log r) (𝓝[>] 0) (𝓝 (log 4)) := by
  have ht1 : Tendsto (fun r : ℝ ↦ ((π / 2) / legendreK r) *
      (legendreK √(1 - r ^ 2) - log (4 / √(1 - √(1 - r ^ 2) ^ 2))))
      (𝓝[>] 0) (𝓝 (((π / 2) / (π / 2)) * 0)) :=
    (tendsto_const_nhds.div tendsto_legendreK_nhdsGT_zero pi_div_two_pos.ne').mul
      (tendsto_legendreK_sub_log_nhdsLT_one.comp tendsto_compl_nhdsGT_zero)
  have ht2 : Tendsto (fun r : ℝ ↦ -((legendreK r - π / 2) * log (4 / r)) / legendreK r)
      (𝓝[>] 0) (𝓝 (-0 / (π / 2))) :=
    tendsto_legendreK_sub_pi_div_two_mul_log_nhdsGT_zero.neg.div
      tendsto_legendreK_nhdsGT_zero pi_div_two_pos.ne'
  have hsum : Tendsto (fun r : ℝ ↦
      ((π / 2) / legendreK r) * (legendreK √(1 - r ^ 2) - log (4 / √(1 - √(1 - r ^ 2) ^ 2))) +
        -((legendreK r - π / 2) * log (4 / r)) / legendreK r + log 4)
      (𝓝[>] 0) (𝓝 (log 4)) := by
    simpa [div_self pi_div_two_pos.ne'] using (ht1.add ht2).add tendsto_const_nhds
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hK : legendreK r ≠ 0 := (legendreK_pos (sq_lt_one_of_mem_Ioo hr)).ne'
  rw [compl_compl hr, grotzschMu_def, log_div (by norm_num) hr.1.ne']; field_simp [hK]; ring

/-- Lemma 3.1(1) (complete statement): $r \mapsto \mu(r) + \log r$ maps $(0, 1)$ strictly
antitonically onto $(0, \log 4)$. -/
theorem image_grotzschMu_add_log :
    (fun r : ℝ ↦ grotzschMu r + log r) '' Ioo (0 : ℝ) 1 = Ioo 0 (log 4) := by
  ext y; constructor
  · rintro ⟨r, hr, rfl⟩; refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      have hmid : (r + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hlt_mid : grotzschMu ((r + 1) / 2) + log ((r + 1) / 2) < 0 :=
        (strictAntiOn_grotzschMu_add_log hr hmid (by linarith [hr.2])).trans_le hle
      obtain ⟨e, he_gt, he_mem⟩ :=
        ((tendsto_grotzschMu_add_log_nhdsLT_one.eventually (eventually_gt_nhds hlt_mid)).and
          (Ioo_mem_nhdsLT (show (r + 1) / 2 < 1 by linarith [hr.2]))).exists
      linarith [strictAntiOn_grotzschMu_add_log hmid ⟨hmid.1.trans he_mem.1, he_mem.2⟩ he_mem.1]
    · by_contra hge; push Not at hge
      have hmid : r / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hr.1, by linarith [hr.2]⟩
      have hgt_mid : log 4 < grotzschMu (r / 2) + log (r / 2) :=
        hge.trans_lt (strictAntiOn_grotzschMu_add_log hmid hr (by linarith [hr.1]))
      obtain ⟨e, he_lt, he_mem⟩ :=
        ((tendsto_grotzschMu_add_log_nhdsGT_zero.eventually (eventually_lt_nhds hgt_mid)).and
          (Ioo_mem_nhdsGT (half_pos hr.1))).exists
      linarith [strictAntiOn_grotzschMu_add_log ⟨he_mem.1, he_mem.2.trans hmid.2⟩ hmid he_mem.2]
  · rintro ⟨hy0, hy4⟩
    obtain ⟨a, ha_gt, ha_mem⟩ :=
      ((tendsto_grotzschMu_add_log_nhdsGT_zero.eventually (eventually_gt_nhds hy4)).and
        (Ioo_mem_nhdsGT zero_lt_one)).exists
    obtain ⟨b, hb_lt, hb_mem⟩ :=
      ((tendsto_grotzschMu_add_log_nhdsLT_one.eventually (eventually_lt_nhds hy0)).and
        (Ioo_mem_nhdsLT zero_lt_one)).exists
    have hab : a ≤ b := by
      by_contra hlt; push Not at hlt; linarith [strictAntiOn_grotzschMu_add_log hb_mem ha_mem hlt]
    have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 :=
      fun x hx ↦ ⟨ha_mem.1.trans_le hx.1, hx.2.trans_lt hb_mem.2⟩
    have hcont : ContinuousOn (fun r : ℝ ↦ grotzschMu r + log r) (Icc a b) :=
      (continuousOn_grotzschMu.add (continuousOn_log.mono fun r hr ↦ hr.1.ne')).mono hsub
    obtain ⟨r, hr_ab, hr_eq⟩ := intermediate_value_Icc' hab hcont ⟨hb_lt.le, ha_gt.le⟩
    exact ⟨r, hsub hr_ab, hr_eq⟩

private lemma strictAntiOn_one_sub_sq_mul_legendreK_sq :
    StrictAntiOn (fun r : ℝ ↦ (1 - r ^ 2) * legendreK r ^ 2) (Ioo (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo (0 : ℝ) 1) ?_ ?_
  · have hK : ContinuousOn legendreK (Ioo (0 : ℝ) 1) :=
      continuousOn_legendreK.mono fun r hr ↦ sq_lt_one_of_mem_Ioo hr
    exact ((continuous_const.sub (continuous_id.pow 2)).continuousOn).mul (hK.pow 2)
  · intro r hr; rw [interior_Ioo] at hr
    have hk : r ^ 2 < 1 := sq_lt_one_of_mem_Ioo hr
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * r)) r := by
      simpa using ((hasDerivAt_id' r).pow 2).const_sub 1
    have hd2 : HasDerivAt (fun x : ℝ ↦ legendreK x ^ 2)
        (2 * legendreK r * ((legendreEc r - (1 - r ^ 2) * legendreK r) /
          (r * (1 - r ^ 2)))) r := by
      convert (hasDerivAt_legendreK hk).pow 2 using 1; ring
    rw [show (fun r : ℝ ↦ (1 - r ^ 2) * legendreK r ^ 2) =
      (fun x : ℝ ↦ 1 - x ^ 2) * (fun x : ℝ ↦ legendreK x ^ 2) from rfl, (hd1.mul hd2).deriv]
    have heq : -(2 * r) * legendreK r ^ 2 +
        (1 - r ^ 2) * (2 * legendreK r *
          ((legendreEc r - (1 - r ^ 2) * legendreK r) / (r * (1 - r ^ 2)))) =
        (2 * legendreK r / r) * (legendreEc r - legendreK r) := by
      field_simp [hr.1.ne', h1r2.ne']; ring
    rw [heq]
    have hE_lt : legendreEc r < π / 2 := by
      rw [← legendreEc_zero]; exact strictAntiOn_legendreEc le_rfl hr.1.le hr.1
    have hK_gt : π / 2 < legendreK r := by
      rw [← legendreK_zero]
      exact strictMonoOn_legendreK ⟨le_rfl, zero_lt_one⟩ ⟨hr.1.le, hr.2⟩ hr.1
    exact mul_neg_of_pos_of_neg
      (div_pos (mul_pos two_pos (legendreK_pos hk)) hr.1) (sub_neg.2 (hE_lt.trans hK_gt))

/-- Strict monotonicity of $r \mapsto \mu(r) / \log(1 / r)$ on $(0, 1)$, proved via the monotone
l'Hôpital rule at the right endpoint $r = 1$. -/
theorem strictMonoOn_grotzschMu_div_log_inv :
    StrictMonoOn (fun r : ℝ ↦ grotzschMu r / log (1 / r)) (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy; obtain ⟨hx0, hx1⟩ := hx; obtain ⟨hy0, hy1⟩ := hy
  set a := x / 2 with ha_def; have ha0 : 0 < a := half_pos hx0; have ha1 : a < 1 := by linarith
  have hx_mem : x ∈ Ioo a 1 := ⟨by linarith, hx1⟩; have hy_mem : y ∈ Ioo a 1 := ⟨by linarith, hy1⟩
  let f : ℝ → ℝ := fun r ↦ if r < 1 then grotzschMu r else 0
  let g : ℝ → ℝ := fun r ↦ if r < 1 then log (1 / r) else 0
  have hnhds : 𝓝[Ico a 1] (1 : ℝ) ≤ 𝓝[<] 1 := by
    rw [nhdsWithin_le_iff]; filter_upwards [self_mem_nhdsWithin] with t ht; exact ht.2
  have hfc : ContinuousOn f (Icc a 1) := by
    intro r hr; rcases hr.2.eq_or_lt with rfl | hr1
    · rw [← insert_right_Ico ha1.le, continuousWithinAt_insert_self, ContinuousWithinAt]
      have hf1 : f 1 = 0 := by simp [f]
      rw [hf1]; exact (tendsto_grotzschMu_nhdsLT_one.congr'
        (by filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1); simp [f, ht])).mono_left
        hnhds
    · have hopen : Ioo (a / 2) 1 ∈ 𝓝 r := isOpen_Ioo.mem_nhds ⟨by linarith [hr.1], hr1⟩
      have hcat : ContinuousAt grotzschMu r :=
        (continuousOn_grotzschMu r ⟨ha0.trans_le hr.1, hr1⟩).continuousAt
          (isOpen_Ioo.mem_nhds ⟨ha0.trans_le hr.1, hr1⟩)
      exact (hcat.congr (by filter_upwards [hopen] with t ht; simp [f, ht.2])).continuousWithinAt
  have hgc : ContinuousOn g (Icc a 1) := by
    intro r hr; rcases hr.2.eq_or_lt with rfl | hr1
    · rw [← insert_right_Ico ha1.le, continuousWithinAt_insert_self, ContinuousWithinAt]
      have hg1 : g 1 = 0 := by simp [g]
      have hlim0 : Tendsto (fun t : ℝ ↦ log (1 / t)) (𝓝[<] 1) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℝ ↦ log (1 / t)) 1 :=
          (continuousAt_const.div continuousAt_id one_ne_zero).log (by norm_num)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      rw [hg1]; exact (hlim0.congr'
        (by filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1); simp [g, ht])).mono_left
        hnhds
    · have hopen : Ioo (a / 2) 1 ∈ 𝓝 r := isOpen_Ioo.mem_nhds ⟨by linarith [hr.1], hr1⟩
      have hr_pos : 0 < r := ha0.trans_le hr.1
      have hcat : ContinuousAt (fun t : ℝ ↦ log (1 / t)) r :=
        (continuousAt_const.div continuousAt_id hr_pos.ne').log (div_pos zero_lt_one hr_pos).ne'
      exact (hcat.congr (by filter_upwards [hopen] with t ht; simp [g, ht.2])).continuousWithinAt
  have hfd : DifferentiableOn ℝ f (Ioo a 1) := fun r hr ↦ by
    have hmem : r ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans hr.1, hr.2⟩
    exact ((hasDerivAt_grotzschMu hmem).differentiableAt.congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht; simp [f, ht.2]))
      |>.differentiableWithinAt
  have hg_deriv : ∀ r ∈ Ioo a 1, HasDerivAt g (-(1 / r)) r := fun r hr ↦ by
    have hr_pos : 0 < r := ha0.trans hr.1
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / t) ((0 * r - 1 * 1) / r ^ 2) r :=
      (hasDerivAt_const r 1).div (hasDerivAt_id' r) hr_pos.ne'
    have hd2 : HasDerivAt (fun t : ℝ ↦ log (1 / t)) (-(1 / r)) r := by
      refine (hd1.log (div_pos zero_lt_one hr_pos).ne').congr_deriv ?_
      field_simp [hr_pos.ne']; ring
    exact hd2.congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioo.mem_nhds ⟨hr_pos, hr.2⟩] with t ht; simp [g, ht.2])
  have hgd : DifferentiableOn ℝ g (Ioo a 1) := fun r hr ↦
    (hg_deriv r hr).differentiableAt.differentiableWithinAt
  have hg' : ∀ r ∈ Ioo a 1, deriv g r ≠ 0 := fun r hr ↦ by
    rw [(hg_deriv r hr).deriv]; exact neg_ne_zero.2 (div_ne_zero one_ne_zero (ha0.trans hr.1).ne')
  have hratio_mono : StrictMonoOn (fun r : ℝ ↦ deriv f r / deriv g r) (Ioo a 1) := by
    intro u hu v hv huv; dsimp only
    have hu_mem : u ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans hu.1, hu.2⟩
    have hv_mem : v ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans hv.1, hv.2⟩
    have hfu : deriv f u = -(π ^ 2 / (4 * u * (1 - u ^ 2) * legendreK u ^ 2)) :=
      ((hasDerivAt_grotzschMu hu_mem).congr_of_eventuallyEq
        (by filter_upwards [isOpen_Ioo.mem_nhds hu_mem] with t ht; simp [f, ht.2])).deriv
    have hfv : deriv f v = -(π ^ 2 / (4 * v * (1 - v ^ 2) * legendreK v ^ 2)) :=
      ((hasDerivAt_grotzschMu hv_mem).congr_of_eventuallyEq
        (by filter_upwards [isOpen_Ioo.mem_nhds hv_mem] with t ht; simp [f, ht.2])).deriv
    rw [hfu, hfv, (hg_deriv u hu).deriv, (hg_deriv v hv).deriv]
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu_mem.1, hu_mem.2]
    have h1v2 : 0 < 1 - v ^ 2 := by nlinarith [hv_mem.1, hv_mem.2]
    have hKu : 0 < legendreK u := legendreK_pos (sq_lt_one_of_mem_Ioo hu_mem)
    have hKv : 0 < legendreK v := legendreK_pos (sq_lt_one_of_mem_Ioo hv_mem)
    have heq_u : -(π ^ 2 / (4 * u * (1 - u ^ 2) * legendreK u ^ 2)) / -(1 / u) =
        π ^ 2 / (4 * ((1 - u ^ 2) * legendreK u ^ 2)) := by
      field_simp [hu_mem.1.ne', h1u2.ne', hKu.ne']
    have heq_v : -(π ^ 2 / (4 * v * (1 - v ^ 2) * legendreK v ^ 2)) / -(1 / v) =
        π ^ 2 / (4 * ((1 - v ^ 2) * legendreK v ^ 2)) := by
      field_simp [hv_mem.1.ne', h1v2.ne', hKv.ne']
    rw [heq_u, heq_v]
    exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (by linarith [strictAntiOn_one_sub_sq_mul_legendreK_sq hu_mem hv_mem huv])
  simpa [f, g, hx1, hy1] using
    (PaperLib.Real.strictMonoOn_div_of_deriv_div_right hfc hgc hfd hgd hg' (by simp [f])
      (by simp [g]) hratio_mono) hx_mem hy_mem hxy

/-! ### Tabulated lower and upper bounds and their inverses (Tables 2–4) -/

/-- Lower bound $u_1(r) = \mathrm{artanh}(\sqrt[4]{r'})$ (Table 2). -/
noncomputable def lowerBoundU1 (r : ℝ) : ℝ := artanh (√(1 - r ^ 2) ^ ((1 : ℝ) / 4))

/-- Inverse $u_1^{-1}(y) = \sqrt{1 - \tanh^8(y)}$ (Table 2). -/
noncomputable def lowerBoundU1Inv (y : ℝ) : ℝ := √(1 - tanh y ^ 8)

/-- Lower bound $u_2(r) = \log\frac{(1 + \sqrt{r'})^2}{r}$ (Table 2). -/
noncomputable def lowerBoundU2 (r : ℝ) : ℝ := log ((1 + √(√(1 - r ^ 2))) ^ 2 / r)

/-- Lower bound $u_3(r) = \log\frac{1 + 3r'}{r}$ (Table 2). -/
noncomputable def lowerBoundU3 (r : ℝ) : ℝ := log ((1 + 3 * √(1 - r ^ 2)) / r)

/-- Inverse $u_3^{-1}(y) = \frac{\exp(y) + 3\sqrt{8 + \exp(2y)}}{9 + \exp(2y)}$ (Table 2). -/
noncomputable def lowerBoundU3Inv (y : ℝ) : ℝ :=
  (exp y + 3 * √(8 + exp (2 * y))) / (9 + exp (2 * y))

/-- Lower bound $u_4(r) = \log(1 / r)$ (Table 2). -/
noncomputable def lowerBoundU4 (r : ℝ) : ℝ := log (1 / r)

/-- Inverse $u_4^{-1}(y) = \exp(-y)$ (Table 2). -/
noncomputable def lowerBoundU4Inv (y : ℝ) : ℝ := exp (-y)

/-- Lower bound $u_5(r) = \log\frac{1 + r'}{r}$ (Table 2). -/
noncomputable def lowerBoundU5 (r : ℝ) : ℝ := log ((1 + √(1 - r ^ 2)) / r)

/-- Inverse $u_5^{-1}(y) = \frac{2\exp(y)}{1 + \exp(2y)}$ (Table 2). -/
noncomputable def lowerBoundU5Inv (y : ℝ) : ℝ := 2 * exp y / (1 + exp (2 * y))

/-- Upper bound $v_1(r) = \frac{\pi^2}{4\mathrm{artanh}(\sqrt[4]{r})}$ (Table 3). -/
noncomputable def upperBoundV1 (r : ℝ) : ℝ := π ^ 2 / (4 * artanh (r ^ ((1 : ℝ) / 4)))

/-- Inverse $v_1^{-1}(y) = \tanh^4(\pi^2 / (4y))$ (Table 3). -/
noncomputable def upperBoundV1Inv (y : ℝ) : ℝ := tanh (π ^ 2 / (4 * y)) ^ 4

/-- Upper bound $v_2(r) = \log\frac{2(1 + r')}{r}$ (Table 3). -/
noncomputable def upperBoundV2 (r : ℝ) : ℝ := log (2 * (1 + √(1 - r ^ 2)) / r)

/-- Inverse $v_2^{-1}(y) = \frac{4\exp(\max\{y, \log 2\})}{4 + \exp(2\max\{y, \log 2\})}$
(Table 3). -/
noncomputable def upperBoundV2Inv (y : ℝ) : ℝ :=
  4 * exp (max y (log 2)) / (4 + exp (2 * max y (log 2)))

/-- Upper bound $v_3(r) = \log(4 / r)$ (Table 3). -/
noncomputable def upperBoundV3 (r : ℝ) : ℝ := log (4 / r)

/-- Inverse $v_3^{-1}(y) = 4\exp(-\max\{y, \log 4\})$ (Table 3). -/
noncomputable def upperBoundV3Inv (y : ℝ) : ℝ := 4 * exp (-max y (log 4))

/-! #### Domain membership and exact inverse identities (Tables 2 & 3) -/

private lemma tanh_pos_of_pos {y : ℝ} (hy : 0 < y) : 0 < tanh y := by
  rw [tanh_eq]
  exact div_pos (sub_pos.2 (exp_lt_exp.2 (by linarith))) (add_pos (exp_pos y) (exp_pos (-y)))

theorem lowerBoundU1Inv_mem_Ioo {y : ℝ} (hy : 0 < y) : lowerBoundU1Inv y ∈ Ioo (0 : ℝ) 1 := by
  have ht0 : 0 < tanh y := tanh_pos_of_pos hy
  have ht8 : tanh y ^ 8 < 1 := pow_lt_one₀ ht0.le (tanh_lt_one y) (by norm_num)
  have h1t : 0 < 1 - tanh y ^ 8 := by linarith
  refine ⟨sqrt_pos.2 h1t, ?_⟩
  calc √(1 - tanh y ^ 8) < √1 := sqrt_lt_sqrt h1t.le (by linarith [pow_pos ht0 8])
    _ = 1 := sqrt_one

theorem lowerBoundU1_lowerBoundU1Inv {y : ℝ} (hy : 0 < y) :
    lowerBoundU1 (lowerBoundU1Inv y) = y := by
  have ht0 : 0 < tanh y := tanh_pos_of_pos hy
  have ht8 : tanh y ^ 8 < 1 := pow_lt_one₀ ht0.le (tanh_lt_one y) (by norm_num)
  unfold lowerBoundU1 lowerBoundU1Inv; rw [sq_sqrt (by linarith), sub_sub_cancel]
  have hsq : √(tanh y ^ 8) = tanh y ^ 4 := by
    rw [show tanh y ^ 8 = (tanh y ^ 4) ^ 2 by ring, sqrt_sq (pow_nonneg ht0.le 4)]
  rw [hsq, ← rpow_natCast, ← rpow_mul ht0.le]; norm_num [artanh_tanh]

private lemma lowerBoundU3Inv_aux {y : ℝ} (hy : 0 < y) :
    let r := lowerBoundU3Inv y
    0 < r ∧ r < 1 ∧ √(1 - r ^ 2) = (exp y * √(8 + exp (2 * y)) - 3) / (9 + exp (2 * y)) := by
  dsimp only; set e := exp y; have he1 : 1 < e := one_lt_exp_iff.2 hy
  have he2 : exp (2 * y) = e ^ 2 := by rw [two_mul, exp_add, sq]
  have h8e : 0 < 8 + e ^ 2 := by positivity
  have hs_sq : √(8 + e ^ 2) ^ 2 = 8 + e ^ 2 := sq_sqrt h8e.le
  have h3_lt : 3 < e * √(8 + e ^ 2) := by
    have hs3 : 3 < √(8 + e ^ 2) := by rw [lt_sqrt (by norm_num)]; nlinarith
    nlinarith
  have hden_pos : 0 < 9 + e ^ 2 := by positivity
  have hsq_id : (9 + e ^ 2) ^ 2 - (e + 3 * √(8 + e ^ 2)) ^ 2 = (e * √(8 + e ^ 2) - 3) ^ 2 := by
    rw [sub_sq, add_sq]; ring_nf; rw [hs_sq]; ring
  have hnum_lt_den : e + 3 * √(8 + e ^ 2) < 9 + e ^ 2 := by
    have hpos_sq : 0 < (e * √(8 + e ^ 2) - 3) ^ 2 := sq_pos_of_pos (sub_pos.2 h3_lt); nlinarith
  have hr_eq : lowerBoundU3Inv y = (e + 3 * √(8 + e ^ 2)) / (9 + e ^ 2) := by
    simp [lowerBoundU3Inv, e, he2]
  refine ⟨by rw [hr_eq]; positivity, by rw [hr_eq, div_lt_one hden_pos]; exact hnum_lt_den, ?_⟩
  rw [hr_eq, he2, div_pow]
  have h1r2 : 1 - (e + 3 * √(8 + e ^ 2)) ^ 2 / (9 + e ^ 2) ^ 2 =
      ((e * √(8 + e ^ 2) - 3) / (9 + e ^ 2)) ^ 2 := by
    rw [div_pow]; field_simp [hden_pos.ne']; linarith [hsq_id]
  rw [h1r2, sqrt_sq (div_nonneg (sub_nonneg.2 h3_lt.le) hden_pos.le)]

theorem lowerBoundU3Inv_mem_Ioo {y : ℝ} (hy : 0 < y) : lowerBoundU3Inv y ∈ Ioo (0 : ℝ) 1 :=
  ⟨(lowerBoundU3Inv_aux hy).1, (lowerBoundU3Inv_aux hy).2.1⟩

theorem lowerBoundU3_lowerBoundU3Inv {y : ℝ} (hy : 0 < y) :
    lowerBoundU3 (lowerBoundU3Inv y) = y := by
  obtain ⟨_, _, hcompl⟩ := lowerBoundU3Inv_aux hy; set e := exp y
  have hden_pos : 0 < 9 + e ^ 2 := by positivity
  unfold lowerBoundU3; rw [hcompl]; unfold lowerBoundU3Inv
  rw [show exp (2 * y) = e ^ 2 by rw [two_mul, exp_add, sq]]
  have hquot : (1 + 3 * ((e * √(8 + e ^ 2) - 3) / (9 + e ^ 2))) /
      ((e + 3 * √(8 + e ^ 2)) / (9 + e ^ 2)) = e := by
    have hnum_ne : e + 3 * √(8 + e ^ 2) ≠ 0 := by positivity
    field_simp [hden_pos.ne', hnum_ne]; ring
  rw [hquot, log_exp]

theorem lowerBoundU4Inv_mem_Ioo {y : ℝ} (hy : 0 < y) : lowerBoundU4Inv y ∈ Ioo (0 : ℝ) 1 :=
  ⟨exp_pos _, exp_lt_one_iff.2 (neg_lt_zero.2 hy)⟩

theorem lowerBoundU4_lowerBoundU4Inv (y : ℝ) : lowerBoundU4 (lowerBoundU4Inv y) = y := by
  simp [lowerBoundU4, lowerBoundU4Inv, exp_neg]

theorem lowerBoundU5Inv_mem_Ioo {y : ℝ} (hy : 0 < y) : lowerBoundU5Inv y ∈ Ioo (0 : ℝ) 1 := by
  set e := exp y; have he1 : 1 < e := one_lt_exp_iff.2 hy
  unfold lowerBoundU5Inv; rw [show exp (2 * y) = e ^ 2 by rw [two_mul, exp_add, sq]]
  refine ⟨by positivity, ?_⟩; rw [div_lt_one (by positivity)]; nlinarith

theorem lowerBoundU5_lowerBoundU5Inv {y : ℝ} (hy : 0 < y) :
    lowerBoundU5 (lowerBoundU5Inv y) = y := by
  set e := exp y; have he1 : 1 < e := one_lt_exp_iff.2 hy
  unfold lowerBoundU5 lowerBoundU5Inv
  rw [show exp (2 * y) = e ^ 2 by rw [two_mul, exp_add, sq], div_pow]
  have h1r2 : 1 - (2 * e) ^ 2 / (1 + e ^ 2) ^ 2 = ((e ^ 2 - 1) / (1 + e ^ 2)) ^ 2 := by
    field_simp [(by positivity : 1 + e ^ 2 ≠ 0)]; ring
  rw [h1r2, sqrt_sq (div_nonneg (by nlinarith) (by positivity))]
  have hquot : (1 + (e ^ 2 - 1) / (1 + e ^ 2)) / (2 * e / (1 + e ^ 2)) = e := by
    field_simp [(by positivity : 1 + e ^ 2 ≠ 0), (by positivity : e ≠ 0)]; ring
  rw [hquot, log_exp]

theorem upperBoundV1Inv_mem_Ioo {y : ℝ} (hy : 0 < y) : upperBoundV1Inv y ∈ Ioo (0 : ℝ) 1 := by
  have ht0 : 0 < tanh (π ^ 2 / (4 * y)) := tanh_pos_of_pos (by positivity)
  exact ⟨pow_pos ht0 4, pow_lt_one₀ ht0.le (tanh_lt_one _) (by norm_num)⟩

theorem upperBoundV1_upperBoundV1Inv {y : ℝ} (hy : 0 < y) :
    upperBoundV1 (upperBoundV1Inv y) = y := by
  have ht0 : 0 < tanh (π ^ 2 / (4 * y)) := tanh_pos_of_pos (by positivity)
  unfold upperBoundV1 upperBoundV1Inv
  rw [← rpow_natCast (tanh _), ← rpow_mul ht0.le]; norm_num [artanh_tanh]; field_simp [hy.ne']

theorem upperBoundV2Inv_mem_Ioo {y : ℝ} (hy : log 2 < y) : upperBoundV2Inv y ∈ Ioo (0 : ℝ) 1 := by
  set e := exp y; have he2 : 2 < e := by have h := exp_lt_exp.2 hy; rwa [exp_log zero_lt_two] at h
  unfold upperBoundV2Inv
  rw [max_eq_left hy.le, show exp (2 * y) = e ^ 2 by rw [two_mul, exp_add, sq]]
  refine ⟨by positivity, ?_⟩; rw [div_lt_one (by positivity)]; nlinarith

theorem upperBoundV2_upperBoundV2Inv {y : ℝ} (hy : log 2 < y) :
    upperBoundV2 (upperBoundV2Inv y) = y := by
  set e := exp y; have he2 : 2 < e := by have h := exp_lt_exp.2 hy; rwa [exp_log zero_lt_two] at h
  unfold upperBoundV2 upperBoundV2Inv
  rw [max_eq_left hy.le, show exp (2 * y) = e ^ 2 by rw [two_mul, exp_add, sq], div_pow]
  have h1r2 : 1 - (4 * e) ^ 2 / (4 + e ^ 2) ^ 2 = ((e ^ 2 - 4) / (4 + e ^ 2)) ^ 2 := by
    field_simp [(by positivity : 4 + e ^ 2 ≠ 0)]; ring
  rw [h1r2, sqrt_sq (div_nonneg (by nlinarith) (by positivity))]
  have hquot : 2 * (1 + (e ^ 2 - 4) / (4 + e ^ 2)) / (4 * e / (4 + e ^ 2)) = e := by
    field_simp [(by positivity : 4 + e ^ 2 ≠ 0), (by positivity : e ≠ 0)]; ring
  rw [hquot, log_exp]

theorem upperBoundV3Inv_mem_Ioo {y : ℝ} (hy : log 4 < y) : upperBoundV3Inv y ∈ Ioo (0 : ℝ) 1 := by
  unfold upperBoundV3Inv; rw [max_eq_left hy.le]; refine ⟨by positivity, ?_⟩
  rw [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos y)]
  have h := exp_lt_exp.2 hy; rwa [exp_log (by norm_num : (0 : ℝ) < 4)] at h

theorem upperBoundV3_upperBoundV3Inv {y : ℝ} (hy : log 4 < y) :
    upperBoundV3 (upperBoundV3Inv y) = y := by
  unfold upperBoundV3 upperBoundV3Inv; rw [max_eq_left hy.le, exp_neg]
  rw [show 4 / (4 * (exp y)⁻¹) = exp y by field_simp [(exp_pos y).ne'], log_exp]

/-! #### Inequalities `\eqref{bounds for mu-1}` and `\eqref{bounds for mu-2}` -/

/-- $u_4(r) < u_3(r)$ for $r \in (0, 1)$. -/
theorem lowerBoundU4_lt_lowerBoundU3 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    lowerBoundU4 r < lowerBoundU3 r := by
  have hr' := compl_mem_Ioo hr; unfold lowerBoundU4 lowerBoundU3
  exact log_lt_log (div_pos zero_lt_one hr.1) (div_lt_div_of_pos_right (by linarith [hr'.1]) hr.1)

/-- $u_3(r) < u_2(r)$ for $r \in (0, 1)$. -/
theorem lowerBoundU3_lt_lowerBoundU2 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    lowerBoundU3 r < lowerBoundU2 r := by
  have hr' := compl_mem_Ioo hr; have hr0 : 0 < r := hr.1
  have hs_lt : √(1 - r ^ 2) < √(√(1 - r ^ 2)) := by
    calc √(1 - r ^ 2) = √(√(1 - r ^ 2)) ^ 2 := (sq_sqrt hr'.1.le).symm
      _ < √(√(1 - r ^ 2)) := by
        have hpos : 0 < √(√(1 - r ^ 2)) := sqrt_pos.2 hr'.1
        have hlt1 : √(√(1 - r ^ 2)) < 1 := by
          calc √(√(1 - r ^ 2)) < √1 := sqrt_lt_sqrt hr'.1.le hr'.2
            _ = 1 := sqrt_one
        nlinarith
  have hnum : 1 + 3 * √(1 - r ^ 2) < (1 + √(√(1 - r ^ 2))) ^ 2 := by
    have hsq : √(√(1 - r ^ 2)) ^ 2 = √(1 - r ^ 2) := sq_sqrt hr'.1.le; nlinarith
  unfold lowerBoundU3 lowerBoundU2
  exact log_lt_log (by positivity) (div_lt_div_of_pos_right hnum hr0)

/-- $u_4(r) < \mu(r)$ for $r \in (0, 1)$. -/
theorem lowerBoundU4_lt_grotzschMu {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    lowerBoundU4 r < grotzschMu r := by
  have hmem : grotzschMu r + log r ∈ Ioo 0 (log 4) := image_grotzschMu_add_log ▸ ⟨r, hr, rfl⟩
  unfold lowerBoundU4; rw [one_div, log_inv]; linarith [hmem.1]

/-- $\mu(r) < v_3(r)$ for $r \in (0, 1)$. -/
theorem grotzschMu_lt_upperBoundV3 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    grotzschMu r < upperBoundV3 r := by
  have hmem : grotzschMu r + log r ∈ Ioo 0 (log 4) := image_grotzschMu_add_log ▸ ⟨r, hr, rfl⟩
  unfold upperBoundV3; rw [log_div (by norm_num) hr.1.ne']; linarith [hmem.2]

/-- $u_5(r) < \mu(r)$ for $r \in (0, 1)$ (Table 2 and Lemma 3.1(2)). -/
theorem lowerBoundU5_lt_grotzschMu {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    lowerBoundU5 r < grotzschMu r := by
  have h4 := lowerBoundU4_lt_grotzschMu (landenStepDown_mem_Ioo hr)
  have hrel : lowerBoundU4 (landenStepDown r) = 2 * lowerBoundU5 r := by
    unfold lowerBoundU4 lowerBoundU5; rw [landenStepDown_def]
    have heq : 1 / (r / (1 + √(1 - r ^ 2))) ^ 2 = ((1 + √(1 - r ^ 2)) / r) ^ 2 := by
      field_simp [hr.1.ne', (by positivity : 1 + √(1 - r ^ 2) ≠ 0)]
    rw [heq, log_pow]; norm_num
  rw [hrel, grotzschMu_landenStepDown hr] at h4; linarith

/-- $\mu(r) < v_2(r)$ for $r \in (0, 1)$ (`\eqref{bounds for mu-1}` and Lemma 3.1(2)). -/
theorem grotzschMu_lt_upperBoundV2 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    grotzschMu r < upperBoundV2 r := by
  have h3 := grotzschMu_lt_upperBoundV3 (landenStepDown_mem_Ioo hr)
  have hrel : upperBoundV3 (landenStepDown r) = 2 * upperBoundV2 r := by
    unfold upperBoundV3 upperBoundV2; rw [landenStepDown_def]
    have heq : 4 / (r / (1 + √(1 - r ^ 2))) ^ 2 = (2 * (1 + √(1 - r ^ 2)) / r) ^ 2 := by
      field_simp [hr.1.ne', (by positivity : 1 + √(1 - r ^ 2) ≠ 0)]; ring
    rw [heq, log_pow]; norm_num
  rw [hrel, grotzschMu_landenStepDown hr] at h3; linarith

/-- $v_2(r) < v_3(r)$ for $r \in (0, 1)$. -/
theorem upperBoundV2_lt_upperBoundV3 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    upperBoundV2 r < upperBoundV3 r := by
  have hr' := compl_mem_Ioo hr; unfold upperBoundV2 upperBoundV3
  exact log_lt_log (div_pos (by have := hr'.1; linarith) hr.1)
    (div_lt_div_of_pos_right (by linarith [hr'.2]) hr.1)

/-- $u_2(r) < u_1(r)$ for $r \in (0, 1)$ (`\eqref{bounds for mu-2}`). -/
theorem lowerBoundU2_lt_lowerBoundU1 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    lowerBoundU2 r < lowerBoundU1 r := by
  have hr' := compl_mem_Ioo hr; set w := √(√(√(1 - r ^ 2)))
  have hw0 : 0 < w := sqrt_pos.2 (sqrt_pos.2 hr'.1)
  have hw1 : w < 1 := by
    calc w < √1 := sqrt_lt_sqrt (sqrt_nonneg _) (by
          calc √(√(1 - r ^ 2)) < √1 := sqrt_lt_sqrt hr'.1.le hr'.2
            _ = 1 := sqrt_one)
      _ = 1 := sqrt_one
  have hw2 : w ^ 2 = √(√(1 - r ^ 2)) := sq_sqrt (sqrt_nonneg _)
  have hw4 : w ^ 4 = √(1 - r ^ 2) := by
    calc w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = √(1 - r ^ 2) := by rw [hw2, sq_sqrt hr'.1.le]
  have hw8 : w ^ 8 = 1 - r ^ 2 := by
    calc w ^ 8 = (w ^ 4) ^ 2 := by ring
      _ = 1 - r ^ 2 := by rw [hw4, sq_sqrt (by nlinarith [hr.1, hr.2])]
  have hw_rpow : √(1 - r ^ 2) ^ ((1 : ℝ) / 4) = w := by
    rw [← hw4, ← rpow_natCast w, ← rpow_mul hw0.le]; norm_num [rpow_one]
  have hu1 : lowerBoundU1 r = (1 / 2) * log ((1 + w) / (1 - w)) := by
    unfold lowerBoundU1; rw [hw_rpow, artanh_eq_half_log ⟨by linarith, hw1.le⟩]
  have hu2 : lowerBoundU2 r = (1 / 2) * log ((1 + w ^ 2) ^ 4 / r ^ 2) := by
    unfold lowerBoundU2
    have hsq : ((1 + w ^ 2) ^ 2 / r) ^ 2 = (1 + w ^ 2) ^ 4 / r ^ 2 := by ring
    rw [← hw2, ← hsq, log_pow]; ring
  have h1mw : 0 < 1 - w := by linarith
  have h1w2 : 0 < 1 + w ^ 2 := by positivity
  have h1w3 : 0 < 1 - w ^ 3 := by
    have := pow_lt_one₀ hw0.le hw1 (by norm_num : 3 ≠ 0); linarith
  rw [hu2, hu1]
  refine mul_lt_mul_of_pos_left
    (log_lt_log (div_pos (pow_pos h1w2 4) (sq_pos_of_pos hr.1)) ?_) (by norm_num)
  have hr2 : r ^ 2 = (1 - w) * (1 + w) * (1 + w ^ 2) * (1 + w ^ 4) := by
    linarith [hw8, show 1 - w ^ 8 = (1 - w) * (1 + w) * (1 + w ^ 2) * (1 + w ^ 4) by ring]
  rw [div_lt_div_iff₀ (sq_pos_of_pos hr.1) h1mw, hr2]
  have hdiff :
      (1 + w) * ((1 - w) * (1 + w) * (1 + w ^ 2) * (1 + w ^ 4)) - (1 + w ^ 2) ^ 4 * (1 - w) =
      2 * w * (1 - w) ^ 2 * (1 + w ^ 2) * (1 - w ^ 3) := by ring
  have hpos : 0 < 2 * w * (1 - w) ^ 2 * (1 + w ^ 2) * (1 - w ^ 3) :=
    mul_pos (mul_pos (mul_pos (mul_pos two_pos hw0) (sq_pos_of_pos h1mw)) h1w2) h1w3
  linarith

private lemma two_mul_lowerBoundU2_lt_lowerBoundU2_landenStepDown {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    2 * lowerBoundU2 s < lowerBoundU2 (landenStepDown s) := by
  have hs' := compl_mem_Ioo hs; set t := √(√(1 - s ^ 2))
  have ht0 : 0 < t := sqrt_pos.2 hs'.1
  have ht1 : t < 1 := by
    calc t < √1 := sqrt_lt_sqrt hs'.1.le hs'.2
      _ = 1 := sqrt_one
  have ht2 : t ^ 2 = √(1 - s ^ 2) := sq_sqrt hs'.1.le
  have ht4 : t ^ 4 = 1 - s ^ 2 := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = 1 - s ^ 2 := by rw [ht2, sq_sqrt (by nlinarith [hs.1, hs.2])]
  have h1pt2 : 0 < 1 + t ^ 2 := by positivity
  have h1pt : 0 < 1 + t := by positivity
  have h1mt : 0 < 1 - t := by linarith
  set s1 := landenStepDown s; have hs1_mem := landenStepDown_mem_Ioo hs
  have hs1_eq : s1 = (1 - t ^ 2) / (1 + t ^ 2) := by
    dsimp only [s1]; rw [landenStepDown_eq_one_sub_div_one_add hs.1 hs.2, ht2]
  have hcs1 : √(1 - s1 ^ 2) = 2 * t / (1 + t ^ 2) := by
    have hsq : 1 - s1 ^ 2 = (2 * t / (1 + t ^ 2)) ^ 2 := by
      rw [hs1_eq]; field_simp [h1pt2.ne']; ring
    rw [hsq, sqrt_sq (by positivity)]
  have h2u2 : 2 * lowerBoundU2 s = log ((1 + t) ^ 4 / s ^ 2) := by
    unfold lowerBoundU2
    have hsq : ((1 + t) ^ 2 / s) ^ 2 = (1 + t) ^ 4 / s ^ 2 := by ring
    rw [← hsq, log_pow]; ring
  have hu3 : lowerBoundU3 s1 = log ((1 + 6 * t + t ^ 2) / (1 - t ^ 2)) := by
    unfold lowerBoundU3; rw [hcs1, hs1_eq]
    have hquot : (1 + 3 * (2 * t / (1 + t ^ 2))) / ((1 - t ^ 2) / (1 + t ^ 2)) =
        (1 + 6 * t + t ^ 2) / (1 - t ^ 2) := by
      field_simp [h1pt2.ne', (by nlinarith : 1 - t ^ 2 ≠ 0)]; ring
    rw [hquot]
  have h2u2_lt_u3 : 2 * lowerBoundU2 s < lowerBoundU3 s1 := by
    rw [h2u2, hu3]
    refine log_lt_log (div_pos (pow_pos h1pt 4) (sq_pos_of_pos hs.1)) ?_
    have hs2 : s ^ 2 = (1 - t ^ 2) * (1 + t ^ 2) := by linarith [ht4]
    rw [hs2, div_lt_div_iff₀ (mul_pos (by nlinarith) h1pt2) (by nlinarith)]
    have hdiff :
        (1 + 6 * t + t ^ 2) * ((1 - t ^ 2) * (1 + t ^ 2)) - (1 + t) ^ 4 * (1 - t ^ 2) =
        2 * t * (1 - t) ^ 2 * (1 - t ^ 2) := by ring
    have hpos : 0 < 2 * t * (1 - t) ^ 2 * (1 - t ^ 2) :=
      mul_pos (mul_pos (mul_pos two_pos ht0) (sq_pos_of_pos h1mt)) (by nlinarith)
    linarith
  exact h2u2_lt_u3.trans (lowerBoundU3_lt_lowerBoundU2 hs1_mem)

private lemma two_pow_mul_lowerBoundU2_le {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    (2 : ℝ) ^ n * lowerBoundU2 s ≤ lowerBoundU2 (landenSeq s (-(n : ℤ))) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hneg : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by omega
    rw [hneg, landenSeq_sub_one hs (-(k : ℤ)), pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih zero_le_two).trans
      (two_mul_lowerBoundU2_lt_lowerBoundU2_landenStepDown (landenSeq_mem_Ioo hs (-(k : ℤ)))).le

private lemma lowerBoundU2_le_grotzschMu {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    lowerBoundU2 s ≤ grotzschMu s := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε (log_pos (by norm_num : (1 : ℝ) < 4)))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
  set sn := landenSeq s (-(n : ℤ)); have hsn := landenSeq_mem_Ioo hs (-(n : ℤ))
  have hu2_le_u4 : lowerBoundU2 sn ≤ lowerBoundU4 sn + log 4 := by
    unfold lowerBoundU2 lowerBoundU4
    have hc1 : √(√(1 - sn ^ 2)) < 1 := by
      calc √(√(1 - sn ^ 2)) < √1 := sqrt_lt_sqrt (compl_mem_Ioo hsn).1.le (compl_mem_Ioo hsn).2
        _ = 1 := sqrt_one
    have hnum : (1 + √(√(1 - sn ^ 2))) ^ 2 < 4 := by nlinarith [sqrt_nonneg (√(1 - sn ^ 2))]
    have hlt : log ((1 + √(√(1 - sn ^ 2))) ^ 2 / sn) < log (4 * (1 / sn)) := by
      rw [← mul_div_assoc, mul_one]
      exact log_lt_log (div_pos (sq_pos_of_pos (by positivity)) hsn.1)
        (div_lt_div_of_pos_right hnum hsn.1)
    rw [log_mul (by norm_num) (one_div_ne_zero hsn.1.ne')] at hlt; linarith
  have hmu_sn : grotzschMu sn = (2 : ℝ) ^ n * grotzschMu s := by
    have h := grotzschMu_eq_two_zpow_mul hs (-(n : ℤ))
    rw [zpow_neg, zpow_natCast] at h; field_simp [h2n.ne'] at h; linarith
  have hchain : (2 : ℝ) ^ n * lowerBoundU2 s ≤ (2 : ℝ) ^ n * grotzschMu s + log 4 := by
    have h4 := lowerBoundU4_lt_grotzschMu hsn; dsimp only [sn] at hu2_le_u4 hmu_sn h4
    linarith [two_pow_mul_lowerBoundU2_le hs n]
  have hdiv : lowerBoundU2 s ≤ grotzschMu s + log 4 / (2 : ℝ) ^ n := by
    refine le_of_mul_le_mul_left ?_ h2n
    have heq : (2 : ℝ) ^ n * (grotzschMu s + log 4 / (2 : ℝ) ^ n) =
        (2 : ℝ) ^ n * grotzschMu s + log 4 := by field_simp [h2n.ne']
    linarith
  rw [div_eq_mul_inv, ← inv_pow, ← one_div] at hdiv
  have heps : log 4 * (1 / 2 : ℝ) ^ n < ε := by
    calc log 4 * (1 / 2 : ℝ) ^ n < log 4 * (ε / log 4) :=
          mul_lt_mul_of_pos_left hn (log_pos (by norm_num))
      _ = ε := mul_div_cancel₀ ε (log_pos (by norm_num)).ne'
  linarith

/-- $u_2(r) < \mu(r)$ for $r \in (0, 1)$ (`\eqref{bounds for mu-1}`). -/
theorem lowerBoundU2_lt_grotzschMu {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    lowerBoundU2 r < grotzschMu r := by
  have h1 := two_mul_lowerBoundU2_lt_lowerBoundU2_landenStepDown hr
  have h2 := lowerBoundU2_le_grotzschMu (landenStepDown_mem_Ioo hr)
  rw [grotzschMu_landenStepDown hr] at h2; linarith

/-- $u_1(r) < \mu(r)$ for $r \in (0, 1)$ (`\eqref{bounds for mu-2}`). -/
theorem lowerBoundU1_lt_grotzschMu {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    lowerBoundU1 r < grotzschMu r := by
  have hr' := compl_mem_Ioo hr; set w := √(√(√(1 - r ^ 2)))
  have hw0 : 0 < w := sqrt_pos.2 (sqrt_pos.2 hr'.1)
  have hw1 : w < 1 := by
    calc w < √1 := sqrt_lt_sqrt (sqrt_nonneg _) (by
          calc √(√(1 - r ^ 2)) < √1 := sqrt_lt_sqrt hr'.1.le hr'.2
            _ = 1 := sqrt_one)
      _ = 1 := sqrt_one
  have hw2 : w ^ 2 = √(√(1 - r ^ 2)) := sq_sqrt (sqrt_nonneg _)
  have hw4 : w ^ 4 = √(1 - r ^ 2) := by
    calc w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = √(1 - r ^ 2) := by rw [hw2, sq_sqrt hr'.1.le]
  have hw_rpow : √(1 - r ^ 2) ^ ((1 : ℝ) / 4) = w := by
    rw [← hw4, ← rpow_natCast w, ← rpow_mul hw0.le]; norm_num [rpow_one]
  have h1mw : 0 < 1 - w := by linarith
  have h1w2 : 0 < 1 - w ^ 2 := by nlinarith
  have h1pw2 : 0 < 1 + w ^ 2 := by positivity
  have h1pw4 : 0 < 1 + w ^ 4 := by positivity
  set s1 := landenStepDown r; have hs1_mem := landenStepDown_mem_Ioo hr
  have hs1_eq : s1 = (1 - w ^ 4) / (1 + w ^ 4) := by
    dsimp only [s1]; rw [landenStepDown_eq_one_sub_div_one_add hr.1 hr.2, hw4]
  have hcs1 : √(1 - s1 ^ 2) = 2 * w ^ 2 / (1 + w ^ 4) := by
    have hsq : 1 - s1 ^ 2 = (2 * w ^ 2 / (1 + w ^ 4)) ^ 2 := by
      rw [hs1_eq]; field_simp [h1pw4.ne']; ring
    rw [hsq, sqrt_sq (by positivity)]
  set s2 := landenStepDown s1; have hs2_mem := landenStepDown_mem_Ioo hs1_mem
  have hs2_eq : s2 = ((1 - w ^ 2) / (1 + w ^ 2)) ^ 2 := by
    dsimp only [s2]; rw [landenStepDown_eq_one_sub_div_one_add hs1_mem.1 hs1_mem.2, hcs1]
    field_simp [h1pw4.ne', h1pw2.ne']; ring
  have hcs2_gt : 2 * w / (1 + w ^ 2) < √(√(1 - s2 ^ 2)) := by
    have h1s2 : 1 - s2 ^ 2 = 8 * w ^ 2 * (1 + w ^ 4) / (1 + w ^ 2) ^ 4 := by
      rw [hs2_eq]; field_simp [h1pw2.ne']; ring
    have hpow4 : (2 * w / (1 + w ^ 2)) ^ 4 < 1 - s2 ^ 2 := by
      rw [h1s2, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hdiff :
          8 * w ^ 2 * (1 + w ^ 4) * (1 + w ^ 2) ^ 4 - (2 * w) ^ 4 * (1 + w ^ 2) ^ 4 =
          8 * w ^ 2 * (1 - w ^ 2) ^ 2 * (1 + w ^ 2) ^ 4 := by ring
      have hpos : 0 < 8 * w ^ 2 * (1 - w ^ 2) ^ 2 * (1 + w ^ 2) ^ 4 :=
        mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hw0)) (sq_pos_of_pos h1w2))
          (pow_pos h1pw2 4)
      linarith
    have hsq_eq : (√(√(1 - s2 ^ 2))) ^ 4 = 1 - s2 ^ 2 := by
      have h1 := sq_sqrt (compl_mem_Ioo hs2_mem).1.le
      have h2 := sq_sqrt (by nlinarith [hs2_mem.1, hs2_mem.2] : 0 ≤ 1 - s2 ^ 2)
      calc (√(√(1 - s2 ^ 2))) ^ 4 = ((√(√(1 - s2 ^ 2))) ^ 2) ^ 2 := by ring
        _ = 1 - s2 ^ 2 := by rw [h1, h2]
    by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ (sqrt_nonneg _) hle 4]
  have h4u1_lt_u2 : 4 * lowerBoundU1 r < lowerBoundU2 s2 := by
    have hu1 : 4 * lowerBoundU1 r = log (((1 + w) / (1 - w)) ^ 2) := by
      unfold lowerBoundU1; rw [hw_rpow, artanh_eq_half_log ⟨by linarith, hw1.le⟩, log_pow]; ring
    have harg_id : ((1 + w) / (1 - w)) ^ 2 = (1 + 2 * w / (1 + w ^ 2)) ^ 2 / s2 := by
      rw [hs2_eq]; field_simp [h1mw.ne', h1w2.ne', h1pw2.ne']; ring
    have harg_lt : ((1 + w) / (1 - w)) ^ 2 < (1 + √(√(1 - s2 ^ 2))) ^ 2 / s2 := by
      rw [harg_id]
      exact div_lt_div_of_pos_right (pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num))
        hs2_mem.1
    rw [hu1]; unfold lowerBoundU2; exact log_lt_log (by positivity) harg_lt
  have hmu_s2 : grotzschMu s2 = 4 * grotzschMu r := by
    have h := grotzschMu_eq_two_zpow_mul hr (-2)
    have hs2_seq : landenSeq r (-2) = s2 := rfl
    rw [hs2_seq] at h; norm_num at h; linarith
  linarith [lowerBoundU2_lt_grotzschMu hs2_mem]

/-- $\mu(r) < v_1(r)$ for $r \in (0, 1)$ (`\eqref{bounds for mu-2}`). -/
theorem grotzschMu_lt_upperBoundV1 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    grotzschMu r < upperBoundV1 r := by
  have hr' := compl_mem_Ioo hr; have hu1 := lowerBoundU1_lt_grotzschMu hr'
  have hu1_eq : lowerBoundU1 √(1 - r ^ 2) = artanh (r ^ ((1 : ℝ) / 4)) := by
    unfold lowerBoundU1; rw [compl_compl hr]
  rw [hu1_eq] at hu1
  have hart_pos : 0 < artanh (r ^ ((1 : ℝ) / 4)) :=
    artanh_pos ⟨rpow_pos_of_pos hr.1 _, rpow_lt_one hr.1.le hr.2 (by norm_num)⟩
  have hmul := grotzschMu_mul_compl hr; unfold upperBoundV1; rw [lt_div_iff₀ (by positivity)]
  have h1 : grotzschMu r * (4 * artanh (r ^ ((1 : ℝ) / 4))) <
      grotzschMu r * (4 * grotzschMu √(1 - r ^ 2)) :=
    mul_lt_mul_of_pos_left (by linarith) (grotzschMu_pos hr)
  linarith

/-- Combined inequality chain `\eqref{bounds for mu-1}` for $r \in (0, 1)$:
$u_4(r) < u_3(r) < u_2(r) < \mu(r) < v_2(r) < v_3(r)$. -/
theorem grotzschMu_bounds_one {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    lowerBoundU4 r < lowerBoundU3 r ∧ lowerBoundU3 r < lowerBoundU2 r ∧
    lowerBoundU2 r < grotzschMu r ∧ grotzschMu r < upperBoundV2 r ∧
    upperBoundV2 r < upperBoundV3 r :=
  ⟨lowerBoundU4_lt_lowerBoundU3 hr, lowerBoundU3_lt_lowerBoundU2 hr,
   lowerBoundU2_lt_grotzschMu hr, grotzschMu_lt_upperBoundV2 hr, upperBoundV2_lt_upperBoundV3 hr⟩

/-- Combined inequality chain `\eqref{bounds for mu-2}` for $r \in (0, 1)$:
$u_2(r) < u_1(r) < \mu(r) < v_1(r)$. -/
theorem grotzschMu_bounds_two {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    lowerBoundU2 r < lowerBoundU1 r ∧ lowerBoundU1 r < grotzschMu r ∧
    grotzschMu r < upperBoundV1 r :=
  ⟨lowerBoundU2_lt_lowerBoundU1 hr, lowerBoundU1_lt_grotzschMu hr, grotzschMu_lt_upperBoundV1 hr⟩

/-! #### Table 4: Upper and lower bounds for $\mu^{-1}(y)$ for $y > 0$ -/

theorem lowerBoundU1Inv_lt_grotzschMuInv {y : ℝ} (hy : 0 < y) :
    lowerBoundU1Inv y < grotzschMuInv y := by
  have hmem := lowerBoundU1Inv_mem_Ioo hy
  simpa only [← lt_grotzschMu_iff hmem hy, lowerBoundU1_lowerBoundU1Inv hy] using
    lowerBoundU1_lt_grotzschMu hmem

theorem lowerBoundU3Inv_lt_grotzschMuInv {y : ℝ} (hy : 0 < y) :
    lowerBoundU3Inv y < grotzschMuInv y := by
  have hmem := lowerBoundU3Inv_mem_Ioo hy
  simpa only [← lt_grotzschMu_iff hmem hy, lowerBoundU3_lowerBoundU3Inv hy] using
    (lowerBoundU3_lt_lowerBoundU2 hmem).trans (lowerBoundU2_lt_grotzschMu hmem)

theorem lowerBoundU4Inv_lt_grotzschMuInv {y : ℝ} (hy : 0 < y) :
    lowerBoundU4Inv y < grotzschMuInv y := by
  have hmem := lowerBoundU4Inv_mem_Ioo hy
  simpa only [← lt_grotzschMu_iff hmem hy, lowerBoundU4_lowerBoundU4Inv y] using
    lowerBoundU4_lt_grotzschMu hmem

theorem lowerBoundU5Inv_lt_grotzschMuInv {y : ℝ} (hy : 0 < y) :
    lowerBoundU5Inv y < grotzschMuInv y := by
  have hmem := lowerBoundU5Inv_mem_Ioo hy
  simpa only [← lt_grotzschMu_iff hmem hy, lowerBoundU5_lowerBoundU5Inv hy] using
    lowerBoundU5_lt_grotzschMu hmem

theorem grotzschMuInv_lt_upperBoundV1Inv {y : ℝ} (hy : 0 < y) :
    grotzschMuInv y < upperBoundV1Inv y := by
  have hmem := upperBoundV1Inv_mem_Ioo hy
  simpa only [← grotzschMu_lt_iff hmem hy, upperBoundV1_upperBoundV1Inv hy] using
    grotzschMu_lt_upperBoundV1 hmem

theorem grotzschMuInv_lt_upperBoundV2Inv {y : ℝ} (hy : 0 < y) :
    grotzschMuInv y < upperBoundV2Inv y := by
  by_cases hgt : log 2 < y
  · have hmem := upperBoundV2Inv_mem_Ioo hgt
    simpa only [← grotzschMu_lt_iff hmem hy, upperBoundV2_upperBoundV2Inv hgt] using
      grotzschMu_lt_upperBoundV2 hmem
  · push Not at hgt; unfold upperBoundV2Inv
    rw [max_eq_right hgt, exp_log zero_lt_two, two_mul, exp_add, exp_log zero_lt_two]; norm_num
    exact (grotzschMuInv_mem_Ioo hy).2

theorem grotzschMuInv_lt_upperBoundV3Inv {y : ℝ} (hy : 0 < y) :
    grotzschMuInv y < upperBoundV3Inv y := by
  by_cases hgt : log 4 < y
  · have hmem := upperBoundV3Inv_mem_Ioo hgt
    simpa only [← grotzschMu_lt_iff hmem hy, upperBoundV3_upperBoundV3Inv hgt] using
      grotzschMu_lt_upperBoundV3 hmem
  · push Not at hgt; unfold upperBoundV3Inv
    rw [max_eq_right hgt, exp_neg, exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num
    exact (grotzschMuInv_mem_Ioo hy).2

/-! ### Monotonicity lemmas for Lemma 2.14 -/

/-- Strict monotonicity of $r \mapsto v_2(r) / \mu(r)$ on $(0, 1)$ (Lemma 2.14). -/
theorem strictMonoOn_upperBoundV2_div_grotzschMu :
    StrictMonoOn (fun r : ℝ ↦ upperBoundV2 r / grotzschMu r) (Ioo (0 : ℝ) 1) := by
  have hv3_mono : StrictMonoOn (fun r : ℝ ↦ upperBoundV3 r / grotzschMu r) (Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy; dsimp only
    have hnum_lt : log 4 - (grotzschMu x + log x) < log 4 - (grotzschMu y + log y) :=
      sub_lt_sub_left (strictAntiOn_grotzschMu_add_log hx hy hxy) (log 4)
    have hnum_pos : 0 < log 4 - (grotzschMu x + log x) := by
      have h := grotzschMu_lt_upperBoundV3 hx
      unfold upperBoundV3 at h; rw [log_div (by norm_num) hx.1.ne'] at h; linarith
    have hden_lt : grotzschMu y < grotzschMu x := strictAntiOn_grotzschMu hx hy hxy
    have hdiv_lt : (log 4 - (grotzschMu x + log x)) / grotzschMu x <
        (log 4 - (grotzschMu y + log y)) / grotzschMu y :=
      div_lt_div₀ hnum_lt hden_lt.le (hnum_pos.trans hnum_lt).le (grotzschMu_pos hy)
    have hrew : ∀ r ∈ Ioo (0 : ℝ) 1,
        upperBoundV3 r / grotzschMu r = 1 + (log 4 - (grotzschMu r + log r)) / grotzschMu r := by
      intro r hr; unfold upperBoundV3; rw [log_div (by norm_num) hr.1.ne']
      field_simp [(grotzschMu_pos hr).ne']; ring
    rw [hrew x hx, hrew y hy]; linarith
  have hcomp : ∀ r ∈ Ioo (0 : ℝ) 1,
      upperBoundV2 (landenStepUp r) / grotzschMu (landenStepUp r) =
        upperBoundV3 r / grotzschMu r := by
    intro r hr; have h1r : 0 < 1 + r := by linarith [hr.1]
    have h1mr : 0 < 1 - r := by linarith [hr.2]
    have hcu : √(1 - landenStepUp r ^ 2) = (1 - r) / (1 + r) := by
      rw [landenStepUp_def, one_sub_sq_two_mul_sqrt_div_one_add hr.1.le,
        sqrt_sq (div_nonneg h1mr.le h1r.le)]
    have hv2_eq : upperBoundV2 (landenStepUp r) = (1 / 2) * upperBoundV3 r := by
      unfold upperBoundV2 upperBoundV3; rw [hcu, landenStepUp_def]
      have harg : 2 * (1 + (1 - r) / (1 + r)) / (2 * √r / (1 + r)) = 2 / √r := by
        field_simp [h1r.ne', (sqrt_pos.2 hr.1).ne']; ring
      have hsq : (2 / √r) ^ 2 = 4 / r := by rw [div_pow, sq_sqrt hr.1.le]; norm_num
      rw [harg, ← hsq, log_pow]; norm_num; ring
    rw [hv2_eq, grotzschMu_landenStepUp hr]; field_simp [(grotzschMu_pos hr).ne']
  intro x hx y hy hxy; dsimp only
  have hdx : landenStepDown x ∈ Ioo (0 : ℝ) 1 := landenStepDown_mem_Ioo hx
  have hdy : landenStepDown y ∈ Ioo (0 : ℝ) 1 := landenStepDown_mem_Ioo hy
  have h1 := hv3_mono hdx hdy (strictMonoOn_landenStepDown hx hy hxy); dsimp only at h1
  rw [← hcomp (landenStepDown x) hdx, ← hcomp (landenStepDown y) hdy,
    landenStepUp_landenStepDown hx, landenStepUp_landenStepDown hy] at h1
  exact h1

private lemma hasDerivAt_artanh_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt artanh (1 / (1 - x ^ 2)) x := by
  have h1mx : 0 < 1 - x := by linarith [hx.2]
  have h1px : 0 < 1 + x := by linarith [hx.1]
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
  have hpos : 0 < (1 + x) / (1 - x) := div_pos h1px h1mx
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) / (1 - t))
      ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
    ((hasDerivAt_id' x).const_add 1).div ((hasDerivAt_id' x).const_sub 1) h1mx.ne'
  refine ((h1.sqrt hpos.ne').log (sqrt_pos.2 hpos).ne').congr_deriv ?_
  have hsq : √((1 + x) / (1 - x)) ^ 2 = (1 + x) / (1 - x) := sq_sqrt hpos.le
  have hprod : (1 - x) * (1 + x) = 1 - x ^ 2 := by ring
  field_simp [h1mx.ne', h1px.ne', (sqrt_pos.2 hpos).ne']
  rw [hsq]; field_simp [h1mx.ne']; linear_combination 2 * hprod

private lemma artanh_div_le_inv_sqrt {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    artanh t / t ≤ 1 / √(1 - t ^ 2) := by
  obtain ⟨ht0, ht1⟩ := ht; have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have hs : 0 < √(1 - t ^ 2) := sqrt_pos.2 h1t2
  have hd2 : ∀ x ∈ interior (Icc (0 : ℝ) t),
      HasDerivAt (fun y : ℝ ↦ y / √(1 - y ^ 2) - artanh y)
        ((1 * √(1 - x ^ 2) - x * (-x / √(1 - x ^ 2))) / √(1 - x ^ 2) ^ 2 -
          1 / (1 - x ^ 2)) x := by
    intro x hx; rw [interior_Icc] at hx
    have hx0 : 0 < x := hx.1; have hx1 : x < 1 := hx.2.trans ht1
    have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
    have hd1 : HasDerivAt (fun y : ℝ ↦ √(1 - y ^ 2)) (-x / √(1 - x ^ 2)) x := by
      convert ((hasDerivAt_pow 2 x).const_sub 1).sqrt h1x2.ne' using 1
      field_simp [(sqrt_pos.2 h1x2).ne']; ring
    exact ((hasDerivAt_id' x).div hd1 (sqrt_pos.2 h1x2).ne').sub
      (hasDerivAt_artanh_of_mem_Ioo ⟨by linarith, hx1⟩)
  have hmono : MonotoneOn (fun x : ℝ ↦ x / √(1 - x ^ 2) - artanh x) (Icc (0 : ℝ) t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) t) ?_
      (fun x hx ↦ (hd2 x hx).differentiableAt.differentiableWithinAt) ?_
    · refine (continuousOn_id.div ?_ fun x hx ↦ ?_).sub ?_
      · exact (continuous_const.sub (continuous_id.pow 2)).sqrt.continuousOn
      · have hx0 : 0 ≤ x := hx.1; have hx1 : x < 1 := hx.2.trans_lt ht1
        exact (sqrt_pos.2 (by nlinarith)).ne'
      · intro x hx; have hx0 : 0 ≤ x := hx.1; have hx1 : x < 1 := hx.2.trans_lt ht1
        exact (hasDerivAt_artanh_of_mem_Ioo ⟨by linarith, hx1⟩).continuousAt.continuousWithinAt
    · intro x hx; have hderiv := (hd2 x hx).deriv; rw [interior_Icc] at hx; rw [hderiv]
      have hx0 : 0 < x := hx.1; have hx1 : x < 1 := hx.2.trans ht1
      have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
      have hsx : 0 < √(1 - x ^ 2) := sqrt_pos.2 h1x2
      have hcsq : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := sq_sqrt h1x2.le
      have heq : (1 * √(1 - x ^ 2) - x * (-x / √(1 - x ^ 2))) / √(1 - x ^ 2) ^ 2 -
          1 / (1 - x ^ 2) = (1 - √(1 - x ^ 2)) / ((1 - x ^ 2) * √(1 - x ^ 2)) := by
        field_simp [h1x2.ne', hsx.ne']; rw [pow_succ _ 2, hcsq]; ring
      have hcsx_lt : √(1 - x ^ 2) < 1 := by
        calc √(1 - x ^ 2) < √1 := sqrt_lt_sqrt h1x2.le (by nlinarith)
          _ = 1 := sqrt_one
      rw [heq]; exact div_nonneg (by linarith) (by positivity)
  have hge := hmono (left_mem_Icc.2 ht0.le) (right_mem_Icc.2 ht0.le) ht0.le
  simp only [zero_div, sub_zero, artanh_zero] at hge
  have hart : artanh t ≤ t / √(1 - t ^ 2) := by linarith
  have hmul : artanh t * √(1 - t ^ 2) ≤ t := (le_div_iff₀ hs).1 hart
  rw [div_le_div_iff₀ ht0 hs]; linarith

private lemma legendreK_compl_pow_eight_ge {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    2 * π / (1 + t ^ 2) ^ 2 ≤ legendreK √(1 - t ^ 8) := by
  obtain ⟨ht0, ht1⟩ := ht; have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have h1pt2 : 0 < 1 + t ^ 2 := by positivity
  have h1pt4 : 0 < 1 + t ^ 4 := by positivity
  have h1t8 : 0 < 1 - t ^ 8 := by
    have := pow_lt_one₀ ht0.le ht1 (by norm_num : 8 ≠ 0); linarith
  set r2 := ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2; set r1 := (1 - t ^ 4) / (1 + t ^ 4)
  have hr2_pos : 0 < r2 := sq_pos_of_pos (div_pos h1t2 h1pt2)
  have hr2_lt : r2 < 1 := by
    have hlt1 : (1 - t ^ 2) / (1 + t ^ 2) < 1 := by rw [div_lt_one h1pt2]; nlinarith [pow_pos ht0 2]
    exact pow_lt_one₀ (div_nonneg h1t2.le h1pt2.le) hlt1 (by norm_num)
  have hr1_pos : 0 < r1 := div_pos (by nlinarith) h1pt4
  have hr1_lt : r1 < 1 := by rw [div_lt_one h1pt4]; nlinarith [pow_pos ht0 4]
  have hstep2 : 2 * √r2 / (1 + r2) = r1 := by
    rw [sqrt_sq (div_nonneg h1t2.le h1pt2.le)]; dsimp only [r2, r1]
    field_simp [h1pt2.ne', h1pt4.ne']; ring
  have hstep1 : 2 * √r1 / (1 + r1) = √(1 - t ^ 8) := by
    have hsq : (2 * √r1 / (1 + r1)) ^ 2 = √(1 - t ^ 8) ^ 2 := by
      rw [div_pow, mul_pow, sq_sqrt hr1_pos.le, sq_sqrt h1t8.le]; dsimp only [r1]
      field_simp [h1pt4.ne']; ring
    exact (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).1 hsq
  have hK1 : legendreK r1 = (1 + r2) * legendreK r2 := by
    rw [← hstep2]; exact legendreK_two_mul_sqrt_div_one_add hr2_pos.le hr2_lt
  have hK0 : legendreK √(1 - t ^ 8) = (1 + r1) * legendreK r1 := by
    rw [← hstep1]; exact legendreK_two_mul_sqrt_div_one_add hr1_pos.le hr1_lt
  have hprod : (1 + r1) * (1 + r2) = 4 / (1 + t ^ 2) ^ 2 := by
    dsimp only [r1, r2]; field_simp [h1pt4.ne', h1pt2.ne']; ring
  have hKr2 : π / 2 ≤ legendreK r2 := pi_div_two_le_legendreK (by nlinarith)
  rw [hK0, hK1, ← mul_assoc, hprod]
  have h1 : 2 * π / (1 + t ^ 2) ^ 2 = (4 / (1 + t ^ 2) ^ 2) * (π / 2) := by ring
  rw [h1]; exact mul_le_mul_of_nonneg_left hKr2 (by positivity)

private lemma deriv_grotzschMu_pow_four_mul_artanh_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (π / 2) * (1 + t ^ 2) * (1 + t ^ 4) * legendreK (t ^ 4) * legendreK √(1 - t ^ 8) -
      π ^ 2 * (artanh t / t) := by
  obtain ⟨ht0, ht1⟩ := ht
  have ht4_mem : t ^ 4 ∈ Ioo (0 : ℝ) 1 := ⟨pow_pos ht0 4, pow_lt_one₀ ht0.le ht1 (by norm_num)⟩
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have h1t8 : 0 < 1 - t ^ 8 := by
    have := pow_lt_one₀ ht0.le ht1 (by norm_num : 8 ≠ 0); linarith
  have hpow8 : (t ^ 4) ^ 2 = t ^ 8 := by ring
  have hc_mem : √(1 - t ^ 8) ∈ Ioo (0 : ℝ) 1 := by
    have h := compl_mem_Ioo ht4_mem; rwa [hpow8] at h
  have hK_pos : 0 < legendreK (t ^ 4) := legendreK_pos (sq_lt_one_of_mem_Ioo ht4_mem)
  have hKc_pos : 0 < legendreK √(1 - t ^ 8) := legendreK_pos (sq_lt_one_of_mem_Ioo hc_mem)
  have hKc_mu : legendreK √(1 - t ^ 8) = (2 / π) * grotzschMu (t ^ 4) * legendreK (t ^ 4) := by
    rw [grotzschMu_def, hpow8]; field_simp [pi_ne_zero, hK_pos.ne']
  rcases le_or_gt t (2 / 5) with ht_le | ht_gt
  · have hart_le : artanh t / t ≤ 5 / √21 := by
      calc artanh t / t ≤ 1 / √(1 - t ^ 2) := artanh_div_le_inv_sqrt ⟨ht0, ht1⟩
        _ ≤ 1 / (√21 / 5) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          rw [div_le_iff₀ (by norm_num), ← sqrt_sq (by norm_num : (0 : ℝ) ≤ 5), ← sqrt_mul h1t2.le]
          exact sqrt_le_sqrt (by nlinarith)
        _ = 5 / √21 := by ring
    have hs21 : (9 / 2 : ℝ) < √21 := by rw [lt_sqrt (by norm_num)]; norm_num
    have hart_lt : artanh t / t < 10 / 9 := by
      linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 5) (by norm_num) hs21]
    have hu2_gt : 40 / 9 < lowerBoundU2 (t ^ 4) := by
      have hlog2 : (693 / 1000 : ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
      have hlog128 : log 128 = 7 * log 2 := by
        rw [show (128 : ℝ) = 2 ^ 7 by norm_num, log_pow]; norm_num
      have ht4_le : t ^ 4 ≤ 16 / 625 := by
        linarith [pow_le_pow_left₀ ht0.le ht_le 4, show ((2 / 5 : ℝ) ^ 4) = 16 / 625 by norm_num]
      have hc1 : (9 / 10 : ℝ) ≤ √(1 - (t ^ 4) ^ 2) := by
        rw [le_sqrt (by norm_num) (by nlinarith [ht4_mem.1, ht4_mem.2])]; nlinarith [ht4_mem.1]
      have hc2 : (9 / 10 : ℝ) ≤ √(√(1 - (t ^ 4) ^ 2)) := by
        rw [le_sqrt (by norm_num) (sqrt_nonneg _)]; linarith
      have hnum : (361 / 100 : ℝ) ≤ (1 + √(√(1 - (t ^ 4) ^ 2))) ^ 2 := by nlinarith
      have harg : (128 : ℝ) < (1 + √(√(1 - (t ^ 4) ^ 2))) ^ 2 / t ^ 4 := by
        rw [lt_div_iff₀ ht4_mem.1]; linarith
      unfold lowerBoundU2; linarith [log_lt_log (by norm_num : (0 : ℝ) < 128) harg]
    have hK_gt : π / 2 < legendreK (t ^ 4) := by
      rw [← legendreK_zero]
      exact strictMonoOn_legendreK ⟨le_rfl, zero_lt_one⟩ ⟨ht4_mem.1.le, ht4_mem.2⟩ ht4_mem.1
    have hKsq : (π / 2) ^ 2 < legendreK (t ^ 4) ^ 2 :=
      pow_lt_pow_left₀ hK_gt pi_div_two_pos.le (by norm_num)
    have hfac : 1 < (1 + t ^ 2) * (1 + t ^ 4) := by nlinarith [pow_pos ht0 2, pow_pos ht0 4]
    have hprod_gt : artanh t / t < 1 / 4 * ((1 + t ^ 2) * (1 + t ^ 4) * lowerBoundU2 (t ^ 4)) := by
      nlinarith [lowerBoundU2_lt_grotzschMu ht4_mem]
    have hlow : π ^ 2 * (1 / 4 * ((1 + t ^ 2) * (1 + t ^ 4) * lowerBoundU2 (t ^ 4))) <
        (π / 2) * (1 + t ^ 2) * (1 + t ^ 4) * legendreK (t ^ 4) * legendreK √(1 - t ^ 8) := by
      rw [hKc_mu]
      have heq : (π / 2) * (1 + t ^ 2) * (1 + t ^ 4) * legendreK (t ^ 4) *
          ((2 / π) * grotzschMu (t ^ 4) * legendreK (t ^ 4)) =
          (1 + t ^ 2) * (1 + t ^ 4) * legendreK (t ^ 4) ^ 2 * grotzschMu (t ^ 4) := by
        field_simp [pi_ne_zero]
      have h1 : π ^ 2 * (1 / 4 * ((1 + t ^ 2) * (1 + t ^ 4) * lowerBoundU2 (t ^ 4))) =
          (1 + t ^ 2) * (1 + t ^ 4) * (π / 2) ^ 2 * lowerBoundU2 (t ^ 4) := by ring
      rw [heq, h1]
      exact mul_lt_mul'' (mul_lt_mul_of_pos_left hKsq (by positivity))
        (lowerBoundU2_lt_grotzschMu ht4_mem) (by positivity) (by linarith)
    linarith [mul_lt_mul_of_pos_left hprod_gt (sq_pos_of_pos pi_pos)]
  · have hart_pos : 0 < artanh t := artanh_pos ⟨ht0, ht1⟩
    have hK_u1 : (2 / π) * legendreK √(1 - t ^ 8) * artanh t < legendreK (t ^ 4) := by
      have hu1 := lowerBoundU1_lt_grotzschMu hc_mem
      have h1 : √(1 - √(1 - t ^ 8) ^ 2) = t ^ 4 := by
        rw [sq_sqrt h1t8.le, sub_sub_cancel, show t ^ 8 = (t ^ 4) ^ 2 by ring,
          sqrt_sq (pow_nonneg ht0.le 4)]
      have hu1_eq : lowerBoundU1 √(1 - t ^ 8) = artanh t := by
        unfold lowerBoundU1; rw [h1, ← rpow_natCast, ← rpow_mul ht0.le]; norm_num [rpow_one]
      rw [hu1_eq, grotzschMu_def, h1] at hu1
      have hmul := mul_lt_mul_of_pos_left hu1 (by positivity : 0 < (2 / π) * legendreK √(1 - t ^ 8))
      have heq : (2 / π) * legendreK √(1 - t ^ 8) *
          ((π / 2) * (legendreK (t ^ 4) / legendreK √(1 - t ^ 8))) = legendreK (t ^ 4) := by
        field_simp [pi_ne_zero, hKc_pos.ne']
      linarith
    have hright : (1 + t ^ 2) * (1 + t ^ 4) * legendreK √(1 - t ^ 8) ^ 2 * artanh t <
        (π / 2) * (1 + t ^ 2) * (1 + t ^ 4) * legendreK (t ^ 4) * legendreK √(1 - t ^ 8) := by
      have heq : (1 + t ^ 2) * (1 + t ^ 4) * legendreK √(1 - t ^ 8) ^ 2 * artanh t =
          (π / 2) * (1 + t ^ 2) * (1 + t ^ 4) *
            ((2 / π) * legendreK √(1 - t ^ 8) * artanh t) * legendreK √(1 - t ^ 8) := by
        field_simp [pi_ne_zero]
      rw [heq]; exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hK_u1 (by positivity)) hKc_pos
    have hKcsq : (2 * π / (1 + t ^ 2) ^ 2) ^ 2 ≤ legendreK √(1 - t ^ 8) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (legendreK_compl_pow_eight_ge ⟨ht0, ht1⟩) 2
    have hpoly : (1 + t ^ 2) ^ 3 < 4 * t * (1 + t ^ 4) := by
      have hid : 4 * t * (1 + t ^ 4) - (1 + t ^ 2) ^ 3 =
          (1 - t) ^ 2 * (2 * t + 2 * t ^ 2 + 2 * t ^ 3 - t ^ 4 - 1) := by ring
      have ht2 : (2 / 5 : ℝ) ^ 2 < t ^ 2 := by nlinarith
      have ht3 : (2 / 5 : ℝ) ^ 3 < t ^ 3 := by nlinarith
      have ht4_lt : t ^ 4 < 1 := by nlinarith [pow_pos ht0 2]
      have hfac2 : 0 < 2 * t + 2 * t ^ 2 + 2 * t ^ 3 - t ^ 4 - 1 := by nlinarith
      have hpos : 0 < (1 - t) ^ 2 * (2 * t + 2 * t ^ 2 + 2 * t ^ 3 - t ^ 4 - 1) := by positivity
      linarith
    have hpi_lt : π ^ 2 < t * ((1 + t ^ 2) * (1 + t ^ 4)) * legendreK √(1 - t ^ 8) ^ 2 := by
      have h1 : π ^ 2 * (4 * t * (1 + t ^ 4) / (1 + t ^ 2) ^ 3) =
          t * ((1 + t ^ 2) * (1 + t ^ 4)) * (2 * π / (1 + t ^ 2) ^ 2) ^ 2 := by
        field_simp [(by positivity : 1 + t ^ 2 ≠ 0)]; ring
      have h2 : π ^ 2 < π ^ 2 * (4 * t * (1 + t ^ 4) / (1 + t ^ 2) ^ 3) := by
        rw [lt_mul_iff_one_lt_right (sq_pos_of_pos pi_pos), one_lt_div (by positivity)]; exact hpoly
      have h3 : t * ((1 + t ^ 2) * (1 + t ^ 4)) * (2 * π / (1 + t ^ 2) ^ 2) ^ 2 ≤
          t * ((1 + t ^ 2) * (1 + t ^ 4)) * legendreK √(1 - t ^ 8) ^ 2 :=
        mul_le_mul_of_nonneg_left hKcsq (by positivity)
      linarith
    have hmul_art : π ^ 2 * (artanh t / t) <
        (1 + t ^ 2) * (1 + t ^ 4) * legendreK √(1 - t ^ 8) ^ 2 * artanh t := by
      have h1 : π ^ 2 * (artanh t / t) = (π ^ 2 * artanh t) / t := by ring
      rw [h1, div_lt_iff₀ ht0]; linarith [mul_lt_mul_of_pos_right hpi_lt hart_pos]
    linarith [hmul_art.trans hright]

private lemma strictMonoOn_grotzschMu_pow_four_mul_artanh :
    StrictMonoOn (fun t : ℝ ↦ grotzschMu (t ^ 4) * artanh t) (Ioo (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (0 : ℝ) 1) ?_ ?_
  · have hpow : ContinuousOn (fun t : ℝ ↦ t ^ 4) (Ioo (0 : ℝ) 1) := by fun_prop
    have hmu : ContinuousOn (fun t : ℝ ↦ grotzschMu (t ^ 4)) (Ioo (0 : ℝ) 1) :=
      continuousOn_grotzschMu.comp hpow fun t ht ↦
        ⟨pow_pos ht.1 4, pow_lt_one₀ ht.1.le ht.2 (by norm_num)⟩
    have hart : ContinuousOn artanh (Ioo (0 : ℝ) 1) := fun t ht ↦
      (hasDerivAt_artanh_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt
    exact hmu.mul hart
  · intro t ht; rw [interior_Ioo] at ht; obtain ⟨ht0, ht1⟩ := ht
    have ht4_mem : t ^ 4 ∈ Ioo (0 : ℝ) 1 := ⟨pow_pos ht0 4, pow_lt_one₀ ht0.le ht1 (by norm_num)⟩
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
    have h1t8 : 0 < 1 - t ^ 8 := by
      have := pow_lt_one₀ ht0.le ht1 (by norm_num : 8 ≠ 0); linarith
    have hK_pos : 0 < legendreK (t ^ 4) := legendreK_pos (sq_lt_one_of_mem_Ioo ht4_mem)
    have hd_mu : HasDerivAt (fun x : ℝ ↦ grotzschMu (x ^ 4))
        (-(π ^ 2 / (4 * t ^ 4 * (1 - (t ^ 4) ^ 2) * legendreK (t ^ 4) ^ 2)) * (4 * t ^ 3)) t :=
      HasDerivAt.comp (h₂ := grotzschMu) (h := fun x : ℝ ↦ x ^ 4) t
        (hasDerivAt_grotzschMu ht4_mem) (by simpa using hasDerivAt_pow 4 t)
    have hd_art := hasDerivAt_artanh_of_mem_Ioo ⟨by linarith, ht1⟩
    rw [show (fun t : ℝ ↦ grotzschMu (t ^ 4) * artanh t) =
      (fun x : ℝ ↦ grotzschMu (x ^ 4)) * artanh from rfl, (hd_mu.mul hd_art).deriv]
    have hnum_eq :
        (-(π ^ 2 / (4 * t ^ 4 * (1 - (t ^ 4) ^ 2) * legendreK (t ^ 4) ^ 2)) * (4 * t ^ 3)) *
          artanh t + grotzschMu (t ^ 4) * (1 / (1 - t ^ 2)) =
        t * ((π / 2) * (1 + t ^ 2) * (1 + t ^ 4) * legendreK (t ^ 4) * legendreK √(1 - t ^ 8) -
          π ^ 2 * (artanh t / t)) / (t * (1 - t ^ 8) * legendreK (t ^ 4) ^ 2) := by
      rw [grotzschMu_def, show (t ^ 4) ^ 2 = t ^ 8 by ring]
      have hfac8 : 1 - t ^ 8 = (1 - t ^ 2) * (1 + t ^ 2) * (1 + t ^ 4) := by ring
      field_simp [ht0.ne', h1t2.ne', h1t8.ne', hK_pos.ne']; rw [hfac8]; ring
    rw [hnum_eq]
    exact div_pos
      (mul_pos ht0 (deriv_grotzschMu_pow_four_mul_artanh_pos ⟨ht0, ht1⟩)) (by positivity)

/-- Strict monotonicity of $r \mapsto \mu(r) / u_1(r)$ on $(0, 1)$ (Lemma 2.14). -/
theorem strictMonoOn_grotzschMu_div_lowerBoundU1 :
    StrictMonoOn (fun r : ℝ ↦ grotzschMu r / lowerBoundU1 r) (Ioo (0 : ℝ) 1) := by
  have hrew : ∀ r ∈ Ioo (0 : ℝ) 1,
      let t := √(1 - r ^ 2) ^ ((1 : ℝ) / 4)
      grotzschMu r / lowerBoundU1 r = (π ^ 2 / 4) / (grotzschMu (t ^ 4) * artanh t) := by
    intro r hr; dsimp only
    set t := √(1 - r ^ 2) ^ ((1 : ℝ) / 4); have hr' := compl_mem_Ioo hr
    have ht4 : t ^ 4 = √(1 - r ^ 2) := by
      dsimp only [t]; rw [← rpow_natCast, ← rpow_mul hr'.1.le]; norm_num [rpow_one]
    have hmu'_ne : grotzschMu √(1 - r ^ 2) ≠ 0 := (grotzschMu_pos hr').ne'
    have ht_mem : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨rpow_pos_of_pos hr'.1 _, rpow_lt_one hr'.1.le hr'.2 (by norm_num)⟩
    have hart_ne : artanh t ≠ 0 := (artanh_pos ht_mem).ne'
    have hmu_eq : grotzschMu r = (π ^ 2 / 4) / grotzschMu √(1 - r ^ 2) := by
      field_simp [hmu'_ne]; linarith [grotzschMu_mul_compl hr]
    unfold lowerBoundU1; dsimp only [t]; rw [ht4, hmu_eq]; field_simp [hmu'_ne, hart_ne]
  intro x hx y hy hxy; dsimp only
  have hx' := compl_mem_Ioo hx; have hy' := compl_mem_Ioo hy
  set tx := √(1 - x ^ 2) ^ ((1 : ℝ) / 4); set ty := √(1 - y ^ 2) ^ ((1 : ℝ) / 4)
  have htx_mem : tx ∈ Ioo (0 : ℝ) 1 :=
    ⟨rpow_pos_of_pos hx'.1 _, rpow_lt_one hx'.1.le hx'.2 (by norm_num)⟩
  have hty_mem : ty ∈ Ioo (0 : ℝ) 1 :=
    ⟨rpow_pos_of_pos hy'.1 _, rpow_lt_one hy'.1.le hy'.2 (by norm_num)⟩
  have hc_lt : √(1 - y ^ 2) < √(1 - x ^ 2) :=
    sqrt_lt_sqrt (by nlinarith [hy.1, hy.2]) (by nlinarith [hx.1, hy.1])
  have hmono_t := strictMonoOn_grotzschMu_pow_four_mul_artanh hty_mem htx_mem
    (rpow_lt_rpow hy'.1.le hc_lt (by norm_num))
  dsimp only at hmono_t
  rw [hrew x hx, hrew y hy]
  have hty4_mem : ty ^ 4 ∈ Ioo (0 : ℝ) 1 :=
    ⟨pow_pos hty_mem.1 4, pow_lt_one₀ hty_mem.1.le hty_mem.2 (by norm_num)⟩
  exact div_lt_div_of_pos_left (by positivity)
    (mul_pos (grotzschMu_pos hty4_mem) (artanh_pos hty_mem)) hmono_t
end Papers.arxiv_2212_09336
