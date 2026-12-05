module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.ParticularKernel

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Far-Plus-Near Principal Value Decomposition of the Particular Solution

Formalizes the near-shell principal-value contribution `particularNear` and the decomposition
$u^f(p) = (2\pi)^{-d-n} (u^f_{\mathrm{far}}(p) + u^f_{\mathrm{near}}(p))$ from Sections 2–3 of
M. N. Demchenko, *Asymptotic properties of solutions to a
certain ultrahyperbolic equation* (`arXiv:2210.17413`).

## Main declarations

- `particularNear`: near-shell principal-value contribution
  $\int_{S^{n-1}} \mathrm{v.p.}\int_{\mathbb{R}^d \times \mathbb{R}}
  \frac{1}{y} K_{\mathrm{near}}(p, \sigma; \xi, y)\,d\xi\,dy\,dS_\sigma$.
- `particularSolution_eq_far_add_near`: decomposition
  $u^f(p) = (2\pi)^{-d-n} (u^f_{\mathrm{far}}(p) + u^f_{\mathrm{near}}(p))$.
- `pvIntegral_snd_mul_schwartz`: principal-value cancellation
  $\mathrm{v.p.}\int_{E' \times \mathbb{R}} \frac{1}{y} (y G(x', y))\,dx'\,dy =
  \int_{E' \times \mathbb{R}} G(x', y)\,dx'\,dy$.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 172–192 and 410–457.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform InnerProductSpace Laplacian RealInnerProductSpace
open scoped SchwartzMap

section ParticularSolutionHelpers

private lemma norm_cexp_I_mul_ofReal_ps (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

lemma norm_farFactor_sq_le (r : ℝ) : |farFactor (r ^ 2)| ≤ 16 := by
  rw [farFactor_def]
  split_ifs with h1 h2
  · rw [abs_inv]
    have hlo : (3 / 4 : ℝ) ≤ |1 - r ^ 2| := by
      rw [abs_of_pos (by linarith)]; linarith
    calc |1 - r ^ 2|⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlo
      _ ≤ 16 := by norm_num
  · simp
  · push Not at h2
    have hnum : |1 - nearBump (Real.sqrt (r ^ 2))| ≤ 1 := by
      rw [abs_le]
      have h0 := nearBump.nonneg (x := Real.sqrt (r ^ 2))
      have h1' := nearBump.le_one (x := Real.sqrt (r ^ 2))
      constructor <;> linarith
    rw [abs_div, div_le_iff₀ (by linarith)]
    linarith

lemma norm_energy_cpow_le {d : ℕ} {m : ℝ} (hm : 0 < m) (n : ℕ) (ξ : SpaceVec d) :
    ‖(((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1))‖ ≤
      (1 + m⁻¹) ^ 2 * (1 + |m|) ^ n * (1 + ‖ξ‖) ^ n := by
  have hpos : 0 < ‖ξ‖ ^ 2 + m ^ 2 := by positivity
  have hexp : (((n : ℂ) / 2) - 1) = ((((n : ℝ) / 2) - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, ← Complex.ofReal_cpow hpos.le, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hbase : ‖ξ‖ ^ 2 + m ^ 2 ≤ ((1 + |m|) * (1 + ‖ξ‖)) ^ 2 := by
    nlinarith [norm_nonneg ξ, abs_nonneg m, sq_abs m]
  have hlo : (1 + m⁻¹)⁻¹ ^ 2 ≤ ‖ξ‖ ^ 2 + m ^ 2 := by
    have hinv : (1 + m⁻¹)⁻¹ ≤ m := by
      rw [inv_le_comm₀ (by positivity) hm]
      have : 1 ≤ m⁻¹ * m := by rw [inv_mul_cancel₀ hm.ne']
      nlinarith [inv_pos.mpr hm]
    calc (1 + m⁻¹)⁻¹ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
      _ ≤ ‖ξ‖ ^ 2 + m ^ 2 := by linarith [sq_nonneg ‖ξ‖]
  have hsplit : (‖ξ‖ ^ 2 + m ^ 2) ^ (((n : ℝ) / 2) - 1) =
      (‖ξ‖ ^ 2 + m ^ 2) ^ ((n : ℝ) / 2) * (‖ξ‖ ^ 2 + m ^ 2) ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hpos]; congr 1
  rw [hsplit]
  have h1 : (‖ξ‖ ^ 2 + m ^ 2) ^ ((n : ℝ) / 2) ≤ ((1 + |m|) * (1 + ‖ξ‖)) ^ n := by
    calc (‖ξ‖ ^ 2 + m ^ 2) ^ ((n : ℝ) / 2)
        ≤ (((1 + |m|) * (1 + ‖ξ‖)) ^ 2) ^ ((n : ℝ) / 2) :=
          Real.rpow_le_rpow hpos.le hbase (by positivity)
      _ = ((1 + |m|) * (1 + ‖ξ‖)) ^ (n : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
      _ = ((1 + |m|) * (1 + ‖ξ‖)) ^ n := Real.rpow_natCast _ n
  have h2 : (‖ξ‖ ^ 2 + m ^ 2) ^ (-1 : ℝ) ≤ (1 + m⁻¹) ^ 2 := by
    rw [Real.rpow_neg hpos.le, Real.rpow_one, inv_le_comm₀ hpos (by positivity)]
    calc ((1 + m⁻¹) ^ 2)⁻¹ = (1 + m⁻¹)⁻¹ ^ 2 := (inv_pow _ _).symm
      _ ≤ ‖ξ‖ ^ 2 + m ^ 2 := hlo
  calc (‖ξ‖ ^ 2 + m ^ 2) ^ ((n : ℝ) / 2) * (‖ξ‖ ^ 2 + m ^ 2) ^ (-1 : ℝ)
      ≤ ((1 + |m|) * (1 + ‖ξ‖)) ^ n * (1 + m⁻¹) ^ 2 := by gcongr
    _ = (1 + m⁻¹) ^ 2 * (1 + |m|) ^ n * (1 + ‖ξ‖) ^ n := by rw [mul_pow]; ring

lemma norm_fourier_rescaled_le {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : ℕ) (ξ : SpaceVec d) (τ : TimeVec n) :
    ‖paperFourierTransform f (ξ, (Real.sqrt (‖ξ‖ ^ 2 + m ^ 2)) • τ)‖ ≤
      (1 + m⁻¹) ^ p * schwartzFunctional 0 p (paperFourierTransformSchwartz f) *
        (1 + ‖(ξ, τ)‖) ^ (-(p : ℝ)) := by
  let fHat := paperFourierTransformSchwartz f
  let q' : SpacetimeVec d n := (ξ, (Real.sqrt (‖ξ‖ ^ 2 + m ^ 2)) • τ)
  have hm_le : m ≤ Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) :=
    Real.le_sqrt hm.le (by positivity) |>.mpr (by nlinarith [sq_nonneg ‖ξ‖])
  have hnorm_le : 1 + ‖(ξ, τ)‖ ≤ (1 + m⁻¹) * (1 + ‖q'‖) := by
    have h1 : ‖ξ‖ ≤ ‖q'‖ := le_max_left _ _
    have h2 : ‖τ‖ ≤ m⁻¹ * ‖q'‖ := by
      rw [inv_mul_eq_div, le_div_iff₀' hm]
      calc m * ‖τ‖ ≤ Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) * ‖τ‖ := by gcongr
        _ = ‖(Real.sqrt (‖ξ‖ ^ 2 + m ^ 2)) • τ‖ := by
            rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ ‖q'‖ := le_max_right _ _
    have hmax : ‖(ξ, τ)‖ ≤ (1 + m⁻¹) * ‖q'‖ := by
      rw [Prod.norm_def, max_le_iff]
      dsimp only
      constructor
      · nlinarith [norm_nonneg q', inv_pos.mpr hm]
      · linarith [norm_nonneg q']
    nlinarith [inv_pos.mpr hm]
  have hpow : (1 + ‖(ξ, τ)‖) ^ p ≤ (1 + m⁻¹) ^ p * (1 + ‖q'‖) ^ p := by
    calc (1 + ‖(ξ, τ)‖) ^ p ≤ ((1 + m⁻¹) * (1 + ‖q'‖)) ^ p :=
          pow_le_pow_left₀ (by positivity) hnorm_le p
      _ = (1 + m⁻¹) ^ p * (1 + ‖q'‖) ^ p := mul_pow _ _ _
  have hf_le : ‖fHat q'‖ ≤ schwartzFunctional 0 p fHat * (1 + ‖q'‖) ^ (-(p : ℝ)) := by
    rw [mul_comm, Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀' (by positivity),
      Real.rpow_natCast]
    exact norm_apply_le_schwartzFunctional fHat 0 p q'
  have hsf := schwartzFunctional_nonneg 0 p fHat
  rw [← paperFourierTransformSchwartz_apply f q']
  calc ‖fHat q'‖ ≤ schwartzFunctional 0 p fHat * (1 + ‖q'‖) ^ (-(p : ℝ)) := hf_le
    _ = schwartzFunctional 0 p fHat * ((1 + ‖q'‖) ^ p)⁻¹ := by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    _ ≤ schwartzFunctional 0 p fHat * ((1 + m⁻¹) ^ p * ((1 + ‖(ξ, τ)‖) ^ p)⁻¹) := by
        gcongr
        rw [inv_le_comm₀ (by positivity) (by positivity)]
        calc ((1 + m⁻¹) ^ p * ((1 + ‖(ξ, τ)‖) ^ p)⁻¹)⁻¹
            = (1 + ‖(ξ, τ)‖) ^ p / (1 + m⁻¹) ^ p := by field_simp
          _ ≤ (1 + ‖q'‖) ^ p := by
              rw [div_le_iff₀' (by positivity)]; exact hpow
    _ = (1 + m⁻¹) ^ p * schwartzFunctional 0 p fHat * (1 + ‖(ξ, τ)‖) ^ (-(p : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast]; ring

/-- Cauchy principal value cancellation $\mathrm{v.p.}\int_{E' \times \mathbb{R}}
\frac{1}{y} (y G(x', y))\,dx'\,dy = \int_{E' \times \mathbb{R}} G(x', y)\,dx'\,dy$ for
$G \in \mathcal{S}(E' \times \mathbb{R}, \mathbb{C})$. -/
lemma pvIntegral_snd_mul_schwartz {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (G : 𝓢(E' × ℝ, ℂ)) :
    pvIntegral (fun w : E' × ℝ ↦ ((w.2 : ℂ)) * G w) = ∫ w : E' × ℝ, G w := by
  have hmeas_set : ∀ ε : ℝ, MeasurableSet {w : E' × ℝ | ε < |w.2|} := fun ε ↦
    (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet
  have hlim : Tendsto (pvTruncated (fun w : E' × ℝ ↦ ((w.2 : ℂ)) * G w))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ w : E' × ℝ, G w)) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (F := fun (ε : ℝ) (w : E' × ℝ) ↦ {q : E' × ℝ | ε < |q.2|}.indicator G w)
      (f := G) (l := 𝓝[>] (0 : ℝ)) (fun w : E' × ℝ ↦ ‖G w‖)
      (eventually_nhdsWithin_of_forall fun ε _ ↦
        (schwartz_integrable_prod G).aestronglyMeasurable.indicator (hmeas_set ε))
      (eventually_nhdsWithin_of_forall fun ε _ ↦ ae_of_all _ fun w ↦ by
        rw [norm_indicator_eq_indicator_norm]
        by_cases hw : w ∈ {q : E' × ℝ | ε < |q.2|}
        · rw [indicator_of_mem hw]
        · rw [indicator_of_notMem hw]; positivity)
      (schwartz_integrable_prod G).norm
      ?_
    · refine hdom.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
      rw [pvTruncated_def]
      rw [integral_indicator (hmeas_set ε)]
      refine setIntegral_congr_fun (hmeas_set ε) fun w (hw : ε < |w.2|) ↦ ?_
      have hw0 : (w.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp (lt_trans hε hw))
      field_simp [hw0]
    · have hae : ∀ᵐ w : E' × ℝ ∂volume, w.2 ≠ 0 := by
        have hnull : volume {w : E' × ℝ | w.2 = 0} = 0 := by
          have hset : {w : E' × ℝ | w.2 = 0} =
              (univ : Set E') ×ˢ ({(0 : ℝ)} : Set ℝ) := by ext w; simp
          rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
        simpa [ae_iff] using hnull
      filter_upwards [hae] with w hw
      have habs : 0 < |w.2| := abs_pos.mpr hw
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds habs)] with ε hε
      rw [indicator_of_mem hε]
  exact hlim.limUnder_eq

lemma integrable_spacetime_weight_ps (d n : ℕ) :
    Integrable (fun q : SpacetimeVec d n ↦
      (1 + ‖q‖) ^ (-((Module.finrank ℝ (SpaceVec d) +
        Module.finrank ℝ (TimeVec n) + 2 : ℕ) : ℝ))) volume := by
  set p₁ := Module.finrank ℝ (SpaceVec d) + 1
  set p₂ := Module.finrank ℝ (TimeVec n) + 1
  refine ((integrable_one_add_norm_rpow_neg (SpaceVec d)).mul_prod
    (integrable_one_add_norm_rpow_neg (TimeVec n))).mono'
    (((continuous_const.add continuous_norm).rpow_const fun q ↦
      Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg q)).ne').aestronglyMeasurable)
    (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← mul_inv,
    inv_le_inv₀ (by positivity) (by positivity), Real.rpow_natCast, Real.rpow_natCast,
    Real.rpow_natCast]
  have h1 : 1 + ‖q.1‖ ≤ 1 + ‖q‖ := by gcongr; exact le_max_left _ _
  have h2 : 1 + ‖q.2‖ ≤ 1 + ‖q‖ := by gcongr; exact le_max_right _ _
  calc (1 + ‖q.1‖) ^ p₁ * (1 + ‖q.2‖) ^ p₂ ≤ (1 + ‖q‖) ^ p₁ * (1 + ‖q‖) ^ p₂ := by gcongr
    _ = (1 + ‖q‖) ^ (Module.finrank ℝ (SpaceVec d) + Module.finrank ℝ (TimeVec n) + 2) := by
        rw [← pow_add]; congr 1; dsimp [p₁, p₂]; omega

lemma continuous_nearFactor_ps : Continuous nearFactor := by
  rw [continuous_iff_continuousAt]; intro y₀
  by_cases hy₀ : y₀ < 1
  · have hev : nearFactor =ᶠ[𝓝 y₀] fun y ↦ nearBump (1 - y) / (2 - y) := by
      filter_upwards [Iio_mem_nhds hy₀] with y hy; exact nearFactor_eq_of_lt_one hy
    exact ((nearBump.continuous.continuousAt.comp (continuousAt_const.sub continuousAt_id)).div
      (continuousAt_const.sub continuousAt_id)
      (by change 2 - y₀ ≠ 0; linarith)).congr_of_eventuallyEq hev
  · have hev : nearFactor =ᶠ[𝓝 y₀] 0 := by
      filter_upwards [Ioi_mem_nhds (by linarith : 1 / 2 < y₀)] with y (hy : 1 / 2 < y)
      exact nearFactor_eq_zero_of_abs_ge (by rw [abs_of_pos (by linarith)]; linarith)
    exact continuousAt_const.congr_of_eventuallyEq hev

lemma continuous_radialBridge_ps : Continuous radialBridge := by
  rw [funext radialBridge_def]
  have hb : Continuous (fun y : ℝ ↦ bridgeBump (1 - y)) :=
    bridgeBump.continuous.comp (continuous_const.sub continuous_id)
  fun_prop

lemma continuous_nearKernel_sphere {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) :
    Continuous (fun q : sphere (0 : TimeVec n) 1 × (SpaceVec d × ℝ) ↦
      nearKernelSchwartz hm f p q.1 q.2) := by
  simp_rw [nearKernelSchwartz_apply_explicit hm, nearPhaseForm_apply]
  have hrb := continuous_radialBridge_ps
  have hnf := continuous_nearFactor_ps
  have he : Continuous (energyFactor (d := d) m) :=
    ((continuous_norm).pow 2 |>.add continuous_const).sqrt
  have hf_cont : Continuous (fun q : sphere (0 : TimeVec n) 1 × (SpaceVec d × ℝ) ↦
      paperFourierTransform f
        (q.2.1, (radialBridge q.2.2 * energyFactor m q.2.1) • (q.1 : TimeVec n))) := by
    have heq' : (fun q : sphere (0 : TimeVec n) 1 × (SpaceVec d × ℝ) ↦
        paperFourierTransform f
          (q.2.1, (radialBridge q.2.2 * energyFactor m q.2.1) • (q.1 : TimeVec n))) =
        fun q : sphere (0 : TimeVec n) 1 × (SpaceVec d × ℝ) ↦
          paperFourierTransformSchwartz f
            (q.2.1, (radialBridge q.2.2 * energyFactor m q.2.1) • (q.1 : TimeVec n)) := by
      ext q; exact (paperFourierTransformSchwartz_apply f _).symm
    rw [heq']
    exact (paperFourierTransformSchwartz f).continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk
        (((hrb.comp (continuous_snd.comp continuous_snd)).mul
          (he.comp (continuous_fst.comp continuous_snd))).smul
          (continuous_subtype_val.comp continuous_fst)))
  have hcpow_cont : Continuous (fun q : sphere (0 : TimeVec n) 1 × (SpaceVec d × ℝ) ↦
      (((‖q.2.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1))) := by
    have heq' : (fun q : sphere (0 : TimeVec n) 1 × (SpaceVec d × ℝ) ↦
        (((‖q.2.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1))) =
        fun q : sphere (0 : TimeVec n) 1 × (SpaceVec d × ℝ) ↦
          ((((‖q.2.1‖ ^ 2 + m ^ 2) ^ (((n : ℝ) / 2) - 1) : ℝ) : ℂ)) := by
      ext q
      have hexp : (((n : ℂ) / 2) - 1) = ((((n : ℝ) / 2) - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow (by positivity)]
    rw [heq']
    exact Complex.continuous_ofReal.comp
      ((((continuous_norm.comp (continuous_fst.comp continuous_snd)).pow 2 |>.add
        continuous_const).rpow_const fun q ↦
          Or.inl (by positivity : 0 < ‖q.2.1‖ ^ 2 + m ^ 2).ne'))
  fun_prop

end ParticularSolutionHelpers

section ParticularSolutionDecomposition

private instance instIsFiniteMeasureUnitSphereMeasurePS (n : ℕ) :
    IsFiniteMeasure (unitSphereMeasure n) := by
  rw [unitSphereMeasure_def]; infer_instance

/-- Near-shell principal-value contribution to $(2\pi)^{d+n} u^f$. -/
noncomputable def particularNear {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) : ℂ :=
  ∫ σ : sphere (0 : TimeVec n) 1,
    pvIntegral (nearKernelSchwartz hm f p σ) ∂(unitSphereMeasure n)

lemma particularNear_def {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) :
    particularNear hm f p =
      ∫ σ : sphere (0 : TimeVec n) 1,
        pvIntegral (nearKernelSchwartz hm f p σ) ∂(unitSphereMeasure n) := rfl

private noncomputable def farSpacetimeIntegrand {d n : ℕ} (m : ℝ)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p q : SpacetimeVec d n) : ℂ :=
  Complex.exp
      (Complex.I *
        ((⟪p.1, q.1⟫_ℝ - ⟪p.2, q.2⟫_ℝ * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) : ℝ) : ℂ)) *
    (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1)) *
    paperFourierTransform f (q.1, (Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) • q.2) *
    ((farFactor (‖q.2‖ ^ 2) : ℝ) : ℂ)

private lemma norm_farSpacetimeIntegrand_le {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : SpacetimeVec d n,
      ‖farSpacetimeIntegrand m f p q‖ ≤ C * (1 + ‖q‖) ^ (-(k : ℝ)) := by
  let fHat := paperFourierTransformSchwartz f
  have hsf := schwartzFunctional_nonneg 0 (n + k) fHat
  let C : ℝ := 16 * ((1 + m⁻¹) ^ 2 * (1 + |m|) ^ n) *
    ((1 + m⁻¹) ^ (n + k) * schwartzFunctional 0 (n + k) fHat)
  refine ⟨C, by positivity, fun q ↦ ?_⟩
  dsimp only [farSpacetimeIntegrand]
  rw [norm_mul, norm_mul, norm_mul, norm_cexp_I_mul_ofReal_ps, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have h1 := norm_energy_cpow_le hm n q.1
  have h2 := norm_fourier_rescaled_le hm f (n + k) q.1 q.2
  have h3 := norm_farFactor_sq_le ‖q.2‖
  have hq1 : (1 + ‖q.1‖) ^ n ≤ (1 + ‖q‖) ^ n := by gcongr; exact le_max_left _ _
  calc ‖(((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1))‖ *
          ‖paperFourierTransform f (q.1, (Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) • q.2)‖ *
          |farFactor (‖q.2‖ ^ 2)|
      ≤ ((1 + m⁻¹) ^ 2 * (1 + |m|) ^ n * (1 + ‖q.1‖) ^ n) *
          ((1 + m⁻¹) ^ (n + k) * schwartzFunctional 0 (n + k) fHat *
            (1 + ‖q‖) ^ (-((n + k : ℕ) : ℝ))) * 16 := by gcongr
    _ ≤ ((1 + m⁻¹) ^ 2 * (1 + |m|) ^ n * (1 + ‖q‖) ^ n) *
          ((1 + m⁻¹) ^ (n + k) * schwartzFunctional 0 (n + k) fHat *
            (1 + ‖q‖) ^ (-((n + k : ℕ) : ℝ))) * 16 := by gcongr
    _ = C * ((1 + ‖q‖) ^ (n : ℝ) * (1 + ‖q‖) ^ (-((n + k : ℕ) : ℝ))) := by
        dsimp only [C]; rw [Real.rpow_natCast]; ring
    _ = C * (1 + ‖q‖) ^ (-(k : ℝ)) := by
        rw [← Real.rpow_add (by positivity)]; congr 2; push_cast; ring

private lemma continuous_farSpacetimeIntegrand {d n : ℕ} {m : ℝ} (_hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) :
    Continuous (farSpacetimeIntegrand m f p) := by
  have hfar_cont : Continuous (fun q : SpacetimeVec d n ↦ ((farFactor (‖q.2‖ ^ 2) : ℝ) : ℂ)) := by
    have hc : Continuous farFactor := by
      rw [continuous_iff_continuousAt]; intro u₀
      by_cases h2 : u₀ < 9 / 16
      · have hev : farFactor =ᶠ[𝓝 u₀] fun u ↦ (1 - u)⁻¹ := by
          filter_upwards [Iio_mem_nhds h2] with u (hu : u < 9 / 16)
          rw [farFactor_def]; split_ifs with ha hb
          · rfl
          · rw [abs_lt] at hb; linarith
          · have hsqrt : nearBump (Real.sqrt u) = 0 := nearBump.zero_of_le_dist (by
              rw [Real.dist_eq, le_abs]; right
              have hsq : Real.sqrt u ≤ 3 / 4 :=
                Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
              rw [nearBump_def]; dsimp; linarith)
            simp [hsqrt]
        exact ((continuousAt_const.sub continuousAt_id).inv₀
          (by change 1 - u₀ ≠ 0; linarith)).congr_of_eventuallyEq hev
      push Not at h2
      by_cases h3 : |1 - u₀| < 1 / 16
      · have hev : farFactor =ᶠ[𝓝 u₀] fun _ ↦ (0 : ℝ) := by
          have hopen : IsOpen {u : ℝ | |1 - u| < 1 / 16} :=
            isOpen_lt (continuous_abs.comp (continuous_const.sub continuous_id)) continuous_const
          filter_upwards [hopen.mem_nhds h3] with u hu
          rw [farFactor_def]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [abs_lt.mp hu]),
            ite_eq_left_iff.mpr fun h ↦ absurd hu h]
        exact continuousAt_const.congr_of_eventuallyEq hev
      push Not at h3
      have hev : farFactor =ᶠ[𝓝 u₀] fun u ↦ (1 - nearBump (Real.sqrt u)) / (1 - u) := by
        filter_upwards [Ioi_mem_nhds (by linarith : 1 / 4 < u₀)] with u (hu : 1 / 4 < u)
        rw [farFactor_def]; split_ifs with ha hb
        · linarith
        · have hb1 : nearBump (Real.sqrt u) = 1 := nearBump.one_of_mem_closedBall (by
            rw [abs_lt] at hb
            have hlo : 15 / 16 < Real.sqrt u := by rw [Real.lt_sqrt (by norm_num)]; nlinarith
            have hhi : Real.sqrt u < 17 / 16 := by rw [Real.sqrt_lt' (by norm_num)]; nlinarith
            rw [mem_closedBall, Real.dist_eq, abs_le]
            rw [nearBump_def]; constructor <;> dsimp <;> linarith)
          simp [hb1]
        · rfl
      have hne : 1 - u₀ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at h3; linarith
      exact ((continuousAt_const.sub (nearBump.continuous.continuousAt.comp
          (continuousAt_id.sqrt))).div
        (continuousAt_const.sub continuousAt_id) hne).congr_of_eventuallyEq hev
    fun_prop
  have hcpow_cont : Continuous (fun q : SpacetimeVec d n ↦
      (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1))) := by
    have heq : (fun q : SpacetimeVec d n ↦
        (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1))) =
        fun q : SpacetimeVec d n ↦
          ((((‖q.1‖ ^ 2 + m ^ 2) ^ (((n : ℝ) / 2) - 1) : ℝ) : ℂ)) := by
      ext q
      have hexp : (((n : ℂ) / 2) - 1) = ((((n : ℝ) / 2) - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow (by positivity)]
    rw [heq]
    refine Complex.continuous_ofReal.comp
      (((continuous_norm.comp continuous_fst).pow 2 |>.add continuous_const).rpow_const fun q ↦
        Or.inl (by positivity : 0 < ‖q.1‖ ^ 2 + m ^ 2).ne')
  have hf_cont : Continuous (fun q : SpacetimeVec d n ↦
      paperFourierTransform f (q.1, (Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) • q.2)) := by
    have heq : (fun q : SpacetimeVec d n ↦
        paperFourierTransform f (q.1, (Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) • q.2)) =
        fun q : SpacetimeVec d n ↦
          paperFourierTransformSchwartz f (q.1, (Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) • q.2) := by
      ext q; exact (paperFourierTransformSchwartz_apply f _).symm
    rw [heq]
    exact (paperFourierTransformSchwartz f).continuous.comp
      (continuous_fst.prodMk
        ((((continuous_norm.comp continuous_fst).pow 2 |>.add continuous_const).sqrt).smul
          continuous_snd))
  unfold farSpacetimeIntegrand
  fun_prop

private lemma integrable_farSpacetimeIntegrand {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) :
    Integrable (farSpacetimeIntegrand m f p) volume := by
  set p₀ := Module.finrank ℝ (SpaceVec d) + Module.finrank ℝ (TimeVec n) + 2
  obtain ⟨C, hC0, hC⟩ := norm_farSpacetimeIntegrand_le hm f p p₀
  exact ((integrable_spacetime_weight_ps d n).const_mul C).mono'
    (continuous_farSpacetimeIntegrand hm f p).aestronglyMeasurable (ae_of_all _ hC)

private lemma integrable_farSpacetimeIntegrand_slice {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) (ξ : SpaceVec d) :
    Integrable (fun τ : TimeVec n ↦ farSpacetimeIntegrand m f p (ξ, τ)) volume := by
  set p₀ := Module.finrank ℝ (TimeVec n) + 1
  obtain ⟨C, hC0, hC⟩ := norm_farSpacetimeIntegrand_le hm f p p₀
  refine ((integrable_one_add_norm_rpow_neg (TimeVec n)).const_mul C).mono'
    ((continuous_farSpacetimeIntegrand hm f p).comp (continuous_const.prodMk continuous_id)
      |>.aestronglyMeasurable)
    (ae_of_all _ fun τ ↦ ?_)
  refine (hC (ξ, τ)).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
    inv_le_inv₀ (by positivity) (by positivity), Real.rpow_natCast, Real.rpow_natCast]
  gcongr; exact le_max_right _ _

private lemma far_radial_pointwise_eq {d n : ℕ} {m : ℝ} (_hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n)
    (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1) {ε ρ : ℝ}
    (_hε0 : 0 < ε) (hε1 : ε < 1 / 48) :
    (if 0 < ρ ∧ ε < |1 - ρ| then
        (((1 - ρ : ℝ) : ℂ))⁻¹ * ((1 - nearBump ρ : ℝ) : ℂ) *
          particularIntegrand m f p ξ σ ρ
      else 0) =
      if 0 < ρ then ((ρ ^ (n - 1) : ℝ) : ℂ) * farSpacetimeIntegrand m f p (ξ, ρ • (σ : TimeVec n))
      else 0 := by
  by_cases hρ0 : 0 < ρ
  · simp only [hρ0, true_and, ↓reduceIte]
    by_cases hε : ε < |1 - ρ|
    · simp only [hε, ↓reduceIte]
      have hne1r : (1 : ℝ) - ρ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hε; linarith
      have hne1 : ((1 - ρ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne1r
      have hne_add : ((1 + ρ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have hfar : ((1 - nearBump ρ : ℝ) : ℂ) =
          ((1 - ρ : ℝ) : ℂ) * ((1 + ρ : ℝ) : ℂ) * ((farFactor (ρ ^ 2) : ℝ) : ℂ) := by
        rw [← farFactor_sq_mul hρ0.le, Complex.ofReal_mul]
        push_cast; ring
      rw [particularIntegrand_def]
      dsimp only [farSpacetimeIntegrand]
      rw [hfar, norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_of_mem_sphere, mul_one,
        inner_smul_right, smul_smul]
      have harg : (⟪p.1, ξ⟫_ℝ - ρ * ⟪p.2, (σ : TimeVec n)⟫_ℝ * Real.sqrt (‖ξ‖ ^ 2 + m ^ 2)) =
          (⟪p.1, ξ⟫_ℝ - ⟪p.2, (σ : TimeVec n)⟫_ℝ * ρ * Real.sqrt (‖ξ‖ ^ 2 + m ^ 2)) := by ring
      rw [harg]
      field_simp [hne1, hne_add]
    · simp only [hε, ↓reduceIte]
      have hab : |1 - ρ| ≤ ε := le_of_not_gt hε
      rcases abs_le.mp hab with ⟨hlo, hhi⟩
      have hfar0 : farFactor (‖ρ • (σ : TimeVec n)‖ ^ 2) = 0 := by
        rw [norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_of_mem_sphere, mul_one]
        rw [farFactor_def]
        have h1 : ¬(ρ ^ 2 < 1 / 4) := by push Not; nlinarith
        have h2 : |1 - ρ ^ 2| < 1 / 16 := by
          have h1p : |1 + ρ| ≤ 3 := by rw [abs_le]; constructor <;> linarith
          calc |1 - ρ ^ 2| = |1 - ρ| * |1 + ρ| := by
                rw [← abs_mul]; congr 1; ring
            _ ≤ ε * 3 := mul_le_mul hab h1p (abs_nonneg _) (by linarith)
            _ < 1 / 16 := by linarith
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      dsimp only [farSpacetimeIntegrand]
      rw [hfar0]
      simp
  · simp [hρ0]

private lemma integrable_radial_slice {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n)
    (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1) :
    Integrable
      (fun ρ : ℝ ↦ if 0 < ρ then ((ρ ^ (n - 1) : ℝ) : ℂ) *
        farSpacetimeIntegrand m f p (ξ, ρ • (σ : TimeVec n)) else 0) volume := by
  obtain ⟨C, hC0, hC⟩ := norm_farSpacetimeIntegrand_le hm f p (n + 1)
  refine ((integrable_one_add_norm_rpow_neg ℝ).const_mul C).mono' ?_ (ae_of_all _ fun ρ ↦ ?_)
  · have heq : (fun ρ : ℝ ↦ if 0 < ρ then ((ρ ^ (n - 1) : ℝ) : ℂ) *
        farSpacetimeIntegrand m f p (ξ, ρ • (σ : TimeVec n)) else 0) =
        (Ioi (0 : ℝ)).indicator (fun ρ : ℝ ↦ ((ρ ^ (n - 1) : ℝ) : ℂ) *
          farSpacetimeIntegrand m f p (ξ, ρ • (σ : TimeVec n))) := by
      ext ρ; by_cases hρ : 0 < ρ <;> simp [hρ]
    rw [heq]
    have hcont : Continuous (fun ρ : ℝ ↦ ((ρ ^ (n - 1) : ℝ) : ℂ) *
        farSpacetimeIntegrand m f p (ξ, ρ • (σ : TimeVec n))) :=
      (Complex.continuous_ofReal.comp (continuous_id.pow _)).mul
        ((continuous_farSpacetimeIntegrand hm f p).comp
          (continuous_const.prodMk (continuous_id.smul continuous_const)))
    exact hcont.aestronglyMeasurable.indicator measurableSet_Ioi
  · by_cases hρ : 0 < ρ
    · simp only [hρ, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hρ.le _)]
      have hnorm : ρ ≤ ‖(ξ, ρ • (σ : TimeVec n))‖ := by
        calc ρ = ‖ρ • (σ : TimeVec n)‖ := by
              rw [norm_smul, Real.norm_of_nonneg hρ.le, norm_eq_of_mem_sphere, mul_one]
          _ ≤ ‖(ξ, ρ • (σ : TimeVec n))‖ := le_max_right _ _
      have habs : ‖ρ‖ = ρ := by rw [Real.norm_eq_abs, abs_of_pos hρ]
      have hpow1 : ρ ^ (n - 1) ≤ (1 + ρ) ^ (n - 1) := pow_le_pow_left₀ hρ.le (by linarith) _
      have hfin : ((Module.finrank ℝ ℝ + 1 : ℕ) : ℝ) = (2 : ℝ) := by simp
      rw [habs, hfin]
      have hrpow_le : (1 + ‖(ξ, ρ • (σ : TimeVec n))‖) ^ (-((n + 1 : ℕ) : ℝ)) ≤
          (1 + ρ) ^ (-((n + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by push_cast; linarith)
      calc ρ ^ (n - 1) * ‖farSpacetimeIntegrand m f p (ξ, ρ • (σ : TimeVec n))‖
          ≤ (1 + ρ) ^ (n - 1) * (C * (1 + ‖(ξ, ρ • (σ : TimeVec n))‖) ^ (-((n + 1 : ℕ) : ℝ))) := by
            gcongr; exact hC _
        _ ≤ (1 + ρ) ^ (n - 1) * (C * (1 + ρ) ^ (-((n + 1 : ℕ) : ℝ))) := by
            gcongr
        _ = C * ((1 + ρ) ^ ((n - 1 : ℕ) : ℝ) * (1 + ρ) ^ (-((n + 1 : ℕ) : ℝ))) := by
            rw [Real.rpow_natCast]; ring
        _ ≤ C * (1 + ρ) ^ (-2 : ℝ) := by
            rw [← Real.rpow_add (by positivity)]
            gcongr
            · linarith
            · rw [Nat.cast_sub hn]; push_cast; linarith
    · simp only [hρ, ↓reduceIte, norm_zero]; positivity

private lemma integrable_and_integral_far_triple {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) :
    Integrable
      (fun q : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ ↦
        if 0 < q.2 then
          ((q.2 ^ (n - 1) : ℝ) : ℂ) *
            farSpacetimeIntegrand m f p (q.1.1, q.2 • (q.1.2 : TimeVec n))
        else 0)
      (((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume) ∧
    (∫ q : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ,
      (if 0 < q.2 then
        ((q.2 ^ (n - 1) : ℝ) : ℂ) *
          farSpacetimeIntegrand m f p (q.1.1, q.2 • (q.1.2 : TimeVec n))
      else 0)
      ∂(((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume)) =
    particularFar m f p := by
  have : Nontrivial (TimeVec n) :=
    Module.nontrivial_of_finrank_pos (by simp; omega : 0 < Module.finrank ℝ (TimeVec n))
  let Φ : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ → ℂ := fun q ↦
    if 0 < q.2 then
      ((q.2 ^ (n - 1) : ℝ) : ℂ) *
        farSpacetimeIntegrand m f p (q.1.1, q.2 • (q.1.2 : TimeVec n))
    else 0
  have hΦ_meas : AEStronglyMeasurable Φ
      (((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume) := by
    have heq : Φ =
        ({q : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ | 0 < q.2}).indicator
          (fun q ↦ ((q.2 ^ (n - 1) : ℝ) : ℂ) *
            farSpacetimeIntegrand m f p (q.1.1, q.2 • (q.1.2 : TimeVec n))) := by
      ext q; by_cases hq : 0 < q.2 <;> simp [Φ, hq]
    rw [heq]
    have hcont : Continuous (fun q : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ ↦
        ((q.2 ^ (n - 1) : ℝ) : ℂ) *
          farSpacetimeIntegrand m f p (q.1.1, q.2 • (q.1.2 : TimeVec n))) :=
      (Complex.continuous_ofReal.comp (continuous_snd.pow _)).mul
        ((continuous_farSpacetimeIntegrand hm f p).comp
          ((continuous_fst.comp continuous_fst).prodMk
            (continuous_snd.smul
              (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))))
    exact hcont.aestronglyMeasurable.indicator
      (isOpen_lt continuous_const continuous_snd).measurableSet
  have hnorm_slice : ∀ (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1),
      (∫ ρ : ℝ, ‖Φ ((ξ, σ), ρ)‖) =
        ∫ ρ in Ioi (0 : ℝ),
          ρ ^ (n - 1) * ‖farSpacetimeIntegrand m f p (ξ, ρ • (σ : TimeVec n))‖ := by
    intro ξ σ
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun ρ ↦ ?_)
    by_cases hρ : 0 < ρ
    · simp [Φ, hρ, Complex.norm_real, abs_of_pos hρ]
    · simp [Φ, hρ]
  have hsph_norm : ∀ ξ : SpaceVec d,
      Integrable (fun σ : sphere (0 : TimeVec n) 1 ↦ ∫ ρ : ℝ, ‖Φ ((ξ, σ), ρ)‖)
        (unitSphereMeasure n) ∧
      (∫ σ : sphere (0 : TimeVec n) 1, (∫ ρ : ℝ, ‖Φ ((ξ, σ), ρ)‖) ∂(unitSphereMeasure n)) =
        ∫ τ : TimeVec n, ‖farSpacetimeIntegrand m f p (ξ, τ)‖ := by
    intro ξ
    let g : TimeVec n → ℝ := fun τ ↦ ‖farSpacetimeIntegrand m f p (ξ, τ)‖
    have hg_cont : Continuous g :=
      ((continuous_farSpacetimeIntegrand hm f p).comp (continuous_const.prodMk continuous_id)).norm
    have hpol := TauCeti.integral_eq_integral_toSphere_integral_Ioi g
      (integrable_farSpacetimeIntegrand_slice hm f p ξ).norm
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at hpol
    rw [← unitSphereMeasure_def] at hpol
    obtain ⟨C, hC0, hC⟩ := norm_farSpacetimeIntegrand_le hm f p (n + 1)
    have hg_bound : ∀ (σ : sphere (0 : TimeVec n) 1) {ρ : ℝ}, 0 < ρ →
        ρ ^ (n - 1) * g (ρ • (σ : TimeVec n)) ≤ C * (1 + ρ) ^ (-2 : ℝ) := by
      intro σ ρ hρ
      have hnorm : ρ ≤ ‖(ξ, ρ • (σ : TimeVec n))‖ := by
        calc ρ = ‖ρ • (σ : TimeVec n)‖ := by
              rw [norm_smul, Real.norm_of_nonneg hρ.le, norm_eq_of_mem_sphere, mul_one]
          _ ≤ ‖(ξ, ρ • (σ : TimeVec n))‖ := le_max_right _ _
      have hpow1 : ρ ^ (n - 1) ≤ (1 + ρ) ^ (n - 1) := pow_le_pow_left₀ hρ.le (by linarith) _
      have hrpow_le : (1 + ‖(ξ, ρ • (σ : TimeVec n))‖) ^ (-((n + 1 : ℕ) : ℝ)) ≤
          (1 + ρ) ^ (-((n + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by push_cast; linarith)
      calc ρ ^ (n - 1) * g (ρ • (σ : TimeVec n))
          ≤ (1 + ρ) ^ (n - 1) * (C * (1 + ‖(ξ, ρ • (σ : TimeVec n))‖) ^ (-((n + 1 : ℕ) : ℝ))) := by
            gcongr; exact hC _
        _ ≤ (1 + ρ) ^ (n - 1) * (C * (1 + ρ) ^ (-((n + 1 : ℕ) : ℝ))) := by
            gcongr
        _ = C * ((1 + ρ) ^ ((n - 1 : ℕ) : ℝ) * (1 + ρ) ^ (-((n + 1 : ℕ) : ℝ))) := by
            rw [Real.rpow_natCast]; ring
        _ ≤ C * (1 + ρ) ^ (-2 : ℝ) := by
            rw [← Real.rpow_add (by positivity)]
            gcongr
            · linarith
            · rw [Nat.cast_sub hn]; push_cast; linarith
    have hcont_σ : Continuous (fun σ : sphere (0 : TimeVec n) 1 ↦
        ∫ ρ in Ioi (0 : ℝ), ρ ^ (n - 1) * g (ρ • (σ : TimeVec n))) := by
      refine continuous_of_dominated
        (bound := fun ρ : ℝ ↦ C * (1 + ‖ρ‖) ^ (-2 : ℝ))
        (fun σ ↦ ((continuous_id.pow _).mul
          (hg_cont.comp (continuous_id.smul continuous_const))).aestronglyMeasurable)
        (fun σ ↦ ?_)
        ((((integrable_one_add_norm_rpow_neg ℝ).const_mul C).integrableOn
          (s := Ioi (0 : ℝ))).congr_fun (fun ρ _ ↦ by simp) measurableSet_Ioi)
        (ae_of_all _ fun ρ ↦ continuous_const.mul
          (hg_cont.comp ((continuous_const_smul ρ).comp continuous_subtype_val)))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ (hρ : 0 < ρ)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_pos hρ]
      exact hg_bound σ hρ
    have hcont_σ' : Continuous (fun σ : sphere (0 : TimeVec n) 1 ↦ ∫ ρ : ℝ, ‖Φ ((ξ, σ), ρ)‖) := by
      simp_rw [hnorm_slice]; exact hcont_σ
    refine ⟨hcont_σ'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
    simp_rw [hnorm_slice]; exact hpol.symm
  have hint_pair : Integrable (fun w : SpaceVec d × sphere (0 : TimeVec n) 1 ↦ ∫ ρ : ℝ, ‖Φ (w, ρ)‖)
      ((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)) := by
    rw [integrable_prod_iff]
    · refine ⟨ae_of_all _ fun ξ ↦ (hsph_norm ξ).1, ?_⟩
      have heq : (fun ξ : SpaceVec d ↦ ∫ σ : sphere (0 : TimeVec n) 1,
          ‖∫ ρ : ℝ, ‖Φ ((ξ, σ), ρ)‖‖ ∂(unitSphereMeasure n)) =
          fun ξ : SpaceVec d ↦ ∫ τ : TimeVec n, ‖farSpacetimeIntegrand m f p (ξ, τ)‖ := by
        ext ξ
        have hnn : ∀ σ : sphere (0 : TimeVec n) 1, ‖∫ ρ : ℝ, ‖Φ ((ξ, σ), ρ)‖‖ =
            ∫ ρ : ℝ, ‖Φ ((ξ, σ), ρ)‖ := fun σ ↦
          Real.norm_of_nonneg (integral_nonneg fun ρ ↦ norm_nonneg _)
        simp_rw [hnn]; exact (hsph_norm ξ).2
      rw [heq]
      exact (integrable_farSpacetimeIntegrand hm f p).norm.integral_prod_left
    · exact hΦ_meas.norm.integral_prod_right'
  have hint_Φ : Integrable Φ
      (((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume) := by
    rw [integrable_prod_iff hΦ_meas]
    exact ⟨ae_of_all _ fun w ↦ integrable_radial_slice hn hm f p w.1 w.2, hint_pair⟩
  refine ⟨hint_Φ, ?_⟩
  rw [integral_prod _ hint_Φ]
  have hinner_eq : ∀ (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1),
      (∫ ρ : ℝ, Φ ((ξ, σ), ρ)) =
        ∫ ρ in Ioi (0 : ℝ), ((ρ ^ (n - 1) : ℝ) : ℂ) *
          farSpacetimeIntegrand m f p (ξ, ρ • (σ : TimeVec n)) := by
    intro ξ σ
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun ρ ↦ ?_)
    by_cases hρ : 0 < ρ <;> simp [Φ, hρ]
  have hint_outer : Integrable
      (fun w : SpaceVec d × sphere (0 : TimeVec n) 1 ↦ ∫ ρ : ℝ, Φ (w, ρ))
      ((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)) := hint_Φ.integral_prod_left
  rw [integral_prod _ hint_outer]
  have hξ_eq : ∀ ξ : SpaceVec d,
      (∫ σ : sphere (0 : TimeVec n) 1, (∫ ρ : ℝ, Φ ((ξ, σ), ρ)) ∂(unitSphereMeasure n)) =
        ∫ τ : TimeVec n, farSpacetimeIntegrand m f p (ξ, τ) := by
    intro ξ
    simp_rw [hinner_eq]
    have hpol := TauCeti.integral_eq_integral_toSphere_integral_Ioi
      (fun τ : TimeVec n ↦ farSpacetimeIntegrand m f p (ξ, τ))
      (integrable_farSpacetimeIntegrand_slice hm f p ξ)
    simp only [finrank_euclideanSpace, Fintype.card_fin, Complex.real_smul] at hpol
    rw [← unitSphereMeasure_def] at hpol
    exact hpol.symm
  simp_rw [hξ_eq]
  rw [← integral_prod _ (integrable_farSpacetimeIntegrand hm f p)]
  rfl

private lemma near_radial_pointwise_eq {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n)
    (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1) {ε y : ℝ}
    (_hε0 : 0 < ε) (_hε1 : ε < 1 / 48) :
    (if 0 < 1 - y ∧ ε < |1 - (1 - y)| then
        (((1 - (1 - y) : ℝ) : ℂ))⁻¹ * ((nearBump (1 - y) : ℝ) : ℂ) *
          particularIntegrand m f p ξ σ (1 - y)
      else 0) =
      if ε < |y| then ((y : ℂ))⁻¹ * nearKernelSchwartz hm f p σ (ξ, y) else 0 := by
  have hy_sub : 1 - (1 - y) = y := by ring
  rw [hy_sub]
  by_cases hε : ε < |y|
  · simp only [hε, ↓reduceIte]
    by_cases hy1 : y < 1
    · have hpos : 0 < 1 - y := by linarith
      simp only [hpos, and_self, ↓reduceIte]
      by_cases hy_small : |y| < 1 / 8
      · have hrb : radialBridge y = 1 - y :=
          radialBridge_eq_one_sub_of_abs_le (by linarith)
        have hnf : nearFactor y = nearBump (1 - y) / (2 - y) :=
          nearFactor_eq_of_lt_one hy1
        have hy_lt : y < 1 / 8 := (abs_lt.mp hy_small).2
        have hne2 : ((2 - y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        rw [nearKernelSchwartz_apply_explicit hm, nearPhaseForm_apply, hrb, hnf]
        rw [particularIntegrand_def, energyFactor_def]
        push_cast
        have h1p : (1 : ℂ) + ((1 : ℂ) - (y : ℂ)) = (2 : ℂ) - (y : ℂ) := by ring
        have hne2c : (2 : ℂ) - (y : ℂ) ≠ 0 := by exact_mod_cast hne2
        rw [h1p]
        field_simp [hne2c]
      · push Not at hy_small
        have hb0 : nearBump (1 - y) = 0 := nearBump.zero_of_le_dist (by
          rw [Real.dist_eq, show 1 - y - 1 = -y by ring, abs_neg]; exact hy_small)
        have hnf0 : nearFactor y = 0 := nearFactor_eq_zero_of_abs_ge hy_small
        rw [nearKernelSchwartz_apply_explicit hm, hb0, hnf0]
        simp
    · push Not at hy1
      have hpos : ¬(0 < 1 - y) := by linarith
      simp only [hpos, false_and, ↓reduceIte]
      have habs : 1 / 8 ≤ |y| := by
        rw [abs_of_pos (by linarith)]; linarith
      have hnf0 : nearFactor y = 0 := nearFactor_eq_zero_of_abs_ge habs
      rw [nearKernelSchwartz_apply_explicit hm, hnf0]
      simp
  · simp [hε]

private lemma integrable_and_integral_near_triple {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 48) :
    Integrable
      (fun q : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ ↦
        if 0 < q.2 ∧ ε < |1 - q.2| then
          (((1 - q.2 : ℝ) : ℂ))⁻¹ * ((nearBump q.2 : ℝ) : ℂ) *
            particularIntegrand m f p q.1.1 q.1.2 q.2
        else 0)
      (((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume) ∧
    (∫ q : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ,
      (if 0 < q.2 ∧ ε < |1 - q.2| then
        (((1 - q.2 : ℝ) : ℂ))⁻¹ * ((nearBump q.2 : ℝ) : ℂ) *
          particularIntegrand m f p q.1.1 q.1.2 q.2
      else 0)
      ∂(((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume)) =
    ∫ σ : sphere (0 : TimeVec n) 1,
      pvTruncated (nearKernelSchwartz hm f p σ) ε ∂(unitSphereMeasure n) := by
  let Ψ : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ → ℂ := fun q ↦
    if 0 < q.2 ∧ ε < |1 - q.2| then
      (((1 - q.2 : ℝ) : ℂ))⁻¹ * ((nearBump q.2 : ℝ) : ℂ) *
        particularIntegrand m f p q.1.1 q.1.2 q.2
    else 0
  let Ψ_y : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ → ℂ := fun q ↦
    if ε < |q.2| then ((q.2 : ℂ))⁻¹ * nearKernelSchwartz hm f p q.1.2 (q.1.1, q.2) else 0
  have hΨ_rel : ∀ w y, Ψ (w, y) = Ψ_y (w, 1 - y) := fun w y ↦ by
    dsimp only [Ψ, Ψ_y]
    have h1 : 1 - (1 - y) = y := by ring
    simpa [h1] using near_radial_pointwise_eq hm f p w.1 w.2 hε0 hε1 (y := 1 - y)
  obtain ⟨C₀, _, hC₀⟩ := schwartzFunctional_nearKernelDeriv_le hm f 0 (d + 3)
  have hsf_unif : ∀ (σ : sphere (0 : TimeVec n) 1) (w : SpaceVec d × ℝ),
      ‖nearKernelSchwartz hm f p σ w‖ ≤
        (C₀ * (1 + ‖p‖)) * (1 + ‖w‖) ^ (-((d + 3 : ℕ) : ℝ)) := by
    intro σ w
    have h1 := hC₀ p Fin.elim0 σ
    simp only [Fin.prod_univ_zero, mul_one] at h1
    have h0 : nearKernelDerivSchwartz hm f σ 0 p Fin.elim0 = nearKernelSchwartz hm f p σ := by
      ext x; rw [← iteratedFDeriv_nearKernelSchwartz hm]; simp
    rw [h0] at h1
    have hsf_le : schwartzFunctional 0 (d + 3) (nearKernelSchwartz hm f p σ) ≤ C₀ * (1 + ‖p‖) := by
      refine (ciSup_le fun j ↦ ciSup_le fun x ↦ ?_).trans h1
      exact norm_iteratedFDeriv_le_schwartzFunctional _ (by omega) (d + 3) x
    rw [mul_comm, Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀' (by positivity),
      Real.rpow_natCast]
    exact (norm_apply_le_schwartzFunctional _ 0 (d + 3) w).trans (by gcongr)
  have hΨ_y_meas : AEStronglyMeasurable Ψ_y
      (((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume) := by
    have heq : Ψ_y =
        ({q : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ | ε < |q.2|}).indicator
          (fun q ↦ ((q.2 : ℂ))⁻¹ * nearKernelSchwartz hm f p q.1.2 (q.1.1, q.2)) := by
      ext q; by_cases hq : ε < |q.2| <;> simp [Ψ_y, hq]
    rw [heq]
    refine (((Complex.continuous_ofReal.comp
        continuous_snd).measurable.inv.aestronglyMeasurable).mul
      ?_).indicator (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet
    have hcont := (continuous_nearKernel_sphere hm f p).comp
      ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    exact hcont.aestronglyMeasurable
  have hint_Ψ_y : Integrable Ψ_y
      (((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume) := by
    let dom : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ → ℝ := fun q ↦
      (ε⁻¹ * (C₀ * (1 + ‖p‖))) *
        ((1 + ‖q.1.1‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) *
          (1 + ‖q.2‖) ^ (-2 : ℝ))
    have h1d : Integrable (fun y : ℝ ↦ (1 + ‖y‖) ^ (-2 : ℝ)) volume := by
      simpa using integrable_one_add_norm_rpow_neg ℝ
    have hdom_int : Integrable dom
        (((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume) :=
      ((((integrable_one_add_norm_rpow_neg (SpaceVec d)).mul_prod
        (integrable_const (1 : ℝ) (μ := unitSphereMeasure n))).mul_prod h1d).const_mul
          (ε⁻¹ * (C₀ * (1 + ‖p‖)))).congr
        (ae_of_all _ fun q ↦ by
          simp only [dom, finrank_euclideanSpace, Fintype.card_fin, mul_one])
    refine hdom_int.mono' hΨ_y_meas (ae_of_all _ fun q ↦ ?_)
    by_cases hq : ε < |q.2|
    · simp only [Ψ_y, hq, ↓reduceIte, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hinv : |q.2|⁻¹ ≤ ε⁻¹ := inv_anti₀ hε0 hq.le
      have h1 := hsf_unif q.1.2 (q.1.1, q.2)
      have hprod : (1 + ‖q.1.1‖) ^ (Module.finrank ℝ (SpaceVec d) + 1) * (1 + ‖q.2‖) ^ 2 ≤
          (1 + ‖(q.1.1, q.2)‖) ^ (d + 3) := by
        have ha : 1 + ‖q.1.1‖ ≤ 1 + ‖(q.1.1, q.2)‖ := by gcongr; exact le_max_left _ _
        have hb : 1 + ‖q.2‖ ≤ 1 + ‖(q.1.1, q.2)‖ := by gcongr; exact le_max_right _ _
        calc (1 + ‖q.1.1‖) ^ (Module.finrank ℝ (SpaceVec d) + 1) * (1 + ‖q.2‖) ^ 2
            ≤ (1 + ‖(q.1.1, q.2)‖) ^ (Module.finrank ℝ (SpaceVec d) + 1) *
                (1 + ‖(q.1.1, q.2)‖) ^ 2 := by gcongr
          _ = (1 + ‖(q.1.1, q.2)‖) ^ (d + 3) := by rw [← pow_add]; congr 1; simp
      have hrpow : (1 + ‖(q.1.1, q.2)‖) ^ (-((d + 3 : ℕ) : ℝ)) ≤
          (1 + ‖q.1.1‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) *
            (1 + ‖q.2‖) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
          Real.rpow_neg (by positivity), ← mul_inv, inv_le_inv₀ (by positivity) (by positivity),
          Real.rpow_natCast, Real.rpow_natCast, Real.rpow_two]
        exact hprod
      dsimp only [dom]
      calc |q.2|⁻¹ * ‖nearKernelSchwartz hm f p q.1.2 (q.1.1, q.2)‖
          ≤ ε⁻¹ * (C₀ * (1 + ‖p‖) * (1 + ‖(q.1.1, q.2)‖) ^ (-((d + 3 : ℕ) : ℝ))) := by gcongr
        _ ≤ ε⁻¹ * (C₀ * (1 + ‖p‖) *
              ((1 + ‖q.1.1‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) *
                (1 + ‖q.2‖) ^ (-2 : ℝ))) := by gcongr
        _ = ε⁻¹ * (C₀ * (1 + ‖p‖)) *
              ((1 + ‖q.1.1‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) *
                (1 + ‖q.2‖) ^ (-2 : ℝ)) := by ring
    · simp only [Ψ_y, hq, ↓reduceIte, norm_zero]; positivity
  have hmp : MeasurePreserving
      (fun q : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ ↦ (q.1, 1 - q.2))
      (((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume)
      (((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume) :=
    (MeasurePreserving.id _).prod (Measure.measurePreserving_sub_left volume (1 : ℝ))
  have hemb : MeasurableEmbedding
      (fun q : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ ↦ (q.1, 1 - q.2)) :=
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.subLeft 1)).measurableEmbedding
  have hint_Ψ : Integrable Ψ
      (((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume) := by
    have heq : Ψ = Ψ_y ∘ fun q : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ ↦ (q.1, 1 - q.2) := by
      ext ⟨w, y⟩; exact hΨ_rel w y
    rw [heq]
    exact (hmp.integrable_comp_emb hemb).mpr hint_Ψ_y
  refine ⟨hint_Ψ, ?_⟩
  have heq_int :
      (∫ q, Ψ q ∂(((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume)) =
      ∫ q, Ψ_y q ∂(((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)).prod volume) := by
    have heq : Ψ = Ψ_y ∘ fun q : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ ↦ (q.1, 1 - q.2) := by
      ext ⟨w, y⟩; exact hΨ_rel w y
    rw [heq]
    exact hmp.integral_comp hemb Ψ_y
  rw [heq_int]
  have hint_outer : Integrable
      (fun w : SpaceVec d × sphere (0 : TimeVec n) 1 ↦ ∫ y : ℝ, Ψ_y (w, y))
      ((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)) := hint_Ψ_y.integral_prod_left
  rw [integral_prod _ hint_Ψ_y, integral_prod_symm _ hint_outer]
  refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
  have hslice_int : Integrable (fun p' : SpaceVec d × ℝ ↦ Ψ_y ((p'.1, σ), p'.2))
      ((volume : Measure (SpaceVec d)).prod volume) := by
    have heq : (fun p' : SpaceVec d × ℝ ↦ Ψ_y ((p'.1, σ), p'.2)) =
        {p' : SpaceVec d × ℝ | ε < |p'.2|}.indicator
          (fun p' : SpaceVec d × ℝ ↦ ((p'.2 : ℂ))⁻¹ * nearKernelSchwartz hm f p σ p') := by
      ext p'; by_cases hp' : ε < |p'.2| <;> simp [Ψ_y, hp']
    rw [heq]
    refine (integrable_indicator_iff
      (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet).mpr ?_
    refine (schwartz_integrable_prod (nearKernelSchwartz hm f p σ)).integrableOn.bdd_mul
      (c := ε⁻¹) (Complex.continuous_ofReal.comp continuous_snd).measurable.inv.aestronglyMeasurable
      ?_
    filter_upwards [ae_restrict_mem
      (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet] with p' hp'
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]; exact inv_anti₀ hε0 hp'.le
  have hprod_eq : (∫ x : SpaceVec d, ∫ y : ℝ, Ψ_y ((x, σ), y)) =
      ∫ p' : SpaceVec d × ℝ, Ψ_y ((p'.1, σ), p'.2) ∂(volume.prod volume) :=
    (integral_prod (fun p' : SpaceVec d × ℝ ↦ Ψ_y ((p'.1, σ), p'.2)) hslice_int).symm
  dsimp only
  rw [hprod_eq]
  have hind_eq : (fun p' : SpaceVec d × ℝ ↦ Ψ_y ((p'.1, σ), p'.2)) =
      {q : SpaceVec d × ℝ | ε < |q.2|}.indicator
        (fun q : SpaceVec d × ℝ ↦ ((q.2 : ℂ))⁻¹ * nearKernelSchwartz hm f p σ q) := by
    ext p'; by_cases hp' : ε < |p'.2| <;> simp [Ψ_y, hp']
  rw [hind_eq, ← Measure.volume_eq_prod]
  rw [pvTruncated_def]
  exact integral_indicator
    (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet

private lemma continuous_schwartz_family_apply_snd {d n : ℕ}
    (G : sphere (0 : TimeVec n) 1 → 𝓢(SpaceVec d × ℝ, ℂ))
    (hG : Continuous (fun q : sphere (0 : TimeVec n) 1 × (SpaceVec d × ℝ) ↦ G q.1 q.2))
    (w : SpaceVec d × ℝ) :
    Continuous (fun σ : sphere (0 : TimeVec n) 1 ↦ G σ w) :=
  hG.comp (Continuous.prodMk continuous_id continuous_const)

private lemma tendsto_particularNear_trunc {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) :
    Tendsto
      (fun ε : ℝ ↦ ∫ σ : sphere (0 : TimeVec n) 1,
        pvTruncated (nearKernelSchwartz hm f p σ) ε ∂(unitSphereMeasure n))
      (𝓝[>] (0 : ℝ)) (𝓝 (particularNear hm f p)) := by
  let G : sphere (0 : TimeVec n) 1 → 𝓢(SpaceVec d × ℝ, ℂ) := nearKernelSchwartz hm f p
  have hpart : particularNear hm f p =
      ∫ σ : sphere (0 : TimeVec n) 1, pvIntegral (G σ) ∂(unitSphereMeasure n) := rfl
  change Tendsto
    (fun ε : ℝ ↦ ∫ σ : sphere (0 : TimeVec n) 1, pvTruncated (G σ) ε ∂(unitSphereMeasure n))
    (𝓝[>] (0 : ℝ)) (𝓝 (particularNear hm f p))
  rw [hpart]
  obtain ⟨C₀, _, hC₀⟩ := schwartzFunctional_nearKernelDeriv_le hm f 0 (d + 3)
  have hsf_unif : ∀ σ : sphere (0 : TimeVec n) 1,
      schwartzFunctional 1 (d + 3) (G σ) ≤ C₀ * (1 + ‖p‖) := by
    intro σ
    have h1 := hC₀ p Fin.elim0 σ
    simp only [Fin.prod_univ_zero, mul_one] at h1
    have h0 : nearKernelDerivSchwartz hm f σ 0 p Fin.elim0 = G σ := by
      ext x; rw [← iteratedFDeriv_nearKernelSchwartz hm]; simp [G]
    rwa [h0] at h1
  have hcont_trunc : ∀ {ε : ℝ}, 0 < ε →
      Continuous (fun σ : sphere (0 : TimeVec n) 1 ↦ pvTruncated (G σ) ε) := by
    intro ε hε
    let dom : SpaceVec d × ℝ → ℝ := fun w ↦
      (ε⁻¹ * (C₀ * (1 + ‖p‖))) *
        ((1 + ‖w.1‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) *
          (1 + ‖w.2‖) ^ (-2 : ℝ))
    have h1d : Integrable (fun y : ℝ ↦ (1 + ‖y‖) ^ (-2 : ℝ)) volume := by
      simpa using integrable_one_add_norm_rpow_neg ℝ
    have hdom_int : Integrable dom volume := by
      dsimp only [dom]
      exact (((integrable_one_add_norm_rpow_neg (SpaceVec d)).mul_prod h1d).const_mul _)
    have hmeas_set : MeasurableSet {w : SpaceVec d × ℝ | ε < |w.2|} :=
      (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet
    have heq : (fun σ : sphere (0 : TimeVec n) 1 ↦ pvTruncated (G σ) ε) =
        fun σ : sphere (0 : TimeVec n) 1 ↦
          ∫ w : SpaceVec d × ℝ,
            {q : SpaceVec d × ℝ | ε < |q.2|}.indicator
              (fun q : SpaceVec d × ℝ ↦ ((q.2 : ℂ))⁻¹ * G σ q) w := by
      ext σ; rw [pvTruncated_def, integral_indicator hmeas_set]
    rw [heq]
    refine continuous_of_dominated (bound := dom)
      (fun σ ↦ (((Complex.continuous_ofReal.comp
        continuous_snd).measurable.inv.aestronglyMeasurable).mul
        (G σ).continuous.aestronglyMeasurable).indicator hmeas_set)
      (fun σ ↦ ae_of_all _ fun w ↦ ?_)
      hdom_int
      (ae_of_all _ fun w ↦ ?_)
    · by_cases hw : ε < |w.2|
      · simp only [mem_ofPred_eq, hw, indicator_of_mem, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_eq_abs]
        have hinv : |w.2|⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hw.le
        have h1 := hsf_unif σ
        have hsf0 : schwartzFunctional 0 (d + 3) (G σ) ≤ C₀ * (1 + ‖p‖) :=
          (ciSup_le fun j ↦ ciSup_le fun x ↦
            norm_iteratedFDeriv_le_schwartzFunctional _ (by omega) (d + 3) x).trans h1
        have hnk : ‖G σ w‖ ≤ (C₀ * (1 + ‖p‖)) * (1 + ‖w‖) ^ (-((d + 3 : ℕ) : ℝ)) := by
          rw [mul_comm, Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀' (by positivity),
            Real.rpow_natCast]
          exact (norm_apply_le_schwartzFunctional _ 0 (d + 3) w).trans (by gcongr)
        have hprod : (1 + ‖w.1‖) ^ (Module.finrank ℝ (SpaceVec d) + 1) * (1 + ‖w.2‖) ^ 2 ≤
            (1 + ‖w‖) ^ (d + 3) := by
          have ha : 1 + ‖w.1‖ ≤ 1 + ‖w‖ := by gcongr; exact le_max_left _ _
          have hb : 1 + ‖w.2‖ ≤ 1 + ‖w‖ := by gcongr; exact le_max_right _ _
          calc (1 + ‖w.1‖) ^ (Module.finrank ℝ (SpaceVec d) + 1) * (1 + ‖w.2‖) ^ 2
              ≤ (1 + ‖w‖) ^ (Module.finrank ℝ (SpaceVec d) + 1) * (1 + ‖w‖) ^ 2 := by gcongr
            _ = (1 + ‖w‖) ^ (d + 3) := by rw [← pow_add]; congr 1; simp
        have hrpow : (1 + ‖w‖) ^ (-((d + 3 : ℕ) : ℝ)) ≤
            (1 + ‖w.1‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) *
              (1 + ‖w.2‖) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
            Real.rpow_neg (by positivity), ← mul_inv, inv_le_inv₀ (by positivity) (by positivity),
            Real.rpow_natCast, Real.rpow_natCast, Real.rpow_two]
          exact hprod
        dsimp only [dom]
        calc |w.2|⁻¹ * ‖G σ w‖
            ≤ ε⁻¹ * (C₀ * (1 + ‖p‖) * (1 + ‖w‖) ^ (-((d + 3 : ℕ) : ℝ))) := by gcongr
          _ ≤ ε⁻¹ * (C₀ * (1 + ‖p‖) *
                ((1 + ‖w.1‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) *
                  (1 + ‖w.2‖) ^ (-2 : ℝ))) := by gcongr
          _ = ε⁻¹ * (C₀ * (1 + ‖p‖)) *
                ((1 + ‖w.1‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) *
                  (1 + ‖w.2‖) ^ (-2 : ℝ)) := by ring
      · simp only [mem_ofPred_eq, hw, not_false_eq_true, indicator_of_notMem, norm_zero]
        positivity
    · by_cases hw : ε < |w.2|
      · simp only [mem_ofPred_eq, hw, indicator_of_mem]
        exact continuous_const.mul
          (continuous_schwartz_family_apply_snd G (continuous_nearKernel_sphere hm f p) w)
      · simp only [mem_ofPred_eq, hw, not_false_eq_true, indicator_of_notMem]
        exact continuous_const
  let C_pv : ℝ := (2 * ∫ x' : SpaceVec d,
      (1 + ‖x'‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ))) +
    (∫ x' : SpaceVec d, (1 + ‖x'‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ))) *
      (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))
  have hC_pv_nn : 0 ≤ C_pv := by
    dsimp only [C_pv]
    have hi1 : 0 ≤ ∫ x' : SpaceVec d,
        (1 + ‖x'‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ)) :=
      integral_nonneg fun _ ↦ by positivity
    have hi2 : 0 ≤ ∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ) := integral_nonneg fun _ ↦ by positivity
    positivity
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun (ε : ℝ) (σ : sphere (0 : TimeVec n) 1) ↦ pvTruncated (G σ) ε)
    (f := fun σ : sphere (0 : TimeVec n) 1 ↦ pvIntegral (G σ))
    (l := 𝓝[>] (0 : ℝ))
    (fun _ : sphere (0 : TimeVec n) 1 ↦ C_pv * (C₀ * (1 + ‖p‖)))
    (eventually_nhdsWithin_of_forall fun _ hε ↦ (hcont_trunc hε).aestronglyMeasurable)
    ?_
    (integrable_const _)
    (ae_of_all _ fun σ ↦ tendsto_pvTruncated (G σ))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
  refine ae_of_all _ fun σ ↦ ?_
  have hpv := norm_pvTruncated_le (G σ) hε0 hε1.le
  refine hpv.trans ?_
  have heq_cpv : (2 * ∫ x' : SpaceVec d,
        (1 + ‖x'‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ))) +
      (∫ x' : SpaceVec d, (1 + ‖x'‖) ^ (-((Module.finrank ℝ (SpaceVec d) + 1 : ℕ) : ℝ))) *
        (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) = C_pv := rfl
  rw [heq_cpv]
  have hsf_unif' :
      schwartzFunctional 1 (Module.finrank ℝ (SpaceVec d) + 3) (G σ) ≤ C₀ * (1 + ‖p‖) := by
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using hsf_unif σ
  exact mul_le_mul_of_nonneg_left hsf_unif' hC_pv_nn

/-- Decomposition of $u^f$ into its smooth away-from-shell integral and its
near-shell Cauchy principal-value integral. -/
theorem particularSolution_eq_far_add_near {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) :
    particularSolution m f p =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))) *
        (particularFar m f p + particularNear hm f p) := by
  rw [particularSolution_def]
  congr 1
  have hlim_tot : Tendsto
      (fun ε : ℝ ↦
        ∫ q in ((univ : Set (SpaceVec d)) ×ˢ (univ : Set (sphere (0 : TimeVec n) 1))) ×ˢ
            {ρ : ℝ | 0 < ρ ∧ ε < |1 - ρ|},
          (((1 - q.2 : ℝ) : ℂ))⁻¹ * particularIntegrand m f p q.1.1 q.1.2 q.2
            ∂((volume.prod (unitSphereMeasure n)).prod volume))
      (𝓝[>] (0 : ℝ))
      (𝓝 (particularFar m f p + particularNear hm f p)) := by
    refine ((tendsto_const_nhds (x := particularFar m f p)).add
      (tendsto_particularNear_trunc hm f p)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 48)] with ε ⟨hε0, hε1⟩
    obtain ⟨hint_far, heq_far⟩ := integrable_and_integral_far_triple hn hm f p
    obtain ⟨hint_near, heq_near⟩ := integrable_and_integral_near_triple hm f p hε0 hε1
    have hset : ((univ : Set (SpaceVec d)) ×ˢ (univ : Set (sphere (0 : TimeVec n) 1))) ×ˢ
        {ρ : ℝ | 0 < ρ ∧ ε < |1 - ρ|} =
        {q : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ | 0 < q.2 ∧ ε < |1 - q.2|} := by
      ext q; simp
    have hmeas_tot : MeasurableSet
        {q : (SpaceVec d × sphere (0 : TimeVec n) 1) × ℝ | 0 < q.2 ∧ ε < |1 - q.2|} :=
      (isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_const (continuous_abs.comp (continuous_const.sub continuous_snd)))
        |>.measurableSet
    conv_lhs => rw [← heq_far, ← heq_near, ← integral_add hint_far hint_near]
    rw [hset, ← integral_indicator hmeas_tot]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    have hpt := far_radial_pointwise_eq hm f p q.1.1 q.1.2 hε0 hε1 (ε := ε) (ρ := q.2)
    dsimp only
    by_cases hq : 0 < q.2 ∧ ε < |1 - q.2|
    · simp only [mem_ofPred_eq, hq, and_self, indicator_of_mem, ↓reduceIte] at hpt ⊢
      rw [← hpt]
      push_cast; ring
    · simp only [mem_ofPred_eq, hq, not_false_eq_true, indicator_of_notMem, ↓reduceIte,
        add_zero] at hpt ⊢
      exact hpt.symm
  exact hlim_tot.limUnder_eq

end ParticularSolutionDecomposition

end Papers.arxiv_2210_17413
