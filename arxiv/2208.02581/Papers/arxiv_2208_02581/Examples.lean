module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Lassalle, "A mass transport approach
   to the optimization of adapted couplings of real valued random variables", arXiv:2208.02581,
   https://arxiv.org/abs/2208.02581. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
public import PaperLib.Probability.BrownianMotion.StrongMarkov
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2208_02581.CausalPlan
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime

import TauCeti.Probability.Distributions.Levy.Cdf

/-!
# Examples of Adapted Couplings and Causal Transport Plans

This module formalizes Section 4 (Example 4.1 `\label{brownianexemple}`, Figure 4 `AOTFig6`, and
Example 4.2) of Rémi Lassalle, *"A mass transport approach to the optimization of adapted couplings
of real valued random variables"* (`arXiv:2208.02581`), under standard Lean axioms.

## Main declarations

- `isAdaptedCouplingOf_of_ae_le`, `isCausalPlan_map_of_ae_le`,
  `isAdaptedCoupling_and_isCausalPlan_of_ae_le`: pushforward causality and adapted coupling
  criteria for almost-surely ordered pairs $X \le Y$ $\mathbb{P}$-a.s. via Lemma 3.1
  (`isCausalPlan_tfae`).
- `brownianPassageTime`, `brownianPassageCondCdf`, `brownianPassageTime_eq_add_shifted`,
  `brownianPassageTime_eq_sInf_eq`, `brownianPassageTime_ae_le`,
  `indepFun_brownianPassageTime_shifted`, `isTransportKernel_levyMeasure_brownianPassageTime`,
  `condCdf_levyMeasure_eq_brownianPassageCondCdf`, `isAdaptedCoupling_brownianPassageTime`,
  `isAdaptedCouplingOf_brownianPassageTime`, `isCausalPlan_brownianPassageTime`,
  `exists_gluedWiener_brownianPassage_causalPlan`: Example 4.1 and Figure 4 (`AOTFig6`) on
  first-passage times $(T_a, T_b)$ ($0 < a < b$) of standard real Brownian motion, their Lévy
  marginals, strong Markov additivity and independence, the shifted Lévy transport kernel and
  closed-form error-function conditional CDF
  $F^\gamma_x(y) = \mathbf{1}_{(0, +\infty)}(y - x)(1 - \mathrm{erf}((b - a) / \sqrt{2(y - x)}))$,
  and causality of $p_{T_a, T_b} \in \Pi_c(p_{T_a}, p_{T_b})$.
- `poissonJumpTime`, `hasLaw_poissonJumpTime_n`, `hasLaw_poissonJumpTime_add`,
  `ae_le_poissonJumpTime`, `isAdaptedCoupling_poissonJumpTime`,
  `isAdaptedCouplingOf_poissonJumpTime`, `isCausalPlan_poissonJumpTime`,
  `integral_abs_sub_poissonJumpTime_eq`, `le_integral_abs_sub_of_isCoupling`,
  `isMinOn_abs_poissonJumpTime`, `exists_poissonLaw_jumpTime_optimalCausalPlan`: Example 4.2 on
  jump times $(T_n, T_{n+p})$ of a homogeneous Poisson process of rate $\lambda > 0$, their Gamma
  marginals $\Gamma(n, 1/\lambda)$ and $\Gamma(n + p, 1/\lambda)$, causality of $p_{T_n, T_{n+p}}$,
  and optimality for $\int |x - y|\, d\gamma(x, y)$ with value $p / \lambda$.

## Source correspondence

Source file: `AdaptedCouplArxivV2.tex` (`arXiv:2208.02581`)

- Section 4, Figure 4 (`AOTFig6`): `brownianPassageCondCdf`, `brownianPassageCondCdf_mem_Icc`,
  `brownianPassageCondCdf_monotone_right`, `brownianPassageCondCdf_continuous_right`,
  `brownianPassageCondCdf_fig4_concrete`, `isTransportKernel_levyMeasure_brownianPassageTime`,
  `condCdf_levyMeasure_eq_brownianPassageCondCdf`.
- Section 4, Example 4.1 (`\label{brownianexemple}`): `brownianPassageTime`,
  `brownianPassageTime_eq_add_shifted`, `brownianPassageTime_eq_sInf_eq`,
  `brownianPassageTime_ae_le`, `indepFun_brownianPassageTime_shifted`,
  `isAdaptedCoupling_brownianPassageTime`, `isAdaptedCouplingOf_brownianPassageTime`,
  `isCausalPlan_brownianPassageTime`, `exists_gluedWiener_brownianPassage_causalPlan`.
- Section 4, Example 4.2: `poissonJumpTime`, `hasLaw_poissonJumpTime_n`,
  `hasLaw_poissonJumpTime_add`, `ae_le_poissonJumpTime`, `isAdaptedCoupling_poissonJumpTime`,
  `isAdaptedCouplingOf_poissonJumpTime`, `isCausalPlan_poissonJumpTime`,
  `integral_abs_sub_poissonJumpTime_eq`, `le_integral_abs_sub_of_isCoupling`,
  `isMinOn_abs_poissonJumpTime`, `exists_poissonLaw_jumpTime_optimalCausalPlan`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory MeasurableSpace ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2208_02581

/-! ### Almost-sure dominance criterion for adapted couplings and causal plans -/

section OrderCausality

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Whenever $X \le Y$ $\mathbb{P}$-a.s. on a $\mathbb{P}$-complete probability space,
$(X, Y)$ belongs to $Cpl_a(p_X, p_Y)$. -/
theorem isAdaptedCouplingOf_of_ae_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hXY : ∀ᵐ ω ∂P, X ω ≤ Y ω) :
    IsAdaptedCouplingOf P (P.map X) (P.map Y) X Y :=
  ⟨isAdaptedCoupling_of_ae_le hX hY hXY, rfl, rfl⟩

/-- Whenever $X \le Y$ $\mathbb{P}$-a.s., the joint pushforward law $p_{X, Y}$ is a causal
transport plan in $\Pi_c(p_X, p_Y)$: for every $t \in \mathbb{R}$ and $a < t$, the upper-left
quadrant $[t, +\infty) \times (-\infty, a]$ is $p_{X, Y}$-null, so $F^{p_{X,Y}}_x(a) = 0$ for
$p_X$-almost every $x \ge t$. -/
theorem isCausalPlan_map_of_ae_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hXY : ∀ᵐ ω ∂P, X ω ≤ Y ω) :
    IsCausalPlan (P.map X) (P.map Y) (P.map (fun ω ↦ (X ω, Y ω))) := by
  have _ := hX.aemeasurable (μ := P)
  have _ := hY.aemeasurable (μ := P)
  have hγ : TauCeti.IsCoupling (P.map (fun ω ↦ (X ω, Y ω))) (P.map X) (P.map Y) :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hX.aemeasurable hY.aemeasurable rfl rfl
  obtain ⟨Q, hQ⟩ := exists_isTransportKernel hγ
  have htfae : IsCausalPlan (P.map X) (P.map Y) (P.map (fun ω ↦ (X ω, Y ω))) ↔
      ∀ t : ℝ, 0 < (P.map X).real (Ici t) →
        ∀ a < t, ∃ c : ℝ, ∀ᵐ x ∂P.map X, t ≤ x → condCdf Q x a = c :=
    (isCausalPlan_tfae hγ hQ).out 1 3
  rw [htfae]
  intro t _ a hat
  refine ⟨0, ?_⟩
  have hquad_null : P.map (fun ω ↦ (X ω, Y ω)) (Ici t ×ˢ Iic a) = 0 := by
    rw [Measure.map_apply (hX.prodMk hY) (measurableSet_Ici.prod measurableSet_Iic)]
    have hsub : (fun ω ↦ (X ω, Y ω)) ⁻¹' (Ici t ×ˢ Iic a) ⊆ {ω | ¬ X ω ≤ Y ω} := by
      intro ω hω
      simp only [mem_preimage, mem_prod, mem_Ici, mem_Iic] at hω
      simp only [mem_ofPred_eq, not_le]
      linarith
    exact measure_mono_null hsub (ae_iff.mp hXY)
  have hlint_zero : ∫⁻ x in Ici t, Q x (Iic a) ∂P.map X = 0 := by
    rw [← hQ.apply_prod (Ici t) (Iic a) measurableSet_Ici measurableSet_Iic, hquad_null]
  have hae_restrict : (fun x ↦ Q x (Iic a)) =ᵐ[(P.map X).restrict (Ici t)] 0 :=
    (lintegral_eq_zero_iff (hQ.measurable_apply measurableSet_Iic)).mp hlint_zero
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ici] at hae_restrict
  filter_upwards [hae_restrict] with x hx htx
  have : IsProbabilityMeasure (Q x) := hQ.isProbabilityMeasure x
  rw [condCdf_eq_kernelPhi_Iic, kernelPhi_apply, measureReal_def, hx htx, Pi.zero_apply,
    ENNReal.toReal_zero]

/-- Combined adapted-coupling and causal-plan conclusion for an almost-surely ordered pair
$X \le Y$ $\mathbb{P}$-a.s. with prescribed marginals $p_X = \eta$ and $p_Y = \nu$. -/
theorem isAdaptedCoupling_and_isCausalPlan_of_ae_le {P : Measure Ω} [IsProbabilityMeasure P]
    {η ν : Measure ℝ}
    {X Y : Ω → ℝ} (hX_law : HasLaw X η P) (hY_law : HasLaw Y ν P)
    (hX : Measurable X) (hY : Measurable Y) (hXY : ∀ᵐ ω ∂P, X ω ≤ Y ω) :
    IsAdaptedCouplingOf P η ν X Y ∧
      IsCausalPlan η ν (P.map (fun ω ↦ (X ω, Y ω))) := by
  have h1 := isAdaptedCouplingOf_of_ae_le hX hY hXY
  have h2 := isCausalPlan_map_of_ae_le hX hY hXY
  simp only [hX_law.map_eq, hY_law.map_eq] at h1 h2
  exact ⟨h1, h2⟩

end OrderCausality

/-! ### Section 4, Example 4.1 (`\label{brownianexemple}`) and Figure 4 (`AOTFig6`) -/

section BrownianExample

/-- Real-valued first-passage time $T_a(\omega) = \inf \{t \ge 0 : B_t(\omega) \ge a\}$ of a real
process $B$, assigned the default value $0$ on the null event where level $a$ is never reached. -/
def brownianPassageTime {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) : ℝ :=
  ((ProbabilityTheory.levelPassageTime B a ω).untopD 0 : ℝ≥0)

/-- Definitional unfolding of `brownianPassageTime`. -/
theorem brownianPassageTime_def {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) :
    brownianPassageTime B a ω = ((ProbabilityTheory.levelPassageTime B a ω).untopD 0 : ℝ≥0) :=
  rfl

/-- `brownianPassageTime B a ω` is everywhere nonnegative. -/
theorem brownianPassageTime_nonneg {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) :
    0 ≤ brownianPassageTime B a ω :=
  NNReal.coe_nonneg _

/-- Borel measurability of `brownianPassageTime B a` when `B` has measurable marginals and
everywhere-continuous sample paths. -/
@[fun_prop]
theorem measurable_brownianPassageTime {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω)) (a : ℝ) :
    Measurable (brownianPassageTime B a) :=
  NNReal.continuous_coe.measurable.comp ((measurable_levelPassageTime hmeas hcont a).untopD 0)

/-- Conditional cumulative distribution function $F^\gamma_x(y)$ of $(T_a, T_b)$ ($0 < a < b$)
from Figure 4 (`AOTFig6`):
$$F^\gamma_x(y) = \mathbf{1}_{(0, +\infty)}(y - x)
\left(1 - \mathrm{erf}\!\left(\frac{b - a}{\sqrt{2(y - x)}}\right)\right).$$ -/
def brownianPassageCondCdf (a b x y : ℝ) : ℝ :=
  if x < y then 1 - TauCeti.Real.erf ((b - a) / Real.sqrt (2 * (y - x))) else 0

/-- Definitional unfolding of `brownianPassageCondCdf`. -/
theorem brownianPassageCondCdf_def (a b x y : ℝ) :
    brownianPassageCondCdf a b x y =
      if x < y then 1 - TauCeti.Real.erf ((b - a) / Real.sqrt (2 * (y - x))) else 0 :=
  rfl

/-- Below and at the diagonal ($y \le x$), `brownianPassageCondCdf a b x y` vanishes. -/
theorem brownianPassageCondCdf_of_le {a b x y : ℝ} (hyx : y ≤ x) :
    brownianPassageCondCdf a b x y = 0 :=
  ite_eq_right_iff.mpr fun hlt ↦ (not_lt_of_ge hyx hlt).elim

/-- Above the diagonal ($x < y$), `brownianPassageCondCdf a b x y` equals
$1 - \mathrm{erf}((b - a) / \sqrt{2(y - x)})$. -/
theorem brownianPassageCondCdf_of_lt {a b x y : ℝ} (hxy : x < y) :
    brownianPassageCondCdf a b x y =
      1 - TauCeti.Real.erf ((b - a) / Real.sqrt (2 * (y - x))) :=
  ite_eq_left_iff.mpr fun hnot ↦ (hnot hxy).elim

/-- `brownianPassageCondCdf a b x y` is nonnegative for all parameters and coordinates. -/
theorem brownianPassageCondCdf_nonneg (a b x y : ℝ) :
    0 ≤ brownianPassageCondCdf a b x y := by
  dsimp only [brownianPassageCondCdf]
  split_ifs with hxy
  · linarith [TauCeti.Real.erf_le_one ((b - a) / Real.sqrt (2 * (y - x)))]
  · exact le_rfl

/-- For $a < b$, `brownianPassageCondCdf a b x y` is bounded above by $1$. -/
theorem brownianPassageCondCdf_le_one {a b : ℝ} (hab : a < b) (x y : ℝ) :
    brownianPassageCondCdf a b x y ≤ 1 := by
  dsimp only [brownianPassageCondCdf]
  split_ifs with hxy
  · have harg : 0 ≤ (b - a) / Real.sqrt (2 * (y - x)) :=
      div_nonneg (sub_nonneg.mpr hab.le) (Real.sqrt_nonneg _)
    linarith [TauCeti.Real.erf_nonneg harg]
  · exact zero_le_one

/-- For $a < b$, `brownianPassageCondCdf a b x y` takes values in $[0, 1]$. -/
theorem brownianPassageCondCdf_mem_Icc {a b : ℝ} (hab : a < b) (x y : ℝ) :
    brownianPassageCondCdf a b x y ∈ Icc (0 : ℝ) 1 :=
  ⟨brownianPassageCondCdf_nonneg a b x y, brownianPassageCondCdf_le_one hab x y⟩

/-- For $a < b$, $y \mapsto F^\gamma_x(y)$ is monotone nondecreasing on $\mathbb{R}$. -/
theorem brownianPassageCondCdf_monotone_right {a b : ℝ} (hab : a < b) (x : ℝ) :
    Monotone (brownianPassageCondCdf a b x) := by
  intro y₁ y₂ hy
  rcases le_or_gt y₂ x with hy₂x | hxy₂
  · rw [brownianPassageCondCdf_of_le (hy.trans hy₂x), brownianPassageCondCdf_of_le hy₂x]
  · rcases le_or_gt y₁ x with hy₁x | hxy₁
    · rw [brownianPassageCondCdf_of_le hy₁x]
      exact brownianPassageCondCdf_nonneg a b x y₂
    · rw [brownianPassageCondCdf_of_lt hxy₁, brownianPassageCondCdf_of_lt hxy₂,
        sub_le_sub_iff_left]
      refine TauCeti.Real.strictMono_erf.monotone ?_
      have hpos₁ : 0 < Real.sqrt (2 * (y₁ - x)) := Real.sqrt_pos.mpr (by linarith)
      have hsqrt_le : Real.sqrt (2 * (y₁ - x)) ≤ Real.sqrt (2 * (y₂ - x)) :=
        Real.sqrt_le_sqrt (by linarith)
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) hpos₁ hsqrt_le

/-- For $a < b$, $y \mapsto F^\gamma_x(y)$ is continuous on $\mathbb{R}$ (and in particular
right-continuous at every $y \in \mathbb{R}$). -/
theorem brownianPassageCondCdf_continuous_right {a b : ℝ} (hab : a < b) (x : ℝ) :
    Continuous (brownianPassageCondCdf a b x) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  rcases lt_trichotomy y₀ x with hlt | rfl | hgt
  · have hev : brownianPassageCondCdf a b x =ᶠ[𝓝 y₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      exact brownianPassageCondCdf_of_le hy.le
    exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
  · have hleft : ContinuousWithinAt (brownianPassageCondCdf a b y₀) (Iic y₀) y₀ := by
      rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt,
        brownianPassageCondCdf_of_le le_rfl]
      have hev : brownianPassageCondCdf a b y₀ =ᶠ[𝓝[<] y₀] fun _ ↦ (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with y (hy : y < y₀)
        exact brownianPassageCondCdf_of_le hy.le
      exact tendsto_const_nhds.congr' hev.symm
    have hright : ContinuousWithinAt (brownianPassageCondCdf a b y₀) (Ici y₀) y₀ := by
      rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt,
        brownianPassageCondCdf_of_le le_rfl]
      have hdiff_tendsto : Tendsto (fun y : ℝ ↦ 2 * (y - y₀)) (𝓝[>] y₀) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0 : Tendsto (fun y : ℝ ↦ 2 * (y - y₀)) (𝓝 y₀) (𝓝 (2 * (y₀ - y₀))) :=
            (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.tendsto
          rw [sub_self, mul_zero] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y (hy : y₀ < y)
          simp only [mem_Ioi]
          linarith
      have hsqrt_tendsto :
          Tendsto (fun y : ℝ ↦ Real.sqrt (2 * (y - y₀))) (𝓝[>] y₀) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0 : Tendsto (fun y : ℝ ↦ Real.sqrt (2 * (y - y₀))) (𝓝[>] y₀) (𝓝 (Real.sqrt 0)) :=
            (Real.continuous_sqrt.tendsto 0).comp (hdiff_tendsto.mono_right nhdsWithin_le_nhds)
          rwa [Real.sqrt_zero] at h0
        · filter_upwards [self_mem_nhdsWithin] with y (hy : y₀ < y)
          exact Real.sqrt_pos.mpr (by linarith)
      have hinv_tendsto :
          Tendsto (fun y : ℝ ↦ (Real.sqrt (2 * (y - y₀)))⁻¹) (𝓝[>] y₀) atTop :=
        tendsto_inv_nhdsGT_zero.comp hsqrt_tendsto
      have hquot_tendsto :
          Tendsto (fun y : ℝ ↦ (b - a) / Real.sqrt (2 * (y - y₀))) (𝓝[>] y₀) atTop := by
        simpa only [div_eq_mul_inv] using
          Filter.Tendsto.const_mul_atTop (sub_pos.mpr hab) hinv_tendsto
      have herf_tendsto :
          Tendsto (fun y : ℝ ↦ TauCeti.Real.erf ((b - a) / Real.sqrt (2 * (y - y₀))))
            (𝓝[>] y₀) (𝓝 1) :=
        TauCeti.Real.tendsto_erf_atTop.comp hquot_tendsto
      have hsub_tendsto :
          Tendsto (fun y : ℝ ↦ 1 - TauCeti.Real.erf ((b - a) / Real.sqrt (2 * (y - y₀))))
            (𝓝[>] y₀) (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub herf_tendsto
      refine hsub_tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y₀ < y)
      exact (brownianPassageCondCdf_of_lt hy).symm
    exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
  · have hev : brownianPassageCondCdf a b x =ᶠ[𝓝 y₀]
        fun y ↦ 1 - TauCeti.Real.erf ((b - a) / Real.sqrt (2 * (y - x))) := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      exact brownianPassageCondCdf_of_lt hy
    have hcont_at : ContinuousAt
        (fun y ↦ 1 - TauCeti.Real.erf ((b - a) / Real.sqrt (2 * (y - x)))) y₀ := by
      have hne : Real.sqrt (2 * (y₀ - x)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      fun_prop (disch := assumption)
    exact hcont_at.congr hev.symm

/-- Right-continuity (`ContinuousWithinAt` on `[y, +∞)`) of `brownianPassageCondCdf a b x` for
$a < b$. -/
theorem brownianPassageCondCdf_continuousWithinAt_Ici {a b : ℝ} (hab : a < b) (x y : ℝ) :
    ContinuousWithinAt (brownianPassageCondCdf a b x) (Ici y) y :=
  (brownianPassageCondCdf_continuous_right hab x).continuousWithinAt

/-- Concrete Figure 4 (`AOTFig6`) parameter instantiation at $a = 6$ and $b = 11$. -/
theorem brownianPassageCondCdf_fig4_concrete (x y : ℝ) :
    brownianPassageCondCdf 6 11 x y ∈ Icc (0 : ℝ) 1 :=
  brownianPassageCondCdf_mem_Icc (by norm_num) x y

/-- Pathwise ordering of first-passage times: on any continuous sample path starting at $B_0(\omega)
= 0$, if $0 < a < b$ and $T_b(\omega) < \infty$, then $T_a(\omega) \le T_b(\omega)$ by the
intermediate value theorem on $[0, T_b(\omega)]$. -/
theorem levelPassageTime_le_of_lt {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) (h0 : B 0 ω = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hfin : levelPassageTime B b ω < ⊤) :
    levelPassageTime B a ω ≤ levelPassageTime B b ω := by
  let ub : ℝ≥0 := (levelPassageTime B b ω).untopD 0
  have hBb : B ub ω = b :=
    (levelPassageTime_spec_of_lt_top hcont (h0.trans_le (ha.trans hab).le) hfin).1
  have hivt : a ∈ (fun t : ℝ≥0 ↦ B t ω) '' Icc 0 ub := by
    refine intermediate_value_Icc zero_le hcont.continuousOn ?_
    rw [h0, hBb]
    exact ⟨ha.le, hab.le⟩
  obtain ⟨ua, hua_mem, hBa⟩ := hivt
  have hhit_a : levelPassageTime B a ω ≤ (ua : WithTop ℝ≥0) :=
    hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ ua) (mem_Ici.mpr hBa.ge)
  cases hb_val : levelPassageTime B b ω with
  | top => exact False.elim (hfin.ne hb_val)
  | coe ub' =>
    have hub_eq : ub = ub' := by
      dsimp only [ub]
      rw [hb_val]
      rfl
    exact hhit_a.trans (WithTop.coe_le_coe.mpr (hub_eq ▸ hua_mem.2))

/-- Real-valued pathwise inequality $T_a(\omega) \le T_b(\omega)$ whenever $0 < a < b$ and
$T_b(\omega) < \infty$. -/
theorem brownianPassageTime_le_of_lt {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) (h0 : B 0 ω = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hfin : levelPassageTime B b ω < ⊤) :
    brownianPassageTime B a ω ≤ brownianPassageTime B b ω := by
  have hle : levelPassageTime B a ω ≤ levelPassageTime B b ω :=
    levelPassageTime_le_of_lt hcont h0 ha hab hfin
  have hfin_a : levelPassageTime B a ω < ⊤ := hle.trans_lt hfin
  dsimp only [brownianPassageTime]
  cases ha_val : levelPassageTime B a ω with
  | top => exact False.elim (hfin_a.ne ha_val)
  | coe ua =>
    cases hb_val : levelPassageTime B b ω with
    | top => exact False.elim (hfin.ne hb_val)
    | coe ub =>
      rw [ha_val, hb_val, WithTop.coe_le_coe] at hle
      exact NNReal.coe_le_coe.mpr hle

/-- Pathwise additivity of first-passage times: on any continuous sample path starting at
$B_0(\omega) = 0$ with $0 < a < b$ and $T_b(\omega) < \infty$, the first-passage time to $b$
decomposes as $T_b(\omega) = T_a(\omega) + T'_{b-a}(\omega)$, where $T'_{b-a}$ is the first-passage
time to $b - a$ of the shifted process `shiftedBrownian B (levelPassageTime B a)`. -/
theorem brownianPassageTime_eq_add_shifted {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) (h0 : B 0 ω = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hfin : levelPassageTime B b ω < ⊤) :
    brownianPassageTime B b ω =
      brownianPassageTime B a ω +
        brownianPassageTime (shiftedBrownian B (levelPassageTime B a)) (b - a) ω := by
  let τ := levelPassageTime B a
  let B' := shiftedBrownian B τ
  have hle_ab : τ ω ≤ levelPassageTime B b ω := levelPassageTime_le_of_lt hcont h0 ha hab hfin
  have hfin_a : τ ω < ⊤ := hle_ab.trans_lt hfin
  obtain ⟨ta, hta⟩ := WithTop.ne_top_iff_exists.mp hfin_a.ne
  obtain ⟨tb, htb⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
  have huntop_a : (levelPassageTime B a ω).untopD 0 = ta := by
    change (τ ω).untopD 0 = ta
    rw [← hta]
    rfl
  have huntop_b : (levelPassageTime B b ω).untopD 0 = tb := by rw [← htb]; rfl
  have hta_le_tb : ta ≤ tb := by
    rw [← hta, ← htb, WithTop.coe_le_coe] at hle_ab
    exact hle_ab
  have hBa : B ta ω = a := by
    simpa only [huntop_a] using
      (levelPassageTime_spec_of_lt_top hcont (h0.trans_le ha.le) hfin_a).1
  have hBb : B tb ω = b := by
    simpa only [huntop_b] using
      (levelPassageTime_spec_of_lt_top hcont (h0.trans_le (ha.trans hab).le) hfin).1
  have hcont' : Continuous (B' · ω) :=
    (hcont.comp (continuous_id.add continuous_const)).sub continuous_const
  let s₀ : ℝ≥0 := tb - ta
  have hs₀_add : s₀ + ta = tb := tsub_add_cancel_of_le hta_le_tb
  have hhit_eq : levelPassageTime B' (b - a) ω = (s₀ : WithTop ℝ≥0) := by
    refine le_antisymm ?_ ?_
    · refine hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ s₀) ?_
      change b - a ≤ B (s₀ + (levelPassageTime B a ω).untopD 0) ω -
        B ((levelPassageTime B a ω).untopD 0) ω
      rw [huntop_a, hs₀_add, hBa, hBb]
    · by_contra hlt
      have hlt' : levelPassageTime B' (b - a) ω < (s₀ : WithTop ℝ≥0) := not_le.mp hlt
      have hfin' : levelPassageTime B' (b - a) ω < ⊤ := hlt'.trans_le le_top
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hfin'.ne
      have hu_lt : u < s₀ := by
        rw [← hu, WithTop.coe_lt_coe] at hlt'
        exact hlt'
      have huntop' : (levelPassageTime B' (b - a) ω).untopD 0 = u := by rw [← hu]; rfl
      have h0' : B' 0 ω ≤ b - a := by
        dsimp only [B']
        rw [shiftedBrownian_zero]
        exact sub_nonneg.mpr hab.le
      have hB'u : B' u ω = b - a := by
        simpa only [huntop'] using (levelPassageTime_spec_of_lt_top hcont' h0' hfin').1
      have hBu : B (u + ta) ω = b := by
        change B (u + (levelPassageTime B a ω).untopD 0) ω -
          B ((levelPassageTime B a ω).untopD 0) ω = b - a at hB'u
        rw [huntop_a, hBa] at hB'u
        linarith
      have htb_le : levelPassageTime B b ω ≤ ((u + ta : ℝ≥0) : WithTop ℝ≥0) :=
        hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ u + ta) (mem_Ici.mpr hBu.ge)
      rw [← htb, WithTop.coe_le_coe] at htb_le
      have hstrict : u + ta < tb := by
        rw [← hs₀_add]
        exact add_lt_add_of_lt_of_le hu_lt le_rfl
      exact not_lt_of_ge htb_le hstrict
  have huntop' :
      (levelPassageTime (shiftedBrownian B (levelPassageTime B a)) (b - a) ω).untopD 0 = s₀ := by
    rw [hhit_eq]
    rfl
  simp only [brownianPassageTime, huntop_b, huntop_a, huntop']
  rw [← NNReal.coe_add, add_comm ta s₀, hs₀_add]

/-- Exact agreement with the paper's equality-hitting definition
$T_a = \inf \{t \ge 0 : B_t = a\}$ (Example 4.1, `\label{brownianexemple}`): on any continuous
sample path starting at $B_0(\omega) = 0$ with $a > 0$ and $T_a(\omega) < \infty$,
`brownianPassageTime B a ω` equals `sInf {t : ℝ | 0 ≤ t ∧ B t.toNNReal ω = a}`. -/
theorem brownianPassageTime_eq_sInf_eq {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) (h0 : B 0 ω = 0) {a : ℝ} (ha : 0 < a)
    (hfin : levelPassageTime B a ω < ⊤) :
    brownianPassageTime B a ω = sInf {t : ℝ | 0 ≤ t ∧ B t.toNNReal ω = a} := by
  obtain ⟨ta, hta⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
  have huntop : (levelPassageTime B a ω).untopD 0 = ta := by rw [← hta]; rfl
  have hBa : B ta ω = a := by
    simpa only [huntop] using (levelPassageTime_spec_of_lt_top hcont (h0.trans_le ha.le) hfin).1
  have hta_mem : (ta : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ B t.toNNReal ω = a} :=
    ⟨ta.coe_nonneg, by simpa only [Real.toNNReal_coe] using hBa⟩
  have hbdd : BddBelow {t : ℝ | 0 ≤ t ∧ B t.toNNReal ω = a} := ⟨0, fun _ ht ↦ ht.1⟩
  rw [brownianPassageTime_def, huntop]
  refine le_antisymm ?_ (csInf_le hbdd hta_mem)
  refine le_csInf ⟨(ta : ℝ), hta_mem⟩ fun t ht ↦ ?_
  have hle : levelPassageTime B a ω ≤ (t.toNNReal : WithTop ℝ≥0) :=
    hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ t.toNNReal) (mem_Ici.mpr ht.2.ge)
  rw [← hta, WithTop.coe_le_coe] at hle
  have hcoe : (ta : ℝ) ≤ (t.toNNReal : ℝ) := NNReal.coe_le_coe.mpr hle
  rwa [Real.coe_toNNReal t ht.1] at hcoe

section FilteredBrownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ}

/-- Almost-sure finiteness of `levelPassageTime B a` for $a > 0$ under a filtered pre-Brownian
motion with continuous sample paths starting at $0$. -/
theorem ae_levelPassageTime_lt_top (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂P, levelPassageTime B a ω < ⊤ := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hmeas : Measurable (levelPassageTime B a) :=
    measurable_levelPassageTime (fun s ↦ (hB.adapted s).mono (ℱ.le s) le_rfl) hcont a
  refine (mem_ae_iff_prob_eq_one (measurableSet_lt hmeas measurable_const)).mpr ?_
  simpa only [driftedBrownian_zero_one] using
    hB.prob_levelPassageTime_driftedBrownian_lt_top hcont h0 (le_rfl : (0 : ℝ) ≤ 0) ha

/-- Lévy first-passage law of `brownianPassageTime B a` for $a > 0$. -/
theorem hasLaw_brownianPassageTime_levyMeasure
    (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0) {a : ℝ} (ha : 0 < a) :
    HasLaw (brownianPassageTime B a) (TauCeti.Probability.levyMeasure 0 (a ^ 2)) P :=
  hB.hasLaw_levelPassageTime_levyMeasure hcont h0 ha

/-- Almost-sure monotonicity $T_a \le T_b$ $\mathbb{P}$-a.s. for $0 < a < b$. -/
theorem brownianPassageTime_ae_le (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᵐ ω ∂P, brownianPassageTime B a ω ≤ brownianPassageTime B b ω := by
  filter_upwards [ae_levelPassageTime_lt_top hB hcont h0 (ha.trans hab)] with ω hfin
  exact brownianPassageTime_le_of_lt (hcont ω) (h0 ω) ha hab hfin

private lemma measurable_untopD_stoppedMeasurableSpace {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) :
    Measurable[hτ.measurableSpace] (fun ω ↦ ((τ ω).untopD 0 : ℝ≥0) : Ω → ℝ) := by
  refine measurable_of_Iic fun r ↦ ?_
  by_cases hr : 0 ≤ r
  · have hpre : (fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)) ⁻¹' Iic r =
        {ω | τ ω ≤ (r.toNNReal : WithTop ℝ≥0)} ∪ {ω | τ ω = ⊤} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq]
      cases h : τ ω with
      | top => simp [hr]
      | coe u =>
        simp only [WithTop.untopD_coe, WithTop.coe_le_coe, WithTop.coe_ne_top, or_false]
        exact ⟨fun hu ↦ by rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr]; exact hu, fun hu ↦ by
          have h1 : (u : ℝ) ≤ (r.toNNReal : ℝ) := NNReal.coe_le_coe.mpr hu
          rwa [Real.coe_toNNReal r hr] at h1⟩
    rw [hpre]
    have hle_set : MeasurableSet[hτ.measurableSpace] {ω | τ ω ≤ (r.toNNReal : WithTop ℝ≥0)} := by
      rw [hτ.measurableSet]
      refine ⟨le_iSup (fun t ↦ ℱ t) r.toNNReal _ (hτ r.toNNReal), fun i ↦ ?_⟩
      have hinter : {ω | τ ω ≤ (r.toNNReal : WithTop ℝ≥0)} ∩ {ω | τ ω ≤ (i : WithTop ℝ≥0)} =
          {ω | τ ω ≤ ((min r.toNNReal i : ℝ≥0) : WithTop ℝ≥0)} := by
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, WithTop.coe_min, le_min_iff]
      rw [hinter]
      exact ℱ.mono (min_le_right r.toNNReal i) _ (hτ (min r.toNNReal i))
    have htop_set : MeasurableSet[hτ.measurableSpace] {ω | τ ω = ⊤} := by
      rw [hτ.measurableSet]
      refine ⟨?_, fun i ↦ ?_⟩
      · have heq_compl : {ω | τ ω = ⊤} =
            (⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)})ᶜ := by
          ext ω
          simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
          cases h : τ ω with
          | top => simp
          | coe u =>
            simp only [WithTop.coe_ne_top, WithTop.coe_le_coe, false_iff, not_forall, not_le]
            obtain ⟨n, hn⟩ := exists_nat_ge u
            exact ⟨n, not_lt.mpr hn⟩
        rw [heq_compl]
        exact (MeasurableSet.iUnion fun n : ℕ ↦
          le_iSup (fun t ↦ ℱ t) (n : ℝ≥0) _ (hτ (n : ℝ≥0))).compl
      · have hempty : {ω | τ ω = ⊤} ∩ {ω | τ ω ≤ (i : WithTop ℝ≥0)} = ∅ := by
          ext ω
          simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro h1 h2
          rw [h1] at h2
          exact not_le_of_gt (WithTop.coe_lt_top i) h2
        rw [hempty]
        exact @MeasurableSet.empty Ω (ℱ i)
    exact hle_set.union htop_set
  · have hpre : (fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)) ⁻¹' Iic r = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hr) (NNReal.coe_nonneg _)
    rw [hpre]
    exact @MeasurableSet.empty Ω hτ.measurableSpace

/-- Strong Markov independence of the first-passage time $T_a$ and the shifted increment passage
time $T'_{b-a}$ of `shiftedBrownian B (levelPassageTime B a)` for $0 < a < b$. -/
theorem indepFun_brownianPassageTime_shifted
    (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0) {a b : ℝ} (ha : 0 < a) :
    IndepFun (brownianPassageTime B a)
      (brownianPassageTime (shiftedBrownian B (levelPassageTime B a)) (b - a)) P := by
  let τ := levelPassageTime B a
  let B' := shiftedBrownian B τ
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_levelPassageTime hB.adapted hcont a
  have hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ :=
    (ae_levelPassageTime_lt_top hB hcont h0 ha).mono fun _ h ↦ h.ne
  have hind : Indep (.comap (fun ω t ↦ B' t ω) inferInstance) hτ.measurableSpace P :=
    hB.indep_shiftedBrownian_stoppedMeasurableSpace hcont hτ hτ_fin
  have hTa_meas : Measurable[hτ.measurableSpace] (brownianPassageTime B a) :=
    measurable_untopD_stoppedMeasurableSpace hτ
  let m' : MeasurableSpace Ω := .comap (fun ω t ↦ B' t ω) inferInstance
  have hB'_cont : ∀ ω, Continuous (B' · ω) := fun ω ↦
    ((hcont ω).comp (continuous_id.add continuous_const)).sub continuous_const
  have hB'_m' : ∀ t : ℝ≥0, Measurable[m'] (B' t) := fun t ↦
    (measurable_pi_apply t).comp (comap_measurable (fun ω s ↦ B' s ω))
  have hT'_meas : Measurable[m'] (brownianPassageTime B' (b - a)) :=
    @measurable_brownianPassageTime Ω m' B' hB'_m' hB'_cont (b - a)
  exact indep_of_indep_of_le_left
    (indep_of_indep_of_le_right hind.symm hT'_meas.comap_le) hTa_meas.comap_le

/-- Figure 4 (`AOTFig6`) and Example 4.1 (`\label{brownianexemple}`): for $0 < a < b$, the shifted
Lévy family $x \mapsto \mathrm{Lévy}(x, (b - a)^2)$ is a transport kernel for the joint law
$p_{T_a, T_b}$ of the Brownian first-passage times $(T_a, T_b)$ over $p_{T_a} =
\mathrm{Lévy}(0, a^2)$. -/
theorem isTransportKernel_levyMeasure_brownianPassageTime
    (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsTransportKernel (TauCeti.Probability.levyMeasure 0 (a ^ 2))
      (P.map (fun ω ↦ (brownianPassageTime B a ω, brownianPassageTime B b ω)))
      (fun x ↦ TauCeti.Probability.levyMeasure x ((b - a) ^ 2)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hba_pos : 0 < (b - a) ^ 2 := pow_pos (sub_pos.mpr hab) 2
  have ha_sq_pos : 0 < a ^ 2 := pow_pos ha 2
  have hprob_a : IsProbabilityMeasure (TauCeti.Probability.levyMeasure 0 (a ^ 2)) :=
    TauCeti.Probability.isProbabilityMeasure_levyMeasure ha_sq_pos 0
  have hprob_ba : IsProbabilityMeasure (TauCeti.Probability.levyMeasure 0 ((b - a) ^ 2)) :=
    TauCeti.Probability.isProbabilityMeasure_levyMeasure hba_pos 0
  let τ := levelPassageTime B a
  let B' := shiftedBrownian B τ
  let Ta := brownianPassageTime B a
  let Tb := brownianPassageTime B b
  let T' := brownianPassageTime B' (b - a)
  have hB_meas : ∀ s, Measurable (B s) := fun s ↦ (hB.adapted s).mono (ℱ.le s) le_rfl
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_levelPassageTime hB.adapted hcont a
  have hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ :=
    (ae_levelPassageTime_lt_top hB hcont h0 ha).mono fun _ h ↦ h.ne
  have hB'_meas : ∀ t, Measurable (B' t) := fun t ↦ measurable_shiftedBrownian hB_meas hcont hτ t
  have hB'_cont : ∀ ω, Continuous (B' · ω) := fun ω ↦
    ((hcont ω).comp (continuous_id.add continuous_const)).sub continuous_const
  have hB'_pre := hB.isPreBrownianReal_shiftedBrownian (Eventually.of_forall hcont) hτ hτ_fin
  have hB'_filt := hB'_pre.isFilteredPreBrownianReal_natural
    (fun t ↦ (hB'_meas t).stronglyMeasurable)
  have hTa_meas : Measurable Ta := measurable_brownianPassageTime hB_meas hcont a
  have hT'_meas : Measurable T' := measurable_brownianPassageTime hB'_meas hB'_cont (b - a)
  have hmap_a : P.map Ta = TauCeti.Probability.levyMeasure 0 (a ^ 2) :=
    (hasLaw_brownianPassageTime_levyMeasure hB hcont h0 ha).map_eq
  have hmap_T' : P.map T' = TauCeti.Probability.levyMeasure 0 ((b - a) ^ 2) :=
    (hasLaw_brownianPassageTime_levyMeasure hB'_filt hB'_cont
      (fun ω ↦ shiftedBrownian_zero B τ ω) (sub_pos.mpr hab)).map_eq
  have hind : IndepFun Ta T' P := indepFun_brownianPassageTime_shifted hB hcont h0 ha
  have hind_prod : P.map (fun ω ↦ (Ta ω, T' ω)) =
      (TauCeti.Probability.levyMeasure 0 (a ^ 2)).prod
        (TauCeti.Probability.levyMeasure 0 ((b - a) ^ 2)) := by
    rw [← hmap_a, ← hmap_T']
    exact (indepFun_iff_map_prod_eq_prod_map_map hTa_meas.aemeasurable hT'_meas.aemeasurable).mp
      hind
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.1 + p.2)
  have hφ : Measurable φ := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  have hae_pair : (fun ω ↦ (Ta ω, Tb ω)) =ᵐ[P] fun ω ↦ φ (Ta ω, T' ω) := by
    filter_upwards [ae_levelPassageTime_lt_top hB hcont h0 (ha.trans hab)] with ω hfin
    exact Prod.ext rfl (brownianPassageTime_eq_add_shifted (hcont ω) (h0 ω) ha hab hfin)
  have hmap_pair : P.map (fun ω ↦ (Ta ω, Tb ω)) =
      ((TauCeti.Probability.levyMeasure 0 (a ^ 2)).prod
        (TauCeti.Probability.levyMeasure 0 ((b - a) ^ 2))).map φ := by
    rw [Measure.map_congr hae_pair,
      show (fun ω ↦ φ (Ta ω, T' ω)) = φ ∘ fun ω ↦ (Ta ω, T' ω) from rfl,
      ← Measure.map_map hφ (hTa_meas.prodMk hT'_meas), hind_prod]
  refine ⟨fun x ↦ TauCeti.Probability.isProbabilityMeasure_levyMeasure hba_pos x,
    fun S hS ↦ ?_, fun A S hA hS ↦ ?_⟩
  · have hker_meas : Measurable (fun x : ℝ ↦ TauCeti.Probability.levyMeasure x ((b - a) ^ 2)) :=
      TauCeti.Probability.measurable_levyMeasure.comp (measurable_id.prodMk measurable_const)
    exact ENNReal.measurable_toReal.comp ((Measure.measurable_coe hS).comp hker_meas)
  · rw [hmap_pair, Measure.map_apply hφ (hA.prod hS), Measure.prod_apply (hφ (hA.prod hS)),
      ← lintegral_indicator hA]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have hpre : Prod.mk x ⁻¹' (φ ⁻¹' (A ×ˢ S)) = (fun z : ℝ ↦ x + 1 * z) ⁻¹' S := by
        ext z
        simp only [mem_preimage, mem_prod, φ, hx, true_and, one_mul]
      have haff : Measurable (fun z : ℝ ↦ x + 1 * z) := by fun_prop
      rw [hpre, ← Measure.map_apply haff hS,
        TauCeti.Probability.map_affine_levyMeasure zero_lt_one x 0 ((b - a) ^ 2),
        mul_zero, add_zero, one_mul]
    · rw [Set.indicator_of_notMem hx]
      have hpre : Prod.mk x ⁻¹' (φ ⁻¹' (A ×ˢ S)) = ∅ := by
        ext z
        simp only [mem_preimage, mem_prod, mem_empty_iff_false, φ, hx, false_and]
      rw [hpre, measure_empty]

/-- Figure 4 (`AOTFig6`): the conditional cumulative distribution function of the Brownian
first-passage transport kernel $x \mapsto \mathrm{Lévy}(x, (b - a)^2)$ coincides identically with
`brownianPassageCondCdf a b` for all $a < b$ and $x, y \in \mathbb{R}$. -/
theorem condCdf_levyMeasure_eq_brownianPassageCondCdf {a b : ℝ} (hab : a < b) (x y : ℝ) :
    condCdf (fun u ↦ TauCeti.Probability.levyMeasure u ((b - a) ^ 2)) x y =
      brownianPassageCondCdf a b x y := by
  rw [condCdf_apply, TauCeti.Probability.cdf_levyMeasure_eq (pow_pos (sub_pos.mpr hab) 2) x y,
    brownianPassageCondCdf_def]
  by_cases hxy : x < y
  · rw [ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt hxy hle).elim,
      ite_eq_left_iff.mpr fun hnot ↦ (hnot hxy).elim, TauCeti.Real.erfc_def]
    congr 2
    rw [Real.sqrt_div (sq_nonneg (b - a)), Real.sqrt_sq (sub_nonneg.mpr hab.le)]
  · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot (not_lt.mp hxy)).elim,
      ite_eq_right_iff.mpr fun hlt ↦ (hxy hlt).elim]

/-- Example 4.1 (`\label{brownianexemple}`): on a $\mathbb{P}$-complete probability space,
for $0 < a < b$, the pair $(T_a, T_b)$ of first-passage times of a standard Brownian motion
starting at $0$ is an adapted coupling. -/
theorem isAdaptedCoupling_brownianPassageTime
    (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsAdaptedCoupling P (brownianPassageTime B a) (brownianPassageTime B b) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hB_meas : ∀ t, Measurable (B t) := fun s ↦ (hB.adapted s).mono (ℱ.le s) le_rfl
  exact isAdaptedCoupling_of_ae_le
    (measurable_brownianPassageTime hB_meas hcont a)
    (measurable_brownianPassageTime hB_meas hcont b)
    (brownianPassageTime_ae_le hB hcont h0 ha hab)

/-- Example 4.1 (`\label{brownianexemple}`): $(T_a, T_b)$ is an adapted coupling with Lévy
marginals $\mathrm{Lévy}(0, a^2)$ and $\mathrm{Lévy}(0, b^2)$. -/
theorem isAdaptedCouplingOf_brownianPassageTime
    (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsAdaptedCouplingOf P (TauCeti.Probability.levyMeasure 0 (a ^ 2))
      (TauCeti.Probability.levyMeasure 0 (b ^ 2))
      (brownianPassageTime B a) (brownianPassageTime B b) :=
  ⟨isAdaptedCoupling_brownianPassageTime hB hcont h0 ha hab,
    (hasLaw_brownianPassageTime_levyMeasure hB hcont h0 ha).map_eq,
    (hasLaw_brownianPassageTime_levyMeasure hB hcont h0 (ha.trans hab)).map_eq⟩

/-- Example 4.1 (`\label{brownianexemple}`): for $0 < a < b$, the joint law $p_{T_a, T_b}$ is a
causal transport plan in $\Pi_c(p_{T_a}, p_{T_b}) =
\Pi_c(\mathrm{Lévy}(0, a^2), \mathrm{Lévy}(0, b^2))$. -/
theorem isCausalPlan_brownianPassageTime
    (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsCausalPlan (TauCeti.Probability.levyMeasure 0 (a ^ 2))
      (TauCeti.Probability.levyMeasure 0 (b ^ 2))
      (P.map (fun ω ↦ (brownianPassageTime B a ω, brownianPassageTime B b ω))) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hB_meas : ∀ t, Measurable (B t) := fun s ↦ (hB.adapted s).mono (ℱ.le s) le_rfl
  have h1 := isCausalPlan_map_of_ae_le (measurable_brownianPassageTime hB_meas hcont a)
    (measurable_brownianPassageTime hB_meas hcont b) (brownianPassageTime_ae_le hB hcont h0 ha hab)
  have hmap_a : P.map (brownianPassageTime B a) = TauCeti.Probability.levyMeasure 0 (a ^ 2) :=
    (hasLaw_brownianPassageTime_levyMeasure hB hcont h0 ha).map_eq
  have hmap_b : P.map (brownianPassageTime B b) = TauCeti.Probability.levyMeasure 0 (b ^ 2) :=
    (hasLaw_brownianPassageTime_levyMeasure hB hcont h0 (ha.trans hab)).map_eq
  simp only [hmap_a, hmap_b] at h1
  exact h1

end FilteredBrownian

/-- Domain-authentic non-vacuity witness for Example 4.1 (`\label{brownianexemple}`) and Figure 4
(`AOTFig6` at $a = 6$, $b = 11$) on the glued Wiener space `ℕ → C(unitInterval, ℝ)` under
`stdWienerInfinitePi`. -/
theorem exists_gluedWiener_brownianPassage_causalPlan {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsCausalPlan (TauCeti.Probability.levyMeasure 0 (a ^ 2))
      (TauCeti.Probability.levyMeasure 0 (b ^ 2))
      (stdWienerInfinitePi.map
        (fun ω ↦ (brownianPassageTime gluedWienerProcess a ω,
          brownianPassageTime gluedWienerProcess b ω))) := by
  have hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  exact isCausalPlan_brownianPassageTime
    (isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas)
    continuous_gluedWienerProcess gluedWienerProcess_zero ha hab

end BrownianExample

/-! ### Section 4, Example 4.2: Poisson process jump times and $L^1$ optimal causal transport -/

section PoissonExample

/-- Real-valued time $T_m(\omega) = \inf \{t \ge 0 : N_t(\omega) \ge m\}$ of the $m$-th jump
($m \ge 1$) of a counting random measure $N$, defined via 0-indexed `Measure.occurrenceTime`
at index $m - 1$. -/
def poissonJumpTime {Ω : Type*} (N : Ω → Measure ℝ≥0) (m : ℕ) (ω : Ω) : ℝ :=
  ((N ω).occurrenceTime (m - 1)).toReal

/-- Definitional unfolding of `poissonJumpTime`. -/
theorem poissonJumpTime_def {Ω : Type*} (N : Ω → Measure ℝ≥0) (m : ℕ) (ω : Ω) :
    poissonJumpTime N m ω = ((N ω).occurrenceTime (m - 1)).toReal := rfl

/-- `poissonJumpTime N m ω` is everywhere nonnegative. -/
theorem poissonJumpTime_nonneg {Ω : Type*} (N : Ω → Measure ℝ≥0) (m : ℕ) (ω : Ω) :
    0 ≤ poissonJumpTime N m ω := ENNReal.toReal_nonneg

/-- Borel measurability of `poissonJumpTime N m` for any measurable random measure `N`. -/
@[fun_prop]
theorem measurable_poissonJumpTime {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Measure ℝ≥0}
    (hN : Measurable N) (m : ℕ) : Measurable (poissonJumpTime N m) :=
  ENNReal.measurable_toReal.comp ((Measure.measurable_occurrenceTime (m - 1)).comp hN)

section HomogeneousPoisson

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure ℝ≥0}

/-- For $n \ge 1$, the $n$-th jump time $T_n$ of a homogeneous Poisson random measure of rate
$\lambda > 0$ has Gamma distribution $\Gamma(n, 1/\lambda)$ (`gammaMeasure n λ`). -/
theorem hasLaw_poissonJumpTime_n {lam : ℝ} (hlam : 0 < lam)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (ENNReal.ofReal lam • TauCeti.nnvolume))
    {n : ℕ} (hn : 1 ≤ n) : HasLaw (poissonJumpTime N n) (gammaMeasure (n : ℝ) lam) P := by
  let r : ℝ≥0 := Real.toNNReal lam
  have hr_pos : 0 < r := Real.toNNReal_pos.mpr hlam
  have hN' : TauCeti.Probability.IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • TauCeti.nnvolume) := hN
  have hlaw := hN'.hasLaw_toReal_occurrenceTime hr_pos (n - 1)
  have hshape : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by rw [Nat.cast_sub hn, Nat.cast_one]; ring
  have hrate : (r : ℝ) = lam := Real.coe_toNNReal lam hlam.le
  rw [hshape, hrate] at hlaw
  exact hlaw

/-- For $n \ge 1$ and $p \in \mathbb{N}$, the $(n + p)$-th jump time $T_{n+p}$ of a homogeneous
Poisson random measure of rate $\lambda > 0$ has Gamma distribution $\Gamma(n + p, 1/\lambda)$
(`gammaMeasure (n + p) λ`). -/
theorem hasLaw_poissonJumpTime_add {lam : ℝ} (hlam : 0 < lam)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (ENNReal.ofReal lam • TauCeti.nnvolume))
    {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    HasLaw (poissonJumpTime N (n + p)) (gammaMeasure ((n + p : ℕ) : ℝ) lam) P :=
  hasLaw_poissonJumpTime_n hlam hN (by omega)

/-- Almost-sure ordering $T_n \le T_{n+p}$ $\mathbb{P}$-a.s. of jump times of a homogeneous
Poisson random measure of rate $\lambda > 0$. -/
theorem ae_le_poissonJumpTime {lam : ℝ} (hlam : 0 < lam)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (ENNReal.ofReal lam • TauCeti.nnvolume))
    {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    ∀ᵐ ω ∂P, poissonJumpTime N n ω ≤ poissonJumpTime N (n + p) ω := by
  let r : ℝ≥0 := Real.toNNReal lam
  have hr_pos : 0 < r := Real.toNNReal_pos.mpr hlam
  have hN' : TauCeti.Probability.IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • TauCeti.nnvolume) := hN
  filter_upwards [hN'.ae_forall_occurrenceTime_pos_lt_top hr_pos] with ω hω
  have hfin : (N ω).occurrenceTime (n + p - 1) ≠ ⊤ := (hω (n + p - 1)).2.ne
  have hmono : (N ω).occurrenceTime (n - 1) ≤ (N ω).occurrenceTime (n + p - 1) :=
    (N ω).monotone_occurrenceTime (by omega : n - 1 ≤ n + p - 1)
  exact ENNReal.toReal_mono hfin hmono

/-- Example 4.2: on a $\mathbb{P}$-complete probability space, $(T_n, T_{n+p})$ is an adapted
coupling for $n \ge 1$ and $p \in \mathbb{N}$. -/
theorem isAdaptedCoupling_poissonJumpTime
    {lam : ℝ} (hlam : 0 < lam)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (ENNReal.ofReal lam • TauCeti.nnvolume))
    {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    IsAdaptedCoupling P (poissonJumpTime N n) (poissonJumpTime N (n + p)) := by
  have := hN.isProbabilityMeasure
  exact isAdaptedCoupling_of_ae_le (measurable_poissonJumpTime hN.measurable n)
    (measurable_poissonJumpTime hN.measurable (n + p)) (ae_le_poissonJumpTime hlam hN hn p)

/-- Example 4.2: $(T_n, T_{n+p})$ is an adapted coupling with Gamma marginals
$\Gamma(n, 1/\lambda)$ and $\Gamma(n + p, 1/\lambda)$. -/
theorem isAdaptedCouplingOf_poissonJumpTime
    {lam : ℝ} (hlam : 0 < lam)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (ENNReal.ofReal lam • TauCeti.nnvolume))
    {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    IsAdaptedCouplingOf P (gammaMeasure (n : ℝ) lam) (gammaMeasure ((n + p : ℕ) : ℝ) lam)
      (poissonJumpTime N n) (poissonJumpTime N (n + p)) :=
  ⟨isAdaptedCoupling_poissonJumpTime hlam hN hn p,
    (hasLaw_poissonJumpTime_n hlam hN hn).map_eq,
    (hasLaw_poissonJumpTime_add hlam hN hn p).map_eq⟩

/-- Example 4.2: for $n \ge 1$ and $p \in \mathbb{N}$, the joint law $p_{T_n, T_{n+p}}$ is a
causal transport plan in $\Pi_c(\Gamma(n, 1/\lambda), \Gamma(n + p, 1/\lambda))$. -/
theorem isCausalPlan_poissonJumpTime {lam : ℝ} (hlam : 0 < lam)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (ENNReal.ofReal lam • TauCeti.nnvolume))
    {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    IsCausalPlan (gammaMeasure (n : ℝ) lam) (gammaMeasure ((n + p : ℕ) : ℝ) lam)
      (P.map (fun ω ↦ (poissonJumpTime N n ω, poissonJumpTime N (n + p) ω))) := by
  have := hN.isProbabilityMeasure
  have h1 := isCausalPlan_map_of_ae_le (measurable_poissonJumpTime hN.measurable n)
    (measurable_poissonJumpTime hN.measurable (n + p)) (ae_le_poissonJumpTime hlam hN hn p)
  have hmap_n : P.map (poissonJumpTime N n) = gammaMeasure (n : ℝ) lam :=
    (hasLaw_poissonJumpTime_n hlam hN hn).map_eq
  have hmap_np : P.map (poissonJumpTime N (n + p)) = gammaMeasure ((n + p : ℕ) : ℝ) lam :=
    (hasLaw_poissonJumpTime_add hlam hN hn p).map_eq
  simp only [hmap_n, hmap_np] at h1
  exact h1

private lemma integral_proj_eq_of_isCoupling_gamma {lam a : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    {γ : Measure (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hmap : γ.map f = gammaMeasure a lam) :
    ∫ q : ℝ × ℝ, f q ∂γ = a / lam := by
  have h := integral_map hf.aemeasurable (aestronglyMeasurable_id (μ := γ.map f))
  simp only [id_eq] at h
  rw [hmap, TauCeti.Probability.integral_id_gammaMeasure ha hlam] at h
  exact h.symm

private lemma integrable_and_integral_sub_of_isCoupling_gamma {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (hn : 1 ≤ n) (p : ℕ) {γ : Measure (ℝ × ℝ)}
    (hγ : TauCeti.IsCoupling γ (gammaMeasure (n : ℝ) lam) (gammaMeasure ((n + p : ℕ) : ℝ) lam)) :
    Integrable (fun q : ℝ × ℝ ↦ q.1) γ ∧ Integrable (fun q : ℝ × ℝ ↦ q.2) γ ∧
      ∫ q : ℝ × ℝ, (q.2 - q.1) ∂γ = (p : ℝ) / lam := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnp_pos : (0 : ℝ) < ((n + p : ℕ) : ℝ) := by positivity
  have hint_id_n : Integrable (fun x : ℝ ↦ x) (gammaMeasure (n : ℝ) lam) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure hn_pos hlam 1
  have hint_id_np : Integrable (fun y : ℝ ↦ y) (gammaMeasure ((n + p : ℕ) : ℝ) lam) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure hnp_pos hlam 1
  have hint_fst : Integrable (fun q : ℝ × ℝ ↦ q.1) γ := by
    rw [← hγ.fst_eq] at hint_id_n
    exact (integrable_map_measure hint_id_n.aestronglyMeasurable
      measurable_fst.aemeasurable).mp hint_id_n
  have hint_snd : Integrable (fun q : ℝ × ℝ ↦ q.2) γ := by
    rw [← hγ.snd_eq] at hint_id_np
    exact (integrable_map_measure hint_id_np.aestronglyMeasurable
      measurable_snd.aemeasurable).mp hint_id_np
  refine ⟨hint_fst, hint_snd, ?_⟩
  rw [integral_sub hint_snd hint_fst,
    integral_proj_eq_of_isCoupling_gamma hnp_pos hlam measurable_snd hγ.snd_eq,
    integral_proj_eq_of_isCoupling_gamma hn_pos hlam measurable_fst hγ.fst_eq, Nat.cast_add]
  ring

/-- Lower bound on the $L^1$ transport cost $\int_{\mathbb{R} \times \mathbb{R}} |x - y|\,
d\gamma(x, y)$ for any coupling $\gamma \in \Pi(\Gamma(n, 1/\lambda), \Gamma(n + p, 1/\lambda))$
via Jensen's inequality / triangle inequality $|x - y| \ge y - x$. -/
theorem le_integral_abs_sub_of_isCoupling {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (hn : 1 ≤ n) (p : ℕ) {γ : Measure (ℝ × ℝ)}
    (hγ : TauCeti.IsCoupling γ (gammaMeasure (n : ℝ) lam) (gammaMeasure ((n + p : ℕ) : ℝ) lam)) :
    (p : ℝ) / lam ≤ ∫ q : ℝ × ℝ, |q.1 - q.2| ∂γ := by
  obtain ⟨hint_fst, hint_snd, hdiff_eq⟩ :=
    integrable_and_integral_sub_of_isCoupling_gamma hlam hn p hγ
  have hmono : ∫ q : ℝ × ℝ, (q.2 - q.1) ∂γ ≤ ∫ q : ℝ × ℝ, |q.1 - q.2| ∂γ := by
    refine integral_mono (hint_snd.sub hint_fst) (hint_fst.sub hint_snd).abs fun q ↦ ?_
    rw [abs_sub_comm]
    exact le_abs_self (q.2 - q.1)
  linarith

/-- Exact $L^1$ transport cost attained by $p_{T_n, T_{n+p}}$: since $T_n \le T_{n+p}$
$\mathbb{P}$-a.s., $\int_{\mathbb{R} \times \mathbb{R}} |x - y|\, dp_{T_n, T_{n+p}}(x, y) =
p / \lambda$. -/
theorem integral_abs_sub_poissonJumpTime_eq {lam : ℝ} (hlam : 0 < lam)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (ENNReal.ofReal lam • TauCeti.nnvolume))
    {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    ∫ q : ℝ × ℝ, |q.1 - q.2|
        ∂(P.map (fun ω ↦ (poissonJumpTime N n ω, poissonJumpTime N (n + p) ω))) =
      (p : ℝ) / lam := by
  have := hN.isProbabilityMeasure
  let γ_star := P.map (fun ω ↦ (poissonJumpTime N n ω, poissonJumpTime N (n + p) ω))
  have hTn_meas : Measurable (poissonJumpTime N n) := measurable_poissonJumpTime hN.measurable n
  have hTnp_meas : Measurable (poissonJumpTime N (n + p)) :=
    measurable_poissonJumpTime hN.measurable (n + p)
  have hγ_coup : TauCeti.IsCoupling γ_star
      (gammaMeasure (n : ℝ) lam) (gammaMeasure ((n + p : ℕ) : ℝ) lam) :=
    (isCausalPlan_poissonJumpTime hlam hN hn p).1
  have hae_le : ∀ᵐ q ∂γ_star, q.1 ≤ q.2 := by
    rw [ae_map_iff (hTn_meas.prodMk hTnp_meas).aemeasurable
      (measurableSet_le measurable_fst measurable_snd)]
    exact ae_le_poissonJumpTime hlam hN hn p
  have hae_eq : (fun q : ℝ × ℝ ↦ |q.1 - q.2|) =ᵐ[γ_star] fun q : ℝ × ℝ ↦ q.2 - q.1 := by
    filter_upwards [hae_le] with q hq
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hq)]
  rw [integral_congr_ae hae_eq]
  exact (integrable_and_integral_sub_of_isCoupling_gamma hlam hn p hγ_coup).2.2

/-- Example 4.2: the joint jump-time law $p_{T_n, T_{n+p}}$ attains the infimum of the causal
Monge–Kantorovich problem
$$\inf_{\gamma \in \Pi_c(\Gamma(n, 1/\lambda), \Gamma(n + p, 1/\lambda))}
\int_{\mathbb{R} \times \mathbb{R}} |x - y|\, d\gamma(x, y).$$ -/
theorem isMinOn_abs_poissonJumpTime {lam : ℝ} (hlam : 0 < lam)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (ENNReal.ofReal lam • TauCeti.nnvolume))
    {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    IsMinOn (fun γ : Measure (ℝ × ℝ) ↦ ∫ q : ℝ × ℝ, |q.1 - q.2| ∂γ)
      {γ : Measure (ℝ × ℝ) |
        IsCausalPlan (gammaMeasure (n : ℝ) lam) (gammaMeasure ((n + p : ℕ) : ℝ) lam) γ}
      (P.map (fun ω ↦ (poissonJumpTime N n ω, poissonJumpTime N (n + p) ω))) := by
  intro γ hγ
  change ∫ q : ℝ × ℝ, |q.1 - q.2|
      ∂(P.map (fun ω ↦ (poissonJumpTime N n ω, poissonJumpTime N (n + p) ω))) ≤
    ∫ q : ℝ × ℝ, |q.1 - q.2| ∂γ
  rw [integral_abs_sub_poissonJumpTime_eq hlam hN hn p]
  exact le_integral_abs_sub_of_isCoupling hlam hn p hγ.1

end HomogeneousPoisson

/-- Domain-authentic non-vacuity witness for Example 4.2 on the canonical unit-rate Poisson
process law `TauCeti.nnvolume.poissonLaw` over `Measure ℝ≥0`. -/
theorem exists_poissonLaw_jumpTime_optimalCausalPlan {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    IsCausalPlan (gammaMeasure (n : ℝ) 1) (gammaMeasure ((n + p : ℕ) : ℝ) 1)
        (TauCeti.nnvolume.poissonLaw.map
          (fun ω : Measure ℝ≥0 ↦ (poissonJumpTime id n ω, poissonJumpTime id (n + p) ω))) ∧
      IsMinOn (fun γ : Measure (ℝ × ℝ) ↦ ∫ q : ℝ × ℝ, |q.1 - q.2| ∂γ)
        {γ : Measure (ℝ × ℝ) |
          IsCausalPlan (gammaMeasure (n : ℝ) 1) (gammaMeasure ((n + p : ℕ) : ℝ) 1) γ}
        (TauCeti.nnvolume.poissonLaw.map
          (fun ω : Measure ℝ≥0 ↦ (poissonJumpTime id n ω, poissonJumpTime id (n + p) ω))) := by
  have hN : TauCeti.Probability.IsPoissonRandomMeasure
      TauCeti.nnvolume.poissonLaw id (ENNReal.ofReal 1 • TauCeti.nnvolume) := by
    simpa only [ENNReal.ofReal_one, one_smul] using
      TauCeti.Probability.isPoissonRandomMeasure_poissonLaw TauCeti.nnvolume
  exact ⟨isCausalPlan_poissonJumpTime zero_lt_one hN hn p,
    isMinOn_abs_poissonJumpTime zero_lt_one hN hn p⟩

end PoissonExample

end Papers.arxiv_2208_02581
