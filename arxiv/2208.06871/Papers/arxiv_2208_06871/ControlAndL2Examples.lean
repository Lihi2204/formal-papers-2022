module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinedu Izuchukwu, Simeon Reich, Yekini
   Shehu, Adeolu Taiwo, "Strong Convergence of Forward–Reflected–Backward Splitting Methods for
   Solving Monotone Inclusions with Applications to Image Restoration and Optimal Control",
   arXiv:2208.06871v4, https://arxiv.org/abs/2208.06871, DOI:
   https://doi.org/10.1007/s10915-023-02132-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2208_06871.AdaptiveStep

/-!
# Optimal Control and Infinite-Dimensional $\ell^2(\mathbb{R})$ Examples

Infinite-dimensional function-space and sequence-space monotone-inclusion models (`0 ∈ (S + T)(w)`)
and concrete parameter-schedule verification formalized under standard Lean axioms from Section 6
of Izuchukwu, Reich, Shehu, and Taiwo (`arXiv:2208.06871v4`,
`IRST.tex`):

1. **Pontryagin optimal control on $L^2([0, 2]; \mathbb{R})$**: state trajectories $(w_1, w_2)$
   solving $\dot{w}_1 = w_2$, $\dot{w}_2 = z$, $w_1(0) = w_2(0) = 0$ and costate trajectories
   $(v_1, v_2)$ solving $\dot{v}_1 = 0$, $\dot{v}_2 = -v_1$, $v(2) = (-1, 2 w_2(2))$; Fubini
   derivation of $w_1(2) = \int_0^2 (2 - t) z(t)\,dt$; Fréchet gradient identity
   `HasGradientAt ocpObjective (ocpGradOp z) z` ($T = \nabla \phi$), monotonicity, and $4$-Lipschitz
   continuity of `ocpGradOp`; terminal states $(34/25, 2/5)$ and value $-6/5$ of
   $z^* = \mathbf{1}_{[0, 6/5)} - \mathbf{1}_{[6/5, 2]}$; Pontryagin inclusion, unique global
   optimality, singleton zero set, and $P_{\mathrm{zer}(S + T)}(\hat{v}) = z^*$.
2. **Infinite-dimensional $\ell^2(\mathbb{R})$ operators**: infinite-dimensionality of `RealSeqL2`,
   positive-part map `ex64OpT` ($1$-Lipschitz, monotone, not strongly monotone, zero set `{0}`),
   and skew rotation `l2SkewRot` with multi-valued normal cone of `l2ConstraintSet`.
3. **Concrete parameter-schedule admissibility**: simultaneous verification that $\delta_0 = 1/101$,
   $\delta_1 = 2/201$, $\bar{\beta} = 1/10$, $\bar{r} = 3/20$, $\bar{\vartheta} = 1/25$,
   $\sigma_n = (1/200)/(3n + 25000)$, and $c_n = 1/(10n + 77)^2$ satisfy all Section 3–5 conditions.

## Main declarations

- Optimal control: `Papers.arxiv_2208_06871.OCPControlSpace`,
  `Papers.arxiv_2208_06871.ocpAdmissibleSet`, `Papers.arxiv_2208_06871.ocpStateW2`,
  `Papers.arxiv_2208_06871.ocpStateW1`, `Papers.arxiv_2208_06871.hasDerivAt_ocpStateW1`,
  `Papers.arxiv_2208_06871.ocpStateW1End`, `Papers.arxiv_2208_06871.ocpStateW1End_eq_integral`,
  `Papers.arxiv_2208_06871.ocpStateW2End`, `Papers.arxiv_2208_06871.ocpStateW2End_eq_integral`,
  `Papers.arxiv_2208_06871.ocpCostateV1`, `Papers.arxiv_2208_06871.ocpCostateV2`,
  `Papers.arxiv_2208_06871.ocpObjective`, `Papers.arxiv_2208_06871.ocpGradOp`,
  `Papers.arxiv_2208_06871.hasGradientAt_ocpObjective`,
  `Papers.arxiv_2208_06871.gradient_ocpObjective`, `Papers.arxiv_2208_06871.ocpOptimalControl`,
  `Papers.arxiv_2208_06871.ocpOptimalControl_mem_zeroSet`,
  `Papers.arxiv_2208_06871.ocpObjective_eq_ocpOptimalControl_iff`,
  `Papers.arxiv_2208_06871.zeroSet_ocp_eq_singleton`,
  `Papers.arxiv_2208_06871.nearestPointProj_zeroSet_ocp`.
- Sequence space $\ell^2(\mathbb{R})$ & parameters: `Papers.arxiv_2208_06871.RealSeqL2`,
  `Papers.arxiv_2208_06871.not_finiteDimensional_realSeqL2`, `Papers.arxiv_2208_06871.ex64OpS`,
  `Papers.arxiv_2208_06871.ex64OpT`,
  `Papers.arxiv_2208_06871.not_isStronglyMonotoneOperator_ex64OpT`,
  `Papers.arxiv_2208_06871.zeroSet_ex64`, `Papers.arxiv_2208_06871.nonempty_zeroSet_ex64`,
  `Papers.arxiv_2208_06871.l2SkewRot`, `Papers.arxiv_2208_06871.not_isCocoercive_l2SkewRot`,
  `Papers.arxiv_2208_06871.l2ConstraintSet`,
  `Papers.arxiv_2208_06871.exists_multivalued_convexNormalCone_l2ConstraintSet`,
  `Papers.arxiv_2208_06871.zeroSet_l2ConstraintSet_l2SkewRot`,
  `Papers.arxiv_2208_06871.ex64Sigma`, `Papers.arxiv_2208_06871.ex64Perturb`,
  `Papers.arxiv_2208_06871.ex64_parameter_schedule_valid`.

## Source correspondence

Anchored to `IRST.tex` (`arXiv:2208.06871v4`, Section 6):
- `\label{OCP}`, `\eqref{OCp}`, `\eqref{state}`, `\eqref{costate}`, `\eqref{vip0}`, `\eqref{P5.7}`:
  `OCPControlSpace`, `ocpAdmissibleSet`, `isMaximalMonotone_convexNormalCone_ocpAdmissibleSet`,
  `ocpStateW2`, `ocpStateW2_zero`, `ocpStateW2_eq_intervalIntegral_volume`, `continuous_ocpStateW2`,
  `hasDerivAt_ocpStateW2_of_continuousOn`, `ocpStateW1`, `ocpStateW1_zero`, `hasDerivAt_ocpStateW1`,
  `ocpStateW1End`, `ocpStateW1End_eq_integral`, `ocpStateW2End`, `ocpStateW2End_eq_integral`,
  `ocpObjective`, `ocpCostateV1`, `ocpCostateV2`, `ocpCostateV1_two`, `ocpCostateV2_two`,
  `hasDerivAt_ocpCostateV1`, `hasDerivAt_ocpCostateV2`, `ocpCostateV2_eq`, `ocpGradOp`,
  `coeFn_ocpGradOp_costate`, `coeFn_ocpGradOp`, `hasGradientAt_ocpObjective`,
  `gradient_ocpObjective`, `isMonotoneOperator_ocpGradOp`, `lipschitzWith_ocpGradOp`,
  `ocpOptimalControl`, `ocpStateW2End_ocpOptimalControl`, `ocpStateW1End_ocpOptimalControl`,
  `ocpObjective_ocpOptimalControl`, `ocpOptimalControl_mem_zeroSet`,
  `ocpObjective_ocpOptimalControl_le`, `ocpObjective_eq_ocpOptimalControl_iff`,
  `zeroSet_ocp_eq_singleton`, `nonempty_zeroSet_ocp`, `nearestPointProj_zeroSet_ocp`.
- `\label{EX2}` (lines 999–1016): `RealSeqL2`, `not_finiteDimensional_realSeqL2`, `ex64OpS`,
  `ex64OpT`, `isMaximalMonotone_ex64OpS`, `isMonotoneOperator_ex64OpT`, `lipschitzWith_ex64OpT`,
  `not_isStronglyMonotoneOperator_ex64OpT`, `zeroSet_ex64`, `nonempty_zeroSet_ex64`, `l2SkewRot`,
  `isMonotoneOperator_l2SkewRot`, `lipschitzWith_l2SkewRot`, `not_isCocoercive_l2SkewRot`,
  `l2ConstraintSet`, `isMaximalMonotone_convexNormalCone_l2ConstraintSet`,
  `exists_multivalued_convexNormalCone_l2ConstraintSet`, `zeroSet_l2ConstraintSet_l2SkewRot`,
  `ex64Sigma`, `tendsto_ex64Sigma_zero`, `not_summable_ex64Sigma`,
  `tendsto_sum_Icc_ex64Sigma_atTop`, `ex64Perturb`, `summable_ex64Perturb`,
  `summable_ex64Perturb_shift`, `ex64_parameter_schedule_valid`.

## Formalization Notes

None in the scope of this module.
-/

public section

namespace Papers.arxiv_2208_06871

noncomputable section

open Filter MeasureTheory MonotoneOperator Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

private lemma mem_zeroSet_opAdd_ofFun_iff {H : Type*} [AddGroup H] {S : H → Set H} {G : H → H}
    {w : H} : w ∈ zeroSet (opAdd S (ofFun G)) ↔ -G w ∈ S w := by
  rw [mem_zeroSet_iff, mem_opAdd_iff]
  exact ⟨fun ⟨u, hu, v, hv, huv⟩ ↦
      (eq_neg_of_add_eq_zero_left ((mem_ofFun_iff.mp hv) ▸ huv)) ▸ hu,
    fun hneg ↦ ⟨-G w, hneg, G w, (mem_ofFun_iff).mpr rfl, neg_add_cancel _⟩⟩

/-! ### 1. Pontryagin Optimal Control on $L^2([0, 2]; \mathbb{R})$ -/

section OptimalControl

local notation "μ₀" => MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 2)

private instance instIsFiniteMeasureRestrictIccZeroTwo : IsFiniteMeasure μ₀ := by
  rw [isFiniteMeasure_restrict]; exact isCompact_Icc.measure_lt_top.ne

/-- The Hilbert control space $L^2([0, 2]; \mathbb{R})$. -/
abbrev OCPControlSpace : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 2))

/-- The box-constrained admissible control set
$\mathcal{Z}_{ad} = \{z \in L^2([0, 2]; \mathbb{R}) \mid z(t) \in [-1, 1] \text{ a.e.}\}$. -/
def ocpAdmissibleSet : Set OCPControlSpace :=
  {z | ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 2)), z t ∈ Set.Icc (-1 : ℝ) 1}
/-- Definitional unfolding of `ocpAdmissibleSet`. -/
theorem ocpAdmissibleSet_def :
    ocpAdmissibleSet = {z : OCPControlSpace | ∀ᵐ t ∂μ₀, z t ∈ Set.Icc (-1 : ℝ) 1} := by rfl
/-- Membership characterization for `ocpAdmissibleSet`. -/
@[simp, grind =] theorem mem_ocpAdmissibleSet_iff {z : OCPControlSpace} :
    z ∈ ocpAdmissibleSet ↔ ∀ᵐ t ∂μ₀, z t ∈ Set.Icc (-1 : ℝ) 1 := by rfl
/-- The admissible control set `ocpAdmissibleSet` is nonempty. -/
theorem nonempty_ocpAdmissibleSet : ocpAdmissibleSet.Nonempty := by
  refine ⟨0, ?_⟩; rw [mem_ocpAdmissibleSet_iff]
  filter_upwards [Lp.coeFn_zero ℝ 2 μ₀] with t ht
  rw [ht, Pi.zero_apply]; exact ⟨by norm_num, by norm_num⟩

private def ocpClampLp (z : OCPControlSpace) : OCPControlSpace :=
  (MemLp.of_bound
    ((continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable z)) 1 (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 (z t))⟩)).toLp
    (fun t ↦ max (-1) (min 1 (z t)))
private lemma coeFn_ocpClampLp (z : OCPControlSpace) :
    (ocpClampLp z : ℝ → ℝ) =ᵐ[μ₀] fun t ↦ max (-1) (min 1 (z t)) := MemLp.coeFn_toLp _
private lemma continuous_ocpClampLp : Continuous ocpClampLp := by
  have hlip1 : LipschitzWith 1 (fun x : ℝ ↦ max (-1 : ℝ) (min 1 x)) :=
    (LipschitzWith.id.const_min 1).const_max (-1)
  refine (LipschitzWith.mk_one fun x y ↦ ?_).continuous; rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖ocpClampLp x - ocpClampLp y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _) ?_
    filter_upwards [Lp.coeFn_sub (ocpClampLp x) (ocpClampLp y), coeFn_ocpClampLp x,
      coeFn_ocpClampLp y, Lp.coeFn_sub x y] with t hsub₁ hx hy hsub₂
    simp only [RCLike.inner_apply, conj_trivial, hsub₁, hsub₂, Pi.sub_apply, hx, hy, ← sq]
    exact sq_le_sq.mpr (by simpa [Real.dist_eq] using hlip1.dist_le_mul (x t) (y t))
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

/-- The admissible control set `ocpAdmissibleSet` is norm-closed in $L^2([0, 2]; \mathbb{R})$. -/
theorem isClosed_ocpAdmissibleSet : IsClosed ocpAdmissibleSet := by
  have heq : ocpAdmissibleSet = {z | ocpClampLp z = z} := by
    ext z; rw [mem_ocpAdmissibleSet_iff, mem_ofPred_eq, Lp.ext_iff]
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · filter_upwards [coeFn_ocpClampLp z, hz] with t hc ht
      rw [hc, min_eq_right ht.2, max_eq_right ht.1]
    · filter_upwards [coeFn_ocpClampLp z, hz] with t hc ht
      rw [← ht, hc]; exact ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 (z t))⟩
  rw [heq]; exact isClosed_eq continuous_ocpClampLp continuous_id
/-- The admissible control set `ocpAdmissibleSet` is convex in $L^2([0, 2]; \mathbb{R})$. -/
theorem convex_ocpAdmissibleSet : Convex ℝ ocpAdmissibleSet := by
  intro x hx y hy a b ha hb hab; rw [mem_ocpAdmissibleSet_iff] at hx hy ⊢
  filter_upwards [Lp.coeFn_add (a • x) (b • y), Lp.coeFn_smul a x, Lp.coeFn_smul b y, hx, hy]
    with t hadd hax hby hxt hyt
  rw [hadd, Pi.add_apply, hax, hby, Pi.smul_apply, Pi.smul_apply]
  exact convex_Icc (-1 : ℝ) 1 hxt hyt ha hb hab
/-- The convex normal cone to `ocpAdmissibleSet` is maximally monotone on `OCPControlSpace`. -/
theorem isMaximalMonotone_convexNormalCone_ocpAdmissibleSet :
    IsMaximalMonotone (VariationalAnalysis.convexNormalCone ocpAdmissibleSet) :=
  isMaximalMonotone_convexNormalCone nonempty_ocpAdmissibleSet isClosed_ocpAdmissibleSet
    convex_ocpAdmissibleSet

private def ocpConstLp (c : ℝ) : OCPControlSpace := (memLp_const c).toLp (fun _ ↦ c)
private lemma coeFn_ocpConstLp (c : ℝ) : (ocpConstLp c : ℝ → ℝ) =ᵐ[μ₀] fun _ ↦ c :=
  MemLp.coeFn_toLp _
private lemma memLp_two_sub_id : MemLp (fun t : ℝ ↦ 2 - t) 2 μ₀ := by
  refine MemLp.of_bound (continuous_const.sub continuous_id).aestronglyMeasurable 2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
private def ocpKernelLp : OCPControlSpace := memLp_two_sub_id.toLp (fun t ↦ 2 - t)
private lemma coeFn_ocpKernelLp : (ocpKernelLp : ℝ → ℝ) =ᵐ[μ₀] fun t ↦ 2 - t := MemLp.coeFn_toLp _

/-- Integrability of $t \mapsto (2 - t) z(t)$ on $[0, 2]$ for $z \in L^2([0, 2]; \mathbb{R})$. -/
theorem integrable_ocpStateW1_integrand (z : OCPControlSpace) :
    Integrable (fun t ↦ (2 - t) * z t) μ₀ := by
  refine (L2.integrable_inner (𝕜 := ℝ) z ocpKernelLp).congr ?_
  filter_upwards [coeFn_ocpKernelLp] with t hk; simp [RCLike.inner_apply, hk]
/-- Integrability of $z \in L^2([0, 2]; \mathbb{R})$ on $[0, 2]$. -/
theorem integrable_ocpStateW2_integrand (z : OCPControlSpace) : Integrable (fun t ↦ z t) μ₀ := by
  refine (L2.integrable_inner (𝕜 := ℝ) z (ocpConstLp 1)).congr ?_
  filter_upwards [coeFn_ocpConstLp 1] with t hc; simp [RCLike.inner_apply, hc]

/-- Second state trajectory $w_2(t) = \int_0^t z(s)\,ds$ solving $\dot{w}_2 = z$, $w_2(0) = 0$. -/
def ocpStateW2 (z : OCPControlSpace) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, z s ∂μ₀
/-- Definitional unfolding of `ocpStateW2`. -/
theorem ocpStateW2_def (z : OCPControlSpace) (t : ℝ) :
    ocpStateW2 z t = ∫ s in (0 : ℝ)..t, z s ∂μ₀ := by rfl
/-- Initial condition $w_2(0) = 0$. -/
@[simp, grind =] theorem ocpStateW2_zero (z : OCPControlSpace) : ocpStateW2 z 0 = 0 :=
  intervalIntegral.integral_same
/-- On $[0, 2]$, `ocpStateW2 z t` coincides with the Lebesgue interval integral
$\int_0^t z(s)\,ds$. -/
theorem ocpStateW2_eq_intervalIntegral_volume (z : OCPControlSpace) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 2) : ocpStateW2 z t = ∫ s in (0 : ℝ)..t, z s := by
  rw [ocpStateW2_def, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
    Measure.restrict_restrict measurableSet_Ioc,
    show Set.Ioc (0 : ℝ) t ∩ Set.Icc 0 2 = Set.Ioc 0 t from
      Set.inter_eq_left.mpr fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩]
/-- Continuity of the second state trajectory `ocpStateW2 z`. -/
theorem continuous_ocpStateW2 (z : OCPControlSpace) : Continuous (ocpStateW2 z) :=
  intervalIntegral.continuous_primitive
    (fun _ _ ↦ (integrable_ocpStateW2_integrand z).intervalIntegrable) 0
/-- Whenever $z$ agrees a.e. on $[0, 2]$ with a continuous control $g$, $\dot{w}_2(t) = g(t)$ holds
for every $t \in (0, 2)$. -/
theorem hasDerivAt_ocpStateW2_of_continuousOn {z : OCPControlSpace} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 2)) (hae : (z : ℝ → ℝ) =ᵐ[μ₀] g) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 2) : HasDerivAt (ocpStateW2 z) (g t) t := by
  let gExt : ℝ → ℝ := fun s ↦ g (max 0 (min 2 s))
  have hgExt_cont : Continuous gExt :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun s ↦
      ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 2 s)⟩
  have hev : ocpStateW2 z =ᶠ[𝓝 t] fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, gExt s ∂volume := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    have hu_cc : u ∈ Set.Icc (0 : ℝ) 2 := ⟨hu.1.le, hu.2.le⟩
    rw [ocpStateW2_eq_intervalIntegral_volume z hu_cc]
    refine intervalIntegral.integral_congr_ae ?_
    have hae_vol : ∀ᵐ s ∂volume, s ∈ Set.Icc (0 : ℝ) 2 → (z : ℝ → ℝ) s = g s :=
      (ae_restrict_iff' measurableSet_Icc).mp hae
    filter_upwards [hae_vol] with s hs hsu
    rw [Set.uIoc_of_le hu_cc.1] at hsu
    have hs_cc : s ∈ Set.Icc (0 : ℝ) 2 := ⟨hsu.1.le, hsu.2.trans hu_cc.2⟩
    dsimp only [gExt]
    rw [hs hs_cc, min_eq_right hs_cc.2, max_eq_right hs_cc.1]
  have hd : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, gExt s) (gExt t) t :=
    intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable 0 t)
      (hgExt_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hgExt_cont.continuousAt
  have hgt : gExt t = g t := by
    dsimp only [gExt]; rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
  exact hgt ▸ hd.congr_of_eventuallyEq hev

/-- First state trajectory $w_1(t) = \int_0^t w_2(\tau)\,d\tau$ solving $\dot{w}_1 = w_2$,
$w_1(0) = 0$. -/
def ocpStateW1 (z : OCPControlSpace) (t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, ocpStateW2 z τ
/-- Definitional unfolding of `ocpStateW1`. -/
theorem ocpStateW1_def (z : OCPControlSpace) (t : ℝ) :
    ocpStateW1 z t = ∫ τ in (0 : ℝ)..t, ocpStateW2 z τ := by rfl
/-- Initial condition $w_1(0) = 0$. -/
@[simp, grind =] theorem ocpStateW1_zero (z : OCPControlSpace) : ocpStateW1 z 0 = 0 :=
  intervalIntegral.integral_same
/-- Differential law $\dot{w}_1(t) = w_2(t)$ for every $t \in \mathbb{R}$. -/
theorem hasDerivAt_ocpStateW1 (z : OCPControlSpace) (t : ℝ) :
    HasDerivAt (ocpStateW1 z) (ocpStateW2 z t) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_ocpStateW2 z).intervalIntegrable 0 t)
    ((continuous_ocpStateW2 z).stronglyMeasurableAtFilter volume (𝓝 t))
    (continuous_ocpStateW2 z).continuousAt

/-- Terminal first state $w_1(2)$ of $\dot{w}_1 = w_2$, $\dot{w}_2 = z$, $w_1(0) = w_2(0) = 0$. -/
def ocpStateW1End (z : OCPControlSpace) : ℝ := ocpStateW1 z 2
/-- Definitional unfolding of `ocpStateW1End`. -/
theorem ocpStateW1End_def (z : OCPControlSpace) : ocpStateW1End z = ocpStateW1 z 2 := by rfl
/-- Evaluation of `ocpStateW1End`. -/
@[simp, grind =] theorem ocpStateW1End_apply (z : OCPControlSpace) :
    ocpStateW1End z = ocpStateW1 z 2 := by rfl

/-- Terminal second state $w_2(2)$ of $\dot{w}_2 = z$, $w_2(0) = 0$. -/
def ocpStateW2End (z : OCPControlSpace) : ℝ := ocpStateW2 z 2
/-- Definitional unfolding of `ocpStateW2End`. -/
theorem ocpStateW2End_def (z : OCPControlSpace) : ocpStateW2End z = ocpStateW2 z 2 := by rfl
/-- Evaluation of `ocpStateW2End`. -/
@[simp, grind =] theorem ocpStateW2End_apply (z : OCPControlSpace) :
    ocpStateW2End z = ocpStateW2 z 2 := by rfl

/-- Integral representation $w_2(2) = \int_0^2 z(t)\,dt$ derived from `ocpStateW2`. -/
theorem ocpStateW2End_eq_integral (z : OCPControlSpace) : ocpStateW2End z = ∫ t, z t ∂μ₀ := by
  rw [ocpStateW2End_def, ocpStateW2_def, intervalIntegral.integral_of_le (by norm_num),
    Measure.restrict_restrict measurableSet_Ioc,
    show Set.Ioc (0 : ℝ) 2 ∩ Set.Icc 0 2 = Set.Ioc 0 2 from
      Set.inter_eq_left.mpr Set.Ioc_subset_Icc_self,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Fubini derivation of the terminal state formula $w_1(2) = \int_0^2 (2 - t) z(t)\,dt$ from the
iterated ODE integral $w_1(2) = \int_0^2 \left(\int_0^\tau z(s)\,ds\right) d\tau$. -/
theorem ocpStateW1End_eq_integral (z : OCPControlSpace) :
    ocpStateW1End z = ∫ t, (2 - t) * z t ∂μ₀ := by
  rw [ocpStateW1End_def, ocpStateW1_def]
  let F : ℝ → ℝ → ℝ := fun τ s ↦ if s ≤ τ then z s else 0
  have hF_unc : Function.uncurry F =
      {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p : ℝ × ℝ ↦ z p.2) := by
    ext ⟨τ, s⟩; simp [F, Set.indicator_apply]
  have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) 2)) := by
    rw [Set.uIoc_of_le (by norm_num), isFiniteMeasure_restrict]
    exact (measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top |>.ne
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (0 : ℝ) 2)).prod μ₀) := by
    rw [hF_unc]
    exact ((integrable_ocpStateW2_integrand z).comp_snd _).indicator
      (isClosed_le continuous_snd continuous_fst).measurableSet
  have hswap := MeasureTheory.intervalIntegral_integral_swap (a := 0) (b := 2) hint
  have hlhs : (∫ τ in (0 : ℝ)..2, ocpStateW2 z τ) = ∫ τ in (0 : ℝ)..2, ∫ s, F τ s ∂μ₀ := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hτ
    have hind : (fun s : ℝ ↦ F τ s) = (Set.Iic τ).indicator (fun s ↦ z s) := by
      ext s; simp [F, Set.indicator_apply]
    rw [ocpStateW2_def, intervalIntegral.integral_of_le hτ.1, hind,
      integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Iic,
      show Set.Ioc (0 : ℝ) τ ∩ Set.Icc 0 2 = Set.Ioc 0 τ from
        Set.inter_eq_left.mpr fun s hs ↦ ⟨hs.1.le, hs.2.trans hτ.2⟩,
      show Set.Iic τ ∩ Set.Icc (0 : ℝ) 2 = Set.Icc 0 τ by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hτ.2⟩⟩,
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hlhs, hswap]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hint1 : IntervalIntegrable (fun τ : ℝ ↦ F τ s) volume 0 s := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    rw [Set.uIoc_of_le hs.1]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton s))] with τ hτ hne
    simp [F, not_le.mpr (lt_of_le_of_ne hτ.2 hne)]
  have hint2 : IntervalIntegrable (fun τ : ℝ ↦ F τ s) volume s 2 := by
    refine (intervalIntegrable_const (c := z s)).congr_ae ?_
    rw [Set.uIoc_of_le hs.2]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    simp [F, hτ.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hi1 : (∫ τ in (0 : ℝ)..s, F τ s) = 0 := by
    have heq0 : (∫ τ in (0 : ℝ)..s, F τ s) = ∫ (_τ : ℝ) in (0 : ℝ)..s, (0 : ℝ) ∂volume := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton s)] with τ hne hτ
      rw [Set.uIoc_of_le hs.1] at hτ
      simp [F, not_le.mpr (lt_of_le_of_ne hτ.2 hne)]
    rw [heq0, intervalIntegral.integral_zero]
  have hi2 : (∫ τ in s..2, F τ s) = (2 - s) * z s := by
    have heq : (∫ τ in s..2, F τ s) = ∫ (_τ : ℝ) in s..2, z s ∂volume := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with τ hτ
      rw [Set.uIoc_of_le hs.2] at hτ; simp [F, hτ.1.le]
    rw [heq, intervalIntegral.integral_const, smul_eq_mul]
  rw [hi1, hi2, zero_add]

private lemma ocpStateW1End_eq_inner (z : OCPControlSpace) :
    ocpStateW1End z = ⟪ocpKernelLp, z⟫_ℝ := by
  rw [ocpStateW1End_eq_integral, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_ocpKernelLp] with t hk; simp [RCLike.inner_apply, hk, mul_comm]
private lemma ocpStateW2End_eq_inner (z : OCPControlSpace) :
    ocpStateW2End z = ⟪ocpConstLp 1, z⟫_ℝ := by
  rw [ocpStateW2End_eq_integral, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_ocpConstLp 1] with t hc; simp [RCLike.inner_apply, hc]

/-- Terminal Mayer objective $\phi(z) = -w_1(2) + w_2(2)^2$ on $L^2([0, 2]; \mathbb{R})$. -/
def ocpObjective (z : OCPControlSpace) : ℝ := -ocpStateW1End z + (ocpStateW2End z) ^ 2
/-- Definitional unfolding of `ocpObjective`. -/
theorem ocpObjective_def (z : OCPControlSpace) :
    ocpObjective z = -ocpStateW1End z + (ocpStateW2End z) ^ 2 := by rfl
/-- Evaluation of `ocpObjective`. -/
@[simp, grind =] theorem ocpObjective_apply (z : OCPControlSpace) :
    ocpObjective z = -ocpStateW1End z + (ocpStateW2End z) ^ 2 := by rfl

/-- First costate trajectory $v_1(t) = -1$ solving $\dot{v}_1 = 0$, $v_1(2) = -1$. -/
def ocpCostateV1 (_z : OCPControlSpace) (_t : ℝ) : ℝ := -1
/-- Definitional unfolding of `ocpCostateV1`. -/
theorem ocpCostateV1_def (z : OCPControlSpace) (t : ℝ) : ocpCostateV1 z t = -1 := by rfl
/-- Terminal condition $v_1(2) = -1$. -/
@[simp, grind =] theorem ocpCostateV1_two (z : OCPControlSpace) : ocpCostateV1 z 2 = -1 := by rfl
/-- Costate ODE $\dot{v}_1(t) = 0$ for every $t \in \mathbb{R}$. -/
theorem hasDerivAt_ocpCostateV1 (z : OCPControlSpace) (t : ℝ) :
    HasDerivAt (ocpCostateV1 z) 0 t := hasDerivAt_const t (-1 : ℝ)

/-- Second costate trajectory $v_2(t) = 2 w_2(2) - \int_t^2 (-v_1(s))\,ds$ solving
$\dot{v}_2 = -v_1$, $v_2(2) = 2 w_2(2)$. -/
def ocpCostateV2 (z : OCPControlSpace) (t : ℝ) : ℝ :=
  2 * ocpStateW2End z - ∫ s in t..2, (-ocpCostateV1 z s)
/-- Definitional unfolding of `ocpCostateV2`. -/
theorem ocpCostateV2_def (z : OCPControlSpace) (t : ℝ) :
    ocpCostateV2 z t = 2 * ocpStateW2End z - ∫ s in t..2, (-ocpCostateV1 z s) := by rfl
/-- Explicit closed-form evaluation $v_2(t) = -(2 - t) + 2 w_2(2)$ derived from `ocpCostateV2`. -/
theorem ocpCostateV2_eq (z : OCPControlSpace) (t : ℝ) :
    ocpCostateV2 z t = -(2 - t) + 2 * ocpStateW2End z := by
  rw [ocpCostateV2_def]
  simp only [ocpCostateV1_def, neg_neg, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring
/-- Terminal condition $v_2(2) = 2 w_2(2)$. -/
@[simp, grind =] theorem ocpCostateV2_two (z : OCPControlSpace) :
    ocpCostateV2 z 2 = 2 * ocpStateW2End z := by rw [ocpCostateV2_eq]; ring
/-- Costate ODE $\dot{v}_2(t) = -v_1(t)$ for every $t \in \mathbb{R}$. -/
theorem hasDerivAt_ocpCostateV2 (z : OCPControlSpace) (t : ℝ) :
    HasDerivAt (ocpCostateV2 z) (-ocpCostateV1 z t) t := by
  have heq : ocpCostateV2 z = fun u ↦ -(2 - u) + 2 * ocpStateW2End z := funext (ocpCostateV2_eq z)
  rw [heq, ocpCostateV1_def, neg_neg]
  exact (((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).neg.add_const
    (2 * ocpStateW2End z)).congr_deriv (by ring)

/-- Square-integrability of `ocpCostateV2 z` on $[0, 2]$. -/
theorem memLp_ocpCostateV2 (z : OCPControlSpace) : MemLp (ocpCostateV2 z) 2 μ₀ := by
  have heq : ocpCostateV2 z = fun t ↦ -(2 - t) + 2 * ocpStateW2End z := funext (ocpCostateV2_eq z)
  rw [heq]
  exact (memLp_two_sub_id.neg).add (memLp_const (2 * ocpStateW2End z))

/-- Costate gradient operator $T(z)(t) = \mathcal{Q}(t)^\top v(t) = v_2(t)$ in
$L^2([0, 2]; \mathbb{R})$. -/
def ocpGradOp (z : OCPControlSpace) : OCPControlSpace :=
  (memLp_ocpCostateV2 z).toLp (ocpCostateV2 z)
/-- Definitional unfolding of `ocpGradOp`. -/
theorem ocpGradOp_def (z : OCPControlSpace) :
    ocpGradOp z = (memLp_ocpCostateV2 z).toLp (ocpCostateV2 z) := by rfl
/-- Almost-everywhere identification of `ocpGradOp z` with the second costate `ocpCostateV2 z`. -/
theorem coeFn_ocpGradOp_costate (z : OCPControlSpace) :
    (ocpGradOp z : ℝ → ℝ) =ᵐ[μ₀] ocpCostateV2 z := MemLp.coeFn_toLp _
/-- Almost-everywhere representation `(ocpGradOp z) t = -(2 - t) + 2 w_2(2)` on $[0, 2]$. -/
theorem coeFn_ocpGradOp (z : OCPControlSpace) :
    (ocpGradOp z : ℝ → ℝ) =ᵐ[μ₀] fun t ↦ -(2 - t) + 2 * ocpStateW2End z := by
  filter_upwards [coeFn_ocpGradOp_costate z] with t ht; rw [ht, ocpCostateV2_eq]

private lemma ocpGradOp_eq_linear (z : OCPControlSpace) :
    ocpGradOp z = -ocpKernelLp + (2 * ocpStateW2End z) • ocpConstLp 1 := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_ocpGradOp z, Lp.coeFn_add (-ocpKernelLp)
    ((2 * ocpStateW2End z) • ocpConstLp 1), Lp.coeFn_neg ocpKernelLp, coeFn_ocpKernelLp,
    Lp.coeFn_smul (2 * ocpStateW2End z) (ocpConstLp 1), coeFn_ocpConstLp 1]
    with t hg hadd hneg hk hsmul hc
  rw [hg, hadd, Pi.add_apply, hneg, Pi.neg_apply, hk, hsmul, Pi.smul_apply, hc, smul_eq_mul,
    mul_one]
private lemma ocpGradOp_sub (x y : OCPControlSpace) :
    ocpGradOp x - ocpGradOp y = (2 * ⟪ocpConstLp 1, x - y⟫_ℝ) • ocpConstLp 1 := by
  have h1 : ocpStateW2End x - ocpStateW2End y = ⟪ocpConstLp 1, x - y⟫_ℝ := by
    rw [ocpStateW2End_eq_inner, ocpStateW2End_eq_inner, ← inner_sub_right]
  rw [ocpGradOp_eq_linear x, ocpGradOp_eq_linear y, ← h1]; module
private lemma norm_sq_ocpConstLp_one : ‖ocpConstLp 1‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun t : ℝ ↦ ⟪(ocpConstLp 1 : ℝ → ℝ) t, (ocpConstLp 1 : ℝ → ℝ) t⟫_ℝ) =ᵐ[μ₀]
      fun _ ↦ (1 : ℝ) := by filter_upwards [coeFn_ocpConstLp 1] with t hc; simp [hc]
  rw [integral_congr_ae hae, MeasureTheory.integral_const, smul_eq_mul, mul_one,
    Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

private lemma ocpObjective_sub_eq (y z : OCPControlSpace) :
    ocpObjective z - ocpObjective y =
      ⟪ocpGradOp y, z - y⟫_ℝ + (ocpStateW2End z - ocpStateW2End y) ^ 2 := by
  rw [ocpObjective_def, ocpObjective_def, ocpGradOp_eq_linear y, inner_add_left, inner_neg_left,
    real_inner_smul_left, inner_sub_right, inner_sub_right, ← ocpStateW1End_eq_inner z,
    ← ocpStateW1End_eq_inner y, ← ocpStateW2End_eq_inner z, ← ocpStateW2End_eq_inner y]; ring

/-- Exact Fréchet Hilbert-space gradient identity $T(z) = \nabla \phi(z)$ on
$L^2([0, 2]; \mathbb{R})$: `ocpGradOp z` is the gradient of `ocpObjective` at `z`. -/
theorem hasGradientAt_ocpObjective (z : OCPControlSpace) :
    HasGradientAt ocpObjective (ocpGradOp z) z := by
  rw [hasGradientAt_iff_tendsto]
  have hc : Continuous (fun x : OCPControlSpace ↦ 2 * ‖x - z‖) :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm)
  refine squeeze_zero (g := fun x : OCPControlSpace ↦ 2 * ‖x - z‖)
    (fun _ ↦ by positivity) (fun x ↦ ?_)
    (by simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto z)
  rw [Real.norm_eq_abs]
  rcases eq_or_ne x z with rfl | hxz
  · simp
  · have hpos : 0 < ‖x - z‖ := norm_sub_pos_iff.mpr hxz
    have hrem : |ocpObjective x - ocpObjective z - ⟪ocpGradOp z, x - z⟫_ℝ| ≤
        2 * ‖x - z‖ ^ 2 := by
      have hdiff : ocpObjective x - ocpObjective z - ⟪ocpGradOp z, x - z⟫_ℝ =
          (ocpStateW2End x - ocpStateW2End z) ^ 2 := by linarith [ocpObjective_sub_eq z x]
      have hw2 : |ocpStateW2End x - ocpStateW2End z| ≤ ‖ocpConstLp 1‖ * ‖x - z‖ := by
        rw [ocpStateW2End_eq_inner, ocpStateW2End_eq_inner, ← inner_sub_right]
        exact abs_real_inner_le_norm _ _
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hw2 2
      rw [sq_abs, mul_pow, norm_sq_ocpConstLp_one] at hsq
      rwa [hdiff, abs_of_nonneg (sq_nonneg _)]
    calc ‖x - z‖⁻¹ * |ocpObjective x - ocpObjective z - ⟪ocpGradOp z, x - z⟫_ℝ|
        ≤ ‖x - z‖⁻¹ * (2 * ‖x - z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr hpos.le)
      _ = 2 * ‖x - z‖ := by field_simp [hpos.ne']

/-- Functional gradient identity $\nabla \phi = \mathrm{ocpGradOp}$ on $L^2([0, 2]; \mathbb{R})$. -/
theorem gradient_ocpObjective : gradient ocpObjective = ocpGradOp :=
  gradient_eq hasGradientAt_ocpObjective

/-- The costate gradient operator `ocpGradOp` is monotone on $L^2([0, 2]; \mathbb{R})$. -/
theorem isMonotoneOperator_ocpGradOp : IsMonotoneOperator ocpGradOp := by
  rw [isMonotoneOperator_iff]; intro x y; rw [ocpGradOp_sub, real_inner_smul_left]
  rw [show 2 * ⟪ocpConstLp 1, x - y⟫_ℝ * ⟪ocpConstLp 1, x - y⟫_ℝ =
      2 * ⟪ocpConstLp 1, x - y⟫_ℝ ^ 2 by ring]; positivity
/-- The costate gradient operator `ocpGradOp` is $4$-Lipschitz continuous on
$L^2([0, 2]; \mathbb{R})$ (with strictly positive Lipschitz constant $4 > 0$). -/
theorem lipschitzWith_ocpGradOp : LipschitzWith 4 ocpGradOp := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y; rw [dist_eq_norm, dist_eq_norm, ocpGradOp_sub,
    norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc 2 * |⟪ocpConstLp 1, x - y⟫_ℝ| * ‖ocpConstLp 1‖
      ≤ 2 * (‖ocpConstLp 1‖ * ‖x - y‖) * ‖ocpConstLp 1‖ := by
        gcongr; exact abs_real_inner_le_norm _ _
    _ = 2 * ‖ocpConstLp 1‖ ^ 2 * ‖x - y‖ := by ring
    _ = ((4 : ℝ≥0) : ℝ) * ‖x - y‖ := by rw [norm_sq_ocpConstLp_one]; norm_num

/-- Exact bang-bang optimal control $z^*(t) = \mathbf{1}_{[0, 6/5)}(t) - \mathbf{1}_{[6/5, 2]}(t)$
in $L^2([0, 2]; \mathbb{R})$. -/
def ocpOptimalControl : OCPControlSpace :=
  (MemLp.of_bound
    ((Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable)
    1 (Eventually.of_forall fun t ↦ by split_ifs <;> simp)).toLp
    (fun t ↦ if t < 6 / 5 then (1 : ℝ) else -1)
/-- Definitional unfolding of `ocpOptimalControl`. -/
theorem ocpOptimalControl_def :
    ocpOptimalControl = (MemLp.of_bound
      ((Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable)
      1 (Eventually.of_forall fun t ↦ by split_ifs <;> simp)).toLp
      (fun t ↦ if t < 6 / 5 then (1 : ℝ) else -1) := by rfl
/-- Almost-everywhere representation of `ocpOptimalControl` on $[0, 2]$. -/
theorem coeFn_ocpOptimalControl :
    (ocpOptimalControl : ℝ → ℝ) =ᵐ[μ₀] fun t ↦ if t < 6 / 5 then (1 : ℝ) else -1 :=
  MemLp.coeFn_toLp _
/-- The bang-bang control `ocpOptimalControl` belongs to `ocpAdmissibleSet`. -/
theorem ocpOptimalControl_mem_ocpAdmissibleSet : ocpOptimalControl ∈ ocpAdmissibleSet := by
  rw [mem_ocpAdmissibleSet_iff]; filter_upwards [coeFn_ocpOptimalControl] with t ht
  rw [ht]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩

private lemma ae_volume_ne_six_fifths : ∀ᵐ t : ℝ ∂volume, t ≠ (6 / 5 : ℝ) :=
  compl_mem_ae_iff.mpr (measure_singleton (6 / 5 : ℝ))
private lemma integral_mul_ocpOptimalControl {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ t, g t * ocpOptimalControl t ∂μ₀ =
      (∫ t in (0 : ℝ)..(6 / 5), g t) - ∫ t in (6 / 5 : ℝ)..2, g t := by
  have hae : (fun t ↦ g t * (ocpOptimalControl : ℝ → ℝ) t) =ᵐ[μ₀]
      fun t ↦ g t * (if t < 6 / 5 then (1 : ℝ) else -1) := by
    filter_upwards [coeFn_ocpOptimalControl] with t ht; rw [ht]
  rw [integral_congr_ae hae, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ g t * (if t < 6 / 5 then (1 : ℝ) else -1))
      volume 0 (6 / 5) := by
    refine (hg.intervalIntegrable 0 (6 / 5)).congr_ae ?_
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 6 / 5)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae ae_volume_ne_six_fifths] with t ht hne; simp [lt_of_le_of_ne ht.2 hne]
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ g t * (if t < 6 / 5 then (1 : ℝ) else -1))
      volume (6 / 5) 2 := by
    refine (hg.neg.intervalIntegrable (6 / 5) 2).congr_ae ?_
    rw [uIoc_of_le (by norm_num : (6 / 5 : ℝ) ≤ 2)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; simp [not_lt.mpr ht.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hi1 : (∫ t in (0 : ℝ)..(6 / 5), g t * (if t < 6 / 5 then (1 : ℝ) else -1)) =
      ∫ t in (0 : ℝ)..(6 / 5), g t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_volume_ne_six_fifths] with t hne ht
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 6 / 5)] at ht; simp [lt_of_le_of_ne ht.2 hne]
  have hi2 : (∫ t in (6 / 5 : ℝ)..2, g t * (if t < 6 / 5 then (1 : ℝ) else -1)) =
      -∫ t in (6 / 5 : ℝ)..2, g t := by
    rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [uIoc_of_le (by norm_num : (6 / 5 : ℝ) ≤ 2)] at ht; simp [not_lt.mpr ht.1.le]
  rw [hi1, hi2, sub_eq_add_neg]

/-- The terminal second state under `ocpOptimalControl` equals $2/5$. -/
theorem ocpStateW2End_ocpOptimalControl : ocpStateW2End ocpOptimalControl = 2 / 5 := by
  have h1 : ocpStateW2End ocpOptimalControl = ∫ t, (1 : ℝ) * ocpOptimalControl t ∂μ₀ := by
    rw [ocpStateW2End_eq_integral]; simp
  rw [h1, integral_mul_ocpOptimalControl continuous_const, intervalIntegral.integral_const,
    intervalIntegral.integral_const]; norm_num
/-- The terminal first state under `ocpOptimalControl` equals $34/25$. -/
theorem ocpStateW1End_ocpOptimalControl : ocpStateW1End ocpOptimalControl = 34 / 25 := by
  have hc : Continuous (fun t : ℝ ↦ 2 - t) := continuous_const.sub continuous_id
  have hderiv : ∀ a b : ℝ, ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ 2 * s - s * s / 2) (2 - t) t := fun _ _ t _ ↦
    (((hasDerivAt_id t).const_mul 2).sub
      (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2)).congr_deriv (by dsimp; ring)
  rw [ocpStateW1End_eq_integral, integral_mul_ocpOptimalControl hc,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv 0 (6 / 5)) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv (6 / 5) 2) (hc.intervalIntegrable _ _)]
  norm_num
/-- The objective value of `ocpOptimalControl` equals $-6/5$. -/
theorem ocpObjective_ocpOptimalControl : ocpObjective ocpOptimalControl = -6 / 5 := by
  rw [ocpObjective_def, ocpStateW1End_ocpOptimalControl, ocpStateW2End_ocpOptimalControl]; norm_num

private lemma coeFn_ocpGradOp_optimal :
    (ocpGradOp ocpOptimalControl : ℝ → ℝ) =ᵐ[μ₀] fun t ↦ t - 6 / 5 := by
  filter_upwards [coeFn_ocpGradOp ocpOptimalControl] with t ht
  rw [ht, ocpStateW2End_ocpOptimalControl]; ring
private lemma optimal_pointwise_nonneg {t u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ (t - 6 / 5) * (u - if t < 6 / 5 then (1 : ℝ) else -1) := by
  split_ifs with hlt
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hu.2])
  · exact mul_nonneg (by linarith) (by linarith [hu.1])
private lemma ae_inner_optimal_nonneg {z : OCPControlSpace} (hz : z ∈ ocpAdmissibleSet) :
    0 ≤ᵐ[μ₀] fun t ↦ ⟪(ocpGradOp ocpOptimalControl : ℝ → ℝ) t,
      ((z - ocpOptimalControl : OCPControlSpace) : ℝ → ℝ) t⟫_ℝ := by
  filter_upwards [coeFn_ocpGradOp_optimal, Lp.coeFn_sub z ocpOptimalControl,
    coeFn_ocpOptimalControl, mem_ocpAdmissibleSet_iff.mp hz] with t hg hsub hopt hzt
  rw [Pi.zero_apply, RCLike.inner_apply, conj_trivial, hg, hsub, Pi.sub_apply, hopt, mul_comm]
  exact optimal_pointwise_nonneg hzt

/-- Pontryagin monotone-inclusion optimality: `ocpOptimalControl` is a zero of
$N_{\mathcal{Z}_{ad}} + \mathrm{ocpGradOp}$. -/
theorem ocpOptimalControl_mem_zeroSet :
    ocpOptimalControl ∈ zeroSet
      (opAdd (VariationalAnalysis.convexNormalCone ocpAdmissibleSet) (ofFun ocpGradOp)) := by
  rw [mem_zeroSet_opAdd_ofFun_iff, VariationalAnalysis.mem_convexNormalCone_iff]
  refine ⟨ocpOptimalControl_mem_ocpAdmissibleSet, fun z hz ↦ ?_⟩
  rw [inner_neg_left, neg_nonpos, L2.inner_def]
  exact integral_nonneg_of_ae (ae_inner_optimal_nonneg hz)
/-- Global optimality of `ocpOptimalControl` over `ocpAdmissibleSet`. -/
theorem ocpObjective_ocpOptimalControl_le {z : OCPControlSpace} (hz : z ∈ ocpAdmissibleSet) :
    ocpObjective ocpOptimalControl ≤ ocpObjective z := by
  have hinner : 0 ≤ ⟪ocpGradOp ocpOptimalControl, z - ocpOptimalControl⟫_ℝ := by
    rw [L2.inner_def]; exact integral_nonneg_of_ae (ae_inner_optimal_nonneg hz)
  linarith [ocpObjective_sub_eq ocpOptimalControl z,
    sq_nonneg (ocpStateW2End z - ocpStateW2End ocpOptimalControl)]
/-- Unique global optimality of `ocpOptimalControl` on `ocpAdmissibleSet`. -/
theorem ocpObjective_eq_ocpOptimalControl_iff {z : OCPControlSpace} (hz : z ∈ ocpAdmissibleSet) :
    ocpObjective z = ocpObjective ocpOptimalControl ↔ z = ocpOptimalControl := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hdiff := ocpObjective_sub_eq ocpOptimalControl z; rw [heq, sub_self] at hdiff
  have hae_nn := ae_inner_optimal_nonneg hz
  have hint := L2.integrable_inner (𝕜 := ℝ) (ocpGradOp ocpOptimalControl) (z - ocpOptimalControl)
  have hinner_zero : ⟪ocpGradOp ocpOptimalControl, z - ocpOptimalControl⟫_ℝ = 0 := by
    have hnn : 0 ≤ ⟪ocpGradOp ocpOptimalControl, z - ocpOptimalControl⟫_ℝ := by
      rw [L2.inner_def]; exact integral_nonneg_of_ae hae_nn
    nlinarith [sq_nonneg (ocpStateW2End z - ocpStateW2End ocpOptimalControl)]
  rw [L2.inner_def] at hinner_zero
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hae_nn hint).mp hinner_zero
  rw [Lp.ext_iff]
  filter_upwards [hae_zero, coeFn_ocpGradOp_optimal, Lp.coeFn_sub z ocpOptimalControl,
    ae_restrict_of_ae ae_volume_ne_six_fifths] with t hzero hg hsub hne
  rw [Pi.zero_apply, RCLike.inner_apply, conj_trivial, hg, hsub, Pi.sub_apply, mul_eq_zero] at hzero
  rcases hzero with h1 | h2
  · linarith
  · exact absurd h2 (sub_ne_zero.mpr hne)
/-- Exact singleton characterization of the zero set of
$N_{\mathcal{Z}_{ad}} + \mathrm{ocpGradOp}$. -/
theorem zeroSet_ocp_eq_singleton :
    zeroSet (opAdd (VariationalAnalysis.convexNormalCone ocpAdmissibleSet) (ofFun ocpGradOp)) =
      {ocpOptimalControl} := by
  refine Subset.antisymm (fun z hz ↦ ?_) (singleton_subset_iff.mpr ocpOptimalControl_mem_zeroSet)
  rw [mem_singleton_iff]; rw [mem_zeroSet_opAdd_ofFun_iff,
    VariationalAnalysis.mem_convexNormalCone_iff] at hz
  have hinner : 0 ≤ ⟪ocpGradOp z, ocpOptimalControl - z⟫_ℝ := by
    have hle := hz.2 ocpOptimalControl ocpOptimalControl_mem_ocpAdmissibleSet
    rwa [inner_neg_left, neg_nonpos] at hle
  have hle_opt : ocpObjective z ≤ ocpObjective ocpOptimalControl := by
    linarith [ocpObjective_sub_eq z ocpOptimalControl,
      sq_nonneg (ocpStateW2End ocpOptimalControl - ocpStateW2End z)]
  exact (ocpObjective_eq_ocpOptimalControl_iff hz.1).mp
    (le_antisymm hle_opt (ocpObjective_ocpOptimalControl_le hz.1))
/-- The monotone inclusion for the optimal control problem has a nonempty zero set. -/
theorem nonempty_zeroSet_ocp :
    (zeroSet (opAdd (VariationalAnalysis.convexNormalCone ocpAdmissibleSet)
      (ofFun ocpGradOp))).Nonempty := ⟨ocpOptimalControl, ocpOptimalControl_mem_zeroSet⟩
/-- For every anchor $\hat{v} \in L^2([0, 2]; \mathbb{R})$, the metric projection onto the zero set
of $N_{\mathcal{Z}_{ad}} + \mathrm{ocpGradOp}$ equals `ocpOptimalControl`. -/
theorem nearestPointProj_zeroSet_ocp (vHat : OCPControlSpace) :
    Metric.nearestPointProj
      (zeroSet (opAdd (VariationalAnalysis.convexNormalCone ocpAdmissibleSet)
        (ofFun ocpGradOp))) vHat = ocpOptimalControl :=
  mem_singleton_iff.mp (zeroSet_ocp_eq_singleton.subset (nearestPointProj_zeroSet_opAdd_mem
    isMaximalMonotone_convexNormalCone_ocpAdmissibleSet isMonotoneOperator_ocpGradOp
    lipschitzWith_ocpGradOp nonempty_zeroSet_ocp vHat))

end OptimalControl

/-! ### 2. Infinite-Dimensional $\ell^2(\mathbb{R})$ Operators and Parameter Schedule -/

section SequenceSpaceL2

/-- The real Hilbert sequence space $\ell^2(\mathbb{N}; \mathbb{R})$. -/
abbrev RealSeqL2 : Type := lp (fun _ : ℕ ↦ ℝ) 2
/-- The sequence space `RealSeqL2` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_realSeqL2 : ¬ FiniteDimensional ℝ RealSeqL2 := by
  intro _; let b : HilbertBasis ℕ ℝ RealSeqL2 := default
  have : Finite ℕ := b.orthonormal.linearIndependent.finite; exact not_finite ℕ

/-- Linear scaling operator $S(a) = 2a$ on `RealSeqL2`. -/
def ex64OpS (a : RealSeqL2) : RealSeqL2 := (2 : ℝ) • a
/-- Definitional unfolding of `ex64OpS`. -/
theorem ex64OpS_def (a : RealSeqL2) : ex64OpS a = (2 : ℝ) • a := by rfl
/-- Evaluation of `ex64OpS`. -/
@[simp, grind =] theorem ex64OpS_apply (a : RealSeqL2) : ex64OpS a = (2 : ℝ) • a := by rfl
/-- Coordinatewise positive-part operator $T(a)_i = (a_i + |a_i|) / 2$ on `RealSeqL2`. -/
def ex64OpT (a : RealSeqL2) : RealSeqL2 :=
  ⟨fun i ↦ (a i + |a i|) / 2, (lp.memℓp a).mono' fun i ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [abs_add_le (a i) |a i|, abs_abs (a i)]⟩
/-- Definitional unfolding of `ex64OpT`. -/
theorem ex64OpT_def (a : RealSeqL2) :
    ex64OpT a = ⟨fun i ↦ (a i + |a i|) / 2, (lp.memℓp a).mono' fun i ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [abs_add_le (a i) |a i|, abs_abs (a i)]⟩ := by rfl
/-- Coordinate evaluation of `ex64OpT`. -/
@[simp, grind =] theorem ex64OpT_apply (a : RealSeqL2) (i : ℕ) :
    (ex64OpT a) i = (a i + |a i|) / 2 := by rfl

/-- The linear operator `ofFun ex64OpS` ($a \mapsto 2a$) is maximally monotone on `RealSeqL2`. -/
theorem isMaximalMonotone_ex64OpS : IsMaximalMonotone (ofFun ex64OpS) := by
  refine isMaximalMonotone_ofFun_of_continuous (isMonotoneOperator_iff.mpr fun x y ↦ ?_)
    (continuous_id.const_smul (2 : ℝ))
  rw [ex64OpS_def, ex64OpS_def, ← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]
  positivity
/-- The coordinatewise positive-part operator `ex64OpT` is monotone on `RealSeqL2`. -/
theorem isMonotoneOperator_ex64OpT : IsMonotoneOperator ex64OpT := by
  rw [isMonotoneOperator_iff]; intro a b; rw [lp.inner_eq_tsum]; refine tsum_nonneg fun i ↦ ?_
  simp only [lp.coeFn_sub, Pi.sub_apply, ex64OpT_apply, RCLike.inner_apply, conj_trivial]
  have hmax (r : ℝ) : (r + |r|) / 2 = max r 0 := by
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr, max_eq_left hr]; ring
    · rw [abs_of_nonpos hr, max_eq_right hr]; ring
  rw [hmax (a i), hmax (b i)]
  rcases le_total (a i) (b i) with hab | hba
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (max_le_max_right 0 hab))
  · exact mul_nonneg (by linarith) (sub_nonneg.mpr (max_le_max_right 0 hba))
/-- The coordinatewise positive-part operator `ex64OpT` is $1$-Lipschitz on `RealSeqL2`. -/
theorem lipschitzWith_ex64OpT : LipschitzWith 1 ex64OpT := by
  refine LipschitzWith.mk_one fun a b ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]; refine lp.norm_mono (by norm_num) fun i ↦ ?_
  simp only [lp.coeFn_sub, Pi.sub_apply, ex64OpT_apply, Real.norm_eq_abs]
  rw [show (a i + |a i|) / 2 - (b i + |b i|) / 2 = ((a i - b i) + (|a i| - |b i|)) / 2 by ring,
    abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith [abs_add_le (a i - b i) (|a i| - |b i|), abs_abs_sub_abs_le_abs_sub (a i) (b i)]
/-- For every $m > 0$, `ex64OpT` is not $m$-strongly monotone on `RealSeqL2`. -/
theorem not_isStronglyMonotoneOperator_ex64OpT {m : ℝ} (hm : 0 < m) :
    ¬ IsStronglyMonotoneOperator m ex64OpT := by
  rw [isStronglyMonotoneOperator_iff]; intro hsm
  let x : RealSeqL2 := lp.single 2 0 (-1 : ℝ)
  have hx0 : ex64OpT x = 0 := by ext i; rcases eq_or_ne i 0 with rfl | hi <;> simp [x, *]
  have hzero : ex64OpT 0 = 0 := by ext i; simp
  have hineq := hsm x 0
  rw [hx0, hzero, sub_self, inner_zero_left, show ‖x - 0‖ = 1 by simp [x], one_pow, mul_one]
    at hineq
  linarith
/-- The zero set of $\mathrm{ex64OpS} + \mathrm{ex64OpT}$ on `RealSeqL2` is `{0}`. -/
theorem zeroSet_ex64 : zeroSet (opAdd (ofFun ex64OpS) (ofFun ex64OpT)) = {0} := by
  ext a; rw [mem_zeroSet_opAdd_ofFun_iff, mem_singleton_iff]; refine ⟨fun h ↦ ?_, ?_⟩
  · rw [mem_ofFun_iff] at h; ext i; have hi := congr_arg (fun z : RealSeqL2 ↦ z i) h
    simp only [lp.coeFn_neg, Pi.neg_apply, ex64OpT_apply, ex64OpS_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul] at hi
    change a i = 0
    rcases le_total 0 (a i) with ha | ha
    · rw [abs_of_nonneg ha] at hi; linarith
    · rw [abs_of_nonpos ha] at hi; linarith
  · rintro rfl; rw [mem_ofFun_iff]; ext i; simp
/-- The zero set of $\mathrm{ex64OpS} + \mathrm{ex64OpT}$ on `RealSeqL2` is nonempty. -/
theorem nonempty_zeroSet_ex64 : (zeroSet (opAdd (ofFun ex64OpS) (ofFun ex64OpT))).Nonempty := by
  rw [zeroSet_ex64]; exact singleton_nonempty 0

/-- Skew-symmetric 2-plane rotation on `RealSeqL2`: $(Tx)_0 = -x_1$, $(Tx)_1 = x_0$,
$(Tx)_{k+2} = 0$. -/
def l2SkewRot (x : RealSeqL2) : RealSeqL2 :=
  ⟨fun | 0 => -x 1 | 1 => x 0 | _ + 2 => 0, (memℓp_zero <|
    (({0, 1} : Finset ℕ).finite_toSet).subset fun i hi ↦ by
      match i with | 0 => simp | 1 => simp | _ + 2 => exact absurd rfl hi).of_exponent_ge bot_le⟩
/-- Definitional unfolding of `l2SkewRot`. -/
theorem l2SkewRot_def (x : RealSeqL2) :
    l2SkewRot x = ⟨fun | 0 => -x 1 | 1 => x 0 | _ + 2 => 0, (memℓp_zero <|
      (({0, 1} : Finset ℕ).finite_toSet).subset fun i hi ↦ by
        match i with | 0 => simp | 1 => simp | _ + 2 => exact absurd rfl hi).of_exponent_ge
      bot_le⟩ := by rfl
/-- Coordinate `0` of `l2SkewRot x` equals `-x 1`. -/
@[simp, grind =] theorem l2SkewRot_apply_zero (x : RealSeqL2) : (l2SkewRot x) 0 = -x 1 := by rfl
/-- Coordinate `1` of `l2SkewRot x` equals `x 0`. -/
@[simp, grind =] theorem l2SkewRot_apply_one (x : RealSeqL2) : (l2SkewRot x) 1 = x 0 := by rfl
/-- Coordinate `k + 2` of `l2SkewRot x` equals `0`. -/
@[simp, grind =] theorem l2SkewRot_apply_add_two (x : RealSeqL2) (k : ℕ) :
    (l2SkewRot x) (k + 2) = 0 := by rfl

private lemma l2SkewRot_sub (x y : RealSeqL2) : l2SkewRot x - l2SkewRot y = l2SkewRot (x - y) := by
  ext i; match i with | 0 => simp [sub_eq_add_neg, add_comm] | 1 => simp | _ + 2 => simp
private lemma inner_l2SkewRot_left (x y : RealSeqL2) :
    ⟪l2SkewRot x, y⟫_ℝ = y 0 * (-x 1) + y 1 * x 0 := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp [RCLike.inner_apply]
  · intro i hi
    match i with | 0 => exact absurd (by simp) hi | 1 => exact absurd (by simp) hi | _ + 2 => simp

/-- The skew-symmetric rotation `l2SkewRot` is monotone on `RealSeqL2`. -/
theorem isMonotoneOperator_l2SkewRot : IsMonotoneOperator l2SkewRot := by
  rw [isMonotoneOperator_iff]; intro x y; rw [l2SkewRot_sub, inner_l2SkewRot_left]; linarith
/-- The skew-symmetric rotation `l2SkewRot` is $1$-Lipschitz on `RealSeqL2`. -/
theorem lipschitzWith_l2SkewRot : LipschitzWith 1 l2SkewRot := by
  refine LipschitzWith.mk_one fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, l2SkewRot_sub]; set z := x - y
  have hsq : ‖l2SkewRot z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_l2SkewRot_left]
    simp only [l2SkewRot_apply_zero, l2SkewRot_apply_one]
    have hsum := lp.sum_rpow_le_norm_rpow (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) z
      ({0, 1} : Finset ℕ)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Finset.sum_pair zero_ne_one,
      Real.norm_eq_abs, sq_abs] at hsum; linarith
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
/-- For every $L > 0$, `l2SkewRot` is not $L$-cocoercive on `RealSeqL2`. -/
theorem not_isCocoercive_l2SkewRot {L : ℝ} (hL : 0 < L) : ¬ IsCocoercive L l2SkewRot := by
  rw [isCocoercive_iff]; intro hco; let e0 : RealSeqL2 := lp.single 2 0 (1 : ℝ)
  have h0 : l2SkewRot 0 = 0 := by ext i; match i with | 0 => simp | 1 => simp | _ + 2 => simp
  have hnorm_sq : ‖l2SkewRot e0 - l2SkewRot 0‖ ^ 2 = 1 := by
    rw [h0, sub_zero, ← real_inner_self_eq_norm_sq, inner_l2SkewRot_left]; simp [e0]
  have hinner : ⟪l2SkewRot e0 - l2SkewRot 0, e0 - 0⟫_ℝ = 0 := by
    rw [h0, sub_zero, sub_zero, inner_l2SkewRot_left]; simp [e0]
  have hineq := hco e0 0; rw [hnorm_sq, mul_one, hinner] at hineq; linarith

/-- Closed convex constraint set $C = \{x \in \ell^2(\mathbb{R}) \mid x_0 \le 0, x_1 = 0\}$. -/
def l2ConstraintSet : Set RealSeqL2 := {x | x 0 ≤ 0 ∧ x 1 = 0}
/-- Definitional unfolding of `l2ConstraintSet`. -/
theorem l2ConstraintSet_def : l2ConstraintSet = {x : RealSeqL2 | x 0 ≤ 0 ∧ x 1 = 0} := by rfl
/-- Membership characterization for `l2ConstraintSet`. -/
@[simp, grind =] theorem mem_l2ConstraintSet_iff {x : RealSeqL2} :
    x ∈ l2ConstraintSet ↔ x 0 ≤ 0 ∧ x 1 = 0 := by rfl
/-- `l2ConstraintSet` is nonempty (`0 ∈ l2ConstraintSet`). -/
theorem nonempty_l2ConstraintSet : l2ConstraintSet.Nonempty := ⟨0, by simp⟩
/-- `l2ConstraintSet` is norm-closed in `RealSeqL2`. -/
theorem isClosed_l2ConstraintSet : IsClosed l2ConstraintSet :=
  (isClosed_le (lp.lipschitzWith_one_eval 2 0).continuous continuous_const).inter
    (isClosed_eq (lp.lipschitzWith_one_eval 2 1).continuous continuous_const)
/-- `l2ConstraintSet` is convex in `RealSeqL2`. -/
theorem convex_l2ConstraintSet : Convex ℝ l2ConstraintSet := by
  intro x hx y hy a b ha hb _; rw [mem_l2ConstraintSet_iff] at hx hy ⊢
  simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  exact ⟨add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx.1)
    (mul_nonpos_of_nonneg_of_nonpos hb hy.1), by rw [hx.2, hy.2]; ring⟩
/-- The convex normal cone to `l2ConstraintSet` is maximally monotone on `RealSeqL2`. -/
theorem isMaximalMonotone_convexNormalCone_l2ConstraintSet :
    IsMaximalMonotone (VariationalAnalysis.convexNormalCone l2ConstraintSet) :=
  isMaximalMonotone_convexNormalCone nonempty_l2ConstraintSet isClosed_l2ConstraintSet
    convex_l2ConstraintSet
/-- Genuine multi-valuedness: `VariationalAnalysis.convexNormalCone l2ConstraintSet` takes at
least two distinct values at `0`. -/
theorem exists_multivalued_convexNormalCone_l2ConstraintSet :
    ∃ x y₁ y₂ : RealSeqL2, y₁ ≠ y₂ ∧
      y₁ ∈ VariationalAnalysis.convexNormalCone l2ConstraintSet x ∧
      y₂ ∈ VariationalAnalysis.convexNormalCone l2ConstraintSet x := by
  refine ⟨0, 0, lp.single 2 0 (1 : ℝ), ?_, ?_, ?_⟩
  · intro h; have h0 := congr_arg (fun z : RealSeqL2 ↦ z 0) h; simp at h0
  · rw [VariationalAnalysis.mem_convexNormalCone_iff]; exact ⟨by simp, fun _ _ ↦ by simp⟩
  · rw [VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨by simp, fun z hz ↦ ?_⟩; rw [sub_zero, lp.inner_single_left]; simpa using hz.1
/-- Exact solution-set characterization: the zero set of $N_C + \mathrm{l2SkewRot}$ on `RealSeqL2`
equals `l2ConstraintSet`. -/
theorem zeroSet_l2ConstraintSet_l2SkewRot :
    zeroSet (opAdd (VariationalAnalysis.convexNormalCone l2ConstraintSet) (ofFun l2SkewRot)) =
      l2ConstraintSet := by
  ext x; rw [mem_zeroSet_opAdd_ofFun_iff]
  refine ⟨fun hu ↦ (VariationalAnalysis.mem_convexNormalCone_iff.mp hu).1, fun hx ↦ ?_⟩
  rw [VariationalAnalysis.mem_convexNormalCone_iff]; refine ⟨hx, fun z hz ↦ ?_⟩
  rw [inner_neg_left, inner_l2SkewRot_left]
  simp only [lp.coeFn_sub, Pi.sub_apply, hx.2, hz.2, neg_zero, mul_zero, sub_self, zero_mul,
    add_zero, le_refl]

/-! ### 3. Concrete Parameter-Schedule Verification -/

/-- Concrete anchoring coefficient schedule $\sigma_n = (1 / 200) / (3n + 25000)$ on `ℕ`. -/
def ex64Sigma (n : ℕ) : ℝ := (1 / 200 : ℝ) / (3 * (n : ℝ) + 25000)
/-- Definitional unfolding of `ex64Sigma`. -/
theorem ex64Sigma_def (n : ℕ) : ex64Sigma n = (1 / 200 : ℝ) / (3 * (n : ℝ) + 25000) := by rfl
/-- Pointwise evaluation of `ex64Sigma`. -/
@[simp, grind =] theorem ex64Sigma_apply (n : ℕ) :
    ex64Sigma n = (1 / 200 : ℝ) / (3 * (n : ℝ) + 25000) := by rfl
/-- Every term of `ex64Sigma` belongs to `(0, 1)`. -/
theorem ex64Sigma_mem_Ioo (n : ℕ) : ex64Sigma n ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ex64Sigma_def, Set.mem_Ioo]; have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact ⟨div_pos (by norm_num) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
/-- The anchoring schedule `ex64Sigma` converges to `0` at infinity. -/
theorem tendsto_ex64Sigma_zero : Tendsto ex64Sigma atTop (𝓝 0) :=
  squeeze_zero (fun n ↦ (ex64Sigma_mem_Ioo n).1.le)
    (fun n ↦ by
      rw [ex64Sigma_def, div_le_iff₀ (by positivity)]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      calc (1 / 200 : ℝ) ≤ 1 := by norm_num
        _ = (1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) := (one_div_mul_cancel (by positivity)).symm
        _ ≤ (1 / ((n : ℝ) + 1)) * (3 * (n : ℝ) + 25000) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    tendsto_one_div_add_atTop_nhds_zero_nat
/-- The anchoring schedule `ex64Sigma` is not summable on `ℕ`. -/
theorem not_summable_ex64Sigma : ¬ Summable ex64Sigma := by
  intro hsum
  have hshift : Summable (fun k : ℕ ↦ ex64Sigma (k + 1)) := (summable_nat_add_iff 1).mpr hsum
  have hcomp : Summable (fun k : ℕ ↦ (1 / (200 * 25003) : ℝ) * (1 / ((k + 1 : ℕ) : ℝ))) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ by
        rw [ex64Sigma_def, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]) hshift
  have hharm1 : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ)) := by
    simpa [← mul_assoc] using hcomp.mul_left (200 * 25003 : ℝ)
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hharm1)
/-- The partial sums $\sum_{n=1}^N \sigma_n$ of `ex64Sigma` diverge to $+\infty$. -/
theorem tendsto_sum_Icc_ex64Sigma_atTop :
    Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, ex64Sigma n) atTop atTop := by
  have hnot : ¬ Summable (fun k : ℕ ↦ ex64Sigma (k + 1)) :=
    fun h ↦ not_summable_ex64Sigma ((summable_nat_add_iff 1).mp h)
  refine (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun k ↦ (ex64Sigma_mem_Ioo (k + 1)).1.le) |>.mp hnot).congr fun N ↦ ?_
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Finset.sum_range_succ, ih, hIcc, Finset.sum_insert (by simp), add_comm]

/-- Concrete step-size perturbation schedule $c_n = 1 / (10n + 77)^2$ on `ℕ`. -/
def ex64Perturb (n : ℕ) : ℝ := 1 / (10 * (n : ℝ) + 77) ^ 2
/-- Definitional unfolding of `ex64Perturb`. -/
theorem ex64Perturb_def (n : ℕ) : ex64Perturb n = 1 / (10 * (n : ℝ) + 77) ^ 2 := by rfl
/-- Pointwise evaluation of `ex64Perturb`. -/
@[simp, grind =] theorem ex64Perturb_apply (n : ℕ) :
    ex64Perturb n = 1 / (10 * (n : ℝ) + 77) ^ 2 := by rfl
/-- Every term of `ex64Perturb` is nonnegative. -/
theorem ex64Perturb_nonneg (n : ℕ) : 0 ≤ ex64Perturb n := by rw [ex64Perturb_def]; positivity
/-- The perturbation schedule `ex64Perturb` is summable on `ℕ`. -/
theorem summable_ex64Perturb : Summable ex64Perturb := by
  refine Summable.of_nonneg_of_le ex64Perturb_nonneg (fun n ↦ ?_)
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two))
  rw [ex64Perturb_def]; refine one_div_le_one_div_of_le (by positivity) ?_
  have hle : ((n + 1 : ℕ) : ℝ) ≤ 10 * (n : ℝ) + 77 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]
/-- The shifted perturbation schedule `k ↦ ex64Perturb (k + 1)` is summable on `ℕ`. -/
theorem summable_ex64Perturb_shift : Summable (fun k : ℕ ↦ ex64Perturb (k + 1)) :=
  (summable_nat_add_iff 1).mpr summable_ex64Perturb
/-- Joint verification that the concrete parameters $\delta_0 = 1/101$, $\delta_1 = 2/201$,
$\bar{\beta} = 1/10$, $\bar{r} = 3/20$, $\bar{\vartheta} = 1/25$, `ex64Sigma`, and `ex64Perturb`
simultaneously satisfy all scalar step-size, inertial, anchoring, and perturbation hypotheses of
the self-adaptive forward-reflected-backward splitting methods. -/
theorem ex64_parameter_schedule_valid :
    (0 : ℝ) < 1 / 101 ∧ (0 : ℝ) < 2 / 201 ∧
    (1 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧
    (3 / 20 : ℝ) ∈ Set.Ioo (1 / 10 : ℝ) ((1 - 2 * (1 / 10 : ℝ)) / 2) ∧
    (1 / 25 : ℝ) ∈ Set.Ico (0 : ℝ) (min ((1 / 10 : ℝ) / 2) ((1 / 2 - (3 / 20 : ℝ)) / 2)) ∧
    ((∀ n ≥ 1, ex64Sigma n ∈ Set.Ioo (0 : ℝ) 1) ∧ Tendsto ex64Sigma atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, ex64Sigma n) atTop atTop) ∧
    ((∀ n ≥ 1, 0 ≤ ex64Perturb n) ∧ Summable (fun k ↦ ex64Perturb (k + 1))) :=
  ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, lt_min (by norm_num) (by norm_num)⟩,
    ⟨fun n _ ↦ ex64Sigma_mem_Ioo n, tendsto_ex64Sigma_zero, tendsto_sum_Icc_ex64Sigma_atTop⟩,
    ⟨fun n _ ↦ ex64Perturb_nonneg n, summable_ex64Perturb_shift⟩⟩

end SequenceSpaceL2

end

end Papers.arxiv_2208_06871
