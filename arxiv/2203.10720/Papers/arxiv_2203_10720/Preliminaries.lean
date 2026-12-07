module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Linear Convergence of
   Generalized Proximal Point Algorithms for Monotone Inclusion Problems", arXiv:2203.10720,
   https://arxiv.org/abs/2203.10720. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.QuasiFejer.Averaged
public import PaperLib.Optimization.QuasiFejer.MetricSubregularity
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

import PaperLib.Analysis.FixedPoint.TailConvergence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Preliminaries on Linear Convergence, Averaged Steps, Resolvents, and Cauchy Products

This module formalizes the convergence-rate characterizations from the introduction and all
operator, resolvent, norm-inequality, and series preliminaries of Hui Ouyang, *Linear Convergence of
Generalized Proximal Point Algorithms for Monotone Inclusion Problems* (`arXiv:2203.10720v2`),
under standard Lean axioms:

- **$R$-linear and $Q$-linear convergence rates** (`Optimization.ConvergesRLinearlyTo`,
  `ConvergesQLinearlyTo`), characterizing `Optimization.ConvergesRLinearlyTo` via extended-real and
  real `Filter.limsup` of $\|y_k - \bar{y}\|^{1/k}$, shifted-tail geometric rate criteria, and Fejér
  `Metric.infDist` contraction transfer, and defining the parameter-free strict-iterate $Q$-linear
  predicate `ConvergesQLinearlyTo` alongside its equivalence with
  `Optimization.ConvergesQLinearlyTo` and implication to `Optimization.ConvergesRLinearlyTo`.
- **Exact and inexact relaxed operator steps** (`krasnoselskiiAvg`, `inexactRelaxedStep`),
  connecting `IsNonexpansiveOn`, `Optimization.IsFirmlyNonexpansiveOn`, and
  `Optimization.IsAveragedOn` with one-step squared-distance and norm bounds relative to fixed
  points.
- **Maximally monotone resolvents and Hilbert-space projections**, including
  `Metric.nearestPointProj` membership and `Metric.infDist` identities, the repaired
  Minty–Bauschke–Combettes characterization of maximal monotonicity via $\mathrm{ran}(\mathrm{Id} +
  A) = H$ and firm nonexpansiveness of the resolvent (alongside compiling counterexamples to the
  $\mathrm{ran}\, A = H$ typo), $(1/2)$-averagedness and fixed-point characterizations of
  $J_{\gamma A}$, graph membership, and relaxed-resolvent descent inequalities.
- **Algebraic identities, convex-combination norm bounds, and convolved product series**
  (`one_sub_div_add_one_sq_sub_eq`, `one_sub_one_div_add_one_sq_le`,
  `norm_convexCombo_sq_le_of_norm_le` with its repaired equality characterization and $\lambda = 0$
  counterexample, `norm_convexCombo_sq_le_of_le_one_sub_sq`, `prodPrefix`, `convolvedProdSum`,
  `summable_and_tendsto_prodPrefix`, and `summable_convolvedProdSum_of_antitone`).

## Main declarations

- Convergence rates: `convergesRLinearlyTo_iff_ereal_limsup`,
  `convergesRLinearlyTo_iff_real_limsup`, `convergesRLinearlyTo_of_tail_geom`,
  `exists_mem_and_convergesRLinearlyTo_of_isFejerMonotone_tail_infDist`,
  `ConvergesQLinearlyTo`, `convergesQLinearlyTo_iff_real_limsup`,
  `convergesQLinearlyTo_iff_exists_eventually_le`,
  `convergesQLinearlyTo_iff_exists_optimization`, `ConvergesQLinearlyTo.convergesRLinearlyTo`.
- Nonexpansive and averaged steps: `inexactRelaxedStep`,
  `inexactRelaxedStep_eq_krasnoselskiiAvg_add`, `norm_inexactRelaxedStep_sub_le`,
  `norm_inexactRelaxedStep_sub_sq_le`.
- Resolvents and projections: `zeroSet_id_sub_eq_fixedPoints`,
  `nearestPointProj_mem_of_isClosed_convex`, `norm_sub_nearestPointProj_eq_infDist`,
  `inner_sub_nearestPointProj_le_zero`, `isFirmlyNonexpansive_nearestPointProj`,
  `norm_sub_nearestPointProj_zeroSet_eq_infDist`, `norm_sub_nearestPointProj_apply_eq_infDist`,
  `norm_nearestPointProj_apply_zero_eq_infDist`,
  `isMaximalMonotone_iff_setResolvent_firmlyNonexpansive_and_range_id_add`,
  `isMaximalMonotone_iff_isFirmlyNonexpansiveOn_range_id_add`,
  `counterexample_fact_cAMaximallymonotone_range`,
  `counterexample_fact_cAMaximallymonotone_range_hilbert`, `isAveragedOn_half_resolvent`,
  `zeroSet_id_sub_resolvent_eq_fixedPoints_and_zeroSet`, `resolvent_mem_graph`,
  `norm_relaxedResolvent_sub_sq_le`, `norm_inexactRelaxedResolvent_sub_sq_le`,
  `norm_resolvent_sub_sq_add_norm_sub_resolvent_sq_le`.
- Miscellany: `one_sub_div_add_one_sq_sub_eq`, `one_sub_one_div_add_one_sq_le`,
  `norm_convexCombo_sq_le_of_norm_le`, `norm_convexCombo_sq_eq_iff`,
  `norm_convexCombo_sq_eq_iff_of_pos`, `counterexample_uvINEQ_eq_at_lambda_zero`,
  `norm_convexCombo_sq_le_of_le_one_sub_sq`, `prodPrefix`, `convolvedProdSum`,
  `summable_and_tendsto_prodPrefix`, `summable_and_tendsto_prodPrefix_of_real_limsup`,
  `summable_convolvedProdSum_of_antitone`,
  `summable_convolvedProdSum_of_antitone_of_real_limsup`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2203.10720v2`):
-  (`main.tex:241–246`): `nearestPointProj_mem_of_isClosed_convex`,
  `norm_sub_nearestPointProj_eq_infDist`, `Optimization.ConvergesRLinearlyTo`,
  `convergesRLinearlyTo_iff_ereal_limsup`, `convergesRLinearlyTo_iff_real_limsup`,
  `ConvergesQLinearlyTo`, `convergesQLinearlyTo_iff_exists_optimization`.
-  (`main.tex:260–268`): `IsNonexpansiveOn`,
  `Optimization.IsFirmlyNonexpansiveOn`.
-  (`main.tex:271–274`): `Optimization.IsAveragedOn`,
  `Optimization.isAveragedOn_one_iff`, `krasnoselskiiAvg`,
  `Optimization.isAveragedOn_krasnoselskiiAvg_iff`, `inexactRelaxedStep`.
-  (`main.tex:278–293`, ,
  ): `Optimization.IsAveragedOn.norm_krasnoselskiiAvg_sub_sq_le`,
  `norm_inexactRelaxedStep_sub_sq_le`.
-  (`main.tex:295–318`): `norm_inexactRelaxedStep_sub_le`.
-  (`main.tex:325–334`): `MonotoneOperator.IsSetMonotone`,
  `MonotoneOperator.IsMaximalMonotone`.
-  (`main.tex:337–342`): `MonotoneOperator.setResolvent`,
  `MonotoneOperator.resolvent`.
-  (`main.tex:350–352`):
  `isMaximalMonotone_iff_setResolvent_firmlyNonexpansive_and_range_id_add`,
  `isMaximalMonotone_iff_isFirmlyNonexpansiveOn_range_id_add`,
  `counterexample_fact_cAMaximallymonotone_range`,
  `counterexample_fact_cAMaximallymonotone_range_hilbert`.
-  (`main.tex:357–366`, ):
  `isAveragedOn_half_resolvent`, `zeroSet_id_sub_resolvent_eq_fixedPoints_and_zeroSet`.
-  (`main.tex:368–373`): `resolvent_mem_graph`.
-  (`main.tex:378–384`): `norm_relaxedResolvent_sub_sq_le`,
  `norm_inexactRelaxedResolvent_sub_sq_le`.
-  (`main.tex:386–388`):
  `norm_resolvent_sub_sq_add_norm_sub_resolvent_sq_le`.
-  (`main.tex:397–402`): `one_sub_div_add_one_sq_sub_eq`.
-  (`main.tex:405–416`): `one_sub_one_div_add_one_sq_le`.
-  (`main.tex:419–479`, ,
  ): `norm_convexCombo_sq_le_of_norm_le`,
  `norm_convexCombo_sq_eq_iff`, `norm_convexCombo_sq_eq_iff_of_pos`,
  `counterexample_uvINEQ_eq_at_lambda_zero`, `norm_convexCombo_sq_le_of_le_one_sub_sq`.
-  (`main.tex:488–556`, ,
  ): `prodPrefix`, `convolvedProdSum`,
  `summable_and_tendsto_prodPrefix`, `summable_and_tendsto_prodPrefix_of_real_limsup`,
  `summable_convolvedProdSum_of_antitone`,
  `summable_convolvedProdSum_of_antitone_of_real_limsup`.

## Formalization Notes

Two statement discrepancies in Section 2 of `arXiv:2203.10720v2` are repaired with compiling
counterexamples:
1.  (`main.tex:350–352`, citing `[BC2017, Proposition 23.10]`):
   writes $D := \mathrm{ran}\, A$ instead of $D := \mathrm{ran}(\mathrm{Id} + A)$. For example,
   $A(x) = \{x / (1 + |x|)\}$ on $\mathbb{R}$ is maximally monotone with $\mathrm{dom}\, A =
   \mathbb{R}$, $\mathrm{zer}\, A = \{0\}$, and firmly nonexpansive resolvent, yet
   $\mathrm{ran}\, A = (-1, 1) \neq \mathbb{R}$ (`counterexample_fact_cAMaximallymonotone_range`;
   see also `counterexample_fact_cAMaximallymonotone_range_hilbert` on any nontrivial real Hilbert
   space). Repaired with $D := \mathrm{ran}(\mathrm{Id} + A)$ in
   `isMaximalMonotone_iff_setResolvent_firmlyNonexpansive_and_range_id_add`.
2. (i) (`main.tex:430`): states that for $\lambda \in [0, 1]$ equality holds
   if and only if $\|v\| = t \|u - v\|$. At $\lambda = 0$, the multiplier
   $\zeta = \frac{\lambda(1 - \lambda)}{t} + \frac{\lambda^2}{1 + t}$ vanishes and both sides equal
   $\|u\|^2$ even when $\|v\| < t \|u - v\|$ (`counterexample_uvINEQ_eq_at_lambda_zero`). Repaired
   as $\lambda = 0 \vee \|v\| = t \|u - v\|$ in `norm_convexCombo_sq_eq_iff` (and
   $\|v\| = t \|u - v\|$ for $\lambda \in (0, 1]$ in `norm_convexCombo_sq_eq_iff_of_pos`).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2203_10720

/-! ### Extended-Real `limsup` Helpers and Convergence Rates -/

section LimsupHelpers

private lemma ereal_limsup_lt_coe_iff_exists_eventually_le {u : ℕ → ℝ} {c : ℝ} :
    Filter.limsup (fun k : ℕ ↦ (u k : EReal)) atTop < (c : EReal) ↔
      ∃ r < c, ∀ᶠ k : ℕ in atTop, u k ≤ r := by
  constructor
  · intro hlt
    generalize hM : Filter.limsup (fun k : ℕ ↦ (u k : EReal)) atTop = M at hlt
    have hex : ∃ r : ℝ, r < c ∧ M < (r : EReal) := by
      induction M using EReal.rec with
      | bot => exact ⟨c - 1, by linarith, EReal.bot_lt_coe (c - 1)⟩
      | coe m =>
        have hmc : m < c := EReal.coe_lt_coe_iff.mp hlt
        exact ⟨(m + c) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      | top => exact absurd hlt (not_lt_of_ge le_top)
    obtain ⟨r, hrc, hMr⟩ := hex
    rw [← hM] at hMr
    refine ⟨r, hrc, ?_⟩
    have hev := Filter.eventually_lt_of_limsup_lt hMr (isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)
    exact hev.mono fun k hk ↦ (EReal.coe_lt_coe_iff.mp hk).le
  · rintro ⟨r, hrc, hev⟩
    have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ (u k : EReal)) :=
      IsCoboundedUnder.of_frequently_ge
        (Eventually.of_forall fun _ ↦ (bot_le : (⊥ : EReal) ≤ _)).frequently
    have hle : Filter.limsup (fun k : ℕ ↦ (u k : EReal)) atTop ≤ (r : EReal) :=
      Filter.limsup_le_of_le hcobdd (hev.mono fun k hk ↦ EReal.coe_le_coe_iff.mpr hk)
    exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr hrc)

private lemma ereal_limsup_lt_coe_iff_real {u : ℕ → ℝ} (hu : ∀ᶠ k : ℕ in atTop, 0 ≤ u k)
    {c : ℝ} :
    Filter.limsup (fun k : ℕ ↦ (u k : EReal)) atTop < (c : EReal) ↔
      IsBoundedUnder (· ≤ ·) atTop u ∧ Filter.limsup u atTop < c := by
  rw [ereal_limsup_lt_coe_iff_exists_eventually_le]
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop u :=
    IsCoboundedUnder.of_frequently_ge hu.frequently
  constructor
  · rintro ⟨r, hrc, hev⟩
    exact ⟨isBoundedUnder_of_eventually_le hev, (Filter.limsup_le_of_le hcobdd hev).trans_lt hrc⟩
  · rintro ⟨hbdd, hlt⟩
    refine ⟨(Filter.limsup u atTop + c) / 2, by linarith, ?_⟩
    exact (Filter.eventually_lt_of_limsup_lt (by linarith) hbdd).mono fun _ hk ↦ hk.le

private lemma ereal_limsup_lt_one_iff_real {u : ℕ → ℝ} (hu : ∀ᶠ k : ℕ in atTop, 0 ≤ u k) :
    Filter.limsup (fun k : ℕ ↦ (u k : EReal)) atTop < 1 ↔
      IsBoundedUnder (· ≤ ·) atTop u ∧ Filter.limsup u atTop < 1 := by
  simpa using ereal_limsup_lt_coe_iff_real hu (c := 1)

end LimsupHelpers

section ConvergenceRates

/-- Shifted-tail geometric bound criterion for $R$-linear convergence: if
$\|y_k - \bar{y}\| \le C \mu^{k - K}$ for all $k \ge K$ with $C \ge 0$ and $\mu \in [0, 1)$, then
`Optimization.ConvergesRLinearlyTo y yBar` holds. -/
theorem convergesRLinearlyTo_of_tail_geom {E : Type*} [SeminormedAddCommGroup E]
    {y : ℕ → E} {yBar : E}
    (h : ∃ C ≥ (0 : ℝ), ∃ μ ∈ Set.Ico (0 : ℝ) 1, ∃ K : ℕ,
      ∀ k ≥ K, ‖y k - yBar‖ ≤ C * μ ^ (k - K)) :
    Optimization.ConvergesRLinearlyTo y yBar := by
  obtain ⟨C, hC0, μ, ⟨hμ0, hμ1⟩, K, hbound⟩ := h
  let μ' : ℝ := max μ (1 / 2)
  have hμ'0 : 0 < μ' := by dsimp [μ']; positivity
  have hμ'1 : μ' < 1 := max_lt hμ1 (by norm_num)
  let C' : ℝ := (C + 1) / μ' ^ K
  have hC'0 : 0 < C' := div_pos (by linarith) (pow_pos hμ'0 K)
  refine Optimization.convergesRLinearlyTo_iff.mpr ⟨μ', ⟨hμ'0, hμ'1⟩, C', hC'0, K, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  have hpow : μ ^ (k - K) ≤ μ' ^ (k - K) := pow_le_pow_left₀ hμ0 (le_max_left _ _) (k - K)
  have hk_split : μ' ^ k = μ' ^ K * μ' ^ (k - K) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  calc ‖y k - yBar‖
      ≤ C * μ ^ (k - K) := hbound k hk
    _ ≤ (C + 1) * μ' ^ (k - K) := by nlinarith [pow_nonneg hμ'0.le (k - K)]
    _ = C' * μ' ^ k := by
        dsimp only [C']
        rw [hk_split, div_mul_eq_mul_div, mul_left_comm,
          mul_div_cancel_left₀ _ (pow_pos hμ'0 K).ne']

/-- Extended-real `Filter.limsup` characterization of `Optimization.ConvergesRLinearlyTo`:
$y$ converges $R$-linearly to $\bar{y}$ if and only if $y_k \to \bar{y}$ strongly and
$\limsup_{k \to \infty} \|y_k - \bar{y}\|^{1/k} < 1$ in `EReal`. -/
theorem convergesRLinearlyTo_iff_ereal_limsup {E : Type*} [SeminormedAddCommGroup E]
    {y : ℕ → E} {yBar : E} :
    Optimization.ConvergesRLinearlyTo y yBar ↔
      Tendsto y atTop (𝓝 yBar) ∧
        Filter.limsup (fun k : ℕ ↦ ((‖y k - yBar‖ ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : EReal))
          atTop < 1 := by
  constructor
  · intro hy
    refine ⟨hy.tendsto, ereal_limsup_lt_coe_iff_exists_eventually_le.mpr ?_⟩
    obtain ⟨μ, ⟨hμ0, hμ1⟩, C, hC0, K, hbound⟩ := Optimization.convergesRLinearlyTo_iff.mp hy
    refine ⟨(μ + 1) / 2, by linarith, ?_⟩
    exact eventually_rpow_inv_le_of_tail_geom (N := K) (C := C) (r := μ)
      (fun _ _ ↦ norm_nonneg _) hC0 hμ0.le (by linarith) fun k hk ↦ by
        have hle := hbound k hk
        rw [dist_eq_norm] at hle
        exact hle.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hμ0.le hμ1.le (Nat.sub_le k K)) hC0.le)
  · rintro ⟨-, hlim⟩
    obtain ⟨r, hr1, hev⟩ :=
      (ereal_limsup_lt_coe_iff_exists_eventually_le (c := 1)).mp (by rwa [EReal.coe_one])
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    let μ : ℝ := max r (1 / 2)
    have hμ0 : 0 < μ := by dsimp [μ]; positivity
    have hμ1 : μ < 1 := max_lt hr1 (by norm_num)
    refine Optimization.convergesRLinearlyTo_iff.mpr
      ⟨μ, ⟨hμ0, hμ1⟩, 1, zero_lt_one, max K 1, fun k hk ↦ ?_⟩
    rw [dist_eq_norm, one_mul]
    have hkK : K ≤ k := (le_max_left K 1).trans hk
    have hk1 : 1 ≤ k := (le_max_right K 1).trans hk
    have hrpow : ‖y k - yBar‖ ^ ((1 : ℝ) / (k : ℝ)) ≤ μ := (hK k hkK).trans (le_max_left r _)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hrpow (Nat.cast_nonneg k)
    rwa [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)),
      Real.rpow_one, Real.rpow_natCast] at hpow

private lemma isBoundedUnder_norm_sub_rpow_inv_of_tendsto {E : Type*} [SeminormedAddCommGroup E]
    {y : ℕ → E} {yBar : E} (hy : Tendsto y atTop (𝓝 yBar)) :
    IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ ‖y k - yBar‖ ^ ((1 : ℝ) / (k : ℝ))) := by
  have hnorm : Tendsto (fun k : ℕ ↦ ‖y k - yBar‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hy
  have hev1 : ∀ᶠ k : ℕ in atTop, ‖y k - yBar‖ ≤ 1 :=
    ((tendsto_order.mp hnorm).2 1 zero_lt_one).mono fun _ hk ↦ hk.le
  refine isBoundedUnder_of_eventually_le (a := 1) ?_
  filter_upwards [hev1, eventually_ge_atTop 1] with k hk_le _
  have hexp_nn : 0 ≤ (1 : ℝ) / (k : ℝ) := by positivity
  exact (Real.rpow_le_rpow (norm_nonneg _) hk_le hexp_nn).trans_eq (Real.one_rpow _)

/-- Equivalence between `Optimization.ConvergesRLinearlyTo` and the real-valued `Filter.limsup`
condition, since strong convergence $y_k \to \bar{y}$ forces $\|y_k - \bar{y}\|^{1/k}$ to be
bounded above and nonnegative. -/
theorem convergesRLinearlyTo_iff_real_limsup {E : Type*} [SeminormedAddCommGroup E]
    {y : ℕ → E} {yBar : E} :
    Optimization.ConvergesRLinearlyTo y yBar ↔
      Tendsto y atTop (𝓝 yBar) ∧
        Filter.limsup (fun k : ℕ ↦ ‖y k - yBar‖ ^ ((1 : ℝ) / (k : ℝ))) atTop < 1 := by
  rw [convergesRLinearlyTo_iff_ereal_limsup]
  refine and_congr_right fun hy ↦ ?_
  rw [ereal_limsup_lt_one_iff_real
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isBoundedUnder_norm_sub_rpow_inv_of_tendsto hy, h⟩⟩

/-- In a complete normed space, if $x$ is Fejér monotone with respect to a nonempty closed set $C$
and satisfies $\mathrm{infDist}(x_{k+1}, C) \le \mu\,\mathrm{infDist}(x_k, C)$ for all $k \ge K$
with $\mu \in [0, 1)$, then $x$ converges $R$-linearly to some $\hat{x} \in C$ with root-rate
`limsup` at most $\mu$ and quantitative tail bound
$\|x_k - \hat{x}\| \le 2 \mu^{k - K} \mathrm{infDist}(x_K, C)$. -/
theorem exists_mem_and_convergesRLinearlyTo_of_isFejerMonotone_tail_infDist
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {C : Set E} {x : ℕ → E}
    (hC : C.Nonempty) (hC_closed : IsClosed C) (hx : Metric.IsFejerMonotone C x)
    {K : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hcontr : ∀ k ≥ K, Metric.infDist (x (k + 1)) C ≤ μ * Metric.infDist (x k) C) :
    ∃ xHat ∈ C, Optimization.ConvergesRLinearlyTo x xHat ∧
      (∀ k ≥ K, ‖x k - xHat‖ ≤ 2 * μ ^ (k - K) * Metric.infDist (x K) C) ∧
      Filter.limsup (fun k : ℕ ↦ ((‖x k - xHat‖ ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : EReal)) atTop ≤
        (μ : EReal) := by
  obtain ⟨xHat, hxHat_mem, hxHat_lim, hbound⟩ :=
    hx.exists_mem_and_dist_le_two_mul_pow hC hC_closed hμ0 hμ1 hcontr
  have hnorm_bound : ∀ k ≥ K, ‖x k - xHat‖ ≤ 2 * μ ^ (k - K) * Metric.infDist (x K) C := by
    intro k hk
    simpa [dist_eq_norm] using hbound k hk
  have hrlin : Optimization.ConvergesRLinearlyTo x xHat :=
    convergesRLinearlyTo_of_tail_geom ⟨2 * Metric.infDist (x K) C,
      mul_nonneg zero_le_two Metric.infDist_nonneg, μ, ⟨hμ0, hμ1⟩, K, fun k hk ↦ by
        linarith [hnorm_bound k hk]⟩
  refine ⟨xHat, hxHat_mem, hrlin, hnorm_bound, ?_⟩
  refine le_of_forall_gt_imp_ge_of_dense fun q hq ↦ ?_
  induction q using EReal.rec with
  | bot => exact absurd hq (not_lt_bot)
  | top => exact le_top
  | coe r' =>
    have hμr' : μ < r' := EReal.coe_lt_coe_iff.mp hq
    have hev := eventually_rpow_inv_le_of_tail_geom (N := K)
      (C := 2 * Metric.infDist (x K) C + 1) (r := μ) (r' := r')
      (fun _ _ ↦ norm_nonneg _)
      (by linarith [Metric.infDist_nonneg (x := x K) (s := C)]) hμ0 hμr' fun k hk ↦
        (hnorm_bound k hk).trans (by nlinarith [pow_nonneg hμ0 (k - K)])
    have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
        (fun k : ℕ ↦ ((‖x k - xHat‖ ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : EReal)) :=
      IsCoboundedUnder.of_frequently_ge
        (Eventually.of_forall fun _ ↦ (bot_le : (⊥ : EReal) ≤ _)).frequently
    exact Filter.limsup_le_of_le hcobdd (hev.mono fun k hk ↦ EReal.coe_le_coe_iff.mpr hk)

/-- A sequence $y : \mathbb{N} \to E$ in a normed group *converges $Q$-linearly to
$\bar{y} \in E$* in the strict-iterate ratio-`limsup` sense if $y_k \to \bar{y}$ strongly,
$y_k \neq \bar{y}$ for every $k \in \mathbb{N}$, and
$\limsup_{k \to \infty} \frac{\|y_{k+1} - \bar{y}\|}{\|y_k - \bar{y}\|} < 1$ in `EReal`. -/
def ConvergesQLinearlyTo {E : Type*} [NormedAddCommGroup E] (y : ℕ → E) (yBar : E) : Prop :=
  Tendsto y atTop (𝓝 yBar) ∧ (∀ k : ℕ, y k ≠ yBar) ∧
    Filter.limsup (fun k : ℕ ↦ (((‖y (k + 1) - yBar‖ / ‖y k - yBar‖) : ℝ) : EReal)) atTop < 1

/-- Definitional unfolding of `ConvergesQLinearlyTo`. -/
theorem convergesQLinearlyTo_def {E : Type*} [NormedAddCommGroup E] (y : ℕ → E) (yBar : E) :
    ConvergesQLinearlyTo y yBar =
      (Tendsto y atTop (𝓝 yBar) ∧ (∀ k : ℕ, y k ≠ yBar) ∧
        Filter.limsup (fun k : ℕ ↦ (((‖y (k + 1) - yBar‖ / ‖y k - yBar‖) : ℝ) : EReal))
          atTop < 1) :=
  rfl

@[simp, grind =]
theorem convergesQLinearlyTo_iff {E : Type*} [NormedAddCommGroup E] {y : ℕ → E} {yBar : E} :
    ConvergesQLinearlyTo y yBar ↔
      Tendsto y atTop (𝓝 yBar) ∧ (∀ k : ℕ, y k ≠ yBar) ∧
        Filter.limsup (fun k : ℕ ↦ (((‖y (k + 1) - yBar‖ / ‖y k - yBar‖) : ℝ) : EReal))
          atTop < 1 :=
  Iff.rfl

/-- Real-`limsup` characterization of `ConvergesQLinearlyTo` with explicit `IsBoundedUnder` guard
on the ratio sequence $\|y_{k+1} - \bar{y}\| / \|y_k - \bar{y}\|$. -/
theorem convergesQLinearlyTo_iff_real_limsup {E : Type*} [NormedAddCommGroup E]
    {y : ℕ → E} {yBar : E} :
    ConvergesQLinearlyTo y yBar ↔
      Tendsto y atTop (𝓝 yBar) ∧ (∀ k : ℕ, y k ≠ yBar) ∧
        IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ ‖y (k + 1) - yBar‖ / ‖y k - yBar‖) ∧
        Filter.limsup (fun k : ℕ ↦ ‖y (k + 1) - yBar‖ / ‖y k - yBar‖) atTop < 1 := by
  rw [convergesQLinearlyTo_iff,
    ereal_limsup_lt_one_iff_real
      (Eventually.of_forall fun _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _))]

private lemma norm_sub_le_mul_pow_of_step {E : Type*} [SeminormedAddCommGroup E]
    {y : ℕ → E} {yBar : E} {μ : ℝ} (hμ0 : 0 ≤ μ) {K : ℕ}
    (hstep : ∀ k ≥ K, ‖y (k + 1) - yBar‖ ≤ μ * ‖y k - yBar‖) :
    ∀ k ≥ K, ‖y k - yBar‖ ≤ ‖y K - yBar‖ * μ ^ (k - K) := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    calc ‖y (K + d + 1) - yBar‖
        ≤ μ * ‖y (K + d) - yBar‖ := hstep (K + d) (Nat.le_add_right K d)
      _ ≤ μ * (‖y K - yBar‖ * μ ^ d) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_add_right K d)) hμ0
      _ = ‖y K - yBar‖ * μ ^ (d + 1) := by rw [pow_succ']; ring

/-- Eventual contraction-factor characterization of `ConvergesQLinearlyTo`: $y$ converges
$Q$-linearly to $\bar{y}$ if and only if $y_k \neq \bar{y}$ for all $k$ and there exist
$\mu \in [0, 1)$ and $K \in \mathbb{N}$ such that $\|y_{k+1} - \bar{y}\| \le \mu \|y_k - \bar{y}\|$
for all $k \ge K$. -/
theorem convergesQLinearlyTo_iff_exists_eventually_le {E : Type*} [NormedAddCommGroup E]
    {y : ℕ → E} {yBar : E} :
    ConvergesQLinearlyTo y yBar ↔
      (∀ k : ℕ, y k ≠ yBar) ∧
        ∃ μ ∈ Set.Ico (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K, ‖y (k + 1) - yBar‖ ≤ μ * ‖y k - yBar‖ := by
  rw [convergesQLinearlyTo_iff]
  constructor
  · rintro ⟨-, hne, hlim⟩
    obtain ⟨r, hr1, hev⟩ :=
      (ereal_limsup_lt_coe_iff_exists_eventually_le (c := 1)).mp (by simpa using hlim)
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    let μ : ℝ := max r 0
    have hμ_mem : μ ∈ Set.Ico (0 : ℝ) 1 := ⟨le_max_right r 0, max_lt hr1 zero_lt_one⟩
    refine ⟨hne, μ, hμ_mem, K, fun k hk ↦ ?_⟩
    have hpos : 0 < ‖y k - yBar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne k))
    have hdiv : ‖y (k + 1) - yBar‖ / ‖y k - yBar‖ ≤ μ := (hK k hk).trans (le_max_left r 0)
    exact (div_le_iff₀ hpos).mp hdiv
  · rintro ⟨hne, μ, ⟨hμ0, hμ1⟩, K, hstep⟩
    have htail := norm_sub_le_mul_pow_of_step hμ0 hstep
    have hrlin : Optimization.ConvergesRLinearlyTo y yBar :=
      convergesRLinearlyTo_of_tail_geom ⟨‖y K - yBar‖, norm_nonneg _, μ, ⟨hμ0, hμ1⟩, K, htail⟩
    refine ⟨hrlin.tendsto, hne, ?_⟩
    refine (ereal_limsup_lt_coe_iff_exists_eventually_le (c := 1)).mpr ⟨μ, hμ1, ?_⟩
    filter_upwards [eventually_ge_atTop K] with k hk
    have hpos : 0 < ‖y k - yBar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne k))
    exact (div_le_iff₀ hpos).mpr (hstep k hk)

/-- Equivalence between the strict-iterate ratio-`limsup` predicate `ConvergesQLinearlyTo` and
strict iterate non-coincidence paired with `Optimization.ConvergesQLinearlyTo`. -/
theorem convergesQLinearlyTo_iff_exists_optimization {E : Type*} [NormedAddCommGroup E]
    {y : ℕ → E} {yBar : E} :
    ConvergesQLinearlyTo y yBar ↔
      (∀ k : ℕ, y k ≠ yBar) ∧ ∃ r : ℝ, Optimization.ConvergesQLinearlyTo y yBar r := by
  rw [convergesQLinearlyTo_iff_exists_eventually_le]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨μ, ⟨hμ0, hμ1⟩, K, hstep⟩
    let r : ℝ := max μ (1 / 2)
    have hr0 : 0 < r := by dsimp [r]; positivity
    have hr1 : r < 1 := max_lt hμ1 (by norm_num)
    refine ⟨r, Optimization.convergesQLinearlyTo_iff.mpr ⟨hr0, hr1, eventually_atTop.mpr ⟨K, ?_⟩⟩⟩
    intro k hk
    simpa only [dist_eq_norm] using
      (hstep k hk).trans (mul_le_mul_of_nonneg_right (le_max_left μ _) (norm_nonneg _))
  · rintro ⟨r, hr⟩
    obtain ⟨hr0, hr1, hev⟩ := Optimization.convergesQLinearlyTo_iff.mp hr
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    exact ⟨r, ⟨hr0.le, hr1⟩, K, fun k hk ↦ by simpa only [dist_eq_norm] using hK k hk⟩

/-- Every sequence converging $Q$-linearly to $\bar{y}$ also converges $R$-linearly to $\bar{y}$. -/
theorem ConvergesQLinearlyTo.convergesRLinearlyTo {E : Type*} [NormedAddCommGroup E]
    {y : ℕ → E} {yBar : E} (h : ConvergesQLinearlyTo y yBar) :
    Optimization.ConvergesRLinearlyTo y yBar := by
  obtain ⟨_, r, hr⟩ := convergesQLinearlyTo_iff_exists_optimization.mp h
  exact hr.convergesRLinearlyTo

end ConvergenceRates

/-! ### Section 2.1: Nonexpansive and Averaged Operators -/

section NonexpansiveAndAveraged

section ModuleStep

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Inexact relaxed operator step $z_x = (1 - \lambda) x + \lambda T(x) + \eta e$ with relaxation
parameter $\lambda \in \mathbb{R}$, error weight $\eta \in \mathbb{R}$, and error vector
$e \in E$. -/
def inexactRelaxedStep (lam η : ℝ) (T : E → E) (x e : E) : E :=
  (1 - lam) • x + lam • T x + η • e

/-- Definitional unfolding of `inexactRelaxedStep`. -/
theorem inexactRelaxedStep_def (lam η : ℝ) (T : E → E) :
    inexactRelaxedStep lam η T = fun x e ↦ (1 - lam) • x + lam • T x + η • e :=
  rfl

@[simp, grind =]
theorem inexactRelaxedStep_apply (lam η : ℝ) (T : E → E) (x e : E) :
    inexactRelaxedStep lam η T x e = (1 - lam) • x + lam • T x + η • e :=
  rfl

/-- Decomposition $z_x = y_x + \eta e$ relating `inexactRelaxedStep` to `krasnoselskiiAvg`. -/
theorem inexactRelaxedStep_eq_krasnoselskiiAvg_add (lam η : ℝ) (T : E → E) (x e : E) :
    inexactRelaxedStep lam η T x e = krasnoselskiiAvg lam T x + η • e :=
  rfl

/-- With zero error vector $e = 0$, `inexactRelaxedStep` reduces to `krasnoselskiiAvg`. -/
theorem inexactRelaxedStep_zero_right (lam η : ℝ) (T : E → E) (x : E) :
    inexactRelaxedStep lam η T x 0 = krasnoselskiiAvg lam T x := by
  simp

end ModuleStep

section NormedStep

/-- Norm bound for an inexact relaxed step under relative step-error control: if $\eta \ge 0$,
$\varepsilon \ge 0$, $\eta \varepsilon < 1$, $\|e\| \le \varepsilon \|x - z_x\|$, and
$\|y_x - \bar{x}\| \le \beta \|x - \bar{x}\|$ where $y_x = `krasnoselskiiAvg`(\lambda, T, x)$, then
$\|z_x - \bar{x}\| \le \frac{\beta + \eta \varepsilon}{1 - \eta \varepsilon} \|x - \bar{x}\|$. -/
theorem norm_inexactRelaxedStep_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {lam η ε β : ℝ} {T : E → E} {x e xBar : E}
    (hη : 0 ≤ η) (hε : 0 ≤ ε) (hηε : η * ε < 1)
    (he : ‖e‖ ≤ ε * ‖x - inexactRelaxedStep lam η T x e‖)
    (hy : ‖krasnoselskiiAvg lam T x - xBar‖ ≤ β * ‖x - xBar‖) :
    ‖inexactRelaxedStep lam η T x e - xBar‖ ≤
      (β + η * ε) / (1 - η * ε) * ‖x - xBar‖ := by
  set yx : E := krasnoselskiiAvg lam T x
  set zx : E := inexactRelaxedStep lam η T x e
  have htri1 : ‖zx - xBar‖ ≤ ‖yx - xBar‖ + η * ‖e‖ := by
    have hdecomp : zx - xBar = (yx - xBar) + η • e := by
      simp only [zx, yx, inexactRelaxedStep_eq_krasnoselskiiAvg_add]
      abel
    rw [hdecomp]
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul_of_nonneg hη])
  have hηe : η * ‖e‖ ≤ η * ε * ‖x - zx‖ := by
    have hmul := mul_le_mul_of_nonneg_left he hη
    rwa [← mul_assoc] at hmul
  have htri2 : ‖x - zx‖ ≤ ‖x - xBar‖ + ‖zx - xBar‖ := by
    calc ‖x - zx‖ = ‖(x - xBar) - (zx - xBar)‖ := by abel_nf
      _ ≤ ‖x - xBar‖ + ‖zx - xBar‖ := norm_sub_le _ _
  have hcomb : ‖zx - xBar‖ ≤ β * ‖x - xBar‖ + η * ε * (‖x - xBar‖ + ‖zx - xBar‖) := by
    have hηε_nn : 0 ≤ η * ε := mul_nonneg hη hε
    linarith [mul_le_mul_of_nonneg_left htri2 hηε_nn]
  have hpos : 0 < 1 - η * ε := sub_pos.mpr hηε
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

end NormedStep

section InnerProductStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One-step squared-distance inequality for the inexact relaxed step
$z_x = (1 - \lambda)x + \lambda T x + \eta e$ of an $\alpha$-averaged operator $T : H \to H$ with
$\lambda \ge 0$, $\eta \ge 0$, and $\bar{x} \in \mathrm{Fix}\, T$:
$\|z_x - \bar{x}\|^2 \le \|x - \bar{x}\|^2 - \lambda(1/\alpha - \lambda)\|x - T x\|^2
+ \eta \|e\| (2 \|y_x - \bar{x}\| + \eta \|e\|)$. -/
theorem norm_inexactRelaxedStep_sub_sq_le {α lam η : ℝ} {T : H → H}
    (hT : Optimization.IsAveragedOn α Set.univ T) (hlam : 0 ≤ lam) (hη : 0 ≤ η) (x e : H)
    {xBar : H} (hxBar : xBar ∈ Function.fixedPoints T) :
    ‖inexactRelaxedStep lam η T x e - xBar‖ ^ 2 ≤
      ‖x - xBar‖ ^ 2 - lam * (1 / α - lam) * ‖x - T x‖ ^ 2 +
        η * ‖e‖ * (2 * ‖krasnoselskiiAvg lam T x - xBar‖ + η * ‖e‖) := by
  set yx : H := krasnoselskiiAvg lam T x
  have htri : ‖inexactRelaxedStep lam η T x e - xBar‖ ≤ ‖yx - xBar‖ + η * ‖e‖ := by
    have hdecomp : inexactRelaxedStep lam η T x e - xBar = (yx - xBar) + η • e := by
      simp only [yx, inexactRelaxedStep_eq_krasnoselskiiAvg_add]
      abel
    rw [hdecomp]
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul_of_nonneg hη])
  have hsq : ‖inexactRelaxedStep lam η T x e - xBar‖ ^ 2 ≤ (‖yx - xBar‖ + η * ‖e‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hyx := hT.norm_krasnoselskiiAvg_sub_sq_le hlam x hxBar
  linarith [show (‖yx - xBar‖ + η * ‖e‖) ^ 2 =
    ‖yx - xBar‖ ^ 2 + η * ‖e‖ * (2 * ‖yx - xBar‖ + η * ‖e‖) by ring]

end InnerProductStep

end NonexpansiveAndAveraged

/-! ### Section 2.2: Resolvent of Monotone Operators and Hilbert Projections -/

section ResolventAndProjections

/-- For any single-valued operator $T : H \to H$ on an additive group, the zero set of
$\mathrm{Id} - T$ equals $\mathrm{Fix}\, T$. -/
theorem zeroSet_id_sub_eq_fixedPoints {H : Type*} [AddGroup H] (T : H → H) :
    MonotoneOperator.zeroSet (MonotoneOperator.ofFun (fun x ↦ x - T x)) =
      Function.fixedPoints T := by
  ext x
  simp [Function.mem_fixedPoints, Function.IsFixedPt, sub_eq_zero, eq_comm]

section InnerProductValues

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- General inner-product-space counterexample to the $\mathrm{ran}\, A = H$ misprint: on any
nontrivial real inner product space $H$, the zero operator $A(x) = \{0\}$ is maximally monotone with
nonempty domain and zero set and identity resolvent, yet $\mathrm{ran}\, A = \{0\} \neq H$. -/
theorem counterexample_fact_cAMaximallymonotone_range_hilbert [Nontrivial H] :
    ∃ A : H → Set H,
      MonotoneOperator.IsMaximalMonotone A ∧
      (MonotoneOperator.effectiveDomain A).Nonempty ∧
      (MonotoneOperator.zeroSet A).Nonempty ∧
      (∀ y : H, MonotoneOperator.setResolvent A 1 y = {y}) ∧
      IsFirmlyNonexpansive (id : H → H) ∧
      MonotoneOperator.operatorRange A ≠ Set.univ := by
  let A : H → Set H := MonotoneOperator.ofFun (fun _ : H ↦ (0 : H))
  have hA : MonotoneOperator.IsMaximalMonotone A := MonotoneOperator.isMaximalMonotone_zero
  refine ⟨A, hA, ⟨0, by simp [A]⟩, ⟨0, by simp [A]⟩, fun y ↦ ?_,
    by rw [← Optimization.isFirmlyNonexpansiveOn_univ_iff]
       exact fun _ _ _ _ ↦ by simp, ?_⟩
  · ext x
    simp [A, eq_comm]
  · intro hran
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hmem : v ∈ MonotoneOperator.operatorRange A := hran.symm ▸ Set.mem_univ v
    obtain ⟨_, hx⟩ := hmem
    exact hv hx

end InnerProductValues

/-- Counterexample on $\mathbb{R}$ to the $\mathrm{ran}\, A = H$ misprint in the resolvent
characterization of maximal monotonicity: $A(x) = \{x / (1 + |x|)\}$ is maximally monotone on
$\mathbb{R}$ with $\mathrm{dom}\, A = \mathbb{R}$, singleton zero set $\mathrm{zer}\, A = \{0\}$,
and single-valued firmly nonexpansive resolvent, yet $\mathrm{ran}\, A \neq \mathbb{R}$. -/
theorem counterexample_fact_cAMaximallymonotone_range :
    ∃ A : ℝ → Set ℝ,
      MonotoneOperator.IsMaximalMonotone A ∧
      (MonotoneOperator.effectiveDomain A).Nonempty ∧
      MonotoneOperator.zeroSet A = {0} ∧
      (∃ T : ℝ → ℝ, (∀ y, MonotoneOperator.setResolvent A 1 y = {T y}) ∧
        IsFirmlyNonexpansive T) ∧
      MonotoneOperator.operatorRange A ≠ Set.univ := by
  let f : ℝ → ℝ := fun x ↦ x / (1 + |x|)
  have hf_pos : ∀ x : ℝ, 0 < 1 + |x| := fun x ↦ by linarith [abs_nonneg x]
  have hf_mono_ord : Monotone f := by
    intro x y hxy
    dsimp only [f]
    rw [div_le_div_iff₀ (hf_pos x) (hf_pos y)]
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy]; nlinarith
    · have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := by linarith
      subst hx0; subst hy0; simp
    · rw [abs_of_nonpos hx, abs_of_nonneg hy]; nlinarith
    · rw [abs_of_nonpos hx, abs_of_nonpos hy]; nlinarith
  have hinner_real : ∀ a b : ℝ, ⟪a, b⟫_ℝ = a * b := fun a b ↦ by
    calc ⟪a, b⟫_ℝ = ⟪a • (1 : ℝ), b • (1 : ℝ)⟫_ℝ := by simp
      _ = a * (b * ⟪(1 : ℝ), (1 : ℝ)⟫_ℝ) := by rw [real_inner_smul_left, real_inner_smul_right]
      _ = a * b := by rw [real_inner_self_eq_norm_sq, norm_one]; ring
  have hf_mono : IsMonotoneOperator f := by
    rw [isMonotoneOperator_iff]
    intro x y
    rw [hinner_real]
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf_mono_ord hxy)) (sub_nonpos.mpr hxy)
    · exact mul_nonneg (sub_nonneg.mpr (hf_mono_ord hyx)) (sub_nonneg.mpr hyx)
  have hf_cont : Continuous f :=
    continuous_id.div (continuous_const.add continuous_abs) fun x ↦ (hf_pos x).ne'
  have hA : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun f) :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hf_mono hf_cont
  refine ⟨MonotoneOperator.ofFun f, hA, ⟨0, by simp⟩, ?_,
    ⟨MonotoneOperator.resolvent (MonotoneOperator.ofFun f) 1,
      hA.setResolvent_eq_singleton_resolvent zero_lt_one,
      hA.isFirmlyNonexpansive_resolvent zero_lt_one⟩, ?_⟩
  · ext x
    simp only [MonotoneOperator.zeroSet_ofFun, Set.mem_ofPred_eq, Set.mem_singleton_iff, f]
    exact ⟨fun h ↦ (div_eq_zero_iff.mp h).resolve_right (hf_pos x).ne', fun h ↦ by simp [h]⟩
  · intro hran
    have hmem : (1 : ℝ) ∈ MonotoneOperator.operatorRange (MonotoneOperator.ofFun f) :=
      hran.symm ▸ Set.mem_univ (1 : ℝ)
    obtain ⟨x, hx⟩ := hmem
    rw [MonotoneOperator.mem_ofFun_iff] at hx
    have hlt : f x < 1 := (div_lt_one (hf_pos x)).mpr (by linarith [le_abs_self x])
    linarith

section HilbertProjectionsAndResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- In a real Hilbert space, the nearest-point projection onto any nonempty closed convex set $C$
maps every $x \in H$ into $C$. -/
theorem nearestPointProj_mem_of_isClosed_convex {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) :
    Metric.nearestPointProj C x ∈ C := by
  have hunp : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]
    trivial
  exact Metric.nearestPointProj_mem_of_mem_unpSet hunp

/-- In a real Hilbert space, for any nonempty closed convex set $C$ and every $x \in H$,
$\|x - P_C x\| = \mathrm{infDist}(x, C)$. -/
theorem norm_sub_nearestPointProj_eq_infDist {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) :
    ‖x - Metric.nearestPointProj C x‖ = Metric.infDist x C := by
  have hunp : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]
    trivial
  simpa [dist_eq_norm] using Metric.dist_nearestPointProj_of_mem_unpSet hunp

/-- Variational inequality for the Hilbert-space projection onto a nonempty closed convex set $C$:
$\langle x - P_C x, y - P_C x \rangle \le 0$ for all $y \in C$. -/
theorem inner_sub_nearestPointProj_le_zero {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) {y : H} (hy : y ∈ C) :
    ⟪x - Metric.nearestPointProj C x, y - Metric.nearestPointProj C x⟫_ℝ ≤ 0 := by
  have hunp : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]
    trivial
  have hproj := (Metric.mem_metricProjSet_iff_inner_le_zero hC_conv).mp
    (Metric.nearestPointProj_mem_metricProjSet (Metric.metricProjSet_nonempty_of_mem_unpSet hunp))
  exact hproj.2 y hy

/-- In a real Hilbert space, `Metric.nearestPointProj C` onto any nonempty closed convex set $C$ is
firmly nonexpansive. -/
theorem isFirmlyNonexpansive_nearestPointProj {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    IsFirmlyNonexpansive (Metric.nearestPointProj C) := by
  have heq : Metric.nearestPointProj C =
      MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone C) 1 := by
    funext y
    exact (MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj
      hC_ne hC_closed hC_conv zero_lt_one y).symm
  rw [heq]
  exact (MonotoneOperator.isMaximalMonotone_convexNormalCone
    hC_ne hC_closed hC_conv).isFirmlyNonexpansive_resolvent zero_lt_one

/-- For maximally monotone $A$ on a real Hilbert space with $\mathrm{zer}\, A \neq \varnothing$,
$\|x - P_{\mathrm{zer}\, A}(x)\| = \mathrm{infDist}(x, \mathrm{zer}\, A)$. -/
theorem norm_sub_nearestPointProj_zeroSet_eq_infDist {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hzer : (MonotoneOperator.zeroSet A).Nonempty)
    (x : H) :
    ‖x - Metric.nearestPointProj (MonotoneOperator.zeroSet A) x‖ =
      Metric.infDist x (MonotoneOperator.zeroSet A) :=
  norm_sub_nearestPointProj_eq_infDist hzer hA.isClosed_zeroSet hA.convex_zeroSet x

/-- For maximally monotone $A$ on a real Hilbert space and $x \in \mathrm{dom}\, A$,
$\|y - P_{A x}(y)\| = \mathrm{infDist}(y, A x)$. -/
theorem norm_sub_nearestPointProj_apply_eq_infDist {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {x : H} (hx : (A x).Nonempty) (y : H) :
    ‖y - Metric.nearestPointProj (A x) y‖ = Metric.infDist y (A x) :=
  norm_sub_nearestPointProj_eq_infDist hx (hA.isClosed_apply x) (hA.convex_apply x) y

/-- Minimum-norm element identity $\|P_{A x}(0)\| = \mathrm{infDist}(0, A x)$ for maximally monotone
$A$ on a real Hilbert space at $x \in \mathrm{dom}\, A$. -/
theorem norm_nearestPointProj_apply_zero_eq_infDist {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {x : H} (hx : (A x).Nonempty) :
    ‖Metric.nearestPointProj (A x) 0‖ = Metric.infDist 0 (A x) := by
  simpa using norm_sub_nearestPointProj_apply_eq_infDist hA hx 0

/-- Repaired resolvent characterization of maximal monotonicity on a real Hilbert space $H$:
$A : H \to \mathcal{P}(H)$ is maximally monotone if and only if
$\mathrm{ran}(\mathrm{Id} + A) = H$ and $J_A = (\mathrm{Id} + A)^{-1}$ is single-valued and firmly
nonexpansive on $H$. -/
theorem isMaximalMonotone_iff_setResolvent_firmlyNonexpansive_and_range_id_add
    {A : H → Set H} :
    MonotoneOperator.IsMaximalMonotone A ↔
      MonotoneOperator.operatorRange
          (MonotoneOperator.opAdd (MonotoneOperator.ofFun id) A) = Set.univ ∧
        ∃ T : H → H, (∀ y, MonotoneOperator.setResolvent A 1 y = {T y}) ∧
          IsFirmlyNonexpansive T := by
  constructor
  · intro hA
    refine ⟨?_, MonotoneOperator.resolvent A 1,
      hA.setResolvent_eq_singleton_resolvent zero_lt_one,
      hA.isFirmlyNonexpansive_resolvent zero_lt_one⟩
    ext y
    simp only [MonotoneOperator.mem_operatorRange_iff, MonotoneOperator.mem_opAdd_iff,
      MonotoneOperator.mem_ofFun_iff, id_eq, Set.mem_univ, iff_true]
    obtain ⟨x, hx⟩ := hA.surjective_id_add y
    exact ⟨x, x, rfl, y - x, hx, add_sub_cancel x y⟩
  · rintro ⟨-, T, hT_res, hT_fne⟩
    have hres_eq : MonotoneOperator.setResolvent A 1 =
        MonotoneOperator.setResolvent
          (MonotoneOperator.opAdd (MonotoneOperator.opInv (MonotoneOperator.ofFun T))
            (MonotoneOperator.ofFun (-id))) 1 := by
      funext y
      rw [hT_res y, MonotoneOperator.setResolvent_opInv_ofFun_sub_id_one]
    have hA_eq := MonotoneOperator.eq_of_setResolvent_eq one_ne_zero hres_eq
    rw [hA_eq]
    exact MonotoneOperator.isMaximalMonotone_opInv_ofFun_sub_id hT_fne

/-- Subset-domain variant of the repaired resolvent characterization of maximal monotonicity with
$D := \mathrm{ran}(\mathrm{Id} + A)$ and `Optimization.IsFirmlyNonexpansiveOn D T`. -/
theorem isMaximalMonotone_iff_isFirmlyNonexpansiveOn_range_id_add {A : H → Set H} :
    MonotoneOperator.IsMaximalMonotone A ↔
      let D := MonotoneOperator.operatorRange
        (MonotoneOperator.opAdd (MonotoneOperator.ofFun id) A)
      D = Set.univ ∧ ∃ T : H → H,
        (∀ y ∈ D, MonotoneOperator.setResolvent A 1 y = {T y}) ∧
        Optimization.IsFirmlyNonexpansiveOn D T := by
  dsimp only
  rw [isMaximalMonotone_iff_setResolvent_firmlyNonexpansive_and_range_id_add]
  constructor
  · rintro ⟨hD, T, hT_res, hT_fne⟩
    refine ⟨hD, T, fun y _ ↦ hT_res y, ?_⟩
    rw [hD, Optimization.isFirmlyNonexpansiveOn_univ_iff]
    exact hT_fne
  · rintro ⟨hD, T, hT_res, hT_fne⟩
    rw [hD, Optimization.isFirmlyNonexpansiveOn_univ_iff] at hT_fne
    exact ⟨hD, T, fun y ↦ hT_res y (hD.symm ▸ Set.mem_univ y), hT_fne⟩

/-- For every maximally monotone operator $A$ on a real Hilbert space and every $\gamma > 0$, the
resolvent $J_{\gamma A}$ is $(1/2)$-averaged on `Set.univ`. -/
theorem isAveragedOn_half_resolvent {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    Optimization.IsAveragedOn (1 / 2 : ℝ) Set.univ (MonotoneOperator.resolvent A γ) :=
  Optimization.isFirmlyNonexpansiveOn_iff_isAveragedOn_half.mp
    (Optimization.isFirmlyNonexpansiveOn_univ_iff.mpr (hA.isFirmlyNonexpansive_resolvent hγ))

/-- For maximally monotone $A$ on a real Hilbert space and $\gamma > 0$,
$\mathrm{zer}(\mathrm{Id} - J_{\gamma A}) = \mathrm{Fix}\, J_{\gamma A}$ and
$\mathrm{Fix}\, J_{\gamma A} = \mathrm{zer}\, A$. -/
theorem zeroSet_id_sub_resolvent_eq_fixedPoints_and_zeroSet {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    MonotoneOperator.zeroSet
        (MonotoneOperator.ofFun (fun x ↦ x - MonotoneOperator.resolvent A γ x)) =
      Function.fixedPoints (MonotoneOperator.resolvent A γ) ∧
    Function.fixedPoints (MonotoneOperator.resolvent A γ) = MonotoneOperator.zeroSet A :=
  ⟨zeroSet_id_sub_eq_fixedPoints (MonotoneOperator.resolvent A γ), hA.fixedPoints_resolvent hγ⟩

/-- Graph inclusion $(J_{\gamma A} x, \gamma^{-1}(x - J_{\gamma A} x)) \in \mathrm{gra}\, A$ for
maximally monotone $A$ on a real Hilbert space and $\gamma > 0$. -/
theorem resolvent_mem_graph {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) (x : H) :
    (MonotoneOperator.resolvent A γ x, γ⁻¹ • (x - MonotoneOperator.resolvent A γ x)) ∈
      MonotoneOperator.graph A :=
  hA.sub_resolvent_mem hγ x

/-- One-step squared-distance inequality for the relaxed resolvent step
$y_x = (1 - \lambda) x + \lambda J_{\gamma A} x$ with $\lambda \ge 0$, $\gamma > 0$, and
$\bar{x} \in \mathrm{zer}\, A$:
$\|y_x - \bar{x}\|^2 \le \|x - \bar{x}\|^2 - \lambda(2 - \lambda)\|x - J_{\gamma A} x\|^2$. -/
theorem norm_relaxedResolvent_sub_sq_le {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ)
    (x : H) {xBar : H} (hxBar : xBar ∈ MonotoneOperator.zeroSet A) :
    ‖krasnoselskiiAvg lam (MonotoneOperator.resolvent A γ) x - xBar‖ ^ 2 ≤
      ‖x - xBar‖ ^ 2 - lam * (2 - lam) * ‖x - MonotoneOperator.resolvent A γ x‖ ^ 2 := by
  have hxFix : xBar ∈ Function.fixedPoints (MonotoneOperator.resolvent A γ) :=
    (hA.fixedPoints_resolvent hγ).symm ▸ hxBar
  have hsq := (isAveragedOn_half_resolvent hA hγ).norm_krasnoselskiiAvg_sub_sq_le hlam x hxFix
  simpa [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num] using hsq

/-- One-step squared-distance inequality for the inexact relaxed resolvent step
$z_x = (1 - \lambda) x + \lambda J_{\gamma A} x + \eta e$ with $\lambda \ge 0$, $\eta \ge 0$,
$\gamma > 0$, and $\bar{x} \in \mathrm{zer}\, A$. -/
theorem norm_inexactRelaxedResolvent_sub_sq_le {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {lam η γ : ℝ}
    (hlam : 0 ≤ lam) (hη : 0 ≤ η) (hγ : 0 < γ) (x e : H)
    {xBar : H} (hxBar : xBar ∈ MonotoneOperator.zeroSet A) :
    ‖inexactRelaxedStep lam η (MonotoneOperator.resolvent A γ) x e - xBar‖ ^ 2 ≤
      ‖x - xBar‖ ^ 2 - lam * (2 - lam) * ‖x - MonotoneOperator.resolvent A γ x‖ ^ 2 +
        η * ‖e‖ * (2 * ‖krasnoselskiiAvg lam (MonotoneOperator.resolvent A γ) x - xBar‖ +
          η * ‖e‖) := by
  have hxFix : xBar ∈ Function.fixedPoints (MonotoneOperator.resolvent A γ) :=
    (hA.fixedPoints_resolvent hγ).symm ▸ hxBar
  have hsq :=
    norm_inexactRelaxedStep_sub_sq_le (isAveragedOn_half_resolvent hA hγ) hlam hη x e hxFix
  simpa [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num] using hsq

/-- Firm-nonexpansiveness specialization at a zero $z \in \mathrm{zer}\, A$ of maximally monotone
$A$ for $\gamma > 0$:
$\|J_{\gamma A} x - z\|^2 + \|x - J_{\gamma A} x\|^2 \le \|x - z\|^2$. -/
theorem norm_resolvent_sub_sq_add_norm_sub_resolvent_sq_le {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (x : H)
    {z : H} (hz : z ∈ MonotoneOperator.zeroSet A) :
    ‖MonotoneOperator.resolvent A γ x - z‖ ^ 2 +
      ‖x - MonotoneOperator.resolvent A γ x‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
  have hfne := Optimization.isFirmlyNonexpansiveOn_univ_iff.mpr
    (hA.isFirmlyNonexpansive_resolvent hγ) (Set.mem_univ x) (Set.mem_univ z)
  have hzFix : MonotoneOperator.resolvent A γ z = z := (hA.isFixedPt_resolvent_iff hγ).mpr hz
  simpa [hzFix] using hfne

end HilbertProjectionsAndResolvent

end ResolventAndProjections

/-! ### Section 2.3: Miscellany — Rational Identities, Convex-Combination Bounds, Cauchy Products -/

section Miscellany

/-- Rational rate-comparison identity for $t \neq -1$ and $\lambda \in \mathbb{R}$:
$(1 - \frac{\lambda}{t + 1})^2 - (1 - \lambda(2 - \lambda)\frac{1}{1 + t^2})
= \frac{2 t \lambda}{(1 + t^2)(t + 1)^2}(1 - \lambda - t^2)$. -/
theorem one_sub_div_add_one_sq_sub_eq {t : ℝ} (ht : t ≠ -1) (lam : ℝ) :
    (1 - lam / (t + 1)) ^ 2 - (1 - lam * (2 - lam) * (1 / (1 + t ^ 2))) =
      2 * t * lam / ((1 + t ^ 2) * (t + 1) ^ 2) * (1 - lam - t ^ 2) := by
  have ht1 : t + 1 ≠ 0 := fun h ↦ ht (by linarith)
  have ht2 : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp [ht1, ht2]
  ring

/-- For every $t \ge 0$, $(1 - \frac{1}{t + 1})^2 \le 1 - \frac{1}{1 + t^2}$. -/
theorem one_sub_one_div_add_one_sq_le {t : ℝ} (ht : 0 ≤ t) :
    (1 - 1 / (t + 1)) ^ 2 ≤ 1 - 1 / (1 + t ^ 2) := by
  have ht_ne : t ≠ -1 := by linarith
  have hid := one_sub_div_add_one_sq_sub_eq ht_ne 1
  have hnonneg : 0 ≤ 2 * t * 1 / ((1 + t ^ 2) * (t + 1) ^ 2) := by positivity
  have hnonpos : 2 * t * 1 / ((1 + t ^ 2) * (t + 1) ^ 2) * (1 - 1 - t ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hnonneg (by nlinarith)
  linarith

section ConvexComboInequality

private lemma sq_sub_norm_sq_nonneg_and_eq_zero_iff {E : Type*} [SeminormedAddCommGroup E]
    {u v : E} {t : ℝ} (ht : 0 < t) (hv : ‖v‖ ≤ t * ‖u - v‖) :
    0 ≤ t ^ 2 * ‖u - v‖ ^ 2 - ‖v‖ ^ 2 ∧
      (t ^ 2 * ‖u - v‖ ^ 2 - ‖v‖ ^ 2 = 0 ↔ ‖v‖ = t * ‖u - v‖) := by
  have htnn : 0 ≤ t * ‖u - v‖ := mul_nonneg ht.le (norm_nonneg _)
  have hsq : ‖v‖ ^ 2 ≤ (t * ‖u - v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  refine ⟨by linarith [show (t * ‖u - v‖) ^ 2 = t ^ 2 * ‖u - v‖ ^ 2 by ring], ?_⟩
  constructor
  · intro h0
    have hmul : (‖v‖ - t * ‖u - v‖) * (‖v‖ + t * ‖u - v‖) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hsub | hadd
    · linarith
    · linarith [norm_nonneg v]
  · intro heq
    rw [heq]
    ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_convexCombo_sq_sub_rhs_eq (u v : H) {t : ℝ} (ht : 0 < t) (lam : ℝ) :
    ((1 - lam / (t + 1)) ^ 2 * ‖u‖ ^ 2 +
        lam * (t ^ 2 + lam - 1) * ‖(Real.sqrt t / (1 + t)) • u - (1 / Real.sqrt t) • v‖ ^ 2) -
      ‖(1 - lam) • u + lam • v‖ ^ 2 =
    (lam * (1 + t - lam) / (t * (1 + t))) * (t ^ 2 * ‖u - v‖ ^ 2 - ‖v‖ ^ 2) := by
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsqrt_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have ht1 : t + 1 ≠ 0 := by linarith
  have h1t : 1 + t ≠ 0 := by linarith
  have hcombo : ‖(1 - lam) • u + lam • v‖ ^ 2 =
      (1 - lam) ^ 2 * ‖u‖ ^ 2 + 2 * (1 - lam) * lam * ⟪u, v⟫_ℝ + lam ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have hdiff_uv : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  have hscaled : ‖(Real.sqrt t / (1 + t)) • u - (1 / Real.sqrt t) • v‖ ^ 2 =
      (t / (1 + t) ^ 2) * ‖u‖ ^ 2 - (2 / (1 + t)) * ⟪u, v⟫_ℝ + (1 / t) * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      div_pow, div_pow, hsqrt_sq, one_pow]
    have hmid : 2 * ((Real.sqrt t / (1 + t)) * ((1 / Real.sqrt t) * ⟪u, v⟫_ℝ)) =
        (2 / (1 + t)) * ⟪u, v⟫_ℝ := by
      field_simp [hsqrt_pos.ne', h1t]
    linarith
  rw [hcombo, hdiff_uv, hscaled]
  field_simp [ht.ne', ht1, h1t]
  ring

/-- Convex-combination norm-square upper bound: if $t > 0$, $\|v\| \le t \|u - v\|$, and
$\lambda \in [0, 1]$, then
$\|(1 - \lambda) u + \lambda v\|^2 \le (1 - \frac{\lambda}{t + 1})^2 \|u\|^2
+ \lambda(t^2 + \lambda - 1) \|\frac{\sqrt{t}}{1 + t} u - \frac{1}{\sqrt{t}} v\|^2$. -/
theorem norm_convexCombo_sq_le_of_norm_le {u v : H} {t : ℝ} (ht : 0 < t)
    (hv : ‖v‖ ≤ t * ‖u - v‖) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ‖(1 - lam) • u + lam • v‖ ^ 2 ≤
      (1 - lam / (t + 1)) ^ 2 * ‖u‖ ^ 2 +
        lam * (t ^ 2 + lam - 1) *
          ‖(Real.sqrt t / (1 + t)) • u - (1 / Real.sqrt t) • v‖ ^ 2 := by
  have hid := norm_convexCombo_sq_sub_rhs_eq u v ht lam
  have hζ : 0 ≤ lam * (1 + t - lam) / (t * (1 + t)) :=
    div_nonneg (mul_nonneg hlam.1 (by linarith [hlam.2])) (by positivity)
  have hdiff := (sq_sub_norm_sq_nonneg_and_eq_zero_iff ht hv).1
  linarith [mul_nonneg hζ hdiff]

/-- Repaired equality characterization for `norm_convexCombo_sq_le_of_norm_le` on
$\lambda \in [0, 1]$: under $t > 0$ and $\|v\| \le t \|u - v\|$, equality holds if and only if
$\lambda = 0$ or $\|v\| = t \|u - v\|$. -/
theorem norm_convexCombo_sq_eq_iff {u v : H} {t : ℝ} (ht : 0 < t)
    (hv : ‖v‖ ≤ t * ‖u - v‖) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ‖(1 - lam) • u + lam • v‖ ^ 2 =
      (1 - lam / (t + 1)) ^ 2 * ‖u‖ ^ 2 +
        lam * (t ^ 2 + lam - 1) *
          ‖(Real.sqrt t / (1 + t)) • u - (1 / Real.sqrt t) • v‖ ^ 2 ↔
      lam = 0 ∨ ‖v‖ = t * ‖u - v‖ := by
  have hid := norm_convexCombo_sq_sub_rhs_eq u v ht lam
  have hfac_pos : 0 < (1 + t - lam) / (t * (1 + t)) :=
    div_pos (by linarith [hlam.2]) (by positivity)
  have hdiff_iff := (sq_sub_norm_sq_nonneg_and_eq_zero_iff ht hv).2
  have heq_sub :
      (‖(1 - lam) • u + lam • v‖ ^ 2 =
        (1 - lam / (t + 1)) ^ 2 * ‖u‖ ^ 2 +
          lam * (t ^ 2 + lam - 1) *
            ‖(Real.sqrt t / (1 + t)) • u - (1 / Real.sqrt t) • v‖ ^ 2) ↔
      (lam * ((1 + t - lam) / (t * (1 + t)))) * (t ^ 2 * ‖u - v‖ ^ 2 - ‖v‖ ^ 2) = 0 := by
    rw [show lam * ((1 + t - lam) / (t * (1 + t))) = lam * (1 + t - lam) / (t * (1 + t)) by ring]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq_sub, mul_eq_zero, mul_eq_zero, or_iff_left hfac_pos.ne', hdiff_iff]

/-- Equality characterization for `norm_convexCombo_sq_le_of_norm_le` on the strictly positive
interval $\lambda \in (0, 1]$: equality holds if and only if $\|v\| = t \|u - v\|$. -/
theorem norm_convexCombo_sq_eq_iff_of_pos {u v : H} {t : ℝ} (ht : 0 < t)
    (hv : ‖v‖ ≤ t * ‖u - v‖) {lam : ℝ} (hlam : lam ∈ Set.Ioc (0 : ℝ) 1) :
    ‖(1 - lam) • u + lam • v‖ ^ 2 =
      (1 - lam / (t + 1)) ^ 2 * ‖u‖ ^ 2 +
        lam * (t ^ 2 + lam - 1) *
          ‖(Real.sqrt t / (1 + t)) • u - (1 / Real.sqrt t) • v‖ ^ 2 ↔
      ‖v‖ = t * ‖u - v‖ := by
  rw [norm_convexCombo_sq_eq_iff ht hv ⟨hlam.1.le, hlam.2⟩]
  exact or_iff_right hlam.1.ne'

/-- Counterexample at $\lambda = 0$ on any nontrivial real inner product space $H$: taking nonzero
$u \in H$, $v = 0$, and $t = 1$ satisfies $\|v\| \le t \|u - v\|$ and $\lambda = 0 \in [0, 1]$ with
equality in `norm_convexCombo_sq_le_of_norm_le`, yet $\|v\| \neq t \|u - v\|$. -/
theorem counterexample_uvINEQ_eq_at_lambda_zero [Nontrivial H] :
    ∃ u v : H,
      ‖v‖ ≤ (1 : ℝ) * ‖u - v‖ ∧
      (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      ‖(1 - (0 : ℝ)) • u + (0 : ℝ) • v‖ ^ 2 =
        (1 - (0 : ℝ) / ((1 : ℝ) + 1)) ^ 2 * ‖u‖ ^ 2 +
          (0 : ℝ) * ((1 : ℝ) ^ 2 + (0 : ℝ) - 1) *
            ‖(Real.sqrt 1 / (1 + (1 : ℝ))) • u - (1 / Real.sqrt 1) • v‖ ^ 2 ∧
      ‖v‖ ≠ (1 : ℝ) * ‖u - v‖ := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  refine ⟨u, 0, by simp, ⟨le_rfl, zero_le_one⟩, by simp, ?_⟩
  simp only [norm_zero, sub_zero, one_mul]
  exact (norm_ne_zero_iff.mpr hu).symm

/-- Restricted-relaxation contraction bound: if $t > 0$, $\|v\| \le t \|u - v\|$, and
$0 \le \lambda \le 1 - t^2$, then
$\|(1 - \lambda) u + \lambda v\|^2 \le (1 - \frac{\lambda}{t + 1})^2 \|u\|^2 \le \|u\|^2$. -/
theorem norm_convexCombo_sq_le_of_le_one_sub_sq {u v : H} {t : ℝ} (ht : 0 < t)
    (hv : ‖v‖ ≤ t * ‖u - v‖) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 - t ^ 2) :
    ‖(1 - lam) • u + lam • v‖ ^ 2 ≤ (1 - lam / (t + 1)) ^ 2 * ‖u‖ ^ 2 ∧
      (1 - lam / (t + 1)) ^ 2 * ‖u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have hlam_le_one : lam ≤ 1 := by nlinarith
  have hmain := norm_convexCombo_sq_le_of_norm_le ht hv ⟨hlam0, hlam_le_one⟩
  have hrem_nonpos :
      lam * (t ^ 2 + lam - 1) *
          ‖(Real.sqrt t / (1 + t)) • u - (1 / Real.sqrt t) • v‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hlam0 (by linarith)) (sq_nonneg _)
  have hdiv_nn : 0 ≤ lam / (t + 1) := div_nonneg hlam0 (by linarith)
  have hdiv_le : lam / (t + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hfac_le_one : (1 - lam / (t + 1)) ^ 2 ≤ 1 := by nlinarith
  exact ⟨by linarith,
    (mul_le_mul_of_nonneg_right hfac_le_one (sq_nonneg ‖u‖)).trans_eq (one_mul _)⟩

end ConvexComboInequality

section CauchyProductSeries

private lemma prod_range_le_prod_range {f g : ℕ → ℝ} (n : ℕ)
    (hf : ∀ m < n, 0 ≤ f m) (hfg : ∀ m < n, f m ≤ g m) :
    ∏ m ∈ Finset.range n, f m ≤ ∏ m ∈ Finset.range n, g m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    refine mul_le_mul
      (ih (fun m hm ↦ hf m (Nat.lt_succ_of_lt hm)) (fun m hm ↦ hfg m (Nat.lt_succ_of_lt hm)))
      (hfg n (Nat.lt_succ_self n)) (hf n (Nat.lt_succ_self n)) ?_
    exact Finset.prod_nonneg fun m hm ↦
      (hf m (Nat.lt_succ_of_lt (Finset.mem_range.mp hm))).trans
        (hfg m (Nat.lt_succ_of_lt (Finset.mem_range.mp hm)))

/-- Prefix product $\chi_k = \prod_{i=0}^k \rho_i$ of a scalar sequence $\rho : \mathbb{N} \to
\mathbb{R}$. -/
def prodPrefix (ρ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range (k + 1), ρ i

/-- Definitional unfolding of `prodPrefix`. -/
theorem prodPrefix_def (ρ : ℕ → ℝ) (k : ℕ) :
    prodPrefix ρ k = ∏ i ∈ Finset.range (k + 1), ρ i :=
  rfl

@[simp]
theorem prodPrefix_zero (ρ : ℕ → ℝ) : prodPrefix ρ 0 = ρ 0 := by
  simp [prodPrefix_def]

@[simp]
theorem prodPrefix_succ (ρ : ℕ → ℝ) (k : ℕ) :
    prodPrefix ρ (k + 1) = prodPrefix ρ k * ρ (k + 1) := by
  rw [prodPrefix_def, Finset.prod_range_succ, ← prodPrefix_def]

/-- Nonnegativity of `prodPrefix ρ k` when $\rho_i \ge 0$ for all $i$. -/
theorem prodPrefix_nonneg {ρ : ℕ → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (k : ℕ) :
    0 ≤ prodPrefix ρ k :=
  Finset.prod_nonneg fun i _ ↦ hρ0 i

/-- Upper bound `prodPrefix ρ k ≤ 1` when $\rho_i \in [0, 1]$ for all $i$. -/
theorem prodPrefix_le_one {ρ : ℕ → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i ≤ 1) (k : ℕ) :
    prodPrefix ρ k ≤ 1 := by
  simpa [prodPrefix_def] using
    prod_range_le_prod_range (g := fun _ ↦ (1 : ℝ)) (k + 1) (fun i _ ↦ hρ0 i) (fun i _ ↦ hρ1 i)

/-- Convolved suffix-product sum $\xi_k = \sum_{i=0}^k (\prod_{j=i+1}^k \rho_j) \varepsilon_i$. -/
def convolvedProdSum (ρ ε : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (∏ j ∈ Finset.Icc (i + 1) k, ρ j) * ε i

/-- Definitional unfolding of `convolvedProdSum`. -/
theorem convolvedProdSum_def (ρ ε : ℕ → ℝ) (k : ℕ) :
    convolvedProdSum ρ ε k =
      ∑ i ∈ Finset.range (k + 1), (∏ j ∈ Finset.Icc (i + 1) k, ρ j) * ε i :=
  rfl

@[simp]
theorem convolvedProdSum_zero (ρ ε : ℕ → ℝ) : convolvedProdSum ρ ε 0 = ε 0 := by
  simp [convolvedProdSum_def]

@[simp]
theorem convolvedProdSum_succ (ρ ε : ℕ → ℝ) (k : ℕ) :
    convolvedProdSum ρ ε (k + 1) = ρ (k + 1) * convolvedProdSum ρ ε k + ε (k + 1) := by
  rw [convolvedProdSum_def, Finset.sum_range_succ]
  have hlast : (∏ j ∈ Finset.Icc (k + 1 + 1) (k + 1), ρ j) * ε (k + 1) = ε (k + 1) := by
    rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty, one_mul]
  have hinit :
      ∑ i ∈ Finset.range (k + 1), (∏ j ∈ Finset.Icc (i + 1) (k + 1), ρ j) * ε i =
        ρ (k + 1) * convolvedProdSum ρ ε k := by
    rw [convolvedProdSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i + 1 ≤ k + 1 := by
      have := Finset.mem_range.mp hi
      omega
    rw [Finset.prod_Icc_succ_top hik]
    ring
  rw [hinit, hlast]

/-- Nonnegativity of `convolvedProdSum ρ ε k` when $\rho_i \ge 0$ and $\varepsilon_i \ge 0$ for all
$i$. -/
theorem convolvedProdSum_nonneg {ρ ε : ℕ → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (hε0 : ∀ i, 0 ≤ ε i)
    (k : ℕ) : 0 ≤ convolvedProdSum ρ ε k :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (Finset.prod_nonneg fun j _ ↦ hρ0 j) (hε0 i)

/-- Equivalence between the `EReal` and real `Filter.limsup < 1` root-rate conditions on
`prodPrefix ρ` when $\rho_k \in [0, 1]$ for all $k$. -/
theorem prodPrefix_ereal_limsup_lt_one_iff {ρ : ℕ → ℝ}
    (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : ∀ k, ρ k ≤ 1) :
    Filter.limsup (fun k : ℕ ↦ ((prodPrefix ρ k ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : EReal)) atTop < 1 ↔
      Filter.limsup (fun k : ℕ ↦ prodPrefix ρ k ^ ((1 : ℝ) / (k : ℝ))) atTop < 1 := by
  rw [ereal_limsup_lt_one_iff_real
    (Eventually.of_forall fun k ↦ Real.rpow_nonneg (prodPrefix_nonneg hρ0 k) _)]
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ prodPrefix ρ k ^ ((1 : ℝ) / (k : ℝ))) := by
    refine isBoundedUnder_of_eventually_le (a := 1) ?_
    filter_upwards [eventually_ge_atTop 1] with k _
    exact (Real.rpow_le_rpow (prodPrefix_nonneg hρ0 k) (prodPrefix_le_one hρ0 hρ1 k)
      (by positivity)).trans_eq (Real.one_rpow _)
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hbdd, h⟩⟩

/-- If $\rho_k \ge 0$ for all $k$ and $\limsup_{k \to \infty} \chi_k^{1/k} < 1$ in `EReal` for
$\chi_k = \prod_{i=0}^k \rho_i$, then $\sum_{k=0}^\infty \chi_k < \infty$ and $\chi_k \to 0$. -/
theorem summable_and_tendsto_prodPrefix {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k)
    (hlim : Filter.limsup (fun k : ℕ ↦ ((prodPrefix ρ k ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : EReal))
      atTop < 1) :
    Summable (prodPrefix ρ) ∧ Tendsto (prodPrefix ρ) atTop (𝓝 0) := by
  obtain ⟨r, hr1, hev⟩ :=
    (ereal_limsup_lt_coe_iff_exists_eventually_le (c := 1)).mp (by rwa [EReal.coe_one])
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  let μ : ℝ := max r 0
  have hμ0 : 0 ≤ μ := le_max_right r 0
  have hμ1 : μ < 1 := max_lt hr1 zero_lt_one
  let N : ℕ := max K 1
  have hgeom_bound : ∀ k ≥ N, prodPrefix ρ k ≤ μ ^ k := by
    intro k hk
    have hkK : K ≤ k := (le_max_left K 1).trans hk
    have hk1 : 1 ≤ k := (le_max_right K 1).trans hk
    have hrpow : prodPrefix ρ k ^ ((1 : ℝ) / (k : ℝ)) ≤ μ := (hK k hkK).trans (le_max_left r 0)
    have hnn := prodPrefix_nonneg hρ0 k
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hrpow (Nat.cast_nonneg k)
    rwa [← Real.rpow_mul hnn, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)),
      Real.rpow_one, Real.rpow_natCast] at hpow
  have hsum : Summable (prodPrefix ρ) := by
    rw [← summable_nat_add_iff N]
    exact Summable.of_nonneg_of_le (fun m ↦ prodPrefix_nonneg hρ0 (m + N))
      (fun m ↦ hgeom_bound (m + N) (Nat.le_add_left N m))
      ((summable_nat_add_iff N).mpr (summable_geometric_of_lt_one hμ0 hμ1))
  exact ⟨hsum, hsum.tendsto_atTop_zero⟩

/-- Real-`limsup` version of `summable_and_tendsto_prodPrefix` for $\rho_k \in [0, 1]$. -/
theorem summable_and_tendsto_prodPrefix_of_real_limsup {ρ : ℕ → ℝ}
    (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : ∀ k, ρ k ≤ 1)
    (hlim : Filter.limsup (fun k : ℕ ↦ prodPrefix ρ k ^ ((1 : ℝ) / (k : ℝ))) atTop < 1) :
    Summable (prodPrefix ρ) ∧ Tendsto (prodPrefix ρ) atTop (𝓝 0) :=
  summable_and_tendsto_prodPrefix hρ0 ((prodPrefix_ereal_limsup_lt_one_iff hρ0 hρ1).mpr hlim)

private lemma summable_cauchy_conv_of_nonneg {a b : ℕ → ℝ}
    (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k) (ha : Summable a) (hb : Summable b) :
    Summable (fun k ↦ ∑ i ∈ Finset.range (k + 1), a (k - i) * b i) := by
  refine summable_of_sum_range_le
    (fun k ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha0 _) (hb0 _))
    (c := (∑' m, a m) * (∑' i, b i)) ?_
  intro N
  have hexpand : ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 1), a (k - i) * b i =
      ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range N, (if i ≤ k then a (k - i) * b i else 0) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [hexpand, Finset.sum_comm]
  have hinner_le : ∀ i ∈ Finset.range N,
      (∑ k ∈ Finset.range N, if i ≤ k then a (k - i) * b i else 0) ≤ (∑' m, a m) * b i := by
    intro i hi
    have hiN : i ≤ N := (Finset.mem_range.mp hi).le
    have hfactor : (∑ k ∈ Finset.range N, if i ≤ k then a (k - i) * b i else 0) =
        (∑ k ∈ Finset.range N, if i ≤ k then a (k - i) else 0) * b i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    rw [hfactor]
    have hsplit : ∑ k ∈ Finset.range N, (if i ≤ k then a (k - i) else 0) =
        ∑ m ∈ Finset.range (N - i), a m := by
      nth_rw 1 [show N = i + (N - i) by omega]
      rw [Finset.sum_range_add]
      have hleft : ∑ k ∈ Finset.range i, (if i ≤ k then a (k - i) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have := Finset.mem_range.mp hk
          exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega)
      have hright : ∑ m ∈ Finset.range (N - i), (if i ≤ i + m then a (i + m - i) else 0) =
          ∑ m ∈ Finset.range (N - i), a m :=
        Finset.sum_congr rfl fun m _ ↦ by simp
      rw [hleft, zero_add, hright]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (ha.sum_le_tsum (Finset.range (N - i)) fun m _ ↦ ha0 m)
      (hb0 i)
  calc ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, (if x ≤ y then a (y - x) * b x else 0)
      ≤ ∑ i ∈ Finset.range N, (∑' m, a m) * b i := Finset.sum_le_sum hinner_le
    _ = (∑' m, a m) * ∑ i ∈ Finset.range N, b i := (Finset.mul_sum _ _ _).symm
    _ ≤ (∑' m, a m) * (∑' i, b i) :=
        mul_le_mul_of_nonneg_left (hb.sum_le_tsum (Finset.range N) fun i _ ↦ hb0 i)
          (tsum_nonneg ha0)

private lemma mul_prod_Icc_le_prodPrefix_of_antitone {ρ : ℕ → ℝ}
    (hρ0 : ∀ k, 0 ≤ ρ k) (hρ_anti : Antitone ρ) {k i : ℕ} (hi : i ≤ k) :
    ρ 0 * (∏ j ∈ Finset.Icc (i + 1) k, ρ j) ≤ prodPrefix ρ (k - i) := by
  have hIcc : ∏ j ∈ Finset.Icc (i + 1) k, ρ j =
      ∏ m ∈ Finset.range (k - i), ρ (i + 1 + m) := by
    have himg : Finset.Icc (i + 1) k = (Finset.range (k - i)).image (fun m ↦ i + 1 + m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      refine ⟨fun ⟨hj1, hj2⟩ ↦ ⟨j - (i + 1), by omega, by omega⟩, ?_⟩
      rintro ⟨m, hm, rfl⟩
      omega
    rw [himg, Finset.prod_image fun a _ b _ hab ↦ by omega]
  have hpref : prodPrefix ρ (k - i) = ρ 0 * ∏ m ∈ Finset.range (k - i), ρ (m + 1) := by
    rw [prodPrefix_def, Finset.prod_range_succ', mul_comm]
  rw [hIcc, hpref]
  exact mul_le_mul_of_nonneg_left
    (prod_range_le_prod_range (k - i) (fun m _ ↦ hρ0 _) fun m _ ↦ hρ_anti (by omega)) (hρ0 0)

/-- Summability of the convolved suffix-product sum $\xi_k = \sum_{i=0}^k (\prod_{j=i+1}^k \rho_j)
\varepsilon_i$ when $\rho$ is nonnegative and antitone ($\rho_{k+1} \le \rho_k$), $\varepsilon$ is
nonnegative and summable, and $\limsup_{k \to \infty} \chi_k^{1/k} < 1$ in `EReal`. -/
theorem summable_convolvedProdSum_of_antitone {ρ ε : ℕ → ℝ}
    (hρ0 : ∀ k, 0 ≤ ρ k) (hρ_anti : Antitone ρ)
    (hε0 : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    (hlim : Filter.limsup (fun k : ℕ ↦ ((prodPrefix ρ k ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : EReal))
      atTop < 1) :
    Summable (convolvedProdSum ρ ε) := by
  rcases (hρ0 0).eq_or_lt with hρ0_zero | hρ0_pos
  · have hρ_zero : ∀ j : ℕ, ρ j = 0 := fun j ↦
      le_antisymm ((hρ_anti (Nat.zero_le j)).trans_eq hρ0_zero.symm) (hρ0 j)
    have hconv_eq : convolvedProdSum ρ ε = ε := by
      funext k
      rw [convolvedProdSum_def, Finset.sum_range_succ]
      have hinit : ∑ i ∈ Finset.range k, (∏ j ∈ Finset.Icc (i + 1) k, ρ j) * ε i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hik : i + 1 ≤ k := Finset.mem_range.mp hi
          rw [Finset.prod_eq_zero (Finset.right_mem_Icc.mpr hik) (hρ_zero k), zero_mul]
      rw [hinit, zero_add, Finset.Icc_eq_empty (by omega), Finset.prod_empty, one_mul]
    rwa [hconv_eq]
  · have hχ_sum : Summable (prodPrefix ρ) := (summable_and_tendsto_prodPrefix hρ0 hlim).1
    have hcauchy : Summable (fun k ↦ ∑ i ∈ Finset.range (k + 1), prodPrefix ρ (k - i) * ε i) :=
      summable_cauchy_conv_of_nonneg (prodPrefix_nonneg hρ0) hε0 hχ_sum hε_sum
    refine Summable.of_nonneg_of_le (convolvedProdSum_nonneg hρ0 hε0) (fun k ↦ ?_)
      (hcauchy.mul_left (ρ 0)⁻¹)
    rw [convolvedProdSum_def]
    have hmul_le : ρ 0 * ∑ i ∈ Finset.range (k + 1), (∏ j ∈ Finset.Icc (i + 1) k, ρ j) * ε i ≤
        ∑ i ∈ Finset.range (k + 1), prodPrefix ρ (k - i) * ε i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [← mul_assoc]
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact mul_le_mul_of_nonneg_right (mul_prod_Icc_le_prodPrefix_of_antitone hρ0 hρ_anti hik)
        (hε0 i)
    exact (le_inv_mul_iff₀ hρ0_pos).mpr hmul_le

/-- Real-`limsup` version of `summable_convolvedProdSum_of_antitone` for $\rho_k \in [0, 1]$. -/
theorem summable_convolvedProdSum_of_antitone_of_real_limsup {ρ ε : ℕ → ℝ}
    (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : ∀ k, ρ k ≤ 1) (hρ_anti : Antitone ρ)
    (hε0 : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    (hlim : Filter.limsup (fun k : ℕ ↦ prodPrefix ρ k ^ ((1 : ℝ) / (k : ℝ))) atTop < 1) :
    Summable (convolvedProdSum ρ ε) :=
  summable_convolvedProdSum_of_antitone hρ0 hρ_anti hε0 hε_sum
    ((prodPrefix_ereal_limsup_lt_one_iff hρ0 hρ1).mpr hlim)

end CauchyProductSeries

end Miscellany

end Papers.arxiv_2203_10720
