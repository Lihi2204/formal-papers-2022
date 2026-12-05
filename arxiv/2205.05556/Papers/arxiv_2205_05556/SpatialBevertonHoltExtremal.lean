module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Huy, Peter E. Kloeden, Christian
   Pötzsche, "Forward and Pullback Dynamics of Nonautonomous Integrodifference Equations: Basic
   Constructions", arXiv:2205.05556 (v1), https://arxiv.org/abs/2205.05556, DOI:
   https://doi.org/10.1007/s10884-020-09887-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05556.IntegrodifferencePullback

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Separation.Hausdorff

/-!
# Order Monotonicity and Extremal Entire Solutions for Spatial Beverton–Holt Equations

Strict monotonicity, pointwise order-preservation, and construction of the upper extremal entire
solution $\phi^+$ for the nonautonomous spatial Beverton–Holt integrodifference equation from
Section 5 of `arXiv:2205.05556v1` under standard Lean axioms.

## Main declarations

* `spatialBevertonHoltG_strictMono`, `spatialBevertonHoltK_strictMono`: strict monotonicity of
  the Beverton–Holt reaction and dispersal kernel in the scalar state on $[0, \infty)$.
* `spatialBevertonHoltRhs_mono`, `genSol_spatialBevertonHoltRhs_mono`: pointwise
  order-preservation of the spatial Beverton–Holt operator and its discrete process on
  $C(\Omega, \mathbb{R}_+)$ for $\vartheta \in [0, 1]$ and nonnegative growth and dispersal rates.
* `spatialBevertonHoltUpperCap`, `spatialBevertonHoltConstMap`, `spatialBevertonHoltExtremalSol`:
  absorbing norm cap $C_0$, constant state map, and upper extremal solution $\phi^+$.
* `tendsto_spatialBevertonHoltExtremalSol`, `spatialBevertonHoltExtremalSol_isEntireSolution`,
  `spatialBevertonHolt_attractor_subset_extremalInterval`,
  `spatialBevertonHoltExtremalSol_pullbackAttracts_above`, `spatialBevertonHolt_example_extremal`:
  pullback norm convergence from constant upper states, bounded entire-solution membership in
  $\mathcal{A}^\star$, upper enclosure $\mathcal{A}^\star \subseteq [0, \phi^+]$, pullback
  attraction from above, and concrete instantiation on $[-\pi, \pi]$ with Laplace dispersal.

## Source correspondence

* `ForwardPullbackDynamics.tex`, Section 5:
  * Example 5.3 (, L1318--1323) and Figure 1 (, L1289--1294,
    `pullback01a.pdf`, `pullback01b.pdf`): `spatialBevertonHoltG_strictMono`,
    `spatialBevertonHoltK_strictMono`, `spatialBevertonHoltRhs_mono`,
    `genSol_spatialBevertonHoltRhs_mono`, `spatialBevertonHoltExtremalSol`,
    `spatialBevertonHoltExtremalSol_isEntireSolution`,
    `spatialBevertonHolt_attractor_subset_extremalInterval`,
    `spatialBevertonHoltExtremalSol_pullbackAttracts_above`,
    `spatialBevertonHolt_example_extremal`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_05556

open Set Filter Topology Bornology MeasureTheory
open scoped NNReal ENNReal

/-! ### Strict monotonicity and pointwise order-preservation -/

section Monotonicity

private noncomputable def euc1CLM' : ℝ →L[ℝ] EucSpace 1 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
private lemma euc1CLM'_eq_single (c : ℝ) : euc1CLM' c = EuclideanSpace.single (0 : Fin 1) c := by
  ext i; rw [Fin.eq_zero i]; simp [euc1CLM']
private lemma euc1CLM'_apply_zero (c : ℝ) : euc1CLM' c 0 = c := by simp [euc1CLM'_eq_single]
private lemma norm_euc1_eq_abs' (z : EucSpace 1) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
private lemma apply_zero_le_norm {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    (u : C(Ω, EucSpace 1)) (x : Ω) : u x 0 ≤ ‖u‖ :=
  (le_abs_self (u x 0)).trans
    ((norm_euc1_eq_abs' (u x)).symm ▸ ContinuousMap.norm_coe_le_norm u x)

private lemma bhFrac_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    u / (1 + u) ≤ v / (1 + v) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith [hu.trans huv])]; nlinarith

/-- Strict monotonicity of `spatialBevertonHoltG` in the scalar state on $[0, \infty)$ when
$0 \le \vartheta < 1$ and $a_t(x) > 0$. -/
theorem spatialBevertonHoltG_strictMono {Ω : Type*} [TopologicalSpace Ω] {ϑ : ℝ}
    (hϑ : ϑ ∈ Set.Ico (0 : ℝ) 1) {a_t : C(Ω, ℝ)} {x : Ω} (ha : 0 < a_t x) {z w : EucSpace 1}
    (hz : 0 ≤ z 0) (hzw : z 0 < w 0) :
    spatialBevertonHoltG ϑ a_t x z 0 < spatialBevertonHoltG ϑ a_t x w 0 := by
  rw [spatialBevertonHoltG_apply_zero, spatialBevertonHoltG_apply_zero,
    show (1 - ϑ) * a_t x * z 0 / (1 + z 0) = (1 - ϑ) * (a_t x * z 0 / (1 + z 0)) by ring,
    show (1 - ϑ) * a_t x * w 0 / (1 + w 0) = (1 - ϑ) * (a_t x * w 0 / (1 + w 0)) by ring]
  exact mul_lt_mul_of_pos_left (spatialBevertonHolt_rate_strictMono ha hz hzw) (sub_pos.mpr hϑ.2)

/-- Strict monotonicity of `spatialBevertonHoltK` in the scalar state on $[0, \infty)$ when
$\vartheta > 0$, $a_t(y) > 0$, and $k(x, y) > 0$. -/
theorem spatialBevertonHoltK_strictMono {Ω : Type*} [TopologicalSpace Ω] {ϑ : ℝ} (hϑ : 0 < ϑ)
    {a_t : C(Ω, ℝ)} {k : C(Ω × Ω, ℝ)} {x y : Ω} (ha : 0 < a_t y) (hk : 0 < k (x, y))
    {z w : EucSpace 1} (hz : 0 ≤ z 0) (hzw : z 0 < w 0) :
    spatialBevertonHoltK ϑ a_t k x y z 0 < spatialBevertonHoltK ϑ a_t k x y w 0 := by
  rw [spatialBevertonHoltK_apply_zero, spatialBevertonHoltK_apply_zero,
    show ϑ * k (x, y) * a_t y * z 0 / (1 + z 0) =
      (ϑ * k (x, y)) * (a_t y * z 0 / (1 + z 0)) by ring,
    show ϑ * k (x, y) * a_t y * w 0 / (1 + w 0) =
      (ϑ * k (x, y)) * (a_t y * w 0 / (1 + w 0)) by ring]
  exact mul_lt_mul_of_pos_left (spatialBevertonHolt_rate_strictMono ha hz hzw) (mul_pos hϑ hk)

private lemma integrable_of_continuous_compact {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ := by
  by_cases hΩ : Nonempty Ω
  · refine (integrable_const (⨆ y : Ω, ‖f y‖)).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ le_ciSup (isCompact_range hf.norm).bddAbove y)
  · let : IsEmpty Ω := not_nonempty_iff.mp hΩ
    exact (funext fun y ↦ isEmptyElim y : f = fun _ ↦ 0) ▸ integrable_zero _ _ _

/-- Pointwise evaluation of `spatialBevertonHoltRhs` on $U = C(\Omega, \mathbb{R}_+)$ without
strict positivity assumptions on the coefficients. -/
theorem spatialBevertonHolt_ideRhs_apply_general {Ω : Type*} [PseudoMetricSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (ϑ : ℝ) (a : ℤ → C(Ω, ℝ)) (k : C(Ω × Ω, ℝ)) (t : ℤ)
    {u : C(Ω, EucSpace 1)} (hu : u ∈ ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0}) (x : Ω) :
    spatialBevertonHoltRhs μ ϑ a k t u x 0 = (1 - ϑ) * a t x * u x 0 / (1 + u x 0) +
      ϑ * ∫ y, k (x, y) * (a t y * u y 0 / (1 + u y 0)) ∂μ := by
  have hu_pt : ∀ y : Ω, 0 ≤ u y 0 := fun y ↦ mem_ideStateSet_iff.mp hu y
  have hu0_cont : Continuous (fun y : Ω ↦ u y 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp u.continuous
  have hrate_cont : Continuous (fun y : Ω ↦ a t y * u y 0 / (1 + u y 0)) :=
    ((a t).continuous.mul hu0_cont).div (continuous_const.add hu0_cont) fun y ↦ by
      linarith [hu_pt y]
  have hG_cont : Continuous (fun y : Ω ↦ spatialBevertonHoltG ϑ (a t) y (u y)) := by
    have heq : (fun y : Ω ↦ spatialBevertonHoltG ϑ (a t) y (u y)) =
        fun y ↦ euc1CLM' ((1 - ϑ) * (a t y * u y 0 / (1 + u y 0))) := by
      ext y i; rw [Fin.eq_zero i]
      simp only [euc1CLM'_apply_zero, spatialBevertonHoltG_apply_zero]; ring
    exact heq ▸ euc1CLM'.continuous.comp (continuous_const.mul hrate_cont)
  let Ψ : Ω × Ω → EucSpace 1 := fun p ↦ spatialBevertonHoltK ϑ (a t) k p.1 p.2 (u p.2)
  have hΨ_cont : Continuous Ψ := by
    have heq : Ψ = fun p : Ω × Ω ↦ euc1CLM' (ϑ * k p * (a t p.2 * u p.2 0 / (1 + u p.2 0))) := by
      ext p i; rw [Fin.eq_zero i]
      simp only [Ψ, euc1CLM'_apply_zero, spatialBevertonHoltK_apply_zero]; ring
    exact heq ▸ euc1CLM'.continuous.comp
      ((continuous_const.mul k.continuous).mul (hrate_cont.comp continuous_snd))
  have hK_cont : Continuous (fun z : Ω ↦ ∫ y, Ψ (z, y) ∂μ) := by
    by_cases hΩ : Nonempty Ω
    · have : Nonempty (Ω × Ω) := inferInstance
      exact MeasureTheory.continuous_of_dominated
        (fun z ↦ (hΨ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun z ↦ Eventually.of_forall fun y ↦
          le_ciSup (isCompact_range hΨ_cont.norm).bddAbove (z, y))
        (integrable_const (⨆ p : Ω × Ω, ‖Ψ p‖))
        (Eventually.of_forall fun y ↦ hΨ_cont.comp (continuous_id.prodMk continuous_const))
    · let : IsEmpty Ω := not_nonempty_iff.mp hΩ
      exact Metric.continuous_iff.mpr fun z ↦ isEmptyElim z
  rw [ideRhs_apply, nemytskiiOp_apply_of_continuous hu hG_cont x,
    urysohnOp_apply_of_continuous hu hK_cont x, PiLp.add_apply, spatialBevertonHoltG_apply_zero]
  congr 1
  let φ : Ω → ℝ := fun y ↦ k (x, y) * (a t y * u y 0 / (1 + u y 0))
  have hφ_cont : Continuous φ :=
    (k.continuous.comp (continuous_const.prodMk continuous_id)).mul hrate_cont
  have hk_clm : (fun y : Ω ↦ spatialBevertonHoltK ϑ (a t) k x y (u y)) =
      fun y ↦ euc1CLM' (ϑ * φ y) := by
    ext y i; rw [Fin.eq_zero i]
    simp only [φ, euc1CLM'_apply_zero, spatialBevertonHoltK_apply_zero]; ring
  rw [hk_clm, euc1CLM'.integral_comp_comm
    ((integrable_of_continuous_compact hφ_cont).const_mul ϑ), euc1CLM'_apply_zero,
    integral_const_mul]

/-- Cone invariance $\mathscr{F}_t(U) \subseteq U$ for `spatialBevertonHoltRhs` under nonnegative
growth and dispersal rates and $\vartheta \in [0, 1]$. -/
theorem spatialBevertonHolt_mapsTo_of_nonneg {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) {a : ℤ → C(Ω, ℝ)} {t : ℤ} (ha : ∀ x : Ω, 0 ≤ a t x)
    {k : C(Ω × Ω, ℝ)} (hk : ∀ p : Ω × Ω, 0 ≤ k p) :
    MapsTo (spatialBevertonHoltRhs μ ϑ a k t) (ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0})
      (ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0}) := fun u hu ↦
  mem_ideStateSet_iff.mpr fun x ↦ by
    change 0 ≤ spatialBevertonHoltRhs μ ϑ a k t u x 0
    rw [spatialBevertonHolt_ideRhs_apply_general ϑ a k t hu x]
    have hux : 0 ≤ u x 0 := mem_ideStateSet_iff.mp hu x
    refine add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hϑ.2) (ha x)) hux)
      (by linarith)) (mul_nonneg hϑ.1 (integral_nonneg fun y ↦ ?_))
    have huy : 0 ≤ u y 0 := mem_ideStateSet_iff.mp hu y
    exact mul_nonneg (hk (x, y)) (div_nonneg (mul_nonneg (ha y) huy) (by linarith))

/-- Pointwise order-preservation of `spatialBevertonHoltRhs` on $U = C(\Omega, \mathbb{R}_+)$ for
$\vartheta \in [0, 1]$ and nonnegative growth and dispersal rates. -/
theorem spatialBevertonHoltRhs_mono {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) {a : ℤ → C(Ω, ℝ)} {t : ℤ} (ha : ∀ x : Ω, 0 ≤ a t x)
    {k : C(Ω × Ω, ℝ)} (hk : ∀ p : Ω × Ω, 0 ≤ k p) {u v : C(Ω, EucSpace 1)}
    (hu : u ∈ ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0})
    (hv : v ∈ ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0}) (huv : ∀ x : Ω, u x 0 ≤ v x 0) (x : Ω) :
    spatialBevertonHoltRhs μ ϑ a k t u x 0 ≤ spatialBevertonHoltRhs μ ϑ a k t v x 0 := by
  rw [spatialBevertonHolt_ideRhs_apply_general ϑ a k t hu x,
    spatialBevertonHolt_ideRhs_apply_general ϑ a k t hv x]
  have hu_pt : ∀ y : Ω, 0 ≤ u y 0 := fun y ↦ mem_ideStateSet_iff.mp hu y
  have hv_pt : ∀ y : Ω, 0 ≤ v y 0 := fun y ↦ mem_ideStateSet_iff.mp hv y
  have h1ϑ : 0 ≤ 1 - ϑ := sub_nonneg.mpr hϑ.2
  have hloc : (1 - ϑ) * a t x * u x 0 / (1 + u x 0) ≤
      (1 - ϑ) * a t x * v x 0 / (1 + v x 0) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (bhFrac_mono (hu_pt x) (huv x)) (mul_nonneg h1ϑ (ha x))
  have hint_u : Integrable (fun y : Ω ↦ k (x, y) * (a t y * u y 0 / (1 + u y 0))) μ :=
    integrable_of_continuous_compact
      ((k.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (((a t).continuous.mul ((EuclideanSpace.proj 0).continuous.comp u.continuous)).div
          (continuous_const.add ((EuclideanSpace.proj 0).continuous.comp u.continuous))
          fun y ↦ by linarith [hu_pt y]))
  have hint_v : Integrable (fun y : Ω ↦ k (x, y) * (a t y * v y 0 / (1 + v y 0))) μ :=
    integrable_of_continuous_compact
      ((k.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (((a t).continuous.mul ((EuclideanSpace.proj 0).continuous.comp v.continuous)).div
          (continuous_const.add ((EuclideanSpace.proj 0).continuous.comp v.continuous))
          fun y ↦ by linarith [hv_pt y]))
  refine add_le_add hloc (mul_le_mul_of_nonneg_left (integral_mono hint_u hint_v fun y ↦ ?_) hϑ.1)
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bhFrac_mono (hu_pt y) (huv y))
    (ha y)) (hk (x, y))

/-- Pointwise order-preservation of the discrete process `genSol` for `spatialBevertonHoltRhs` on
$U = C(\Omega, \mathbb{R}_+)$. -/
theorem genSol_spatialBevertonHoltRhs_mono {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {I : Set ℤ} (hI : IsDiscreteInterval I) {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1)
    {a : ℤ → C(Ω, ℝ)} (ha : ∀ s ∈ stepSet I, ∀ x : Ω, 0 ≤ a s x)
    {k : C(Ω × Ω, ℝ)} (hk : ∀ p : Ω × Ω, 0 ≤ k p) {τ t : ℤ} (hτ : τ ∈ I) (ht : t ∈ I)
    (hle : τ ≤ t) {u v : C(Ω, EucSpace 1)}
    (hu : u ∈ ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0})
    (hv : v ∈ ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0}) (huv : ∀ x : Ω, u x 0 ≤ v x 0) (x : Ω) :
    genSol (spatialBevertonHoltRhs μ ϑ a k) t τ u x 0 ≤
      genSol (spatialBevertonHoltRhs μ ϑ a k) t τ v x 0 := by
  have hMaps : ∀ s ∈ stepSet I, MapsTo (spatialBevertonHoltRhs μ ϑ a k s)
      (ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0}) (ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0}) :=
    fun s hs ↦ spatialBevertonHolt_mapsTo_of_nonneg hϑ (ha s hs) hk
  suffices ∀ (n : ℕ), τ + (n : ℤ) ∈ I → ∀ y : Ω,
      genSol (spatialBevertonHoltRhs μ ϑ a k) (τ + n) τ u y 0 ≤
        genSol (spatialBevertonHoltRhs μ ϑ a k) (τ + n) τ v y 0 by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = τ + n := ⟨(t - τ).toNat, by omega⟩
    exact this n ht x
  intro n; induction n with
  | zero => intro _ y; simpa using huv y
  | succ n ih =>
    intro hn1I y
    have hnI : τ + (n : ℤ) ∈ I := hI.mem_of_le_of_le hτ hn1I (by omega) (by omega)
    have hstep : τ + (n : ℤ) ∈ stepSet I := hI.mem_stepSet_of_lt hτ hn1I (by omega) (by omega)
    rw [show τ + ((n + 1 : ℕ) : ℤ) = τ + (n : ℤ) + 1 by omega,
      genSol_succ_of_le _ (by omega), genSol_succ_of_le _ (by omega)]
    exact spatialBevertonHoltRhs_mono hϑ (ha _ hstep) hk
      (genSol_mem hI hMaps hτ hnI (by omega) hu) (genSol_mem hI hMaps hτ hnI (by omega) hv)
      (ih hnI) y

end Monotonicity

/-! ### Construction and properties of the upper extremal entire solution $\phi^+$ -/

/-- Uniform one-step norm cap
$C_0 := \max\{1, \sup_{t \in \mathbb{I}'} ((1 - \vartheta) \alpha_t + \rho_t)\}$ for the spatial
Beverton--Holt integrodifference equation. -/
noncomputable def spatialBevertonHoltUpperCap {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] (I : Set ℤ) (μ : Measure Ω) (ϑ : ℝ) (a : ℤ → C(Ω, ℝ))
    (k : C(Ω × Ω, ℝ)) : ℝ :=
  max 1 (⨆ t : stepSet I, ((1 - ϑ) * spatialBevertonHoltMaxRate (a t.1) +
    urysohnBound μ (spatialBevertonHoltKappa ϑ (a t.1) k)))

lemma one_le_spatialBevertonHoltUpperCap {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (I : Set ℤ) (μ : Measure Ω) (ϑ : ℝ) (a : ℤ → C(Ω, ℝ)) (k : C(Ω × Ω, ℝ)) :
    1 ≤ spatialBevertonHoltUpperCap I μ ϑ a k := le_max_left _ _

/-- Constant continuous state map $x \mapsto c e_0$ in $C(\Omega, \mathbb{R}^1)$. -/
noncomputable def spatialBevertonHoltConstMap (Ω : Type*) [TopologicalSpace Ω] (c : ℝ) :
    C(Ω, EucSpace 1) :=
  ContinuousMap.const Ω (EuclideanSpace.single (0 : Fin 1) c)

@[simp] lemma spatialBevertonHoltConstMap_apply_zero {Ω : Type*} [TopologicalSpace Ω] (c : ℝ)
    (x : Ω) : spatialBevertonHoltConstMap Ω c x 0 = c := by
  simp [spatialBevertonHoltConstMap]

lemma spatialBevertonHoltConstMap_mem {Ω : Type*} [TopologicalSpace Ω] {c : ℝ} (hc : 0 ≤ c) :
    spatialBevertonHoltConstMap Ω c ∈ ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0} :=
  mem_ideStateSet_iff.mpr fun x ↦ by simp [hc]

/-- Upper extremal solution $\phi^+$ of the spatial Beverton--Holt integrodifference equation,
defined at each time $\tau \in \mathbb{Z}$ as the norm limit in $C(\Omega, \mathbb{R}^1)$ of
$n \mapsto \varphi(\tau; \tau - n, \bar u)$ from the absorbing cap $\bar u \equiv C_0$. -/
noncomputable def spatialBevertonHoltExtremalSol {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] (I : Set ℤ) (μ : Measure Ω) (ϑ : ℝ)
    (a : ℤ → C(Ω, ℝ)) (k : C(Ω × Ω, ℝ)) (τ : ℤ) : C(Ω, EucSpace 1) :=
  limUnder atTop fun n : ℕ ↦ genSol (spatialBevertonHoltRhs μ ϑ a k) τ (τ - n)
    (spatialBevertonHoltConstMap Ω (spatialBevertonHoltUpperCap I μ ϑ a k))

private lemma genSol_sub_succ {X : Type*} (F : ℤ → X → X) (τ : ℤ) (n : ℕ) (u : X) :
    genSol F τ (τ - ((n + 1 : ℕ) : ℤ)) u = genSol F τ (τ - n) (F (τ - ((n + 1 : ℕ) : ℤ)) u) := by
  rw [← genSol_process F (τ := τ - ((n + 1 : ℕ) : ℤ)) (s := τ - (n : ℤ)) (t := τ)
    (by omega) (by omega)]
  congr 1; rw [show (τ - (n : ℤ)) = (τ - ((n + 1 : ℕ) : ℤ)) + 1 by omega,
    genSol_succ_of_le _ le_rfl, genSol_self]

private lemma entireSolution_eq_genSol {X : Type*} {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {U : ℤ → Set X} {F : ℤ → X → X} {ψ : ℤ → X}
    (hψ : IsEntireSolution I U F ψ) {τ : ℤ} (hτ : τ ∈ I) (n : ℕ) :
    ψ τ = genSol F τ (τ - n) (ψ (τ - n)) := by
  induction n generalizing τ with
  | zero => simp
  | succ n ih =>
    have hτ1 : τ - 1 ∈ I := hI.sub_nat_mem hbot hτ 1
    have h1 := (isEntireSolution_iff.mp hψ).2 (τ - 1)
      (hI.mem_stepSet_of_lt hτ1 hτ le_rfl (by omega))
    rw [sub_add_cancel] at h1
    rw [h1, ih hτ1, show τ - 1 - (n : ℤ) = τ - ((n + 1 : ℕ) : ℤ) by omega,
      ← genSol_succ_of_le F (by omega : τ - ((n + 1 : ℕ) : ℤ) ≤ τ - 1), sub_add_cancel]

private lemma nonautFibre_graph {X : Type*} {I : Set ℤ} (f : ℤ → X) {τ : ℤ} (hτ : τ ∈ I) :
    nonautFibre {(t, f t) | t ∈ I} τ = {f τ} := by
  ext v; simp only [mem_nonautFibre_iff, mem_singleton_iff]
  exact ⟨fun ⟨t, _, h⟩ ↦ by cases h; rfl, fun hv ↦ hv ▸ ⟨τ, hτ, rfl⟩⟩

section ExtremalProperties

variable {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

private lemma stepSet_nonempty_of_unboundedBelow {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) : (stepSet I).Nonempty := by
  rcases (isDiscreteInterval_iff.mp hI).1 with ⟨t₀, ht₀⟩
  exact ⟨t₀ - 1, hI.mem_stepSet_of_lt (hI.sub_nat_mem hbot ht₀ 1) ht₀ le_rfl (by omega)⟩

private lemma bddAbove_bhStepBound {I : Set ℤ} {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1)
    {a : ℤ → C(Ω, ℝ)} (ha : ∀ t ∈ stepSet I, ∀ x : Ω, 0 < a t x)
    {k : C(Ω × Ω, ℝ)} (hk_pos : ∀ p : Ω × Ω, 0 < k p)
    (hbdd_α : BddAbove (Set.range fun t : stepSet I ↦ spatialBevertonHoltMaxRate (a t.1))) :
    BddAbove ((fun s ↦ (1 - ϑ) * spatialBevertonHoltMaxRate (a s)) '' stepSet I) ∧
      BddAbove ((fun s ↦ urysohnBound μ (spatialBevertonHoltKappa ϑ (a s) k)) '' stepSet I) ∧
      ∀ t ∈ stepSet I, (1 - ϑ) * spatialBevertonHoltMaxRate (a t) +
        urysohnBound μ (spatialBevertonHoltKappa ϑ (a t) k) ≤
          spatialBevertonHoltUpperCap I μ ϑ a k := by
  rcases hbdd_α with ⟨M, hM⟩
  have h1ϑ : 0 ≤ 1 - ϑ := sub_nonneg.mpr hϑ.2
  let Kmax : ℝ := ⨆ p : Ω × Ω, k p
  have hK_nn : 0 ≤ Kmax := (hk_pos (Classical.arbitrary (Ω × Ω))).le.trans
    (le_ciSup (isCompact_range k.continuous).bddAbove (Classical.arbitrary (Ω × Ω)))
  have hγ : ∀ s ∈ stepSet I, (1 - ϑ) * spatialBevertonHoltMaxRate (a s) ≤ (1 - ϑ) * M :=
    fun s hs ↦ mul_le_mul_of_nonneg_left (hM ⟨⟨s, hs⟩, rfl⟩) h1ϑ
  have hρ : ∀ s ∈ stepSet I, urysohnBound μ (spatialBevertonHoltKappa ϑ (a s) k) ≤
      μ.real Set.univ * (ϑ * M * Kmax) := fun s hs ↦
    (spatialBevertonHolt_hypH3 (μ := μ) hϑ (ha s hs) hk_pos).2.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM ⟨⟨s, hs⟩, rfl⟩) hϑ.1) hK_nn) ENNReal.toReal_nonneg)
  have hsum_bdd : BddAbove (Set.range fun t : stepSet I ↦
      (1 - ϑ) * spatialBevertonHoltMaxRate (a t.1) +
        urysohnBound μ (spatialBevertonHoltKappa ϑ (a t.1) k)) :=
    ⟨(1 - ϑ) * M + μ.real Set.univ * (ϑ * M * Kmax), by
      rintro _ ⟨⟨s, hs⟩, rfl⟩; exact add_le_add (hγ s hs) (hρ s hs)⟩
  refine ⟨⟨(1 - ϑ) * M, by rintro _ ⟨s, hs, rfl⟩; exact hγ s hs⟩,
    ⟨μ.real Set.univ * (ϑ * M * Kmax), by rintro _ ⟨s, hs, rfl⟩; exact hρ s hs⟩,
    fun t ht ↦ (le_ciSup hsum_bdd ⟨t, ht⟩).trans (le_max_right _ _)⟩

private lemma norm_spatialBevertonHoltRhs_le_upperCap {I : Set ℤ} {ϑ : ℝ}
    (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) {a : ℤ → C(Ω, ℝ)} (ha : ∀ t ∈ stepSet I, ∀ x : Ω, 0 < a t x)
    {k : C(Ω × Ω, ℝ)} (hk_pos : ∀ p : Ω × Ω, 0 < k p)
    (hbdd_α : BddAbove (Set.range fun t : stepSet I ↦ spatialBevertonHoltMaxRate (a t.1)))
    {t : ℤ} (ht : t ∈ stepSet I) {u : C(Ω, EucSpace 1)}
    (hu : u ∈ ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0}) :
    ‖spatialBevertonHoltRhs μ ϑ a k t u‖ ≤ spatialBevertonHoltUpperCap I μ ϑ a k := by
  rw [show spatialBevertonHoltRhs μ ϑ a k t u = _ from ideRhs_def μ _ _ _ t u]
  exact ((norm_add_le _ _).trans (add_le_add
    (norm_nemytskiiOp_le (spatialBevertonHolt_hypH1 hϑ (ha t ht)) hu)
    (norm_urysohnOp_le (spatialBevertonHolt_hypH2 hϑ (ha t ht))
      (spatialBevertonHolt_hypH3 hϑ (ha t ht) hk_pos).1 hu))).trans
    ((bddAbove_bhStepBound (μ := μ) hϑ ha hk_pos hbdd_α).2.2 t ht)

/-- Antitonicity of the pullback iterates $n \mapsto \varphi(\tau; \tau - n, u_c)(x)_0$ from any
constant state $c \ge C_0$. -/
theorem antitone_spatialBevertonHolt_pullbackFromConst {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) {a : ℤ → C(Ω, ℝ)}
    (ha : ∀ t ∈ stepSet I, ∀ x : Ω, 0 < a t x) {k : C(Ω × Ω, ℝ)} (hk_pos : ∀ p : Ω × Ω, 0 < k p)
    (hbdd_α : BddAbove (Set.range fun t : stepSet I ↦ spatialBevertonHoltMaxRate (a t.1)))
    {c : ℝ} (hc : spatialBevertonHoltUpperCap I μ ϑ a k ≤ c) {τ : ℤ} (hτ : τ ∈ I) (x : Ω) :
    Antitone fun n : ℕ ↦ genSol (spatialBevertonHoltRhs μ ϑ a k) τ (τ - n)
      (spatialBevertonHoltConstMap Ω c) x 0 := by
  have hc0 : 0 ≤ c := (zero_le_one.trans (one_le_spatialBevertonHoltUpperCap I μ ϑ a k)).trans hc
  have huc : spatialBevertonHoltConstMap Ω c ∈ ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0} :=
    spatialBevertonHoltConstMap_mem hc0
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hτn : τ - (n : ℤ) ∈ I := hI.sub_nat_mem hbot hτ n
  have hstep : τ - ((n + 1 : ℕ) : ℤ) ∈ stepSet I :=
    hI.mem_stepSet_of_lt (hI.sub_nat_mem hbot hτ (n + 1)) hτ le_rfl (by omega)
  rw [genSol_sub_succ]
  exact genSol_spatialBevertonHoltRhs_mono hI hϑ (fun s hs y ↦ (ha s hs y).le)
    (fun p ↦ (hk_pos p).le) hτn hτ (by omega)
    (spatialBevertonHolt_mapsTo hϑ (ha _ hstep) hk_pos huc) huc
    (fun y ↦ (apply_zero_le_norm _ y).trans
      ((norm_spatialBevertonHoltRhs_le_upperCap hϑ ha hk_pos hbdd_α hstep huc).trans
        (hc.trans_eq (spatialBevertonHoltConstMap_apply_zero c y).symm))) x

private lemma isPAC_spatialBevertonHolt {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) {a : ℤ → C(Ω, ℝ)}
    (ha : ∀ t ∈ stepSet I, ∀ x : Ω, 0 < a t x) {k : C(Ω × Ω, ℝ)} (hk_pos : ∀ p : Ω × Ω, 0 < k p)
    (hbdd_α : BddAbove (Set.range fun t : stepSet I ↦ spatialBevertonHoltMaxRate (a t.1)))
    (hProd : ∀ T ∈ I, Tendsto (fun n : ℕ ↦ (1 - ϑ) ^ n *
      ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, spatialBevertonHoltMaxRate (a s)) atTop (𝓝 0)) :
    IsPullbackAsymptoticallyCompact I
      (fun _ ↦ ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0}) (spatialBevertonHoltRhs μ ϑ a k) := by
  let Z : Set (EucSpace 1) := {z : EucSpace 1 | 0 ≤ z 0}
  have hZ : IsClosed Z := isClosed_Ici.preimage (EuclideanSpace.proj 0).continuous
  have hBdds := bddAbove_bhStepBound (μ := μ) hϑ ha hk_pos hbdd_α
  have hMaps : ∀ t ∈ stepSet I, MapsTo (spatialBevertonHoltRhs μ ϑ a k t)
      (ideStateSet Ω Z) (ideStateSet Ω Z) :=
    fun t ht ↦ spatialBevertonHolt_mapsTo hϑ (ha t ht) hk_pos
  have hdiss := prop_ide_dissipativity hI hZ
    (fun t ht ↦ spatialBevertonHolt_hypH1 hϑ (ha t ht))
    (fun t ht ↦ spatialBevertonHolt_hypH2 hϑ (ha t ht))
    (fun t ht ↦ (spatialBevertonHolt_hypH3 hϑ (ha t ht) hk_pos).1) hBdds.1 hBdds.2.1 hMaps
  refine isPullbackAsymptoticallyCompact_of_additive hI hbot hMaps
    (fun t _ u _ ↦ ideRhs_def μ _ _ Z t u)
    (fun t ht ↦ hasDarboCondition_iff.mpr ⟨_, hasDarboWith_nemytskiiOp
      (spatialBevertonHolt_hypH1 hϑ (ha t ht))⟩)
    (fun t ht ↦ isCompletelyContinuousOn_urysohnOp (spatialBevertonHolt_hypH2 hϑ (ha t ht))
      (spatialBevertonHolt_hypH3 hϑ (ha t ht) hk_pos).1)
    (isUniformlyPullbackDissipative_iff.mpr ⟨_, (hdiss.2.2.2.2 hbot).2.1⟩) fun T hT ↦ ?_
  have hprod_eq : ∀ n : ℕ, ∏ s ∈ Finset.Ico (T - (n : ℤ)) T,
      ((1 - ϑ) * spatialBevertonHoltMaxRate (a s)) = (1 - ϑ) ^ n *
        ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, spatialBevertonHoltMaxRate (a s) := fun n ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Int.card_Ico,
      show (T - (T - (n : ℤ))).toNat = n by omega]
  have hProd' := (hProd T hT).congr fun n ↦ (hprod_eq n).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hProd'
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ darboConst_nonneg _ _) fun n ↦ ?_
  gcongr with s hs
  · intro i _; exact darboConst_nonneg _ _
  · rw [Finset.mem_Ico] at hs
    exact darboConst_nemytskiiOp_le (spatialBevertonHolt_hypH1 hϑ
      (ha s (hI.mem_stepSet_of_lt (hI.sub_nat_mem hbot hT n) hT hs.1 hs.2)))

/-- Norm convergence in $C(\Omega, \mathbb{R}^1)$ of the pullback iterates from any constant upper
state $c \ge C_0$ to `spatialBevertonHoltExtremalSol`, together with the pointwise infimum
characterization. -/
theorem tendsto_spatialBevertonHoltExtremalSol {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) {a : ℤ → C(Ω, ℝ)}
    (ha : ∀ t ∈ stepSet I, ∀ x : Ω, 0 < a t x) {k : C(Ω × Ω, ℝ)} (hk_pos : ∀ p : Ω × Ω, 0 < k p)
    (hbdd_α : BddAbove (Set.range fun t : stepSet I ↦ spatialBevertonHoltMaxRate (a t.1)))
    (hProd : ∀ T ∈ I, Tendsto (fun n : ℕ ↦ (1 - ϑ) ^ n *
      ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, spatialBevertonHoltMaxRate (a s)) atTop (𝓝 0))
    {τ : ℤ} (hτ : τ ∈ I) :
    let C₀ := spatialBevertonHoltUpperCap I μ ϑ a k; let F := spatialBevertonHoltRhs μ ϑ a k
    let φPlus := spatialBevertonHoltExtremalSol I μ ϑ a k
    (∀ c : ℝ, C₀ ≤ c → Tendsto (fun n : ℕ ↦
        genSol F τ (τ - n) (spatialBevertonHoltConstMap Ω c)) atTop (𝓝 (φPlus τ))) ∧
      ∀ x : Ω, φPlus τ x 0 =
        ⨅ n : ℕ, genSol F τ (τ - n) (spatialBevertonHoltConstMap Ω C₀) x 0 := by
  intro C₀ F φPlus
  let Z : Set (EucSpace 1) := {z : EucSpace 1 | 0 ≤ z 0}; let U := ideStateSet Ω Z
  have hC0 : 0 ≤ C₀ := zero_le_one.trans (one_le_spatialBevertonHoltUpperCap I μ ϑ a k)
  have heval (x : Ω) : Continuous fun v : C(Ω, EucSpace 1) ↦ v x 0 :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_eval_const x)
  have hPAC := isPAC_spatialBevertonHolt (μ := μ) hI hbot hϑ ha hk_pos hbdd_α hProd
  have hMaps : ∀ t ∈ stepSet I, MapsTo (F t) U U :=
    fun t ht ↦ spatialBevertonHolt_mapsTo hϑ (ha t ht) hk_pos
  have hconv_of_ge : ∀ c : ℝ, C₀ ≤ c → ∃ w : C(Ω, EucSpace 1),
      Tendsto (fun n : ℕ ↦ genSol F τ (τ - n) (spatialBevertonHoltConstMap Ω c)) atTop (𝓝 w) ∧
      ∀ x : Ω, w x 0 = ⨅ n : ℕ, genSol F τ (τ - n) (spatialBevertonHoltConstMap Ω c) x 0 := by
    intro c hc
    have hc0 : 0 ≤ c := hC0.trans hc
    let uc := spatialBevertonHoltConstMap Ω c
    have huc : uc ∈ U := spatialBevertonHoltConstMap_mem hc0
    let seq : ℕ → C(Ω, EucSpace 1) := fun n ↦ genSol F τ (τ - n) uc
    have hbdd_below : ∀ x : Ω, BddBelow (range fun n : ℕ ↦ seq n x 0) := fun x ↦
      ⟨0, by
        rintro _ ⟨n, rfl⟩
        exact mem_ideStateSet_iff.mp
          (genSol_mem hI hMaps (hI.sub_nat_mem hbot hτ n) hτ (by omega) huc) x⟩
    have hpt_lim : ∀ x : Ω, Tendsto (fun n ↦ seq n x 0) atTop (𝓝 (⨅ n : ℕ, seq n x 0)) :=
      fun x ↦ tendsto_atTop_ciInf
        (antitone_spatialBevertonHolt_pullbackFromConst hI hbot hϑ ha hk_pos hbdd_α hc hτ x)
        (hbdd_below x)
    have huc_bdd : IsBounded (range fun _ : ℕ ↦ uc) :=
      isBounded_singleton.subset (by rintro _ ⟨_, rfl⟩; rfl)
    rcases (isPullbackAsymptoticallyCompact_iff.mp hPAC) τ hτ id tendsto_id
        (fun _ ↦ uc) huc_bdd (fun _ ↦ huc) with ⟨w, k₀, hk₀, hw_sub⟩
    have hw_eq : ∀ x : Ω, w x 0 = ⨅ n : ℕ, seq n x 0 := fun x ↦
      tendsto_nhds_unique (((heval x).tendsto w).comp hw_sub) ((hpt_lim x).comp hk₀.tendsto_atTop)
    refine ⟨w, tendsto_of_subseq_tendsto fun ns hns ↦ ?_, hw_eq⟩
    rcases (isPullbackAsymptoticallyCompact_iff.mp hPAC) τ hτ ns hns
        (fun _ ↦ uc) huc_bdd (fun _ ↦ huc) with ⟨w', ms, hms, hw'_sub⟩
    have hw'_eq : w' = w := by
      ext x i; rw [Fin.eq_zero i]
      exact (tendsto_nhds_unique (((heval x).tendsto w').comp hw'_sub)
        ((hpt_lim x).comp (hns.comp hms.tendsto_atTop))).trans (hw_eq x).symm
    exact ⟨ms, hw'_eq ▸ hw'_sub⟩
  rcases hconv_of_ge C₀ le_rfl with ⟨w₀, hw₀_lim, hw₀_val⟩
  have hφ_eq : φPlus τ = w₀ := hw₀_lim.limUnder_eq
  refine ⟨fun c hc ↦ ?_, fun x ↦ by rw [hφ_eq, hw₀_val x]⟩
  rcases hconv_of_ge c hc with ⟨wc, hwc_lim, _⟩
  suffices hwc_eq : wc = w₀ by rwa [hφ_eq, ← hwc_eq]
  have hc0 : 0 ≤ c := hC0.trans hc
  let u₀ := spatialBevertonHoltConstMap Ω C₀; let uc := spatialBevertonHoltConstMap Ω c
  ext x i; rw [Fin.eq_zero i]
  have hlim₀ : Tendsto (fun n : ℕ ↦ genSol F τ (τ - n) u₀ x 0) atTop (𝓝 (w₀ x 0)) :=
    ((heval x).tendsto w₀).comp hw₀_lim
  have hlimc : Tendsto (fun n : ℕ ↦ genSol F τ (τ - n) uc x 0) atTop (𝓝 (wc x 0)) :=
    ((heval x).tendsto wc).comp hwc_lim
  refine le_antisymm ?_ (le_of_tendsto_of_tendsto' hlim₀ hlimc fun n ↦
    genSol_spatialBevertonHoltRhs_mono hI hϑ (fun s hs y ↦ (ha s hs y).le) (fun p ↦ (hk_pos p).le)
      (hI.sub_nat_mem hbot hτ n) hτ (by omega) (spatialBevertonHoltConstMap_mem hC0)
      (spatialBevertonHoltConstMap_mem hc0) (fun y ↦ by simp [hc]) x)
  have hlimc1 : Tendsto (fun n : ℕ ↦ genSol F τ (τ - ((n + 1 : ℕ) : ℤ)) uc x 0) atTop
      (𝓝 (wc x 0)) := hlimc.comp (tendsto_add_atTop_nat 1)
  refine le_of_tendsto_of_tendsto' hlimc1 hlim₀ fun n ↦ ?_
  have hτn : τ - (n : ℤ) ∈ I := hI.sub_nat_mem hbot hτ n
  have hstep : τ - ((n + 1 : ℕ) : ℤ) ∈ stepSet I :=
    hI.mem_stepSet_of_lt (hI.sub_nat_mem hbot hτ (n + 1)) hτ le_rfl (by omega)
  dsimp only [Function.comp_apply]; rw [genSol_sub_succ F τ n uc]
  exact genSol_spatialBevertonHoltRhs_mono hI hϑ (fun s hs y ↦ (ha s hs y).le)
    (fun p ↦ (hk_pos p).le) hτn hτ (by omega)
    (hMaps _ hstep (spatialBevertonHoltConstMap_mem hc0)) (spatialBevertonHoltConstMap_mem hC0)
    (fun y ↦ (apply_zero_le_norm _ y).trans
      ((norm_spatialBevertonHoltRhs_le_upperCap hϑ ha hk_pos hbdd_α hstep
        (spatialBevertonHoltConstMap_mem hc0)).trans_eq
        (spatialBevertonHoltConstMap_apply_zero C₀ y).symm)) x

/-- `spatialBevertonHoltExtremalSol` is a bounded entire solution on $\mathbb{I}$ and lies in
every fibre of the bounded pullback attractor $\mathcal{A}^\star$. -/
theorem spatialBevertonHoltExtremalSol_isEntireSolution {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) {a : ℤ → C(Ω, ℝ)}
    (ha : ∀ t ∈ stepSet I, ∀ x : Ω, 0 < a t x) {k : C(Ω × Ω, ℝ)} (hk_pos : ∀ p : Ω × Ω, 0 < k p)
    (hbdd_α : BddAbove (Set.range fun t : stepSet I ↦ spatialBevertonHoltMaxRate (a t.1)))
    (hProd : ∀ T ∈ I, Tendsto (fun n : ℕ ↦ (1 - ϑ) ^ n *
      ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, spatialBevertonHoltMaxRate (a s)) atTop (𝓝 0)) :
    let Z : Set (EucSpace 1) := {z : EucSpace 1 | 0 ≤ z 0}; let U := ideStateSet Ω Z
    let F := spatialBevertonHoltRhs μ ϑ a k
    let φPlus := spatialBevertonHoltExtremalSol I μ ϑ a k
    IsEntireSolution I (fun _ ↦ U) F φPlus ∧ IsBounded (φPlus '' I) ∧
      (∀ t ∈ I, ‖φPlus t‖ ≤ spatialBevertonHoltUpperCap I μ ϑ a k) ∧
      ∀ 𝒜star : Set (ℤ × C(Ω, EucSpace 1)),
        IsPullbackAttractor I (fun _ ↦ U) F 𝒜star → IsBoundedNonaut I 𝒜star →
          ∀ t ∈ I, (t, φPlus t) ∈ 𝒜star := by
  intro Z U F φPlus
  let C₀ := spatialBevertonHoltUpperCap I μ ϑ a k
  have hC0 : 0 ≤ C₀ := zero_le_one.trans (one_le_spatialBevertonHoltUpperCap I μ ϑ a k)
  let uBar := spatialBevertonHoltConstMap Ω C₀
  have huBar : uBar ∈ U := spatialBevertonHoltConstMap_mem hC0
  have hU_cl : IsClosed U := isClosed_ideStateSet
    (isClosed_Ici.preimage (EuclideanSpace.proj 0).continuous)
  have hMaps : ∀ t ∈ stepSet I, MapsTo (F t) U U :=
    fun t ht ↦ spatialBevertonHolt_mapsTo hϑ (ha t ht) hk_pos
  have hlim : ∀ τ ∈ I, Tendsto (fun n : ℕ ↦ genSol F τ (τ - n) uBar) atTop (𝓝 (φPlus τ)) :=
    fun τ hτ ↦ (tendsto_spatialBevertonHoltExtremalSol hI hbot hϑ ha hk_pos hbdd_α hProd hτ).1
      C₀ le_rfl
  have hφ_U : ∀ t ∈ I, φPlus t ∈ U := fun t ht ↦ hU_cl.mem_of_tendsto (hlim t ht)
    (Eventually.of_forall fun n ↦
      genSol_mem hI hMaps (hI.sub_nat_mem hbot ht n) ht (by omega) huBar)
  have hφ_norm : ∀ t ∈ I, ‖φPlus t‖ ≤ C₀ := fun t ht ↦ by
    have hstep : t - 1 ∈ stepSet I :=
      hI.mem_stepSet_of_lt (hI.sub_nat_mem hbot ht 1) ht le_rfl (by omega)
    have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖genSol F t (t - ((n + 1 : ℕ) : ℤ)) uBar‖) atTop
        (𝓝 ‖φPlus t‖) :=
      (continuous_norm.tendsto _).comp ((hlim t ht).comp (tendsto_add_atTop_nat 1))
    refine le_of_tendsto' hnorm_lim fun n ↦ ?_
    have hprev := genSol_mem hI hMaps (hI.sub_nat_mem hbot ht (n + 1))
      (hI.sub_nat_mem hbot ht 1) (by omega) huBar
    rw [show genSol F t (t - ((n + 1 : ℕ) : ℤ)) uBar =
      genSol F ((t - 1) + 1) (t - ((n + 1 : ℕ) : ℤ)) uBar by rw [sub_add_cancel],
      genSol_succ_of_le F (by omega)]
    exact norm_spatialBevertonHoltRhs_le_upperCap hϑ ha hk_pos hbdd_α hstep hprev
  have hφ_ent : IsEntireSolution I (fun _ ↦ U) F φPlus := by
    refine isEntireSolution_iff.mpr ⟨hφ_U, fun t ht ↦ ?_⟩
    have htI := (mem_stepSet_iff.mp ht).1; have ht1I := (mem_stepSet_iff.mp ht).2
    have hF_cont : ContinuousOn (F t) U :=
      ((lipschitzOnWith_nemytskiiOp (spatialBevertonHolt_hypH1 hϑ (ha t ht))).continuousOn.add
        (continuousOn_urysohnOp (spatialBevertonHolt_hypH2 hϑ (ha t ht))
          (spatialBevertonHolt_hypH3 hϑ (ha t ht) hk_pos).1)).congr
        fun u _ ↦ ideRhs_def μ _ _ Z t u
    have h1 : Tendsto (fun n : ℕ ↦ F t (genSol F t (t - n) uBar)) atTop (𝓝 (F t (φPlus t))) :=
      (hF_cont.continuousWithinAt (hφ_U t htI)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hlim t htI)
          (Eventually.of_forall fun n ↦
            genSol_mem hI hMaps (hI.sub_nat_mem hbot htI n) htI (by omega) huBar))
    have h2 : Tendsto (fun n : ℕ ↦ F t (genSol F t (t - n) uBar)) atTop (𝓝 (φPlus (t + 1))) := by
      refine ((hlim (t + 1) ht1I).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [show t + 1 - ((n + 1 : ℕ) : ℤ) = t - (n : ℤ) by omega, genSol_succ_of_le F (by omega)]
    exact tendsto_nhds_unique h2 h1
  have hφ_bdd : IsBounded (φPlus '' I) :=
    Metric.isBounded_closedBall.subset (by
      rintro _ ⟨t, ht, rfl⟩; exact mem_closedBall_zero_iff.mpr (hφ_norm t ht))
  refine ⟨hφ_ent, hφ_bdd, hφ_norm, fun 𝒜star hAtt hBdd t ht ↦ ?_⟩
  rw [isPullbackAttractor_eq_bounded_entire_solutions hI hbot hAtt hBdd]
  exact ⟨mem_extDomain_iff.mpr ⟨ht, hφ_U t ht⟩, φPlus, hφ_ent, hφ_bdd, rfl⟩

/-- Upper attractor enclosure: every state $(t, u)$ in the bounded pullback attractor
$\mathcal{A}^\star$ of the spatial Beverton--Holt integrodifference equation satisfies
$0 \le u(x)_0 \le \phi^+_t(x)_0$ for all $x \in \Omega$. -/
theorem spatialBevertonHolt_attractor_subset_extremalInterval {I : Set ℤ}
    (hI : IsDiscreteInterval I) (hbot : IsUnboundedBelow I) {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1)
    {a : ℤ → C(Ω, ℝ)} (ha : ∀ t ∈ stepSet I, ∀ x : Ω, 0 < a t x)
    {k : C(Ω × Ω, ℝ)} (hk_pos : ∀ p : Ω × Ω, 0 < k p)
    (hbdd_α : BddAbove (Set.range fun t : stepSet I ↦ spatialBevertonHoltMaxRate (a t.1)))
    (hProd : ∀ T ∈ I, Tendsto (fun n : ℕ ↦ (1 - ϑ) ^ n *
      ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, spatialBevertonHoltMaxRate (a s)) atTop (𝓝 0))
    {𝒜star : Set (ℤ × C(Ω, EucSpace 1))}
    (hAtt : IsPullbackAttractor I (fun _ ↦ ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0})
      (spatialBevertonHoltRhs μ ϑ a k) 𝒜star)
    (hBdd : IsBoundedNonaut I 𝒜star) :
    let U := ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0}
    let φPlus := spatialBevertonHoltExtremalSol I μ ϑ a k
    𝒜star ⊆ {p ∈ extDomain I (fun _ ↦ U) | ∀ x : Ω, 0 ≤ p.2 x 0 ∧ p.2 x 0 ≤ φPlus p.1 x 0} := by
  intro U φPlus
  let F := spatialBevertonHoltRhs μ ϑ a k
  let C₀ := spatialBevertonHoltUpperCap I μ ϑ a k
  let uBar := spatialBevertonHoltConstMap Ω C₀
  have hC0 : 0 ≤ C₀ := zero_le_one.trans (one_le_spatialBevertonHoltUpperCap I μ ϑ a k)
  rcases spatialBevertonHolt_pullbackAttractor (μ := μ) hI hbot hϑ ha hk_pos hbdd_α hProd with
    ⟨𝒜₀, _, _, hSub𝒜₀, _, hUniq₀⟩
  have hEq : 𝒜star = 𝒜₀ := hUniq₀ 𝒜star hAtt hBdd
  have hchar := isPullbackAttractor_eq_bounded_entire_solutions hI hbot hAtt hBdd
  rintro ⟨τ, u⟩ hu
  have hu_char := hchar ▸ hu
  rcases hu_char with ⟨hp_ext, ψ, hψ_ent, hψ_bdd, hψ_τ⟩
  dsimp only at hψ_τ
  have hτ : τ ∈ I := (mem_extDomain_iff.mp hp_ext).1
  have hu_U : u ∈ U := (mem_extDomain_iff.mp hp_ext).2
  refine ⟨hp_ext, fun x ↦ ⟨mem_ideStateSet_iff.mp hu_U x, ?_⟩⟩
  have hlim_pt : Tendsto (fun n : ℕ ↦ genSol F τ (τ - n) uBar x 0) atTop (𝓝 (φPlus τ x 0)) :=
    (((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
      (continuous_eval_const x)).tendsto _).comp
      ((tendsto_spatialBevertonHoltExtremalSol hI hbot hϑ ha hk_pos hbdd_α hProd hτ).1 C₀ le_rfl)
  refine ge_of_tendsto' hlim_pt fun n ↦ ?_
  have hτn : τ - (n : ℤ) ∈ I := hI.sub_nat_mem hbot hτ n
  have hψn_mem : (τ - (n : ℤ), ψ (τ - n)) ∈ 𝒜₀ := by
    rw [← hEq, hchar]
    exact ⟨mem_extDomain_iff.mpr ⟨hτn, (isEntireSolution_iff.mp hψ_ent).1 _ hτn⟩,
      ψ, hψ_ent, hψ_bdd, rfl⟩
  have hψn_abs := mem_ideAbsorbingSet_iff.mp (hSub𝒜₀ hψn_mem)
  have hidx_step : ideStepIndex I (τ - n) ∈ stepSet I :=
    ideStepIndex_mem_stepSet hI (stepSet_nonempty_of_unboundedBelow hI hbot) hτn
  have hψn_norm : ‖ψ (τ - n)‖ ≤ C₀ := hψn_abs.2.2.trans
    ((bddAbove_bhStepBound (μ := μ) hϑ ha hk_pos hbdd_α).2.2 _ hidx_step)
  rw [← hψ_τ, entireSolution_eq_genSol (F := F) (ψ := ψ) hI hbot hψ_ent hτ n]
  exact genSol_spatialBevertonHoltRhs_mono hI hϑ (fun s hs y ↦ (ha s hs y).le)
    (fun p ↦ (hk_pos p).le) hτn hτ (by omega) hψn_abs.2.1 (spatialBevertonHoltConstMap_mem hC0)
    (fun y ↦ (apply_zero_le_norm _ y).trans
      (hψn_norm.trans_eq (spatialBevertonHoltConstMap_apply_zero C₀ y).symm)) x

/-- Pullback attraction of the extremal entire solution $\phi^+$ from above: $\phi^+$ pullback
attracts every bounded nonautonomous set $\mathcal{B} \subseteq \mathcal{U}$ whose fibres lie
pointwise above $\phi^+$. -/
theorem spatialBevertonHoltExtremalSol_pullbackAttracts_above {I : Set ℤ}
    (hI : IsDiscreteInterval I) (hbot : IsUnboundedBelow I) {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1)
    {a : ℤ → C(Ω, ℝ)} (ha : ∀ t ∈ stepSet I, ∀ x : Ω, 0 < a t x)
    {k : C(Ω × Ω, ℝ)} (hk_pos : ∀ p : Ω × Ω, 0 < k p)
    (hbdd_α : BddAbove (Set.range fun t : stepSet I ↦ spatialBevertonHoltMaxRate (a t.1)))
    (hProd : ∀ T ∈ I, Tendsto (fun n : ℕ ↦ (1 - ϑ) ^ n *
      ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, spatialBevertonHoltMaxRate (a s)) atTop (𝓝 0))
    {ℬ : Set (ℤ × C(Ω, EucSpace 1))}
    (hℬ_sub : ℬ ⊆ extDomain I (fun _ ↦ ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0}))
    (hℬ_bdd : IsBoundedNonaut I ℬ)
    (hℬ_above : ∀ t ∈ I, ∀ u ∈ nonautFibre ℬ t, ∀ x : Ω,
      spatialBevertonHoltExtremalSol I μ ϑ a k t x 0 ≤ u x 0) :
    PullbackAttracts I (spatialBevertonHoltRhs μ ϑ a k)
      {(t, spatialBevertonHoltExtremalSol I μ ϑ a k t) | t ∈ I} ℬ := by
  let U := ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0}
  let F := spatialBevertonHoltRhs μ ϑ a k
  let φPlus := spatialBevertonHoltExtremalSol I μ ϑ a k
  let C₀ := spatialBevertonHoltUpperCap I μ ϑ a k
  have hφ_ent := (spatialBevertonHoltExtremalSol_isEntireSolution (μ := μ)
    hI hbot hϑ ha hk_pos hbdd_α hProd).1
  rcases isBoundedNonaut_iff.mp hℬ_bdd with ⟨R, u₀, _, hBall⟩
  let M : ℝ := max C₀ (R + ‖u₀‖)
  have hCM : C₀ ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := (zero_le_one.trans (one_le_spatialBevertonHoltUpperCap I μ ϑ a k)).trans hCM
  let uM := spatialBevertonHoltConstMap Ω M
  rw [pullbackAttracts_iff]; intro τ hτ
  rw [nonautFibre_graph φPlus hτ]
  have hlimM := (tendsto_spatialBevertonHoltExtremalSol (μ := μ)
    hI hbot hϑ ha hk_pos hbdd_α hProd hτ).1 M hCM
  have hlim_rhs : Tendsto (fun s : ℕ ↦ ENNReal.ofReal ‖genSol F τ (τ - s) uM - φPlus τ‖)
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_iff_norm_sub_tendsto_zero.mp hlimM)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
    (fun _ ↦ zero_le) fun s ↦ Metric.hausdorffESemidist_le_iff.mpr ?_
  rintro _ ⟨u, hu, rfl⟩
  have hτs : τ - (s : ℤ) ∈ I := hI.sub_nat_mem hbot hτ s
  have hu_U : u ∈ U := (mem_extDomain_iff.mp (hℬ_sub (mem_nonautFibre_iff.mp hu))).2
  have hu_norm : ‖u‖ ≤ M := by
    have hdist : ‖u - u₀‖ < R := by simpa [dist_eq_norm] using hBall (τ - s) hτs hu
    have htri : ‖u‖ ≤ ‖u - u₀‖ + ‖u₀‖ := by simpa [sub_add_cancel] using norm_add_le (u - u₀) u₀
    exact (htri.trans (by linarith)).trans (le_max_right _ _)
  have hlow : ∀ x : Ω, φPlus τ x 0 ≤ genSol F τ (τ - s) u x 0 := fun x ↦ by
    rw [entireSolution_eq_genSol (F := F) (ψ := φPlus) hI hbot hφ_ent hτ s]
    exact genSol_spatialBevertonHoltRhs_mono hI hϑ (fun r hr y ↦ (ha r hr y).le)
      (fun p ↦ (hk_pos p).le) hτs hτ (by omega) ((isEntireSolution_iff.mp hφ_ent).1 _ hτs) hu_U
      (hℬ_above (τ - s) hτs u hu) x
  have hhigh : ∀ x : Ω, genSol F τ (τ - s) u x 0 ≤ genSol F τ (τ - s) uM x 0 := fun x ↦
    genSol_spatialBevertonHoltRhs_mono hI hϑ (fun r hr y ↦ (ha r hr y).le)
      (fun p ↦ (hk_pos p).le) hτs hτ (by omega) hu_U (spatialBevertonHoltConstMap_mem hM0)
      (fun y ↦ (apply_zero_le_norm u y).trans
        (hu_norm.trans_eq (spatialBevertonHoltConstMap_apply_zero M y).symm)) x
  rw [Metric.infEDist_singleton, edist_dist, dist_eq_norm]
  refine ENNReal.ofReal_le_ofReal ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_)
  rw [ContinuousMap.sub_apply, norm_euc1_eq_abs', PiLp.sub_apply,
    abs_of_nonneg (sub_nonneg.mpr (hlow x))]
  have hdiff : genSol F τ (τ - s) uM x 0 - φPlus τ x 0 ≤ ‖genSol F τ (τ - s) uM - φPlus τ‖ := by
    simpa using apply_zero_le_norm (genSol F τ (τ - s) uM - φPlus τ) x
  linarith [hhigh x]

/-- Pullback convergence in $C(\Omega, \mathbb{R}^1)$ to $\phi^+_\tau$ from any constant initial
function $u_c(x) \equiv c$ lying pointwise above $\phi^+$ on $\mathbb{I}$. -/
theorem spatialBevertonHoltExtremalSol_pullbackAttracts_const {I : Set ℤ}
    (hI : IsDiscreteInterval I) (hbot : IsUnboundedBelow I) {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1)
    {a : ℤ → C(Ω, ℝ)} (ha : ∀ t ∈ stepSet I, ∀ x : Ω, 0 < a t x)
    {k : C(Ω × Ω, ℝ)} (hk_pos : ∀ p : Ω × Ω, 0 < k p)
    (hbdd_α : BddAbove (Set.range fun t : stepSet I ↦ spatialBevertonHoltMaxRate (a t.1)))
    (hProd : ∀ T ∈ I, Tendsto (fun n : ℕ ↦ (1 - ϑ) ^ n *
      ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, spatialBevertonHoltMaxRate (a s)) atTop (𝓝 0))
    {c : ℝ} (hc_above : ∀ t ∈ I, ∀ x : Ω, spatialBevertonHoltExtremalSol I μ ϑ a k t x 0 ≤ c) :
    ∀ τ ∈ I, Tendsto (fun s : ℕ ↦ genSol (spatialBevertonHoltRhs μ ϑ a k) τ (τ - s)
      (spatialBevertonHoltConstMap Ω c))
      atTop (𝓝 (spatialBevertonHoltExtremalSol I μ ϑ a k τ)) := by
  intro τ hτ
  have hφ_ent := (spatialBevertonHoltExtremalSol_isEntireSolution (μ := μ)
    hI hbot hϑ ha hk_pos hbdd_α hProd).1
  have hc0 : 0 ≤ c := (mem_ideStateSet_iff.mp ((isEntireSolution_iff.mp hφ_ent).1 τ hτ)
    (Classical.arbitrary Ω)).trans (hc_above τ hτ (Classical.arbitrary Ω))
  let uc := spatialBevertonHoltConstMap Ω c
  let ℬ : Set (ℤ × C(Ω, EucSpace 1)) := I ×ˢ ({uc} : Set C(Ω, EucSpace 1))
  have hℬ_sub : ℬ ⊆ extDomain I (fun _ ↦ ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0}) := by
    rintro ⟨t, u⟩ ⟨ht, hu⟩; rw [mem_singleton_iff] at hu; subst hu
    exact mem_extDomain_iff.mpr ⟨ht, spatialBevertonHoltConstMap_mem hc0⟩
  have hℬ_bdd : IsBoundedNonaut I ℬ :=
    isBoundedNonaut_iff.mpr ⟨1, uc, zero_lt_one, fun t ht u hu ↦ by
      rw [nonautFibre_prod ht, mem_singleton_iff] at hu; simp [hu]⟩
  have hℬ_above : ∀ t ∈ I, ∀ u ∈ nonautFibre ℬ t, ∀ x : Ω,
      spatialBevertonHoltExtremalSol I μ ϑ a k t x 0 ≤ u x 0 := fun t ht u hu x ↦ by
    rw [nonautFibre_prod ht, mem_singleton_iff] at hu; simpa [hu, uc] using hc_above t ht x
  have hattr := (pullbackAttracts_iff.mp (spatialBevertonHoltExtremalSol_pullbackAttracts_above
    (μ := μ) hI hbot hϑ ha hk_pos hbdd_α hProd hℬ_sub hℬ_bdd hℬ_above)) τ hτ
  rw [nonautFibre_graph (spatialBevertonHoltExtremalSol I μ ϑ a k) hτ] at hattr
  have hed : Tendsto (fun s : ℕ ↦ edist (genSol (spatialBevertonHoltRhs μ ϑ a k) τ (τ - s) uc)
      (spatialBevertonHoltExtremalSol I μ ϑ a k τ)) atTop (𝓝 0) :=
    hattr.congr fun s ↦ by
      rw [nonautFibre_prod (hI.sub_nat_mem hbot hτ s), image_singleton,
        Metric.hausdorffESemidist_singleton]
  exact EMetric.tendsto_nhds.mpr fun ε hε ↦ hed.eventually (Iio_mem_nhds hε)

end ExtremalProperties

/-! ### Concrete extremal-solution instantiation on $[-\pi, \pi]$ -/

/-- Concrete instantiation of the extremal entire solution $\phi^+$ on $\Omega = [-\pi, \pi]$ with
restricted Lebesgue measure, $a_t(x) = 3 - \sin(t x / 10)$, and Laplace dispersal kernel
$k(x, y) = \frac{10}{2} e^{-10 |x - y|}$ for all $\vartheta \in (3/4, 1]$: $\phi^+$ is a bounded
entire solution in $\mathcal{A}^\star$, encloses $\mathcal{A}^\star$ via
$\mathcal{A}^\star \subseteq \{(t, u) \in \mathbb{Z} \times U : 0 \le u(x)_0 \le \phi^+_t(x)_0\}$,
and pullback attracts every bounded nonautonomous set lying above $\phi^+$. -/
theorem spatialBevertonHolt_example_extremal :
    let Ω := Set.Icc (-Real.pi) Real.pi
    let μ : Measure Ω := Measure.comap Subtype.val (volume : Measure ℝ)
    let U := ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0}
    let a := spatialBevertonHoltExampleGrowthRate; let k := spatialBevertonHoltLaplaceKernel
    let F := fun ϑ ↦ spatialBevertonHoltRhs μ ϑ a k
    let φPlus := fun ϑ ↦ spatialBevertonHoltExtremalSol Set.univ μ ϑ a k
    ∀ ϑ ∈ Set.Ioc (3 / 4 : ℝ) 1,
      IsEntireSolution Set.univ (fun _ ↦ U) (F ϑ) (φPlus ϑ) ∧
        IsBounded ((φPlus ϑ) '' Set.univ) ∧
        ∃ 𝒜star : Set (ℤ × C(Ω, EucSpace 1)),
          IsPullbackAttractor Set.univ (fun _ ↦ U) (F ϑ) 𝒜star ∧
            IsBoundedNonaut Set.univ 𝒜star ∧ (∀ t : ℤ, (t, φPlus ϑ t) ∈ 𝒜star) ∧
            𝒜star ⊆ {p ∈ extDomain Set.univ (fun _ ↦ U) |
              ∀ x : Ω, 0 ≤ p.2 x 0 ∧ p.2 x 0 ≤ φPlus ϑ p.1 x 0} ∧
            ∀ ℬ ⊆ extDomain Set.univ (fun _ ↦ U), IsBoundedNonaut Set.univ ℬ →
              (∀ t : ℤ, ∀ u ∈ nonautFibre ℬ t, ∀ x : Ω, φPlus ϑ t x 0 ≤ u x 0) →
                PullbackAttracts Set.univ (F ϑ)
                  {(t, φPlus ϑ t) | t ∈ (Set.univ : Set ℤ)} ℬ := by
  intro Ω μ U a k F φPlus ϑ hϑ
  have : Nonempty Ω := ⟨⟨0, neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩⟩
  rcases spatialBevertonHolt_example_instantiation with
    ⟨hfin, _, ha_pair, hbdd_α, hk_pos, _, hAttr_all⟩
  have : IsFiniteMeasure μ := hfin
  have hϑ_icc : ϑ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hϑ.1], hϑ.2⟩
  have ha_pos : ∀ t ∈ stepSet (Set.univ : Set ℤ), ∀ x : Ω, 0 < a t x := fun t _ ↦ (ha_pair t).1
  rcases hAttr_all ϑ hϑ with ⟨hProd, 𝒜star, hAtt, hBdd, _, _, _⟩
  have hext := spatialBevertonHoltExtremalSol_isEntireSolution (μ := μ)
    isDiscreteInterval_univ isUnboundedBelow_univ hϑ_icc ha_pos hk_pos hbdd_α hProd
  exact ⟨hext.1, hext.2.1, 𝒜star, hAtt, hBdd, fun t ↦ hext.2.2.2 𝒜star hAtt hBdd t trivial,
    spatialBevertonHolt_attractor_subset_extremalInterval (μ := μ)
      isDiscreteInterval_univ isUnboundedBelow_univ hϑ_icc ha_pos hk_pos hbdd_α hProd hAtt hBdd,
    fun ℬ hℬ_sub hℬ_bdd hℬ_above ↦ spatialBevertonHoltExtremalSol_pullbackAttracts_above (μ := μ)
      isDiscreteInterval_univ isUnboundedBelow_univ hϑ_icc ha_pos hk_pos hbdd_α hProd hℬ_sub
      hℬ_bdd fun t _ ↦ hℬ_above t⟩

end Papers.arxiv_2205_05556

end
