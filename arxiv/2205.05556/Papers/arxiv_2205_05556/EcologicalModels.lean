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

public import Papers.arxiv_2205_05556.SpatialRickerOperators
public import Papers.arxiv_2205_05556.AsymptoticallyAutonomous
public import Papers.arxiv_2205_05556.AsymptoticallyAutonomousBanach
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Spatial Ricker Integrodifference Equations: Forward Limit Sets and Laplace Instantiations

Autonomous contraction, qualitative and exponential asymptotically autonomous forward limit sets,
explicit two-regime parameter schedules, and Laplace-kernel instantiations for the spatial Ricker
integrodifference equation from Section 5 (Example 5.6 and Figure 2) of `arXiv:2205.05556v1`,
formalized under standard Lean axioms.

## Main declarations

* `existsUnique_fixedPoint_spatialRickerOp`: unique globally attractive fixed point `uStar` and
  autonomous absorbing closed balls on `rickerCone Ω` when `αPlus * rickerKernelGamma μ k < 1`.
* `forwardLimitSets_spatialRicker_eq_singleton`: singleton forward limit sets `{uStar}` under
  qualitative asymptotic autonomy `α_t → α_+` and `b_t → b_+` with `α_+ * γ < 1`.
* `forwardLimitSets_spatialRicker_semilinear_exp`: quantitative exponential trajectory convergence
  and singleton forward limit sets `{uStar}` under semilinear exponential convergence.
* `rickerScheduleAlpha`, `rickerScheduleB`, `prod_rickerScheduleAlpha_div_le`,
  `spatialRicker_schedule_pullback_and_forward`: two-regime schedule, product growth bound
  $\exp(1 / (1 - \alpha))$, and joint pullback attractor and forward limit sets.
* `laplaceHabitat`, `laplaceMeasure`, `laplaceKernel`, `rickerKernelGamma_laplaceKernel`,
  `figure2Inhomogeneity`, `figure2Inhomogeneity_nonneg`,
  `spatialRicker_figure2_pullback_and_forward`,
  `spatialRicker_laplace_joint_pullback_and_forward`: Laplace dispersal kernel on `[-L, L]` with
  exact mass $\gamma = 1 - e^{-a L}$ and joint pullback and forward dynamics on `[-10, 10]`.

## Source correspondence

* `ForwardPullbackDynamics.tex`, Section 5 (,
  Example 5.6, L1447--1516):
  * Asymptotically autonomous spatial Ricker equation and autonomous contraction
    (, L1447--1462): `existsUnique_fixedPoint_spatialRickerOp`,
    `forwardLimitSets_spatialRicker_eq_singleton`.
  * Semilinear exponential convergence criterion (, L1463--1481):
    `forwardLimitSets_spatialRicker_semilinear_exp`.
  * Two-regime schedule and product estimate (L1482--1506): `rickerScheduleAlpha`,
    `rickerScheduleB`, `prod_rickerScheduleAlpha_div_le`,
    `spatialRicker_schedule_pullback_and_forward`.
  * Laplace kernel mass $\gamma = 1 - e^{-a L}$ and Figure 2 instantiation
    (, `ricker.pdf`, L1507--1515): `laplaceHabitat`, `laplaceMeasure`,
    `laplaceKernel`, `rickerKernelGamma_laplaceKernel`, `figure2Inhomogeneity`,
    `figure2Inhomogeneity_nonneg`, `spatialRicker_figure2_pullback_and_forward`,
    `spatialRicker_laplace_joint_pullback_and_forward`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_05556

open Set Filter Topology Bornology MeasureTheory
open scoped NNReal ENNReal

/-! ### Autonomous contraction, forward limit sets, and two-regime schedule -/

section ForwardRicker

local instance instNonemptyRickerCone {Ω : Type*} [TopologicalSpace Ω] :
    Nonempty (rickerCone Ω) := ⟨⟨0, zero_mem_rickerCone⟩⟩
local instance instCompleteSpaceRickerCone {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] :
    CompleteSpace (rickerCone Ω) :=
  completeSpace_coe_iff_isComplete.mpr isClosed_rickerCone.isComplete

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Autonomous spatial Ricker contraction: when `μ Set.univ ≠ 0`, `0 ≤ αPlus`, `0 ≤ k`,
`0 ≤ bPlus`, and `αPlus * rickerKernelGamma μ k < 1`, `spatialRickerOp μ αPlus k bPlus` has a
unique fixed point `uStar ∈ rickerCone Ω`, `{uStar}` is the global attractor on `rickerCone Ω`,
and closed balls of radius `≥ αPlus * Real.exp (-1) * rickerKernelGamma μ k + ‖bPlus‖` are
autonomous absorbing sets. -/
theorem existsUnique_fixedPoint_spatialRickerOp (hμ : μ Set.univ ≠ 0)
    {αPlus : ℝ} (hαPlus : 0 ≤ αPlus) {k : C(Ω × Ω, ℝ)} (hk : ∀ p, 0 ≤ k p)
    {bPlus : C(Ω, ℝ)} (hbPlus : ∀ x, 0 ≤ bPlus x)
    (hContr : αPlus * rickerKernelGamma μ k < 1) :
    let U := rickerCone Ω; let f := spatialRickerOp μ αPlus k bPlus
    ∃! uStar : C(Ω, EucSpace 1), uStar ∈ U ∧ f uStar = uStar ∧ IsGlobalAttractorOn U f {uStar} ∧
      ∀ R_abs : ℝ, αPlus * Real.exp (-1) * rickerKernelGamma μ k + ‖bPlus‖ ≤ R_abs →
        uStar ∈ U ∩ Metric.closedBall 0 R_abs ∧
          IsAutonomousAbsorbingOn U f (U ∩ Metric.closedBall 0 R_abs) := by
  intro U f
  have hMaps : MapsTo f U U := mapsTo_spatialRickerOp hμ hαPlus hk hbPlus
  have hq_nn := mul_nonneg hαPlus (rickerKernelGamma_nonneg (μ := μ) hk)
  let q : ℝ≥0 := ⟨αPlus * rickerKernelGamma μ k, hq_nn⟩
  let fSub : rickerCone Ω → rickerCone Ω := fun u ↦ ⟨f u.1, hMaps u.2⟩
  have hfSub : ContractingWith q fSub := ⟨hContr, fun u v ↦ by
    rw [edist_dist, edist_dist, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
      ← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal _ ≤ ENNReal.ofReal (αPlus * rickerKernelGamma μ k) * ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul hq_nn]
    exact ENNReal.ofReal_le_ofReal (norm_spatialRickerOp_sub_le hαPlus hk bPlus u.2 v.2)⟩
  let uSub : rickerCone Ω := ContractingWith.fixedPoint fSub hfSub
  let uStar : C(Ω, EucSpace 1) := uSub.1; have huStar_U : uStar ∈ U := uSub.2
  have hfix : f uStar = uStar := congrArg Subtype.val hfSub.fixedPoint_isFixedPt
  have hIter_mem : ∀ s : ℕ, ∀ u ∈ U, f^[s] u ∈ U := fun s u hu ↦
    Nat.rec hu (fun _ ih ↦ by rw [Function.iterate_succ_apply']; exact hMaps ih) s
  have hIter_bd : ∀ s : ℕ, ∀ u ∈ U,
      ‖f^[s] u - uStar‖ ≤ (αPlus * rickerKernelGamma μ k) ^ s * ‖u - uStar‖ := fun s u hu ↦ by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Function.iterate_succ_apply']; nth_rw 1 [← hfix]
      exact (norm_spatialRickerOp_sub_le hαPlus hk bPlus (hIter_mem s u hu) huStar_U).trans
        ((mul_le_mul_of_nonneg_left ih hq_nn).trans_eq (by rw [pow_succ']; ring))
  have hAttr : IsGlobalAttractorOn U f {uStar} := by
    refine isGlobalAttractorOn_iff.mpr ⟨singleton_subset_iff.mpr huStar_U, singleton_nonempty _,
      isCompact_singleton, by rw [image_singleton, hfix], fun B hBU hBbdd ↦ ?_⟩
    rcases isBounded_iff_forall_norm_le.mp hBbdd with ⟨R₀, hR₀⟩
    have hpow0 : Tendsto (fun s : ℕ ↦ (αPlus * rickerKernelGamma μ k) ^ s * (max 0 R₀ + ‖uStar‖))
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hContr).mul_const _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp hpow0) (fun _ ↦ bot_le)
      fun s ↦ Metric.hausdorffESemidist_le_iff.mpr fun _ ⟨u, huB, hEq⟩ ↦ hEq ▸
        (Metric.infEDist_le_edist_of_mem (mem_singleton uStar)).trans (by
          rw [edist_dist, dist_eq_norm]
          exact ENNReal.ofReal_le_ofReal ((hIter_bd s u (hBU huB)).trans
            (mul_le_mul_of_nonneg_left ((norm_sub_le u uStar).trans
              (add_le_add ((hR₀ u huB).trans (le_max_right 0 R₀)) le_rfl)) (pow_nonneg hq_nn s))))
  refine ⟨uStar, ⟨huStar_U, hfix, hAttr, fun R_abs hR_abs ↦ ?_⟩, fun v hv ↦
    congrArg Subtype.val (hfSub.fixedPoint_unique (x := ⟨v, hv.1⟩) (Subtype.ext hv.2.1))⟩
  refine ⟨⟨huStar_U, mem_closedBall_zero_iff.mpr
      (hfix ▸ (norm_spatialRickerOp_le (μ := μ) hαPlus hk bPlus huStar_U).trans hR_abs)⟩,
    isAutonomousAbsorbingOn_iff.mpr ⟨inter_subset_left,
      Metric.isBounded_closedBall.subset inter_subset_right, fun B hBU _ ↦ ⟨1, fun s hs ↦ ?_⟩⟩⟩
  rintro _ ⟨u, huB, rfl⟩; have hprev : f^[s - 1] u ∈ U := hIter_mem (s - 1) u (hBU huB)
  rw [show f^[s] u = f (f^[s - 1] u) by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, Function.iterate_succ_apply']]
  exact ⟨hMaps hprev, mem_closedBall_zero_iff.mpr
    ((norm_spatialRickerOp_le (μ := μ) hαPlus hk bPlus hprev).trans hR_abs)⟩

private def linRec (δ : ℕ → ℝ) (q : ℝ) : ℕ → ℝ | 0 => 0 | n + 1 => δ n + q * linRec δ q n

private lemma tendsto_linRec_zero {δ : ℕ → ℝ} (hδ0 : ∀ n, 0 ≤ δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (linRec δ q) atTop (𝓝 0) := by
  have hE0 : ∀ s, 0 ≤ linRec δ q s := fun s ↦
    Nat.rec le_rfl (fun n ih ↦ add_nonneg (hδ0 n) (mul_nonneg hq0 ih)) s
  rw [Metric.tendsto_atTop]; intro ε hε
  have h1q : 0 < 1 - q := by linarith
  let η : ℝ := ε * (1 - q) / 2
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hδ) η (by positivity)
  have hEN : ∀ k : ℕ, linRec δ q (N + k) ≤ q ^ k * linRec δ q N + ε / 2 := fun k ↦ by
    induction k with
    | zero => rw [add_zero, pow_zero, one_mul]; exact le_add_of_nonneg_right (half_pos hε).le
    | succ k ih =>
      have hδN : δ (N + k) ≤ η := by
        have h := (hN (N + k) (by omega)).le
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hδ0 _)] at h
      have hstep : linRec δ q (N + (k + 1)) = δ (N + k) + q * linRec δ q (N + k) := by
        rw [← add_assoc]; rfl
      have hcalc : η + q * (q ^ k * linRec δ q N + ε / 2) =
          q ^ (k + 1) * linRec δ q N + ε / 2 := by dsimp [η]; ring
      rw [hstep]; nlinarith [mul_le_mul_of_nonneg_left ih hq0]
  have hpow : Tendsto (fun k : ℕ ↦ q ^ k * linRec δ q N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const _
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hpow) (ε / 2) (half_pos hε)
  refine ⟨N + K₀, fun s hs ↦ ?_⟩; obtain ⟨k, rfl⟩ : ∃ k : ℕ, s = N + k := ⟨s - N, by omega⟩
  have hp := hK₀ k (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hq0 k) (hE0 N))] at hp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hE0 (N + k))]; linarith [hEN k]

private lemma isForwardAbsorbing_spatialRicker_ball (hμ : μ Set.univ ≠ 0)
    {k : C(Ω × Ω, ℝ)} (hk : ∀ p, 0 ≤ k p)
    {α : ℤ → ℝ} (hα_nonneg : ∀ t ∈ natZeroInterval, 0 ≤ α t)
    (hα_bdd : BddAbove (Set.range fun n : ℕ ↦ α (n : ℤ)))
    {b : ℤ → C(Ω, ℝ)} (hb_nonneg : ∀ t ∈ natZeroInterval, ∀ x, 0 ≤ b t x)
    (hb_bdd : BddAbove (Set.range fun n : ℕ ↦ ‖b (n : ℤ)‖))
    {R_abs : ℝ} (hR0 : 0 ≤ R_abs)
    (hR_ge : (⨆ n : ℕ, α (n : ℤ)) * Real.exp (-1) * rickerKernelGamma μ k +
      (⨆ n : ℕ, ‖b (n : ℤ)‖) ≤ R_abs) :
    IsForwardAbsorbing natZeroInterval (rickerCone Ω)
      (fun t ↦ spatialRickerOp μ (α t) k (b t))
      (natZeroInterval ×ˢ (rickerCone Ω ∩ Metric.closedBall 0 R_abs)) := by
  let U := rickerCone Ω; let F := fun t ↦ spatialRickerOp μ (α t) k (b t)
  have hγ0 : 0 ≤ rickerKernelGamma μ k := rickerKernelGamma_nonneg hk
  have hMα_ge : ∀ t ∈ natZeroInterval, α t ≤ ⨆ n : ℕ, α (n : ℤ) := fun t ht ↦
    (Int.toNat_of_nonneg (mem_natZeroInterval_iff.mp ht)) ▸ le_ciSup hα_bdd t.toNat
  have hMb_ge : ∀ t ∈ natZeroInterval, ‖b t‖ ≤ ⨆ n : ℕ, ‖b (n : ℤ)‖ := fun t ht ↦
    (Int.toNat_of_nonneg (mem_natZeroInterval_iff.mp ht)) ▸ le_ciSup hb_bdd t.toNat
  have hMapsF : ∀ t ∈ natZeroInterval, MapsTo (F t) U U := fun t ht ↦
    mapsTo_spatialRickerOp hμ (hα_nonneg t ht) hk (hb_nonneg t ht)
  refine isForwardAbsorbing_iff.mpr ⟨prod_mono_right inter_subset_left,
    isBoundedNonaut_iff.mpr ⟨R_abs + 1, 0, by positivity, fun t ht u hu ↦ by
      rw [nonautFibre_prod ht] at hu; rw [Metric.mem_ball, dist_zero_right]
      exact (mem_closedBall_zero_iff.mp hu.2).trans_lt (by linarith)⟩,
    fun τ hτ ℬ hℬ _ ↦ ⟨1, zero_lt_one, fun s hs ↦ ?_⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  have hts := isDiscreteInterval_natZeroInterval.add_nat_mem isUnboundedAbove_natZeroInterval hτ s
  have htp := isDiscreteInterval_natZeroInterval.add_nat_mem
    isUnboundedAbove_natZeroInterval hτ (s - 1)
  rw [nonautFibre_prod hts, show τ + (s : ℤ) = (τ + ((s - 1 : ℕ) : ℤ)) + 1 by omega,
    genSol_succ_of_le F (by omega)]
  have hsol := genSol_mem (U := fun _ ↦ U) isDiscreteInterval_natZeroInterval
    (fun r hr ↦ hMapsF r (mem_stepSet_iff.mp hr).1) hτ htp (by omega)
    (hℬ (mem_nonautFibre_iff.mp hu)).2
  refine ⟨hMapsF _ htp hsol, mem_closedBall_zero_iff.mpr ?_⟩
  exact ((norm_spatialRickerOp_le (μ := μ) (hα_nonneg _ htp) hk _ hsol).trans (add_le_add
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hMα_ge _ htp) (Real.exp_pos (-1)).le) hγ0)
    (hMb_ge _ htp))).trans hR_ge

/-- Singleton forward limit sets under qualitative asymptotic autonomy: when `0 ≤ αPlus`,
`αPlus * rickerKernelGamma μ k < 1`, nonnegative `α_t` and `b_t` are bounded on `natZeroInterval`,
and `α_t → αPlus` and `b_t → bPlus` as `t → ∞`, all forward limit sets equal `{uStar}` on an
autonomous and forward absorbing closed cone ball. -/
theorem forwardLimitSets_spatialRicker_eq_singleton (hμ : μ Set.univ ≠ 0)
    {αPlus : ℝ} (hαPlus : 0 ≤ αPlus) {k : C(Ω × Ω, ℝ)} (hk : ∀ p, 0 ≤ k p)
    {bPlus : C(Ω, ℝ)} (hbPlus : ∀ x, 0 ≤ bPlus x)
    (hContr : αPlus * rickerKernelGamma μ k < 1)
    {α : ℤ → ℝ} (hα_nonneg : ∀ t ∈ natZeroInterval, 0 ≤ α t)
    (hα_bdd : BddAbove (Set.range fun n : ℕ ↦ α (n : ℤ)))
    {b : ℤ → C(Ω, ℝ)} (hb_nonneg : ∀ t ∈ natZeroInterval, ∀ x, 0 ≤ b t x)
    (hb_bdd : BddAbove (Set.range fun n : ℕ ↦ ‖b (n : ℤ)‖))
    (hα_lim : Tendsto (fun n : ℕ ↦ α (n : ℤ)) atTop (𝓝 αPlus))
    (hb_lim : Tendsto (fun n : ℕ ↦ b (n : ℤ)) atTop (𝓝 bPlus)) :
    let U := rickerCone Ω; let F := fun t ↦ spatialRickerOp μ (α t) k (b t)
    let f := spatialRickerOp μ αPlus k bPlus
    ∃ uStar ∈ U, f uStar = uStar ∧ IsGlobalAttractorOn U f {uStar} ∧
      ∃ A ⊆ U, IsAutonomousAbsorbingOn U f A ∧ uStar ∈ A ∧
        IsForwardAbsorbing natZeroInterval U F (natZeroInterval ×ˢ A) ∧
        (∀ τ ∈ natZeroInterval, forwardFibreLimitSet F (natZeroInterval ×ˢ A) τ = {uStar}) ∧
        forwardOmegaMinus natZeroInterval F (natZeroInterval ×ˢ A) = {uStar} ∧
        forwardOmegaPlus natZeroInterval F (natZeroInterval ×ˢ A) = {uStar} := by
  intro U F f
  let γ : ℝ := rickerKernelGamma μ k; let q : ℝ := αPlus * γ
  have hγ0 : 0 ≤ γ := rickerKernelGamma_nonneg hk
  have hq0 : 0 ≤ q := mul_nonneg hαPlus hγ0
  obtain ⟨uStar, ⟨huStar_U, hfix, hAttr, hAbsBall⟩, _⟩ :=
    existsUnique_fixedPoint_spatialRickerOp hμ hαPlus hk hbPlus hContr
  let R_abs : ℝ := max (αPlus * Real.exp (-1) * γ + ‖bPlus‖)
    ((⨆ n : ℕ, α (n : ℤ)) * Real.exp (-1) * γ + ⨆ n : ℕ, ‖b (n : ℤ)‖)
  let A : Set C(Ω, EucSpace 1) := U ∩ Metric.closedBall 0 R_abs
  obtain ⟨huStar_A, hAbsA⟩ := hAbsBall R_abs (le_max_left _ _)
  have hR0 : 0 ≤ R_abs :=
    (by positivity : 0 ≤ αPlus * Real.exp (-1) * γ + ‖bPlus‖).trans (le_max_left _ _)
  have hFwdAbs := isForwardAbsorbing_spatialRicker_ball hμ hk hα_nonneg hα_bdd hb_nonneg hb_bdd
    hR0 (le_max_right _ _)
  have hMapsF : ∀ t ∈ natZeroInterval, MapsTo (F t) U U := fun t ht ↦
    mapsTo_spatialRickerOp hμ (hα_nonneg t ht) hk (hb_nonneg t ht)
  have hMapsf : MapsTo f U U := mapsTo_spatialRickerOp hμ hαPlus hk hbPlus
  have hf_iter_mem : ∀ s : ℕ, ∀ u ∈ U, f^[s] u ∈ U := fun s u hu ↦ by
    induction s with
    | zero => exact hu
    | succ s ih => rw [Function.iterate_succ_apply']; exact hMapsf ih
  let δ : ℤ → ℝ := fun t ↦ |α t - αPlus| * Real.exp (-1) * γ + ‖b t - bPlus‖
  have hδ0 : ∀ t : ℤ, 0 ≤ δ t := fun t ↦ by dsimp [δ]; positivity
  have hδ_lim : Tendsto (fun n : ℕ ↦ δ (n : ℤ)) atTop (𝓝 0) := by
    have h1 := ((tendsto_iff_norm_sub_tendsto_zero.mp hα_lim).mul_const
      (Real.exp (-1))).mul_const γ
    have h2 := tendsto_iff_norm_sub_tendsto_zero.mp hb_lim
    simpa [δ, Real.norm_eq_abs] using h1.add h2
  have hAsy : ∀ τ ∈ natZeroInterval,
      Tendsto (fun s : ℕ ↦ ⨆ a ∈ A, edist (genSol F (τ + s) τ a) (f^[s] a)) atTop (𝓝 0) := by
    intro τ hτ
    have hτ0 : 0 ≤ τ := mem_natZeroInterval_iff.mp hτ
    let δτ : ℕ → ℝ := fun m ↦ δ (τ + m)
    have hδτ_lim : Tendsto δτ atTop (𝓝 0) :=
      (hδ_lim.comp (tendsto_add_atTop_nat τ.toNat)).congr fun m ↦
        congrArg δ (by dsimp; rw [Int.toNat_of_nonneg hτ0]; ring)
    let E : ℕ → ℝ := linRec δτ q
    have hEst : ∀ s : ℕ, ∀ a ∈ A, ‖genSol F (τ + s) τ a - f^[s] a‖ ≤ E s := fun s a ha ↦ by
      induction s with
      | zero => simp [E, linRec]
      | succ s ih =>
        have hts : τ + (s : ℤ) ∈ natZeroInterval :=
          isDiscreteInterval_natZeroInterval.add_nat_mem isUnboundedAbove_natZeroInterval hτ s
        have hu_s : genSol F (τ + s) τ a ∈ U := genSol_mem (U := fun _ ↦ U)
          isDiscreteInterval_natZeroInterval (fun r hr ↦ hMapsF r (mem_stepSet_iff.mp hr).1)
          hτ hts (by omega) ha.1
        have hv_s : f^[s] a ∈ U := hf_iter_mem s a ha.1
        rw [show τ + ((s + 1 : ℕ) : ℤ) = (τ + s) + 1 by push_cast; ring,
          genSol_succ_of_le F (by omega), Function.iterate_succ_apply']
        have htri := norm_sub_le_norm_sub_add_norm_sub (F (τ + s) (genSol F (τ + s) τ a))
          (f (genSol F (τ + s) τ a)) (f (f^[s] a))
        have hstep1 := norm_spatialRickerOp_diff_param_le hμ (α (τ + s)) αPlus hk
          (b (τ + s)) bPlus hu_s
        have hstep2 := norm_spatialRickerOp_sub_le (μ := μ) hαPlus hk bPlus hu_s hv_s
        have hmul := mul_le_mul_of_nonneg_left ih hq0
        change _ ≤ δτ s + q * E s
        dsimp [F, f, δτ, δ, q, γ] at htri hstep1 hstep2 hmul ⊢
        linarith
    exact tendsto_biSup_edist_of_eventually_le (tendsto_linRec_zero (fun m ↦ hδ0 _) hδτ_lim hq0
      hContr) (Filter.Eventually.of_forall fun s a ha ↦ by rw [dist_eq_norm]; exact hEst s a ha)
  have hLim := asymptoticallyAutonomous_forwardLimitSets_eq isDiscreteInterval_natZeroInterval
    hAbsA hAttr (singleton_subset_iff.mpr huStar_A) hAsy
  exact ⟨uStar, huStar_U, hfix, hAttr, A, inter_subset_left, hAbsA, huStar_A, hFwdAbs,
    hLim.1, hLim.2.1, hLim.2.2⟩

private lemma norm_linTransition_le_prod_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Lseq : ℤ → E →L[ℝ] E) {s t : ℤ} (hst : s ≤ t) :
    ‖linTransition Lseq t s‖ ≤ ∏ r ∈ Finset.Ico s t, ‖Lseq r‖ := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, linTransition_self, Finset.Ico_self, Finset.prod_empty]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  | succ n ih =>
    have hIco : Finset.Ico s (s + n + 1) = insert (s + n) (Finset.Ico s (s + n)) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [show s + ((n + 1 : ℕ) : ℤ) = s + n + 1 by push_cast; ring,
      linTransition_succ_of_le _ (by omega), hIco,
      Finset.prod_insert (by simp : s + (n : ℤ) ∉ Finset.Ico s (s + n))]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ih (by omega)) (norm_nonneg _))

/-- Quantitative exponential trajectory convergence and singleton forward limit sets under
semilinear exponential parameter convergence at rate `αPlus * rickerKernelGamma μ k ∈ (0, 1)`,
bounded ratio products `∏ (α r / αPlus) ≤ K`, and
`(1 + Real.exp (-2)) * γ * sup α_t < (1 - αPlus * γ) / K`. -/
theorem forwardLimitSets_spatialRicker_semilinear_exp (hμ : μ Set.univ ≠ 0)
    {αPlus : ℝ} (hαPlus : 0 < αPlus) {k : C(Ω × Ω, ℝ)} (hk : ∀ p, 0 ≤ k p)
    {bPlus : C(Ω, ℝ)} (hbPlus : ∀ x, 0 ≤ bPlus x)
    (hα_rate : αPlus * rickerKernelGamma μ k ∈ Set.Ioo 0 1)
    {α : ℤ → ℝ} (hα_pos : ∀ t ∈ natZeroInterval, 0 < α t)
    (hα_bdd : BddAbove (Set.range fun n : ℕ ↦ α (n : ℤ)))
    {b : ℤ → C(Ω, ℝ)} (hb_nonneg : ∀ t ∈ natZeroInterval, ∀ x, 0 ≤ b t x)
    (hb_bdd : BddAbove (Set.range fun n : ℕ ↦ ‖b (n : ℤ)‖)) {K : ℝ}
    (hProd : ∀ s ∈ natZeroInterval, ∀ t ∈ natZeroInterval, s ≤ t →
      ∏ r ∈ Finset.Ico s t, (α r / αPlus) ≤ K)
    (hα_conv : ∃ C_α : ℝ, 0 ≤ C_α ∧ ∀ t ∈ natZeroInterval,
      |α t - αPlus| ≤ C_α * (αPlus * rickerKernelGamma μ k) ^ t)
    (hb_conv : ∃ C_b : ℝ, 0 ≤ C_b ∧ ∀ t ∈ natZeroInterval,
      ‖b t - bPlus‖ ≤ C_b * (αPlus * rickerKernelGamma μ k) ^ t)
    (hSmall : (1 + Real.exp (-2)) * rickerKernelGamma μ k * (⨆ n : ℕ, α (n : ℤ)) <
      (1 - αPlus * rickerKernelGamma μ k) / K) :
    let U := rickerCone Ω; let F := fun t ↦ spatialRickerOp μ (α t) k (b t)
    let f := spatialRickerOp μ αPlus k bPlus
    let qExp := αPlus * rickerKernelGamma μ k +
      K * ((1 + Real.exp (-2)) * rickerKernelGamma μ k * (⨆ n : ℕ, α (n : ℤ)))
    ∃ uStar ∈ U, f uStar = uStar ∧ IsGlobalAttractorOn U f {uStar} ∧
      ∃ A ⊆ U, IsAutonomousAbsorbingOn U f A ∧ uStar ∈ A ∧
        IsForwardAbsorbing natZeroInterval U F (natZeroInterval ×ˢ A) ∧
        (∃ C : ℤ → ℝ, (∀ τ ∈ natZeroInterval, 0 ≤ C τ) ∧
          ∀ τ ∈ natZeroInterval, ∀ s : ℕ, ∀ a ∈ A,
            ‖genSol F (τ + s) τ a - f^[s] a‖ ≤ C τ * qExp ^ s) ∧
        (∀ τ ∈ natZeroInterval, forwardFibreLimitSet F (natZeroInterval ×ˢ A) τ = {uStar}) ∧
        forwardOmegaMinus natZeroInterval F (natZeroInterval ×ˢ A) = {uStar} ∧
        forwardOmegaPlus natZeroInterval F (natZeroInterval ×ˢ A) = {uStar} := by
  intro U F f qExp
  have h0I : (0 : ℤ) ∈ natZeroInterval := mem_natZeroInterval_iff.mpr le_rfl
  have hK : 1 ≤ K := by simpa using hProd 0 h0I 0 h0I le_rfl
  let γ : ℝ := rickerKernelGamma μ k; let αRate : ℝ := αPlus * γ
  have hγ_pos : 0 < γ := pos_of_mul_pos_right hα_rate.1 hαPlus.le
  obtain ⟨uStar, ⟨huStar_U, hfix, hAttr, hAbsBall⟩, _⟩ :=
    existsUnique_fixedPoint_spatialRickerOp hμ hαPlus.le hk hbPlus hα_rate.2
  let Mα : ℝ := ⨆ n : ℕ, α (n : ℤ); let Mb : ℝ := ⨆ n : ℕ, ‖b (n : ℤ)‖
  have hMα_ge : ∀ t ∈ natZeroInterval, α t ≤ Mα := fun t ht ↦
    (Int.toNat_of_nonneg (mem_natZeroInterval_iff.mp ht)) ▸ le_ciSup hα_bdd t.toNat
  let R_abs : ℝ := max (αPlus * Real.exp (-1) * γ + ‖bPlus‖) (Mα * Real.exp (-1) * γ + Mb)
  let A : Set C(Ω, EucSpace 1) := U ∩ Metric.closedBall 0 R_abs
  obtain ⟨huStar_A, hAbsA⟩ := hAbsBall R_abs (le_max_left _ _)
  have hR0 : 0 ≤ R_abs :=
    (by positivity : 0 ≤ αPlus * Real.exp (-1) * γ + ‖bPlus‖).trans (le_max_left _ _)
  have hMapsF : ∀ t ∈ natZeroInterval, MapsTo (F t) U U := fun t ht ↦
    mapsTo_spatialRickerOp hμ (hα_pos t ht).le hk (hb_nonneg t ht)
  have hFwdAbs := isForwardAbsorbing_spatialRicker_ball hμ hk (fun t ht ↦ (hα_pos t ht).le)
    hα_bdd hb_nonneg hb_bdd hR0 (le_max_right _ _)
  let Lseq := fun t ↦ spatialRickerLinOp μ (α t) k
  let Nseq := fun t ↦ spatialRickerNonlinOp μ (α t) k (b t)
  have hPhi : ∀ s ∈ natZeroInterval, ∀ t ∈ natZeroInterval, s ≤ t →
      ‖linTransition Lseq t s‖ ≤ K * αRate ^ (t - s).toNat := fun s hs t ht hst ↦ by
    have h1 := norm_linTransition_le_prod_norm Lseq hst
    have hcongr : (∏ r ∈ Finset.Ico s t, ‖Lseq r‖) =
        ∏ r ∈ Finset.Ico s t, (αRate * (α r / αPlus)) :=
      Finset.prod_congr rfl fun r hr ↦ by
        have hrI : r ∈ natZeroInterval := mem_natZeroInterval_iff.mpr
          ((mem_natZeroInterval_iff.mp hs).trans (Finset.mem_Ico.mp hr).1)
        rw [norm_spatialRickerLinOp (hα_pos r hrI).le hk]
        dsimp [αRate, γ]; field_simp [hαPlus.ne']
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Int.card_Ico] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left (hProd s hs t ht hst)
      (pow_nonneg hα_rate.1.le _)).trans_eq (mul_comm _ _))
  let Lip : ℝ := (1 + Real.exp (-2)) * γ * Mα
  have hMα_pos : 0 < Mα := (hα_pos 0 h0I).trans_le (le_ciSup hα_bdd (0 : ℕ))
  have hNLip : ∀ t ∈ natZeroInterval, ∀ u ∈ U, ∀ v ∈ U,
      ‖Nseq t u - Nseq t v‖ ≤ Lip * ‖u - v‖ := fun t ht u hu v hv ↦ by
    refine (norm_spatialRickerNonlinOp_sub_le (μ := μ) (hα_pos t ht).le hk (b t) hu hv).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hle := hMα_ge t ht
    have hpos : 0 ≤ (1 + Real.exp (-2)) * rickerKernelGamma μ k :=
      mul_nonneg (by positivity) hγ_pos.le
    dsimp [Lip, γ]; nlinarith
  rcases hα_conv with ⟨C_α, hC_α, hα_le⟩; rcases hb_conv with ⟨C_b, _, hb_le⟩
  have hL_rate : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ t ∈ natZeroInterval,
      ‖Lseq t - spatialRickerLinOp μ αPlus k‖ ≤ K₁ * αRate ^ t :=
    ⟨C_α * γ, mul_nonneg hC_α hγ_pos.le, fun t ht ↦ by
      rw [spatialRickerLinOp_sub]
      refine (norm_spatialRickerLinOp_le (μ := μ) (α t - αPlus) hk).trans ?_
      exact (mul_le_mul_of_nonneg_right (hα_le t ht) hγ_pos.le).trans_eq
        (by dsimp [γ, αRate]; ring)⟩
  have hN_rate : ∀ r : ℝ, 0 < r → ∃ K₂ : ℝ, 1 ≤ K₂ ∧ ∀ t ∈ natZeroInterval,
      ∀ u ∈ U ∩ Metric.ball 0 r,
        ‖Nseq t u - spatialRickerNonlinOp μ αPlus k bPlus u‖ ≤ K₂ * αRate ^ t :=
    fun r hr ↦ ⟨max 1 (C_α * γ * r + C_b), le_max_left _ _, fun t ht u hu ↦ by
      have h1 := norm_spatialRickerNonlinOp_diff_param_le (μ := μ) (α t) αPlus hk (b t) bPlus
        hr hu
      have ha := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hα_le t ht) hγ_pos.le) hr.le
      have h2 : |α t - αPlus| * rickerKernelGamma μ k * r + ‖b t - bPlus‖ ≤
          (C_α * γ * r + C_b) * αRate ^ t := by dsimp [γ, αRate] at ha ⊢; linarith [hb_le t ht]
      exact (h1.trans h2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (zpow_nonneg hα_rate.1.le t))⟩
  have hLip_pos : 0 < Lip := by dsimp [Lip]; positivity
  have hExp := exists_exp_bound_asymptoticallyAutonomous_semilinear
    isDiscreteInterval_natZeroInterval isUnboundedAbove_natZeroInterval hMapsF
    (fun t _ u hu ↦ spatialRickerOp_eq_lin_add_nonlin hμ (α t) hk (b t) hu)
    (mapsTo_spatialRickerOp hμ hαPlus.le hk hbPlus)
    (fun u hu ↦ spatialRickerOp_eq_lin_add_nonlin hμ αPlus hk bPlus hu)
    hK hα_rate ⟨hLip_pos, hSmall⟩ hPhi hNLip hL_rate hN_rate
    inter_subset_left (isAutonomousAbsorbingOn_iff.mp hAbsA).2.1
  rcases hExp with ⟨C, hC0, hCbd⟩
  have hKL : K * Lip < 1 - αRate := by
    have := (lt_div_iff₀ (lt_of_lt_of_le zero_lt_one hK)).mp hSmall; linarith
  have hq0 : 0 ≤ qExp := by dsimp [qExp]; have := hα_rate.1; positivity
  have hq1 : qExp < 1 := by dsimp [qExp, αRate, Lip, γ, Mα] at hKL ⊢; linarith
  have hAsy : ∀ τ ∈ natZeroInterval,
      Tendsto (fun s : ℕ ↦ ⨆ a ∈ A, edist (genSol F (τ + s) τ a) (f^[s] a)) atTop (𝓝 0) :=
    fun τ hτ ↦ tendsto_biSup_edist_of_eventually_le
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (C τ))
      (Filter.Eventually.of_forall fun s a ha ↦ by rw [dist_eq_norm]; exact hCbd τ hτ s a ha)
  have hLim := asymptoticallyAutonomous_forwardLimitSets_eq isDiscreteInterval_natZeroInterval
    hAbsA hAttr (singleton_subset_iff.mpr huStar_A) hAsy
  exact ⟨uStar, huStar_U, hfix, hAttr, A, inter_subset_left, hAbsA, huStar_A, hFwdAbs,
    ⟨C, hC0, hCbd⟩, hLim.1, hLim.2.1, hLim.2.2⟩

/-- Two-regime growth schedule $\alpha_t := \alpha_+(1 + \alpha^t)$ for $t \ge 0$ and $\alpha_-$
for $t < 0$. -/
noncomputable def rickerScheduleAlpha (αPlus αMinus αRate : ℝ) (t : ℤ) : ℝ :=
  if 0 ≤ t then αPlus * (1 + αRate ^ t) else αMinus
lemma rickerScheduleAlpha_def (αPlus αMinus αRate : ℝ) :
    rickerScheduleAlpha αPlus αMinus αRate =
      fun t ↦ if 0 ≤ t then αPlus * (1 + αRate ^ t) else αMinus := by rfl

/-- Two-regime inhomogeneity schedule $b_t := b_+$ for $t \ge 0$ and $0$ for $t < 0$. -/
noncomputable def rickerScheduleB {Y : Type*} [TopologicalSpace Y] (bPlus : C(Y, ℝ))
    (t : ℤ) : C(Y, ℝ) := if 0 ≤ t then bPlus else 0
lemma rickerScheduleB_def {Y : Type*} [TopologicalSpace Y] (bPlus : C(Y, ℝ)) :
    rickerScheduleB bPlus = fun t ↦ if 0 ≤ t then bPlus else 0 := by rfl

/-- Uniform product bound $\prod_{r = s}^{t - 1} (\alpha_r / \alpha_+) \le \exp(1 / (1 - \alpha))$
for `rickerScheduleAlpha` when `0 < αPlus`, `αRate ∈ (0, 1)`, and `0 ≤ s`. -/
theorem prod_rickerScheduleAlpha_div_le {αPlus αMinus αRate : ℝ} (hαPlus : 0 < αPlus)
    (hαRate : αRate ∈ Set.Ioo 0 1) {s t : ℤ} (hs : 0 ≤ s) :
    ∏ r ∈ Finset.Ico s t, (rickerScheduleAlpha αPlus αMinus αRate r / αPlus) ≤
      Real.exp (1 / (1 - αRate)) := by
  by_cases hst : s ≤ t
  · have hrew : ∏ r ∈ Finset.Ico s t, (rickerScheduleAlpha αPlus αMinus αRate r / αPlus) =
        ∏ r ∈ Finset.Ico s t, (1 + αRate ^ r) :=
      Finset.prod_congr rfl fun r hr ↦ by
        have hr0 : 0 ≤ r := hs.trans (Finset.mem_Ico.mp hr).1
        simp [rickerScheduleAlpha, hr0, mul_div_cancel_left₀ _ hαPlus.ne']
    have h1 : ∏ r ∈ Finset.Ico s t, (1 + αRate ^ r) ≤
        Real.exp (∑ r ∈ Finset.Ico s t, αRate ^ r) := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun r _ ↦ by linarith [zpow_pos hαRate.1 r])
        (fun r _ ↦ by linarith [Real.add_one_le_exp (αRate ^ r)])
    rw [hrew]; refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hbij : (∑ r ∈ Finset.Ico s t, αRate ^ r) =
        ∑ k ∈ Finset.Ico s.toNat t.toNat, αRate ^ k :=
      Finset.sum_bij (fun r _ ↦ r.toNat)
        (fun r hr ↦ by rw [Finset.mem_Ico] at hr ⊢; omega)
        (fun r₁ hr₁ r₂ hr₂ _ ↦ by rw [Finset.mem_Ico] at hr₁ hr₂; omega)
        (fun k hk ↦ ⟨(k : ℤ), Finset.mem_Ico.mpr ⟨by rw [Finset.mem_Ico] at hk; omega,
          by rw [Finset.mem_Ico] at hk; omega⟩, Int.toNat_natCast k⟩)
        (fun r hr ↦ by
          rw [← zpow_natCast, Int.toNat_of_nonneg (hs.trans (Finset.mem_Ico.mp hr).1)])
    refine (hbij ▸ Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
      (fun _ _ _ ↦ pow_nonneg hαRate.1.le _)).trans ?_
    rw [geom_sum_eq hαRate.2.ne, le_div_iff₀ (by linarith [hαRate.2] : 0 < 1 - αRate)]
    have h2 : (αRate ^ t.toNat - 1) / (αRate - 1) * (1 - αRate) = 1 - αRate ^ t.toNat := by
      field_simp [(by linarith [hαRate.2] : αRate - 1 ≠ 0)]; ring
    linarith [pow_nonneg hαRate.1.le t.toNat]
  · rw [Finset.Ico_eq_empty (fun h ↦ hst h.le), Finset.prod_empty]
    have h1q : 0 < 1 - αRate := by linarith [hαRate.2]
    exact Real.one_le_exp (by positivity)

/-- Joint unique bounded pullback attractor on `ℤ` and singleton forward limit sets `{uStar}` on
`ℕ₀` (with quantitative exponential trajectory convergence) for the two-regime schedule when
`2 * (1 + Real.exp (-2)) * αRate * Real.exp (1 / (1 - αRate)) < 1 - αRate`. -/
theorem spatialRicker_schedule_pullback_and_forward (hμ : μ Set.univ ≠ 0)
    {αPlus αMinus : ℝ} (hαPlus : 0 < αPlus) (hαMinus : 0 < αMinus)
    {k : C(Ω × Ω, ℝ)} (hk : ∀ p, 0 ≤ k p) {bPlus : C(Ω, ℝ)} (hbPlus : ∀ x, 0 ≤ bPlus x)
    (hα_rate : αPlus * rickerKernelGamma μ k ∈ Set.Ioo 0 1)
    (hSchedSmall : 2 * (1 + Real.exp (-2)) * (αPlus * rickerKernelGamma μ k) *
      Real.exp (1 / (1 - αPlus * rickerKernelGamma μ k)) < 1 - αPlus * rickerKernelGamma μ k) :
    let αRate := αPlus * rickerKernelGamma μ k; let α := rickerScheduleAlpha αPlus αMinus αRate
    let b := rickerScheduleB bPlus; let U := rickerCone Ω
    let F := fun t ↦ spatialRickerOp μ (α t) k (b t); let f := spatialRickerOp μ αPlus k bPlus
    (∃! 𝒜 : Set (ℤ × C(Ω, EucSpace 1)),
      IsPullbackAttractor Set.univ (fun _ ↦ U) F 𝒜 ∧ IsBoundedNonaut Set.univ 𝒜) ∧
    (∃ uStar ∈ U, f uStar = uStar ∧ IsGlobalAttractorOn U f {uStar} ∧
      ∃ A ⊆ U, IsAutonomousAbsorbingOn U f A ∧ uStar ∈ A ∧
        IsForwardAbsorbing natZeroInterval U F (natZeroInterval ×ˢ A) ∧
        (∀ τ ∈ natZeroInterval, forwardFibreLimitSet F (natZeroInterval ×ˢ A) τ = {uStar}) ∧
        forwardOmegaMinus natZeroInterval F (natZeroInterval ×ˢ A) = {uStar} ∧
        forwardOmegaPlus natZeroInterval F (natZeroInterval ×ˢ A) = {uStar}) := by
  intro αRate α b U F f
  have hα_pos : ∀ t : ℤ, 0 < α t := fun t ↦ by
    dsimp [α, rickerScheduleAlpha]; split_ifs
    · have := zpow_pos hα_rate.1 t; positivity
    · exact hαMinus
  have hα_le : ∀ n : ℕ, α (n : ℤ) ≤ 2 * αPlus := fun n ↦ by
    have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    have hval : α (n : ℤ) = αPlus * (1 + αRate ^ n) := by simp [α, rickerScheduleAlpha, hn0]
    nlinarith [pow_le_one₀ hα_rate.1.le hα_rate.2.le (n := n), hval]
  refine ⟨existsUnique_pullbackAttractor_spatialRicker hμ isDiscreteInterval_univ
    isUnboundedBelow_univ (fun t _ ↦ (hα_pos t).le)
    ⟨max (2 * αPlus) αMinus, by
      rintro _ ⟨t, _, rfl⟩; by_cases ht : 0 ≤ t
      · exact (Int.toNat_of_nonneg ht ▸ hα_le t.toNat).trans (le_max_left _ _)
      · simp [α, rickerScheduleAlpha, ht]⟩
    hk (fun t _ x ↦ by dsimp [b, rickerScheduleB]; split_ifs; exacts [hbPlus x, le_rfl])
    ⟨‖bPlus‖, by rintro _ ⟨t, _, rfl⟩; dsimp [b, rickerScheduleB]; split_ifs <;> simp⟩, ?_⟩
  let K : ℝ := Real.exp (1 / (1 - αRate))
  have hK0 : 0 < K := Real.exp_pos _
  have hSup : (⨆ n : ℕ, α (n : ℤ)) = 2 * αPlus :=
    le_antisymm (ciSup_le hα_le)
      ((show α (0 : ℤ) = 2 * αPlus by simp [α, rickerScheduleAlpha]; ring) ▸
        le_ciSup ⟨2 * αPlus, by rintro _ ⟨n, rfl⟩; exact hα_le n⟩ (0 : ℕ))
  obtain ⟨uStar, huStar_U, hfix, hAttr, A, hAU, hAbsA, huStar_A, hFwdAbs, _, hLim1, hLim2,
    hLim3⟩ := forwardLimitSets_spatialRicker_semilinear_exp (α := α) (b := b) hμ hαPlus hk hbPlus
      hα_rate (fun t _ ↦ hα_pos t) ⟨2 * αPlus, by rintro _ ⟨n, rfl⟩; exact hα_le n⟩
      (fun t ht x ↦ by
        rw [mem_natZeroInterval_iff] at ht; simp [b, rickerScheduleB, ht, hbPlus x])
      ⟨‖bPlus‖, by rintro _ ⟨n, rfl⟩; simp [b, rickerScheduleB]⟩
      (fun s hs _ _ _ ↦ prod_rickerScheduleAlpha_div_le hαPlus hα_rate
        (mem_natZeroInterval_iff.mp hs))
      ⟨αPlus, hαPlus.le, fun t ht ↦ by
        rw [mem_natZeroInterval_iff] at ht
        have hval : α t - αPlus = αPlus * αRate ^ t := by simp [α, rickerScheduleAlpha, ht]; ring
        rw [hval, abs_of_nonneg (mul_nonneg hαPlus.le (zpow_nonneg hα_rate.1.le t))]⟩
      ⟨0, le_rfl, fun t ht ↦ by
        rw [mem_natZeroInterval_iff] at ht; simp [b, rickerScheduleB, ht]⟩
      (by
        rw [hSup, lt_div_iff₀ hK0]
        rwa [show (1 + Real.exp (-2)) * rickerKernelGamma μ k * (2 * αPlus) * K =
          2 * (1 + Real.exp (-2)) * αRate * K by dsimp [αRate]; ring])
  exact ⟨uStar, huStar_U, hfix, hAttr, A, hAU, hAbsA, huStar_A, hFwdAbs, hLim1, hLim2, hLim3⟩

end ForwardRicker

/-! ### Laplace dispersal kernel on `[-L, L]` and concrete two-regime instantiations -/

section LaplaceRicker

/-- Compact spatial habitat $\Omega := [-L, L] \subseteq \mathbb{R}$. -/
abbrev laplaceHabitat (L : ℝ) : Set ℝ := Set.Icc (-L) L

/-- Restricted Lebesgue measure on `laplaceHabitat L` via `Measure.comap Subtype.val volume`. -/
noncomputable def laplaceMeasure (L : ℝ) : Measure (laplaceHabitat L) :=
  Measure.comap Subtype.val (MeasureTheory.volume : Measure ℝ)
lemma laplaceMeasure_def (L : ℝ) :
    laplaceMeasure L = Measure.comap Subtype.val (MeasureTheory.volume : Measure ℝ) := by rfl
lemma laplaceMeasure_univ (L : ℝ) : laplaceMeasure L Set.univ = ENNReal.ofReal (2 * L) := by
  rw [laplaceMeasure_def, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ht ↦ measurableSet_Icc.subtype_image ht) _ MeasurableSet.univ,
    Subtype.coe_image_univ, Real.volume_Icc, show L - -L = 2 * L by ring]
local instance instIsFiniteMeasureLaplaceMeasure (L : ℝ) : IsFiniteMeasure (laplaceMeasure L) :=
  ⟨by rw [laplaceMeasure_univ]; exact ENNReal.ofReal_lt_top⟩
lemma laplaceMeasure_univ_ne_zero {L : ℝ} (hL : 0 < L) : laplaceMeasure L Set.univ ≠ 0 := by
  rw [laplaceMeasure_univ]; exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith)

/-- Continuous Laplace dispersal kernel $k(x, y) := \frac{a}{2} e^{-a |x - y|}$ on `[-L, L]^2`. -/
noncomputable def laplaceKernel (L a : ℝ) : C(laplaceHabitat L × laplaceHabitat L, ℝ) :=
  ⟨fun p ↦ (a / 2) * Real.exp (-a * |(p.1 : ℝ) - (p.2 : ℝ)|),
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).abs))⟩
@[simp] lemma laplaceKernel_apply (L a : ℝ) (p : laplaceHabitat L × laplaceHabitat L) :
    laplaceKernel L a p = (a / 2) * Real.exp (-a * |(p.1 : ℝ) - (p.2 : ℝ)|) := by rfl
lemma laplaceKernel_nonneg {L a : ℝ} (ha : 0 ≤ a) (p : laplaceHabitat L × laplaceHabitat L) :
    0 ≤ laplaceKernel L a p := mul_nonneg (by linarith) (Real.exp_pos _).le

private lemma integral_laplaceKernel_eq {L a : ℝ} (x : laplaceHabitat L) :
    ∫ y, laplaceKernel L a (x, y) ∂(laplaceMeasure L) =
      1 - (Real.exp (-a * (L + (x : ℝ))) + Real.exp (-a * (L - (x : ℝ)))) / 2 := by
  have hxL := x.2.1; have hxU := x.2.2
  rw [laplaceMeasure_def]
  change ∫ y : Set.Icc (-L) L, (a / 2) * Real.exp (-a * |(x : ℝ) - (y : ℝ)|)
    ∂Measure.comap Subtype.val volume = _
  rw [MeasureTheory.integral_subtype_comap measurableSet_Icc
    (fun y : ℝ ↦ (a / 2) * Real.exp (-a * |(x : ℝ) - y|)),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
  have hcont : Continuous (fun y : ℝ ↦ (a / 2) * Real.exp (-a * |(x : ℝ) - y|)) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id).abs))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-L) (x : ℝ)) (hcont.intervalIntegrable (x : ℝ) L)]
  have hLeft : (∫ y in (-L)..(x : ℝ), (a / 2) * Real.exp (-a * |(x : ℝ) - y|)) =
      (1 - Real.exp (-a * (L + (x : ℝ)))) / 2 := by
    rw [intervalIntegral.integral_congr (g := fun y : ℝ ↦ (a / 2) * Real.exp (a * (y - (x : ℝ))))
      (by rw [Set.uIcc_of_le hxL]; intro y hy; dsimp
          rw [abs_of_nonneg (by linarith [hy.2]),
            show -a * ((x : ℝ) - y) = a * (y - (x : ℝ)) by ring])]
    have hd : ∀ y ∈ Set.uIcc (-L) (x : ℝ), HasDerivAt (fun t ↦ Real.exp (a * (t - (x : ℝ))) / 2)
        ((a / 2) * Real.exp (a * (y - (x : ℝ)))) y := fun y _ ↦
      ((((hasDerivAt_id y).sub_const (x : ℝ)).const_mul a).exp.div_const 2).congr_deriv
        (by dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable _ _),
      sub_self, mul_zero, Real.exp_zero,
      show a * (-L - (x : ℝ)) = -a * (L + (x : ℝ)) by ring, sub_div]
  have hRight : (∫ y in (x : ℝ)..L, (a / 2) * Real.exp (-a * |(x : ℝ) - y|)) =
      (1 - Real.exp (-a * (L - (x : ℝ)))) / 2 := by
    rw [intervalIntegral.integral_congr (g := fun y : ℝ ↦ (a / 2) * Real.exp (-a * (y - (x : ℝ))))
      (by rw [Set.uIcc_of_le hxU]; intro y hy; dsimp
          rw [abs_of_nonpos (by linarith [hy.1]),
            show -a * -((x : ℝ) - y) = -a * (y - (x : ℝ)) by ring])]
    have hd : ∀ y ∈ Set.uIcc (x : ℝ) L, HasDerivAt (fun t ↦ -Real.exp (-a * (t - (x : ℝ))) / 2)
        ((a / 2) * Real.exp (-a * (y - (x : ℝ)))) y := fun y _ ↦
      (((((hasDerivAt_id y).sub_const (x : ℝ)).const_mul (-a)).exp.neg).div_const 2).congr_deriv
        (by dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable _ _),
      sub_self, mul_zero, Real.exp_zero]; ring
  rw [hLeft, hRight]; ring

/-- Exact Laplace dispersal kernel mass formula `rickerKernelGamma = 1 - Real.exp (-a * L)` on
`laplaceHabitat L` for `0 ≤ L`. -/
theorem rickerKernelGamma_laplaceKernel {L : ℝ} (hL : 0 ≤ L) (a : ℝ) :
    rickerKernelGamma (laplaceMeasure L) (laplaceKernel L a) = 1 - Real.exp (-a * L) := by
  have hNe : Nonempty (laplaceHabitat L) := ⟨⟨0, by linarith, by linarith⟩⟩
  refine le_antisymm ?_ ?_
  · rw [rickerKernelGamma_def]
    refine @ciSup_le ℝ (laplaceHabitat L) _ hNe _ _ fun x ↦ ?_
    rw [integral_laplaceKernel_eq x]
    have he1 : Real.exp (-a * (L + (x : ℝ))) * Real.exp (a * (x : ℝ)) = Real.exp (-a * L) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-a * (L + (x : ℝ))) * (Real.exp (a * (x : ℝ))) ^ 2 =
        Real.exp (-a * (L - (x : ℝ))) := by
      rw [sq, ← mul_assoc, he1, ← Real.exp_add]; congr 1; ring
    have hsq : Real.exp (-a * (L + (x : ℝ))) + Real.exp (-a * (L - (x : ℝ))) -
        2 * Real.exp (-a * L) =
        Real.exp (-a * (L + (x : ℝ))) * (Real.exp (a * (x : ℝ)) - 1) ^ 2 := by
      linear_combination 2 * he1 - he2
    nlinarith [mul_nonneg (Real.exp_pos (-a * (L + (x : ℝ)))).le
      (sq_nonneg (Real.exp (a * (x : ℝ)) - 1))]
  · let x₀ : laplaceHabitat L := ⟨0, by linarith, by linarith⟩
    have hx₀ : ∫ y, laplaceKernel L a (x₀, y) ∂(laplaceMeasure L) = 1 - Real.exp (-a * L) := by
      rw [integral_laplaceKernel_eq x₀]; dsimp [x₀]; ring_nf
    exact hx₀ ▸ integral_le_rickerKernelGamma (laplaceKernel L a) x₀

local instance instNonemptyLaplaceHabitat10 : Nonempty (laplaceHabitat 10) :=
  ⟨⟨0, by norm_num, by norm_num⟩⟩

/-- Spatial cosine inhomogeneity $b(x) := 5 \cos(x / 8)$ on `laplaceHabitat 10`. -/
noncomputable def figure2Inhomogeneity : C(laplaceHabitat 10, ℝ) :=
  ⟨fun x ↦ 5 * Real.cos ((x : ℝ) / 8),
    continuous_const.mul (Real.continuous_cos.comp (continuous_subtype_val.div_const 8))⟩

/-- Pointwise nonnegativity of `figure2Inhomogeneity` on `laplaceHabitat 10 = [-10, 10]`. -/
lemma figure2Inhomogeneity_nonneg (x : laplaceHabitat 10) : 0 ≤ figure2Inhomogeneity x := by
  dsimp [figure2Inhomogeneity]; have := Real.pi_gt_three
  exact mul_nonneg (by norm_num)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [x.2.1], by linarith [x.2.2]⟩).le

private lemma laplace_ricker_smallness_of_le {αPlus : ℝ} (hα0 : 0 < αPlus)
    (hα_le : αPlus ≤ 12 / 100) :
    let αRate := αPlus * rickerKernelGamma (laplaceMeasure 10) (laplaceKernel 10 2)
    αRate ∈ Set.Ioo 0 1 ∧
      2 * (1 + Real.exp (-2)) * αRate * Real.exp (1 / (1 - αRate)) < 1 - αRate := by
  intro αRate
  have hγ : rickerKernelGamma (laplaceMeasure 10) (laplaceKernel 10 2) = 1 - Real.exp (-20) := by
    rw [rickerKernelGamma_laplaceKernel (by norm_num) 2]; norm_num
  have hexp20_pos : 0 < Real.exp (-20) := Real.exp_pos (-20)
  have hexp20_lt1 : Real.exp (-20) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hRate_pos : 0 < αRate := by dsimp [αRate]; rw [hγ]; nlinarith
  have hRate_lt : αRate < 3 / 25 := by dsimp [αRate]; rw [hγ]; nlinarith
  refine ⟨⟨hRate_pos, by linarith⟩, ?_⟩
  have hdiv : 1 / (1 - αRate) < 25 / 22 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hexp_3_22 : Real.exp (3 / 22) ≤ 22 / 19 := by
    have h1 : (19 / 22 : ℝ) ≤ (Real.exp (3 / 22))⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(3 / 22 : ℝ))]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 19 / 22) h1
    norm_num at hinv; exact hinv
  have hexp_div : Real.exp (1 / (1 - αRate)) < (27183 / 10000) * (22 / 19) := by
    refine (Real.exp_lt_exp.mpr hdiv).trans ?_
    rw [show (25 / 22 : ℝ) = 1 + 3 / 22 by norm_num, Real.exp_add]
    have he1 : Real.exp 1 < 27183 / 10000 := Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith [Real.exp_pos (3 / 22), Real.exp_pos 1]
  have hexp_neg2 : Real.exp (-2) < 136 / 1000 := by
    rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add]
    have hen1 : Real.exp (-1) < 3679 / 10000 := Real.exp_neg_one_lt_d9.trans (by norm_num)
    nlinarith [Real.exp_pos (-1)]
  have hfac1 : 2 * (1 + Real.exp (-2)) * αRate < 2 * (1 + 136 / 1000) * (3 / 25) := by
    nlinarith [Real.exp_pos (-2)]
  nlinarith [Real.exp_pos (1 / (1 - αRate))]

/-- Concrete Laplace-kernel spatial Ricker instantiation on `[-10, 10]` with `a = 2`,
`αPlus = 12 / 100`, `αMinus = 14`, and `b(x) = 5 cos(x / 8)`: the kernel mass is `1 - exp(-20)`,
the semilinear schedule smallness inequality holds strictly, a unique bounded pullback attractor
exists on `ℤ`, and all forward limit sets on `ℕ₀` equal the unique autonomous fixed point
`{uStar}`. -/
theorem spatialRicker_figure2_pullback_and_forward :
    let μ := laplaceMeasure 10; let k := laplaceKernel 10 2
    let αRate := (12 / 100 : ℝ) * rickerKernelGamma μ k
    let F := fun t ↦ spatialRickerOp μ (rickerScheduleAlpha (12 / 100) 14 αRate t) k
      (rickerScheduleB figure2Inhomogeneity t)
    let U := rickerCone (laplaceHabitat 10)
    let f := spatialRickerOp μ (12 / 100) k figure2Inhomogeneity
    rickerKernelGamma μ k = 1 - Real.exp (-20) ∧
      2 * (1 + Real.exp (-2)) * αRate * Real.exp (1 / (1 - αRate)) < 1 - αRate ∧
      (∃! 𝒜 : Set (ℤ × C(laplaceHabitat 10, EucSpace 1)),
        IsPullbackAttractor Set.univ (fun _ ↦ U) F 𝒜 ∧ IsBoundedNonaut Set.univ 𝒜) ∧
      (∃ uStar ∈ U, f uStar = uStar ∧ (∀ v ∈ U, f v = v → v = uStar) ∧
        IsGlobalAttractorOn U f {uStar} ∧
        ∃ A₀ ⊆ U, IsAutonomousAbsorbingOn U f A₀ ∧ uStar ∈ A₀ ∧
          IsForwardAbsorbing natZeroInterval U F (natZeroInterval ×ˢ A₀) ∧
          (∀ τ ∈ natZeroInterval, forwardFibreLimitSet F (natZeroInterval ×ˢ A₀) τ = {uStar}) ∧
          forwardOmegaMinus natZeroInterval F (natZeroInterval ×ˢ A₀) = {uStar} ∧
          forwardOmegaPlus natZeroInterval F (natZeroInterval ×ˢ A₀) = {uStar}) := by
  intro μ k αRate F U f
  have hγ : rickerKernelGamma μ k = 1 - Real.exp (-20) := by
    dsimp [μ, k]; rw [rickerKernelGamma_laplaceKernel (by norm_num) 2]; norm_num
  obtain ⟨hRate, hSchedSmall⟩ := laplace_ricker_smallness_of_le (αPlus := 12 / 100)
    (by norm_num) le_rfl
  have hk_nn : ∀ p, 0 ≤ k p := laplaceKernel_nonneg (by norm_num)
  obtain ⟨hPull, uStar, huStar_U, hfix, hAttr, A, hAU, hAbsA, huStar_A, hFwdAbs, hLim1, hLim2,
    hLim3⟩ := spatialRicker_schedule_pullback_and_forward (αPlus := 12 / 100) (αMinus := 14)
      (laplaceMeasure_univ_ne_zero (by norm_num)) (by norm_num) (by norm_num) hk_nn
      figure2Inhomogeneity_nonneg hRate hSchedSmall
  change f uStar = uStar at hfix; change αRate ∈ Set.Ioo 0 1 at hRate
  refine ⟨hγ, hSchedSmall, hPull, uStar, huStar_U, hfix, fun v hvU hfv ↦ ?_, hAttr, A, hAU, hAbsA,
    huStar_A, hFwdAbs, hLim1, hLim2, hLim3⟩
  have hLip : ‖f v - f uStar‖ ≤ αRate * ‖v - uStar‖ :=
    norm_spatialRickerOp_sub_le (μ := μ) (by norm_num) hk_nn figure2Inhomogeneity hvU huStar_U
  rw [hfv, hfix] at hLip
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by nlinarith [hRate.2, norm_nonneg (v - uStar)]) (norm_nonneg _)))

/-- Joint pullback attractor on `ℤ` and singleton forward limit sets `{uStar}` on `ℕ₀` for the
Laplace-kernel spatial Ricker schedule on `[-10, 10]` with `a = 2`, `b = figure2Inhomogeneity`,
any `αPlus ∈ (0, 12 / 100]`, and any `αMinus > 0`. -/
theorem spatialRicker_laplace_joint_pullback_and_forward {αPlus αMinus : ℝ}
    (hαPlus : αPlus ∈ Set.Ioc 0 (12 / 100)) (hαMinus : 0 < αMinus) :
    let μ := laplaceMeasure 10; let k := laplaceKernel 10 2
    let αRate := αPlus * rickerKernelGamma μ k
    let F := fun t ↦ spatialRickerOp μ (rickerScheduleAlpha αPlus αMinus αRate t) k
      (rickerScheduleB figure2Inhomogeneity t)
    let f := spatialRickerOp μ αPlus k figure2Inhomogeneity
    (∃! 𝒜 : Set (ℤ × C(laplaceHabitat 10, EucSpace 1)),
      IsPullbackAttractor Set.univ (fun _ ↦ rickerCone (laplaceHabitat 10)) F 𝒜 ∧
        IsBoundedNonaut Set.univ 𝒜) ∧
    (∃ uStar ∈ rickerCone (laplaceHabitat 10), f uStar = uStar ∧
      IsGlobalAttractorOn (rickerCone (laplaceHabitat 10)) f {uStar} ∧
      ∃ A₁ ⊆ rickerCone (laplaceHabitat 10),
        IsAutonomousAbsorbingOn (rickerCone (laplaceHabitat 10)) f A₁ ∧ uStar ∈ A₁ ∧
        IsForwardAbsorbing natZeroInterval (rickerCone (laplaceHabitat 10)) F
          (natZeroInterval ×ˢ A₁) ∧
        (∀ τ ∈ natZeroInterval, forwardFibreLimitSet F (natZeroInterval ×ˢ A₁) τ = {uStar}) ∧
        forwardOmegaMinus natZeroInterval F (natZeroInterval ×ˢ A₁) = {uStar} ∧
        forwardOmegaPlus natZeroInterval F (natZeroInterval ×ˢ A₁) = {uStar}) := by
  obtain ⟨hRate, hSchedSmall⟩ := laplace_ricker_smallness_of_le hαPlus.1 hαPlus.2
  exact spatialRicker_schedule_pullback_and_forward (laplaceMeasure_univ_ne_zero (by norm_num))
    hαPlus.1 hαMinus (laplaceKernel_nonneg (by norm_num)) figure2Inhomogeneity_nonneg
    hRate hSchedSmall

end LaplaceRicker

end Papers.arxiv_2205_05556

end
