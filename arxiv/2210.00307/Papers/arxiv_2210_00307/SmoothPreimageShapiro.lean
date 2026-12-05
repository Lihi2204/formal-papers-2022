module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, Michel Théra, Jen-Chih Yao,
   "Primal Characterizations of Error Bounds for Composite-convex Inequalities",
   arXiv:2210.00307, https://arxiv.org/abs/2210.00307. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_00307.ShapiroContact

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Preservation of the Shapiro First-Order Contact Property under Smooth Preimages

This module formalizes Proposition 3.3 and Proposition 3.4 from Wei, Théra, and Yao,
*Primal Characterizations of Error Bounds for Composite-convex Inequalities* (`arXiv:2210.00307v1`),
under standard Lean axioms.

## Main declarations

- `hasFirstOrderShapiroContactAt_preimage_of_isMetricallyRegularSingleAt` (Proposition 3.4):
  preservation of the Shapiro first-order contact property under preimages of metrically regular
  $C^1$ mappings between Banach spaces.
- `hasFirstOrderShapiroContactAt_preimage_of_robinson` (Proposition 3.3):
  preservation of the Shapiro first-order contact property under preimages of closed convex cones
  satisfying the Robinson qualification $0 \in \mathrm{int}(\varphi(\bar{x}) +
  \nabla\varphi(\bar{x})\mathbb{X} - A)$.

## Source correspondence

- Proposition 3.3 (`\label{proposition:pro3}`, lines 611–617):
  `hasFirstOrderShapiroContactAt_preimage_of_robinson`.
- Proposition 3.4 (`\label{proposition:pro4}`, lines 624–632 and 761–812):
  `hasFirstOrderShapiroContactAt_preimage_of_isMetricallyRegularSingleAt`.
-/

@[expose] public section

open Filter Function Metric Set
open scoped Topology Pointwise ENNReal NNReal

namespace Papers.arxiv_2210_00307

section SmoothPreimageShapiro

/-- **Proposition 3.4**: If `φ : X → Y` between real Banach spaces is
continuously differentiable (`ContDiff ℝ 1 φ`), `A ⊆ Y` is closed and has the Shapiro first-order
contact property at `φ xBar`, and `φ` is metrically regular at `xBar`, then `φ ⁻¹' A` has the
Shapiro first-order contact property at `xBar`. -/
theorem hasFirstOrderShapiroContactAt_preimage_of_isMetricallyRegularSingleAt
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {φ : X → Y} {A : Set Y} {xBar : X}
    (hφ : ContDiff ℝ 1 φ) (hA : IsClosed A) (hxBar : xBar ∈ φ ⁻¹' A)
    (hAsh : HasFirstOrderShapiroContactAt A (φ xBar))
    (hreg : IsMetricallyRegularSingleAt φ xBar) :
    HasFirstOrderShapiroContactAt (φ ⁻¹' A) xBar := by
  have hφ_at : ContDiffAt ℝ 1 φ xBar := hφ.contDiffAt
  have hcont : ContinuousAt φ xBar := hφ.continuous.continuousAt
  have hdiff : DifferentiableAt ℝ φ xBar := ContDiffAt.differentiableAt hφ_at one_ne_zero
  have hdiff_nhds : ∀ᶠ x in 𝓝 xBar, DifferentiableAt ℝ φ x :=
    Eventually.of_forall fun _ ↦ ContDiffAt.differentiableAt hφ.contDiffAt one_ne_zero
  have hsurj : Function.Surjective (fderiv ℝ φ xBar) :=
    surjective_fderiv_of_isMetricallyRegularSingleAt hdiff hreg
  have hnot_meagre : ¬ IsMeagre (Set.range (fderiv ℝ φ xBar)) := by
    rw [hsurj.range_eq]
    exact not_isMeagre_of_isGδ_of_dense IsGδ.univ dense_univ
  obtain ⟨μ, hμ, δ_lin, hδ_lin, Hlin⟩ :=
    exists_ball_infEDist_preimage_fderiv_le_of_contDiffAt hφ_at hnot_meagre
  obtain ⟨δ_tan, hδ_tan, Htan⟩ :=
    eventually_posTangentConeAt_preimage_eq A hdiff_nhds hreg
  obtain ⟨-, -, HA_sh⟩ := hasFirstOrderShapiroContactAt_iff.mp hAsh
  rw [hasFirstOrderShapiroContactAt_iff]
  refine ⟨hA.preimage hφ.continuous, hxBar, fun ε hε ↦ ?_⟩
  have hstr := hφ.hasStrictFDerivAt (x := xBar) one_ne_zero
  have hcont_fd : ContinuousAt (fderiv ℝ φ) xBar := ContDiffAt.continuousAt_fderiv hφ_at one_ne_zero
  have hε_str : 0 < ε / (4 * μ) := by positivity
  set K : ℝ := ‖fderiv ℝ φ xBar‖ + ε / (4 * μ)
  have hK : 0 < K := by positivity
  obtain ⟨δ_str, hδ_str, Hstr⟩ :=
    Metric.eventually_nhds_iff.mp (hstr.isLittleO.bound hε_str)
  obtain ⟨δ_fd, hδ_fd, Hfd⟩ := Metric.eventually_nhds_iff.mp
    (hcont_fd.preimage_mem_nhds (Metric.ball_mem_nhds _ hε_str))
  obtain ⟨δ_A, hδ_A, HA_ball⟩ := HA_sh (ε / (2 * K * μ)) (by positivity)
  obtain ⟨δ_cont, hδ_cont, Hcont_ball⟩ := Metric.eventually_nhds_iff.mp
    (hcont.preimage_mem_nhds (Metric.ball_mem_nhds (φ xBar) hδ_A))
  set δ : ℝ := min δ_lin (min δ_tan (min δ_str (min δ_fd δ_cont)))
  have hδ : 0 < δ := lt_min hδ_lin (lt_min hδ_tan (lt_min hδ_str (lt_min hδ_fd hδ_cont)))
  refine ⟨δ, hδ, fun x hx u hu ↦ ?_⟩
  have hx_b : dist x xBar < δ := Metric.mem_ball.mp hx.2
  have hu_b : dist u xBar < δ := Metric.mem_ball.mp hu.2
  have hu_lin : u ∈ Metric.ball xBar δ_lin := Metric.mem_ball.mpr (hu_b.trans_le (min_le_left _ _))
  have hu_tan : u ∈ Metric.ball xBar δ_tan ∩ φ ⁻¹' A :=
    ⟨Metric.mem_ball.mpr (hu_b.trans_le ((min_le_right _ _).trans (min_le_left _ _))), hu.1⟩
  have hxu_str : dist (x, u) (xBar, xBar) < δ_str := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hx_b.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      hu_b.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hu_fd : dist u xBar < δ_fd := hu_b.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hx_cont : dist x xBar < δ_cont := hx_b.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hu_cont : dist u xBar < δ_cont := hu_b.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hfd_norm : ‖fderiv ℝ φ u - fderiv ℝ φ xBar‖ ≤ ε / (4 * μ) := by
    have h1 := Metric.mem_ball.mp (Hfd hu_fd); rw [dist_eq_norm] at h1; exact h1.le
  have htaylor : ‖φ x - φ u - fderiv ℝ φ u (x - u)‖ ≤ (ε / (2 * μ)) * ‖x - u‖ := by
    calc
      ‖φ x - φ u - fderiv ℝ φ u (x - u)‖
        = ‖(φ x - φ u - fderiv ℝ φ xBar (x - u)) -
            (fderiv ℝ φ u - fderiv ℝ φ xBar) (x - u)‖ := by
          congr 1; simp [sub_eq_add_neg]; abel
      _ ≤ ‖φ x - φ u - fderiv ℝ φ xBar (x - u)‖ +
            ‖(fderiv ℝ φ u - fderiv ℝ φ xBar) (x - u)‖ := norm_sub_le _ _
      _ ≤ (ε / (4 * μ)) * ‖x - u‖ + ‖fderiv ℝ φ u - fderiv ℝ φ xBar‖ * ‖x - u‖ :=
          add_le_add (Hstr hxu_str) ((fderiv ℝ φ u - fderiv ℝ φ xBar).le_opNorm _)
      _ ≤ (ε / (4 * μ)) * ‖x - u‖ + (ε / (4 * μ)) * ‖x - u‖ := by gcongr
      _ = (ε / (2 * μ)) * ‖x - u‖ := by ring
  have hlip : ‖φ x - φ u‖ ≤ K * ‖x - u‖ := by
    calc
      ‖φ x - φ u‖ = ‖(φ x - φ u - fderiv ℝ φ xBar (x - u)) + fderiv ℝ φ xBar (x - u)‖ := by
          congr 1; abel
      _ ≤ ‖φ x - φ u - fderiv ℝ φ xBar (x - u)‖ + ‖fderiv ℝ φ xBar (x - u)‖ := norm_add_le _ _
      _ ≤ (ε / (4 * μ)) * ‖x - u‖ + ‖fderiv ℝ φ xBar‖ * ‖x - u‖ :=
          add_le_add (Hstr hxu_str) ((fderiv ℝ φ xBar).le_opNorm _)
      _ = K * ‖x - u‖ := by dsimp [K]; ring
  have hA_est : Metric.infDist (φ x - φ u) (posTangentConeAt A (φ u)) ≤
      (ε / (2 * K * μ)) * ‖φ x - φ u‖ :=
    HA_ball (φ x) ⟨hx.1, Hcont_ball hx_cont⟩ (φ u) ⟨hu.1, Hcont_ball hu_cont⟩
  rw [Htan u hu_tan]
  have h_edist : Metric.infEDist (x - u) ((fderiv ℝ φ u) ⁻¹' posTangentConeAt A (φ u)) ≤
      ENNReal.ofReal (ε * ‖x - u‖) := by
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    have hη' : 0 < (η : ℝ) / (2 * μ) := by positivity
    have hne_cone : (posTangentConeAt A (φ u)).Nonempty :=
      ⟨0, VariationalAnalysis.zero_mem_posTangentConeAt_of_mem hu.1⟩
    obtain ⟨v, hv_cone, hv_dist⟩ :=
      (Metric.infDist_lt_iff hne_cone).mp
        (lt_add_of_pos_right (Metric.infDist (φ x - φ u) (posTangentConeAt A (φ u))) hη')
    have h1 : Metric.infEDist (x - u) ((fderiv ℝ φ u) ⁻¹' posTangentConeAt A (φ u)) ≤
        ENNReal.ofReal μ * ENNReal.ofReal ‖fderiv ℝ φ u (x - u) - v‖ :=
      (Metric.infEDist_anti (preimage_mono (singleton_subset_iff.mpr hv_cone))).trans
        (Hlin u hu_lin (x - u) v)
    have hnorm_v : ‖fderiv ℝ φ u (x - u) - v‖ ≤
        ‖φ x - φ u - fderiv ℝ φ u (x - u)‖ + dist (φ x - φ u) v := by
      calc
        ‖fderiv ℝ φ u (x - u) - v‖
          = ‖-(φ x - φ u - fderiv ℝ φ u (x - u)) + ((φ x - φ u) - v)‖ := by
            congr 1; simp [sub_eq_add_neg]; abel
        _ ≤ ‖-(φ x - φ u - fderiv ℝ φ u (x - u))‖ + ‖(φ x - φ u) - v‖ := norm_add_le _ _
        _ = ‖φ x - φ u - fderiv ℝ φ u (x - u)‖ + dist (φ x - φ u) v := by
            rw [norm_neg, dist_eq_norm]
    have hbound_real : μ * ‖fderiv ℝ φ u (x - u) - v‖ ≤ ε * ‖x - u‖ + (η : ℝ) := by
      calc
        μ * ‖fderiv ℝ φ u (x - u) - v‖
          ≤ μ * (‖φ x - φ u - fderiv ℝ φ u (x - u)‖ + dist (φ x - φ u) v) :=
              mul_le_mul_of_nonneg_left hnorm_v hμ.le
        _ ≤ μ * (‖φ x - φ u - fderiv ℝ φ u (x - u)‖ +
              (Metric.infDist (φ x - φ u) (posTangentConeAt A (φ u)) + (η : ℝ) / (2 * μ))) := by
            gcongr
        _ ≤ μ * ((ε / (2 * μ)) * ‖x - u‖ +
              ((ε / (2 * K * μ)) * ‖φ x - φ u‖ + (η : ℝ) / (2 * μ))) := by gcongr
        _ ≤ μ * ((ε / (2 * μ)) * ‖x - u‖ +
              ((ε / (2 * K * μ)) * (K * ‖x - u‖) + (η : ℝ) / (2 * μ))) := by gcongr
        _ = ε * ‖x - u‖ + (η : ℝ) / 2 := by field_simp [hμ.ne', hK.ne']; ring
        _ ≤ ε * ‖x - u‖ + (η : ℝ) := by linarith [(NNReal.coe_nonneg η)]
    calc
      Metric.infEDist (x - u) ((fderiv ℝ φ u) ⁻¹' posTangentConeAt A (φ u))
        ≤ ENNReal.ofReal μ * ENNReal.ofReal ‖fderiv ℝ φ u (x - u) - v‖ := h1
      _ = ENNReal.ofReal (μ * ‖fderiv ℝ φ u (x - u) - v‖) := (ENNReal.ofReal_mul hμ.le).symm
      _ ≤ ENNReal.ofReal (ε * ‖x - u‖ + (η : ℝ)) := ENNReal.ofReal_le_ofReal hbound_real
      _ ≤ ENNReal.ofReal (ε * ‖x - u‖) + ENNReal.ofReal (η : ℝ) := ENNReal.ofReal_add_le
      _ = ENNReal.ofReal (ε * ‖x - u‖) + ↑η := by simp
  have h_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_edist
  rwa [ENNReal.toReal_ofReal (mul_nonneg hε.le (norm_nonneg _))] at h_toReal

/-- Convexity of the bounded Robinson-qualification approximation set. -/
private lemma convex_robinson_approx_set
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (A : ConvexCone ℝ Y) (yBar : Y) (R : ℝ) :
    Convex ℝ {z : Y | ∃ (u : X) (a : Y),
      ‖u‖ ≤ R ∧ a ∈ (A : Set Y) ∧ ‖a‖ ≤ R ∧ z = yBar + L u - a} := by
  rintro z₁ ⟨u₁, a₁, hu₁, ha₁A, ha₁, rfl⟩ z₂ ⟨u₂, a₂, hu₂, ha₂A, ha₂, rfl⟩ α β hα hβ hαβ
  refine ⟨α • u₁ + β • u₂, α • a₁ + β • a₂, ?_, A.convex ha₁A ha₂A hα hβ hαβ, ?_, ?_⟩
  · calc
      ‖α • u₁ + β • u₂‖ ≤ ‖α • u₁‖ + ‖β • u₂‖ := norm_add_le _ _
      _ = α * ‖u₁‖ + β * ‖u₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
      _ ≤ α * R + β * R := by gcongr
      _ = R := by rw [← add_mul, hαβ, one_mul]
  · calc
      ‖α • a₁ + β • a₂‖ ≤ ‖α • a₁‖ + ‖β • a₂‖ := norm_add_le _ _
      _ = α * ‖a₁‖ + β * ‖a₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
      _ ≤ α * R + β * R := by gcongr
      _ = R := by rw [← add_mul, hαβ, one_mul]
  · rw [map_add, map_smul, map_smul]
    calc
      α • (yBar + L u₁ - a₁) + β • (yBar + L u₂ - a₂)
        = (α + β) • yBar + (α • L u₁ + β • L u₂) - (α • a₁ + β • a₂) := by
          rw [add_smul]; simp only [smul_add, smul_sub]; abel
      _ = yBar + (α • L u₁ + β • L u₂) - (α • a₁ + β • a₂) := by rw [hαβ, one_smul]

/-- Robinson-qualification open-ball covering lemma: if `L₀ : X →L[ℝ] Y` between real Banach
spaces, `A : ConvexCone ℝ Y` is closed, `yBar ∈ (A : Set Y)`, and
`(0 : Y) ∈ interior ({yBar} + Set.range L₀ - (A : Set Y))`, then there exist `r₁ > 0` and
`M₁ > 0` such that `Metric.ball (0 : Y) r₁` lies in the closure of
`{yBar + L₀ u - a | (u : X) (a : Y) (_ : ‖u‖ ≤ M₁) (_ : a ∈ A) (_ : ‖a‖ ≤ M₁)}`. -/
private lemma exists_ball_subset_closure_robinson_set
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L₀ : X →L[ℝ] Y) {A : ConvexCone ℝ Y} {yBar : Y} (hyBar : yBar ∈ (A : Set Y))
    (hrob : (0 : Y) ∈ interior ({yBar} + Set.range L₀ - (A : Set Y))) :
    ∃ r₁ > (0 : ℝ), ∃ M₁ > (0 : ℝ),
      Metric.ball (0 : Y) r₁ ⊆
        closure {z : Y | ∃ (u : X) (a : Y),
          ‖u‖ ≤ M₁ ∧ a ∈ (A : Set Y) ∧ ‖a‖ ≤ M₁ ∧ z = yBar + L₀ u - a} := by
  let E (n : ℕ) : Set Y :=
    {z : Y | ∃ (u : X) (a : Y),
      ‖u‖ ≤ (n : ℝ) + 1 ∧ a ∈ (A : Set Y) ∧ ‖a‖ ≤ (n : ℝ) + 1 ∧ z = yBar + L₀ u - a}
  have hE_conv : ∀ n : ℕ, Convex ℝ (E n) := fun n ↦
    convex_robinson_approx_set L₀ A yBar ((n : ℝ) + 1)
  have hcov : {yBar} + Set.range L₀ - (A : Set Y) ⊆ ⋃ n : ℕ, E n := by
    rintro z ⟨_, ⟨_, rfl, y, ⟨u, rfl⟩, rfl⟩, a, haA, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max ‖u‖ ‖a‖)
    refine mem_iUnion.mpr ⟨n, u, a, ?_, haA, ?_, rfl⟩
    · exact ((le_max_left _ _).trans_lt hn).le.trans (le_add_of_nonneg_right zero_le_one)
    · exact ((le_max_right _ _).trans_lt hn).le.trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨ρ, hρ, hball_ρ⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hrob)
  have hball_cov : Metric.ball (0 : Y) ρ ⊆ ⋃ n : ℕ, closure (E n) :=
    hball_ρ.trans (hcov.trans (iUnion_mono fun _ ↦ subset_closure))
  have hnot_all : ¬ ∀ n : ℕ, IsNowhereDense (closure (E n)) := by
    intro hall
    have hdense_inter : Dense (⋂ n : ℕ, (closure (E n))ᶜ) :=
      BaireSpace.baire_property (fun n : ℕ ↦ (closure (E n))ᶜ)
        (fun _ ↦ isClosed_closure.isOpen_compl)
        (fun n ↦ dense_iff_closure_eq.mpr (by
          rw [← compl_inj_iff, compl_univ, ← interior_compl, compl_compl]
          exact (isClosed_closure.isNowhereDense_iff).mp (hall n)))
    obtain ⟨y, hy_ball, hy_inter⟩ :=
      hdense_inter.inter_open_nonempty (Metric.ball (0 : Y) ρ) Metric.isOpen_ball
        ⟨0, Metric.mem_ball_self hρ⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hball_cov hy_ball)
    exact (mem_iInter.mp hy_inter n) hn
  push Not at hnot_all
  obtain ⟨n₀, hn₀⟩ := hnot_all
  have hint_ne : (interior (closure (E n₀))).Nonempty := by
    rw [nonempty_iff_ne_empty]
    exact fun hemp ↦ hn₀ ((isClosed_closure.isNowhereDense_iff).mpr hemp)
  obtain ⟨w₀, hw₀_int⟩ := hint_ne
  obtain ⟨r₀, hr₀, hball_w₀⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw₀_int)
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ‖yBar‖
  have hzero_Ek₀ : (0 : Y) ∈ E k₀ :=
    ⟨0, yBar, by norm_num; positivity, hyBar,
      hk₀.le.trans (le_add_of_nonneg_right zero_le_one), by simp⟩
  let N₁ : ℕ := max n₀ k₀
  have hE_mono : ∀ {a b : ℕ}, a ≤ b → E a ⊆ E b := fun hab z ⟨u, a, hu, haA, ha, hz⟩ ↦
    ⟨u, a, hu.trans (by exact_mod_cast Nat.add_le_add_right hab 1), haA,
      ha.trans (by exact_mod_cast Nat.add_le_add_right hab 1), hz⟩
  have hzero_N₁ : (0 : Y) ∈ closure (E N₁) := subset_closure (hE_mono (le_max_right _ _) hzero_Ek₀)
  have hball_N₁ : Metric.ball w₀ r₀ ⊆ closure (E N₁) :=
    hball_w₀.trans (closure_mono (hE_mono (le_max_left _ _)))
  set t : ℝ := min 1 ((ρ / 2) / (‖w₀‖ + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (half_pos hρ) (by positivity))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have htw₀_norm : ‖t • w₀‖ < ρ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    calc
      t * ‖w₀‖ ≤ ((ρ / 2) / (‖w₀‖ + 1)) * ‖w₀‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ < ((ρ / 2) / (‖w₀‖ + 1)) * (‖w₀‖ + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) (div_pos (half_pos hρ) (by positivity))
      _ = ρ / 2 := div_mul_cancel₀ _ (by positivity)
  have hneg_tw₀_mem : -(t • w₀) ∈ Metric.ball (0 : Y) ρ := by
    rw [Metric.mem_ball, dist_zero_right, norm_neg]; exact htw₀_norm.trans (half_lt_self hρ)
  obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp (hcov (hball_ρ hneg_tw₀_mem))
  let M : ℕ := max N₁ m₀
  have hzero_M : (0 : Y) ∈ closure (E M) := closure_mono (hE_mono (le_max_left _ _)) hzero_N₁
  have hneg_tw₀_M : -(t • w₀) ∈ closure (E M) := subset_closure (hE_mono (le_max_right _ _) hm₀)
  have hball_w₀_M : Metric.ball w₀ r₀ ⊆ closure (E M) :=
    hball_N₁.trans (closure_mono (hE_mono (le_max_left _ _)))
  have hconv_clM : Convex ℝ (closure (E M)) := (hE_conv M).closure
  refine ⟨(t * r₀) / 2, by positivity, (M : ℝ) + 1, by positivity, fun z hz ↦ ?_⟩
  have hz_norm : ‖z‖ < (t * r₀) / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hw_ball : w₀ + (2 * t⁻¹) • z ∈ Metric.ball w₀ r₀ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    calc
      2 * t⁻¹ * ‖z‖ < 2 * t⁻¹ * ((t * r₀) / 2) := mul_lt_mul_of_pos_left hz_norm (by positivity)
      _ = r₀ := by field_simp [ht_pos.ne']
  have hpt1 : t • (w₀ + (2 * t⁻¹) • z) ∈ closure (E M) := by
    rw [show t • (w₀ + (2 * t⁻¹) • z) = (1 - t) • (0 : Y) + t • (w₀ + (2 * t⁻¹) • z) by simp]
    exact hconv_clM hzero_M (hball_w₀_M hw_ball) (sub_nonneg.mpr ht_le_one) ht_pos.le
      (sub_add_cancel 1 t)
  have hmid : (1 / 2 : ℝ) • (-(t • w₀)) + (1 / 2 : ℝ) • (t • (w₀ + (2 * t⁻¹) • z)) ∈
      closure (E M) :=
    hconv_clM hneg_tw₀_M hpt1 (by norm_num) (by norm_num) (by norm_num)
  have heq_z : (1 / 2 : ℝ) • (-(t • w₀)) + (1 / 2 : ℝ) • (t • (w₀ + (2 * t⁻¹) • z)) = z := by
    rw [smul_add, smul_smul, show t * (2 * t⁻¹) = 2 by field_simp [ht_pos.ne'], smul_add]
    have h1 : (1 / 2 : ℝ) • (-(t • w₀)) + (1 / 2 : ℝ) • (t • w₀) = 0 := by
      rw [← smul_add, neg_add_cancel, smul_zero]
    rw [← add_assoc, h1, zero_add, smul_smul]; norm_num
  rwa [heq_z] at hmid

/-- Robinson-qualification nonlinear error bound for `φ(x) ∈ A`: under the hypotheses of
Proposition 3.3, there exist `κ > 0` and `δ₁ > 0` such that
`Metric.infDist z (φ ⁻¹' (A : Set Y)) ≤ κ * Metric.infDist (φ z) (A : Set Y)` for all
`z ∈ Metric.ball xBar δ₁`. -/
private lemma exists_ball_infDist_preimage_cone_le_of_robinson
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {φ : X → Y} {A : ConvexCone ℝ Y} {xBar : X}
    (hφ : ContDiff ℝ 1 φ) (hA : IsClosed (A : Set Y)) (hxBar : xBar ∈ φ ⁻¹' (A : Set Y))
    (hrob : (0 : Y) ∈ interior ({φ xBar} + Set.range (fderiv ℝ φ xBar) - (A : Set Y))) :
    ∃ κ > (0 : ℝ), ∃ δ₁ > (0 : ℝ), ∀ z ∈ Metric.ball xBar δ₁,
      Metric.infDist z (φ ⁻¹' (A : Set Y)) ≤ κ * Metric.infDist (φ z) (A : Set Y) := by
  set L₀ : X →L[ℝ] Y := fderiv ℝ φ xBar
  obtain ⟨r₁, hr₁, M₁, hM₁, hball_cl⟩ := exists_ball_subset_closure_robinson_set L₀ hxBar hrob
  have hstr := hφ.hasStrictFDerivAt (x := xBar) one_ne_zero
  have hcont : ContinuousAt φ xBar := hφ.continuous.continuousAt
  obtain ⟨δ_str, hδ_str, Hstr⟩ :=
    Metric.eventually_nhds_iff.mp (hstr.isLittleO.bound (by positivity : 0 < r₁ / (16 * M₁)))
  obtain ⟨δ_val, hδ_val, Hval⟩ := Metric.eventually_nhds_iff.mp
    (hcont.preimage_mem_nhds (Metric.ball_mem_nhds (φ xBar) (by positivity : 0 < r₁ / 16)))
  set δ₀ : ℝ := min δ_str (min δ_val 1)
  have hδ₀ : 0 < δ₀ := lt_min hδ_str (lt_min hδ_val zero_lt_one)
  have hδ₀_le_one : δ₀ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set C_A : ℝ := M₁ + δ₀ + r₁ / 8 + r₁ / 8 + ‖φ xBar‖
  set M₂ : ℝ := max M₁ (max 1 (M₁ + C_A))
  have hM₂ : 0 < M₂ := lt_of_lt_of_le hM₁ (le_max_left _ _)
  have hM₂_ge_one : 1 ≤ M₂ := (le_max_left _ _).trans (le_max_right _ _)
  have hM₂_ge_sum : M₁ + C_A ≤ M₂ := (le_max_right _ _).trans (le_max_right _ _)
  set κ : ℝ := (8 * M₂) / r₁
  have hκ : 0 < κ := by positivity
  obtain ⟨δ_init, hδ_init, Hinit⟩ := Metric.eventually_nhds_iff.mp
    (hcont.preimage_mem_nhds
      (Metric.ball_mem_nhds (φ xBar) (by positivity : 0 < r₁ / (32 * M₂) * δ₀)))
  set δ₁ : ℝ := min (δ₀ / 2) δ_init
  have hδ₁ : 0 < δ₁ := lt_min (half_pos hδ₀) hδ_init
  refine ⟨κ, hκ, δ₁, hδ₁, fun z hz ↦ ?_⟩
  by_cases hzA : z ∈ φ ⁻¹' (A : Set Y)
  · rw [Metric.infDist_zero_of_mem hzA]; exact mul_nonneg hκ.le Metric.infDist_nonneg
  · have hz_δ₀ : dist z xBar < δ₀ / 2 := (Metric.mem_ball.mp hz).trans_le (min_le_left _ _)
    have hz_init : dist z xBar < δ_init := (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
    have hd_lt : Metric.infDist (φ z) (A : Set Y) < (r₁ / (32 * M₂)) * δ₀ :=
      (Metric.infDist_le_dist_of_mem (x := φ z) (hxBar : φ xBar ∈ (A : Set Y))).trans_lt
        (Metric.mem_ball.mp (Hinit hz_init))
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    set η₁ : ℝ := min (η / κ) ((r₁ / (32 * M₂)) * δ₀ - Metric.infDist (φ z) (A : Set Y))
    have hη₁ : 0 < η₁ := lt_min (div_pos hη hκ) (sub_pos.mpr hd_lt)
    obtain ⟨a_z, ha_zA, ha_z_dist⟩ :=
      (Metric.infDist_lt_iff ⟨φ xBar, hxBar⟩).mp (lt_add_of_pos_right _ hη₁)
    have ha_z_bound : ‖φ z - a_z‖ < (r₁ / (32 * M₂)) * δ₀ := by
      rw [← dist_eq_norm]
      linarith [min_le_right (η / κ) ((r₁ / (32 * M₂)) * δ₀ - Metric.infDist (φ z) (A : Set Y))]
    let MType := X × (A : Set Y)
    have : CompleteSpace MType := inferInstanceAs (CompleteSpace (X × (A : Set Y)))
    let gObj : MType → ℝ := fun p ↦ ‖φ p.1 - (p.2 : Y)‖
    have hg_cont : Continuous gObj := (hφ.continuous.fst'.sub continuous_subtype_val.snd').norm
    have hg_bdd : BddBelow (Set.range gObj) := ⟨0, by rintro _ ⟨p, rfl⟩; exact norm_nonneg _⟩
    set ε_ek : ℝ := r₁ / (8 * M₂)
    have hε_ek : 0 < ε_ek := by positivity
    obtain ⟨pStar, hp_le, hp_min⟩ :=
      hg_cont.lowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist hg_bdd hε_ek
        (z, ⟨a_z, ha_zA⟩)
    have hdist_pStar : dist pStar (z, ⟨a_z, ha_zA⟩) ≤ κ * ‖φ z - a_z‖ := by
      have h1 : ε_ek * dist pStar (z, ⟨a_z, ha_zA⟩) ≤ gObj (z, ⟨a_z, ha_zA⟩) := by
        linarith [hp_le, (norm_nonneg (φ pStar.1 - (pStar.2 : Y)) : 0 ≤ gObj pStar)]
      calc
        dist pStar (z, ⟨a_z, ha_zA⟩) ≤ gObj (z, ⟨a_z, ha_zA⟩) / ε_ek := (le_div_iff₀' hε_ek).mpr h1
        _ = κ * ‖φ z - a_z‖ := by dsimp [gObj, ε_ek, κ]; field_simp [hr₁.ne', hM₂.ne']
    have hxStar_z : ‖pStar.1 - z‖ < δ₀ / 4 := by
      have h1 : dist pStar.1 z ≤ dist pStar (z, ⟨a_z, ha_zA⟩) := le_max_left _ _
      rw [dist_eq_norm] at h1
      calc
        ‖pStar.1 - z‖ ≤ κ * ‖φ z - a_z‖ := h1.trans hdist_pStar
        _ < κ * ((r₁ / (32 * M₂)) * δ₀) := mul_lt_mul_of_pos_left ha_z_bound hκ
        _ = δ₀ / 4 := by dsimp [κ]; field_simp [hr₁.ne', hM₂.ne']; ring
    have hxStar_bar_three_quarter : dist pStar.1 xBar < 3 * δ₀ / 4 := by
      calc
        dist pStar.1 xBar ≤ dist pStar.1 z + dist z xBar := dist_triangle _ _ _
        _ < δ₀ / 4 + δ₀ / 2 := add_lt_add (by rwa [dist_eq_norm]) hz_δ₀
        _ = 3 * δ₀ / 4 := by ring
    have hxStar_bar : dist pStar.1 xBar < δ₀ :=
      hxStar_bar_three_quarter.trans (by linarith)
    have hwStar_zero : φ pStar.1 - (pStar.2 : Y) = 0 := by
      by_contra hw_ne
      set wStar : Y := φ pStar.1 - (pStar.2 : Y)
      have hw_pos : 0 < ‖wStar‖ := norm_pos_iff.mpr hw_ne
      have hw_le : ‖wStar‖ ≤ ‖φ z - a_z‖ := by
        linarith [hp_le, mul_nonneg hε_ek.le (dist_nonneg : 0 ≤ dist pStar (z, ⟨a_z, ha_zA⟩))]
      have hw_lt : ‖wStar‖ < r₁ / 8 := by
        calc
          ‖wStar‖ ≤ ‖φ z - a_z‖ := hw_le
          _ < (r₁ / (32 * M₂)) * δ₀ := ha_z_bound
          _ ≤ (r₁ / (32 * 1)) * 1 := by gcongr
          _ < r₁ / 8 := by linarith
      set zStar : Y := -(r₁ / (2 * ‖wStar‖)) • wStar
      have hzStar_ball : zStar ∈ Metric.ball (0 : Y) r₁ := by
        dsimp [zStar]
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by positivity)]
        calc
          r₁ / (2 * ‖wStar‖) * ‖wStar‖ = r₁ / 2 := by field_simp [hw_pos.ne']
          _ < r₁ := half_lt_self hr₁
      obtain ⟨_, ⟨u, a₀, hu_norm, ha₀A, ha₀_norm, rfl⟩, happrox⟩ :=
        Metric.mem_closure_iff.mp (hball_cl hzStar_ball) (r₁ / 16) (by positivity)
      set s : ℝ := ‖wStar‖ / (r₁ / 2)
      have hs_pos : 0 < s := by positivity
      have hs_lt_one : s < 1 := (div_lt_one (half_pos hr₁)).mpr (by linarith)
      let x' : X := pStar.1 + s • u
      let a' : Y := (1 - s) • (pStar.2 : Y) + s • a₀
      have ha'A : a' ∈ (A : Set Y) :=
        A.convex pStar.2.2 ha₀A (sub_nonneg.mpr hs_lt_one.le) hs_pos.le (sub_add_cancel 1 s)
      have hx'_bar : dist x' xBar < δ₀ := by
        have h1 : dist x' pStar.1 < δ₀ / 4 := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le]
          calc
            s * ‖u‖ ≤ s * M₁ := mul_le_mul_of_nonneg_left hu_norm hs_pos.le
            _ < (((r₁ / (32 * M₂)) * δ₀) / (r₁ / 2)) * M₁ := by
                dsimp [s]
                exact mul_lt_mul_of_pos_right
                  (div_lt_div_of_pos_right (hw_le.trans_lt ha_z_bound) (half_pos hr₁)) hM₁
            _ ≤ (((r₁ / (32 * M₂)) * δ₀) / (r₁ / 2)) * M₂ := by gcongr; exact le_max_left _ _
            _ = δ₀ / 16 := by field_simp [hr₁.ne', hM₂.ne']; ring
            _ < δ₀ / 4 := by linarith
        calc
          dist x' xBar ≤ dist x' pStar.1 + dist pStar.1 xBar := dist_triangle _ _ _
          _ < δ₀ / 4 + 3 * δ₀ / 4 := add_lt_add h1 hxStar_bar_three_quarter
          _ = δ₀ := by ring
      have hφ_x'bar : ‖φ xBar - φ pStar.1‖ < r₁ / 16 := by
        have h1 := Metric.mem_ball.mp
          (Hval (hxStar_bar.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
        rwa [dist_comm, dist_eq_norm] at h1
      have haStar_bar : ‖(pStar.2 : Y) - φ xBar‖ < r₁ / 4 := by
        have hrew : (pStar.2 : Y) - φ xBar = (φ pStar.1 - φ xBar) - wStar := by dsimp [wStar]; abel
        calc
          ‖(pStar.2 : Y) - φ xBar‖ ≤ ‖φ pStar.1 - φ xBar‖ + ‖wStar‖ := by
              rw [hrew]; exact norm_sub_le _ _
          _ = ‖φ xBar - φ pStar.1‖ + ‖wStar‖ := by rw [norm_sub_rev]
          _ < r₁ / 16 + r₁ / 8 := add_lt_add hφ_x'bar hw_lt
          _ < r₁ / 4 := by linarith
      have haStar_norm : ‖(pStar.2 : Y)‖ ≤ C_A := by
        calc
          ‖(pStar.2 : Y)‖ = ‖((pStar.2 : Y) - φ xBar) + φ xBar‖ := by congr 1; abel
          _ ≤ ‖(pStar.2 : Y) - φ xBar‖ + ‖φ xBar‖ := norm_add_le _ _
          _ ≤ r₁ / 4 + ‖φ xBar‖ := add_le_add haStar_bar.le le_rfl
          _ ≤ C_A := by dsimp [C_A]; linarith [hM₁, hδ₀]
      have h_lin_err : ‖φ x' - φ pStar.1 - L₀ (s • u)‖ ≤ s * (r₁ / 16) := by
        have hpair : dist (x', pStar.1) (xBar, xBar) < δ_str := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨hx'_bar.trans_le (min_le_left _ _), hxStar_bar.trans_le (min_le_left _ _)⟩
        calc
          ‖φ x' - φ pStar.1 - L₀ (s • u)‖ = ‖φ x' - φ pStar.1 - L₀ (x' - pStar.1)‖ := by
              rw [show x' - pStar.1 = s • u by dsimp [x']; abel]
          _ ≤ (r₁ / (16 * M₁)) * ‖x' - pStar.1‖ := Hstr hpair
          _ ≤ (r₁ / (16 * M₁)) * (s * M₁) := by
              gcongr
              rw [show x' - pStar.1 = s • u by dsimp [x']; abel, norm_smul,
                Real.norm_of_nonneg hs_pos.le]
              exact mul_le_mul_of_nonneg_left hu_norm hs_pos.le
          _ = s * (r₁ / 16) := by field_simp [hM₁.ne']
      have hsz_cancel : wStar + s • zStar = 0 := by
        dsimp [s, zStar]
        rw [neg_smul, smul_neg, ← sub_eq_add_neg, sub_eq_zero, smul_smul]
        have h1 : (‖wStar‖ / (r₁ / 2)) * (r₁ / (2 * ‖wStar‖)) = 1 := by
          field_simp [hw_pos.ne', hr₁.ne']
        rw [h1, one_smul]
      have hdecomp : φ x' - a' =
          (wStar + s • zStar) + s • ((φ xBar + L₀ u - a₀) - zStar) +
            s • ((pStar.2 : Y) - φ xBar) + (φ x' - φ pStar.1 - L₀ (s • u)) := by
        dsimp [wStar, a']
        rw [map_smul, sub_smul, one_smul, smul_sub, smul_sub, smul_add, smul_sub]
        abel
      have hfa'_bound : ‖φ x' - a'‖ ≤ s * (3 * r₁ / 8) := by
        rw [hdecomp, hsz_cancel, zero_add]
        have happrox' : ‖(φ xBar + L₀ u - a₀) - zStar‖ ≤ r₁ / 16 := by
          simpa [dist_eq_norm, norm_sub_rev] using happrox.le
        calc
          ‖s • ((φ xBar + L₀ u - a₀) - zStar) + s • ((pStar.2 : Y) - φ xBar) +
              (φ x' - φ pStar.1 - L₀ (s • u))‖
            ≤ ‖s • ((φ xBar + L₀ u - a₀) - zStar)‖ + ‖s • ((pStar.2 : Y) - φ xBar)‖ +
                ‖φ x' - φ pStar.1 - L₀ (s • u)‖ :=
              (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
          _ = s * ‖(φ xBar + L₀ u - a₀) - zStar‖ + s * ‖(pStar.2 : Y) - φ xBar‖ +
                ‖φ x' - φ pStar.1 - L₀ (s • u)‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hs_pos.le]
          _ ≤ s * (r₁ / 16) + s * (r₁ / 4) + s * (r₁ / 16) := by gcongr
          _ = s * (3 * r₁ / 8) := by ring
      have hne_p : (x', ⟨a', ha'A⟩) ≠ pStar := by
        intro heq
        have hfa_eq : φ x' - a' = wStar := by
          have h1 : (x', (⟨a', ha'A⟩ : (A : Set Y))).1 = pStar.1 := congrArg Prod.fst heq
          have h2 : ((⟨a', ha'A⟩ : (A : Set Y)) : Y) = (pStar.2 : Y) :=
            congrArg (fun p : MType ↦ (p.2 : Y)) heq
          dsimp at h1 h2; rw [h1, h2]
        have h1 : ‖wStar‖ ≤ s * (3 * r₁ / 8) := hfa_eq ▸ hfa'_bound
        have h2 : s * (3 * r₁ / 8) = (3 / 4) * ‖wStar‖ := by
          dsimp [s]; field_simp [hr₁.ne']; ring
        linarith
      have hdist_le : dist (x', ⟨a', ha'A⟩) pStar ≤ s * M₂ := by
        rw [Prod.dist_eq]; refine max_le ?_ ?_
        · rw [dist_eq_norm, show x' - pStar.1 = s • u by dsimp [x']; abel, norm_smul,
            Real.norm_of_nonneg hs_pos.le]
          exact mul_le_mul_of_nonneg_left (hu_norm.trans (le_max_left _ _)) hs_pos.le
        · change dist a' (pStar.2 : Y) ≤ s * M₂
          rw [dist_eq_norm, show a' - (pStar.2 : Y) = s • (a₀ - (pStar.2 : Y)) by
            dsimp [a']; rw [sub_smul, one_smul, smul_sub]; abel,
            norm_smul, Real.norm_of_nonneg hs_pos.le]
          refine mul_le_mul_of_nonneg_left ?_ hs_pos.le
          calc
            ‖a₀ - (pStar.2 : Y)‖ ≤ ‖a₀‖ + ‖(pStar.2 : Y)‖ := norm_sub_le _ _
            _ ≤ M₁ + C_A := add_le_add ha₀_norm haStar_norm
            _ ≤ M₂ := hM₂_ge_sum
      have hlt_min := hp_min (x', ⟨a', ha'A⟩) hne_p
      have h_ek_dist : ε_ek * dist (x', ⟨a', ha'A⟩) pStar ≤ s * (r₁ / 8) := by
        calc
          ε_ek * dist (x', ⟨a', ha'A⟩) pStar ≤ ε_ek * (s * M₂) :=
              mul_le_mul_of_nonneg_left hdist_le hε_ek.le
          _ = s * (r₁ / 8) := by dsimp [ε_ek]; field_simp [hM₂.ne']
      have h_sum_eq : s * (3 * r₁ / 8) + s * (r₁ / 8) = ‖wStar‖ := by
        dsimp [s]; field_simp [hr₁.ne']; ring
      have h_obj_x' : gObj (x', ⟨a', ha'A⟩) ≤ s * (3 * r₁ / 8) := hfa'_bound
      have h_obj_p : gObj pStar = ‖wStar‖ := rfl
      linarith
    have hxStar_mem : pStar.1 ∈ φ ⁻¹' (A : Set Y) := by
      rw [mem_preimage, sub_eq_zero.mp hwStar_zero]; exact pStar.2.2
    calc
      Metric.infDist z (φ ⁻¹' (A : Set Y)) ≤ dist z pStar.1 :=
        Metric.infDist_le_dist_of_mem hxStar_mem
      _ = ‖pStar.1 - z‖ := by rw [dist_comm, dist_eq_norm]
      _ ≤ κ * ‖φ z - a_z‖ := by
        have h1 : dist pStar.1 z ≤ dist pStar (z, ⟨a_z, ha_zA⟩) := le_max_left _ _
        rw [dist_eq_norm] at h1; exact h1.trans hdist_pStar
      _ ≤ κ * (Metric.infDist (φ z) (A : Set Y) + η₁) := by
        gcongr; rw [← dist_eq_norm]; exact ha_z_dist.le
      _ ≤ κ * (Metric.infDist (φ z) (A : Set Y) + η / κ) := by gcongr; exact min_le_left _ _
      _ = κ * Metric.infDist (φ z) (A : Set Y) + η := by field_simp [hκ.ne']

/-- Quantitative Banach-Schauder series lifting from a `r / 2` approximation hypothesis on
`Metric.ball (0 : Y) r` into `Metric.ball (0 : Y) (r / 2)` for closed convex cones. -/
private lemma ball_half_subset_robinson_exact_of_approx
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {L : X →L[ℝ] Y} {A : ConvexCone ℝ Y} (hA : IsClosed (A : Set Y)) {yBar : Y}
    {r M : ℝ}
    (happrox : ∀ w ∈ Metric.ball (0 : Y) r, ∃ (u : X) (a : Y),
      ‖u‖ ≤ M ∧ a ∈ (A : Set Y) ∧ ‖a‖ ≤ M ∧ dist w (yBar + L u - a) < r / 2) :
    Metric.ball (0 : Y) (r / 2) ⊆ {z : Y | ∃ (u : X) (a : Y),
      ‖u‖ ≤ M ∧ a ∈ (A : Set Y) ∧ ‖a‖ ≤ M ∧ z = yBar + L u - a} := by
  classical
  let step : Y → Y × X × Y := fun w ↦
    if hw : w ∈ Metric.ball (0 : Y) r then
      let u := Classical.choose (happrox w hw)
      let a := Classical.choose (Classical.choose_spec (happrox w hw))
      ((2 : ℝ) • (w - (yBar + L u - a)), u, a)
    else (0, 0, 0)
  have hstep_spec : ∀ w ∈ Metric.ball (0 : Y) r,
      (step w).1 ∈ Metric.ball (0 : Y) r ∧ ‖(step w).2.1‖ ≤ M ∧
      (step w).2.2 ∈ (A : Set Y) ∧ ‖(step w).2.2‖ ≤ M ∧
      (step w).1 = (2 : ℝ) • (w - (yBar + L (step w).2.1 - (step w).2.2)) := fun w hw ↦ by
    dsimp [step]; split_ifs
    obtain ⟨hu, haA, ha, hd⟩ := Classical.choose_spec (Classical.choose_spec (happrox w hw))
    refine ⟨?_, hu, haA, ha, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [dist_eq_norm] at hd; linarith
  intro z hz
  have hz2 : (2 : ℝ) • z ∈ Metric.ball (0 : Y) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hz' : ‖z‖ < r / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    linarith
  let wSeq : ℕ → Y := Nat.rec ((2 : ℝ) • z) (fun _ w ↦ (step w).1)
  let uSeq : ℕ → X := fun k ↦ (step (wSeq k)).2.1
  let aSeq : ℕ → Y := fun k ↦ (step (wSeq k)).2.2
  have hwSeq_mem : ∀ k : ℕ, wSeq k ∈ Metric.ball (0 : Y) r := by
    intro k; induction k with
    | zero => exact hz2
    | succ k ih => exact (hstep_spec (wSeq k) ih).1
  have huSeq_le : ∀ k : ℕ, ‖uSeq k‖ ≤ M := fun k ↦ (hstep_spec (wSeq k) (hwSeq_mem k)).2.1
  have haSeq_A : ∀ k : ℕ, aSeq k ∈ (A : Set Y) := fun k ↦ (hstep_spec (wSeq k) (hwSeq_mem k)).2.2.1
  have haSeq_le : ∀ k : ℕ, ‖aSeq k‖ ≤ M := fun k ↦ (hstep_spec (wSeq k) (hwSeq_mem k)).2.2.2.1
  let c : ℕ → ℝ := fun k ↦ ((1 : ℝ) / 2) ^ (k + 1)
  have hc_pos : ∀ k : ℕ, 0 < c k := fun k ↦ by dsimp [c]; positivity
  have hc_nn : ∀ k : ℕ, 0 ≤ c k := fun k ↦ (hc_pos k).le
  have hc_sum : Summable c := by
    simpa [c, pow_succ] using (summable_geometric_two.hasSum.mul_right ((1 : ℝ) / 2)).summable
  have hc_tsum : ∑' k : ℕ, c k = 1 := by
    rw [show c = fun k : ℕ ↦ ((1 : ℝ) / 2) ^ k * ((1 : ℝ) / 2) by ext k; dsimp [c]; ring,
      tsum_mul_right, tsum_geometric_two]
    norm_num
  have hsum_cM : Summable fun k : ℕ ↦ c k * M := (hc_sum.hasSum.mul_right M).summable
  have hu_norm_sum : Summable fun k : ℕ ↦ ‖c k • uSeq k‖ := by
    refine Summable.of_norm_bounded hsum_cM fun k ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_of_nonneg (hc_nn k)]
    exact mul_le_mul_of_nonneg_left (huSeq_le k) (hc_nn k)
  have ha_norm_sum : Summable fun k : ℕ ↦ ‖c k • aSeq k‖ := by
    refine Summable.of_norm_bounded hsum_cM fun k ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_of_nonneg (hc_nn k)]
    exact mul_le_mul_of_nonneg_left (haSeq_le k) (hc_nn k)
  have hu_sum : Summable fun k : ℕ ↦ c k • uSeq k := Summable.of_norm hu_norm_sum
  have ha_sum : Summable fun k : ℕ ↦ c k • aSeq k := Summable.of_norm ha_norm_sum
  refine ⟨∑' k : ℕ, c k • uSeq k, ∑' k : ℕ, c k • aSeq k, ?_, ?_, ?_, ?_⟩
  · calc
      ‖∑' k : ℕ, c k • uSeq k‖ ≤ ∑' k : ℕ, ‖c k • uSeq k‖ := norm_tsum_le_tsum_norm hu_norm_sum
      _ ≤ ∑' k : ℕ, c k * M := hu_norm_sum.tsum_le_tsum (fun k ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hc_nn k)]
          exact mul_le_mul_of_nonneg_left (huSeq_le k) (hc_nn k)) hsum_cM
      _ = M := by rw [tsum_mul_right, hc_tsum, one_mul]
  · have hlim_a : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, c k • aSeq k) atTop
        (𝓝 (∑' k : ℕ, c k • aSeq k)) :=
      (hasSum_iff_tendsto_nat_of_summable_norm ha_norm_sum).mp ha_sum.hasSum
    refine hA.mem_of_tendsto (hlim_a.comp (tendsto_add_atTop_nat 1))
      (Eventually.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    induction n with
    | zero => simpa using A.smul_mem (hc_pos 0) (haSeq_A 0)
    | succ n ih =>
        rw [Finset.sum_range_succ]
        exact A.add_mem ih (A.smul_mem (hc_pos (n + 1)) (haSeq_A (n + 1)))
  · calc
      ‖∑' k : ℕ, c k • aSeq k‖ ≤ ∑' k : ℕ, ‖c k • aSeq k‖ := norm_tsum_le_tsum_norm ha_norm_sum
      _ ≤ ∑' k : ℕ, c k * M := ha_norm_sum.tsum_le_tsum (fun k ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hc_nn k)]
          exact mul_le_mul_of_nonneg_left (haSeq_le k) (hc_nn k)) hsum_cM
      _ = M := by rw [tsum_mul_right, hc_tsum, one_mul]
  · have hpartial : ∀ n : ℕ,
        z = (∑ k ∈ Finset.range n, c k) • yBar + L (∑ k ∈ Finset.range n, c k • uSeq k) -
          (∑ k ∈ Finset.range n, c k • aSeq k) + c n • wSeq n := by
      intro n; induction n with
      | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, zero_smul, map_zero, add_zero, sub_self,
            zero_add, c, pow_one, wSeq]
          change z = ((1 : ℝ) / 2) • ((2 : ℝ) • z)
          rw [smul_smul]; norm_num
      | succ n ih =>
          have hrel := (hstep_spec (wSeq n) (hwSeq_mem n)).2.2.2.2
          have hc2 : c n = 2 * c (n + 1) := by dsimp [c]; ring
          have hw_next : c n • wSeq n = c n • yBar + L (c n • uSeq n) -
              c n • aSeq n + c (n + 1) • wSeq (n + 1) := by
            change c n • wSeq n = c n • yBar + L (c n • uSeq n) -
              c n • aSeq n + c (n + 1) • (step (wSeq n)).1
            have hstep_eq :
                c (n + 1) • (step (wSeq n)).1 =
                  c n • wSeq n - c n • (yBar + L (uSeq n) - aSeq n) := by
              rw [hrel, smul_smul, mul_comm, ← hc2, smul_sub]
            rw [hstep_eq, map_smul, smul_sub, smul_add]
            abel
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            add_smul, map_add, ih, hw_next]
          abel
    have ht_yBar : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, c k) • yBar) atTop (𝓝 yBar) := by
      simpa [hc_tsum] using
        ((hasSum_iff_tendsto_nat_of_summable_norm (hc_sum.norm)).mp hc_sum.hasSum).smul_const yBar
    have ht_u : Tendsto (fun n : ℕ ↦ L (∑ k ∈ Finset.range n, c k • uSeq k)) atTop
        (𝓝 (L (∑' k : ℕ, c k • uSeq k))) :=
      L.continuous.continuousAt.tendsto.comp
        ((hasSum_iff_tendsto_nat_of_summable_norm hu_norm_sum).mp hu_sum.hasSum)
    have ht_a : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, c k • aSeq k) atTop
        (𝓝 (∑' k : ℕ, c k • aSeq k)) :=
      (hasSum_iff_tendsto_nat_of_summable_norm ha_norm_sum).mp ha_sum.hasSum
    have ht_rem : Tendsto (fun n : ℕ ↦ c n • wSeq n) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound_lim : Tendsto (fun n : ℕ ↦ c n * r) atTop (𝓝 0) := by
        rw [show (fun n : ℕ ↦ c n * r) = fun n : ℕ ↦ ((1 : ℝ) / 2) ^ n * (((1 : ℝ) / 2) * r) by
          ext n; dsimp [c]; rw [pow_succ]; ring]
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
          (by norm_num : ((1 : ℝ) / 2) < 1)).mul_const (((1 : ℝ) / 2) * r)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbound_lim
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (hc_nn n)]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Metric.mem_ball, dist_zero_right] using hwSeq_mem n : ‖wSeq n‖ < r).le
        (hc_nn n)
    have hlim := ((ht_yBar.add ht_u).sub ht_a).add ht_rem
    rw [add_zero] at hlim
    have hconst : Tendsto (fun n : ℕ ↦
        (∑ k ∈ Finset.range n, c k) • yBar + L (∑ k ∈ Finset.range n, c k • uSeq k) -
          (∑ k ∈ Finset.range n, c k • aSeq k) + c n • wSeq n) atTop (𝓝 z) :=
      tendsto_const_nhds.congr fun n ↦ hpartial n
    exact tendsto_nhds_unique hconst hlim

/-- Banach-Schauder series lifting for closed convex cones: if `Metric.ball (0 : Y) r` lies
in `closure {yBar + L u - a | ‖u‖ ≤ M, a ∈ A, ‖a‖ ≤ M}` with `A` closed, then
`Metric.ball (0 : Y) (r / 2)` is contained in
`{yBar + L u - a | ‖u‖ ≤ M, a ∈ A, ‖a‖ ≤ M}`. -/
private lemma ball_half_subset_robinson_exact
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {L : X →L[ℝ] Y} {A : ConvexCone ℝ Y} (hA : IsClosed (A : Set Y)) {yBar : Y}
    {r M : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0 : Y) r ⊆ closure {z : Y | ∃ (u : X) (a : Y),
      ‖u‖ ≤ M ∧ a ∈ (A : Set Y) ∧ ‖a‖ ≤ M ∧ z = yBar + L u - a}) :
    Metric.ball (0 : Y) (r / 2) ⊆ {z : Y | ∃ (u : X) (a : Y),
      ‖u‖ ≤ M ∧ a ∈ (A : Set Y) ∧ ‖a‖ ≤ M ∧ z = yBar + L u - a} := by
  refine ball_half_subset_robinson_exact_of_approx hA fun w hw ↦ ?_
  obtain ⟨_, ⟨u, a, hu, haA, ha, rfl⟩, hd⟩ :=
    Metric.mem_closure_iff.mp (hball hw) (r / 2) (half_pos hr)
  exact ⟨u, a, hu, haA, ha, hd⟩

/-- **Proposition 3.3**: If `φ : X → Y` between real Banach spaces is
continuously differentiable (`ContDiff ℝ 1 φ`), `A : ConvexCone ℝ Y` is closed,
`xBar ∈ φ ⁻¹' (A : Set Y)`, and the Robinson qualification
`(0 : Y) ∈ interior ({φ xBar} + Set.range (fderiv ℝ φ xBar) - (A : Set Y))` holds, then
`φ ⁻¹' (A : Set Y)` has the Shapiro first-order contact property at `xBar`. -/
theorem hasFirstOrderShapiroContactAt_preimage_of_robinson
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {φ : X → Y} {A : ConvexCone ℝ Y} {xBar : X}
    (hφ : ContDiff ℝ 1 φ) (hA : IsClosed (A : Set Y)) (hxBar : xBar ∈ φ ⁻¹' (A : Set Y))
    (hrob : (0 : Y) ∈ interior ({φ xBar} + Set.range (fderiv ℝ φ xBar) - (A : Set Y))) :
    HasFirstOrderShapiroContactAt (φ ⁻¹' (A : Set Y)) xBar := by
  obtain ⟨r₁, hr₁, M₁, hM₁, hball_cl⟩ :=
    exists_ball_subset_closure_robinson_set (fderiv ℝ φ xBar) hxBar hrob
  have hball_xBar := ball_half_subset_robinson_exact hA hr₁ hball_cl
  have hcont : ContinuousAt φ xBar := hφ.continuous.continuousAt
  have hcont_fd : ContinuousAt (fderiv ℝ φ) xBar :=
    ContDiffAt.continuousAt_fderiv (hφ.contDiffAt) one_ne_zero
  obtain ⟨δ_φ, hδ_φ, Hφ⟩ := Metric.eventually_nhds_iff.mp
    (hcont.preimage_mem_nhds (Metric.ball_mem_nhds (φ xBar) (by positivity : 0 < r₁ / 4)))
  obtain ⟨δ_fd, hδ_fd, Hfd⟩ := Metric.eventually_nhds_iff.mp
    (hcont_fd.preimage_mem_nhds
      (Metric.ball_mem_nhds (fderiv ℝ φ xBar) (by positivity : 0 < r₁ / (8 * M₁))))
  set δ_rob : ℝ := min δ_φ δ_fd
  have hδ_rob : 0 < δ_rob := lt_min hδ_φ hδ_fd
  have hball_u : ∀ u ∈ Metric.ball xBar δ_rob,
      Metric.ball (0 : Y) (r₁ / 8) ⊆ {z : Y | ∃ (v : X) (a : Y),
        ‖v‖ ≤ M₁ ∧ a ∈ (A : Set Y) ∧ ‖a‖ ≤ M₁ ∧ z = φ u + fderiv ℝ φ u v - a} := by
    intro u hu
    have hu_φ : ‖φ u - φ xBar‖ < r₁ / 4 := by
      simpa [dist_eq_norm] using Hφ ((Metric.mem_ball.mp hu).trans_le (min_le_left _ _))
    have hu_fd : ‖fderiv ℝ φ u - fderiv ℝ φ xBar‖ < r₁ / (8 * M₁) := by
      simpa [dist_eq_norm] using Hfd ((Metric.mem_ball.mp hu).trans_le (min_le_right _ _))
    rw [show r₁ / 8 = (r₁ / 4) / 2 by ring]
    refine ball_half_subset_robinson_exact_of_approx hA fun w hw ↦ ?_
    have hw_norm : ‖w‖ < r₁ / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hw'_mem : w + (φ xBar - φ u) ∈ Metric.ball (0 : Y) (r₁ / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      calc
        ‖w + (φ xBar - φ u)‖ ≤ ‖w‖ + ‖φ xBar - φ u‖ := norm_add_le _ _
        _ = ‖w‖ + ‖φ u - φ xBar‖ := by rw [norm_sub_rev]
        _ < r₁ / 4 + r₁ / 4 := add_lt_add hw_norm hu_φ
        _ = r₁ / 2 := by ring
    obtain ⟨v, a, hv_norm, haA, ha_norm, hw'_eq⟩ := hball_xBar hw'_mem
    refine ⟨v, a, hv_norm, haA, ha_norm, ?_⟩
    have hdiff : w - (φ u + fderiv ℝ φ u v - a) = -(fderiv ℝ φ u - fderiv ℝ φ xBar) v := by
      rw [eq_sub_of_add_eq hw'_eq]; simp [sub_eq_add_neg]; abel
    rw [dist_eq_norm, hdiff, norm_neg]
    calc
      ‖(fderiv ℝ φ u - fderiv ℝ φ xBar) v‖ ≤ ‖fderiv ℝ φ u - fderiv ℝ φ xBar‖ * ‖v‖ :=
          (fderiv ℝ φ u - fderiv ℝ φ xBar).le_opNorm v
      _ ≤ ‖fderiv ℝ φ u - fderiv ℝ φ xBar‖ * M₁ :=
          mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)
      _ < (r₁ / (8 * M₁)) * M₁ :=
          mul_lt_mul_of_pos_right hu_fd hM₁
      _ = (r₁ / 4) / 2 := by field_simp [hM₁.ne']; ring
  have hlin_cone : ∀ u ∈ Metric.ball xBar δ_rob ∩ φ ⁻¹' (A : Set Y),
      ∀ (h : X) {a_h : Y}, a_h ∈ (A : Set Y) → ‖h‖ ≤ 1 →
        ‖φ u + fderiv ℝ φ u h - a_h‖ < r₁ / 16 →
          Metric.infDist h {v : X | φ u + fderiv ℝ φ u v ∈ (A : Set Y)} ≤
            (16 * (1 + M₁) / r₁) * ‖φ u + fderiv ℝ φ u h - a_h‖ := by
    intro u hu h a_h ha_hA hh_norm herr
    set y : Y := φ u + fderiv ℝ φ u h - a_h
    by_cases hy0 : y = 0
    · have hh_mem : h ∈ {v : X | φ u + fderiv ℝ φ u v ∈ (A : Set Y)} := by
        rw [mem_ofPred_eq, ← sub_add_cancel (φ u + fderiv ℝ φ u h) a_h]
        change y + a_h ∈ (A : Set Y); rw [hy0, zero_add]; exact ha_hA
      rw [Metric.infDist_zero_of_mem hh_mem]; positivity
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      set c : ℝ := ‖y‖ / (r₁ / 16)
      have hc_pos : 0 < c := by positivity
      have hc_lt : c < 1 := (div_lt_one (by positivity)).mpr herr
      have hc1_pos : 0 < 1 + c := by linarith
      set z : Y := -(c⁻¹ • y)
      have hz_ball : z ∈ Metric.ball (0 : Y) (r₁ / 8) := by
        rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
        calc
          c⁻¹ * ‖y‖ = r₁ / 16 := by dsimp [c]; field_simp [hy_pos.ne', hr₁.ne']
          _ < r₁ / 8 := by linarith
      obtain ⟨v, a, hv_norm, haA, -, hz_eq⟩ := hball_u u hu.1 hz_ball
      set v' : X := (1 + c)⁻¹ • (h + c • v)
      have hv'_mem : v' ∈ {w : X | φ u + fderiv ℝ φ u w ∈ (A : Set Y)} := by
        rw [mem_ofPred_eq]
        have hyz0 : y + c • z = 0 := by
          dsimp [z]; rw [smul_neg, ← sub_eq_add_neg, sub_eq_zero, smul_smul,
            mul_inv_cancel₀ hc_pos.ne', one_smul]
        have hyz : (φ u + fderiv ℝ φ u h - a_h) + c • (φ u + fderiv ℝ φ u v - a) = 0 := by
          simpa only [y, hz_eq] using hyz0
        have hsum_eq : (1 + c) • (φ u + fderiv ℝ φ u v') = a_h + c • a := by
          dsimp [v']
          rw [smul_add, map_smul, smul_inv_smul₀ hc1_pos.ne', map_add, map_smul]
          have h_id : (1 + c) • φ u + (fderiv ℝ φ u h + c • fderiv ℝ φ u v) -
              (a_h + c • a) = 0 := by
            calc
              (1 + c) • φ u + (fderiv ℝ φ u h + c • fderiv ℝ φ u v) - (a_h + c • a)
                = (φ u + fderiv ℝ φ u h - a_h) + c • (φ u + fderiv ℝ φ u v - a) := by
                    rw [add_smul, one_smul, smul_sub, smul_add]; abel
              _ = 0 := hyz
          exact sub_eq_zero.mp h_id
        have hpre : φ u + fderiv ℝ φ u v' = (1 + c)⁻¹ • a_h + (c * (1 + c)⁻¹) • a := by
          calc
            φ u + fderiv ℝ φ u v'
              = (1 + c)⁻¹ • ((1 + c) • (φ u + fderiv ℝ φ u v')) :=
                  (inv_smul_smul₀ hc1_pos.ne' _).symm
            _ = (1 + c)⁻¹ • (a_h + c • a) := by rw [hsum_eq]
            _ = (1 + c)⁻¹ • a_h + (c * (1 + c)⁻¹) • a := by rw [smul_add, smul_smul, mul_comm]
        rw [hpre]
        exact A.add_mem (A.smul_mem (inv_pos.mpr hc1_pos) ha_hA)
          (A.smul_mem (mul_pos hc_pos (inv_pos.mpr hc1_pos)) haA)
      have h_sub_v' : h - v' = (c * (1 + c)⁻¹) • (h - v) := by
        calc
          h - v' = (1 + c)⁻¹ • ((1 + c) • (h - v')) := (inv_smul_smul₀ hc1_pos.ne' _).symm
          _ = (1 + c)⁻¹ • (c • (h - v)) := by
              congr 1; dsimp [v']
              rw [smul_sub, smul_inv_smul₀ hc1_pos.ne', add_smul, one_smul, smul_sub]; abel
          _ = (c * (1 + c)⁻¹) • (h - v) := by rw [smul_smul, mul_comm]
      have hinv_le_one : (1 + c)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith)
      calc
        Metric.infDist h {w : X | φ u + fderiv ℝ φ u w ∈ (A : Set Y)} ≤ dist h v' :=
            Metric.infDist_le_dist_of_mem hv'_mem
        _ = (c * (1 + c)⁻¹) * ‖h - v‖ := by
            rw [dist_eq_norm, h_sub_v', norm_smul,
              Real.norm_of_nonneg (mul_nonneg hc_pos.le (inv_nonneg.mpr hc1_pos.le))]
        _ ≤ c * (1 + M₁) := by
            refine mul_le_mul (mul_le_of_le_one_right hc_pos.le hinv_le_one) ?_
              (norm_nonneg _) hc_pos.le
            exact (norm_sub_le h v).trans (add_le_add hh_norm hv_norm)
        _ = (16 * (1 + M₁) / r₁) * ‖y‖ := by dsimp [c]; field_simp [hr₁.ne']
  obtain ⟨κ, hκ, δ₁, hδ₁, Hrob_err⟩ :=
    exists_ball_infDist_preimage_cone_le_of_robinson hφ hA hxBar hrob
  have hlin_sub_tan : ∀ u ∈ Metric.ball xBar (min δ_rob (δ₁ / 2)) ∩ φ ⁻¹' (A : Set Y),
      {v : X | φ u + fderiv ℝ φ u v ∈ (A : Set Y)} ⊆ posTangentConeAt (φ ⁻¹' (A : Set Y)) u := by
    intro u hu v hv
    rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * (‖v‖ + 1) / δ₁)
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + (K₀ : ℝ) + 2)
    have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ by dsimp [t]; positivity
    have ht_lt_one : ∀ k : ℕ, t k < 1 := fun k ↦ by
      dsimp [t]; rw [div_lt_one (by positivity)]
      linarith [show (0 : ℝ) ≤ (k : ℝ) + (K₀ : ℝ) by positivity]
    have ht_ball : ∀ k : ℕ, u + t k • v ∈ Metric.ball xBar δ₁ := fun k ↦ by
      rw [Metric.mem_ball]
      have h1 : dist (u + t k • v) u < δ₁ / 2 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos k).le]
        have h2 : t k < δ₁ / (2 * (‖v‖ + 1)) := by
          dsimp [t]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have := (div_lt_iff₀ hδ₁).mp hK₀
          nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
        calc
          t k * ‖v‖ ≤ t k * (‖v‖ + 1) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (ht_pos k).le
          _ < (δ₁ / (2 * (‖v‖ + 1))) * (‖v‖ + 1) := mul_lt_mul_of_pos_right h2 (by positivity)
          _ = δ₁ / 2 := by field_simp [show (‖v‖ + 1) ≠ 0 by positivity]
      calc
        dist (u + t k • v) xBar ≤ dist (u + t k • v) u + dist u xBar := dist_triangle _ _ _
        _ < δ₁ / 2 + δ₁ / 2 := add_lt_add h1 ((Metric.mem_ball.mp hu.1).trans_le (min_le_right _ _))
        _ = δ₁ := add_halves δ₁
    have hlin_mem : ∀ k : ℕ, φ u + t k • fderiv ℝ φ u v ∈ (A : Set Y) := fun k ↦ by
      have hconv : (1 - t k) • φ u + t k • (φ u + fderiv ℝ φ u v) ∈ (A : Set Y) :=
        A.convex hu.2 hv (sub_nonneg.mpr (ht_lt_one k).le) (ht_pos k).le (sub_add_cancel 1 (t k))
      rwa [show (1 - t k) • φ u + t k • (φ u + fderiv ℝ φ u v) = φ u + t k • fderiv ℝ φ u v by
        rw [sub_smul, one_smul, smul_add]; abel] at hconv
    have hex_z : ∀ k : ℕ, ∃ z ∈ φ ⁻¹' (A : Set Y),
        dist (u + t k • v) z <
          κ * ‖φ (u + t k • v) - φ u - fderiv ℝ φ u (t k • v)‖ + (t k) ^ 2 := fun k ↦ by
      have hinf : Metric.infDist (u + t k • v) (φ ⁻¹' (A : Set Y)) ≤
          κ * ‖φ (u + t k • v) - φ u - fderiv ℝ φ u (t k • v)‖ := by
        calc
          Metric.infDist (u + t k • v) (φ ⁻¹' (A : Set Y))
            ≤ κ * Metric.infDist (φ (u + t k • v)) (A : Set Y) := Hrob_err (u + t k • v) (ht_ball k)
          _ ≤ κ * dist (φ (u + t k • v)) (φ u + t k • fderiv ℝ φ u v) :=
              mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem (hlin_mem k)) hκ.le
          _ = κ * ‖φ (u + t k • v) - φ u - fderiv ℝ φ u (t k • v)‖ := by
              rw [dist_eq_norm, map_smul, sub_sub]
      exact (Metric.infDist_lt_iff ⟨xBar, hxBar⟩).mp
        (hinf.trans_lt (lt_add_of_pos_right _ (sq_pos_of_pos (ht_pos k))))
    choose z hz_mem hz_dist using hex_z
    let vSeq : ℕ → X := fun k ↦ (t k)⁻¹ • (z k - u)
    have ht_lim : Tendsto t atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat (K₀ + 1)) |>.congr
        fun k ↦ by dsimp [t]; push_cast; ring
    refine ⟨t, vSeq, ht_pos, ht_lim, ?_, fun k ↦ ?_⟩
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have hdiff_u : DifferentiableAt ℝ φ u :=
        ContDiffAt.differentiableAt (hφ.contDiffAt) one_ne_zero
      have hrem0 : Tendsto (fun k : ℕ ↦
          (t k)⁻¹ * ‖φ (u + t k • v) - φ u - fderiv ℝ φ u (t k • v)‖) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        set η : ℝ := ε / (2 * (‖v‖ + 1))
        have hη : 0 < η := by positivity
        have hb := hdiff_u.hasFDerivAt.isLittleO.bound hη
        have hshift : Tendsto (fun k ↦ u + t k • v) atTop (𝓝 u) := by
          simpa using tendsto_const_nhds.add (ht_lim.smul_const v)
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hshift.eventually hb)
        refine ⟨N, fun k hk ↦ ?_⟩
        have h1k := hN k hk
        simp only [add_sub_cancel_left] at h1k
        rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
        calc
          (t k)⁻¹ * ‖φ (u + t k • v) - φ u - fderiv ℝ φ u (t k • v)‖
            ≤ (t k)⁻¹ * (η * ‖t k • v‖) :=
              mul_le_mul_of_nonneg_left h1k (inv_nonneg.mpr (ht_pos k).le)
          _ = η * ‖v‖ := by
              rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le]; field_simp [(ht_pos k).ne']
          _ < η * (‖v‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one ‖v‖) hη
          _ = ε / 2 := by dsimp [η]; field_simp
          _ < ε := half_lt_self hε
      have hsum_lim : Tendsto (fun k : ℕ ↦
          κ * ((t k)⁻¹ * ‖φ (u + t k • v) - φ u - fderiv ℝ φ u (t k • v)‖) + t k)
          atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using (hrem0.const_mul κ).add ht_lim
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_lim
      have hv_diff : vSeq k - v = (t k)⁻¹ • (z k - (u + t k • v)) := by
        dsimp [vSeq]; rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ (ht_pos k).ne',
          sub_add_eq_sub_sub]
      rw [hv_diff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)]
      calc
        (t k)⁻¹ * ‖z k - (u + t k • v)‖
          ≤ (t k)⁻¹ * (κ * ‖φ (u + t k • v) - φ u - fderiv ℝ φ u (t k • v)‖ + (t k) ^ 2) := by
              gcongr; rw [norm_sub_rev, ← dist_eq_norm]; exact (hz_dist k).le
        _ = κ * ((t k)⁻¹ * ‖φ (u + t k • v) - φ u - fderiv ℝ φ u (t k • v)‖) + t k := by
              field_simp [(ht_pos k).ne']
    · dsimp [vSeq]; rw [smul_inv_smul₀ (ht_pos k).ne', add_sub_cancel]; exact hz_mem k
  rw [hasFirstOrderShapiroContactAt_iff]
  refine ⟨hA.preimage hφ.continuous, hxBar, fun ε hε ↦ ?_⟩
  set η : ℝ := min ((ε * r₁) / (16 * (1 + M₁))) (r₁ / 32)
  have hη : 0 < η := by positivity
  obtain ⟨δ_fd2, hδ_fd2, Hfd2⟩ := Metric.eventually_nhds_iff.mp
    (hcont_fd.preimage_mem_nhds (Metric.ball_mem_nhds (fderiv ℝ φ xBar) (half_pos hη)))
  set δ : ℝ := min δ_rob (min (δ₁ / 2) (min δ_fd2 (1 / 2)))
  have hδ : 0 < δ :=
    lt_min hδ_rob (lt_min (half_pos hδ₁) (lt_min hδ_fd2 (by norm_num)))
  refine ⟨δ, hδ, fun x hx u hu ↦ ?_⟩
  have hx_b : dist x xBar < δ := Metric.mem_ball.mp hx.2
  have hu_b : dist u xBar < δ := Metric.mem_ball.mp hu.2
  have hu_rob : u ∈ Metric.ball xBar δ_rob ∩ φ ⁻¹' (A : Set Y) :=
    ⟨Metric.mem_ball.mpr (hu_b.trans_le (min_le_left _ _)), hu.1⟩
  have hu_tan : u ∈ Metric.ball xBar (min δ_rob (δ₁ / 2)) ∩ φ ⁻¹' (A : Set Y) :=
    ⟨Metric.mem_ball.mpr (hu_b.trans_le (le_min (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_left _ _)))), hu.1⟩
  have hz_fd2 : ∀ z ∈ Metric.ball xBar δ, ‖fderiv ℝ φ z - fderiv ℝ φ xBar‖ ≤ η / 2 := by
    intro z hz
    have h1 := Metric.mem_ball.mp (Hfd2 ((Metric.mem_ball.mp hz).trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
    rw [dist_eq_norm] at h1; exact h1.le
  have hu_fd2 : ‖fderiv ℝ φ u - fderiv ℝ φ xBar‖ ≤ η / 2 := hz_fd2 u hu.2
  have hxu_norm_lt_one : ‖x - u‖ < 1 := by
    calc
      ‖x - u‖ = dist x u := (dist_eq_norm x u).symm
      _ ≤ dist x xBar + dist xBar u := dist_triangle _ _ _
      _ = dist x xBar + dist u xBar := by rw [dist_comm xBar u]
      _ < δ + δ := add_lt_add hx_b hu_b
      _ ≤ 1 / 2 + 1 / 2 := add_le_add
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      _ = 1 := add_halves 1
  have hmv : ‖φ x - φ u - fderiv ℝ φ xBar (x - u)‖ ≤ (η / 2) * ‖x - u‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z _ ↦ (hφ.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz ↦ hz_fd2 z hz) (convex_ball xBar δ) hu.2 hx.2
  have htaylor : ‖φ u + fderiv ℝ φ u (x - u) - φ x‖ ≤ η * ‖x - u‖ := by
    calc
      ‖φ u + fderiv ℝ φ u (x - u) - φ x‖
        = ‖-(φ x - φ u - fderiv ℝ φ xBar (x - u)) +
            (fderiv ℝ φ u - fderiv ℝ φ xBar) (x - u)‖ := by
          congr 1; simp [sub_eq_add_neg]; abel
      _ ≤ ‖-(φ x - φ u - fderiv ℝ φ xBar (x - u))‖ +
            ‖(fderiv ℝ φ u - fderiv ℝ φ xBar) (x - u)‖ := norm_add_le _ _
      _ ≤ (η / 2) * ‖x - u‖ + ‖fderiv ℝ φ u - fderiv ℝ φ xBar‖ * ‖x - u‖ := by
          rw [norm_neg]
          exact add_le_add hmv ((fderiv ℝ φ u - fderiv ℝ φ xBar).le_opNorm _)
      _ ≤ (η / 2) * ‖x - u‖ + (η / 2) * ‖x - u‖ := by gcongr
      _ = η * ‖x - u‖ := by ring
  have herr_lt : ‖φ u + fderiv ℝ φ u (x - u) - φ x‖ < r₁ / 16 := by
    calc
      ‖φ u + fderiv ℝ φ u (x - u) - φ x‖ ≤ η * ‖x - u‖ := htaylor
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left hxu_norm_lt_one.le hη.le
      _ ≤ r₁ / 32 := by linarith [min_le_right ((ε * r₁) / (16 * (1 + M₁))) (r₁ / 32)]
      _ < r₁ / 16 := by linarith
  have hcone_ne : ({v : X | φ u + fderiv ℝ φ u v ∈ (A : Set Y)}).Nonempty :=
    ⟨0, by simpa using hu.1⟩
  calc
    Metric.infDist (x - u) (posTangentConeAt (φ ⁻¹' (A : Set Y)) u)
      ≤ Metric.infDist (x - u) {v : X | φ u + fderiv ℝ φ u v ∈ (A : Set Y)} :=
        Metric.infDist_le_infDist_of_subset (hlin_sub_tan u hu_tan) hcone_ne
    _ ≤ (16 * (1 + M₁) / r₁) * ‖φ u + fderiv ℝ φ u (x - u) - φ x‖ :=
        hlin_cone u hu_rob (x - u) hx.1 hxu_norm_lt_one.le herr_lt
    _ ≤ (16 * (1 + M₁) / r₁) * (η * ‖x - u‖) := mul_le_mul_of_nonneg_left htaylor (by positivity)
    _ ≤ (16 * (1 + M₁) / r₁) * (((ε * r₁) / (16 * (1 + M₁))) * ‖x - u‖) := by
        gcongr; exact min_le_left _ _
    _ = ε * ‖x - u‖ := by field_simp [hr₁.ne', show 1 + M₁ ≠ 0 by positivity]

end SmoothPreimageShapiro

end Papers.arxiv_2210_00307
