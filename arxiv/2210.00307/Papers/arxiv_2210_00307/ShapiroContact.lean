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

public import Papers.arxiv_2210_00307.MetricRegularity

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Epigraphical Shapiro Contact and Preimage Bouligand Tangent Cones

This module formalizes Proposition 3.2 and Lemma 3.2 of Section 3 from Wei, Théra, and Yao,
*Primal Characterizations of Error Bounds for Composite-convex Inequalities* (`arXiv:2210.00307v1`),
under standard Lean axioms. (Propositions 3.3 and 3.4 on smooth preimage preservation appear in
`Papers.arxiv_2210_00307.SmoothPreimageShapiro`.)

## Main declarations

- **Epigraphical Shapiro graph-approximation and Hadamard characterizations**:
  `HasEpiShapiroGraphApproxAt`, `hasEpiShapiroGraphApproxAt_def`, `hasEpiShapiroGraphApproxAt_iff`,
  `HasHadamardShapiroUpperAt`, `hasHadamardShapiroUpperAt_def`, `hasHadamardShapiroUpperAt_iff`,
  `hasEpiShapiroGraphApproxAt_of_hasEpiShapiroContactAt`,
  `hasEpiShapiroGraphApproxAt_of_hasHadamardShapiroUpperAt`,
  `hasEpiShapiroContactAt_iff_hasEpiShapiroGraphApproxAt_of_continuousOn`.
- **Preimage Bouligand tangent cone representation and pointwise-differentiability counterexample**:
  `exists_counterexample_posTangentConeAt_preimage_pointwise_diff`,
  `posTangentConeAt_preimage_eq_of_isMetricallyRegularSingleAt`,
  `eventually_posTangentConeAt_preimage_eq`.

## Source correspondence

- Proposition 3.2 (`\label{proposition:pro2}`, equations `\label{2-03}` and `\label{2-04}`):
  `HasEpiShapiroGraphApproxAt`, `HasHadamardShapiroUpperAt`,
  `hasEpiShapiroGraphApproxAt_of_hasEpiShapiroContactAt`,
  `hasEpiShapiroGraphApproxAt_of_hasHadamardShapiroUpperAt`,
  `hasEpiShapiroContactAt_iff_hasEpiShapiroGraphApproxAt_of_continuousOn`.
- Lemma 3.2 (`\label{lemma:lem0}`, equation `\label{4.a}`):
  `exists_counterexample_posTangentConeAt_preimage_pointwise_diff`,
  `posTangentConeAt_preimage_eq_of_isMetricallyRegularSingleAt`,
  `eventually_posTangentConeAt_preimage_eq`.

## Formalization Notes

- **Lemma 3.2 neighborhood differentiability hypothesis**: In
  `arXiv:2210.00307v1`, Lemma 3.2 assumes that $\varphi : \mathbb{X} \to \mathbb{Y}$ is Fréchet
  differentiable at $\bar{x}$ and metrically regular around $\bar{x}$, and concludes that
  $\mathbf{T}^{\mathbf{B}}(\varphi^{-1}(A), x) = \nabla\varphi(x)^{-1}(\mathbf{T}^{\mathbf{B}}(A,
  \varphi(x)))$ for all $x \in \mathbf{B}(\bar{x}, \delta) \cap \varphi^{-1}(A)$. The proof
  (lines 733 and 744) invokes Fréchet differentiability of $\varphi$ at $x$ across the
  neighborhood. On $\mathbb{R} \times \mathbb{R}$,
  `exists_counterexample_posTangentConeAt_preimage_pointwise_diff` constructs a globally
  bi-Lipschitz shear $\varphi$ around $\bar{x} = (0, 0)$ that is Fréchet differentiable at
  $\bar{x}$ and metrically regular at $\bar{x}$, together with a closed half-space $A$, such that
  every ball around $\bar{x}$ contains points $x \in \varphi^{-1}(A)$ where
  $\mathbf{T}^{\mathbf{B}}(\varphi^{-1}(A), x)$ is non-convex and hence unequal to
  $L^{-1}(\mathbf{T}^{\mathbf{B}}(A, \varphi(x)))$ for every continuous linear map $L$. Adding
  neighborhood Fréchet differentiability (`∀ᶠ x in 𝓝 xBar, DifferentiableAt ℝ φ x`, which holds
  automatically wherever Lemma 3.2 is applied to $C^1$ mappings in Proposition 3.4) yields the
  repaired statement `eventually_posTangentConeAt_preimage_eq`.
-/

@[expose] public section

open Filter Function Metric Set
open scoped Topology Pointwise ENNReal NNReal

namespace Papers.arxiv_2210_00307

/-! ### Epigraphical Shapiro Graph-Approximation and Hadamard Characterizations -/

section EpigraphicalShapiro

/-- Graph-point tangent-cone approximation property of $\varphi : X \to \overline{\mathbb{R}}$ at
$\bar{x}$: for every $\varepsilon > 0$ there exists $\delta > 0$ such that
$\mathrm{infDist}((x - u, \varphi(x) - \varphi(u)), T^B(\mathrm{epi}(\varphi), (u, \varphi(u))))
\le \varepsilon (\|x - u\| + |\varphi(x) - \varphi(u)|)$ for all
$x, u \in \mathbf{B}_\varphi(\bar{x}, \delta)$. -/
def HasEpiShapiroGraphApproxAt {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : X → EReal) (xBar : X) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ x ∈ epigraphBall φ xBar δ, ∀ u ∈ epigraphBall φ xBar δ,
      Metric.infDist (x - u, (φ x).toReal - (φ u).toReal)
        (posTangentConeAt (realEpigraph φ) (u, (φ u).toReal)) ≤
        ε * (‖x - u‖ + |(φ x).toReal - (φ u).toReal|)

/-- Definitional unfolding of `HasEpiShapiroGraphApproxAt`. -/
theorem hasEpiShapiroGraphApproxAt_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : X → EReal) (xBar : X) :
    HasEpiShapiroGraphApproxAt φ xBar =
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ epigraphBall φ xBar δ, ∀ u ∈ epigraphBall φ xBar δ,
          Metric.infDist (x - u, (φ x).toReal - (φ u).toReal)
            (posTangentConeAt (realEpigraph φ) (u, (φ u).toReal)) ≤
            ε * (‖x - u‖ + |(φ x).toReal - (φ u).toReal|)) := rfl

@[simp, grind =]
theorem hasEpiShapiroGraphApproxAt_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → EReal} {xBar : X} :
    HasEpiShapiroGraphApproxAt φ xBar ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ epigraphBall φ xBar δ, ∀ u ∈ epigraphBall φ xBar δ,
          Metric.infDist (x - u, (φ x).toReal - (φ u).toReal)
            (posTangentConeAt (realEpigraph φ) (u, (φ u).toReal)) ≤
            ε * (‖x - u‖ + |(φ x).toReal - (φ u).toReal|) := Iff.rfl

/-- Lower Hadamard directional-derivative Shapiro upper-estimate property of
$\varphi : X \to \overline{\mathbb{R}}$ at $\bar{x}$: for every $\varepsilon > 0$ there exists
$\delta > 0$ such that
$\varphi'_H(u; x - u) \le \varphi(x) - \varphi(u) + \varepsilon(\|x - u\| + |\varphi(x) -
\varphi(u)|)$ for all $x, u \in \mathbf{B}_\varphi(\bar{x}, \delta)$. -/
def HasHadamardShapiroUpperAt {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : X → EReal) (xBar : X) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ x ∈ epigraphBall φ xBar δ, ∀ u ∈ epigraphBall φ xBar δ,
      hadamardLowerDeriv φ u (x - u) ≤
        (((φ x).toReal - (φ u).toReal +
          ε * (‖x - u‖ + |(φ x).toReal - (φ u).toReal|) : ℝ) : EReal)

/-- Definitional unfolding of `HasHadamardShapiroUpperAt`. -/
theorem hasHadamardShapiroUpperAt_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : X → EReal) (xBar : X) :
    HasHadamardShapiroUpperAt φ xBar =
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ epigraphBall φ xBar δ, ∀ u ∈ epigraphBall φ xBar δ,
          hadamardLowerDeriv φ u (x - u) ≤
            (((φ x).toReal - (φ u).toReal +
              ε * (‖x - u‖ + |(φ x).toReal - (φ u).toReal|) : ℝ) : EReal)) := rfl

@[simp, grind =]
theorem hasHadamardShapiroUpperAt_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → EReal} {xBar : X} :
    HasHadamardShapiroUpperAt φ xBar ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ epigraphBall φ xBar δ, ∀ u ∈ epigraphBall φ xBar δ,
          hadamardLowerDeriv φ u (x - u) ≤
            (((φ x).toReal - (φ u).toReal +
              ε * (‖x - u‖ + |(φ x).toReal - (φ u).toReal|) : ℝ) : EReal) := Iff.rfl

/-- If `φ` has the epigraphical Shapiro first-order contact property at `xBar`, then `φ` satisfies
the graph-point tangent-cone approximation property `HasEpiShapiroGraphApproxAt φ xBar`. -/
theorem hasEpiShapiroGraphApproxAt_of_hasEpiShapiroContactAt
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → EReal} {xBar : X} (h : HasEpiShapiroContactAt φ xBar) :
    HasEpiShapiroGraphApproxAt φ xBar := by
  obtain ⟨hprop, -, hsh⟩ := hasEpiShapiroContactAt_iff.mp h
  obtain ⟨-, -, H⟩ := hasFirstOrderShapiroContactAt_iff.mp hsh
  rw [hasEpiShapiroGraphApproxAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := H ε hε
  refine ⟨δ, hδ, fun x hx u hu ↦ ?_⟩
  rw [mem_epigraphBall_iff] at hx hu
  have hx_mem : (x, (φ x).toReal) ∈ realEpigraph φ ∩ Metric.ball (xBar, (φ xBar).toReal) δ := by
    refine ⟨?_, ?_⟩
    · rw [mem_realEpigraph_iff, EReal.coe_toReal hx.2.1.ne (hprop.ne_bot x)]
    · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.mem_ball.mp hx.1, by simpa [Real.dist_eq] using hx.2.2⟩
  have hu_mem : (u, (φ u).toReal) ∈ realEpigraph φ ∩ Metric.ball (xBar, (φ xBar).toReal) δ := by
    refine ⟨?_, ?_⟩
    · rw [mem_realEpigraph_iff, EReal.coe_toReal hu.2.1.ne (hprop.ne_bot u)]
    · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.mem_ball.mp hu.1, by simpa [Real.dist_eq] using hu.2.2⟩
  have hle := hball (x, (φ x).toReal) hx_mem (u, (φ u).toReal) hu_mem
  have hprod_norm :
      ‖(x, (φ x).toReal) - (u, (φ u).toReal)‖ ≤
        ‖x - u‖ + |(φ x).toReal - (φ u).toReal| := by
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  exact hle.trans (mul_le_mul_of_nonneg_left hprod_norm hε.le)

/-- If a proper potential `φ` satisfies the lower Hadamard directional-derivative upper estimate
`HasHadamardShapiroUpperAt φ xBar`, then `φ` satisfies `HasEpiShapiroGraphApproxAt φ xBar`. -/
theorem hasEpiShapiroGraphApproxAt_of_hasHadamardShapiroUpperAt
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → EReal} {xBar : X} (hprop : VariationalAnalysis.IsProperPotential φ)
    (h : HasHadamardShapiroUpperAt φ xBar) :
    HasEpiShapiroGraphApproxAt φ xBar := by
  rw [hasEpiShapiroGraphApproxAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hasHadamardShapiroUpperAt_iff.mp h ε hε
  refine ⟨δ, hδ, fun x hx u hu ↦ ?_⟩
  have hu_dom : u ∈ effDom φ := (mem_epigraphBall_iff.mp hu).2.1
  set r : ℝ := ε * (‖x - u‖ + |(φ x).toReal - (φ u).toReal|)
  have hr_nn : 0 ≤ r := by positivity
  set β : ℝ := (φ x).toReal - (φ u).toReal + r
  have hmem : (x - u, β) ∈ posTangentConeAt (realEpigraph φ) (u, (φ u).toReal) := by
    rw [posTangentConeAt_realEpigraph_eq_epigraph_hadamardLowerDeriv hprop.ne_bot hu_dom]
    exact H x hx u hu
  calc
    Metric.infDist (x - u, (φ x).toReal - (φ u).toReal)
        (posTangentConeAt (realEpigraph φ) (u, (φ u).toReal))
      ≤ dist (x - u, (φ x).toReal - (φ u).toReal) (x - u, β) :=
        Metric.infDist_le_dist_of_mem hmem
    _ = r := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq]
        have hsub : (φ x).toReal - (φ u).toReal - β = -r := by dsimp [β]; ring
        rw [hsub, abs_neg, abs_of_nonneg hr_nn, max_eq_right hr_nn]

/-- For a proper lower semicontinuous function `φ : X → EReal` with `xBar ∈ effDom φ` that is
continuous on a ball around `xBar`, `HasEpiShapiroContactAt φ xBar` is equivalent to
`HasEpiShapiroGraphApproxAt φ xBar`. -/
theorem hasEpiShapiroContactAt_iff_hasEpiShapiroGraphApproxAt_of_continuousOn
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → EReal} {xBar : X}
    (hprop : VariationalAnalysis.IsProperPotential φ)
    (hxBar : xBar ∈ effDom φ)
    (hlsc : LowerSemicontinuous φ)
    (hcont : ∃ r > (0 : ℝ), ContinuousOn φ (Metric.ball xBar r)) :
    HasEpiShapiroContactAt φ xBar ↔ HasEpiShapiroGraphApproxAt φ xBar := by
  refine ⟨hasEpiShapiroGraphApproxAt_of_hasEpiShapiroContactAt, fun happrox ↦ ?_⟩
  obtain ⟨r, hr, hcont_on⟩ := hcont
  have hepi_cl : IsClosed (realEpigraph φ) := isClosed_realEpigraph_of_lowerSemicontinuous hlsc
  have hxBar_coe : ((φ xBar).toReal : EReal) = φ xBar :=
    EReal.coe_toReal hxBar.ne (hprop.ne_bot xBar)
  have hxBar_epi : (xBar, (φ xBar).toReal) ∈ realEpigraph φ := by
    rw [mem_realEpigraph_iff, hxBar_coe]
  rw [hasEpiShapiroContactAt_iff, hasFirstOrderShapiroContactAt_iff]
  refine ⟨hprop, hxBar, hepi_cl, hxBar_epi, fun ε hε ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, H₀⟩ := hasEpiShapiroGraphApproxAt_iff.mp happrox (ε / 2) (half_pos hε)
  let I : Set EReal :=
    Set.Ioo (((φ xBar).toReal - δ₀ : ℝ) : EReal) (((φ xBar).toReal + δ₀ : ℝ) : EReal)
  have hxBar_I : φ xBar ∈ I := by
    rw [← hxBar_coe]
    exact ⟨EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  have hcont_xBar : ContinuousAt φ xBar :=
    hcont_on.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  obtain ⟨r₁, hr₁, hball_I⟩ :=
    Metric.mem_nhds_iff.mp (hcont_xBar.preimage_mem_nhds (isOpen_Ioo.mem_nhds hxBar_I))
  set δ : ℝ := min r (min r₁ δ₀)
  have hδ : 0 < δ := lt_min hr (lt_min hr₁ hδ₀)
  have hz_props : ∀ z ∈ Metric.ball xBar δ,
      z ∈ epigraphBall φ xBar δ₀ ∧ ((φ z).toReal : EReal) = φ z ∧
      ContinuousAt (fun w ↦ (φ w).toReal) z := by
    intro z hz
    have hzr : z ∈ Metric.ball xBar r :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _))
    have hzr₁ : z ∈ Metric.ball xBar r₁ :=
      Metric.mem_ball.mpr
        ((Metric.mem_ball.mp hz).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hzδ₀ : z ∈ Metric.ball xBar δ₀ :=
      Metric.mem_ball.mpr
        ((Metric.mem_ball.mp hz).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨hlo, hhi⟩ := hball_I hzr₁
    have hz_dom : z ∈ effDom φ := mem_effDom_iff.mpr (hhi.trans (EReal.coe_lt_top _))
    have hz_coe : ((φ z).toReal : EReal) = φ z := EReal.coe_toReal hz_dom.ne (hprop.ne_bot z)
    have hlo' : (φ xBar).toReal - δ₀ < (φ z).toReal :=
      EReal.coe_lt_coe_iff.mp (by rwa [hz_coe])
    have hhi' : (φ z).toReal < (φ xBar).toReal + δ₀ :=
      EReal.coe_lt_coe_iff.mp (by rwa [hz_coe])
    have habs : |(φ z).toReal - (φ xBar).toReal| < δ₀ :=
      abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have hcz : ContinuousAt φ z := hcont_on.continuousAt (Metric.isOpen_ball.mem_nhds hzr)
    have htoR : ContinuousAt (fun w ↦ (φ w).toReal) z :=
      (EReal.tendsto_toReal hz_dom.ne (hprop.ne_bot z)).comp hcz
    exact ⟨mem_epigraphBall_iff.mpr ⟨hzδ₀, hz_dom, habs⟩, hz_coe, htoR⟩
  refine ⟨δ, hδ, fun ⟨x, α⟩ hx_prod ⟨u, β⟩ hu_prod ↦ ?_⟩
  have hx_ball : x ∈ Metric.ball xBar δ :=
    Metric.mem_ball.mpr ((le_max_left _ _).trans_lt (Metric.mem_ball.mp hx_prod.2))
  have hu_ball : u ∈ Metric.ball xBar δ :=
    Metric.mem_ball.mpr ((le_max_left _ _).trans_lt (Metric.mem_ball.mp hu_prod.2))
  obtain ⟨hx_epib, hx_coe, -⟩ := hz_props x hx_ball
  obtain ⟨hu_epib, hu_coe, hu_cont⟩ := hz_props u hu_ball
  have hx_le : (φ x).toReal ≤ α := by
    have := mem_realEpigraph_iff.mp hx_prod.1
    rwa [← hx_coe, EReal.coe_le_coe_iff] at this
  have hu_le : (φ u).toReal ≤ β := by
    have := mem_realEpigraph_iff.mp hu_prod.1
    rwa [← hu_coe, EReal.coe_le_coe_iff] at this
  rcases lt_or_eq_of_le hu_le with hu_lt | rfl
  · have hopen_sub : realEpigraph φ ∈ 𝓝 (u, β) := by
      have h1 : Metric.ball xBar δ ×ˢ (Set.univ : Set ℝ) ∈ 𝓝 (u, β) :=
        prod_mem_nhds (Metric.isOpen_ball.mem_nhds hu_ball) univ_mem
      have hcont_fst : ContinuousAt (fun p : X × ℝ ↦ (φ p.1).toReal) (u, β) :=
        hu_cont.comp (f := Prod.fst) (x := (u, β)) continuous_fst.continuousAt
      have hcont_diff : ContinuousAt (fun p : X × ℝ ↦ (φ p.1).toReal - p.2) (u, β) :=
        hcont_fst.sub continuous_snd.continuousAt
      have h2 : (fun p : X × ℝ ↦ (φ p.1).toReal - p.2) ⁻¹' Set.Iio 0 ∈ 𝓝 (u, β) :=
        hcont_diff.preimage_mem_nhds (Iio_mem_nhds (sub_neg.mpr hu_lt))
      filter_upwards [h1, h2] with ⟨w, γ⟩ ⟨hw_b, _⟩ hw_lt
      rw [mem_realEpigraph_iff, ← (hz_props w hw_b).2.1, EReal.coe_le_coe_iff]
      exact (sub_neg.mp hw_lt).le
    have hu_int : (u, β) ∈ interior (realEpigraph φ) := mem_interior_iff_mem_nhds.mpr hopen_sub
    rw [posTangentConeAt_of_mem_interior hu_int, Metric.infDist_zero_of_mem (mem_univ _)]
    exact mul_nonneg hε.le (norm_nonneg _)
  · set Q : X × ℝ := (u, (φ u).toReal)
    set P' : X × ℝ := (x, α)
    by_cases hseg : ∀ s ∈ Set.Ioc (0 : ℝ) 1, Q + s • (P' - Q) ∈ realEpigraph φ
    · have hmem_cone : P' - Q ∈ posTangentConeAt (realEpigraph φ) Q := by
        refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
          (ξ := fun s : ℝ ↦ Q + s • (P' - Q)) ?_ ?_
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
          exact hseg s ⟨hs.1, hs.2.le⟩
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
          rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      rw [Metric.infDist_zero_of_mem hmem_cone]
      exact mul_nonneg hε.le (norm_nonneg _)
    · push Not at hseg
      obtain ⟨t, ht_Ioc, ht_not⟩ := hseg
      have ht_pos : 0 < t := ht_Ioc.1
      have ht_le_one : t ≤ 1 := ht_Ioc.2
      have hseg_ball : ∀ s ∈ Set.Icc (0 : ℝ) 1, u + s • (x - u) ∈ Metric.ball xBar δ := by
        intro s hs
        have hconv_eq : u + s • (x - u) = (1 - s) • u + s • x := by
          rw [sub_smul, smul_sub, one_smul]
          abel
        rw [hconv_eq]
        exact (convex_ball xBar δ) hu_ball hx_ball (sub_nonneg.mpr hs.2) hs.1 (by ring)
      let g : ℝ → ℝ :=
        fun s ↦ (φ (u + s • (x - u))).toReal - ((φ u).toReal + s * (α - (φ u).toReal))
      have hg_cont : ContinuousOn g (Set.Icc t 1) := by
        refine ContinuousOn.sub ?_
          (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
        intro s hs
        have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le.trans hs.1, hs.2⟩
        have hline : ContinuousAt (fun τ : ℝ ↦ u + τ • (x - u)) s :=
          continuous_const.add (continuous_id.smul continuous_const) |>.continuousAt
        exact ((hz_props _ (hseg_ball s hs01)).2.2.comp
          (f := fun τ : ℝ ↦ u + τ • (x - u)) (x := s) hline).continuousWithinAt
      have hgt_pos : 0 < g t := by
        have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_le_one⟩
        have hcoe_t := (hz_props _ (hseg_ball t ht01)).2.1
        dsimp [Q, P'] at ht_not
        have ht_not' :
            ¬ ((φ (u + t • (x - u))).toReal ≤ (φ u).toReal + t * (α - (φ u).toReal)) := by
          intro hle
          apply ht_not
          rw [mem_realEpigraph_iff, ← hcoe_t, EReal.coe_le_coe_iff]
          exact hle
        dsimp [g]
        linarith
      have hg1_nonpos : g 1 ≤ 0 := by
        dsimp [g]
        rw [one_smul, add_sub_cancel, one_mul, add_sub_cancel]
        linarith
      obtain ⟨sStar, hsStar_Icc, hsStar_eq⟩ :=
        intermediate_value_Icc' ht_le_one hg_cont ⟨hg1_nonpos, hgt_pos.le⟩
      have hsStar_pos : 0 < sStar := ht_pos.trans_le hsStar_Icc.1
      have hsStar01 : sStar ∈ Set.Icc (0 : ℝ) 1 := ⟨hsStar_pos.le, hsStar_Icc.2⟩
      set z : X := u + sStar • (x - u)
      have hz_epib : z ∈ epigraphBall φ xBar δ₀ := (hz_props z (hseg_ball sStar hsStar01)).1
      have hφz_diff : (φ z).toReal - (φ u).toReal = sStar * (α - (φ u).toReal) := by
        have : g sStar = 0 := hsStar_eq
        dsimp [g, z] at this
        linarith
      have hvec_eq :
          (z - u, (φ z).toReal - (φ u).toReal) = sStar • (P' - Q) := by
        ext
        · simp [z, P', Q]
        · simp [hφz_diff, P', Q]
      have hscale :
          Metric.infDist (z - u, (φ z).toReal - (φ u).toReal)
              (posTangentConeAt (realEpigraph φ) Q) =
            sStar * Metric.infDist (P' - Q) (posTangentConeAt (realEpigraph φ) Q) := by
        rw [hvec_eq]
        exact infDist_smul_posTangentConeAt hsStar_pos (subset_closure hu_prod.1)
      have hbound_z := H₀ z hz_epib u hu_epib
      rw [hscale] at hbound_z
      have hnorm_z :
          ‖z - u‖ + |(φ z).toReal - (φ u).toReal| ≤ sStar * (2 * ‖P' - Q‖) := by
        have h1 : ‖z - u‖ = sStar * ‖x - u‖ := by
          dsimp [z]
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsStar_pos.le]
        have h2 : |(φ z).toReal - (φ u).toReal| = sStar * |α - (φ u).toReal| := by
          rw [hφz_diff, abs_mul, abs_of_pos hsStar_pos]
        have hx_le_max : ‖x - u‖ ≤ ‖P' - Q‖ := by
          simp [P', Q, Prod.norm_def, Real.norm_eq_abs]
        have hα_le_max : |α - (φ u).toReal| ≤ ‖P' - Q‖ := by
          simp [P', Q, Prod.norm_def, Real.norm_eq_abs]
        rw [h1, h2, ← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith) hsStar_pos.le
      have hmul_le :
          sStar * Metric.infDist (P' - Q) (posTangentConeAt (realEpigraph φ) Q) ≤
            sStar * (ε * ‖P' - Q‖) := by
        calc
          sStar * Metric.infDist (P' - Q) (posTangentConeAt (realEpigraph φ) Q)
            ≤ (ε / 2) * (‖z - u‖ + |(φ z).toReal - (φ u).toReal|) := hbound_z
          _ ≤ (ε / 2) * (sStar * (2 * ‖P' - Q‖)) :=
              mul_le_mul_of_nonneg_left hnorm_z (half_pos hε).le
          _ = sStar * (ε * ‖P' - Q‖) := by ring
      exact le_of_mul_le_mul_left hmul_le hsStar_pos

end EpigraphicalShapiro

/-! ### Preimage Bouligand Tangent Cone Representation and Shear Counterexample -/

section PreimageTangentCone

/-- Isolation subset `S = (-∞, 0] ∪ {1 / (k + 1) | k : ℕ} ∪ [1, ∞)` used to construct a 1-Lipschitz
profile `t ↦ infDist t S` that is $O(t^2)$ at `0` yet has sharp $|h|$-corners at `1 / (k + 2)`. -/
private def shearZeroSet : Set ℝ :=
  Set.Iic (0 : ℝ) ∪ {t : ℝ | ∃ k : ℕ, t = 1 / ((k : ℝ) + 1)} ∪ Set.Ici 1

private theorem zero_mem_shearZeroSet : (0 : ℝ) ∈ shearZeroSet :=
  Or.inl (Or.inl le_rfl)

private theorem infDist_shearZeroSet_le_two_mul_sq (t : ℝ) :
    Metric.infDist t shearZeroSet ≤ 2 * t ^ 2 := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [Metric.infDist_zero_of_mem (Or.inl (Or.inl ht0))]
    positivity
  · rcases le_or_gt 1 t with ht1 | ht1
    · rw [Metric.infDist_zero_of_mem (Or.inr ht1)]
      positivity
    · set n : ℕ := ⌊1 / t⌋₊
      have h1_lt : 1 < 1 / t := one_lt_one_div ht0 ht1
      have hn_pos : 1 ≤ n := Nat.le_floor (by exact_mod_cast h1_lt.le)
      have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hn_le : (n : ℝ) ≤ 1 / t := Nat.floor_le (by positivity)
      have hlt_n1 : 1 / t < (n : ℝ) + 1 := Nat.lt_floor_add_one (1 / t)
      set s : ℝ := 1 / ((n : ℝ) + 1)
      have hs_mem : s ∈ shearZeroSet := Or.inl (Or.inr ⟨n, rfl⟩)
      have hs_lt_t : s < t := by
        dsimp [s]
        rw [div_lt_iff₀ (by positivity), mul_comm]
        exact (div_lt_iff₀ ht0).mp hlt_n1
      have ht_le_inv : t ≤ 1 / (n : ℝ) := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact (le_div_iff₀ ht0).mp hn_le
      calc
        Metric.infDist t shearZeroSet ≤ dist t s := Metric.infDist_le_dist_of_mem hs_mem
        _ = t - s := by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_lt_t)]
        _ ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := sub_le_sub_right ht_le_inv s
        _ = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hn0, hn1]
            ring
        _ ≤ 2 * s ^ 2 := by
            dsimp [s]
            rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
        _ ≤ 2 * t ^ 2 := by gcongr

private theorem infDist_shearZeroSet_local_corner (k : ℕ) :
    let tk : ℝ := 1 / ((k : ℝ) + 2)
    let ρ : ℝ := 1 / (3 * ((k : ℝ) + 2) * ((k : ℝ) + 3))
    0 < ρ ∧ Metric.infDist tk shearZeroSet = 0 ∧
      ∀ h : ℝ, |h| < ρ → Metric.infDist (tk + h) shearZeroSet = |h| := by
  intro tk ρ
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have htk_mem : tk ∈ shearZeroSet := by
    refine Or.inl (Or.inr ⟨k + 1, ?_⟩)
    dsimp [tk]
    push_cast
    ring
  refine ⟨hρ, Metric.infDist_zero_of_mem htk_mem, fun h hh ↦ ?_⟩
  apply le_antisymm
  · calc
      Metric.infDist (tk + h) shearZeroSet ≤ dist (tk + h) tk :=
          Metric.infDist_le_dist_of_mem htk_mem
      _ = |h| := by simp
  · refine (Metric.le_infDist ⟨0, zero_mem_shearZeroSet⟩).mpr fun s hs ↦ ?_
    by_cases hst : s = tk
    · subst hst
      simp
    · suffices hsep : 3 * ρ ≤ |tk - s| by
        rw [Real.dist_eq]
        have htri : |tk - s| ≤ |tk + h - s| + |h| := by
          have : tk - s = (tk + h - s) + (-h) := by ring
          calc
            |tk - s| = |(tk + h - s) + (-h)| := by rw [this]
            _ ≤ |tk + h - s| + |-h| := abs_add_le _ _
            _ = |tk + h - s| + |h| := by rw [abs_neg]
        linarith
      rcases hs with (hs_le0 | ⟨m, rfl⟩) | hs_ge1
      · rw [Set.mem_Iic] at hs_le0
        have htk_pos : 0 < tk := by dsimp [tk]; positivity
        rw [abs_of_pos (by linarith)]
        have h1 : 3 * ρ ≤ tk := by
          dsimp [ρ, tk]
          rw [mul_one_div, div_le_div_iff₀ (by positivity) hk2]
          nlinarith
        linarith
      · have hm_ne : m ≠ k + 1 := by
          intro hmk
          apply hst
          subst hmk
          dsimp [tk]
          push_cast
          ring
        rcases lt_trichotomy m (k + 1) with hlt | heq | hgt
        · have hm_le : m ≤ k := Nat.lt_succ_iff.mp hlt
          have hm1_le : (m : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm_le 1
          have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hs_ge : 1 / ((k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
            one_div_le_one_div_of_le hm1_pos hm1_le
          have hdiff_pos : tk < 1 / ((m : ℝ) + 1) := by
            have hlt_k : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
              one_div_lt_one_div_of_lt hk1_pos (by linarith)
            exact hlt_k.trans_le hs_ge
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hdiff_pos)]
          calc
            3 * ρ = 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
                dsimp [ρ]; field_simp [hk2.ne', hk3.ne']
            _ ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) :=
                one_div_le_one_div_of_le (by positivity) (by nlinarith)
            _ = 1 / ((k : ℝ) + 1) - tk := by
                dsimp [tk]; field_simp [hk1_pos.ne', hk2.ne']; ring
            _ ≤ 1 / ((m : ℝ) + 1) - tk := sub_le_sub_right hs_ge tk
        · exact absurd heq hm_ne
        · have hm_ge : k + 2 ≤ m := hgt
          have hm1_ge : (k : ℝ) + 3 ≤ (m : ℝ) + 1 := by
            have : k + 3 ≤ m + 1 := by omega
            exact_mod_cast this
          have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hs_le : 1 / ((m : ℝ) + 1) ≤ 1 / ((k : ℝ) + 3) :=
            one_div_le_one_div_of_le hk3 hm1_ge
          have hdiff_pos : 1 / ((m : ℝ) + 1) < tk :=
            hs_le.trans_lt (one_div_lt_one_div_of_lt hk2 (by linarith))
          rw [abs_of_pos (sub_pos.mpr hdiff_pos)]
          calc
            3 * ρ = 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
                dsimp [ρ]; field_simp [hk2.ne', hk3.ne']
            _ = tk - 1 / ((k : ℝ) + 3) := by
                dsimp [tk]; field_simp [hk2.ne', hk3.ne']; ring
            _ ≤ tk - 1 / ((m : ℝ) + 1) := sub_le_sub_left hs_le tk
      · rw [Set.mem_Ici] at hs_ge1
        have htk_le : tk ≤ 1 / 2 := by
          dsimp [tk]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith)
        rw [abs_sub_comm, abs_of_pos (by linarith)]
        have h3ρ_le : 3 * ρ ≤ 1 / 2 := by
          dsimp [ρ]
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith

/-- **2D Shear Counterexample to Pointwise-Differentiability Preimage Tangent Representation**:
on `ℝ × ℝ`, there exist a mapping `φ : (ℝ × ℝ) → (ℝ × ℝ)`, a closed subset `A ⊆ ℝ × ℝ`, and a
point `xBar ∈ φ ⁻¹' A` such that `φ` is Fréchet differentiable at `xBar` and metrically regular at
`xBar`, yet every open ball `Metric.ball xBar δ` contains a point `x ∈ φ ⁻¹' A` where
`posTangentConeAt (φ ⁻¹' A) x ≠ L ⁻¹' posTangentConeAt A (φ x)` for every continuous linear map
`L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)`. -/
theorem exists_counterexample_posTangentConeAt_preimage_pointwise_diff :
    ∃ (φ : (ℝ × ℝ) → (ℝ × ℝ)) (A : Set (ℝ × ℝ)) (xBar : ℝ × ℝ),
      IsClosed A ∧ xBar ∈ φ ⁻¹' A ∧ DifferentiableAt ℝ φ xBar ∧
      IsMetricallyRegularSingleAt φ xBar ∧
      ∀ δ > (0 : ℝ), ∃ x ∈ Metric.ball xBar δ ∩ φ ⁻¹' A,
        ∀ L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
          posTangentConeAt (φ ⁻¹' A) x ≠ L ⁻¹' posTangentConeAt A (φ x) := by
  let ψ : ℝ → ℝ := fun t ↦ Metric.infDist t shearZeroSet
  let φ : (ℝ × ℝ) → (ℝ × ℝ) := fun p ↦ (p.1, p.2 - ψ p.1)
  let A : Set (ℝ × ℝ) := {y : ℝ × ℝ | y.1 ≤ y.2}
  have hA_cl : IsClosed A := isClosed_le continuous_fst continuous_snd
  have hψ0 : ψ 0 = 0 := Metric.infDist_zero_of_mem zero_mem_shearZeroSet
  have hxBar_mem : ((0 : ℝ), (0 : ℝ)) ∈ φ ⁻¹' A := by
    simp [φ, A, hψ0]
  have hψ_fderiv : HasFDerivAt ψ (0 : ℝ →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hε)] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    simp only [zero_add, hψ0, sub_zero, zero_apply, Real.norm_eq_abs]
    have hnn : 0 ≤ ψ t := Metric.infDist_nonneg
    rw [abs_of_nonneg hnn]
    calc
      ψ t ≤ 2 * t ^ 2 := infDist_shearZeroSet_le_two_mul_sq t
      _ = 2 * |t| * |t| := by rw [← sq_abs]; ring
      _ ≤ 2 * (ε / 2) * |t| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.le zero_le_two) (abs_nonneg t)
      _ = ε * |t| := by ring
  have hφ_diff : DifferentiableAt ℝ φ (0, 0) := by
    have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1) (0, 0) := differentiableAt_fst
    have hψ_diff0 : DifferentiableAt ℝ ψ ((0 : ℝ), (0 : ℝ)).1 := hψ_fderiv.differentiableAt
    have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ ψ p.1) (0, 0) :=
      hψ_diff0.comp (0, 0) h1
    exact h1.prodMk (differentiableAt_snd.sub h2)
  have hψ_lip : LipschitzWith 1 ψ := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · have := Metric.infDist_le_infDist_add_dist (x := a) (y := b) (s := shearZeroSet)
      rw [Real.dist_eq] at this
      linarith
    · have := Metric.infDist_le_infDist_add_dist (x := b) (y := a) (s := shearZeroSet)
      rw [Real.dist_eq, abs_sub_comm] at this
      linarith
  have hφ_reg : IsMetricallyRegularSingleAt φ (0, 0) := by
    rw [isMetricallyRegularSingleAt_iff_isMetricallyRegularAt,
      VariationalAnalysis.isMetricallyRegularAt_iff]
    refine ⟨2, zero_lt_two, Set.univ, univ_mem, Set.univ, univ_mem, fun x _ y _ ↦ ?_⟩
    refine ⟨(y.1, y.2 + ψ y.1), by ext <;> simp [φ], ?_⟩
    have hlip : |ψ y.1 - ψ x.1| ≤ |y.1 - x.1| := by
      have := hψ_lip.dist_le_mul y.1 x.1
      simpa [Real.dist_eq] using this
    dsimp [φ]
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    have hrew : y.2 + ψ y.1 - x.2 = (y.2 - (x.2 - ψ x.1)) + (ψ y.1 - ψ x.1) := by ring
    have htri : |y.2 + ψ y.1 - x.2| ≤ |y.2 - (x.2 - ψ x.1)| + |ψ y.1 - ψ x.1| := by
      rw [hrew]; exact abs_add_le _ _
    have hmax1 : |y.1 - x.1| ≤ max |y.1 - x.1| |y.2 - (x.2 - ψ x.1)| := le_max_left _ _
    have hmax2 : |y.2 - (x.2 - ψ x.1)| ≤ max |y.1 - x.1| |y.2 - (x.2 - ψ x.1)| := le_max_right _ _
    have hmax_nn : 0 ≤ max |y.1 - x.1| |y.2 - (x.2 - ψ x.1)| := le_trans (abs_nonneg _) hmax1
    exact max_le (by linarith) (by linarith)
  refine ⟨φ, A, (0, 0), hA_cl, hxBar_mem, hφ_diff, hφ_reg, fun δ hδ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  set tk : ℝ := 1 / ((k : ℝ) + 2)
  have htk_pos : 0 < tk := by dsimp [tk]; positivity
  have htk_lt_δ : tk < δ := by
    dsimp [tk]
    rw [one_div_lt (by positivity) hδ]
    linarith
  obtain ⟨hρ, hψ_tk, hψ_corner⟩ := infDist_shearZeroSet_local_corner k
  have hψ_tk' : ψ tk = 0 := hψ_tk
  set xk : ℝ × ℝ := (tk, tk)
  have hxk_ball : xk ∈ Metric.ball (0, 0) δ := by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp [xk, abs_of_pos htk_pos, htk_lt_δ]
  have hφ_xk : φ xk = xk := by
    ext <;> simp [φ, xk, hψ_tk']
  have hxk_pre : xk ∈ φ ⁻¹' A := by
    simp [hφ_xk, A, xk]
  refine ⟨xk, ⟨hxk_ball, hxk_pre⟩, fun L hEq ↦ ?_⟩
  have hcone_A : posTangentConeAt A (φ xk) = A := by
    have hshift : (φ xk + ·) '' A = A := by
      ext ⟨u₁, u₂⟩
      simp only [mem_image, hφ_xk, xk, A, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨v₁, v₂⟩, hv, h_eq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_eq
        linarith
      · intro hu
        refine ⟨(u₁ - tk, u₂ - tk), by linarith, ?_⟩
        ext <;> simp
    conv_lhs => rw [← hshift]
    exact VariationalAnalysis.posTangentConeAt_cone_eq hA_cl
      (fun c hc ⟨y₁, y₂⟩ hy ↦ by dsimp [A] at hy ⊢; nlinarith) (φ xk)
  rw [hcone_A] at hEq
  have h01_mem : ((0 : ℝ), (1 : ℝ)) ∈ posTangentConeAt (φ ⁻¹' A) xk := by
    refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
      (ξ := fun s : ℝ ↦ xk + s • ((0 : ℝ), (1 : ℝ))) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      change φ (tk + s * 0, tk + s * 1) ∈ A
      simp only [mul_zero, add_zero, mul_one, φ, hψ_tk', A, mem_ofPred_eq]
      linarith
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hcone_upper : ∀ w ∈ posTangentConeAt (φ ⁻¹' A) xk, w.1 + |w.1| ≤ w.2 := by
    intro w hw
    rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hw with
      ⟨s, v, hs_pos, hs_lim, hv_lim, hmem⟩
    have hsw_lim : Tendsto (fun n ↦ |s n * (v n).1|) atTop (𝓝 0) := by
      have hprod : Tendsto (fun n ↦ s n * (v n).1) atTop (𝓝 (0 * w.1)) :=
        hs_lim.mul ((continuous_fst.tendsto w).comp hv_lim)
      rw [zero_mul] at hprod
      simpa using hprod.abs
    have hev_ineq : ∀ᶠ n in atTop, (v n).1 + |(v n).1| ≤ (v n).2 := by
      filter_upwards [hsw_lim.eventually (Iio_mem_nhds hρ)] with n hn
      have hψ_n : ψ (tk + s n * (v n).1) = s n * |(v n).1| := by
        rw [show ψ (tk + s n * (v n).1) = Metric.infDist (tk + s n * (v n).1) shearZeroSet from rfl,
          hψ_corner (s n * (v n).1) hn, abs_mul, abs_of_pos (hs_pos n)]
      have hmem_n : tk + s n * (v n).1 ≤ tk + s n * (v n).2 - ψ (tk + s n * (v n).1) :=
        hmem n
      rw [hψ_n] at hmem_n
      have hmul_le : s n * ((v n).1 + |(v n).1|) ≤ s n * (v n).2 := by linarith
      exact le_of_mul_le_mul_left hmul_le (hs_pos n)
    have hcl : IsClosed {z : ℝ × ℝ | z.1 + |z.1| ≤ z.2} :=
      isClosed_le (continuous_fst.add continuous_fst.abs) continuous_snd
    exact hcl.mem_of_tendsto hv_lim hev_ineq
  let u₁ : ℝ × ℝ := (-1, -1 / 2)
  let u₂ : ℝ × ℝ := (1, 3 / 2)
  have hu₁_not : u₁ ∉ posTangentConeAt (φ ⁻¹' A) xk := by
    intro hu₁
    have := hcone_upper u₁ hu₁
    norm_num [u₁] at this
  have hu₂_not : u₂ ∉ posTangentConeAt (φ ⁻¹' A) xk := by
    intro hu₂
    have := hcone_upper u₂ hu₂
    norm_num [u₂] at this
  rw [hEq] at h01_mem hu₁_not hu₂_not
  simp only [mem_preimage, A, mem_ofPred_eq, not_le] at h01_mem hu₁_not hu₂_not
  have hsum : u₁ + u₂ = ((0 : ℝ), (1 : ℝ)) := by
    ext <;> norm_num [u₁, u₂]
  have hL_sum : L (0, 1) = L u₁ + L u₂ := by rw [← hsum, map_add]
  have h1 : (L (0, 1)).1 = (L u₁).1 + (L u₂).1 := congrArg Prod.fst hL_sum
  have h2 : (L (0, 1)).2 = (L u₁).2 + (L u₂).2 := congrArg Prod.snd hL_sum
  linarith

/-- Pointwise preimage Bouligand tangent cone identity: if `φ : X → Y` is Fréchet differentiable at
`x` and metrically regular at `x`, then for any subset `A : Set Y`,
`posTangentConeAt (φ ⁻¹' A) x = (fderiv ℝ φ x) ⁻¹' posTangentConeAt A (φ x)`. -/
theorem posTangentConeAt_preimage_eq_of_isMetricallyRegularSingleAt
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : X → Y} {x : X} (A : Set Y) (hdiff : DifferentiableAt ℝ φ x)
    (hreg : IsMetricallyRegularSingleAt φ x) :
    posTangentConeAt (φ ⁻¹' A) x = (fderiv ℝ φ x) ⁻¹' posTangentConeAt A (φ x) := by
  obtain ⟨κ, hκ, U, hU, V, hV, Hsol⟩ :=
    VariationalAnalysis.isMetricallyRegularAt_iff.mp
      (isMetricallyRegularSingleAt_iff_isMetricallyRegularAt.mp hreg)
  refine Subset.antisymm (fun h hh ↦ ?_) (fun u hu ↦ ?_)
  · rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hh with
      ⟨t, hSeq, ht_pos, ht_lim, hh_lim, hmem⟩
    let vSeq : ℕ → Y := fun k ↦ (t k)⁻¹ • (φ (x + t k • hSeq k) - φ x)
    have hv_mem : ∀ k, φ x + t k • vSeq k ∈ A := fun k ↦ by
      dsimp [vSeq]
      rw [smul_inv_smul₀ (ht_pos k).ne', add_sub_cancel]
      exact hmem k
    have hv_lim : Tendsto vSeq atTop (𝓝 (fderiv ℝ φ x h)) := by
      have hstep_lim : Tendsto (fun k ↦ t k • hSeq k) atTop (𝓝 0) := by
        simpa using ht_lim.smul hh_lim
      have hf := hdiff.hasFDerivAt.isLittleO
      have hrem :
          Tendsto (fun k ↦ (t k)⁻¹ •
            (φ (x + t k • hSeq k) - φ x - fderiv ℝ φ x (t k • hSeq k))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        rw [Metric.tendsto_atTop]
        intro ε hε
        set η : ℝ := ε / (2 * (‖h‖ + 1))
        have hη : 0 < η := div_pos hε (by positivity)
        have hb := hf.bound hη
        have hshift : Tendsto (fun k ↦ x + t k • hSeq k) atTop (𝓝 x) := by
          simpa using tendsto_const_nhds.add hstep_lim
        have hnorm_h : ∀ᶠ k in atTop, ‖hSeq k‖ < ‖h‖ + 1 :=
          (hh_lim.norm).eventually (Iio_mem_nhds (lt_add_one ‖h‖))
        obtain ⟨N, hN⟩ := eventually_atTop.mp ((hshift.eventually hb).and hnorm_h)
        refine ⟨N, fun k hk ↦ ?_⟩
        obtain ⟨h1, h2⟩ := hN k hk
        simp only [add_sub_cancel_left] at h1
        simp only [Real.dist_eq, sub_zero, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)]
        calc
          |(t k)⁻¹ * ‖φ (x + t k • hSeq k) - φ x - fderiv ℝ φ x (t k • hSeq k)‖|
            = (t k)⁻¹ * ‖φ (x + t k • hSeq k) - φ x - fderiv ℝ φ x (t k • hSeq k)‖ :=
              abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (ht_pos k).le) (norm_nonneg _))
          _ ≤ (t k)⁻¹ * (η * ‖t k • hSeq k‖) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (ht_pos k).le)
          _ = η * ‖hSeq k‖ := by
              rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le]
              field_simp [(ht_pos k).ne']
          _ < η * (‖h‖ + 1) := mul_lt_mul_of_pos_left h2 hη
          _ = ε / 2 := by dsimp [η]; field_simp
          _ < ε := half_lt_self hε
      have hlin : Tendsto (fun k ↦ fderiv ℝ φ x (hSeq k)) atTop (𝓝 (fderiv ℝ φ x h)) :=
        ((fderiv ℝ φ x).continuous.tendsto h).comp hh_lim
      have hsum := hlin.add hrem
      rw [add_zero] at hsum
      refine hsum.congr fun k ↦ ?_
      dsimp [vSeq]
      have h1 : (t k)⁻¹ • (fderiv ℝ φ x (t k • hSeq k)) = fderiv ℝ φ x (hSeq k) := by
        rw [map_smul, inv_smul_smul₀ (ht_pos k).ne']
      rw [← h1, ← smul_add, add_sub_cancel]
    exact VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨t, vSeq, ht_pos, ht_lim, hv_lim, hv_mem⟩
  · rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hu with
      ⟨t, vSeq, ht_pos, ht_lim, hv_lim, hmem⟩
    have hxU : ∀ᶠ k in atTop, x + t k • u ∈ U := by
      have hlim : Tendsto (fun k ↦ x + t k • u) atTop (𝓝 x) := by
        simpa using tendsto_const_nhds.add (ht_lim.smul_const u)
      exact hlim.eventually hU
    have hyV : ∀ᶠ k in atTop, φ x + t k • vSeq k ∈ V := by
      have hlim : Tendsto (fun k ↦ φ x + t k • vSeq k) atTop (𝓝 (φ x)) := by
        simpa using tendsto_const_nhds.add (ht_lim.smul hv_lim)
      exact hlim.eventually hV
    have hsol_ev : ∀ᶠ k in atTop,
        ∃ z : X, φ z = φ x + t k • vSeq k ∧
          ‖z - (x + t k • u)‖ ≤ κ * ‖(φ x + t k • vSeq k) - φ (x + t k • u)‖ :=
      (hxU.and hyV).mono fun k ⟨hkU, hkV⟩ ↦ Hsol (x + t k • u) hkU (φ x + t k • vSeq k) hkV
    obtain ⟨N, hN⟩ := eventually_atTop.mp hsol_ev
    choose z hz_eq hz_norm using fun k : ℕ ↦ hN (k + N) (Nat.le_add_left N k)
    let t' : ℕ → ℝ := fun k ↦ t (k + N)
    let uSeq : ℕ → X := fun k ↦ (t' k)⁻¹ • (z k - x)
    have ht'_pos : ∀ k, 0 < t' k := fun k ↦ ht_pos (k + N)
    have ht'_lim : Tendsto t' atTop (𝓝 0) := ht_lim.comp (tendsto_add_atTop_nat N)
    have hu_mem : ∀ k, x + t' k • uSeq k ∈ φ ⁻¹' A := fun k ↦ by
      dsimp [uSeq]
      rw [smul_inv_smul₀ (ht'_pos k).ne', add_sub_cancel, mem_preimage, hz_eq k]
      exact hmem (k + N)
    have hu_lim : Tendsto uSeq atTop (𝓝 u) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsec :
          Tendsto (fun k ↦ (t' k)⁻¹ • (φ (x + t' k • u) - φ x)) atTop (𝓝 (fderiv ℝ φ x u)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        rw [Metric.tendsto_atTop]
        intro ε hε
        set η : ℝ := ε / (2 * (‖u‖ + 1))
        have hη : 0 < η := div_pos hε (by positivity)
        have hb := hdiff.hasFDerivAt.isLittleO.bound hη
        have hshift : Tendsto (fun k ↦ x + t' k • u) atTop (𝓝 x) := by
          simpa using tendsto_const_nhds.add (ht'_lim.smul_const u)
        obtain ⟨M, hM⟩ := eventually_atTop.mp (hshift.eventually hb)
        refine ⟨M, fun k hk ↦ ?_⟩
        have h1k := hM k hk
        simp only [add_sub_cancel_left] at h1k
        have hrew :
            (t' k)⁻¹ • (φ (x + t' k • u) - φ x) - fderiv ℝ φ x u =
              (t' k)⁻¹ • (φ (x + t' k • u) - φ x - fderiv ℝ φ x (t' k • u)) := by
          rw [map_smul, smul_sub, smul_sub, smul_sub, inv_smul_smul₀ (ht'_pos k).ne']
        simp only [Real.dist_eq, sub_zero, hrew, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (ht'_pos k).le)]
        calc
          |(t' k)⁻¹ * ‖φ (x + t' k • u) - φ x - fderiv ℝ φ x (t' k • u)‖|
            = (t' k)⁻¹ * ‖φ (x + t' k • u) - φ x - fderiv ℝ φ x (t' k • u)‖ :=
              abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (ht'_pos k).le) (norm_nonneg _))
          _ ≤ (t' k)⁻¹ * (η * ‖t' k • u‖) :=
              mul_le_mul_of_nonneg_left h1k (inv_nonneg.mpr (ht'_pos k).le)
          _ = η * ‖u‖ := by
              rw [norm_smul, Real.norm_of_nonneg (ht'_pos k).le]
              field_simp [(ht'_pos k).ne']
          _ < η * (‖u‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one ‖u‖) hη
          _ = ε / 2 := by dsimp [η]; field_simp
          _ < ε := half_lt_self hε
      have hv'_lim : Tendsto (fun k ↦ vSeq (k + N)) atTop (𝓝 (fderiv ℝ φ x u)) :=
        hv_lim.comp (tendsto_add_atTop_nat N)
      have herr_lim :
          Tendsto (fun k ↦ κ * ‖vSeq (k + N) - (t' k)⁻¹ • (φ (x + t' k • u) - φ x)‖)
            atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hv'_lim.sub hsec)).const_mul κ
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) herr_lim
      have hdiff_u : uSeq k - u = (t' k)⁻¹ • (z k - (x + t' k • u)) := by
        dsimp [uSeq]
        conv_lhs => rw [← inv_smul_smul₀ (ht'_pos k).ne' u]
        rw [← smul_sub, sub_sub]
      have hdiff_y :
          (t' k)⁻¹ • ((φ x + t' k • vSeq (k + N)) - φ (x + t' k • u)) =
            vSeq (k + N) - (t' k)⁻¹ • (φ (x + t' k • u) - φ x) := by
        have hrew :
            (φ x + t' k • vSeq (k + N)) - φ (x + t' k • u) =
              t' k • vSeq (k + N) - (φ (x + t' k • u) - φ x) := by abel
        rw [hrew, smul_sub, inv_smul_smul₀ (ht'_pos k).ne']
      rw [hdiff_u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht'_pos k).le)]
      calc
        (t' k)⁻¹ * ‖z k - (x + t' k • u)‖
          ≤ (t' k)⁻¹ * (κ * ‖(φ x + t' k • vSeq (k + N)) - φ (x + t' k • u)‖) :=
            mul_le_mul_of_nonneg_left (hz_norm k) (inv_nonneg.mpr (ht'_pos k).le)
        _ = κ * ((t' k)⁻¹ * ‖(φ x + t' k • vSeq (k + N)) - φ (x + t' k • u)‖) := by ring
        _ = κ * ‖vSeq (k + N) - (t' k)⁻¹ • (φ (x + t' k • u) - φ x)‖ := by
            rw [← hdiff_y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht'_pos k).le)]
    exact VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨t', uSeq, ht'_pos, ht'_lim, hu_lim, hu_mem⟩

/-- **Neighborhood Preimage Bouligand Tangent Cone Representation**: if `φ : X → Y` is Fréchet
differentiable on a neighborhood of `xBar` (`∀ᶠ x in 𝓝 xBar, DifferentiableAt ℝ φ x`) and
metrically regular at `xBar`, then there exists `δ > 0` such that
`posTangentConeAt (φ ⁻¹' A) x = (fderiv ℝ φ x) ⁻¹' posTangentConeAt A (φ x)` for every
`x ∈ Metric.ball xBar δ ∩ φ ⁻¹' A` (in fact for every `x ∈ Metric.ball xBar δ`). -/
theorem eventually_posTangentConeAt_preimage_eq
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : X → Y} {xBar : X} (A : Set Y)
    (hdiff : ∀ᶠ x in 𝓝 xBar, DifferentiableAt ℝ φ x)
    (hreg : IsMetricallyRegularSingleAt φ xBar) :
    ∃ δ > (0 : ℝ), ∀ x ∈ Metric.ball xBar δ ∩ φ ⁻¹' A,
      posTangentConeAt (φ ⁻¹' A) x = (fderiv ℝ φ x) ⁻¹' posTangentConeAt A (φ x) := by
  have hcont : ContinuousAt φ xBar := hdiff.self_of_nhds.continuousAt
  obtain ⟨δ₁, hδ₁, hreg_ball⟩ := eventually_isMetricallyRegularSingleAt_of_continuousAt hreg hcont
  obtain ⟨δ₂, hδ₂, hdiff_ball⟩ := Metric.eventually_nhds_iff.mp hdiff
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ ?_⟩
  have hx₁ : x ∈ Metric.ball xBar δ₁ :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hx.1).trans_le (min_le_left _ _))
  have hx₂ : dist x xBar < δ₂ :=
    (Metric.mem_ball.mp hx.1).trans_le (min_le_right _ _)
  exact posTangentConeAt_preimage_eq_of_isMetricallyRegularSingleAt A
    (hdiff_ball hx₂) (hreg_ball x hx₁)

end PreimageTangentCone

end Papers.arxiv_2210_00307
