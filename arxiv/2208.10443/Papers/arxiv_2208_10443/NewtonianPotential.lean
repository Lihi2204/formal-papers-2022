module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zewen Shen, Kirill Serkh, "Rapid evaluation
   of Newtonian potentials on planar domains", arXiv:2208.10443,
   https://arxiv.org/abs/2208.10443, DOI: https://doi.org/10.1137/22M1526666. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10443.PoissonGreenKernel

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Bornology.Hom
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential

/-!
# Distributional and Classical Poisson Equations for the Planar Newtonian Potential

Formalization of the general distributional Poisson equation and classical interior and exterior
Poisson equations for `planarNewtonianPotential` and `planarNewtonianPotentialE`
(`arXiv:2208.10443v4`, `test225.tex`, Section 1 `\label{for:intro}`
and Section 2.1 `\label{sec:newton}`). All
declarations live in `namespace Papers.arxiv_2208_10443`.

## Main declarations

* **Distributional Poisson equation on bounded measurable sets**:
  `integral_planarNewtonianPotential_mul_laplacian`.
* **Complex interior and exterior classical Poisson equations**:
  `laplacian_planarNewtonianPotential_eq_zero_of_notMem_closure`,
  `laplacian_planarNewtonianPotential_of_mem`.
* **Euclidean interior and exterior classical Poisson equations**:
  `laplacian_planarNewtonianPotentialE_eq_zero_of_notMem_closure`,
  `laplacian_planarNewtonianPotentialE_of_mem`.

## Source correspondence

* `test225.tex` (`arXiv:2208.10443v4`):
  - Section 1 (`\label{for:intro}`, lines 244–249) and Section 2.1 (`\label{sec:newton}`, lines
    368–394).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_10443

open MeasureTheory Set
open scoped Topology

/-! ### Section 1: Distributional and Classical Poisson Equations on $\mathbb{C}$ -/

section ComplexPoissonEquations

/-- **General distributional Poisson equation** $\Delta \mathcal{N}_\Omega[f] = f$ on $\Omega$:
for any bounded measurable set $\Omega \subseteq \mathbb{C}$, any integrable density $f$ on
$\Omega$, and every $C^2$ compactly supported test function $\psi : \mathbb{C} \to \mathbb{R}$,
$\int_{\mathbb{C}} \mathcal{N}_\Omega[f](x)\,\Delta\psi(x)\,dx = \int_\Omega f(y)\,\psi(y)\,dy$. -/
theorem integral_planarNewtonianPotential_mul_laplacian
    {Ω : Set ℂ} {f ψ : ℂ → ℝ}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hf : IntegrableOn f Ω)
    (hψ : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ) :
    ∫ x : ℂ, planarNewtonianPotential Ω f x * Laplacian.laplacian ψ x =
      ∫ y in Ω, f y * ψ y := by
  have hint := integrable_uncurry_planarPoissonGreenC_mul_laplacian hΩ_meas hΩ_bdd hf hψ hψ_supp
  calc ∫ x : ℂ, planarNewtonianPotential Ω f x * Laplacian.laplacian ψ x
      = ∫ x : ℂ, ∫ y in Ω, planarPoissonGreenC x y * f y * Laplacian.laplacian ψ x :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
            dsimp only; rw [planarNewtonianPotential_def, ← integral_mul_const])
    _ = ∫ y in Ω, ∫ x : ℂ, planarPoissonGreenC x y * f y * Laplacian.laplacian ψ x :=
          integral_integral_swap hint
    _ = ∫ y in Ω, f y * ∫ x : ℂ, planarPoissonGreenC x y * Laplacian.laplacian ψ x :=
          setIntegral_congr_ae hΩ_meas (Filter.Eventually.of_forall fun y _ ↦ by
            rw [← integral_const_mul]
            exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring))
    _ = ∫ y in Ω, f y * ψ y :=
          setIntegral_congr_ae hΩ_meas (Filter.Eventually.of_forall fun y _ ↦ by
            rw [integral_planarPoissonGreenC_mul_laplacian hψ hψ_supp y])

private lemma contDiffAt_planarPoissonGreenC_sub {z y : ℂ} (hzy : z ≠ y) :
    ContDiffAt ℝ 3 (fun w ↦ planarPoissonGreenC w y) z := by
  have heq : (fun w ↦ planarPoissonGreenC w y) = fun w ↦ -TauCeti.planarNewtonianKernel (w - y) :=
    funext fun w ↦ planarPoissonGreenC_eq_neg_planarNewtonianKernel w y
  rw [heq]
  exact ((TauCeti.contDiffAt_planarNewtonianKernel (sub_ne_zero.mpr hzy)).comp z
    (contDiffAt_id.sub contDiffAt_const)).neg

private lemma fderiv_planarPoissonGreenC_sub (z y : ℂ) :
    fderiv ℝ (fun w ↦ planarPoissonGreenC w y) z =
      -fderiv ℝ TauCeti.planarNewtonianKernel (z - y) := by
  have heq : (fun w ↦ planarPoissonGreenC w y) = fun w ↦ -TauCeti.planarNewtonianKernel (w - y) :=
    funext fun w ↦ planarPoissonGreenC_eq_neg_planarNewtonianKernel w y
  rw [heq, fderiv_fun_neg, fderiv_comp_sub]

private lemma fderiv_fderiv_planarPoissonGreenC_sub (z y : ℂ) :
    fderiv ℝ (fun w ↦ fderiv ℝ (fun u ↦ planarPoissonGreenC u y) w) z =
      -fderiv ℝ (fderiv ℝ TauCeti.planarNewtonianKernel) (z - y) := by
  have h1 : (fun w ↦ fderiv ℝ (fun u ↦ planarPoissonGreenC u y) w) =
      fun w ↦ -fderiv ℝ TauCeti.planarNewtonianKernel (w - y) :=
    funext fun w ↦ fderiv_planarPoissonGreenC_sub w y
  rw [h1, fderiv_fun_neg, fderiv_comp_sub]

private lemma norm_fderiv_planarPoissonGreenC_le {z y : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hzy : δ ≤ ‖z - y‖) :
    ‖fderiv ℝ (fun w ↦ planarPoissonGreenC w y) z‖ ≤ (2 * Real.pi * δ)⁻¹ := by
  rw [fderiv_planarPoissonGreenC_sub, norm_neg, TauCeti.norm_fderiv_planarNewtonianKernel]
  exact inv_anti₀ (mul_pos (by positivity) hδ)
    (mul_le_mul_of_nonneg_left hzy (by positivity))

private lemma exists_bound_second_fderiv_planarPoissonGreenC {δ R : ℝ} (hδ : 0 < δ) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ z y : ℂ, δ ≤ ‖z - y‖ → ‖z - y‖ ≤ R →
      ‖fderiv ℝ (fun w ↦ fderiv ℝ (fun u ↦ planarPoissonGreenC u y) w) z‖ ≤ C₂ := by
  let A : Set ℂ := Metric.closedBall (0 : ℂ) R \ Metric.ball (0 : ℂ) δ
  have hA_comp : IsCompact A :=
    (isCompact_closedBall (0 : ℂ) R).diff Metric.isOpen_ball
  let H : ℂ → (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :=
    fderiv ℝ (fderiv ℝ TauCeti.planarNewtonianKernel)
  have hH_cont : ContinuousOn H A := fun w hw ↦ by
    have hw0 : w ≠ 0 := fun h0 ↦ hw.2 (h0 ▸ Metric.mem_ball_self hδ)
    have hcd : ContDiffAt ℝ 3 TauCeti.planarNewtonianKernel w :=
      TauCeti.contDiffAt_planarNewtonianKernel hw0
    exact ((hcd.fderiv_right (m := 2) le_rfl).fderiv_right
      (m := 1) le_rfl).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hA_comp.exists_bound_of_continuousOn hH_cont
  refine ⟨max M 0, le_max_right _ _, fun z y hlo hhi ↦ ?_⟩
  have hmem : z - y ∈ A :=
    ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hhi,
      by simpa [Metric.mem_ball, dist_zero_right] using not_lt.mpr hlo⟩
  rw [fderiv_fderiv_planarPoissonGreenC_sub, norm_neg]
  exact (hM (z - y) hmem).trans (le_max_left _ _)

private lemma exterior_ball_dist_bounds {S : Set ℂ} {x : ℂ}
    (hS_bdd : Bornology.IsBounded S) (hx : x ∉ closure S) :
    ∃ r R : ℝ, 0 < r ∧ 0 < R ∧
      ∀ z ∈ Metric.ball x r, ∀ y ∈ S, r ≤ ‖z - y‖ ∧ ‖z - y‖ ≤ r + R := by
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp ((isClosed_closure.isOpen_compl).mem_nhds hx)
  obtain ⟨R₀, hR₀⟩ := hS_bdd.subset_closedBall x
  let R : ℝ := max R₀ r₀
  let r : ℝ := r₀ / 2
  refine ⟨r, R, half_pos hr₀, lt_of_lt_of_le hr₀ (le_max_right _ _), fun z hz y hy ↦ ?_⟩
  have hy_not : y ∉ Metric.ball x r₀ := fun hym ↦ hball₀ hym (subset_closure hy)
  rw [Metric.mem_ball, dist_eq_norm] at hz hy_not
  have hxy : r₀ ≤ ‖x - y‖ := by rw [norm_sub_rev]; exact not_lt.mp hy_not
  have hxz : ‖x - z‖ < r := by rw [norm_sub_rev]; exact hz
  have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := norm_sub_le_norm_sub_add_norm_sub x z y
  have hr0 : r₀ = 2 * r := by ring
  have hyR : ‖x - y‖ ≤ R := by
    rw [norm_sub_rev]
    exact (dist_eq_norm y x ▸ Metric.mem_closedBall.mp (hR₀ hy)).trans (le_max_left R₀ r₀)
  exact ⟨by linarith, (norm_sub_le_norm_sub_add_norm_sub z x y).trans (by linarith)⟩

private lemma continuousOn_fderiv_planarPoissonGreenC {S : Set ℂ} {z : ℂ}
    (hzy : ∀ y ∈ S, z ≠ y) :
    ContinuousOn (fun y ↦ fderiv ℝ (fun w ↦ planarPoissonGreenC w y) z) S := by
  intro y hy
  have hrel : (fun w ↦ fderiv ℝ (fun u ↦ planarPoissonGreenC u w) z) =
      fun w ↦ -fderiv ℝ TauCeti.planarNewtonianKernel (z - w) :=
    funext fun w ↦ fderiv_planarPoissonGreenC_sub z w
  rw [hrel]
  have hcd : ContDiffAt ℝ 1 (fderiv ℝ TauCeti.planarNewtonianKernel) (z - y) :=
    (TauCeti.contDiffAt_planarNewtonianKernel (sub_ne_zero.mpr (hzy y hy))).fderiv_right
      (m := 1) le_rfl
  exact (hcd.continuousAt.comp (continuousAt_const.sub continuousAt_id)).neg.continuousWithinAt

private lemma continuousOn_second_fderiv_planarPoissonGreenC {S : Set ℂ} {x : ℂ}
    (hxy : ∀ y ∈ S, x ≠ y) :
    ContinuousOn
      (fun y ↦ fderiv ℝ (fun w ↦ fderiv ℝ (fun u ↦ planarPoissonGreenC u y) w) x) S := by
  intro y hy
  have hrel : (fun w ↦ fderiv ℝ (fun u ↦ fderiv ℝ (fun v ↦ planarPoissonGreenC v w) u) x) =
      fun w ↦ -fderiv ℝ (fderiv ℝ TauCeti.planarNewtonianKernel) (x - w) :=
    funext fun w ↦ fderiv_fderiv_planarPoissonGreenC_sub x w
  rw [hrel]
  have hcd : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ TauCeti.planarNewtonianKernel)) (x - y) :=
    ((TauCeti.contDiffAt_planarNewtonianKernel (sub_ne_zero.mpr (hxy y hy))).fderiv_right
      (m := 2) le_rfl).fderiv_right (m := 1) le_rfl
  exact (hcd.continuousAt.comp (continuousAt_const.sub continuousAt_id)).neg.continuousWithinAt

private lemma hasFDerivAt_planarNewtonianPotential_of_notMem_closure
    {S : Set ℂ} {g : ℂ → ℝ} {x : ℂ}
    (hS_meas : MeasurableSet S) (hS_bdd : Bornology.IsBounded S)
    (hg_int : IntegrableOn g S) (hx : x ∉ closure S) :
    ∃ r > 0, ∀ z ∈ Metric.ball x r,
      HasFDerivAt (planarNewtonianPotential S g)
        (∫ y in S, g y • fderiv ℝ (fun w ↦ planarPoissonGreenC w y) z) z := by
  obtain ⟨r, R, hr, _, hdist⟩ := exterior_ball_dist_bounds hS_bdd hx
  let G₁ : ℂ → ℂ → (ℂ →L[ℝ] ℝ) := fun z y ↦ fderiv ℝ (fun w ↦ planarPoissonGreenC w y) z
  let C₁ : ℝ := (2 * Real.pi * r)⁻¹
  refine ⟨r, hr, fun z₀ hz₀ ↦ ?_⟩
  have hne : ∀ z ∈ Metric.ball x r, ∀ y ∈ S, z ≠ y := fun z hz y hy ↦
    sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le hr (hdist z hz y hy).1))
  have hF_meas : ∀ z ∈ Metric.ball x r,
      AEStronglyMeasurable (fun y ↦ planarPoissonGreenC z y * g y) (volume.restrict S) := by
    intro z hz
    have hcont : ContinuousOn (fun y ↦ planarPoissonGreenC z y) S := by
      intro y hy
      have hc : ContinuousAt (fun w ↦ planarPoissonGreenC z w) y := by
        have hsymm : (fun w ↦ planarPoissonGreenC z w) = fun w ↦ planarPoissonGreenC w z :=
          funext fun w ↦ planarPoissonGreenC_comm z w
        rw [hsymm]
        exact (contDiffAt_planarPoissonGreenC_sub (hne z hz y hy).symm).continuousAt
      exact hc.continuousWithinAt
    exact (hcont.aestronglyMeasurable hS_meas).mul hg_int.aestronglyMeasurable
  have hF_int : IntegrableOn (fun y ↦ planarPoissonGreenC z₀ y * g y) S := by
    let C₀ : ℝ := (1 / (2 * Real.pi)) * max |Real.log r| |Real.log (r + R)|
    refine (hg_int.norm.const_mul C₀).mono' (hF_meas z₀ hz₀) ?_
    filter_upwards [ae_restrict_mem hS_meas] with y hy
    obtain ⟨hlo, hhi⟩ := hdist z₀ hz₀ y hy
    have hlog_lo : Real.log r ≤ Real.log ‖z₀ - y‖ := Real.log_le_log hr hlo
    have hlog_hi : Real.log ‖z₀ - y‖ ≤ Real.log (r + R) :=
      Real.log_le_log (lt_of_lt_of_le hr hlo) hhi
    have habs : |Real.log ‖z₀ - y‖| ≤ max |Real.log r| |Real.log (r + R)| :=
      abs_le.mpr
        ⟨by linarith [neg_abs_le (Real.log r), le_max_left |Real.log r| |Real.log (r + R)|],
          by linarith [le_abs_self (Real.log (r + R)),
            le_max_right |Real.log r| |Real.log (r + R)|]⟩
    rw [Real.norm_eq_abs, abs_mul, planarPoissonGreenC_def, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left habs (by positivity)) (norm_nonneg (g y))
  have hF'_meas : AEStronglyMeasurable (fun y ↦ g y • G₁ z₀ y) (volume.restrict S) :=
    hg_int.aestronglyMeasurable.smul
      ((continuousOn_fderiv_planarPoissonGreenC (hne z₀ hz₀)).aestronglyMeasurable hS_meas)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun z y ↦ g y • G₁ z y)
    (Metric.isOpen_ball.mem_nhds hz₀)
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz₀) hF_meas) hF_int hF'_meas ?_
    (hg_int.norm.const_mul C₁) ?_
  · filter_upwards [ae_restrict_mem hS_meas] with y hy z hz
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (norm_fderiv_planarPoissonGreenC_le hr (hdist z hz y hy).1) (abs_nonneg _)
  · filter_upwards [ae_restrict_mem hS_meas] with y hy z hz
    have hd1 : HasFDerivAt (fun w ↦ planarPoissonGreenC w y) (G₁ z y) z :=
      ((contDiffAt_planarPoissonGreenC_sub (hne z hz y hy)).differentiableAt
        (by norm_num)).hasFDerivAt
    have hmul : (fun w ↦ planarPoissonGreenC w y * g y) = fun w ↦ g y • planarPoissonGreenC w y :=
      funext fun w ↦ by simp [mul_comm]
    rw [hmul]
    exact hd1.const_smul (g y)

private lemma hasFDerivAt_fderiv_planarNewtonianPotential_of_notMem_closure
    {S : Set ℂ} {g : ℂ → ℝ} {x : ℂ}
    (hS_meas : MeasurableSet S) (hS_bdd : Bornology.IsBounded S)
    (hg_int : IntegrableOn g S) (hx : x ∉ closure S) :
    HasFDerivAt (fderiv ℝ (planarNewtonianPotential S g))
      (∫ y in S, g y • fderiv ℝ (fun w ↦ fderiv ℝ (fun u ↦ planarPoissonGreenC u y) w) x) x := by
  obtain ⟨r, R, hr, _, hdist⟩ := exterior_ball_dist_bounds hS_bdd hx
  let G₁ : ℂ → ℂ → (ℂ →L[ℝ] ℝ) := fun z y ↦ fderiv ℝ (fun w ↦ planarPoissonGreenC w y) z
  let G₂ : ℂ → ℂ → (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := fun z y ↦ fderiv ℝ (fun w ↦ G₁ w y) z
  let C₁ : ℝ := (2 * Real.pi * r)⁻¹
  obtain ⟨C₂, _, hC₂⟩ := exists_bound_second_fderiv_planarPoissonGreenC (R := r + R) hr
  have hne : ∀ z ∈ Metric.ball x r, ∀ y ∈ S, z ≠ y := fun z hz y hy ↦
    sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le hr (hdist z hz y hy).1))
  have hF₂_meas : ∀ z ∈ Metric.ball x r,
      AEStronglyMeasurable (fun y ↦ g y • G₁ z y) (volume.restrict S) := fun z hz ↦
    hg_int.aestronglyMeasurable.smul
      ((continuousOn_fderiv_planarPoissonGreenC (hne z hz)).aestronglyMeasurable hS_meas)
  have hF₂_int : IntegrableOn (fun y ↦ g y • G₁ x y) S := by
    refine (hg_int.norm.const_mul C₁).mono' (hF₂_meas x (Metric.mem_ball_self hr)) ?_
    filter_upwards [ae_restrict_mem hS_meas] with y hy
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (norm_fderiv_planarPoissonGreenC_le hr (hdist x (Metric.mem_ball_self hr) y hy).1)
      (abs_nonneg _)
  have hF₂'_meas : AEStronglyMeasurable (fun y ↦ g y • G₂ x y) (volume.restrict S) :=
    hg_int.aestronglyMeasurable.smul
      ((continuousOn_second_fderiv_planarPoissonGreenC
        (hne x (Metric.mem_ball_self hr))).aestronglyMeasurable hS_meas)
  have hder2 : HasFDerivAt (fun z ↦ ∫ y in S, g y • G₁ z y) (∫ y in S, g y • G₂ x y) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun z y ↦ g y • G₂ z y)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)) hF₂_meas)
      hF₂_int hF₂'_meas ?_ (hg_int.norm.const_mul C₂) ?_
    · filter_upwards [ae_restrict_mem hS_meas] with y hy z hz
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hC₂ z y (hdist z hz y hy).1 (hdist z hz y hy).2) (abs_nonneg _)
    · filter_upwards [ae_restrict_mem hS_meas] with y hy z hz
      have hcd1 : ContDiffAt ℝ 2 (fun w ↦ G₁ w y) z :=
        (contDiffAt_planarPoissonGreenC_sub (hne z hz y hy)).fderiv_right (m := 2) le_rfl
      exact (hcd1.differentiableAt (by norm_num)).hasFDerivAt.const_smul (g y)
  obtain ⟨r₁, hr₁, hder1⟩ :=
    hasFDerivAt_planarNewtonianPotential_of_notMem_closure hS_meas hS_bdd hg_int hx
  have hev : fderiv ℝ (planarNewtonianPotential S g) =ᶠ[𝓝 x] fun z ↦ ∫ y in S, g y • G₁ z y := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁)] with z hz
    exact (hder1 z hz).fderiv
  exact hder2.congr_of_eventuallyEq hev

private lemma laplacian_planarNewtonianPotential_eq_zero_of_measurable_notMem_closure
    {Ω : Set ℂ} {f : ℂ → ℝ} {x : ℂ}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hf_int : IntegrableOn f Ω) (hx : x ∉ closure Ω) :
    Laplacian.laplacian (planarNewtonianPotential Ω f) x = 0 := by
  have hd2 :=
    hasFDerivAt_fderiv_planarNewtonianPotential_of_notMem_closure hΩ_meas hΩ_bdd hf_int hx
  rw [TauCeti.laplacian_eq_traceL, hd2.fderiv]
  obtain ⟨r, R, hr, _, hdist_all⟩ := exterior_ball_dist_bounds hΩ_bdd hx
  obtain ⟨C₂, _, hC₂⟩ := exists_bound_second_fderiv_planarPoissonGreenC (R := r + R) hr
  let G₂ : ℂ → (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :=
    fun y ↦ fderiv ℝ (fun w ↦ fderiv ℝ (fun u ↦ planarPoissonGreenC u y) w) x
  have hdist : ∀ y ∈ Ω, r ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ r + R :=
    fun y hy ↦ hdist_all x (Metric.mem_ball_self hr) y hy
  have hne : ∀ y ∈ Ω, x ≠ y := fun y hy ↦
    sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le hr (hdist y hy).1))
  have hint_G₂ : IntegrableOn (fun y ↦ f y • G₂ y) Ω := by
    refine (hf_int.norm.const_mul C₂).mono'
      (hf_int.aestronglyMeasurable.smul
        ((continuousOn_second_fderiv_planarPoissonGreenC hne).aestronglyMeasurable hΩ_meas)) ?_
    filter_upwards [ae_restrict_mem hΩ_meas] with y hy
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC₂ x y (hdist y hy).1 (hdist y hy).2) (abs_nonneg _)
  rw [← TauCeti.traceL.integral_comp_comm hint_G₂]
  have hzero : ∀ y ∈ Ω, TauCeti.traceL (f y • G₂ y) = 0 := by
    intro y hy
    rw [map_smul, smul_eq_mul, ← TauCeti.laplacian_eq_traceL,
      laplacian_planarPoissonGreenC (hne y hy), mul_zero]
  exact setIntegral_eq_zero_of_forall_eq_zero hzero

/-- **Exterior harmonicity of the planar Newtonian potential**: for any bounded region $\Omega
\subseteq \mathbb{C}$, any integrable density $f$ on $\Omega$, and any point $x \notin
\overline{\Omega}$, the Newtonian potential satisfies $\Delta \mathcal{N}_\Omega[f](x) = 0$. -/
theorem laplacian_planarNewtonianPotential_eq_zero_of_notMem_closure
    {Ω : Set ℂ} {f : ℂ → ℝ} {x : ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hf_int : IntegrableOn f Ω) (hx : x ∉ closure Ω) :
    Laplacian.laplacian (planarNewtonianPotential Ω f) x = 0 := by
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp ((isClosed_closure.isOpen_compl).mem_nhds hx)
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_closedBall x
  let S : Set ℂ := (toMeasurable volume Ω ∩ Metric.closedBall x R₀) \ Metric.ball x r₀
  have hS_meas : MeasurableSet S :=
    ((measurableSet_toMeasurable volume Ω).inter Metric.isClosed_closedBall.measurableSet).diff
      Metric.isOpen_ball.measurableSet
  have hS_bdd : Bornology.IsBounded S :=
    Metric.isBounded_closedBall.subset (Set.sdiff_subset.trans Set.inter_subset_right)
  have hΩ_S : Ω ⊆ S := fun y hy ↦
    ⟨⟨subset_toMeasurable volume Ω hy, hR₀ hy⟩, fun hym ↦ hball₀ hym (subset_closure hy)⟩
  have hS_tm : S ⊆ toMeasurable volume Ω := Set.sdiff_subset.trans Set.inter_subset_left
  have hres : volume.restrict S = volume.restrict Ω := by
    refine le_antisymm ?_ (Measure.restrict_mono hΩ_S le_rfl)
    calc volume.restrict S ≤ volume.restrict (toMeasurable volume Ω) :=
          Measure.restrict_mono hS_tm le_rfl
      _ = volume.restrict Ω := Measure.restrict_toMeasurable hΩ_bdd.measure_lt_top.ne
  have hx_S : x ∉ closure S := by
    have hsub_compl : S ⊆ (Metric.ball x r₀)ᶜ := fun _ hy ↦ hy.2
    exact fun hxs ↦
      (closure_minimal hsub_compl Metric.isOpen_ball.isClosed_compl) hxs (Metric.mem_ball_self hr₀)
  have hf_S : IntegrableOn f S := by rw [IntegrableOn, hres]; exact hf_int
  have heq : planarNewtonianPotential Ω f = planarNewtonianPotential S f := by
    funext z; simp only [planarNewtonianPotential_def, hres]
  rw [heq]
  exact laplacian_planarNewtonianPotential_eq_zero_of_measurable_notMem_closure
    hS_meas hS_bdd hf_S hx_S

private lemma contDiff_bump_mul_of_contDiffOn {x : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Metric.closedBall x R)) (b : ContDiffBump x) (hb : b.rOut = R / 2) :
    ContDiff ℝ 2 (fun y ↦ b y * f y) ∧ HasCompactSupport (fun y ↦ b y * f y) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun y ↦ ?_, ?_⟩
  · by_cases hy : y ∈ Metric.ball x R
    · have hf_y : ContDiffAt ℝ 2 f y :=
        (hf.mono Metric.ball_subset_closedBall).contDiffAt (Metric.isOpen_ball.mem_nhds hy)
      exact (b.contDiff.contDiffAt).mul hf_y
    · have hy_out : y ∈ (Metric.closedBall x b.rOut)ᶜ := by
        rw [Set.mem_compl_iff, hb, Metric.mem_closedBall, dist_eq_norm]
        rw [Metric.mem_ball, dist_eq_norm] at hy
        linarith
      have hev : (fun z ↦ b z * f z) =ᶠ[𝓝 y] 0 := by
        filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hy_out] with z hz
        rw [Set.mem_compl_iff, Metric.mem_closedBall] at hz
        rw [b.zero_of_le_dist (le_of_not_ge hz), zero_mul, Pi.zero_apply]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x b.rOut) ?_
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hnot
    rw [Metric.mem_closedBall] at hnot
    exact hy (by rw [b.zero_of_le_dist (le_of_not_ge hnot), zero_mul])

private lemma planarNewtonianPotential_eq_univ_add_sdiff {Ω : Set ℂ} {f : ℂ → ℝ} {x : ℂ} {R : ℝ}
    (hR : 0 < R) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hR_sub : Metric.closedBall x R ⊆ Ω)
    (hf_int : IntegrableOn f Ω) (hf_cd : ContDiffOn ℝ 2 f (Metric.closedBall x R))
    (b : ContDiffBump x) (hb_in : b.rIn = R / 3) (hb_out : b.rOut = R / 2) :
    ∀ x' ∈ Metric.ball x (R / 4),
      planarNewtonianPotential Ω f x' =
        planarNewtonianPotential Set.univ (fun y ↦ b y * f y) x' +
          planarNewtonianPotential (Ω \ Metric.closedBall x (R / 3))
            (fun y ↦ (1 - b y) * f y) x' := by
  intro x' hx'
  rw [Metric.mem_ball, dist_eq_norm] at hx'
  let g : ℂ → ℝ := fun y ↦ b y * f y
  have hg_compl : ∀ y ∉ Ω, planarPoissonGreenC x' y * g y = 0 := by
    intro y hy
    have hnot_ball : y ∉ Metric.closedBall x b.rOut := fun hm ↦ by
      apply hy; apply hR_sub
      rw [hb_out, Metric.mem_closedBall, dist_eq_norm] at hm
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith
    rw [Metric.mem_closedBall] at hnot_ball
    simp only [g, b.zero_of_le_dist (le_of_not_ge hnot_ball), zero_mul, mul_zero]
  have huniv_eq : planarNewtonianPotential Set.univ g x' = planarNewtonianPotential Ω g x' := by
    rw [planarNewtonianPotential_def, planarNewtonianPotential_def, Measure.restrict_univ]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hg_compl).symm
  have hker_int_ball : IntegrableOn (fun y ↦ planarPoissonGreenC x' y) (Metric.closedBall x R) := by
    have heq : (fun y ↦ planarPoissonGreenC x' y) =
        fun y ↦ -TauCeti.planarNewtonianKernel (y - x') :=
      funext fun y ↦ by
        rw [planarPoissonGreenC_eq_neg_planarNewtonianKernel,
          TauCeti.planarNewtonianKernel_sub_comm]
    rw [heq]
    refine IntegrableOn.neg ?_
    have hmp := measurePreserving_add_right (volume : Measure ℂ) x'
    have hhemb := measurableEmbedding_addRight x'
    rw [← hmp.integrableOn_comp_preimage hhemb]
    have hcomp_eq : (fun z : ℂ ↦ TauCeti.planarNewtonianKernel ((z + x') - x')) =
        TauCeti.planarNewtonianKernel := funext fun z ↦ by rw [add_sub_cancel_right]
    rw [Function.comp_def, hcomp_eq]
    exact TauCeti.locallyIntegrable_planarNewtonianKernel.integrableOn_isCompact
      ((Homeomorph.addRight x').isCompact_preimage.mpr (isCompact_closedBall x R))
  have hf_int_ball : IntegrableOn (fun y ↦ planarPoissonGreenC x' y * f y) (Metric.closedBall x R)
    :=
    hker_int_ball.mul_continuousOn hf_cd.continuousOn (isCompact_closedBall x R)
  obtain ⟨R_ext, hR_ext⟩ := hΩ_bdd.subset_closedBall x
  have hdiff_meas : MeasurableSet (Ω \ Metric.closedBall x R) :=
    hΩ_open.measurableSet.diff Metric.isClosed_closedBall.measurableSet
  have hf_int_ext :
      IntegrableOn (fun y ↦ planarPoissonGreenC x' y * f y) (Ω \ Metric.closedBall x R) := by
    let C_ext : ℝ :=
      (1 / (2 * Real.pi)) * max |Real.log (3 * R / 4)| |Real.log (R / 4 + max R_ext R)|
    refine ((hf_int.mono_set Set.sdiff_subset).norm.const_mul C_ext).mono' ?_ ?_
    · have hmeas : Measurable (fun y ↦ planarPoissonGreenC x' y) := by
        rw [show (fun y ↦ planarPoissonGreenC x' y) =
            fun y ↦ (1 / (2 * Real.pi)) * Real.log ‖x' - y‖ from
          funext fun y ↦ planarPoissonGreenC_def x' y]
        exact measurable_const.mul
          (Real.measurable_log.comp (continuous_const.sub continuous_id).norm.measurable)
      exact hmeas.aestronglyMeasurable.mul (hf_int.mono_set Set.sdiff_subset).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hdiff_meas] with y hy
      have hyR : R < ‖y - x‖ :=
        lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy.2)
      have hy_hi : ‖y - x‖ ≤ max R_ext R :=
        (dist_eq_norm y x ▸ Metric.mem_closedBall.mp (hR_ext hy.1)).trans (le_max_left R_ext R)
      have hlo : 3 * R / 4 ≤ ‖x' - y‖ := by
        have htri : ‖y - x‖ ≤ ‖y - x'‖ + ‖x' - x‖ := norm_sub_le_norm_sub_add_norm_sub y x' x
        rw [norm_sub_rev y x'] at htri; linarith
      have hhi : ‖x' - y‖ ≤ R / 4 + max R_ext R := by
        calc ‖x' - y‖ ≤ ‖x' - x‖ + ‖x - y‖ := norm_sub_le_norm_sub_add_norm_sub x' x y
          _ = ‖x' - x‖ + ‖y - x‖ := by rw [norm_sub_rev x y]
          _ ≤ R / 4 + max R_ext R := by linarith
      have habs : |Real.log ‖x' - y‖| ≤
          max |Real.log (3 * R / 4)| |Real.log (R / 4 + max R_ext R)| :=
        abs_le.mpr
          ⟨by linarith [neg_abs_le (Real.log (3 * R / 4)),
                Real.log_le_log (by positivity : (0 : ℝ) < 3 * R / 4) hlo,
                le_max_left |Real.log (3 * R / 4)| |Real.log (R / 4 + max R_ext R)|],
            by linarith [le_abs_self (Real.log (R / 4 + max R_ext R)),
                Real.log_le_log (lt_of_lt_of_le (by positivity : (0 : ℝ) < 3 * R / 4) hlo) hhi,
                le_max_right |Real.log (3 * R / 4)| |Real.log (R / 4 + max R_ext R)|]⟩
      rw [Real.norm_eq_abs, abs_mul, planarPoissonGreenC_def, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left habs (by positivity)) (norm_nonneg (f y))
  have hf_int_all : IntegrableOn (fun y ↦ planarPoissonGreenC x' y * f y) Ω := by
    rw [← Set.union_sdiff_cancel hR_sub]; exact hf_int_ball.union hf_int_ext
  have hg_int_all : IntegrableOn (fun y ↦ planarPoissonGreenC x' y * g y) Ω := by
    refine hf_int_all.norm.mono' ?_ ?_
    · exact (hf_int_all.aestronglyMeasurable.mul b.continuous.aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun y ↦ by dsimp only [g, Pi.mul_apply]; ring)
    · filter_upwards with y; dsimp only [g]
      rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg b.nonneg]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg (f y)) (b.le_one (x := y)))
        (norm_nonneg (planarPoissonGreenC x' y))
  rw [huniv_eq, ← sub_eq_iff_eq_add', planarNewtonianPotential_def, planarNewtonianPotential_def,
    ← integral_sub hf_int_all hg_int_all]
  have hsub_fn : (fun y ↦ planarPoissonGreenC x' y * f y - planarPoissonGreenC x' y * g y) =
      fun y ↦ planarPoissonGreenC x' y * ((1 - b y) * f y) :=
    funext fun y ↦ by dsimp only [g]; ring
  rw [hsub_fn, planarNewtonianPotential_def]
  have hsub_r3 : Metric.closedBall x (R / 3) ⊆ Ω := fun y hy ↦ hR_sub (by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢; linarith)
  have hdiff_int : IntegrableOn (fun y ↦ planarPoissonGreenC x' y * ((1 - b y) * f y)) Ω := by
    refine (hf_int_all.sub hg_int_all).congr_fun (fun y _ ↦ ?_) hΩ_open.measurableSet
    dsimp only [g, Pi.sub_apply]; ring
  have hint_union := setIntegral_union disjoint_sdiff_right
    (hΩ_open.measurableSet.diff Metric.isClosed_closedBall.measurableSet)
    (hdiff_int.mono_set hsub_r3) (hdiff_int.mono_set Set.sdiff_subset)
  rw [Set.union_sdiff_cancel hsub_r3] at hint_union
  have hzero_ball : ∫ y in Metric.closedBall x (R / 3),
      planarPoissonGreenC x' y * ((1 - b y) * f y) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
      rw [b.one_of_mem_closedBall (hb_in ▸ hy), sub_self, zero_mul, mul_zero]
  rw [hint_union, hzero_ball, zero_add]

private lemma laplacian_congr_eventuallyEq {u v : ℂ → ℝ} {x : ℂ} (h : u =ᶠ[𝓝 x] v) :
    Laplacian.laplacian u x = Laplacian.laplacian v x := by
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL]
  congr 1
  exact (h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)

private lemma laplacian_add_of_contDiff {u v : ℂ → ℝ} {x : ℂ}
    (hu : ContDiff ℝ 2 u) (hv1 : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ v z)
    (hv2 : DifferentiableAt ℝ (fderiv ℝ v) x) :
    Laplacian.laplacian (u + v) x = Laplacian.laplacian u x + Laplacian.laplacian v x := by
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
    ← map_add]
  congr 1
  have hu1 : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ u z :=
    Filter.Eventually.of_forall fun z ↦ (hu.differentiable (by norm_num)) z
  have hf1 : fderiv ℝ (u + v) =ᶠ[𝓝 x] fderiv ℝ u + fderiv ℝ v := by
    filter_upwards [hu1, hv1] with z hzu hzv
    exact fderiv_add hzu hzv
  have hu2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_right (m := 1) le_rfl).differentiable (by norm_num)) x
  rw [hf1.fderiv_eq (𝕜 := ℝ), fderiv_add hu2 hv2]

/-- **Classical interior Poisson equation** $\Delta \mathcal{N}_\Omega[f](x) = f(x)$: for any
bounded open set $\Omega \subseteq \mathbb{C}$, any integrable density $f$ on $\Omega$, and any
interior point $x \in \Omega$ at which $f$ is $C^2$, the Newtonian potential satisfies
$\Delta \mathcal{N}_\Omega[f](x) = f(x)$. -/
theorem laplacian_planarNewtonianPotential_of_mem
    {Ω : Set ℂ} {f : ℂ → ℝ} {x : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hf_int : IntegrableOn f Ω) (hx : x ∈ Ω) (hf_cd : ContDiffAt ℝ 2 f x) :
    Laplacian.laplacian (planarNewtonianPotential Ω f) x = f x := by
  obtain ⟨u, hu, p, hp⟩ := contDiffWithinAt_nat.mp hf_cd
  rw [insert_eq_of_mem (Set.mem_univ x), nhdsWithin_univ] at hu
  obtain ⟨R, hR, hR_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (Filter.inter_mem hu (hΩ_open.mem_nhds hx))
  have hR_u : Metric.closedBall x R ⊆ u := hR_sub.trans inter_subset_left
  have hR_Ω : Metric.closedBall x R ⊆ Ω := hR_sub.trans inter_subset_right
  have hf_cball : ContDiffOn ℝ 2 f (Metric.closedBall x R) := hp.contDiffOn.mono hR_u
  let b : ContDiffBump x := ⟨R / 3, R / 2, by positivity, by linarith⟩
  let g : ℂ → ℝ := fun y ↦ b y * f y
  let S : Set ℂ := Ω \ Metric.closedBall x (R / 3)
  let h : ℂ → ℝ := fun y ↦ (1 - b y) * f y
  obtain ⟨hg_cd, hg_supp⟩ := contDiff_bump_mul_of_contDiffOn hR hf_cball b rfl
  have hS_meas : MeasurableSet S :=
    hΩ_open.measurableSet.diff Metric.isClosed_closedBall.measurableSet
  have hS_bdd : Bornology.IsBounded S := hΩ_bdd.subset Set.sdiff_subset
  have hh_int : IntegrableOn h S := by
    refine (hf_int.mono_set Set.sdiff_subset).norm.mono'
      (((continuous_const.sub b.continuous).aestronglyMeasurable).mul
        (hf_int.mono_set Set.sdiff_subset).aestronglyMeasurable) ?_
    filter_upwards with y
    dsimp only [h]
    rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr b.le_one)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [b.nonneg (x := y)])
  have hx_not : x ∉ closure S := by
    rw [Metric.mem_closure_iff]
    push Not
    refine ⟨R / 3, by positivity, fun y hy ↦ ?_⟩
    by_contra! hlt
    exact hy.2 (Metric.mem_closedBall.mpr (dist_comm x y ▸ hlt.le))
  have hev : planarNewtonianPotential Ω f =ᶠ[𝓝 x]
      planarNewtonianPotential Set.univ g + planarNewtonianPotential S h := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : 0 < R / 4))]
      with x' hx'
    exact planarNewtonianPotential_eq_univ_add_sdiff
      hR hΩ_open hΩ_bdd hR_Ω hf_int hf_cball b rfl rfl x' hx'
  have hlap_eq : Laplacian.laplacian (planarNewtonianPotential Ω f) x =
      Laplacian.laplacian (planarNewtonianPotential Set.univ g +
        planarNewtonianPotential S h) x :=
    laplacian_congr_eventuallyEq hev
  have hu_cd : ContDiff ℝ 2 (planarNewtonianPotential Set.univ g) :=
    contDiff_planarNewtonianPotential_univ hg_cd hg_supp
  have hd_v2 : DifferentiableAt ℝ (fderiv ℝ (planarNewtonianPotential S h)) x :=
    (hasFDerivAt_fderiv_planarNewtonianPotential_of_notMem_closure
      hS_meas hS_bdd hh_int hx_not).differentiableAt
  obtain ⟨r₁, hr₁, hder_v1⟩ :=
    hasFDerivAt_planarNewtonianPotential_of_notMem_closure hS_meas hS_bdd hh_int hx_not
  have hv_ev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ (planarNewtonianPotential S h) z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁)] with z hz
    exact (hder_v1 z hz).differentiableAt
  rw [hlap_eq, laplacian_add_of_contDiff hu_cd hv_ev hd_v2,
    laplacian_planarNewtonianPotential_univ hg_cd hg_supp,
    laplacian_planarNewtonianPotential_eq_zero_of_notMem_closure hS_bdd hh_int hx_not, add_zero]
  dsimp only [g]
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), one_mul]

end ComplexPoissonEquations

/-! ### Section 2: Euclidean Poisson Equations via `toComplexLinearIsometryEquiv` -/

section EuclideanPoissonEquations

private lemma integrableOn_comp_toComplex_symm
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IntegrableOn f Ω) :
    IntegrableOn (f ∘ toComplexLinearIsometryEquiv.symm)
      (toComplexLinearIsometryEquiv '' Ω) := by
  let e := toComplexLinearIsometryEquiv
  have hmp : MeasurePreserving e.symm volume volume := e.symm.measurePreserving
  have hemb : MeasurableEmbedding e.symm :=
    e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hpre : e.symm ⁻¹' Ω = e '' Ω := Set.ext fun w ↦
    ⟨fun hw ↦ ⟨e.symm w, hw, e.apply_symm_apply w⟩,
      fun ⟨z, hz, hzw⟩ ↦ by rw [Set.mem_preimage, ← hzw, e.symm_apply_apply]; exact hz⟩
  rw [← hpre]
  exact (hmp.integrableOn_comp_preimage hemb).mpr hf

/-- **Euclidean exterior harmonicity of the planar Newtonian potential**: for any bounded region
$\Omega \subseteq \mathbb{R}^2$, any integrable density $f$ on $\Omega$, and any point $x \notin
\overline{\Omega}$, $\Delta \mathcal{N}_\Omega[f](x) = 0$. -/
theorem laplacian_planarNewtonianPotentialE_eq_zero_of_notMem_closure
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hΩ_bdd : Bornology.IsBounded Ω) (hf_int : IntegrableOn f Ω) (hx : x ∉ closure Ω) :
    Laplacian.laplacian (planarNewtonianPotentialE Ω f) x = 0 := by
  let e := toComplexLinearIsometryEquiv
  have hcomp : planarNewtonianPotentialE Ω f =
      (planarNewtonianPotential (e '' Ω) (f ∘ e.symm)) ∘ e :=
    funext fun z ↦ planarNewtonianPotentialE_eq_planarNewtonianPotential Ω f z
  rw [hcomp, TauCeti.laplacian_comp_linearIsometryEquiv_right e, Function.comp_apply]
  have hΩ'_bdd : Bornology.IsBounded (e '' Ω) :=
    hΩ_bdd.image (e.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)
  have hx' : e x ∉ closure (e '' Ω) := by
    have himg : (e '' Ω) = (e.toHomeomorph '' Ω) := rfl
    rw [himg, ← e.toHomeomorph.image_closure]
    rintro ⟨y, hy, hyx⟩
    exact hx (e.injective hyx ▸ hy)
  exact laplacian_planarNewtonianPotential_eq_zero_of_notMem_closure
    hΩ'_bdd (integrableOn_comp_toComplex_symm hf_int) hx'

/-- **Euclidean classical interior Poisson equation** $\Delta \mathcal{N}_\Omega[f](x) = f(x)$:
for any bounded open set $\Omega \subseteq \mathbb{R}^2$, any integrable density $f$ on $\Omega$,
and any interior point $x \in \Omega$ at which $f$ is $C^2$,
$\Delta \mathcal{N}_\Omega[f](x) = f(x)$. -/
theorem laplacian_planarNewtonianPotentialE_of_mem
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hf_int : IntegrableOn f Ω) (hx : x ∈ Ω) (hf_cd : ContDiffAt ℝ 2 f x) :
    Laplacian.laplacian (planarNewtonianPotentialE Ω f) x = f x := by
  let e := toComplexLinearIsometryEquiv
  have hcomp : planarNewtonianPotentialE Ω f =
      (planarNewtonianPotential (e '' Ω) (f ∘ e.symm)) ∘ e :=
    funext fun z ↦ planarNewtonianPotentialE_eq_planarNewtonianPotential Ω f z
  rw [hcomp, TauCeti.laplacian_comp_linearIsometryEquiv_right e, Function.comp_apply]
  have hΩ'_open : IsOpen (e '' Ω) := e.toHomeomorph.isOpenMap Ω hΩ_open
  have hΩ'_bdd : Bornology.IsBounded (e '' Ω) :=
    hΩ_bdd.image (e.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)
  have hx' : e x ∈ e '' Ω := Set.mem_image_of_mem e hx
  have hf'_cd : ContDiffAt ℝ 2 (f ∘ e.symm) (e x) := by
    have hcd_symm : ContDiffAt ℝ 2 e.symm (e x) :=
      e.symm.toContinuousLinearEquiv.contDiff.contDiffAt
    have hf_cd' : ContDiffAt ℝ 2 f (e.symm (e x)) := by
      rw [e.symm_apply_apply]
      exact hf_cd
    exact hf_cd'.comp (e x) hcd_symm
  rw [laplacian_planarNewtonianPotential_of_mem
      hΩ'_open hΩ'_bdd (integrableOn_comp_toComplex_symm hf_int) hx' hf'_cd,
    Function.comp_apply, e.symm_apply_apply]

end EuclideanPoissonEquations

end Papers.arxiv_2208_10443
