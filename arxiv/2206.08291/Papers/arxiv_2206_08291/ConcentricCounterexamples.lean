module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youchan Kim, Pilsoo Shin, "A geometric
   result for composite materials with $C^{1,\gamma}$-boundaries", arXiv:2206.08291 (v1),
   https://arxiv.org/abs/2206.08291. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08291.Defs
public import PaperLib.Analysis.PDE.LiNirenbergComposite

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Curved Composite Inclusion Witnesses and Statement Discrepancy Counterexamples

This module establishes genuinely curved Euclidean disk and two-phase composite
$(C^{1,\gamma}, R, \theta)$-domain witnesses in $\mathbb{R}^2$ for Kim and Shin
(`arXiv:2206.08291v1`), and constructs explicit counterexamples for two statement discrepancies in
the preprint:

1. **Curved Euclidean disks (`isC1GammaDomain_ball_two`)**: every disk $B_{\mathrm{rad}}(x_0)$ in
   $\mathbb{R}^2$ of radius $\mathrm{rad} \ge 1$ is a $(C^{1,\gamma}, r_0, \theta)$-domain for all
   $\gamma \in (0, 1]$, $r_0 \in (0, 1/2]$, and $\theta \ge 4$.
2. **Curved composite $(C^{1,\gamma}, 80 R, \theta)$-domain witnesses**: concentric, interface, and
   boundary disk inclusions in $\mathbb{R}^2$ across the headline scale threshold
   $R_0(2, \gamma, \theta, \tau) \le 1/320$.
3. **Counterexample to Equation (1.6) of Theorem 1.3 under $B_R \not\subset W_0$
   (`not_main_theorem1_mmm5600_of_not_subset_W0`)**: on the concentric composite domain
   $U = B_4(0)$, $U_1 = B_1(0)$, $B_R(0) \subset W_1 = B_1(0)$ satisfies $B_R(0) \not\subset W_0$,
   yet no slab stratification in $B_R(0)$ can have an interior interface point
   $(\varphi_k(0'), 0') \in B_R(0)$ for $k \in \{-m, \dots, l\}$ as $W_0 \cap B_R(0) = \emptyset$
   (whereas Step 3 of the proof uses $\forall j,\, B_R \not\subset W_j$).
4. **Counterexample to Corollary 1.5 under rank-one Legendre–Hadamard ellipticity
   (`not_corollary_1_5_of_rankOneLegendreHadamard`)**: on $(B_4(0), \{B_1(0)\})$ in $\mathbb{R}^2$
   with $N = 2$, a piecewise-constant jump tensor $A$ satisfying global rank-one Legendre–Hadamard
   ellipticity (rather than the strong Legendre ellipticity of Li and Nirenberg, *Comm. Pure Appl.
   Math.* **56** (2003), Theorem 1.1) admits high-degree transmission modes
   $u_m \in W^{1,2}(B_4(0); \mathbb{R}^2)$ with uniformly bounded $L^2$-norm and unbounded interior
   gradients as $m \to \infty$.

## Main declarations

* `Papers.arxiv_2206_08291.isC1GammaDomain_ball_two`
* `Papers.arxiv_2206_08291.radiusR0_le_one_div_320`
* `Papers.arxiv_2206_08291.concentricCompositeU`,
  `Papers.arxiv_2206_08291.concentricCompositeSub`,
  `Papers.arxiv_2206_08291.isOpen_concentricCompositeU`,
  `Papers.arxiv_2206_08291.isCompositeC1GammaDomain_concentric`,
  `Papers.arxiv_2206_08291.isCompositeC1GammaDomain_concentric_of_le_radiusR0`
* `Papers.arxiv_2206_08291.interfaceCompositeU`,
  `Papers.arxiv_2206_08291.interfaceCompositeSub`,
  `Papers.arxiv_2206_08291.isCompositeC1GammaDomain_interface`,
  `Papers.arxiv_2206_08291.interfaceComposite_origin_properties`,
  `Papers.arxiv_2206_08291.boundaryCompositeU`,
  `Papers.arxiv_2206_08291.boundaryCompositeSub`,
  `Papers.arxiv_2206_08291.isCompositeC1GammaDomain_boundary`
* `Papers.arxiv_2206_08291.not_main_theorem1_mmm5600_of_not_subset_W0`
* `Papers.arxiv_2206_08291.concentricJumpTensor`,
  `Papers.arxiv_2206_08291.isRankOneLegendreHadamard_concentricJumpTensor`,
  `Papers.arxiv_2206_08291.not_isStronglyLegendreElliptic_concentricJumpTensor`,
  `Papers.arxiv_2206_08291.isHolderBoundedOn_concentricJumpTensor`,
  `Papers.arxiv_2206_08291.concentricWaveFn`,
  `Papers.arxiv_2206_08291.exists_concentricWaveFn_w1p_zero_flux`,
  `Papers.arxiv_2206_08291.not_uniform_grad_bound_concentricJumpTensor`,
  `Papers.arxiv_2206_08291.not_corollary_1_5_of_rankOneLegendreHadamard`

## Source correspondence

* `arXiv:2206.08291v1`:
  * Definition 1.1 (Section 1): `isC1GammaDomain_ball_two`.
  * Definition 1.2 (Section 1): `isCompositeC1GammaDomain_concentric`,
    `isCompositeC1GammaDomain_interface`, `isCompositeC1GammaDomain_boundary`.
  * Theorem 1.3, Equation (1.6) (Section 1 & Section 4):
    `not_main_theorem1_mmm5600_of_not_subset_W0`.
  * Corollary 1.5 (Section 1): `not_corollary_1_5_of_rankOneLegendreHadamard`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_08291

open Filter MeasureTheory Metric Set Matrix EuclideanGeometry TopologicalSpace
open scoped BigOperators ContDiff Distributions InnerProductSpace Topology

/-! ### 1. Curved Euclidean Disks as $(C^{1,\gamma}, r_0, \theta)$-Domains in $\mathbb{R}^2$ -/

section CurvedDisk

private lemma norm_fin_one (w' : EuclideanSpace ℝ (Fin 1)) : ‖w'‖ = |w' 0| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]

private lemma dist_fin_one (u' v' : EuclideanSpace ℝ (Fin 1)) :
    dist u' v' = |u' 0 - v' 0| := by
  rw [dist_eq_norm, norm_fin_one, PiLp.sub_apply]

private lemma norm_sq_two (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq v
  rw [Fin.sum_univ_two] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

private def diskChartFrame (v₁ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![v₁ 0, v₁ 1], ![-v₁ 1, v₁ 0]]

private lemma diskChartFrame_mem_specialOrthogonalGroup {v₁ : EuclideanSpace ℝ (Fin 2)}
    (hv₁ : ‖v₁‖ = 1) :
    diskChartFrame v₁ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  have hsq : v₁ 0 ^ 2 + v₁ 1 ^ 2 = 1 := by
    have h := norm_sq_two v₁; rw [hv₁, one_pow] at h; exact h.symm
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diskChartFrame, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  · rw [diskChartFrame, Matrix.det_fin_two]; simp; linarith

private lemma four_fifths_rad_le_sqrt {rad t : ℝ} (hrad : 1 ≤ rad) (ht : |t| ≤ rad / 2) :
    (4 / 5) * rad ≤ Real.sqrt (rad ^ 2 - t ^ 2) ∧ 0 < rad ^ 2 - t ^ 2 := by
  have h16 : ((4 / 5) * rad) ^ 2 ≤ rad ^ 2 - t ^ 2 := by
    nlinarith [sq_abs t, abs_nonneg t, ht, hrad]
  refine ⟨?_, by nlinarith [hrad]⟩
  calc
    (4 / 5) * rad = Real.sqrt (((4 / 5) * rad) ^ 2) := (Real.sqrt_sq (by linarith)).symm
    _ ≤ Real.sqrt (rad ^ 2 - t ^ 2) := Real.sqrt_le_sqrt h16

private lemma diskSlope_hasDerivAt {rad t : ℝ} (hpos : 0 < rad ^ 2 - t ^ 2) :
    HasDerivAt (fun x : ℝ ↦ x / Real.sqrt (rad ^ 2 - x ^ 2))
      (rad ^ 2 / Real.sqrt (rad ^ 2 - t ^ 2) ^ 3) t := by
  let s := Real.sqrt (rad ^ 2 - t ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = rad ^ 2 - t ^ 2 := Real.sq_sqrt hpos.le
  have hmul : HasDerivAt (fun x : ℝ ↦ x * x) (1 * t + t * 1) t :=
    (hasDerivAt_id' t).mul (hasDerivAt_id' t)
  have hinner : HasDerivAt (fun x : ℝ ↦ rad ^ 2 - x ^ 2) (0 - (1 * t + t * 1)) t :=
    ((hasDerivAt_const t (rad ^ 2)).sub hmul).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp; ring)
  have hsqrt := hinner.sqrt hpos.ne'
  have hquot := ((hasDerivAt_id' t).div hsqrt hs_pos.ne').congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  refine hquot.congr_deriv ?_
  have hs_ne : s ≠ 0 := hs_pos.ne'
  field_simp [hs_ne]
  nlinarith [hs_sq]

private lemma diskCap_c1GammaOn {rad γ r₀ : ℝ} (hrad : 1 ≤ rad) (hγ : γ ∈ Ioc 0 1)
    (hr₀ : r₀ ∈ Ioc 0 (1 / 2)) (y_norm : ℝ) (hy_dist : |y_norm - rad| < r₀) :
    let ψ : EuclideanSpace ℝ (Fin (2 - 1)) → ℝ :=
      fun w' ↦ y_norm - Real.sqrt (rad ^ 2 - (w' 0) ^ 2)
    IsC1GammaOn γ ψ (ball 0 r₀) ∧ c1GammaNormOn γ ψ (ball 0 r₀) ≤ 4 := by
  intro ψ
  let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hball_coord : ∀ w' ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) r₀,
      |w' 0| < r₀ ∧ (4 / 5) * rad ≤ Real.sqrt (rad ^ 2 - (w' 0) ^ 2) ∧
        0 < rad ^ 2 - (w' 0) ^ 2 := by
    intro w' hw'
    have hw0 : |w' 0| < r₀ := by simpa [mem_ball_zero_iff, norm_fin_one] using hw'
    exact ⟨hw0, four_fifths_rad_le_sqrt hrad (by linarith [hr₀.2, hrad])⟩
  have hcd : ContDiffOn ℝ 1 ψ (ball 0 r₀) := by
    have hquad : ContDiffOn ℝ 1 (fun w' : EuclideanSpace ℝ (Fin 1) ↦ rad ^ 2 - (w' 0) ^ 2)
        (ball 0 r₀) :=
      (contDiff_const.sub (π₀.contDiff.pow 2)).contDiffOn
    exact contDiffOn_const.sub (hquad.sqrt fun w' hw' ↦ (hball_coord w' hw').2.2.ne')
  have hgrad_eq : ∀ w' ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) r₀,
      tangentialGrad ψ w' 0 = w' 0 / Real.sqrt (rad ^ 2 - (w' 0) ^ 2) := by
    intro w' hw'
    have hpos := (hball_coord w' hw').2.2
    have hπ_fd : HasFDerivAt (fun u' : EuclideanSpace ℝ (Fin 1) ↦ u' 0) π₀ w' := π₀.hasFDerivAt
    have h1 : HasFDerivAt (fun u' : EuclideanSpace ℝ (Fin 1) ↦ rad ^ 2 - (u' 0) ^ 2)
        (0 - (w' 0 • π₀ + w' 0 • π₀)) w' :=
      ((hasFDerivAt_const (rad ^ 2) w').sub (hπ_fd.mul hπ_fd)).congr_of_eventuallyEq
        (Eventually.of_forall fun u' ↦ by dsimp; ring)
    have h2 : HasFDerivAt ψ
        (0 - (1 / (2 * Real.sqrt (rad ^ 2 - (w' 0) ^ 2))) •
          (0 - (w' 0 • π₀ + w' 0 • π₀))) w' :=
      ((hasFDerivAt_const y_norm w').sub (h1.sqrt hpos.ne')).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [tangentialGrad_apply, h2.fderiv]
    have hπ : π₀ (EuclideanSpace.single 0 1) = 1 := by simp [π₀]
    have hs_ne : Real.sqrt (rad ^ 2 - (w' 0) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [sub_apply, zero_apply, smul_apply, add_apply, hπ, smul_eq_mul]
    field_simp [hs_ne]
    ring
  have hsup_val : ∀ w' ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) r₀, |ψ w'| ≤ 3 / 4 := by
    intro w' hw'
    obtain ⟨hw0, _, hpos⟩ := hball_coord w' hw'
    let s := Real.sqrt (rad ^ 2 - (w' 0) ^ 2)
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = rad ^ 2 - (w' 0) ^ 2 := Real.sq_sqrt hpos.le
    have hw_sq : (w' 0) ^ 2 ≤ 1 / 4 := by
      have h12 : |w' 0| ≤ 1 / 2 := by linarith [hr₀.2]
      nlinarith [abs_nonneg (w' 0), sq_abs (w' 0), h12]
    have hrad_sub_nonneg : 0 ≤ rad - s := by nlinarith [hs_sq, sq_nonneg (w' 0), hrad, hs_nonneg]
    have hrad_sub_le : rad - s ≤ 1 / 4 := by nlinarith [hs_sq, hw_sq, hrad, hs_nonneg]
    have hsplit : ψ w' = (y_norm - rad) + (rad - s) := by dsimp [ψ, s]; ring
    rw [hsplit]
    calc
      |(y_norm - rad) + (rad - s)| ≤ |y_norm - rad| + |rad - s| := abs_add_le _ _
      _ ≤ 1 / 2 + 1 / 4 := by rw [abs_of_nonneg hrad_sub_nonneg]; linarith [hy_dist, hr₀.2]
      _ = 3 / 4 := by norm_num
  have hsup_grad : ∀ w' ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) r₀,
      ‖tangentialGrad ψ w'‖ ≤ 5 / 8 := by
    intro w' hw'
    obtain ⟨hw0, hsqrt, hpos⟩ := hball_coord w' hw'
    rw [norm_fin_one, hgrad_eq w' hw', abs_div,
      abs_of_pos (Real.sqrt_pos.mpr hpos), div_le_iff₀ (Real.sqrt_pos.mpr hpos)]
    linarith [hr₀.2, hrad]
  have hhld_grad : ∀ u' ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) r₀,
      ∀ v' ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) r₀,
        ‖tangentialGrad ψ u' - tangentialGrad ψ v'‖ ≤ 2 * dist u' v' ^ γ := by
    intro u' hu' v' hv'
    let I : Set ℝ := Icc (-(rad / 2)) (rad / 2)
    let g : ℝ → ℝ := fun x ↦ x / Real.sqrt (rad ^ 2 - x ^ 2)
    have hmemI : ∀ w' ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) r₀, w' 0 ∈ I := fun w' hw' ↦
      abs_le.mp (by linarith [(hball_coord w' hw').1, hr₀.2, hrad])
    have hderivI : ∀ t ∈ I,
        HasDerivWithinAt g (rad ^ 2 / Real.sqrt (rad ^ 2 - t ^ 2) ^ 3) I t := fun t ht ↦
      (diskSlope_hasDerivAt (four_fifths_rad_le_sqrt hrad (abs_le.mpr ht)).2).hasDerivWithinAt
    have hboundI : ∀ t ∈ I, ‖rad ^ 2 / Real.sqrt (rad ^ 2 - t ^ 2) ^ 3‖ ≤ 2 := by
      intro t ht
      obtain ⟨hs_lb, _⟩ := four_fifths_rad_le_sqrt hrad (abs_le.mpr ht)
      have hs_pos : 0 < Real.sqrt (rad ^ 2 - t ^ 2) := by linarith
      have hc1 : ((4 / 5) * rad) ^ 3 ≤ Real.sqrt (rad ^ 2 - t ^ 2) ^ 3 :=
        pow_le_pow_left₀ (by linarith) hs_lb 3
      have hrad_cube : rad ^ 2 ≤ rad ^ 3 := by nlinarith [hrad]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (pow_pos hs_pos 3)]
      nlinarith [hrad]
    have hmvt : |g (u' 0) - g (v' 0)| ≤ 2 * |u' 0 - v' 0| := by
      simpa [Real.norm_eq_abs] using
        (convex_Icc (-(rad / 2)) (rad / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
          hderivI hboundI (hmemI v' hv') (hmemI u' hu')
    rw [norm_fin_one, PiLp.sub_apply, hgrad_eq u' hu', hgrad_eq v' hv']
    by_cases huv : u' = v'
    · subst huv; simp [Real.zero_rpow hγ.1.ne']
    · have hd_pos : 0 < dist u' v' := dist_pos.mpr huv
      have hd_le_one : dist u' v' ≤ 1 := by
        rw [dist_fin_one]
        linarith [abs_sub (u' 0) (v' 0), (hball_coord u' hu').1, (hball_coord v' hv').1, hr₀.2]
      have hrpow : dist u' v' ≤ dist u' v' ^ γ := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le_one hγ.2
      rw [← dist_fin_one] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left hrpow zero_le_two)
  have hc1g : IsC1GammaOn γ ψ (ball 0 r₀) :=
    (isC1GammaOn_def γ ψ (ball 0 r₀)).mpr
      ⟨hcd, ⟨3 / 4, by norm_num, hsup_val⟩, ⟨5 / 8, by norm_num, hsup_grad⟩,
        ⟨2, by norm_num, hhld_grad⟩⟩
  refine ⟨hc1g, ?_⟩
  have hb0 : supNormOn ψ (ball 0 r₀) ≤ 3 / 4 :=
    supNormOn_le_of_forall (by norm_num) fun w' hw' ↦ by
      simpa [Real.norm_eq_abs] using hsup_val w' hw'
  have hb1 : gradSupNormOn ψ (ball 0 r₀) ≤ 5 / 8 :=
    gradSupNormOn_le_of_forall (by norm_num) hsup_grad
  have hb2 : gradHolderSeminormOn γ ψ (ball 0 r₀) ≤ 2 :=
    gradHolderSeminormOn_le_of_forall (by norm_num) hhld_grad
  linarith [c1GammaNormOn_def γ ψ (ball 0 r₀)]

/-- Every Euclidean disk `ball x₀ rad ⊆ ℝ²` of radius `1 ≤ rad` is a `(C^{1,γ}, r₀, θ)`-domain
for all `γ ∈ (0, 1]`, `r₀ ∈ (0, 1 / 2]`, and `4 ≤ θ`. -/
theorem isC1GammaDomain_ball_two (x₀ : EuclideanSpace ℝ (Fin 2)) {rad γ r₀ θ : ℝ}
    (hrad : 1 ≤ rad) (hγ : γ ∈ Ioc 0 1) (hr₀ : r₀ ∈ Ioc 0 (1 / 2)) (hθ : 4 ≤ θ) :
    IsC1GammaDomain 2 γ r₀ θ (ball x₀ rad) := by
  suffices hzero : IsC1GammaDomain 2 γ r₀ 4 (ball 0 rad) by
    have hshift : (x₀ + ·) '' ball (0 : EuclideanSpace ℝ (Fin 2)) rad = ball x₀ rad := by
      ext z
      exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ by simpa [mem_ball, dist_eq_norm] using hu,
        fun hz ↦ ⟨z - x₀, by simpa [mem_ball, dist_eq_norm] using hz, add_sub_cancel _ _⟩⟩
    rw [← hshift]
    exact (hzero.image_add_left x₀).mono_theta hθ
  rw [isC1GammaDomain_def]
  refine ⟨le_rfl, hγ, hr₀.1, by norm_num, fun y ⟨p, hpB, hpF⟩ ↦ ?_⟩
  rw [frontier_ball 0 (by linarith : rad ≠ 0), mem_sphere_zero_iff_norm] at hpF
  have hy_dist : |‖y‖ - rad| < r₀ := by
    rw [← hpF]
    exact (abs_norm_sub_norm_le y p).trans_lt
      (by simpa [mem_ball, dist_comm, dist_eq_norm] using hpB)
  have hy_lb : rad - r₀ < ‖y‖ := by linarith [(abs_lt.mp hy_dist).1]
  have hy_pos : 0 < ‖y‖ := by linarith [hr₀.2, hrad]
  let v₁ : EuclideanSpace ℝ (Fin 2) := -(‖y‖⁻¹ • y)
  have hv₁_norm : ‖v₁‖ = 1 := by simp [v₁, norm_smul, hy_pos.ne']
  have hy_eq : ∀ i : Fin 2, y i = -‖y‖ * v₁ i := fun i ↦ by simp [v₁, hy_pos.ne']
  let V := diskChartFrame v₁
  have hV : V ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    diskChartFrame_mem_specialOrthogonalGroup hv₁_norm
  let ψ : EuclideanSpace ℝ (Fin (2 - 1)) → ℝ :=
    fun w' ↦ ‖y‖ - Real.sqrt (rad ^ 2 - (w' 0) ^ 2)
  obtain ⟨hψ_c1g, hψ_norm⟩ := diskCap_c1GammaOn hrad hγ hr₀ ‖y‖ hy_dist
  refine ⟨V, hV, ψ, hψ_c1g, hψ_norm, ?_⟩
  have hv₁_sq : v₁ 0 ^ 2 + v₁ 1 ^ 2 = 1 := by
    have h := norm_sq_two v₁; rw [hv₁_norm, one_pow] at h; exact h.symm
  have hpythag : ∀ z : EuclideanSpace ℝ (Fin 2),
      ‖z‖ ^ 2 = (‖y‖ - headCoord (toFrameCoords V y z)) ^ 2 +
        (tailCoords (toFrameCoords V y z) 0) ^ 2 := by
    intro z
    have hhead : headCoord (toFrameCoords V y z) =
        v₁ 0 * (z 0 - y 0) + v₁ 1 * (z 1 - y 1) := by
      rw [headCoord_apply_of_pos (by decide), toFrameCoords_def]
      simp [V, diskChartFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have htail : tailCoords (toFrameCoords V y z) 0 =
        -v₁ 1 * (z 0 - y 0) + v₁ 0 * (z 1 - y 1) := by
      rw [tailCoords_apply, toFrameCoords_def]
      simp [V, diskChartFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [norm_sq_two z, hhead, htail, hy_eq 0, hy_eq 1]
    calc
      z 0 ^ 2 + z 1 ^ 2 = (z 0 ^ 2 + z 1 ^ 2) * (v₁ 0 ^ 2 + v₁ 1 ^ 2) := by rw [hv₁_sq, mul_one]
      _ = (‖y‖ * (v₁ 0 ^ 2 + v₁ 1 ^ 2) -
            (v₁ 0 * (z 0 - -‖y‖ * v₁ 0) + v₁ 1 * (z 1 - -‖y‖ * v₁ 1))) ^ 2 +
          (-v₁ 1 * (z 0 - -‖y‖ * v₁ 0) + v₁ 0 * (z 1 - -‖y‖ * v₁ 1)) ^ 2 := by ring
      _ = _ := by rw [hv₁_sq, mul_one]
  ext z
  rw [frameGraphUpper_def]
  let z₁ := headCoord (toFrameCoords V y z)
  let z₂ := tailCoords (toFrameCoords V y z) 0
  have hz_bounds : z ∈ ball y r₀ → 0 < ‖y‖ - z₁ ∧ 0 ≤ rad ^ 2 - z₂ ^ 2 := by
    intro hzB
    have hfc_norm : ‖toFrameCoords V y z‖ < r₀ := by
      rw [norm_toFrameCoords_of_mem_orthogonalGroup hV.1]
      simpa [mem_ball, dist_eq_norm] using hzB
    have hz₁_hi : z₁ < r₀ := (abs_lt.mp ((abs_headCoord_le_norm _).trans_lt hfc_norm)).2
    have hz₂_lt : |z₂| < r₀ := by
      simpa [z₂, norm_fin_one] using (norm_tailCoords_le (toFrameCoords V y z)).trans_lt hfc_norm
    have hz₂_le : |z₂| ≤ rad / 2 := by linarith [hr₀.2, hrad]
    exact ⟨by linarith [hr₀.2, hrad], by nlinarith [sq_abs z₂, abs_nonneg z₂, hz₂_le, hrad]⟩
  constructor
  · rintro ⟨hz0, hzB⟩
    obtain ⟨hpos1, hnonneg2⟩ := hz_bounds hzB
    rw [mem_ball_zero_iff] at hz0
    have hsq_lt : (‖y‖ - z₁) ^ 2 + z₂ ^ 2 < rad ^ 2 := by
      rw [← hpythag z]; nlinarith [norm_nonneg z]
    have hsub_lt : (‖y‖ - z₁) ^ 2 < Real.sqrt (rad ^ 2 - z₂ ^ 2) ^ 2 := by
      rw [Real.sq_sqrt hnonneg2]; linarith
    refine ⟨hzB, ?_⟩
    change ‖y‖ - Real.sqrt (rad ^ 2 - z₂ ^ 2) < z₁
    nlinarith [Real.sqrt_nonneg (rad ^ 2 - z₂ ^ 2), hpos1]
  · rintro ⟨hzB, hgt⟩
    obtain ⟨hpos1, hnonneg2⟩ := hz_bounds hzB
    change ‖y‖ - Real.sqrt (rad ^ 2 - z₂ ^ 2) < z₁ at hgt
    have hsub_lt : (‖y‖ - z₁) ^ 2 < rad ^ 2 - z₂ ^ 2 := by
      rw [← Real.sq_sqrt hnonneg2]
      nlinarith [Real.sqrt_nonneg (rad ^ 2 - z₂ ^ 2), hpos1]
    refine ⟨?_, hzB⟩
    rw [mem_ball_zero_iff]
    nlinarith [hpythag z, norm_nonneg z, hrad]

end CurvedDisk

/-! ### 2. Curved Composite $(C^{1,\gamma}, 80 R, \theta)$-Domain Witnesses in $\mathbb{R}^2$ -/

section CompositeWitnesses

/-- For `γ ∈ (0, 1]`, `θ : ℝ`, and `0 < τ`, the headline planar threshold satisfies
`radiusR0 2 γ θ τ ≤ 1 / 320`. -/
theorem radiusR0_le_one_div_320 {γ : ℝ} (hγ : γ ∈ Ioc 0 1) (θ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    radiusR0 2 γ θ τ ≤ 1 / 320 := by
  rw [radiusR0_def]
  have heta : etaR1 2 θ τ ≤ 1 / 108 := by
    have hle := (etaR1_def 2 θ τ).le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hnum : min (max τ 0) 1 ≤ 1 := min_le_right _ _
    have hden : (108 : ℝ) ≤ 36 * (((2 : ℕ) : ℝ) + 1) * (max θ 0 + 1) := by
      push_cast; nlinarith [le_max_right θ 0]
    exact hle.trans ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by nlinarith))
  have hrp : etaR1 2 θ τ ^ (1 / γ) ≤ etaR1 2 θ τ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (etaR1_pos 2 θ hτ) (etaR1_le_one 2 θ τ)
      (one_le_one_div hγ.1 hγ.2)
  have hr1 : radiusR1 2 γ θ τ ≤ 1 / 320 := by rw [radiusR1_def]; linarith
  exact (radiusR4_le_min 2 γ θ τ).trans ((min_le_left _ _).trans hr1)

private lemma ball_one_ssubset_ball_four (c : EuclideanSpace ℝ (Fin 2)) :
    ball c 1 ⊂ ball c 4 := by
  refine ⟨ball_subset_ball (by norm_num), fun hsub ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hv_norm : ‖v‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_two]; simp [v]
  have hmem4 : c + v ∈ ball c 4 := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]; norm_num
  have hmem1 : c + v ∈ ball c 1 := hsub hmem4
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm] at hmem1
  linarith

private lemma isCompositeC1GammaDomain_shifted_concentric (c : EuclideanSpace ℝ (Fin 2))
    {γ θ R : ℝ} (hγ : γ ∈ Ioc 0 1) (hθ : 4 ≤ θ) (hR : R ∈ Ioc 0 (1 / 320)) :
    IsCompositeC1GammaDomain 2 γ (80 * R) θ (ball c 4) ![ball c 1] := by
  have h80R : 80 * R ∈ Ioc 0 (1 / 2) := ⟨by linarith [hR.1], by linarith [hR.2]⟩
  have hf1 : compositeFamily (ball c 4) ![ball c 1] 1 = ball c 1 :=
    compositeFamily_succ (ball c 4) ![ball c 1] 0
  rw [isCompositeC1GammaDomain_def]
  refine ⟨fun i ↦ ?_, fun k ↦ by fin_cases k; exact ball_subset_ball (by norm_num),
    fun i j hij ↦ ?_⟩
  · fin_cases i <;> dsimp
    · rw [compositeFamily_zero]; exact isC1GammaDomain_ball_two c (by norm_num) hγ h80R hθ
    · rw [hf1]; exact isC1GammaDomain_ball_two c le_rfl hγ h80R hθ
  · fin_cases i <;> fin_cases j <;> dsimp
    · exact False.elim (hij rfl)
    · rw [compositeFamily_zero, hf1]; exact Or.inr (Or.inl (ball_one_ssubset_ball_four c))
    · rw [compositeFamily_zero, hf1]; exact Or.inl (ball_one_ssubset_ball_four c)
    · exact False.elim (hij rfl)

private lemma compositeComponent_shifted_zero (c : EuclideanSpace ℝ (Fin 2)) :
    compositeComponent (ball c 4) ![ball c 1] 0 = ball c 4 \ ball c 1 := by
  have hf1 : compositeFamily (ball c 4) ![ball c 1] 1 = ball c 1 :=
    compositeFamily_succ (ball c 4) ![ball c 1] 0
  ext x
  simp only [compositeComponent_def, Set.mem_sdiff, mem_iUnion, exists_prop, compositeFamily_zero]
  refine and_congr_right fun _ ↦ not_congr ⟨?_, fun hx1 ↦ ⟨1, ?_, ?_⟩⟩
  · rintro ⟨i, hss, hxi⟩
    fin_cases i <;> dsimp at hss hxi
    · rw [compositeFamily_zero] at hss; exact False.elim (hss.ne rfl)
    · rwa [hf1] at hxi
  · rw [hf1]; exact ball_one_ssubset_ball_four c
  · rwa [hf1]

private lemma compositeComponent_shifted_one (c : EuclideanSpace ℝ (Fin 2)) :
    compositeComponent (ball c 4) ![ball c 1] 1 = ball c 1 := by
  have hf1 : compositeFamily (ball c 4) ![ball c 1] 1 = ball c 1 :=
    compositeFamily_succ (ball c 4) ![ball c 1] 0
  ext x
  simp only [compositeComponent_def, Set.mem_sdiff, mem_iUnion, exists_prop, hf1]
  refine ⟨fun h ↦ h.1, fun hx1 ↦ ⟨hx1, fun ⟨i, hss, _⟩ ↦ ?_⟩⟩
  fin_cases i <;> dsimp at hss
  · rw [compositeFamily_zero] at hss; exact lt_asymm (ball_one_ssubset_ball_four c) hss
  · rw [hf1] at hss; exact hss.ne rfl

/-- Ambient disk `U = ball 0 4 ⊆ ℝ²` of the concentric composite domain witness. -/
def concentricCompositeU : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 4

theorem concentricCompositeU_def :
    concentricCompositeU = ball (0 : EuclideanSpace ℝ (Fin 2)) 4 := by rfl

/-- Openness of `concentricCompositeU`. -/
theorem isOpen_concentricCompositeU : IsOpen concentricCompositeU := by
  rw [concentricCompositeU_def]; exact isOpen_ball

/-- Inner disk family `U_sub = ![ball 0 1]` of the concentric composite domain witness. -/
def concentricCompositeSub : Fin 1 → Set (EuclideanSpace ℝ (Fin 2)) := ![ball 0 1]

theorem concentricCompositeSub_def :
    concentricCompositeSub = ![ball (0 : EuclideanSpace ℝ (Fin 2)) 1] := by rfl

@[simp]
theorem concentricCompositeSub_zero :
    concentricCompositeSub 0 = ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by rfl

/-- `(concentricCompositeU, concentricCompositeSub)` is a composite `(C^{1,γ}, 80 * R, θ)`-domain
in `ℝ²` for all `γ ∈ (0, 1]`, `4 ≤ θ`, and `R ∈ (0, 1 / 320]`. -/
theorem isCompositeC1GammaDomain_concentric {γ θ R : ℝ}
    (hγ : γ ∈ Ioc 0 1) (hθ : 4 ≤ θ) (hR : R ∈ Ioc 0 (1 / 320)) :
    IsCompositeC1GammaDomain 2 γ (80 * R) θ concentricCompositeU concentricCompositeSub :=
  isCompositeC1GammaDomain_shifted_concentric 0 hγ hθ hR

/-- `(concentricCompositeU, concentricCompositeSub)` is a composite `(C^{1,γ}, 80 * R, θ)`-domain
across the entire threshold interval `R ∈ (0, radiusR0 2 γ θ τ]` (`0 < τ`, `4 ≤ θ`). -/
theorem isCompositeC1GammaDomain_concentric_of_le_radiusR0 {γ θ τ R : ℝ}
    (hγ : γ ∈ Ioc 0 1) (hθ : 4 ≤ θ) (hτ : 0 < τ) (hR : R ∈ Ioc 0 (radiusR0 2 γ θ τ)) :
    IsCompositeC1GammaDomain 2 γ (80 * R) θ concentricCompositeU concentricCompositeSub :=
  isCompositeC1GammaDomain_concentric hγ hθ ⟨hR.1, hR.2.trans (radiusR0_le_one_div_320 hγ θ hτ)⟩

@[simp]
theorem compositeComponent_concentric_zero :
    compositeComponent concentricCompositeU concentricCompositeSub 0 = ball 0 4 \ ball 0 1 :=
  compositeComponent_shifted_zero 0

@[simp]
theorem compositeComponent_concentric_one :
    compositeComponent concentricCompositeU concentricCompositeSub 1 = ball 0 1 :=
  compositeComponent_shifted_one 0

/-- Ambient disk `ball (1, 0) 4 ⊆ ℝ²` placing the origin on the inner material interface. -/
def interfaceCompositeU : Set (EuclideanSpace ℝ (Fin 2)) :=
  ball (WithLp.toLp 2 ![1, 0]) 4

theorem interfaceCompositeU_def :
    interfaceCompositeU = ball (WithLp.toLp 2 ![1, 0]) 4 := by rfl

/-- Inner disk family `![ball (1, 0) 1]` whose boundary passes through the origin `0 ∈ ℝ²`. -/
def interfaceCompositeSub : Fin 1 → Set (EuclideanSpace ℝ (Fin 2)) :=
  ![ball (WithLp.toLp 2 ![1, 0]) 1]

theorem interfaceCompositeSub_def :
    interfaceCompositeSub = ![ball (WithLp.toLp 2 ![1, 0]) 1] := by rfl

@[simp]
theorem interfaceCompositeSub_zero :
    interfaceCompositeSub 0 = ball (WithLp.toLp 2 ![1, 0]) 1 := by rfl

/-- `(interfaceCompositeU, interfaceCompositeSub)` is a composite `(C^{1,γ}, 80 * R, θ)`-domain
in `ℝ²` for all `γ ∈ (0, 1]`, `4 ≤ θ`, and `R ∈ (0, 1 / 320]`. -/
theorem isCompositeC1GammaDomain_interface {γ θ R : ℝ}
    (hγ : γ ∈ Ioc 0 1) (hθ : 4 ≤ θ) (hR : R ∈ Ioc 0 (1 / 320)) :
    IsCompositeC1GammaDomain 2 γ (80 * R) θ interfaceCompositeU interfaceCompositeSub :=
  isCompositeC1GammaDomain_shifted_concentric (WithLp.toLp 2 ![1, 0]) hγ hθ hR

/-- `(interfaceCompositeU, interfaceCompositeSub)` is a composite `(C^{1,γ}, 80 * R, θ)`-domain
across `R ∈ (0, radiusR0 2 γ θ τ]` (`0 < τ`, `4 ≤ θ`). -/
theorem isCompositeC1GammaDomain_interface_of_le_radiusR0 {γ θ τ R : ℝ}
    (hγ : γ ∈ Ioc 0 1) (hθ : 4 ≤ θ) (hτ : 0 < τ) (hR : R ∈ Ioc 0 (radiusR0 2 γ θ τ)) :
    IsCompositeC1GammaDomain 2 γ (80 * R) θ interfaceCompositeU interfaceCompositeSub :=
  isCompositeC1GammaDomain_interface hγ hθ ⟨hR.1, hR.2.trans (radiusR0_le_one_div_320 hγ θ hτ)⟩

@[simp]
theorem compositeComponent_interface_zero :
    compositeComponent interfaceCompositeU interfaceCompositeSub 0 =
      ball (WithLp.toLp 2 ![1, 0]) 4 \ ball (WithLp.toLp 2 ![1, 0]) 1 :=
  compositeComponent_shifted_zero (WithLp.toLp 2 ![1, 0])

@[simp]
theorem compositeComponent_interface_one :
    compositeComponent interfaceCompositeU interfaceCompositeSub 1 =
      ball (WithLp.toLp 2 ![1, 0]) 1 :=
  compositeComponent_shifted_one (WithLp.toLp 2 ![1, 0])

/-- For `(interfaceCompositeU, interfaceCompositeSub)`, the origin lies on `∂U₁` and every ball
`ball 0 R` (`R ∈ (0, 1]`) lies inside `U` while straddling both material components `W₀` and `W₁`.
-/
theorem interfaceComposite_origin_properties {R : ℝ} (hR : R ∈ Ioc 0 1) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier (interfaceCompositeSub 0) ∧
      ball 0 R ⊆ interfaceCompositeU ∧
      ∀ j : Fin 2,
        ¬ (ball 0 R ⊆ compositeComponent interfaceCompositeU interfaceCompositeSub j) := by
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hc_norm : ‖c‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_two]; simp [c]
  refine ⟨?_, fun x hx ↦ ?_, fun j ↦ ?_⟩
  · rw [interfaceCompositeSub_zero, frontier_ball c one_ne_zero, mem_sphere, dist_zero_left]
    exact hc_norm
  · rw [mem_ball_zero_iff] at hx
    rw [interfaceCompositeU_def, mem_ball, dist_eq_norm]
    linarith [norm_sub_le x c, hR.2, hc_norm]
  · fin_cases j <;> dsimp
    · intro hsub
      let p : EuclideanSpace ℝ (Fin 2) := (R / 2) • c
      have hpB : p ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hR.1), hc_norm]
        linarith [hR.1]
      have hpW := hsub hpB
      rw [compositeComponent_interface_zero] at hpW
      apply hpW.2
      have hdiff : p - c = (R / 2 - 1) • c := by dsimp [p]; module
      rw [mem_ball, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, hc_norm, mul_one, abs_lt]
      exact ⟨by linarith [hR.1], by linarith [hR.2]⟩
    · intro hsub
      let q : EuclideanSpace ℝ (Fin 2) := -(R / 2) • c
      have hqB : q ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (half_pos hR.1), hc_norm]
        linarith [hR.1]
      have hqW := hsub hqB
      have hdiff : q - c = -(R / 2 + 1) • c := by dsimp [q]; module
      rw [compositeComponent_interface_one, mem_ball, dist_eq_norm, hdiff, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith [hR.1]), hc_norm, mul_one] at hqW
      linarith [hR.1]

/-- Ambient disk `ball (4, 0) 4 ⊆ ℝ²` whose outer boundary passes through the origin `0 ∈ ℝ²`. -/
def boundaryCompositeU : Set (EuclideanSpace ℝ (Fin 2)) :=
  ball (WithLp.toLp 2 ![4, 0]) 4

theorem boundaryCompositeU_def :
    boundaryCompositeU = ball (WithLp.toLp 2 ![4, 0]) 4 := by rfl

/-- Inner disk family `![ball (4, 0) 1]` of the boundary composite domain witness. -/
def boundaryCompositeSub : Fin 1 → Set (EuclideanSpace ℝ (Fin 2)) :=
  ![ball (WithLp.toLp 2 ![4, 0]) 1]

theorem boundaryCompositeSub_def :
    boundaryCompositeSub = ![ball (WithLp.toLp 2 ![4, 0]) 1] := by rfl

@[simp]
theorem boundaryCompositeSub_zero :
    boundaryCompositeSub 0 = ball (WithLp.toLp 2 ![4, 0]) 1 := by rfl

/-- `(boundaryCompositeU, boundaryCompositeSub)` is a composite `(C^{1,γ}, 80 * R, θ)`-domain in
`ℝ²` for all `γ ∈ (0, 1]`, `4 ≤ θ`, and `R ∈ (0, 1 / 320]`, with `0 ∈ ∂U`. -/
theorem isCompositeC1GammaDomain_boundary {γ θ R : ℝ}
    (hγ : γ ∈ Ioc 0 1) (hθ : 4 ≤ θ) (hR : R ∈ Ioc 0 (1 / 320)) :
    IsCompositeC1GammaDomain 2 γ (80 * R) θ boundaryCompositeU boundaryCompositeSub ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier boundaryCompositeU := by
  refine ⟨isCompositeC1GammaDomain_shifted_concentric (WithLp.toLp 2 ![4, 0]) hγ hθ hR, ?_⟩
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
  have hc_norm : ‖c‖ = 4 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_two]; simp [c]
  rw [boundaryCompositeU_def, frontier_ball c (by norm_num), mem_sphere, dist_zero_left]
  exact hc_norm

/-- `(boundaryCompositeU, boundaryCompositeSub)` is a composite `(C^{1,γ}, 80 * R, θ)`-domain
across `R ∈ (0, radiusR0 2 γ θ τ]` (`0 < τ`, `4 ≤ θ`), with `0 ∈ ∂U`. -/
theorem isCompositeC1GammaDomain_boundary_of_le_radiusR0 {γ θ τ R : ℝ}
    (hγ : γ ∈ Ioc 0 1) (hθ : 4 ≤ θ) (hτ : 0 < τ) (hR : R ∈ Ioc 0 (radiusR0 2 γ θ τ)) :
    IsCompositeC1GammaDomain 2 γ (80 * R) θ boundaryCompositeU boundaryCompositeSub ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier boundaryCompositeU :=
  isCompositeC1GammaDomain_boundary hγ hθ ⟨hR.1, hR.2.trans (radiusR0_le_one_div_320 hγ θ hτ)⟩

end CompositeWitnesses

/-! ### 3. Counterexample to Theorem 1.3, Eq. (1.6) Under $B_R \not\subset W_0$ -/

section ErratumOne

private lemma exists_mem_Ioo_notMem_finset {a b : ℝ} (hab : a < b) (S : Finset ℝ) :
    ∃ t ∈ Ioo a b, t ∉ S := by
  let f : Fin (S.card + 1) → ℝ :=
    fun i ↦ a + ((i.1 : ℝ) + 1) / ((S.card : ℝ) + 2) * (b - a)
  have hf_mem : ∀ i, f i ∈ Ioo a b := by
    intro i
    have hden : (0 : ℝ) < (S.card : ℝ) + 2 := by positivity
    have hi : (i.1 : ℝ) ≤ S.card := by exact_mod_cast Nat.le_of_lt_succ i.2
    have hfrac_pos : 0 < ((i.1 : ℝ) + 1) / ((S.card : ℝ) + 2) := by positivity
    have hfrac_lt : ((i.1 : ℝ) + 1) / ((S.card : ℝ) + 2) < 1 :=
      (div_lt_one hden).mpr (by linarith)
    dsimp [f]; exact ⟨by nlinarith, by nlinarith⟩
  by_contra! hall
  have hf_inj :
      Function.Injective (fun i : Fin (S.card + 1) ↦ (⟨f i, hall (f i) (hf_mem i)⟩ : ↥S)) := by
    intro i j hij
    have heq : f i = f j := congrArg Subtype.val hij
    dsimp [f] at heq
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hden : ((S.card : ℝ) + 2) ≠ 0 := by positivity
    have hmul := mul_right_cancel₀ hba (add_left_cancel heq)
    have hnum : (i.1 : ℝ) + 1 = (j.1 : ℝ) + 1 := by
      calc
        (i.1 : ℝ) + 1 = ((i.1 : ℝ) + 1) / ((S.card : ℝ) + 2) * ((S.card : ℝ) + 2) := by
          field_simp [hden]
        _ = ((j.1 : ℝ) + 1) / ((S.card : ℝ) + 2) * ((S.card : ℝ) + 2) := by rw [hmul]
        _ = (j.1 : ℝ) + 1 := by field_simp [hden]
    exact Fin.ext (by exact_mod_cast add_right_cancel hnum)
  have hcard := Fintype.card_le_of_injective _ hf_inj
  simp at hcard

private lemma exists_int_upward_crossing (φ₀ : ℤ → ℝ) {a b : ℤ} {t : ℝ}
    (hab : a < b) (ha : φ₀ a < t) (hb : t < φ₀ b) (hne : ∀ d ∈ Icc a b, φ₀ d ≠ t) :
    ∃ d ∈ Icc a (b - 1), φ₀ d < t ∧ t < φ₀ (d + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + (n + 1) := ⟨(b - a - 1).toNat, by omega⟩
  induction n with
  | zero => exact ⟨a, ⟨le_rfl, by omega⟩, ha, by simpa using hb⟩
  | succ n ih =>
    let mid : ℤ := a + (n + 1)
    have hmid_mem : mid ∈ Icc a (a + ((n + 1 : ℕ) + 1)) := by dsimp [mid]; constructor <;> omega
    rcases lt_trichotomy (φ₀ mid) t with hlt | heq | hgt
    · refine ⟨mid, by dsimp [mid]; constructor <;> omega, hlt, ?_⟩
      have h1 : mid + 1 = a + ((n + 1 : ℕ) + 1) := by dsimp [mid]; omega
      rwa [h1]
    · exact False.elim (hne mid hmid_mem heq)
    · obtain ⟨d, hd_mem, hd_lo, hd_hi⟩ :=
        ih (by omega) hgt (fun d hd ↦ hne d ⟨hd.1, hd.2.trans (by omega)⟩)
      exact ⟨d, ⟨hd_mem.1, hd_mem.2.trans (by omega)⟩, hd_lo, hd_hi⟩

/-- **Counterexample to Theorem 1.3, Eq. (1.6) under $B_R \not\subset W_0$**: for every valid
parameter tuple `(γ, τ, θ ≥ 4, R ∈ (0, radiusR0 2 γ θ τ])`, the concentric composite domain
`U = ball 0 4`, `U₁ = ball 0 1` in `ℝ²` satisfies `ball 0 R ⊆ U`,
`IsCompositeC1GammaDomain 2 γ (80 * R) θ U ![U₁]`, and `¬ (ball 0 R ⊆ W₀)`, yet admits no slab
stratification in `ball 0 R` with an interior interface height `|φ k 0| < R` for `k ∈ [-m, l]`. -/
theorem not_main_theorem1_mmm5600_of_not_subset_W0
    {γ τ θ R : ℝ} (hγ : γ ∈ Ioc 0 1) (hτ : τ ∈ Ioc 0 1) (hθ : 4 ≤ θ)
    (hR : R ∈ Ioc 0 (radiusR0 2 γ θ τ)) :
    ball 0 R ⊆ concentricCompositeU ∧
    IsCompositeC1GammaDomain 2 γ (80 * R) θ concentricCompositeU concentricCompositeSub ∧
    ¬ (ball 0 R ⊆ compositeComponent concentricCompositeU concentricCompositeSub 0) ∧
    ¬ ∃ (V : Matrix (Fin 2) (Fin 2) ℝ) (_ : V ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ)
        (m l : ℕ) (compIdx : ℤ → Fin 2)
        (φ : ℤ → EuclideanSpace ℝ (Fin (2 - 1)) → ℝ)
        (k : ℤ),
        k ∈ Icc (-(m : ℤ)) (l : ℤ) ∧
        (∀ a ∈ Icc (-(m : ℤ)) (l : ℤ), ∀ b ∈ Icc (-(m : ℤ)) (l : ℤ), a ≠ b →
          Disjoint
            (compositeComponent concentricCompositeU concentricCompositeSub (compIdx a) ∩ ball 0 R)
            (compositeComponent concentricCompositeU concentricCompositeSub (compIdx b) ∩
              ball 0 R)) ∧
        φ (-(m : ℤ)) 0 = -R ∧
        φ ((l : ℤ) + 1) 0 = R ∧
        (∀ d ∈ Icc (-(m : ℤ)) (l : ℤ),
          {z ∈ ball 0 R |
            φ d (tailCoords (toFrameCoords V 0 z)) < headCoord (toFrameCoords V 0 z) ∧
            headCoord (toFrameCoords V 0 z) < φ (d + 1) (tailCoords (toFrameCoords V 0 z))} ⊆
            compositeComponent concentricCompositeU concentricCompositeSub (compIdx d) ∩
              ball 0 R) ∧
        |φ k 0| < R := by
  have hR_le : R ≤ 1 / 320 := hR.2.trans (radiusR0_le_one_div_320 hγ θ hτ.1)
  have hB_sub_one : ball (0 : EuclideanSpace ℝ (Fin 2)) R ⊆ ball 0 1 :=
    ball_subset_ball (by linarith)
  refine ⟨by rw [concentricCompositeU_def]; exact ball_subset_ball (by linarith),
    isCompositeC1GammaDomain_concentric hγ hθ ⟨hR.1, hR_le⟩, ?_, ?_⟩
  · intro hsub0
    have h0W := hsub0 (mem_ball_self hR.1)
    rw [compositeComponent_concentric_zero] at h0W
    exact h0W.2 (mem_ball_self zero_lt_one)
  · rintro ⟨V, hV, m, l, compIdx, φ, k, ⟨hk_lo, hk_hi⟩, hdisj, hφ_lo, hφ_hi, hslab, hk_abs⟩
    have hVO : V ∈ Matrix.orthogonalGroup (Fin 2) ℝ := hV.1
    have hk_gt : -R < φ k 0 := (abs_lt.mp hk_abs).1
    have hk_lt : φ k 0 < R := (abs_lt.mp hk_abs).2
    have hkm_lt : -(m : ℤ) < k :=
      (lt_or_eq_of_le hk_lo).resolve_right fun heq ↦ lt_irrefl _ (heq ▸ hφ_lo ▸ hk_gt)
    have hkl_lt : k < (l : ℤ) + 1 := by omega
    let S : Finset ℝ := (Finset.Icc (-(m : ℤ)) ((l : ℤ) + 1)).image (fun d ↦ φ d 0)
    have hnot_S : ∀ t : ℝ, t ∉ S → ∀ d ∈ Icc (-(m : ℤ)) ((l : ℤ) + 1), φ d 0 ≠ t :=
      fun t ht d hd heq ↦ ht (Finset.mem_image.mpr ⟨d, Finset.mem_Icc.mpr hd, heq⟩)
    obtain ⟨t_neg, ht_neg_Ioo, ht_neg_S⟩ := exists_mem_Ioo_notMem_finset hk_gt S
    obtain ⟨t_pos, ht_pos_Ioo, ht_pos_S⟩ := exists_mem_Ioo_notMem_finset hk_lt S
    obtain ⟨d_neg, ⟨hd_neg_lo_i, hd_neg_hi_i⟩, hd_neg_lo, hd_neg_hi⟩ :=
      exists_int_upward_crossing (fun d ↦ φ d 0) hkm_lt (hφ_lo ▸ ht_neg_Ioo.1) ht_neg_Ioo.2
        (fun d hd ↦ hnot_S t_neg ht_neg_S d ⟨hd.1, hd.2.trans (by omega)⟩)
    obtain ⟨d_pos, ⟨hd_pos_lo_i, hd_pos_hi_i⟩, hd_pos_lo, hd_pos_hi⟩ :=
      exists_int_upward_crossing (fun d ↦ φ d 0) hkl_lt ht_pos_Ioo.1 (hφ_hi ▸ ht_pos_Ioo.2)
        (fun d hd ↦ hnot_S t_pos ht_pos_S d ⟨hk_lo.trans hd.1, hd.2⟩)
    have hmk_pt : ∀ t : ℝ, |t| < R → ∀ d ∈ Icc (-(m : ℤ)) (l : ℤ),
        φ d 0 < t → t < φ (d + 1) 0 →
        (compositeComponent concentricCompositeU concentricCompositeSub (compIdx d) ∩
          ball 0 R).Nonempty := by
      intro t ht d hd hlo hhi
      let z := rowMulMat (consCoords (n := 2) t 0) V
      have hz_fc : toFrameCoords V 0 z = consCoords (n := 2) t 0 := by
        rw [← rowMulMat_transpose_eq_toFrameCoords,
          rowMulMat_transpose_cancel_of_mem_orthogonalGroup hVO]
      have hz_ball : z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
        rw [mem_ball_zero_iff, norm_rowMulMat_of_mem_orthogonalGroup hVO]
        have hsq := norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq (consCoords (n := 2) t 0)
        rw [headCoord_consCoords (by decide), tailCoords_consCoords, norm_zero] at hsq
        have hn : ‖consCoords (n := 2) t 0‖ = |t| :=
          (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by rw [hsq, sq_abs]; ring)
        rwa [hn]
      refine ⟨z, hslab d hd ⟨hz_ball, ?_, ?_⟩⟩ <;>
        rwa [hz_fc, tailCoords_consCoords, headCoord_consCoords (by decide)]
    have hne_neg := hmk_pt t_neg (abs_lt.mpr ⟨ht_neg_Ioo.1, ht_neg_Ioo.2.trans hk_lt⟩)
      d_neg ⟨hd_neg_lo_i, by omega⟩ hd_neg_lo hd_neg_hi
    have hne_pos := hmk_pt t_pos (abs_lt.mpr ⟨hk_gt.trans ht_pos_Ioo.1, ht_pos_Ioo.2⟩)
      d_pos ⟨hk_lo.trans hd_pos_lo_i, by omega⟩ hd_pos_lo hd_pos_hi
    have hdisj_pair := hdisj d_neg ⟨hd_neg_lo_i, by omega⟩
      d_pos ⟨hk_lo.trans hd_pos_lo_i, by omega⟩ (by omega)
    have hidx_ne : compIdx d_neg ≠ compIdx d_pos := fun heq ↦ by
      rw [heq, disjoint_self, Set.bot_eq_empty] at hdisj_pair
      exact hne_pos.ne_empty hdisj_pair
    have hw0_nonempty :
        (compositeComponent concentricCompositeU concentricCompositeSub 0 ∩ ball 0 R).Nonempty := by
      by_cases hc1 : compIdx d_neg = 0
      · rwa [hc1] at hne_neg
      · have hc1_one : compIdx d_neg = 1 :=
          Fin.ext (by have := (compIdx d_neg).2; have : (compIdx d_neg).1 ≠ 0 :=
            fun h ↦ hc1 (Fin.ext h); omega)
        have hc2_zero : compIdx d_pos = 0 :=
          Fin.ext (by have := (compIdx d_pos).2; have : (compIdx d_pos).1 ≠ 1 :=
            fun h ↦ hidx_ne (hc1_one.trans (Fin.ext h).symm); omega)
        rwa [hc2_zero] at hne_pos
    rcases hw0_nonempty with ⟨w, hwW0, hwB⟩
    rw [compositeComponent_concentric_zero] at hwW0
    exact hwW0.2 (hB_sub_one hwB)

end ErratumOne

/-! ### 4. Counterexample to Corollary 1.5 Under Rank-One Legendre–Hadamard Ellipticity -/

section ErratumTwo

/-- Piecewise-constant `n = 2, N = 2` jump tensor across the concentric circle `‖x‖ = 1`:
`A_{ij}^{αβ}(x) = δ_{ij} δ_{αβ} + (±1) ε_{ij} ε_{αβ}` (`+1` on `ball 0 1`, `-1` outside). -/
def concentricJumpTensor (i j α β : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (if i = j ∧ α = β then 1 else 0) +
    (if ‖x‖ < 1 then 1 else -1) *
      PaperLib.EllipticPDE.skewSymm2 i j * PaperLib.EllipticPDE.skewSymm2 α β

theorem concentricJumpTensor_def (i j α β : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    concentricJumpTensor i j α β x =
      (if i = j ∧ α = β then 1 else 0) +
        (if ‖x‖ < 1 then 1 else -1) *
          PaperLib.EllipticPDE.skewSymm2 i j * PaperLib.EllipticPDE.skewSymm2 α β := by
  rfl

/-- Every entry of `concentricJumpTensor` has absolute value at most `1` everywhere on `ℝ²`. -/
theorem abs_concentricJumpTensor_le_one (i j α β : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    |concentricJumpTensor i j α β x| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> fin_cases α <;> fin_cases β <;>
    dsimp <;> by_cases hx : ‖x‖ < 1 <;>
    simp [concentricJumpTensor_def, PaperLib.EllipticPDE.skewSymm2_def, hx]

/-- `concentricJumpTensor` satisfies rank-one Legendre–Hadamard ellipticity on every `U ⊆ ℝ²`
(including `U = univ` and `U = concentricCompositeU`) with constants `lam = 1` and `Lam = 1`. -/
theorem isRankOneLegendreHadamard_concentricJumpTensor
    (U : Set (EuclideanSpace ℝ (Fin 2))) :
    EllipticPDE.IsRankOneLegendreHadamard U 1 1 concentricJumpTensor := by
  rw [EllipticPDE.isRankOneLegendreHadamard_iff]
  refine ⟨zero_lt_one, le_rfl, fun x _ ξ η ↦ le_of_eq ?_,
    fun i j α β x _ ↦ abs_concentricJumpTensor_le_one i j α β x⟩
  by_cases hx : ‖x‖ < 1 <;>
    simp [Fin.sum_univ_two, concentricJumpTensor_def, PaperLib.EllipticPDE.skewSymm2_def, hx] <;>
    ring

/-- `concentricJumpTensor` fails strong Legendre ellipticity on `concentricCompositeU` for all
`(lam, Lam)`, vanishing at `x = 0 ∈ ball 0 1` on `diag(1, -1)`. -/
theorem not_isStronglyLegendreElliptic_concentricJumpTensor (lam Lam : ℝ) :
    ¬ EllipticPDE.IsStronglyLegendreElliptic concentricCompositeU lam Lam concentricJumpTensor := by
  rw [EllipticPDE.isStronglyLegendreElliptic_iff]
  rintro ⟨hlam, _, hcoerc, _⟩
  have h0U : (0 : EuclideanSpace ℝ (Fin 2)) ∈ concentricCompositeU := by
    rw [concentricCompositeU_def]; exact mem_ball_self (by norm_num)
  let ξ : Fin 2 → Fin 2 → ℝ := fun i α ↦
    if i = 0 ∧ α = 0 then 1 else if i = 1 ∧ α = 1 then -1 else 0
  have h := hcoerc 0 h0U ξ
  have hn0 : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < 1 := by simp
  simp only [Fin.sum_univ_two, concentricJumpTensor_def, hn0, ↓reduceIte,
    PaperLib.EllipticPDE.skewSymm2_def, ξ] at h
  norm_num at h; linarith

/-- Each component of `concentricJumpTensor` is Borel measurable on `ℝ²` and constant on each
material component interior `interior (compositeComponent concentricCompositeU ... k)`, hence
`μ`-Hölder bounded with `cHolderNormOn γ' ... ≤ 1`. -/
theorem isHolderBoundedOn_concentricJumpTensor (μ γ' : ℝ) (i j α β k : Fin 2) :
    Measurable (concentricJumpTensor i j α β) ∧
      EllipticPDE.IsHolderBoundedOn μ (concentricJumpTensor i j α β)
        (interior (compositeComponent concentricCompositeU concentricCompositeSub k)) ∧
      EllipticPDE.cHolderNormOn γ' (concentricJumpTensor i j α β)
        (interior (compositeComponent concentricCompositeU concentricCompositeSub k)) ≤ 1 := by
  have hmeas_ind : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      if ‖x‖ < 1 then (1 : ℝ) else -1) :=
    Measurable.ite (isOpen_lt continuous_norm continuous_const).measurableSet
      measurable_const measurable_const
  have hmeas : Measurable (concentricJumpTensor i j α β) := by
    unfold concentricJumpTensor
    exact measurable_const.add ((hmeas_ind.mul measurable_const).mul measurable_const)
  let s := interior (compositeComponent concentricCompositeU concentricCompositeSub k)
  have hconst : ∃ c₀ : ℝ, |c₀| ≤ 1 ∧ ∀ x ∈ s, concentricJumpTensor i j α β x = c₀ := by
    fin_cases k <;> dsimp [s]
    · let c₀ : ℝ := (if i = j ∧ α = β then 1 else 0) +
        (-1) * PaperLib.EllipticPDE.skewSymm2 i j * PaperLib.EllipticPDE.skewSymm2 α β
      refine ⟨c₀, ?_, fun x hx ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> fin_cases α <;> fin_cases β <;>
          dsimp [c₀] <;> simp [PaperLib.EllipticPDE.skewSymm2_def]
      · have hxW := interior_subset hx
        rw [compositeComponent_concentric_zero] at hxW
        have hnlt : ¬ ‖x‖ < 1 := by simpa [mem_ball_zero_iff] using hxW.2
        simp [concentricJumpTensor_def, hnlt, c₀]
    · let c₀ : ℝ := (if i = j ∧ α = β then 1 else 0) +
        1 * PaperLib.EllipticPDE.skewSymm2 i j * PaperLib.EllipticPDE.skewSymm2 α β
      refine ⟨c₀, ?_, fun x hx ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> fin_cases α <;> fin_cases β <;>
          dsimp [c₀] <;> simp [PaperLib.EllipticPDE.skewSymm2_def]
      · have hxW := interior_subset hx
        rw [compositeComponent_concentric_one, mem_ball_zero_iff] at hxW
        simp [concentricJumpTensor_def, hxW, c₀]
  rcases hconst with ⟨c₀, hc₀_le, hxc₀⟩
  refine ⟨hmeas, EllipticPDE.isHolderBoundedOn_iff.mpr
    ⟨⟨1, zero_le_one, fun x hx ↦ by rw [hxc₀ x hx, Real.norm_eq_abs]; exact hc₀_le⟩,
      ⟨0, le_rfl, fun x hx y hy _ ↦ by rw [hxc₀ x hx, hxc₀ y hy, sub_self, norm_zero, zero_mul]⟩⟩,
    ?_⟩
  rw [EllipticPDE.cHolderNormOn_def]
  have hsup : EllipticPDE.supNormOn (concentricJumpTensor i j α β) s ≤ 1 :=
    EllipticPDE.supNormOn_le_of_forall_le zero_le_one fun x hx ↦ by
      rw [hxc₀ x hx, Real.norm_eq_abs]; exact hc₀_le
  have hsem : EllipticPDE.holderSeminormOn γ' (concentricJumpTensor i j α β) s ≤ 0 :=
    EllipticPDE.holderSeminormOn_le_of_forall_le le_rfl fun x hx y hy _ ↦ by
      rw [hxc₀ x hx, hxc₀ y hy, sub_self, norm_zero, zero_mul]
  linarith

private def iota2 (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (x 0 : ℂ) + (x 1 : ℂ) * Complex.I

private def iota2CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj 0) +
    Complex.I • (Complex.ofRealCLM.comp (EuclideanSpace.proj 1))

private lemma iota2_eq_clm (x : EuclideanSpace ℝ (Fin 2)) : iota2 x = iota2CLM x := by
  simp [iota2, iota2CLM, mul_comm Complex.I]

private lemma normSq_iota2 (x : EuclideanSpace ℝ (Fin 2)) :
    Complex.normSq (iota2 x) = ‖x‖ ^ 2 := by
  rw [norm_sq_two x, Complex.normSq_apply]; simp [iota2, sq]

private lemma norm_iota2 (x : EuclideanSpace ℝ (Fin 2)) : ‖iota2 x‖ = ‖x‖ := by
  rw [Complex.norm_def, normSq_iota2, Real.sqrt_sq (norm_nonneg x)]

private lemma iota2_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    iota2 (x - y) = iota2 x - iota2 y := by
  rw [iota2_eq_clm, iota2_eq_clm, iota2_eq_clm, map_sub]

private lemma inv_iota2_of_norm_eq_one {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ = 1) :
    (iota2 p)⁻¹ = (starRingEnd ℂ) (iota2 p) := by
  rw [Complex.inv_def, normSq_iota2, hp]; simp

/-- High-degree composite transmission mode `u_m : Fin 2 → ℝ² → ℝ` across the unit circle `‖x‖ = 1`:
equal to `(Re(z^m), -Im(z^m))` for `‖x‖ ≤ 1` and `(Re(z⁻ᵐ), Im(z⁻ᵐ))` for `1 < ‖x‖`, where
`z = x₀ + i x₁`. -/
def concentricWaveFn (m : ℕ) : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0 => fun x ↦ if ‖x‖ ≤ 1 then ((iota2 x) ^ m).re else (((iota2 x)⁻¹) ^ m).re
  | 1 => fun x ↦ if ‖x‖ ≤ 1 then -((iota2 x) ^ m).im else (((iota2 x)⁻¹) ^ m).im

private def waveComplex (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  if ‖x‖ ≤ 1 then (starRingEnd ℂ) ((iota2 x) ^ m) else ((iota2 x)⁻¹) ^ m

private lemma concentricWaveFn_zero_eq (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    concentricWaveFn m 0 x = (waveComplex m x).re := by
  dsimp [concentricWaveFn, waveComplex]
  split_ifs
  · exact (Complex.conj_re _).symm
  · rfl

private lemma concentricWaveFn_one_eq (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    concentricWaveFn m 1 x = (waveComplex m x).im := by
  dsimp [concentricWaveFn, waveComplex]
  split_ifs
  · exact (Complex.conj_im _).symm
  · rfl

private lemma norm_waveComplex_le_one (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖waveComplex m x‖ ≤ 1 := by
  dsimp [waveComplex]
  split_ifs with hx
  · rw [Complex.norm_conj, norm_pow, norm_iota2]
    exact pow_le_one₀ (norm_nonneg x) hx
  · push Not at hx
    rw [norm_pow, norm_inv, norm_iota2]
    exact pow_le_one₀ (inv_nonneg.mpr (norm_nonneg x)) (inv_le_one_of_one_le₀ hx.le)

private lemma norm_pow_sub_pow_le (m : ℕ) {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a ^ m - b ^ m‖ ≤ (m : ℝ) * ‖a - b‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hdecomp : a ^ (m + 1) - b ^ (m + 1) = (a ^ m - b ^ m) * a + b ^ m * (a - b) := by ring
    have hbm : ‖b ^ m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg b) hb
    calc
      ‖a ^ (m + 1) - b ^ (m + 1)‖
          ≤ ‖(a ^ m - b ^ m) * a‖ + ‖b ^ m * (a - b)‖ := by rw [hdecomp]; exact norm_add_le _ _
      _ = ‖a ^ m - b ^ m‖ * ‖a‖ + ‖b ^ m‖ * ‖a - b‖ := by rw [norm_mul, norm_mul]
      _ ≤ ((m : ℝ) * ‖a - b‖) * 1 + 1 * ‖a - b‖ := by gcongr
      _ = ((m + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

private lemma waveComplex_of_norm_ge_one (m : ℕ) {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 ≤ ‖x‖) :
    waveComplex m x = ((iota2 x)⁻¹) ^ m := by
  rcases eq_or_lt_of_le hx with heq | hgt
  · have hle : ‖x‖ ≤ 1 := heq.symm.le
    simp only [waveComplex, hle, ↓reduceIte]
    rw [inv_iota2_of_norm_eq_one heq.symm, map_pow]
  · simp [waveComplex, not_le_of_gt hgt]

private lemma norm_waveComplex_sub_of_both_le_one (m : ℕ) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖waveComplex m x - waveComplex m y‖ ≤ (m : ℝ) * ‖x - y‖ := by
  simp only [waveComplex, hx, hy, ↓reduceIte, ← map_sub, Complex.norm_conj]
  calc
    ‖(iota2 x) ^ m - (iota2 y) ^ m‖ ≤ (m : ℝ) * ‖iota2 x - iota2 y‖ :=
      norm_pow_sub_pow_le m (by rwa [norm_iota2]) (by rwa [norm_iota2])
    _ = (m : ℝ) * ‖x - y‖ := by rw [← iota2_sub, norm_iota2]

private lemma norm_waveComplex_sub_of_both_ge_one (m : ℕ) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    ‖waveComplex m x - waveComplex m y‖ ≤ (m : ℝ) * ‖x - y‖ := by
  rw [waveComplex_of_norm_ge_one m hx, waveComplex_of_norm_ge_one m hy]
  let z := iota2 x
  let w := iota2 y
  have hz_ge : 1 ≤ ‖z‖ := by rwa [norm_iota2]
  have hw_ge : 1 ≤ ‖w‖ := by rwa [norm_iota2]
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hinv_le : ‖z⁻¹ - w⁻¹‖ ≤ ‖x - y‖ := by
    have hid : (z⁻¹ - w⁻¹) * (z * w) = w - z := by field_simp [hz_ne, hw_ne]
    have hprod_norm : ‖z⁻¹ - w⁻¹‖ * (‖z‖ * ‖w‖) = ‖x - y‖ := by
      rw [← norm_mul, ← norm_mul, hid, norm_sub_rev, ← iota2_sub, norm_iota2]
    have h1_le_prod : 1 ≤ ‖z‖ * ‖w‖ := one_le_mul_of_one_le_of_one_le hz_ge hw_ge
    nlinarith [norm_nonneg (z⁻¹ - w⁻¹)]
  calc
    ‖z⁻¹ ^ m - w⁻¹ ^ m‖ ≤ (m : ℝ) * ‖z⁻¹ - w⁻¹‖ :=
      norm_pow_sub_pow_le m (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz_ge)
        (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw_ge)
    _ ≤ (m : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_left hinv_le (Nat.cast_nonneg m)

private lemma norm_waveComplex_sub_of_le_of_ge (m : ℕ) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ ≤ 1) (hy : 1 ≤ ‖y‖) :
    ‖waveComplex m x - waveComplex m y‖ ≤ (m : ℝ) * ‖x - y‖ := by
  let g : ℝ → ℝ := fun t ↦ ‖(1 - t) • x + t • y‖
  have hg_cont : Continuous g :=
    continuous_norm.comp (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have h1_mem : (1 : ℝ) ∈ Icc (g 0) (g 1) := by simp [g, hx, hy]
  obtain ⟨t, ⟨ht0, ht1⟩, hpt⟩ :=
    intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont.continuousOn h1_mem
  let p : EuclideanSpace ℝ (Fin 2) := (1 - t) • x + t • y
  have hp_norm : ‖p‖ = 1 := hpt
  have hxp : x - p = t • (x - y) := by dsimp [p]; module
  have hpy : p - y = (1 - t) • (x - y) := by dsimp [p]; module
  have hsum_dist : ‖x - p‖ + ‖p - y‖ = ‖x - y‖ := by
    rw [hxp, hpy, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)]; ring
  calc
    ‖waveComplex m x - waveComplex m y‖
        ≤ ‖waveComplex m x - waveComplex m p‖ + ‖waveComplex m p - waveComplex m y‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (m : ℝ) * ‖x - p‖ + (m : ℝ) * ‖p - y‖ :=
      add_le_add (norm_waveComplex_sub_of_both_le_one m hx hp_norm.le)
        (norm_waveComplex_sub_of_both_ge_one m hp_norm.ge hy)
    _ = (m : ℝ) * ‖x - y‖ := by rw [← mul_add, hsum_dist]

private lemma norm_waveComplex_sub_le (m : ℕ) (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖waveComplex m x - waveComplex m y‖ ≤ (m : ℝ) * ‖x - y‖ := by
  rcases le_total ‖x‖ 1 with hx | hx <;> rcases le_total ‖y‖ 1 with hy | hy
  · exact norm_waveComplex_sub_of_both_le_one m hx hy
  · exact norm_waveComplex_sub_of_le_of_ge m hx hy
  · rw [norm_sub_rev, norm_sub_rev x y]; exact norm_waveComplex_sub_of_le_of_ge m hy hx
  · exact norm_waveComplex_sub_of_both_ge_one m hx hy

/-- Every transmission mode `concentricWaveFn m i` is uniformly bounded by `1` on `ℝ²` and
globally `m`-Lipschitz on `ℝ²`. -/
theorem lipschitzWith_concentricWaveFn (m : ℕ) (i : Fin 2) :
    (∀ x : EuclideanSpace ℝ (Fin 2), |concentricWaveFn m i x| ≤ 1) ∧
      LipschitzWith m (concentricWaveFn m i) := by
  refine ⟨fun x ↦ ?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  · fin_cases i <;> dsimp
    · rw [concentricWaveFn_zero_eq]
      exact (Complex.abs_re_le_norm _).trans (norm_waveComplex_le_one m x)
    · rw [concentricWaveFn_one_eq]
      exact (Complex.abs_im_le_norm _).trans (norm_waveComplex_le_one m x)
  · rw [Real.dist_eq, dist_eq_norm, NNReal.coe_natCast]
    fin_cases i <;> dsimp
    · rw [concentricWaveFn_zero_eq, concentricWaveFn_zero_eq, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (norm_waveComplex_sub_le m x y)
    · rw [concentricWaveFn_one_eq, concentricWaveFn_one_eq, ← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (norm_waveComplex_sub_le m x y)

private def innerDerivComplex (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (m : ℂ) * (iota2 x) ^ (m - 1)

private def outerDerivComplex (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (m : ℂ) * ((iota2 x)⁻¹) ^ (m - 1) * -((iota2 x) ^ 2)⁻¹

private def concentricWaveGrad (m : ℕ) :
    Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0 => fun x ↦
      if ‖x‖ < 1 then WithLp.toLp 2 ![(innerDerivComplex m x).re, -(innerDerivComplex m x).im]
      else WithLp.toLp 2 ![(outerDerivComplex m x).re, -(outerDerivComplex m x).im]
  | 1 => fun x ↦
      if ‖x‖ < 1 then WithLp.toLp 2 ![-(innerDerivComplex m x).im, -(innerDerivComplex m x).re]
      else WithLp.toLp 2 ![(outerDerivComplex m x).im, (outerDerivComplex m x).re]

private lemma flux_concentricWaveGrad_eq_zero (m : ℕ) (i α : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (∑ j : Fin 2, ∑ β : Fin 2,
      concentricJumpTensor i j α β x * concentricWaveGrad m j x β) = 0 := by
  fin_cases i <;> fin_cases α <;> dsimp <;> by_cases hx : ‖x‖ < 1 <;>
    simp [Fin.sum_univ_two, concentricJumpTensor_def, PaperLib.EllipticPDE.skewSymm2_def,
      concentricWaveGrad, hx]

private lemma norm_pair_re_im (w : ℂ) :
    ‖(WithLp.toLp 2 ![w.re, -w.im] : EuclideanSpace ℝ (Fin 2))‖ = ‖w‖ ∧
      ‖(WithLp.toLp 2 ![-w.im, -w.re] : EuclideanSpace ℝ (Fin 2))‖ = ‖w‖ ∧
      ‖(WithLp.toLp 2 ![w.im, w.re] : EuclideanSpace ℝ (Fin 2))‖ = ‖w‖ := by
  have hnsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg w), Complex.normSq_apply]; ring
  refine ⟨?_, ?_, ?_⟩ <;>
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg w)).mp ?_ <;>
    rw [norm_sq_two, hnsq] <;> simp <;> ring

private lemma norm_concentricWaveGrad_of_lt_one (m : ℕ) (i : Fin 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ < 1) :
    ‖concentricWaveGrad m i x‖ = (m : ℝ) * ‖x‖ ^ (m - 1) := by
  have hnorm_inner : ‖innerDerivComplex m x‖ = (m : ℝ) * ‖x‖ ^ (m - 1) := by
    simp [innerDerivComplex, norm_iota2]
  fin_cases i <;> dsimp [concentricWaveGrad] <;> simp only [hx, ↓reduceIte]
  · rw [(norm_pair_re_im (innerDerivComplex m x)).1, hnorm_inner]
  · rw [(norm_pair_re_im (innerDerivComplex m x)).2.1, hnorm_inner]

private lemma norm_concentricWaveGrad_le (m : ℕ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖concentricWaveGrad m i x‖ ≤ m := by
  by_cases hx : ‖x‖ < 1
  · rw [norm_concentricWaveGrad_of_lt_one m i hx]
    have hp : ‖x‖ ^ (m - 1) ≤ 1 := pow_le_one₀ (norm_nonneg x) hx.le
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · push Not at hx
    have hnorm_outer : ‖outerDerivComplex m x‖ ≤ m := by
      simp only [outerDerivComplex, norm_mul, Complex.norm_natCast, norm_pow, norm_neg,
        norm_inv, norm_iota2]
      have h1 : ‖x‖⁻¹ ^ (m - 1) ≤ 1 :=
        pow_le_one₀ (inv_nonneg.mpr (norm_nonneg x)) (inv_le_one_of_one_le₀ hx)
      have h2 : (‖x‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      have h2_pos : 0 ≤ (‖x‖ ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg ‖x‖)
      have hprod : ‖x‖⁻¹ ^ (m - 1) * (‖x‖ ^ 2)⁻¹ ≤ 1 := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    fin_cases i <;> dsimp [concentricWaveGrad] <;> simp only [not_lt_of_ge hx, ↓reduceIte]
    · exact (norm_pair_re_im (outerDerivComplex m x)).1.le.trans hnorm_outer
    · exact (norm_pair_re_im (outerDerivComplex m x)).2.2.le.trans hnorm_outer

private lemma hasFDerivAt_comp_iota2 {f : ℂ → ℂ} {f' : ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : HasDerivAt f f' (iota2 x)) :
    HasFDerivAt (fun y ↦ (f (iota2 y)).re)
        (innerSL ℝ (WithLp.toLp 2 ![f'.re, -f'.im])) x ∧
      HasFDerivAt (fun y ↦ -(f (iota2 y)).im)
        (innerSL ℝ (WithLp.toLp 2 ![-f'.im, -f'.re])) x ∧
      HasFDerivAt (fun y ↦ (f (iota2 y)).im)
        (innerSL ℝ (WithLp.toLp 2 ![f'.im, f'.re])) x := by
  have hiota : HasFDerivAt iota2 iota2CLM x := by
    have heq : iota2 = ⇑iota2CLM := funext iota2_eq_clm
    rw [heq]; exact iota2CLM.hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ f (iota2 y))
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f').restrictScalars ℝ).comp iota2CLM) x :=
    (hf.hasFDerivAt.restrictScalars ℝ).comp x hiota
  have hre := Complex.reCLM.hasFDerivAt.comp x hcomp
  have him := Complex.imCLM.hasFDerivAt.comp x hcomp
  refine ⟨hre.congr_fderiv ?_, him.neg.congr_fderiv ?_, him.congr_fderiv ?_⟩ <;>
  · ext v
    have hv : iota2CLM v = iota2 v := (iota2_eq_clm v).symm
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, hv, smul_eq_mul,
      Complex.reCLM_apply, Complex.imCLM_apply, innerSL_apply_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]
    simp only [iota2, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

private lemma hasFDerivAt_concentricWaveFn_of_norm_ne_one (m : ℕ) (i : Fin 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≠ 1) :
    HasFDerivAt (concentricWaveFn m i) (innerSL ℝ (concentricWaveGrad m i x)) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hnhds : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∈ 𝓝 x :=
      isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)
    obtain ⟨hre, hnim, _⟩ := hasFDerivAt_comp_iota2 (hasDerivAt_pow m (iota2 x))
    fin_cases i <;> dsimp [concentricWaveGrad, innerDerivComplex] <;> simp only [hlt, ↓reduceIte]
    · refine hre.congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with y hy
      simp [concentricWaveFn, (mem_ball_zero_iff.mp hy).le]
    · refine hnim.congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with y hy
      simp [concentricWaveFn, (mem_ball_zero_iff.mp hy).le]
  · have hnhds : {y : EuclideanSpace ℝ (Fin 2) | 1 < ‖y‖} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hgt
    have hz_ne : iota2 x ≠ 0 := by rw [← norm_ne_zero_iff, norm_iota2]; linarith
    obtain ⟨hre, _, him⟩ := hasFDerivAt_comp_iota2 ((hasDerivAt_inv hz_ne).pow m)
    have hnlt : ¬ ‖x‖ < 1 := not_lt_of_gt hgt
    fin_cases i <;> dsimp [concentricWaveGrad, outerDerivComplex] <;> simp only [hnlt, ↓reduceIte]
    · refine hre.congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with y (hy : 1 < ‖y‖)
      simp [concentricWaveFn, not_le_of_gt hy]
    · refine him.congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with y (hy : 1 < ‖y‖)
      simp [concentricWaveFn, not_le_of_gt hy]

private lemma ae_norm_ne_one :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume, ‖x‖ ≠ 1 := by
  rw [ae_iff]
  have hset : {x : EuclideanSpace ℝ (Fin 2) | ¬ ‖x‖ ≠ 1} = sphere 0 1 := by ext x; simp
  rw [hset]
  exact Measure.addHaar_sphere volume (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- Every transmission mode `concentricWaveFn m` lifts to a `W^{1,2}(ball 0 4)` weak solution of
`∂_α(concentricJumpTensor ∂_β u^j) = 0` (`h = 0, g = 0`) with uniformly bounded `L²(ball 0 4)`
norm and weak gradient norm `m * ‖x‖^(m - 1)` almost everywhere on `ball 0 1`. -/
theorem exists_concentricWaveFn_w1p_zero_flux (m : ℕ) :
    ∃ u : Fin 2 → TauCeti.W1p volume ⟨concentricCompositeU, isOpen_concentricCompositeU⟩ 2,
      (∀ i,
        TauCeti.W1p.value (u i) =ᵐ[volume.restrict concentricCompositeU]
          concentricWaveFn m i) ∧
      (∀ i,
        ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
          ‖TauCeti.W1p.gradient (u i) x‖ = (m : ℝ) * ‖x‖ ^ (m - 1)) ∧
      EllipticPDE.IsWeakDivergenceSystemSolution
        ⟨concentricCompositeU, isOpen_concentricCompositeU⟩ concentricJumpTensor 0 0 u ∧
      (∑ i : Fin 2, ‖TauCeti.W1p.value (u i)‖) ≤
        2 * Real.sqrt ((volume concentricCompositeU).toReal) := by
  let U_open : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨concentricCompositeU, isOpen_concentricCompositeU⟩
  have hfin : IsFiniteMeasure (volume.restrict (U_open : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by rw [Measure.restrict_apply_univ, TopologicalSpace.Opens.coe_mk, concentricCompositeU_def];
        exact isBounded_ball.measure_lt_top⟩
  have hmeas_grad : ∀ i : Fin 2, Measurable (concentricWaveGrad m i) := by
    intro i
    have hm_iota : Measurable iota2 := by
      have heq : iota2 = ⇑iota2CLM := funext iota2_eq_clm
      rw [heq]; exact iota2CLM.continuous.measurable
    have hm_in : Measurable (innerDerivComplex m) :=
      measurable_const.mul (hm_iota.pow_const (m - 1))
    have hm_out : Measurable (outerDerivComplex m) :=
      (measurable_const.mul (hm_iota.inv.pow_const (m - 1))).mul (hm_iota.pow_const 2).inv.neg
    have hm_lt : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ < 1} :=
      (isOpen_lt continuous_norm continuous_const).measurableSet
    have hm_toLp : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
      fun _ ht ↦ WithLp.measurable_toLp 2 _ ht
    have hm_pair : ∀ (a b : EuclideanSpace ℝ (Fin 2) → ℝ), Measurable a → Measurable b →
        Measurable (fun x ↦ (WithLp.toLp 2 ![a x, b x] : EuclideanSpace ℝ (Fin 2))) := by
      intro a b ha hb
      refine hm_toLp.comp (measurable_pi_iff.mpr fun α ↦ ?_)
      fin_cases α <;> dsimp
      · exact ha
      · exact hb
    fin_cases i <;> dsimp [concentricWaveGrad]
    · exact Measurable.ite hm_lt
        (hm_pair _ _ (Complex.continuous_re.measurable.comp hm_in)
          (Complex.continuous_im.measurable.comp hm_in).neg)
        (hm_pair _ _ (Complex.continuous_re.measurable.comp hm_out)
          (Complex.continuous_im.measurable.comp hm_out).neg)
    · exact Measurable.ite hm_lt
        (hm_pair _ _ (Complex.continuous_im.measurable.comp hm_in).neg
          (Complex.continuous_re.measurable.comp hm_in).neg)
        (hm_pair _ _ (Complex.continuous_im.measurable.comp hm_out)
          (Complex.continuous_re.measurable.comp hm_out))
  have hex : ∀ i : Fin 2, ∃ v : TauCeti.W1p volume U_open 2,
      TauCeti.W1p.value v =ᵐ[volume.restrict (U_open : Set (EuclideanSpace ℝ (Fin 2)))]
        concentricWaveFn m i ∧
      TauCeti.W1p.gradient v =ᵐ[volume.restrict (U_open : Set (EuclideanSpace ℝ (Fin 2)))]
        concentricWaveGrad m i := by
    intro i
    obtain ⟨hbdd_u, hlip_u⟩ := lipschitzWith_concentricWaveFn m i
    have hloc : LocallyLipschitzOn (U_open : Set (EuclideanSpace ℝ (Fin 2)))
        (concentricWaveFn m i) :=
      fun _ _ ↦ ⟨m, univ, Filter.univ_mem, hlip_u.lipschitzOnWith⟩
    have hwfd : TauCeti.HasWeakFDerivOn volume U_open (concentricWaveFn m i)
        (fun x ↦ innerSL ℝ (concentricWaveGrad m i x)) :=
      hloc.hasWeakFDerivOn (ae_norm_ne_one.mono fun x hx _ ↦
        hasFDerivAt_concentricWaveFn_of_norm_ne_one m i hx)
    have hmem_u : MemLp (concentricWaveFn m i) 2
        (volume.restrict (U_open : Set (EuclideanSpace ℝ (Fin 2)))) :=
      MemLp.of_bound hlip_u.continuous.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact hbdd_u x)
    have hmem_D : MemLp (fun x ↦ innerSL ℝ (concentricWaveGrad m i x)) 2
        (volume.restrict (U_open : Set (EuclideanSpace ℝ (Fin 2)))) :=
      MemLp.of_bound
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).continuous.measurable.comp
          (hmeas_grad i)).aestronglyMeasurable)
        m (ae_of_all _ fun x ↦ by
          change ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
            (concentricWaveGrad m i x)‖ ≤ m
          rw [LinearIsometryEquiv.norm_map]; exact norm_concentricWaveGrad_le m i x)
    obtain ⟨v, hv, hg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      hmem_u hmem_D hwfd
    refine ⟨v, hv, ?_⟩
    filter_upwards [hg] with x hx
    rw [hx]; exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm_apply_apply _
  choose u hu_val hu_grad using hex
  refine ⟨u, hu_val, ?_, ?_, ?_⟩
  · intro i
    have hsub : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ concentricCompositeU := by
      rw [concentricCompositeU_def]; exact ball_subset_ball (by norm_num)
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae_restrict_of_subset hsub (hu_grad i)] with x hxB hxg
    rw [hxg, norm_concentricWaveGrad_of_lt_one m i (mem_ball_zero_iff.mp hxB)]
  · rw [EllipticPDE.isWeakDivergenceSystemSolution_def]
    intro i φ
    have hlhs_ae :
        (fun x ↦ ∑ α : Fin 2,
          (∑ j : Fin 2, ∑ β : Fin 2,
            concentricJumpTensor i j α β x * TauCeti.W1p.gradient (u j) x β) *
            fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single α 1)) =ᵐ[
          volume.restrict (U_open : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
      filter_upwards [eventually_all.mpr hu_grad] with x hx
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      have hcongr :
          (∑ j : Fin 2, ∑ β : Fin 2,
            concentricJumpTensor i j α β x * TauCeti.W1p.gradient (u j) x β) =
          (∑ j : Fin 2, ∑ β : Fin 2,
            concentricJumpTensor i j α β x * concentricWaveGrad m j x β) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ by rw [hx j]
      rw [hcongr, flux_concentricWaveGrad_eq_zero, zero_mul]
    refine ⟨(integrable_zero _ _ _).congr hlhs_ae.symm, by simp, ?_⟩
    rw [integral_congr_ae hlhs_ae]; simp
  · let volU := (volume concentricCompositeU).toReal
    have hbound_each : ∀ i : Fin 2, ‖TauCeti.W1p.value (u i)‖ ≤ Real.sqrt volU := by
      intro i
      have hsq := TauCeti.W1p.integral_value_sq_eq_norm_value_sq (u i)
      have hae_le :
          ∀ᵐ x ∂volume.restrict (U_open : Set (EuclideanSpace ℝ (Fin 2))),
            (TauCeti.W1p.value (u i) x) ^ 2 ≤ 1 := by
        filter_upwards [hu_val i] with x hx
        rw [hx]
        have habs := (lipschitzWith_concentricWaveFn m i).1 x
        nlinarith [sq_abs (concentricWaveFn m i x), abs_nonneg (concentricWaveFn m i x)]
      have hint_u : Integrable (fun x ↦ (TauCeti.W1p.value (u i) x) ^ 2)
          (volume.restrict (U_open : Set (EuclideanSpace ℝ (Fin 2)))) := by
        simpa [Real.norm_eq_abs, sq_abs] using
          (Lp.memLp (TauCeti.W1p.value (u i))).norm.integrable_sq
      have hint_le : ∫ x in (U_open : Set (EuclideanSpace ℝ (Fin 2))),
          (TauCeti.W1p.value (u i) x) ^ 2 ≤ volU := by
        calc
          ∫ x in (U_open : Set (EuclideanSpace ℝ (Fin 2))), (TauCeti.W1p.value (u i) x) ^ 2
              ≤ ∫ _x in (U_open : Set (EuclideanSpace ℝ (Fin 2))), (1 : ℝ) :=
            integral_mono_ae hint_u (integrable_const 1) hae_le
          _ = volU := by
            change ∫ _x in concentricCompositeU, (1 : ℝ) = volU
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      have hsq_le : ‖TauCeti.W1p.value (u i)‖ ^ 2 ≤ (Real.sqrt volU) ^ 2 := by
        rw [← hsq, Real.sq_sqrt ENNReal.toReal_nonneg]; exact hint_le
      exact le_of_sq_le_sq hsq_le (Real.sqrt_nonneg volU)
    rw [Fin.sum_univ_two]; linarith [hbound_each 0, hbound_each 1]

/-- On `concentricCompositeU = ball 0 4 ⊆ ℝ²` at interior margin `ε = 1`, no constant `c > 0`
can bound `‖∇u‖_{L^∞(U_1)} ≤ c ∑_j ‖u^j‖_{L²(U)}` across weak solutions of the rank-one
Legendre–Hadamard system `concentricJumpTensor`. -/
theorem not_uniform_grad_bound_concentricJumpTensor :
    ¬ ∃ c > 0,
      ∀ u : Fin 2 → TauCeti.W1p volume ⟨concentricCompositeU, isOpen_concentricCompositeU⟩ 2,
        EllipticPDE.IsWeakDivergenceSystemSolution
          ⟨concentricCompositeU, isOpen_concentricCompositeU⟩ concentricJumpTensor 0 0 u →
        ∀ i : Fin 2,
          ∀ᵐ x ∂volume.restrict (EllipticPDE.interiorSubdomain concentricCompositeU 1),
            ‖TauCeti.W1p.gradient (u i) x‖ ≤ c * ∑ j : Fin 2, ‖TauCeti.W1p.value (u j)‖ := by
  rintro ⟨c, hc, hbound⟩
  let V₀ : ℝ := 2 * Real.sqrt ((volume concentricCompositeU).toReal)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (4 * (c * V₀ + 1))
  let m : ℕ := max 2 m₀
  have hm_ge_two : 2 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_gt : 4 * (c * V₀ + 1) < (m : ℝ) := hm₀.trans_le (by exact_mod_cast le_max_right 2 m₀)
  have hm_ge_two_real : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge_two
  obtain ⟨u, _, hu_grad_norm, hsol, hu_l2⟩ := exists_concentricWaveFn_w1p_zero_flux m
  have hae_est := hbound u hsol 0
  let p_m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 - 1 / (2 * (m : ℝ)), 0]
  let r_m : ℝ := 1 / (4 * (m : ℝ))
  have hr_m_pos : 0 < r_m := by positivity
  have h38 : 3 / (4 * (m : ℝ)) ≤ 3 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hnorm_pm : ‖p_m‖ = 1 - 1 / (2 * (m : ℝ)) := by
    have hnn : 0 ≤ 1 - 1 / (2 * (m : ℝ)) := by
      have : 1 / (2 * (m : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    rw [← sq_eq_sq₀ (norm_nonneg _) hnn, norm_sq_two]; simp [p_m]
  have hball_sub_one : ball p_m r_m ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff]
    have hsum : (1 - 1 / (2 * (m : ℝ))) + 1 / (4 * (m : ℝ)) = 1 - 1 / (4 * (m : ℝ)) := by ring
    linarith [norm_le_insert' x p_m, hnorm_pm, hr_m_pos]
  have hone_sub_int :
      ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
        EllipticPDE.interiorSubdomain concentricCompositeU 1 := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    rw [EllipticPDE.mem_interiorSubdomain, concentricCompositeU_def]
    refine ⟨mem_ball_zero_iff.mpr (by linarith), 2, one_lt_two, fun z hz ↦ ?_⟩
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]; linarith [norm_le_insert' z x]
  have hae1 := ae_restrict_of_ae_restrict_of_subset hball_sub_one (hu_grad_norm 0)
  have hae2 := ae_restrict_of_ae_restrict_of_subset (hball_sub_one.trans hone_sub_int) hae_est
  have hneZero : NeZero (volume.restrict (ball p_m r_m)) :=
    ⟨by rw [Ne, Measure.restrict_eq_zero]; exact (Metric.measure_ball_pos volume p_m hr_m_pos).ne'⟩
  obtain ⟨x, hx_mem, hx_eq, hx_le⟩ :=
    ((ae_restrict_mem measurableSet_ball).and (hae1.and hae2)).exists
  have hx_lb : 1 - 3 / (4 * (m : ℝ)) ≤ ‖x‖ := by
    have h2 : ‖p_m - x‖ < r_m := by rw [norm_sub_rev]; rwa [mem_ball, dist_eq_norm] at hx_mem
    have hdiff : (1 - 1 / (2 * (m : ℝ))) - 1 / (4 * (m : ℝ)) = 1 - 3 / (4 * (m : ℝ)) := by ring
    linarith [norm_le_insert' p_m x, hnorm_pm]
  have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(3 / (4 * (m : ℝ)))) (m - 1)
  have hpow_quarter : (1 / 4 : ℝ) ≤ ‖x‖ ^ (m - 1) := by
    have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
    have hm_cancel : (m : ℝ) * (3 / (4 * (m : ℝ))) = 3 / 4 := by field_simp [hm_pos.ne']
    have h1 : (1 / 4 : ℝ) ≤ 1 + ((m - 1 : ℕ) : ℝ) * -(3 / (4 * (m : ℝ))) := by nlinarith
    have h2 : (1 + -(3 / (4 * (m : ℝ)))) ^ (m - 1) ≤ ‖x‖ ^ (m - 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (m - 1)
    exact h1.trans (hbern.trans h2)
  have hgrad_lb : (m : ℝ) / 4 ≤ ‖TauCeti.W1p.gradient (u 0) x‖ := by rw [hx_eq]; nlinarith
  have hgrad_ub : ‖TauCeti.W1p.gradient (u 0) x‖ ≤ c * V₀ :=
    hx_le.trans (mul_le_mul_of_nonneg_left hu_l2 hc.le)
  linarith

/-- **Counterexample to Corollary 1.5 (`main.tex:212-258`) under rank-one Legendre–Hadamard
ellipticity**: for every `γ ∈ (0, 1]`, `4 ≤ θ`, `R ∈ (0, radiusR0 2 γ θ 1]`, and `μ, γ' : ℝ`
(including all `0 < μ` and `γ' ∈ (0, min μ (γ / (2 * (γ + 1)))]`), there is no constant `c > 0`
bounding piecewise `C^{1,γ'}` and interior `L^∞` gradient norms (at `ε = 1`) for `N = 2` weak
solutions on composite `(C^{1,γ}, 80 * R, θ)`-domains in `ℝ²` under rank-one Legendre–Hadamard
ellipticity. -/
theorem not_corollary_1_5_of_rankOneLegendreHadamard
    {γ θ R μ γ' : ℝ} (hγ : γ ∈ Ioc 0 1) (hθ : 4 ≤ θ)
    (hR : R ∈ Ioc 0 (radiusR0 2 γ θ 1)) :
    ¬ ∃ c > 0,
      ∀ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
        (U_sub : Fin 1 → Set (EuclideanSpace ℝ (Fin 2)))
        (A : Fin 2 → Fin 2 → Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
        (u : Fin 2 → TauCeti.W1p volume U 2)
        (h : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
        (g : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
        IsCompositeC1GammaDomain 2 γ (80 * R) θ (U : Set (EuclideanSpace ℝ (Fin 2))) U_sub →
        EllipticPDE.IsRankOneLegendreHadamard univ 1 1 A →
        (∀ i j α β,
          AEStronglyMeasurable (A i j α β)
            (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))))) →
        (∀ i j α β k,
          EllipticPDE.IsHolderBoundedOn μ (A i j α β)
              (interior (compositeComponent (U : Set (EuclideanSpace ℝ (Fin 2))) U_sub k)) ∧
            EllipticPDE.cHolderNormOn γ' (A i j α β)
              (interior (compositeComponent (U : Set (EuclideanSpace ℝ (Fin 2))) U_sub k)) ≤ 1) →
        (∀ i, MemLp (h i) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))))) →
        (∀ i β,
          AEStronglyMeasurable (g i β)
            (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))))) →
        (∀ i β k,
          EllipticPDE.IsHolderBoundedOn μ (g i β)
            (interior (compositeComponent (U : Set (EuclideanSpace ℝ (Fin 2))) U_sub k))) →
        EllipticPDE.IsWeakDivergenceSystemSolution U A h g u →
        ∃ u_rep : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ,
          (∀ i,
            u_rep i =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))]
              TauCeti.W1p.value (u i)) ∧
          (∀ i k,
            EllipticPDE.IsC1HolderOn γ' (u_rep i)
              (interior (compositeComponent (U : Set (EuclideanSpace ℝ (Fin 2))) U_sub k) ∩
                EllipticPDE.interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin 2))) 1)) ∧
          (∑ k, ∑ i,
              EllipticPDE.c1HolderNormOn γ' (u_rep i)
                (interior (compositeComponent (U : Set (EuclideanSpace ℝ (Fin 2))) U_sub k) ∩
                  EllipticPDE.interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin 2))) 1) ≤
            c * PaperLib.EllipticPDE.liNirenbergSourceNorm γ' U
              (compositeComponent (U : Set (EuclideanSpace ℝ (Fin 2))) U_sub) u h g) ∧
          (∀ i,
            ∀ᵐ x ∂volume.restrict
                (EllipticPDE.interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin 2))) 1),
              ‖TauCeti.W1p.gradient (u i) x‖ ≤
                c * PaperLib.EllipticPDE.liNirenbergSourceNorm γ' U
                  (compositeComponent (U : Set (EuclideanSpace ℝ (Fin 2))) U_sub) u h g) := by
  rintro ⟨c, hc, hfalse⟩
  apply not_uniform_grad_bound_concentricJumpTensor
  refine ⟨c, hc, fun u hsol i ↦ ?_⟩
  let U_open : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨concentricCompositeU, isOpen_concentricCompositeU⟩
  have hcomp : IsCompositeC1GammaDomain 2 γ (80 * R) θ
      (U_open : Set (EuclideanSpace ℝ (Fin 2))) concentricCompositeSub :=
    isCompositeC1GammaDomain_concentric_of_le_radiusR0 hγ hθ zero_lt_one hR
  have hro : EllipticPDE.IsRankOneLegendreHadamard univ 1 1 concentricJumpTensor :=
    isRankOneLegendreHadamard_concentricJumpTensor univ
  have hA_props := fun i' j' α' β' k' ↦
    isHolderBoundedOn_concentricJumpTensor μ γ' i' j' α' β' k'
  obtain ⟨_, _, _, _, hgrad_est⟩ :=
    hfalse U_open concentricCompositeSub concentricJumpTensor u 0 0
      hcomp hro
      (fun i' j' α' β' ↦ (hA_props i' j' α' β' 0).1.aestronglyMeasurable)
      (fun i' j' α' β' k' ↦ ⟨(hA_props i' j' α' β' k').2.1, (hA_props i' j' α' β' k').2.2⟩)
      (fun _ ↦ MemLp.zero)
      (fun _ _ ↦ aestronglyMeasurable_zero)
      (fun _ _ _ ↦ EllipticPDE.isHolderBoundedOn_const μ 0 _)
      hsol
  have hsrc : PaperLib.EllipticPDE.liNirenbergSourceNorm γ' U_open
      (compositeComponent concentricCompositeU concentricCompositeSub) u 0 0 =
      ∑ j : Fin 2, ‖TauCeti.W1p.value (u j)‖ := by
    simp [PaperLib.EllipticPDE.liNirenbergSourceNorm_def]
  have hi := hgrad_est i
  change ∀ᵐ x ∂volume.restrict (EllipticPDE.interiorSubdomain concentricCompositeU 1),
    ‖TauCeti.W1p.gradient (u i) x‖ ≤
      c * PaperLib.EllipticPDE.liNirenbergSourceNorm γ' U_open
        (compositeComponent concentricCompositeU concentricCompositeSub) u 0 0 at hi
  rwa [hsrc] at hi

end ErratumTwo

end Papers.arxiv_2206_08291

end
