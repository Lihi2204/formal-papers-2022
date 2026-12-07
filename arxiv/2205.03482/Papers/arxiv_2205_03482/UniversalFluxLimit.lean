module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael I. Tribelsky, Boris Y. Rubinstein,
   "Nature of the Poynting Vector Field Singularities in Resonant Light Scattering by
   Nanoparticles", arXiv:2205.03482 (v2), https://arxiv.org/abs/2205.03482, DOI:
   https://doi.org/10.3390/nano12111878. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03482.CylinderFlux3D

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2205_03482.StreamlinesAnd3D

/-!
# Universal Radial-to-Transversal Cylinder Flux Law Near 3D Singularities

This module formalizes the exact linearized and nonlinear asymptotic universal laws
$|\langle S_r \rangle / s_{yy}| \approx r / 2$ connecting the side-wall radial surface average
$\langle S_r \rangle$ of a three-dimensional divergence-free vector field to its transversal
Jacobian derivative $s_{yy} = (\partial_y S_y)(\mathbf{r}_0)$ in the vicinity of any
three-dimensional singular point in `arXiv:2205.03482v2` (M. I. Tribelsky and B. Y. Rubinstein,
*Nature of the Poynting Vector Field Singularities in Resonant Light Scattering by Nanoparticles*,
*Nanomaterials* 2022, 12(11), 1878).

## Main declarations

* `Papers.arxiv_2205_03482.meanBaseSy_linear_eq`,
  `Papers.arxiv_2205_03482.meanSideSr_linear_eq`,
  `Papers.arxiv_2205_03482.abs_meanSideSr_div_syy_linear_eq`: exact universal laws
  $\langle S_y \rangle = s_{yy} y$, $\langle S_r \rangle = -(r / 2) s_{yy}$, and
  $|\langle S_r \rangle / s_{yy}| = r / 2$ for every linearized trace-zero 3D vector field,
  independent of whether $\mathbf{r}_0$ is a focus-saddle, node-saddle, or saddle.
* `Papers.arxiv_2205_03482.abs_meanBaseSy_sub_syy_mul_le`: quantitative $C^2$ base-average bound
  $|\langle S_y \rangle - s_{yy} y| \le C |y| (r + |y|)$ around a point on the invariant plane
  $y = 0$.
* `Papers.arxiv_2205_03482.abs_meanSideSr_div_syy_sub_half_r_le`: quantitative $C^2$ ratio bound
  $||\langle S_r \rangle / s_{yy}| - r / 2| \le C r (r + h)$ uniform in the cylinder aspect ratio
  $r / h$.
* `Papers.arxiv_2205_03482.tendsto_abs_meanSideSr_div_syy_div_r`,
  `Papers.arxiv_2205_03482.tendsto_abs_meanSideSr_div_syy_div_r_of_det_ne_zero`: asymptotic
  filter limit $\lim_{(r, h) \to (0^+, 0^+)} \frac{|\langle S_r \rangle / s_{yy}|}{r} =
  \frac{1}{2}$ for any $C^1$ divergence-free vector field with $s_{yy} \neq 0$ (and automatically
  at every non-degenerate 3D singularity on the invariant plane $y = 0$), regardless of singularity
  type.

## Source correspondence

- `nanomaterials.tex`:
  - Section 3.1,  (lines 273–282) and Section 4 (Conclusions, Bullet 3,
    line 349): `meanBaseSy_linear_eq`, `meanSideSr_linear_eq`,
    `abs_meanSideSr_div_syy_linear_eq`, `abs_meanBaseSy_sub_syy_mul_le`,
    `abs_meanSideSr_div_syy_sub_half_r_le`, `tendsto_abs_meanSideSr_div_syy_div_r`,
    `tendsto_abs_meanSideSr_div_syy_div_r_of_det_ne_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03482

open Complex Filter Matrix MeasureTheory Metric Set
open scoped ContDiff Topology

/-! ### 1. Exact Universal Relation for Linearized 3D Divergence-Free Fields -/

private def embedXZLinear : ℂ →L[ℝ] Euclid3 :=
  Complex.reCLM.smulRight (EuclideanSpace.single 0 1) +
    Complex.imCLM.smulRight (EuclideanSpace.single 2 1)

private lemma contDiff_embedXZ_right (r₀ : Euclid3) (y : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (embedXZ r₀ y) := by
  have hfun : embedXZ r₀ y =
      fun w : ℂ ↦ (r₀ + y • EuclideanSpace.single 1 1) + embedXZLinear w := by
    funext w; ext i; fin_cases i <;> simp [embedXZLinear]
  rw [hfun]
  exact contDiff_const.add embedXZLinear.contDiff

private lemma hasDerivAt_embedXZ_left (r₀ : Euclid3) (w : ℂ) (y : ℝ) :
    HasDerivAt (fun t ↦ embedXZ r₀ t w) (EuclideanSpace.single 1 1) y := by
  have hfun : (fun t ↦ embedXZ r₀ t w) =
      fun t : ℝ ↦ (r₀ + embedXZLinear w) + t • EuclideanSpace.single 1 1 := by
    funext t; ext i; fin_cases i <;> simp [embedXZLinear]
  rw [hfun]
  simpa using ((hasDerivAt_id y).smul_const
    (EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 3) 1)).const_add (r₀ + embedXZLinear w)

private lemma continuous_embedXZ_left (r₀ : Euclid3) (w : ℂ) :
    Continuous (fun t ↦ embedXZ r₀ t w) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_embedXZ_left r₀ w t).continuousAt

private lemma contDiffOn_coord {S : Euclid3 → Euclid3} {U : Set Euclid3} {n : ℕ∞ω}
    (hS : ContDiffOn ℝ n S U) (i : Fin 3) :
    ContDiffOn ℝ n (fun p ↦ S p i) U := by
  have hfun : (fun p ↦ S p i) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ S := by
    funext p; simp
  rw [hfun]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hS

private lemma continuousOn_partialDerivReal {φ : Euclid3 → ℝ} {U : Set Euclid3}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U) (j : Fin 3) :
    ContinuousOn (partialDerivReal j φ) U := by
  have hf : ContinuousOn (fderiv ℝ φ) U :=
    (hφ.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun p hp ↦
      (fderivWithin_of_isOpen hU hp).symm
  have hfun : partialDerivReal j φ =
      ⇑(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘ fderiv ℝ φ := by
    funext p; simp
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp_continuousOn hf

private lemma integrableOn_baseSlice {S : Euclid3 → Euclid3} {U : Set Euclid3}
    {r₀ : Euclid3} {r y : ℝ} (hS : ContDiffOn ℝ 1 S U)
    (hsub : ∀ w ∈ closedBall (0 : ℂ) r, embedXZ r₀ y w ∈ U) :
    IntegrableOn (fun w ↦ S (embedXZ r₀ y w) 1) (ball (0 : ℂ) r) volume := by
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) r) ?_).mono_set
    ball_subset_closedBall
  exact (contDiffOn_coord hS 1).continuousOn.comp
    (contDiff_embedXZ_right r₀ y (n := 1)).continuous.continuousOn hsub

private lemma volume_real_ball_complex {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball (0 : ℂ) r) = Real.pi * r ^ 2 := by
  rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  simp [mul_comm]

private lemma volume_ball_complex_ne_zero {r : ℝ} (hr : 0 < r) :
    volume (ball (0 : ℂ) r) ≠ 0 :=
  isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr hr)

private def linearCoordCLM (J : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3) : Euclid3 →L[ℝ] ℝ :=
  ∑ m : Fin 3, J n m • EuclideanSpace.proj (𝕜 := ℝ) m

private lemma linearField_coord_eq (J : Matrix (Fin 3) (Fin 3) ℝ) (r₀ p : Euclid3) (n : Fin 3) :
    (WithLp.toLp 2 (J.mulVec (p - r₀).ofLp) : Euclid3) n =
      linearCoordCLM J n p - linearCoordCLM J n r₀ := by
  simp only [linearCoordCLM, mulVec, dotProduct, Fin.sum_univ_three, add_apply,
    smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, PiLp.sub_apply]
  ring

private lemma contDiff_linearField (J : Matrix (Fin 3) (Fin 3) ℝ) (r₀ : Euclid3) {k : ℕ∞ω} :
    ContDiff ℝ k (fun p : Euclid3 ↦ (WithLp.toLp 2 (J.mulVec (p - r₀).ofLp) : Euclid3)) := by
  have hfun : (fun p : Euclid3 ↦ (WithLp.toLp 2 (J.mulVec (p - r₀).ofLp) : Euclid3)) =
      ⇑(EuclideanSpace.equiv (Fin 3) ℝ).symm ∘
        fun p n ↦ linearCoordCLM J n p - linearCoordCLM J n r₀ := by
    funext p; ext n; exact linearField_coord_eq J r₀ p n
  rw [hfun]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun n ↦ (linearCoordCLM J n).contDiff.sub contDiff_const)

private lemma jacobian3D_linearField (J : Matrix (Fin 3) (Fin 3) ℝ) (r₀ p : Euclid3) :
    jacobian3D (fun q : Euclid3 ↦ WithLp.toLp 2 (J.mulVec (q - r₀).ofLp)) p = J := by
  ext n m
  rw [jacobian3D_apply, partialDerivReal_apply]
  have hfun : (fun q : Euclid3 ↦ (WithLp.toLp 2 (J.mulVec (q - r₀).ofLp) : Euclid3) n) =
      fun q : Euclid3 ↦ linearCoordCLM J n q - linearCoordCLM J n r₀ := by
    funext q; exact linearField_coord_eq J r₀ q n
  have hdf : HasFDerivAt
      (fun q : Euclid3 ↦ (WithLp.toLp 2 (J.mulVec (q - r₀).ofLp) : Euclid3) n)
      (linearCoordCLM J n) p := by
    rw [hfun]
    simpa using ((linearCoordCLM J n).hasFDerivAt (x := p)).sub_const (linearCoordCLM J n r₀)
  rw [hdf.fderiv]
  simp only [linearCoordCLM, sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  rw [Finset.sum_eq_single m]
  · simp
  · intro j _ hjm
    simp [hjm]
  · intro hm; exact False.elim (hm (Finset.mem_univ m))

/-- For a linearized 3D vector field $\mathbf{S}_{\mathrm{lin}}(\mathbf{p}) =
J (\mathbf{p} - \mathbf{r}_0)$ with decoupled transversal row ($J_{10} = J_{12} = 0$) and positive
disk radius `r > 0`, the circular base average $\langle S_y \rangle$ at height offset `y` equals
$J_{11} y$ identically. -/
theorem meanBaseSy_linear_eq {J : Matrix (Fin 3) (Fin 3) ℝ} {r₀ : Euclid3} {r y : ℝ}
    (hJ10 : J 1 0 = 0) (hJ12 : J 1 2 = 0) (hr : 0 < r) :
    meanBaseSy (fun p ↦ WithLp.toLp 2 (J.mulVec (p - r₀).ofLp)) r₀ r y = J 1 1 * y := by
  rw [meanBaseSy_def]
  have hconst : ∀ᵐ w ∂volume, w ∈ ball (0 : ℂ) r →
      (WithLp.toLp 2 (J.mulVec (embedXZ r₀ y w - r₀).ofLp) : Euclid3) 1 = J 1 1 * y :=
    Filter.Eventually.of_forall fun w _ ↦ by
      simp [mulVec, dotProduct, Fin.sum_univ_three, hJ10, hJ12]
  rw [setAverage_congr_fun measurableSet_ball hconst]
  exact setAverage_const (volume_ball_complex_ne_zero hr) measure_ball_lt_top.ne (J 1 1 * y)

/-- **Exact Linearized Side-Wall Flux Law**: for any $3 \times 3$ trace-zero real matrix `J` and
any cylinder dimensions `0 < r` and `0 < h` around $\mathbf{r}_0$, the side-wall radial surface
average of $\mathbf{S}_{\mathrm{lin}}(\mathbf{p}) = J (\mathbf{p} - \mathbf{r}_0)$ satisfies
$\langle S_r \rangle = -(r / 2) J_{11}$, identically for all choices of the remaining matrix
entries (regardless of whether $\mathbf{r}_0$ is a focus-saddle, node-saddle, or saddle). -/
theorem meanSideSr_linear_eq {J : Matrix (Fin 3) (Fin 3) ℝ} {r₀ : Euclid3} {r h : ℝ}
    (hJ : J.trace = 0) (hr : 0 < r) (hh : 0 < h) :
    meanSideSr (fun p ↦ WithLp.toLp 2 (J.mulVec (p - r₀).ofLp)) r₀ r h = -(r / 2) * J 1 1 := by
  let S_lin : Euclid3 → Euclid3 := fun p ↦ WithLp.toLp 2 (J.mulVec (p - r₀).ofLp)
  have hS_lin : ContDiffOn ℝ 1 S_lin univ := (contDiff_linearField J r₀).contDiffOn
  have hdiv : ∀ p ∈ (univ : Set Euclid3), div3D S_lin p = 0 := by
    intro p _
    rw [← trace_jacobian3D, jacobian3D_linearField, hJ]
  have hbal := cylinder_flux_balance_of_div3D_zero (r₀ := r₀) isOpen_univ hr hh
    (subset_univ (closedCylinderXZ r₀ r h)) hS_lin hdiv
  have hint_pos : IntegrableOn (fun w : ℂ ↦ S_lin (embedXZ r₀ h w) 1) (ball (0 : ℂ) r) volume :=
    integrableOn_baseSlice hS_lin fun _ _ ↦ mem_univ _
  have hint_neg :
      IntegrableOn (fun w : ℂ ↦ S_lin (embedXZ r₀ (-h) w) 1) (ball (0 : ℂ) r) volume :=
    integrableOn_baseSlice hS_lin fun _ _ ↦ mem_univ _
  have hbase_diff : meanBaseSy S_lin r₀ r h - meanBaseSy S_lin r₀ r (-h) = 2 * J 1 1 * h := by
    rw [← mul_right_inj' (by positivity : Real.pi * r ^ 2 ≠ 0), mul_sub,
      mul_meanBaseSy_eq_setIntegral S_lin r₀ hr h,
      mul_meanBaseSy_eq_setIntegral S_lin r₀ hr (-h), ← integral_sub hint_pos hint_neg]
    have hpt : ∀ w : ℂ, S_lin (embedXZ r₀ h w) 1 - S_lin (embedXZ r₀ (-h) w) 1 = 2 * J 1 1 * h := by
      intro w
      simp only [S_lin, mulVec, dotProduct, Fin.sum_univ_three, PiLp.sub_apply,
        embedXZ_apply_zero, embedXZ_apply_one, embedXZ_apply_two, add_sub_cancel_left]
      ring
    simp_rw [hpt, setIntegral_const, volume_real_ball_complex hr.le, smul_eq_mul]
  rw [hbase_diff] at hbal
  have hfac : 4 * Real.pi * r * h ≠ 0 := by positivity
  apply mul_left_cancel₀ hfac
  linarith

/-- **Universal Linearized Ratio Law**: for any trace-zero $3 \times 3$ real matrix `J` with
nonzero transversal eigenvalue $J_{11} \neq 0$ and any cylinder dimensions `0 < r` and `0 < h`
around $\mathbf{r}_0$, $|\langle S_r \rangle / J_{11}| = r / 2$. -/
theorem abs_meanSideSr_div_syy_linear_eq {J : Matrix (Fin 3) (Fin 3) ℝ} {r₀ : Euclid3} {r h : ℝ}
    (hJ : J.trace = 0) (hsyy : J 1 1 ≠ 0) (hr : 0 < r) (hh : 0 < h) :
    |meanSideSr (fun p ↦ WithLp.toLp 2 (J.mulVec (p - r₀).ofLp)) r₀ r h / J 1 1| = r / 2 := by
  rw [meanSideSr_linear_eq hJ hr hh, mul_div_cancel_right₀ _ hsyy, abs_neg,
    abs_of_pos (by linarith)]

/-! ### 2. Nonlinear Asymptotic Universal Law Near Any 3D Singularity -/

private lemma base_sub_eq_intervalIntegral
    {S : Euclid3 → Euclid3} {U : Set Euclid3} {r₀ : Euclid3} {r a b : ℝ}
    (hU : IsOpen U)
    (hcyl : ∀ y' ∈ uIcc a b, ∀ w ∈ closedBall (0 : ℂ) r, embedXZ r₀ y' w ∈ U)
    (hS : ContDiffOn ℝ 1 S U) (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) r) :
    S (embedXZ r₀ b w) 1 - S (embedXZ r₀ a w) 1 =
      ∫ y' in a..b, partialDerivReal 1 (fun p ↦ S p 1) (embedXZ r₀ y' w) := by
  have hS1 : ContDiffOn ℝ 1 (fun p ↦ S p 1) U := contDiffOn_coord hS 1
  have hg_cont : ContinuousOn (partialDerivReal 1 (fun p ↦ S p 1)) U :=
    continuousOn_partialDerivReal hU hS1 1
  have hderiv : ∀ y' ∈ uIcc a b,
      HasDerivAt (fun t ↦ S (embedXZ r₀ t w) 1)
        (partialDerivReal 1 (fun p ↦ S p 1) (embedXZ r₀ y' w)) y' := by
    intro y' hy'
    have hpU : embedXZ r₀ y' w ∈ U := hcyl y' hy' w hw
    have hd1 : DifferentiableAt ℝ (fun p ↦ S p 1) (embedXZ r₀ y' w) :=
      ((hS1 _ hpU).contDiffAt (hU.mem_nhds hpU)).differentiableAt one_ne_zero
    have hcomp :=
      (hd1.hasFDerivAt.comp y' (hasDerivAt_embedXZ_left r₀ w y').hasFDerivAt).hasDerivAt
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, partialDerivReal_apply] using hcomp
  have hint : IntervalIntegrable
      (fun t ↦ partialDerivReal 1 (fun p ↦ S p 1) (embedXZ r₀ t w)) volume a b :=
    ContinuousOn.intervalIntegrable
      (hg_cont.comp (continuous_embedXZ_left r₀ w).continuousOn fun t ht ↦ hcyl t ht w hw)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

private lemma exists_closedBall_partialDerivY_lipschitz
    {S : Euclid3 → Euclid3} {U : Set Euclid3} {r₀ : Euclid3}
    (hU : IsOpen U) (hr₀U : r₀ ∈ U) (hS : ContDiffOn ℝ 2 S U) :
    ∃ ρ > 0, ∃ L ≥ 0, closedBall r₀ ρ ⊆ U ∧
      ∀ p ∈ closedBall r₀ ρ,
        |partialDerivReal 1 (fun q ↦ S q 1) p - jacobian3D S r₀ 1 1| ≤ L * ‖p - r₀‖ := by
  obtain ⟨δ₀, hδ₀, hballU⟩ := Metric.isOpen_iff.mp hU r₀ hr₀U
  let ρ : ℝ := δ₀ / 2
  have hρ : 0 < ρ := half_pos hδ₀
  have hcbU : closedBall r₀ ρ ⊆ U :=
    (closedBall_subset_ball (half_lt_self hδ₀)).trans hballU
  let φ : Euclid3 → ℝ := fun q ↦ S q 1
  let g : Euclid3 → ℝ := partialDerivReal 1 φ
  have hφ : ContDiffOn ℝ 2 φ U := contDiffOn_coord hS 1
  have hg_c1 : ∀ x ∈ U, ContDiffAt ℝ 1 g x := by
    intro x hx
    have hdf : ContDiffAt ℝ 1 (fderiv ℝ φ) x :=
      ((hφ x hx).contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)
    have hfun : g = ⇑(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)) ∘ fderiv ℝ φ := by
      funext q; rfl
    rw [hfun]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)).contDiff.contDiffAt.comp x hdf
  have hg_diff : ∀ x ∈ closedBall r₀ ρ, DifferentiableAt ℝ g x := fun x hx ↦
    (hg_c1 x (hcbU hx)).differentiableAt one_ne_zero
  have hfg_cont : ContinuousOn (fderiv ℝ g) (closedBall r₀ ρ) := fun x hx ↦
    (((hg_c1 x (hcbU hx)).fderiv_right (m := 0) (by norm_num)).continuousAt).continuousWithinAt
  obtain ⟨K, hK⟩ := (isCompact_closedBall r₀ ρ).exists_bound_of_continuousOn hfg_cont
  let L : ℝ := max K 0
  refine ⟨ρ, hρ, L, le_max_right K 0, hcbU, fun p hp ↦ ?_⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hg_diff
    (fun x hx ↦ (hK x hx).trans (le_max_left K 0)) (convex_closedBall r₀ ρ)
    (mem_closedBall_self hρ.le) hp
  simpa only [g, φ, jacobian3D_apply, Real.norm_eq_abs] using hmvt

private lemma abs_meanSideSr_add_half_r_mul_le_of_bound
    {S : Euclid3 → Euclid3} {U : Set Euclid3} {r₀ : Euclid3} {r h a M : ℝ}
    (hU : IsOpen U) (hr : 0 < r) (hh : 0 < h)
    (hcyl : closedCylinderXZ r₀ r h ⊆ U) (hS : ContDiffOn ℝ 1 S U)
    (hdiv : ∀ p ∈ U, div3D S p = 0)
    (hbnd : ∀ p ∈ closedCylinderXZ r₀ r h,
      |partialDerivReal 1 (fun q ↦ S q 1) p - a| ≤ M) :
    |meanSideSr S r₀ r h + (r / 2) * a| ≤ (r / 2) * M := by
  have hbal := cylinder_flux_balance_of_div3D_zero hU hr hh hcyl hS hdiv
  have hS1 : ContDiffOn ℝ 1 (fun p ↦ S p 1) U := contDiffOn_coord hS 1
  have huIcc : uIcc (-h) h = Icc (-h) h := uIcc_of_le (by linarith)
  have hcyl_mem : ∀ y' ∈ uIcc (-h) h, ∀ w ∈ closedBall (0 : ℂ) r, embedXZ r₀ y' w ∈ U := by
    intro y' hy' w hw
    rw [huIcc] at hy'
    exact hcyl ((embedXZ_mem_closedCylinderXZ_iff hr.le).mpr ⟨hw, abs_le.mpr ⟨hy'.1, hy'.2⟩⟩)
  have hpt_bnd : ∀ w ∈ ball (0 : ℂ) r,
      |(S (embedXZ r₀ h w) 1 - S (embedXZ r₀ (-h) w) 1) - 2 * h * a| ≤ 2 * h * M := by
    intro w hw
    rw [base_sub_eq_intervalIntegral hU hcyl_mem hS w (ball_subset_closedBall hw)]
    have hconst_int : 2 * h * a = ∫ _t in (-h)..h, a := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hint_g : IntervalIntegrable
        (fun t ↦ partialDerivReal 1 (fun p ↦ S p 1) (embedXZ r₀ t w)) volume (-h) h :=
      ContinuousOn.intervalIntegrable
        ((continuousOn_partialDerivReal hU hS1 1).comp (continuous_embedXZ_left r₀ w).continuousOn
          fun t ht ↦ hcyl_mem t ht w (ball_subset_closedBall hw))
    rw [hconst_int, ← intervalIntegral.integral_sub hint_g intervalIntegrable_const,
      ← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -h) (b := h) (C := M)
      (f := fun t ↦ partialDerivReal 1 (fun p ↦ S p 1) (embedXZ r₀ t w) - a)
      fun t ht ↦ by
        rw [uIoc_of_le (by linarith)] at ht
        have hp_cyl : embedXZ r₀ t w ∈ closedCylinderXZ r₀ r h :=
          (embedXZ_mem_closedCylinderXZ_iff hr.le).mpr
            ⟨ball_subset_closedBall hw, abs_le.mpr ⟨ht.1.le, ht.2⟩⟩
        rw [Real.norm_eq_abs]
        exact hbnd _ hp_cyl
    have habs_len : |h - -h| = 2 * h := by
      rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
    rw [habs_len] at hle
    linarith
  have hint_pos : IntegrableOn (fun w ↦ S (embedXZ r₀ h w) 1) (ball (0 : ℂ) r) volume :=
    integrableOn_baseSlice hS fun w hw ↦
      hcyl ((embedXZ_mem_closedCylinderXZ_iff hr.le).mpr ⟨hw, by simp [abs_of_pos hh]⟩)
  have hint_neg : IntegrableOn (fun w ↦ S (embedXZ r₀ (-h) w) 1) (ball (0 : ℂ) r) volume :=
    integrableOn_baseSlice hS fun w hw ↦
      hcyl ((embedXZ_mem_closedCylinderXZ_iff hr.le).mpr ⟨hw, by simp [abs_of_pos hh]⟩)
  have havg_bnd :
      |Real.pi * r ^ 2 * ((meanBaseSy S r₀ r h - meanBaseSy S r₀ r (-h)) - 2 * h * a)| ≤
        Real.pi * r ^ 2 * (2 * h * M) := by
    have hid : Real.pi * r ^ 2 * ((meanBaseSy S r₀ r h - meanBaseSy S r₀ r (-h)) - 2 * h * a) =
        ∫ w in ball (0 : ℂ) r,
          ((S (embedXZ r₀ h w) 1 - S (embedXZ r₀ (-h) w) 1) - 2 * h * a) := by
      have hsub1 := integral_sub (hint_pos.sub hint_neg)
        (integrableOn_const (μ := volume) (hs := measure_ball_lt_top.ne) (C := 2 * h * a))
      have hsub2 := integral_sub hint_pos hint_neg
      simp only [Pi.sub_apply] at hsub1 hsub2
      rw [hsub1, hsub2, setIntegral_const, volume_real_ball_complex hr.le,
        smul_eq_mul, ← mul_meanBaseSy_eq_setIntegral S r₀ hr h,
        ← mul_meanBaseSy_eq_setIntegral S r₀ hr (-h)]
      ring
    rw [hid, ← Real.norm_eq_abs]
    have hle := norm_setIntegral_le_of_norm_le_const
      (measure_ball_lt_top (μ := volume) (x := (0 : ℂ)) (r := r)) (C := 2 * h * M)
      (f := fun w ↦ (S (embedXZ r₀ h w) 1 - S (embedXZ r₀ (-h) w) 1) - 2 * h * a)
      fun w hw ↦ by
        rw [Real.norm_eq_abs]
        exact hpt_bnd w hw
    rwa [volume_real_ball_complex hr.le, mul_comm (2 * h * M)] at hle
  have hpi_r2_pos : 0 < Real.pi * r ^ 2 := by positivity
  rw [abs_mul, abs_of_pos hpi_r2_pos] at havg_bnd
  have hbase_le : |(meanBaseSy S r₀ r h - meanBaseSy S r₀ r (-h)) - 2 * h * a| ≤ 2 * h * M :=
    le_of_mul_le_mul_left havg_bnd hpi_r2_pos
  have hrel : 4 * Real.pi * r * h * (meanSideSr S r₀ r h + (r / 2) * a) =
      -(Real.pi * r ^ 2 * ((meanBaseSy S r₀ r h - meanBaseSy S r₀ r (-h)) - 2 * h * a)) := by
    linarith
  have habs_rel := congrArg abs hrel
  have hfac_pos : 0 < 4 * Real.pi * r * h := by positivity
  rw [abs_mul, abs_of_pos hfac_pos, abs_neg, abs_mul, abs_of_pos hpi_r2_pos] at habs_rel
  have hmul_le : 4 * Real.pi * r * h * |meanSideSr S r₀ r h + (r / 2) * a| ≤
      4 * Real.pi * r * h * ((r / 2) * M) := by
    nlinarith [hbase_le, habs_rel]
  exact le_of_mul_le_mul_left hmul_le hfac_pos

private lemma abs_abs_div_sub_half_r_le {x r syy : ℝ} (hr : 0 < r) (hsyy : syy ≠ 0) :
    |(|x / syy|) - r / 2| ≤ |x + (r / 2) * syy| / |syy| := by
  have hhalf : r / 2 = |-(r / 2)| := by rw [abs_neg, abs_of_pos (by linarith)]
  have hdiff : x / syy - -(r / 2) = (x + (r / 2) * syy) / syy := by field_simp; ring
  calc
    |(|x / syy|) - r / 2| = |(|x / syy|) - (|-(r / 2)|)| := by rw [← hhalf]
    _ ≤ |x / syy - -(r / 2)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |x + (r / 2) * syy| / |syy| := by rw [hdiff, abs_div]

/-- **Nonlinear Base-Average Asymptotics on an Invariant Plane**: if $\mathbf{S}$ is $C^2$ on an
open neighborhood `U` of a point $\mathbf{r}_0$ lying in the invariant plane $y = 0$
($S_y(x, 0, z) = 0$), there exist $\delta > 0$ and $C \ge 0$ such that for all $0 < r < \delta$ and
$|y| < \delta$, `closedCylinderXZ r₀ r |y| ⊆ U` and
$|\langle S_y \rangle - s_{yy} y| \le C |y| (r + |y|)$, where
$s_{yy} = (\partial_y S_y)(\mathbf{r}_0)$. -/
theorem abs_meanBaseSy_sub_syy_mul_le
    {S : Euclid3 → Euclid3} {U : Set Euclid3} {r₀ : Euclid3}
    (hU : IsOpen U) (hr₀U : r₀ ∈ U) (hr₀y : r₀ 1 = 0)
    (hinv : IsInvariantPlaneYZero S) (hS : ContDiffOn ℝ 2 S U) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ r y : ℝ, 0 < r → r < δ → |y| < δ →
      closedCylinderXZ r₀ r |y| ⊆ U ∧
        |meanBaseSy S r₀ r y - jacobian3D S r₀ 1 1 * y| ≤ C * |y| * (r + |y|) := by
  obtain ⟨ρ, hρ, L, hL, hcbU, hlip⟩ := exists_closedBall_partialDerivY_lipschitz hU hr₀U hS
  refine ⟨ρ / 2, half_pos hρ, L, hL, fun r y hr hrδ hyδ ↦ ?_⟩
  have hsum_le : r + |y| ≤ ρ := by linarith
  have hcyl_cb : closedCylinderXZ r₀ r |y| ⊆ closedBall r₀ ρ :=
    (closedCylinderXZ_subset_closedBall hr.le (abs_nonneg y)).trans
      (closedBall_subset_closedBall hsum_le)
  have hcylU : closedCylinderXZ r₀ r |y| ⊆ U := hcyl_cb.trans hcbU
  refine ⟨hcylU, ?_⟩
  have hS_c1 : ContDiffOn ℝ 1 S U := hS.of_le one_le_two
  have hS1 : ContDiffOn ℝ 1 (fun p ↦ S p 1) U := contDiffOn_coord hS_c1 1
  have hcyl_mem : ∀ t ∈ uIcc 0 y, ∀ w ∈ closedBall (0 : ℂ) r, embedXZ r₀ t w ∈ U := by
    intro t ht w hw
    have htabs : |t| ≤ |y| := by
      rcases le_total 0 y with hy0 | hy0
      · rw [uIcc_of_le hy0] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg hy0]
        exact ht.2
      · rw [uIcc_of_ge hy0] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hy0]
        linarith [ht.1]
    exact hcylU ((embedXZ_mem_closedCylinderXZ_iff hr.le).mpr ⟨hw, htabs⟩)
  have hzero_plane : ∀ w : ℂ, S (embedXZ r₀ 0 w) 1 = 0 := by
    intro w
    have heq : embedXZ r₀ 0 w = WithLp.toLp 2 ![r₀ 0 + w.re, 0, r₀ 2 + w.im] := by
      ext i; fin_cases i <;> simp [hr₀y]
    rw [heq]
    exact isInvariantPlaneYZero_iff.mp hinv (r₀ 0 + w.re) (r₀ 2 + w.im)
  have hpt : ∀ w ∈ ball (0 : ℂ) r,
      |S (embedXZ r₀ y w) 1 - jacobian3D S r₀ 1 1 * y| ≤ L * |y| * (r + |y|) := by
    intro w hw
    have hftc := base_sub_eq_intervalIntegral hU hcyl_mem hS_c1 w (ball_subset_closedBall hw)
    rw [hzero_plane w, sub_zero] at hftc
    have hconst : jacobian3D S r₀ 1 1 * y = ∫ _t in (0 : ℝ)..y, jacobian3D S r₀ 1 1 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hint_g : IntervalIntegrable
        (fun t ↦ partialDerivReal 1 (fun p ↦ S p 1) (embedXZ r₀ t w)) volume 0 y :=
      ContinuousOn.intervalIntegrable
        ((continuousOn_partialDerivReal hU hS1 1).comp (continuous_embedXZ_left r₀ w).continuousOn
          fun t ht ↦ hcyl_mem t ht w (ball_subset_closedBall hw))
    rw [hftc, hconst, ← intervalIntegral.integral_sub hint_g intervalIntegrable_const,
      ← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y)
      (C := L * (r + |y|))
      (f := fun t ↦ partialDerivReal 1 (fun p ↦ S p 1) (embedXZ r₀ t w) - jacobian3D S r₀ 1 1)
      fun t ht ↦ by
        have htabs : |t| ≤ |y| := by
          rcases le_total 0 y with hy0 | hy0
          · rw [uIoc_of_le hy0] at ht
            rw [abs_of_nonneg ht.1.le, abs_of_nonneg hy0]
            exact ht.2
          · rw [uIoc_of_ge hy0] at ht
            rw [abs_of_nonpos ht.2, abs_of_nonpos hy0]
            linarith [ht.1.le]
        have hp_cyl : embedXZ r₀ t w ∈ closedCylinderXZ r₀ r |y| :=
          (embedXZ_mem_closedCylinderXZ_iff hr.le).mpr ⟨ball_subset_closedBall hw, htabs⟩
        have hp_r : embedXZ r₀ t w ∈ closedBall r₀ (r + |y|) :=
          closedCylinderXZ_subset_closedBall hr.le (abs_nonneg y) hp_cyl
        have hnorm : ‖embedXZ r₀ t w - r₀‖ ≤ r + |y| := by
          simpa [mem_closedBall, dist_eq_norm] using hp_r
        rw [Real.norm_eq_abs]
        exact (hlip _ (hcyl_cb hp_cyl)).trans (mul_le_mul_of_nonneg_left hnorm hL)
    simpa only [sub_zero, mul_assoc, mul_comm (r + |y|) |y|] using hle
  have hint_S : IntegrableOn (fun w ↦ S (embedXZ r₀ y w) 1) (ball (0 : ℂ) r) volume :=
    integrableOn_baseSlice hS_c1 fun w hw ↦
      hcylU ((embedXZ_mem_closedCylinderXZ_iff hr.le).mpr ⟨hw, le_rfl⟩)
  have hpi_r2_pos : 0 < Real.pi * r ^ 2 := by positivity
  have hid : Real.pi * r ^ 2 * (meanBaseSy S r₀ r y - jacobian3D S r₀ 1 1 * y) =
      ∫ w in ball (0 : ℂ) r, (S (embedXZ r₀ y w) 1 - jacobian3D S r₀ 1 1 * y) := by
    have hsub := integral_sub hint_S
      (integrableOn_const (μ := volume) (hs := measure_ball_lt_top.ne)
        (C := jacobian3D S r₀ 1 1 * y))
    rw [hsub, setIntegral_const, volume_real_ball_complex hr.le, smul_eq_mul,
      ← mul_meanBaseSy_eq_setIntegral S r₀ hr y]
    ring
  have hle := norm_setIntegral_le_of_norm_le_const
    (measure_ball_lt_top (μ := volume) (x := (0 : ℂ)) (r := r)) (C := L * |y| * (r + |y|))
    (f := fun w ↦ S (embedXZ r₀ y w) 1 - jacobian3D S r₀ 1 1 * y)
    fun w hw ↦ by
      rw [Real.norm_eq_abs]
      exact hpt w hw
  rw [← hid, Real.norm_eq_abs, abs_mul, abs_of_pos hpi_r2_pos,
    volume_real_ball_complex hr.le, mul_comm (L * |y| * (r + |y|))] at hle
  exact le_of_mul_le_mul_left hle hpi_r2_pos

/-- **Quantitative $C^2$ Universal Ratio Bound**: for any $C^2$ divergence-free vector field
$\mathbf{S}$ on an open neighborhood `U` of $\mathbf{r}_0 \in \mathbb{R}^3$ with nonzero
transversal Jacobian entry $s_{yy} = (\partial_y S_y)(\mathbf{r}_0) \neq 0$, there exist
$\delta > 0$ and $C \ge 0$ such that for all $0 < r < \delta$ and $0 < h < \delta$ (uniformly in
the cylinder aspect ratio $r / h$), `closedCylinderXZ r₀ r h ⊆ U` and
$||\langle S_r \rangle / s_{yy}| - r / 2| \le C r (r + h)$. -/
theorem abs_meanSideSr_div_syy_sub_half_r_le
    {S : Euclid3 → Euclid3} {U : Set Euclid3} {r₀ : Euclid3}
    (hU : IsOpen U) (hr₀U : r₀ ∈ U) (hS : ContDiffOn ℝ 2 S U)
    (hdiv : ∀ p ∈ U, div3D S p = 0) (hsyy : jacobian3D S r₀ 1 1 ≠ 0) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ r h : ℝ, 0 < r → r < δ → 0 < h → h < δ →
      closedCylinderXZ r₀ r h ⊆ U ∧
        |(|meanSideSr S r₀ r h / jacobian3D S r₀ 1 1|) - r / 2| ≤ C * r * (r + h) := by
  obtain ⟨ρ, hρ, L, hL, hcbU, hlip⟩ := exists_closedBall_partialDerivY_lipschitz hU hr₀U hS
  let syy : ℝ := jacobian3D S r₀ 1 1
  have hsyy_pos : 0 < |syy| := abs_pos.mpr hsyy
  let C : ℝ := L / (2 * |syy|)
  refine ⟨ρ / 2, half_pos hρ, C, by positivity, fun r h hr hrδ hh hhδ ↦ ?_⟩
  have hsum_le : r + h ≤ ρ := by linarith
  have hcyl_cb : closedCylinderXZ r₀ r h ⊆ closedBall r₀ ρ :=
    (closedCylinderXZ_subset_closedBall hr.le hh.le).trans
      (closedBall_subset_closedBall hsum_le)
  have hcylU : closedCylinderXZ r₀ r h ⊆ U := hcyl_cb.trans hcbU
  refine ⟨hcylU, ?_⟩
  have hbnd : ∀ p ∈ closedCylinderXZ r₀ r h,
      |partialDerivReal 1 (fun q ↦ S q 1) p - syy| ≤ L * (r + h) := by
    intro p hp
    have hp_r : p ∈ closedBall r₀ (r + h) :=
      closedCylinderXZ_subset_closedBall hr.le hh.le hp
    have hnorm : ‖p - r₀‖ ≤ r + h := by simpa [mem_closedBall, dist_eq_norm] using hp_r
    exact (hlip p (hcyl_cb hp)).trans (mul_le_mul_of_nonneg_left hnorm hL)
  have hcore :=
    abs_meanSideSr_add_half_r_mul_le_of_bound hU hr hh hcylU (hS.of_le one_le_two) hdiv hbnd
  calc
    |(|meanSideSr S r₀ r h / syy|) - r / 2| ≤
        |meanSideSr S r₀ r h + (r / 2) * syy| / |syy| :=
          abs_abs_div_sub_half_r_le hr hsyy
    _ ≤ ((r / 2) * (L * (r + h))) / |syy| := div_le_div_of_nonneg_right hcore hsyy_pos.le
    _ = C * r * (r + h) := by
        simp only [C]
        ring

/-- **Asymptotic Universal Radial-to-Transversal Law**: for any $C^1$ divergence-free vector field
$\mathbf{S}$ on an open neighborhood `U` of $\mathbf{r}_0 \in \mathbb{R}^3$ with nonzero
transversal Jacobian entry $s_{yy} = (\partial_y S_y)(\mathbf{r}_0) \neq 0$, the normalized ratio
$|\langle S_r \rangle / s_{yy}| / r$ converges to $1 / 2$ as $(r, h) \to (0^+, 0^+)$, regardless
of the specific topological type of the singularity at $\mathbf{r}_0$. -/
theorem tendsto_abs_meanSideSr_div_syy_div_r
    {S : Euclid3 → Euclid3} {U : Set Euclid3} {r₀ : Euclid3}
    (hU : IsOpen U) (hr₀U : r₀ ∈ U) (hS : ContDiffOn ℝ 1 S U)
    (hdiv : ∀ p ∈ U, div3D S p = 0) (hsyy : jacobian3D S r₀ 1 1 ≠ 0) :
    Tendsto (fun p : ℝ × ℝ ↦ |meanSideSr S r₀ p.1 p.2 / jacobian3D S r₀ 1 1| / p.1)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (1 / 2)) := by
  let syy : ℝ := jacobian3D S r₀ 1 1
  have hsyy_pos : 0 < |syy| := abs_pos.mpr hsyy
  have hg_cont : ContinuousAt (partialDerivReal 1 (fun q ↦ S q 1)) r₀ :=
    ((continuousOn_partialDerivReal hU (contDiffOn_coord hS 1) 1) r₀ hr₀U).continuousAt
      (hU.mem_nhds hr₀U)
  obtain ⟨δ₂, hδ₂, hballU⟩ := Metric.isOpen_iff.mp hU r₀ hr₀U
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hnear⟩ := Metric.continuousAt_iff.mp hg_cont (|syy| * ε) (by positivity)
  let δ : ℝ := min δ₁ δ₂ / 3
  have hδ : 0 < δ := by positivity
  filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT hδ) (Ioo_mem_nhdsGT hδ)] with ⟨r, h⟩ hmem
  rcases hmem with ⟨⟨hr, hrδ⟩, ⟨hh, hhδ⟩⟩
  dsimp only [δ] at hr hrδ hh hhδ ⊢
  have hr_ne : r ≠ 0 := hr.ne'
  have hsum_lt1 : r + h < δ₁ := by linarith [min_le_left δ₁ δ₂]
  have hsum_lt2 : r + h < δ₂ := by linarith [min_le_right δ₁ δ₂]
  have hcyl_ball : closedCylinderXZ r₀ r h ⊆ ball r₀ (min δ₁ δ₂) :=
    (closedCylinderXZ_subset_closedBall hr.le hh.le).trans
      (closedBall_subset_ball (lt_min hsum_lt1 hsum_lt2))
  have hcylU : closedCylinderXZ r₀ r h ⊆ U :=
    hcyl_ball.trans ((ball_subset_ball (min_le_right _ _)).trans hballU)
  have hbnd : ∀ p ∈ closedCylinderXZ r₀ r h,
      |partialDerivReal 1 (fun q ↦ S q 1) p - syy| ≤ |syy| * ε := by
    intro p hp
    have hp1 : dist p r₀ < δ₁ := ball_subset_ball (min_le_left _ _) (hcyl_ball hp)
    have hd := hnear hp1
    rw [Real.dist_eq, ← jacobian3D_apply S r₀ 1 1] at hd
    exact hd.le
  have hcore := abs_meanSideSr_add_half_r_mul_le_of_bound hU hr hh hcylU hS hdiv hbnd
  rw [Real.dist_eq]
  have hlhs :
      |(|meanSideSr S r₀ r h / syy|) / r - 1 / 2| ≤
        |meanSideSr S r₀ r h + (r / 2) * syy| / (r * |syy|) := by
    have hquot : |meanSideSr S r₀ r h / syy| / r - 1 / 2 =
        (|meanSideSr S r₀ r h / syy| - r / 2) / r := by field_simp
    rw [hquot, abs_div, abs_of_pos hr]
    calc
      |(|meanSideSr S r₀ r h / syy|) - r / 2| / r ≤
          (|meanSideSr S r₀ r h + (r / 2) * syy| / |syy|) / r :=
            div_le_div_of_nonneg_right (abs_abs_div_sub_half_r_le hr hsyy) hr.le
      _ = |meanSideSr S r₀ r h + (r / 2) * syy| / (r * |syy|) := by
            rw [div_div, mul_comm |syy| r]
  have hrhs : ((r / 2) * (|syy| * ε)) / (r * |syy|) = ε / 2 := by
    have hsyy_ne : |syy| ≠ 0 := hsyy_pos.ne'
    field_simp
  calc
    |(|meanSideSr S r₀ r h / syy|) / r - 1 / 2| ≤
        |meanSideSr S r₀ r h + (r / 2) * syy| / (r * |syy|) := hlhs
    _ ≤ ((r / 2) * (|syy| * ε)) / (r * |syy|) :=
          div_le_div_of_nonneg_right hcore (by positivity)
    _ = ε / 2 := hrhs
    _ < ε := half_lt_self hε

/-- **Universal Radial-to-Transversal Law at Any Non-Degenerate Invariant-Plane Singularity**: at
every non-degenerate ($\det J \neq 0$) singular point $\mathbf{r}_0$ on the invariant plane $y = 0$
of a $C^1$ divergence-free 3D vector field $\mathbf{S}$, the transversal Jacobian entry
$s_{yy} = (\partial_y S_y)(\mathbf{r}_0)$ is automatically nonzero and the normalized ratio
$|\langle S_r \rangle / s_{yy}| / r$ converges to $1 / 2$ as $(r, h) \to (0^+, 0^+)$, regardless of
whether $\mathbf{r}_0$ is a focus-saddle, node-saddle, or saddle. -/
theorem tendsto_abs_meanSideSr_div_syy_div_r_of_det_ne_zero
    {S : Euclid3 → Euclid3} {U : Set Euclid3} {r₀ : Euclid3}
    (hU : IsOpen U) (hr₀U : r₀ ∈ U) (hr₀y : r₀ 1 = 0)
    (hInv : IsInvariantPlaneYZero S) (hS : ContDiffOn ℝ 1 S U)
    (hdiv : ∀ p ∈ U, div3D S p = 0) (hdet : (jacobian3D S r₀).det ≠ 0) :
    jacobian3D S r₀ 1 1 ≠ 0 ∧
      Tendsto (fun p : ℝ × ℝ ↦ |meanSideSr S r₀ p.1 p.2 / jacobian3D S r₀ 1 1| / p.1)
        (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hSdiff : DifferentiableAt ℝ S r₀ :=
    ((hS r₀ hr₀U).contDiffAt (hU.mem_nhds hr₀U)).differentiableAt one_ne_zero
  obtain ⟨h10, h12⟩ := jacobian3D_invariantPlane_entries hSdiff hInv hr₀y
  have hsyy : jacobian3D S r₀ 1 1 ≠ 0 := by
    intro h0
    apply hdet
    rw [Matrix.det_fin_three, h10, h12, h0]
    ring
  exact ⟨hsyy, tendsto_abs_meanSideSr_div_syy_div_r hU hr₀U hS hdiv hsyy⟩

end Papers.arxiv_2205_03482
