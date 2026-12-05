module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Animesh Biswas, Mikil Foss, Petronela Radu,
   "Nonlocal Mean Curvature with Integrable Kernel", arXiv:2212.01530,
   https://arxiv.org/abs/2212.01530. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2212_01530.Defs
public import Papers.arxiv_2212_01530.DomainGeometry
public import Papers.arxiv_2212_01530.JumpApprox
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Counterexamples, Remark 4.2, and Non-Vacuity Kernel Witnesses

Formalizes counterexamples for the four mathematical statement discrepancies identified in
`arXiv:2212.01530`, together with the paper's Remark 4.2 non-differentiability and discontinuity
examples, the small-diameter constant-curvature observation for the ball indicator kernel, and
explicit non-vacuity witnesses for all three radial integrable kernel classes.

## Main declarations

- `erratum_beta_min_inconsistent`, `erratum_beta_min_eq_zero_of_one_le`,
  `erratum_beta_min_sum_at_one`: inconsistency of $\beta = \min\{\alpha - 1, 0\} \ge 0$
- `IsGlobalDecreasingKernel.pos`, `erratum_lemma_2_1_compact_support_inconsistent`:
  incompatibility of $\phi_\varepsilon \in C^\infty_c([0, \infty))$ with $\phi_\varepsilon = \phi$
  on $(\varepsilon, \infty)$ in Lemma 2.1
- `erratum_theorem_1_2_strict_deriv_compact_support_inconsistent`:
  incompatibility of $\phi'(t) < 0$ for all $t > 0$ with compact support in $B_r$ in Theorem 1.2
- `erratum_lemma_4_1_not_differentiable_interior_dim_one`:
  failure of interior directional differentiability of $H^c_\Omega$ in Lemma 4.1
- `remark_4_1_unit_ball_not_differentiable_origin`,
  `remark_4_1_sphereNormalIntegral_discontinuous`:
  2D examples illustrating Remark 4.2
- `nonlocalCurvature_indicator_ball_const_of_subset_ball`,
  `nonlocalCurvature_indicator_ball_const_of_diam_lt`:
  constant signed ball curvature for domains of diameter $< r$
- `isGlobalDecreasingKernel_exp_div`, `isCompactSmoothDecreasingKernel_example`,
  `isCompactJumpDecreasingKernel_rpow`:
  explicit non-vacuity witnesses for all three radial kernel classes

## Source correspondence

Corresponds to the formalization notes on Theorems 1.1–1.3 (`thm:c2beta_bdd`, `thm:c2beta_bdd_2`,
`thm:c2beta_bdd_3`), Lemma 2.1 (`lem:Figalli 2.1`), Lemma 4.1 (`lem:C1differentiability`), and
Lemma 4.4 (`lem:Figalli 2.1 with jump`); the small-diameter discussion preceding Theorem 1.4
(lines 269–271); Remark 4.2 (`rem`, lines 570–572); and the prototypical radial kernel in
equation (1.2) (`eq:exam_kernel`) of `arXiv:2212.01530`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01530

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Pointwise Topology

/-! ### 1. Erratum 1: Hölder exponent typo $\beta = \min\{\alpha - 1, 0\} \ge 0$ -/

section ErratumBetaMin

/-- Erratum 1 (`thm:c2beta_bdd`, `thm:c2beta_bdd_2`, `thm:c2beta_bdd_3`, `lem:Figalli 2.1 with
jump`): for any `α < 1`, no real `β` satisfies both `β = min (α - 1) 0` and `0 ≤ β`. -/
theorem erratum_beta_min_inconsistent {α : ℝ} (hα : α < 1) :
    ¬ ∃ β : ℝ, β = min (α - 1) 0 ∧ 0 ≤ β := by
  rintro ⟨β, hβ, hβnn⟩
  have hlt : min (α - 1) 0 < 0 := min_lt_iff.mpr (Or.inl (by linarith))
  linarith

/-- For `1 ≤ α`, the formula `β = min (α - 1) 0` forces `β = 0`. -/
theorem erratum_beta_min_eq_zero_of_one_le {α β : ℝ} (hα : 1 ≤ α)
    (hβ : β = min (α - 1) 0) : β = 0 := by
  rw [hβ, min_eq_right (by linarith)]

/-- At `α = 1`, the formula `β = min (α - 1) 0` yields `β = 0` and `α + β = 1`, failing the strict
integrability condition `α + β > 1` required in the Appendix proof of Lemma 2.1. -/
theorem erratum_beta_min_sum_at_one {β : ℝ} (hβ : β = min ((1 : ℝ) - 1) 0) :
    β = 0 ∧ (1 : ℝ) + β = 1 := by
  have h0 : β = 0 := erratum_beta_min_eq_zero_of_one_le le_rfl hβ
  exact ⟨h0, by linarith⟩

end ErratumBetaMin

/-! ### 2. Erratum 2: Compact support of $\phi_\varepsilon$ in Lemma 2.1 -/

section ErratumLemma21

/-- Every globally supported strictly decreasing nonnegative radial kernel profile is strictly
positive on `(0, ∞)`. -/
theorem IsGlobalDecreasingKernel.pos {n : ℕ} {α α₁ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsGlobalDecreasingKernel n α α₁ φ) {t : ℝ} (ht : 0 < t) : 0 < φ t := by
  have hlt : φ (t + 1) < φ t :=
    hφ.strictAntiOn ht (show (0 : ℝ) < t + 1 by linarith) (by linarith)
  rw [isGlobalDecreasingKernel_def] at hφ
  linarith [hφ.2.2.2.1 (t + 1) (by linarith)]

/-- Erratum 2 (`lem:Figalli 2.1`): for any `IsGlobalDecreasingKernel n α α₁ φ` and any `ε > 0`, no
compactly supported function `φ_eps : ℝ → ℝ` can agree with `φ` on `(ε, ∞)`. -/
theorem erratum_lemma_2_1_compact_support_inconsistent {n : ℕ} {α α₁ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsGlobalDecreasingKernel n α α₁ φ) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ φ_eps : ℝ → ℝ, HasCompactSupport φ_eps ∧ ∀ t > ε, φ_eps t = φ t := by
  rintro ⟨φ_eps, hcs, hag⟩
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_ball (0 : ℝ)
  set t := max (ε + 1) (|R| + 1)
  have ht_gt_ε : ε < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ht_pos : 0 < t := hε.trans ht_gt_ε
  have ht_ge : |R| + 1 ≤ t := le_max_right _ _
  have ht_not_mem : t ∉ tsupport φ_eps := fun hmem ↦ by
    have hball := hR hmem
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos] at hball
    linarith [le_abs_self R]
  have hzero : φ_eps t = 0 := image_eq_zero_of_notMem_tsupport ht_not_mem
  rw [hag t ht_gt_ε] at hzero
  linarith [hφ.pos ht_pos]

end ErratumLemma21

/-! ### 3. Erratum 3: Strict negative derivative vs. compact support in Theorem 1.2 -/

section ErratumTheorem12

/-- Erratum 3 (`thm:c2beta_bdd_2`): a profile `φ : ℝ → ℝ` vanishing on `[r, ∞)` (`r > 0`) cannot
satisfy `deriv φ t < 0` for all `t > 0`. -/
theorem erratum_theorem_1_2_strict_deriv_compact_support_inconsistent {r : ℝ} (hr : 0 < r)
    {φ : ℝ → ℝ} (hsupp : ∀ t ≥ r, φ t = 0) : ¬ ∀ t > 0, deriv φ t < 0 := by
  intro hneg
  have hmem : Set.Ioi r ∈ 𝓝 (r + 1) := isOpen_Ioi.mem_nhds (show r < r + 1 by linarith)
  have hev : φ =ᶠ[𝓝 (r + 1)] fun _ : ℝ ↦ (0 : ℝ) :=
    Filter.mem_of_superset hmem fun t ht ↦ hsupp t (le_of_lt ht)
  have hd : deriv φ (r + 1) = 0 := by rw [hev.deriv_eq, deriv_const]
  linarith [hneg (r + 1) (by linarith)]

end ErratumTheorem12

/-! ### 4. Erratum 4: Failure of interior directional differentiability in Lemma 4.1 -/

section ErratumLemma41

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma ballVolumeCurvature_fin1_ball3_eq {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    ballVolumeCurvature 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 3)
        (EuclideanSpace.single 0 (2 : ℝ) + t • EuclideanSpace.single 0 (1 : ℝ)) =
      if t ≤ 0 then 2 else 2 - t := by
  set Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 3
  set x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hproj : MeasurePreserving (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) volume volume :=
    TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)
  have hcoord : (x₀ + t • e₀) 0 = 2 + t := by simp [x₀, e₀, EuclideanSpace.single]
  have hset : Ω ∩ Metric.ball (x₀ + t • e₀) 1 =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Set.Ioo (1 + t) (min 3 (3 + t)) := by
    ext y
    change y ∈ Ω ∩ Metric.ball (x₀ + t • e₀) 1 ↔ y 0 ∈ Set.Ioo (1 + t) (min 3 (3 + t))
    rw [Set.mem_inter_iff, Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_eq_norm,
      norm_fin1_eq_abs, norm_fin1_eq_abs]
    have hsub0 : (y - (x₀ + t • e₀)) 0 = y 0 - (2 + t) := by simp [hcoord]
    rw [hsub0, abs_lt, abs_lt, Set.mem_Ioo, lt_min_iff]
    constructor
    · rintro ⟨⟨_, hy3⟩, ⟨hy1, hy2⟩⟩; exact ⟨by linarith, hy3, by linarith⟩
    · rintro ⟨hy1, hy3, hy2⟩; exact ⟨⟨by linarith, hy3⟩, ⟨by linarith, by linarith⟩⟩
  rw [ballVolumeCurvature_eq_volume_real measurableSet_ball, hset, Measure.real,
    hproj.measure_preimage measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (le_min (by linarith) (by linarith)))]
  split_ifs with hle
  · rw [min_eq_right (by linarith)]; ring
  · rw [min_eq_left (by linarith)]; ring

/-- Erratum 4 (`lem:C1differentiability`): even for the smooth connected ball `Ω = B_3(0) ⊆ ℝ¹`
satisfying `HasUniformC1GraphBoundary Ω 1`, the ball-volume functional `ballVolumeCurvature 1 Ω`
fails to be directionally differentiable at the interior point `x₀ = 2 ∈ Ω`. -/
theorem erratum_lemma_4_1_not_differentiable_interior_dim_one :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 3
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    HasUniformC1GraphBoundary Ω 1 ∧ IsPreconnected Ω ∧ x₀ ∈ Ω ∧ ‖e₀‖ = 1 ∧
      ¬ DifferentiableAt ℝ (fun t : ℝ ↦ ballVolumeCurvature 1 Ω (x₀ + t • e₀)) 0 := by
  dsimp only
  set Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 3
  set x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  set g : ℝ → ℝ := fun t ↦ ballVolumeCurvature 1 Ω (x₀ + t • e₀)
  refine ⟨hasUniformC1GraphBoundary_ball (0 : EuclideanSpace ℝ (Fin 1)) zero_lt_one (by norm_num),
    (convex_ball (0 : EuclideanSpace ℝ (Fin 1)) 3).isPreconnected, ?_,
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, norm_fin1_eq_abs]
    simp [x₀, EuclideanSpace.single]
    norm_num
  · intro hdiff
    have hd : HasDerivAt g (deriv g 0) 0 := hdiff.hasDerivAt
    have hg0 : g 0 = 2 := by
      simpa [g, Ω, x₀, e₀] using
        ballVolumeCurvature_fin1_ball3_eq (show (-1 : ℝ) < 0 by norm_num) zero_lt_one
    have hleft : HasDerivWithinAt g 0 (Set.Iio (0 : ℝ)) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iio 0) (2 : ℝ)).congr_of_eventuallyEq ?_ hg0
      refine Filter.mem_of_superset (Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)) fun t ht ↦ ?_
      simpa [g, Ω, x₀, e₀, ht.2.le] using
        ballVolumeCurvature_fin1_ball3_eq ht.1 (ht.2.trans zero_lt_one)
    have hright : HasDerivWithinAt g (-1) (Set.Ioi (0 : ℝ)) 0 := by
      have h1 : HasDerivWithinAt (fun t : ℝ ↦ (2 : ℝ) - t) (-1) (Set.Ioi (0 : ℝ)) 0 := by
        simpa using (hasDerivWithinAt_const (0 : ℝ) (Set.Ioi 0) (2 : ℝ)).fun_sub
          (hasDerivWithinAt_id (0 : ℝ) (Set.Ioi 0))
      refine h1.congr_of_eventuallyEq ?_ (by simpa using hg0)
      refine Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
      have hnot : ¬ t ≤ 0 := not_le.mpr ht.1
      simpa [g, Ω, x₀, e₀, hnot] using
        ballVolumeCurvature_fin1_ball3_eq (by linarith [ht.1]) ht.2
    have hd0 : deriv g 0 = 0 :=
      (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0)).symm.trans
        (hleft.derivWithin (uniqueDiffWithinAt_Iio 0))
    have hd1 : deriv g 0 = -1 :=
      (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
        (hright.derivWithin (uniqueDiffWithinAt_Ioi 0))
    linarith

end ErratumLemma41

/-! ### 5. Remark 4.2: 2D non-differentiability and discontinuity of $F(0, e, \lambda)$ -/

section Remark41

private lemma norm_sq_fin2 (y : EuclideanSpace ℝ (Fin 2)) :
    ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma volume_preserving_fin2_prod :
    MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
        (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)))
      volume volume :=
  (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2))

private lemma ballVolumeCurvature_unitBall_even (t : ℝ) :
    ballVolumeCurvature 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
        ((-t) • EuclideanSpace.single 0 (1 : ℝ)) =
      ballVolumeCurvature 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (t • EuclideanSpace.single 0 (1 : ℝ)) := by
  set B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  rw [ballVolumeCurvature_eq_volume_real measurableSet_ball,
    ballVolumeCurvature_eq_volume_real measurableSet_ball, Measure.real, Measure.real]
  have hpre : Neg.neg ⁻¹' (B ∩ Metric.ball (t • e₀) 1) = B ∩ Metric.ball ((-t) • e₀) 1 := by
    ext y
    simp only [Set.mem_preimage, Set.mem_inter_iff, B, Metric.mem_ball, dist_zero_right, norm_neg]
    have heq : -y - t • e₀ = -(y - (-t) • e₀) := by module
    rw [dist_eq_norm, dist_eq_norm, heq, norm_neg]
  have hmp : MeasurePreserving (Neg.neg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      volume volume := Measure.measurePreserving_neg volume
  rw [← hpre, hmp.measure_preimage
    (measurableSet_ball.inter measurableSet_ball).nullMeasurableSet]

private lemma ballVolumeCurvature_unitBall_le_sub {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 4) :
    ballVolumeCurvature 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (t • EuclideanSpace.single 0 (1 : ℝ)) ≤
      ballVolumeCurvature 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 - t := by
  set B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set Φ : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ))
  set T : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.2 ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∧
      -Real.sqrt (1 - p.2 ^ 2) < p.1 ∧ p.1 < t - Real.sqrt (1 - p.2 ^ 2)}
  set S : Set (EuclideanSpace ℝ (Fin 2)) := Φ ⁻¹' T
  have hT_meas : MeasurableSet T :=
    (measurableSet_Ioo.preimage measurable_snd).inter
      ((measurableSet_lt (by fun_prop) measurable_fst).inter
        (measurableSet_lt measurable_fst (by fun_prop)))
  have hS_meas : MeasurableSet S := hT_meas.preimage Φ.measurable
  have hS_sub : S ⊆ B \ Metric.ball (t • e₀) 1 := by
    intro y hy
    have hT : y 1 ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∧
        -Real.sqrt (1 - (y 1) ^ 2) < y 0 ∧ y 0 < t - Real.sqrt (1 - (y 1) ^ 2) := hy
    have hrad_gt : (1 / 4 : ℝ) < 1 - (y 1) ^ 2 := by nlinarith [hT.1.1, hT.1.2]
    have hsqrt_gt : (1 / 2 : ℝ) < Real.sqrt (1 - (y 1) ^ 2) := by
      have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      exact hsq ▸ Real.sqrt_lt_sqrt (by norm_num) hrad_gt
    have hsqrt_sq : (Real.sqrt (1 - (y 1) ^ 2)) ^ 2 = 1 - (y 1) ^ 2 :=
      Real.sq_sqrt (by linarith)
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      have hy0_lt_zero : y 0 < 0 := by linarith [hT.2.2, hsqrt_gt, ht1]
      have hnsq : ‖y‖ ^ 2 < 1 ^ 2 := by
        rw [norm_sq_fin2]; nlinarith [hT.2.1, hy0_lt_zero, hsqrt_sq]
      nlinarith [norm_nonneg y]
    · rw [Metric.mem_ball, dist_eq_norm, not_lt]
      have hcoord0 : (y - t • e₀) 0 = y 0 - t := by simp [e₀, EuclideanSpace.single]
      have hcoord1 : (y - t • e₀) 1 = y 1 := by simp [e₀, EuclideanSpace.single]
      have hnsq : 1 < ‖y - t • e₀‖ ^ 2 := by
        rw [norm_sq_fin2, hcoord0, hcoord1]
        nlinarith [hT.2.2, hsqrt_gt, hsqrt_sq]
      nlinarith [norm_nonneg (y - t • e₀)]
  have hvol_T : volume T = ENNReal.ofReal t := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hT_meas]
    have hslice : ∀ b : ℝ,
        volume ((fun a : ℝ ↦ (a, b)) ⁻¹' T) =
          (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ ↦ ENNReal.ofReal t) b := by
      intro b
      by_cases hb : b ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)
      · have hpre : ((fun a : ℝ ↦ (a, b)) ⁻¹' T) =
            Set.Ioo (-Real.sqrt (1 - b ^ 2)) (t - Real.sqrt (1 - b ^ 2)) := by
          ext a; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hb, h⟩⟩
        rw [hpre, Real.volume_Ioo, Set.indicator_of_mem hb]
        congr 1; ring
      · have hpre : ((fun a : ℝ ↦ (a, b)) ⁻¹' T) = ∅ := by
          ext a; exact ⟨fun h ↦ hb h.1, False.elim⟩
        rw [hpre, measure_empty, Set.indicator_of_notMem hb]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
    norm_num
  have hvol_S : volume S = ENNReal.ofReal t := by
    rw [volume_preserving_fin2_prod.measure_preimage hT_meas.nullMeasurableSet, hvol_T]
  have hdisj : Disjoint (B ∩ Metric.ball (t • e₀) 1) S :=
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ (hS_sub hy2).2 hy1.2
  have hmeas_le : volume (B ∩ Metric.ball (t • e₀) 1) + volume S ≤ volume B := by
    rw [← measure_union hdisj hS_meas]
    exact measure_mono (Set.union_subset Set.inter_subset_left (hS_sub.trans Set.sdiff_subset))
  have hfin_int : volume (B ∩ Metric.ball (t • e₀) 1) ≠ ⊤ :=
    (measure_mono Set.inter_subset_left |>.trans_lt measure_ball_lt_top).ne
  have hreal_le : volume.real (B ∩ Metric.ball (t • e₀) 1) + t ≤ volume.real B := by
    have h1 := ENNReal.toReal_mono measure_ball_lt_top.ne hmeas_le
    rw [ENNReal.toReal_add hfin_int (hvol_S ▸ ENNReal.ofReal_ne_top), hvol_S,
      ENNReal.toReal_ofReal ht0.le] at h1
    exact h1
  rw [ballVolumeCurvature_eq_volume_real measurableSet_ball,
    ballVolumeCurvature_eq_volume_real measurableSet_ball, Set.inter_self]
  linarith

/-- Non-differentiability without the uniform $C^1$-graph condition: for the unit disk
`Ω = B_1(0) ⊆ ℝ²` with kernel radius `r = 1`, `ballVolumeCurvature 1 Ω` is not directionally
differentiable at the origin. -/
theorem remark_4_1_unit_ball_not_differentiable_origin :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ‖e₀‖ = 1 ∧ ¬ DifferentiableAt ℝ (fun t : ℝ ↦ ballVolumeCurvature 1 Ω (t • e₀)) 0 := by
  dsimp only
  set Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set g : ℝ → ℝ := fun t ↦ ballVolumeCurvature 1 Ω (t • e₀)
  refine ⟨(EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0, fun hdiff ↦ ?_⟩
  have hd : HasDerivAt g (deriv g 0) 0 := hdiff.hasDerivAt
  have heven : (fun t : ℝ ↦ g (-t)) = g := funext ballVolumeCurvature_unitBall_even
  have hd_neg : HasDerivAt g (-(deriv g 0)) 0 := by
    have hd' : HasDerivAt g (deriv g 0) (-0) := by simpa using hd
    have hcomp := hd'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have hfun : g ∘ Neg.neg = g := heven
    rw [hfun] at hcomp
    simpa using hcomp
  have hd0 : deriv g 0 = 0 := by linarith [hd.unique hd_neg]
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - g 0)) (𝓝[>] 0) (𝓝 (deriv g 0)) := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun t ht ↦ ne_of_gt ht
    simpa [smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsWithin_mono 0 hsub)
  have hle_neg1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (g t - g 0) ≤ -1 := by
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)) fun t ht ↦ ?_
    have hsub : g t - g 0 ≤ -t := by
      have hg := ballVolumeCurvature_unitBall_le_sub ht.1 ht.2
      have hg0 : g 0 = ballVolumeCurvature 1 Ω 0 := by simp [g]
      linarith
    calc t⁻¹ * (g t - g 0) ≤ t⁻¹ * (-t) :=
          mul_le_mul_of_nonneg_left hsub (inv_pos.mpr ht.1).le
      _ = -1 := by field_simp [ht.1.ne']
  linarith [le_of_tendsto hslope hle_neg1]

/-- Discontinuity of the spherical normal integral when the boundary follows part of `∂B_1(0)`:
for the open right half-disk `Ω = B_1(0) ∩ {y | 0 < y 0} ⊆ ℝ²`, the boundary passes through `0`
and `lam ↦ sphereNormalIntegral Ω 0 e₀ lam` is discontinuous at `lam = 1`. -/
theorem remark_4_1_sphereNormalIntegral_discontinuous :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {y | 0 < y 0}
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier Ω ∧ ‖e₀‖ = 1 ∧
      ¬ ContinuousAt (sphereNormalIntegral Ω 0 e₀) 1 := by
  dsimp only
  set Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {y | 0 < y 0}
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
  have hΩ_open : IsOpen Ω :=
    Metric.isOpen_ball.inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous)
  have h0_fr : (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier Ω := by
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, ?_⟩
    · set δ := min (ε / 2) (1 / 2)
      have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
      refine ⟨δ • e₀, ⟨?_, ?_⟩, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos,
          he₀_norm, mul_one]
        exact (min_le_right _ _).trans_lt (by norm_num)
      · simpa [e₀, EuclideanSpace.single] using hδpos
      · rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos, he₀_norm, mul_one]
        exact (min_le_left _ _).trans_lt (by linarith)
    · rw [hΩ_open.interior_eq]
      intro h0
      exact lt_irrefl (0 : ℝ) h0.2
  refine ⟨h0_fr, he₀_norm, fun hcont ↦ ?_⟩
  have hF1 : sphereNormalIntegral Ω 0 e₀ 1 = 0 := by
    rw [sphereNormalIntegral_def]
    have hzero : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Ω.indicator (fun _ ↦ (1 : ℝ)) ((0 : EuclideanSpace ℝ (Fin 2)) +
          (1 : ℝ) • (θ : EuclideanSpace ℝ (Fin 2))) *
          inner ℝ e₀ (θ : EuclideanSpace ℝ (Fin 2)) = 0 := fun θ ↦ by
      have hnot : (0 : EuclideanSpace ℝ (Fin 2)) +
          (1 : ℝ) • (θ : EuclideanSpace ℝ (Fin 2)) ∉ Ω := fun hmem ↦ by
        have hball : ‖(θ : EuclideanSpace ℝ (Fin 2))‖ < 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using hmem.1
        rw [norm_eq_of_mem_sphere θ] at hball
        exact lt_irrefl 1 hball
      rw [Set.indicator_of_notMem hnot, zero_mul]
    simp_rw [hzero, integral_zero, mul_zero]
  set c : ℝ := ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    max ((θ : EuclideanSpace ℝ (Fin 2)) 0) 0 ∂volume.toSphere
  have hF_Ioo : ∀ lam ∈ Set.Ioo (0 : ℝ) 1, sphereNormalIntegral Ω 0 e₀ lam = -lam * c := by
    intro lam hlam
    rw [sphereNormalIntegral_def]
    simp only [Nat.reduceSub, pow_one]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    have hinner : inner ℝ e₀ (θ : EuclideanSpace ℝ (Fin 2)) =
        (θ : EuclideanSpace ℝ (Fin 2)) 0 := by simp [e₀]
    have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 2)) + lam • (θ : EuclideanSpace ℝ (Fin 2))‖ = lam := by
      rw [zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos hlam.1, norm_eq_of_mem_sphere θ,
        mul_one]
    have hmem_iff : (0 : EuclideanSpace ℝ (Fin 2)) + lam • (θ : EuclideanSpace ℝ (Fin 2)) ∈ Ω ↔
        0 < (θ : EuclideanSpace ℝ (Fin 2)) 0 := by
      refine ⟨fun hmem ↦ pos_of_mul_pos_right (by simpa using hmem.2) hlam.1.le, fun hpos ↦ ?_⟩
      exact ⟨by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hlam.2,
        by simpa using mul_pos hlam.1 hpos⟩
    rw [hinner]
    by_cases hθ : 0 < (θ : EuclideanSpace ℝ (Fin 2)) 0
    · rw [Set.indicator_of_mem (hmem_iff.mpr hθ), one_mul, max_eq_left hθ.le]
    · rw [Set.indicator_of_notMem (mt hmem_iff.mp hθ), zero_mul, max_eq_right (not_lt.mp hθ)]
  have hc_pos : 0 < c := by
    set U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      {θ | (1 / 2 : ℝ) < (θ : EuclideanSpace ℝ (Fin 2)) 0}
    have hU_meas : MeasurableSet U :=
      (isOpen_lt continuous_const
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)).measurableSet
    have hf_int : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        max ((θ : EuclideanSpace ℝ (Fin 2)) 0) 0) volume.toSphere :=
      (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val).max
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hle : ∫ θ, U.indicator (fun _ ↦ (1 / 2 : ℝ)) θ ∂volume.toSphere ≤ c := by
      refine integral_mono ((integrable_const (1 / 2 : ℝ)).indicator hU_meas) hf_int fun θ ↦ ?_
      by_cases hθ : θ ∈ U
      · rw [Set.indicator_of_mem hθ]; exact (le_of_lt hθ).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hθ]; exact le_max_right _ _
    have hball_sub : Metric.ball ((1 / 2 : ℝ) • e₀) (1 / 8) ⊆
        Set.Ioo (0 : ℝ) 1 •
          ((Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
            EuclideanSpace ℝ (Fin 2)) '' U) := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hnorm_c : ‖(1 / 2 : ℝ) • e₀‖ = 1 / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), he₀_norm, mul_one]
      have hy_lt : ‖y‖ < 5 / 8 := by
        have := norm_add_le (y - (1 / 2 : ℝ) • e₀) ((1 / 2 : ℝ) • e₀)
        simp only [sub_add_cancel] at this; linarith
      have hy_gt : 3 / 8 < ‖y‖ := by
        have := norm_sub_norm_le ((1 / 2 : ℝ) • e₀) y
        rw [norm_sub_rev] at this; linarith
      have hy_pos : 0 < ‖y‖ := by linarith
      have hy0_gt : 3 / 8 < y 0 := by
        have habs : |y 0 - 1 / 2| ≤ ‖y - (1 / 2 : ℝ) • e₀‖ := by
          have hsq : (y 0 - 1 / 2) ^ 2 ≤ ‖y - (1 / 2 : ℝ) • e₀‖ ^ 2 := by
            rw [norm_sq_fin2]
            have h0 : (y - (1 / 2 : ℝ) • e₀) 0 = y 0 - 1 / 2 := by
              simp [e₀, EuclideanSpace.single]
            rw [h0]; nlinarith [sq_nonneg ((y - (1 / 2 : ℝ) • e₀) 1)]
          nlinarith [abs_nonneg (y 0 - 1 / 2), sq_abs (y 0 - 1 / 2),
            norm_nonneg (y - (1 / 2 : ℝ) • e₀)]
        linarith [(abs_lt.mp (habs.trans_lt hy)).1]
      set u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        ⟨‖y‖⁻¹ • y, by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hy_pos), inv_mul_cancel₀ hy_pos.ne']⟩
      have hu_mem : u ∈ U := by
        change (1 / 2 : ℝ) < (‖y‖⁻¹ • y) 0
        simp only [PiLp.smul_apply, smul_eq_mul]
        rw [inv_mul_eq_div, lt_div_iff₀ hy_pos]; linarith
      exact ⟨‖y‖, ⟨hy_pos, by linarith⟩, (u : EuclideanSpace ℝ (Fin 2)), ⟨u, hu_mem, rfl⟩,
        by simp [u, smul_smul, mul_inv_cancel₀ hy_pos.ne']⟩
    have hvol_U_pos : 0 < volume.toSphere U := by
      rw [(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere_apply' hU_meas]
      have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞) ≠ 0 := by
        rw [finrank_euclideanSpace_fin]; norm_num
      exact ENNReal.mul_pos hdim
        ((Metric.measure_ball_pos volume _ (by norm_num)).trans_le (measure_mono hball_sub)).ne'
    have hvol_real : 0 < (volume.toSphere U).toReal :=
      ENNReal.toReal_pos hvol_U_pos.ne' (measure_lt_top volume.toSphere U).ne
    have hval : ∫ θ, U.indicator (fun _ ↦ (1 / 2 : ℝ)) θ ∂volume.toSphere =
        (volume.toSphere U).toReal * (1 / 2 : ℝ) := by
      rw [integral_indicator hU_meas, setIntegral_const, smul_eq_mul, Measure.real]
    linarith
  have hlim_zero : Tendsto (sphereNormalIntegral Ω 0 e₀) (𝓝[<] 1) (𝓝 0) :=
    hF1 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_negc : Tendsto (sphereNormalIntegral Ω 0 e₀) (𝓝[<] 1) (𝓝 (-c)) := by
    have hlin : Tendsto (fun lam : ℝ ↦ -lam * c) (𝓝[<] 1) (𝓝 (-1 * c)) :=
      ((continuous_neg.mul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [neg_one_mul] at hlin
    exact hlin.congr' (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one)
      fun lam hlam ↦ (hF_Ioo lam hlam).symm)
  linarith [tendsto_nhds_unique hlim_negc hlim_zero]

end Remark41

/-! ### 6. Small-diameter constant curvature for the ball indicator kernel -/

section SmallDiameter

/-- Section 1.2 (lines 269–271): if a measurable set `Ω ⊆ ℝⁿ` satisfies `Ω ⊆ B_r(x)` for every
`x ∈ ∂Ω`, then its signed ball curvature `signedBallCurvature r Ω` is constant on `∂Ω`, equal to
`|B_r(0)| - 2 |Ω|`, regardless of whether `Ω` is a ball. -/
theorem nonlocalCurvature_indicator_ball_const_of_subset_ball {n : ℕ} {r : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (hsub : ∀ x ∈ frontier Ω, Ω ⊆ Metric.ball x r) :
    ∀ x ∈ frontier Ω,
      signedBallCurvature r Ω x =
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) - 2 * volume.real Ω := by
  intro x hx
  rw [signedBallCurvature_eq_volume_sub_two_mul hΩ x, ballVolumeCurvature_eq_volume_real hΩ x,
    Set.inter_eq_left.mpr (hsub x hx)]

/-- In particular, any bounded measurable set `Ω ⊆ ℝⁿ` with `Metric.diam Ω < r` has constant
signed ball curvature `|B_r(0)| - 2 |Ω|` on `∂Ω`. -/
theorem nonlocalCurvature_indicator_ball_const_of_diam_lt {n : ℕ} {r : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (hdiam : Metric.diam Ω < r) :
    ∀ x ∈ frontier Ω,
      signedBallCurvature r Ω x =
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) - 2 * volume.real Ω := by
  refine nonlocalCurvature_indicator_ball_const_of_subset_ball hΩ fun x hx y hy ↦ ?_
  rw [Metric.mem_ball]
  have hle : dist y x ≤ Metric.diam (closure Ω) :=
    Metric.dist_le_diam_of_mem hbdd.closure (subset_closure hy) hx.1
  rw [Metric.diam_closure] at hle
  exact hle.trans_lt hdiam

end SmallDiameter

/-! ### 7. Explicit non-vacuity witnesses for all three radial kernel classes -/

section KernelWitnesses

private lemma pow_mul_exp_neg_le_factorial {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    t ^ m * Real.exp (-t) ≤ (m.factorial : ℝ) := by
  have hm : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h1 : t ^ m ≤ Real.exp t * (m.factorial : ℝ) :=
    (div_le_iff₀ hm).mp (Real.pow_div_factorial_le_exp t ht m)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t), mul_comm]
  exact h1

/-- Non-vacuity witness for `IsGlobalDecreasingKernel`: for every `n ≥ 1`,
`φ(t) = Real.exp (-t) / t ^ (n - 1)` belongs to `IsGlobalDecreasingKernel n 1 1`. -/
theorem isGlobalDecreasingKernel_exp_div {n : ℕ} (hn : 1 ≤ n) :
    IsGlobalDecreasingKernel n 1 1 (fun t : ℝ ↦ Real.exp (-t) / t ^ (n - 1)) := by
  set k : ℕ := n - 1
  set φ : ℝ → ℝ := fun t ↦ Real.exp (-t) / t ^ k
  have hk_cast : ((k : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [k, Nat.cast_sub hn]
  have hderiv : ∀ t > 0,
      HasDerivAt φ (-(Real.exp (-t) / t ^ k) * (1 + (k : ℝ) / t)) t := fun t ht ↦ by
    have hnum : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hq := hnum.div (hasDerivAt_pow k t) (pow_ne_zero k ht.ne')
    convert hq using 1
    rcases k with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]; field_simp [ht.ne']; ring
  rw [isGlobalDecreasingKernel_def]
  refine ⟨zero_lt_one, zero_lt_one, ?_, ?_, ?_, 2 * (n : ℝ) + 4, by positivity, ?_⟩
  · exact (Real.contDiff_exp.comp contDiff_neg).contDiffOn.div
      (contDiff_id.pow k).contDiffOn fun t ht ↦ pow_ne_zero k (ne_of_gt ht)
  · intro t ht; exact div_nonneg (Real.exp_pos _).le (pow_nonneg ht.le _)
  · intro t ht
    rw [(hderiv t ht).deriv]
    have h1 : 0 < Real.exp (-t) / t ^ k := div_pos (Real.exp_pos _) (pow_pos ht _)
    have h2 : 0 < 1 + (k : ℝ) / t := by positivity
    nlinarith
  · intro t ht
    have he0 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he1 : t * Real.exp (-t) ≤ 1 := by simpa using pow_mul_exp_neg_le_factorial ht.le 1
    have he2 : t ^ 2 * Real.exp (-t) ≤ 2 := by
      simpa [Nat.factorial] using pow_mul_exp_neg_le_factorial ht.le 2
    have he3 : t ^ 3 * Real.exp (-t) ≤ 6 := by
      simpa [Nat.factorial] using pow_mul_exp_neg_le_factorial ht.le 3
    have hpow_k : t ^ ((n : ℝ) - 1) = t ^ k := by rw [← hk_cast, Real.rpow_natCast]
    have hpow_n : t ^ ((n : ℝ) + 1 - 1) = t ^ n := by rw [add_sub_cancel_right, Real.rpow_natCast]
    have hpow_n1 : t ^ ((n : ℝ) + 1) = t ^ (n + 1) := by rw [← Nat.cast_add_one, Real.rpow_natCast]
    have hpow_n2 : t ^ ((n : ℝ) + 1 + 1) = t ^ (n + 2) := by
      rw [add_assoc, show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, ← Nat.cast_add,
        Real.rpow_natCast]
    have hderiv_abs : |deriv φ t| = (Real.exp (-t) / t ^ k) * (1 + (k : ℝ) / t) := by
      rw [(hderiv t ht).deriv, neg_mul, abs_neg, abs_of_nonneg (by positivity)]
    refine ⟨le_min ?_ ?_, le_min ?_ ?_⟩
    · rw [hpow_k]; exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg ht.le _)
    · rw [hpow_n1, div_le_div_iff₀ (pow_pos ht _) (pow_pos ht _),
        show t ^ (n + 1) = t ^ 2 * t ^ k by rw [← pow_add, show 2 + k = n + 1 by omega],
        show Real.exp (-t) * (t ^ 2 * t ^ k) = (t ^ 2 * Real.exp (-t)) * t ^ k by ring]
      exact mul_le_mul_of_nonneg_right
        (he2.trans (by linarith [Nat.cast_nonneg (α := ℝ) n])) (pow_nonneg ht.le _)
    · rw [hderiv_abs, hpow_n]
      have hrew : (Real.exp (-t) / t ^ k) * (1 + (k : ℝ) / t) =
          (t * Real.exp (-t) + (k : ℝ) * Real.exp (-t)) / t ^ n := by
        rw [show t ^ n = t ^ k * t by rw [← pow_succ, Nat.sub_add_cancel hn]]
        field_simp [ht.ne']
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg ht.le _)
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    · rw [hderiv_abs, hpow_n2]
      have hrew : (Real.exp (-t) / t ^ k) * (1 + (k : ℝ) / t) =
          (t ^ 3 * Real.exp (-t) + (k : ℝ) * (t ^ 2 * Real.exp (-t))) / t ^ (n + 2) := by
        rw [show t ^ (n + 2) = t ^ k * t ^ 3 by rw [← pow_add, show k + 3 = n + 2 by omega]]
        field_simp [ht.ne']
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg ht.le _)
      have hk_mul : (k : ℝ) * (t ^ 2 * Real.exp (-t)) ≤ (k : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left he2 (Nat.cast_nonneg k)
      linarith

/-- Non-vacuity witness for the repaired compact smooth kernel class
`IsCompactSmoothDecreasingKernel`: for every `n ≥ 1` and `r > 0`,
`φ(t) = expNegInvGlue (r - t)` belongs to `IsCompactSmoothDecreasingKernel n r n`. -/
theorem isCompactSmoothDecreasingKernel_example {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    IsCompactSmoothDecreasingKernel n r n (fun t : ℝ ↦ expNegInvGlue (r - t)) := by
  set φ : ℝ → ℝ := fun t ↦ expNegInvGlue (r - t)
  have hderiv : ∀ t : ℝ,
      HasDerivAt φ (-((r - t)⁻¹ ^ 2 * expNegInvGlue (r - t))) t := fun t ↦ by
    have h1 := expNegInvGlue.hasDerivAt (r - t)
    have h2 : HasDerivAt (fun s : ℝ ↦ r - s) (-1) t := by
      simpa using (hasDerivAt_const t r).fun_sub (hasDerivAt_id t)
    simpa [φ, Function.comp_def] using h1.comp t h2
  rw [isCompactSmoothDecreasingKernel_def]
  refine ⟨hr, Nat.cast_pos.mpr (by omega),
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).contDiffOn,
    fun t _ ↦ expNegInvGlue.nonneg (r - t), ?_,
    fun t ht ↦ expNegInvGlue.zero_of_nonpos (by linarith),
    max 1 (2 * r), by positivity, ?_⟩
  · intro t ht
    rw [(hderiv t).deriv]
    have hpos1 : 0 < (r - t)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr (sub_pos.mpr ht.2))
    have hpos2 : 0 < expNegInvGlue (r - t) := expNegInvGlue.pos_of_pos (sub_pos.mpr ht.2)
    nlinarith
  · intro t ht
    refine ⟨?_, ?_⟩
    · rw [sub_self, Real.rpow_zero, div_one]
      exact (expNegInvGlue.lt_one (r - t)).le.trans (le_max_left _ _)
    · rw [add_sub_cancel_left, Real.rpow_one, (hderiv t).deriv, abs_neg,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))]
      by_cases htr : t < r
      · have hrt : 0 < r - t := sub_pos.mpr htr
        have hglue : expNegInvGlue (r - t) = Real.exp (-(r - t)⁻¹) := by
          simp [expNegInvGlue, not_le.mpr hrt]
        rw [hglue]
        have hbd2 : (r - t)⁻¹ ^ 2 * Real.exp (-(r - t)⁻¹) ≤ 2 := by
          simpa [Nat.factorial] using
            pow_mul_exp_neg_le_factorial (inv_nonneg.mpr hrt.le) 2
        have h2le : (2 : ℝ) ≤ max 1 (2 * r) / t := by
          rw [le_div_iff₀ ht]; exact (by linarith : 2 * t ≤ 2 * r).trans (le_max_right _ _)
        exact hbd2.trans h2le
      · rw [expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]
        exact div_nonneg (by positivity) ht.le

/-- Non-vacuity witness for `IsCompactJumpDecreasingKernel` matching equation (1.2)
(`eq:exam_kernel`) of `arXiv:2212.01530`: for `r > 0` and `0 < α < n`,
`φ(t) = t ^ (α - n)` belongs to `IsCompactJumpDecreasingKernel n r α`. -/
theorem isCompactJumpDecreasingKernel_rpow {n : ℕ} {r α : ℝ} (hr : 0 < r)
    (hα : 0 < α) (hαn : α < (n : ℝ)) :
    IsCompactJumpDecreasingKernel n r α (fun t : ℝ ↦ t ^ (α - (n : ℝ))) := by
  set φ : ℝ → ℝ := fun t ↦ t ^ (α - (n : ℝ))
  have hderiv : ∀ t > 0, HasDerivAt φ ((α - (n : ℝ)) * t ^ (α - (n : ℝ) - 1)) t := fun t ht ↦ by
    simpa using (hasDerivAt_id t).rpow_const (Or.inl ht.ne')
  rw [isCompactJumpDecreasingKernel_def]
  refine ⟨hr, hα, contDiffOn_id.rpow_const_of_ne fun t ht ↦ ne_of_gt ht,
    fun t ht ↦ Real.rpow_nonneg ht.le _, ?_, Real.rpow_pos_of_pos hr _,
    max 1 ((n : ℝ) - α), by positivity, ?_⟩
  · intro t ht
    rw [(hderiv t ht.1).deriv]
    exact mul_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos ht.1 _)
  · intro t ht
    have htpos : 0 < t := ht.1
    refine ⟨?_, ?_⟩
    · change t ^ (α - (n : ℝ)) ≤ max 1 ((n : ℝ) - α) / t ^ ((n : ℝ) - α)
      rw [show t ^ (α - (n : ℝ)) = 1 / t ^ ((n : ℝ) - α) by
        rw [one_div, ← Real.rpow_neg htpos.le, neg_sub]]
      exact div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg htpos.le _)
    · rw [(hderiv t htpos).deriv, abs_mul, abs_of_neg (by linarith),
        abs_of_pos (Real.rpow_pos_of_pos htpos _)]
      have heq : -(α - (n : ℝ)) * t ^ (α - (n : ℝ) - 1) =
          ((n : ℝ) - α) / t ^ ((n : ℝ) + 1 - α) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg htpos.le]
        congr 1
        · ring
        · congr 1; ring
      rw [heq]
      exact div_le_div_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg htpos.le _)

end KernelWitnesses

end Papers.arxiv_2212_01530
