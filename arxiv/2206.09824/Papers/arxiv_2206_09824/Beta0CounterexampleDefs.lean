module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh P. N. Le, Thuy T. Le, Loc H. Nguyen,
   "The Carleman convexification method for Hamilton-Jacobi equations on the whole space",
   arXiv:2206.09824, https://arxiv.org/abs/2206.09824, DOI:
   https://doi.org/10.1016/j.camwa.2024.02.021. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_09824.PointwiseCarlemanDefs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# WKB Counterexample Building Blocks for Theorem 3.1 ($\beta_0$ Uniformity)

Provides the two-dimensional elliptic matrix field, smooth localized bump, oscillatory phase, and
Taylor cancellation estimates used in `Papers.arxiv_2206_09824.Beta0Counterexample` to refute the
printed domain-independent $\beta_0$ claim in Theorem 3.1 (`main.tex:480`, `arXiv:2206.09824v1`).

## Main declarations

* `b0E0`, `b0E1`, `b0PairToEuclid_measurePreserving`: 2D coordinate basis and volume preservation.
* `b0CounterA`, `b0CounterA_elliptic_and_c1`: uniformly elliptic $C^1$-bounded matrix field.
* `b0Bump`, `b0Bump_grad_and_div_bound`: smooth radial cutoff and scaled $C^2$ derivative bounds.
* `b0Psi`, `b0Psi_grad_and_div`: WKB phase function and its gradient / elliptic divergence.
* `b0_ellipticDivOp_mul`, `b0_ellipticDivOp_cos_mul`, `b0_taylor_p1_p2_bounds`: product/cosine
  operator rules and quadratic Taylor cancellation of the leading $\lambda^2$ eikonal brackets.

## Source correspondence

Supports `not_theorem_3_1_beta0_indep_of_domain` in `Papers.arxiv_2206_09824.Beta0Counterexample`
for `main.tex` (`arXiv:2206.09824v1`), Section 3, Theorem 3.1 (`main.tex` line 480).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09824

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.PDE Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

section Beta0CounterexampleDefs


/-- First standard basis vector in $\mathbb{R}^2$. -/
def b0E0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)

/-- Second standard basis vector in $\mathbb{R}^2$. -/
def b0E1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)

/-- Coordinate values of `b0E0`. -/
theorem b0E0_apply : b0E0 0 = 1 ∧ b0E0 1 = 0 := by
  simp [b0E0]

/-- Coordinate values of `b0E1`. -/
theorem b0E1_apply : b0E1 0 = 0 ∧ b0E1 1 = 1 := by
  simp [b0E1]

/-- Unit norm of `b0E0`. -/
theorem b0E0_norm : ‖b0E0‖ = 1 := by
  simp [b0E0, PiLp.norm_single]

private def b0Fin2ProdEquiv : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun w ↦ (WithLp.ofLp w).1 • b0E0 + (WithLp.ofLp w).2 • b0E1
    invFun := fun x ↦ WithLp.toLp 2 (x 0, x 1)
    map_add' := fun a b ↦ by
      ext i; fin_cases i <;> simp [b0E0, b0E1, add_smul]
    map_smul' := fun c a ↦ by
      ext i; fin_cases i <;> simp [b0E0, b0E1, smul_smul]
    left_inv := fun w ↦ WithLp.ofLp_injective 2 (Prod.ext
      (by simp [b0E0, b0E1]) (by simp [b0E0, b0E1]))
    right_inv := fun x ↦ by
      ext i; fin_cases i <;> simp [b0E0, b0E1]
    norm_map' := fun w ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [b0E0, b0E1, Real.norm_eq_abs, sq_abs] }

/-- Translation and identification of $\mathbb{R} \times \mathbb{R}$ with $\mathbb{R}^2$ centered
at $r_0 e_0$ is measure-preserving. -/
theorem b0PairToEuclid_measurePreserving (r₀ : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (r₀ + p.1) • b0E0 + p.2 • b0E1) volume volume := by
  have h1 : MeasurePreserving (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ)) volume volume :=
    WithLp.volume_preserving_toLp ℝ ℝ
  have h2 : MeasurePreserving b0Fin2ProdEquiv volume volume := b0Fin2ProdEquiv.measurePreserving
  have h3 : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ r₀ • b0E0 + x) volume volume :=
    measurePreserving_add_left volume (r₀ • b0E0)
  have hcoe (w : WithLp 2 (ℝ × ℝ)) :
      b0Fin2ProdEquiv w = (WithLp.ofLp w).1 • b0E0 + (WithLp.ofLp w).2 • b0E1 := rfl
  have heq : (fun p : ℝ × ℝ ↦ (r₀ + p.1) • b0E0 + p.2 • b0E1) =
      (fun x ↦ r₀ • b0E0 + x) ∘ b0Fin2ProdEquiv ∘ WithLp.toLp 2 := by
    ext p i
    fin_cases i <;> simp [hcoe, b0E0, b0E1, add_smul]
  rw [heq]
  exact h3.comp (h2.comp h1)

private def b0DiagD :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight b0E0) -
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

private lemma b0DiagD_apply (ξ : EuclideanSpace ℝ (Fin 2)) :
    b0DiagD ξ 0 = ξ 0 ∧ b0DiagD ξ 1 = -ξ 1 := by
  simp [b0DiagD, b0E0]
  ring

private lemma b0DiagD_opNorm_le : ‖b0DiagD‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  obtain ⟨h0, h1⟩ := b0DiagD_apply ξ
  rw [h0, h1]
  simp [Real.norm_eq_abs, sq_abs]

/-- Smooth 2D elliptic matrix field $A(\mathbf{x}) = I + \frac{x_0 - r_0}{2}\mathrm{diag}(1, -1)$
used for the $\beta_0$ counterexample. -/
def b0CounterA (r₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + ((x 0 - r₀) / 2) • b0DiagD

/-- Coordinate action of `b0CounterA r₀ x`. -/
theorem b0CounterA_apply (r₀ : ℝ) (x ξ : EuclideanSpace ℝ (Fin 2)) :
    b0CounterA r₀ x ξ 0 = (1 + (x 0 - r₀) / 2) * ξ 0 ∧
    b0CounterA r₀ x ξ 1 = (1 - (x 0 - r₀) / 2) * ξ 1 := by
  obtain ⟨h0, h1⟩ := b0DiagD_apply ξ
  simp only [b0CounterA, add_apply, ContinuousLinearMap.id_apply,
    FunLike.coe_smul, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, h0, h1]
  constructor <;> ring

/-- Smoothness of `b0CounterA r₀`. -/
theorem b0CounterA_contDiff (r₀ : ℝ) : ContDiff ℝ ∞ (b0CounterA r₀) := by
  have hproj : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 - r₀) / 2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.sub contDiff_const).div_const 2
  exact contDiff_const.add (hproj.smul contDiff_const)

/-- Uniform ellipticity ($\Lambda = 2$) and uniform $C^1$ bounds $\|A\|, \|DA\| \le 4$ on
$\overline{B(r_0 e_0, 1/2)}$ for `b0CounterA r₀`. -/
theorem b0CounterA_elliptic_and_c1 {r₀ : ℝ} :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (r₀ • b0E0) (1 / 2)
    EllipticMatrixField Ω 2 (b0CounterA r₀) ∧
      (∀ x ∈ closure Ω, ‖b0CounterA r₀ x‖ ≤ 4 ∧ ‖fderiv ℝ (b0CounterA r₀) x‖ ≤ 4) := by
  intro Ω
  have hcl_sub : closure Ω ⊆ Metric.closedBall (r₀ • b0E0) (1 / 2) :=
    closure_ball_subset_closedBall
  have hcoord_le : ∀ x ∈ closure Ω, |x 0 - r₀| ≤ 1 / 2 := fun x hx ↦ by
    have hball : ‖x - r₀ • b0E0‖ ≤ 1 / 2 := by
      simpa [dist_eq_norm] using hcl_sub hx
    have h0 : |x 0 - r₀| = |(x - r₀ • b0E0) 0| := by simp [b0E0]
    exact h0.symm ▸ (by simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (x - r₀ • b0E0) 0).trans hball)
  refine ⟨?_, ?_⟩
  · rw [ellipticMatrixField_iff]
    refine ⟨by norm_num, fun x _ ↦ (b0CounterA_contDiff r₀).contDiffAt.of_le (by decide),
      fun x _ ξ η ↦ ?_, fun x hx ξ ↦ ?_⟩
    · obtain ⟨hξ0, hξ1⟩ := b0CounterA_apply r₀ x ξ
      obtain ⟨hη0, hη1⟩ := b0CounterA_apply r₀ x η
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [star_trivial, hξ0, hξ1, hη0, hη1]
      ring
    · obtain ⟨hξ0, hξ1⟩ := b0CounterA_apply r₀ x ξ
      have hx0 : |x 0 - r₀| ≤ 1 / 2 := hcoord_le x hx
      have ha : 1 / 2 ≤ 1 + (x 0 - r₀) / 2 ∧ 1 + (x 0 - r₀) / 2 ≤ 2 := by
        obtain ⟨h1, h2⟩ := abs_le.mp hx0
        constructor <;> linarith
      have hb : 1 / 2 ≤ 1 - (x 0 - r₀) / 2 ∧ 1 - (x 0 - r₀) / 2 ≤ 2 := by
        obtain ⟨h1, h2⟩ := abs_le.mp hx0
        constructor <;> linarith
      have hsq : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      have hinn : ⟪b0CounterA r₀ x ξ, ξ⟫_ℝ =
          (1 + (x 0 - r₀) / 2) * ξ 0 ^ 2 + (1 - (x 0 - r₀) / 2) * ξ 1 ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp only [star_trivial, hξ0, hξ1]
        ring
      rw [hinn, hsq]
      constructor <;> nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
  · intro x hx
    have hx0 : |x 0 - r₀| ≤ 1 / 2 := hcoord_le x hx
    constructor
    · calc ‖b0CounterA r₀ x‖
          ≤ ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ +
              ‖((x 0 - r₀) / 2) • b0DiagD‖ := norm_add_le _ _
        _ ≤ 1 + |(x 0 - r₀) / 2| * ‖b0DiagD‖ := by
            refine add_le_add ContinuousLinearMap.norm_id_le ?_
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 + (1 / 4 : ℝ) * 1 := by
            have hhalf : |(x 0 - r₀) / 2| ≤ 1 / 4 := by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
            gcongr
            exact b0DiagD_opNorm_le
        _ ≤ 4 := by norm_num
    · have hfd : fderiv ℝ (b0CounterA r₀) x =
          ((1 / 2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)).smulRight b0DiagD := by
        have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
              ((1 / 2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)) y - r₀ / 2)
            ((1 / 2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)) x :=
          ((1 / 2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)).hasFDerivAt.sub_const _
        have hd2 : HasFDerivAt (b0CounterA r₀)
            (((1 / 2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)).smulRight b0DiagD)
              x := by
          have hadd := (hd1.smul_const b0DiagD).const_add
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
          refine hadd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
          dsimp only [b0CounterA]
          congr 2
          rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          change (y 0 - r₀) / 2 = (1 / 2 : ℝ) * y 0 - r₀ / 2
          ring
        exact hd2.fderiv
      rw [hfd]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 4) fun v ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hv0 : |v 0| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
      calc (1 / 2 : ℝ) * |(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) v| * ‖b0DiagD‖
          ≤ (1 / 2 : ℝ) * ‖v‖ * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by simpa using hv0) (by norm_num))
              b0DiagD_opNorm_le (norm_nonneg _) (by positivity)
        _ ≤ 4 * ‖v‖ := by linarith [norm_nonneg v]

private lemma b0_smoothTransition_deriv_bounds :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M₁ ∧
        |deriv (deriv Real.smoothTransition) t| ≤ M₂ := by
  have hcd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd1_cont : Continuous (deriv Real.smoothTransition) := hcd.continuous_deriv (by simp)
  have hd2_cont : Continuous (deriv (deriv Real.smoothTransition)) :=
    (hcd.iterate_deriv 2).continuous
  obtain ⟨M₁, hM₁⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 2)).exists_bound_of_continuousOn
      hd1_cont.continuousOn
  obtain ⟨M₂, hM₂⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 2)).exists_bound_of_continuousOn
      hd2_cont.continuousOn
  refine ⟨max M₁ 0, max M₂ 0, le_max_right _ _, le_max_right _ _, fun t ↦ ?_⟩
  by_cases ht : t ∈ Set.Icc (-1 : ℝ) 2
  · exact ⟨(Real.norm_eq_abs _ ▸ hM₁ t ht).trans (le_max_left _ _),
      (Real.norm_eq_abs _ ▸ hM₂ t ht).trans (le_max_left _ _)⟩
  · have hzero : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ Real.smoothTransition t := by
      rcases lt_or_ge t (-1) with hlt | hge
      · filter_upwards [Iio_mem_nhds (by linarith : t < 0)] with s hs
        rw [Real.smoothTransition.zero_of_nonpos hs.le,
          Real.smoothTransition.zero_of_nonpos (by linarith : t ≤ 0)]
      · have hgt : 1 < t := by
          by_contra hle
          exact ht ⟨hge, by linarith⟩
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        rw [Real.smoothTransition.one_of_one_le hs.le, Real.smoothTransition.one_of_one_le hgt.le]
    have hd1_ev : deriv Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 0 := by
      rcases lt_or_ge t (-1) with hlt | hge
      · filter_upwards [Iio_mem_nhds (by linarith : t < 0)] with s hs
        have hloc : Real.smoothTransition =ᶠ[𝓝 s] fun _ ↦ 0 := by
          filter_upwards [Iio_mem_nhds hs] with u hu
          exact Real.smoothTransition.zero_of_nonpos hu.le
        rw [Filter.EventuallyEq.deriv_eq hloc, deriv_const']
      · have hgt : 1 < t := by
          by_contra hle
          exact ht ⟨hge, by linarith⟩
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        have hloc : Real.smoothTransition =ᶠ[𝓝 s] fun _ ↦ 1 := by
          filter_upwards [Ioi_mem_nhds hs] with u hu
          exact Real.smoothTransition.one_of_one_le hu.le
        rw [Filter.EventuallyEq.deriv_eq hloc, deriv_const']
    have h1 : deriv Real.smoothTransition t = 0 := by
      rw [Filter.EventuallyEq.deriv_eq hzero, deriv_const']
    have h2 : deriv (deriv Real.smoothTransition) t = 0 := by
      rw [Filter.EventuallyEq.deriv_eq hd1_ev, deriv_const']
    rw [h1, h2, abs_zero]
    exact ⟨le_max_right _ _, le_max_right _ _⟩

/-- Smooth radial bump supported inside $B(r_0 e_0, \rho)$ and identically $1$ on
$B(r_0 e_0, \rho/2)$. -/
def b0Bump (r₀ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - Real.smoothTransition ((4 * ((x 0 - r₀) ^ 2 + (x 1) ^ 2) / ρ ^ 2 - 1) / 3)

/-- Smoothness of `b0Bump r₀ ρ`. -/
theorem b0Bump_contDiff (r₀ ρ : ℝ) : ContDiff ℝ ∞ (b0Bump r₀ ρ) := by
  have hx0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hx1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  have harg : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (4 * ((x 0 - r₀) ^ 2 + (x 1) ^ 2) / ρ ^ 2 - 1) / 3) :=
    (((contDiff_const.mul (((hx0.sub contDiff_const).pow 2).add (hx1.pow 2))).div_const
      (ρ ^ 2)).sub contDiff_const).div_const 3
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp harg)

/-- `b0Bump r₀ ρ` equals `1` on the inner closed ball of radius $\rho/2$. -/
theorem b0Bump_eq_one {r₀ ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : (x 0 - r₀) ^ 2 + (x 1) ^ 2 ≤ ρ ^ 2 / 4) :
    b0Bump r₀ ρ x = 1 := by
  dsimp only [b0Bump]
  have harg : (4 * ((x 0 - r₀) ^ 2 + (x 1) ^ 2) / ρ ^ 2 - 1) / 3 ≤ 0 := by
    have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
    refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (by norm_num)
    rw [div_le_one hρ2]
    linarith
  rw [Real.smoothTransition.zero_of_nonpos harg, sub_zero]

/-- `b0Bump r₀ ρ` vanishes outside the open ball of radius $\rho$. -/
theorem b0Bump_eq_zero_of_ge {r₀ ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ρ ^ 2 ≤ (x 0 - r₀) ^ 2 + (x 1) ^ 2) :
    b0Bump r₀ ρ x = 0 := by
  dsimp only [b0Bump]
  have harg : 1 ≤ (4 * ((x 0 - r₀) ^ 2 + (x 1) ^ 2) / ρ ^ 2 - 1) / 3 := by
    have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    have hdiv : 1 ≤ ((x 0 - r₀) ^ 2 + (x 1) ^ 2) / ρ ^ 2 := (one_le_div hρ2).mpr hx
    rw [mul_div_assoc]
    linarith [hdiv]
  rw [Real.smoothTransition.one_of_one_le harg, sub_self]

/-- Pointwise bounds $0 \le \chi(\mathbf{x}) \le 1$ for `b0Bump r₀ ρ`. -/
theorem b0Bump_nonneg_le_one (r₀ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ b0Bump r₀ ρ x ∧ b0Bump r₀ ρ x ≤ 1 := by
  dsimp only [b0Bump]
  have h1 := Real.smoothTransition.le_one ((4 * ((x 0 - r₀) ^ 2 + (x 1) ^ 2) / ρ ^ 2 - 1) / 3)
  have h2 := Real.smoothTransition.nonneg ((4 * ((x 0 - r₀) ^ 2 + (x 1) ^ 2) / ρ ^ 2 - 1) / 3)
  exact ⟨by linarith, by linarith⟩

/-- WKB oscillatory phase function $\psi(\mathbf{x}) = \beta r_0^{-\beta - 1} x_1
(1 - (x_0 - r_0)/r_0)$. -/
def b0Psi (r₀ β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  β * r₀ ^ (-β - 1) * x 1 * (1 - (x 0 - r₀) / r₀)

/-- Evaluation formula for `b0Psi r₀ β`. -/
theorem b0Psi_apply (r₀ β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    b0Psi r₀ β x = β * r₀ ^ (-β - 1) * x 1 * (1 - (x 0 - r₀) / r₀) := by
  simp [b0Psi]

/-- Smoothness of `b0Psi r₀ β`. -/
theorem b0Psi_contDiff (r₀ β : ℝ) : ContDiff ℝ ∞ (b0Psi r₀ β) := by
  have hx0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hx1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  exact ((contDiff_const.mul hx1).mul
    (contDiff_const.sub ((hx0.sub contDiff_const).div_const r₀)))

private lemma b0_hasDerivAt_line_coord {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) (i : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1)) (gradient f x i) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ t • EuclideanSpace.single i (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
    rw [one_smul] at h0
    exact h0.const_add x
  have hx_eq : x + (0 : ℝ) • EuclideanSpace.single i 1 = x := by simp
  have hφ' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single i 1) :=
    hx_eq.symm ▸ hf.hasFDerivAt
  refine (hφ'.comp_hasDerivAt 0 hline).congr_deriv ?_
  have hdual : fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) =
      ⟪EuclideanSpace.single i (1 : ℝ), gradient f x⟫_ℝ := by
    rw [gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rw [hdual, EuclideanSpace.inner_single_left]
  simp

private lemma b0_fin2_gradient_eq {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x)
    {g : ℝ → ℝ → ℝ} (heq : ∀ y, f y = g (y 0) (y 1)) {d₀ d₁ : ℝ}
    (hd₀ : HasDerivAt (fun s ↦ g s (x 1)) d₀ (x 0))
    (hd₁ : HasDerivAt (fun s ↦ g (x 0) s) d₁ (x 1)) :
    gradient f x 0 = d₀ ∧ gradient f x 1 = d₁ := by
  refine ⟨(b0_hasDerivAt_line_coord hf 0).unique ?_, (b0_hasDerivAt_line_coord hf 1).unique ?_⟩
  · have hfn : (fun t : ℝ ↦ f (x + t • EuclideanSpace.single 0 1)) =
        fun t : ℝ ↦ g (x 0 + t) (x 1) := by ext t; simp [heq]
    rw [hfn]
    exact HasDerivAt.comp_const_add (x 0) 0 (by rwa [add_zero])
  · have hfn : (fun t : ℝ ↦ f (x + t • EuclideanSpace.single 1 1)) =
        fun t : ℝ ↦ g (x 0) (x 1 + t) := by ext t; simp [heq]
    rw [hfn]
    exact HasDerivAt.comp_const_add (x 1) 0 (by rwa [add_zero])

/-- Two-dimensional divergence formula from coordinate partial derivatives. -/
theorem b0_divVec_fin2_eq {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hF : DifferentiableAt ℝ F x)
    {h₀ h₁ : ℝ → ℝ → ℝ}
    (heq₀ : ∀ y, F y 0 = h₀ (y 0) (y 1))
    (heq₁ : ∀ y, F y 1 = h₁ (y 0) (y 1))
    {d₀ d₁ : ℝ}
    (hd₀ : HasDerivAt (fun s ↦ h₀ s (x 1)) d₀ (x 0))
    (hd₁ : HasDerivAt (fun s ↦ h₁ (x 0) s) d₁ (x 1)) :
    divVec F x = d₀ + d₁ := by
  rw [divVec_eq_sum_single hF, Fin.sum_univ_two]
  have h0_comp : DifferentiableAt ℝ (fun y ↦ F y 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).differentiableAt.comp x hF
  have h1_comp : DifferentiableAt ℝ (fun y ↦ F y 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).differentiableAt.comp x hF
  have hd0' : HasDerivAt (fun t : ℝ ↦ F (x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0)
      d₀ 0 := by
    have hfn : (fun t : ℝ ↦ F (x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) =
        fun t : ℝ ↦ h₀ (x 0 + t) (x 1) := by ext t; simp [heq₀]
    rw [hfn]
    exact HasDerivAt.comp_const_add (x 0) 0 (by rwa [add_zero])
  have hd1' : HasDerivAt (fun t : ℝ ↦ F (x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1)
      d₁ 0 := by
    have hfn : (fun t : ℝ ↦ F (x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1) =
        fun t : ℝ ↦ h₁ (x 0) (x 1 + t) := by ext t; simp [heq₁]
    rw [hfn]
    exact HasDerivAt.comp_const_add (x 1) 0 (by rwa [add_zero])
  have hline0 : fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = d₀ := by
    have hL : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add x
    have hx_eq : x + (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = x := by simp
    have hφ' : HasFDerivAt (fun y ↦ F y 0) (fderiv ℝ (fun y ↦ F y 0) x)
        (x + (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
      hx_eq.symm ▸ h0_comp.hasFDerivAt
    have h0 := hφ'.comp_hasDerivAt 0 hL
    have h0' : HasDerivAt (fun t : ℝ ↦ F (x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0)
        (fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 := by
      simpa [Function.comp_def] using h0
    exact h0'.unique hd0'
  have hline1 : fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = d₁ := by
    have hL : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add x
    have hx_eq : x + (0 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = x := by simp
    have hφ' : HasFDerivAt (fun y ↦ F y 1) (fderiv ℝ (fun y ↦ F y 1) x)
        (x + (0 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
      hx_eq.symm ▸ h1_comp.hasFDerivAt
    have h1 := hφ'.comp_hasDerivAt 0 hL
    have h1' : HasDerivAt (fun t : ℝ ↦ F (x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1)
        (fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 := by
      simpa [Function.comp_def] using h1
    exact h1'.unique hd1'
  rw [hline0, hline1]

/-- Uniform scaled $C^2$ derivative bounds for `b0Bump r₀ ρ` on $\overline{B(r_0 e_0, \rho)}$. -/
theorem b0Bump_grad_and_div_bound (r₀ : ℝ) :
    ∃ C_b1 C_b2 : ℝ, 0 ≤ C_b1 ∧ 0 ≤ C_b2 ∧
      ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 / 2 →
      ∀ x ∈ Metric.closedBall (r₀ • b0E0) ρ,
        ‖gradient (b0Bump r₀ ρ) x‖ ≤ C_b1 / ρ ∧
        |ellipticDivOp (b0CounterA r₀) (b0Bump r₀ ρ) x| ≤ C_b2 / ρ ^ 2 := by
  obtain ⟨M₁, M₂, hM₁_nn, hM₂_nn, hST⟩ := b0_smoothTransition_deriv_bounds
  let C_b1 : ℝ := 8 * M₁
  let C_b2 : ℝ := 32 * M₁ + 40 * M₂
  refine ⟨C_b1, C_b2, by positivity, by positivity, fun {ρ} hρ hρ_half x hx ↦ ?_⟩
  have hball : ‖x - r₀ • b0E0‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hx0_le : |x 0 - r₀| ≤ ρ := by
    have h0 : |x 0 - r₀| = |(x - r₀ • b0E0) 0| := by simp [b0E0]
    exact h0.symm ▸ (by simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (x - r₀ • b0E0) 0).trans hball)
  have hx1_le : |x 1| ≤ ρ := by
    have h1 : |x 1| = |(x - r₀ • b0E0) 1| := by simp [b0E0]
    exact h1.symm ▸ (by simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (x - r₀ • b0E0) 1).trans hball)
  have hST_cd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  let arg : ℝ → ℝ → ℝ := fun s t ↦ (4 * ((s - r₀) ^ 2 + t ^ 2) / ρ ^ 2 - 1) / 3
  let st' := deriv Real.smoothTransition
  let st'' := deriv st'
  have h_arg_s : ∀ s t, HasDerivAt (fun u ↦ arg u t) (8 * (s - r₀) / (3 * ρ ^ 2)) s :=
    fun s t ↦ by
      dsimp only [arg]
      have h1 : HasDerivAt (fun u ↦ (u - r₀) ^ 2) (2 * (s - r₀) ^ 1 * 1) s :=
        ((hasDerivAt_id' s).sub_const r₀).pow 2
      have h2 := (((h1.add_const (t ^ 2)).const_mul 4).div_const (ρ ^ 2)).sub_const 1 |>.div_const 3
      exact h2.congr_deriv (by ring)
  have h_arg_t : ∀ s t, HasDerivAt (fun u ↦ arg s u) (8 * t / (3 * ρ ^ 2)) t :=
    fun s t ↦ by
      dsimp only [arg]
      have h1 : HasDerivAt (fun u ↦ u ^ 2) (2 * t ^ 1) t := hasDerivAt_pow 2 t
      have h2 := (((h1.const_add ((s - r₀) ^ 2)).const_mul 4).div_const (ρ ^ 2)).sub_const 1
        |>.div_const 3
      exact h2.congr_deriv (by ring)
  have hgrad_all : ∀ y : EuclideanSpace ℝ (Fin 2),
      gradient (b0Bump r₀ ρ) y 0 =
        -st' (arg (y 0) (y 1)) * (8 * (y 0 - r₀) / (3 * ρ ^ 2)) ∧
      gradient (b0Bump r₀ ρ) y 1 =
        -st' (arg (y 0) (y 1)) * (8 * y 1 / (3 * ρ ^ 2)) := fun y ↦ by
    have hd_y : DifferentiableAt ℝ (b0Bump r₀ ρ) y :=
      (b0Bump_contDiff r₀ ρ).differentiable (by simp) y
    have hg_s : HasDerivAt (fun s ↦ 1 - Real.smoothTransition (arg s (y 1)))
        (-st' (arg (y 0) (y 1)) * (8 * (y 0 - r₀) / (3 * ρ ^ 2))) (y 0) := by
      have hst : HasDerivAt Real.smoothTransition (st' (arg (y 0) (y 1))) (arg (y 0) (y 1)) :=
        (hST_cd.differentiable (by simp) _).hasDerivAt
      have hcomp := (hst.comp (y 0) (h_arg_s (y 0) (y 1))).const_sub 1
      refine hcomp.congr_deriv ?_
      ring
    have hg_t : HasDerivAt (fun t ↦ 1 - Real.smoothTransition (arg (y 0) t))
        (-st' (arg (y 0) (y 1)) * (8 * y 1 / (3 * ρ ^ 2))) (y 1) := by
      have hst : HasDerivAt Real.smoothTransition (st' (arg (y 0) (y 1))) (arg (y 0) (y 1)) :=
        (hST_cd.differentiable (by simp) _).hasDerivAt
      have hcomp := (hst.comp (y 1) (h_arg_t (y 0) (y 1))).const_sub 1
      refine hcomp.congr_deriv ?_
      ring
    exact b0_fin2_gradient_eq hd_y
      (g := fun s t ↦ 1 - Real.smoothTransition (arg s t)) (fun z ↦ rfl) hg_s hg_t
  obtain ⟨hgx0, hgx1⟩ := hgrad_all x
  have hst1_x : |st' (arg (x 0) (x 1))| ≤ M₁ := (hST (arg (x 0) (x 1))).1
  have hst2_x : |st'' (arg (x 0) (x 1))| ≤ M₂ := (hST (arg (x 0) (x 1))).2
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have hslope0 : |8 * (x 0 - r₀) / (3 * ρ ^ 2)| ≤ 3 / ρ := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_of_pos (by positivity : 0 < 3 * ρ ^ 2)]
    calc 8 * |x 0 - r₀| / (3 * ρ ^ 2)
        ≤ 8 * ρ / (3 * ρ ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx0_le (by norm_num))
            (by positivity)
      _ = (8 / 3) / ρ := by field_simp [hρ.ne']
      _ ≤ 3 / ρ := div_le_div_of_nonneg_right (by norm_num) hρ.le
  have hslope1 : |8 * x 1 / (3 * ρ ^ 2)| ≤ 3 / ρ := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_of_pos (by positivity : 0 < 3 * ρ ^ 2)]
    calc 8 * |x 1| / (3 * ρ ^ 2)
        ≤ 8 * ρ / (3 * ρ ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx1_le (by norm_num))
            (by positivity)
      _ = (8 / 3) / ρ := by field_simp [hρ.ne']
      _ ≤ 3 / ρ := div_le_div_of_nonneg_right (by norm_num) hρ.le
  have hgx0_le : |gradient (b0Bump r₀ ρ) x 0| ≤ 3 * M₁ / ρ := by
    rw [hgx0, abs_mul, abs_neg]
    calc |st' (arg (x 0) (x 1))| * |8 * (x 0 - r₀) / (3 * ρ ^ 2)|
        ≤ M₁ * (3 / ρ) := mul_le_mul hst1_x hslope0 (abs_nonneg _) hM₁_nn
      _ = 3 * M₁ / ρ := by ring
  have hgx1_le : |gradient (b0Bump r₀ ρ) x 1| ≤ 3 * M₁ / ρ := by
    rw [hgx1, abs_mul, abs_neg]
    calc |st' (arg (x 0) (x 1))| * |8 * x 1 / (3 * ρ ^ 2)|
        ≤ M₁ * (3 / ρ) := mul_le_mul hst1_x hslope1 (abs_nonneg _) hM₁_nn
      _ = 3 * M₁ / ρ := by ring
  have hgrad_norm : ‖gradient (b0Bump r₀ ρ) x‖ ≤ C_b1 / ρ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0sq : gradient (b0Bump r₀ ρ) x 0 ^ 2 ≤ (3 * M₁ / ρ) ^ 2 := by
      rw [← sq_abs (gradient (b0Bump r₀ ρ) x 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) hgx0_le 2
    have h1sq : gradient (b0Bump r₀ ρ) x 1 ^ 2 ≤ (3 * M₁ / ρ) ^ 2 := by
      rw [← sq_abs (gradient (b0Bump r₀ ρ) x 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hgx1_le 2
    have hsum : (3 * M₁ / ρ) ^ 2 + (3 * M₁ / ρ) ^ 2 ≤ (C_b1 / ρ) ^ 2 := by
      dsimp only [C_b1]
      rw [div_pow, div_pow, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg ρ)
      nlinarith [sq_nonneg M₁]
    linarith
  have hF_diff : DifferentiableAt ℝ (fun y ↦ b0CounterA r₀ y (gradient (b0Bump r₀ ρ) y)) x := by
    have hA_d : DifferentiableAt ℝ (b0CounterA r₀) x :=
      (b0CounterA_contDiff r₀).differentiable (by simp) x
    have hg_d : DifferentiableAt ℝ (gradient (b0Bump r₀ ρ)) x :=
      ((b0Bump_contDiff r₀ ρ).contDiffAt.gradient_right (by norm_num)).differentiableAt
        one_ne_zero
    exact hA_d.clm_apply hg_d
  have hst'_diff : ∀ t, HasDerivAt st' (st'' t) t := fun t ↦
    ((hST_cd.iterate_deriv 1).differentiable (by simp) t).hasDerivAt
  let d₀ := (1 / 2 : ℝ) * (-st' (arg (x 0) (x 1)) * (8 * (x 0 - r₀) / (3 * ρ ^ 2))) +
    (1 + (x 0 - r₀) / 2) *
      (-st'' (arg (x 0) (x 1)) * (8 * (x 0 - r₀) / (3 * ρ ^ 2)) ^ 2 -
        st' (arg (x 0) (x 1)) * (8 / (3 * ρ ^ 2)))
  let d₁ := (1 - (x 0 - r₀) / 2) *
    (-st'' (arg (x 0) (x 1)) * (8 * x 1 / (3 * ρ ^ 2)) ^ 2 -
      st' (arg (x 0) (x 1)) * (8 / (3 * ρ ^ 2)))
  have hd₀ : HasDerivAt (fun s ↦
      (1 + (s - r₀) / 2) * (-st' (arg s (x 1)) * (8 * (s - r₀) / (3 * ρ ^ 2)))) d₀ (x 0) := by
    have ha : HasDerivAt (fun s ↦ 1 + (s - r₀) / 2) (1 / 2 : ℝ) (x 0) :=
      ((((hasDerivAt_id' (x 0)).sub_const r₀).div_const 2).const_add 1).congr_deriv (by ring)
    have hst0 := HasDerivAt.comp (x 0) (hst'_diff (arg (x 0) (x 1))) (h_arg_s (x 0) (x 1))
    have hst : HasDerivAt (fun s ↦ st' (arg s (x 1)))
        (st'' (arg (x 0) (x 1)) * (8 * (x 0 - r₀) / (3 * ρ ^ 2))) (x 0) := by
      simpa [Function.comp_def] using hst0
    have hlin : HasDerivAt (fun s ↦ 8 * (s - r₀) / (3 * ρ ^ 2)) (8 / (3 * ρ ^ 2)) (x 0) :=
      ((((hasDerivAt_id' (x 0)).sub_const r₀).const_mul 8).div_const (3 * ρ ^ 2)).congr_deriv
        (by field_simp [hρ.ne'])
    exact (ha.mul (hst.neg.mul hlin)).congr_deriv (by dsimp [d₀]; ring)
  have hd₁ : HasDerivAt (fun t ↦
      (1 - (x 0 - r₀) / 2) * (-st' (arg (x 0) t) * (8 * t / (3 * ρ ^ 2)))) d₁ (x 1) := by
    have hst0 := HasDerivAt.comp (x 1) (hst'_diff (arg (x 0) (x 1))) (h_arg_t (x 0) (x 1))
    have hst : HasDerivAt (fun t ↦ st' (arg (x 0) t))
        (st'' (arg (x 0) (x 1)) * (8 * x 1 / (3 * ρ ^ 2))) (x 1) := by
      simpa [Function.comp_def] using hst0
    have hlin : HasDerivAt (fun t ↦ 8 * t / (3 * ρ ^ 2)) (8 / (3 * ρ ^ 2)) (x 1) :=
      (((hasDerivAt_id' (x 1)).const_mul 8).div_const (3 * ρ ^ 2)).congr_deriv
        (by field_simp [hρ.ne'])
    exact ((hst.neg.mul hlin).const_mul (1 - (x 0 - r₀) / 2)).congr_deriv (by dsimp [d₁]; ring)
  have hdiv_eq : ellipticDivOp (b0CounterA r₀) (b0Bump r₀ ρ) x = d₀ + d₁ := by
    rw [ellipticDivOp_apply]
    exact b0_divVec_fin2_eq hF_diff
      (h₀ := fun s t ↦ (1 + (s - r₀) / 2) * (-st' (arg s t) * (8 * (s - r₀) / (3 * ρ ^ 2))))
      (h₁ := fun s t ↦ (1 - (s - r₀) / 2) * (-st' (arg s t) * (8 * t / (3 * ρ ^ 2))))
      (fun y ↦ by rw [(b0CounterA_apply r₀ y _).1, (hgrad_all y).1])
      (fun y ↦ by rw [(b0CounterA_apply r₀ y _).2, (hgrad_all y).2]) hd₀ hd₁
  have hρ_le1 : ρ ≤ 1 := by linarith
  have hinv_ρ : 1 / ρ ≤ 1 / ρ ^ 2 := by
    rw [div_le_div_iff₀ hρ hρ2, one_mul, one_mul, sq]
    exact mul_le_of_le_one_right hρ.le hρ_le1
  have ha_bd : |1 + (x 0 - r₀) / 2| ≤ 2 := by
    obtain ⟨h1, h2⟩ := abs_le.mp hx0_le
    rw [abs_le]; constructor <;> linarith
  have hb_bd : |1 - (x 0 - r₀) / 2| ≤ 2 := by
    obtain ⟨h1, h2⟩ := abs_le.mp hx0_le
    rw [abs_le]; constructor <;> linarith
  have h8_3 : |8 / (3 * ρ ^ 2)| ≤ 3 / ρ ^ 2 := by
    rw [abs_of_pos (by positivity), show (8 : ℝ) / (3 * ρ ^ 2) = (8 / 3) / ρ ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hρ2.le
  have hsq0 : (8 * (x 0 - r₀) / (3 * ρ ^ 2)) ^ 2 ≤ 9 / ρ ^ 2 := by
    rw [← sq_abs]
    calc |8 * (x 0 - r₀) / (3 * ρ ^ 2)| ^ 2 ≤ (3 / ρ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hslope0 2
      _ = 9 / ρ ^ 2 := by ring
  have hsq1 : (8 * x 1 / (3 * ρ ^ 2)) ^ 2 ≤ 9 / ρ ^ 2 := by
    rw [← sq_abs]
    calc |8 * x 1 / (3 * ρ ^ 2)| ^ 2 ≤ (3 / ρ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hslope1 2
      _ = 9 / ρ ^ 2 := by ring
  have h2nd0 : |-st'' (arg (x 0) (x 1)) * (8 * (x 0 - r₀) / (3 * ρ ^ 2)) ^ 2 -
      st' (arg (x 0) (x 1)) * (8 / (3 * ρ ^ 2))| ≤ (9 * M₂ + 3 * M₁) / ρ ^ 2 := by
    calc |-st'' (arg (x 0) (x 1)) * (8 * (x 0 - r₀) / (3 * ρ ^ 2)) ^ 2 -
          st' (arg (x 0) (x 1)) * (8 / (3 * ρ ^ 2))|
        ≤ |-st'' (arg (x 0) (x 1)) * (8 * (x 0 - r₀) / (3 * ρ ^ 2)) ^ 2| +
            |st' (arg (x 0) (x 1)) * (8 / (3 * ρ ^ 2))| := abs_sub _ _
      _ = |st'' (arg (x 0) (x 1))| * (8 * (x 0 - r₀) / (3 * ρ ^ 2)) ^ 2 +
            |st' (arg (x 0) (x 1))| * |8 / (3 * ρ ^ 2)| := by
          simp only [abs_mul, abs_neg, abs_pow, sq_abs]
      _ ≤ M₂ * (9 / ρ ^ 2) + M₁ * (3 / ρ ^ 2) :=
          add_le_add (mul_le_mul hst2_x hsq0 (sq_nonneg _) hM₂_nn)
            (mul_le_mul hst1_x h8_3 (abs_nonneg _) hM₁_nn)
      _ = (9 * M₂ + 3 * M₁) / ρ ^ 2 := by ring
  have h2nd1 : |-st'' (arg (x 0) (x 1)) * (8 * x 1 / (3 * ρ ^ 2)) ^ 2 -
      st' (arg (x 0) (x 1)) * (8 / (3 * ρ ^ 2))| ≤ (9 * M₂ + 3 * M₁) / ρ ^ 2 := by
    calc |-st'' (arg (x 0) (x 1)) * (8 * x 1 / (3 * ρ ^ 2)) ^ 2 -
          st' (arg (x 0) (x 1)) * (8 / (3 * ρ ^ 2))|
        ≤ |-st'' (arg (x 0) (x 1)) * (8 * x 1 / (3 * ρ ^ 2)) ^ 2| +
            |st' (arg (x 0) (x 1)) * (8 / (3 * ρ ^ 2))| := abs_sub _ _
      _ = |st'' (arg (x 0) (x 1))| * (8 * x 1 / (3 * ρ ^ 2)) ^ 2 +
            |st' (arg (x 0) (x 1))| * |8 / (3 * ρ ^ 2)| := by
          simp only [abs_mul, abs_neg, abs_pow, sq_abs]
      _ ≤ M₂ * (9 / ρ ^ 2) + M₁ * (3 / ρ ^ 2) :=
          add_le_add (mul_le_mul hst2_x hsq1 (sq_nonneg _) hM₂_nn)
            (mul_le_mul hst1_x h8_3 (abs_nonneg _) hM₁_nn)
      _ = (9 * M₂ + 3 * M₁) / ρ ^ 2 := by ring
  have hd0_le : |d₀| ≤ (2 * M₁ + 2 * (9 * M₂ + 3 * M₁)) / ρ ^ 2 := by
    have hfirst : |(1 / 2 : ℝ) * (-st' (arg (x 0) (x 1)) * (8 * (x 0 - r₀) / (3 * ρ ^ 2)))| ≤
        2 * M₁ / ρ ^ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← hgx0]
      calc (1 / 2 : ℝ) * |gradient (b0Bump r₀ ρ) x 0|
          ≤ (1 / 2 : ℝ) * (3 * M₁ / ρ) := by linarith
        _ ≤ 2 * M₁ * (1 / ρ) := by
            have : (1 / 2 : ℝ) * (3 * M₁ / ρ) = (3 / 2) * M₁ * (1 / ρ) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 2 * M₁ * (1 / ρ ^ 2) := mul_le_mul_of_nonneg_left hinv_ρ (by positivity)
        _ = 2 * M₁ / ρ ^ 2 := by ring
    have hsec : |(1 + (x 0 - r₀) / 2) *
        (-st'' (arg (x 0) (x 1)) * (8 * (x 0 - r₀) / (3 * ρ ^ 2)) ^ 2 -
          st' (arg (x 0) (x 1)) * (8 / (3 * ρ ^ 2)))| ≤ 2 * (9 * M₂ + 3 * M₁) / ρ ^ 2 := by
      rw [abs_mul]
      calc |1 + (x 0 - r₀) / 2| * _
          ≤ 2 * ((9 * M₂ + 3 * M₁) / ρ ^ 2) :=
            mul_le_mul ha_bd h2nd0 (abs_nonneg _) (by norm_num)
        _ = 2 * (9 * M₂ + 3 * M₁) / ρ ^ 2 := by ring
    have htri := (abs_add_le _ _).trans (add_le_add hfirst hsec)
    exact htri.trans_eq (by ring)
  have hd1_le : |d₁| ≤ 2 * (9 * M₂ + 3 * M₁) / ρ ^ 2 := by
    dsimp only [d₁]
    rw [abs_mul]
    calc |1 - (x 0 - r₀) / 2| * _
        ≤ 2 * ((9 * M₂ + 3 * M₁) / ρ ^ 2) :=
          mul_le_mul hb_bd h2nd1 (abs_nonneg _) (by norm_num)
      _ = 2 * (9 * M₂ + 3 * M₁) / ρ ^ 2 := by ring
  refine ⟨hgrad_norm, ?_⟩
  rw [hdiv_eq]
  have hsum_bd := (abs_add_le d₀ d₁).trans (add_le_add hd0_le hd1_le)
  have hcb : (2 * M₁ + 2 * (9 * M₂ + 3 * M₁)) / ρ ^ 2 + 2 * (9 * M₂ + 3 * M₁) / ρ ^ 2 ≤
      C_b2 / ρ ^ 2 := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hρ2.le
    dsimp only [C_b2]; linarith
  exact hsum_bd.trans hcb

/-- Gradient and elliptic divergence of the WKB phase `b0Psi r₀ β`. -/
theorem b0Psi_grad_and_div {r₀ β : ℝ} (hr₀ : 0 < r₀) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (b0Psi r₀ β) x 0 = -β * r₀ ^ (-β - 2) * x 1 ∧
    gradient (b0Psi r₀ β) x 1 = β * r₀ ^ (-β - 1) * (1 - (x 0 - r₀) / r₀) ∧
    ellipticDivOp (b0CounterA r₀) (b0Psi r₀ β) x = -(1 / 2) * β * r₀ ^ (-β - 2) * x 1 := by
  have hcd : ContDiff ℝ ∞ (b0Psi r₀ β) := b0Psi_contDiff r₀ β
  have hrpow : r₀ ^ (-β - 2) = r₀ ^ (-β - 1) * r₀⁻¹ := by
    rw [← Real.rpow_neg_one r₀, ← Real.rpow_add hr₀]
    congr 1; ring
  have hg_all : ∀ y : EuclideanSpace ℝ (Fin 2),
      gradient (b0Psi r₀ β) y 0 = -β * r₀ ^ (-β - 2) * y 1 ∧
      gradient (b0Psi r₀ β) y 1 = β * r₀ ^ (-β - 1) * (1 - (y 0 - r₀) / r₀) := fun y ↦ by
    have hy_d : DifferentiableAt ℝ (b0Psi r₀ β) y := hcd.differentiable (by simp) y
    have hs0 : HasDerivAt (fun s ↦ β * r₀ ^ (-β - 1) * y 1 * (1 - (s - r₀) / r₀))
        (-β * r₀ ^ (-β - 2) * y 1) (y 0) := by
      have h1 : HasDerivAt (fun s ↦ 1 - (s - r₀) / r₀) (-(r₀⁻¹)) (y 0) := by
        have hlin : HasDerivAt (fun s ↦ (s - r₀) / r₀) (1 / r₀) (y 0) :=
          (((hasDerivAt_id' (y 0)).sub_const r₀).div_const r₀).congr_deriv
            (by field_simp [hr₀.ne'])
        simpa [one_div] using hlin.const_sub 1
      refine (h1.const_mul (β * r₀ ^ (-β - 1) * y 1)).congr_deriv ?_
      rw [hrpow]; ring
    have hs1 : HasDerivAt (fun t ↦ β * r₀ ^ (-β - 1) * t * (1 - (y 0 - r₀) / r₀))
        (β * r₀ ^ (-β - 1) * (1 - (y 0 - r₀) / r₀)) (y 1) := by
      have hid := (hasDerivAt_id' (y 1)).const_mul (β * r₀ ^ (-β - 1))
      have hmul := hid.mul_const (1 - (y 0 - r₀) / r₀)
      exact hmul.congr_deriv (by ring)
    exact b0_fin2_gradient_eq hy_d
      (g := fun s t ↦ β * r₀ ^ (-β - 1) * t * (1 - (s - r₀) / r₀)) (fun z ↦ rfl) hs0 hs1
  refine ⟨(hg_all x).1, (hg_all x).2, ?_⟩
  have hF_diff : DifferentiableAt ℝ (fun y ↦ b0CounterA r₀ y (gradient (b0Psi r₀ β) y)) x :=
    ((b0CounterA_contDiff r₀).differentiable (by simp) x).clm_apply
      ((hcd.contDiffAt.gradient_right (by norm_num)).differentiableAt one_ne_zero)
  have hd0 : HasDerivAt (fun s ↦ (1 + (s - r₀) / 2) * (-β * r₀ ^ (-β - 2) * x 1))
      ((1 / 2) * (-β * r₀ ^ (-β - 2) * x 1)) (x 0) := by
    have ha : HasDerivAt (fun s ↦ 1 + (s - r₀) / 2) (1 / 2 : ℝ) (x 0) :=
      ((((hasDerivAt_id' (x 0)).sub_const r₀).div_const 2).const_add 1).congr_deriv (by ring)
    exact ha.mul_const (-β * r₀ ^ (-β - 2) * x 1)
  have hd1 : HasDerivAt
      (fun _t ↦ (1 - (x 0 - r₀) / 2) * (β * r₀ ^ (-β - 1) * (1 - (x 0 - r₀) / r₀))) 0 (x 1) :=
    hasDerivAt_const (x 1) _
  rw [ellipticDivOp_apply]
  have hdiv := b0_divVec_fin2_eq hF_diff
    (h₀ := fun s t ↦ (1 + (s - r₀) / 2) * (-β * r₀ ^ (-β - 2) * t))
    (h₁ := fun s _t ↦ (1 - (s - r₀) / 2) * (β * r₀ ^ (-β - 1) * (1 - (s - r₀) / r₀)))
    (fun y ↦ by rw [(b0CounterA_apply r₀ y _).1, (hg_all y).1])
    (fun y ↦ by rw [(b0CounterA_apply r₀ y _).2, (hg_all y).2]) hd0 hd1
  linarith

private lemma b0_gradient_comp_real {g : ℝ → ℝ} {g' : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hg : HasDerivAt g g' (f x)) (hf : DifferentiableAt ℝ f x) :
    gradient (fun y ↦ g (f y)) x = g' • gradient f x := by
  have hgf : HasFDerivAt (fun y ↦ g (f y)) (g' • fderiv ℝ f x) x :=
    hg.comp_hasFDerivAt x hf.hasFDerivAt
  rw [gradient, hgf.fderiv, map_smul]; rfl

/-- Product rule for `ellipticDivOp A` when `A x` is symmetric. -/
theorem b0_ellipticDivOp_mul
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hA_cd : ContDiffAt ℝ 2 A x)
    (hA_symm : ∀ ξ η, ⟪A x ξ, η⟫_ℝ = ⟪ξ, A x η⟫_ℝ)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    ellipticDivOp A (fun y ↦ f y * g y) x =
      g x * ellipticDivOp A f x + 2 * ⟪gradient g x, A x (gradient f x)⟫_ℝ +
        f x * ellipticDivOp A g x := by
  have hf_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hg_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 g y := hg.eventually (by simp)
  have hev : (fun y ↦ A y (gradient (fun z ↦ f z * g z) y)) =ᶠ[𝓝 x]
      fun y ↦ g y • A y (gradient f y) + f y • A y (gradient g y) := by
    filter_upwards [hf_nhds, hg_nhds] with y hfy hgy
    rw [gradient_mul (hfy.differentiableAt (by decide)) (hgy.differentiableAt (by decide)),
      map_add, map_smul, map_smul]
  have hF1 : DifferentiableAt ℝ (fun y ↦ g y • A y (gradient f y)) x :=
    (hg.differentiableAt (by decide)).smul
      ((hA_cd.differentiableAt (by decide)).clm_apply
        ((hf.gradient_right (by norm_num)).differentiableAt one_ne_zero))
  have hF2 : DifferentiableAt ℝ (fun y ↦ f y • A y (gradient g y)) x :=
    (hf.differentiableAt (by decide)).smul
      ((hA_cd.differentiableAt (by decide)).clm_apply
        ((hg.gradient_right (by norm_num)).differentiableAt one_ne_zero))
  rw [ellipticDivOp_apply, divVec_congr_nhds hev, divVec_add hF1 hF2,
    divVec_smul_fun (hg.differentiableAt (by decide))
      ((hA_cd.differentiableAt (by decide)).clm_apply
        ((hf.gradient_right (by norm_num)).differentiableAt one_ne_zero)),
    divVec_smul_fun (hf.differentiableAt (by decide))
      ((hA_cd.differentiableAt (by decide)).clm_apply
        ((hg.gradient_right (by norm_num)).differentiableAt one_ne_zero))]
  have hsym : ⟪gradient f x, A x (gradient g x)⟫_ℝ = ⟪gradient g x, A x (gradient f x)⟫_ℝ :=
    (real_inner_comm _ _).trans (hA_symm _ _)
  rw [← ellipticDivOp_apply A f x, ← ellipticDivOp_apply A g x]
  linarith

/-- Gradient and elliptic divergence of $\mathbf{y} \mapsto \cos(\lambda \psi(\mathbf{y}))$. -/
theorem b0_ellipticDivOp_cos_mul
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hA_cd : ContDiffAt ℝ 2 A x)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (lam : ℝ) :
    gradient (fun y ↦ Real.cos (lam * ψ y)) x =
      (-lam * Real.sin (lam * ψ x)) • gradient ψ x ∧
    ellipticDivOp A (fun y ↦ Real.cos (lam * ψ y)) x =
      -lam * Real.sin (lam * ψ x) * ellipticDivOp A ψ x -
        lam ^ 2 * Real.cos (lam * ψ x) * ⟪gradient ψ x, A x (gradient ψ x)⟫_ℝ := by
  have hgrad_all : ∀ y, gradient (fun z ↦ Real.cos (lam * ψ z)) y =
      (-lam * Real.sin (lam * ψ y)) • gradient ψ y := fun y ↦ by
    have hg : HasDerivAt (fun t ↦ Real.cos (lam * t)) (-lam * Real.sin (lam * ψ y)) (ψ y) := by
      have h1 := (Real.hasDerivAt_cos (lam * ψ y)).comp (ψ y)
        ((hasDerivAt_id' (ψ y)).const_mul lam)
      exact h1.congr_deriv (by ring)
    exact b0_gradient_comp_real hg (hψ.differentiable (by simp) y)
  refine ⟨hgrad_all x, ?_⟩
  let s : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ -lam * Real.sin (lam * ψ y)
  have hs_cd : ContDiff ℝ ∞ s :=
    contDiff_const.mul ((Real.contDiff_sin.comp (contDiff_const.mul hψ)))
  have hs_grad : gradient s x = (-lam ^ 2 * Real.cos (lam * ψ x)) • gradient ψ x := by
    have hg : HasDerivAt (fun t ↦ -lam * Real.sin (lam * t))
        (-lam ^ 2 * Real.cos (lam * ψ x)) (ψ x) := by
      have h1 := ((Real.hasDerivAt_sin (lam * ψ x)).comp (ψ x)
        ((hasDerivAt_id' (ψ x)).const_mul lam)).const_mul (-lam)
      exact h1.congr_deriv (by ring)
    exact b0_gradient_comp_real hg (hψ.differentiable (by simp) x)
  have hF_eq : (fun y ↦ A y (gradient (fun z ↦ Real.cos (lam * ψ z)) y)) =
      fun y ↦ s y • A y (gradient ψ y) := by
    ext y i
    rw [hgrad_all y, map_smul]
  have hψ2 : ContDiffAt ℝ 2 ψ x := hψ.contDiffAt.of_le (by decide)
  have hAg : DifferentiableAt ℝ (fun y ↦ A y (gradient ψ y)) x :=
    (hA_cd.differentiableAt (by decide)).clm_apply
      ((hψ2.gradient_right (by norm_num)).differentiableAt one_ne_zero)
  rw [ellipticDivOp_apply, hF_eq, divVec_smul_fun (hs_cd.differentiable (by simp) x) hAg, hs_grad,
    real_inner_smul_left]
  dsimp only [s]
  rw [← ellipticDivOp_apply A ψ x]
  ring

private lemma b0_abs_sub_zero_le {f f' : ℝ → ℝ} {K : ℝ}
    (hf : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt f (f' u) u)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    (hK : ∀ c, min 0 s < c → c < max 0 s → |f' c| ≤ K) :
    |f s - f 0| ≤ K * |s| := by
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have hcont : ContinuousOn f (Set.Icc s 0) := fun u hu ↦
      (hf u ⟨hs.1.trans hu.1, by linarith [hu.2]⟩).continuousAt.continuousWithinAt
    have hder : ∀ u ∈ Set.Ioo s 0, HasDerivAt f (f' u) u := fun u hu ↦
      hf u ⟨hs.1.trans hu.1.le, by linarith [hu.2]⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hder
    have hcs : f s - f 0 = f' c * s := by
      have h1 := hslope.symm
      rw [zero_sub, div_eq_iff (neg_ne_zero.mpr hlt.ne)] at h1
      linarith
    have hc_bd : |f' c| ≤ K := hK c (by rw [min_eq_right hlt.le]; exact hc.1)
      (by rw [max_eq_left hlt.le]; exact hc.2)
    rw [hcs, abs_mul]
    exact mul_le_mul_of_nonneg_right hc_bd (abs_nonneg s)
  · simp
  · have hcont : ContinuousOn f (Set.Icc 0 s) := fun u hu ↦
      (hf u ⟨by linarith [hu.1], hu.2.trans hs.2⟩).continuousAt.continuousWithinAt
    have hder : ∀ u ∈ Set.Ioo 0 s, HasDerivAt f (f' u) u := fun u hu ↦
      hf u ⟨by linarith [hu.1], hu.2.le.trans hs.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt hcont hder
    have hcs : f s - f 0 = f' c * s := by
      have h1 := hslope.symm
      rw [sub_zero, div_eq_iff hgt.ne'] at h1
      exact h1
    have hc_bd : |f' c| ≤ K := hK c (by rw [min_eq_left hgt.le]; exact hc.1)
      (by rw [max_eq_right hgt.le]; exact hc.2)
    rw [hcs, abs_mul]
    exact mul_le_mul_of_nonneg_right hc_bd (abs_nonneg s)

private lemma b0_rpow_taylor_order1 {β : ℝ} (hβ : 1 ≤ β) :
    ∃ C_t : ℝ, 0 ≤ C_t ∧ ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      |(1 + s) ^ (-β - 2) - (1 - (β + 2) * s)| ≤ C_t * s ^ 2 := by
  let M : ℝ := (β + 3) * (2 : ℝ) ^ (β + 4)
  refine ⟨(β + 2) * M, by positivity, fun s hs ↦ ?_⟩
  let f₁ : ℝ → ℝ := fun t ↦ (1 + t) ^ (-β - 3)
  let f₁' : ℝ → ℝ := fun t ↦ (-β - 3) * (1 + t) ^ (-β - 4)
  have hf₁_deriv : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt f₁ (f₁' u) u := fun u hu ↦ by
    have hpos : 0 < 1 + u := by linarith [hu.1]
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := (hasDerivAt_id' u).const_add 1
    exact (HasDerivAt.rpow_const hlin (Or.inl hpos.ne')).congr_deriv (by dsimp [f₁']; ring)
  have hf₁_bound : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), |f₁' u| ≤ M := fun u hu ↦ by
    have hpow : (1 + u) ^ (-β - 4) ≤ (1 / 2 : ℝ) ^ (-β - 4) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hu.1]) (by linarith)
    have hpow_eq : (1 / 2 : ℝ) ^ (-β - 4) = (2 : ℝ) ^ (β + 4) := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      congr 1; ring
    dsimp only [f₁', M]
    rw [abs_mul, show |-β - 3| = β + 3 from (abs_of_neg (by linarith)).trans (by ring),
      abs_of_pos (Real.rpow_pos_of_pos (by linarith [hu.1]) _), ← hpow_eq]
    exact mul_le_mul_of_nonneg_left hpow (by linarith)
  have hdiff₁ : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), |f₁ t - 1| ≤ M * |t| := fun t ht ↦ by
    have h := b0_abs_sub_zero_le hf₁_deriv ht fun c hc1 hc2 ↦
      hf₁_bound c ⟨(le_min (by norm_num) ht.1).trans hc1.le,
        hc2.le.trans (max_le (by norm_num) ht.2)⟩
    simpa [f₁] using h
  let h : ℝ → ℝ := fun t ↦ (1 + t) ^ (-β - 2) - (1 - (β + 2) * t)
  let h' : ℝ → ℝ := fun t ↦ (-β - 2) * (f₁ t - 1)
  have hh_deriv : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt h (h' u) u := fun u hu ↦ by
    have hpos : 0 < 1 + u := by linarith [hu.1]
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := (hasDerivAt_id' u).const_add 1
    have h1 := HasDerivAt.rpow_const (p := -β - 2) hlin (Or.inl hpos.ne')
    have h2 : HasDerivAt (fun t ↦ 1 - (β + 2) * t) (-(β + 2)) u := by
      simpa using ((hasDerivAt_id' u).const_mul (β + 2)).const_sub 1
    refine (h1.sub h2).congr_deriv ?_
    dsimp [h', f₁]
    rw [show -β - 2 - 1 = -β - 3 from by ring]; ring
  have hhs := b0_abs_sub_zero_le hh_deriv hs fun c hc1 hc2 ↦ by
    have hc_mem : c ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
      ⟨(le_min (by norm_num) hs.1).trans hc1.le, hc2.le.trans (max_le (by norm_num) hs.2)⟩
    have hc_abs : |c| ≤ |s| := by
      rw [abs_le]
      rcases le_total 0 s with h0s | hs0
      · have hc1' : 0 < c := by rwa [min_eq_left h0s] at hc1
        have hc2' : c < s := by rwa [max_eq_right h0s] at hc2
        rw [abs_of_nonneg h0s]; constructor <;> linarith
      · have hc1' : s < c := by rwa [min_eq_right hs0] at hc1
        have hc2' : c < 0 := by rwa [max_eq_left hs0] at hc2
        rw [abs_of_nonpos hs0]; constructor <;> linarith
    dsimp only [h']
    rw [abs_mul, show |-β - 2| = β + 2 from (abs_of_neg (by linarith)).trans (by ring)]
    exact mul_le_mul_of_nonneg_left
      ((hdiff₁ c hc_mem).trans (mul_le_mul_of_nonneg_left hc_abs (by positivity))) (by linarith)
  simp only [h, add_zero, Real.one_rpow, mul_zero, sub_zero, sub_self] at hhs
  exact hhs.trans_eq (by rw [mul_assoc, mul_assoc M, ← sq, sq_abs]; ring)

private lemma b0_taylor_p1_algebra {β r₀ y₀ y₁ : ℝ} (hr₀_ne : r₀ ≠ 0) (hr₀_def : r₀ = 2 * β) :
    β ^ 2 * r₀ ^ (-2 * β - 4) * (1 - 2 * (β + 2) * y₀ / r₀) *
      ((1 + y₀ / 2) * (r₀ + y₀) ^ 2 + (1 - y₀ / 2) * y₁ ^ 2) -
    ((1 + y₀ / 2) * (β ^ 2 * r₀ ^ (-2 * β - 4) * y₁ ^ 2) +
      (1 - y₀ / 2) * (β ^ 2 * (r₀ ^ 2 * r₀ ^ (-2 * β - 4)) * (1 - y₀ / r₀) ^ 2)) =
    β ^ 2 * r₀ ^ (-2 * β - 4) * (1 - 2 * (β + 2) * y₀ / r₀) *
      ((1 + r₀) * y₀ ^ 2 + y₀ ^ 3 / 2 + (1 - y₀ / 2) * y₁ ^ 2) -
    (1 + y₀ / 2) * β ^ 2 * r₀ ^ (-2 * β - 4) * y₁ ^ 2 -
    β ^ 2 * (r₀ ^ 2 * r₀ ^ (-2 * β - 4)) *
      ((1 / r₀ ^ 2 + 1 / r₀) * y₀ ^ 2 - y₀ ^ 3 / (2 * r₀ ^ 2)) +
    β ^ 2 * r₀ ^ (-2 * β - 4) * (-(β + 2) * (4 + r₀) * y₀ ^ 2) := by
  field_simp [hr₀_ne]
  rw [hr₀_def]
  ring

/-- Quadratic $O(\rho^2)$ cancellation of the leading $\lambda^2$ eikonal brackets on
$\overline{B(2\beta e_0, \rho)}$. -/
theorem b0_taylor_p1_p2_bounds {β : ℝ} (hβ : 1 ≤ β) :
    ∃ C_p1 C_p2 : ℝ, 0 ≤ C_p1 ∧ 0 ≤ C_p2 ∧
      ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 / 4 →
      ∀ x ∈ Metric.closedBall ((2 * β) • b0E0) ρ,
        let r₀ := 2 * β
        |β ^ 2 * (carlemanRadius 0 x) ^ (-2 * β - 4) * ⟪x, b0CounterA r₀ x x⟫_ℝ -
          ⟪gradient (b0Psi r₀ β) x, b0CounterA r₀ x (gradient (b0Psi r₀ β) x)⟫_ℝ| ≤
            C_p1 * ρ ^ 2 ∧
        |(-2 * β * (carlemanRadius 0 x) ^ (-β - 2) *
          ⟪x, b0CounterA r₀ x (gradient (b0Psi r₀ β) x)⟫_ℝ)| ≤ C_p2 * ρ ^ 2 := by
  let r₀ : ℝ := 2 * β
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hr₀_ge2 : 2 ≤ r₀ := by dsimp [r₀]; linarith
  obtain ⟨C_t, hCt_nn, hCt⟩ := b0_rpow_taylor_order1 hβ
  let M_p1 : ℝ :=
    β ^ 2 * r₀ ^ (-2 * β - 4) * (4 * (r₀ + 1) ^ 2) * (C_t * 4 + (β + 2) * 2 / r₀ ^ 2) +
    β ^ 2 * r₀ ^ (-2 * β - 4) * (4 * ((1 + r₀) + 1 / 2 + 2)) +
    2 * β ^ 2 * r₀ ^ (-2 * β - 4) +
    β ^ 2 * r₀ ^ (-2 * β - 2) * ((1 / r₀ ^ 2 + 1 / r₀) + 1 / (2 * r₀ ^ 2)) +
    β ^ 2 * r₀ ^ (-2 * β - 4) * ((β + 2) * (4 + r₀))
  let M_p2 : ℝ := 2 * β * (7 / 4 : ℝ) ^ (-β - 2) * (2 * β * r₀ ^ (-β - 2) * (1 + r₀ / 2))
  refine ⟨M_p1, M_p2, by positivity, by positivity, fun {ρ} hρ hρ_le x hx ↦ ?_⟩
  have hball : ‖x - r₀ • b0E0‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hy0_le : |x 0 - r₀| ≤ ρ := by
    have h0 : |x 0 - r₀| = |(x - r₀ • b0E0) 0| := by simp [b0E0]
    exact h0.symm ▸ (by simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (x - r₀ • b0E0) 0).trans hball)
  have hy1_le : |x 1| ≤ ρ := by
    have h1 : |x 1| = |(x - r₀ • b0E0) 1| := by simp [b0E0]
    exact h1.symm ▸ (by simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (x - r₀ • b0E0) 1).trans hball)
  set y₀ : ℝ := x 0 - r₀
  set y₁ : ℝ := x 1
  have hx0_eq : x 0 = r₀ + y₀ := by ring
  have hy0_sq : y₀ ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy0_le 2
  have hy1_sq : y₁ ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy1_le 2
  have hy0_le1 : |y₀| ≤ 1 := by linarith
  have hy1_le1 : |y₁| ≤ 1 := by linarith
  have hrad_ge : 7 / 4 ≤ carlemanRadius 0 x := by
    have h0 : r₀ - ρ ≤ ‖x‖ := by
      have hn : ‖r₀ • b0E0‖ = r₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
        simp [b0E0, PiLp.norm_single]
      linarith [norm_sub_norm_le (r₀ • b0E0) x, norm_sub_rev x (r₀ • b0E0)]
    rw [carlemanRadius_def, sub_zero]
    linarith
  have hrad_pos : 0 < carlemanRadius 0 x := by linarith
  have hx_norm_sq : (carlemanRadius 0 x) ^ 2 = (r₀ + y₀) ^ 2 + y₁ ^ 2 := by
    rw [carlemanRadius_def, sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs, hx0_eq, y₁]
  let s : ℝ := 2 * y₀ / r₀ + (y₀ ^ 2 + y₁ ^ 2) / r₀ ^ 2
  have hs_abs : |s| ≤ 2 * ρ := by
    have h1 : |2 * y₀ / r₀| ≤ ρ := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hr₀_pos]
      calc 2 * |y₀| / r₀ ≤ 2 * ρ / 2 :=
            div_le_div₀ (by positivity) (by linarith) (by norm_num : (0 : ℝ) < 2) hr₀_ge2
        _ = ρ := by ring
    have h2 : |(y₀ ^ 2 + y₁ ^ 2) / r₀ ^ 2| ≤ ρ := by
      rw [abs_div, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)),
        abs_of_pos (sq_pos_of_pos hr₀_pos)]
      calc (y₀ ^ 2 + y₁ ^ 2) / r₀ ^ 2 ≤ (ρ ^ 2 + ρ ^ 2) / 4 :=
            div_le_div₀ (by positivity) (add_le_add hy0_sq hy1_sq) (by norm_num) (by nlinarith)
        _ = ρ * (ρ / 2) := by ring
        _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left (by linarith) hρ.le
        _ = ρ := mul_one ρ
    exact (abs_add_le _ _).trans (by linarith)
  have hs_mem : s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    ⟨by linarith [(abs_le.mp hs_abs).1], by linarith [(abs_le.mp hs_abs).2]⟩
  have h1s_pos : 0 < 1 + s := by linarith [hs_mem.1]
  have hrad_sq_eq : (carlemanRadius 0 x) ^ 2 = r₀ ^ 2 * (1 + s) := by
    rw [hx_norm_sq]; dsimp [s]; field_simp [hr₀_pos.ne']; ring
  have hrpow_x : (carlemanRadius 0 x) ^ (-2 * β - 4) =
      r₀ ^ (-2 * β - 4) * (1 + s) ^ (-β - 2) := by
    have hr1 : (carlemanRadius 0 x) ^ (-2 * β - 4) =
        ((carlemanRadius 0 x) ^ (2 : ℝ)) ^ (-β - 2) := by
      rw [← Real.rpow_mul hrad_pos.le]
      congr 1; ring
    have hr2 : (r₀ ^ (2 : ℝ)) ^ (-β - 2) = r₀ ^ (-2 * β - 4) := by
      rw [← Real.rpow_mul hr₀_pos.le]
      congr 1; ring
    rw [hr1, show (carlemanRadius 0 x) ^ (2 : ℝ) = (carlemanRadius 0 x) ^ 2 from Real.rpow_two _,
      hrad_sq_eq, Real.mul_rpow (sq_nonneg r₀) h1s_pos.le,
      show r₀ ^ 2 = r₀ ^ (2 : ℝ) from (Real.rpow_two r₀).symm, hr2]
  let E₁ : ℝ := (1 + s) ^ (-β - 2) - (1 - 2 * (β + 2) * y₀ / r₀)
  have hE1_bd : |E₁| ≤ (C_t * 4 + (β + 2) * 2 / r₀ ^ 2) * ρ ^ 2 := by
    have heq : E₁ = ((1 + s) ^ (-β - 2) - (1 - (β + 2) * s)) -
        (β + 2) * ((y₀ ^ 2 + y₁ ^ 2) / r₀ ^ 2) := by
      dsimp [E₁, s]; ring
    have hs_sq : s ^ 2 ≤ 4 * ρ ^ 2 := by
      rw [← sq_abs]
      calc |s| ^ 2 ≤ (2 * ρ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs_abs 2
        _ = 4 * ρ ^ 2 := by ring
    have ht1 : |(1 + s) ^ (-β - 2) - (1 - (β + 2) * s)| ≤ C_t * (4 * ρ ^ 2) :=
      (hCt s hs_mem).trans (mul_le_mul_of_nonneg_left hs_sq hCt_nn)
    have ht2 : |(β + 2) * ((y₀ ^ 2 + y₁ ^ 2) / r₀ ^ 2)| ≤ ((β + 2) * 2 / r₀ ^ 2) * ρ ^ 2 := by
      rw [abs_mul, abs_of_pos (by linarith), abs_div,
        abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)),
        abs_of_pos (sq_pos_of_pos hr₀_pos)]
      calc (β + 2) * ((y₀ ^ 2 + y₁ ^ 2) / r₀ ^ 2)
          ≤ (β + 2) * ((ρ ^ 2 + ρ ^ 2) / r₀ ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add hy0_sq hy1_sq)
              (sq_nonneg _)) (by linarith)
        _ = ((β + 2) * 2 / r₀ ^ 2) * ρ ^ 2 := by ring
    rw [heq]
    exact (abs_sub _ _).trans (by linarith)
  have hgψ := b0Psi_grad_and_div (β := β) hr₀_pos x
  have hAxx : ⟪x, b0CounterA r₀ x x⟫_ℝ =
      (1 + y₀ / 2) * (r₀ + y₀) ^ 2 + (1 - y₀ / 2) * y₁ ^ 2 := by
    obtain ⟨h0, h1⟩ := b0CounterA_apply r₀ x x
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, h0, h1]
    rw [hx0_eq]; ring
  have hAxx_abs : |⟪x, b0CounterA r₀ x x⟫_ℝ| ≤ 4 * (r₀ + 1) ^ 2 := by
    have h1 : |1 + y₀ / 2| ≤ 2 := by
      obtain ⟨a, b⟩ := abs_le.mp hy0_le1; rw [abs_le]; constructor <;> linarith
    have h2 : |1 - y₀ / 2| ≤ 2 := by
      obtain ⟨a, b⟩ := abs_le.mp hy0_le1; rw [abs_le]; constructor <;> linarith
    have h3 : |(r₀ + y₀) ^ 2| ≤ (r₀ + 1) ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have hsub : |r₀ + y₀| ≤ r₀ + 1 :=
        (abs_add_le r₀ y₀).trans (by rw [abs_of_pos hr₀_pos]; linarith)
      exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
    have h4 : |y₁ ^ 2| ≤ (r₀ + 1) ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    rw [hAxx]
    calc |(1 + y₀ / 2) * (r₀ + y₀) ^ 2 + (1 - y₀ / 2) * y₁ ^ 2|
        ≤ |1 + y₀ / 2| * |(r₀ + y₀) ^ 2| + |1 - y₀ / 2| * |y₁ ^ 2| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ 2 * (r₀ + 1) ^ 2 + 2 * (r₀ + 1) ^ 2 :=
          add_le_add (mul_le_mul h1 h3 (abs_nonneg _) (by norm_num))
            (mul_le_mul h2 h4 (abs_nonneg _) (by norm_num))
      _ = 4 * (r₀ + 1) ^ 2 := by ring
  have hAgrad : ⟪gradient (b0Psi r₀ β) x, b0CounterA r₀ x (gradient (b0Psi r₀ β) x)⟫_ℝ =
      (1 + y₀ / 2) * (-β * r₀ ^ (-β - 2) * y₁) ^ 2 +
        (1 - y₀ / 2) * (β * r₀ ^ (-β - 1) * (1 - y₀ / r₀)) ^ 2 := by
    obtain ⟨h0, h1⟩ := b0CounterA_apply r₀ x (gradient (b0Psi r₀ β) x)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, h0, h1, hgψ.1, hgψ.2.1]
    dsimp only [y₀, y₁]; ring
  have hrpow_sq2 : (r₀ ^ (-β - 2)) ^ 2 = r₀ ^ (-2 * β - 4) := by
    rw [← Real.rpow_two (r₀ ^ (-β - 2)), ← Real.rpow_mul hr₀_pos.le]
    congr 1; ring
  have hrpow_sq1 : (r₀ ^ (-β - 1)) ^ 2 = r₀ ^ (-2 * β - 2) := by
    rw [← Real.rpow_two (r₀ ^ (-β - 1)), ← Real.rpow_mul hr₀_pos.le]
    congr 1; ring
  have hrpow_link : r₀ ^ (-2 * β - 2) = r₀ ^ 2 * r₀ ^ (-2 * β - 4) := by
    rw [show r₀ ^ 2 = r₀ ^ (2 : ℝ) from (Real.rpow_two r₀).symm, ← Real.rpow_add hr₀_pos]
    congr 1; ring
  have hrpow_link1 : r₀ ^ (-β - 1) = r₀ * r₀ ^ (-β - 2) := by
    calc r₀ ^ (-β - 1) = r₀ ^ ((1 : ℝ) + (-β - 2)) := by congr 1; ring
      _ = r₀ ^ (1 : ℝ) * r₀ ^ (-β - 2) := Real.rpow_add hr₀_pos 1 (-β - 2)
      _ = r₀ * r₀ ^ (-β - 2) := by rw [Real.rpow_one]
  have hp1_split :
      β ^ 2 * (carlemanRadius 0 x) ^ (-2 * β - 4) * ⟪x, b0CounterA r₀ x x⟫_ℝ -
        ⟪gradient (b0Psi r₀ β) x, b0CounterA r₀ x (gradient (b0Psi r₀ β) x)⟫_ℝ =
      β ^ 2 * r₀ ^ (-2 * β - 4) * E₁ * ⟪x, b0CounterA r₀ x x⟫_ℝ +
      β ^ 2 * r₀ ^ (-2 * β - 4) * (1 - 2 * (β + 2) * y₀ / r₀) *
        ((1 + r₀) * y₀ ^ 2 + y₀ ^ 3 / 2 + (1 - y₀ / 2) * y₁ ^ 2) -
      (1 + y₀ / 2) * β ^ 2 * r₀ ^ (-2 * β - 4) * y₁ ^ 2 -
      β ^ 2 * r₀ ^ (-2 * β - 2) * ((1 / r₀ ^ 2 + 1 / r₀) * y₀ ^ 2 - y₀ ^ 3 / (2 * r₀ ^ 2)) +
      β ^ 2 * r₀ ^ (-2 * β - 4) * (-(β + 2) * (4 + r₀) * y₀ ^ 2) := by
    rw [hrpow_x,
      show (1 + s) ^ (-β - 2) = E₁ + (1 - 2 * (β + 2) * y₀ / r₀) from by dsimp [E₁]; ring,
      hAgrad]
    have hG1 : (-β * r₀ ^ (-β - 2) * y₁) ^ 2 = β ^ 2 * r₀ ^ (-2 * β - 4) * y₁ ^ 2 := by
      rw [mul_pow, mul_pow, neg_sq, hrpow_sq2]
    have hG2 : (β * r₀ ^ (-β - 1) * (1 - y₀ / r₀)) ^ 2 =
        β ^ 2 * r₀ ^ (-2 * β - 2) * (1 - y₀ / r₀) ^ 2 := by
      rw [mul_pow, mul_pow, hrpow_sq1]
    rw [hG1, hG2, hrpow_link]
    have halg := b0_taylor_p1_algebra (y₀ := y₀) (y₁ := y₁) hr₀_pos.ne' rfl
    rw [← hAxx] at halg
    calc β ^ 2 * (r₀ ^ (-2 * β - 4) * (E₁ + (1 - 2 * (β + 2) * y₀ / r₀))) *
          ⟪x, b0CounterA r₀ x x⟫_ℝ -
          ((1 + y₀ / 2) * (β ^ 2 * r₀ ^ (-2 * β - 4) * y₁ ^ 2) +
            (1 - y₀ / 2) * (β ^ 2 * (r₀ ^ 2 * r₀ ^ (-2 * β - 4)) * (1 - y₀ / r₀) ^ 2))
        = β ^ 2 * r₀ ^ (-2 * β - 4) * E₁ * ⟪x, b0CounterA r₀ x x⟫_ℝ +
          (β ^ 2 * r₀ ^ (-2 * β - 4) * (1 - 2 * (β + 2) * y₀ / r₀) *
            ⟪x, b0CounterA r₀ x x⟫_ℝ -
          ((1 + y₀ / 2) * (β ^ 2 * r₀ ^ (-2 * β - 4) * y₁ ^ 2) +
            (1 - y₀ / 2) * (β ^ 2 * (r₀ ^ 2 * r₀ ^ (-2 * β - 4)) * (1 - y₀ / r₀) ^ 2))) := by
          ring
      _ = _ := by rw [halg]; ring
  have hp1_bd :
      |β ^ 2 * (carlemanRadius 0 x) ^ (-2 * β - 4) * ⟪x, b0CounterA r₀ x x⟫_ℝ -
        ⟪gradient (b0Psi r₀ β) x, b0CounterA r₀ x (gradient (b0Psi r₀ β) x)⟫_ℝ| ≤ M_p1 * ρ ^ 2 := by
    rw [hp1_split]
    have hy0_cube : |y₀ ^ 3| ≤ ρ ^ 2 := by
      rw [abs_pow, show |y₀| ^ 3 = |y₀| * |y₀| ^ 2 by ring, sq_abs]
      calc |y₀| * y₀ ^ 2 ≤ 1 * ρ ^ 2 := mul_le_mul hy0_le1 hy0_sq (sq_nonneg _) zero_le_one
        _ = ρ ^ 2 := one_mul _
    have hT1 : |β ^ 2 * r₀ ^ (-2 * β - 4) * E₁ * ⟪x, b0CounterA r₀ x x⟫_ℝ| ≤
        β ^ 2 * r₀ ^ (-2 * β - 4) * (4 * (r₀ + 1) ^ 2) *
          (C_t * 4 + (β + 2) * 2 / r₀ ^ 2) * ρ ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg β),
        abs_of_pos (Real.rpow_pos_of_pos hr₀_pos _)]
      calc β ^ 2 * r₀ ^ (-2 * β - 4) * |E₁| * |⟪x, b0CounterA r₀ x x⟫_ℝ|
          ≤ β ^ 2 * r₀ ^ (-2 * β - 4) * ((C_t * 4 + (β + 2) * 2 / r₀ ^ 2) * ρ ^ 2) *
              (4 * (r₀ + 1) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hE1_bd (by positivity)) hAxx_abs
              (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hT2 : |β ^ 2 * r₀ ^ (-2 * β - 4) * (1 - 2 * (β + 2) * y₀ / r₀) *
          ((1 + r₀) * y₀ ^ 2 + y₀ ^ 3 / 2 + (1 - y₀ / 2) * y₁ ^ 2)| ≤
        β ^ 2 * r₀ ^ (-2 * β - 4) * (4 * ((1 + r₀) + 1 / 2 + 2)) * ρ ^ 2 := by
      have hfac : |1 - 2 * (β + 2) * y₀ / r₀| ≤ 4 := by
        have hlin : |2 * (β + 2) * y₀ / r₀| ≤ 3 := by
          rw [show 2 * (β + 2) * y₀ / r₀ = (β + 2) / β * y₀ from by
              dsimp [r₀]; field_simp [hr₀_pos.ne'],
            abs_mul, abs_div, abs_of_pos (by linarith), abs_of_pos (by linarith)]
          calc (β + 2) / β * |y₀| ≤ (β + 2) / β * 1 :=
                mul_le_mul_of_nonneg_left hy0_le1 (by positivity)
            _ ≤ 3 := by rw [mul_one, div_le_iff₀ (by linarith)]; linarith
        obtain ⟨a, b⟩ := abs_le.mp hlin
        rw [abs_le]; constructor <;> linarith
      have hrem : |(1 + r₀) * y₀ ^ 2 + y₀ ^ 3 / 2 + (1 - y₀ / 2) * y₁ ^ 2| ≤
          ((1 + r₀) + 1 / 2 + 2) * ρ ^ 2 := by
        have h1y : |1 - y₀ / 2| ≤ 2 := by
          obtain ⟨a, b⟩ := abs_le.mp hy0_le1; rw [abs_le]; constructor <;> linarith
        calc |(1 + r₀) * y₀ ^ 2 + y₀ ^ 3 / 2 + (1 - y₀ / 2) * y₁ ^ 2|
            ≤ |(1 + r₀) * y₀ ^ 2| + |y₀ ^ 3 / 2| + |(1 - y₀ / 2) * y₁ ^ 2| :=
              (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ = (1 + r₀) * y₀ ^ 2 + |y₀ ^ 3| / 2 + |1 - y₀ / 2| * y₁ ^ 2 := by
              rw [abs_mul, abs_of_pos (by linarith), abs_of_nonneg (sq_nonneg y₀),
                abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
                abs_of_nonneg (sq_nonneg y₁)]
          _ ≤ (1 + r₀) * ρ ^ 2 + ρ ^ 2 / 2 + 2 * ρ ^ 2 := by
              refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left hy0_sq (by linarith))
                (div_le_div_of_nonneg_right hy0_cube (by norm_num : (0 : ℝ) ≤ 2)))
                (mul_le_mul h1y hy1_sq (sq_nonneg _) (by norm_num))
          _ = ((1 + r₀) + 1 / 2 + 2) * ρ ^ 2 := by ring
      have hrpow_nn : 0 ≤ β ^ 2 * r₀ ^ (-2 * β - 4) :=
        mul_nonneg (sq_nonneg β) (Real.rpow_nonneg hr₀_pos.le _)
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg β),
        abs_of_pos (Real.rpow_pos_of_pos hr₀_pos _)]
      calc β ^ 2 * r₀ ^ (-2 * β - 4) * |1 - 2 * (β + 2) * y₀ / r₀| *
            |(1 + r₀) * y₀ ^ 2 + y₀ ^ 3 / 2 + (1 - y₀ / 2) * y₁ ^ 2|
          ≤ β ^ 2 * r₀ ^ (-2 * β - 4) * 4 * (((1 + r₀) + 1 / 2 + 2) * ρ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfac hrpow_nn) hrem (abs_nonneg _)
              (mul_nonneg hrpow_nn (by norm_num))
        _ = _ := by ring
    have hT3 : |(1 + y₀ / 2) * β ^ 2 * r₀ ^ (-2 * β - 4) * y₁ ^ 2| ≤
        2 * β ^ 2 * r₀ ^ (-2 * β - 4) * ρ ^ 2 := by
      have h1y : |1 + y₀ / 2| ≤ 2 := by
        obtain ⟨a, b⟩ := abs_le.mp hy0_le1; rw [abs_le]; constructor <;> linarith
      have hrpow_nn : 0 ≤ r₀ ^ (-2 * β - 4) := Real.rpow_nonneg hr₀_pos.le _
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg β),
        abs_of_pos (Real.rpow_pos_of_pos hr₀_pos _), abs_of_nonneg (sq_nonneg y₁)]
      gcongr
    have hT4 : |β ^ 2 * r₀ ^ (-2 * β - 2) *
          ((1 / r₀ ^ 2 + 1 / r₀) * y₀ ^ 2 - y₀ ^ 3 / (2 * r₀ ^ 2))| ≤
        β ^ 2 * r₀ ^ (-2 * β - 2) * ((1 / r₀ ^ 2 + 1 / r₀) + 1 / (2 * r₀ ^ 2)) * ρ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg β),
        abs_of_pos (Real.rpow_pos_of_pos hr₀_pos _)]
      have hrem : |(1 / r₀ ^ 2 + 1 / r₀) * y₀ ^ 2 - y₀ ^ 3 / (2 * r₀ ^ 2)| ≤
          ((1 / r₀ ^ 2 + 1 / r₀) + 1 / (2 * r₀ ^ 2)) * ρ ^ 2 := by
        calc |(1 / r₀ ^ 2 + 1 / r₀) * y₀ ^ 2 - y₀ ^ 3 / (2 * r₀ ^ 2)|
            ≤ |(1 / r₀ ^ 2 + 1 / r₀) * y₀ ^ 2| + |y₀ ^ 3 / (2 * r₀ ^ 2)| := abs_sub _ _
          _ = (1 / r₀ ^ 2 + 1 / r₀) * y₀ ^ 2 + |y₀ ^ 3| / (2 * r₀ ^ 2) := by
              rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / r₀ ^ 2 + 1 / r₀),
                abs_of_nonneg (sq_nonneg y₀), abs_div,
                abs_of_pos (by positivity : 0 < 2 * r₀ ^ 2)]
          _ ≤ (1 / r₀ ^ 2 + 1 / r₀) * ρ ^ 2 + ρ ^ 2 / (2 * r₀ ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hy0_sq (by positivity))
                (div_le_div_of_nonneg_right hy0_cube (by positivity))
          _ = ((1 / r₀ ^ 2 + 1 / r₀) + 1 / (2 * r₀ ^ 2)) * ρ ^ 2 := by ring
      calc β ^ 2 * r₀ ^ (-2 * β - 2) * |(1 / r₀ ^ 2 + 1 / r₀) * y₀ ^ 2 - y₀ ^ 3 / (2 * r₀ ^ 2)|
          ≤ β ^ 2 * r₀ ^ (-2 * β - 2) * (((1 / r₀ ^ 2 + 1 / r₀) + 1 / (2 * r₀ ^ 2)) * ρ ^ 2) :=
            mul_le_mul_of_nonneg_left hrem (by positivity)
        _ = _ := by ring
    have hT5 : |β ^ 2 * r₀ ^ (-2 * β - 4) * (-(β + 2) * (4 + r₀) * y₀ ^ 2)| ≤
        β ^ 2 * r₀ ^ (-2 * β - 4) * ((β + 2) * (4 + r₀)) * ρ ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg β),
        abs_of_pos (Real.rpow_pos_of_pos hr₀_pos _), abs_of_pos (by linarith only [hβ]),
        abs_of_pos (by linarith only [hr₀_pos]), abs_of_nonneg (sq_nonneg y₀)]
      calc β ^ 2 * r₀ ^ (-2 * β - 4) * ((β + 2) * (4 + r₀) * y₀ ^ 2)
          ≤ β ^ 2 * r₀ ^ (-2 * β - 4) * ((β + 2) * (4 + r₀) * ρ ^ 2) := by gcongr
        _ = _ := by ring
    have hsum_bd :
        |β ^ 2 * r₀ ^ (-2 * β - 4) * E₁ * ⟪x, b0CounterA r₀ x x⟫_ℝ +
          β ^ 2 * r₀ ^ (-2 * β - 4) * (1 - 2 * (β + 2) * y₀ / r₀) *
            ((1 + r₀) * y₀ ^ 2 + y₀ ^ 3 / 2 + (1 - y₀ / 2) * y₁ ^ 2) -
          (1 + y₀ / 2) * β ^ 2 * r₀ ^ (-2 * β - 4) * y₁ ^ 2 -
          β ^ 2 * r₀ ^ (-2 * β - 2) *
            ((1 / r₀ ^ 2 + 1 / r₀) * y₀ ^ 2 - y₀ ^ 3 / (2 * r₀ ^ 2)) +
          β ^ 2 * r₀ ^ (-2 * β - 4) * (-(β + 2) * (4 + r₀) * y₀ ^ 2)| ≤
        |β ^ 2 * r₀ ^ (-2 * β - 4) * E₁ * ⟪x, b0CounterA r₀ x x⟫_ℝ| +
          |β ^ 2 * r₀ ^ (-2 * β - 4) * (1 - 2 * (β + 2) * y₀ / r₀) *
            ((1 + r₀) * y₀ ^ 2 + y₀ ^ 3 / 2 + (1 - y₀ / 2) * y₁ ^ 2)| +
          |(1 + y₀ / 2) * β ^ 2 * r₀ ^ (-2 * β - 4) * y₁ ^ 2| +
          |β ^ 2 * r₀ ^ (-2 * β - 2) *
            ((1 / r₀ ^ 2 + 1 / r₀) * y₀ ^ 2 - y₀ ^ 3 / (2 * r₀ ^ 2))| +
          |β ^ 2 * r₀ ^ (-2 * β - 4) * (-(β + 2) * (4 + r₀) * y₀ ^ 2)| := by
      have ha := abs_add_le
        (β ^ 2 * r₀ ^ (-2 * β - 4) * E₁ * ⟪x, b0CounterA r₀ x x⟫_ℝ +
          β ^ 2 * r₀ ^ (-2 * β - 4) * (1 - 2 * (β + 2) * y₀ / r₀) *
            ((1 + r₀) * y₀ ^ 2 + y₀ ^ 3 / 2 + (1 - y₀ / 2) * y₁ ^ 2) -
          (1 + y₀ / 2) * β ^ 2 * r₀ ^ (-2 * β - 4) * y₁ ^ 2 -
          β ^ 2 * r₀ ^ (-2 * β - 2) *
            ((1 / r₀ ^ 2 + 1 / r₀) * y₀ ^ 2 - y₀ ^ 3 / (2 * r₀ ^ 2)))
        (β ^ 2 * r₀ ^ (-2 * β - 4) * (-(β + 2) * (4 + r₀) * y₀ ^ 2))
      have hb := abs_sub
        (β ^ 2 * r₀ ^ (-2 * β - 4) * E₁ * ⟪x, b0CounterA r₀ x x⟫_ℝ +
          β ^ 2 * r₀ ^ (-2 * β - 4) * (1 - 2 * (β + 2) * y₀ / r₀) *
            ((1 + r₀) * y₀ ^ 2 + y₀ ^ 3 / 2 + (1 - y₀ / 2) * y₁ ^ 2) -
          (1 + y₀ / 2) * β ^ 2 * r₀ ^ (-2 * β - 4) * y₁ ^ 2)
        (β ^ 2 * r₀ ^ (-2 * β - 2) *
          ((1 / r₀ ^ 2 + 1 / r₀) * y₀ ^ 2 - y₀ ^ 3 / (2 * r₀ ^ 2)))
      have hc := abs_sub
        (β ^ 2 * r₀ ^ (-2 * β - 4) * E₁ * ⟪x, b0CounterA r₀ x x⟫_ℝ +
          β ^ 2 * r₀ ^ (-2 * β - 4) * (1 - 2 * (β + 2) * y₀ / r₀) *
            ((1 + r₀) * y₀ ^ 2 + y₀ ^ 3 / 2 + (1 - y₀ / 2) * y₁ ^ 2))
        ((1 + y₀ / 2) * β ^ 2 * r₀ ^ (-2 * β - 4) * y₁ ^ 2)
      have hd := abs_add_le
        (β ^ 2 * r₀ ^ (-2 * β - 4) * E₁ * ⟪x, b0CounterA r₀ x x⟫_ℝ)
        (β ^ 2 * r₀ ^ (-2 * β - 4) * (1 - 2 * (β + 2) * y₀ / r₀) *
          ((1 + r₀) * y₀ ^ 2 + y₀ ^ 3 / 2 + (1 - y₀ / 2) * y₁ ^ 2))
      linarith only [ha, hb, hc, hd]
    exact (hsum_bd.trans (add_le_add (add_le_add (add_le_add
      (add_le_add hT1 hT2) hT3) hT4) hT5)).trans_eq (by dsimp only [M_p1]; ring)
  have hp2_eq : ⟪x, b0CounterA r₀ x (gradient (b0Psi r₀ β) x)⟫_ℝ =
      -2 * β * r₀ ^ (-β - 2) * (1 + r₀ / 2) * y₀ * y₁ := by
    obtain ⟨h0, h1⟩ := b0CounterA_apply r₀ x (gradient (b0Psi r₀ β) x)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, h0, h1, hgψ.1, hgψ.2.1]
    rw [hx0_eq, add_sub_cancel_left, hrpow_link1]
    change (1 + y₀ / 2) * (-β * r₀ ^ (-β - 2) * y₁) * (r₀ + y₀) +
      (1 - y₀ / 2) * (β * (r₀ * r₀ ^ (-β - 2)) * (1 - y₀ / r₀)) * y₁ = _
    field_simp [hr₀_pos.ne']
    ring
  have hp2_bd : |(-2 * β * (carlemanRadius 0 x) ^ (-β - 2) *
      ⟪x, b0CounterA r₀ x (gradient (b0Psi r₀ β) x)⟫_ℝ)| ≤ M_p2 * ρ ^ 2 := by
    rw [hp2_eq, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by linarith only [hβ]), abs_of_pos (Real.rpow_pos_of_pos hrad_pos _),
      abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by linarith only [hβ]),
      abs_of_pos (Real.rpow_pos_of_pos hr₀_pos _),
      abs_of_pos (by linarith only [hr₀_pos] : 0 < 1 + r₀ / 2)]
    have hrad_neg : (carlemanRadius 0 x) ^ (-β - 2) ≤ (7 / 4 : ℝ) ^ (-β - 2) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hrad_ge (by linarith only [hβ])
    have hy0y1 : |y₀| * |y₁| ≤ ρ ^ 2 := by
      calc |y₀| * |y₁| ≤ ρ * ρ := mul_le_mul hy0_le hy1_le (abs_nonneg _) hρ.le
        _ = ρ ^ 2 := (sq ρ).symm
    calc 2 * β * (carlemanRadius 0 x) ^ (-β - 2) *
          (2 * β * r₀ ^ (-β - 2) * (1 + r₀ / 2) * |y₀| * |y₁|)
        = (2 * β * (carlemanRadius 0 x) ^ (-β - 2) * (2 * β * r₀ ^ (-β - 2) * (1 + r₀ / 2))) *
            (|y₀| * |y₁|) := by ring
      _ ≤ (2 * β * (7 / 4 : ℝ) ^ (-β - 2) * (2 * β * r₀ ^ (-β - 2) * (1 + r₀ / 2))) * ρ ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrad_neg (by positivity)) (by positivity))
            hy0y1 (by positivity) (by positivity)
      _ = M_p2 * ρ ^ 2 := rfl
  exact ⟨hp1_bd, hp2_bd⟩


end Beta0CounterexampleDefs

end Papers.arxiv_2206_09824
