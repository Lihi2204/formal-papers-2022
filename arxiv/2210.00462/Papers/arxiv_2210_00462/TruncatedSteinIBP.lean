module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, Peter Richtárik, "Improved
   Stein Variational Gradient Descent with Importance Weights", arXiv:2210.00462 (v1),
   https://arxiv.org/abs/2210.00462. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00462.Defs
public import Papers.arxiv_2210_00462.RKHSBounds
public import Papers.arxiv_2210_00462.ContinuityPDE

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Locally Lipschitz Integration by Parts and Truncated Stein IBP

Population-limit $\beta$-SVGD integration-by-parts machinery for *Improved Stein Variational
Gradient Descent with Importance Weights* (`arXiv:2210.00462v1`, Lukang Sun and Peter
Richtárik), proved under standard Lean axioms.

## Main declarations

* `integral_eucDiv_eq_zero_of_lipschitz_compactSupport`,
  `integral_eucDiv_eq_zero_of_locallyLipschitz`: spatial integration by parts
  $\int_{\mathbb{R}^d} \mathrm{div}(f)(x)\, dx = 0$ for globally Lipschitz compactly supported
  and locally Lipschitz integrable vector fields.
* `truncated_stein_ibp`: exact sign-corrected truncated Stein integration-by-parts identity
  `\label{eq:termthreemore}` and integrability of the weighted Stein integrand.
* `truncated_stein_ibp_le`: upper bound via Assumption 4 (`HasTruncationApprox`) for
  $\beta \ge -1$.
* `exists_hasTruncationApprox_of_integrable`: attainability of Assumption 4 for every
  $\delta > 0$ via dominated convergence when the Stein integrand is product-integrable.

## Source correspondence

* `iclr2023_conference.tex:401-411` (`\label{asp:1}`): attainability of Assumption 4.
* `iclr2023_conference.tex:739-752` (`\label{eq:termthreemore}`): truncated Stein integration by
  parts identity and bound (sign-corrected on the $-\langle \nabla V, g_n \rangle$ term).

## Formalization notes

See `README.md#formalization-notes` for the sign typo in `iclr2023_conference.tex:739`
(`+\langle \nabla V(x), g_n(x)\rangle` in place of $-\langle \nabla V(x), g_n(x)\rangle`).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2210_00462

/-! ### Locally Lipschitz Spatial Integration by Parts -/

section LocallyLipschitzIBP

private lemma measurable_eucDiv {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Measurable (eucDiv f) := by
  let L : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] ℝ :=
    { toFun := fun T ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
      map_add' := fun _ _ ↦ LinearMap.map_add _ _ _
      map_smul' := fun _ _ ↦ LinearMap.map_smul _ _ _ }
  rw [show eucDiv f = fun x ↦ L (fderiv ℝ f x) from funext fun x ↦ by rw [eucDiv_def]; rfl]
  exact L.continuous_of_finiteDimensional.measurable.comp (measurable_fderiv ℝ f)

private lemma abs_fderiv_basisFun_le_of_lipschitz {d : ℕ} {K : ℝ≥0}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hG : LipschitzWith K G) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |fderiv ℝ G x (EuclideanSpace.basisFun (Fin d) ℝ i) i| ≤ K := by
  calc |fderiv ℝ G x (EuclideanSpace.basisFun (Fin d) ℝ i) i|
      ≤ ‖fderiv ℝ G x (EuclideanSpace.basisFun (Fin d) ℝ i)‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (fderiv ℝ G x (EuclideanSpace.basisFun (Fin d) ℝ i)) i
    _ ≤ ‖fderiv ℝ G x‖ * ‖EuclideanSpace.basisFun (Fin d) ℝ i‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (K : ℝ) * 1 := by
        refine mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hG)
          (le_of_eq ((EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i))
          (norm_nonneg _) K.coe_nonneg
    _ = K := mul_one _

private lemma abs_eucDiv_le_of_lipschitz {d : ℕ} {K : ℝ≥0}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hG : LipschitzWith K G) (x : EuclideanSpace ℝ (Fin d)) :
    |eucDiv G x| ≤ (d : ℝ) * K := by
  rw [← trace_jacobianMatrix, Matrix.trace]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin d, |Matrix.diag (jacobianMatrix G x) i|
      ≤ ∑ _i : Fin d, (K : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        rw [Matrix.diag_apply, jacobianMatrix_apply]
        exact abs_fderiv_basisFun_le_of_lipschitz hG x i
    _ = (d : ℝ) * K := by simp

/-- Spatial integration by parts for globally Lipschitz, compactly supported vector fields on
$\mathbb{R}^d$: $\int_{\mathbb{R}^d} \mathrm{div}(G)(x)\, dx = 0$. -/
theorem integral_eucDiv_eq_zero_of_lipschitz_compactSupport {d : ℕ} {K : ℝ≥0}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hG : LipschitzWith K G) (hc : HasCompactSupport G) :
    ∫ x, eucDiv G x = 0 := by
  have hint_comp : ∀ i : Fin d,
      Integrable (fun x ↦ fderiv ℝ G x (EuclideanSpace.basisFun (Fin d) ℝ i) i) := by
    intro i
    have hmeas : AEStronglyMeasurable
        (fun x ↦ fderiv ℝ G x (EuclideanSpace.basisFun (Fin d) ℝ i) i) volume :=
      ((EuclideanSpace.proj i).continuous.measurable.comp
        (measurable_fderiv_apply_const ℝ G
          (EuclideanSpace.basisFun (Fin d) ℝ i))).aestronglyMeasurable
    have hdom_int : Integrable ((tsupport G).indicator fun _ ↦ (K : ℝ)) := by
      rw [integrable_indicator_iff hc.isCompact.measurableSet]
      exact integrableOn_const hc.isCompact.measure_lt_top.ne
    refine hdom_int.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ tsupport G
    · rw [indicator_of_mem hx, Real.norm_eq_abs]
      exact abs_fderiv_basisFun_le_of_lipschitz hG x i
    · rw [indicator_of_notMem hx, fderiv_of_notMem_tsupport ℝ hx]; simp
  have hsum_eq : eucDiv G =
      fun x ↦ ∑ i : Fin d, fderiv ℝ G x (EuclideanSpace.basisFun (Fin d) ℝ i) i := by
    ext x; rw [← trace_jacobianMatrix, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.diag_apply, jacobianMatrix_apply]
  rw [hsum_eq, MeasureTheory.integral_finsetSum _ fun i _ ↦ hint_comp i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let gi : EuclideanSpace ℝ (Fin d) → ℝ := (EuclideanSpace.proj i) ∘ G
  have hgi_lip : LipschitzWith K gi := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq]
    exact (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (G x - G y) i :
      |G x i - G y i| ≤ ‖G x - G y‖).trans (hG.dist_le_mul x y)
  have hibp := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume) (LipschitzWith.const 1)
    hgi_lip (hc.comp_left (map_zero _)) (-(EuclideanSpace.basisFun (Fin d) ℝ i))
  have hlhs0 : ∫ x, lineDeriv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x
      (-(EuclideanSpace.basisFun (Fin d) ℝ i)) * gi x = 0 := by
    simp [(differentiableAt_const (1 : ℝ)).lineDeriv_eq_fderiv]
  rw [hlhs0, neg_neg] at hibp
  have hrhs_ae :
      (fun x ↦ lineDeriv ℝ gi x (EuclideanSpace.basisFun (Fin d) ℝ i) * 1) =ᵐ[volume]
        fun x ↦ fderiv ℝ G x (EuclideanSpace.basisFun (Fin d) ℝ i) i := by
    filter_upwards [hG.ae_differentiableAt (μ := volume)] with x hx
    rw [mul_one, ((EuclideanSpace.proj i).differentiableAt.comp x hx).lineDeriv_eq_fderiv]
    have hfd : fderiv ℝ gi x = (EuclideanSpace.proj i).comp (fderiv ℝ G x) :=
      ((EuclideanSpace.proj i).hasFDerivAt.comp x hx.hasFDerivAt).fderiv
    change fderiv ℝ gi x (EuclideanSpace.basisFun (Fin d) ℝ i) = _
    rw [hfd]; rfl
  rw [← integral_congr_ae hrhs_ae]
  exact hibp.symm

/-- Spatial integration by parts for locally Lipschitz vector fields on $\mathbb{R}^d$:
if $f$ is Lipschitz on every closed ball, integrable, and has integrable Euclidean divergence,
then $\int_{\mathbb{R}^d} \mathrm{div}(f)(x)\, dx = 0$. -/
theorem integral_eucDiv_eq_zero_of_locallyLipschitz {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_loc : ∀ R : ℝ, 0 < R → ∃ K : ℝ≥0, LipschitzOnWith K f (Metric.closedBall 0 R))
    (hf_int : Integrable f) (hdiv_int : Integrable (eucDiv f)) :
    ∫ x, eucDiv f x = 0 := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hχ1 : ContDiff ℝ 1 (χ : EuclideanSpace ℝ (Fin d) → ℝ) := χ.contDiff
  have hχ_grad_cont : Continuous (gradient (χ : EuclideanSpace ℝ (Fin d) → ℝ)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hχ1.continuous_fderiv one_ne_zero)
  have hχ_grad_supp : HasCompactSupport (gradient (χ : EuclideanSpace ℝ (Fin d) → ℝ)) := by
    refine HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport fun x hx ↦ ?_
    by_contra hnx
    have hg0 : gradient (χ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := ext_inner_right ℝ fun w ↦ by
      rw [inner_gradient_left, fderiv_of_notMem_tsupport ℝ hnx]; simp
    exact hx hg0
  obtain ⟨C, hC⟩ := hχ_grad_cont.bounded_above_of_compact_support hχ_grad_supp
  let χn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ χ (((n : ℝ) + 1)⁻¹ • x)
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ eucDiv (fun y ↦ χn n y • f y) x
  have hχn_diff : ∀ n, ContDiff ℝ 1 (χn n) := fun n ↦
    hχ1.comp ((contDiff_const : ContDiff ℝ 1
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ ((n : ℝ) + 1)⁻¹)).smul contDiff_id)
  have hχn_supp : ∀ n, HasCompactSupport (χn n) := fun n ↦
    χ.hasCompactSupport.comp_isClosedEmbedding
      (Homeomorph.smulOfNeZero ((n : ℝ) + 1)⁻¹ (inv_ne_zero (by positivity))).isClosedEmbedding
  have hF_zero : ∀ n, ∫ x, F n x = 0 := fun n ↦ by
    obtain ⟨R₀, hR₀⟩ := (hχn_supp n).isCompact.isBounded.subset_closedBall (0 : _)
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := by positivity
    have htsupp_sub : tsupport (χn n) ⊆ Metric.closedBall 0 R :=
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
    obtain ⟨Kf, hKf⟩ := hf_loc R hR_pos
    obtain ⟨Kχ, hKχ⟩ :=
      ContDiff.lipschitzWith_of_hasCompactSupport (hχn_supp n) (hχn_diff n) one_ne_zero
    let Mf : ℝ := ‖f 0‖ + (Kf : ℝ) * R
    have hMf_bd : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖f x‖ ≤ Mf :=
      fun x hx ↦ by
        calc ‖f x‖ = ‖(f x - f 0) + f 0‖ := by abel_nf
          _ ≤ ‖f x - f 0‖ + ‖f 0‖ := norm_add_le _ _
          _ ≤ (Kf : ℝ) * ‖x - 0‖ + ‖f 0‖ :=
              add_le_add (hKf.norm_sub_le hx (Metric.mem_closedBall_self hR_pos.le)) le_rfl
          _ ≤ (Kf : ℝ) * R + ‖f 0‖ := by gcongr; simpa [dist_eq_norm] using hx
          _ = Mf := add_comm _ _
    have hMf_nn : 0 ≤ Mf := by positivity
    let LG : ℝ≥0 := Kχ * Mf.toNNReal + Kf
    have hG_lip : LipschitzWith LG (fun y ↦ χn n y • f y) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, show (LG : ℝ) = (Kχ : ℝ) * Mf + (Kf : ℝ) by
        simp [LG, Real.coe_toNNReal Mf hMf_nn]]
      have h_one_in : ∀ a b, a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R →
          b ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R →
          ‖χn n a • f a - χn n b • f b‖ ≤ ((Kχ : ℝ) * Mf + (Kf : ℝ)) * ‖a - b‖ := by
        intro a b ha hb
        have hb0 : χn n b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hb (htsupp_sub h)
        calc ‖χn n a • f a - χn n b • f b‖
            = |χn n a - χn n b| * ‖f a‖ := by simp [hb0, norm_smul, Real.norm_eq_abs]
          _ ≤ ((Kχ : ℝ) * ‖a - b‖) * Mf := by
              refine mul_le_mul ?_ (hMf_bd a ha) (norm_nonneg _) (by positivity)
              simpa [Real.dist_eq, dist_eq_norm] using hKχ.dist_le_mul a b
          _ ≤ ((Kχ : ℝ) * Mf + (Kf : ℝ)) * ‖a - b‖ := by
              nlinarith [norm_nonneg (a - b), Kf.coe_nonneg]
      by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R <;>
        by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
      · have hsplit : χn n x • f x - χn n y • f y =
            (χn n x - χn n y) • f x + χn n y • (f x - f y) := by rw [sub_smul, smul_sub]; abel
        calc ‖χn n x • f x - χn n y • f y‖
            = ‖(χn n x - χn n y) • f x + χn n y • (f x - f y)‖ := by rw [hsplit]
          _ ≤ ‖(χn n x - χn n y) • f x‖ + ‖χn n y • (f x - f y)‖ := norm_add_le _ _
          _ = |χn n x - χn n y| * ‖f x‖ + |χn n y| * ‖f x - f y‖ := by
              simp [norm_smul, Real.norm_eq_abs]
          _ ≤ ((Kχ : ℝ) * ‖x - y‖) * Mf + 1 * ((Kf : ℝ) * ‖x - y‖) := by
              refine add_le_add ?_ ?_
              · refine mul_le_mul ?_ (hMf_bd x hx) (norm_nonneg _) (by positivity)
                simpa [Real.dist_eq, dist_eq_norm] using hKχ.dist_le_mul x y
              · refine mul_le_mul ?_ (hKf.norm_sub_le hx hy) (norm_nonneg _) zero_le_one
                rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
          _ = ((Kχ : ℝ) * Mf + (Kf : ℝ)) * ‖x - y‖ := by ring
      · exact h_one_in x y hx hy
      · rw [norm_sub_rev, norm_sub_rev x y]; exact h_one_in y x hy hx
      · have hx0 : χn n x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (htsupp_sub h)
        have hy0 : χn n y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (htsupp_sub h)
        simp only [hx0, hy0, zero_smul, sub_self, norm_zero]; positivity
    exact integral_eucDiv_eq_zero_of_lipschitz_compactSupport hG_lip (hχn_supp n).smul_right
  have hf_ae_diff : ∀ᵐ x, DifferentiableAt ℝ f x := by
    have hball_ae : ∀ m : ℕ, ∀ᵐ x, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
        ((m : ℝ) + 1) → DifferentiableWithinAt ℝ f (Metric.closedBall 0 ((m : ℝ) + 1)) x :=
      fun m ↦ (hf_loc ((m : ℝ) + 1) (by positivity)).choose_spec.ae_differentiableWithinAt_of_mem
    filter_upwards [ae_all_iff.2 hball_ae] with x hx
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hm.trans (lt_add_one (m : ℝ))
    exact (hx m (Metric.ball_subset_closedBall hx_ball)).differentiableAt
      (mem_of_superset (Metric.isOpen_ball.mem_nhds hx_ball) Metric.ball_subset_closedBall)
  have hχn_grad : ∀ n x,
      gradient (χn n) x = ((n : ℝ) + 1)⁻¹ • gradient (χ : EuclideanSpace ℝ (Fin d) → ℝ)
        (((n : ℝ) + 1)⁻¹ • x) := by
    intro n x
    have hcomp : HasFDerivAt (χn n)
        ((fderiv ℝ (χ : EuclideanSpace ℝ (Fin d) → ℝ) (((n : ℝ) + 1)⁻¹ • x)).comp
          (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ _)) x :=
      (hχ1.differentiable one_ne_zero _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul ((n : ℝ) + 1)⁻¹)
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_gradient_left, hcomp.fderiv, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_smul,
      real_inner_smul_left, inner_gradient_left, smul_eq_mul]
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := fun n ↦
    (measurable_eucDiv _).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ x, ‖F n x‖ ≤ ‖eucDiv f x‖ + C * ‖f x‖ := fun n ↦ by
    filter_upwards [hf_ae_diff] with x hx
    rw [show F n x = χn n x * eucDiv f x + ⟪gradient (χn n) x, f x⟫_ℝ from
      eucDiv_smul ((hχn_diff n).differentiable one_ne_zero x) hx]
    have h1 : |χn n x| ≤ 1 := by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
    have hrn_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
    have h2 : ‖gradient (χn n) x‖ ≤ C := by
      rw [hχn_grad, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc ((n : ℝ) + 1)⁻¹ * ‖gradient (χ : EuclideanSpace ℝ (Fin d) → ℝ)
              (((n : ℝ) + 1)⁻¹ • x)‖
          ≤ 1 * C := mul_le_mul (inv_le_one_of_one_le₀ hrn_ge) (hC _) (norm_nonneg _) zero_le_one
        _ = C := one_mul C
    calc ‖χn n x * eucDiv f x + ⟪gradient (χn n) x, f x⟫_ℝ‖
        ≤ ‖χn n x * eucDiv f x‖ + ‖⟪gradient (χn n) x, f x⟫_ℝ‖ := norm_add_le _ _
      _ ≤ 1 * ‖eucDiv f x‖ + C * ‖f x‖ := by
          refine add_le_add ?_ ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
          rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖eucDiv f x‖ + C * ‖f x‖ := by rw [one_mul]
  have hlim : ∀ᵐ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (eucDiv f x)) := by
    filter_upwards [hf_ae_diff] with x hx
    rw [show (fun n ↦ F n x) = fun n ↦ χn n x * eucDiv f x + ⟪gradient (χn n) x, f x⟫_ℝ from
      funext fun n ↦ eucDiv_smul ((hχn_diff n).differentiable one_ne_zero x) hx]
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div ((n : ℝ) + 1)
    have hχlim : Tendsto (fun n ↦ χn n x) atTop (𝓝 1) := by
      rw [← χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)]
      exact (χ.continuous.tendsto 0).comp (by simpa using hinv.smul_const x)
    have hgrad_lim : Tendsto (fun n ↦ ⟪gradient (χn n) x, f x⟫_ℝ) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) (by simpa using hinv.mul_const (C * ‖f x‖)))
      rw [hχn_grad, real_inner_smul_left, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹)]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))) (by positivity)
    simpa using (hχlim.mul_const (eucDiv f x)).add hgrad_lim
  have htend := tendsto_integral_of_dominated_convergence _ hF_meas
    (hdiv_int.norm.add (hf_int.norm.const_mul C)) hbound hlim
  simp_rw [hF_zero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

end LocallyLipschitzIBP

/-! ### Truncated Stein Integration by Parts and Assumption 4 Attainability -/

section TruncatedSteinIBP

private lemma truncated_ratio_nonneg_le_one {a b β M : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) :
    0 ≤ (a / b) ^ β * min ((b / a) ^ β) M ∧
      (a / b) ^ β * min ((b / a) ^ β) M ≤ 1 := by
  have h1 : 0 ≤ (a / b) ^ β := Real.rpow_nonneg (div_pos ha hb).le β
  have h2 : 0 ≤ min ((b / a) ^ β) M :=
    le_min (Real.rpow_nonneg (div_pos hb ha).le β) hM.le
  refine ⟨mul_nonneg h1 h2, ?_⟩
  calc (a / b) ^ β * min ((b / a) ^ β) M
      ≤ (a / b) ^ β * (b / a) ^ β := mul_le_mul_of_nonneg_left (min_le_left _ _) h1
    _ = ((a / b) * (b / a)) ^ β :=
        (Real.mul_rpow (div_pos ha hb).le (div_pos hb ha).le).symm
    _ = (1 : ℝ) ^ β := by field_simp [ha.ne', hb.ne']
    _ = 1 := Real.one_rpow β

private lemma integrable_rkhsGrad_integrand {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ rkhsKernel H₀ x y • logRatioGrad ρ π y) (densityMeasure ρ) := by
  obtain ⟨_, hker_c1, _, _⟩ := (isKernelBoundedDeriv_def H₀ B).mp hH
  have hker_cont : Continuous (fun y ↦ rkhsKernel H₀ x y) := by
    simp_rw [rkhsKernel_eq_inner]
    exact hker_c1.continuous.inner continuous_const
  refine (hlog.norm.const_mul (B ^ 2)).mono'
    (hker_cont.aestronglyMeasurable.smul hlog.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (norm_rkhsKernel_le hH x y) (norm_nonneg _)

/-- Sign-corrected truncated Stein integration-by-parts identity (`\label{eq:termthreemore}`,
`iclr2023_conference.tex:739-750`): for $g := g_n$ (`popLimitVecField`), the weighted Stein term
$(ρ/π)^β (-\langle \nabla V, g \rangle + \mathrm{div}(g))$ is `densityMeasure ρ`-integrable and
integrates to
$-(\beta + 1) \iint (ρ(x)/π(x))^β [(\pi(x)/\rho(x))^β \wedge M]\, Z_n(x, y)\,
d\rho(x)\, d\rho(y)$. -/
theorem truncated_stein_ibp {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π V : EuclideanSpace ℝ (Fin d) → ℝ} {c β M B C5 : ℝ}
    (hc : 0 < c) (hV_c1 : ContDiff ℝ 1 V) (hπ_eq : ∀ x, π x = c * Real.exp (-V x))
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B) (hw : HasTruncatedWeightGradBound ρ π β M C5)
    (hM : 0 < M) (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hint_w : Integrable (fun x ↦ (ρ x / π x) ^ β * ρ x))
    (hint_wV : Integrable (fun x ↦ (ρ x / π x) ^ β * ρ x * ‖gradient V x‖)) :
    let g := popLimitVecField (rkhsKernel H₀) ρ π β M
    Integrable (fun x ↦ (ρ x / π x) ^ β * (-⟪gradient V x, g x⟫_ℝ + eucDiv g x))
        (densityMeasure ρ) ∧
      ∫ x, (ρ x / π x) ^ β * (-⟪gradient V x, g x⟫_ℝ + eucDiv g x) ∂(densityMeasure ρ) =
        -(β + 1) * ∫ x, ∫ y, (ρ x / π x) ^ β * min ((π x / ρ x) ^ β) M *
          steinIntegrand (rkhsKernel H₀) ρ π x y ∂(densityMeasure ρ) ∂(densityMeasure ρ) := by
  intro g
  obtain ⟨hB0, _, _, _⟩ := (isKernelBoundedDeriv_def H₀ B).mp hH
  obtain ⟨hC5, _⟩ := (hasTruncatedWeightGradBound_def ρ π β M C5).mp hw
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (ρ x / π x) ^ β * ρ x
  have hw_pos : ∀ x, 0 < w x := fun x ↦
    mul_pos (Real.rpow_pos_of_pos (div_pos (hρ.pos x) (hπ.pos x)) _) (hρ.pos x)
  have hw_c1 : ContDiff ℝ 1 w :=
    ((hρ.contDiff.div hπ.contDiff fun x ↦ (hπ.pos x).ne').rpow_const_of_ne
      fun x ↦ (div_pos (hρ.pos x) (hπ.pos x)).ne').mul hρ.contDiff
  let LgN : ℝ≥0 :=
    ((C5 + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)).toNNReal
  have hg_lip : LipschitzWith LgN g := lipschitzWith_popLimitVecField hρ hπ hH hlog hw hM
  let Lg : ℝ := LgN
  let Mg : ℝ := M * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)
  have hMg_nn : 0 ≤ Mg := mul_nonneg (mul_nonneg hM.le hB0.le) (Real.sqrt_nonneg _)
  have hg_bd : ∀ x, ‖g x‖ ≤ Mg := norm_popLimitVecField_le hρ hπ hH hlog hM
  have hwg_loc : ∀ R : ℝ, 0 < R →
      ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ w x • g x) (Metric.closedBall 0 R) := by
    intro R _
    obtain ⟨Kw₀, hKw₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).bddAbove_image
      (hw_c1.continuous_fderiv one_ne_zero).norm.continuousOn
    obtain ⟨Mw₀, hMw₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).bddAbove_image
      hw_c1.continuous.continuousOn
    let Kw : ℝ≥0 := Kw₀.toNNReal
    have hw_lipOn : LipschitzOnWith Kw w (Metric.closedBall 0 R) := by
      refine (convex_closedBall 0 R).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun x _ ↦ hw_c1.differentiable one_ne_zero x) fun x hx ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hKw₀ ⟨x, hx, rfl⟩).trans (Real.le_coe_toNNReal Kw₀)
    refine ⟨Kw * Mg.toNNReal + Mw₀.toNNReal * LgN,
      LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hMw_bd : |w y| ≤ Mw₀.toNNReal := by
      rw [abs_of_pos (hw_pos y)]
      exact (hMw₀ ⟨y, hy, rfl⟩).trans (Real.le_coe_toNNReal Mw₀)
    have hsplit : w x • g x - w y • g y = (w x - w y) • g x + w y • (g x - g y) := by
      rw [sub_smul, smul_sub]; abel
    calc ‖w x • g x - w y • g y‖
        = ‖(w x - w y) • g x + w y • (g x - g y)‖ := by rw [hsplit]
      _ ≤ ‖(w x - w y) • g x‖ + ‖w y • (g x - g y)‖ := norm_add_le _ _
      _ = |w x - w y| * ‖g x‖ + |w y| * ‖g x - g y‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ ≤ ((Kw : ℝ) * ‖x - y‖) * Mg + (Mw₀.toNNReal : ℝ) * ((LgN : ℝ) * ‖x - y‖) := by
          refine add_le_add ?_ ?_
          · refine mul_le_mul ?_ (hg_bd x) (norm_nonneg _) (by positivity)
            simpa [Real.dist_eq, dist_eq_norm] using hw_lipOn.dist_le_mul x hx y hy
          · refine mul_le_mul hMw_bd ?_ (norm_nonneg _) (NNReal.coe_nonneg _)
            simpa [dist_eq_norm] using hg_lip.dist_le_mul x y
      _ = ((Kw * Mg.toNNReal + Mw₀.toNNReal * LgN : ℝ≥0) : ℝ) * ‖x - y‖ := by
          push_cast; rw [Real.coe_toNNReal Mg hMg_nn]; ring
  have hwg_int : Integrable (fun x ↦ w x • g x) := by
    refine (hint_w.const_mul Mg).mono'
      (hw_c1.continuous.smul hg_lip.continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hw_pos x), mul_comm Mg]
    exact mul_le_mul_of_nonneg_left (hg_bd x) (hw_pos x).le
  have hgrad_w : ∀ x, gradient w x = w x • ((β + 1) • logRatioGrad ρ π x - gradient V x) := by
    intro x
    let ℓ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ (β + 1) * Real.log (ρ y / π y) - V y + Real.log c
    have hw_eq_exp : w = fun y ↦ Real.exp (ℓ y) := by
      ext y; have hr := hρ.pos y; have hp := hπ.pos y
      calc w y = (ρ y / π y) ^ (β + 1) * π y := by
            dsimp [w]; rw [Real.rpow_add (div_pos hr hp), Real.rpow_one]; field_simp [hp.ne']
        _ = Real.exp ((β + 1) * Real.log (ρ y / π y)) *
              (Real.exp (Real.log c) * Real.exp (-V y)) := by
            rw [Real.rpow_def_of_pos (div_pos hr hp), mul_comm (Real.log (ρ y / π y)),
              hπ_eq y, Real.exp_log hc]
        _ = Real.exp (ℓ y) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [ℓ]; ring
    have hlog_diff : DifferentiableAt ℝ (fun y ↦ Real.log (ρ y / π y)) x :=
      ((hρ.contDiff.div hπ.contDiff fun y ↦ (hπ.pos y).ne').differentiable
        one_ne_zero x).log (div_pos (hρ.pos x) (hπ.pos x)).ne'
    have hℓ_fd : HasFDerivAt ℓ
        ((β + 1) • fderiv ℝ (fun y ↦ Real.log (ρ y / π y)) x - fderiv ℝ V x) x :=
      ((hlog_diff.hasFDerivAt.const_smul (β + 1)).sub
        (hV_c1.differentiable one_ne_zero x).hasFDerivAt).add_const (Real.log c)
    have hw_fd : HasFDerivAt w
        (w x • ((β + 1) • fderiv ℝ (fun y ↦ Real.log (ρ y / π y)) x - fderiv ℝ V x)) x := by
      have hexp := (Real.hasDerivAt_exp (ℓ x)).comp_hasFDerivAt x hℓ_fd
      rw [(congrFun hw_eq_exp x).symm] at hexp
      exact hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ congrFun hw_eq_exp y)
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [inner_gradient_left, hw_fd.fderiv]
    simp only [smul_apply, sub_apply, smul_eq_mul, real_inner_smul_left, inner_sub_left,
      inner_gradient_left, logRatioGrad_def]
  let T₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ w x * (-⟪gradient V x, g x⟫_ℝ + eucDiv g x)
  let T₂ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ (β + 1) * (w x * ⟪logRatioGrad ρ π x, g x⟫_ℝ)
  have hT₁_meas : AEStronglyMeasurable T₁ volume :=
    (hw_c1.continuous.measurable.mul
      ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        (hV_c1.continuous_fderiv one_ne_zero)).inner
          hg_lip.continuous).neg.measurable.add (measurable_eucDiv g))).aestronglyMeasurable
  have hT₁_int : Integrable T₁ := by
    refine ((hint_wV.const_mul Mg).add (hint_w.const_mul ((d : ℝ) * Lg))).mono' hT₁_meas
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos x)]
    calc w x * |-⟪gradient V x, g x⟫_ℝ + eucDiv g x|
        ≤ w x * (|⟪gradient V x, g x⟫_ℝ| + |eucDiv g x|) := by
          refine mul_le_mul_of_nonneg_left ?_ (hw_pos x).le
          simpa only [abs_neg] using abs_add_le (-⟪gradient V x, g x⟫_ℝ) (eucDiv g x)
      _ ≤ w x * (‖gradient V x‖ * Mg + (d : ℝ) * Lg) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (hw_pos x).le
          · exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hg_bd x) (norm_nonneg _))
          · exact abs_eucDiv_le_of_lipschitz hg_lip x
      _ = Mg * (w x * ‖gradient V x‖) + (d : ℝ) * Lg * w x := by ring
  have hT₁_dens : Integrable
      (fun x ↦ (ρ x / π x) ^ β * (-⟪gradient V x, g x⟫_ℝ + eucDiv g x))
      (densityMeasure ρ) := by
    rw [integrable_densityMeasure_iff hρ.measurable (fun x ↦ (hρ.pos x).le)]
    have heq : (fun x ↦ ρ x • ((ρ x / π x) ^ β * (-⟪gradient V x, g x⟫_ℝ + eucDiv g x))) =
        T₁ := by
      ext x; dsimp [T₁, w]; ring
    rwa [heq]
  refine ⟨hT₁_dens, ?_⟩
  have hlog_vol : Integrable (fun x ↦ ρ x • logRatioGrad ρ π x) :=
    (integrable_densityMeasure_iff hρ.measurable (fun x ↦ (hρ.pos x).le)).1 hlog
  let s := kernelizedWassersteinGrad (rkhsKernel H₀) ρ π
  let Bs : ℝ := B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)
  have hs_lip := lipschitzWith_kernelizedWassersteinGrad hρ hH hlog
  have hT₂_eq : T₂ = fun x ↦
      (β + 1) * ((ρ x / π x) ^ β * min ((π x / ρ x) ^ β) M *
        ⟪ρ x • logRatioGrad ρ π x, s x⟫_ℝ) := by
    ext x; dsimp [T₂, w, g, s]
    rw [popLimitVecField_def, real_inner_smul_right, real_inner_smul_left]; ring
  have hT₂_meas : AEStronglyMeasurable T₂ volume := by
    rw [hT₂_eq]
    have hratio_c : Continuous (fun x ↦ (ρ x / π x) ^ β * min ((π x / ρ x) ^ β) M) :=
      ((contDiff_importanceWeight hπ hρ β).continuous.mul
        ((contDiff_importanceWeight hρ hπ β).continuous.min continuous_const))
    exact aestronglyMeasurable_const.mul (hratio_c.aestronglyMeasurable.mul
      (hlog_vol.aestronglyMeasurable.inner hs_lip.continuous.aestronglyMeasurable))
  have hT₂_int : Integrable T₂ := by
    refine (hlog_vol.norm.const_mul (|β + 1| * Bs)).mono' hT₂_meas
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [hT₂_eq, Real.norm_eq_abs, abs_mul, abs_mul]
    obtain ⟨hrm_nn, hrm_le⟩ := truncated_ratio_nonneg_le_one (hρ.pos x) (hπ.pos x) hM
    calc |β + 1| * (|(ρ x / π x) ^ β * min ((π x / ρ x) ^ β) M| *
            |⟪ρ x • logRatioGrad ρ π x, s x⟫_ℝ|)
        ≤ |β + 1| * (1 * (‖ρ x • logRatioGrad ρ π x‖ * Bs)) := by
          gcongr
          · rwa [abs_of_nonneg hrm_nn]
          · exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (norm_kernelizedWassersteinGrad_le hρ hH hlog x)
                (norm_nonneg _))
      _ = |β + 1| * Bs * ‖ρ x • logRatioGrad ρ π x‖ := by ring
  have hdiv_ae : eucDiv (fun y ↦ w y • g y) =ᵐ[volume] fun x ↦ T₁ x + T₂ x := by
    filter_upwards [hg_lip.ae_differentiableAt (μ := volume)] with x hx
    rw [eucDiv_smul (hw_c1.differentiable one_ne_zero x) hx, hgrad_w x, real_inner_smul_left,
      inner_sub_left, real_inner_smul_left]
    dsimp [T₁, T₂]; ring
  have hdiv_zero := integral_eucDiv_eq_zero_of_locallyLipschitz hwg_loc hwg_int
    ((hT₁_int.add hT₂_int).congr hdiv_ae.symm)
  rw [integral_congr_ae hdiv_ae, integral_add hT₁_int hT₂_int] at hdiv_zero
  have hT₁_eq_dens :
      ∫ x, (ρ x / π x) ^ β * (-⟪gradient V x, g x⟫_ℝ + eucDiv g x) ∂(densityMeasure ρ) =
        ∫ x, T₁ x := by
    rw [integral_densityMeasure hρ.measurable (fun x ↦ (hρ.pos x).le)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp [T₁, w]; ring)
  have hT₁_neg_T₂ : ∫ x, T₁ x = -(∫ x, T₂ x) := by linarith
  have hT₂_pull : ∫ x, T₂ x = (β + 1) * ∫ x, ∫ y, (ρ x / π x) ^ β * min ((π x / ρ x) ^ β) M *
      steinIntegrand (rkhsKernel H₀) ρ π x y ∂(densityMeasure ρ) ∂(densityMeasure ρ) := by
    dsimp [T₂]
    have hsmul_eq : (fun x ↦ w x * ⟪logRatioGrad ρ π x, g x⟫_ℝ) =
        fun x ↦ ρ x • ((ρ x / π x) ^ β * ⟪logRatioGrad ρ π x, g x⟫_ℝ) := by
      ext x; dsimp [w]; ring
    rw [integral_const_mul, hsmul_eq,
      ← integral_densityMeasure hρ.measurable (fun x ↦ (hρ.pos x).le)]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    have hinner_comm : ⟪logRatioGrad ρ π x, s x⟫_ℝ =
        ∫ y, steinIntegrand (rkhsKernel H₀) ρ π x y ∂(densityMeasure ρ) := by
      dsimp [s]; rw [kernelizedWassersteinGrad_def]
      change (innerSL ℝ (logRatioGrad ρ π x))
        (∫ y, rkhsKernel H₀ x y • logRatioGrad ρ π y ∂(densityMeasure ρ)) = _
      rw [← ContinuousLinearMap.integral_comp_comm (innerSL ℝ (logRatioGrad ρ π x))
        (integrable_rkhsGrad_integrand hH hlog x)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [steinIntegrand_def])
    have hg_inner : ⟪logRatioGrad ρ π x, g x⟫_ℝ =
        min ((π x / ρ x) ^ β) M *
          ∫ y, steinIntegrand (rkhsKernel H₀) ρ π x y ∂(densityMeasure ρ) := by
      dsimp [g]; rw [popLimitVecField_def, real_inner_smul_right, hinner_comm]
    rw [hg_inner, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
  rw [hT₁_eq_dens, hT₁_neg_T₂, hT₂_pull]; ring

/-- Upper bound version of `truncated_stein_ibp` under Assumption 4 (`HasTruncationApprox`) for
$\beta \ge -1$:
$\int (\rho/\pi)^\beta (-\langle \nabla V, g_n \rangle + \mathrm{div}(g_n))\, d\rho \le
-(\beta + 1) (I_{\mathrm{Stein}}(\rho \mid \pi) - \delta)$. -/
theorem truncated_stein_ibp_le {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π V : EuclideanSpace ℝ (Fin d) → ℝ} {c β M B C5 δ : ℝ}
    (hc : 0 < c) (hV_c1 : ContDiff ℝ 1 V) (hπ_eq : ∀ x, π x = c * Real.exp (-V x))
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B) (hw : HasTruncatedWeightGradBound ρ π β M C5)
    (htrunc : HasTruncationApprox (rkhsKernel H₀) ρ π β δ M)
    (hβ : -1 ≤ β) (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hint_w : Integrable (fun x ↦ (ρ x / π x) ^ β * ρ x))
    (hint_wV : Integrable (fun x ↦ (ρ x / π x) ^ β * ρ x * ‖gradient V x‖)) :
    let g := popLimitVecField (rkhsKernel H₀) ρ π β M
    ∫ x, (ρ x / π x) ^ β * (-⟪gradient V x, g x⟫_ℝ + eucDiv g x) ∂(densityMeasure ρ) ≤
      -(β + 1) * (steinFisherInfo (rkhsKernel H₀) ρ π - δ) := by
  obtain ⟨hM, happrox⟩ := (hasTruncationApprox_def (rkhsKernel H₀) ρ π β δ M).mp htrunc
  have hibp := (truncated_stein_ibp hc hV_c1 hπ_eq hρ hπ hH hw hM hlog hint_w hint_wV).2
  have hle : steinFisherInfo (rkhsKernel H₀) ρ π - δ ≤
      ∫ x, ∫ y, (ρ x / π x) ^ β * min ((π x / ρ x) ^ β) M *
        steinIntegrand (rkhsKernel H₀) ρ π x y ∂(densityMeasure ρ) ∂(densityMeasure ρ) := by
    linarith [(abs_le.mp happrox).2]
  have hβ1 : 0 ≤ β + 1 := by linarith
  calc ∫ x, (ρ x / π x) ^ β * (-⟪gradient V x,
          popLimitVecField (rkhsKernel H₀) ρ π β M x⟫_ℝ +
          eucDiv (popLimitVecField (rkhsKernel H₀) ρ π β M) x) ∂(densityMeasure ρ)
      = -(β + 1) * ∫ x, ∫ y, (ρ x / π x) ^ β * min ((π x / ρ x) ^ β) M *
          steinIntegrand (rkhsKernel H₀) ρ π x y ∂(densityMeasure ρ) ∂(densityMeasure ρ) := hibp
    _ ≤ -(β + 1) * (steinFisherInfo (rkhsKernel H₀) ρ π - δ) := by nlinarith

/-- Attainability of Assumption 4 (`\label{asp:1}`, `iclr2023_conference.tex:401-411`) via
dominated convergence: if the Stein integrand is `(densityMeasure ρ).prod (densityMeasure ρ)`-
integrable, then for every $\beta \in \mathbb{R}$ and $\delta > 0$, there exists $M > 0$
satisfying `HasTruncationApprox k ρ π β δ M`. -/
theorem exists_hasTruncationApprox_of_integrable {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hk_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      steinIntegrand k ρ π p.1 p.2) ((densityMeasure ρ).prod (densityMeasure ρ)))
    (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ HasTruncationApprox k ρ π β δ M := by
  have := hρ.isProbabilityMeasure
  let μ := densityMeasure ρ
  let F : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun n p ↦
    (ρ p.1 / π p.1) ^ β * min ((π p.1 / ρ p.1) ^ β) ((n : ℝ) + 1) *
      steinIntegrand k ρ π p.1 p.2
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (μ.prod μ) := fun n ↦ by
    have hw_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (ρ p.1 / π p.1) ^ β * min ((π p.1 / ρ p.1) ^ β) ((n : ℝ) + 1)) :=
      (((contDiff_importanceWeight hπ hρ β).continuous.comp continuous_fst).mul
        (((contDiff_importanceWeight hρ hπ β).continuous.comp continuous_fst).min
          continuous_const))
    exact hw_cont.aestronglyMeasurable.mul hk_int.aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ p ∂(μ.prod μ),
      ‖F n p‖ ≤ ‖steinIntegrand k ρ π p.1 p.2‖ := fun n ↦
    Filter.Eventually.of_forall fun p ↦ by
      obtain ⟨hnn, hle⟩ :=
        truncated_ratio_nonneg_le_one (hρ.pos p.1) (hπ.pos p.1) (by positivity : (0 : ℝ) < n + 1)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_left (abs_nonneg _) hle
  have hF_lim : ∀ᵐ p ∂(μ.prod μ),
      Tendsto (fun n : ℕ ↦ F n p) atTop (𝓝 (steinIntegrand k ρ π p.1 p.2)) := by
    refine Filter.Eventually.of_forall fun p ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ((π p.1 / ρ p.1) ^ β)
    have hev : ∀ᶠ n in atTop, F n p = steinIntegrand k ρ π p.1 p.2 := by
      refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
      have hmin : min ((π p.1 / ρ p.1) ^ β) ((n : ℝ) + 1) = (π p.1 / ρ p.1) ^ β :=
        min_eq_left (hN.le.trans (by exact_mod_cast hn.trans (Nat.le_succ n)))
      have hr := hρ.pos p.1; have hp := hπ.pos p.1; dsimp [F]
      rw [hmin, ← Real.mul_rpow (div_pos hr hp).le (div_pos hp hr).le]
      have h1 : (ρ p.1 / π p.1) * (π p.1 / ρ p.1) = 1 := by field_simp [hr.ne', hp.ne']
      rw [h1, Real.one_rpow, one_mul]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
    (tendsto_integral_of_dominated_convergence _ hF_meas hk_int.norm hF_bound hF_lim) δ hδ
  have hN' := hN N le_rfl
  rw [Real.dist_eq, abs_sub_comm] at hN'
  let M : ℝ := (N : ℝ) + 1; have hM : 0 < M := by positivity
  have hF_int : Integrable (F N) (μ.prod μ) := hk_int.norm.mono' (hF_meas N) (hF_bound N)
  have hI_eq : steinFisherInfo k ρ π = ∫ p, steinIntegrand k ρ π p.1 p.2 ∂(μ.prod μ) := by
    rw [steinFisherInfo_def]; simp_rw [← steinIntegrand_def]
    exact (integral_prod (fun p ↦ steinIntegrand k ρ π p.1 p.2) hk_int).symm
  have hFN_eq : ∫ x, ∫ y, (ρ x / π x) ^ β * min ((π x / ρ x) ^ β) M *
        steinIntegrand k ρ π x y ∂μ ∂μ = ∫ p, F N p ∂(μ.prod μ) :=
    (integral_prod (F N) hF_int).symm
  refine ⟨M, hM, (hasTruncationApprox_def k ρ π β δ M).2 ⟨hM, ?_⟩⟩
  rw [hI_eq, hFN_eq]; exact hN'.le

end TruncatedSteinIBP

end Papers.arxiv_2210_00462
