module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lindon Roberts, Edward Smyth, "A simplified
   convergence theory for Byzantine resilient stochastic gradient descent", arXiv:2208.11879
   (v1), https://arxiv.org/abs/2208.11879, DOI: https://doi.org/10.1016/j.ejco.2022.100038.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11879.ExistingTheory
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Faithful Almost-Sure Convergence Theory for BRSGD (Theorem 2.6)

Formalization of Theorem 2.6 (`\label{thm_old_convergence}`) from Lindon Roberts and Edward Smyth,
*A Simplified Convergence Theory for Byzantine Resilient Stochastic Gradient Descent*
(`arXiv:2208.11879v1`), Section 2.3, without assuming any global Lipschitz gradient bound
(`HasLipschitzGrad`), under the hypotheses of Theorem 2.6 together with the Blanchard et al. (2017)
cone-angle condition $\cos(\alpha) \|\mathbb{E}_k[A_k]\| \|\nabla F(w_k)\| \le
\langle \mathbb{E}_k[A_k], \nabla F(w_k) \rangle$.

The proof uses standard Lean axioms only and proceeds in four steps:

1. **Spherical triangle inequality**: if $\alpha, \beta \ge 0$ with $\alpha + \beta < \pi / 2$ and
   both $w$ and $u$ lie within angular cones of angles $\beta$ and $\alpha$ around a nonzero vector
   $g$, then $\langle w, u \rangle \ge 0$.
2. **Gradient integrability and conditional second-moment bound without global $L$-smoothness**:
   from $C^3$ regularity of $F$ and unbiasedness $\mathbb{E}_k[G_k] = \nabla F(w_k)$, conditional
   Jensen's inequality yields $\mathbb{E}[\|\nabla F(w_k)\|^2] < \infty$, the conditional
   bias-variance decomposition, and
   $\mathbb{E}_k[\|A_k\|^2] \le (C_1 + C_2)(1 + \sin^2(\alpha) / \eta(m, q)^2)\|\nabla F(w_k)\|^2$.
3. **Almost-sure boundedness via Robbins–Siegmund**: the squared distance Lyapunov function
   $V(w) = \frac{1}{2}\max(\|w\| - \sqrt{D}, 0)^2$ satisfies an almost-supermartingale recurrence
   whose drift is nonpositive by the spherical triangle inequality and horizon coercivity, so the
   Robbins–Siegmund theorem implies that $\{w_k\}$ is almost surely bounded.
4. **Compactly supported bump localization and stopped descent**: for each integer radius $M$,
   multiplying $F - F_{\mathrm{low}}$ by a smooth bump function yields a globally $L_M$-smooth
   bounded objective $\tilde{F}_M$ agreeing with $F - F_{\mathrm{low}}$ on the ball of radius
   $M + 1$. Applying one-step descent to the process stopped upon leaving the ball of radius $M$,
   telescoping, and taking a countable union over $M \in \mathbb{N}$ establishes
   $\lim_{k \to \infty} \|\nabla F(w_k)\| = 0$ almost surely.

## Main declarations

* `Papers.arxiv_2208_11879.thm_old_convergence`: Theorem 2.6
  under $C^3$ regularity, eventual convexity, moment bounds, equation (2.10), and the Blanchard
  et al. cone-angle condition.
* `Papers.arxiv_2208_11879.thm_old_convergence_of_ball`: corollary of `thm_old_convergence`
  replacing the cone-angle condition with Blanchard et al.'s ball resilience condition
  $\|\mathbb{E}_k[A_k] - \nabla F(w_k)\| \le \sin(\alpha)\|\nabla F(w_k)\|$.

## Source correspondence

From `main_arxiv.tex` (`arXiv:2208.11879v1`), Section 2.3:

* `\label{thm_old_convergence}` (Theorem 2.6, lines 311–323): `thm_old_convergence`,
  `thm_old_convergence_of_ball`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_11879

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped RealInnerProductSpace Gradient Topology BigOperators ENNReal NNReal

section Helpers

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {d : ℕ}

/-! ### Step 1: Spherical triangle inequality -/

private lemma inner_nonneg_of_cos_le {α β : ℝ}
    {w u g : EuclideanSpace ℝ (Fin d)}
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hαβ : α + β < Real.pi / 2)
    (hg : g ≠ 0)
    (hw : Real.cos β * (‖w‖ * ‖g‖) ≤ ⟪w, g⟫)
    (hu : Real.cos α * (‖u‖ * ‖g‖) ≤ ⟪u, g⟫) :
    0 ≤ ⟪w, u⟫ := by
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hg
  let e : EuclideanSpace ℝ (Fin d) := ‖g‖⁻¹ • g
  have he_norm : ‖e‖ = 1 := by
    simp [e, norm_smul, inv_mul_cancel₀ hg_pos.ne']
  have he_inner : ⟪e, e⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  let a : ℝ := ⟪w, e⟫
  let b : ℝ := ⟪u, e⟫
  have ha_ge : Real.cos β * ‖w‖ ≤ a := by
    have h1 : a = ‖g‖⁻¹ * ⟪w, g⟫ := by
      dsimp [a, e]
      rw [inner_smul_right]
    rw [h1, le_inv_mul_iff₀ hg_pos]
    linarith
  have hb_ge : Real.cos α * ‖u‖ ≤ b := by
    have h1 : b = ‖g‖⁻¹ * ⟪u, g⟫ := by
      dsimp [b, e]
      rw [inner_smul_right]
    rw [h1, le_inv_mul_iff₀ hg_pos]
    linarith
  have hα_lt : α < Real.pi / 2 := by linarith
  have hβ_lt : β < Real.pi / 2 := by linarith
  have hcosα : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα_lt.le⟩
  have hcosβ : 0 ≤ Real.cos β :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hβ_lt.le⟩
  have hsinα : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos])
  have hsinβ : 0 ≤ Real.sin β :=
    Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith [Real.pi_pos])
  let wPerp : EuclideanSpace ℝ (Fin d) := w - a • e
  let uPerp : EuclideanSpace ℝ (Fin d) := u - b • e
  have hw_orth : ⟪wPerp, e⟫ = 0 := by
    dsimp [wPerp, a]
    rw [inner_sub_left, inner_smul_left, he_inner]
    simp
  have hu_orth : ⟪uPerp, e⟫ = 0 := by
    dsimp [uPerp, b]
    rw [inner_sub_left, inner_smul_left, he_inner]
    simp
  have hw_eq : w = a • e + wPerp := by
    dsimp [wPerp]
    abel
  have hu_eq : u = b • e + uPerp := by
    dsimp [uPerp]
    abel
  have hinner_decomp : ⟪w, u⟫ = a * b + ⟪wPerp, uPerp⟫ := by
    conv_lhs => rw [hw_eq, hu_eq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, he_inner, hw_orth]
    rw [real_inner_comm uPerp e, hu_orth]
    ring
  have hwPerp_sq : ‖wPerp‖ ^ 2 = ‖w‖ ^ 2 - a ^ 2 := by
    dsimp [wPerp]
    have hnorm_ae : ‖a • e‖ = |a| := by simp [norm_smul, he_norm]
    have hinner_ae : ⟪w, a • e⟫ = a * a := by simp [inner_smul_right, a]
    rw [norm_sub_sq_real, hnorm_ae, sq_abs, hinner_ae]
    ring
  have huPerp_sq : ‖uPerp‖ ^ 2 = ‖u‖ ^ 2 - b ^ 2 := by
    dsimp [uPerp]
    have hnorm_be : ‖b • e‖ = |b| := by simp [norm_smul, he_norm]
    have hinner_be : ⟪u, b • e⟫ = b * b := by simp [inner_smul_right, b]
    rw [norm_sub_sq_real, hnorm_be, sq_abs, hinner_be]
    ring
  have hwPerp_le : ‖wPerp‖ ≤ Real.sin β * ‖w‖ := by
    have hsq : ‖wPerp‖ ^ 2 ≤ (Real.sin β * ‖w‖) ^ 2 := by
      have ha_sq : (Real.cos β * ‖w‖) ^ 2 ≤ a ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hcosβ (norm_nonneg w)) ha_ge 2
      have hpyth : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
      nlinarith [hwPerp_sq, sq_nonneg ‖w‖]
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hsinβ (norm_nonneg w)) (by nlinarith)
  have huPerp_le : ‖uPerp‖ ≤ Real.sin α * ‖u‖ := by
    have hsq : ‖uPerp‖ ^ 2 ≤ (Real.sin α * ‖u‖) ^ 2 := by
      have hb_sq : (Real.cos α * ‖u‖) ^ 2 ≤ b ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hcosα (norm_nonneg u)) hb_ge 2
      have hpyth : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
      nlinarith [huPerp_sq, sq_nonneg ‖u‖]
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hsinα (norm_nonneg u)) (by nlinarith)
  have hab_ge : Real.cos β * Real.cos α * (‖w‖ * ‖u‖) ≤ a * b := by
    have h1 : (Real.cos β * ‖w‖) * (Real.cos α * ‖u‖) ≤ a * b :=
      mul_le_mul ha_ge hb_ge (mul_nonneg hcosα (norm_nonneg u))
        (le_trans (mul_nonneg hcosβ (norm_nonneg w)) ha_ge)
    linarith
  have hperp_ge : -(Real.sin β * Real.sin α * (‖w‖ * ‖u‖)) ≤ ⟪wPerp, uPerp⟫ := by
    have hcs : |⟪wPerp, uPerp⟫| ≤ ‖wPerp‖ * ‖uPerp‖ := abs_real_inner_le_norm _ _
    have hmul : ‖wPerp‖ * ‖uPerp‖ ≤ (Real.sin β * ‖w‖) * (Real.sin α * ‖u‖) :=
      mul_le_mul hwPerp_le huPerp_le (norm_nonneg _) (mul_nonneg hsinβ (norm_nonneg w))
    have hneg : -(‖wPerp‖ * ‖uPerp‖) ≤ ⟪wPerp, uPerp⟫ := by
      linarith [(abs_le.1 hcs).1]
    linarith
  have hcos_add : Real.cos (α + β) = Real.cos α * Real.cos β - Real.sin α * Real.sin β :=
    Real.cos_add α β
  have hcos_nonneg : 0 ≤ Real.cos (α + β) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hαβ.le⟩
  have hprod_nonneg : 0 ≤ Real.cos (α + β) * (‖w‖ * ‖u‖) :=
    mul_nonneg hcos_nonneg (mul_nonneg (norm_nonneg w) (norm_nonneg u))
  have hcos_expand :
      Real.cos (α + β) * (‖w‖ * ‖u‖) =
        Real.cos β * Real.cos α * (‖w‖ * ‖u‖) - Real.sin β * Real.sin α * (‖w‖ * ‖u‖) := by
    rw [hcos_add]
    ring
  linarith

/-! ### Step 2: Regularity, integrability, pull-out,
  and bias-variance without global $L$-smoothness -/

private lemma continuous_gradient_of_contDiff {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 3 F) : Continuous (∇ F) := by
  have hfd : Continuous (fderiv ℝ F) := (hF.of_le (by norm_num)).continuous_fderiv one_ne_zero
  have heq : ∇ F = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ F := by
    ext x
    rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp hfd

private lemma integrable_inner_of_sq_local {X Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Integrable X μ) (hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ)
    (hY : Integrable Y μ) (hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪X ω, Y ω⟫) μ :=
    hX.aestronglyMeasurable.inner hY.aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ 2⁻¹ * ‖X ω‖ ^ 2 + 2⁻¹ * ‖Y ω‖ ^ 2) μ :=
    (hX_sq.const_mul _).add (hY_sq.const_mul _)
  refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hcs : |⟪X ω, Y ω⟫| ≤ ‖X ω‖ * ‖Y ω‖ := abs_real_inner_le_norm _ _
  have hamgm := two_mul_le_add_sq ‖X ω‖ ‖Y ω‖
  linarith

private lemma abs_coord_le_norm_local (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x.ofLp i| ≤ ‖x‖ := by
  have hsq : |x.ofLp i| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.norm_sq_eq]
    have hterm : (x.ofLp i) ^ 2 = ‖x.ofLp i‖ ^ 2 := by simp [Real.norm_eq_abs]
    rw [hterm]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x.ofLp j‖) (Finset.mem_univ i)
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) (by linarith)

private lemma inner_eq_sum_coords_local (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫ = ∑ i : Fin d, u.ofLp i * v.ofLp i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change v.ofLp i * u.ofLp i = u.ofLp i * v.ofLp i
  ring

private lemma condExp_inner_of_stronglyMeasurable_left_local
    {ℱ : Filtration ℕ m₀} {k : ℕ}
    {X Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hX_meas : StronglyMeasurable[ℱ k] X) (hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ)
    (hY : Integrable Y μ) (hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ) :
    μ[fun ω ↦ ⟪X ω, Y ω⟫ | ℱ k] =ᵐ[μ] fun ω ↦ ⟪X ω, μ[Y | ℱ k] ω⟫ := by
  have hsum_eq : (fun ω ↦ ⟪X ω, Y ω⟫) =
      ∑ i : Fin d, fun ω ↦ (X ω).ofLp i * (Y ω).ofLp i := by
    ext ω; rw [inner_eq_sum_coords_local, Finset.sum_apply]
  rw [hsum_eq]
  let projCLM : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  have hcoord_X : ∀ i : Fin d, StronglyMeasurable[ℱ k] (fun ω ↦ (X ω).ofLp i) :=
    fun i ↦ (projCLM i).continuous.comp_stronglyMeasurable hX_meas
  have hcoord_Y : ∀ i : Fin d, Integrable (fun ω ↦ (Y ω).ofLp i) μ :=
    fun i ↦ (projCLM i).integrable_comp hY
  have hcoord_mul : ∀ i : Fin d, Integrable (fun ω ↦ (X ω).ofLp i * (Y ω).ofLp i) μ := by
    intro i
    have hmeas : AEStronglyMeasurable (fun ω ↦ (X ω).ofLp i * (Y ω).ofLp i) μ :=
      ((hcoord_X i).mono (ℱ.le k)).aestronglyMeasurable.mul (hcoord_Y i).aestronglyMeasurable
    have hdom : Integrable (fun ω ↦ 2⁻¹ * ‖X ω‖ ^ 2 + 2⁻¹ * ‖Y ω‖ ^ 2) μ :=
      (hX_sq.const_mul _).add (hY_sq.const_mul _)
    refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hmul : |(X ω).ofLp i| * |(Y ω).ofLp i| ≤ ‖X ω‖ * ‖Y ω‖ :=
      mul_le_mul (abs_coord_le_norm_local (X ω) i) (abs_coord_le_norm_local (Y ω) i)
        (abs_nonneg _) (norm_nonneg _)
    have hamgm := two_mul_le_add_sq ‖X ω‖ ‖Y ω‖
    linarith
  have hsum_ce := condExp_finsetSum (μ := μ) (m := ℱ k) (s := Finset.univ)
    (fun i _ ↦ hcoord_mul i)
  have hterm_ce : ∀ i : Fin d,
      μ[fun ω ↦ (X ω).ofLp i * (Y ω).ofLp i | ℱ k] =ᵐ[μ]
        fun ω ↦ (X ω).ofLp i * (μ[Y | ℱ k] ω).ofLp i := by
    intro i
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ k) (μ := μ)
      (hcoord_X i) (hcoord_mul i) (hcoord_Y i)
    have hclm := ContinuousLinearMap.comp_condExp_comm (m := ℱ k) (μ := μ) hY (projCLM i)
    filter_upwards [hpull, hclm] with ω hω1 hω2
    have hω1' : μ[fun ω' ↦ (X ω').ofLp i * (Y ω').ofLp i | ℱ k] ω =
        (X ω).ofLp i * μ[fun ω' ↦ (Y ω').ofLp i | ℱ k] ω := hω1
    have hω2' : (μ[Y | ℱ k] ω).ofLp i = μ[fun ω' ↦ (Y ω').ofLp i | ℱ k] ω := hω2
    rw [hω1', ← hω2']
  have hterms_ae : (∑ i : Fin d, μ[fun ω ↦ (X ω).ofLp i * (Y ω).ofLp i | ℱ k]) =ᵐ[μ]
      fun ω ↦ ∑ i : Fin d, (X ω).ofLp i * (μ[Y | ℱ k] ω).ofLp i := by
    filter_upwards [eventually_all.2 hterm_ce] with ω hω; simp [hω]
  filter_upwards [hsum_ce, hterms_ae] with ω hω1 hω2
  exact (hω1.trans hω2).trans (inner_eq_sum_coords_local _ _).symm

private lemma integrable_norm_grad_sq_of_unbiased [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hcont_grad : Continuous (∇ F))
    (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hunbiased : ∀ k : ℕ, μ[G k | ℱ k] =ᵐ[μ] fun ω ↦ ∇ F (w k ω))
    (k : ℕ) :
    Integrable (fun ω ↦ ‖∇ F (w k ω)‖ ^ 2) μ := by
  have hsm : StronglyMeasurable[ℱ k] (fun ω ↦ ∇ F (w k ω)) :=
    hcont_grad.comp_stronglyMeasurable (hproc.adapted_w k)
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖∇ F (w k ω)‖ ^ 2) μ :=
    ((hsm.mono (ℱ.le k)).norm.pow 2).aestronglyMeasurable
  have hdom : Integrable (μ[fun ω ↦ ‖G k ω‖ ^ 2 | ℱ k]) μ := integrable_condExp
  refine hdom.mono' hmeas ?_
  have hnorm_le : (fun ω ↦ ‖μ[G k | ℱ k] ω‖) ≤ᵐ[μ] μ[fun ω ↦ ‖G k ω‖ | ℱ k] :=
    norm_condExp_le (G k)
  have hjensen := sq_condExp_norm_le_condExp_norm_sq (ℱ.le k)
    (hproc.integrable_G k) (hproc.integrable_sq_G k)
  filter_upwards [hunbiased k, hnorm_le, hjensen] with ω hunb hnl hj
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : ‖∇ F (w k ω)‖ ≤ μ[fun ω' ↦ ‖G k ω'‖ | ℱ k] ω := by
    rw [← hunb]
    exact hnl
  have h2 : ‖∇ F (w k ω)‖ ^ 2 ≤ (μ[fun ω' ↦ ‖G k ω'‖ | ℱ k] ω) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact h2.trans hj

private lemma integrable_grad_of_unbiased
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {w G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hunbiased : ∀ k : ℕ, μ[G k | ℱ k] =ᵐ[μ] fun ω ↦ ∇ F (w k ω))
    (k : ℕ) :
    Integrable (fun ω ↦ ∇ F (w k ω)) μ :=
  integrable_condExp.congr (hunbiased k)

private lemma condExp_norm_A_sq_le_mul_grad_sq [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {α C₁ C₂ : ℝ} {m q : ℕ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hcont_grad : Continuous (∇ F))
    (hres : IsAlphaByzantineResilient ℱ μ F w A G α C₁ C₂)
    (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hunbiased : ∀ k : ℕ, μ[G k | ℱ k] =ᵐ[μ] fun ω ↦ ∇ F (w k ω))
    (hmq : 2 * q + 2 < m)
    (heta : ∀ k : ℕ, ∀ᵐ ω ∂μ,
      blanchardEta m q *
          Real.sqrt (μ[fun ω' ↦ ‖G k ω' - ∇ F (w k ω')‖ ^ 2 | ℱ k] ω) ≤
        Real.sin α * ‖∇ F (w k ω)‖)
    (k : ℕ) :
    ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ ‖A k ω'‖ ^ 2 | ℱ k] ω ≤
        (C₁ + C₂) * (1 + (Real.sin α) ^ 2 / (blanchardEta m q) ^ 2) * ‖∇ F (w k ω)‖ ^ 2 := by
  have hsm_grad : StronglyMeasurable[ℱ k] (fun ω ↦ ∇ F (w k ω)) :=
    hcont_grad.comp_stronglyMeasurable (hproc.adapted_w k)
  have hint_grad : Integrable (fun ω ↦ ∇ F (w k ω)) μ :=
    integrable_grad_of_unbiased hunbiased k
  have hint_grad_sq : Integrable (fun ω ↦ ‖∇ F (w k ω)‖ ^ 2) μ :=
    integrable_norm_grad_sq_of_unbiased hcont_grad hproc hunbiased k
  have hint_inner : Integrable (fun ω ↦ ⟪∇ F (w k ω), G k ω⟫) μ :=
    integrable_inner_of_sq_local hint_grad hint_grad_sq (hproc.integrable_G k)
      (hproc.integrable_sq_G k)
  let f1 : Ω → ℝ := fun ω ↦ ‖G k ω‖ ^ 2
  let f2 : Ω → ℝ := fun ω ↦ (2 : ℝ) • ⟪∇ F (w k ω), G k ω⟫
  let f3 : Ω → ℝ := fun ω ↦ ‖∇ F (w k ω)‖ ^ 2
  have h1 : Integrable f1 μ := hproc.integrable_sq_G k
  have h2 : Integrable f2 μ := hint_inner.smul (2 : ℝ)
  have h3 : Integrable f3 μ := hint_grad_sq
  have hpt : (fun ω ↦ ‖G k ω - ∇ F (w k ω)‖ ^ 2) = (f1 - f2) + f3 := by
    ext ω
    dsimp [f1, f2, f3]
    rw [norm_sub_sq_real, real_inner_comm]
  have hce_add := condExp_add (h1.sub h2) h3 (ℱ k)
  have hce_sub := condExp_sub h1 h2 (ℱ k)
  have hce_smul : μ[f2 | ℱ k] =ᵐ[μ] (2 : ℝ) • μ[fun ω ↦ ⟪∇ F (w k ω), G k ω⟫ | ℱ k] :=
    condExp_smul (2 : ℝ) (fun ω ↦ ⟪∇ F (w k ω), G k ω⟫) (ℱ k)
  have hce_grad : μ[f3 | ℱ k] = f3 :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hsm_grad.norm.pow 2) h3
  have hpull := condExp_inner_of_stronglyMeasurable_left_local hsm_grad hint_grad_sq
    (hproc.integrable_G k) (hproc.integrable_sq_G k)
  have hdec : μ[fun ω' ↦ ‖G k ω'‖ ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ ‖∇ F (w k ω)‖ ^ 2 +
        μ[fun ω' ↦ ‖G k ω' - ∇ F (w k ω')‖ ^ 2 | ℱ k] ω := by
    filter_upwards [hce_add, hce_sub, hce_smul, hpull, hunbiased k] with
      ω hω_add hω_sub hω_smul hω_pull hω_unb
    rw [hpt]
    have h_add : μ[(f1 - f2) + f3 | ℱ k] ω = μ[f1 - f2 | ℱ k] ω + μ[f3 | ℱ k] ω := hω_add
    have h_sub : μ[f1 - f2 | ℱ k] ω = μ[f1 | ℱ k] ω - μ[f2 | ℱ k] ω := hω_sub
    have h_smul : μ[f2 | ℱ k] ω = 2 * μ[fun ω' ↦ ⟪∇ F (w k ω'), G k ω'⟫ | ℱ k] ω := hω_smul
    have h_grad : μ[f3 | ℱ k] ω = ‖∇ F (w k ω)‖ ^ 2 := congrFun hce_grad ω
    have h_inner : μ[fun ω' ↦ ⟪∇ F (w k ω'), G k ω'⟫ | ℱ k] ω = ‖∇ F (w k ω)‖ ^ 2 := by
      rw [hω_pull, hω_unb, real_inner_self_eq_norm_sq]
    dsimp [f1] at h_sub
    linarith
  have hweak := hres.toIsWeakByzantineResilient hproc.integrable_G hproc.integrable_sq_G
  have heta_pos : 0 < blanchardEta m q := blanchardEta_pos hmq
  have hvar_nonneg : ∀ᵐ ω ∂μ,
      0 ≤ μ[fun ω' ↦ ‖G k ω' - ∇ F (w k ω')‖ ^ 2 | ℱ k] ω :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  filter_upwards [hweak.condExp_norm_sq_le k, hdec, heta k, hvar_nonneg] with
    ω hA hω_dec hη hv0
  have hlhs_nonneg :
      0 ≤ blanchardEta m q *
            Real.sqrt (μ[fun ω' ↦ ‖G k ω' - ∇ F (w k ω')‖ ^ 2 | ℱ k] ω) :=
    mul_nonneg heta_pos.le (Real.sqrt_nonneg _)
  have hsq_le :
      (blanchardEta m q *
          Real.sqrt (μ[fun ω' ↦ ‖G k ω' - ∇ F (w k ω')‖ ^ 2 | ℱ k] ω)) ^ 2 ≤
        (Real.sin α * ‖∇ F (w k ω)‖) ^ 2 :=
    pow_le_pow_left₀ hlhs_nonneg hη 2
  rw [mul_pow, Real.sq_sqrt hv0, mul_pow] at hsq_le
  have hvar_le :
      μ[fun ω' ↦ ‖G k ω' - ∇ F (w k ω')‖ ^ 2 | ℱ k] ω ≤
        (Real.sin α) ^ 2 / (blanchardEta m q) ^ 2 * ‖∇ F (w k ω)‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos heta_pos)]
    exact hsq_le
  have hG_le :
      μ[fun ω' ↦ ‖G k ω'‖ ^ 2 | ℱ k] ω ≤
        (1 + (Real.sin α) ^ 2 / (blanchardEta m q) ^ 2) * ‖∇ F (w k ω)‖ ^ 2 := by
    linarith
  have hE_nonneg : 0 ≤ C₁ + C₂ := (add_pos hres.c1_pos hres.c2_pos).le
  have hmul := mul_le_mul_of_nonneg_left hG_le hE_nonneg
  linarith

/-! ### Step 3: Almost-sure boundedness of iterates via Robbins–Siegmund -/

private def projClosedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (R : ℝ) (w : E) : E :=
  if ‖w - c‖ ≤ R then w else c + (R / ‖w - c‖) • (w - c)

private lemma projClosedBall_of_norm_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c w : E} {R : ℝ} (h : ‖w - c‖ ≤ R) :
    projClosedBall c R w = w :=
  ite_eq_left h

private lemma projClosedBall_of_lt_norm_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c w : E} {R : ℝ} (h : R < ‖w - c‖) :
    projClosedBall c R w = c + (R / ‖w - c‖) • (w - c) :=
  ite_eq_right (not_le.2 h)

private lemma norm_projClosedBall_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E} {R : ℝ} (hR : 0 ≤ R) (w : E) :
    ‖projClosedBall c R w - c‖ ≤ R := by
  by_cases h : ‖w - c‖ ≤ R
  · rw [projClosedBall_of_norm_sub_le h]; exact h
  · push Not at h
    have hw : 0 < ‖w - c‖ := lt_of_le_of_lt hR h
    have hsub : c + (R / ‖w - c‖) • (w - c) - c = (R / ‖w - c‖) • (w - c) := by abel
    rw [projClosedBall_of_lt_norm_sub h, hsub, norm_smul,
      Real.norm_of_nonneg (div_nonneg hR hw.le), div_mul_cancel₀ _ hw.ne']

private lemma continuous_projClosedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) {R : ℝ} (hR : 0 ≤ R) :
    Continuous (projClosedBall c R) := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · have hconst : projClosedBall c 0 = fun _ ↦ c := by
      funext w
      by_cases h : ‖w - c‖ ≤ 0
      · rw [projClosedBall_of_norm_sub_le h]
        exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h (norm_nonneg _)))
      · push Not at h
        rw [projClosedBall_of_lt_norm_sub h, zero_div, zero_smul, add_zero]
    rw [hconst]
    exact continuous_const
  · have heq : projClosedBall c R = fun w ↦ c + (R / max R ‖w - c‖) • (w - c) := by
      funext w
      by_cases h : ‖w - c‖ ≤ R
      · rw [projClosedBall_of_norm_sub_le h, max_eq_left h, div_self hR_pos.ne', one_smul]
        abel
      · push Not at h
        rw [projClosedBall_of_lt_norm_sub h, max_eq_right h.le]
    rw [heq]
    have hsub : Continuous (fun w : E ↦ w - c) := continuous_id.sub continuous_const
    have hden : Continuous (fun w : E ↦ max R ‖w - c‖) := continuous_const.max hsub.norm
    have hden_ne : ∀ w : E, max R ‖w - c‖ ≠ 0 :=
      fun w ↦ (lt_of_lt_of_le hR_pos (le_max_left _ _)).ne'
    exact continuous_const.add ((continuous_const.div hden hden_ne).smul hsub)

private def excessDistSq (R : ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2) * (max (‖w‖ - R) 0) ^ 2

private lemma norm_sub_projClosedBall_zero {R : ℝ} (hR : 0 ≤ R)
    (w : EuclideanSpace ℝ (Fin d)) :
    ‖w - projClosedBall (0 : EuclideanSpace ℝ (Fin d)) R w‖ = max (‖w‖ - R) 0 := by
  by_cases hle : ‖w‖ ≤ R
  · have hle' : ‖w - 0‖ ≤ R := by simpa using hle
    rw [projClosedBall_of_norm_sub_le hle', sub_self, norm_zero, max_eq_right (by linarith)]
  · push Not at hle
    have hlt' : R < ‖w - 0‖ := by simpa using hle
    have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt hR hle
    rw [projClosedBall_of_lt_norm_sub hlt', zero_add, sub_zero]
    have hsub : w - (R / ‖w‖) • w = (1 - R / ‖w‖) • w := by
      rw [sub_smul, one_smul]
    have hcoeff_pos : 0 < 1 - R / ‖w‖ := by
      have hdiv : R / ‖w‖ < 1 := (div_lt_one hw_pos).2 hle
      linarith
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hcoeff_pos, sub_mul, one_mul,
      div_mul_cancel₀ _ hw_pos.ne', max_eq_left (by linarith)]

private lemma excessDistSq_le_step {R : ℝ} (hR : 0 ≤ R)
    (w w' : EuclideanSpace ℝ (Fin d)) :
    excessDistSq R w' ≤
      excessDistSq R w +
        ⟪w - projClosedBall (0 : EuclideanSpace ℝ (Fin d)) R w, w' - w⟫ +
        (1 / 2) * ‖w' - w‖ ^ 2 := by
  let p := projClosedBall (0 : EuclideanSpace ℝ (Fin d)) R w
  have hp_norm : ‖p‖ ≤ R := by
    simpa [p] using norm_projClosedBall_sub_le (c := (0 : EuclideanSpace ℝ (Fin d))) hR w
  have hmax_le : max (‖w'‖ - R) 0 ≤ ‖w' - p‖ := by
    refine max_le ?_ (norm_nonneg _)
    have htri := norm_le_insert' w' p
    linarith
  have hsq_le : (max (‖w'‖ - R) 0) ^ 2 ≤ ‖w' - p‖ ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) hmax_le 2
  have hexp : ‖w' - p‖ ^ 2 = ‖w - p‖ ^ 2 + 2 * ⟪w - p, w' - w⟫ + ‖w' - w‖ ^ 2 := by
    have hsplit : w' - p = (w - p) + (w' - w) := by abel
    rw [hsplit, norm_add_sq_real]
  have hVp : excessDistSq R w = (1 / 2) * ‖w - p‖ ^ 2 := by
    dsimp [excessDistSq, p]
    rw [norm_sub_projClosedBall_zero hR w]
  rw [hVp]
  dsimp [excessDistSq]
  linarith

private lemma ae_exists_norm_le_of_old_hypotheses [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {F_low D ε β α C₁ C₂ A₂ B₂ A₃ B₃ A₄ B₄ : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hres : IsAlphaByzantineResilient ℱ μ F w A G α C₁ C₂)
    (hsmooth : OldSmoothnessAssumption F F_low D ε β)
    (hgrad : OldGradientAssumption ℱ μ F w G A₂ B₂ A₃ B₃ A₄ B₄)
    (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hαβ : α + β < Real.pi / 2)
    (hangle : ∀ k : ℕ, ∀ᵐ ω ∂μ,
      Real.cos α * (‖μ[A k | ℱ k] ω‖ * ‖∇ F (w k ω)‖) ≤
        ⟪μ[A k | ℱ k] ω, ∇ F (w k ω)⟫)
    (hstep_sq : Summable (fun k ↦ (step k) ^ 2)) :
    ∀ᵐ ω ∂μ, ∃ M : ℕ, ∀ k : ℕ, ‖w k ω‖ ≤ (M : ℝ) := by
  let R : ℝ := Real.sqrt D
  have hR0 : 0 ≤ R := Real.sqrt_nonneg D
  have hR_sq : R ^ 2 = D := Real.sq_sqrt hsmooth.d_nonneg
  let p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    projClosedBall (0 : EuclideanSpace ℝ (Fin d)) R
  let V : EuclideanSpace ℝ (Fin d) → ℝ := excessDistSq R
  have hV_cont : Continuous V := by
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ max (‖x‖ - R) 0) :=
      (continuous_norm.sub continuous_const).max continuous_const
    exact continuous_const.mul (h1.pow 2)
  have hp_cont : Continuous p := continuous_projClosedBall (0 : EuclideanSpace ℝ (Fin d)) hR0
  have hV_nonneg : ∀ x, 0 ≤ V x := fun x ↦ by
    dsimp [V, excessDistSq]
    positivity
  have hV_le_sq : ∀ x, V x ≤ (1 / 2) * ‖x‖ ^ 2 := by
    intro x
    have hle : max (‖x‖ - R) 0 ≤ ‖x‖ := max_le (by linarith) (norm_nonneg x)
    have hsq : (max (‖x‖ - R) 0) ^ 2 ≤ ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (le_max_right _ _) hle 2
    dsimp [V, excessDistSq]
    linarith
  have hnorm_sq_le_V : ∀ x, ‖x‖ ^ 2 ≤ 4 * V x + 2 * D := by
    intro x
    have hle : ‖x‖ ≤ max (‖x‖ - R) 0 + R := by
      have h1 : ‖x‖ - R ≤ max (‖x‖ - R) 0 := le_max_left _ _
      linarith
    have hsq1 : ‖x‖ ^ 2 ≤ (max (‖x‖ - R) 0 + R) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg x) hle 2
    have hsq2 : 0 ≤ (max (‖x‖ - R) 0 - R) ^ 2 := sq_nonneg _
    dsimp [V, excessDistSq]
    nlinarith [hR_sq]
  have hV_adapted : StronglyAdapted ℱ (fun k ω ↦ V (w k ω)) :=
    fun k ↦ hV_cont.comp_stronglyMeasurable (hproc.adapted_w k)
  have hV_int : ∀ k, Integrable (fun ω ↦ V (w k ω)) μ := by
    intro k
    refine ((hproc.integrable_sq_w k).const_mul (1 / 2)).mono'
      ((hV_adapted k).mono (ℱ.le k)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hV_nonneg _)]
    exact hV_le_sq _
  let E : ℝ := C₁ + C₂
  have hE_pos : 0 < E := add_pos hres.c1_pos hres.c2_pos
  have hweak := hres.toIsWeakByzantineResilient hproc.integrable_G hproc.integrable_sq_G
  let βproc : ℕ → Ω → ℝ := fun k _ ↦ 2 * E * B₂ * (step k) ^ 2
  let Dproc : ℕ → Ω → ℝ := fun _ _ ↦ 0
  let ξproc : ℕ → Ω → ℝ := fun k _ ↦ (E * (A₂ + 2 * B₂ * D) / 2) * (step k) ^ 2
  have hasm : IsAlmostSupermartingale (fun k ω ↦ V (w k ω)) βproc Dproc ξproc ℱ μ := by
    rw [isAlmostSupermartingale_iff]
    refine ⟨hV_adapted, fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
      fun _ ↦ stronglyMeasurable_const, hV_int,
      fun _ ↦ Eventually.of_forall fun ω ↦ hV_nonneg (w _ ω),
      fun k ↦ Eventually.of_forall fun _ ↦ by
        dsimp [βproc]; have := hgrad.b2_nonneg; positivity,
      fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl,
      fun k ↦ Eventually.of_forall fun _ ↦ by
        dsimp [ξproc]
        have := hgrad.a2_nonneg; have := hgrad.b2_nonneg; have := hsmooth.d_nonneg
        positivity,
      fun k ↦ ?_⟩
    let X : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ w k ω - p (w k ω)
    have hX_meas : StronglyMeasurable[ℱ k] X :=
      (hproc.adapted_w k).sub (hp_cont.comp_stronglyMeasurable (hproc.adapted_w k))
    have hX_norm_le : ∀ ω, ‖X ω‖ ≤ ‖w k ω‖ := by
      intro ω
      dsimp [X, p]
      rw [norm_sub_projClosedBall_zero hR0 (w k ω)]
      exact max_le (by linarith) (norm_nonneg _)
    have hX_int : Integrable X μ := by
      refine (hproc.integrable_norm_w k).mono'
        (hX_meas.mono (ℱ.le k)).aestronglyMeasurable (Eventually.of_forall hX_norm_le)
    have hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ := by
      refine (hproc.integrable_sq_w k).mono'
        ((hX_meas.mono (ℱ.le k)).norm.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hX_norm_le ω) 2
    have hinner_int : Integrable (fun ω ↦ ⟪X ω, A k ω⟫) μ :=
      integrable_inner_of_sq_local hX_int hX_sq (hproc.integrable_A k) (hproc.integrable_sq_A k)
    let rhs : Ω → ℝ := fun ω ↦
      V (w k ω) - step k * ⟪X ω, A k ω⟫ + (1 / 2) * (step k) ^ 2 * ‖A k ω‖ ^ 2
    have hrhs_int : Integrable rhs μ :=
      ((hV_int k).sub (hinner_int.const_mul (step k))).add
        ((hproc.integrable_sq_A k).const_mul ((1 / 2) * (step k) ^ 2))
    have hpt_step : (fun ω ↦ V (w (k + 1) ω)) ≤ᵐ[μ] rhs := by
      refine Eventually.of_forall fun ω ↦ ?_
      have h1 := excessDistSq_le_step hR0 (w k ω) (w (k + 1) ω)
      have hsub := hproc.sub_iterate_eq k ω
      have hnsq := hproc.norm_sub_iterate_sq k ω
      have hinn : ⟪X ω, w (k + 1) ω - w k ω⟫ = -(step k * ⟪X ω, A k ω⟫) := by
        rw [hsub, inner_neg_right, inner_smul_right]
      dsimp [V, rhs, X, p] at h1 hinn ⊢
      rw [hinn, hnsq] at h1
      linarith
    have hce_mono : μ[fun ω ↦ V (w (k + 1) ω) | ℱ k] ≤ᵐ[μ] μ[rhs | ℱ k] :=
      condExp_mono (hV_int (k + 1)) hrhs_int hpt_step
    have hce_rhs_add := condExp_add ((hV_int k).sub (hinner_int.const_mul (step k)))
      ((hproc.integrable_sq_A k).const_mul ((1 / 2) * (step k) ^ 2)) (ℱ k)
    have hce_rhs_sub := condExp_sub (hV_int k) (hinner_int.const_mul (step k)) (ℱ k)
    have hce_V : μ[fun ω ↦ V (w k ω) | ℱ k] = fun ω ↦ V (w k ω) :=
      condExp_of_stronglyMeasurable (ℱ.le k) (hV_adapted k) (hV_int k)
    have hce_smul1 :
        μ[fun ω ↦ step k * ⟪X ω, A k ω⟫ | ℱ k] =ᵐ[μ]
          step k • μ[fun ω ↦ ⟪X ω, A k ω⟫ | ℱ k] :=
      condExp_smul (step k) (fun ω ↦ ⟪X ω, A k ω⟫) (ℱ k)
    have hce_smul2 :
        μ[fun ω ↦ (1 / 2) * (step k) ^ 2 * ‖A k ω‖ ^ 2 | ℱ k] =ᵐ[μ]
          ((1 / 2) * (step k) ^ 2) • μ[fun ω ↦ ‖A k ω‖ ^ 2 | ℱ k] :=
      condExp_smul ((1 / 2) * (step k) ^ 2) (fun ω ↦ ‖A k ω‖ ^ 2) (ℱ k)
    have hpull := condExp_inner_of_stronglyMeasurable_left_local hX_meas hX_sq
      (hproc.integrable_A k) (hproc.integrable_sq_A k)
    have hdrift_nonneg : ∀ᵐ ω ∂μ, 0 ≤ ⟪X ω, μ[A k | ℱ k] ω⟫ := by
      filter_upwards [hangle k] with ω hω_ang
      by_cases hle : ‖w k ω‖ ≤ R
      · have hle' : ‖w k ω - 0‖ ≤ R := by simpa using hle
        have hX0 : X ω = 0 := by
          dsimp [X, p]
          rw [projClosedBall_of_norm_sub_le hle', sub_self]
        rw [hX0, inner_zero_left]
      · push Not at hle
        have hlt' : R < ‖w k ω - 0‖ := by simpa using hle
        have hw_pos : 0 < ‖w k ω‖ := lt_of_le_of_lt hR0 hle
        have hD_le : D ≤ ‖w k ω‖ ^ 2 := by
          rw [← hR_sq]
          exact pow_le_pow_left₀ hR0 hle.le 2
        have hcos_beta_pos : 0 < Real.cos β :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hsmooth.beta_nonneg],
            hsmooth.beta_lt_pi_div_two⟩
        have hcos_ge := hsmooth.cos_beta_le (w k ω) hD_le
        have hg_ne : ∇ F (w k ω) ≠ 0 := by
          intro hg0
          rw [hg0, norm_zero, mul_zero, div_zero] at hcos_ge
          linarith
        have hden_pos : 0 < ‖w k ω‖ * ‖∇ F (w k ω)‖ :=
          mul_pos hw_pos (norm_pos_iff.2 hg_ne)
        have hw_cone : Real.cos β * (‖w k ω‖ * ‖∇ F (w k ω)‖) ≤ ⟪w k ω, ∇ F (w k ω)⟫ :=
          (le_div_iff₀ hden_pos).1 hcos_ge
        have hinner_wu : 0 ≤ ⟪w k ω, μ[A k | ℱ k] ω⟫ :=
          inner_nonneg_of_cos_le hres.alpha_nonneg hsmooth.beta_nonneg hαβ hg_ne hw_cone hω_ang
        have hX_eq : X ω = (1 - R / ‖w k ω‖) • w k ω := by
          dsimp [X, p]
          rw [projClosedBall_of_lt_norm_sub hlt', zero_add, sub_zero, sub_smul, one_smul]
        have hcoeff_pos : 0 < 1 - R / ‖w k ω‖ := by
          have : R / ‖w k ω‖ < 1 := (div_lt_one hw_pos).2 hle
          linarith
        rw [hX_eq, inner_smul_left]
        simpa only [RCLike.conj_to_real] using mul_nonneg hcoeff_pos.le hinner_wu
    filter_upwards [hce_mono, hce_rhs_add, hce_rhs_sub, hce_smul1, hce_smul2, hpull,
      hdrift_nonneg, hweak.condExp_norm_sq_le k, hgrad.condExp_norm_sq_le k] with
      ω hm ha hs hsm1 hsm2 hp hdn hA_le hG_le
    have hstep_pos : 0 < step k := hproc.step_pos k
    have hA_bound : μ[fun ω' ↦ ‖A k ω'‖ ^ 2 | ℱ k] ω ≤
        4 * E * B₂ * V (w k ω) + E * (A₂ + 2 * B₂ * D) := by
      have h1 : E * μ[fun ω' ↦ ‖G k ω'‖ ^ 2 | ℱ k] ω ≤ E * (A₂ + B₂ * ‖w k ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hG_le hE_pos.le
      have h2 : B₂ * ‖w k ω‖ ^ 2 ≤ B₂ * (4 * V (w k ω) + 2 * D) :=
        mul_le_mul_of_nonneg_left (hnorm_sq_le_V (w k ω)) hgrad.b2_nonneg
      have h3 : E * (A₂ + B₂ * ‖w k ω‖ ^ 2) ≤ E * (A₂ + B₂ * (4 * V (w k ω) + 2 * D)) :=
        mul_le_mul_of_nonneg_left (by linarith) hE_pos.le
      linarith
    have hce_rhs_eq : μ[rhs | ℱ k] ω =
        V (w k ω) - step k * ⟪X ω, μ[A k | ℱ k] ω⟫ +
          (1 / 2) * (step k) ^ 2 * μ[fun ω' ↦ ‖A k ω'‖ ^ 2 | ℱ k] ω := by
      have h1 : μ[rhs | ℱ k] ω =
          μ[fun ω' ↦ V (w k ω') - step k * ⟪X ω', A k ω'⟫ | ℱ k] ω +
            μ[fun ω' ↦ (1 / 2) * (step k) ^ 2 * ‖A k ω'‖ ^ 2 | ℱ k] ω := ha
      have h2 : μ[fun ω' ↦ V (w k ω') - step k * ⟪X ω', A k ω'⟫ | ℱ k] ω =
          μ[fun ω' ↦ V (w k ω') | ℱ k] ω -
            μ[fun ω' ↦ step k * ⟪X ω', A k ω'⟫ | ℱ k] ω := hs
      have h3 : μ[fun ω' ↦ V (w k ω') | ℱ k] ω = V (w k ω) := congrFun hce_V ω
      have h4 : μ[fun ω' ↦ step k * ⟪X ω', A k ω'⟫ | ℱ k] ω =
          step k * μ[fun ω' ↦ ⟪X ω', A k ω'⟫ | ℱ k] ω := hsm1
      have h5 : μ[fun ω' ↦ (1 / 2) * (step k) ^ 2 * ‖A k ω'‖ ^ 2 | ℱ k] ω =
          (1 / 2) * (step k) ^ 2 * μ[fun ω' ↦ ‖A k ω'‖ ^ 2 | ℱ k] ω := hsm2
      rw [h1, h2, h3, h4, h5, hp]
    have hdrift_term : 0 ≤ step k * ⟪X ω, μ[A k | ℱ k] ω⟫ :=
      mul_nonneg hstep_pos.le hdn
    have hquad_term :
        (1 / 2) * (step k) ^ 2 * μ[fun ω' ↦ ‖A k ω'‖ ^ 2 | ℱ k] ω ≤
          (1 / 2) * (step k) ^ 2 * (4 * E * B₂ * V (w k ω) + E * (A₂ + 2 * B₂ * D)) :=
      mul_le_mul_of_nonneg_left hA_bound (by positivity)
    dsimp [βproc, Dproc, ξproc]
    linarith
  have hβ_sum : ∀ᵐ ω ∂μ, Summable (fun k ↦ βproc k ω) :=
    Eventually.of_forall fun _ ↦ hstep_sq.mul_left (2 * E * B₂)
  have hξ_sum : ∀ᵐ ω ∂μ, Summable (fun k ↦ ξproc k ω) :=
    Eventually.of_forall fun _ ↦ hstep_sq.mul_left (E * (A₂ + 2 * B₂ * D) / 2)
  have hconv := (hasm.ae_summable_and_exists_tendsto hβ_sum hξ_sum).2
  filter_upwards [hconv] with ω ⟨v, _, hv⟩
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hv).subset_closedBall 0
  have hV_bdd : ∀ k, V (w k ω) ≤ C := by
    intro k
    have hmem : V (w k ω) ∈ Metric.closedBall (0 : ℝ) C := hC ⟨k, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact (le_abs_self _).trans hmem
  obtain ⟨M, hM⟩ := exists_nat_ge (4 * C + 2 * D + 1)
  refine ⟨M, fun k ↦ ?_⟩
  have hsq : ‖w k ω‖ ^ 2 ≤ 4 * C + 2 * D := by
    linarith [hnorm_sq_le_V (w k ω), hV_bdd k]
  have hlin : ‖w k ω‖ ≤ ‖w k ω‖ ^ 2 + 1 := by
    nlinarith [sq_nonneg (‖w k ω‖ - 1)]
  linarith

/-! ### Step 4: Compactly supported bump localization and stopped descent -/

private lemma exists_localized_smooth_obj {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {F_low : ℝ} (hF3 : ContDiff ℝ 3 F) (hlow : ∀ w, F_low ≤ F w) (M : ℕ) :
    ∃ (Ftilde : EuclideanSpace ℝ (Fin d) → ℝ) (L_M B_M : ℝ),
      HasLipschitzGrad L_M Ftilde (∇ Ftilde) ∧
      (∀ w, 0 ≤ Ftilde w) ∧
      (∀ w, Ftilde w ≤ B_M) ∧
      (∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (M : ℝ),
        ∇ Ftilde w = ∇ F w) := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    { rIn := (M : ℝ) + 1
      rOut := (M : ℝ) + 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let Ftilde : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ χ w * (F w - F_low)
  have hF2 : ContDiff ℝ 2 (fun w ↦ F w - F_low) :=
    (hF3.of_le (by norm_num)).sub contDiff_const
  have hχ2 : ContDiff ℝ 2 (fun w ↦ χ w) := χ.contDiff
  have hFt2 : ContDiff ℝ 2 Ftilde := hχ2.mul hF2
  have hcs : HasCompactSupport Ftilde := χ.hasCompactSupport.mul_right
  have hfd1 : ContDiff ℝ 1 (fderiv ℝ Ftilde) := hFt2.fderiv_right (by norm_num)
  obtain ⟨C, hC⟩ := hfd1.lipschitzWith_of_hasCompactSupport (hcs.fderiv ℝ) one_ne_zero
  obtain ⟨B_M, hB_M⟩ := hcs.exists_bound_of_continuous hFt2.continuous
  refine ⟨Ftilde, (C : ℝ), B_M, ?_, ?_, ?_, ?_⟩
  · refine ⟨C.coe_nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
    · exact ((hFt2.differentiable (by norm_num)) x).hasGradientAt.hasFDerivAt
    · have h1 : ‖fderiv ℝ Ftilde x - fderiv ℝ Ftilde y‖ ≤ (C : ℝ) * ‖x - y‖ := by
        simpa only [dist_eq_norm] using hC.dist_le_mul x y
      have h2 : ‖∇ Ftilde x - ∇ Ftilde y‖ = ‖fderiv ℝ Ftilde x - fderiv ℝ Ftilde y‖ := by
        have hmap :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).norm_map
            (∇ Ftilde x - ∇ Ftilde y)
        rw [map_sub, toDual_gradient, toDual_gradient] at hmap
        exact hmap.symm
      rwa [h2]
  · intro w
    exact mul_nonneg χ.nonneg (sub_nonneg.2 (hlow w))
  · intro w
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB_M w)
  · intro w hw
    have hball_mem : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((M : ℝ) + 1) := by
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hw
      linarith
    have hev : Ftilde =ᶠ[𝓝 w] fun x ↦ F x - F_low := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hball_mem] with x hx
      have hcb : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) χ.rIn :=
        Metric.ball_subset_closedBall hx
      dsimp [Ftilde]
      rw [χ.one_of_mem_closedBall hcb, one_mul]
    have hfd_eq : fderiv ℝ Ftilde w = fderiv ℝ F w := by
      rw [hev.fderiv_eq]
      have hdiff : DifferentiableAt ℝ F w := (hF3.differentiable (by norm_num)) w
      simpa using (hdiff.hasFDerivAt.sub_const F_low).fderiv
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ Ftilde w) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ F w)
    rw [hfd_eq]

private lemma ae_tendsto_zero_of_bounded_radius [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {F_low D ε β α C₁ C₂ A₂ B₂ A₃ B₃ A₄ B₄ : ℝ}
    {m q : ℕ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hres : IsAlphaByzantineResilient ℱ μ F w A G α C₁ C₂)
    (hsmooth : OldSmoothnessAssumption F F_low D ε β)
    (hgrad : OldGradientAssumption ℱ μ F w G A₂ B₂ A₃ B₃ A₄ B₄)
    (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hαβ : α + β < Real.pi / 2)
    (hmq : 2 * q + 2 < m)
    (heta : ∀ k : ℕ, ∀ᵐ ω ∂μ,
      blanchardEta m q *
          Real.sqrt (μ[fun ω' ↦ ‖G k ω' - ∇ F (w k ω')‖ ^ 2 | ℱ k] ω) ≤
        Real.sin α * ‖∇ F (w k ω)‖)
    (hstep_div : ¬ Summable step)
    (hstep_sq : Summable (fun k ↦ (step k) ^ 2))
    (M : ℕ) :
    ∀ᵐ ω ∂μ, (∀ k : ℕ, ‖w k ω‖ ≤ (M : ℝ)) →
      Tendsto (fun k ↦ ‖∇ F (w k ω)‖) atTop (nhds 0) := by
  have hcont_grad : Continuous (∇ F) := continuous_gradient_of_contDiff hsmooth.contDiff_three
  obtain ⟨Ftilde, L_M, B_M, hLM, hFt_nonneg, hFt_le, hgrad_eq⟩ :=
    exists_localized_smooth_obj hsmooth.contDiff_three hsmooth.bddBelow M
  let Ev : ℕ → Set Ω := fun k ↦ {ω | ∀ j ≤ k, ‖w j ω‖ ≤ (M : ℝ)}
  have hEv_meas : ∀ k, MeasurableSet[ℱ k] (Ev k) := by
    intro k
    have hset : Ev k = ⋂ j ∈ Finset.range (k + 1), {ω | ‖w j ω‖ ≤ (M : ℝ)} := by
      ext ω
      simp only [Ev, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
    rw [hset]
    refine MeasurableSet.biInter (Finset.range (k + 1)).countable_toSet fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hsm : StronglyMeasurable[ℱ k] (fun ω ↦ ‖w j ω‖) :=
      ((hproc.adapted_w j).mono (ℱ.mono hjk)).norm
    exact measurableSet_le hsm.measurable measurable_const
  let Atilde : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ↦ (Ev k).indicator (A k)
  let wtilde : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    Nat.rec ((Ev 0).indicator (w 0)) fun k prev ω ↦ prev ω - step k • Atilde k ω
  have hwtilde_eq : ∀ k ω, ω ∈ Ev k → wtilde k ω = w k ω := by
    intro k
    induction k with
    | zero =>
      intro ω hω
      exact Set.indicator_of_mem hω (w 0)
    | succ k ih =>
      intro ω hω
      have hωk : ω ∈ Ev k := fun j hj ↦ hω j (Nat.le_succ_of_le hj)
      change wtilde k ω - step k • Atilde k ω = w (k + 1) ω
      dsimp [Atilde]
      rw [ih ω hωk, Set.indicator_of_mem hωk (A k), hproc.update_eq k ω]
  have hwtilde_aesm : ∀ k, AEStronglyMeasurable (wtilde k) μ := by
    intro k
    induction k with
    | zero =>
      exact (((hproc.adapted_w 0).mono (ℱ.le 0)).aestronglyMeasurable).indicator
        (ℱ.le 0 _ (hEv_meas 0))
    | succ k ih =>
      have hA_aesm : AEStronglyMeasurable (Atilde k) μ :=
        (hproc.integrable_A k).aestronglyMeasurable.indicator (ℱ.le k _ (hEv_meas k))
      exact ih.sub (hA_aesm.const_smul (step k))
  have hFt_int : ∀ k, Integrable (fun ω ↦ Ftilde (wtilde k ω)) μ := by
    intro k
    refine (integrable_const B_M).mono'
      (hLM.continuous.comp_aestronglyMeasurable (hwtilde_aesm k))
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hFt_nonneg _)]
    exact hFt_le _
  let K_const : ℝ := (C₁ + C₂) * (1 + (Real.sin α) ^ 2 / (blanchardEta m q) ^ 2)
  have hK_nonneg : 0 ≤ K_const := by
    have hE : 0 < C₁ + C₂ := add_pos hres.c1_pos hres.c2_pos
    positivity
  have hα_lt : α < Real.pi / 2 := by linarith [hαβ, hsmooth.beta_nonneg]
  have hsin_pos : 0 < 1 - Real.sin α := one_sub_sin_pos hres.alpha_nonneg hα_lt
  have hgrad_sq_int : ∀ k, Integrable (fun ω ↦ ‖∇ F (w k ω)‖ ^ 2) μ :=
    fun k ↦ integrable_norm_grad_sq_of_unbiased hcont_grad hproc hgrad.unbiased k
  have hinner_int : ∀ k, Integrable (fun ω ↦ ⟪∇ F (w k ω), A k ω⟫) μ :=
    fun k ↦ integrable_inner_of_sq_local (integrable_grad_of_unbiased hgrad.unbiased k)
      (hgrad_sq_int k) (hproc.integrable_A k) (hproc.integrable_sq_A k)
  let δ : ℕ → ℝ := fun k ↦ ∫ ω, Ftilde (wtilde k ω) ∂μ
  let gInt : ℕ → ℝ := fun k ↦ ∫ ω, (Ev k).indicator (fun ω' ↦ ‖∇ F (w k ω')‖ ^ 2) ω ∂μ
  let aInt : ℕ → ℝ := fun k ↦ ∫ ω, (Ev k).indicator (fun ω' ↦ ‖A k ω'‖ ^ 2) ω ∂μ
  have hδ_nonneg : ∀ k, 0 ≤ δ k := fun k ↦ integral_nonneg fun ω ↦ hFt_nonneg _
  have hgInt_nonneg : ∀ k, 0 ≤ gInt k :=
    fun k ↦ integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω
  have haInt_nonneg : ∀ k, 0 ≤ aInt k :=
    fun k ↦ integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω
  have haInt_le : ∀ k, aInt k ≤ K_const * gInt k := by
    intro k
    have hE_m0 : MeasurableSet (Ev k) := ℱ.le k _ (hEv_meas k)
    have h1 : aInt k = ∫ ω in Ev k, ‖A k ω‖ ^ 2 ∂μ := integral_indicator hE_m0
    have h2 : gInt k = ∫ ω in Ev k, ‖∇ F (w k ω)‖ ^ 2 ∂μ := integral_indicator hE_m0
    have h3 : (∫ ω in Ev k, ‖A k ω‖ ^ 2 ∂μ) =
        ∫ ω in Ev k, μ[fun ω' ↦ ‖A k ω'‖ ^ 2 | ℱ k] ω ∂μ :=
      (setIntegral_condExp (ℱ.le k) (hproc.integrable_sq_A k) (hEv_meas k)).symm
    have hle := condExp_norm_A_sq_le_mul_grad_sq hcont_grad hres hproc hgrad.unbiased hmq heta k
    have h4 : (∫ ω in Ev k, μ[fun ω' ↦ ‖A k ω'‖ ^ 2 | ℱ k] ω ∂μ) ≤
        ∫ ω in Ev k, K_const * ‖∇ F (w k ω)‖ ^ 2 ∂μ :=
      setIntegral_mono_ae integrable_condExp.integrableOn
        ((hgrad_sq_int k).const_mul K_const).integrableOn hle
    rw [h1, h3, h2, ← integral_const_mul]
    exact h4
  have hdesc : ∀ k,
      δ (k + 1) ≤ δ k - step k * (1 - Real.sin α) * gInt k +
        (L_M / 2) * (step k) ^ 2 * (K_const * gInt k) := by
    intro k
    have hE_m0 : MeasurableSet (Ev k) := ℱ.le k _ (hEv_meas k)
    have hpt : ∀ ω,
        Ftilde (wtilde (k + 1) ω) ≤
          Ftilde (wtilde k ω) -
            step k * (Ev k).indicator (fun ω' ↦ ⟪∇ F (w k ω'), A k ω'⟫) ω +
            (L_M / 2) * (step k) ^ 2 * (Ev k).indicator (fun ω' ↦ ‖A k ω'‖ ^ 2) ω := by
      intro ω
      have h1 := hLM.apply_le_add_inner_add_div_norm_sq (wtilde k ω) (wtilde (k + 1) ω)
      have hsub : wtilde (k + 1) ω - wtilde k ω = -(step k • Atilde k ω) := by
        change (wtilde k ω - step k • Atilde k ω) - wtilde k ω = -(step k • Atilde k ω)
        abel
      have hinn_eq : ⟪∇ Ftilde (wtilde k ω), Atilde k ω⟫ =
          (Ev k).indicator (fun ω' ↦ ⟪∇ F (w k ω'), A k ω'⟫) ω := by
        by_cases hmem : ω ∈ Ev k
        · dsimp [Atilde]
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hwtilde_eq k ω hmem]
          have hw_cb : w k ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (M : ℝ) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact hmem k le_rfl
          rw [hgrad_eq (w k ω) hw_cb]
        · simp [Atilde, hmem]
      have hnorm_eq : ‖Atilde k ω‖ ^ 2 = (Ev k).indicator (fun ω' ↦ ‖A k ω'‖ ^ 2) ω := by
        by_cases hmem : ω ∈ Ev k
        · simp [Atilde, hmem]
        · simp [Atilde, hmem]
      have hstep_inner : ⟪∇ Ftilde (wtilde k ω), wtilde (k + 1) ω - wtilde k ω⟫ =
          -(step k * (Ev k).indicator (fun ω' ↦ ⟪∇ F (w k ω'), A k ω'⟫) ω) := by
        rw [hsub, inner_neg_right, inner_smul_right, hinn_eq]
      have hstep_norm : ‖wtilde (k + 1) ω - wtilde k ω‖ ^ 2 =
          (step k) ^ 2 * (Ev k).indicator (fun ω' ↦ ‖A k ω'‖ ^ 2) ω := by
        rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_eq]
      rw [hstep_inner, hstep_norm] at h1
      linarith
    have hint1 : Integrable (fun ω ↦ (Ev k).indicator (fun ω' ↦ ⟪∇ F (w k ω'), A k ω'⟫) ω) μ :=
      (hinner_int k).indicator hE_m0
    have hint2 : Integrable (fun ω ↦ (Ev k).indicator (fun ω' ↦ ‖A k ω'‖ ^ 2) ω) μ :=
      (hproc.integrable_sq_A k).indicator hE_m0
    have hint_rhs :
        Integrable (fun ω ↦
          Ftilde (wtilde k ω) -
            step k * (Ev k).indicator (fun ω' ↦ ⟪∇ F (w k ω'), A k ω'⟫) ω +
            (L_M / 2) * (step k) ^ 2 * (Ev k).indicator (fun ω' ↦ ‖A k ω'‖ ^ 2) ω) μ :=
      ((hFt_int k).sub (hint1.const_mul _)).add (hint2.const_mul _)
    have hint_mono :
        ∫ ω, Ftilde (wtilde (k + 1) ω) ∂μ ≤
          (∫ ω, Ftilde (wtilde k ω) ∂μ) -
            step k * ∫ ω, (Ev k).indicator (fun ω' ↦ ⟪∇ F (w k ω'), A k ω'⟫) ω ∂μ +
            (L_M / 2) * (step k) ^ 2 *
              ∫ ω, (Ev k).indicator (fun ω' ↦ ‖A k ω'‖ ^ 2) ω ∂μ := by
      calc
        ∫ ω, Ftilde (wtilde (k + 1) ω) ∂μ
            ≤ ∫ ω, (Ftilde (wtilde k ω) -
                step k * (Ev k).indicator (fun ω' ↦ ⟪∇ F (w k ω'), A k ω'⟫) ω +
                (L_M / 2) * (step k) ^ 2 *
                  (Ev k).indicator (fun ω' ↦ ‖A k ω'‖ ^ 2) ω) ∂μ :=
              integral_mono (hFt_int (k + 1)) hint_rhs hpt
        _ = (∫ ω, (Ftilde (wtilde k ω) -
                step k * (Ev k).indicator (fun ω' ↦ ⟪∇ F (w k ω'), A k ω'⟫) ω) ∂μ) +
              ∫ ω, (L_M / 2) * (step k) ^ 2 *
                (Ev k).indicator (fun ω' ↦ ‖A k ω'‖ ^ 2) ω ∂μ :=
              integral_add ((hFt_int k).sub (hint1.const_mul _)) (hint2.const_mul _)
        _ = _ := by
              rw [integral_sub (hFt_int k) (hint1.const_mul _),
                integral_const_mul, integral_const_mul]
    have hinner_ge : (1 - Real.sin α) * gInt k ≤
        ∫ ω, (Ev k).indicator (fun ω' ↦ ⟪∇ F (w k ω'), A k ω'⟫) ω ∂μ := by
      rw [integral_indicator hE_m0,
        ← setIntegral_condExp (ℱ.le k) (hinner_int k) (hEv_meas k)]
      have hpull := condExp_inner_of_stronglyMeasurable_left_local
        (hcont_grad.comp_stronglyMeasurable (hproc.adapted_w k))
        (hgrad_sq_int k) (hproc.integrable_A k) (hproc.integrable_sq_A k)
      have hae : ∀ᵐ ω ∂μ,
          (1 - Real.sin α) * ‖∇ F (w k ω)‖ ^ 2 ≤
            μ[fun ω' ↦ ⟪∇ F (w k ω'), A k ω'⟫ | ℱ k] ω := by
        filter_upwards [hres.inner_condExp_ge k, hpull] with ω h1 h2
        rw [real_inner_comm] at h1
        exact h1.trans_eq h2.symm
      have hset_le : (∫ ω in Ev k, (1 - Real.sin α) * ‖∇ F (w k ω)‖ ^ 2 ∂μ) ≤
          ∫ ω in Ev k, μ[fun ω' ↦ ⟪∇ F (w k ω'), A k ω'⟫ | ℱ k] ω ∂μ :=
        setIntegral_mono_ae ((hgrad_sq_int k).const_mul (1 - Real.sin α)).integrableOn
          integrable_condExp.integrableOn hae
      have hg_eq : (1 - Real.sin α) * gInt k =
          ∫ ω in Ev k, (1 - Real.sin α) * ‖∇ F (w k ω)‖ ^ 2 ∂μ := by
        dsimp [gInt]
        rw [integral_indicator hE_m0, integral_const_mul]
      linarith
    have hquad_le : (L_M / 2) * (step k) ^ 2 * aInt k ≤
        (L_M / 2) * (step k) ^ 2 * (K_const * gInt k) :=
      mul_le_mul_of_nonneg_left (haInt_le k) (by have := hLM.nonneg; positivity)
    have hstep_inner_le :
        step k * ((1 - Real.sin α) * gInt k) ≤
          step k * ∫ ω, (Ev k).indicator (fun ω' ↦ ⟪∇ F (w k ω'), A k ω'⟫) ω ∂μ :=
      mul_le_mul_of_nonneg_left hinner_ge (hproc.step_pos k).le
    dsimp [δ, aInt] at hint_mono hquad_le ⊢
    linarith
  have hstep_zero : Tendsto step atTop (nhds 0) := by
    have h1 : Tendsto (fun k ↦ Real.sqrt ((step k) ^ 2)) atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hstep_sq.tendsto_atTop_zero
    rw [Real.sqrt_zero] at h1
    exact h1.congr fun k ↦ Real.sqrt_sq (hproc.step_pos k).le
  have hev_step : ∀ᶠ k in atTop, L_M * K_const * step k ≤ 1 - Real.sin α ∧ step k ≤ 1 := by
    have h1 : ∀ᶠ k in atTop, L_M * K_const * step k < 1 - Real.sin α := by
      have ht : Tendsto (fun k ↦ L_M * K_const * step k) atTop (nhds 0) := by
        simpa [mul_zero] using hstep_zero.const_mul (L_M * K_const)
      exact ht.eventually (eventually_lt_nhds hsin_pos)
    have h2 : ∀ᶠ k in atTop, step k < 1 :=
      hstep_zero.eventually (eventually_lt_nhds zero_lt_one)
    filter_upwards [h1, h2] with k hk1 hk2
    exact ⟨hk1.le, hk2.le⟩
  rw [eventually_atTop] at hev_step
  rcases hev_step with ⟨K₀, hK₀⟩
  have hrec : ∀ k : ℕ,
      (1 - Real.sin α) / 2 * (step (k + K₀) * gInt (k + K₀)) ≤
        δ (k + K₀) - δ (k + 1 + K₀) := by
    intro k
    have hd := hdesc (k + K₀)
    have hLK : L_M * K_const * step (k + K₀) ≤ 1 - Real.sin α :=
      (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).1
    have hmul : step (k + K₀) * (L_M * K_const * step (k + K₀)) ≤
        step (k + K₀) * (1 - Real.sin α) :=
      mul_le_mul_of_nonneg_left hLK (hproc.step_pos (k + K₀)).le
    have hcoeff :
        (1 - Real.sin α) / 2 * step (k + K₀) ≤
          step (k + K₀) * (1 - Real.sin α) - (L_M / 2) * (step (k + K₀)) ^ 2 * K_const := by
      linarith
    have hterm :
        (1 - Real.sin α) / 2 * (step (k + K₀) * gInt (k + K₀)) ≤
          (step (k + K₀) * (1 - Real.sin α) - (L_M / 2) * (step (k + K₀)) ^ 2 * K_const) *
            gInt (k + K₀) := by
      calc
        (1 - Real.sin α) / 2 * (step (k + K₀) * gInt (k + K₀))
            = ((1 - Real.sin α) / 2 * step (k + K₀)) * gInt (k + K₀) := by ring
        _ ≤ (step (k + K₀) * (1 - Real.sin α) - (L_M / 2) * (step (k + K₀)) ^ 2 * K_const) *
              gInt (k + K₀) :=
          mul_le_mul_of_nonneg_right hcoeff (hgInt_nonneg _)
    have hadd : k + K₀ + 1 = k + 1 + K₀ := by omega
    rw [← hadd]
    linarith
  have hsum_grad_int : Summable (fun k ↦ step k * gInt k) := by
    have hsum_bdd : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, ((1 - Real.sin α) / 2 * (step (k + K₀) * gInt (k + K₀))) ≤
          δ K₀ := by
      intro N
      have h1 :
          ∑ k ∈ Finset.range N, ((1 - Real.sin α) / 2 * (step (k + K₀) * gInt (k + K₀))) ≤
            ∑ k ∈ Finset.range N, (δ (k + K₀) - δ (k + 1 + K₀)) :=
        Finset.sum_le_sum fun k _ ↦ hrec k
      rw [Finset.sum_range_sub' (fun k ↦ δ (k + K₀)) N, zero_add] at h1
      linarith [hδ_nonneg (N + K₀)]
    have hscaled : Summable (fun k ↦ (1 - Real.sin α) / 2 * (step (k + K₀) * gInt (k + K₀))) :=
      summable_of_sum_range_le
        (fun k ↦ mul_nonneg (half_pos hsin_pos).le
          (mul_nonneg (hproc.step_pos _).le (hgInt_nonneg _)))
        hsum_bdd
    have hshift : Summable (fun k ↦ step (k + K₀) * gInt (k + K₀)) := by
      refine (hscaled.mul_left (((1 - Real.sin α) / 2)⁻¹)).congr fun k ↦ ?_
      rw [← mul_assoc, inv_mul_cancel₀ (half_pos hsin_pos).ne', one_mul]
    exact (summable_nat_add_iff K₀).1 hshift
  have hsum_A_int : Summable (fun k ↦ step k * aInt k) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (hproc.step_pos k).le (haInt_nonneg k))
      (fun k ↦ ?_)
      (hsum_grad_int.mul_left K_const)
    have h1 := mul_le_mul_of_nonneg_left (haInt_le k) (hproc.step_pos k).le
    linarith
  have hsum_Asq_int : Summable (fun k ↦ (step k) ^ 2 * aInt k) := by
    refine (summable_nat_add_iff K₀).1 ?_
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (sq_nonneg _) (haInt_nonneg _))
      (fun k ↦ ?_)
      ((summable_nat_add_iff K₀).2 hsum_A_int)
    have hle1 : step (k + K₀) ≤ 1 := (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).2
    have hsq_le : (step (k + K₀)) ^ 2 ≤ step (k + K₀) := by
      nlinarith [hproc.step_pos (k + K₀)]
    exact mul_le_mul_of_nonneg_right hsq_le (haInt_nonneg _)
  have hae_grad :
      ∀ᵐ ω ∂μ, Summable (fun k ↦ step k * (Ev k).indicator (fun ω' ↦ ‖∇ F (w k ω')‖ ^ 2) ω) := by
    refine ae_summable_of_nonneg_of_summable_integral
      (fun k ↦ ((hgrad_sq_int k).indicator (ℱ.le k _ (hEv_meas k))).const_mul (step k))
      (fun k ↦ Eventually.of_forall fun ω ↦
        mul_nonneg (hproc.step_pos k).le (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω))
      ?_
    simpa only [integral_const_mul] using hsum_grad_int
  have hae_A :
      ∀ᵐ ω ∂μ, Summable (fun k ↦ step k * (Ev k).indicator (fun ω' ↦ ‖A k ω'‖ ^ 2) ω) := by
    refine ae_summable_of_nonneg_of_summable_integral
      (fun k ↦ ((hproc.integrable_sq_A k).indicator (ℱ.le k _ (hEv_meas k))).const_mul (step k))
      (fun k ↦ Eventually.of_forall fun ω ↦
        mul_nonneg (hproc.step_pos k).le (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω))
      ?_
    simpa only [integral_const_mul] using hsum_A_int
  have hae_Asq :
      ∀ᵐ ω ∂μ, Summable (fun k ↦ (step k) ^ 2 * (Ev k).indicator (fun ω' ↦ ‖A k ω'‖ ^ 2) ω) := by
    refine ae_summable_of_nonneg_of_summable_integral
      (fun k ↦ ((hproc.integrable_sq_A k).indicator (ℱ.le k _ (hEv_meas k))).const_mul
        ((step k) ^ 2))
      (fun k ↦ Eventually.of_forall fun ω ↦
        mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω))
      ?_
    simpa only [integral_const_mul] using hsum_Asq_int
  filter_upwards [hae_grad, hae_A, hae_Asq] with ω hω_grad hω_A hω_Asq hM_bdd
  have hmem_all : ∀ k, ω ∈ Ev k := fun k j _ ↦ hM_bdd j
  have hsum_g : Summable (fun k ↦ step k * ‖∇ F (w k ω)‖ ^ 2) :=
    hω_grad.congr fun k ↦ by simp [hmem_all k]
  have hsum_a : Summable (fun k ↦ step k * ‖A k ω‖ ^ 2) :=
    hω_A.congr fun k ↦ by simp [hmem_all k]
  have hsum_asq : Summable (fun k ↦ (step k) ^ 2 * ‖A k ω‖ ^ 2) :=
    hω_Asq.congr fun k ↦ by simp [hmem_all k]
  let y : ℕ → ℝ := fun k ↦ ‖∇ F (w k ω)‖ ^ 2
  have hdiff_le : ∀ k : ℕ,
      |y (k + 1) - y k| ≤
        L_M * (step k * ‖∇ F (w k ω)‖ ^ 2) +
          L_M * (step k * ‖A k ω‖ ^ 2) +
          L_M ^ 2 * ((step k) ^ 2 * ‖A k ω‖ ^ 2) := by
    intro k
    let u := ∇ F (w k ω)
    let v := ∇ F (w (k + 1) ω)
    let Δ := L_M * step k * ‖A k ω‖
    have hL_nonneg : 0 ≤ L_M := hLM.nonneg
    have hstep_pos : 0 < step k := hproc.step_pos k
    have hlip : ‖v - u‖ ≤ Δ := by
      have hcb_k : w k ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (M : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hM_bdd k
      have hcb_succ : w (k + 1) ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (M : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hM_bdd (k + 1)
      have h1 := hLM.lipschitz (w (k + 1) ω) (w k ω)
      rw [hgrad_eq _ hcb_succ, hgrad_eq _ hcb_k] at h1
      have h2 : ‖w (k + 1) ω - w k ω‖ = step k * ‖A k ω‖ := by
        rw [hproc.sub_iterate_eq k ω, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hstep_pos]
      rw [h2] at h1
      dsimp [v, u, Δ]
      linarith
    have hnorm_v_le : ‖v‖ ≤ ‖u‖ + ‖v - u‖ := norm_le_insert' v u
    have hnorm_u_le : ‖u‖ ≤ ‖v‖ + ‖v - u‖ := by
      simpa only [norm_sub_rev] using norm_le_insert' u v
    have habs_diff : |‖v‖ - ‖u‖| ≤ Δ := abs_le.2 ⟨by linarith, by linarith⟩
    have hsum_le : |‖v‖ + ‖u‖| ≤ 2 * ‖u‖ + Δ := by
      rw [abs_of_nonneg (add_nonneg (norm_nonneg v) (norm_nonneg u))]
      linarith
    have habs_le : |y (k + 1) - y k| ≤ 2 * ‖u‖ * Δ + Δ ^ 2 := by
      have hfac : y (k + 1) - y k = (‖v‖ - ‖u‖) * (‖v‖ + ‖u‖) := by
        dsimp [y, u, v]
        ring
      rw [hfac, abs_mul]
      calc
        |‖v‖ - ‖u‖| * |‖v‖ + ‖u‖|
            ≤ Δ * (2 * ‖u‖ + Δ) :=
          mul_le_mul habs_diff hsum_le (abs_nonneg _) (by positivity)
        _ = 2 * ‖u‖ * Δ + Δ ^ 2 := by ring
    have hamgm : 2 * ‖u‖ * Δ ≤ L_M * (step k * ‖u‖ ^ 2) + L_M * (step k * ‖A k ω‖ ^ 2) := by
      have hsq : 0 ≤ (‖u‖ - ‖A k ω‖) ^ 2 := sq_nonneg _
      have hmul : 0 ≤ L_M * step k := mul_nonneg hL_nonneg hstep_pos.le
      dsimp [Δ]
      nlinarith
    have hΔ_sq : Δ ^ 2 = L_M ^ 2 * ((step k) ^ 2 * ‖A k ω‖ ^ 2) := by
      dsimp [Δ]
      ring
    linarith
  have hsum_major :
      Summable (fun k ↦
        L_M * (step k * ‖∇ F (w k ω)‖ ^ 2) +
          L_M * (step k * ‖A k ω‖ ^ 2) +
          L_M ^ 2 * ((step k) ^ 2 * ‖A k ω‖ ^ 2)) :=
    ((hsum_g.mul_left L_M).add (hsum_a.mul_left L_M)).add (hsum_asq.mul_left (L_M ^ 2))
  have hsum_diff : Summable (fun k ↦ |y (k + 1) - y k|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hdiff_le hsum_major
  have hy_zero : Tendsto y atTop (nhds 0) :=
    tendsto_zero_of_summable_abs_sub_of_not_summable
      (fun _ ↦ sq_nonneg _) hproc.step_pos hstep_div hsum_g hsum_diff
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (y k)) atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hy_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

end Helpers

/-! ### Main theorems -/

section MainTheorems

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {d : ℕ}

/-- **Theorem 2.6** (`\label{thm_old_convergence}`): under Assumption 2.2
(`IsAlphaByzantineResilient`), Assumption 2.4 (`OldSmoothnessAssumption`, $C^3$ regularity,
lower boundedness, and eventual convexity with horizon $D$ and angle $\beta$), Assumption 2.5
(`OldGradientAssumption`), $\alpha + \beta < \pi / 2$, $m > 2q + 2$, the variance condition
$\eta(m, q)\sqrt{\mathbb{E}_k[\|G(w_k) - \nabla F(w_k)\|^2]} \le \sin(\alpha)\|\nabla F(w_k)\|$,
the Blanchard et al. cone-angle condition
$\cos(\alpha)\|\mathbb{E}_k[A_k]\|\|\nabla F(w_k)\| \le \langle \mathbb{E}_k[A_k],
\nabla F(w_k) \rangle$, and Robbins–Monro step sizes $\sum \alpha_k = \infty$,
$\sum \alpha_k^2 < \infty$, the gradient norm converges to zero almost surely:
$\lim_{k \to \infty} \|\nabla F(w_k)\| = 0$ almost everywhere. -/
theorem thm_old_convergence [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {F_low D ε β α C₁ C₂ A₂ B₂ A₃ B₃ A₄ B₄ : ℝ}
    {m q : ℕ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hres : IsAlphaByzantineResilient ℱ μ F w A G α C₁ C₂)
    (hsmooth : OldSmoothnessAssumption F F_low D ε β)
    (hgrad : OldGradientAssumption ℱ μ F w G A₂ B₂ A₃ B₃ A₄ B₄)
    (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hαβ : α + β < Real.pi / 2)
    (hmq : 2 * q + 2 < m)
    (heta : ∀ k : ℕ, ∀ᵐ ω ∂μ,
      blanchardEta m q *
          Real.sqrt (μ[fun ω' ↦ ‖G k ω' - ∇ F (w k ω')‖ ^ 2 | ℱ k] ω) ≤
        Real.sin α * ‖∇ F (w k ω)‖)
    (hangle : ∀ k : ℕ, ∀ᵐ ω ∂μ,
      Real.cos α * (‖μ[A k | ℱ k] ω‖ * ‖∇ F (w k ω)‖) ≤
        ⟪μ[A k | ℱ k] ω, ∇ F (w k ω)⟫)
    (hstep_div : ¬ Summable step)
    (hstep_sq : Summable (fun k ↦ (step k) ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖∇ F (w k ω)‖) atTop (nhds 0) := by
  have hae_bdd := ae_exists_norm_le_of_old_hypotheses hres hsmooth hgrad hproc hαβ hangle hstep_sq
  have hae_all : ∀ᵐ ω ∂μ, ∀ M : ℕ, (∀ k : ℕ, ‖w k ω‖ ≤ (M : ℝ)) →
      Tendsto (fun k ↦ ‖∇ F (w k ω)‖) atTop (nhds 0) :=
    ae_all_iff.2 fun M ↦
      ae_tendsto_zero_of_bounded_radius hres hsmooth hgrad hproc hαβ hmq heta hstep_div hstep_sq M
  filter_upwards [hae_bdd, hae_all] with ω ⟨M, hM⟩ hall
  exact hall M hM

/-- Corollary of **Theorem 2.6** (`\label{thm_old_convergence}`) replacing the cone-angle condition
with Blanchard et al.'s ball resilience condition
$\|\mathbb{E}_k[A_k] - \nabla F(w_k)\| \le \sin(\alpha)\|\nabla F(w_k)\|$ almost everywhere. -/
theorem thm_old_convergence_of_ball [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {F_low D ε β α C₁ C₂ A₂ B₂ A₃ B₃ A₄ B₄ : ℝ}
    {m q : ℕ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hres : IsAlphaByzantineResilient ℱ μ F w A G α C₁ C₂)
    (hsmooth : OldSmoothnessAssumption F F_low D ε β)
    (hgrad : OldGradientAssumption ℱ μ F w G A₂ B₂ A₃ B₃ A₄ B₄)
    (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hαβ : α + β < Real.pi / 2)
    (hmq : 2 * q + 2 < m)
    (heta : ∀ k : ℕ, ∀ᵐ ω ∂μ,
      blanchardEta m q *
          Real.sqrt (μ[fun ω' ↦ ‖G k ω' - ∇ F (w k ω')‖ ^ 2 | ℱ k] ω) ≤
        Real.sin α * ‖∇ F (w k ω)‖)
    (hball : ∀ k : ℕ, ∀ᵐ ω ∂μ,
      ‖μ[A k | ℱ k] ω - ∇ F (w k ω)‖ ≤ Real.sin α * ‖∇ F (w k ω)‖)
    (hstep_div : ¬ Summable step)
    (hstep_sq : Summable (fun k ↦ (step k) ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖∇ F (w k ω)‖) atTop (nhds 0) :=
  thm_old_convergence hres hsmooth hgrad hproc hαβ hmq heta
    (fun k ↦ (hball k).mono fun _ hω ↦ (inner_and_angle_of_norm_sub_le_sin_mul hω).2)
    hstep_div hstep_sq

end MainTheorems

end Papers.arxiv_2208_11879
