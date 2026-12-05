module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sundar Ganesh, Fabio Nobile,
   "Gradient-based optimisation of the conditional-value-at-risk using the multi-level Monte
   Carlo method", arXiv:2210.03485, https://arxiv.org/abs/2210.03485, DOI:
   https://doi.org/10.1016/j.jcp.2023.112523. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BeiserGradient
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2210_03485.ProblemFormulation

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Alternating Minimization–Gradient Descent Convergence Analysis (`arXiv:2210.03485`)

Formalization of Section 3 (`sections/convergence_analysis.tex`,
Algorithm 1, Assumptions 2 and 3, Lemma 3.1, Theorem 3.1, and
Remark 1) of Sundar Ganesh and Fabio Nobile (`arXiv:2210.03485v4`, *J. Comput. Phys.* 495, 112523,
2023).

## Main declarations & source correspondence

From `sections/convergence_analysis.tex`
(`\label{sec:conv_novel_alg}`, `\label{sec:exp_conv}`):

* `\label{eq:step_theta}`, `\label{eq:step_z}`, line 16, `\label{alg:opti_mlmc_demo}`:
  `IsAMGDMinimizer`, `isAMGDMinimizer_surrogateObjective_iff`, `amgdStepZ`, `amgdResidual`,
  `amgdStopping_iff`, `deriv_eq_zero_of_isMinOn_interior`.
* Line 47, `\label{assume:strong_convexity}`, `\label{assume:lipschitz_grad}`, `\label{lemma:21}`,
  `\label{eq:lemma_21_corollary}`: `strongConvexOn_iff_tangent_lower_bound`,
  `strongConvexOn_iff_grad_monotonicity`, `assumption_strong_convexity_equiv`,
  `existsUnique_minimizer_of_strongConvexOn`, `lemma_21`, `amgdLtilde`, `one_le_amgdLtilde`,
  `amgdLtilde_lt_two_of_pos`, `norm_grad_le_amgdLtilde`.
* `\label{thm:approx_convergence}`, `\label{eq:gradient_error_bound_assumption}`,
  `\label{eq:z_contraction_approx}`, `\label{eq:sum_terms_bound_expecc}`, `\label{eq:t3_new_bound}`,
  lines 131–145, Remark 1 (lines 147–150): `amgdC1`, `amgdC2`, `amgdXi`, `amgdC1_gt_amgdC2_iff`,
  `amgd_contraction_regime_bounds`, `linfSqOn`, `sq_apply_le_linfSqOn`, `amgdGradCondMSE`,
  `amgdGradCondMSE_ae_eq_add_sum`, `condExp_pointwise_grad_err_le_amgdGradCondMSE`,
  `thm_approx_convergence_one_step`, `thm_approx_convergence_interior`,
  `thm_approx_convergence_iterated`.

## Formalization notes

In `sections/convergence_analysis.tex` (`arXiv:2210.03485v4`),
Theorem 3.1 (lines 76–89) omits an upper bound on `η > 0`, line 140
writes `C₁ = α μ - η L̃² + η L̃` (matching lines 133–136 requires `C₁ = α μ - η L̃² - η L̃`), and
line 146 deduces `C₁ > C₂` from `η < √(1 + α μ / L̃²) - 1`. Here `amgdC1` uses `α μ - η L̃² - η L̃`
and contraction is proved under `(η² + 2 η) L̃² + 2 η L̃ < α μ` (sharpness counterexamples and
Remark 2 strong-convexity regimes are formalized in `StrongConvexityRegimes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2210_03485

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace

private lemma prodLp2_ext {d : ℕ} {x y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin d))).injective (Prod.ext h1 h2)

/-! ### 1. AMGD step operators, stopping rule, and interior stationarity -/

section AlgorithmPrimitives
variable {d : ℕ}

/-- Design gradient-descent update `z - α • gZHat` on `EuclideanSpace ℝ (Fin d)`. -/
def amgdStepZ (α : ℝ) (z gZHat : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  z - α • gZHat
lemma amgdStepZ_def (α : ℝ) : amgdStepZ (d := d) α = fun z gZHat ↦ z - α • gZHat := by rfl
@[simp, grind =] lemma amgdStepZ_apply (α : ℝ) (z gZHat : EuclideanSpace ℝ (Fin d)) :
    amgdStepZ α z gZHat = z - α • gZHat := by rfl

/-- First-block minimization predicate `θ ∈ Θ ∧ IsMinOn JHat Θ θ` on `Θ : Set ℝ`. -/
def IsAMGDMinimizer (Θ : Set ℝ) (JHat : ℝ → ℝ) (θ : ℝ) : Prop := θ ∈ Θ ∧ IsMinOn JHat Θ θ
lemma isAMGDMinimizer_def (Θ : Set ℝ) (JHat : ℝ → ℝ) :
    IsAMGDMinimizer Θ JHat = fun θ ↦ θ ∈ Θ ∧ IsMinOn JHat Θ θ := by rfl
@[simp, grind =] lemma isAMGDMinimizer_iff {Θ : Set ℝ} {JHat : ℝ → ℝ} {θ : ℝ} :
    IsAMGDMinimizer Θ JHat θ ↔ θ ∈ Θ ∧ IsMinOn JHat Θ θ := by rfl

/-- For fixed `z`, minimizing `surrogateObjective κ zRef PhiHat · z` on `Θ` is equivalent to
minimizing `PhiHat · z` on `Θ`. -/
theorem isAMGDMinimizer_surrogateObjective_iff {Θ : Set ℝ} {κ : ℝ}
    {zRef z : EuclideanSpace ℝ (Fin d)} {PhiHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ} :
    IsAMGDMinimizer Θ (fun θ' ↦ surrogateObjective κ zRef PhiHat θ' z) θ ↔
      IsAMGDMinimizer Θ (fun θ' ↦ PhiHat θ' z) θ := by
  simp only [isAMGDMinimizer_iff, isMinOn_iff, surrogateObjective_apply, add_le_add_iff_right]

/-- Relative squared-gradient residual `‖gradHatJ‖ ^ 2 / ‖gradHat0‖ ^ 2` on
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`. -/
def amgdResidual (gradHat0 gradHatJ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) : ℝ :=
  ‖gradHatJ‖ ^ 2 / ‖gradHat0‖ ^ 2
lemma amgdResidual_def (gradHat0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    amgdResidual gradHat0 = fun gradHatJ ↦ ‖gradHatJ‖ ^ 2 / ‖gradHat0‖ ^ 2 := by rfl
@[simp, grind =] lemma amgdResidual_apply
    (gradHat0 gradHatJ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    amgdResidual gradHat0 gradHatJ = ‖gradHatJ‖ ^ 2 / ‖gradHat0‖ ^ 2 := by rfl

/-- For `gradHat0 ≠ 0`, `amgdResidual gradHat0 gradHatJ ≤ ε` iff
`‖gradHatJ‖ ^ 2 ≤ ε * ‖gradHat0‖ ^ 2`. -/
theorem amgdStopping_iff {gradHat0 gradHatJ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))}
    (h0 : gradHat0 ≠ 0) (ε : ℝ) :
    amgdResidual gradHat0 gradHatJ ≤ ε ↔ ‖gradHatJ‖ ^ 2 ≤ ε * ‖gradHat0‖ ^ 2 := by
  rw [amgdResidual_apply, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr h0))]

/-- Interior Fermat stationarity on `Θ : Set ℝ`: if `θ ∈ interior Θ` minimizes `JHat` on `Θ` and
`HasDerivAt JHat g θ`, then `g = 0`. -/
theorem deriv_eq_zero_of_isMinOn_interior {Θ : Set ℝ} {JHat : ℝ → ℝ} {θ g : ℝ}
    (hθ : θ ∈ interior Θ) (hmin : IsMinOn JHat Θ θ) (hd : HasDerivAt JHat g θ) : g = 0 :=
  (hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hθ)).hasDerivAt_eq_zero hd

end AlgorithmPrimitives

/-! ### 2. Strong convexity characterizations, unique minimizer, and gradient bounds -/

section StrongConvexFoundations

/-- Auxiliary step-amplification factor `1 + √(1 - α * μ)` in AMGD convergence analysis. -/
def amgdLtilde (α μ : ℝ) : ℝ := 1 + Real.sqrt (1 - α * μ)
lemma amgdLtilde_def (α μ : ℝ) : amgdLtilde α μ = 1 + Real.sqrt (1 - α * μ) := by rfl
@[simp, grind =] lemma amgdLtilde_zero_left (μ : ℝ) : amgdLtilde 0 μ = 2 := by
  norm_num [amgdLtilde_def]
@[simp, grind =] lemma amgdLtilde_zero_right (α : ℝ) : amgdLtilde α 0 = 2 := by
  norm_num [amgdLtilde_def]

/-- Lower bound `1 ≤ amgdLtilde α μ`. -/
theorem one_le_amgdLtilde (α μ : ℝ) : 1 ≤ amgdLtilde α μ := by
  rw [amgdLtilde_def]; linarith [Real.sqrt_nonneg (1 - α * μ)]

/-- Strict upper bound `amgdLtilde α μ < 2` whenever `0 < α` and `0 < μ`. -/
theorem amgdLtilde_lt_two_of_pos {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) : amgdLtilde α μ < 2 := by
  rw [amgdLtilde_def]; linarith [(Real.sqrt_lt' zero_lt_one).2 (by nlinarith : 1 - α * μ < 1 ^ 2)]

section ProductStrongConvex
variable {d : ℕ} {μ L α : ℝ} {J : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ}
  {g : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))}

/-- First-order tangent paraboloid characterization of `StrongConvexOn Set.univ μ J`. -/
theorem strongConvexOn_iff_tangent_lower_bound (hd : ∀ w, HasFDerivAt J (innerSL ℝ (g w)) w) :
    StrongConvexOn Set.univ μ J ↔
      ∀ wa wb, J wa + ⟪wb - wa, g wa⟫_ℝ + μ / 2 * ‖wb - wa‖ ^ 2 ≤ J wb := by
  rw [Optimization.strongConvexOn_univ_iff_add_inner_add_half_le hd]
  exact ⟨fun h wa wb ↦ by simpa only [real_inner_comm] using h wa wb,
    fun h wa wb ↦ by simpa only [real_inner_comm] using h wa wb⟩

/-- Gradient monotonicity characterization of `StrongConvexOn Set.univ μ J` for continuous `g`. -/
theorem strongConvexOn_iff_grad_monotonicity (hd : ∀ w, HasFDerivAt J (innerSL ℝ (g w)) w)
    (hg : Continuous g) :
    StrongConvexOn Set.univ μ J ↔ ∀ wa wb, μ * ‖wb - wa‖ ^ 2 ≤ ⟪g wb - g wa, wb - wa⟫_ℝ :=
  Optimization.strongConvexOn_univ_iff_mul_norm_sq_le_inner hd hg

/-- Equivalence of tangent-paraboloid and gradient-monotonicity `μ`-strong convexity. -/
theorem assumption_strong_convexity_equiv (hd : ∀ w, HasFDerivAt J (innerSL ℝ (g w)) w)
    (hg : Continuous g) :
    (∀ wa wb, J wa + ⟪wb - wa, g wa⟫_ℝ + μ / 2 * ‖wb - wa‖ ^ 2 ≤ J wb) ↔
      (∀ wa wb, μ * ‖wb - wa‖ ^ 2 ≤ ⟪g wb - g wa, wb - wa⟫_ℝ) :=
  (strongConvexOn_iff_tangent_lower_bound hd).symm.trans
    (strongConvexOn_iff_grad_monotonicity hd hg)

/-- Every differentiable `μ`-strongly convex objective (`0 < μ`) admits a unique global minimizer
`wStar` on `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))` with vanishing block gradients. -/
theorem existsUnique_minimizer_of_strongConvexOn (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ J)
    (hd : ∀ w, HasFDerivAt J (innerSL ℝ (g w)) w) :
    ∃! wStar : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)),
      IsMinOn J Set.univ wStar ∧ (g wStar).fst = 0 ∧ (g wStar).snd = 0 := by
  obtain ⟨wStar, ⟨hmin, hg0⟩, huniq⟩ :=
    Optimization.existsUnique_isMinOn_and_grad_eq_zero_of_strongConvexOn hμ hf hd
  exact ⟨wStar, ⟨hmin, by simp [hg0], by simp [hg0]⟩, fun w hw ↦
    huniq w ⟨hw.1, prodLp2_ext hw.2.1 hw.2.2⟩⟩

/-- Step-weighted gradient inner-product lower bound for `0 < L`, `α ≤ 1 / L`, and global minimizer
`wStar`. -/
theorem lemma_21 {wStar : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))}
    (hf : StrongConvexOn Set.univ μ J) (hsmooth : TauCeti.HasLipschitzGrad L J g) (hL : 0 < L)
    (hα : α ≤ 1 / L) (hmin : IsMinOn J Set.univ wStar)
    (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    μ / 2 * ‖w - wStar‖ ^ 2 + α / 2 * ‖g w‖ ^ 2 ≤ ⟪g w, w - wStar⟫_ℝ :=
  Optimization.beiser_grad_inner_lower_bound hf hsmooth hL hα hmin w

/-- Step-rescaled gradient norm bound `α * ‖g w‖ ≤ amgdLtilde α μ * ‖w - wStar‖`. -/
theorem norm_grad_le_amgdLtilde {wStar : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))}
    (hf : StrongConvexOn Set.univ μ J) (hsmooth : TauCeti.HasLipschitzGrad L J g)
    (hL : 0 < L) (hα0 : 0 ≤ α) (hα : α ≤ 1 / L) (hαμ : α * μ ≤ 1)
    (hmin : IsMinOn J Set.univ wStar) (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    α * ‖g w‖ ≤ amgdLtilde α μ * ‖w - wStar‖ := by
  rw [amgdLtilde_def]; exact Optimization.mul_norm_grad_le_tildeL hf hsmooth hL hα0 hα hαμ hmin w

end ProductStrongConvex
end StrongConvexFoundations

/-! ### 3. AMGD contraction constants and regime characterization -/

section ContractionConstants

/-- First-block Lyapunov weight `C₁ = α * μ - η * (amgdLtilde α μ) ^ 2 - η * amgdLtilde α μ`. -/
def amgdC1 (α μ η : ℝ) : ℝ := α * μ - η * (amgdLtilde α μ) ^ 2 - η * amgdLtilde α μ
lemma amgdC1_def (α μ η : ℝ) :
    amgdC1 α μ η = α * μ - η * (amgdLtilde α μ) ^ 2 - η * amgdLtilde α μ := by rfl
@[simp, grind =] lemma amgdC1_zero_eta (α μ : ℝ) : amgdC1 α μ 0 = α * μ := by simp [amgdC1_def]

/-- Lagged coupling weight `C₂ = (η ^ 2 + η) * (amgdLtilde α μ) ^ 2 + η * amgdLtilde α μ`. -/
def amgdC2 (α μ η : ℝ) : ℝ := (η ^ 2 + η) * (amgdLtilde α μ) ^ 2 + η * amgdLtilde α μ
lemma amgdC2_def (α μ η : ℝ) :
    amgdC2 α μ η = (η ^ 2 + η) * (amgdLtilde α μ) ^ 2 + η * amgdLtilde α μ := by rfl
@[simp, grind =] lemma amgdC2_zero_eta (α μ : ℝ) : amgdC2 α μ 0 = 0 := by simp [amgdC2_def]

/-- One-step AMGD Lyapunov contraction factor `max (1 - C₁ + C₂) (C₂ / C₁)`. -/
def amgdXi (α μ η : ℝ) : ℝ :=
  max (1 - amgdC1 α μ η + amgdC2 α μ η) (amgdC2 α μ η / amgdC1 α μ η)
lemma amgdXi_def (α μ η : ℝ) :
    amgdXi α μ η = max (1 - amgdC1 α μ η + amgdC2 α μ η) (amgdC2 α μ η / amgdC1 α μ η) := by rfl
@[simp, grind =] lemma amgdXi_zero_eta (α μ : ℝ) : amgdXi α μ 0 = max (1 - α * μ) 0 := by
  simp [amgdXi_def]

/-- Exact equivalence `C₂ < C₁ ↔ (η ^ 2 + 2 * η) * (amgdLtilde α μ) ^ 2 + 2 * η * amgdLtilde α μ <
α * μ`. -/
theorem amgdC1_gt_amgdC2_iff (α μ η : ℝ) :
    amgdC2 α μ η < amgdC1 α μ η ↔
      (η ^ 2 + 2 * η) * (amgdLtilde α μ) ^ 2 + 2 * η * amgdLtilde α μ < α * μ := by
  rw [amgdC1_def, amgdC2_def]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Contraction regime bounds: whenever `α * μ ≤ 1`, `0 < η`, and
`(η ^ 2 + 2 * η) * (amgdLtilde α μ) ^ 2 + 2 * η * amgdLtilde α μ < α * μ`, one has
`0 < amgdC1 α μ η < 1`, `0 < amgdC2 α μ η`, and `0 < amgdXi α μ η < 1`. -/
theorem amgd_contraction_regime_bounds {α μ η : ℝ} (hαμ : α * μ ≤ 1) (hη : 0 < η)
    (hcond : (η ^ 2 + 2 * η) * (amgdLtilde α μ) ^ 2 + 2 * η * amgdLtilde α μ < α * μ) :
    0 < amgdC1 α μ η ∧ 0 < amgdC2 α μ η ∧ amgdC1 α μ η < 1 ∧
      0 < amgdXi α μ η ∧ amgdXi α μ η < 1 := by
  have hLt_pos : 0 < amgdLtilde α μ := zero_lt_one.trans_le (one_le_amgdLtilde α μ)
  have hC2_pos : 0 < amgdC2 α μ η := by
    rw [amgdC2_def]
    linarith [show 0 ≤ (η ^ 2 + η) * (amgdLtilde α μ) ^ 2 by positivity, mul_pos hη hLt_pos]
  have hlt : amgdC2 α μ η < amgdC1 α μ η := (amgdC1_gt_amgdC2_iff α μ η).2 hcond
  have hC1_pos : 0 < amgdC1 α μ η := hC2_pos.trans hlt
  have hC1_lt_one : amgdC1 α μ η < 1 := by
    rw [amgdC1_def]
    linarith [show 0 ≤ η * (amgdLtilde α μ) ^ 2 by positivity, mul_pos hη hLt_pos]
  refine ⟨hC1_pos, hC2_pos, hC1_lt_one, ?_, ?_⟩
  · rw [amgdXi_def]; exact lt_max_of_lt_right (div_pos hC2_pos hC1_pos)
  · rw [amgdXi_def]; exact max_lt (by linarith) ((div_lt_one hC1_pos).2 hlt)

end ContractionConstants

/-! ### 4. Conditional `L^∞(Θ)` MSE and `T̂₁`, `T̂₂`, `T̂₃` exponential AMGD convergence -/

section TermBounds
variable {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup F]

private lemma integral_norm_mul_norm_le {X Y : Ω → F} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ∫ ω, ‖X ω‖ * ‖Y ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖Y ω‖ ^ 2 ∂P) := by
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hpq : Real.HolderConjugate 2 2 := ⟨by norm_num, zero_lt_two, zero_lt_two⟩
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using
    integral_mul_norm_le_Lp_mul_Lq hpq (h2.symm ▸ hX) (h2.symm ▸ hY)

private lemma amgd_T1_integral_bound {gHat gw : Ω → F} (α : ℝ) {η E_p : ℝ} (hη : 0 ≤ η)
    (hgHat : MemLp gHat 2 P) (hgw : MemLp gw 2 P)
    (h_err_le : Real.sqrt (∫ ω, ‖gHat ω - gw ω‖ ^ 2 ∂P) ≤ η * E_p) :
    α ^ 2 * ∫ ω, ‖gHat ω‖ ^ 2 ∂P ≤
      α ^ 2 * (η ^ 2 + η) * E_p ^ 2 + α ^ 2 * (1 + η) * ∫ ω, ‖gw ω‖ ^ 2 ∂P := by
  have herr : MemLp (fun ω ↦ gHat ω - gw ω) 2 P := hgHat.sub hgw
  have hi_err := herr.integrable_norm_pow two_ne_zero
  have hi_gw := hgw.integrable_norm_pow two_ne_zero
  have hi_mid : Integrable (fun ω ↦ ‖gHat ω - gw ω‖ * ‖gw ω‖) P := herr.norm.integrable_mul hgw.norm
  have hi12 : Integrable (fun ω ↦ ‖gHat ω - gw ω‖ ^ 2 + 2 * (‖gHat ω - gw ω‖ * ‖gw ω‖)) P :=
    hi_err.add (hi_mid.const_mul 2)
  have hsum : Integrable (fun ω ↦
      ‖gHat ω - gw ω‖ ^ 2 + 2 * (‖gHat ω - gw ω‖ * ‖gw ω‖) + ‖gw ω‖ ^ 2) P := hi12.add hi_gw
  have h1 := integral_mono (hgHat.integrable_norm_pow two_ne_zero) hsum fun ω ↦ by
    nlinarith [norm_le_norm_sub_add (gHat ω) (gw ω), norm_nonneg (gHat ω),
      norm_nonneg (gHat ω - gw ω), norm_nonneg (gw ω)]
  rw [integral_add hi12 hi_gw, integral_add hi_err (hi_mid.const_mul 2), integral_const_mul] at h1
  have hcs := integral_norm_mul_norm_le herr hgw
  set E_err := Real.sqrt (∫ ω, ‖gHat ω - gw ω‖ ^ 2 ∂P)
  set E_gw := Real.sqrt (∫ ω, ‖gw ω‖ ^ 2 ∂P)
  have hEerr_nn : 0 ≤ E_err := Real.sqrt_nonneg _
  have hEgw_nn : 0 ≤ E_gw := Real.sqrt_nonneg _
  have hEerr_sq : ∫ ω, ‖gHat ω - gw ω‖ ^ 2 ∂P = E_err ^ 2 :=
    (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
  have hEgw_sq : ∫ ω, ‖gw ω‖ ^ 2 ∂P = E_gw ^ 2 :=
    (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
  have hEerr_sq_le : E_err ^ 2 ≤ (η * E_p) ^ 2 :=
    (sq_le_sq₀ hEerr_nn (hEerr_nn.trans h_err_le)).mpr h_err_le
  have h_alg : ∫ ω, ‖gHat ω‖ ^ 2 ∂P ≤ (η ^ 2 + η) * E_p ^ 2 + (1 + η) * E_gw ^ 2 := by
    nlinarith [h1, hcs, mul_le_mul_of_nonneg_right h_err_le hEgw_nn, hEerr_sq_le,
      hEerr_sq, hEgw_sq, mul_nonneg hη (sq_nonneg (E_p - E_gw))]
  rw [hEgw_sq]; nlinarith [sq_nonneg α, h_alg]

section InnerBounds
variable [InnerProductSpace ℝ F]

private lemma integrable_inner_of_memLp_two {X Y : Ω → F} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) P := by
  have hm : AEStronglyMeasurable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) P :=
    continuous_inner.comp_aestronglyMeasurable
      (hX.aestronglyMeasurable.prodMk hY.aestronglyMeasurable)
  refine (hX.norm.integrable_mul hY.norm).mono hm (Eventually.of_forall fun ω ↦ ?_)
  rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (norm_nonneg (X ω)) (norm_nonneg (Y ω)))]
  exact abs_real_inner_le_norm (X ω) (Y ω)

private lemma memLp_two_grad_comp [IsFiniteMeasure P] {L : ℝ} {J : F → ℝ} {g : F → F}
    (hsmooth : TauCeti.HasLipschitzGrad L J g) {w : Ω → F} (hw : MemLp w 2 P) :
    MemLp (fun ω ↦ g (w ω)) 2 P := by
  have hmeas := hsmooth.continuous_grad.comp_aestronglyMeasurable hw.aestronglyMeasurable
  refine ((hw.norm.const_mul L).add (memLp_const ‖g 0‖)).mono hmeas
    (Eventually.of_forall fun ω ↦ ?_)
  have hlip : ‖g (w ω) - g 0‖ ≤ L * ‖w ω‖ := by simpa only [sub_zero] using hsmooth.lipschitz _ 0
  rw [Pi.add_apply, Real.norm_of_nonneg
    (add_nonneg (mul_nonneg hsmooth.nonneg (norm_nonneg _)) (norm_nonneg _))]
  linarith [norm_le_norm_sub_add (g (w ω)) (g 0)]

private lemma amgd_beiser_integral_sq {μ L α : ℝ} {J : F → ℝ} {g : F → F} {wStar : F}
    (hf : StrongConvexOn univ μ J) (hsmooth : TauCeti.HasLipschitzGrad L J g)
    (hL : 0 < L) (hα0 : 0 ≤ α) (hαL : α ≤ 1 / L) (hαμ : α * μ ≤ 1)
    (hmin : IsMinOn J univ wStar) {w : Ω → F} (hgw : MemLp (fun ω ↦ g (w ω)) 2 P)
    (hw_diff : MemLp (fun ω ↦ w ω - wStar) 2 P) :
    α ^ 2 * ∫ ω, ‖g (w ω)‖ ^ 2 ∂P ≤ amgdLtilde α μ ^ 2 * ∫ ω, ‖w ω - wStar‖ ^ 2 ∂P := by
  have hLtilde_nn : 0 ≤ amgdLtilde α μ := (zero_lt_one.trans_le (one_le_amgdLtilde α μ)).le
  have hpt : ∀ ω, α ^ 2 * ‖g (w ω)‖ ^ 2 ≤ amgdLtilde α μ ^ 2 * ‖w ω - wStar‖ ^ 2 := fun ω ↦ by
    have hm := Optimization.mul_norm_grad_le_tildeL hf hsmooth hL hα0 hαL hαμ hmin (w ω)
    rw [← amgdLtilde_def] at hm
    simpa only [mul_pow] using
      (sq_le_sq₀ (mul_nonneg hα0 (norm_nonneg _)) (mul_nonneg hLtilde_nn (norm_nonneg _))).2 hm
  simpa only [integral_const_mul] using integral_mono
    ((hgw.integrable_norm_pow two_ne_zero).const_mul (α ^ 2))
    ((hw_diff.integrable_norm_pow two_ne_zero).const_mul (amgdLtilde α μ ^ 2)) hpt

private lemma amgd_T2_integral_bound {μ L α : ℝ} {J : F → ℝ} {g : F → F} {wStar : F}
    (hf : StrongConvexOn univ μ J) (hsmooth : TauCeti.HasLipschitzGrad L J g)
    (hL : 0 < L) (hα0 : 0 ≤ α) (hαL : α ≤ 1 / L) (hmin : IsMinOn J univ wStar)
    {w : Ω → F} (hgw : MemLp (fun ω ↦ g (w ω)) 2 P) (hw_diff : MemLp (fun ω ↦ w ω - wStar) 2 P) :
    ∫ ω, (-2 * α * ⟪g (w ω), w ω - wStar⟫_ℝ) ∂P ≤
      -(α * μ) * ∫ ω, ‖w ω - wStar‖ ^ 2 ∂P - α ^ 2 * ∫ ω, ‖g (w ω)‖ ^ 2 ∂P := by
  have hi_w := hw_diff.integrable_norm_pow two_ne_zero
  have hi_gw := hgw.integrable_norm_pow two_ne_zero
  have hrhs : Integrable (fun ω ↦ -(α * μ) * ‖w ω - wStar‖ ^ 2 - α ^ 2 * ‖g (w ω)‖ ^ 2) P :=
    (hi_w.const_mul (-(α * μ))).sub (hi_gw.const_mul (α ^ 2))
  have h1 := integral_mono ((integrable_inner_of_memLp_two hgw hw_diff).const_mul (-2 * α)) hrhs
    fun ω ↦ by
      nlinarith [Optimization.beiser_grad_inner_lower_bound hf hsmooth hL hαL hmin (w ω), hα0]
  rw [integral_sub (hi_w.const_mul (-(α * μ))) (hi_gw.const_mul (α ^ 2)),
    integral_const_mul (-(α * μ)), integral_const_mul (α ^ 2)] at h1
  exact h1

private lemma amgd_T3_integral_bound {err wDiff : Ω → F} {α η Ltilde E_p : ℝ}
    (hα0 : 0 ≤ α) (hη : 0 ≤ η) (hLt : 0 < Ltilde)
    (herr : MemLp err 2 P) (hw_diff : MemLp wDiff 2 P)
    (h_err_le : Real.sqrt (∫ ω, ‖err ω‖ ^ 2 ∂P) ≤ η * E_p) :
    ∫ ω, (-2 * α * ⟪err ω, wDiff ω⟫_ℝ) ∂P ≤
      η * ((α ^ 2 * E_p ^ 2) / Ltilde + Ltilde * ∫ ω, ‖wDiff ω‖ ^ 2 ∂P) := by
  have hi_prod : Integrable (fun ω ↦ ‖err ω‖ * ‖wDiff ω‖) P := herr.norm.integrable_mul hw_diff.norm
  have h1 := integral_mono ((integrable_inner_of_memLp_two herr hw_diff).const_mul (-2 * α))
    (hi_prod.const_mul (2 * α)) fun ω ↦ by
      nlinarith [(abs_le.1 (abs_real_inner_le_norm (err ω) (wDiff ω))).1, hα0]
  rw [integral_const_mul, integral_const_mul] at h1
  have hcs := integral_norm_mul_norm_le herr hw_diff
  set E_w := Real.sqrt (∫ ω, ‖wDiff ω‖ ^ 2 ∂P)
  have hEw_sq : ∫ ω, ‖wDiff ω‖ ^ 2 ∂P = E_w ^ 2 :=
    (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
  have hmul_cs : (2 * α) * (Real.sqrt (∫ ω, ‖err ω‖ ^ 2 ∂P) * E_w) ≤ (2 * α) * (η * E_p * E_w) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h_err_le (Real.sqrt_nonneg _)) (by linarith [hα0])
  have hamgm : 2 * α * η * E_p * E_w ≤ η * ((α ^ 2 * E_p ^ 2) / Ltilde + Ltilde * E_w ^ 2) := by
    have hne : Ltilde ≠ 0 := hLt.ne'
    have hid : (η / Ltilde) * (α * E_p - Ltilde * E_w) ^ 2 =
        η * ((α ^ 2 * E_p ^ 2) / Ltilde + Ltilde * E_w ^ 2) - 2 * α * η * E_p * E_w := by
      field_simp; ring
    linarith [mul_nonneg (div_nonneg hη hLt.le) (sq_nonneg (α * E_p - Ltilde * E_w))]
  rw [hEw_sq, integral_const_mul]
  linarith [h1, mul_le_mul_of_nonneg_left hcs (by linarith [hα0] : 0 ≤ 2 * α), hmul_cs, hamgm]

end InnerBounds
end TermBounds

section ApproxConvergence

private lemma integral_prodLp_sub_sq {Ω : Type*} {d : ℕ} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : Ω → ℝ} {z : Ω → EuclideanSpace ℝ (Fin d)} {θStar : ℝ} {zStar : EuclideanSpace ℝ (Fin d)}
    (hi_θ : Integrable (fun ω ↦ (θ ω - θStar) ^ 2) P)
    (hi_z : Integrable (fun ω ↦ ‖z ω - zStar‖ ^ 2) P) :
    ∫ ω, ‖WithLp.toLp 2 (θ ω, z ω) - WithLp.toLp 2 (θStar, zStar)‖ ^ 2 ∂P =
      ∫ ω, (θ ω - θStar) ^ 2 ∂P + ∫ ω, ‖z ω - zStar‖ ^ 2 ∂P := by
  have hpt : (fun ω ↦ ‖WithLp.toLp 2 (θ ω, z ω) - WithLp.toLp 2 (θStar, zStar)‖ ^ 2) =
      fun ω ↦ (θ ω - θStar) ^ 2 + ‖z ω - zStar‖ ^ 2 := by
    ext ω; rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd, Real.norm_eq_abs,
      sq_abs]; rfl
  rw [hpt, integral_add hi_θ hi_z]

/-- Squared uniform supremum seminorm `(sSup ((fun θ ↦ |f θ|) '' Θ)) ^ 2` on `Θ`. -/
def linfSqOn (Θ : Set ℝ) (f : ℝ → ℝ) : ℝ := (sSup ((fun θ ↦ |f θ|) '' Θ)) ^ 2
lemma linfSqOn_def (Θ : Set ℝ) : linfSqOn Θ = fun f ↦ (sSup ((fun θ ↦ |f θ|) '' Θ)) ^ 2 := by rfl
@[grind =] lemma linfSqOn_apply (Θ : Set ℝ) (f : ℝ → ℝ) :
    linfSqOn Θ f = (sSup ((fun θ ↦ |f θ|) '' Θ)) ^ 2 := by rfl
@[simp, grind =] lemma linfSqOn_zero (Θ : Set ℝ) : linfSqOn Θ (fun _ ↦ 0) = 0 := by
  rw [linfSqOn_apply]
  rcases Θ.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [hne.image_const, abs_zero, csSup_singleton, zero_pow two_ne_zero]

/-- Pointwise evaluation bound `(f θ) ^ 2 ≤ linfSqOn Θ f` when `θ ∈ Θ` and `|f ·|` is bounded
above on `Θ`. -/
theorem sq_apply_le_linfSqOn {Θ : Set ℝ} {f : ℝ → ℝ} {θ : ℝ}
    (hθ : θ ∈ Θ) (hbdd : BddAbove ((fun θ' ↦ |f θ'|) '' Θ)) : (f θ) ^ 2 ≤ linfSqOn Θ f := by
  rw [linfSqOn_apply, ← sq_abs (f θ)]
  have hle : |f θ| ≤ sSup ((fun θ' ↦ |f θ'|) '' Θ) := le_csSup hbdd (Set.mem_image_of_mem _ hθ)
  exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hle)).mpr hle

/-- Conditional `L^∞(Θ)` mean-squared gradient error given a sub-σ-algebra `m`:
`P[‖g1Hat - g_θ(·, zCur)‖_{L^∞(Θ)}^2 + ∑ k, ‖g2Hat_k - g_{z,k}(·, zCur)‖_{L^∞(Θ)}^2 | m]`. -/
def amgdGradCondMSE {Ω : Type*} {d : ℕ} (Θ : Set ℝ) (m : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (g : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))
    (zCur : Ω → EuclideanSpace ℝ (Fin d)) (g1Hat : Ω → ℝ → ℝ)
    (g2Hat : Ω → ℝ → EuclideanSpace ℝ (Fin d)) : Ω → ℝ :=
  P[fun ω ↦ linfSqOn Θ (fun θ ↦ g1Hat ω θ - (g (WithLp.toLp 2 (θ, zCur ω))).fst) +
      ∑ k : Fin d, linfSqOn Θ (fun θ ↦ g2Hat ω θ k - (g (WithLp.toLp 2 (θ, zCur ω))).snd k) | m]
lemma amgdGradCondMSE_def {Ω : Type*} {d : ℕ} (Θ : Set ℝ) (m : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (g : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))
    (zCur : Ω → EuclideanSpace ℝ (Fin d)) : amgdGradCondMSE Θ m P g zCur = fun g1Hat g2Hat ↦
      P[fun ω ↦ linfSqOn Θ (fun θ ↦ g1Hat ω θ - (g (WithLp.toLp 2 (θ, zCur ω))).fst) +
        ∑ k : Fin d,
          linfSqOn Θ (fun θ ↦ g2Hat ω θ k - (g (WithLp.toLp 2 (θ, zCur ω))).snd k) | m] := by rfl
@[simp, grind =] lemma amgdGradCondMSE_apply {Ω : Type*} {d : ℕ} (Θ : Set ℝ)
    (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (g : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))
    (zCur : Ω → EuclideanSpace ℝ (Fin d)) (g1Hat : Ω → ℝ → ℝ)
    (g2Hat : Ω → ℝ → EuclideanSpace ℝ (Fin d)) : amgdGradCondMSE Θ m P g zCur g1Hat g2Hat =
      P[fun ω ↦ linfSqOn Θ (fun θ ↦ g1Hat ω θ - (g (WithLp.toLp 2 (θ, zCur ω))).fst) +
        ∑ k : Fin d,
          linfSqOn Θ (fun θ ↦ g2Hat ω θ k - (g (WithLp.toLp 2 (θ, zCur ω))).snd k) | m] := by rfl

private lemma integrable_and_condExp_sum_ae_eq {Ω ι : Type*} (s : Finset ι)
    (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω) {F : ι → Ω → ℝ}
    (hF : ∀ i ∈ s, Integrable (F i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, F i ω) P ∧
      P[fun ω ↦ ∑ i ∈ s, F i ω | m] =ᵐ[P] ∑ i ∈ s, P[F i | m] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; exact ⟨integrable_zero Ω ℝ P, EventuallyEq.of_eq condExp_zero⟩
  | insert a s ha ih =>
    have ha_int : Integrable (F a) P := hF a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, F i ω) = F a + fun ω ↦ ∑ i ∈ s, F i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq, Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int,
      (condExp_add ha_int hs_int m).trans (EventuallyEq.add EventuallyEq.rfl hs_eq)⟩

/-- Coordinatewise conditional-expectation decomposition of `amgdGradCondMSE` when each coordinate
`L^∞(Θ)` squared error is `P`-integrable. -/
theorem amgdGradCondMSE_ae_eq_add_sum {Ω : Type*} {d : ℕ} (Θ : Set ℝ) (m : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (g : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))
    (zCur : Ω → EuclideanSpace ℝ (Fin d)) (g1Hat : Ω → ℝ → ℝ)
    (g2Hat : Ω → ℝ → EuclideanSpace ℝ (Fin d))
    (hint1 : Integrable (fun ω ↦
      linfSqOn Θ (fun θ ↦ g1Hat ω θ - (g (WithLp.toLp 2 (θ, zCur ω))).fst)) P)
    (hint2 : ∀ k : Fin d, Integrable (fun ω ↦
      linfSqOn Θ (fun θ ↦ g2Hat ω θ k - (g (WithLp.toLp 2 (θ, zCur ω))).snd k)) P) :
    amgdGradCondMSE Θ m P g zCur g1Hat g2Hat =ᵐ[P]
      P[fun ω ↦ linfSqOn Θ (fun θ ↦ g1Hat ω θ - (g (WithLp.toLp 2 (θ, zCur ω))).fst) | m] +
        ∑ k : Fin d, P[fun ω ↦
          linfSqOn Θ (fun θ ↦ g2Hat ω θ k - (g (WithLp.toLp 2 (θ, zCur ω))).snd k) | m] := by
  rw [amgdGradCondMSE_apply]
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_condExp_sum_ae_eq Finset.univ m P fun k _ ↦ hint2 k
  exact (condExp_add hint1 hsum_int m).trans (EventuallyEq.add EventuallyEq.rfl hsum_eq)

/-- Conditional-expectation reduction from the uniform `L^∞(Θ)` gradient MSE to the pointwise
squared gradient error at the random threshold iterate `θNext` when `θNext ω ∈ Θ` a.s. -/
theorem condExp_pointwise_grad_err_le_amgdGradCondMSE {Ω : Type*} {d : ℕ} (Θ : Set ℝ)
    (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {L : ℝ} {J : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ}
    {g : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))}
    (hsmooth : TauCeti.HasLipschitzGrad L J g) {zCur : Ω → EuclideanSpace ℝ (Fin d)}
    {θNext : Ω → ℝ} {g1Hat : Ω → ℝ → ℝ} {g2Hat : Ω → ℝ → EuclideanSpace ℝ (Fin d)}
    (hzCur : MemLp zCur 2 P) (hθNext : MemLp θNext 2 P)
    (hg1 : MemLp (fun ω ↦ g1Hat ω (θNext ω)) 2 P) (hg2 : MemLp (fun ω ↦ g2Hat ω (θNext ω)) 2 P)
    (hθ_mem : ∀ᵐ ω ∂P, θNext ω ∈ Θ) (hbdd1 : ∀ᵐ ω ∂P,
      BddAbove ((fun θ ↦ |g1Hat ω θ - (g (WithLp.toLp 2 (θ, zCur ω))).fst|) '' Θ))
    (hbdd2 : ∀ᵐ ω ∂P, ∀ k : Fin d,
      BddAbove ((fun θ ↦ |g2Hat ω θ k - (g (WithLp.toLp 2 (θ, zCur ω))).snd k|) '' Θ))
    (h_mse_int : Integrable (fun ω ↦
      linfSqOn Θ (fun θ ↦ g1Hat ω θ - (g (WithLp.toLp 2 (θ, zCur ω))).fst) +
        ∑ k : Fin d,
          linfSqOn Θ (fun θ ↦ g2Hat ω θ k - (g (WithLp.toLp 2 (θ, zCur ω))).snd k)) P) :
    P[fun ω ↦ ‖g1Hat ω (θNext ω) - (g (WithLp.toLp 2 (θNext ω, zCur ω))).fst‖ ^ 2 +
          ‖g2Hat ω (θNext ω) - (g (WithLp.toLp 2 (θNext ω, zCur ω))).snd‖ ^ 2 | m] ≤ᵐ[P]
      amgdGradCondMSE Θ m P g zCur g1Hat g2Hat := by
  have hw_lp : MemLp (fun ω ↦ WithLp.toLp 2 (θNext ω, zCur ω)) 2 P :=
    MemLp.of_fst_of_snd_prodLp ⟨hθNext, hzCur⟩
  have hgHat_lp : MemLp (fun ω ↦ WithLp.toLp 2 (g1Hat ω (θNext ω), g2Hat ω (θNext ω))) 2 P :=
    MemLp.of_fst_of_snd_prodLp ⟨hg1, hg2⟩
  have hpt_int : Integrable (fun ω ↦
      ‖g1Hat ω (θNext ω) - (g (WithLp.toLp 2 (θNext ω, zCur ω))).fst‖ ^ 2 +
        ‖g2Hat ω (θNext ω) - (g (WithLp.toLp 2 (θNext ω, zCur ω))).snd‖ ^ 2) P :=
    ((hgHat_lp.sub (memLp_two_grad_comp hsmooth hw_lp)).integrable_norm_pow two_ne_zero).congr
      (Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.sub_apply]; rw [WithLp.prod_norm_sq_eq_of_L2]; rfl)
  rw [amgdGradCondMSE_apply]
  refine condExp_mono hpt_int h_mse_int ?_
  filter_upwards [hθ_mem, hbdd1, hbdd2] with ω hωθ hωb1 hωb2
  refine add_le_add (by rw [Real.norm_eq_abs, sq_abs]; exact sq_apply_le_linfSqOn hωθ hωb1) ?_
  rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; exact sq_apply_le_linfSqOn hωθ (hωb2 k)

/-- One-step AMGD contraction under the conditional `L^∞(Θ)` gradient MSE bound on any search
domain `Θ : Set ℝ` (in particular any convex set `Θ ⊆ ℝ`) for `0 < α ≤ 1 / L`, `α * μ ≤ 1`,
`0 < η`, and `(η ^ 2 + 2 * η) * (amgdLtilde α μ) ^ 2 + 2 * η * amgdLtilde α μ < α * μ`. -/
theorem thm_approx_convergence_one_step {Ω : Type*} {d : ℕ} (Θ : Set ℝ)
    {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {J : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ}
    {g : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))}
    {μ L α η θStar : ℝ} {zStar : EuclideanSpace ℝ (Fin d)}
    (hf : StrongConvexOn Set.univ μ J) (hsmooth : TauCeti.HasLipschitzGrad L J g)
    (hL : 0 < L) (hα0 : 0 < α) (hαL : α ≤ 1 / L) (hαμ : α * μ ≤ 1) (hη : 0 < η)
    (hcond : (η ^ 2 + 2 * η) * (amgdLtilde α μ) ^ 2 + 2 * η * amgdLtilde α μ < α * μ)
    (hmin : IsMinOn J Set.univ (WithLp.toLp 2 (θStar, zStar)))
    {θPrev θNext : Ω → ℝ} {zCur zNext : Ω → EuclideanSpace ℝ (Fin d)}
    {g1Hat : Ω → ℝ → ℝ} {g2Hat : Ω → ℝ → EuclideanSpace ℝ (Fin d)}
    (hθPrev : MemLp θPrev 2 P) (hzCur : MemLp zCur 2 P) (hθNext : MemLp θNext 2 P)
    (hg2 : MemLp (fun ω ↦ g2Hat ω (θNext ω)) 2 P) (hθ_mem : ∀ᵐ ω ∂P, θNext ω ∈ Θ)
    (hbdd1 : ∀ᵐ ω ∂P,
      BddAbove ((fun θ ↦ |g1Hat ω θ - (g (WithLp.toLp 2 (θ, zCur ω))).fst|) '' Θ))
    (hbdd2 : ∀ᵐ ω ∂P, ∀ k : Fin d,
      BddAbove ((fun θ ↦ |g2Hat ω θ k - (g (WithLp.toLp 2 (θ, zCur ω))).snd k|) '' Θ))
    (h_mse_int : Integrable (fun ω ↦
      linfSqOn Θ (fun θ ↦ g1Hat ω θ - (g (WithLp.toLp 2 (θ, zCur ω))).fst) +
        ∑ k : Fin d,
          linfSqOn Θ (fun θ ↦ g2Hat ω θ k - (g (WithLp.toLp 2 (θ, zCur ω))).snd k)) P)
    (hg1_zero : ∀ᵐ ω ∂P, g1Hat ω (θNext ω) = 0)
    (hzNext : ∀ᵐ ω ∂P, zNext ω = amgdStepZ α (zCur ω) (g2Hat ω (θNext ω)))
    (h_mse : amgdGradCondMSE Θ m P g zCur g1Hat g2Hat ≤ᵐ[P]
      fun ω ↦ η ^ 2 * ‖g (WithLp.toLp 2 (θPrev ω, zCur ω))‖ ^ 2) :
    0 < amgdC1 α μ η ∧ 0 < amgdXi α μ η ∧ amgdXi α μ η < 1 ∧
      ∫ ω, (‖zNext ω - zStar‖ ^ 2 + amgdC1 α μ η * (θNext ω - θStar) ^ 2) ∂P ≤
        amgdXi α μ η *
          ∫ ω, (‖zCur ω - zStar‖ ^ 2 + amgdC1 α μ η * (θPrev ω - θStar) ^ 2) ∂P := by
  obtain ⟨hC1_pos, _, _, hXi_pos, hXi_lt⟩ := amgd_contraction_regime_bounds hαμ hη hcond
  have hg1_lp : MemLp (fun ω ↦ g1Hat ω (θNext ω)) 2 P :=
    (memLp_const (0 : ℝ)).ae_eq (hg1_zero.mono fun _ h ↦ h.symm)
  have h_pt_mse := (condExp_pointwise_grad_err_le_amgdGradCondMSE Θ m hsmooth hzCur hθNext hg1_lp
    hg2 hθ_mem hbdd1 hbdd2 h_mse_int).trans h_mse
  let wStar := WithLp.toLp 2 (θStar, zStar)
  let w := fun ω ↦ WithLp.toLp 2 (θNext ω, zCur ω)
  let wPrev := fun ω ↦ WithLp.toLp 2 (θPrev ω, zCur ω)
  let gHat := fun ω ↦ WithLp.toLp 2 (g1Hat ω (θNext ω), g2Hat ω (θNext ω))
  have hw_lp : MemLp w 2 P := MemLp.of_fst_of_snd_prodLp ⟨hθNext, hzCur⟩
  have hwPrev_lp : MemLp wPrev 2 P := MemLp.of_fst_of_snd_prodLp ⟨hθPrev, hzCur⟩
  have hgw_lp := memLp_two_grad_comp hsmooth hw_lp
  have hgwPrev_lp := memLp_two_grad_comp hsmooth hwPrev_lp
  have hgHat_lp : MemLp gHat 2 P := MemLp.of_fst_of_snd_prodLp ⟨hg1_lp, hg2⟩
  have herr_lp : MemLp (fun ω ↦ gHat ω - g (w ω)) 2 P := hgHat_lp.sub hgw_lp
  have hw_diff_lp : MemLp (fun ω ↦ w ω - wStar) 2 P := hw_lp.sub (memLp_const wStar)
  have hwPrev_diff_lp : MemLp (fun ω ↦ wPrev ω - wStar) 2 P := hwPrev_lp.sub (memLp_const wStar)
  have hzNext' : ∀ᵐ ω ∂P, zNext ω = zCur ω - α • g2Hat ω (θNext ω) :=
    hzNext.mono fun ω hω ↦ by simpa only [amgdStepZ_apply] using hω
  have hi_zNext : Integrable (fun ω ↦ ‖zNext ω - zStar‖ ^ 2) P :=
    ((hzCur.sub (hg2.const_smul α)).ae_eq
      (hzNext'.mono fun _ h ↦ h.symm) |>.sub (memLp_const zStar)).integrable_norm_pow two_ne_zero
  have hi_zCur : Integrable (fun ω ↦ ‖zCur ω - zStar‖ ^ 2) P :=
    (hzCur.sub (memLp_const zStar)).integrable_norm_pow two_ne_zero
  have hi_θNext : Integrable (fun ω ↦ (θNext ω - θStar) ^ 2) P := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      (hθNext.sub (memLp_const θStar)).integrable_norm_pow two_ne_zero
  have hi_θPrev : Integrable (fun ω ↦ (θPrev ω - θStar) ^ 2) P := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      (hθPrev.sub (memLp_const θStar)).integrable_norm_pow two_ne_zero
  have hsplit : ∫ ω, ‖zNext ω - zStar‖ ^ 2 ∂P =
      ∫ ω, ‖zCur ω - zStar‖ ^ 2 ∂P + α ^ 2 * ∫ ω, ‖gHat ω‖ ^ 2 ∂P +
        ∫ ω, (-2 * α * ⟪g (w ω), w ω - wStar⟫_ℝ) ∂P +
        ∫ ω, (-2 * α * ⟪gHat ω - g (w ω), w ω - wStar⟫_ℝ) ∂P := by
    have hi_gHat := hgHat_lp.integrable_norm_pow two_ne_zero
    have hi_T2 := (integrable_inner_of_memLp_two hgw_lp hw_diff_lp).const_mul (-2 * α)
    have hi_T3 := (integrable_inner_of_memLp_two herr_lp hw_diff_lp).const_mul (-2 * α)
    have hi_01 := hi_zCur.add (hi_gHat.const_mul (α ^ 2))
    have hae : (fun ω ↦ ‖zNext ω - zStar‖ ^ 2) =ᵐ[P] fun ω ↦
        ‖zCur ω - zStar‖ ^ 2 + α ^ 2 * ‖gHat ω‖ ^ 2 + (-2 * α * ⟪g (w ω), w ω - wStar⟫_ℝ) +
          (-2 * α * ⟪gHat ω - g (w ω), w ω - wStar⟫_ℝ) := by
      filter_upwards [hg1_zero, hzNext'] with ω hω1 hωz
      have hsub : zNext ω - zStar = (zCur ω - zStar) - α • g2Hat ω (θNext ω) := by rw [hωz]; abel
      have hgHat_norm : ‖gHat ω‖ ^ 2 = ‖g2Hat ω (θNext ω)‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp [gHat, hω1]
      have hgHat_in : ⟪gHat ω, w ω - wStar⟫_ℝ = ⟪g2Hat ω (θNext ω), zCur ω - zStar⟫_ℝ := by
        rw [WithLp.prod_inner_apply]; simp [gHat, w, wStar, hω1]
      have hsp : ⟪g (w ω), w ω - wStar⟫_ℝ + ⟪gHat ω - g (w ω), w ω - wStar⟫_ℝ =
          ⟪g2Hat ω (θNext ω), zCur ω - zStar⟫_ℝ := by
        rw [← inner_add_left, add_sub_cancel, hgHat_in]
      rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm (g2Hat ω (θNext ω)) (zCur ω - zStar), hgHat_norm,
        ← hsp]
      ring
    have ha3 := integral_add (hi_01.add hi_T2) hi_T3
    have ha2 := integral_add hi_01 hi_T2
    have ha1 := integral_add hi_zCur (hi_gHat.const_mul (α ^ 2))
    dsimp only [Pi.add_apply] at ha3 ha2 ha1
    rw [integral_congr_ae hae, ha3, ha2, ha1, integral_const_mul]
  have h_uncond : ∫ ω, ‖gHat ω - g (w ω)‖ ^ 2 ∂P ≤ η ^ 2 * ∫ ω, ‖g (wPrev ω)‖ ^ 2 ∂P := by
    have h_err_eq : (fun ω ↦ ‖gHat ω - g (w ω)‖ ^ 2) = fun ω ↦
        ‖g1Hat ω (θNext ω) - (g (w ω)).fst‖ ^ 2 + ‖g2Hat ω (θNext ω) - (g (w ω)).snd‖ ^ 2 := by
      ext ω; rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
    have h1 := integral_mono_ae integrable_condExp
      ((hgwPrev_lp.integrable_norm_pow two_ne_zero).const_mul (η ^ 2)) h_pt_mse
    rw [integral_condExp hm, integral_const_mul] at h1; simpa only [h_err_eq] using h1
  let Ltilde : ℝ := amgdLtilde α μ
  have hLtilde_pos : 0 < Ltilde := zero_lt_one.trans_le (one_le_amgdLtilde α μ)
  let E_p : ℝ := Real.sqrt (∫ ω, ‖g (wPrev ω)‖ ^ 2 ∂P)
  have hEp_sq : E_p ^ 2 = ∫ ω, ‖g (wPrev ω)‖ ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hEerr_le : Real.sqrt (∫ ω, ‖gHat ω - g (w ω)‖ ^ 2 ∂P) ≤ η * E_p :=
    Real.sqrt_le_iff.2 ⟨mul_nonneg hη.le (Real.sqrt_nonneg _), by rwa [mul_pow, hEp_sq]⟩
  have hT1 := amgd_T1_integral_bound α hη.le hgHat_lp hgw_lp hEerr_le
  have hT2 := amgd_T2_integral_bound hf hsmooth hL hα0.le hαL hmin hgw_lp hw_diff_lp
  have hT3 := amgd_T3_integral_bound hα0.le hη.le hLtilde_pos herr_lp hw_diff_lp hEerr_le
  have hw_split := integral_prodLp_sub_sq hi_θNext hi_zCur
  have hwPrev_split := integral_prodLp_sub_sq hi_θPrev hi_zCur
  have hbw := amgd_beiser_integral_sq hf hsmooth hL hα0.le hαL hαμ hmin hgw_lp hw_diff_lp
  have hbp : α ^ 2 * E_p ^ 2 ≤ Ltilde ^ 2 * ∫ ω, ‖wPrev ω - wStar‖ ^ 2 ∂P := by
    rw [hEp_sq]
    exact amgd_beiser_integral_sq hf hsmooth hL hα0.le hαL hαμ hmin hgwPrev_lp hwPrev_diff_lp
  set Iw := ∫ ω, ‖w ω - wStar‖ ^ 2 ∂P
  set IwPrev := ∫ ω, ‖wPrev ω - wStar‖ ^ 2 ∂P
  have h_lyap : ∫ ω, ‖zNext ω - zStar‖ ^ 2 ∂P + amgdC1 α μ η * ∫ ω, (θNext ω - θStar) ^ 2 ∂P ≤
      (1 - amgdC1 α μ η + amgdC2 α μ η) * ∫ ω, ‖zCur ω - zStar‖ ^ 2 ∂P +
        amgdC2 α μ η * ∫ ω, (θPrev ω - θStar) ^ 2 ∂P := by
    have hne : Ltilde ≠ 0 := hLtilde_pos.ne'
    have h_div_L : (α ^ 2 * E_p ^ 2) / Ltilde ≤ Ltilde * IwPrev := by
      have h2 : (Ltilde ^ 2 * IwPrev) / Ltilde = Ltilde * IwPrev := by field_simp
      linarith [div_le_div_of_nonneg_right hbp hLtilde_pos.le]
    have h1_t : α ^ 2 * (η ^ 2 + η) * E_p ^ 2 ≤ (η ^ 2 + η) * Ltilde ^ 2 * IwPrev := by
      nlinarith [mul_le_mul_of_nonneg_left hbp (by positivity : 0 ≤ η ^ 2 + η)]
    have h2_t : α ^ 2 * (1 + η) * ∫ ω, ‖g (w ω)‖ ^ 2 ∂P - α ^ 2 * ∫ ω, ‖g (w ω)‖ ^ 2 ∂P ≤
        η * Ltilde ^ 2 * Iw := by nlinarith [mul_le_mul_of_nonneg_left hbw hη.le]
    have h3_t : η * ((α ^ 2 * E_p ^ 2) / Ltilde + Ltilde * Iw) ≤
        η * Ltilde * IwPrev + η * Ltilde * Iw := by
      linarith [mul_le_mul_of_nonneg_left (add_le_add h_div_L (le_refl (Ltilde * Iw))) hη.le]
    have h_lin : ∫ ω, ‖zNext ω - zStar‖ ^ 2 ∂P ≤
        ∫ ω, ‖zCur ω - zStar‖ ^ 2 ∂P + (η ^ 2 + η) * Ltilde ^ 2 * IwPrev +
          η * Ltilde ^ 2 * Iw - (α * μ) * Iw + (η * Ltilde * IwPrev + η * Ltilde * Iw) := by
      linarith [hsplit, hT1, hT2, hT3, h1_t, h2_t, h3_t]
    rw [hw_split, hwPrev_split] at h_lin
    dsimp only [Ltilde] at h_lin; rw [amgdC1_def, amgdC2_def]; linarith [h_lin]
  have h_term1 : (1 - amgdC1 α μ η + amgdC2 α μ η) * ∫ ω, ‖zCur ω - zStar‖ ^ 2 ∂P ≤
      amgdXi α μ η * ∫ ω, ‖zCur ω - zStar‖ ^ 2 ∂P :=
    mul_le_mul_of_nonneg_right (by rw [amgdXi_def]; exact le_max_left _ _)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have h_term2 : amgdC2 α μ η * ∫ ω, (θPrev ω - θStar) ^ 2 ∂P ≤
      amgdXi α μ η * (amgdC1 α μ η * ∫ ω, (θPrev ω - θStar) ^ 2 ∂P) := by
    have hne : amgdC1 α μ η ≠ 0 := hC1_pos.ne'
    have h_eq : amgdC2 α μ η * ∫ ω, (θPrev ω - θStar) ^ 2 ∂P =
        (amgdC2 α μ η / amgdC1 α μ η) * (amgdC1 α μ η * ∫ ω, (θPrev ω - θStar) ^ 2 ∂P) := by
      field_simp
    rw [h_eq]
    exact mul_le_mul_of_nonneg_right (by rw [amgdXi_def]; exact le_max_right _ _)
      (mul_nonneg hC1_pos.le (integral_nonneg fun _ ↦ sq_nonneg _))
  refine ⟨hC1_pos, hXi_pos, hXi_lt, ?_⟩
  rw [integral_add hi_zNext (hi_θNext.const_mul _), integral_const_mul,
    integral_add hi_zCur (hi_θPrev.const_mul _), integral_const_mul]
  linarith

/-- One-step AMGD contraction when `θNext` is an almost-sure interior minimizer of `JHat ω` on `Θ`
with derivative `g1Hat ω (θNext ω)`, deriving `g1Hat ω (θNext ω) = 0` via
`deriv_eq_zero_of_isMinOn_interior`. -/
theorem thm_approx_convergence_interior {Ω : Type*} {d : ℕ} (Θ : Set ℝ)
    {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {J : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ}
    {g : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))}
    {μ L α η θStar : ℝ} {zStar : EuclideanSpace ℝ (Fin d)}
    (hf : StrongConvexOn Set.univ μ J) (hsmooth : TauCeti.HasLipschitzGrad L J g)
    (hL : 0 < L) (hα0 : 0 < α) (hαL : α ≤ 1 / L) (hαμ : α * μ ≤ 1) (hη : 0 < η)
    (hcond : (η ^ 2 + 2 * η) * (amgdLtilde α μ) ^ 2 + 2 * η * amgdLtilde α μ < α * μ)
    (hmin : IsMinOn J Set.univ (WithLp.toLp 2 (θStar, zStar)))
    {θPrev θNext : Ω → ℝ} {zCur zNext : Ω → EuclideanSpace ℝ (Fin d)}
    {JHat g1Hat : Ω → ℝ → ℝ} {g2Hat : Ω → ℝ → EuclideanSpace ℝ (Fin d)}
    (hθPrev : MemLp θPrev 2 P) (hzCur : MemLp zCur 2 P) (hθNext : MemLp θNext 2 P)
    (hg2 : MemLp (fun ω ↦ g2Hat ω (θNext ω)) 2 P) (hbdd1 : ∀ᵐ ω ∂P,
      BddAbove ((fun θ ↦ |g1Hat ω θ - (g (WithLp.toLp 2 (θ, zCur ω))).fst|) '' Θ))
    (hbdd2 : ∀ᵐ ω ∂P, ∀ k : Fin d,
      BddAbove ((fun θ ↦ |g2Hat ω θ k - (g (WithLp.toLp 2 (θ, zCur ω))).snd k|) '' Θ))
    (h_mse_int : Integrable (fun ω ↦
      linfSqOn Θ (fun θ ↦ g1Hat ω θ - (g (WithLp.toLp 2 (θ, zCur ω))).fst) +
        ∑ k : Fin d,
          linfSqOn Θ (fun θ ↦ g2Hat ω θ k - (g (WithLp.toLp 2 (θ, zCur ω))).snd k)) P)
    (hθ_opt : ∀ᵐ ω ∂P, θNext ω ∈ interior Θ ∧ IsMinOn (JHat ω) Θ (θNext ω) ∧
      HasDerivAt (JHat ω) (g1Hat ω (θNext ω)) (θNext ω))
    (hzNext : ∀ᵐ ω ∂P, zNext ω = amgdStepZ α (zCur ω) (g2Hat ω (θNext ω)))
    (h_mse : amgdGradCondMSE Θ m P g zCur g1Hat g2Hat ≤ᵐ[P]
      fun ω ↦ η ^ 2 * ‖g (WithLp.toLp 2 (θPrev ω, zCur ω))‖ ^ 2) :
    0 < amgdC1 α μ η ∧ 0 < amgdXi α μ η ∧ amgdXi α μ η < 1 ∧
      ∫ ω, (‖zNext ω - zStar‖ ^ 2 + amgdC1 α μ η * (θNext ω - θStar) ^ 2) ∂P ≤
        amgdXi α μ η *
          ∫ ω, (‖zCur ω - zStar‖ ^ 2 + amgdC1 α μ η * (θPrev ω - θStar) ^ 2) ∂P :=
  thm_approx_convergence_one_step Θ hm hf hsmooth hL hα0 hαL hαμ hη hcond hmin hθPrev hzCur hθNext
    hg2 (hθ_opt.mono fun _ h ↦ interior_subset h.1) hbdd1 hbdd2 h_mse_int
    (hθ_opt.mono fun _ h ↦ deriv_eq_zero_of_isMinOn_interior h.1 h.2.1 h.2.2) hzNext h_mse

private lemma amgd_z_memLp_iterated {Ω : Type*} {d : ℕ} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} {α : ℝ} {θ : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {g2Hat : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)} (hz1_lp : MemLp (z 1) 2 P)
    (hg2_lp : ∀ j : ℕ, MemLp (fun ω ↦ g2Hat (j + 1) ω (θ (j + 1) ω)) 2 P)
    (hz_step : ∀ j : ℕ, ∀ᵐ ω ∂P,
      z (j + 2) ω = amgdStepZ α (z (j + 1) ω) (g2Hat (j + 1) ω (θ (j + 1) ω))) :
    ∀ j : ℕ, MemLp (z (j + 1)) 2 P := fun j ↦ by
  induction j with
  | zero => exact hz1_lp
  | succ m ih =>
    exact (ih.sub ((hg2_lp m).const_smul α)).ae_eq ((hz_step m).mono fun ω hω ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, hω, amgdStepZ_apply])

/-- Iterated exponential AMGD convergence with respect to a filtration `ℱ : ℕ → MeasurableSpace Ω`
on any search domain `Θ : Set ℝ` (in particular any convex set `Θ ⊆ ℝ`) under step-by-step
conditional `L^∞(Θ)` gradient MSE bounds. -/
theorem thm_approx_convergence_iterated {Ω : Type*} {d : ℕ} (Θ : Set ℝ) {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (ℱ : ℕ → MeasurableSpace Ω)
    (hℱ : ∀ j : ℕ, ℱ j ≤ m₀) {J : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ}
    {g : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))}
    {μ L α η θStar : ℝ} {zStar : EuclideanSpace ℝ (Fin d)}
    (hf : StrongConvexOn Set.univ μ J) (hsmooth : TauCeti.HasLipschitzGrad L J g)
    (hL : 0 < L) (hα0 : 0 < α) (hαL : α ≤ 1 / L) (hαμ : α * μ ≤ 1) (hη : 0 < η)
    (hcond : (η ^ 2 + 2 * η) * (amgdLtilde α μ) ^ 2 + 2 * η * amgdLtilde α μ < α * μ)
    (hmin : IsMinOn J Set.univ (WithLp.toLp 2 (θStar, zStar)))
    {θ : ℕ → Ω → ℝ} {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {g1Hat : ℕ → Ω → ℝ → ℝ} {g2Hat : ℕ → Ω → ℝ → EuclideanSpace ℝ (Fin d)}
    (hθ_lp : ∀ j : ℕ, MemLp (θ j) 2 P) (hz1_lp : MemLp (z 1) 2 P)
    (hg2_lp : ∀ j : ℕ, MemLp (fun ω ↦ g2Hat (j + 1) ω (θ (j + 1) ω)) 2 P)
    (hθ_mem : ∀ j : ℕ, ∀ᵐ ω ∂P, θ (j + 1) ω ∈ Θ) (hbdd1 : ∀ j : ℕ, ∀ᵐ ω ∂P, BddAbove
      ((fun θ' ↦ |g1Hat (j + 1) ω θ' - (g (WithLp.toLp 2 (θ', z (j + 1) ω))).fst|) '' Θ))
    (hbdd2 : ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ k : Fin d, BddAbove
      ((fun θ' ↦ |g2Hat (j + 1) ω θ' k - (g (WithLp.toLp 2 (θ', z (j + 1) ω))).snd k|) '' Θ))
    (h_mse_int : ∀ j : ℕ, Integrable (fun ω ↦
      linfSqOn Θ (fun θ' ↦ g1Hat (j + 1) ω θ' - (g (WithLp.toLp 2 (θ', z (j + 1) ω))).fst) +
        ∑ k : Fin d, linfSqOn Θ
          (fun θ' ↦ g2Hat (j + 1) ω θ' k - (g (WithLp.toLp 2 (θ', z (j + 1) ω))).snd k)) P)
    (hg1_zero : ∀ j : ℕ, ∀ᵐ ω ∂P, g1Hat (j + 1) ω (θ (j + 1) ω) = 0)
    (hz_step : ∀ j : ℕ, ∀ᵐ ω ∂P,
      z (j + 2) ω = amgdStepZ α (z (j + 1) ω) (g2Hat (j + 1) ω (θ (j + 1) ω)))
    (h_mse : ∀ j : ℕ, amgdGradCondMSE Θ (ℱ (j + 1)) P g (z (j + 1))
        (g1Hat (j + 1)) (g2Hat (j + 1)) ≤ᵐ[P]
      fun ω ↦ η ^ 2 * ‖g (WithLp.toLp 2 (θ j ω, z (j + 1) ω))‖ ^ 2) :
    0 < amgdC1 α μ η ∧ 0 < amgdXi α μ η ∧ amgdXi α μ η < 1 ∧ ∀ k : ℕ,
      ∫ ω, (‖z (k + 1) ω - zStar‖ ^ 2 + amgdC1 α μ η * (θ k ω - θStar) ^ 2) ∂P ≤
        amgdXi α μ η ^ k *
          ∫ ω, (‖z 1 ω - zStar‖ ^ 2 + amgdC1 α μ η * (θ 0 ω - θStar) ^ 2) ∂P := by
  obtain ⟨hC1_pos, _, _, hXi_pos, hXi_lt⟩ := amgd_contraction_regime_bounds hαμ hη hcond
  have hz_lp := amgd_z_memLp_iterated hz1_lp hg2_lp hz_step
  refine ⟨hC1_pos, hXi_pos, hXi_lt, fun k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep := (thm_approx_convergence_one_step Θ (hℱ (m + 1)) hf hsmooth hL hα0 hαL hαμ hη
      hcond hmin (hθ_lp m) (hz_lp m) (hθ_lp (m + 1)) (hg2_lp m) (hθ_mem m) (hbdd1 m) (hbdd2 m)
      (h_mse_int m) (hg1_zero m) (hz_step m) (h_mse m)).2.2.2
    rw [pow_succ', mul_assoc]; exact hstep.trans (mul_le_mul_of_nonneg_left ih hXi_pos.le)

end ApproxConvergence
end Papers.arxiv_2210_03485
