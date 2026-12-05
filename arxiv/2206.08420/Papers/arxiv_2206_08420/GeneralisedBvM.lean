module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuo Matsubara, Jeremias Knoblauch,
   François-Xavier Briol, Chris. J. Oates, "Generalised Bayesian Inference for Discrete
   Intractable Likelihood", arXiv:2206.08420 (v2), https://arxiv.org/abs/2206.08420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.LaplaceApproximation

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Generalised Bernstein–von Mises Theorem and Separation Counterexamples

Formalizes the proof of `asmp:general_bvm` (simplified conditions for Miller's Laplace
approximation in `arXiv:2206.08420v2`) under standard Lean axioms, together with explicit
counterexamples demonstrating why both `U`-separation and outside-`U` separation are required
beyond the literal conditions C1–C5.

## Main declarations

* `Papers.arxiv_2206_08420.lem_uc_conv`: almost sure uniform convergence on a bounded convex
  open set from pointwise a.s. convergence and eventual $C^1$/bounded-gradient control.
* `Papers.arxiv_2206_08420.tendsto_minimizer_of_uniform`,
  `Papers.arxiv_2206_08420.secondOrderTaylor_around_minimizer`,
  `Papers.arxiv_2206_08420.tendsto_hessian_and_posDef_of_contDiffOn`,
  `Papers.arxiv_2206_08420.separation_of_u_and_outside`: verification steps in the proof of
  `asmp:general_bvm`.
* `Papers.arxiv_2206_08420.asmp_general_bvm`,
  `Papers.arxiv_2206_08420.asmp_general_bvm_of_eq`: repaired generalised Bernstein–von Mises
  theorem (posterior concentration and $L^1$ asymptotic normality), including the `Θ = U` case.
* `Papers.arxiv_2206_08420.counterexampleA_posterior_ball_tendsto_zero`,
  `Papers.arxiv_2206_08420.counterexampleB_posterior_ball_tendsto_zero`: explicit 1D
  counterexamples satisfying all literal conditions C1–C5 where posterior concentration fails.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2206_08420

/-! ### Uniform almost-sure convergence (`lem:uc_conv`) -/

section UniformConvergence

/-- Mean-value Lipschitz bound on a convex open set `U` for a $C^1$ function with uniformly
bounded Fréchet derivative on `U`. -/
theorem lipschitz_on_of_contDiffOn_fderiv_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU_conv : Convex ℝ U) (hU_open : IsOpen U)
    {f : E → ℝ} (hf : ContDiffOn ℝ 1 f U) {M : ℝ} (hM : ∀ θ ∈ U, ‖fderiv ℝ f θ‖ ≤ M) :
    ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, |f θ₁ - f θ₂| ≤ M * ‖θ₁ - θ₂‖ := fun θ₁ hθ₁ θ₂ hθ₂ ↦ by
  simpa only [Real.norm_eq_abs] using hU_conv.norm_image_sub_le_of_norm_fderiv_le
    (fun θ hθ ↦ (hf.differentiableOn (by norm_num)).differentiableAt (hU_open.mem_nhds hθ))
    hM hθ₂ hθ₁

/-- Condition C2 (`r = 1`: eventual $C^3$ regularity and uniformly bounded first derivative on
`U`) implies eventual differentiability and a uniform Lipschitz bound on convex open `U`. -/
theorem eventually_lipschitz_of_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU_conv : Convex ℝ U) (hU_open : IsOpen U)
    {D_n : ℕ → E → ℝ} (hD_cd : ∀ᶠ n in atTop, ContDiffOn ℝ 3 (D_n n) U)
    {M : ℝ} (hD_bound : ∀ᶠ n in atTop, ∀ θ ∈ U, ‖fderiv ℝ (D_n n) θ‖ ≤ M) :
    ∀ᶠ n in atTop, DifferentiableOn ℝ (D_n n) U ∧
      ∀ θ₁ ∈ U, ∀ θ₂ ∈ U, |D_n n θ₁ - D_n n θ₂| ≤ M * ‖θ₁ - θ₂‖ := by
  filter_upwards [hD_cd, hD_bound] with n hn_cd hn_bd
  refine ⟨hn_cd.differentiableOn (by norm_num), ?_⟩
  exact lipschitz_on_of_contDiffOn_fderiv_bound hU_conv hU_open (hn_cd.of_le (by norm_num)) hn_bd

/-- **Uniform almost-sure convergence (`lem:uc_conv`)**: on a bounded convex open set `U`,
pointwise a.s. convergence, eventual $C^1$ regularity on `U` a.s., and eventual a.s. uniform
derivative bounds imply uniform a.s. convergence on `U`. -/
theorem lem_uc_conv
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_open : IsOpen U)
    {D_n : ℕ → Ω → E → ℝ} {D : E → ℝ}
    (h_pt : ∀ θ ∈ U, ∀ᵐ ω ∂P, Tendsto (fun n ↦ D_n n ω θ) atTop (𝓝 (D θ)))
    (h_cd : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ContDiffOn ℝ 1 (D_n n ω) U)
    (h_lip : ∀ᵐ ω ∂P, ∃ N : ℕ, ∃ C : ℝ, ∀ n ≥ N, ∀ θ ∈ U,
      ‖fderiv ℝ (D_n n ω) θ‖ ≤ C) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ ∈ U, |D_n n ω θ - D θ| < ε := by
  have h_diff : ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, DifferentiableOn ℝ (D_n n ω) U :=
    h_cd.mono fun _ hω ↦
      eventually_atTop.mp (hω.mono fun _ hn ↦ hn.differentiableOn (by norm_num))
  exact ae_uniform_tendsto_of_lipschitz_of_isOpen hU_bdd hU_conv hU_open h_pt h_diff h_lip

/-- Corollary of `lem_uc_conv` under C1 and C2 (`ContDiffOn ℝ 3` and `fderiv` bound). -/
theorem lem_uc_conv_of_contDiffOn
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_open : IsOpen U)
    {D_n : ℕ → Ω → E → ℝ} {D : E → ℝ}
    (h_pt : ∀ θ ∈ U, ∀ᵐ ω ∂P, Tendsto (fun n ↦ D_n n ω θ) atTop (𝓝 (D θ)))
    (h_cd : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ContDiffOn ℝ 3 (D_n n ω) U)
    (h_bound1 : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ᶠ n in atTop, ∀ θ ∈ U,
      ‖fderiv ℝ (D_n n ω) θ‖ ≤ M) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ ∈ U, |D_n n ω θ - D θ| < ε :=
  lem_uc_conv hU_bdd hU_conv hU_open h_pt
    (h_cd.mono fun _ hω ↦ hω.mono fun _ hn ↦ hn.of_le (by norm_num))
    (h_bound1.mono fun _ ⟨M, hM⟩ ↦
      let ⟨N, hN⟩ := eventually_atTop.mp hM
      ⟨N, M, hN⟩)

end UniformConvergence

/-! ### Deterministic verification steps for `asmp:general_bvm` -/

section GeneralBvMSteps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Strong consistency `θ_n → θStar` from uniform convergence on `U`, minimizers in `U`,
`θStar ∈ U ⊆ Θ`, and `U`-separation of `D`. -/
theorem tendsto_minimizer_of_uniform
    {E : Type*} [NormedAddCommGroup E]
    {Θ U : Set E} (hU_sub : U ⊆ Θ) {θStar : E} (hθ_star_U : θStar ∈ U)
    {D_n : ℕ → E → ℝ} {D : E → ℝ}
    (h_uc : ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ ∈ U, |D_n n θ - D θ| < ε)
    {θ_n : ℕ → E} (h_min : ∀ᶠ n in atTop, θ_n n ∈ U ∧ ∀ θ ∈ Θ, D_n n (θ_n n) ≤ D_n n θ)
    (h_sep_U : ∀ ε > 0, ∃ δ > 0, ∀ θ ∈ U, ε ≤ ‖θ - θStar‖ → D θStar + δ ≤ D θ) :
    Tendsto θ_n atTop (𝓝 θStar) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := h_sep_U ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (h_uc (δ / 3) (by positivity))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp h_min
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn_uc := hN₁ n ((le_max_left _ _).trans hn)
  obtain ⟨hθn_U, hθn_min⟩ := hN₂ n ((le_max_right _ _).trans hn)
  have h1 : D (θ_n n) < D_n n (θ_n n) + δ / 3 := by
    linarith [(abs_lt.mp (hn_uc (θ_n n) hθn_U)).1]
  have h2 : D_n n (θ_n n) ≤ D_n n θStar := hθn_min θStar (hU_sub hθ_star_U)
  have h3 : D_n n θStar < D θStar + δ / 3 := by
    linarith [(abs_lt.mp (hn_uc θStar hθ_star_U)).2]
  have h_lt : D (θ_n n) < D θStar + δ := by linarith
  rw [dist_eq_norm]
  by_contra! h_ge
  linarith [hδ (θ_n n) hθn_U h_ge]

/-- A global minimizer on `Θ` lying inside an open subset `U ⊆ Θ` is a local minimizer. -/
private lemma isLocalMin_of_mem_open_minOn
    {E : Type*} [TopologicalSpace E]
    {Θ U : Set E} (hU_open : IsOpen U) (hU_sub : U ⊆ Θ)
    {f : E → ℝ} {θ₀ : E} (hθ₀ : θ₀ ∈ U) (hmin : ∀ θ ∈ Θ, f θ₀ ≤ f θ) :
    IsLocalMin f θ₀ :=
  Filter.eventually_of_mem (hU_open.mem_nhds hθ₀) fun θ hθ ↦ hmin θ (hU_sub hθ)

/-- Quadratic Taylor expansion around `θ_n` with uniform cubic remainder bound on a neighborhood
of `θ_n`. -/
theorem secondOrderTaylor_around_minimizer
    {U : Set (EuclideanSpace ℝ ι)} (hU_open : IsOpen U)
    {θStar : EuclideanSpace ℝ ι} (hθ_star_U : θStar ∈ U)
    {D_n : ℕ → EuclideanSpace ℝ ι → ℝ}
    (hD_cd : ∀ᶠ n in atTop, ContDiffOn ℝ 3 (D_n n) U)
    (hD_bound3 : ∃ M : ℝ, ∀ᶠ n in atTop, ∀ θ ∈ U, ‖iteratedFDeriv ℝ 3 (D_n n) θ‖ ≤ M)
    {θ_n : ℕ → EuclideanSpace ℝ ι} (h_θ : Tendsto θ_n atTop (𝓝 θStar))
    (h_locMin : ∀ᶠ n in atTop, IsLocalMin (D_n n) (θ_n n)) :
    ∃ r > 0, ∃ C ≥ 0, ∀ᶠ n in atTop, ∀ θ ∈ Metric.ball (θ_n n) r,
      |D_n n θ - D_n n (θ_n n) -
        (1 / 2 : ℝ) * ⟪θ - θ_n n, (euclideanHessian (D_n n) (θ_n n)).toEuclideanLin
          (θ - θ_n n)⟫| ≤ C * ‖θ - θ_n n‖ ^ 3 := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open θStar hθ_star_U
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := by positivity
  obtain ⟨M, hM_bound⟩ := hD_bound3
  have h_ev_θ := h_θ.eventually (Metric.ball_mem_nhds θStar hr_pos)
  have h_ev_sub : ∀ᶠ n in atTop, Metric.ball (θ_n n) r ⊆ U := by
    filter_upwards [h_ev_θ] with n hn θ hθ
    apply hr₀_sub
    rw [Metric.mem_ball] at hθ ⊢
    exact (dist_triangle θ (θ_n n) θStar).trans_lt ((add_lt_add hθ hn).trans_eq (add_halves r₀))
  refine ⟨r, hr_pos, max M 0 / 6, by positivity, ?_⟩
  filter_upwards [hD_cd, hM_bound, h_ev_sub, h_locMin] with n hn_cd hn_M hn_sub hn_min θ hθ
  simpa only [hn_min.fderiv_eq_zero, zero_apply, sub_zero] using
    norm_sub_secondOrderTaylor_euclideanHessian_le (hn_cd.mono hn_sub)
      (fun y hy ↦ (hn_M y (hn_sub hy)).trans (le_max_left M 0)) hθ

/-- Symmetry and convergence of `euclideanHessian (D_n n) (θ_n n)` to `HStar`, together with
positive definiteness of `HStar`. -/
theorem tendsto_hessian_and_posDef_of_contDiffOn
    {U : Set (EuclideanSpace ℝ ι)} (hU_open : IsOpen U)
    {θStar : EuclideanSpace ℝ ι} (hθ_star_U : θStar ∈ U)
    {D_n : ℕ → EuclideanSpace ℝ ι → ℝ}
    (hD_cd : ∀ᶠ n in atTop, ContDiffOn ℝ 3 (D_n n) U)
    (hD_bound3 : ∃ M : ℝ, ∀ᶠ n in atTop, ∀ θ ∈ U, ‖iteratedFDeriv ℝ 3 (D_n n) θ‖ ≤ M)
    {θ_n : ℕ → EuclideanSpace ℝ ι} (h_θ : Tendsto θ_n atTop (𝓝 θStar))
    (h_locMin : ∀ᶠ n in atTop, IsLocalMin (D_n n) (θ_n n))
    {HStar : Matrix ι ι ℝ}
    (h_H_lim : Tendsto (fun n ↦ euclideanHessian (D_n n) θStar) atTop (𝓝 HStar))
    (h_H_det : IsUnit HStar.det) :
    (∀ᶠ n in atTop, (euclideanHessian (D_n n) (θ_n n)).IsSymm) ∧
    Tendsto (fun n ↦ euclideanHessian (D_n n) (θ_n n)) atTop (𝓝 HStar) ∧
    HStar.PosDef := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open θStar hθ_star_U
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := by positivity
  obtain ⟨M, hM_bound⟩ := hD_bound3
  have h_ev_θ := h_θ.eventually (Metric.ball_mem_nhds θStar hr_pos)
  have hr_ball : Metric.ball θStar r ⊆ U :=
    fun y hy ↦ hr₀_sub (Metric.ball_subset_ball (by dsimp [r]; linarith) hy)
  have h_symm : ∀ᶠ n in atTop, (euclideanHessian (D_n n) (θ_n n)).IsSymm := by
    filter_upwards [hD_cd, h_ev_θ] with n hn_cd hn_θ
    have h_cd_at := hn_cd.contDiffAt (hU_open.mem_nhds (hr_ball hn_θ))
    refine euclideanHessian_isSymm ?_
      ((h_cd_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    filter_upwards [hU_open.mem_nhds (hr_ball hn_θ)] with y hy
    exact (hn_cd.contDiffAt (hU_open.mem_nhds hy)).differentiableAt (by norm_num)
  have h_H_diff : Tendsto (fun n ↦ euclideanHessian (D_n n) (θ_n n) -
      euclideanHessian (D_n n) θStar) atTop (𝓝 0) := by
    have h_pi : Tendsto (fun n ↦ (fun i j ↦ euclideanHessian (D_n n) (θ_n n) i j -
        euclideanHessian (D_n n) θStar i j) : ℕ → ι → ι → ℝ) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
      have h_entry : ∀ᶠ n in atTop,
          |euclideanHessian (D_n n) (θ_n n) i j - euclideanHessian (D_n n) θStar i j| ≤
            max M 0 * ‖θ_n n - θStar‖ := by
        filter_upwards [hD_cd, hM_bound, h_ev_θ] with n hn_cd hn_M hn_θ
        have h_lip2 := (convex_ball θStar r).norm_image_sub_le_of_norm_fderiv_le
          (f := iteratedFDeriv ℝ 2 (D_n n))
          (fun y hy ↦ (hn_cd.contDiffAt (hU_open.mem_nhds
            (hr_ball hy))).differentiableAt_iteratedFDeriv (by norm_num))
          (fun y hy ↦ by
            rw [norm_fderiv_iteratedFDeriv]
            exact (hn_M y (hr_ball hy)).trans (le_max_left M 0))
          (Metric.mem_ball_self hr_pos) hn_θ
        let ei := EuclideanSpace.single i (1 : ℝ)
        let ej := EuclideanSpace.single j (1 : ℝ)
        rw [show euclideanHessian (D_n n) (θ_n n) i j - euclideanHessian (D_n n) θStar i j =
            (iteratedFDeriv ℝ 2 (D_n n) (θ_n n) - iteratedFDeriv ℝ 2 (D_n n) θStar) ![ei, ej] by
          simp [euclideanHessian_apply, iteratedFDeriv_two_apply, ei, ej]]
        have h_prod : ∏ k : Fin 2, ‖![ei, ej] k‖ = 1 := by
          simp [Fin.prod_univ_two, ei, ej, PiLp.norm_single]
        exact (by simpa [Real.norm_eq_abs, h_prod] using (iteratedFDeriv ℝ 2 (D_n n) (θ_n n) -
          iteratedFDeriv ℝ 2 (D_n n) θStar).le_opNorm ![ei, ej] :
            |(iteratedFDeriv ℝ 2 (D_n n) (θ_n n) -
              iteratedFDeriv ℝ 2 (D_n n) θStar) ![ei, ej]| ≤
              ‖iteratedFDeriv ℝ 2 (D_n n) (θ_n n) - iteratedFDeriv ℝ 2 (D_n n) θStar‖).trans
          h_lip2
      have h_abs := squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) h_entry (by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp h_θ).const_mul (max M 0))
      simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using h_abs)
    exact h_pi
  have h_Hn_lim : Tendsto (fun n ↦ euclideanHessian (D_n n) (θ_n n)) atTop (𝓝 HStar) := by
    rw [show (fun n ↦ euclideanHessian (D_n n) (θ_n n)) =
        fun n ↦ (euclideanHessian (D_n n) (θ_n n) - euclideanHessian (D_n n) θStar) +
          euclideanHessian (D_n n) θStar from funext fun n ↦ by ext i j; simp]
    simpa using h_H_diff.add h_H_lim
  have h_Hn_psd : ∀ᶠ n in atTop, (euclideanHessian (D_n n) (θ_n n)).PosSemidef := by
    filter_upwards [hD_cd, h_ev_θ, h_locMin] with n hn_cd hn_θ hn_min
    exact euclideanHessian_posSemidef_of_isLocalMin
      ((hn_cd.contDiffAt (hU_open.mem_nhds (hr_ball hn_θ))).of_le (by norm_num)) hn_min
  have h_H_posDef : HStar.PosDef := (Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isClosed_setOfPred_isHermitian.mem_of_tendsto h_Hn_lim (h_symm.mono fun _ h ↦ h),
      fun x ↦ ge_of_tendsto ((continuous_const.dotProduct
        (continuous_id.matrix_mulVec continuous_const)).continuousAt.tendsto.comp h_Hn_lim)
        (h_Hn_psd.mono fun _ hn ↦ hn.dotProduct_mulVec_nonneg x)⟩).posDef_iff_det_ne_zero.mpr
    h_H_det.ne_zero
  exact ⟨h_symm, h_Hn_lim, h_H_posDef⟩

/-- Global ball separation outside `θ_n` on `Θ` follows from uniform convergence on `U`,
`θ_n → θStar`, `D_n n (θ_n n) ≤ D_n n θStar`, `U`-separation of `D`, and outside-`U` separation
of `D_n`. -/
theorem separation_of_u_and_outside
    {E : Type*} [NormedAddCommGroup E]
    {Θ U : Set E} {θStar : E} (hθ_star_U : θStar ∈ U)
    {D_n : ℕ → E → ℝ} {D : E → ℝ}
    (h_uc : ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ ∈ U, |D_n n θ - D θ| < ε)
    {θ_n : ℕ → E} (h_θ : Tendsto θ_n atTop (𝓝 θStar))
    (h_min : ∀ᶠ n in atTop, D_n n (θ_n n) ≤ D_n n θStar)
    (h_sep_U : ∀ ε > 0, ∃ δ > 0, ∀ θ ∈ U, ε ≤ ‖θ - θStar‖ → D θStar + δ ≤ D θ)
    (h_sep_out : ∃ δ₀ > 0, ∀ᶠ n in atTop, ∀ θ ∈ Θ \ U, D θStar + δ₀ ≤ D_n n θ) :
    ∀ δ > 0, ∃ c > 0, ∀ᶠ n in atTop, ∀ θ ∈ Θ, δ ≤ ‖θ - θ_n n‖ →
      D_n n (θ_n n) + c ≤ D_n n θ := by
  intro δ hδ
  obtain ⟨η, hη_pos, hη⟩ := h_sep_U (δ / 2) (by positivity)
  obtain ⟨δ₀, hδ₀_pos, h_out⟩ := h_sep_out
  let c : ℝ := min (η / 3) (δ₀ / 2)
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc_pos, ?_⟩
  have h_ev_θ := h_θ.eventually (Metric.ball_mem_nhds θStar (by positivity : 0 < δ / 2))
  filter_upwards [h_uc c hc_pos, h_ev_θ, h_min, h_out] with n hn_uc hn_θ hn_min hn_out θ hθΘ hdist
  have h_dn_min : D_n n (θ_n n) < D θStar + c := by
    have h_star := (abs_lt.mp (hn_uc θStar hθ_star_U)).2
    linarith
  by_cases hθU : θ ∈ U
  · have h_dist_star : δ / 2 ≤ ‖θ - θStar‖ := by
      rw [dist_eq_norm] at hn_θ
      have h_tri := norm_sub_le (θ - θStar) (θ_n n - θStar)
      rw [show (θ - θStar) - (θ_n n - θStar) = θ - θ_n n by abel] at h_tri
      linarith
    have hD_low : D θStar + η ≤ D θ := hη θ hθU h_dist_star
    have hDn_low : D θ - c < D_n n θ := (abs_lt.mp (hn_uc θ hθU)).1 |> fun h ↦ by linarith
    have hc_le : c ≤ η / 3 := min_le_left _ _
    linarith
  · have h_out_θ : D θStar + δ₀ ≤ D_n n θ := hn_out θ ⟨hθΘ, hθU⟩
    have hc_le : c ≤ δ₀ / 2 := min_le_right _ _
    linarith

/-- When `Θ = U`, outside-`U` separation holds vacuously (`Θ \ U = ∅`). -/
theorem separation_of_u_when_eq
    {E : Type*} [NormedAddCommGroup E]
    {Θ U : Set E} (hΘ_eq : Θ = U) {θStar : E} (hθ_star_U : θStar ∈ U)
    {D_n : ℕ → E → ℝ} {D : E → ℝ}
    (h_uc : ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ ∈ U, |D_n n θ - D θ| < ε)
    {θ_n : ℕ → E} (h_θ : Tendsto θ_n atTop (𝓝 θStar))
    (h_min : ∀ᶠ n in atTop, D_n n (θ_n n) ≤ D_n n θStar)
    (h_sep_U : ∀ ε > 0, ∃ δ > 0, ∀ θ ∈ U, ε ≤ ‖θ - θStar‖ → D θStar + δ ≤ D θ) :
    ∀ δ > 0, ∃ c > 0, ∀ᶠ n in atTop, ∀ θ ∈ Θ, δ ≤ ‖θ - θ_n n‖ →
      D_n n (θ_n n) + c ≤ D_n n θ :=
  separation_of_u_and_outside hθ_star_U h_uc h_θ h_min h_sep_U
    ⟨1, zero_lt_one, Eventually.of_forall fun _ _ h ↦ absurd (hΘ_eq ▸ h.1) h.2⟩

end GeneralBvMSteps

/-! ### Repaired Generalised Bernstein–von Mises Theorem (`asmp:general_bvm`) -/

section RepairedAsmpGeneralBvM

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- **Repaired `asmp:general_bvm`**: combines C1–C5 with `U`-separation of the population limit
`D` and outside-`U` separation of `D_n` to deduce both almost-sure posterior concentration around
`θStar` and $L^1$ asymptotic normality of the $\sqrt{n}$-rescaled posterior density to
$\mathcal{N}(0, H_*^{-1})$. -/
theorem asmp_general_bvm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ U : Set (EuclideanSpace ℝ ι)} (hΘ : MeasurableSet Θ) (hU_sub : U ⊆ Θ)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_open : IsOpen U)
    {π : EuclideanSpace ℝ ι → ℝ} (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_supp : ∀ θ ∉ Θ, π θ = 0)
    (hπ_int : Integrable π volume) {θStar : EuclideanSpace ℝ ι} (hθ_star_U : θStar ∈ U)
    (hπ_cont : ContinuousAt π θStar) (hπ_pos : 0 < π θStar)
    {D_n : ℕ → Ω → EuclideanSpace ℝ ι → ℝ} {D : EuclideanSpace ℝ ι → ℝ}
    (hD_meas : ∀ᵐ ω ∂P, ∀ n, AEStronglyMeasurable (D_n n ω) (volume.restrict Θ))
    (hD_pt : ∀ θ ∈ U, ∀ᵐ ω ∂P, Tendsto (fun n ↦ D_n n ω θ) atTop (𝓝 (D θ)))
    (hD_cd : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ContDiffOn ℝ 3 (D_n n ω) U)
    (hD_bound1 : ∀ᵐ ω ∂P, ∃ M₁ : ℝ, ∀ᶠ n in atTop, ∀ θ ∈ U, ‖fderiv ℝ (D_n n ω) θ‖ ≤ M₁)
    (hD_bound3 : ∀ᵐ ω ∂P, ∃ M₃ : ℝ, ∀ᶠ n in atTop, ∀ θ ∈ U,
      ‖iteratedFDeriv ℝ 3 (D_n n ω) θ‖ ≤ M₃)
    {θ_n : ℕ → Ω → EuclideanSpace ℝ ι}
    (h_min : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, θ_n n ω ∈ U ∧ ∀ θ ∈ Θ, D_n n ω (θ_n n ω) ≤ D_n n ω θ)
    (h_sep_U : ∀ ε > 0, ∃ δ > 0, ∀ θ ∈ U, ε ≤ ‖θ - θStar‖ → D θStar + δ ≤ D θ)
    (h_sep_out : ∃ δ₀ > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ θ ∈ Θ \ U, D θStar + δ₀ ≤ D_n n ω θ)
    {HStar : Matrix ι ι ℝ}
    (h_H_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ euclideanHessian (D_n n ω) θStar) atTop (𝓝 HStar))
    (h_H_det : IsUnit HStar.det) :
    ∀ᵐ ω ∂P,
      (∀ ε > 0, Tendsto (fun n : ℕ ↦
        (gibbsPosterior (volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ)))
          (fun θ ↦ (n : ℝ) * D_n n ω θ)).real (Metric.ball θStar ε)) atTop (𝓝 1)) ∧
      Tendsto (fun n : ℕ ↦ ∫ u : EuclideanSpace ℝ ι,
        |rescaledGibbsDensity (volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ))) π
          (fun θ ↦ (n : ℝ) * D_n n ω θ) (θ_n n ω) (√(n : ℝ)) u -
          TauCeti.Probability.multivariateGaussianPDFReal 0 HStar⁻¹ u| ∂volume)
        atTop (𝓝 0) := by
  have h_uc := lem_uc_conv_of_contDiffOn hU_bdd hU_conv hU_open hD_pt hD_cd hD_bound1
  obtain ⟨δ₀, hδ₀_pos, h_out⟩ := h_sep_out
  filter_upwards [h_uc, hD_meas, hD_cd, hD_bound3, h_min, h_out, h_H_lim]
    with ω hω_uc hω_meas hω_cd hω_b3 hω_min hω_out hω_H
  have hω_θ : Tendsto (fun n ↦ θ_n n ω) atTop (𝓝 θStar) :=
    tendsto_minimizer_of_uniform hU_sub hθ_star_U hω_uc hω_min h_sep_U
  have hω_locMin : ∀ᶠ n in atTop, IsLocalMin (D_n n ω) (θ_n n ω) :=
    hω_min.mono fun _ hn ↦ isLocalMin_of_mem_open_minOn hU_open hU_sub hn.1 hn.2
  have hω_min_star : ∀ᶠ n in atTop, D_n n ω (θ_n n ω) ≤ D_n n ω θStar :=
    hω_min.mono fun _ hn ↦ hn.2 θStar (hU_sub hθ_star_U)
  have hω_sep : ∀ δ > 0, ∃ c > 0, ∀ᶠ n in atTop, ∀ θ ∈ Θ, δ ≤ ‖θ - θ_n n ω‖ →
      D_n n ω (θ_n n ω) + c ≤ D_n n ω θ :=
    separation_of_u_and_outside hθ_star_U hω_uc hω_θ hω_min_star h_sep_U ⟨δ₀, hδ₀_pos, hω_out⟩
  exact tendsto_gibbsPosterior_and_rescaledDensity_of_contDiffOn
    hΘ hU_open hπ_nn hπ_supp hπ_int hθ_star_U hπ_cont hπ_pos
    hω_meas hω_cd hω_b3 hω_θ hω_locMin hω_H h_H_det hω_sep

/-- **Case `Θ = U` of `asmp:general_bvm`**: when `Θ = U`, outside-`U` separation is vacuous
(`Θ \ U = ∅`), so `U`-separation alone suffices together with C1–C5. -/
theorem asmp_general_bvm_of_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ U : Set (EuclideanSpace ℝ ι)} (hΘ_eq : Θ = U)
    (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U) (hU_open : IsOpen U)
    {π : EuclideanSpace ℝ ι → ℝ} (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_supp : ∀ θ ∉ Θ, π θ = 0)
    (hπ_int : Integrable π volume) {θStar : EuclideanSpace ℝ ι} (hθ_star_U : θStar ∈ U)
    (hπ_cont : ContinuousAt π θStar) (hπ_pos : 0 < π θStar)
    {D_n : ℕ → Ω → EuclideanSpace ℝ ι → ℝ} {D : EuclideanSpace ℝ ι → ℝ}
    (hD_meas : ∀ᵐ ω ∂P, ∀ n, AEStronglyMeasurable (D_n n ω) (volume.restrict Θ))
    (hD_pt : ∀ θ ∈ U, ∀ᵐ ω ∂P, Tendsto (fun n ↦ D_n n ω θ) atTop (𝓝 (D θ)))
    (hD_cd : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ContDiffOn ℝ 3 (D_n n ω) U)
    (hD_bound1 : ∀ᵐ ω ∂P, ∃ M₁ : ℝ, ∀ᶠ n in atTop, ∀ θ ∈ U, ‖fderiv ℝ (D_n n ω) θ‖ ≤ M₁)
    (hD_bound3 : ∀ᵐ ω ∂P, ∃ M₃ : ℝ, ∀ᶠ n in atTop, ∀ θ ∈ U,
      ‖iteratedFDeriv ℝ 3 (D_n n ω) θ‖ ≤ M₃)
    {θ_n : ℕ → Ω → EuclideanSpace ℝ ι}
    (h_min : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, θ_n n ω ∈ U ∧ ∀ θ ∈ Θ, D_n n ω (θ_n n ω) ≤ D_n n ω θ)
    (h_sep_U : ∀ ε > 0, ∃ δ > 0, ∀ θ ∈ U, ε ≤ ‖θ - θStar‖ → D θStar + δ ≤ D θ)
    {HStar : Matrix ι ι ℝ}
    (h_H_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ euclideanHessian (D_n n ω) θStar) atTop (𝓝 HStar))
    (h_H_det : IsUnit HStar.det) :
    ∀ᵐ ω ∂P,
      (∀ ε > 0, Tendsto (fun n : ℕ ↦
        (gibbsPosterior (volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ)))
          (fun θ ↦ (n : ℝ) * D_n n ω θ)).real (Metric.ball θStar ε)) atTop (𝓝 1)) ∧
      Tendsto (fun n : ℕ ↦ ∫ u : EuclideanSpace ℝ ι,
        |rescaledGibbsDensity (volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ))) π
          (fun θ ↦ (n : ℝ) * D_n n ω θ) (θ_n n ω) (√(n : ℝ)) u -
          TauCeti.Probability.multivariateGaussianPDFReal 0 HStar⁻¹ u| ∂volume)
        atTop (𝓝 0) :=
  asmp_general_bvm (hΘ_eq ▸ hU_open.measurableSet) hΘ_eq.ge hU_bdd hU_conv hU_open
    hπ_nn hπ_supp hπ_int hθ_star_U hπ_cont hπ_pos hD_meas hD_pt hD_cd hD_bound1 hD_bound3
    h_min h_sep_U ⟨1, zero_lt_one, Eventually.of_forall fun _ ↦ Eventually.of_forall
      fun _ _ h ↦ absurd (hΘ_eq ▸ h.1) h.2⟩ h_H_lim h_H_det

end RepairedAsmpGeneralBvM

/-! ### Formalization Note Item 2 Counterexamples (`supplement_text.tex:358-381, 564-568, 637-641,
648`) -/

section Counterexamples

section Line1DHelpers

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private lemma e1_inner_self_eq (θ : E1) : ⟪θ, θ⟫ = (θ 0) ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, sq]

private lemma e1_norm_sq_eq (θ : E1) : ‖θ‖ ^ 2 = (θ 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, e1_inner_self_eq]

private lemma e1_norm_eq_abs (θ : E1) : ‖θ‖ = |θ 0| := by
  rw [← Real.sqrt_sq (norm_nonneg θ), e1_norm_sq_eq, Real.sqrt_sq_eq_abs]

private lemma contDiff_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiff ℝ (⊤ : ℕ∞) (fun θ : E ↦ ⟪θ, θ⟫) :=
  contDiff_id.inner ℝ contDiff_id

private lemma norm_iteratedFDeriv_bounded_on_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (r : ℝ)
    (s : ℕ) : ∃ M : ℝ, ∀ θ ∈ Metric.ball (0 : E) r, ‖iteratedFDeriv ℝ s f θ‖ ≤ M := by
  have h_cont : Continuous (fun θ : E ↦ ‖iteratedFDeriv ℝ s f θ‖) :=
    (hf.continuous_iteratedFDeriv (m := s) (by simp)).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) (max r 0)).bddAbove_image h_cont.continuousOn
  refine ⟨M, fun θ hθ ↦ hM ⟨θ, Metric.mem_closedBall.mpr ?_, rfl⟩⟩
  rw [Metric.mem_ball] at hθ
  exact hθ.le.trans (le_max_left r 0)

private lemma norm_fderiv_bounded_on_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (r : ℝ) :
    ∃ M : ℝ, ∀ θ ∈ Metric.ball (0 : E) r, ‖fderiv ℝ f θ‖ ≤ M := by
  obtain ⟨M, hM⟩ := norm_iteratedFDeriv_bounded_on_ball hf r 1
  exact ⟨M, fun θ hθ ↦ by simpa only [norm_iteratedFDeriv_one] using hM θ hθ⟩

private lemma e1_hessian_eq_of_line_deriv {f : E1 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {φ' : ℝ → ℝ} {h : ℝ}
    (h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (s • EuclideanSpace.single 0 (1 : ℝ))) (φ' t) t)
    (h2 : HasDerivAt φ' h 0) :
    euclideanHessian f 0 = Matrix.of (fun _ _ : Fin 1 ↦ h) := by
  let e₀ : E1 := EuclideanSpace.single 0 (1 : ℝ)
  have h_line : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s • e₀) e₀ t := fun t ↦ by
    simpa using (hasDerivAt_id t).smul_const e₀
  have h_eq : φ' = fun t ↦ fderiv ℝ f (t • e₀) e₀ := by
    ext t
    have h_chain := (hf.differentiable (by simp) (t • e₀)).hasFDerivAt.comp_hasDerivAt t
      (h_line t)
    exact (h1 t).unique h_chain
  have h_f2 : DifferentiableAt ℝ (fderiv ℝ f) ((0 : ℝ) • e₀) := by
    rw [zero_smul]
    exact (hf.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h_deriv2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (t • e₀) e₀)
      (fderiv ℝ (fderiv ℝ f) 0 e₀ e₀) 0 := by
    simpa [Function.comp_def, zero_smul] using
      (((ContinuousLinearMap.apply ℝ ℝ e₀).hasFDerivAt.comp ((0 : ℝ) • e₀)
        h_f2.hasFDerivAt).comp_hasDerivAt 0 (h_line 0))
  have h_val : fderiv ℝ (fderiv ℝ f) 0 e₀ e₀ = h :=
    h_deriv2.unique (h_eq ▸ h2)
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j, euclideanHessian_apply]
  exact h_val

private lemma gibbsPosterior_ball_real_eq {π D : E1 → ℝ}
    (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_meas : Measurable π) (hD_meas : Measurable D)
    (hL_int : ∀ n : ℕ, Integrable (fun θ ↦ Real.exp (-(n : ℝ) * D θ) * π θ) volume)
    (hZ_pos : ∀ n : ℕ, 0 < ∫ θ : E1, Real.exp (-(n : ℝ) * D θ) * π θ ∂volume)
    (n : ℕ) {r : ℝ} :
    (gibbsPosterior (volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ)))
      (fun θ ↦ (n : ℝ) * D θ)).real (Metric.ball 0 r) =
      (∫ θ in Metric.ball (0 : E1) r, Real.exp (-(n : ℝ) * D θ) * π θ ∂volume) /
        (∫ θ : E1, Real.exp (-(n : ℝ) * D θ) * π θ ∂volume) := by
  let ψ₀ := volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ))
  let Φ : E1 → ℝ := fun θ ↦ (n : ℝ) * D θ
  have hZ_eq : gibbsPartition ψ₀ Φ = ∫ θ : E1, Real.exp (-(n : ℝ) * D θ) * π θ ∂volume := by
    rw [gibbsPartition_eq_integral, TauCeti.Probability.integral_withDensity_ofReal
      hπ_meas.aemeasurable (ae_of_all _ hπ_nn)]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ by simp [Φ, smul_eq_mul, mul_comm])
  have h_dens_nn : ∀ θ, 0 ≤ gibbsDensity ψ₀ Φ θ := fun θ ↦ by
    rw [gibbsDensity_apply, hZ_eq]
    exact mul_nonneg (inv_nonneg.mpr (hZ_pos n).le) (Real.exp_nonneg _)
  have h_eq_integrand : (fun θ ↦ gibbsDensity ψ₀ Φ θ * π θ) =
      fun θ ↦ (gibbsPartition ψ₀ Φ)⁻¹ * (Real.exp (-(n : ℝ) * D θ) * π θ) :=
    funext fun θ ↦ by simp [gibbsDensity_apply, Φ, neg_mul, mul_assoc]
  have h_dens_meas : Measurable (fun θ ↦ ENNReal.ofReal (gibbsDensity ψ₀ Φ θ)) :=
    (measurable_gibbsDensity ψ₀ (measurable_const.mul hD_meas)).ennreal_ofReal
  have h_post_eq : (gibbsPosterior ψ₀ Φ).real (Metric.ball 0 r) =
      (∫ θ in Metric.ball (0 : E1) r, gibbsDensity ψ₀ Φ θ * π θ ∂volume) := by
    rw [Measure.real_def, gibbsPosterior_apply ψ₀ Φ Metric.isOpen_ball.measurableSet,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hπ_meas.ennreal_ofReal h_dens_meas
        Metric.isOpen_ball.measurableSet]
    simp only [Pi.mul_apply]
    rw [show (fun θ ↦ ENNReal.ofReal (π θ) * ENNReal.ofReal (gibbsDensity ψ₀ Φ θ)) =
        fun θ ↦ ENNReal.ofReal (gibbsDensity ψ₀ Φ θ * π θ) from funext fun θ ↦ by
      rw [mul_comm, ← ENNReal.ofReal_mul (h_dens_nn θ)]]
    have h_int_prod :
        IntegrableOn (fun θ ↦ gibbsDensity ψ₀ Φ θ * π θ) (Metric.ball 0 r) volume := by
      rw [h_eq_integrand]; exact ((hL_int n).const_mul _).integrableOn
    have h_nn_prod : 0 ≤ᵐ[volume.restrict (Metric.ball 0 r)]
        (fun θ ↦ gibbsDensity ψ₀ Φ θ * π θ) :=
      ae_of_all _ fun θ ↦ mul_nonneg (h_dens_nn θ) (hπ_nn θ)
    rw [← ofReal_integral_eq_lintegral_ofReal h_int_prod h_nn_prod, ENNReal.toReal_ofReal
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun θ _ ↦
        mul_nonneg (h_dens_nn θ) (hπ_nn θ))]
  rw [h_post_eq, h_eq_integrand, integral_const_mul, hZ_eq, div_eq_inv_mul]

private lemma tendsto_inv_sqrt_sqrt_nat :
    Tendsto (fun n : ℕ ↦ (√(√(n : ℝ)))⁻¹) atTop (𝓝 0) := by
  have h_sqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm
  have h_q : Tendsto (fun n : ℕ ↦ √(√(n : ℝ))) atTop atTop :=
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)).comp h_sqrt).congr
      fun n ↦ (Real.sqrt_eq_rpow (√(n : ℝ))).symm
  exact tendsto_inv_atTop_zero.comp h_q

private lemma e1_sqrt_sqrt_pow_four {n : ℕ} (hn : 1 ≤ n) : √(√(n : ℝ)) ^ 4 = (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  calc √(√(n : ℝ)) ^ 4 = (√(√(n : ℝ)) ^ 2) ^ 2 := by ring
    _ = (√(n : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
    _ = (n : ℝ) := Real.sq_sqrt hn_pos.le

private lemma e1_sqrt_sqrt_ratio {n : ℕ} (hn : 1 ≤ n) :
    √(√(n : ℝ)) / √(n : ℝ) = (√(√(n : ℝ)))⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h_q_pos : 0 < √(√(n : ℝ)) := Real.sqrt_pos.mpr hsqrt_pos
  have h_a_sq : √(√(n : ℝ)) ^ 2 = √(n : ℝ) := Real.sq_sqrt hsqrt_pos.le
  rw [div_eq_iff hsqrt_pos.ne']
  calc √(√(n : ℝ)) = (√(√(n : ℝ)))⁻¹ * √(√(n : ℝ)) ^ 2 := by field_simp [h_q_pos.ne']
    _ = (√(√(n : ℝ)))⁻¹ * √(n : ℝ) := congrArg ((√(√(n : ℝ)))⁻¹ * ·) h_a_sq

private lemma e1_integrable_exp_neg_mul {π D : E1 → ℝ} (n : ℕ)
    (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_int : Integrable π volume) (hπ_meas : Measurable π)
    (hD_nn : ∀ θ, 0 ≤ D θ) (hD_meas : Measurable D) :
    Integrable (fun θ ↦ Real.exp (-(n : ℝ) * D θ) * π θ) volume := by
  refine hπ_int.mono' (((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).measurable.comp hD_meas).aestronglyMeasurable.mul
    hπ_meas.aestronglyMeasurable) (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hπ_nn θ))]
  have h_exp_le : Real.exp (-(n : ℝ) * D θ) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (hD_nn θ))
  exact mul_le_of_le_one_left (hπ_nn θ) h_exp_le

private lemma e1_setIntegral_ball_le_gaussian {π D : E1 → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {r c : ℝ} (hc : 0 < c)
    (hL_int : Integrable (fun θ ↦ Real.exp (-(n : ℝ) * D θ) * π θ) volume)
    (h_le : ∀ θ ∈ Metric.ball (0 : E1) r,
      Real.exp (-(n : ℝ) * D θ) * π θ ≤ Real.exp (-((n : ℝ) * c) * (θ 0) ^ 2)) :
    ∫ θ in Metric.ball (0 : E1) r, Real.exp (-(n : ℝ) * D θ) * π θ ∂volume ≤
      √(Real.pi / c) / √(n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h_gauss_int : Integrable (fun θ : E1 ↦ Real.exp (-((n : ℝ) * c) * (θ 0) ^ 2)) volume :=
    (TauCeti.volume_preserving_euclideanSpace_proj (ι := Fin 1) (0 : Fin 1))
      |>.integrable_comp_of_integrable (integrable_exp_neg_mul_sq (b := (n : ℝ) * c)
        (by positivity))
  have h_mono : ∫ θ in Metric.ball (0 : E1) r, Real.exp (-(n : ℝ) * D θ) * π θ ∂volume ≤
      ∫ θ in Metric.ball (0 : E1) r, Real.exp (-((n : ℝ) * c) * (θ 0) ^ 2) ∂volume :=
    setIntegral_mono_on hL_int.integrableOn h_gauss_int.integrableOn
      Metric.isOpen_ball.measurableSet h_le
  refine h_mono.trans <| (setIntegral_le_integral h_gauss_int
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).trans_eq ?_
  have h_eq_line := TauCeti.setIntegral_comp_euclideanSpace_proj_preimage
    (fun t : ℝ ↦ Real.exp (-((n : ℝ) * c) * t ^ 2)) Set.univ (0 : Fin 1)
  simp only [Set.preimage_univ, Measure.restrict_univ] at h_eq_line
  rw [h_eq_line, integral_gaussian ((n : ℝ) * c),
    show Real.pi / ((n : ℝ) * c) = (Real.pi / c) / (n : ℝ) by ring,
    Real.sqrt_div (by positivity)]

private lemma e1_integral_ge_of_Icc {π D : E1 → ℝ} {n : ℕ} {a b m : ℝ} (hab : a ≤ b)
    (hL_int : Integrable (fun θ ↦ Real.exp (-(n : ℝ) * D θ) * π θ) volume)
    (h_nn : ∀ θ, 0 ≤ Real.exp (-(n : ℝ) * D θ) * π θ)
    (h_ge : ∀ θ : E1, θ 0 ∈ Set.Icc a b → m ≤ Real.exp (-(n : ℝ) * D θ) * π θ) :
    (b - a) * m ≤ ∫ θ : E1, Real.exp (-(n : ℝ) * D θ) * π θ ∂volume := by
  let S : Set E1 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ⁻¹' Set.Icc a b
  have h_mp := TauCeti.volume_preserving_euclideanSpace_proj (ι := Fin 1) (0 : Fin 1)
  have hS_meas : MeasurableSet S :=
    measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have h_vol : volume.real S = b - a := by
    rw [Measure.real_def, h_mp.measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have h_const_le : ∫ _ in S, m ∂volume ≤
      ∫ θ in S, Real.exp (-(n : ℝ) * D θ) * π θ ∂volume :=
    setIntegral_mono_on (integrableOn_const (hs := by
      rw [h_mp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top.ne)) hL_int.integrableOn hS_meas fun θ hθ ↦ h_ge θ hθ
  rw [setIntegral_const, h_vol, smul_eq_mul] at h_const_le
  exact h_const_le.trans (setIntegral_le_integral hL_int (ae_of_all _ h_nn))

end Line1DHelpers

/-! #### Counterexample A: non-separated `Θ \ U` with heavy-tailed prior -/

section CounterexampleA

/-- Prior density for Counterexample A: heavy-tailed Cauchy-type density `(1 + ⟪θ, θ⟫)⁻¹`. -/
noncomputable def counterexampleAPrior (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 + ⟪θ, θ⟫)⁻¹

/-- Unfolding equation for `counterexampleAPrior`. -/
theorem counterexampleAPrior_def :
    counterexampleAPrior = fun θ : EuclideanSpace ℝ (Fin 1) ↦ (1 + ⟪θ, θ⟫)⁻¹ := by rfl

/-- Pointwise evaluation of `counterexampleAPrior`. -/
@[simp, grind =]
theorem counterexampleAPrior_apply (θ : EuclideanSpace ℝ (Fin 1)) :
    counterexampleAPrior θ = (1 + ⟪θ, θ⟫)⁻¹ := by rfl

/-- Loss function for Counterexample A: `⟪θ, θ⟫ / (1 + ⟪θ, θ⟫ ^ 3)`. -/
noncomputable def counterexampleALoss (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ⟪θ, θ⟫ / (1 + ⟪θ, θ⟫ ^ 3)

/-- Unfolding equation for `counterexampleALoss`. -/
theorem counterexampleALoss_def :
    counterexampleALoss = fun θ : EuclideanSpace ℝ (Fin 1) ↦ ⟪θ, θ⟫ / (1 + ⟪θ, θ⟫ ^ 3) := by
  rfl

/-- Pointwise evaluation of `counterexampleALoss`. -/
@[simp, grind =]
theorem counterexampleALoss_apply (θ : EuclideanSpace ℝ (Fin 1)) :
    counterexampleALoss θ = ⟪θ, θ⟫ / (1 + ⟪θ, θ⟫ ^ 3) := by rfl

private lemma counterexampleA_prior_nonneg (θ : E1) : 0 ≤ counterexampleAPrior θ :=
  inv_nonneg.mpr (add_nonneg zero_le_one real_inner_self_nonneg)

private lemma counterexampleA_loss_nonneg (θ : E1) : 0 ≤ counterexampleALoss θ :=
  div_nonneg real_inner_self_nonneg (add_nonneg zero_le_one (pow_nonneg real_inner_self_nonneg 3))

private lemma counterexampleA_prior_integrable : Integrable counterexampleAPrior volume := by
  have h_comp : Integrable (fun θ : E1 ↦ (1 + (θ 0) ^ 2)⁻¹) volume :=
    (TauCeti.volume_preserving_euclideanSpace_proj (ι := Fin 1) (0 : Fin 1))
      |>.integrable_comp_of_integrable integrable_inv_one_add_sq
  exact h_comp.congr (ae_of_all _ fun θ ↦ by rw [counterexampleAPrior_apply, e1_inner_self_eq])

private lemma counterexampleA_loss_contDiff : ContDiff ℝ (⊤ : ℕ∞) counterexampleALoss :=
  contDiff_inner_self.div (contDiff_const.add (contDiff_inner_self.pow 3)) fun _ ↦
    (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg real_inner_self_nonneg 3)).ne'

private lemma counterexampleA_prior_contDiff : ContDiff ℝ (⊤ : ℕ∞) counterexampleAPrior :=
  (contDiff_const.add contDiff_inner_self).inv fun _ ↦
    (add_pos_of_pos_of_nonneg zero_lt_one real_inner_self_nonneg).ne'

private lemma counterexampleA_hessian :
    euclideanHessian counterexampleALoss 0 = Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ)) := by
  let e₀ : E1 := EuclideanSpace.single 0 (1 : ℝ)
  have h_line_eq : (fun s : ℝ ↦ counterexampleALoss (s • e₀)) =
      fun s : ℝ ↦ s ^ 2 / (1 + s ^ 6) := by
    ext s
    rw [counterexampleALoss_apply, e1_inner_self_eq]
    simp [e₀, PiLp.smul_apply, smul_eq_mul]
    ring
  let φ' : ℝ → ℝ := fun t ↦ (2 * t - 4 * t ^ 7) / (1 + t ^ 6) ^ 2
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ counterexampleALoss (s • e₀)) (φ' t) t := by
    intro t
    rw [h_line_eq]
    have h_den_ne : 1 + t ^ 6 ≠ 0 := by positivity
    have h_num : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h_den : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 6) (6 * t ^ 5) t := by
      simpa using (hasDerivAt_pow 6 t).const_add 1
    convert h_num.div h_den h_den_ne using 1
    dsimp [φ']; ring
  have h2 : HasDerivAt φ' 2 0 := by
    have h_num : HasDerivAt (fun t : ℝ ↦ 2 * t - 4 * t ^ 7) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).fun_sub
        ((hasDerivAt_pow 7 (0 : ℝ)).const_mul 4)
    have h_den : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 6) ^ 2) 0 0 := by
      simpa using ((hasDerivAt_pow 6 (0 : ℝ)).const_add 1).fun_pow 2
    convert h_num.div h_den (by norm_num : (1 + (0 : ℝ) ^ 6) ^ 2 ≠ 0) using 1
    norm_num
  exact e1_hessian_eq_of_line_deriv counterexampleA_loss_contDiff h1 h2

/-- Counterexample A satisfies all literal conditions C1–C5 of `asmp:general_bvm` AND
`U`-separation on `U = Metric.ball 0 1` with `Θ = Set.univ`, yet outside-`U` separation fails. -/
theorem counterexampleA_satisfies_C1_to_C5_and_U_sep :
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let D_n : ℕ → Unit → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ counterexampleALoss
    let P : Measure Unit := Measure.dirac ()
    let HStar : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ 2)
    MeasurableSet Θ ∧ U ⊆ Θ ∧ Bornology.IsBounded U ∧ Convex ℝ U ∧ IsOpen U ∧
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ U ∧
    (∀ θ, 0 ≤ counterexampleAPrior θ) ∧ (∀ θ ∉ Θ, counterexampleAPrior θ = 0) ∧
    Integrable counterexampleAPrior volume ∧ ContinuousAt counterexampleAPrior 0 ∧
    0 < counterexampleAPrior 0 ∧
    (∀ᵐ ω ∂P, ∀ n, AEStronglyMeasurable (D_n n ω) (volume.restrict Θ)) ∧
    (∀ θ ∈ U, ∀ᵐ ω ∂P, Tendsto (fun n ↦ D_n n ω θ) atTop (𝓝 (counterexampleALoss θ))) ∧
    (∀ᵐ ω ∂P, ∀ᶠ n in atTop, ContDiffOn ℝ 3 (D_n n ω) U) ∧
    (∀ᵐ ω ∂P, ∃ M₁, ∀ᶠ n in atTop, ∀ θ ∈ U, ‖fderiv ℝ (D_n n ω) θ‖ ≤ M₁) ∧
    (∀ᵐ ω ∂P, ∃ M₂, ∀ᶠ n in atTop, ∀ θ ∈ U, ‖iteratedFDeriv ℝ 2 (D_n n ω) θ‖ ≤ M₂) ∧
    (∀ᵐ ω ∂P, ∃ M₃, ∀ᶠ n in atTop, ∀ θ ∈ U, ‖iteratedFDeriv ℝ 3 (D_n n ω) θ‖ ≤ M₃) ∧
    (∀ θ ∈ Θ, counterexampleALoss 0 ≤ counterexampleALoss θ) ∧
    (∀ θ ∈ Θ, counterexampleALoss θ = counterexampleALoss 0 → θ = 0) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ θ ∈ U, ε ≤ ‖θ - 0‖ →
      counterexampleALoss 0 + δ ≤ counterexampleALoss θ) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ euclideanHessian (D_n n ω) 0) atTop (𝓝 HStar)) ∧
    IsUnit HStar.det ∧
    (∀ δ > 0, ∃ θ ∈ Θ \ U, counterexampleALoss θ < counterexampleALoss 0 + δ) := by
  refine ⟨MeasurableSet.univ, Set.subset_univ _, Metric.isBounded_ball, convex_ball 0 1,
    Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one, counterexampleA_prior_nonneg,
    fun _ h ↦ absurd (Set.mem_univ _) h, counterexampleA_prior_integrable,
    counterexampleA_prior_contDiff.continuous.continuousAt, by simp, ?_, ?_, ?_, ?_, ?_, ?_,
    fun θ _ ↦ ?_, fun θ _ hθ ↦ ?_, fun ε hε ↦ ?_, ?_, ?_, fun δ hδ ↦ ?_⟩
  · exact ae_of_all _ fun _ _ ↦ counterexampleA_loss_contDiff.continuous.aestronglyMeasurable
  · exact fun _ _ ↦ ae_of_all _ fun _ ↦ tendsto_const_nhds
  · exact ae_of_all _ fun _ ↦ Eventually.of_forall fun _ ↦
      (counterexampleA_loss_contDiff.of_le (by simp)).contDiffOn
  · obtain ⟨M₁, hM₁⟩ := norm_fderiv_bounded_on_ball counterexampleA_loss_contDiff 1
    exact ae_of_all _ fun _ ↦ ⟨M₁, Eventually.of_forall fun _ ↦ hM₁⟩
  · obtain ⟨M₂, hM₂⟩ := norm_iteratedFDeriv_bounded_on_ball counterexampleA_loss_contDiff 1 2
    exact ae_of_all _ fun _ ↦ ⟨M₂, Eventually.of_forall fun _ ↦ hM₂⟩
  · obtain ⟨M₃, hM₃⟩ := norm_iteratedFDeriv_bounded_on_ball counterexampleA_loss_contDiff 1 3
    exact ae_of_all _ fun _ ↦ ⟨M₃, Eventually.of_forall fun _ ↦ hM₃⟩
  · rw [show counterexampleALoss 0 = 0 by simp]
    exact counterexampleA_loss_nonneg θ
  · simp only [counterexampleALoss_apply, inner_zero_left, zero_pow (by decide : 3 ≠ 0),
      add_zero, zero_div] at hθ
    have h_den : 0 < 1 + ⟪θ, θ⟫ ^ 3 := by
      have : 0 ≤ ⟪θ, θ⟫ := real_inner_self_nonneg; positivity
    exact inner_self_eq_zero.mp ((div_eq_zero_iff.mp hθ).resolve_right h_den.ne')
  · refine ⟨min (ε ^ 2 / 2) 1, lt_min (by positivity) zero_lt_one, fun θ hθU hεθ ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hθU
    rw [sub_zero] at hεθ
    have h_in_nn : 0 ≤ ⟪θ, θ⟫ := real_inner_self_nonneg
    have h_in_lt : ⟪θ, θ⟫ < 1 := by
      rw [real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg θ]
    have h_den_le : 1 + ⟪θ, θ⟫ ^ 3 ≤ 2 := by nlinarith [sq_nonneg ⟪θ, θ⟫]
    have h_in_ge : ε ^ 2 ≤ ⟪θ, θ⟫ := by
      rw [real_inner_self_eq_norm_sq]; exact pow_le_pow_left₀ hε.le hεθ 2
    rw [show counterexampleALoss 0 = 0 by simp, zero_add, counterexampleALoss_apply]
    exact (min_le_left _ _).trans <| (div_le_div_of_nonneg_right h_in_ge (by norm_num)).trans <|
      div_le_div_of_nonneg_left h_in_nn (by positivity) h_den_le
  · exact ae_of_all _ fun _ ↦ by simp [counterexampleA_hessian]
  · rw [Matrix.det_unique]; norm_num
  · let t : ℝ := max 2 (1 / δ + 1)
    have ht_ge : 2 ≤ t := le_max_left _ _
    let θ : E1 := t • EuclideanSpace.single 0 (1 : ℝ)
    refine ⟨θ, ⟨Set.mem_univ _, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, e1_norm_eq_abs]
      simp [θ, PiLp.smul_apply, smul_eq_mul]
      linarith [abs_of_nonneg (by linarith : 0 ≤ t)]
    · have ht_pos : 0 < t := by linarith
      have ht_ge_inv : 1 / δ < t := by linarith [le_max_right 2 (1 / δ + 1)]
      have hθ_in : ⟪θ, θ⟫ = t ^ 2 := by
        rw [e1_inner_self_eq]; simp [θ, PiLp.smul_apply, smul_eq_mul]
      rw [show counterexampleALoss 0 = 0 by simp, zero_add, counterexampleALoss_apply, hθ_in]
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      have h1 : t ^ 2 / (1 + (t ^ 2) ^ 3) < t ^ 2 / (t ^ 2) ^ 3 :=
        div_lt_div_of_pos_left ht2_pos (by positivity) (by linarith)
      have h2 : t ^ 2 / (t ^ 2) ^ 3 = (t ^ 4)⁻¹ := by field_simp [ht_pos.ne']
      have h3 : (t ^ 4)⁻¹ < t⁻¹ :=
        inv_strictAnti₀ ht_pos (by nlinarith [show 4 ≤ t ^ 2 by nlinarith])
      have h4 : t⁻¹ < δ := (inv_lt_comm₀ ht_pos hδ).mpr (by simpa [one_div] using ht_ge_inv)
      linarith

/-- In Counterexample A, the posterior mass on `Metric.ball 0 1` converges to `0` (`≠ 1`),
refuting literal `asmp:general_bvm` when outside-`U` separation fails. -/
theorem counterexampleA_posterior_ball_tendsto_zero :
    Tendsto (fun n : ℕ ↦
      (gibbsPosterior (volume.withDensity (fun θ ↦ ENNReal.ofReal (counterexampleAPrior θ)))
        (fun θ ↦ (n : ℝ) * counterexampleALoss θ)).real (Metric.ball 0 1))
      atTop (𝓝 0) := by
  have hL_int : ∀ n : ℕ,
      Integrable (fun θ ↦ Real.exp (-(n : ℝ) * counterexampleALoss θ) *
        counterexampleAPrior θ) volume := fun n ↦
    e1_integrable_exp_neg_mul n counterexampleA_prior_nonneg counterexampleA_prior_integrable
      counterexampleA_prior_contDiff.continuous.measurable counterexampleA_loss_nonneg
      counterexampleA_loss_contDiff.continuous.measurable
  have hZ_pos : ∀ n : ℕ, 0 < ∫ θ : E1,
      Real.exp (-(n : ℝ) * counterexampleALoss θ) * counterexampleAPrior θ ∂volume := fun n ↦ by
    refine (integral_pos_iff_support_of_nonneg (fun θ ↦ mul_nonneg (Real.exp_nonneg _)
      (counterexampleA_prior_nonneg θ)) (hL_int n)).mpr ?_
    rw [show Function.support (fun θ : E1 ↦ Real.exp (-(n : ℝ) * counterexampleALoss θ) *
        counterexampleAPrior θ) = Set.univ from Set.eq_univ_of_forall fun θ ↦ by
      simp only [Function.mem_support, ne_eq, counterexampleAPrior_apply]
      have : 0 ≤ ⟪θ, θ⟫ := real_inner_self_nonneg
      exact mul_ne_zero (Real.exp_ne_zero _) (inv_ne_zero (by positivity))]
    exact Measure.measure_univ_pos.mpr (NeZero.ne volume)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ <| by
    simpa only [mul_zero] using
      tendsto_inv_sqrt_sqrt_nat.const_mul (5 * Real.exp 1 * √(2 * Real.pi))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h_q_pos : 0 < √(√(n : ℝ)) := Real.sqrt_pos.mpr hsqrt_pos
  have h_q_ge1 : (1 : ℝ) ≤ √(√(n : ℝ)) :=
    Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by exact_mod_cast hn))
  rw [gibbsPosterior_ball_real_eq counterexampleA_prior_nonneg
    counterexampleA_prior_contDiff.continuous.measurable
    counterexampleA_loss_contDiff.continuous.measurable hL_int hZ_pos n]
  have hN_le : ∫ θ in Metric.ball (0 : E1) 1,
      Real.exp (-(n : ℝ) * counterexampleALoss θ) * counterexampleAPrior θ ∂volume ≤
      √(2 * Real.pi) / √(n : ℝ) := by
    refine (e1_setIntegral_ball_le_gaussian hn (by positivity : (0 : ℝ) < 1 / 2)
        (hL_int n) fun θ hθ ↦ ?_).trans_eq ?_
    · rw [Metric.mem_ball, dist_zero_right] at hθ
      have h_in_lt : ⟪θ, θ⟫ < 1 := by
        rw [real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg θ]
      have h_den_le : 1 + ⟪θ, θ⟫ ^ 3 ≤ 2 := by
        have : 0 ≤ ⟪θ, θ⟫ := real_inner_self_nonneg; nlinarith [sq_nonneg ⟪θ, θ⟫]
      have h_loss_ge : (θ 0) ^ 2 / 2 ≤ counterexampleALoss θ := by
        rw [counterexampleALoss_apply, e1_inner_self_eq]
        rw [e1_inner_self_eq] at h_den_le
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h_den_le
      have h_prior_le : counterexampleAPrior θ ≤ 1 := by
        rw [counterexampleAPrior_apply]
        have : 0 ≤ ⟪θ, θ⟫ := real_inner_self_nonneg
        exact inv_le_one_of_one_le₀ (by linarith)
      exact (mul_le_of_le_one_right (Real.exp_nonneg _) h_prior_le).trans
        (Real.exp_le_exp.mpr <| by nlinarith)
    · rw [div_div_eq_mul_div, div_one, mul_comm Real.pi 2]
  let a : ℝ := √(√(n : ℝ))
  have hZ_ge : Real.exp (-1) / (5 * a) ≤
      ∫ θ : E1,
        Real.exp (-(n : ℝ) * counterexampleALoss θ) * counterexampleAPrior θ ∂volume := by
    calc Real.exp (-1) / (5 * a)
        = (2 * a - a) * (Real.exp (-1) * (5 * a ^ 2)⁻¹) := by field_simp [h_q_pos.ne']; ring
      _ ≤ ∫ θ : E1,
            Real.exp (-(n : ℝ) * counterexampleALoss θ) * counterexampleAPrior θ ∂volume :=
          e1_integral_ge_of_Icc (a := a) (b := 2 * a)
            (m := Real.exp (-1) * (5 * a ^ 2)⁻¹) (by linarith) (hL_int n)
            (fun θ ↦ mul_nonneg (Real.exp_nonneg _) (counterexampleA_prior_nonneg θ))
            fun θ ⟨ht_ge, ht_le⟩ ↦ by
              have ht_ge1 : 1 ≤ θ 0 := h_q_ge1.trans ht_ge
              have ht4_ge : (n : ℝ) ≤ (θ 0) ^ 4 :=
                e1_sqrt_sqrt_pow_four hn ▸ pow_le_pow_left₀ h_q_pos.le ht_ge 4
              have h_loss_le : counterexampleALoss θ ≤ (n : ℝ)⁻¹ := by
                rw [counterexampleALoss_apply, e1_inner_self_eq]
                have ht2_pos : 0 < (θ 0) ^ 2 := by positivity
                have h1 : (θ 0) ^ 2 / (1 + ((θ 0) ^ 2) ^ 3) ≤ (θ 0) ^ 2 / ((θ 0) ^ 2) ^ 3 :=
                  div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
                have h2 : (θ 0) ^ 2 / ((θ 0) ^ 2) ^ 3 = ((θ 0) ^ 4)⁻¹ := by
                  field_simp [(show (θ 0) ≠ 0 by positivity)]
                linarith [inv_anti₀ hn_pos ht4_ge]
              have h_exp_ge : Real.exp (-1) ≤ Real.exp (-(n : ℝ) * counterexampleALoss θ) :=
                Real.exp_le_exp.mpr <| by
                  have := mul_le_mul_of_nonneg_left h_loss_le hn_pos.le
                  rw [mul_inv_cancel₀ hn_pos.ne'] at this; linarith
              have h_prior_ge : (5 * a ^ 2)⁻¹ ≤ counterexampleAPrior θ := by
                rw [counterexampleAPrior_apply, e1_inner_self_eq]
                refine inv_anti₀ (by positivity) ?_
                have ha2_ge : 1 ≤ a ^ 2 := one_le_pow₀ h_q_ge1
                nlinarith
              exact mul_le_mul h_exp_ge h_prior_ge (by positivity) (Real.exp_nonneg _)
  refine (div_le_div₀ (by positivity) hN_le (by positivity) hZ_ge).trans_eq ?_
  rw [Real.exp_neg]
  calc (√(2 * Real.pi) / √(n : ℝ)) / ((Real.exp 1)⁻¹ / (5 * a))
      = (5 * Real.exp 1 * √(2 * Real.pi)) * (a / √(n : ℝ)) := by
        field_simp [h_q_pos.ne', hsqrt_pos.ne', Real.exp_ne_zero]
    _ = (5 * Real.exp 1 * √(2 * Real.pi)) * a⁻¹ := by rw [e1_sqrt_sqrt_ratio hn]

/-- Counterexample A does NOT converge to `1` on `Metric.ball 0 1`. -/
theorem counterexampleA_not_tendsto_one :
    ¬ Tendsto (fun n : ℕ ↦
      (gibbsPosterior (volume.withDensity (fun θ ↦ ENNReal.ofReal (counterexampleAPrior θ)))
        (fun θ ↦ (n : ℝ) * counterexampleALoss θ)).real (Metric.ball 0 1))
      atTop (𝓝 1) := fun h1 ↦
  zero_ne_one (tendsto_nhds_unique counterexampleA_posterior_ball_tendsto_zero h1)

end CounterexampleA

/-! #### Counterexample B: boundary decay on `Θ = U` (`supplement_text.tex:564-568, 637-641, 648`)
-/

section CounterexampleB

/-- Prior density for Counterexample B: uniform `1 / 2` on `Metric.ball 0 1`, `0` outside. -/
noncomputable def counterexampleBPrior (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if ‖θ‖ < 1 then (1 / 2 : ℝ) else 0

/-- Unfolding equation for `counterexampleBPrior`. -/
theorem counterexampleBPrior_def :
    counterexampleBPrior =
      fun θ : EuclideanSpace ℝ (Fin 1) ↦ if ‖θ‖ < 1 then (1 / 2 : ℝ) else 0 := by rfl

/-- Pointwise evaluation of `counterexampleBPrior`. -/
@[simp, grind =]
theorem counterexampleBPrior_apply (θ : EuclideanSpace ℝ (Fin 1)) :
    counterexampleBPrior θ = if ‖θ‖ < 1 then (1 / 2 : ℝ) else 0 := by rfl

/-- Loss function for Counterexample B: `⟪θ, θ⟫ * (1 - ⟪θ, θ⟫) ^ 4`. -/
noncomputable def counterexampleBLoss (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ⟪θ, θ⟫ * (1 - ⟪θ, θ⟫) ^ 4

/-- Unfolding equation for `counterexampleBLoss`. -/
theorem counterexampleBLoss_def :
    counterexampleBLoss =
      fun θ : EuclideanSpace ℝ (Fin 1) ↦ ⟪θ, θ⟫ * (1 - ⟪θ, θ⟫) ^ 4 := by rfl

/-- Pointwise evaluation of `counterexampleBLoss`. -/
@[simp, grind =]
theorem counterexampleBLoss_apply (θ : EuclideanSpace ℝ (Fin 1)) :
    counterexampleBLoss θ = ⟪θ, θ⟫ * (1 - ⟪θ, θ⟫) ^ 4 := by rfl

private lemma counterexampleB_prior_nonneg (θ : E1) : 0 ≤ counterexampleBPrior θ := by
  rw [counterexampleBPrior_apply]
  split_ifs <;> norm_num

private lemma counterexampleB_loss_nonneg (θ : E1) : 0 ≤ counterexampleBLoss θ := by
  rw [counterexampleBLoss_apply]
  have h0 : 0 ≤ ⟪θ, θ⟫ := real_inner_self_nonneg
  have h4 : 0 ≤ (1 - ⟪θ, θ⟫) ^ 4 := by
    rw [show (1 - ⟪θ, θ⟫) ^ 4 = ((1 - ⟪θ, θ⟫) ^ 2) ^ 2 by ring]
    exact sq_nonneg _
  exact mul_nonneg h0 h4

private lemma counterexampleB_prior_eq_indicator :
    counterexampleBPrior = Set.indicator (Metric.ball (0 : E1) 1) (fun _ ↦ (1 / 2 : ℝ)) := by
  ext θ
  by_cases h : ‖θ‖ < 1 <;> simp [counterexampleBPrior_apply, Metric.mem_ball, dist_zero_right, h]

private lemma counterexampleB_prior_integrable : Integrable counterexampleBPrior volume := by
  rw [counterexampleB_prior_eq_indicator,
    integrable_indicator_iff Metric.isOpen_ball.measurableSet]
  exact integrableOn_const (hs := measure_ball_lt_top.ne)

private lemma counterexampleB_prior_measurable : Measurable counterexampleBPrior := by
  rw [counterexampleB_prior_eq_indicator]
  exact measurable_const.indicator Metric.isOpen_ball.measurableSet

private lemma counterexampleB_loss_contDiff : ContDiff ℝ (⊤ : ℕ∞) counterexampleBLoss := by
  rw [counterexampleBLoss_def]
  exact contDiff_inner_self.mul ((contDiff_const.sub (contDiff_inner_self (E := E1))).pow 4)

private lemma counterexampleB_hessian :
    euclideanHessian counterexampleBLoss 0 = Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ)) := by
  let e₀ : E1 := EuclideanSpace.single 0 (1 : ℝ)
  have h_line_eq : (fun s : ℝ ↦ counterexampleBLoss (s • e₀)) =
      fun s : ℝ ↦ s ^ 2 * (1 - s ^ 2) ^ 4 := by
    ext s
    rw [counterexampleBLoss_apply, e1_inner_self_eq]
    simp [e₀, PiLp.smul_apply, smul_eq_mul]
  let φ' : ℝ → ℝ := fun t ↦ t * (2 * (1 - t ^ 2) ^ 4 - 8 * t ^ 2 * (1 - t ^ 2) ^ 3)
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ counterexampleBLoss (s • e₀)) (φ' t) t := by
    intro t
    rw [h_line_eq]
    have h_a : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have h_in : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_sub 1)
    have h_b : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) ^ 4)
        (4 * (1 - t ^ 2) ^ 3 * (-2 * t)) t := by
      simpa using h_in.fun_pow 4
    convert h_a.fun_mul h_b using 1
    dsimp [φ']; ring
  have h2 : HasDerivAt φ' 2 0 := by
    have h_psi : DifferentiableAt ℝ (fun t : ℝ ↦
        2 * (1 - t ^ 2) ^ 4 - 8 * t ^ 2 * (1 - t ^ 2) ^ 3) 0 := by fun_prop
    convert (hasDerivAt_id (0 : ℝ)).fun_mul h_psi.hasDerivAt using 1
    · rfl
    · simp
  exact e1_hessian_eq_of_line_deriv counterexampleB_loss_contDiff h1 h2

/-- Counterexample B satisfies all literal conditions C1–C5 even with `Θ = U = Metric.ball 0 1`,
yet `U`-separation fails near `∂U`. -/
theorem counterexampleB_satisfies_literal_C1_to_C5 :
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let D_n : ℕ → Unit → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ counterexampleBLoss
    let P : Measure Unit := Measure.dirac ()
    let HStar : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ 2)
    Θ = U ∧ MeasurableSet Θ ∧ U ⊆ Θ ∧ Bornology.IsBounded U ∧ Convex ℝ U ∧ IsOpen U ∧
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ U ∧
    (∀ θ, 0 ≤ counterexampleBPrior θ) ∧ (∀ θ ∉ Θ, counterexampleBPrior θ = 0) ∧
    Integrable counterexampleBPrior volume ∧ ContinuousAt counterexampleBPrior 0 ∧
    0 < counterexampleBPrior 0 ∧
    (∀ᵐ ω ∂P, ∀ n, AEStronglyMeasurable (D_n n ω) (volume.restrict Θ)) ∧
    (∀ θ ∈ U, ∀ᵐ ω ∂P, Tendsto (fun n ↦ D_n n ω θ) atTop (𝓝 (counterexampleBLoss θ))) ∧
    (∀ᵐ ω ∂P, ∀ᶠ n in atTop, ContDiffOn ℝ 3 (D_n n ω) U) ∧
    (∀ᵐ ω ∂P, ∃ M₁, ∀ᶠ n in atTop, ∀ θ ∈ U, ‖fderiv ℝ (D_n n ω) θ‖ ≤ M₁) ∧
    (∀ᵐ ω ∂P, ∃ M₂, ∀ᶠ n in atTop, ∀ θ ∈ U, ‖iteratedFDeriv ℝ 2 (D_n n ω) θ‖ ≤ M₂) ∧
    (∀ᵐ ω ∂P, ∃ M₃, ∀ᶠ n in atTop, ∀ θ ∈ U, ‖iteratedFDeriv ℝ 3 (D_n n ω) θ‖ ≤ M₃) ∧
    (∀ θ ∈ Θ, counterexampleBLoss 0 ≤ counterexampleBLoss θ) ∧
    (∀ θ ∈ Θ, counterexampleBLoss θ = counterexampleBLoss 0 → θ = 0) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ euclideanHessian (D_n n ω) 0) atTop (𝓝 HStar)) ∧
    IsUnit HStar.det ∧
    (∀ δ > 0, ∃ θ ∈ U \ Metric.ball 0 (1 / 2),
      counterexampleBLoss θ < counterexampleBLoss 0 + δ) := by
  refine ⟨rfl, Metric.isOpen_ball.measurableSet, Subset.rfl, Metric.isBounded_ball,
    convex_ball 0 1, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one,
    counterexampleB_prior_nonneg,
    fun θ hθ ↦ ?_, counterexampleB_prior_integrable, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun θ _ ↦ ?_, fun θ hθ h_eq ↦ ?_, ?_, ?_, fun δ hδ ↦ ?_⟩
  · rw [Metric.mem_ball, dist_zero_right] at hθ
    rw [counterexampleBPrior_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hθ h)]
  · have h_ev : counterexampleBPrior =ᶠ[𝓝 (0 : E1)] fun _ ↦ (1 / 2 : ℝ) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) fun θ hθ ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hθ
        simp [counterexampleBPrior_apply, hθ]
    exact continuousAt_const.congr h_ev.symm
  · simp [counterexampleBPrior_apply]
  · exact ae_of_all _ fun _ _ ↦ counterexampleB_loss_contDiff.continuous.aestronglyMeasurable
  · exact fun _ _ ↦ ae_of_all _ fun _ ↦ tendsto_const_nhds
  · exact ae_of_all _ fun _ ↦ Eventually.of_forall fun _ ↦
      (counterexampleB_loss_contDiff.of_le (by simp)).contDiffOn
  · obtain ⟨M₁, hM₁⟩ := norm_fderiv_bounded_on_ball counterexampleB_loss_contDiff 1
    exact ae_of_all _ fun _ ↦ ⟨M₁, Eventually.of_forall fun _ ↦ hM₁⟩
  · obtain ⟨M₂, hM₂⟩ := norm_iteratedFDeriv_bounded_on_ball counterexampleB_loss_contDiff 1 2
    exact ae_of_all _ fun _ ↦ ⟨M₂, Eventually.of_forall fun _ ↦ hM₂⟩
  · obtain ⟨M₃, hM₃⟩ := norm_iteratedFDeriv_bounded_on_ball counterexampleB_loss_contDiff 1 3
    exact ae_of_all _ fun _ ↦ ⟨M₃, Eventually.of_forall fun _ ↦ hM₃⟩
  · rw [show counterexampleBLoss 0 = 0 by simp]
    exact counterexampleB_loss_nonneg θ
  · simp only [counterexampleBLoss_apply, inner_zero_left, sub_zero, one_pow, mul_one] at h_eq
    rw [Metric.mem_ball, dist_zero_right] at hθ
    have h_in_lt : ⟪θ, θ⟫ < 1 := by
      rw [real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg θ]
    have h_pos4 : (1 - ⟪θ, θ⟫) ^ 4 ≠ 0 := pow_ne_zero 4 (by linarith)
    exact inner_self_eq_zero.mp ((mul_eq_zero.mp h_eq).resolve_right h_pos4)
  · exact ae_of_all _ fun _ ↦ by simp [counterexampleB_hessian]
  · rw [Matrix.det_unique]; norm_num
  · let η : ℝ := min (1 / 4) (δ / 2)
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    have hη_le : η ≤ 1 / 4 := min_le_left _ _
    let t : ℝ := 1 - η
    have ht_lt1 : t < 1 := by linarith
    have ht_ge : 3 / 4 ≤ t := by linarith
    let θ : E1 := t • EuclideanSpace.single 0 (1 : ℝ)
    refine ⟨θ, ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, e1_norm_eq_abs]
      simp [θ, PiLp.smul_apply, smul_eq_mul, abs_of_nonneg (by linarith : 0 ≤ t), ht_lt1]
    · rw [Metric.mem_ball, dist_zero_right, e1_norm_eq_abs]
      simp [θ, PiLp.smul_apply, smul_eq_mul, abs_of_nonneg (by linarith : 0 ≤ t)]
      linarith
    · have hθ_in : ⟪θ, θ⟫ = t ^ 2 := by
        rw [e1_inner_self_eq]; simp [θ, PiLp.smul_apply, smul_eq_mul]
      rw [show counterexampleBLoss 0 = 0 by simp, zero_add, counterexampleBLoss_apply, hθ_in]
      have h_1mt2 : 1 - t ^ 2 ≤ 2 * η := by
        rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
        have : 1 - t = η := by dsimp [t]; ring
        nlinarith
      have h_1mt2_nn : 0 ≤ 1 - t ^ 2 := by nlinarith
      have h_t2_le1 : t ^ 2 ≤ 1 := by nlinarith
      have h_2η_le1 : 2 * η ≤ 1 := by linarith
      have h_pow : (1 - t ^ 2) ^ 4 ≤ (2 * η) ^ 4 := pow_le_pow_left₀ h_1mt2_nn h_1mt2 4
      have h_le_2η : (2 * η) ^ 4 ≤ 2 * η := by
        nlinarith [sq_nonneg (2 * η), sq_nonneg ((2 * η) ^ 2)]
      have h_2η_lt_δ : 2 * η ≤ δ := by linarith [min_le_right (1 / 4) (δ / 2)]
      nlinarith [show t ^ 2 * (1 - t ^ 2) ^ 4 ≤ 1 * (1 - t ^ 2) ^ 4 from
        mul_le_mul_of_nonneg_right h_t2_le1 (pow_nonneg h_1mt2_nn 4)]

/-- In Counterexample B, even with `Θ = U = Metric.ball 0 1`, the posterior mass on
`Metric.ball 0 (1 / 2)` converges to `0` (`≠ 1`), refuting literal `asmp:general_bvm` when
`U`-separation near `∂U` fails. -/
theorem counterexampleB_posterior_ball_tendsto_zero :
    Tendsto (fun n : ℕ ↦
      (gibbsPosterior (volume.withDensity (fun θ ↦ ENNReal.ofReal (counterexampleBPrior θ)))
        (fun θ ↦ (n : ℝ) * counterexampleBLoss θ)).real (Metric.ball 0 (1 / 2)))
      atTop (𝓝 0) := by
  have hL_int : ∀ n : ℕ,
      Integrable (fun θ ↦ Real.exp (-(n : ℝ) * counterexampleBLoss θ) *
        counterexampleBPrior θ) volume := fun n ↦
    e1_integrable_exp_neg_mul n counterexampleB_prior_nonneg counterexampleB_prior_integrable
      counterexampleB_prior_measurable counterexampleB_loss_nonneg
      counterexampleB_loss_contDiff.continuous.measurable
  have hZ_pos : ∀ n : ℕ, 0 < ∫ θ : E1,
      Real.exp (-(n : ℝ) * counterexampleBLoss θ) * counterexampleBPrior θ ∂volume := fun n ↦ by
    refine (integral_pos_iff_support_of_nonneg (fun θ ↦ mul_nonneg (Real.exp_nonneg _)
      (counterexampleB_prior_nonneg θ)) (hL_int n)).mpr ?_
    have h_ball_sub : Metric.ball (0 : E1) 1 ⊆ Function.support (fun θ : E1 ↦
        Real.exp (-(n : ℝ) * counterexampleBLoss θ) * counterexampleBPrior θ) := fun θ hθ ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hθ
      simp [Function.mem_support, counterexampleBPrior_apply, hθ, Real.exp_ne_zero]
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 zero_lt_one) (measure_mono h_ball_sub)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ <| by
    simpa only [mul_zero] using
      tendsto_inv_sqrt_sqrt_nat.const_mul ((128 / 9) * Real.exp 1 * √Real.pi)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h_q_pos : 0 < √(√(n : ℝ)) := Real.sqrt_pos.mpr hsqrt_pos
  rw [gibbsPosterior_ball_real_eq counterexampleB_prior_nonneg
    counterexampleB_prior_measurable
    counterexampleB_loss_contDiff.continuous.measurable hL_int hZ_pos n]
  have hN_le : ∫ θ in Metric.ball (0 : E1) (1 / 2),
      Real.exp (-(n : ℝ) * counterexampleBLoss θ) * counterexampleBPrior θ ∂volume ≤
      ((16 / 9 : ℝ) * √Real.pi) / √(n : ℝ) := by
    refine (e1_setIntegral_ball_le_gaussian hn (by positivity : (0 : ℝ) < 81 / 256)
        (hL_int n) fun θ hθ ↦ ?_).trans_eq ?_
    · rw [Metric.mem_ball, dist_zero_right] at hθ
      have h_in_lt : ⟪θ, θ⟫ < 1 / 4 := by
        rw [real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg θ]
      have h_pow_ge : (81 / 256 : ℝ) ≤ (1 - ⟪θ, θ⟫) ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num) (by linarith : (3 / 4 : ℝ) ≤ 1 - ⟪θ, θ⟫) 4
        linarith [show ((3 / 4 : ℝ) ^ 4) = 81 / 256 by norm_num]
      have h_loss_ge : (81 / 256 : ℝ) * (θ 0) ^ 2 ≤ counterexampleBLoss θ := by
        rw [counterexampleBLoss_apply, e1_inner_self_eq]
        rw [e1_inner_self_eq] at h_pow_ge
        exact (mul_le_mul_of_nonneg_right h_pow_ge (sq_nonneg _)).trans_eq (by ring)
      have h_prior_le : counterexampleBPrior θ ≤ 1 := by
        rw [counterexampleBPrior_apply]; split_ifs <;> norm_num
      exact (mul_le_of_le_one_right (Real.exp_nonneg _) h_prior_le).trans
        (Real.exp_le_exp.mpr <| by nlinarith)
    · rw [show Real.pi / (81 / 256 : ℝ) = (16 / 9 : ℝ) ^ 2 * Real.pi by norm_num; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  let a : ℝ := √(√(n : ℝ))
  let δ : ℝ := (2 * a)⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 2 := (inv_le_comm₀ (by positivity) (by positivity)).mpr <| by
    have : (1 : ℝ) ≤ a := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by exact_mod_cast hn))
    linarith
  have hZ_ge : Real.exp (-1) / (8 * a) ≤
      ∫ θ : E1,
        Real.exp (-(n : ℝ) * counterexampleBLoss θ) * counterexampleBPrior θ ∂volume := by
    calc Real.exp (-1) / (8 * a)
        = (1 - δ / 2 - (1 - δ)) * (Real.exp (-1) * (1 / 2 : ℝ)) := by
          dsimp [δ]; field_simp [h_q_pos.ne']; ring
      _ ≤ ∫ θ : E1,
            Real.exp (-(n : ℝ) * counterexampleBLoss θ) * counterexampleBPrior θ ∂volume :=
          e1_integral_ge_of_Icc (a := 1 - δ) (b := 1 - δ / 2)
            (m := Real.exp (-1) * (1 / 2 : ℝ)) (by linarith) (hL_int n)
            (fun θ ↦ mul_nonneg (Real.exp_nonneg _) (counterexampleB_prior_nonneg θ))
            fun θ ⟨ht_ge, ht_le⟩ ↦ by
              have h_norm_lt1 : ‖θ‖ < 1 := by
                rw [e1_norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ θ 0)]; linarith
              have h_prior_eq : counterexampleBPrior θ = 1 / 2 := by
                simp [counterexampleBPrior_apply, h_norm_lt1]
              have h_1mt2_nn : 0 ≤ 1 - (θ 0) ^ 2 := by nlinarith
              have h_1mt2_le : 1 - (θ 0) ^ 2 ≤ a⁻¹ := by
                have h1 : 1 - (θ 0) ^ 2 = (1 - θ 0) * (1 + θ 0) := by ring
                have h4 : (1 - θ 0) * (1 + θ 0) ≤ δ * 2 :=
                  mul_le_mul (by linarith) (by linarith) (by linarith) hδ_pos.le
                have h5 : δ * 2 = a⁻¹ := by dsimp [δ]; field_simp [h_q_pos.ne']
                linarith
              have h_loss_le : counterexampleBLoss θ ≤ (n : ℝ)⁻¹ := by
                rw [counterexampleBLoss_apply, e1_inner_self_eq]
                have h4 : (1 - (θ 0) ^ 2) ^ 4 ≤ (a⁻¹) ^ 4 :=
                  pow_le_pow_left₀ h_1mt2_nn h_1mt2_le 4
                have h_inv4 : (a⁻¹) ^ 4 = (n : ℝ)⁻¹ := by
                  rw [inv_pow, e1_sqrt_sqrt_pow_four hn]
                have h5 : (θ 0) ^ 2 * (1 - (θ 0) ^ 2) ^ 4 ≤ 1 * (1 - (θ 0) ^ 2) ^ 4 :=
                  mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg h_1mt2_nn 4)
                linarith
              have h_exp_ge : Real.exp (-1) ≤ Real.exp (-(n : ℝ) * counterexampleBLoss θ) :=
                Real.exp_le_exp.mpr <| by
                  have := mul_le_mul_of_nonneg_left h_loss_le hn_pos.le
                  rw [mul_inv_cancel₀ hn_pos.ne'] at this; linarith
              rw [h_prior_eq]
              exact mul_le_mul_of_nonneg_right h_exp_ge (by positivity)
  refine (div_le_div₀ (by positivity) hN_le (by positivity) hZ_ge).trans_eq ?_
  rw [Real.exp_neg]
  calc (((16 / 9 : ℝ) * √Real.pi) / √(n : ℝ)) / ((Real.exp 1)⁻¹ / (8 * a))
      = ((128 / 9) * Real.exp 1 * √Real.pi) * (a / √(n : ℝ)) := by
        field_simp [h_q_pos.ne', hsqrt_pos.ne', Real.exp_ne_zero]; ring
    _ = ((128 / 9) * Real.exp 1 * √Real.pi) * a⁻¹ := by rw [e1_sqrt_sqrt_ratio hn]

/-- Counterexample B does NOT converge to `1` on `Metric.ball 0 (1 / 2)`. -/
theorem counterexampleB_not_tendsto_one :
    ¬ Tendsto (fun n : ℕ ↦
      (gibbsPosterior (volume.withDensity (fun θ ↦ ENNReal.ofReal (counterexampleBPrior θ)))
        (fun θ ↦ (n : ℝ) * counterexampleBLoss θ)).real (Metric.ball 0 (1 / 2)))
      atTop (𝓝 1) := fun h1 ↦
  zero_ne_one (tendsto_nhds_unique counterexampleB_posterior_ball_tendsto_zero h1)

end CounterexampleB

end Counterexamples

end Papers.arxiv_2206_08420
