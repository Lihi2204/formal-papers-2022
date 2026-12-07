module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boxin Zhao, Boxiang Lyu, Mladen Kolar,
   "L-SVRG and L-Katyusha with Adaptive Sampling", arXiv:2201.13387 (v3),
   https://arxiv.org/abs/2201.13387. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_13387.StochasticProcess

import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# Convergence Analysis of AS-LSVRG under Strong Convexity

This module formalizes the strongly convex convergence guarantees of Adaptive Sampling L-SVRG
(AS-LSVRG) on finite-sum objectives over a real inner product space `E`, all proved under
standard Lean axioms. Weakly convex convergence is formalized in
`Papers.arxiv_2201_13387.LSVRGWeak`, and counterexamples to printed discrepancies in
`arXiv:2201.13387v3` are formalized in `Papers.arxiv_2201_13387.LSVRGCounterexamples`.

## Main declarations

* `Papers.arxiv_2201_13387.asLsvrgStrongLyapunov`,
  `Papers.arxiv_2201_13387.condExp_asLsvrgStrongLyapunov_succ_le`,
  `Papers.arxiv_2201_13387.asLsvrg_strongConvex_convergence`: strongly convex Lyapunov potential,
  one-step conditional contraction with $\alpha_1 = \max\{1 - \eta \mu, 1 - \rho / 2\}$, and
  repaired finite-horizon convergence bound.
* `Papers.arxiv_2201_13387.asLsvrgAdaOsmd_strongConvex_convergence`,
  `Papers.arxiv_2201_13387.asLsvrg_importanceSampling_strongConvex_convergence`,
  `Papers.arxiv_2201_13387.asLsvrg_strongConvex_eps_accuracy_of_pow_le`,
  `Papers.arxiv_2201_13387.asLsvrg_strongConvex_eps_accuracy`: instantiations to `AdaOSMD` and
  static importance sampling $\mathbf{p}^{\mathrm{IS}}$, plus quantitative $\epsilon$-accuracy
  iteration bounds.

## Source correspondence

Anchored to `main.tex` (`arXiv:2201.13387v3`):
*  (Section , proof in Appendix
  ): `asLsvrgStrongLyapunov`,
  `condExp_asLsvrgStrongLyapunov_succ_le`, `asLsvrg_strongConvex_convergence`,
  `asLsvrgAdaOsmd_strongConvex_convergence`,
  `asLsvrg_importanceSampling_strongConvex_convergence`, `asLsvrg_strongConvex_eps_accuracy`.

## Formalization Notes

* **Index shift in strongly convex variance sum**:
  unrolling the one-step conditional contraction from $t = T - 1$ to $t = 0$ produces
  $\sum_{t=0}^{T-1} \alpha_1^{T - 1 - t} \mathbb{E}[V_e^t(\mathbf{p}^t) -
  V_e^t(\mathbf{p}^{\mathrm{IS}})]$, whereas the printed bound writes
  $\sum_{t=0}^T \alpha_1^{T - t} \dots$; see `exists_thm1_printed_index_counterexample` in
  `Papers.arxiv_2201_13387.LSVRGCounterexamples`.
-/

public section

noncomputable section

open Set Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2201_13387

/-! ### 1. Strongly convex AS-LSVRG convergence -/

section StronglyConvexNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- Lyapunov potential
$\Phi(x, w) = \Vert x - x^\star \Vert^2 + \frac{4 \eta^2 \bar{L}}{\rho} \mathcal{D}(x^\star, w)$
for strongly convex AS-LSVRG analysis. -/
def asLsvrgStrongLyapunov {n : ℕ} (L : Fin n → ℝ) (g : Fin n → E → E) (η ρ : ℝ)
    (xStar x w : E) : ℝ :=
  ‖x - xStar‖ ^ 2 + 4 * η ^ 2 * avgSmoothness L / ρ * controlVariateDist L g xStar w

theorem asLsvrgStrongLyapunov_def {n : ℕ} (L : Fin n → ℝ) (g : Fin n → E → E) (η ρ : ℝ)
    (xStar x w : E) :
    asLsvrgStrongLyapunov L g η ρ xStar x w =
      ‖x - xStar‖ ^ 2 + 4 * η ^ 2 * avgSmoothness L / ρ * controlVariateDist L g xStar w := by
  rfl

@[simp, grind =]
theorem asLsvrgStrongLyapunov_self {n : ℕ} (L : Fin n → ℝ) (g : Fin n → E → E) (η ρ : ℝ)
    (xStar : E) : asLsvrgStrongLyapunov L g η ρ xStar xStar xStar = 0 := by
  simp [asLsvrgStrongLyapunov_def]

/-- Nonnegativity of `asLsvrgStrongLyapunov` when all $L_i \ge 0$ and $\rho \ge 0$. -/
theorem asLsvrgStrongLyapunov_nonneg {n : ℕ} {L : Fin n → ℝ} (hL : ∀ i : Fin n, 0 ≤ L i)
    (g : Fin n → E → E) (η : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (xStar x w : E) :
    0 ≤ asLsvrgStrongLyapunov L g η ρ xStar x w := by
  rw [asLsvrgStrongLyapunov_def]
  exact add_nonneg (sq_nonneg _)
    (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (avgSmoothness_nonneg hL)) hρ) (controlVariateDist_nonneg hL g xStar w))

end StronglyConvexNormed

section StronglyConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma asLsvrgStrongLyapunov_step_sum_le {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ i : Fin n, 0 < L i) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {L_F : ℝ} (hsmoothF : TauCeti.HasLipschitzGrad L_F (TauCeti.finiteSumObj f)
      (TauCeti.finiteSumGrad g))
    {μ : ℝ} (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {η ρ : ℝ} (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / (6 * avgSmoothness L + L_F)) (hρ0 : 0 < ρ)
    {pPol : List (Fin n × Bool) → Fin n → ℝ} (hpPol : ∀ hist, IsProbDist (pPol hist))
    (hpPos : ∀ hist i, 0 < pPol hist i) (hist : List (Fin n × Bool)) (x w : E) :
    ∑ ab : Fin n × Bool, stepTransProb pPol ρ hist ab *
      asLsvrgStrongLyapunov L g η ρ xStar
        (asLsvrgXStep η x (asLsvrgGradEst g x w (pPol hist) ab.1))
        (coinFlipUpdate x w ab.2) ≤
      asLsvrgRate η μ ρ * asLsvrgStrongLyapunov L g η ρ xStar x w +
        η ^ 2 * (effSamplingVar g x w (pPol hist) -
          effSamplingVar g x w (importanceSamplingDist L)) := by
  set p := pPol hist
  set gEst := asLsvrgGradEst g x w p
  set cW : ℝ := 4 * η ^ 2 * avgSmoothness L / ρ
  have hcW_nonneg : 0 ≤ cW :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (avgSmoothness_pos hn hL).le)
      hρ0.le
  have hsplit :
      ∑ ab : Fin n × Bool, stepTransProb pPol ρ hist ab *
          asLsvrgStrongLyapunov L g η ρ xStar (asLsvrgXStep η x (gEst ab.1))
            (coinFlipUpdate x w ab.2) =
        (∑ i : Fin n, p i * ‖asLsvrgXStep η x (gEst i) - xStar‖ ^ 2) +
          cW * (ρ * controlVariateDist L g xStar x +
            (1 - ρ) * controlVariateDist L g xStar w) := by
    simp only [asLsvrgStrongLyapunov_def, mul_add, sum_add_distrib]
    congr 1
    · exact sum_stepTransProb_fst pPol ρ hist fun i ↦ ‖asLsvrgXStep η x (gEst i) - xStar‖ ^ 2
    · have hmul : ∀ ab : Fin n × Bool,
          stepTransProb pPol ρ hist ab * (cW * controlVariateDist L g xStar
            (coinFlipUpdate x w ab.2)) =
            cW * (stepTransProb pPol ρ hist ab *
              controlVariateDist L g xStar (coinFlipUpdate x w ab.2)) := fun ab ↦ by ring
      rw [sum_congr rfl (fun ab _ ↦ hmul ab), ← mul_sum,
        sum_stepTransProb_snd hpPol ρ hist fun b ↦
          controlVariateDist L g xStar (coinFlipUpdate x w b)]
      simp only [coinFlipUpdate_true, coinFlipUpdate_false]
      ring
  have hexp : ∀ i : Fin n,
      p i * ‖asLsvrgXStep η x (gEst i) - xStar‖ ^ 2 =
        p i * ‖x - xStar‖ ^ 2 - 2 * η * ⟪p i • gEst i, x - xStar⟫_ℝ +
          η ^ 2 * (p i * ‖gEst i‖ ^ 2) := fun i ↦ by
    rw [asLsvrgXStep_def, show x - η • gEst i - xStar = (x - xStar) - η • gEst i by abel,
      norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη0, real_inner_smul_right,
      real_inner_comm (gEst i) (x - xStar), real_inner_smul_left, mul_pow]
    ring
  have hp_sum : ∑ i : Fin n, p i = 1 := (hpPol hist).sum_eq_one
  have hunb : ∑ i : Fin n, p i • gEst i = TauCeti.finiteSumGrad g x :=
    sum_prob_smul_asLsvrgGradEst hn g x w (hpPol hist).sum_eq_one (fun i ↦ (hpPos hist i).ne')
  have hvar : ∑ i : Fin n, p i * ‖gEst i‖ ^ 2 =
      samplingVar g x w p + ‖TauCeti.finiteSumGrad g x‖ ^ 2 :=
    sum_prob_mul_norm_asLsvrgGradEst_sq hn g x w (hpPol hist) (hpPos hist)
  have hx_sum :
      ∑ i : Fin n, p i * ‖asLsvrgXStep η x (gEst i) - xStar‖ ^ 2 =
        ‖x - xStar‖ ^ 2 - 2 * η * ⟪TauCeti.finiteSumGrad g x, x - xStar⟫_ℝ +
          η ^ 2 * (samplingVar g x w p + ‖TauCeti.finiteSumGrad g x‖ ^ 2) := by
    simp only [hexp, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ← sum_inner,
      hp_sum, one_mul, hunb, hvar]
  have hsc := strongConvexOn_inner_sub_le hstrong hsmoothF.hasFDerivAt x xStar
  have hsc' : -⟪TauCeti.finiteSumGrad g x, x - xStar⟫_ℝ ≤
      TauCeti.finiteSumObj f xStar - TauCeti.finiteSumObj f x - μ / 2 * ‖x - xStar‖ ^ 2 := by
    have hin : ⟪TauCeti.finiteSumGrad g x, xStar - x⟫_ℝ =
        -⟪TauCeti.finiteSumGrad g x, x - xStar⟫_ℝ := by
      rw [show xStar - x = -(x - xStar) by abel, inner_neg_right]
    rw [hin, norm_sub_rev] at hsc
    linarith
  have hsc_eta := mul_le_mul_of_nonneg_left hsc' (by positivity : 0 ≤ 2 * η)
  have hgrad_bd := hsmoothF.norm_grad_sq_le_two_mul_sub_of_isMin hxStar x
  have hvar_bd := samplingVar_le_effSamplingVar g x w p
  have his_bd := effSamplingVar_importanceSamplingDist_le hn hconv hsmooth hL hxStar x w
  have hw_bd := mul_le_mul_of_nonneg_left
    (weighted_controlVariateDist_le hn hconv hsmooth hL hxStar hρ0.le x w) hcW_nonneg
  have hLsum_pos : 0 < 6 * avgSmoothness L + L_F :=
    add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (avgSmoothness_pos hn hL)) hsmoothF.nonneg
  have hη_mul : η * (6 * avgSmoothness L + L_F) ≤ 1 := (le_div_iff₀ hLsum_pos).mp hη_le
  have hη_coeff : 0 ≤ 1 - 6 * η * avgSmoothness L - η * L_F := by linarith
  have hf_sub : 0 ≤ TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar :=
    sub_nonneg.mpr (hxStar (mem_univ x))
  have hdrop :
      0 ≤ 2 * η * (1 - 6 * η * avgSmoothness L - η * L_F) *
        (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) :=
    mul_nonneg (mul_nonneg (by positivity) hη_coeff) hf_sub
  have hcW_comb :
      2 * η ^ 2 * avgSmoothness L * controlVariateDist L g xStar w +
          cW * (2 * ρ * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) +
            (1 - ρ) * controlVariateDist L g xStar w) =
        8 * η ^ 2 * avgSmoothness L * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) +
          (1 - ρ / 2) * (cW * controlVariateDist L g xStar w) := by
    dsimp only [cW]
    field_simp [hρ0.ne']
    ring
  have hrate_x :
      (1 - η * μ) * ‖x - xStar‖ ^ 2 ≤ asLsvrgRate η μ ρ * ‖x - xStar‖ ^ 2 := by
    rw [asLsvrgRate_def]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hrate_w :
      (1 - ρ / 2) * (cW * controlVariateDist L g xStar w) ≤
        asLsvrgRate η μ ρ * (cW * controlVariateDist L g xStar w) := by
    rw [asLsvrgRate_def]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg hcW_nonneg (controlVariateDist_nonneg (fun i ↦ (hL i).le) g xStar w))
  have hcomb :
      ∑ ab : Fin n × Bool, stepTransProb pPol ρ hist ab *
          asLsvrgStrongLyapunov L g η ρ xStar (asLsvrgXStep η x (gEst ab.1))
            (coinFlipUpdate x w ab.2) ≤
        (1 - η * μ) * ‖x - xStar‖ ^ 2 + (1 - ρ / 2) * (cW * controlVariateDist L g xStar w) +
          η ^ 2 * (effSamplingVar g x w p - effSamplingVar g x w (importanceSamplingDist L)) -
          2 * η * (1 - 6 * η * avgSmoothness L - η * L_F) *
            (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) := by
    have h1 := mul_le_mul_of_nonneg_left hgrad_bd (sq_nonneg η)
    have h2 := mul_le_mul_of_nonneg_left
      (add_le_add_right hvar_bd (‖TauCeti.finiteSumGrad g x‖ ^ 2)) (sq_nonneg η)
    have h3 := mul_le_mul_of_nonneg_left his_bd (sq_nonneg η)
    linarith
  rw [asLsvrgStrongLyapunov_def]
  change _ ≤ asLsvrgRate η μ ρ * (‖x - xStar‖ ^ 2 + cW * controlVariateDist L g xStar w) + _
  linarith

/-- Conditional one-step contraction of `asLsvrgStrongLyapunov` under strong convexity of
`TauCeti.finiteSumObj f` and $\eta \le 1 / (6 \bar{L} + L_F)$. -/
theorem condExp_asLsvrgStrongLyapunov_succ_le {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ i : Fin n, 0 < L i) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {L_F : ℝ} (hsmoothF : TauCeti.HasLipschitzGrad L_F (TauCeti.finiteSumObj f)
      (TauCeti.finiteSumGrad g))
    {μ : ℝ} (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {η ρ : ℝ} (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / (6 * avgSmoothness L + L_F))
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {pPol : List (Fin n × Bool) → Fin n → ℝ} (hpPol : ∀ hist, IsProbDist (pPol hist))
    (hpPos : ∀ hist i, 0 < pPol hist i) (x₀ w₀ : E) (t : ℕ) :
    let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
    let x := asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀
    let w := asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀
    μMeas[fun ω ↦ asLsvrgStrongLyapunov L g η ρ xStar (x (t + 1) ω) (w (t + 1) ω) |
        prefixFiltration (Fin n × Bool) t] ≤ᵐ[μMeas]
      fun ω ↦ asLsvrgRate η μ ρ * asLsvrgStrongLyapunov L g η ρ xStar (x t ω) (w t ω) +
        η ^ 2 * (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
          effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) := by
  dsimp only
  let G : List (Fin n × Bool) → Fin n × Bool → ℝ := fun hist ab ↦
    let cur := asLsvrgWordState g (fun _ ↦ η) pPol x₀ w₀ hist
    asLsvrgStrongLyapunov L g η ρ xStar
      (asLsvrgXStep η cur.1 (asLsvrgGradEst g cur.1 cur.2 (pPol hist) ab.1))
      (coinFlipUpdate cur.1 cur.2 ab.2)
  have hce := condExp_eval_succ pPol hpPol hρ0.le hρ1 t G
  have heq :
      (fun ω ↦ asLsvrgStrongLyapunov L g η ρ xStar
        (asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀ (t + 1) ω)
        (asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀ (t + 1) ω)) =
        fun ω ↦ G (prefixList t ω) (ω t) := by
    funext ω
    simp only [G, asLsvrgIterX_succ, asLsvrgIterW_succ, asLsvrgIterGrad_def, asLsvrgIterX_def,
      asLsvrgIterW_def]
  rw [heq]
  refine hce.trans_le (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [G]
  simpa only [asLsvrgIterX_def, asLsvrgIterW_def] using
    asLsvrgStrongLyapunov_step_sum_le hn hL hconv hsmooth hsmoothF hstrong hxStar hη0 hη_le hρ0
      hpPol hpPos (prefixList t ω)
      (asLsvrgWordState g (fun _ ↦ η) pPol x₀ w₀ (prefixList t ω)).1
      (asLsvrgWordState g (fun _ ↦ η) pPol x₀ w₀ (prefixList t ω)).2

/-- Convergence rate of AS-LSVRG under strong convexity (repaired variance-gap summation over
$t = 0, \dots, T - 1$ with exponent $\alpha_1^{T - 1 - t}$). -/
theorem asLsvrg_strongConvex_convergence {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ i : Fin n, 0 < L i) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {L_F : ℝ} (hsmoothF : TauCeti.HasLipschitzGrad L_F (TauCeti.finiteSumObj f)
      (TauCeti.finiteSumGrad g))
    {μ : ℝ} (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {η ρ : ℝ} (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / (6 * avgSmoothness L + L_F))
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {pPol : List (Fin n × Bool) → Fin n → ℝ} (hpPol : ∀ hist, IsProbDist (pPol hist))
    (hpPos : ∀ hist i, 0 < pPol hist i) (x₀ w₀ : E) (T : ℕ) :
    let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
    let x := asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀
    let w := asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀
    ∫ ω, asLsvrgStrongLyapunov L g η ρ xStar (x T ω) (w T ω) ∂μMeas ≤
      asLsvrgRate η μ ρ ^ T * asLsvrgStrongLyapunov L g η ρ xStar x₀ w₀ +
        η ^ 2 * ∑ t ∈ Finset.range T, asLsvrgRate η μ ρ ^ (T - 1 - t) *
          ∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
            effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas := by
  dsimp only
  let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
  let x := asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀
  let w := asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀
  let A : ℕ → ℝ := fun t ↦ ∫ ω, asLsvrgStrongLyapunov L g η ρ xStar (x t ω) (w t ω) ∂μMeas
  let B : ℕ → ℝ := fun t ↦
    η ^ 2 * ∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
      effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas
  have hrate_nonneg : 0 ≤ asLsvrgRate η μ ρ := by
    rw [asLsvrgRate_def]
    exact le_max_of_le_right (by linarith)
  have hstep : ∀ t : ℕ, A (t + 1) ≤ asLsvrgRate η μ ρ * A t + B t := fun t ↦ by
    let G : List (Fin n × Bool) → Fin n × Bool → ℝ := fun hist ab ↦
      let cur := asLsvrgWordState g (fun _ ↦ η) pPol x₀ w₀ hist
      asLsvrgStrongLyapunov L g η ρ xStar
        (asLsvrgXStep η cur.1 (asLsvrgGradEst g cur.1 cur.2 (pPol hist) ab.1))
        (coinFlipUpdate cur.1 cur.2 ab.2)
    let H₁ : List (Fin n × Bool) → ℝ := fun hist ↦
      let cur := asLsvrgWordState g (fun _ ↦ η) pPol x₀ w₀ hist
      asLsvrgStrongLyapunov L g η ρ xStar cur.1 cur.2
    let H₂ : List (Fin n × Bool) → ℝ := fun hist ↦
      let cur := asLsvrgWordState g (fun _ ↦ η) pPol x₀ w₀ hist
      effSamplingVar g cur.1 cur.2 (pPol hist) -
        effSamplingVar g cur.1 cur.2 (importanceSamplingDist L)
    let H : List (Fin n × Bool) → ℝ := fun hist ↦
      asLsvrgRate η μ ρ * H₁ hist + η ^ 2 * H₂ hist
    have hce := condExp_asLsvrgStrongLyapunov_succ_le hn hL hconv hsmooth hsmoothF hstrong hxStar
      hη0 hη_le hρ0 hρ1 hpPol hpPos x₀ w₀ t
    have hG_eq : (fun ω ↦ asLsvrgStrongLyapunov L g η ρ xStar (x (t + 1) ω) (w (t + 1) ω)) =
        fun ω ↦ G (prefixList t ω) (ω t) := by
      funext ω
      dsimp only [G, x, w]
      rw [asLsvrgIterX_succ, asLsvrgIterW_succ, asLsvrgIterGrad_def, asLsvrgIterX_def,
        asLsvrgIterW_def]
    have hH_eq :
        (fun ω ↦ asLsvrgRate η μ ρ * asLsvrgStrongLyapunov L g η ρ xStar (x t ω) (w t ω) +
          η ^ 2 * (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
            effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L))) =
        fun ω ↦ H (prefixList t ω) := by
      funext ω
      dsimp only [H, H₁, H₂, x, w]
      rw [asLsvrgIterX_def, asLsvrgIterW_def]
    have hle_GH : μMeas[fun ω ↦ G (prefixList t ω) (ω t) | prefixFiltration (Fin n × Bool) t]
        ≤ᵐ[μMeas] fun ω ↦ H (prefixList t ω) := by
      rw [← hG_eq, ← hH_eq]
      exact hce
    have hint_raw := integral_le_of_condExp_le hn pPol hpPol hρ0.le hρ1 t G H hle_GH
    have hint1 : Integrable (fun ω ↦ H₁ (prefixList t ω)) μMeas :=
      integrable_comp_prefixList_normed hn μMeas t H₁
    have hint2 : Integrable (fun ω ↦ H₂ (prefixList t ω)) μMeas :=
      integrable_comp_prefixList_normed hn μMeas t H₂
    have hA_t : A t = ∫ ω, H₁ (prefixList t ω) ∂μMeas := by
      dsimp only [A, H₁, x, w]
      simp_rw [asLsvrgIterX_def, asLsvrgIterW_def]
    have hB_t : B t = η ^ 2 * ∫ ω, H₂ (prefixList t ω) ∂μMeas := by
      dsimp only [B, H₂, x, w]
      simp_rw [asLsvrgIterX_def, asLsvrgIterW_def]
    have hRHS_eq : ∫ ω, H (prefixList t ω) ∂μMeas = asLsvrgRate η μ ρ * A t + B t := by
      dsimp only [H]
      rw [integral_add (hint1.const_mul _) (hint2.const_mul _),
        integral_const_mul, integral_const_mul, ← hA_t, ← hB_t]
    dsimp only [A]
    rw [hG_eq]
    exact hint_raw.trans_eq hRHS_eq
  have hunroll := linear_rec_le_pow_add_sum hrate_nonneg hstep T
  have hA0 : A 0 = asLsvrgStrongLyapunov L g η ρ xStar x₀ w₀ := by
    dsimp only [A, x, w]
    simp_rw [asLsvrgIterX_zero, asLsvrgIterW_zero]
    simp [μMeas]
  rw [hA0] at hunroll
  have hBsum : ∑ t ∈ Finset.range T, asLsvrgRate η μ ρ ^ (T - 1 - t) * B t =
      η ^ 2 * ∑ t ∈ Finset.range T, asLsvrgRate η μ ρ ^ (T - 1 - t) *
        ∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
          effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by dsimp only [B]; ring
  rw [← hBsum]
  exact hunroll

/-- Instantiation of strongly convex AS-LSVRG convergence to the coupled `AdaOSMD` adaptive
sampling policy `asLsvrgAdaOsmdPolicy`. -/
theorem asLsvrgAdaOsmd_strongConvex_convergence {n numE : ℕ} (hn : 0 < n) (hE : 0 < numE)
    {L : Fin n → ℝ} (hL : ∀ i : Fin n, 0 < L i) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {L_F : ℝ} (hsmoothF : TauCeti.HasLipschitzGrad L_F (TauCeti.finiteSumObj f)
      (TauCeti.finiteSumGrad g))
    {μ : ℝ} (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {η ρ α γ : ℝ} (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / (6 * avgSmoothness L + L_F))
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ηExp : Fin numE → ℝ) (x₀ w₀ : E) (T : ℕ) :
    let pPol := asLsvrgAdaOsmdPolicy g (fun _ ↦ η) α γ ηExp x₀ w₀
    let hpPol := isProbDist_asLsvrgAdaOsmdPolicy hn hE hα0 hα1 g (fun _ ↦ η) γ ηExp x₀ w₀
    let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
    let x := asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀
    let w := asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀
    ∫ ω, asLsvrgStrongLyapunov L g η ρ xStar (x T ω) (w T ω) ∂μMeas ≤
      asLsvrgRate η μ ρ ^ T * asLsvrgStrongLyapunov L g η ρ xStar x₀ w₀ +
        η ^ 2 * ∑ t ∈ Finset.range T, asLsvrgRate η μ ρ ^ (T - 1 - t) *
          ∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
            effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas :=
  asLsvrg_strongConvex_convergence hn hL hconv hsmooth hsmoothF hstrong hxStar hη0 hη_le hρ0 hρ1
    (isProbDist_asLsvrgAdaOsmdPolicy hn hE hα0 hα1 g (fun _ ↦ η) γ ηExp x₀ w₀)
    (asLsvrgAdaOsmdPolicy_pos hn hE hα0 hα1 g (fun _ ↦ η) γ ηExp x₀ w₀) x₀ w₀ T

/-- Specialization of strongly convex AS-LSVRG convergence to static importance sampling
$\mathbf{p}^{\mathrm{IS}}$, where the cumulative sampling variance-gap sum vanishes. -/
theorem asLsvrg_importanceSampling_strongConvex_convergence {n : ℕ} (hn : 0 < n)
    {L : Fin n → ℝ} (hL : ∀ i : Fin n, 0 < L i) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {L_F : ℝ} (hsmoothF : TauCeti.HasLipschitzGrad L_F (TauCeti.finiteSumObj f)
      (TauCeti.finiteSumGrad g))
    {μ : ℝ} (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {η ρ : ℝ} (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / (6 * avgSmoothness L + L_F))
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (x₀ w₀ : E) (T : ℕ) :
    let pPol : List (Fin n × Bool) → Fin n → ℝ := fun _ ↦ importanceSamplingDist L
    let hpPol : ∀ hist, IsProbDist (pPol hist) := fun _ ↦ isProbDist_importanceSamplingDist hn hL
    let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
    let x := asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀
    let w := asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀
    ∫ ω, asLsvrgStrongLyapunov L g η ρ xStar (x T ω) (w T ω) ∂μMeas ≤
      asLsvrgRate η μ ρ ^ T * asLsvrgStrongLyapunov L g η ρ xStar x₀ w₀ := by
  have hmain := asLsvrg_strongConvex_convergence hn hL hconv hsmooth hsmoothF hstrong hxStar
    hη0 hη_le hρ0 hρ1 (fun _ ↦ isProbDist_importanceSamplingDist hn hL)
    (fun _ i ↦ importanceSamplingDist_pos hn hL i) x₀ w₀ T
  simpa using hmain

/-- Quantitative $\epsilon$-accuracy guarantee under an exponential power threshold. -/
theorem asLsvrg_strongConvex_eps_accuracy_of_pow_le {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ i : Fin n, 0 < L i) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {L_F : ℝ} (hsmoothF : TauCeti.HasLipschitzGrad L_F (TauCeti.finiteSumObj f)
      (TauCeti.finiteSumGrad g))
    {μ : ℝ} (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {η ρ : ℝ} (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / (6 * avgSmoothness L + L_F))
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {pPol : List (Fin n × Bool) → Fin n → ℝ} (hpPol : ∀ hist, IsProbDist (pPol hist))
    (hpPos : ∀ hist i, 0 < pPol hist i) (x₀ w₀ : E) (T : ℕ) {C ε : ℝ}
    (hvar :
      let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
      let x := asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀
      let w := asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀
      ∑ t ∈ Finset.range T, asLsvrgRate η μ ρ ^ (T - 1 - t) *
        ∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
          effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas ≤
        C * asLsvrgRate η μ ρ ^ T)
    (hpow : asLsvrgRate η μ ρ ^ T * (asLsvrgStrongLyapunov L g η ρ xStar x₀ w₀ + η ^ 2 * C) ≤ ε) :
    let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
    let x := asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀
    ∫ ω, ‖x T ω - xStar‖ ^ 2 ∂μMeas ≤ ε := by
  dsimp only at hvar ⊢
  let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
  let x := asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀
  let w := asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀
  have hnorm_le : ∀ ω, ‖x T ω - xStar‖ ^ 2 ≤
      asLsvrgStrongLyapunov L g η ρ xStar (x T ω) (w T ω) := fun ω ↦ by
    rw [asLsvrgStrongLyapunov_def]
    have h2 : 0 ≤ 4 * η ^ 2 * avgSmoothness L / ρ * controlVariateDist L g xStar (w T ω) :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (avgSmoothness_pos hn hL).le) hρ0.le)
        (controlVariateDist_nonneg (fun i ↦ (hL i).le) g xStar _)
    linarith
  have hx_eq : (fun ω ↦ ‖x T ω - xStar‖ ^ 2) = fun ω ↦
      ‖(asLsvrgWordState g (fun _ ↦ η) pPol x₀ w₀ (prefixList T ω)).1 - xStar‖ ^ 2 := by
    funext ω
    dsimp only [x]
    rw [asLsvrgIterX_def]
  have hint_n : Integrable (fun ω ↦ ‖x T ω - xStar‖ ^ 2) μMeas := by
    rw [hx_eq]
    exact integrable_comp_prefixList_normed hn μMeas T fun hist ↦
      ‖(asLsvrgWordState g (fun _ ↦ η) pPol x₀ w₀ hist).1 - xStar‖ ^ 2
  have hL_eq : (fun ω ↦ asLsvrgStrongLyapunov L g η ρ xStar (x T ω) (w T ω)) = fun ω ↦
      let cur := asLsvrgWordState g (fun _ ↦ η) pPol x₀ w₀ (prefixList T ω)
      asLsvrgStrongLyapunov L g η ρ xStar cur.1 cur.2 := by
    funext ω
    dsimp only [x, w]
    rw [asLsvrgIterX_def, asLsvrgIterW_def]
  have hint_L : Integrable (fun ω ↦ asLsvrgStrongLyapunov L g η ρ xStar (x T ω) (w T ω)) μMeas := by
    rw [hL_eq]
    exact integrable_comp_prefixList_normed hn μMeas T fun hist ↦
      let cur := asLsvrgWordState g (fun _ ↦ η) pPol x₀ w₀ hist
      asLsvrgStrongLyapunov L g η ρ xStar cur.1 cur.2
  have h1 : ∫ ω, ‖x T ω - xStar‖ ^ 2 ∂μMeas ≤
      ∫ ω, asLsvrgStrongLyapunov L g η ρ xStar (x T ω) (w T ω) ∂μMeas :=
    integral_mono hint_n hint_L hnorm_le
  have h2 := asLsvrg_strongConvex_convergence hn hL hconv hsmooth hsmoothF hstrong hxStar hη0 hη_le
    hρ0 hρ1 hpPol hpPos x₀ w₀ T
  have h3 := mul_le_mul_of_nonneg_left hvar (sq_nonneg η)
  linarith

/-- Logarithmic iteration complexity bound for strongly convex AS-LSVRG: when the variance-gap sum
is bounded by $C \alpha_1^T$, $T \ge \frac{\log((\Phi^0 + \eta^2 C) / \epsilon)}{\log(1/\alpha_1)}$
guarantees $\mathbb{E}[\Vert x^T - x^\star \Vert^2] \le \epsilon$. -/
theorem asLsvrg_strongConvex_eps_accuracy {n : ℕ} (hn : 0 < n) {L : Fin n → ℝ}
    (hL : ∀ i : Fin n, 0 < L i) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {L_F : ℝ} (hsmoothF : TauCeti.HasLipschitzGrad L_F (TauCeti.finiteSumObj f)
      (TauCeti.finiteSumGrad g))
    {μ : ℝ} (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f)) (hμ : 0 < μ)
    {xStar : E} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {η ρ : ℝ} (hη0 : 0 < η) (hη_le : η ≤ 1 / (6 * avgSmoothness L + L_F))
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {pPol : List (Fin n × Bool) → Fin n → ℝ} (hpPol : ∀ hist, IsProbDist (pPol hist))
    (hpPos : ∀ hist i, 0 < pPol hist i) (x₀ w₀ : E) (T : ℕ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hvar :
      let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
      let x := asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀
      let w := asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀
      ∑ t ∈ Finset.range T, asLsvrgRate η μ ρ ^ (T - 1 - t) *
        ∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
          effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas ≤
        C * asLsvrgRate η μ ρ ^ T)
    (hT : Real.log ((asLsvrgStrongLyapunov L g η ρ xStar x₀ w₀ + η ^ 2 * C) / ε) /
      Real.log (1 / asLsvrgRate η μ ρ) ≤ (T : ℝ)) :
    let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
    let x := asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀
    ∫ ω, ‖x T ω - xStar‖ ^ 2 ∂μMeas ≤ ε := by
  set α₁ := asLsvrgRate η μ ρ
  set M := asLsvrgStrongLyapunov L g η ρ xStar x₀ w₀ + η ^ 2 * C
  have hα_pos : 0 < α₁ := by
    dsimp only [α₁]
    rw [asLsvrgRate_def]
    exact lt_max_of_lt_right (by linarith)
  have hα_lt : α₁ < 1 := by
    dsimp only [α₁]
    rw [asLsvrgRate_def]
    exact max_lt (by linarith [mul_pos hη0 hμ]) (by linarith)
  have hM_nonneg : 0 ≤ M := add_nonneg
    (asLsvrgStrongLyapunov_nonneg (fun i ↦ (hL i).le) g η hρ0.le xStar x₀ w₀)
    (mul_nonneg (sq_nonneg _) hC)
  have hpow : α₁ ^ T * M ≤ ε := by
    rcases hM_nonneg.eq_or_lt with hM0 | hMpos
    · rw [← hM0, mul_zero]; exact hε.le
    · have hlog_pos : 0 < Real.log (1 / α₁) := Real.log_pos ((one_lt_div hα_pos).mpr hα_lt)
      have hmul := (div_le_iff₀ hlog_pos).mp hT
      have hlog_inv : Real.log (1 / α₁) = -Real.log α₁ := by rw [one_div, Real.log_inv]
      rw [Real.log_div hMpos.ne' hε.ne', hlog_inv] at hmul
      have hlog_le : Real.log (α₁ ^ T * M / ε) ≤ 0 := by
        rw [Real.log_div (mul_pos (pow_pos hα_pos T) hMpos).ne' hε.ne',
          Real.log_mul (pow_pos hα_pos T).ne' hMpos.ne', Real.log_pow]
        linarith
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (div_pos (mul_pos (pow_pos hα_pos T) hMpos) hε), Real.exp_zero] at hexp
      exact (div_le_one hε).mp hexp
  exact asLsvrg_strongConvex_eps_accuracy_of_pow_le hn hL hconv hsmooth hsmoothF hstrong hxStar
    hη0.le hη_le hρ0 hρ1 hpPol hpPos x₀ w₀ T hvar hpow

end StronglyConvex

end Papers.arxiv_2201_13387
