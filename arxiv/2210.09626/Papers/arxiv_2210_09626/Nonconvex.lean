module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Agafonov, Brahim Erraji, Martin
   Takáč, "FLECS-CGD: A Federated Learning Second-Order Framework via Compression and Sketching
   with Compressed Gradient Differences", arXiv:2210.09626 (v1),
   https://arxiv.org/abs/2210.09626. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2210_09626.Preliminaries
public import Papers.arxiv_2210_09626.MatrixOperators
public import Papers.arxiv_2210_09626.Algorithm
public import Papers.arxiv_2210_09626.AlgorithmMoments

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity

/-!
# FLECS-CGD Nonconvex Convergence Theorem and Corollary (Theorem 2 and Corollary 1)

Formalization of the nonconvex stationarity theorem and $O(1/\sqrt{K})$ step-size corollary
(Theorem 2 / `\label{thm:nonconvex}` & Corollary 1 / `\label{cor:nonconvex}`, Section 4 &
Appendix C.3) of Agafonov, Erraji, and Takáč (arXiv:2210.09626v1), together with a joint
non-vacuity witness on a non-degenerate multi-worker process and verified counterexamples for the
compiled-source compression-step-size and denominator discrepancies.

## Main declarations

* `nonconvexLyapunov`, `nonconvexLyapunov_def`, `nonconvexLyapunov_nonneg`.
* `IsFlecsCgdProcess.nonconvex_f_step_le` (`main.tex`, line 837).
* `IsFlecsCgdProcess.nonconvex_memory_avg_step_le` (`main.tex`, line 845).
* `IsFlecsCgdProcess.nonconvex_lyapunov_step_le` (`main.tex`, lines 853–870).
* `IsFlecsCgdProcess.nonconvex_avg_grad_sq_le` (Theorem 2 / `\label{thm:nonconvex}`).
* `IsFlecsCgdProcess.nonconvex_avg_grad_sq_le_corollary` (Corollary 1 / `\label{cor:nonconvex}`).
* `exists_nontrivial_nonconvex_witness`.
* `erratum_nonconvex_T_gamma_alpha_counterexample`,
  `erratum_nonconvex_corollary_denom_counterexample`.

## Formalization Notes

* **Nonconvex compression-step-size quadratic $T(\gamma, \alpha)$ (`main.tex`, lines 317, 822,
  853–864)**: In line 853, the factor $c \frac{L \alpha^2}{2}$ was omitted before
  $\frac{\gamma_k^2 \omega - \gamma_k(1 - \gamma_k)}{n}$, and lines 860–864 solve a mismatched
  inequality; `nonconvex_lyapunov_step_le` and `nonconvex_avg_grad_sq_le` use the exact
  condition $\mu_2^2 \frac{\omega}{n} + c((\omega + 1)\gamma^2 - \gamma) \le 0$ (and
  `erratum_nonconvex_T_gamma_alpha_counterexample` witnesses the paper's quadratic failure).
* **Nonconvex Theorem 2 and Corollary 1 (`main.tex`, lines 319, 327, 824, 886, 892–901)**:
  Theorem 2's proof derives $2 c \gamma L \alpha \zeta^2$ and $(\mu_2^2 + 2 c \gamma) L \alpha
  \sigma^2$ at line 886 (sharpened here to $(\frac{\mu_2^2}{n} + 2 c \gamma) L \alpha \sigma^2$),
  while the theorem display omits $\gamma$ and $\alpha$; Corollary 1 claims
  $2\mu_1 - L\alpha\mu_2^2 - 2c L\alpha\gamma \ge 1$ under
  $\alpha = \frac{2\mu_1 - 1}{L(\mu_2^2 + 2c\gamma)\sqrt{K}}$ (which requires $\mu_1 > 1/2$ and
  fails when $\mu_1 < 1/2$, $K > 1$; see `erratum_nonconvex_corollary_denom_counterexample`) and
  simplifies the error coefficients assuming $2\mu_1 - 1 > 0$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2210_09626

/-! ### Private Helpers -/

private lemma integrable_sq_norm_of_memLp {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {P : Measure Ω} {f : Ω → H} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma integrable_inner_two_real {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {P : Measure Ω} {f g : Ω → H} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hf hg)

private lemma memLp_toEuclideanLin_apply {Ω : Type*} {ℱ mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {d : ℕ}
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} {v : Ω → EuclideanSpace ℝ (Fin d)}
    (hA_meas : StronglyMeasurable[ℱ] A) (hℱ_le : ℱ ≤ mΩ) (μ₂ : ℝ)
    (hA_bound : ∀ ω u, ‖(A ω).toEuclideanLin u‖ ≤ μ₂ * ‖u‖)
    (hv_mem : MemLp v 2 P) :
    MemLp (fun ω ↦ (A ω).toEuclideanLin (v ω)) 2 P := by
  have hcomp : (fun ω ↦ (A ω).toEuclideanLin (v ω)) =
      fun ω ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm
        (fun k ↦ ∑ j : Fin d, A ω k j * (v ω).ofLp j) := by
    ext ω k; simp [Matrix.mulVec, dotProduct]
  have hcont : Continuous fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      (EuclideanSpace.equiv (Fin d) ℝ).symm (fun k ↦ ∑ j : Fin d, p.1 k j * p.2.ofLp j) := by
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun k ↦ ?_)
    fun_prop
  have haesm : AEStronglyMeasurable (fun ω ↦ (A ω).toEuclideanLin (v ω)) P := by
    rw [hcomp]
    exact hcont.comp_aestronglyMeasurable
      (((hA_meas.mono hℱ_le).aestronglyMeasurable).prodMk hv_mem.aestronglyMeasurable)
  exact (hv_mem.norm.const_mul μ₂).mono' haesm (ae_of_all _ fun ω ↦ hA_bound ω (v ω))

private lemma integrable_obj_sub_lower_bound {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {F : E → ℝ} {gradF : E → E} {L F_star : ℝ}
    (hsmooth : IsLSmoothDiff L F gradF) (hlower : ∀ x : E, F_star ≤ F x)
    {w : Ω → E} (hw_meas : AEStronglyMeasurable w P) (hw_mem : MemLp w 2 P) :
    Integrable (fun ω ↦ F (w ω) - F_star) P := by
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun x ↦ (hsmooth.hasGradientAt x).continuousAt
  have hmeas : AEStronglyMeasurable (fun ω ↦ F (w ω) - F_star) P :=
    (hF_cont.comp_aestronglyMeasurable hw_meas).sub aestronglyMeasurable_const
  have hbound : ∀ ω : Ω,
      ‖F (w ω) - F_star‖ ≤
        (F 0 - F_star) + ‖gradF 0‖ * ‖w ω‖ + (L / 2) * ‖w ω‖ ^ 2 := by
    intro ω
    have hnn : 0 ≤ F (w ω) - F_star := sub_nonneg.mpr (hlower (w ω))
    have hupper := hsmooth.quad_upper_bound 0 (w ω)
    simp only [sub_zero, zero_sub, norm_neg] at hupper
    have hcs : ⟪gradF 0, w ω⟫_ℝ ≤ ‖gradF 0‖ * ‖w ω‖ := real_inner_le_norm _ _
    rw [Real.norm_of_nonneg hnn]
    linarith
  have hint_norm : Integrable (fun ω ↦ ‖w ω‖) P := hw_mem.norm.integrable one_le_two
  have hint_sq : Integrable (fun ω ↦ ‖w ω‖ ^ 2) P := integrable_sq_norm_of_memLp hw_mem
  have hint_dom : Integrable (fun ω ↦ (F 0 - F_star) + ‖gradF 0‖ * ‖w ω‖ +
      (L / 2) * ‖w ω‖ ^ 2) P :=
    ((integrable_const _).add (hint_norm.const_mul _)).add (hint_sq.const_mul _)
  exact hint_dom.mono' hmeas (ae_of_all _ hbound)

private lemma sum_telescoping_le {u d_seq : ℕ → ℝ} {c_coef B : ℝ}
    (hstep : ∀ k : ℕ, u (k + 1) ≤ u k - c_coef * d_seq k + B) (K : ℕ) :
    c_coef * ∑ j ∈ Finset.range K, d_seq j ≤ u 0 - u K + (K : ℝ) * B := by
  induction K with
  | zero => simp
  | @succ K ih =>
    have hk := hstep K
    rw [Finset.sum_range_succ, mul_add, Nat.cast_succ, add_mul, one_mul]
    linarith

/-! ### 1. Nonconvex Convergence (Theorem 2 and Corollary 1) -/

section Nonconvex

variable {Ω_prob : Type*} {mΩ : MeasurableSpace Ω_prob} {n d m : ℕ}
  {P : Measure Ω_prob} {ℱ ℋ 𝒢 : Filtration ℕ mΩ}
  {w : ℕ → Ω_prob → EuclideanSpace ℝ (Fin d)}
  {h : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d)}
  {B : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin d) ℝ}
  {S : ℕ → Ω_prob → Matrix (Fin d) (Fin m) ℝ}
  {g : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d)}
  {Y : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ}
  {c : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d)}
  {C : ℕ → Fin n → Ω_prob → Matrix (Fin d) (Fin m) ℝ}
  {α γ : ℕ → ℝ} {ω_comp ω_trunc Ω_trunc : ℝ}
  {hessRule : FlecsHessianRule} {dirRule : FlecsDirectionRule}
  {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

local notation "FlecsProc" =>
  IsFlecsCgdProcess P ℱ ℋ 𝒢 w h B S g Y c C α γ ω_comp ω_trunc Ω_trunc hessRule dirRule gradF

/-- Lyapunov function for nonconvex FLECS-CGD convergence:
$$\bar{\kappa}_k = \mathbb{E}[F(w_k) - F_*] +
\frac{c_{\mathrm{lyap}} L \alpha_0^2}{2 n}
\sum_{i=1}^n \mathbb{E}[\|h_k^i - h_*^i\|^2].$$ -/
def nonconvexLyapunov (P : Measure Ω_prob) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℕ → Ω_prob → EuclideanSpace ℝ (Fin d))
    (h : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d))
    (F_star : ℝ) (h_star : Fin n → EuclideanSpace ℝ (Fin d))
    (c_lyap L α₀ : ℝ) (k : ℕ) : ℝ :=
  ∫ ω, (fedAvgObj f (w k ω) - F_star) ∂P +
    (c_lyap * L * α₀ ^ 2 / (2 * (n : ℝ))) *
      ∑ i : Fin n, ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P

/-- Definitional unfolding of `nonconvexLyapunov`. -/
theorem nonconvexLyapunov_def (P : Measure Ω_prob) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℕ → Ω_prob → EuclideanSpace ℝ (Fin d))
    (h : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d))
    (F_star : ℝ) (h_star : Fin n → EuclideanSpace ℝ (Fin d))
    (c_lyap L α₀ : ℝ) (k : ℕ) :
    nonconvexLyapunov P f w h F_star h_star c_lyap L α₀ k =
      ∫ ω, (fedAvgObj f (w k ω) - F_star) ∂P +
        (c_lyap * L * α₀ ^ 2 / (2 * (n : ℝ))) *
          ∑ i : Fin n, ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P := rfl

/-- Nonnegativity of `nonconvexLyapunov` when `F_star ≤ fedAvgObj f x` everywhere and
`0 ≤ c_lyap`, `0 < L`. -/
theorem nonconvexLyapunov_nonneg
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_star : ℝ} (hF_smooth : IsLSmoothDiff L (fedAvgObj f) (fedAvgGrad gradF))
    (hF_lower : ∀ x : EuclideanSpace ℝ (Fin d), F_star ≤ fedAvgObj f x)
    (h_star : Fin n → EuclideanSpace ℝ (Fin d)) {c_lyap α₀ : ℝ} (hc0 : 0 ≤ c_lyap) (k : ℕ) :
    0 ≤ nonconvexLyapunov P f w h F_star h_star c_lyap L α₀ k := by
  have hf_nn : 0 ≤ ∫ ω, (fedAvgObj f (w k ω) - F_star) ∂P :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (hF_lower (w k ω))
  have hh_nn : 0 ≤ (c_lyap * L * α₀ ^ 2 / (2 * (n : ℝ))) *
      ∑ i : Fin n, ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P :=
    mul_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg hc0 hF_smooth.pos.le) (sq_nonneg _))
        (mul_nonneg (by norm_num) (Nat.cast_nonneg n)))
      (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _)
  exact add_nonneg hf_nn hh_nn

/-- One-step function-value inequality in the nonconvex case (`main.tex`, line 837, with sharp
`avgVarBound σ / n` variance term). -/
theorem IsFlecsCgdProcess.nonconvex_f_step_le [IsProbabilityMeasure P] (hp : FlecsProc)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_star μ₁ μ₂ α₀ : ℝ}
    (hF_smooth : IsLSmoothDiff L (fedAvgObj f) (fedAvgGrad gradF))
    (hF_lower : ∀ x : EuclideanSpace ℝ (Fin d), F_star ≤ fedAvgObj f x)
    (hbnd : FlecsDirectionBounds ω_trunc Ω_trunc dirRule μ₁ μ₂)
    (hα_const : ∀ k, α k = α₀) (hα_pos : 0 < α₀)
    {σ : Fin n → ℝ} (hvar : HasBoundedGradVariance P ℋ g gradF w σ) (k : ℕ) :
    ∫ ω, (fedAvgObj f (w (k + 1) ω) - F_star) ∂P ≤
      ∫ ω, (fedAvgObj f (w k ω) - F_star) ∂P +
        α₀ * (L * α₀ * μ₂ ^ 2 / 2 - μ₁) * ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P +
        (L * α₀ ^ 2 * μ₂ ^ 2 * ω_comp / (2 * (n : ℝ) ^ 2)) *
          ∑ i : Fin n, ∫ ω, ‖g k i ω - h k i ω‖ ^ 2 ∂P +
        (L * α₀ ^ 2 * μ₂ ^ 2 / 2) * (avgVarBound σ / (n : ℝ)) := by
  obtain ⟨hμ₁_pos, hμ₁₂⟩ := hbnd.pos_le
  have hμ₂_pos : 0 < μ₂ := lt_of_lt_of_le hμ₁_pos hμ₁₂
  have hL_pos : 0 < L := hF_smooth.pos
  have hint_wk : Integrable (fun ω ↦ fedAvgObj f (w k ω) - F_star) P :=
    integrable_obj_sub_lower_bound hF_smooth hF_lower
      ((hp.stronglyMeasurable_w k).mono (ℱ.le k)).aestronglyMeasurable (hp.memLp_w k)
  have hint_wk1 : Integrable (fun ω ↦ fedAvgObj f (w (k + 1) ω) - F_star) P :=
    integrable_obj_sub_lower_bound hF_smooth hF_lower
      ((hp.stronglyMeasurable_w (k + 1)).mono (ℱ.le (k + 1))).aestronglyMeasurable
      (hp.memLp_w (k + 1))
  have hA_bound : ∀ ω v,
      ‖(flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin v‖ ≤ μ₂ * ‖v‖ := by
    intro ω v
    obtain ⟨hlo, hhi⟩ := hbnd.loewner_bounds k
      (flecsServerAvgMat (fun i ↦ B (k + 1) i ω))
      (flecsServerAvgMat (fun i ↦ flecsProcYtilde C B S k i ω))
      (flecsServerAvgMat (fun i ↦ flecsProcM S Y k i ω))
    exact norm_toEuclideanLin_le_of_le_smul_one hμ₁_pos.le hμ₁₂ hlo hhi v
  have hAv_mem : MemLp
      (fun ω ↦ (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
        (flecsProcGtildeAvg c h k ω)) 2 P :=
    memLp_toEuclideanLin_apply (hp.stronglyMeasurable_precond k) (ℋ.le k) μ₂ hA_bound
      (hp.memLp_gtildeAvg k)
  have hint_in : Integrable (fun ω ↦ ⟪fedAvgGrad gradF (w k ω),
      (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
        (flecsProcGtildeAvg c h k ω)⟫_ℝ) P :=
    integrable_inner_two_real (hp.memLp_fedAvgGrad_w k) hAv_mem
  have hint_norm_g : Integrable (fun ω ↦ ‖flecsProcGtildeAvg c h k ω‖ ^ 2) P :=
    integrable_sq_norm_of_memLp (hp.memLp_gtildeAvg k)
  have hint_norm_grad : Integrable (fun ω ↦ ‖fedAvgGrad gradF (w k ω)‖ ^ 2) P :=
    integrable_sq_norm_of_memLp (hp.memLp_fedAvgGrad_w k)
  have hpt : ∀ ω : Ω_prob,
      fedAvgObj f (w (k + 1) ω) - F_star ≤
        (fedAvgObj f (w k ω) - F_star) -
          α₀ * ⟪fedAvgGrad gradF (w k ω),
            (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
              (flecsProcGtildeAvg c h k ω)⟫_ℝ +
          (L * μ₂ ^ 2 * α₀ ^ 2 / 2) * ‖flecsProcGtildeAvg c h k ω‖ ^ 2 := by
    intro ω
    have hw1 : w (k + 1) ω = w k ω -
        α₀ • (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
          (flecsProcGtildeAvg c h k ω) := by
      rw [hp.w_succ_eq_sub_precond k ω, hα_const k]
    have hsm := hF_smooth.quad_upper_bound (w k ω) (w (k + 1) ω)
    have hyx : w (k + 1) ω - w k ω =
        -(α₀ • (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
          (flecsProcGtildeAvg c h k ω)) := by
      rw [hw1]; abel
    have hxy : w k ω - w (k + 1) ω =
        α₀ • (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
          (flecsProcGtildeAvg c h k ω) := by
      rw [hw1]; abel
    rw [hyx, hxy, inner_neg_right, real_inner_smul_right,
      norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow] at hsm
    have hAnorm : ‖(flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
        (flecsProcGtildeAvg c h k ω)‖ ^ 2 ≤ μ₂ ^ 2 * ‖flecsProcGtildeAvg c h k ω‖ ^ 2 := by
      have h1 := hA_bound ω (flecsProcGtildeAvg c h k ω)
      have hsq := sq_le_sq' (by
        linarith [norm_nonneg ((flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
          (flecsProcGtildeAvg c h k ω)), mul_nonneg hμ₂_pos.le
          (norm_nonneg (flecsProcGtildeAvg c h k ω))]) h1
      nlinarith
    have hLmul :
        (L / 2) * (α₀ ^ 2 * ‖(flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
            (flecsProcGtildeAvg c h k ω)‖ ^ 2) ≤
          (L * μ₂ ^ 2 * α₀ ^ 2 / 2) * ‖flecsProcGtildeAvg c h k ω‖ ^ 2 := by
      calc (L / 2) * (α₀ ^ 2 *
            ‖(flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
              (flecsProcGtildeAvg c h k ω)‖ ^ 2)
          ≤ (L / 2) * (α₀ ^ 2 * (μ₂ ^ 2 * ‖flecsProcGtildeAvg c h k ω‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAnorm (sq_nonneg _))
              (div_nonneg hL_pos.le (by norm_num))
        _ = (L * μ₂ ^ 2 * α₀ ^ 2 / 2) * ‖flecsProcGtildeAvg c h k ω‖ ^ 2 := by ring
    linarith only [hsm, hLmul]
  have hint_rhs : Integrable (fun ω ↦
      (fedAvgObj f (w k ω) - F_star) -
        α₀ * ⟪fedAvgGrad gradF (w k ω),
          (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
            (flecsProcGtildeAvg c h k ω)⟫_ℝ +
        (L * μ₂ ^ 2 * α₀ ^ 2 / 2) * ‖flecsProcGtildeAvg c h k ω‖ ^ 2) P :=
    (hint_wk.sub (hint_in.const_mul α₀)).add (hint_norm_g.const_mul _)
  have hE_step : ∫ ω, (fedAvgObj f (w (k + 1) ω) - F_star) ∂P ≤
      ∫ ω, (fedAvgObj f (w k ω) - F_star) ∂P -
        α₀ * ∫ ω, ⟪fedAvgGrad gradF (w k ω),
          (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
            (flecsProcGtildeAvg c h k ω)⟫_ℝ ∂P +
        (L * μ₂ ^ 2 * α₀ ^ 2 / 2) * ∫ ω, ‖flecsProcGtildeAvg c h k ω‖ ^ 2 ∂P := by
    calc ∫ ω, (fedAvgObj f (w (k + 1) ω) - F_star) ∂P
        ≤ ∫ ω, ((fedAvgObj f (w k ω) - F_star) -
            α₀ * ⟪fedAvgGrad gradF (w k ω),
              (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
                (flecsProcGtildeAvg c h k ω)⟫_ℝ +
            (L * μ₂ ^ 2 * α₀ ^ 2 / 2) * ‖flecsProcGtildeAvg c h k ω‖ ^ 2) ∂P :=
          integral_mono hint_wk1 hint_rhs hpt
      _ = ∫ ω, ((fedAvgObj f (w k ω) - F_star) -
            α₀ * ⟪fedAvgGrad gradF (w k ω),
              (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
                (flecsProcGtildeAvg c h k ω)⟫_ℝ) ∂P +
            ∫ ω, (L * μ₂ ^ 2 * α₀ ^ 2 / 2) * ‖flecsProcGtildeAvg c h k ω‖ ^ 2 ∂P :=
          integral_add (hint_wk.sub (hint_in.const_mul α₀)) (hint_norm_g.const_mul _)
      _ = ∫ ω, (fedAvgObj f (w k ω) - F_star) ∂P -
            α₀ * ∫ ω, ⟪fedAvgGrad gradF (w k ω),
              (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
                (flecsProcGtildeAvg c h k ω)⟫_ℝ ∂P +
            (L * μ₂ ^ 2 * α₀ ^ 2 / 2) * ∫ ω, ‖flecsProcGtildeAvg c h k ω‖ ^ 2 ∂P := by
          rw [integral_sub hint_wk (hint_in.const_mul α₀), integral_const_mul, integral_const_mul]
  have hE_inner_eq := hp.integral_inner_grad_precond_gtildeAvg_eq hbnd k
  have hE_inner_lb : μ₁ * ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P ≤
      ∫ ω, ⟪fedAvgGrad gradF (w k ω),
        (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
          (fedAvgGrad gradF (w k ω))⟫_ℝ ∂P := by
    have hpt_in : ∀ ω : Ω_prob, μ₁ * ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ≤
        ⟪fedAvgGrad gradF (w k ω),
          (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
            (fedAvgGrad gradF (w k ω))⟫_ℝ := by
      intro ω
      obtain ⟨hlo, _⟩ := hbnd.loewner_bounds k
        (flecsServerAvgMat (fun i ↦ B (k + 1) i ω))
        (flecsServerAvgMat (fun i ↦ flecsProcYtilde C B S k i ω))
        (flecsServerAvgMat (fun i ↦ flecsProcM S Y k i ω))
      exact le_inner_toEuclideanLin_of_smul_one_le hlo (fedAvgGrad gradF (w k ω))
    have hint_in_grad : Integrable (fun ω ↦ ⟪fedAvgGrad gradF (w k ω),
        (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
          (fedAvgGrad gradF (w k ω))⟫_ℝ) P :=
      integrable_inner_two_real (hp.memLp_fedAvgGrad_w k)
        (memLp_toEuclideanLin_apply (hp.stronglyMeasurable_precond k) (ℋ.le k) μ₂ hA_bound
          (hp.memLp_fedAvgGrad_w k))
    calc μ₁ * ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P
        = ∫ ω, μ₁ * ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P := (integral_const_mul _ _).symm
      _ ≤ ∫ ω, ⟪fedAvgGrad gradF (w k ω),
            (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
              (fedAvgGrad gradF (w k ω))⟫_ℝ ∂P :=
          integral_mono (hint_norm_grad.const_mul μ₁) hint_in_grad hpt_in
  have hE_gtilde_ub := hp.integral_norm_gtildeAvg_sq_le hvar k
  have h5 := mul_le_mul_of_nonneg_left hE_gtilde_ub (by positivity : 0 ≤ L * μ₂ ^ 2 * α₀ ^ 2 / 2)
  have h6 := mul_le_mul_of_nonneg_left hE_inner_lb hα_pos.le
  rw [← hE_inner_eq] at h6
  have hrew :
      (L * μ₂ ^ 2 * α₀ ^ 2 / 2) *
          (∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P +
            ω_comp / (n : ℝ) ^ 2 * ∑ i : Fin n, ∫ ω, ‖g k i ω - h k i ω‖ ^ 2 ∂P +
            avgVarBound σ / (n : ℝ)) =
        (L * α₀ ^ 2 * μ₂ ^ 2 / 2) * ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P +
          (L * α₀ ^ 2 * μ₂ ^ 2 * ω_comp / (2 * (n : ℝ) ^ 2)) *
            ∑ i : Fin n, ∫ ω, ‖g k i ω - h k i ω‖ ^ 2 ∂P +
          (L * α₀ ^ 2 * μ₂ ^ 2 / 2) * (avgVarBound σ / (n : ℝ)) := by ring
  linarith

/-- One-step average worker memory error inequality in the nonconvex setting (`main.tex`,
line 845), for `h_star i = gradF i x_star` at any stationary point `fedAvgGrad gradF x_star = 0`.
-/
theorem IsFlecsCgdProcess.nonconvex_memory_avg_step_le [IsProbabilityMeasure P] (hp : FlecsProc)
    (hn : 0 < n) {γ₀ ζ : ℝ} (hdiss : HasBoundedDissimilarity gradF ζ)
    (hγ_const : ∀ k, γ k = γ₀) (hγ_nn : 0 ≤ γ₀)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_stat : fedAvgGrad gradF x_star = 0)
    (h_star : Fin n → EuclideanSpace ℝ (Fin d)) (hh_star : ∀ i, h_star i = gradF i x_star)
    {σ : Fin n → ℝ} (hvar : HasBoundedGradVariance P ℋ g gradF w σ) (k : ℕ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖h (k + 1) i ω - h_star i‖ ^ 2 ∂P ≤
      (1 - γ₀) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P) +
        2 * γ₀ * ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P +
        4 * γ₀ * ζ ^ 2 +
        (γ₀ ^ 2 * ω_comp - γ₀ * (1 - γ₀)) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖g k i ω - h k i ω‖ ^ 2 ∂P) +
        2 * γ₀ * avgVarBound σ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hh_avg_norm : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖h_star i‖ ^ 2 ≤ ζ ^ 2 := by
    have hb := hdiss.bound x_star
    have hsub0 : ∀ i : Fin n, gradF i x_star - fedAvgGrad gradF x_star = h_star i := fun i ↦ by
      rw [hx_stat, sub_zero, hh_star]
    simpa only [hsub0] using hb
  have hmem_step : ∀ i : Fin n,
      ∫ ω, ‖h (k + 1) i ω - h_star i‖ ^ 2 ∂P ≤
        (1 - γ₀) * ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P +
          γ₀ * ∫ ω, ‖g k i ω - h_star i‖ ^ 2 ∂P +
          (γ₀ ^ 2 * ω_comp - γ₀ * (1 - γ₀)) * ∫ ω, ‖g k i ω - h k i ω‖ ^ 2 ∂P := by
    intro i
    simpa only [hγ_const k] using hp.integral_norm_h_next_sub_sq_le_nonconvex k i h_star
  have hg_split : ∀ i : Fin n,
      ∫ ω, ‖g k i ω - h_star i‖ ^ 2 ∂P ≤
        2 * ∫ ω, ‖gradF i (w k ω)‖ ^ 2 ∂P + 2 * (σ i) ^ 2 + 2 * ‖h_star i‖ ^ 2 := by
    intro i
    have hint_g : Integrable (fun ω ↦ ‖g k i ω‖ ^ 2) P :=
      integrable_sq_norm_of_memLp (hp.memLp_g k i)
    have hint_gh : Integrable (fun ω ↦ ‖g k i ω - h_star i‖ ^ 2) P :=
      integrable_sq_norm_of_memLp ((hp.memLp_g k i).sub (memLp_const (h_star i)))
    have hint_grad : Integrable (fun ω ↦ ‖gradF i (w k ω)‖ ^ 2) P :=
      integrable_sq_norm_of_memLp (hp.memLp_gradF_w k i)
    have hpt_para : ∀ ω : Ω_prob,
        ‖g k i ω - h_star i‖ ^ 2 ≤ 2 * ‖g k i ω‖ ^ 2 + 2 * ‖h_star i‖ ^ 2 :=
      fun ω ↦ norm_sub_sq_le_two_mul_norm_sq (g k i ω) (h_star i)
    have hE_para : ∫ ω, ‖g k i ω - h_star i‖ ^ 2 ∂P ≤
        2 * ∫ ω, ‖g k i ω‖ ^ 2 ∂P + 2 * ‖h_star i‖ ^ 2 := by
      calc ∫ ω, ‖g k i ω - h_star i‖ ^ 2 ∂P
          ≤ ∫ ω, (2 * ‖g k i ω‖ ^ 2 + 2 * ‖h_star i‖ ^ 2) ∂P :=
            integral_mono hint_gh ((hint_g.const_mul 2).add (integrable_const _)) hpt_para
        _ = 2 * ∫ ω, ‖g k i ω‖ ^ 2 ∂P + 2 * ‖h_star i‖ ^ 2 := by
            rw [integral_add (hint_g.const_mul 2) (integrable_const _), integral_const_mul,
              integral_const, probReal_univ, one_smul]
    have hE_g_var : ∫ ω, ‖g k i ω‖ ^ 2 ∂P ≤ ∫ ω, ‖gradF i (w k ω)‖ ^ 2 ∂P + (σ i) ^ 2 := by
      have hcond := hp.condExp_norm_g_sub_vec_sq_le hvar k i
        (aestronglyMeasurable_const (b := (0 : EuclideanSpace ℝ (Fin d)))) (memLp_const 0)
      simp only [sub_zero] at hcond
      calc ∫ ω, ‖g k i ω‖ ^ 2 ∂P
          = ∫ ω, P[fun ω' ↦ ‖g k i ω'‖ ^ 2 | ℋ k] ω ∂P := (integral_condExp (ℋ.le k)).symm
        _ ≤ ∫ ω, (‖gradF i (w k ω)‖ ^ 2 + (σ i) ^ 2) ∂P :=
            integral_mono_ae integrable_condExp (hint_grad.add (integrable_const _)) hcond
        _ = ∫ ω, ‖gradF i (w k ω)‖ ^ 2 ∂P + (σ i) ^ 2 := by
            rw [integral_add hint_grad (integrable_const _),
              integral_const, probReal_univ, one_smul]
    linarith
  have hgrad_avg :
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω)‖ ^ 2 ∂P ≤
        ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P + ζ ^ 2 := by
    have hint_grad : ∀ i : Fin n, Integrable (fun ω ↦ ‖gradF i (w k ω)‖ ^ 2) P :=
      fun i ↦ integrable_sq_norm_of_memLp (hp.memLp_gradF_w k i)
    have hint_sum : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i (w k ω)‖ ^ 2) P :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hint_grad i).const_mul _
    have hint_F : Integrable (fun ω ↦ ‖fedAvgGrad gradF (w k ω)‖ ^ 2) P :=
      integrable_sq_norm_of_memLp (hp.memLp_fedAvgGrad_w k)
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω)‖ ^ 2 ∂P
        = ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i (w k ω)‖ ^ 2 ∂P := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_grad i]
      _ ≤ ∫ ω, (‖fedAvgGrad gradF (w k ω)‖ ^ 2 + ζ ^ 2) ∂P :=
          integral_mono hint_sum (hint_F.add (integrable_const _))
            (fun ω ↦ avg_norm_sq_le_add_of_hasBoundedDissimilarity hdiss (w k ω))
      _ = ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P + ζ ^ 2 := by
          rw [integral_add hint_F (integrable_const _), integral_const, probReal_univ, one_smul]
  have hsum_all := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hmem_step i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
  have hsum_g := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hg_split i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_g
  have hmul_sum := mul_le_mul_of_nonneg_left hsum_all (inv_nonneg.2 hn_pos.le)
  have hmul_g := mul_le_mul_of_nonneg_left hsum_g (mul_nonneg hγ_nn (inv_nonneg.2 hn_pos.le))
  have hsig_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, (σ i) ^ 2 = avgVarBound σ := by
    rw [avgVarBound_def]
  have hdist1 :
      (n : ℝ)⁻¹ * ((1 - γ₀) * ∑ i : Fin n, ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P +
          γ₀ * ∑ i : Fin n, ∫ ω, ‖g k i ω - h_star i‖ ^ 2 ∂P +
          (γ₀ ^ 2 * ω_comp - γ₀ * (1 - γ₀)) * ∑ i : Fin n, ∫ ω, ‖g k i ω - h k i ω‖ ^ 2 ∂P) =
        (1 - γ₀) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P) +
          (γ₀ * (n : ℝ)⁻¹) * ∑ i : Fin n, ∫ ω, ‖g k i ω - h_star i‖ ^ 2 ∂P +
          (γ₀ ^ 2 * ω_comp - γ₀ * (1 - γ₀)) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖g k i ω - h k i ω‖ ^ 2 ∂P) := by ring
  have hdist2 :
      (γ₀ * (n : ℝ)⁻¹) *
          (2 * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω)‖ ^ 2 ∂P + 2 * ∑ i : Fin n, (σ i) ^ 2 +
            2 * ∑ i : Fin n, ‖h_star i‖ ^ 2) =
        2 * γ₀ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω)‖ ^ 2 ∂P) +
          2 * γ₀ * ((n : ℝ)⁻¹ * ∑ i : Fin n, (σ i) ^ 2) +
          2 * γ₀ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖h_star i‖ ^ 2) := by ring
  have hmul_grad := mul_le_mul_of_nonneg_left hgrad_avg (by positivity : 0 ≤ 2 * γ₀)
  rw [mul_add] at hmul_grad
  rw [hsig_eq] at hdist2
  have hmul_hstar := mul_le_mul_of_nonneg_left hh_avg_norm (by positivity : 0 ≤ 2 * γ₀)
  linarith

/-- One-step nonconvex Lyapunov inequality for `nonconvexLyapunov` (`main.tex`, lines 853–870)
under the corrected compression-step-size inequality
$\mu_2^2 \frac{\omega_{\mathrm{comp}}}{n} + c_{\mathrm{lyap}}((\omega_{\mathrm{comp}} + 1)
\gamma_0^2 - \gamma_0) \le 0$. -/
theorem IsFlecsCgdProcess.nonconvex_lyapunov_step_le [IsProbabilityMeasure P] (hp : FlecsProc)
    (hn : 0 < n) {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_star μ₁ μ₂ α₀ γ₀ c_lyap ζ : ℝ}
    (hF_smooth : IsLSmoothDiff L (fedAvgObj f) (fedAvgGrad gradF))
    (hF_lower : ∀ x : EuclideanSpace ℝ (Fin d), F_star ≤ fedAvgObj f x)
    (hdiss : HasBoundedDissimilarity gradF ζ)
    (hbnd : FlecsDirectionBounds ω_trunc Ω_trunc dirRule μ₁ μ₂)
    (hα_const : ∀ k, α k = α₀) (hα_pos : 0 < α₀)
    (hγ_const : ∀ k, γ k = γ₀) (hγ_nn : 0 ≤ γ₀)
    (hc_nn : 0 ≤ c_lyap)
    (hT_le : μ₂ ^ 2 * (ω_comp / (n : ℝ)) + c_lyap * ((ω_comp + 1) * γ₀ ^ 2 - γ₀) ≤ 0)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_stat : fedAvgGrad gradF x_star = 0)
    (h_star : Fin n → EuclideanSpace ℝ (Fin d)) (hh_star : ∀ i, h_star i = gradF i x_star)
    {σ : Fin n → ℝ} (hvar : HasBoundedGradVariance P ℋ g gradF w σ) (k : ℕ) :
    nonconvexLyapunov P f w h F_star h_star c_lyap L α₀ (k + 1) ≤
      nonconvexLyapunov P f w h F_star h_star c_lyap L α₀ k -
        (α₀ / 2) * (2 * μ₁ - L * α₀ * μ₂ ^ 2 - 2 * c_lyap * L * α₀ * γ₀) *
          ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P +
        2 * c_lyap * L * α₀ ^ 2 * γ₀ * ζ ^ 2 +
        (μ₂ ^ 2 / (2 * (n : ℝ)) + c_lyap * γ₀) * L * α₀ ^ 2 * avgVarBound σ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL_pos : 0 < L := hF_smooth.pos
  have hf_step := hp.nonconvex_f_step_le hF_smooth hF_lower hbnd hα_const hα_pos hvar k
  have hm_step := hp.nonconvex_memory_avg_step_le hn hdiss hγ_const hγ_nn hx_stat h_star hh_star
    hvar k
  set M_avg : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P
  set M_next : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖h (k + 1) i ω - h_star i‖ ^ 2 ∂P
  set D_avg : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖g k i ω - h k i ω‖ ^ 2 ∂P
  have hM_nn : 0 ≤ M_avg := mul_nonneg (inv_nonneg.2 hn_pos.le)
    (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _)
  have hD_nn : 0 ≤ D_avg := mul_nonneg (inv_nonneg.2 hn_pos.le)
    (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _)
  have hscale_pos : 0 ≤ c_lyap * L * α₀ ^ 2 / 2 := by positivity
  have hm_scaled := mul_le_mul_of_nonneg_left hm_step hscale_pos
  have hM_drop : (c_lyap * L * α₀ ^ 2 / 2) * ((1 - γ₀) * M_avg) ≤
      (c_lyap * L * α₀ ^ 2 / 2) * M_avg := by
    have h1 : (1 - γ₀) * M_avg ≤ M_avg := by nlinarith [hγ_nn, hM_nn]
    exact mul_le_mul_of_nonneg_left h1 hscale_pos
  have hD_drop :
      (L * α₀ ^ 2 * μ₂ ^ 2 * ω_comp / (2 * (n : ℝ) ^ 2)) *
          ∑ i : Fin n, ∫ ω, ‖g k i ω - h k i ω‖ ^ 2 ∂P +
        (c_lyap * L * α₀ ^ 2 / 2) * ((γ₀ ^ 2 * ω_comp - γ₀ * (1 - γ₀)) * D_avg) ≤ 0 := by
    have hrew1 :
        (L * α₀ ^ 2 * μ₂ ^ 2 * ω_comp / (2 * (n : ℝ) ^ 2)) *
            ∑ i : Fin n, ∫ ω, ‖g k i ω - h k i ω‖ ^ 2 ∂P =
          (L * α₀ ^ 2 / 2) * (μ₂ ^ 2 * (ω_comp / (n : ℝ)) * D_avg) := by
      dsimp only [D_avg]; rw [sq]; field_simp [hn_pos.ne']
    have hrew2 :
        (c_lyap * L * α₀ ^ 2 / 2) * ((γ₀ ^ 2 * ω_comp - γ₀ * (1 - γ₀)) * D_avg) =
          (L * α₀ ^ 2 / 2) * (c_lyap * ((ω_comp + 1) * γ₀ ^ 2 - γ₀) * D_avg) := by ring
    rw [hrew1, hrew2, ← mul_add, ← add_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg hT_le hD_nn)
  have hlyap_eq_k :
      (c_lyap * L * α₀ ^ 2 / 2) * M_avg =
        (c_lyap * L * α₀ ^ 2 / (2 * (n : ℝ))) * ∑ i : Fin n, ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P := by
    dsimp only [M_avg]; field_simp [hn_pos.ne']
  have hlyap_eq_k1 :
      (c_lyap * L * α₀ ^ 2 / 2) * M_next =
        (c_lyap * L * α₀ ^ 2 / (2 * (n : ℝ))) *
          ∑ i : Fin n, ∫ ω, ‖h (k + 1) i ω - h_star i‖ ^ 2 ∂P := by
    dsimp only [M_next]; field_simp [hn_pos.ne']
  have hgrad_eq :
      α₀ * (L * α₀ * μ₂ ^ 2 / 2 - μ₁) + (c_lyap * L * α₀ ^ 2 / 2) * (2 * γ₀) =
        -((α₀ / 2) * (2 * μ₁ - L * α₀ * μ₂ ^ 2 - 2 * c_lyap * L * α₀ * γ₀)) := by ring
  have hsig_eq :
      (L * α₀ ^ 2 * μ₂ ^ 2 / 2) * (avgVarBound σ / (n : ℝ)) +
          (c_lyap * L * α₀ ^ 2 / 2) * (2 * γ₀ * avgVarBound σ) =
        (μ₂ ^ 2 / (2 * (n : ℝ)) + c_lyap * γ₀) * L * α₀ ^ 2 * avgVarBound σ := by
    field_simp [hn_pos.ne']
  have hzeta_eq : (c_lyap * L * α₀ ^ 2 / 2) * (4 * γ₀ * ζ ^ 2) =
      2 * c_lyap * L * α₀ ^ 2 * γ₀ * ζ ^ 2 := by ring
  have hm_expand :
      (c_lyap * L * α₀ ^ 2 / 2) *
          ((1 - γ₀) * M_avg + 2 * γ₀ * ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P +
            4 * γ₀ * ζ ^ 2 + (γ₀ ^ 2 * ω_comp - γ₀ * (1 - γ₀)) * D_avg +
            2 * γ₀ * avgVarBound σ) =
        (c_lyap * L * α₀ ^ 2 / 2) * ((1 - γ₀) * M_avg) +
          (c_lyap * L * α₀ ^ 2 / 2) * (2 * γ₀) * ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P +
          (c_lyap * L * α₀ ^ 2 / 2) * (4 * γ₀ * ζ ^ 2) +
          (c_lyap * L * α₀ ^ 2 / 2) * ((γ₀ ^ 2 * ω_comp - γ₀ * (1 - γ₀)) * D_avg) +
          (c_lyap * L * α₀ ^ 2 / 2) * (2 * γ₀ * avgVarBound σ) := by ring
  rw [nonconvexLyapunov_def, nonconvexLyapunov_def, ← hlyap_eq_k, ← hlyap_eq_k1]
  linarith

/-- Telescoping nonconvex stationarity theorem (Theorem 2 / `\label{thm:nonconvex}`, `main.tex`
lines 316–322 & 821–889): average expected squared gradient norm over $K$ iterations. -/
theorem IsFlecsCgdProcess.nonconvex_avg_grad_sq_le [IsProbabilityMeasure P] (hp : FlecsProc)
    (hn : 0 < n) {K : ℕ} (hK : 0 < K) {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_star μ₁ μ₂ α₀ γ₀ c_lyap ζ : ℝ}
    (hF_smooth : IsLSmoothDiff L (fedAvgObj f) (fedAvgGrad gradF))
    (hF_lower : ∀ x : EuclideanSpace ℝ (Fin d), F_star ≤ fedAvgObj f x)
    (hdiss : HasBoundedDissimilarity gradF ζ)
    (hbnd : FlecsDirectionBounds ω_trunc Ω_trunc dirRule μ₁ μ₂)
    (hα_const : ∀ k, α k = α₀) (hα_pos : 0 < α₀)
    (hγ_const : ∀ k, γ k = γ₀) (hγ_nn : 0 ≤ γ₀)
    (hc_nn : 0 ≤ c_lyap)
    (hT_le : μ₂ ^ 2 * (ω_comp / (n : ℝ)) + c_lyap * ((ω_comp + 1) * γ₀ ^ 2 - γ₀) ≤ 0)
    (hdenom_pos : 0 < 2 * μ₁ - L * α₀ * μ₂ ^ 2 - 2 * c_lyap * L * α₀ * γ₀)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_stat : fedAvgGrad gradF x_star = 0)
    (h_star : Fin n → EuclideanSpace ℝ (Fin d)) (hh_star : ∀ i, h_star i = gradF i x_star)
    {σ : Fin n → ℝ} (hvar : HasBoundedGradVariance P ℋ g gradF w σ) :
    (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, ∫ ω, ‖fedAvgGrad gradF (w j ω)‖ ^ 2 ∂P ≤
      2 * nonconvexLyapunov P f w h F_star h_star c_lyap L α₀ 0 /
          ((K : ℝ) * α₀ * (2 * μ₁ - L * α₀ * μ₂ ^ 2 - 2 * c_lyap * L * α₀ * γ₀)) +
        4 * c_lyap * L * α₀ * γ₀ * ζ ^ 2 /
          (2 * μ₁ - L * α₀ * μ₂ ^ 2 - 2 * c_lyap * L * α₀ * γ₀) +
        (μ₂ ^ 2 / (n : ℝ) + 2 * c_lyap * γ₀) * L * α₀ * avgVarBound σ /
          (2 * μ₁ - L * α₀ * μ₂ ^ 2 - 2 * c_lyap * L * α₀ * γ₀) := by
  set D := 2 * μ₁ - L * α₀ * μ₂ ^ 2 - 2 * c_lyap * L * α₀ * γ₀
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hstep_b : ∀ j : ℕ,
      nonconvexLyapunov P f w h F_star h_star c_lyap L α₀ (j + 1) ≤
        nonconvexLyapunov P f w h F_star h_star c_lyap L α₀ j -
          (α₀ / 2 * D) * ∫ ω, ‖fedAvgGrad gradF (w j ω)‖ ^ 2 ∂P +
          (2 * c_lyap * L * α₀ ^ 2 * γ₀ * ζ ^ 2 +
            (μ₂ ^ 2 / (2 * (n : ℝ)) + c_lyap * γ₀) * L * α₀ ^ 2 * avgVarBound σ) := by
    intro j
    have hj := hp.nonconvex_lyapunov_step_le hn hF_smooth hF_lower hdiss hbnd
      hα_const hα_pos hγ_const hγ_nn hc_nn hT_le hx_stat h_star hh_star hvar j
    linarith
  have htel := sum_telescoping_le
    (u := nonconvexLyapunov P f w h F_star h_star c_lyap L α₀)
    (d_seq := fun j ↦ ∫ ω, ‖fedAvgGrad gradF (w j ω)‖ ^ 2 ∂P)
    (c_coef := (α₀ / 2) * D)
    (B := 2 * c_lyap * L * α₀ ^ 2 * γ₀ * ζ ^ 2 +
      (μ₂ ^ 2 / (2 * (n : ℝ)) + c_lyap * γ₀) * L * α₀ ^ 2 * avgVarBound σ) hstep_b K
  have hK_nn : 0 ≤ nonconvexLyapunov P f w h F_star h_star c_lyap L α₀ K :=
    nonconvexLyapunov_nonneg hF_smooth hF_lower h_star hc_nn K
  have hsum_le : ((α₀ / 2) * D) * ∑ j ∈ Finset.range K, ∫ ω, ‖fedAvgGrad gradF (w j ω)‖ ^ 2 ∂P ≤
      nonconvexLyapunov P f w h F_star h_star c_lyap L α₀ 0 +
        (K : ℝ) * (2 * c_lyap * L * α₀ ^ 2 * γ₀ * ζ ^ 2 +
          (μ₂ ^ 2 / (2 * (n : ℝ)) + c_lyap * γ₀) * L * α₀ ^ 2 * avgVarBound σ) := by
    linarith
  rw [← div_eq_inv_mul, div_le_iff₀ hK_pos]
  calc
    ∑ j ∈ Finset.range K, ∫ ω, ‖fedAvgGrad gradF (w j ω)‖ ^ 2 ∂P
      = ((α₀ / 2) * D)⁻¹ * (((α₀ / 2) * D) *
          ∑ j ∈ Finset.range K, ∫ ω, ‖fedAvgGrad gradF (w j ω)‖ ^ 2 ∂P) := by
          field_simp [hα_pos.ne', hdenom_pos.ne']
    _ ≤ ((α₀ / 2) * D)⁻¹ * (nonconvexLyapunov P f w h F_star h_star c_lyap L α₀ 0 +
          (K : ℝ) * (2 * c_lyap * L * α₀ ^ 2 * γ₀ * ζ ^ 2 +
            (μ₂ ^ 2 / (2 * (n : ℝ)) + c_lyap * γ₀) * L * α₀ ^ 2 * avgVarBound σ)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (2 * nonconvexLyapunov P f w h F_star h_star c_lyap L α₀ 0 / ((K : ℝ) * α₀ * D) +
          4 * c_lyap * L * α₀ * γ₀ * ζ ^ 2 / D +
          (μ₂ ^ 2 / (n : ℝ) + 2 * c_lyap * γ₀) * L * α₀ * avgVarBound σ / D) * (K : ℝ) := by
        have hhn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
        apply le_of_eq
        field_simp [hK_pos.ne', hα_pos.ne', hdenom_pos.ne', hhn0]
        ring

/-- Nonconvex Corollary 1 (`\label{cor:nonconvex}`, `main.tex` lines 326–328 & 891–904) under
the sharp $O(1/\sqrt{K})$ step size $\alpha_0 = \frac{1}{L(\mu_2^2 + 2 c \gamma_0)\sqrt{K}}$
giving $2 \mu_1 - L \alpha_0 (\mu_2^2 + 2 c \gamma_0) = 2 \mu_1 - \frac{1}{\sqrt{K}} \ge
2\mu_1 - 1 > 0$. -/
theorem IsFlecsCgdProcess.nonconvex_avg_grad_sq_le_corollary [IsProbabilityMeasure P]
    (hp : FlecsProc) (hn : 0 < n) {K : ℕ} (hK : 0 < K)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_star μ₁ μ₂ γ₀ c_lyap ζ : ℝ}
    (hF_smooth : IsLSmoothDiff L (fedAvgObj f) (fedAvgGrad gradF))
    (hF_lower : ∀ x : EuclideanSpace ℝ (Fin d), F_star ≤ fedAvgObj f x)
    (hdiss : HasBoundedDissimilarity gradF ζ)
    (hbnd : FlecsDirectionBounds ω_trunc Ω_trunc dirRule μ₁ μ₂)
    (hμ₁_gt : 1 / 2 < μ₁)
    (hα_const : ∀ k, α k = (L * (μ₂ ^ 2 + 2 * c_lyap * γ₀) * Real.sqrt (K : ℝ))⁻¹)
    (hγ_const : ∀ k, γ k = γ₀) (hγ_nn : 0 ≤ γ₀) (hc_nn : 0 ≤ c_lyap)
    (hT_le : μ₂ ^ 2 * (ω_comp / (n : ℝ)) + c_lyap * ((ω_comp + 1) * γ₀ ^ 2 - γ₀) ≤ 0)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_stat : fedAvgGrad gradF x_star = 0)
    (h_star : Fin n → EuclideanSpace ℝ (Fin d)) (hh_star : ∀ i, h_star i = gradF i x_star)
    {σ : Fin n → ℝ} (hvar : HasBoundedGradVariance P ℋ g gradF w σ) :
    (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, ∫ ω, ‖fedAvgGrad gradF (w j ω)‖ ^ 2 ∂P ≤
      (2 / Real.sqrt (K : ℝ)) *
          (L * (μ₂ ^ 2 + 2 * c_lyap * γ₀) / (2 * μ₁ - 1)) *
          nonconvexLyapunov P f w h F_star h_star c_lyap L
            ((L * (μ₂ ^ 2 + 2 * c_lyap * γ₀) * Real.sqrt (K : ℝ))⁻¹) 0 +
        (4 * c_lyap * γ₀ / ((μ₂ ^ 2 + 2 * c_lyap * γ₀) * (2 * μ₁ - 1) * Real.sqrt (K : ℝ))) *
          ζ ^ 2 +
        ((μ₂ ^ 2 / (n : ℝ) + 2 * c_lyap * γ₀) /
            ((μ₂ ^ 2 + 2 * c_lyap * γ₀) * (2 * μ₁ - 1) * Real.sqrt (K : ℝ))) *
          avgVarBound σ := by
  obtain ⟨hμ₁_pos, hμ₁₂⟩ := hbnd.pos_le
  have hμ₂_pos : 0 < μ₂ := lt_of_lt_of_le hμ₁_pos hμ₁₂
  have hL_pos : 0 < L := hF_smooth.pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
  have hsqrtK_ge1 : 1 ≤ Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK)
  have hM_pos : 0 < μ₂ ^ 2 + 2 * c_lyap * γ₀ := by positivity
  set α₀ : ℝ := (L * (μ₂ ^ 2 + 2 * c_lyap * γ₀) * Real.sqrt (K : ℝ))⁻¹
  have hα_pos : 0 < α₀ := inv_pos.mpr (by positivity)
  have hD_ge : 2 * μ₁ - 1 ≤ 2 * μ₁ - L * α₀ * μ₂ ^ 2 - 2 * c_lyap * L * α₀ * γ₀ := by
    have hprod : L * α₀ * (μ₂ ^ 2 + 2 * c_lyap * γ₀) = (Real.sqrt (K : ℝ))⁻¹ := by
      dsimp only [α₀]; field_simp [hL_pos.ne', hM_pos.ne', hsqrtK_pos.ne']
    have hinv_le : (Real.sqrt (K : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrtK_ge1
    linarith
  have h2μ₁_pos : 0 < 2 * μ₁ - 1 := by linarith
  have hD_pos : 0 < 2 * μ₁ - L * α₀ * μ₂ ^ 2 - 2 * c_lyap * L * α₀ * γ₀ := by linarith
  have hthm := hp.nonconvex_avg_grad_sq_le hn hK hF_smooth hF_lower hdiss hbnd
    hα_const hα_pos hγ_const hγ_nn hc_nn hT_le hD_pos hx_stat h_star hh_star hvar
  set D := 2 * μ₁ - L * α₀ * μ₂ ^ 2 - 2 * c_lyap * L * α₀ * γ₀
  set M := μ₂ ^ 2 + 2 * c_lyap * γ₀
  have hK_sq : (K : ℝ) = Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) :=
    (Real.mul_self_sqrt hK_pos.le).symm
  have h1_le : 2 * nonconvexLyapunov P f w h F_star h_star c_lyap L α₀ 0 / ((K : ℝ) * α₀ * D) ≤
      (2 / Real.sqrt (K : ℝ)) * (L * M / (2 * μ₁ - 1)) *
        nonconvexLyapunov P f w h F_star h_star c_lyap L α₀ 0 := by
    have hlyap0_nn : 0 ≤ nonconvexLyapunov P f w h F_star h_star c_lyap L α₀ 0 :=
      nonconvexLyapunov_nonneg hF_smooth hF_lower h_star hc_nn 0
    have hKα : (K : ℝ) * α₀ = Real.sqrt (K : ℝ) / (L * M) := by
      rw [hK_sq]
      dsimp only [α₀]
      field_simp [hsqrtK_pos.ne', hL_pos.ne', hM_pos.ne']
      rw [Real.sqrt_sq hsqrtK_pos.le]
      ring
    have heq_lhs : 2 * nonconvexLyapunov P f w h F_star h_star c_lyap L α₀ 0 / ((K : ℝ) * α₀ * D) =
        (2 / Real.sqrt (K : ℝ)) * (L * M / D) *
          nonconvexLyapunov P f w h F_star h_star c_lyap L α₀ 0 := by
      rw [hKα]
      field_simp [hsqrtK_pos.ne', hL_pos.ne', hM_pos.ne', hD_pos.ne']
    rw [heq_lhs]
    have hinv_le : D⁻¹ ≤ (2 * μ₁ - 1)⁻¹ := (inv_le_inv₀ hD_pos h2μ₁_pos).mpr hD_ge
    have hcoeff_le : (2 / Real.sqrt (K : ℝ)) * (L * M / D) ≤
        (2 / Real.sqrt (K : ℝ)) * (L * M / (2 * μ₁ - 1)) := by
      simp_rw [div_eq_mul_inv]
      gcongr
    exact mul_le_mul_of_nonneg_right hcoeff_le hlyap0_nn
  have h2_le : 4 * c_lyap * L * α₀ * γ₀ * ζ ^ 2 / D ≤
      (4 * c_lyap * γ₀ / (M * (2 * μ₁ - 1) * Real.sqrt (K : ℝ))) * ζ ^ 2 := by
    have heq_lhs : 4 * c_lyap * L * α₀ * γ₀ * ζ ^ 2 / D =
        (4 * c_lyap * γ₀ / (M * D * Real.sqrt (K : ℝ))) * ζ ^ 2 := by
      dsimp only [α₀, M]; field_simp [hL_pos.ne', hM_pos.ne', hD_pos.ne', hsqrtK_pos.ne']
    rw [heq_lhs]
    have hinv_le : D⁻¹ ≤ (2 * μ₁ - 1)⁻¹ := (inv_le_inv₀ hD_pos h2μ₁_pos).mpr hD_ge
    have heq1 : 4 * c_lyap * γ₀ / (M * D * Real.sqrt (K : ℝ)) * ζ ^ 2 =
        (4 * c_lyap * γ₀ * ζ ^ 2 / (M * Real.sqrt (K : ℝ))) * D⁻¹ := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    have heq2 : 4 * c_lyap * γ₀ / (M * (2 * μ₁ - 1) * Real.sqrt (K : ℝ)) * ζ ^ 2 =
        (4 * c_lyap * γ₀ * ζ ^ 2 / (M * Real.sqrt (K : ℝ))) * (2 * μ₁ - 1)⁻¹ := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
  have h3_le : (μ₂ ^ 2 / (n : ℝ) + 2 * c_lyap * γ₀) * L * α₀ * avgVarBound σ / D ≤
      ((μ₂ ^ 2 / (n : ℝ) + 2 * c_lyap * γ₀) / (M * (2 * μ₁ - 1) * Real.sqrt (K : ℝ))) *
        avgVarBound σ := by
    have heq_lhs : (μ₂ ^ 2 / (n : ℝ) + 2 * c_lyap * γ₀) * L * α₀ * avgVarBound σ / D =
        ((μ₂ ^ 2 / (n : ℝ) + 2 * c_lyap * γ₀) / (M * D * Real.sqrt (K : ℝ))) * avgVarBound σ := by
      dsimp only [α₀, M]; field_simp [hL_pos.ne', hM_pos.ne', hD_pos.ne', hsqrtK_pos.ne']
    rw [heq_lhs]
    have hinv_le : D⁻¹ ≤ (2 * μ₁ - 1)⁻¹ := (inv_le_inv₀ hD_pos h2μ₁_pos).mpr hD_ge
    have havg := avgVarBound_nonneg σ
    have heq1 : ((μ₂ ^ 2 / (n : ℝ) + 2 * c_lyap * γ₀) / (M * D * Real.sqrt (K : ℝ))) *
          avgVarBound σ =
        ((μ₂ ^ 2 / (n : ℝ) + 2 * c_lyap * γ₀) * avgVarBound σ / (M * Real.sqrt (K : ℝ))) *
          D⁻¹ := by simp only [div_eq_mul_inv, mul_inv]; ring
    have heq2 : ((μ₂ ^ 2 / (n : ℝ) + 2 * c_lyap * γ₀) /
          (M * (2 * μ₁ - 1) * Real.sqrt (K : ℝ))) * avgVarBound σ =
        ((μ₂ ^ 2 / (n : ℝ) + 2 * c_lyap * γ₀) * avgVarBound σ / (M * Real.sqrt (K : ℝ))) *
          (2 * μ₁ - 1)⁻¹ := by simp only [div_eq_mul_inv, mul_inv]; ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
  linarith

/-- Joint non-vacuity witness for Theorem 2 (`nonconvex_avg_grad_sq_le`): all standing and local
hypotheses hold simultaneously on the non-degenerate two-worker heterogeneous `FLECS-CGD` process
from `exists_nontrivial_flecsCgdProcess` with `α₀ = 1/4`, `γ₀ = 1/4`, and `c_lyap = 4`. -/
theorem exists_nontrivial_nonconvex_witness :
    ∃ (Ω_prob : Type) (mΩ : MeasurableSpace Ω_prob) (P : @Measure Ω_prob mΩ)
      (_ : @IsProbabilityMeasure Ω_prob mΩ P)
      (ℱ ℋ 𝒢 : @Filtration Ω_prob ℕ _ mΩ)
      (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (w : ℕ → Ω_prob → EuclideanSpace ℝ (Fin 2))
      (h : ℕ → Fin 2 → Ω_prob → EuclideanSpace ℝ (Fin 2))
      (B : ℕ → Fin 2 → Ω_prob → Matrix (Fin 2) (Fin 2) ℝ)
      (S : ℕ → Ω_prob → Matrix (Fin 2) (Fin 1) ℝ)
      (g : ℕ → Fin 2 → Ω_prob → EuclideanSpace ℝ (Fin 2))
      (Y : ℕ → Fin 2 → Ω_prob → Matrix (Fin 2) (Fin 1) ℝ)
      (c : ℕ → Fin 2 → Ω_prob → EuclideanSpace ℝ (Fin 2))
      (C : ℕ → Fin 2 → Ω_prob → Matrix (Fin 2) (Fin 1) ℝ)
      (α γ : ℕ → ℝ) (ω_comp ω_trunc Ω_trunc L F_star μ₁ μ₂ α₀ γ₀ c_lyap ζ : ℝ)
      (x_star : EuclideanSpace ℝ (Fin 2)) (h_star : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (σ : Fin 2 → ℝ),
      0 < ω_comp ∧ 0 < ω_trunc ∧ ω_trunc ≤ Ω_trunc ∧
        0 < L ∧ 0 < ζ ∧ 0 < μ₁ ∧ μ₁ ≤ μ₂ ∧ 0 < α₀ ∧ 0 < γ₀ ∧ 0 < c_lyap ∧
        0 < avgVarBound σ ∧
        IsLSmoothDiff L (fedAvgObj f) (fedAvgGrad gradF) ∧
        (∀ x : EuclideanSpace ℝ (Fin 2), F_star ≤ fedAvgObj f x) ∧
        HasBoundedDissimilarity gradF ζ ∧
        FlecsDirectionBounds ω_trunc Ω_trunc (.fedSonia (fun _ ↦ 1)) μ₁ μ₂ ∧
        (∀ k : ℕ, α k = α₀) ∧ (∀ k : ℕ, γ k = γ₀) ∧
        μ₂ ^ 2 * (ω_comp / (2 : ℝ)) + c_lyap * ((ω_comp + 1) * γ₀ ^ 2 - γ₀) ≤ 0 ∧
        0 < 2 * μ₁ - L * α₀ * μ₂ ^ 2 - 2 * c_lyap * L * α₀ * γ₀ ∧
        fedAvgGrad gradF x_star = 0 ∧ (∀ i : Fin 2, h_star i = gradF i x_star) ∧
        @HasBoundedGradVariance Ω_prob (EuclideanSpace ℝ (Fin 2)) mΩ _ 2 P ℋ g gradF w σ ∧
        @IsFlecsCgdProcess Ω_prob mΩ 2 2 1 P ℱ ℋ 𝒢 w h B S g Y c C α γ
          ω_comp ω_trunc Ω_trunc (.direct (fun _ ↦ 1)) (.fedSonia (fun _ ↦ 1)) gradF := by
  obtain ⟨Ω_prob, mΩ, P, hP, ℱ, ℋ, 𝒢, f, gradF, w, h, B, S, g, Y, c, C, α, γ,
    ω_comp, ω_trunc, Ω_trunc, μ, L, ζ, μ₁, μ₂, σ,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    _, _, _, _, _, _, _, _, hvar_avg, _, _, hF_conv, hF_smooth, hdiss, hvar, hbnd, hp⟩ :=
    exists_nontrivial_flecsCgdProcess
  obtain ⟨x_star, hmin, _⟩ := hF_conv.existsUnique_isMinOn
  refine ⟨Ω_prob, mΩ, P, hP, ℱ, ℋ, 𝒢, f, gradF, w, h, B, S, g, Y, c, C,
    _, _, 1, 1, 1, 1, fedAvgObj f x_star, 1, 1, (1 / 4 : ℝ), (1 / 4 : ℝ), 4, 1,
    x_star, fun i ↦ gradF i x_star, σ,
    zero_lt_one, zero_lt_one, le_rfl, zero_lt_one, zero_lt_one, zero_lt_one, le_rfl,
    by norm_num, by norm_num, by norm_num, hvar_avg, hF_smooth,
    fun x ↦ hmin (Set.mem_univ x), hdiss, hbnd, fun _ ↦ rfl, fun _ ↦ rfl,
    by norm_num, by norm_num, hF_smooth.grad_eq_zero_of_isMinOn hmin, fun _ ↦ rfl, hvar, hp⟩

end Nonconvex

/-! ### 2. Nonconvex Compiled-Source Discrepancy Counterexamples -/

section ErrataNonconvex

/-- Counterexample showing that the nonconvex quadratic hypothesis on $\gamma$ (`main.tex`, lines
317, 822, 860–864) does not imply non-positivity of the actual Lyapunov compression coefficient
$\mu_2^2 \frac{\omega}{n} + c((\omega + 1)\gamma^2 - \gamma) \le 0$ (`main.tex`, line 853
corrected by factor $c \frac{L\alpha^2}{2}$): for $L = \mu_2 = \omega = n = 1$, $\mu_1 = 2$,
$c = 4$, $\alpha = 1/2$, $\gamma = 1/4$, all three Theorem 2 hypotheses hold while
$\mu_2^2 \frac{\omega}{n} + c((\omega + 1)\gamma^2 - \gamma) = \frac{1}{2} > 0$. -/
theorem erratum_nonconvex_T_gamma_alpha_counterexample :
    let L : ℝ := 1
    let μ₁ : ℝ := 2
    let μ₂ : ℝ := 1
    let ω : ℝ := 1
    let n : ℕ := 1
    let α : ℝ := 1 / 2
    let c : ℝ := 4
    let γ : ℝ := 1 / 4
    α ≤ Real.sqrt ((n : ℝ) / (2 * L * ω * (ω + 1) * μ₂ ^ 2)) ∧
      γ ≤ (1 + Real.sqrt (1 - 2 * L * α ^ 2 * ω * (ω + 1) * μ₂ ^ 2 / (n : ℝ))) /
        (2 * (ω + 1)) ∧
      c < μ₁ / (L * α * γ) - μ₂ ^ 2 / (2 * γ) ∧
      0 < μ₂ ^ 2 * (ω / (n : ℝ)) + c * ((ω + 1) * γ ^ 2 - γ) := by
  dsimp only
  rw [Nat.cast_one]
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · have heq : ((1 : ℝ) / (2 * 1 * 1 * (1 + 1) * 1 ^ 2)) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [heq, Real.sqrt_sq (by norm_num)]
  · norm_num [show (1 : ℝ) - 2 * 1 * (1 / 2) ^ 2 * 1 * (1 + 1) * 1 ^ 2 / 1 = 0 by norm_num,
      Real.sqrt_zero]

/-- Counterexample showing that Corollary 1 (`main.tex`, lines 326–328, 896) fails to ensure
$\alpha > 0$ and $2\mu_1 - L\alpha\mu_2^2 - 2 c L \alpha \gamma \ge 1$ under
$\alpha = \frac{2\mu_1 - 1}{L(\mu_2^2 + 2 c \gamma)\sqrt{K}}$ when $0 < \mu_1 < 1/2$:
for $\mu_1 = 1/4$, $K = 4$, one gets $\alpha < 0$ and denominator $\frac{3}{4} < 1$. -/
theorem erratum_nonconvex_corollary_denom_counterexample :
    let μ₁ : ℝ := 1 / 4
    let μ₂ : ℝ := 1
    let L : ℝ := 1
    let c : ℝ := 1 / 2
    let γ : ℝ := 1 / 2
    let K : ℕ := 4
    let α : ℝ := (2 * μ₁ - 1) / (L * (μ₂ ^ 2 + 2 * c * γ) * Real.sqrt (K : ℝ))
    0 < μ₁ ∧ α < 0 ∧ 2 * μ₁ - L * α * μ₂ ^ 2 - 2 * c * L * α * γ < 1 := by
  dsimp only
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4]
  norm_num

end ErrataNonconvex

end Papers.arxiv_2210_09626

end
