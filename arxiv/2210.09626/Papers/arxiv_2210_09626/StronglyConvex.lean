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

public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2210_09626.Preliminaries
public import Papers.arxiv_2210_09626.Algorithm

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Papers.arxiv_2210_09626.MatrixOperators
import Papers.arxiv_2210_09626.AlgorithmMoments

/-!
# FLECS-CGD Strongly Convex Convergence Theorem (Theorem 1 / compiled Theorem 4)

Formalization of the global linear convergence theorem in the strongly convex case (Theorem 1 /
compiled Theorem 4, Section 4 & Appendix C.2) of Agafonov, Erraji, and Takáč
(arXiv:2210.09626v1), together with verified counterexamples for the compiled-source step-size
and Lyapunov-weight discrepancies.

## Main declarations

* `strConvLyapunov`, `strConvLyapunov_def`, `strConvLyapunov_nonneg`.
* `IsAdmissibleStrConvWeight`, `isAdmissibleStrConvWeight_def`,
  `isAdmissibleStrConvWeight_iff`, `exists_admissible_strConvWeight`.
* `IsFlecsCgdProcess.strConv_f_diff_step_le` (Eq. (19), `main.tex` line 706).
* `IsFlecsCgdProcess.strConv_lyapunov_step_le`, `IsFlecsCgdProcess.strConv_lyapunov_converges`
  (Theorem 1 / compiled Theorem 4).
* `exists_nontrivial_strConv_witness`.
* `erratum_strConv_alpha_bound_counterexample`,
  `erratum_strConv_exponent_counterexample`,
  `erratum_strConv_c_def_positive_counterexample`,
  `erratum_strConv_c_def_contraction_counterexample`.

## Formalization Notes

* **Strongly convex step size (`main.tex`, lines 291, 662, 702)**: The displayed step-size
  bound $\alpha \le \frac{5\mu \mu_1}{2L^2 \mu_2^2(1 + \omega/n)}$ is too large for the
  coefficient reduction at line 698 ($2\alpha\mu\mu_1 - 2 L^2 \mu_2^2 \alpha^2 (1 + \omega/n) \ge
  \frac{1}{2}\alpha\mu\mu_1$); the exact sharp bound verified here is
  $0 < \alpha \le \frac{3\mu\mu_1}{4 L^2 \mu_2^2 (1 + \omega/n)}$ (see
  `erratum_strConv_alpha_bound_counterexample`). Moreover, in the Theorem 1 bound for $\Psi_k$,
  the display writes exponent $k + 1$ on $1 - \frac{\alpha\mu\mu_1}{2}$ multiplying $\Psi_0$,
  whereas one-step unrolling from $0$ to $k$ yields exponent $k$ (see
  `erratum_strConv_exponent_counterexample`).
* **Strongly convex Lyapunov weight `c` (`main.tex`, lines 294, 664, 745)**: The paper defines
  $c = \min\big(\frac{1 - \alpha\mu\mu_1/2 - \omega/n}{1 - \gamma}, \frac{\mu}{2\gamma L}\big)$,
  whereas line 743 requires $c(1 - \gamma) + \frac{\omega}{n} \le c(1 - \frac{\alpha\mu\mu_1}{2})$.
  Both positivity of the paper's numerator and the contraction inequality can fail under that
  formula; `IsAdmissibleStrConvWeight` captures the exact Lyapunov inequalities (inhabited via
  `exists_admissible_strConvWeight` whenever
  $\frac{\omega}{n} \le \frac{\mu}{2\gamma L}(\gamma - \frac{\alpha\mu\mu_1}{2})$), with
  counterexamples `erratum_strConv_c_def_positive_counterexample` and
  `erratum_strConv_c_def_contraction_counterexample`.
-/

public section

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

private lemma seq_le_of_one_sub_recurrence {u : ℕ → ℝ} {ρ B : ℝ}
    (hρ1 : ρ ≤ 1) (hrec : ∀ k : ℕ, u (k + 1) ≤ (1 - ρ) * u k + B) :
    ∀ k : ℕ, u k ≤ (1 - ρ) ^ k * u 0 + B * ∑ t ∈ Finset.range k, (1 - ρ) ^ t := by
  intro k
  induction k with
  | zero => simp
  | @succ k ih =>
    have h1 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
    calc
      u (k + 1)
        ≤ (1 - ρ) * u k + B := hrec k
      _ ≤ (1 - ρ) * ((1 - ρ) ^ k * u 0 + B * ∑ t ∈ Finset.range k, (1 - ρ) ^ t) + B := by
          gcongr
      _ = (1 - ρ) ^ (k + 1) * u 0 + B * (1 + ∑ t ∈ Finset.range k, (1 - ρ) ^ (t + 1)) := by
          have heq : (1 - ρ) * (B * ∑ t ∈ Finset.range k, (1 - ρ) ^ t) =
              B * ∑ t ∈ Finset.range k, (1 - ρ) ^ (t + 1) := by
            rw [mul_left_comm, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun t _ ↦ (pow_succ' (1 - ρ) t).symm
          have hpow1 : (1 - ρ) * ((1 - ρ) ^ k * u 0) = (1 - ρ) ^ (k + 1) * u 0 := by
            rw [← mul_assoc, ← pow_succ']
          rw [mul_add, hpow1, heq]
          ring
      _ = (1 - ρ) ^ (k + 1) * u 0 + B * ∑ t ∈ Finset.range (k + 1), (1 - ρ) ^ t := by
          rw [Finset.sum_range_succ', pow_zero, add_comm (∑ t ∈ Finset.range k, (1 - ρ) ^ (t + 1))]

private lemma sum_pow_le_inv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    ∑ t ∈ Finset.range k, q ^ t ≤ (1 - q)⁻¹ := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [geom_sum_eq hq1.ne, div_eq_mul_inv]
  have heq : (q ^ k - 1) * (q - 1)⁻¹ = (1 - q ^ k) * (1 - q)⁻¹ := by
    have hneg : q - 1 = -(1 - q) := by ring
    rw [hneg, inv_neg]
    ring
  rw [heq]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right
      (by linarith [pow_nonneg hq0 k] : 1 - q ^ k ≤ 1) (inv_nonneg.2 h1q.le)

/-! ### 1. Strongly Convex Convergence (Theorem 1) -/

section StronglyConvex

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

/-- Lyapunov function for strongly convex FLECS-CGD convergence:
$$\Psi_k = \mathbb{E}[F(w_k) - F(w_*)] +
\frac{c_{\mathrm{lyap}} L \mu_2^2 \alpha_0^2}{n}
\sum_{i=1}^n \mathbb{E}[\|h_k^i - h_*^i\|^2].$$ -/
@[expose] def strConvLyapunov (P : Measure Ω_prob) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℕ → Ω_prob → EuclideanSpace ℝ (Fin d))
    (h : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d))
    (w_star : EuclideanSpace ℝ (Fin d)) (h_star : Fin n → EuclideanSpace ℝ (Fin d))
    (c_lyap L μ₂ α₀ : ℝ) (k : ℕ) : ℝ :=
  ∫ ω, (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P +
    (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) *
      ∑ i : Fin n, ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P

/-- Definitional unfolding of `strConvLyapunov`. -/
theorem strConvLyapunov_def (P : Measure Ω_prob) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℕ → Ω_prob → EuclideanSpace ℝ (Fin d))
    (h : ℕ → Fin n → Ω_prob → EuclideanSpace ℝ (Fin d))
    (w_star : EuclideanSpace ℝ (Fin d)) (h_star : Fin n → EuclideanSpace ℝ (Fin d))
    (c_lyap L μ₂ α₀ : ℝ) (k : ℕ) :
    strConvLyapunov P f w h w_star h_star c_lyap L μ₂ α₀ k =
      ∫ ω, (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P +
        (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) *
          ∑ i : Fin n, ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P := rfl

/-- Nonnegativity of `strConvLyapunov` when `w_star` minimizes `fedAvgObj f`, `0 < n`, `0 ≤ c_lyap`,
and `0 < L`. -/
theorem strConvLyapunov_nonneg
    (hn : 0 < n) {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {L : ℝ} (hsmooth : ∀ i : Fin n, IsLSmoothDiff L (f i) (gradF i))
    {w_star : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (fedAvgObj f) Set.univ w_star)
    (h_star : Fin n → EuclideanSpace ℝ (Fin d))
    {c_lyap μ₂ α₀ : ℝ} (hc0 : 0 ≤ c_lyap) (k : ℕ) :
    0 ≤ strConvLyapunov P f w h w_star h_star c_lyap L μ₂ α₀ k := by
  have hf_nn : 0 ≤ ∫ ω, (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (hmin (Set.mem_univ _))
  have hh_nn : 0 ≤ (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) *
      ∑ i : Fin n, ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P :=
    mul_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc0 (hsmooth ⟨0, hn⟩).pos.le)
        (sq_nonneg _)) (sq_nonneg _)) (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _)
  exact add_nonneg hf_nn hh_nn

/-- Admissible strongly convex Lyapunov weight conditions matching the exact contraction
inequalities of Appendix C.2 (`main.tex` lines 729–745). -/
@[expose] def IsAdmissibleStrConvWeight (n : ℕ) (ω_comp μ L μ₁ α₀ γ₀ c_lyap : ℝ) : Prop :=
  0 ≤ c_lyap ∧ 2 * c_lyap * γ₀ * L ≤ μ ∧
    (1 - γ₀) * c_lyap + ω_comp / (n : ℝ) ≤ (1 - α₀ * μ * μ₁ / 2) * c_lyap

/-- Definitional unfolding of `IsAdmissibleStrConvWeight`. -/
theorem isAdmissibleStrConvWeight_def (n : ℕ) (ω_comp μ L μ₁ α₀ γ₀ c_lyap : ℝ) :
    IsAdmissibleStrConvWeight n ω_comp μ L μ₁ α₀ γ₀ c_lyap =
      (0 ≤ c_lyap ∧ 2 * c_lyap * γ₀ * L ≤ μ ∧
        (1 - γ₀) * c_lyap + ω_comp / (n : ℝ) ≤ (1 - α₀ * μ * μ₁ / 2) * c_lyap) := rfl

/-- Characterization of `IsAdmissibleStrConvWeight`. -/
@[grind =]
theorem isAdmissibleStrConvWeight_iff {n : ℕ} {ω_comp μ L μ₁ α₀ γ₀ c_lyap : ℝ} :
    IsAdmissibleStrConvWeight n ω_comp μ L μ₁ α₀ γ₀ c_lyap ↔
      0 ≤ c_lyap ∧ 2 * c_lyap * γ₀ * L ≤ μ ∧
        (1 - γ₀) * c_lyap + ω_comp / (n : ℝ) ≤ (1 - α₀ * μ * μ₁ / 2) * c_lyap := Iff.rfl

/-- Canonical admissible strongly convex Lyapunov weight
$c_{\mathrm{lyap}} = \frac{\mu}{2 \gamma_0 L}$ whenever
$\frac{\omega_{\mathrm{comp}}}{n} \le \frac{\mu}{2\gamma_0 L}
(\gamma_0 - \frac{\alpha_0 \mu \mu_1}{2})$. -/
theorem exists_admissible_strConvWeight {n : ℕ} {ω_comp μ L μ₁ α₀ γ₀ : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hγ : 0 < γ₀)
    (hn_large : ω_comp / (n : ℝ) ≤ (μ / (2 * γ₀ * L)) * (γ₀ - α₀ * μ * μ₁ / 2)) :
    IsAdmissibleStrConvWeight n ω_comp μ L μ₁ α₀ γ₀ (μ / (2 * γ₀ * L)) := by
  refine ⟨by positivity, ?_, ?_⟩
  · have heq : 2 * (μ / (2 * γ₀ * L)) * γ₀ * L = μ := by field_simp [hγ.ne', hL.ne']
    exact heq.le
  · linarith

/-- Raw one-step function-value descent inequality before applying the strong-convexity
gradient lower bound. -/
private theorem IsFlecsCgdProcess.strConv_f_diff_step_raw [IsProbabilityMeasure P]
    (hp : FlecsProc) (hn : 0 < n) {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ L μ₁ μ₂ α₀ : ℝ} (hconv : ∀ i : Fin n, IsStronglyConvexDiff μ (f i) (gradF i))
    (hsmooth : ∀ i : Fin n, IsLSmoothDiff L (f i) (gradF i))
    (hbnd : FlecsDirectionBounds ω_trunc Ω_trunc dirRule μ₁ μ₂)
    (hα_const : ∀ k, α k = α₀) (hα_pos : 0 < α₀)
    (w_star : EuclideanSpace ℝ (Fin d)) (hmin : IsMinOn (fedAvgObj f) Set.univ w_star)
    (h_star : Fin n → EuclideanSpace ℝ (Fin d)) (hh_star : ∀ i, h_star i = gradF i w_star)
    {σ : Fin n → ℝ} (hvar : HasBoundedGradVariance P ℋ g gradF w σ) (k : ℕ) :
    ∫ ω, (fedAvgObj f (w (k + 1) ω) - fedAvgObj f w_star) ∂P ≤
      ∫ ω, (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P -
        α₀ * μ₁ * ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P +
        (L * μ₂ ^ 2 * α₀ ^ 2 / 2) *
          ((2 * ω_comp / (n : ℝ) ^ 2) * ∑ i : Fin n, ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P +
            (2 * ω_comp / (n : ℝ) + 1) * (2 * L *
              ∫ ω, (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P) +
            (1 + ω_comp) * (avgVarBound σ / (n : ℝ))) := by
  obtain ⟨hμ₁_pos, hμ₁₂⟩ := hbnd.pos_le
  have hμ₂_pos : 0 < μ₂ := lt_of_lt_of_le hμ₁_pos hμ₁₂
  have hμ_pos : 0 < μ := (hconv ⟨0, hn⟩).pos
  have hL_pos : 0 < L := (hsmooth ⟨0, hn⟩).pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hF_conv : IsStronglyConvexDiff μ (fedAvgObj f) (fedAvgGrad gradF) :=
    IsStronglyConvexDiff.fedAvgObj hn hconv
  have hF_smooth : IsLSmoothDiff L (fedAvgObj f) (fedAvgGrad gradF) :=
    IsLSmoothDiff.fedAvgObj hn hsmooth
  have hF_grad0 : fedAvgGrad gradF w_star = 0 := hF_smooth.grad_eq_zero_of_isMinOn hmin
  have hh_bar : (n : ℝ)⁻¹ • ∑ i : Fin n, h_star i = 0 := by
    simp_rw [hh_star]; simpa [fedAvgGrad_apply] using hF_grad0
  have hint_wk : Integrable (fun ω ↦ fedAvgObj f (w k ω) - fedAvgObj f w_star) P :=
    integrable_obj_sub_lower_bound hF_smooth (fun x ↦ hmin (Set.mem_univ x))
      ((hp.stronglyMeasurable_w k).mono (ℱ.le k)).aestronglyMeasurable (hp.memLp_w k)
  have hint_wk1 : Integrable (fun ω ↦ fedAvgObj f (w (k + 1) ω) - fedAvgObj f w_star) P :=
    integrable_obj_sub_lower_bound hF_smooth (fun x ↦ hmin (Set.mem_univ x))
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
      fedAvgObj f (w (k + 1) ω) - fedAvgObj f w_star ≤
        (fedAvgObj f (w k ω) - fedAvgObj f w_star) -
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
      (fedAvgObj f (w k ω) - fedAvgObj f w_star) -
        α₀ * ⟪fedAvgGrad gradF (w k ω),
          (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
            (flecsProcGtildeAvg c h k ω)⟫_ℝ +
        (L * μ₂ ^ 2 * α₀ ^ 2 / 2) * ‖flecsProcGtildeAvg c h k ω‖ ^ 2) P :=
    (hint_wk.sub (hint_in.const_mul α₀)).add (hint_norm_g.const_mul _)
  have hE_step : ∫ ω, (fedAvgObj f (w (k + 1) ω) - fedAvgObj f w_star) ∂P ≤
      ∫ ω, (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P -
        α₀ * ∫ ω, ⟪fedAvgGrad gradF (w k ω),
          (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
            (flecsProcGtildeAvg c h k ω)⟫_ℝ ∂P +
        (L * μ₂ ^ 2 * α₀ ^ 2 / 2) * ∫ ω, ‖flecsProcGtildeAvg c h k ω‖ ^ 2 ∂P := by
    calc ∫ ω, (fedAvgObj f (w (k + 1) ω) - fedAvgObj f w_star) ∂P
        ≤ ∫ ω, ((fedAvgObj f (w k ω) - fedAvgObj f w_star) -
            α₀ * ⟪fedAvgGrad gradF (w k ω),
              (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
                (flecsProcGtildeAvg c h k ω)⟫_ℝ +
            (L * μ₂ ^ 2 * α₀ ^ 2 / 2) * ‖flecsProcGtildeAvg c h k ω‖ ^ 2) ∂P :=
          integral_mono hint_wk1 hint_rhs hpt
      _ = ∫ ω, ((fedAvgObj f (w k ω) - fedAvgObj f w_star) -
            α₀ * ⟪fedAvgGrad gradF (w k ω),
              (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
                (flecsProcGtildeAvg c h k ω)⟫_ℝ) ∂P +
            ∫ ω, (L * μ₂ ^ 2 * α₀ ^ 2 / 2) * ‖flecsProcGtildeAvg c h k ω‖ ^ 2 ∂P :=
          integral_add (hint_wk.sub (hint_in.const_mul α₀)) (hint_norm_g.const_mul _)
      _ = ∫ ω, (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P -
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
  have hE_gtilde_ub := hp.integral_norm_gtildeAvg_sub_hstar_sq_le hvar k h_star
  simp_rw [hh_bar, sub_zero] at hE_gtilde_ub
  have hE_sc : 2 * μ * ∫ ω, (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P ≤
      ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P := by
    have hpt_sc : ∀ ω : Ω_prob,
        2 * μ * (fedAvgObj f (w k ω) - fedAvgObj f w_star) ≤ ‖fedAvgGrad gradF (w k ω)‖ ^ 2 :=
      fun ω ↦ hF_conv.two_mul_sub_le_norm_grad_sq hmin (w k ω)
    calc 2 * μ * ∫ ω, (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P
        = ∫ ω, 2 * μ * (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P :=
          integral_mono (hint_wk.const_mul _) hint_norm_grad hpt_sc
  have hE_breg : (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P ≤
      2 * L * ∫ ω, (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P := by
    have hint_grad_diff : ∀ i : Fin n, Integrable (fun ω ↦ ‖gradF i (w k ω) - h_star i‖ ^ 2) P :=
      fun i ↦ integrable_sq_norm_of_memLp ((hp.memLp_gradF_w k i).sub (memLp_const (h_star i)))
    have hpt_breg : ∀ ω : Ω_prob,
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i (w k ω) - h_star i‖ ^ 2 ≤
          2 * L * (fedAvgObj f (w k ω) - fedAvgObj f w_star) := by
      intro ω
      have h1 := fedAvgObj_sub_ge_avg_norm_grad_sub_sq hsmooth
        (fun i ↦ (hconv i).convexOn) hmin (w k ω)
      simp_rw [hh_star]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * L)
      have hlne : 2 * L * ((1 / (2 * L)) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i (w k ω) - gradF i w_star‖ ^ 2)) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i (w k ω) - gradF i w_star‖ ^ 2 := by
        field_simp [hL_pos.ne']
      linarith
    have hint_sum :
        Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i (w k ω) - h_star i‖ ^ 2) P :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hint_grad_diff i).const_mul _
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P
        = ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_grad_diff i]
      _ ≤ ∫ ω, 2 * L * (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P :=
          integral_mono hint_sum (hint_wk.const_mul _) hpt_breg
      _ = 2 * L * ∫ ω, (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P :=
          integral_const_mul _ _
  set ΔF := ∫ ω, (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P
  set G2 := ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P
  set H2 := ∑ i : Fin n, ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P
  have hΔF_nn : 0 ≤ ΔF := integral_nonneg fun ω ↦ sub_nonneg.mpr (hmin (Set.mem_univ _))
  have hcombine1 : ∫ ω, (fedAvgObj f (w (k + 1) ω) - fedAvgObj f w_star) ∂P ≤
      ΔF - α₀ * μ₁ * G2 + (L * μ₂ ^ 2 * α₀ ^ 2 / 2) *
        ((2 * ω_comp / (n : ℝ) ^ 2) * H2 +
          (2 * ω_comp / (n : ℝ) + 1) * (2 * L * ΔF) +
          (1 + ω_comp) * (avgVarBound σ / (n : ℝ))) := by
    have hcoeff_nn : 0 ≤ L * μ₂ ^ 2 * α₀ ^ 2 / 2 := by positivity
    have h3 : (2 * ω_comp / (n : ℝ) + 1) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P) ≤
        (2 * ω_comp / (n : ℝ) + 1) * (2 * L * ΔF) :=
      mul_le_mul_of_nonneg_left hE_breg
        (add_nonneg (div_nonneg (mul_nonneg (by norm_num) hp.omega_comp_nonneg) hn_pos.le)
          zero_le_one)
    have h4 : ∫ ω, ‖flecsProcGtildeAvg c h k ω‖ ^ 2 ∂P ≤
        (2 * ω_comp / (n : ℝ) ^ 2) * H2 +
          (2 * ω_comp / (n : ℝ) + 1) * (2 * L * ΔF) +
          (1 + ω_comp) * (avgVarBound σ / (n : ℝ)) := by
      have hsub_le : ∫ ω, ‖flecsProcGtildeAvg c h k ω‖ ^ 2 ∂P ≤
          (2 * ω_comp / (n : ℝ) ^ 2) * H2 +
            (2 * ω_comp / (n : ℝ) + 1) *
              ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P) +
            (1 + ω_comp) * (avgVarBound σ / (n : ℝ)) := by
        simpa [H2] using hE_gtilde_ub
      exact hsub_le.trans (by gcongr)
    have h5 := mul_le_mul_of_nonneg_left h4 hcoeff_nn
    have h6 := mul_le_mul_of_nonneg_left hE_inner_lb hα_pos.le
    rw [← hE_inner_eq] at h6
    have hneg6 : -(α₀ * ∫ ω, ⟪fedAvgGrad gradF (w k ω),
        (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
          (flecsProcGtildeAvg c h k ω)⟫_ℝ ∂P) ≤ -(α₀ * (μ₁ * G2)) :=
      neg_le_neg h6
    calc ∫ ω, (fedAvgObj f (w (k + 1) ω) - fedAvgObj f w_star) ∂P
        ≤ ΔF - α₀ * ∫ ω, ⟪fedAvgGrad gradF (w k ω),
            (flecsProcPrecond ω_trunc Ω_trunc dirRule B S Y C k ω).toEuclideanLin
              (flecsProcGtildeAvg c h k ω)⟫_ℝ ∂P +
            (L * μ₂ ^ 2 * α₀ ^ 2 / 2) * ∫ ω, ‖flecsProcGtildeAvg c h k ω‖ ^ 2 ∂P := hE_step
      _ ≤ ΔF + -(α₀ * (μ₁ * G2)) + (L * μ₂ ^ 2 * α₀ ^ 2 / 2) *
            ((2 * ω_comp / (n : ℝ) ^ 2) * H2 +
              (2 * ω_comp / (n : ℝ) + 1) * (2 * L * ΔF) +
              (1 + ω_comp) * (avgVarBound σ / (n : ℝ))) := by
          rw [sub_eq_add_neg ΔF]
          exact add_le_add (add_le_add_right hneg6 ΔF) h5
      _ = ΔF - α₀ * μ₁ * G2 + (L * μ₂ ^ 2 * α₀ ^ 2 / 2) *
            ((2 * ω_comp / (n : ℝ) ^ 2) * H2 +
              (2 * ω_comp / (n : ℝ) + 1) * (2 * L * ΔF) +
              (1 + ω_comp) * (avgVarBound σ / (n : ℝ))) := by ring
  exact hcombine1

/-- One-step function-value descent inequality in the strongly convex case
(Eq. (19), `main.tex` line 706, under the exact sharp step-size bound
$0 < \alpha_0 \le \frac{3\mu\mu_1}{4 L^2 \mu_2^2 (1 + \omega_{\mathrm{comp}}/n)}$). -/
theorem IsFlecsCgdProcess.strConv_f_diff_step_le [IsProbabilityMeasure P] (hp : FlecsProc)
    (hn : 0 < n) (hd : 0 < d) {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ L μ₁ μ₂ α₀ : ℝ} (hconv : ∀ i : Fin n, IsStronglyConvexDiff μ (f i) (gradF i))
    (hsmooth : ∀ i : Fin n, IsLSmoothDiff L (f i) (gradF i))
    (hbnd : FlecsDirectionBounds ω_trunc Ω_trunc dirRule μ₁ μ₂)
    (hα_const : ∀ k, α k = α₀) (hα_pos : 0 < α₀)
    (hα_ub : α₀ ≤ 3 * μ * μ₁ / (4 * L ^ 2 * μ₂ ^ 2 * (1 + ω_comp / (n : ℝ))))
    (w_star : EuclideanSpace ℝ (Fin d)) (hmin : IsMinOn (fedAvgObj f) Set.univ w_star)
    (h_star : Fin n → EuclideanSpace ℝ (Fin d)) (hh_star : ∀ i, h_star i = gradF i w_star)
    {σ : Fin n → ℝ} (hvar : HasBoundedGradVariance P ℋ g gradF w σ) (k : ℕ) :
    ∫ ω, (fedAvgObj f (w (k + 1) ω) - fedAvgObj f w_star) ∂P ≤
      (1 - α₀ * μ * μ₁ / 2) * ∫ ω, (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P -
        (L * α₀ ^ 2 * μ₂ ^ 2 / 2) * ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P +
        (L * μ₂ ^ 2 * α₀ ^ 2 * ω_comp / (n : ℝ) ^ 2) *
          ∑ i : Fin n, ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P +
        (ω_comp + 1) * (L * μ₂ ^ 2 * α₀ ^ 2 * avgVarBound σ / (2 * (n : ℝ))) := by
  obtain ⟨hμ₁_pos, hμ₁₂⟩ := hbnd.pos_le
  have hμ₂_pos : 0 < μ₂ := lt_of_lt_of_le hμ₁_pos hμ₁₂
  have hμ_pos : 0 < μ := (hconv ⟨0, hn⟩).pos
  have hL_pos : 0 < L := (hsmooth ⟨0, hn⟩).pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hF_conv : IsStronglyConvexDiff μ (fedAvgObj f) (fedAvgGrad gradF) :=
    IsStronglyConvexDiff.fedAvgObj hn hconv
  have hF_smooth : IsLSmoothDiff L (fedAvgObj f) (fedAvgGrad gradF) :=
    IsLSmoothDiff.fedAvgObj hn hsmooth
  have hcombine1 := hp.strConv_f_diff_step_raw hn hconv hsmooth hbnd hα_const hα_pos
    w_star hmin h_star hh_star hvar k
  set ΔF := ∫ ω, (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P
  set G2 := ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P
  set H2 := ∑ i : Fin n, ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P
  have hΔF_nn : 0 ≤ ΔF := integral_nonneg fun ω ↦ sub_nonneg.mpr (hmin (Set.mem_univ _))
  have hE_sc : 2 * μ * ΔF ≤ G2 := by
    have hint_wk : Integrable (fun ω ↦ fedAvgObj f (w k ω) - fedAvgObj f w_star) P :=
      integrable_obj_sub_lower_bound hF_smooth (fun x ↦ hmin (Set.mem_univ x))
        ((hp.stronglyMeasurable_w k).mono (ℱ.le k)).aestronglyMeasurable (hp.memLp_w k)
    have hint_norm_grad : Integrable (fun ω ↦ ‖fedAvgGrad gradF (w k ω)‖ ^ 2) P :=
      integrable_sq_norm_of_memLp (hp.memLp_fedAvgGrad_w k)
    calc 2 * μ * ΔF
        = ∫ ω, (2 * μ * (fedAvgObj f (w k ω) - fedAvgObj f w_star)) ∂P :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P :=
          integral_mono (hint_wk.const_mul _) hint_norm_grad
            (fun ω ↦ hF_conv.two_mul_sub_le_norm_grad_sq hmin (w k ω))
  have hμ_le_L : μ ≤ L := by
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have htan := hF_conv.tangent_le 0 e₀
    have hup := hF_smooth.quad_upper_bound 0 e₀
    have hn1 : ‖(0 : EuclideanSpace ℝ (Fin d)) - e₀‖ ^ 2 = 1 := by
      rw [zero_sub, norm_neg]; simp [e₀]
    rw [hn1] at htan hup
    linarith
  have hden : 0 < 4 * L ^ 2 * μ₂ ^ 2 * (1 + ω_comp / (n : ℝ)) := by
    have h1 : 0 < 1 + ω_comp / (n : ℝ) := by
      have hw : 0 ≤ ω_comp := hp.omega_comp_nonneg
      positivity
    positivity
  have hα_mul : 2 * L ^ 2 * μ₂ ^ 2 * (1 + ω_comp / (n : ℝ)) * α₀ ≤ (3 / 2) * μ * μ₁ := by
    nlinarith [(le_div_iff₀ hden).mp hα_ub]
  have h1wn : 1 ≤ 1 + ω_comp / (n : ℝ) := by linarith [div_nonneg hp.omega_comp_nonneg hn_pos.le]
  have hrem_pos : 0 ≤ α₀ * μ₁ - L * α₀ ^ 2 * μ₂ ^ 2 / 2 := by
    have h2L2 : 2 * L ^ 2 * μ₂ ^ 2 * α₀ ≤ (3 / 2) * μ * μ₁ := by
      have := mul_le_mul_of_nonneg_left h1wn (by positivity : 0 ≤ 2 * L ^ 2 * μ₂ ^ 2 * α₀)
      linarith
    have hLmu : L * α₀ * μ₂ ^ 2 ≤ 2 * μ₁ := by nlinarith [hL_pos, hμ_le_L, hμ₁_pos]
    nlinarith [hα_pos]
  have hG2_split : -(α₀ * μ₁ * G2) ≤
      -(2 * μ * (α₀ * μ₁ - L * α₀ ^ 2 * μ₂ ^ 2 / 2) * ΔF) - (L * α₀ ^ 2 * μ₂ ^ 2 / 2) * G2 := by
    have hmul := mul_le_mul_of_nonneg_left hE_sc hrem_pos
    linarith
  have hΔF_coeff :
      (1 - 2 * μ * (α₀ * μ₁ - L * α₀ ^ 2 * μ₂ ^ 2 / 2) +
        (L * μ₂ ^ 2 * α₀ ^ 2 / 2) * ((2 * ω_comp / (n : ℝ) + 1) * (2 * L))) * ΔF ≤
      (1 - α₀ * μ * μ₁ / 2) * ΔF := by
    have hμL : L * μ * μ₂ ^ 2 * α₀ ^ 2 ≤ L ^ 2 * μ₂ ^ 2 * α₀ ^ 2 := by
      have : μ * (L * μ₂ ^ 2 * α₀ ^ 2) ≤ L * (L * μ₂ ^ 2 * α₀ ^ 2) :=
        mul_le_mul_of_nonneg_right hμ_le_L (by positivity)
      linarith
    have hpoly :
        L * μ * μ₂ ^ 2 * α₀ ^ 2 +
            L ^ 2 * μ₂ ^ 2 * (2 * ω_comp / (n : ℝ) + 1) * α₀ ^ 2 ≤
          2 * L ^ 2 * μ₂ ^ 2 * (1 + ω_comp / (n : ℝ)) * α₀ ^ 2 := by
      have hexp1 :
          L ^ 2 * μ₂ ^ 2 * α₀ ^ 2 + L ^ 2 * μ₂ ^ 2 * (2 * ω_comp / (n : ℝ) + 1) * α₀ ^ 2 =
            2 * L ^ 2 * μ₂ ^ 2 * (1 + ω_comp / (n : ℝ)) * α₀ ^ 2 := by ring
      linarith
    have hbound_α : 2 * L ^ 2 * μ₂ ^ 2 * (1 + ω_comp / (n : ℝ)) * α₀ ^ 2 ≤
        (3 / 2) * α₀ * μ * μ₁ := by
      have := mul_le_mul_of_nonneg_right hα_mul hα_pos.le
      linarith
    have hcoef_le :
        1 - 2 * μ * (α₀ * μ₁ - L * α₀ ^ 2 * μ₂ ^ 2 / 2) +
          (L * μ₂ ^ 2 * α₀ ^ 2 / 2) * ((2 * ω_comp / (n : ℝ) + 1) * (2 * L)) ≤
          1 - α₀ * μ * μ₁ / 2 := by
      have hrew :
          1 - 2 * μ * (α₀ * μ₁ - L * α₀ ^ 2 * μ₂ ^ 2 / 2) +
            (L * μ₂ ^ 2 * α₀ ^ 2 / 2) * ((2 * ω_comp / (n : ℝ) + 1) * (2 * L)) =
            1 - 2 * α₀ * μ * μ₁ +
              (L * μ * μ₂ ^ 2 * α₀ ^ 2 +
                L ^ 2 * μ₂ ^ 2 * (2 * ω_comp / (n : ℝ) + 1) * α₀ ^ 2) := by ring
      linarith
    exact mul_le_mul_of_nonneg_right hcoef_le hΔF_nn
  have hclean1 :
      (L * μ₂ ^ 2 * α₀ ^ 2 / 2) * (2 * ω_comp / (n : ℝ) ^ 2 * H2) =
        (L * μ₂ ^ 2 * α₀ ^ 2 * ω_comp / (n : ℝ) ^ 2) * H2 := by ring
  have hclean2 :
      (L * μ₂ ^ 2 * α₀ ^ 2 / 2) * ((1 + ω_comp) * (avgVarBound σ / (n : ℝ))) =
        (ω_comp + 1) * (L * μ₂ ^ 2 * α₀ ^ 2 * avgVarBound σ / (2 * (n : ℝ))) := by ring
  have hcombine2 :
      ΔF - α₀ * μ₁ * G2 + (L * μ₂ ^ 2 * α₀ ^ 2 / 2) *
        ((2 * ω_comp / (n : ℝ) ^ 2) * H2 +
          (2 * ω_comp / (n : ℝ) + 1) * (2 * L * ΔF) +
          (1 + ω_comp) * (avgVarBound σ / (n : ℝ))) ≤
        (1 - 2 * μ * (α₀ * μ₁ - L * α₀ ^ 2 * μ₂ ^ 2 / 2) +
          (L * μ₂ ^ 2 * α₀ ^ 2 / 2) * ((2 * ω_comp / (n : ℝ) + 1) * (2 * L))) * ΔF -
          (L * α₀ ^ 2 * μ₂ ^ 2 / 2) * G2 +
          (L * μ₂ ^ 2 * α₀ ^ 2 * ω_comp / (n : ℝ) ^ 2) * H2 +
          (ω_comp + 1) * (L * μ₂ ^ 2 * α₀ ^ 2 * avgVarBound σ / (2 * (n : ℝ))) := by
    have hrew_eq :
        ΔF + -(2 * μ * (α₀ * μ₁ - L * α₀ ^ 2 * μ₂ ^ 2 / 2) * ΔF) -
          (L * α₀ ^ 2 * μ₂ ^ 2 / 2) * G2 +
          (L * μ₂ ^ 2 * α₀ ^ 2 / 2) *
            ((2 * ω_comp / (n : ℝ) ^ 2) * H2 +
              (2 * ω_comp / (n : ℝ) + 1) * (2 * L * ΔF) +
              (1 + ω_comp) * (avgVarBound σ / (n : ℝ))) =
        (1 - 2 * μ * (α₀ * μ₁ - L * α₀ ^ 2 * μ₂ ^ 2 / 2) +
          (L * μ₂ ^ 2 * α₀ ^ 2 / 2) * ((2 * ω_comp / (n : ℝ) + 1) * (2 * L))) * ΔF -
          (L * α₀ ^ 2 * μ₂ ^ 2 / 2) * G2 +
          (L * μ₂ ^ 2 * α₀ ^ 2 * ω_comp / (n : ℝ) ^ 2) * H2 +
          (ω_comp + 1) * (L * μ₂ ^ 2 * α₀ ^ 2 * avgVarBound σ / (2 * (n : ℝ))) := by ring
    linarith only [hG2_split, hrew_eq]
  have hcombine3 :
      ∫ ω, (fedAvgObj f (w (k + 1) ω) - fedAvgObj f w_star) ∂P ≤
        (1 - 2 * μ * (α₀ * μ₁ - L * α₀ ^ 2 * μ₂ ^ 2 / 2) +
          (L * μ₂ ^ 2 * α₀ ^ 2 / 2) * ((2 * ω_comp / (n : ℝ) + 1) * (2 * L))) * ΔF -
          (L * α₀ ^ 2 * μ₂ ^ 2 / 2) * G2 +
          (L * μ₂ ^ 2 * α₀ ^ 2 * ω_comp / (n : ℝ) ^ 2) * H2 +
          (ω_comp + 1) * (L * μ₂ ^ 2 * α₀ ^ 2 * avgVarBound σ / (2 * (n : ℝ))) :=
    hcombine1.trans hcombine2
  linarith [hcombine3, hΔF_coeff]

/-- One-step contraction inequality for the strongly convex Lyapunov function `strConvLyapunov`
(`main.tex`, Appendix C.2, lines 718–750). -/
theorem IsFlecsCgdProcess.strConv_lyapunov_step_le [IsProbabilityMeasure P] (hp : FlecsProc)
    (hn : 0 < n) (hd : 0 < d) {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ L μ₁ μ₂ α₀ γ₀ c_lyap : ℝ}
    (hconv : ∀ i : Fin n, IsStronglyConvexDiff μ (f i) (gradF i))
    (hsmooth : ∀ i : Fin n, IsLSmoothDiff L (f i) (gradF i))
    (hbnd : FlecsDirectionBounds ω_trunc Ω_trunc dirRule μ₁ μ₂)
    (hα_const : ∀ k, α k = α₀) (hα_pos : 0 < α₀)
    (hα_ub : α₀ ≤ 3 * μ * μ₁ / (4 * L ^ 2 * μ₂ ^ 2 * (1 + ω_comp / (n : ℝ))))
    (hγ_const : ∀ k, γ k = γ₀) (hγ_pos : 0 < γ₀) (hγ_ub : γ₀ * (ω_comp + 1) ≤ 1)
    (hc_adm : IsAdmissibleStrConvWeight n ω_comp μ L μ₁ α₀ γ₀ c_lyap)
    (w_star : EuclideanSpace ℝ (Fin d)) (hmin : IsMinOn (fedAvgObj f) Set.univ w_star)
    (h_star : Fin n → EuclideanSpace ℝ (Fin d)) (hh_star : ∀ i, h_star i = gradF i w_star)
    {σ : Fin n → ℝ} (hvar : HasBoundedGradVariance P ℋ g gradF w σ) (k : ℕ) :
    strConvLyapunov P f w h w_star h_star c_lyap L μ₂ α₀ (k + 1) ≤
      (1 - α₀ * μ * μ₁ / 2) * strConvLyapunov P f w h w_star h_star c_lyap L μ₂ α₀ k +
        ((ω_comp + 1) / (2 * (n : ℝ)) + γ₀ * c_lyap) *
          (L * μ₂ ^ 2 * α₀ ^ 2 * avgVarBound σ) := by
  obtain ⟨hc0, hc_grad, hc_contr⟩ := hc_adm
  obtain ⟨hμ₁_pos, hμ₁₂⟩ := hbnd.pos_le
  have hμ_pos : 0 < μ := (hconv ⟨0, hn⟩).pos
  have hL_pos : 0 < L := (hsmooth ⟨0, hn⟩).pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hF_smooth : IsLSmoothDiff L (fedAvgObj f) (fedAvgGrad gradF) :=
    IsLSmoothDiff.fedAvgObj hn hsmooth
  have hF_conv : IsStronglyConvexDiff μ (fedAvgObj f) (fedAvgGrad gradF) :=
    IsStronglyConvexDiff.fedAvgObj hn hconv
  have hstep_f := hp.strConv_f_diff_step_le hn hd hconv hsmooth hbnd hα_const hα_pos hα_ub
    w_star hmin h_star hh_star hvar k
  have hmem_i : ∀ i : Fin n,
      ∫ ω, ‖h (k + 1) i ω - h_star i‖ ^ 2 ∂P ≤
        (1 - γ₀) * ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P +
          γ₀ * ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P + γ₀ * (σ i) ^ 2 := by
    intro i
    have h1 := hp.integral_norm_h_next_sub_sq_le_of_hasBoundedGradVariance hvar k i h_star
      (by rw [hγ_const k]; exact hγ_pos.le) (by rw [hγ_const k]; exact hγ_ub)
    simpa only [hγ_const k] using h1
  have hmem_sum :
      ∑ i : Fin n, ∫ ω, ‖h (k + 1) i ω - h_star i‖ ^ 2 ∂P ≤
        (1 - γ₀) * ∑ i : Fin n, ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P +
          γ₀ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P +
          γ₀ * ((n : ℝ) * avgVarBound σ) := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hmem_i i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hsig : γ₀ * ∑ i : Fin n, (σ i) ^ 2 = γ₀ * ((n : ℝ) * avgVarBound σ) := by
      rw [avgVarBound_def]
      field_simp [hn_pos.ne']
    linarith
  have hE_breg : (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P ≤
      2 * L * ∫ ω, (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P := by
    have hint_grad_diff : ∀ i : Fin n, Integrable (fun ω ↦ ‖gradF i (w k ω) - h_star i‖ ^ 2) P :=
      fun i ↦ integrable_sq_norm_of_memLp ((hp.memLp_gradF_w k i).sub (memLp_const (h_star i)))
    have hint_wk : Integrable (fun ω ↦ fedAvgObj f (w k ω) - fedAvgObj f w_star) P :=
      integrable_obj_sub_lower_bound hF_smooth (fun x ↦ hmin (Set.mem_univ x))
        ((hp.stronglyMeasurable_w k).mono (ℱ.le k)).aestronglyMeasurable (hp.memLp_w k)
    have hpt_breg : ∀ ω : Ω_prob,
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i (w k ω) - h_star i‖ ^ 2 ≤
          2 * L * (fedAvgObj f (w k ω) - fedAvgObj f w_star) := by
      intro ω
      have h1 := fedAvgObj_sub_ge_avg_norm_grad_sub_sq hsmooth
        (fun i ↦ (hconv i).convexOn) hmin (w k ω)
      simp_rw [hh_star]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * L)
      have hlne : 2 * L * ((1 / (2 * L)) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i (w k ω) - gradF i w_star‖ ^ 2)) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i (w k ω) - gradF i w_star‖ ^ 2 := by
        field_simp [hL_pos.ne']
      linarith
    have hint_sum :
        Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i (w k ω) - h_star i‖ ^ 2) P :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hint_grad_diff i).const_mul _
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P
        = ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_grad_diff i]
      _ ≤ ∫ ω, 2 * L * (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P :=
          integral_mono hint_sum (hint_wk.const_mul _) hpt_breg
      _ = 2 * L * ∫ ω, (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P :=
          integral_const_mul _ _
  have hE_sc : 2 * μ * ∫ ω, (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P ≤
      ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P := by
    have hint_wk : Integrable (fun ω ↦ fedAvgObj f (w k ω) - fedAvgObj f w_star) P :=
      integrable_obj_sub_lower_bound hF_smooth (fun x ↦ hmin (Set.mem_univ x))
        ((hp.stronglyMeasurable_w k).mono (ℱ.le k)).aestronglyMeasurable (hp.memLp_w k)
    have hint_norm_grad : Integrable (fun ω ↦ ‖fedAvgGrad gradF (w k ω)‖ ^ 2) P :=
      integrable_sq_norm_of_memLp (hp.memLp_fedAvgGrad_w k)
    calc 2 * μ * ∫ ω, (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P
        = ∫ ω, 2 * μ * (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P :=
          integral_mono (hint_wk.const_mul _) hint_norm_grad
            (fun ω ↦ hF_conv.two_mul_sub_le_norm_grad_sq hmin (w k ω))
  set ΔF := ∫ ω, (fedAvgObj f (w k ω) - fedAvgObj f w_star) ∂P
  set G2 := ∫ ω, ‖fedAvgGrad gradF (w k ω)‖ ^ 2 ∂P
  set H2 := ∑ i : Fin n, ∫ ω, ‖h k i ω - h_star i‖ ^ 2 ∂P
  have hΔF_nn : 0 ≤ ΔF := integral_nonneg fun ω ↦ sub_nonneg.mpr (hmin (Set.mem_univ _))
  have hH2_nn : 0 ≤ H2 := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  have hgrad_cancel :
      -(L * α₀ ^ 2 * μ₂ ^ 2 / 2) * G2 +
        (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) *
          (γ₀ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P) ≤ 0 := by
    have h1 : (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) *
          (γ₀ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P) =
        (c_lyap * γ₀ * L * μ₂ ^ 2 * α₀ ^ 2) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P) := by
      rw [div_eq_mul_inv]; ring
    have h2 : (c_lyap * γ₀ * L * μ₂ ^ 2 * α₀ ^ 2) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P) ≤
        (c_lyap * γ₀ * L * μ₂ ^ 2 * α₀ ^ 2) * (2 * L * ΔF) :=
      mul_le_mul_of_nonneg_left hE_breg (by positivity)
    have h3 : (c_lyap * γ₀ * L * μ₂ ^ 2 * α₀ ^ 2) * (2 * L * ΔF) =
        (2 * c_lyap * γ₀ * L) * (L * μ₂ ^ 2 * α₀ ^ 2 * ΔF) := by ring
    have h4 : (2 * c_lyap * γ₀ * L) * (L * μ₂ ^ 2 * α₀ ^ 2 * ΔF) ≤
        μ * (L * μ₂ ^ 2 * α₀ ^ 2 * ΔF) :=
      mul_le_mul_of_nonneg_right hc_grad (by positivity)
    have h5 : -(L * α₀ ^ 2 * μ₂ ^ 2 / 2) * G2 ≤ -(L * α₀ ^ 2 * μ₂ ^ 2 / 2) * (2 * μ * ΔF) := by
      have hsc := mul_le_mul_of_nonneg_left hE_sc (by positivity : 0 ≤ L * α₀ ^ 2 * μ₂ ^ 2 / 2)
      linarith
    have h6 : -(L * α₀ ^ 2 * μ₂ ^ 2 / 2) * (2 * μ * ΔF) + μ * (L * μ₂ ^ 2 * α₀ ^ 2 * ΔF) = 0 := by
      ring
    linarith
  have hH_coeff :
      (L * μ₂ ^ 2 * α₀ ^ 2 * ω_comp / (n : ℝ) ^ 2) * H2 +
        (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) * ((1 - γ₀) * H2) ≤
      (1 - α₀ * μ * μ₁ / 2) * ((c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) * H2) := by
    have hscale := mul_le_mul_of_nonneg_left hc_contr
      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hL_pos.le (sq_nonneg μ₂)) (sq_nonneg α₀))
        hH2_nn) hn_pos.le)
    have hleft :
        (L * μ₂ ^ 2 * α₀ ^ 2 * H2 / (n : ℝ)) * ((1 - γ₀) * c_lyap + ω_comp / (n : ℝ)) =
          (L * μ₂ ^ 2 * α₀ ^ 2 * ω_comp / (n : ℝ) ^ 2) * H2 +
            (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) * ((1 - γ₀) * H2) := by
      rw [sq]; field_simp [hn_pos.ne']; ring
    have hright :
        (L * μ₂ ^ 2 * α₀ ^ 2 * H2 / (n : ℝ)) * ((1 - α₀ * μ * μ₁ / 2) * c_lyap) =
          (1 - α₀ * μ * μ₁ / 2) * ((c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) * H2) := by
      field_simp [hn_pos.ne']
    linarith
  have hsig_eq :
      (ω_comp + 1) * (L * μ₂ ^ 2 * α₀ ^ 2 * avgVarBound σ / (2 * (n : ℝ))) +
        (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) * (γ₀ * ((n : ℝ) * avgVarBound σ)) =
      ((ω_comp + 1) / (2 * (n : ℝ)) + γ₀ * c_lyap) *
        (L * μ₂ ^ 2 * α₀ ^ 2 * avgVarBound σ) := by
    field_simp [hn_pos.ne']
  have hmem_scaled :
      (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) *
          ∑ i : Fin n, ∫ ω, ‖h (k + 1) i ω - h_star i‖ ^ 2 ∂P ≤
        (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) *
          ((1 - γ₀) * H2 + γ₀ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P +
            γ₀ * ((n : ℝ) * avgVarBound σ)) := by
    have hmul := mul_le_mul_of_nonneg_left hmem_sum
      (div_nonneg (mul_nonneg (mul_nonneg hc0 hL_pos.le) (mul_nonneg (sq_nonneg μ₂) (sq_nonneg α₀)))
        hn_pos.le)
    have heq_fac : c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ) =
        c_lyap * L * (μ₂ ^ 2 * α₀ ^ 2) / (n : ℝ) := by ring
    simpa only [← heq_fac] using hmul
  have hmem_expand :
      (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) *
          ((1 - γ₀) * H2 + γ₀ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P +
            γ₀ * ((n : ℝ) * avgVarBound σ)) =
        (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) * ((1 - γ₀) * H2) +
          (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) *
            (γ₀ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P) +
          (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) * (γ₀ * ((n : ℝ) * avgVarBound σ)) := by ring
  have hlyap_expand :
      (1 - α₀ * μ * μ₁ / 2) *
          (ΔF + (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) * H2) =
        (1 - α₀ * μ * μ₁ / 2) * ΔF +
          (1 - α₀ * μ * μ₁ / 2) * ((c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) * H2) := by ring
  have hstep1 :
      strConvLyapunov P f w h w_star h_star c_lyap L μ₂ α₀ (k + 1) ≤
        (1 - α₀ * μ * μ₁ / 2) * ΔF - (L * α₀ ^ 2 * μ₂ ^ 2 / 2) * G2 +
          (L * μ₂ ^ 2 * α₀ ^ 2 * ω_comp / (n : ℝ) ^ 2) * H2 +
          (ω_comp + 1) * (L * μ₂ ^ 2 * α₀ ^ 2 * avgVarBound σ / (2 * (n : ℝ))) +
          ((c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) * ((1 - γ₀) * H2) +
            (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) *
              (γ₀ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P) +
            (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) * (γ₀ * ((n : ℝ) * avgVarBound σ))) := by
    rw [strConvLyapunov_def]
    have hm := hmem_scaled.trans_eq hmem_expand
    exact add_le_add hstep_f hm
  have hstep2 :
      (1 - α₀ * μ * μ₁ / 2) * ΔF - (L * α₀ ^ 2 * μ₂ ^ 2 / 2) * G2 +
          (L * μ₂ ^ 2 * α₀ ^ 2 * ω_comp / (n : ℝ) ^ 2) * H2 +
          (ω_comp + 1) * (L * μ₂ ^ 2 * α₀ ^ 2 * avgVarBound σ / (2 * (n : ℝ))) +
          ((c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) * ((1 - γ₀) * H2) +
            (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) *
              (γ₀ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P) +
            (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) * (γ₀ * ((n : ℝ) * avgVarBound σ))) =
        (1 - α₀ * μ * μ₁ / 2) * ΔF +
          (-(L * α₀ ^ 2 * μ₂ ^ 2 / 2) * G2 +
            (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) *
              (γ₀ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P)) +
          ((L * μ₂ ^ 2 * α₀ ^ 2 * ω_comp / (n : ℝ) ^ 2) * H2 +
            (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) * ((1 - γ₀) * H2)) +
          ((ω_comp + 1) * (L * μ₂ ^ 2 * α₀ ^ 2 * avgVarBound σ / (2 * (n : ℝ))) +
            (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) * (γ₀ * ((n : ℝ) * avgVarBound σ))) := by
    ring
  have hstep3 :
      (1 - α₀ * μ * μ₁ / 2) * ΔF +
          (-(L * α₀ ^ 2 * μ₂ ^ 2 / 2) * G2 +
            (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) *
              (γ₀ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P)) +
          ((L * μ₂ ^ 2 * α₀ ^ 2 * ω_comp / (n : ℝ) ^ 2) * H2 +
            (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) * ((1 - γ₀) * H2)) +
          ((ω_comp + 1) * (L * μ₂ ^ 2 * α₀ ^ 2 * avgVarBound σ / (2 * (n : ℝ))) +
            (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) * (γ₀ * ((n : ℝ) * avgVarBound σ))) ≤
        (1 - α₀ * μ * μ₁ / 2) * strConvLyapunov P f w h w_star h_star c_lyap L μ₂ α₀ k +
          ((ω_comp + 1) / (2 * (n : ℝ)) + γ₀ * c_lyap) *
            (L * μ₂ ^ 2 * α₀ ^ 2 * avgVarBound σ) := by
    rw [strConvLyapunov_def, ← hsig_eq]
    have h1 : (1 - α₀ * μ * μ₁ / 2) * ΔF +
          (-(L * α₀ ^ 2 * μ₂ ^ 2 / 2) * G2 +
            (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) *
              (γ₀ * ∑ i : Fin n, ∫ ω, ‖gradF i (w k ω) - h_star i‖ ^ 2 ∂P)) ≤
        (1 - α₀ * μ * μ₁ / 2) * ΔF := by linarith [hgrad_cancel]
    have h2 := add_le_add h1 hH_coeff
    have h3 := add_le_add_left h2
      ((ω_comp + 1) * (L * μ₂ ^ 2 * α₀ ^ 2 * avgVarBound σ / (2 * (n : ℝ))) +
        (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) * (γ₀ * ((n : ℝ) * avgVarBound σ)))
    have h4 :
        (1 - α₀ * μ * μ₁ / 2) * ΔF +
            (1 - α₀ * μ * μ₁ / 2) * (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ) * H2) +
          ((ω_comp + 1) * (L * μ₂ ^ 2 * α₀ ^ 2 * avgVarBound σ / (2 * (n : ℝ))) +
            (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) * (γ₀ * ((n : ℝ) * avgVarBound σ))) =
        (1 - α₀ * μ * μ₁ / 2) * (ΔF + c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ) * H2) +
          ((ω_comp + 1) * (L * μ₂ ^ 2 * α₀ ^ 2 * avgVarBound σ / (2 * (n : ℝ))) +
            (c_lyap * L * μ₂ ^ 2 * α₀ ^ 2 / (n : ℝ)) * (γ₀ * ((n : ℝ) * avgVarBound σ))) := by
      ring
    exact h3.trans_eq h4
  exact hstep1.trans (hstep2 ▸ hstep3)

/-- Global linear convergence to an $O(\alpha_0 \sigma^2)$-neighborhood in the strongly convex
setting (Theorem 1 / compiled Theorem 4, `main.tex` lines 289–297 & 660–756). -/
theorem IsFlecsCgdProcess.strConv_lyapunov_converges [IsProbabilityMeasure P] (hp : FlecsProc)
    (hn : 0 < n) (hd : 0 < d) {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ L μ₁ μ₂ α₀ γ₀ c_lyap : ℝ}
    (hconv : ∀ i : Fin n, IsStronglyConvexDiff μ (f i) (gradF i))
    (hsmooth : ∀ i : Fin n, IsLSmoothDiff L (f i) (gradF i))
    (hbnd : FlecsDirectionBounds ω_trunc Ω_trunc dirRule μ₁ μ₂)
    (hα_const : ∀ k, α k = α₀) (hα_pos : 0 < α₀)
    (hα_ub : α₀ ≤ 3 * μ * μ₁ / (4 * L ^ 2 * μ₂ ^ 2 * (1 + ω_comp / (n : ℝ))))
    (hγ_const : ∀ k, γ k = γ₀) (hγ_pos : 0 < γ₀) (hγ_ub : γ₀ * (ω_comp + 1) ≤ 1)
    (hc_adm : IsAdmissibleStrConvWeight n ω_comp μ L μ₁ α₀ γ₀ c_lyap)
    (w_star : EuclideanSpace ℝ (Fin d)) (hmin : IsMinOn (fedAvgObj f) Set.univ w_star)
    (h_star : Fin n → EuclideanSpace ℝ (Fin d)) (hh_star : ∀ i, h_star i = gradF i w_star)
    {σ : Fin n → ℝ} (hvar : HasBoundedGradVariance P ℋ g gradF w σ) (k : ℕ) :
    strConvLyapunov P f w h w_star h_star c_lyap L μ₂ α₀ k ≤
      (1 - α₀ * μ * μ₁ / 2) ^ k *
        strConvLyapunov P f w h w_star h_star c_lyap L μ₂ α₀ 0 +
      ((ω_comp + 1) / (2 * (n : ℝ)) + γ₀ * c_lyap) *
        (2 * L * μ₂ ^ 2 * α₀ / (μ * μ₁)) * avgVarBound σ := by
  obtain ⟨hμ₁_pos, hμ₁₂⟩ := hbnd.pos_le
  have hμ₂_pos : 0 < μ₂ := lt_of_lt_of_le hμ₁_pos hμ₁₂
  have hμ_pos : 0 < μ := (hconv ⟨0, hn⟩).pos
  have hL_pos : 0 < L := (hsmooth ⟨0, hn⟩).pos
  have hμ_le_L : μ ≤ L := by
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have hF_conv := IsStronglyConvexDiff.fedAvgObj hn hconv
    have hF_smooth := IsLSmoothDiff.fedAvgObj hn hsmooth
    have htan := hF_conv.tangent_le 0 e₀
    have hup := hF_smooth.quad_upper_bound 0 e₀
    have hn1 : ‖(0 : EuclideanSpace ℝ (Fin d)) - e₀‖ ^ 2 = 1 := by
      rw [zero_sub, norm_neg]; simp [e₀]
    rw [hn1] at htan hup
    linarith
  have hρ_pos : 0 < α₀ * μ * μ₁ / 2 := by positivity
  have hρ_lt1 : α₀ * μ * μ₁ / 2 < 1 := by
    have hw : 0 ≤ ω_comp := hp.omega_comp_nonneg
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : (1 : ℝ) ≤ 1 + ω_comp / (n : ℝ) := by linarith [div_nonneg hw hn_nn]
    have h1pos : 0 < 1 + ω_comp / (n : ℝ) := by linarith
    have hden : 0 < 4 * L ^ 2 * μ₂ ^ 2 * (1 + ω_comp / (n : ℝ)) := by positivity
    have hα_mul := (le_div_iff₀ hden).mp hα_ub
    have h2L2 : 2 * L ^ 2 * μ₂ ^ 2 * α₀ ≤ (3 / 2) * μ * μ₁ := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * L ^ 2 * μ₂ ^ 2 * α₀)
      linarith
    have hsq_le : μ ^ 2 * μ₁ ^ 2 ≤ L ^ 2 * μ₂ ^ 2 := by
      have h1' : μ * μ₁ ≤ L * μ₂ := mul_le_mul hμ_le_L hμ₁₂ hμ₁_pos.le hL_pos.le
      nlinarith [mul_pos hμ_pos hμ₁_pos]
    have hα_prod : α₀ * μ * μ₁ ≤ 3 / 4 := by
      have hmul : 2 * (μ ^ 2 * μ₁ ^ 2) * α₀ ≤ (3 / 2) * μ * μ₁ := by
        have := mul_le_mul_of_nonneg_right hsq_le (by positivity : 0 ≤ 2 * α₀)
        linarith
      nlinarith [mul_pos hμ_pos hμ₁_pos]
    linarith
  have hrec := seq_le_of_one_sub_recurrence hρ_lt1.le (fun t ↦
    hp.strConv_lyapunov_step_le hn hd hconv hsmooth hbnd hα_const hα_pos hα_ub
      hγ_const hγ_pos hγ_ub hc_adm w_star hmin h_star hh_star hvar t) k
  have hsum_le := sum_pow_le_inv (sub_nonneg.mpr hρ_lt1.le) (sub_lt_self 1 hρ_pos) k
  have hB_nn : 0 ≤ ((ω_comp + 1) / (2 * (n : ℝ)) + γ₀ * c_lyap) *
      (L * μ₂ ^ 2 * α₀ ^ 2 * avgVarBound σ) := by
    have := hc_adm.1
    have havg := avgVarBound_nonneg σ
    positivity [hp.omega_comp_nonneg]
  have hmul_sum := mul_le_mul_of_nonneg_left hsum_le hB_nn
  have hclean :
      ((ω_comp + 1) / (2 * (n : ℝ)) + γ₀ * c_lyap) *
          (L * μ₂ ^ 2 * α₀ ^ 2 * avgVarBound σ) * (1 - (1 - α₀ * μ * μ₁ / 2))⁻¹ =
        ((ω_comp + 1) / (2 * (n : ℝ)) + γ₀ * c_lyap) *
          (2 * L * μ₂ ^ 2 * α₀ / (μ * μ₁)) * avgVarBound σ := by
    have hsimp : 1 - (1 - α₀ * μ * μ₁ / 2) = α₀ * μ * μ₁ / 2 := by ring
    rw [hsimp]
    field_simp [hα_pos.ne', hμ_pos.ne', hμ₁_pos.ne']
  linarith

end StronglyConvex

/-! ### 2. Strongly Convex Joint Non-Vacuity Witness -/

section StrConvWitness

private abbrev StrConvSpace : Type := (Fin 2 → Bool) × (Fin 2 → Bool)

private def strConvBoolMeas : Measure Bool :=
  ((1 / 2 : ENNReal) • Measure.dirac false) + ((1 / 2 : ENNReal) • Measure.dirac true)

private instance : IsProbabilityMeasure strConvBoolMeas := ⟨by
  simp only [strConvBoolMeas, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, one_div,
    ENNReal.inv_two_add_inv_two]⟩

private def strConvCoin2 : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ strConvBoolMeas)

private instance : IsProbabilityMeasure strConvCoin2 := by dsimp [strConvCoin2]; infer_instance

private def strConvMeas : Measure StrConvSpace := strConvCoin2.prod strConvCoin2

private instance : IsProbabilityMeasure strConvMeas := by dsimp [strConvMeas]; infer_instance

private def strConvE0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
private def strConvCenter (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then strConvE0 else -strConvE0
private def strConvObj (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖w - strConvCenter i‖ ^ 2
private def strConvGrad (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  w - strConvCenter i
private def strConvRad (b : Bool) : EuclideanSpace ℝ (Fin 2) := if b then strConvE0 else -strConvE0
private def strConvScale (b : Bool) : ℝ := if b then 3 / 2 else 1 / 2
private def strConvS0 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0

private def strConvℱ : Filtration ℕ (inferInstance : MeasurableSpace StrConvSpace) where
  seq k := if k = 0 then ⊥ else inferInstance
  mono' j k hjk := by
    by_cases hj : j = 0
    · simp [hj]
    · simp [hj, show k ≠ 0 by omega]
  le' k := by by_cases hk : k = 0 <;> simp [hk]

private def strConv𝒢 : Filtration ℕ (inferInstance : MeasurableSpace StrConvSpace) where
  seq k := if k = 0 then MeasurableSpace.comap Prod.fst inferInstance else inferInstance
  mono' j k hjk := by
    by_cases hj : j = 0
    · by_cases hk : k = 0
      · simp [hj, hk]
      · simp only [hj, ↓reduceIte, hk]; exact measurable_fst.comap_le
    · simp [hj, show k ≠ 0 by omega]
  le' k := by
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]; exact measurable_fst.comap_le
    · simp [hk]

private lemma strConvℱ_zero : strConvℱ 0 = ⊥ := rfl
private lemma strConvℱ_pos {k : ℕ} (hk : k ≠ 0) :
    strConvℱ k = (inferInstance : MeasurableSpace StrConvSpace) := by
  dsimp [strConvℱ]; simp [hk]
private lemma strConv𝒢_zero :
    strConv𝒢 0 = MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace (Fin 2 → Bool)) :=
  rfl
private lemma strConv𝒢_pos {k : ℕ} (hk : k ≠ 0) :
    strConv𝒢 k = (inferInstance : MeasurableSpace StrConvSpace) := by
  dsimp [strConv𝒢]; simp [hk]

private def strConvState :
    ℕ → StrConvSpace →
      EuclideanSpace ℝ (Fin 2) × (Fin 2 → EuclideanSpace ℝ (Fin 2)) ×
        (Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
  | 0, _ => (strConvE0, fun _ ↦ 0, fun _ ↦ 1)
  | k + 1, ω =>
      let st := strConvState k ω
      let g_cur : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
        if k = 0 then fun i ↦ strConvGrad i st.1 + strConvRad (ω.1 i)
        else fun i ↦ strConvGrad i st.1
      let c_cur : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
        if k = 0 then fun i ↦ strConvScale (ω.2 i) • (g_cur i - st.2.1 i)
        else fun i ↦ g_cur i - st.2.1 i
      let B_next : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦
        flecsHessianUpdate (.truncatedLSR1 (1 / 2)) k
          (flecsWorkerHessEst 0 (st.2.2 i) strConvS0) (strConvS0ᵀ * strConvS0) (st.2.2 i)
          strConvS0
      (flecsIterateUpdate (1 / 4 : ℝ) st.1
        (flecsSearchDirection 1 2 .truncInvHessian k
          (flecsServerAvgMat B_next)
          (flecsServerAvgMat (fun i ↦ flecsWorkerHessEst 0 (st.2.2 i) strConvS0))
          (flecsServerAvgMat (fun _ : Fin 2 ↦ strConvS0ᵀ * strConvS0))
          (fedAvgGrad (fun i _ ↦ flecsWorkerGradEst (c_cur i) (st.2.1 i)) 0)),
        fun i ↦ flecsWorkerMemoryUpdate (1 / 2 : ℝ) (st.2.1 i) (c_cur i), B_next)

private def strConvW (k : ℕ) (ω : StrConvSpace) := (strConvState k ω).1
private def strConvH (k : ℕ) (i : Fin 2) (ω : StrConvSpace) := (strConvState k ω).2.1 i
private def strConvB (k : ℕ) (i : Fin 2) (ω : StrConvSpace) := (strConvState k ω).2.2 i
private def strConvG (k : ℕ) (i : Fin 2) (ω : StrConvSpace) : EuclideanSpace ℝ (Fin 2) :=
  if k = 0 then strConvGrad i (strConvW 0 ω) + strConvRad (ω.1 i) else strConvGrad i (strConvW k ω)
private def strConvCGrad (k : ℕ) (i : Fin 2) (ω : StrConvSpace) : EuclideanSpace ℝ (Fin 2) :=
  if k = 0 then strConvScale (ω.2 i) • (strConvG 0 i ω - strConvH 0 i ω)
  else strConvG k i ω - strConvH k i ω

private lemma strConv_memLp_of_finite {α E : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure α} [IsFiniteMeasure μ] (f : α → E) :
    MemLp f 2 μ := by
  have := Fintype.ofFinite α
  have hbdd : ∃ C : ℝ, ∀ x : α, ‖f x‖ ≤ C := by
    by_cases hne : Nonempty α
    · exact ⟨Finset.univ.sup' Finset.univ_nonempty (fun x ↦ ‖f x‖), fun x ↦
        Finset.le_sup' (fun x ↦ ‖f x‖) (Finset.mem_univ x)⟩
    · exact ⟨0, fun x ↦ (hne ⟨x⟩).elim⟩
  rcases hbdd with ⟨C, hC⟩
  exact MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)

private lemma strConv_condExp_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (f : StrConvSpace → E) : strConvMeas[f | inferInstance] = f :=
  condExp_of_stronglyMeasurable le_rfl Measurable.of_discrete.stronglyMeasurable
    Integrable.of_finite

private lemma strConv_int_coin2_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : (Fin 2 → Bool) → E) :
    ∫ y, φ y ∂strConvCoin2 =
      (1 / 4 : ℝ) •
        (φ ![false, false] + φ ![false, true] + φ ![true, false] + φ ![true, true]) := by
  rw [integral_fintype Integrable.of_finite]
  have hmu : ∀ y : Fin 2 → Bool, strConvCoin2.real {y} = 1 / 4 := fun y ↦ by
    simp only [Measure.real, strConvCoin2]
    have hs : ({y} : Set (Fin 2 → Bool)) = Set.univ.pi (fun i ↦ {y i}) := by
      ext z; simp [funext_iff]
    rw [hs, Measure.pi_pi, Fin.prod_univ_two]
    have hb : ∀ b : Bool, strConvBoolMeas {b} = (1 / 2 : ENNReal) := fun b ↦ by
      cases b <;> simp [strConvBoolMeas, add_apply, smul_apply]
    rw [hb, hb, ENNReal.toReal_mul]; norm_num
  rw [Finset.sum_congr rfl fun y _ ↦ by rw [hmu y], ← Finset.smul_sum]
  congr 1
  have h1 : (Finset.univ : Finset (Fin 2 → Bool)) =
      {![false, false], ![false, true], ![true, false], ![true, true]} := by
    ext y; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rw [show y = ![y 0, y 1] from by ext i; fin_cases i <;> rfl]
    cases y 0 <;> cases y 1 <;> simp
  rw [h1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; abel

private lemma strConv_condExp_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (φ : StrConvSpace → E) :
    strConvMeas[φ | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[strConvMeas]
      fun ω ↦ ∫ y, φ (ω.1, y) ∂strConvCoin2 := by
  have hm_le :
      MeasurableSpace.comap (Prod.fst : StrConvSpace → Fin 2 → Bool)
        (inferInstance : MeasurableSpace (Fin 2 → Bool)) ≤
        (inferInstance : MeasurableSpace StrConvSpace) := measurable_fst.comap_le
  have : SigmaFinite (strConvMeas.trim hm_le) := (isFiniteMeasure_trim hm_le).toSigmaFinite
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) ?_ ?_).symm
  · intro s hs _; rcases hs with ⟨A, _, rfl⟩
    have hset : (Prod.fst : StrConvSpace → Fin 2 → Bool) ⁻¹' A = A ×ˢ Set.univ := by
      ext ⟨x, y⟩; simp
    have h1 : ∫ ω in Prod.fst ⁻¹' A, φ ω ∂strConvMeas =
        ∫ x in A, (∫ y, φ (x, y) ∂strConvCoin2) ∂strConvCoin2 := by
      rw [hset, strConvMeas, setIntegral_prod _ Integrable.of_finite.integrableOn]
      simp [Measure.restrict_univ]
    have h2 : ∫ ω in Prod.fst ⁻¹' A, (∫ y, φ (ω.1, y) ∂strConvCoin2) ∂strConvMeas =
        ∫ x in A, (∫ y, φ (x, y) ∂strConvCoin2) ∂strConvCoin2 := by
      rw [hset, strConvMeas, setIntegral_prod _ Integrable.of_finite.integrableOn]
      simp [Measure.restrict_univ, integral_const, probReal_univ]
    rw [h1, h2]
  · have hcomp : (fun ω : StrConvSpace ↦ ∫ y, φ (ω.1, y) ∂strConvCoin2) =
        (fun x : Fin 2 → Bool ↦ ∫ y, φ (x, y) ∂strConvCoin2) ∘ Prod.fst := rfl
    rw [hcomp]
    exact ((Measurable.of_discrete
      (f := fun x : Fin 2 → Bool ↦ ∫ y, φ (x, y) ∂strConvCoin2)).comp
      (comap_measurable Prod.fst)).stronglyMeasurable.aestronglyMeasurable

/-- Joint non-vacuity witness for Theorem 1 (`IsFlecsCgdProcess.strConv_lyapunov_converges`):
all standing and local hypotheses hold simultaneously on a non-degenerate two-worker process
with `ω_comp = 1/4 > 0`, `ω_trunc = 1 < 2 = Ω_trunc`, `μ₁ = 1/2 < 1 = μ₂`, `.truncatedLSR1 (1/2)`,
`.truncInvHessian`, `σ = fun _ ↦ 1`, `α₀ = 1/4`, `γ₀ = 1/2`, `c_lyap = 1`, and strictly positive
initial Lyapunov function `0 < strConvLyapunov ... 0`. -/
theorem exists_nontrivial_strConv_witness :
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
      (α γ : ℕ → ℝ) (ω_comp ω_trunc Ω_trunc μ L μ₁ μ₂ α₀ γ₀ c_lyap : ℝ)
      (w_star : EuclideanSpace ℝ (Fin 2)) (h_star : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (σ : Fin 2 → ℝ),
      0 < ω_comp ∧ 0 < ω_trunc ∧ ω_trunc < Ω_trunc ∧
        0 < μ ∧ μ ≤ L ∧ 0 < μ₁ ∧ μ₁ < μ₂ ∧ 0 < α₀ ∧ 0 < γ₀ ∧ 0 < c_lyap ∧
        0 < avgVarBound σ ∧
        0 < strConvLyapunov P f w h w_star h_star c_lyap L μ₂ α₀ 0 ∧
        (∀ i : Fin 2, IsStronglyConvexDiff μ (f i) (gradF i)) ∧
        (∀ i : Fin 2, IsLSmoothDiff L (f i) (gradF i)) ∧
        FlecsDirectionBounds ω_trunc Ω_trunc .truncInvHessian μ₁ μ₂ ∧
        (∀ k : ℕ, α k = α₀) ∧
        α₀ ≤ 3 * μ * μ₁ / (4 * L ^ 2 * μ₂ ^ 2 * (1 + ω_comp / (2 : ℝ))) ∧
        (∀ k : ℕ, γ k = γ₀) ∧ γ₀ * (ω_comp + 1) ≤ 1 ∧
        IsAdmissibleStrConvWeight 2 ω_comp μ L μ₁ α₀ γ₀ c_lyap ∧
        IsMinOn (fedAvgObj f) Set.univ w_star ∧ (∀ i : Fin 2, h_star i = gradF i w_star) ∧
        @HasBoundedGradVariance Ω_prob (EuclideanSpace ℝ (Fin 2)) mΩ _ 2 P ℋ g gradF w σ ∧
        @IsFlecsCgdProcess Ω_prob mΩ 2 2 1 P ℱ ℋ 𝒢 w h B S g Y c C α γ
          ω_comp ω_trunc Ω_trunc (.truncatedLSR1 (1 / 2)) .truncInvHessian gradF := by
  have hobj_grad : ∀ i : Fin 2, ∀ x : EuclideanSpace ℝ (Fin 2),
      HasGradientAt (strConvObj i) (strConvGrad i x) x := by
    intro i x; rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w - strConvCenter i)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (strConvCenter i) x)).congr_fderiv
        (by ext v; simp)
    refine ((h1.norm_sq).const_smul (1 / 2 : ℝ)).congr_fderiv ?_; ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, innerSL_apply_apply ℝ, InnerProductSpace.toDual_apply_apply, strConvGrad]; ring
  have hquad : ∀ i : Fin 2, ∀ x y : EuclideanSpace ℝ (Fin 2),
      strConvObj i y = strConvObj i x + ⟪strConvGrad i x, y - x⟫_ℝ + (1 / 2 : ℝ) * ‖x - y‖ ^ 2 :=
    fun i x y ↦ by
      simp only [strConvObj, strConvGrad]
      have hnorm := norm_add_sq_real (x - strConvCenter i) (y - x)
      rw [show (x - strConvCenter i) + (y - x) = y - strConvCenter i by abel,
        norm_sub_rev y x] at hnorm
      linarith
  have hconv : ∀ i : Fin 2, IsStronglyConvexDiff 1 (strConvObj i) (strConvGrad i) := fun i ↦
    ⟨zero_lt_one, hobj_grad i, fun x y ↦ by linarith [hquad i x y]⟩
  have hsmooth : ∀ i : Fin 2, IsLSmoothDiff 1 (strConvObj i) (strConvGrad i) := fun i ↦
    ⟨zero_lt_one, hobj_grad i, fun x y ↦ by linarith [hquad i x y]⟩
  have hmin : IsMinOn (fedAvgObj strConvObj) Set.univ (0 : EuclideanSpace ℝ (Fin 2)) := by
    intro w _; change fedAvgObj strConvObj 0 ≤ fedAvgObj strConvObj w
    have havg : ∀ u : EuclideanSpace ℝ (Fin 2),
        fedAvgObj strConvObj u = (1 / 2 : ℝ) * (‖u‖ ^ 2 + 1) := fun u ↦ by
      simp only [fedAvgObj, Fin.sum_univ_two, strConvObj, strConvCenter, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, sub_neg_eq_add]
      have hpar := parallelogram_law_with_norm ℝ u strConvE0
      have he : ‖strConvE0‖ = 1 := by simp [strConvE0, PiLp.norm_single]
      rw [he] at hpar; norm_num; linarith
    rw [havg w, havg 0]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]; nlinarith [sq_nonneg ‖w‖]
  have hbnd : FlecsDirectionBounds 1 2 .truncInvHessian (1 / 2) 1 := by
    rw [flecsDirectionBounds_def]; norm_num
  have hc_adm : IsAdmissibleStrConvWeight 2 (1 / 4) 1 1 (1 / 2) (1 / 4) (1 / 2) 1 := by
    rw [isAdmissibleStrConvWeight_def]; norm_num
  have hvar : HasBoundedGradVariance strConvMeas strConvℱ strConvG strConvGrad strConvW
      (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    intro k i; by_cases hk : k = 0
    · subst hk
      have hbot : strConvMeas[fun ω ↦ ‖strConvG 0 i ω - strConvGrad i (strConvW 0 ω)‖ ^ 2 |
          strConvℱ 0] =ᵐ[strConvMeas] fun _ ↦ (1 : ℝ) := by
        rw [strConvℱ_zero, condExp_bot]
        refine Filter.Eventually.of_forall fun _ ↦ ?_
        have h1 : ∀ ω : StrConvSpace, ‖strConvG 0 i ω - strConvGrad i (strConvW 0 ω)‖ ^ 2 = 1 :=
          fun ω ↦ by
            simp only [strConvG, ↓reduceIte, add_sub_cancel_left, strConvRad]
            cases ω.1 i <;> simp [strConvE0, PiLp.norm_single]
        simp [h1]
      filter_upwards [hbot] with ω hω; norm_num [hω]
    · rw [strConvℱ_pos hk, strConv_condExp_self]
      refine Filter.Eventually.of_forall fun ω ↦ by simp [strConvG, hk]
  have hproc : IsFlecsCgdProcess strConvMeas strConvℱ strConvℱ strConv𝒢 strConvW strConvH strConvB
      (fun _ _ ↦ strConvS0) strConvG (fun _ _ _ ↦ strConvS0) strConvCGrad (fun _ _ _ ↦ 0)
      (fun _ ↦ (1 / 4 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) (1 / 4) 1 2
      (.truncatedLSR1 (1 / 2)) .truncInvHessian strConvGrad := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k; by_cases hk : k = 0
      · simp only [strConvℱ, strConv𝒢, hk, ↓reduceIte, Nat.succ_ne_zero]
        exact ⟨le_rfl, bot_le, measurable_fst.comap_le⟩
      · simp [strConvℱ, strConv𝒢, hk]
    · intro k; refine ⟨?_, strConv_memLp_of_finite _⟩
      by_cases hk : k = 0
      · subst hk; exact stronglyMeasurable_const
      · rw [strConvℱ_pos hk]; exact Measurable.of_discrete.stronglyMeasurable
    · intro k i; refine ⟨?_, strConv_memLp_of_finite _⟩
      by_cases hk : k = 0
      · subst hk; exact stronglyMeasurable_const
      · rw [strConvℱ_pos hk]; exact Measurable.of_discrete.stronglyMeasurable
    · intro k i; by_cases hk : k = 0
      · subst hk; exact stronglyMeasurable_const
      · rw [strConvℱ_pos hk]; exact StronglyMeasurable.of_discrete
    · intro k; exact stronglyMeasurable_const
    · intro k i; exact ⟨stronglyMeasurable_const, stronglyMeasurable_const⟩
    · intro k; by_cases hk : k = 0
      · subst hk
        have hc : flecsProcPrecond 1 2 .truncInvHessian strConvB (fun _ _ ↦ strConvS0)
            (fun _ _ _ ↦ strConvS0) (fun _ _ _ ↦ 0) 0 =
            fun _ ↦ flecsProcPrecond 1 2 .truncInvHessian strConvB (fun _ _ ↦ strConvS0)
              (fun _ _ _ ↦ strConvS0) (fun _ _ _ ↦ 0) 0 (fun _ ↦ false, fun _ ↦ false) := by
          ext ω i j; rfl
        rw [hc]; exact stronglyMeasurable_const
      · rw [strConvℱ_pos hk]; exact StronglyMeasurable.of_discrete
    · intro k i; refine ⟨?_, strConv_memLp_of_finite _⟩
      by_cases hk : k = 0
      · subst hk; rw [strConv𝒢_zero]
        have hcomp : strConvG 0 i =
            (fun x : Fin 2 → Bool ↦ strConvGrad i strConvE0 + strConvRad (x i)) ∘ Prod.fst := rfl
        rw [hcomp]
        exact ((Measurable.of_discrete
          (f := fun x : Fin 2 → Bool ↦ strConvGrad i strConvE0 + strConvRad (x i))).comp
          (comap_measurable Prod.fst)).stronglyMeasurable
      · rw [strConv𝒢_pos hk]; exact Measurable.of_discrete.stronglyMeasurable
    · intro k i; refine ⟨?_, strConv_memLp_of_finite _⟩
      rw [strConvℱ_pos (Nat.succ_ne_zero k)]; exact Measurable.of_discrete.stronglyMeasurable
    · intro k i ω; by_cases hk : k = 0 <;>
        simp [strConvH, strConvCGrad, strConvG, strConvW, strConvState, hk]
    · intro k i ω; rfl
    · intro k ω; by_cases hk : k = 0 <;>
        simp only [strConvW, strConvH, strConvB, strConvCGrad, strConvG, strConvState, hk,
          ↓reduceIte, flecsProcGtildeAvg_def, flecsProcYtilde_def, flecsProcM_def]
    · intro k i; by_cases hk : k = 0
      · subst hk; rw [strConvℱ_zero, condExp_bot]
        refine Filter.Eventually.of_forall fun ω ↦ ?_
        have hEq : ∫ ω', strConvG 0 i ω' ∂strConvMeas = strConvGrad i strConvE0 := by
          simp only [strConvG, ↓reduceIte, strConvW, strConvState, strConvMeas]
          rw [integral_prod _ Integrable.of_finite]
          simp only [integral_const, probReal_univ, one_smul]
          rw [strConv_int_coin2_eq]
          ext j; fin_cases i <;> fin_cases j <;>
            simp [strConvRad, strConvGrad, strConvCenter, strConvE0]; norm_num
        simpa [strConvW, strConvState, probReal_univ] using hEq
      · rw [strConvℱ_pos hk, strConv_condExp_self]
        refine Filter.Eventually.of_forall fun ω ↦ by simp [strConvG, hk]
    · intro k i j hij; by_cases hk : k = 0
      · subst hk; rw [strConvℱ_zero, condExp_bot]
        refine Filter.Eventually.of_forall fun ω ↦ ?_
        have hEq : ∫ ω', ⟪strConvG 0 i ω' - strConvGrad i (strConvW 0 ω'),
            strConvG 0 j ω' - strConvGrad j (strConvW 0 ω')⟫_ℝ ∂strConvMeas = 0 := by
          simp only [strConvG, ↓reduceIte, add_sub_cancel_left, strConvMeas]
          rw [integral_prod _ Integrable.of_finite]
          simp only [integral_const, probReal_univ, one_smul]
          rw [strConv_int_coin2_eq]
          fin_cases i <;> fin_cases j <;> simp_all [strConvRad]
        simpa [probReal_univ] using hEq
      · rw [strConvℱ_pos hk, strConv_condExp_self]
        refine Filter.Eventually.of_forall fun ω ↦ by simp [strConvG, hk]
    · norm_num
    · intro k i; by_cases hk : k = 0
      · subst hk; rw [strConv𝒢_zero]
        filter_upwards [strConv_condExp_fst (strConvCGrad 0 i)] with ω hω
        rw [hω, strConv_int_coin2_eq]
        ext j; cases h0 : ω.1 0 <;> cases h1 : ω.1 1 <;> fin_cases i <;> fin_cases j <;>
          simp [strConvCGrad, strConvScale, strConvG, strConvH, strConvW, strConvState,
            strConvGrad, strConvCenter, strConvE0, strConvRad, h0, h1] <;> norm_num
      · rw [strConv𝒢_pos hk, strConv_condExp_self]
        refine Filter.Eventually.of_forall fun ω ↦ by simp [strConvCGrad, hk]
    · intro k i; by_cases hk : k = 0
      · subst hk; rw [strConv𝒢_zero]
        filter_upwards [strConv_condExp_fst
          (fun ω ↦ ‖strConvCGrad 0 i ω - (strConvG 0 i ω - strConvH 0 i ω)‖ ^ 2)] with ω hω
        rw [hω, strConv_int_coin2_eq]
        have hsc : ∀ (b : Bool) (u : EuclideanSpace ℝ (Fin 2)),
            ‖strConvScale b • u - u‖ ^ 2 = (1 / 4 : ℝ) * ‖u‖ ^ 2 := fun b u ↦ by
          rw [show strConvScale b • u - u = (strConvScale b - 1) • u by rw [sub_smul, one_smul],
            norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          cases b <;> simp only [strConvScale, Bool.false_eq_true, ↓reduceIte] <;> ring
        simp only [strConvCGrad, ↓reduceIte, hsc, strConvG, strConvH, strConvW, strConvState,
          smul_eq_mul]
        ring_nf; exact le_rfl
      · rw [strConv𝒢_pos hk, strConv_condExp_self]
        refine Filter.Eventually.of_forall fun ω ↦ by
          simp only [strConvCGrad, hk, ↓reduceIte, sub_self, norm_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
    · intro k i j hij; by_cases hk : k = 0
      · subst hk; rw [strConv𝒢_zero]
        filter_upwards [strConv_condExp_fst (fun ω ↦
          ⟪strConvCGrad 0 i ω - (strConvG 0 i ω - strConvH 0 i ω),
            strConvCGrad 0 j ω - (strConvG 0 j ω - strConvH 0 j ω)⟫_ℝ)] with ω hω
        rw [hω, strConv_int_coin2_eq]; simp only [strConvCGrad, ↓reduceIte]
        have hinner : ∀ (b₁ b₂ : Bool) (u v : EuclideanSpace ℝ (Fin 2)),
            ⟪strConvScale b₁ • u - u, strConvScale b₂ • v - v⟫_ℝ =
              (strConvScale b₁ - 1) * (strConvScale b₂ - 1) * ⟪u, v⟫_ℝ := fun b₁ b₂ u v ↦ by
          rw [show strConvScale b₁ • u - u = (strConvScale b₁ - 1) • u by rw [sub_smul, one_smul],
              show strConvScale b₂ • v - v = (strConvScale b₂ - 1) • v by rw [sub_smul, one_smul],
              real_inner_smul_left, real_inner_smul_right]; ring
        simp only [hinner]
        fin_cases i <;> fin_cases j <;>
          simp_all [strConvScale, strConvG, strConvH, strConvW, strConvState] <;> ring
      · rw [strConv𝒢_pos hk, strConv_condExp_self]
        refine Filter.Eventually.of_forall fun ω ↦ by simp [strConvCGrad, hk]
  have hlyap0 :
      0 < strConvLyapunov strConvMeas strConvObj strConvW strConvH 0 (fun i ↦ strConvGrad i 0)
        1 1 1 (1 / 4) 0 := by
    have h1 : ∀ ω : StrConvSpace, fedAvgObj strConvObj (strConvW 0 ω) - fedAvgObj strConvObj 0 =
        1 / 2 := fun ω ↦ by
      simp only [fedAvgObj, Fin.sum_univ_two, strConvObj, strConvW, strConvState, strConvCenter,
        ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, sub_self, norm_zero, zero_sub, norm_neg,
        sub_neg_eq_add]
      have he : ‖strConvE0‖ = 1 := by simp [strConvE0, PiLp.norm_single]
      have h2e : ‖strConvE0 + strConvE0‖ = 2 := by
        rw [show strConvE0 + strConvE0 = (2 : ℝ) • strConvE0 by rw [two_smul], norm_smul, he]
        norm_num
      rw [he, h2e]; norm_num
    have h2 : ∀ i : Fin 2, ∀ ω : StrConvSpace, ‖strConvH 0 i ω - strConvGrad i 0‖ ^ 2 = 1 :=
      fun i ω ↦ by
        simp only [strConvH, strConvState, strConvGrad, zero_sub, neg_neg, strConvCenter]
        fin_cases i <;> simp [strConvE0, PiLp.norm_single]
    simp only [strConvLyapunov, h1, h2, integral_const, probReal_univ, smul_eq_mul, mul_one,
      Fin.sum_univ_two]
    norm_num
  have hvar_avg : 0 < avgVarBound (fun _ : Fin 2 ↦ (1 : ℝ)) := by rw [avgVarBound_def]; norm_num
  refine ⟨StrConvSpace, inferInstance, strConvMeas, inferInstance,
    strConvℱ, strConvℱ, strConv𝒢, strConvObj, strConvGrad, strConvW, strConvH, strConvB,
    fun _ _ ↦ strConvS0, strConvG, fun _ _ _ ↦ strConvS0, strConvCGrad, fun _ _ _ ↦ 0,
    fun _ ↦ 1 / 4, fun _ ↦ 1 / 2, 1 / 4, 1, 2, 1, 1, 1 / 2, 1, 1 / 4, 1 / 2, 1,
    0, fun i ↦ strConvGrad i 0, fun _ ↦ 1,
    by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hvar_avg, hlyap0,
    hconv, hsmooth, hbnd, fun _ ↦ rfl, by norm_num, fun _ ↦ rfl, by norm_num,
    hc_adm, hmin, fun _ ↦ rfl, hvar, hproc⟩

end StrConvWitness

/-! ### 3. Strongly Convex Compiled-Source Discrepancy Counterexamples -/

section ErrataStronglyConvex

/-- Counterexample showing that the paper's strongly convex step-size upper bound
$\alpha = \frac{5\mu \mu_1}{2 L^2 \mu_2^2(1 + \omega/n)}$ (`main.tex`, lines 291, 662, 702)
is too large for the line-698 reduction under valid Definition 3 (`0 < ω`) and Lemma 9
(`0 < μ₁ ≤ μ₂`) parameters: at $\mu = L = \mu_1 = \mu_2 = \omega = 1$, $n = 2$,
$\alpha = \frac{5}{3}$ gives $2\alpha\mu\mu_1 - 2 L^2 \mu_2^2 \alpha^2(1 + \omega/n) = -5 <
\frac{5}{6} = \frac{\alpha\mu\mu_1}{2}$. -/
theorem erratum_strConv_alpha_bound_counterexample :
    let μ : ℝ := 1
    let L : ℝ := 1
    let μ₁ : ℝ := 1
    let μ₂ : ℝ := 1
    let ω : ℝ := 1
    let n : ℕ := 2
    let α : ℝ := 5 * μ * μ₁ / (2 * L ^ 2 * μ₂ ^ 2 * (1 + ω / (n : ℝ)))
    0 < ω ∧ 0 < n ∧ 0 < μ₁ ∧ μ₁ ≤ μ₂ ∧ 0 < α ∧
      2 * α * μ * μ₁ - 2 * L ^ 2 * μ₂ ^ 2 * α ^ 2 * (1 + ω / (n : ℝ)) < α * μ * μ₁ / 2 := by
  norm_num

/-- Counterexample showing that at $k = 0$ with $\sigma^2 = 0$ and $\Psi_0 > 0$, the Theorem 1
display (`main.tex`, lines 296, 666) with exponent $k + 1$ on $\Psi_0$ fails:
$\Psi_0 > (1 - \frac{\alpha \mu \mu_1}{2})^{0 + 1} \Psi_0 + 0$, whereas exponent $k$ gives
equality at $k = 0$. -/
theorem erratum_strConv_exponent_counterexample :
    let μ : ℝ := 1
    let μ₁ : ℝ := 1
    let α : ℝ := 1 / 2
    let Ψ₀ : ℝ := 1
    0 < α ∧ 0 < μ ∧ 0 < μ₁ ∧ 0 < Ψ₀ ∧
      (1 - α * μ * μ₁ / 2) ^ (0 + 1) * Ψ₀ < Ψ₀ := by
  norm_num

/-- Counterexample showing that the numerator $1 - \frac{\alpha\mu\mu_1}{2} - \frac{\omega}{n}$
in the paper's definition of $c$ (`main.tex`, lines 294, 664) can fail to be positive under all
parameter assumptions of Theorem 1: for $\mu = L = \mu_1 = \mu_2 = 1$, $\omega = 2$, $n = 2$,
$\gamma = \frac{1}{3}$, $\alpha = \frac{1}{4}$, one has $\frac{\omega}{n} = 1$, so the paper's
formula gives $c \le -\frac{1}{8} < 0$. -/
theorem erratum_strConv_c_def_positive_counterexample :
    let μ : ℝ := 1
    let L : ℝ := 1
    let μ₁ : ℝ := 1
    let μ₂ : ℝ := 1
    let ω : ℝ := 2
    let n : ℕ := 2
    let γ : ℝ := 1 / 3
    let α : ℝ := 1 / 4
    let c_paper : ℝ := min ((1 - α * μ * μ₁ / 2 - ω / (n : ℝ)) / (1 - γ)) (μ / (2 * γ * L))
    0 < α ∧ α ≤ 3 * μ * μ₁ / (4 * L ^ 2 * μ₂ ^ 2 * (1 + ω / (n : ℝ))) ∧
      0 < γ ∧ γ ≤ 1 / (ω + 1) ∧ c_paper ≤ 0 := by
  norm_num

/-- Counterexample showing that even when the paper's $c_{\mathrm{paper}}$ (`main.tex`, lines 294,
664) is strictly positive, it can violate the line-743 contraction inequality
$(1 - \gamma) c_{\mathrm{paper}} + \frac{\omega}{n} \le (1 - \frac{\alpha \mu \mu_1}{2})
c_{\mathrm{paper}}$: take $\mu = L = \mu_1 = \mu_2 = 1$, $\omega = 1$, $n = 2$,
$\gamma = \frac{1}{3}$, $\alpha = \frac{1}{4}$, giving $c_{\mathrm{paper}} = \frac{9}{16} > 0$
while $(1 - \frac{\alpha\mu\mu_1}{2}) c_{\mathrm{paper}} = \frac{63}{128} < \frac{112}{128}
= (1 - \gamma) c_{\mathrm{paper}} + \frac{\omega}{n}$. -/
theorem erratum_strConv_c_def_contraction_counterexample :
    let μ : ℝ := 1
    let L : ℝ := 1
    let μ₁ : ℝ := 1
    let μ₂ : ℝ := 1
    let ω : ℝ := 1
    let n : ℕ := 2
    let γ : ℝ := 1 / 3
    let α : ℝ := 1 / 4
    let c_paper : ℝ := min ((1 - α * μ * μ₁ / 2 - ω / (n : ℝ)) / (1 - γ)) (μ / (2 * γ * L))
    0 < α ∧ α ≤ 3 * μ * μ₁ / (4 * L ^ 2 * μ₂ ^ 2 * (1 + ω / (n : ℝ))) ∧
      0 < γ ∧ γ ≤ 1 / (ω + 1) ∧ 0 < c_paper ∧
      (1 - α * μ * μ₁ / 2) * c_paper < (1 - γ) * c_paper + ω / (n : ℝ) := by
  norm_num

end ErrataStronglyConvex

end Papers.arxiv_2210_09626

end
