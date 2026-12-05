module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonghoon Lee, Doga Murat Kurkcuoglu,
   Gabriel Nathan Perdue, "Some aspects of noise in binary classification with quantum
   circuits", arXiv:2211.06492, https://arxiv.org/abs/2211.06492. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2211_06492.QubitNoise

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coherent Rotation and Depolarizing Noise Bounds (`arXiv:2211.06492`, Lemma 1 & Theorem 2)

This module formalizes Lemma 1 and Theorem 2
of Lee, Kurkcuoglu, and Perdue (`arXiv:2211.06492`, Section 2.2, Appendix B, and Appendix D.1),
together with the sign-preservation and zero-mean-shift corollaries and compiling counterexamples
documenting two source-statement discrepancies:

1. In Lemma 1(b), the paper claims $m^{01}(x) = m^{02}(x)$ in general; in fact $m^{01}(x)$ carries
   the $-\sin\mu \cdot e^{-\tau^2/2} \mathrm{Im}\langle\Psi_1, \Psi_2\rangle$ cross term
   while $m^{02}(x)$ carries $+\sin\mu \cdot e^{-\tau^2/2} \mathrm{Re}\langle\Psi_1,
   \Psi_2\rangle$, which can differ (witnessed by `lem_m_theta_j_part_b_eq_counterexample`). Both
   $m^{01}(x)$ and $m^{02}(x)$ nevertheless satisfy the exact same deviation bound
   $|m^{0l}(x) - \cos\mu \cdot e^{-\tau^2/2} m(x)| \le \frac{1}{2}|\sin\mu| e^{-\tau^2/2}$,
   which suffices for Theorem 2.
2. In Theorem 2, the interval inclusion $\tilde{m}(x) \in \eta \cdot [m(x) - \delta, m(x) + \delta]$
   with $\delta = 2q|\sin\mu| e^{-\tau^2/2} / \eta$ requires $\eta > 0$ (when $\eta < 0$ and
   $q \sin\mu \ne 0$, $\delta < 0$ renders $[m(x) - \delta, m(x) + \delta]$ empty, witnessed by
   `thm_W_noise_neg_eta_counterexample`). We prove both the exact interval theorem under $\eta > 0$
   and the unconditional additive bound $|\tilde{m}(x) - \eta m(x)| \le 2q|\sin\mu| e^{-\tau^2/2}$
   for all valid noise parameters $p, q \in [0, 1/3]$.

## Main results

* `Papers.arxiv_2211_06492.integral_cos_add_gaussianReal`,
  `Papers.arxiv_2211_06492.integral_sin_add_gaussianReal`: Gaussian trigonometric expectations
  $\mathbb{E}[\cos(\mu + \varepsilon)] = \cos\mu \cdot e^{-v/2}$ and
  $\mathbb{E}[\sin(\mu + \varepsilon)] = \sin\mu \cdot e^{-v/2}$.
* `Papers.arxiv_2211_06492.condCenteredMeas`: conditional centered readout $m^{jl}(x)$.
* `Papers.arxiv_2211_06492.lem_m_theta_j_part_a`,
  `Papers.arxiv_2211_06492.lem_m_theta_j_part_b_zero`,
  `Papers.arxiv_2211_06492.lem_m_theta_j_part_b_three`,
  `Papers.arxiv_2211_06492.lem_m_theta_j_part_b_one_bound`,
  `Papers.arxiv_2211_06492.lem_m_theta_j_part_b_two_bound`: Lemma 1.
* `Papers.arxiv_2211_06492.lem_m_theta_j_part_b_eq_counterexample`: counterexample to
  $m^{01}(x) = m^{02}(x)$.
* `Papers.arxiv_2211_06492.noiseScale`, `Papers.arxiv_2211_06492.noiseMargin`,
  `Papers.arxiv_2211_06492.thm_W_noise_additive`, `Papers.arxiv_2211_06492.thm_W_noise`:
  Theorem 2.
* `Papers.arxiv_2211_06492.thm_W_noise_neg_eta_counterexample`: counterexample to the interval
  inclusion when $\eta < 0$.
* `Papers.arxiv_2211_06492.thm_W_noise_sign_preserved`,
  `Papers.arxiv_2211_06492.thm_W_noise_mu_zero`: sign preservation and $\mu = 0$ shrinkage
  corollaries.
-/

public section

namespace Papers.arxiv_2211_06492

open scoped NNReal Real Matrix Pointwise

section GaussianTrig

private theorem integral_cexp_I_mul_gaussianReal (v : ℝ≥0) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) ∂ProbabilityTheory.gaussianReal 0 v =
      (Real.exp (-(v : ℝ) / 2) : ℂ) := by
  by_cases hv : v = 0
  · subst hv
    simp [ProbabilityTheory.gaussianReal_zero_var]
  · rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv]
    have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    let c : ℝ := (√(2 * Real.pi * (v : ℝ)))⁻¹
    let b : ℂ := ((2 * (v : ℝ) : ℝ) : ℂ)⁻¹
    have hb_re : 0 < b.re := by
      have h2v : (0 : ℝ) < 2 * (v : ℝ) := by positivity
      have hb_eq : b = (((2 * (v : ℝ))⁻¹ : ℝ) : ℂ) := by
        simp [b]
      rw [hb_eq, Complex.ofReal_re]
      positivity
    have hfun :
        (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 v x • Complex.exp (Complex.I * (x : ℂ))) =
        fun x : ℝ ↦
          (c : ℂ) * (Complex.exp (Complex.I * (1 : ℂ) * (x : ℂ)) *
            Complex.exp (-b * (x : ℂ) ^ 2)) := by
      funext x
      have hexp_arg : ((-x ^ 2 / (2 * (v : ℝ)) : ℝ) : ℂ) = -b * (x : ℂ) ^ 2 := by
        simp only [b]
        push_cast
        ring
      simp only [ProbabilityTheory.gaussianPDFReal, sub_zero, Complex.real_smul,
        Complex.ofReal_mul, Complex.ofReal_exp, mul_one]
      rw [hexp_arg]
      dsimp only [c]
      ring
    rw [hfun, MeasureTheory.integral_const_mul, fourierIntegral_gaussian hb_re (1 : ℂ)]
    have hpi : (Real.pi : ℂ) / b = ((2 * Real.pi * (v : ℝ) : ℝ) : ℂ) := by
      simp only [b, div_inv_eq_mul]
      push_cast
      ring
    have hcpow : ((2 * Real.pi * (v : ℝ) : ℝ) : ℂ) ^ ((1 : ℂ) / 2) =
        ((√(2 * Real.pi * (v : ℝ)) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow]
      have hnn : (0 : ℝ) ≤ 2 * Real.pi * (v : ℝ) := by positivity
      have hhalf : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hhalf, ← Complex.ofReal_cpow hnn]
    have hexp_arg : -(1 : ℂ) ^ 2 / (4 * b) = ((-(v : ℝ) / 2 : ℝ) : ℂ) := by
      have hv_ne : (v : ℂ) ≠ 0 := by exact_mod_cast hv_pos.ne'
      simp only [b]
      push_cast
      field_simp [hv_ne]
      ring
    have hsqrt_ne : (√(2 * Real.pi * (v : ℝ)) : ℝ) ≠ 0 := by positivity
    rw [hpi, hcpow, hexp_arg, ← Complex.ofReal_exp]
    simp only [c, Complex.ofReal_inv]
    have hsqrt_neC : ((√(2 * Real.pi * (v : ℝ)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hsqrt_ne
    field_simp [hsqrt_neC]

private theorem integrable_cexp_I_mul_gaussianReal (v : ℝ≥0) :
    MeasureTheory.Integrable
      (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ))) (ProbabilityTheory.gaussianReal 0 v) := by
  refine MeasureTheory.Integrable.of_bound ?_ 1 ?_
  · exact (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem integral_cos_gaussianReal (v : ℝ≥0) :
    ∫ x : ℝ, Real.cos x ∂ProbabilityTheory.gaussianReal 0 v = Real.exp (-(v : ℝ) / 2) := by
  have h1 := integral_re (integrable_cexp_I_mul_gaussianReal v)
  simp only [RCLike.re_to_complex] at h1
  have h2 : (fun x : ℝ ↦ (Complex.exp (Complex.I * (x : ℂ))).re) = Real.cos := by
    funext x
    rw [mul_comm, Complex.exp_mul_I, Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re,
      Complex.mul_re, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  rw [h2, integral_cexp_I_mul_gaussianReal, Complex.ofReal_re] at h1
  exact h1

private theorem integral_sin_gaussianReal (v : ℝ≥0) :
    ∫ x : ℝ, Real.sin x ∂ProbabilityTheory.gaussianReal 0 v = 0 := by
  have h1 := integral_im (integrable_cexp_I_mul_gaussianReal v)
  simp only [RCLike.im_to_complex] at h1
  have h2 : (fun x : ℝ ↦ (Complex.exp (Complex.I * (x : ℂ))).im) = Real.sin := by
    funext x
    rw [mul_comm, Complex.exp_mul_I, Complex.add_im, ← Complex.ofReal_cos, Complex.ofReal_im,
      Complex.mul_im, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  rw [h2, integral_cexp_I_mul_gaussianReal, Complex.ofReal_im] at h1
  exact h1

/-- Expectation of $\cos(\mu + \varepsilon)$ for $\varepsilon \sim \mathcal{N}(0, v)$:
$\mathbb{E}[\cos(\mu + \varepsilon)] = \cos\mu \cdot e^{-v/2}$. -/
theorem integral_cos_add_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ x : ℝ, Real.cos (μ + x) ∂ProbabilityTheory.gaussianReal 0 v =
      Real.cos μ * Real.exp (-(v : ℝ) / 2) := by
  have hcos_int : MeasureTheory.Integrable Real.cos (ProbabilityTheory.gaussianReal 0 v) :=
    MeasureTheory.Integrable.of_bound Real.continuous_cos.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by simpa using Real.abs_cos_le_one x)
  have hsin_int : MeasureTheory.Integrable Real.sin (ProbabilityTheory.gaussianReal 0 v) :=
    MeasureTheory.Integrable.of_bound Real.continuous_sin.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by simpa using Real.abs_sin_le_one x)
  have hadd : (fun x : ℝ ↦ Real.cos (μ + x)) =
      fun x : ℝ ↦ Real.cos μ * Real.cos x - Real.sin μ * Real.sin x := by
    funext x
    exact Real.cos_add μ x
  rw [hadd, MeasureTheory.integral_sub (hcos_int.const_mul _) (hsin_int.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_cos_gaussianReal, integral_sin_gaussianReal]
  ring

/-- Expectation of $\sin(\mu + \varepsilon)$ for $\varepsilon \sim \mathcal{N}(0, v)$:
$\mathbb{E}[\sin(\mu + \varepsilon)] = \sin\mu \cdot e^{-v/2}$. -/
theorem integral_sin_add_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ x : ℝ, Real.sin (μ + x) ∂ProbabilityTheory.gaussianReal 0 v =
      Real.sin μ * Real.exp (-(v : ℝ) / 2) := by
  have hcos_int : MeasureTheory.Integrable Real.cos (ProbabilityTheory.gaussianReal 0 v) :=
    MeasureTheory.Integrable.of_bound Real.continuous_cos.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by simpa using Real.abs_cos_le_one x)
  have hsin_int : MeasureTheory.Integrable Real.sin (ProbabilityTheory.gaussianReal 0 v) :=
    MeasureTheory.Integrable.of_bound Real.continuous_sin.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by simpa using Real.abs_sin_le_one x)
  have hadd : (fun x : ℝ ↦ Real.sin (μ + x)) =
      fun x : ℝ ↦ Real.sin μ * Real.cos x + Real.cos μ * Real.sin x := by
    funext x
    exact Real.sin_add μ x
  rw [hadd, MeasureTheory.integral_add (hcos_int.const_mul _) (hsin_int.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_cos_gaussianReal, integral_sin_gaussianReal]
  ring

end GaussianTrig

section Lemma1

/-- Deterministic Pauli-twirling identity for centered measurements: for any unitary $2 \times 2$
gate `A` acting on the first qubit and any unit `(n + 1)`-qubit state `ψ`,
$\sum_{j=0}^3 \mathbb{P}_{(A \otimes I)(\sigma_j \otimes I)\psi}\{m^1 = 1\} = 2$. -/
theorem sum_measProb_pauli_eq_two {n : ℕ} {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    {ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))} (hψ : ‖ψ‖ = 1) :
    ∑ j : Fin 4,
        measProb (applyMat (firstQubitOnly A * firstQubitOnly (pauliMat j)) ψ) = 2 := by
  have hterm : ∀ j : Fin 4,
      measProb (applyMat (firstQubitOnly A * firstQubitOnly (pauliMat j)) ψ) =
        (inner ℂ ψ
          (applyMat (firstQubitOnly (pauliMat j * (Aᴴ * projOne * A) * pauliMat j)) ψ)).re := by
    intro j
    rw [measProb_applyMat_eq_inner, Matrix.conjTranspose_mul, firstQubitOnly_conjTranspose,
      firstQubitOnly_conjTranspose, pauliMat_isHermitian j, measOp_eq_firstQubitOnly]
    simp only [← firstQubitOnly_mul, Matrix.mul_assoc]
  simp_rw [hterm, ← Complex.re_sum]
  have hsum_op :
      ∑ j : Fin 4,
          applyMat (firstQubitOnly (pauliMat j * (Aᴴ * projOne * A) * pauliMat j)) ψ =
        (2 : ℂ) • ψ := by
    have htr : (Aᴴ * projOne * A).trace = 1 := by
      have hAA : A * Aᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hA
      rw [Matrix.trace_mul_cycle, hAA, Matrix.one_mul]
      simp [Matrix.trace]
    have hmat :
        ∑ j : Fin 4, firstQubitOnly (n := n) (pauliMat j * (Aᴴ * projOne * A) * pauliMat j) =
          (2 : ℂ) • (1 : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ) := by
      ext i k
      obtain ⟨i', rfl⟩ := (firstQubitEquiv n).surjective i
      obtain ⟨k', rfl⟩ := (firstQubitEquiv n).surjective k
      simp only [Matrix.sum_apply, firstQubitOnly_eq_firstQubitKronecker,
        firstQubitKronecker_apply_equiv, Matrix.smul_apply, smul_eq_mul]
      rw [← Finset.sum_mul]
      have htwirl := congr_fun (congr_fun (sum_pauliMat_conj (Aᴴ * projOne * A)) i'.1) k'.1
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, htr, mul_one] at htwirl
      rw [htwirl, mul_assoc]
      have hone : (1 : Matrix (Fin 2) (Fin 2) ℂ) i'.1 k'.1 *
          (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i'.2 k'.2 =
          (1 : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ)
            (firstQubitEquiv n i') (firstQubitEquiv n k') := by
        have h := (firstQubitKronecker_apply_equiv (n := n) (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i' k').symm
        rw [firstQubitKronecker_one] at h
        exact h
      rw [hone]
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [applyMat_apply, Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have hinner_eq : ∀ k : Fin (2 ^ (n + 1)),
        ∑ j : Fin 4,
            firstQubitOnly (n := n) (pauliMat j * (Aᴴ * projOne * A) * pauliMat j) i k *
              ψ.ofLp k =
          ((2 : ℂ) • (1 : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ)) i k * ψ.ofLp k := by
      intro k
      rw [← Finset.sum_mul]
      have hij := congr_fun (congr_fun hmat i) k
      simp only [Matrix.sum_apply] at hij
      rw [hij]
    simp_rw [hinner_eq]
    simp [Matrix.one_apply]
  rw [← inner_sum, hsum_op, inner_smul_right]
  have hself : inner ℂ ψ ψ = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hψ]
    norm_num
  rw [hself]
  norm_num

/-- Conditional centered first-qubit readout
$m^{jl}(\psi) = \mathbb{P}_{UWV\psi}\{m^1 = 1 \mid C = j, C' = l\} - \frac{1}{2}$
for fixed Pauli indices $j, l \in \mathrm{Fin}\ 4$ and Gaussian rotation noise
$\varepsilon \sim \mathcal{N}(0, \tau^2)$ (`arXiv:2211.06492`, Lemma 1). -/
noncomputable def condCenteredMeas {n : ℕ}
    (W : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ) (μ τ : ℝ)
    (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) (j l : Fin 4) : ℝ :=
  (∫ ε : ℝ,
      measProb
        (applyMat
          (firstQubitOnly (pauliRotation l (μ + ε)) * Matrix.qubitTensor (n + 1) W *
            firstQubitOnly (pauliMat j))
          ψ)
      ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (τ ^ 2))) - 1 / 2

private theorem integrable_measProb_rotation {n : ℕ}
    (W : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (μ τ : ℝ) (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) (j l : Fin 4) :
    MeasureTheory.Integrable
      (fun ε : ℝ ↦
        measProb
          (applyMat
            (firstQubitOnly (pauliRotation l (μ + ε)) * Matrix.qubitTensor (n + 1) W *
              firstQubitOnly (pauliMat j))
            ψ))
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (τ ^ 2))) := by
  have hcont : Continuous fun ε : ℝ ↦
      measProb
        (applyMat
          (firstQubitOnly (pauliRotation l (μ + ε)) * Matrix.qubitTensor (n + 1) W *
            firstQubitOnly (pauliMat j))
          ψ) := by
    have hsplit : ∀ ε : ℝ,
        measProb
            (applyMat
              (firstQubitOnly (pauliRotation l (μ + ε)) * Matrix.qubitTensor (n + 1) W *
                firstQubitOnly (pauliMat j))
              ψ) =
          ‖pauliRotation l (μ + ε) 1 0 •
              topBlock (applyMat (Matrix.qubitTensor (n + 1) W * firstQubitOnly (pauliMat j)) ψ) +
            pauliRotation l (μ + ε) 1 1 •
              botBlock (applyMat (Matrix.qubitTensor (n + 1) W * firstQubitOnly (pauliMat j)) ψ)‖ ^
            2 := by
      intro ε
      rw [Matrix.mul_assoc, applyMat_mul, measProb_eq_norm_sq_botBlock,
        botBlock_applyMat_firstQubitOnly]
    simp_rw [hsplit]
    have hrot : Continuous fun ε : ℝ ↦ pauliRotation l (μ + ε) :=
      (continuous_pauliRotation l).comp (continuous_const.add continuous_id)
    have h10 : Continuous fun ε : ℝ ↦ pauliRotation l (μ + ε) 1 0 :=
      (continuous_apply 0).comp ((continuous_apply 1).comp hrot)
    have h11 : Continuous fun ε : ℝ ↦ pauliRotation l (μ + ε) 1 1 :=
      (continuous_apply 1).comp ((continuous_apply 1).comp hrot)
    exact ((h10.smul continuous_const).add (h11.smul continuous_const)).norm.pow 2
  refine MeasureTheory.Integrable.of_bound hcont.aestronglyMeasurable (‖ψ‖ ^ 2)
    (Filter.Eventually.of_forall fun ε ↦ ?_)
  rw [Real.norm_of_nonneg (measProb_nonneg _)]
  have hU : firstQubitOnly (n := n) (pauliRotation l (μ + ε)) * Matrix.qubitTensor (n + 1) W *
      firstQubitOnly (pauliMat j) ∈ Matrix.unitaryGroup (Fin (2 ^ (n + 1))) ℂ :=
    Submonoid.mul_mem _
      (Submonoid.mul_mem _ (firstQubitOnly_mem_unitaryGroup (pauliRotation_mem_unitaryGroup l _))
        (qubitTensor_mem_unitaryGroup hW))
      (firstQubitOnly_mem_unitaryGroup (pauliMat_mem_unitaryGroup j))
  calc measProb _ ≤ ‖applyMat _ ψ‖ ^ 2 := measProb_le_norm_sq _
    _ = ‖ψ‖ ^ 2 := by rw [norm_applyMat_of_mem_unitaryGroup hU]

/-- **Lemma 1, Part (a)** (`\label{lem:m_theta_j}`, `arXiv:2211.06492`, Appendix B):
$m^{0l}(x) + m^{1l}(x) + m^{2l}(x) + m^{3l}(x) = 0$ for every $l \in \{0, 1, 2, 3\}$. -/
theorem lem_m_theta_j_part_a {n : ℕ}
    (W : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (μ τ : ℝ) {ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))} (hψ : ‖ψ‖ = 1) (l : Fin 4) :
    condCenteredMeas W μ τ ψ 0 l + condCenteredMeas W μ τ ψ 1 l +
      condCenteredMeas W μ τ ψ 2 l + condCenteredMeas W μ τ ψ 3 l = 0 := by
  have hsum_eq :
      condCenteredMeas W μ τ ψ 0 l + condCenteredMeas W μ τ ψ 1 l +
        condCenteredMeas W μ τ ψ 2 l + condCenteredMeas W μ τ ψ 3 l =
      (∑ j : Fin 4,
        ∫ ε : ℝ,
          measProb
            (applyMat
              (firstQubitOnly (pauliRotation l (μ + ε)) * Matrix.qubitTensor (n + 1) W *
                firstQubitOnly (pauliMat j))
              ψ)
          ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (τ ^ 2))) - 2 := by
    rw [Fin.sum_univ_four]
    simp only [condCenteredMeas]
    ring
  rw [hsum_eq, ← MeasureTheory.integral_finsetSum]
  · have hpt : ∀ ε : ℝ,
        ∑ j : Fin 4,
            measProb
              (applyMat
                (firstQubitOnly (pauliRotation l (μ + ε)) * Matrix.qubitTensor (n + 1) W *
                  firstQubitOnly (pauliMat j))
                ψ) = 2 := by
      intro ε
      have hred : ∀ j : Fin 4,
          measProb
              (applyMat
                (firstQubitOnly (pauliRotation l (μ + ε)) * Matrix.qubitTensor (n + 1) W *
                  firstQubitOnly (pauliMat j))
                ψ) =
            measProb
              (applyMat
                (firstQubitOnly (pauliRotation l (μ + ε) * W 0) * firstQubitOnly (pauliMat j))
                ψ) := by
        intro j
        rw [qubitTensor_succ_eq_firstQubitKronecker, firstQubitOnly_mul,
          firstQubitOnly_eq_firstQubitKronecker (pauliRotation l (μ + ε)),
          firstQubitOnly_eq_firstQubitKronecker (pauliMat j)]
        simpa [firstQubitOnly_eq_firstQubitKronecker] using
          measProb_product_circuit_eq_firstQubitOnly
            (pauliRotation l (μ + ε)) (W 0) (pauliMat j)
            (Submonoid.one_mem _) (qubitTensor_mem_unitaryGroup fun k ↦ hW k.succ)
            (Submonoid.one_mem _) ψ
      simp_rw [hred]
      exact sum_measProb_pauli_eq_two
        (Submonoid.mul_mem _ (pauliRotation_mem_unitaryGroup l _) (hW 0)) hψ
    simp_rw [hpt]
    simp
  · intro j _
    exact integrable_measProb_rotation W hW μ τ ψ j l

private theorem measProb_pauliRotation_zero {n : ℕ}
    (Ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) (θ : ℝ) :
    measProb (applyMat (firstQubitOnly (pauliRotation 0 θ)) Ψ) = measProb Ψ := by
  rw [measProb_eq_norm_sq_botBlock, measProb_eq_norm_sq_botBlock,
    botBlock_applyMat_firstQubitOnly, pauliRotation_eq]
  simp only [pauliMat_zero, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero, sub_self, zero_smul, zero_add, mul_one]
  rw [norm_smul, mul_pow]
  have hnorm : ‖(Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.sub_im, Complex.mul_im]
    have hcs := Real.cos_sq_add_sin_sq (θ / 2)
    nlinarith
  rw [hnorm, one_mul]

private theorem measProb_pauliRotation_three {n : ℕ}
    (Ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) (θ : ℝ) :
    measProb (applyMat (firstQubitOnly (pauliRotation 3 θ)) Ψ) = measProb Ψ := by
  rw [measProb_eq_norm_sq_botBlock, measProb_eq_norm_sq_botBlock,
    botBlock_applyMat_firstQubitOnly, pauliRotation_eq]
  simp only [pauliMat_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.pauliZFin_apply, smul_eq_mul, Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero, sub_self,
    zero_smul, zero_add, mul_one, mul_neg, sub_neg_eq_add]
  rw [norm_smul, mul_pow]
  have hnorm : ‖(Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im]
    have hcs := Real.cos_sq_add_sin_sq (θ / 2)
    nlinarith
  rw [hnorm, one_mul]

private theorem norm_sq_smul_add_smul {d : ℕ} (a b : ℂ) (u v : EuclideanSpace ℂ (Fin d)) :
    ‖a • u + b • v‖ ^ 2 =
      ‖a‖ ^ 2 * ‖u‖ ^ 2 + ‖b‖ ^ 2 * ‖v‖ ^ 2 + 2 * (star a * b * inner ℂ u v).re := by
  rw [@norm_add_sq ℂ, norm_smul, norm_smul, mul_pow, mul_pow, inner_smul_left, inner_smul_right]
  simp only [mul_assoc, Complex.star_def, RCLike.re_to_complex]
  ring

private theorem measProb_pauliRotation_one {n : ℕ}
    {Ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))} (hΨ : ‖Ψ‖ = 1) (θ : ℝ) :
    measProb (applyMat (firstQubitOnly (pauliRotation 1 θ)) Ψ) - 1 / 2 =
      Real.cos θ * (measProb Ψ - 1 / 2) - Real.sin θ * (inner ℂ (topBlock Ψ) (botBlock Ψ)).im := by
  rw [measProb_eq_norm_sq_botBlock, botBlock_applyMat_firstQubitOnly, pauliRotation_eq]
  simp only [pauliMat_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.pauliXFin_apply, smul_eq_mul, Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero,
    zero_sub, mul_one, sub_zero]
  rw [norm_sq_smul_add_smul]
  have hnorm_a : ‖-(Complex.I * (Real.sin (θ / 2) : ℂ))‖ ^ 2 = Real.sin (θ / 2) ^ 2 := by
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm_b : ‖(Real.cos (θ / 2) : ℂ)‖ ^ 2 = Real.cos (θ / 2) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hstar :
      (star (-(Complex.I * (Real.sin (θ / 2) : ℂ))) * (Real.cos (θ / 2) : ℂ) *
        inner ℂ (topBlock Ψ) (botBlock Ψ)).re =
      -(Real.sin (θ / 2) * Real.cos (θ / 2)) * (inner ℂ (topBlock Ψ) (botBlock Ψ)).im := by
    simp only [star_neg, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    have hmul :
        -(-(Complex.I * (Real.sin (θ / 2) : ℂ))) * (Real.cos (θ / 2) : ℂ) *
            inner ℂ (topBlock Ψ) (botBlock Ψ) =
          ((Real.sin (θ / 2) * Real.cos (θ / 2) : ℝ) : ℂ) *
            (Complex.I * inner ℂ (topBlock Ψ) (botBlock Ψ)) := by
      push_cast
      ring
    have hmul' :
        -(-Complex.I * (Real.sin (θ / 2) : ℂ)) * (Real.cos (θ / 2) : ℂ) *
            inner ℂ (topBlock Ψ) (botBlock Ψ) =
          ((Real.sin (θ / 2) * Real.cos (θ / 2) : ℝ) : ℂ) *
            (Complex.I * inner ℂ (topBlock Ψ) (botBlock Ψ)) := by
      simpa [neg_mul] using hmul
    rw [hmul', Complex.re_ofReal_mul, Complex.I_mul_re]
    ring
  rw [hnorm_a, hnorm_b, hstar]
  have htop_sq : ‖topBlock Ψ‖ ^ 2 = 1 - measProb Ψ := by
    have hsum := norm_sq_eq_norm_sq_topBlock_add_botBlock Ψ
    rw [hΨ, ← measProb_eq_norm_sq_botBlock] at hsum
    linarith
  rw [htop_sq, ← measProb_eq_norm_sq_botBlock]
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.cos_two_mul' (θ / 2)
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (θ / 2)
  have hcs := Real.cos_sq_add_sin_sq (θ / 2)
  rw [hcos, hsin]
  linear_combination (1 / 2 : ℝ) * hcs

private theorem measProb_pauliRotation_two {n : ℕ}
    {Ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))} (hΨ : ‖Ψ‖ = 1) (θ : ℝ) :
    measProb (applyMat (firstQubitOnly (pauliRotation 2 θ)) Ψ) - 1 / 2 =
      Real.cos θ * (measProb Ψ - 1 / 2) + Real.sin θ * (inner ℂ (topBlock Ψ) (botBlock Ψ)).re := by
  rw [measProb_eq_norm_sq_botBlock, botBlock_applyMat_firstQubitOnly, pauliRotation_eq]
  simp only [pauliMat_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.pauliYFin_apply, smul_eq_mul, Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero,
    zero_sub, mul_one, sub_zero]
  have hcoeff : -(Complex.I * (Real.sin (θ / 2) : ℂ) * Complex.I) = (Real.sin (θ / 2) : ℂ) := by
    linear_combination -(Real.sin (θ / 2) : ℂ) * Complex.I_sq
  rw [hcoeff, norm_sq_smul_add_smul]
  have hnorm_a : ‖(Real.sin (θ / 2) : ℂ)‖ ^ 2 = Real.sin (θ / 2) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm_b : ‖(Real.cos (θ / 2) : ℂ)‖ ^ 2 = Real.cos (θ / 2) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hstar :
      (star (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) *
        inner ℂ (topBlock Ψ) (botBlock Ψ)).re =
      Real.sin (θ / 2) * Real.cos (θ / 2) * (inner ℂ (topBlock Ψ) (botBlock Ψ)).re := by
    simp only [Complex.star_def, Complex.conj_ofReal]
    have hmul :
        (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) * inner ℂ (topBlock Ψ) (botBlock Ψ) =
        ((Real.sin (θ / 2) * Real.cos (θ / 2) : ℝ) : ℂ) * inner ℂ (topBlock Ψ) (botBlock Ψ) := by
      push_cast
      ring
    rw [hmul, Complex.re_ofReal_mul]
  rw [hnorm_a, hnorm_b, hstar]
  have htop_sq : ‖topBlock Ψ‖ ^ 2 = 1 - measProb Ψ := by
    have hsum := norm_sq_eq_norm_sq_topBlock_add_botBlock Ψ
    rw [hΨ, ← measProb_eq_norm_sq_botBlock] at hsum
    linarith
  rw [htop_sq, ← measProb_eq_norm_sq_botBlock]
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.cos_two_mul' (θ / 2)
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (θ / 2)
  have hcs := Real.cos_sq_add_sin_sq (θ / 2)
  rw [hcos, hsin]
  linear_combination (1 / 2 : ℝ) * hcs

/-- **Lemma 1, Part (b), $l = 0$** (`\label{lem:m_theta_j}`, `arXiv:2211.06492`):
$m^{00}(x) = m(x)$. -/
theorem lem_m_theta_j_part_b_zero {n : ℕ}
    (W : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ) (μ τ : ℝ)
    (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) :
    condCenteredMeas W μ τ ψ 0 0 = centeredMeas (Matrix.qubitTensor (n + 1) W) ψ := by
  unfold condCenteredMeas
  rw [centeredMeas_eq_sub]
  have hpt : ∀ ε : ℝ,
      measProb
        (applyMat
          (firstQubitOnly (pauliRotation 0 (μ + ε)) * Matrix.qubitTensor (n + 1) W *
            firstQubitOnly (pauliMat 0))
          ψ) =
      measProb (applyMat (Matrix.qubitTensor (n + 1) W) ψ) := by
    intro ε
    rw [pauliMat_zero, firstQubitOnly_one, Matrix.mul_one, applyMat_mul]
    exact measProb_pauliRotation_zero _ _
  simp_rw [hpt]
  simp

/-- **Lemma 1, Part (b), $l = 3$** (`\label{lem:m_theta_j}`, `arXiv:2211.06492`):
$m^{03}(x) = m(x)$. -/
theorem lem_m_theta_j_part_b_three {n : ℕ}
    (W : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ) (μ τ : ℝ)
    (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))) :
    condCenteredMeas W μ τ ψ 0 3 = centeredMeas (Matrix.qubitTensor (n + 1) W) ψ := by
  unfold condCenteredMeas
  rw [centeredMeas_eq_sub]
  have hpt : ∀ ε : ℝ,
      measProb
        (applyMat
          (firstQubitOnly (pauliRotation 3 (μ + ε)) * Matrix.qubitTensor (n + 1) W *
            firstQubitOnly (pauliMat 0))
          ψ) =
      measProb (applyMat (Matrix.qubitTensor (n + 1) W) ψ) := by
    intro ε
    rw [pauliMat_zero, firstQubitOnly_one, Matrix.mul_one, applyMat_mul]
    exact measProb_pauliRotation_three _ _
  simp_rw [hpt]
  simp

/-- Exact closed form for $m^{01}(x)$ under $\sigma_1$-rotation noise:
$m^{01}(x) = \cos\mu \cdot e^{-\frac{1}{2}\tau^2} m(x) -
\sin\mu \cdot e^{-\frac{1}{2}\tau^2} \mathrm{Im}\langle\Psi_1, \Psi_2\rangle$. -/
theorem lem_m_theta_j_part_b_one_exact {n : ℕ}
    (W : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (μ τ : ℝ) {ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))} (hψ : ‖ψ‖ = 1) :
    let Ψ := applyMat (Matrix.qubitTensor (n + 1) W) ψ
    condCenteredMeas W μ τ ψ 0 1 =
      Real.cos μ * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) *
          centeredMeas (Matrix.qubitTensor (n + 1) W) ψ -
        Real.sin μ * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) *
          (inner ℂ (topBlock Ψ) (botBlock Ψ)).im := by
  intro Ψ
  have hΨ : ‖Ψ‖ = 1 := by
    rw [norm_applyMat_of_mem_unitaryGroup (qubitTensor_mem_unitaryGroup hW), hψ]
  have hsub : condCenteredMeas W μ τ ψ 0 1 =
      ∫ ε : ℝ,
        (measProb (applyMat (firstQubitOnly (pauliRotation 1 (μ + ε))) Ψ) - 1 / 2)
        ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (τ ^ 2)) := by
    unfold condCenteredMeas
    have hpt : ∀ ε : ℝ,
        measProb
          (applyMat
            (firstQubitOnly (pauliRotation 1 (μ + ε)) * Matrix.qubitTensor (n + 1) W *
              firstQubitOnly (pauliMat 0))
            ψ) =
        measProb (applyMat (firstQubitOnly (pauliRotation 1 (μ + ε))) Ψ) := by
      intro ε
      rw [pauliMat_zero, firstQubitOnly_one, Matrix.mul_one, applyMat_mul]
    simp_rw [hpt]
    have hint : MeasureTheory.Integrable
        (fun ε : ℝ ↦ measProb (applyMat (firstQubitOnly (pauliRotation 1 (μ + ε))) Ψ))
        (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (τ ^ 2))) := by
      have hfun :
          (fun ε : ℝ ↦ measProb (applyMat (firstQubitOnly (pauliRotation 1 (μ + ε))) Ψ)) =
          fun ε : ℝ ↦
            measProb
              (applyMat
                (firstQubitOnly (pauliRotation 1 (μ + ε)) * Matrix.qubitTensor (n + 1) W *
                  firstQubitOnly (pauliMat 0))
                ψ) := funext fun ε ↦ (hpt ε).symm
      rw [hfun]
      exact integrable_measProb_rotation W hW μ τ ψ 0 1
    rw [MeasureTheory.integral_sub hint (MeasureTheory.integrable_const _)]
    simp
  rw [hsub]
  simp_rw [measProb_pauliRotation_one hΨ]
  have hcos_int : MeasureTheory.Integrable (fun ε : ℝ ↦ Real.cos (μ + ε))
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (τ ^ 2))) :=
    MeasureTheory.Integrable.of_bound
      (Real.continuous_cos.comp (continuous_const.add continuous_id)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ε ↦ by simpa using Real.abs_cos_le_one (μ + ε))
  have hsin_int : MeasureTheory.Integrable (fun ε : ℝ ↦ Real.sin (μ + ε))
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (τ ^ 2))) :=
    MeasureTheory.Integrable.of_bound
      (Real.continuous_sin.comp (continuous_const.add continuous_id)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ε ↦ by simpa using Real.abs_sin_le_one (μ + ε))
  rw [MeasureTheory.integral_sub (hcos_int.mul_const _) (hsin_int.mul_const _),
    MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const,
    integral_cos_add_gaussianReal, integral_sin_add_gaussianReal]
  have hnn : ((Real.toNNReal (τ ^ 2) : ℝ≥0) : ℝ) = τ ^ 2 :=
    Real.coe_toNNReal (τ ^ 2) (sq_nonneg τ)
  rw [hnn]
  have harg : -(τ ^ 2) / 2 = -(1 / 2 : ℝ) * τ ^ 2 := by ring
  rw [harg, centeredMeas_eq_sub]

/-- Exact closed form for $m^{02}(x)$ under $\sigma_2$-rotation noise:
$m^{02}(x) = \cos\mu \cdot e^{-\frac{1}{2}\tau^2} m(x) +
\sin\mu \cdot e^{-\frac{1}{2}\tau^2} \mathrm{Re}\langle\Psi_1, \Psi_2\rangle$. -/
theorem lem_m_theta_j_part_b_two_exact {n : ℕ}
    (W : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (μ τ : ℝ) {ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))} (hψ : ‖ψ‖ = 1) :
    let Ψ := applyMat (Matrix.qubitTensor (n + 1) W) ψ
    condCenteredMeas W μ τ ψ 0 2 =
      Real.cos μ * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) *
          centeredMeas (Matrix.qubitTensor (n + 1) W) ψ +
        Real.sin μ * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) *
          (inner ℂ (topBlock Ψ) (botBlock Ψ)).re := by
  intro Ψ
  have hΨ : ‖Ψ‖ = 1 := by
    rw [norm_applyMat_of_mem_unitaryGroup (qubitTensor_mem_unitaryGroup hW), hψ]
  have hsub : condCenteredMeas W μ τ ψ 0 2 =
      ∫ ε : ℝ,
        (measProb (applyMat (firstQubitOnly (pauliRotation 2 (μ + ε))) Ψ) - 1 / 2)
        ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (τ ^ 2)) := by
    unfold condCenteredMeas
    have hpt : ∀ ε : ℝ,
        measProb
          (applyMat
            (firstQubitOnly (pauliRotation 2 (μ + ε)) * Matrix.qubitTensor (n + 1) W *
              firstQubitOnly (pauliMat 0))
            ψ) =
        measProb (applyMat (firstQubitOnly (pauliRotation 2 (μ + ε))) Ψ) := by
      intro ε
      rw [pauliMat_zero, firstQubitOnly_one, Matrix.mul_one, applyMat_mul]
    simp_rw [hpt]
    have hint : MeasureTheory.Integrable
        (fun ε : ℝ ↦ measProb (applyMat (firstQubitOnly (pauliRotation 2 (μ + ε))) Ψ))
        (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (τ ^ 2))) := by
      have hfun :
          (fun ε : ℝ ↦ measProb (applyMat (firstQubitOnly (pauliRotation 2 (μ + ε))) Ψ)) =
          fun ε : ℝ ↦
            measProb
              (applyMat
                (firstQubitOnly (pauliRotation 2 (μ + ε)) * Matrix.qubitTensor (n + 1) W *
                  firstQubitOnly (pauliMat 0))
                ψ) := funext fun ε ↦ (hpt ε).symm
      rw [hfun]
      exact integrable_measProb_rotation W hW μ τ ψ 0 2
    rw [MeasureTheory.integral_sub hint (MeasureTheory.integrable_const _)]
    simp
  rw [hsub]
  simp_rw [measProb_pauliRotation_two hΨ]
  have hcos_int : MeasureTheory.Integrable (fun ε : ℝ ↦ Real.cos (μ + ε))
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (τ ^ 2))) :=
    MeasureTheory.Integrable.of_bound
      (Real.continuous_cos.comp (continuous_const.add continuous_id)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ε ↦ by simpa using Real.abs_cos_le_one (μ + ε))
  have hsin_int : MeasureTheory.Integrable (fun ε : ℝ ↦ Real.sin (μ + ε))
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (τ ^ 2))) :=
    MeasureTheory.Integrable.of_bound
      (Real.continuous_sin.comp (continuous_const.add continuous_id)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ε ↦ by simpa using Real.abs_sin_le_one (μ + ε))
  rw [MeasureTheory.integral_add (hcos_int.mul_const _) (hsin_int.mul_const _),
    MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const,
    integral_cos_add_gaussianReal, integral_sin_add_gaussianReal]
  have hnn : ((Real.toNNReal (τ ^ 2) : ℝ≥0) : ℝ) = τ ^ 2 :=
    Real.coe_toNNReal (τ ^ 2) (sq_nonneg τ)
  rw [hnn]
  have harg : -(τ ^ 2) / 2 = -(1 / 2 : ℝ) * τ ^ 2 := by ring
  rw [harg, centeredMeas_eq_sub]

private theorem norm_inner_topBlock_botBlock_le_half {n : ℕ}
    {Ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))} (hΨ : ‖Ψ‖ = 1) :
    ‖inner ℂ (topBlock Ψ) (botBlock Ψ)‖ ≤ 1 / 2 := by
  have hcs : ‖inner ℂ (topBlock Ψ) (botBlock Ψ)‖ ≤ ‖topBlock Ψ‖ * ‖botBlock Ψ‖ :=
    norm_inner_le_norm (topBlock Ψ) (botBlock Ψ)
  have hsum := norm_sq_eq_norm_sq_topBlock_add_botBlock Ψ
  rw [hΨ] at hsum
  nlinarith [sq_nonneg (‖topBlock Ψ‖ - ‖botBlock Ψ‖)]

/-- **Lemma 1, Part (b), bound for $m^{01}$** (`\label{lem:m_theta_j}`, `arXiv:2211.06492`):
$|m^{01}(x) - \cos\mu \cdot e^{-\frac{1}{2}\tau^2} m(x)| \le
\frac{1}{2} |\sin\mu| e^{-\frac{1}{2}\tau^2}$. -/
theorem lem_m_theta_j_part_b_one_bound {n : ℕ}
    (W : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (μ τ : ℝ) {ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))} (hψ : ‖ψ‖ = 1) :
    |condCenteredMeas W μ τ ψ 0 1 -
        Real.cos μ * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) *
          centeredMeas (Matrix.qubitTensor (n + 1) W) ψ| ≤
      (1 / 2 : ℝ) * |Real.sin μ| * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) := by
  rw [lem_m_theta_j_part_b_one_exact W hW μ τ hψ]
  set Ψ := applyMat (Matrix.qubitTensor (n + 1) W) ψ
  have hΨ : ‖Ψ‖ = 1 := by
    rw [norm_applyMat_of_mem_unitaryGroup (qubitTensor_mem_unitaryGroup hW), hψ]
  have him : |(inner ℂ (topBlock Ψ) (botBlock Ψ)).im| ≤ 1 / 2 :=
    (Complex.abs_im_le_norm _).trans (norm_inner_topBlock_botBlock_le_half hΨ)
  have hsub :
      Real.cos μ * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) *
          centeredMeas (Matrix.qubitTensor (n + 1) W) ψ -
        Real.sin μ * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) * (inner ℂ (topBlock Ψ) (botBlock Ψ)).im -
        Real.cos μ * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) *
          centeredMeas (Matrix.qubitTensor (n + 1) W) ψ =
      -(Real.sin μ * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) *
        (inner ℂ (topBlock Ψ) (botBlock Ψ)).im) := by
    ring
  rw [hsub, abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hnonneg : 0 ≤ |Real.sin μ| * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) := by positivity
  calc |Real.sin μ| * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) * |(inner ℂ (topBlock Ψ) (botBlock Ψ)).im|
      ≤ |Real.sin μ| * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) * (1 / 2) :=
        mul_le_mul_of_nonneg_left him hnonneg
    _ = (1 / 2 : ℝ) * |Real.sin μ| * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) := by ring

/-- **Lemma 1, Part (b), repaired bound for $m^{02}$** (`\label{lem:m_theta_j}`,
`arXiv:2211.06492`): although $m^{02}(x)$ need not equal $m^{01}(x)$, it satisfies the identical
deviation bound $|m^{02}(x) - \cos\mu \cdot e^{-\frac{1}{2}\tau^2} m(x)| \le
\frac{1}{2} |\sin\mu| e^{-\frac{1}{2}\tau^2}$. -/
theorem lem_m_theta_j_part_b_two_bound {n : ℕ}
    (W : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (μ τ : ℝ) {ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))} (hψ : ‖ψ‖ = 1) :
    |condCenteredMeas W μ τ ψ 0 2 -
        Real.cos μ * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) *
          centeredMeas (Matrix.qubitTensor (n + 1) W) ψ| ≤
      (1 / 2 : ℝ) * |Real.sin μ| * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) := by
  rw [lem_m_theta_j_part_b_two_exact W hW μ τ hψ]
  set Ψ := applyMat (Matrix.qubitTensor (n + 1) W) ψ
  have hΨ : ‖Ψ‖ = 1 := by
    rw [norm_applyMat_of_mem_unitaryGroup (qubitTensor_mem_unitaryGroup hW), hψ]
  have hre : |(inner ℂ (topBlock Ψ) (botBlock Ψ)).re| ≤ 1 / 2 :=
    (Complex.abs_re_le_norm _).trans (norm_inner_topBlock_botBlock_le_half hΨ)
  have hsub :
      Real.cos μ * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) *
          centeredMeas (Matrix.qubitTensor (n + 1) W) ψ +
        Real.sin μ * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) * (inner ℂ (topBlock Ψ) (botBlock Ψ)).re -
        Real.cos μ * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) *
          centeredMeas (Matrix.qubitTensor (n + 1) W) ψ =
      Real.sin μ * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) *
        (inner ℂ (topBlock Ψ) (botBlock Ψ)).re := by
    ring
  rw [hsub, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hnonneg : 0 ≤ |Real.sin μ| * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) := by positivity
  calc |Real.sin μ| * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) * |(inner ℂ (topBlock Ψ) (botBlock Ψ)).re|
      ≤ |Real.sin μ| * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hre hnonneg
    _ = (1 / 2 : ℝ) * |Real.sin μ| * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) := by ring

/-- **Counterexample to the literal equality $m^{01}(x) = m^{02}(x)$ in Lemma 1(b)**
(`arXiv:2211.06492`, `main.tex:597`): on the 1-qubit eigenstate $|+\rangle = \frac{1}{\sqrt{2}}
(|0\rangle + |1\rangle)$ with $W = I_2$, $\mu = \pi/2 \in [-\pi, \pi]$, and non-degenerate
Gaussian variance $\tau = 1 > 0$, we have $m^{01}(|+\rangle) = 0$ whereas
$m^{02}(|+\rangle) = \frac{1}{2} e^{-1/2} > 0$. -/
theorem lem_m_theta_j_part_b_eq_counterexample :
    let W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let ψ : EuclideanSpace ℂ (Fin (2 ^ 1)) :=
      WithLp.toLp 2 ![(1 / √(2 : ℝ) : ℂ), (1 / √(2 : ℝ) : ℂ)]
    (∀ i, W i ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      ‖ψ‖ = 1 ∧
      Real.pi / 2 ∈ Set.Icc (-Real.pi) Real.pi ∧
      condCenteredMeas W (Real.pi / 2) 1 ψ 0 1 = 0 ∧
      condCenteredMeas W (Real.pi / 2) 1 ψ 0 2 = (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) ∧
      condCenteredMeas W (Real.pi / 2) 1 ψ 0 1 ≠ condCenteredMeas W (Real.pi / 2) 1 ψ 0 2 := by
  intro W ψ
  have hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun _ ↦ Submonoid.one_mem _
  have hψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      change ∑ x : Fin 2, ‖![(1 / √(2 : ℝ) : ℂ), (1 / √(2 : ℝ) : ℂ)] x‖ ^ 2 = 1
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_div,
        norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg ψ]
  have hμ : Real.pi / 2 ∈ Set.Icc (-Real.pi) Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  have hW1 : Matrix.qubitTensor 1 W = 1 := Matrix.qubitTensor_one 1
  have hinner : inner ℂ (topBlock (applyMat (Matrix.qubitTensor 1 W) ψ))
      (botBlock (applyMat (Matrix.qubitTensor 1 W) ψ)) = ((1 / 2 : ℝ) : ℂ) := by
    rw [hW1, applyMat_one]
    have h0 : firstQubitEquiv 0 (0, 0) = 0 := Fin.ext (by rw [firstQubitEquiv_val]; norm_num)
    have h1 : firstQubitEquiv 0 (1, 0) = 1 := Fin.ext (by rw [firstQubitEquiv_val]; norm_num)
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ k : Fin 1, (botBlock ψ).ofLp k * star ((topBlock ψ).ofLp k) = ((1 / 2 : ℝ) : ℂ)
    rw [Fin.sum_univ_one]
    change botBlock ψ 0 * star (topBlock ψ 0) = ((1 / 2 : ℝ) : ℂ)
    rw [botBlock_apply, topBlock_apply, h0, h1]
    change (1 / (√(2 : ℝ) : ℂ)) * star (1 / (√(2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ)
    simp only [one_div, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hm01 : condCenteredMeas W (Real.pi / 2) 1 ψ 0 1 = 0 := by
    rw [lem_m_theta_j_part_b_one_exact W hW (Real.pi / 2) 1 hψ, hinner]
    simp [Real.cos_pi_div_two]
  have hm02 : condCenteredMeas W (Real.pi / 2) 1 ψ 0 2 = (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) := by
    rw [lem_m_theta_j_part_b_two_exact W hW (Real.pi / 2) 1 hψ, hinner]
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, one_pow, mul_one, zero_mul, zero_add,
      one_mul, Complex.ofReal_re]
    ring
  have hne : condCenteredMeas W (Real.pi / 2) 1 ψ 0 1 ≠
      condCenteredMeas W (Real.pi / 2) 1 ψ 0 2 := by
    rw [hm01, hm02]
    exact ne_of_lt (by positivity)
  exact ⟨hW, hψ, hμ, hm01, hm02, hne⟩

end Lemma1

section Theorem2

/-- Multiplicative shrinkage factor
$\eta = (1 - 4p)\bigl(1 - 2q(1 - \cos\mu \cdot e^{-\frac{1}{2}\tau^2})\bigr)$
from Theorem 2 (`arXiv:2211.06492`, Section 2.2). -/
noncomputable def noiseScale (p q μ τ : ℝ) : ℝ :=
  (1 - 4 * p) * (1 - 2 * q * (1 - Real.cos μ * Real.exp (-(1 / 2 : ℝ) * τ ^ 2)))

/-- Margin half-width $\delta = \frac{2q |\sin\mu| e^{-\frac{1}{2}\tau^2}}{\eta}$
from Theorem 2 (`arXiv:2211.06492`, Section 2.2). -/
noncomputable def noiseMargin (p q μ τ : ℝ) : ℝ :=
  2 * q * |Real.sin μ| * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) / noiseScale p q μ τ

/-- Exact mixture expansion of the expected centered readout $\tilde{m}(x)$ under Equations (1)–(3)
in terms of the conditional readouts `condCenteredMeas W μ τ ψ j l`. -/
theorem expectedCenteredMeas_eq_sum_condCenteredMeas
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] {n : ℕ}
    (W : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1))))
    (p q μ τ : ℝ)
    (C C' : Ω → Fin 4) (ε : Ω → ℝ)
    (hC_meas : Measurable C) (hC'_meas : Measurable C') (hε_meas : Measurable ε)
    (hC_law : HasPauliLaw P C p) (hC'_law : HasPauliLaw P C' q)
    (hε_law : MeasureTheory.Measure.map ε P =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (τ ^ 2)))
    (hCC' : ProbabilityTheory.IndepFun C C' P)
    (hCC'ε : ProbabilityTheory.IndepFun (fun ω ↦ (C ω, C' ω)) ε P)
    (U_rest V_rest : Ω → Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hU_rest : ∀ ω k, U_rest ω k ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hV_rest : ∀ ω k, V_rest ω k ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    expectedCenteredMeas P
        (fun ω ↦
          applyMat
            (Matrix.qubitTensor (n + 1) (Fin.cons (pauliRotation (C' ω) (μ + ε ω)) (U_rest ω)) *
              Matrix.qubitTensor (n + 1) W *
              Matrix.qubitTensor (n + 1) (Fin.cons (pauliMat (C ω)) (V_rest ω)))
            ψ) =
      ∑ j : Fin 4, ∑ l : Fin 4,
        pauliProb p j * pauliProb q l * condCenteredMeas W μ τ ψ j l := by
  let f : Fin 4 → Fin 4 → ℝ → ℝ := fun j l e ↦
    measProb
      (applyMat
        (firstQubitOnly (pauliRotation l (μ + e)) * Matrix.qubitTensor (n + 1) W *
          firstQubitOnly (pauliMat j))
        ψ)
  have hred : expectedMeasProb P
      (fun ω ↦
        applyMat
          (Matrix.qubitTensor (n + 1) (Fin.cons (pauliRotation (C' ω) (μ + ε ω)) (U_rest ω)) *
            Matrix.qubitTensor (n + 1) W *
            Matrix.qubitTensor (n + 1) (Fin.cons (pauliMat (C ω)) (V_rest ω)))
          ψ) =
      ∫ ω, f (C ω) (C' ω) (ε ω) ∂P := by
    have h1 := thm_qubit_noise_part2 P W (fun k ↦ hW k.succ) ψ
      (fun ω ↦ Fin.cons (pauliRotation (C' ω) (μ + ε ω)) (U_rest ω))
      (fun ω ↦ Fin.cons (pauliMat (C ω)) (V_rest ω))
      (fun ω k ↦ by simpa using hU_rest ω k)
      (fun ω k ↦ by simpa using hV_rest ω k)
    rw [h1, expectedMeasProb_eq_integral]
    rfl
  have hdecomp : (fun ω ↦ f (C ω) (C' ω) (ε ω)) =
      fun ω ↦ ∑ jl : Fin 4 × Fin 4,
        ({ω' : Ω | (C ω', C' ω') = jl}.indicator (1 : Ω → ℝ) ω) * f jl.1 jl.2 (ε ω) := by
    funext ω
    rw [Finset.sum_eq_single (C ω, C' ω)]
    · simp
    · intro jl _ hne
      have hnot : ω ∉ {ω' : Ω | (C ω', C' ω') = jl} := fun h ↦ hne h.symm
      simp [Set.indicator_of_notMem hnot]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hf_cont : ∀ j l : Fin 4, Continuous (f j l) := by
    intro j l
    have hsplit : ∀ e : ℝ,
        f j l e =
          ‖pauliRotation l (μ + e) 1 0 •
              topBlock (applyMat (Matrix.qubitTensor (n + 1) W * firstQubitOnly (pauliMat j)) ψ) +
            pauliRotation l (μ + e) 1 1 •
              botBlock (applyMat (Matrix.qubitTensor (n + 1) W * firstQubitOnly (pauliMat j)) ψ)‖ ^
            2 := by
      intro e
      dsimp only [f]
      rw [Matrix.mul_assoc, applyMat_mul, measProb_eq_norm_sq_botBlock,
        botBlock_applyMat_firstQubitOnly]
    have hfun_split :
        f j l = fun e : ℝ ↦
          ‖pauliRotation l (μ + e) 1 0 •
              topBlock (applyMat (Matrix.qubitTensor (n + 1) W * firstQubitOnly (pauliMat j)) ψ) +
            pauliRotation l (μ + e) 1 1 •
              botBlock (applyMat (Matrix.qubitTensor (n + 1) W * firstQubitOnly (pauliMat j)) ψ)‖ ^
            2 :=
      funext hsplit
    rw [hfun_split]
    have hrot : Continuous fun e : ℝ ↦ pauliRotation l (μ + e) :=
      (continuous_pauliRotation l).comp (continuous_const.add continuous_id)
    have h10 : Continuous fun e : ℝ ↦ pauliRotation l (μ + e) 1 0 :=
      (continuous_apply 0).comp ((continuous_apply 1).comp hrot)
    have h11 : Continuous fun e : ℝ ↦ pauliRotation l (μ + e) 1 1 :=
      (continuous_apply 1).comp ((continuous_apply 1).comp hrot)
    exact ((h10.smul continuous_const).add (h11.smul continuous_const)).norm.pow 2
  have hf_bound : ∀ j l e, ‖f j l e‖ ≤ ‖ψ‖ ^ 2 := by
    intro j l e
    rw [Real.norm_of_nonneg (measProb_nonneg _)]
    have hU : firstQubitOnly (n := n) (pauliRotation l (μ + e)) * Matrix.qubitTensor (n + 1) W *
        firstQubitOnly (pauliMat j) ∈ Matrix.unitaryGroup (Fin (2 ^ (n + 1))) ℂ :=
      Submonoid.mul_mem _
        (Submonoid.mul_mem _ (firstQubitOnly_mem_unitaryGroup (pauliRotation_mem_unitaryGroup l _))
          (qubitTensor_mem_unitaryGroup hW))
        (firstQubitOnly_mem_unitaryGroup (pauliMat_mem_unitaryGroup j))
    calc f j l e ≤ ‖applyMat _ ψ‖ ^ 2 := measProb_le_norm_sq _
      _ = ‖ψ‖ ^ 2 := by rw [norm_applyMat_of_mem_unitaryGroup hU]
  have hterm_int : ∀ jl : Fin 4 × Fin 4,
      MeasureTheory.Integrable
        (fun ω ↦
          ({ω' : Ω | (C ω', C' ω') = jl}.indicator (1 : Ω → ℝ) ω) * f jl.1 jl.2 (ε ω)) P := by
    intro jl
    have hset : MeasurableSet {ω' : Ω | (C ω', C' ω') = jl} :=
      (hC_meas.prodMk hC'_meas) (measurableSet_singleton jl)
    have hmeas1 : Measurable fun ω ↦
        {ω' : Ω | (C ω', C' ω') = jl}.indicator (1 : Ω → ℝ) ω :=
      measurable_const.indicator hset
    have hmeas2 : Measurable fun ω ↦ f jl.1 jl.2 (ε ω) :=
      (hf_cont jl.1 jl.2).measurable.comp hε_meas
    refine MeasureTheory.Integrable.of_bound (hmeas1.mul hmeas2).aestronglyMeasurable (‖ψ‖ ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul]
    by_cases hω : ω ∈ {ω' : Ω | (C ω', C' ω') = jl}
    · simp only [Set.indicator_of_mem hω, Pi.one_apply, norm_one, one_mul]
      exact hf_bound jl.1 jl.2 (ε ω)
    · simp only [Set.indicator_of_notMem hω, norm_zero, zero_mul]
      exact sq_nonneg ‖ψ‖
  have hterm_eq : ∀ jl : Fin 4 × Fin 4,
      (∫ ω,
          ({ω' : Ω | (C ω', C' ω') = jl}.indicator (1 : Ω → ℝ) ω) * f jl.1 jl.2 (ε ω) ∂P) =
        pauliProb p jl.1 * pauliProb q jl.2 *
          ∫ e : ℝ, f jl.1 jl.2 e ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (τ ^ 2)) := by
    intro jl
    have hind_fun :
        (fun ω ↦ {ω' : Ω | (C ω', C' ω') = jl}.indicator (1 : Ω → ℝ) ω) =
        (fun p' : Fin 4 × Fin 4 ↦
          ({jl} : Set (Fin 4 × Fin 4)).indicator (1 : Fin 4 × Fin 4 → ℝ) p') ∘
          (fun ω ↦ (C ω, C' ω)) := by
      funext ω
      by_cases hω : (C ω, C' ω) = jl
      · simp [hω]
      · simp [hω]
    have hindep_prod : ProbabilityTheory.IndepFun
        (fun ω ↦ {ω' : Ω | (C ω', C' ω') = jl}.indicator (1 : Ω → ℝ) ω)
        (fun ω ↦ f jl.1 jl.2 (ε ω)) P := by
      rw [hind_fun]
      exact hCC'ε.comp (measurable_const.indicator (measurableSet_singleton jl))
        (hf_cont jl.1 jl.2).measurable
    have hset : MeasurableSet {ω' : Ω | (C ω', C' ω') = jl} :=
      (hC_meas.prodMk hC'_meas) (measurableSet_singleton jl)
    have hmeas1 : MeasureTheory.AEStronglyMeasurable
        (fun ω ↦ {ω' : Ω | (C ω', C' ω') = jl}.indicator (1 : Ω → ℝ) ω) P :=
      (measurable_const.indicator hset).aestronglyMeasurable
    have hmeas2 : MeasureTheory.AEStronglyMeasurable (fun ω ↦ f jl.1 jl.2 (ε ω)) P :=
      ((hf_cont jl.1 jl.2).measurable.comp hε_meas).aestronglyMeasurable
    rw [hindep_prod.integral_fun_mul_eq_mul_integral hmeas1 hmeas2]
    have hprob :
        (∫ ω, {ω' : Ω | (C ω', C' ω') = jl}.indicator (1 : Ω → ℝ) ω ∂P) =
          pauliProb p jl.1 * pauliProb q jl.2 := by
      rw [MeasureTheory.integral_indicator_one hset]
      have hinter : {ω' : Ω | (C ω', C' ω') = jl} = (C ⁻¹' {jl.1}) ∩ (C' ⁻¹' {jl.2}) := by
        ext ω'
        simp [Prod.ext_iff]
      rw [hinter, MeasureTheory.measureReal_def,
        hCC'.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton jl.1)
          (measurableSet_singleton jl.2),
        ENNReal.toReal_mul, ← MeasureTheory.measureReal_def, ← MeasureTheory.measureReal_def,
        hC_law.apply jl.1, hC'_law.apply jl.2]
    have hmap :
        (∫ ω, f jl.1 jl.2 (ε ω) ∂P) =
          ∫ e : ℝ, f jl.1 jl.2 e ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (τ ^ 2)) := by
      rw [← hε_law,
        MeasureTheory.integral_map hε_meas.aemeasurable (hf_cont jl.1 jl.2).aestronglyMeasurable]
    rw [hprob, hmap]
  rw [expectedCenteredMeas_eq_sub, hred, hdecomp,
    MeasureTheory.integral_finsetSum _ (fun jl _ ↦ hterm_int jl)]
  simp_rw [hterm_eq]
  rw [Fintype.sum_prod_type]
  have hsum_half : ∑ j : Fin 4, ∑ l : Fin 4, pauliProb p j * pauliProb q l * (1 / 2 : ℝ) =
      1 / 2 := by
    have h1 : ∀ j : Fin 4,
        ∑ l : Fin 4, pauliProb p j * pauliProb q l * (1 / 2 : ℝ) = pauliProb p j * (1 / 2 : ℝ) := by
      intro j
      have hfactor : ∀ l : Fin 4,
          pauliProb p j * pauliProb q l * (1 / 2 : ℝ) =
            (pauliProb p j * (1 / 2 : ℝ)) * pauliProb q l := fun l ↦ by ring
      simp_rw [hfactor, ← Finset.mul_sum, sum_pauliProb, mul_one]
    simp_rw [h1, ← Finset.sum_mul, sum_pauliProb, one_mul]
  rw [← hsum_half]
  simp only [condCenteredMeas, mul_sub, Finset.sum_sub_distrib]
  rfl

/-- Exact algebraic expansion of $\tilde{m}(x) - \eta m(x)$ under Equations (1)–(3):
$\tilde{m}(x) = \eta m(x) + (1 - 4p) q \sin\mu \cdot e^{-\frac{1}{2}\tau^2}
(\mathrm{Re}\langle\Psi_1, \Psi_2\rangle - \mathrm{Im}\langle\Psi_1, \Psi_2\rangle)$. -/
theorem expectedCenteredMeas_exact_formula
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] {n : ℕ}
    (W : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    {ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))} (hψ : ‖ψ‖ = 1)
    (p q μ τ : ℝ)
    (C C' : Ω → Fin 4) (ε : Ω → ℝ)
    (hC_meas : Measurable C) (hC'_meas : Measurable C') (hε_meas : Measurable ε)
    (hC_law : HasPauliLaw P C p) (hC'_law : HasPauliLaw P C' q)
    (hε_law : MeasureTheory.Measure.map ε P =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (τ ^ 2)))
    (hCC' : ProbabilityTheory.IndepFun C C' P)
    (hCC'ε : ProbabilityTheory.IndepFun (fun ω ↦ (C ω, C' ω)) ε P)
    (U_rest V_rest : Ω → Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hU_rest : ∀ ω k, U_rest ω k ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hV_rest : ∀ ω k, V_rest ω k ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    let Ψ := applyMat (Matrix.qubitTensor (n + 1) W) ψ
    expectedCenteredMeas P
        (fun ω ↦
          applyMat
            (Matrix.qubitTensor (n + 1) (Fin.cons (pauliRotation (C' ω) (μ + ε ω)) (U_rest ω)) *
              Matrix.qubitTensor (n + 1) W *
              Matrix.qubitTensor (n + 1) (Fin.cons (pauliMat (C ω)) (V_rest ω)))
            ψ) =
      noiseScale p q μ τ * centeredMeas (Matrix.qubitTensor (n + 1) W) ψ +
        (1 - 4 * p) * q * Real.sin μ * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) *
          ((inner ℂ (topBlock Ψ) (botBlock Ψ)).re -
            (inner ℂ (topBlock Ψ) (botBlock Ψ)).im) := by
  intro Ψ
  rw [expectedCenteredMeas_eq_sum_condCenteredMeas P W hW ψ p q μ τ C C' ε hC_meas hC'_meas
    hε_meas hC_law hC'_law hε_law hCC' hCC'ε U_rest V_rest hU_rest hV_rest]
  rw [Finset.sum_comm]
  have hinner_sum : ∀ l : Fin 4,
      ∑ j : Fin 4, pauliProb p j * pauliProb q l * condCenteredMeas W μ τ ψ j l =
        pauliProb q l * (1 - 4 * p) * condCenteredMeas W μ τ ψ 0 l := by
    intro l
    rw [Fin.sum_univ_four]
    simp only [pauliProb_zero, pauliProb_one, pauliProb_two, pauliProb_three]
    have h0 := lem_m_theta_j_part_a W hW μ τ hψ l
    linear_combination pauliProb q l * p * h0
  simp_rw [hinner_sum]
  rw [Fin.sum_univ_four]
  simp only [pauliProb_zero, pauliProb_one, pauliProb_two, pauliProb_three]
  rw [lem_m_theta_j_part_b_zero, lem_m_theta_j_part_b_three,
    lem_m_theta_j_part_b_one_exact W hW μ τ hψ, lem_m_theta_j_part_b_two_exact W hW μ τ hψ]
  simp only [noiseScale, Ψ]
  ring

/-- **Theorem 2 (Unconditional Additive Form)** (`\label{thm:W_noise}`, `arXiv:2211.06492`,
Section 2.2): for all valid noise parameters $p, q \in [0, 1/3]$, $\mu, \tau \in \mathbb{R}$,
without assuming $\eta > 0$,
$|\tilde{m}(x) - \eta m(x)| \le 2q |\sin\mu| e^{-\frac{1}{2}\tau^2}$
(with the tighter intermediate bound $|1 - 4p| q |\sin\mu| e^{-\frac{1}{2}\tau^2}$). -/
theorem thm_W_noise_additive
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] {n : ℕ}
    (W : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    {ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))} (hψ : ‖ψ‖ = 1)
    (p q μ τ : ℝ)
    (C C' : Ω → Fin 4) (ε : Ω → ℝ)
    (hC_meas : Measurable C) (hC'_meas : Measurable C') (hε_meas : Measurable ε)
    (hC_law : HasPauliLaw P C p) (hC'_law : HasPauliLaw P C' q)
    (hε_law : MeasureTheory.Measure.map ε P =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (τ ^ 2)))
    (hCC' : ProbabilityTheory.IndepFun C C' P)
    (hCC'ε : ProbabilityTheory.IndepFun (fun ω ↦ (C ω, C' ω)) ε P)
    (U_rest V_rest : Ω → Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hU_rest : ∀ ω k, U_rest ω k ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hV_rest : ∀ ω k, V_rest ω k ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    |expectedCenteredMeas P
        (fun ω ↦
          applyMat
            (Matrix.qubitTensor (n + 1) (Fin.cons (pauliRotation (C' ω) (μ + ε ω)) (U_rest ω)) *
              Matrix.qubitTensor (n + 1) W *
              Matrix.qubitTensor (n + 1) (Fin.cons (pauliMat (C ω)) (V_rest ω)))
            ψ) -
      noiseScale p q μ τ * centeredMeas (Matrix.qubitTensor (n + 1) W) ψ| ≤
      2 * q * |Real.sin μ| * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) := by
  rw [expectedCenteredMeas_exact_formula P W hW hψ p q μ τ C C' ε hC_meas hC'_meas hε_meas
    hC_law hC'_law hε_law hCC' hCC'ε U_rest V_rest hU_rest hV_rest]
  set Ψ := applyMat (Matrix.qubitTensor (n + 1) W) ψ
  have hΨ : ‖Ψ‖ = 1 := by
    rw [norm_applyMat_of_mem_unitaryGroup (qubitTensor_mem_unitaryGroup hW), hψ]
  have hre : |(inner ℂ (topBlock Ψ) (botBlock Ψ)).re| ≤ 1 / 2 :=
    (Complex.abs_re_le_norm _).trans (norm_inner_topBlock_botBlock_le_half hΨ)
  have him : |(inner ℂ (topBlock Ψ) (botBlock Ψ)).im| ≤ 1 / 2 :=
    (Complex.abs_im_le_norm _).trans (norm_inner_topBlock_botBlock_le_half hΨ)
  have hdiff : |(inner ℂ (topBlock Ψ) (botBlock Ψ)).re -
      (inner ℂ (topBlock Ψ) (botBlock Ψ)).im| ≤ 1 := by
    calc |(inner ℂ (topBlock Ψ) (botBlock Ψ)).re - (inner ℂ (topBlock Ψ) (botBlock Ψ)).im|
        ≤ |(inner ℂ (topBlock Ψ) (botBlock Ψ)).re| + |(inner ℂ (topBlock Ψ) (botBlock Ψ)).im| :=
          abs_sub _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hre him
      _ = 1 := by norm_num
  have hp0 : 0 ≤ p := hC_law.nonneg
  have hp1 : p ≤ 1 / 3 := hC_law.le_one_third
  have hq0 : 0 ≤ q := hC'_law.nonneg
  have h14p : |1 - 4 * p| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  rw [add_sub_cancel_left]
  simp only [abs_mul, abs_of_nonneg hq0, abs_of_pos (Real.exp_pos _)]
  have hfac_nn : 0 ≤ q * |Real.sin μ| * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) := by positivity
  calc |1 - 4 * p| * q * |Real.sin μ| * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) *
          |(inner ℂ (topBlock Ψ) (botBlock Ψ)).re - (inner ℂ (topBlock Ψ) (botBlock Ψ)).im|
      ≤ |1 - 4 * p| * q * |Real.sin μ| * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) * 1 := by
        gcongr
    _ = |1 - 4 * p| * (q * |Real.sin μ| * Real.exp (-(1 / 2 : ℝ) * τ ^ 2)) := by ring
    _ ≤ 1 * (q * |Real.sin μ| * Real.exp (-(1 / 2 : ℝ) * τ ^ 2)) :=
        mul_le_mul_of_nonneg_right h14p hfac_nn
    _ ≤ 2 * q * |Real.sin μ| * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) := by linarith

/-- **Theorem 2 (Interval Form)** (`\label{thm:W_noise}`, `arXiv:2211.06492`, Section 2.2):
If $W = W_1 \otimes \cdots \otimes W_{n+1}$ has no entangling gates, then under the noise model of
Equations (2) and (3) with $\eta > 0$,
$\tilde{m}(x) \in \eta \cdot [m(x) - \delta, m(x) + \delta]$ where
$\eta = (1 - 4p)(1 - 2q(1 - \cos\mu \cdot e^{-\frac{1}{2}\tau^2}))$ and
$\delta = \frac{2q|\sin\mu| e^{-\frac{1}{2}\tau^2}}{\eta}$. -/
theorem thm_W_noise
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] {n : ℕ}
    (W : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    {ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))} (hψ : ‖ψ‖ = 1)
    (p q μ τ : ℝ)
    (hη : 0 < noiseScale p q μ τ)
    (C C' : Ω → Fin 4) (ε : Ω → ℝ)
    (hC_meas : Measurable C) (hC'_meas : Measurable C') (hε_meas : Measurable ε)
    (hC_law : HasPauliLaw P C p) (hC'_law : HasPauliLaw P C' q)
    (hε_law : MeasureTheory.Measure.map ε P =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (τ ^ 2)))
    (hCC' : ProbabilityTheory.IndepFun C C' P)
    (hCC'ε : ProbabilityTheory.IndepFun (fun ω ↦ (C ω, C' ω)) ε P)
    (U_rest V_rest : Ω → Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hU_rest : ∀ ω k, U_rest ω k ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hV_rest : ∀ ω k, V_rest ω k ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    let m := centeredMeas (Matrix.qubitTensor (n + 1) W) ψ
    let η := noiseScale p q μ τ
    let δ := noiseMargin p q μ τ
    expectedCenteredMeas P
        (fun ω ↦
          applyMat
            (Matrix.qubitTensor (n + 1) (Fin.cons (pauliRotation (C' ω) (μ + ε ω)) (U_rest ω)) *
              Matrix.qubitTensor (n + 1) W *
              Matrix.qubitTensor (n + 1) (Fin.cons (pauliMat (C ω)) (V_rest ω)))
            ψ) ∈
      η • Set.Icc (m - δ) (m + δ) := by
  intro m η δ
  have hadd := thm_W_noise_additive P W hW hψ p q μ τ C C' ε hC_meas hC'_meas hε_meas
    hC_law hC'_law hε_law hCC' hCC'ε U_rest V_rest hU_rest hV_rest
  set mtilde := expectedCenteredMeas P
      (fun ω ↦
        applyMat
          (Matrix.qubitTensor (n + 1) (Fin.cons (pauliRotation (C' ω) (μ + ε ω)) (U_rest ω)) *
            Matrix.qubitTensor (n + 1) W *
            Matrix.qubitTensor (n + 1) (Fin.cons (pauliMat (C ω)) (V_rest ω)))
          ψ)
  refine ⟨mtilde / η, ?_, mul_div_cancel₀ mtilde hη.ne'⟩
  have habs := abs_le.mp hadd
  have hηδ : η * δ = 2 * q * |Real.sin μ| * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) := by
    simp only [δ, noiseMargin]
    exact mul_div_cancel₀ _ hη.ne'
  constructor
  · rw [le_div_iff₀ hη]
    linarith
  · rw [div_le_iff₀ hη]
    linarith

/-- **Counterexample to Theorem 2's interval inclusion when $\eta < 0$** (`arXiv:2211.06492`,
`main.tex:296-301`): for valid interior noise probabilities $p = 7/24 \in (0, 1/3)$,
$q = 1/6 \in (0, 1/3)$, $\mu = \pi/2 \in [-\pi, \pi]$, and $\tau = 1 > 0$, we have
$\eta = -1/9 < 0$ and $\delta = -3 e^{-1/2} < 0$, so the interval
$[m - \delta, m + \delta]$ is empty and $\tilde{m} \notin \eta \cdot [m - \delta, m + \delta]$
for every real $\tilde{m}$ and $m$. -/
theorem thm_W_noise_neg_eta_counterexample (m mtilde : ℝ) :
    let p : ℝ := 7 / 24
    let q : ℝ := 1 / 6
    let μ : ℝ := Real.pi / 2
    let τ : ℝ := 1
    0 < p ∧ p < 1 / 3 ∧ 0 < q ∧ q < 1 / 3 ∧ μ ∈ Set.Icc (-Real.pi) Real.pi ∧
      noiseScale p q μ τ < 0 ∧
      noiseMargin p q μ τ < 0 ∧
      mtilde ∉ noiseScale p q μ τ •
        Set.Icc (m - noiseMargin p q μ τ) (m + noiseMargin p q μ τ) := by
  intro p q μ τ
  have hη : noiseScale p q μ τ = -1 / 9 := by
    simp only [noiseScale, p, q, μ, Real.cos_pi_div_two]
    norm_num
  have hδ : noiseMargin p q μ τ = -3 * Real.exp (-(1 / 2 : ℝ)) := by
    simp only [noiseMargin, hη, q, μ, τ, Real.sin_pi_div_two, abs_one, one_pow, mul_one]
    ring
  have hδ_neg : noiseMargin p q μ τ < 0 := by
    rw [hδ]
    have hexp : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
    linarith
  have hnotmem : mtilde ∉ noiseScale p q μ τ •
      Set.Icc (m - noiseMargin p q μ τ) (m + noiseMargin p q μ τ) := by
    rintro ⟨y, ⟨hy1, hy2⟩, _⟩
    linarith
  refine ⟨by norm_num [p], by norm_num [p], by norm_num [q], by norm_num [q],
    ⟨by dsimp only [μ]; linarith [Real.pi_pos], by dsimp only [μ]; linarith [Real.pi_pos]⟩,
    ?_, hδ_neg, hnotmem⟩
  rw [hη]
  norm_num

/-- **Sign-preservation corollary** (`arXiv:2211.06492`, Section 2.2, line 304):
Whenever $\eta > 0$ and $|m(x)| > \delta$, the corrupted readout $\tilde{m}(x)$ has the exact same
sign as the clean readout $m(x)$. -/
theorem thm_W_noise_sign_preserved
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] {n : ℕ}
    (W : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    {ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))} (hψ : ‖ψ‖ = 1)
    (p q μ τ : ℝ)
    (hη : 0 < noiseScale p q μ τ)
    (hmargin : noiseMargin p q μ τ < |centeredMeas (Matrix.qubitTensor (n + 1) W) ψ|)
    (C C' : Ω → Fin 4) (ε : Ω → ℝ)
    (hC_meas : Measurable C) (hC'_meas : Measurable C') (hε_meas : Measurable ε)
    (hC_law : HasPauliLaw P C p) (hC'_law : HasPauliLaw P C' q)
    (hε_law : MeasureTheory.Measure.map ε P =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (τ ^ 2)))
    (hCC' : ProbabilityTheory.IndepFun C C' P)
    (hCC'ε : ProbabilityTheory.IndepFun (fun ω ↦ (C ω, C' ω)) ε P)
    (U_rest V_rest : Ω → Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hU_rest : ∀ ω k, U_rest ω k ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hV_rest : ∀ ω k, V_rest ω k ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    SignType.sign
        (expectedCenteredMeas P
          (fun ω ↦
            applyMat
              (Matrix.qubitTensor (n + 1) (Fin.cons (pauliRotation (C' ω) (μ + ε ω)) (U_rest ω)) *
                Matrix.qubitTensor (n + 1) W *
                Matrix.qubitTensor (n + 1) (Fin.cons (pauliMat (C ω)) (V_rest ω)))
              ψ)) =
      SignType.sign (centeredMeas (Matrix.qubitTensor (n + 1) W) ψ) := by
  have hmem := thm_W_noise P W hW hψ p q μ τ hη C C' ε hC_meas hC'_meas hε_meas
    hC_law hC'_law hε_law hCC' hCC'ε U_rest V_rest hU_rest hV_rest
  obtain ⟨y, ⟨hy1, hy2⟩, hy_eq⟩ := hmem
  dsimp only [smul_eq_mul] at hy_eq
  rw [← hy_eq]
  set m := centeredMeas (Matrix.qubitTensor (n + 1) W) ψ
  rcases lt_trichotomy m 0 with hm_neg | hm_zero | hm_pos
  · have hy_neg : y < 0 := by
      rw [abs_of_neg hm_neg] at hmargin
      linarith
    have hprod_neg : noiseScale p q μ τ * y < 0 := mul_neg_of_pos_of_neg hη hy_neg
    rw [sign_neg hprod_neg, sign_neg hm_neg]
  · rw [hm_zero, abs_zero] at hmargin
    have hq0 : 0 ≤ q := hC'_law.nonneg
    have hδ_nn : 0 ≤ noiseMargin p q μ τ := by
      unfold noiseMargin
      positivity
    linarith
  · have hy_pos : 0 < y := by
      rw [abs_of_pos hm_pos] at hmargin
      linarith
    have hprod_pos : 0 < noiseScale p q μ τ * y := mul_pos hη hy_pos
    rw [sign_pos hprod_pos, sign_pos hm_pos]

/-- **Zero-mean-shift exact shrinkage formula** (`arXiv:2211.06492`, Section 2.2, line 307):
When $\mu = 0$, the corrupted readout is an exact scalar multiple of the clean readout:
$\tilde{m}(x) = (1 - 4p)\bigl(1 - 2q(1 - e^{-\frac{1}{2}\tau^2})\bigr) m(x)$. -/
theorem thm_W_noise_mu_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] {n : ℕ}
    (W : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    {ψ : EuclideanSpace ℂ (Fin (2 ^ (n + 1)))} (hψ : ‖ψ‖ = 1)
    (p q τ : ℝ)
    (C C' : Ω → Fin 4) (ε : Ω → ℝ)
    (hC_meas : Measurable C) (hC'_meas : Measurable C') (hε_meas : Measurable ε)
    (hC_law : HasPauliLaw P C p) (hC'_law : HasPauliLaw P C' q)
    (hε_law : MeasureTheory.Measure.map ε P =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (τ ^ 2)))
    (hCC' : ProbabilityTheory.IndepFun C C' P)
    (hCC'ε : ProbabilityTheory.IndepFun (fun ω ↦ (C ω, C' ω)) ε P)
    (U_rest V_rest : Ω → Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hU_rest : ∀ ω k, U_rest ω k ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hV_rest : ∀ ω k, V_rest ω k ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    expectedCenteredMeas P
        (fun ω ↦
          applyMat
            (Matrix.qubitTensor (n + 1) (Fin.cons (pauliRotation (C' ω) (0 + ε ω)) (U_rest ω)) *
              Matrix.qubitTensor (n + 1) W *
              Matrix.qubitTensor (n + 1) (Fin.cons (pauliMat (C ω)) (V_rest ω)))
            ψ) =
      (1 - 4 * p) * (1 - 2 * q * (1 - Real.exp (-(1 / 2 : ℝ) * τ ^ 2))) *
        centeredMeas (Matrix.qubitTensor (n + 1) W) ψ := by
  rw [expectedCenteredMeas_exact_formula P W hW hψ p q 0 τ C C' ε hC_meas hC'_meas hε_meas
    hC_law hC'_law hε_law hCC' hCC'ε U_rest V_rest hU_rest hV_rest]
  simp [noiseScale]

/-- Non-degenerate 2-qubit entangled witness jointly satisfying all hypotheses of `thm_W_noise`
and `thm_W_noise_sign_preserved` on `(Fin 4 × Fin 4) × ℝ` with $p = q = 1/8$, $\mu = \pi/6$,
$\tau = 1$, $W = X \otimes Z$, and
$\psi = \frac{1}{\sqrt{10}}|00\rangle + \frac{3}{\sqrt{10}}|11\rangle$. -/
theorem thm_W_noise_witness :
    let P : MeasureTheory.Measure ((Fin 4 × Fin 4) × ℝ) :=
      ((pauliMeasure (1 / 8)).prod (pauliMeasure (1 / 8))).prod
        (ProbabilityTheory.gaussianReal 0 (Real.toNNReal ((1 : ℝ) ^ 2)))
    let W : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![pauliMat 1, pauliMat 3]
    let ψ : EuclideanSpace ℂ (Fin (2 ^ 2)) :=
      WithLp.toLp 2 ![(1 / √(10 : ℝ) : ℂ), 0, 0, (3 / √(10 : ℝ) : ℂ)]
    let C : (Fin 4 × Fin 4) × ℝ → Fin 4 := fun ω ↦ ω.1.1
    let C' : (Fin 4 × Fin 4) × ℝ → Fin 4 := fun ω ↦ ω.1.2
    let ε : (Fin 4 × Fin 4) × ℝ → ℝ := Prod.snd
    let U_rest : (Fin 4 × Fin 4) × ℝ → Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ pauliMat 2
    let V_rest : (Fin 4 × Fin 4) × ℝ → Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ pauliMat 3
    let m := centeredMeas (Matrix.qubitTensor 2 W) ψ
    let η := noiseScale (1 / 8) (1 / 8) (Real.pi / 6) 1
    let δ := noiseMargin (1 / 8) (1 / 8) (Real.pi / 6) 1
    let mtilde := expectedCenteredMeas P
      (fun ω ↦
        applyMat
          (Matrix.qubitTensor 2 (Fin.cons (pauliRotation (C' ω) (Real.pi / 6 + ε ω)) (U_rest ω)) *
            Matrix.qubitTensor 2 W *
            Matrix.qubitTensor 2 (Fin.cons (pauliMat (C ω)) (V_rest ω)))
          ψ)
    MeasureTheory.IsProbabilityMeasure P ∧ (∀ i, W i ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      ‖ψ‖ = 1 ∧ 0 < η ∧ δ < |m| ∧ HasPauliLaw P C (1 / 8) ∧ HasPauliLaw P C' (1 / 8) ∧
      ProbabilityTheory.IndepFun C C' P ∧ ProbabilityTheory.IndepFun (fun ω ↦ (C ω, C' ω)) ε P ∧
      mtilde ∈ η • Set.Icc (m - δ) (m + δ) ∧ SignType.sign mtilde = SignType.sign m := by
  intro P W ψ C C' ε U_rest V_rest m η δ mtilde
  have : MeasureTheory.IsProbabilityMeasure (pauliMeasure (1 / 8)) :=
    isProbabilityMeasure_pauliMeasure (1 / 8) (by norm_num) (by norm_num)
  have hP_prob : MeasureTheory.IsProbabilityMeasure P := inferInstance
  have hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun i ↦ by
    fin_cases i
    · exact pauliMat_mem_unitaryGroup 1
    · exact pauliMat_mem_unitaryGroup 3
  have hψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      change ∑ x : Fin 4, ‖![(1 / √(10 : ℝ) : ℂ), 0, 0, (3 / √(10 : ℝ) : ℂ)] x‖ ^ 2 = 1
      rw [Fin.sum_univ_four]
      simp [div_pow]
      norm_num
    nlinarith [norm_nonneg ψ]
  have hη_gt : (3 / 8 : ℝ) < η := by
    have hprod : 0 < Real.cos (Real.pi / 6) * Real.exp (-(1 / 2 : ℝ) * (1 : ℝ) ^ 2) :=
      mul_pos (by rw [Real.cos_pi_div_six]; positivity) (Real.exp_pos _)
    dsimp only [η, noiseScale]; linarith
  have hη : 0 < η := by linarith
  have hm_val : m = -2 / 5 := by
    have hbot : botBlock (applyMat (Matrix.qubitTensor 2 W) ψ) =
        WithLp.toLp 2 ![(1 / √(10 : ℝ) : ℂ), 0] := by
      rw [qubitTensor_succ_eq_firstQubitKronecker, botBlock_applyMat_firstQubitKronecker]
      have h00 : firstQubitEquiv 1 (0, 0) = 0 := Fin.ext (by rw [firstQubitEquiv_val]; norm_num)
      have h01 : firstQubitEquiv 1 (0, 1) = 1 := Fin.ext (by rw [firstQubitEquiv_val]; norm_num)
      have hZ : Matrix.qubitTensor 1 (fun j : Fin 1 ↦ W j.succ) = pauliMat 3 := by
        ext i j
        have hb : ∀ x : Fin 2, Matrix.bitsEquiv 1 (fun _ : Fin 1 ↦ x) = x := fun x ↦
          Fin.ext (by rw [Matrix.bitsEquiv_val_eq_bitIndex, Matrix.bitIndex_def]; simp)
        conv_lhs => rw [← hb i, ← hb j]
        rw [Matrix.qubitTensor_bitsEquiv_apply, Fin.prod_univ_one]; rfl
      rw [hZ]
      ext k; fin_cases k <;>
        simp [W, ψ, h00, h01, Matrix.mulVec, dotProduct]
    dsimp only [m]
    rw [centeredMeas_eq_sub, measProb_eq_norm_sq_botBlock, hbot, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp
    norm_num
  have hδ_lt : δ < |m| := by
    have hnum : 2 * (1 / 8 : ℝ) * |Real.sin (Real.pi / 6)| *
        Real.exp (-(1 / 2 : ℝ) * (1 : ℝ) ^ 2) < 1 / 8 := by
      rw [Real.sin_pi_div_six, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hexp_lt : Real.exp (-(1 / 2 : ℝ) * (1 : ℝ) ^ 2) < 1 :=
        Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    have hδ_lt_third : δ < 1 / 3 := by dsimp only [δ, noiseMargin]; rw [div_lt_iff₀ hη]; linarith
    rw [hm_val]; norm_num at hδ_lt_third ⊢; linarith
  have hC_law : HasPauliLaw P C (1 / 8) := hasPauliLaw_of_forall fun j ↦ by
    have hpre : C ⁻¹' {j} = ({j} ×ˢ Set.univ) ×ˢ Set.univ := by ext ⟨⟨a, b⟩, e⟩; simp [C]
    rw [hpre, MeasureTheory.measureReal_def, MeasureTheory.Measure.prod_prod,
      MeasureTheory.Measure.prod_prod, MeasureTheory.measure_univ, MeasureTheory.measure_univ,
      mul_one, mul_one, pauliMeasure_singleton, ENNReal.toReal_ofReal]
    fin_cases j <;> simp [pauliProb_zero, pauliProb_one, pauliProb_two, pauliProb_three]; norm_num
  have hC'_law : HasPauliLaw P C' (1 / 8) := hasPauliLaw_of_forall fun j ↦ by
    have hpre : C' ⁻¹' {j} = (Set.univ ×ˢ {j}) ×ˢ Set.univ := by ext ⟨⟨a, b⟩, e⟩; simp [C']
    rw [hpre, MeasureTheory.measureReal_def, MeasureTheory.Measure.prod_prod,
      MeasureTheory.Measure.prod_prod, MeasureTheory.measure_univ, MeasureTheory.measure_univ,
      one_mul, mul_one, pauliMeasure_singleton, ENNReal.toReal_ofReal]
    fin_cases j <;> simp [pauliProb_zero, pauliProb_one, pauliProb_two, pauliProb_three]; norm_num
  have hε_law : MeasureTheory.Measure.map ε P =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal ((1 : ℝ) ^ 2)) := by
    rw [MeasureTheory.Measure.map_snd_prod, MeasureTheory.measure_univ, one_smul]
  have hCC' : ProbabilityTheory.IndepFun C C' P := by
    rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    have h1 : C ⁻¹' s ∩ C' ⁻¹' t = (s ×ˢ t) ×ˢ Set.univ := by ext ⟨⟨a, b⟩, e⟩; simp [C, C']
    have h2 : C ⁻¹' s = (s ×ˢ Set.univ) ×ˢ Set.univ := by ext ⟨⟨a, b⟩, e⟩; simp [C]
    have h3 : C' ⁻¹' t = (Set.univ ×ˢ t) ×ˢ Set.univ := by ext ⟨⟨a, b⟩, e⟩; simp [C']
    rw [h1, h2, h3, MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.prod_prod,
      MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.prod_prod,
      MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.prod_prod,
      MeasureTheory.measure_univ, MeasureTheory.measure_univ]
    simp only [mul_one, one_mul]
  have hCC'ε : ProbabilityTheory.IndepFun (fun ω ↦ (C ω, C' ω)) ε P := by
    rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    have h1 : (fun ω ↦ (C ω, C' ω)) ⁻¹' s ∩ ε ⁻¹' t = s ×ˢ t := by
      ext ⟨⟨a, b⟩, e⟩; simp [C, C', ε]
    have h2 : (fun ω ↦ (C ω, C' ω)) ⁻¹' s = s ×ˢ Set.univ := by ext ⟨⟨a, b⟩, e⟩; simp [C, C']
    have h3 : ε ⁻¹' t = Set.univ ×ˢ t := by ext ⟨⟨a, b⟩, e⟩; simp [ε]
    rw [h1, h2, h3, MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.prod_prod,
      MeasureTheory.Measure.prod_prod, MeasureTheory.measure_univ, MeasureTheory.measure_univ]
    simp only [mul_one, one_mul]
  have hU_rest : ∀ ω k, U_rest ω k ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    fun _ _ ↦ pauliMat_mem_unitaryGroup 2
  have hV_rest : ∀ ω k, V_rest ω k ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    fun _ _ ↦ pauliMat_mem_unitaryGroup 3
  refine ⟨hP_prob, hW, hψ, hη, hδ_lt, hC_law, hC'_law, hCC', hCC'ε,
    thm_W_noise P W hW hψ (1 / 8) (1 / 8) (Real.pi / 6) 1 hη C C' ε
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd
      hC_law hC'_law hε_law hCC' hCC'ε U_rest V_rest hU_rest hV_rest,
    thm_W_noise_sign_preserved P W hW hψ (1 / 8) (1 / 8) (Real.pi / 6) 1 hη hδ_lt C C' ε
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd
      hC_law hC'_law hε_law hCC' hCC'ε U_rest V_rest hU_rest hV_rest⟩

end Theorem2

end Papers.arxiv_2211_06492
