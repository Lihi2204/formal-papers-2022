module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Ide, Masayuki Ohzeki, "Sparse Signal
   Reconstruction with QUBO Formulation in l0-regularized Linear Regression", arXiv:2202.00452,
   https://arxiv.org/abs/2202.00452. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00452.SingleObservation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DOA Steering-Matrix Reduction and Quantization Perturbation Analysis (Sections III.A & IV.A)

This module formalizes the exact mathematical results from Sections III.A (Eqs. (17)–(18)) and
IV.A (Eq. (19)) of Naoki Ide and Masayuki Ohzeki, *"Sparse Signal Reconstruction with QUBO
Formulation in $l_0$-regularized Linear Regression"* (`arXiv:2202.00452`), under standard Lean
axioms:

* **DOA steering-vector array reduction to signed DFT (Eqs. (17)–(18))**:
  `nonuniformAzimuth_sin`, `doaSteeringEntry_eq_signedDftEntry` showing that setting $d = \lambda/2$
  and $\phi_m = \arcsin(2m/M - 1)$ transforms Eq. (17) identically into Eq. (18)
  $a_{nm} = (-1)^n \exp(2 n \pi i m / M)$, unit-modulus property `doaSteeringEntry_norm`, and
  strict monotonicity `nonuniformAzimuth_strictMono`.
* **Nonuniform angular resolution inside $\pm 45^\circ$ (Section III.A, line 198)**:
  `nonuniformAzimuth_resolution_lt_one_deg`, proving that for $M = 160$, every consecutive grid
  step inside $[-\pi/4, \pi/4]$ satisfies $\phi_{m+1} - \phi_m < \pi / 180$ ($< 1^\circ$),
  strictly finer than uniform $1^\circ$ spacing with $M = 180$.
* **Perturbation identity and missing-transpose discrepancy (Section IV.A, Eq. (19))**:
  uniqueness equivalence `unique_minimizer_iff_lossDelta_pos`, general `[RCLike 𝕜]` perturbation
  formula `lossDelta_eq_rclike`, real perturbation formula `lossDelta_eq_real` with the corrected
  transpose $e^T A^T n$, explicit counterexample `counterexample_literalEq19_missing_transpose`
  refuting the paper's literal untranposed $e^T A n$ term on a square $2 \times 2$ matrix,
  quantized noise-shift identity `lossDelta_quantized_noise_shift` ($n \mapsto n + A r$), and
  discretization margin lower bound `quantization_discretization_margin` ($\propto \Delta^2 /
  \gamma_0$ with $\Delta = 2^{-K}$).
-/

public section

namespace Papers.arxiv_2202_00452

open PaperLib

/-! ### 1. DOA steering vectors, signed DFT reduction, and angular resolution (Eqs. (17)–(18)) -/

section DoaSteering

/-- For $0 < M$ and $m < M$, the argument $2 m / M - 1$ lies in $[-1, 1]$. -/
lemma nonuniformAzimuth_arg_mem {M m : ℕ} (hM : 0 < M) (hm : m < M) :
    2 * (m : ℝ) / (M : ℝ) - 1 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hmle : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt hm
  constructor
  · have : 0 ≤ 2 * (m : ℝ) / (M : ℝ) :=
      div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]) (le_of_lt hMpos)
    linarith
  · have : 2 * (m : ℝ) / (M : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hMpos]
      linarith
    linarith

/-- Sine of the nonuniform azimuth angle: $\sin(\phi_m) = 2 m / M - 1$ for $m < M$. -/
theorem nonuniformAzimuth_sin {M m : ℕ} (hM : 0 < M) (hm : m < M) :
    Real.sin (nonuniformAzimuth M m) = 2 * (m : ℝ) / (M : ℝ) - 1 := by
  have hmem := nonuniformAzimuth_arg_mem hM hm
  rw [nonuniformAzimuth_eq, Real.sin_arcsin hmem.1 hmem.2]

/-- **DOA steering-vector reduction to signed DFT (Section III.A, Eqs. (17)–(18))**:
choosing half-wavelength sensor spacing $d = \lambda / 2$ ($\lambda \neq 0$) and the nonuniform
azimuth grid $\phi_m = \arcsin(2m / M - 1)$ ($0 \le m < M$) transforms Eq. (17) identically into
Eq. (18): $a_{n m} = (-1)^n \exp(2 n \pi i m / M)$. -/
theorem doaSteeringEntry_eq_signedDftEntry {M n m : ℕ} (hM : 0 < M) (hm : m < M)
    {lam : ℝ} (hlam : lam ≠ 0) :
    doaSteeringEntry (lam / 2) lam n (nonuniformAzimuth M m) = signedDftEntry M n m := by
  rw [doaSteeringEntry_eq, signedDftEntry_eq, nonuniformAzimuth_sin hM hm]
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * ((lam / 2 : ℝ) : ℂ) / (lam : ℂ)) *
        ((2 * (m : ℝ) / (M : ℝ) - 1 : ℝ) : ℂ) =
      2 * (n : ℂ) * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (M : ℂ)) +
        ((n : ℂ) * (-(Real.pi * Complex.I))) := by
    push_cast
    field_simp [hlamC]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul]
  have hneg : Complex.exp (-(Real.pi * Complex.I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hneg, mul_comm]

/-- Every DOA steering-vector entry has unit modulus $|a_{nm}| = 1$. -/
theorem doaSteeringEntry_norm (d lam : ℝ) (n : ℕ) (φ : ℝ) :
    ‖doaSteeringEntry d lam n φ‖ = 1 := by
  rw [doaSteeringEntry_eq]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * (d : ℂ) / (lam : ℂ)) * (Real.sin φ : ℂ) =
      ((2 * Real.pi * ((n : ℝ) * d / lam) * Real.sin φ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Every signed DFT entry in Eq. (18) has unit modulus. -/
theorem signedDftEntry_norm (M n m : ℕ) : ‖signedDftEntry M n m‖ = 1 := by
  rw [signedDftEntry_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have harg :
      2 * (n : ℂ) * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (M : ℂ)) =
      ((2 * (n : ℝ) * Real.pi * ((m : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- The nonuniform azimuth grid $\phi_m = \arcsin(2m / M - 1)$ is strictly increasing on
$0 \le m_1 < m_2 \le M$. -/
theorem nonuniformAzimuth_strictMono {M m₁ m₂ : ℕ} (hM : 0 < M) (h12 : m₁ < m₂) (h2 : m₂ ≤ M) :
    nonuniformAzimuth M m₁ < nonuniformAzimuth M m₂ := by
  rw [nonuniformAzimuth_eq, nonuniformAzimuth_eq]
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlt : 2 * (m₁ : ℝ) / (M : ℝ) - 1 < 2 * (m₂ : ℝ) / (M : ℝ) - 1 := by
    have hm : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr h12
    have hdiv : 2 * (m₁ : ℝ) / (M : ℝ) < 2 * (m₂ : ℝ) / (M : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hMpos
    linarith
  have hm1 : -1 ≤ 2 * (m₁ : ℝ) / (M : ℝ) - 1 := by
    have : 0 ≤ 2 * (m₁ : ℝ) / (M : ℝ) := div_nonneg (by positivity) (le_of_lt hMpos)
    linarith
  have hm2 : 2 * (m₂ : ℝ) / (M : ℝ) - 1 ≤ 1 := by
    have hle : (m₂ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr h2
    have : 2 * (m₂ : ℝ) / (M : ℝ) ≤ 2 := by rw [div_le_iff₀ hMpos]; linarith
    linarith
  exact Real.strictMonoOn_arcsin ⟨hm1, le_trans (le_of_lt hlt) hm2⟩
    ⟨le_trans hm1 (le_of_lt hlt), hm2⟩ hlt

private lemma arcsin_sub_le_of_abs_le {a b r : ℝ} (hab : a < b) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha : |a| ≤ r) (hb : |b| ≤ r) :
    Real.arcsin b - Real.arcsin a ≤ (b - a) / Real.sqrt (1 - r ^ 2) := by
  have hcont : ContinuousOn Real.arcsin (Set.Icc a b) :=
    Real.continuous_arcsin.continuousOn
  have hderiv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt Real.arcsin (1 / Real.sqrt (1 - x ^ 2)) x := by
    intro x hx
    have hax : a < x := hx.1
    have hxb : x < b := hx.2
    have hxabs : |x| ≤ r := by
      rw [abs_le] at ha hb ⊢
      constructor <;> linarith
    have hxne1 : x ≠ 1 := by
      intro h; rw [h, abs_one] at hxabs; linarith
    have hxnem1 : x ≠ -1 := by
      intro h; rw [h, abs_neg, abs_one] at hxabs; linarith
    exact Real.hasDerivAt_arcsin hxnem1 hxne1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.arcsin
    (fun x ↦ 1 / Real.sqrt (1 - x ^ 2)) hab hcont hderiv
  have hcabs : |c| ≤ r := by
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith [hc.1, hc.2]
  have hcsq : c ^ 2 ≤ r ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg c) hcabs
    simpa only [sq, abs_mul_abs_self] using this
  have hposr : 0 < 1 - r ^ 2 := by nlinarith
  have hsqrt_le : Real.sqrt (1 - r ^ 2) ≤ Real.sqrt (1 - c ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr hposr
  have hinv_le : 1 / Real.sqrt (1 - c ^ 2) ≤ 1 / Real.sqrt (1 - r ^ 2) :=
    one_div_le_one_div_of_le hsqrt_pos hsqrt_le
  have hba : 0 < b - a := by linarith
  have heq : Real.arcsin b - Real.arcsin a = (b - a) * (1 / Real.sqrt (1 - c ^ 2)) := by
    have hba_ne : b - a ≠ 0 := ne_of_gt hba
    field_simp [hba_ne] at hslope ⊢
    linarith
  rw [heq]
  have hmul := mul_le_mul_of_nonneg_left hinv_le (le_of_lt hba)
  simpa only [mul_one_div] using hmul

private lemma arcsin_56_sub_55_lt_one_deg :
    Real.arcsin ((56 : ℝ) / 80) - Real.arcsin ((55 : ℝ) / 80) < Real.pi / 180 := by
  have h1 : Real.arcsin ((111 : ℝ) / 160) - Real.arcsin ((55 : ℝ) / 80) ≤
      ((1 : ℝ) / 160) / Real.sqrt (1 - ((111 : ℝ) / 160) ^ 2) := by
    have h := arcsin_sub_le_of_abs_le (a := (55 : ℝ) / 80) (b := (111 : ℝ) / 160)
      (r := (111 : ℝ) / 160) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hsub : (111 : ℝ) / 160 - (55 : ℝ) / 80 = 1 / 160 := by norm_num
    rwa [hsub] at h
  have h2 : Real.arcsin ((56 : ℝ) / 80) - Real.arcsin ((111 : ℝ) / 160) ≤
      ((1 : ℝ) / 160) / Real.sqrt (1 - ((56 : ℝ) / 80) ^ 2) := by
    have h := arcsin_sub_le_of_abs_le (a := (111 : ℝ) / 160) (b := (56 : ℝ) / 80)
      (r := (56 : ℝ) / 80) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hsub : (56 : ℝ) / 80 - (111 : ℝ) / 160 = 1 / 160 := by norm_num
    rwa [hsub] at h
  have hb1 : ((1 : ℝ) / 160) / Real.sqrt (1 - ((111 : ℝ) / 160) ^ 2) < 868 / 100000 := by
    have hspos : 0 < Real.sqrt (1 - ((111 : ℝ) / 160) ^ 2) :=
      Real.sqrt_pos.mpr (by norm_num)
    rw [div_lt_iff₀ hspos]
    have hsq : ((1 : ℝ) / 160) ^ 2 < ((868 / 100000 : ℝ) *
        Real.sqrt (1 - ((111 : ℝ) / 160) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [mul_pos (by norm_num : (0 : ℝ) < 868 / 100000) hspos]
  have hb2 : ((1 : ℝ) / 160) / Real.sqrt (1 - ((56 : ℝ) / 80) ^ 2) < 876 / 100000 := by
    have hspos : 0 < Real.sqrt (1 - ((56 : ℝ) / 80) ^ 2) :=
      Real.sqrt_pos.mpr (by norm_num)
    rw [div_lt_iff₀ hspos]
    have hsq : ((1 : ℝ) / 160) ^ 2 < ((876 / 100000 : ℝ) *
        Real.sqrt (1 - ((56 : ℝ) / 80) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [mul_pos (by norm_num : (0 : ℝ) < 876 / 100000) hspos]
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  linarith

/-- **Nonuniform angular resolution inside $\pm 45^\circ$ (Section III.A, line 198)**:
for $M = 160$, every consecutive grid interval $[\phi_m, \phi_{m+1}] \subseteq [-\pi/4, \pi/4]$
has angular resolution strictly less than $1^\circ$ ($\pi / 180$ radians), finer than the uniform
$1^\circ$ spacing with $M = 180$. -/
theorem nonuniformAzimuth_resolution_lt_one_deg {m : ℕ} (hm : m + 1 < 160)
    (hlo : -(Real.pi / 4) ≤ nonuniformAzimuth 160 m)
    (hhi : nonuniformAzimuth 160 (m + 1) ≤ Real.pi / 4) :
    nonuniformAzimuth 160 (m + 1) - nonuniformAzimuth 160 m < Real.pi / 180 := by
  have hm_ge : 24 ≤ m := by
    by_contra hlt
    have hm23 : m ≤ 23 := by omega
    have harg : 2 * (m : ℝ) / (160 : ℝ) - 1 ≤ -(57 : ℝ) / 80 := by
      have hmR : (m : ℝ) ≤ 23 := Nat.cast_le.mpr hm23
      linarith
    have hsin_le : Real.sin (nonuniformAzimuth 160 m) ≤ -(57 : ℝ) / 80 := by
      rw [nonuniformAzimuth_sin (by omega) (by omega)]
      exact harg
    have hsin_ge : Real.sin (-(Real.pi / 4)) ≤ Real.sin (nonuniformAzimuth 160 m) := by
      refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ hlo
      · linarith [Real.pi_pos]
      · rw [nonuniformAzimuth_eq]; exact Real.arcsin_le_pi_div_two _
    rw [Real.sin_neg, Real.sin_pi_div_four] at hsin_ge
    have hsq : (Real.sqrt 2 / 2) ^ 2 < ((57 : ℝ) / 80) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [show (0 : ℝ) < Real.sqrt 2 / 2 by positivity]
  have hm_le : m ≤ 135 := by
    by_contra hgt
    have hm136 : 136 ≤ m := by omega
    have harg : (57 : ℝ) / 80 ≤ 2 * ((m + 1 : ℕ) : ℝ) / (160 : ℝ) - 1 := by
      have hmR : (136 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm136
      push_cast
      linarith
    have hsin_ge : (57 : ℝ) / 80 ≤ Real.sin (nonuniformAzimuth 160 (m + 1)) := by
      rw [nonuniformAzimuth_sin (by omega) hm]
      exact harg
    have hsin_le : Real.sin (nonuniformAzimuth 160 (m + 1)) ≤ Real.sin (Real.pi / 4) := by
      refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ hhi
      · rw [nonuniformAzimuth_eq]; exact Real.neg_pi_div_two_le_arcsin _
      · linarith [Real.pi_pos]
    rw [Real.sin_pi_div_four] at hsin_le
    have hsq : (Real.sqrt 2 / 2) ^ 2 < ((57 : ℝ) / 80) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [show (0 : ℝ) < Real.sqrt 2 / 2 by positivity]
  by_cases hm24 : m = 24
  · subst hm24
    rw [nonuniformAzimuth_eq, nonuniformAzimuth_eq]
    have h1 : (2 * ((24 + 1 : ℕ) : ℝ) / ((160 : ℕ) : ℝ) - 1) = -((55 : ℝ) / 80) := by norm_num
    have h2 : (2 * ((24 : ℕ) : ℝ) / ((160 : ℕ) : ℝ) - 1) = -((56 : ℝ) / 80) := by norm_num
    rw [h1, h2, Real.arcsin_neg, Real.arcsin_neg]
    linarith [arcsin_56_sub_55_lt_one_deg]
  · by_cases hm135 : m = 135
    · subst hm135
      rw [nonuniformAzimuth_eq, nonuniformAzimuth_eq]
      have h1 : (2 * ((135 + 1 : ℕ) : ℝ) / ((160 : ℕ) : ℝ) - 1) = (56 : ℝ) / 80 := by norm_num
      have h2 : (2 * ((135 : ℕ) : ℝ) / ((160 : ℕ) : ℝ) - 1) = (55 : ℝ) / 80 := by norm_num
      rw [h1, h2]
      exact arcsin_56_sub_55_lt_one_deg
    · have hm_mid1 : 25 ≤ m := by omega
      have hm_mid2 : m ≤ 134 := by omega
      rw [nonuniformAzimuth_eq, nonuniformAzimuth_eq]
      have ha_abs : |2 * (m : ℝ) / (160 : ℝ) - 1| ≤ (55 : ℝ) / 80 := by
        rw [abs_le]
        have h1 : (25 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_mid1
        have h2 : (m : ℝ) ≤ 134 := Nat.cast_le.mpr hm_mid2
        constructor <;> linarith
      have hb_abs : |2 * ((m + 1 : ℕ) : ℝ) / (160 : ℝ) - 1| ≤ (55 : ℝ) / 80 := by
        rw [abs_le]
        have h1 : (25 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_mid1
        have h2 : (m : ℝ) ≤ 134 := Nat.cast_le.mpr hm_mid2
        push_cast
        constructor <;> linarith
      have hlt_ab : 2 * (m : ℝ) / (160 : ℝ) - 1 < 2 * ((m + 1 : ℕ) : ℝ) / (160 : ℝ) - 1 := by
        push_cast; linarith
      have hstep := arcsin_sub_le_of_abs_le hlt_ab (by norm_num) (by norm_num) ha_abs hb_abs
      have hdiff : (2 * ((m + 1 : ℕ) : ℝ) / (160 : ℝ) - 1) - (2 * (m : ℝ) / (160 : ℝ) - 1) =
          1 / 80 := by push_cast; ring
      rw [hdiff] at hstep
      have hbound : ((1 : ℝ) / 80) / Real.sqrt (1 - ((55 : ℝ) / 80) ^ 2) < 3.1415 / 180 := by
        have hspos : 0 < Real.sqrt (1 - ((55 : ℝ) / 80) ^ 2) :=
          Real.sqrt_pos.mpr (by norm_num)
        rw [div_lt_iff₀ hspos]
        have hsq : ((1 : ℝ) / 80) ^ 2 < ((3.1415 / 180 : ℝ) *
            Real.sqrt (1 - ((55 : ℝ) / 80) ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        nlinarith [mul_pos (by norm_num : (0 : ℝ) < 3.1415 / 180) hspos]
      have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      linarith

end DoaSteering

/-! ### 2. Perturbation identity (Eq. (19)) and quantization margin (Section IV.A) -/

section PerturbationAnalysis

/-- Unique global optimality of $z$ for $L_0$ is equivalent to $\delta(s) = L_0(s) - L_0(z) > 0$
for all $s \neq z$ (Section IV.A, line 259). -/
theorem unique_minimizer_iff_lossDelta_pos {N M : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N) (Fin M) 𝕜) (x : Fin N → 𝕜) (γ₀ : ℝ) (z : Fin M → 𝕜) :
    (∀ s : Fin M → 𝕜, s ≠ z → l0RegObj A x γ₀ z < l0RegObj A x γ₀ s) ↔
      ∀ s : Fin M → 𝕜, s ≠ z → 0 < lossDelta A x γ₀ z s := by
  constructor <;> intro h s hne
  · rw [lossDelta_eq]; linarith [h s hne]
  · have := h s hne; rw [lossDelta_eq] at this; linarith

/-- **General `[RCLike 𝕜]` perturbation identity (Section IV.A, Eq. (19))**:
for noisy observation $x = A z + n$, error $e = s - z$, and $\gamma_0 \neq 0$,
$$L_0(s) - L_0(z) = \frac{1}{2\gamma_0}\|A e\|_2^2 + (\|e + z\|_0 - \|z\|_0) -
\frac{1}{\gamma_0} \sum_{r=1}^N \mathrm{Re}(\overline{(A e)_r}\, n_r).$$ -/
theorem lossDelta_eq_rclike {N M : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N) (Fin M) 𝕜) (z s : Fin M → 𝕜) (n : Fin N → 𝕜)
    {γ₀ : ℝ} (hγ : γ₀ ≠ 0) :
    let e := s - z
    lossDelta A (A.mulVec z + n) γ₀ z s =
      (1 / (2 * γ₀)) * vecL2Sq (A.mulVec e) + ((vecL0 (e + z) : ℝ) - (vecL0 z : ℝ)) -
        (1 / γ₀) * ∑ r : Fin N, RCLike.re (star (A.mulVec e r) * n r) := by
  intro e
  rw [lossDelta_eq, l0RegObj_eq, l0RegObj_eq]
  have hez : e + z = s := sub_add_cancel s z
  have hres_z : A.mulVec z + n - A.mulVec z = n := add_sub_cancel_left (A.mulVec z) n
  have hres_s : A.mulVec z + n - A.mulVec s = n - A.mulVec e := by
    ext r
    simp only [e, Pi.add_apply, Pi.sub_apply, Matrix.mulVec_sub]
    ring
  have hsq : vecL2Sq (n - A.mulVec e) - vecL2Sq n =
      vecL2Sq (A.mulVec e) - 2 * ∑ r : Fin N, RCLike.re (star (A.mulVec e r) * n r) := by
    rw [vecL2Sq_eq_sum, vecL2Sq_eq_sum, vecL2Sq_eq_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let a := A.mulVec e r
    let b := n r
    have hnorm_sub : ‖b - a‖ ^ 2 = RCLike.re (star (b - a) * (b - a)) := by
      rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hnorm_b : ‖b‖ ^ 2 = RCLike.re (star b * b) := by
      rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hnorm_a : ‖a‖ ^ 2 = RCLike.re (star a * a) := by
      rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hsym : RCLike.re (star b * a) = RCLike.re (star a * b) := by
      have hc : starRingEnd 𝕜 (star a * b) = star b * a := by
        rw [← RCLike.star_def, star_mul, star_star]
      rw [← hc, RCLike.conj_re]
    have hsub : (n - A.mulVec e) r = b - a := rfl
    rw [hsub, hnorm_sub, hnorm_b, hnorm_a, star_sub, sub_mul, mul_sub, mul_sub,
      map_sub, map_sub, map_sub, hsym]
    ring
  rw [hez, hres_z, hres_s]
  have hdiv : (1 / (2 * γ₀)) * (2 * ∑ r : Fin N, RCLike.re (star (A.mulVec e r) * n r)) =
      (1 / γ₀) * ∑ r : Fin N, RCLike.re (star (A.mulVec e r) * n r) := by
    field_simp [hγ]
  have hmul : (1 / (2 * γ₀)) * vecL2Sq (n - A.mulVec e) - (1 / (2 * γ₀)) * vecL2Sq n =
      (1 / (2 * γ₀)) * vecL2Sq (A.mulVec e) -
        (1 / γ₀) * ∑ r : Fin N, RCLike.re (star (A.mulVec e r) * n r) := by
    rw [← mul_sub, hsq, mul_sub, hdiv]
  linarith

/-- **Real perturbation identity (repaired Eq. (19) with transpose $A^T$)**:
for real observation $x = A z + n$, error $e = s - z$, and $\gamma_0 \neq 0$,
$$\delta = L_0(s) - L_0(z) = \frac{1}{2\gamma_0}\|A e\|_2^2 + (\|e + z\|_0 - \|z\|_0) -
\frac{1}{\gamma_0} e^T A^T n.$$ -/
theorem lossDelta_eq_real {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (z s : Fin M → ℝ) (n : Fin N → ℝ) {γ₀ : ℝ} (hγ : γ₀ ≠ 0) :
    let e := s - z
    lossDelta A (A.mulVec z + n) γ₀ z s =
      (1 / (2 * γ₀)) * Matrix.vecL2NormSq (A.mulVec e) + ((vecL0 (e + z) : ℝ) - (vecL0 z : ℝ)) -
        (1 / γ₀) * dotProduct e (A.transpose.mulVec n) := by
  intro e
  have h := lossDelta_eq_rclike A z s n hγ
  dsimp only at h
  rw [h, vecL2Sq_eq_vecL2NormSq]
  have hdot : ∑ r : Fin N, RCLike.re (star (A.mulVec e r) * n r) =
      dotProduct e (A.transpose.mulVec n) := by
    have h1 : ∑ r : Fin N, RCLike.re (star (A.mulVec e r) * n r) = dotProduct (A.mulVec e) n := by
      simp [dotProduct]
    rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hdot]

/-- **Counterexample to the literal untranposed $e^T A n$ term in Eq. (19) (Section IV.A,
line 262)**: even for a square invertible $2 \times 2$ real matrix $A$ (where $e^T A n$ is
dimensionally well-typed), omitting the transpose on $A$ yields the wrong perturbation value. -/
theorem counterexample_literalEq19_missing_transpose :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (z s n : Fin 2 → ℝ),
      let e := s - z
      A.det ≠ 0 ∧
      lossDelta A (A.mulVec z + n) 1 z s ≠
        (1 / (2 * (1 : ℝ))) * Matrix.vecL2NormSq (A.mulVec e) +
          ((vecL0 (e + z) : ℝ) - (vecL0 z : ℝ)) - (1 / (1 : ℝ)) * dotProduct e (A.mulVec n) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 ≤ j.1 then 1 else 0
  let z : Fin 2 → ℝ := 0
  let s : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let n : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  refine ⟨A, z, s, n, ?_, ?_⟩
  · simp [A, Matrix.det_fin_two]
  · rw [lossDelta_eq_real A z s n one_ne_zero]
    have h1 : dotProduct (s - z) (A.transpose.mulVec n) = 0 := by
      simp [A, z, s, n, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h2 : dotProduct (s - z) (A.mulVec n) = 1 := by
      simp [A, z, s, n, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [h1, h2]
    intro heq
    linarith

/-- **Quantized noise-shift identity (Section IV.A, line 265)**: decomposing the true signal as
$z = q + r$ (quantized representation $q$ plus quantization error $r$), the observation
$x = A z + n = A q + (n + A r)$ obeys Eq. (19) around $q$ with effective noise $n + A r$. -/
theorem lossDelta_quantized_noise_shift {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (q r s : Fin M → ℝ) (n : Fin N → ℝ) {γ₀ : ℝ} (hγ : γ₀ ≠ 0) :
    let e := s - q
    lossDelta A (A.mulVec (q + r) + n) γ₀ q s =
      (1 / (2 * γ₀)) * Matrix.vecL2NormSq (A.mulVec e) + ((vecL0 (e + q) : ℝ) - (vecL0 q : ℝ)) -
        (1 / γ₀) * dotProduct e (A.transpose.mulVec (n + A.mulVec r)) := by
  have hobs : A.mulVec (q + r) + n = A.mulVec q + (n + A.mulVec r) := by
    rw [Matrix.mulVec_add]
    ext i
    simp only [Pi.add_apply]
    ring
  rw [hobs]
  exact lossDelta_eq_real A q s (n + A.mulVec r) hγ

/-- **Quantization discretization margin (Section IV.A, line 265)**: any two distinct $K$-bit
quantized vectors $s = B_s w \neq B_q w = q$ (for unsigned or signed weights, with grid width
$\Delta = 2^{-K}$) satisfy $\|s - q\|_2^2 \ge \Delta^2$; consequently, whenever $A$ satisfies a
lower coherence/singular-value bound $\|A(s - q)\|_2^2 \ge c^2 \|s - q\|_2^2$ and $\gamma_0 > 0$,
the quadratic bias term in Eq. (19) enjoys the positive margin
$\frac{1}{2\gamma_0}\|A(s - q)\|_2^2 \ge \frac{c^2 \Delta^2}{2\gamma_0}$. -/
theorem quantization_discretization_margin {N M K : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    {w : Fin K → ℝ} (hw : ∀ k : Fin K, |w k| = (2 : ℝ)⁻¹ ^ (k.1 + 1))
    {Bs Bq : Matrix (Fin M) (Fin K) ℝ} (hBs : IsBinaryMat Bs) (hBq : IsBinaryMat Bq)
    (hne : Bs.mulVec w ≠ Bq.mulVec w) {c γ₀ : ℝ} (hγ : 0 < γ₀)
    (hcoer : c ^ 2 * Matrix.vecL2NormSq (Bs.mulVec w - Bq.mulVec w) ≤
      Matrix.vecL2NormSq (A.mulVec (Bs.mulVec w - Bq.mulVec w))) :
    c ^ 2 * ((2 : ℝ)⁻¹ ^ K) ^ 2 / (2 * γ₀) ≤
      (1 / (2 * γ₀)) * Matrix.vecL2NormSq (A.mulVec (Bs.mulVec w - Bq.mulVec w)) := by
  have hex : ∃ i : Fin M, Bs.mulVec w i ≠ Bq.mulVec w i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hrow_ne : Bs i₀ ≠ Bq i₀ := by
    intro heq
    apply hi₀
    simp [Matrix.mulVec, heq]
  have hgap : (2 : ℝ)⁻¹ ^ K ≤ |Bs.mulVec w i₀ - Bq.mulVec w i₀| := by
    simpa [Matrix.mulVec] using abs_dotProduct_sub_ge_of_binary_weights hw
      (isBinary_iff.mpr fun k ↦ (isBinaryMat_iff.mp hBs) i₀ k)
      (isBinary_iff.mpr fun k ↦ (isBinaryMat_iff.mp hBq) i₀ k) hrow_ne
  have hsq_coord : ((2 : ℝ)⁻¹ ^ K) ^ 2 ≤ (Bs.mulVec w i₀ - Bq.mulVec w i₀) ^ 2 := by
    have h1 := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ K) hgap
    simpa only [sq, abs_mul_abs_self] using h1
  have hnorm_ge : ((2 : ℝ)⁻¹ ^ K) ^ 2 ≤ Matrix.vecL2NormSq (Bs.mulVec w - Bq.mulVec w) := by
    rw [Matrix.vecL2NormSq_def]
    refine hsq_coord.trans (Finset.single_le_sum (f := fun i : Fin M ↦
      (Bs.mulVec w i - Bq.mulVec w i) ^ 2) (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  have hmul : c ^ 2 * ((2 : ℝ)⁻¹ ^ K) ^ 2 ≤
      Matrix.vecL2NormSq (A.mulVec (Bs.mulVec w - Bq.mulVec w)) :=
    (mul_le_mul_of_nonneg_left hnorm_ge (sq_nonneg c)).trans hcoer
  rw [div_eq_mul_inv, one_div, mul_comm (2 * γ₀)⁻¹]
  exact mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (by linarith))

end PerturbationAnalysis

end Papers.arxiv_2202_00452
