module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Menghuai Xu, Jiang Zhu, Jun Fang, Ning
   Zhang, Zhiwei Xu, "CFAR based NOMP for Line Spectral Estimation and Detection",
   arXiv:2210.10302 (v1), https://arxiv.org/abs/2210.10302. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10302.DFTAndCFAR
public import PaperLib.Probability.MarcumQ.Basic
public import Mathlib.Probability.ConditionalProbability
import PaperLib.Probability.MarcumQ.ComplexGaussian
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Single- and Multi-Target Detection Probability Analysis (`arXiv:2210.10302v1`)

This module formalizes the Section III-A detection probability analysis for single and multiple
line-spectral targets under normalized multidimensional DFT processing and CA-CFAR thresholding
from Menghuai Xu, Jiang Zhu, Jun Fang, Ning Zhang, and Zhiwei Xu, *CFAR based NOMP for Line
Spectral Estimation and Detection* (`arXiv:2210.10302v1`), proved in Lean with standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2210_10302.dftGridFreq`,
  `Papers.arxiv_2210_10302.exists_dftGridFreq_wrapAroundDist_le`: DFT frequency grid points and
  existence of a nearest grid frequency within wrap-around distance $\pi / P$.
- `Papers.arxiv_2210_10302.dirichletAttenuation1D`,
  `Papers.arxiv_2210_10302.dirichletAttenuation`,
  `Papers.arxiv_2210_10302.dirichletAttenuation1D_eq_sin_div`,
  `Papers.arxiv_2210_10302.norm_dirichletAttenuation1D_le_one`,
  `Papers.arxiv_2210_10302.norm_dirichletAttenuation_le_one`,
  `Papers.arxiv_2210_10302.normalizedDFT_singleSinusoid_apply`: coherent straddling attenuation
  factor $\beta_{\hat{\mathbf{n}}}$, Dirichlet kernel formula, unit modulus bound, and single-target
  DFT bin decomposition.
- `Papers.arxiv_2210_10302.hasLaw_singleSinusoid_normalizedDFT`,
  `Papers.arxiv_2210_10302.condDetectionProb`,
  `Papers.arxiv_2210_10302.prob_normSq_gt_of_singleSinusoid`: proper complex Gaussian spectrum
  distribution under a single sinusoid in AWGN and conditional detection probability
  $\mathrm{P}_{\mathrm{D}}(\hat{T})$ via `ProbabilityTheory.marcumQ1`.
- `Papers.arxiv_2210_10302.avgDetectionProb`, `Papers.arxiv_2210_10302.avgDetectionProbDB`,
  `Papers.arxiv_2210_10302.avgDetectionProb_nonneg`,
  `Papers.arxiv_2210_10302.avgDetectionProb_le_one`,
  `Papers.arxiv_2210_10302.integral_condDetectionProb_eq_avgDetectionProb`,
  `Papers.arxiv_2210_10302.avgDetectionProbDB_integratedSNR`: average single-target detection
  probability $\bar{\mathrm{P}}_{\mathrm{D}}$ and exact $\sigma^2$-invariance via the substitution
  $T = \hat{T} / \sigma^2$.
- `Papers.arxiv_2210_10302.prob_iInter_eq_prod_cond`,
  `Papers.arxiv_2210_10302.multiTargetDetectionUpperBound`,
  `Papers.arxiv_2210_10302.prob_iInter_le_prod_upper`: chain rule of conditional probability and
  product upper bound $\bar{\mathrm{P}}_{\mathrm{all}}^{\mathrm{upper}}$ for $K$ targets.

## Source correspondence

- `single12.tex` (`arXiv:2210.10302v1`), Section III-A
  (`\label{detdesign}`):
  - Nearest DFT grid point (`eq. (38)`): `dftGridFreq`, `exists_dftGridFreq_wrapAroundDist_le`.
  - Coherent attenuation $\beta_{\hat{\mathbf{n}}}$ (`eq. (39)`): `dirichletAttenuation1D`,
    `dirichletAttenuation`, `dirichletAttenuation1D_eq_sin_div`,
    `norm_dirichletAttenuation1D_le_one`, `norm_dirichletAttenuation_le_one`,
    `normalizedDFT_singleSinusoid_apply`.
  - Conditional detection probability (`\label{PD of T}`, `eq. (40)`):
    `hasLaw_singleSinusoid_normalizedDFT`, `condDetectionProb`, `prob_normSq_gt_of_singleSinusoid`.
  - Average detection probability (`\label{the average detection probability}`,
    `\label{the barPD integral}`, `eqs. (41)–(42)`): `avgDetectionProb`, `avgDetectionProbDB`,
    `avgDetectionProb_nonneg`, `avgDetectionProb_le_one`,
    `integral_condDetectionProb_eq_avgDetectionProb`, `avgDetectionProbDB_integratedSNR`.
  - Multi-target detection probability (`\label{AllTargetsDetected}`,
    `\label{AllTargetsDetectedupperbound}`, `eqs. (43)–(44)`): `prob_iInter_eq_prod_cond`,
    `multiTargetDetectionUpperBound`, `prob_iInter_le_prod_upper`.
-/

@[expose] public section

namespace Papers.arxiv_2210_10302

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder ENNReal Nat

section NearestDFTGrid

/-- One-dimensional DFT grid angular frequency $\bar{\omega}_n = 2 \pi n / P$ for
$n \in \{0, \dots, P - 1\}$. -/
noncomputable def dftGridFreq (P : ℕ) (n : Fin P) : ℝ :=
  2 * Real.pi * (n : ℝ) / (P : ℝ)

theorem dftGridFreq_def (P : ℕ) (n : Fin P) :
    dftGridFreq P n = 2 * Real.pi * (n : ℝ) / (P : ℝ) :=
  rfl

/-- For any positive DFT length $P > 0$ and any angular frequency $\omega \in \mathbb{R}$, there
exists a DFT grid index $n \in \{0, \dots, P - 1\}$ whose wrap-around distance to $\omega$ is at
most $\pi / P$. -/
theorem exists_dftGridFreq_wrapAroundDist_le {P : ℕ} (hP : 0 < P) (ω : ℝ) :
    ∃ n : Fin P, wrapAroundDist ω (dftGridFreq P n) ≤ Real.pi / P := by
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let u : ℝ := (P : ℝ) * ω / (2 * Real.pi)
  let k : ℤ := Int.floor (u + 1 / 2)
  have hk_le : (k : ℝ) ≤ u + 1 / 2 := Int.floor_le (u + 1 / 2)
  have hlt_k : u + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (u + 1 / 2)
  have habs_ku : |(k : ℝ) - u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hP_int : (0 : ℤ) < P := Int.natCast_pos.mpr hP
  let q : ℤ := k / (P : ℤ)
  let r : ℤ := k % (P : ℤ)
  have hr_nn : 0 ≤ r := Int.emod_nonneg k hP_int.ne'
  have hr_lt : r < P := Int.emod_lt_of_pos k hP_int
  let n : Fin P := ⟨r.toNat, by omega⟩
  refine ⟨n, ?_⟩
  have hn_int : (n : ℤ) = r := Int.toNat_of_nonneg hr_nn
  have hk_int : k = (n : ℤ) + q * (P : ℤ) := by
    have hdiv := Int.emod_add_mul_ediv k (P : ℤ)
    dsimp [q, r]
    linarith
  have hk_real : (k : ℝ) = (n : ℝ) + (q : ℝ) * (P : ℝ) := by exact_mod_cast hk_int
  have hdiff : dftGridFreq P n - ω + 2 * Real.pi * (q : ℝ) =
      (2 * Real.pi / (P : ℝ)) * ((k : ℝ) - u) := by
    rw [dftGridFreq_def, hk_real]
    dsimp [u]
    field_simp [hP_pos.ne', h2pi_ne]
    ring
  calc
    wrapAroundDist ω (dftGridFreq P n)
        ≤ |dftGridFreq P n - ω + 2 * Real.pi * (q : ℝ)| :=
          wrapAroundDist_le_abs_add_two_pi_mul ω (dftGridFreq P n) q
    _ = |(2 * Real.pi / (P : ℝ)) * ((k : ℝ) - u)| := by rw [hdiff]
    _ = (2 * Real.pi / (P : ℝ)) * |(k : ℝ) - u| := by
          rw [abs_mul, abs_of_pos (by positivity)]
    _ ≤ (2 * Real.pi / (P : ℝ)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left habs_ku (by positivity)
    _ = Real.pi / (P : ℝ) := by ring

end NearestDFTGrid

section DirichletAttenuation

/-- One-dimensional coherent DFT attenuation factor
$\frac{1}{P} \sum_{p=0}^{P-1} e^{\mathrm{j} p \theta}$ for frequency offset
$\theta \in \mathbb{R}$. -/
noncomputable def dirichletAttenuation1D (P : ℕ) (θ : ℝ) : ℂ :=
  ((P : ℂ)⁻¹) * ∑ p : Fin P, Complex.exp (Complex.I * (p : ℂ) * (θ : ℂ))

theorem dirichletAttenuation1D_def (P : ℕ) (θ : ℝ) :
    dirichletAttenuation1D P θ =
      ((P : ℂ)⁻¹) * ∑ p : Fin P, Complex.exp (Complex.I * (p : ℂ) * (θ : ℂ)) :=
  rfl

/-- Multidimensional coherent DFT attenuation factor
$\beta_{\hat{\mathbf{n}}} = \prod_{d=0}^{D-1}
\mathrm{dirichletAttenuation1D}(N_d, \omega_d - \bar{\omega}_{\hat{n}_d})$. -/
noncomputable def dirichletAttenuation {D : ℕ} (N : Fin D → ℕ) (ω : Fin D → ℝ)
    (nHat : ∀ d : Fin D, Fin (N d)) : ℂ :=
  ∏ d : Fin D, dirichletAttenuation1D (N d) (ω d - dftGridFreq (N d) (nHat d))

theorem dirichletAttenuation_def {D : ℕ} (N : Fin D → ℕ) (ω : Fin D → ℝ)
    (nHat : ∀ d : Fin D, Fin (N d)) :
    dirichletAttenuation N ω nHat =
      ∏ d : Fin D, dirichletAttenuation1D (N d) (ω d - dftGridFreq (N d) (nHat d)) :=
  rfl

private lemma one_sub_exp_I_mul (t : ℝ) :
    1 - Complex.exp (Complex.I * (t : ℂ)) =
      -(2 * Complex.I * (Real.sin (t / 2) : ℂ)) *
        Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) := by
  let w : ℂ := ((t / 2 : ℝ) : ℂ) * Complex.I
  have hw1 : Complex.exp w = (Real.cos (t / 2) : ℂ) + (Real.sin (t / 2) : ℂ) * Complex.I := by
    simpa [w] using (Complex.cos_add_sin_I ((t / 2 : ℝ) : ℂ)).symm
  have hw2 : Complex.exp (-w) =
      (Real.cos (t / 2) : ℂ) - (Real.sin (t / 2) : ℂ) * Complex.I := by
    simpa [w, neg_mul, sub_eq_add_neg] using (Complex.cos_add_sin_I ((-(t / 2) : ℝ) : ℂ)).symm
  have hmul : 2 * Complex.I * (Real.sin (t / 2) : ℂ) = Complex.exp w - Complex.exp (-w) := by
    rw [hw1, hw2]
    ring
  have hw_eq : Complex.I * ((t / 2 : ℝ) : ℂ) = w := by simp [w, mul_comm]
  have hw_add : w + w = Complex.I * (t : ℂ) := by
    dsimp [w]
    push_cast
    ring
  rw [hw_eq, hmul, neg_mul, sub_mul, ← Complex.exp_add, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, hw_add]
  ring

/-- Closed-form Dirichlet kernel representation of `dirichletAttenuation1D P θ` when $P > 0$ and
$\sin(\theta / 2) \neq 0$. -/
theorem dirichletAttenuation1D_eq_sin_div {P : ℕ} (hP : 0 < P) {θ : ℝ}
    (hθ : Real.sin (θ / 2) ≠ 0) :
    dirichletAttenuation1D P θ =
      Complex.exp (Complex.I * (((P : ℝ) - 1) * θ / 2)) *
        ((Real.sin ((P : ℝ) * θ / 2) / ((P : ℝ) * Real.sin (θ / 2)) : ℝ) : ℂ) := by
  let ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hterm (p : ℕ) : Complex.exp (Complex.I * (p : ℂ) * (θ : ℂ)) = ζ ^ p := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hsum_eq : ∑ p : Fin P, Complex.exp (Complex.I * (p : ℂ) * (θ : ℂ)) =
      ∑ p ∈ Finset.range P, ζ ^ p := by
    rw [Fin.sum_univ_eq_sum_range (fun p : ℕ ↦ Complex.exp (Complex.I * (p : ℂ) * (θ : ℂ))) P]
    exact Finset.sum_congr rfl fun p _ ↦ hterm p
  have h1_sub_ζ : 1 - ζ = -(2 * Complex.I * (Real.sin (θ / 2) : ℂ)) *
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) :=
    one_sub_exp_I_mul θ
  have h1_sub_ζ_ne : 1 - ζ ≠ 0 := by
    rw [h1_sub_ζ]
    refine mul_ne_zero (neg_ne_zero.mpr ?_) (Complex.exp_ne_zero _)
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hθ)
  have hP_ne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hgeom : (∑ p ∈ Finset.range P, ζ ^ p) * (1 - ζ) = 1 - ζ ^ P := by
    have hg := geom_sum_mul ζ P
    calc
      (∑ p ∈ Finset.range P, ζ ^ p) * (1 - ζ)
          = -((∑ p ∈ Finset.range P, ζ ^ p) * (ζ - 1)) := by ring
      _ = -(ζ ^ P - 1) := by rw [hg]
      _ = 1 - ζ ^ P := by ring
  have hζP : 1 - ζ ^ P = -(2 * Complex.I * (Real.sin ((P : ℝ) * θ / 2) : ℂ)) *
      Complex.exp (Complex.I * (((P : ℝ) * θ / 2 : ℝ) : ℂ)) := by
    have hpow : ζ ^ P = Complex.exp (Complex.I * (((P : ℝ) * θ : ℝ) : ℂ)) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpow]
    exact one_sub_exp_I_mul ((P : ℝ) * θ)
  have hsin_div :
      ((Real.sin ((P : ℝ) * θ / 2) / ((P : ℝ) * Real.sin (θ / 2)) : ℝ) : ℂ) *
        ((P : ℂ) * (Real.sin (θ / 2) : ℂ)) =
      (Real.sin ((P : ℝ) * θ / 2) : ℂ) := by
    exact_mod_cast div_mul_cancel₀ (Real.sin ((P : ℝ) * θ / 2))
      (mul_ne_zero (Nat.cast_ne_zero.mpr hP.ne') hθ)
  have hexp_mul :
      Complex.exp (Complex.I * (((P : ℝ) - 1) * θ / 2)) *
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((P : ℝ) * θ / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  refine mul_right_cancel₀ (mul_ne_zero hP_ne h1_sub_ζ_ne) ?_
  calc
    dirichletAttenuation1D P θ * ((P : ℂ) * (1 - ζ))
        = ((P : ℂ)⁻¹ * ∑ p ∈ Finset.range P, ζ ^ p) * ((P : ℂ) * (1 - ζ)) := by
          rw [dirichletAttenuation1D_def, hsum_eq]
    _ = ((P : ℂ)⁻¹ * (P : ℂ)) * ((∑ p ∈ Finset.range P, ζ ^ p) * (1 - ζ)) := by ring
    _ = 1 - ζ ^ P := by rw [inv_mul_cancel₀ hP_ne, one_mul, hgeom]
    _ = -(2 * Complex.I * (Real.sin ((P : ℝ) * θ / 2) : ℂ)) *
          Complex.exp (Complex.I * (((P : ℝ) * θ / 2 : ℝ) : ℂ)) := hζP
    _ = -(2 * Complex.I) *
          (((Real.sin ((P : ℝ) * θ / 2) / ((P : ℝ) * Real.sin (θ / 2)) : ℝ) : ℂ) *
            ((P : ℂ) * (Real.sin (θ / 2) : ℂ))) *
          (Complex.exp (Complex.I * (((P : ℝ) - 1) * θ / 2)) *
            Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) := by
          rw [hsin_div, hexp_mul]
          ring
    _ = Complex.exp (Complex.I * (((P : ℝ) - 1) * θ / 2)) *
          ((Real.sin ((P : ℝ) * θ / 2) / ((P : ℝ) * Real.sin (θ / 2)) : ℝ) : ℂ) *
          ((P : ℂ) * (1 - ζ)) := by
          rw [h1_sub_ζ]
          ring

/-- Unit modulus bound on the 1D Dirichlet attenuation factor:
$\|\mathrm{dirichletAttenuation1D}(P, \theta)\| \le 1$ whenever $P > 0$. -/
theorem norm_dirichletAttenuation1D_le_one {P : ℕ} (hP : 0 < P) (θ : ℝ) :
    ‖dirichletAttenuation1D P θ‖ ≤ 1 := by
  rw [dirichletAttenuation1D_def, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ p : Fin P, Complex.exp (Complex.I * (p : ℂ) * (θ : ℂ))‖ ≤ (P : ℝ) := by
    calc
      ‖∑ p : Fin P, Complex.exp (Complex.I * (p : ℂ) * (θ : ℂ))‖
          ≤ ∑ p : Fin P, ‖Complex.exp (Complex.I * (p : ℂ) * (θ : ℂ))‖ := norm_sum_le _ _
      _ = ∑ _p : Fin P, (1 : ℝ) := Finset.sum_congr rfl fun p _ ↦ by
            rw [show Complex.I * (p : ℂ) * (θ : ℂ) = (((p : ℝ) * θ : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      _ = (P : ℝ) := by simp
  calc
    ((P : ℝ)⁻¹) * ‖∑ p : Fin P, Complex.exp (Complex.I * (p : ℂ) * (θ : ℂ))‖
        ≤ ((P : ℝ)⁻¹) * (P : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hP.ne')

/-- Unit modulus bound on the multidimensional Dirichlet attenuation factor:
$\|\beta_{\hat{\mathbf{n}}}\| \le 1$ whenever $N_d > 0$ for all $d$. -/
theorem norm_dirichletAttenuation_le_one {D : ℕ} {N : Fin D → ℕ} (hN : ∀ d, 0 < N d)
    (ω : Fin D → ℝ) (nHat : ∀ d : Fin D, Fin (N d)) :
    ‖dirichletAttenuation N ω nHat‖ ≤ 1 := by
  rw [dirichletAttenuation_def, norm_prod]
  exact (Finset.prod_le_prod₀ (fun d _ ↦ norm_nonneg _)
    fun d _ ↦ norm_dirichletAttenuation1D_le_one (hN d) _).trans_eq Finset.prod_const_one

/-- Exact DFT bin decomposition of a single complex sinusoid corrupted by additive noise:
at bin $\hat{\mathbf{n}}$, the normalized $D$-dimensional DFT equals
$\sqrt{N}\, x\, \beta_{\hat{\mathbf{n}}} + \tilde{\varepsilon}_{\hat{\mathbf{n}}}$. -/
theorem normalizedDFT_singleSinusoid_apply {D : ℕ} (N : Fin D → ℕ) (x : ℂ) (ω : Fin D → ℝ)
    (ε : SignalTensor D N) (nHat : ∀ d : Fin D, Fin (N d)) :
    normalizedDFT N (x • steeringTensor D N ω + ε) nHat =
      (Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℂ) * x * dirichletAttenuation N ω nHat +
        normalizedDFT N ε nHat := by
  have hN : ∀ d : Fin D, 0 < N d := fun d ↦ lt_of_le_of_lt (Nat.zero_le _) (nHat d).isLt
  rw [normalizedDFT_add, normalizedDFT_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  congr 1
  have hkern (n : ∀ d : Fin D, Fin (N d)) :
      (∏ d : Fin D, Complex.exp
          (-(Complex.I * (2 * Real.pi * (nHat d : ℂ) * (n d : ℂ) / (N d : ℂ))))) *
        steeringTensor D N ω n =
      ∏ d : Fin D, Complex.exp
        (Complex.I * (n d : ℂ) * ((ω d - dftGridFreq (N d) (nHat d) : ℝ) : ℂ)) := by
    rw [steeringTensor_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    rw [steeringVec_apply, ← Complex.exp_add]
    congr 1
    rw [dftGridFreq_def]
    have hd_ne : (N d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hN d).ne'
    push_cast
    field_simp [hd_ne]
    ring
  have hdft : normalizedDFT N (steeringTensor D N ω) nHat =
      ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ)⁻¹ *
        ∏ d : Fin D, ∑ p : Fin (N d), Complex.exp
          (Complex.I * (p : ℂ) * ((ω d - dftGridFreq (N d) (nHat d) : ℝ) : ℂ)) := by
    rw [normalizedDFT_apply]
    congr 1
    simp_rw [hkern]
    exact (Fintype.prod_sum fun d (p : Fin (N d)) ↦ Complex.exp
      (Complex.I * (p : ℂ) * ((ω d - dftGridFreq (N d) (nHat d) : ℝ) : ℂ))).symm
  have hdir : dirichletAttenuation N ω nHat =
      (∏ d : Fin D, (N d : ℂ)⁻¹) *
        ∏ d : Fin D, ∑ p : Fin (N d), Complex.exp
          (Complex.I * (p : ℂ) * ((ω d - dftGridFreq (N d) (nHat d) : ℝ) : ℂ)) := by
    rw [dirichletAttenuation_def]
    simp_rw [dirichletAttenuation1D_def]
    exact Finset.prod_mul_distrib
  let P_real : ℝ := ∏ d : Fin D, (N d : ℝ)
  have hP_pos : 0 < P_real := Finset.prod_pos fun d _ ↦ Nat.cast_pos.mpr (hN d)
  have hsqrt_ne : ((Real.sqrt P_real : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hP_pos).ne'
  have hsqrt_sq : ((Real.sqrt P_real : ℝ) : ℂ) * ((Real.sqrt P_real : ℝ) : ℂ) =
      ∏ d : Fin D, (N d : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hP_pos.le]
    simp [P_real]
  have hprod_inv : (∏ d : Fin D, (N d : ℂ)⁻¹) = (∏ d : Fin D, (N d : ℂ))⁻¹ :=
    Finset.prod_inv_distrib (fun d ↦ (N d : ℂ))
  have hpref : ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ) * (∏ d : Fin D, (N d : ℂ)⁻¹) =
      ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ)⁻¹ := by
    change ((Real.sqrt P_real : ℝ) : ℂ) * (∏ d : Fin D, (N d : ℂ)⁻¹) =
      ((Real.sqrt P_real : ℝ) : ℂ)⁻¹
    rw [hprod_inv, ← hsqrt_sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
  rw [hdft, hdir]
  calc
    x * (((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ)⁻¹ *
        ∏ d : Fin D, ∑ p : Fin (N d), Complex.exp
          (Complex.I * (p : ℂ) * ((ω d - dftGridFreq (N d) (nHat d) : ℝ) : ℂ)))
        = (((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ)⁻¹) * x *
            ∏ d : Fin D, ∑ p : Fin (N d), Complex.exp
              (Complex.I * (p : ℂ) * ((ω d - dftGridFreq (N d) (nHat d) : ℝ) : ℂ)) := by ring
    _ = (((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ) * (∏ d : Fin D, (N d : ℂ)⁻¹)) * x *
            ∏ d : Fin D, ∑ p : Fin (N d), Complex.exp
              (Complex.I * (p : ℂ) * ((ω d - dftGridFreq (N d) (nHat d) : ℝ) : ℂ)) := by
          rw [hpref]
    _ = (Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℂ) * x *
          ((∏ d : Fin D, (N d : ℂ)⁻¹) *
            ∏ d : Fin D, ∑ p : Fin (N d), Complex.exp
              (Complex.I * (p : ℂ) * ((ω d - dftGridFreq (N d) (nHat d) : ℝ) : ℂ))) := by ring

end DirichletAttenuation

section ConditionalDetectionProbability

private lemma posSemidef_smul_one_complex {ι : Type*} [DecidableEq ι] {σSq : ℝ} (hσ : 0 ≤ σSq) :
    (σSq • (1 : Matrix ι ι ℂ)).PosSemidef := by
  simpa [Complex.real_smul] using
    (Matrix.PosSemidef.one : (1 : Matrix ι ι ℂ).PosSemidef).smul (RCLike.nonneg_iff.mpr ⟨hσ, rfl⟩)

/-- Spectrum-domain proper complex Gaussian distribution under a single sinusoid in AWGN:
if $\varepsilon \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$ with $\sigma^2 \ge 0$, then the
normalized $D$-dimensional DFT of $x \mathcal{A}(\boldsymbol{\omega}_0) + \varepsilon$ has law
$\mathcal{CN}(\sqrt{N}\, x\, \boldsymbol{\beta}, \sigma^2 \mathbf{I})$. -/
theorem hasLaw_singleSinusoid_normalizedDFT
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℕ} {N : Fin D → ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    {ε : Ω → (∀ d : Fin D, Fin (N d)) → ℂ} (hε : HasLaw ε (awgnTensorMeasure D N σSq) P)
    (x : ℂ) (ω₀ : Fin D → ℝ) :
    HasLaw (fun ω n ↦ normalizedDFT N (x • steeringTensor D N ω₀ + WithLp.toLp 2 (ε ω)) n)
      (TauCeti.Probability.properComplexGaussianMeasure
        (fun n ↦ (Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℂ) * x * dirichletAttenuation N ω₀ n)
        (σSq • 1)) P := by
  let ι := ∀ d : Fin D, Fin (N d)
  let c : ι → ℂ :=
    fun n ↦ (Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℂ) * x * dirichletAttenuation N ω₀ n
  have haff := hε.affine_properComplexGaussianMeasure
    (posSemidef_smul_one_complex hσ) (normalizedDFTMatrix N) c
  have hmean : normalizedDFTMatrix N *ᵥ (0 : ι → ℂ) + c = c := by
    rw [Matrix.mulVec_zero, zero_add]
  have hcov : normalizedDFTMatrix N * (σSq • (1 : Matrix ι ι ℂ)) * (normalizedDFTMatrix N)ᴴ =
      σSq • (1 : Matrix ι ι ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, normalizedDFTMatrix_mul_conjTranspose]
  have hfun : (fun ω ↦ normalizedDFTMatrix N *ᵥ ε ω + c) =
      fun ω n ↦ normalizedDFT N (x • steeringTensor D N ω₀ + WithLp.toLp 2 (ε ω)) n := by
    ext ω n
    rw [Pi.add_apply, normalizedDFT_singleSinusoid_apply]
    dsimp [c]
    rw [add_comm]
    congr 1
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rwa [hfun, hmean, hcov] at haff

/-- Conditional single-target detection probability
$\mathrm{P}_{\mathrm{D}}(\hat{T}) =
Q_1\!\left(\sqrt{\frac{2 N |x|^2 |\beta|^2}{\sigma^2}},\, \sqrt{\frac{2 \hat{T}}{\sigma^2}}\right)$
given total sample count $N$, complex amplitude $x$, coherent attenuation factor $\beta$, noise
variance $\sigma^2$, and threshold $\hat{T}$. -/
noncomputable def condDetectionProb (N : ℕ) (x β : ℂ) (σSq THat : ℝ) : ℝ :=
  ProbabilityTheory.marcumQ1
    (Real.sqrt (2 * (N : ℝ) * ‖x‖ ^ 2 * ‖β‖ ^ 2 / σSq))
    (Real.sqrt (2 * THat / σSq))

theorem condDetectionProb_def (N : ℕ) (x β : ℂ) (σSq THat : ℝ) :
    condDetectionProb N x β σSq THat =
      ProbabilityTheory.marcumQ1
        (Real.sqrt (2 * (N : ℝ) * ‖x‖ ^ 2 * ‖β‖ ^ 2 / σSq))
        (Real.sqrt (2 * THat / σSq)) :=
  rfl

/-- Exact conditional detection probability identity under a single complex sinusoid in AWGN:
for $\sigma^2 > 0$ and $\hat{T} \ge 0$, the upper-tail probability
$\mathbb{P}(|\tilde{\mathcal{Y}}_{\hat{\mathbf{n}}}|^2 > \hat{T})$ equals
`condDetectionProb (∏ d, N d) x (dirichletAttenuation N ω₀ nHat) σSq THat`. -/
theorem prob_normSq_gt_of_singleSinusoid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℕ} {N : Fin D → ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    {THat : ℝ} (hTHat : 0 ≤ THat)
    {ε : Ω → (∀ d : Fin D, Fin (N d)) → ℂ} (hε : HasLaw ε (awgnTensorMeasure D N σSq) P)
    (x : ℂ) (ω₀ : Fin D → ℝ) (nHat : ∀ d : Fin D, Fin (N d)) :
    P.real {ω | THat < ‖normalizedDFT N
      (x • steeringTensor D N ω₀ + WithLp.toLp 2 (ε ω)) nHat‖ ^ 2} =
      condDetectionProb (∏ d : Fin D, N d) x (dirichletAttenuation N ω₀ nHat) σSq THat := by
  let ι := ∀ d : Fin D, Fin (N d)
  let C : Matrix ι ι ℂ := σSq • (1 : Matrix ι ι ℂ)
  have hC : C.PosSemidef := posSemidef_smul_one_complex hσ.le
  have hC_re : (C nHat nHat).re = σSq := by simp [C]
  have hnHat : 0 < (C nHat nHat).re := by rw [hC_re]; exact hσ
  have hZ := hasLaw_singleSinusoid_normalizedDFT hσ.le hε x ω₀
  have htail := hZ.normSq_eval_properComplexGaussian_tail hC nHat hnHat hTHat
  have hmean_normSq :
      ‖(Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℂ) * x * dirichletAttenuation N ω₀ nHat‖ ^ 2 =
        ((∏ d : Fin D, N d : ℕ) : ℝ) * ‖x‖ ^ 2 * ‖dirichletAttenuation N ω₀ nHat‖ ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
      Real.sq_sqrt (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _), Nat.cast_prod]
  rw [htail, condDetectionProb_def, hC_re, hmean_normSq]
  ring_nf

end ConditionalDetectionProbability

section AverageDetectionProbability

/-- Average single-target detection probability $\bar{\mathrm{P}}_{\mathrm{D}}$ integrated over
the Erlang-distributed CA-CFAR threshold for $N_r$ reference cells, threshold multiplier $\alpha$,
linear integrated signal-to-noise ratio `snrLin`, and coherent attenuation factor $\beta$. -/
noncomputable def avgDetectionProb (Nr : ℕ) (α snrLin : ℝ) (β : ℂ) : ℝ :=
  (((Nr - 1)! : ℝ)⁻¹) * ((Nr : ℝ) / α) ^ Nr *
    ∫ T in Set.Ioi (0 : ℝ),
      ProbabilityTheory.marcumQ1 (‖β‖ * Real.sqrt (2 * snrLin)) (Real.sqrt (2 * T)) *
        T ^ (Nr - 1) * Real.exp (-((Nr : ℝ) / α) * T)

theorem avgDetectionProb_def (Nr : ℕ) (α snrLin : ℝ) (β : ℂ) :
    avgDetectionProb Nr α snrLin β =
      (((Nr - 1)! : ℝ)⁻¹) * ((Nr : ℝ) / α) ^ Nr *
        ∫ T in Set.Ioi (0 : ℝ),
          ProbabilityTheory.marcumQ1 (‖β‖ * Real.sqrt (2 * snrLin)) (Real.sqrt (2 * T)) *
            T ^ (Nr - 1) * Real.exp (-((Nr : ℝ) / α) * T) :=
  rfl

/-- Average single-target detection probability parameterized by the integrated signal-to-noise
ratio in decibels `snrDB`. -/
noncomputable def avgDetectionProbDB (Nr : ℕ) (α snrDB : ℝ) (β : ℂ) : ℝ :=
  avgDetectionProb Nr α ((10 : ℝ) ^ (snrDB / 10)) β

theorem avgDetectionProbDB_def (Nr : ℕ) (α snrDB : ℝ) (β : ℂ) :
    avgDetectionProbDB Nr α snrDB β =
      avgDetectionProb Nr α ((10 : ℝ) ^ (snrDB / 10)) β :=
  rfl

/-- Nonnegativity of `avgDetectionProb` for any nonnegative threshold multiplier $\alpha \ge 0$. -/
theorem avgDetectionProb_nonneg {Nr : ℕ} {α : ℝ} (hα : 0 ≤ α) (snrLin : ℝ) (β : ℂ) :
    0 ≤ avgDetectionProb Nr α snrLin β := by
  rw [avgDetectionProb_def]
  refine mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hα) _))
    (setIntegral_nonneg measurableSet_Ioi fun T (hT : 0 < T) ↦ ?_)
  exact mul_nonneg
    (mul_nonneg (ProbabilityTheory.marcumQ1_nonneg _ _) (pow_nonneg hT.le _))
    (Real.exp_pos _).le

/-- Upper bound $\bar{\mathrm{P}}_{\mathrm{D}} \le 1$ for any positive reference-cell count
$N_r > 0$ and threshold multiplier $\alpha > 0$. -/
theorem avgDetectionProb_le_one {Nr : ℕ} (hNr : 0 < Nr) {α : ℝ} (hα : 0 < α)
    (snrLin : ℝ) (β : ℂ) :
    avgDetectionProb Nr α snrLin β ≤ 1 := by
  let r : ℝ := (Nr : ℝ) / α
  have hr : 0 < r := div_pos (Nat.cast_pos.mpr hNr) hα
  let f : ℝ → ℝ := fun T ↦
    ProbabilityTheory.marcumQ1 (‖β‖ * Real.sqrt (2 * snrLin)) (Real.sqrt (2 * T)) *
      T ^ (Nr - 1) * Real.exp (-r * T)
  let g : ℝ → ℝ := fun T ↦ T ^ (Nr - 1) * Real.exp (-r * T)
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    have hgamma := Real.GammaIntegral_convergent (Nat.cast_pos.mpr hNr)
    have hcomp : IntegrableOn
        (fun T : ℝ ↦ Real.exp (-(r * T)) * (r * T) ^ ((Nr : ℝ) - 1)) (Set.Ioi 0) := by
      have h := (integrableOn_Ioi_comp_mul_left_iff
        (fun x : ℝ ↦ Real.exp (-x) * x ^ ((Nr : ℝ) - 1)) 0 hr).mpr
      rw [mul_zero] at h
      exact h hgamma
    have heq : Set.EqOn
        (fun T : ℝ ↦ Real.exp (-(r * T)) * (r * T) ^ ((Nr : ℝ) - 1))
        (fun T : ℝ ↦ r ^ (Nr - 1) * g T) (Set.Ioi 0) := by
      intro T _
      dsimp only [g]
      have hcast : ((Nr : ℝ) - 1) = ((Nr - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hNr, Nat.cast_one]
      rw [hcast, Real.rpow_natCast, mul_pow, neg_mul]
      ring
    have hmul : IntegrableOn (fun T ↦ (r ^ (Nr - 1))⁻¹ * (r ^ (Nr - 1) * g T)) (Set.Ioi 0) :=
      (hcomp.congr_fun heq measurableSet_Ioi).const_mul (r ^ (Nr - 1))⁻¹
    exact hmul.congr_fun (fun T _ ↦ by
      simp [inv_mul_cancel_left₀ (pow_ne_zero (Nr - 1) hr.ne')]) measurableSet_Ioi
  have hf_nn : ∀ T ∈ Set.Ioi (0 : ℝ), 0 ≤ f T := fun T (hT : 0 < T) ↦
    mul_nonneg (mul_nonneg (ProbabilityTheory.marcumQ1_nonneg _ _) (pow_nonneg hT.le _))
      (Real.exp_pos _).le
  have hf_le : ∀ T ∈ Set.Ioi (0 : ℝ), f T ≤ g T := by
    intro T (hT : 0 < T)
    dsimp [f, g]
    have hq : ProbabilityTheory.marcumQ1 (‖β‖ * Real.sqrt (2 * snrLin)) (Real.sqrt (2 * T)) ≤ 1 :=
      ProbabilityTheory.marcumQ1_le_one _ _
    have hpow : 0 ≤ T ^ (Nr - 1) * Real.exp (-r * T) :=
      mul_nonneg (pow_nonneg hT.le _) (Real.exp_pos _).le
    calc
      ProbabilityTheory.marcumQ1 (‖β‖ * Real.sqrt (2 * snrLin)) (Real.sqrt (2 * T)) *
          T ^ (Nr - 1) * Real.exp (-r * T)
          = ProbabilityTheory.marcumQ1 (‖β‖ * Real.sqrt (2 * snrLin)) (Real.sqrt (2 * T)) *
              (T ^ (Nr - 1) * Real.exp (-r * T)) := mul_assoc _ _ _
      _ ≤ 1 * (T ^ (Nr - 1) * Real.exp (-r * T)) := mul_le_mul_of_nonneg_right hq hpow
      _ = T ^ (Nr - 1) * Real.exp (-r * T) := one_mul _
  have hint_le : (∫ T in Set.Ioi (0 : ℝ), f T) ≤ ∫ T in Set.Ioi (0 : ℝ), g T :=
    integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioi hf_nn) hg_int
      (ae_restrict_of_forall_mem measurableSet_Ioi hf_le)
  have hint_g : (∫ T in Set.Ioi (0 : ℝ), g T) = ((Nr - 1)! : ℝ) * (r ^ Nr)⁻¹ := by
    have hgamma_eq : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((Nr : ℝ) - 1)) =
        ((Nr - 1)! : ℝ) := by
      rw [← Real.Gamma_eq_integral (Nat.cast_pos.mpr hNr)]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNr.ne'
      simpa using Real.Gamma_nat_eq_factorial k
    have hchg := integral_comp_mul_left_Ioi'
      (fun x : ℝ ↦ Real.exp (-x) * x ^ ((Nr : ℝ) - 1)) 0 hr
    rw [mul_zero, hgamma_eq] at hchg
    have hcongr : (∫ T in Set.Ioi (0 : ℝ),
        Real.exp (-(r * T)) * (r * T) ^ ((Nr : ℝ) - 1)) =
        r ^ (Nr - 1) * ∫ T in Set.Ioi (0 : ℝ), g T := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun T _ ↦ ?_
      dsimp only [g]
      have hcast : ((Nr : ℝ) - 1) = ((Nr - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hNr, Nat.cast_one]
      rw [hcast, Real.rpow_natCast, mul_pow, neg_mul]
      ring
    rw [hcongr, smul_eq_mul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hNr, mul_comm] at hchg
    rw [← div_eq_mul_inv]
    exact eq_div_of_mul_eq (pow_ne_zero Nr hr.ne') hchg
  rw [avgDetectionProb_def]
  let I : ℝ := ∫ T in Set.Ioi (0 : ℝ), f T
  calc
    (((Nr - 1)! : ℝ)⁻¹) * r ^ Nr * I
        ≤ (((Nr - 1)! : ℝ)⁻¹) * r ^ Nr * (∫ T in Set.Ioi (0 : ℝ), g T) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (((Nr - 1)! : ℝ)⁻¹) * r ^ Nr * (((Nr - 1)! : ℝ) * (r ^ Nr)⁻¹) := by rw [hint_g]
    _ = ((((Nr - 1)! : ℝ)⁻¹) * ((Nr - 1)! : ℝ)) * (r ^ Nr * (r ^ Nr)⁻¹) := by ring
    _ = 1 := by
          rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
            mul_inv_cancel₀ (pow_ne_zero Nr hr.ne'), mul_one]

/-- Exact $\sigma^2$-invariance of the average detection probability integral: substituting
$T = \hat{T} / \sigma^2$ for any $N_r > 0$ and $\sigma^2 > 0$ reduces the threshold-averaged
conditional detection probability integral to `avgDetectionProb Nr α (N * ‖x‖ ^ 2 / σSq) β`. -/
theorem integral_condDetectionProb_eq_avgDetectionProb
    {Nr : ℕ} (hNr : 0 < Nr) (N : ℕ) (x β : ℂ) (α : ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    (∫ THat in Set.Ioi (0 : ℝ),
      condDetectionProb N x β σSq THat *
        ((((Nr - 1)! : ℝ)⁻¹) * ((Nr : ℝ) / (α * σSq)) ^ Nr *
          THat ^ (Nr - 1) * Real.exp (-((Nr : ℝ) / (α * σSq)) * THat))) =
      avgDetectionProb Nr α ((N : ℝ) * ‖x‖ ^ 2 / σSq) β := by
  let c : ℝ := (((Nr - 1)! : ℝ)⁻¹) * ((Nr : ℝ) / (α * σSq)) ^ Nr
  let g : ℝ → ℝ := fun THat ↦
    condDetectionProb N x β σSq THat * THat ^ (Nr - 1) *
      Real.exp (-((Nr : ℝ) / (α * σSq)) * THat)
  have hcong1 : (∫ THat in Set.Ioi (0 : ℝ),
      condDetectionProb N x β σSq THat *
        ((((Nr - 1)! : ℝ)⁻¹) * ((Nr : ℝ) / (α * σSq)) ^ Nr *
          THat ^ (Nr - 1) * Real.exp (-((Nr : ℝ) / (α * σSq)) * THat))) =
      ∫ THat in Set.Ioi (0 : ℝ), c * g THat := by
    refine setIntegral_congr_fun measurableSet_Ioi fun THat _ ↦ ?_
    dsimp [c, g]
    ring
  have hchg := integral_comp_mul_left_Ioi' g 0 hσ
  rw [mul_zero] at hchg
  rw [hcong1, integral_const_mul, ← hchg]
  have ha : Real.sqrt (2 * (N : ℝ) * ‖x‖ ^ 2 * ‖β‖ ^ 2 / σSq) =
      ‖β‖ * Real.sqrt (2 * ((N : ℝ) * ‖x‖ ^ 2 / σSq)) := by
    rw [show 2 * (N : ℝ) * ‖x‖ ^ 2 * ‖β‖ ^ 2 / σSq =
        ‖β‖ ^ 2 * (2 * ((N : ℝ) * ‖x‖ ^ 2 / σSq)) by ring,
      Real.sqrt_mul (sq_nonneg ‖β‖), Real.sqrt_sq (norm_nonneg β)]
  have hrate : ((Nr : ℝ) / (α * σSq)) * σSq = (Nr : ℝ) / α := by
    calc
      ((Nr : ℝ) / (α * σSq)) * σSq = (Nr : ℝ) * α⁻¹ * (σSq⁻¹ * σSq) := by ring
      _ = (Nr : ℝ) * α⁻¹ * 1 := by rw [inv_mul_cancel₀ hσ.ne']
      _ = (Nr : ℝ) / α := by ring
  have hexp (T : ℝ) :
      -((Nr : ℝ) / (α * σSq)) * (σSq * T) = -((Nr : ℝ) / α) * T := by
    calc
      -((Nr : ℝ) / (α * σSq)) * (σSq * T) = -(((Nr : ℝ) / (α * σSq)) * σSq) * T := by ring
      _ = -((Nr : ℝ) / α) * T := by rw [hrate]
  let I : ℝ := ∫ T in Set.Ioi (0 : ℝ),
    ProbabilityTheory.marcumQ1
        (‖β‖ * Real.sqrt (2 * ((N : ℝ) * ‖x‖ ^ 2 / σSq))) (Real.sqrt (2 * T)) *
      T ^ (Nr - 1) * Real.exp (-((Nr : ℝ) / α) * T)
  have hcong2 : (∫ T in Set.Ioi (0 : ℝ), g (σSq * T)) = σSq ^ (Nr - 1) * I := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun T _ ↦ ?_
    dsimp [g]
    rw [condDetectionProb_def, ha, show 2 * (σSq * T) / σSq = 2 * T by
        rw [mul_left_comm, mul_div_cancel_left₀ _ hσ.ne'],
      mul_pow, hexp T]
    ring
  rw [hcong2, avgDetectionProb_def]
  have hpow_σ : σSq * σSq ^ (Nr - 1) = σSq ^ Nr := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hNr]
  have hpow_div : ((Nr : ℝ) / (α * σSq)) ^ Nr * σSq ^ Nr = ((Nr : ℝ) / α) ^ Nr := by
    rw [← mul_pow, hrate]
  calc
    c * (σSq * (σSq ^ (Nr - 1) * I))
        = (((Nr - 1)! : ℝ)⁻¹) * (((Nr : ℝ) / (α * σSq)) ^ Nr * (σSq * σSq ^ (Nr - 1))) * I := by
          dsimp [c]
          ring
    _ = (((Nr - 1)! : ℝ)⁻¹) * ((Nr : ℝ) / α) ^ Nr * I := by
          rw [hpow_σ, hpow_div]

/-- Consistency between `avgDetectionProbDB` evaluated at `integratedSNR N x σSq` and
`avgDetectionProb` evaluated at the linear integrated SNR $N |x|^2 / \sigma^2$. -/
theorem avgDetectionProbDB_integratedSNR
    (Nr : ℕ) (α : ℝ) {N : ℕ} (hN : 0 < N) {x : ℂ} (hx : x ≠ 0)
    {σSq : ℝ} (hσ : 0 < σSq) (β : ℂ) :
    avgDetectionProbDB Nr α (integratedSNR N x σSq) β =
      avgDetectionProb Nr α ((N : ℝ) * ‖x‖ ^ 2 / σSq) β := by
  have hsnr_pos : 0 < (N : ℝ) * ‖x‖ ^ 2 / σSq :=
    div_pos (mul_pos (Nat.cast_pos.mpr hN) (sq_pos_of_pos (norm_pos_iff.mpr hx))) hσ
  rw [avgDetectionProbDB_def, integratedSNR_def,
    mul_div_cancel_left₀ _ (by norm_num : (10 : ℝ) ≠ 0),
    Real.rpow_logb (by norm_num) (by norm_num) hsnr_pos]

end AverageDetectionProbability

section MultiTargetDetection

private lemma iInter_lt_castSucc {Ω : Type*} {m : ℕ} (E : Fin (m + 1) → Set Ω) (i : Fin m) :
    (⋂ j < i.castSucc, E j) = ⋂ l < i, E l.castSucc := by
  ext ω
  simp only [Set.mem_iInter]
  constructor
  · intro h l hl
    exact h l.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hl)
  · intro h j hj
    have hj_lt : (j : ℕ) < m := lt_trans hj i.isLt
    exact h ⟨j, hj_lt⟩ hj

private lemma iInter_lt_last {Ω : Type*} {m : ℕ} (E : Fin (m + 1) → Set Ω) :
    (⋂ j < Fin.last m, E j) = ⋂ i : Fin m, E i.castSucc := by
  ext ω
  simp only [Set.mem_iInter]
  constructor
  · intro h i
    exact h i.castSucc (Fin.castSucc_lt_last i)
  · intro h j hj
    exact h ⟨j, hj⟩

/-- Chain rule of conditional probability for $K$ measurable target detection events:
$\mathbb{P}\!\left(\bigcap_{k=0}^{K-1} E_k\right) =
\prod_{k=0}^{K-1} \mathbb{P}\!\left(E_k \,\middle|\, \bigcap_{j < k} E_j\right)$. -/
theorem prob_iInter_eq_prod_cond
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {K : ℕ} {E : Fin K → Set Ω} (hE : ∀ k, MeasurableSet (E k)) :
    P.real (⋂ k : Fin K, E k) =
      ∏ k : Fin K, P[|⋂ j < k, E j].real (E k) := by
  induction K with
  | zero =>
    simp
  | succ m ih =>
    let E' : Fin m → Set Ω := fun i ↦ E i.castSucc
    have hE' : ∀ i : Fin m, MeasurableSet (E' i) := fun i ↦ hE i.castSucc
    let S : Set Ω := ⋂ j < Fin.last m, E j
    have hS_eq : S = ⋂ i : Fin m, E' i := iInter_lt_last E
    have hS_meas : MeasurableSet S := hS_eq ▸ MeasurableSet.iInter hE'
    have hinter_eq : (⋂ k : Fin (m + 1), E k) = S ∩ E (Fin.last m) := by
      rw [hS_eq]
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, E']
      refine ⟨fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last m)⟩, fun ⟨h1, h2⟩ k ↦ ?_⟩
      exact Fin.lastCases h2 h1 k
    have hmul : P[|S].real (E (Fin.last m)) * P.real S = P.real (S ∩ E (Fin.last m)) := by
      have h := congrArg ENNReal.toReal (cond_mul_eq_inter hS_meas (E (Fin.last m)) P)
      simpa only [Measure.real_def, ENNReal.toReal_mul] using h
    have hprod_eq : (∏ i : Fin m, P[|⋂ l < i, E' l].real (E' i)) =
        ∏ i : Fin m, P[|⋂ j < i.castSucc, E j].real (E i.castSucc) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [iInter_lt_castSucc E i]
    calc
      P.real (⋂ k : Fin (m + 1), E k)
          = P.real (S ∩ E (Fin.last m)) := by rw [hinter_eq]
      _ = P[|S].real (E (Fin.last m)) * P.real S := hmul.symm
      _ = P.real S * P[|S].real (E (Fin.last m)) := mul_comm _ _
      _ = (∏ i : Fin m, P[|⋂ l < i, E' l].real (E' i)) * P[|S].real (E (Fin.last m)) := by
            rw [hS_eq, ih hE']
      _ = (∏ i : Fin m, P[|⋂ j < i.castSucc, E j].real (E i.castSucc)) *
            P[|⋂ j < Fin.last m, E j].real (E (Fin.last m)) := by
            rw [hprod_eq]
      _ = ∏ k : Fin (m + 1), P[|⋂ j < k, E j].real (E k) :=
            (Fin.prod_univ_castSucc (fun k : Fin (m + 1) ↦ P[|⋂ j < k, E j].real (E k))).symm

/-- Product upper bound $\bar{\mathrm{P}}_{\mathrm{all}}^{\mathrm{upper}} =
\prod_{k=0}^{K-1} \bar{\mathrm{P}}_{\mathrm{D}}(N_r, \alpha, \mathrm{SNR}_k, \beta_k)$ on the
joint detection probability of $K$ targets. -/
noncomputable def multiTargetDetectionUpperBound (Nr : ℕ) (α : ℝ) (K : ℕ)
    (snrLin : Fin K → ℝ) (β : Fin K → ℂ) : ℝ :=
  ∏ k : Fin K, avgDetectionProb Nr α (snrLin k) (β k)

theorem multiTargetDetectionUpperBound_def (Nr : ℕ) (α : ℝ) (K : ℕ)
    (snrLin : Fin K → ℝ) (β : Fin K → ℂ) :
    multiTargetDetectionUpperBound Nr α K snrLin β =
      ∏ k : Fin K, avgDetectionProb Nr α (snrLin k) (β k) :=
  rfl

/-- Multi-target joint detection probability upper bound: if each target's conditional detection
probability given all previously detected targets is bounded above by
`avgDetectionProb Nr α (snrLin k) (β k)`, then the joint detection probability of all $K$ targets
is bounded above by `multiTargetDetectionUpperBound Nr α K snrLin β`. -/
theorem prob_iInter_le_prod_upper
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {K : ℕ} {E : Fin K → Set Ω} (hE : ∀ k, MeasurableSet (E k))
    (Nr : ℕ) (α : ℝ) (snrLin : Fin K → ℝ) (β : Fin K → ℂ)
    (hbound : ∀ k : Fin K,
      P[|⋂ j < k, E j].real (E k) ≤ avgDetectionProb Nr α (snrLin k) (β k)) :
    P.real (⋂ k : Fin K, E k) ≤ multiTargetDetectionUpperBound Nr α K snrLin β := by
  rw [prob_iInter_eq_prod_cond P hE, multiTargetDetectionUpperBound_def]
  exact Finset.prod_le_prod₀ (fun k _ ↦ ENNReal.toReal_nonneg) fun k _ ↦ hbound k

end MultiTargetDetection

end Papers.arxiv_2210_10302
