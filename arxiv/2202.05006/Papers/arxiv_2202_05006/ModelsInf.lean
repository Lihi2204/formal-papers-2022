module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hörnedal, Nicoletta Carabba,
   Apollonas S. Matsoukas-Roubeas, Adolfo del Campo, "Ultimate Speed Limits to the Growth of
   Operator Complexity", arXiv:2202.05006 (v2), https://arxiv.org/abs/2202.05006, DOI:
   https://doi.org/10.1038/s42005-022-00985-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.RobertsonSchrodinger
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2202_05006.ComplexityAlgebra
public import Papers.arxiv_2202_05006.DispersionBound
public import Papers.arxiv_2202_05006.KrylovDefs
public import Papers.arxiv_2202_05006.KrylovInfDefs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Infinite-Dimensional Explicit Krylov Models: Heisenberg–Weyl and SYK

Formalization of the infinite-dimensional models in Supplementary Note 1 of *Ultimate Speed Limits
to the Growth of Operator Complexity* (`arXiv:2202.05006v2`, `KCbound.tex:748–801`):
1. **Heisenberg–Weyl ($\mathrm{HW}$) model** (`KCbound.tex:748–774`): Lanczos coefficients
   $b_n = \nu\sqrt{n}$, coherent-state amplitudes $\varphi_n(t) = e^{-(\nu t)^2/2}(\nu t)^n /
   \sqrt{n!}$, `IsQuadraticLanczos ⊤ (hwLanczos ν) 0 (2 * ν ^ 2)`, `IsKrylovTrajectoryInf`,
   complexity $K(t) = (\nu t)^2$, variance $\Delta\mathcal{K}(t)^2 = (\nu t)^2$, exact saturation
   of `dispersion_bound_inf`, and sublinear asymptotic ratio $b_n / n \to 0$.
2. **SYK / $\mathrm{SL}(2, \mathbb{R})$ family** (`KCbound.tex:776–801`): Lanczos coefficients
   $b_n = \nu\sqrt{n(n - 1 + \eta)}$, amplitudes $\varphi_n(t) = \sqrt{(\eta)_n / n!}
   \tanh^n(\nu t)\cosh^{-\eta}(\nu t)$, negative binomial series moments,
   `IsQuadraticLanczos ⊤ (sykLanczos η ν) (4 * ν ^ 2) (2 * η * ν ^ 2)`, `IsKrylovTrajectoryInf`,
   complexity $K(t) = \eta \sinh^2(\nu t)$, variance $\eta \sinh^2(\nu t)\cosh^2(\nu t)$, exact
   saturation of `dispersion_bound_inf`, and the Fig. `SYKplot` specialization $b_n = n$ at
   $\eta = \nu = 1$.
-/

noncomputable section

open Filter
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_2202_05006

public section

/-! ### 1. General Infinite-Dimensional Trajectory Helpers -/

private lemma opExpectation_complexityOpInf_stateOfAmpInf (φ : ℕ → ℝ → ℝ) (t : ℝ)
    (hφ : Summable (fun n : ℕ ↦ φ n t ^ 2))
    (hK : stateOfAmpInf φ t hφ ∈ complexityOpInf.domain) :
    LinearPMap.opExpectation complexityOpInf (stateOfAmpInf φ t hφ) hK =
      krylovComplexityInf φ t := by
  have hsumK : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * φ n t ^ 2) := by
    simpa [mem_complexityOpInf_domain_iff, stateOfAmpInf_apply, Complex.norm_mul,
      Complex.norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs] using hK
  have hsum1 : Summable (fun n : ℕ ↦ (n : ℝ) * φ n t ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsumK
    rcases n with _ | m
    · simp
    · have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rw [LinearPMap.opExpectation_def, krylovComplexityInf_def, lp.inner_eq_tsum]
  have hterm (n : ℕ) :
      ⟪stateOfAmpInf φ t hφ n,
        (complexityOpInf ⟨stateOfAmpInf φ t hφ, hK⟩ : KrylovSpaceInf) n⟫_ℂ =
      (((n : ℝ) * φ n t ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.inner_apply, complexityOpInf_apply, stateOfAmpInf_apply]
    simp only [map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]
    have hIc : Complex.I ^ n * (-Complex.I) ^ n = 1 := by rw [← mul_pow]; simp
    rw [show ((n : ℂ) * (Complex.I ^ n * (φ n t : ℂ))) * ((-Complex.I) ^ n * (φ n t : ℂ)) =
      (Complex.I ^ n * (-Complex.I) ^ n) * ((n : ℂ) * (φ n t : ℂ) ^ 2) by ring, hIc, one_mul]
    push_cast; ring
  simp_rw [hterm]
  simpa only [Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re] using
    Complex.reCLM.map_tsum (Complex.ofRealCLM.summable hsum1)

private lemma norm_sq_complexityOpInf_stateOfAmpInf (φ : ℕ → ℝ → ℝ) (t : ℝ)
    (hφ : Summable (fun n : ℕ ↦ φ n t ^ 2))
    (hK : stateOfAmpInf φ t hφ ∈ complexityOpInf.domain) :
    ‖(complexityOpInf ⟨stateOfAmpInf φ t hφ, hK⟩ : KrylovSpaceInf)‖ ^ 2 =
      ∑' n : ℕ, (n : ℝ) ^ 2 * φ n t ^ 2 := by
  rw [← Real.rpow_two, show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
    lp.norm_rpow_eq_tsum (by norm_num)]
  congr 1; ext n
  simp only [complexityOpInf_apply, stateOfAmpInf_apply, Complex.norm_mul, Complex.norm_natCast,
    Complex.norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
    ENNReal.toReal_ofNat]
  norm_num [mul_pow, sq_abs]

private lemma opVariance_complexityOpInf_stateOfAmpInf (φ : ℕ → ℝ → ℝ) (t : ℝ)
    (hφ : HasSum (fun n : ℕ ↦ φ n t ^ 2) 1)
    (hK : stateOfAmpInf φ t hφ.summable ∈ complexityOpInf.domain) :
    LinearPMap.opVariance complexityOpInf (stateOfAmpInf φ t hφ.summable) hK =
      (∑' n : ℕ, (n : ℝ) ^ 2 * φ n t ^ 2) - krylovComplexityInf φ t ^ 2 := by
  rw [LinearPMap.opVariance_eq_norm_sq_sub_sq_of_isFormalAdjoint isFormalAdjoint_complexityOpInf
      (norm_stateOfAmpInf_eq_one φ t hφ) hK,
    norm_sq_complexityOpInf_stateOfAmpInf, opExpectation_complexityOpInf_stateOfAmpInf]

private lemma norm_sq_liouvillianInf_stateOfAmpInf (b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (h : IsKrylovTrajectoryInf b φ) (t : ℝ) :
    ‖(liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
      h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf)‖ ^ 2 =
      ∑' n : ℕ, deriv (φ n) t ^ 2 := by
  rw [← Real.rpow_two, show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
    lp.norm_rpow_eq_tsum (by norm_num)]
  congr 1; ext n
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [liouvillianInf_apply, (h.hasDerivAt_amp n t).deriv]
  rcases n with _ | m
  · simp only [↓reduceIte, zero_add, stateOfAmpInf_apply, pow_one, lt_self_iff_false, zero_sub,
      neg_sq]
    rw [mul_left_comm, ← Complex.ofReal_mul, Complex.norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · have hI : Complex.I ^ (m + 1 + 1) = -Complex.I ^ m := by
      rw [pow_add, pow_add, pow_one, mul_assoc, Complex.I_mul_I]; ring
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, stateOfAmpInf_apply,
      Nat.add_sub_cancel, Nat.zero_lt_succ]
    rw [show (b (m + 1) : ℂ) * (Complex.I ^ m * (φ m t : ℂ)) +
        (b (m + 1 + 1) : ℂ) * (Complex.I ^ (m + 1 + 1) * (φ (m + 1 + 1) t : ℂ)) =
        Complex.I ^ m * ((b (m + 1) * φ m t - b (m + 1 + 1) * φ (m + 1 + 1) t : ℝ) : ℂ) by
      rw [hI]; push_cast; ring, Complex.norm_mul, Complex.norm_pow, Complex.norm_I, one_pow,
      one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma norm_liouvillianInf_eq_of_telescope (b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (h : IsKrylovTrajectoryInf b φ) (hb1 : 0 ≤ b 1) (t : ℝ) (f g : ℕ → ℝ) (Sf : ℝ)
    (h0 : deriv (φ 0) t ^ 2 = f 0) (hsucc : ∀ m : ℕ, deriv (φ (m + 1)) t ^ 2 = g m + f (m + 1))
    (hf : HasSum f Sf) (hfg : HasSum (fun n : ℕ ↦ f n + g n) (b 1 ^ 2)) :
    ‖(liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
      h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf)‖ = b 1 := by
  have hf_shift : HasSum (fun m : ℕ ↦ f (m + 1)) (Sf - f 0) := by
    simpa only [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hf
  have hg : HasSum g (b 1 ^ 2 - Sf) := (hfg.sub hf).congr_fun fun n ↦ by ring
  have htotal : HasSum (fun n : ℕ ↦ deriv (φ n) t ^ 2) (b 1 ^ 2) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, h0]
    convert hg.add hf_shift using 1
    · ext m; exact hsucc m
    · ring
  exact (sq_eq_sq₀ (norm_nonneg _) hb1).mp
    (by rw [norm_sq_liouvillianInf_stateOfAmpInf b φ h t, htotal.tsum_eq])

private lemma tsum_mul_deriv_eq_tsum_flux (b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (t : ℝ)
    (hamp : ∀ n : ℕ, HasDerivAt (φ n)
      ((if 0 < n then b n * φ (n - 1) t else 0) - b (n + 1) * φ (n + 1) t) t)
    (hsum1 : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) * (2 * b (m + 1) * φ m t * φ (m + 1) t)))
    (hsum0 : Summable (fun m : ℕ ↦ (m : ℝ) * (2 * b (m + 1) * φ m t * φ (m + 1) t))) :
    ∑' n : ℕ, (n : ℝ) * (2 * φ n t * deriv (φ n) t) =
      ∑' m : ℕ, 2 * b (m + 1) * φ m t * φ (m + 1) t := by
  let c : ℕ → ℝ := fun m ↦ 2 * b (m + 1) * φ m t * φ (m + 1) t
  have hshift : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) * c (m + 1)) := by
    simpa [c, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hsum0
  have hcongr : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (2 * φ (m + 1) t * deriv (φ (m + 1)) t)) =
      fun m : ℕ ↦ ((m : ℝ) + 1) * c m - ((m : ℝ) + 1) * c (m + 1) := by
    ext m; rw [(hamp (m + 1)).deriv]
    simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    dsimp only [c]; ring
  have hF : Summable (fun n : ℕ ↦ (n : ℝ) * (2 * φ n t * deriv (φ n) t)) :=
    (summable_nat_add_iff 1).mp ((hsum1.sub hshift).congr fun m ↦ (congrFun hcongr m).symm)
  rw [hF.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add, hcongr, hsum1.tsum_sub hshift,
    show (∑' m : ℕ, ((m : ℝ) + 1) * c (m + 1)) = ∑' m : ℕ, (m : ℝ) * c m by
      rw [hsum0.tsum_eq_zero_add]
      simp only [c, Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one],
    ← hsum1.tsum_sub hsum0]
  exact tsum_congr fun m ↦ by ring

private lemma nat_cast_succ_pow_le (k m : ℕ) :
    ((m + 1 : ℕ) : ℝ) ^ k ≤ 2 ^ k * ((m : ℝ) ^ k + 1) := by
  rcases eq_or_ne m 0 with rfl | hm
  · have : (1 : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.one_le_pow k 2 (by omega)
    simp; nlinarith [pow_nonneg (le_refl (0 : ℝ)) k]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hp : ((m + 1 : ℕ) : ℝ) ^ k ≤ (2 * (m : ℝ)) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) k
    rw [mul_pow] at hp; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]

/-! ### 2. Heisenberg–Weyl Infinite-$D$ Model (`KCbound.tex:748–774`) -/

/-- Lanczos coefficients $b_n = \nu\sqrt{n}$ for the Heisenberg–Weyl model (`KCbound.tex:762`). -/
def hwLanczos (ν : ℝ) (n : ℕ) : ℝ := ν * Real.sqrt (n : ℝ)

lemma hwLanczos_def (ν : ℝ) : hwLanczos ν = fun n : ℕ ↦ ν * Real.sqrt (n : ℝ) := by
  unfold hwLanczos; rfl

@[simp]
lemma hwLanczos_apply (ν : ℝ) (n : ℕ) : hwLanczos ν n = ν * Real.sqrt (n : ℝ) := by
  unfold hwLanczos; rfl

lemma hwLanczos_zero (ν : ℝ) : hwLanczos ν 0 = 0 := by simp [hwLanczos_apply]

lemma hwLanczos_sq (ν : ℝ) (n : ℕ) : hwLanczos ν n ^ 2 = ν ^ 2 * (n : ℝ) := by
  rw [hwLanczos_apply, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Coherent-state amplitudes $\varphi_n(t) = e^{-(\nu t)^2/2} \frac{(\nu t)^n}{\sqrt{n!}}$
for the Heisenberg–Weyl model (`KCbound.tex:768`). -/
def hwAmp (ν : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(ν * t) ^ 2 / 2) * (ν * t) ^ n / Real.sqrt (Nat.factorial n)

lemma hwAmp_def (ν : ℝ) (n : ℕ) : hwAmp ν n = fun t ↦
    Real.exp (-(ν * t) ^ 2 / 2) * (ν * t) ^ n / Real.sqrt (Nat.factorial n) := by
  unfold hwAmp; rfl

@[simp]
lemma hwAmp_apply (ν : ℝ) (n : ℕ) (t : ℝ) :
    hwAmp ν n t = Real.exp (-(ν * t) ^ 2 / 2) * (ν * t) ^ n / Real.sqrt (Nat.factorial n) := by
  unfold hwAmp; rfl

lemma hwAmp_sq (ν : ℝ) (n : ℕ) (t : ℝ) :
    hwAmp ν n t ^ 2 = Real.exp (-(ν * t) ^ 2) * (((ν * t) ^ 2) ^ n / (Nat.factorial n : ℝ)) := by
  rw [hwAmp_apply, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Real.exp_nat_mul,
    show (2 : ℕ) * (-(ν * t) ^ 2 / 2) = -(ν * t) ^ 2 by push_cast; ring,
    show ((ν * t) ^ n) ^ 2 = ((ν * t) ^ 2) ^ n by rw [← pow_mul, mul_comm n 2, pow_mul]]
  ring

/-- For `0 ≤ ν`, `hwLanczos ν` is a valid infinite-dimensional Lanczos sequence. -/
theorem isLanczosSeq_hwLanczos (ν : ℝ) (hν : 0 ≤ ν) : IsLanczosSeq ⊤ (hwLanczos ν) := by
  rw [isLanczosSeq_iff]
  exact ⟨hwLanczos_zero ν, fun n ↦ mul_nonneg hν (Real.sqrt_nonneg _),
    fun n hn ↦ absurd hn (not_le_of_gt (WithTop.coe_lt_top n))⟩

/-- For `0 < ν`, `hwLanczos ν` is a strict infinite-dimensional Lanczos sequence. -/
theorem isStrictLanczosSeq_hwLanczos (ν : ℝ) (hν : 0 < ν) :
    IsStrictLanczosSeq ⊤ (hwLanczos ν) := by
  rw [isStrictLanczosSeq_iff]
  exact ⟨isLanczosSeq_hwLanczos ν hν.le, fun n hn1 _ ↦
    mul_pos hν (Real.sqrt_pos.mpr (by exact_mod_cast hn1))⟩

/-- The Heisenberg–Weyl Lanczos sequence satisfies `IsQuadraticLanczos ⊤ (hwLanczos ν) 0 (2ν²)`. -/
theorem isQuadraticLanczos_hwLanczos (ν : ℝ) :
    IsQuadraticLanczos ⊤ (hwLanczos ν) 0 (2 * ν ^ 2) := by
  rw [isQuadraticLanczos_iff]; intro n _; rw [hwLanczos_sq, hwLanczos_sq]; push_cast; ring

private lemma hasSum_exp_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (Nat.factorial n : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

private lemma hasSum_nat_mul_exp_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (x ^ n / (Nat.factorial n : ℝ))) (x * Real.exp x) := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine ((hasSum_exp_div_factorial x).mul_left x).congr_fun fun n ↦ ?_
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']; field_simp [hn1]

private lemma hasSum_nat_sq_exp_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * (x ^ n / (Nat.factorial n : ℝ)))
      ((x ^ 2 + x) * Real.exp x) := by
  have h2 : HasSum (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) * (x ^ n / (Nat.factorial n : ℝ)))
      (x ^ 2 * Real.exp x) := by
    rw [← hasSum_nat_add_iff' 2, show ∑ i ∈ Finset.range 2, (i : ℝ) * ((i : ℝ) - 1) *
        (x ^ i / (Nat.factorial i : ℝ)) = 0 by simp [Finset.sum_range_succ], sub_zero]
    refine ((hasSum_exp_div_factorial x).mul_left (x ^ 2)).congr_fun fun n ↦ ?_
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, pow_add,
      show ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
    field_simp [hn1, hn2]
  convert h2.add (hasSum_nat_mul_exp_div_factorial x) using 1 <;> [ext n; skip] <;> ring

private lemma summable_nat_pow_mul_pow_div_factorial (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ k * (x ^ n / (Nat.factorial n : ℝ))) := by
  induction k with
  | zero => simpa only [pow_zero, one_mul] using (hasSum_exp_div_factorial x).summable
  | succ j ih =>
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((ih.add (hasSum_exp_div_factorial x).summable).mul_left (2 ^ j * x))
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show ((m + 1 : ℕ) : ℝ) ^ (j + 1) * (x ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) =
      ((m + 1 : ℕ) : ℝ) ^ j * x * (x ^ m / (Nat.factorial m : ℝ)) by
        rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, pow_succ']; field_simp [hm1]]
    have hle := nat_cast_succ_pow_le j m
    have hterm : 0 ≤ x ^ m / (Nat.factorial m : ℝ) := by positivity
    calc ((m + 1 : ℕ) : ℝ) ^ j * x * _ ≤ (2 ^ j * ((m : ℝ) ^ j + 1)) * x * _ := by gcongr
      _ = _ := by ring

/-- Normalization of Heisenberg–Weyl amplitudes: $\sum_{n=0}^\infty \varphi_n(t)^2 = 1$
(`KCbound.tex:768`). -/
theorem hw_hasSum_sq_one (ν t : ℝ) : HasSum (fun n : ℕ ↦ hwAmp ν n t ^ 2) 1 := by
  simp_rw [hwAmp_sq]
  convert (hasSum_exp_div_factorial ((ν * t) ^ 2)).mul_left (Real.exp (-(ν * t) ^ 2)) using 1
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Initial conditions at $t = 0$ for Heisenberg–Weyl amplitudes. -/
theorem hw_amp_zero (ν : ℝ) :
    hwAmp ν 0 0 = 1 ∧ ∀ n : ℕ, n ≠ 0 → hwAmp ν n 0 = 0 :=
  ⟨by simp [hwAmp_apply], fun n hn ↦ by simp [hwAmp_apply, hn]⟩

lemma hwAmp_zero_zero (ν : ℝ) : hwAmp ν 0 0 = 1 := (hw_amp_zero ν).1

lemma hwAmp_succ_zero (ν : ℝ) (n : ℕ) : hwAmp ν (n + 1) 0 = 0 :=
  (hw_amp_zero ν).2 (n + 1) (Nat.succ_ne_zero n)

private lemma hw_succ_mul (ν : ℝ) (n : ℕ) (t : ℝ) :
    hwLanczos ν (n + 1) * hwAmp ν (n + 1) t = ν ^ 2 * t * hwAmp ν n t := by
  rw [hwLanczos_apply, hwAmp_apply, hwAmp_apply, Nat.factorial_succ, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), pow_succ']
  have hn1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hn1]; ring

/-- The Heisenberg–Weyl amplitudes satisfy the Krylov amplitude ODE
$\partial_t \varphi_n = b_n \varphi_{n-1} - b_{n+1} \varphi_{n+1}$. -/
theorem hw_hasDerivAt_amp (ν : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (hwAmp ν n)
      ((if 0 < n then hwLanczos ν n * hwAmp ν (n - 1) t else 0) -
        hwLanczos ν (n + 1) * hwAmp ν (n + 1) t) t := by
  have hlin : HasDerivAt (fun s ↦ ν * s) ν t := by simpa using (hasDerivAt_id t).const_mul ν
  have hexp : HasDerivAt (fun s ↦ Real.exp (-(ν * s) ^ 2 / 2))
      (Real.exp (-(ν * t) ^ 2 / 2) * (-ν ^ 2 * t)) t := by
    refine (Real.hasDerivAt_exp _).comp t ((((hlin.pow 2).neg).div_const 2).congr_deriv ?_)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  rcases n with _ | m
  · rw [show hwAmp ν 0 = fun s ↦ Real.exp (-(ν * s) ^ 2 / 2) by ext s; simp [hwAmp_apply]]
    refine hexp.congr_deriv ?_
    simp only [lt_self_iff_false, ↓reduceIte, zero_add, zero_sub]
    rw [hw_succ_mul, hwAmp_apply]; simp; ring
  · rw [hwAmp_def ν (m + 1)]
    refine ((hexp.mul (hlin.pow (m + 1))).div_const _).congr_deriv ?_
    simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel, Pi.pow_apply]
    rw [hw_succ_mul, hwLanczos_apply, hwAmp_apply, hwAmp_apply, Nat.factorial_succ, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]
    have hm1 : Real.sqrt ((m : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hmf : Real.sqrt (Nat.factorial m) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))).ne'
    field_simp [hm1, hmf]; rw [Real.sq_sqrt (by positivity)]; ring

private lemma hw_hasSum_complexity (ν t : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * hwAmp ν n t ^ 2) ((ν * t) ^ 2) := by
  convert (hasSum_nat_mul_exp_div_factorial ((ν * t) ^ 2)).mul_left
    (Real.exp (-(ν * t) ^ 2)) using 1
  · ext n; rw [hwAmp_sq]; ring
  · rw [← mul_assoc, mul_comm (Real.exp (-(ν * t) ^ 2)), mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, mul_one]

/-- Exact Krylov complexity for the Heisenberg–Weyl model: $K(t) = (\nu t)^2$
(`KCbound.tex:772`). -/
theorem hw_complexity_eq (ν t : ℝ) : krylovComplexityInf (hwAmp ν) t = (ν * t) ^ 2 := by
  rw [krylovComplexityInf_def, (hw_hasSum_complexity ν t).tsum_eq]

private lemma hw_hasDerivAt_complexity (ν t : ℝ) :
    HasDerivAt (krylovComplexityInf (hwAmp ν)) (2 * ν ^ 2 * t) t := by
  rw [show krylovComplexityInf (hwAmp ν) = fun s ↦ (ν * s) ^ 2 from funext (hw_complexity_eq ν)]
  refine (((hasDerivAt_id t).const_mul ν).pow 2).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq]; ring

private lemma hw_summable_pow_mul_amp_sq (k : ℕ) (ν t : ℝ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ k * hwAmp ν n t ^ 2) := by
  refine ((summable_nat_pow_mul_pow_div_factorial k (sq_nonneg (ν * t))).mul_left
    (Real.exp (-(ν * t) ^ 2))).congr fun n ↦ ?_
  rw [hwAmp_sq]; ring

private lemma hw_summable_poly3 (ν t a b c d : ℝ) : Summable (fun n : ℕ ↦
    (a * (n : ℝ) ^ 3 + b * (n : ℝ) ^ 2 + c * (n : ℝ) + d) * hwAmp ν n t ^ 2) :=
  (((((hw_summable_pow_mul_amp_sq 3 ν t).mul_left a).add
    ((hw_summable_pow_mul_amp_sq 2 ν t).mul_left b)).add
    ((hw_summable_pow_mul_amp_sq 1 ν t).mul_left c)).add
    ((hw_hasSum_sq_one ν t).summable.mul_left d)).congr fun _ ↦ by ring

/-- The Heisenberg–Weyl amplitudes form a full `IsKrylovTrajectoryInf` on `KrylovSpaceInf`. -/
theorem hw_isKrylovTrajectoryInf (ν : ℝ) : IsKrylovTrajectoryInf (hwLanczos ν) (hwAmp ν) where
  init_zero := hwAmp_zero_zero ν
  init_succ := hwAmp_succ_zero ν
  hasSum_sq_one := hw_hasSum_sq_one ν
  hasDerivAt_amp := hw_hasDerivAt_amp ν
  summable_K t := hw_summable_pow_mul_amp_sq 2 ν t
  summable_L t := ⟨(hw_summable_poly3 ν t 0 0 (ν ^ 2) 0).congr fun n ↦ by
      rw [hwLanczos_sq]; ring,
    (hw_summable_poly3 ν t 0 0 (ν ^ 2) (ν ^ 2)).congr fun n ↦ by
      rw [hwLanczos_sq, Nat.cast_add, Nat.cast_one]; ring⟩
  summable_KL t := by
    refine ⟨?_, ((hw_summable_pow_mul_amp_sq 2 ν t).mul_left (ν ^ 2 * (ν * t) ^ 2)).congr
      fun n ↦ by rw [hw_succ_mul]; ring⟩
    rw [← summable_nat_add_iff 1]
    exact (hw_summable_poly3 ν t (ν ^ 2) (3 * ν ^ 2) (3 * ν ^ 2) (ν ^ 2)).congr fun m ↦ by
      rw [Nat.add_sub_cancel, mul_pow, hwLanczos_sq]; push_cast; ring
  summable_LK t := ⟨(hw_summable_poly3 ν t (ν ^ 2) 0 0 0).congr fun n ↦ by
      rw [hwLanczos_sq]; ring,
    (hw_summable_poly3 ν t (ν ^ 2) (ν ^ 2) 0 0).congr fun n ↦ by
      rw [hwLanczos_sq, Nat.cast_add, Nat.cast_one]; ring⟩
  hasDerivAt_K t := by
    have hderiv := hw_hasDerivAt_complexity ν t
    have hflux (m : ℕ) :
        2 * hwLanczos ν (m + 1) * hwAmp ν m t * hwAmp ν (m + 1) t =
        2 * ν ^ 2 * t * hwAmp ν m t ^ 2 := by
      rw [show 2 * hwLanczos ν (m + 1) * hwAmp ν m t * hwAmp ν (m + 1) t =
        2 * hwAmp ν m t * (hwLanczos ν (m + 1) * hwAmp ν (m + 1) t) by ring, hw_succ_mul]; ring
    have htsum_eq := tsum_mul_deriv_eq_tsum_flux (hwLanczos ν) (hwAmp ν) t
      (fun n ↦ hw_hasDerivAt_amp ν n t)
      (by
        simp_rw [hflux]
        exact (hw_summable_poly3 ν t 0 0 (2 * ν ^ 2 * t) (2 * ν ^ 2 * t)).congr fun m ↦ by ring)
      (by
        simp_rw [hflux]
        exact (hw_summable_poly3 ν t 0 0 (2 * ν ^ 2 * t) 0).congr fun m ↦ by ring)
    have htsum_val : (∑' m : ℕ, 2 * hwLanczos ν (m + 1) * hwAmp ν m t * hwAmp ν (m + 1) t) =
        2 * ν ^ 2 * t := by
      simp_rw [hflux, tsum_mul_left, (hw_hasSum_sq_one ν t).tsum_eq, mul_one]
    rw [← htsum_val, ← htsum_eq] at hderiv; exact hderiv

/-- Norm of $\mathcal{L}|\mathcal{O}(t)\rangle$ in the Heisenberg–Weyl model:
$\|\mathcal{L}|\mathcal{O}(t)\rangle\| = b_1 = \nu$ for `0 ≤ ν`. -/
theorem hw_norm_liouvillianInf_eq (ν : ℝ) (hν : 0 ≤ ν) (t : ℝ) :
    ‖(liouvillianInf (hwLanczos ν)
      ⟨stateOfAmpInf (hwAmp ν) t ((hw_isKrylovTrajectoryInf ν).summable_sq t),
        (hw_isKrylovTrajectoryInf ν).stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf)‖ =
      hwLanczos ν 1 := by
  let f : ℕ → ℝ := fun n ↦ (ν ^ 2 * t) ^ 2 * hwAmp ν n t ^ 2
  let g : ℕ → ℝ := fun m ↦ (ν ^ 2 * ((m : ℝ) + 1) - 2 * (ν ^ 2 * t) ^ 2) * hwAmp ν m t ^ 2
  refine norm_liouvillianInf_eq_of_telescope (hwLanczos ν) (hwAmp ν)
    (hw_isKrylovTrajectoryInf ν) ((isLanczosSeq_hwLanczos ν hν).b_nonneg 1) t f g
    ((ν ^ 2 * t) ^ 2) ?_ (fun m ↦ ?_) ?_ ?_
  · rw [(hw_hasDerivAt_amp ν 0 t).deriv]
    simp only [lt_self_iff_false, ↓reduceIte, zero_add, zero_sub, neg_sq, hw_succ_mul]
    dsimp only [f]; ring
  · rw [(hw_hasDerivAt_amp ν (m + 1) t).deriv]
    simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel, sub_sq]
    have h1 : (hwLanczos ν (m + 1) * hwAmp ν m t) ^ 2 =
        ν ^ 2 * ((m : ℝ) + 1) * hwAmp ν m t ^ 2 := by rw [mul_pow, hwLanczos_sq]; push_cast; ring
    have hcross : 2 * (hwLanczos ν (m + 1) * hwAmp ν m t) *
        (hwLanczos ν (m + 2) * hwAmp ν (m + 2) t) = 2 * (ν ^ 2 * t) ^ 2 * hwAmp ν m t ^ 2 := by
      rw [hw_succ_mul ν (m + 1) t,
        show 2 * (hwLanczos ν (m + 1) * hwAmp ν m t) * (ν ^ 2 * t * hwAmp ν (m + 1) t) =
          2 * (ν ^ 2 * t) * hwAmp ν m t * (hwLanczos ν (m + 1) * hwAmp ν (m + 1) t) by ring,
        hw_succ_mul ν m t]; ring
    have h2 : (hwLanczos ν (m + 2) * hwAmp ν (m + 2) t) ^ 2 = f (m + 1) := by
      rw [hw_succ_mul ν (m + 1) t]; dsimp only [f]; ring
    rw [h1, hcross, h2]; dsimp only [g]; ring
  · simpa only [f, mul_one] using (hw_hasSum_sq_one ν t).mul_left ((ν ^ 2 * t) ^ 2)
  · convert (((hw_hasSum_complexity ν t).add (hw_hasSum_sq_one ν t)).mul_left (ν ^ 2)).sub
      ((hw_hasSum_sq_one ν t).mul_left ((ν ^ 2 * t) ^ 2)) using 1
    · ext m; dsimp only [f, g]; ring
    · rw [hwLanczos_sq, Nat.cast_one, mul_one]; ring

/-- Variance of the complexity operator for the Heisenberg–Weyl model:
$\mathrm{Var}_t(\mathcal{K}) = (\nu t)^2$ (`KCbound.tex:772`). -/
theorem hw_variance_eq (ν t : ℝ) :
    LinearPMap.opVariance complexityOpInf
      (stateOfAmpInf (hwAmp ν) t ((hw_isKrylovTrajectoryInf ν).summable_sq t))
      ((hw_isKrylovTrajectoryInf ν).stateOfAmpInf_mem_complexityOpInf t) = (ν * t) ^ 2 := by
  rw [opVariance_complexityOpInf_stateOfAmpInf (hwAmp ν) t (hw_hasSum_sq_one ν t)
      ((hw_isKrylovTrajectoryInf ν).stateOfAmpInf_mem_complexityOpInf t), hw_complexity_eq]
  have hsq : HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * hwAmp ν n t ^ 2)
      (((ν * t) ^ 2) ^ 2 + (ν * t) ^ 2) := by
    convert (hasSum_nat_sq_exp_div_factorial ((ν * t) ^ 2)).mul_left
      (Real.exp (-(ν * t) ^ 2)) using 1
    · ext n; rw [hwAmp_sq]; ring
    · rw [← mul_assoc, mul_comm (Real.exp (-(ν * t) ^ 2)), mul_assoc, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, mul_one]
  rw [hsq.tsum_eq]; ring

/-- Standard deviation of complexity for the Heisenberg–Weyl model:
$\Delta_t \mathcal{K} = |\nu t|$ (`KCbound.tex:772`). -/
theorem hw_stdDev_eq (ν t : ℝ) :
    LinearPMap.opStd complexityOpInf
      (stateOfAmpInf (hwAmp ν) t ((hw_isKrylovTrajectoryInf ν).summable_sq t))
      ((hw_isKrylovTrajectoryInf ν).stateOfAmpInf_mem_complexityOpInf t) = |ν * t| := by
  rw [← LinearPMap.sqrt_opVariance, hw_variance_eq, Real.sqrt_sq_eq_abs]

/-- Exact saturation of `dispersion_bound_inf` by the Heisenberg–Weyl model for all `t : ℝ`
and `0 ≤ ν` (`KCbound.tex:774`). -/
theorem hw_saturates_dispersion_bound (ν : ℝ) (hν : 0 ≤ ν) (t : ℝ) :
    |deriv (krylovComplexityInf (hwAmp ν)) t| =
      2 * hwLanczos ν 1 * LinearPMap.opStd complexityOpInf
        (stateOfAmpInf (hwAmp ν) t ((hw_isKrylovTrajectoryInf ν).summable_sq t))
        ((hw_isKrylovTrajectoryInf ν).stateOfAmpInf_mem_complexityOpInf t) := by
  rw [(hw_hasDerivAt_complexity ν t).deriv, hw_stdDev_eq, hwLanczos_apply, Nat.cast_one,
    Real.sqrt_one, mul_one, show 2 * ν ^ 2 * t = (2 * ν) * (ν * t) by ring, abs_mul,
    abs_of_nonneg (mul_nonneg two_pos.le hν), mul_assoc]

/-- The Heisenberg–Weyl Lanczos coefficients satisfy `dispersion_bound_inf` (saturated with
equality by `hw_saturates_dispersion_bound`). -/
theorem hw_dispersion_bound (ν : ℝ) (hν : 0 ≤ ν) (t : ℝ) :
    |deriv (krylovComplexityInf (hwAmp ν)) t| ≤
      2 * hwLanczos ν 1 * LinearPMap.opStd complexityOpInf
        (stateOfAmpInf (hwAmp ν) t ((hw_isKrylovTrajectoryInf ν).summable_sq t))
        ((hw_isKrylovTrajectoryInf ν).stateOfAmpInf_mem_complexityOpInf t) :=
  dispersion_bound_inf (hwLanczos ν) (hwAmp ν) (hw_isKrylovTrajectoryInf ν) t
    (hw_norm_liouvillianInf_eq ν hν t)

/-- Failure of linear Lanczos growth for Heisenberg–Weyl (`KCbound.tex:774`):
$b_n / n = \nu\sqrt{n}/n \to 0$ as $n \to \infty$, separating Parker et al.'s linear growth
from saturation of the dispersion bound. -/
theorem hw_not_linear_growth (ν : ℝ) :
    Tendsto (fun n : ℕ ↦ hwLanczos ν n / (n : ℝ)) atTop (nhds 0) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ ↦ ν * (Real.sqrt (n : ℝ))⁻¹) atTop (nhds (ν * 0)) :=
    tendsto_const_nhds.mul hsqrt.inv_tendsto_atTop
  rw [mul_zero] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [show ν * (Real.sqrt (n : ℝ))⁻¹ =
      ν * Real.sqrt (n : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) by field_simp [hpos.ne'],
    Real.mul_self_sqrt (Nat.cast_nonneg n), hwLanczos_apply]

/-! ### 3. SYK / $\mathrm{SL}(2, \mathbb{R})$ Family (`KCbound.tex:776–801`) -/

/-- Lanczos coefficients $b_n = \nu\sqrt{n(n - 1 + \eta)}$ for the SYK / $\mathrm{SL}(2,\mathbb{R})$
family (`KCbound.tex:784`, Eq. `SYK-b_n`). -/
def sykLanczos (η ν : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ν * Real.sqrt ((n : ℝ) * ((n : ℝ) - 1 + η))

lemma sykLanczos_def (η ν : ℝ) : sykLanczos η ν = fun n : ℕ ↦
    if n = 0 then 0 else ν * Real.sqrt ((n : ℝ) * ((n : ℝ) - 1 + η)) := by unfold sykLanczos; rfl

@[simp]
lemma sykLanczos_apply (η ν : ℝ) (n : ℕ) : sykLanczos η ν n =
    if n = 0 then 0 else ν * Real.sqrt ((n : ℝ) * ((n : ℝ) - 1 + η)) := by unfold sykLanczos; rfl

lemma sykLanczos_zero (η ν : ℝ) : sykLanczos η ν 0 = 0 := by simp [sykLanczos_apply]

lemma sykLanczos_succ (η ν : ℝ) (n : ℕ) :
    sykLanczos η ν (n + 1) = ν * Real.sqrt (((n + 1 : ℕ) : ℝ) * ((n : ℝ) + η)) := by
  simp only [sykLanczos_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

lemma sykLanczos_sq {η : ℝ} (hη : 0 < η) (ν : ℝ) (n : ℕ) :
    sykLanczos η ν n ^ 2 = ν ^ 2 * ((n : ℝ) * ((n : ℝ) - 1 + η)) := by
  rcases n with _ | m
  · simp
  · rw [sykLanczos_succ, mul_pow, Real.sq_sqrt (by positivity)]; push_cast; ring

/-- Rising Pochhammer product $(\eta)_n = \prod_{k=0}^{n-1} (\eta + k)$ (`KCbound.tex:790`). -/
def sykPoch (η : ℝ) (n : ℕ) : ℝ := ∏ k ∈ Finset.range n, (η + (k : ℝ))

lemma sykPoch_def (η : ℝ) : sykPoch η = fun n : ℕ ↦ ∏ k ∈ Finset.range n, (η + (k : ℝ)) := by
  unfold sykPoch; rfl

@[simp]
lemma sykPoch_zero (η : ℝ) : sykPoch η 0 = 1 := by simp [sykPoch_def]

lemma sykPoch_succ (η : ℝ) (n : ℕ) : sykPoch η (n + 1) = sykPoch η n * (η + (n : ℝ)) := by
  simp only [sykPoch_def, Finset.prod_range_succ]

lemma sykPoch_succ_shift (η : ℝ) (n : ℕ) : sykPoch η (n + 1) = η * sykPoch (η + 1) n := by
  induction n with
  | zero => simp [sykPoch_succ]
  | succ m ih => rw [sykPoch_succ, ih, sykPoch_succ]; push_cast; ring

lemma sykPoch_pos {η : ℝ} (hη : 0 < η) (n : ℕ) : 0 < sykPoch η n := by
  induction n with
  | zero => simp
  | succ m ih => rw [sykPoch_succ]; exact mul_pos ih (by positivity)

lemma sykPoch_nonneg {η : ℝ} (hη : 0 ≤ η) (n : ℕ) : 0 ≤ sykPoch η n := by
  induction n with
  | zero => simp
  | succ m ih => rw [sykPoch_succ]; exact mul_nonneg ih (by positivity)

lemma sykPoch_eq_ascPochhammer (η : ℝ) (n : ℕ) :
    sykPoch η n = (ascPochhammer ℝ n).eval η := by
  induction n with
  | zero => simp
  | succ m ih => rw [sykPoch_succ, ih, ascPochhammer_succ_eval]

/-- Wavefunction amplitudes $\varphi_n(t) = \sqrt{(\eta)_n / n!} \tanh^n(\nu t)
\cosh^{-\eta}(\nu t)$ for the SYK / $\mathrm{SL}(2, \mathbb{R})$ family (`KCbound.tex:788`). -/
def sykAmp (η ν : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (sykPoch η n / (Nat.factorial n : ℝ)) * Real.tanh (ν * t) ^ n *
    (Real.cosh (ν * t)) ^ (-η)

lemma sykAmp_def (η ν : ℝ) (n : ℕ) : sykAmp η ν n = fun t ↦
    Real.sqrt (sykPoch η n / (Nat.factorial n : ℝ)) * Real.tanh (ν * t) ^ n *
      (Real.cosh (ν * t)) ^ (-η) := by unfold sykAmp; rfl

@[simp]
lemma sykAmp_apply (η ν : ℝ) (n : ℕ) (t : ℝ) : sykAmp η ν n t =
    Real.sqrt (sykPoch η n / (Nat.factorial n : ℝ)) * Real.tanh (ν * t) ^ n *
      (Real.cosh (ν * t)) ^ (-η) := by unfold sykAmp; rfl

lemma sykAmp_sq {η : ℝ} (hη : 0 < η) (ν : ℝ) (n : ℕ) (t : ℝ) :
    sykAmp η ν n t ^ 2 = (sykPoch η n / (Nat.factorial n : ℝ)) *
      (Real.tanh (ν * t) ^ 2) ^ n * (Real.cosh (ν * t)) ^ (-(2 * η)) := by
  rw [sykAmp_apply, mul_pow, mul_pow,
    Real.sq_sqrt (div_nonneg (sykPoch_pos hη n).le (Nat.cast_nonneg _)), ← pow_mul,
    mul_comm n 2, pow_mul, ← Real.rpow_natCast (Real.cosh (ν * t) ^ (-η)) 2,
    ← Real.rpow_mul (Real.cosh_pos _).le, show -η * (2 : ℕ) = -(2 * η) by push_cast; ring]

/-- For `0 < η` and `0 ≤ ν`, `sykLanczos η ν` is a valid infinite-dimensional Lanczos sequence. -/
theorem isLanczosSeq_sykLanczos (η ν : ℝ) (hη : 0 < η) (hν : 0 ≤ ν) :
    IsLanczosSeq ⊤ (sykLanczos η ν) := by
  rw [isLanczosSeq_iff]
  refine ⟨sykLanczos_zero η ν, fun n ↦ ?_,
    fun n hn ↦ absurd hn (not_le_of_gt (WithTop.coe_lt_top n))⟩
  rcases n with _ | m
  · simp
  · rw [sykLanczos_succ]; exact mul_nonneg hν (Real.sqrt_pos.mpr (by positivity)).le

/-- For `0 < η` and `0 < ν`, `sykLanczos η ν` is a strict infinite-dimensional Lanczos sequence. -/
theorem isStrictLanczosSeq_sykLanczos (η ν : ℝ) (hη : 0 < η) (hν : 0 < ν) :
    IsStrictLanczosSeq ⊤ (sykLanczos η ν) := by
  rw [isStrictLanczosSeq_iff]
  refine ⟨isLanczosSeq_sykLanczos η ν hη hν.le, fun n hn1 _ ↦ ?_⟩
  rcases n with _ | m
  · omega
  · rw [sykLanczos_succ]; exact mul_pos hν (Real.sqrt_pos.mpr (by positivity))

/-- The SYK Lanczos sequence satisfies
`IsQuadraticLanczos ⊤ (sykLanczos η ν) (4 * ν ^ 2) (2 * η * ν ^ 2)`. -/
theorem isQuadraticLanczos_sykLanczos (η ν : ℝ) (hη : 0 < η) :
    IsQuadraticLanczos ⊤ (sykLanczos η ν) (4 * ν ^ 2) (2 * η * ν ^ 2) := by
  rw [isQuadraticLanczos_iff]; intro n _; rw [sykLanczos_sq hη, sykLanczos_sq hη]; push_cast; ring

private lemma ring_choose_eq_sykPoch_div (η : ℝ) (n : ℕ) :
    Ring.choose (η + (n : ℝ) - 1) n = sykPoch η n / (Nat.factorial n : ℝ) := by
  rw [eq_div_iff (by positivity : (Nat.factorial n : ℝ) ≠ 0), mul_comm, ← nsmul_eq_mul,
    ← Ring.multichoose_eq, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, sykPoch_eq_ascPochhammer]

private lemma hasSum_negBinom (η x : ℝ) (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (sykPoch η n / (Nat.factorial n : ℝ)) * x ^ n) ((1 - x) ^ (-η)) := by
  have hxball : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hx
  have hps := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero η).hasSum_sub hxball
  rw [one_div, ← Real.rpow_neg (by linarith [(abs_lt.mp hx).2])] at hps
  refine hps.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, sub_zero, ring_choose_eq_sykPoch_div,
    smul_eq_mul, mul_comm]

private lemma hasSum_nat_mul_negBinom (η x : ℝ) (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (sykPoch η n / (Nat.factorial n : ℝ)) * x ^ n)
      (η * x * (1 - x) ^ (-(η + 1))) := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, zero_mul, pow_zero,
    mul_one, sub_zero]
  refine ((hasSum_negBinom (η + 1) x hx).mul_left (η * x)).congr_fun fun m ↦ ?_
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [sykPoch_succ_shift, Nat.factorial_succ, Nat.cast_mul, pow_succ']; field_simp [hm1]

private lemma hasSum_nat_sq_negBinom (η x : ℝ) (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * (sykPoch η n / (Nat.factorial n : ℝ)) * x ^ n)
      (η * (η + 1) * x ^ 2 * (1 - x) ^ (-(η + 2)) + η * x * (1 - x) ^ (-(η + 1))) := by
  have h2 : HasSum
      (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) * (sykPoch η n / (Nat.factorial n : ℝ)) * x ^ n)
      (η * (η + 1) * x ^ 2 * (1 - x) ^ (-(η + 2))) := by
    rw [← hasSum_nat_add_iff' 2, show ∑ i ∈ Finset.range 2, (i : ℝ) * ((i : ℝ) - 1) *
        (sykPoch η i / (Nat.factorial i : ℝ)) * x ^ i = 0 by simp [Finset.sum_range_succ],
      sub_zero]
    refine ((hasSum_negBinom (η + 2) x hx).mul_left (η * (η + 1) * x ^ 2)).congr_fun fun m ↦ ?_
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [sykPoch_succ_shift, sykPoch_succ_shift, Nat.factorial_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_mul, pow_add,
      show ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
      show η + 1 + 1 = η + 2 by ring]
    field_simp [hm1, hm2]
  convert h2.add (hasSum_nat_mul_negBinom η x hx) using 1; ext n; ring

private lemma summable_nat_pow_mul_sykPoch (k : ℕ) {η x : ℝ}
    (hη : 0 ≤ η) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ k * ((sykPoch η n / (Nat.factorial n : ℝ)) * x ^ n)) := by
  have hx' : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
  induction k generalizing η with
  | zero => simpa only [pow_zero, one_mul] using (hasSum_negBinom η x hx').summable
  | succ j ih =>
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg (div_nonneg (sykPoch_nonneg hη _) (Nat.cast_nonneg _)) (pow_nonneg hx0 _)))
      (fun m ↦ ?_) (((ih (η := η + 1) (by linarith)).add
        (hasSum_negBinom (η + 1) x hx').summable).mul_left (2 ^ j * (η * x)))
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show ((m + 1 : ℕ) : ℝ) ^ (j + 1) *
        ((sykPoch η (m + 1) / (Nat.factorial (m + 1) : ℝ)) * x ^ (m + 1)) =
        ((m + 1 : ℕ) : ℝ) ^ j * (η * x) *
          ((sykPoch (η + 1) m / (Nat.factorial m : ℝ)) * x ^ m) by
      rw [pow_succ, sykPoch_succ_shift, Nat.factorial_succ, Nat.cast_mul, pow_succ']
      field_simp [hm1]]
    have hle := nat_cast_succ_pow_le j m
    have ht : 0 ≤ (sykPoch (η + 1) m / (Nat.factorial m : ℝ)) * x ^ m :=
      mul_nonneg (div_nonneg (sykPoch_nonneg (by linarith) _) (Nat.cast_nonneg _))
        (pow_nonneg hx0 _)
    calc ((m + 1 : ℕ) : ℝ) ^ j * (η * x) * _
        ≤ (2 ^ j * ((m : ℝ) ^ j + 1)) * (η * x) * _ := by gcongr
      _ = _ := by ring

private lemma abs_tanh_sq_lt_one (y : ℝ) : |Real.tanh y ^ 2| < 1 := by
  have h := Real.neg_one_lt_tanh y; have h' := Real.tanh_lt_one y
  rw [abs_of_nonneg (sq_nonneg _)]; nlinarith

private lemma one_sub_tanh_sq_rpow (y a : ℝ) :
    (1 - Real.tanh y ^ 2) ^ a = (Real.cosh y) ^ (-2 * a) := by
  have hc : 0 < Real.cosh y := Real.cosh_pos y
  rw [Real.one_sub_tanh_sq y, one_div, ← Real.rpow_natCast (Real.cosh y) 2, ← Real.rpow_neg hc.le,
    ← Real.rpow_mul hc.le]; norm_num

/-- Normalization of SYK amplitudes: $\sum_{n=0}^\infty \varphi_n(t)^2 = 1$
(`KCbound.tex:788`). -/
theorem syk_hasSum_sq_one (η ν : ℝ) (hη : 0 < η) (t : ℝ) :
    HasSum (fun n : ℕ ↦ sykAmp η ν n t ^ 2) 1 := by
  convert (hasSum_negBinom η (Real.tanh (ν * t) ^ 2) (abs_tanh_sq_lt_one (ν * t))).mul_right
    (Real.cosh (ν * t) ^ (-(2 * η))) using 1
  · ext n; rw [sykAmp_sq hη]
  · rw [one_sub_tanh_sq_rpow (ν * t) (-η), ← Real.rpow_add (Real.cosh_pos (ν * t))]; norm_num

/-- Initial conditions at $t = 0$ for SYK amplitudes. -/
theorem syk_amp_zero (η ν : ℝ) :
    sykAmp η ν 0 0 = 1 ∧ ∀ n : ℕ, n ≠ 0 → sykAmp η ν n 0 = 0 :=
  ⟨by simp [sykAmp_apply], fun n hn ↦ by simp [sykAmp_apply, hn]⟩

lemma sykAmp_zero_zero (η ν : ℝ) : sykAmp η ν 0 0 = 1 := (syk_amp_zero η ν).1

lemma sykAmp_succ_zero (η ν : ℝ) (n : ℕ) : sykAmp η ν (n + 1) 0 = 0 :=
  (syk_amp_zero η ν).2 (n + 1) (Nat.succ_ne_zero n)

private lemma syk_succ_mul (η ν : ℝ) (hη : 0 < η) (k : ℕ) (t : ℝ) :
    sykLanczos η ν (k + 1) * sykAmp η ν (k + 1) t =
      ν * ((k : ℝ) + η) * Real.tanh (ν * t) * sykAmp η ν k t := by
  rw [sykLanczos_succ, sykAmp_apply, sykAmp_apply]
  have hs : Real.sqrt (((k + 1 : ℕ) : ℝ) * ((k : ℝ) + η)) *
      Real.sqrt (sykPoch η (k + 1) / (Nat.factorial (k + 1) : ℝ)) =
      ((k : ℝ) + η) * Real.sqrt (sykPoch η k / (Nat.factorial k : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity), sykPoch_succ, Nat.factorial_succ, Nat.cast_mul,
      show (((k + 1 : ℕ) : ℝ) * ((k : ℝ) + η)) *
          (sykPoch η k * (η + (k : ℝ)) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ))) =
          ((k : ℝ) + η) ^ 2 * (sykPoch η k / (Nat.factorial k : ℝ)) by
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hk1]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [mul_assoc ν, ← mul_assoc (Real.sqrt _), ← mul_assoc (Real.sqrt _), hs, pow_succ]; ring

private lemma syk_prev_mul (η ν : ℝ) (hη : 0 < η) (k : ℕ) (t : ℝ) :
    sykLanczos η ν (k + 1) * sykAmp η ν k t =
      ν * ((k + 1 : ℕ) : ℝ) * Real.sqrt (sykPoch η (k + 1) / (Nat.factorial (k + 1) : ℝ)) *
        Real.tanh (ν * t) ^ k * Real.cosh (ν * t) ^ (-η) := by
  rw [sykLanczos_succ, sykAmp_apply]
  have hs : Real.sqrt (((k + 1 : ℕ) : ℝ) * ((k : ℝ) + η)) *
      Real.sqrt (sykPoch η k / (Nat.factorial k : ℝ)) =
      ((k + 1 : ℕ) : ℝ) * Real.sqrt (sykPoch η (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity),
      show (((k + 1 : ℕ) : ℝ) * ((k : ℝ) + η)) * (sykPoch η k / (Nat.factorial k : ℝ)) =
          ((k + 1 : ℕ) : ℝ) ^ 2 * (sykPoch η (k + 1) / (Nat.factorial (k + 1) : ℝ)) by
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [sykPoch_succ, Nat.factorial_succ, Nat.cast_mul]; field_simp [hk1]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [mul_assoc ν, ← mul_assoc (Real.sqrt _), ← mul_assoc (Real.sqrt _), hs]; ring

/-- The SYK amplitudes satisfy the Krylov amplitude ODE
$\partial_t \varphi_n = b_n \varphi_{n-1} - b_{n+1} \varphi_{n+1}$. -/
theorem syk_hasDerivAt_amp (η ν : ℝ) (hη : 0 < η) (n : ℕ) (t : ℝ) :
    HasDerivAt (sykAmp η ν n)
      ((if 0 < n then sykLanczos η ν n * sykAmp η ν (n - 1) t else 0) -
        sykLanczos η ν (n + 1) * sykAmp η ν (n + 1) t) t := by
  have hlin : HasDerivAt (fun s ↦ ν * s) ν t := by simpa using (hasDerivAt_id t).const_mul ν
  have hcosh_rpow : HasDerivAt (fun s ↦ Real.cosh (ν * s) ^ (-η))
      ((-η * ν * Real.tanh (ν * t)) * Real.cosh (ν * t) ^ (-η)) t := by
    refine (((Real.hasDerivAt_cosh (ν * t)).comp t hlin).rpow_const
      (Or.inl (Real.cosh_pos _).ne')).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [sub_eq_add_neg, Real.rpow_add (Real.cosh_pos _), Real.rpow_neg_one,
      Real.tanh_eq_sinh_div_cosh]; ring
  rcases n with _ | m
  · rw [show sykAmp η ν 0 = fun s ↦ Real.cosh (ν * s) ^ (-η) by ext s; simp [sykAmp_apply]]
    refine hcosh_rpow.congr_deriv ?_
    simp only [lt_self_iff_false, ↓reduceIte, zero_add, zero_sub]
    rw [syk_succ_mul η ν hη 0 t, sykAmp_apply]
    simp only [sykPoch_zero, Nat.factorial_zero, Nat.cast_one, div_one, Real.sqrt_one, one_mul,
      pow_zero, mul_one]; ring
  · have htanh : HasDerivAt (fun s ↦ Real.tanh (ν * s)) ((1 - Real.tanh (ν * t) ^ 2) * ν) t :=
      ((Real.hasDerivAt_tanh (ν * t)).comp t hlin).congr_deriv (by rw [Real.one_sub_tanh_sq])
    rw [sykAmp_def]
    refine (((htanh.pow (m + 1)).const_mul _).mul hcosh_rpow).congr_deriv ?_
    simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel, Pi.pow_apply]
    rw [syk_prev_mul η ν hη m t, syk_succ_mul η ν hη (m + 1) t, sykAmp_apply,
      pow_succ (Real.tanh (ν * t)) m]
    push_cast; ring

private lemma syk_hasSum_complexity (η ν : ℝ) (hη : 0 < η) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * sykAmp η ν n t ^ 2) (η * Real.sinh (ν * t) ^ 2) := by
  convert (hasSum_nat_mul_negBinom η (Real.tanh (ν * t) ^ 2)
    (abs_tanh_sq_lt_one (ν * t))).mul_right (Real.cosh (ν * t) ^ (-(2 * η))) using 1
  · ext n; rw [sykAmp_sq hη]; ring
  · have hc : 0 < Real.cosh (ν * t) := Real.cosh_pos _
    rw [one_sub_tanh_sq_rpow (ν * t) (-(η + 1)), mul_assoc, mul_assoc, ← Real.rpow_add hc,
      show -2 * -(η + 1) + -(2 * η) = (2 : ℝ) by ring, Real.rpow_two,
      Real.tanh_eq_sinh_div_cosh, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hc.ne')]

/-- Exact Krylov complexity for the SYK / $\mathrm{SL}(2, \mathbb{R})$ family:
$K(t) = \eta \sinh^2(\nu t)$ (`KCbound.tex:790`). -/
theorem syk_complexity_eq (η ν : ℝ) (hη : 0 < η) (t : ℝ) :
    krylovComplexityInf (sykAmp η ν) t = η * Real.sinh (ν * t) ^ 2 := by
  rw [krylovComplexityInf_def, (syk_hasSum_complexity η ν hη t).tsum_eq]

private lemma syk_hasDerivAt_complexity (η ν : ℝ) (hη : 0 < η) (t : ℝ) :
    HasDerivAt (krylovComplexityInf (sykAmp η ν))
      (2 * η * ν * Real.sinh (ν * t) * Real.cosh (ν * t)) t := by
  rw [show krylovComplexityInf (sykAmp η ν) = fun s ↦ η * Real.sinh (ν * s) ^ 2 from
    funext (syk_complexity_eq η ν hη)]
  have hsh : HasDerivAt (fun s ↦ Real.sinh (ν * s)) (Real.cosh (ν * t) * ν) t :=
    (Real.hasDerivAt_sinh (ν * t)).comp t (by simpa using (hasDerivAt_id t).const_mul ν)
  refine ((hsh.pow 2).const_mul η).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring

private lemma syk_hasSum_sq_moment (η ν : ℝ) (hη : 0 < η) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * sykAmp η ν n t ^ 2)
      (η * (η + 1) * Real.sinh (ν * t) ^ 4 + η * Real.sinh (ν * t) ^ 2) := by
  convert (hasSum_nat_sq_negBinom η (Real.tanh (ν * t) ^ 2)
    (abs_tanh_sq_lt_one (ν * t))).mul_right (Real.cosh (ν * t) ^ (-(2 * η))) using 1
  · ext n; rw [sykAmp_sq hη]; ring
  · have hc : 0 < Real.cosh (ν * t) := Real.cosh_pos _
    have hp (c : ℝ) : Real.cosh (ν * t) ^ (-2 * -(η + c)) * Real.cosh (ν * t) ^ (-(2 * η)) =
        Real.cosh (ν * t) ^ (2 * c) := by rw [← Real.rpow_add hc]; ring_nf
    rw [one_sub_tanh_sq_rpow _ (-(η + 2)), one_sub_tanh_sq_rpow _ (-(η + 1)), add_mul,
      mul_assoc (η * (η + 1) * _), hp 2, mul_assoc (η * Real.tanh (ν * t) ^ 2), hp 1,
      Real.tanh_eq_sinh_div_cosh]
    norm_num [Real.rpow_two, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hc.ne']

private lemma syk_summable_pow_mul_amp_sq (k : ℕ) (η ν : ℝ) (hη : 0 < η) (t : ℝ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ k * sykAmp η ν n t ^ 2) := by
  have hx1 : Real.tanh (ν * t) ^ 2 < 1 := (abs_lt.mp (abs_tanh_sq_lt_one (ν * t))).2
  refine ((summable_nat_pow_mul_sykPoch k hη.le (sq_nonneg _) hx1).mul_right
    (Real.cosh (ν * t) ^ (-(2 * η)))).congr fun n ↦ ?_
  rw [sykAmp_sq hη]; ring

private lemma syk_summable_poly4 (η ν t a b c d e : ℝ) (hη : 0 < η) : Summable (fun n : ℕ ↦
    (a * (n : ℝ) ^ 4 + b * (n : ℝ) ^ 3 + c * (n : ℝ) ^ 2 + d * (n : ℝ) + e) *
      sykAmp η ν n t ^ 2) :=
  ((((((syk_summable_pow_mul_amp_sq 4 η ν hη t).mul_left a).add
    ((syk_summable_pow_mul_amp_sq 3 η ν hη t).mul_left b)).add
    ((syk_summable_pow_mul_amp_sq 2 η ν hη t).mul_left c)).add
    ((syk_summable_pow_mul_amp_sq 1 η ν hη t).mul_left d)).add
    ((syk_hasSum_sq_one η ν hη t).summable.mul_left e)).congr fun _ ↦ by ring

/-- For `0 < η`, the SYK amplitudes form a full `IsKrylovTrajectoryInf` on `KrylovSpaceInf`. -/
theorem syk_isKrylovTrajectoryInf (η ν : ℝ) (hη : 0 < η) :
    IsKrylovTrajectoryInf (sykLanczos η ν) (sykAmp η ν) where
  init_zero := sykAmp_zero_zero η ν
  init_succ := sykAmp_succ_zero η ν
  hasSum_sq_one := syk_hasSum_sq_one η ν hη
  hasDerivAt_amp := syk_hasDerivAt_amp η ν hη
  summable_K t := syk_summable_pow_mul_amp_sq 2 η ν hη t
  summable_L t := ⟨(syk_summable_poly4 η ν t 0 0 (ν ^ 2) (ν ^ 2 * (η - 1)) 0 hη).congr fun n ↦
      by rw [sykLanczos_sq hη]; ring,
    (syk_summable_poly4 η ν t 0 0 (ν ^ 2) (ν ^ 2 * (η + 1)) (ν ^ 2 * η) hη).congr fun n ↦ by
      rw [sykLanczos_sq hη, Nat.cast_add, Nat.cast_one]; ring⟩
  summable_KL t := by
    refine ⟨?_, ?_⟩
    · rw [← summable_nat_add_iff 1]
      exact (syk_summable_poly4 η ν t (ν ^ 2) (ν ^ 2 * (η + 3)) (ν ^ 2 * (3 * η + 3))
        (ν ^ 2 * (3 * η + 1)) (ν ^ 2 * η) hη).congr fun m ↦ by
          rw [Nat.add_sub_cancel, mul_pow, sykLanczos_sq hη]; push_cast; ring
    · have hfull : Summable (fun i : ℕ ↦
          ((i : ℝ) - 1) ^ 2 * (sykLanczos η ν i * sykAmp η ν i t) ^ 2) :=
        (syk_summable_poly4 η ν t (ν ^ 2) (ν ^ 2 * (η - 3)) (ν ^ 2 * (3 - 2 * η))
          (ν ^ 2 * (η - 1)) 0 hη).congr fun i ↦ by rw [mul_pow, sykLanczos_sq hη]; ring
      exact ((summable_nat_add_iff 1).mpr hfull).congr fun n ↦ by push_cast; ring
  summable_LK t := ⟨(syk_summable_poly4 η ν t (ν ^ 2) (ν ^ 2 * (η - 1)) 0 0 0 hη).congr fun n ↦
      by rw [sykLanczos_sq hη]; ring,
    (syk_summable_poly4 η ν t (ν ^ 2) (ν ^ 2 * (η + 1)) (ν ^ 2 * η) 0 0 hη).congr fun n ↦ by
      rw [sykLanczos_sq hη, Nat.cast_add, Nat.cast_one]; ring⟩
  hasDerivAt_K t := by
    have hderiv := syk_hasDerivAt_complexity η ν hη t
    have hflux (m : ℕ) : 2 * sykLanczos η ν (m + 1) * sykAmp η ν m t * sykAmp η ν (m + 1) t =
        (2 * ν * Real.tanh (ν * t)) * (((m : ℝ) + η) * sykAmp η ν m t ^ 2) := by
      rw [show 2 * sykLanczos η ν (m + 1) * sykAmp η ν m t * sykAmp η ν (m + 1) t =
        2 * sykAmp η ν m t * (sykLanczos η ν (m + 1) * sykAmp η ν (m + 1) t) by ring,
        syk_succ_mul η ν hη]; ring
    have htsum_eq := tsum_mul_deriv_eq_tsum_flux (sykLanczos η ν) (sykAmp η ν) t
      (fun n ↦ syk_hasDerivAt_amp η ν hη n t)
      (by
        simp_rw [hflux]
        exact (syk_summable_poly4 η ν t 0 0 (2 * ν * Real.tanh (ν * t))
          (2 * ν * Real.tanh (ν * t) * (η + 1)) (2 * ν * Real.tanh (ν * t) * η) hη).congr
          fun m ↦ by ring)
      (by
        simp_rw [hflux]
        exact (syk_summable_poly4 η ν t 0 0 (2 * ν * Real.tanh (ν * t))
          (2 * ν * Real.tanh (ν * t) * η) 0 hη).congr fun m ↦ by ring)
    have hflux_sum : HasSum
        (fun m : ℕ ↦ 2 * sykLanczos η ν (m + 1) * sykAmp η ν m t * sykAmp η ν (m + 1) t)
        (2 * η * ν * Real.sinh (ν * t) * Real.cosh (ν * t)) := by
      simp_rw [hflux]
      convert ((syk_hasSum_complexity η ν hη t).add
        ((syk_hasSum_sq_one η ν hη t).mul_left η)).mul_left (2 * ν * Real.tanh (ν * t)) using 1
      · ext m; ring
      · have hcne : Real.cosh (ν * t) ≠ 0 := (Real.cosh_pos _).ne'
        rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hcne]
        rw [show Real.cosh (ν * t) ^ 2 = Real.sinh (ν * t) ^ 2 + 1 by
          linarith [Real.cosh_sq_sub_sinh_sq (ν * t)]]
    rw [← hflux_sum.tsum_eq, ← htsum_eq] at hderiv; exact hderiv

/-- Norm of $\mathcal{L}|\mathcal{O}(t)\rangle$ in the SYK / $\mathrm{SL}(2, \mathbb{R})$ family:
$\|\mathcal{L}|\mathcal{O}(t)\rangle\| = b_1 = \nu\sqrt{\eta}$ for `0 < η`, `0 ≤ ν`. -/
theorem syk_norm_liouvillianInf_eq (η ν : ℝ) (hη : 0 < η) (hν : 0 ≤ ν) (t : ℝ) :
    ‖(liouvillianInf (sykLanczos η ν)
      ⟨stateOfAmpInf (sykAmp η ν) t ((syk_isKrylovTrajectoryInf η ν hη).summable_sq t),
        (syk_isKrylovTrajectoryInf η ν hη).stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf)‖ =
      sykLanczos η ν 1 := by
  let τ : ℝ := Real.tanh (ν * t)
  let f : ℕ → ℝ := fun n ↦ ν ^ 2 * τ ^ 2 * ((n : ℝ) + η) ^ 2 * sykAmp η ν n t ^ 2
  let g : ℕ → ℝ := fun m ↦ ν ^ 2 * (((m : ℝ) + 1) * ((m : ℝ) + η) -
    2 * τ ^ 2 * ((m : ℝ) + 1 + η) * ((m : ℝ) + η)) * sykAmp η ν m t ^ 2
  let Sf : ℝ := ν ^ 2 * τ ^ 2 * (η * (η + 1) * Real.sinh (ν * t) ^ 4 +
    η * Real.sinh (ν * t) ^ 2 + 2 * η * (η * Real.sinh (ν * t) ^ 2) + η ^ 2 * 1)
  have M2 := syk_hasSum_sq_moment η ν hη t; have M1 := syk_hasSum_complexity η ν hη t
  have M0 := syk_hasSum_sq_one η ν hη t
  refine norm_liouvillianInf_eq_of_telescope (sykLanczos η ν) (sykAmp η ν)
    (syk_isKrylovTrajectoryInf η ν hη) ((isLanczosSeq_sykLanczos η ν hη hν).b_nonneg 1)
    t f g Sf ?_ (fun m ↦ ?_) ?_ ?_
  · rw [(syk_hasDerivAt_amp η ν hη 0 t).deriv]
    simp only [lt_self_iff_false, ↓reduceIte, zero_add, zero_sub, neg_sq, syk_succ_mul η ν hη]
    dsimp only [f, τ]; ring
  · rw [(syk_hasDerivAt_amp η ν hη (m + 1) t).deriv]
    simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel, sub_sq]
    have h1 : (sykLanczos η ν (m + 1) * sykAmp η ν m t) ^ 2 =
        ν ^ 2 * (((m : ℝ) + 1) * ((m : ℝ) + η)) * sykAmp η ν m t ^ 2 := by
      rw [mul_pow, sykLanczos_sq hη]; push_cast; ring
    have hcross : 2 * (sykLanczos η ν (m + 1) * sykAmp η ν m t) *
        (sykLanczos η ν (m + 2) * sykAmp η ν (m + 2) t) =
        2 * ν ^ 2 * τ ^ 2 * ((m : ℝ) + 1 + η) * ((m : ℝ) + η) * sykAmp η ν m t ^ 2 := by
      rw [syk_succ_mul η ν hη (m + 1) t,
        show 2 * (sykLanczos η ν (m + 1) * sykAmp η ν m t) *
            (ν * (((m + 1 : ℕ) : ℝ) + η) * Real.tanh (ν * t) * sykAmp η ν (m + 1) t) =
          2 * ν * (((m + 1 : ℕ) : ℝ) + η) * Real.tanh (ν * t) * sykAmp η ν m t *
            (sykLanczos η ν (m + 1) * sykAmp η ν (m + 1) t) by ring,
        syk_succ_mul η ν hη m t]; push_cast; ring
    have h2 : (sykLanczos η ν (m + 2) * sykAmp η ν (m + 2) t) ^ 2 = f (m + 1) := by
      rw [syk_succ_mul η ν hη (m + 1) t]; dsimp only [f, τ]; push_cast; ring
    rw [h1, hcross, h2]; dsimp only [g]; ring
  · exact (((M2.add (M1.mul_left (2 * η))).add (M0.mul_left (η ^ 2))).mul_left
      (ν ^ 2 * τ ^ 2)).congr_fun fun n ↦ by dsimp only [f]; ring
  · convert (((M2.mul_left (1 - τ ^ 2)).add (M1.mul_left ((η + 1) * (1 - 2 * τ ^ 2)))).add
      (M0.mul_left (η - τ ^ 2 * η * (η + 2)))).mul_left (ν ^ 2) using 1
    · ext n; dsimp only [f, g]; ring
    · have hcne : Real.cosh (ν * t) ≠ 0 := (Real.cosh_pos _).ne'
      rw [sykLanczos_sq hη, Nat.cast_one]; dsimp only [τ]
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hcne]
      rw [show Real.cosh (ν * t) ^ 2 = Real.sinh (ν * t) ^ 2 + 1 by
        linarith [Real.cosh_sq_sub_sinh_sq (ν * t)]]; ring

/-- Variance of the complexity operator for the SYK / $\mathrm{SL}(2, \mathbb{R})$ family:
$\mathrm{Var}_t(\mathcal{K}) = \eta \sinh^2(\nu t) \cosh^2(\nu t)$ (`KCbound.tex:790`). -/
theorem syk_variance_eq (η ν : ℝ) (hη : 0 < η) (t : ℝ) :
    LinearPMap.opVariance complexityOpInf
      (stateOfAmpInf (sykAmp η ν) t ((syk_isKrylovTrajectoryInf η ν hη).summable_sq t))
      ((syk_isKrylovTrajectoryInf η ν hη).stateOfAmpInf_mem_complexityOpInf t) =
      η * Real.sinh (ν * t) ^ 2 * Real.cosh (ν * t) ^ 2 := by
  rw [opVariance_complexityOpInf_stateOfAmpInf (sykAmp η ν) t (syk_hasSum_sq_one η ν hη t)
      ((syk_isKrylovTrajectoryInf η ν hη).stateOfAmpInf_mem_complexityOpInf t),
    syk_complexity_eq η ν hη, (syk_hasSum_sq_moment η ν hη t).tsum_eq,
    show Real.cosh (ν * t) ^ 2 = Real.sinh (ν * t) ^ 2 + 1 by
      linarith [Real.cosh_sq_sub_sinh_sq (ν * t)]]; ring

/-- Standard deviation of complexity for the SYK / $\mathrm{SL}(2, \mathbb{R})$ family:
$\Delta_t \mathcal{K} = \sqrt{\eta}|\sinh(\nu t)|\cosh(\nu t)$ (`KCbound.tex:790`). -/
theorem syk_stdDev_eq (η ν : ℝ) (hη : 0 < η) (t : ℝ) :
    LinearPMap.opStd complexityOpInf
      (stateOfAmpInf (sykAmp η ν) t ((syk_isKrylovTrajectoryInf η ν hη).summable_sq t))
      ((syk_isKrylovTrajectoryInf η ν hη).stateOfAmpInf_mem_complexityOpInf t) =
      Real.sqrt η * |Real.sinh (ν * t)| * Real.cosh (ν * t) := by
  rw [← LinearPMap.sqrt_opVariance, syk_variance_eq η ν hη t,
    Real.sqrt_mul (mul_nonneg hη.le (sq_nonneg _)), Real.sqrt_mul hη.le,
    Real.sqrt_sq_eq_abs, Real.sqrt_sq (Real.cosh_pos _).le]

/-- Exact saturation of `dispersion_bound_inf` by the SYK / $\mathrm{SL}(2, \mathbb{R})$ family for
all `t : ℝ`, `0 < η`, and `0 ≤ ν` (`KCbound.tex:791`, Fig. `SYKplot`). -/
theorem syk_saturates_dispersion_bound (η ν : ℝ) (hη : 0 < η) (hν : 0 ≤ ν) (t : ℝ) :
    |deriv (krylovComplexityInf (sykAmp η ν)) t| =
      2 * sykLanczos η ν 1 * LinearPMap.opStd complexityOpInf
        (stateOfAmpInf (sykAmp η ν) t ((syk_isKrylovTrajectoryInf η ν hη).summable_sq t))
        ((syk_isKrylovTrajectoryInf η ν hη).stateOfAmpInf_mem_complexityOpInf t) := by
  rw [(syk_hasDerivAt_complexity η ν hη t).deriv, syk_stdDev_eq η ν hη t, sykLanczos_succ,
    Nat.cast_zero, Nat.cast_one, zero_add, one_mul,
    show 2 * η * ν * Real.sinh (ν * t) * Real.cosh (ν * t) =
      (2 * ν * η * Real.cosh (ν * t)) * Real.sinh (ν * t) by ring,
    abs_mul, abs_of_nonneg (by positivity),
    show 2 * ν * η * Real.cosh (ν * t) * |Real.sinh (ν * t)| =
      2 * ν * (Real.sqrt η * Real.sqrt η) * Real.cosh (ν * t) * |Real.sinh (ν * t)| by
        rw [Real.mul_self_sqrt hη.le]]; ring

/-- The SYK / $\mathrm{SL}(2, \mathbb{R})$ family satisfies `dispersion_bound_inf` (saturated with
equality by `syk_saturates_dispersion_bound`). -/
theorem syk_dispersion_bound (η ν : ℝ) (hη : 0 < η) (hν : 0 ≤ ν) (t : ℝ) :
    |deriv (krylovComplexityInf (sykAmp η ν)) t| ≤
      2 * sykLanczos η ν 1 * LinearPMap.opStd complexityOpInf
        (stateOfAmpInf (sykAmp η ν) t ((syk_isKrylovTrajectoryInf η ν hη).summable_sq t))
        ((syk_isKrylovTrajectoryInf η ν hη).stateOfAmpInf_mem_complexityOpInf t) :=
  dispersion_bound_inf (sykLanczos η ν) (sykAmp η ν) (syk_isKrylovTrajectoryInf η ν hη) t
    (syk_norm_liouvillianInf_eq η ν hη hν t)

/-- Special case $\eta = \nu = 1$ (Fig. `SYKplot`, `KCbound.tex:798`): exact linear Lanczos
coefficients $b_n = n$ for all $n \in \mathbb{N}$. -/
theorem sykLanczos_one_one : ∀ n : ℕ, sykLanczos 1 1 n = (n : ℝ) := by
  intro n; rcases n with _ | m
  · simp
  · rw [sykLanczos_succ, one_mul, show ((m + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) =
      ((m + 1 : ℕ) : ℝ) ^ 2 by push_cast; ring, Real.sqrt_sq (Nat.cast_nonneg _)]

/-- **Infinite-Dimensional Sufficiency & Remark 1** (`KCbound.tex:905, 935`): every strict
infinite-dimensional quadratic Lanczos sequence `IsStrictLanczosSeq ⊤ b` with
`IsQuadraticLanczos ⊤ b α γ` admits an explicit $\ell^2$ Krylov trajectory `φ` (realized by
`hwAmp` when $\alpha = 0$ and `sykAmp` when $\alpha > 0$) that saturates the dispersion bound at
all times $t \in \mathbb{R}$ and satisfies
$K(t) = \frac{\gamma}{2} t^2$ ($\alpha = 0$) or
$K(t) = \frac{2\gamma}{\alpha}\sinh^2(\frac{\sqrt{\alpha}}{2}t)$ ($\alpha > 0$). -/
theorem prop_suff_inf {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b) {α γ : ℝ}
    (hq : IsQuadraticLanczos ⊤ b α γ) :
    ∃ φ : ℕ → ℝ → ℝ, ∃ h : IsKrylovTrajectoryInf b φ,
      (∀ t : ℝ,
        |deriv (krylovComplexityInf φ) t| =
          2 * b 1 * LinearPMap.opStd complexityOpInf
            (stateOfAmpInf φ t (h.summable_sq t))
            (h.stateOfAmpInf_mem_complexityOpInf t)) ∧
      (∀ t : ℝ,
        krylovComplexityInf φ t =
          if α = 0 then (γ / 2) * t ^ 2
          else (2 * γ / α) * Real.sinh (Real.sqrt α * t / 2) ^ 2) := by
  have hγpos : 0 < γ := gamma_pos_of_isStrictLanczosSeq (by norm_num) hb hq
  have hαnonneg : 0 ≤ α := alpha_nonneg_of_isQuadraticLanczos_top hb.toIsLanczosSeq hq
  rcases eq_or_lt_of_le hαnonneg with rfl | hαpos
  · let ν : ℝ := Real.sqrt (γ / 2)
    have hνpos : 0 < ν := Real.sqrt_pos.mpr (by positivity)
    have hνsq : ν ^ 2 = γ / 2 := Real.sq_sqrt (by positivity)
    have hb_eq : b = hwLanczos ν := by
      ext n
      rw [b_eq_sqrt_of_isQuadraticLanczos hb.toIsLanczosSeq hq le_top, hwLanczos_apply,
        ← Real.sqrt_sq hνpos.le, ← Real.sqrt_mul (sq_nonneg ν), hνsq]
      congr 1; ring
    subst hb_eq
    refine ⟨hwAmp ν, hw_isKrylovTrajectoryInf ν,
      fun t ↦ hw_saturates_dispersion_bound ν hνpos.le t, fun t ↦ ?_⟩
    rw [ite_eq_left rfl, hw_complexity_eq, mul_pow, hνsq]
  · let ν : ℝ := Real.sqrt α / 2
    let η : ℝ := 2 * γ / α
    have hνpos : 0 < ν := by dsimp [ν]; positivity
    have hηpos : 0 < η := by dsimp [η]; positivity
    have hνsq : ν ^ 2 = α / 4 := by
      dsimp [ν]; rw [div_pow, Real.sq_sqrt hαpos.le]; norm_num
    have hb_eq : b = sykLanczos η ν := by
      ext n
      rcases n with _ | m
      · rw [hb.toIsLanczosSeq.b_zero, sykLanczos_zero]
      · rw [b_eq_sqrt_of_isQuadraticLanczos hb.toIsLanczosSeq hq le_top, sykLanczos_succ,
          ← Real.sqrt_sq hνpos.le, ← Real.sqrt_mul (sq_nonneg ν), hνsq]
        congr 1
        dsimp [η]
        have hαne : α ≠ 0 := hαpos.ne'
        push_cast; field_simp [hαne]; ring
    subst hb_eq
    refine ⟨sykAmp η ν, syk_isKrylovTrajectoryInf η ν hηpos,
      fun t ↦ syk_saturates_dispersion_bound η ν hηpos hνpos.le t, fun t ↦ ?_⟩
    rw [ite_eq_right hαpos.ne', syk_complexity_eq η ν hηpos t]
    dsimp [η, ν]; ring

end

end Papers.arxiv_2202_05006
