module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Senbao Jiang, Xiaofan Li, "A Modified Trapezoidal Rule for a Class of Weakly Singular Integrals
in n Dimensions", arXiv:2208.09753 (v1), https://arxiv.org/abs/2208.09753. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_09753.FourierModeEstimate

import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Asymptotic Quadrature Error Estimates for the Modified Trapezoidal Rule

This module proves the core asymptotic quadrature error theorems for the modified trapezoidal rule
on `ℝⁿ` with weakly singular kernels `s` multiplied by monomials `x^ξ` and smooth test functions
`g` (compactly supported `C^N` or Schwartz `𝓢(ℝⁿ, ℝ)`) whose derivatives of orders `1` through `p`
vanish at the origin:

* The scaled Poisson summation identity linking `T_h[g · s_ξ · Ψ(·/h)] - ∫ g · s_ξ · Ψ(·/h)` to
  the sum of nonzero Fourier modes `∑'_{k ≠ 0} I_ξ(h, k)`.
* The main asymptotic expansion theorem (`secondMainTheorem_compact`, `secondMainTheorem_schwartz`):
  for all `h > 0`,
  `|∫ g s x^ξ - T_h^0[g s x^ξ] - g(0) h^(|ξ|₁ + s.δ) c(ξ)| ≤ C h^(p + 1 + s.δ + |ξ|₁)`,
  where `c(ξ) = quadratureConst s ξ ∈ ℝ` depends only on `s` and `ξ`.
* The bounded-degree multi-index specialization (`corollary_good_function_compact`,
  `corollary_good_function_schwartz`, `corollary_good_function`) for `|ξ|₁ ≤ p`.
* The unshifted trapezoidal rule convergence rate (`corollary_trapezoidal_alone_compact`,
  `corollary_trapezoidal_alone_schwartz`, `corollary_trapezoidal_alone`) when all derivatives of
  orders `0` through `p` vanish at the origin.

## Main declarations

* `HasPolyDecayDeriv.secondMainTheorem`: unified master asymptotic quadrature
  error estimate holding for all `h > 0`.
* `secondMainTheorem_compact`,
  `secondMainTheorem_schwartz`: main asymptotic quadrature error theorems for
  `C_c^N` and Schwartz test functions.
* `corollary_good_function_compact`,
  `corollary_good_function_schwartz`,
  `corollary_good_function`: specialization for `|ξ|₁ ≤ p`.
* `corollary_trapezoidal_alone_compact`,
  `corollary_trapezoidal_alone_schwartz`,
  `corollary_trapezoidal_alone`: punctured trapezoidal convergence rate when
  `∂^α g(0) = 0` for all `|α|₁ ≤ p`.

## Source correspondence

Corresponds to Section 3 of Senbao Jiang and Xiaofan Li, *A Modified Trapezoidal Rule for a
Class of Weakly Singular Integrals in $n$ Dimensions* (`arXiv:2208.09753v1`):
* Scaled Poisson summation (equations (274)–(287)) and Claim 3.5.1 (`TechnicalLemma`, re-exported
  via `FourierModeEstimate`: `claim_fourierMode_estimate_compact`,
  `claim_fourierMode_estimate_schwartz`).
* Theorem 3.5 (`theorem:Second Main Thm`) and Remark 3.2: `HasPolyDecayDeriv.secondMainTheorem`,
  `secondMainTheorem_compact`, `secondMainTheorem_schwartz`.
* Corollary 3.6 (`corollary:good function`): `corollary_good_function_compact`,
  `corollary_good_function_schwartz`, `corollary_good_function`.
* Corollary 3.7 (`corollary:estimate of trapez alone`): `corollary_trapezoidal_alone_compact`,
  `corollary_trapezoidal_alone_schwartz`, `corollary_trapezoidal_alone`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09753

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform Real RealInnerProductSpace SchwartzMap

section MainErrorTheorems

variable {n : ℕ}

/-- Multivariate Poisson summation formula on `ℝⁿ`: if `f : EuclideanSpace ℝ (Fin n) → ℂ` is
continuous, satisfies `‖f x‖ ≤ C / (1 + ‖x‖) ^ (n + ν)` for some `C, ν` with `0 < ν` and all
`x ∈ ℝⁿ`, and `m ↦ ‖𝓕 f (EuclideanSpace.intPoint m)‖` is summable over `ℤⁿ`, then
`∑' m : ℤⁿ, 𝓕 f (EuclideanSpace.intPoint m) = ∑' k : ℤⁿ, f (EuclideanSpace.intPoint k)`. -/
theorem poissonSummationFormula {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Continuous f) {C ν : ℝ} (hν : 0 < ν)
    (hdecay : ∀ x : EuclideanSpace ℝ (Fin n), ‖f x‖ ≤ C / (1 + ‖x‖) ^ ((n : ℝ) + ν))
    (hFf : Summable fun m : Fin n → ℤ ↦ ‖𝓕 f (EuclideanSpace.intPoint m)‖) :
    ∑' m : Fin n → ℤ, 𝓕 f (EuclideanSpace.intPoint m) =
      ∑' k : Fin n → ℤ, f (EuclideanSpace.intPoint k) :=
  (EuclideanSpace.tsum_eq_tsum_fourier_of_decay_of_summable_norm hf hν hdecay hFf).symm

/-- Every compactly supported `C^{n+1}` function `f : EuclideanSpace ℝ (Fin n) → ℂ` satisfies the
polynomial decay bound, lattice Fourier-transform summability, and Poisson summation identity. -/
theorem poissonSummation_hyps_of_contDiff_hasCompactSupport
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ContDiff ℝ (n + 1 : ℕ) f)
    (hsupp : HasCompactSupport f) :
    (∃ C > 0, ∃ ν > 0, ∀ x : EuclideanSpace ℝ (Fin n),
        ‖f x‖ ≤ C / (1 + ‖x‖) ^ ((n : ℝ) + ν)) ∧
      (Summable fun m : Fin n → ℤ ↦ ‖𝓕 f (EuclideanSpace.intPoint m)‖) ∧
      (∑' m : Fin n → ℤ, 𝓕 f (EuclideanSpace.intPoint m) =
        ∑' k : Fin n → ℤ, f (EuclideanSpace.intPoint k)) := by
  have hdecay : ∃ C > 0, ∃ ν > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖f x‖ ≤ C / (1 + ‖x‖) ^ ((n : ℝ) + ν) := by
    obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
    set R := max R₀ 0
    have hR0 : 0 ≤ R := le_max_right _ _
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_bound_of_continuousOn
        hf.continuous.continuousOn
    have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 (Metric.mem_closedBall_self hR0))
    refine ⟨(M + 1) * (1 + R) ^ ((n : ℝ) + 1), by positivity, 1, one_pos, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport f
    · have hxr : ‖x‖ ≤ R := (mem_closedBall_zero_iff.1 (hR₀ hx)).trans (le_max_left _ _)
      have hpos : 0 < (1 + ‖x‖) ^ ((n : ℝ) + 1) := by positivity
      rw [le_div_iff₀ hpos]
      calc ‖f x‖ * (1 + ‖x‖) ^ ((n : ℝ) + 1)
          ≤ M * (1 + ‖x‖) ^ ((n : ℝ) + 1) := by
            gcongr
            exact hM x (mem_closedBall_zero_iff.2 hxr)
        _ ≤ (M + 1) * (1 + R) ^ ((n : ℝ) + 1) := by
            gcongr
            linarith
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      positivity
  have hN : n < n + 1 := Nat.lt_succ_self n
  refine ⟨hdecay,
    EuclideanSpace.summable_norm_fourier_of_contDiff_hasCompactSupport hN hf hsupp,
    (EuclideanSpace.tsum_eq_tsum_fourier_of_contDiff_hasCompactSupport hN hf hsupp).symm⟩

/-- Every Schwartz function `f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)` satisfies the polynomial decay
bound, lattice Fourier-transform summability, and Poisson summation identity. -/
theorem poissonSummation_hyps_of_schwartz (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∃ C > 0, ∃ ν > 0, ∀ x : EuclideanSpace ℝ (Fin n),
        ‖f x‖ ≤ C / (1 + ‖x‖) ^ ((n : ℝ) + ν)) ∧
      (Summable fun m : Fin n → ℤ ↦
        ‖𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) (EuclideanSpace.intPoint m)‖) ∧
      (∑' m : Fin n → ℤ, 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) (EuclideanSpace.intPoint m) =
        ∑' k : Fin n → ℤ, f (EuclideanSpace.intPoint k)) := by
  have hdecay : ∃ C > 0, ∃ ν > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖f x‖ ≤ C / (1 + ‖x‖) ^ ((n : ℝ) + ν) := by
    have hsem :=
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n + 1, 0)) le_rfl le_rfl f
    set C :=
      (2 : ℝ) ^ (n + 1) * ((Finset.Iic (n + 1, 0)).sup fun p ↦ SchwartzMap.seminorm ℝ p.1 p.2) f
    refine ⟨C + 1, by positivity, 1, one_pos, fun x ↦ ?_⟩
    have hx : (1 + ‖x‖) ^ (n + 1) * ‖f x‖ ≤ C := by
      simpa [norm_iteratedFDeriv_zero] using hsem x
    have hr : (1 + ‖x‖) ^ ((n : ℝ) + 1) = (1 + ‖x‖) ^ (n + 1) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [hr, le_div_iff₀ (by positivity)]
    calc ‖f x‖ * (1 + ‖x‖) ^ (n + 1)
        = (1 + ‖x‖) ^ (n + 1) * ‖f x‖ := mul_comm _ _
      _ ≤ C := hx
      _ ≤ C + 1 := by linarith
  have hsum : Summable fun m : Fin n → ℤ ↦
      ‖𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) (EuclideanSpace.intPoint m)‖ := by
    simpa only [inv_one, one_smul] using
      EuclideanSpace.summable_norm_fourier_inv_smul_schwartz f one_pos
  have htsum :
      ∑' m : Fin n → ℤ, 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) (EuclideanSpace.intPoint m) =
        ∑' k : Fin n → ℤ, f (EuclideanSpace.intPoint k) := by
    have h := EuclideanSpace.tsum_smul_eq_tsum_fourier_inv_smul_schwartz f one_pos
    simpa only [Complex.ofReal_one, one_pow, one_mul, inv_one, one_smul] using h.symm
  exact ⟨hdecay, hsum, htsum⟩

/-- Scaled Poisson summation identity for `f_{Ψ, h}(x) = g(x) s(x) x^ξ Ψ(h⁻¹ • x)`: for any `g`
satisfying `HasPolyDecayDeriv N g` with `n < N` and any `h > 0`, the Fourier modes `I_ξ(h, k)` are
summable over `ℤⁿ \ {0}` and `(T_h[f_{Ψ, h}] - ∫ f_{Ψ, h} : ℂ) = ∑'_{k ≠ 0} I_ξ(h, k)`. -/
private lemma fullTrapezoidal_sub_integral_eq_tsum_fourierMode {N : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasPolyDecayDeriv N g)
    (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) (hN_dim : n < N) {h : ℝ} (hh : 0 < h) :
    Summable (fun k : {k : Fin n → ℤ // k ≠ 0} ↦ fourierMode s ξ g h k.1) ∧
    ((fullTrapezoidal h (fun x ↦ g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x)) -
        ∫ x, g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x) : ℝ) : ℂ) =
      ∑' k : {k : Fin n → ℤ // k ≠ 0}, fourierMode s ξ g h k.1 := by
  let fR : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x)
  let fC : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (fR x : ℂ)
  let fScaled : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ fC (h • x)
  obtain ⟨hf_cd, _⟩ := hg.contDiff_and_integrable_cutoff_prod s ξ hh
  -- 1. Polynomial decay `‖fScaled x‖ ≤ C / (1 + ‖x‖)^(n + 1)` from `HasPolyDecayDeriv`.
  have hψ_temp := hasTemperateGrowth_kernel_monomial_cutoff s ξ hh
  obtain ⟨K, Cψ, hCψ⟩ := hψ_temp.2 0
  have hCψ0 : 0 ≤ Cψ := by
    have h0 := hCψ 0; simp only [norm_zero, add_zero, one_pow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  obtain ⟨Bg, _, hBg⟩ := hg.decay (K + n + 1) 0 (Nat.zero_le N)
  have hfC_decay : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖fC x‖ ≤ (Bg * Cψ) / (1 + ‖x‖) ^ ((n : ℝ) + 1) := by
    intro x
    have h1 : (1 + ‖x‖) ^ (K + n + 1) * |g x| ≤ Bg := by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hBg x
    have h2 : |s x * monomial ξ x * radialCutoff n (h⁻¹ • x)| ≤ Cψ * (1 + ‖x‖) ^ K := by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hCψ x
    have hr : (1 + ‖x‖) ^ ((n : ℝ) + 1) = (1 + ‖x‖) ^ (n + 1) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [hr, le_div_iff₀ (by positivity)]
    have hfC_norm : ‖fC x‖ = |g x| * |s x * monomial ξ x * radialCutoff n (h⁻¹ • x)| := by
      simp only [fC, fR, Complex.norm_real, Real.norm_eq_abs,
        show g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x) =
          g x * (s x * monomial ξ x * radialCutoff n (h⁻¹ • x)) by ring, abs_mul]
    rw [hfC_norm]
    have hpow_split : (1 + ‖x‖) ^ (K + n + 1) = (1 + ‖x‖) ^ K * (1 + ‖x‖) ^ (n + 1) := by
      rw [← pow_add, add_assoc]
    calc |g x| * |s x * monomial ξ x * radialCutoff n (h⁻¹ • x)| * (1 + ‖x‖) ^ (n + 1)
        ≤ |g x| * (Cψ * (1 + ‖x‖) ^ K) * (1 + ‖x‖) ^ (n + 1) := by gcongr
      _ = Cψ * ((1 + ‖x‖) ^ (K + n + 1) * |g x|) := by rw [hpow_split]; ring
      _ ≤ Cψ * Bg := mul_le_mul_of_nonneg_left h1 hCψ0
      _ = Bg * Cψ := mul_comm _ _
  have hfScaled_decay : ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖fScaled x‖ ≤ C / (1 + ‖x‖) ^ ((n : ℝ) + 1) := by
    let α : ℝ := max (h⁻¹) 1
    have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨Bg * Cψ * α ^ ((n : ℝ) + 1), fun x ↦ ?_⟩
    have hcomp : 1 + ‖x‖ ≤ α * (1 + ‖h • x‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
      have h1 : 1 ≤ α := le_max_right _ _
      have h2 : h⁻¹ ≤ α := le_max_left _ _
      have h3 : ‖x‖ ≤ α * (h * ‖x‖) := by
        calc ‖x‖ = h⁻¹ * (h * ‖x‖) := by rw [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]
          _ ≤ α * (h * ‖x‖) := mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith
    have hpow_le :
        (1 + ‖x‖) ^ ((n : ℝ) + 1) ≤ α ^ ((n : ℝ) + 1) * (1 + ‖h • x‖) ^ ((n : ℝ) + 1) := by
      rw [← Real.mul_rpow hα_pos.le (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hcomp (by positivity)
    have hstep : 1 / (1 + ‖h • x‖) ^ ((n : ℝ) + 1) ≤
        α ^ ((n : ℝ) + 1) / (1 + ‖x‖) ^ ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact hpow_le
    calc ‖fScaled x‖ = ‖fC (h • x)‖ := rfl
      _ ≤ (Bg * Cψ) / (1 + ‖h • x‖) ^ ((n : ℝ) + 1) := hfC_decay (h • x)
      _ = (Bg * Cψ) * (1 / (1 + ‖h • x‖) ^ ((n : ℝ) + 1)) := by ring
      _ ≤ (Bg * Cψ) * (α ^ ((n : ℝ) + 1) / (1 + ‖x‖) ^ ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (Bg * Cψ * α ^ ((n : ℝ) + 1)) / (1 + ‖x‖) ^ ((n : ℝ) + 1) := by ring
  -- 2. Summability of `k ↦ ‖fourierMode s ξ g h k‖` over `ℤⁿ \ {0}` from IBP + `n < N`.
  have hsum_modes_norm : Summable fun k : {k : Fin n → ℤ // k ≠ 0} ↦ ‖fourierMode s ξ g h k.1‖ := by
    let I : Fin n → ℝ := fun j ↦ ∫ x, ‖partialDerivPow j N fR x‖
    set M : ℝ := ∑ j : Fin n, I j
    have hI0 : ∀ j : Fin n, 0 ≤ I j := fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _
    have hsup := EuclideanSpace.summable_sup_abs_pow_inv_compl_zero hN_dim
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hsup.mul_left ((h / (2 * Real.pi)) ^ N * M))
    rw [hg.fourierMode_eq_ibp s ξ hh k.2, norm_mul, norm_pow, norm_div, norm_mul, norm_neg,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hh.le, Complex.norm_mul,
      Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
    have hF_le :
        ‖𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦
            ((partialDerivPow (maxCoord k.1 s.n_pos) N fR x : ℝ) : ℂ))
          (h⁻¹ • EuclideanSpace.intPoint k.1)‖ ≤ M := by
      refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
      have hcongr :
          (∫ x, ‖((partialDerivPow (maxCoord k.1 s.n_pos) N fR x : ℝ) : ℂ)‖) =
            I (maxCoord k.1 s.n_pos) := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ by simp [Complex.norm_real])
      rw [hcongr]
      exact Finset.single_le_sum (fun j _ ↦ hI0 j) (Finset.mem_univ _)
    have habs_eq : |(k.1 (maxCoord k.1 s.n_pos) : ℝ)| =
        ((Finset.univ.sup fun i : Fin n ↦ (k.1 i).natAbs : ℕ) : ℝ) := by
      rw [← natAbs_maxCoord k.1 s.n_pos, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [habs_eq]
    have hsplit :
        (h / (2 * Real.pi * ((Finset.univ.sup fun i : Fin n ↦ (k.1 i).natAbs : ℕ) : ℝ))) ^ N =
          (h / (2 * Real.pi)) ^ N *
            (((Finset.univ.sup fun i : Fin n ↦ (k.1 i).natAbs : ℕ) : ℝ) ^ N)⁻¹ := by
      rw [div_mul_eq_div_div, div_eq_mul_inv, mul_pow, inv_pow]
    rw [hsplit]
    calc (h / (2 * Real.pi)) ^ N *
            (((Finset.univ.sup fun i : Fin n ↦ (k.1 i).natAbs : ℕ) : ℝ) ^ N)⁻¹ *
            ‖𝓕 (fun x ↦ ((partialDerivPow (maxCoord k.1 s.n_pos) N fR x : ℝ) : ℂ))
              (h⁻¹ • EuclideanSpace.intPoint k.1)‖
        ≤ (h / (2 * Real.pi)) ^ N *
            (((Finset.univ.sup fun i : Fin n ↦ (k.1 i).natAbs : ℕ) : ℝ) ^ N)⁻¹ * M :=
          mul_le_mul_of_nonneg_left hF_le (by positivity)
      _ = (h / (2 * Real.pi)) ^ N * M *
            (((Finset.univ.sup fun i : Fin n ↦ (k.1 i).natAbs : ℕ) : ℝ) ^ N)⁻¹ := by ring
  have hsum_modes : Summable fun k : {k : Fin n → ℤ // k ≠ 0} ↦ fourierMode s ξ g h k.1 :=
    hsum_modes_norm.of_norm
  -- 3. Apply `EuclideanSpace.tsum_eq_tsum_fourier_of_decay_of_summable_norm` to `fScaled`.
  have hcov (m : Fin n → ℤ) :
      𝓕 fScaled (EuclideanSpace.intPoint m) =
        ((h ^ n : ℝ) : ℂ)⁻¹ * fourierMode s ξ g h m := by
    have hc := TauCeti.fourier_comp_smul fC h (EuclideanSpace.intPoint m)
    rw [finrank_euclideanSpace_fin, abs_of_pos (pow_pos hh n), Complex.real_smul,
      Complex.ofReal_inv] at hc
    simpa [fScaled, fC, fR, fourierMode_def] using hc
  have hsum_all_modes_norm : Summable fun m : Fin n → ℤ ↦ ‖fourierMode s ξ g h m‖ := by
    have hind : Summable ({m : Fin n → ℤ | m ≠ 0}.indicator fun m ↦ ‖fourierMode s ξ g h m‖) :=
      (summable_subtype_iff_indicator (s := {m : Fin n → ℤ | m ≠ 0})).1 hsum_modes_norm
    refine hind.congr_cofinite ?_
    filter_upwards [(Set.finite_singleton (0 : Fin n → ℤ)).compl_mem_cofinite] with m hm
    have hm0 : m ≠ 0 := hm
    exact Set.indicator_of_mem hm0 _
  have hsum_fScaled_norm :
      Summable fun m : Fin n → ℤ ↦ ‖𝓕 fScaled (EuclideanSpace.intPoint m)‖ := by
    refine (hsum_all_modes_norm.mul_left ((h ^ n)⁻¹)).congr fun m ↦ ?_
    rw [hcov m, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hh.le n)]
  obtain ⟨Cdec, hCdec⟩ := hfScaled_decay
  have hcont_fScaled : Continuous fScaled :=
    (Complex.continuous_ofReal.comp hf_cd.continuous).comp (continuous_const_smul h)
  have hpoiss := EuclideanSpace.tsum_eq_tsum_fourier_of_decay_of_summable_norm
    hcont_fScaled one_pos hCdec hsum_fScaled_norm
  have hpoiss_scaled :
      ((h ^ n : ℝ) : ℂ) * ∑' k : Fin n → ℤ, fC (h • EuclideanSpace.intPoint k) =
        ∑' m : Fin n → ℤ, fourierMode s ξ g h m := by
    have h1 : ∑' k : Fin n → ℤ, fC (h • EuclideanSpace.intPoint k) = ∑' m : Fin n → ℤ,
        ((h ^ n : ℝ) : ℂ)⁻¹ * fourierMode s ξ g h m := by
      simpa only [fScaled, hcov] using hpoiss
    rw [h1, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hne : ((h ^ n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pow_ne_zero n hh.ne')
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hzero_mode : fourierMode s ξ g h 0 = ((∫ x, fR x : ℝ) : ℂ) := by
    rw [fourierMode_def, EuclideanSpace.intPoint_zero, smul_zero, Real.fourier_eq]
    have hint_eq : (∫ v : EuclideanSpace ℝ (Fin n), 𝐞 (-⟪v, (0 : EuclideanSpace ℝ (Fin n))⟫) •
        (fR v : ℂ)) = ∫ v : EuclideanSpace ℝ (Fin n), (fR v : ℂ) := by
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      simp
    rw [hint_eq]
    exact integral_ofReal (𝕜 := ℂ) (f := fR)
  have hsum_all_C : Summable fun m : Fin n → ℤ ↦ fourierMode s ξ g h m :=
    hsum_all_modes_norm.of_norm
  have hsplit_tsum :
      ∑' m : Fin n → ℤ, fourierMode s ξ g h m =
        fourierMode s ξ g h 0 + ∑' k : {k : Fin n → ℤ // k ≠ 0}, fourierMode s ξ g h k.1 := by
    have hsub := hsum_all_C.tsum_eq_add_tsum_ite (0 : Fin n → ℤ)
    rw [hsub]
    congr 1
    have hsupp : Function.support (fun x : Fin n → ℤ ↦ if x = 0 then 0 else fourierMode s ξ g h x) ⊆
        {x : Fin n → ℤ | x ≠ 0} := fun x hx ↦ by
      rw [Function.mem_support] at hx
      intro h0
      exact hx (by simp [h0])
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    refine tsum_congr fun k ↦ ?_
    have hk0 : k.1 ≠ 0 := k.2
    simp [hk0]
  have hLHS : ((fullTrapezoidal h fR : ℝ) : ℂ) =
      ((h ^ n : ℝ) : ℂ) * ∑' k : Fin n → ℤ, fC (h • EuclideanSpace.intPoint k) := by
    rw [fullTrapezoidal_def, Complex.ofReal_mul, Complex.ofReal_tsum]
  refine ⟨hsum_modes, ?_⟩
  rw [Complex.ofReal_sub, hLHS, hpoiss_scaled, hsplit_tsum, hzero_mode, add_sub_cancel_left]

/-- Master asymptotic quadrature error estimate under `HasPolyDecayDeriv N g`, holding
unconditionally for all `h > 0`. -/
theorem HasPolyDecayDeriv.secondMainTheorem {N p : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasPolyDecayDeriv N g) (s : WeaklySingularKernel n) (ξ : Fin n → ℕ)
    (hN : max ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) (n : ℝ) < N)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ p → multiPartialDeriv α g 0 = 0) :
    ∃ C > 0, ∀ h : ℝ, 0 < h →
      |(∫ x, g x * s x * monomial ξ x) -
          puncturedTrapezoidal h (fun x ↦ g x * s x * monomial ξ x) -
          g 0 * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) * quadratureConst s ξ| ≤
        C * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) := by
  have hN_deg : (p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) < N :=
    lt_of_le_of_lt (le_max_left _ _) hN
  have hN_dim : n < N := by
    have : (n : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    exact_mod_cast this
  have hpN : p + 1 ≤ N := by
    have hlt : (p : ℝ) + 1 < N := by
      linarith [s.hδ_pos, Nat.cast_nonneg (α := ℝ) (∑ i : Fin n, ξ i)]
    exact_mod_cast hlt.le
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hg.exists_cutoff_ball_estimate hpN hg_vanish s ξ
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := hg.claim_fourierMode_estimate s ξ hN_deg hg_vanish
  have hlat_N :
      Summable fun k : {k : Fin n → ℤ // k ≠ 0} ↦ ‖EuclideanSpace.intPoint k.1‖ ^ (-(N : ℝ)) := by
    have hν : (0 : ℝ) < (N : ℝ) - (n : ℝ) := by
      have : (n : ℝ) < (N : ℝ) := by exact_mod_cast hN_dim
      linarith
    simpa [add_sub_cancel] using
      EuclideanSpace.summable_norm_rpow_neg_compl_zero n hν
  set SL : ℝ := ∑' k : {k : Fin n → ℤ // k ≠ 0}, ‖EuclideanSpace.intPoint k.1‖ ^ (-(N : ℝ))
  have hSL0 : 0 ≤ SL := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  obtain ⟨Cbig, hCbig_pos, hCbig⟩ := hg.exists_bound_puncturedTrapezoidal_ge_one s ξ
  set I_abs : ℝ := |∫ x, g x * s x * monomial ξ x|
  set C_ge1 : ℝ := I_abs + Cbig + |g 0 * quadratureConst s ξ| + 1
  refine ⟨max (C₁ + C₂ * SL) C_ge1, by positivity, fun h hh ↦ ?_⟩
  by_cases hh1 : h ≤ 1
  · obtain ⟨hf_psi, hf_one_sub⟩ := hg.integrable_mul_cutoff_pieces s ξ (h := h)
    have hsplit := integral_sub_puncturedTrapezoidal_eq_split hh hf_one_sub hf_psi
    have hpoiss := fullTrapezoidal_sub_integral_eq_tsum_fourierMode hg s ξ hN_dim hh
    have hpart1 := hC₁ h hh
    have hN_sξ : s.δ + (∑ i : Fin n, ξ i : ℕ) < N := by
      linarith [Nat.cast_nonneg (α := ℝ) p]
    have hc2_eq := ofReal_quadratureConst2_eq_tsum s ξ hN_sξ
    have hsum_W := summable_spectralWeight_div_pow s ξ hN_dim
    have hpart2 :
        |(∫ x, g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x)) -
            fullTrapezoidal h (fun x ↦ g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x)) +
            g 0 * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) * quadratureConst2 s ξ| ≤
          (C₂ * SL) * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) := by
      have hcast :
          (((∫ x, g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x)) -
              fullTrapezoidal h (fun x ↦ g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x)) +
              g 0 * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) * quadratureConst2 s ξ : ℝ) : ℂ) =
            -(∑' k : {k : Fin n → ℤ // k ≠ 0},
                (fourierMode s ξ g h k.1 -
                  (g 0 : ℂ) * spectralWeight s ξ N k.1 *
                    ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
                    ((2 * Real.pi * (k.1 (maxCoord k.1 s.n_pos) : ℝ) : ℂ) ^ N)⁻¹)) := by
        have h1 :
            (((∫ x, g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x)) -
                fullTrapezoidal h (fun x ↦ g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x)) :
                  ℝ) : ℂ) =
              -(∑' k : {k : Fin n → ℤ // k ≠ 0}, fourierMode s ξ g h k.1) := by
          have := hpoiss.2
          rw [Complex.ofReal_sub] at this ⊢
          linear_combination -this
        have hsum_scaled : Summable fun k : {k : Fin n → ℤ // k ≠ 0} ↦
            (g 0 : ℂ) * spectralWeight s ξ N k.1 *
              ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
              ((2 * Real.pi * (k.1 (maxCoord k.1 s.n_pos) : ℝ) : ℂ) ^ N)⁻¹ := by
          refine (hsum_W.mul_left
            ((g 0 : ℂ) * ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ))).congr fun k ↦ by ring
        have htsum_scaled :
            (g 0 : ℂ) * ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
                (quadratureConst2 s ξ : ℂ) =
              ∑' k : {k : Fin n → ℤ // k ≠ 0},
                (g 0 : ℂ) * spectralWeight s ξ N k.1 *
                  ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
                  ((2 * Real.pi * (k.1 (maxCoord k.1 s.n_pos) : ℝ) : ℂ) ^ N)⁻¹ := by
          rw [hc2_eq, ← tsum_mul_left]
          refine tsum_congr fun k ↦ by ring
        rw [hpoiss.1.tsum_sub hsum_scaled, neg_sub, ← htsum_scaled,
          Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, h1]
        ring
      have hnorm_eq :
          |(∫ x, g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x)) -
              fullTrapezoidal h (fun x ↦ g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x)) +
              g 0 * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) * quadratureConst2 s ξ| =
            ‖∑' k : {k : Fin n → ℤ // k ≠ 0},
                (fourierMode s ξ g h k.1 -
                  (g 0 : ℂ) * spectralWeight s ξ N k.1 *
                    ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
                    ((2 * Real.pi * (k.1 (maxCoord k.1 s.n_pos) : ℝ) : ℂ) ^ N)⁻¹)‖ := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast, norm_neg]
      rw [hnorm_eq]
      have hmaj := (hlat_N.mul_left C₂).mul_right
        (h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)))
      have hbd : ∀ k : {k : Fin n → ℤ // k ≠ 0},
          ‖fourierMode s ξ g h k.1 -
              (g 0 : ℂ) * spectralWeight s ξ N k.1 *
                ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
                ((2 * Real.pi * (k.1 (maxCoord k.1 s.n_pos) : ℝ) : ℂ) ^ N)⁻¹‖ ≤
            C₂ * ‖EuclideanSpace.intPoint k.1‖ ^ (-(N : ℝ)) *
              h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) := fun k ↦ by
        have hpos_eq :
            (g 0 : ℂ) * spectralWeight s ξ N k.1 *
                ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
                ((2 * Real.pi * (k.1 (maxCoord k.1 s.n_pos) : ℝ) : ℂ) ^ N)⁻¹ =
              (g 0 : ℂ) * posSpectralWeight s ξ N k.1 *
                ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
                ((2 * Real.pi * (maxCoordAbs k.1 s.n_pos : ℝ) : ℂ) ^ N)⁻¹ := by
          have hw := (posSpectralWeight_mul_inv_pow_eq s ξ N k.2).symm
          calc (g 0 : ℂ) * spectralWeight s ξ N k.1 *
                ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
                ((2 * Real.pi * (k.1 (maxCoord k.1 s.n_pos) : ℝ) : ℂ) ^ N)⁻¹
              = (g 0 : ℂ) * ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
                  (spectralWeight s ξ N k.1 *
                    ((2 * Real.pi * (k.1 (maxCoord k.1 s.n_pos) : ℝ) : ℂ) ^ N)⁻¹) := by ring
            _ = (g 0 : ℂ) * ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
                  (posSpectralWeight s ξ N k.1 *
                    ((2 * Real.pi * (maxCoordAbs k.1 s.n_pos : ℝ) : ℂ) ^ N)⁻¹) := by rw [hw]
            _ = (g 0 : ℂ) * posSpectralWeight s ξ N k.1 *
                  ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
                  ((2 * Real.pi * (maxCoordAbs k.1 s.n_pos : ℝ) : ℂ) ^ N)⁻¹ := by ring
        rw [hpos_eq]
        exact hC₂ h hh k.1 k.2
      have hsum_norm : Summable fun k : {k : Fin n → ℤ // k ≠ 0} ↦
          ‖fourierMode s ξ g h k.1 -
              (g 0 : ℂ) * spectralWeight s ξ N k.1 *
                ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
                ((2 * Real.pi * (k.1 (maxCoord k.1 s.n_pos) : ℝ) : ℂ) ^ N)⁻¹‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hmaj
      calc ‖∑' k : {k : Fin n → ℤ // k ≠ 0},
              (fourierMode s ξ g h k.1 -
                (g 0 : ℂ) * spectralWeight s ξ N k.1 *
                  ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
                  ((2 * Real.pi * (k.1 (maxCoord k.1 s.n_pos) : ℝ) : ℂ) ^ N)⁻¹)‖
          ≤ ∑' k : {k : Fin n → ℤ // k ≠ 0},
              ‖fourierMode s ξ g h k.1 -
                (g 0 : ℂ) * spectralWeight s ξ N k.1 *
                  ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
                  ((2 * Real.pi * (k.1 (maxCoord k.1 s.n_pos) : ℝ) : ℂ) ^ N)⁻¹‖ :=
            norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' k : {k : Fin n → ℤ // k ≠ 0},
              C₂ * ‖EuclideanSpace.intPoint k.1‖ ^ (-(N : ℝ)) *
                h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) :=
            hsum_norm.tsum_le_tsum hbd hmaj
        _ = (C₂ * SL) * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) := by
            rw [tsum_mul_right, tsum_mul_left]
    have halg :
        (∫ x, g x * s x * monomial ξ x) -
            puncturedTrapezoidal h (fun x ↦ g x * s x * monomial ξ x) -
            g 0 * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) * quadratureConst s ξ =
          ((∫ x, g x * s x * monomial ξ x * (1 - radialCutoff n (h⁻¹ • x))) -
              g 0 * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) * quadratureConst1 s ξ) +
            ((∫ x, g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x)) -
              fullTrapezoidal h (fun x ↦ g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x)) +
              g 0 * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) * quadratureConst2 s ξ) := by
      rw [hsplit, quadratureConst_def]
      ring
    rw [halg]
    have htri := abs_add_le
      ((∫ x, g x * s x * monomial ξ x * (1 - radialCutoff n (h⁻¹ • x))) -
          g 0 * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) * quadratureConst1 s ξ)
      ((∫ x, g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x)) -
          fullTrapezoidal h (fun x ↦ g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x)) +
          g 0 * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) * quadratureConst2 s ξ)
    have hpow_nn : 0 ≤ h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) :=
      Real.rpow_nonneg hh.le _
    calc _ ≤ (C₁ + C₂ * SL) * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) := by linarith
      _ ≤ max (C₁ + C₂ * SL) C_ge1 * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nn
  · have hh_ge1 : 1 ≤ h := le_of_not_ge hh1
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hξ_nn : (0 : ℝ) ≤ ((∑ i : Fin n, ξ i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hpow_ge1 : (1 : ℝ) ≤ h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) :=
      Real.one_le_rpow hh_ge1 (by linarith [s.hδ_pos, hp_nn, hξ_nn])
    have hpow_mono : h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) ≤
        h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) :=
      Real.rpow_le_rpow_of_exponent_le hh_ge1 (by linarith [hp_nn])
    have hT := hCbig h hh_ge1
    have htri :
        |(∫ x, g x * s x * monomial ξ x) -
            puncturedTrapezoidal h (fun x ↦ g x * s x * monomial ξ x) -
            g 0 * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) * quadratureConst s ξ| ≤
          I_abs + Cbig +
            |g 0 * quadratureConst s ξ| * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) := by
      have h1 := abs_sub ((∫ x, g x * s x * monomial ξ x) -
          puncturedTrapezoidal h (fun x ↦ g x * s x * monomial ξ x))
        (g 0 * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) * quadratureConst s ξ)
      have h2 := abs_sub (∫ x, g x * s x * monomial ξ x)
        (puncturedTrapezoidal h (fun x ↦ g x * s x * monomial ξ x))
      have h3 : |g 0 * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) * quadratureConst s ξ| =
          |g 0 * quadratureConst s ξ| * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) := by
        rw [show g 0 * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) * quadratureConst s ξ =
          (g 0 * quadratureConst s ξ) * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) by ring,
          abs_mul, abs_of_nonneg (Real.rpow_nonneg hh.le _)]
      linarith
    have hpow_nn : 0 ≤ h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) :=
      Real.rpow_nonneg hh.le _
    have hbd : I_abs + Cbig +
        |g 0 * quadratureConst s ξ| * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) ≤
        C_ge1 * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) := by
      have h1 : I_abs + Cbig ≤
          (I_abs + Cbig) * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) :=
        le_mul_of_one_le_right (by positivity) hpow_ge1
      have h2 : |g 0 * quadratureConst s ξ| * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) ≤
          |g 0 * quadratureConst s ξ| * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) :=
        mul_le_mul_of_nonneg_left hpow_mono (abs_nonneg _)
      simp only [C_ge1]
      nlinarith
    exact htri.trans (hbd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow_nn))

/-- Asymptotic quadrature error estimate for compactly supported `C^N` test functions: for
`g ∈ C_c^N(ℝⁿ)` with `N > max (p + 1 + s.δ + |ξ|₁) n` and `∂^α g(0) = 0` for `1 ≤ |α|₁ ≤ p`,
there exists `C > 0` such that for all `h > 0`,
`|∫ g s x^ξ - T_h^0[g s x^ξ] - g(0) h^(|ξ|₁ + s.δ) c(ξ)| ≤ C h^(p + 1 + s.δ + |ξ|₁)`,
where `c(ξ) = quadratureConst s ξ ∈ ℝ` depends only on `s` and `ξ`. -/
theorem secondMainTheorem_compact {N p : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cd : ContDiff ℝ N g) (hg_supp : HasCompactSupport g)
    (s : WeaklySingularKernel n) (ξ : Fin n → ℕ)
    (hN : max ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) (n : ℝ) < N)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ p → multiPartialDeriv α g 0 = 0) :
    ∃ C > 0, ∀ h : ℝ, 0 < h →
      |(∫ x, g x * s x * monomial ξ x) -
          puncturedTrapezoidal h (fun x ↦ g x * s x * monomial ξ x) -
          g 0 * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) * quadratureConst s ξ| ≤
        C * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) :=
  (HasPolyDecayDeriv.of_contDiff_hasCompactSupport hg_cd hg_supp).secondMainTheorem s ξ hN hg_vanish

/-- Asymptotic quadrature error estimate for Schwartz test functions: for `g ∈ 𝓢(ℝⁿ, ℝ)` with
`∂^α g(0) = 0` for `1 ≤ |α|₁ ≤ p`, there exists `C > 0` such that for all `h > 0`,
`|∫ g s x^ξ - T_h^0[g s x^ξ] - g(0) h^(|ξ|₁ + s.δ) c(ξ)| ≤ C h^(p + 1 + s.δ + |ξ|₁)`,
where `c(ξ) = quadratureConst s ξ ∈ ℝ` depends only on `s` and `ξ`. -/
theorem secondMainTheorem_schwartz {p : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (s : WeaklySingularKernel n) (ξ : Fin n → ℕ)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ p → multiPartialDeriv α g 0 = 0) :
    ∃ C > 0, ∀ h : ℝ, 0 < h →
      |(∫ x, g x * s x * monomial ξ x) -
          puncturedTrapezoidal h (fun x ↦ g x * s x * monomial ξ x) -
          g 0 * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) * quadratureConst s ξ| ≤
        C * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) := by
  let N : ℕ := Nat.floor (max ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) (n : ℝ)) + 1
  have hN : max ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) (n : ℝ) < N := by
    simp only [N, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  exact (HasPolyDecayDeriv.of_schwartz N g).secondMainTheorem s ξ hN hg_vanish

/-- Bounded-degree monomial quadrature expansion for compactly supported `C^N` test functions: if
`g ∈ C_c^N(ℝⁿ)` with `N > max (2p + 1 + s.δ) n` and `∂^α g(0) = 0` for `1 ≤ |α|₁ ≤ p`, then for
every multi-index `ξ` with `|ξ|₁ ≤ p`,
`|∫ g s x^ξ - T_h^0[g s x^ξ] - g(0) h^(|ξ|₁ + s.δ) c(ξ)| ≤ C h^(p + 1 + s.δ + |ξ|₁)` for all
`h > 0`. -/
theorem corollary_good_function_compact {N p : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cd : ContDiff ℝ N g) (hg_supp : HasCompactSupport g)
    (s : WeaklySingularKernel n)
    (hN : max (2 * (p : ℝ) + 1 + s.δ) (n : ℝ) < N)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ p → multiPartialDeriv α g 0 = 0)
    (ξ : Fin n → ℕ) (hξ : ∑ i : Fin n, ξ i ≤ p) :
    ∃ C > 0, ∀ h : ℝ, 0 < h →
      |(∫ x, g x * s x * monomial ξ x) -
          puncturedTrapezoidal h (fun x ↦ g x * s x * monomial ξ x) -
          g 0 * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) * quadratureConst s ξ| ≤
        C * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) := by
  have hξR : ((∑ i : Fin n, ξ i : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hξ
  have hN' : max ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) (n : ℝ) < N :=
    lt_of_le_of_lt (max_le_max_right (n : ℝ) (by linarith)) hN
  exact secondMainTheorem_compact hg_cd hg_supp s ξ hN' hg_vanish

/-- Monomial quadrature expansion for Schwartz test functions: if `g ∈ 𝓢(ℝⁿ, ℝ)` with
`∂^α g(0) = 0` for `1 ≤ |α|₁ ≤ p`, then for every multi-index `ξ`,
`|∫ g s x^ξ - T_h^0[g s x^ξ] - g(0) h^(|ξ|₁ + s.δ) c(ξ)| ≤ C h^(p + 1 + s.δ + |ξ|₁)` for all
`h > 0`. -/
theorem corollary_good_function_schwartz {p : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (s : WeaklySingularKernel n)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ p → multiPartialDeriv α g 0 = 0)
    (ξ : Fin n → ℕ) :
    ∃ C > 0, ∀ h : ℝ, 0 < h →
      |(∫ x, g x * s x * monomial ξ x) -
          puncturedTrapezoidal h (fun x ↦ g x * s x * monomial ξ x) -
          g 0 * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) * quadratureConst s ξ| ≤
        C * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) :=
  secondMainTheorem_schwartz g s ξ hg_vanish

/-- Bounded-degree monomial quadrature expansion for compactly supported `C^N` or Schwartz test
functions: if either `g ∈ C_c^N(ℝⁿ)` with `N > max (2p + 1 + s.δ) n` or `g` arises from a Schwartz
function `g' ∈ 𝓢(ℝⁿ, ℝ)`, and `∂^α g(0) = 0` for `1 ≤ |α|₁ ≤ p`, then for every `ξ` with
`|ξ|₁ ≤ p`,
`|∫ g s x^ξ - T_h^0[g s x^ξ] - g(0) h^(|ξ|₁ + s.δ) c(ξ)| ≤ C h^(p + 1 + s.δ + |ξ|₁)` for all
`h > 0`. -/
theorem corollary_good_function {p : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (s : WeaklySingularKernel n)
    (hg : (∃ N : ℕ, max (2 * (p : ℝ) + 1 + s.δ) (n : ℝ) < N ∧
        ContDiff ℝ N g ∧ HasCompactSupport g) ∨
      (∃ g' : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), (g' : EuclideanSpace ℝ (Fin n) → ℝ) = g))
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ p → multiPartialDeriv α g 0 = 0)
    (ξ : Fin n → ℕ) (hξ : ∑ i : Fin n, ξ i ≤ p) :
    ∃ C > 0, ∀ h : ℝ, 0 < h →
      |(∫ x, g x * s x * monomial ξ x) -
          puncturedTrapezoidal h (fun x ↦ g x * s x * monomial ξ x) -
          g 0 * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) * quadratureConst s ξ| ≤
        C * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) := by
  rcases hg with ⟨N, hN, hcd, hsupp⟩ | ⟨g', rfl⟩
  · exact corollary_good_function_compact hcd hsupp s hN hg_vanish ξ hξ
  · exact corollary_good_function_schwartz g' s hg_vanish ξ

/-- Punctured trapezoidal convergence rate for compactly supported `C^N` test functions: if
`g ∈ C_c^N(ℝⁿ)` with `N > max (p + 1 + s.δ) n` and `∂^α g(0) = 0` for all `|α|₁ ≤ p` (including
`g(0) = 0`), then `|∫ g s - T_h^0[g s]| ≤ C h^(p + 1 + s.δ)` for all `h > 0`. -/
theorem corollary_trapezoidal_alone_compact {N p : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cd : ContDiff ℝ N g) (hg_supp : HasCompactSupport g)
    (s : WeaklySingularKernel n)
    (hN : max ((p : ℝ) + 1 + s.δ) (n : ℝ) < N)
    (hg_vanish : ∀ α : Fin n → ℕ, ∑ i, α i ≤ p → multiPartialDeriv α g 0 = 0) :
    ∃ C > 0, ∀ h : ℝ, 0 < h →
      |(∫ x, g x * s x) - puncturedTrapezoidal h (fun x ↦ g x * s x)| ≤
        C * h ^ ((p : ℝ) + 1 + s.δ) := by
  have hg0 : g 0 = 0 := by simpa using hg_vanish 0 (by simp)
  have hN' : max ((p : ℝ) + 1 + s.δ + ((∑ i : Fin n, (0 : Fin n → ℕ) i : ℕ) : ℝ)) (n : ℝ) < N := by
    simpa using hN
  obtain ⟨C, hCpos, hC⟩ := secondMainTheorem_compact hg_cd hg_supp s 0 hN'
    (fun α _ hα ↦ hg_vanish α hα)
  refine ⟨C, hCpos, fun h hh ↦ ?_⟩
  simpa [monomial_zero, hg0] using hC h hh

/-- Punctured trapezoidal convergence rate for Schwartz test functions: if `g ∈ 𝓢(ℝⁿ, ℝ)` and
`∂^α g(0) = 0` for all `|α|₁ ≤ p` (including `g(0) = 0`), then
`|∫ g s - T_h^0[g s]| ≤ C h^(p + 1 + s.δ)` for all `h > 0`. -/
theorem corollary_trapezoidal_alone_schwartz {p : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (s : WeaklySingularKernel n)
    (hg_vanish : ∀ α : Fin n → ℕ, ∑ i, α i ≤ p → multiPartialDeriv α g 0 = 0) :
    ∃ C > 0, ∀ h : ℝ, 0 < h →
      |(∫ x, g x * s x) - puncturedTrapezoidal h (fun x ↦ g x * s x)| ≤
        C * h ^ ((p : ℝ) + 1 + s.δ) := by
  have hg0 : g 0 = 0 := by simpa using hg_vanish 0 (by simp)
  obtain ⟨C, hCpos, hC⟩ := secondMainTheorem_schwartz g s 0 (fun α _ hα ↦ hg_vanish α hα)
  refine ⟨C, hCpos, fun h hh ↦ ?_⟩
  simpa [monomial_zero, hg0] using hC h hh

/-- Punctured trapezoidal convergence rate for compactly supported `C^N` or Schwartz test
functions: if either `g ∈ C_c^N(ℝⁿ)` with `N > max (p + 1 + s.δ) n` or `g` arises from
`g' ∈ 𝓢(ℝⁿ, ℝ)`, and `∂^α g(0) = 0` for all `|α|₁ ≤ p`, then
`|∫ g s - T_h^0[g s]| ≤ C h^(p + 1 + s.δ)` for all `h > 0`. -/
theorem corollary_trapezoidal_alone {p : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (s : WeaklySingularKernel n)
    (hg : (∃ N : ℕ, max ((p : ℝ) + 1 + s.δ) (n : ℝ) < N ∧
        ContDiff ℝ N g ∧ HasCompactSupport g) ∨
      (∃ g' : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), (g' : EuclideanSpace ℝ (Fin n) → ℝ) = g))
    (hg_vanish : ∀ α : Fin n → ℕ, ∑ i, α i ≤ p → multiPartialDeriv α g 0 = 0) :
    ∃ C > 0, ∀ h : ℝ, 0 < h →
      |(∫ x, g x * s x) - puncturedTrapezoidal h (fun x ↦ g x * s x)| ≤
        C * h ^ ((p : ℝ) + 1 + s.δ) := by
  rcases hg with ⟨N, hN, hcd, hsupp⟩ | ⟨g', rfl⟩
  · exact corollary_trapezoidal_alone_compact hcd hsupp s hN hg_vanish
  · exact corollary_trapezoidal_alone_schwartz g' s hg_vanish

end MainErrorTheorems

end Papers.arxiv_2208_09753

end
