module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhangjie Peng, Xue Liu, Cunhua Pan, Li Li, and Jiangzhou Wang, "Multi-Pair D2D Communications Aided
by An Active RIS over Spatially Correlated Channels with Phase Noise", arXiv:2208.07840 (v1),
https://arxiv.org/abs/2208.07840, DOI: 10.1109/LWC.2022.3193868. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2208_07840.SystemModel

/-!
# Asymptotic Ergodic Rate Analysis and Power Scaling Law for Active RIS Aided D2D Communications

This module formalizes the asymptotic analysis of the closed-form ergodic rate approximations in
Section III (Remark 1, Corollaries 1–2, Remark 2) and Appendix B of Peng et al., "Multi-Pair D2D
Communications Aided by An Active RIS over Spatially Correlated Channels with Phase Noise"
(arXiv:2208.07840v1). All results in this module use only standard Lean axioms.

## Source correspondence

* Section III, Remark 1, Eqs. (13)–(14): `approxErgodicRate_passive_eq`,
  `approxErgodicRatePassive_noRis_eq`,
  `approxErgodicRate_noRis_eq`.
* Section III, Corollary 1, Eqs. (15)–(17): `asymptoticRicianRateActive`,
  `asymptoticRicianRatePassive`, `asymptoticRicianRateActive_passive_eq`,
  `tendsto_inv_one_add_atTop`, `tendsto_ricianRatio_atTop`, `tendsto_omegaTerm_rician_atTop`,
  `tendsto_crossCoeff_rician_atTop`, `add_gammaTerm_eq_sq_add_norm_sum_sq`,
  `upsilonTerm_eq_re_sum_exp`, `asymptoticChannelPower_nonneg`,
  `tendsto_approxErgodicRate_rician_atTop`, `tendsto_approxErgodicRatePassive_rician_atTop`.
* Section III, Corollary 2, Eq. (18):
  `highPowerLimitRate`, `tendsto_approxErgodicRatePassive_power_atTop`,
  `tendsto_approxErgodicRate_power_atTop`, `tendsto_approxErgodicRate_sub_passive_power_atTop`,
  `tendsto_approxErgodicRatePassive_equalPower_atTop`,
  `tendsto_approxErgodicRate_equalPower_atTop`.
* Section III, Remark 2 & Appendix B, Eq. (31): `omegaUncorrelated`,
  `lAngleTerm_eq_zero_of_uncorrelated`,
  `lZeroTerm_eq_zero_of_uncorrelated`, `omegaTerm_eq_omegaUncorrelated`,
  `singlePairRateUncorrelated`, `approxErgodicRate_singlePair_eq`, `gammaTerm_le`,
  `add_gammaTerm_eq_norm_sum_sq`, `add_gammaTerm_le_sq`, `sum_norm_risOperator_losVec_sq_eq`,
  `optimalPhaseShift`,
  `gammaTerm_optimalPhaseShift_kappa`, `gammaTerm_optimalPhaseShift`,
  `add_gammaTerm_optimalPhaseShift`, `omegaUncorrelatedOpt`,
  `omegaUncorrelated_optimalPhaseShift_eq`, `singlePairRateOptScaled`,
  `singlePairRateAsymptoticLimit`,
  `singlePairRateUncorrelated_scaled_eq_singlePairRateOptScaled`,
  `tendsto_singlePairRateOptScaled_atTop`,
  `tendsto_approxErgodicRate_singlePair_powerScaling_atTop`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_07840

open Filter
open scoped BigOperators Matrix

/-! ### 1. Remark 1 Specializations -/

/-- Setting $\eta = 1$ and $\sigma_F = 0$ in `approxErgodicRate` yields `approxErgodicRatePassive`.
-/
lemma approxErgodicRate_passive_eq {K : ℕ} (N : ℕ) (P : Fin K → ℝ)
    (Ω c Υ σ_dir : Fin K → Fin K → ℝ) (β σ_static : Fin K → ℝ) (j : Fin K) :
    approxErgodicRate N P 1 Ω c Υ σ_dir β 0 σ_static j =
      approxErgodicRatePassive P Ω c Υ σ_dir σ_static j := by
  rw [approxErgodicRate_def, approxErgodicRatePassive_def]; simp

/-- Setting $\Omega = 0$ and $\Upsilon = 0$ in `approxErgodicRatePassive` yields
`approxErgodicRateNoRis`. -/
lemma approxErgodicRatePassive_noRis_eq {K : ℕ} (P_noRis : Fin K → ℝ)
    (c σ_dir : Fin K → Fin K → ℝ) (σ_static : Fin K → ℝ) (j : Fin K) :
    approxErgodicRatePassive P_noRis (fun _ _ ↦ 0) c (fun _ _ ↦ 0) σ_dir σ_static j =
      approxErgodicRateNoRis P_noRis σ_dir σ_static j := by
  rw [approxErgodicRatePassive_def, approxErgodicRateNoRis_def]; simp

/-- Setting $\Omega = 0$, $\Upsilon = 0$, and $\sigma_F = 0$ in `approxErgodicRate` yields
`approxErgodicRateNoRis`. -/
lemma approxErgodicRate_noRis_eq {K : ℕ} (N : ℕ) (P_noRis : Fin K → ℝ) (η : ℝ)
    (c σ_dir : Fin K → Fin K → ℝ) (β σ_static : Fin K → ℝ) (j : Fin K) :
    approxErgodicRate N P_noRis η (fun _ _ ↦ 0) c (fun _ _ ↦ 0) σ_dir β 0 σ_static j =
      approxErgodicRateNoRis P_noRis σ_dir σ_static j := by
  rw [approxErgodicRate_def, approxErgodicRateNoRis_def]; simp

/-! ### 2. Sum-of-Squares Identities for $\Gamma_{i,j}$ and $\Upsilon_{i,j}$ -/

private lemma sum_diag_add_two_mul_sum_lt {N : ℕ} (f : Fin N → Fin N → ℝ)
    (hsym : ∀ p q : Fin N, f p q = f q p) :
    (∑ p : Fin N, f p p) +
      2 * (∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), f p q) =
    ∑ p : Fin N, ∑ q : Fin N, f p q := by
  have hsplit : ∀ p : Fin N, ∑ q : Fin N, f p q = f p p +
      (∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), f p q) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ p < q), f p q) := fun p ↦ by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p), add_comm _ (f p p)]
    have herase : Finset.univ.erase p = Finset.univ.filter (fun q : Fin N ↦ q < p) ∪
        Finset.univ.filter (fun q : Fin N ↦ p < q) := by
      ext q
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and, ne_iff_lt_or_gt]
    have hdisj : Disjoint (Finset.univ.filter (fun q : Fin N ↦ q < p))
        (Finset.univ.filter (fun q : Fin N ↦ p < q)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    rw [herase, Finset.sum_union hdisj, add_assoc]
  have hswap : (∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ p < q), f p q) =
      ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), f p q := by
    simp only [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hsym q p]
  calc (∑ p : Fin N, f p p) +
        2 * (∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), f p q)
      = (∑ p : Fin N, f p p) +
          (∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), f p q) +
          (∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ p < q), f p q) := by
        rw [hswap]; ring
    _ = ∑ p : Fin N, (f p p +
          (∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), f p q) +
          (∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ p < q), f p q)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    _ = ∑ p : Fin N, ∑ q : Fin N, f p q := Finset.sum_congr rfl fun p _ ↦ (hsplit p).symm

private lemma card_add_two_mul_sum_lt (N : ℕ) :
    (N : ℝ) + 2 * (∑ p : Fin N, ∑ _q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), (1 : ℝ)) =
      (N : ℝ) ^ 2 := by
  simpa [sq] using sum_diag_add_two_mul_sum_lt (N := N) (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)

/-- Exact sum-of-squares decomposition of $N + \Gamma_{i,j}$ for any phase-noise factor $\kappa$:
$N + \Gamma_{i,j} = (1 - \kappa^2) N + \kappa^2 \left\|\sum_n e^{j\psi_n}\right\|^2$, where
$\psi_n = \theta_n + (2\pi / \lambda)\,l_{i,j}^n$. -/
theorem add_gammaTerm_eq_sq_add_norm_sum_sq {N : ℕ} (N_H : ℕ) (d_H d_V lam κ : ℝ)
    (θ : Fin N → ℝ) (φ_a φ_e ζ_a ζ_e : ℝ) :
    (N : ℝ) + gammaTerm N_H d_H d_V lam κ θ φ_a φ_e ζ_a ζ_e =
      (1 - κ ^ 2) * (N : ℝ) + κ ^ 2 * ‖∑ n : Fin N, Complex.exp (Complex.I *
        ((θ n + (2 * Real.pi / lam) *
          pathDelay N_H d_H d_V φ_a φ_e ζ_a ζ_e n.val : ℝ) : ℂ))‖ ^ 2 := by
  let ψ : Fin N → ℝ := fun n ↦
    θ n + (2 * Real.pi / lam) * pathDelay N_H d_H d_V φ_a φ_e ζ_a ζ_e n.val
  have hdouble := sum_diag_add_two_mul_sum_lt (fun p q : Fin N ↦ Real.cos (ψ p - ψ q))
    (fun p q ↦ by rw [← Real.cos_neg]; congr 1; ring)
  simp only [sub_self, Real.cos_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hdouble
  have hsum_exp : (∑ n : Fin N, Complex.exp (Complex.I * ((ψ n : ℝ) : ℂ))) =
      (((∑ n : Fin N, Real.cos (ψ n) : ℝ) : ℂ) +
        ((∑ n : Fin N, Real.sin (ψ n) : ℝ) : ℂ) * Complex.I) := by
    have h : ∀ n : Fin N, Complex.exp (Complex.I * ((ψ n : ℝ) : ℂ)) =
        ((Real.cos (ψ n) : ℝ) : ℂ) + ((Real.sin (ψ n) : ℝ) : ℂ) * Complex.I := fun n ↦ by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [h, Finset.sum_add_distrib, ← Finset.sum_mul, Complex.ofReal_sum]
  have hnorm_sq : ‖∑ n : Fin N, Complex.exp (Complex.I * ((ψ n : ℝ) : ℂ))‖ ^ 2 =
      ∑ p : Fin N, ∑ q : Fin N, Real.cos (ψ p - ψ q) := by
    rw [hsum_exp, Complex.sq_norm, Complex.normSq_add_mul_I]
    simp only [Real.cos_sub, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hgamma : gammaTerm N_H d_H d_V lam κ θ φ_a φ_e ζ_a ζ_e = 2 * κ ^ 2 *
      (∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), Real.cos (ψ p - ψ q)) := by
    rw [gammaTerm_def]; congr 1
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1; dsimp [ψ]; rw [← pathDelay_sub_pathDelay]; ring
  rw [hgamma]
  change (N : ℝ) + 2 * κ ^ 2 *
      (∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), Real.cos (ψ p - ψ q)) =
    (1 - κ ^ 2) * (N : ℝ) +
      κ ^ 2 * ‖∑ n : Fin N, Complex.exp (Complex.I * ((ψ n : ℝ) : ℂ))‖ ^ 2
  rw [hnorm_sq, ← hdouble]; ring

/-- The reflected-direct LoS alignment sum $\Upsilon_{i,j}$ is the real part of the coherent LoS
phase sum $\sum_n e^{j\psi_n}$ with $\psi_n = \theta_n + (2\pi / \lambda)\,l_{i,j}^n$. -/
theorem upsilonTerm_eq_re_sum_exp {N : ℕ} (N_H : ℕ) (d_H d_V lam : ℝ)
    (θ : Fin N → ℝ) (φ_a φ_e ζ_a ζ_e : ℝ) :
    upsilonTerm N_H d_H d_V lam θ φ_a φ_e ζ_a ζ_e =
      (∑ n : Fin N, Complex.exp (Complex.I * ((θ n + (2 * Real.pi / lam) *
        pathDelay N_H d_H d_V φ_a φ_e ζ_a ζ_e n.val : ℝ) : ℂ))).re := by
  rw [upsilonTerm_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]; congr 1; ring

/-- Physical nonnegativity of the asymptotic LoS composite channel power whenever $|\kappa| \le 1$,
$\alpha_i \ge 0$, and $\beta_j \ge 0$. -/
theorem asymptoticChannelPower_nonneg {N : ℕ} (N_H : ℕ) (d_H d_V lam : ℝ)
    (θ : Fin N → ℝ) (φ_a φ_e ζ_a ζ_e : ℝ)
    {α_i β_j κ : ℝ} (hα : 0 ≤ α_i) (hβ : 0 ≤ β_j) (hκ : |κ| ≤ 1) (η σ_ij : ℝ) :
    0 ≤ α_i * β_j * η ^ 2 * ((N : ℝ) + gammaTerm N_H d_H d_V lam κ θ φ_a φ_e ζ_a ζ_e) +
      2 * η * κ * σ_ij * Real.sqrt (α_i * β_j) *
        upsilonTerm N_H d_H d_V lam θ φ_a φ_e ζ_a ζ_e + σ_ij ^ 2 := by
  set S : ℂ := ∑ n : Fin N, Complex.exp (Complex.I * ((θ n + (2 * Real.pi / lam) *
    pathDelay N_H d_H d_V φ_a φ_e ζ_a ζ_e n.val : ℝ) : ℂ))
  have hG : (N : ℝ) + gammaTerm N_H d_H d_V lam κ θ φ_a φ_e ζ_a ζ_e =
      (1 - κ ^ 2) * (N : ℝ) + κ ^ 2 * (S.re ^ 2 + S.im ^ 2) := by
    rw [add_gammaTerm_eq_sq_add_norm_sum_sq, Complex.sq_norm, Complex.normSq_apply]; ring
  have hU : upsilonTerm N_H d_H d_V lam θ φ_a φ_e ζ_a ζ_e = S.re :=
    upsilonTerm_eq_re_sum_exp N_H d_H d_V lam θ φ_a φ_e ζ_a ζ_e
  have hsq : Real.sqrt (α_i * β_j) ^ 2 = α_i * β_j := Real.sq_sqrt (mul_nonneg hα hβ)
  have hκ_sq : 0 ≤ 1 - κ ^ 2 := by nlinarith [abs_le.mp hκ]
  have hdecomp :
      α_i * β_j * η ^ 2 * ((N : ℝ) + gammaTerm N_H d_H d_V lam κ θ φ_a φ_e ζ_a ζ_e) +
        2 * η * κ * σ_ij * Real.sqrt (α_i * β_j) *
          upsilonTerm N_H d_H d_V lam θ φ_a φ_e ζ_a ζ_e + σ_ij ^ 2 =
      α_i * β_j * η ^ 2 * (1 - κ ^ 2) * (N : ℝ) + α_i * β_j * η ^ 2 * κ ^ 2 * S.im ^ 2 +
        (η * κ * Real.sqrt (α_i * β_j) * S.re + σ_ij) ^ 2 := by
    rw [hG, hU]
    linear_combination -η ^ 2 * κ ^ 2 * S.re ^ 2 * hsq
  rw [hdecomp]; positivity

/-! ### 3. Corollary 1: High-Rician-Factor Asymptotics -/

/-- Asymptotic ergodic rate $\bar{R}_j$ of the $j$-th D2D receiver in the active RIS aided system
as all Rician factors tend to infinity. -/
noncomputable def asymptoticRicianRateActive {K : ℕ} (N : ℕ) (P α β : Fin K → ℝ) (η κ : ℝ)
    (Γ Υ σ_dir : Fin K → Fin K → ℝ) (σ_F : ℝ) (σ_static : Fin K → ℝ) (j : Fin K) : ℝ :=
  Real.logb 2 (1 +
    (P j * (α j * β j * η ^ 2 * ((N : ℝ) + Γ j j) +
      2 * η * κ * σ_dir j j * Real.sqrt (α j * β j) * Υ j j + (σ_dir j j) ^ 2)) /
      ((∑ i ∈ Finset.univ.erase j,
          P i * (α i * β j * η ^ 2 * ((N : ℝ) + Γ i j) +
            2 * η * κ * σ_dir i j * Real.sqrt (α i * β j) * Υ i j + (σ_dir i j) ^ 2)) +
        η ^ 2 * (N : ℝ) * β j * σ_F ^ 2 + (σ_static j) ^ 2))

lemma asymptoticRicianRateActive_def {K : ℕ} (N : ℕ) (P α β : Fin K → ℝ) (η κ : ℝ)
    (Γ Υ σ_dir : Fin K → Fin K → ℝ) (σ_F : ℝ) (σ_static : Fin K → ℝ) (j : Fin K) :
    asymptoticRicianRateActive N P α β η κ Γ Υ σ_dir σ_F σ_static j =
      Real.logb 2 (1 +
        (P j * (α j * β j * η ^ 2 * ((N : ℝ) + Γ j j) +
          2 * η * κ * σ_dir j j * Real.sqrt (α j * β j) * Υ j j + (σ_dir j j) ^ 2)) /
          ((∑ i ∈ Finset.univ.erase j,
              P i * (α i * β j * η ^ 2 * ((N : ℝ) + Γ i j) +
                2 * η * κ * σ_dir i j * Real.sqrt (α i * β j) * Υ i j +
                (σ_dir i j) ^ 2)) +
            η ^ 2 * (N : ℝ) * β j * σ_F ^ 2 + (σ_static j) ^ 2)) := by rfl

/-- Asymptotic ergodic rate $\bar{R}_j^{\mathrm{pas}}$ of the $j$-th D2D receiver in the passive
RIS aided system as all Rician factors tend to infinity. -/
noncomputable def asymptoticRicianRatePassive {K : ℕ} (N : ℕ) (P_pas α β : Fin K → ℝ) (κ : ℝ)
    (Γ Υ σ_dir : Fin K → Fin K → ℝ) (σ_static : Fin K → ℝ) (j : Fin K) : ℝ :=
  Real.logb 2 (1 +
    (P_pas j * (α j * β j * ((N : ℝ) + Γ j j) +
      2 * κ * σ_dir j j * Real.sqrt (α j * β j) * Υ j j + (σ_dir j j) ^ 2)) /
      ((∑ i ∈ Finset.univ.erase j,
          P_pas i * (α i * β j * ((N : ℝ) + Γ i j) +
            2 * κ * σ_dir i j * Real.sqrt (α i * β j) * Υ i j + (σ_dir i j) ^ 2)) +
        (σ_static j) ^ 2))

lemma asymptoticRicianRatePassive_def {K : ℕ} (N : ℕ) (P_pas α β : Fin K → ℝ) (κ : ℝ)
    (Γ Υ σ_dir : Fin K → Fin K → ℝ) (σ_static : Fin K → ℝ) (j : Fin K) :
    asymptoticRicianRatePassive N P_pas α β κ Γ Υ σ_dir σ_static j =
      Real.logb 2 (1 +
        (P_pas j * (α j * β j * ((N : ℝ) + Γ j j) +
          2 * κ * σ_dir j j * Real.sqrt (α j * β j) * Υ j j + (σ_dir j j) ^ 2)) /
          ((∑ i ∈ Finset.univ.erase j,
              P_pas i * (α i * β j * ((N : ℝ) + Γ i j) +
                2 * κ * σ_dir i j * Real.sqrt (α i * β j) * Υ i j +
                (σ_dir i j) ^ 2)) +
            (σ_static j) ^ 2)) := by rfl

/-- Setting $\eta = 1$ and $\sigma_F = 0$ in `asymptoticRicianRateActive` yields
`asymptoticRicianRatePassive`. -/
lemma asymptoticRicianRateActive_passive_eq {K : ℕ} (N : ℕ) (P α β : Fin K → ℝ) (κ : ℝ)
    (Γ Υ σ_dir : Fin K → Fin K → ℝ) (σ_static : Fin K → ℝ) (j : Fin K) :
    asymptoticRicianRateActive N P α β 1 κ Γ Υ σ_dir 0 σ_static j =
      asymptoticRicianRatePassive N P α β κ Γ Υ σ_dir σ_static j := by
  rw [asymptoticRicianRateActive_def, asymptoticRicianRatePassive_def]; simp

private lemma tendsto_logb_two_of_ne_zero {α : Type*} {l : Filter α} {f : α → ℝ} {L : ℝ}
    (hf : Tendsto f l (nhds L)) (hL : L ≠ 0) :
    Tendsto (fun x ↦ Real.logb 2 (f x)) l (nhds (Real.logb 2 L)) := by
  simp only [Real.logb]
  exact ((Real.continuousAt_log hL).tendsto.comp hf).div_const (Real.log 2)

private lemma tendsto_finset_sum_nhds {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The NLoS power fraction $1 / (1 + \gamma)$ tends to $0$ as $\gamma \to \infty$. -/
theorem tendsto_inv_one_add_atTop :
    Tendsto (fun γ : ℝ ↦ 1 / (1 + γ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun γ : ℝ ↦ 1 + γ) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_id
  simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp h1

/-- The LoS power fraction $\gamma / (1 + \gamma)$ tends to $1$ as $\gamma \to \infty$. -/
theorem tendsto_ricianRatio_atTop :
    Tendsto (fun γ : ℝ ↦ γ / (1 + γ)) atTop (nhds 1) := by
  have hsub : Tendsto (fun γ : ℝ ↦ 1 - 1 / (1 + γ)) atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_one_add_atTop
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  have h1 : 1 + γ ≠ 0 := by linarith
  field_simp; ring

/-- As $\gamma \to \infty$, $\Omega_{i,j}(\gamma, \gamma) \to \alpha_i \beta_j (N + \Gamma_{i,j})$.
-/
theorem tendsto_omegaTerm_rician_atTop (N : ℕ) (α_i β_j Γ_ij L_zeta L_phi L_0 : ℝ) :
    Tendsto (fun γ : ℝ ↦ omegaTerm N α_i β_j γ γ Γ_ij L_zeta L_phi L_0)
      atTop (nhds (α_i * β_j * ((N : ℝ) + Γ_ij))) := by
  have hr := tendsto_ricianRatio_atTop
  have hi := tendsto_inv_one_add_atTop
  have h_comb := tendsto_const_nhds (x := α_i * β_j * (N : ℝ)) |>.add
    (tendsto_const_nhds (x := α_i * β_j) |>.mul
      ((((hr.mul hr).mul (tendsto_const_nhds (x := Γ_ij))).add
        ((hr.mul hi).mul (tendsto_const_nhds (x := L_zeta)))).add
          ((hr.mul hi).mul (tendsto_const_nhds (x := L_phi))) |>.add
            ((hi.mul hi).mul (tendsto_const_nhds (x := L_0)))))
  have h_eq : α_i * β_j * (N : ℝ) + α_i * β_j *
      (1 * 1 * Γ_ij + 1 * 0 * L_zeta + 1 * 0 * L_phi + 0 * 0 * L_0) =
      α_i * β_j * ((N : ℝ) + Γ_ij) := by ring
  rw [h_eq] at h_comb
  refine h_comb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  rw [omegaTerm_def, tauCoeff_def]
  have h1 : 1 + γ ≠ 0 := by linarith
  field_simp

/-- As $\gamma \to \infty$, $c_{i,j}(\gamma, \gamma, \gamma) \to \kappa \sigma_{i,j}
\sqrt{\alpha_i \beta_j}$ whenever $\alpha_i \ge 0$ and $\beta_j \ge 0$. -/
theorem tendsto_crossCoeff_rician_atTop (κ σ_ij : ℝ) {α_i β_j : ℝ}
    (hα : 0 ≤ α_i) (hβ : 0 ≤ β_j) :
    Tendsto (fun γ : ℝ ↦ crossCoeff κ σ_ij α_i β_j γ γ γ)
      atTop (nhds (κ * σ_ij * Real.sqrt (α_i * β_j))) := by
  have h_inner : Tendsto (fun γ : ℝ ↦ α_i * β_j * (γ / (1 + γ)) ^ 3) atTop (nhds (α_i * β_j)) := by
    simpa only [one_pow, mul_one] using
      (tendsto_const_nhds (x := α_i * β_j)).mul (tendsto_ricianRatio_atTop.pow 3)
  have h_sqrt := tendsto_const_nhds (x := κ * σ_ij) |>.mul
    (Real.continuous_sqrt.continuousAt.tendsto.comp h_inner)
  refine h_sqrt.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  dsimp only [Function.comp_def]
  rw [crossCoeff_def, tauCoeff_def]
  have h1 : 0 < 1 + γ := by linarith
  have hnum : 0 ≤ α_i * β_j / ((1 + γ) * (1 + γ)) * γ * γ * γ := by positivity
  rw [mul_div_assoc, ← Real.sqrt_div hnum]; congr 2
  have h1ne : 1 + γ ≠ 0 := h1.ne'
  field_simp

/-- When all Rician factors tend to infinity, the active RIS approximate ergodic rate $\tilde{R}_j$
evaluated on the physical LoS sums $\Gamma_{i,j}$ and $\Upsilon_{i,j}$ converges to $\bar{R}_j$
under nonnegative powers, nonnegative path losses, $|\kappa| \le 1$, and $\sigma_j \ne 0$. -/
theorem tendsto_approxErgodicRate_rician_atTop {K N : ℕ} (N_H : ℕ)
    (d_H d_V lam : ℝ) (θ : Fin N → ℝ) (φ_a φ_e ζ_a ζ_e : Fin K → ℝ)
    (P α β : Fin K → ℝ) (hP : ∀ i, 0 ≤ P i) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i)
    (η : ℝ) {κ : ℝ} (hκ : |κ| ≤ 1) (L_zeta L_phi L_0 σ_dir : Fin K → Fin K → ℝ)
    (σ_F : ℝ) (σ_static : Fin K → ℝ) (j : Fin K) (hσ_static : σ_static j ≠ 0) :
    Tendsto
      (fun γ : ℝ ↦
        approxErgodicRate N P η
          (fun i j' ↦ omegaTerm N (α i) (β j') γ γ
            (gammaTerm N_H d_H d_V lam κ θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
            (L_zeta i j') (L_phi i j') (L_0 i j'))
          (fun i j' ↦ crossCoeff κ (σ_dir i j') (α i) (β j') γ γ γ)
          (fun i j' ↦ upsilonTerm N_H d_H d_V lam θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
          σ_dir β σ_F σ_static j)
      atTop
      (nhds (asymptoticRicianRateActive N P α β η κ
        (fun i j' ↦ gammaTerm N_H d_H d_V lam κ θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
        (fun i j' ↦ upsilonTerm N_H d_H d_V lam θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
        σ_dir σ_F σ_static j)) := by
  let Γ : Fin K → Fin K → ℝ :=
    fun i j' ↦ gammaTerm N_H d_H d_V lam κ θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j')
  let Υ : Fin K → Fin K → ℝ :=
    fun i j' ↦ upsilonTerm N_H d_H d_V lam θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j')
  let limT : Fin K → ℝ := fun i ↦ P i * (α i * β j * η ^ 2 * ((N : ℝ) + Γ i j) +
    2 * η * κ * σ_dir i j * Real.sqrt (α i * β j) * Υ i j + (σ_dir i j) ^ 2)
  have hterm : ∀ i : Fin K, Tendsto (fun γ : ℝ ↦ P i *
      (η ^ 2 * omegaTerm N (α i) (β j) γ γ (Γ i j) (L_zeta i j) (L_phi i j) (L_0 i j) +
        2 * η * crossCoeff κ (σ_dir i j) (α i) (β j) γ γ γ * Υ i j + (σ_dir i j) ^ 2))
      atTop (nhds (limT i)) := fun i ↦ by
    have hΩ := tendsto_omegaTerm_rician_atTop N (α i) (β j) (Γ i j)
      (L_zeta i j) (L_phi i j) (L_0 i j)
    have hc := tendsto_crossCoeff_rician_atTop κ (σ_dir i j) (hα i) (hβ j)
    have h1 := tendsto_const_nhds (x := P i) |>.mul
      (((tendsto_const_nhds (x := η ^ 2) |>.mul hΩ).add
        ((tendsto_const_nhds (x := 2 * η) |>.mul hc).mul (tendsto_const_nhds (x := Υ i j)))).add
        (tendsto_const_nhds (x := (σ_dir i j) ^ 2)))
    have heq : P i * (η ^ 2 * (α i * β j * ((N : ℝ) + Γ i j)) +
        2 * η * (κ * σ_dir i j * Real.sqrt (α i * β j)) * Υ i j + (σ_dir i j) ^ 2) =
      limT i := by dsimp [limT]; ring
    rwa [heq] at h1
  have hden_lim := ((tendsto_finset_sum_nhds (Finset.univ.erase j) fun i _ ↦ hterm i).add
    (tendsto_const_nhds (x := η ^ 2 * (N : ℝ) * β j * σ_F ^ 2))).add
    (tendsto_const_nhds (x := (σ_static j) ^ 2))
  have hpow : ∀ i : Fin K, 0 ≤ limT i := fun i ↦ mul_nonneg (hP i)
    (asymptoticChannelPower_nonneg N_H d_H d_V lam θ
      (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) (hα i) (hβ j) hκ η (σ_dir i j))
  have hden_pos :
      0 < (∑ i ∈ Finset.univ.erase j, limT i) + η ^ 2 * (N : ℝ) * β j * σ_F ^ 2 +
        (σ_static j) ^ 2 := by
    have hs := Finset.sum_nonneg (s := Finset.univ.erase j) fun i _ ↦ hpow i
    have hd : 0 ≤ η ^ 2 * (N : ℝ) * β j * σ_F ^ 2 := by have := hβ j; positivity
    have hst : 0 < (σ_static j) ^ 2 := sq_pos_of_ne_zero hσ_static
    linarith
  have harg_pos :
      0 < 1 + limT j / ((∑ i ∈ Finset.univ.erase j, limT i) +
        η ^ 2 * (N : ℝ) * β j * σ_F ^ 2 + (σ_static j) ^ 2) := by
    have hdiv : (0 : ℝ) ≤ _ := div_nonneg (hpow j) hden_pos.le
    linarith
  have harg_lim := (tendsto_const_nhds (x := (1 : ℝ))).add ((hterm j).div hden_lim hden_pos.ne')
  rw [asymptoticRicianRateActive_def]
  simpa only [approxErgodicRate_def, Pi.div_apply] using
    tendsto_logb_two_of_ne_zero harg_lim harg_pos.ne'

/-- When all Rician factors tend to infinity, the passive RIS approximate ergodic rate
$\tilde{R}_j^{\mathrm{pas}}$ evaluated on the physical LoS sums $\Gamma_{i,j}$ and $\Upsilon_{i,j}$
converges to $\bar{R}_j^{\mathrm{pas}}$ under nonnegative powers, nonnegative path losses,
$|\kappa| \le 1$, and $\sigma_j \ne 0$. -/
theorem tendsto_approxErgodicRatePassive_rician_atTop {K N : ℕ} (N_H : ℕ)
    (d_H d_V lam : ℝ) (θ : Fin N → ℝ) (φ_a φ_e ζ_a ζ_e : Fin K → ℝ)
    (P_pas α β : Fin K → ℝ) (hP : ∀ i, 0 ≤ P_pas i) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i)
    {κ : ℝ} (hκ : |κ| ≤ 1) (L_zeta L_phi L_0 σ_dir : Fin K → Fin K → ℝ)
    (σ_static : Fin K → ℝ) (j : Fin K) (hσ_static : σ_static j ≠ 0) :
    Tendsto
      (fun γ : ℝ ↦
        approxErgodicRatePassive P_pas
          (fun i j' ↦ omegaTerm N (α i) (β j') γ γ
            (gammaTerm N_H d_H d_V lam κ θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
            (L_zeta i j') (L_phi i j') (L_0 i j'))
          (fun i j' ↦ crossCoeff κ (σ_dir i j') (α i) (β j') γ γ γ)
          (fun i j' ↦ upsilonTerm N_H d_H d_V lam θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
          σ_dir σ_static j)
      atTop
      (nhds (asymptoticRicianRatePassive N P_pas α β κ
        (fun i j' ↦ gammaTerm N_H d_H d_V lam κ θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
        (fun i j' ↦ upsilonTerm N_H d_H d_V lam θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
        σ_dir σ_static j)) := by
  have hact := tendsto_approxErgodicRate_rician_atTop N_H d_H d_V lam θ φ_a φ_e ζ_a ζ_e
    P_pas α β hP hα hβ 1 hκ L_zeta L_phi L_0 σ_dir 0 σ_static j hσ_static
  simp only [approxErgodicRate_passive_eq, asymptoticRicianRateActive_passive_eq] at hact
  exact hact

/-! ### 4. Corollary 2: High-Power Asymptotics under Blocked Direct Links -/

/-- Asymptotic ergodic rate $\dot{R}_j = \log_2(1 + \Omega_{j,j} / \sum_{i \ne j}^K \Omega_{i,j})$
in the high-power limit under blocked direct links. -/
noncomputable def highPowerLimitRate {K : ℕ} (Ω : Fin K → Fin K → ℝ) (j : Fin K) : ℝ :=
  Real.logb 2 (1 + Ω j j / (∑ i ∈ Finset.univ.erase j, Ω i j))

lemma highPowerLimitRate_def {K : ℕ} (Ω : Fin K → Fin K → ℝ) (j : Fin K) :
    highPowerLimitRate Ω j =
      Real.logb 2 (1 + Ω j j / (∑ i ∈ Finset.univ.erase j, Ω i j)) := by rfl

private lemma tendsto_sum_ratio_mul {K : ℕ} (s : Finset (Fin K)) (P : ℝ → Fin K → ℝ) (j : Fin K)
    (w : Fin K → ℝ) (hP_ratio : ∀ i, Tendsto (fun t ↦ P t i / P t j) atTop (nhds 1)) :
    Tendsto (fun t : ℝ ↦ ∑ i ∈ s, (P t i / P t j) * w i) atTop (nhds (∑ i ∈ s, w i)) := by
  simpa only [one_mul] using
    tendsto_finset_sum_nhds s fun i _ ↦ (hP_ratio i).mul (tendsto_const_nhds (x := w i))

private lemma sum_ratio_mul_eq_div {K : ℕ} (s : Finset (Fin K)) (p : Fin K → ℝ) (j : Fin K)
    (w : Fin K → ℝ) (hpj : p j ≠ 0) :
    ∑ i ∈ s, (p i / p j) * w i = (∑ i ∈ s, p i * w i) / p j := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hpj]

/-- Under blocked direct links and asymptotically equal user powers ($P_j'(t) \to \infty$,
$P_i'(t) / P_j'(t) \to 1$), the passive RIS approximate ergodic rate $\tilde{R}_j^{\mathrm{pas}}$
converges to $\dot{R}_j$. -/
theorem tendsto_approxErgodicRatePassive_power_atTop {K : ℕ}
    (P_pas : ℝ → Fin K → ℝ) (Ω Υ : Fin K → Fin K → ℝ) (σ_static : Fin K → ℝ) (j : Fin K)
    (hP_top : Tendsto (fun t ↦ P_pas t j) atTop atTop)
    (hP_ratio : ∀ i, Tendsto (fun t ↦ P_pas t i / P_pas t j) atTop (nhds 1))
    (hΩ_pos : 0 < ∑ i ∈ Finset.univ.erase j, Ω i j) (hΩ_jj : 0 ≤ Ω j j) :
    Tendsto (fun t : ℝ ↦
        approxErgodicRatePassive (P_pas t) Ω (fun _ _ ↦ 0) Υ (fun _ _ ↦ 0) σ_static j)
      atTop (nhds (highPowerLimitRate Ω j)) := by
  have h_inv : Tendsto (fun t : ℝ ↦ (σ_static j) ^ 2 / P_pas t j) atTop (nhds 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := (σ_static j) ^ 2)).mul (tendsto_inv_atTop_zero.comp hP_top)
  have hden_lim : Tendsto (fun t : ℝ ↦
      (∑ i ∈ Finset.univ.erase j, (P_pas t i / P_pas t j) * Ω i j) +
        (σ_static j) ^ 2 / P_pas t j) atTop (nhds (∑ i ∈ Finset.univ.erase j, Ω i j)) := by
    simpa only [add_zero] using
      (tendsto_sum_ratio_mul (Finset.univ.erase j) P_pas j (fun i ↦ Ω i j) hP_ratio).add h_inv
  have harg_lim := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := Ω j j)).div hden_lim hΩ_pos.ne')
  have harg_ne : 1 + Ω j j / (∑ i ∈ Finset.univ.erase j, Ω i j) ≠ 0 := by
    have hdiv : (0 : ℝ) ≤ _ := div_nonneg hΩ_jj hΩ_pos.le
    linarith
  have hlog := tendsto_logb_two_of_ne_zero harg_lim harg_ne
  rw [← highPowerLimitRate_def] at hlog
  refine hlog.congr' ?_
  filter_upwards [hP_top.eventually_gt_atTop (0 : ℝ)] with t hPt
  dsimp only [Pi.div_apply]
  rw [approxErgodicRatePassive_def]; congr 1; congr 1
  simp only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero]
  rw [sum_ratio_mul_eq_div (Finset.univ.erase j) (P_pas t) j (fun i ↦ Ω i j) hPt.ne']
  field_simp [hPt.ne']

/-- Under blocked direct links, asymptotically equal user powers ($P_j(t) \to \infty$,
$P_i(t) / P_j(t) \to 1$), and $P_R(t) \to \infty$, the active RIS approximate ergodic rate
$\tilde{R}_j$ converges to $\dot{R}_j$. -/
theorem tendsto_approxErgodicRate_power_atTop {K N : ℕ} (hN : 0 < N)
    (P : ℝ → Fin K → ℝ) (P_R : ℝ → ℝ) (α β : Fin K → ℝ)
    (Ω Υ : Fin K → Fin K → ℝ) (σ_F : ℝ) (σ_static : Fin K → ℝ) (j : Fin K)
    (hP_top : Tendsto (fun t ↦ P t j) atTop atTop)
    (hP_ratio : ∀ i, Tendsto (fun t ↦ P t i / P t j) atTop (nhds 1))
    (hPR : Tendsto P_R atTop atTop)
    (hα : ∀ i, 0 ≤ α i) (hα_pos : 0 < ∑ i : Fin K, α i)
    (hΩ_pos : 0 < ∑ i ∈ Finset.univ.erase j, Ω i j) (hΩ_jj : 0 ≤ Ω j j) :
    Tendsto (fun t : ℝ ↦
        approxErgodicRate N (P t) (uniformAmpFactor (P_R t) N (P t) α σ_F)
          Ω (fun _ _ ↦ 0) Υ (fun _ _ ↦ 0) β σ_F σ_static j)
      atTop (nhds (highPowerLimitRate Ω j)) := by
  have h_inv_Pj : Tendsto (fun t : ℝ ↦ (P t j)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hP_top
  have h_dyn : Tendsto (fun t : ℝ ↦ (N : ℝ) * β j * σ_F ^ 2 / P t j) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := (N : ℝ) * β j * σ_F ^ 2)).mul h_inv_Pj
  have h_σF : Tendsto (fun t : ℝ ↦ σ_F ^ 2 / P t j) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := σ_F ^ 2)).mul h_inv_Pj
  have h_stat : Tendsto (fun t : ℝ ↦ (σ_static j) ^ 2 * (N : ℝ) *
      ((∑ i : Fin K, (P t i / P t j) * α i) + σ_F ^ 2 / P t j) / P_R t) atTop (nhds 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      ((tendsto_const_nhds (x := (σ_static j) ^ 2 * (N : ℝ))).mul
        ((tendsto_sum_ratio_mul Finset.univ P j α hP_ratio).add h_σF)).mul
          (tendsto_inv_atTop_zero.comp hPR)
  have hden_lim : Tendsto (fun t : ℝ ↦
      (∑ i ∈ Finset.univ.erase j, (P t i / P t j) * Ω i j) +
        (N : ℝ) * β j * σ_F ^ 2 / P t j +
        (σ_static j) ^ 2 * (N : ℝ) *
          ((∑ i : Fin K, (P t i / P t j) * α i) + σ_F ^ 2 / P t j) / P_R t)
      atTop (nhds (∑ i ∈ Finset.univ.erase j, Ω i j)) := by
    simpa only [add_zero] using
      ((tendsto_sum_ratio_mul (Finset.univ.erase j) P j (fun i ↦ Ω i j) hP_ratio).add h_dyn).add
        h_stat
  have harg_lim := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := Ω j j)).div hden_lim hΩ_pos.ne')
  have harg_ne : 1 + Ω j j / (∑ i ∈ Finset.univ.erase j, Ω i j) ≠ 0 := by
    have hdiv : (0 : ℝ) ≤ _ := div_nonneg hΩ_jj hΩ_pos.le
    linarith
  have hlog := tendsto_logb_two_of_ne_zero harg_lim harg_ne
  rw [← highPowerLimitRate_def] at hlog
  have hPi_pos : ∀ᶠ t in atTop, ∀ i : Fin K, 0 < P t i := by
    have h_all : ∀ᶠ t in atTop, ∀ i : Fin K, 0 < P t i / P t j :=
      eventually_all.mpr fun i ↦ (hP_ratio i).eventually (Ioi_mem_nhds one_pos)
    filter_upwards [hP_top.eventually_gt_atTop (0 : ℝ), h_all] with t hPj hrat i
    have h1 := mul_pos (hrat i) hPj
    rwa [div_mul_cancel₀ _ hPj.ne'] at h1
  obtain ⟨i₀, _, hi₀_pos⟩ : ∃ i₀ ∈ Finset.univ, 0 < α i₀ := by
    by_contra h; push Not at h
    have hle : ∑ i : Fin K, α i ≤ 0 := Finset.sum_nonpos fun i _ ↦ h i (Finset.mem_univ i)
    linarith
  refine hlog.congr' ?_
  filter_upwards [hP_top.eventually_gt_atTop (0 : ℝ), hPR.eventually_gt_atTop (0 : ℝ),
    hPi_pos] with t hPj hPRt hPi
  dsimp only [Pi.div_apply]
  rw [approxErgodicRate_def, uniformAmpFactor_def]; congr 1; congr 1
  simp only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero]
  have hsum_Pα_pos : 0 < ∑ i : Fin K, P t i * α i :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (hPi i).le (hα i))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hPi i₀) hi₀_pos⟩
  have hden_eta : 0 < (N : ℝ) * ((∑ i : Fin K, P t i * α i) + σ_F ^ 2) :=
    mul_pos (Nat.cast_pos.mpr hN) (add_pos_of_pos_of_nonneg hsum_Pα_pos (sq_nonneg σ_F))
  rw [div_pow, Real.sq_sqrt hPRt.le, Real.sq_sqrt hden_eta.le]
  have hpull : ∑ x ∈ Finset.univ.erase j,
      P t x * (P_R t / ((N : ℝ) * ((∑ i : Fin K, P t i * α i) + σ_F ^ 2)) * Ω x j) =
      P_R t / ((N : ℝ) * ((∑ i : Fin K, P t i * α i) + σ_F ^ 2)) *
        ∑ x ∈ Finset.univ.erase j, P t x * Ω x j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hpull, sum_ratio_mul_eq_div (Finset.univ.erase j) (P t) j (fun i ↦ Ω i j) hPj.ne',
    sum_ratio_mul_eq_div Finset.univ (P t) j α hPj.ne']
  have hPj_ne : P t j ≠ 0 := hPj.ne'
  have hPR_ne : P_R t ≠ 0 := hPRt.ne'
  have hden_ne : (N : ℝ) * ((∑ i : Fin K, P t i * α i) + σ_F ^ 2) ≠ 0 := hden_eta.ne'
  field_simp [hPj_ne, hPR_ne, hden_ne]

/-- Under blocked direct links and asymptotically equal active and passive high-power profiles,
$\tilde{R}_j(t) - \tilde{R}_j^{\mathrm{pas}}(t) \to 0$. -/
theorem tendsto_approxErgodicRate_sub_passive_power_atTop {K N : ℕ} (hN : 0 < N)
    (P P_pas : ℝ → Fin K → ℝ) (P_R : ℝ → ℝ) (α β : Fin K → ℝ)
    (Ω Υ : Fin K → Fin K → ℝ) (σ_F : ℝ) (σ_static : Fin K → ℝ) (j : Fin K)
    (hP_top : Tendsto (fun t ↦ P t j) atTop atTop)
    (hP_ratio : ∀ i, Tendsto (fun t ↦ P t i / P t j) atTop (nhds 1))
    (hP_pas_top : Tendsto (fun t ↦ P_pas t j) atTop atTop)
    (hP_pas_ratio : ∀ i, Tendsto (fun t ↦ P_pas t i / P_pas t j) atTop (nhds 1))
    (hPR : Tendsto P_R atTop atTop)
    (hα : ∀ i, 0 ≤ α i) (hα_pos : 0 < ∑ i : Fin K, α i)
    (hΩ_pos : 0 < ∑ i ∈ Finset.univ.erase j, Ω i j) (hΩ_jj : 0 ≤ Ω j j) :
    Tendsto (fun t : ℝ ↦
        approxErgodicRate N (P t) (uniformAmpFactor (P_R t) N (P t) α σ_F)
          Ω (fun _ _ ↦ 0) Υ (fun _ _ ↦ 0) β σ_F σ_static j -
        approxErgodicRatePassive (P_pas t) Ω (fun _ _ ↦ 0) Υ (fun _ _ ↦ 0) σ_static j)
      atTop (nhds 0) := by
  have hact := tendsto_approxErgodicRate_power_atTop hN P P_R α β Ω Υ σ_F σ_static j
    hP_top hP_ratio hPR hα hα_pos hΩ_pos hΩ_jj
  have hpas := tendsto_approxErgodicRatePassive_power_atTop P_pas Ω Υ σ_static j
    hP_pas_top hP_pas_ratio hΩ_pos hΩ_jj
  simpa only [sub_self] using hact.sub hpas

/-- Equal-power specialization of the passive RIS high-power limit under blocked direct links. -/
theorem tendsto_approxErgodicRatePassive_equalPower_atTop {K : ℕ}
    (Ω Υ : Fin K → Fin K → ℝ) (σ_static : Fin K → ℝ) (j : Fin K)
    (hΩ_pos : 0 < ∑ i ∈ Finset.univ.erase j, Ω i j) (hΩ_jj : 0 ≤ Ω j j) :
    Tendsto (fun p : ℝ ↦
        approxErgodicRatePassive (fun _ ↦ p) Ω (fun _ _ ↦ 0) Υ (fun _ _ ↦ 0) σ_static j)
      atTop (nhds (highPowerLimitRate Ω j)) :=
  tendsto_approxErgodicRatePassive_power_atTop (fun p _ ↦ p) Ω Υ σ_static j tendsto_id
    (fun _ ↦ (tendsto_const_nhds (x := (1 : ℝ))).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp; exact (div_self hp.ne').symm))
    hΩ_pos hΩ_jj

/-- Equal-power specialization of the active RIS high-power limit under blocked direct links. -/
theorem tendsto_approxErgodicRate_equalPower_atTop {K N : ℕ} (hN : 0 < N)
    (P_R : ℝ → ℝ) (hPR : Tendsto P_R atTop atTop)
    (α β : Fin K → ℝ) (hα : ∀ i, 0 ≤ α i) (hα_pos : 0 < ∑ i : Fin K, α i)
    (Ω Υ : Fin K → Fin K → ℝ) (σ_F : ℝ) (σ_static : Fin K → ℝ) (j : Fin K)
    (hΩ_pos : 0 < ∑ i ∈ Finset.univ.erase j, Ω i j) (hΩ_jj : 0 ≤ Ω j j) :
    Tendsto (fun p : ℝ ↦
        approxErgodicRate N (fun _ ↦ p) (uniformAmpFactor (P_R p) N (fun _ ↦ p) α σ_F)
          Ω (fun _ _ ↦ 0) Υ (fun _ _ ↦ 0) β σ_F σ_static j)
      atTop (nhds (highPowerLimitRate Ω j)) :=
  tendsto_approxErgodicRate_power_atTop hN (fun p _ ↦ p) P_R α β Ω Υ σ_F σ_static j tendsto_id
    (fun _ ↦ (tendsto_const_nhds (x := (1 : ℝ))).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp; exact (div_self hp.ne').symm))
    hPR hα hα_pos hΩ_pos hΩ_jj

/-! ### 5. Remark 2 and Appendix B: Uncorrelated Fading, Optimal Phase Shifts, and Power Scaling -/

/-- Second-order reflecting channel power coefficient
$\Omega_{i,i}^* = \alpha_i \beta_i N + \tau_{i,i}\gamma_{A,i}\gamma_{B,i}\Gamma_{i,i}$ under
uncorrelated Rician fading ($\mathbf{R} = \mathbf{I}_N$). -/
noncomputable def omegaUncorrelated (N : ℕ) (α_i β_i γ_Ai γ_Bi Γ_ii : ℝ) : ℝ :=
  α_i * β_i * (N : ℝ) + tauCoeff α_i β_i γ_Ai γ_Bi * γ_Ai * γ_Bi * Γ_ii

lemma omegaUncorrelated_def (N : ℕ) (α_i β_i γ_Ai γ_Bi Γ_ii : ℝ) :
    omegaUncorrelated N α_i β_i γ_Ai γ_Bi Γ_ii =
      α_i * β_i * (N : ℝ) + tauCoeff α_i β_i γ_Ai γ_Bi * γ_Ai * γ_Bi * Γ_ii := by rfl

/-- When off-diagonal spatial correlation entries vanish ($r_{p,q} = 0$ for $q < p$), $L_{x,y} = 0$.
-/
lemma lAngleTerm_eq_zero_of_uncorrelated {N : ℕ} (N_H : ℕ) (d_H d_V lam κ : ℝ)
    {r : Fin N → Fin N → ℝ} (hr : ∀ p q : Fin N, q < p → r p q = 0) (θ : Fin N → ℝ) (x y : ℝ) :
    lAngleTerm N_H d_H d_V lam κ r θ x y = 0 := by
  rw [lAngleTerm_def]
  have hsum : (∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p),
      r p q * Real.cos (θ p - θ q + (2 * Real.pi / lam) *
        (singleHorizDiff N_H d_H x y p.val q.val + singleVertDiff N_H d_V y p.val q.val))) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q hq ↦ by
      rw [hr p q (Finset.mem_filter.mp hq).2, zero_mul]
  rw [hsum, mul_zero]

/-- When off-diagonal spatial correlation entries vanish ($r_{p,q} = 0$ for $q < p$), $L_0 = 0$. -/
lemma lZeroTerm_eq_zero_of_uncorrelated {N : ℕ} (κ : ℝ)
    {r : Fin N → Fin N → ℝ} (hr : ∀ p q : Fin N, q < p → r p q = 0) (θ : Fin N → ℝ) :
    lZeroTerm κ r θ = 0 := by
  rw [lZeroTerm_def]
  have hsum : (∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p),
      (r p q) ^ 2 * Real.cos (θ p - θ q)) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q hq ↦ by
      rw [hr p q (Finset.mem_filter.mp hq).2, zero_pow (by decide : 2 ≠ 0), zero_mul]
  rw [hsum, mul_zero]

/-- Setting $L_{\zeta} = L_{\phi} = L_0 = 0$ reduces `omegaTerm` to `omegaUncorrelated`. -/
lemma omegaTerm_eq_omegaUncorrelated (N : ℕ) (α_i β_i γ_Ai γ_Bi Γ_ii : ℝ) :
    omegaTerm N α_i β_i γ_Ai γ_Bi Γ_ii 0 0 0 =
      omegaUncorrelated N α_i β_i γ_Ai γ_Bi Γ_ii := by
  rw [omegaTerm_def, omegaUncorrelated_def]; ring

/-- Closed-form approximate ergodic rate $\tilde{R}_1$ for a single D2D user pair with blocked
direct link under uncorrelated Rician fading. -/
noncomputable def singlePairRateUncorrelated (N : ℕ)
    (P_i P_R α_i β_i σ_F σ_i Ω_star : ℝ) : ℝ :=
  Real.logb 2 (1 + (P_i * P_R * Ω_star) /
    ((N : ℝ) * P_R * β_i * σ_F ^ 2 + (N : ℝ) * (P_i * α_i + σ_F ^ 2) * σ_i ^ 2))

lemma singlePairRateUncorrelated_def (N : ℕ) (P_i P_R α_i β_i σ_F σ_i Ω_star : ℝ) :
    singlePairRateUncorrelated N P_i P_R α_i β_i σ_F σ_i Ω_star =
      Real.logb 2 (1 + (P_i * P_R * Ω_star) /
        ((N : ℝ) * P_R * β_i * σ_F ^ 2 + (N : ℝ) * (P_i * α_i + σ_F ^ 2) * σ_i ^ 2)) := by rfl

/-- For a single D2D pair ($K = 1$) with blocked direct link, $N > 0$, $P_R \ge 0$, and
$P_0 \alpha_0 + \sigma_F^2 > 0$, substituting `uniformAmpFactor` into `approxErgodicRate` yields
`singlePairRateUncorrelated`. -/
theorem approxErgodicRate_singlePair_eq {N : ℕ} (hN : 0 < N)
    (P α β : Fin 1 → ℝ) {P_R : ℝ} (hPR : 0 ≤ P_R) (σ_F : ℝ) (hden : 0 < P 0 * α 0 + σ_F ^ 2)
    (Ω Υ : Fin 1 → Fin 1 → ℝ) (σ_static : Fin 1 → ℝ) :
    approxErgodicRate N P (uniformAmpFactor P_R N P α σ_F)
      Ω (fun _ _ ↦ 0) Υ (fun _ _ ↦ 0) β σ_F σ_static 0 =
    singlePairRateUncorrelated N (P 0) P_R (α 0) (β 0) σ_F (σ_static 0) (Ω 0 0) := by
  rw [approxErgodicRate_def, singlePairRateUncorrelated_def, uniformAmpFactor_def]
  have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
  rw [herase, Finset.sum_empty, Fin.sum_univ_one]
  have hden_eta : 0 < (N : ℝ) * (P 0 * α 0 + σ_F ^ 2) := mul_pos (Nat.cast_pos.mpr hN) hden
  rw [div_pow, Real.sq_sqrt hPR, Real.sq_sqrt hden_eta.le]; congr 1; congr 1
  have hden_ne : (N : ℝ) * (P 0 * α 0 + σ_F ^ 2) ≠ 0 := hden_eta.ne'
  field_simp; ring

/-- General upper bound $\Gamma_{i,j} \le \kappa^2 (N^2 - N)$ for any phase-shift vector $\theta$.
-/
theorem gammaTerm_le {N : ℕ} (N_H : ℕ) (d_H d_V lam κ : ℝ)
    (θ : Fin N → ℝ) (φ_a φ_e ζ_a ζ_e : ℝ) :
    gammaTerm N_H d_H d_V lam κ θ φ_a φ_e ζ_a ζ_e ≤ κ ^ 2 * ((N : ℝ) ^ 2 - (N : ℝ)) := by
  rw [gammaTerm_def]
  have hsum_le :
      (∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p),
        Real.cos (θ p - θ q + (2 * Real.pi / lam) *
          (horizDiff N_H d_H φ_a φ_e ζ_a ζ_e p.val q.val +
            vertDiff N_H d_V φ_e ζ_e p.val q.val))) ≤
      (∑ p : Fin N, ∑ _q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), (1 : ℝ)) :=
    Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ Real.cos_le_one _
  have h2 : 2 * (∑ p : Fin N, ∑ _q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), (1 : ℝ)) =
      (N : ℝ) ^ 2 - (N : ℝ) := by linarith [card_add_two_mul_sum_lt N]
  nlinarith [sq_nonneg κ]

/-- For ideal hardware ($\kappa = 1$), $N + \Gamma_{i,j}$ equals the squared modulus of the
coherent LoS phase sum $\left\|\sum_n e^{j(\theta_n + (2\pi / \lambda)\,l_{i,j}^n)}\right\|^2$.
-/
theorem add_gammaTerm_eq_norm_sum_sq {N : ℕ} (N_H : ℕ) (d_H d_V lam : ℝ)
    (θ : Fin N → ℝ) (φ_a φ_e ζ_a ζ_e : ℝ) :
    (N : ℝ) + gammaTerm N_H d_H d_V lam 1 θ φ_a φ_e ζ_a ζ_e =
      ‖∑ n : Fin N, Complex.exp (Complex.I * ((θ n + (2 * Real.pi / lam) *
        pathDelay N_H d_H d_V φ_a φ_e ζ_a ζ_e n.val : ℝ) : ℂ))‖ ^ 2 := by
  simpa using add_gammaTerm_eq_sq_add_norm_sum_sq N_H d_H d_V lam 1 θ φ_a φ_e ζ_a ζ_e

/-- For ideal hardware ($\kappa = 1$) and any phase-shift vector $\theta$,
$N + \tilde{\Gamma}_{i,i} \le N^2$. -/
theorem add_gammaTerm_le_sq {N : ℕ} (N_H : ℕ) (d_H d_V lam : ℝ)
    (θ : Fin N → ℝ) (φ_a φ_e ζ_a ζ_e : ℝ) :
    (N : ℝ) + gammaTerm N_H d_H d_V lam 1 θ φ_a φ_e ζ_a ζ_e ≤ (N : ℝ) ^ 2 := by
  linarith [gammaTerm_le N_H d_H d_V lam 1 θ φ_a φ_e ζ_a ζ_e]

/-- Squared sum of elementwise moduli of the LoS phase-shifted channel terms:
$\left(\sum_{n=1}^N |e^{j\theta_n} [\bar{\mathbf{g}}_{B,i}]_n
[\bar{\mathbf{g}}_{A,i}]_n|\right)^2 = N^2$. -/
theorem sum_norm_risOperator_losVec_sq_eq {K N : ℕ} (N_H : ℕ) (d_H d_V lam : ℝ)
    (θ : Fin N → ℝ) (φ_a φ_e ζ_a ζ_e : Fin K → ℝ) (i : Fin K) :
    (∑ n : Fin N,
      ‖Complex.exp (Complex.I * (θ n : ℂ)) *
        losVecB N N_H d_H d_V lam ζ_a ζ_e i n *
        losVecA N N_H d_H d_V lam φ_a φ_e i n‖) ^ 2 = (N : ℝ) ^ 2 := by
  have hterm : ∀ n : Fin N,
      ‖Complex.exp (Complex.I * (θ n : ℂ)) *
        losVecB N N_H d_H d_V lam ζ_a ζ_e i n *
        losVecA N N_H d_H d_V lam φ_a φ_e i n‖ = 1 := by
    intro n
    rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      norm_losVecB_apply, norm_losVecA_apply, mul_one, mul_one]
  simp_rw [hterm]
  simp

/-- Optimal active RIS phase-shift vector $\theta_n^{\mathrm{opt}} = -(2\pi / \lambda)\,
l_{i,i}^n + C$ for a single user pair under ideal hardware. -/
noncomputable def optimalPhaseShift (N N_H : ℕ)
    (d_H d_V lam φ_a φ_e ζ_a ζ_e C : ℝ) : Fin N → ℝ :=
  fun n ↦ -(2 * Real.pi / lam) *
    ((upaHorizIdx N_H n.val : ℝ) * d_H *
      (Real.sin φ_a * Real.cos φ_e + Real.sin ζ_a * Real.cos ζ_e) +
    (upaVertIdx N_H n.val : ℝ) * d_V * (Real.sin φ_e + Real.sin ζ_e)) + C

lemma optimalPhaseShift_def (N N_H : ℕ) (d_H d_V lam φ_a φ_e ζ_a ζ_e C : ℝ) :
    optimalPhaseShift N N_H d_H d_V lam φ_a φ_e ζ_a ζ_e C =
      fun n ↦ -(2 * Real.pi / lam) *
        ((upaHorizIdx N_H n.val : ℝ) * d_H *
          (Real.sin φ_a * Real.cos φ_e + Real.sin ζ_a * Real.cos ζ_e) +
        (upaVertIdx N_H n.val : ℝ) * d_V * (Real.sin φ_e + Real.sin ζ_e)) + C := by rfl

@[simp]
lemma optimalPhaseShift_apply (N N_H : ℕ) (d_H d_V lam φ_a φ_e ζ_a ζ_e C : ℝ) (n : Fin N) :
    optimalPhaseShift N N_H d_H d_V lam φ_a φ_e ζ_a ζ_e C n =
      -(2 * Real.pi / lam) * pathDelay N_H d_H d_V φ_a φ_e ζ_a ζ_e n.val + C := by
  rw [optimalPhaseShift_def, pathDelay_def]

/-- Under $\theta_n^{\mathrm{opt}}$, all LoS phase differences cancel and
$\Gamma_{i,i} = \kappa^2 (N^2 - N)$. -/
theorem gammaTerm_optimalPhaseShift_kappa (N N_H : ℕ) (d_H d_V lam κ φ_a φ_e ζ_a ζ_e C : ℝ) :
    gammaTerm N_H d_H d_V lam κ
      (optimalPhaseShift N N_H d_H d_V lam φ_a φ_e ζ_a ζ_e C) φ_a φ_e ζ_a ζ_e =
    κ ^ 2 * ((N : ℝ) ^ 2 - (N : ℝ)) := by
  rw [gammaTerm_def]
  have hsum :
      (∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p),
        Real.cos (optimalPhaseShift N N_H d_H d_V lam φ_a φ_e ζ_a ζ_e C p -
          optimalPhaseShift N N_H d_H d_V lam φ_a φ_e ζ_a ζ_e C q +
          (2 * Real.pi / lam) * (horizDiff N_H d_H φ_a φ_e ζ_a ζ_e p.val q.val +
            vertDiff N_H d_V φ_e ζ_e p.val q.val))) =
      ∑ p : Fin N, ∑ _q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), (1 : ℝ) :=
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      rw [optimalPhaseShift_apply, optimalPhaseShift_apply, ← pathDelay_sub_pathDelay]
      have h0 : -(2 * Real.pi / lam) * pathDelay N_H d_H d_V φ_a φ_e ζ_a ζ_e p.val + C -
          (-(2 * Real.pi / lam) * pathDelay N_H d_H d_V φ_a φ_e ζ_a ζ_e q.val + C) +
          (2 * Real.pi / lam) * (pathDelay N_H d_H d_V φ_a φ_e ζ_a ζ_e p.val -
            pathDelay N_H d_H d_V φ_a φ_e ζ_a ζ_e q.val) = 0 := by ring
      rw [h0, Real.cos_zero]
  rw [hsum]
  have h2 : 2 * (∑ p : Fin N, ∑ _q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), (1 : ℝ)) =
      (N : ℝ) ^ 2 - (N : ℝ) := by linarith [card_add_two_mul_sum_lt N]
  linear_combination κ ^ 2 * h2

/-- For ideal hardware ($\kappa = 1$), $\theta_n^{\mathrm{opt}}$ achieves
$\tilde{\Gamma}_{i,i} = N^2 - N$. -/
theorem gammaTerm_optimalPhaseShift (N N_H : ℕ) (d_H d_V lam φ_a φ_e ζ_a ζ_e C : ℝ) :
    gammaTerm N_H d_H d_V lam 1
      (optimalPhaseShift N N_H d_H d_V lam φ_a φ_e ζ_a ζ_e C) φ_a φ_e ζ_a ζ_e =
    (N : ℝ) ^ 2 - (N : ℝ) := by
  simpa using gammaTerm_optimalPhaseShift_kappa N N_H d_H d_V lam 1 φ_a φ_e ζ_a ζ_e C

/-- For ideal hardware ($\kappa = 1$), $\theta_n^{\mathrm{opt}}$ attains $N + \tilde{\Gamma}_{i,i}
= N^2$. -/
theorem add_gammaTerm_optimalPhaseShift (N N_H : ℕ) (d_H d_V lam φ_a φ_e ζ_a ζ_e C : ℝ) :
    (N : ℝ) + gammaTerm N_H d_H d_V lam 1
      (optimalPhaseShift N N_H d_H d_V lam φ_a φ_e ζ_a ζ_e C) φ_a φ_e ζ_a ζ_e = (N : ℝ) ^ 2 := by
  rw [gammaTerm_optimalPhaseShift]; ring

/-- Optimal second-order reflecting channel power coefficient
$\Omega_{i,i}^{*,\mathrm{opt}} = \tau_{i,i}(\gamma_{A,i}\gamma_{B,i} N^2 +
(\gamma_{A,i} + \gamma_{B,i}) N + N)$ under uncorrelated Rician fading and ideal hardware. -/
noncomputable def omegaUncorrelatedOpt (N : ℕ) (α_i β_i γ_Ai γ_Bi : ℝ) : ℝ :=
  tauCoeff α_i β_i γ_Ai γ_Bi * (γ_Ai * γ_Bi * (N : ℝ) ^ 2 + (γ_Ai + γ_Bi) * (N : ℝ) + (N : ℝ))

lemma omegaUncorrelatedOpt_def (N : ℕ) (α_i β_i γ_Ai γ_Bi : ℝ) :
    omegaUncorrelatedOpt N α_i β_i γ_Ai γ_Bi =
      tauCoeff α_i β_i γ_Ai γ_Bi *
        (γ_Ai * γ_Bi * (N : ℝ) ^ 2 + (γ_Ai + γ_Bi) * (N : ℝ) + (N : ℝ)) := by rfl

/-- Substituting $\tilde{\Gamma}_{i,i}^{\mathrm{opt}} = N^2 - N$ into `omegaUncorrelated` yields
`omegaUncorrelatedOpt` whenever $1 + \gamma_{A,i} \ne 0$ and $1 + \gamma_{B,i} \ne 0$. -/
theorem omegaUncorrelated_optimalPhaseShift_eq (N : ℕ) (α_i β_i : ℝ) {γ_Ai γ_Bi : ℝ}
    (hAi : 1 + γ_Ai ≠ 0) (hBi : 1 + γ_Bi ≠ 0) :
    omegaUncorrelated N α_i β_i γ_Ai γ_Bi ((N : ℝ) ^ 2 - (N : ℝ)) =
      omegaUncorrelatedOpt N α_i β_i γ_Ai γ_Bi := by
  rw [omegaUncorrelated_def, omegaUncorrelatedOpt_def, tauCoeff_def]; field_simp; ring

/-- Closed-form single-pair rate $\tilde{R}_1^{\mathrm{opt}}$ under optimal phase shifts and the
inverse-array-size transmit power scaling $P_i = E_u / N$. -/
noncomputable def singlePairRateOptScaled (N : ℕ) (E_u P_R α_i β_i γ_Ai γ_Bi σ_F σ_i : ℝ) : ℝ :=
  Real.logb 2 (1 +
    (E_u * P_R * tauCoeff α_i β_i γ_Ai γ_Bi *
      (γ_Ai * γ_Bi + (1 / (N : ℝ)) * (γ_Ai + γ_Bi) + 1 / (N : ℝ))) /
      (P_R * β_i * σ_F ^ 2 + (E_u / (N : ℝ)) * α_i * σ_i ^ 2 + σ_F ^ 2 * σ_i ^ 2))

lemma singlePairRateOptScaled_def (N : ℕ) (E_u P_R α_i β_i γ_Ai γ_Bi σ_F σ_i : ℝ) :
    singlePairRateOptScaled N E_u P_R α_i β_i γ_Ai γ_Bi σ_F σ_i =
      Real.logb 2 (1 +
        (E_u * P_R * tauCoeff α_i β_i γ_Ai γ_Bi *
          (γ_Ai * γ_Bi + (1 / (N : ℝ)) * (γ_Ai + γ_Bi) + 1 / (N : ℝ))) /
          (P_R * β_i * σ_F ^ 2 + (E_u / (N : ℝ)) * α_i * σ_i ^ 2 + σ_F ^ 2 * σ_i ^ 2)) := by rfl

/-- Asymptotic single-pair rate limit as $N \to \infty$ under $P_i = E_u / N$. -/
noncomputable def singlePairRateAsymptoticLimit (E_u P_R α_i β_i γ_Ai γ_Bi σ_F σ_i : ℝ) : ℝ :=
  Real.logb 2 (1 + (E_u * P_R * tauCoeff α_i β_i γ_Ai γ_Bi * γ_Ai * γ_Bi) /
    (P_R * β_i * σ_F ^ 2 + σ_F ^ 2 * σ_i ^ 2))

lemma singlePairRateAsymptoticLimit_def (E_u P_R α_i β_i γ_Ai γ_Bi σ_F σ_i : ℝ) :
    singlePairRateAsymptoticLimit E_u P_R α_i β_i γ_Ai γ_Bi σ_F σ_i =
      Real.logb 2 (1 + (E_u * P_R * tauCoeff α_i β_i γ_Ai γ_Bi * γ_Ai * γ_Bi) /
        (P_R * β_i * σ_F ^ 2 + σ_F ^ 2 * σ_i ^ 2)) := by rfl

/-- Substituting $P_i = E_u / N$ and $\Omega_{i,i}^* = \Omega_{i,i}^{*,\mathrm{opt}}$ into
`singlePairRateUncorrelated` yields `singlePairRateOptScaled` for any $N > 0$. -/
theorem singlePairRateUncorrelated_scaled_eq_singlePairRateOptScaled {N : ℕ} (hN : 0 < N)
    (E_u P_R α_i β_i γ_Ai γ_Bi σ_F σ_i : ℝ) :
    singlePairRateUncorrelated N (E_u / (N : ℝ)) P_R α_i β_i σ_F σ_i
      (omegaUncorrelatedOpt N α_i β_i γ_Ai γ_Bi) =
    singlePairRateOptScaled N E_u P_R α_i β_i γ_Ai γ_Bi σ_F σ_i := by
  rw [singlePairRateUncorrelated_def, singlePairRateOptScaled_def, omegaUncorrelatedOpt_def]
  congr 1; congr 1
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp; ring

/-- Under the power scaling law $P_i = E_u / N$ and clean physical positivity assumptions,
`singlePairRateOptScaled N` converges as $N \to \infty$ to `singlePairRateAsymptoticLimit`. -/
theorem tendsto_singlePairRateOptScaled_atTop
    {E_u P_R α_i β_i γ_Ai γ_Bi σ_F : ℝ} (σ_i : ℝ)
    (hEu : 0 ≤ E_u) (hPR : 0 < P_R) (hα : 0 ≤ α_i) (hβ : 0 < β_i)
    (hγA : 0 ≤ γ_Ai) (hγB : 0 ≤ γ_Bi) (hσF : 0 < σ_F) :
    Tendsto (fun N : ℕ ↦ singlePairRateOptScaled N E_u P_R α_i β_i γ_Ai γ_Bi σ_F σ_i)
      atTop (nhds (singlePairRateAsymptoticLimit E_u P_R α_i β_i γ_Ai γ_Bi σ_F σ_i)) := by
  have h_inv_N : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (nhds 0) := by
    simpa only [Function.comp_def, one_div] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
  have h_Eu_N : Tendsto (fun N : ℕ ↦ E_u / (N : ℝ)) atTop (nhds 0) := by
    simpa only [mul_one_div, mul_zero] using (tendsto_const_nhds (x := E_u)).mul h_inv_N
  have hnum_lim : Tendsto (fun N : ℕ ↦ E_u * P_R * tauCoeff α_i β_i γ_Ai γ_Bi *
        (γ_Ai * γ_Bi + (1 / (N : ℝ)) * (γ_Ai + γ_Bi) + 1 / (N : ℝ)))
      atTop (nhds (E_u * P_R * tauCoeff α_i β_i γ_Ai γ_Bi * γ_Ai * γ_Bi)) := by
    have h := tendsto_const_nhds (x := E_u * P_R * tauCoeff α_i β_i γ_Ai γ_Bi) |>.mul
      (((tendsto_const_nhds (x := γ_Ai * γ_Bi)).add
        (h_inv_N.mul (tendsto_const_nhds (x := γ_Ai + γ_Bi)))).add h_inv_N)
    have heq : E_u * P_R * tauCoeff α_i β_i γ_Ai γ_Bi * (γ_Ai * γ_Bi + 0 * (γ_Ai + γ_Bi) + 0) =
        E_u * P_R * tauCoeff α_i β_i γ_Ai γ_Bi * γ_Ai * γ_Bi := by ring
    rwa [heq] at h
  have hden_lim : Tendsto (fun N : ℕ ↦
        P_R * β_i * σ_F ^ 2 + (E_u / (N : ℝ)) * α_i * σ_i ^ 2 + σ_F ^ 2 * σ_i ^ 2)
      atTop (nhds (P_R * β_i * σ_F ^ 2 + σ_F ^ 2 * σ_i ^ 2)) := by
    have h := ((tendsto_const_nhds (x := P_R * β_i * σ_F ^ 2)).add
      ((h_Eu_N.mul (tendsto_const_nhds (x := α_i))).mul (tendsto_const_nhds (x := σ_i ^ 2)))).add
      (tendsto_const_nhds (x := σ_F ^ 2 * σ_i ^ 2))
    have heq : P_R * β_i * σ_F ^ 2 + 0 * α_i * σ_i ^ 2 + σ_F ^ 2 * σ_i ^ 2 =
        P_R * β_i * σ_F ^ 2 + σ_F ^ 2 * σ_i ^ 2 := by ring
    rwa [heq] at h
  have hden_pos : 0 < P_R * β_i * σ_F ^ 2 + σ_F ^ 2 * σ_i ^ 2 := by positivity
  have htau_nonneg : 0 ≤ tauCoeff α_i β_i γ_Ai γ_Bi := by rw [tauCoeff_def]; positivity
  have hnum_nonneg : 0 ≤ E_u * P_R * tauCoeff α_i β_i γ_Ai γ_Bi * γ_Ai * γ_Bi := by positivity
  have harg_pos : 0 < 1 + (E_u * P_R * tauCoeff α_i β_i γ_Ai γ_Bi * γ_Ai * γ_Bi) /
      (P_R * β_i * σ_F ^ 2 + σ_F ^ 2 * σ_i ^ 2) := by
    have hdiv : (0 : ℝ) ≤ _ := div_nonneg hnum_nonneg hden_pos.le
    linarith
  have harg_lim := (tendsto_const_nhds (x := (1 : ℝ))).add (hnum_lim.div hden_lim hden_pos.ne')
  rw [singlePairRateAsymptoticLimit_def]
  simpa only [singlePairRateOptScaled_def, Pi.div_apply] using
    tendsto_logb_two_of_ne_zero harg_lim harg_pos.ne'

/-- End-to-end single-pair power scaling law: starting directly from `approxErgodicRate` with
`uniformAmpFactor`, uncorrelated spatial correlation $\mathbf{R} = \mathbf{I}_N$, ideal hardware
($\kappa = 1$), `optimalPhaseShift`, blocked direct link, and scaled transmit power
$P_0 = E_u / N$, the approximate ergodic rate converges as $N \to \infty$ to
`singlePairRateAsymptoticLimit`. -/
theorem tendsto_approxErgodicRate_singlePair_powerScaling_atTop
    (N_H : ℕ → ℕ) (d_H d_V lam φ_a φ_e ζ_a ζ_e C : ℝ)
    {E_u P_R α_i β_i γ_Ai γ_Bi σ_F : ℝ} (σ_i : ℝ)
    (hEu : 0 ≤ E_u) (hPR : 0 < P_R) (hα : 0 ≤ α_i) (hβ : 0 < β_i)
    (hγA : 0 ≤ γ_Ai) (hγB : 0 ≤ γ_Bi) (hσF : 0 < σ_F) :
    Tendsto
      (fun N : ℕ ↦
        let θ : Fin N → ℝ := optimalPhaseShift N (N_H N) d_H d_V lam φ_a φ_e ζ_a ζ_e C
        let r : Fin N → Fin N → ℝ := fun p q ↦ if p = q then 1 else 0
        approxErgodicRate N (fun _ : Fin 1 ↦ E_u / (N : ℝ))
          (uniformAmpFactor P_R N (fun _ : Fin 1 ↦ E_u / (N : ℝ)) (fun _ ↦ α_i) σ_F)
          (fun _ _ ↦ omegaTerm N α_i β_i γ_Ai γ_Bi
            (gammaTerm (N_H N) d_H d_V lam 1 θ φ_a φ_e ζ_a ζ_e)
            (lAngleTerm (N_H N) d_H d_V lam 1 r θ ζ_a ζ_e)
            (lAngleTerm (N_H N) d_H d_V lam 1 r θ φ_a φ_e)
            (lZeroTerm 1 r θ))
          (fun _ _ ↦ 0)
          (fun _ _ ↦ upsilonTerm (N_H N) d_H d_V lam θ φ_a φ_e ζ_a ζ_e)
          (fun _ _ ↦ 0) (fun _ ↦ β_i) σ_F (fun _ ↦ σ_i) 0)
      atTop
      (nhds (singlePairRateAsymptoticLimit E_u P_R α_i β_i γ_Ai γ_Bi σ_F σ_i)) := by
  refine (tendsto_singlePairRateOptScaled_atTop σ_i hEu hPR hα hβ hγA hγB hσF).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have hN : 0 < N := by omega
  have hden : 0 < (E_u / (N : ℝ)) * α_i + σ_F ^ 2 := by positivity
  have hr : ∀ p q : Fin N, q < p → (if p = q then (1 : ℝ) else 0) = 0 := fun p q hqp ↦
    ite_eq_right_iff.mpr fun hpq ↦ False.elim (hqp.ne' hpq)
  dsimp only
  rw [approxErgodicRate_singlePair_eq hN _ _ _ hPR.le σ_F hden,
    lAngleTerm_eq_zero_of_uncorrelated _ _ _ _ _ hr,
    lAngleTerm_eq_zero_of_uncorrelated _ _ _ _ _ hr,
    lZeroTerm_eq_zero_of_uncorrelated _ hr,
    omegaTerm_eq_omegaUncorrelated,
    gammaTerm_optimalPhaseShift,
    omegaUncorrelated_optimalPhaseShift_eq N α_i β_i (by linarith) (by linarith),
    singlePairRateUncorrelated_scaled_eq_singlePairRateOptScaled hN]

end Papers.arxiv_2208_07840

end
