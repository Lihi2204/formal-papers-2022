module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Hao Xu, Xujie Zang,
   Hongwen Yang, "Capacity Scaling Law in Massive MIMO with Antenna Selection", arXiv:2208.04252
   (v1), https://arxiv.org/abs/2208.04252. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2208_04252.AsymptoticMoments
public import Papers.arxiv_2208_04252.SystemModel

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Capacity Approximation, Deterministic Equivalent, and Asymptotic Moment Scaling

This module formalizes the Gaussian sum-rate capacity approximations of Section III-B, the
deterministic equivalent and Nakagami-$m$ diversity monotonicity analysis of Section IV
(Remark 2), the free-space path-loss model of Section V, and the Appendix asymptotic mean and
variance scaling proofs for the Gaussian capacity approximation $\mathcal{R}_{\mathrm{a}}$ from
Chongjun Ouyang, Hao Xu, Xujie Zang, and Hongwen Yang, *Capacity Scaling Law in Massive MIMO with
Antenna Selection* (`arXiv:2208.04252v1`).

## Main declarations

* `userDeterministicEquivalent`, `deterministicEquivalent`,
  `tendsto_log_one_add_mul_div_log_one_add_mul`, `tendsto_logb_one_add_mul_div_logb_one_add_mul`,
  `tendsto_sq_log_one_add_mul_div_sq_log_one_add_mul`,
  `tendsto_sq_logb_one_add_mul_div_sq_logb_one_add_mul`,
  `tendsto_userDeterministicEquivalent_div_logb_log`,
  `tendsto_deterministicEquivalent_div_logb_log`:
  per-user and multiuser deterministic equivalent, logarithmic ratio identities, and
  $\log_2(\log N)$ scaling limits.
* `strictAntiOn_userDeterministicEquivalent_m`, `strictAntiOn_deterministicEquivalent_uniform_m`,
  `tendsto_userDeterministicEquivalent_m_atTop`:
  strict monotonicity of the deterministic equivalent in $m_k$ and vanishing limit as
  $m_k \to \infty$ (Section IV, Remark 2).
* `freeSpacePathLossdB`, `freeSpaceBeta`, `freeSpaceBeta_pos`, `neg_ten_mul_logb_freeSpaceBeta`:
  free-space path-loss attenuation model of Section V.
* `gaussianPDF`, `gaussianPDF_eq_gaussianPDFReal`, `userGaussianApproxSigned`,
  `gaussianApproxSignedMean`, `userGaussianApprox`, `gaussianApproxMean`,
  `userGaussianApproxSecondMoment`, `userGaussianApproxVar`,
  `userGaussianApprox_eq_integral_gaussianReal`,
  `userGaussianApproxSecondMoment_eq_integral_gaussianReal`,
  `userGaussianApproxVar_eq_variance_gaussianReal`, `gaussianReal_real_Iio_zero_eq_erf`,
  `tendsto_gaussianApprox_neg_prob_zero`,
  `tendsto_erf_neg_asymptoticMean_div_sqrt_two_mul_asymptoticVar`:
  Gaussian density $f_{X_k}(x)$, $K$-fold Gaussian approximation integrals of Section III-B, their
  representation under `ProbabilityTheory.gaussianReal`, and the exact $\mathrm{erf}$ expression
  for $\Pr(X_k < 0) \to 0$.
* `normalizedGaussianMean`, `normalizedGaussianVar`, `tendsto_normalizedGaussianMean`,
  `tendsto_normalizedGaussianVar`, `tendsto_userGaussianApprox_div_userDeterministicEquivalent`,
  `tendsto_userGaussianApproxSecondMoment_div_sq_userDeterministicEquivalent`,
  `tendsto_gaussianApproxMean_div_deterministicEquivalent`,
  `tendsto_userGaussianApprox_sub_userDeterministicEquivalent`,
  `tendsto_gaussianApproxMean_sub_deterministicEquivalent`, `tendsto_userGaussianApprox_scv_zero`,
  `tendsto_gaussianApprox_scv_zero`:
  Appendix proof of Theorem 1 and Section III-B Eq. (17) difference limit for the Gaussian
  approximation $\mathcal{R}_{\mathrm{a}}$.

## Source correspondence

* `conference_101719.tex`:
  - Section III-B, Eqs. (17)–(21) (`\label{Upper_Bound2_Mean}`,
    lines 180–204)
  - Section IV, Theorem 1, Eq. (23),
    Corollary 1, and Remark 2 (lines 233–267)
  - Section V, Free-Space Path-Loss Model (line 277)
  - Appendix, Eqs. (26)–(28) (`\label{equationA23}`,
    lines 305–326)

## Formalization Notes

* In Section III-B, Eq. (18) (`\label{Upper_Bound2_Mean}`, line 188), the unrectified integral
  $\int_{-\infty}^{\infty} \log_2(1 + \rho_u \beta_k x) f_{X_k}(x)\,\mathrm{d}x$ integrates
  $\log_2(1 + \rho_u \beta_k x)$ over all $x \in \mathbb{R}$, including the negative tail
  $x < -(\rho_u \beta_k)^{-1}$ where $1 + \rho_u \beta_k x < 0$. As the authors note in lines
  193–202, $\Pr(X_k < 0) \to 0$ as $N \to \infty$ (Eqs. (19)–(20)), and replacing $x$ by $|x|$
  yields the well-defined positive-argument integral Eq. (21) (`\label{Upper_Bound2_Mean1}`,
  line 201), formalized here as `userGaussianApprox` and `gaussianApproxMean` alongside the
  signed form `userGaussianApproxSigned` and `gaussianApproxSignedMean`.
* In Section III-B, Eq. (19) (lines 194–197), $\Pr(X_k < 0)$ is written with argument
  $-\mu_k^2 / \sigma_k^2$ inside $\mathrm{erf}$ as a minor typographical slip for
  $-\mu_k / \sqrt{2 \sigma_k^2}$; `gaussianReal_real_Iio_zero_eq_erf` establishes the exact
  $\mathrm{erf}$ identity, and both expressions converge to $0$ as $N \to \infty$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2208_04252

/-! ### Section 1: Deterministic Equivalent, Logarithmic Ratio Limits, Remark 2, and Path Loss -/

/-- The single-user deterministic equivalent
$\bar{\mathcal{R}}_k(N) = \log_2\bigl(1 + \rho_u \beta_k \frac{L}{m_k} \log N\bigr)$. -/
def userDeterministicEquivalent (ρ_u β_k m_k : ℝ) (L N : ℕ) : ℝ :=
  Real.logb 2 (1 + ρ_u * β_k * ((L : ℝ) / m_k) * Real.log (N : ℝ))

/-- Definitional expansion of `userDeterministicEquivalent`. -/
theorem userDeterministicEquivalent_def (ρ_u β_k m_k : ℝ) (L N : ℕ) :
    userDeterministicEquivalent ρ_u β_k m_k L N =
      Real.logb 2 (1 + ρ_u * β_k * ((L : ℝ) / m_k) * Real.log (N : ℝ)) := by rfl

/-- The multiuser sum-rate deterministic equivalent
$\sum_{k=1}^K \log_2\bigl(1 + \rho_u \beta_k \frac{L}{m_k} \log N\bigr)$. -/
def deterministicEquivalent {K : ℕ} (ρ_u : ℝ) (β m : Fin K → ℝ) (L N : ℕ) : ℝ :=
  ∑ k : Fin K, userDeterministicEquivalent ρ_u (β k) (m k) L N

/-- Definitional expansion of `deterministicEquivalent`. -/
theorem deterministicEquivalent_def {K : ℕ} (ρ_u : ℝ) (β m : Fin K → ℝ) (L N : ℕ) :
    deterministicEquivalent ρ_u β m L N =
      ∑ k : Fin K, userDeterministicEquivalent ρ_u (β k) (m k) L N := by rfl

/-- For `0 < ρ_u`, `0 < β_k`, `0 < m_k`, `0 < L`, and `1 < N`, the single-user deterministic
equivalent `userDeterministicEquivalent ρ_u β_k m_k L N` is strictly positive. -/
theorem userDeterministicEquivalent_pos {ρ_u β_k m_k : ℝ} {L N : ℕ}
    (hρ : 0 < ρ_u) (hβ : 0 < β_k) (hm : 0 < m_k) (hL : 0 < L) (hN : 1 < N) :
    0 < userDeterministicEquivalent ρ_u β_k m_k L N := by
  rw [userDeterministicEquivalent_def]
  have hL' : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hprod : 0 < ρ_u * β_k * ((L : ℝ) / m_k) * Real.log (N : ℝ) := by positivity
  exact Real.logb_pos one_lt_two (by linarith)

/-- For `0 < K`, `0 < ρ_u`, `∀ k, 0 < β k`, `∀ k, 0 < m k`, `0 < L`, and `1 < N`, the multiuser
deterministic equivalent `deterministicEquivalent ρ_u β m L N` is strictly positive. -/
theorem deterministicEquivalent_pos {K : ℕ} {ρ_u : ℝ} {β m : Fin K → ℝ} {L N : ℕ}
    (hK : 0 < K) (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k)
    (hL : 0 < L) (hN : 1 < N) : 0 < deterministicEquivalent ρ_u β m L N := by
  rw [deterministicEquivalent_def]
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.1 hK
  exact Finset.sum_pos
    (fun k _ ↦ userDeterministicEquivalent_pos hρ (hβ k) (hm k) hL hN) Finset.univ_nonempty

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {g : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_log_one_add_div_log_of_tendsto_div {α : Type*} {l : Filter α}
    {u v : α → ℝ} {c : ℝ} (hc : 0 < c) (hv : Tendsto v l atTop)
    (huv : Tendsto (fun n ↦ u n / v n) l (𝓝 c)) :
    Tendsto (fun n ↦ Real.log (1 + u n) / Real.log (v n)) l (𝓝 1) := by
  have hinv : Tendsto (fun n ↦ 1 / v n) l (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hv
  have hsum : Tendsto (fun n ↦ 1 / v n + u n / v n) l (𝓝 c) := by
    simpa only [zero_add] using hinv.add huv
  have hlog_sum : Tendsto (fun n ↦ Real.log (1 / v n + u n / v n)) l (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp hsum
  have hlog_v : Tendsto (fun n ↦ Real.log (v n)) l atTop := Real.tendsto_log_atTop.comp hv
  have hquot :
      Tendsto (fun n ↦ 1 + Real.log (1 / v n + u n / v n) / Real.log (v n)) l (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (hlog_sum.div_atTop hlog_v)
  refine hquot.congr' ?_
  filter_upwards [hv.eventually_gt_atTop 1, huv.eventually (eventually_gt_nhds hc)] with n hvn hun
  have hvn0 : 0 < v n := zero_lt_one.trans hvn
  have hfac_pos : 0 < 1 / v n + u n / v n := add_pos (div_pos zero_lt_one hvn0) hun
  have heq : 1 + u n = v n * (1 / v n + u n / v n) := by field_simp [hvn0.ne']
  rw [heq, Real.log_mul hvn0.ne' hfac_pos.ne', add_div, div_self (Real.log_pos hvn).ne']

private lemma tendsto_log_one_add_div_log_one_add_of_tendsto_div {α : Type*} {l : Filter α}
    {u v : α → ℝ} {c : ℝ} (hc : 0 < c) (hv : Tendsto v l atTop)
    (huv : Tendsto (fun n ↦ u n / v n) l (𝓝 c)) :
    Tendsto (fun n ↦ Real.log (1 + u n) / Real.log (1 + v n)) l (𝓝 1) := by
  have h1 := tendsto_log_one_add_div_log_of_tendsto_div hc hv huv
  have hvv : Tendsto (fun n ↦ v n / v n) l (𝓝 1) := tendsto_const_nhds.congr' (by
    filter_upwards [hv.eventually_gt_atTop 0] with n hn; exact (div_self hn.ne').symm)
  have hdiv := h1.div (tendsto_log_one_add_div_log_of_tendsto_div zero_lt_one hv hvv) one_ne_zero
  rw [div_one] at hdiv; refine hdiv.congr' ?_
  filter_upwards [hv.eventually_gt_atTop 1] with n hvn
  exact div_div_div_cancel_right₀ (Real.log_pos hvn).ne' _ _

private lemma tendsto_logb_one_add_div_logb_one_add_of_tendsto_div {α : Type*} {l : Filter α}
    {u v : α → ℝ} {c : ℝ} (hc : 0 < c) (hv : Tendsto v l atTop)
    (huv : Tendsto (fun n ↦ u n / v n) l (𝓝 c)) :
    Tendsto (fun n ↦ Real.logb 2 (1 + u n) / Real.logb 2 (1 + v n)) l (𝓝 1) := by
  refine (tendsto_log_one_add_div_log_one_add_of_tendsto_div hc hv huv).congr fun n ↦ ?_
  simp only [Real.logb, div_div_div_cancel_right₀ (Real.log_pos one_lt_two).ne']

/-- Asymptotic logarithmic ratio identity: for `0 < a` and `0 < b`,
`Real.log (1 + a * x) / Real.log (1 + b * x) → 1` as `x → ∞`. -/
theorem tendsto_log_one_add_mul_div_log_one_add_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ Real.log (1 + a * x) / Real.log (1 + b * x)) atTop (𝓝 1) := by
  refine tendsto_log_one_add_div_log_one_add_of_tendsto_div (div_pos ha hb)
    (tendsto_id.const_mul_atTop hb) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (mul_div_mul_right a b hx.ne').symm

/-- Asymptotic base-2 logarithmic ratio identity: for `0 < a` and `0 < b`,
`Real.logb 2 (1 + a * x) / Real.logb 2 (1 + b * x) → 1` as `x → ∞`. -/
theorem tendsto_logb_one_add_mul_div_logb_one_add_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ Real.logb 2 (1 + a * x) / Real.logb 2 (1 + b * x)) atTop (𝓝 1) := by
  refine (tendsto_log_one_add_mul_div_log_one_add_mul ha hb).congr fun x ↦ ?_
  simp only [Real.logb, div_div_div_cancel_right₀ (Real.log_pos one_lt_two).ne']

/-- Asymptotic squared logarithmic ratio identity: for `0 < a` and `0 < b`,
`(Real.log (1 + a * x)) ^ 2 / (Real.log (1 + b * x)) ^ 2 → 1` as `x → ∞`. -/
theorem tendsto_sq_log_one_add_mul_div_sq_log_one_add_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ (Real.log (1 + a * x)) ^ 2 / (Real.log (1 + b * x)) ^ 2)
      atTop (𝓝 1) := by
  simpa only [div_pow, one_pow] using (tendsto_log_one_add_mul_div_log_one_add_mul ha hb).pow 2

/-- Asymptotic base-2 squared logarithmic ratio identity: for `0 < a` and `0 < b`,
`(Real.logb 2 (1 + a * x)) ^ 2 / (Real.logb 2 (1 + b * x)) ^ 2 → 1` as `x → ∞`. -/
theorem tendsto_sq_logb_one_add_mul_div_sq_logb_one_add_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ (Real.logb 2 (1 + a * x)) ^ 2 / (Real.logb 2 (1 + b * x)) ^ 2)
      atTop (𝓝 1) := by
  simpa only [div_pow, one_pow] using (tendsto_logb_one_add_mul_div_logb_one_add_mul ha hb).pow 2

/-- Double-logarithmic scaling of the single-user deterministic equivalent: for `0 < ρ_u`,
`0 < β_k`, `0 < m_k`, and `0 < L`,
`userDeterministicEquivalent ρ_u β_k m_k L N / Real.logb 2 (Real.log N) → 1` as `N → ∞`. -/
theorem tendsto_userDeterministicEquivalent_div_logb_log {ρ_u β_k m_k : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : 0 < β_k) (hm : 0 < m_k) (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ userDeterministicEquivalent ρ_u β_k m_k L N /
      Real.logb 2 (Real.log (N : ℝ))) atTop (𝓝 1) := by
  let c : ℝ := ρ_u * β_k * ((L : ℝ) / m_k)
  have hL' : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL
  have hc : 0 < c := by dsimp [c]; positivity
  have hv : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have huv : Tendsto (fun N : ℕ ↦ (c * Real.log (N : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 c) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [hv.eventually_gt_atTop 0] with N hN
      exact (mul_div_cancel_right₀ c hN.ne').symm)
  refine (tendsto_log_one_add_div_log_of_tendsto_div hc hv huv).congr fun N ↦ ?_
  simp only [userDeterministicEquivalent_def, Real.logb, c,
    div_div_div_cancel_right₀ (Real.log_pos one_lt_two).ne']

/-- Double-logarithmic scaling of the multiuser deterministic equivalent: for `0 < ρ_u`,
`∀ k, 0 < β k`, `∀ k, 0 < m k`, and `0 < L`,
`deterministicEquivalent ρ_u β m L N / Real.logb 2 (Real.log N) → K` as `N → ∞`. -/
theorem tendsto_deterministicEquivalent_div_logb_log {K : ℕ} {ρ_u : ℝ} {β m : Fin K → ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k) (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ deterministicEquivalent ρ_u β m L N /
      Real.logb 2 (Real.log (N : ℝ))) atTop (𝓝 (K : ℝ)) := by
  have hsum := tendsto_sum_finset Finset.univ fun k (_ : k ∈ (Finset.univ : Finset (Fin K))) ↦
    tendsto_userDeterministicEquivalent_div_logb_log hρ (hβ k) (hm k) hL
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  exact hsum.congr fun N ↦ by rw [deterministicEquivalent_def, Finset.sum_div]

/-- For `0 < ρ_u`, `0 < β_k`, `0 < L`, and `1 < N`, the single-user deterministic equivalent
`m_k ↦ userDeterministicEquivalent ρ_u β_k m_k L N` is strictly decreasing on `(0, ∞)` with
respect to the Nakagami-$m$ fading parameter. -/
theorem strictAntiOn_userDeterministicEquivalent_m {ρ_u β_k : ℝ} {L N : ℕ}
    (hρ : 0 < ρ_u) (hβ : 0 < β_k) (hL : 0 < L) (hN : 1 < N) :
    StrictAntiOn (fun m_k : ℝ ↦ userDeterministicEquivalent ρ_u β_k m_k L N) (Ioi 0) := by
  intro m₁ hm₁ m₂ hm₂ hlt
  change 0 < m₁ at hm₁; change 0 < m₂ at hm₂
  dsimp only; rw [userDeterministicEquivalent_def, userDeterministicEquivalent_def]
  have hL' : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hmul : ρ_u * β_k * ((L : ℝ) / m₂) * Real.log (N : ℝ) <
      ρ_u * β_k * ((L : ℝ) / m₁) * Real.log (N : ℝ) :=
    mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hL' hm₁ hlt) (mul_pos hρ hβ)) hlog
  exact Real.strictMonoOn_logb one_lt_two
    (show 0 < 1 + ρ_u * β_k * ((L : ℝ) / m₂) * Real.log (N : ℝ) by positivity)
    (show 0 < 1 + ρ_u * β_k * ((L : ℝ) / m₁) * Real.log (N : ℝ) by positivity) (by linarith)

/-- For `0 < K`, `0 < ρ_u`, `∀ k, 0 < β k`, `0 < L`, and `1 < N`, the multiuser deterministic
equivalent `m ↦ deterministicEquivalent ρ_u β (fun _ ↦ m) L N` under uniform Nakagami-$m$
fading parameter is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_deterministicEquivalent_uniform_m {K : ℕ} {ρ_u : ℝ} {β : Fin K → ℝ} {L N : ℕ}
    (hK : 0 < K) (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hL : 0 < L) (hN : 1 < N) :
    StrictAntiOn (fun m : ℝ ↦ deterministicEquivalent ρ_u β (fun _ ↦ m) L N) (Ioi 0) := by
  intro m₁ hm₁ m₂ hm₂ hlt
  dsimp only; rw [deterministicEquivalent_def, deterministicEquivalent_def]
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.1 hK
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦
    strictAntiOn_userDeterministicEquivalent_m hρ (hβ k) hL hN hm₁ hm₂ hlt

/-- Large-$m$ AWGN limit: for fixed `ρ_u`, `β_k`, `L`, and `N`,
`userDeterministicEquivalent ρ_u β_k m_k L N → 0` as `m_k → ∞`. -/
theorem tendsto_userDeterministicEquivalent_m_atTop (ρ_u β_k : ℝ) (L N : ℕ) :
    Tendsto (fun m_k : ℝ ↦ userDeterministicEquivalent ρ_u β_k m_k L N) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun m_k : ℝ ↦ (L : ℝ) / m_k) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (L : ℝ))).div_atTop tendsto_id
  have harg : Tendsto
      (fun m_k : ℝ ↦ 1 + ρ_u * β_k * ((L : ℝ) / m_k) * Real.log (N : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (((tendsto_const_nhds (x := ρ_u * β_k)).mul hdiv).mul
        (tendsto_const_nhds (x := Real.log (N : ℝ))))
  have hlog : Tendsto
      (fun m_k : ℝ ↦ Real.log (1 + ρ_u * β_k * ((L : ℝ) / m_k) * Real.log (N : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp harg
  simpa only [userDeterministicEquivalent_def, Real.logb, zero_div] using
    hlog.div_const (Real.log 2)

/-- The free-space path-loss attenuation in decibels
$\mathrm{PL}_{\mathrm{dB}}(f_0, d_k) = 92.5 + 20\log_{10}f_0 + 20\log_{10}d_k$, where $f_0$ is the
carrier frequency in GHz and $d_k$ is the BS-to-user distance in kilometers. -/
def freeSpacePathLossdB (f_GHz d_km : ℝ) : ℝ :=
  92.5 + 20 * Real.logb 10 f_GHz + 20 * Real.logb 10 d_km

/-- Definitional expansion of `freeSpacePathLossdB`. -/
theorem freeSpacePathLossdB_def (f_GHz d_km : ℝ) :
    freeSpacePathLossdB f_GHz d_km =
      92.5 + 20 * Real.logb 10 f_GHz + 20 * Real.logb 10 d_km := by rfl

/-- The linear large-scale path-loss coefficient
$\beta_k = 10^{-\mathrm{PL}_{\mathrm{dB}}(f_0, d_k) / 10}$. -/
def freeSpaceBeta (f_GHz d_km : ℝ) : ℝ := (10 : ℝ) ^ (-freeSpacePathLossdB f_GHz d_km / 10)

/-- Definitional expansion of `freeSpaceBeta`. -/
theorem freeSpaceBeta_def (f_GHz d_km : ℝ) :
    freeSpaceBeta f_GHz d_km = (10 : ℝ) ^ (-freeSpacePathLossdB f_GHz d_km / 10) := by rfl

/-- Strict positivity of the large-scale path-loss factor `freeSpaceBeta f_GHz d_km`. -/
theorem freeSpaceBeta_pos (f_GHz d_km : ℝ) : 0 < freeSpaceBeta f_GHz d_km :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Decibel path-loss identity $-10\log_{10}\beta_k = \mathrm{PL}_{\mathrm{dB}}(f_0, d_k)$
relating `freeSpaceBeta f_GHz d_km` and `freeSpacePathLossdB f_GHz d_km`. -/
theorem neg_ten_mul_logb_freeSpaceBeta (f_GHz d_km : ℝ) :
    -10 * Real.logb 10 (freeSpaceBeta f_GHz d_km) = freeSpacePathLossdB f_GHz d_km := by
  rw [freeSpaceBeta_def, Real.logb_rpow (by norm_num : (0 : ℝ) < 10) (by norm_num : (10 : ℝ) ≠ 1)]
  ring

/-! ### Section 2: Section III-B Equations (18)–(21) (Gaussian PDF and Capacity Approximations) -/

/-- The Gaussian probability density function with mean `μ` and variance `σ_sq`:
$f(x) = (2\pi\sigma^2)^{-1/2} \exp\bigl(-(x - \mu)^2 / (2\sigma^2)\bigr)$. -/
def gaussianPDF (μ σ_sq x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * σ_sq))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ_sq))

/-- Definitional expansion of `gaussianPDF`. -/
theorem gaussianPDF_def (μ σ_sq x : ℝ) :
    gaussianPDF μ σ_sq x =
      (Real.sqrt (2 * Real.pi * σ_sq))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ_sq)) := by rfl

/-- For `0 < σ_sq`, `gaussianPDF μ σ_sq x` agrees with `ProbabilityTheory.gaussianPDFReal` at
`Real.toNNReal σ_sq`. -/
theorem gaussianPDF_eq_gaussianPDFReal (μ : ℝ) {σ_sq : ℝ} (hσ : 0 < σ_sq) (x : ℝ) :
    gaussianPDF μ σ_sq x = ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal σ_sq) x := by
  rw [gaussianPDF_def, ProbabilityTheory.gaussianPDFReal_def, Real.coe_toNNReal σ_sq hσ.le]

/-- For `0 < σ_sq`, `gaussianPDF μ σ_sq x` is strictly positive for all `x : ℝ`. -/
theorem gaussianPDF_pos (μ : ℝ) {σ_sq : ℝ} (hσ : 0 < σ_sq) (x : ℝ) :
    0 < gaussianPDF μ σ_sq x := by
  rw [gaussianPDF_eq_gaussianPDFReal μ hσ]
  exact ProbabilityTheory.gaussianPDFReal_pos μ (Real.toNNReal σ_sq) x
    (Real.toNNReal_pos.2 hσ).ne'

/-- `gaussianPDF μ σ_sq x` is nonnegative for all `μ σ_sq x : ℝ`. -/
theorem gaussianPDF_nonneg (μ σ_sq x : ℝ) : 0 ≤ gaussianPDF μ σ_sq x := by
  rw [gaussianPDF_def]; positivity

/-- For `0 < σ_sq`, `gaussianPDF μ σ_sq` integrates to `1` over `ℝ`. -/
theorem integral_gaussianPDF_eq_one (μ : ℝ) {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    ∫ x : ℝ, gaussianPDF μ σ_sq x = 1 := by
  simp_rw [gaussianPDF_eq_gaussianPDFReal μ hσ]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one μ (Real.toNNReal_pos.2 hσ).ne'

/-- The unrectified single-user Gaussian capacity approximation integral
$\int_{-\infty}^{\infty} \log_2(1 + \rho_u \beta_k x) f_{X_k}(x)\,\mathrm{d}x$ with Gaussian
mean `asymptoticMean m_k L N` and variance `asymptoticVar m_k L N`. -/
def userGaussianApproxSigned (ρ_u β_k m_k : ℝ) (L N : ℕ) : ℝ :=
  ∫ x : ℝ, Real.logb 2 (1 + ρ_u * β_k * x) *
    gaussianPDF (asymptoticMean m_k L N) (asymptoticVar m_k L N) x

/-- Definitional expansion of `userGaussianApproxSigned`. -/
theorem userGaussianApproxSigned_def (ρ_u β_k m_k : ℝ) (L N : ℕ) :
    userGaussianApproxSigned ρ_u β_k m_k L N =
      ∫ x : ℝ, Real.logb 2 (1 + ρ_u * β_k * x) *
        gaussianPDF (asymptoticMean m_k L N) (asymptoticVar m_k L N) x := by rfl

/-- The unrectified $K$-user Gaussian sum-rate capacity approximation
$\sum_{k=1}^K \int_{-\infty}^{\infty} \log_2(1 + \rho_u \beta_k x) f_{X_k}(x)\,\mathrm{d}x$
formed by summing `userGaussianApproxSigned ρ_u (β k) (m k) L N` over `k : Fin K`. -/
def gaussianApproxSignedMean {K : ℕ} (ρ_u : ℝ) (β m : Fin K → ℝ) (L N : ℕ) : ℝ :=
  ∑ k : Fin K, userGaussianApproxSigned ρ_u (β k) (m k) L N

/-- Definitional expansion of `gaussianApproxSignedMean`. -/
theorem gaussianApproxSignedMean_def {K : ℕ} (ρ_u : ℝ) (β m : Fin K → ℝ) (L N : ℕ) :
    gaussianApproxSignedMean ρ_u β m L N =
      ∑ k : Fin K, userGaussianApproxSigned ρ_u (β k) (m k) L N := by rfl

/-- The modulus-rectified single-user Gaussian capacity approximation integral
$\int_{-\infty}^{\infty} \log_2(1 + \rho_u \beta_k |x|) f_{X_k}(x)\,\mathrm{d}x$ with Gaussian
mean `asymptoticMean m_k L N` and variance `asymptoticVar m_k L N`. -/
def userGaussianApprox (ρ_u β_k m_k : ℝ) (L N : ℕ) : ℝ :=
  ∫ x : ℝ, Real.logb 2 (1 + ρ_u * β_k * |x|) *
    gaussianPDF (asymptoticMean m_k L N) (asymptoticVar m_k L N) x

/-- Definitional expansion of `userGaussianApprox`. -/
theorem userGaussianApprox_def (ρ_u β_k m_k : ℝ) (L N : ℕ) :
    userGaussianApprox ρ_u β_k m_k L N =
      ∫ x : ℝ, Real.logb 2 (1 + ρ_u * β_k * |x|) *
        gaussianPDF (asymptoticMean m_k L N) (asymptoticVar m_k L N) x := by rfl

/-- The modulus-rectified $K$-user Gaussian sum-rate capacity approximation
$\sum_{k=1}^K \int_{-\infty}^{\infty} \log_2(1 + \rho_u \beta_k |x|) f_{X_k}(x)\,\mathrm{d}x$,
equal to the sum of `userGaussianApprox ρ_u (β k) (m k) L N` over `k : Fin K`. -/
def gaussianApproxMean {K : ℕ} (ρ_u : ℝ) (β m : Fin K → ℝ) (L N : ℕ) : ℝ :=
  ∑ k : Fin K, userGaussianApprox ρ_u (β k) (m k) L N

/-- Definitional expansion of `gaussianApproxMean`. -/
theorem gaussianApproxMean_def {K : ℕ} (ρ_u : ℝ) (β m : Fin K → ℝ) (L N : ℕ) :
    gaussianApproxMean ρ_u β m L N =
      ∑ k : Fin K, userGaussianApprox ρ_u (β k) (m k) L N := by rfl

/-- The single-user Gaussian capacity second moment
$\int_{-\infty}^{\infty} [\log_2(1 + \rho_u \beta_k |x|)]^2 f_{X_k}(x)\,\mathrm{d}x$ with
Gaussian mean `asymptoticMean m_k L N` and variance `asymptoticVar m_k L N`. -/
def userGaussianApproxSecondMoment (ρ_u β_k m_k : ℝ) (L N : ℕ) : ℝ :=
  ∫ x : ℝ, (Real.logb 2 (1 + ρ_u * β_k * |x|)) ^ 2 *
    gaussianPDF (asymptoticMean m_k L N) (asymptoticVar m_k L N) x

/-- Definitional expansion of `userGaussianApproxSecondMoment`. -/
theorem userGaussianApproxSecondMoment_def (ρ_u β_k m_k : ℝ) (L N : ℕ) :
    userGaussianApproxSecondMoment ρ_u β_k m_k L N =
      ∫ x : ℝ, (Real.logb 2 (1 + ρ_u * β_k * |x|)) ^ 2 *
        gaussianPDF (asymptoticMean m_k L N) (asymptoticVar m_k L N) x := by rfl

/-- The single-user Gaussian capacity variance
$\mathbb{E}\{[\log_2(1 + \rho_u \beta_k |X_k|)]^2\} -
(\mathbb{E}\{\log_2(1 + \rho_u \beta_k |X_k|)\})^2$, defined as
`userGaussianApproxSecondMoment ρ_u β_k m_k L N - (userGaussianApprox ρ_u β_k m_k L N) ^ 2`. -/
def userGaussianApproxVar (ρ_u β_k m_k : ℝ) (L N : ℕ) : ℝ :=
  userGaussianApproxSecondMoment ρ_u β_k m_k L N - (userGaussianApprox ρ_u β_k m_k L N) ^ 2

/-- Definitional expansion of `userGaussianApproxVar`. -/
theorem userGaussianApproxVar_def (ρ_u β_k m_k : ℝ) (L N : ℕ) :
    userGaussianApproxVar ρ_u β_k m_k L N =
      userGaussianApproxSecondMoment ρ_u β_k m_k L N -
        (userGaussianApprox ρ_u β_k m_k L N) ^ 2 := by rfl

/-- For `0 < m_k` and `0 < L < N`, `userGaussianApprox` equals the expectation of
`x ↦ logb 2 (1 + ρ_u * β_k * |x|)` under the Gaussian measure
`gaussianReal (asymptoticMean m_k L N) (Real.toNNReal (asymptoticVar m_k L N))`. -/
theorem userGaussianApprox_eq_integral_gaussianReal (ρ_u β_k : ℝ) {m_k : ℝ} {L N : ℕ}
    (hm : 0 < m_k) (hL : 0 < L) (hLN : L < N) :
    userGaussianApprox ρ_u β_k m_k L N =
      ∫ x : ℝ, Real.logb 2 (1 + ρ_u * β_k * |x|)
        ∂(ProbabilityTheory.gaussianReal (asymptoticMean m_k L N)
          (Real.toNNReal (asymptoticVar m_k L N))) := by
  have hσ : 0 < asymptoticVar m_k L N := asymptoticVar_pos hm hL hLN
  have hv : Real.toNNReal (asymptoticVar m_k L N) ≠ 0 := (Real.toNNReal_pos.2 hσ).ne'
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv, userGaussianApprox_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [gaussianPDF_eq_gaussianPDFReal _ hσ, smul_eq_mul, mul_comm]

/-- For `0 < m_k` and `0 < L < N`, `userGaussianApproxSecondMoment` equals the expectation of
`x ↦ (logb 2 (1 + ρ_u * β_k * |x|)) ^ 2` under the Gaussian measure
`gaussianReal (asymptoticMean m_k L N) (Real.toNNReal (asymptoticVar m_k L N))`. -/
theorem userGaussianApproxSecondMoment_eq_integral_gaussianReal (ρ_u β_k : ℝ) {m_k : ℝ} {L N : ℕ}
    (hm : 0 < m_k) (hL : 0 < L) (hLN : L < N) :
    userGaussianApproxSecondMoment ρ_u β_k m_k L N =
      ∫ x : ℝ, (Real.logb 2 (1 + ρ_u * β_k * |x|)) ^ 2
        ∂(ProbabilityTheory.gaussianReal (asymptoticMean m_k L N)
          (Real.toNNReal (asymptoticVar m_k L N))) := by
  have hσ : 0 < asymptoticVar m_k L N := asymptoticVar_pos hm hL hLN
  have hv : Real.toNNReal (asymptoticVar m_k L N) ≠ 0 := (Real.toNNReal_pos.2 hσ).ne'
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv,
    userGaussianApproxSecondMoment_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [gaussianPDF_eq_gaussianPDFReal _ hσ, smul_eq_mul, mul_comm]

private lemma log_one_add_le_self {u : ℝ} (hu : 0 ≤ u) : Real.log (1 + u) ≤ u := by
  simpa only [Real.log_exp] using
    Real.log_le_log (by linarith) (by linarith [Real.add_one_le_exp u] : 1 + u ≤ Real.exp u)

private lemma logb_two_one_add_abs_nonneg {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    0 ≤ Real.logb 2 (1 + a * |x|) :=
  Real.logb_nonneg one_lt_two (by linarith [mul_nonneg ha (abs_nonneg x)])

private lemma logb_two_one_add_abs_le {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    Real.logb 2 (1 + a * |x|) ≤ (a / Real.log 2) * |x| := by
  rw [Real.logb, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (log_one_add_le_self (mul_nonneg ha (abs_nonneg x)))
    (Real.log_pos one_lt_two).le

private lemma continuous_logb_two_one_add_abs {a : ℝ} (ha : 0 ≤ a) :
    Continuous (fun x : ℝ ↦ Real.logb 2 (1 + a * |x|)) := by
  unfold Real.logb
  refine Continuous.div_const ?_ (Real.log 2)
  refine Continuous.log (continuous_const.add (continuous_const.mul continuous_abs)) fun x ↦ ?_
  have : 0 ≤ a * |x| := mul_nonneg ha (abs_nonneg x); linarith

/-- For `0 ≤ a`, `x ↦ logb 2 (1 + a * |x|)` belongs to `L^2(gaussianReal μ v)`. -/
theorem memLp_logb_one_add_mul_abs_gaussianReal (μ : ℝ) (v : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) :
    MemLp (fun x : ℝ ↦ Real.logb 2 (1 + a * |x|)) 2 (ProbabilityTheory.gaussianReal μ v) := by
  have hid : MemLp (fun x : ℝ ↦ |x|) 2 (ProbabilityTheory.gaussianReal μ v) :=
    (ProbabilityTheory.memLp_id_gaussianReal (μ := μ) (v := v) 2).norm
  refine (hid.const_mul (a / Real.log 2)).mono'
    (continuous_logb_two_one_add_abs ha).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (logb_two_one_add_abs_nonneg ha x)]
  exact logb_two_one_add_abs_le ha x

/-- For `0 ≤ ρ_u`, `0 ≤ β_k`, `0 < m_k`, and `0 < L < N`, `userGaussianApproxVar` equals the
variance of `x ↦ logb 2 (1 + ρ_u * β_k * |x|)` under
`gaussianReal (asymptoticMean m_k L N) (Real.toNNReal (asymptoticVar m_k L N))`. -/
theorem userGaussianApproxVar_eq_variance_gaussianReal {ρ_u β_k m_k : ℝ} {L N : ℕ}
    (hρ : 0 ≤ ρ_u) (hβ : 0 ≤ β_k) (hm : 0 < m_k) (hL : 0 < L) (hLN : L < N) :
    userGaussianApproxVar ρ_u β_k m_k L N =
      ProbabilityTheory.variance (fun x : ℝ ↦ Real.logb 2 (1 + ρ_u * β_k * |x|))
        (ProbabilityTheory.gaussianReal (asymptoticMean m_k L N)
          (Real.toNNReal (asymptoticVar m_k L N))) := by
  have hmem := memLp_logb_one_add_mul_abs_gaussianReal (asymptoticMean m_k L N)
    (Real.toNNReal (asymptoticVar m_k L N)) (mul_nonneg hρ hβ)
  rw [ProbabilityTheory.variance_eq_sub hmem, userGaussianApproxVar_def,
    userGaussianApproxSecondMoment_eq_integral_gaussianReal ρ_u β_k hm hL hLN,
    userGaussianApprox_eq_integral_gaussianReal ρ_u β_k hm hL hLN]
  rfl

/-- For `0 ≤ ρ_u`, `0 ≤ β_k`, `0 < m_k`, and `0 < L < N`, `userGaussianApproxVar ρ_u β_k m_k L N`
is nonnegative. -/
theorem userGaussianApproxVar_nonneg {ρ_u β_k m_k : ℝ} {L N : ℕ}
    (hρ : 0 ≤ ρ_u) (hβ : 0 ≤ β_k) (hm : 0 < m_k) (hL : 0 < L) (hLN : L < N) :
    0 ≤ userGaussianApproxVar ρ_u β_k m_k L N := by
  rw [userGaussianApproxVar_eq_variance_gaussianReal hρ hβ hm hL hLN]
  exact ProbabilityTheory.variance_nonneg _ _

/-- For `0 < m_k` and `0 < L`, under the Gaussian distribution
$X_k \sim \mathcal{N}(\mu_k, \sigma_k^2)$, the negative-tail probability $\Pr(X_k < 0)$ satisfies
`(gaussianReal (asymptoticMean m_k L N) (Real.toNNReal (asymptoticVar m_k L N))).real (Iio 0) → 0`
as `N → ∞`. -/
theorem tendsto_gaussianApprox_neg_prob_zero {m_k : ℝ} {L : ℕ} (hm : 0 < m_k) (hL : 0 < L) :
    Tendsto
      (fun N : ℕ ↦
        (ProbabilityTheory.gaussianReal (asymptoticMean m_k L N)
          (Real.toNNReal (asymptoticVar m_k L N))).real (Iio 0))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_asymptoticVar_div_sq_asymptoticMean hm hL)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop L] with N hLN
  let μ := asymptoticMean m_k L N
  let σ_sq := asymptoticVar m_k L N
  let v := Real.toNNReal σ_sq
  let ν := ProbabilityTheory.gaussianReal μ v
  have hμ : 0 < μ := asymptoticMean_pos hm hL hLN
  have hσ : 0 < σ_sq := asymptoticVar_pos hm hL hLN
  have hmean : ν[id] = μ := ProbabilityTheory.integral_id_gaussianReal
  have hsub : Iio (0 : ℝ) ⊆ {x : ℝ | μ ≤ |id x - ν[id]|} := fun x (hx : x < 0) ↦ by
    rw [Set.mem_ofPred_eq, id_eq, hmean, abs_of_neg (by linarith)]; linarith
  have hcheb : ν {x : ℝ | μ ≤ |id x - ν[id]|} ≤
      ENNReal.ofReal (ProbabilityTheory.variance id ν / μ ^ 2) :=
    ProbabilityTheory.meas_ge_le_variance_div_sq
      (ProbabilityTheory.memLp_id_gaussianReal (μ := μ) (v := v) 2) hμ
  have hvar : ProbabilityTheory.variance id ν = σ_sq := by
    change ProbabilityTheory.variance id (ProbabilityTheory.gaussianReal μ v) = σ_sq
    rw [ProbabilityTheory.variance_id_gaussianReal, Real.coe_toNNReal σ_sq hσ.le]
  rw [hvar] at hcheb
  rw [Measure.real, ← ENNReal.toReal_ofReal (div_nonneg hσ.le (sq_nonneg μ))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hcheb)

/-- Exact closed form for the negative-tail probability of a nondegenerate Gaussian law:
for `μ : ℝ` and `0 < σ_sq`,
`(gaussianReal μ (Real.toNNReal σ_sq)).real (Iio 0) = (1 + erf (-μ / √(2 * σ_sq))) / 2`. -/
theorem gaussianReal_real_Iio_zero_eq_erf (μ : ℝ) {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    (ProbabilityTheory.gaussianReal μ (Real.toNNReal σ_sq)).real (Iio 0) =
      (1 + TauCeti.Real.erf (-μ / Real.sqrt (2 * σ_sq))) / 2 := by
  have hv : Real.toNNReal σ_sq ≠ 0 := (Real.toNNReal_pos.2 hσ).ne'
  have _ : NullSingletonClass (ProbabilityTheory.gaussianReal μ (Real.toNNReal σ_sq)) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal hv
  rw [measureReal_congr Iio_ae_eq_Iic, ← ProbabilityTheory.cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_eq μ hv 0, zero_sub, Real.coe_toNNReal σ_sq hσ.le]

/-- For `0 < m_k` and `0 < L`, the exact $\mathrm{erf}$ expression for the negative-tail
probability $\Pr(X_k < 0)$ satisfies `(1 + erf (-μ_k / √(2 * σ_k^2))) / 2 → 0` as `N → ∞`,
where `μ_k = asymptoticMean m_k L N` and `σ_k^2 = asymptoticVar m_k L N`.
Note: the argument `-\mu_k^2 / \sigma_k^2` corresponds to the exact `-\mu_k / \sqrt{2 \sigma_k^2}`
Gaussian tail probability, and both expressions tend to `0` as `N → ∞` (see also
`tendsto_erf_neg_sq_asymptoticMean_div_asymptoticVar`). -/
theorem tendsto_erf_neg_asymptoticMean_div_sqrt_two_mul_asymptoticVar {m_k : ℝ} {L : ℕ}
    (hm : 0 < m_k) (hL : 0 < L) :
    Tendsto
      (fun N : ℕ ↦ (1 + TauCeti.Real.erf (-(asymptoticMean m_k L N) /
        Real.sqrt (2 * asymptoticVar m_k L N))) / 2)
      atTop (𝓝 0) := by
  refine (tendsto_gaussianApprox_neg_prob_zero hm hL).congr' ?_
  filter_upwards [eventually_gt_atTop L] with N hLN
  exact gaussianReal_real_Iio_zero_eq_erf (asymptoticMean m_k L N) (asymptoticVar_pos hm hL hLN)

/-! ### Section 3: Appendix Proof of Theorem 1 for the Gaussian Approximation -/

/-- The mean $\mu_{W_k}(N) = \mu_k(N) / (L \upsilon_k(N))$ of the normalized Gaussian random
variable $W_k = X_k / (L \upsilon_k)$. -/
def normalizedGaussianMean (m_k : ℝ) (L N : ℕ) : ℝ :=
  asymptoticMean m_k L N / ((L : ℝ) * thresholdUpsilon m_k L N)

/-- Definitional expansion of `normalizedGaussianMean`. -/
theorem normalizedGaussianMean_def (m_k : ℝ) (L N : ℕ) :
    normalizedGaussianMean m_k L N =
      asymptoticMean m_k L N / ((L : ℝ) * thresholdUpsilon m_k L N) := by rfl

/-- The variance $\sigma_{W_k}^2(N) = \sigma_k^2(N) / (L^2 \upsilon_k(N)^2)$ of the normalized
Gaussian random variable $W_k = X_k / (L \upsilon_k)$. -/
def normalizedGaussianVar (m_k : ℝ) (L N : ℕ) : ℝ :=
  asymptoticVar m_k L N / ((L : ℝ) ^ 2 * (thresholdUpsilon m_k L N) ^ 2)

/-- Definitional expansion of `normalizedGaussianVar`. -/
theorem normalizedGaussianVar_def (m_k : ℝ) (L N : ℕ) :
    normalizedGaussianVar m_k L N =
      asymptoticVar m_k L N / ((L : ℝ) ^ 2 * (thresholdUpsilon m_k L N) ^ 2) := by rfl

/-- Pushforward law of $W_k = X_k / (L \upsilon_k)$ under
$X_k \sim \mathcal{N}(\mu_k, \sigma_k^2)$: rescaling by $(L \upsilon_k)^{-1}$ yields
$\mathcal{N}(\mu_{W_k}, \sigma_{W_k}^2)$. -/
theorem gaussianReal_map_div_mul_thresholdUpsilon (m_k : ℝ) (L N : ℕ) :
    (ProbabilityTheory.gaussianReal (asymptoticMean m_k L N)
      (Real.toNNReal (asymptoticVar m_k L N))).map
        (fun x : ℝ ↦ x / ((L : ℝ) * thresholdUpsilon m_k L N)) =
      ProbabilityTheory.gaussianReal (normalizedGaussianMean m_k L N)
        (Real.toNNReal (normalizedGaussianVar m_k L N)) := by
  rw [ProbabilityTheory.gaussianReal_map_div_const, normalizedGaussianMean_def,
    normalizedGaussianVar_def]
  congr 1; apply Subtype.ext
  have hc2 : 0 ≤ (L : ℝ) ^ 2 * (thresholdUpsilon m_k L N) ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rcases le_total 0 (asymptoticVar m_k L N) with ha | ha
  · change (Real.toNNReal (asymptoticVar m_k L N) : ℝ) /
        ((L : ℝ) * thresholdUpsilon m_k L N) ^ 2 =
      (Real.toNNReal
        (asymptoticVar m_k L N / ((L : ℝ) ^ 2 * (thresholdUpsilon m_k L N) ^ 2)) : ℝ)
    rw [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ (div_nonneg ha hc2), mul_pow]
  · rw [Real.toNNReal_of_nonpos ha,
      Real.toNNReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg ha hc2), zero_div]

/-- For `0 < m_k` and `0 < L`, the normalized Gaussian mean satisfies
`normalizedGaussianMean m_k L N → 1` as `N → ∞`. -/
theorem tendsto_normalizedGaussianMean {m_k : ℝ} {L : ℕ} (hm : 0 < m_k) (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ normalizedGaussianMean m_k L N) atTop (𝓝 1) :=
  tendsto_asymptoticMean_div_mul_thresholdUpsilon hm hL

/-- For `0 < m_k` and `0 < L`, the normalized Gaussian variance satisfies
`normalizedGaussianVar m_k L N → 0` as `N → ∞`. -/
theorem tendsto_normalizedGaussianVar {m_k : ℝ} {L : ℕ} (hm : 0 < m_k) (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ normalizedGaussianVar m_k L N) atTop (𝓝 0) :=
  tendsto_asymptoticVar_div_sq_thresholdUpsilon hm hL

private lemma integrable_sub_sq_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ (x - μ) ^ 2) (ProbabilityTheory.gaussianReal μ v) :=
  ((ProbabilityTheory.memLp_id_gaussianReal (μ := μ) (v := v) 2).sub
    (memLp_const μ)).integrable_sq

private lemma integral_sub_sq_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ x : ℝ, (x - μ) ^ 2 ∂(ProbabilityTheory.gaussianReal μ v) = (v : ℝ) := by
  have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := μ) (v := v)
  rwa [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
    ProbabilityTheory.integral_id_gaussianReal] at hvar

private lemma integrable_add_mul_sub_sq_gaussianReal (μ : ℝ) (v : ℝ≥0) (A B : ℝ) :
    Integrable (fun x : ℝ ↦ A + B * (x - μ) ^ 2) (ProbabilityTheory.gaussianReal μ v) :=
  (integrable_const A).add ((integrable_sub_sq_gaussianReal μ v).const_mul B)

private lemma integral_add_mul_sub_sq_gaussianReal (μ : ℝ) (v : ℝ≥0) (A B : ℝ) :
    ∫ x : ℝ, (A + B * (x - μ) ^ 2) ∂(ProbabilityTheory.gaussianReal μ v) = A + B * (v : ℝ) := by
  rw [integral_add (integrable_const A) ((integrable_sub_sq_gaussianReal μ v).const_mul B),
    integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul,
    integral_sub_sq_gaussianReal]

private lemma pointwise_am_gm_abs_div {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (x : ℝ) :
    |x - μ| / μ ≤ σ / (2 * μ) + (x - μ) ^ 2 / (2 * σ * μ) := by
  have h1 : 2 * σ * |x - μ| ≤ σ ^ 2 + (x - μ) ^ 2 := by
    nlinarith [sq_nonneg (|x - μ| - σ), sq_abs (x - μ)]
  have h2 : |x - μ| / μ ≤ ((σ ^ 2 + (x - μ) ^ 2) / (2 * σ)) / μ :=
    div_le_div_of_nonneg_right ((le_div_iff₀' (by positivity)).2 h1) hμ.le
  exact h2.trans_eq (by field_simp [hμ.ne', hσ.ne'])

private lemma pointwise_logb_one_add_abs_le_linear {a μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) (x : ℝ) :
    Real.logb 2 (1 + a * |x|) ≤ Real.logb 2 (1 + a * μ) + (Real.log 2)⁻¹ * (|x - μ| / μ) := by
  have habs : |x| ≤ μ + |x - μ| := by
    simpa only [abs_of_pos hμ] using (by ring_nf : |x| = |μ + (x - μ)|).trans_le (abs_add_le _ _)
  have hprod : 1 + a * |x| ≤ (1 + a * μ) * (1 + |x - μ| / μ) := by
    have h1 : 1 + a * |x| ≤ 1 + a * (μ + |x - μ|) := by nlinarith
    have h2 : 1 + a * (μ + |x - μ|) = 1 + a * μ + (a * μ) * (|x - μ| / μ) := by
      field_simp [hμ.ne']; ring
    have h3 := mul_le_mul_of_nonneg_right (by linarith : a * μ ≤ 1 + a * μ)
      (div_nonneg (abs_nonneg (x - μ)) hμ.le)
    linarith
  have hlog : Real.log (1 + a * |x|) ≤ Real.log (1 + a * μ) + |x - μ| / μ := by
    calc Real.log (1 + a * |x|)
      _ ≤ Real.log ((1 + a * μ) * (1 + |x - μ| / μ)) := Real.log_le_log (by positivity) hprod
      _ = Real.log (1 + a * μ) + Real.log (1 + |x - μ| / μ) :=
        Real.log_mul (by positivity) (by positivity)
      _ ≤ Real.log (1 + a * μ) + |x - μ| / μ :=
        add_le_add_right (log_one_add_le_self (div_nonneg (abs_nonneg _) hμ.le)) _
  exact (div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le).trans_eq
    (by simp only [Real.logb]; ring)

private lemma pointwise_logb_one_add_abs_upper {a μ σ : ℝ} (ha : 0 < a) (hμ : 0 < μ) (hσ : 0 < σ)
    (x : ℝ) :
    Real.logb 2 (1 + a * |x|) ≤
      (Real.logb 2 (1 + a * μ) + (Real.log 2)⁻¹ * (σ / (2 * μ))) +
        ((Real.log 2)⁻¹ / (2 * σ * μ)) * (x - μ) ^ 2 := by
  have h1 := pointwise_logb_one_add_abs_le_linear ha hμ x
  have h2 := mul_le_mul_of_nonneg_left (pointwise_am_gm_abs_div hμ hσ x)
    (inv_nonneg.2 (Real.log_pos one_lt_two).le)
  have h3 : (Real.log 2)⁻¹ * (σ / (2 * μ) + (x - μ) ^ 2 / (2 * σ * μ)) =
      (Real.log 2)⁻¹ * (σ / (2 * μ)) + ((Real.log 2)⁻¹ / (2 * σ * μ)) * (x - μ) ^ 2 := by ring
  linarith

private lemma pointwise_sq_logb_one_add_abs_upper {a μ σ : ℝ} (ha : 0 < a) (hμ : 0 < μ)
    (hσ : 0 < σ) (x : ℝ) :
    (Real.logb 2 (1 + a * |x|)) ^ 2 ≤
      ((Real.logb 2 (1 + a * μ)) ^ 2 +
        2 * Real.logb 2 (1 + a * μ) * (Real.log 2)⁻¹ * (σ / (2 * μ))) +
        (2 * Real.logb 2 (1 + a * μ) * (Real.log 2)⁻¹ / (2 * σ * μ) +
          (Real.log 2)⁻¹ ^ 2 / μ ^ 2) * (x - μ) ^ 2 := by
  have hM_nonneg : 0 ≤ Real.logb 2 (1 + a * μ) :=
    Real.logb_nonneg one_lt_two (by linarith [mul_pos ha hμ])
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsq := pow_le_pow_left₀ (logb_two_one_add_abs_nonneg ha.le x)
    (pointwise_logb_one_add_abs_le_linear ha hμ x) 2
  have hexp : (Real.logb 2 (1 + a * μ) + (Real.log 2)⁻¹ * (|x - μ| / μ)) ^ 2 =
      (Real.logb 2 (1 + a * μ)) ^ 2 +
        2 * Real.logb 2 (1 + a * μ) * (Real.log 2)⁻¹ * (|x - μ| / μ) +
        ((Real.log 2)⁻¹ ^ 2 / μ ^ 2) * (x - μ) ^ 2 := by
    rw [← sq_abs (x - μ)]; ring
  have hmid := mul_le_mul_of_nonneg_left (pointwise_am_gm_abs_div hμ hσ x)
    (show 0 ≤ 2 * Real.logb 2 (1 + a * μ) * (Real.log 2)⁻¹ by positivity)
  have hrew : (Real.logb 2 (1 + a * μ)) ^ 2 +
      2 * Real.logb 2 (1 + a * μ) * (Real.log 2)⁻¹ * (σ / (2 * μ) + (x - μ) ^ 2 / (2 * σ * μ)) +
      ((Real.log 2)⁻¹ ^ 2 / μ ^ 2) * (x - μ) ^ 2 =
      ((Real.logb 2 (1 + a * μ)) ^ 2 +
        2 * Real.logb 2 (1 + a * μ) * (Real.log 2)⁻¹ * (σ / (2 * μ))) +
        (2 * Real.logb 2 (1 + a * μ) * (Real.log 2)⁻¹ / (2 * σ * μ) +
          (Real.log 2)⁻¹ ^ 2 / μ ^ 2) * (x - μ) ^ 2 := by ring
  linarith

private lemma logb_sub_le_logb_abs_of_abs_sub_le {a μ r x : ℝ} (ha : 0 < a) (hrm : r ≤ μ)
    (h : |x - μ| ≤ r) :
    Real.logb 2 (1 + a * (μ - r)) ≤ Real.logb 2 (1 + a * |x|) := by
  have hx_ge : μ - r ≤ |x| := (by linarith [(abs_le.1 h).1] : μ - r ≤ x).trans (le_abs_self x)
  have hmr : 0 ≤ μ - r := sub_nonneg.2 hrm
  exact (Real.strictMonoOn_logb one_lt_two).monotoneOn
    (show (0 : ℝ) < 1 + a * (μ - r) by positivity)
    (show (0 : ℝ) < 1 + a * |x| by positivity) (by nlinarith)

private lemma minorant_le_of_le_on_ball {μ r B y x : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hy : 0 ≤ y) (hball : |x - μ| ≤ r → B ≤ y) :
    B + (-(B / r ^ 2)) * (x - μ) ^ 2 ≤ y := by
  rw [show B + (-(B / r ^ 2)) * (x - μ) ^ 2 = B * (1 - (x - μ) ^ 2 / r ^ 2) by ring]
  by_cases h : |x - μ| ≤ r
  · have hfac : 1 - (x - μ) ^ 2 / r ^ 2 ≤ 1 := by
      linarith [show 0 ≤ (x - μ) ^ 2 / r ^ 2 by positivity]
    exact ((mul_le_mul_of_nonneg_left hfac hB).trans_eq (mul_one B)).trans (hball h)
  · push Not at h
    have hsq : r ^ 2 < (x - μ) ^ 2 := by
      simpa only [sq_abs] using pow_lt_pow_left₀ h hr.le two_ne_zero
    have h1 : 1 ≤ (x - μ) ^ 2 / r ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hr)]; linarith
    exact (mul_nonpos_of_nonneg_of_nonpos hB (by linarith)).trans hy

private lemma pointwise_logb_one_add_abs_lower {a μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) (x : ℝ) :
    Real.logb 2 (1 + a * (μ / 2)) +
        (-(Real.logb 2 (1 + a * (μ / 2)) * 4 / μ ^ 2)) * (x - μ) ^ 2 ≤
      Real.logb 2 (1 + a * |x|) := by
  rw [show -(Real.logb 2 (1 + a * (μ / 2)) * 4 / μ ^ 2) =
    -(Real.logb 2 (1 + a * (μ / 2)) / (μ / 2) ^ 2) by ring]
  refine minorant_le_of_le_on_ball (half_pos hμ)
    (Real.logb_nonneg one_lt_two (by linarith [mul_pos ha (half_pos hμ)]))
    (logb_two_one_add_abs_nonneg ha.le x) fun h ↦ ?_
  simpa only [show μ - μ / 2 = μ / 2 by ring] using
    logb_sub_le_logb_abs_of_abs_sub_le ha (by linarith : μ / 2 ≤ μ) h

private lemma pointwise_sq_logb_one_add_abs_lower {a μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) (x : ℝ) :
    (Real.logb 2 (1 + a * (μ / 2))) ^ 2 +
        (-((Real.logb 2 (1 + a * (μ / 2))) ^ 2 * 4 / μ ^ 2)) * (x - μ) ^ 2 ≤
      (Real.logb 2 (1 + a * |x|)) ^ 2 := by
  rw [show -((Real.logb 2 (1 + a * (μ / 2))) ^ 2 * 4 / μ ^ 2) =
    -((Real.logb 2 (1 + a * (μ / 2))) ^ 2 / (μ / 2) ^ 2) by ring]
  refine minorant_le_of_le_on_ball (half_pos hμ) (sq_nonneg _) (sq_nonneg _) fun h ↦ ?_
  refine pow_le_pow_left₀
    (Real.logb_nonneg one_lt_two (by linarith [mul_pos ha (half_pos hμ)])) ?_ 2
  simpa only [show μ - μ / 2 = μ / 2 by ring] using
    logb_sub_le_logb_abs_of_abs_sub_le ha (by linarith : μ / 2 ≤ μ) h

private lemma userGaussianApprox_radius_lower {ρ_u β_k m_k r : ℝ} {L N : ℕ}
    (hρ : 0 < ρ_u) (hβ : 0 < β_k) (hm : 0 < m_k) (hL : 0 < L) (hLN : L < N)
    (hr : 0 < r) (hrm : r ≤ asymptoticMean m_k L N) :
    Real.logb 2 (1 + ρ_u * β_k * (asymptoticMean m_k L N - r)) *
        (1 - asymptoticVar m_k L N / r ^ 2) ≤
      userGaussianApprox ρ_u β_k m_k L N := by
  let a := ρ_u * β_k; let μ := asymptoticMean m_k L N
  let σ_sq := asymptoticVar m_k L N; let v := Real.toNNReal σ_sq
  have ha : 0 < a := mul_pos hρ hβ
  have hσ_sq : 0 < σ_sq := asymptoticVar_pos hm hL hLN
  have hv_coe : (v : ℝ) = σ_sq := Real.coe_toNNReal σ_sq hσ_sq.le
  have hB : 0 ≤ Real.logb 2 (1 + a * (μ - r)) :=
    Real.logb_nonneg one_lt_two (by linarith [mul_nonneg ha.le (sub_nonneg.2 hrm)])
  have hpt : ∀ x : ℝ, Real.logb 2 (1 + a * (μ - r)) +
      (-(Real.logb 2 (1 + a * (μ - r)) / r ^ 2)) * (x - μ) ^ 2 ≤
      Real.logb 2 (1 + a * |x|) := fun x ↦
    minorant_le_of_le_on_ball hr hB (logb_two_one_add_abs_nonneg ha.le x)
      (logb_sub_le_logb_abs_of_abs_sub_le ha hrm)
  have hg_int := (memLp_logb_one_add_mul_abs_gaussianReal μ v ha.le).integrable one_le_two
  rw [userGaussianApprox_eq_integral_gaussianReal ρ_u β_k hm hL hLN]
  have hle := integral_mono_ae (integrable_add_mul_sub_sq_gaussianReal μ v _ _) hg_int
    (ae_of_all _ hpt)
  rw [integral_add_mul_sub_sq_gaussianReal, hv_coe] at hle
  exact (by ring : Real.logb 2 (1 + a * (μ - r)) * (1 - σ_sq / r ^ 2) =
    Real.logb 2 (1 + a * (μ - r)) +
      -(Real.logb 2 (1 + a * (μ - r)) / r ^ 2) * σ_sq).le.trans hle

/-- Two-sided Gaussian moment bounds for `userGaussianApprox`:
for `0 < ρ_u`, `0 < β_k`, `0 < m_k`, and `0 < L < N`, with `μ = asymptoticMean m_k L N` and
`σ_sq = asymptoticVar m_k L N`,
`logb 2 (1 + ρ_u * β_k * (μ / 2)) * (1 - 4 * σ_sq / μ ^ 2) ≤ userGaussianApprox ρ_u β_k m_k L N`
and
`userGaussianApprox ρ_u β_k m_k L N ≤
  logb 2 (1 + ρ_u * β_k * μ) + (log 2)⁻¹ * (sqrt σ_sq / μ)`. -/
theorem userGaussianApprox_bounds {ρ_u β_k m_k : ℝ} {L N : ℕ}
    (hρ : 0 < ρ_u) (hβ : 0 < β_k) (hm : 0 < m_k) (hL : 0 < L) (hLN : L < N) :
    Real.logb 2 (1 + ρ_u * β_k * (asymptoticMean m_k L N / 2)) *
        (1 - 4 * asymptoticVar m_k L N / (asymptoticMean m_k L N) ^ 2) ≤
      userGaussianApprox ρ_u β_k m_k L N ∧
    userGaussianApprox ρ_u β_k m_k L N ≤
      Real.logb 2 (1 + ρ_u * β_k * asymptoticMean m_k L N) +
        (Real.log 2)⁻¹ * (Real.sqrt (asymptoticVar m_k L N) / asymptoticMean m_k L N) := by
  let a := ρ_u * β_k; let μ := asymptoticMean m_k L N
  let σ_sq := asymptoticVar m_k L N; let σ := Real.sqrt σ_sq; let v := Real.toNNReal σ_sq
  have ha : 0 < a := mul_pos hρ hβ
  have hμ : 0 < μ := asymptoticMean_pos hm hL hLN
  have hσ_sq : 0 < σ_sq := asymptoticVar_pos hm hL hLN
  have hσ : 0 < σ := Real.sqrt_pos.2 hσ_sq
  have hv_coe : (v : ℝ) = σ_sq := Real.coe_toNNReal σ_sq hσ_sq.le
  have hg_int := (memLp_logb_one_add_mul_abs_gaussianReal μ v ha.le).integrable one_le_two
  rw [userGaussianApprox_eq_integral_gaussianReal ρ_u β_k hm hL hLN]
  constructor
  · have hle := integral_mono_ae (integrable_add_mul_sub_sq_gaussianReal μ v _ _) hg_int
      (ae_of_all _ (pointwise_logb_one_add_abs_lower ha hμ))
    rw [integral_add_mul_sub_sq_gaussianReal, hv_coe] at hle
    exact (by ring : Real.logb 2 (1 + a * (μ / 2)) * (1 - 4 * σ_sq / μ ^ 2) =
      Real.logb 2 (1 + a * (μ / 2)) +
        -(Real.logb 2 (1 + a * (μ / 2)) * 4 / μ ^ 2) * σ_sq).le.trans hle
  · have hle := integral_mono_ae hg_int (integrable_add_mul_sub_sq_gaussianReal μ v _ _)
      (ae_of_all _ (pointwise_logb_one_add_abs_upper ha hμ hσ))
    rw [integral_add_mul_sub_sq_gaussianReal, hv_coe] at hle
    refine hle.trans_eq ?_
    change (Real.logb 2 (1 + a * μ) + (Real.log 2)⁻¹ * (σ / (2 * μ))) +
        ((Real.log 2)⁻¹ / (2 * σ * μ)) * σ_sq = Real.logb 2 (1 + a * μ) + (Real.log 2)⁻¹ * (σ / μ)
    rw [show σ_sq = σ ^ 2 from (Real.sq_sqrt hσ_sq.le).symm]; field_simp [hμ.ne', hσ.ne']; ring

/-- Two-sided Gaussian moment bounds for `userGaussianApproxSecondMoment`:
for `0 < ρ_u`, `0 < β_k`, `0 < m_k`, and `0 < L < N`, with `μ = asymptoticMean m_k L N` and
`σ_sq = asymptoticVar m_k L N`,
`(logb 2 (1 + ρ_u * β_k * (μ / 2))) ^ 2 * (1 - 4 * σ_sq / μ ^ 2) ≤
userGaussianApproxSecondMoment ρ_u β_k m_k L N`
and
`userGaussianApproxSecondMoment ρ_u β_k m_k L N ≤ (logb 2 (1 + ρ_u * β_k * μ)) ^ 2 +
2 * logb 2 (1 + ρ_u * β_k * μ) * (log 2)⁻¹ * (sqrt σ_sq / μ) + (log 2)⁻¹ ^ 2 * (σ_sq / μ ^ 2)`. -/
theorem userGaussianApproxSecondMoment_bounds {ρ_u β_k m_k : ℝ} {L N : ℕ}
    (hρ : 0 < ρ_u) (hβ : 0 < β_k) (hm : 0 < m_k) (hL : 0 < L) (hLN : L < N) :
    (Real.logb 2 (1 + ρ_u * β_k * (asymptoticMean m_k L N / 2))) ^ 2 *
        (1 - 4 * asymptoticVar m_k L N / (asymptoticMean m_k L N) ^ 2) ≤
      userGaussianApproxSecondMoment ρ_u β_k m_k L N ∧
    userGaussianApproxSecondMoment ρ_u β_k m_k L N ≤
      (Real.logb 2 (1 + ρ_u * β_k * asymptoticMean m_k L N)) ^ 2 +
        2 * Real.logb 2 (1 + ρ_u * β_k * asymptoticMean m_k L N) * (Real.log 2)⁻¹ *
          (Real.sqrt (asymptoticVar m_k L N) / asymptoticMean m_k L N) +
        (Real.log 2)⁻¹ ^ 2 * (asymptoticVar m_k L N / (asymptoticMean m_k L N) ^ 2) := by
  let a := ρ_u * β_k; let μ := asymptoticMean m_k L N
  let σ_sq := asymptoticVar m_k L N; let σ := Real.sqrt σ_sq; let v := Real.toNNReal σ_sq
  have ha : 0 < a := mul_pos hρ hβ
  have hμ : 0 < μ := asymptoticMean_pos hm hL hLN
  have hσ_sq : 0 < σ_sq := asymptoticVar_pos hm hL hLN
  have hσ : 0 < σ := Real.sqrt_pos.2 hσ_sq
  have hv_coe : (v : ℝ) = σ_sq := Real.coe_toNNReal σ_sq hσ_sq.le
  have hg2_int := (memLp_logb_one_add_mul_abs_gaussianReal μ v ha.le).integrable_sq
  rw [userGaussianApproxSecondMoment_eq_integral_gaussianReal ρ_u β_k hm hL hLN]
  constructor
  · have hle := integral_mono_ae (integrable_add_mul_sub_sq_gaussianReal μ v _ _) hg2_int
      (ae_of_all _ (pointwise_sq_logb_one_add_abs_lower ha hμ))
    rw [integral_add_mul_sub_sq_gaussianReal, hv_coe] at hle
    exact (by ring : (Real.logb 2 (1 + a * (μ / 2))) ^ 2 * (1 - 4 * σ_sq / μ ^ 2) =
      (Real.logb 2 (1 + a * (μ / 2))) ^ 2 +
        -((Real.logb 2 (1 + a * (μ / 2))) ^ 2 * 4 / μ ^ 2) * σ_sq).le.trans hle
  · have hle := integral_mono_ae hg2_int (integrable_add_mul_sub_sq_gaussianReal μ v _ _)
      (ae_of_all _ (pointwise_sq_logb_one_add_abs_upper ha hμ hσ))
    rw [integral_add_mul_sub_sq_gaussianReal, hv_coe] at hle
    refine hle.trans_eq ?_
    change ((Real.logb 2 (1 + a * μ)) ^ 2 +
        2 * Real.logb 2 (1 + a * μ) * (Real.log 2)⁻¹ * (σ / (2 * μ))) +
        (2 * Real.logb 2 (1 + a * μ) * (Real.log 2)⁻¹ / (2 * σ * μ) +
          (Real.log 2)⁻¹ ^ 2 / μ ^ 2) * σ_sq =
      (Real.logb 2 (1 + a * μ)) ^ 2 +
        2 * Real.logb 2 (1 + a * μ) * (Real.log 2)⁻¹ * (σ / μ) +
        (Real.log 2)⁻¹ ^ 2 * (σ_sq / μ ^ 2)
    rw [show σ_sq = σ ^ 2 from (Real.sq_sqrt hσ_sq.le).symm]; field_simp [hμ.ne', hσ.ne']; ring

private lemma tendsto_userDeterministicEquivalent_atTop {ρ_u β_k m_k : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : 0 < β_k) (hm : 0 < m_k) (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ userDeterministicEquivalent ρ_u β_k m_k L N) atTop atTop := by
  have hL' : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL
  have hc : 0 < ρ_u * β_k * ((L : ℝ) / m_k) := by positivity
  have harg := tendsto_atTop_add_const_left _ 1
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)
  exact (Real.tendsto_log_atTop.comp harg).atTop_div_const (Real.log_pos one_lt_two)

private lemma tendsto_logb_one_add_mul_asymptoticMean_div {ρ_u β_k m_k c : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : 0 < β_k) (hm : 0 < m_k) (hL : 0 < L) (hc : 0 < c) :
    Tendsto
      (fun N : ℕ ↦ Real.logb 2 (1 + ρ_u * β_k * (c * asymptoticMean m_k L N)) /
        userDeterministicEquivalent ρ_u β_k m_k L N) atTop (𝓝 1) := by
  let a := ρ_u * β_k
  have ha : 0 < a := mul_pos hρ hβ
  have hL' : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL
  have hv : Tendsto (fun N : ℕ ↦ a * ((L : ℝ) / m_k) * Real.log (N : ℝ)) atTop atTop :=
    (((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (div_pos hL' hm)).const_mul_atTop ha).congr fun _ ↦ by dsimp [Function.comp_def]; ring
  have huv : Tendsto
      (fun N : ℕ ↦ (a * (c * asymptoticMean m_k L N)) /
        (a * ((L : ℝ) / m_k) * Real.log (N : ℝ))) atTop (𝓝 c) := by
    have h1 : Tendsto
        (fun N : ℕ ↦ c * (asymptoticMean m_k L N / ((L : ℝ) / m_k * Real.log (N : ℝ))))
        atTop (𝓝 c) := by
      simpa only [mul_one] using
        (tendsto_const_nhds (x := c)).mul (tendsto_asymptoticMean_div_log hm hL)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with N _; field_simp [ha.ne']
  exact tendsto_logb_one_add_div_logb_one_add_of_tendsto_div hc hv huv

private lemma tendsto_sqrt_asymptoticVar_div_asymptoticMean {m_k : ℝ} {L : ℕ}
    (hm : 0 < m_k) (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ Real.sqrt (asymptoticVar m_k L N) / asymptoticMean m_k L N)
      atTop (𝓝 0) := by
  have hsq : Tendsto
      (fun N : ℕ ↦ Real.sqrt (asymptoticVar m_k L N / (asymptoticMean m_k L N) ^ 2))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_asymptoticVar_div_sq_asymptoticMean hm hL)
  refine hsq.congr' ?_
  filter_upwards [eventually_gt_atTop L] with N hLN
  rw [Real.sqrt_div (asymptoticVar_pos hm hL hLN).le,
    Real.sqrt_sq (asymptoticMean_pos hm hL hLN).le]

/-- Single-user first-moment asymptotic equivalence for the Gaussian capacity approximation:
for `0 < ρ_u`, `0 < β_k`, `0 < m_k`, and `0 < L`,
`userGaussianApprox ρ_u β_k m_k L N / userDeterministicEquivalent ρ_u β_k m_k L N → 1` as
`N → ∞`. -/
theorem tendsto_userGaussianApprox_div_userDeterministicEquivalent {ρ_u β_k m_k : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : 0 < β_k) (hm : 0 < m_k) (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ userGaussianApprox ρ_u β_k m_k L N /
      userDeterministicEquivalent ρ_u β_k m_k L N) atTop (𝓝 1) := by
  let D := fun N ↦ userDeterministicEquivalent ρ_u β_k m_k L N
  let μ := fun N ↦ asymptoticMean m_k L N; let σ_sq := fun N ↦ asymptoticVar m_k L N
  have hlog1 : Tendsto (fun N : ℕ ↦ Real.logb 2 (1 + ρ_u * β_k * μ N) / D N) atTop (𝓝 1) := by
    simpa only [one_mul] using
      tendsto_logb_one_add_mul_asymptoticMean_div hρ hβ hm hL zero_lt_one
  have hlog_half :
      Tendsto (fun N : ℕ ↦ Real.logb 2 (1 + ρ_u * β_k * (μ N / 2)) / D N) atTop (𝓝 1) := by
    simpa only [one_div, inv_mul_eq_div] using
      tendsto_logb_one_add_mul_asymptoticMean_div hρ hβ hm hL (by norm_num : (0 : ℝ) < 1 / 2)
  have hvar0 := tendsto_asymptoticVar_div_sq_asymptoticMean hm hL
  have hstd0 := tendsto_sqrt_asymptoticVar_div_asymptoticMean hm hL
  have hD_atTop := tendsto_userDeterministicEquivalent_atTop hρ hβ hm hL
  have hlow : Tendsto
      (fun N : ℕ ↦ (Real.logb 2 (1 + ρ_u * β_k * (μ N / 2)) / D N) *
        (1 - 4 * (σ_sq N / (μ N) ^ 2))) atTop (𝓝 1) := by
    simpa using hlog_half.mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (4 : ℝ))).mul hvar0))
  have hup : Tendsto
      (fun N : ℕ ↦ Real.logb 2 (1 + ρ_u * β_k * μ N) / D N +
        ((Real.log 2)⁻¹ * (Real.sqrt (σ_sq N) / μ N)) / D N) atTop (𝓝 1) := by
    simpa using hlog1.add
      (((tendsto_const_nhds (x := (Real.log 2)⁻¹)).mul hstd0).div_atTop hD_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (max L 1)] with N hN
    have hD := userDeterministicEquivalent_pos hρ hβ hm hL ((le_max_right L 1).trans_lt hN)
    have hb := (userGaussianApprox_bounds hρ hβ hm hL ((le_max_left L 1).trans_lt hN)).1
    exact (by ring : (Real.logb 2 (1 + ρ_u * β_k * (μ N / 2)) / D N) *
      (1 - 4 * (σ_sq N / (μ N) ^ 2)) =
      (Real.logb 2 (1 + ρ_u * β_k * (μ N / 2)) *
        (1 - 4 * σ_sq N / (μ N) ^ 2)) / D N).le.trans (div_le_div_of_nonneg_right hb hD.le)
  · filter_upwards [eventually_gt_atTop (max L 1)] with N hN
    have hD := userDeterministicEquivalent_pos hρ hβ hm hL ((le_max_right L 1).trans_lt hN)
    have hb := (userGaussianApprox_bounds hρ hβ hm hL ((le_max_left L 1).trans_lt hN)).2
    rw [← add_div]; exact div_le_div_of_nonneg_right hb hD.le

/-- Single-user second-moment asymptotic equivalence for the Gaussian capacity approximation:
for `0 < ρ_u`, `0 < β_k`, `0 < m_k`, and `0 < L`,
`userGaussianApproxSecondMoment ρ_u β_k m_k L N /
(userDeterministicEquivalent ρ_u β_k m_k L N) ^ 2 → 1` as `N → ∞`. -/
theorem tendsto_userGaussianApproxSecondMoment_div_sq_userDeterministicEquivalent
    {ρ_u β_k m_k : ℝ} {L : ℕ} (hρ : 0 < ρ_u) (hβ : 0 < β_k) (hm : 0 < m_k) (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ userGaussianApproxSecondMoment ρ_u β_k m_k L N /
      (userDeterministicEquivalent ρ_u β_k m_k L N) ^ 2) atTop (𝓝 1) := by
  let D := fun N ↦ userDeterministicEquivalent ρ_u β_k m_k L N
  let μ := fun N ↦ asymptoticMean m_k L N; let σ_sq := fun N ↦ asymptoticVar m_k L N
  have hlog1 : Tendsto (fun N : ℕ ↦ Real.logb 2 (1 + ρ_u * β_k * μ N) / D N) atTop (𝓝 1) := by
    simpa only [one_mul] using
      tendsto_logb_one_add_mul_asymptoticMean_div hρ hβ hm hL zero_lt_one
  have hlog_half :
      Tendsto (fun N : ℕ ↦ Real.logb 2 (1 + ρ_u * β_k * (μ N / 2)) / D N) atTop (𝓝 1) := by
    simpa only [one_div, inv_mul_eq_div] using
      tendsto_logb_one_add_mul_asymptoticMean_div hρ hβ hm hL (by norm_num : (0 : ℝ) < 1 / 2)
  have hvar0 := tendsto_asymptoticVar_div_sq_asymptoticMean hm hL
  have hstd0 := tendsto_sqrt_asymptoticVar_div_asymptoticMean hm hL
  have hD_atTop := tendsto_userDeterministicEquivalent_atTop hρ hβ hm hL
  have hD2_atTop : Tendsto (fun N : ℕ ↦ (D N) ^ 2) atTop atTop :=
    (hD_atTop.atTop_mul_atTop₀ hD_atTop).congr fun _ ↦ (sq _).symm
  have hlow : Tendsto
      (fun N : ℕ ↦ (Real.logb 2 (1 + ρ_u * β_k * (μ N / 2)) / D N) ^ 2 *
        (1 - 4 * (σ_sq N / (μ N) ^ 2))) atTop (𝓝 1) := by
    simpa using (hlog_half.pow 2).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (4 : ℝ))).mul hvar0))
  have hmid : Tendsto
      (fun N : ℕ ↦ 2 * (Real.logb 2 (1 + ρ_u * β_k * μ N) / D N) *
        (((Real.log 2)⁻¹ * (Real.sqrt (σ_sq N) / μ N)) / D N)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hlog1).mul
      (((tendsto_const_nhds (x := (Real.log 2)⁻¹)).mul hstd0).div_atTop hD_atTop)
  have hlast : Tendsto
      (fun N : ℕ ↦ ((Real.log 2)⁻¹ ^ 2 * (σ_sq N / (μ N) ^ 2)) / (D N) ^ 2) atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := (Real.log 2)⁻¹ ^ 2)).mul hvar0).div_atTop hD2_atTop
  have hup : Tendsto
      (fun N : ℕ ↦ (Real.logb 2 (1 + ρ_u * β_k * μ N) / D N) ^ 2 +
        2 * (Real.logb 2 (1 + ρ_u * β_k * μ N) / D N) *
          (((Real.log 2)⁻¹ * (Real.sqrt (σ_sq N) / μ N)) / D N) +
        ((Real.log 2)⁻¹ ^ 2 * (σ_sq N / (μ N) ^ 2)) / (D N) ^ 2) atTop (𝓝 1) := by
    simpa using ((hlog1.pow 2).add hmid).add hlast
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (max L 1)] with N hN
    have hb :=
      (userGaussianApproxSecondMoment_bounds hρ hβ hm hL ((le_max_left L 1).trans_lt hN)).1
    exact (by ring : (Real.logb 2 (1 + ρ_u * β_k * (μ N / 2)) / D N) ^ 2 *
      (1 - 4 * (σ_sq N / (μ N) ^ 2)) =
      ((Real.logb 2 (1 + ρ_u * β_k * (μ N / 2))) ^ 2 *
        (1 - 4 * σ_sq N / (μ N) ^ 2)) / (D N) ^ 2).le.trans
      (div_le_div_of_nonneg_right hb (sq_nonneg _))
  · filter_upwards [eventually_gt_atTop (max L 1)] with N hN
    have hD := userDeterministicEquivalent_pos hρ hβ hm hL ((le_max_right L 1).trans_lt hN)
    have hb :=
      (userGaussianApproxSecondMoment_bounds hρ hβ hm hL ((le_max_left L 1).trans_lt hN)).2
    have halg : (Real.logb 2 (1 + ρ_u * β_k * μ N) / D N) ^ 2 +
        2 * (Real.logb 2 (1 + ρ_u * β_k * μ N) / D N) *
          (((Real.log 2)⁻¹ * (Real.sqrt (σ_sq N) / μ N)) / D N) +
        ((Real.log 2)⁻¹ ^ 2 * (σ_sq N / (μ N) ^ 2)) / (D N) ^ 2 =
        ((Real.logb 2 (1 + ρ_u * β_k * μ N)) ^ 2 +
          2 * Real.logb 2 (1 + ρ_u * β_k * μ N) * (Real.log 2)⁻¹ * (Real.sqrt (σ_sq N) / μ N) +
          (Real.log 2)⁻¹ ^ 2 * (σ_sq N / (μ N) ^ 2)) / (D N) ^ 2 := by
      field_simp [hD.ne']
    rw [halg]; exact div_le_div_of_nonneg_right hb (sq_nonneg _)

/-- Double-logarithmic scaling of `userGaussianApprox`:
for `0 < ρ_u`, `0 < β_k`, `0 < m_k`, and `0 < L`,
`userGaussianApprox ρ_u β_k m_k L N / logb 2 (log N) → 1` as `N → ∞`. -/
theorem tendsto_userGaussianApprox_div_logb_log {ρ_u β_k m_k : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : 0 < β_k) (hm : 0 < m_k) (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ userGaussianApprox ρ_u β_k m_k L N / Real.logb 2 (Real.log (N : ℝ)))
      atTop (𝓝 1) := by
  have hmul := (tendsto_userGaussianApprox_div_userDeterministicEquivalent hρ hβ hm hL).mul
    (tendsto_userDeterministicEquivalent_div_logb_log hρ hβ hm hL)
  rw [mul_one] at hmul; refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N h1N
  exact div_mul_div_cancel₀ (userDeterministicEquivalent_pos hρ hβ hm hL h1N).ne'

/-- Double-logarithmic scaling of `gaussianApproxMean`:
for `0 < ρ_u`, `∀ k, 0 < β k`, `∀ k, 0 < m k`, and `0 < L`,
`gaussianApproxMean ρ_u β m L N / logb 2 (log N) → K` as `N → ∞`. -/
theorem tendsto_gaussianApproxMean_div_logb_log {K : ℕ} {ρ_u : ℝ} {β m : Fin K → ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k) (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ gaussianApproxMean ρ_u β m L N / Real.logb 2 (Real.log (N : ℝ)))
      atTop (𝓝 (K : ℝ)) := by
  have hsum := tendsto_sum_finset Finset.univ fun k (_ : k ∈ (Finset.univ : Finset (Fin K))) ↦
    tendsto_userGaussianApprox_div_logb_log hρ (hβ k) (hm k) hL
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  exact hsum.congr fun N ↦ by rw [gaussianApproxMean_def, Finset.sum_div]

/-- Multiuser first-moment asymptotic equivalence for the Gaussian capacity approximation:
for `0 < K`, `0 < L`, `0 < ρ_u`, `∀ k, 0 < β k`, and `∀ k, 0 < m k`,
`gaussianApproxMean ρ_u β m L N / deterministicEquivalent ρ_u β m L N → 1` as `N → ∞`. -/
theorem tendsto_gaussianApproxMean_div_deterministicEquivalent {K : ℕ} {ρ_u : ℝ}
    {β m : Fin K → ℝ} {L : ℕ} (hK : 0 < K) (hL : 0 < L) (hρ : 0 < ρ_u)
    (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k) :
    Tendsto (fun N : ℕ ↦ gaussianApproxMean ρ_u β m L N / deterministicEquivalent ρ_u β m L N)
      atTop (𝓝 1) := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hdiv := (tendsto_gaussianApproxMean_div_logb_log hρ hβ hm hL).div
    (tendsto_deterministicEquivalent_div_logb_log hρ hβ hm hL) hK'
  rw [div_self hK'] at hdiv; refine hdiv.congr' ?_
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1]
    with N hlog_gt1
  exact div_div_div_cancel_right₀ (Real.logb_pos one_lt_two hlog_gt1).ne' _ _

private lemma tendsto_logb_one_add_sub_logb_one_add {u v : ℕ → ℝ}
    (hv : Tendsto v atTop atTop) (huv : Tendsto (fun N ↦ u N / v N) atTop (𝓝 1)) :
    Tendsto (fun N ↦ Real.logb 2 (1 + u N) - Real.logb 2 (1 + v N)) atTop (𝓝 0) := by
  have hrat : Tendsto (fun N ↦ (1 + u N) / (1 + v N)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun N ↦ 1 / v N) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hv
    have hnum : Tendsto (fun N ↦ 1 / v N + u N / v N) atTop (𝓝 1) := by
      simpa only [zero_add] using hinv.add huv
    have hden : Tendsto (fun N ↦ 1 / v N + 1) atTop (𝓝 1) := by
      simpa only [zero_add] using hinv.add (tendsto_const_nhds (x := (1 : ℝ)))
    have hq := hnum.div hden one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [hv.eventually_gt_atTop 0] with N hvn
    change (1 / v N + u N / v N) / (1 / v N + 1) = (1 + u N) / (1 + v N)
    field_simp [hvn.ne']
  have hlog : Tendsto (fun N ↦ Real.log ((1 + u N) / (1 + v N))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
  have hdiv :
      Tendsto (fun N ↦ Real.log ((1 + u N) / (1 + v N)) / Real.log 2) atTop (𝓝 0) := by
    simpa only [zero_div] using hlog.div_const (Real.log 2)
  refine hdiv.congr' ?_
  filter_upwards [hv.eventually_gt_atTop 0,
    huv.eventually (eventually_gt_nhds zero_lt_one)] with N hvn hun
  have hu_pos : 0 < 1 + u N := by
    have hu0 : 0 < u N := by
      have hmul := mul_pos hun hvn
      rwa [div_mul_cancel₀ _ hvn.ne'] at hmul
    linarith
  have hv_pos : 0 < 1 + v N := by linarith
  simp only [Real.logb, Real.log_div hu_pos.ne' hv_pos.ne', sub_div]

/-- Single-user asymptotic difference limit for the Gaussian capacity approximation:
for `0 < ρ_u`, `0 < β_k`, `0 < m_k`, and `0 < L`,
`userGaussianApprox ρ_u β_k m_k L N - userDeterministicEquivalent ρ_u β_k m_k L N → 0` as
`N → ∞`. -/
theorem tendsto_userGaussianApprox_sub_userDeterministicEquivalent {ρ_u β_k m_k : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : 0 < β_k) (hm : 0 < m_k) (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦
        userGaussianApprox ρ_u β_k m_k L N - userDeterministicEquivalent ρ_u β_k m_k L N)
      atTop (𝓝 0) := by
  let a := ρ_u * β_k
  let μ : ℕ → ℝ := fun N ↦ asymptoticMean m_k L N
  let σ_sq : ℕ → ℝ := fun N ↦ asymptoticVar m_k L N
  let r : ℕ → ℝ := fun N ↦ μ N / Real.log (μ N)
  let D : ℕ → ℝ := fun N ↦ userDeterministicEquivalent ρ_u β_k m_k L N
  have ha : 0 < a := mul_pos hρ hβ
  have hL' : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL
  have hμ : Tendsto μ atTop atTop := tendsto_asymptoticMean_atTop hm hL
  have hvar0 : Tendsto (fun N ↦ σ_sq N / μ N) atTop (𝓝 0) :=
    tendsto_asymptoticVar_div_asymptoticMean_zero hm hL
  have hstd0 : Tendsto (fun N ↦ Real.sqrt (σ_sq N) / μ N) atTop (𝓝 0) :=
    tendsto_sqrt_asymptoticVar_div_asymptoticMean hm hL
  have hr_div : Tendsto (fun N ↦ r N / μ N) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N ↦ 1 / Real.log (μ N)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (Real.tendsto_log_atTop.comp hμ)
    refine hinv.congr' ?_
    filter_upwards [hμ.eventually_gt_atTop 1] with N hμN
    have hμ0 : μ N ≠ 0 := (zero_lt_one.trans hμN).ne'
    dsimp only [r]; field_simp [hμ0]
  have hdiff1 :
      Tendsto (fun N ↦ Real.logb 2 (1 + a * (μ N - r N)) - Real.logb 2 (1 + a * μ N))
        atTop (𝓝 0) := by
    refine tendsto_logb_one_add_sub_logb_one_add (hμ.const_mul_atTop ha) ?_
    have hsub1 : Tendsto (fun N ↦ 1 - r N / μ N) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_div
    refine hsub1.congr' ?_
    filter_upwards [hμ.eventually_gt_atTop 0] with N hμN
    rw [mul_div_mul_left _ _ ha.ne', sub_div, div_self hμN.ne']
  have hdiff2 : Tendsto (fun N ↦ Real.logb 2 (1 + a * μ N) - D N) atTop (𝓝 0) := by
    have hv : Tendsto (fun N : ℕ ↦ a * ((L : ℝ) / m_k) * Real.log (N : ℝ)) atTop atTop :=
      (((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (div_pos hL' hm)).const_mul_atTop ha).congr fun _ ↦ by dsimp [Function.comp_def]; ring
    have huv : Tendsto
        (fun N ↦ (a * μ N) / (a * ((L : ℝ) / m_k) * Real.log (N : ℝ))) atTop (𝓝 1) :=
      (tendsto_asymptoticMean_div_log hm hL).congr fun N ↦ by
        rw [mul_assoc a, mul_div_mul_left _ _ ha.ne']
    exact (tendsto_logb_one_add_sub_logb_one_add hv huv).congr fun N ↦ by
      simp only [D, userDeterministicEquivalent_def, a]
  have hlog3 : Tendsto (fun x : ℝ ↦ Real.log x ^ 3 / x) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  have herr_up : Tendsto
      (fun N ↦ (2 / Real.log 2) * (σ_sq N / μ N) * (Real.log (μ N) ^ 3 / μ N))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_const_nhds (x := 2 / Real.log 2)).mul hvar0).mul (hlog3.comp hμ)
  have hEv : ∀ᶠ N in atTop, L < N ∧ max (Real.exp 2) (1 + a) < μ N :=
    (eventually_gt_atTop L).and (hμ.eventually_gt_atTop (max (Real.exp 2) (1 + a)))
  have herr : Tendsto
      (fun N ↦ Real.logb 2 (1 + a * (μ N - r N)) * (σ_sq N / (r N) ^ 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_up ?_ ?_
    · filter_upwards [hEv] with N ⟨hLN, hbig⟩
      have hexp2 : Real.exp 2 < μ N := (le_max_left _ _).trans_lt hbig
      have hμ_pos : 0 < μ N := (Real.exp_pos 2).trans hexp2
      have hlog_gt2 : 2 < Real.log (μ N) := by
        simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hexp2
      have hr_le : r N ≤ μ N := div_le_self hμ_pos.le (by linarith : 1 ≤ Real.log (μ N))
      have hB : 0 ≤ Real.logb 2 (1 + a * (μ N - r N)) :=
        Real.logb_nonneg one_lt_two (by linarith [mul_nonneg ha.le (sub_nonneg.2 hr_le)])
      exact mul_nonneg hB (div_nonneg (asymptoticVar_pos hm hL hLN).le (sq_nonneg _))
    · filter_upwards [hEv] with N ⟨hLN, hbig⟩
      have hexp2 : Real.exp 2 < μ N := (le_max_left _ _).trans_lt hbig
      have h1a : 1 + a < μ N := (le_max_right _ _).trans_lt hbig
      have hμ_pos : 0 < μ N := (Real.exp_pos 2).trans hexp2
      have hlog_gt2 : 2 < Real.log (μ N) := by
        simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hexp2
      have hlog_pos : 0 < Real.log (μ N) := by linarith
      have hr_pos : 0 < r N := div_pos hμ_pos hlog_pos
      have hr_le : r N ≤ μ N := div_le_self hμ_pos.le (by linarith : 1 ≤ Real.log (μ N))
      have h1_le : 1 + a * (μ N - r N) ≤ (μ N) ^ 2 := by
        have h1 : 1 + a * (μ N - r N) ≤ 1 + a * μ N := by nlinarith
        have h2 : 1 + a * μ N ≤ (1 + a) * μ N := by nlinarith
        have h3 : (1 + a) * μ N ≤ (μ N) ^ 2 := by nlinarith
        linarith
      have hlog_le : Real.logb 2 (1 + a * (μ N - r N)) ≤ (2 / Real.log 2) * Real.log (μ N) := by
        have harg_pos : 0 < 1 + a * (μ N - r N) := by
          linarith [mul_nonneg ha.le (sub_nonneg.2 hr_le)]
        have hl := Real.log_le_log harg_pos h1_le
        rw [Real.log_pow, Nat.cast_ofNat] at hl
        rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
        have hdiv : (2 / Real.log 2) * Real.log (μ N) * Real.log 2 = 2 * Real.log (μ N) := by
          field_simp [(Real.log_pos one_lt_two).ne']
        linarith
      have hσ_nonneg : 0 ≤ σ_sq N / (r N) ^ 2 :=
        div_nonneg (asymptoticVar_pos hm hL hLN).le (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right hlog_le hσ_nonneg
      refine hmul.trans_eq ?_
      dsimp only [r]
      field_simp [hμ_pos.ne', hlog_pos.ne', (Real.log_pos one_lt_two).ne']
  have hlow : Tendsto
      (fun N ↦ Real.logb 2 (1 + a * (μ N - r N)) * (1 - σ_sq N / (r N) ^ 2) - D N)
      atTop (𝓝 0) := by
    have hcomb := (hdiff1.add hdiff2).sub herr
    rw [add_zero, sub_zero] at hcomb
    exact hcomb.congr fun N ↦ by ring
  have hup : Tendsto
      (fun N ↦ (Real.logb 2 (1 + a * μ N) - D N) + (Real.log 2)⁻¹ * (Real.sqrt (σ_sq N) / μ N))
      atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      hdiff2.add ((tendsto_const_nhds (x := (Real.log 2)⁻¹)).mul hstd0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [hEv] with N ⟨hLN, hbig⟩
    have hexp2 : Real.exp 2 < μ N := (le_max_left _ _).trans_lt hbig
    have hμ_pos : 0 < μ N := (Real.exp_pos 2).trans hexp2
    have hlog_gt2 : 2 < Real.log (μ N) := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hexp2
    have hr_pos : 0 < r N := div_pos hμ_pos (by linarith)
    have hr_le : r N ≤ μ N := div_le_self hμ_pos.le (by linarith : 1 ≤ Real.log (μ N))
    exact sub_le_sub_right (userGaussianApprox_radius_lower hρ hβ hm hL hLN hr_pos hr_le) _
  · filter_upwards [eventually_gt_atTop L] with N hLN
    have hb := (userGaussianApprox_bounds hρ hβ hm hL hLN).2
    linarith

/-- Multiuser asymptotic difference limit for the Gaussian capacity approximation:
for `0 < L`, `0 < ρ_u`, `∀ k, 0 < β k`, and `∀ k, 0 < m k`,
`gaussianApproxMean ρ_u β m L N - deterministicEquivalent ρ_u β m L N → 0` as `N → ∞`. -/
theorem tendsto_gaussianApproxMean_sub_deterministicEquivalent {K : ℕ} {ρ_u : ℝ}
    {β m : Fin K → ℝ} {L : ℕ} (hL : 0 < L) (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k)
    (hm : ∀ k, 0 < m k) :
    Tendsto (fun N : ℕ ↦ gaussianApproxMean ρ_u β m L N - deterministicEquivalent ρ_u β m L N)
      atTop (𝓝 0) := by
  have hsum := tendsto_sum_finset Finset.univ fun k (_ : k ∈ (Finset.univ : Finset (Fin K))) ↦
    tendsto_userGaussianApprox_sub_userDeterministicEquivalent hρ (hβ k) (hm k) hL
  simp only [Finset.sum_const_zero] at hsum
  exact hsum.congr fun N ↦ by
    rw [gaussianApproxMean_def, deterministicEquivalent_def, ← Finset.sum_sub_distrib]

/-- For `0 < ρ_u`, `0 < β_k`, `0 < m_k`, and `0 < L`, the single-user squared coefficient of
variation $\mathbb{V}\{\mathcal{R}_{\mathrm{a},k}\} /
(\mathbb{E}\{\mathcal{R}_{\mathrm{a},k}\})^2$ under the Gaussian capacity approximation tends to
`0` as `N → ∞`. -/
theorem tendsto_userGaussianApprox_scv_zero {ρ_u β_k m_k : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : 0 < β_k) (hm : 0 < m_k) (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ userGaussianApproxVar ρ_u β_k m_k L N /
      (userGaussianApprox ρ_u β_k m_k L N) ^ 2) atTop (𝓝 0) := by
  have h2 := tendsto_userGaussianApproxSecondMoment_div_sq_userDeterministicEquivalent hρ hβ hm hL
  have h1 : Tendsto
      (fun N : ℕ ↦
        (userGaussianApprox ρ_u β_k m_k L N / userDeterministicEquivalent ρ_u β_k m_k L N) ^ 2)
      atTop (𝓝 1) := by
    simpa only [one_pow] using
      (tendsto_userGaussianApprox_div_userDeterministicEquivalent hρ hβ hm hL).pow 2
  have hquot := (h2.div h1 one_ne_zero).sub (tendsto_const_nhds (x := (1 : ℝ)))
  simp only [div_one, sub_self] at hquot; refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_userGaussianApprox_div_userDeterministicEquivalent hρ hβ hm hL).eventually
      (eventually_gt_nhds zero_lt_one)] with N h1N hratio_pos
  have hD := userDeterministicEquivalent_pos hρ hβ hm hL h1N
  have hU : userGaussianApprox ρ_u β_k m_k L N ≠ 0 := fun h0 ↦ by
    rw [h0, zero_div] at hratio_pos; exact lt_irrefl 0 hratio_pos
  change (userGaussianApproxSecondMoment ρ_u β_k m_k L N /
      (userDeterministicEquivalent ρ_u β_k m_k L N) ^ 2) /
      (userGaussianApprox ρ_u β_k m_k L N / userDeterministicEquivalent ρ_u β_k m_k L N) ^ 2 - 1 =
    userGaussianApproxVar ρ_u β_k m_k L N / (userGaussianApprox ρ_u β_k m_k L N) ^ 2
  rw [userGaussianApproxVar_def]; field_simp [hD.ne', hU]

/-- Normalized single-user Gaussian variance limit:
for `0 < ρ_u`, `0 < β_k`, `0 < m_k`, and `0 < L`,
`userGaussianApproxVar ρ_u β_k m_k L N / (logb 2 (log N)) ^ 2 → 0` as `N → ∞`. -/
theorem tendsto_userGaussianApproxVar_div_sq_logb_log {ρ_u β_k m_k : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : 0 < β_k) (hm : 0 < m_k) (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ userGaussianApproxVar ρ_u β_k m_k L N /
      (Real.logb 2 (Real.log (N : ℝ))) ^ 2) atTop (𝓝 0) := by
  have hmul := (tendsto_userGaussianApprox_scv_zero hρ hβ hm hL).mul
    ((tendsto_userGaussianApprox_div_logb_log hρ hβ hm hL).pow 2)
  rw [zero_mul] at hmul; refine hmul.congr' ?_
  filter_upwards [(tendsto_userGaussianApprox_div_logb_log hρ hβ hm hL).eventually
    (eventually_gt_nhds zero_lt_one)] with N hratio_pos
  have hU : userGaussianApprox ρ_u β_k m_k L N ≠ 0 := fun h0 ↦ by
    rw [h0, zero_div] at hratio_pos; exact lt_irrefl 0 hratio_pos
  change (userGaussianApproxVar ρ_u β_k m_k L N / (userGaussianApprox ρ_u β_k m_k L N) ^ 2) *
      (userGaussianApprox ρ_u β_k m_k L N / Real.logb 2 (Real.log (N : ℝ))) ^ 2 = _
  rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero 2 hU)]

/-- For `0 < K`, `0 < L`, `0 < ρ_u`, `∀ k, 0 < β k`, and `∀ k, 0 < m k`, the multiuser squared
coefficient of variation
$\bigl(\sum_{k=1}^K \mathbb{V}\{\mathcal{R}_{\mathrm{a},k}\}\bigr) /
\bigl(\mathbb{E}\{\mathcal{R}_{\mathrm{a}}\}\bigr)^2$ under the Gaussian capacity approximation
tends to `0` as `N → ∞`. -/
theorem tendsto_gaussianApprox_scv_zero {K : ℕ} {ρ_u : ℝ} {β m : Fin K → ℝ} {L : ℕ}
    (hK : 0 < K) (hL : 0 < L) (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k) :
    Tendsto (fun N : ℕ ↦ (∑ k : Fin K, userGaussianApproxVar ρ_u (β k) (m k) L N) /
      (gaussianApproxMean ρ_u β m L N) ^ 2) atTop (𝓝 0) := by
  have hnum : Tendsto
      (fun N : ℕ ↦ (∑ k : Fin K, userGaussianApproxVar ρ_u (β k) (m k) L N) /
        (Real.logb 2 (Real.log (N : ℝ))) ^ 2) atTop (𝓝 0) := by
    have hsum := tendsto_sum_finset Finset.univ fun k (_ : k ∈ (Finset.univ : Finset (Fin K))) ↦
      tendsto_userGaussianApproxVar_div_sq_logb_log hρ (hβ k) (hm k) hL
    simpa only [Finset.sum_const_zero, Finset.sum_div] using hsum
  have hK2 : (K : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 hK.ne')
  have hdiv := hnum.div ((tendsto_gaussianApproxMean_div_logb_log hρ hβ hm hL).pow 2) hK2
  rw [zero_div] at hdiv; refine hdiv.congr' ?_
  filter_upwards
    [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1]
    with N hlog_gt1
  have hlogb_ne : (Real.logb 2 (Real.log (N : ℝ))) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Real.logb_pos one_lt_two hlog_gt1).ne'
  change ((∑ k : Fin K, userGaussianApproxVar ρ_u (β k) (m k) L N) /
      (Real.logb 2 (Real.log (N : ℝ))) ^ 2) /
    (gaussianApproxMean ρ_u β m L N / Real.logb 2 (Real.log (N : ℝ))) ^ 2 = _
  rw [div_pow, div_div_div_cancel_right₀ hlogb_ne]

end Papers.arxiv_2208_04252
