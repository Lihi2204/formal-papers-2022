module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ludwig Baringhaus and Rudolf Grübel, "Mixture representations of noncentral distributions",
arXiv:2206.10236, https://arxiv.org/abs/2206.10236. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
public import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF
public import TauCeti.Probability.Distributions.CompoundPoisson.RandomSum
public import TauCeti.Probability.Distributions.CompoundPoisson.Transforms
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Alternative Mixture Representations in the Normal Case

This module formalizes the general normal-case mixture representations for the noncentral
chi-squared distribution $\chi^2_1(\delta^2)$ of $(X + \delta)^2$ ($X \sim \mathcal{N}(0, 1)$,
$\delta \neq 0$) developed in Sections 2.3 and 3.3 of Baringhaus and Grübel, *Mixture
representations of noncentral distributions*, together with the classical Poisson-exponential
representation from Section 1 and the random-sum index analysis and off-by-one boundary
counterexample for Remark 4.

## Main declarations

* `Papers.«arxiv-2206.10236».seqConvPower`: discrete $k$-fold sequence convolution power
  $p_n^{*k}$ (`hasSum_seqConvPower_mul_pow`).
* `Papers.«arxiv-2206.10236».powerSeriesFun`,
  `Papers.«arxiv-2206.10236».IsAltNormalPair`,
  `Papers.«arxiv-2206.10236».existsUnique_theta`,
  `Papers.«arxiv-2206.10236».altNormalTheta`: power series evaluation, admissibility on
  $(p, q, t_0)$, unique solution $\theta \in (0, t_0)$ to $u(\theta) = |\delta|$ for
  $\delta \neq 0$, and exponentially tilted laws `tiltedPMF` and `tiltedMeasure`.
* `Papers.«arxiv-2206.10236».altNormalCoeff`,
  `Papers.«arxiv-2206.10236».altNormalSupport`,
  `Papers.«arxiv-2206.10236».altNormalDensityReal`,
  `Papers.«arxiv-2206.10236».altNormalMeasure`,
  `Papers.«arxiv-2206.10236».altNormalWeight`,
  `Papers.«arxiv-2206.10236».altNormalIndexMeasure`: the coefficients $b_n$, support $B$,
  component densities $h_n$, component laws, mixing weights $w_\theta(n)$, and mixing law on
  $\mathbb{N}$.
* `Papers.«arxiv-2206.10236».appPoly`,
  `Papers.«arxiv-2206.10236».evenAppPoly`,
  `Papers.«arxiv-2206.10236».hasSum_appPoly_mul_pow`,
  `Papers.«arxiv-2206.10236».M_n_eq_half_add`,
  `Papers.«arxiv-2206.10236».hasSum_evenAppPoly_mul_pow`,
  `Papers.«arxiv-2206.10236».noncentralChiSquaredPDFReal_one_eq_cosh`,
  `Papers.«arxiv-2206.10236».hasSum_altNormalWeight_mul_density`: generalized Appell and
  even-part polynomial generating functions, Legendre duplication, closed-form $\cosh$ density of
  $\chi^2_1(\delta^2)$, and pointwise mixture density expansion.
* `Papers.«arxiv-2206.10236».noncentralChiSquaredMeasure_one_eq_bind_altNormal`,
  `Papers.«arxiv-2206.10236».identDistrib_sq_add_altNormal`,
  `Papers.«arxiv-2206.10236».identDistrib_sq_add_classical`: measure-level and
  random-variable mixture representations $(X + \delta)^2 =_{\mathcal{D}} Y_N$ and the classical
  representation $(X + \delta)^2 =_{\mathcal{D}} X^2 + 2 \sum_{j=0}^{N-1} E_j$.
* `Papers.«arxiv-2206.10236».pgf_altNormalIndexMeasure`,
  `Papers.«arxiv-2206.10236».identDistrib_altNormalIndex_add_compoundPoisson`,
  `Papers.«arxiv-2206.10236».not_identDistrib_altNormalIndex_sum_from_zero`: PGF of $N$,
  compound-Poisson sum representation over `M` summands, and explicit counterexample refuting
  summation from `j = 0` to `M` inclusive (`M + 1` summands).

## Source correspondence

* `main.tex` (`arXiv:2206.10236v1`):
  - Section 1 (`\label{eq:nzchiqua0}`, `\label{eq:chimix}`): `identDistrib_sq_add_classical`,
    `noncentralChiSquaredMeasure_one_eq_sum_classical`.
  - Section 2.3 (`\label{subsec:normal}`, `\label{eq:delta2theta3}`, `\label{eq:defaltnormal2a}`–
    `\label{eq:defaltnormal4}`, `\label{thm:altnormal}`, `\label{eq:repraltnormal}`):
    `seqConvPower`, `IsAltNormalPair`, `altNormalTheta`, `altNormalCoeff`, `altNormalSupport`,
    `altNormalDensityReal`, `altNormalMeasure`, `altNormalWeight`, `altNormalIndexMeasure`,
    `noncentralChiSquaredMeasure_one_eq_bind_altNormal`, `identDistrib_sq_add_altNormal`.
  - Section 2.3 (`\label{rem:altnormal}`, `\label{eq:repraltnormalN}`):
    `pgf_altNormalIndexMeasure`, `identDistrib_altNormalIndex_add_compoundPoisson`,
    `isAltNormalPair_single_one_single_zero`, `not_identDistrib_altNormalIndex_sum_from_zero`.
  - Section 3 (`\label{sec:proofs}`, `\label{eq:densChi}`): `factorial_mul_pow_mul_Gamma_add_half`,
    `chiSquaredPDFReal_odd`, `noncentralChiSquaredPDFReal_one_eq_cosh`.
  - Section 3.3 (`\label{subsec:proofaltnormal}`, `\label{eq:allgdar}`): `appPoly`, `evenAppPoly`,
    `hasSum_appPoly_mul_pow`, `M_n_eq_half_add`, `hasSum_evenAppPoly_mul_pow`,
    `hasSum_altNormalWeight_mul_density`, `hasSum_altNormalWeight`,
    `isProbabilityMeasure_altNormalIndexMeasure`, `altNormalWeight_pos_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_10236

open Filter Finset FormalMultilinearSeries MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

/-! ### 1. Discrete sequence convolution powers -/

/-- The $k$-fold discrete convolution power $p_n^{*k}$ of $p : \mathbb{N} \to \mathbb{R}$, with
$p_0^{*0} = 1$, $p_n^{*0} = 0$ for $n \ge 1$, and $p_n^{*(k+1)} = \sum_{j=0}^n p_j^{*k} p_{n-j}$. -/
def seqConvPower (p : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => ∑ j ∈ Finset.range (n + 1), seqConvPower p k j * p (n - j)

@[simp, grind =]
theorem seqConvPower_zero_zero (p : ℕ → ℝ) : seqConvPower p 0 0 = 1 := (rfl)

@[simp, grind =]
theorem seqConvPower_zero_succ (p : ℕ → ℝ) (n : ℕ) : seqConvPower p 0 (n + 1) = 0 := (rfl)

theorem seqConvPower_succ (p : ℕ → ℝ) (k n : ℕ) :
    seqConvPower p (k + 1) n = ∑ j ∈ Finset.range (n + 1), seqConvPower p k j * p (n - j) := (rfl)

@[simp, grind =]
theorem seqConvPower_one (p : ℕ → ℝ) (n : ℕ) : seqConvPower p 1 n = p n := by
  rw [seqConvPower_succ, Finset.sum_eq_single 0]
  · simp
  · rintro (_ | m) _ hj
    · exact absurd rfl hj
    · simp
  · simp

/-- Nonnegativity of $p$ is preserved by all convolution powers $p^{*k}$. -/
theorem seqConvPower_nonneg {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (k n : ℕ) :
    0 ≤ seqConvPower p k n := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
      rw [seqConvPower_succ]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (ih j) (hp (n - j))

/-- When $p_0 = 0$, the $k$-fold convolution power $p_n^{*k}$ vanishes for $n < k$. -/
theorem seqConvPower_eq_zero_of_lt {p : ℕ → ℝ} (hp0 : p 0 = 0) {k n : ℕ} (hnk : n < k) :
    seqConvPower p k n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
      rw [seqConvPower_succ]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      by_cases hjk : j < k
      · rw [ih hjk, zero_mul]
      · rw [show n - j = 0 by omega, hp0, mul_zero]

/-- Generating series of $p^{*k}$: for $t \ge 0$ and $p \ge 0$ summable against $t^n$,
$\sum_{n=0}^\infty p_n^{*k} t^n = \left(\sum_{n=0}^\infty p_n t^n\right)^k$. -/
theorem hasSum_seqConvPower_mul_pow {p : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hp : ∀ n, 0 ≤ p n)
    (hsum : Summable fun n ↦ p n * t ^ n) (k : ℕ) :
    HasSum (fun n ↦ seqConvPower p k n * t ^ n) ((∑' n, p n * t ^ n) ^ k) := by
  induction k with
  | zero =>
      rw [pow_zero]
      convert hasSum_single (f := fun n ↦ seqConvPower p 0 n * t ^ n) 0 (fun n hn ↦ ?_) using 1
      · simp
      · cases n <;> [exact absurd rfl hn; simp]
  | succ k ih =>
      have hnorm_k : Summable fun n ↦ ‖seqConvPower p k n * t ^ n‖ :=
        ih.summable.congr fun n ↦
          (Real.norm_of_nonneg (mul_nonneg (seqConvPower_nonneg hp k n) (pow_nonneg ht n))).symm
      have hnorm_p : Summable fun n ↦ ‖p n * t ^ n‖ :=
        hsum.congr fun n ↦ (Real.norm_of_nonneg (mul_nonneg (hp n) (pow_nonneg ht n))).symm
      have hcauchy := hasSum_sum_range_mul_of_summable_norm hnorm_k hnorm_p
      rw [ih.tsum_eq, ← pow_succ] at hcauchy
      refine hcauchy.congr_fun fun n ↦ ?_
      rw [seqConvPower_succ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [show t ^ n = t ^ j * t ^ (n - j) by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]]
      ring

/-! ### 2. Power series functions, admissibility, parameter inversion, and exponential tilting -/

/-- The power series function $t \mapsto \sum_{n=0}^\infty a_n t^n$ of
$a : \mathbb{N} \to \mathbb{R}$. -/
def powerSeriesFun (a : ℕ → ℝ) (t : ℝ) : ℝ := ∑' n, a n * t ^ n

theorem powerSeriesFun_def (a : ℕ → ℝ) (t : ℝ) : powerSeriesFun a t = ∑' n, a n * t ^ n := (rfl)

@[simp, grind =]
theorem powerSeriesFun_zero (a : ℕ → ℝ) : powerSeriesFun a 0 = a 0 := by
  rw [powerSeriesFun_def, tsum_eq_single 0] <;> simp +contextual

/-- Admissibility conditions from Section 2.3 on $(p, q, t_0)$: $0 < t_0$, $p_n \ge 0$, $q_n \ge 0$,
$p_0 = 0$, $v \not\equiv 0$, convergence of $u(t) = \sum p_n t^n$ and $v(t) = \sum q_n t^n$ on
$[0, t_0)$, and $\lim_{t \uparrow t_0} u(t) = \infty$. -/
structure IsAltNormalPair (p q : ℕ → ℝ) (t₀ : ℝ≥0∞) : Prop where
  /-- Positivity of the convergence radius parameter $t_0$. -/
  t₀_pos : 0 < t₀
  /-- Nonnegativity of $p_n$. -/
  p_nonneg : ∀ n, 0 ≤ p n
  /-- Nonnegativity of $q_n$. -/
  q_nonneg : ∀ n, 0 ≤ q n
  /-- Vanishing constant term $p_0 = 0$. -/
  p_zero : p 0 = 0
  /-- Nontriviality $v \not\equiv 0$. -/
  exists_q_pos : ∃ n, 0 < q n
  /-- Summability of $u(t) = \sum_{n=0}^\infty p_n t^n$ on $[0, t_0)$. -/
  summable_p : ∀ ⦃t : ℝ⦄, 0 ≤ t → ENNReal.ofReal t < t₀ → Summable fun n ↦ p n * t ^ n
  /-- Summability of $v(t) = \sum_{n=0}^\infty q_n t^n$ on $[0, t_0)$. -/
  summable_q : ∀ ⦃t : ℝ⦄, 0 ≤ t → ENNReal.ofReal t < t₀ → Summable fun n ↦ q n * t ^ n
  /-- Divergence $\lim_{t \uparrow t_0} u(t) = \infty$ on $[0, t_0)$. -/
  unbounded_p : ∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t < t₀ ∧ M < powerSeriesFun p t

section AdmissiblePair

variable {p q : ℕ → ℝ} {t₀ : ℝ≥0∞}

/-- Every admissible sequence $p$ has at least one positive index $n \ge 1$ with $p_n > 0$. -/
theorem IsAltNormalPair.exists_p_pos (h : IsAltNormalPair p q t₀) : ∃ n ≥ 1, 0 < p n := by
  obtain ⟨t, _, _, htM⟩ := h.unbounded_p 0
  by_contra! hall
  have hzero : ∀ n, p n * t ^ n = 0 := fun
    | 0 => by simp [h.p_zero]
    | m + 1 => by simp [le_antisymm (hall (m + 1) (Nat.succ_pos m)) (h.p_nonneg _)]
  simp [powerSeriesFun_def, hzero] at htM

/-- At $t = 0$, $u(0) = 0$. -/
theorem IsAltNormalPair.powerSeriesFun_p_zero (h : IsAltNormalPair p q t₀) :
    powerSeriesFun p 0 = 0 := by rw [powerSeriesFun_zero, h.p_zero]

/-- On $[0, t_0)$, $u(t) \ge 0$. -/
theorem IsAltNormalPair.powerSeriesFun_p_nonneg (h : IsAltNormalPair p q t₀) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ powerSeriesFun p t :=
  tsum_nonneg fun n ↦ mul_nonneg (h.p_nonneg n) (pow_nonneg ht n)

/-- On $(0, t_0)$, $u(t) > 0$. -/
theorem IsAltNormalPair.powerSeriesFun_p_pos (h : IsAltNormalPair p q t₀) {t : ℝ}
    (ht0 : 0 < t) (htt₀ : ENNReal.ofReal t < t₀) : 0 < powerSeriesFun p t := by
  obtain ⟨m, _, hpm⟩ := h.exists_p_pos
  exact (h.summable_p ht0.le htt₀).tsum_pos
    (fun n ↦ mul_nonneg (h.p_nonneg n) (pow_nonneg ht0.le n)) m (mul_pos hpm (pow_pos ht0 m))

/-- On $(0, t_0)$, $v(t) > 0$. -/
theorem IsAltNormalPair.powerSeriesFun_q_pos (h : IsAltNormalPair p q t₀) {t : ℝ}
    (ht0 : 0 < t) (htt₀ : ENNReal.ofReal t < t₀) : 0 < powerSeriesFun q t := by
  obtain ⟨m, hqm⟩ := h.exists_q_pos
  exact (h.summable_q ht0.le htt₀).tsum_pos
    (fun n ↦ mul_nonneg (h.q_nonneg n) (pow_nonneg ht0.le n)) m (mul_pos hqm (pow_pos ht0 m))

/-- Strict monotonicity of $u(t) = \sum_{n=0}^\infty p_n t^n$ on $\{t \ge 0 \mid t < t_0\}$. -/
theorem strictMonoOn_powerSeriesFun_p (h : IsAltNormalPair p q t₀) :
    StrictMonoOn (powerSeriesFun p) {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < t₀} := by
  intro x hx y hy hxy
  obtain ⟨m, hm1, hpm⟩ := h.exists_p_pos
  refine Summable.tsum_lt_tsum_of_nonneg (i := m)
    (fun n ↦ mul_nonneg (h.p_nonneg n) (pow_nonneg hx.1 n))
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy.le n) (h.p_nonneg n))
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.1 (by omega)) hpm)
    (h.summable_p hy.1 hy.2)

private lemma hasFPowerSeriesOnBall_of_summable_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (ht₀ : 0 < t₀)
    (hsum : ∀ ⦃t : ℝ⦄, 0 ≤ t → ENNReal.ofReal t < t₀ → Summable fun n ↦ a n * t ^ n) :
    HasFPowerSeriesOnBall (powerSeriesFun a) (ofScalars ℝ a) 0 t₀ := by
  have hrad : t₀ ≤ (ofScalars ℝ a).radius := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun r _ hrt₀ ↦ le_radius_of_summable_norm _ ?_
    refine (hsum r.coe_nonneg (by simpa only [ENNReal.ofReal_coe_nnreal] using hrt₀)).congr
      fun n ↦ ?_
    rw [ofScalars_norm, Real.norm_of_nonneg (ha n)]
  refine ⟨hrad, ht₀, ?_⟩
  intro y hy
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Real.norm_eq_abs] at hy
  have habs : Summable fun n ↦ ‖a n * y ^ n‖ := (hsum (abs_nonneg y) hy).congr fun n ↦ by
    rw [norm_mul, Real.norm_of_nonneg (ha n), norm_pow, Real.norm_eq_abs]
  simpa only [zero_add, ofScalars_apply_eq, smul_eq_mul, powerSeriesFun_def] using
    habs.of_norm.hasSum

/-- Continuity of $u(t) = \sum_{n=0}^\infty p_n t^n$ on $\{t \ge 0 \mid t < t_0\}$. -/
theorem continuousOn_powerSeriesFun_p (h : IsAltNormalPair p q t₀) :
    ContinuousOn (powerSeriesFun p) {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < t₀} := by
  refine (hasFPowerSeriesOnBall_of_summable_nonneg h.p_nonneg h.t₀_pos
    h.summable_p).continuousOn.mono fun t ht ↦ ?_
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Real.norm_of_nonneg ht.1]
  exact ht.2

/-- For every $\delta \neq 0$, there exists a unique $\theta \in (0, t_0)$ solving
$u(\theta) = |\delta|$ (`\label{eq:delta2theta3}`). -/
theorem existsUnique_theta (h : IsAltNormalPair p q t₀) {δ : ℝ} (hδ : δ ≠ 0) :
    ∃! θ : ℝ, 0 < θ ∧ ENNReal.ofReal θ < t₀ ∧ powerSeriesFun p θ = |δ| := by
  have hδpos : 0 < |δ| := abs_pos.mpr hδ
  obtain ⟨t₁, ht₁0, ht₁t₀, ht₁M⟩ := h.unbounded_p |δ|
  have hcont : ContinuousOn (powerSeriesFun p) (Icc 0 t₁) :=
    (continuousOn_powerSeriesFun_p h).mono fun t ht ↦
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt ht₁t₀⟩
  have hivt : |δ| ∈ powerSeriesFun p '' Icc 0 t₁ :=
    isPreconnected_Icc.intermediate_value (left_mem_Icc.mpr ht₁0) (right_mem_Icc.mpr ht₁0) hcont
      ⟨by rw [h.powerSeriesFun_p_zero]; exact hδpos.le, ht₁M.le⟩
  rcases hivt with ⟨θ, ⟨hθ0, hθt₁⟩, hθeq⟩
  have hθpos : 0 < θ := hθ0.eq_or_lt.resolve_left fun h0 ↦ by
    rw [← h0, h.powerSeriesFun_p_zero] at hθeq; linarith
  have hθt₀ : ENNReal.ofReal θ < t₀ := (ENNReal.ofReal_le_ofReal hθt₁).trans_lt ht₁t₀
  exact ⟨θ, ⟨hθpos, hθt₀, hθeq⟩, fun θ' ⟨hθ'pos, hθ't₀, hθ'eq⟩ ↦
    (strictMonoOn_powerSeriesFun_p h).injOn ⟨hθ'pos.le, hθ't₀⟩ ⟨hθpos.le, hθt₀⟩
      (hθ'eq.trans hθeq.symm)⟩

/-- The transformed parameter $\theta = u^{-1}(|\delta|)$ from `\eqref{eq:delta2theta3}` for an
admissible pair $(p, q, t_0)$ and $\delta \neq 0$, defaulting to $0$ otherwise. -/
def altNormalTheta (p q : ℕ → ℝ) (t₀ : ℝ≥0∞) (δ : ℝ) : ℝ := by
  classical
  exact if h : IsAltNormalPair p q t₀ ∧ δ ≠ 0 then (existsUnique_theta h.1 h.2).choose else 0

/-- Defining specification of `altNormalTheta`: $0 < \theta < t_0$ and $u(\theta) = |\delta|$. -/
theorem altNormalTheta_spec (h : IsAltNormalPair p q t₀) {δ : ℝ} (hδ : δ ≠ 0) :
    0 < altNormalTheta p q t₀ δ ∧
      ENNReal.ofReal (altNormalTheta p q t₀ δ) < t₀ ∧
      powerSeriesFun p (altNormalTheta p q t₀ δ) = |δ| := by
  unfold altNormalTheta
  rw [dite_eq_left ⟨h, hδ⟩]
  exact (existsUnique_theta h hδ).choose_spec.1

/-- Uniqueness of `altNormalTheta`: any $\theta' \in (0, t_0)$ with $u(\theta') = |\delta|$ equals
`altNormalTheta p q t₀ δ`. -/
theorem altNormalTheta_unique (h : IsAltNormalPair p q t₀) {δ θ' : ℝ} (hδ : δ ≠ 0)
    (hθ'0 : 0 < θ') (hθ't₀ : ENNReal.ofReal θ' < t₀) (hθ'eq : powerSeriesFun p θ' = |δ|) :
    θ' = altNormalTheta p q t₀ δ := by
  unfold altNormalTheta
  rw [dite_eq_left ⟨h, hδ⟩]
  exact (existsUnique_theta h hδ).choose_spec.2 θ' ⟨hθ'0, hθ't₀, hθ'eq⟩

/-- Exponentially tilted discrete probability mass function
$a_\theta(n) = a_n \theta^n / w(\theta)$. -/
def tiltedPMF (a : ℕ → ℝ) (θ : ℝ) (n : ℕ) : ℝ := (powerSeriesFun a θ)⁻¹ * (a n * θ ^ n)

theorem tiltedPMF_def (a : ℕ → ℝ) (θ : ℝ) (n : ℕ) :
    tiltedPMF a θ n = (powerSeriesFun a θ)⁻¹ * (a n * θ ^ n) := (rfl)

/-- The discrete measure on $\mathbb{N}$ induced by `tiltedPMF a θ`. -/
def tiltedMeasure (a : ℕ → ℝ) (θ : ℝ) : Measure ℕ :=
  Measure.sum fun n ↦ ENNReal.ofReal (tiltedPMF a θ n) • Measure.dirac n

theorem tiltedMeasure_def (a : ℕ → ℝ) (θ : ℝ) :
    tiltedMeasure a θ = Measure.sum fun n ↦ ENNReal.ofReal (tiltedPMF a θ n) • Measure.dirac n :=
  (rfl)

private lemma hasSum_tiltedPMF {a : ℕ → ℝ} {θ : ℝ}
    (hsum : Summable fun n ↦ a n * θ ^ n) (hw : powerSeriesFun a θ ≠ 0) :
    HasSum (tiltedPMF a θ) 1 := by
  have hs := hsum.hasSum.mul_left (powerSeriesFun a θ)⁻¹
  rw [← powerSeriesFun_def, inv_mul_cancel₀ hw] at hs
  exact hs.congr_fun fun n ↦ (tiltedPMF_def a θ n).symm

/-- For $\theta \in (0, t_0)$, the tilted weights $p_\theta(n) = p_n \theta^n / u(\theta)$ sum
to $1$. -/
theorem hasSum_tiltedPMF_p (h : IsAltNormalPair p q t₀) {θ : ℝ}
    (hθ0 : 0 < θ) (hθt₀ : ENNReal.ofReal θ < t₀) : HasSum (tiltedPMF p θ) 1 :=
  hasSum_tiltedPMF (h.summable_p hθ0.le hθt₀) (h.powerSeriesFun_p_pos hθ0 hθt₀).ne'

/-- For $\theta \in (0, t_0)$, the tilted weights $q_\theta(n) = q_n \theta^n / v(\theta)$ sum
to $1$. -/
theorem hasSum_tiltedPMF_q (h : IsAltNormalPair p q t₀) {θ : ℝ}
    (hθ0 : 0 < θ) (hθt₀ : ENNReal.ofReal θ < t₀) : HasSum (tiltedPMF q θ) 1 :=
  hasSum_tiltedPMF (h.summable_q hθ0.le hθt₀) (h.powerSeriesFun_q_pos hθ0 hθt₀).ne'

private lemma isProbabilityMeasure_of_hasSum_pmf {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hsum : HasSum w 1) :
    IsProbabilityMeasure (Measure.sum fun n ↦ ENNReal.ofReal (w n) • Measure.dirac n) := by
  constructor
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [_root_.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hw hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]

private lemma measureReal_singleton_sum_dirac {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (n : ℕ) :
    (Measure.sum fun k ↦ ENNReal.ofReal (w k) • Measure.dirac k).real {n} = w n := by
  rw [measureReal_def, Measure.sum_apply _ (measurableSet_singleton n), tsum_eq_single n]
  · simp [hw n]
  · intro k hk; simp [hk]

private lemma tiltedPMF_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {θ : ℝ} (hθ0 : 0 ≤ θ) (n : ℕ) :
    0 ≤ tiltedPMF a θ n :=
  mul_nonneg (inv_nonneg.mpr (tsum_nonneg fun k ↦ mul_nonneg (ha k) (pow_nonneg hθ0 k)))
    (mul_nonneg (ha n) (pow_nonneg hθ0 n))

/-- `tiltedMeasure p θ` is a probability measure on $\mathbb{N}$ for $\theta \in (0, t_0)$. -/
theorem isProbabilityMeasure_tiltedMeasure_p (h : IsAltNormalPair p q t₀) {θ : ℝ}
    (hθ0 : 0 < θ) (hθt₀ : ENNReal.ofReal θ < t₀) : IsProbabilityMeasure (tiltedMeasure p θ) :=
  isProbabilityMeasure_of_hasSum_pmf (tiltedPMF_nonneg h.p_nonneg hθ0.le)
    (hasSum_tiltedPMF_p h hθ0 hθt₀)

/-- `tiltedMeasure q θ` is a probability measure on $\mathbb{N}$ for $\theta \in (0, t_0)$. -/
theorem isProbabilityMeasure_tiltedMeasure_q (h : IsAltNormalPair p q t₀) {θ : ℝ}
    (hθ0 : 0 < θ) (hθt₀ : ENNReal.ofReal θ < t₀) : IsProbabilityMeasure (tiltedMeasure q θ) :=
  isProbabilityMeasure_of_hasSum_pmf (tiltedPMF_nonneg h.q_nonneg hθ0.le)
    (hasSum_tiltedPMF_q h hθ0 hθt₀)

private lemma pgf_tiltedMeasure_aux {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {θ t : ℝ} (hθ0 : 0 ≤ θ)
    [IsProbabilityMeasure (tiltedMeasure a θ)] (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pgf id (tiltedMeasure a θ) t = powerSeriesFun a (θ * t) / powerSeriesFun a θ := by
  rw [pgf_eq_tsum _ (abs_le.mpr ⟨by linarith, ht1⟩)]
  simp_rw [tiltedMeasure, measureReal_singleton_sum_dirac (tiltedPMF_nonneg ha hθ0), tiltedPMF]
  have hterm : (fun n ↦ (powerSeriesFun a θ)⁻¹ * (a n * θ ^ n) * t ^ n) =
      fun n ↦ (powerSeriesFun a θ)⁻¹ * (a n * (θ * t) ^ n) := by
    funext n; rw [mul_pow]; ring
  rw [hterm, tsum_mul_left, ← powerSeriesFun_def, div_eq_inv_mul]

/-- For $\theta \in (0, t_0)$ and $0 \le t \le 1$, the PGF of `tiltedMeasure p θ` is
$u(\theta t) / u(\theta)$. -/
theorem pgf_tiltedMeasure_p (h : IsAltNormalPair p q t₀) {θ t : ℝ}
    (hθ0 : 0 < θ) (hθt₀ : ENNReal.ofReal θ < t₀) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pgf id (tiltedMeasure p θ) t = powerSeriesFun p (θ * t) / powerSeriesFun p θ := by
  let _ := isProbabilityMeasure_tiltedMeasure_p h hθ0 hθt₀
  exact pgf_tiltedMeasure_aux h.p_nonneg hθ0.le ht0 ht1

/-- For $\theta \in (0, t_0)$ and $0 \le t \le 1$, the PGF of `tiltedMeasure q θ` is
$v(\theta t) / v(\theta)$. -/
theorem pgf_tiltedMeasure_q (h : IsAltNormalPair p q t₀) {θ t : ℝ}
    (hθ0 : 0 < θ) (hθt₀ : ENNReal.ofReal θ < t₀) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pgf id (tiltedMeasure q θ) t = powerSeriesFun q (θ * t) / powerSeriesFun q θ := by
  let _ := isProbabilityMeasure_tiltedMeasure_q h hθ0 hθt₀
  exact pgf_tiltedMeasure_aux h.q_nonneg hθ0.le ht0 ht1

end AdmissiblePair

/-! ### 3. Mixture coefficients, support, component densities, and weights -/

/-- The coefficient
$b_n = \sum_{k=0}^{\lfloor n/2 \rfloor} \left(\sum_{\ell=2k}^n p_\ell^{*2k} q_{n-\ell}\right)
\frac{1}{k! 2^k}$ from `\eqref{eq:defaltnormal2a}`. -/
def altNormalCoeff (p q : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n / 2 + 1),
    (∑ l ∈ Finset.Icc (2 * k) n, seqConvPower p (2 * k) l * q (n - l)) /
      ((Nat.factorial k : ℝ) * 2 ^ k)

theorem altNormalCoeff_def (p q : ℕ → ℝ) (n : ℕ) :
    altNormalCoeff p q n = ∑ k ∈ Finset.range (n / 2 + 1),
      (∑ l ∈ Finset.Icc (2 * k) n, seqConvPower p (2 * k) l * q (n - l)) /
        ((Nat.factorial k : ℝ) * 2 ^ k) := (rfl)

/-- Nonnegativity of $b_n$ for nonnegative sequences $p, q$. -/
theorem altNormalCoeff_nonneg {p q : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n) (n : ℕ) :
    0 ≤ altNormalCoeff p q n := by
  rw [altNormalCoeff_def]
  refine Finset.sum_nonneg fun k _ ↦ div_nonneg ?_ (by positivity)
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (seqConvPower_nonneg hp (2 * k) l) (hq (n - l))

/-- The support set $B = \{n \in \mathbb{N} \mid b_n > 0\}$ from `\eqref{eq:defaltnormal2}`. -/
def altNormalSupport (p q : ℕ → ℝ) : Set ℕ := {n | 0 < altNormalCoeff p q n}

@[simp, grind =]
theorem mem_altNormalSupport_iff {p q : ℕ → ℝ} {n : ℕ} :
    n ∈ altNormalSupport p q ↔ 0 < altNormalCoeff p q n := Iff.rfl

/-- The component density function $h_n(x)$ from `\eqref{eq:defaltnormal3}`:
$b_n^{-1} \sum_{k=0}^{\lfloor n/2 \rfloor}
\left(\sum_{\ell=2k}^n p_\ell^{*2k} q_{n-\ell}\right) \frac{1}{k! 2^k} g_{2k+1}(x)$. -/
def altNormalDensityReal (p q : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (altNormalCoeff p q n)⁻¹ * ∑ k ∈ Finset.range (n / 2 + 1),
    ((∑ l ∈ Finset.Icc (2 * k) n, seqConvPower p (2 * k) l * q (n - l)) /
      ((Nat.factorial k : ℝ) * 2 ^ k)) * TauCeti.Probability.chiSquaredPDFReal (2 * k + 1) x

theorem altNormalDensityReal_def (p q : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    altNormalDensityReal p q n x = (altNormalCoeff p q n)⁻¹ * ∑ k ∈ Finset.range (n / 2 + 1),
      ((∑ l ∈ Finset.Icc (2 * k) n, seqConvPower p (2 * k) l * q (n - l)) /
        ((Nat.factorial k : ℝ) * 2 ^ k)) * TauCeti.Probability.chiSquaredPDFReal (2 * k + 1) x :=
  (rfl)

/-- Nonnegativity of `altNormalDensityReal p q n x` for nonnegative $p, q$. -/
theorem altNormalDensityReal_nonneg {p q : ℕ → ℝ} (hp : ∀ m, 0 ≤ p m) (hq : ∀ m, 0 ≤ q m)
    (n : ℕ) (x : ℝ) : 0 ≤ altNormalDensityReal p q n x := by
  rw [altNormalDensityReal_def]
  refine mul_nonneg (inv_nonneg.mpr (altNormalCoeff_nonneg hp hq n))
    (Finset.sum_nonneg fun k _ ↦ ?_)
  refine mul_nonneg (div_nonneg ?_ (by positivity)) (chiSquaredPDFReal_nonneg (by positivity) x)
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (seqConvPower_nonneg hp (2 * k) l) (hq (n - l))

private lemma altNormalDensityReal_of_neg (p q : ℕ → ℝ) (n : ℕ) {x : ℝ} (hx : x < 0) :
    altNormalDensityReal p q n x = 0 := by
  rw [altNormalDensityReal_def]
  have h0 : ∑ k ∈ Finset.range (n / 2 + 1),
      ((∑ l ∈ Finset.Icc (2 * k) n, seqConvPower p (2 * k) l * q (n - l)) /
        ((Nat.factorial k : ℝ) * 2 ^ k)) * chiSquaredPDFReal (2 * k + 1) x = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [chiSquaredPDFReal_of_neg hx, mul_zero]
  rw [h0, mul_zero]

/-- Measurability of `altNormalDensityReal p q n`. -/
@[fun_prop]
theorem measurable_altNormalDensityReal (p q : ℕ → ℝ) (n : ℕ) :
    Measurable (altNormalDensityReal p q n) := by
  unfold altNormalDensityReal
  refine Measurable.const_mul ?_ _
  exact Finset.measurable_sum _ fun k _ ↦
    (measurable_chiSquaredPDFReal (2 * k + 1)).const_mul _

/-- The probability measure on $\mathbb{R}$ with Lebesgue density `altNormalDensityReal p q n`. -/
def altNormalMeasure (p q : ℕ → ℝ) (n : ℕ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (altNormalDensityReal p q n x)

theorem altNormalMeasure_def (p q : ℕ → ℝ) (n : ℕ) :
    altNormalMeasure p q n =
      volume.withDensity fun x ↦ ENNReal.ofReal (altNormalDensityReal p q n x) := (rfl)

/-- The mixing weight $w_\theta(n) = v(\theta)^{-1} \exp(-u(\theta)^2 / 2) b_n \theta^n$ from
`\eqref{eq:defaltnormal4}`. -/
def altNormalWeight (p q : ℕ → ℝ) (θ : ℝ) (n : ℕ) : ℝ :=
  (powerSeriesFun q θ)⁻¹ * Real.exp (-(powerSeriesFun p θ) ^ 2 / 2) * altNormalCoeff p q n * θ ^ n

theorem altNormalWeight_def (p q : ℕ → ℝ) (θ : ℝ) (n : ℕ) :
    altNormalWeight p q θ n =
      (powerSeriesFun q θ)⁻¹ * Real.exp (-(powerSeriesFun p θ) ^ 2 / 2) *
        altNormalCoeff p q n * θ ^ n := (rfl)

/-- The discrete mixing measure on $\mathbb{N}$ with probability mass function
`altNormalWeight p q θ`. -/
def altNormalIndexMeasure (p q : ℕ → ℝ) (θ : ℝ) : Measure ℕ :=
  Measure.sum fun n ↦ ENNReal.ofReal (altNormalWeight p q θ n) • Measure.dirac n

theorem altNormalIndexMeasure_def (p q : ℕ → ℝ) (θ : ℝ) :
    altNormalIndexMeasure p q θ =
      Measure.sum fun n ↦ ENNReal.ofReal (altNormalWeight p q θ n) • Measure.dirac n := (rfl)

private lemma lintegral_chiSquaredPDFReal_eq_one {k : ℝ} (hk : 0 < k) :
    ∫⁻ x, ENNReal.ofReal (chiSquaredPDFReal k x) = 1 := by
  let _ := isProbabilityMeasure_chiSquaredMeasure hk.le
  have h : chiSquaredMeasure k univ = 1 := measure_univ
  rw [chiSquaredMeasure_eq_withDensity hk, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h
  simpa only [chiSquaredPDF_eq_ofReal] using h

/-- For every $n \in B$ (`n ∈ altNormalSupport p q`), `altNormalMeasure p q n` is a probability
measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_altNormalMeasure {p q : ℕ → ℝ} (hp : ∀ m, 0 ≤ p m)
    (hq : ∀ m, 0 ≤ q m) {n : ℕ} (hn : n ∈ altNormalSupport p q) :
    IsProbabilityMeasure (altNormalMeasure p q n) := by
  rw [mem_altNormalSupport_iff] at hn
  constructor
  rw [altNormalMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  set c := fun k : ℕ ↦ (∑ l ∈ Finset.Icc (2 * k) n, seqConvPower p (2 * k) l * q (n - l)) /
    ((Nat.factorial k : ℝ) * 2 ^ k)
  have hc_nn : ∀ k, 0 ≤ c k := fun k ↦ div_nonneg
    (Finset.sum_nonneg fun l _ ↦ mul_nonneg (seqConvPower_nonneg hp (2 * k) l) (hq (n - l)))
    (by positivity)
  have hfun : (fun x ↦ ENNReal.ofReal (altNormalDensityReal p q n x)) =
      fun x ↦ ENNReal.ofReal (altNormalCoeff p q n)⁻¹ *
        ∑ k ∈ Finset.range (n / 2 + 1),
          ENNReal.ofReal (c k) * ENNReal.ofReal (chiSquaredPDFReal (2 * k + 1) x) := by
    funext x
    rw [altNormalDensityReal_def, ENNReal.ofReal_mul (inv_nonneg.mpr hn.le),
      ENNReal.ofReal_sum_of_nonneg
        (fun k _ ↦ mul_nonneg (hc_nn k) (chiSquaredPDFReal_nonneg (by positivity) x))]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ ENNReal.ofReal_mul (hc_nn k))
  have hmeas_sum : Measurable fun x ↦
      ∑ k ∈ Finset.range (n / 2 + 1),
        ENNReal.ofReal (c k) * ENNReal.ofReal (chiSquaredPDFReal (2 * k + 1) x) :=
    Finset.measurable_sum _ fun k _ ↦
      (measurable_chiSquaredPDFReal (2 * (k : ℝ) + 1)).ennreal_ofReal.const_mul _
  rw [hfun, lintegral_const_mul _ hmeas_sum,
    lintegral_finsetSum _ fun (k : ℕ) _ ↦
      (measurable_chiSquaredPDFReal (2 * (k : ℝ) + 1)).ennreal_ofReal.const_mul _]
  have hsum_eq : (∑ k ∈ Finset.range (n / 2 + 1),
      ∫⁻ x, ENNReal.ofReal (c k) * ENNReal.ofReal (chiSquaredPDFReal (2 * k + 1) x)) =
      ENNReal.ofReal (altNormalCoeff p q n) := by
    rw [altNormalCoeff_def, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hc_nn k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmeas_k : Measurable fun x ↦ ENNReal.ofReal (chiSquaredPDFReal (2 * k + 1) x) :=
      (measurable_chiSquaredPDFReal (2 * (k : ℝ) + 1)).ennreal_ofReal
    rw [lintegral_const_mul _ hmeas_k, lintegral_chiSquaredPDFReal_eq_one (by positivity), mul_one]
  rw [hsum_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne',
    ENNReal.ofReal_one]

/-! ### 4. Generating-function and density calculations (Section 3.3) -/

/-- Generalized Appell polynomial sequence
$L_n(x) = \sum_{k=0}^n \left(\sum_{\ell=k}^n p_\ell^{*k} q_{n-\ell}\right) \frac{x^k}{k!}$. -/
def appPoly (p q : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (∑ l ∈ Finset.Icc k n, seqConvPower p k l * q (n - l)) * (x ^ k / (Nat.factorial k : ℝ))

theorem appPoly_def (p q : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    appPoly p q n x = ∑ k ∈ Finset.range (n + 1),
      (∑ l ∈ Finset.Icc k n, seqConvPower p k l * q (n - l)) * (x ^ k / (Nat.factorial k : ℝ)) :=
  (rfl)

/-- Swapped-summation representation
$L_n(x) = \sum_{\ell=0}^n \left(\sum_{k=0}^\ell \frac{x^k}{k!} p_\ell^{*k}\right) q_{n-\ell}$
when $p_0 = 0$. -/
theorem appPoly_eq_sum_outer_l {p q : ℕ → ℝ} (hp0 : p 0 = 0) (n : ℕ) (x : ℝ) :
    appPoly p q n x = ∑ l ∈ Finset.range (n + 1),
      (∑ k ∈ Finset.range (l + 1), (x ^ k / (Nat.factorial k : ℝ)) * seqConvPower p k l) *
        q (n - l) := by
  rw [appPoly_def]
  have hL : ∀ k ∈ Finset.range (n + 1),
      (∑ l ∈ Finset.Icc k n, seqConvPower p k l * q (n - l)) * (x ^ k / (Nat.factorial k : ℝ)) =
        ∑ l ∈ Finset.range (n + 1),
          seqConvPower p k l * q (n - l) * (x ^ k / (Nat.factorial k : ℝ)) := by
    intro k _
    rw [Finset.sum_mul]
    refine Finset.sum_subset (fun l hl ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.mem_Icc.mp hl).2)) fun l hl hnot ↦ ?_
    rw [Finset.mem_range] at hl
    rw [Finset.mem_Icc, not_and_or] at hnot
    rcases hnot with hlt | hgt
    · rw [seqConvPower_eq_zero_of_lt hp0 (not_le.mp hlt), zero_mul, zero_mul]
    · omega
  rw [Finset.sum_congr rfl hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.sum_mul]
  have hsub : ∑ k ∈ Finset.range (l + 1),
      seqConvPower p k l * q (n - l) * (x ^ k / (Nat.factorial k : ℝ)) =
    ∑ k ∈ Finset.range (n + 1),
      seqConvPower p k l * q (n - l) * (x ^ k / (Nat.factorial k : ℝ)) := by
    refine Finset.sum_subset (fun k hk ↦ ?_) fun k _ hnot ↦ ?_
    · rw [Finset.mem_range] at hk hl ⊢; omega
    · rw [Finset.mem_range] at hnot
      rw [seqConvPower_eq_zero_of_lt hp0 (not_lt.mp hnot), zero_mul, zero_mul]
  rw [← hsub]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Even-index polynomial sequence
$M_n(x) = \sum_{k=0}^{\lfloor n/2 \rfloor}
\left(\sum_{\ell=2k}^n p_\ell^{*2k} q_{n-\ell}\right) \frac{x^k}{(2k)!}$. -/
def evenAppPoly (p q : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n / 2 + 1),
    (∑ l ∈ Finset.Icc (2 * k) n, seqConvPower p (2 * k) l * q (n - l)) *
      (x ^ k / (Nat.factorial (2 * k) : ℝ))

theorem evenAppPoly_def (p q : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    evenAppPoly p q n x = ∑ k ∈ Finset.range (n / 2 + 1),
      (∑ l ∈ Finset.Icc (2 * k) n, seqConvPower p (2 * k) l * q (n - l)) *
        (x ^ k / (Nat.factorial (2 * k) : ℝ)) := (rfl)

/-- Generating series identity $\sum_{n=0}^\infty L_n(x) \theta^n = v(\theta) \exp(x u(\theta))$
for any admissible pair $(p, q, t_0)$, $\theta \in [0, t_0)$, and $x \in \mathbb{R}$. -/
theorem hasSum_appPoly_mul_pow {p q : ℕ → ℝ} {t₀ : ℝ≥0∞} (h : IsAltNormalPair p q t₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθt₀ : ENNReal.ofReal θ < t₀) (x : ℝ) :
    HasSum (fun n ↦ appPoly p q n x * θ ^ n)
      (powerSeriesFun q θ * Real.exp (x * powerSeriesFun p θ)) := by
  let F : ℕ × ℕ → ℝ := fun kl ↦
    (x ^ kl.1 / (Nat.factorial kl.1 : ℝ)) * (seqConvPower p kl.1 kl.2 * θ ^ kl.2)
  have hF_norm : Summable fun kl : ℕ × ℕ ↦ ‖F kl‖ := by
    rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
    refine ⟨fun k ↦ ?_, ?_⟩
    · refine ((hasSum_seqConvPower_mul_pow hθ0 h.p_nonneg
        (h.summable_p hθ0 hθt₀) k).summable.mul_left ‖x ^ k / (Nat.factorial k : ℝ)‖).congr
        fun l ↦ ?_
      dsimp only [F]
      rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (seqConvPower_nonneg h.p_nonneg k l)
        (pow_nonneg hθ0 l))]
    · refine (NormedSpace.expSeries_div_hasSum_exp (|x| * powerSeriesFun p θ)).summable.congr
        fun k ↦ ?_
      have hk_tsum := (hasSum_seqConvPower_mul_pow hθ0 h.p_nonneg (h.summable_p hθ0 hθt₀) k).tsum_eq
      have hterm_norm : (fun l ↦ ‖F (k, l)‖) =
          fun l ↦ (|x| ^ k / (Nat.factorial k : ℝ)) * (seqConvPower p k l * θ ^ l) := by
        funext l; dsimp only [F]
        rw [norm_mul, norm_div, norm_pow, Real.norm_eq_abs,
          Real.norm_of_nonneg (Nat.cast_nonneg _),
          Real.norm_of_nonneg (mul_nonneg (seqConvPower_nonneg h.p_nonneg k l) (pow_nonneg hθ0 l))]
      rw [hterm_norm, tsum_mul_left, hk_tsum, ← powerSeriesFun_def, mul_pow]
      ring
  have hF_sum : Summable F := hF_norm.of_norm
  let g : ℕ → ℝ := fun l ↦
    (∑ k ∈ Finset.range (l + 1), (x ^ k / (Nat.factorial k : ℝ)) * seqConvPower p k l) * θ ^ l
  have hF_col_hasSum : ∀ l, HasSum (fun k ↦ F (k, l)) (g l) := fun l ↦ by
    have hfin : HasSum (fun k ↦ F (k, l)) (∑ k ∈ Finset.range (l + 1), F (k, l)) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk; dsimp only [F]
        rw [seqConvPower_eq_zero_of_lt h.p_zero (Nat.lt_of_succ_le hk), zero_mul, mul_zero]
    have hsum_eq : ∑ k ∈ Finset.range (l + 1), F (k, l) = g l := by
      dsimp only [F, g]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rwa [hsum_eq] at hfin
  have hF_row_hasSum : ∀ k, HasSum (fun l ↦ F (k, l))
      ((x * powerSeriesFun p θ) ^ k / (Nat.factorial k : ℝ)) := fun k ↦ by
    have hk_hs := (hasSum_seqConvPower_mul_pow hθ0 h.p_nonneg (h.summable_p hθ0 hθt₀) k).mul_left
      (x ^ k / (Nat.factorial k : ℝ))
    have hrow_eq : (x ^ k / (Nat.factorial k : ℝ)) * (∑' n, p n * θ ^ n) ^ k =
        (x * powerSeriesFun p θ) ^ k / (Nat.factorial k : ℝ) := by
      rw [← powerSeriesFun_def, mul_pow]; ring
    rwa [hrow_eq] at hk_hs
  have hg_norm : Summable fun l ↦ ‖g l‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun l ↦ (hF_col_hasSum l).tsum_eq ▸ norm_tsum_le_tsum_norm (hF_norm.prod_symm.prod_factor l))
      hF_norm.prod_symm.prod
  have hg_tsum : ∑' l, g l = Real.exp (x * powerSeriesFun p θ) := by
    calc
      ∑' l, g l = ∑' l, ∑' k, F (k, l) := tsum_congr fun l ↦ (hF_col_hasSum l).tsum_eq.symm
      _ = ∑' k, ∑' l, F (k, l) :=
          hF_sum.tsum_comm' (fun k ↦ hF_sum.prod_factor k) (fun l ↦ hF_sum.prod_symm.prod_factor l)
      _ = ∑' k, (x * powerSeriesFun p θ) ^ k / (Nat.factorial k : ℝ) :=
          tsum_congr fun k ↦ (hF_row_hasSum k).tsum_eq
      _ = Real.exp (x * powerSeriesFun p θ) := by
          rw [Real.exp_eq_exp_ℝ,
            (NormedSpace.expSeries_div_hasSum_exp (x * powerSeriesFun p θ)).tsum_eq]
  have hq_norm : Summable fun n ↦ ‖q n * θ ^ n‖ :=
    (h.summable_q hθ0 hθt₀).congr fun n ↦
      (Real.norm_of_nonneg (mul_nonneg (h.q_nonneg n) (pow_nonneg hθ0 n))).symm
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hg_norm hq_norm
  rw [hg_tsum, ← powerSeriesFun_def,
    mul_comm (Real.exp (x * powerSeriesFun p θ)) (powerSeriesFun q θ)] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  rw [appPoly_eq_sum_outer_l h.p_zero n x, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  dsimp only [g]
  rw [show θ ^ n = θ ^ l * θ ^ (n - l) by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hl))]]
  ring

/-- Even-part cancellation identity: for $x \ge 0$,
$M_n(x) = \frac{1}{2}(L_n(\sqrt{x}) + L_n(-\sqrt{x}))$. -/
theorem M_n_eq_half_add (p q : ℕ → ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    evenAppPoly p q n x = (appPoly p q n (Real.sqrt x) + appPoly p q n (-Real.sqrt x)) / 2 := by
  rw [appPoly_def, appPoly_def, ← Finset.sum_add_distrib, Finset.sum_div]
  set a : ℕ → ℝ := fun m ↦ ∑ l ∈ Finset.Icc m n, seqConvPower p m l * q (n - l)
  have hterm : ∀ m ∈ Finset.range (n + 1),
      (a m * (Real.sqrt x ^ m / (Nat.factorial m : ℝ)) +
          a m * ((-Real.sqrt x) ^ m / (Nat.factorial m : ℝ))) / 2 =
        if Even m then a m * (Real.sqrt x ^ m / (Nat.factorial m : ℝ)) else 0 := fun m _ ↦ by
    by_cases hm : Even m
    · rw [ite_eq_left hm, hm.neg_pow]; ring
    · rw [ite_eq_right hm, (Nat.not_even_iff_odd.mp hm).neg_pow]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, evenAppPoly_def]
  refine Finset.sum_bij (fun k _ ↦ 2 * k) ?_ (fun _ _ _ _ h12 ↦ by omega) ?_ fun k _ ↦ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), even_two_mul k⟩
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    rcases hm.2 with ⟨k, rfl⟩
    exact ⟨k, Finset.mem_range.mpr (by omega), by ring⟩
  · rw [pow_mul, Real.sq_sqrt hx]

/-- Generating series identity for even Appell polynomials: for $x \ge 0$ and
$\theta = u^{-1}(|\delta|)$ ($\delta \neq 0$),
$\frac{1}{2}(\exp(\sqrt{x} \delta) + \exp(-\sqrt{x} \delta)) =
\frac{1}{v(\theta)} \sum_{n=0}^\infty M_n(x) \theta^n$. -/
theorem hasSum_evenAppPoly_mul_pow {p q : ℕ → ℝ} {t₀ : ℝ≥0∞} (h : IsAltNormalPair p q t₀)
    {δ x : ℝ} (hδ : δ ≠ 0) (hx : 0 ≤ x) :
    HasSum (fun n ↦ (powerSeriesFun q (altNormalTheta p q t₀ δ))⁻¹ *
        evenAppPoly p q n x * (altNormalTheta p q t₀ δ) ^ n)
      ((Real.exp (Real.sqrt x * δ) + Real.exp (-Real.sqrt x * δ)) / 2) := by
  obtain ⟨hθ0, hθt₀, huθ⟩ := altNormalTheta_spec h hδ
  have hv_ne : powerSeriesFun q (altNormalTheta p q t₀ δ) ≠ 0 :=
    (h.powerSeriesFun_q_pos hθ0 hθt₀).ne'
  have hs_avg := (((hasSum_appPoly_mul_pow h hθ0.le hθt₀ (Real.sqrt x)).add
    (hasSum_appPoly_mul_pow h hθ0.le hθt₀ (-Real.sqrt x))).div_const 2).mul_left
    (powerSeriesFun q (altNormalTheta p q t₀ δ))⁻¹
  have hcosh_abs : (Real.exp (Real.sqrt x * |δ|) + Real.exp (-Real.sqrt x * |δ|)) / 2 =
      (Real.exp (Real.sqrt x * δ) + Real.exp (-Real.sqrt x * δ)) / 2 := by
    rcases abs_choice δ with h1 | h2
    · rw [h1]
    · rw [h2, show Real.sqrt x * -δ = -Real.sqrt x * δ by ring,
        show -Real.sqrt x * -δ = Real.sqrt x * δ by ring, add_comm]
  have hlim : (powerSeriesFun q (altNormalTheta p q t₀ δ))⁻¹ *
      ((powerSeriesFun q (altNormalTheta p q t₀ δ) *
          Real.exp (Real.sqrt x * powerSeriesFun p (altNormalTheta p q t₀ δ)) +
        powerSeriesFun q (altNormalTheta p q t₀ δ) *
          Real.exp (-Real.sqrt x * powerSeriesFun p (altNormalTheta p q t₀ δ))) / 2) =
      (Real.exp (Real.sqrt x * δ) + Real.exp (-Real.sqrt x * δ)) / 2 := by
    rw [huθ, ← hcosh_abs]; field_simp [hv_ne]
  rw [hlim] at hs_avg
  exact hs_avg.congr_fun fun n ↦ by rw [M_n_eq_half_add p q n hx]; ring

/-- Legendre's duplication identity for half-integers (`arXiv:2206.10236v1`, line 486):
$n!\, 2^{2n}\, \Gamma(n + 1/2) = \sqrt{\pi}\, (2n)!$. -/
theorem factorial_mul_pow_mul_Gamma_add_half (n : ℕ) :
    (Nat.factorial n : ℝ) * 2 ^ (2 * n) * Real.Gamma (n + 1 / 2) =
      Real.sqrt Real.pi * (Nat.factorial (2 * n) : ℝ) := by
  rw [Real.Gamma_nat_add_half_eq_factorial n]
  have hfour : (4 : ℝ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  have hpos : (4 : ℝ) ^ n * (Nat.factorial n : ℝ) ≠ 0 := by positivity
  rw [hfour] at hpos ⊢
  field_simp [hpos]

/-- Explicit formula for the odd-degree central chi-squared density (`\label{eq:densChi}`):
for $x > 0$, $g_{2n+1}(x) = \frac{x^{n - 1/2} e^{-x/2}}{2^{n + 1/2} \Gamma(n + 1/2)}$. -/
theorem chiSquaredPDFReal_odd (n : ℕ) {x : ℝ} (hx : 0 < x) :
    chiSquaredPDFReal (2 * n + 1) x =
      x ^ ((n : ℝ) - 1 / 2) * Real.exp (-x / 2) /
        (2 ^ ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2)) := by
  rw [chiSquaredPDFReal_of_nonneg hx.le, show ((2 : ℝ) * n + 1) / 2 = (n : ℝ) + 1 / 2 by ring,
    show (n : ℝ) + 1 / 2 - 1 = (n : ℝ) - 1 / 2 by ring]

private lemma term_evenAppPoly_eq_chiSquaredPDFReal (k : ℕ) {x : ℝ} (hx : 0 < x) :
    (1 / Real.sqrt (2 * Real.pi * x)) * Real.exp (-x / 2) *
        (x ^ k / (Nat.factorial (2 * k) : ℝ)) =
      (1 / ((Nat.factorial k : ℝ) * 2 ^ k)) * chiSquaredPDFReal (2 * k + 1) x := by
  rw [chiSquaredPDFReal_odd k hx]
  have hdup := factorial_mul_pow_mul_Gamma_add_half k
  have hx_rpow : x ^ ((k : ℝ) - 1 / 2) = x ^ k / Real.sqrt x := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_natCast, Real.rpow_neg hx.le,
      ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have h2_rpow : (2 : ℝ) ^ ((k : ℝ) + 1 / 2) = 2 ^ k * Real.sqrt 2 := by
    rw [Real.rpow_add two_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hsqrt_prod :
      Real.sqrt (2 * Real.pi * x) = Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt x := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul two_pos.le]
  rw [hx_rpow, h2_rpow, hsqrt_prod]
  have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hf2k : (Nat.factorial (2 * k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * k).factorial_ne_zero
  have hgk : Real.Gamma ((k : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [hsx, hs2, hspi, hfk, hf2k, hgk, h2k]
  rw [show (2 * (k : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 by ring,
    show ((2 : ℝ) ^ k) ^ 2 = 2 ^ (2 * k) by rw [← pow_mul, mul_comm]]
  exact hdup

/-- Closed-form hyperbolic-cosine formula for the density $f_\delta(x)$ of $\chi^2_1(\delta^2)$
at $x > 0$ (`arXiv:2206.10236v1`, lines 479–482):
$f_\delta(x) = \frac{1}{\sqrt{2\pi x}} e^{-\delta^2/2} e^{-x/2}
\frac{1}{2}\bigl(e^{\delta \sqrt{x}} + e^{-\delta \sqrt{x}}\bigr)$. -/
theorem noncentralChiSquaredPDFReal_one_eq_cosh (δ : ℝ) {x : ℝ} (hx : 0 < x) :
    noncentralChiSquaredPDFReal 1 (‖δ‖₊ ^ 2) x =
      (1 / Real.sqrt (2 * Real.pi * x)) * Real.exp (-δ ^ 2 / 2) * Real.exp (-x / 2) *
        ((Real.exp (δ * Real.sqrt x) + Real.exp (-δ * Real.sqrt x)) / 2) := by
  rw [noncentralChiSquaredPDFReal_of_pos zero_le_one hx]
  have hcosh := Real.hasSum_cosh (δ * Real.sqrt x)
  rw [Real.cosh_eq, show -(δ * Real.sqrt x) = -δ * Real.sqrt x by ring] at hcosh
  have hmul := hcosh.mul_left
    ((1 / Real.sqrt (2 * Real.pi * x)) * Real.exp (-δ ^ 2 / 2) * Real.exp (-x / 2))
  refine (hmul.congr_fun fun n ↦ ?_).tsum_eq
  have hl_coe : ((‖δ‖₊ ^ 2 / 2 : ℝ≥0) : ℝ) = δ ^ 2 / 2 := by
    simp [NNReal.coe_div, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs]
  rw [poissonMeasure_real_singleton, hl_coe,
    show (δ * Real.sqrt x) ^ (2 * n) = δ ^ (2 * n) * x ^ n by
      rw [mul_pow, pow_mul (Real.sqrt x), Real.sq_sqrt hx.le],
    show (1 : ℝ) + 2 * (n : ℝ) = 2 * (n : ℝ) + 1 by ring]
  calc
    Real.exp (-(δ ^ 2 / 2)) * (δ ^ 2 / 2) ^ n / (Nat.factorial n : ℝ) *
        chiSquaredPDFReal (2 * n + 1) x =
      Real.exp (-δ ^ 2 / 2) * δ ^ (2 * n) *
        ((1 / ((Nat.factorial n : ℝ) * 2 ^ n)) * chiSquaredPDFReal (2 * n + 1) x) := by
      rw [pow_mul δ 2 n, div_pow, neg_div]; ring
    _ = Real.exp (-δ ^ 2 / 2) * δ ^ (2 * n) *
        ((1 / Real.sqrt (2 * Real.pi * x)) * Real.exp (-x / 2) *
          (x ^ n / (Nat.factorial (2 * n) : ℝ))) := by
      rw [← term_evenAppPoly_eq_chiSquaredPDFReal n hx]
    _ = (1 / Real.sqrt (2 * Real.pi * x)) * Real.exp (-δ ^ 2 / 2) * Real.exp (-x / 2) *
        (δ ^ (2 * n) * x ^ n / (Nat.factorial (2 * n) : ℝ)) := by ring

private lemma altNormalWeight_mul_densityReal_eq {p q : ℕ → ℝ} (hp : ∀ m, 0 ≤ p m)
    (hq : ∀ m, 0 ≤ q m) (θ : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    altNormalWeight p q θ n * altNormalDensityReal p q n x =
      (1 / Real.sqrt (2 * Real.pi * x)) * Real.exp (-(powerSeriesFun p θ) ^ 2 / 2) *
        Real.exp (-x / 2) * ((powerSeriesFun q θ)⁻¹ * evenAppPoly p q n x * θ ^ n) := by
  have hsum_eq :
      ∑ k ∈ Finset.range (n / 2 + 1),
          ((∑ l ∈ Finset.Icc (2 * k) n, seqConvPower p (2 * k) l * q (n - l)) /
            ((Nat.factorial k : ℝ) * 2 ^ k)) * chiSquaredPDFReal (2 * k + 1) x =
        (1 / Real.sqrt (2 * Real.pi * x)) * Real.exp (-x / 2) * evenAppPoly p q n x := by
    rw [evenAppPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set S := ∑ l ∈ Finset.Icc (2 * k) n, seqConvPower p (2 * k) l * q (n - l)
    calc
      (S / ((Nat.factorial k : ℝ) * 2 ^ k)) * chiSquaredPDFReal (2 * k + 1) x =
        S * ((1 / ((Nat.factorial k : ℝ) * 2 ^ k)) * chiSquaredPDFReal (2 * k + 1) x) := by ring
      _ = S * ((1 / Real.sqrt (2 * Real.pi * x)) * Real.exp (-x / 2) *
          (x ^ k / (Nat.factorial (2 * k) : ℝ))) := by
        rw [← term_evenAppPoly_eq_chiSquaredPDFReal k hx]
      _ = _ := by ring
  by_cases hbn : altNormalCoeff p q n = 0
  · have hall : ∀ k ∈ Finset.range (n / 2 + 1),
        ∑ l ∈ Finset.Icc (2 * k) n, seqConvPower p (2 * k) l * q (n - l) = 0 := by
      have h0 := hbn
      rw [altNormalCoeff_def, Finset.sum_eq_zero_iff_of_nonneg] at h0
      · exact fun k hk ↦ (div_eq_zero_iff.mp (h0 k hk)).resolve_right (by positivity)
      · exact fun k _ ↦ div_nonneg (Finset.sum_nonneg fun l _ ↦
          mul_nonneg (seqConvPower_nonneg hp (2 * k) l) (hq (n - l))) (by positivity)
    have hM0 : evenAppPoly p q n x = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hall k hk, zero_mul]
    rw [altNormalWeight_def, hbn, mul_zero, zero_mul, zero_mul, hM0, mul_zero, zero_mul, mul_zero]
  · rw [altNormalWeight_def, altNormalDensityReal_def, hsum_eq]
    calc
      (powerSeriesFun q θ)⁻¹ * Real.exp (-(powerSeriesFun p θ) ^ 2 / 2) *
          altNormalCoeff p q n * θ ^ n *
          ((altNormalCoeff p q n)⁻¹ *
            ((1 / Real.sqrt (2 * Real.pi * x)) * Real.exp (-x / 2) * evenAppPoly p q n x)) =
        (altNormalCoeff p q n * (altNormalCoeff p q n)⁻¹) *
          ((1 / Real.sqrt (2 * Real.pi * x)) * Real.exp (-(powerSeriesFun p θ) ^ 2 / 2) *
            Real.exp (-x / 2) * ((powerSeriesFun q θ)⁻¹ * evenAppPoly p q n x * θ ^ n)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hbn, one_mul]

/-- Pointwise mixture representation of the noncentral chi-squared density (`\label{eq:allgdar}`):
for any admissible pair $(p, q, t_0)$, $\delta \neq 0$, $\theta = u^{-1}(|\delta|)$, and $x > 0$,
$\sum_{n=0}^\infty w_\theta(n) h_n(x) = f_\delta(x)$. -/
theorem hasSum_altNormalWeight_mul_density {p q : ℕ → ℝ} {t₀ : ℝ≥0∞} (h : IsAltNormalPair p q t₀)
    {δ x : ℝ} (hδ : δ ≠ 0) (hx : 0 < x) :
    HasSum (fun n ↦ altNormalWeight p q (altNormalTheta p q t₀ δ) n * altNormalDensityReal p q n x)
      (noncentralChiSquaredPDFReal 1 (‖δ‖₊ ^ 2) x) := by
  set θ := altNormalTheta p q t₀ δ
  obtain ⟨_, _, huθ⟩ := altNormalTheta_spec h hδ
  have hs := (hasSum_evenAppPoly_mul_pow h hδ hx.le).mul_left
    ((1 / Real.sqrt (2 * Real.pi * x)) * Real.exp (-δ ^ 2 / 2) * Real.exp (-x / 2))
  have htarget :
      (1 / Real.sqrt (2 * Real.pi * x)) * Real.exp (-δ ^ 2 / 2) * Real.exp (-x / 2) *
          ((Real.exp (Real.sqrt x * δ) + Real.exp (-Real.sqrt x * δ)) / 2) =
        noncentralChiSquaredPDFReal 1 (‖δ‖₊ ^ 2) x := by
    rw [noncentralChiSquaredPDFReal_one_eq_cosh δ hx,
      show Real.sqrt x * δ = δ * Real.sqrt x by ring,
      show -Real.sqrt x * δ = -δ * Real.sqrt x by ring]
  rw [htarget] at hs
  have hu_sq : (powerSeriesFun p θ) ^ 2 = δ ^ 2 := by rw [huθ, sq_abs]
  exact hs.congr_fun fun n ↦ by
    rw [altNormalWeight_mul_densityReal_eq h.p_nonneg h.q_nonneg θ n hx, hu_sq]

/-- Nonnegativity of the mixing weights $w_\theta(n)$ for $\theta \in (0, t_0)$. -/
theorem altNormalWeight_nonneg {p q : ℕ → ℝ} {t₀ : ℝ≥0∞} (h : IsAltNormalPair p q t₀)
    {θ : ℝ} (hθ0 : 0 < θ) (n : ℕ) : 0 ≤ altNormalWeight p q θ n := by
  rw [altNormalWeight_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (inv_nonneg.mpr (tsum_nonneg fun k ↦ mul_nonneg (h.q_nonneg k) (pow_nonneg hθ0.le k)))
    (Real.exp_nonneg _)) (altNormalCoeff_nonneg h.p_nonneg h.q_nonneg n)) (pow_nonneg hθ0.le n)

/-- Exact support characterization: for $\theta \in (0, t_0)$,
$w_\theta(n) > 0 \iff n \in B$ (`altNormalSupport p q`). -/
theorem altNormalWeight_pos_iff {p q : ℕ → ℝ} {t₀ : ℝ≥0∞} (h : IsAltNormalPair p q t₀)
    {θ : ℝ} (hθ0 : 0 < θ) (hθt₀ : ENNReal.ofReal θ < t₀) (n : ℕ) :
    0 < altNormalWeight p q θ n ↔ n ∈ altNormalSupport p q := by
  rw [altNormalWeight_def, mem_altNormalSupport_iff]
  have hv_pos : 0 < (powerSeriesFun q θ)⁻¹ := inv_pos.mpr (h.powerSeriesFun_q_pos hθ0 hθt₀)
  have hexp_pos : 0 < Real.exp (-(powerSeriesFun p θ) ^ 2 / 2) := Real.exp_pos _
  have hpow_pos : 0 < θ ^ n := pow_pos hθ0 n
  refine ⟨fun hw ↦ ?_, fun _ ↦ by positivity⟩
  by_contra hnot
  rw [le_antisymm (not_lt.mp hnot) (altNormalCoeff_nonneg h.p_nonneg h.q_nonneg n),
    mul_zero, zero_mul] at hw
  exact lt_irrefl 0 hw

private lemma noncentralChiSquaredPDF_ae_eq_tsum_altNormal {p q : ℕ → ℝ} {t₀ : ℝ≥0∞}
    (h : IsAltNormalPair p q t₀) {δ : ℝ} (hδ : δ ≠ 0) :
    noncentralChiSquaredPDF 1 (‖δ‖₊ ^ 2) =ᵐ[volume]
      fun x ↦ ∑' n : ℕ, ENNReal.ofReal (altNormalWeight p q (altNormalTheta p q t₀ δ) n) *
        ENNReal.ofReal (altNormalDensityReal p q n x) := by
  obtain ⟨hθ0, _⟩ := altNormalTheta_spec h hδ
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
  rw [noncentralChiSquaredPDF_eq_ofReal]
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · simp [noncentralChiSquaredPDFReal_of_nonpos hx_neg.le, altNormalDensityReal_of_neg p q _ hx_neg]
  · have hs := hasSum_altNormalWeight_mul_density h hδ hx_pos
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (altNormalWeight_nonneg h hθ0 n)
        (altNormalDensityReal_nonneg h.p_nonneg h.q_nonneg n x)) hs.summable]
    exact tsum_congr fun n ↦ ENNReal.ofReal_mul (altNormalWeight_nonneg h hθ0 n)

/-- For every $\theta \in (0, t_0)$, the mixing weights $w_\theta(n)$ sum to $1$
(`arXiv:2206.10236v1`, line 656). -/
theorem hasSum_altNormalWeight {p q : ℕ → ℝ} {t₀ : ℝ≥0∞} (h : IsAltNormalPair p q t₀)
    {θ : ℝ} (hθ0 : 0 < θ) (hθt₀ : ENNReal.ofReal θ < t₀) :
    HasSum (altNormalWeight p q θ) 1 := by
  set δ := powerSeriesFun p θ
  have hδ_pos : 0 < δ := h.powerSeriesFun_p_pos hθ0 hθt₀
  rw [altNormalTheta_unique h hδ_pos.ne' hθ0 hθt₀ (abs_of_pos hδ_pos).symm]
  set θ' := altNormalTheta p q t₀ δ
  obtain ⟨hθ'0, hθ't₀, _⟩ := altNormalTheta_spec h hδ_pos.ne'
  have hlint : (1 : ℝ≥0∞) = ∑' n : ℕ, ENNReal.ofReal (altNormalWeight p q θ' n) := by
    calc
      (1 : ℝ≥0∞) = ∫⁻ x, noncentralChiSquaredPDF 1 (‖δ‖₊ ^ 2) x :=
        (lintegral_noncentralChiSquaredPDF_eq_one zero_lt_one (‖δ‖₊ ^ 2)).symm
      _ = ∫⁻ x, ∑' n : ℕ, ENNReal.ofReal (altNormalWeight p q θ' n) *
            ENNReal.ofReal (altNormalDensityReal p q n x) :=
        lintegral_congr_ae (noncentralChiSquaredPDF_ae_eq_tsum_altNormal h hδ_pos.ne')
      _ = ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (altNormalWeight p q θ' n) *
            ENNReal.ofReal (altNormalDensityReal p q n x) :=
        lintegral_tsum fun n ↦
          ((measurable_altNormalDensityReal p q n).ennreal_ofReal.const_mul _).aemeasurable
      _ = ∑' n : ℕ, ENNReal.ofReal (altNormalWeight p q θ' n) := by
        refine tsum_congr fun n ↦ ?_
        by_cases hn : n ∈ altNormalSupport p q
        · let _ := isProbabilityMeasure_altNormalMeasure h.p_nonneg h.q_nonneg hn
          have hm : altNormalMeasure p q n univ = 1 := measure_univ
          rw [altNormalMeasure_def, withDensity_apply _ MeasurableSet.univ,
            Measure.restrict_univ] at hm
          rw [lintegral_const_mul _ (measurable_altNormalDensityReal p q n).ennreal_ofReal,
            hm, mul_one]
        · have hw0 : altNormalWeight p q θ' n = 0 :=
            le_antisymm (not_lt.mp ((altNormalWeight_pos_iff h hθ'0 hθ't₀ n).not.mpr hn))
              (altNormalWeight_nonneg h hθ'0 n)
          simp [hw0]
  have hne_top : (∑' n : ℕ, ENNReal.ofReal (altNormalWeight p q θ' n)) ≠ ⊤ :=
    hlint ▸ ENNReal.one_ne_top
  have hsum_nn : Summable fun n : ℕ ↦ (Real.toNNReal (altNormalWeight p q θ' n) : ℝ) := by
    rw [NNReal.summable_coe, ← ENNReal.tsum_coe_ne_top_iff_summable]
    simpa only [ENNReal.ofReal] using hne_top
  have hsum_w : Summable (altNormalWeight p q θ') :=
    hsum_nn.congr fun n ↦ Real.coe_toNNReal _ (altNormalWeight_nonneg h hθ'0 n)
  have h1 := hlint.symm
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ altNormalWeight_nonneg h hθ'0 n) hsum_w] at h1
  have htoReal := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ altNormalWeight_nonneg h hθ'0 n),
    ENNReal.toReal_one] at htoReal
  exact htoReal ▸ hsum_w.hasSum

/-- For every $\theta \in (0, t_0)$, `altNormalIndexMeasure p q θ` is a probability measure on
$\mathbb{N}$. -/
theorem isProbabilityMeasure_altNormalIndexMeasure {p q : ℕ → ℝ} {t₀ : ℝ≥0∞}
    (h : IsAltNormalPair p q t₀) {θ : ℝ} (hθ0 : 0 < θ) (hθt₀ : ENNReal.ofReal θ < t₀) :
    IsProbabilityMeasure (altNormalIndexMeasure p q θ) :=
  isProbabilityMeasure_of_hasSum_pmf (fun n ↦ altNormalWeight_nonneg h hθ0 n)
    (hasSum_altNormalWeight h hθ0 hθt₀)

/-- Real singleton mass of `altNormalIndexMeasure p q θ` at $n$ equals `altNormalWeight p q θ n`
for $\theta \in (0, t_0)$. -/
theorem altNormalIndexMeasure_real_singleton {p q : ℕ → ℝ} {t₀ : ℝ≥0∞}
    (h : IsAltNormalPair p q t₀) {θ : ℝ} (hθ0 : 0 < θ) (n : ℕ) :
    (altNormalIndexMeasure p q θ).real {n} = altNormalWeight p q θ n :=
  measureReal_singleton_sum_dirac (fun k ↦ altNormalWeight_nonneg h hθ0 k) n

/-! ### 5. Mixture representation in the normal case and the classical specialization -/

private lemma hasLaw_sq_add_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (δ : ℝ) (hX : HasLaw X (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ (X ω + δ) ^ 2) (noncentralChiSquaredMeasure 1 (‖δ‖₊ ^ 2)) P := by
  have h1 : (gaussianReal 0 1).map (fun x ↦ δ + 1 * x) = gaussianReal δ 1 := by
    simpa using gaussianReal_map_const_add_const_mul 0 1 δ 1
  have hshift : HasLaw (fun ω ↦ X ω + δ) (gaussianReal δ 1) P :=
    ((HasLaw.mk (by fun_prop) h1).fun_comp hX).congr (ae_of_all _ fun ω ↦ by ring)
  exact (HasLaw.mk (by fun_prop) (gaussianReal_map_sq_noncentral δ)).fun_comp hshift

/-- Measure-level alternative mixture representation of $\chi^2_1(\delta^2)$
(`\label{thm:altnormal}`): for any admissible pair $(p, q, t_0)$ and $\delta \neq 0$,
`noncentralChiSquaredMeasure 1 (‖δ‖₊ ^ 2)` equals the mixture of `altNormalMeasure p q`
over `altNormalIndexMeasure p q (altNormalTheta p q t₀ δ)`. -/
theorem noncentralChiSquaredMeasure_one_eq_bind_altNormal {p q : ℕ → ℝ} {t₀ : ℝ≥0∞}
    (h : IsAltNormalPair p q t₀) {δ : ℝ} (hδ : δ ≠ 0) :
    noncentralChiSquaredMeasure 1 (‖δ‖₊ ^ 2) =
      (altNormalIndexMeasure p q (altNormalTheta p q t₀ δ)).bind (altNormalMeasure p q) := by
  obtain ⟨hθ0, hθt₀, _⟩ := altNormalTheta_spec h hδ
  let _ := isProbabilityMeasure_altNormalIndexMeasure h hθ0 hθt₀
  have hmeas_f : Measurable
      (Function.uncurry fun (n : ℕ) (x : ℝ) ↦ ENNReal.ofReal (altNormalDensityReal p q n x)) :=
    measurable_from_prod_countable_right fun n ↦
      (measurable_altNormalDensityReal p q n).ennreal_ofReal
  rw [noncentralChiSquaredMeasure_eq_withDensity zero_lt_one]
  refine (withDensity_congr_ae ?_).trans
    (Measure.bind_withDensity
      (altNormalIndexMeasure p q (altNormalTheta p q t₀ δ)) volume hmeas_f).symm
  filter_upwards [noncentralChiSquaredPDF_ae_eq_tsum_altNormal h hδ] with x hx
  rw [hx, altNormalIndexMeasure_def, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

private lemma hasLaw_eval_of_indepFun {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {ρ : Measure ℕ} {K : ℕ → Measure α} {S : Set ℕ}
    {N : Ω → ℕ} {Y : ℕ → Ω → α} (hN : HasLaw N ρ P) (hsupp : ∀ n, n ∉ S → ρ {n} = 0)
    (hY_meas : ∀ n, AEMeasurable (Y n) P) (hY : ∀ n ∈ S, HasLaw (Y n) (K n) P)
    (hindep : IndepFun N (fun ω n ↦ Y n ω) P) :
    HasLaw (fun ω ↦ Y (N ω) ω) (ρ.bind K) P := by
  have hseq_meas : AEMeasurable (fun ω n ↦ Y n ω) P := aemeasurable_pi_iff.2 hY_meas
  have heval_meas : Measurable fun z : ℕ × (ℕ → α) ↦ z.2 z.1 :=
    measurable_from_prod_countable_right fun n ↦ measurable_pi_apply n
  have hcomp := (hasLaw_map (P := ρ.prod (P.map fun ω n ↦ Y n ω)) heval_meas.aemeasurable).fun_comp
    (hindep.hasLaw_prod hN (hasLaw_map hseq_meas))
  refine ⟨hcomp.aemeasurable, hcomp.map_eq.trans ?_⟩
  let _ : IsProbabilityMeasure ρ := hN.isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure (P.map fun ω n ↦ Y n ω) :=
    (hasLaw_map hseq_meas).isProbabilityMeasure_iff.mp inferInstance
  rw [Measure.prod_eq_of_sfinite, Measure.map_bind Measurable.map_prodMk_left.aemeasurable
    heval_meas.aemeasurable]
  refine Measure.bind_congr_right (ae_iff_of_countable.mpr fun n hn0 ↦ ?_)
  have hnS : n ∈ S := by by_contra hn_not; exact hn0 (hsupp n hn_not)
  dsimp only
  rw [Measure.map_map heval_meas measurable_prodMk_left]
  change Measure.map (fun f : ℕ → α ↦ f n) (P.map fun ω n ↦ Y n ω) = K n
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply n).aemeasurable hseq_meas]
  exact (hY n hnS).map_eq

/-- Random-variable alternative mixture representation in the normal case
(`\label{thm:altnormal}`, `\label{eq:repraltnormal}`): if $X \sim \mathcal{N}(0, 1)$,
$\delta \neq 0$, $(p, q, t_0)$ is an admissible pair with $\theta = u^{-1}(|\delta|)$, each $Y_n$
($n \in B$) has density $h_n$, and $N$ has probability mass function $w_\theta$ independently of
the $Y$-sequence, then $(X + \delta)^2 =_{\mathcal{D}} Y_N$. -/
theorem identDistrib_sq_add_altNormal
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {p q : ℕ → ℝ} {t₀ : ℝ≥0∞} (h : IsAltNormalPair p q t₀) {δ : ℝ} (hδ : δ ≠ 0)
    {X : Ω → ℝ} {Y : ℕ → Ω' → ℝ} {N : Ω' → ℕ}
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY_meas : ∀ n, AEMeasurable (Y n) P')
    (hY : ∀ n ∈ altNormalSupport p q, HasLaw (Y n) (altNormalMeasure p q n) P')
    (hN : HasLaw N (altNormalIndexMeasure p q (altNormalTheta p q t₀ δ)) P')
    (hindep : IndepFun N (fun ω' n ↦ Y n ω') P') :
    IdentDistrib (fun ω ↦ (X ω + δ) ^ 2) (fun ω' ↦ Y (N ω') ω') P P' := by
  set θ := altNormalTheta p q t₀ δ
  obtain ⟨hθ0, hθt₀, _⟩ := altNormalTheta_spec h hδ
  have hsupp : ∀ n, n ∉ altNormalSupport p q → altNormalIndexMeasure p q θ {n} = 0 := fun n hn ↦ by
    have hw0 : altNormalWeight p q θ n = 0 :=
      le_antisymm (not_lt.mp ((altNormalWeight_pos_iff h hθ0 hθt₀ n).not.mpr hn))
        (altNormalWeight_nonneg h hθ0 n)
    rw [altNormalIndexMeasure_def, Measure.sum_apply _ (measurableSet_singleton n),
      tsum_eq_single n]
    · simp [hw0]
    · intro k hk; simp [hk]
  have hYN := hasLaw_eval_of_indepFun hN hsupp hY_meas hY hindep
  rw [← noncentralChiSquaredMeasure_one_eq_bind_altNormal h hδ] at hYN
  exact (hasLaw_sq_add_stdGaussian δ hX).identDistrib hYN

/-- Classical Poisson-mixture series representation of $\chi^2_1(\delta^2)$ (`\label{eq:chimix}`):
$\chi^2_1(\delta^2) = e^{-\delta^2/2} \sum_{n=0}^\infty \frac{\delta^{2n}}{2^n n!}
\chi^2_{2n+1}$. -/
theorem noncentralChiSquaredMeasure_one_eq_sum_classical (δ : ℝ) :
    noncentralChiSquaredMeasure 1 (‖δ‖₊ ^ 2) = Measure.sum fun n : ℕ ↦
      ENNReal.ofReal (Real.exp (-δ ^ 2 / 2) * (δ ^ (2 * n) / (2 ^ n * (Nat.factorial n : ℝ)))) •
        chiSquaredMeasure (2 * n + 1) := by
  rw [noncentralChiSquaredMeasure_eq_sum zero_le_one]
  congr 1; funext n
  have hl_coe : ((‖δ‖₊ ^ 2 / 2 : ℝ≥0) : ℝ) = δ ^ 2 / 2 := by
    simp [NNReal.coe_div, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs]
  rw [poissonMeasure_singleton, hl_coe, show (1 : ℝ) + 2 * (n : ℝ) = 2 * (n : ℝ) + 1 by ring]
  congr 2
  rw [pow_mul δ 2 n, div_pow, neg_div]
  ring

/-- Classical normal-Poisson-exponential representation (`\label{eq:nzchiqua0}`): if
$X \sim \mathcal{N}(0, 1)$, $N \sim \mathrm{Poisson}(\delta^2 / 2)$, and $E_0, E_1, \dots$ are
i.i.d. $\mathrm{Exp}(1)$ random variables such that $X, N, (E_j)_{j \ge 0}$ are mutually
independent, then $(X + \delta)^2 =_{\mathcal{D}} X^2 + 2 \sum_{j=0}^{N-1} E_j$. -/
theorem identDistrib_sq_add_classical
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    (δ : ℝ) {X : Ω → ℝ} {X' : Ω' → ℝ} {N : Ω' → ℕ} {E : ℕ → Ω' → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hX' : HasLaw X' (gaussianReal 0 1) P')
    (hN : HasLaw N (poissonMeasure (‖δ‖₊ ^ 2 / 2)) P')
    (hE : ∀ j, HasLaw (E j) (expMeasure 1) P')
    (hE_indep : iIndepFun E P')
    (hNE : IndepFun N (fun ω' j ↦ E j ω') P')
    (hX'_indep : IndepFun X' (fun ω' ↦ (N ω', fun j ↦ E j ω')) P') :
    IdentDistrib (fun ω ↦ (X ω + δ) ^ 2)
      (fun ω' ↦ X' ω' ^ 2 + 2 * ∑ j ∈ Finset.range (N ω'), E j ω') P P' := by
  have h2E_law : ∀ j, HasLaw (fun ω' ↦ 2 * E j ω') (chiSquaredMeasure 2) P' := fun j ↦ by
    have hmap : (expMeasure 1).map (2 * ·) = chiSquaredMeasure 2 := by
      rw [expMeasure_map_const_mul two_pos, chiSquaredMeasure_two]
    exact (HasLaw.mk (by fun_prop) hmap).fun_comp (hE j)
  have hsum_law' : HasLaw (fun ω' ↦ 2 * ∑ j ∈ Finset.range (N ω'), E j ω')
      ((poissonMeasure (‖δ‖₊ ^ 2 / 2)).bind (chiSquaredMeasure 2).convolutionPower) P' :=
    ((hE_indep.comp (fun _ x ↦ 2 * x) fun _ ↦ by fun_prop).hasLaw_sum_range_bind h2E_law hN
      (hNE.comp measurable_id (measurable_pi_iff.2 fun j ↦
        (measurable_const_mul 2).comp (measurable_pi_apply j)))).congr
      (ae_of_all _ fun _ ↦ Finset.mul_sum _ _ _)
  have hX'2_law : HasLaw (fun ω' ↦ X' ω' ^ 2) (chiSquaredMeasure 1) P' :=
    (HasLaw.mk (by fun_prop) gaussianReal_map_sq).fun_comp hX'
  have hsum_meas : Measurable fun z : ℕ × (ℕ → ℝ) ↦ 2 * ∑ j ∈ Finset.range z.1, z.2 j :=
    (measurable_const_mul 2).comp <| measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun j _ ↦ measurable_pi_apply j
  have hsq_meas : Measurable fun x : ℝ ↦ x ^ 2 := by fun_prop
  have h_indep_add : IndepFun (fun ω' ↦ X' ω' ^ 2)
      (fun ω' ↦ 2 * ∑ j ∈ Finset.range (N ω'), E j ω') P' := by
    simpa only [Function.comp_def] using IndepFun.comp hX'_indep hsq_meas hsum_meas
  let _ := isProbabilityMeasure_chiSquaredMeasure (k := 1) zero_le_one
  let _ := isProbabilityMeasure_chiSquaredMeasure (k := 2) zero_le_two
  let _ : IsProbabilityMeasure
      ((poissonMeasure (‖δ‖₊ ^ 2 / 2)).bind (chiSquaredMeasure 2).convolutionPower) :=
    isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun _ ↦ inferInstance)
  have hRHS_conv := h_indep_add.hasLaw_add hX'2_law hsum_law'
  have hconv_pow : ∀ n : ℕ,
      (chiSquaredMeasure 2).convolutionPower n = chiSquaredMeasure (2 * n) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
        rw [Measure.convolutionPower_succ, ih,
          chiSquaredMeasure_conv_chiSquaredMeasure (by positivity) zero_le_two]
        push_cast; ring_nf
  have hmeas_eq :
      chiSquaredMeasure 1 ∗
          (poissonMeasure (‖δ‖₊ ^ 2 / 2)).bind (chiSquaredMeasure 2).convolutionPower =
        noncentralChiSquaredMeasure 1 (‖δ‖₊ ^ 2) := by
    have hbind_sum :
        (poissonMeasure (‖δ‖₊ ^ 2 / 2)).bind (chiSquaredMeasure 2).convolutionPower =
          Measure.sum fun n : ℕ ↦
            poissonMeasure (‖δ‖₊ ^ 2 / 2) {n} • chiSquaredMeasure (2 * n) := by
      ext s hs
      rw [Measure.bind_apply hs Measurable.of_discrete.aemeasurable, lintegral_countable',
        Measure.sum_apply _ hs]
      exact tsum_congr fun n ↦ by rw [hconv_pow n, _root_.smul_apply, smul_eq_mul, mul_comm]
    have _ : ∀ n : ℕ, SFinite (poissonMeasure (‖δ‖₊ ^ 2 / 2) {n} •
        chiSquaredMeasure (2 * n)) := fun n ↦ by
      let _ := isProbabilityMeasure_chiSquaredMeasure (k := 2 * (n : ℝ)) (by positivity)
      infer_instance
    rw [hbind_sum, Measure.conv_sum, noncentralChiSquaredMeasure_eq_sum zero_le_one]
    congr 1; funext n
    let _ := isProbabilityMeasure_chiSquaredMeasure (k := 2 * (n : ℝ)) (by positivity)
    have hsmul : chiSquaredMeasure 1 ∗
        (poissonMeasure (‖δ‖₊ ^ 2 / 2) {n} • chiSquaredMeasure (2 * n)) =
        poissonMeasure (‖δ‖₊ ^ 2 / 2) {n} •
          (chiSquaredMeasure 1 ∗ chiSquaredMeasure (2 * n)) := by
      rw [Measure.conv, Measure.prod_smul_right, Measure.map_smul, ← Measure.conv]
      exact measurable_add.aemeasurable
    rw [hsmul, chiSquaredMeasure_conv_chiSquaredMeasure zero_le_one (by positivity)]
  rw [hmeas_eq] at hRHS_conv
  exact (hasLaw_sq_add_stdGaussian δ hX).identDistrib hRHS_conv

/-! ### 6. Generating function and compound-Poisson decomposition of $N$ (Remark 4) -/

/-- Explicit probability-generating function of the random mixture index $N$
(`\label{rem:altnormal}`, `arXiv:2206.10236v1` lines 336–337): for $\theta \in (0, t_0)$ and
$0 \le t \le 1$,
$G_N(t) = \frac{v(\theta t)}{v(\theta)}
\exp\left(\frac{1}{2} u(\theta)^2 \left[\frac{u(\theta t)^2}{u(\theta)^2} - 1\right]\right)$. -/
theorem pgf_altNormalIndexMeasure {p q : ℕ → ℝ} {t₀ : ℝ≥0∞} (h : IsAltNormalPair p q t₀)
    {θ t : ℝ} (hθ0 : 0 < θ) (hθt₀ : ENNReal.ofReal θ < t₀) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pgf id (altNormalIndexMeasure p q θ) t =
      (powerSeriesFun q (θ * t) / powerSeriesFun q θ) *
        Real.exp ((powerSeriesFun p θ) ^ 2 / 2 *
          ((powerSeriesFun p (θ * t) / powerSeriesFun p θ) ^ 2 - 1)) := by
  let _ := isProbabilityMeasure_altNormalIndexMeasure h hθ0 hθt₀
  rw [pgf_eq_tsum _ (abs_le.mpr ⟨by linarith, ht1⟩)]
  simp_rw [altNormalIndexMeasure_real_singleton h hθ0]
  have hu_ne : powerSeriesFun p θ ≠ 0 := (h.powerSeriesFun_p_pos hθ0 hθt₀).ne'
  have hv_ne : powerSeriesFun q θ ≠ 0 := (h.powerSeriesFun_q_pos hθ0 hθt₀).ne'
  rcases ht0.eq_or_lt with rfl | ht_pos
  · rw [tsum_eq_single 0]
    · have hb0 : altNormalCoeff p q 0 = q 0 := by simp [altNormalCoeff_def]
      rw [pow_zero, mul_one, mul_zero, h.powerSeriesFun_p_zero, powerSeriesFun_zero,
        altNormalWeight_def, hb0, pow_zero, mul_one, zero_div, zero_pow two_ne_zero, zero_sub,
        mul_neg, mul_one, neg_div]
      ring
    · intro n hn; simp [hn]
  · have hθt_pos : 0 < θ * t := mul_pos hθ0 ht_pos
    have hθt_lt : ENNReal.ofReal (θ * t) < t₀ :=
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hθ0.le ht1)).trans_lt hθt₀
    have hw_θt := (hasSum_altNormalWeight h hθt_pos hθt_lt).tsum_eq
    have hv_θt_ne : powerSeriesFun q (θ * t) ≠ 0 := (h.powerSeriesFun_q_pos hθt_pos hθt_lt).ne'
    have hrelate : ∀ n, altNormalWeight p q θ n * t ^ n =
        ((powerSeriesFun q (θ * t) / powerSeriesFun q θ) *
          Real.exp ((powerSeriesFun p (θ * t)) ^ 2 / 2 - (powerSeriesFun p θ) ^ 2 / 2)) *
        altNormalWeight p q (θ * t) n := fun n ↦ by
      rw [altNormalWeight_def, altNormalWeight_def, mul_pow, Real.exp_sub,
        show Real.exp (-(powerSeriesFun p (θ * t)) ^ 2 / 2) =
          (Real.exp ((powerSeriesFun p (θ * t)) ^ 2 / 2))⁻¹ by rw [neg_div, Real.exp_neg],
        show Real.exp (-(powerSeriesFun p θ) ^ 2 / 2) =
          (Real.exp ((powerSeriesFun p θ) ^ 2 / 2))⁻¹ by rw [neg_div, Real.exp_neg]]
      have hexp_ne : Real.exp ((powerSeriesFun p (θ * t)) ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hv_ne, hv_θt_ne, hexp_ne]
    simp_rw [hrelate, tsum_mul_left, hw_θt, mul_one]
    congr 2; field_simp [hu_ne]

private lemma pgf_compoundPoissonMeasure_nat (r : ℝ≥0) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : |t| ≤ 1) :
    pgf id (compoundPoissonMeasure r μ) t = Real.exp ((r : ℝ) * (pgf id μ t - 1)) := by
  have hpow : ∀ n : ℕ, pgf id (μ.convolutionPower n) t = (pgf id μ t) ^ n := fun n ↦ by
    induction n with
    | zero => rw [Measure.convolutionPower_zero, pgf_def]; simp
    | succ k ih =>
        rw [Measure.convolutionPower_succ, Measure.pgf_conv_of_abs_le_one _ _ ht, ih, pow_succ]
  have hint : Integrable (fun k : ℕ ↦ t ^ id k) (compoundPoissonMeasure r μ) :=
    integrable_pow_of_abs_le_one aemeasurable_id ht
  rw [compoundPoissonMeasure_def] at hint
  rw [pgf_def, compoundPoissonMeasure_def,
    Measure.integral_bind Measurable.of_discrete.aemeasurable hint]
  simp_rw [← pgf_def, hpow]
  simpa only [pgf_def, id_eq] using pgf_poissonMeasure r (pgf id μ t)

/-- Corrected compound-Poisson decomposition of the random index $N$ (`\label{rem:altnormal}`,
repairing the off-by-one lower index in `\eqref{eq:repraltnormalN}`): if $\delta \neq 0$,
$\theta = u^{-1}(|\delta|)$, $K$ has law `tiltedMeasure q θ`, $M \sim \mathrm{Poisson}(\delta^2/2)$,
and $L_{j,1}, L_{j,2}$ have law `tiltedMeasure p θ`, with $K, M$ and all $L_{j,1}, L_{j,2}$
independent, then $N =_{\mathcal{D}} K + \sum_{j \in \mathrm{range}(M)} (L_{j,1} + L_{j,2})$. -/
theorem identDistrib_altNormalIndex_add_compoundPoisson
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {p q : ℕ → ℝ} {t₀ : ℝ≥0∞} (h : IsAltNormalPair p q t₀) {δ : ℝ} (hδ : δ ≠ 0)
    {N : Ω → ℕ} {K M : Ω' → ℕ} {L₁ L₂ : ℕ → Ω' → ℕ}
    (hN : HasLaw N (altNormalIndexMeasure p q (altNormalTheta p q t₀ δ)) P)
    (hK : HasLaw K (tiltedMeasure q (altNormalTheta p q t₀ δ)) P')
    (hM : HasLaw M (poissonMeasure (‖δ‖₊ ^ 2 / 2)) P')
    (hL₁ : ∀ j, HasLaw (L₁ j) (tiltedMeasure p (altNormalTheta p q t₀ δ)) P')
    (hL₂ : ∀ j, HasLaw (L₂ j) (tiltedMeasure p (altNormalTheta p q t₀ δ)) P')
    (hL_pair_indep : ∀ j, IndepFun (L₁ j) (L₂ j) P')
    (hL_seq_indep : iIndepFun (fun j ω' ↦ L₁ j ω' + L₂ j ω') P')
    (hML : IndepFun M (fun ω' j ↦ L₁ j ω' + L₂ j ω') P')
    (hK_indep : IndepFun K (fun ω' ↦ ∑ j ∈ Finset.range (M ω'), (L₁ j ω' + L₂ j ω')) P') :
    IdentDistrib N (fun ω' ↦ K ω' + ∑ j ∈ Finset.range (M ω'), (L₁ j ω' + L₂ j ω')) P P' := by
  set θ := altNormalTheta p q t₀ δ
  obtain ⟨hθ0, hθt₀, huθ⟩ := altNormalTheta_spec h hδ
  let _ := isProbabilityMeasure_altNormalIndexMeasure h hθ0 hθt₀
  let _ := isProbabilityMeasure_tiltedMeasure_p h hθ0 hθt₀
  let _ := isProbabilityMeasure_tiltedMeasure_q h hθ0 hθt₀
  have hcp_law := hL_seq_indep.hasLaw_sum_range_compoundPoissonMeasure
    (fun j ↦ (hL_pair_indep j).hasLaw_add (hL₁ j) (hL₂ j)) hM hML
  have hrhs_law := hK_indep.hasLaw_add hK hcp_law
  suffices hmeas_eq : altNormalIndexMeasure p q θ = tiltedMeasure q θ ∗
      compoundPoissonMeasure (‖δ‖₊ ^ 2 / 2) (tiltedMeasure p θ ∗ tiltedMeasure p θ) by
    rw [← hmeas_eq] at hrhs_law; exact hN.identDistrib hrhs_law
  apply measure_eq_of_pgf_eqOn
  apply (analyticOnNhd_pgf _).eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_pgf _)
    isPreconnected_Ioo (z₀ := (1 / 2 : ℝ)) (by norm_num)
  apply Filter.Eventually.frequently
  filter_upwards [nhdsWithin_le_nhds
    (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))] with t ht
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
  rw [pgf_altNormalIndexMeasure h hθ0 hθt₀ ht.1.le ht.2.le,
    Measure.pgf_conv_of_abs_le_one _ _ ht_abs,
    pgf_tiltedMeasure_q h hθ0 hθt₀ ht.1.le ht.2.le,
    pgf_compoundPoissonMeasure_nat _ _ ht_abs,
    Measure.pgf_conv_of_abs_le_one _ _ ht_abs,
    pgf_tiltedMeasure_p h hθ0 hθt₀ ht.1.le ht.2.le]
  have hl_coe : ((‖δ‖₊ ^ 2 / 2 : ℝ≥0) : ℝ) = (powerSeriesFun p θ) ^ 2 / 2 := by
    rw [huθ]; simp [NNReal.coe_div, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs]
  rw [hl_coe, ← sq]

/-- Admissibility of the classical Example 5(a) pair $p = \mathbf{1}_{\{1\}}$ ($u(t) = t$),
$q = \mathbf{1}_{\{0\}}$ ($v(t) = 1$), $t_0 = \infty$. -/
theorem isAltNormalPair_single_one_single_zero :
    IsAltNormalPair (fun n ↦ if n = 1 then 1 else 0) (fun n ↦ if n = 0 then 1 else 0) ⊤ where
  t₀_pos := ENNReal.zero_lt_top
  p_nonneg _ := by split_ifs <;> norm_num
  q_nonneg _ := by split_ifs <;> norm_num
  p_zero := by simp
  exists_q_pos := ⟨0, by simp⟩
  summable_p _ _ _ := summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
    rw [Finset.mem_singleton] at hn; simp [hn]
  summable_q _ _ _ := summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    rw [Finset.mem_singleton] at hn; simp [hn]
  unbounded_p M := by
    refine ⟨max M 0 + 1, by positivity, ENNReal.ofReal_lt_top, ?_⟩
    rw [powerSeriesFun_def, tsum_eq_single 1]
    · simp only [↓reduceIte, pow_one, one_mul]; linarith [le_max_left M 0]
    · intro n hn; simp [hn]

/-- Explicit counterexample to the literal $j = 0, \dots, M$ summation in Remark 4,
`\eqref{eq:repraltnormalN}` (`arXiv:2206.10236v1`, line 341): in the classical Example 5(a) pair
$p = \mathbf{1}_{\{1\}}$, $q = \mathbf{1}_{\{0\}}$, $t_0 = \infty$, for every $\delta \neq 0$,
$N$ has positive mass $e^{-\delta^2/2}$ at $0$ whereas
$K + \sum_{j=0}^M (L_{j,1} + L_{j,2}) \ge 2$ almost surely assigns mass $0$ to $\{0\}$. -/
theorem not_identDistrib_altNormalIndex_sum_from_zero
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {δ : ℝ} (hδ : δ ≠ 0) {N : Ω → ℕ} {K M : Ω' → ℕ} {L₁ L₂ : ℕ → Ω' → ℕ}
    (hN : HasLaw N
      (altNormalIndexMeasure (fun n ↦ if n = 1 then 1 else 0) (fun n ↦ if n = 0 then 1 else 0)
        (altNormalTheta (fun n ↦ if n = 1 then 1 else 0) (fun n ↦ if n = 0 then 1 else 0) ⊤ δ)) P)
    (hK : HasLaw K
      (tiltedMeasure (fun n ↦ if n = 0 then 1 else 0)
        (altNormalTheta (fun n ↦ if n = 1 then 1 else 0) (fun n ↦ if n = 0 then 1 else 0) ⊤ δ)) P')
    (hM : HasLaw M (poissonMeasure (‖δ‖₊ ^ 2 / 2)) P')
    (hL₁ : ∀ j, HasLaw (L₁ j)
      (tiltedMeasure (fun n ↦ if n = 1 then 1 else 0)
        (altNormalTheta (fun n ↦ if n = 1 then 1 else 0) (fun n ↦ if n = 0 then 1 else 0) ⊤ δ)) P')
    (hL₂ : ∀ j, HasLaw (L₂ j)
      (tiltedMeasure (fun n ↦ if n = 1 then 1 else 0)
        (altNormalTheta (fun n ↦ if n = 1 then 1 else 0) (fun n ↦ if n = 0 then 1 else 0) ⊤ δ))
      P') :
    ¬ IdentDistrib N (fun ω' ↦ K ω' + ∑ j ∈ Finset.range (M ω' + 1), (L₁ j ω' + L₂ j ω')) P P' := by
  intro hident
  set p : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
  set q : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  set θ : ℝ := altNormalTheta p q ⊤ δ
  obtain ⟨hθ0, _, huθ⟩ := altNormalTheta_spec isAltNormalPair_single_one_single_zero hδ
  have _ := hK.aemeasurable
  have _ := hM.aemeasurable
  have hu_eq : powerSeriesFun p θ = θ := by
    rw [powerSeriesFun_def, tsum_eq_single 1] <;> simp +contextual [p]
  have htilted_p : tiltedMeasure p θ = Measure.dirac 1 := by
    rw [tiltedMeasure_def]
    refine Measure.ext_of_singleton fun n ↦ ?_
    rw [Measure.sum_apply _ (measurableSet_singleton n), tsum_eq_single n]
    · by_cases hn : n = 1
      · subst hn
        have hpmf1 : tiltedPMF p θ 1 = 1 := by
          rw [tiltedPMF_def, hu_eq, show p 1 = 1 by simp [p], pow_one, one_mul,
            inv_mul_cancel₀ hθ0.ne']
        simp [hpmf1]
      · simp [tiltedPMF_def, p, hn]
    · intro k hk; simp [hk]
  have hL₁_zero : ∀ᵐ ω' ∂P', L₁ 0 ω' = 1 := (htilted_p ▸ hL₁ 0).ae_eq_of_dirac
  have hL₂_zero : ∀ᵐ ω' ∂P', L₂ 0 ω' = 1 := (htilted_p ▸ hL₂ 0).ae_eq_of_dirac
  have hrhs_zero :
      P' ((fun ω' ↦ K ω' + ∑ j ∈ Finset.range (M ω' + 1), (L₁ j ω' + L₂ j ω')) ⁻¹' {0}) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hL₁_zero, hL₂_zero] with ω' h1 h2 hmem
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hmem
    have hle : L₁ 0 ω' + L₂ 0 ω' ≤ ∑ j ∈ Finset.range (M ω' + 1), (L₁ j ω' + L₂ j ω') :=
      Finset.single_le_sum (f := fun j ↦ L₁ j ω' + L₂ j ω') (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.succ_pos (M ω')))
    omega
  have hv_eq : powerSeriesFun q θ = 1 := by
    rw [powerSeriesFun_def, tsum_eq_single 0] <;> simp +contextual [q]
  have hw0_pos : 0 < altNormalWeight p q θ 0 := by
    rw [altNormalWeight_def, hv_eq, show altNormalCoeff p q 0 = 1 by simp [altNormalCoeff_def, q],
      huθ, sq_abs]
    positivity
  have hlhs_pos : 0 < P (N ⁻¹' {0}) := by
    have hmeas_eq : P (N ⁻¹' {0}) = altNormalIndexMeasure p q θ {0} :=
      hN.measure_eq (measurableSet_singleton 0)
    rw [hmeas_eq, altNormalIndexMeasure_def, Measure.sum_apply _ (measurableSet_singleton 0),
      tsum_eq_single 0]
    · simpa using hw0_pos
    · intro k hk; simp [hk]
  have heq := hident.measure_mem_eq (measurableSet_singleton 0)
  rw [hrhs_zero] at heq
  exact hlhs_pos.ne' heq

end Papers.arxiv_2206_10236
