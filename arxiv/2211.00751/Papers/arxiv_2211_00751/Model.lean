module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "Collective behavior
   under catastrophes", arXiv:2211.00751 (v1), https://arxiv.org/abs/2211.00751. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Catastrophe-driven site dynamics, canonical space, and scalar chain

This module formalizes the discrete-time interacting site model under global catastrophes and
the associated scalar Markov chain from Rinaldo B. Schinazi,
*Collective evolution under catastrophes* (`arXiv:2211.00751`, Sections 1 and 2.3).

## Main declarations

* `Papers.arxiv_2211_00751.phiTime` and `Papers.arxiv_2211_00751.phiLimit` — the finite-time
  and limiting distribution functions $\phi_t(u)$ and $\phi(u)$, their recurrence, geometric-series
  expansion, convergence $\phi_t(u) \to \phi(u)$, fixed-point identity, and stationary indicator
  covariance formula.
* `Papers.arxiv_2211_00751.catastropheStep`, `Papers.arxiv_2211_00751.catastropheTrajectory`,
  and `Papers.arxiv_2211_00751.canonicalMeasure` — the synchronous site dynamics on
  $\mathbb{N} \to \mathbb{R}$ driven by independent Bernoulli($p$) environment indicators and
  i.i.d. Uniform$(0, 1)$ site innovations (`TauCeti.Probability.uniformMeasure 0 1`), together with
  a canonical product probability space.
* `Papers.arxiv_2211_00751.thetaStep`, `Papers.arxiv_2211_00751.thetaProcess`, and
  `Papers.arxiv_2211_00751.siteIndicator` — the scalar Markov chain $\Theta_t(u)$ (equation (2))
  and the site threshold indicator $\mathbf{1}_{\{\eta(n) \le u\}}$.

## Source correspondence

* Section 1 (`main.tex`, lines 76–142): model update rules,
  $\phi_t(u)$, $\phi(u)$, and the stationary indicator covariance formula.
* Section 2.3 (`main.tex`, lines 293–305): scalar Markov chain
  $\Theta_t(u)$ (equation (2)).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2211_00751

/-! ### Analytic distribution functions $\phi_t$ and $\phi$ -/

/-- The finite-time distribution function
$\phi_t(u) = u(1 - p)\frac{1 - (up)^t}{1 - up} + u^{t+1}p^t$ on $(0, 1)$. -/
noncomputable def phiTime (p : ℝ) (t : ℕ) (u : ℝ) : ℝ :=
  u * (1 - p) * (1 - (u * p) ^ t) / (1 - u * p) + u ^ (t + 1) * p ^ t

/-- The limiting distribution function $\phi(u) = \frac{u(1 - p)}{1 - up}$ on $(0, 1)$. -/
noncomputable def phiLimit (p u : ℝ) : ℝ :=
  u * (1 - p) / (1 - u * p)

/-- Unfolding lemma for `phiTime`. -/
theorem phiTime_def (p : ℝ) (t : ℕ) (u : ℝ) :
    phiTime p t u = u * (1 - p) * (1 - (u * p) ^ t) / (1 - u * p) + u ^ (t + 1) * p ^ t := by
  rw [phiTime]

/-- Unfolding lemma for `phiLimit`. -/
theorem phiLimit_def (p u : ℝ) :
    phiLimit p u = u * (1 - p) / (1 - u * p) := by
  rw [phiLimit]

/-- At time $t = 0$, $\phi_0(u) = u$. -/
@[simp]
theorem phiTime_zero (p u : ℝ) : phiTime p 0 u = u := by
  simp [phiTime]

/-- One-step recurrence $\phi_{t+1}(u) = p u \phi_t(u) + (1 - p) u$ whenever $u p \ne 1$. -/
theorem phiTime_succ {p u : ℝ} (hup : u * p ≠ 1) (t : ℕ) :
    phiTime p (t + 1) u = p * u * phiTime p t u + (1 - p) * u := by
  have hden : 1 - u * p ≠ 0 := sub_ne_zero.mpr hup.symm
  simp only [phiTime, pow_succ, mul_pow]
  field_simp [hden]
  ring_nf

/-- Alternative rational form $\phi_t(u) = \frac{u(1 - p) + p^{t+1} u^{t+1}(1 - u)}{1 - up}$. -/
theorem phiTime_alt_eq {p u : ℝ} (hup : u * p ≠ 1) (t : ℕ) :
    phiTime p t u = (u * (1 - p) + p ^ (t + 1) * u ^ (t + 1) * (1 - u)) / (1 - u * p) := by
  have hden : 1 - u * p ≠ 0 := sub_ne_zero.mpr hup.symm
  simp only [phiTime, pow_succ]
  field_simp [hden]
  ring_nf

/-- Finite geometric-sum representation
$\phi_t(u) = \sum_{j=0}^{t-1} u^{j+1} (1 - p) p^j + u^{t+1} p^t$ whenever $u p \ne 1$. -/
theorem phiTime_eq_sum_range {p u : ℝ} (hup : u * p ≠ 1) (t : ℕ) :
    phiTime p t u =
      (∑ j ∈ Finset.range t, u ^ (j + 1) * (1 - p) * p ^ j) + u ^ (t + 1) * p ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [phiTime_succ hup t, ih, Finset.sum_range_succ']
    simp only [Nat.zero_add, pow_zero, mul_one]
    have hcongr : p * u * ∑ j ∈ Finset.range t, u ^ (j + 1) * (1 - p) * p ^ j =
        ∑ j ∈ Finset.range t, u ^ (j + 1 + 1) * (1 - p) * p ^ (j + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [mul_add, hcongr]
    ring

/-- Finite geometric-sum representation indexed over $\{1, \dots, t\}$:
$\phi_t(u) = \sum_{k=1}^t u^k (1 - p) p^{k-1} + u^{t+1} p^t$. -/
theorem phiTime_eq_sum {p u : ℝ} (hup : u * p ≠ 1) (t : ℕ) :
    phiTime p t u =
      (∑ k ∈ Finset.Icc 1 t, u ^ k * (1 - p) * p ^ (k - 1)) + u ^ (t + 1) * p ^ t := by
  rw [phiTime_eq_sum_range hup t]
  congr 1
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Finset.sum_range_succ, hsplit, Finset.sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]
    ring

/-- For $p \in [0, 1]$, $u \ge 0$, and $u p < 1$, $\phi_t(u) \ge 0$. -/
theorem phiTime_nonneg {p u : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hu0 : 0 ≤ u) (hup : u * p < 1)
    (t : ℕ) : 0 ≤ phiTime p t u := by
  rw [phiTime_eq_sum_range hup.ne t]
  refine add_nonneg (Finset.sum_nonneg fun j _ => ?_) (by positivity)
  have hp' : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

/-- For $p \in [0, 1]$ and $u \in [0, 1]$ with $u p < 1$, $\phi_t(u) \le 1$. -/
theorem phiTime_le_one {p u : ℝ} (hp0 : 0 ≤ p) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hup : u * p < 1) (t : ℕ) : phiTime p t u ≤ 1 := by
  induction t with
  | zero => simpa using hu1
  | succ t ih =>
    rw [phiTime_succ hup.ne t]
    have h1 : p * u * phiTime p t u ≤ p * u * 1 :=
      mul_le_mul_of_nonneg_left ih (mul_nonneg hp0 hu0)
    have h2 : p * u * 1 + (1 - p) * u ≤ 1 := by nlinarith
    linarith

/-- The limiting function $\phi(u)$ satisfies the fixed-point equation
$p u \phi(u) + (1 - p) u = \phi(u)$ whenever $u p \ne 1$. -/
theorem phiLimit_fixed_point {p u : ℝ} (hup : u * p ≠ 1) :
    p * u * phiLimit p u + (1 - p) * u = phiLimit p u := by
  have hden : 1 - u * p ≠ 0 := sub_ne_zero.mpr hup.symm
  simp only [phiLimit]
  rw [mul_div_assoc', div_add' _ _ _ hden, div_eq_div_iff hden hden]
  ring

/-- Exact difference between $\phi_t(u)$ and $\phi(u)$. -/
theorem phiTime_sub_phiLimit {p u : ℝ} (hup : u * p ≠ 1) (t : ℕ) :
    phiTime p t u - phiLimit p u = u ^ (t + 1) * p ^ (t + 1) * (1 - u) / (1 - u * p) := by
  have hden : 1 - u * p ≠ 0 := sub_ne_zero.mpr hup.symm
  simp only [phiTime, phiLimit, pow_succ, mul_pow]
  rw [add_sub_right_comm, div_sub_div_same, div_add' _ _ _ hden, div_eq_div_iff hden hden]
  ring

/-- Convergence $\lim_{t \to \infty} \phi_t(u) = \phi(u)$ for $p \in [0, 1)$ and $u \in [0, 1]$. -/
theorem tendsto_phiTime_atTop {p u : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Tendsto (fun t => phiTime p t u) atTop (nhds (phiLimit p u)) := by
  have hup_lt : u * p < 1 := by nlinarith
  have h0 : Tendsto (fun t : ℕ =>
      u ^ (t + 1) * p ^ (t + 1) * (1 - u) / (1 - u * p)) atTop (nhds 0) := by
    have hrew : (fun t : ℕ => u ^ (t + 1) * p ^ (t + 1) * (1 - u) / (1 - u * p)) =
        fun t : ℕ => (u * p * (1 - u) / (1 - u * p)) * (u * p) ^ t := by
      ext t
      rw [pow_succ', pow_succ', mul_pow]
      ring
    rw [hrew]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hu0 hp0) hup_lt).const_mul
      (u * p * (1 - u) / (1 - u * p))
  have hlim : Tendsto (fun t : ℕ =>
      (phiTime p t u - phiLimit p u) + phiLimit p u) atTop (nhds (0 + phiLimit p u)) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    simpa only [phiTime_sub_phiLimit hup_lt.ne] using h0
  simpa only [sub_add_cancel, zero_add] using hlim

/-- Geometric-series expansion $\phi(u) = \sum_{j=0}^\infty (1 - p) p^j u^{j+1}$
for $p \in [0, 1)$ and $u \in [0, 1]$. -/
theorem hasSum_phiLimit {p u : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    HasSum (fun j : ℕ => (1 - p) * p ^ j * u ^ (j + 1)) (phiLimit p u) := by
  have hup_lt : u * p < 1 := by nlinarith
  have hden : 1 - u * p ≠ 0 := sub_ne_zero.mpr hup_lt.ne'
  have hrew : (fun j : ℕ => (1 - p) * p ^ j * u ^ (j + 1)) =
      fun j : ℕ => (u * (1 - p)) * (u * p) ^ j := by
    ext j
    rw [pow_succ', mul_pow]
    ring
  rw [hrew]
  convert (hasSum_geometric_of_lt_one (mul_nonneg hu0 hp0) hup_lt).mul_left (u * (1 - p)) using 1
  simp only [phiLimit]
  ring

/-- For $p \in [0, 1)$ and $u \in [0, 1]$, $0 \le \phi(u) \le 1$. -/
theorem phiLimit_nonneg_and_le_one {p u : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ phiLimit p u ∧ phiLimit p u ≤ 1 := by
  have hup : u * p < 1 := by nlinarith
  have hden : 0 < 1 - u * p := sub_pos.mpr hup
  refine ⟨div_nonneg (mul_nonneg hu0 (sub_nonneg.mpr hp1.le)) hden.le, ?_⟩
  rw [phiLimit, div_le_one hden]
  nlinarith

/-- Explicit algebraic formula for the stationary two-site indicator covariance
$\phi(u_1 u_2) - \phi(u_1)\phi(u_2) = (1 - p) p u_1 u_2
\frac{(1 - u_1)(1 - u_2)}{(1 - u_1 u_2 p)(1 - u_1 p)(1 - u_2 p)}$. -/
theorem stationary_indicator_cov_formula {p u₁ u₂ : ℝ} (h12 : u₁ * u₂ * p ≠ 1)
    (h1 : u₁ * p ≠ 1) (h2 : u₂ * p ≠ 1) :
    phiLimit p (u₁ * u₂) - phiLimit p u₁ * phiLimit p u₂ =
      (1 - p) * p * u₁ * u₂ * ((1 - u₁) * (1 - u₂)) /
        ((1 - u₁ * u₂ * p) * (1 - u₁ * p) * (1 - u₂ * p)) := by
  have hd12 : 1 - u₁ * u₂ * p ≠ 0 := sub_ne_zero.mpr h12.symm
  have hd1 : 1 - u₁ * p ≠ 0 := sub_ne_zero.mpr h1.symm
  have hd2 : 1 - u₂ * p ≠ 0 := sub_ne_zero.mpr h2.symm
  simp only [phiLimit]
  field_simp [hd12, hd1, hd2]
  ring

/-- Positivity of the stationary two-site indicator covariance for $p, u_1, u_2 \in (0, 1)$. -/
theorem stationary_indicator_cov_pos {p u₁ u₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hu₁0 : 0 < u₁) (hu₁1 : u₁ < 1) (hu₂0 : 0 < u₂) (hu₂1 : u₂ < 1) :
    0 < phiLimit p (u₁ * u₂) - phiLimit p u₁ * phiLimit p u₂ := by
  have h12 : u₁ * u₂ * p < 1 := by nlinarith [mul_lt_mul_of_pos_left hu₂1 hu₁0]
  have h1 : u₁ * p < 1 := by nlinarith
  have h2 : u₂ * p < 1 := by nlinarith
  rw [stationary_indicator_cov_formula h12.ne h1.ne h2.ne]
  have hnum : 0 < (1 - p) * p * u₁ * u₂ * ((1 - u₁) * (1 - u₂)) := by
    have : 0 < 1 - p := sub_pos.mpr hp1
    have : 0 < 1 - u₁ := sub_pos.mpr hu₁1
    have : 0 < 1 - u₂ := sub_pos.mpr hu₂1
    positivity
  have hden : 0 < (1 - u₁ * u₂ * p) * (1 - u₁ * p) * (1 - u₂ * p) := by
    have : 0 < 1 - u₁ * u₂ * p := sub_pos.mpr h12
    have : 0 < 1 - u₁ * p := sub_pos.mpr h1
    have : 0 < 1 - u₂ * p := sub_pos.mpr h2
    positivity
  exact div_pos hnum hden

/-! ### Canonical measures and synchronous site dynamics -/

/-- Cumulative mass of `TauCeti.Probability.uniformMeasure 0 1` on $(-\infty, u]$ for
$u \le 1$. -/
theorem uniformMeasure_zero_one_Iic {u : ℝ} (hu1 : u ≤ 1) :
    (TauCeti.Probability.uniformMeasure 0 1) (Set.Iic u) = ENNReal.ofReal u := by
  rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  have hinter : Set.Iic u ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 u := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hu1⟩⟩
  rw [hinter, Real.volume_Ioc, sub_zero]

/-- Real cumulative mass of `TauCeti.Probability.uniformMeasure 0 1` on $(-\infty, u]$ for
$u \in [0, 1]$. -/
theorem uniformMeasure_zero_one_real_Iic {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iic u) = u := by
  rw [measureReal_def, uniformMeasure_zero_one_Iic hu1, ENNReal.toReal_ofReal hu0]

/-- Almost every sample of `TauCeti.Probability.uniformMeasure 0 1` lies in $(0, 1)$. -/
theorem uniformMeasure_zero_one_ae_mem_Ioo :
    ∀ᵐ x ∂(TauCeti.Probability.uniformMeasure 0 1), x ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : (TauCeti.Probability.uniformMeasure 0 1) ({1} : Set ℝ) = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    exact mul_eq_zero_of_right _ (measure_mono_null Set.inter_subset_left Real.volume_singleton)
  have hne1 : ∀ᵐ x ∂(TauCeti.Probability.uniformMeasure 0 1), x ≠ 1 := by
    rw [ae_iff]
    simpa using h1
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure, hne1] with x hx hx1
  exact ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩

/-- The Bernoulli($p$) environment measure on `Bool`, where `true` denotes a normal step
(probability $p$) and `false` denotes a catastrophe (probability $1 - p$). -/
noncomputable def catastropheBernoulli (p : unitInterval) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false p

/-- Unfolding lemma for `catastropheBernoulli`. -/
theorem catastropheBernoulli_def (p : unitInterval) :
    catastropheBernoulli p = ProbabilityTheory.bernoulliMeasure true false p := by
  rw [catastropheBernoulli]

instance isProbabilityMeasure_catastropheBernoulli (p : unitInterval) :
    IsProbabilityMeasure (catastropheBernoulli p) := by
  unfold catastropheBernoulli
  infer_instance

/-- The infinite product measure of i.i.d. Bernoulli($p$) environment indicators. -/
noncomputable def bernoulliSeqMeasure (p : unitInterval) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ => catastropheBernoulli p

/-- Unfolding lemma for `bernoulliSeqMeasure`. -/
theorem bernoulliSeqMeasure_def (p : unitInterval) :
    bernoulliSeqMeasure p = Measure.infinitePi fun _ : ℕ => catastropheBernoulli p := by
  rw [bernoulliSeqMeasure]

instance isProbabilityMeasure_bernoulliSeqMeasure (p : unitInterval) :
    IsProbabilityMeasure (bernoulliSeqMeasure p) := by
  unfold bernoulliSeqMeasure
  infer_instance

/-- Mass of `{true}` under `catastropheBernoulli p`. -/
@[simp]
theorem catastropheBernoulli_singleton_true (p : unitInterval) :
    catastropheBernoulli p {true} = ENNReal.ofReal (p : ℝ) := by
  rw [catastropheBernoulli, bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true)
    rfl (by simp), ENNReal.coe_nnreal_eq]
  rfl

/-- Mass of `{false}` under `catastropheBernoulli p`. -/
@[simp]
theorem catastropheBernoulli_singleton_false (p : unitInterval) :
    catastropheBernoulli p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [catastropheBernoulli,
    bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl,
    ENNReal.coe_nnreal_eq]
  rfl

/-- One-step update of the site configuration: if `b = true` (normal time) each site takes
$\max(\eta(n), U(n))$, while if `b = false` (catastrophe) each site resets to $U(n)$. -/
@[expose] def catastropheStep (b : Bool) (η u : ℕ → ℝ) (n : ℕ) : ℝ :=
  if b then max (η n) (u n) else u n

/-- Unfolding lemma for `catastropheStep`. -/
theorem catastropheStep_def (b : Bool) (η u : ℕ → ℝ) (n : ℕ) :
    catastropheStep b η u n = if b then max (η n) (u n) else u n :=
  rfl

/-- At a normal step (`b = true`), `catastropheStep` takes the maximum. -/
@[simp]
theorem catastropheStep_true (η u : ℕ → ℝ) (n : ℕ) :
    catastropheStep true η u n = max (η n) (u n) :=
  rfl

/-- At a catastrophe (`b = false`), `catastropheStep` resets to the fresh uniform value. -/
@[simp]
theorem catastropheStep_false (η u : ℕ → ℝ) (n : ℕ) :
    catastropheStep false η u n = u n :=
  rfl

/-- Full trajectory $(\eta_t)_{t \ge 0}$ generated recursively from initial configuration `η₀`,
environment indicators `B`, and site innovations `U`. -/
@[expose] def catastropheTrajectory (η₀ : ℕ → ℝ) (B : ℕ → Bool) (U : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => η₀
  | t + 1 => catastropheStep (B t) (catastropheTrajectory η₀ B U t) (U t)

/-- At time $t = 0$, the trajectory equals `η₀`. -/
@[simp]
theorem catastropheTrajectory_zero (η₀ : ℕ → ℝ) (B : ℕ → Bool) (U : ℕ → ℕ → ℝ) :
    catastropheTrajectory η₀ B U 0 = η₀ :=
  rfl

/-- One-step unfolding of `catastropheTrajectory`. -/
@[simp]
theorem catastropheTrajectory_succ (η₀ : ℕ → ℝ) (B : ℕ → Bool) (U : ℕ → ℕ → ℝ) (t : ℕ) :
    catastropheTrajectory η₀ B U (t + 1) =
      catastropheStep (B t) (catastropheTrajectory η₀ B U t) (U t) :=
  rfl

/-- If initial values and all innovations up to time $t$ lie in $(0, 1)$,
then $\eta_t(n) \in (0, 1)$ for every site $n$. -/
theorem catastropheTrajectory_mem_Ioo {η₀ : ℕ → ℝ} {B : ℕ → Bool} {U : ℕ → ℕ → ℝ}
    (hη : ∀ n, η₀ n ∈ Set.Ioo (0 : ℝ) 1) (hU : ∀ s n, U s n ∈ Set.Ioo (0 : ℝ) 1)
    (t n : ℕ) : catastropheTrajectory η₀ B U t n ∈ Set.Ioo (0 : ℝ) 1 := by
  induction t with
  | zero => exact hη n
  | succ t ih =>
    simp only [catastropheTrajectory_succ, catastropheStep]
    split_ifs
    · exact ⟨lt_max_of_lt_left (ih).1, max_lt (ih).2 (hU t n).2⟩
    · exact hU t n

/-- Measurability of `catastropheTrajectory` in the driving tuple `(η₀, B, U)`. -/
theorem measurable_catastropheTrajectory (t : ℕ) :
    Measurable (fun ω : (ℕ → ℝ) × (ℕ → Bool) × (ℕ → ℕ → ℝ) =>
      catastropheTrajectory ω.1 ω.2.1 ω.2.2 t) := by
  induction t with
  | zero => exact measurable_fst
  | succ t ih =>
    refine measurable_pi_iff.mpr fun n => ?_
    have hB : Measurable fun ω : (ℕ → ℝ) × (ℕ → Bool) × (ℕ → ℕ → ℝ) => ω.2.1 t :=
      (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
    have hηn : Measurable fun ω : (ℕ → ℝ) × (ℕ → Bool) × (ℕ → ℕ → ℝ) =>
        catastropheTrajectory ω.1 ω.2.1 ω.2.2 t n :=
      (measurable_pi_apply n).comp ih
    have hUn : Measurable fun ω : (ℕ → ℝ) × (ℕ → Bool) × (ℕ → ℕ → ℝ) => ω.2.2 t n :=
      (measurable_pi_apply n).comp
        ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))
    simp only [catastropheTrajectory_succ, catastropheStep]
    exact Measurable.ite (hB (measurableSet_singleton true)) (hηn.max hUn) hUn

/-- The canonical sample space $(\mathbb{N} \to \mathbb{R}) \times (\mathbb{N} \to \mathrm{Bool})
\times (\mathbb{N} \to \mathbb{N} \to \mathbb{R})$ carrying $(\eta_0, B, U)$. -/
abbrev CanonicalSpace : Type :=
  (ℕ → ℝ) × (ℕ → Bool) × (ℕ → ℕ → ℝ)

/-- The canonical product probability measure on `CanonicalSpace` with initial law `μ₀`
and normal-step probability `p`. -/
noncomputable def canonicalMeasure (μ₀ : Measure (ℕ → ℝ)) (p : unitInterval) :
    Measure CanonicalSpace :=
  μ₀.prod ((bernoulliSeqMeasure p).prod
    (Measure.infinitePi fun _ : ℕ =>
      Measure.infinitePi fun _ : ℕ => TauCeti.Probability.uniformMeasure 0 1))

/-- Unfolding lemma for `canonicalMeasure`. -/
theorem canonicalMeasure_def (μ₀ : Measure (ℕ → ℝ)) (p : unitInterval) :
    canonicalMeasure μ₀ p = μ₀.prod ((bernoulliSeqMeasure p).prod
      (Measure.infinitePi fun _ : ℕ =>
        Measure.infinitePi fun _ : ℕ => TauCeti.Probability.uniformMeasure 0 1)) := by
  rw [canonicalMeasure]

instance isProbabilityMeasure_canonicalMeasure (μ₀ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ₀]
    (p : unitInterval) : IsProbabilityMeasure (canonicalMeasure μ₀ p) := by
  unfold canonicalMeasure
  infer_instance

/-! ### Underlying scalar Markov chain $\Theta_t(u)$ and threshold indicator -/

/-- One-step update of the scalar process $\Theta_t(u)$: multiplies by $u$ at a normal step
(`b = true`) and resets to $u$ at a catastrophe (`b = false`). -/
@[expose] def thetaStep (u : ℝ) (b : Bool) (θ : ℝ) : ℝ :=
  if b then u * θ else u

/-- The scalar process $(\Theta_t(u))_{t \ge 0}$ driven by the environment indicators `B`
from initial value `θ₀`. -/
@[expose] def thetaProcess (u : ℝ) (θ₀ : ℝ) (B : ℕ → Bool) : ℕ → ℝ
  | 0 => θ₀
  | t + 1 => thetaStep u (B t) (thetaProcess u θ₀ B t)

/-- At $t = 0$, $\Theta_0(u) = \theta_0$. -/
@[simp]
theorem thetaProcess_zero (u θ₀ : ℝ) (B : ℕ → Bool) : thetaProcess u θ₀ B 0 = θ₀ :=
  rfl

/-- One-step recurrence for `thetaProcess` (equation (2) in `arXiv:2211.00751`). -/
@[simp]
theorem thetaProcess_succ (u θ₀ : ℝ) (B : ℕ → Bool) (t : ℕ) :
    thetaProcess u θ₀ B (t + 1) = if B t then u * thetaProcess u θ₀ B t else u :=
  rfl

/-- The threshold indicator $\mathbf{I}(\eta, u)(n) = \mathbf{1}_{\{\eta(n) \le u\}}$. -/
@[expose] noncomputable def siteIndicator (η : ℕ → ℝ) (u : ℝ) (n : ℕ) : ℝ :=
  (Set.Iic u).indicator (1 : ℝ → ℝ) (η n)

/-- Unfolding lemma for `siteIndicator`. -/
@[simp]
theorem siteIndicator_apply (η : ℕ → ℝ) (u : ℝ) (n : ℕ) :
    siteIndicator η u n = (Set.Iic u).indicator (1 : ℝ → ℝ) (η n) :=
  rfl

/-- Every threshold indicator value `siteIndicator η u n` is either `0` or `1`. -/
theorem siteIndicator_zero_or_one (η : ℕ → ℝ) (u : ℝ) (n : ℕ) :
    siteIndicator η u n = 0 ∨ siteIndicator η u n = 1 := by
  unfold siteIndicator
  by_cases h : η n ≤ u
  · exact Or.inr (Set.indicator_of_mem h _)
  · exact Or.inl (Set.indicator_of_notMem h _)

end Papers.arxiv_2211_00751
