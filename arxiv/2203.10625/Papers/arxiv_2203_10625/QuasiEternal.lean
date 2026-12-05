module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrikant Utagi, Subhashish Banerjee, R.
   Srikanth, "On the eternal non-Markovianity of non-unital quantum channels", arXiv:2203.10625
   (v1), https://arxiv.org/abs/2203.10625, DOI: https://doi.org/10.1142/S0219749923500399.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2203_10625.QubitGAD

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Quasi-Eternally Non-Markovian Qubit Generalized Amplitude Damping Channel

This module formalizes Section III of Shrikant Utagi, Subhashish Banerjee, and R. Srikanth, *On
the eternal non-Markovianity of non-unital quantum channels* (`arXiv:2203.10625v1`, L399--444):
the quasi-eternally non-Markovian GAD (QENMGAD) parameter schedules, canonical GKLS decay rates and
master equation, the crossover time $t^\ast$ and its $m \to \infty$ limit, equal-weight
trace-distance monotonicity contrasted with the intermediate-map P-indivisibility counterexample,
and the closed-form Hall--Cresser--Li--Andersson (HCLA) non-Markovianity measure.

## Main declarations

- `Papers.arxiv_2203_10625.qenmProb`, `Papers.arxiv_2203_10625.qenmLambda`,
  `Papers.arxiv_2203_10625.qenmChannel`, `Papers.arxiv_2203_10625.qenmRate1`,
  `Papers.arxiv_2203_10625.qenmRate2`, `Papers.arxiv_2203_10625.hasDerivAt_qenmChannel`:
  QENMGAD parameter trajectories, canonical decay rates, and GKLS master equation.
- `Papers.arxiv_2203_10625.qenmThreshold`, `Papers.arxiv_2203_10625.qenmThreshold_pos`,
  `Papers.arxiv_2203_10625.tendsto_qenmThreshold_zero`,
  `Papers.arxiv_2203_10625.qenmRate1_sign_trichotomy`, `Papers.arxiv_2203_10625.qenmRate2_pos`:
  crossover time $t^\ast = \frac{1}{\nu}\log\bigl(\frac{m}{m - \nu}\bigr)$, $\lim_{m\to\infty}
  t^\ast = 0$, sign trichotomy of $\gamma_1(t)$, and positivity of $\gamma_2(t)$.
- `Papers.arxiv_2203_10625.traceNorm_qenmChannel_sub_le`,
  `Papers.arxiv_2203_10625.not_isPDivisible_qenmChannel_benchmark`,
  `Papers.arxiv_2203_10625.not_isPDivisible_qenmChannel`,
  `Papers.arxiv_2203_10625.not_isCPDivisible_qenmChannel`,
  `Papers.arxiv_2203_10625.isPurelyNonUnitalNonMarkovian_qenmChannel`: equal-weight trace-distance
  monotonicity vs. exact $-5/512 < 0$ intermediate-map P-indivisibility, general P/CP
  indivisibility (`arXiv_version.tex` L430), and purely non-unital non-Markovianity.
- `Papers.arxiv_2203_10625.qenmHCLAMeasure`,
  `Papers.arxiv_2203_10625.integral_Ioi_neg_qenmRate1_eq_qenmHCLAMeasure`: closed-form improper
  integral $\xi_{\mathrm{HCLA}} = -\int_{t^\ast}^\infty \gamma_1(t)\,dt$.

## Source correspondence & errata

- `arXiv_version.tex` L399--443.
- On L430, the text states that the QENMGAD intermediate map is positive at all times. While
  equal-weight trace distance $\|\mathcal{E}(t)(\rho_1 - \rho_2)\|_1$ is indeed non-increasing
  (`traceNorm_qenmChannel_sub_le`), the unique linear intermediate map $\Phi(t,s)$ fails positivity
  for all $t^\ast < s < t$ (evaluating to $-5/512 < 0$ at $(m,n,\nu)=(3,2,1)$, $s=\log 2$,
  $t=\log 4$; see `not_isPDivisible_qenmChannel_benchmark` and `not_isPDivisible_qenmChannel`).
-/

public section

noncomputable section

namespace Papers.arxiv_2203_10625

open Matrix Complex Filter Topology MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

private lemma matrix_fin2_ext' {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by ext i j; fin_cases i <;> fin_cases j <;> assumption

/-! ### 1. QENMGAD Parameter Schedules, Master Equation, and Sign Trichotomy -/

/-- Eternal-unmixing probability schedule $p(t) = e^{-m t} / n$. -/
def qenmProb (m n t : ℝ) : ℝ := Real.exp (-m * t) / n

theorem qenmProb_def (m n t : ℝ) : qenmProb m n t = Real.exp (-m * t) / n := by rfl

/-- Damping schedule $\lambda(t) = 1 - e^{-\nu t}$. -/
def qenmLambda (ν t : ℝ) : ℝ := 1 - Real.exp (-ν * t)

theorem qenmLambda_def (ν t : ℝ) : qenmLambda ν t = 1 - Real.exp (-ν * t) := by rfl

@[simp] theorem qenmLambda_zero (ν : ℝ) : qenmLambda ν 0 = 0 := by simp [qenmLambda_def]

/-- Quasi-eternally non-Markovian qubit GAD dynamical map under the population convention
$p_0(t) = p(t)$ (, matching `hasDerivAt_qubitGADChannel`). -/
def qenmChannel (m n ν t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  qubitGADChannel (1 - qenmProb m n t) (qenmLambda ν t)

theorem qenmChannel_def (m n ν t : ℝ) :
    qenmChannel m n ν t = qubitGADChannel (1 - qenmProb m n t) (qenmLambda ν t) := by rfl

theorem qenmChannel_apply (m n ν t : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    qenmChannel m n ν t ρ = qubitGADChannel (1 - qenmProb m n t) (qenmLambda ν t) ρ := by rfl

/-- First canonical decay rate $\gamma_1(t) = \frac{e^{-m t}}{n}\bigl(m(e^{-\nu t} - 1) +
\nu\bigr)$. -/
def qenmRate1 (m n ν t : ℝ) : ℝ := (Real.exp (-m * t) / n) * (m * (Real.exp (-ν * t) - 1) + ν)

theorem qenmRate1_def (m n ν t : ℝ) :
    qenmRate1 m n ν t = (Real.exp (-m * t) / n) * (m * (Real.exp (-ν * t) - 1) + ν) := by rfl

/-- Second canonical decay rate $\gamma_2(t) = \nu - \gamma_1(t)$. -/
def qenmRate2 (m n ν t : ℝ) : ℝ := ν - qenmRate1 m n ν t

theorem qenmRate2_def (m n ν t : ℝ) : qenmRate2 m n ν t = ν - qenmRate1 m n ν t := by rfl

/-- Symmetry sum identity $\gamma_1(t) + \gamma_2(t) = \nu$ (, L427). -/
@[simp] theorem qenmRate1_add_qenmRate2 (m n ν t : ℝ) :
    qenmRate1 m n ν t + qenmRate2 m n ν t = ν := by rw [qenmRate2_def]; ring

/-- Crossover time $t^\ast = \frac{1}{\nu}\log\bigl(\frac{m}{m - \nu}\bigr)$ at which $\gamma_1$
changes sign. -/
def qenmThreshold (m ν : ℝ) : ℝ := Real.log (m / (m - ν)) / ν

theorem qenmThreshold_def (m ν : ℝ) : qenmThreshold m ν = Real.log (m / (m - ν)) / ν := by rfl

/-- For $m \ge 0$, $n \ge 1$, and $t \ge 0$, the mixing parameter $p(t) = e^{-m t}/n$ lies in
$[0, 1]$. -/
theorem qenmProb_mem_Icc {m n t : ℝ} (hm : 0 ≤ m) (hn : 1 ≤ n) (ht : 0 ≤ t) :
    0 ≤ qenmProb m n t ∧ qenmProb m n t ≤ 1 := by
  rw [qenmProb_def]
  have hexp_le : Real.exp (-m * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact ⟨div_nonneg (Real.exp_pos _).le (by linarith),
    (div_le_one (by linarith)).mpr (hexp_le.trans hn)⟩

/-- Time derivative $\dot{p}(t) = -m e^{-m t} / n$ of `qenmProb m n`, strictly negative for
$m, n > 0$ (eternal unmixing, L401). -/
theorem hasDerivAt_qenmProb (m n t : ℝ) :
    HasDerivAt (qenmProb m n) (-m * Real.exp (-m * t) / n) t := by
  have hd : HasDerivAt (fun s ↦ Real.exp (-m * s) / n)
      ((Real.exp (-m * t) * (-m * 1)) / n) t := by
    simpa only [id_eq] using (((hasDerivAt_id t).const_mul (-m)).exp).div_const n
  exact hd.congr_deriv (by ring)

/-- Eternal unmixing: for $m > 0$ and $n > 0$, $\dot{p}(t) = -m e^{-m t}/n < 0$ for every $t$. -/
theorem deriv_qenmProb_neg {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (t : ℝ) :
    -m * Real.exp (-m * t) / n < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hm) (Real.exp_pos _)) hn

/-- Bounds and monotonicity of `qenmLambda ν`: for $\nu \ge 0$ and $t \ge 0$,
$\lambda(t) \in [0, 1)$, and $\lambda$ is monotone non-decreasing on $\mathbb{R}$. -/
theorem qenmLambda_mem_Ico {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    0 ≤ qenmLambda ν t ∧ qenmLambda ν t < 1 := by
  rw [qenmLambda_def]
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)), sub_lt_self 1 (Real.exp_pos _)⟩

/-- Monotonicity of `qenmLambda ν` for $\nu \ge 0$. -/
theorem qenmLambda_mono {ν t₁ t₂ : ℝ} (hν : 0 ≤ ν) (ht : t₁ ≤ t₂) :
    qenmLambda ν t₁ ≤ qenmLambda ν t₂ := by
  rw [qenmLambda_def, qenmLambda_def]
  exact sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1

/-- Time derivative $\dot{\lambda}(t) = \nu e^{-\nu t}$ of `qenmLambda ν`. -/
theorem hasDerivAt_qenmLambda (ν t : ℝ) :
    HasDerivAt (qenmLambda ν) (ν * Real.exp (-ν * t)) t := by
  have hd : HasDerivAt (fun s ↦ 1 - Real.exp (-ν * s)) (-(Real.exp (-ν * t) * (-ν * 1))) t := by
    simpa only [id_eq] using (((hasDerivAt_id t).const_mul (-ν)).exp).const_sub 1
  exact hd.congr_deriv (by ring)

/-- For $m \ge 0$, $n \ge 1$, $\nu \ge 0$, and $t \ge 0$, both `qenmChannel m n ν t` and the
swapped-parameter map `qubitGADChannel (qenmProb m n t) (qenmLambda ν t)` are CPTP quantum
channels, reducing to `LinearMap.id` at $t = 0$. -/
theorem isQuantumChannel_qenmChannel {m n ν t : ℝ} (hm : 0 ≤ m) (hn : 1 ≤ n) (hν : 0 ≤ ν)
    (ht : 0 ≤ t) :
    IsQuantumChannel (qenmChannel m n ν t) ∧
      IsQuantumChannel (qubitGADChannel (qenmProb m n t) (qenmLambda ν t)) ∧
      qenmChannel m n ν 0 = LinearMap.id := by
  obtain ⟨hp0, hp1⟩ := qenmProb_mem_Icc hm hn ht
  obtain ⟨hl0, hl1⟩ := qenmLambda_mem_Ico hν ht
  obtain ⟨hp0_0, hp0_1⟩ := qenmProb_mem_Icc hm hn le_rfl
  refine ⟨isQuantumChannel_qubitGADChannel (sub_nonneg.mpr hp1) (by linarith) hl0 hl1.le,
    isQuantumChannel_qubitGADChannel hp0 hp1 hl0 hl1.le, ?_⟩
  rw [qenmChannel_def, qenmLambda_zero]
  exact (qubitGADChannel_eq_id_iff (sub_nonneg.mpr hp0_1) (by linarith) le_rfl zero_le_one).mpr rfl

/-- Exact specialization of the generic canonical GAD rate formulas `qubitGADRate1` and
`qubitGADRate2` to the QENMGAD schedule. -/
theorem qenmRates_eq_qubitGADRates (m n ν t : ℝ) :
    qubitGADRate1 (qenmProb m n t) (-m * Real.exp (-m * t) / n) (qenmLambda ν t)
        (ν * Real.exp (-ν * t)) = qenmRate1 m n ν t ∧
      qubitGADRate2 (qenmProb m n t) (-m * Real.exp (-m * t) / n) (qenmLambda ν t)
        (ν * Real.exp (-ν * t)) = qenmRate2 m n ν t := by
  have hexp_ne : Real.exp (-ν * t) ≠ 0 := Real.exp_ne_zero _
  have h1lam : 1 - qenmLambda ν t = Real.exp (-ν * t) := by rw [qenmLambda_def]; ring
  refine ⟨?_, ?_⟩
  · rw [qubitGADRate1_def, h1lam, qenmProb_def, qenmLambda_def, qenmRate1_def]
    field_simp [hexp_ne]; ring
  · rw [qubitGADRate2_def, h1lam, qenmProb_def, qenmLambda_def, qenmRate2_def, qenmRate1_def]
    field_simp [hexp_ne]; ring

/-- Canonical GKLS master equation for `qenmChannel m n ν` on $(0, \infty)$, connecting directly to
`hasDerivAt_qubitGADChannel`. -/
theorem hasDerivAt_qenmChannel {m n ν t : ℝ} (hm : 0 ≤ m) (hn : 1 ≤ n) (hν : 0 < ν) (ht : 0 < t)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    HasDerivAt (fun s ↦ qenmChannel m n ν s ρ)
      (qubitGADGenerator (qenmRate1 m n ν t) (qenmRate2 m n ν t) (qenmChannel m n ν t ρ)) t ∧
    HasDerivAt (fun s ↦ qubitGADChannel (qenmProb m n s) (qenmLambda ν s) ρ)
      (qubitGADGenerator (qenmRate2 m n ν t) (qenmRate1 m n ν t)
        (qubitGADChannel (qenmProb m n t) (qenmLambda ν t) ρ)) t := by
  have hp_ev : ∀ᶠ s in nhds t, 0 ≤ qenmProb m n s ∧ qenmProb m n s ≤ 1 :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun _ (hs : 0 < _) ↦ qenmProb_mem_Icc hm hn hs.le
  have hl_pos : 0 < qenmLambda ν t := by
    rw [qenmLambda_def, sub_pos]; exact Real.exp_lt_one_iff.mpr (by nlinarith)
  have hl_lt : qenmLambda ν t < 1 := (qenmLambda_mem_Ico hν.le ht.le).2
  obtain ⟨hr1, hr2⟩ := qenmRates_eq_qubitGADRates m n ν t
  refine ⟨?_, ?_⟩
  · rw [← hr1, ← hr2]
    exact hasDerivAt_qubitGADChannel hp_ev hl_pos hl_lt (hasDerivAt_qenmProb m n t)
      (hasDerivAt_qenmLambda ν t) ρ
  · rw [← hr1, ← hr2]
    exact hasDerivAt_qubitGADChannel_swap hp_ev hl_pos hl_lt (hasDerivAt_qenmProb m n t)
      (hasDerivAt_qenmLambda ν t) ρ

/-- Strict positivity $t^\ast > 0$ of the crossover time when $0 < \nu < m$ (,
L422, L427). -/
theorem qenmThreshold_pos {m ν : ℝ} (hν : 0 < ν) (hνm : ν < m) : 0 < qenmThreshold m ν := by
  rw [qenmThreshold_def]
  have hsub : 0 < m - ν := sub_pos.mpr hνm
  exact div_pos (Real.log_pos ((one_lt_div hsub).mpr (by linarith))) hν

/-- As $m \to \infty$ for fixed $\nu > 0$, the crossover time $t^\ast(m, \nu)$ tends to $0$
(`arXiv_version.tex` L401, L427). -/
theorem tendsto_qenmThreshold_zero {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun m ↦ qenmThreshold m ν) atTop (nhds 0) := by
  have h1 : Tendsto (fun m : ℝ ↦ 1 - ν / m) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero] at h1
  have hinv : Tendsto (fun m : ℝ ↦ (1 - ν / m)⁻¹) atTop (nhds 1) := by
    simpa only [inv_one] using h1.inv₀ one_ne_zero
  have hrat : Tendsto (fun m : ℝ ↦ m / (m - ν)) atTop (nhds 1) := by
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop ν] with m hm
    have hm0 : m ≠ 0 := (hν.trans hm).ne'
    have hsub : m - ν ≠ 0 := (sub_pos.mpr hm).ne'
    field_simp [hm0, hsub]
  have hlog : Tendsto (fun m : ℝ ↦ Real.log (m / (m - ν)) / ν) atTop (nhds (Real.log 1 / ν)) :=
    (hrat.log one_ne_zero).div_const ν
  simpa only [qenmThreshold_def, Real.log_one, zero_div] using hlog

private lemma exp_neg_nu_mul_qenmThreshold {m ν : ℝ} (hν : 0 < ν) (hνm : ν < m) :
    Real.exp (-ν * qenmThreshold m ν) = (m - ν) / m := by
  have hm : 0 < m := hν.trans hνm
  have hsub : 0 < m - ν := sub_pos.mpr hνm
  have harg : -ν * qenmThreshold m ν = -Real.log (m / (m - ν)) := by
    rw [qenmThreshold_def]; field_simp [hν.ne']
  rw [harg, Real.exp_neg, Real.exp_log (div_pos hm hsub), inv_div]

/-- Quasi-eternal sign trichotomy of the first canonical rate $\gamma_1(t)$ around $t^\ast$
(`arXiv_version.tex` L417--429): for $0 < \nu < m$ and $n > 0$, $\gamma_1(t) > 0$ for
$t < t^\ast$, $\gamma_1(t^\ast) = 0$, and $\gamma_1(t) < 0$ for all $t > t^\ast$. -/
theorem qenmRate1_sign_trichotomy {m n ν : ℝ} (hν : 0 < ν) (hνm : ν < m) (hn : 0 < n) :
    (∀ ⦃t : ℝ⦄, t < qenmThreshold m ν → 0 < qenmRate1 m n ν t) ∧
      qenmRate1 m n ν (qenmThreshold m ν) = 0 ∧
      (∀ ⦃t : ℝ⦄, qenmThreshold m ν < t → qenmRate1 m n ν t < 0) := by
  have hm : 0 < m := hν.trans hνm
  have hexp_tstar := exp_neg_nu_mul_qenmThreshold hν hνm
  refine ⟨fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · rw [qenmRate1_def]
    have hexp_gt : (m - ν) / m < Real.exp (-ν * t) := by
      rw [← hexp_tstar]; exact Real.exp_lt_exp.mpr (by nlinarith)
    have hfac : 0 < m * (Real.exp (-ν * t) - 1) + ν := by
      have hmul := (div_lt_iff₀ hm).mp hexp_gt; nlinarith
    exact mul_pos (div_pos (Real.exp_pos _) hn) hfac
  · rw [qenmRate1_def, hexp_tstar]
    have hfac : m * ((m - ν) / m - 1) + ν = 0 := by field_simp [hm.ne']; ring
    rw [hfac, mul_zero]
  · rw [qenmRate1_def]
    have hexp_lt : Real.exp (-ν * t) < (m - ν) / m := by
      rw [← hexp_tstar]; exact Real.exp_lt_exp.mpr (by nlinarith)
    have hfac : m * (Real.exp (-ν * t) - 1) + ν < 0 := by
      have hmul := (lt_div_iff₀ hm).mp hexp_lt; nlinarith
    exact mul_neg_of_pos_of_neg (div_pos (Real.exp_pos _) hn) hfac

/-- Positivity of the second canonical rate $\gamma_2(t)$ (`arXiv_version.tex` L417, L427): for
$\nu, m > 0$ and $n \ge 1$, $\gamma_2(t) > 0$ for all $t > 0$ (and $\gamma_2(t) > 0$ for all
$t \ge 0$ whenever $n > 1$, with $\gamma_2(t) \ge 0$ for all $t \ge 0$ when $n \ge 1$). -/
theorem qenmRate2_pos {m n ν : ℝ} (hν : 0 < ν) (hm : 0 < m) (hn : 1 ≤ n) :
    (∀ ⦃t : ℝ⦄, 0 < t → 0 < qenmRate2 m n ν t) ∧
      (1 < n → ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 < qenmRate2 m n ν t) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ qenmRate2 m n ν t) := by
  have h_strict_pos : ∀ ⦃t : ℝ⦄, 0 < t → 0 < qenmRate2 m n ν t := fun t ht ↦ by
    rw [qenmRate2_def, qenmRate1_def, sub_pos]
    have hexp_m : Real.exp (-m * t) / n < 1 := by
      have hlt1 : Real.exp (-m * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      exact (div_lt_one (by linarith)).mpr (hlt1.trans_le hn)
    have hexp_ν : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hfac_le : m * (Real.exp (-ν * t) - 1) + ν ≤ ν := by nlinarith
    have hprob_pos : 0 < Real.exp (-m * t) / n := div_pos (Real.exp_pos _) (by linarith)
    nlinarith
  refine ⟨h_strict_pos, fun hn1 t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [qenmRate2_def, qenmRate1_def]
      simp only [mul_zero, Real.exp_zero, sub_self, zero_add]
      have hdiv : 1 / n < 1 := (div_lt_one (by linarith)).mpr hn1
      nlinarith
    · exact h_strict_pos ht_pos
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [qenmRate2_def, qenmRate1_def]
      simp only [mul_zero, Real.exp_zero, sub_self, zero_add]
      have hdiv : 1 / n ≤ 1 := (div_le_one (by linarith)).mpr hn
      nlinarith
    · exact (h_strict_pos ht_pos).le

/-- On the initial interval $[0, t^\ast]$, both canonical rates are nonnegative and the
instantaneous QENMGAD generator is GKLS-Markovian (`IsQDSGenerator`). -/
theorem isQDSGenerator_qenm_of_le_threshold {m n ν t : ℝ} (hν : 0 < ν) (hνm : ν < m)
    (hn : 1 ≤ n) (ht0 : 0 ≤ t) (ht : t ≤ qenmThreshold m ν) :
    IsQDSGenerator (qubitGADGenerator (qenmRate1 m n ν t) (qenmRate2 m n ν t)) := by
  obtain ⟨hpos1, hzero1, _⟩ := qenmRate1_sign_trichotomy hν hνm (by linarith : 0 < n)
  have hr1 : 0 ≤ qenmRate1 m n ν t := by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact hzero1.ge
    · exact (hpos1 hlt).le
  have hr2 : 0 ≤ qenmRate2 m n ν t := (qenmRate2_pos hν (hν.trans hνm) hn).2.2 ht0
  exact (isQDSGenerator_qubitGADGenerator hr1 hr2).2

/-- Asymptotic limits as $t \to \infty$ (`arXiv_version.tex` L422): $m(e^{-\nu t} - 1) + \nu \to
\nu - m < 0$ while $\gamma_1(t) \to 0$. -/
theorem tendsto_qenmRate1_atTop {m n ν : ℝ} (hm : 0 < m) (hν : 0 < ν) :
    Tendsto (fun t ↦ m * (Real.exp (-ν * t) - 1) + ν) atTop (nhds (ν - m)) ∧
      Tendsto (qenmRate1 m n ν) atTop (nhds 0) := by
  have hexp_ν : Tendsto (fun t ↦ Real.exp (-ν * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hν))
  have hexp_m : Tendsto (fun t ↦ Real.exp (-m * t) / n) atTop (nhds 0) := by
    have h := ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hm))).div_const n)
    simpa only [Function.comp_apply, id_eq, zero_div] using h
  have hfac : Tendsto (fun t ↦ m * (Real.exp (-ν * t) - 1) + ν) atTop (nhds (ν - m)) := by
    have h : Tendsto (fun t ↦ m * (Real.exp (-ν * t) - 1) + ν) atTop
        (nhds (m * (0 - 1) + ν)) :=
      ((hexp_ν.sub tendsto_const_nhds).const_mul m).add tendsto_const_nhds
    rwa [show m * (0 - 1) + ν = ν - m by ring] at h
  refine ⟨hfac, ?_⟩
  have hprod : Tendsto (fun t ↦ qenmRate1 m n ν t) atTop (nhds (0 * (ν - m))) := by
    simp_rw [qenmRate1_def]
    exact hexp_m.mul hfac
  rwa [zero_mul] at hprod

/-! ### 2. Equal-Weight Trace-Distance Monotonicity vs. P- and CP-Indivisibility (`L430`) -/

/-- Equal-weight trace distance $\|\mathcal{E}(t)(\rho_1 - \rho_2)\|_1$ is non-increasing for all
$0 \le t_1 \le t_2$ and all equal-trace Hermitian qubit pairs (`arXiv_version.tex` L430). -/
theorem traceNorm_qenmChannel_sub_le {m n ν t₁ t₂ : ℝ} (hm : 0 ≤ m) (hn : 1 ≤ n) (hν : 0 ≤ ν)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) {ρ₁ ρ₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ₁ : ρ₁.IsHermitian) (hρ₂ : ρ₂.IsHermitian) (htr : ρ₁.trace = ρ₂.trace) :
    (qenmChannel m n ν t₂ (ρ₁ - ρ₂)).traceNorm ≤
      (qenmChannel m n ν t₁ (ρ₁ - ρ₂)).traceNorm ∧
    (qubitGADChannel (qenmProb m n t₂) (qenmLambda ν t₂) (ρ₁ - ρ₂)).traceNorm ≤
      (qubitGADChannel (qenmProb m n t₁) (qenmLambda ν t₁) (ρ₁ - ρ₂)).traceNorm := by
  obtain ⟨hp₁0, hp₁1⟩ := qenmProb_mem_Icc hm hn ht₁
  obtain ⟨hp₂0, hp₂1⟩ := qenmProb_mem_Icc hm hn (ht₁.trans ht₁₂)
  obtain ⟨hl₁0, _⟩ := qenmLambda_mem_Ico hν ht₁
  obtain ⟨_, hl₂1⟩ := qenmLambda_mem_Ico hν (ht₁.trans ht₁₂)
  have hmono := qenmLambda_mono hν ht₁₂
  exact ⟨traceNorm_qubitGADChannel_sub_le (sub_nonneg.mpr hp₁1) (by linarith)
      (sub_nonneg.mpr hp₂1) (by linarith) hl₁0 hmono hl₂1.le hρ₁ hρ₂ htr,
    traceNorm_qubitGADChannel_sub_le hp₁0 hp₁1 hp₂0 hp₂1 hl₁0 hmono hl₂1.le hρ₁ hρ₂ htr⟩

private lemma posSemidef_single_diag (i : Fin 2) : (Matrix.single i i (1 : ℂ)).PosSemidef := by
  have heq : Matrix.single i i (1 : ℂ) = vecMulVec (Pi.single i 1) (star (Pi.single i 1)) := by
    ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [vecMulVec_apply]
  rw [heq]; exact posSemidef_vecMulVec_self_star _

private lemma not_isPositiveMap_of_single_re_neg
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ} {i j : Fin 2}
    (hneg : (Φ (Matrix.single i i 1) j j).re < 0) : ¬ IsPositiveMap Φ := fun hpos ↦
  not_le_of_gt hneg (Complex.nonneg_iff.mp (hpos (posSemidef_single_diag i)).diag_nonneg).1

/-- Exact off-diagonal transition entry of any linear intermediate map $\Phi$ between two GAD
channels (`qenmChannel` or `qubitGADChannel`). -/
private lemma gad_intermediate_off_entry {p₁ p₂ lam₁ lam₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1)
    (hlam₁0 : 0 ≤ lam₁) (hlam₁_lt : lam₁ < 1) (hlam₂0 : 0 ≤ lam₂) (hlam₂1 : lam₂ ≤ 1) :
    (∀ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      qubitGADChannel (1 - p₂) lam₂ = Φ.comp (qubitGADChannel (1 - p₁) lam₁) →
      (Φ (Matrix.single 1 1 1) 0 0).re =
        lam₂ * p₂ - (1 - lam₂) * (lam₁ * p₁ / (1 - lam₁))) ∧
    (∀ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      qubitGADChannel p₂ lam₂ = Φ.comp (qubitGADChannel p₁ lam₁) →
      (Φ (Matrix.single 0 0 1) 1 1).re =
        lam₂ * p₂ - (1 - lam₂) * (lam₁ * p₁ / (1 - lam₁))) := by
  have h1lam₁_ne : 1 - lam₁ ≠ 0 := (sub_pos.mpr hlam₁_lt).ne'
  have hc_ne : (1 - (lam₁ : ℂ)) ≠ 0 := by exact_mod_cast h1lam₁_ne
  refine ⟨fun Φ hcomp ↦ ?_, fun Φ hcomp ↦ ?_⟩
  · let a : ℝ := -lam₁ * p₁ / (1 - lam₁)
    let b : ℝ := (1 - lam₁ + lam₁ * p₁) / (1 - lam₁)
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(a : ℂ), (b : ℂ)]
    have hab : a + b = 1 := by dsimp only [a, b]; field_simp [h1lam₁_ne]; ring
    have hX : X 0 0 = a ∧ X 1 1 = b ∧ X 0 1 = 0 ∧ X 1 0 = 0 := by simp [X]
    obtain ⟨e00, e11, e01, e10⟩ :=
      qubitGADChannel_apply_entries (sub_nonneg.mpr hp₁1) (by linarith) hlam₁0 hlam₁_lt.le X
    have hE1 : qubitGADChannel (1 - p₁) lam₁ X = Matrix.single 1 1 1 := by
      refine matrix_fin2_ext' ?_ (by simp [e01, hX.2.2.1]) (by simp [e10, hX.2.2.2]) ?_
      · rw [e00, hX.1, hX.2.1]; dsimp only [a, b, Matrix.single_apply]; norm_num
        field_simp [hc_ne]; ring
      · rw [e11, hX.1, hX.2.1]; dsimp only [a, b, Matrix.single_apply]; norm_num
        field_simp [hc_ne]; ring
    have hΦ := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re)
      (LinearMap.congr_fun hcomp X)
    rw [LinearMap.comp_apply, hE1, (qubitGADChannel_apply_entries (sub_nonneg.mpr hp₂1)
      (by linarith) hlam₂0 hlam₂1 X).1, hX.1, hX.2.1] at hΦ
    rw [show (a : ℂ) + (b : ℂ) = 1 from by exact_mod_cast hab, mul_one, sub_sub_cancel,
      ← ofReal_mul, ← ofReal_add, ofReal_re] at hΦ
    dsimp only [a] at hΦ; rw [← hΦ]; ring
  · let a : ℝ := (1 - lam₁ + lam₁ * p₁) / (1 - lam₁)
    let b : ℝ := -lam₁ * p₁ / (1 - lam₁)
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(a : ℂ), (b : ℂ)]
    have hab : a + b = 1 := by dsimp only [a, b]; field_simp [h1lam₁_ne]; ring
    have hX : X 0 0 = a ∧ X 1 1 = b ∧ X 0 1 = 0 ∧ X 1 0 = 0 := by simp [X]
    obtain ⟨e00, e11, e01, e10⟩ :=
      qubitGADChannel_apply_entries hp₁0 hp₁1 hlam₁0 hlam₁_lt.le X
    have hE1 : qubitGADChannel p₁ lam₁ X = Matrix.single 0 0 1 := by
      refine matrix_fin2_ext' ?_ (by simp [e01, hX.2.2.1]) (by simp [e10, hX.2.2.2]) ?_
      · rw [e00, hX.1, hX.2.1]; dsimp only [a, b, Matrix.single_apply]; norm_num
        field_simp [hc_ne]; ring
      · rw [e11, hX.1, hX.2.1]; dsimp only [a, b, Matrix.single_apply]; norm_num
        field_simp [hc_ne]; ring
    have hΦ := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 1 1).re)
      (LinearMap.congr_fun hcomp X)
    rw [LinearMap.comp_apply, hE1, (qubitGADChannel_apply_entries hp₂0 hp₂1 hlam₂0 hlam₂1 X).2.1,
      hX.1, hX.2.1] at hΦ
    rw [show (a : ℂ) + (b : ℂ) = 1 from by exact_mod_cast hab, mul_one, ← ofReal_mul,
      ← ofReal_add, ofReal_re] at hΦ
    dsimp only [b] at hΦ; rw [← hΦ]; ring

/-- Explicit benchmark counterexample at $(m, n, \nu) = (3, 2, 1)$ (, L415,
L427, L430): at $s = \log 2 > t^\ast = \log(3/2)$ and $t = \log 4$, any linear intermediate map
$\Phi$ has off-diagonal transition entry $-5/512 < 0$, so neither `qenmChannel 3 2 1` nor
`qubitGADChannel (qenmProb 3 2 ·) (qenmLambda 1 ·)` is P-divisible. -/
theorem not_isPDivisible_qenmChannel_benchmark :
    qenmThreshold 3 1 < Real.log 2 ∧
      (∀ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
        qenmChannel 3 2 1 (Real.log 4) = Φ.comp (qenmChannel 3 2 1 (Real.log 2)) →
        (Φ (Matrix.single 1 1 1) 0 0).re = -5 / 512 ∧ ¬ IsPositiveMap Φ) ∧
      (∀ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
        qubitGADChannel (qenmProb 3 2 (Real.log 4)) (qenmLambda 1 (Real.log 4)) =
          Φ.comp (qubitGADChannel (qenmProb 3 2 (Real.log 2)) (qenmLambda 1 (Real.log 2))) →
        (Φ (Matrix.single 0 0 1) 1 1).re = -5 / 512 ∧ ¬ IsPositiveMap Φ) ∧
      ¬ IsPDivisible (qenmChannel 3 2 1) ∧
      ¬ IsPDivisible (fun t ↦ qubitGADChannel (qenmProb 3 2 t) (qenmLambda 1 t)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by positivity) (by norm_num)
  have htstar : qenmThreshold 3 1 < Real.log 2 := by
    rw [qenmThreshold_def, div_one]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have hexp1_2 : Real.exp (-1 * Real.log 2) = 1 / 2 := by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log (by positivity), one_div]
  have hexp3_2 : Real.exp (-3 * Real.log 2) = 1 / 8 := by
    rw [show -3 * Real.log 2 = (3 : ℕ) * (-1 * Real.log 2) by push_cast; ring,
      Real.exp_nat_mul, hexp1_2]; norm_num
  have hexp1_4 : Real.exp (-1 * Real.log 4) = 1 / 4 := by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log (by positivity), one_div]
  have hexp3_4 : Real.exp (-3 * Real.log 4) = 1 / 64 := by
    rw [show -3 * Real.log 4 = (3 : ℕ) * (-1 * Real.log 4) by push_cast; ring,
      Real.exp_nat_mul, hexp1_4]; norm_num
  have hp1 : qenmProb 3 2 (Real.log 2) = 1 / 16 := by rw [qenmProb_def, hexp3_2]; norm_num
  have hp2 : qenmProb 3 2 (Real.log 4) = 1 / 128 := by rw [qenmProb_def, hexp3_4]; norm_num
  have hl1 : qenmLambda 1 (Real.log 2) = 1 / 2 := by rw [qenmLambda_def, hexp1_2]; norm_num
  have hl2 : qenmLambda 1 (Real.log 4) = 3 / 4 := by rw [qenmLambda_def, hexp1_4]; norm_num
  obtain ⟨hent1, hent2⟩ := gad_intermediate_off_entry
    (p₁ := qenmProb 3 2 (Real.log 2)) (p₂ := qenmProb 3 2 (Real.log 4))
    (lam₁ := qenmLambda 1 (Real.log 2)) (lam₂ := qenmLambda 1 (Real.log 4))
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hval : qenmLambda 1 (Real.log 4) * qenmProb 3 2 (Real.log 4) -
      (1 - qenmLambda 1 (Real.log 4)) * (qenmLambda 1 (Real.log 2) *
        qenmProb 3 2 (Real.log 2) / (1 - qenmLambda 1 (Real.log 2))) = -5 / 512 := by
    rw [hp1, hp2, hl1, hl2]; norm_num
  have hΦ1 : ∀ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      qenmChannel 3 2 1 (Real.log 4) = Φ.comp (qenmChannel 3 2 1 (Real.log 2)) →
      (Φ (Matrix.single 1 1 1) 0 0).re = -5 / 512 ∧ ¬ IsPositiveMap Φ := fun Φ hc ↦ by
    have hre : (Φ (Matrix.single 1 1 1) 0 0).re = -5 / 512 := by rw [hent1 Φ hc, hval]
    exact ⟨hre, not_isPositiveMap_of_single_re_neg (by linarith)⟩
  have hΦ2 : ∀ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      qubitGADChannel (qenmProb 3 2 (Real.log 4)) (qenmLambda 1 (Real.log 4)) =
        Φ.comp (qubitGADChannel (qenmProb 3 2 (Real.log 2)) (qenmLambda 1 (Real.log 2))) →
      (Φ (Matrix.single 0 0 1) 1 1).re = -5 / 512 ∧ ¬ IsPositiveMap Φ := fun Φ hc ↦ by
    have hre : (Φ (Matrix.single 0 0 1) 1 1).re = -5 / 512 := by rw [hent2 Φ hc, hval]
    exact ⟨hre, not_isPositiveMap_of_single_re_neg (by linarith)⟩
  refine ⟨htstar, hΦ1, hΦ2, fun hP ↦ ?_, fun hP ↦ ?_⟩
  · obtain ⟨Φ, hpos, _, hc⟩ := isPDivisible_iff.mp hP hlog2_pos.le hlog24
    exact (hΦ1 Φ hc).2 hpos
  · obtain ⟨Φ, hpos, _, hc⟩ := isPDivisible_iff.mp hP hlog2_pos.le hlog24
    exact (hΦ2 Φ hc).2 hpos

/-- Intermediate-map positivity fails on every late-time pair $t^\ast < t_1 < t_2$ for all
$0 < \nu < m$ and $n \ge 1$ (`arXiv_version.tex` L430). -/
theorem not_exists_isPositiveMap_qenmChannel_of_gt_threshold {m n ν t₁ t₂ : ℝ} (hν : 0 < ν)
    (hνm : ν < m) (hn : 1 ≤ n) (ht₁ : qenmThreshold m ν < t₁) (ht₁₂ : t₁ < t₂) :
    (¬ ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      IsPositiveMap Φ ∧ qenmChannel m n ν t₂ = Φ.comp (qenmChannel m n ν t₁)) ∧
      (¬ ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
        IsPositiveMap Φ ∧ qubitGADChannel (qenmProb m n t₂) (qenmLambda ν t₂) =
          Φ.comp (qubitGADChannel (qenmProb m n t₁) (qenmLambda ν t₁))) := by
  have hm : 0 ≤ m := (hν.trans hνm).le
  have ht₁0 : 0 ≤ t₁ := ((qenmThreshold_pos hν hνm).trans ht₁).le
  let F : ℝ → ℝ := fun s ↦ qenmLambda ν s * qenmProb m n s / (1 - qenmLambda ν s)
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (qenmRate1 m n ν s / (1 - qenmLambda ν s)) s :=
    fun s ↦ by
      have hne : qenmLambda ν s ≠ 1 := (qenmLambda_def ν s ▸ sub_lt_self 1 (Real.exp_pos _)).ne
      rw [← (qenmRates_eq_qubitGADRates m n ν s).1]
      exact hasDerivAt_lam_mul_p_div_one_sub_lam hne (hasDerivAt_qenmProb m n s)
        (hasDerivAt_qenmLambda ν s)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F
    (fun s ↦ qenmRate1 m n ν s / (1 - qenmLambda ν s)) ht₁₂
    (fun s _ ↦ (hF_deriv s).continuousAt.continuousWithinAt) fun s _ ↦ hF_deriv s
  have hr1_neg : qenmRate1 m n ν c < 0 :=
    (qenmRate1_sign_trichotomy hν hνm (by linarith : 0 < n)).2.2 (lt_trans ht₁ hc.1)
  have h1lam_c_pos : 0 < 1 - qenmLambda ν c := by
    rw [qenmLambda_def]; ring_nf; exact Real.exp_pos _
  have hdiff_neg : F t₂ - F t₁ < 0 := by
    have hdiv : (F t₂ - F t₁) / (t₂ - t₁) < 0 := by
      rw [← hslope]; exact div_neg_of_neg_of_pos hr1_neg h1lam_c_pos
    exact (div_neg_iff.mp hdiv).resolve_left (fun h ↦ not_lt_of_ge (sub_pos.mpr ht₁₂).le h.2) |>.1
  obtain ⟨hp₁0, hp₁1⟩ := qenmProb_mem_Icc hm hn ht₁0
  obtain ⟨hp₂0, hp₂1⟩ := qenmProb_mem_Icc hm hn (ht₁0.trans ht₁₂.le)
  obtain ⟨hl₁0, hl₁_lt⟩ := qenmLambda_mem_Ico hν.le ht₁0
  obtain ⟨hl₂0, hl₂_lt⟩ := qenmLambda_mem_Ico hν.le (ht₁0.trans ht₁₂.le)
  have h1lam₂_pos : 0 < 1 - qenmLambda ν t₂ := sub_pos.mpr hl₂_lt
  have hval_neg : qenmLambda ν t₂ * qenmProb m n t₂ - (1 - qenmLambda ν t₂) *
      (qenmLambda ν t₁ * qenmProb m n t₁ / (1 - qenmLambda ν t₁)) < 0 := by
    have heq : qenmLambda ν t₂ * qenmProb m n t₂ - (1 - qenmLambda ν t₂) *
        (qenmLambda ν t₁ * qenmProb m n t₁ / (1 - qenmLambda ν t₁)) =
        (1 - qenmLambda ν t₂) * (F t₂ - F t₁) := by dsimp only [F]; field_simp [h1lam₂_pos.ne']
    rw [heq]; exact mul_neg_of_pos_of_neg h1lam₂_pos hdiff_neg
  obtain ⟨hent1, hent2⟩ :=
    gad_intermediate_off_entry hp₁0 hp₁1 hp₂0 hp₂1 hl₁0 hl₁_lt hl₂0 hl₂_lt.le
  refine ⟨fun ⟨Φ, hpos, hc⟩ ↦ ?_, fun ⟨Φ, hpos, hc⟩ ↦ ?_⟩
  · exact not_isPositiveMap_of_single_re_neg (hent1 Φ hc ▸ hval_neg) hpos
  · exact not_isPositiveMap_of_single_re_neg (hent2 Φ hc ▸ hval_neg) hpos

/-- General P-indivisibility of the QENMGAD family for all parameters $0 < \nu < m$ and $n \ge 1$
(`arXiv_version.tex` L430). -/
theorem not_isPDivisible_qenmChannel {m n ν : ℝ} (hν : 0 < ν) (hνm : ν < m) (hn : 1 ≤ n) :
    ¬ IsPDivisible (qenmChannel m n ν) ∧
      ¬ IsPDivisible (fun t ↦ qubitGADChannel (qenmProb m n t) (qenmLambda ν t)) := by
  have htstar_pos : 0 < qenmThreshold m ν := qenmThreshold_pos hν hνm
  have hno := not_exists_isPositiveMap_qenmChannel_of_gt_threshold hν hνm hn
    (lt_add_one (qenmThreshold m ν)) (by linarith : qenmThreshold m ν + 1 < qenmThreshold m ν + 2)
  refine ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
  · obtain ⟨Φ, hpos, _, hc⟩ := isPDivisible_iff.mp hP
      (t₁ := qenmThreshold m ν + 1) (t₂ := qenmThreshold m ν + 2) (by linarith) (by linarith)
    exact hno.1 ⟨Φ, hpos, hc⟩
  · obtain ⟨Φ, hpos, _, hc⟩ := isPDivisible_iff.mp hP
      (t₁ := qenmThreshold m ν + 1) (t₂ := qenmThreshold m ν + 2) (by linarith) (by linarith)
    exact hno.2 ⟨Φ, hpos, hc⟩

/-- General CP-indivisibility of the QENMGAD family for all $0 < \nu < m$ and $n \ge 1$
(`arXiv_version.tex` L430). -/
theorem not_isCPDivisible_qenmChannel {m n ν : ℝ} (hν : 0 < ν) (hνm : ν < m) (hn : 1 ≤ n) :
    ¬ IsCPDivisible (qenmChannel m n ν) ∧
      ¬ IsCPDivisible (fun t ↦ qubitGADChannel (qenmProb m n t) (qenmLambda ν t)) := by
  obtain ⟨h1, h2⟩ := not_isPDivisible_qenmChannel hν hνm hn
  exact ⟨mt IsCPDivisible.isPDivisible h1, mt IsCPDivisible.isPDivisible h2⟩

/-! ### 3. Closed-Form Hall--Cresser--Li--Andersson Measure (, L431--443) -/

/-- Closed-form Hall--Cresser--Li--Andersson non-Markovianity measure
$\xi_{\mathrm{HCLA}} = \frac{\nu}{(\nu + m) n}\bigl(\frac{m}{m - \nu}\bigr)^{-(\nu + m)/\nu}$
(`arXiv_version.tex` L433--435, noting $-\frac{m}{\nu - m} = \frac{m}{m - \nu}$). -/
def qenmHCLAMeasure (m n ν : ℝ) : ℝ :=
  (ν / ((ν + m) * n)) * (m / (m - ν)) ^ (-(ν + m) / ν)

theorem qenmHCLAMeasure_def (m n ν : ℝ) :
    qenmHCLAMeasure m n ν = (ν / ((ν + m) * n)) * (m / (m - ν)) ^ (-(ν + m) / ν) := by rfl

/-- Literal base equivalence with L434 and strict positivity of `qenmHCLAMeasure` for
$0 < \nu < m$ and $n > 0$. -/
theorem qenmHCLAMeasure_pos {m n ν : ℝ} (hν : 0 < ν) (hνm : ν < m) (hn : 0 < n) :
    qenmHCLAMeasure m n ν = (ν / ((ν + m) * n)) * (-m / (ν - m)) ^ (-(ν + m) / ν) ∧
      0 < qenmHCLAMeasure m n ν := by
  have hm : 0 < m := hν.trans hνm
  have hsub : 0 < m - ν := sub_pos.mpr hνm
  have hbase : -m / (ν - m) = m / (m - ν) := by
    have hνm_ne : ν - m ≠ 0 := sub_ne_zero.mpr hνm.ne
    field_simp [hsub.ne', hνm_ne]; ring
  rw [qenmHCLAMeasure_def, hbase]
  exact ⟨rfl, mul_pos (div_pos hν (mul_pos (by linarith) hn))
    (Real.rpow_pos_of_pos (div_pos hm hsub) _)⟩

/-- Exact improper-integral identity $-\int_{t^\ast}^\infty \gamma_1(t)\,dt = \xi_{\mathrm{HCLA}}$
(`arXiv_version.tex` L433--435, ). -/
theorem integral_Ioi_neg_qenmRate1_eq_qenmHCLAMeasure {m n ν : ℝ}
    (hν : 0 < ν) (hνm : ν < m) (hn : 0 < n) :
    IntegrableOn (fun t ↦ -qenmRate1 m n ν t) (Set.Ioi (qenmThreshold m ν)) ∧
      (∫ t in Set.Ioi (qenmThreshold m ν), -qenmRate1 m n ν t) = qenmHCLAMeasure m n ν := by
  have hm : 0 < m := hν.trans hνm
  have hsub : 0 < m - ν := sub_pos.mpr hνm
  have hmν_pos : 0 < m + ν := by linarith
  let g : ℝ → ℝ := fun t ↦
    m / ((m + ν) * n) * Real.exp (-(m + ν) * t) - (m - ν) / (m * n) * Real.exp (-m * t)
  have hg_deriv : ∀ t ∈ Set.Ici (qenmThreshold m ν), HasDerivAt g (-qenmRate1 m n ν t) t :=
    fun t _ ↦ by
      have hd1 : HasDerivAt (fun s ↦ m / ((m + ν) * n) * Real.exp (-(m + ν) * s))
          (m / ((m + ν) * n) * (Real.exp (-(m + ν) * t) * (-(m + ν) * 1))) t := by
        simpa only [id_eq] using
          (((hasDerivAt_id t).const_mul (-(m + ν))).exp).const_mul (m / ((m + ν) * n))
      have hd2 : HasDerivAt (fun s ↦ (m - ν) / (m * n) * Real.exp (-m * s))
          ((m - ν) / (m * n) * (Real.exp (-m * t) * (-m * 1))) t := by
        simpa only [id_eq] using
          (((hasDerivAt_id t).const_mul (-m)).exp).const_mul ((m - ν) / (m * n))
      refine (hd1.sub hd2).congr_deriv ?_
      have hexp_split : Real.exp (-(m + ν) * t) = Real.exp (-m * t) * Real.exp (-ν * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split, qenmRate1_def]
      field_simp [hm.ne', hmν_pos.ne', hn.ne']; ring
  have hg'_nonneg : ∀ t ∈ Set.Ioi (qenmThreshold m ν), 0 ≤ -qenmRate1 m n ν t := fun t ht ↦
    neg_nonneg.mpr ((qenmRate1_sign_trichotomy hν hνm hn).2.2 ht).le
  have hg_tendsto : Tendsto g atTop (nhds 0) := by
    have he1 : Tendsto (fun t ↦ Real.exp (-(m + ν) * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hmν_pos))
    have he2 : Tendsto (fun t ↦ Real.exp (-m * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hm))
    simpa [g] using (he1.const_mul (m / ((m + ν) * n))).sub (he2.const_mul ((m - ν) / (m * n)))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hg_deriv hg'_nonneg hg_tendsto, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hg_deriv hg'_nonneg hg_tendsto, zero_sub]
  set r : ℝ := m / (m - ν)
  have hr_pos : 0 < r := div_pos hm hsub
  have hexp_m_tstar : Real.exp (-m * qenmThreshold m ν) = r ^ (-m / ν) := by
    rw [Real.rpow_def_of_pos hr_pos, qenmThreshold_def]; congr 1; ring
  have hexp_mν_tstar : Real.exp (-(m + ν) * qenmThreshold m ν) = ((m - ν) / m) * r ^ (-m / ν) := by
    rw [show -(m + ν) * qenmThreshold m ν = -ν * qenmThreshold m ν + -m * qenmThreshold m ν by ring,
      Real.exp_add, exp_neg_nu_mul_qenmThreshold hν hνm, hexp_m_tstar]
  have hrpow_split : r ^ (-(ν + m) / ν) = ((m - ν) / m) * r ^ (-m / ν) := by
    rw [show -(ν + m) / ν = -1 + (-m / ν) by field_simp [hν.ne']; ring,
      Real.rpow_add hr_pos, Real.rpow_neg_one]
    dsimp only [r]; rw [inv_div]
  dsimp only [g]
  rw [qenmHCLAMeasure_def, hexp_m_tstar, hexp_mν_tstar, show m / (m - ν) = r from rfl, hrpow_split]
  field_simp [hm.ne', hmν_pos.ne', hn.ne', (show ν + m ≠ 0 by linarith)]; ring

/-- For $0 < \nu < m$ and $n \ge 1$, the QENMGAD channel `qenmChannel m n ν` is **purely
non-unital non-Markovian**: its Bloch damping matrix matches the
CP-divisible unital GAD channel `fun t ↦ qubitGADChannel (1 / 2) (qenmLambda ν t)` while
`qenmChannel m n ν` itself is not CP-divisible. -/
theorem isPurelyNonUnitalNonMarkovian_qenmChannel {m n ν : ℝ}
    (hν : 0 < ν) (hνm : ν < m) (hn : 1 ≤ n) :
    IsPurelyNonUnitalNonMarkovian qubitGellMannBasis (qenmChannel m n ν) := by
  have hm : 0 ≤ m := (hν.trans hνm).le
  rw [isPurelyNonUnitalNonMarkovian_iff]
  refine ⟨⟨fun t ↦ qubitGADChannel (1 / 2) (qenmLambda ν t), fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩,
    (not_isCPDivisible_qenmChannel hν hνm hn).1⟩
  · obtain ⟨hl0, hl1⟩ := qenmLambda_mem_Ico hν.le ht
    refine ⟨isQuantumChannel_qubitGADChannel (by norm_num) (by norm_num) hl0 hl1.le, ?_⟩
    rcases eq_or_lt_of_le hl0 with h0 | hl_pos
    · dsimp only
      rw [isUnitalMap_iff, (qubitGADChannel_eq_id_iff (by norm_num) (by norm_num) hl0 hl1.le).mpr
        h0.symm, LinearMap.id_apply]
    · exact (isUnitalMap_qubitGADChannel_iff hl_pos hl1.le (by norm_num) (by norm_num)).mpr rfl
  · exact isCPDivisible_qubitGADChannel_const (by norm_num) (by norm_num)
      (fun t₁ _ t₂ _ ht₁₂ ↦ qenmLambda_mono hν.le ht₁₂)
      (fun t ht ↦ ⟨(qenmLambda_mem_Ico hν.le ht).1, (qenmLambda_mem_Ico hν.le ht).2.le⟩)
  · obtain ⟨hp0, hp1⟩ := qenmProb_mem_Icc hm hn ht
    obtain ⟨hl0, hl1⟩ := qenmLambda_mem_Ico hν.le ht
    rw [qenmChannel_def, ← qubitBlochMatrix_def, ← qubitBlochMatrix_def,
      qubitBlochMatrix_qubitGADChannel (sub_nonneg.mpr hp1) (by linarith) hl0 hl1.le,
      qubitBlochMatrix_qubitGADChannel (by norm_num) (by norm_num) hl0 hl1.le]

end Papers.arxiv_2203_10625
