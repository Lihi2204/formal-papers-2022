module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "On The Memory Complexity of Uniformity Testing", arXiv:2206.09395 (v1),
   https://arxiv.org/abs/2206.09395. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_09395.Defs
public import Papers.arxiv_2206_09395.RunsMachine
import Mathlib.Tactic

/-!
# Error Bound for $\mathrm{RUNS}(N, p, q)$ (Lemma 2) and Harmonic Absorption Convergence

This module formalizes Lemma 2 (`\label{lem:N_eps}`, eqs. (8)–(10)) of
`uniformity.tex` (`arXiv:2206.09395v1`, Section 4) and the harmonic
and Lyapunov absorption convergence theorem connecting deterministic absorbing finite-state testers
to their Cesàro asymptotic decision probabilities under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2206.09395».runsErrorH0`, `Papers.«arxiv-2206.09395».runsErrorH1`,
  `Papers.«arxiv-2206.09395».runsErrorProb`: worst-case Type-I/II and overall error probabilities
  $p^0_1, p^1_0, P_e^{\mathrm{RUNS}(N, p, q)}$.
- `Papers.«arxiv-2206.09395».runsStateCount`,
  `Papers.«arxiv-2206.09395».runsErrorProb_lt_of_runsStateCount`,
  `Papers.«arxiv-2206.09395».lem_N_eps`: state budget $N(\delta, p, K)$ and the proof that
  $P_e^{\mathrm{RUNS}(N, p, p - 1/K)} < \delta$.
- `Papers.«arxiv-2206.09395».DetUniformityTester.asymptoticDecisionProb_eq_zero_of_harmonic_upper`,
  `Papers.«arxiv-2206.09395».DetUniformityTester.asymptoticDecisionProb_eq_of_harmonic`:
  harmonic and Lyapunov absorption convergence for deterministic uniformity testers.

## Source correspondence

Source file: `uniformity.tex` (`arXiv:2206.09395v1`):
- Definition 1, eq. (7) (lines 176–182): `runsErrorH0`, `runsErrorH1`, `runsErrorProb`.
- Lemma 2 (`\label{lem:N_eps}`, eqs. `\label{eq:NepK}`–(10), lines 191–217): `runsStateCount`,
  `four_le_runsStateCount`, `runsDecideH0Prob_le_half_delta`, `runsDecideH1Prob_le_half_delta`,
  `runsErrorProb_le_half_delta`, `runsErrorProb_lt_of_runsStateCount`, `lem_N_eps`.
- Section 4.1 absorbing Cesàro decision bridge (lines 240–279):
  `DetUniformityTester.asymptoticDecisionProb_eq_zero_of_harmonic_upper`,
  `DetUniformityTester.asymptoticDecisionProb_eq_of_harmonic`.
-/

public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2206_09395

/-! ### 1. Worst-Case Error Probability and Lemma 2 ($N(\delta, p, K)$ Bound) -/

/-- Worst-case probability $p^0_1 = \sup_{\theta \in (0, q)} \Pr_\theta(\mathrm{RUNS}(N,p,q)
\text{ decides }\mathcal{H}_0)$ of falsely deciding $\mathcal{H}_0$ when $\theta < q$. -/
noncomputable def runsErrorH0 (N : ℕ) (p q : ℝ) : ℝ :=
  sSup (runsDecideH0Prob N p q '' Set.Ioo 0 q)

theorem runsErrorH0_def (N : ℕ) (p q : ℝ) :
    runsErrorH0 N p q = sSup (runsDecideH0Prob N p q '' Set.Ioo 0 q) := by rfl

/-- Worst-case probability $p^1_0 = \sup_{\theta \in (p, 1)} \Pr_\theta(\mathrm{RUNS}(N,p,q)
\text{ decides }\mathcal{H}_1)$ of falsely deciding $\mathcal{H}_1$ when $\theta > p$. -/
noncomputable def runsErrorH1 (N : ℕ) (p q : ℝ) : ℝ :=
  sSup (runsDecideH1Prob N p q '' Set.Ioo p 1)

theorem runsErrorH1_def (N : ℕ) (p q : ℝ) :
    runsErrorH1 N p q = sSup (runsDecideH1Prob N p q '' Set.Ioo p 1) := by rfl

/-- Worst-case error probability $P_e^{\mathrm{RUNS}(N, p, q)} = \max\{p^0_1, p^1_0\}$ of the
$\mathrm{RUNS}(N, p, q)$ machine. -/
noncomputable def runsErrorProb (N : ℕ) (p q : ℝ) : ℝ :=
  max (runsErrorH0 N p q) (runsErrorH1 N p q)

theorem runsErrorProb_def (N : ℕ) (p q : ℝ) :
    runsErrorProb N p q = max (runsErrorH0 N p q) (runsErrorH1 N p q) := by rfl

/-- Number of states
$N(\delta, p, K) = 3 + \lceil K \cdot 6 \log \frac{2}{\delta (p - 1/K)(1 - p)} \rceil_+$
required for $\mathrm{RUNS}(N, p, p - 1/K)$ to achieve worst-case error probability strictly less
than $\delta$. -/
noncomputable def runsStateCount (δ p K : ℝ) : ℕ :=
  3 + ⌈K * (6 * Real.log (2 / (δ * (p - 1 / K) * (1 - p))))⌉₊

theorem runsStateCount_def (δ p K : ℝ) :
    runsStateCount δ p K =
      3 + ⌈K * (6 * Real.log (2 / (δ * (p - 1 / K) * (1 - p))))⌉₊ := by rfl

private theorem sub_one_div_pos_of_two_div_le {p K : ℝ} (hK : 0 < K) (hp_low : 2 / K ≤ p) :
    0 < p - 1 / K := by
  have h1K : 0 < 1 / K := one_div_pos.mpr hK
  have h2K : 2 / K = 2 * (1 / K) := by ring
  linarith

/-- Key logarithmic separation inequality for $0 < q < p < 1$:
$(1 - r)(-\log q) - r(-\log(1 - q)) \ge \frac{p - q}{2}$, where
$r = \mathrm{runsStartRatio}(p, q)$. -/
theorem runsStartRatio_log_sep_q {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    (p - q) / 2 ≤
      (1 - runsStartRatio p q) * (-Real.log q) - runsStartRatio p q * (-Real.log (1 - q)) := by
  have hp0 : 0 < p := hq0.trans hqp
  have hq1 : q < 1 := hqp.trans hp1
  have hp1' : 0 < 1 - p := sub_pos.mpr hp1
  have hq1' : 0 < 1 - q := sub_pos.mpr hq1
  set Ap := -Real.log p; set Bp := -Real.log (1 - p)
  set Aq := -Real.log q; set Bq := -Real.log (1 - q)
  have hAp : 0 < Ap := neg_pos.mpr (Real.log_neg hp0 hp1)
  have hBp : 0 < Bp := neg_pos.mpr (Real.log_neg hp1' (sub_lt_self 1 hp0))
  have hAq : 0 < Aq := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hBq : 0 < Bq := neg_pos.mpr (Real.log_neg hq1' (sub_lt_self 1 hq0))
  have hA_diff : p - q ≤ Aq - Ap := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq0 hp0)
    have hdiv := Real.log_div hq0.ne' hp0.ne'
    have hqp_div : p - q ≤ (p - q) / p := by rw [le_div_iff₀ hp0]; nlinarith
    have hsub : (p - q) / p = 1 - q / p := by rw [sub_div, div_self hp0.ne']
    dsimp [Aq, Ap]; linarith
  have hB_diff : p - q ≤ Bp - Bq := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hp1' hq1')
    have hdiv := Real.log_div hp1'.ne' hq1'.ne'
    have hqp_div : p - q ≤ (p - q) / (1 - q) := by rw [le_div_iff₀ hq1']; nlinarith
    have hsub : (p - q) / (1 - q) = 1 - (1 - p) / (1 - q) := by rw [one_sub_div hq1'.ne']; ring
    dsimp [Bp, Bq]; linarith
  have hD_eq : Real.log (p * (1 - p)) + Real.log (q * (1 - q)) = -(Ap + Bp + Aq + Bq) := by
    rw [Real.log_mul hp0.ne' hp1'.ne', Real.log_mul hq0.ne' hq1'.ne']; dsimp [Ap, Bp, Aq, Bq]; ring
  have hr_eq : runsStartRatio p q = (Ap + Aq) / (Ap + Bp + Aq + Bq) := by
    rw [runsStartRatio_def, Real.log_mul hp0.ne' hq0.ne', hD_eq]
    have : Real.log p + Real.log q = -(Ap + Aq) := by dsimp [Ap, Aq]; ring
    rw [this, neg_div_neg_eq]
  have h1r_eq : 1 - runsStartRatio p q = (Bp + Bq) / (Ap + Bp + Aq + Bq) := by
    rw [hr_eq, one_sub_div (by linarith)]; ring
  have hcomb : (1 - runsStartRatio p q) * Aq - runsStartRatio p q * Bq =
      (Bp * Aq - Ap * Bq) / (Ap + Bp + Aq + Bq) := by rw [h1r_eq, hr_eq]; ring
  rw [hcomb, div_le_div_iff₀ zero_lt_two (by linarith)]
  have hid : (Bp * Aq - Ap * Bq) * 2 = (Bp + Bq) * (Aq - Ap) + (Ap + Aq) * (Bp - Bq) := by ring
  rw [hid]
  have h1 := mul_le_mul_of_nonneg_left hA_diff (by linarith : 0 ≤ Bp + Bq)
  have h2 := mul_le_mul_of_nonneg_left hB_diff (by linarith : 0 ≤ Ap + Aq)
  linarith

/-- Symmetric logarithmic separation inequality at $p$ for $0 < q < p < 1$:
$r(-\log(1 - p)) - (1 - r)(-\log p) \ge \frac{p - q}{2}$, where
$r = \mathrm{runsStartRatio}(p, q)$. -/
theorem runsStartRatio_log_sep_p {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    (p - q) / 2 ≤
      runsStartRatio p q * (-Real.log (1 - p)) - (1 - runsStartRatio p q) * (-Real.log p) := by
  have hp0 : 0 < p := hq0.trans hqp
  have hq1 : q < 1 := hqp.trans hp1
  have hp1' : 0 < 1 - p := sub_pos.mpr hp1
  have hq1' : 0 < 1 - q := sub_pos.mpr hq1
  have heq : runsStartRatio p q * (-Real.log (1 - p)) - (1 - runsStartRatio p q) * (-Real.log p) =
      (1 - runsStartRatio p q) * (-Real.log q) - runsStartRatio p q * (-Real.log (1 - q)) := by
    rw [one_sub_runsStartRatio hp0 hp1 hq0 hq1, runsStartRatio_def,
      Real.log_mul hp0.ne' hq0.ne', Real.log_mul hp1'.ne' hq1'.ne']; ring
  rw [heq]; exact runsStartRatio_log_sep_q hq0 hqp hp1

/-- Under the hypotheses of Lemma 2 ($K > 0$, $\frac{2}{K} \le p \le 1 - \frac{1}{K}$,
$0 < \delta < \frac{1}{2}$), the state budget $N(\delta, p, K)$ is at least $4$. -/
theorem four_le_runsStateCount {δ p K : ℝ} (hK : 0 < K) (hp_low : 2 / K ≤ p)
    (hp_high : p ≤ 1 - 1 / K) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    4 ≤ runsStateCount δ p K := by
  rw [runsStateCount_def]
  have h1K : 0 < 1 / K := one_div_pos.mpr hK
  have hq0 : 0 < p - 1 / K := sub_one_div_pos_of_two_div_le hK hp_low
  have hp1 : 0 < 1 - p := by linarith
  have hprod_pos : 0 < δ * (p - 1 / K) * (1 - p) := mul_pos (mul_pos hδ0 hq0) hp1
  have hprod_lt : δ * (p - 1 / K) * (1 - p) < 2 := by
    have hq_1p : (p - 1 / K) * (1 - p) < 1 := by nlinarith
    nlinarith
  have hlog : 0 < Real.log (2 / (δ * (p - 1 / K) * (1 - p))) :=
    Real.log_pos ((one_lt_div hprod_pos).mpr (by linarith))
  have harg : 0 < K * (6 * Real.log (2 / (δ * (p - 1 / K) * (1 - p)))) := by positivity
  have hceil : 1 ≤ ⌈K * (6 * Real.log (2 / (δ * (p - 1 / K) * (1 - p))))⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr harg).ne'
  omega

private lemma runsStateCount_params_valid {δ p K : ℝ} (hK : 0 < K) (hp_low : 2 / K ≤ p)
    (hp_high : p ≤ 1 - 1 / K) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let q := p - 1 / K
    0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ q < p ∧ 4 ≤ runsStateCount δ p K := by
  intro q
  have h1K : 0 < 1 / K := one_div_pos.mpr hK
  have hq0 : 0 < q := sub_one_div_pos_of_two_div_le hK hp_low
  have hqp : q < p := by dsimp [q]; linarith
  have hp1 : p < 1 := by linarith
  exact ⟨hq0.trans hqp, hp1, hq0, hqp.trans hp1, hqp,
    four_le_runsStateCount hK hp_low hp_high hδ0 hδ1⟩

/-- Under the hypotheses of Lemma 2, at the threshold $\theta = q = p - 1 / K$, the upper-bound
ratio $\frac{q^{a-1}}{(1-q)^{b-1}}$ is at most $\delta / 2$. -/
theorem runsH0Ratio_le_half_delta {δ p K : ℝ} (hK : 0 < K) (hp_low : 2 / K ≤ p)
    (hp_high : p ≤ 1 - 1 / K) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let q := p - 1 / K
    let N := runsStateCount δ p K
    q ^ (runsOnesTarget N p q - 1) / (1 - q) ^ (runsZerosTarget N p q - 1) ≤ δ / 2 := by
  intro q N
  obtain ⟨hp0, hp1, hq0, hq1, hqp, hN4⟩ := runsStateCount_params_valid hK hp_low hp_high hδ0 hδ1
  have hp1' : 0 < 1 - p := sub_pos.mpr hp1
  have hq1' : 0 < 1 - q := sub_pos.mpr hq1
  set a := runsOnesTarget N p q; set b := runsZerosTarget N p q; set r := runsStartRatio p q
  have ha_approx : (1 - r) * ((N : ℝ) - 3) - 1 / 2 ≤ ((a - 1 : ℕ) : ℝ) := by
    linarith [(abs_le.mp (abs_runsOnesTarget_sub_one_sub_le_half hp0 hp1 hq0 hq1 hN4)).1]
  have hb_approx : ((b - 1 : ℕ) : ℝ) ≤ r * ((N : ℝ) - 3) + 1 / 2 := by
    linarith [(abs_le.mp (abs_runsZerosTarget_sub_one_sub_le_half hp0 hp1 hq0 hq1 hN4)).2]
  have hAq : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hBq : 0 < -Real.log (1 - q) := neg_pos.mpr (Real.log_neg hq1' (sub_lt_self 1 hq0))
  have hsep : (p - q) / 6 ≤ (1 - r) * (-Real.log q) - r * (-Real.log (1 - q)) := by
    linarith [runsStartRatio_log_sep_q hq0 hqp hp1]
  have hN3_ge : K * (6 * Real.log (2 / (δ * q * (1 - p)))) ≤ (N : ℝ) - 3 := by
    have hceil := Nat.le_ceil (K * (6 * Real.log (2 / (δ * q * (1 - p)))))
    have hN_eq : (N : ℝ) - 3 = (⌈K * (6 * Real.log (2 / (δ * q * (1 - p))))⌉₊ : ℝ) := by
      dsimp [N, q]; rw [runsStateCount_def]; push_cast; ring
    linarith
  have hN3_nonneg : 0 ≤ (N : ℝ) - 3 := by
    have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    linarith
  have hmain_ge : Real.log (2 / (δ * q * (1 - p))) ≤
      ((1 - r) * (-Real.log q) - r * (-Real.log (1 - q))) * ((N : ℝ) - 3) := by
    have hpq : p - q = 1 / K := by dsimp [q]; ring
    have h1 : (p - q) / 6 * (K * (6 * Real.log (2 / (δ * q * (1 - p))))) =
        Real.log (2 / (δ * q * (1 - p))) := by rw [hpq]; field_simp [hK.ne']
    calc Real.log (2 / (δ * q * (1 - p)))
        = (p - q) / 6 * (K * (6 * Real.log (2 / (δ * q * (1 - p))))) := h1.symm
      _ ≤ (p - q) / 6 * ((N : ℝ) - 3) := mul_le_mul_of_nonneg_left hN3_ge (by linarith)
      _ ≤ ((1 - r) * (-Real.log q) - r * (-Real.log (1 - q))) * ((N : ℝ) - 3) :=
          mul_le_mul_of_nonneg_right hsep hN3_nonneg
  have hhalf_le : (1 / 2) * (-Real.log q + -Real.log (1 - q)) ≤ -Real.log (q * (1 - p)) := by
    have h2 : -Real.log q + -Real.log (1 - q) = -Real.log (q * (1 - q)) := by
      rw [Real.log_mul hq0.ne' hq1'.ne']; ring
    have h3 : Real.log (q * (1 - p)) ≤ Real.log (q * (1 - q)) :=
      Real.log_le_log (mul_pos hq0 hp1') (mul_le_mul_of_nonneg_left (by linarith) hq0.le)
    linarith
  have hlog_decomp :
      Real.log (2 / (δ * q * (1 - p))) = -Real.log (δ / 2) + -Real.log (q * (1 - p)) := by
    have h1 : 2 / (δ * q * (1 - p)) = (δ / 2)⁻¹ * (q * (1 - p))⁻¹ := by
      field_simp [hδ0.ne', hq0.ne', hp1'.ne']
    rw [h1, Real.log_mul (inv_ne_zero (by positivity)) (inv_ne_zero (by positivity)),
      Real.log_inv, Real.log_inv]
  have hlin : -Real.log (δ / 2) ≤
      ((a - 1 : ℕ) : ℝ) * (-Real.log q) - ((b - 1 : ℕ) : ℝ) * (-Real.log (1 - q)) := by
    have hA := mul_le_mul_of_nonneg_right ha_approx hAq.le
    have hB := mul_le_mul_of_nonneg_right hb_approx hBq.le
    linarith
  have hlog_ratio : Real.log (q ^ (a - 1) / (1 - q) ^ (b - 1)) =
      ((a - 1 : ℕ) : ℝ) * Real.log q - ((b - 1 : ℕ) : ℝ) * Real.log (1 - q) := by
    rw [Real.log_div (pow_pos hq0 _).ne' (pow_pos hq1' _).ne', Real.log_pow, Real.log_pow]
  exact (Real.log_le_log_iff (div_pos (pow_pos hq0 _) (pow_pos hq1' _)) (half_pos hδ0)).mp
    (by rw [hlog_ratio]; linarith)

/-- Under the hypotheses of Lemma 2, at the threshold $\theta = p$, the upper-bound ratio
$\frac{(1-p)^{b-1}}{p^{a-1}}$ is at most $\delta / 2$. -/
theorem runsH1Ratio_le_half_delta {δ p K : ℝ} (hK : 0 < K) (hp_low : 2 / K ≤ p)
    (hp_high : p ≤ 1 - 1 / K) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let q := p - 1 / K
    let N := runsStateCount δ p K
    (1 - p) ^ (runsZerosTarget N p q - 1) / p ^ (runsOnesTarget N p q - 1) ≤ δ / 2 := by
  intro q N
  obtain ⟨hp0, hp1, hq0, hq1, hqp, hN4⟩ := runsStateCount_params_valid hK hp_low hp_high hδ0 hδ1
  have hp1' : 0 < 1 - p := sub_pos.mpr hp1
  set a := runsOnesTarget N p q; set b := runsZerosTarget N p q; set r := runsStartRatio p q
  have ha_approx : ((a - 1 : ℕ) : ℝ) ≤ (1 - r) * ((N : ℝ) - 3) + 1 / 2 := by
    linarith [(abs_le.mp (abs_runsOnesTarget_sub_one_sub_le_half hp0 hp1 hq0 hq1 hN4)).2]
  have hb_approx : r * ((N : ℝ) - 3) - 1 / 2 ≤ ((b - 1 : ℕ) : ℝ) := by
    linarith [(abs_le.mp (abs_runsZerosTarget_sub_one_sub_le_half hp0 hp1 hq0 hq1 hN4)).1]
  have hAp : 0 < -Real.log p := neg_pos.mpr (Real.log_neg hp0 hp1)
  have hBp : 0 < -Real.log (1 - p) := neg_pos.mpr (Real.log_neg hp1' (sub_lt_self 1 hp0))
  have hsep : (p - q) / 6 ≤ r * (-Real.log (1 - p)) - (1 - r) * (-Real.log p) := by
    linarith [runsStartRatio_log_sep_p hq0 hqp hp1]
  have hN3_ge : K * (6 * Real.log (2 / (δ * q * (1 - p)))) ≤ (N : ℝ) - 3 := by
    have hceil := Nat.le_ceil (K * (6 * Real.log (2 / (δ * q * (1 - p)))))
    have hN_eq : (N : ℝ) - 3 = (⌈K * (6 * Real.log (2 / (δ * q * (1 - p))))⌉₊ : ℝ) := by
      dsimp [N, q]; rw [runsStateCount_def]; push_cast; ring
    linarith
  have hN3_nonneg : 0 ≤ (N : ℝ) - 3 := by
    have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    linarith
  have hmain_ge : Real.log (2 / (δ * q * (1 - p))) ≤
      (r * (-Real.log (1 - p)) - (1 - r) * (-Real.log p)) * ((N : ℝ) - 3) := by
    have hpq : p - q = 1 / K := by dsimp [q]; ring
    have h1 : (p - q) / 6 * (K * (6 * Real.log (2 / (δ * q * (1 - p))))) =
        Real.log (2 / (δ * q * (1 - p))) := by rw [hpq]; field_simp [hK.ne']
    calc Real.log (2 / (δ * q * (1 - p)))
        = (p - q) / 6 * (K * (6 * Real.log (2 / (δ * q * (1 - p))))) := h1.symm
      _ ≤ (p - q) / 6 * ((N : ℝ) - 3) := mul_le_mul_of_nonneg_left hN3_ge (by linarith)
      _ ≤ (r * (-Real.log (1 - p)) - (1 - r) * (-Real.log p)) * ((N : ℝ) - 3) :=
          mul_le_mul_of_nonneg_right hsep hN3_nonneg
  have hhalf_le : (1 / 2) * (-Real.log p + -Real.log (1 - p)) ≤ -Real.log (q * (1 - p)) := by
    have h2 : -Real.log p + -Real.log (1 - p) = -Real.log (p * (1 - p)) := by
      rw [Real.log_mul hp0.ne' hp1'.ne']; ring
    have h3 : Real.log (q * (1 - p)) ≤ Real.log (p * (1 - p)) :=
      Real.log_le_log (mul_pos hq0 hp1') (mul_le_mul_of_nonneg_right hqp.le hp1'.le)
    linarith
  have hlog_decomp :
      Real.log (2 / (δ * q * (1 - p))) = -Real.log (δ / 2) + -Real.log (q * (1 - p)) := by
    have h1 : 2 / (δ * q * (1 - p)) = (δ / 2)⁻¹ * (q * (1 - p))⁻¹ := by
      field_simp [hδ0.ne', hq0.ne', hp1'.ne']
    rw [h1, Real.log_mul (inv_ne_zero (by positivity)) (inv_ne_zero (by positivity)),
      Real.log_inv, Real.log_inv]
  have hlin : -Real.log (δ / 2) ≤
      ((b - 1 : ℕ) : ℝ) * (-Real.log (1 - p)) - ((a - 1 : ℕ) : ℝ) * (-Real.log p) := by
    have hB := mul_le_mul_of_nonneg_right hb_approx hBp.le
    have hA := mul_le_mul_of_nonneg_right ha_approx hAp.le
    linarith
  have hlog_ratio : Real.log ((1 - p) ^ (b - 1) / p ^ (a - 1)) =
      ((b - 1 : ℕ) : ℝ) * Real.log (1 - p) - ((a - 1 : ℕ) : ℝ) * Real.log p := by
    rw [Real.log_div (pow_pos hp1' _).ne' (pow_pos hp0 _).ne', Real.log_pow, Real.log_pow]
  exact (Real.log_le_log_iff (div_pos (pow_pos hp1' _) (pow_pos hp0 _)) (half_pos hδ0)).mp
    (by rw [hlog_ratio]; linarith)

/-- For any $\theta \in (0, p - 1/K]$, the probability that
$\mathrm{RUNS}(N(\delta, p, K), p, p - 1/K)$ falsely decides $\mathcal{H}_0$ is at most
$\delta / 2$. -/
theorem runsDecideH0Prob_le_half_delta {δ p K θ : ℝ} (hK : 0 < K) (hp_low : 2 / K ≤ p)
    (hp_high : p ≤ 1 - 1 / K) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hθ0 : 0 < θ) (hθq : θ ≤ p - 1 / K) :
    runsDecideH0Prob (runsStateCount δ p K) p (p - 1 / K) θ ≤ δ / 2 := by
  have h1K : 0 < 1 / K := one_div_pos.mpr hK
  have hq1 : p - 1 / K < 1 := by linarith
  rw [runsDecideH0Prob_def]
  exact (runsAbsorbH0ByLengths_le_div _ _ hθ0 (hθq.trans_lt hq1)).trans
    ((pow_div_one_sub_pow_le_of_le _ _ hθ0 hθq hq1).trans
      (runsH0Ratio_le_half_delta hK hp_low hp_high hδ0 hδ1))

/-- For any $\theta \in [p, 1)$, the probability that
$\mathrm{RUNS}(N(\delta, p, K), p, p - 1/K)$ falsely decides $\mathcal{H}_1$ is at most
$\delta / 2$. -/
theorem runsDecideH1Prob_le_half_delta {δ p K θ : ℝ} (hK : 0 < K) (hp_low : 2 / K ≤ p)
    (hp_high : p ≤ 1 - 1 / K) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hpθ : p ≤ θ) (hθ1 : θ < 1) :
    runsDecideH1Prob (runsStateCount δ p K) p (p - 1 / K) θ ≤ δ / 2 := by
  have hq0 : 0 < p - 1 / K := sub_one_div_pos_of_two_div_le hK hp_low
  have h1K : 0 < 1 / K := one_div_pos.mpr hK
  have hp0 : 0 < p := by linarith
  rw [runsDecideH1Prob_def]
  exact (runsAbsorbH1ByLengths_le_div _ _ (hp0.trans_le hpθ) hθ1).trans
    ((one_sub_pow_div_pow_le_of_le _ _ hp0 hpθ hθ1).trans
      (runsH1Ratio_le_half_delta hK hp_low hp_high hδ0 hδ1))

/-- The worst-case error probability of $\mathrm{RUNS}(N(\delta, p, K), p, p - 1/K)$ is at most
$\delta / 2$. -/
theorem runsErrorProb_le_half_delta {δ p K : ℝ} (hK : 0 < K) (hp_low : 2 / K ≤ p)
    (hp_high : p ≤ 1 - 1 / K) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    runsErrorProb (runsStateCount δ p K) p (p - 1 / K) ≤ δ / 2 := by
  have h1K : 0 < 1 / K := one_div_pos.mpr hK
  have hq0 : 0 < p - 1 / K := sub_one_div_pos_of_two_div_le hK hp_low
  have hp1 : p < 1 := by linarith
  rw [runsErrorProb_def, runsErrorH0_def, runsErrorH1_def, max_le_iff]
  refine ⟨csSup_le ((Set.nonempty_Ioo.mpr hq0).image _) ?_,
    csSup_le ((Set.nonempty_Ioo.mpr hp1).image _) ?_⟩
  · rintro y ⟨θ, ⟨hθ0, hθq⟩, rfl⟩
    exact runsDecideH0Prob_le_half_delta hK hp_low hp_high hδ0 hδ1 hθ0 hθq.le
  · rintro y ⟨θ, ⟨hpθ, hθ1⟩, rfl⟩
    exact runsDecideH1Prob_le_half_delta hK hp_low hp_high hδ0 hδ1 hpθ.le hθ1

/-- For any $K > 0$, $\frac{2}{K} \le p \le 1 - \frac{1}{K}$, $q = p - \frac{1}{K}$, and
$0 < \delta < 1 / 2$, the machine $\mathrm{RUNS}(N(\delta, p, K), p, q)$ achieves worst-case error
probability strictly less than $\delta$. -/
theorem runsErrorProb_lt_of_runsStateCount {δ p K : ℝ} (hK : 0 < K) (hp_low : 2 / K ≤ p)
    (hp_high : p ≤ 1 - 1 / K) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    runsErrorProb (runsStateCount δ p K) p (p - 1 / K) < δ :=
  (runsErrorProb_le_half_delta hK hp_low hp_high hδ0 hδ1).trans_lt (half_lt_self hδ0)

/-- Alias for `runsErrorProb_lt_of_runsStateCount` matching Lemma 2 (`\label{lem:N_eps}`). -/
theorem lem_N_eps {δ p K : ℝ} (hK : 0 < K) (hp_low : 2 / K ≤ p)
    (hp_high : p ≤ 1 - 1 / K) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    runsErrorProb (runsStateCount δ p K) p (p - 1 / K) < δ :=
  runsErrorProb_lt_of_runsStateCount hK hp_low hp_high hδ0 hδ1

/-! ### 2. Endpoint Absorption Identities and Harmonic/Lyapunov Convergence for Testers -/

/-- At $\theta = 0$, `runsDecideH0Prob N p q 0 = 0`. -/
@[simp]
theorem runsDecideH0Prob_zero (N : ℕ) (p q : ℝ) : runsDecideH0Prob N p q 0 = 0 := by
  rw [runsDecideH0Prob_def, runsAbsorbH0ByLengths_zero]

/-- At $\theta = 1$, `runsDecideH1Prob N p q 1 = 0`. -/
@[simp]
theorem runsDecideH1Prob_one (N : ℕ) (p q : ℝ) : runsDecideH1Prob N p q 1 = 0 := by
  rw [runsDecideH1Prob_def, runsAbsorbH1ByLengths_one]

/-- When $p, q \in (0, 1)$ and $N \ge 4$, `runsDecideH1Prob N p q 0 = 1`. -/
theorem runsDecideH1Prob_zero_of_four_le {N : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hN : 4 ≤ N) :
    runsDecideH1Prob N p q 0 = 1 := by
  rw [runsDecideH1Prob_def]
  exact runsAbsorbH1ByLengths_zero_of_one_le (one_le_runsOnesTarget hp0 hp1 hq0 hq1 hN) _

/-- At $\theta = 1$, `runsDecideH0Prob N p q 1 = 1`. -/
theorem runsDecideH0Prob_one (N : ℕ) (p q : ℝ) : runsDecideH0Prob N p q 1 = 1 := by
  rw [runsDecideH0Prob_def]
  exact runsAbsorbH0ByLengths_one_of_one_le _ (one_le_runsZerosTarget N p q)

/-- For $p, q \in (0, 1)$, $N \ge 4$, and any $\theta \in [0, 1]$, the probabilities of deciding
$\mathcal{H}_0$ and $\mathcal{H}_1$ in $\mathrm{RUNS}(N, p, q)$ sum to $1$. -/
theorem runsDecideH0Prob_add_runsDecideH1Prob {N : ℕ} {p q θ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hN : 4 ≤ N)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    runsDecideH0Prob N p q θ + runsDecideH1Prob N p q θ = 1 := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ0'
  · rw [runsDecideH0Prob_zero, runsDecideH1Prob_zero_of_four_le hp0 hp1 hq0 hq1 hN, zero_add]
  · rcases eq_or_lt_of_le hθ1 with rfl | hθ1'
    · rw [runsDecideH0Prob_one, runsDecideH1Prob_one, add_zero]
    · rw [runsDecideH0Prob_def, runsDecideH1Prob_def]
      exact runsAbsorbH0ByLengths_add_runsAbsorbH1ByLengths
        (one_le_runsOnesTarget hp0 hp1 hq0 hq1 hN) (one_le_runsZerosTarget N p q) hθ0' hθ1'

/-- At the initial state $s = f(N, p, q)$ with $p, q \in (0, 1)$, $N \ge 4$, and
$\theta \in [0, 1]$, `1 - runsStateAbsorbH0 N s θ s = runsDecideH1Prob N p q θ`. -/
theorem one_sub_runsStateAbsorbH0_start_eq_runsDecideH1Prob {N : ℕ} {p q θ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hN : 4 ≤ N)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    1 - runsStateAbsorbH0 N (runsStartState N p q) θ (runsStartState N p q) =
      runsDecideH1Prob N p q θ := by
  rw [runsStateAbsorbH0_start (two_le_runsStartState N p q)
    (runsStartState_le_sub_one hp0 hp1 hq0 hq1 hN)]
  have hsum := runsDecideH0Prob_add_runsDecideH1Prob hp0 hp1 hq0 hq1 hN hθ0 hθ1
  rw [runsDecideH0Prob_def, runsOnesTarget_def, runsZerosTarget_def] at hsum
  linarith

/-- For $\theta \in [0, 1]$, `0 ≤ runsDecideH0Prob N p q θ`. -/
theorem runsDecideH0Prob_nonneg_of_mem_Icc (N : ℕ) (p q : ℝ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : 0 ≤ runsDecideH0Prob N p q θ := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ0'
  · simp
  · rcases eq_or_lt_of_le hθ1 with rfl | hθ1'
    · rw [runsDecideH0Prob_one]; exact zero_le_one
    · rw [runsDecideH0Prob_def]; exact runsAbsorbH0ByLengths_nonneg _ _ hθ0' hθ1'

/-- For $p, q \in (0, 1)$, $N \ge 4$, and $\theta \in [0, 1]$, `0 ≤ runsDecideH1Prob N p q θ`. -/
theorem runsDecideH1Prob_nonneg_of_mem_Icc {N : ℕ} {p q θ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hN : 4 ≤ N)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : 0 ≤ runsDecideH1Prob N p q θ := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ0'
  · rw [runsDecideH1Prob_zero_of_four_le hp0 hp1 hq0 hq1 hN]; exact zero_le_one
  · rcases eq_or_lt_of_le hθ1 with rfl | hθ1'
    · simp
    · rw [runsDecideH1Prob_def]; exact runsAbsorbH1ByLengths_nonneg _ _ hθ0' hθ1'

/-- For $p, q \in (0, 1)$, $N \ge 4$, and $\theta \in [0, 1]$, `runsDecideH0Prob N p q θ ≤ 1`. -/
theorem runsDecideH0Prob_le_one_of_mem_Icc {N : ℕ} {p q θ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hN : 4 ≤ N)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : runsDecideH0Prob N p q θ ≤ 1 := by
  have hsum := runsDecideH0Prob_add_runsDecideH1Prob hp0 hp1 hq0 hq1 hN hθ0 hθ1
  have h1 := runsDecideH1Prob_nonneg_of_mem_Icc hp0 hp1 hq0 hq1 hN hθ0 hθ1
  linarith

/-- For $p, q \in (0, 1)$, $N \ge 4$, and $\theta \in [0, 1]$, `runsDecideH1Prob N p q θ ≤ 1`. -/
theorem runsDecideH1Prob_le_one_of_mem_Icc {N : ℕ} {p q θ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hN : 4 ≤ N)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : runsDecideH1Prob N p q θ ≤ 1 := by
  have hsum := runsDecideH0Prob_add_runsDecideH1Prob hp0 hp1 hq0 hq1 hN hθ0 hθ1
  have h0 := runsDecideH0Prob_nonneg_of_mem_Icc N p q hθ0 hθ1
  linarith

/-- Endpoint extension of `runsDecideH0Prob_le_half_delta` to $0 \le \theta \le p - 1/K$. -/
theorem runsDecideH0Prob_le_half_delta_of_nonneg {δ p K θ : ℝ}
    (hK : 0 < K) (hp_low : 2 / K ≤ p) (hp_high : p ≤ 1 - 1 / K)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hθ0 : 0 ≤ θ) (hθq : θ ≤ p - 1 / K) :
    runsDecideH0Prob (runsStateCount δ p K) p (p - 1 / K) θ ≤ δ / 2 := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ0'
  · rw [runsDecideH0Prob_zero]; positivity
  · exact runsDecideH0Prob_le_half_delta hK hp_low hp_high hδ0 hδ1 hθ0' hθq

/-- Endpoint extension of `runsDecideH1Prob_le_half_delta` to $p \le \theta \le 1$. -/
theorem runsDecideH1Prob_le_half_delta_of_le_one {δ p K θ : ℝ}
    (hK : 0 < K) (hp_low : 2 / K ≤ p) (hp_high : p ≤ 1 - 1 / K)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hpθ : p ≤ θ) (hθ1 : θ ≤ 1) :
    runsDecideH1Prob (runsStateCount δ p K) p (p - 1 / K) θ ≤ δ / 2 := by
  rcases eq_or_lt_of_le hθ1 with rfl | hθ1'
  · rw [runsDecideH1Prob_one]; positivity
  · exact runsDecideH1Prob_le_half_delta hK hp_low hp_high hδ0 hδ1 hpθ hθ1'

/-- One-step expectation of a state function `f` under `T.inducedMatrix p`. -/
theorem DetUniformityTester.sum_inducedMatrix_mul {S n : ℕ} (T : DetUniformityTester S n)
    (p : Fin n → ℝ) (f : Fin S → ℝ) (i : Fin S) :
    ∑ j : Fin S, T.inducedMatrix p i j * f j = ∑ m : Fin n, p m * f (T.step i m) := by
  simp only [DetUniformityTester.inducedMatrix_def, RandUniformityTester.inducedMatrix_apply,
    DetUniformityTester.toRandTester_transProb, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [mul_comm (p m)]

/-- Multi-step recursion for the expectation of a state function `f` under
`T.inducedMatrix p ^ (t + 1)`. -/
theorem DetUniformityTester.sum_pow_succ_inducedMatrix_mul {S n : ℕ}
    (T : DetUniformityTester S n) (p : Fin n → ℝ) (f : Fin S → ℝ) (s : Fin S) (t : ℕ) :
    ∑ j : Fin S, (T.inducedMatrix p ^ (t + 1)) s j * f j =
      ∑ i : Fin S, (T.inducedMatrix p ^ t) s i * (∑ m : Fin n, p m * f (T.step i m)) := by
  simp only [pow_succ, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← T.sum_inducedMatrix_mul p f i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Multi-step harmonic invariance: if `f` is harmonic for `T.step` under `p`, then its expectation
under `T.inducedMatrix p ^ t` starting from `s` equals `f s` for all `t`. -/
theorem DetUniformityTester.sum_pow_inducedMatrix_mul_of_harmonic {S n : ℕ}
    (T : DetUniformityTester S n) (p : Fin n → ℝ) (f : Fin S → ℝ)
    (hf : ∀ i : Fin S, ∑ m : Fin n, p m * f (T.step i m) = f i) (s : Fin S) :
    ∀ t : ℕ, ∑ j : Fin S, (T.inducedMatrix p ^ t) s j * f j = f s
  | 0 => by simp [Matrix.one_apply]
  | t + 1 => by
    rw [T.sum_pow_succ_inducedMatrix_mul p f s t]
    simp_rw [hf]
    exact T.sum_pow_inducedMatrix_mul_of_harmonic p f hf s t

/-- If `T.toRandTester.cesaroDecisionProb p false N` converges to `L` as `N → ∞`, then the
asymptotic decision probabilities for `false` and `true` are `L` and `1 - L`. -/
theorem DetUniformityTester.asymptoticDecisionProb_of_tendsto_false {S n : ℕ}
    (T : DetUniformityTester S n) {p : Fin n → ℝ} (hp : IsProbDist p) {L : ℝ}
    (hlim : Filter.Tendsto (fun N : ℕ ↦ T.toRandTester.cesaroDecisionProb p false N)
      Filter.atTop (nhds L)) :
    T.toRandTester.asymptoticDecisionProb p false = L ∧
      T.toRandTester.asymptoticDecisionProb p true = 1 - L := by
  refine ⟨by rw [RandUniformityTester.asymptoticDecisionProb_def]; exact hlim.limUnder_eq, ?_⟩
  have htrue : Filter.Tendsto (fun N : ℕ ↦ T.toRandTester.cesaroDecisionProb p true N)
      Filter.atTop (nhds (1 - L)) := by
    refine (tendsto_const_nhds.sub hlim).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [RandUniformityTester.cesaroDecisionProb_def, RandUniformityTester.cesaroDecisionProb_def]
    have hcard : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
    have hsum : ∑ t ∈ Finset.Icc 1 N,
        (T.toRandTester.stepDecisionProb p true t +
          T.toRandTester.stepDecisionProb p false t) = (N : ℝ) := by
      simp_rw [T.toRandTester.stepDecisionProb_true_add_stepDecisionProb_false hp]
      rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    rw [Finset.sum_add_distrib] at hsum
    calc 1 - 1 / (N : ℝ) * ∑ t ∈ Finset.Icc 1 N, T.toRandTester.stepDecisionProb p false t
        = (1 / (N : ℝ)) * ((N : ℝ) -
            ∑ t ∈ Finset.Icc 1 N, T.toRandTester.stepDecisionProb p false t) := by
          field_simp [hN0]
      _ = 1 / (N : ℝ) * ∑ t ∈ Finset.Icc 1 N, T.toRandTester.stepDecisionProb p true t := by
          rw [← hsum, add_sub_cancel_right]
  rw [RandUniformityTester.asymptoticDecisionProb_def]
  exact htrue.limUnder_eq

/-- If a nonnegative harmonic function `g` vanishes at `T.sInit` and is at least `1` on all states
where `T.decide i = false`, then `T.toRandTester.asymptoticDecisionProb p false = 0` and
`T.toRandTester.asymptoticDecisionProb p true = 1`. -/
theorem DetUniformityTester.asymptoticDecisionProb_eq_zero_of_harmonic_upper {S n : ℕ}
    (T : DetUniformityTester S n) {p : Fin n → ℝ} (hp : IsProbDist p) (g : Fin S → ℝ)
    (hg_harm : ∀ i : Fin S, ∑ m : Fin n, p m * g (T.step i m) = g i)
    (hg_init : g T.sInit = 0) (hg_nonneg : ∀ i : Fin S, 0 ≤ g i)
    (hg_false : ∀ i : Fin S, T.decide i = false → 1 ≤ g i) :
    T.toRandTester.asymptoticDecisionProb p false = 0 ∧
      T.toRandTester.asymptoticDecisionProb p true = 1 := by
  have hstep_zero (t : ℕ) : T.toRandTester.stepDecisionProb p false t = 0 := by
    have hPt := T.toRandTester.isStochasticMatrix_inducedMatrix_pow hp t
    have h0 : 0 ≤ T.toRandTester.stepDecisionProb p false t :=
      T.toRandTester.stepDecisionProb_nonneg hp false t
    have hle : T.toRandTester.stepDecisionProb p false t ≤
        ∑ j : Fin S, (T.inducedMatrix p ^ t) T.sInit j * g j := by
      rw [RandUniformityTester.stepDecisionProb_def]
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin S ↦ T.toRandTester.decide j = false),
            (T.toRandTester.inducedMatrix p ^ t) T.toRandTester.sInit j
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin S ↦ T.toRandTester.decide j = false),
            (T.inducedMatrix p ^ t) T.sInit j * g j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hdec : T.decide j = false := by
              simpa [DetUniformityTester.toRandTester_decide] using (Finset.mem_filter.mp hj).2
            rw [DetUniformityTester.inducedMatrix_def, ← DetUniformityTester.toRandTester_sInit]
            exact le_mul_of_one_le_right (hPt.nonneg T.toRandTester.sInit j) (hg_false j hdec)
        _ ≤ ∑ j : Fin S, (T.inducedMatrix p ^ t) T.sInit j * g j :=
            Finset.sum_le_univ_sum_of_nonneg fun j ↦ by
              rw [DetUniformityTester.inducedMatrix_def, ← DetUniformityTester.toRandTester_sInit]
              exact mul_nonneg (hPt.nonneg T.toRandTester.sInit j) (hg_nonneg j)
    rw [T.sum_pow_inducedMatrix_mul_of_harmonic p g hg_harm T.sInit t, hg_init] at hle
    linarith
  have hces : (fun N : ℕ ↦ T.toRandTester.cesaroDecisionProb p false N) = fun _ ↦ 0 := by
    ext N; simp [RandUniformityTester.cesaroDecisionProb_def, hstep_zero]
  have hlim : Filter.Tendsto (fun N : ℕ ↦ T.toRandTester.cesaroDecisionProb p false N)
      Filter.atTop (nhds 0) := by rw [hces]; exact tendsto_const_nhds
  have hres := T.asymptoticDecisionProb_of_tendsto_false hp hlim
  rwa [sub_zero] at hres

/-- **Harmonic and Lyapunov Absorption Convergence Theorem**: if `h : Fin S → ℝ` is harmonic for
`T` under `p`, `IsAbs : Fin S → Prop` is a set of absorbing states on which `h` equals the
indicator of `T.decide i = false`, and iterating `fun x ↦ T.step x m₀` (for some symbol `m₀` with
`0 < p m₀`) `K` times from any state reaches `IsAbs`, then the asymptotic decision probabilities
of `T` under `p` are `h T.sInit` (for `false`) and `1 - h T.sInit` (for `true`). -/
theorem DetUniformityTester.asymptoticDecisionProb_eq_of_harmonic {S n : ℕ}
    (T : DetUniformityTester S n) {p : Fin n → ℝ} (hp : IsProbDist p) (h : Fin S → ℝ)
    (hh_harm : ∀ i : Fin S, ∑ m : Fin n, p m * h (T.step i m) = h i)
    (IsAbs : Fin S → Prop)
    (habs_step : ∀ i : Fin S, IsAbs i → ∀ m : Fin n, T.step i m = i)
    (habs_val : ∀ i : Fin S, IsAbs i → h i = if T.decide i = false then 1 else 0)
    {m₀ : Fin n} (hp0 : 0 < p m₀) {K : ℕ}
    (hreach : ∀ i : Fin S, IsAbs ((fun x ↦ T.step x m₀)^[K] i)) :
    T.toRandTester.asymptoticDecisionProb p false = h T.sInit ∧
      T.toRandTester.asymptoticDecisionProb p true = 1 - h T.sInit := by
  classical
  let step0 : Fin S → Fin S := fun x ↦ T.step x m₀
  let r : ℝ := p m₀
  let c : ℝ := r ^ (K + 1)
  have hc_pos : 0 < c := pow_pos hp0 (K + 1)
  let Φ : Fin S → ℝ := fun i ↦
    ∑ k ∈ Finset.range (K + 1), if IsAbs ((step0^[k]) i) then r ^ k else 0
  let B₀ : ℝ := ∑ k ∈ Finset.range (K + 1), r ^ k
  have hΦ_nonneg (i : Fin S) : 0 ≤ Φ i :=
    Finset.sum_nonneg fun k _ ↦ by split_ifs <;> positivity
  have hΦ_le (i : Fin S) : Φ i ≤ B₀ :=
    Finset.sum_le_sum fun k _ ↦ by split_ifs <;> [exact le_rfl; positivity]
  have hΦ_drift (i : Fin S) :
      Φ i + (if IsAbs i then 0 else c) ≤ ∑ m : Fin n, p m * Φ (T.step i m) := by
    by_cases hi : IsAbs i
    · simp only [hi, ↓reduceIte, add_zero]
      have hconst (m : Fin n) : T.step i m = i := habs_step i hi m
      simp_rw [hconst, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
      exact le_rfl
    · simp only [hi, ↓reduceIte]
      have hsingle : r * Φ (step0 i) ≤ ∑ m : Fin n, p m * Φ (T.step i m) :=
        Finset.single_le_sum (f := fun m : Fin n ↦ p m * Φ (T.step i m))
          (fun m _ ↦ mul_nonneg (hp.nonneg m) (hΦ_nonneg _)) (Finset.mem_univ m₀)
      have hshift : r * Φ (step0 i) = Φ i + c := by
        dsimp [Φ, c]
        rw [Finset.mul_sum]
        have hterm (k : ℕ) :
            r * (if IsAbs ((step0^[k]) (step0 i)) then r ^ k else 0) =
              if IsAbs ((step0^[k]) (step0 i)) then r ^ (k + 1) else 0 := by
          split_ifs <;> [exact (pow_succ' r k).symm; ring]
        simp_rw [hterm]
        rw [Finset.sum_range_succ, Finset.sum_range_succ' _ K]
        have hK1 : IsAbs ((step0^[K]) (step0 i)) := hreach (step0 i)
        simp only [hi, hK1, ↓reduceIte, Function.iterate_succ, Function.comp_apply,
          Function.iterate_zero, id_eq, add_zero]
        congr!
      linarith
  have hPt_stoch (t : ℕ) : IsStochasticMatrix (T.inducedMatrix p ^ t) := by
    rw [DetUniformityTester.inducedMatrix_def]
    exact T.toRandTester.isStochasticMatrix_inducedMatrix_pow hp t
  let E : ℕ → ℝ := fun t ↦ ∑ j : Fin S, (T.inducedMatrix p ^ t) T.sInit j * Φ j
  let D : ℕ → ℝ := fun t ↦
    ∑ j : Fin S, (T.inducedMatrix p ^ t) T.sInit j * (if IsAbs j then 0 else 1)
  have hD_nonneg (t : ℕ) : 0 ≤ D t :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg ((hPt_stoch t).nonneg T.sInit j) (by split_ifs <;> norm_num)
  have hE_nonneg (t : ℕ) : 0 ≤ E t :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg ((hPt_stoch t).nonneg T.sInit j) (hΦ_nonneg j)
  have hE_le (t : ℕ) : E t ≤ B₀ := by
    calc E t ≤ ∑ j : Fin S, (T.inducedMatrix p ^ t) T.sInit j * B₀ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hΦ_le j) ((hPt_stoch t).nonneg T.sInit j)
      _ = (∑ j : Fin S, (T.inducedMatrix p ^ t) T.sInit j) * B₀ := (Finset.sum_mul ..).symm
      _ = B₀ := by rw [(hPt_stoch t).row_sum T.sInit, one_mul]
  have hED_step (t : ℕ) : E t + c * D t ≤ E (t + 1) := by
    dsimp [E, D]
    rw [T.sum_pow_succ_inducedMatrix_mul p Φ T.sInit t, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : (T.inducedMatrix p ^ t) T.sInit i * Φ i +
        c * ((T.inducedMatrix p ^ t) T.sInit i * (if IsAbs i then 0 else 1)) =
        (T.inducedMatrix p ^ t) T.sInit i * (Φ i + (if IsAbs i then 0 else c)) := by
      split_ifs <;> ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (hΦ_drift i) ((hPt_stoch t).nonneg T.sInit i)
  have hsum_range (M : ℕ) : E 0 + c * ∑ t ∈ Finset.range M, D t ≤ E M := by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, mul_add]; linarith [ih, hED_step M]
  have hsum_Icc (N : ℕ) : ∑ t ∈ Finset.Icc 1 N, D t ≤ B₀ / c := by
    rw [le_div_iff₀' hc_pos]
    have hsub : Finset.Icc 1 N ⊆ Finset.range (N + 1) := fun t ht ↦ by
      rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
    have hle1 : ∑ t ∈ Finset.Icc 1 N, D t ≤ ∑ t ∈ Finset.range (N + 1), D t :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ hD_nonneg t
    have hle2 := mul_le_mul_of_nonneg_left hle1 hc_pos.le
    linarith [hsum_range (N + 1), hE_nonneg 0, hE_le (N + 1)]
  let Mh : ℝ := 1 + ∑ k : Fin S, |h k|
  have hMh_nonneg : 0 ≤ Mh :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)
  have hpoint_diff (j : Fin S) :
      |(if T.decide j = false then (1 : ℝ) else 0) - h j| ≤
        Mh * (if IsAbs j then 0 else 1) := by
    by_cases hj : IsAbs j
    · simp [hj, habs_val j hj]
    · simp only [hj, ↓reduceIte, mul_one]
      have h1 := abs_sub (if T.decide j = false then (1 : ℝ) else 0) (h j)
      have h2 : |(if T.decide j = false then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      have h3 : |h j| ≤ ∑ k : Fin S, |h k| :=
        Finset.single_le_sum (f := fun k : Fin S ↦ |h k|) (fun k _ ↦ abs_nonneg _)
          (Finset.mem_univ j)
      dsimp [Mh]; linarith
  have hstep_diff (t : ℕ) :
      |T.toRandTester.stepDecisionProb p false t - h T.sInit| ≤ Mh * D t := by
    have hharm_t := T.sum_pow_inducedMatrix_mul_of_harmonic p h hh_harm T.sInit t
    have hstep_eq : T.toRandTester.stepDecisionProb p false t =
        ∑ j : Fin S, (T.inducedMatrix p ^ t) T.sInit j *
          (if T.decide j = false then 1 else 0) := by
      rw [RandUniformityTester.stepDecisionProb_def, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [DetUniformityTester.toRandTester_decide, DetUniformityTester.toRandTester_sInit,
        ← DetUniformityTester.inducedMatrix_def]
      split_ifs <;> ring
    rw [hstep_eq, ← hharm_t, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin S, ((T.inducedMatrix p ^ t) T.sInit j *
            (if T.decide j = false then 1 else 0) - (T.inducedMatrix p ^ t) T.sInit j * h j)|
        ≤ ∑ j : Fin S, |(T.inducedMatrix p ^ t) T.sInit j *
            ((if T.decide j = false then 1 else 0) - h j)| := by
          simp_rw [← mul_sub]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin S, (T.inducedMatrix p ^ t) T.sInit j *
            (Mh * (if IsAbs j then 0 else 1)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ((hPt_stoch t).nonneg T.sInit j)]
          exact mul_le_mul_of_nonneg_left (hpoint_diff j) ((hPt_stoch t).nonneg T.sInit j)
      _ = Mh * D t := by
          dsimp [D]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hces_diff {N : ℕ} (hN : 1 ≤ N) :
      |T.toRandTester.cesaroDecisionProb p false N - h T.sInit| ≤
        (Mh * (B₀ / c)) * (1 / (N : ℝ)) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcard_nat : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
    have hcard : ∑ _t ∈ Finset.Icc 1 N, h T.sInit = (N : ℝ) * h T.sInit := by
      rw [Finset.sum_const, hcard_nat, nsmul_eq_mul]
    have hrew : T.toRandTester.cesaroDecisionProb p false N - h T.sInit =
        (1 / (N : ℝ)) * ∑ t ∈ Finset.Icc 1 N,
          (T.toRandTester.stepDecisionProb p false t - h T.sInit) := by
      rw [RandUniformityTester.cesaroDecisionProb_def, Finset.sum_sub_distrib, hcard]
      field_simp [hN_pos.ne']
    rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr hN_pos)]
    have hsum_abs :
        |∑ t ∈ Finset.Icc 1 N, (T.toRandTester.stepDecisionProb p false t - h T.sInit)| ≤
          Mh * (B₀ / c) := by
      calc |∑ t ∈ Finset.Icc 1 N, (T.toRandTester.stepDecisionProb p false t - h T.sInit)|
          ≤ ∑ t ∈ Finset.Icc 1 N, |T.toRandTester.stepDecisionProb p false t - h T.sInit| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ Finset.Icc 1 N, Mh * D t := Finset.sum_le_sum fun t _ ↦ hstep_diff t
        _ = Mh * ∑ t ∈ Finset.Icc 1 N, D t := (Finset.mul_sum ..).symm
        _ ≤ Mh * (B₀ / c) := mul_le_mul_of_nonneg_left (hsum_Icc N) hMh_nonneg
    calc 1 / (N : ℝ) *
          |∑ t ∈ Finset.Icc 1 N, (T.toRandTester.stepDecisionProb p false t - h T.sInit)|
        ≤ 1 / (N : ℝ) * (Mh * (B₀ / c)) := mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ = (Mh * (B₀ / c)) * (1 / (N : ℝ)) := by ring
  have hlim_sub : Filter.Tendsto
      (fun N : ℕ ↦ T.toRandTester.cesaroDecisionProb p false N - h T.sInit)
      Filter.atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hupper : Filter.Tendsto (fun N : ℕ ↦ (Mh * (B₀ / c)) * (1 / (N : ℝ)))
        Filter.atTop (nhds 0) := by
      have h0 := (tendsto_const_nhds (x := Mh * (B₀ / c))).mul tendsto_one_div_atTop_nhds_zero_nat
      rwa [mul_zero] at h0
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    simpa [Real.norm_eq_abs] using hces_diff hN
  have hlim : Filter.Tendsto (fun N : ℕ ↦ T.toRandTester.cesaroDecisionProb p false N)
      Filter.atTop (nhds (h T.sInit)) := by
    simpa using hlim_sub.add (tendsto_const_nhds (x := h T.sInit))
  exact T.asymptoticDecisionProb_of_tendsto_false hp hlim

/-! ### 3. Operational Automaton Link for $\mathrm{RUNS}(N, p, q)$ (Definition 1 & Lemma 2) -/

/-- Bernoulli($\theta$) probability distribution on $\mathrm{Fin}\,2$, assigning $1 - \theta$ to
symbol $0$ (bit `false`) and $\theta$ to symbol $1$ (bit `true`). -/
def bernDist (θ : ℝ) : Fin 2 → ℝ :=
  fun m ↦ if m = 0 then 1 - θ else θ

/-- Unfolding formula for `bernDist`. -/
theorem bernDist_def (θ : ℝ) : bernDist θ = fun m : Fin 2 ↦ if m = 0 then 1 - θ else θ := by rfl

/-- Evaluation of `bernDist θ` at symbol `0`. -/
@[simp, grind =]
theorem bernDist_zero (θ : ℝ) : bernDist θ 0 = 1 - θ := by rfl

/-- Evaluation of `bernDist θ` at symbol `1`. -/
@[simp, grind =]
theorem bernDist_one (θ : ℝ) : bernDist θ 1 = θ := by rfl

/-- For $\theta \in [0, 1]$, `bernDist θ` is a probability distribution on $\mathrm{Fin}\,2$. -/
theorem isProbDist_bernDist {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : IsProbDist (bernDist θ) := by
  rw [isProbDist_iff]
  refine ⟨fun m ↦ by fin_cases m <;> [simpa using sub_nonneg.mpr hθ1; exact hθ0], ?_⟩
  rw [Fin.sum_univ_two, bernDist_zero, bernDist_one]; ring

/-- The deterministic $N$-state runs machine $\mathrm{RUNS}(N, p, q)$ of Definition 1 and Figure 1
packaged as a `DetUniformityTester N 2`: initial state $s = f(N, p, q)$, transitions given by
`runsStepFin` on input bit `m = 1`, deciding $\mathcal{H}_0$ (`false`) at absorbing state $N$
(`s.val = N - 1`) and $\mathcal{H}_1$ (`true`) otherwise (including absorbing state $1$,
`s.val = 0`). -/
noncomputable def runsTester (N : ℕ) [NeZero N] (p q : ℝ) : DetUniformityTester N 2 where
  sInit := ⟨min (runsStartState N p q - 1) (N - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one)⟩
  step s m := runsStepFin N (runsStartState N p q) s (decide (m = 1))
  decide s := decide (s.val ≠ N - 1)

/-- Unfolding formula for `runsTester`. -/
theorem runsTester_def (N : ℕ) [NeZero N] (p q : ℝ) :
    runsTester N p q =
      { sInit := ⟨min (runsStartState N p q - 1) (N - 1),
          Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one)⟩
        step := fun s m ↦ runsStepFin N (runsStartState N p q) s (decide (m = 1))
        decide := fun s ↦ decide (s.val ≠ N - 1) } := by rfl

@[simp]
theorem runsTester_step (N : ℕ) [NeZero N] (p q : ℝ) (s : Fin N) (m : Fin 2) :
    (runsTester N p q).step s m = runsStepFin N (runsStartState N p q) s (decide (m = 1)) := by rfl

@[simp]
theorem runsTester_decide (N : ℕ) [NeZero N] (p q : ℝ) (s : Fin N) :
    (runsTester N p q).decide s = decide (s.val ≠ N - 1) := by rfl

private theorem runsTester_step_true_reach {N : ℕ} [NeZero N] {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hN : 4 ≤ N) :
    ∀ k : ℕ, ∀ i : Fin N, N - (i.val + 1) ≤ k →
      let x := ((fun s ↦ (runsTester N p q).step s 1)^[k] i).val
      x = 0 ∨ x = N - 1 := by
  have hs1 : 2 ≤ runsStartState N p q := two_le_runsStartState N p q
  have hs2 : runsStartState N p q ≤ N - 1 := runsStartState_le_sub_one hp0 hp1 hq0 hq1 hN
  intro k; induction k with
  | zero =>
    intro i hi; dsimp; have := i.isLt; omega
  | succ k ih =>
    intro i hi
    by_cases h0 : i.val = 0
    · have hfix : (runsTester N p q).step i 1 = i := by
        ext; have h := runsStepFin_val_add_one hs1 hs2 i true
        simp only [runsTester_step, decide_true]; rw [h0] at h ⊢
        simp only [zero_add, runsStepNat_one] at h; omega
      rw [Function.iterate_fixed hfix]; left; exact h0
    · by_cases htop : i.val = N - 1
      · have hfix : (runsTester N p q).step i 1 = i := by
          ext; have h := runsStepFin_val_add_one hs1 hs2 i true
          simp only [runsTester_step, decide_true]; rw [htop] at h ⊢
          rw [show N - 1 + 1 = N by omega, runsStepNat_self_of_two_le (by omega)] at h; omega
        rw [Function.iterate_fixed hfix]; right; exact htop
      · rw [Function.iterate_succ_apply]
        have hgt := runsStepNat_true_gt hs2 (by omega : 1 < i.val + 1) (by have := i.isLt; omega)
        have hval := runsStepFin_val_add_one hs1 hs2 i true
        simp only [runsTester_step, decide_true]
        exact ih (runsStepFin N (runsStartState N p q) i true) (by omega)

private theorem runsTester_step_false_reach {N : ℕ} [NeZero N] {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hN : 4 ≤ N) :
    ∀ k : ℕ, ∀ i : Fin N, i.val ≤ k →
      let x := ((fun s ↦ (runsTester N p q).step s 0)^[k] i).val
      x = 0 ∨ x = N - 1 := by
  have hs1 : 2 ≤ runsStartState N p q := two_le_runsStartState N p q
  have hs2 : runsStartState N p q ≤ N - 1 := runsStartState_le_sub_one hp0 hp1 hq0 hq1 hN
  intro k; induction k with
  | zero =>
    intro i hi; dsimp; omega
  | succ k ih =>
    intro i hi
    by_cases h0 : i.val = 0
    · have hfix : (runsTester N p q).step i 0 = i := by
        ext; have h := runsStepFin_val_add_one hs1 hs2 i false
        simp only [runsTester_step, Fin.zero_ne_one, decide_false]; rw [h0] at h ⊢
        simp only [zero_add, runsStepNat_one] at h; omega
      rw [Function.iterate_fixed hfix]; left; exact h0
    · by_cases htop : i.val = N - 1
      · have hfix : (runsTester N p q).step i 0 = i := by
          ext; have h := runsStepFin_val_add_one hs1 hs2 i false
          simp only [runsTester_step, Fin.zero_ne_one, decide_false]; rw [htop] at h ⊢
          rw [show N - 1 + 1 = N by omega, runsStepNat_self_of_two_le (by omega)] at h; omega
        rw [Function.iterate_fixed hfix]; right; exact htop
      · rw [Function.iterate_succ_apply]
        have hlt := runsStepNat_false_lt_self (N := N) hs1 (by omega : 1 < i.val + 1)
          (by have := i.isLt; omega)
        have hval := runsStepFin_val_add_one hs1 hs2 i false
        simp only [runsTester_step, Fin.zero_ne_one, decide_false]
        exact ih (runsStepFin N (runsStartState N p q) i false) (by omega)

/-- **Operational Markov-Chain Link for Definition 1 ($\mathrm{RUNS}(N, p, q)$)**:
for $p, q \in (0, 1)$, $N \ge 4$, and every $\theta \in [0, 1]$, the asymptotic Cesàro decision
probabilities of the $N$-state finite-state automaton `runsTester N p q` under i.i.d.
$\mathrm{Bern}(\theta)$ inputs equal `runsDecideH0Prob N p q θ` (for $\mathcal{H}_0$, `false`)
and `runsDecideH1Prob N p q θ` (for $\mathcal{H}_1$, `true`). -/
theorem runsTester_asymptoticDecisionProb_eq {N : ℕ} [NeZero N] {p q θ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hN : 4 ≤ N)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (runsTester N p q).toRandTester.asymptoticDecisionProb (bernDist θ) false =
        runsDecideH0Prob N p q θ ∧
      (runsTester N p q).toRandTester.asymptoticDecisionProb (bernDist θ) true =
        runsDecideH1Prob N p q θ := by
  have hs1 : 2 ≤ runsStartState N p q := two_le_runsStartState N p q
  have hs2 : runsStartState N p q ≤ N - 1 := runsStartState_le_sub_one hp0 hp1 hq0 hq1 hN
  let h : Fin N → ℝ := fun i ↦ runsStateAbsorbH0 N (runsStartState N p q) θ (i.val + 1)
  have hh_harm : ∀ i : Fin N, ∑ m : Fin 2, bernDist θ m * h ((runsTester N p q).step i m) = h i :=
    fun i ↦ by
      rw [Fin.sum_univ_two, bernDist_zero, bernDist_one]
      simp only [h, runsTester_step, Fin.zero_ne_one, decide_false, decide_true,
        runsStepFin_val_add_one hs1 hs2]
      linarith [runsStateAbsorbH0_harmonic_all hs1 hs2 (i.val + 1) hθ0 hθ1]
  let IsAbs : Fin N → Prop := fun i ↦ i.val = 0 ∨ i.val = N - 1
  have habs_step : ∀ i : Fin N, IsAbs i → ∀ m : Fin 2, (runsTester N p q).step i m = i := by
    intro i hi m; ext
    have hval := runsStepFin_val_add_one hs1 hs2 i (decide (m = 1))
    simp only [runsTester_step]
    rcases hi with h0 | htop
    · rw [h0, zero_add, runsStepNat_one] at hval; omega
    · rw [htop, show N - 1 + 1 = N by omega, runsStepNat_self_of_two_le (by omega)] at hval; omega
  have habs_val : ∀ i : Fin N, IsAbs i →
      h i = if (runsTester N p q).decide i = false then 1 else 0 := by
    intro i hi; dsimp [h]; rw [runsTester_decide]
    rcases hi with h0 | htop
    · rw [h0, zero_add, runsStateAbsorbH0_one]; simp [show (0 : ℕ) ≠ N - 1 by omega]
    · rw [htop, show N - 1 + 1 = N by omega, runsStateAbsorbH0_self_of_two_le (by omega)]; simp
  have hinit : h (runsTester N p q).sInit = runsDecideH0Prob N p q θ := by
    dsimp [h, runsTester]
    rw [show min (runsStartState N p q - 1) (N - 1) + 1 = runsStartState N p q by omega,
      runsStateAbsorbH0_start hs1 hs2, runsDecideH0Prob_def, runsOnesTarget_def,
      runsZerosTarget_def]
  have hcompl : 1 - runsDecideH0Prob N p q θ = runsDecideH1Prob N p q θ := by
    linarith [runsDecideH0Prob_add_runsDecideH1Prob hp0 hp1 hq0 hq1 hN hθ0 hθ1]
  have hres : (runsTester N p q).toRandTester.asymptoticDecisionProb (bernDist θ) false =
        h (runsTester N p q).sInit ∧
      (runsTester N p q).toRandTester.asymptoticDecisionProb (bernDist θ) true =
        1 - h (runsTester N p q).sInit := by
    rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
    · exact (runsTester N p q).asymptoticDecisionProb_eq_of_harmonic
        (isProbDist_bernDist le_rfl hθ1) h hh_harm IsAbs habs_step habs_val
        (m₀ := 0) (by simp) (K := N)
        (fun i ↦ runsTester_step_false_reach hp0 hp1 hq0 hq1 hN N i (by have := i.isLt; omega))
    · exact (runsTester N p q).asymptoticDecisionProb_eq_of_harmonic
        (isProbDist_bernDist hθ0 hθ1) h hh_harm IsAbs habs_step habs_val
        (m₀ := 1) (by simpa using hθ_pos) (K := N)
        (fun i ↦ runsTester_step_true_reach hp0 hp1 hq0 hq1 hN N i (by omega))
  rw [hinit, hcompl] at hres; exact hres

/-- Operational identity for the worst-case Type-I error $p^0_1$ of `runsTester N p q`. -/
theorem runsErrorH0_eq_runsTester {N : ℕ} [NeZero N] {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hN : 4 ≤ N) :
    runsErrorH0 N p q =
      sSup ((fun θ ↦ (runsTester N p q).toRandTester.asymptoticDecisionProb (bernDist θ) false) ''
        Set.Ioo 0 q) := by
  rw [runsErrorH0_def]; congr 1; ext y; constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨θ, hθ, (runsTester_asymptoticDecisionProb_eq hp0 hp1 hq0 hq1 hN hθ.1.le
      (hθ.2.trans hq1).le).1⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨θ, hθ, (runsTester_asymptoticDecisionProb_eq hp0 hp1 hq0 hq1 hN hθ.1.le
      (hθ.2.trans hq1).le).1.symm⟩

/-- Operational identity for the worst-case Type-II error $p^1_0$ of `runsTester N p q`. -/
theorem runsErrorH1_eq_runsTester {N : ℕ} [NeZero N] {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hN : 4 ≤ N) :
    runsErrorH1 N p q =
      sSup ((fun θ ↦ (runsTester N p q).toRandTester.asymptoticDecisionProb (bernDist θ) true) ''
        Set.Ioo p 1) := by
  rw [runsErrorH1_def]; congr 1; ext y; constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨θ, hθ, (runsTester_asymptoticDecisionProb_eq hp0 hp1 hq0 hq1 hN
      (hp0.trans hθ.1).le hθ.2.le).2⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨θ, hθ, (runsTester_asymptoticDecisionProb_eq hp0 hp1 hq0 hq1 hN
      (hp0.trans hθ.1).le hθ.2.le).2.symm⟩

/-- **Operational Lemma 2 (`lem_N_eps_runsTester`)**: under Lemma 2's hypotheses, the actual
$N(\delta, p, K)$-state finite-state automaton `runsTester` achieves asymptotic error strictly
less than $\delta$ uniformly over $\theta \in (0, p - 1/K)$ and $\theta \in (p, 1)$. -/
theorem lem_N_eps_runsTester {δ p K : ℝ} (hK : 0 < K) (hp_low : 2 / K ≤ p)
    (hp_high : p ≤ 1 - 1 / K) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let q := p - 1 / K
    let N := runsStateCount δ p K
    have : NeZero N := ⟨by have := four_le_runsStateCount hK hp_low hp_high hδ0 hδ1; omega⟩
    max
      (sSup ((fun θ ↦ (runsTester N p q).toRandTester.asymptoticDecisionProb (bernDist θ) false) ''
        Set.Ioo 0 q))
      (sSup ((fun θ ↦ (runsTester N p q).toRandTester.asymptoticDecisionProb (bernDist θ) true) ''
        Set.Ioo p 1)) < δ := by
  intro q N _
  obtain ⟨hp0, hp1, hq0, hq1, _, hN4⟩ := runsStateCount_params_valid hK hp_low hp_high hδ0 hδ1
  rw [← runsErrorH0_eq_runsTester hp0 hp1 hq0 hq1 hN4,
    ← runsErrorH1_eq_runsTester hp0 hp1 hq0 hq1 hN4, ← runsErrorProb_def]
  exact lem_N_eps hK hp_low hp_high hδ0 hδ1

end Papers.arxiv_2206_09395
