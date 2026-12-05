module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lindon Roberts, Edward Smyth, "A simplified
   convergence theory for Byzantine resilient stochastic gradient descent", arXiv:2208.11879
   (v1), https://arxiv.org/abs/2208.11879, DOI: https://doi.org/10.1016/j.ejco.2022.100038.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11879.Convergence
public import Papers.arxiv_2208_11879.ExistingTheory
public import Papers.arxiv_2208_11879.OldConvergence
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Convergence Rate Analysis and Intended-Domain Instantiation (Section 4)

Formalization of Section 4 (Corollary 4.1 `\label{cor_complexity}`, equations (4.1)–(4.7)
`\label{eq_complexity1}`, and Remark 4.2) and concrete intended-domain verification from
Lindon Roberts and Edward Smyth, *A Simplified Convergence Theory for Byzantine Resilient
Stochastic Gradient Descent* (`arXiv:2208.11879v1`):

1. **Power-law learning rate sequence** (equation (4.1), line 604): `powerLawStepSeq` defining
   $\alpha_k = \frac{1 - \sin(\alpha)}{L B' (k + 1)^p}$ for $p \in (1/2, 1)$, with positivity,
   `Antitone` monotonicity, square-summability, non-summability, and
   $\lim_{K \to \infty} \frac{1}{K \alpha_{K-1}} = 0$.
2. **Cumulative squared step-size bound $Q_K$** (equation (4.7), line 637): sharp Mean-Value-Theorem
   bound $Q_K \le \frac{\alpha_0^2}{2p - 1} \left(2p - \frac{1}{K^{2p - 1}}\right) \le
   \frac{2p}{2p - 1} \alpha_0^2$ (`sum_sq_powerLawStepSeq_le`, `sum_sq_powerLawStepSeq_le_const`)
   and counterexample (`errata_eq_4_7_unedited_rhs_lt_sum_sq`) to the unedited RHS of (4.7).
3. **Corollary 4.1 (`\label{cor_complexity}`) and Remark 4.2**: finite-$K$ bound
   `\label{eq_complexity1}` (`cor_complexity_bound`), explicit $O(K^{-(1-p)/2})$ rate bound
   (`cor_complexity_explicit_rate`), asymptotic `=O[atTop]` bound (`cor_complexity_isBigO`), and
   random-iterate bounds (`cor_complexity_random_iterate_bound`,
   `cor_complexity_random_iterate_explicit_rate`, `cor_complexity_random_iterate_isBigO`).
4. **Concrete intended-domain non-vacuity verification**: explicit instantiation
   (`intendedDomain_step_and_eta_nonvacuity`) on $\mathbb{R}^2$ with $F(w) = \frac{1}{2}\|w\|^2$,
   $m = 5$, $q = 1$, $\alpha = \pi / 6$, and $p = 3/4 \in (1/2, 1)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2208_11879

open Filter MeasureTheory ProbabilityTheory Set Finset Asymptotics
open scoped RealInnerProductSpace Gradient Topology BigOperators

/-! ### Power-law step-size sequence (equation (4.1)) and integral bound (equation (4.7)) -/

section PowerLawStepSize

/-- **Equation (4.1)** (Section 4, line 604): power-law learning rate sequence
$$\alpha_k := \frac{1 - \sin(\alpha)}{L B' (k + 1)^p}, \qquad k \in \mathbb{N}.$$ -/
def powerLawStepSeq (α L B' p : ℝ) (k : ℕ) : ℝ :=
  (1 - Real.sin α) / (L * B' * ((k : ℝ) + 1) ^ p)

/-- Defining formula for `powerLawStepSeq` (equation (4.1)). -/
theorem powerLawStepSeq_def (α L B' p : ℝ) (k : ℕ) :
    powerLawStepSeq α L B' p k =
      (1 - Real.sin α) / (L * B' * ((k : ℝ) + 1) ^ p) := rfl

/-- Initial step size $\alpha_0 = \frac{1 - \sin(\alpha)}{L B'}$. -/
@[simp]
theorem powerLawStepSeq_zero (α L B' p : ℝ) :
    powerLawStepSeq α L B' p 0 = (1 - Real.sin α) / (L * B') := by
  simp [powerLawStepSeq]

/-- Multiplicative representation $\alpha_k = \alpha_0 (k + 1)^{-p}$ (Section 4, line 635). -/
theorem powerLawStepSeq_eq_zero_mul (α L B' p : ℝ) (k : ℕ) :
    powerLawStepSeq α L B' p k =
      powerLawStepSeq α L B' p 0 * ((k : ℝ) + 1) ^ (-p) := by
  have hk_pos : 0 < (k : ℝ) + 1 := by positivity
  rw [powerLawStepSeq_zero, powerLawStepSeq, Real.rpow_neg hk_pos.le,
    div_mul_eq_div_div, div_eq_mul_inv]

/-- Every term of `powerLawStepSeq` is strictly positive when $\alpha \in [0, \pi / 2)$,
$L > 0$, and $B' > 0$. -/
theorem powerLawStepSeq_pos {α L B' : ℝ} (hα0 : 0 ≤ α) (hα : α < Real.pi / 2)
    (hL : 0 < L) (hB' : 0 < B') (p : ℝ) (k : ℕ) :
    0 < powerLawStepSeq α L B' p k := by
  have hsin : 0 < 1 - Real.sin α := one_sub_sin_pos hα0 hα
  have hk : 0 < (k : ℝ) + 1 := by positivity
  exact div_pos hsin (mul_pos (mul_pos hL hB') (Real.rpow_pos_of_pos hk p))

/-- For $p \ge 0$, $\alpha \in [0, \pi / 2)$, and $L, B' > 0$, `powerLawStepSeq` is non-increasing
(`Antitone`). -/
theorem powerLawStepSeq_antitone {α L B' p : ℝ} (hα0 : 0 ≤ α) (hα : α < Real.pi / 2)
    (hL : 0 < L) (hB' : 0 < B') (hp : 0 ≤ p) :
    Antitone (powerLawStepSeq α L B' p) := by
  intro j k hjk
  unfold powerLawStepSeq
  have hsin : 0 ≤ 1 - Real.sin α := (one_sub_sin_pos hα0 hα).le
  have hj_pos : 0 < (j : ℝ) + 1 := by positivity
  have hLB : 0 < L * B' := mul_pos hL hB'
  have hjk_real : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hjk 1
  exact div_le_div_of_nonneg_left hsin (mul_pos hLB (Real.rpow_pos_of_pos hj_pos p))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hj_pos.le hjk_real hp) hLB.le)

/-- For $p > 1 / 2$, the squared power-law step sizes are summable:
$\sum_{k=0}^\infty \alpha_k^2 < \infty$. -/
theorem summable_sq_powerLawStepSeq {α L B' p : ℝ} (hp : 1 / 2 < p) :
    Summable (fun k : ℕ ↦ (powerLawStepSeq α L B' p k) ^ 2) := by
  have hbase : Summable (fun k : ℕ ↦ (((k : ℝ) ^ (2 * p))⁻¹)) :=
    Real.summable_nat_rpow_inv.2 (by linarith)
  have hshift : Summable (fun k : ℕ ↦ ((((k : ℝ) + 1) ^ (2 * p))⁻¹)) := by
    refine ((summable_nat_add_iff 1).2 hbase).congr fun k ↦ ?_
    push_cast; rfl
  refine (hshift.mul_left ((powerLawStepSeq α L B' p 0) ^ 2)).congr fun k ↦ ?_
  have hk_pos : 0 < (k : ℝ) + 1 := by positivity
  rw [powerLawStepSeq_eq_zero_mul α L B' p k, mul_pow,
    ← Real.rpow_natCast (((k : ℝ) + 1) ^ (-p)) 2, ← Real.rpow_mul hk_pos.le]
  have hexp : -p * ((2 : ℕ) : ℝ) = -(2 * p) := by push_cast; ring
  rw [hexp, Real.rpow_neg hk_pos.le]

/-- For $p \le 1$, $\alpha \in [0, \pi / 2)$, and $L, B' > 0$, the power-law step sizes are not
summable: $\sum_{k=0}^\infty \alpha_k = \infty$. -/
theorem not_summable_powerLawStepSeq {α L B' p : ℝ} (hα0 : 0 ≤ α) (hα : α < Real.pi / 2)
    (hL : 0 < L) (hB' : 0 < B') (hp : p ≤ 1) :
    ¬ Summable (powerLawStepSeq α L B' p) := by
  intro hsum
  have ha0_pos : 0 < powerLawStepSeq α L B' p 0 := powerLawStepSeq_pos hα0 hα hL hB' p 0
  have hshift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ p)⁻¹) := by
    refine (hsum.mul_left (powerLawStepSeq α L B' p 0)⁻¹).congr fun k ↦ ?_
    have hk_pos : 0 < (k : ℝ) + 1 := by positivity
    rw [powerLawStepSeq_eq_zero_mul α L B' p k, ← mul_assoc,
      inv_mul_cancel₀ ha0_pos.ne', one_mul, Real.rpow_neg hk_pos.le]
    push_cast; rfl
  have hlt : 1 < p := Real.summable_nat_rpow_inv.1 ((summable_nat_add_iff 1).1 hshift)
  linarith

/-- Formula for $\frac{1}{K \alpha_{K-1}}$ for $K \ge 1$ (Section 4, line 639):
$\frac{1}{K \alpha_{K-1}} = \frac{1}{\alpha_0 K^{1 - p}} =
\frac{L B'}{(1 - \sin(\alpha)) K^{1 - p}}$. -/
theorem one_div_mul_powerLawStepSeq_sub_one {α L B' p : ℝ}
    {K : ℕ} (hK : 0 < K) :
    1 / ((K : ℝ) * powerLawStepSeq α L B' p (K - 1)) =
      L * B' / ((1 - Real.sin α) * (K : ℝ) ^ (1 - p)) := by
  have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast Nat.sub_add_cancel hK
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.2 hK
  unfold powerLawStepSeq
  rw [hK1]
  have hrpow : (K : ℝ) = (K : ℝ) ^ (1 - p) * (K : ℝ) ^ p := by
    rw [← Real.rpow_add hK_pos, sub_add_cancel, Real.rpow_one]
  calc
    1 / ((K : ℝ) * ((1 - Real.sin α) / (L * B' * (K : ℝ) ^ p)))
        = 1 / (((K : ℝ) ^ (1 - p) * (K : ℝ) ^ p) *
            ((1 - Real.sin α) / (L * B' * (K : ℝ) ^ p))) := by nth_rw 1 [hrpow]
    _ = L * B' / ((1 - Real.sin α) * (K : ℝ) ^ (1 - p)) := by
      have hKp_ne : (K : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hK_pos p).ne'
      field_simp [hKp_ne]

/-- For $p < 1$, $\lim_{K \to \infty} \frac{1}{K \alpha_{K-1}} = 0$. -/
theorem tendsto_inv_mul_powerLawStepSeq_zero {α L B' p : ℝ} (hp : p < 1) :
    Tendsto (fun K : ℕ ↦ 1 / ((K : ℝ) * powerLawStepSeq α L B' p (K - 1)))
      atTop (nhds 0) := by
  have h1p : 0 < 1 - p := by linarith
  have hrpow_inv : Tendsto (fun K : ℕ ↦ ((K : ℝ) ^ (1 - p))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop h1p).comp tendsto_natCast_atTop_atTop)
  have hscaled :
      Tendsto (fun K : ℕ ↦ (L * B' / (1 - Real.sin α)) * ((K : ℝ) ^ (1 - p))⁻¹)
        atTop (nhds 0) := by
    simpa [mul_zero] using hrpow_inv.const_mul (L * B' / (1 - Real.sin α))
  refine hscaled.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  rw [one_div_mul_powerLawStepSeq_sub_one hK, ← div_eq_mul_inv, div_div]

/-- Mean-Value-Theorem telescoping bound for $k \ge 1$ and $p > 1 / 2$:
$$(k + 1)^{-2p} \le
\frac{1}{2p - 1} \left(\frac{1}{k^{2p - 1}} - \frac{1}{(k + 1)^{2p - 1}}\right).$$ -/
private theorem rpow_neg_two_mul_le_sub_div {p : ℝ} (hp : 1 / 2 < p)
    {k : ℕ} (hk : 0 < k) :
    ((k : ℝ) + 1) ^ (-2 * p) ≤
      (1 / ((k : ℝ) ^ (2 * p - 1)) - 1 / (((k : ℝ) + 1) ^ (2 * p - 1))) / (2 * p - 1) := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.2 hk
  have h12p_ne : 1 - 2 * p ≠ 0 := by linarith
  let c : ℝ := ((k : ℝ) + 1) ^ (-2 * p)
  let f : ℝ → ℝ := fun t ↦ c * (t - (k : ℝ))
  let B : ℝ → ℝ := fun t ↦ t ^ (1 - 2 * p) / (1 - 2 * p) - (k : ℝ) ^ (1 - 2 * p) / (1 - 2 * p)
  let B' : ℝ → ℝ := fun t ↦ t ^ (-2 * p)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f c t := fun t ↦ by
    simpa using ((hasDerivAt_id t).sub_const (k : ℝ)).const_mul c
  have hB_deriv : ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1), HasDerivAt B (B' t) t := by
    intro t ht
    have ht_pos : 0 < t := hk_pos.trans_le ht.1
    have hd := ((Real.hasDerivAt_rpow_const (p := 1 - 2 * p) (Or.inl ht_pos.ne')).div_const
      (1 - 2 * p)).sub_const ((k : ℝ) ^ (1 - 2 * p) / (1 - 2 * p))
    have hval : (1 - 2 * p) * t ^ (1 - 2 * p - 1) / (1 - 2 * p) = B' t := by
      have hexp : 1 - 2 * p - 1 = -2 * p := by ring
      rw [hexp, mul_div_cancel_left₀ _ h12p_ne]
    rwa [hval] at hd
  have hf_cont : ContinuousOn f (Icc (k : ℝ) ((k : ℝ) + 1)) :=
    fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt
  have hB_cont : ContinuousOn B (Icc (k : ℝ) ((k : ℝ) + 1)) :=
    fun t ht ↦ (hB_deriv t ht).continuousAt.continuousWithinAt
  have hf_right : ∀ t ∈ Ico (k : ℝ) ((k : ℝ) + 1), HasDerivWithinAt f c (Ici t) t :=
    fun t _ ↦ (hf_deriv t).hasDerivWithinAt
  have hB_right : ∀ t ∈ Ico (k : ℝ) ((k : ℝ) + 1), HasDerivWithinAt B (B' t) (Ici t) t :=
    fun t ht ↦ (hB_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt
  have hha : f (k : ℝ) ≤ B (k : ℝ) := by dsimp [f, B]; simp
  have hbound : ∀ t ∈ Ico (k : ℝ) ((k : ℝ) + 1), c ≤ B' t := fun t ht ↦
    Real.rpow_le_rpow_of_nonpos (hk_pos.trans_le ht.1) ht.2.le (by linarith)
  have hle := image_le_of_deriv_right_le_deriv_boundary hf_cont hf_right hha hB_cont hB_right
    hbound (right_mem_Icc.2 (by linarith))
  have hfl : f ((k : ℝ) + 1) = ((k : ℝ) + 1) ^ (-2 * p) := by dsimp [f, c]; ring
  have hBr :
      B ((k : ℝ) + 1) =
        (1 / ((k : ℝ) ^ (2 * p - 1)) - 1 / (((k : ℝ) + 1) ^ (2 * p - 1))) / (2 * p - 1) := by
    dsimp [B]
    have hexp : 1 - 2 * p = -(2 * p - 1) := by ring
    have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
    rw [hexp, Real.rpow_neg hk_pos.le, Real.rpow_neg hk1_pos.le, div_neg, div_neg]
    ring
  rwa [hfl, hBr] at hle

/-- Sharp integral/telescoping upper bound on $Q_K = \sum_{k=0}^{K-1} \alpha_k^2$
(repaired equation (4.7), line 637): for $p > 1 / 2$ and $K \ge 1$,
$$Q_K = \sum_{k=0}^{K-1} \alpha_k^2 \le
\frac{\alpha_0^2}{2p - 1} \left(2p - \frac{1}{K^{2p - 1}}\right).$$ -/
theorem sum_sq_powerLawStepSeq_le {α L B' p : ℝ} (hp : 1 / 2 < p)
    {K : ℕ} (hK : 0 < K) :
    ∑ k ∈ Finset.range K, (powerLawStepSeq α L B' p k) ^ 2 ≤
      (powerLawStepSeq α L B' p 0) ^ 2 / (2 * p - 1) *
        (2 * p - 1 / (K : ℝ) ^ (2 * p - 1)) := by
  have h2p1_pos : 0 < 2 * p - 1 := by linarith
  have hbase_sum : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1), (((k : ℝ) + 1) ^ (-2 * p)) ≤
        (2 * p - 1 / ((m + 1 : ℕ) : ℝ) ^ (2 * p - 1)) / (2 * p - 1) := by
    intro m
    induction m with
    | zero =>
      simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero,
        zero_add, Real.one_rpow, Nat.cast_one, div_one]
      rw [div_self h2p1_pos.ne']
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hstep := rpow_neg_two_mul_le_sub_div hp (Nat.add_pos_right m zero_lt_one)
      have hcast : (((m + 1 : ℕ) : ℝ) + 1) = ((m + 1 + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [← hcast]
      exact (add_le_add ih hstep).trans_eq (by ring)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  have hterm_eq : ∀ k : ℕ,
      (powerLawStepSeq α L B' p k) ^ 2 =
        (powerLawStepSeq α L B' p 0) ^ 2 * ((k : ℝ) + 1) ^ (-2 * p) := by
    intro k
    have hk_pos : 0 < (k : ℝ) + 1 := by positivity
    rw [powerLawStepSeq_eq_zero_mul α L B' p k, mul_pow,
      ← Real.rpow_natCast (((k : ℝ) + 1) ^ (-p)) 2, ← Real.rpow_mul hk_pos.le]
    have hexp : -p * ((2 : ℕ) : ℝ) = -2 * p := by push_cast; ring
    rw [hexp]
  calc
    ∑ k ∈ Finset.range (m + 1), (powerLawStepSeq α L B' p k) ^ 2
        = (powerLawStepSeq α L B' p 0) ^ 2 *
            ∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 1) ^ (-2 * p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hterm_eq k
    _ ≤ (powerLawStepSeq α L B' p 0) ^ 2 *
          ((2 * p - 1 / ((m + 1 : ℕ) : ℝ) ^ (2 * p - 1)) / (2 * p - 1)) :=
      mul_le_mul_of_nonneg_left (hbase_sum m) (sq_nonneg _)
    _ = (powerLawStepSeq α L B' p 0) ^ 2 / (2 * p - 1) *
          (2 * p - 1 / ((m + 1 : ℕ) : ℝ) ^ (2 * p - 1)) := by ring

/-- Uniform constant upper bound $Q_K \le \frac{2p}{2p - 1} \alpha_0^2$ for all $K \in \mathbb{N}$
when $p > 1 / 2$ (Section 4, lines 637–639). -/
theorem sum_sq_powerLawStepSeq_le_const {α L B' p : ℝ} (hp : 1 / 2 < p) (K : ℕ) :
    ∑ k ∈ Finset.range K, (powerLawStepSeq α L B' p k) ^ 2 ≤
      2 * p / (2 * p - 1) * (powerLawStepSeq α L B' p 0) ^ 2 := by
  have h2p1_pos : 0 < 2 * p - 1 := by linarith
  have hp_pos : 0 < p := by linarith
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  · refine (sum_sq_powerLawStepSeq_le hp hK).trans ?_
    have hK_rpow_nonneg : 0 ≤ 1 / (K : ℝ) ^ (2 * p - 1) := by
      have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.2 hK
      positivity
    have hcoeff_nonneg : 0 ≤ (powerLawStepSeq α L B' p 0) ^ 2 / (2 * p - 1) :=
      div_nonneg (sq_nonneg _) h2p1_pos.le
    calc
      (powerLawStepSeq α L B' p 0) ^ 2 / (2 * p - 1) *
          (2 * p - 1 / (K : ℝ) ^ (2 * p - 1))
          ≤ (powerLawStepSeq α L B' p 0) ^ 2 / (2 * p - 1) * (2 * p) :=
        mul_le_mul_of_nonneg_left (by linarith) hcoeff_nonneg
      _ = 2 * p / (2 * p - 1) * (powerLawStepSeq α L B' p 0) ^ 2 := by ring

/-- **Errata Counterexample for Unedited Equation (4.7)** (`main_arxiv.tex`, line 637):
For any $\alpha \in [0, \pi / 2)$, $L > 0$, $B' > 0$, $p \in (1/2, 1)$, and $K \ge 2$, the
unedited expression $\frac{\alpha_0^2}{2p - 1}\left(2p - 2 + \frac{1}{K^{2p - 1}}\right)$ printed
on the right-hand side of equation (4.7) is strictly less than $\alpha_0^2$, and therefore strictly
less than $Q_K = \sum_{k=0}^{K-1} \alpha_k^2$. -/
theorem errata_eq_4_7_unedited_rhs_lt_sum_sq {α L B' p : ℝ}
    (hα0 : 0 ≤ α) (hα : α < Real.pi / 2) (hL : 0 < L) (hB' : 0 < B')
    (hp : 1 / 2 < p) {K : ℕ} (hK : 2 ≤ K) :
    (powerLawStepSeq α L B' p 0) ^ 2 / (2 * p - 1) *
        (2 * p - 2 + 1 / (K : ℝ) ^ (2 * p - 1)) <
      ∑ k ∈ Finset.range K, (powerLawStepSeq α L B' p k) ^ 2 := by
  have h2p1_pos : 0 < 2 * p - 1 := by linarith
  have ha0_pos : 0 < powerLawStepSeq α L B' p 0 := powerLawStepSeq_pos hα0 hα hL hB' p 0
  have hK_gt_one : (1 : ℝ) < (K : ℝ) := by
    have : 1 < K := by omega
    exact_mod_cast this
  have hrpow_gt_one : 1 < (K : ℝ) ^ (2 * p - 1) := Real.one_lt_rpow hK_gt_one h2p1_pos
  have hinv_lt_one : 1 / (K : ℝ) ^ (2 * p - 1) < 1 :=
    (div_lt_one (zero_lt_one.trans hrpow_gt_one)).2 hrpow_gt_one
  have hdiv_lt_one : (2 * p - 2 + 1 / (K : ℝ) ^ (2 * p - 1)) / (2 * p - 1) < 1 := by
    rw [div_lt_one h2p1_pos]; linarith
  have hlhs_lt_a0 :
      (powerLawStepSeq α L B' p 0) ^ 2 / (2 * p - 1) *
          (2 * p - 2 + 1 / (K : ℝ) ^ (2 * p - 1)) <
        (powerLawStepSeq α L B' p 0) ^ 2 := by
    have heq : (powerLawStepSeq α L B' p 0) ^ 2 / (2 * p - 1) *
        (2 * p - 2 + 1 / (K : ℝ) ^ (2 * p - 1)) =
        (powerLawStepSeq α L B' p 0) ^ 2 *
          ((2 * p - 2 + 1 / (K : ℝ) ^ (2 * p - 1)) / (2 * p - 1)) := by ring
    rw [heq]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hdiv_lt_one (sq_pos_of_pos ha0_pos)
  exact hlhs_lt_a0.trans_le
    (Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_range.2 (by omega)))

end PowerLawStepSize

/-! ### Corollary 4.1 and Remark 4.2: Convergence rate bounds -/

section ComplexityBounds

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {d : ℕ}

/-- **Remark 4.2, Part 1** (Section 4, lines 642–644): random-iterate counterpart of equation
(4.2) (`\label{eq_complexity1}`):
$$\mathbb{E}[\|\nabla F(w_{R_K})\|] \le
\left(\frac{e^{L A' Q_K} (2 \delta_0 + L C' Q_K)}
{(1 - \sin(\alpha)) K \alpha_{K-1}}\right)^{1/2}.$$ -/
theorem cor_complexity_random_iterate_bound [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α E A_sm B_sm C_sm : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hres : IsWeakByzantineResilient ℱ μ F w A G α E)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G A_sm B_sm C_sm)
    (hanti : Antitone step)
    (hstep0 : step 0 ≤ (1 - Real.sin α) / (L * (B_sm * E)))
    {K : ℕ} (hK : 0 < K) :
    expectedSelectedIterate L (A_sm * E) (step 0) step K (expectedGradNorm μ F w) ≤
      (Real.exp (L * (A_sm * E) * ∑ k ∈ Finset.range K, (step k) ^ 2) *
        (2 * expectedSuboptimality μ F F_low w 0 +
          L * (C_sm * E) * ∑ k ∈ Finset.range K, (step k) ^ 2) /
        ((1 - Real.sin α) * (K : ℝ) * step (K - 1))) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  let g_exp := expectedSelectedIterate L (A_sm * E) (step 0) step K (expectedGradNorm μ F w)
  have hg_nonneg : 0 ≤ g_exp :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (iterateSelectionProb_pos hF.nonneg_L (mul_nonneg hgrad.a_nonneg hres.e_pos.le)
        (hproc.step_pos 0) hproc.step_pos hK k).le
      (expectedGradNorm_nonneg F w k)
  have hsin_pos : 0 < 1 - Real.sin α :=
    one_sub_sin_pos hres.alpha_nonneg hres.alpha_lt_pi_div_two
  have hj :=
    one_sub_sin_mul_sq_expectedSelectedIterate_expectedGradNorm_le
      hF hproc hres.alpha_nonneg hres.alpha_lt_pi_div_two
      (mul_nonneg hgrad.a_nonneg hres.e_pos.le) (hproc.step_pos 0) hK
  have hr :=
    expectedSelectedIterate_scaledExpectedGradSq_le_exp_mul hF hproc hres hgrad hanti hstep0 hK
  have hsq_le :
      g_exp ^ 2 ≤
        Real.exp (L * (A_sm * E) * ∑ k ∈ Finset.range K, (step k) ^ 2) *
          (2 * expectedSuboptimality μ F F_low w 0 +
            L * (C_sm * E) * ∑ k ∈ Finset.range K, (step k) ^ 2) /
          ((1 - Real.sin α) * (K : ℝ) * step (K - 1)) := by
    refine ((le_div_iff₀' hsin_pos).2 (hj.trans hr)).trans_eq ?_
    rw [div_div]; ring
  exact (Real.sqrt_sq hg_nonneg).symm.trans_le (Real.sqrt_le_sqrt hsq_le)

/-- **Corollary 4.1, Part 1** (`\label{cor_complexity}`, `\label{eq_complexity1}`, equation (4.2),
lines 601–612):
Under the assumptions of Theorem 3.4, for any $K \ge 1$,
$$\min_{0 \le k \le K-1} \mathbb{E}[\|\nabla F(w_k)\|] \le
\left(\frac{e^{L A' Q_K} (2 \delta_0 + L C' Q_K)}{(1 - \sin(\alpha)) K \alpha_{K-1}}\right)^{1/2},$$
where $Q_K = \sum_{k=0}^{K-1} \alpha_k^2$, $A' = A E$, $C' = C E$, and
$\delta_0 = \mathbb{E}[F(w_0) - F_{\mathrm{low}}]$. -/
theorem cor_complexity_bound [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α E A_sm B_sm C_sm : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hres : IsWeakByzantineResilient ℱ μ F w A G α E)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G A_sm B_sm C_sm)
    (hanti : Antitone step)
    (hstep0 : step 0 ≤ (1 - Real.sin α) / (L * (B_sm * E)))
    {K : ℕ} (hK : 0 < K) :
    sInf ((expectedGradNorm μ F w) '' Set.Iio K) ≤
      (Real.exp (L * (A_sm * E) * ∑ k ∈ Finset.range K, (step k) ^ 2) *
        (2 * expectedSuboptimality μ F F_low w 0 +
          L * (C_sm * E) * ∑ k ∈ Finset.range K, (step k) ^ 2) /
        ((1 - Real.sin α) * (K : ℝ) * step (K - 1))) ^ (1 / 2 : ℝ) := by
  rw [← inf'_range_eq_sInf_image_Iio _ hK]
  exact (inf'_range_le_expectedSelectedIterate
    hF.nonneg_L (mul_nonneg hgrad.a_nonneg hres.e_pos.le)
    (hproc.step_pos 0) hproc.step_pos (expectedGradNorm μ F w) hK).trans
    (cor_complexity_random_iterate_bound hF hproc hres hgrad hanti hstep0 hK)

private theorem pos_of_powerLawStepSeq_zero_pos {L B' α p : ℝ}
    (hL : 0 ≤ L) (hB' : 0 ≤ B') (h0 : 0 < powerLawStepSeq α L B' p 0) :
    0 < L ∧ 0 < B' := by
  rw [powerLawStepSeq_zero] at h0
  have hL_ne : L ≠ 0 := by rintro rfl; simp at h0
  have hB'_ne : B' ≠ 0 := by rintro rfl; simp at h0
  exact ⟨lt_of_le_of_ne hL (Ne.symm hL_ne), lt_of_le_of_ne hB' (Ne.symm hB'_ne)⟩

/-- Explicit non-asymptotic $O(K^{-(1-p)/2})$ upper bound for `powerLawStepSeq`
(Corollary 4.1 proof, lines 635–640): for $p \in (1/2, 1)$ and $K \ge 1$,
$$\mathbb{E}[\|\nabla F(w_{R_K})\|] \le
\left(\frac{\exp\left(\frac{2p}{2p - 1} \frac{(1 - \sin(\alpha))^2 A'}{L (B')^2}\right)
\left(2 \delta_0 + \frac{2p}{2p - 1} \frac{(1 - \sin(\alpha))^2 C'}{L (B')^2}\right) L B'}
{(1 - \sin(\alpha))^2}\right)^{1/2} \frac{1}{K^{(1 - p) / 2}}.$$ -/
theorem cor_complexity_random_iterate_explicit_rate [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α E A_sm B_sm C_sm p : ℝ}
    {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low)
    (hres : IsWeakByzantineResilient ℱ μ F w A G α E)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G A_sm B_sm C_sm)
    (hp_low : 1 / 2 < p) (hp_high : p < 1)
    (hproc : IsAdaptedBrsgd ℱ μ (powerLawStepSeq α L (B_sm * E) p) w A G)
    {K : ℕ} (hK : 0 < K) :
    expectedSelectedIterate L (A_sm * E)
        (powerLawStepSeq α L (B_sm * E) p 0) (powerLawStepSeq α L (B_sm * E) p) K
        (expectedGradNorm μ F w) ≤
      (Real.exp (2 * p / (2 * p - 1) * (1 - Real.sin α) ^ 2 * (A_sm * E) /
          (L * (B_sm * E) ^ 2)) *
        (2 * expectedSuboptimality μ F F_low w 0 +
          2 * p / (2 * p - 1) * (1 - Real.sin α) ^ 2 * (C_sm * E) /
            (L * (B_sm * E) ^ 2)) *
        (L * (B_sm * E)) / (1 - Real.sin α) ^ 2) ^ (1 / 2 : ℝ) *
        (1 / (K : ℝ) ^ ((1 - p) / 2)) := by
  let B' := B_sm * E; let A' := A_sm * E; let C' := C_sm * E
  let step := powerLawStepSeq α L B' p
  let C_bound :=
    Real.exp (2 * p / (2 * p - 1) * (1 - Real.sin α) ^ 2 * A' / (L * B' ^ 2)) *
      (2 * expectedSuboptimality μ F F_low w 0 +
        2 * p / (2 * p - 1) * (1 - Real.sin α) ^ 2 * C' / (L * B' ^ 2)) *
      (L * B') / (1 - Real.sin α) ^ 2
  have ⟨hL_pos, hB'_pos⟩ :=
    pos_of_powerLawStepSeq_zero_pos hF.nonneg_L (mul_nonneg hgrad.b_nonneg hres.e_pos.le)
      (hproc.step_pos 0)
  have hsin_pos : 0 < 1 - Real.sin α := one_sub_sin_pos hres.alpha_nonneg hres.alpha_lt_pi_div_two
  have hanti : Antitone step :=
    powerLawStepSeq_antitone hres.alpha_nonneg hres.alpha_lt_pi_div_two hL_pos hB'_pos (by linarith)
  have hstep0 : step 0 ≤ (1 - Real.sin α) / (L * B') := by simp [step, powerLawStepSeq_zero]
  have h1 := cor_complexity_random_iterate_bound hF hproc hres hgrad hanti hstep0 hK
  have hQ_le :
      ∑ k ∈ Finset.range K, (step k) ^ 2 ≤
        2 * p / (2 * p - 1) * ((1 - Real.sin α) / (L * B')) ^ 2 := by
    simpa only [step, powerLawStepSeq_zero] using
      sum_sq_powerLawStepSeq_le_const (α := α) (L := L) (B' := B') hp_low K
  have hscale_Q : ∀ {M : ℝ}, 0 ≤ M →
      L * M * ∑ k ∈ Finset.range K, (step k) ^ 2 ≤
        2 * p / (2 * p - 1) * (1 - Real.sin α) ^ 2 * M / (L * B' ^ 2) := fun {M} hM ↦ by
    refine (mul_le_mul_of_nonneg_left hQ_le (mul_nonneg hF.nonneg_L hM)).trans_eq ?_
    have hL_ne : L ≠ 0 := hL_pos.ne'
    have hB'_ne : B' ≠ 0 := hB'_pos.ne'
    field_simp [hL_ne, hB'_ne]
  have hLA_Q := hscale_Q (mul_nonneg hgrad.a_nonneg hres.e_pos.le)
  have hLC_Q := hscale_Q (mul_nonneg hgrad.c_nonneg hres.e_pos.le)
  have hdenom :
      1 / ((1 - Real.sin α) * (K : ℝ) * step (K - 1)) =
        (L * B' / (1 - Real.sin α) ^ 2) * (1 / (K : ℝ) ^ (1 - p)) := by
    have hinv := one_div_mul_powerLawStepSeq_sub_one (α := α) (L := L) (B' := B') (p := p) hK
    rw [mul_assoc (1 - Real.sin α), ← one_div_mul_one_div, hinv, div_mul_div_comm, one_mul,
      ← mul_assoc (1 - Real.sin α), ← sq, ← div_mul_div_comm]; ring
  have hQK_nonneg : 0 ≤ ∑ k ∈ Finset.range K, (step k) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg (step k)
  have hd0_nonneg : 0 ≤ expectedSuboptimality μ F F_low w 0 := expectedSuboptimality_nonneg hF w 0
  have hfactor_nonneg :
      0 ≤ 2 * expectedSuboptimality μ F F_low w 0 + L * C' * ∑ k ∈ Finset.range K, (step k) ^ 2 :=
    add_nonneg (by linarith)
      (mul_nonneg (mul_nonneg hF.nonneg_L (mul_nonneg hgrad.c_nonneg hres.e_pos.le)) hQK_nonneg)
  have hnum_le :
      Real.exp (L * A' * ∑ k ∈ Finset.range K, (step k) ^ 2) *
          (2 * expectedSuboptimality μ F F_low w 0 +
            L * C' * ∑ k ∈ Finset.range K, (step k) ^ 2) ≤
        Real.exp (2 * p / (2 * p - 1) * (1 - Real.sin α) ^ 2 * A' / (L * B' ^ 2)) *
          (2 * expectedSuboptimality μ F F_low w 0 +
            2 * p / (2 * p - 1) * (1 - Real.sin α) ^ 2 * C' / (L * B' ^ 2)) :=
    mul_le_mul (Real.exp_le_exp.2 hLA_Q) (by linarith) hfactor_nonneg (Real.exp_pos _).le
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.2 hK
  have hdenom_pos : 0 < (1 - Real.sin α) * (K : ℝ) * step (K - 1) :=
    mul_pos (mul_pos hsin_pos hK_pos)
      (powerLawStepSeq_pos hres.alpha_nonneg hres.alpha_lt_pi_div_two hL_pos hB'_pos p (K - 1))
  have hquot_le :
      Real.exp (L * A' * ∑ k ∈ Finset.range K, (step k) ^ 2) *
          (2 * expectedSuboptimality μ F F_low w 0 +
            L * C' * ∑ k ∈ Finset.range K, (step k) ^ 2) /
          ((1 - Real.sin α) * (K : ℝ) * step (K - 1)) ≤
        C_bound * (1 / (K : ℝ) ^ (1 - p)) := by
    rw [div_eq_mul_one_div]
    refine (mul_le_mul_of_nonneg_right hnum_le (one_div_pos.2 hdenom_pos).le).trans_eq ?_
    rw [hdenom]; dsimp [C_bound]; ring
  have hquot_nonneg :
      0 ≤ Real.exp (L * A' * ∑ k ∈ Finset.range K, (step k) ^ 2) *
            (2 * expectedSuboptimality μ F F_low w 0 +
              L * C' * ∑ k ∈ Finset.range K, (step k) ^ 2) /
            ((1 - Real.sin α) * (K : ℝ) * step (K - 1)) :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le hfactor_nonneg) hdenom_pos.le
  have hC_nonneg : 0 ≤ C_bound := by
    have : 0 ≤ 2 * expectedSuboptimality μ F F_low w 0 +
          2 * p / (2 * p - 1) * (1 - Real.sin α) ^ 2 * C' / (L * B' ^ 2) :=
      hfactor_nonneg.trans (by linarith)
    dsimp [C_bound]; positivity
  have hK_rpow_pos : 0 < (K : ℝ) ^ (1 - p) :=
    zero_lt_one.trans_le (Real.one_le_rpow (by exact_mod_cast hK) (sub_pos.2 hp_high).le)
  have hK_rpow_nonneg : 0 ≤ 1 / (K : ℝ) ^ (1 - p) := (one_div_pos.2 hK_rpow_pos).le
  have hrpow_le := Real.rpow_le_rpow hquot_nonneg hquot_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hrpow_split :
      (C_bound * (1 / (K : ℝ) ^ (1 - p))) ^ (1 / 2 : ℝ) =
        C_bound ^ (1 / 2 : ℝ) * (1 / (K : ℝ) ^ ((1 - p) / 2)) := by
    have hexp : (1 - p) * (1 / 2 : ℝ) = (1 - p) / 2 := by ring
    rw [Real.mul_rpow hC_nonneg hK_rpow_nonneg, Real.div_rpow zero_le_one hK_rpow_pos.le,
      Real.one_rpow, ← Real.rpow_mul hK_pos.le, hexp]
  exact (h1.trans hrpow_le).trans_eq hrpow_split

/-- Explicit non-asymptotic $O(K^{-(1-p)/2})$ upper bound on
$\min_{0 \le k \le K-1} \mathbb{E}[\|\nabla F(w_k)\|]$ for `powerLawStepSeq`
(Corollary 4.1, lines 614–617 and 635–640). -/
theorem cor_complexity_explicit_rate [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α E A_sm B_sm C_sm p : ℝ}
    {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low)
    (hres : IsWeakByzantineResilient ℱ μ F w A G α E)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G A_sm B_sm C_sm)
    (hp_low : 1 / 2 < p) (hp_high : p < 1)
    (hproc : IsAdaptedBrsgd ℱ μ (powerLawStepSeq α L (B_sm * E) p) w A G)
    {K : ℕ} (hK : 0 < K) :
    sInf ((expectedGradNorm μ F w) '' Set.Iio K) ≤
      (Real.exp (2 * p / (2 * p - 1) * (1 - Real.sin α) ^ 2 * (A_sm * E) /
          (L * (B_sm * E) ^ 2)) *
        (2 * expectedSuboptimality μ F F_low w 0 +
          2 * p / (2 * p - 1) * (1 - Real.sin α) ^ 2 * (C_sm * E) /
            (L * (B_sm * E) ^ 2)) *
        (L * (B_sm * E)) / (1 - Real.sin α) ^ 2) ^ (1 / 2 : ℝ) *
        (1 / (K : ℝ) ^ ((1 - p) / 2)) := by
  rw [← inf'_range_eq_sInf_image_Iio _ hK]
  exact (inf'_range_le_expectedSelectedIterate
    hF.nonneg_L (mul_nonneg hgrad.a_nonneg hres.e_pos.le)
    (hproc.step_pos 0) hproc.step_pos (expectedGradNorm μ F w) hK).trans
    (cor_complexity_random_iterate_explicit_rate hF hres hgrad hp_low hp_high hproc hK)

/-- **Corollary 4.1, Part 2** (`\label{cor_complexity}`, equation (4.3), lines 613–618):
As $K \to \infty$,
$$\min_{0 \le k \le K-1} \mathbb{E}[\|\nabla F(w_k)\|] =
\mathcal{O}\left(\frac{1}{K^{(1 - p) / 2}}\right).$$ -/
theorem cor_complexity_isBigO [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α E A_sm B_sm C_sm p : ℝ}
    {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low)
    (hres : IsWeakByzantineResilient ℱ μ F w A G α E)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G A_sm B_sm C_sm)
    (hp_low : 1 / 2 < p) (hp_high : p < 1)
    (hproc : IsAdaptedBrsgd ℱ μ (powerLawStepSeq α L (B_sm * E) p) w A G) :
    (fun K : ℕ ↦ sInf ((expectedGradNorm μ F w) '' Set.Iio K)) =O[atTop]
      (fun K : ℕ ↦ 1 / (K : ℝ) ^ ((1 - p) / 2)) := by
  refine IsBigO.of_bound
    ((Real.exp (2 * p / (2 * p - 1) * (1 - Real.sin α) ^ 2 * (A_sm * E) /
        (L * (B_sm * E) ^ 2)) *
      (2 * expectedSuboptimality μ F F_low w 0 +
        2 * p / (2 * p - 1) * (1 - Real.sin α) ^ 2 * (C_sm * E) /
          (L * (B_sm * E) ^ 2)) *
      (L * (B_sm * E)) / (1 - Real.sin α) ^ 2) ^ (1 / 2 : ℝ)) ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have hnonneg : 0 ≤ sInf ((expectedGradNorm μ F w) '' Set.Iio K) := by
    rw [← inf'_range_eq_sInf_image_Iio _ hK, Finset.le_inf'_iff]
    exact fun k _ ↦ expectedGradNorm_nonneg F w k
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.2 hK
  have hrhs_nonneg : 0 ≤ 1 / (K : ℝ) ^ ((1 - p) / 2) := by positivity
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hrhs_nonneg]
  exact cor_complexity_explicit_rate hF hres hgrad hp_low hp_high hproc hK

/-- **Remark 4.2, Part 2** (Section 4, lines 642–644):
As $K \to \infty$,
$$\mathbb{E}[\|\nabla F(w_{R_K})\|] = \mathcal{O}\left(\frac{1}{K^{(1 - p) / 2}}\right).$$ -/
theorem cor_complexity_random_iterate_isBigO [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α E A_sm B_sm C_sm p : ℝ}
    {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low)
    (hres : IsWeakByzantineResilient ℱ μ F w A G α E)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G A_sm B_sm C_sm)
    (hp_low : 1 / 2 < p) (hp_high : p < 1)
    (hproc : IsAdaptedBrsgd ℱ μ (powerLawStepSeq α L (B_sm * E) p) w A G) :
    (fun K : ℕ ↦
      expectedSelectedIterate L (A_sm * E)
        (powerLawStepSeq α L (B_sm * E) p 0) (powerLawStepSeq α L (B_sm * E) p) K
        (expectedGradNorm μ F w)) =O[atTop]
      (fun K : ℕ ↦ 1 / (K : ℝ) ^ ((1 - p) / 2)) := by
  refine IsBigO.of_bound
    ((Real.exp (2 * p / (2 * p - 1) * (1 - Real.sin α) ^ 2 * (A_sm * E) /
        (L * (B_sm * E) ^ 2)) *
      (2 * expectedSuboptimality μ F F_low w 0 +
        2 * p / (2 * p - 1) * (1 - Real.sin α) ^ 2 * (C_sm * E) /
          (L * (B_sm * E) ^ 2)) *
      (L * (B_sm * E)) / (1 - Real.sin α) ^ 2) ^ (1 / 2 : ℝ)) ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have hnonneg :
      0 ≤ expectedSelectedIterate L (A_sm * E)
            (powerLawStepSeq α L (B_sm * E) p 0) (powerLawStepSeq α L (B_sm * E) p) K
            (expectedGradNorm μ F w) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (iterateSelectionProb_pos hF.nonneg_L (mul_nonneg hgrad.a_nonneg hres.e_pos.le)
        (hproc.step_pos 0) hproc.step_pos hK k).le
      (expectedGradNorm_nonneg F w k)
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.2 hK
  have hrhs_nonneg : 0 ≤ 1 / (K : ℝ) ^ ((1 - p) / 2) := by positivity
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hrhs_nonneg]
  exact cor_complexity_random_iterate_explicit_rate hF hres hgrad hp_low hp_high hproc hK

end ComplexityBounds

/-! ### Concrete intended-domain non-vacuity verification -/

section NonVacuity

/-- Concrete quadratic objective $F(w) = \frac{1}{2} \|w\|^2$ on $\mathbb{R}^2$. -/
def intendedQuadObj (w : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖w‖ ^ 2 / 2

/-- The gradient of `intendedQuadObj` is the identity $\nabla F(w) = w$. -/
theorem gradient_intendedQuadObj (w : EuclideanSpace ℝ (Fin 2)) :
    ∇ intendedQuadObj w = w :=
  (hasGradientAt_iff_hasFDerivAt.2
    ((hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 2))).hasFDerivAt w)).gradient

/-- `intendedQuadObj` has $1$-Lipschitz gradient $\nabla F(w) = w$. -/
theorem hasLipschitzGrad_intendedQuadObj :
    HasLipschitzGrad 1 intendedQuadObj (∇ intendedQuadObj) := by
  have h : ∇ intendedQuadObj = id := funext gradient_intendedQuadObj
  rw [h]; exact hasLipschitzGrad_half_norm_sq

/-- `intendedQuadObj` satisfies Assumption 3.1 (`IsLSmoothBoundedBelow`) with $L = 1$ and
$F_{\mathrm{low}} = 0$. -/
theorem isLSmoothBoundedBelow_intendedQuadObj :
    IsLSmoothBoundedBelow intendedQuadObj 1 0 where
  lipschitzGrad := hasLipschitzGrad_intendedQuadObj
  bddBelow w := by unfold intendedQuadObj; positivity

/-- `intendedQuadObj` satisfies Assumption 2.4 (`OldSmoothnessAssumption`) with
$F_{\mathrm{low}} = 0$, $D = 1$, $\epsilon = 1$, and $\beta = 0$. -/
theorem oldSmoothnessAssumption_intendedQuadObj :
    OldSmoothnessAssumption intendedQuadObj 0 1 1 0 where
  contDiff_three := (contDiff_norm_sq ℝ).div_const 2
  bddBelow w := by unfold intendedQuadObj; positivity
  d_nonneg := zero_le_one
  eps_nonneg := zero_le_one
  beta_nonneg := le_rfl
  beta_lt_pi_div_two := by positivity
  norm_grad_ge w _ := by rw [gradient_intendedQuadObj]; nlinarith [norm_nonneg w]
  cos_beta_le w hw := by
    rw [gradient_intendedQuadObj, Real.cos_zero, real_inner_self_eq_norm_sq, sq]
    have hpos : 0 < ‖w‖ * ‖w‖ := by nlinarith
    rw [div_self hpos.ne']

/-- Concrete BRSGD deterministic trajectory $x_{k+1} = x_k - \alpha_k x_k$ on $\mathbb{R}^2$
driven by $\alpha_k = \text{powerLawStepSeq}(\pi/6, 1, 1, 3/4)(k)$ from initial point $w_0$. -/
def intendedTrajectory (w₀ : EuclideanSpace ℝ (Fin 2)) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => w₀
  | k + 1 => intendedTrajectory w₀ k -
      powerLawStepSeq (Real.pi / 6) 1 1 (3 / 4) k • intendedTrajectory w₀ k

/-- Concrete non-degenerate intended-domain verification on $\mathbb{R}^2$ ($d = 2$) with $m = 5$
nodes, $q = 1$ Byzantine adversary ($m = 5 > 2q + 2 = 4$, so $\eta(5, 1) > 0$), resilience angle
$\alpha = \pi / 6 \in [0, \pi / 2)$, power-law exponent $p = 3 / 4 \in (1/2, 1)$, and
$F(w) = \frac{1}{2} \|w\|^2$: jointly instantiates `IsLSmoothBoundedBelow`,
`OldSmoothnessAssumption`, `IsAdaptedBrsgd`, `IsAlphaByzantineResilient`,
`IsWeakByzantineResilient`, `HasExpectedSmoothGrad`, and `OldGradientAssumption`, and applies
Theorem 2.6, Theorem 3.4, Corollary 3.6, and Corollary 4.1. -/
theorem intendedDomain_step_and_eta_nonvacuity
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) (w₀ : EuclideanSpace ℝ (Fin 2)) :
    let step := powerLawStepSeq (Real.pi / 6) 1 1 (3 / 4)
    let w : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k _ ↦ intendedTrajectory w₀ k
    2 * 1 + 2 < 5 ∧
      0 < blanchardEta 5 1 ∧
      IsLSmoothBoundedBelow intendedQuadObj 1 0 ∧
      OldSmoothnessAssumption intendedQuadObj 0 1 1 0 ∧
      IsAdaptedBrsgd ℱ μ step w w w ∧
      IsAlphaByzantineResilient ℱ μ intendedQuadObj w w w (Real.pi / 6) (1 / 2) (1 / 2) ∧
      IsWeakByzantineResilient ℱ μ intendedQuadObj w w w (Real.pi / 6) 1 ∧
      HasExpectedSmoothGrad ℱ μ intendedQuadObj 0 w w 0 1 0 ∧
      OldGradientAssumption ℱ μ intendedQuadObj w w 0 1 0 1 0 1 ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖∇ intendedQuadObj (w k ω)‖) atTop (nhds 0)) ∧
      Tendsto (fun K ↦ sInf ((expectedGradNorm μ intendedQuadObj w) '' Set.Iio K))
        atTop (nhds 0) ∧
      Tendsto (fun K ↦ expectedSelectedIterate 1 0 (step 0) step K
        (expectedGradNorm μ intendedQuadObj w)) atTop (nhds 0) ∧
      ((fun K : ℕ ↦ sInf ((expectedGradNorm μ intendedQuadObj w) '' Set.Iio K)) =O[atTop]
        (fun K : ℕ ↦ 1 / (K : ℝ) ^ ((1 - (3 / 4 : ℝ)) / 2))) ∧
      (step 0) ^ 2 / (2 * (3 / 4 : ℝ) - 1) *
          (2 * (3 / 4 : ℝ) - 2 + 1 / (2 : ℝ) ^ (2 * (3 / 4 : ℝ) - 1)) <
        ∑ k ∈ Finset.range 2, (step k) ^ 2 := by
  intro step w
  have hmq : 2 * 1 + 2 < 5 := by decide
  have hα0 : 0 ≤ Real.pi / 6 := by positivity
  have hα : Real.pi / 6 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hp_low : (1 / 2 : ℝ) < 3 / 4 := by norm_num
  have hp_high : (3 / 4 : ℝ) < 1 := by norm_num
  have hproc : IsAdaptedBrsgd ℱ μ step w w w :=
    { step_pos := powerLawStepSeq_pos hα0 hα zero_lt_one zero_lt_one (3 / 4)
      adapted_w := fun _ ↦ stronglyMeasurable_const, integrable_w := fun _ ↦ integrable_const _
      integrable_sq_w := fun k ↦ integrable_const (‖intendedTrajectory w₀ k‖ ^ 2)
      integrable_A := fun _ ↦ integrable_const _, integrable_G := fun _ ↦ integrable_const _
      integrable_sq_A := fun k ↦ integrable_const (‖intendedTrajectory w₀ k‖ ^ 2)
      integrable_sq_G := fun k ↦ integrable_const (‖intendedTrajectory w₀ k‖ ^ 2)
      update_eq := fun _ _ ↦ rfl }
  have hres : IsAlphaByzantineResilient ℱ μ intendedQuadObj w w w (Real.pi / 6) (1 / 2) (1 / 2) :=
    { alpha_nonneg := hα0, alpha_lt_pi_div_two := hα, c1_pos := by norm_num, c2_pos := by norm_num
      inner_condExp_ge := fun k ↦ by
        rw [condExp_const (ℱ.le k)]
        refine Eventually.of_forall fun ω ↦ ?_
        dsimp [w]; rw [gradient_intendedQuadObj, real_inner_self_eq_norm_sq]
        have hsin0 : 0 ≤ Real.sin (Real.pi / 6) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos])
        nlinarith [sq_nonneg ‖intendedTrajectory w₀ k‖]
      condExp_norm_sq_le := fun k ↦ by
        simp only [w, condExp_const (ℱ.le k)]; exact Eventually.of_forall fun _ ↦ by ring_nf; rfl
      condExp_norm_cube_le := ⟨1, 0, 0, fun k ↦ by
        simp only [w, condExp_const (ℱ.le k)]; exact Eventually.of_forall fun _ ↦ by ring_nf; rfl⟩
      condExp_norm_fourth_le := ⟨1, 0, 0, 0, 0, fun k ↦ by
        simp only [w, condExp_const (ℱ.le k)]; exact Eventually.of_forall fun _ ↦ by ring_nf; rfl⟩ }
  have hweak : IsWeakByzantineResilient ℱ μ intendedQuadObj w w w (Real.pi / 6) 1 := by
    have h1 := hres.toIsWeakByzantineResilient hproc.integrable_G hproc.integrable_sq_G
    norm_num at h1; exact h1
  have hgrad : HasExpectedSmoothGrad ℱ μ intendedQuadObj 0 w w 0 1 0 :=
    { a_nonneg := le_rfl, b_nonneg := zero_le_one, c_nonneg := le_rfl
      unbiased := fun k ↦ by
        rw [condExp_const (ℱ.le k)]
        exact Eventually.of_forall fun _ ↦ (gradient_intendedQuadObj _).symm
      condExp_norm_sq_le := fun k ↦ by
        simp only [w, condExp_const (ℱ.le k)]
        exact Eventually.of_forall fun _ ↦ by rw [gradient_intendedQuadObj]; linarith }
  have hold_grad : OldGradientAssumption ℱ μ intendedQuadObj w w 0 1 0 1 0 1 :=
    { unbiased := hgrad.unbiased, a4_nonneg := le_rfl, b4_nonneg := zero_le_one
      a2_nonneg := le_rfl, b2_nonneg := zero_le_one, a3_nonneg := le_rfl, b3_nonneg := zero_le_one
      condExp_norm_sq_le := fun k ↦ by
        simp only [w, condExp_const (ℱ.le k)]; exact Eventually.of_forall fun _ ↦ by linarith
      condExp_norm_cube_le := fun k ↦ by
        simp only [w, condExp_const (ℱ.le k)]; exact Eventually.of_forall fun _ ↦ by linarith
      condExp_norm_fourth_le := fun k ↦ by
        simp only [w, condExp_const (ℱ.le k)]; exact Eventually.of_forall fun _ ↦ by linarith }
  have heta : ∀ k : ℕ, ∀ᵐ ω ∂μ,
      blanchardEta 5 1 *
          Real.sqrt (μ[fun ω' ↦ ‖w k ω' - ∇ intendedQuadObj (w k ω')‖ ^ 2 | ℱ k] ω) ≤
        Real.sin (Real.pi / 6) * ‖∇ intendedQuadObj (w k ω)‖ := fun k ↦ by
    have hzero : (fun ω' : Ω ↦ ‖w k ω' - ∇ intendedQuadObj (w k ω')‖ ^ 2) = fun _ ↦ 0 := by
      ext ω'; dsimp [w]; rw [gradient_intendedQuadObj, sub_self, norm_zero, sq, mul_zero]
    rw [hzero, condExp_const (ℱ.le k)]
    refine Eventually.of_forall fun _ ↦ ?_
    rw [Real.sqrt_zero, mul_zero]
    have : 0 ≤ Real.sin (Real.pi / 6) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos])
    positivity
  have hanti : Antitone step :=
    powerLawStepSeq_antitone hα0 hα zero_lt_one zero_lt_one (by norm_num)
  have hsum_sq : Summable (fun k ↦ (step k) ^ 2) := summable_sq_powerLawStepSeq hp_low
  have hnot_sum : ¬ Summable step :=
    not_summable_powerLawStepSeq hα0 hα zero_lt_one zero_lt_one hp_high.le
  have htend_inv :=
    tendsto_inv_mul_powerLawStepSeq_zero (α := Real.pi / 6) (L := 1) (B' := 1) hp_high
  have hproc1 : IsAdaptedBrsgd ℱ μ (powerLawStepSeq (Real.pi / 6) 1 (1 * 1) (3 / 4)) w w w := by
    simpa only [mul_one] using hproc
  have hstep0 : step 0 ≤ (1 - Real.sin (Real.pi / 6)) / (1 * (1 * 1)) := by
    simp [step, powerLawStepSeq_zero]
  have hangle : ∀ k : ℕ, ∀ᵐ ω ∂μ,
      Real.cos (Real.pi / 6) * (‖μ[w k | ℱ k] ω‖ * ‖∇ intendedQuadObj (w k ω)‖) ≤
        ⟪μ[w k | ℱ k] ω, ∇ intendedQuadObj (w k ω)⟫ := fun k ↦ by
    rw [condExp_const (ℱ.le k)]
    refine Eventually.of_forall fun _ ↦ ?_
    dsimp [w]
    rw [gradient_intendedQuadObj, real_inner_self_eq_norm_sq, sq]
    have hcos_le : Real.cos (Real.pi / 6) ≤ 1 := Real.cos_le_one _
    nlinarith [sq_nonneg ‖intendedTrajectory w₀ k‖]
  exact ⟨hmq, blanchardEta_pos hmq, isLSmoothBoundedBelow_intendedQuadObj,
    oldSmoothnessAssumption_intendedQuadObj, hproc, hres, hweak, hgrad, hold_grad,
    thm_old_convergence hres oldSmoothnessAssumption_intendedQuadObj
      hold_grad hproc (by linarith) hmq heta hangle hnot_sum hsum_sq,
    thm_main_convergence isLSmoothBoundedBelow_intendedQuadObj hproc hweak hgrad hanti hstep0
      hsum_sq htend_inv,
    by simpa only [zero_mul] using
      cor_convergence_random_iterate isLSmoothBoundedBelow_intendedQuadObj hproc hweak hgrad
        hanti hstep0 hsum_sq htend_inv,
    cor_complexity_isBigO isLSmoothBoundedBelow_intendedQuadObj hweak hgrad hp_low hp_high hproc1,
    errata_eq_4_7_unedited_rhs_lt_sum_sq hα0 hα zero_lt_one zero_lt_one hp_low
      (K := 2) (by decide)⟩

end NonVacuity

end Papers.arxiv_2208_11879
