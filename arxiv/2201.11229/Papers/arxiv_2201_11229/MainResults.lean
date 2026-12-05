/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Munirah Alotaibi, Mohamed Jleli, Maria
   Alessandra Ragusa, Bessem Samet, "On the absence of global weak solutions for a nonlinear
   time-fractional Schr\"odinger equation", arXiv:2201.11229, https://arxiv.org/abs/2201.11229.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
module

public import Papers.arxiv_2201_11229.BlowupBounds
public import Papers.arxiv_2201_11229.Examples
public import Papers.arxiv_2201_11229.TestFunctions

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Nonexistence of Global Weak Solutions for a Time-Fractional Schrödinger Equation

This module formalizes all main nonexistence results, parameter-regime remarks, and concrete
initial-value problem examples from Sections 3 and 4 of Alotaibi, Jleli, Ragusa, and Samet
(`arXiv:2201.11229`) for the nonlinear time-fractional Schrödinger Cauchy problem
$$i^\alpha \mathcal{D}_{a|t}^\alpha u + \Delta u
  = \lambda \left(\ln \frac{t}{a}\right)^\gamma |u|^p,
  \qquad t > a,\quad x \in \mathbb{R}^N, \qquad u(a, x) = f(x).$$

## Main declarations

* `Papers.arxiv_2201_11229.theorem_3_1`: nonexistence of global weak solutions for
  $\gamma > -\alpha$, $\gamma(N\alpha - 2) < 2\alpha$, and
  $\max\{1, 1+\gamma\} < p < 1 + \frac{2(\alpha+\gamma)}{N\alpha}$ (`Theorem \ref{T1}`).
* `Papers.arxiv_2201_11229.remark_3_1`: nonemptiness of the subcritical exponent interval
  $\bigl(\max\{1, 1+\gamma\}, 1 + \frac{2(\alpha+\gamma)}{N\alpha}\bigr)$ (`Remark 3.1`).
* `Papers.arxiv_2201_11229.theorem_3_2`: nonexistence of global weak solutions for $\gamma > 0$
  and $1 + \gamma < p < 1 + \frac{\gamma}{\alpha}$ (`Theorem \ref{T2}`).
* `Papers.arxiv_2201_11229.corollary_3_1`: combined nonexistence criterion for $\gamma > 0$,
  $\gamma(N\alpha - 2) < 2\alpha$, and
  $1 + \gamma < p < \max\bigl\{1 + \frac{2(\alpha+\gamma)}{N\alpha},
  1 + \frac{\gamma}{\alpha}\bigr\}$ (`Corollary \ref{CR1}`).
* `Papers.arxiv_2201_11229.remark_3_2_i`, `Papers.arxiv_2201_11229.remark_3_2_ii`: explicit
  evaluation of the critical exponent maximum for $\gamma > 0$ and low dimensions $N \in \{1, 2\}$
  (`Remark \ref{RK-Cor}`).
* `Papers.arxiv_2201_11229.example_3_1`, `Papers.arxiv_2201_11229.example_3_2`,
  `Papers.arxiv_2201_11229.example_3_3`: nonexistence of global weak solutions for the three
  concrete initial-value problems (`Examples 3.1–3.3`, `\eqref{P-ex1}`–`\eqref{P-ex3}`).

## Source correspondence

* Theorem 3.1: `theorem_3_1`.
* Remark 3.1: `remark_3_1`.
* Theorem 3.2: `theorem_3_2`.
* Corollary 3.1: `corollary_3_1`.
* Remark 3.2: `remark_3_2_i`, `remark_3_2_ii`.
* Example 3.1: `example_3_1`.
* Example 3.2: `example_3_2`.
* Example 3.3: `example_3_3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_11229

open MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal Topology

noncomputable section

/-! ### Dominated convergence and asymptotic limit helpers -/

/-- Passing to the limit $R_n = n + 1 \to \infty$ in the spatial cutoff integral
$\int_{\mathbb{R}^N} (c_1 \Re f(x) + c_2 \Im f(x)) (\xi_{R_n}(x))^\ell\,dx$ via the dominated
convergence theorem (`f ∈ L¹(ℝ^N, ℂ)`). -/
private lemma tendsto_cutoff_seq_integral {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℂ} (hf : MeasureTheory.Integrable f)
    (c1 c2 : ℝ) (ℓ : ℕ) {ξ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hξ_props : ∀ {R : ℝ}, 1 ≤ R →
      ContDiff ℝ ∞ (ξ R) ∧
      (∀ x, 0 ≤ ξ R x ∧ ξ R x ≤ 1) ∧
      (∀ x, ‖x‖ < R → ξ R x = 1) ∧
      tsupport (ξ R) ⊆ Metric.closedBall 0 (2 * R) ∧
      HasCompactSupport (ξ R)) :
    Tendsto
      (fun n : ℕ ↦ ∫ x, (c1 * (f x).re + c2 * (f x).im) * (ξ ((n : ℝ) + 1) x) ^ ℓ)
      atTop
      (𝓝 (∫ x, (c1 * (f x).re + c2 * (f x).im))) := by
  have hlin : Integrable (fun x ↦ c1 * (f x).re + c2 * (f x).im) :=
    (hf.re.const_mul c1).add (hf.im.const_mul c2)
  refine tendsto_integral_of_dominated_convergence
    (bound := fun x ↦ (|c1| + |c2|) * ‖f x‖) ?_ (hf.norm.const_mul (|c1| + |c2|)) ?_ ?_
  · intro n
    have hR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨hcd, _, _, _, _⟩ := hξ_props hR
    have hpow_meas : AEStronglyMeasurable (fun x ↦ (ξ ((n : ℝ) + 1) x) ^ ℓ) volume :=
      (hcd.continuous.pow ℓ).aestronglyMeasurable
    exact hlin.aestronglyMeasurable.mul hpow_meas
  · intro n
    have hR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨_, hrng, _, _, _⟩ := hξ_props hR
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (hrng x).1 ℓ)]
    have hpow_le : (ξ ((n : ℝ) + 1) x) ^ ℓ ≤ 1 := pow_le_one₀ (hrng x).1 (hrng x).2
    have hlin_abs : |c1 * (f x).re + c2 * (f x).im| ≤ (|c1| + |c2|) * ‖f x‖ := by
      calc
        |c1 * (f x).re + c2 * (f x).im|
          ≤ |c1 * (f x).re| + |c2 * (f x).im| := abs_add_le _ _
        _ = |c1| * |(f x).re| + |c2| * |(f x).im| := by rw [abs_mul, abs_mul]
        _ ≤ |c1| * ‖f x‖ + |c2| * ‖f x‖ := by
            gcongr
            · exact Complex.abs_re_le_norm (f x)
            · exact Complex.abs_im_le_norm (f x)
        _ = (|c1| + |c2|) * ‖f x‖ := by ring
    calc
      |c1 * (f x).re + c2 * (f x).im| * (ξ ((n : ℝ) + 1) x) ^ ℓ
        ≤ ((|c1| + |c2|) * ‖f x‖) * 1 :=
          mul_le_mul hlin_abs hpow_le (pow_nonneg (hrng x).1 ℓ) (by positivity)
      _ = (|c1| + |c2|) * ‖f x‖ := mul_one _
  · refine Eventually.of_forall fun x ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖
    refine tendsto_const_nhds.congr' ?_
    rw [Filter.EventuallyEq, eventually_atTop]
    refine ⟨M, fun n hn ↦ ?_⟩
    have hR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨_, _, hball, _, _⟩ := hξ_props hR
    have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hx_lt : ‖x‖ < (n : ℝ) + 1 := by linarith
    rw [hball x hx_lt, one_pow, mul_one]

/-- Negative real powers of $R_n = n + 1$ vanish as $n \to \infty$. -/
private lemma tendsto_nat_add_one_rpow_neg {σ : ℝ} (hσ : σ < 0) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ σ) atTop (𝓝 0) := by
  have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hpos_pow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-σ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < -σ)).comp hbase
  have hinv := hpos_pow.inv_tendsto_atTop
  refine hinv.congr fun n ↦ ?_
  dsimp only [Pi.inv_apply]
  have hn_pos : 0 < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Real.rpow_neg hn_pos.le, inv_inv]

/-! ### Main nonexistence theorems and remarks (Section 3) -/

/-- **Theorem 3.1**:
Let $N \ge 1$, $a > 0$, $0 < \alpha < 1$, $\gamma > -\alpha$, $\gamma(N\alpha - 2) < 2\alpha$, and
$$\max\{1, 1+\gamma\} < p < 1 + \frac{2(\alpha+\gamma)}{N\alpha}.$$
If the initial datum $f \in L^1(\mathbb{R}^N, \mathbb{C})$ satisfies
$$\lambda_1 \int_{\mathbb{R}^N} (r_\alpha f_1(x) - s_\alpha f_2(x))\,dx > 0
  \quad\text{or}\quad
  \lambda_2 \int_{\mathbb{R}^N} (s_\alpha f_1(x) + r_\alpha f_2(x))\,dx > 0,$$
then the nonlinear time-fractional Schrödinger Cauchy problem admits no global weak solution. -/
theorem theorem_3_1 {N : ℕ} (hN : 1 ≤ N) {a α : ℝ} (ha : 0 < a) (hα0 : 0 < α) (hα1 : α < 1)
    {lam : ℂ} {γ p : ℝ}
    (hp1 : max 1 (1 + γ) < p) (hp2 : p < 1 + 2 * (α + γ) / ((N : ℝ) * α))
    {f : EuclideanSpace ℝ (Fin N) → ℂ} (hf : InitialSignCondition α lam f)
    {u : ℝ × EuclideanSpace ℝ (Fin N) → ℂ} :
    ¬ IsGlobalWeakSolution N a α lam γ p f u := by
  intro hu
  have hp : 1 < p := lt_of_le_of_lt (le_max_left 1 (1 + γ)) hp1
  have h1γ : 1 + γ < p := lt_of_le_of_lt (le_max_right 1 (1 + γ)) hp1
  have hγ : γ < p - 1 := by linarith
  have hp_sub_pos : 0 < p - 1 := sub_pos.mpr hp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNα_pos : 0 < (N : ℝ) * α := mul_pos hN_pos hα0
  let σ : ℝ := ((N : ℝ) * α * (p - 1) - 2 * (α + γ)) / (α * (p - 1))
  have hσ_neg : σ < 0 := by
    have hp2' : p - 1 < 2 * (α + γ) / ((N : ℝ) * α) := by linarith
    have hnum : (N : ℝ) * α * (p - 1) < 2 * (α + γ) := by
      have hmul := (lt_div_iff₀ hNα_pos).mp hp2'
      linarith
    exact div_neg_of_neg_of_pos (sub_neg.mpr hnum) (mul_pos hα0 hp_sub_pos)
  have hexp1 : (2 / α) * (α - (γ + α * p) / (p - 1)) + (N : ℝ) = σ := by
    dsimp only [σ]
    have hα_ne : α ≠ 0 := hα0.ne'
    have hp1_ne : p - 1 ≠ 0 := hp_sub_pos.ne'
    field_simp
    ring
  have hexp2 : (2 / α) * (α - γ / (p - 1)) + ((N : ℝ) - 2 * p / (p - 1)) = σ := by
    dsimp only [σ]
    have hα_ne : α ≠ 0 := hα0.ne'
    have hp1_ne : p - 1 ≠ 0 := hp_sub_pos.ne'
    field_simp
    ring
  obtain ⟨hf_int, hsign⟩ := hf
  let rα : ℝ := Real.cos (Real.pi * α / 2)
  let sα : ℝ := Real.sin (Real.pi * α / 2)
  rcases hsign with hpos1 | hpos2
  · have hlam1 : lam.re ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hpos1
      exact lt_irrefl 0 hpos1
    obtain ⟨C0, ℓ, ξ, _, _, hξ_props, hbound⟩ :=
      aPriori_cutoff_bound_re hu ha hα0 hα1 hp hγ hlam1
    have hlim_lhs :
        Tendsto
          (fun n : ℕ ↦
            lam.re * ∫ x, (rα * (f x).re - sα * (f x).im) * (ξ ((n : ℝ) + 1) x) ^ ℓ)
          atTop
          (𝓝 (lam.re * ∫ x, (rα * (f x).re - sα * (f x).im))) := by
      have hseq := tendsto_cutoff_seq_integral hf_int rα (-sα) ℓ hξ_props
      have hcongr :
          (fun n : ℕ ↦
            lam.re * ∫ x, (rα * (f x).re - sα * (f x).im) * (ξ ((n : ℝ) + 1) x) ^ ℓ) =
          (fun n : ℕ ↦
            lam.re * ∫ x, (rα * (f x).re + -sα * (f x).im) * (ξ ((n : ℝ) + 1) x) ^ ℓ) := by
        ext n
        simp only [sub_eq_add_neg, neg_mul]
      rw [hcongr]
      have hlim_eq :
          lam.re * ∫ x, (rα * (f x).re - sα * (f x).im) =
          lam.re * ∫ x, (rα * (f x).re + -sα * (f x).im) := by
        simp only [sub_eq_add_neg, neg_mul]
      rw [hlim_eq]
      exact hseq.const_mul lam.re
    have hlim_rhs : Tendsto (fun n : ℕ ↦ C0 * (2 * ((n : ℝ) + 1) ^ σ)) atTop (𝓝 0) := by
      have h0 := ((tendsto_nat_add_one_rpow_neg hσ_neg).const_mul 2).const_mul C0
      simpa only [mul_zero] using h0
    have hle_seq : ∀ n : ℕ,
        lam.re * ∫ x, (rα * (f x).re - sα * (f x).im) * (ξ ((n : ℝ) + 1) x) ^ ℓ ≤
          C0 * (2 * ((n : ℝ) + 1) ^ σ) := by
      intro n
      let R : ℝ := (n : ℝ) + 1
      have hR : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hR_pos : 0 < R := zero_lt_one.trans_le hR
      let T : ℝ := a * Real.exp (R ^ (2 / α))
      have haT : a < T := by
        have hexp_gt : 1 < Real.exp (R ^ (2 / α)) :=
          Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos hR_pos _)
        calc
          a = a * 1 := (mul_one a).symm
          _ < a * Real.exp (R ^ (2 / α)) := mul_lt_mul_of_pos_left hexp_gt ha
      have hlog : Real.log (T / a) = R ^ (2 / α) := by
        dsimp only [T]
        rw [mul_div_cancel_left₀ _ ha.ne', Real.log_exp]
      have hterm1 :
          (Real.log (T / a)) ^ (α - (γ + α * p) / (p - 1)) * R ^ (N : ℝ) = R ^ σ := by
        rw [hlog, ← Real.rpow_mul hR_pos.le, ← Real.rpow_add hR_pos, hexp1]
      have hterm2 :
          (Real.log (T / a)) ^ (α - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1)) = R ^ σ := by
        rw [hlog, ← Real.rpow_mul hR_pos.le, ← Real.rpow_add hR_pos, hexp2]
      have hb := hbound haT hR
      dsimp only at hb
      rw [hterm1, hterm2, ← two_mul] at hb
      exact hb
    have hle_lim := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hle_seq)
    linarith
  · have hlam2 : lam.im ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hpos2
      exact lt_irrefl 0 hpos2
    obtain ⟨C0, ℓ, ξ, _, _, hξ_props, hbound⟩ :=
      aPriori_cutoff_bound_im hu ha hα0 hα1 hp hγ hlam2
    have hlim_lhs :
        Tendsto
          (fun n : ℕ ↦
            lam.im * ∫ x, (sα * (f x).re + rα * (f x).im) * (ξ ((n : ℝ) + 1) x) ^ ℓ)
          atTop
          (𝓝 (lam.im * ∫ x, (sα * (f x).re + rα * (f x).im))) :=
      (tendsto_cutoff_seq_integral hf_int sα rα ℓ hξ_props).const_mul lam.im
    have hlim_rhs : Tendsto (fun n : ℕ ↦ C0 * (2 * ((n : ℝ) + 1) ^ σ)) atTop (𝓝 0) := by
      have h0 := ((tendsto_nat_add_one_rpow_neg hσ_neg).const_mul 2).const_mul C0
      simpa only [mul_zero] using h0
    have hle_seq : ∀ n : ℕ,
        lam.im * ∫ x, (sα * (f x).re + rα * (f x).im) * (ξ ((n : ℝ) + 1) x) ^ ℓ ≤
          C0 * (2 * ((n : ℝ) + 1) ^ σ) := by
      intro n
      let R : ℝ := (n : ℝ) + 1
      have hR : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hR_pos : 0 < R := zero_lt_one.trans_le hR
      let T : ℝ := a * Real.exp (R ^ (2 / α))
      have haT : a < T := by
        have hexp_gt : 1 < Real.exp (R ^ (2 / α)) :=
          Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos hR_pos _)
        calc
          a = a * 1 := (mul_one a).symm
          _ < a * Real.exp (R ^ (2 / α)) := mul_lt_mul_of_pos_left hexp_gt ha
      have hlog : Real.log (T / a) = R ^ (2 / α) := by
        dsimp only [T]
        rw [mul_div_cancel_left₀ _ ha.ne', Real.log_exp]
      have hterm1 :
          (Real.log (T / a)) ^ (α - (γ + α * p) / (p - 1)) * R ^ (N : ℝ) = R ^ σ := by
        rw [hlog, ← Real.rpow_mul hR_pos.le, ← Real.rpow_add hR_pos, hexp1]
      have hterm2 :
          (Real.log (T / a)) ^ (α - γ / (p - 1)) * R ^ ((N : ℝ) - 2 * p / (p - 1)) = R ^ σ := by
        rw [hlog, ← Real.rpow_mul hR_pos.le, ← Real.rpow_add hR_pos, hexp2]
      have hb := hbound haT hR
      dsimp only at hb
      rw [hterm1, hterm2, ← two_mul] at hb
      exact hb
    have hle_lim := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hle_seq)
    linarith

/-- **Remark 3.1**:
Under the conditions $\gamma > -\alpha$ and $\gamma(N\alpha - 2) < 2\alpha$ ($N \ge 1$,
$\alpha > 0$), the subcritical exponent interval
$\bigl(\max\{1, 1+\gamma\}, 1 + \frac{2(\alpha+\gamma)}{N\alpha}\bigr)$ is nonempty. -/
theorem remark_3_1 {N : ℕ} (hN : 1 ≤ N) {α γ : ℝ} (hα : 0 < α)
    (hγα : -α < γ) (hγN : γ * ((N : ℝ) * α - 2) < 2 * α) :
    ∃ p : ℝ, max 1 (1 + γ) < p ∧ p < 1 + 2 * (α + γ) / ((N : ℝ) * α) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNα_pos : 0 < (N : ℝ) * α := mul_pos hN_pos hα
  have h1 : (1 : ℝ) < 1 + 2 * (α + γ) / ((N : ℝ) * α) := by
    have hpos : 0 < 2 * (α + γ) / ((N : ℝ) * α) := div_pos (by linarith) hNα_pos
    linarith
  have h2 : 1 + γ < 1 + 2 * (α + γ) / ((N : ℝ) * α) := by
    have hlt : γ < 2 * (α + γ) / ((N : ℝ) * α) := by
      rw [lt_div_iff₀ hNα_pos]
      linarith
    linarith
  exact exists_between (max_lt h1 h2)

/-- **Theorem 3.2**:
Let $a > 0$, $0 < \alpha < 1$, $\gamma > 0$, and
$$1 + \gamma < p < 1 + \frac{\gamma}{\alpha}.$$
If the initial datum $f \in L^1(\mathbb{R}^N, \mathbb{C})$ satisfies
$$\lambda_1 \int_{\mathbb{R}^N} (r_\alpha f_1(x) - s_\alpha f_2(x))\,dx > 0
  \quad\text{or}\quad
  \lambda_2 \int_{\mathbb{R}^N} (s_\alpha f_1(x) + r_\alpha f_2(x))\,dx > 0,$$
then the nonlinear time-fractional Schrödinger Cauchy problem admits no global weak solution. -/
theorem theorem_3_2 {N : ℕ} {a α : ℝ} (ha : 0 < a) (hα0 : 0 < α) (hα1 : α < 1)
    {lam : ℂ} {γ p : ℝ} (hγ0 : 0 < γ)
    (hp1 : 1 + γ < p) (hp2 : p < 1 + γ / α)
    {f : EuclideanSpace ℝ (Fin N) → ℂ} (hf : InitialSignCondition α lam f)
    {u : ℝ × EuclideanSpace ℝ (Fin N) → ℂ} :
    ¬ IsGlobalWeakSolution N a α lam γ p f u := by
  intro hu
  have hp : 1 < p := by linarith
  have hγ : γ < p - 1 := by linarith
  have hp_sub_pos : 0 < p - 1 := sub_pos.mpr hp
  have he1_neg : α - (γ + α * p) / (p - 1) < 0 := by
    have heq : α - (γ + α * p) / (p - 1) = -((α + γ) / (p - 1)) := by
      have hp1_ne : p - 1 ≠ 0 := hp_sub_pos.ne'
      field_simp
      ring
    rw [heq]
    exact neg_lt_zero.mpr (div_pos (by linarith) hp_sub_pos)
  have he2_neg : α - γ / (p - 1) < 0 := by
    have hp2' : p - 1 < γ / α := by linarith
    have hmul : α * (p - 1) < γ := by
      have h := (lt_div_iff₀ hα0).mp hp2'
      linarith
    have heq : α - γ / (p - 1) = (α * (p - 1) - γ) / (p - 1) := by
      have hp1_ne : p - 1 ≠ 0 := hp_sub_pos.ne'
      field_simp
    rw [heq]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hmul) hp_sub_pos
  obtain ⟨hf_int, hsign⟩ := hf
  let rα : ℝ := Real.cos (Real.pi * α / 2)
  let sα : ℝ := Real.sin (Real.pi * α / 2)
  rcases hsign with hpos1 | hpos2
  · have hlam1 : lam.re ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hpos1
      exact lt_irrefl 0 hpos1
    obtain ⟨C0, ℓ, ξ, _, _, hξ_props, hbound⟩ :=
      aPriori_cutoff_bound_re hu ha hα0 hα1 hp hγ hlam1
    have hlim_R :
        Tendsto
          (fun n : ℕ ↦
            lam.re * ∫ x, (rα * (f x).re - sα * (f x).im) * (ξ ((n : ℝ) + 1) x) ^ ℓ)
          atTop
          (𝓝 (lam.re * ∫ x, (rα * (f x).re - sα * (f x).im))) := by
      have hseq := tendsto_cutoff_seq_integral hf_int rα (-sα) ℓ hξ_props
      have hcongr :
          (fun n : ℕ ↦
            lam.re * ∫ x, (rα * (f x).re - sα * (f x).im) * (ξ ((n : ℝ) + 1) x) ^ ℓ) =
          (fun n : ℕ ↦
            lam.re * ∫ x, (rα * (f x).re + -sα * (f x).im) * (ξ ((n : ℝ) + 1) x) ^ ℓ) := by
        ext n
        simp only [sub_eq_add_neg, neg_mul]
      rw [hcongr]
      have hlim_eq :
          lam.re * ∫ x, (rα * (f x).re - sα * (f x).im) =
          lam.re * ∫ x, (rα * (f x).re + -sα * (f x).im) := by
        simp only [sub_eq_add_neg, neg_mul]
      rw [hlim_eq]
      exact hseq.const_mul lam.re
    obtain ⟨n0, hn0⟩ := (hlim_R.eventually (eventually_gt_nhds hpos1)).exists
    let R : ℝ := (n0 : ℝ) + 1
    have hR : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) n0]
    let lhs : ℝ := lam.re * ∫ x, (rα * (f x).re - sα * (f x).im) * (ξ R x) ^ ℓ
    have hlhs_pos : 0 < lhs := hn0
    let cA : ℝ := R ^ (N : ℝ)
    let cB : ℝ := R ^ ((N : ℝ) - 2 * p / (p - 1))
    have hlim_T :
        Tendsto
          (fun m : ℕ ↦
            C0 * (((m : ℝ) + 1) ^ (α - (γ + α * p) / (p - 1)) * cA +
              ((m : ℝ) + 1) ^ (α - γ / (p - 1)) * cB))
          atTop (𝓝 0) := by
      have h1 := (tendsto_nat_add_one_rpow_neg he1_neg).mul_const cA
      have h2 := (tendsto_nat_add_one_rpow_neg he2_neg).mul_const cB
      have hsum := (h1.add h2).const_mul C0
      simpa only [zero_mul, zero_add, mul_zero] using hsum
    have hle_T : ∀ m : ℕ,
        lhs ≤
          C0 * (((m : ℝ) + 1) ^ (α - (γ + α * p) / (p - 1)) * cA +
            ((m : ℝ) + 1) ^ (α - γ / (p - 1)) * cB) := by
      intro m
      let Tm : ℝ := a * Real.exp ((m : ℝ) + 1)
      have haTm : a < Tm := by
        have hm_pos : 0 < (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        calc
          a = a * 1 := (mul_one a).symm
          _ < a * Real.exp ((m : ℝ) + 1) :=
              mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr hm_pos) ha
      have hlog : Real.log (Tm / a) = (m : ℝ) + 1 := by
        dsimp only [Tm]
        rw [mul_div_cancel_left₀ _ ha.ne', Real.log_exp]
      have hb := hbound haTm hR
      dsimp only at hb
      rw [hlog] at hb
      exact hb
    have hlhs_le : lhs ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim_T (Eventually.of_forall hle_T)
    linarith
  · have hlam2 : lam.im ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hpos2
      exact lt_irrefl 0 hpos2
    obtain ⟨C0, ℓ, ξ, _, _, hξ_props, hbound⟩ :=
      aPriori_cutoff_bound_im hu ha hα0 hα1 hp hγ hlam2
    have hlim_R :
        Tendsto
          (fun n : ℕ ↦
            lam.im * ∫ x, (sα * (f x).re + rα * (f x).im) * (ξ ((n : ℝ) + 1) x) ^ ℓ)
          atTop
          (𝓝 (lam.im * ∫ x, (sα * (f x).re + rα * (f x).im))) :=
      (tendsto_cutoff_seq_integral hf_int sα rα ℓ hξ_props).const_mul lam.im
    obtain ⟨n0, hn0⟩ := (hlim_R.eventually (eventually_gt_nhds hpos2)).exists
    let R : ℝ := (n0 : ℝ) + 1
    have hR : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) n0]
    let lhs : ℝ := lam.im * ∫ x, (sα * (f x).re + rα * (f x).im) * (ξ R x) ^ ℓ
    have hlhs_pos : 0 < lhs := hn0
    let cA : ℝ := R ^ (N : ℝ)
    let cB : ℝ := R ^ ((N : ℝ) - 2 * p / (p - 1))
    have hlim_T :
        Tendsto
          (fun m : ℕ ↦
            C0 * (((m : ℝ) + 1) ^ (α - (γ + α * p) / (p - 1)) * cA +
              ((m : ℝ) + 1) ^ (α - γ / (p - 1)) * cB))
          atTop (𝓝 0) := by
      have h1 := (tendsto_nat_add_one_rpow_neg he1_neg).mul_const cA
      have h2 := (tendsto_nat_add_one_rpow_neg he2_neg).mul_const cB
      have hsum := (h1.add h2).const_mul C0
      simpa only [zero_mul, zero_add, mul_zero] using hsum
    have hle_T : ∀ m : ℕ,
        lhs ≤
          C0 * (((m : ℝ) + 1) ^ (α - (γ + α * p) / (p - 1)) * cA +
            ((m : ℝ) + 1) ^ (α - γ / (p - 1)) * cB) := by
      intro m
      let Tm : ℝ := a * Real.exp ((m : ℝ) + 1)
      have haTm : a < Tm := by
        have hm_pos : 0 < (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        calc
          a = a * 1 := (mul_one a).symm
          _ < a * Real.exp ((m : ℝ) + 1) :=
              mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr hm_pos) ha
      have hlog : Real.log (Tm / a) = (m : ℝ) + 1 := by
        dsimp only [Tm]
        rw [mul_div_cancel_left₀ _ ha.ne', Real.log_exp]
      have hb := hbound haTm hR
      dsimp only at hb
      rw [hlog] at hb
      exact hb
    have hlhs_le : lhs ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim_T (Eventually.of_forall hle_T)
    linarith

/-- **Corollary 3.1**:
Let $N \ge 1$, $a > 0$, $0 < \alpha < 1$, $\gamma > 0$, $\gamma(N\alpha - 2) < 2\alpha$, and
$$1 + \gamma < p < \max\left\{1 + \frac{2(\alpha+\gamma)}{N\alpha},
  1 + \frac{\gamma}{\alpha}\right\}.$$
If $f \in L^1(\mathbb{R}^N, \mathbb{C})$ satisfies `InitialSignCondition α lam f`, then the
nonlinear time-fractional Schrödinger Cauchy problem admits no global weak solution. -/
theorem corollary_3_1 {N : ℕ} (hN : 1 ≤ N) {a α : ℝ} (ha : 0 < a) (hα0 : 0 < α) (hα1 : α < 1)
    {lam : ℂ} {γ p : ℝ} (hγ0 : 0 < γ)
    (hp1 : 1 + γ < p)
    (hp2 : p < max (1 + 2 * (α + γ) / ((N : ℝ) * α)) (1 + γ / α))
    {f : EuclideanSpace ℝ (Fin N) → ℂ} (hf : InitialSignCondition α lam f)
    {u : ℝ × EuclideanSpace ℝ (Fin N) → ℂ} :
    ¬ IsGlobalWeakSolution N a α lam γ p f u := by
  rcases lt_max_iff.mp hp2 with hp2_1 | hp2_2
  · have hp1' : max 1 (1 + γ) < p := max_lt (by linarith) hp1
    exact theorem_3_1 hN ha hα0 hα1 hp1' hp2_1 hf
  · exact theorem_3_2 ha hα0 hα1 hγ0 hp1 hp2_2 hf

/-- **Remark 3.2 (i)**:
For $N \ge 1$, $\alpha > 0$, and $\gamma > 0$, the critical exponent maximum equals
$1 + \frac{2(\alpha+\gamma)}{N\alpha}$ when $(N - 2)\gamma < 2\alpha$, and equals
$1 + \frac{\gamma}{\alpha}$ when $2\alpha \le (N - 2)\gamma$. -/
theorem remark_3_2_i {N : ℕ} (hN : 1 ≤ N) {α γ : ℝ} (hα : 0 < α) :
    (((N : ℝ) - 2) * γ < 2 * α →
      max (1 + 2 * (α + γ) / ((N : ℝ) * α)) (1 + γ / α) =
        1 + 2 * (α + γ) / ((N : ℝ) * α)) ∧
    (2 * α ≤ ((N : ℝ) - 2) * γ →
      max (1 + 2 * (α + γ) / ((N : ℝ) * α)) (1 + γ / α) = 1 + γ / α) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNα_pos : 0 < (N : ℝ) * α := mul_pos hN_pos hα
  have hdiff :
      (1 + 2 * (α + γ) / ((N : ℝ) * α)) - (1 + γ / α) =
        (2 * α - ((N : ℝ) - 2) * γ) / ((N : ℝ) * α) := by
    have hα_ne : α ≠ 0 := hα.ne'
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    field_simp
    ring
  refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · have hpos : 0 < (1 + 2 * (α + γ) / ((N : ℝ) * α)) - (1 + γ / α) := by
      rw [hdiff]
      exact div_pos (by linarith) hNα_pos
    exact max_eq_left (by linarith)
  · have hnonpos : (1 + 2 * (α + γ) / ((N : ℝ) * α)) - (1 + γ / α) ≤ 0 := by
      rw [hdiff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hNα_pos.le
    exact max_eq_right (by linarith)

/-- **Remark 3.2 (ii)**:
If $N \in \{1, 2\}$, $\alpha > 0$, and $\gamma > 0$, then $(N - 2)\gamma < 2\alpha$, and hence
$\max\bigl\{1 + \frac{2(\alpha+\gamma)}{N\alpha}, 1 + \frac{\gamma}{\alpha}\bigr\} =
1 + \frac{2(\alpha+\gamma)}{N\alpha}$. -/
theorem remark_3_2_ii {N : ℕ} (hN : N = 1 ∨ N = 2) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    ((N : ℝ) - 2) * γ < 2 * α ∧
      max (1 + 2 * (α + γ) / ((N : ℝ) * α)) (1 + γ / α) =
        1 + 2 * (α + γ) / ((N : ℝ) * α) := by
  have hN_le2 : (N : ℝ) ≤ 2 := by
    rcases hN with rfl | rfl <;> norm_num
  have hN_ge1 : 1 ≤ N := by omega
  have hlt : ((N : ℝ) - 2) * γ < 2 * α := by
    have hnonpos : ((N : ℝ) - 2) * γ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le
    linarith
  exact ⟨hlt, (remark_3_2_i hN_ge1 hα).1 hlt⟩

/-! ### Concrete initial-value problem examples (Examples 3.1–3.3) -/

/-- **Example 3.1**:
For $a > 0$, $N \ge 5$, and $1 < p < 1 + \frac{1}{N}$, the initial-value problem
$$\sqrt{i}\,\mathcal{D}_{a|t}^{1/2} u + \Delta u = \left(\ln \frac{t}{a}\right)^{-1/4} |u|^p,
  \qquad u(a, x) = \frac{1}{|x|^{N-1}(1 + |x|^2)}$$
admits no global weak solution. -/
theorem example_3_1 {N : ℕ} (hN : 5 ≤ N) {a p : ℝ} (ha : 0 < a)
    (hp1 : 1 < p) (hp2 : p < 1 + 1 / (N : ℝ))
    {u : ℝ × EuclideanSpace ℝ (Fin N) → ℂ} :
    ¬ IsGlobalWeakSolution N a (1 / 2) 1 (-1 / 4) p (example1Initial N) u := by
  obtain ⟨_, _, h3, h4⟩ := example1_params_valid hN hp1 hp2
  exact theorem_3_1 (by omega) ha (by norm_num) (by norm_num)
    h3 h4 (initialSignCondition_example1Initial hN)

/-- **Example 3.2**:
For $a > 0$, $N \ge 1$, and $1 + \frac{1}{N} < p < 1 + \frac{2}{N} + \frac{4}{N^2}$, the
initial-value problem
$$\sqrt{i}\,\mathcal{D}_{a|t}^{1/2} u + \Delta u = -\left(\ln \frac{t}{a}\right)^{1/N} |u|^p,
  \qquad u(a, x) = i |x|^{2-N} \exp(-|x|^2)$$
admits no global weak solution. -/
theorem example_3_2 {N : ℕ} (hN : 1 ≤ N) {a p : ℝ} (ha : 0 < a)
    (hp1 : 1 + 1 / (N : ℝ) < p) (hp2 : p < 1 + 2 / (N : ℝ) + 4 / (N : ℝ) ^ 2)
    {u : ℝ × EuclideanSpace ℝ (Fin N) → ℂ} :
    ¬ IsGlobalWeakSolution N a (1 / 2) (-1) (1 / (N : ℝ)) p (example2Initial N) u := by
  obtain ⟨h1, _, h3, h4⟩ := example2_params_valid hN hp1 hp2
  exact corollary_3_1 hN ha (by norm_num) (by norm_num)
    h1 h3 h4 (initialSignCondition_example2Initial hN)

/-- **Example 3.3**:
For $a > 0$, $N \ge 3$, and $1 + \frac{1}{N-2} < p < 1 + \frac{2}{N-2}$, the initial-value
problem
$$\sqrt{i}\,\mathcal{D}_{a|t}^{1/2} u + \Delta u = \left(\ln \frac{t}{a}\right)^{1/(N-2)} |u|^p,
  \qquad u(a, x) = \exp(-|x|)$$
admits no global weak solution. -/
theorem example_3_3 {N : ℕ} (hN : 3 ≤ N) {a p : ℝ} (ha : 0 < a)
    (hp1 : 1 + 1 / ((N : ℝ) - 2) < p) (hp2 : p < 1 + 2 / ((N : ℝ) - 2))
    {u : ℝ × EuclideanSpace ℝ (Fin N) → ℂ} :
    ¬ IsGlobalWeakSolution N a (1 / 2) 1 (1 / ((N : ℝ) - 2)) p (example3Initial N) u := by
  obtain ⟨h1, _, h3, h4⟩ := example3_params_valid hN hp1 hp2
  exact corollary_3_1 (by omega) ha (by norm_num) (by norm_num)
    h1 h3 h4 (initialSignCondition_example3Initial hN)

/-- **Non-vacuity of `IsGlobalWeakSolution`**:
When the initial datum $f \equiv 0$ vanishes identically and $p > 0$, the zero function
$u \equiv 0$ is a global weak solution of the Cauchy problem. -/
theorem isGlobalWeakSolution_zero (N : ℕ) (a α : ℝ) (lam : ℂ) (γ p : ℝ) (hp : 0 < p) :
    IsGlobalWeakSolution N a α lam γ p 0 0 := by
  refine ⟨locallyIntegrableOn_zero, ?_, ?_⟩
  · have hfn :
        (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
          Real.log (q.1 / a) ^ γ * ‖(0 : ℝ × EuclideanSpace ℝ (Fin N) → ℂ) q‖ ^ p) = 0 := by
      ext q
      simp only [Pi.zero_apply, norm_zero, Real.zero_rpow hp.ne', mul_zero]
    rw [hfn]
    exact locallyIntegrableOn_zero
  · intro T _ φ _
    simp only [Pi.zero_apply, norm_zero, Real.zero_rpow hp.ne', mul_zero, zero_mul,
      Complex.zero_re, Complex.zero_im, add_zero, sub_zero, integral_zero, and_self]

end

end Papers.arxiv_2201_11229
