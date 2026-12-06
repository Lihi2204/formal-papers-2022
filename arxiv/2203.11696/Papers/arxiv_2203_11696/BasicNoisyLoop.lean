module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Henrik Metsch, Jonathan Neuhauser,
   Jerome Jouffroy, Taous-Meriem Laleg-Kirati, Johann Reger, "Accelerating Extremum Seeking
   Convergence by Richardson Extrapolation Methods", arXiv:2203.11696 (v1),
   https://arxiv.org/abs/2203.11696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11696.BasicAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section IV.B Noisy-Loop Grönwall Bounds and $\mathcal{O}(\epsilon^2)$ Comparison

This module formalizes Section IV.B (, Eq. (21)) and Supplementary Section H
of Metsch, Neuhauser, Jouffroy, Laleg-Kirati, and Reger, *Accelerating Extremum Seeking
Convergence by Richardson Extrapolation Methods* (`arXiv:2203.11696v1`), on genuine solutions
of the noisy Riccati ODE `IsBasicNoisyRiccatiSolOn`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_11696.basic_noisy_riccati_sub_bernoulli_bound`:
  Grönwall comparison bound $|(x_\nu(s) - L)^{-1} - z_B(\epsilon, s)| \le
  (b y_{\min}^{-2}\epsilon^2 + y_{\min}^{-2} N_0) s e^{2|\epsilon| b s}$ on $[0, T_{\max}]$
  for both positive and negative non-crossing $y_0$ under bounded measurement noise
  $|\nu(s)| \le N_0$ and $|x_\nu(s) - L| \ge y_{\min} > 0$.
- `Papers.arxiv_2203_11696.basic_noisy_riccati_order_eps_sq`:
  $\mathcal{O}(\epsilon^2)$ specialization under piecewise-constant measurement noise
  `piecewiseConstNoise R dt N` bounded by $|R_i| \le C_\nu \epsilon^2$ with Grönwall exponent
  $K = 2|\epsilon|b$.
- `Papers.arxiv_2203_11696.basic_noisy_riccati_order_eps_sq_witness`:
  constructive Picard–Lindelöf non-vacuity witness with genuinely jumping piecewise-constant
  noise ($R_0 = \epsilon^2 \ne -\epsilon^2 = R_1$).

## Source correspondence
- Section IV.B, Equation (21), and Supplementary Section H.

## Formalization notes
- None.
-/

public section

namespace Papers.arxiv_2203_11696

/-! ### Section IV.B Noisy-Loop Grönwall Comparison and $\mathcal{O}(\epsilon^2)$ Bounds -/

/-- Section IV.B (, Eq. (21)) Grönwall comparison bound: along any solution
$x_\nu$ of the noisy Riccati ODE `IsBasicNoisyRiccatiSolOn b L ε ω Tmax ν` with
$x_\nu(0) = L + y_0$, $|x_\nu(s) - L| \ge y_{\min} > 0$, and bounded measurement noise
$|\nu(s)| \le N_0$ on $[0, T_{\max}]$, the comparison against the first-order Bernoulli
trajectory $z_B(\epsilon, s) = \varphi_\epsilon(s) / x_{0,\epsilon}(s)$ satisfies
$|(x_\nu(s) - L)^{-1} - z_B(\epsilon, s)| \le
(b y_{\min}^{-2} \epsilon^2 + y_{\min}^{-2} N_0) s e^{K s}$
for all $s \in [0, T_{\max}]$, where $K = 2|\epsilon|b$. -/
theorem basic_noisy_riccati_sub_bernoulli_bound
    {b L ε ω Tmax y₀ y_min N₀ : ℝ}
    {ν x : ℝ → ℝ}
    (hb : 0 < b) (hω : ω ≠ 0) (hT : 0 ≤ Tmax)
    (hy_min : 0 < y_min)
    (hx : IsBasicNoisyRiccatiSolOn b L ε ω Tmax ν x)
    (hx0 : x 0 = L + y₀)
    (hy_lo : ∀ s ∈ Set.Icc 0 Tmax, y_min ≤ |x s - L|)
    (hν_bd : ∀ s ∈ Set.Icc 0 Tmax, |ν s| ≤ N₀) :
    let zB : ℝ → ℝ := basicBernoulliZ ε b ω y₀⁻¹
    let K : ℝ := 2 * |ε| * b
    let B : ℝ := b * y_min ^ (-2 : ℤ) * ε ^ 2 + y_min ^ (-2 : ℤ) * N₀
    ∀ s ∈ Set.Icc 0 Tmax, |(x s - L)⁻¹ - zB s| ≤ B * s * Real.exp (K * s) := by
  intro zB K B s hs
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hB_nn : 0 ≤ B := by
    have hN₀ : 0 ≤ N₀ := (abs_nonneg (ν 0)).trans (hν_bd 0 ⟨le_rfl, hT⟩)
    dsimp [B]; positivity
  let zν : ℝ → ℝ := fun u ↦ (x u - L)⁻¹
  have hy_ne : ∀ u ∈ Set.Icc 0 Tmax, x u - L ≠ 0 :=
    fun u hu ↦ abs_pos.mp (lt_of_lt_of_le hy_min (hy_lo u hu))
  have hzν_cont : ContinuousOn zν (Set.Icc 0 Tmax) :=
    (hx.continuousOn.sub continuousOn_const).inv₀ hy_ne
  have hzB_cont : ContinuousOn zB (Set.Icc 0 Tmax) :=
    (continuous_basicBernoulliZ ε b ω y₀⁻¹).continuousOn
  have hdiff_cont : ContinuousOn (fun u ↦ zν u - zB u) (Set.Icc 0 Tmax) :=
    hzν_cont.sub hzB_cont
  let f' : ℝ → ℝ := fun u ↦
    (b * Real.sin (ω * u) + ε * b * (1 - Real.cos (2 * ω * u)) * zν u +
        ε ^ 2 * b * Real.sin (ω * u) ^ 3 * zν u ^ 2 + ν u * Real.sin (ω * u) * zν u ^ 2) -
      (b * Real.sin (ω * u) + ε * b * (1 - Real.cos (2 * ω * u)) * zB u)
  have hzν_deriv : ∀ u ∈ Set.Ico 0 Tmax,
      HasDerivWithinAt zν
        (b * Real.sin (ω * u) + ε * b * (1 - Real.cos (2 * ω * u)) * zν u +
          ε ^ 2 * b * Real.sin (ω * u) ^ 3 * zν u ^ 2 + ν u * Real.sin (ω * u) * zν u ^ 2)
        (Set.Ici u) u := fun u hu ↦ by
    have hu_icc := Set.Ico_subset_Icc_self hu
    have hyu : x u - L ≠ 0 := hy_ne u hu_icc
    have h1 := ((hx.hasDerivWithinAt u hu).sub_const L).inv hyu
    convert h1 using 1
    have hcos : Real.cos (2 * ω * u) = 1 - 2 * Real.sin (ω * u) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (ω * u)
      rw [show 2 * ω * u = 2 * (ω * u) by ring, Real.cos_two_mul']; linarith
    dsimp [zν]; rw [hcos]; field_simp; ring
  have hsub_deriv : ∀ u ∈ Set.Ico 0 Tmax,
      HasDerivWithinAt (fun r ↦ zν r - zB r) (f' u) (Set.Ici u) u := fun u hu ↦
    (hzν_deriv u hu).sub (hasDerivAt_basicBernoulliZ ε b hω y₀⁻¹ u).hasDerivWithinAt
  have hnorm_deriv : ∀ u ∈ Set.Ico 0 Tmax, ‖f' u‖ ≤ K * ‖zν u - zB u‖ + B := fun u hu ↦ by
    have hu_icc := Set.Ico_subset_Icc_self hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have halg : f' u =
        ε * b * (1 - Real.cos (2 * ω * u)) * (zν u - zB u) +
          (ε ^ 2 * b * Real.sin (ω * u) ^ 3 + ν u * Real.sin (ω * u)) * zν u ^ 2 := by
      dsimp [f']; ring
    rw [halg]
    have hzν_abs : |zν u| ≤ y_min⁻¹ := by
      dsimp [zν]
      rw [abs_inv]
      exact inv_anti₀ hy_min (hy_lo u hu_icc)
    have hcos_bd : |1 - Real.cos (2 * ω * u)| ≤ 2 := by
      have h1 := Real.neg_one_le_cos (2 * ω * u)
      have h2 := Real.cos_le_one (2 * ω * u)
      rw [abs_le]; constructor <;> linarith
    have hsin_bd : |Real.sin (ω * u)| ≤ 1 := Real.abs_sin_le_one _
    have ht1 : |ε * b * (1 - Real.cos (2 * ω * u)) * (zν u - zB u)| ≤
        K * |zν u - zB u| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hb]
      dsimp [K]
      calc |ε| * b * |1 - Real.cos (2 * ω * u)| * |zν u - zB u|
        _ ≤ |ε| * b * 2 * |zν u - zB u| := by gcongr
        _ = 2 * |ε| * b * |zν u - zB u| := by ring
    have ht2 : |(ε ^ 2 * b * Real.sin (ω * u) ^ 3 + ν u * Real.sin (ω * u)) * zν u ^ 2| ≤ B := by
      rw [abs_mul, abs_pow]
      have hcoeff : |ε ^ 2 * b * Real.sin (ω * u) ^ 3 + ν u * Real.sin (ω * u)| ≤
          b * ε ^ 2 + N₀ := by
        have ha : |ε ^ 2 * b * Real.sin (ω * u) ^ 3| ≤ b * ε ^ 2 := by
          rw [abs_mul, abs_mul, abs_pow, abs_pow, sq_abs, abs_of_pos hb]
          have hpow : |Real.sin (ω * u)| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hsin_bd
          calc ε ^ 2 * b * |Real.sin (ω * u)| ^ 3
            _ ≤ ε ^ 2 * b * 1 := by gcongr
            _ = b * ε ^ 2 := by ring
        have hb' : |ν u * Real.sin (ω * u)| ≤ N₀ := by
          rw [abs_mul]
          have hν_nn : 0 ≤ N₀ := (abs_nonneg (ν u)).trans (hν_bd u hu_icc)
          calc |ν u| * |Real.sin (ω * u)| ≤ N₀ * 1 := by gcongr; exact hν_bd u hu_icc
            _ = N₀ := mul_one _
        exact (abs_add_le _ _).trans (add_le_add ha hb')
      have hzsq : |zν u| ^ 2 ≤ y_min ^ (-2 : ℤ) := by
        have hsq_eq : y_min ^ (-2 : ℤ) = (y_min⁻¹) ^ 2 := by
          rw [zpow_neg, zpow_two, inv_pow, sq]
        rw [hsq_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) hzν_abs 2
      have hcoeff_nn : 0 ≤ b * ε ^ 2 + N₀ := (abs_nonneg _).trans hcoeff
      calc |ε ^ 2 * b * Real.sin (ω * u) ^ 3 + ν u * Real.sin (ω * u)| * |zν u| ^ 2
        _ ≤ (b * ε ^ 2 + N₀) * y_min ^ (-2 : ℤ) := by gcongr
        _ = B := by dsimp [B]; ring
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  have h0 : ‖zν 0 - zB 0‖ ≤ 0 := by
    have hzeq : zν 0 = y₀⁻¹ := by dsimp [zν]; rw [hx0, add_sub_cancel_left]
    have hzbeq : zB 0 = y₀⁻¹ := basicBernoulliZ_zero ε b ω y₀⁻¹
    rw [hzeq, hzbeq, sub_self, norm_zero]
  have hgron : ‖zν s - zB s‖ ≤ gronwallBound 0 K B s := by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le
      hdiff_cont hsub_deriv h0 hnorm_deriv s hs
    rwa [sub_zero] at h
  rw [Real.norm_eq_abs] at hgron
  refine hgron.trans ?_
  by_cases hK0 : K = 0
  · simp [hK0, gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK0]; dsimp only; rw [zero_mul, zero_add]
    have hexp_sub : Real.exp (K * s) - 1 ≤ K * s * Real.exp (K * s) := by
      have h1 : 1 - K * s ≤ Real.exp (-(K * s)) := by linarith [Real.add_one_le_exp (-(K * s))]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (K * s)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hexp_sub
      (div_nonneg hB_nn (le_of_lt (lt_of_le_of_ne hK_nn (Ne.symm hK0))))
    have hcancel : B / K * (K * s * Real.exp (K * s)) = B * s * Real.exp (K * s) := by
      field_simp [hK0]
    linarith

/-- Section IV.B specialization: when a noisy Riccati trajectory $x_\nu$ satisfies Eq. (21) with
piecewise-constant noise $\nu = \mathrm{piecewiseConstNoise}(R, \Delta t,
N)$ bounded by $|R_i| \le C_\nu \epsilon^2$ (as in the Section IV.B simulation benchmark with
$\nu(t) \in [-\epsilon^2, \epsilon^2]$) and $|x_\nu(s) - L| \ge y_{\min} > 0$ on $[0, T_{\max}]$
(covering both positive and negative non-crossing $y_0$), the reciprocal trajectory remains within
$\mathcal{O}(\epsilon^2)$ of the noiseless Bernoulli trajectory $z_B(\epsilon, s)$ uniformly on
$[0, T_{\max}]$, with Grönwall exponent $K = 2|\epsilon|b$. -/
theorem basic_noisy_riccati_order_eps_sq
    {b L ε ω Tmax y₀ y_min dt Cν : ℝ} {N : ℕ} {R : ℕ → ℝ} {x : ℝ → ℝ}
    (hb : 0 < b) (hω : ω ≠ 0) (hT : 0 ≤ Tmax)
    (hdt : 0 < dt) (hCν : 0 ≤ Cν)
    (hy_min : 0 < y_min)
    (hx : IsBasicNoisyRiccatiSolOn b L ε ω Tmax (piecewiseConstNoise R dt N) x)
    (hx0 : x 0 = L + y₀)
    (hy_lo : ∀ s ∈ Set.Icc 0 Tmax, y_min ≤ |x s - L|)
    (hR_bd : ∀ i < N, |R i| ≤ Cν * ε ^ 2) :
    let zB : ℝ → ℝ := basicBernoulliZ ε b ω y₀⁻¹
    let K : ℝ := 2 * |ε| * b
    ∀ s ∈ Set.Icc 0 Tmax,
      |(x s - L)⁻¹ - zB s| ≤
        (b + Cν) * y_min ^ (-2 : ℤ) * Tmax * Real.exp (K * Tmax) * ε ^ 2 := by
  intro zB K s hs
  have hν_bd : ∀ u ∈ Set.Icc 0 Tmax, |piecewiseConstNoise R dt N u| ≤ Cν * ε ^ 2 := by
    intro u _
    rw [piecewiseConstNoise_def]
    by_cases h_ex : ∃ i₀ ∈ Finset.range N,
        (i₀ : ℝ) * dt ≤ u ∧ u < ((i₀ + 1 : ℕ) : ℝ) * dt
    · obtain ⟨i₀, hi₀_mem, hi₀_lo, hi₀_hi⟩ := h_ex
      have hi₀_lt : i₀ < N := Finset.mem_range.mp hi₀_mem
      have hsingle : (∑ i ∈ Finset.range N,
          if (i : ℝ) * dt ≤ u ∧ u < ((i + 1 : ℕ) : ℝ) * dt then R i else (0 : ℝ)) = R i₀ := by
        rw [Finset.sum_eq_single_of_mem i₀ hi₀_mem]
        · exact ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hi₀_lo, hi₀_hi⟩ h)
        · intro i _ hine
          split_ifs with h
          · rcases Nat.lt_or_gt_of_ne hine with hlt | hgt
            · have h1 : ((i + 1 : ℕ) : ℝ) ≤ (i₀ : ℝ) := by exact_mod_cast hlt
              have h2 : ((i + 1 : ℕ) : ℝ) * dt ≤ (i₀ : ℝ) * dt :=
                mul_le_mul_of_nonneg_right h1 hdt.le
              linarith [h.2, hi₀_lo]
            · have h1 : ((i₀ + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hgt
              have h2 : ((i₀ + 1 : ℕ) : ℝ) * dt ≤ (i : ℝ) * dt :=
                mul_le_mul_of_nonneg_right h1 hdt.le
              linarith [h.1, hi₀_hi]
          · rfl
      rw [hsingle]
      exact hR_bd i₀ hi₀_lt
    · have hnot : ∀ i ∈ Finset.range N,
          ¬ ((i : ℝ) * dt ≤ u ∧ u < ((i + 1 : ℕ) : ℝ) * dt) := fun i hi h_and ↦
        h_ex ⟨i, hi, h_and⟩
      have hzero : (∑ i ∈ Finset.range N,
          if (i : ℝ) * dt ≤ u ∧ u < ((i + 1 : ℕ) : ℝ) * dt then R i else (0 : ℝ)) = 0 := by
        rw [Finset.sum_eq_zero]
        intro i hi
        exact ite_eq_right_iff.mpr (fun h_and ↦ absurd h_and (hnot i hi))
      rw [hzero, abs_zero]
      positivity
  have hgron := basic_noisy_riccati_sub_bernoulli_bound hb hω hT hy_min
    hx hx0 hy_lo hν_bd s hs
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hB_eq : b * y_min ^ (-2 : ℤ) * ε ^ 2 + y_min ^ (-2 : ℤ) * (Cν * ε ^ 2) =
      (b + Cν) * y_min ^ (-2 : ℤ) * ε ^ 2 := by ring
  have hB_nn : 0 ≤ (b + Cν) * y_min ^ (-2 : ℤ) * ε ^ 2 := by positivity
  refine hgron.trans ?_
  rw [hB_eq]
  have hexp_le : Real.exp (K * s) ≤ Real.exp (K * Tmax) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hK_nn)
  calc (b + Cν) * y_min ^ (-2 : ℤ) * ε ^ 2 * s * Real.exp (K * s)
    _ ≤ (b + Cν) * y_min ^ (-2 : ℤ) * ε ^ 2 * Tmax * Real.exp (K * Tmax) := by
        gcongr; exact hs.2
    _ = (b + Cν) * y_min ^ (-2 : ℤ) * Tmax * Real.exp (K * Tmax) * ε ^ 2 := by ring

private theorem const_noise_riccati_exists_step
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁) (ht₁ : t₁ ≤ 1)
    {dt_max sin_max : ℝ} (hdt : t₁ - t₀ ≤ dt_max) (hsin_max : t₁ ≤ sin_max)
    (ε ν₀ x₀ a_rad L_val : ℝ)
    (ha_pos : 0 < a_rad) (hL_pos : 0 < L_val)
    (hx₀_lo : 1 / 8 + a_rad ≤ x₀) (hx₀_hi : x₀ ≤ 1)
    (ha_le : a_rad ≤ 5 / 8)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 16)
    (hν_bd : |ν₀| ≤ 1 / 256)
    (hL_cond : ((1 + a_rad + 1 / 16) ^ 2 + 1 / 256) * sin_max ≤ L_val)
    (hstep_cond : L_val * dt_max ≤ a_rad) :
    ∃ x : ℝ → ℝ,
      ContinuousOn x (Set.Icc t₀ t₁) ∧
      x t₀ = x₀ ∧
      (∀ s ∈ Set.Icc t₀ t₁, x s ≤ x₀) ∧
      (∀ s ∈ Set.Icc t₀ t₁, |x s - x₀| ≤ a_rad) ∧
      (∀ s ∈ Set.Icc t₀ t₁, 1 / 8 ≤ x s ∧ x s ≤ 2) ∧
      (∀ s ∈ Set.Ico t₀ t₁,
        HasDerivWithinAt x
          (-(((1 : ℝ) * (x s + ε * Real.sin s) ^ 2 + ν₀) * Real.sin s))
          (Set.Ici s) s) := by
  let g : ℝ → ℝ → ℝ := fun s u ↦
    -(((1 : ℝ) * (x₀ + u + ε * Real.sin s) ^ 2 + ν₀) * Real.sin s)
  let a : NNReal := ⟨a_rad, ha_pos.le⟩
  let L_bnd : NNReal := ⟨L_val, hL_pos.le⟩
  let K_lip : NNReal := ⟨5, by positivity⟩
  have hbox : ∀ s : ℝ, ∀ u ∈ Metric.closedBall (0 : ℝ) (a : ℝ),
      |x₀ + u + ε * Real.sin s| ≤ 1 + a_rad + 1 / 16 := by
    intro s u hu
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu
    change |u| ≤ a_rad at hu
    have hx₀_abs : |x₀| ≤ 1 := abs_le.mpr ⟨by linarith, hx₀_hi⟩
    have h2 : |ε * Real.sin s| ≤ 1 / 16 := by
      rw [abs_mul, abs_of_pos hε_pos]
      exact (mul_le_mul hε_le (Real.abs_sin_le_one s) (abs_nonneg _) (by norm_num)).trans
        (by norm_num)
    have h3 := (abs_add_le (x₀ + u) (ε * Real.sin s)).trans
      (add_le_add ((abs_add_le x₀ u).trans (add_le_add hx₀_abs hu)) h2)
    linarith
  let s₀ : Set.Icc t₀ t₁ := ⟨t₀, le_rfl, ht⟩
  have hPL : IsPicardLindelof g s₀ 0 a 0 L_bnd K_lip := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s _
      refine LipschitzOnWith.of_dist_le_mul (fun u hu v hv ↦ ?_)
      rw [Real.dist_eq, Real.dist_eq]
      have hdiff : g s u - g s v =
          -((1 : ℝ) * Real.sin s *
            ((x₀ + u + ε * Real.sin s) + (x₀ + v + ε * Real.sin s))) * (u - v) := by
        dsimp [g]; ring
      rw [hdiff, abs_mul, abs_neg, abs_mul, abs_mul, abs_one, one_mul]
      have hsin : |Real.sin s| ≤ 1 := Real.abs_sin_le_one s
      have hsum : |(x₀ + u + ε * Real.sin s) + (x₀ + v + ε * Real.sin s)| ≤ 27 / 8 := by
        have h := (abs_add_le _ _).trans (add_le_add (hbox s u hu) (hbox s v hv))
        linarith
      have hcoeff : |Real.sin s| *
          |(x₀ + u + ε * Real.sin s) + (x₀ + v + ε * Real.sin s)| ≤ (K_lip : ℝ) := by
        calc |Real.sin s| *
              |(x₀ + u + ε * Real.sin s) + (x₀ + v + ε * Real.sin s)|
          _ ≤ 1 * (27 / 8) := by gcongr
          _ ≤ (5 : ℝ) := by norm_num
      exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
    · intro u _; dsimp [g]; fun_prop
    · intro s hs u hu
      rw [Real.norm_eq_abs]
      dsimp [g]; rw [abs_neg, abs_mul, one_mul]
      have hsin : |Real.sin s| ≤ sin_max := by
        refine (Real.abs_sin_le_abs (x := s)).trans ?_
        rw [abs_of_nonneg (ht₀.trans hs.1)]
        exact hs.2.trans hsin_max
      have hsq : |(x₀ + u + ε * Real.sin s) ^ 2| ≤ (1 + a_rad + 1 / 16) ^ 2 := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbox s u hu) 2
      have h1 : |(x₀ + u + ε * Real.sin s) ^ 2 + ν₀| ≤ (1 + a_rad + 1 / 16) ^ 2 + 1 / 256 :=
        (abs_add_le _ _).trans (add_le_add hsq hν_bd)
      have h1_nn : 0 ≤ (1 + a_rad + 1 / 16) ^ 2 + 1 / 256 := by positivity
      calc |(x₀ + u + ε * Real.sin s) ^ 2 + ν₀| * |Real.sin s|
        _ ≤ ((1 + a_rad + 1 / 16) ^ 2 + 1 / 256) * sin_max :=
            mul_le_mul h1 hsin (abs_nonneg _) h1_nn
        _ ≤ (L_bnd : ℝ) := hL_cond
    · have hmax : max (t₁ - (s₀ : ℝ)) ((s₀ : ℝ) - t₀) = t₁ - t₀ := by
        change max (t₁ - t₀) (t₀ - t₀) = t₁ - t₀
        rw [sub_self, max_eq_left (sub_nonneg.mpr ht)]
      change (L_bnd : ℝ) * max (t₁ - (s₀ : ℝ)) ((s₀ : ℝ) - t₀) ≤ (a : ℝ) - (0 : ℝ)
      rw [hmax, sub_zero]
      exact (mul_le_mul_of_nonneg_left hdt hL_pos.le).trans hstep_cond
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (Metric.mem_closedBall_self le_rfl)
  have hu0 : α.compProj t₀ = 0 := by
    change α.compProj (s₀ : ℝ) = 0
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  have hu_cont : ContinuousOn α.compProj (Set.Icc t₀ t₁) :=
    α.continuous_compProj.continuousOn
  have hu_bound : ∀ s ∈ Set.Icc t₀ t₁, |α.compProj s| ≤ a_rad := fun s _ ↦ by
    have hmem := α.compProj_mem_closedBall (t := s) hPL.mul_max_le
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact hmem
  have hu_nonpos : ∀ s ∈ Set.Icc t₀ t₁, α.compProj s ≤ 0 := fun s hs ↦ by
    have heq : α.compProj s = ∫ τ in t₀..s, g τ (α.compProj τ) := by
      nth_rw 1 [← hα]
      rw [ODE.FunSpace.compProj_of_mem hs, ODE.FunSpace.next_apply, ODE.picard_apply, zero_add]
    have hint_neg : (0 : ℝ) ≤ ∫ τ in t₀..s, -g τ (α.compProj τ) := by
      refine intervalIntegral.integral_nonneg hs.1 (fun τ hτ ↦ ?_)
      have hτ_icc : τ ∈ Set.Icc t₀ t₁ := ⟨hτ.1, hτ.2.trans hs.2⟩
      have hsin_nn : 0 ≤ Real.sin τ :=
        Real.sin_nonneg_of_nonneg_of_le_pi (ht₀.trans hτ.1)
          ((hτ_icc.2.trans ht₁).trans (by linarith [Real.two_le_pi]))
      have hu_b := abs_le.mp (hu_bound τ hτ_icc)
      have hx_ge : 1 / 8 ≤ x₀ + α.compProj τ + ε * Real.sin τ := by
        have h1 : 0 ≤ ε * Real.sin τ := mul_nonneg hε_pos.le hsin_nn
        linarith
      have hsq_ge : (1 / 8 : ℝ) ^ 2 ≤ (x₀ + α.compProj τ + ε * Real.sin τ) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hx_ge 2
      have hν_ge : -(1 / 256 : ℝ) ≤ ν₀ := (abs_le.mp hν_bd).1
      have hfac_nn : 0 ≤ (1 : ℝ) * (x₀ + α.compProj τ + ε * Real.sin τ) ^ 2 + ν₀ := by linarith
      dsimp [g]
      rw [neg_neg]
      exact mul_nonneg hfac_nn hsin_nn
    have hint_eq : (∫ τ in t₀..s, -g τ (α.compProj τ)) = -(∫ τ in t₀..s, g τ (α.compProj τ)) :=
      intervalIntegral.integral_neg
    linarith
  have hu_deriv : ∀ s ∈ Set.Icc t₀ t₁,
      HasDerivWithinAt α.compProj (g s (α.compProj s)) (Set.Icc t₀ t₁) s := by
    intro s hs
    apply (ODE.hasDerivWithinAt_picard_Icc s₀.2 hPL.continuousOn_uncurry
      hu_cont (fun _ _ ↦ α.compProj_mem_closedBall hPL.mul_max_le) (0 : ℝ) hs).congr_of_mem _ hs
    intro s' hs'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem hs', ODE.FunSpace.next_apply]
  refine ⟨fun s ↦ x₀ + α.compProj s, continuousOn_const.add hu_cont,
    by dsimp only; rw [hu0, add_zero],
    fun s hs ↦ by dsimp only; linarith [hu_nonpos s hs],
    fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · simpa using hu_bound s hs
  · have h := abs_le.mp (hu_bound s hs)
    constructor <;> dsimp only <;> linarith
  · have h := (hu_deriv s (Set.Ico_subset_Icc_self hs)).const_add x₀
    have hmono := h.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ico_mem_nhdsGE hs.2) (fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.le⟩))
    simpa [g] using hmono

private theorem const_noise_riccati_chain
    (k₀ m : ℕ) (hm : k₀ + m ≤ 24) (ε ν₀ x₀ : ℝ)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 16) (hν_bd : |ν₀| ≤ 1 / 256)
    (hx₀_lo : 1 - ((k₀ * (k₀ + 1) : ℕ) : ℝ) * 13 / 11520 ≤ x₀)
    (hx₀_hi : x₀ ≤ 1) :
    ∃ x : ℝ → ℝ,
      ContinuousOn x (Set.Icc ((k₀ : ℝ) / 24) (((k₀ + m : ℕ) : ℝ) / 24)) ∧
      x ((k₀ : ℝ) / 24) = x₀ ∧ x (((k₀ + m : ℕ) : ℝ) / 24) ≤ 1 ∧
      1 - (((k₀ + m) * (k₀ + m + 1) : ℕ) : ℝ) * 13 / 11520 ≤
        x (((k₀ + m : ℕ) : ℝ) / 24) ∧
      (∀ s ∈ Set.Icc ((k₀ : ℝ) / 24) (((k₀ + m : ℕ) : ℝ) / 24), 1 / 8 ≤ x s ∧ x s ≤ 2) ∧
      (∀ s ∈ Set.Ico ((k₀ : ℝ) / 24) (((k₀ + m : ℕ) : ℝ) / 24),
        HasDerivWithinAt x
          (-(((1 : ℝ) * (x s + ε * Real.sin s) ^ 2 + ν₀) * Real.sin s))
          (Set.Ici s) s) := by
  induction m generalizing k₀ x₀ with
  | zero =>
    refine ⟨fun _ ↦ x₀, continuousOn_const, rfl, hx₀_hi, by simpa using hx₀_lo, ?_, ?_⟩
    · intro _ _
      have hprod_le : ((k₀ * (k₀ + 1) : ℕ) : ℝ) ≤ 600 := by
        exact_mod_cast Nat.mul_le_mul (by omega : k₀ ≤ 24) (by omega : k₀ + 1 ≤ 25)
      exact ⟨by linarith, hx₀_hi.trans (by norm_num)⟩
    · intro s hs; exfalso; rw [add_zero] at hs; exact absurd (hs.1.trans_lt hs.2) (lt_irrefl _)
  | succ d ih =>
    let t₀ : ℝ := (k₀ : ℝ) / 24
    let t₁ : ℝ := ((k₀ + 1 : ℕ) : ℝ) / 24
    let t₂ : ℝ := ((k₀ + (d + 1) : ℕ) : ℝ) / 24
    have ht₀ : 0 ≤ t₀ := by dsimp [t₀]; positivity
    have ht₀₁ : t₀ ≤ t₁ :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k₀) (by norm_num)
    have ht₁₂ : t₁ ≤ t₂ :=
      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k₀ + 1 ≤ k₀ + (d + 1)))
        (by norm_num)
    have hk1_le : ((k₀ + 1 : ℕ) : ℝ) ≤ 24 := by exact_mod_cast (by omega : k₀ + 1 ≤ 24)
    have ht₁ : t₁ ≤ 1 := by dsimp [t₁]; linarith
    have hdt : t₁ - t₀ ≤ 1 / 24 := by dsimp [t₀, t₁]; push_cast; ring_nf; exact le_rfl
    let a_rad : ℝ := ((k₀ + 1 : ℕ) : ℝ) * 13 / 5760
    let sin_max : ℝ := ((k₀ + 1 : ℕ) : ℝ) / 24
    let L_val : ℝ := (13 / 10 : ℝ) * sin_max
    have ha_pos : 0 < a_rad := by dsimp [a_rad]; positivity
    have hL_pos : 0 < L_val := by dsimp [L_val, sin_max]; positivity
    have ha_16 : a_rad ≤ 1 / 16 := by dsimp [a_rad]; linarith
    have hx₀_lo' : 1 / 8 + a_rad ≤ x₀ := by
      have hprod_le : (((k₀ + 1) * (k₀ + 2) : ℕ) : ℝ) ≤ 600 := by
        exact_mod_cast Nat.mul_le_mul (by omega : k₀ + 1 ≤ 24) (by omega : k₀ + 2 ≤ 25)
      have hid : 1 - ((k₀ * (k₀ + 1) : ℕ) : ℝ) * 13 / 11520 - (1 / 8 + a_rad) =
          7 / 8 - (((k₀ + 1) * (k₀ + 2) : ℕ) : ℝ) * 13 / 11520 := by
        dsimp [a_rad]; push_cast; ring
      linarith
    have hL_cond : ((1 + a_rad + 1 / 16) ^ 2 + 1 / 256) * sin_max ≤ L_val := by
      have hsq : (1 + a_rad + 1 / 16) ^ 2 ≤ (1 + 1 / 16 + 1 / 16 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      exact mul_le_mul_of_nonneg_right (by linarith) (by dsimp [sin_max]; positivity)
    have hstep_cond : L_val * (1 / 24) ≤ a_rad := by
      dsimp [L_val, sin_max, a_rad]; ring_nf; exact le_rfl
    obtain ⟨xa, hxa_cont, hxa_0, hxa_le1, hxa_mvt, hxa_box, hxa_deriv⟩ :=
      const_noise_riccati_exists_step ht₀ ht₀₁ ht₁ hdt le_rfl ε ν₀ x₀ a_rad L_val
        ha_pos hL_pos hx₀_lo' hx₀_hi (ha_16.trans (by norm_num)) hε_pos hε_le hν_bd
        hL_cond hstep_cond
    have hxa_end_hi : xa t₁ ≤ 1 := (hxa_le1 t₁ ⟨ht₀₁, le_rfl⟩).trans hx₀_hi
    have hxa_end_lo : 1 - (((k₀ + 1) * (k₀ + 1 + 1) : ℕ) : ℝ) * 13 / 11520 ≤ xa t₁ := by
      have hmvt := (abs_le.mp (hxa_mvt t₁ ⟨ht₀₁, le_rfl⟩)).1
      have hid : 1 - (((k₀ + 1) * (k₀ + 1 + 1) : ℕ) : ℝ) * 13 / 11520 =
          1 - ((k₀ * (k₀ + 1) : ℕ) : ℝ) * 13 / 11520 - a_rad := by
        dsimp [a_rad]; push_cast; ring
      linarith
    obtain ⟨xb, hxb_cont, hxb_0, hxb_end_hi, hxb_end_lo, hxb_box, hxb_deriv⟩ :=
      ih (k₀ + 1) (by omega) (xa t₁) hxa_end_lo hxa_end_hi
    have hk_eq : ((k₀ + 1 + d : ℕ) : ℝ) / 24 = t₂ := by
      dsimp [t₂]; congr 1; exact_mod_cast (by omega : k₀ + 1 + d = k₀ + (d + 1))
    rw [hk_eq] at hxb_cont hxb_end_hi hxb_end_lo hxb_box hxb_deriv
    let x : ℝ → ℝ := fun s ↦ if s ≤ t₁ then xa s else xb s
    have hx_eqa : ∀ s ∈ Set.Icc t₀ t₁, x s = xa s :=
      fun s hs ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hs.2 h)
    have hx_eqb : ∀ s ∈ Set.Icc t₁ t₂, x s = xb s := fun s hs ↦ by
      dsimp [x]; split_ifs with h
      · rw [le_antisymm h hs.1, hxb_0]
      · rfl
    have hx_cont : ContinuousOn x (Set.Icc t₀ t₂) := by
      rw [← Set.Icc_union_Icc_eq_Icc ht₀₁ ht₁₂]
      exact ContinuousOn.union_of_isClosed (hxa_cont.congr hx_eqa) (hxb_cont.congr hx_eqb)
        isClosed_Icc isClosed_Icc
    refine ⟨x, hx_cont, ?_, ?_, ?_, ?_, ?_⟩
    · change x t₀ = x₀; rw [hx_eqa t₀ ⟨le_rfl, ht₀₁⟩, hxa_0]
    · change x t₂ ≤ 1; rw [hx_eqb t₂ ⟨ht₁₂, le_rfl⟩]; exact hxb_end_hi
    · change 1 - (((k₀ + (d + 1)) * (k₀ + (d + 1) + 1) : ℕ) : ℝ) * 13 / 11520 ≤ x t₂
      rw [hx_eqb t₂ ⟨ht₁₂, le_rfl⟩]
      have hnat : (k₀ + 1 + d) * (k₀ + 1 + d + 1) = (k₀ + (d + 1)) * (k₀ + (d + 1) + 1) := by
        ring
      rwa [← hnat]
    · intro s hs
      by_cases h : s ≤ t₁
      · rw [hx_eqa s ⟨hs.1, h⟩]; exact hxa_box s ⟨hs.1, h⟩
      · rw [hx_eqb s ⟨(not_le.mp h).le, hs.2⟩]; exact hxb_box s ⟨(not_le.mp h).le, hs.2⟩
    · intro s hs
      by_cases hs_lt : s < t₁
      · have hs1_cc : s ∈ Set.Icc t₀ t₁ := ⟨hs.1, hs_lt.le⟩
        have hcongr : x =ᶠ[nhdsWithin s (Set.Ici s)] xa :=
          Filter.mem_of_superset (Ico_mem_nhdsGE hs_lt)
            (fun u hu ↦ hx_eqa u ⟨hs.1.trans hu.1, hu.2.le⟩)
        have hd := (hxa_deriv s ⟨hs.1, hs_lt⟩).congr_of_eventuallyEq hcongr (hx_eqa s hs1_cc)
        rwa [hx_eqa s hs1_cc]
      · have hs_ge : t₁ ≤ s := not_lt.mp hs_lt
        have hs2_cc : s ∈ Set.Icc t₁ t₂ := ⟨hs_ge, hs.2.le⟩
        have hcongr : x =ᶠ[nhdsWithin s (Set.Ici s)] xb :=
          Filter.mem_of_superset (Ico_mem_nhdsGE hs.2)
            (fun u hu ↦ hx_eqb u ⟨hs_ge.trans hu.1, hu.2.le⟩)
        have hd := (hxb_deriv s ⟨hs_ge, hs.2⟩).congr_of_eventuallyEq hcongr (hx_eqb s hs2_cc)
        rwa [hx_eqb s hs2_cc]

/-- Constructive non-vacuity witness for `IsBasicNoisyRiccatiSolOn` and
`basic_noisy_riccati_order_eps_sq` with genuinely jumping piecewise-constant noise
$R_0 = \epsilon^2 \neq -\epsilon^2 = R_1$ on $[0, 1]$ ($N = 2$, $\Delta t = \frac{1}{2}$,
$b = 1$, $L = 0$, $\omega = 1$, $y_0 = 1$). -/
theorem basic_noisy_riccati_order_eps_sq_witness :
    ∃ (ε : ℝ) (x : ℝ → ℝ),
      0 < ε ∧ ε ≤ 1 / 2 ∧
      let R : ℕ → ℝ := fun i ↦ if i = 0 then ε ^ 2 else -(ε ^ 2)
      let ν : ℝ → ℝ := piecewiseConstNoise R (1 / 2) 2
      R 0 ≠ R 1 ∧
      IsBasicNoisyRiccatiSolOn 1 0 ε 1 1 ν x ∧
      x 0 = 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, (1 / 8 : ℝ) ≤ x s - 0) ∧
      (∀ i < 2, |R i| ≤ 1 * ε ^ 2) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        |(x s - 0)⁻¹ - basicBernoulliZ ε 1 1 1⁻¹ s| ≤
          ((1 : ℝ) + 1) * (1 / 8 : ℝ) ^ (-2 : ℤ) * 1 *
            Real.exp ((2 * |ε| * (1 : ℝ)) * 1) * ε ^ 2) := by
  let ε : ℝ := 1 / 16
  have hε_pos : 0 < ε := by norm_num
  have hε_half : ε ≤ 1 / 2 := by norm_num
  have hε_le : ε ≤ 1 / 16 := by norm_num
  let R : ℕ → ℝ := fun i ↦ if i = 0 then ε ^ 2 else -(ε ^ 2)
  let ν : ℝ → ℝ := piecewiseConstNoise R (1 / 2) 2
  have hR_ne : R 0 ≠ R 1 := by dsimp [R, ε]; norm_num
  have hR_bd : ∀ i < 2, |R i| ≤ 1 * ε ^ 2 := fun i _ ↦ by dsimp [R]; split_ifs <;> simp
  have hν0 : |ε ^ 2| ≤ 1 / 256 := by dsimp [ε]; norm_num
  have hν1 : |-(ε ^ 2)| ≤ 1 / 256 := by dsimp [ε]; norm_num
  obtain ⟨x₁, hx₁_cont, hx₁_0, hx₁_end_hi, hx₁_end_lo, hx₁_box, hx₁_deriv⟩ :=
    const_noise_riccati_chain 0 12 (by omega) ε (ε ^ 2) 1 hε_pos hε_le hν0 (by norm_num) le_rfl
  have hx₁_zero_eq : ((0 : ℕ) : ℝ) / 24 = 0 := by norm_num
  have hx₁_half_eq : ((0 + 12 : ℕ) : ℝ) / 24 = 1 / 2 := by norm_num
  rw [hx₁_zero_eq] at hx₁_cont hx₁_0 hx₁_box hx₁_deriv
  rw [hx₁_half_eq] at hx₁_cont hx₁_end_hi hx₁_end_lo hx₁_box hx₁_deriv
  obtain ⟨x₂, hx₂_cont, hx₂_0, _, _, hx₂_box, hx₂_deriv⟩ :=
    const_noise_riccati_chain 12 12 (by omega) ε (-(ε ^ 2)) (x₁ (1 / 2))
      hε_pos hε_le hν1 hx₁_end_lo hx₁_end_hi
  have hx₂_half_eq : ((12 : ℕ) : ℝ) / 24 = 1 / 2 := by norm_num
  have hx₂_one_eq : ((12 + 12 : ℕ) : ℝ) / 24 = 1 := by norm_num
  rw [hx₂_half_eq] at hx₂_cont hx₂_0 hx₂_box hx₂_deriv
  rw [hx₂_one_eq] at hx₂_cont hx₂_box hx₂_deriv
  let x : ℝ → ℝ := fun s ↦ if s ≤ 1 / 2 then x₁ s else x₂ s
  have hx_eq1 : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), x s = x₁ s :=
    fun s hs ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hs.2 h)
  have hx_eq2 : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, x s = x₂ s := fun s hs ↦ by
    dsimp [x]; split_ifs with h
    · rw [le_antisymm h hs.1, hx₂_0]
    · rfl
  have hx_cont : ContinuousOn x (Set.Icc 0 1) := by
    rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
    exact ContinuousOn.union_of_isClosed (hx₁_cont.congr hx_eq1) (hx₂_cont.congr hx_eq2)
      isClosed_Icc isClosed_Icc
  have hν_eq1 : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 2), ν s = ε ^ 2 := fun s hs ↦ by
    dsimp [ν]; rw [piecewiseConstNoise_def, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (0 : ℕ) * (1 / 2 : ℝ) ≤ s ∧ s < ((0 + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
      push_cast; constructor <;> linarith [hs.1, hs.2]
    have h1 : ¬ ((1 : ℕ) * (1 / 2 : ℝ) ≤ s ∧ s < ((1 + 1 : ℕ) : ℝ) * (1 / 2 : ℝ)) := by
      push_cast; rintro ⟨ha, _⟩; linarith [hs.2]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h1), add_zero]
    simp [R]
  have hν_eq2 : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1, ν s = -(ε ^ 2) := fun s hs ↦ by
    dsimp [ν]; rw [piecewiseConstNoise_def, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : ¬ ((0 : ℕ) * (1 / 2 : ℝ) ≤ s ∧ s < ((0 + 1 : ℕ) : ℝ) * (1 / 2 : ℝ)) := by
      push_cast; rintro ⟨_, hb⟩; linarith [hs.1]
    have h1 : (1 : ℕ) * (1 / 2 : ℝ) ≤ s ∧ s < ((1 + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
      push_cast; constructor <;> linarith [hs.1, hs.2]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
      ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), zero_add]
    simp [R]
  have hx_sol : IsBasicNoisyRiccatiSolOn 1 0 ε 1 1 ν x := by
    refine ⟨hx_cont, fun s hs ↦ ?_⟩
    by_cases hs_half : s < 1 / 2
    · have hs1_cc : s ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hs.1, hs_half.le⟩
      have hcongr : x =ᶠ[nhdsWithin s (Set.Ici s)] x₁ :=
        Filter.mem_of_superset (Ico_mem_nhdsGE hs_half)
          (fun u hu ↦ hx_eq1 u ⟨hs.1.trans hu.1, hu.2.le⟩)
      have hd := (hx₁_deriv s ⟨hs.1, hs_half⟩).congr_of_eventuallyEq hcongr (hx_eq1 s hs1_cc)
      convert hd using 1; rw [hx_eq1 s hs1_cc, hν_eq1 s ⟨hs.1, hs_half⟩]; simp
    · have hs_ge : 1 / 2 ≤ s := not_lt.mp hs_half
      have hs2_cc : s ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hs_ge, hs.2.le⟩
      have hcongr : x =ᶠ[nhdsWithin s (Set.Ici s)] x₂ :=
        Filter.mem_of_superset (Ico_mem_nhdsGE hs.2)
          (fun u hu ↦ hx_eq2 u ⟨hs_ge.trans hu.1, hu.2.le⟩)
      have hd := (hx₂_deriv s ⟨hs_ge, hs.2⟩).congr_of_eventuallyEq hcongr (hx_eq2 s hs2_cc)
      convert hd using 1; rw [hx_eq2 s hs2_cc, hν_eq2 s ⟨hs_ge, hs.2⟩]; simp
  have hx0_val : x 0 = 1 := by rw [hx_eq1 0 ⟨le_rfl, by norm_num⟩, hx₁_0]
  have hy_lo : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 / 8 : ℝ) ≤ x s - 0 := fun s hs ↦ by
    rw [sub_zero]
    by_cases h : s ≤ 1 / 2
    · rw [hx_eq1 s ⟨hs.1, h⟩]; linarith [(hx₁_box s ⟨hs.1, h⟩).1]
    · rw [hx_eq2 s ⟨(not_le.mp h).le, hs.2⟩]; linarith [(hx₂_box s ⟨(not_le.mp h).le, hs.2⟩).1]
  have hy_lo_abs : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 / 8 : ℝ) ≤ |x s - 0| :=
    fun s hs ↦ (hy_lo s hs).trans (le_abs_self _)
  have hbound := basic_noisy_riccati_order_eps_sq (b := 1) (L := 0) (ε := ε) (ω := 1)
    (Tmax := 1) (y₀ := 1) (y_min := 1 / 8) (dt := 1 / 2)
    (Cν := 1) (N := 2) (R := R) (x := x)
    one_pos one_ne_zero zero_le_one (by norm_num) zero_le_one
    (by norm_num) hx_sol (by simp [hx0_val]) hy_lo_abs hR_bd
  refine ⟨ε, x, hε_pos, hε_half, hR_ne, hx_sol, by simp [hx0_val], hy_lo, hR_bd,
    fun s hs ↦ ?_⟩
  simpa using hbound s hs

end Papers.arxiv_2203_11696
