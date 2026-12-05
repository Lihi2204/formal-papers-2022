module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01443.CoveringRateHelpers
public import Papers.arxiv_2210_01443.MultiscaleApprox

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Scaled Multiscale Approximation Weights for Theorems 2 and 3

Wraps `exists_multiscale_approx_weights_of_pow_le` (Lemma 8 / `\label{le8}`) with the dyadic scale
`δ_eff = max 1 (8 * d / c2) * n ^ (-1 / (d + 1))`, level `l = ⌈log(1 / δ_eff) / log 2⌉₊`,
width `multiscaleKTilde d c2 n = (l * (2^l + 1)^(2d) + 1)^3`, and `s = 3` so that input
weights obey `|w (.input k i t)| ≤ c2 * (log n)^2 * n^(1 / (d + 1))` for any `c1, c2 > 0`,
and proves `K_n / (K_tilde * n^(r + 1)) → ∞` for `K_n = n^(6d + r + 2)` under standard Lean
axioms for Kohler and Krzyżak (`arXiv:2210.01443`, `main.tex`).

## Main declarations

* `multiscaleKTilde`, `multiscaleKTilde_def`, `multiscaleKTilde_pos`,
  `multiscaleKTilde_le_eventually`, `tendsto_kn_div_multiscaleKTilde`
* `exists_scaled_multiscale_approx_weights`

## Source correspondence

* `main.tex` (`arXiv:2210.01443`), `\label{se4sub4}`
  (lines 2550–2605) and `\label{se4sub6}` (lines 2731–2787).

## Formalization Notes

* `\label{se4sub6}` (`main.tex` line 2742) prints `\tilde{K}_n = (l (2^l + 1)^{2d} + 1)^3` with the
  ambient dimension `d` in the interaction-model proof instead of the intrinsic interaction
  dimension `d^*`; since `K_n = n^{6 d^* + r + 2}`, this literal choice can violate
  `K_n / (\tilde{K}_n n^{r + 1}) → ∞` (e.g. `d = 10`, `d^* = 1`, `r = 2`). Using
  `multiscaleKTilde dStar c2 n` restores `\label{th1eq3}`. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter MeasureTheory Set
open scoped BigOperators

section ScaledMultiscale

/-- Canonical multiscale network width parameter `K_tilde(n) = (l * (2^l + 1)^(2d) + 1)^3` paired
with effective scale `δ_eff = max 1 (8 * d / c2) * n ^ (-1 / (d + 1))` and
`l = ⌈log(1 / δ_eff) / log 2⌉₊`. -/
def multiscaleKTilde (d : ℕ) (c2 : ℝ) (n : ℕ) : ℕ :=
  let κ_δ : ℝ := max 1 (8 * (d : ℝ) / c2)
  let δ : ℝ := κ_δ * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1))
  let l : ℕ := Nat.ceil (Real.log (1 / δ) / Real.log 2)
  (l * (2 ^ l + 1) ^ (2 * d) + 1) ^ 3

/-- Definitional expansion of `multiscaleKTilde`. -/
theorem multiscaleKTilde_def (d : ℕ) (c2 : ℝ) (n : ℕ) :
    multiscaleKTilde d c2 n =
      let κ_δ : ℝ := max 1 (8 * (d : ℝ) / c2)
      let δ : ℝ := κ_δ * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1))
      let l : ℕ := Nat.ceil (Real.log (1 / δ) / Real.log 2)
      (l * (2 ^ l + 1) ^ (2 * d) + 1) ^ 3 := rfl

/-- Positivity of `multiscaleKTilde d c2 n` for all `d, c2, n`. -/
theorem multiscaleKTilde_pos (d : ℕ) (c2 : ℝ) (n : ℕ) : 1 ≤ multiscaleKTilde d c2 n := by
  unfold multiscaleKTilde; exact Nat.one_le_pow 3 _ (Nat.succ_pos _)

private lemma one_lt_two_mul_log_two : (1 : ℝ) < 2 * Real.log 2 := by
  have hexp : Real.exp 1 < (2 : ℝ) ^ (2 : ℕ) := by
    have h := Real.exp_one_lt_d9
    linarith
  have hlog : (1 : ℝ) < Real.log ((2 : ℝ) ^ (2 : ℕ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp
  rwa [Real.log_pow, Nat.cast_ofNat] at hlog

private lemma multiscale_dyadic_grid_props (d : ℕ) (hd : 1 ≤ d) {c2 : ℝ} (hc2 : 0 < c2) :
    let κ_δ : ℝ := max 1 (8 * (d : ℝ) / c2)
    ∀ᶠ n : ℕ in atTop,
      let δ : ℝ := κ_δ * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1))
      let l : ℕ := Nat.ceil (Real.log (1 / δ) / Real.log 2)
      1 ≤ l ∧ 0 < δ ∧ δ < 1 / 2 ∧
        (1 / 2 : ℝ) * δ ≤ 1 / (2 : ℝ) ^ l ∧ 1 / (2 : ℝ) ^ l ≤ 1 * δ ∧
        (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) ∧
        (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) ∧
        (l : ℝ) ≤ 2 * Real.log n ∧
        8 * (d : ℝ) * Real.log n ^ 2 / δ ≤ c2 * Real.log n ^ 2 * (n : ℝ) ^ (1 / ((d : ℝ) + 1)) := by
  intro κ_δ
  have hκ_ge1 : 1 ≤ κ_δ := le_max_left _ _
  have hκ_ge_c2 : 8 * (d : ℝ) / c2 ≤ κ_δ := le_max_right _ _
  have hκ_pos : 0 < κ_δ := by positivity
  have hdn_pos : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
  have hnat_lim : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have hexp_κ : ∀ᶠ n : ℕ in atTop, 3 * κ_δ ≤ (n : ℝ) ^ (1 / ((d : ℝ) + 1)) :=
    ((tendsto_rpow_atTop hdn_pos).comp hnat_lim).eventually_ge_atTop _
  have hexp_3d : ∀ᶠ n : ℕ in atTop, (3 : ℝ) ^ (2 * d) ≤ (n : ℝ) ^ (1 / ((d : ℝ) + 1)) :=
    ((tendsto_rpow_atTop hdn_pos).comp hnat_lim).eventually_ge_atTop _
  have hlog_ge : ∀ᶠ n : ℕ in atTop, 3 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp hnat_lim).eventually_ge_atTop 3
  filter_upwards [hexp_κ, hexp_3d, hlog_ge, eventually_ge_atTop 2]
    with n hn_κ hn_3d hn_log hn2
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog1 : 1 ≤ Real.log n := by linarith only [hn_log]
  have hlog_pos : 0 < Real.log n := by linarith only [hn_log]
  set δ : ℝ := κ_δ * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1))
  set l : ℕ := Nat.ceil (Real.log (1 / δ) / Real.log 2)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have h_inv_δ : 1 / δ = (n : ℝ) ^ (1 / ((d : ℝ) + 1)) / κ_δ := by
    dsimp [δ]
    rw [one_div, mul_inv, show -(1 : ℝ) / ((d : ℝ) + 1) = -(1 / ((d : ℝ) + 1)) by ring,
      Real.rpow_neg hn_pos.le, inv_inv, mul_comm, ← div_eq_mul_inv]
  have h_inv_ge3 : 3 ≤ 1 / δ := by rw [h_inv_δ]; exact (le_div_iff₀ hκ_pos).mpr hn_κ
  have hδ_lt_half : δ < 1 / 2 := by
    have hle : δ ≤ 1 / 3 := by
      rw [← one_div_one_div δ]
      exact one_div_le_one_div_of_le (by norm_num) h_inv_ge3
    linarith only [hle]
  have hl_ratio_pos : 0 < Real.log (1 / δ) / Real.log 2 := by
    refine div_pos (Real.log_pos ?_) hlog2_pos
    linarith only [h_inv_ge3]
  have hl_ge1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hl_ratio_pos).ne'
  have hl_lo : Real.log (1 / δ) / Real.log 2 ≤ (l : ℝ) := Nat.le_ceil _
  have hl_hi : (l : ℝ) < Real.log (1 / δ) / Real.log 2 + 1 := Nat.ceil_lt_add_one hl_ratio_pos.le
  have h2l_ge : 1 / δ ≤ (2 : ℝ) ^ l := by
    have hlog_le : Real.log (1 / δ) ≤ Real.log ((2 : ℝ) ^ l) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlog2_pos).mp hl_lo
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
  have h2l_lt : (2 : ℝ) ^ l < 2 / δ := by
    have hlog_lt : Real.log ((2 : ℝ) ^ l) < Real.log (2 / δ) := by
      rw [Real.log_pow, Real.log_div two_ne_zero hδ_pos.ne']
      have h1 : (l : ℝ) * Real.log 2 < Real.log (1 / δ) + Real.log 2 := by
        refine (lt_div_iff₀ hlog2_pos).mp (hl_hi.trans_eq ?_)
        field_simp [hlog2_pos.ne']
      rw [one_div, Real.log_inv] at h1
      linarith only [h1]
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt
  have hc33 : (1 / 2 : ℝ) * δ ≤ 1 / (2 : ℝ) ^ l := by
    rw [show (1 / 2 : ℝ) * δ = 1 / (2 / δ) by field_simp [hδ_pos.ne']]
    exact one_div_le_one_div_of_le (by positivity) h2l_lt.le
  have hc34 : 1 / (2 : ℝ) ^ l ≤ 1 * δ := by
    rw [one_mul, ← one_div_one_div δ]
    exact one_div_le_one_div_of_le (by positivity) h2l_ge
  have h2l1_le : ((2 ^ l + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ (1 / ((d : ℝ) + 1)) := by
    have h2l_n : (2 : ℝ) ^ l ≤ 2 * (n : ℝ) ^ (1 / ((d : ℝ) + 1)) := by
      refine h2l_lt.le.trans ?_
      rw [show 2 / δ = 2 * (1 / δ) by ring, h_inv_δ]
      exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) hκ_ge1) zero_le_two
    have hn_rpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / ((d : ℝ) + 1)) :=
      Real.one_le_rpow hn_ge1 hdn_pos.le
    push_cast
    linarith only [h2l_n, hn_rpow_ge1]
  have hpow2 : (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
    calc (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ)
        = (((2 ^ l + 1 : ℕ) : ℝ)) ^ (2 * d) := by push_cast; rfl
      _ ≤ (3 * (n : ℝ) ^ (1 / ((d : ℝ) + 1))) ^ (2 * d) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h2l1_le (2 * d)
      _ = (3 : ℝ) ^ (2 * d) * ((n : ℝ) ^ (1 / ((d : ℝ) + 1))) ^ (2 * d) := mul_pow _ _ _
      _ ≤ (n : ℝ) ^ (1 / ((d : ℝ) + 1)) * (n : ℝ) ^ ((2 * (d : ℝ)) / ((d : ℝ) + 1)) := by
          refine mul_le_mul hn_3d ?_ (by positivity) (by positivity)
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / ((d : ℝ) + 1))) (2 * d),
            ← Real.rpow_mul hn_pos.le]
          apply le_of_eq; congr 1; push_cast; ring
      _ = (n : ℝ) ^ (((2 * (d : ℝ) + 1) / ((d : ℝ) + 1))) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (2 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1)]
          linarith
      _ = (n : ℝ) ^ (2 : ℕ) := by norm_cast
  have hpow3 : (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) :=
    hpow2.trans (pow_le_pow_right₀ hn_ge1 (by norm_num))
  have hl_le : (l : ℝ) ≤ 2 * Real.log n := by
    have hinv_le : 1 / δ ≤ (n : ℝ) ^ (1 / ((d : ℝ) + 1)) := by
      rw [h_inv_δ]; exact div_le_self (by positivity) hκ_ge1
    have hlog_inv : Real.log (1 / δ) ≤ (1 / ((d : ℝ) + 1)) * Real.log n := by
      refine (Real.log_le_log (by positivity) hinv_le).trans_eq ?_
      rw [Real.log_rpow hn_pos]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have hhalf_d : 1 / ((d : ℝ) + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le zero_lt_two (by linarith)
    have hlog_ratio_le : Real.log (1 / δ) / Real.log 2 ≤ Real.log n := by
      have h1 : Real.log (1 / δ) ≤ (1 / 2) * Real.log n :=
        hlog_inv.trans (mul_le_mul_of_nonneg_right hhalf_d hlog_pos.le)
      have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [one_lt_two_mul_log_two]
      calc Real.log (1 / δ) / Real.log 2
          ≤ ((1 / 2) * Real.log n) / Real.log 2 := div_le_div_of_nonneg_right h1 hlog2_pos.le
        _ ≤ (Real.log 2 * Real.log n) / Real.log 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hlog_pos.le) hlog2_pos.le
        _ = Real.log n := by field_simp [hlog2_pos.ne']
    linarith only [hl_hi, hlog_ratio_le, hlog1]
  have hinput_bd : 8 * (d : ℝ) * Real.log n ^ 2 / δ ≤
      c2 * Real.log n ^ 2 * (n : ℝ) ^ (1 / ((d : ℝ) + 1)) := by
    have h8d : 8 * (d : ℝ) / κ_δ ≤ c2 := by
      rw [div_le_iff₀ hκ_pos]
      exact (div_le_iff₀ hc2).mp hκ_ge_c2 |>.trans_eq (mul_comm _ _)
    calc 8 * (d : ℝ) * Real.log n ^ 2 / δ
        = 8 * (d : ℝ) * Real.log n ^ 2 * (1 / δ) := by ring
      _ = (8 * (d : ℝ) / κ_δ) * Real.log n ^ 2 * (n : ℝ) ^ (1 / ((d : ℝ) + 1)) := by
          rw [h_inv_δ]; ring
      _ ≤ c2 * Real.log n ^ 2 * (n : ℝ) ^ (1 / ((d : ℝ) + 1)) := by
          gcongr
  exact ⟨hl_ge1, hδ_pos, hδ_lt_half, hc33, hc34, hpow2, hpow3, hl_le, hinput_bd⟩

/-- Asymptotic upper bound `(multiscaleKTilde d c2 n : ℝ) ≤ 27 * (log n)^3 * n^6`. -/
theorem multiscaleKTilde_le_eventually (d : ℕ) (hd : 1 ≤ d) {c2 : ℝ} (hc2 : 0 < c2) :
    ∀ᶠ n : ℕ in atTop,
      (multiscaleKTilde d c2 n : ℝ) ≤ 27 * Real.log n ^ 3 * (n : ℝ) ^ (6 : ℕ) := by
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [multiscale_dyadic_grid_props d hd hc2, hlog, eventually_ge_atTop 2]
    with n hgrid hlog1 hn2
  obtain ⟨_, _, _, _, _, hpow2, _, hl_le, _⟩ := hgrid
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
  have h1_le_prod : (1 : ℝ) ≤ Real.log n * (n : ℝ) ^ (2 : ℕ) :=
    one_le_mul_of_one_le_of_one_le hlog1 (one_le_pow₀ hn_ge1)
  set l : ℕ := Nat.ceil (Real.log (1 / (max 1 (8 * (d : ℝ) / c2) *
    (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)))) / Real.log 2)
  have hbase : ((l * (2 ^ l + 1) ^ (2 * d) + 1 : ℕ) : ℝ) ≤
      3 * Real.log n * (n : ℝ) ^ (2 : ℕ) := by
    have hmul : (l : ℝ) * (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) ≤
        2 * Real.log n * (n : ℝ) ^ (2 : ℕ) :=
      mul_le_mul hl_le hpow2 (Nat.cast_nonneg _) (by positivity)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    linarith only [hmul, h1_le_prod]
  rw [multiscaleKTilde_def]
  calc (((l * (2 ^ l + 1) ^ (2 * d) + 1) ^ 3 : ℕ) : ℝ)
      = ((l * (2 ^ l + 1) ^ (2 * d) + 1 : ℕ) : ℝ) ^ 3 := by push_cast; rfl
    _ ≤ (3 * Real.log n * (n : ℝ) ^ (2 : ℕ)) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hbase 3
    _ = 27 * Real.log n ^ 3 * (n : ℝ) ^ (6 : ℕ) := by ring

/-- Over-parametrization divergence `\label{th1eq3}` for `K_n = n ^ (6 * d + r + 2)` and
`K_tilde = multiscaleKTilde d c2 n` at `τ = 1 / (1 + d)` (`1 ≤ d`, `0 < c2`). -/
theorem tendsto_kn_div_multiscaleKTilde (d r : ℕ) (hd : 1 ≤ d) {c2 : ℝ} (hc2 : 0 < c2) :
    Tendsto (fun n : ℕ ↦
      ((n ^ (6 * d + r + 2) : ℕ) : ℝ) /
        ((multiscaleKTilde d c2 n : ℝ) *
          (n : ℝ) ^ ((r : ℝ) * ((d : ℝ) + 1) * (1 / ((d : ℝ) + 1)) + 1))) atTop atTop := by
  have hlog : ∀ᶠ n : ℕ in atTop, 27 * Real.log n ^ 3 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop)).eventually_ge_atTop 27
    have h2 := eventually_log_pow_le_rpow 3 (by norm_num : (0 : ℝ) < 1 / 4)
    filter_upwards [h1, h2, eventually_ge_atTop 2] with n hn1 hn2 hn2'
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
    calc 27 * Real.log n ^ 3
        ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul hn1 hn2 (pow_nonneg hlog_nn _) (by positivity)
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have h_lower : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 / 2 : ℝ) ≤
        ((n ^ (6 * d + r + 2) : ℕ) : ℝ) /
          ((multiscaleKTilde d c2 n : ℝ) *
            (n : ℝ) ^ ((r : ℝ) * ((d : ℝ) + 1) * (1 / ((d : ℝ) + 1)) + 1)) := by
    filter_upwards [multiscaleKTilde_le_eventually d hd hc2, hlog, eventually_ge_atTop 2]
      with n hKt hn_log hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
    have hexp_eq : (r : ℝ) * ((d : ℝ) + 1) * (1 / ((d : ℝ) + 1)) + 1 = ((r + 1 : ℕ) : ℝ) := by
      field_simp [hd1_ne]; push_cast; ring
    have hKt_pos : 0 < (multiscaleKTilde d c2 n : ℝ) :=
      Nat.cast_pos.mpr (multiscaleKTilde_pos d c2 n)
    have hden_le : (multiscaleKTilde d c2 n : ℝ) *
        (n : ℝ) ^ ((r : ℝ) * ((d : ℝ) + 1) * (1 / ((d : ℝ) + 1)) + 1) ≤
        (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (6 + r + 1 : ℕ) := by
      rw [hexp_eq, Real.rpow_natCast]
      calc (multiscaleKTilde d c2 n : ℝ) * (n : ℝ) ^ (r + 1)
          ≤ (27 * Real.log n ^ 3 * (n : ℝ) ^ (6 : ℕ)) * (n : ℝ) ^ (r + 1) :=
            mul_le_mul_of_nonneg_right hKt (by positivity)
        _ = (27 * Real.log n ^ 3) * (n : ℝ) ^ (6 + r + 1 : ℕ) := by
            rw [mul_assoc, ← pow_add, show 6 + (r + 1) = 6 + r + 1 by omega]
        _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (6 + r + 1 : ℕ) :=
            mul_le_mul_of_nonneg_right hn_log (by positivity)
    have hdiv_ge : ((n ^ (6 * d + r + 2) : ℕ) : ℝ) /
        ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (6 + r + 1 : ℕ)) ≤
        ((n ^ (6 * d + r + 2) : ℕ) : ℝ) /
          ((multiscaleKTilde d c2 n : ℝ) *
            (n : ℝ) ^ ((r : ℝ) * ((d : ℝ) + 1) * (1 / ((d : ℝ) + 1)) + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    refine le_trans ?_ hdiv_ge
    push_cast
    have hpow_ge : (n : ℝ) ^ (6 + r + 1 + 1 : ℕ) ≤ (n : ℝ) ^ (6 * d + r + 2 : ℕ) :=
      pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega)) (by nlinarith)
    have hsub_ge : (n : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (6 + r + 1 : ℕ)) ≤
        (n : ℝ) ^ (6 * d + r + 2 : ℕ) := by
      calc (n : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (6 + r + 1 : ℕ))
          = ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (6 + r + 1 : ℕ) := by
            ring
        _ = (n : ℝ) * (n : ℝ) ^ (6 + r + 1 : ℕ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
        _ = (n : ℝ) ^ (6 + r + 1 + 1 : ℕ) := by
            rw [mul_comm, ← pow_succ]
        _ ≤ (n : ℝ) ^ (6 * d + r + 2 : ℕ) := hpow_ge
    exact (le_div_iff₀ (by positivity)).mpr hsub_ge
  exact tendsto_atTop_mono' atTop h_lower
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)

/-- Quantitative scaled multiscale approximation weights for `(p, C)`-smooth regression functions
(`1/2 ≤ p ≤ 1`, `0 < C`) with arbitrary initialization constants `c1, c2 > 0`, width budget
`multiscaleKTilde d c2 n`, input weight cap `c2 * (log n)^2 * n^(1 / (d + 1))`, `O(1)` uniform
supremum under `log n` perturbations, `O((log n)^2 * n^(-1 / (d + 1)))` perturbed `L_2`
approximation error, and `O(n^(-1 / (d + 1)))` outer weight squared norm. -/
theorem exists_scaled_multiscale_approx_weights {d : ℕ} (hd : 1 ≤ d) {p C : ℝ}
    (hp_lo : 1 / 2 ≤ p) (hp_hi : p ≤ 1) (hC : 0 < C) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPCSmooth p C f) {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2) {L r : ℕ}
    (hL : 2 ≤ L) (hr : 2 * d ≤ r) :
    ∃ (C_sup C_err : ℝ) (N₀ : ℕ), 0 < C_sup ∧ 0 < C_err ∧
      ∀ (P_X : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_X],
        P_X.support ⊆ EuclideanSpace.unitCube d →
        ∀ n : ℕ, N₀ ≤ n →
          ∃ w : ParallelDNNWeights (multiscaleKTilde d c2 n) d r L,
            (∀ k : Fin (multiscaleKTilde d c2 n), |w (.outer k)| ≤ c1 * Real.log n ^ 2) ∧
            (∀ (l' : Fin (L - 1)) (k : Fin (multiscaleKTilde d c2 n))
                (i : Fin r) (t : Fin (r + 1)),
              |w (.hidden l' k i t)| ≤ c1 * Real.log n ^ 2) ∧
            (∀ (k : Fin (multiscaleKTilde d c2 n)) (i : Fin r) (t : Fin (d + 1)),
              |w (.input k i t)| ≤
                c2 * Real.log n ^ 2 * (n : ℝ) ^ (1 / ((d : ℝ) + 1))) ∧
            (∀ wBar : ParallelDNNWeights (multiscaleKTilde d c2 n) d r L,
              (∀ (k : Fin (multiscaleKTilde d c2 n)) (i : Fin r) (t : Fin (d + 1)),
                |wBar (.input k i t) - w (.input k i t)| ≤ Real.log n) →
              (∀ (l' : Fin (L - 1)) (k : Fin (multiscaleKTilde d c2 n))
                  (i : Fin r) (t : Fin (r + 1)),
                |wBar (.hidden l' k i t) - w (.hidden l' k i t)| ≤ Real.log n) →
              (∫ x, ((∑ k : Fin (multiscaleKTilde d c2 n),
                    w (.outer k) * parallelSubNet Real.sigmoid wBar k x) - f x) ^ 2 ∂P_X ≤
                  C_err * Real.log n ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) ∧
              (∀ x ∈ EuclideanSpace.unitCube d,
                |∑ k : Fin (multiscaleKTilde d c2 n),
                  w (.outer k) * parallelSubNet Real.sigmoid wBar k x| ≤ C_sup)) ∧
            (∑ k : Fin (multiscaleKTilde d c2 n), (w (.outer k)) ^ 2 ≤
              C_err * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) := by
  obtain ⟨c35, c36, c37, hc35, hc36, hc37, hbase⟩ :=
    exists_multiscale_approx_weights_of_pow_le hd hp_lo hp_hi hC hf hc1
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1)
  obtain ⟨N₁, hN₁⟩ := hbase (L := L) (r := r) (s := 3) hL hr (by omega)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (multiscale_dyadic_grid_props d hd hc2)
  let κ_δ : ℝ := max 1 (8 * (d : ℝ) / c2)
  have hκ_ge1 : 1 ≤ κ_δ := le_max_left _ _
  let C_sup : ℝ := 2 * c36
  let C_err : ℝ := max (c35 * (7 * κ_δ)) (c37 * κ_δ)
  refine ⟨C_sup, C_err, max (max N₁ N₂) 3, by positivity, by positivity,
    fun P_X _ hsupp n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog1 : 1 ≤ Real.log n := by
    have hgt : Real.exp 1 ≤ (n : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9])
      (show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn3)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hgt
  obtain ⟨hl_ge1, hδ_pos, hδ_lt_half, hc33, hc34, hpow2, hpow3, hl_le, hinput_bd⟩ := hN₂ n hn2
  set δ : ℝ := κ_δ * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1))
  set l : ℕ := Nat.ceil (Real.log (1 / δ) / Real.log 2)
  have hKt_eq : (l * (2 ^ l + 1) ^ (2 * d) + 1) ^ 3 = multiscaleKTilde d c2 n := rfl
  obtain ⟨w, hw_out, hw_hid, hw_in, hpert, houter_sq⟩ :=
    hN₁ P_X hsupp (n := n) (l := l) (K_tilde := multiscaleKTilde d c2 n) (δ := δ)
      hn1 hl_ge1 hδ_pos hδ_lt_half hc33 hc34 hpow3 (le_of_eq hKt_eq)
  refine ⟨w, hw_out, hw_hid, fun k i t ↦ (hw_in k i t).trans hinput_bd, fun wBar hw_in_p hw_hid_p ↦
    ?_, ?_⟩
  · obtain ⟨hint_bd, hsup_bd⟩ := hpert wBar hw_in_p hw_hid_p
    have hl2_δ : (l : ℝ) ^ 2 * δ ≤ 4 * κ_δ * Real.log n ^ 2 *
        (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by
      have hl2 : (l : ℝ) ^ 2 ≤ 4 * Real.log n ^ 2 := by
        calc (l : ℝ) ^ 2 ≤ (2 * Real.log n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hl_le 2
          _ = 4 * Real.log n ^ 2 := by ring
      calc (l : ℝ) ^ 2 * δ ≤ (4 * Real.log n ^ 2) * δ :=
            mul_le_mul_of_nonneg_right hl2 hδ_pos.le
        _ = 4 * κ_δ * Real.log n ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by
            dsimp [δ]; ring
    have hδ_2p : δ ^ (2 * p) ≤ κ_δ * Real.log n ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by
      have h1 : δ ^ (2 * p) ≤ δ := Real.rpow_le_self_of_le_one hδ_pos.le
        (hδ_lt_half.le.trans (by norm_num)) (by linarith)
      have h2 : δ ≤ δ * Real.log n ^ 2 := le_mul_of_one_le_right hδ_pos.le (one_le_pow₀ hlog1)
      refine h1.trans (h2.trans_eq ?_)
      dsimp [δ]; ring
    have hrem : (l : ℝ) * (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) / (n : ℝ) ^ (3 : ℕ) ≤
        2 * κ_δ * Real.log n ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by
      have hn_rpow_le : (n : ℝ) ^ (-(1 : ℝ) : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) ?_
        rw [neg_div, neg_le_neg_iff]
        exact div_le_self zero_le_one (by linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd])
      calc (l : ℝ) * (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) / (n : ℝ) ^ (3 : ℕ)
          ≤ (2 * Real.log n) * (n : ℝ) ^ (2 : ℕ) / (n : ℝ) ^ (3 : ℕ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul hl_le hpow2 (Nat.cast_nonneg _) (by positivity)) (by positivity)
        _ = 2 * Real.log n * (n : ℝ) ^ (-(1 : ℝ) : ℝ) := by
            rw [Real.rpow_neg_one]; field_simp [hn_pos.ne']
        _ ≤ 2 * Real.log n ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by
            have hlog12 : Real.log n ≤ Real.log n ^ 2 := by nlinarith
            exact mul_le_mul (mul_le_mul_of_nonneg_left hlog12 zero_le_two) hn_rpow_le
              (by positivity) (by positivity)
        _ ≤ 2 * κ_δ * Real.log n ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by
            have := le_mul_of_one_le_right (by positivity :
              0 ≤ 2 * Real.log n ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) hκ_ge1
            linarith only [this]
    refine ⟨hint_bd.trans ?_, fun x hx ↦ (hsup_bd x hx).trans ?_⟩
    · calc c35 * ((l : ℝ) ^ 2 * δ + δ ^ (2 * p) +
            (l : ℝ) * (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) / (n : ℝ) ^ (3 : ℕ))
          ≤ c35 * (7 * κ_δ * Real.log n ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1))) := by
            gcongr; linarith only [hl2_δ, hδ_2p, hrem]
        _ = (c35 * (7 * κ_δ)) * Real.log n ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by ring
        _ ≤ C_err * Real.log n ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by
            gcongr; exact le_max_left _ _
    · have hdiv1 : (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) / (n : ℝ) ^ (3 : ℕ) ≤ 1 :=
        (div_le_one (by positivity)).mpr hpow3
      calc c36 * (1 + (((2 ^ l + 1 : ℕ) ^ (2 * d) : ℕ) : ℝ) / (n : ℝ) ^ (3 : ℕ))
          ≤ c36 * (1 + 1) := by gcongr
        _ = C_sup := by dsimp [C_sup]; ring
  · have h2l_pow_le : 1 / (2 : ℝ) ^ (2 * d * l) ≤ δ := by
      have h1 : 1 / (2 : ℝ) ^ (2 * d * l) = (1 / (2 : ℝ) ^ l) ^ (2 * d) := by
        rw [one_div_pow, mul_comm (2 * d) l, pow_mul]
      have h2 : (1 / (2 : ℝ) ^ l) ^ (2 * d) ≤ δ ^ (2 * d) :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hc34]) (2 * d)
      have h3 : δ ^ (2 * d) ≤ δ :=
        pow_le_of_le_one hδ_pos.le (hδ_lt_half.le.trans (by norm_num)) (by omega)
      exact h1.symm ▸ h2.trans h3
    calc ∑ k : Fin (multiscaleKTilde d c2 n), (w (.outer k)) ^ 2
        ≤ c37 / (2 : ℝ) ^ (2 * d * l) := houter_sq
      _ = c37 * (1 / (2 : ℝ) ^ (2 * d * l)) := by rw [mul_one_div]
      _ ≤ c37 * δ := mul_le_mul_of_nonneg_left h2l_pow_le hc37.le
      _ = (c37 * κ_δ) * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by dsimp [δ]; ring
      _ ≤ C_err * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by
          gcongr; exact le_max_right _ _

end ScaledMultiscale

end Papers.arxiv_2210_01443

end
