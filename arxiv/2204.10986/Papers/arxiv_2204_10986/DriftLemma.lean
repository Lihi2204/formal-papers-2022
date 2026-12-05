module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Liwei Zhang, Haoyang Liu, and Xiantao Xiao, "Regrets of Proximal Method of Multipliers for Online
Non-convex Optimization with Long Term Constraints", arXiv:2204.10986 (v2),
https://arxiv.org/abs/2204.10986. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Drift Lemma for Real Sequences

This module formalizes the deterministic real-sequence drift bound (a variation of Yu–Neely 2017,
Lemma 5) used to control the dual multiplier norms in the online proximal method of multipliers.

## Main declarations

- `exp_le_one_add_add_two_mul_sq`: elementary quadratic upper bound
  $\exp(\tau) \le 1 + \tau + 2\tau^2$ for $|\tau| \le 1$.
- `drift_seq_le`: uniform upper bound on any real sequence $Z_t$ with $Z_0 = 0$,
  bounded one-step increments $|Z_{t+1} - Z_t| \le \delta_{\max}$, and $t_0$-step negative drift
  $Z_{t+t_0} - Z_t \le -t_0 \zeta$ whenever $Z_t \ge \theta$.
- `drift_seq_le_witness`: concrete non-vacuity witness showing that the hypotheses of
  `drift_seq_le` are jointly satisfiable on a non-degenerate sequence.

## Source correspondence

- `drift_seq_le`: Lemma 6 (proof in Appendix A) of `arXiv:2204.10986v2`
  (`PMM_Nonconvex_Online_v2.tex`).
-/

namespace Papers.arxiv_2204_10986

public section

/-- Quadratic upper bound on the real exponential on `[-1, 1]`: for `|τ| ≤ 1`,
`Real.exp τ ≤ 1 + τ + 2 * τ ^ 2`. -/
theorem exp_le_one_add_add_two_mul_sq {τ : ℝ} (hτ : |τ| ≤ 1) :
    Real.exp τ ≤ 1 + τ + 2 * τ ^ 2 := by
  have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hτ)).2
  have hsq : 0 ≤ τ ^ 2 := sq_nonneg τ
  linarith

private lemma abs_sub_add_le_mul {Z : ℕ → ℝ} {δ_max : ℝ}
    (hstep : ∀ t : ℕ, |Z (t + 1) - Z t| ≤ δ_max) (t k : ℕ) :
    |Z (t + k) - Z t| ≤ (k : ℝ) * δ_max := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have htri : |Z (t + (k + 1)) - Z t| ≤
        |Z (t + k + 1) - Z (t + k)| + |Z (t + k) - Z t| := by
      have hsplit : Z (t + (k + 1)) - Z t =
          (Z (t + k + 1) - Z (t + k)) + (Z (t + k) - Z t) := by
        rw [Nat.add_assoc]
        ring
      rw [hsplit]
      exact abs_add_le _ _
    have hstep_k : |Z (t + k + 1) - Z (t + k)| ≤ δ_max := hstep (t + k)
    push_cast
    linarith

private lemma seq_le_mul_of_zero {Z : ℕ → ℝ} {δ_max : ℝ}
    (hZ0 : Z 0 = 0) (hstep : ∀ t : ℕ, |Z (t + 1) - Z t| ≤ δ_max) (t : ℕ) :
    Z t ≤ (t : ℝ) * δ_max := by
  have h := abs_sub_add_le_mul hstep 0 t
  rw [Nat.zero_add, hZ0, sub_zero] at h
  exact le_trans (le_abs_self (Z t)) h

private lemma exp_step_recurrence {Z : ℕ → ℝ} {t₀ : ℕ} {θ δ_max ζ : ℝ}
    (ht₀ : 0 < t₀) (hδ : 0 < δ_max) (hζ_pos : 0 < ζ) (hζ_le : ζ ≤ δ_max)
    (hstep : ∀ t : ℕ, |Z (t + 1) - Z t| ≤ δ_max)
    (hdrift : ∀ t : ℕ, θ ≤ Z t → Z (t + t₀) - Z t ≤ -(t₀ : ℝ) * ζ)
    (t : ℕ) :
    let r : ℝ := ζ / (4 * (t₀ : ℝ) * δ_max ^ 2)
    let ρ : ℝ := 1 - ζ ^ 2 / (8 * δ_max ^ 2)
    Real.exp (r * Z (t + t₀)) ≤
      ρ * Real.exp (r * Z t) + Real.exp (r * θ) * Real.exp (r * ((t₀ : ℝ) * δ_max)) := by
  intro r ρ
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr ht₀
  have hr_pos : 0 < r := by positivity
  have hρ_nonneg : 0 ≤ ρ := by
    change 0 ≤ 1 - ζ ^ 2 / (8 * δ_max ^ 2)
    have hsq : ζ ^ 2 ≤ δ_max ^ 2 := by nlinarith
    have hdiv : ζ ^ 2 / (8 * δ_max ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg δ_max]
    linarith
  set η : ℝ := Z (t + t₀) - Z t with hη_def
  have hη_abs : |η| ≤ (t₀ : ℝ) * δ_max := abs_sub_add_le_mul hstep t t₀
  have hη_le : η ≤ (t₀ : ℝ) * δ_max := le_trans (le_abs_self η) hη_abs
  by_cases hZt : θ ≤ Z t
  · have h_rη_abs : |r * η| ≤ 1 := by
      rw [abs_mul, abs_of_pos hr_pos]
      have hmul : r * |η| ≤ r * ((t₀ : ℝ) * δ_max) :=
        mul_le_mul_of_nonneg_left hη_abs hr_pos.le
      have hprod : r * ((t₀ : ℝ) * δ_max) = ζ / (4 * δ_max) := by
        dsimp [r]
        field_simp
      have hfrac : ζ / (4 * δ_max) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    have hexp_rη : Real.exp (r * η) ≤ 1 + r * η + 2 * (r * η) ^ 2 :=
      exp_le_one_add_add_two_mul_sq h_rη_abs
    have hη_sq : η ^ 2 ≤ ((t₀ : ℝ) * δ_max) ^ 2 := by
      rw [← sq_abs η]
      exact pow_le_pow_left₀ (abs_nonneg η) hη_abs 2
    have hquad : 2 * (r * η) ^ 2 ≤ r * (t₀ : ℝ) * ζ / 2 := by
      have h1 : 2 * (r * η) ^ 2 ≤ 2 * r ^ 2 * ((t₀ : ℝ) * δ_max) ^ 2 := by
        have hr2 : 0 ≤ 2 * r ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hη_sq hr2
        linarith [show 2 * (r * η) ^ 2 = 2 * r ^ 2 * η ^ 2 by ring]
      have h2 : 2 * r ^ 2 * ((t₀ : ℝ) * δ_max) ^ 2 = r * (t₀ : ℝ) * ζ / 2 := by
        dsimp [r]
        field_simp
        ring
      linarith
    have hη_drift : η ≤ -(t₀ : ℝ) * ζ := hdrift t hZt
    have hrη_le : r * η ≤ -r * (t₀ : ℝ) * ζ := by
      have h := mul_le_mul_of_nonneg_left hη_drift hr_pos.le
      linarith
    have hρ_eq : ρ = 1 - r * (t₀ : ℝ) * ζ / 2 := by
      dsimp [r, ρ]
      field_simp
      ring
    have hbracket : Real.exp (r * η) ≤ ρ := by linarith
    have hexp_split : Real.exp (r * Z (t + t₀)) = Real.exp (r * Z t) * Real.exp (r * η) := by
      rw [← Real.exp_add]
      congr 1
      rw [hη_def]
      ring
    have hcase1 : Real.exp (r * Z (t + t₀)) ≤ ρ * Real.exp (r * Z t) := by
      rw [hexp_split, mul_comm ρ]
      exact mul_le_mul_of_nonneg_left hbracket (Real.exp_pos _).le
    have hadd_nonneg : 0 ≤ Real.exp (r * θ) * Real.exp (r * ((t₀ : ℝ) * δ_max)) := by positivity
    linarith
  · push Not at hZt
    have hexp_split : Real.exp (r * Z (t + t₀)) = Real.exp (r * Z t) * Real.exp (r * η) := by
      rw [← Real.exp_add]
      congr 1
      rw [hη_def]
      ring
    have hle1 : Real.exp (r * Z t) ≤ Real.exp (r * θ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hZt.le hr_pos.le)
    have hle2 : Real.exp (r * η) ≤ Real.exp (r * ((t₀ : ℝ) * δ_max)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hη_le hr_pos.le)
    have hcase2 :
        Real.exp (r * Z (t + t₀)) ≤ Real.exp (r * θ) * Real.exp (r * ((t₀ : ℝ) * δ_max)) := by
      rw [hexp_split]
      exact mul_le_mul hle1 hle2 (Real.exp_pos _).le (Real.exp_pos _).le
    have hterm_nonneg : 0 ≤ ρ * Real.exp (r * Z t) :=
      mul_nonneg hρ_nonneg (Real.exp_pos _).le
    linarith

private lemma exp_bound_all {Z : ℕ → ℝ} {t₀ : ℕ} {θ δ_max ζ : ℝ}
    (hZ0 : Z 0 = 0) (ht₀ : 0 < t₀) (hθ : 0 ≤ θ) (hδ : 0 < δ_max)
    (hζ_pos : 0 < ζ) (hζ_le : ζ ≤ δ_max)
    (hstep : ∀ t : ℕ, |Z (t + 1) - Z t| ≤ δ_max)
    (hdrift : ∀ t : ℕ, θ ≤ Z t → Z (t + t₀) - Z t ≤ -(t₀ : ℝ) * ζ)
    (t : ℕ) :
    let r : ℝ := ζ / (4 * (t₀ : ℝ) * δ_max ^ 2)
    let ρ : ℝ := 1 - ζ ^ 2 / (8 * δ_max ^ 2)
    Real.exp (r * Z t) ≤
      (1 - ρ)⁻¹ * Real.exp (r * θ) * Real.exp (r * ((t₀ : ℝ) * δ_max)) := by
  intro r ρ
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr ht₀
  have hr_pos : 0 < r := by positivity
  have h1subρ_eq : 1 - ρ = ζ ^ 2 / (8 * δ_max ^ 2) := by
    dsimp [ρ]
    ring
  have h1subρ_pos : 0 < 1 - ρ := by
    rw [h1subρ_eq]
    positivity
  have h1subρ_le_one : 1 - ρ ≤ 1 := by
    rw [h1subρ_eq, div_le_one (by positivity)]
    nlinarith [sq_nonneg δ_max]
  have hρ_nonneg : 0 ≤ ρ := by linarith
  induction t using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ t₀
    · have hZn : Z n ≤ (t₀ : ℝ) * δ_max := by
        have h1 := seq_le_mul_of_zero hZ0 hstep n
        have h2 : (n : ℝ) ≤ (t₀ : ℝ) := Nat.cast_le.mpr hn
        have h3 : (n : ℝ) * δ_max ≤ (t₀ : ℝ) * δ_max :=
          mul_le_mul_of_nonneg_right h2 hδ.le
        linarith
      have hexp_le : Real.exp (r * Z n) ≤ Real.exp (r * ((t₀ : ℝ) * δ_max)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hZn hr_pos.le)
      have hfactor_ge_one : 1 ≤ (1 - ρ)⁻¹ * Real.exp (r * θ) := by
        have hinv : 1 ≤ (1 - ρ)⁻¹ := (one_le_inv₀ h1subρ_pos).mpr h1subρ_le_one
        have hexp_θ : 1 ≤ Real.exp (r * θ) := Real.one_le_exp (mul_nonneg hr_pos.le hθ)
        nlinarith
      calc
        Real.exp (r * Z n)
            ≤ 1 * Real.exp (r * ((t₀ : ℝ) * δ_max)) := by linarith
        _ ≤ ((1 - ρ)⁻¹ * Real.exp (r * θ)) * Real.exp (r * ((t₀ : ℝ) * δ_max)) :=
          mul_le_mul_of_nonneg_right hfactor_ge_one (Real.exp_pos _).le
    · push Not at hn
      have hlt : n - t₀ < n := Nat.sub_lt (lt_trans ht₀ hn) ht₀
      have heq : (n - t₀) + t₀ = n := Nat.sub_add_cancel hn.le
      have hrec := exp_step_recurrence ht₀ hδ hζ_pos hζ_le hstep hdrift (n - t₀)
      dsimp only at hrec
      rw [heq] at hrec
      have hprev := ih (n - t₀) hlt
      have hstep_ih :
          ρ * Real.exp (r * Z (n - t₀)) ≤
            ρ * ((1 - ρ)⁻¹ * Real.exp (r * θ) * Real.exp (r * ((t₀ : ℝ) * δ_max))) :=
        mul_le_mul_of_nonneg_left hprev hρ_nonneg
      have hcombine :
          ρ * ((1 - ρ)⁻¹ * Real.exp (r * θ) * Real.exp (r * ((t₀ : ℝ) * δ_max))) +
              Real.exp (r * θ) * Real.exp (r * ((t₀ : ℝ) * δ_max)) =
            (1 - ρ)⁻¹ * Real.exp (r * θ) * Real.exp (r * ((t₀ : ℝ) * δ_max)) := by
        have hne : 1 - ρ ≠ 0 := h1subρ_pos.ne'
        field_simp [hne]
        ring
      linarith

/-- Deterministic drift lemma for a real sequence: if `Z 0 = 0`, consecutive steps satisfy
`|Z (t + 1) - Z t| ≤ δ_max`, and whenever `θ ≤ Z t` the `t₀`-step increment satisfies
`Z (t + t₀) - Z t ≤ -t₀ * ζ` (with `0 < t₀`, `0 ≤ θ`, `0 < ζ ≤ δ_max`), then `Z t` is
uniformly bounded above for all `t : ℕ` by
`θ + t₀ * δ_max + t₀ * (4 * δ_max ^ 2 / ζ) * Real.log (8 * δ_max ^ 2 / ζ ^ 2)`. -/
theorem drift_seq_le {Z : ℕ → ℝ} {t₀ : ℕ} {θ δ_max ζ : ℝ}
    (hZ0 : Z 0 = 0) (ht₀ : 0 < t₀) (hθ : 0 ≤ θ) (hδ : 0 < δ_max)
    (hζ_pos : 0 < ζ) (hζ_le : ζ ≤ δ_max)
    (hstep : ∀ t : ℕ, |Z (t + 1) - Z t| ≤ δ_max)
    (hdrift : ∀ t : ℕ, θ ≤ Z t → Z (t + t₀) - Z t ≤ -(t₀ : ℝ) * ζ)
    (t : ℕ) :
    Z t ≤ θ + (t₀ : ℝ) * δ_max +
      (t₀ : ℝ) * (4 * δ_max ^ 2 / ζ) * Real.log (8 * δ_max ^ 2 / ζ ^ 2) := by
  set r : ℝ := ζ / (4 * (t₀ : ℝ) * δ_max ^ 2)
  set ρ : ℝ := 1 - ζ ^ 2 / (8 * δ_max ^ 2)
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr ht₀
  have hr_pos : 0 < r := by positivity
  have h1subρ_eq : 1 - ρ = ζ ^ 2 / (8 * δ_max ^ 2) := by
    dsimp [ρ]
    ring
  have h1subρ_inv : (1 - ρ)⁻¹ = 8 * δ_max ^ 2 / ζ ^ 2 := by
    rw [h1subρ_eq, inv_div]
  have hinv_pos : 0 < (1 - ρ)⁻¹ := by
    rw [h1subρ_inv]
    positivity
  have hexp := exp_bound_all hZ0 ht₀ hθ hδ hζ_pos hζ_le hstep hdrift t
  dsimp only at hexp
  have hlog := Real.log_le_log (Real.exp_pos (r * Z t)) hexp
  rw [Real.log_exp] at hlog
  have hlog_rhs :
      Real.log ((1 - ρ)⁻¹ * Real.exp (r * θ) * Real.exp (r * ((t₀ : ℝ) * δ_max))) =
        Real.log (8 * δ_max ^ 2 / ζ ^ 2) + r * θ + r * ((t₀ : ℝ) * δ_max) := by
    rw [Real.log_mul (mul_pos hinv_pos (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
      Real.log_mul hinv_pos.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp, h1subρ_inv]
  rw [hlog_rhs] at hlog
  have hdiv : Z t ≤ (Real.log (8 * δ_max ^ 2 / ζ ^ 2) + r * θ + r * ((t₀ : ℝ) * δ_max)) / r := by
    exact (le_div_iff₀ hr_pos).mpr (by linarith)
  have hsimp :
      (Real.log (8 * δ_max ^ 2 / ζ ^ 2) + r * θ + r * ((t₀ : ℝ) * δ_max)) / r =
        θ + (t₀ : ℝ) * δ_max +
          (t₀ : ℝ) * (4 * δ_max ^ 2 / ζ) * Real.log (8 * δ_max ^ 2 / ζ ^ 2) := by
    dsimp [r]
    field_simp
    ring
  linarith

/-- Non-vacuity witness for `drift_seq_le`: the bounded alternating sequence
`Z t = if t % 2 = 0 then 0 else 1` satisfies all hypotheses with `t₀ = 1`, `θ = 1`, `δ_max = 1`,
and `ζ = 1 / 2`, yielding the explicit drift bound. -/
theorem drift_seq_le_witness :
    let Z : ℕ → ℝ := fun t ↦ if t % 2 = 0 then 0 else 1
    Z 0 = 0 ∧
      (∀ t : ℕ, |Z (t + 1) - Z t| ≤ (1 : ℝ)) ∧
      (∀ t : ℕ, (1 : ℝ) ≤ Z t → Z (t + 1) - Z t ≤ -((1 : ℕ) : ℝ) * (1 / 2 : ℝ)) ∧
      ∀ t : ℕ, Z t ≤ (1 : ℝ) + ((1 : ℕ) : ℝ) * (1 : ℝ) +
        ((1 : ℕ) : ℝ) * (4 * (1 : ℝ) ^ 2 / (1 / 2 : ℝ)) *
          Real.log (8 * (1 : ℝ) ^ 2 / (1 / 2 : ℝ) ^ 2) := by
  intro Z
  have hZ0 : Z 0 = 0 := by simp [Z]
  have hstep : ∀ t : ℕ, |Z (t + 1) - Z t| ≤ (1 : ℝ) := by
    intro t
    dsimp [Z]
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · have hsucc : (t + 1) % 2 = 1 := by omega
      simp [h0, hsucc]
    · have hsucc : (t + 1) % 2 = 0 := by omega
      simp [h1, hsucc]
  have hdrift : ∀ t : ℕ, (1 : ℝ) ≤ Z t → Z (t + 1) - Z t ≤ -((1 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
    intro t hZt
    dsimp [Z] at hZt ⊢
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · exfalso
      simp only [h0, ↓reduceIte] at hZt
      linarith
    · have hsucc : (t + 1) % 2 = 0 := by omega
      simp only [h1, one_ne_zero, ↓reduceIte, hsucc]
      norm_num
  refine ⟨hZ0, hstep, hdrift, ?_⟩
  intro t
  exact drift_seq_le hZ0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hstep hdrift t

end

end Papers.arxiv_2204_10986
