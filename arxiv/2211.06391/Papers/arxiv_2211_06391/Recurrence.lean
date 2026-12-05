module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Jarman, Yotam Yaniv, Deanna
   Needell, "Online Signal Recovery via Heavy Ball Kaczmarz", arXiv:2211.06391 (v1),
   https://arxiv.org/abs/2211.06391. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06391.Defs

/-!
# Second-Order Linear Recurrence Decay Bound

Proves the geometric decay bound for non-negative sequences `{F_t}_{t ≥ 0}` with `F_0 = F_1`
satisfying `F_{t+1} ≤ a₁ F_t + a₂ F_{t-1}` for `t ≥ 1` with `0 < a₂` and `a₁ + a₂ < 1`
(Lemma 1 in `arXiv:2211.06391v1`, cited from Loizou and Richtárik 2020, Lemma 9).

## Main declarations

- `Papers.arxiv_2211_06391.recurrenceRateQ_pos`: positivity `0 < q` when `0 < a₂`.
- `Papers.arxiv_2211_06391.recurrenceDelta_pos`: positivity `0 < δ = q - a₁` when `0 < a₂`.
- `Papers.arxiv_2211_06391.recurrenceRateQ_lt_one`: contraction `q < 1` when `0 < a₂` and
  `a₁ + a₂ < 1`.
- `Papers.arxiv_2211_06391.add_le_recurrenceRateQ`: comparison `a₁ + a₂ ≤ q` when `0 ≤ a₂`
  and `a₁ + a₂ ≤ 1`.
- `Papers.arxiv_2211_06391.second_order_recurrence_bound`: `F_{t+1} ≤ q^t (1 + δ) F_0` for all
  `t ≥ 1` (and `t ≥ 0`).
- `Papers.arxiv_2211_06391.second_order_recurrence_bound_all`: rescaled constant `δ' > 0`
  giving `F_t ≤ q^t (1 + δ') F_0` for every `t : ℕ`.
- `Papers.arxiv_2211_06391.second_order_recurrence_bound_nonvacuity`: unconditional non-degenerate
  witness (with `a₁ < 0` and `F_0 > 0`) for `second_order_recurrence_bound`.

## Source correspondence

Corresponds to `asilomarPaper.tex` (`arXiv:2211.06391v1`):
- `\label{lem:1}` (lines 150–156): `recurrenceRateQ_lt_one`, `recurrenceDelta_pos`,
  `add_le_recurrenceRateQ`, `second_order_recurrence_bound`.

## Source notes

See `Papers/arxiv_2211_06391/README.md` (`## Formalization Notes`): `add_le_recurrenceRateQ`
proves the sharp direction `a₁ + a₂ ≤ q` (matching line 264 rather than the reversed
`q ≤ a₁ + a₂` on line 155), and `second_order_recurrence_bound_all` provides the `q^t` indexing
for all `t ≥ 0`.
-/

public section

namespace Papers.arxiv_2211_06391

/-- The dominant characteristic root `q = (a₁ + √(a₁² + 4a₂)) / 2` is strictly positive whenever
`0 < a₂`. -/
theorem recurrenceRateQ_pos {a₁ a₂ : ℝ} (ha₂ : 0 < a₂) : 0 < recurrenceRateQ a₁ a₂ := by
  rw [recurrenceRateQ_def]
  have hdisc : 0 < a₁ ^ 2 + 4 * a₂ := by positivity
  have hlt : -a₁ < Real.sqrt (a₁ ^ 2 + 4 * a₂) := by
    by_cases h : -a₁ ≤ 0
    · exact lt_of_le_of_lt h (Real.sqrt_pos.mpr hdisc)
    · push Not at h
      calc
        -a₁ = Real.sqrt ((-a₁) ^ 2) := (Real.sqrt_sq h.le).symm
        _ < Real.sqrt (a₁ ^ 2 + 4 * a₂) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith

/-- The overshoot parameter `δ = q - a₁` is strictly positive whenever `0 < a₂`. -/
theorem recurrenceDelta_pos {a₁ a₂ : ℝ} (ha₂ : 0 < a₂) : 0 < recurrenceDelta a₁ a₂ := by
  rw [recurrenceDelta_def, recurrenceRateQ_def]
  have hdisc : 0 < a₁ ^ 2 + 4 * a₂ := by positivity
  have hlt : a₁ < Real.sqrt (a₁ ^ 2 + 4 * a₂) := by
    by_cases h : a₁ ≤ 0
    · exact lt_of_le_of_lt h (Real.sqrt_pos.mpr hdisc)
    · push Not at h
      calc
        a₁ = Real.sqrt (a₁ ^ 2) := (Real.sqrt_sq h.le).symm
        _ < Real.sqrt (a₁ ^ 2 + 4 * a₂) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith

/-- When `0 < a₂` and `a₁ + a₂ < 1`, the characteristic root satisfies `q < 1`. -/
theorem recurrenceRateQ_lt_one {a₁ a₂ : ℝ} (ha₂ : 0 < a₂) (hsum : a₁ + a₂ < 1) :
    recurrenceRateQ a₁ a₂ < 1 := by
  rw [recurrenceRateQ_def]
  have hpos : 0 < 2 - a₁ := by linarith
  have hsq : a₁ ^ 2 + 4 * a₂ < (2 - a₁) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (a₁ ^ 2 + 4 * a₂) < 2 - a₁ := by
    calc
      Real.sqrt (a₁ ^ 2 + 4 * a₂) < Real.sqrt ((2 - a₁) ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) hsq
      _ = 2 - a₁ := Real.sqrt_sq hpos.le
  linarith

/-- When `0 ≤ a₂` and `a₁ + a₂ ≤ 1`, the characteristic root satisfies
`a₁ + a₂ ≤ q` (with strict inequality when `0 < a₂` and `a₁ + a₂ < 1`). -/
theorem add_le_recurrenceRateQ {a₁ a₂ : ℝ} (ha₂ : 0 ≤ a₂) (hle : a₁ + a₂ ≤ 1) :
    a₁ + a₂ ≤ recurrenceRateQ a₁ a₂ := by
  rw [recurrenceRateQ_def]
  have hmul : 0 ≤ 4 * a₂ * (1 - (a₁ + a₂)) := mul_nonneg (by positivity) (by linarith)
  have hsq : (a₁ + 2 * a₂) ^ 2 ≤ a₁ ^ 2 + 4 * a₂ := by
    linarith [show a₁ ^ 2 + 4 * a₂ - (a₁ + 2 * a₂) ^ 2 = 4 * a₂ * (1 - (a₁ + a₂)) by ring]
  have hsqrt : a₁ + 2 * a₂ ≤ Real.sqrt (a₁ ^ 2 + 4 * a₂) :=
    Real.le_sqrt_of_sq_le hsq
  linarith

/-- Characteristic quadratic identity `q² = a₁ q + a₂` for `0 ≤ a₂`. -/
theorem recurrenceRateQ_sq {a₁ a₂ : ℝ} (ha₂ : 0 ≤ a₂) :
    recurrenceRateQ a₁ a₂ ^ 2 = a₁ * recurrenceRateQ a₁ a₂ + a₂ := by
  rw [recurrenceRateQ_def]
  have hsq : Real.sqrt (a₁ ^ 2 + 4 * a₂) ^ 2 = a₁ ^ 2 + 4 * a₂ :=
    Real.sq_sqrt (by positivity)
  linear_combination (1 / 4 : ℝ) * hsq

/-- Algebraic identity `q (1 + δ) = q + a₂` where `δ = q - a₁`. -/
theorem recurrenceRateQ_mul_one_add_delta {a₁ a₂ : ℝ} (ha₂ : 0 ≤ a₂) :
    recurrenceRateQ a₁ a₂ * (1 + recurrenceDelta a₁ a₂) = recurrenceRateQ a₁ a₂ + a₂ := by
  rw [recurrenceDelta_def]
  have hq2 := recurrenceRateQ_sq (a₁ := a₁) ha₂
  linear_combination hq2

/-- **Second-Order Recurrence Decay Bound**: if `{F_t}_{t ≥ 0}` is non-negative with `F_0 = F_1`
and satisfies `F_{t+1} ≤ a₁ F_t + a₂ F_{t-1}` for all `t ≥ 1` where `0 < a₂` and `a₁ + a₂ < 1`,
then `F_{t+1} ≤ q^t (1 + δ) F_0` holds for all `t : ℕ` (in particular all `t ≥ 1`). -/
theorem second_order_recurrence_bound {F : ℕ → ℝ} {a₁ a₂ : ℝ}
    (ha₂ : 0 < a₂) (hsum : a₁ + a₂ < 1)
    (hF_nonneg : ∀ t : ℕ, 0 ≤ F t) (hF_init : F 0 = F 1)
    (hF_rec : ∀ t : ℕ, 1 ≤ t → F (t + 1) ≤ a₁ * F t + a₂ * F (t - 1)) (t : ℕ) :
    F (t + 1) ≤ recurrenceRateQ a₁ a₂ ^ t * (1 + recurrenceDelta a₁ a₂) * F 0 := by
  set q := recurrenceRateQ a₁ a₂
  set δ := recurrenceDelta a₁ a₂
  have hq_pos : 0 < q := recurrenceRateQ_pos ha₂
  have hq_lt : q < 1 := recurrenceRateQ_lt_one ha₂ hsum
  have hδ_pos : 0 < δ := recurrenceDelta_pos ha₂
  have ha₁_add_δ : a₁ + δ = q := by
    dsimp only [q, δ]
    rw [recurrenceDelta_def]
    ring
  have hq_mul_δ : q * δ = a₂ := by
    dsimp only [q, δ]
    rw [recurrenceDelta_def]
    linear_combination recurrenceRateQ_sq (a₁ := a₁) ha₂.le
  let G : ℕ → ℝ := fun k ↦ F (k + 1) + δ * F k
  have hG_bound : ∀ k : ℕ, G k ≤ q ^ k * (1 + δ) * F 0 := by
    intro k
    induction k with
    | zero =>
      have h0 : G 0 = q ^ 0 * (1 + δ) * F 0 := by
        simp only [G, pow_zero, one_mul, ← hF_init]
        ring
      exact h0.le
    | succ k ih =>
      have hrec : F (k + 2) ≤ a₁ * F (k + 1) + a₂ * F k := by
        simpa using hF_rec (k + 1) (by omega)
      have hstep : G (k + 1) ≤ q * G k := by
        dsimp only [G]
        calc
          F (k + 2) + δ * F (k + 1)
            ≤ (a₁ * F (k + 1) + a₂ * F k) + δ * F (k + 1) := by gcongr
          _ = (a₁ + δ) * F (k + 1) + a₂ * F k := by ring
          _ = q * F (k + 1) + (q * δ) * F k := by rw [ha₁_add_δ, hq_mul_δ]
          _ = q * (F (k + 1) + δ * F k) := by ring
      calc
        G (k + 1) ≤ q * G k := hstep
        _ ≤ q * (q ^ k * (1 + δ) * F 0) := mul_le_mul_of_nonneg_left ih hq_pos.le
        _ = q ^ (k + 1) * (1 + δ) * F 0 := by ring
  have hδF : 0 ≤ δ * F t := mul_nonneg hδ_pos.le (hF_nonneg t)
  calc
    F (t + 1) ≤ F (t + 1) + δ * F t := le_add_of_nonneg_right hδF
    _ = G t := rfl
    _ ≤ q ^ t * (1 + δ) * F 0 := hG_bound t

/-- Uniform-index version of `second_order_recurrence_bound`: there exists `δ' > 0` (namely
`(1 + δ) / q - 1`) such that `F_t ≤ q^t (1 + δ') F_0` holds for every `t : ℕ` including `t = 0`
and `t = 1`. -/
theorem second_order_recurrence_bound_all {F : ℕ → ℝ} {a₁ a₂ : ℝ}
    (ha₂ : 0 < a₂) (hsum : a₁ + a₂ < 1)
    (hF_nonneg : ∀ t : ℕ, 0 ≤ F t) (hF_init : F 0 = F 1)
    (hF_rec : ∀ t : ℕ, 1 ≤ t → F (t + 1) ≤ a₁ * F t + a₂ * F (t - 1)) :
    ∃ δ' > 0, ∀ t : ℕ, F t ≤ recurrenceRateQ a₁ a₂ ^ t * (1 + δ') * F 0 := by
  set q := recurrenceRateQ a₁ a₂
  set δ := recurrenceDelta a₁ a₂
  have hq_pos : 0 < q := recurrenceRateQ_pos ha₂
  have hq_lt : q < 1 := recurrenceRateQ_lt_one ha₂ hsum
  have hδ_pos : 0 < δ := recurrenceDelta_pos ha₂
  have hF0 : 0 ≤ F 0 := hF_nonneg 0
  refine ⟨(1 + δ) / q - 1, sub_pos.mpr ((one_lt_div hq_pos).mpr (by linarith)), ?_⟩
  · intro t
    have h1d : 1 + ((1 + δ) / q - 1) = (1 + δ) / q := by ring
    rw [h1d]
    rcases t with _ | k
    · simp only [pow_zero, one_mul]
      have hge1 : 1 ≤ (1 + δ) / q := (one_le_div hq_pos).mpr (by linarith)
      nlinarith
    · have hk := second_order_recurrence_bound ha₂ hsum hF_nonneg hF_init hF_rec k
      have hpow : q ^ (k + 1) * ((1 + δ) / q) = q ^ k * (1 + δ) := by
        rw [pow_succ]
        field_simp [hq_pos.ne']
      calc
        F (k + 1) ≤ q ^ k * (1 + δ) * F 0 := hk
        _ = q ^ (k + 1) * ((1 + δ) / q) * F 0 := by rw [hpow]

/-- Unconditional non-degenerate witness for `second_order_recurrence_bound` (with negative `a₁`,
`a₁ = -1 / 4`, `a₂ = 3 / 4`, `F 0 = 1 > 0`), showing joint satisfiability and conclusion. -/
theorem second_order_recurrence_bound_nonvacuity :
    ∃ (F : ℕ → ℝ) (a₁ a₂ : ℝ),
      0 < a₂ ∧ a₁ + a₂ < 1 ∧ (∀ t : ℕ, 0 ≤ F t) ∧ F 0 = F 1 ∧
      (∀ t : ℕ, 1 ≤ t → F (t + 1) ≤ a₁ * F t + a₂ * F (t - 1)) ∧
      0 < F 0 ∧
      ∀ t : ℕ, F (t + 1) ≤ recurrenceRateQ a₁ a₂ ^ t * (1 + recurrenceDelta a₁ a₂) * F 0 := by
  let F : ℕ → ℝ
    | 0 => 1
    | t + 1 => (1 / 2 : ℝ) ^ t
  have ha₂ : (0 : ℝ) < 3 / 4 := by norm_num
  have hsum : (-1 / 4 : ℝ) + 3 / 4 < 1 := by norm_num
  have hnonneg : ∀ t : ℕ, 0 ≤ F t := fun t ↦ by
    rcases t with _ | t <;> dsimp only [F] <;> positivity
  have hinit : F 0 = F 1 := by norm_num [F]
  have hrec : ∀ t : ℕ, 1 ≤ t → F (t + 1) ≤ (-1 / 4 : ℝ) * F t + (3 / 4 : ℝ) * F (t - 1) := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp ht)
    rcases k with _ | k
    · norm_num [F]
    · simp only [Nat.succ_sub_one]
      dsimp only [F]
      have hnonneg_pow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
      nlinarith [show (1 / 2 : ℝ) ^ (k + 2) = (1 / 4) * (1 / 2 : ℝ) ^ k by ring,
        show (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) * (1 / 2 : ℝ) ^ k by ring]
  exact ⟨F, -1 / 4, 3 / 4, ha₂, hsum, hnonneg, hinit, hrec, by norm_num [F],
    second_order_recurrence_bound ha₂ hsum hnonneg hinit hrec⟩

end Papers.arxiv_2211_06391
