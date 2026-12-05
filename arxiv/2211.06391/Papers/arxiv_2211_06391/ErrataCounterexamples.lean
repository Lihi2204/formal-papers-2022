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
public import Papers.arxiv_2211_06391.Recurrence
public import Papers.arxiv_2211_06391.StepBound

import Papers.arxiv_2211_06391.MatrixExpectation

/-!
# Formalized Counterexamples for Source Statement Notes and Sharpness Boundaries

Constructive Lean 4 proofs witnessing the statement discrepancies in Jarman, Yaniv, and Needell,
*Online Signal Recovery via Heavy Ball Kaczmarz* (`arXiv:2211.06391v1`), together with the
sharpness boundary lemma for the standing non-negativity assumption `0 ≤ β`.

## Main declarations

- `Papers.arxiv_2211_06391.ohbk_negative_beta_divergence`: **sharpness boundary lemma**
  (not a source discrepancy) showing why the standing hypothesis `0 ≤ β` from §1.2 (line 61) and
  §2 (line 68) cannot be dropped from Theorem 1's standalone inequality (`β = -1`, `n = 1`).
- `Papers.arxiv_2211_06391.errata_recurrence_a1_add_a2_direction`: Lemma 1 (line 155) writes
  `q ≤ a₁ + a₂` backwards; in fact `a₁ + a₂ < q` strictly whenever `a₂ > 0` and `a₁ + a₂ < 1`.
- `Papers.arxiv_2211_06391.errata_recurrence_a1_add_a2_witness`: concrete non-vacuity witness
  at `a₁ = 1 / 2`, `a₂ = 1 / 4` (`0 < a₂`, `a₁ + a₂ < 1`, `¬ (q ≤ a₁ + a₂)`).
- `Papers.arxiv_2211_06391.errata_theorem1_t_one_exponent_shift`: Theorem 1 (line 137) and
  Section 4 (line 261) write `𝔼[‖x_t - x*‖²] ≤ q^t (1 + δ) ‖x₀ - x*‖²` with `δ = q - a₁`,
  which fails at `t = 1` under all standing hypotheses (`n = 2`, `β = 1 / 16 ∈ (0, 1)`,
  `W = (1 / 2) I₂`, `a₂ > 0`, `a₁ + a₂ < 1`, `x₀ ≠ x*`) since `x₁ = x₀` and `q(1 + δ) < 1`.
- `Papers.arxiv_2211_06391.errata_line187_missing_square`: Section 4 (lines 187 and 192)
  omits the square on `‖x_{t-1} - x*‖` in the bound for `β² ‖x_t - x_{t-1}‖²`.
- `Papers.arxiv_2211_06391.errata_line259_plus_sign`: Section 4 (line 259) prints
  `+(1 + β) σ_min(W)` instead of `-(1 + β) σ_min(W)` in `a₁ + a₂ < 1`, making the displayed
  inequality impossible for all `β > 0` and `σ_min(W), σ_max(W) ≥ 0`.
- `Papers.arxiv_2211_06391.errata_line264_radical_typo`: Section 4 (line 264) prints
  `√(a₁² + 4a₁)` instead of `√(a₁² + 4a₂)`, yielding a value strictly greater than `1` and
  distinct from `q` under standing hypotheses (`β = 1 / 16`, `σ_min(W) = σ_max(W) = 1 / 2`).

## Source notes

See `Papers/arxiv_2211_06391/README.md` (`## Formalization Notes`) for the collegial summary of
these source-statement notes and sharpness boundaries.
-/

public section

namespace Papers.arxiv_2211_06391

private def fibSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fibSeq n + fibSeq (n + 1)

private def alternatingFibCoeff : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 => alternatingFibCoeff k - alternatingFibCoeff (k + 1)

private lemma alternatingFibCoeff_succ_succ (k : ℕ) :
    alternatingFibCoeff (k + 2) = alternatingFibCoeff k - alternatingFibCoeff (k + 1) := rfl

private lemma alternatingFibCoeff_even_odd (m : ℕ) :
    alternatingFibCoeff (2 * m + 2) = -(fibSeq (2 * m) : ℝ) ∧
      alternatingFibCoeff (2 * m + 3) = (fibSeq (2 * m + 1) : ℝ) := by
  induction m with
  | zero =>
    simp [alternatingFibCoeff, fibSeq]
  | succ m ih =>
    have h2 : 2 * (m + 1) + 2 = (2 * m + 2) + 2 := by ring
    have h3 : 2 * (m + 1) + 3 = (2 * m + 3) + 2 := by ring
    have heven : alternatingFibCoeff ((2 * m + 2) + 2) = -(fibSeq (2 * m + 2) : ℝ) := by
      rw [alternatingFibCoeff_succ_succ, ih.1, ih.2]
      have hfib : (fibSeq (2 * m + 2) : ℝ) =
          (fibSeq (2 * m) : ℝ) + (fibSeq (2 * m + 1) : ℝ) := by
        simp only [fibSeq, Nat.cast_add]
      linarith
    have hodd : alternatingFibCoeff ((2 * m + 3) + 2) = (fibSeq (2 * m + 3) : ℝ) := by
      rw [alternatingFibCoeff_succ_succ, heven, ih.2]
      have hfib : (fibSeq (2 * m + 3) : ℝ) =
          (fibSeq (2 * m + 1) : ℝ) + (fibSeq (2 * m + 2) : ℝ) := by
        simp only [fibSeq, Nat.cast_add]
      linarith
    rw [h2, h3]
    exact ⟨heven, hodd⟩

private lemma id_le_fibSeq_two_mul_add_one (m : ℕ) : m + 1 ≤ fibSeq (2 * m + 1) := by
  induction m with
  | zero => simp [fibSeq]
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
    rw [h1]
    simp only [fibSeq]
    omega

/-- **Sharpness boundary lemma (`0 ≤ β` cannot be dropped from Theorem 1)**:
Throughout Sections 1.2 (line 61), 2 (line 68), and 4 (line 259), the paper restricts to
`0 ≤ β` (or `β ∈ (0, 1)`). This boundary lemma shows why `0 ≤ β` cannot be dropped from
Theorem 1's standalone inequality (`4β + 4β² - (1 + β)σ_min(W) + β σ_max(W) < 0`): for `n = 1`,
`W = 1`, `σ_min(W) = σ_max(W) = 1`, and `β = -1`, the inequality evaluates to `-1 < 0`, yet the
noiseless `OHBK(-1)` iterates for `φ_t = e₀`, `x₀ = e₀`, `x* = 0` satisfy
`x_{2m+3} = Fib(2m+1) • e₀` and diverge, refuting any geometric decay bound
`‖x_t - x*‖² ≤ q^t (1 + δ) ‖x₀ - x*‖²` with `q ∈ (0, 1)` (not a paper erratum). -/
theorem ohbk_negative_beta_divergence :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    ohbkConvergenceCond (-1) 1 1 ∧
      ¬ ∃ δ > 0, ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ,
        ‖ohbkNoiselessIter (-1) e₀ 0 (fun _ ↦ e₀) t - 0‖ ^ 2 ≤
          q ^ t * (1 + δ) * ‖e₀ - 0‖ ^ 2 := by
  intro e₀
  refine ⟨by rw [ohbkConvergenceCond_iff]; norm_num, ?_⟩
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hiter : ∀ t : ℕ,
      ohbkNoiselessIter (-1) e₀ 0 (fun _ ↦ e₀) t = alternatingFibCoeff t • e₀ := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      rcases t with _ | _ | k
      · simp [ohbkNoiselessIter_zero, alternatingFibCoeff]
      · simp [ohbkNoiselessIter_one, alternatingFibCoeff]
      · rw [ohbkNoiselessIter_succ_succ, ih (k + 1) (by omega), ih k (by omega), ohbkStep_def]
        simp only [inner_zero_right, sub_zero, inner_smul_right,
          real_inner_self_eq_norm_sq, he₀, one_pow, div_one, mul_one, sub_self,
          zero_add, neg_one_smul, neg_sub, alternatingFibCoeff, sub_smul]
  rintro ⟨δ, hδ, q, ⟨hq0, hq1⟩, hbound⟩
  have hC : 0 < 1 + δ := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (1 + δ)
  have hb := hbound (2 * m + 3)
  rw [hiter (2 * m + 3), sub_zero, sub_zero, norm_smul, he₀, mul_one, Real.norm_eq_abs,
    sq_abs, (alternatingFibCoeff_even_odd m).2, one_pow, mul_one] at hb
  have hfib_le : ((m + 1 : ℕ) : ℝ) ≤ (fibSeq (2 * m + 1) : ℝ) := by
    exact_mod_cast id_le_fibSeq_two_mul_add_one m
  have hsq_ge : (1 + δ) < (fibSeq (2 * m + 1) : ℝ) ^ 2 := by
    have hm1 : 1 + δ < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h1 : 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    nlinarith
  have hqt_le : q ^ (2 * m + 3) * (1 + δ) ≤ 1 + δ := by
    have hpow : q ^ (2 * m + 3) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    nlinarith
  linarith

/-- **Erratum (Lemma 1, line 155, reversed inequality `q ≤ a₁ + a₂`)**:
Whenever `0 < a₂` and `a₁ + a₂ < 1`, the root `q = (a₁ + √(a₁² + 4a₂)) / 2` satisfies
`a₁ + a₂ < q` strictly (as written on line 264), so `q ≤ a₁ + a₂` on line 155 is false. -/
theorem errata_recurrence_a1_add_a2_direction {a₁ a₂ : ℝ} (ha₂ : 0 < a₂) (hsum : a₁ + a₂ < 1) :
    ¬ (recurrenceRateQ a₁ a₂ ≤ a₁ + a₂) := by
  push Not
  rw [recurrenceRateQ_def]
  have hdiff : (a₁ + 2 * a₂) ^ 2 < a₁ ^ 2 + 4 * a₂ := by nlinarith
  have hsqrt : a₁ + 2 * a₂ < Real.sqrt (a₁ ^ 2 + 4 * a₂) := by
    by_cases hnonneg : 0 ≤ a₁ + 2 * a₂
    · rw [← Real.sqrt_sq hnonneg]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hdiff
    · push Not at hnonneg
      exact lt_of_lt_of_le hnonneg (Real.sqrt_nonneg _)
  linarith

/-- Concrete non-vacuity witness for `errata_recurrence_a1_add_a2_direction` at `a₁ = 1 / 2`,
`a₂ = 1 / 4`, satisfying `0 < a₂` and `a₁ + a₂ < 1` while refuting `q ≤ a₁ + a₂`. -/
theorem errata_recurrence_a1_add_a2_witness :
    let a₁ : ℝ := 1 / 2
    let a₂ : ℝ := 1 / 4
    0 < a₂ ∧ a₁ + a₂ < 1 ∧ ¬ (recurrenceRateQ a₁ a₂ ≤ a₁ + a₂) := by
  intro a₁ a₂
  exact ⟨by norm_num, by norm_num,
    errata_recurrence_a1_add_a2_direction (by norm_num) (by norm_num)⟩

/-- **Erratum (Theorem 1, line 137 & Section 4, line 261, `t = 1` shift for `δ = q - a₁`)**:
Under all standing hypotheses (`n = 2`, `β = 1 / 16 ∈ (0, 1)`, `W = (1 / 2) I₂` with
`σ_min(W) = σ_max(W) = 1 / 2`, `a₁ = 85 / 128`, `a₂ = 13 / 128 > 0`, `a₁ + a₂ < 1`,
`4β + 4β² - (1 + β)σ_min(W) + β σ_max(W) < 0`, `x₀ ≠ x*`), for `δ = q - a₁` we have
`q^1 (1 + δ) = q + a₂ < 1`, whereas `x₁ = x₀` gives
`q^1 (1 + δ) ‖x₀ - x*‖² < ‖x₁ - x*‖²` for every measurement sequence `φ`. -/
theorem errata_theorem1_t_one_exponent_shift :
    let β : ℝ := 1 / 16
    let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let a₁ : ℝ := 1 + 2 * β ^ 2 + 3 * β - (1 + β) * (1 / 2)
    let a₂ : ℝ := 2 * β ^ 2 + β + β * (1 / 2)
    let q := recurrenceRateQ a₁ a₂
    let δ := recurrenceDelta a₁ a₂
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    (0 < β ∧ β < 1) ∧
      (sigmaMin W = 1 / 2 ∧ sigmaMax W = 1 / 2) ∧
      (0 < a₂ ∧ a₁ + a₂ < 1) ∧
      ohbkConvergenceCond β (1 / 2) (1 / 2) ∧
      x₀ ≠ xStar ∧
      q ^ 1 * (1 + δ) < 1 ∧
      ∀ φ : ℕ → EuclideanSpace ℝ (Fin 2),
        q ^ 1 * (1 + δ) * ‖x₀ - xStar‖ ^ 2 <
          ‖ohbkNoiselessIter β x₀ xStar φ 1 - xStar‖ ^ 2 := by
  intro β W a₁ a₂ q δ x₀ xStar
  have hβ : 0 < β ∧ β < 1 := by
    dsimp only [β]
    norm_num
  have hsMin : sigmaMin W = 1 / 2 := by
    simpa [W] using (sigmaMin_smul_one (n := 2))
  have hsMax : sigmaMax W = 1 / 2 := by
    simpa [W] using (sigmaMax_smul_one (n := 2))
  have ha₁_eq : a₁ = 85 / 128 := by
    dsimp only [a₁, β]
    norm_num
  have ha₂_eq : a₂ = 13 / 128 := by
    dsimp only [a₂, β]
    norm_num
  have ha : 0 < a₂ ∧ a₁ + a₂ < 1 := by
    rw [ha₁_eq, ha₂_eq]
    norm_num
  have hcond : ohbkConvergenceCond β (1 / 2) (1 / 2) := by
    rw [ohbkConvergenceCond_iff]
    dsimp only [β]
    norm_num
  have hx0_ne : x₀ ≠ xStar := by
    intro h
    have hn := congrArg norm h
    simp [x₀, xStar] at hn
  have hq_mul : q ^ 1 * (1 + δ) = q + a₂ := by
    rw [pow_one]
    exact recurrenceRateQ_mul_one_add_delta ha.1.le
  have hsqrt : Real.sqrt (a₁ ^ 2 + 4 * a₂) < 2 - 2 * a₂ - a₁ := by
    rw [ha₁_eq, ha₂_eq, Real.sqrt_lt' (by norm_num)]
    norm_num
  have hq_lt : q ^ 1 * (1 + δ) < 1 := by
    rw [hq_mul]
    have hq_eq : q = (a₁ + Real.sqrt (a₁ ^ 2 + 4 * a₂)) / 2 := recurrenceRateQ_def a₁ a₂
    rw [hq_eq, ha₁_eq, ha₂_eq]
    rw [ha₁_eq, ha₂_eq] at hsqrt
    linarith
  refine ⟨hβ, ⟨hsMin, hsMax⟩, ha, hcond, hx0_ne, hq_lt, fun φ ↦ ?_⟩
  have hx0_sq : ‖x₀ - xStar‖ ^ 2 = 1 := by
    simp [x₀, xStar]
  rw [ohbkNoiselessIter_one, hx0_sq, mul_one]
  exact hq_lt

/-- **Erratum (Section 4, lines 187 & 192, omitted square on `‖x_{t-1} - x*‖`)**:
At `n = 2`, `β = 1 / 4 ∈ (0, 1)`, `x_t = 0`, `x* = 0`, and `x_{t-1} = 3 • e₀`, the displayed
inequality `β² ‖x_t - x_{t-1}‖² ≤ 2β² ‖x_t - x*‖² + 2β² ‖x_{t-1} - x*‖` (missing the square
exponent on `‖x_{t-1} - x*‖`) evaluates to `9 / 16 ≤ 6 / 16`, which is false. -/
theorem errata_line187_missing_square :
    let β : ℝ := 1 / 4
    let x_t : EuclideanSpace ℝ (Fin 2) := 0
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let xPrev : EuclideanSpace ℝ (Fin 2) := (3 : ℝ) • EuclideanSpace.single 0 1
    (0 < β ∧ β < 1) ∧
      ¬ (β ^ 2 * ‖x_t - xPrev‖ ^ 2 ≤
        2 * β ^ 2 * ‖x_t - xStar‖ ^ 2 + 2 * β ^ 2 * ‖xPrev - xStar‖) := by
  intro β x_t xStar xPrev
  refine ⟨by dsimp only [β]; norm_num, ?_⟩
  have h1 : ‖x_t - xPrev‖ = 3 := by
    simp [x_t, xPrev, norm_smul]
  have h2 : ‖x_t - xStar‖ = 0 := by
    simp [x_t, xStar]
  have h3 : ‖xPrev - xStar‖ = 3 := by
    simp [xPrev, xStar, norm_smul]
  rw [h1, h2, h3]
  dsimp only [β]
  norm_num

/-- **Erratum (Section 4, line 259, sign typo `+(1 + β) σ_min(W)` in `a₁ + a₂ < 1`)**:
Line 259 prints `a₁ + a₂ = 1 + 4β² + 4β + (1 + β)σ_min(W) + β σ_max(W) < 1` instead of
`-(1 + β)σ_min(W)`. For all `β > 0`, `σ_min ≥ 0`, and `σ_max ≥ 0`, the left-hand side is
strictly greater than `1`, so the printed inequality never holds. -/
theorem errata_line259_plus_sign {β sMin sMax : ℝ}
    (hβ : 0 < β) (hsMin : 0 ≤ sMin) (hsMax : 0 ≤ sMax) :
    ¬ (1 + 4 * β ^ 2 + 4 * β + (1 + β) * sMin + β * sMax < 1) := by
  push Not
  nlinarith

/-- **Erratum (Section 4, line 264, radical typo `√(a₁² + 4a₁)` instead of `√(a₁² + 4a₂)`)**:
At `β = 1 / 16 ∈ (0, 1)` and `σ_min = σ_max = 1 / 2` (`a₁ = 85 / 128`, `a₂ = 13 / 128`), the
standing hypotheses `0 < a₂` and `a₁ + a₂ < 1` hold, yet the printed formula
`(a₁ + √(a₁² + 4a₁)) / 2` is strictly greater than `1` and strictly distinct from
`q = (a₁ + √(a₁² + 4a₂)) / 2`. -/
theorem errata_line264_radical_typo :
    let β : ℝ := 1 / 16
    let sMin : ℝ := 1 / 2
    let sMax : ℝ := 1 / 2
    let a₁ : ℝ := 1 + 2 * β ^ 2 + 3 * β - (1 + β) * sMin
    let a₂ : ℝ := 2 * β ^ 2 + β + β * sMax
    (0 < β ∧ β < 1) ∧
      0 < a₂ ∧
      a₁ + a₂ < 1 ∧
      1 < (a₁ + Real.sqrt (a₁ ^ 2 + 4 * a₁)) / 2 ∧
      (a₁ + Real.sqrt (a₁ ^ 2 + 4 * a₁)) / 2 ≠ recurrenceRateQ a₁ a₂ := by
  intro β sMin sMax a₁ a₂
  have hβ : 0 < β ∧ β < 1 := by
    dsimp only [β]
    norm_num
  have ha₁_eq : a₁ = 85 / 128 := by
    dsimp only [a₁, sMin, β]
    norm_num
  have ha₂_eq : a₂ = 13 / 128 := by
    dsimp only [a₂, sMax, β]
    norm_num
  have ha₂ : 0 < a₂ := by
    rw [ha₂_eq]
    norm_num
  have hsum : a₁ + a₂ < 1 := by
    rw [ha₁_eq, ha₂_eq]
    norm_num
  have hlt1 : 1 < (a₁ + Real.sqrt (a₁ ^ 2 + 4 * a₁)) / 2 := by
    have hsq : (2 - a₁) ^ 2 < a₁ ^ 2 + 4 * a₁ := by
      rw [ha₁_eq]
      norm_num
    have hsqrt : 2 - a₁ < Real.sqrt (a₁ ^ 2 + 4 * a₁) := Real.lt_sqrt_of_sq_lt hsq
    rw [ha₁_eq] at hsqrt ⊢
    linarith
  have hq_lt : recurrenceRateQ a₁ a₂ < 1 := recurrenceRateQ_lt_one ha₂ hsum
  refine ⟨hβ, ha₂, hsum, hlt1, ?_⟩
  intro heq
  rw [heq] at hlt1
  linarith

end Papers.arxiv_2211_06391
