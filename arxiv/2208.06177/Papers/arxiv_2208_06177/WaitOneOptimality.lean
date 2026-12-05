module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Moltafet, Markus Leinonen, Marian
   Codreanu, Roy D. Yates, "Status Update Control and Analysis under Two-Way Delay",
   arXiv:2208.06177 (v1), https://arxiv.org/abs/2208.06177. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06177.ZeroWaitOne
public import Papers.arxiv_2208_06177.WaitOne

/-!
# Optimal Threshold Bound and Zero-Wait Dominance for the `Wait-1` Policy

This module formalizes the threshold optimization analysis for the single-packet waiting policy
(`Wait-1`) in Section V-C and Appendix F of `arXiv:2208.06177v1` under standard Lean axioms:

1. The quadratic auxiliary polynomial `waitOneQuad`, the exact rational difference identity between
   `zwOneAvgAoI` and `waitOneAvgAoI`, and the resulting sign characterization for comparing a
   waiting threshold `β` against the zero-wait baseline `β = 1`.
2. The closed-form upper bound `waitOneBetaMax` on any optimal waiting threshold `β*`, strict
   suboptimality of every threshold `β > waitOneBetaMax μ γ`, existence of a global minimizer over
   `{β : ℕ | 1 ≤ β}` inside the finite search interval `Finset.Icc 1 (waitOneBetaMax μ γ)`, the
   subadditive square-root upper bound on `waitOneBetaMax`, and its `O(1 / μ)` growth bound.
3. Exact comparison at `β = 2`, the repaired sufficient condition for positive waiting (`β ≥ 2`) to
   improve upon zero-wait, the universal impossibility threshold `(√3 - 1) / 2 < μ` above which
   every `β ≥ 2` strictly degrades average AoI regardless of `γ`, and a genuine-carrier
   counterexample at `(μ, γ) = (3 / 5, 1 / 2)` to the unguarded second disjunct in Corollary 2.

## Main declarations

* `Papers.«arxiv-2208.06177».waitOneQuad`, `zwOneAvgAoI_sub_waitOneAvgAoI`,
  `waitOneAvgAoI_le_zwOneAvgAoI_iff`: quadratic polynomial `q(β)` and exact difference identity
  relating `zwOneAvgAoI μ γ` and `waitOneAvgAoI μ γ β`.
* `Papers.«arxiv-2208.06177».waitOneBetaMaxReal`, `waitOneBetaMax`, `one_le_waitOneBetaMax`,
  `zwOneAvgAoI_lt_waitOneAvgAoI_of_waitOneBetaMax_lt`, `le_waitOneBetaMax_of_forall_le`,
  `exists_min_waitOneAvgAoI_Icc`: optimal threshold upper bound and finite-search reduction.
* `Papers.«arxiv-2208.06177».waitOneBetaMaxReal_le`, `waitOneBetaMax_le`,
  `waitOneBetaMax_le_div_mu`: subadditive square-root upper bound and `O(1 / μ)` scaling bound.
* `Papers.«arxiv-2208.06177».waitOneAvgAoI_two_le_zwOneAvgAoI_iff`,
  `waitOneAvgAoI_two_le_zwOneAvgAoI_of_repaired`,
  `exists_optimal_wait_threshold_ge_two_of_repaired`: repaired threshold-2 and optimal-waiting
  criteria.
* `Papers.«arxiv-2208.06177».zwOneAvgAoI_lt_waitOneAvgAoI_of_sqrt_three_sub_one_div_two_lt`,
  `waitOne_unguarded_second_disjunct_counterexample`: universal impossibility above
  `(√3 - 1) / 2` and counterexample to the unguarded second disjunct at `(μ, γ) = (3 / 5, 1 / 2)`.

## Source correspondence

* Section V-C, Lemma 5, `\label{lemma_beta_bound}`, `\label{betamax2}` (`main.tex:923-935`):
  `waitOneBetaMaxReal`, `waitOneBetaMax`, `one_le_waitOneBetaMax`,
  `zwOneAvgAoI_lt_waitOneAvgAoI_of_waitOneBetaMax_lt`,
  `le_waitOneBetaMax_of_waitOneAvgAoI_le_zwOneAvgAoI`, `le_waitOneBetaMax_of_forall_le`,
  `exists_min_waitOneAvgAoI_Icc`.
* Section V-C, Eq. (23), `\label{r_L_05}` (`main.tex:935-941`): `waitOneBetaMaxReal_le`,
  `waitOneBetaMax_le`, `waitOneBetaMax_le_div_mu`.
* Section V-C, Corollary 2, `\label{Z_W_1&1_Packet}` (`main.tex:943-948`):
  `waitOneAvgAoI_two_le_zwOneAvgAoI_iff`, `mu_le_neg_add_sqrt_div_two_iff`,
  `two_mul_sq_div_le_gamma_iff`, `waitOneAvgAoI_two_le_zwOneAvgAoI_of_repaired`,
  `exists_optimal_wait_threshold_ge_two_of_repaired`.
* Section V-C, `main.tex:949`:
  `zwOneAvgAoI_lt_waitOneAvgAoI_of_sqrt_three_sub_one_div_two_lt`,
  `eq_one_of_isMin_of_sqrt_three_sub_one_div_two_lt`.
* Appendix F, `\label{r_L_01}`, `\label{r_L_02}`, `\label{qbeta1}`, `\label{r_L_04}`
  (`main.tex:1492-1518`): `waitOneQuad`, `waitOneQuad_zero`, `zwOneAvgAoI_sub_waitOneAvgAoI`,
  `waitOneAvgAoI_le_zwOneAvgAoI_iff`, `waitOneBetaMaxReal_eq_div`,
  `isGreatest_waitOneQuad_le_zero`.

## Formalization notes

* In `arXiv:2208.06177v1`, Corollary 2 (`\label{Z_W_1&1_Packet}`, `main.tex:946`), solving the
  threshold-`2` inequality `2 * μ ^ 2 + 2 * γ * μ - γ ≤ 0` (`2 * μ ^ 2 ≤ γ * (1 - 2 * μ)`) for `γ`
  yields `γ ≥ 2 * μ ^ 2 / (1 - 2 * μ)` only when `1 - 2 * μ > 0` (`μ < 1 / 2`). When `μ > 1 / 2`,
  `1 - 2 * μ < 0` reverses the inequality upon division, making `2 * μ ^ 2 / (1 - 2 * μ)` negative
  while waiting strictly increases average AoI for every `β ≥ 2`. This is witnessed on valid
  nontrivial service rates at `(μ, γ) = (3 / 5, 1 / 2)` by
  `waitOne_unguarded_second_disjunct_counterexample`, and repaired with the guard `μ < 1 / 2` in
  `two_mul_sq_div_le_gamma_iff` and `waitOneAvgAoI_two_le_zwOneAvgAoI_of_repaired`.
-/

public section

namespace Papers.arxiv_2208_06177

open Finset Set

/-! ### Section 1: Quadratic Auxiliary Polynomial and Difference Identity -/

/-- At threshold `β = 1`, the stationary average AoI `waitOneAvgAoI μ γ 1` coincides with the
zero-wait average AoI `zwOneAvgAoI μ γ`. -/
theorem waitOneAvgAoI_one_eq_zwOneAvgAoI {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    waitOneAvgAoI μ γ 1 = zwOneAvgAoI μ γ := by
  rw [waitOneAvgAoI_one hμ hγ, zwOneAvgAoI_def]

/-- Quadratic polynomial `q(x) = x^2 (μ^2 + γ μ) + x (μ^2 + γ μ - 2 γ) - 2` governing the sign of
the difference `zwOneAvgAoI μ γ - waitOneAvgAoI μ γ β` for large thresholds `β`. -/
noncomputable def waitOneQuad (μ γ x : ℝ) : ℝ :=
  x ^ 2 * (μ ^ 2 + γ * μ) + x * (μ ^ 2 + γ * μ - 2 * γ) - 2

theorem waitOneQuad_def (μ γ x : ℝ) :
    waitOneQuad μ γ x = x ^ 2 * (μ ^ 2 + γ * μ) + x * (μ ^ 2 + γ * μ - 2 * γ) - 2 := by
  rfl

@[simp]
theorem waitOneQuad_zero (μ γ : ℝ) : waitOneQuad μ γ 0 = -2 := by
  simp [waitOneQuad_def]

/-- Factored evaluation `q(1) = 2 (μ - 1) (μ + γ + 1)` at `x = 1`. -/
theorem waitOneQuad_one (μ γ : ℝ) : waitOneQuad μ γ 1 = 2 * (μ - 1) * (μ + γ + 1) := by
  rw [waitOneQuad_def]
  ring

/-- For valid service rates `(μ, γ) ∈ (0, 1]^2`, `waitOneQuad μ γ 1 ≤ 0`. -/
theorem waitOneQuad_one_le_zero {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    waitOneQuad μ γ 1 ≤ 0 := by
  rw [waitOneQuad_one]
  have h1 : μ - 1 ≤ 0 := by linarith [hμ.le_one]
  have h2 : 0 < μ + γ + 1 := by linarith [hμ.pos, hγ.pos]
  nlinarith

/-- Exact rational identity for `zwOneAvgAoI μ γ - waitOneAvgAoI μ γ β` in terms of
`waitOneQuad μ γ β` and the nonnegative remainder `(1 - μ)^β * (2 * β * (μ + γ) + 2)`. -/
theorem zwOneAvgAoI_sub_waitOneAvgAoI {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    (β : ℕ) :
    zwOneAvgAoI μ γ - waitOneAvgAoI μ γ β =
      -(γ ^ 2 * (waitOneQuad μ γ β + (1 - μ) ^ β * (2 * (β : ℝ) * (μ + γ) + 2))) /
        (2 * γ * (μ + γ) * (γ * ((1 - μ) ^ β + (β : ℝ) * μ) + μ)) := by
  have hμ_pos : 0 < μ := hμ.pos
  have hγ_pos : 0 < γ := hγ.pos
  have hμ_sub : 0 ≤ 1 - μ := hμ.sub_nonneg
  have hμ0 : μ ≠ 0 := hμ.ne_zero
  have hγ0 : γ ≠ 0 := hγ.ne_zero
  have hsum : μ + γ ≠ 0 := (add_pos hμ_pos hγ_pos).ne'
  have hden : γ * ((1 - μ) ^ β + (β : ℝ) * μ) + μ ≠ 0 := (waitOneDenom_pos hμ hγ β).ne'
  have hden' : γ * μ * (β : ℝ) + γ * (1 - μ) ^ β + μ ≠ 0 := by positivity
  rw [zwOneAvgAoI_def, waitOneAvgAoI_def, waitOneQuad_def]
  field_simp
  ring

private theorem waitOneDiffDenom_pos {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    (β : ℕ) :
    0 < 2 * γ * (μ + γ) * (γ * ((1 - μ) ^ β + (β : ℝ) * μ) + μ) :=
  mul_pos (mul_pos (mul_pos zero_lt_two hγ.pos) (add_pos hμ.pos hγ.pos))
    (waitOneDenom_pos hμ hγ β)

/-- Necessary and sufficient algebraic condition for threshold `β` to achieve average AoI at most
that of the zero-wait policy. -/
theorem waitOneAvgAoI_le_zwOneAvgAoI_iff {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    (β : ℕ) :
    waitOneAvgAoI μ γ β ≤ zwOneAvgAoI μ γ ↔
      waitOneQuad μ γ β + (1 - μ) ^ β * (2 * (β : ℝ) * (μ + γ) + 2) ≤ 0 := by
  have hden : 0 < 2 * γ * (μ + γ) * (γ * ((1 - μ) ^ β + (β : ℝ) * μ) + μ) :=
    waitOneDiffDenom_pos hμ hγ β
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ.pos
  rw [← sub_nonneg, zwOneAvgAoI_sub_waitOneAvgAoI hμ hγ β, div_nonneg_iff]
  constructor
  · rintro (⟨hnum, _⟩ | ⟨_, hden_neg⟩)
    · nlinarith
    · linarith
  · intro hle
    exact Or.inl ⟨by nlinarith, hden.le⟩

/-- Necessary and sufficient algebraic condition for threshold `β` to strictly improve average AoI
over the zero-wait policy. -/
theorem waitOneAvgAoI_lt_zwOneAvgAoI_iff {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    (β : ℕ) :
    waitOneAvgAoI μ γ β < zwOneAvgAoI μ γ ↔
      waitOneQuad μ γ β + (1 - μ) ^ β * (2 * (β : ℝ) * (μ + γ) + 2) < 0 := by
  have hden : 0 < 2 * γ * (μ + γ) * (γ * ((1 - μ) ^ β + (β : ℝ) * μ) + μ) :=
    waitOneDiffDenom_pos hμ hγ β
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ.pos
  rw [← sub_pos, zwOneAvgAoI_sub_waitOneAvgAoI hμ hγ β, div_pos_iff]
  constructor
  · rintro (⟨hnum, _⟩ | ⟨_, hden_neg⟩)
    · nlinarith
    · linarith
  · intro hlt
    exact Or.inl ⟨by nlinarith, hden⟩

/-- Necessary and sufficient algebraic condition for threshold `β` to yield strictly larger average
AoI than the zero-wait policy. -/
theorem zwOneAvgAoI_lt_waitOneAvgAoI_iff {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    (β : ℕ) :
    zwOneAvgAoI μ γ < waitOneAvgAoI μ γ β ↔
      0 < waitOneQuad μ γ β + (1 - μ) ^ β * (2 * (β : ℝ) * (μ + γ) + 2) := by
  rw [← not_le, waitOneAvgAoI_le_zwOneAvgAoI_iff hμ hγ β, not_le]

/-! ### Section 2: Optimal Threshold Upper Bound and Finite-Search Reduction -/

/-- Positive root `r_+(μ, γ)` of the quadratic polynomial `waitOneQuad μ γ` before taking the
integer floor. -/
noncomputable def waitOneBetaMaxReal (μ γ : ℝ) : ℝ :=
  (2 * γ + Real.sqrt ((μ ^ 2 + γ * μ - 2 * γ) ^ 2 + 8 * (μ ^ 2 + γ * μ))) /
    (2 * (μ ^ 2 + γ * μ)) - 1 / 2

theorem waitOneBetaMaxReal_def (μ γ : ℝ) :
    waitOneBetaMaxReal μ γ =
      (2 * γ + Real.sqrt ((μ ^ 2 + γ * μ - 2 * γ) ^ 2 + 8 * (μ ^ 2 + γ * μ))) /
        (2 * (μ ^ 2 + γ * μ)) - 1 / 2 := by
  rfl

/-- Equivalent single-fraction form of `waitOneBetaMaxReal μ γ` with `a = μ^2 + γ μ`. -/
theorem waitOneBetaMaxReal_eq_div {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    waitOneBetaMaxReal μ γ =
      (2 * γ - (μ ^ 2 + γ * μ) +
          Real.sqrt ((μ ^ 2 + γ * μ - 2 * γ) ^ 2 + 8 * (μ ^ 2 + γ * μ))) /
        (2 * (μ ^ 2 + γ * μ)) := by
  have hμ_pos : 0 < μ := hμ.pos
  have hγ_pos : 0 < γ := hγ.pos
  have ha : μ ^ 2 + γ * μ ≠ 0 := by positivity
  have ha' : γ * μ + μ ^ 2 ≠ 0 := by positivity
  rw [waitOneBetaMaxReal_def]
  field_simp
  ring

/-- Integer upper bound `β^max = ⌊waitOneBetaMaxReal μ γ⌋₊` on the optimal waiting threshold. -/
noncomputable def waitOneBetaMax (μ γ : ℝ) : ℕ :=
  Nat.floor (waitOneBetaMaxReal μ γ)

theorem waitOneBetaMax_def (μ γ : ℝ) :
    waitOneBetaMax μ γ = Nat.floor (waitOneBetaMaxReal μ γ) := by
  rfl

private theorem waitOneQuad_factor {μ γ x : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    waitOneQuad μ γ x =
      (μ ^ 2 + γ * μ) * (x - waitOneBetaMaxReal μ γ) *
        (x - (2 * γ - (μ ^ 2 + γ * μ) -
          Real.sqrt ((μ ^ 2 + γ * μ - 2 * γ) ^ 2 + 8 * (μ ^ 2 + γ * μ))) /
            (2 * (μ ^ 2 + γ * μ))) := by
  have hμ_pos : 0 < μ := hμ.pos
  have hγ_pos : 0 < γ := hγ.pos
  set a : ℝ := μ ^ 2 + γ * μ
  have ha_pos : 0 < a := by positivity
  have ha_ne : a ≠ 0 := ha_pos.ne'
  set d : ℝ := (a - 2 * γ) ^ 2 + 8 * a
  have hd_nonneg : 0 ≤ d := by positivity
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_nonneg
  rw [waitOneBetaMaxReal_eq_div hμ hγ, waitOneQuad_def]
  change x ^ 2 * a + x * (a - 2 * γ) - 2 =
    a * (x - (2 * γ - a + Real.sqrt d) / (2 * a)) *
      (x - (2 * γ - a - Real.sqrt d) / (2 * a))
  field_simp [ha_ne]
  ring_nf
  rw [hsq]
  ring

private theorem waitOneQuad_neg_root_neg {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    (2 * γ - (μ ^ 2 + γ * μ) -
        Real.sqrt ((μ ^ 2 + γ * μ - 2 * γ) ^ 2 + 8 * (μ ^ 2 + γ * μ))) /
      (2 * (μ ^ 2 + γ * μ)) < 0 := by
  have hμ_pos : 0 < μ := hμ.pos
  have hγ_pos : 0 < γ := hγ.pos
  set a : ℝ := μ ^ 2 + γ * μ
  have ha_pos : 0 < a := by positivity
  have hlt_sq : (2 * γ - a) ^ 2 < (a - 2 * γ) ^ 2 + 8 * a := by
    have : (2 * γ - a) ^ 2 = (a - 2 * γ) ^ 2 := by ring
    linarith
  have hlt_sqrt : 2 * γ - a < Real.sqrt ((a - 2 * γ) ^ 2 + 8 * a) := by
    rcases le_or_gt (2 * γ - a) 0 with hle | hgt
    · exact hle.trans_lt (Real.sqrt_pos.mpr (by positivity))
    · exact (Real.lt_sqrt hgt.le).mpr hlt_sq
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- On `[0, ∞)`, `waitOneQuad μ γ x ≤ 0` holds if and only if `x ≤ waitOneBetaMaxReal μ γ`. -/
theorem waitOneQuad_le_zero_iff_of_nonneg {μ γ x : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) (hx : 0 ≤ x) :
    waitOneQuad μ γ x ≤ 0 ↔ x ≤ waitOneBetaMaxReal μ γ := by
  have hμ_pos : 0 < μ := hμ.pos
  have hγ_pos : 0 < γ := hγ.pos
  have ha_pos : 0 < μ ^ 2 + γ * μ := by positivity
  have hneg := waitOneQuad_neg_root_neg hμ hγ
  have hfac_pos :
      0 < x - (2 * γ - (μ ^ 2 + γ * μ) -
          Real.sqrt ((μ ^ 2 + γ * μ - 2 * γ) ^ 2 + 8 * (μ ^ 2 + γ * μ))) /
        (2 * (μ ^ 2 + γ * μ)) := by linarith
  rw [waitOneQuad_factor hμ hγ]
  constructor
  · intro hle
    by_contra! hgt
    have : 0 < (μ ^ 2 + γ * μ) * (x - waitOneBetaMaxReal μ γ) * _ :=
      mul_pos (mul_pos ha_pos (sub_pos.mpr hgt)) hfac_pos
    linarith
  · intro hle
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ha_pos.le (sub_nonpos.mpr hle)) hfac_pos.le

/-- On `[0, ∞)`, `waitOneQuad μ γ x > 0` holds if and only if `waitOneBetaMaxReal μ γ < x`. -/
theorem waitOneQuad_pos_iff_of_nonneg {μ γ x : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    (hx : 0 ≤ x) :
    0 < waitOneQuad μ γ x ↔ waitOneBetaMaxReal μ γ < x := by
  rw [← not_le, waitOneQuad_le_zero_iff_of_nonneg hμ hγ hx, not_le]

/-- Totalization guard: for all valid service rates `(μ, γ) ∈ (0, 1]^2`,
`1 ≤ waitOneBetaMaxReal μ γ` (attaining `1` at `μ = 1`). -/
theorem one_le_waitOneBetaMaxReal {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    1 ≤ waitOneBetaMaxReal μ γ :=
  (waitOneQuad_le_zero_iff_of_nonneg hμ hγ zero_le_one).mp (waitOneQuad_one_le_zero hμ hγ)

/-- Exact boundary evaluation `waitOneBetaMaxReal 1 γ = 1` for `γ ∈ (0, 1]`. -/
theorem waitOneBetaMaxReal_one_left {γ : ℝ} (hγ : IsServiceRate γ) :
    waitOneBetaMaxReal 1 γ = 1 := by
  have h1 : IsServiceRate 1 := isServiceRate_iff.mpr ⟨zero_lt_one, le_rfl⟩
  apply le_antisymm
  · have hpos : 0 < 1 + γ := by linarith [hγ.pos]
    have hrad : (1 ^ 2 + γ * 1 - 2 * γ) ^ 2 + 8 * (1 ^ 2 + γ * 1) = (γ + 3) ^ 2 := by ring
    have hsqrt : Real.sqrt ((1 ^ 2 + γ * 1 - 2 * γ) ^ 2 + 8 * (1 ^ 2 + γ * 1)) = γ + 3 := by
      rw [hrad, Real.sqrt_sq (by linarith [hγ.pos])]
    rw [waitOneBetaMaxReal_eq_div h1 hγ, hsqrt]
    have hne : 2 * (1 ^ 2 + γ * 1) ≠ 0 := by linarith
    field_simp [hne]
    linarith
  · exact one_le_waitOneBetaMaxReal h1 hγ

/-- For all valid service rates `(μ, γ) ∈ (0, 1]^2`, `1 ≤ waitOneBetaMax μ γ`. -/
theorem one_le_waitOneBetaMax {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    1 ≤ waitOneBetaMax μ γ := by
  rw [waitOneBetaMax_def]
  exact Nat.le_floor (by exact_mod_cast one_le_waitOneBetaMaxReal hμ hγ)

/-- Exact boundary evaluation `waitOneBetaMax 1 γ = 1` for `γ ∈ (0, 1]`. -/
theorem waitOneBetaMax_one_left {γ : ℝ} (hγ : IsServiceRate γ) :
    waitOneBetaMax 1 γ = 1 := by
  rw [waitOneBetaMax_def, waitOneBetaMaxReal_one_left hγ, Nat.floor_one]

/-- Integer characterization `waitOneQuad μ γ β ≤ 0 ↔ β ≤ waitOneBetaMax μ γ`. -/
theorem waitOneQuad_natCast_le_zero_iff {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    (β : ℕ) :
    waitOneQuad μ γ β ≤ 0 ↔ β ≤ waitOneBetaMax μ γ := by
  have hr_nonneg : 0 ≤ waitOneBetaMaxReal μ γ :=
    zero_le_one.trans (one_le_waitOneBetaMaxReal hμ hγ)
  rw [waitOneQuad_le_zero_iff_of_nonneg hμ hγ (Nat.cast_nonneg β), waitOneBetaMax_def,
    Nat.le_floor_iff hr_nonneg]

/-- Integer characterization `0 < waitOneQuad μ γ β ↔ waitOneBetaMax μ γ < β`. -/
theorem waitOneQuad_natCast_pos_iff {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    (β : ℕ) :
    0 < waitOneQuad μ γ β ↔ waitOneBetaMax μ γ < β := by
  rw [← not_le, waitOneQuad_natCast_le_zero_iff hμ hγ β, not_le]

/-- `waitOneBetaMax μ γ` is the greatest natural number `β` satisfying `waitOneQuad μ γ β ≤ 0`. -/
theorem isGreatest_waitOneQuad_le_zero {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    IsGreatest {β : ℕ | waitOneQuad μ γ β ≤ 0} (waitOneBetaMax μ γ) :=
  ⟨(waitOneQuad_natCast_le_zero_iff hμ hγ _).mpr le_rfl,
    fun β hβ ↦ (waitOneQuad_natCast_le_zero_iff hμ hγ β).mp hβ⟩

/-- Every threshold `β > waitOneBetaMax μ γ` yields strictly larger average AoI than the zero-wait
policy (`β = 1`). -/
theorem zwOneAvgAoI_lt_waitOneAvgAoI_of_waitOneBetaMax_lt {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) {β : ℕ} (hβ : waitOneBetaMax μ γ < β) :
    zwOneAvgAoI μ γ < waitOneAvgAoI μ γ β := by
  rw [zwOneAvgAoI_lt_waitOneAvgAoI_iff hμ hγ β]
  have hq : 0 < waitOneQuad μ γ β := (waitOneQuad_natCast_pos_iff hμ hγ β).mpr hβ
  have hrem : 0 ≤ (1 - μ) ^ β * (2 * (β : ℝ) * (μ + γ) + 2) :=
    mul_nonneg (pow_nonneg hμ.sub_nonneg β)
      (by have := hμ.pos; have := hγ.pos; positivity)
  linarith

/-- Any threshold `β` whose average AoI does not exceed `zwOneAvgAoI μ γ` satisfies
`β ≤ waitOneBetaMax μ γ`. -/
theorem le_waitOneBetaMax_of_waitOneAvgAoI_le_zwOneAvgAoI {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) {β : ℕ} (h : waitOneAvgAoI μ γ β ≤ zwOneAvgAoI μ γ) :
    β ≤ waitOneBetaMax μ γ := by
  by_contra! hgt
  exact not_lt_of_ge h (zwOneAvgAoI_lt_waitOneAvgAoI_of_waitOneBetaMax_lt hμ hγ hgt)

/-- Upper bound on any optimal threshold `βstar`: if `waitOneAvgAoI μ γ βstar` is minimal among all
`β ≥ 1`, then `βstar ≤ waitOneBetaMax μ γ`. -/
theorem le_waitOneBetaMax_of_forall_le {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    {βstar : ℕ} (hmin : ∀ β : ℕ, 1 ≤ β → waitOneAvgAoI μ γ βstar ≤ waitOneAvgAoI μ γ β) :
    βstar ≤ waitOneBetaMax μ γ := by
  apply le_waitOneBetaMax_of_waitOneAvgAoI_le_zwOneAvgAoI hμ hγ
  rw [← waitOneAvgAoI_one_eq_zwOneAvgAoI hμ hγ]
  exact hmin 1 le_rfl

/-- Any threshold `βstar ≥ 1` minimizing `waitOneAvgAoI μ γ` over `{β | 1 ≤ β}` belongs to the
finite search interval `Finset.Icc 1 (waitOneBetaMax μ γ)`. -/
theorem mem_Icc_waitOneBetaMax_of_isMin {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    {βstar : ℕ} (hβ1 : 1 ≤ βstar)
    (hmin : ∀ β : ℕ, 1 ≤ β → waitOneAvgAoI μ γ βstar ≤ waitOneAvgAoI μ γ β) :
    βstar ∈ Finset.Icc 1 (waitOneBetaMax μ γ) :=
  Finset.mem_Icc.mpr ⟨hβ1, le_waitOneBetaMax_of_forall_le hμ hγ hmin⟩

/-- Existence of an optimal threshold `βstar ∈ Finset.Icc 1 (waitOneBetaMax μ γ)` minimizing
`waitOneAvgAoI μ γ` globally over all `β ≥ 1`. -/
theorem exists_min_waitOneAvgAoI_Icc {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    ∃ βstar ∈ Finset.Icc 1 (waitOneBetaMax μ γ),
      ∀ β : ℕ, 1 ≤ β → waitOneAvgAoI μ γ βstar ≤ waitOneAvgAoI μ γ β := by
  have hne : (Finset.Icc 1 (waitOneBetaMax μ γ)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, one_le_waitOneBetaMax hμ hγ⟩⟩
  obtain ⟨βstar, hmem, hmin_fin⟩ := Finset.exists_min_image _ (waitOneAvgAoI μ γ) hne
  refine ⟨βstar, hmem, fun β hβ ↦ ?_⟩
  rcases le_or_gt β (waitOneBetaMax μ γ) with hle | hgt
  · exact hmin_fin β (Finset.mem_Icc.mpr ⟨hβ, hle⟩)
  · have h1 : waitOneAvgAoI μ γ βstar ≤ zwOneAvgAoI μ γ := by
      rw [← waitOneAvgAoI_one_eq_zwOneAvgAoI hμ hγ]
      exact hmin_fin 1 (Finset.mem_Icc.mpr ⟨le_rfl, one_le_waitOneBetaMax hμ hγ⟩)
    exact h1.trans (zwOneAvgAoI_lt_waitOneAvgAoI_of_waitOneBetaMax_lt hμ hγ hgt).le

private theorem sqrt_add_le_sqrt_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have hnonneg : 0 ≤ Real.sqrt x + Real.sqrt y := by positivity
  rw [← Real.sqrt_sq hnonneg]
  apply Real.sqrt_le_sqrt
  have hmul : 0 ≤ 2 * (Real.sqrt x * Real.sqrt y) := by positivity
  calc
    x + y = Real.sqrt x ^ 2 + Real.sqrt y ^ 2 := by rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
    _ ≤ Real.sqrt x ^ 2 + Real.sqrt y ^ 2 + 2 * (Real.sqrt x * Real.sqrt y) := by linarith
    _ = (Real.sqrt x + Real.sqrt y) ^ 2 := by ring

/-- Subadditive square-root upper bound on `waitOneBetaMaxReal μ γ`. -/
theorem waitOneBetaMaxReal_le {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    waitOneBetaMaxReal μ γ ≤
      max (2 * γ / (μ ^ 2 + γ * μ) - 1) 0 + Real.sqrt (2 / (μ ^ 2 + γ * μ)) := by
  have hμ_pos : 0 < μ := hμ.pos
  have hγ_pos : 0 < γ := hγ.pos
  set a : ℝ := μ ^ 2 + γ * μ
  have ha_pos : 0 < a := by positivity
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hsub := sqrt_add_le_sqrt_add_sqrt (sq_nonneg (a - 2 * γ)) (show 0 ≤ 8 * a by positivity)
  have hsq1 : Real.sqrt ((a - 2 * γ) ^ 2) = |2 * γ - a| := by
    have : (a - 2 * γ) ^ 2 = (2 * γ - a) ^ 2 := by ring
    rw [this, Real.sqrt_sq_eq_abs]
  have hmax : (2 * γ - a + |2 * γ - a|) / (2 * a) = max (2 * γ / a - 1) 0 := by
    rcases le_or_gt (2 * γ - a) 0 with hle | hgt
    · have hdiv : 2 * γ / a - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one ha_pos]
        linarith
      rw [abs_of_nonpos hle, max_eq_right hdiv]
      ring
    · have hdiv : 0 ≤ 2 * γ / a - 1 := by
        rw [sub_nonneg, one_le_div ha_pos]
        linarith
      rw [abs_of_pos hgt, max_eq_left hdiv]
      field_simp [ha_ne]
      ring
  have hrad : Real.sqrt (8 * a) / (2 * a) = Real.sqrt (2 / a) := by
    have h2a_pos : 0 < 2 * a := by positivity
    rw [← Real.sqrt_sq h2a_pos.le, ← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [ha_ne]
    ring
  rw [waitOneBetaMaxReal_eq_div hμ hγ]
  change (2 * γ - a + Real.sqrt ((a - 2 * γ) ^ 2 + 8 * a)) / (2 * a) ≤
    max (2 * γ / a - 1) 0 + Real.sqrt (2 / a)
  calc
    (2 * γ - a + Real.sqrt ((a - 2 * γ) ^ 2 + 8 * a)) / (2 * a)
      ≤ (2 * γ - a + (|2 * γ - a| + Real.sqrt (8 * a))) / (2 * a) := by
        rw [← hsq1]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (2 * γ - a + |2 * γ - a|) / (2 * a) + Real.sqrt (8 * a) / (2 * a) := by ring
    _ = max (2 * γ / a - 1) 0 + Real.sqrt (2 / a) := by rw [hmax, hrad]

/-- Closed-form floor upper bound on `waitOneBetaMax μ γ` obtained via `√(x + y) ≤ √x + √y`. -/
theorem waitOneBetaMax_le {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    waitOneBetaMax μ γ ≤
      Nat.floor (max (2 * γ / (μ ^ 2 + γ * μ) - 1) 0 + Real.sqrt (2 / (μ ^ 2 + γ * μ))) := by
  rw [waitOneBetaMax_def]
  exact Nat.floor_mono (waitOneBetaMaxReal_le hμ hγ)

/-- Explicit `O(1 / μ)` scaling bound `(waitOneBetaMax μ γ : ℝ) ≤ (2 + √(2 / γ)) / μ` for fixed
`γ ∈ (0, 1]` and all `μ ∈ (0, 1]`. -/
theorem waitOneBetaMax_le_div_mu {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    (waitOneBetaMax μ γ : ℝ) ≤ (2 + Real.sqrt (2 / γ)) / μ := by
  have hμ_pos : 0 < μ := hμ.pos
  have hγ_pos : 0 < γ := hγ.pos
  have ha_ge : γ * μ ≤ μ ^ 2 + γ * μ := by nlinarith [sq_nonneg μ]
  have hγμ_pos : 0 < γ * μ := mul_pos hγ_pos hμ_pos
  have h1 : max (2 * γ / (μ ^ 2 + γ * μ) - 1) 0 ≤ 2 / μ := by
    apply max_le
    · have hdiv : 2 * γ / (μ ^ 2 + γ * μ) ≤ 2 * γ / (γ * μ) :=
        div_le_div_of_nonneg_left (by positivity) hγμ_pos ha_ge
      have hsimp : 2 * γ / (γ * μ) = 2 / μ := by field_simp [hγ.ne_zero, hμ.ne_zero]
      linarith
    · positivity
  have h2 : Real.sqrt (2 / (μ ^ 2 + γ * μ)) ≤ Real.sqrt (2 / γ) / μ := by
    have hμ2_le : γ * μ ^ 2 ≤ μ ^ 2 + γ * μ := by
      have : μ ^ 2 ≤ μ := by nlinarith [hμ.le_one, hμ_pos]
      nlinarith
    have hdiv : 2 / (μ ^ 2 + γ * μ) ≤ (2 / γ) / μ ^ 2 := by
      rw [div_div]
      exact div_le_div_of_nonneg_left zero_le_two (mul_pos hγ_pos (sq_pos_of_pos hμ_pos)) hμ2_le
    calc
      Real.sqrt (2 / (μ ^ 2 + γ * μ)) ≤ Real.sqrt ((2 / γ) / μ ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = Real.sqrt (2 / γ) / μ := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq hμ_pos.le]
  have hfl : (waitOneBetaMax μ γ : ℝ) ≤ waitOneBetaMaxReal μ γ := by
    rw [waitOneBetaMax_def]
    exact Nat.floor_le (zero_le_one.trans (one_le_waitOneBetaMaxReal hμ hγ))
  calc
    (waitOneBetaMax μ γ : ℝ) ≤ waitOneBetaMaxReal μ γ := hfl
    _ ≤ max (2 * γ / (μ ^ 2 + γ * μ) - 1) 0 + Real.sqrt (2 / (μ ^ 2 + γ * μ)) :=
      waitOneBetaMaxReal_le hμ hγ
    _ ≤ 2 / μ + Real.sqrt (2 / γ) / μ := add_le_add h1 h2
    _ = (2 + Real.sqrt (2 / γ)) / μ := by ring

/-! ### Section 3: Repaired Waiting Criterion, Impossibility Threshold & Counterexample -/

private theorem waitOneTwoPoly_eq (μ γ : ℝ) :
    waitOneQuad μ γ (2 : ℕ) + (1 - μ) ^ 2 * (2 * (2 : ℕ) * (μ + γ) + 2) =
      2 * μ * (2 * μ ^ 2 + 2 * γ * μ - γ) := by
  rw [waitOneQuad_def]
  push_cast
  ring

/-- Exact threshold-`2` comparison `waitOneAvgAoI μ γ 2 ≤ zwOneAvgAoI μ γ` iff
`2 * μ^2 + 2 * γ * μ - γ ≤ 0`. -/
theorem waitOneAvgAoI_two_le_zwOneAvgAoI_iff {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) :
    waitOneAvgAoI μ γ 2 ≤ zwOneAvgAoI μ γ ↔ 2 * μ ^ 2 + 2 * γ * μ - γ ≤ 0 := by
  rw [waitOneAvgAoI_le_zwOneAvgAoI_iff hμ hγ 2, waitOneTwoPoly_eq]
  have h2μ : 0 < 2 * μ := by linarith [hμ.pos]
  constructor
  · intro h
    nlinarith
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos h2μ.le h

/-- Strict threshold-`2` comparison `waitOneAvgAoI μ γ 2 < zwOneAvgAoI μ γ` iff
`2 * μ^2 + 2 * γ * μ - γ < 0`. -/
theorem waitOneAvgAoI_two_lt_zwOneAvgAoI_iff {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) :
    waitOneAvgAoI μ γ 2 < zwOneAvgAoI μ γ ↔ 2 * μ ^ 2 + 2 * γ * μ - γ < 0 := by
  rw [waitOneAvgAoI_lt_zwOneAvgAoI_iff hμ hγ 2, waitOneTwoPoly_eq]
  have h2μ : 0 < 2 * μ := by linarith [hμ.pos]
  constructor
  · intro h
    nlinarith
  · intro h
    exact mul_neg_of_pos_of_neg h2μ h

/-- Strict degradation at `β = 2`: `zwOneAvgAoI μ γ < waitOneAvgAoI μ γ 2` iff
`0 < 2 * μ^2 + 2 * γ * μ - γ`. -/
theorem zwOneAvgAoI_lt_waitOneAvgAoI_two_iff {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) :
    zwOneAvgAoI μ γ < waitOneAvgAoI μ γ 2 ↔ 0 < 2 * μ ^ 2 + 2 * γ * μ - γ := by
  rw [← not_le, waitOneAvgAoI_two_le_zwOneAvgAoI_iff hμ hγ, not_le]

/-- Equivalence of the first waiting condition `μ ≤ (-γ + √(γ^2 + 2γ)) / 2` with
`2 * μ^2 + 2 * γ * μ - γ ≤ 0`. -/
theorem mu_le_neg_add_sqrt_div_two_iff {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    μ ≤ (-γ + Real.sqrt (γ ^ 2 + 2 * γ)) / 2 ↔ 2 * μ ^ 2 + 2 * γ * μ - γ ≤ 0 := by
  have hγ_pos : 0 < γ := hγ.pos
  have hpos_lhs : 0 < 2 * μ + γ := by linarith [hμ.pos, hγ_pos]
  have hpos_rad : 0 ≤ γ ^ 2 + 2 * γ := by positivity
  constructor
  · intro hle
    have h1 : 2 * μ + γ ≤ Real.sqrt (γ ^ 2 + 2 * γ) := by linarith
    have hsq : (2 * μ + γ) ^ 2 ≤ Real.sqrt (γ ^ 2 + 2 * γ) ^ 2 :=
      pow_le_pow_left₀ hpos_lhs.le h1 2
    rw [Real.sq_sqrt hpos_rad] at hsq
    nlinarith
  · intro hle
    have hsq : (2 * μ + γ) ^ 2 ≤ γ ^ 2 + 2 * γ := by nlinarith
    have h1 : 2 * μ + γ ≤ Real.sqrt (γ ^ 2 + 2 * γ) := (Real.le_sqrt hpos_lhs.le hpos_rad).mpr hsq
    linarith

/-- Strict version of the first waiting condition: `μ < (-γ + √(γ^2 + 2γ)) / 2` iff
`2 * μ^2 + 2 * γ * μ - γ < 0`. -/
theorem mu_lt_neg_add_sqrt_div_two_iff {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) :
    μ < (-γ + Real.sqrt (γ ^ 2 + 2 * γ)) / 2 ↔ 2 * μ ^ 2 + 2 * γ * μ - γ < 0 := by
  have hγ_pos : 0 < γ := hγ.pos
  have hpos_lhs : 0 < 2 * μ + γ := by linarith [hμ.pos, hγ_pos]
  have hpos_rad : 0 ≤ γ ^ 2 + 2 * γ := by positivity
  constructor
  · intro hlt
    have h1 : 2 * μ + γ < Real.sqrt (γ ^ 2 + 2 * γ) := by linarith
    have hsq : (2 * μ + γ) ^ 2 < Real.sqrt (γ ^ 2 + 2 * γ) ^ 2 :=
      pow_lt_pow_left₀ h1 hpos_lhs.le (by norm_num)
    rw [Real.sq_sqrt hpos_rad] at hsq
    nlinarith
  · intro hlt
    have hsq : (2 * μ + γ) ^ 2 < γ ^ 2 + 2 * γ := by nlinarith
    have h1 : 2 * μ + γ < Real.sqrt (γ ^ 2 + 2 * γ) := (Real.lt_sqrt hpos_lhs.le).mpr hsq
    linarith

/-- Repaired equivalence of the second waiting condition: under `μ < 1 / 2`,
`2 * μ^2 / (1 - 2 * μ) ≤ γ` holds iff `2 * μ^2 + 2 * γ * μ - γ ≤ 0`. -/
theorem two_mul_sq_div_le_gamma_iff {μ γ : ℝ} (hμ_lt : μ < 1 / 2) :
    2 * μ ^ 2 / (1 - 2 * μ) ≤ γ ↔ 2 * μ ^ 2 + 2 * γ * μ - γ ≤ 0 := by
  have hden : 0 < 1 - 2 * μ := by linarith
  rw [div_le_iff₀ hden]
  constructor <;> intro h <;> nlinarith

/-- Strict version of the repaired second waiting condition: under `μ < 1 / 2`,
`2 * μ^2 / (1 - 2 * μ) < γ` holds iff `2 * μ^2 + 2 * γ * μ - γ < 0`. -/
theorem two_mul_sq_div_lt_gamma_iff {μ γ : ℝ} (hμ_lt : μ < 1 / 2) :
    2 * μ ^ 2 / (1 - 2 * μ) < γ ↔ 2 * μ ^ 2 + 2 * γ * μ - γ < 0 := by
  have hden : 0 < 1 - 2 * μ := by linarith
  rw [div_lt_iff₀ hden]
  constructor <;> intro h <;> nlinarith

/-- Repaired sufficient condition for threshold `β = 2` to achieve average AoI at most that of the
zero-wait policy (`\ZWone`). -/
theorem waitOneAvgAoI_two_le_zwOneAvgAoI_of_repaired {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ)
    (hcond : μ ≤ (-γ + Real.sqrt (γ ^ 2 + 2 * γ)) / 2 ∨
      (μ < 1 / 2 ∧ γ ≥ 2 * μ ^ 2 / (1 - 2 * μ))) :
    waitOneAvgAoI μ γ 2 ≤ zwOneAvgAoI μ γ := by
  rw [waitOneAvgAoI_two_le_zwOneAvgAoI_iff hμ hγ]
  rcases hcond with h1 | ⟨hμ_lt, h2⟩
  · exact (mu_le_neg_add_sqrt_div_two_iff hμ hγ).mp h1
  · exact (two_mul_sq_div_le_gamma_iff hμ_lt).mp h2

/-- Repaired optimal-waiting criterion: if `μ ≤ (-γ + √(γ^2 + 2γ)) / 2` or
`μ < 1 / 2 ∧ γ ≥ 2 * μ^2 / (1 - 2 * μ)`, then there exists a globally optimal threshold
`βstar ∈ Finset.Icc 2 (waitOneBetaMax μ γ)` (`2 ≤ βstar`) minimizing `waitOneAvgAoI μ γ` over all
`β ≥ 1`. -/
theorem exists_optimal_wait_threshold_ge_two_of_repaired {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ)
    (hcond : μ ≤ (-γ + Real.sqrt (γ ^ 2 + 2 * γ)) / 2 ∨
      (μ < 1 / 2 ∧ γ ≥ 2 * μ ^ 2 / (1 - 2 * μ))) :
    ∃ βstar ∈ Finset.Icc 2 (waitOneBetaMax μ γ),
      ∀ β : ℕ, 1 ≤ β → waitOneAvgAoI μ γ βstar ≤ waitOneAvgAoI μ γ β := by
  have h2_le : waitOneAvgAoI μ γ 2 ≤ zwOneAvgAoI μ γ :=
    waitOneAvgAoI_two_le_zwOneAvgAoI_of_repaired hμ hγ hcond
  have h2_bmax : 2 ≤ waitOneBetaMax μ γ :=
    le_waitOneBetaMax_of_waitOneAvgAoI_le_zwOneAvgAoI hμ hγ h2_le
  obtain ⟨β₀, hmem₀, hmin₀⟩ := exists_min_waitOneAvgAoI_Icc hμ hγ
  have hβ₀_bound : β₀ ≤ waitOneBetaMax μ γ := (Finset.mem_Icc.mp hmem₀).2
  rcases le_or_gt 2 β₀ with h2_β₀ | hlt2
  · exact ⟨β₀, Finset.mem_Icc.mpr ⟨h2_β₀, hβ₀_bound⟩, hmin₀⟩
  · have hβ₀_eq : β₀ = 1 := by
      have := (Finset.mem_Icc.mp hmem₀).1
      omega
    subst hβ₀_eq
    refine ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, h2_bmax⟩, fun β hβ ↦ ?_⟩
    exact (h2_le.trans_eq (waitOneAvgAoI_one_eq_zwOneAvgAoI hμ hγ).symm).trans (hmin₀ β hβ)

/-- Strict repaired waiting criterion: if `μ < (-γ + √(γ^2 + 2γ)) / 2` or
`μ < 1 / 2 ∧ 2 * μ^2 / (1 - 2 * μ) < γ`, then `waitOneAvgAoI μ γ 2 < zwOneAvgAoI μ γ` and every
minimizer `βstar ≥ 1` of `waitOneAvgAoI μ γ` satisfies `2 ≤ βstar`. -/
theorem waitOneAvgAoI_two_lt_zwOneAvgAoI_of_repaired_strict {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ)
    (hcond : μ < (-γ + Real.sqrt (γ ^ 2 + 2 * γ)) / 2 ∨
      (μ < 1 / 2 ∧ 2 * μ ^ 2 / (1 - 2 * μ) < γ)) :
    waitOneAvgAoI μ γ 2 < zwOneAvgAoI μ γ ∧
      ∀ βstar : ℕ, 1 ≤ βstar →
        (∀ β : ℕ, 1 ≤ β → waitOneAvgAoI μ γ βstar ≤ waitOneAvgAoI μ γ β) → 2 ≤ βstar := by
  have hpoly : 2 * μ ^ 2 + 2 * γ * μ - γ < 0 := by
    rcases hcond with h1 | ⟨hμ_lt, h2⟩
    · exact (mu_lt_neg_add_sqrt_div_two_iff hμ hγ).mp h1
    · exact (two_mul_sq_div_lt_gamma_iff hμ_lt).mp h2
  have hlt : waitOneAvgAoI μ γ 2 < zwOneAvgAoI μ γ :=
    (waitOneAvgAoI_two_lt_zwOneAvgAoI_iff hμ hγ).mpr hpoly
  refine ⟨hlt, fun βstar hβ1 hmin ↦ ?_⟩
  by_contra! hlt2
  have h_eq : βstar = 1 := by omega
  subst h_eq
  have hle : zwOneAvgAoI μ γ ≤ waitOneAvgAoI μ γ 2 := by
    rw [← waitOneAvgAoI_one_eq_zwOneAvgAoI hμ hγ]
    exact hmin 2 (by norm_num)
  linarith

/-- Concrete non-vacuity witness at `(μ, γ) = (1 / 4, 1 / 2)` demonstrating joint satisfiability
of `IsNontrivialRatePair`, the repaired second waiting disjunct
`μ < 1 / 2 ∧ 2 * μ^2 / (1 - 2 * μ) < γ`, and strict AoI reduction
`waitOneAvgAoI (1 / 4) (1 / 2) 2 < zwOneAvgAoI (1 / 4) (1 / 2)`. -/
theorem waitOne_repaired_second_disjunct_witness :
    IsNontrivialRatePair (1 / 4) (1 / 2) ∧
      (1 / 4 : ℝ) < 1 / 2 ∧
      2 * (1 / 4 : ℝ) ^ 2 / (1 - 2 * (1 / 4 : ℝ)) < (1 / 2 : ℝ) ∧
      waitOneAvgAoI (1 / 4) (1 / 2) 2 < zwOneAvgAoI (1 / 4) (1 / 2) := by
  have hpair : IsNontrivialRatePair (1 / 4) (1 / 2) := by
    simp only [isNontrivialRatePair_iff, isServiceRate_iff, ne_eq, Prod.mk.injEq]
    norm_num
  have hparts := isNontrivialRatePair_iff.mp hpair
  refine ⟨hpair, by norm_num, by norm_num, ?_⟩
  exact (waitOneAvgAoI_two_lt_zwOneAvgAoI_of_repaired_strict hparts.1 hparts.2.1
    (Or.inr ⟨by norm_num, by norm_num⟩)).1

private theorem mu_gt_one_third_and_quad_pos {μ : ℝ} (hμ : IsServiceRate μ)
    (hgt : (Real.sqrt 3 - 1) / 2 < μ) :
    1 / 3 < μ ∧ 0 < 2 * μ ^ 2 + 2 * μ - 1 := by
  have hsqrt_gt : (5 / 3 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h13 : 1 / 3 < μ := by linarith
  have h2m1 : Real.sqrt 3 < 2 * μ + 1 := by linarith
  have hpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsq : Real.sqrt 3 ^ 2 < (2 * μ + 1) ^ 2 :=
    pow_lt_pow_left₀ h2m1 hpos (by norm_num)
  rw [Real.sq_sqrt (by norm_num)] at hsq
  have := hμ.pos
  exact ⟨h13, by nlinarith⟩

/-- Universal impossibility threshold: whenever `(√3 - 1) / 2 < μ`, no `Wait-1` policy with
threshold `β ≥ 2` can reduce the average AoI below `zwOneAvgAoI μ γ`, regardless of the request
service rate `γ ∈ (0, 1]`. -/
theorem zwOneAvgAoI_lt_waitOneAvgAoI_of_sqrt_three_sub_one_div_two_lt {μ γ : ℝ}
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    (hμ_gt : (Real.sqrt 3 - 1) / 2 < μ) {β : ℕ} (hβ : 2 ≤ β) :
    zwOneAvgAoI μ γ < waitOneAvgAoI μ γ β := by
  obtain ⟨h13, hquad⟩ := mu_gt_one_third_and_quad_pos hμ hμ_gt
  have hμ_pos : 0 < μ := hμ.pos
  have hμ_le : μ ≤ 1 := hμ.le_one
  have hγ_pos : 0 < γ := hγ.pos
  have hγ_sub : 0 ≤ 1 - γ := hγ.sub_nonneg
  rw [zwOneAvgAoI_lt_waitOneAvgAoI_iff hμ hγ β]
  rcases eq_or_lt_of_le hβ with rfl | hβ3
  · rw [waitOneTwoPoly_eq]
    have hlin : 2 * μ ^ 2 + 2 * γ * μ - γ =
        (1 - γ) * (2 * μ ^ 2) + γ * (2 * μ ^ 2 + 2 * μ - 1) := by ring
    rw [hlin]
    have hterm1 : 0 ≤ (1 - γ) * (2 * μ ^ 2) := by positivity
    have hterm2 : 0 < γ * (2 * μ ^ 2 + 2 * μ - 1) := mul_pos hγ_pos hquad
    nlinarith
  · rcases eq_or_lt_of_le (show 3 ≤ β from hβ3) with rfl | hβ4
    · have hlin :
          waitOneQuad μ γ (3 : ℕ) + (1 - μ) ^ 3 * (2 * (3 : ℕ) * (μ + γ) + 2) =
            (1 - γ) * (2 * μ ^ 3 * (8 - 3 * μ)) +
              γ * (2 * μ * (3 * (1 - μ) * μ ^ 2 + (2 * μ ^ 2 + 2 * μ - 1) + (7 * μ - 2))) := by
        rw [waitOneQuad_def]
        push_cast
        ring
      rw [hlin]
      have hterm1 : 0 ≤ (1 - γ) * (2 * μ ^ 3 * (8 - 3 * μ)) :=
        mul_nonneg hγ_sub (mul_nonneg (by positivity) (by linarith))
      have h3m : 0 ≤ 3 * (1 - μ) * μ ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) hμ.sub_nonneg) (sq_nonneg μ)
      have h7m : 0 < 7 * μ - 2 := by linarith
      have hterm2 :
          0 < γ * (2 * μ * (3 * (1 - μ) * μ ^ 2 + (2 * μ ^ 2 + 2 * μ - 1) + (7 * μ - 2))) :=
        mul_pos hγ_pos (mul_pos (by positivity) (by linarith))
      linarith
    · have hb4 : (4 : ℝ) ≤ (β : ℝ) := by exact_mod_cast (show 4 ≤ β from hβ4)
      have hq_lin :
          waitOneQuad μ γ β =
            (1 - γ) * (((β : ℝ) ^ 2 + (β : ℝ)) * μ ^ 2 - 2) +
              γ * (((β : ℝ) ^ 2 + (β : ℝ)) * (μ ^ 2 + μ) - 2 * (β : ℝ) - 2) := by
        rw [waitOneQuad_def]
        ring
      have hb_ge20 : (20 : ℝ) ≤ (β : ℝ) ^ 2 + (β : ℝ) := by nlinarith
      have hμ2_gt : (1 / 9 : ℝ) < μ ^ 2 := by nlinarith
      have hend0 : 0 < ((β : ℝ) ^ 2 + (β : ℝ)) * μ ^ 2 - 2 := by nlinarith
      have hμ_half : (1 / 2 : ℝ) < μ ^ 2 + μ := by linarith
      have hend1 : 0 < ((β : ℝ) ^ 2 + (β : ℝ)) * (μ ^ 2 + μ) - 2 * (β : ℝ) - 2 := by
        have hfac : (1 / 2 : ℝ) * ((β : ℝ) ^ 2 + (β : ℝ)) - 2 * (β : ℝ) - 2 =
            (1 / 2 : ℝ) * ((β : ℝ) - 4) * ((β : ℝ) + 1) := by ring
        have hnonneg : 0 ≤ (1 / 2 : ℝ) * ((β : ℝ) - 4) * ((β : ℝ) + 1) :=
          mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
        nlinarith
      have hq_pos : 0 < waitOneQuad μ γ β := by
        rw [hq_lin]
        exact add_pos_of_nonneg_of_pos (mul_nonneg hγ_sub hend0.le) (mul_pos hγ_pos hend1)
      have hrem_nonneg : 0 ≤ (1 - μ) ^ β * (2 * (β : ℝ) * (μ + γ) + 2) :=
        mul_nonneg (pow_nonneg hμ.sub_nonneg β) (by positivity)
      linarith

/-- Above the threshold `(√3 - 1) / 2 < μ`, `β = 1` (zero-wait) is the unique threshold in
`{β : ℕ | 1 ≤ β}` minimizing `waitOneAvgAoI μ γ`. -/
theorem eq_one_of_isMin_of_sqrt_three_sub_one_div_two_lt {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) (hμ_gt : (Real.sqrt 3 - 1) / 2 < μ) {βstar : ℕ} (hβ1 : 1 ≤ βstar)
    (hmin : ∀ β : ℕ, 1 ≤ β → waitOneAvgAoI μ γ βstar ≤ waitOneAvgAoI μ γ β) :
    βstar = 1 := by
  by_contra! hne
  have hβ2 : 2 ≤ βstar := by omega
  have hlt := zwOneAvgAoI_lt_waitOneAvgAoI_of_sqrt_three_sub_one_div_two_lt hμ hγ hμ_gt hβ2
  have hle : waitOneAvgAoI μ γ βstar ≤ zwOneAvgAoI μ γ := by
    rw [← waitOneAvgAoI_one_eq_zwOneAvgAoI hμ hγ]
    exact hmin 1 le_rfl
  linarith

/-- Genuine-carrier counterexample at `(μ, γ) = (3 / 5, 1 / 2)` to the unguarded second disjunct
`γ ≥ 2 * μ^2 / (1 - 2 * μ)`: `(3 / 5, 1 / 2)` is a nontrivial valid service rate pair satisfying
`(1 / 2 : ℝ) ≥ 2 * (3 / 5)^2 / (1 - 2 * (3 / 5))`, yet every waiting threshold `β ≥ 2` yields
strictly higher average AoI than the zero-wait baseline `zwOneAvgAoI (3 / 5) (1 / 2)`. -/
theorem waitOne_unguarded_second_disjunct_counterexample :
    IsNontrivialRatePair (3 / 5) (1 / 2) ∧
      ((1 / 2 : ℝ) ≥ 2 * (3 / 5 : ℝ) ^ 2 / (1 - 2 * (3 / 5 : ℝ))) ∧
      ∀ β : ℕ, 2 ≤ β → zwOneAvgAoI (3 / 5) (1 / 2) < waitOneAvgAoI (3 / 5) (1 / 2) β := by
  have hpair : IsNontrivialRatePair (3 / 5) (1 / 2) := by
    simp only [isNontrivialRatePair_iff, isServiceRate_iff, ne_eq, Prod.mk.injEq]
    norm_num
  have hparts := isNontrivialRatePair_iff.mp hpair
  have hunguarded : (1 / 2 : ℝ) ≥ 2 * (3 / 5 : ℝ) ^ 2 / (1 - 2 * (3 / 5 : ℝ)) := by norm_num
  have hμ_gt : (Real.sqrt 3 - 1) / 2 < (3 / 5 : ℝ) := by
    have hsqrt_lt : Real.sqrt 3 < (11 / 5 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  exact ⟨hpair, hunguarded, fun β hβ ↦
    zwOneAvgAoI_lt_waitOneAvgAoI_of_sqrt_three_sub_one_div_two_lt hparts.1 hparts.2.1 hμ_gt hβ⟩

end Papers.arxiv_2208_06177
