module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Walter Fischer,
   "Explicit minimal positive solution to linear coefficient non-homogeneous second order
   recurrence relation with constant non-homogenity." (SOURCE_LICENSE.txt title: "Transcendental
   solution to linear coefficient non-homogeneous second order recurrence relation with constant
   non-homogenity"), arXiv:2204.12136 (2022-04-26), https://arxiv.org/abs/2204.12136.
   Original paper copyright (c) 2022 Jens Walter Fischer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2204_12136.LerchTranscendence
public import Papers.arxiv_2204_12136.Recurrence

import Mathlib.Analysis.PSeries

/-!
# Explicit Minimal Positive Solution and Generating Function Theory (`arXiv:2204.12136`)

Explicit closed-form solutions for the affine-rate second-order recurrence (with both constant and
variable non-homogeneity), power-series generating function radius of convergence and rational-Lerch
identities, critical initial value `Papers.arxiv_2204_12136.criticalInit`, `O(i⁻¹)` decay,
threshold dichotomy between divergence to `-∞` and `+∞`, existence and characterization of the
minimal positive solution, and standing-assumption-compliant counterexamples documenting source
statement discrepancies in Sections 2–3 of Jens Walter Fischer, *Explicit minimal positive solution
to linear coefficient non-homogeneous second order recurrence relation with constant non-homogenity*
(`arXiv:2204.12136`).

## Main declarations

* `Papers.arxiv_2204_12136.genFun`, `Papers.arxiv_2204_12136.genFun_def`,
  `Papers.arxiv_2204_12136.genFun_zero`, `Papers.arxiv_2204_12136.lerchPsi`,
  `Papers.arxiv_2204_12136.lerchPsi_def`, `Papers.arxiv_2204_12136.lerchPsi_const`:
  power-series generating function `∑' i, seq i * z ^ i` and variable-non-homogeneity Lerch-type
  series `∑' i, xiSeq i * z ^ i / (i + n)`.
* `Papers.arxiv_2204_12136.criticalInit`, `Papers.arxiv_2204_12136.criticalInit_def`,
  `Papers.arxiv_2204_12136.criticalInit_eq_tsum`,
  `Papers.arxiv_2204_12136.criticalInit_eq_tsum_tail`,
  `Papers.arxiv_2204_12136.criticalInit_zero_xi`,
  `Papers.arxiv_2204_12136.criticalInit_pos`, `Papers.arxiv_2204_12136.criticalInit_nonneg`:
  critical initial value `(xi / lam) * (lerchPhi n (lowerCharRoot γ lam μ) - n⁻¹)` and its series
  representations and positivity.
* `Papers.arxiv_2204_12136.explicit_form_varNonhom`,
  `Papers.arxiv_2204_12136.explicit_form_any_solution`: closed-form expression for every
  solution of the affine-rate recurrence with variable or constant non-homogeneity and arbitrary
  real initial value `x`.
* `Papers.arxiv_2204_12136.summable_genFun_of_abs_lt_lowerCharRoot`,
  `Papers.arxiv_2204_12136.minimal_radius_of_convergence`,
  `Papers.arxiv_2204_12136.charPoly_mul_genFun_eq`,
  `Papers.arxiv_2204_12136.explicit_generating_function_form`,
  `Papers.arxiv_2204_12136.explicit_generating_function_form_of_abs_lt_lowerCharRoot`:
  convergence of the generating function on `|z| < lowerCharRoot γ lam μ` and rational-Lerch
  generating function formulas.
* `Papers.arxiv_2204_12136.criticalInit_sol_tail_decomp`,
  `Papers.arxiv_2204_12136.isBigO_inv_of_criticalInit`,
  `Papers.arxiv_2204_12136.tendsto_zero_of_criticalInit`,
  `Papers.arxiv_2204_12136.tendsto_atBot_of_lt_criticalInit`,
  `Papers.arxiv_2204_12136.tendsto_atTop_of_gt_criticalInit`,
  `Papers.arxiv_2204_12136.behavior_above_below_threshold`,
  `Papers.arxiv_2204_12136.behavior_above_below_threshold_nonneg`,
  `Papers.arxiv_2204_12136.minimal_solution_pos`,
  `Papers.arxiv_2204_12136.minimal_solution_result`,
  `Papers.arxiv_2204_12136.isBounded_iff_eq_criticalInit`: tail decomposition, `O(i⁻¹)` decay,
  threshold dichotomy, minimal positive solution theorem, and boundedness criterion
  `Bornology.IsBounded (Set.range seq) ↔ a = criticalInit n γ lam μ xi`.
* `Papers.arxiv_2204_12136.no_two_charRoots_in_Ioo_zero_one`,
  `Papers.arxiv_2204_12136.not_exists_minimalPositiveMainSol_xi_zero`,
  `Papers.arxiv_2204_12136.not_exists_pos_threshold_xi_zero`,
  `Papers.arxiv_2204_12136.genFun_criticalInit_removable_singularity`: counterexamples under
  the paper's standing assumptions certifying statement boundary refinements in Sections 2–3.

## Source correspondence

Corresponds to `Publication.tex` (`190–210`, `254–368`, `386–416`,
`470–474`):
- `Theorem \ref{thm:explicit_form_any_solution}` (`190–200`, `324–356`) and `Outlook` (`470–474`):
  `explicit_form_varNonhom`, `explicit_form_any_solution`, `lerchPsi`, `lerchPsi_const`.
- `Theorem \ref{thm:minimal_solution_result}` (`202–210`, `386–416`) and
  `\eqref{eq:x_hat_minimal_solution}` (`205`), `\eqref{eq:x_hat_minimal_solution_Phi}` (`365`):
  `criticalInit`, `criticalInit_sol_tail_decomp`, `isBigO_inv_of_criticalInit`,
  `minimal_solution_pos`, `minimal_solution_result`, `isBounded_iff_eq_criticalInit`.
- `Lemma \ref{prop:behavior_above_below_threshhold}` (`254–260`):
  `behavior_above_below_threshold`, `behavior_above_below_threshold_nonneg`.
- `Lemma \ref{thm:explicit_generating_function_form}` (`284–307`):
  `genFun`, `charPoly_mul_genFun_eq`, `explicit_generating_function_form`,
  `explicit_generating_function_form_of_abs_lt_lowerCharRoot`.
- `Lemma \ref{minimal_radius_of_convergence_E}` (`309–322`):
  `summable_genFun_of_abs_lt_lowerCharRoot`, `minimal_radius_of_convergence`.
- `Lemma \ref{lem:small_initial_value}` (`362–384`): `tendsto_atBot_of_lt_criticalInit`,
  `tendsto_atTop_of_gt_criticalInit`.

## Formalization Notes

- `Theorem \ref{thm:explicit_form_any_solution}` (`191`) writes `\underline{a}, \overline{a} ∈
  (0, 1)`, whereas `no_two_charRoots_in_Ioo_zero_one` shows `charPoly γ lam μ` never has two
  distinct roots in `(0, 1)` for `γ, lam, μ > 0` (`\overline{a} > 1`).
- `Assumption \ref{amp:affine_rates}` (`165`) permits `\xi = 0`, whereas
  `Theorem \ref{thm:minimal_solution_result}` (`202–208`) and
  `Lemma \ref{prop:behavior_above_below_threshhold}` (`254–260`, `\hat{a} > 0`) require `\xi > 0`:
  for `\xi = 0`, `not_exists_minimalPositiveMainSol_xi_zero` proves no minimal positive solution
  exists and `not_exists_pos_threshold_xi_zero` proves no positive threshold `\hat{a} > 0` sends
  trajectories with `0 < a_1 < \hat{a}` to `-∞` (the non-negative threshold `\hat{a} = 0` holds via
  `behavior_above_below_threshold_nonneg`).
- `Lemma \ref{thm:explicit_generating_function_form}` (`285–290`) states the quotient formula for
  `\mathcal{E}(z)` throughout its radius of convergence `R`; for `a = \hat{a}`,
  `genFun_criticalInit_removable_singularity` shows `R = 1` while `z = \underline{a} ∈ (0, 1)`
  annihilates the quadratic denominator with `\mathcal{E}(\underline{a}) > 0` (`0 / 0` removable
  singularity). Both the cleared-denominator form `charPoly_mul_genFun_eq` on `|z| < 1` and the
  quotient forms `explicit_generating_function_form` /
  `explicit_generating_function_form_of_abs_lt_lowerCharRoot` are provided.
-/

public section

namespace Papers.arxiv_2204_12136

open Filter
open scoped Topology

/-! ### Generating function, variable-non-homogeneity Lerch series, and critical initial value -/

section Definitions

/-- Power-series generating function `∑' i : ℕ, seq i * z ^ i` of a real sequence `seq`. -/
@[expose] noncomputable def genFun (seq : ℕ → ℝ) (z : ℝ) : ℝ := ∑' i : ℕ, seq i * z ^ i

/-- Definitional series formula for `Papers.arxiv_2204_12136.genFun`. -/
theorem genFun_def (seq : ℕ → ℝ) (z : ℝ) : genFun seq z = ∑' i : ℕ, seq i * z ^ i := rfl

/-- Evaluation of `Papers.arxiv_2204_12136.genFun` at `z = 0`. -/
@[simp, grind =] theorem genFun_zero (seq : ℕ → ℝ) : genFun seq 0 = seq 0 := by
  rw [genFun_def, tsum_eq_single 0 (fun _ hi ↦ by simp [zero_pow hi])]; simp

/-- Variable-non-homogeneity Lerch-type series `∑' i : ℕ, xiSeq i * z ^ i / (i + n)`. -/
@[expose] noncomputable def lerchPsi (n : ℕ) (xiSeq : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑' i : ℕ, xiSeq i * z ^ i / ((i + n : ℕ) : ℝ)

/-- Definitional series formula for `Papers.arxiv_2204_12136.lerchPsi`. -/
theorem lerchPsi_def (n : ℕ) (xiSeq : ℕ → ℝ) (z : ℝ) :
    lerchPsi n xiSeq z = ∑' i : ℕ, xiSeq i * z ^ i / ((i + n : ℕ) : ℝ) := rfl

/-- Constant-sequence specialization of `Papers.arxiv_2204_12136.lerchPsi` in terms of
`Papers.arxiv_2204_12136.lerchPhi` for `0 < n` and `|z| < 1`. -/
theorem lerchPsi_const {n : ℕ} (hn : 0 < n) (xi : ℝ) {z : ℝ} (hz : |z| < 1) :
    lerchPsi n (fun _ ↦ xi) z = xi * lerchPhi n z := by
  rw [lerchPsi_def, lerchPhi_eq_tsum hn hz, ← tsum_mul_left]
  exact tsum_congr fun i ↦ by rw [Nat.add_comm i n, mul_div_assoc']

/-- Critical second initial value `(xi / lam) * (lerchPhi n (lowerCharRoot γ lam μ) - n⁻¹)`
separating divergence to `-∞` and `+∞` for the affine-rate recurrence. -/
@[expose] noncomputable def criticalInit (n : ℕ) (γ lam μ xi : ℝ) : ℝ :=
  (xi / lam) * (lerchPhi n (lowerCharRoot γ lam μ) - (n : ℝ)⁻¹)

/-- Definitional formula for `Papers.arxiv_2204_12136.criticalInit`. -/
theorem criticalInit_def (n : ℕ) (γ lam μ xi : ℝ) :
    criticalInit n γ lam μ xi =
      (xi / lam) * (lerchPhi n (lowerCharRoot γ lam μ) - (n : ℝ)⁻¹) := rfl

/-- Power-series expansion of `Papers.arxiv_2204_12136.criticalInit` in terms of
`Papers.arxiv_2204_12136.lowerCharRoot` for `0 < n` and `γ, lam, μ > 0`. -/
theorem criticalInit_eq_tsum {n : ℕ} {γ lam μ xi : ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) :
    criticalInit n γ lam μ xi = (xi / lam) *
      ((∑' k : ℕ, (lowerCharRoot γ lam μ) ^ k / ((n + k : ℕ) : ℝ)) - (n : ℝ)⁻¹) := by
  have hr₀ := lowerCharRoot_pos hγ.le hlam hμ
  have hr₁ := lowerCharRoot_lt_one hγ hlam.le hμ
  rw [criticalInit_def, lerchPhi_eq_tsum hn (abs_lt.mpr ⟨by linarith, hr₁⟩)]

/-- Degree-shifted tail series representation of `Papers.arxiv_2204_12136.criticalInit` for
`0 < n` and `γ, lam, μ > 0`. -/
theorem criticalInit_eq_tsum_tail {n : ℕ} {γ lam μ xi : ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) :
    criticalInit n γ lam μ xi = (xi / lam) *
      ∑' k : ℕ, (lowerCharRoot γ lam μ) ^ (k + 1) / ((k + 1 + n : ℕ) : ℝ) := by
  have hr₀ := lowerCharRoot_pos hγ.le hlam hμ; have hr₁ := lowerCharRoot_lt_one hγ hlam.le hμ
  rw [criticalInit_def, lerchPhi_sub_inv_eq hn (abs_lt.mpr ⟨by linarith, hr₁⟩)]

/-- At `xi = 0`, `Papers.arxiv_2204_12136.criticalInit` vanishes. -/
@[simp, grind =] theorem criticalInit_zero_xi (n : ℕ) (γ lam μ : ℝ) :
    criticalInit n γ lam μ 0 = 0 := by rw [criticalInit_def, zero_div, zero_mul]

/-- Strict positivity of `Papers.arxiv_2204_12136.criticalInit` when `0 < n` and
`γ, lam, μ, xi > 0`. -/
theorem criticalInit_pos {n : ℕ} {γ lam μ xi : ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (hxi : 0 < xi) :
    0 < criticalInit n γ lam μ xi := by
  rw [criticalInit_def]; exact mul_pos (div_pos hxi hlam)
    (lerchPhi_sub_inv_pos hn (lowerCharRoot_pos hγ.le hlam hμ) (lowerCharRoot_lt_one hγ hlam.le hμ))

/-- Non-negativity of `Papers.arxiv_2204_12136.criticalInit` when `0 < n`, `γ, lam, μ > 0`, and
`0 ≤ xi`. -/
theorem criticalInit_nonneg {n : ℕ} {γ lam μ xi : ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (hxi : 0 ≤ xi) :
    0 ≤ criticalInit n γ lam μ xi := by
  rw [criticalInit_def]; exact mul_nonneg (div_nonneg hxi hlam.le)
    (lerchPhi_sub_inv_pos hn (lowerCharRoot_pos hγ.le hlam hμ)
      (lowerCharRoot_lt_one hγ hlam.le hμ)).le

end Definitions

/-! ### Explicit closed-form solutions -/

section ExplicitForm

private lemma charConst_pos {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    0 < charConst γ lam μ := by
  rw [charConst_def]; exact inv_pos.mpr (Real.sqrt_pos.mpr (charDiscriminant_pos hγ hlam hμ))

private lemma root_diff_step {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (j : ℕ) :
    lam * (1 / (lowerCharRoot γ lam μ) ^ (j + 2) - 1 / (upperCharRoot γ lam μ) ^ (j + 2)) =
      (lam + μ + γ) *
          (1 / (lowerCharRoot γ lam μ) ^ (j + 1) - 1 / (upperCharRoot γ lam μ) ^ (j + 1)) -
        μ * (1 / (lowerCharRoot γ lam μ) ^ j - 1 / (upperCharRoot γ lam μ) ^ j) := by
  have h₁ := lam_mul_inv_sq_lowerCharRoot hγ.le hlam hμ
  have h₂ := lam_mul_inv_sq_upperCharRoot hγ.le hlam hμ
  simp only [one_div]
  have hp₁ : (lowerCharRoot γ lam μ)⁻¹ ^ j *
      (lam * (lowerCharRoot γ lam μ)⁻¹ ^ 2 - (lam + μ + γ) * (lowerCharRoot γ lam μ)⁻¹ + μ) = 0 :=
    mul_eq_zero_of_right _ h₁
  have hp₂ : (upperCharRoot γ lam μ)⁻¹ ^ j *
      (lam * (upperCharRoot γ lam μ)⁻¹ ^ 2 - (lam + μ + γ) * (upperCharRoot γ lam μ)⁻¹ + μ) = 0 :=
    mul_eq_zero_of_right _ h₂
  simp only [← inv_pow] at hp₁ hp₂ ⊢; linear_combination (norm := ring) hp₁ - hp₂

/-- Closed-form expression for every solution of
`Papers.arxiv_2204_12136.IsVarNonhomRecurrenceSol` with variable non-homogeneity `xiSeq` and
arbitrary initial value `x : ℝ`. -/
theorem explicit_form_varNonhom {n : ℕ} {γ lam μ : ℝ} {xiSeq : ℕ → ℝ} {x : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ)
    (hsol : IsVarNonhomRecurrenceSol n γ lam μ xiSeq x seq) (i : ℕ) :
    seq i = lam * x * charConst γ lam μ *
        (1 / (lowerCharRoot γ lam μ) ^ i - 1 / (upperCharRoot γ lam μ) ^ i) -
      ∑ k ∈ Finset.Ico 1 i, (charConst γ lam μ * xiSeq k / ((k + n : ℕ) : ℝ)) *
        (-(1 / (upperCharRoot γ lam μ) ^ (i - k)) + 1 / (lowerCharRoot γ lam μ) ^ (i - k)) := by
  rw [isVarNonhomRecurrenceSol_iff] at hsol; rcases hsol with ⟨h0, h1, hrec⟩
  let r₁ := lowerCharRoot γ lam μ; let r₂ := upperCharRoot γ lam μ; let c := charConst γ lam μ
  let H : ℕ → ℝ := fun j ↦ 1 / r₁ ^ j - 1 / r₂ ^ j
  let w : ℕ → ℝ := fun k ↦ c * xiSeq k / ((k + n : ℕ) : ℝ)
  have hc_pos : 0 < c := charConst_pos hγ hlam.le hμ.le
  have hH1 : lam * c * H 1 = 1 := by
    dsimp [H]; simp only [pow_one, one_div]; rw [inv_lowerCharRoot_sub_inv_upperCharRoot hγ hlam hμ]
    have hc_ne : charConst γ lam μ ≠ 0 := hc_pos.ne'; field_simp [hc_ne, hlam.ne']; rfl
  suffices hmain : ∀ m : ℕ, seq m = lam * x * c * H m - ∑ k ∈ Finset.Ico 1 m, w k * H (m - k) by
    simpa only [H, w, r₁, r₂, c, neg_add_eq_sub] using hmain i
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih => match m with
    | 0 => simp [h0, H]
    | 1 =>
      rw [h1, show Finset.Ico 1 1 = ∅ by simp, Finset.sum_empty, sub_zero]
      linear_combination -x * hH1
    | m + 2 =>
      have hm_rec := hrec m; simp only [affineRate_apply] at hm_rec
      have hD_pos : (0 : ℝ) < ((m + 1 + n : ℕ) : ℝ) := by positivity
      have hstep_seq : lam * seq (m + 2) =
          -xiSeq (m + 1) / ((m + 1 + n : ℕ) : ℝ) + (lam + μ + γ) * seq (m + 1) - μ * seq m := by
        rw [eq_sub_iff_add_eq]; apply mul_left_cancel₀ hD_pos.ne'
        linarith [mul_div_cancel₀ (-xiSeq (m + 1)) hD_pos.ne']
      have hsum_m : ∑ k ∈ Finset.Ico 1 m, w k * H (m - k) =
          ∑ k ∈ Finset.Ico 1 (m + 1), w k * H (m - k) := by
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · simp
        · rw [Finset.sum_Ico_succ_top hm_pos, show H (m - m) = 0 by simp [H], mul_zero, add_zero]
      have hsum_m2 : lam * ∑ k ∈ Finset.Ico 1 (m + 2), w k * H (m + 2 - k) =
          (∑ k ∈ Finset.Ico 1 (m + 1), w k * (lam * H (m + 2 - k))) +
            xiSeq (m + 1) / ((m + 1 + n : ℕ) : ℝ) := by
        rw [Finset.sum_Ico_succ_top (Nat.succ_pos m), mul_add, Finset.mul_sum]
        have hlast : lam * (w (m + 1) * H 1) = xiSeq (m + 1) / ((m + 1 + n : ℕ) : ℝ) := by
          dsimp [w]; rw [show lam * ((c * xiSeq (m + 1) / ((m + 1 + n : ℕ) : ℝ)) * H 1) =
            (xiSeq (m + 1) / ((m + 1 + n : ℕ) : ℝ)) * (lam * c * H 1) by ring, hH1, mul_one]
        rw [show m + 2 - (m + 1) = 1 by omega, hlast]
        exact congr_arg (· + _) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      have hsum_rel : ∑ k ∈ Finset.Ico 1 (m + 1), w k * (lam * H (m + 2 - k)) =
          (lam + μ + γ) * (∑ k ∈ Finset.Ico 1 (m + 1), w k * H (m + 1 - k)) -
            μ * (∑ k ∈ Finset.Ico 1 (m + 1), w k * H (m - k)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
        rw [show m + 2 - k = (m - k) + 2 by omega, show m + 1 - k = (m - k) + 1 by omega,
          root_diff_step hγ hlam hμ (m - k)]; ring
      have hhom_rel : lam * (lam * x * c * H (m + 2)) =
          (lam + μ + γ) * (lam * x * c * H (m + 1)) - μ * (lam * x * c * H m) := by
        have hH_m := root_diff_step hγ hlam hμ m; dsimp [H, r₁, r₂] at hH_m ⊢
        linear_combination lam * x * c * hH_m
      apply mul_left_cancel₀ hlam.ne'
      rw [hstep_seq, ih (m + 1) (by omega), ih m (by omega), hsum_m, mul_sub lam, hhom_rel,
        hsum_m2, hsum_rel]; ring

/-- Closed-form expression for every solution of the constant-non-homogeneity affine-rate
recurrence `Papers.arxiv_2204_12136.IsMainRecurrenceSol` with arbitrary real parameters `x` and
`xi`. -/
theorem explicit_form_any_solution {n : ℕ} {γ lam μ xi x : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi x seq)
    (i : ℕ) :
    seq i = lam * x * charConst γ lam μ *
        (1 / (lowerCharRoot γ lam μ) ^ i - 1 / (upperCharRoot γ lam μ) ^ i) -
      ∑ k ∈ Finset.Ico 1 i, (charConst γ lam μ * xi / ((k + n : ℕ) : ℝ)) *
        (-(1 / (upperCharRoot γ lam μ) ^ (i - k)) + 1 / (lowerCharRoot γ lam μ) ^ (i - k)) :=
  explicit_form_varNonhom hn hγ hlam hμ
    ((isVarNonhomRecurrenceSol_const_iff n γ lam μ xi x seq).mpr hsol) i

end ExplicitForm

/-! ### Generating function radius of convergence and rational-Lerch identity -/

section GeneratingFunction

/-- For `0 < n` and `γ, lam, μ > 0`, the power-series generating function of any solution to the
affine-rate recurrence is summable whenever `|z| < lowerCharRoot γ lam μ`. -/
theorem summable_genFun_of_abs_lt_lowerCharRoot {n : ℕ} {γ lam μ xi a : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a seq)
    {z : ℝ} (hz : |z| < lowerCharRoot γ lam μ) :
    Summable (fun i : ℕ ↦ seq i * z ^ i) := by
  let r₁ := lowerCharRoot γ lam μ; let r₂ := upperCharRoot γ lam μ; let c := charConst γ lam μ
  have hr₁_pos : 0 < r₁ := lowerCharRoot_pos hγ.le hlam hμ
  have hr₁_lt : r₁ < 1 := lowerCharRoot_lt_one hγ hlam.le hμ
  have hr₂_gt : 1 < r₂ := one_lt_upperCharRoot hγ hlam.le hμ
  have hr₂_pos : 0 < r₂ := lt_trans zero_lt_one hr₂_gt
  have hroot_diff_bound : ∀ m : ℕ, |1 / r₁ ^ m - 1 / r₂ ^ m| ≤ (r₁⁻¹) ^ m := fun m ↦ by
    have hle₁ := one_le_one_div (pow_pos hr₁_pos m) (pow_le_one₀ hr₁_pos.le hr₁_lt.le)
    have hle₂ := div_le_one_of_le₀ (one_le_pow₀ hr₂_gt.le) (pow_nonneg hr₂_pos.le m)
    have hpos₂ : 0 ≤ 1 / r₂ ^ m := by positivity
    rw [abs_of_nonneg (by linarith), one_div, inv_pow]; linarith
  let M : ℝ := |lam * a * c| + |c * xi| * (1 - r₁)⁻¹
  have hseq_bound : ∀ i : ℕ, |seq i| ≤ M * (r₁⁻¹) ^ i := by
    intro i; rw [explicit_form_any_solution hn hγ hlam hμ hsol i]
    have hpart₁ : |lam * a * c * (1 / r₁ ^ i - 1 / r₂ ^ i)| ≤ |lam * a * c| * (r₁⁻¹) ^ i := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hroot_diff_bound i) (abs_nonneg _)
    have hsum_r₁ := summable_geometric_of_lt_one hr₁_pos.le hr₁_lt
    have hpart₂ : |∑ k ∈ Finset.Ico 1 i, (c * xi / ((k + n : ℕ) : ℝ)) *
          (-(1 / r₂ ^ (i - k)) + 1 / r₁ ^ (i - k))| ≤ |c * xi| * (1 - r₁)⁻¹ * (r₁⁻¹) ^ i := by
      calc |∑ k ∈ Finset.Ico 1 i, (c * xi / ((k + n : ℕ) : ℝ)) *
              (-(1 / r₂ ^ (i - k)) + 1 / r₁ ^ (i - k))|
          ≤ ∑ k ∈ Finset.Ico 1 i, |(c * xi / ((k + n : ℕ) : ℝ)) *
              (-(1 / r₂ ^ (i - k)) + 1 / r₁ ^ (i - k))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ico 1 i, |c * xi| * ((r₁⁻¹) ^ i * r₁ ^ k) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk1 := (Finset.mem_Ico.mp hk).1; have hk_le := (Finset.mem_Ico.mp hk).2.le
            have hkn : (1 : ℝ) ≤ ((k + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + n)
            rw [abs_mul, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hkn), neg_add_eq_sub]
            have hpow_eq : (r₁⁻¹) ^ (i - k) = (r₁⁻¹) ^ i * r₁ ^ k := by
              nth_rw 2 [(Nat.sub_add_cancel hk_le).symm]
              rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hr₁_pos.ne', one_pow, mul_one]
            exact mul_le_mul (div_le_self (abs_nonneg _) hkn)
              (hpow_eq ▸ hroot_diff_bound (i - k)) (abs_nonneg _) (abs_nonneg _)
        _ = |c * xi| * (r₁⁻¹) ^ i * ∑ k ∈ Finset.Ico 1 i, r₁ ^ k := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
        _ ≤ |c * xi| * (r₁⁻¹) ^ i * (1 - r₁)⁻¹ := by
            rw [← tsum_geometric_of_lt_one hr₁_pos.le hr₁_lt]
            exact mul_le_mul_of_nonneg_left
              (hsum_r₁.sum_le_tsum (Finset.Ico 1 i) fun k _ ↦ pow_nonneg hr₁_pos.le k)
              (by positivity)
        _ = |c * xi| * (1 - r₁)⁻¹ * (r₁⁻¹) ^ i := by ring
    exact (abs_sub _ _).trans (by dsimp [M]; linarith)
  refine .of_norm_bounded ((summable_geometric_of_lt_one (div_nonneg (abs_nonneg z) hr₁_pos.le)
    ((div_lt_one hr₁_pos).mpr hz)).mul_left M) fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, div_eq_mul_inv, mul_pow]
  exact (mul_le_mul_of_nonneg_right (hseq_bound i) (pow_nonneg (abs_nonneg z) i)).trans_eq (by ring)

/-- Every solution to the affine-rate recurrence under `0 < n` and `γ, lam, μ > 0` has a
generating function with a strictly positive radius of convergence. -/
theorem minimal_radius_of_convergence {n : ℕ} {γ lam μ xi a : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a seq) :
    ∃ R > 0, ∀ z : ℝ, |z| < R → Summable (fun i : ℕ ↦ seq i * z ^ i) :=
  ⟨lowerCharRoot γ lam μ, lowerCharRoot_pos hγ.le hlam hμ,
    fun _ hz ↦ summable_genFun_of_abs_lt_lowerCharRoot hn hγ hlam hμ hsol hz⟩

/-- Cleared-denominator functional identity for `Papers.arxiv_2204_12136.genFun` on `|z| < 1`
whenever the generating series is summable. -/
theorem charPoly_mul_genFun_eq {n : ℕ} {γ lam μ xi a : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hlam : 0 < lam)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a seq)
    {z : ℝ} (hz : |z| < 1) (hsum : Summable (fun i : ℕ ↦ seq i * z ^ i)) :
    (lam + μ * z ^ 2 - (lam + μ + γ) * z) * genFun seq z =
      z * lam * a - z * xi * ∑' k : ℕ, z ^ (k + 1) / ((k + 1 + n : ℕ) : ℝ) := by
  have hseq_eq := eq_mainRecSeq_of_isMainRecurrenceSol hlam.ne' hsol
  have hsum1 := (summable_nat_add_iff 1).mpr hsum
  have hS1 : genFun seq z = ∑' i : ℕ, seq (i + 1) * z ^ (i + 1) := by
    rw [genFun_def, hsum.tsum_eq_zero_add, hsol.1, zero_mul, zero_add]
  have hS2 : ∑' i : ℕ, seq (i + 2) * z ^ (i + 2) = genFun seq z - a * z := by
    have hsplit := hsum1.tsum_eq_zero_add; rw [zero_add, pow_one, hsol.2.1] at hsplit
    linarith [hS1, hsplit]
  have hterm_eq : ∀ i : ℕ, seq (i + 2) * z ^ (i + 2) =
      ((lam + μ + γ) * z / lam) * (seq (i + 1) * z ^ (i + 1)) -
        (μ * z ^ 2 / lam) * (seq i * z ^ i) -
        (z * xi / lam) * (z ^ (i + 1) / ((i + 1 + n : ℕ) : ℝ)) := fun i ↦ by
    rw [congr_fun hseq_eq (i + 2), mainRecSeq_add_two, ← congr_fun hseq_eq (i + 1),
      ← congr_fun hseq_eq i]; simp only [affineRate_apply]
    have hD : ((i + 1 + n : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hlam.ne', hD]; ring
  have hs_a := hsum1.mul_left ((lam + μ + γ) * z / lam)
  have hs_b := hsum.mul_left (μ * z ^ 2 / lam)
  have hs_c := (summable_lerchPhi_tail hn hz).mul_left (z * xi / lam)
  have htsum_rhs : ∑' i : ℕ, seq (i + 2) * z ^ (i + 2) =
      ((lam + μ + γ) * z / lam) * genFun seq z - (μ * z ^ 2 / lam) * genFun seq z -
        (z * xi / lam) * ∑' k : ℕ, z ^ (k + 1) / ((k + 1 + n : ℕ) : ℝ) := by
    simp_rw [hterm_eq]
    rw [(hs_a.sub hs_b).tsum_sub hs_c, hs_a.tsum_sub hs_b, tsum_mul_left, tsum_mul_left,
      tsum_mul_left, ← hS1, ← genFun_def]
  rw [hS2] at htsum_rhs
  have hmul : lam * (genFun seq z - a * z) = lam *
      (((lam + μ + γ) * z / lam) * genFun seq z - (μ * z ^ 2 / lam) * genFun seq z -
        (z * xi / lam) * ∑' k : ℕ, z ^ (k + 1) / ((k + 1 + n : ℕ) : ℝ)) := by rw [← htsum_rhs]
  field_simp [hlam.ne'] at hmul; linarith

/-- Explicit rational-Lerch quotient formula for `Papers.arxiv_2204_12136.genFun` on `|z| < 1`
wherever the generating series is summable and the characteristic quadratic denominator is
nonzero. -/
theorem explicit_generating_function_form {n : ℕ} {γ lam μ xi a : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hlam : 0 < lam)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a seq)
    {z : ℝ} (hz : |z| < 1) (hsum : Summable (fun i : ℕ ↦ seq i * z ^ i))
    (hden : lam + μ * z ^ 2 - (lam + μ + γ) * z ≠ 0) :
    genFun seq z =
      (z * lam * a - z * xi * ∑' k : ℕ, z ^ (k + 1) / ((k + 1 + n : ℕ) : ℝ)) /
        (lam + μ * z ^ 2 - (lam + μ + γ) * z) := by
  rw [eq_div_iff hden, mul_comm]; exact charPoly_mul_genFun_eq hn hlam hsol hz hsum

/-- On the open disk `|z| < lowerCharRoot γ lam μ`, `Papers.arxiv_2204_12136.genFun` satisfies
the explicit rational-Lerch quotient formula unconditionally. -/
theorem explicit_generating_function_form_of_abs_lt_lowerCharRoot
    {n : ℕ} {γ lam μ xi a : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a seq)
    {z : ℝ} (hz : |z| < lowerCharRoot γ lam μ) :
    genFun seq z =
      (z * lam * a - z * xi * ∑' k : ℕ, z ^ (k + 1) / ((k + 1 + n : ℕ) : ℝ)) /
        (lam + μ * z ^ 2 - (lam + μ + γ) * z) := by
  have hpos := charPoly_eval_pos_of_lt_lowerCharRoot hγ.le hlam.le hμ
    (lt_of_le_of_lt (le_abs_self z) hz)
  exact explicit_generating_function_form hn hlam hsol
    (lt_trans hz (lowerCharRoot_lt_one hγ hlam.le hμ))
    (summable_genFun_of_abs_lt_lowerCharRoot hn hγ hlam hμ hsol hz) (by linarith)

end GeneratingFunction

/-! ### Tail decomposition, `O(i⁻¹)` decay, threshold dichotomy, and minimal positive solution -/

section MinimalSolution

private lemma summable_lowerCharRoot_shifted {n i : ℕ} {γ lam μ : ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) :
    Summable (fun m : ℕ ↦ (lowerCharRoot γ lam μ) ^ m / ((m + i + n : ℕ) : ℝ)) := by
  have hr₀ := lowerCharRoot_pos hγ.le hlam hμ; have hr₁ := lowerCharRoot_lt_one hγ hlam.le hμ
  exact (summable_lerchPhi (n := i + n) (Nat.add_pos_right i hn)
    (z := lowerCharRoot γ lam μ) (abs_lt.mpr ⟨by linarith, hr₁⟩)).congr fun m ↦ by
      rw [Nat.add_comm (i + n) m, Nat.add_assoc]

/-- Exact convergent-tail decomposition for the trajectory starting at
`Papers.arxiv_2204_12136.criticalInit` at every index `i ≥ 1`. -/
theorem criticalInit_sol_tail_decomp {n : ℕ} {γ lam μ xi : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi
      (criticalInit n γ lam μ xi) seq) {i : ℕ} (hi : 1 ≤ i) :
    seq i = charConst γ lam μ * xi *
        (∑' m : ℕ, (lowerCharRoot γ lam μ) ^ m / ((m + i + n : ℕ) : ℝ)) +
      charConst γ lam μ * xi *
        (∑ k ∈ Finset.Ico 1 i, ((upperCharRoot γ lam μ)⁻¹) ^ (i - k) / ((k + n : ℕ) : ℝ)) -
      lam * criticalInit n γ lam μ xi * charConst γ lam μ *
        ((upperCharRoot γ lam μ)⁻¹) ^ i := by
  let r₁ := lowerCharRoot γ lam μ; let r₂ := upperCharRoot γ lam μ
  let c := charConst γ lam μ; let aHat := criticalInit n γ lam μ xi
  have hr₁_pos : 0 < r₁ := lowerCharRoot_pos hγ.le hlam hμ
  have hr₁_lt : r₁ < 1 := lowerCharRoot_lt_one hγ hlam.le hμ
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [explicit_form_any_solution hn hγ hlam hμ hsol (j + 1)]
  have hlam_aHat : lam * aHat = xi * ∑' k : ℕ, r₁ ^ (k + 1) / ((k + 1 + n : ℕ) : ℝ) := by
    dsimp [aHat, r₁]
    rw [criticalInit_eq_tsum_tail hn hγ hlam hμ, ← mul_assoc, mul_div_cancel₀ _ hlam.ne']
  let f : ℕ → ℝ := fun k ↦ r₁ ^ (k + 1) / ((k + 1 + n : ℕ) : ℝ)
  have hf_sum : Summable f := summable_lerchPhi_tail hn (abs_lt.mpr ⟨by linarith, hr₁_lt⟩)
  have hf_split := (hf_sum.sum_add_tsum_nat_add j).symm
  have hsum_split : ∑ k ∈ Finset.Ico 1 (j + 1),
        (c * xi / ((k + n : ℕ) : ℝ)) * (-(1 / r₂ ^ (j + 1 - k)) + 1 / r₁ ^ (j + 1 - k)) =
      (∑ k ∈ Finset.Ico 1 (j + 1), (c * xi / ((k + n : ℕ) : ℝ)) * (1 / r₁ ^ (j + 1 - k))) -
        c * xi * ∑ k ∈ Finset.Ico 1 (j + 1), (r₂⁻¹) ^ (j + 1 - k) / ((k + n : ℕ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [one_div (r₂ ^ _), inv_pow]; ring
  have hrange_eq : c * xi * (∑ l ∈ Finset.range j, f l) * (1 / r₁ ^ (j + 1)) =
      ∑ k ∈ Finset.Ico 1 (j + 1), (c * xi / ((k + n : ℕ) : ℝ)) * (1 / r₁ ^ (j + 1 - k)) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_lt : l < j := Finset.mem_range.mp hl
    have hpow : r₁ ^ (l + 1) * (1 / r₁ ^ (j + 1)) = 1 / r₁ ^ (j - l) := by
      have hne := pow_ne_zero (l + 1) hr₁_pos.ne'; have hne' := pow_ne_zero (j - l) hr₁_pos.ne'
      rw [show j + 1 = (j - l) + (l + 1) by omega]; field_simp [hne, hne']
      rw [pow_add, pow_add, pow_one]; ring
    dsimp [f]; rw [show j + 1 - (1 + l) = j - l by omega, Nat.add_comm 1 l, ← hpow]; ring
  have htail_eq : c * xi * (∑' m : ℕ, f (m + j)) * (1 / r₁ ^ (j + 1)) =
      c * xi * ∑' m : ℕ, r₁ ^ m / ((m + (j + 1) + n : ℕ) : ℝ) := by
    rw [mul_assoc, ← tsum_mul_right]; congr 1; refine tsum_congr fun m ↦ ?_
    dsimp [f]; have hne : r₁ ^ (j + 1) ≠ 0 := pow_ne_zero _ hr₁_pos.ne'
    rw [show m + j + 1 = m + (j + 1) by omega, pow_add]; field_simp [hne]
  have hr₁_part : lam * aHat * c * (1 / r₁ ^ (j + 1)) =
      (∑ k ∈ Finset.Ico 1 (j + 1), (c * xi / ((k + n : ℕ) : ℝ)) * (1 / r₁ ^ (j + 1 - k))) +
        c * xi * ∑' m : ℕ, r₁ ^ m / ((m + (j + 1) + n : ℕ) : ℝ) := by
    calc lam * aHat * c * (1 / r₁ ^ (j + 1))
        = c * xi * (∑' k : ℕ, f k) * (1 / r₁ ^ (j + 1)) := by rw [hlam_aHat]; dsimp [f]; ring
      _ = c * xi * (∑ l ∈ Finset.range j, f l) * (1 / r₁ ^ (j + 1)) +
          c * xi * (∑' m : ℕ, f (m + j)) * (1 / r₁ ^ (j + 1)) := by rw [hf_split]; ring
      _ = _ := by rw [hrange_eq, htail_eq]
  have hr₂_pow : 1 / r₂ ^ (j + 1) = (r₂⁻¹) ^ (j + 1) := by rw [one_div, inv_pow]
  dsimp [r₁, r₂, c, aHat] at hr₁_part hr₂_pow hsum_split
  rw [mul_sub, hr₁_part, hr₂_pow, hsum_split]; ring

private lemma summable_mul_pow_of_pos_lt_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Summable (fun j : ℕ ↦ (j : ℝ) * s ^ j) :=
  (summable_pow_mul_geometric_of_norm_lt_one 1
    (r := s) (by rwa [Real.norm_eq_abs, abs_of_pos hs0])).congr fun _ ↦ by rw [pow_one]

/-- At the critical initial value `Papers.arxiv_2204_12136.criticalInit`, the solution to the
affine-rate recurrence decays at rate `O(i⁻¹)` as `i → ∞`. -/
theorem isBigO_inv_of_criticalInit {n : ℕ} {γ lam μ xi : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (hxi : 0 ≤ xi)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi
      (criticalInit n γ lam μ xi) seq) :
    seq =O[atTop] (fun i : ℕ ↦ ((i : ℝ))⁻¹) := by
  let r₁ := lowerCharRoot γ lam μ; let s := (upperCharRoot γ lam μ)⁻¹
  let c := charConst γ lam μ; let aHat := criticalInit n γ lam μ xi
  have hr₁_pos : 0 < r₁ := lowerCharRoot_pos hγ.le hlam hμ
  have hr₁_lt : r₁ < 1 := lowerCharRoot_lt_one hγ hlam.le hμ
  have hr₂_gt : 1 < upperCharRoot γ lam μ := one_lt_upperCharRoot hγ hlam.le hμ
  have hs0 : 0 < s := inv_pos.mpr (lt_trans zero_lt_one hr₂_gt)
  have hs1 : s < 1 := inv_lt_one_of_one_lt₀ hr₂_gt
  have hc_pos : 0 < c := charConst_pos hγ hlam.le hμ.le
  have haHat_nn : 0 ≤ aHat := criticalInit_nonneg hn hγ hlam hμ hxi
  have hsum_r₁ := summable_geometric_of_lt_one hr₁_pos.le hr₁_lt
  have hsum_js := summable_mul_pow_of_pos_lt_one hs0 hs1
  let g : ℕ → ℝ := fun j ↦ s ^ j + (j : ℝ) * s ^ j
  have hsum_g : Summable g := (summable_geometric_of_lt_one hs0.le hs1).add hsum_js
  let C₁ : ℝ := c * xi * (1 - r₁)⁻¹; let C₂ : ℝ := c * xi * ∑' j : ℕ, g j
  let C₃ : ℝ := lam * aHat * c * ∑' j : ℕ, (j : ℝ) * s ^ j
  rw [Asymptotics.isBigO_iff]
  refine ⟨C₁ + C₂ + C₃, Filter.eventually_atTop.mpr ⟨1, fun i hi ↦ ?_⟩⟩
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  have hin_pos : (0 : ℝ) < ((i + n : ℕ) : ℝ) := by positivity
  have hi_le_in : (i : ℝ) ≤ ((i + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right i n
  rw [criticalInit_sol_tail_decomp hn hγ hlam hμ hsol hi]
  let T₁ := c * xi * ∑' m : ℕ, r₁ ^ m / ((m + i + n : ℕ) : ℝ)
  let T₂ := c * xi * ∑ k ∈ Finset.Ico 1 i, s ^ (i - k) / ((k + n : ℕ) : ℝ)
  let T₃ := lam * aHat * c * s ^ i
  change ‖T₁ + T₂ - T₃‖ ≤ (C₁ + C₂ + C₃) * ‖((i : ℝ))⁻¹‖
  have hT₁_nn : 0 ≤ T₁ :=
    mul_nonneg (mul_nonneg hc_pos.le hxi) (tsum_nonneg fun _ ↦ by positivity)
  have hT₂_nn : 0 ≤ T₂ :=
    mul_nonneg (mul_nonneg hc_pos.le hxi) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hT₃_nn : 0 ≤ T₃ := by dsimp [T₃]; positivity
  have hT₁_le : T₁ ≤ C₁ * (i : ℝ)⁻¹ := by
    have htsum_le : (∑' m : ℕ, r₁ ^ m / ((m + i + n : ℕ) : ℝ)) ≤
        (1 - r₁)⁻¹ / ((i + n : ℕ) : ℝ) := by
      rw [div_eq_mul_inv, ← tsum_geometric_of_lt_one hr₁_pos.le hr₁_lt, ← tsum_mul_right]
      refine (summable_lowerCharRoot_shifted hn hγ hlam hμ).tsum_le_tsum (fun m ↦ ?_)
        (hsum_r₁.mul_right _)
      rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left (pow_nonneg hr₁_pos.le m) hin_pos
        (by exact_mod_cast (by omega : i + n ≤ m + i + n))
    have hC₁_nn : 0 ≤ C₁ :=
      mul_nonneg (mul_nonneg hc_pos.le hxi) (inv_nonneg.mpr (sub_nonneg.mpr hr₁_lt.le))
    exact ((mul_le_mul_of_nonneg_left htsum_le (mul_nonneg hc_pos.le hxi)).trans_eq
      (by dsimp [C₁]; ring)).trans
      ((div_le_div_of_nonneg_left hC₁_nn hi_pos hi_le_in).trans_eq (div_eq_mul_inv _ _))
  have hT₂_le : T₂ ≤ C₂ * (i : ℝ)⁻¹ := by
    have hterm_le : ∀ k ∈ Finset.Ico 1 i,
        s ^ (i - k) / ((k + n : ℕ) : ℝ) ≤ g (i - k) / ((i + n : ℕ) : ℝ) := by
      intro k hk; have hk1 := (Finset.mem_Ico.mp hk).1; have hk_lt := (Finset.mem_Ico.mp hk).2
      have hA_one : (1 : ℝ) ≤ ((k + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + n)
      have hA_pos : (0 : ℝ) < ((k + n : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hA_one
      have hAB : ((k + n : ℕ) : ℝ) + ((i - k : ℕ) : ℝ) = ((i + n : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (k + n) + (i - k) = i + n)
      have hid : s ^ (i - k) / ((k + n : ℕ) : ℝ) =
          (s ^ (i - k) + ((i - k : ℕ) : ℝ) * s ^ (i - k) / ((k + n : ℕ) : ℝ)) /
            ((i + n : ℕ) : ℝ) := by
        rw [← hAB]; field_simp [hA_pos.ne', (hAB.symm ▸ hin_pos).ne']
      rw [hid]; refine div_le_div_of_nonneg_right ?_ hin_pos.le; dsimp [g]
      linarith [div_le_self (mul_nonneg (Nat.cast_nonneg (i - k)) (pow_nonneg hs0.le (i - k)))
        hA_one]
    have himg_le : ∑ k ∈ Finset.Ico 1 i, g (i - k) ≤ ∑' j : ℕ, g j := by
      have hinj : Set.InjOn (fun k : ℕ ↦ i - k) (Finset.Ico 1 i : Set ℕ) := by
        intro k₁ hk₁ k₂ hk₂ heq; dsimp at heq
        have := (Finset.mem_Ico.mp hk₁).2; have := (Finset.mem_Ico.mp hk₂).2; omega
      rw [← Finset.sum_image hinj]; exact hsum_g.sum_le_tsum _ fun _ _ ↦ by dsimp [g]; positivity
    have hsum_le : (∑ k ∈ Finset.Ico 1 i, s ^ (i - k) / ((k + n : ℕ) : ℝ)) ≤
        (∑' j : ℕ, g j) / ((i + n : ℕ) : ℝ) :=
      (Finset.sum_le_sum hterm_le).trans ((by simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul] :
        ∑ k ∈ Finset.Ico 1 i, g (i - k) / ((i + n : ℕ) : ℝ) =
          (∑ k ∈ Finset.Ico 1 i, g (i - k)) / ((i + n : ℕ) : ℝ)).trans_le
        (div_le_div_of_nonneg_right himg_le hin_pos.le))
    have hC₂_nn : 0 ≤ C₂ :=
      mul_nonneg (mul_nonneg hc_pos.le hxi) (tsum_nonneg fun _ ↦ by dsimp [g]; positivity)
    exact ((mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hc_pos.le hxi)).trans_eq
      (by dsimp [C₂]; ring)).trans
      ((div_le_div_of_nonneg_left hC₂_nn hi_pos hi_le_in).trans_eq (div_eq_mul_inv _ _))
  have hT₃_le : T₃ ≤ C₃ * (i : ℝ)⁻¹ := by
    have his : (i : ℝ) * s ^ i ≤ ∑' j : ℕ, (j : ℝ) * s ^ j :=
      hsum_js.le_tsum i fun _ _ ↦ by positivity
    have hsi : s ^ i ≤ (∑' j : ℕ, (j : ℝ) * s ^ j) * (i : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hi_pos, mul_comm]; exact his
    exact (mul_le_mul_of_nonneg_left hsi (by positivity)).trans_eq (by dsimp [C₃]; ring)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hi_pos)]
  have habs : |T₁ + T₂ - T₃| ≤ T₁ + T₂ + T₃ := (abs_sub _ _).trans_eq
    (by rw [abs_of_nonneg (add_nonneg hT₁_nn hT₂_nn), abs_of_nonneg hT₃_nn])
  linarith

/-- At the critical initial value `Papers.arxiv_2204_12136.criticalInit`, the solution to the
affine-rate recurrence converges to `0` as `i → ∞`. -/
theorem tendsto_zero_of_criticalInit {n : ℕ} {γ lam μ xi : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (hxi : 0 ≤ xi)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi
      (criticalInit n γ lam μ xi) seq) :
    Tendsto seq atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (isBigO_inv_of_criticalInit hn hγ hlam hμ hxi hsol)
  have htend_inv : Tendsto (fun i : ℕ ↦ C * ‖((i : ℝ))⁻¹‖) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).norm.const_mul C
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hC htend_inv)

/-- Any solution of the affine-rate recurrence with initial value strictly below
`Papers.arxiv_2204_12136.criticalInit` diverges to `-∞`. -/
theorem tendsto_atBot_of_lt_criticalInit {n : ℕ} {γ lam μ xi a : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (hxi : 0 ≤ xi)
    (ha : a < criticalInit n γ lam μ xi)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a seq) :
    Tendsto seq atTop atBot := by
  let aHat := criticalInit n γ lam μ xi; let critSeq := mainRecSeq n γ lam μ xi aHat
  let homSeq := mainRecSeq n γ lam μ 0 (aHat - a)
  have hseq_eq := eq_mainRecSeq_of_isMainRecurrenceSol hlam.ne' hsol
  have hcrit_zero := tendsto_zero_of_criticalInit hn hγ hlam hμ hxi
    (mainRecSeq_isMainRecurrenceSol hlam.ne')
  have hhom_top := (monotone_and_tendsto_atTop_of_xi_zero hn hγ hlam hμ (sub_pos.mpr ha)
    (mainRecSeq_isMainRecurrenceSol hlam.ne')).2
  refine tendsto_atBot.mpr fun B ↦ ?_
  filter_upwards [(tendsto_order.mp hcrit_zero).2 1 zero_lt_one,
    tendsto_atTop.mp hhom_top (1 - B)] with i hi₁ hi₂
  have hdiff : critSeq i - seq i = homSeq i := by
    rw [hseq_eq]; exact mainRecSeq_sub_eq_hom n γ lam μ xi aHat a i
  linarith

/-- Any solution of the affine-rate recurrence with initial value strictly above
`Papers.arxiv_2204_12136.criticalInit` diverges to `+∞`. -/
theorem tendsto_atTop_of_gt_criticalInit {n : ℕ} {γ lam μ xi a : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (hxi : 0 ≤ xi)
    (ha : criticalInit n γ lam μ xi < a)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a seq) :
    Tendsto seq atTop atTop := by
  let aHat := criticalInit n γ lam μ xi; let critSeq := mainRecSeq n γ lam μ xi aHat
  let homSeq := mainRecSeq n γ lam μ 0 (a - aHat)
  have hseq_eq := eq_mainRecSeq_of_isMainRecurrenceSol hlam.ne' hsol
  have hcrit_zero := tendsto_zero_of_criticalInit hn hγ hlam hμ hxi
    (mainRecSeq_isMainRecurrenceSol hlam.ne')
  have hhom_top := (monotone_and_tendsto_atTop_of_xi_zero hn hγ hlam hμ (sub_pos.mpr ha)
    (mainRecSeq_isMainRecurrenceSol hlam.ne')).2
  refine tendsto_atTop.mpr fun B ↦ ?_
  filter_upwards [(tendsto_order.mp hcrit_zero).1 (-1) (by norm_num),
    tendsto_atTop.mp hhom_top (B + 1)] with i hi₁ hi₂
  have hdiff : seq i - critSeq i = homSeq i := by
    rw [hseq_eq]; exact mainRecSeq_sub_eq_hom n γ lam μ xi a aHat i
  linarith

/-- Threshold dichotomy for `xi > 0`: there exists a strictly positive threshold `aHat > 0` below
which solutions diverge to `-∞` and above which solutions diverge to `+∞`. -/
theorem behavior_above_below_threshold {n : ℕ} {γ lam μ xi : ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (hxi : 0 < xi) :
    ∃ aHat > 0, ∀ (a : ℝ) (seq : ℕ → ℝ),
      IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a seq →
        (a < aHat → Tendsto seq atTop atBot) ∧ (aHat < a → Tendsto seq atTop atTop) :=
  ⟨criticalInit n γ lam μ xi, criticalInit_pos hn hγ hlam hμ hxi, fun _ _ hsol ↦
    ⟨fun ha ↦ tendsto_atBot_of_lt_criticalInit hn hγ hlam hμ hxi.le ha hsol,
     fun ha ↦ tendsto_atTop_of_gt_criticalInit hn hγ hlam hμ hxi.le ha hsol⟩⟩

/-- Threshold dichotomy for `xi ≥ 0`: there exists a non-negative threshold `aHat ≥ 0` below
which solutions diverge to `-∞` and above which solutions diverge to `+∞`. -/
theorem behavior_above_below_threshold_nonneg {n : ℕ} {γ lam μ xi : ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (hxi : 0 ≤ xi) :
    ∃ aHat ≥ 0, ∀ (a : ℝ) (seq : ℕ → ℝ),
      IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a seq →
        (a < aHat → Tendsto seq atTop atBot) ∧ (aHat < a → Tendsto seq atTop atTop) :=
  ⟨criticalInit n γ lam μ xi, criticalInit_nonneg hn hγ hlam hμ hxi, fun _ _ hsol ↦
    ⟨fun ha ↦ tendsto_atBot_of_lt_criticalInit hn hγ hlam hμ hxi ha hsol,
     fun ha ↦ tendsto_atTop_of_gt_criticalInit hn hγ hlam hμ hxi ha hsol⟩⟩

private lemma not_tendsto_zero_and_atBot {seq : ℕ → ℝ}
    (h0 : Tendsto seq atTop (𝓝 0)) (hbot : Tendsto seq atTop atBot) : False := by
  obtain ⟨i, hi₁, hi₂⟩ :=
    (((tendsto_order.mp h0).1 (-1) (by norm_num)).and (tendsto_atBot.mp hbot (-1))).exists
  linarith

/-- For `xi > 0`, the trajectory starting at `Papers.arxiv_2204_12136.criticalInit` is strictly
positive for all `i ≥ 1`. -/
theorem minimal_solution_pos {n : ℕ} {γ lam μ xi : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (hxi : 0 < xi)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi
      (criticalInit n γ lam μ xi) seq) :
    ∀ i ≥ 1, 0 < seq i := by
  have htend₀ := tendsto_zero_of_criticalInit hn hγ hlam hμ hxi.le hsol
  have hnonneg : ∀ k : ℕ, 0 ≤ seq k := fun k ↦ by
    by_contra hlt; push Not at hlt
    exact not_tendsto_zero_and_atBot htend₀
      (tendsto_atBot_of_exists_neg hn hγ hlam hμ hxi.le hsol ⟨k, hlt⟩)
  intro i hi; by_contra hle; push Not at hle
  have hrec := hsol.2.2 i hi; rw [le_antisymm hle (hnonneg i), mul_zero] at hrec
  have hlam_i : 0 < affineRate lam n i := by
    rw [affineRate_apply]; exact mul_pos hlam (by positivity)
  have hmu_i : 0 < affineRate μ n i := by rw [affineRate_apply]; exact mul_pos hμ (by positivity)
  have hnext_neg : seq (i + 1) < 0 := by
    by_contra hge; push Not at hge
    linarith [mul_nonneg hlam_i.le hge, mul_nonneg hmu_i.le (hnonneg (i - 1))]
  exact not_tendsto_zero_and_atBot htend₀
    (tendsto_atBot_of_exists_neg hn hγ hlam hμ hxi.le hsol ⟨i + 1, hnext_neg⟩)

/-- For `0 < n` and `γ, lam, μ, xi > 0`, the trajectory with initial value
`Papers.arxiv_2204_12136.criticalInit n γ lam μ xi` is the minimal positive solution of the
affine-rate recurrence and decays as `O(i⁻¹)`. -/
theorem minimal_solution_result {n : ℕ} {γ lam μ xi : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (hxi : 0 < xi)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi
      (criticalInit n γ lam μ xi) seq) :
    IsMinimalPositiveMainSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi seq ∧
      (seq =O[atTop] fun i : ℕ ↦ ((i : ℝ))⁻¹) := by
  refine ⟨?_, isBigO_inv_of_criticalInit hn hγ hlam hμ hxi.le hsol⟩
  rw [isMinimalPositiveMainSol_def]
  refine ⟨hsol.2.1.symm ▸ hsol, minimal_solution_pos hn hγ hlam hμ hxi hsol, ?_⟩
  intro a alt _ halt halt_pos i hi
  have ha_ge : criticalInit n γ lam μ xi ≤ a := by
    by_contra hlt; push Not at hlt
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      (tendsto_atBot.mp (tendsto_atBot_of_lt_criticalInit hn hγ hlam hμ hxi.le hlt halt) 0)
    linarith [halt_pos (max K 1) (le_max_right K 1), hK (max K 1) (le_max_left K 1)]
  rw [eq_mainRecSeq_of_isMainRecurrenceSol hlam.ne' hsol,
    eq_mainRecSeq_of_isMainRecurrenceSol hlam.ne' halt]
  rcases ha_ge.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (mainRecSeq_strictMono_of_pos hn hγ hlam hμ hlt hi).le

private lemma isBounded_range_of_tendsto_zero {seq : ℕ → ℝ} (htend : Tendsto seq atTop (𝓝 0)) :
    Bornology.IsBounded (Set.range seq) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp htend 1 zero_lt_one)
  let B : ℝ := 1 + ∑ j ∈ Finset.range N, |seq j|
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨B, ?_⟩
  rintro _ ⟨i, rfl⟩; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, |seq j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hi : i < N
  · have hle := Finset.single_le_sum (f := fun j ↦ |seq j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hi)
    dsimp [B]; linarith
  · have hlt : |seq i| < 1 := by simpa [Real.dist_eq] using hN i (not_lt.mp hi)
    dsimp [B]; linarith

/-- For `0 < n`, `γ, lam, μ > 0`, and `0 ≤ xi`, a solution of the affine-rate recurrence is
bounded if and only if its second initial value equals
`Papers.arxiv_2204_12136.criticalInit n γ lam μ xi`. -/
theorem isBounded_iff_eq_criticalInit {n : ℕ} {γ lam μ xi a : ℝ} {seq : ℕ → ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) (hxi : 0 ≤ xi)
    (hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi a seq) :
    Bornology.IsBounded (Set.range seq) ↔ a = criticalInit n γ lam μ xi := by
  have hcrit_sol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) xi
      (criticalInit n γ lam μ xi) (mainRecSeq n γ lam μ xi (criticalInit n γ lam μ xi)) :=
    mainRecSeq_isMainRecurrenceSol hlam.ne'
  have hcrit_bdd :=
    isBounded_range_of_tendsto_zero (tendsto_zero_of_criticalInit hn hγ hlam hμ hxi hcrit_sol)
  refine ⟨fun hbdd ↦ eq_of_isBounded_solutions hn hγ hlam hμ hsol hcrit_sol hbdd hcrit_bdd, ?_⟩
  rintro rfl
  exact isBounded_range_of_tendsto_zero (tendsto_zero_of_criticalInit hn hγ hlam hμ hxi hsol)

end MinimalSolution

/-! ### Standing-assumption-compliant source-errata counterexamples -/

section SourceErrata

/-- For `γ, lam, μ > 0`, `Papers.arxiv_2204_12136.charPoly γ lam μ` never admits two distinct
real roots inside `Set.Ioo 0 1` (its larger root always satisfies `1 < upperCharRoot γ lam μ`). -/
theorem no_two_charRoots_in_Ioo_zero_one {γ lam μ : ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) :
    ¬ ∃ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ r₂ ∈ Set.Ioo (0 : ℝ) 1,
      r₁ < r₂ ∧ (charPoly γ lam μ).eval r₁ = 0 ∧ (charPoly γ lam μ).eval r₂ = 0 := by
  rintro ⟨r₁, hr₁, r₂, hr₂, hlt, he₁, he₂⟩
  have hsq := Real.sq_sqrt (charDiscriminant_pos hγ hlam.le hμ.le).le
  have hfac : ∀ z : ℝ, (charPoly γ lam μ).eval z =
      μ * (z - lowerCharRoot γ lam μ) * (z - upperCharRoot γ lam μ) := by
    intro z; rw [eval_charPoly, lowerCharRoot_def, upperCharRoot_def]
    generalize Real.sqrt (charDiscriminant γ lam μ) = s at hsq ⊢
    rw [charDiscriminant_def] at hsq; field_simp [hμ.ne']; ring_nf; rw [hsq]; ring
  have hgt1 : 1 < upperCharRoot γ lam μ := one_lt_upperCharRoot hγ hlam.le hμ
  have hroot_eq : ∀ {r : ℝ}, r < 1 → (charPoly γ lam μ).eval r = 0 →
      r = lowerCharRoot γ lam μ := by
    intro r hr hev; rw [hfac r] at hev
    rcases mul_eq_zero.mp hev with hmul | hsub
    · rcases mul_eq_zero.mp hmul with hμ0 | hsub₁
      · exact False.elim (hμ.ne' hμ0)
      · linarith
    · linarith
  linarith [hroot_eq hr₁.2 he₁, hroot_eq hr₂.2 he₂]

/-- At `xi = 0` under `0 < n` and `γ, lam, μ > 0`, no minimal positive solution exists for the
affine-rate recurrence (scaling any positive initial value by `1 / 2` yields a strictly smaller
positive solution). -/
theorem not_exists_minimalPositiveMainSol_xi_zero {n : ℕ} {γ lam μ : ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) :
    ¬ ∃ seq : ℕ → ℝ,
      IsMinimalPositiveMainSol (affineRate lam n) (affineRate μ n) (affineRate γ n) 0 seq := by
  rintro ⟨seq, hmin⟩; rw [isMinimalPositiveMainSol_def] at hmin; rcases hmin with ⟨_, hpos, hle⟩
  have ha1 : 0 < seq 1 := hpos 1 le_rfl
  let alt := mainRecSeq n γ lam μ 0 (seq 1 / 2)
  have halt_sol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n)
      0 (seq 1 / 2) alt := mainRecSeq_isMainRecurrenceSol hlam.ne'
  have halt_pos : ∀ i ≥ 1, 0 < alt i := fun i hi ↦
    lt_of_lt_of_le (half_pos ha1) (initial_le_of_xi_zero hn hγ hlam hμ (half_pos ha1) halt_sol hi)
  have h1 := hle (seq 1 / 2) alt (half_pos ha1) halt_sol halt_pos 1 le_rfl
  linarith [mainRecSeq_one n γ lam μ 0 (seq 1 / 2)]

/-- At `xi = 0` under `0 < n` and `γ, lam, μ > 0`, there is no positive threshold `aHat > 0` below
which all solutions diverge to `-∞` (every trajectory with `0 < a < aHat` diverges to `+∞`). -/
theorem not_exists_pos_threshold_xi_zero {n : ℕ} {γ lam μ : ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hlam : 0 < lam) (hμ : 0 < μ) :
    ¬ ∃ aHat > 0, ∀ (a : ℝ) (seq : ℕ → ℝ),
      IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n) 0 a seq →
        (a < aHat → Tendsto seq atTop atBot) := by
  rintro ⟨aHat, haHat_pos, hthresh⟩
  let seq := mainRecSeq n γ lam μ 0 (aHat / 2)
  have hsol : IsMainRecurrenceSol (affineRate lam n) (affineRate μ n) (affineRate γ n)
      0 (aHat / 2) seq := mainRecSeq_isMainRecurrenceSol hlam.ne'
  have hbot := hthresh (aHat / 2) seq hsol (half_lt_self haHat_pos)
  have htop := (monotone_and_tendsto_atTop_of_xi_zero hn hγ hlam hμ (half_pos haHat_pos) hsol).2
  obtain ⟨i, hi₁, hi₂⟩ := ((tendsto_atBot.mp hbot 0).and (tendsto_atTop.mp htop 1)).exists
  linarith

/-- Concrete removable-singularity witness at `n = 1`, `γ = lam = μ = xi = 1` and
`a = criticalInit 1 1 1 1 1`: the generating series has exact radius of convergence `R = 1`
(summable for all `|z| < 1` and divergent at `z = 1`), while `r₁ = lowerCharRoot 1 1 1` satisfies
`|r₁| < 1`, `0 < genFun seq r₁`, and annihilates `1 + 1 * r₁ ^ 2 - (1 + 1 + 1) * r₁ = 0`. -/
theorem genFun_criticalInit_removable_singularity :
    let seq := mainRecSeq 1 1 1 1 1 (criticalInit 1 1 1 1 1)
    let r₁ := lowerCharRoot 1 1 1
    (∀ z : ℝ, |z| < 1 → Summable (fun i : ℕ ↦ seq i * z ^ i)) ∧
      ¬ Summable (fun i : ℕ ↦ seq i * (1 : ℝ) ^ i) ∧
      |r₁| < 1 ∧
      0 < genFun seq r₁ ∧
      (1 : ℝ) + 1 * r₁ ^ 2 - (1 + 1 + 1) * r₁ = 0 := by
  intro seq r₁
  have hsol : IsMainRecurrenceSol (affineRate 1 1) (affineRate 1 1) (affineRate 1 1) 1
      (criticalInit 1 1 1 1 1) seq := mainRecSeq_isMainRecurrenceSol one_ne_zero
  have hr₁_pos : 0 < r₁ := lowerCharRoot_pos zero_le_one zero_lt_one zero_lt_one
  have hr₁_lt : r₁ < 1 := lowerCharRoot_lt_one zero_lt_one zero_le_one zero_lt_one
  have hr₁_abs : |r₁| < 1 := abs_lt.mpr ⟨by linarith, hr₁_lt⟩
  have hbdd := (isBounded_iff_eq_criticalInit Nat.one_pos zero_lt_one zero_lt_one zero_lt_one
    zero_le_one hsol).mpr rfl
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hbdd
  have hM_bound : ∀ i : ℕ, |seq i| ≤ max M 0 := fun i ↦
    (by simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨i, rfl⟩ : |seq i| ≤ M).trans
      (le_max_left M 0)
  have hsum_disk : ∀ z : ℝ, |z| < 1 → Summable (fun i : ℕ ↦ seq i * z ^ i) := fun z hz ↦ by
    refine .of_norm_bounded
      ((summable_geometric_of_lt_one (abs_nonneg z) hz).mul_left (max M 0)) fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (hM_bound i) (pow_nonneg (abs_nonneg z) i)
  have hnot_sum_one : ¬ Summable (fun i : ℕ ↦ seq i * (1 : ℝ) ^ i) := by
    intro hsum1
    have hsum_seq : Summable seq := hsum1.congr fun _ ↦ by simp
    let s := (upperCharRoot 1 1 1)⁻¹; let c := charConst 1 1 1; let aHat := criticalInit 1 1 1 1 1
    have hr₂_gt := one_lt_upperCharRoot (γ := 1) (lam := 1) (μ := 1)
      zero_lt_one zero_le_one zero_lt_one
    have hs0 : 0 < s := inv_pos.mpr (lt_trans zero_lt_one hr₂_gt)
    have hs1 : s < 1 := inv_lt_one_of_one_lt₀ hr₂_gt
    have hc_pos : 0 < c := charConst_pos zero_lt_one zero_le_one zero_le_one
    have hsum_T₃ := (summable_geometric_of_lt_one hs0.le hs1).mul_left (1 * aHat * c)
    have hsum_comb : Summable (fun k : ℕ ↦ seq (k + 1) + 1 * aHat * c * s ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr (hsum_seq.add hsum_T₃)
    have hsum_harm : Summable (fun k : ℕ ↦ c * (((k + 2 : ℕ) : ℝ))⁻¹) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum_comb
      have hdecomp := criticalInit_sol_tail_decomp Nat.one_pos zero_lt_one zero_lt_one
        zero_lt_one hsol (by omega : 1 ≤ k + 1)
      have hT₂_nn : 0 ≤ c * 1 *
          ∑ j ∈ Finset.Ico 1 (k + 1), s ^ (k + 1 - j) / ((j + 1 : ℕ) : ℝ) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      have hm0 : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤
          ∑' m : ℕ, r₁ ^ m / ((m + (k + 1) + 1 : ℕ) : ℝ) := by
        simpa [r₁, pow_zero, Nat.zero_add, Nat.add_assoc] using
          (summable_lowerCharRoot_shifted (n := 1) (i := k + 1) Nat.one_pos zero_lt_one
            zero_lt_one zero_lt_one).le_tsum 0 fun _ _ ↦ by positivity
      have hc_le : c * (((k + 2 : ℕ) : ℝ))⁻¹ ≤
          c * 1 * ∑' m : ℕ, r₁ ^ m / ((m + (k + 1) + 1 : ℕ) : ℝ) := by
        rw [mul_one, ← one_div]; exact mul_le_mul_of_nonneg_left hm0 hc_pos.le
      dsimp [c, s, aHat, r₁] at hc_le hT₂_nn ⊢; linarith
    have hsum_inv2 : Summable (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ))⁻¹) :=
      (hsum_harm.mul_left c⁻¹).congr fun _ ↦ by
        rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 2).mp hsum_inv2)
  have hgen_pos : 0 < genFun seq r₁ := by
    rw [genFun_def]
    have hpos_seq := minimal_solution_pos Nat.one_pos zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one hsol
    refine (hsum_disk r₁ hr₁_abs).tsum_pos (fun i ↦ ?_) 1 ?_
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [hsol.1, zero_mul]
      · exact mul_nonneg (hpos_seq i hi).le (pow_nonneg hr₁_pos.le i)
    · rw [pow_one]; exact mul_pos (hpos_seq 1 le_rfl) hr₁_pos
  have hchar_zero : (1 : ℝ) + 1 * r₁ ^ 2 - (1 + 1 + 1) * r₁ = 0 := by
    have hev := eval_charPoly_lowerCharRoot (γ := 1) (lam := 1) (μ := 1)
      zero_le_one zero_le_one zero_lt_one
    rw [eval_charPoly] at hev; dsimp [r₁]; linarith
  exact ⟨hsum_disk, hnot_sum_one, hr₁_abs, hgen_pos, hchar_zero⟩

end SourceErrata

end Papers.arxiv_2204_12136
