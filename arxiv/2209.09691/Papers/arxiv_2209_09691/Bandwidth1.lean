module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Shi, Zhengyi Jiang, Zhongyi Huang, Bo
   Bai, Hanxu Hou, "Two Piggybacking Codes with Flexible Sub-Packetization to Achieve Lower
   Repair Bandwidth", arXiv:2209.09691 (v1), https://arxiv.org/abs/2209.09691. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09691.ParityRepair1
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average Repair Bandwidth Ratio and Optimal Group Count of `C₁(n, k, m, L)`

This module formalizes Section III.C of Shi, Jiang, Huang,
Bai, and Hou (`arXiv:2209.09691v1`), proving the exact double-counting identity for total
single-node repair bandwidth `\sum_{t=0}^{n-1} b(t)`, the bounds `\gamma_{\min}^{\mathrm{all}}`
and `\gamma_{\max}^{\mathrm{all}}` of Lemma 3 when `L ∣ n`, and the asymptotic derivative and
unique global minimum `L^* = \sqrt{(6m^2 - 6m + 1)/(3r - 1)}` of Lemma 4.

## Main declarations

* `Papers.arxiv_2209_09691.totalRepairBandwidth`,
  `Papers.arxiv_2209_09691.totalRepairBandwidth_eq`:
  exact double-counting identity `\sum_{t=0}^{n-1} b(t) = \sum_{\beta=0}^{L-1} (|\Phi_\beta| k
  (\beta + 1) + \sum_{\alpha=0}^{r-2} n_{\alpha+1,\beta+1}^2) + (m - L) n`.
* `Papers.arxiv_2209_09691.avgRepairBandwidthRatio`,
  `Papers.arxiv_2209_09691.gammaMinAll`,
  `Papers.arxiv_2209_09691.gammaMaxAll`,
  `Papers.arxiv_2209_09691.lemma3_bounds`:
  Lemma 3 lower and upper bounds `\gamma_{\min}^{\mathrm{all}} \le \gamma^{\mathrm{all}} \le
  \gamma_{\max}^{\mathrm{all}}` when `L ∣ n`.
* `Papers.arxiv_2209_09691.asymptoticRepairRatio`,
  `Papers.arxiv_2209_09691.optimalGroupParam`,
  `Papers.arxiv_2209_09691.lemma4_tendsto`,
  `Papers.arxiv_2209_09691.lemma4_hasDerivAt`,
  `Papers.arxiv_2209_09691.lemma4_global_min`:
  Lemma 4 asymptotic convergence as `k \to \infty`, exact derivative formula, sign trichotomy,
  and unique global minimum on `(0, \infty)`.

## Source correspondence

* `piggyback-v9.tex`:
  * Section III.C (, , lines 444–518): average repair bandwidth
    ratio bounds and optimal group number `L`.

## Formalization Notes

* Section III.C (`piggyback-v9.tex`, lines 446, 453, 474, 494): line 446 defines the average
  repair bandwidth ratio in prose as dividing by `kr`, whereas line 471 and Lemma 3 divide by
  `mk` (the total number of systematic data symbols in the `n \times m` array); line 474 omits
  the factor `\frac{1}{2}` in front of the ordered-pair sum `\sum_{\alpha_1 \neq \alpha_2}
  (n_{\alpha_1,\beta} - n_{\alpha_2,\beta})^2` (while the unordered-pair sum `v_\beta(r - 1 -
  v_\beta)` in line 488 is exact); and line 453 writes `\gamma_{\max}^{\mathrm{all}} =
  \gamma_{\min}^{\mathrm{all}} + \frac{L(r-1)^2}{4(k+r)mk}` with `(r - 1)^2` instead of
  `(r - 1)` (which remains a valid upper bound since `r - 1 \ge 3 > 1`). Note also that
  `totalRepairBandwidth_eq`, `lemma3_bounds`, and `lemma4_tendsto` hold algebraically on
  `nodeRepairBandwidth` for all `1 \le L < m \le n - k`, while realizing `code1_hasLinearRepair`
  requires `m < n - k \lor 2 \le L` (see `README.md#formalization-notes` §1).
-/

@[expose] public section

namespace Papers.arxiv_2209_09691

/-! ### Double-counting identity for total repair bandwidth -/

section TotalBandwidth

/-- Total single-node repair bandwidth `\sum_{t=0}^{n-1} b(t)` across all `n` nodes of
`\mathcal{C}_1(n, k, m, L)`. -/
noncomputable def totalRepairBandwidth (n k m L : ℕ) (hr : 4 ≤ n - k) (hL1 : 1 ≤ L)
    (hLm : L < m) : ℕ :=
  ∑ t : Fin n, nodeRepairBandwidth n k m L hr hL1 hLm t

/-- Defining equation for `totalRepairBandwidth`. -/
theorem totalRepairBandwidth_def (n k m L : ℕ) (hr : 4 ≤ n - k) (hL1 : 1 ≤ L)
    (hLm : L < m) :
    totalRepairBandwidth n k m L hr hL1 hLm =
      ∑ t : Fin n, nodeRepairBandwidth n k m L hr hL1 hLm t := rfl

/-- Average repair bandwidth ratio `\gamma^{\mathrm{all}} = \frac{\sum_{t=0}^{n-1} b(t)}{n m k}`
of all `n` nodes of `\mathcal{C}_1(n, k, m, L)`. -/
noncomputable def avgRepairBandwidthRatio (n k m L : ℕ) (hr : 4 ≤ n - k) (hL1 : 1 ≤ L)
    (hLm : L < m) : ℝ :=
  (totalRepairBandwidth n k m L hr hL1 hLm : ℝ) / ((n : ℝ) * (m : ℝ) * (k : ℝ))

/-- Lower bound `\gamma_{\min}^{\mathrm{all}}` on `\gamma^{\mathrm{all}}` in `\mathbb{R}` when
`L ∣ n`. -/
noncomputable def gammaMinAll (n k m L : ℕ) : ℝ :=
  let r : ℝ := ((n - k : ℕ) : ℝ)
  ((L : ℝ) + 1) / (2 * (m : ℝ)) +
    (((k : ℝ) + r) * ((m : ℝ) ^ 2 - (m : ℝ) * ((L : ℝ) + 1) +
      ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) / 6)) /
      ((L : ℝ) * (m : ℝ) * (k : ℝ) * (r - 1)) +
    ((m : ℝ) - (L : ℝ)) / ((k : ℝ) * (m : ℝ))

/-- Upper bound `\gamma_{\max}^{\mathrm{all}}` on `\gamma^{\mathrm{all}}` in `\mathbb{R}` when
`L ∣ n`. -/
noncomputable def gammaMaxAll (n k m L : ℕ) : ℝ :=
  let r : ℝ := ((n - k : ℕ) : ℝ)
  gammaMinAll n k m L + (L : ℝ) * (r - 1) ^ 2 / (4 * ((k : ℝ) + r) * (m : ℝ) * (k : ℝ))

/-- Asymptotic average repair bandwidth ratio `\gamma_\infty^{\mathrm{all}}(L)` as
`k \to \infty`. -/
noncomputable def asymptoticRepairRatio (m r : ℕ) (L : ℝ) : ℝ :=
  (L + 1) / (2 * (m : ℝ)) +
    ((m : ℝ) ^ 2 - (m : ℝ) * (L + 1) + (L + 1) * (2 * L + 1) / 6) /
      (L * (m : ℝ) * ((r : ℝ) - 1))

/-- Defining equation for `asymptoticRepairRatio`. -/
theorem asymptoticRepairRatio_def (m r : ℕ) (L : ℝ) :
    asymptoticRepairRatio m r L =
      (L + 1) / (2 * (m : ℝ)) +
        ((m : ℝ) ^ 2 - (m : ℝ) * (L + 1) + (L + 1) * (2 * L + 1) / 6) /
          (L * (m : ℝ) * ((r : ℝ) - 1)) := rfl

/-- Optimal real group parameter `L^* = \sqrt{\frac{6m^2 - 6m + 1}{3r - 1}}` minimizing
`asymptoticRepairRatio m r`. -/
noncomputable def optimalGroupParam (m r : ℕ) : ℝ :=
  Real.sqrt ((6 * (m : ℝ) ^ 2 - 6 * (m : ℝ) + 1) / (3 * (r : ℝ) - 1))

/-- Defining equation for `optimalGroupParam`. -/
theorem optimalGroupParam_def (m r : ℕ) :
    optimalGroupParam m r =
      Real.sqrt ((6 * (m : ℝ) ^ 2 - 6 * (m : ℝ) + 1) / (3 * (r : ℝ) - 1)) := rfl

end TotalBandwidth

/-! ### Asymptotic convergence, derivative, and global minimum -/

section Lemma4

/-- Closed-form Laurent decomposition of `asymptoticRepairRatio m r L` for `L ≠ 0`, `r ≠ 1`. -/
lemma asymptoticRepairRatio_eq_laurent {m r : ℕ} {L : ℝ} (hL : L ≠ 0) (hr : (r : ℝ) - 1 ≠ 0) :
    asymptoticRepairRatio m r L =
      ((3 * (r : ℝ) - 1) * L + (3 * (r : ℝ) - 6 * (m : ℝ)) +
        (6 * (m : ℝ) ^ 2 - 6 * (m : ℝ) + 1) * L⁻¹) / (6 * (m : ℝ) * ((r : ℝ) - 1)) := by
  dsimp [asymptoticRepairRatio]
  by_cases hm : (m : ℝ) = 0
  · simp [hm]
  · field_simp [hm, hr, hL]
    ring

/-- Exact derivative of `asymptoticRepairRatio m r` at any `L > 0` for `2 ≤ m`, `4 ≤ r`. -/
theorem lemma4_hasDerivAt {m r : ℕ} (hm : 2 ≤ m) (hr : 4 ≤ r) {L : ℝ} (hL : 0 < L) :
    HasDerivAt (asymptoticRepairRatio m r)
      (((3 * (r : ℝ) - 1) * L ^ 2 - (6 * (m : ℝ) ^ 2 - 6 * (m : ℝ) + 1)) /
        (6 * (m : ℝ) * ((r : ℝ) - 1) * L ^ 2)) L := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hr_sub : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
    linarith
  have hL_ne : L ≠ 0 := ne_of_gt hL
  let A : ℝ := 3 * (r : ℝ) - 1
  let B : ℝ := 6 * (m : ℝ) ^ 2 - 6 * (m : ℝ) + 1
  let C : ℝ := 3 * (r : ℝ) - 6 * (m : ℝ)
  let D : ℝ := 6 * (m : ℝ) * ((r : ℝ) - 1)
  have hD_ne : D ≠ 0 := by positivity
  have hd_id : HasDerivAt (fun x : ℝ ↦ x) 1 L := hasDerivAt_id L
  have hd_inv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(L ^ 2)⁻¹) L := hasDerivAt_inv hL_ne
  have hd_num : HasDerivAt (fun x : ℝ ↦ A * x + C + B * x⁻¹)
      (A * 1 + 0 + B * (-(L ^ 2)⁻¹)) L :=
    ((hd_id.const_mul A).add (hasDerivAt_const L C)).add (hd_inv.const_mul B)
  have hd_div : HasDerivAt (fun x : ℝ ↦ (A * x + C + B * x⁻¹) / D)
      ((A * 1 + 0 + B * (-(L ^ 2)⁻¹)) / D) L :=
    hd_num.div_const D
  have hcongr : (fun x : ℝ ↦ (A * x + C + B * x⁻¹) / D) =ᶠ[nhds L]
      asymptoticRepairRatio m r := by
    filter_upwards [eventually_ne_nhds hL_ne] with x hx
    exact (asymptoticRepairRatio_eq_laurent hx hr_sub.ne').symm
  refine (hd_div.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  dsimp [A, B, D]
  field_simp [hL_ne, hm_pos.ne', hr_sub.ne']
  ring

/-- Sign trichotomy for the derivative of `asymptoticRepairRatio m r` at `L > 0`. -/
theorem lemma4_deriv_sign {m r : ℕ} (hm : 2 ≤ m) (hr : 4 ≤ r) {L : ℝ} (hL : 0 < L) :
    let d := ((3 * (r : ℝ) - 1) * L ^ 2 - (6 * (m : ℝ) ^ 2 - 6 * (m : ℝ) + 1)) /
      (6 * (m : ℝ) * ((r : ℝ) - 1) * L ^ 2)
    (optimalGroupParam m r < L → 0 < d) ∧
    (L < optimalGroupParam m r → d < 0) ∧
    (L = optimalGroupParam m r → d = 0) := by
  dsimp only
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hr_sub : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
    linarith
  have hA_pos : (0 : ℝ) < 3 * (r : ℝ) - 1 := by linarith
  have hB_pos : (0 : ℝ) < 6 * (m : ℝ) ^ 2 - 6 * (m : ℝ) + 1 := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hden_pos : (0 : ℝ) < 6 * (m : ℝ) * ((r : ℝ) - 1) * L ^ 2 := by positivity
  have hsq : optimalGroupParam m r ^ 2 =
      (6 * (m : ℝ) ^ 2 - 6 * (m : ℝ) + 1) / (3 * (r : ℝ) - 1) := by
    dsimp [optimalGroupParam]
    exact Real.sq_sqrt (by positivity)
  have hB_eq : 6 * (m : ℝ) ^ 2 - 6 * (m : ℝ) + 1 =
      (3 * (r : ℝ) - 1) * optimalGroupParam m r ^ 2 := by
    rw [hsq]
    field_simp [hA_pos.ne']
  have hopt_nn : 0 ≤ optimalGroupParam m r := Real.sqrt_nonneg _
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · have hsq_lt : optimalGroupParam m r ^ 2 < L ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_nonneg hopt_nn, abs_of_pos hL]
      exact hgt)
    have hnum_pos : (0 : ℝ) < (3 * (r : ℝ) - 1) * L ^ 2 - (6 * (m : ℝ) ^ 2 - 6 * (m : ℝ) + 1) := by
      rw [hB_eq]
      nlinarith
    exact div_pos hnum_pos hden_pos
  · have hsq_lt : L ^ 2 < optimalGroupParam m r ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_pos hL, abs_of_nonneg hopt_nn]
      exact hlt)
    have hnum_neg : (3 * (r : ℝ) - 1) * L ^ 2 - (6 * (m : ℝ) ^ 2 - 6 * (m : ℝ) + 1) < 0 := by
      rw [hB_eq]
      nlinarith
    exact div_neg_of_neg_of_pos hnum_neg hden_pos
  · rw [heq, hB_eq, sub_self, zero_div]

/-- Exact excess identity and unique global minimum of `asymptoticRepairRatio m r` on `(0, \infty)`
at `optimalGroupParam m r`. -/
theorem lemma4_global_min {m r : ℕ} (hm : 2 ≤ m) (hr : 4 ≤ r) {L : ℝ} (hL : 0 < L) :
    asymptoticRepairRatio m r L - asymptoticRepairRatio m r (optimalGroupParam m r) =
      ((3 * (r : ℝ) - 1) * (L - optimalGroupParam m r) ^ 2) /
        (6 * (m : ℝ) * ((r : ℝ) - 1) * L) ∧
    asymptoticRepairRatio m r (optimalGroupParam m r) ≤ asymptoticRepairRatio m r L ∧
    (asymptoticRepairRatio m r L = asymptoticRepairRatio m r (optimalGroupParam m r) ↔
      L = optimalGroupParam m r) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hr_sub : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
    linarith
  have hA_pos : (0 : ℝ) < 3 * (r : ℝ) - 1 := by linarith
  have hB_pos : (0 : ℝ) < 6 * (m : ℝ) ^ 2 - 6 * (m : ℝ) + 1 := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hopt_pos : 0 < optimalGroupParam m r := Real.sqrt_pos.mpr (by positivity)
  have hsq : optimalGroupParam m r ^ 2 =
      (6 * (m : ℝ) ^ 2 - 6 * (m : ℝ) + 1) / (3 * (r : ℝ) - 1) := by
    dsimp [optimalGroupParam]
    exact Real.sq_sqrt (by positivity)
  have hB_eq : 6 * (m : ℝ) ^ 2 - 6 * (m : ℝ) + 1 =
      (3 * (r : ℝ) - 1) * optimalGroupParam m r ^ 2 := by
    rw [hsq]
    field_simp [hA_pos.ne']
  have hexcess : asymptoticRepairRatio m r L - asymptoticRepairRatio m r (optimalGroupParam m r) =
      ((3 * (r : ℝ) - 1) * (L - optimalGroupParam m r) ^ 2) /
        (6 * (m : ℝ) * ((r : ℝ) - 1) * L) := by
    rw [asymptoticRepairRatio_eq_laurent hL.ne' hr_sub.ne',
      asymptoticRepairRatio_eq_laurent hopt_pos.ne' hr_sub.ne', hB_eq]
    field_simp [hL.ne', hopt_pos.ne', hm_pos.ne', hr_sub.ne']
    ring
  have hden_pos : (0 : ℝ) < 6 * (m : ℝ) * ((r : ℝ) - 1) * L := by positivity
  refine ⟨hexcess, ?_, ?_⟩
  · have hnn : 0 ≤ ((3 * (r : ℝ) - 1) * (L - optimalGroupParam m r) ^ 2) /
        (6 * (m : ℝ) * ((r : ℝ) - 1) * L) := by positivity
    linarith
  · constructor
    · intro heq
      have hzero : ((3 * (r : ℝ) - 1) * (L - optimalGroupParam m r) ^ 2) /
          (6 * (m : ℝ) * ((r : ℝ) - 1) * L) = 0 := by
        linarith
      rw [div_eq_zero_iff] at hzero
      rcases hzero with hnum | hden
      · rw [mul_eq_zero] at hnum
        rcases hnum with hA | hsq0
        · linarith
        · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      · linarith
    · intro heq
      rw [heq]

private lemma sum_fin_succ_real (L : ℕ) :
    (∑ β : Fin L, ((β.1 : ℝ) + 1)) = (L : ℝ) * ((L : ℝ) + 1) / 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private lemma sum_fin_sub_sq_real (m : ℕ) :
    ∀ L : ℕ, L ≤ m →
      (∑ β : Fin L, (((m - (β.1 + 1) : ℕ) : ℝ) ^ 2)) =
        (L : ℝ) * ((m : ℝ) ^ 2 - (m : ℝ) * ((L : ℝ) + 1) +
          ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) / 6) := by
  intro L hLm
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le hLm)]
    have hsub : ((m - (L + 1) : ℕ) : ℝ) = (m : ℝ) - ((L : ℝ) + 1) := by
      rw [Nat.cast_sub hLm, Nat.cast_add, Nat.cast_one]
    rw [hsub, Nat.cast_add, Nat.cast_one]
    ring

private lemma card_fin_lt (d r : ℕ) (hr : r ≤ d) :
    (Finset.univ.filter (fun α : Fin d ↦ α.1 < r)).card = r := by
  have heq : Finset.univ.filter (fun α : Fin d ↦ α.1 < r) =
      (Finset.univ : Finset (Fin r)).map
        ⟨fun i ↦ ⟨i.1, i.2.trans_le hr⟩, fun i j h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hlt
      exact ⟨⟨α.1, hlt⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.2
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_fin_not_lt (d r : ℕ) (hr : r ≤ d) :
    (Finset.univ.filter (fun α : Fin d ↦ ¬ α.1 < r)).card = d - r := by
  have hpart : (Finset.univ.filter (fun α : Fin d ↦ α.1 < r)).card +
      (Finset.univ.filter (fun α : Fin d ↦ ¬ α.1 < r)).card = d := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ x : Fin d, (if x.1 < r then (1 : ℕ) else 0) + (if ¬ x.1 < r then 1 else 0) = 1 := by
      intro x
      split_ifs <;> omega
    simp_rw [h1]
    simp
  rw [card_fin_lt d r hr] at hpart
  omega

private lemma sum_div_sq_eq (M w d : ℕ) (hd : 0 < d) (hMw : d ≤ M * w) :
    d * (∑ α : Fin d, ((M * w - (α.1 + 1)) / d + 1) ^ 2) =
      (M * w) ^ 2 + (M * w % d) * (d - M * w % d) := by
  let q := (M * w) / d
  let r := (M * w) % d
  have hr_lt : r < d := Nat.mod_lt _ hd
  have hq_pos : 1 ≤ q := Nat.div_pos hMw hd
  have hdm : q * d + r = M * w := by
    dsimp [q, r]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod (M * w) d
  have hterm : ∀ α : Fin d,
      ((M * w - (α.1 + 1)) / d + 1) ^ 2 = if α.1 < r then (q + 1) ^ 2 else q ^ 2 := by
    intro α
    have hα : α.1 < d := α.2
    split_ifs with hlt
    · have hsub : M * w - (α.1 + 1) = (r - (α.1 + 1)) + q * d := by omega
      have hrem : r - (α.1 + 1) < d := by omega
      rw [hsub, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hrem, zero_add]
    · have hsub : M * w - (α.1 + 1) = (d + r - (α.1 + 1)) + (q - 1) * d := by
        have hqmul : (q - 1) * d + d = q * d := by
          have : q = (q - 1) + 1 := (Nat.sub_add_cancel hq_pos).symm
          conv_rhs => rw [this]
          ring
        omega
      have hrem : d + r - (α.1 + 1) < d := by omega
      rw [hsub, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hrem, zero_add,
        Nat.sub_add_cancel hq_pos]
  have hsum : (∑ α : Fin d, ((M * w - (α.1 + 1)) / d + 1) ^ 2) =
      r * (q + 1) ^ 2 + (d - r) * q ^ 2 := by
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, card_fin_lt d r hr_lt.le,
      card_fin_not_lt d r hr_lt.le, smul_eq_mul, smul_eq_mul]
  rw [hsum]
  have hr_le : r ≤ d := hr_lt.le
  have hnat_eq : (d * (r * (q + 1) ^ 2 + (d - r) * q ^ 2) : ℕ) = (M * w) ^ 2 + r * (d - r) := by
    zify [hr_le]
    have hdmZ : (M : ℤ) * (w : ℤ) = (q : ℤ) * (d : ℤ) + (r : ℤ) := by exact_mod_cast hdm.symm
    rw [hdmZ]
    ring
  exact hnat_eq

private lemma piggyback1Cells_nodup {n k m L : ℕ}
    (hr : 4 ≤ n - k) (hmr : m ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m) (hnL : n - k ≤ n / L)
    (α : Fin (n - k - 1)) (β : Fin L) :
    (piggyback1Cells n k m L (by omega) α β).Nodup :=
  (nodup_row_piggyback1Cells hr hmr hL1 hLm hnL α β).of_map Prod.fst

private lemma mem_piggyback1Cells_iff {n k m L : ℕ}
    (hr : 4 ≤ n - k) (hmr : m ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m) (hnL : n - k ≤ n / L)
    (α : Fin (n - k - 1)) (β : Fin L) (t : Fin n) (y : Fin m) :
    (t, y) ∈ piggyback1Cells n k m L (by omega) α β ↔
      if t.1 < k then
        ∃ hy : y.1 < m - ((phiPartOf hL1 t).1 + 1),
          β = phiPartOf hL1 t ∧ α = dataPiggybackIdx n k m L hr hL1 t ⟨y.1, hy⟩
      else
        ∃ hy : y.1 < m - L,
          β = ⟨L - 1, Nat.sub_lt hL1 Nat.one_pos⟩ ∧
          α = parityPiggybackIdx n k m L hr
            ⟨(t.1 - k) % (n - k), Nat.mod_lt _ (by omega)⟩ ⟨y.1, hy⟩ := by
  have hd : 0 < n - k - 1 := by omega
  have hk_le : k ≤ n := by omega
  constructor
  · intro hmem
    rw [piggyback1Cells_def] at hmem
    split_ifs at hmem with hlt
    · rw [piggyback1CellsLt_def, List.mem_map] at hmem
      rcases hmem with ⟨ℓ, _, hpair⟩
      let w := m - (β.1 + 1)
      have hw : 0 < w := by omega
      let idx := ℓ.1 * (n - k - 1) + α.1
      have hidx_lt : idx < phiSize n L β * w :=
        (active_protect_idx_bound hr hL1 hLm hnL α β ℓ).1 hlt
      have hdiv_lt : idx / w < phiSize n L β :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx_lt)
      have hrow_n : phiOffset n L β.1 + idx / w < n :=
        Nat.lt_of_lt_of_le (by rw [phiOffset_succ]; exact Nat.add_lt_add_left hdiv_lt _)
          (phiOffset_le_self n hL1 β.2)
      have hcol_m : idx % w < m := (Nat.mod_lt idx hw).trans_le (Nat.sub_le _ _)
      have ht_val : t.1 = phiOffset n L β.1 + idx / w := by
        have := congrArg (fun p : Fin n × Fin m ↦ p.1.1) hpair
        dsimp at this
        rw [Nat.mod_eq_of_lt hrow_n] at this
        exact this.symm
      have hy_val : y.1 = idx % w := by
        have := congrArg (fun p : Fin n × Fin m ↦ p.2.1) hpair
        dsimp at this
        rw [Nat.mod_eq_of_lt hcol_m] at this
        exact this.symm
      have ht_mem : t ∈ phiSet n L β := by
        rw [mem_phiSet_iff, phiOffset_succ, ht_val]
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hdiv_lt _⟩
      have ht_lt_k : t.1 < k := by
        have h1 := lt_of_mem_phiSet_of_lt_last hL1 hnL hlt ht_mem
        omega
      have hβ_eq : β = phiPartOf hL1 t := (phiPartOf_eq_of_mem hL1 ht_mem).symm
      have hy_lt : y.1 < m - ((phiPartOf hL1 t).1 + 1) := by
        rw [← hβ_eq, hy_val]
        exact Nat.mod_lt idx hw
      split_ifs
      refine ⟨hy_lt, hβ_eq, ?_⟩
      ext
      rw [dataPiggybackIdx_def]
      dsimp only
      split_ifs with h_lt2
      · let ℓ₀ := localIndexOf (mem_phiSet_phiPartOf hL1 t)
        have hoff := offset_add_localIndexOf (mem_phiSet_phiPartOf hL1 t)
        have hphi_eq : phiOffset n L β.1 = phiOffset n L (phiPartOf hL1 t).1 :=
          congrArg (fun b : Fin L ↦ phiOffset n L b.1) hβ_eq
        have hdiv_eq : idx / w = ℓ₀.1 := by omega
        have hw_eq : w = m - ((phiPartOf hL1 t).1 + 1) :=
          congrArg (fun b : Fin L ↦ m - (b.1 + 1)) hβ_eq
        have hdm : idx = ℓ₀.1 * (m - ((phiPartOf hL1 t).1 + 1)) + y.1 := by
          have := Nat.div_add_mod idx w
          rw [hdiv_eq, ← hy_val, hw_eq] at this
          linarith
        have hmod_idx : idx % (n - k - 1) = α.1 := by
          dsimp [idx]
          rw [Nat.mul_comm ℓ.1 (n - k - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt α.2]
        rw [← hmod_idx]
        exact congrArg (· % (n - k - 1)) hdm
      · exact absurd (hβ_eq ▸ hlt) h_lt2
    · have hβ_last : β = ⟨L - 1, Nat.sub_lt hL1 Nat.one_pos⟩ := by
        ext; dsimp; have := β.2; omega
      rw [List.mem_append] at hmem
      rcases hmem with hprot | hpar
      · rw [piggyback1ProtectCellsLast_def, List.mem_map] at hprot
        rcases hprot with ⟨ℓ, hℓ, hpair⟩
        have hpos : (1 : ℤ) ≤ ((ℓ.1 * (n - k - 1) + (α.1 + 1) : ℕ) : ℤ) -
            ((((m - L) * (n - k)) % (n - k - 1) : ℕ) : ℤ) :=
          of_decide_eq_true (List.mem_filter.mp hℓ).2
        let c := ((m - L) * (n - k)) % (n - k - 1)
        let idx := ℓ.1 * (n - k - 1) + α.1 - c
        let w := m - L
        have hw : 0 < w := by omega
        have hidx_lt : idx < (phiSize n L β - (n - k)) * w :=
          (active_protect_idx_bound hr hL1 hLm hnL α β ℓ).2 hlt hpos
        have hdiv_lt : idx / w < phiSize n L β - (n - k) :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx_lt)
        have hphi_ge : n - k ≤ phiSize n L β := by
          have hdiv : n / L ≤ phiSize n L β := by
            simp only [phiSize_def]
            split_ifs <;> omega
          exact hnL.trans hdiv
        have hlast_off : phiOffset n L β.1 + phiSize n L β = n := by
          rw [← phiOffset_succ, hβ_last]
          dsimp
          rw [Nat.sub_add_cancel hL1, phiOffset_last n hL1]
        have hrow_n : phiOffset n L β.1 + idx / w < n := by
          have h1 : phiOffset n L β.1 + idx / w < phiOffset n L β.1 + phiSize n L β :=
            Nat.add_lt_add_left (by omega : idx / w < phiSize n L β) _
          omega
        have hcol_m : idx % w < m := (Nat.mod_lt idx hw).trans_le (Nat.sub_le _ _)
        have ht_val : t.1 = phiOffset n L β.1 + idx / w := by
          have := congrArg (fun p : Fin n × Fin m ↦ p.1.1) hpair
          dsimp at this
          rw [Nat.mod_eq_of_lt hrow_n] at this
          exact this.symm
        have hy_val : y.1 = idx % w := by
          have := congrArg (fun p : Fin n × Fin m ↦ p.2.1) hpair
          dsimp at this
          rw [Nat.mod_eq_of_lt hcol_m] at this
          exact this.symm
        have ht_lt_k : t.1 < k := by omega
        have ht_mem : t ∈ phiSet n L β := by
          rw [mem_phiSet_iff, phiOffset_succ, ht_val]
          exact ⟨Nat.le_add_right _ _,
            Nat.add_lt_add_left (by omega : idx / w < phiSize n L β) _⟩
        have hβ_eq : β = phiPartOf hL1 t := (phiPartOf_eq_of_mem hL1 ht_mem).symm
        have hy_lt : y.1 < m - ((phiPartOf hL1 t).1 + 1) := by
          rw [← hβ_eq, hβ_last]
          dsimp
          rw [hy_val]
          have : m - (L - 1 + 1) = w := by dsimp [w]; omega
          rw [this]
          exact Nat.mod_lt idx hw
        split_ifs
        refine ⟨hy_lt, hβ_eq, ?_⟩
        ext
        rw [dataPiggybackIdx_def]
        dsimp only
        split_ifs with h_lt2
        · exact absurd (hβ_eq ▸ h_lt2) hlt
        · let ℓ₀ := localIndexOf (mem_phiSet_phiPartOf hL1 t)
          have hoff := offset_add_localIndexOf (mem_phiSet_phiPartOf hL1 t)
          have hphi_eq : phiOffset n L β.1 = phiOffset n L (phiPartOf hL1 t).1 :=
            congrArg (fun b : Fin L ↦ phiOffset n L b.1) hβ_eq
          have hdiv_eq : idx / w = ℓ₀.1 := by omega
          have hc_le : c ≤ ℓ.1 * (n - k - 1) + α.1 := by omega
          have hmul_comm : (m - L) * ℓ₀.1 = ℓ₀.1 * (m - L) := Nat.mul_comm _ _
          have hdm : ℓ.1 * (n - k - 1) + α.1 = ℓ₀.1 * (m - L) + y.1 + c := by
            have := Nat.div_add_mod idx w
            rw [hdiv_eq, ← hy_val] at this
            dsimp [idx, w] at this
            omega
          have hmod_idx : (ℓ.1 * (n - k - 1) + α.1) % (n - k - 1) = α.1 := by
            rw [Nat.mul_comm ℓ.1 (n - k - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt α.2]
          rw [← hmod_idx]
          exact congrArg (· % (n - k - 1)) hdm
      · rw [piggyback1ParityCellsLast_def, List.mem_map] at hpar
        rcases hpar with ⟨⟨x, y'⟩, hxy, hpair⟩
        have hcond : x.1 + y'.1 = α.1 ∨ x.1 + y'.1 + 1 = α.1 + (n - k) :=
          of_decide_eq_true (List.mem_filter.mp hxy).2
        have hx_n : k + x.1 < n := by omega
        have hy_m : y'.1 < m := by have := y'.2; omega
        have ht_val : t.1 = k + x.1 := by
          have := congrArg (fun p : Fin n × Fin m ↦ p.1.1) hpair
          dsimp at this
          rw [Nat.mod_eq_of_lt hx_n] at this
          exact this.symm
        have hy_val : y.1 = y'.1 := by
          have := congrArg (fun p : Fin n × Fin m ↦ p.2.1) hpair
          dsimp at this
          rw [Nat.mod_eq_of_lt hy_m] at this
          exact this.symm
        have ht_not : ¬ t.1 < k := by omega
        split_ifs
        refine ⟨hy_val ▸ y'.2, hβ_last, ?_⟩
        ext
        rw [parityPiggybackIdx_def]
        dsimp only
        rw [Nat.mod_eq_of_lt (by omega : t.1 - k < n - k)]
        have hx_eq : t.1 - k = x.1 := by omega
        rw [hx_eq, hy_val]
        rcases hcond with h1 | h2
        · rw [h1, Nat.mod_eq_of_lt α.2]
        · have h2' : x.1 + y'.1 = α.1 + (n - k - 1) := by omega
          rw [h2', Nat.add_mod_right, Nat.mod_eq_of_lt α.2]
  · intro h
    split_ifs at h with ht
    · rcases h with ⟨hy, rfl, rfl⟩
      exact mem_piggyback1Cells_of_data hr hL1 hLm hnL t ht ⟨y.1, hy⟩
    · rcases h with ⟨hy, rfl, rfl⟩
      let x₀ : Fin (n - k) := ⟨(t.1 - k) % (n - k), Nat.mod_lt _ (by omega)⟩
      have hm := mem_piggyback1Cells_of_parity hr hmr hL1 hLm x₀ ⟨y.1, hy⟩
      have ht_eq : (⟨k + x₀.1, by omega⟩ : Fin n) = t := by
        ext
        dsimp [x₀]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rwa [ht_eq] at hm

private lemma sum_phiSize_mul_succ {n L : ℕ} (hL1 : 1 ≤ L) :
    (∑ t : Fin n, ((phiPartOf hL1 t).1 + 1)) =
      ∑ β : Fin L, phiSize n L β * (β.1 + 1) := by
  let e : (β : Fin L) × Fin (phiSize n L β) → Fin n :=
    fun p ↦ ⟨phiOffset n L p.1.1 + p.2.1, phiOffset_add_lt_self n p.1 p.2⟩
  have he_bij : Function.Bijective e := by
    refine ⟨?_, ?_⟩
    · rintro ⟨b₁, ℓ₁⟩ ⟨b₂, ℓ₂⟩ heq
      have h1 : e ⟨b₁, ℓ₁⟩ ∈ phiSet n L b₁ := by
        rw [mem_phiSet_iff, phiOffset_succ]
        exact ⟨Nat.le_add_right _ _, by dsimp [e]; omega⟩
      have h2 : e ⟨b₁, ℓ₁⟩ ∈ phiSet n L b₂ := by
        rw [heq, mem_phiSet_iff, phiOffset_succ]
        exact ⟨Nat.le_add_right _ _, by dsimp [e]; omega⟩
      have hb : b₁ = b₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (phiSet_disjoint n L hne) h1 h2
      subst hb
      have hv := congrArg Fin.val heq
      dsimp [e] at hv
      exact Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq (Fin.ext (by omega))⟩
    · intro t
      let b := phiPartOf hL1 t
      have ht_mem : t ∈ phiSet n L b := mem_phiSet_phiPartOf hL1 t
      refine ⟨⟨b, localIndexOf ht_mem⟩, ?_⟩
      ext
      exact offset_add_localIndexOf ht_mem
  rw [← Fintype.sum_bijective e he_bij
    (fun p ↦ p.1.1 + 1) (fun t ↦ (phiPartOf hL1 t).1 + 1) (fun ⟨b, ℓ⟩ ↦ ?_)]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · have hm : e ⟨b, ℓ⟩ ∈ phiSet n L b := by
      rw [mem_phiSet_iff, phiOffset_succ]
      exact ⟨Nat.le_add_right _ _, by dsimp [e]; omega⟩
    rw [phiPartOf_eq_of_mem hL1 hm]

/-- Exact double-counting identity for total single-node repair bandwidth `\sum_{t=0}^{n-1} b(t)`
across all `n` nodes of `\mathcal{C}_1(n, k, m, L)`. -/
theorem totalRepairBandwidth_eq {n k m L : ℕ}
    (hr : 4 ≤ n - k) (hmr : m ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m) (hnL : n - k ≤ n / L) :
    totalRepairBandwidth n k m L hr hL1 hLm =
      (∑ β : Fin L, (phiSize n L β * k * (β.1 + 1) +
        ∑ α : Fin (n - k - 1), (piggyback1TermCount n k m L α β) ^ 2)) +
      (m - L) * n := by
  have hk_le : k ≤ n := by omega
  let βL : Fin L := ⟨L - 1, Nat.sub_lt hL1 Nat.one_pos⟩
  let dataLinear := ∑ t : Fin k, k * ((phiPartOf hL1 ⟨t.1, t.2.trans_le hk_le⟩).1 + 1)
  let dataPiggy := ∑ t : Fin k,
    ∑ y : Fin (m - ((phiPartOf hL1 ⟨t.1, t.2.trans_le hk_le⟩).1 + 1)),
      piggyback1TermCount n k m L
        (dataPiggybackIdx n k m L hr hL1 ⟨t.1, t.2.trans_le hk_le⟩ y)
        (phiPartOf hL1 ⟨t.1, t.2.trans_le hk_le⟩)
  let parityStep2 := ∑ x : Fin (n - k),
    ∑ y : Fin (m - L),
      piggyback1TermCount n k m L
        (parityPiggybackIdx n k m L hr ⟨(k + x.1 - k) % (n - k), Nat.mod_lt _ (by omega)⟩ y) βL
  let parityStep3 := ∑ x : Fin (n - k),
    if k + x.1 = k then 0
    else ∑ β : Fin L, (step3Cells n k m L (by omega)
      (parityAlpha0 n k hr ⟨k + x.1, by omega⟩) β).length
  have hsplit : totalRepairBandwidth n k m L hr hL1 hLm =
      (dataLinear + (n - k) * (k * L)) + (dataPiggy + parityStep2) + parityStep3 := by
    rw [totalRepairBandwidth_def]
    simp_rw [nodeRepairBandwidth_def]
    rw [Finset.sum_ite]
    have hdata_part : (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < k),
        dataRepairBandwidth n k m L hr hL1 t) = dataLinear + dataPiggy := by
      have hbij : (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < k),
          dataRepairBandwidth n k m L hr hL1 t) =
          ∑ t : Fin k, dataRepairBandwidth n k m L hr hL1 ⟨t.1, t.2.trans_le hk_le⟩ := by
        symm
        refine Finset.sum_bij (fun (t : Fin k) _ ↦ (⟨t.1, t.2.trans_le hk_le⟩ : Fin n))
          (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩)
          (fun a₁ _ a₂ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij]
      dsimp only [dataLinear, dataPiggy]
      simp_rw [dataRepairBandwidth_def]
      rw [Finset.sum_add_distrib]
    have hpar_part : (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ ¬ t.1 < k),
        parityRepairBandwidth n k m L hr hL1 hLm t) =
        (n - k) * (k * L) + parityStep2 + parityStep3 := by
      have hbij : (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ ¬ t.1 < k),
          parityRepairBandwidth n k m L hr hL1 hLm t) =
          ∑ x : Fin (n - k), parityRepairBandwidth n k m L hr hL1 hLm ⟨k + x.1, by omega⟩ := by
        symm
        refine Finset.sum_bij (fun (x : Fin (n - k)) _ ↦ (⟨k + x.1, by omega⟩ : Fin n))
          (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun a₁ _ a₂ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
          (fun b hb ↦ ⟨⟨b.1 - k, by have := (Finset.mem_filter.mp hb).2; omega⟩,
            Finset.mem_univ _, Fin.ext (by dsimp; have := (Finset.mem_filter.mp hb).2; omega)⟩)
          (fun _ _ ↦ rfl)
      rw [hbij]
      dsimp only [parityStep2, parityStep3, βL]
      simp_rw [parityRepairBandwidth_def, Nat.add_sub_cancel_left,
        Nat.mod_eq_of_lt (Fin.isLt _)]
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    rw [hdata_part, hpar_part]
    ring
  have hlin_eq : dataLinear + (n - k) * (k * L) =
      ∑ β : Fin L, phiSize n L β * k * (β.1 + 1) := by
    have hall : (∑ t : Fin n, k * ((phiPartOf hL1 t).1 + 1)) =
        dataLinear + (n - k) * (k * L) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun t : Fin n ↦ t.1 < k)]
      congr 1
      · symm
        refine Finset.sum_bij (fun (t : Fin k) _ ↦ (⟨t.1, t.2.trans_le hk_le⟩ : Fin n))
          (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩)
          (fun a₁ _ a₂ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      · have hbij : (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ ¬ t.1 < k),
            k * ((phiPartOf hL1 t).1 + 1)) =
            ∑ x : Fin (n - k), k * ((phiPartOf hL1 (⟨k + x.1, by omega⟩ : Fin n)).1 + 1) := by
          symm
          refine Finset.sum_bij (fun (x : Fin (n - k)) _ ↦ (⟨k + x.1, by omega⟩ : Fin n))
            (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
            (fun a₁ _ a₂ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
            (fun b hb ↦ ⟨⟨b.1 - k, by have := (Finset.mem_filter.mp hb).2; omega⟩,
              Finset.mem_univ _, Fin.ext (by
                change k + (b.1 - k) = b.1
                have := (Finset.mem_filter.mp hb).2
                omega)⟩)
            (fun _ _ ↦ rfl)
        rw [hbij]
        have hconst : ∀ x : Fin (n - k),
            k * ((phiPartOf hL1 (⟨k + x.1, by omega⟩ : Fin n)).1 + 1) = k * L := by
          intro x
          have hmem : (⟨k + x.1, by omega⟩ : Fin n) ∈ phiSet n L βL :=
            mem_phiSet_last_of_ge hL1 hnL _ (by dsimp; omega)
          rw [phiPartOf_eq_of_mem hL1 hmem]
          dsimp [βL]
          rw [Nat.sub_add_cancel hL1]
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← hall, ← Finset.mul_sum, sum_phiSize_mul_succ hL1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    ring
  let C : Fin (n - k - 1) → Fin L → Finset (Fin n × Fin m) :=
    fun α β ↦ (piggyback1Cells n k m L (by omega) α β).toFinset
  have hC_card : ∀ α β, (C α β).card = piggyback1TermCount n k m L α β := by
    intro α β
    dsimp [C]
    rw [List.toFinset_card_of_nodup (piggyback1Cells_nodup hr hmr hL1 hLm hnL α β),
      length_piggyback1Cells]
  have hC_mem : ∀ α β (p : Fin n × Fin m), p ∈ C α β ↔
      p ∈ piggyback1Cells n k m L (by omega) α β := fun α β p ↦ List.mem_toFinset
  have hsum_pair : ∀ {A B : ℕ} (a₀ : Fin A) (b₀ : Fin B) (f : Fin A → Fin B → ℕ),
      (∑ a : Fin A, ∑ b : Fin B, if a = a₀ ∧ b = b₀ then f a b else 0) = f a₀ b₀ := by
    intro A B a₀ b₀ f
    have hinner : ∀ a : Fin A,
        (∑ b : Fin B, if a = a₀ ∧ b = b₀ then f a b else 0) =
          if a = a₀ then f a b₀ else 0 := by
      intro a
      by_cases ha : a = a₀
      · subst ha
        simp
      · simp [ha]
    simp_rw [hinner]
    simp
  have hcell_unique_lt : ∀ (t : Fin n) (y : Fin m), y.1 < m - L →
      (∑ α : Fin (n - k - 1), ∑ β : Fin L, if (t, y) ∈ C α β then (1 : ℕ) else 0) = 1 := by
    intro t y hy
    by_cases ht : t.1 < k
    · have hy_w : y.1 < m - ((phiPartOf hL1 t).1 + 1) := by
        have := (phiPartOf hL1 t).2
        omega
      let α₀ := dataPiggybackIdx n k m L hr hL1 t ⟨y.1, hy_w⟩
      let β₀ := phiPartOf hL1 t
      have hiff : ∀ α β, ((t, y) ∈ C α β) ↔ (α = α₀ ∧ β = β₀) := by
        intro α β
        rw [hC_mem, mem_piggyback1Cells_iff hr hmr hL1 hLm hnL]
        split_ifs
        constructor
        · rintro ⟨hy', rfl, rfl⟩
          exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨hy_w, rfl, rfl⟩
      have hsum_eq : (∑ α : Fin (n - k - 1), ∑ β : Fin L,
          if (t, y) ∈ C α β then (1 : ℕ) else 0) =
          ∑ α : Fin (n - k - 1), ∑ β : Fin L, if α = α₀ ∧ β = β₀ then 1 else 0 := by
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd ((hiff α β).mp h1) h2
        · exact absurd ((hiff α β).mpr h2) h1
        · rfl
      rw [hsum_eq]
      exact hsum_pair α₀ β₀ (fun _ _ ↦ 1)
    · let x₀ : Fin (n - k) := ⟨(t.1 - k) % (n - k), Nat.mod_lt _ (by omega)⟩
      let α₀ := parityPiggybackIdx n k m L hr x₀ ⟨y.1, hy⟩
      have hiff : ∀ α β, ((t, y) ∈ C α β) ↔ (α = α₀ ∧ β = βL) := by
        intro α β
        rw [hC_mem, mem_piggyback1Cells_iff hr hmr hL1 hLm hnL]
        split_ifs
        constructor
        · rintro ⟨hy', rfl, rfl⟩
          exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨hy, rfl, rfl⟩
      have hsum_eq : (∑ α : Fin (n - k - 1), ∑ β : Fin L,
          if (t, y) ∈ C α β then (1 : ℕ) else 0) =
          ∑ α : Fin (n - k - 1), ∑ β : Fin L, if α = α₀ ∧ β = βL then 1 else 0 := by
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd ((hiff α β).mp h1) h2
        · exact absurd ((hiff α β).mpr h2) h1
        · rfl
      rw [hsum_eq]
      exact hsum_pair α₀ βL (fun _ _ ↦ 1)
  have hstep3_eq : parityStep3 = (m - L) * n := by
    dsimp [parityStep3]
    have hbij : (∑ x : Fin (n - k),
        if k + x.1 = k then 0
        else ∑ β : Fin L, (step3Cells n k m L (by omega)
          (parityAlpha0 n k hr ⟨k + x.1, by omega⟩) β).length) =
        ∑ α : Fin (n - k - 1), ∑ β : Fin L,
          (step3Cells n k m L (by omega) α β).length := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun x : Fin (n - k) ↦ k + x.1 = k)]
      have hzero : (∑ x ∈ Finset.univ.filter (fun x : Fin (n - k) ↦ k + x.1 = k),
          if k + x.1 = k then 0
          else ∑ β : Fin L, (step3Cells n k m L (by omega)
            (parityAlpha0 n k hr ⟨k + x.1, by omega⟩) β).length) = 0 :=
        Finset.sum_eq_zero fun x hx ↦
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hx).2 h
      rw [hzero, zero_add]
      symm
      refine Finset.sum_bij (fun (α : Fin (n - k - 1)) _ ↦ (⟨α.1 + 1, by omega⟩ : Fin (n - k)))
        (fun α _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun a₁ _ a₂ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
        (fun b hb ↦ ⟨⟨b.1 - 1, by have := (Finset.mem_filter.mp hb).2; omega⟩,
          Finset.mem_univ _, Fin.ext (by dsimp; have := (Finset.mem_filter.mp hb).2; omega)⟩)
        (fun α _ ↦ ?_)
      rw [ite_eq_right_iff.mpr (by dsimp; omega)]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hα_eq : parityAlpha0 n k hr ⟨k + (α.1 + 1), by omega⟩ = α := by
        ext
        rw [parityAlpha0_def]
        dsimp only
        rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel, Nat.mod_eq_of_lt α.2]
      rw [hα_eq]
    rw [hbij]
    have hlen_card : ∀ α β, (step3Cells n k m L (by omega) α β).length =
        ∑ p : Fin n × Fin m, if p ∈ C α β ∧ p.2.1 < m - L then (1 : ℕ) else 0 := by
      intro α β
      have hnd : (step3Cells n k m L (by omega) α β).Nodup :=
        (piggyback1Cells_nodup hr hmr hL1 hLm hnL α β).filter _
      have hto : (step3Cells n k m L (by omega) α β).toFinset =
          Finset.univ.filter (fun p : Fin n × Fin m ↦ p ∈ C α β ∧ p.2.1 < m - L) := by
        ext p
        rw [List.mem_toFinset, step3Cells_def, List.mem_filter]
        simp [C, List.mem_toFinset]
      rw [← List.toFinset_card_of_nodup hnd, hto, Finset.card_filter]
    simp_rw [hlen_card]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin L))]
    rw [Finset.sum_comm]
    have hswap : (∑ y : Fin n × Fin m, ∑ α : Fin (n - k - 1), ∑ β : Fin L,
        if y ∈ C α β ∧ y.2.1 < m - L then (1 : ℕ) else 0) =
        ∑ p : Fin n × Fin m, if p.2.1 < m - L then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun ⟨t, y⟩ _ ↦ ?_
      by_cases hy : y.1 < m - L
      · simp only [hy, and_true, ite_true]
        exact hcell_unique_lt t y hy
      · simp [hy]
    rw [hswap, ← Finset.card_filter]
    have hcard : (Finset.univ.filter (fun p : Fin n × Fin m ↦ p.2.1 < m - L)).card =
        (m - L) * n := by
      have heq : Finset.univ.filter (fun p : Fin n × Fin m ↦ p.2.1 < m - L) =
          (Finset.univ : Finset (Fin n)) ×ˢ
            ((Finset.univ : Finset (Fin (m - L))).map
              ⟨fun y ↦ ⟨y.1, by have := y.2; omega⟩,
               fun y₁ y₂ h ↦ Fin.ext (Fin.mk.inj h)⟩) := by
        ext ⟨t, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_map]
        constructor
        · intro hy
          exact ⟨⟨y.1, hy⟩, Fin.ext rfl⟩
        · rintro ⟨y', rfl⟩
          exact y'.2
      rw [heq, Finset.card_product, Finset.card_map, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact hcard
  have hpig_eq : dataPiggy + parityStep2 =
      ∑ β : Fin L, ∑ α : Fin (n - k - 1), (piggyback1TermCount n k m L α β) ^ 2 := by
    have hsq : ∀ β α, (piggyback1TermCount n k m L α β) ^ 2 =
        ∑ p : Fin n × Fin m, if p ∈ C α β then piggyback1TermCount n k m L α β else 0 := by
      intro β α
      rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
        smul_eq_mul, hC_card α β, sq]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin L))]
    rw [Finset.sum_comm]
    rw [Fintype.sum_prod_type]
    have hsplit_t : (∑ t : Fin n, ∑ y : Fin m, ∑ α : Fin (n - k - 1), ∑ β : Fin L,
        if (t, y) ∈ C α β then piggyback1TermCount n k m L α β else 0) =
        (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < k),
          ∑ y : Fin m, ∑ α : Fin (n - k - 1), ∑ β : Fin L,
            if (t, y) ∈ C α β then piggyback1TermCount n k m L α β else 0) +
        (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ ¬ t.1 < k),
          ∑ y : Fin m, ∑ α : Fin (n - k - 1), ∑ β : Fin L,
            if (t, y) ∈ C α β then piggyback1TermCount n k m L α β else 0) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit_t]
    congr 1
    · have hbij : (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < k),
          ∑ y : Fin m, ∑ α : Fin (n - k - 1), ∑ β : Fin L,
            if (t, y) ∈ C α β then piggyback1TermCount n k m L α β else 0) =
          ∑ t : Fin k, ∑ y : Fin m, ∑ α : Fin (n - k - 1), ∑ β : Fin L,
            if ((⟨t.1, t.2.trans_le hk_le⟩ : Fin n), y) ∈ C α β then
              piggyback1TermCount n k m L α β
            else 0 := by
        symm
        refine Finset.sum_bij (fun (t : Fin k) _ ↦ (⟨t.1, t.2.trans_le hk_le⟩ : Fin n))
          (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩)
          (fun a₁ _ a₂ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij]
      dsimp [dataPiggy]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      let tFin : Fin n := ⟨t.1, t.2.trans_le hk_le⟩
      let β₀ := phiPartOf hL1 tFin
      have ht_lt : tFin.1 < k := t.2
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun y : Fin m ↦ y.1 < m - (β₀.1 + 1))]
      have hzero : (∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ ¬ y.1 < m - (β₀.1 + 1)),
          ∑ α : Fin (n - k - 1), ∑ β : Fin L,
            if (tFin, y) ∈ C α β then piggyback1TermCount n k m L α β else 0) = 0 := by
        refine Finset.sum_eq_zero fun y hy ↦ Finset.sum_eq_zero fun α _ ↦
          Finset.sum_eq_zero fun β _ ↦ ?_
        have hnot : ¬ y.1 < m - (β₀.1 + 1) := (Finset.mem_filter.mp hy).2
        rw [ite_eq_right_iff]
        intro hmem
        rw [hC_mem, mem_piggyback1Cells_iff hr hmr hL1 hLm hnL] at hmem
        split_ifs at hmem
        rcases hmem with ⟨hy', _, _⟩
        exact absurd hy' hnot
      rw [hzero, add_zero]
      have hbij_y : (∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ y.1 < m - (β₀.1 + 1)),
          ∑ α : Fin (n - k - 1), ∑ β : Fin L,
            if (tFin, y) ∈ C α β then piggyback1TermCount n k m L α β else 0) =
          ∑ y : Fin (m - (β₀.1 + 1)), ∑ α : Fin (n - k - 1), ∑ β : Fin L,
            if (tFin, (⟨y.1, by have := y.2; omega⟩ : Fin m)) ∈ C α β then
              piggyback1TermCount n k m L α β
            else 0 := by
        symm
        refine Finset.sum_bij
          (fun (y : Fin (m - (β₀.1 + 1))) _ ↦ (⟨y.1, by have := y.2; omega⟩ : Fin m))
          (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
          (fun a₁ _ a₂ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij_y]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      let α₀ := dataPiggybackIdx n k m L hr hL1 tFin y
      have hiff : ∀ α β,
          ((tFin, (⟨y.1, by have := y.2; omega⟩ : Fin m)) ∈ C α β) ↔ (α = α₀ ∧ β = β₀) := by
        intro α β
        rw [hC_mem, mem_piggyback1Cells_iff hr hmr hL1 hLm hnL]
        split_ifs
        constructor
        · rintro ⟨_, rfl, rfl⟩
          exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨y.2, rfl, rfl⟩
      have hsum_eq : (∑ α : Fin (n - k - 1), ∑ β : Fin L,
          if (tFin, (⟨y.1, by have := y.2; omega⟩ : Fin m)) ∈ C α β then
            piggyback1TermCount n k m L α β
          else 0) =
          ∑ α : Fin (n - k - 1), ∑ β : Fin L,
            if α = α₀ ∧ β = β₀ then piggyback1TermCount n k m L α β else 0 := by
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd ((hiff α β).mp h1) h2
        · exact absurd ((hiff α β).mpr h2) h1
        · rfl
      rw [hsum_eq]
      exact (hsum_pair α₀ β₀ (fun α β ↦ piggyback1TermCount n k m L α β)).symm
    · have hbij : (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ ¬ t.1 < k),
          ∑ y : Fin m, ∑ α : Fin (n - k - 1), ∑ β : Fin L,
            if (t, y) ∈ C α β then piggyback1TermCount n k m L α β else 0) =
          ∑ x : Fin (n - k), ∑ y : Fin m, ∑ α : Fin (n - k - 1), ∑ β : Fin L,
            if ((⟨k + x.1, by omega⟩ : Fin n), y) ∈ C α β then
              piggyback1TermCount n k m L α β
            else 0 := by
        symm
        refine Finset.sum_bij (fun (x : Fin (n - k)) _ ↦ (⟨k + x.1, by omega⟩ : Fin n))
          (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun a₁ _ a₂ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
          (fun b hb ↦ ⟨⟨b.1 - k, by have := (Finset.mem_filter.mp hb).2; omega⟩,
            Finset.mem_univ _, Fin.ext (by dsimp; have := (Finset.mem_filter.mp hb).2; omega)⟩)
          (fun _ _ ↦ rfl)
      rw [hbij]
      dsimp [parityStep2]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      let tFin : Fin n := ⟨k + x.1, by omega⟩
      have ht_not : ¬ tFin.1 < k := by dsimp [tFin]; omega
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun y : Fin m ↦ y.1 < m - L)]
      have hzero : (∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ ¬ y.1 < m - L),
          ∑ α : Fin (n - k - 1), ∑ β : Fin L,
            if (tFin, y) ∈ C α β then piggyback1TermCount n k m L α β else 0) = 0 := by
        refine Finset.sum_eq_zero fun y hy ↦ Finset.sum_eq_zero fun α _ ↦
          Finset.sum_eq_zero fun β _ ↦ ?_
        have hnot : ¬ y.1 < m - L := (Finset.mem_filter.mp hy).2
        rw [ite_eq_right_iff]
        intro hmem
        rw [hC_mem, mem_piggyback1Cells_iff hr hmr hL1 hLm hnL] at hmem
        split_ifs at hmem
        rcases hmem with ⟨hy', _, _⟩
        exact absurd hy' hnot
      rw [hzero, add_zero]
      have hbij_y : (∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ y.1 < m - L),
          ∑ α : Fin (n - k - 1), ∑ β : Fin L,
            if (tFin, y) ∈ C α β then piggyback1TermCount n k m L α β else 0) =
          ∑ y : Fin (m - L), ∑ α : Fin (n - k - 1), ∑ β : Fin L,
            if (tFin, (⟨y.1, by have := y.2; omega⟩ : Fin m)) ∈ C α β then
              piggyback1TermCount n k m L α β
            else 0 := by
        symm
        refine Finset.sum_bij (fun (y : Fin (m - L)) _ ↦ (⟨y.1, by have := y.2; omega⟩ : Fin m))
          (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
          (fun a₁ _ a₂ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij_y]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      let x₀ : Fin (n - k) := ⟨(k + x.1 - k) % (n - k), Nat.mod_lt _ (by omega)⟩
      let α₀ := parityPiggybackIdx n k m L hr x₀ y
      have hiff : ∀ α β,
          ((tFin, (⟨y.1, by have := y.2; omega⟩ : Fin m)) ∈ C α β) ↔ (α = α₀ ∧ β = βL) := by
        intro α β
        rw [hC_mem, mem_piggyback1Cells_iff hr hmr hL1 hLm hnL]
        split_ifs
        constructor
        · rintro ⟨_, rfl, rfl⟩
          exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨y.2, rfl, rfl⟩
      have hsum_eq : (∑ α : Fin (n - k - 1), ∑ β : Fin L,
          if (tFin, (⟨y.1, by have := y.2; omega⟩ : Fin m)) ∈ C α β then
            piggyback1TermCount n k m L α β
          else 0) =
          ∑ α : Fin (n - k - 1), ∑ β : Fin L,
            if α = α₀ ∧ β = βL then piggyback1TermCount n k m L α β else 0 := by
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd ((hiff α β).mp h1) h2
        · exact absurd ((hiff α β).mpr h2) h1
        · rfl
      rw [hsum_eq]
      exact (hsum_pair α₀ βL (fun α β ↦ piggyback1TermCount n k m L α β)).symm
  rw [hsplit, hlin_eq, hpig_eq, hstep3_eq, ← Finset.sum_add_distrib]

/-- When `L ∣ n`, the average repair bandwidth ratio `\gamma^{\mathrm{all}}` of
`\mathcal{C}_1(n, k, m, L)` satisfies `\gamma_{\min}^{\mathrm{all}} \le \gamma^{\mathrm{all}}
\le \gamma_{\max}^{\mathrm{all}}`. -/
theorem lemma3_bounds {n k m L : ℕ}
    (hk1 : 1 ≤ k) (hr : 4 ≤ n - k) (hmr : m ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m)
    (hnL : n - k ≤ n / L) (hdiv : L ∣ n) :
    gammaMinAll n k m L ≤ avgRepairBandwidthRatio n k m L hr hL1 hLm ∧
      avgRepairBandwidthRatio n k m L hr hL1 hLm ≤ gammaMaxAll n k m L := by
  let r : ℕ := n - k
  let d : ℕ := n - k - 1
  let M : ℕ := n / L
  have hd_pos : 0 < d := by omega
  have hLM : L * M = n := Nat.mul_div_cancel' hdiv
  have hrM : r ≤ M := hnL
  let w : Fin L → ℕ := fun β ↦ m - (β.1 + 1)
  let rem : Fin L → ℕ := fun β ↦ (M * w β) % d
  have hsq_beta : ∀ β : Fin L,
      d * (∑ α : Fin d, (piggyback1TermCount n k m L α β) ^ 2) =
        (M * w β) ^ 2 + rem β * (d - rem β) := by
    intro β
    have hw_pos : 1 ≤ w β := by dsimp [w]; have := β.2; omega
    have hMw : d ≤ M * w β := by
      have : r * 1 ≤ M * w β := Nat.mul_le_mul hrM hw_pos
      omega
    have hcnt : ∀ α : Fin d,
        piggyback1TermCount n k m L α β = (M * w β - (α.1 + 1)) / d + 1 := by
      intro α
      rw [piggyback1TermCount_eq hr hmr hL1 hLm hnL α β, phiSize_eq_of_dvd hdiv β]
    simp_rw [hcnt]
    exact sum_div_sq_eq M (w β) d hd_pos hMw
  have hnat_tot : d * totalRepairBandwidth n k m L hr hL1 hLm =
      (∑ β : Fin L, (d * (M * k * (β.1 + 1)) + (M * w β) ^ 2 + rem β * (d - rem β))) +
      d * ((m - L) * n) := by
    rw [totalRepairBandwidth_eq hr hmr hL1 hLm hnL, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [mul_add, phiSize_eq_of_dvd hdiv β, hsq_beta β]
    ring
  let rR : ℝ := ((n - k : ℕ) : ℝ)
  have hd_cast : (d : ℝ) = rR - 1 := by
    dsimp [d, rR]
    rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_one]
  have hn_cast : (n : ℝ) = (k : ℝ) + rR := by
    dsimp [rR]
    have : k + (n - k) = n := by omega
    exact_mod_cast this.symm
  have hLM_cast : (L : ℝ) * (M : ℝ) = (n : ℝ) := by exact_mod_cast hLM
  have hmL_cast : ((m - L : ℕ) : ℝ) = (m : ℝ) - (L : ℝ) := Nat.cast_sub hLm.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hr_ge4 : (4 : ℝ) ≤ rR := by
    dsimp [rR]
    exact_mod_cast hr
  have hdR_pos : (0 : ℝ) < rR - 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let R : ℝ := ∑ β : Fin L, ((rem β : ℝ) * ((d : ℝ) - (rem β : ℝ)))
  have hreal_tot : (rR - 1) * (totalRepairBandwidth n k m L hr hL1 hLm : ℝ) =
      (rR - 1) * (M : ℝ) * (k : ℝ) * ((L : ℝ) * ((L : ℝ) + 1) / 2) +
      (M : ℝ) ^ 2 * ((L : ℝ) * ((m : ℝ) ^ 2 - (m : ℝ) * ((L : ℝ) + 1) +
        ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) / 6)) +
      R + (rR - 1) * (((m : ℝ) - (L : ℝ)) * (n : ℝ)) := by
    have hrem_cast : ∀ β : Fin L, ((d - rem β : ℕ) : ℝ) = rR - 1 - (rem β : ℝ) := by
      intro β
      rw [Nat.cast_sub (Nat.mod_lt _ hd_pos).le, hd_cast]
    have hcast : ((d * totalRepairBandwidth n k m L hr hL1 hLm : ℕ) : ℝ) =
        (((∑ β : Fin L, (d * (M * k * (β.1 + 1)) + (M * w β) ^ 2 + rem β * (d - rem β))) +
          d * ((m - L) * n) : ℕ) : ℝ) := congrArg Nat.cast hnat_tot
    push_cast at hcast
    rw [hd_cast, hmL_cast] at hcast
    simp_rw [hrem_cast] at hcast
    rw [hcast]
    have hsum_split : (∑ β : Fin L,
        ((rR - 1) * ((M : ℝ) * (k : ℝ) * ((β.1 : ℝ) + 1)) +
          ((M : ℝ) * ((w β : ℝ))) ^ 2 +
          (rem β : ℝ) * (rR - 1 - (rem β : ℝ)))) =
        (rR - 1) * (M : ℝ) * (k : ℝ) * (∑ β : Fin L, ((β.1 : ℝ) + 1)) +
        (M : ℝ) ^ 2 * (∑ β : Fin L, ((w β : ℝ) ^ 2)) + R := by
      dsimp [R]
      rw [hd_cast, Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        ring
    rw [hsum_split, sum_fin_succ_real L, sum_fin_sub_sq_real m L hLm.le]
  have hexact : avgRepairBandwidthRatio n k m L hr hL1 hLm =
      gammaMinAll n k m L + R / ((rR - 1) * (n : ℝ) * (m : ℝ) * (k : ℝ)) := by
    have hM_eq : (M : ℝ) = ((k : ℝ) + rR) / (L : ℝ) := by
      rw [← hn_cast, ← hLM_cast]
      field_simp [hL_pos.ne']
    have hmul_eq : (totalRepairBandwidth n k m L hr hL1 hLm : ℝ) =
        ((rR - 1) * (totalRepairBandwidth n k m L hr hL1 hLm : ℝ)) / (rR - 1) := by
      field_simp [hdR_pos.ne']
    dsimp [avgRepairBandwidthRatio, gammaMinAll]
    change (totalRepairBandwidth n k m L hr hL1 hLm : ℝ) / ((n : ℝ) * (m : ℝ) * (k : ℝ)) =
      ((L : ℝ) + 1) / (2 * (m : ℝ)) +
        (((k : ℝ) + rR) * ((m : ℝ) ^ 2 - (m : ℝ) * ((L : ℝ) + 1) +
          ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) / 6)) /
          ((L : ℝ) * (m : ℝ) * (k : ℝ) * (rR - 1)) +
        ((m : ℝ) - (L : ℝ)) / ((k : ℝ) * (m : ℝ)) +
        R / ((rR - 1) * (n : ℝ) * (m : ℝ) * (k : ℝ))
    rw [hmul_eq, hreal_tot, hM_eq, hn_cast]
    field_simp [hL_pos.ne', hm_pos.ne', hk_pos.ne', hdR_pos.ne', hn_pos.ne']
    ring
  have hden_pos : (0 : ℝ) < (rR - 1) * (n : ℝ) * (m : ℝ) * (k : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · have hR_nn : 0 ≤ R := by
      refine Finset.sum_nonneg fun β _ ↦ ?_
      have hle : rem β ≤ d := (Nat.mod_lt _ hd_pos).le
      have hleR : (rem β : ℝ) ≤ (d : ℝ) := by exact_mod_cast hle
      have h1 : (0 : ℝ) ≤ (rem β : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (d : ℝ) - (rem β : ℝ) := by linarith
      exact mul_nonneg h1 h2
    have hdiv_nn : 0 ≤ R / ((rR - 1) * (n : ℝ) * (m : ℝ) * (k : ℝ)) :=
      div_nonneg hR_nn hden_pos.le
    linarith
  · have hR_le : R ≤ (L : ℝ) * ((rR - 1) ^ 2 / 4) := by
      have hterm : ∀ β : Fin L, (rem β : ℝ) * ((d : ℝ) - (rem β : ℝ)) ≤ (rR - 1) ^ 2 / 4 := by
        intro β
        rw [hd_cast]
        nlinarith [sq_nonneg ((rR - 1) - 2 * (rem β : ℝ))]
      calc
        R ≤ ∑ _ : Fin L, ((rR - 1) ^ 2 / 4) := Finset.sum_le_sum fun β _ ↦ hterm β
        _ = (L : ℝ) * ((rR - 1) ^ 2 / 4) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdiv_le : R / ((rR - 1) * (n : ℝ) * (m : ℝ) * (k : ℝ)) ≤
        (L : ℝ) * (rR - 1) ^ 2 / (4 * ((k : ℝ) + rR) * (m : ℝ) * (k : ℝ)) := by
      calc
        R / ((rR - 1) * (n : ℝ) * (m : ℝ) * (k : ℝ))
            ≤ ((L : ℝ) * ((rR - 1) ^ 2 / 4)) / ((rR - 1) * (n : ℝ) * (m : ℝ) * (k : ℝ)) :=
              div_le_div_of_nonneg_right hR_le hden_pos.le
        _ = (L : ℝ) * (rR - 1) / (4 * ((k : ℝ) + rR) * (m : ℝ) * (k : ℝ)) := by
              rw [hn_cast]
              field_simp [hdR_pos.ne', hn_pos.ne', hm_pos.ne', hk_pos.ne']
        _ ≤ (L : ℝ) * (rR - 1) ^ 2 / (4 * ((k : ℝ) + rR) * (m : ℝ) * (k : ℝ)) := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              have h1 : (rR - 1) ≤ (rR - 1) ^ 2 := by nlinarith
              exact mul_le_mul_of_nonneg_left h1 hL_pos.le
    dsimp [gammaMaxAll]
    change avgRepairBandwidthRatio n k m L hr hL1 hLm ≤
      gammaMinAll n k m L + (L : ℝ) * (rR - 1) ^ 2 / (4 * ((k : ℝ) + rR) * (m : ℝ) * (k : ℝ))
    linarith

/-- Lower bound `\gamma_{\min}^{\mathrm{all}}` converges to `\gamma_\infty^{\mathrm{all}}(L)` as
`k \to \infty` with `r = n - k` and `L` fixed. -/
theorem lemma4_gammaMinAll_tendsto {m r L : ℕ} (hr : 4 ≤ r) (hL1 : 1 ≤ L) (hLm : L < m) :
    Filter.Tendsto (fun k : ℕ ↦ gammaMinAll (k + r) k m L)
      Filter.atTop (nhds (asymptoticRepairRatio m r L)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hr_sub : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
    linarith
  let C : ℝ := (m : ℝ) ^ 2 - (m : ℝ) * ((L : ℝ) + 1) +
    ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) / 6
  let slope : ℝ := ((r : ℝ) * C) / ((L : ℝ) * (m : ℝ) * ((r : ℝ) - 1)) +
    ((m : ℝ) - (L : ℝ)) / (m : ℝ)
  have hident : ∀ k : ℕ, 1 ≤ k →
      gammaMinAll (k + r) k m L = asymptoticRepairRatio m r L + slope * ((k : ℝ))⁻¹ := by
    intro k hk1
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    dsimp [gammaMinAll, asymptoticRepairRatio, slope, C]
    rw [Nat.add_sub_cancel_left]
    field_simp [hL_pos.ne', hm_pos.ne', hr_sub.ne', hk_ne]
    ring
  have hlim : Filter.Tendsto (fun k : ℕ ↦ asymptoticRepairRatio m r L + slope * ((k : ℝ))⁻¹)
      Filter.atTop (nhds (asymptoticRepairRatio m r L)) := by
    have h0 : Filter.Tendsto (fun k : ℕ ↦ asymptoticRepairRatio m r L + slope * ((k : ℝ))⁻¹)
        Filter.atTop (nhds (asymptoticRepairRatio m r L + slope * 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    rwa [mul_zero, add_zero] at h0
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  exact (hident k hk).symm

/-- Upper bound `\gamma_{\max}^{\mathrm{all}}` converges to `\gamma_\infty^{\mathrm{all}}(L)` as
`k \to \infty` with `r = n - k` and `L` fixed. -/
theorem lemma4_gammaMaxAll_tendsto {m r L : ℕ} (hr : 4 ≤ r) (hL1 : 1 ≤ L) (hLm : L < m) :
    Filter.Tendsto (fun k : ℕ ↦ gammaMaxAll (k + r) k m L)
      Filter.atTop (nhds (asymptoticRepairRatio m r L)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  let B : ℝ := (L : ℝ) * ((r : ℝ) - 1) ^ 2 / (4 * (m : ℝ))
  have hdiff : Filter.Tendsto
      (fun k : ℕ ↦ (L : ℝ) * ((r : ℝ) - 1) ^ 2 /
        (4 * ((k : ℝ) + (r : ℝ)) * (m : ℝ) * (k : ℝ)))
      Filter.atTop (nhds 0) := by
    have hB : Filter.Tendsto (fun k : ℕ ↦ B * ((k : ℝ))⁻¹) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun k : ℕ ↦ B * ((k : ℝ))⁻¹) Filter.atTop (nhds (B * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rwa [mul_zero] at h0
    refine squeeze_zero' ?_ ?_ hB
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      have hden : 4 * (m : ℝ) * (k : ℝ) ≤ 4 * ((k : ℝ) + (r : ℝ)) * (m : ℝ) * (k : ℝ) := by
        have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have hpos : 0 ≤ 4 * (r : ℝ) * (m : ℝ) * (k : ℝ) := by positivity
        have heq : 4 * ((k : ℝ) + (r : ℝ)) * (m : ℝ) * (k : ℝ) =
            4 * (m : ℝ) * (k : ℝ) ^ 2 + 4 * (r : ℝ) * (m : ℝ) * (k : ℝ) := by ring
        rw [heq]
        nlinarith
      calc
        (L : ℝ) * ((r : ℝ) - 1) ^ 2 / (4 * ((k : ℝ) + (r : ℝ)) * (m : ℝ) * (k : ℝ))
            ≤ (L : ℝ) * ((r : ℝ) - 1) ^ 2 / (4 * (m : ℝ) * (k : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = B * ((k : ℝ))⁻¹ := by
              dsimp [B]
              field_simp [hm_pos.ne', hk_pos.ne']
  have hsum : Filter.Tendsto
      (fun k : ℕ ↦ gammaMinAll (k + r) k m L +
        (L : ℝ) * ((r : ℝ) - 1) ^ 2 / (4 * ((k : ℝ) + (r : ℝ)) * (m : ℝ) * (k : ℝ)))
      Filter.atTop (nhds (asymptoticRepairRatio m r L)) := by
    have h0 := (lemma4_gammaMinAll_tendsto hr hL1 hLm).add hdiff
    rwa [add_zero] at h0
  refine hsum.congr fun k ↦ ?_
  dsimp [gammaMaxAll]
  rw [Nat.add_sub_cancel_left]

/-- Asymptotic convergence: as `k \to \infty` along any sequence with `L \mid k + r` and fixed
`r = n - k \ge 4`, `\gamma^{\mathrm{all}} \to \gamma_\infty^{\mathrm{all}}(L)`. -/
theorem lemma4_tendsto {m r L : ℕ} (hr : 4 ≤ r) (hmr : m ≤ r) (hL1 : 1 ≤ L) (hLm : L < m)
    {k : ℕ → ℕ} (hk_lim : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hdiv : ∀ i, L ∣ k i + r) :
    Filter.Tendsto
      (fun i ↦ avgRepairBandwidthRatio (k i + r) (k i) m L
        (by rw [Nat.add_sub_cancel_left]; exact hr) hL1 hLm)
      Filter.atTop (nhds (asymptoticRepairRatio m r L)) := by
  have hmin := (lemma4_gammaMinAll_tendsto hr hL1 hLm).comp hk_lim
  have hmax := (lemma4_gammaMaxAll_tendsto hr hL1 hLm).comp hk_lim
  have hev : ∀ᶠ i in Filter.atTop, r * L ≤ k i :=
    hk_lim.eventually (Filter.eventually_ge_atTop (r * L))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax ?_ ?_
  · filter_upwards [hev] with i hi
    have hk1 : 1 ≤ k i := by
      have : 1 * 1 ≤ r * L := Nat.mul_le_mul (by omega) hL1
      omega
    have hr_eq : (k i + r) - k i = r := Nat.add_sub_cancel_left _ _
    have hnL : (k i + r) - k i ≤ (k i + r) / L := by
      rw [hr_eq]
      exact (Nat.le_div_iff_mul_le hL1).mpr (by omega)
    exact (lemma3_bounds hk1 (by rw [hr_eq]; exact hr) (by rw [hr_eq]; exact hmr)
      hL1 hLm hnL (hdiv i)).1
  · filter_upwards [hev] with i hi
    have hk1 : 1 ≤ k i := by
      have : 1 * 1 ≤ r * L := Nat.mul_le_mul (by omega) hL1
      omega
    have hr_eq : (k i + r) - k i = r := Nat.add_sub_cancel_left _ _
    have hnL : (k i + r) - k i ≤ (k i + r) / L := by
      rw [hr_eq]
      exact (Nat.le_div_iff_mul_le hL1).mpr (by omega)
    exact (lemma3_bounds hk1 (by rw [hr_eq]; exact hr) (by rw [hr_eq]; exact hmr)
      hL1 hLm hnL (hdiv i)).2

/-- Concrete arithmetic-progression specialization along `n = (q + r) L`,
`k = (q + r) L - r` (`q \to \infty`), where `L \mid n` holds automatically. -/
theorem lemma4_tendsto_mul {m r L : ℕ} (hr : 4 ≤ r) (hmr : m ≤ r) (hL1 : 1 ≤ L) (hLm : L < m) :
    Filter.Tendsto
      (fun q : ℕ ↦ avgRepairBandwidthRatio ((q + r) * L) ((q + r) * L - r) m L
        (by have hle : r ≤ (q + r) * L := by
              have : r * 1 ≤ (q + r) * L := Nat.mul_le_mul (by omega) hL1
              omega
            rw [Nat.sub_sub_self hle]; exact hr) hL1 hLm)
      Filter.atTop (nhds (asymptoticRepairRatio m r L)) := by
  let k : ℕ → ℕ := fun q ↦ (q + r) * L - r
  have hk_add : ∀ q, k q + r = (q + r) * L := by
    intro q
    dsimp [k]
    have hle : r ≤ (q + r) * L := by
      have : r * 1 ≤ (q + r) * L := Nat.mul_le_mul (by omega) hL1
      omega
    exact Nat.sub_add_cancel hle
  have hk_lim : Filter.Tendsto k Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [Filter.eventually_ge_atTop (b + r)] with q hq
    dsimp [k]
    have hmul : (q + r) * 1 ≤ (q + r) * L := Nat.mul_le_mul_left _ hL1
    omega
  have hdiv : ∀ q, L ∣ k q + r := fun q ↦ ⟨q + r, by rw [hk_add q, mul_comm]⟩
  have hmain := lemma4_tendsto hr hmr hL1 hLm hk_lim hdiv
  refine hmain.congr fun q ↦ ?_
  congr 1
  exact hk_add q

/-- Exact total repair bandwidth (`226` symbols) and average repair bandwidth ratio (`113 / 132`)
for `\mathcal{C}_1(11, 6, 4, 2)`. -/
theorem example1_repair_bandwidth :
    totalRepairBandwidth 11 6 4 2 (by decide) (by decide) (by decide) = 226 ∧
      avgRepairBandwidthRatio 11 6 4 2 (by decide) (by decide) (by decide) = 113 / 132 := by
  have hrhs : (∑ β : Fin 2, (phiSize 11 2 β * 6 * (β.1 + 1) +
      ∑ α : Fin (11 - 6 - 1), (piggyback1TermCount 11 6 4 2 α β) ^ 2)) + (4 - 2) * 11 = 226 := by
    decide
  have htot : totalRepairBandwidth 11 6 4 2 (by decide) (by decide) (by decide) = 226 :=
    (totalRepairBandwidth_eq (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrhs
  refine ⟨htot, ?_⟩
  dsimp [avgRepairBandwidthRatio]
  rw [htot]
  norm_num

end Lemma4

end Papers.arxiv_2209_09691
