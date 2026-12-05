module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Jiang, Jason Xu, "The Stochastic
   Proximal Distance Algorithm", arXiv:2210.12277 (v1), https://arxiv.org/abs/2210.12277.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.PSeries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sequence Recurrences and Polynomial Rate Bounds (`arXiv:2210.12277v1`)

Deterministic sequence bounds and polynomial-stepsize recurrence estimates for
*The Stochastic Proximal Distance Algorithm* (`arXiv:2210.12277v1`).

## Main declarations

* `Papers.«arxiv-2210.12277».seq_bound_of_mul_add_rec`: exponential growth-and-series bound for
  nonnegative sequences satisfying `y_k ≤ (1 + a_k) y_{k-1} + b_k` (`main.tex` Lemma
  `\label{lemma_bound}`).
* `Papers.«arxiv-2210.12277».phiRate`: the piecewise decay exponent `phiRate γ k` equal to
  `k ^ (1 - γ)` for `γ < 1` and `Real.log k` for `γ = 1`.
* `Papers.«arxiv-2210.12277».toulis_rec_bound_subharmonic`,
  `Papers.«arxiv-2210.12277».toulis_rec_bound_param`: sharp repaired bounds for the polynomial
  contraction recurrence `y_k ≤ (1 + b₁ k^(-γ))⁻¹ y_{k-1} + a₁ k^(-2γ)` across all
  `1 / 2 < γ ≤ 1`, `b₁ > 0`, and `a₁ ≥ 0`.
* `Papers.«arxiv-2210.12277».rpow_neg_phiRate_le`: asymptotic rate comparison showing that
  `(1 + b₁)^(-phiRate γ k)` is `O(k^(-γ))` for `γ < 1` and equals `k^(-log(1 + b₁))` for
  `γ = 1` (`main.tex` Table `\label{cov_rates}`).

## Source correspondence

Read against `main.tex` (`arXiv:2210.12277v1`):

* `\label{lemma_bound}`: `seq_bound_of_mul_add_rec`.
* `\label{finite_para}` (`\phi_\gamma` and lines 289–290): `phiRate`,
  `toulis_rec_bound_param`, `rpow_neg_phiRate_le`.
* `\label{lemma_toulis}` (sharp repair for `\beta \in (0.5, 1)` under `\delta_n \le 1/2`):
  `toulis_rec_bound_subharmonic`.

## Formalization notes

See `Papers/arxiv_2210_12277/Errata.lean` and `README.md#formalization-notes` for a formal
counterexample showing that Lemma 4 (`\label{lemma_toulis}`) as stated (`\delta_{n_0} < 1` and
`1 < \alpha < 1 + \beta`) is false in the harmonic regime (`β = 1`, `0 < b₁ < α - 1`) and is
inapplicable at `γ = 1` (`α = 2 = 1 + β`, and no `n₀` with `δ_{n₀} < 1` exists when
`μ / ρ₁ ≤ 1`). Here we prove the sharp repaired version under `\delta_n ≤ 1/2` for
`1/2 < γ < 1`, and prove the `γ = 1` case directly by product/sum estimates so Theorems 2 and 3
(`\ref{finite_para}` and `\ref{finite_F}`) hold unconditionally for all `1/2 < γ ≤ 1` and
`μ, ρ₁ > 0`.
-/

public section

open Filter Finset Real
open scoped Topology

namespace Papers.arxiv_2210_12277

/-! ### Boundedness from summable multiplicative-additive recurrences (`Lemma lemma_bound`) -/

section LemmaBound

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hale : f a ≤ g a := hle a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hsle : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hale hsle hs0 (ha0.trans hale)

/-- **Lemma (`main.tex` `\label{lemma_bound}`)**: if a nonnegative sequence `y` satisfies
`y k ≤ (1 + a k) * y (k - 1) + b k` for all `k ≥ 1`, with `0 ≤ a k`, `0 ≤ b k`,
`Summable (fun i ↦ a (i + 1))`, and `Summable (fun i ↦ b (i + 1))`, then for all `k : ℕ`,
`y k ≤ exp (∑' i, a (i + 1)) * (∑' i, b (i + 1)) + exp (∑' i, a (i + 1)) * y 0`. -/
theorem seq_bound_of_mul_add_rec {y a b : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hasum : Summable (fun i : ℕ ↦ a (i + 1))) (hbsum : Summable (fun i : ℕ ↦ b (i + 1)))
    (hrec : ∀ k : ℕ, 1 ≤ k → y k ≤ (1 + a k) * y (k - 1) + b k) (k : ℕ) :
    y k ≤ Real.exp (∑' i : ℕ, a (i + 1)) * (∑' i : ℕ, b (i + 1)) +
      Real.exp (∑' i : ℕ, a (i + 1)) * y 0 := by
  have hprod_ge_one : ∀ m : ℕ, 1 ≤ ∏ i ∈ Finset.range m, (1 + a (i + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ]
      exact one_le_mul_of_one_le_of_one_le ih (by linarith [ha (m + 1)])
  have hind : ∀ m : ℕ,
      y m ≤ (∏ i ∈ Finset.range m, (1 + a (i + 1))) * (∑ i ∈ Finset.range m, b (i + 1)) +
        (∏ i ∈ Finset.range m, (1 + a (i + 1))) * y 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := hrec (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
      simp only [Nat.add_sub_cancel] at hstep
      have h1a : 0 ≤ 1 + a (m + 1) := by linarith [ha (m + 1)]
      have hC_succ : ∏ i ∈ Finset.range (m + 1), (1 + a (i + 1)) =
          (1 + a (m + 1)) * ∏ i ∈ Finset.range m, (1 + a (i + 1)) := by
        rw [Finset.prod_range_succ, mul_comm]
      have hB_succ : ∑ i ∈ Finset.range (m + 1), b (i + 1) =
          (∑ i ∈ Finset.range m, b (i + 1)) + b (m + 1) := Finset.sum_range_succ _ m
      have hb_le : b (m + 1) ≤ (∏ i ∈ Finset.range (m + 1), (1 + a (i + 1))) * b (m + 1) :=
        le_mul_of_one_le_left (hb (m + 1)) (hprod_ge_one (m + 1))
      calc y (m + 1)
          ≤ (1 + a (m + 1)) * y m + b (m + 1) := hstep
        _ ≤ (1 + a (m + 1)) *
              ((∏ i ∈ Finset.range m, (1 + a (i + 1))) * (∑ i ∈ Finset.range m, b (i + 1)) +
                (∏ i ∈ Finset.range m, (1 + a (i + 1))) * y 0) + b (m + 1) :=
            add_le_add_left (mul_le_mul_of_nonneg_left ih h1a) (b (m + 1))
        _ = (∏ i ∈ Finset.range (m + 1), (1 + a (i + 1))) * (∑ i ∈ Finset.range m, b (i + 1)) +
              b (m + 1) + (∏ i ∈ Finset.range (m + 1), (1 + a (i + 1))) * y 0 := by
            rw [hC_succ]; ring
        _ ≤ (∏ i ∈ Finset.range (m + 1), (1 + a (i + 1))) *
              (∑ i ∈ Finset.range (m + 1), b (i + 1)) +
              (∏ i ∈ Finset.range (m + 1), (1 + a (i + 1))) * y 0 := by
            rw [hB_succ, mul_add]
            linarith [hb_le]
  have hprod_le_exp : ∏ i ∈ Finset.range k, (1 + a (i + 1)) ≤ Real.exp (∑' i : ℕ, a (i + 1)) := by
    calc ∏ i ∈ Finset.range k, (1 + a (i + 1))
        ≤ ∏ i ∈ Finset.range k, Real.exp (a (i + 1)) := by
          refine prod_le_prod_of_nonneg _ _ _ (fun i _ ↦ by linarith [ha (i + 1)]) fun i _ ↦ ?_
          simpa [add_comm] using Real.add_one_le_exp (a (i + 1))
      _ = Real.exp (∑ i ∈ Finset.range k, a (i + 1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' i : ℕ, a (i + 1)) :=
          Real.exp_le_exp.mpr (hasum.sum_le_tsum (Finset.range k) fun i _ ↦ ha (i + 1))
  have hsum_le_tsum : ∑ i ∈ Finset.range k, b (i + 1) ≤ ∑' i : ℕ, b (i + 1) :=
    hbsum.sum_le_tsum (Finset.range k) fun i _ ↦ hb (i + 1)
  have htsum_b_nn : 0 ≤ ∑' i : ℕ, b (i + 1) := tsum_nonneg fun i ↦ hb (i + 1)
  have hsum_b_nn : 0 ≤ ∑ i ∈ Finset.range k, b (i + 1) := Finset.sum_nonneg fun i _ ↦ hb (i + 1)
  have hterm1 : (∏ i ∈ Finset.range k, (1 + a (i + 1))) * (∑ i ∈ Finset.range k, b (i + 1)) ≤
      Real.exp (∑' i : ℕ, a (i + 1)) * (∑' i : ℕ, b (i + 1)) :=
    mul_le_mul hprod_le_exp hsum_le_tsum hsum_b_nn (Real.exp_pos _).le
  have hterm2 : (∏ i ∈ Finset.range k, (1 + a (i + 1))) * y 0 ≤
      Real.exp (∑' i : ℕ, a (i + 1)) * y 0 :=
    mul_le_mul_of_nonneg_right hprod_le_exp (hy 0)
  exact (hind k).trans (add_le_add hterm1 hterm2)

end LemmaBound

/-! ### Decay exponent `phiRate` and product bounds -/

section PhiRateAndProduct

/-- The decay exponent `φ_γ(k)` from `main.tex` Theorem `finite_para`: `k ^ (1 - γ)` if
`γ < 1`, and `Real.log k` if `γ = 1`. -/
noncomputable def phiRate (γ : ℝ) (k : ℕ) : ℝ :=
  if γ < 1 then (k : ℝ) ^ (1 - γ) else Real.log (k : ℝ)

/-- Definitional formula for `phiRate`. -/
theorem phiRate_def (γ : ℝ) (k : ℕ) :
    phiRate γ k = if γ < 1 then (k : ℝ) ^ (1 - γ) else Real.log (k : ℝ) := (rfl)

/-- Evaluation of `phiRate` when `γ < 1`. -/
@[simp]
theorem phiRate_of_lt_one {γ : ℝ} (hγ : γ < 1) (k : ℕ) :
    phiRate γ k = (k : ℝ) ^ (1 - γ) := by
  rw [phiRate_def, ite_eq_left_iff]
  intro h
  exact (h hγ).elim

/-- Evaluation of `phiRate` when `γ = 1`. -/
@[simp]
theorem phiRate_one (k : ℕ) : phiRate 1 k = Real.log (k : ℝ) := by
  rw [phiRate_def, ite_eq_right_iff]
  intro h
  exact absurd h (lt_irrefl 1)

/-- Nonnegativity of `phiRate γ k` for `γ ≤ 1` and `1 ≤ k`. -/
theorem phiRate_nonneg {γ : ℝ} (hγ : γ ≤ 1) {k : ℕ} (hk : 1 ≤ k) : 0 ≤ phiRate γ k := by
  by_cases hlt : γ < 1
  · rw [phiRate_of_lt_one hlt]
    exact Real.rpow_nonneg (Nat.cast_nonneg k) _
  · have hγ1 : γ = 1 := le_antisymm hγ (not_lt.mp hlt)
    rw [hγ1, phiRate_one]
    exact Real.log_nonneg (Nat.one_le_cast.mpr hk)

/-- Nonnegativity of `phiRate γ k` for `γ < 1` at all `k : ℕ`, or when `γ ≤ 1` and `k = 0`. -/
theorem phiRate_nonneg_all {γ : ℝ} (hγ : γ ≤ 1) (k : ℕ) : 0 ≤ phiRate γ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · by_cases hlt : γ < 1
    · rw [phiRate_of_lt_one hlt, Nat.cast_zero, Real.zero_rpow (sub_ne_zero.mpr hlt.ne')]
    · have hγ1 : γ = 1 := le_antisymm hγ (not_lt.mp hlt)
      rw [hγ1, phiRate_one, Nat.cast_zero, Real.log_zero]
  · exact phiRate_nonneg hγ hk

/-- Upper bound `phiRate γ k ≤ k` for `0 ≤ γ ≤ 1` and all `k : ℕ`. -/
theorem phiRate_le_nat {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    phiRate γ k ≤ (k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · by_cases hlt : γ < 1
    · rw [phiRate_of_lt_one hlt, Nat.cast_zero, Real.zero_rpow (sub_ne_zero.mpr hlt.ne')]
    · have hγ : γ = 1 := le_antisymm hγ1 (not_lt.mp hlt)
      rw [hγ, phiRate_one, Nat.cast_zero, Real.log_zero]
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    by_cases hlt : γ < 1
    · rw [phiRate_of_lt_one hlt]
      calc (k : ℝ) ^ (1 - γ) ≤ (k : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
        _ = (k : ℝ) := Real.rpow_one _
    · have hγ : γ = 1 := le_antisymm hγ1 (not_lt.mp hlt)
      rw [hγ, phiRate_one]
      have hlog := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hk1)
      linarith

/-- Concavity inequality for `t ↦ log (1 + b * t)` on `[0, 1]`: for `0 < b` and `t ∈ [0, 1]`,
`t * log (1 + b) ≤ log (1 + b * t)`. -/
private lemma mul_log_one_add_le_log_one_add_mul {b t : ℝ} (hb : 0 < b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * Real.log (1 + b) ≤ Real.log (1 + b * t) := by
  have hb1 : 0 < 1 + b := by linarith
  have hbt : 0 < 1 + b * t := by nlinarith
  let x : ℝ := (1 + b) / (1 + b * t)
  let y : ℝ := 1 / (1 + b * t)
  have hx : 0 < x := div_pos hb1 hbt
  have hy : 0 < y := div_pos zero_lt_one hbt
  have hlogx : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
  have hlogy : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy
  have hconv : t * x + (1 - t) * y = 1 := by
    simp only [x, y]
    field_simp [hbt.ne']
    ring
  have hlog_eq : t * Real.log x + (1 - t) * Real.log y =
      t * Real.log (1 + b) - Real.log (1 + b * t) := by
    simp only [x, y, Real.log_div hb1.ne' hbt.ne', Real.log_div one_ne_zero hbt.ne', Real.log_one]
    ring
  have hsum : t * Real.log x + (1 - t) * Real.log y ≤ t * (x - 1) + (1 - t) * (y - 1) :=
    add_le_add (mul_le_mul_of_nonneg_left hlogx ht0)
      (mul_le_mul_of_nonneg_left hlogy (sub_nonneg.mpr ht1))
  linarith

/-- Harmonic lower bound: `log (m + 1) ≤ ∑ i ∈ range m, ((i + 1 : ℕ) : ℝ)⁻¹`. -/
private lemma log_succ_le_sum_inv (m : ℕ) :
    Real.log ((m + 1 : ℕ) : ℝ) ≤ ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm1 : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hm2 : (0 : ℝ) < (m + 2 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos (m + 1))
    have hdiff : Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) =
        Real.log (1 + ((m + 1 : ℕ) : ℝ)⁻¹) := by
      rw [← Real.log_div hm2.ne' hm1.ne']
      congr 1
      push_cast
      field_simp [hm1.ne']
      ring
    have hpos : 0 < 1 + ((m + 1 : ℕ) : ℝ)⁻¹ := by positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    linarith

/-- Telescoping logarithmic harmonic bound over `Ico`: for `a ≤ b`,
`log (b + 1) - log (a + 1) ≤ ∑ i ∈ Ico a b, ((i + 1 : ℕ) : ℝ)⁻¹`. -/
private lemma log_sub_log_le_sum_Ico_inv {a b : ℕ} (hab : a ≤ b) :
    Real.log ((b + 1 : ℕ) : ℝ) - Real.log ((a + 1 : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.Ico a b, ((i + 1 : ℕ) : ℝ)⁻¹ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab]
    have hb1 : (0 : ℝ) < (b + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos b)
    have hb2 : (0 : ℝ) < (b + 2 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos (b + 1))
    have hdiff : Real.log ((b + 2 : ℕ) : ℝ) - Real.log ((b + 1 : ℕ) : ℝ) =
        Real.log (1 + ((b + 1 : ℕ) : ℝ)⁻¹) := by
      rw [← Real.log_div hb2.ne' hb1.ne']
      congr 1
      push_cast
      field_simp [hb1.ne']
      ring
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ((b + 1 : ℕ) : ℝ)⁻¹)
    linarith

/-- Lower bound comparing `phiRate γ k` to `∑ i ∈ range k, ((i + 1 : ℕ) : ℝ) ^ (-γ)` for
`0 ≤ γ ≤ 1` and all `k : ℕ`. -/
theorem phiRate_le_sum_rpow_neg {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    phiRate γ k ≤ ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) ^ (-γ) := by
  by_cases hlt : γ < 1
  · rw [phiRate_of_lt_one hlt]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [Real.zero_rpow (sub_ne_zero.mpr hlt.ne')]
    · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hterm : (k : ℝ) ^ (1 - γ) = ∑ _i ∈ Finset.range k, (k : ℝ) ^ (-γ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_eq_add_neg,
          Real.rpow_add hkpos, Real.rpow_one]
      rw [hterm]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
      have hi_le : ((i + 1 : ℕ) : ℝ) ≤ (k : ℝ) :=
        Nat.cast_le.mpr (Finset.mem_range.mp hi)
      exact Real.rpow_le_rpow_of_nonpos hi_pos hi_le (neg_nonpos.mpr hγ0)
  · have hγ : γ = 1 := le_antisymm hγ1 (not_lt.mp hlt)
    rw [hγ, phiRate_one]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hk) (by norm_cast; omega)
      refine hk_le.trans ((log_succ_le_sum_inv k).trans_eq ?_)
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.rpow_neg_one]

/-- Product estimate over `Finset.Ico a b`: for `0 < b₁`, `0 ≤ γ ≤ 1`, and `a ≤ b`,
`∏ i ∈ Ico a b, (1 + b₁ * (i + 1)^(-γ))⁻¹ ≤ exp (-log (1 + b₁) * ∑ i ∈ Ico a b, (i + 1)^(-γ))`. -/
private lemma prod_Ico_inv_one_add_rpow_le {b₁ γ : ℝ} (hb₁ : 0 < b₁) (hγ0 : 0 ≤ γ) (a b : ℕ) :
    ∏ i ∈ Finset.Ico a b, (1 + b₁ * ((i + 1 : ℕ) : ℝ) ^ (-γ))⁻¹ ≤
      Real.exp (-Real.log (1 + b₁) * ∑ i ∈ Finset.Ico a b, ((i + 1 : ℕ) : ℝ) ^ (-γ)) := by
  have hle : ∀ i ∈ Finset.Ico a b,
      (1 + b₁ * ((i + 1 : ℕ) : ℝ) ^ (-γ))⁻¹ ≤
        Real.exp (-Real.log (1 + b₁) * ((i + 1 : ℕ) : ℝ) ^ (-γ)) := by
    intro i _
    have hi1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos i)
    have ht0 : 0 ≤ ((i + 1 : ℕ) : ℝ) ^ (-γ) := Real.rpow_nonneg (zero_le_one.trans hi1) _
    have ht1 : ((i + 1 : ℕ) : ℝ) ^ (-γ) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hi1 (neg_nonpos.mpr hγ0)
    have hlog := mul_log_one_add_le_log_one_add_mul hb₁ ht0 ht1
    have hpos : 0 < 1 + b₁ * ((i + 1 : ℕ) : ℝ) ^ (-γ) := by nlinarith
    rw [← Real.exp_log hpos, ← Real.exp_neg, Real.exp_le_exp]
    linarith
  calc ∏ i ∈ Finset.Ico a b, (1 + b₁ * ((i + 1 : ℕ) : ℝ) ^ (-γ))⁻¹
      ≤ ∏ i ∈ Finset.Ico a b, Real.exp (-Real.log (1 + b₁) * ((i + 1 : ℕ) : ℝ) ^ (-γ)) :=
        prod_le_prod_of_nonneg _ _ _ (fun i _ ↦ by positivity) hle
    _ = Real.exp (∑ i ∈ Finset.Ico a b, -Real.log (1 + b₁) * ((i + 1 : ℕ) : ℝ) ^ (-γ)) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (-Real.log (1 + b₁) * ∑ i ∈ Finset.Ico a b, ((i + 1 : ℕ) : ℝ) ^ (-γ)) := by
        rw [Finset.mul_sum]

/-- Homogeneous decay bound: for `0 < b₁`, `0 ≤ γ ≤ 1`, and all `k : ℕ`,
`∏ i ∈ range k, (1 + b₁ * (i + 1)^(-γ))⁻¹ ≤ (1 + b₁) ^ (-phiRate γ k)`. -/
theorem prod_inv_one_add_rpow_le {b₁ γ : ℝ} (hb₁ : 0 < b₁) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (k : ℕ) :
    ∏ i ∈ Finset.range k, (1 + b₁ * ((i + 1 : ℕ) : ℝ) ^ (-γ))⁻¹ ≤
      (1 + b₁) ^ (-phiRate γ k) := by
  have hb1 : 0 < 1 + b₁ := by linarith
  have hlog_nn : 0 ≤ Real.log (1 + b₁) := Real.log_nonneg (by linarith)
  have hprod := prod_Ico_inv_one_add_rpow_le hb₁ hγ0 0 k
  rw [Nat.Ico_zero_eq_range] at hprod
  refine hprod.trans ?_
  rw [Real.rpow_def_of_pos hb1,
    show Real.log (1 + b₁) * -phiRate γ k = -Real.log (1 + b₁) * phiRate γ k by ring,
    Real.exp_le_exp]
  have hsum := phiRate_le_sum_rpow_neg hγ0 hγ1 k
  nlinarith

/-- Tail product estimate over `Ico k₀ k` (`k₀ ≤ k`): for `0 < b₁` and `0 ≤ γ ≤ 1`,
`∏ i ∈ Ico k₀ k, (1 + b₁ * (i + 1)^(-γ))⁻¹ ≤ (1 + b₁) ^ (-phiRate γ k) * (1 + b₁) ^ k₀`. -/
private lemma prod_Ico_tail_inv_one_add_rpow_le {b₁ γ : ℝ} (hb₁ : 0 < b₁) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) {k₀ k : ℕ} (hk : k₀ ≤ k) :
    ∏ i ∈ Finset.Ico k₀ k, (1 + b₁ * ((i + 1 : ℕ) : ℝ) ^ (-γ))⁻¹ ≤
      (1 + b₁) ^ (-phiRate γ k) * (1 + b₁) ^ k₀ := by
  have hb1 : 0 < 1 + b₁ := by linarith
  have hlog_nn : 0 ≤ Real.log (1 + b₁) := Real.log_nonneg (by linarith)
  have hprod := prod_Ico_inv_one_add_rpow_le hb₁ hγ0 k₀ k
  have hsplit : (∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) ^ (-γ)) =
      (∑ i ∈ Finset.range k₀, ((i + 1 : ℕ) : ℝ) ^ (-γ)) +
        ∑ i ∈ Finset.Ico k₀ k, ((i + 1 : ℕ) : ℝ) ^ (-γ) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact (Finset.sum_Ico_consecutive _ (Nat.zero_le k₀) hk).symm
  have hhead : ∑ i ∈ Finset.range k₀, ((i + 1 : ℕ) : ℝ) ^ (-γ) ≤ (k₀ : ℝ) := by
    calc ∑ i ∈ Finset.range k₀, ((i + 1 : ℕ) : ℝ) ^ (-γ)
        ≤ ∑ _i ∈ Finset.range k₀, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos i)
          simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hi1 (neg_nonpos.mpr hγ0)
      _ = (k₀ : ℝ) := by simp
  have hphi := phiRate_le_sum_rpow_neg hγ0 hγ1 k
  have hexp : phiRate γ k - (k₀ : ℝ) ≤ ∑ i ∈ Finset.Ico k₀ k, ((i + 1 : ℕ) : ℝ) ^ (-γ) := by
    linarith
  refine hprod.trans ?_
  rw [← Real.rpow_natCast (1 + b₁) k₀, Real.rpow_def_of_pos hb1, Real.rpow_def_of_pos hb1,
    ← Real.exp_add, Real.exp_le_exp]
  nlinarith

end PhiRateAndProduct

/-! ### Sharp polynomial-stepsize recurrence bounds (`Lemma lemma_toulis` repair and `γ = 1`) -/

section ToulisRecurrence

/-- The difference quotient `δ_n = a_n⁻¹ * (a_{n-1}/b_{n-1} - a_n/b_n)` from `main.tex`
Lemma `\label{lemma_toulis}`, simplified after cancelling `a₁ > 0`. -/
noncomputable def toulisDelta (α β b₁ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ α / b₁ * (((n - 1 : ℕ) : ℝ) ^ (-(α - β)) - (n : ℝ) ^ (-(α - β)))

/-- Definitional formula for `toulisDelta`. -/
theorem toulisDelta_def (α β b₁ : ℝ) (n : ℕ) :
    toulisDelta α β b₁ n =
      (n : ℝ) ^ α / b₁ * (((n - 1 : ℕ) : ℝ) ^ (-(α - β)) - (n : ℝ) ^ (-(α - β))) := (rfl)

/-- Asymptotic tail bound for `toulisDelta`: for `0 < β < 1`, `β < α ≤ 1 + β`, and `0 < b₁`,
there exists `n₀ ≥ 2` such that `toulisDelta α β b₁ n ≤ 1 / 2` for all `n ≥ n₀`. -/
theorem exists_toulisDelta_le_half {α β b₁ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hαβ : β < α) (hα1 : α ≤ 1 + β) (hb₁ : 0 < b₁) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → toulisDelta α β b₁ n ≤ 1 / 2 := by
  have hp0 : 0 < α - β := sub_pos.mpr hαβ
  have hp1 : α - β ≤ 1 := by linarith
  have hbound : ∀ n : ℕ, 2 ≤ n → toulisDelta α β b₁ n ≤
      ((2 : ℝ) ^ (α - β) / b₁) * (n : ℝ) ^ (β - 1) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hn)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt (lt_of_lt_of_le (by omega) hn))
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : 1 ≤ n := by omega
      simp [Nat.cast_sub this]
    have hq_nn : 0 ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by positivity
    have hq_le : ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos, hcast]
      linarith
    have hrpow_q : ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤
        (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (α - β) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' hq_nn hq_le hp0.le hp1
    have hdiff_le : ((n - 1 : ℕ) : ℝ) ^ (-(α - β)) - (n : ℝ) ^ (-(α - β)) ≤
        ((n - 1 : ℕ) : ℝ) ^ (-(α - β)) * (n : ℝ)⁻¹ := by
      have hfac : (n : ℝ) ^ (-(α - β)) =
          ((n - 1 : ℕ) : ℝ) ^ (-(α - β)) * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (α - β) := by
        rw [Real.div_rpow hn1_pos.le hn_pos.le, Real.rpow_neg hn1_pos.le,
          Real.rpow_neg hn_pos.le]
        have hne : ((n - 1 : ℕ) : ℝ) ^ (α - β) ≠ 0 := (Real.rpow_pos_of_pos hn1_pos _).ne'
        field_simp [hne]
      rw [hfac]
      have h1 : 1 - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (α - β) ≤ 1 - ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
        linarith
      have h2 : 1 - ((n - 1 : ℕ) : ℝ) / (n : ℝ) = (n : ℝ)⁻¹ := by
        rw [hcast]
        field_simp [hn_pos.ne']
        ring
      have hnn : 0 ≤ ((n - 1 : ℕ) : ℝ) ^ (-(α - β)) := (Real.rpow_pos_of_pos hn1_pos _).le
      nlinarith
    rw [toulisDelta_def]
    have hfac_n : (n : ℝ) ^ α / b₁ * (((n - 1 : ℕ) : ℝ) ^ (-(α - β)) * (n : ℝ)⁻¹) =
        (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (α - β) / b₁) * (n : ℝ) ^ (β - 1) := by
      rw [Real.div_rpow hn_pos.le hn1_pos.le, Real.rpow_neg hn1_pos.le]
      have hsplit : (n : ℝ) ^ α * (n : ℝ)⁻¹ = (n : ℝ) ^ (α - β) * (n : ℝ) ^ (β - 1) := by
        have hsum : (α - β) + (β - 1) = α + (-1) := by ring
        rw [← Real.rpow_add hn_pos, hsum, Real.rpow_add hn_pos, Real.rpow_neg_one]
      calc (n : ℝ) ^ α / b₁ * ((((n - 1 : ℕ) : ℝ) ^ (α - β))⁻¹ * (n : ℝ)⁻¹)
          = ((n : ℝ) ^ α * (n : ℝ)⁻¹) * ((((n - 1 : ℕ) : ℝ) ^ (α - β))⁻¹ / b₁) := by ring
        _ = ((n : ℝ) ^ (α - β) * (n : ℝ) ^ (β - 1)) *
              ((((n - 1 : ℕ) : ℝ) ^ (α - β))⁻¹ / b₁) := by rw [hsplit]
        _ = ((n : ℝ) ^ (α - β) / ((n - 1 : ℕ) : ℝ) ^ (α - β) / b₁) *
              (n : ℝ) ^ (β - 1) := by ring
    have hstep1 : (n : ℝ) ^ α / b₁ *
          (((n - 1 : ℕ) : ℝ) ^ (-(α - β)) - (n : ℝ) ^ (-(α - β))) ≤
        (n : ℝ) ^ α / b₁ * (((n - 1 : ℕ) : ℝ) ^ (-(α - β)) * (n : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hdiff_le (by positivity)
    refine hstep1.trans ?_
    rw [hfac_n]
    have hratio : (n : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hn1_pos, hcast]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hrpow_ratio : ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (α - β) ≤ (2 : ℝ) ^ (α - β) :=
      Real.rpow_le_rpow (by positivity) hratio hp0.le
    have hpow_nn : 0 ≤ (n : ℝ) ^ (β - 1) := by positivity
    gcongr
  have htend : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (α - β) / b₁) * (n : ℝ) ^ (β - 1))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (β - 1)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < -(β - 1))).comp tendsto_natCast_atTop_atTop
        |>.congr fun n ↦ by simp [sub_eq_add_neg]
    simpa using hpow.const_mul ((2 : ℝ) ^ (α - β) / b₁)
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (htend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨max 2 N, le_max_left _ _, fun n hn ↦ ?_⟩
  exact (hbound n ((le_max_left 2 N).trans hn)).trans (hN n ((le_max_right 2 N).trans hn))

/-- Inductive splitting of a nonnegative sequence satisfying `y k ≤ c k * y (k - 1) + a k` into
a homogeneous part `h k` and a forced zero-start part `w k`. -/
private def splitHomog (c : ℕ → ℝ) (y0 : ℝ) : ℕ → ℝ
  | 0 => y0
  | k + 1 => c (k + 1) * splitHomog c y0 k

private def splitForced (c a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => c (k + 1) * splitForced c a k + a (k + 1)

private lemma splitHomog_nonneg {c : ℕ → ℝ} {y0 : ℝ} (hc : ∀ k, 0 ≤ c k) (hy0 : 0 ≤ y0)
    (k : ℕ) : 0 ≤ splitHomog c y0 k := by
  induction k with
  | zero => exact hy0
  | succ k ih => exact mul_nonneg (hc (k + 1)) ih

private lemma splitForced_nonneg {c a : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) (ha : ∀ k, 0 ≤ a k)
    (k : ℕ) : 0 ≤ splitForced c a k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact add_nonneg (mul_nonneg (hc (k + 1)) ih) (ha (k + 1))

private lemma le_splitHomog_add_splitForced {y c a : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (hrec : ∀ k : ℕ, 1 ≤ k → y k ≤ c k * y (k - 1) + a k) (k : ℕ) :
    y k ≤ splitHomog c (y 0) k + splitForced c a k := by
  induction k with
  | zero => simp [splitHomog, splitForced]
  | succ k ih =>
    have hstep := hrec (k + 1) (Nat.succ_pos k)
    simp only [Nat.add_sub_cancel] at hstep
    have hc1 := hc (k + 1)
    calc y (k + 1) ≤ c (k + 1) * y k + a (k + 1) := hstep
      _ ≤ c (k + 1) * (splitHomog c (y 0) k + splitForced c a k) + a (k + 1) := by
          gcongr
      _ = splitHomog c (y 0) (k + 1) + splitForced c a (k + 1) := by
          simp only [splitHomog, splitForced]; ring

private lemma splitHomog_eq_mul_prod (c : ℕ → ℝ) (y0 : ℝ) (k : ℕ) :
    splitHomog c y0 k = y0 * ∏ i ∈ Finset.range k, c (i + 1) := by
  induction k with
  | zero => simp [splitHomog]
  | succ k ih =>
    rw [splitHomog, ih, Finset.prod_range_succ]
    ring

private lemma splitForced_le_sum {c a : ℕ → ℝ} (hc1 : ∀ k, c k ≤ 1) (hc0 : ∀ k, 0 ≤ c k)
    (ha : ∀ k, 0 ≤ a k) (hasum : Summable (fun i : ℕ ↦ a (i + 1))) (k : ℕ) :
    splitForced c a k ≤ ∑' i : ℕ, a (i + 1) := by
  have hle_partial : ∀ m : ℕ, splitForced c a m ≤ ∑ i ∈ Finset.range m, a (i + 1) := by
    intro m
    induction m with
    | zero => simp [splitForced]
    | succ m ih =>
      rw [splitForced, Finset.sum_range_succ]
      have hnonneg := splitForced_nonneg hc0 ha m
      have hmul : c (m + 1) * splitForced c a m ≤ splitForced c a m :=
        mul_le_of_le_one_left hnonneg (hc1 (m + 1))
      linarith
  exact (hle_partial k).trans (hasum.sum_le_tsum (Finset.range k) fun i _ ↦ ha (i + 1))

private lemma splitForced_eq_sum_prod (c a : ℕ → ℝ) (k : ℕ) :
    splitForced c a k =
      ∑ j ∈ Finset.range k, a (j + 1) * ∏ i ∈ Finset.Ico (j + 1) k, c (i + 1) := by
  induction k with
  | zero => simp [splitForced]
  | succ k ih =>
    rw [splitForced, ih, Finset.sum_range_succ]
    have hmul : c (k + 1) *
        ∑ j ∈ Finset.range k, a (j + 1) * ∏ i ∈ Finset.Ico (j + 1) k, c (i + 1) =
        ∑ j ∈ Finset.range k, a (j + 1) * ∏ i ∈ Finset.Ico (j + 1) (k + 1), c (i + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j + 1 ≤ k := Finset.mem_range.mp hj
      rw [Finset.prod_Ico_succ_top hj_le]
      ring
    simp [hmul]

/-- Tail decay lemma for a contraction step `e (k + 1) ≤ c (k + 1) * e k` starting at `k₀`. -/
private lemma tail_contraction_le {b₁ γ A : ℝ} (hb₁ : 0 < b₁) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hA : 0 ≤ A) {e : ℕ → ℝ}
    (k₀ : ℕ) (hk₀_le : ∀ j ≤ k₀, e j ≤ A)
    (he_step : ∀ k : ℕ, k₀ ≤ k → e (k + 1) ≤ (1 + b₁ * ((k + 1 : ℕ) : ℝ) ^ (-γ))⁻¹ * e k)
    (k : ℕ) :
    e k ≤ (1 + b₁) ^ (-phiRate γ k) * (1 + b₁) ^ k₀ * A := by
  have hb1 : 0 < 1 + b₁ := by linarith
  by_cases hk : k ≤ k₀
  · have hphi := phiRate_le_nat hγ0 hγ1 k
    have hk_le : (k : ℝ) ≤ (k₀ : ℝ) := Nat.cast_le.mpr hk
    have hexp_ge : (1 : ℝ) ≤ (1 + b₁) ^ (-phiRate γ k) * (1 + b₁) ^ k₀ := by
      rw [← Real.rpow_natCast (1 + b₁) k₀, ← Real.rpow_add hb1]
      exact Real.one_le_rpow (by linarith) (by linarith)
    calc e k ≤ A := hk₀_le k hk
      _ = 1 * A := (one_mul A).symm
      _ ≤ ((1 + b₁) ^ (-phiRate γ k) * (1 + b₁) ^ k₀) * A :=
          mul_le_mul_of_nonneg_right hexp_ge hA
  · have hge : k₀ ≤ k := (not_le.mp hk).le
    have hind : ∀ m : ℕ, k₀ ≤ m →
        e m ≤ e k₀ * ∏ i ∈ Finset.Ico k₀ m, (1 + b₁ * ((i + 1 : ℕ) : ℝ) ^ (-γ))⁻¹ := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.prod_Ico_succ_top hm]
        have hstep := he_step m hm
        have hc_nn : 0 ≤ (1 + b₁ * ((m + 1 : ℕ) : ℝ) ^ (-γ))⁻¹ := by positivity
        calc e (m + 1) ≤ (1 + b₁ * ((m + 1 : ℕ) : ℝ) ^ (-γ))⁻¹ * e m := hstep
          _ ≤ (1 + b₁ * ((m + 1 : ℕ) : ℝ) ^ (-γ))⁻¹ *
                (e k₀ * ∏ i ∈ Finset.Ico k₀ m, (1 + b₁ * ((i + 1 : ℕ) : ℝ) ^ (-γ))⁻¹) :=
              mul_le_mul_of_nonneg_left ih hc_nn
          _ = e k₀ * ((∏ i ∈ Finset.Ico k₀ m, (1 + b₁ * ((i + 1 : ℕ) : ℝ) ^ (-γ))⁻¹) *
                (1 + b₁ * ((m + 1 : ℕ) : ℝ) ^ (-γ))⁻¹) := by ring
    have hek0 : e k₀ ≤ A := hk₀_le k₀ le_rfl
    have hprod := prod_Ico_tail_inv_one_add_rpow_le hb₁ hγ0 hγ1 hge
    calc e k ≤ e k₀ * ∏ i ∈ Finset.Ico k₀ k, (1 + b₁ * ((i + 1 : ℕ) : ℝ) ^ (-γ))⁻¹ :=
          hind k hge
      _ ≤ A * ((1 + b₁) ^ (-phiRate γ k) * (1 + b₁) ^ k₀) :=
          mul_le_mul hek0 hprod (by positivity) hA
      _ = (1 + b₁) ^ (-phiRate γ k) * (1 + b₁) ^ k₀ * A := by ring

/-- **Sharp repair of `main.tex` Lemma `\label{lemma_toulis}`**: for `0 ≤ a₁`, `0 < b₁`,
`0 < β ≤ 1`, `β < α`, `1 < α`, `1 ≤ n₀`, if `toulisDelta α β b₁ n ≤ 1 / 2` for all
`n ≥ max 2 n₀`, then any nonnegative sequence satisfying
`y_k ≤ (1 + b₁ k^(-β))⁻¹ y_{k-1} + a₁ k^(-α)` satisfies
`y_k ≤ 2 (a₁ (1 + b₁) / b₁) k^(-(α - β)) + (1 + b₁)^(-phiRate β k) (y_0 + (1 + b₁)^n₀ A)`. -/
theorem toulis_rec_bound_subharmonic {y : ℕ → ℝ} {α β a₁ b₁ : ℝ} {n₀ : ℕ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 < b₁) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hαβ : β < α) (hα1 : 1 < α) (hn₀ : 1 ≤ n₀)
    (hδ : ∀ n : ℕ, max 2 n₀ ≤ n → toulisDelta α β b₁ n ≤ 1 / 2)
    (hy : ∀ k : ℕ, 0 ≤ y k)
    (hrec : ∀ k : ℕ, 1 ≤ k →
      y k ≤ (1 + b₁ * (k : ℝ) ^ (-β))⁻¹ * y (k - 1) + a₁ * (k : ℝ) ^ (-α))
    (k : ℕ) :
    y k ≤ 2 * (a₁ * (1 + b₁) / b₁) * (k : ℝ) ^ (-(α - β)) +
      (1 + b₁) ^ (-phiRate β k) *
        (y 0 + (1 + b₁) ^ n₀ * (a₁ * ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-α))) := by
  have _ := hαβ
  let c : ℕ → ℝ := fun n ↦ (1 + b₁ * (n : ℝ) ^ (-β))⁻¹
  let a : ℕ → ℝ := fun n ↦ a₁ * (n : ℝ) ^ (-α)
  let B : ℝ := 2 * (a₁ * (1 + b₁) / b₁)
  let p : ℝ := α - β
  let A : ℝ := a₁ * ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-α)
  have hc0 : ∀ n, 0 ≤ c n := fun n ↦ by positivity
  have hc1 : ∀ n, c n ≤ 1 := fun n ↦ by
    rw [inv_le_one_iff₀]; right
    have : 0 ≤ b₁ * (n : ℝ) ^ (-β) := by positivity
    linarith
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦ by positivity
  have hasum : Summable (fun i : ℕ ↦ a (i + 1)) := by
    have hnat : Summable (fun i : ℕ ↦ (i : ℝ) ^ (-α)) := by
      rw [Real.summable_nat_rpow]; linarith
    exact ((summable_nat_add_iff 1).mpr hnat).mul_left a₁
  have htsum_a : ∑' i : ℕ, a (i + 1) = A := by
    simpa [a, A] using (tsum_mul_left : (∑' i : ℕ, a₁ * ((i + 1 : ℕ) : ℝ) ^ (-α)) = A)
  have hA0 : 0 ≤ A := by
    rw [← htsum_a]
    exact tsum_nonneg fun i ↦ ha0 (i + 1)
  have hsplit := le_splitHomog_add_splitForced hc0 hrec k
  have hhom : splitHomog c (y 0) k ≤ (1 + b₁) ^ (-phiRate β k) * y 0 := by
    rw [splitHomog_eq_mul_prod]
    have hprod := prod_inv_one_add_rpow_le hb₁ hβ0.le hβ1 k
    have hprod' : ∏ i ∈ Finset.range k, c (i + 1) ≤ (1 + b₁) ^ (-phiRate β k) := by
      simpa [c, Nat.cast_add, Nat.cast_one] using hprod
    calc y 0 * ∏ i ∈ Finset.range k, c (i + 1)
        ≤ y 0 * (1 + b₁) ^ (-phiRate β k) := mul_le_mul_of_nonneg_left hprod' (hy 0)
      _ = (1 + b₁) ^ (-phiRate β k) * y 0 := mul_comm _ _
  let w : ℕ → ℝ := splitForced c a
  let e : ℕ → ℝ := fun n ↦ max (w n - B * (n : ℝ) ^ (-p)) 0
  have he_nn : ∀ n, 0 ≤ e n := fun n ↦ le_max_right _ _
  have hk₀_le : ∀ j ≤ n₀, e j ≤ A := by
    intro j _
    refine max_le ?_ hA0
    have hwA : w j ≤ A := htsum_a ▸ splitForced_le_sum hc1 hc0 ha0 hasum j
    have hBnn : 0 ≤ B * (j : ℝ) ^ (-p) := by positivity
    linarith
  have he_step : ∀ m : ℕ, n₀ ≤ m → e (m + 1) ≤ c (m + 1) * e m := by
    intro m hm
    let n : ℕ := m + 1
    have hn2 : max 2 n₀ ≤ n := by omega
    have hδn := hδ n hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hbn_le : b₁ * (n : ℝ) ^ (-β) ≤ b₁ := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hr : (n : ℝ) ^ (-β) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hn1 (neg_nonpos.mpr hβ0.le)
      nlinarith
    have hbn_pos : 0 < 1 + b₁ * (n : ℝ) ^ (-β) := by positivity
    have hstep_B : c n * (B * (m : ℝ) ^ (-p)) + a n ≤ B * (n : ℝ) ^ (-p) := by
      rw [← mul_le_mul_iff_right₀ hbn_pos]
      have hc_eq : c n * (1 + b₁ * (n : ℝ) ^ (-β)) = 1 := inv_mul_cancel₀ hbn_pos.ne'
      have hmul : (1 + b₁ * (n : ℝ) ^ (-β)) * (c n * (B * (m : ℝ) ^ (-p)) + a n) =
          B * (m : ℝ) ^ (-p) + a n * (1 + b₁ * (n : ℝ) ^ (-β)) := by
        calc (1 + b₁ * (n : ℝ) ^ (-β)) * (c n * (B * (m : ℝ) ^ (-p)) + a n)
            = (c n * (1 + b₁ * (n : ℝ) ^ (-β))) * (B * (m : ℝ) ^ (-p)) +
                a n * (1 + b₁ * (n : ℝ) ^ (-β)) := by ring
          _ = B * (m : ℝ) ^ (-p) + a n * (1 + b₁ * (n : ℝ) ^ (-β)) := by rw [hc_eq, one_mul]
      rw [hmul, mul_add]
      have hr_prod : (n : ℝ) ^ (-p) * (b₁ * (n : ℝ) ^ (-β)) = b₁ * (n : ℝ) ^ (-α) := by
        have hsum : -p + -β = -α := by simp [p]; ring
        rw [mul_left_comm, ← Real.rpow_add hn_pos, hsum]
      have hr_rhs : (1 + b₁ * (n : ℝ) ^ (-β)) * (B * (n : ℝ) ^ (-p)) =
          B * (n : ℝ) ^ (-p) + a₁ * (n : ℝ) ^ (-α) * (2 * (1 + b₁)) := by
        calc (1 + b₁ * (n : ℝ) ^ (-β)) * (B * (n : ℝ) ^ (-p))
            = B * (n : ℝ) ^ (-p) + B * ((n : ℝ) ^ (-p) * (b₁ * (n : ℝ) ^ (-β))) := by ring
          _ = B * (n : ℝ) ^ (-p) + B * (b₁ * (n : ℝ) ^ (-α)) := by rw [hr_prod]
          _ = B * (n : ℝ) ^ (-p) + a₁ * (n : ℝ) ^ (-α) * (2 * (1 + b₁)) := by
              simp [B]; field_simp [hb₁.ne']
      have hm_eq : (m : ℝ) = ((n - 1 : ℕ) : ℝ) := by simp [n]
      have hdelta_eq : B * ((m : ℝ) ^ (-p) - (n : ℝ) ^ (-p)) =
          a₁ * (n : ℝ) ^ (-α) * (2 * (1 + b₁) * toulisDelta α β b₁ n) := by
        rw [hm_eq, toulisDelta_def]
        have hna : (n : ℝ) ^ α * (n : ℝ) ^ (-α) = 1 := by
          rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
        have hB_eq : B = a₁ * (2 * (1 + b₁) / b₁) := by simp [B]; ring
        rw [hB_eq]
        calc a₁ * (2 * (1 + b₁) / b₁) * (((n - 1 : ℕ) : ℝ) ^ (-p) - (n : ℝ) ^ (-p))
            = a₁ * 1 * (2 * (1 + b₁) * (1 / b₁ *
                (((n - 1 : ℕ) : ℝ) ^ (-p) - (n : ℝ) ^ (-p)))) := by ring
          _ = a₁ * ((n : ℝ) ^ α * (n : ℝ) ^ (-α)) * (2 * (1 + b₁) * (1 / b₁ *
                (((n - 1 : ℕ) : ℝ) ^ (-p) - (n : ℝ) ^ (-p)))) := by rw [hna]
          _ = a₁ * (n : ℝ) ^ (-α) * (2 * (1 + b₁) * ((n : ℝ) ^ α / b₁ *
                (((n - 1 : ℕ) : ℝ) ^ (-p) - (n : ℝ) ^ (-p)))) := by ring
      have hmain : B * ((m : ℝ) ^ (-p) - (n : ℝ) ^ (-p)) + a n * (1 + b₁ * (n : ℝ) ^ (-β)) ≤
          a₁ * (n : ℝ) ^ (-α) * (2 * (1 + b₁)) := by
        rw [hdelta_eq]
        simp only [a]
        have hcoeff : 2 * (1 + b₁) * toulisDelta α β b₁ n + (1 + b₁ * (n : ℝ) ^ (-β)) ≤
            2 * (1 + b₁) := by nlinarith
        have hann : 0 ≤ a₁ * (n : ℝ) ^ (-α) := by positivity
        nlinarith
      rw [hr_rhs]
      linarith
    have hw_step : w n - B * (n : ℝ) ^ (-p) ≤ c n * e m := by
      have hw_def : w n = c n * w m + a n := rfl
      have hwm : w m ≤ B * (m : ℝ) ^ (-p) + e m := by
        have := le_max_left (w m - B * (m : ℝ) ^ (-p)) 0
        linarith
      calc w n - B * (n : ℝ) ^ (-p)
          = c n * w m + a n - B * (n : ℝ) ^ (-p) := by rw [hw_def]
        _ ≤ c n * (B * (m : ℝ) ^ (-p) + e m) + a n - B * (n : ℝ) ^ (-p) := by gcongr
        _ = c n * e m + (c n * (B * (m : ℝ) ^ (-p)) + a n - B * (n : ℝ) ^ (-p)) := by ring
        _ ≤ c n * e m := by linarith
    exact max_le hw_step (mul_nonneg (hc0 n) (he_nn m))
  have hek := tail_contraction_le hb₁ hβ0.le hβ1 hA0 n₀ hk₀_le
    (fun m hm ↦ by simpa [c, Nat.cast_add, Nat.cast_one] using he_step m hm) k
  have hw_le : w k ≤ B * (k : ℝ) ^ (-p) + (1 + b₁) ^ (-phiRate β k) * ((1 + b₁) ^ n₀ * A) := by
    have : w k - B * (k : ℝ) ^ (-p) ≤ e k := le_max_left _ _
    linarith
  calc y k ≤ splitHomog c (y 0) k + w k := hsplit
    _ ≤ (1 + b₁) ^ (-phiRate β k) * y 0 +
          (B * (k : ℝ) ^ (-p) + (1 + b₁) ^ (-phiRate β k) * ((1 + b₁) ^ n₀ * A)) :=
        add_le_add hhom hw_le
    _ = B * (k : ℝ) ^ (-p) + (1 + b₁) ^ (-phiRate β k) * (y 0 + (1 + b₁) ^ n₀ * A) := by ring

/-- **Harmonic case (`γ = 1`)** of the polynomial-stepsize recurrence bound (`main.tex`
Theorem `\label{finite_para}` at `γ = 1`): for all `a₁ ≥ 0` and `b₁ > 0`, there exists `k₀ ≥ 1`
such that `y_k ≤ 2 (a₁ (1 + b₁) / b₁) k⁻¹ + (1 + b₁)^(-phiRate 1 k) (y_0 + (1 + b₁)^k₀ A)`. -/
theorem toulis_rec_bound_harmonic {y : ℕ → ℝ} {a₁ b₁ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 < b₁) (hy : ∀ k : ℕ, 0 ≤ y k)
    (hrec : ∀ k : ℕ, 1 ≤ k →
      y k ≤ (1 + b₁ * (k : ℝ) ^ (-1 : ℝ))⁻¹ * y (k - 1) + a₁ * (k : ℝ) ^ (-2 : ℝ)) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k : ℕ,
      y k ≤ 2 * (a₁ * (1 + b₁) / b₁) * (k : ℝ) ^ (-1 : ℝ) +
        (1 + b₁) ^ (-phiRate 1 k) *
          (y 0 + (1 + b₁) ^ k₀ * (a₁ * ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-2 : ℝ))) := by
  let c : ℕ → ℝ := fun n ↦ (1 + b₁ * (n : ℝ) ^ (-1 : ℝ))⁻¹
  let a : ℕ → ℝ := fun n ↦ a₁ * (n : ℝ) ^ (-2 : ℝ)
  let B : ℝ := 2 * (a₁ * (1 + b₁) / b₁)
  let S₀ : ℝ := ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-2 : ℝ)
  let A : ℝ := a₁ * S₀
  have hc0 : ∀ n, 0 ≤ c n := fun n ↦ by positivity
  have hc1 : ∀ n, c n ≤ 1 := fun n ↦ by
    rw [inv_le_one_iff₀]; right
    have : 0 ≤ b₁ * (n : ℝ) ^ (-1 : ℝ) := by positivity
    linarith
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦ by positivity
  have hS₀_sum : Summable (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
    have hnat : Summable (fun i : ℕ ↦ (i : ℝ) ^ (-2 : ℝ)) := by
      rw [Real.summable_nat_rpow]; norm_num
    exact (summable_nat_add_iff 1).mpr hnat
  have hasum : Summable (fun i : ℕ ↦ a (i + 1)) := hS₀_sum.mul_left a₁
  have htsum_a : ∑' i : ℕ, a (i + 1) = A := by
    simpa [a, A, S₀] using (tsum_mul_left : (∑' i : ℕ, a₁ * ((i + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) = A)
  have hA0 : 0 ≤ A := by
    rw [← htsum_a]
    exact tsum_nonneg fun i ↦ ha0 (i + 1)
  have hhom : ∀ k : ℕ, splitHomog c (y 0) k ≤ (1 + b₁) ^ (-phiRate 1 k) * y 0 := by
    intro k
    rw [splitHomog_eq_mul_prod]
    have hprod := prod_inv_one_add_rpow_le hb₁ zero_le_one le_rfl k
    have hprod' : ∏ i ∈ Finset.range k, c (i + 1) ≤ (1 + b₁) ^ (-phiRate 1 k) := by
      simpa [c, Nat.cast_add, Nat.cast_one] using hprod
    calc y 0 * ∏ i ∈ Finset.range k, c (i + 1)
        ≤ y 0 * (1 + b₁) ^ (-phiRate 1 k) := mul_le_mul_of_nonneg_left hprod' (hy 0)
      _ = (1 + b₁) ^ (-phiRate 1 k) * y 0 := mul_comm _ _
  by_cases hbig : Real.exp 1 - 1 ≤ b₁
  · have hb_ge : 5 / 3 ≤ b₁ := by
      have hexp := Real.exp_one_gt_d9
      linarith
    refine ⟨10, by omega, fun k ↦ ?_⟩
    let w : ℕ → ℝ := splitForced c a
    let e : ℕ → ℝ := fun n ↦ max (w n - B * (n : ℝ) ^ (-1 : ℝ)) 0
    have he_nn : ∀ n, 0 ≤ e n := fun n ↦ le_max_right _ _
    have hk₀_le : ∀ j ≤ 10, e j ≤ A := by
      intro j _
      refine max_le ?_ hA0
      have hwA : w j ≤ A := htsum_a ▸ splitForced_le_sum hc1 hc0 ha0 hasum j
      have hBnn : 0 ≤ B * (j : ℝ) ^ (-1 : ℝ) := by positivity
      linarith
    have he_step : ∀ m : ℕ, 10 ≤ m → e (m + 1) ≤ c (m + 1) * e m := by
      intro m hm
      let n : ℕ := m + 1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hm10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hbn_pos : 0 < 1 + b₁ * (n : ℝ) ^ (-1 : ℝ) := by positivity
      have hpoly : (n : ℝ) * (m : ℝ) * b₁ * ((1 + b₁ / (n : ℝ)) * (b₁ * (m : ℝ))) ≤
          (n : ℝ) * (m : ℝ) * b₁ * (2 * (1 + b₁) * (b₁ * (m : ℝ) - (n : ℝ))) := by
        have hq : (1 + b₁ / 11) * b₁ ≤ 2 * (1 + b₁) * (b₁ - 11 / 10) := by
          nlinarith [sq_nonneg (b₁ - 5 / 3)]
        have hn11 : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 11 ≤ n)
        have hnm : (n : ℝ) ≤ 11 / 10 * (m : ℝ) := by
          have : (n : ℝ) = (m : ℝ) + 1 := by simp [n]
          linarith
        have hb1_nn : 0 ≤ b₁ := hb₁.le
        have hstep_div : (1 + b₁ / (n : ℝ)) * b₁ ≤ (1 + b₁ / 11) * b₁ := by
          have : b₁ / (n : ℝ) ≤ b₁ / 11 := div_le_div_of_nonneg_left hb1_nn (by norm_num) hn11
          nlinarith
        have hstep_rhs : 2 * (1 + b₁) * (b₁ - 11 / 10) * (m : ℝ) ≤
            2 * (1 + b₁) * (b₁ * (m : ℝ) - (n : ℝ)) := by
          nlinarith
        have hcore : (1 + b₁ / (n : ℝ)) * (b₁ * (m : ℝ)) ≤
            2 * (1 + b₁) * (b₁ * (m : ℝ) - (n : ℝ)) := by
          nlinarith
        have hfac_nn : 0 ≤ (n : ℝ) * (m : ℝ) * b₁ := by positivity
        exact mul_le_mul_of_nonneg_left hcore hfac_nn
      have hstep_B : c n * (B * (m : ℝ) ^ (-1 : ℝ)) + a n ≤ B * (n : ℝ) ^ (-1 : ℝ) := by
        rw [← mul_le_mul_iff_right₀ hbn_pos]
        have hc_eq : c n * (1 + b₁ * (n : ℝ) ^ (-1 : ℝ)) = 1 := inv_mul_cancel₀ hbn_pos.ne'
        have ha_eq : a n = a₁ * ((n : ℝ) ^ 2)⁻¹ := by
          change a₁ * (n : ℝ) ^ (-2 : ℝ) = a₁ * ((n : ℝ) ^ 2)⁻¹
          norm_num [Real.rpow_neg hn_pos.le]
        have hmul : (1 + b₁ * (n : ℝ) ^ (-1 : ℝ)) * (c n * (B * (m : ℝ) ^ (-1 : ℝ)) + a n) =
            B * (m : ℝ)⁻¹ + a₁ * (1 + b₁ / (n : ℝ)) / (n : ℝ) ^ 2 := by
          rw [ha_eq]
          simp only [Real.rpow_neg_one] at hc_eq ⊢
          calc (1 + b₁ * (n : ℝ)⁻¹) * (c n * (B * (m : ℝ)⁻¹) + a₁ * ((n : ℝ) ^ 2)⁻¹)
              = (c n * (1 + b₁ * (n : ℝ)⁻¹)) * (B * (m : ℝ)⁻¹) +
                  a₁ * ((n : ℝ) ^ 2)⁻¹ * (1 + b₁ * (n : ℝ)⁻¹) := by ring
            _ = B * (m : ℝ)⁻¹ + a₁ * (1 + b₁ / (n : ℝ)) / (n : ℝ) ^ 2 := by
                rw [hc_eq]; ring
        have hrhs : (1 + b₁ * (n : ℝ) ^ (-1 : ℝ)) * (B * (n : ℝ) ^ (-1 : ℝ)) =
            B * (n : ℝ)⁻¹ + 2 * a₁ * (1 + b₁) / (n : ℝ) ^ 2 := by
          simp only [Real.rpow_neg_one, B]
          field_simp [hb₁.ne', hn_pos.ne']
        rw [hmul, hrhs]
        have hcore' : (1 + b₁ / (n : ℝ)) * (b₁ * (m : ℝ)) ≤
            2 * (1 + b₁) * (b₁ * (m : ℝ) - (n : ℝ)) := by
          have hpos_f : 0 < (n : ℝ) * (m : ℝ) * b₁ := by positivity
          exact (mul_le_mul_iff_right₀ hpos_f).mp hpoly
        have hdiv : a₁ * (1 + b₁ / (n : ℝ)) / (n : ℝ) ^ 2 ≤
            2 * a₁ * (1 + b₁) * (b₁ * (m : ℝ) - (n : ℝ)) / (b₁ * (m : ℝ) * (n : ℝ) ^ 2) := by
          have h1 : a₁ * ((1 + b₁ / (n : ℝ)) * (b₁ * (m : ℝ))) * (n : ℝ) ^ 2 ≤
              a₁ * (2 * (1 + b₁) * (b₁ * (m : ℝ) - (n : ℝ))) * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcore' ha₁)
              (sq_nonneg (n : ℝ))
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        have hdiff_eq :
            2 * a₁ * (1 + b₁) * (b₁ * (m : ℝ) - (n : ℝ)) / (b₁ * (m : ℝ) * (n : ℝ) ^ 2) =
              2 * a₁ * (1 + b₁) / (n : ℝ) ^ 2 - (B * (m : ℝ)⁻¹ - B * (n : ℝ)⁻¹) := by
          have hnm_eq : (n : ℝ) = (m : ℝ) + 1 := by simp [n]
          simp only [B]
          field_simp [hb₁.ne', hm_pos.ne', hn_pos.ne']
          rw [hnm_eq]; ring
        linarith
      have hw_step : w n - B * (n : ℝ) ^ (-1 : ℝ) ≤ c n * e m := by
        have hw_def : w n = c n * w m + a n := rfl
        have hwm : w m ≤ B * (m : ℝ) ^ (-1 : ℝ) + e m := by
          have := le_max_left (w m - B * (m : ℝ) ^ (-1 : ℝ)) 0
          linarith
        calc w n - B * (n : ℝ) ^ (-1 : ℝ)
            = c n * w m + a n - B * (n : ℝ) ^ (-1 : ℝ) := by rw [hw_def]
          _ ≤ c n * (B * (m : ℝ) ^ (-1 : ℝ) + e m) + a n - B * (n : ℝ) ^ (-1 : ℝ) := by
              gcongr
          _ = c n * e m + (c n * (B * (m : ℝ) ^ (-1 : ℝ)) + a n - B * (n : ℝ) ^ (-1 : ℝ)) := by
              ring
          _ ≤ c n * e m := by linarith
      exact max_le hw_step (mul_nonneg (hc0 n) (he_nn m))
    have hek := tail_contraction_le hb₁ zero_le_one le_rfl hA0 10 hk₀_le
      (fun m hm ↦ by simpa [c, Nat.cast_add, Nat.cast_one] using he_step m hm) k
    have hw_le : w k ≤
        B * (k : ℝ) ^ (-1 : ℝ) + (1 + b₁) ^ (-phiRate 1 k) * ((1 + b₁) ^ 10 * A) := by
      have : w k - B * (k : ℝ) ^ (-1 : ℝ) ≤ e k := le_max_left _ _
      linarith
    calc y k ≤ splitHomog c (y 0) k + w k := le_splitHomog_add_splitForced hc0 hrec k
      _ ≤ (1 + b₁) ^ (-phiRate 1 k) * y 0 +
            (B * (k : ℝ) ^ (-1 : ℝ) + (1 + b₁) ^ (-phiRate 1 k) * ((1 + b₁) ^ 10 * A)) :=
          add_le_add (hhom k) hw_le
      _ = B * (k : ℝ) ^ (-1 : ℝ) + (1 + b₁) ^ (-phiRate 1 k) * (y 0 + (1 + b₁) ^ 10 * A) := by
          ring
  · have hlt : b₁ < Real.exp 1 - 1 := lt_of_not_ge hbig
    let η : ℝ := Real.log (1 + b₁)
    have hb1 : 1 < 1 + b₁ := by linarith
    have hb1_lt : 1 + b₁ < Real.exp 1 := by linarith
    have hη_pos : 0 < η := Real.log_pos hb1
    have hη_lt : η < 1 := by
      calc η = Real.log (1 + b₁) := rfl
        _ < Real.log (Real.exp 1) := Real.log_lt_log (by linarith) hb1_lt
        _ = 1 := Real.log_exp 1
    have hsum_eta : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (-(2 - η))) := by
      have hnat : Summable (fun j : ℕ ↦ (j : ℝ) ^ (-(2 - η))) := by
        rw [Real.summable_nat_rpow]; linarith
      exact (summable_nat_add_iff 1).mpr hnat
    let Sη : ℝ := (2 : ℝ) ^ η * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-(2 - η))
    have hS₀_pos : 0 < S₀ := hS₀_sum.tsum_pos (fun _ ↦ by positivity) 0 (by simp)
    have htend : Tendsto (fun m : ℕ ↦ (1 + b₁) ^ m * S₀) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hb1).atTop_mul_const hS₀_pos
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop Sη)
    let k₀ : ℕ := max 1 M
    have hk₀_pos : 0 < k₀ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 M)
    have hSη_le : Sη ≤ (1 + b₁) ^ k₀ * S₀ := hM k₀ (le_max_right 1 M)
    refine ⟨k₀, hk₀_pos, fun k ↦ ?_⟩
    have hw_le : splitForced c a k ≤ (1 + b₁) ^ (-phiRate 1 k) * ((1 + b₁) ^ k₀ * A) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp only [splitForced, phiRate_one, Nat.cast_zero, Real.log_zero, neg_zero,
          Real.rpow_zero, one_mul]
        exact mul_nonneg (by positivity) hA0
      · rw [splitForced_eq_sum_prod]
        have hterm : ∀ j ∈ Finset.range k,
            a (j + 1) * ∏ i ∈ Finset.Ico (j + 1) k, c (i + 1) ≤
              a₁ * (2 : ℝ) ^ η * ((j + 1 : ℕ) : ℝ) ^ (-(2 - η)) * (k : ℝ) ^ (-η) := by
          intro j hj
          have hj_lt : j < k := Finset.mem_range.mp hj
          have hjk : j + 1 ≤ k := hj_lt
          have hprod := prod_Ico_inv_one_add_rpow_le hb₁ zero_le_one (j + 1) k
          have hlog_sum := log_sub_log_le_sum_Ico_inv hjk
          have hsum_eq : ∑ i ∈ Finset.Ico (j + 1) k, ((i + 1 : ℕ) : ℝ) ^ (-1 : ℝ) =
              ∑ i ∈ Finset.Ico (j + 1) k, ((i + 1 : ℕ) : ℝ)⁻¹ :=
            Finset.sum_congr rfl fun i _ ↦ Real.rpow_neg_one _
          have hprod_le : ∏ i ∈ Finset.Ico (j + 1) k, c (i + 1) ≤
              Real.exp (-η * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log ((j + 2 : ℕ) : ℝ))) := by
            have h1 : ∏ i ∈ Finset.Ico (j + 1) k, c (i + 1) =
                ∏ i ∈ Finset.Ico (j + 1) k, (1 + b₁ * ((i + 1 : ℕ) : ℝ) ^ (-1 : ℝ))⁻¹ := rfl
            rw [h1]
            refine hprod.trans (Real.exp_le_exp.mpr ?_)
            rw [hsum_eq]
            nlinarith
          have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
          have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
          have hj2_pos : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
          have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
          have hexp_eq : Real.exp (-η * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log ((j + 2 : ℕ) : ℝ))) =
              ((j + 2 : ℕ) : ℝ) ^ η * ((k + 1 : ℕ) : ℝ) ^ (-η) := by
            rw [show -η * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log ((j + 2 : ℕ) : ℝ)) =
                Real.log ((j + 2 : ℕ) : ℝ) * η + Real.log ((k + 1 : ℕ) : ℝ) * (-η) by ring,
              Real.exp_add, Real.rpow_def_of_pos hj2_pos, Real.rpow_def_of_pos hk1_pos]
          have hj2_le : ((j + 2 : ℕ) : ℝ) ^ η ≤ (2 : ℝ) ^ η * ((j + 1 : ℕ) : ℝ) ^ η := by
            have hle : ((j + 2 : ℕ) : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by
              push_cast; linarith
            calc ((j + 2 : ℕ) : ℝ) ^ η ≤ (2 * ((j + 1 : ℕ) : ℝ)) ^ η :=
                  Real.rpow_le_rpow hj2_pos.le hle hη_pos.le
              _ = (2 : ℝ) ^ η * ((j + 1 : ℕ) : ℝ) ^ η :=
                  Real.mul_rpow (by norm_num) hj1_pos.le
          have hk_le : ((k + 1 : ℕ) : ℝ) ^ (-η) ≤ (k : ℝ) ^ (-η) := by
            refine Real.rpow_le_rpow_of_nonpos hk_pos_r ?_ (neg_nonpos.mpr hη_pos.le)
            push_cast; linarith
          have hprod_bound : ∏ i ∈ Finset.Ico (j + 1) k, c (i + 1) ≤
              (2 : ℝ) ^ η * ((j + 1 : ℕ) : ℝ) ^ η * (k : ℝ) ^ (-η) := by
            refine hprod_le.trans (hexp_eq.le.trans ?_)
            exact mul_le_mul hj2_le hk_le (by positivity) (by positivity)
          have hpow_j : ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * ((j + 1 : ℕ) : ℝ) ^ η =
              ((j + 1 : ℕ) : ℝ) ^ (-(2 - η)) := by
            rw [← Real.rpow_add hj1_pos]
            congr 1; ring
          calc a (j + 1) * ∏ i ∈ Finset.Ico (j + 1) k, c (i + 1)
              ≤ (a₁ * ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) *
                  ((2 : ℝ) ^ η * ((j + 1 : ℕ) : ℝ) ^ η * (k : ℝ) ^ (-η)) :=
                mul_le_mul_of_nonneg_left hprod_bound (ha0 (j + 1))
            _ = a₁ * (2 : ℝ) ^ η *
                  (((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * ((j + 1 : ℕ) : ℝ) ^ η) * (k : ℝ) ^ (-η) := by
                ring
            _ = a₁ * (2 : ℝ) ^ η * ((j + 1 : ℕ) : ℝ) ^ (-(2 - η)) * (k : ℝ) ^ (-η) := by
                rw [hpow_j]
        have hsum_bound : ∑ j ∈ Finset.range k,
            a (j + 1) * ∏ i ∈ Finset.Ico (j + 1) k, c (i + 1) ≤
            (k : ℝ) ^ (-η) * (a₁ * Sη) := by
          calc ∑ j ∈ Finset.range k, a (j + 1) * ∏ i ∈ Finset.Ico (j + 1) k, c (i + 1)
              ≤ ∑ j ∈ Finset.range k,
                  a₁ * (2 : ℝ) ^ η * ((j + 1 : ℕ) : ℝ) ^ (-(2 - η)) * (k : ℝ) ^ (-η) :=
                Finset.sum_le_sum hterm
            _ = (k : ℝ) ^ (-η) *
                  (a₁ * ((2 : ℝ) ^ η * ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ (-(2 - η)))) := by
                simp_rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                ring
            _ ≤ (k : ℝ) ^ (-η) * (a₁ * Sη) := by
                have hts := hsum_eta.sum_le_tsum (Finset.range k) fun j _ ↦ by positivity
                have h2nn : 0 ≤ (2 : ℝ) ^ η := by positivity
                have hknn : 0 ≤ (k : ℝ) ^ (-η) := by positivity
                have h1 : (2 : ℝ) ^ η * ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) ^ (-(2 - η)) ≤
                    Sη := by
                  simpa [Sη] using mul_le_mul_of_nonneg_left hts h2nn
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 ha₁) hknn
        have hk_eq : (k : ℝ) ^ (-η) = (1 + b₁) ^ (-phiRate 1 k) := by
          have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
          rw [phiRate_one, Real.rpow_def_of_pos hk_pos_r,
            Real.rpow_def_of_pos (by linarith : 0 < 1 + b₁)]
          congr 1; simp [η]; ring
        refine hsum_bound.trans ?_
        rw [hk_eq]
        have hmul_a : a₁ * Sη ≤ (1 + b₁) ^ k₀ * A := by
          have h1 := mul_le_mul_of_nonneg_left hSη_le ha₁
          simpa [A, mul_left_comm, mul_assoc] using h1
        exact mul_le_mul_of_nonneg_left hmul_a (by positivity)
    have hB_nn : 0 ≤ B * (k : ℝ) ^ (-1 : ℝ) := by positivity
    calc y k ≤ splitHomog c (y 0) k + splitForced c a k :=
          le_splitHomog_add_splitForced hc0 hrec k
      _ ≤ (1 + b₁) ^ (-phiRate 1 k) * y 0 + (1 + b₁) ^ (-phiRate 1 k) * ((1 + b₁) ^ k₀ * A) :=
          add_le_add (hhom k) hw_le
      _ ≤ B * (k : ℝ) ^ (-1 : ℝ) + (1 + b₁) ^ (-phiRate 1 k) * (y 0 + (1 + b₁) ^ k₀ * A) := by
          linarith

/-- **Unified polynomial-stepsize recurrence bound (`main.tex` Theorem `\label{finite_para}`)**
valid unconditionally for all `1 / 2 < γ ≤ 1`, `a₁ ≥ 0`, and `b₁ > 0`. -/
theorem toulis_rec_bound_param {y : ℕ → ℝ} {γ a₁ b₁ : ℝ}
    (hγ0 : 1 / 2 < γ) (hγ1 : γ ≤ 1) (ha₁ : 0 ≤ a₁) (hb₁ : 0 < b₁) (hy : ∀ k : ℕ, 0 ≤ y k)
    (hrec : ∀ k : ℕ, 1 ≤ k →
      y k ≤ (1 + b₁ * (k : ℝ) ^ (-γ))⁻¹ * y (k - 1) + a₁ * (k : ℝ) ^ (-(2 * γ))) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k : ℕ,
      y k ≤ 2 * (a₁ * (1 + b₁) / b₁) * (k : ℝ) ^ (-γ) +
        (1 + b₁) ^ (-phiRate γ k) *
          (y 0 + (1 + b₁) ^ k₀ * (a₁ * ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-(2 * γ)))) := by
  by_cases hlt : γ < 1
  · have hβ0 : 0 < γ := by linarith
    have hαβ : γ < 2 * γ := by linarith
    have hα1 : 1 < 2 * γ := by linarith
    have hα_le : 2 * γ ≤ 1 + γ := by linarith
    obtain ⟨n₀, hn₀, hδ⟩ := exists_toulisDelta_le_half hβ0 hlt hαβ hα_le hb₁
    refine ⟨n₀, by omega, fun k ↦ ?_⟩
    have hsub := toulis_rec_bound_subharmonic ha₁ hb₁ hβ0 hlt.le hαβ hα1 (by omega)
      (fun n hn ↦ hδ n ((le_max_right 2 n₀).trans hn)) hy hrec k
    simpa [show -(2 * γ - γ) = -γ by ring] using hsub
  · have hγ : γ = 1 := le_antisymm hγ1 (not_lt.mp hlt)
    subst hγ
    simpa [show (-(2 * (1 : ℝ))) = -2 by norm_num] using
      toulis_rec_bound_harmonic ha₁ hb₁ hy
        (by simpa [show (-(2 * (1 : ℝ))) = -2 by norm_num] using hrec)

end ToulisRecurrence

/-! ### Asymptotic convergence rate regimes (`main.tex` Table `\label{cov_rates}`) -/

section ConvergenceRates

/-- For `γ < 1` and `b₁ > 0`, the initial-error forgetting term `(1 + b₁) ^ (-phiRate γ k)`
is `o(k ^ (-γ))` (hence `O(k ^ (-γ))`) as `k → ∞` (`main.tex:289`, `Table cov_rates`). -/
theorem isLittleO_rpow_neg_phiRate_of_lt_one {γ b₁ : ℝ} (hγ : γ < 1) (hb₁ : 0 < b₁) :
    (fun k : ℕ ↦ (1 + b₁) ^ (-phiRate γ k)) =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-γ) := by
  have hb1 : 0 < 1 + b₁ := by linarith
  have hc : 0 < Real.log (1 + b₁) := Real.log_pos (by linarith)
  have hq : 0 < 1 - γ := sub_pos.mpr hγ
  have hbase := isLittleO_exp_neg_mul_rpow_atTop hc (-γ / (1 - γ))
  have hcomp := hbase.comp_tendsto
    ((tendsto_rpow_atTop hq).comp tendsto_natCast_atTop_atTop)
  refine hcomp.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    simp only [Function.comp_apply, phiRate_of_lt_one hγ, Real.rpow_def_of_pos hb1]
    congr 1; ring
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    simp only [Function.comp_apply, ← Real.rpow_mul hk_pos.le]
    congr 1
    field_simp [hq.ne']

/-- For `γ < 1` and `b₁ > 0`, `(1 + b₁) ^ (-(phiRate γ k / 2))` is `o(k ^ (-(γ / 2)))`. -/
theorem isLittleO_rpow_neg_half_phiRate_of_lt_one {γ b₁ : ℝ} (hγ : γ < 1) (hb₁ : 0 < b₁) :
    (fun k : ℕ ↦ (1 + b₁) ^ (-(phiRate γ k / 2))) =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(γ / 2)) := by
  have hb1 : 0 < 1 + b₁ := by linarith
  have hc : 0 < Real.log (1 + b₁) / 2 := div_pos (Real.log_pos (by linarith)) (by norm_num)
  have hq : 0 < 1 - γ := sub_pos.mpr hγ
  have hbase := isLittleO_exp_neg_mul_rpow_atTop hc (-(γ / 2) / (1 - γ))
  have hcomp := hbase.comp_tendsto
    ((tendsto_rpow_atTop hq).comp tendsto_natCast_atTop_atTop)
  refine hcomp.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    simp only [Function.comp_apply, phiRate_of_lt_one hγ, Real.rpow_def_of_pos hb1]
    congr 1; ring
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    simp only [Function.comp_apply, ← Real.rpow_mul hk_pos.le]
    congr 1
    field_simp [hq.ne']

/-- For `γ = 1`, `b₁ > 0`, and `k ≥ 1`, `(1 + b₁) ^ (-phiRate 1 k) = k ^ (-log (1 + b₁))`. -/
theorem rpow_neg_phiRate_one_eq {b₁ : ℝ} (hb₁ : 0 < b₁) {k : ℕ} (hk : 1 ≤ k) :
    (1 + b₁) ^ (-phiRate 1 k) = (k : ℝ) ^ (-Real.log (1 + b₁)) := by
  have hb1 : 0 < 1 + b₁ := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [phiRate_one, Real.rpow_def_of_pos hb1, Real.rpow_def_of_pos hk_pos]
  congr 1; ring

/-- Combined asymptotic parameter-error rate (`main.tex` Table `\label{cov_rates}`, row 1):
for `0 < b₁`, `γ ≤ 1`, and constants `C₁, C₂`,
`C₁ k^(-γ) + C₂ (1 + b₁)^(-phiRate γ k)` is `O(k^(-γ))` for `γ < 1`, and
`O(k^(-min 1 (log (1 + b₁))))` for `γ = 1`. -/
theorem isBigO_rpow_neg_add_phiRate {γ b₁ C₁ C₂ : ℝ} (hγ1 : γ ≤ 1) (hb₁ : 0 < b₁) :
    (fun k : ℕ ↦ C₁ * (k : ℝ) ^ (-γ) + C₂ * (1 + b₁) ^ (-phiRate γ k)) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (if γ < 1 then -γ else -min 1 (Real.log (1 + b₁))) := by
  by_cases hlt : γ < 1
  · simp only [hlt, ↓reduceIte]
    have h1 : (fun k : ℕ ↦ C₁ * (k : ℝ) ^ (-γ)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-γ) :=
      (Asymptotics.isBigO_refl _ _).const_mul_left C₁
    have h2 : (fun k : ℕ ↦ C₂ * (1 + b₁) ^ (-phiRate γ k)) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-γ) :=
      (isLittleO_rpow_neg_phiRate_of_lt_one hlt hb₁).isBigO.const_mul_left C₂
    exact h1.add h2
  · have hγ : γ = 1 := le_antisymm hγ1 (not_lt.mp hlt)
    subst hγ
    simp only [lt_irrefl, ↓reduceIte]
    have h1 : (fun k : ℕ ↦ C₁ * (k : ℝ) ^ (-1 : ℝ)) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-min 1 (Real.log (1 + b₁))) := by
      refine Asymptotics.IsBigO.of_bound |C₁| ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have hr : (k : ℝ) ^ (-1 : ℝ) ≤ (k : ℝ) ^ (-min 1 (Real.log (1 + b₁))) :=
        Real.rpow_le_rpow_of_exponent_le hk1 (by linarith [min_le_left (1 : ℝ) (Real.log (1 + b₁))])
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hr (abs_nonneg C₁)
    have h2 : (fun k : ℕ ↦ C₂ * (1 + b₁) ^ (-phiRate 1 k)) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-min 1 (Real.log (1 + b₁))) := by
      refine Asymptotics.IsBigO.of_bound |C₂| ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      rw [rpow_neg_phiRate_one_eq hb₁ hk]
      have hr : (k : ℝ) ^ (-Real.log (1 + b₁)) ≤ (k : ℝ) ^ (-min 1 (Real.log (1 + b₁))) :=
        Real.rpow_le_rpow_of_exponent_le hk1
          (by linarith [min_le_right (1 : ℝ) (Real.log (1 + b₁))])
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hr (abs_nonneg C₂)
    exact h1.add h2

/-- Combined asymptotic objective-error rate (`main.tex` Table `\label{cov_rates}`, row 2):
for `0 < γ ≤ 1`, `0 < b₁`, and constants `D₁, D₂, D₃, D₄`, the four-term bound of
Theorem `\ref{finite_F}` is `O(k^(-γ/2))` for `γ < 1` and
`O(k^(-min (1/2) (1/2 * log (1 + b₁))))` for `γ = 1`. -/
theorem isBigO_rpow_neg_half_add_phiRate {γ b₁ D₁ D₂ D₃ D₄ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hb₁ : 0 < b₁) :
    (fun k : ℕ ↦ D₁ * (k : ℝ) ^ (-(γ / 2)) + D₂ * (1 + b₁) ^ (-(phiRate γ k / 2)) +
        D₃ * (k : ℝ) ^ (-γ) + D₄ * (1 + b₁) ^ (-phiRate γ k)) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^
        (if γ < 1 then -(γ / 2) else -min (1 / 2 : ℝ) (1 / 2 * Real.log (1 + b₁))) := by
  have hb1 : 0 < 1 + b₁ := by linarith
  have hlog : 0 < Real.log (1 + b₁) := Real.log_pos (by linarith)
  by_cases hlt : γ < 1
  · simp only [hlt, ↓reduceIte]
    have h1 : (fun k : ℕ ↦ D₁ * (k : ℝ) ^ (-(γ / 2))) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-(γ / 2)) :=
      (Asymptotics.isBigO_refl _ _).const_mul_left D₁
    have h2 : (fun k : ℕ ↦ D₂ * (1 + b₁) ^ (-(phiRate γ k / 2))) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-(γ / 2)) :=
      (isLittleO_rpow_neg_half_phiRate_of_lt_one hlt hb₁).isBigO.const_mul_left D₂
    have h3 : (fun k : ℕ ↦ D₃ * (k : ℝ) ^ (-γ)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(γ / 2)) := by
      refine Asymptotics.IsBigO.of_bound |D₃| ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have hr : (k : ℝ) ^ (-γ) ≤ (k : ℝ) ^ (-(γ / 2)) :=
        Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hr (abs_nonneg D₃)
    have h4 : (fun k : ℕ ↦ D₄ * (1 + b₁) ^ (-phiRate γ k)) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-(γ / 2)) := by
      have ho := (isLittleO_rpow_neg_phiRate_of_lt_one hlt hb₁).isBigO
      have hsub : (fun k : ℕ ↦ (k : ℝ) ^ (-γ)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(γ / 2)) := by
        refine Asymptotics.IsBigO.of_bound 1 ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
        rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
      exact (ho.trans hsub).const_mul_left D₄
    exact ((h1.add h2).add h3).add h4
  · have hγ : γ = 1 := le_antisymm hγ1 (not_lt.mp hlt)
    subst hγ
    simp only [lt_irrefl, ↓reduceIte]
    let μr := min (1 / 2 : ℝ) (1 / 2 * Real.log (1 + b₁))
    have h1 : (fun k : ℕ ↦ D₁ * (k : ℝ) ^ (-(1 / 2 : ℝ))) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-μr) := by
      refine Asymptotics.IsBigO.of_bound |D₁| ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have hr : (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (k : ℝ) ^ (-μr) :=
        Real.rpow_le_rpow_of_exponent_le hk1
          (by linarith [min_le_left (1 / 2 : ℝ) (1 / 2 * Real.log (1 + b₁))])
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hr (abs_nonneg D₁)
    have h2 : (fun k : ℕ ↦ D₂ * (1 + b₁) ^ (-(phiRate 1 k / 2))) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-μr) := by
      refine Asymptotics.IsBigO.of_bound |D₂| ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have heq : (1 + b₁) ^ (-(phiRate 1 k / 2)) = (k : ℝ) ^ (-(1 / 2 * Real.log (1 + b₁))) := by
        rw [phiRate_one, Real.rpow_def_of_pos hb1, Real.rpow_def_of_pos hk_pos]
        congr 1; ring
      rw [heq]
      have hr : (k : ℝ) ^ (-(1 / 2 * Real.log (1 + b₁))) ≤ (k : ℝ) ^ (-μr) :=
        Real.rpow_le_rpow_of_exponent_le hk1
          (by linarith [min_le_right (1 / 2 : ℝ) (1 / 2 * Real.log (1 + b₁))])
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hr (abs_nonneg D₂)
    have h3 : (fun k : ℕ ↦ D₃ * (k : ℝ) ^ (-1 : ℝ)) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-μr) := by
      refine Asymptotics.IsBigO.of_bound |D₃| ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have hr : (k : ℝ) ^ (-1 : ℝ) ≤ (k : ℝ) ^ (-μr) :=
        Real.rpow_le_rpow_of_exponent_le hk1
          (by linarith [min_le_left (1 / 2 : ℝ) (1 / 2 * Real.log (1 + b₁))])
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hr (abs_nonneg D₃)
    have h4 : (fun k : ℕ ↦ D₄ * (1 + b₁) ^ (-phiRate 1 k)) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-μr) := by
      refine Asymptotics.IsBigO.of_bound |D₄| ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      rw [rpow_neg_phiRate_one_eq hb₁ hk]
      have hr : (k : ℝ) ^ (-Real.log (1 + b₁)) ≤ (k : ℝ) ^ (-μr) :=
        Real.rpow_le_rpow_of_exponent_le hk1
          (by linarith [min_le_right (1 / 2 : ℝ) (1 / 2 * Real.log (1 + b₁))])
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hr (abs_nonneg D₄)
    exact ((h1.add h2).add h3).add h4

end ConvergenceRates

end Papers.arxiv_2210_12277


