module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Hannah E. Burson,
   Amanda Folsom, Chi-Yun Hsu, Isabella Negrini, Boya Wen, "Mock theta functions and related
   combinatorics", arXiv:2202.03329, https://arxiv.org/abs/2202.03329. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03329.PhiPropAs

/-!
# Analytic Proof of Proposition 5.4 and Lemma 5.6 for $\phi(q)$

This module formalizes in Lean under standard Lean axioms Lemma 5.6 and the Section 5.3.2
analytic proof of Proposition 5.4 ($b_n \le b_{n-1} + b_{n-4}$ for $n \ge 9$, where
$F_2(q) = \sum_{n=1}^\infty b_n q^n$) for `arXiv:2202.03329v2`.

## Main declarations

- `phiFmPS`, `phiGmOrderBound`, `phiGmPS`: Lemma 5.6 polynomials and remainder series.
- `puncturedOddProd_mul_poly_eq`, `seriesNonneg_phiGmPS`, `coeff_phiGmPS_eq_zero_of_lt`:
  Lemma 5.6 decomposition, coefficient non-negativity, and order lower bounds.
- `seriesNonnegExcept_poly_mul_phiF2PS`, `seriesNonnegExcept_poly_mul_phiF2PS_range`,
  `coeff_phiF2PS_le_sub_one_add_sub_four`: analytic proof of $(q^4 + q - 1) F_2(q) \succeq_S 0$
  and $b_n \le b_{n-1} + b_{n-4}$ for $n \ge 9$.

## Source correspondence

`main.tex` (`arXiv:2202.03329v2`), Section 5.1 (lines 621--622)
and Section 5.3.2 (lines 863--952).
-/

public section

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology
namespace Papers.arxiv_2202_03329

open Finset (mem_range prod_congr prod_range_one prod_range_succ prod_range_zero sum_range_succ)
open PowerSeries (X coeff coeff_X_pow coeff_X_pow_mul' coeff_mul coeff_one min_order_le_order_add)
open PowerSeries.WithPiTopology (continuous_coeff
  multipliable_one_add_of_tendsto_order_atTop_nhds_top summable_of_tendsto_order_atTop_nhds_top)

private abbrev PS := PowerSeries ℤ
private abbrev iteL := @ite_eq_left
private abbrev iteR := @ite_eq_right
private abbrev Fr := Finset.range

/-! ### Definitions for Lemma 5.6 -/

/-- The auxiliary polynomials $f_m(q)$ appearing in Lemma 5.6 (`m ≥ 1`, `0` at `m = 0`). -/
noncomputable def phiFmPS (m : ℕ) : PowerSeries ℤ :=
  if m = 0 then 0
  else if m = 1 then -X + X ^ 2 - X ^ 4 + 2 * X ^ 5 - X ^ 6
  else if m = 2 then -X ^ 3
  else if m = 3 then -X ^ 5 + X ^ 7 - X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 13 - X ^ 15
  else -X ^ (2 * m - 1) + X ^ (2 * m + 1) - X ^ (2 * m + 2) + X ^ (2 * m + 3) + X ^ (2 * m + 4)

/-- Definitional unfolding of `phiFmPS`. -/
theorem phiFmPS_def (m : ℕ) :
    phiFmPS m =
      if m = 0 then 0
      else if m = 1 then -X + X ^ 2 - X ^ 4 + 2 * X ^ 5 - X ^ 6
      else if m = 2 then -X ^ 3
      else if m = 3 then -X ^ 5 + X ^ 7 - X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 13 - X ^ 15
      else -X ^ (2 * m - 1) + X ^ (2 * m + 1) - X ^ (2 * m + 2) + X ^ (2 * m + 3) +
        X ^ (2 * m + 4) := by rfl

@[simp] theorem phiFmPS_zero : phiFmPS 0 = 0 := by simp [phiFmPS_def]

@[simp] theorem phiFmPS_one : phiFmPS 1 = -X + X ^ 2 - X ^ 4 + 2 * X ^ 5 - X ^ 6 := by
  simp [phiFmPS_def]

@[simp] theorem phiFmPS_two : phiFmPS 2 = -X ^ 3 := by simp [phiFmPS_def]

@[simp] theorem phiFmPS_three :
    phiFmPS 3 = -X ^ 5 + X ^ 7 - X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 13 - X ^ 15 := by
  simp [phiFmPS_def]

/-- Formula for `phiFmPS m` when `4 ≤ m`. -/
theorem phiFmPS_of_four_le {m : ℕ} (hm : 4 ≤ m) :
    phiFmPS m =
      -X ^ (2 * m - 1) + X ^ (2 * m + 1) - X ^ (2 * m + 2) + X ^ (2 * m + 3) +
        X ^ (2 * m + 4) := by
  have h0 : m ≠ 0 := by omega
  have h1 : m ≠ 1 := by omega
  have h2 : m ≠ 2 := by omega
  have h3 : m ≠ 3 := by omega
  simp [phiFmPS_def, h0, h1, h2, h3]

/-- Order lower bound for $g_m(q)$ (`7, 5, 16`, and `2 * m + 6` for `m = 1, 2, 3, ≥ 4`). -/
def phiGmOrderBound (m : ℕ) : ℕ :=
  if m = 0 then 0
  else if m = 1 then 7
  else if m = 2 then 5
  else if m = 3 then 16
  else 2 * m + 6

/-- Definitional unfolding of `phiGmOrderBound`. -/
theorem phiGmOrderBound_def (m : ℕ) :
    phiGmOrderBound m =
      if m = 0 then 0
      else if m = 1 then 7
      else if m = 2 then 5
      else if m = 3 then 16
      else 2 * m + 6 := by rfl

@[simp] theorem phiGmOrderBound_zero : phiGmOrderBound 0 = 0 := by rfl
@[simp] theorem phiGmOrderBound_one : phiGmOrderBound 1 = 7 := by rfl
@[simp] theorem phiGmOrderBound_two : phiGmOrderBound 2 = 5 := by rfl
@[simp] theorem phiGmOrderBound_three : phiGmOrderBound 3 = 16 := by rfl

/-- Formula for `phiGmOrderBound m` when `4 ≤ m`. -/
theorem phiGmOrderBound_of_four_le {m : ℕ} (hm : 4 ≤ m) : phiGmOrderBound m = 2 * m + 6 := by
  have h0 : m ≠ 0 := by omega
  have h1 : m ≠ 1 := by omega
  have h2 : m ≠ 2 := by omega
  have h3 : m ≠ 3 := by omega
  simp [phiGmOrderBound_def, h0, h1, h2, h3]

/-- The remainder power series $g_m(q)$ in Lemma 5.6 (`m ≥ 1`, `0` at `m = 0`). -/
noncomputable def phiGmPS (m : ℕ) : PowerSeries ℤ :=
  if m = 0 then 0
  else ((X : PowerSeries ℤ) ^ 4 + X - 1) * X ^ (2 * m - 1) *
      (∏' ℓ : {ℓ : ℕ // ℓ ≠ m - 1}, (1 + (X : PowerSeries ℤ) ^ (2 * ℓ.1 + 1))) - phiFmPS m

/-- Definitional unfolding of `phiGmPS`. -/
theorem phiGmPS_def (m : ℕ) :
    phiGmPS m =
      if m = 0 then 0
      else ((X : PowerSeries ℤ) ^ 4 + X - 1) * X ^ (2 * m - 1) *
          (∏' ℓ : {ℓ : ℕ // ℓ ≠ m - 1}, (1 + (X : PowerSeries ℤ) ^ (2 * ℓ.1 + 1))) -
        phiFmPS m := by rfl

@[simp] theorem phiGmPS_zero : phiGmPS 0 = 0 := by simp [phiGmPS_def]

/-! ### Product-to-Sum Helpers and Positivity Lemmas -/

private lemma ps_mul_tsum {α : Type*} (a : PS) {f : α → PS} (hf : Summable f) :
    a * ∑' i, f i = ∑' i, a * f i :=
  hf.map_tsum (AddMonoidHom.mulLeft a) (continuous_const.mul continuous_id)

private noncomputable def oddFactor (j : ℕ) : PS := 1 + (X : PS) ^ (2 * j + 1)

private noncomputable def tailOddProd (a : ℕ) : PS := ∏' j : ℕ, oddFactor (a + j)

private noncomputable def tailPrefixProd (a k : ℕ) : PS := ∏ r ∈ Fr k, oddFactor (a + r)

private noncomputable def punctProd (a bad : ℕ) : PS :=
  ∏' j : ℕ, if a + j ≠ bad then oddFactor (a + j) else 1

private lemma coeff_X_pow_mul_zero_of_lt {k r : ℕ} (hk : k < r) (G : PS) :
    coeff k ((X : PS) ^ r * G) = 0 := by
  rw [coeff_X_pow_mul', ite_eq_right_iff]; intro h; omega

private lemma coeff_mul_eq_zero_of_lt {A B : PS} {a b k : ℕ}
    (hA : ∀ i < a, coeff i A = 0) (hB : ∀ j < b, coeff j B = 0) (hk : k < a + b) :
    coeff k (A * B) = 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i A * coeff j B) k]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  by_cases hia : i < a
  · rw [hA i hia, zero_mul]
  · rw [hB (k - i) (by omega), mul_zero]

private lemma coeff_two_mul_X_pow (i r : ℕ) (hir : i ≠ r) :
    coeff i (2 * (X : PS) ^ r) = 0 := by
  rw [two_mul, map_add, coeff_X_pow, iteR hir, add_zero]

private lemma min_order_le_order_sub (φ ψ : PS) :
    min φ.order ψ.order ≤ (φ - ψ).order := by
  rw [sub_eq_add_neg, ← PowerSeries.order_neg ψ]; exact min_order_le_order_add φ (-ψ)

private lemma seriesNonneg_zero : SeriesNonneg (0 : PS) :=
  seriesNonneg_iff.mpr fun _ ↦ le_rfl

private lemma seriesNonneg_one : SeriesNonneg (1 : PS) :=
  seriesNonneg_iff.mpr fun k ↦ by rw [coeff_one]; split_ifs <;> omega

private lemma seriesNonneg_X_pow (r : ℕ) : SeriesNonneg ((X : PS) ^ r) :=
  seriesNonneg_iff.mpr fun k ↦ by rw [coeff_X_pow]; split_ifs <;> omega

private lemma seriesNonneg_oddFactor (j : ℕ) : SeriesNonneg (oddFactor j) :=
  seriesNonneg_one.add (seriesNonneg_X_pow _)

private lemma seriesNonneg_tailPrefixProd (a k : ℕ) : SeriesNonneg (tailPrefixProd a k) := by
  induction k with
  | zero => simp only [tailPrefixProd, prod_range_zero]; exact seriesNonneg_one
  | succ k ih => rw [tailPrefixProd, prod_range_succ]; exact ih.mul (seriesNonneg_oddFactor _)

private lemma multipliable_punctProd (a bad : ℕ) :
    Multipliable fun j : ℕ ↦ if a + j ≠ bad then oddFactor (a + j) else (1 : PS) := by
  have h1 : (fun j : ℕ ↦ if a + j ≠ bad then oddFactor (a + j) else (1 : PS)) =
      fun j : ℕ ↦ (1 : PS) + if a + j ≠ bad then (X : PS) ^ (2 * (a + j) + 1) else 0 := by
    ext j; by_cases h : a + j ≠ bad <;> simp [oddFactor, h]
  rw [h1]; apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k ↦ Filter.eventually_atTop.mpr ⟨k + 1, ?_⟩
  intro j hj; by_cases h : a + j ≠ bad
  · rw [iteL h, PowerSeries.order_X_pow]; norm_cast; omega
  · rw [iteR h, PowerSeries.order_zero]; exact ENat.natCast_lt_top k

private lemma multipliable_tailOddProd (a : ℕ) : Multipliable (fun j : ℕ ↦ oddFactor (a + j)) := by
  have h1 : (fun j : ℕ ↦ oddFactor (a + j)) =
      fun j : ℕ ↦ (1 : PS) + (X : PS) ^ (2 * (a + j) + 1) := rfl
  rw [h1]; apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k ↦ Filter.eventually_atTop.mpr ⟨k + 1, ?_⟩
  intro j hj; rw [PowerSeries.order_X_pow]; norm_cast; omega

private lemma seriesNonneg_punctProd (a bad : ℕ) : SeriesNonneg (punctProd a bad) :=
  seriesNonneg_iff.mpr fun k ↦ by
    rw [punctProd]
    have hlim := ((continuous_coeff ℤ k).tendsto _).comp
      (multipliable_punctProd a bad).hasProd.tendsto_prod_nat
    refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_def]
    have hs : SeriesNonneg (∏ j ∈ Fr n, if a + j ≠ bad then oddFactor (a + j) else (1 : PS)) := by
      induction n with
      | zero => simp only [prod_range_zero]; exact seriesNonneg_one
      | succ n ih =>
        rw [prod_range_succ]; refine ih.mul ?_
        by_cases h : a + n ≠ bad
        · rw [iteL h]; exact seriesNonneg_oddFactor _
        · rw [iteR h]; exact seriesNonneg_one
    exact seriesNonneg_iff.mp hs k

private lemma seriesNonneg_tailOddProd (a : ℕ) : SeriesNonneg (tailOddProd a) :=
  seriesNonneg_iff.mpr fun k ↦ by
    rw [tailOddProd]
    have hlim := ((continuous_coeff ℤ k).tendsto _).comp
      (multipliable_tailOddProd a).hasProd.tendsto_prod_nat
    refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_def]
    have hs : SeriesNonneg (∏ j ∈ Fr n, oddFactor (a + j)) := by
      induction n with
      | zero => simp only [prod_range_zero]; exact seriesNonneg_one
      | succ n ih => rw [prod_range_succ]; exact ih.mul (seriesNonneg_oddFactor _)
    exact seriesNonneg_iff.mp hs k

private lemma punctProd_step (a bad : ℕ) :
    punctProd a bad = (if a ≠ bad then oddFactor a else 1) * punctProd (a + 1) bad := by
  have hsh : Multipliable fun j : ℕ ↦
      if a + (j + 1) ≠ bad then oddFactor (a + (j + 1)) else (1 : PS) :=
    (multipliable_punctProd (a + 1) bad).congr fun j ↦ by
      rw [show a + 1 + j = a + (j + 1) by omega]
  rw [punctProd, tprod_eq_zero_mul' hsh, add_zero]; congr 1
  rw [punctProd]; exact tprod_congr fun j ↦ by rw [show a + (j + 1) = a + 1 + j by omega]

private lemma tailOddProd_step (a : ℕ) :
    tailOddProd a = oddFactor a * tailOddProd (a + 1) := by
  have hsh : Multipliable fun j : ℕ ↦ oddFactor (a + (j + 1)) :=
    (multipliable_tailOddProd (a + 1)).congr fun j ↦ by
      rw [show a + 1 + j = a + (j + 1) by omega]
  rw [tailOddProd, tprod_eq_zero_mul' hsh, add_zero]; congr 1
  rw [tailOddProd]; exact tprod_congr fun j ↦ by rw [show a + (j + 1) = a + 1 + j by omega]

private lemma punctProd_split_prefix (a bad k : ℕ) :
    punctProd a bad =
      (∏ r ∈ Fr k, if a + r ≠ bad then oddFactor (a + r) else 1) * punctProd (a + k) bad := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, prod_range_succ, mul_assoc, punctProd_step (a + k) bad,
      show a + (k + 1) = a + k + 1 by omega]

private lemma tailOddProd_split_prefix (a k : ℕ) :
    tailOddProd a = tailPrefixProd a k * tailOddProd (a + k) := by
  induction k with
  | zero => simp [tailPrefixProd]
  | succ k ih =>
    rw [ih, tailPrefixProd, tailPrefixProd, prod_range_succ, mul_assoc, tailOddProd_step (a + k),
      show a + (k + 1) = a + k + 1 by omega]

private lemma coeff_punctProd_of_lt (a bad k : ℕ) (hk : k < 2 * a + 1) :
    coeff k (punctProd a bad) = coeff k (1 : PS) := by
  have h1 : ∀ n : ℕ, coeff k (∏ j ∈ Fr n, if a + j ≠ bad then oddFactor (a + j) else (1 : PS)) =
      coeff k (1 : PS) := by
    intro n; induction n with
    | zero => simp only [prod_range_zero]
    | succ n ih =>
      rw [prod_range_succ]; by_cases h : a + n ≠ bad
      · rw [iteL h, oddFactor, mul_add, mul_one, map_add, ih,
          mul_comm _ ((X : PS) ^ _), coeff_X_pow_mul_zero_of_lt (by omega), add_zero]
      · rw [iteR h, mul_one, ih]
  have hlim := ((continuous_coeff ℤ k).tendsto _).comp
    (multipliable_punctProd a bad).hasProd.tendsto_prod_nat
  rw [punctProd]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (h1 n).symm)

private lemma coeff_tailOddProd_of_lt (a k : ℕ) (hk : k < 2 * a + 1) :
    coeff k (tailOddProd a) = coeff k (1 : PS) := by
  have heq : tailOddProd (a + 1) = punctProd (a + 1) a := by
    rw [tailOddProd, punctProd]; exact tprod_congr fun j ↦ (iteL (by omega)).symm
  rw [tailOddProd_step a, oddFactor, add_mul, one_mul, map_add,
    coeff_X_pow_mul_zero_of_lt hk, add_zero, heq, coeff_punctProd_of_lt (a + 1) a k (by omega)]

private lemma summable_punctProd_terms (a bad : ℕ) :
    Summable fun j : ℕ ↦
      if a + j ≠ bad then (X : PS) ^ (2 * (a + j) + 1) * punctProd (a + j + 1) bad else 0 := by
  apply summable_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k ↦ Filter.eventually_atTop.mpr ⟨k + 1, ?_⟩
  intro j hj; by_cases h : a + j ≠ bad
  · rw [iteL h]
    refine lt_of_lt_of_le ?_ (le_trans le_self_add (PowerSeries.le_order_mul _ _))
    rw [PowerSeries.order_X_pow]; norm_cast; omega
  · rw [iteR h, PowerSeries.order_zero]; exact ENat.natCast_lt_top k

private lemma summable_tailSum_terms (a : ℕ) :
    Summable fun j : ℕ ↦ (X : PS) ^ (2 * (a + j) + 1) * tailOddProd (a + j + 1) := by
  apply summable_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k ↦ Filter.eventually_atTop.mpr ⟨k + 1, ?_⟩
  intro j hj; refine lt_of_lt_of_le ?_ (le_trans le_self_add (PowerSeries.le_order_mul _ _))
  rw [PowerSeries.order_X_pow]; norm_cast; omega

private noncomputable def punctSum (a bad : ℕ) : PS :=
  ∑' j : ℕ, if a + j ≠ bad then (X : PS) ^ (2 * (a + j) + 1) * punctProd (a + j + 1) bad else 0

private noncomputable def tailSum (a : ℕ) : PS :=
  ∑' j : ℕ, (X : PS) ^ (2 * (a + j) + 1) * tailOddProd (a + j + 1)

private lemma seriesNonneg_punctSum (a bad : ℕ) : SeriesNonneg (punctSum a bad) :=
  SeriesNonneg.tsum (summable_punctProd_terms a bad) fun j ↦ by
    by_cases h : a + j ≠ bad
    · rw [iteL h]; exact (seriesNonneg_X_pow _).mul (seriesNonneg_punctProd _ _)
    · rw [iteR h]; exact seriesNonneg_zero

private lemma seriesNonneg_tailSum (a : ℕ) : SeriesNonneg (tailSum a) :=
  SeriesNonneg.tsum (summable_tailSum_terms a) fun _j ↦
    (seriesNonneg_X_pow _).mul (seriesNonneg_tailOddProd _)

private lemma coeff_punctSum_of_lt (a bad k : ℕ) (hk : k < 2 * a + 1) :
    coeff k (punctSum a bad) = 0 := by
  rw [punctSum, (summable_punctProd_terms a bad).map_tsum _ (continuous_coeff ℤ k)]
  refine (tsum_congr fun j ↦ ?_).trans tsum_zero
  by_cases h : a + j ≠ bad
  · rw [iteL h]; exact coeff_X_pow_mul_zero_of_lt (by omega) _
  · rw [iteR h, map_zero]

private lemma coeff_tailSum_of_lt (a k : ℕ) (hk : k < 2 * a + 1) : coeff k (tailSum a) = 0 := by
  rw [tailSum, (summable_tailSum_terms a).map_tsum _ (continuous_coeff ℤ k)]
  exact (tsum_congr fun j ↦ coeff_X_pow_mul_zero_of_lt (by omega) _).trans tsum_zero

private lemma punctProd_eq_one_add_punctSum (a bad : ℕ) :
    punctProd a bad = 1 + punctSum a bad := by
  have hstep (c : ℕ) : punctProd c bad - (1 + punctSum c bad) =
      punctProd (c + 1) bad - (1 + punctSum (c + 1) bad) := by
    have hsplit := (summable_punctProd_terms c bad).sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at hsplit
    have hsh : (∑' j : ℕ, if c + (j + 1) ≠ bad then
        (X : PS) ^ (2 * (c + (j + 1)) + 1) * punctProd (c + (j + 1) + 1) bad else 0) =
        punctSum (c + 1) bad := tsum_congr fun j ↦ by
      rw [show c + (j + 1) = c + 1 + j by omega]
    rw [punctSum, ← hsplit, add_zero, hsh, punctProd_step c bad]
    by_cases h : c ≠ bad
    · rw [iteL h, iteL h, oddFactor]; ring
    · rw [iteR h, iteR h]; ring
  ext k
  have hind (N : ℕ) : coeff k (punctProd a bad - (1 + punctSum a bad)) =
      coeff k (punctProd (a + N) bad - (1 + punctSum (a + N) bad)) := by
    induction N with
    | zero => simp
    | succ N ih => rw [ih, ← add_assoc, hstep (a + N)]
  have h0 := hind (k + 1)
  simp only [map_sub, map_add] at h0
  rw [coeff_punctProd_of_lt (a + (k + 1)) bad k (by omega),
    coeff_punctSum_of_lt (a + (k + 1)) bad k (by omega), add_zero, sub_self] at h0
  exact sub_eq_zero.mp h0

private lemma tailOddProd_eq_one_add_tailSum (a : ℕ) : tailOddProd a = 1 + tailSum a := by
  have hstep (c : ℕ) : tailOddProd c - (1 + tailSum c) =
      tailOddProd (c + 1) - (1 + tailSum (c + 1)) := by
    have hsplit := (summable_tailSum_terms c).sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at hsplit
    have hsh : (∑' j : ℕ, (X : PS) ^ (2 * (c + (j + 1)) + 1) * tailOddProd (c + (j + 1) + 1)) =
        tailSum (c + 1) := tsum_congr fun j ↦ by
      rw [show c + (j + 1) = c + 1 + j by omega]
    rw [tailSum, ← hsplit, add_zero, hsh, tailOddProd_step c, oddFactor]; ring
  ext k
  have hind (N : ℕ) : coeff k (tailOddProd a - (1 + tailSum a)) =
      coeff k (tailOddProd (a + N) - (1 + tailSum (a + N))) := by
    induction N with
    | zero => simp
    | succ N ih => rw [ih, ← add_assoc, hstep (a + N)]
  have h0 := hind (k + 1)
  simp only [map_sub, map_add] at h0
  rw [coeff_tailOddProd_of_lt (a + (k + 1)) k (by omega),
    coeff_tailSum_of_lt (a + (k + 1)) k (by omega), add_zero, sub_self] at h0
  exact sub_eq_zero.mp h0

private lemma summable_prefixSum (a : ℕ) :
    Summable fun k : ℕ ↦ (X : PS) ^ (2 * (a + k + 1) + 1) * tailPrefixProd a (k + 1) := by
  apply summable_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n ↦ Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
  intro k hk; refine lt_of_lt_of_le ?_ (le_trans le_self_add (PowerSeries.le_order_mul _ _))
  rw [PowerSeries.order_X_pow]; norm_cast; omega

private lemma tailOddProd_eq_prefixSum (a : ℕ) :
    tailOddProd a = 1 + (X : PS) ^ (2 * a + 1) +
      ∑' k : ℕ, (X : PS) ^ (2 * (a + k + 1) + 1) * tailPrefixProd a (k + 1) := by
  have hfin (N : ℕ) : tailPrefixProd a (N + 1) = 1 + (X : PS) ^ (2 * a + 1) +
      ∑ k ∈ Fr N, (X : PS) ^ (2 * (a + k + 1) + 1) * tailPrefixProd a (k + 1) := by
    induction N with
    | zero => simp [tailPrefixProd, oddFactor, add_assoc]
    | succ N ih =>
      rw [tailPrefixProd, prod_range_succ, ← tailPrefixProd, oddFactor, mul_add, mul_one,
        mul_comm _ ((X : PS) ^ _), sum_range_succ, show a + (N + 1) = a + N + 1 by omega]
      conv_lhs => arg 1; rw [ih]
      rw [add_assoc]
  ext m
  have hp1 : coeff m (tailOddProd a) = coeff m (tailPrefixProd a (m + 2)) := by
    rw [tailOddProd_split_prefix a (m + 2), tailOddProd_eq_one_add_tailSum, mul_add, mul_one,
      map_add, mul_comm (tailPrefixProd a (m + 2)) (tailSum (a + (m + 2)))]
    have : coeff m (tailSum (a + (m + 2)) * tailPrefixProd a (m + 2)) = 0 := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ coeff i (tailSum (a + (m + 2))) * coeff j (tailPrefixProd a (m + 2))) m]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have := coeff_tailSum_of_lt (a + (m + 2)) i (by have := mem_range.mp hi; omega)
      rw [this, zero_mul]
    rw [this, add_zero]
  rw [hp1, hfin (m + 1), map_add, map_add, map_add, map_add]
  congr 1
  rw [(summable_prefixSum a).map_tsum _ (continuous_coeff ℤ m), map_sum]
  exact (tsum_eq_sum (s := Fr (m + 1)) fun k hk ↦ by
    rw [mem_range] at hk; exact coeff_X_pow_mul_zero_of_lt (by omega) _).symm

private lemma tailSum_step (a : ℕ) :
    tailSum a = (X : PS) ^ (2 * a + 1) * tailOddProd (a + 1) + tailSum (a + 1) := by
  have h1 := (summable_tailSum_terms a).sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at h1
  rw [tailSum, ← h1, add_zero]; congr 1
  exact tsum_congr fun j ↦ by rw [show a + (j + 1) = a + 1 + j by omega]

private lemma seriesNonneg_tailOddProd_sub {a b : ℕ} (hab : a ≤ b) :
    SeriesNonneg (tailOddProd a - tailOddProd b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [tailOddProd_split_prefix a d]
  have hp : SeriesNonneg (tailPrefixProd a d - 1) := by
    clear hab; induction d with
    | zero => simp [tailPrefixProd]
    | succ d ih =>
      rw [tailPrefixProd, prod_range_succ, ← tailPrefixProd, oddFactor]
      have h1 : tailPrefixProd a d * (1 + (X : PS) ^ (2 * (a + d) + 1)) - 1 =
          (tailPrefixProd a d - 1) + tailPrefixProd a d * (X : PS) ^ (2 * (a + d) + 1) := by
        ring
      rw [h1]; exact ih.add ((seriesNonneg_tailPrefixProd a d).mul (seriesNonneg_X_pow _))
  rw [show tailPrefixProd a d * tailOddProd (a + d) - tailOddProd (a + d) =
      (tailPrefixProd a d - 1) * tailOddProd (a + d) by ring]
  exact hp.mul (seriesNonneg_tailOddProd _)

private lemma seriesNonneg_prelim1 (b j i : ℕ) :
    SeriesNonneg ((X : PS) ^ (b + 2 * j) * tailSum i - (X : PS) ^ b * tailSum (i + j)) := by
  have ha : Summable fun k : ℕ ↦ (X : PS) ^ (b + 2 * j) *
      ((X : PS) ^ (2 * (i + k) + 1) * tailOddProd (i + k + 1)) :=
    (summable_tailSum_terms i).mul_left _
  have hb : Summable fun k : ℕ ↦ (X : PS) ^ b *
      ((X : PS) ^ (2 * (i + j + k) + 1) * tailOddProd (i + j + k + 1)) :=
    (summable_tailSum_terms (i + j)).mul_left _
  have hc : (fun k : ℕ ↦ (X : PS) ^ (b + 2 * j) *
        ((X : PS) ^ (2 * (i + k) + 1) * tailOddProd (i + k + 1)) -
      (X : PS) ^ b * ((X : PS) ^ (2 * (i + j + k) + 1) * tailOddProd (i + j + k + 1))) =
      fun k : ℕ ↦ (X : PS) ^ (b + 2 * (i + j + k) + 1) *
        (tailOddProd (i + k + 1) - tailOddProd (i + j + k + 1)) := by
    ext k; have e1 : b + 2 * j + (2 * (i + k) + 1) = b + 2 * (i + j + k) + 1 := by omega
    have e2 : b + (2 * (i + j + k) + 1) = b + 2 * (i + j + k) + 1 := by omega
    rw [← mul_assoc, ← pow_add, e1, ← mul_assoc, ← pow_add, e2, mul_sub]
  have h1 : (X : PS) ^ (b + 2 * j) * tailSum i - (X : PS) ^ b * tailSum (i + j) =
      ∑' k : ℕ, (X : PS) ^ (b + 2 * (i + j + k) + 1) *
        (tailOddProd (i + k + 1) - tailOddProd (i + j + k + 1)) := by
    rw [tailSum, tailSum, ps_mul_tsum _ (summable_tailSum_terms i),
      ps_mul_tsum _ (summable_tailSum_terms (i + j)), ← ha.tsum_sub hb, hc]
  rw [h1]
  exact SeriesNonneg.tsum ((ha.sub hb).congr fun k ↦ congrFun hc k) fun k ↦
    (seriesNonneg_X_pow _).mul (seriesNonneg_tailOddProd_sub (by omega))

private lemma seriesNonneg_prelim2 (b i : ℕ) :
    SeriesNonneg ((X : PS) ^ b * tailSum i - (X : PS) ^ (b + 2) * tailSum i) := by
  have hts : tailSum i = (X : PS) ^ (2 * i + 1) +
      ∑' k : ℕ, (X : PS) ^ (2 * (i + k + 1) + 1) * tailPrefixProd i (k + 1) := by
    have := tailOddProd_eq_prefixSum i; rw [tailOddProd_eq_one_add_tailSum] at this
    linear_combination this
  have hsplit : (∑' k : ℕ, (X : PS) ^ (2 * (i + k + 1) + 1) * tailPrefixProd i (k + 1)) =
      (X : PS) ^ (2 * i + 3) * (1 + (X : PS) ^ (2 * i + 1)) +
        ∑' k : ℕ, (X : PS) ^ (2 * (i + k + 2) + 1) * tailPrefixProd i (k + 2) := by
    have h1 := (summable_prefixSum i).sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at h1
    rw [← h1]
    simp only [tailPrefixProd, Nat.zero_add, Finset.prod_range_one, add_zero, oddFactor]
    congr 1
  have hs2 : Summable fun k : ℕ ↦
      (X : PS) ^ (2 * (i + k + 2) + 1) * tailPrefixProd i (k + 2) :=
    (summable_prefixSum i).comp_injective Nat.succ_injective |>.congr fun k ↦ by
      dsimp; rw [show i + (k + 1) + 1 = i + k + 2 by omega]
  have ha := hs2.mul_left ((X : PS) ^ b)
  have hb := (summable_prefixSum i).mul_left ((X : PS) ^ (b + 2))
  have ha' : Summable fun k : ℕ ↦
      (X : PS) ^ (b + 2 * (i + k + 2) + 1) * tailPrefixProd i (k + 2) :=
    ha.congr fun k ↦ by
      rw [← mul_assoc, ← pow_add, show b + (2 * (i + k + 2) + 1) = b + 2 * (i + k + 2) + 1 by
        omega]
  have hb' : Summable fun k : ℕ ↦
      (X : PS) ^ (b + 2 * (i + k + 2) + 1) * tailPrefixProd i (k + 1) :=
    hb.congr fun k ↦ by
      rw [← mul_assoc, ← pow_add, show b + 2 + (2 * (i + k + 1) + 1) = b + 2 * (i + k + 2) + 1 by
        omega]
  have hc : (fun k : ℕ ↦ (X : PS) ^ (b + 2 * (i + k + 2) + 1) * tailPrefixProd i (k + 2) -
      (X : PS) ^ (b + 2 * (i + k + 2) + 1) * tailPrefixProd i (k + 1)) =
      fun k : ℕ ↦ (X : PS) ^ (b + 2 * (i + k + 2) + 1) *
        (tailPrefixProd i (k + 1) * (X : PS) ^ (2 * (i + k + 1) + 1)) := by
    ext k; rw [tailPrefixProd, prod_range_succ, ← tailPrefixProd, oddFactor,
      show i + (k + 1) = i + k + 1 by omega]; ring
  have hsub : (∑' k : ℕ, (X : PS) ^ (b + 2 * (i + k + 2) + 1) * tailPrefixProd i (k + 2)) -
      (∑' k : ℕ, (X : PS) ^ (b + 2 * (i + k + 2) + 1) * tailPrefixProd i (k + 1)) =
      ∑' k : ℕ, (X : PS) ^ (b + 2 * (i + k + 2) + 1) *
        (tailPrefixProd i (k + 1) * (X : PS) ^ (2 * (i + k + 1) + 1)) := by
    rw [← ha'.tsum_sub hb', hc]
  have hl : (X : PS) ^ b *
      ∑' k : ℕ, (X : PS) ^ (2 * (i + k + 2) + 1) * tailPrefixProd i (k + 2) =
      ∑' k : ℕ, (X : PS) ^ (b + 2 * (i + k + 2) + 1) * tailPrefixProd i (k + 2) := by
    rw [ps_mul_tsum _ hs2]
    exact tsum_congr fun k ↦ by
      rw [← mul_assoc, ← pow_add, show b + (2 * (i + k + 2) + 1) = b + 2 * (i + k + 2) + 1 by omega]
  have hshift : (X : PS) ^ (b + 2) *
      ∑' k : ℕ, (X : PS) ^ (2 * (i + k + 1) + 1) * tailPrefixProd i (k + 1) =
      ∑' k : ℕ, (X : PS) ^ (b + 2 * (i + k + 2) + 1) * tailPrefixProd i (k + 1) := by
    rw [ps_mul_tsum _ (summable_prefixSum i)]
    exact tsum_congr fun k ↦ by
      rw [← mul_assoc, ← pow_add,
        show b + 2 + (2 * (i + k + 1) + 1) = b + 2 * (i + k + 2) + 1 by omega]
  have ha_eq : (X : PS) ^ b * tailSum i = (X : PS) ^ b * (X : PS) ^ (2 * i + 1) +
      (X : PS) ^ b * ((X : PS) ^ (2 * i + 3) * (1 + (X : PS) ^ (2 * i + 1))) +
      ∑' k : ℕ, (X : PS) ^ (b + 2 * (i + k + 2) + 1) * tailPrefixProd i (k + 2) := by
    rw [hts, mul_add, hsplit, mul_add, hl]; ring
  have hb_eq : (X : PS) ^ (b + 2) * tailSum i = (X : PS) ^ (b + 2) * (X : PS) ^ (2 * i + 1) +
      ∑' k : ℕ, (X : PS) ^ (b + 2 * (i + k + 2) + 1) * tailPrefixProd i (k + 1) := by
    rw [hts, mul_add, hshift]
  have hdiff : (X : PS) ^ b * tailSum i - (X : PS) ^ (b + 2) * tailSum i =
      (X : PS) ^ (b + 2 * i + 1) + (X : PS) ^ (b + 4 * i + 4) +
        ∑' k : ℕ, (X : PS) ^ (b + 2 * (i + k + 2) + 1) *
          (tailPrefixProd i (k + 1) * (X : PS) ^ (2 * (i + k + 1) + 1)) := by
    calc (X : PS) ^ b * tailSum i - (X : PS) ^ (b + 2) * tailSum i
        = ((X : PS) ^ b * (X : PS) ^ (2 * i + 1) +
            (X : PS) ^ b * ((X : PS) ^ (2 * i + 3) * (1 + (X : PS) ^ (2 * i + 1))) -
            (X : PS) ^ (b + 2) * (X : PS) ^ (2 * i + 1)) +
          ((∑' k : ℕ, (X : PS) ^ (b + 2 * (i + k + 2) + 1) * tailPrefixProd i (k + 2)) -
            ∑' k : ℕ, (X : PS) ^ (b + 2 * (i + k + 2) + 1) * tailPrefixProd i (k + 1)) := by
          rw [ha_eq, hb_eq]; ring
      _ = (X : PS) ^ (b + 2 * i + 1) + (X : PS) ^ (b + 4 * i + 4) +
            ∑' k : ℕ, (X : PS) ^ (b + 2 * (i + k + 2) + 1) *
              (tailPrefixProd i (k + 1) * (X : PS) ^ (2 * (i + k + 1) + 1)) := by
          rw [hsub]; congr 1
          rw [mul_add, mul_one, mul_add]
          simp only [← pow_add]
          rw [show b + 2 + (2 * i + 1) = b + (2 * i + 3) by omega,
            show b + (2 * i + 3 + (2 * i + 1)) = b + 4 * i + 4 by omega,
            show b + (2 * i + 1) = b + 2 * i + 1 by omega]; ring
  rw [hdiff]
  refine ((seriesNonneg_X_pow _).add (seriesNonneg_X_pow _)).add
    (SeriesNonneg.tsum ((ha'.sub hb').congr fun k ↦ congrFun hc k) fun k ↦
      (seriesNonneg_X_pow _).mul ((seriesNonneg_tailPrefixProd i (k + 1)).mul
        (seriesNonneg_X_pow _)))

/-! ### Proof of Lemma 5.6 -/

private lemma tprod_sub_eq_prefix_mul_tailOddProd {m : ℕ} (hm : 1 ≤ m) :
    (∏' ℓ : {ℓ : ℕ // ℓ ≠ m - 1}, (1 + (X : PS) ^ (2 * ℓ.1 + 1))) =
      tailPrefixProd 0 (m - 1) * tailOddProd m := by
  have hm0 : (∏' ℓ : {ℓ : ℕ // ℓ ≠ m - 1}, oddFactor ℓ.1) = punctProd 0 (m - 1) := by
    have hsub : (∏' ℓ : {ℓ : ℕ // ℓ ≠ m - 1}, (if ℓ.1 = m - 1 then 1 else oddFactor ℓ.1)) =
        ∏' x : ℕ, if x = m - 1 then 1 else oddFactor x :=
      (@Subtype.val_injective ℕ (· ≠ m - 1)).tprod_eq
        (f := fun x : ℕ ↦ if x = m - 1 then 1 else oddFactor x) fun x hx ↦
          ⟨⟨x, fun hxm ↦ Function.mem_mulSupport.mp hx (iteL hxm)⟩, rfl⟩
    rw [punctProd]; refine (tprod_congr fun ℓ ↦ (iteR ℓ.2).symm).trans (hsub.trans ?_)
    exact tprod_congr fun x ↦ by by_cases hx : x = m - 1 <;> simp [hx]
  change (∏' ℓ : {ℓ : ℕ // ℓ ≠ m - 1}, oddFactor ℓ.1) = _
  rw [hm0, punctProd_split_prefix 0 (m - 1) m]
  have h1 : (∏ r ∈ Fr m, if 0 + r ≠ m - 1 then oddFactor (0 + r) else (1 : PS)) =
      tailPrefixProd 0 (m - 1) := by
    rw [show Fr m = Fr ((m - 1) + 1) from congrArg Fr (by omega), prod_range_succ, zero_add,
      iteR (by omega : ¬ (m - 1 ≠ m - 1)), mul_one, tailPrefixProd]
    exact prod_congr rfl fun r hr ↦ iteL (by have := mem_range.mp hr; omega)
  have h2 : punctProd (0 + m) (m - 1) = tailOddProd m := by
    rw [punctProd, tailOddProd, zero_add]; exact tprod_congr fun j ↦ iteL (by omega)
  rw [h1, h2]

private lemma punctProd_three_eq_prefix_mul_punctProd_ge4 {m : ℕ} (hm : 4 ≤ m) :
    (∏' ℓ : {ℓ : ℕ // ℓ ≠ m - 1}, (1 + (X : PS) ^ (2 * ℓ.1 + 1))) =
      tailPrefixProd 0 3 * punctProd 3 (m - 1) := by
  have hm0 : (∏' ℓ : {ℓ : ℕ // ℓ ≠ m - 1}, oddFactor ℓ.1) = punctProd 0 (m - 1) := by
    have hsub : (∏' ℓ : {ℓ : ℕ // ℓ ≠ m - 1}, (if ℓ.1 = m - 1 then 1 else oddFactor ℓ.1)) =
        ∏' x : ℕ, if x = m - 1 then 1 else oddFactor x :=
      (@Subtype.val_injective ℕ (· ≠ m - 1)).tprod_eq
        (f := fun x : ℕ ↦ if x = m - 1 then 1 else oddFactor x) fun x hx ↦
          ⟨⟨x, fun hxm ↦ Function.mem_mulSupport.mp hx (iteL hxm)⟩, rfl⟩
    rw [punctProd]; refine (tprod_congr fun ℓ ↦ (iteR ℓ.2).symm).trans (hsub.trans ?_)
    exact tprod_congr fun x ↦ by by_cases hx : x = m - 1 <;> simp [hx]
  change (∏' ℓ : {ℓ : ℕ // ℓ ≠ m - 1}, oddFactor ℓ.1) = _
  rw [hm0, punctProd_split_prefix 0 (m - 1) 3, zero_add, tailPrefixProd]
  congr 1; exact prod_congr rfl fun r hr ↦ iteL (by have := mem_range.mp hr; omega)

private lemma seriesNonneg_punctPrefix (a bad d : ℕ) :
    SeriesNonneg (∏ r ∈ Fr d, if a + r ≠ bad then oddFactor (a + r) else (1 : PS)) := by
  induction d with
  | zero => simp only [prod_range_zero]; exact seriesNonneg_one
  | succ d ih =>
    rw [prod_range_succ]; refine ih.mul ?_
    by_cases h : a + d ≠ bad
    · rw [iteL h]; exact seriesNonneg_oddFactor _
    · rw [iteR h]; exact seriesNonneg_one

private lemma seriesNonneg_punctProd_sub {a c bad : ℕ} (hac : a ≤ c) :
    SeriesNonneg (punctProd a bad - punctProd c bad) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hac
  rw [punctProd_split_prefix a bad d]
  have hp : SeriesNonneg
      ((∏ r ∈ Fr d, if a + r ≠ bad then oddFactor (a + r) else (1 : PS)) - 1) := by
    clear hac; induction d with
    | zero => simp only [prod_range_zero, sub_self]; exact seriesNonneg_zero
    | succ d ih =>
      rw [prod_range_succ]; by_cases h : a + d ≠ bad
      · rw [iteL h, oddFactor]
        have heq : (∏ r ∈ Fr d, if a + r ≠ bad then oddFactor (a + r) else (1 : PS)) *
              (1 + (X : PS) ^ (2 * (a + d) + 1)) - 1 =
            ((∏ r ∈ Fr d, if a + r ≠ bad then oddFactor (a + r) else 1) - 1) +
              (∏ r ∈ Fr d, if a + r ≠ bad then oddFactor (a + r) else 1) *
                (X : PS) ^ (2 * (a + d) + 1) := by ring
        rw [heq]; exact ih.add ((seriesNonneg_punctPrefix a bad d).mul (seriesNonneg_X_pow _))
      · rw [iteR h, mul_one]; exact ih
  rw [show (∏ r ∈ Fr d, if a + r ≠ bad then oddFactor (a + r) else (1 : PS)) *
        punctProd (a + d) bad - punctProd (a + d) bad =
      ((∏ r ∈ Fr d, if a + r ≠ bad then oddFactor (a + r) else 1) - 1) *
        punctProd (a + d) bad by ring]
  exact hp.mul (seriesNonneg_punctProd _ _)

private lemma phiGmPS_one_spec :
    phiGmPS 1 =
      (X : PS) ^ 5 * tailSum 1 + (X : PS) ^ 5 * tailSum 2 + (X : PS) ^ 2 * tailSum 2 -
        (X : PS) ^ 4 * tailSum 2 - (X : PS) ^ 6 * tailSum 3 - X * tailSum 3 := by
  rw [phiGmPS_def, iteR one_ne_zero, phiFmPS_one, show 2 * 1 - 1 = 1 by omega, pow_one,
    tprod_sub_eq_prefix_mul_tailOddProd le_rfl]
  simp only [Nat.sub_self, tailPrefixProd, prod_range_zero, one_mul]
  have hs1 : tailOddProd 1 = 1 + tailSum 1 := tailOddProd_eq_one_add_tailSum 1
  have hs2 : tailSum 1 = (X : PS) ^ 3 + (X : PS) ^ 3 * tailSum 2 + tailSum 2 := by
    rw [tailSum_step 1, tailOddProd_eq_one_add_tailSum 2, mul_add, mul_one]
  have hs3 : tailSum 2 = (X : PS) ^ 5 + (X : PS) ^ 5 * tailSum 3 + tailSum 3 := by
    rw [tailSum_step 2, tailOddProd_eq_one_add_tailSum 3, mul_add, mul_one]
  have h5 : ((X : PS) ^ 4 + X - 1) * X * tailOddProd 1 -
      (-X + X ^ 2 - X ^ 4 + 2 * X ^ 5 - X ^ 6) =
      (X : PS) ^ 5 * tailSum 1 + (X : PS) ^ 2 * tailSum 1 - X * tailSum 1 +
        ((X : PS) ^ 5 + X ^ 2 - X - (-X + X ^ 2 - X ^ 4 + 2 * X ^ 5 - X ^ 6)) := by
    rw [hs1]; ring
  rw [h5, show (X : PS) ^ 2 * tailSum 1 = (X : PS) ^ 2 * ((X : PS) ^ 3 + (X : PS) ^ 3 * tailSum 2 +
      tailSum 2) by rw [hs2],
    show X * tailSum 1 = X * ((X : PS) ^ 3 + (X : PS) ^ 3 * tailSum 2 +
      ((X : PS) ^ 5 + (X : PS) ^ 5 * tailSum 3 + tailSum 3)) by rw [hs2, hs3]]
  ring

private lemma phiGmPS_two_spec :
    phiGmPS 2 =
      ((X : PS) ^ 5 + X ^ 7 + X ^ 8) * tailOddProd 2 - (X : PS) ^ 3 * tailSum 2 := by
  have hp_eq : tailPrefixProd 0 1 = 1 + (X : PS) := by simp [tailPrefixProd, oddFactor]
  rw [phiGmPS_def, iteR (by omega : 2 ≠ 0), phiFmPS_two, show 2 * 2 - 1 = 3 by omega,
    tprod_sub_eq_prefix_mul_tailOddProd (by omega), show 2 - 1 = 1 by omega, hp_eq,
    tailOddProd_eq_one_add_tailSum 2]
  ring

private lemma phiGmPS_three_spec :
    phiGmPS 3 =
      ((X : PS) ^ 9 + 2 * X ^ 10 + X ^ 12 + X ^ 13) * tailSum 3 +
        ((X : PS) ^ 7 + X ^ 14) * tailSum 4 -
        ((X : PS) ^ 8 + X ^ 15 + X ^ 12) * tailSum 4 - ((X : PS) ^ 5 + X ^ 14) * tailSum 5 := by
  have hp_eq : tailPrefixProd 0 2 = (1 + (X : PS)) * (1 + X ^ 3) := by
    simp [tailPrefixProd, prod_range_succ, oddFactor]
  rw [phiGmPS_def, iteR (by omega : 3 ≠ 0), phiFmPS_three, show 2 * 3 - 1 = 5 by omega,
    tprod_sub_eq_prefix_mul_tailOddProd (by omega), show 3 - 1 = 2 by omega, hp_eq]
  have h1 : ((X : PS) ^ 4 + X - 1) * X ^ 5 * ((1 + X) * (1 + X ^ 3)) =
      -X ^ 5 + X ^ 7 - X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 12 + X ^ 13 := by ring
  have hs3 : tailSum 3 = (X : PS) ^ 7 + (X : PS) ^ 7 * tailSum 4 + tailSum 4 := by
    rw [tailSum_step 3, tailOddProd_eq_one_add_tailSum 4, mul_add, mul_one]
  have hs4 : tailSum 4 = (X : PS) ^ 9 + (X : PS) ^ 9 * tailSum 5 + tailSum 5 := by
    rw [tailSum_step 4, tailOddProd_eq_one_add_tailSum 5, mul_add, mul_one]
  rw [← mul_assoc _ ((1 + X) * (1 + X ^ 3)), h1, tailOddProd_eq_one_add_tailSum 3]
  have heq : (-X ^ 5 + X ^ 7 - X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 12 + X ^ 13) * (1 + tailSum 3) -
      (-X ^ 5 + X ^ 7 - X ^ 8 + X ^ 9 + 2 * X ^ 10 + X ^ 13 - X ^ 15) =
      (X : PS) ^ 12 + X ^ 15 + ((X : PS) ^ 9 + 2 * X ^ 10 + X ^ 12 + X ^ 13) * tailSum 3 +
        (X : PS) ^ 7 * tailSum 3 - (X : PS) ^ 8 * tailSum 3 - (X : PS) ^ 5 * tailSum 3 := by ring
  rw [heq, show (X : PS) ^ 7 * tailSum 3 = (X : PS) ^ 7 * ((X : PS) ^ 7 + (X : PS) ^ 7 * tailSum 4 +
      tailSum 4) by rw [hs3],
    show (X : PS) ^ 8 * tailSum 3 = (X : PS) ^ 8 * ((X : PS) ^ 7 + (X : PS) ^ 7 * tailSum 4 +
      tailSum 4) by rw [hs3],
    show (X : PS) ^ 5 * tailSum 3 = (X : PS) ^ 5 * ((X : PS) ^ 7 + (X : PS) ^ 7 * tailSum 4 +
      ((X : PS) ^ 9 + (X : PS) ^ 9 * tailSum 5 + tailSum 5)) by rw [hs3, hs4]]
  ring

private lemma phiGmPS_four_plus_spec {m : ℕ} (hm : 4 ≤ m) :
    phiGmPS m =
      (-(X : PS) ^ (2 * m - 1) - X ^ (2 * m + 2) + X ^ (2 * m + 1) + X ^ (2 * m + 3) +
          X ^ (2 * m + 4)) * punctSum 3 (m - 1) +
        (2 * X ^ (2 * m + 6) + X ^ (2 * m + 8) + 2 * X ^ (2 * m + 9) + X ^ (2 * m + 11) +
          X ^ (2 * m + 12)) * punctProd 3 (m - 1) := by
  have hp_eq : tailPrefixProd 0 3 = (1 + (X : PS)) * (1 + X ^ 3) * (1 + X ^ 5) := by
    simp [tailPrefixProd, prod_range_succ, oddFactor]
  rw [phiGmPS_def, iteR (by omega : m ≠ 0), phiFmPS_of_four_le hm,
    punctProd_three_eq_prefix_mul_punctProd_ge4 hm, hp_eq]
  have hb : (2 * m - 1) + 2 = 2 * m + 1 := by omega
  have hc : (2 * m - 1) + 3 = 2 * m + 2 := by omega
  have hd : (2 * m - 1) + 4 = 2 * m + 3 := by omega
  have he : (2 * m - 1) + 5 = 2 * m + 4 := by omega
  have hf : (2 * m - 1) + 7 = 2 * m + 6 := by omega
  have hg : (2 * m - 1) + 9 = 2 * m + 8 := by omega
  have hh : (2 * m - 1) + 10 = 2 * m + 9 := by omega
  have hi : (2 * m - 1) + 12 = 2 * m + 11 := by omega
  have hj : (2 * m - 1) + 13 = 2 * m + 12 := by omega
  have hp : ((X : PS) ^ 4 + X - 1) * (X : PS) ^ (2 * m - 1) *
      ((1 + X) * (1 + X ^ 3) * (1 + X ^ 5)) =
      (-X ^ (2 * m - 1) + X ^ (2 * m + 1) - X ^ (2 * m + 2) + X ^ (2 * m + 3) +
          X ^ (2 * m + 4)) +
        (2 * X ^ (2 * m + 6) + X ^ (2 * m + 8) + 2 * X ^ (2 * m + 9) + X ^ (2 * m + 11) +
          X ^ (2 * m + 12)) := by
    rw [mul_right_comm _ ((X : PS) ^ (2 * m - 1)),
      show ((X : PS) ^ 4 + X - 1) * ((1 + X) * (1 + X ^ 3) * (1 + X ^ 5)) =
        -1 + X ^ 2 - X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 7 + X ^ 9 + 2 * X ^ 10 + X ^ 12 + X ^ 13
        by ring]
    calc (-1 + X ^ 2 - X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 7 + X ^ 9 + 2 * X ^ 10 + X ^ 12 +
            X ^ 13) * (X : PS) ^ (2 * m - 1)
        = -X ^ (2 * m - 1) + X ^ (2 + (2 * m - 1)) - X ^ (3 + (2 * m - 1)) +
            X ^ (4 + (2 * m - 1)) + X ^ (5 + (2 * m - 1)) + 2 * X ^ (7 + (2 * m - 1)) +
            X ^ (9 + (2 * m - 1)) + 2 * X ^ (10 + (2 * m - 1)) + X ^ (12 + (2 * m - 1)) +
            X ^ (13 + (2 * m - 1)) := by
          simp_rw [add_mul, sub_mul, mul_assoc, ← pow_add]; ring
      _ = _ := by
          rw [add_comm 2, add_comm 3, add_comm 4, add_comm 5, add_comm 7, add_comm 9, add_comm 10,
            add_comm 12, add_comm 13, hb, hc, hd, he, hf, hg, hh, hi, hj]; ring
  rw [← mul_assoc _ ((1 + X) * (1 + X ^ 3) * (1 + X ^ 5)) (punctProd 3 (m - 1)), hp, add_mul]
  conv_lhs =>
    arg 1; arg 1; arg 2; rw [punctProd_eq_one_add_punctSum 3 (m - 1)]
  ring

private def evenOddEquiv : ℕ ⊕ ℕ ≃ ℕ where
  toFun | Sum.inl j => 2 * j | Sum.inr j => 2 * j + 1
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
  left_inv x := by
    rcases x with j | j
    · simp
    · simp; omega
  right_inv n := by
    dsimp; split_ifs with h
    · simp; omega
    · simp; omega

private lemma summable_punctProd_four_plus (m : ℕ) :
    Summable fun ℓ : ℕ ↦
      if 3 ≤ ℓ ∧ ℓ ≠ m - 1 then (X : PS) ^ (2 * ℓ + 1) * punctProd (ℓ + 1) (m - 1) else 0 := by
  apply summable_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k ↦ Filter.eventually_atTop.mpr ⟨k + 1, ?_⟩
  intro ℓ hℓ; by_cases h : 3 ≤ ℓ ∧ ℓ ≠ m - 1
  · rw [iteL h]
    refine lt_of_lt_of_le ?_ (le_trans le_self_add (PowerSeries.le_order_mul _ _))
    rw [PowerSeries.order_X_pow]; norm_cast; omega
  · rw [iteR h, PowerSeries.order_zero]; exact ENat.natCast_lt_top k

private lemma punctSum_three_eq_tsum_nat (m : ℕ) :
    punctSum 3 (m - 1) = ∑' ℓ : ℕ,
      if 3 ≤ ℓ ∧ ℓ ≠ m - 1 then (X : PS) ^ (2 * ℓ + 1) * punctProd (ℓ + 1) (m - 1) else 0 := by
  have h1 : (fun j : ℕ ↦ if 3 + j ≠ m - 1 then
      (X : PS) ^ (2 * (3 + j) + 1) * punctProd (3 + j + 1) (m - 1) else 0) =
      fun j : ℕ ↦ (fun ℓ : ℕ ↦ if 3 ≤ ℓ ∧ ℓ ≠ m - 1 then
        (X : PS) ^ (2 * ℓ + 1) * punctProd (ℓ + 1) (m - 1) else 0) (j + 3) := by
    ext j; dsimp only; by_cases h : 3 + j ≠ m - 1
    · rw [iteL h, iteL (by omega : 3 ≤ j + 3 ∧ j + 3 ≠ m - 1), show 3 + j = j + 3 by omega]
    · rw [iteR h, iteR (by omega : ¬ (3 ≤ j + 3 ∧ j + 3 ≠ m - 1))]
  rw [punctSum, h1]
  have hs := (summable_punctProd_four_plus m).sum_add_tsum_nat_add 3
  have hz : (∑ ℓ ∈ Fr 3, if 3 ≤ ℓ ∧ ℓ ≠ m - 1 then
      (X : PS) ^ (2 * ℓ + 1) * punctProd (ℓ + 1) (m - 1) else (0 : PS)) = 0 :=
    Finset.sum_eq_zero fun ℓ hℓ ↦ iteR (by have := mem_range.mp hℓ; omega)
  rw [hz, zero_add] at hs; exact hs

/-- Product-decomposition identity for punctured odd products:
`(q^4 + q - 1) q^{2m - 1} ∏_{ℓ ≠ m} (1 + q^{2ℓ - 1}) = f_m + g_m`. -/
theorem puncturedOddProd_mul_poly_eq {m : ℕ} (hm : 1 ≤ m) :
    ((X : PowerSeries ℤ) ^ 4 + X - 1) * X ^ (2 * m - 1) *
        (∏' ℓ : {ℓ : ℕ // ℓ ≠ m - 1}, (1 + (X : PowerSeries ℤ) ^ (2 * ℓ.1 + 1))) =
      phiFmPS m + phiGmPS m := by
  rw [phiGmPS_def, iteR (by omega : m ≠ 0)]; ring

/-- Every remainder series $g_m(q)$ (`m ≥ 1`) has non-negative coefficients. -/
theorem seriesNonneg_phiGmPS {m : ℕ} (hm : 1 ≤ m) : SeriesNonneg (phiGmPS m) := by
  rcases Nat.lt_trichotomy m 4 with hm4 | rfl | hm5
  · have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl | rfl
    · rw [phiGmPS_one_spec]
      have hA16 : (X : PS) ^ 5 * tailSum 1 - X * tailSum 3 =
          ∑' j : ℕ, ((X : PS) ^ (4 * j + 13) + X ^ (4 * j + 15) + X ^ (6 * j + 20)) *
            tailOddProd (j + 4) := by
        have ha : Summable fun j : ℕ ↦ (X : PS) ^ 5 * ((X : PS) ^ (2 * (1 + j) + 1) *
            tailOddProd (1 + j + 1)) := (summable_tailSum_terms 1).mul_left _
        have hb : Summable fun j : ℕ ↦ X * ((X : PS) ^ (2 * (3 + j) + 1) *
            tailOddProd (3 + j + 1)) := (summable_tailSum_terms 3).mul_left _
        rw [tailSum, tailSum, ps_mul_tsum _ (summable_tailSum_terms 1),
          ps_mul_tsum _ (summable_tailSum_terms 3), ← ha.tsum_sub hb]
        refine tsum_congr fun j ↦ ?_
        have hs := tailOddProd_split_prefix (j + 2) 2
        simp only [tailPrefixProd, prod_range_succ, prod_range_zero, one_mul, add_zero, oddFactor]
          at hs
        rw [show j + 2 + 2 = j + 4 by omega] at hs
        have h5 : (X : PS) ^ 5 * ((X : PS) ^ (2 * (1 + j) + 1) * tailOddProd (1 + j + 1)) =
            (X : PS) ^ (2 * j + 8) * tailOddProd (j + 2) := by
          rw [← mul_assoc, ← pow_add, show 5 + (2 * (1 + j) + 1) = 2 * j + 8 by omega,
            show 1 + j + 1 = j + 2 by omega]
        have h6 : X * ((X : PS) ^ (2 * (3 + j) + 1) * tailOddProd (3 + j + 1)) =
            (X : PS) ^ (2 * j + 8) * tailOddProd (j + 4) := by
          rw [← mul_assoc, mul_comm (X : PS), ← pow_succ,
            show 2 * (3 + j) + 1 + 1 = 2 * j + 8 by omega, show 3 + j + 1 = j + 4 by omega]
        have hpow : (X : PS) ^ (2 * j + 8) * ((1 + (X : PS) ^ (2 * (j + 2) + 1)) *
              (1 + (X : PS) ^ (2 * (j + 2 + 1) + 1)) - 1) =
            (X : PS) ^ (4 * j + 13) + X ^ (4 * j + 15) + X ^ (6 * j + 20) := by
          calc (X : PS) ^ (2 * j + 8) * ((1 + (X : PS) ^ (2 * (j + 2) + 1)) *
                (1 + (X : PS) ^ (2 * (j + 2 + 1) + 1)) - 1)
              = (X : PS) ^ (2 * j + 8) * (X : PS) ^ (2 * (j + 2) + 1) +
                  (X : PS) ^ (2 * j + 8) * (X : PS) ^ (2 * (j + 2 + 1) + 1) +
                  (X : PS) ^ (2 * j + 8) * ((X : PS) ^ (2 * (j + 2) + 1) *
                    (X : PS) ^ (2 * (j + 2 + 1) + 1)) := by ring
            _ = (X : PS) ^ (4 * j + 13) + X ^ (4 * j + 15) + X ^ (6 * j + 20) := by
              rw [← pow_add, ← pow_add, ← pow_add, ← pow_add,
                show 2 * j + 8 + (2 * (j + 2) + 1) = 4 * j + 13 by omega,
                show 2 * j + 8 + (2 * (j + 2 + 1) + 1) = 4 * j + 15 by omega,
                show 2 * j + 8 + (2 * (j + 2) + 1 + (2 * (j + 2 + 1) + 1)) = 6 * j + 20 by omega]
        rw [h5, h6, hs]
        calc (X : PS) ^ (2 * j + 8) * ((1 + (X : PS) ^ (2 * (j + 2) + 1)) *
                (1 + (X : PS) ^ (2 * (j + 2 + 1) + 1)) * tailOddProd (j + 4)) -
              (X : PS) ^ (2 * j + 8) * tailOddProd (j + 4)
            = (X : PS) ^ (2 * j + 8) * ((1 + (X : PS) ^ (2 * (j + 2) + 1)) *
                (1 + (X : PS) ^ (2 * (j + 2 + 1) + 1)) - 1) * tailOddProd (j + 4) := by ring
          _ = _ := by rw [hpow]
      have hs3 : Summable fun r : ℕ ↦ (X : PS) ^ 6 * ((X : PS) ^ (2 * (3 + r) + 1) *
          tailOddProd (3 + r + 1)) := (summable_tailSum_terms 3).mul_left _
      have hs3_eq : (fun r : ℕ ↦ (X : PS) ^ 6 * ((X : PS) ^ (2 * (3 + r) + 1) *
            tailOddProd (3 + r + 1))) =
          fun r : ℕ ↦ (X : PS) ^ (2 * r + 13) * tailOddProd (r + 4) := by
        ext r; rw [← mul_assoc, ← pow_add, show 6 + (2 * (3 + r) + 1) = 2 * r + 13 by omega,
          show 3 + r + 1 = r + 4 by omega]
      have hA5 : (X : PS) ^ 6 * tailSum 3 =
          (∑' j : ℕ, (X : PS) ^ (4 * j + 13) * tailOddProd (2 * j + 4)) +
            ∑' j : ℕ, (X : PS) ^ (4 * j + 15) * tailOddProd (2 * j + 5) := by
        rw [tailSum, ps_mul_tsum _ (summable_tailSum_terms 3), hs3_eq]
        have hs' := hs3.congr fun r ↦ congrFun hs3_eq r
        let φ : ℕ ⊕ ℕ → PS := fun x ↦
          (X : PS) ^ (2 * evenOddEquiv x + 13) * tailOddProd (evenOddEquiv x + 4)
        have hsum : Summable φ := (evenOddEquiv.summable_iff (f := fun r ↦
          (X : PS) ^ (2 * r + 13) * tailOddProd (r + 4))).mpr hs'
        have hts : (∑' r : ℕ, (X : PS) ^ (2 * r + 13) * tailOddProd (r + 4)) =
            ∑' x : ℕ ⊕ ℕ, φ x := (evenOddEquiv.tsum_eq _).symm
        rw [hts, Summable.tsum_sum (hsum.comp_injective Sum.inl_injective)
          (hsum.comp_injective Sum.inr_injective)]
        refine congrArg₂ (· + ·) (tsum_congr fun j ↦ ?_) (tsum_congr fun j ↦ ?_)
        · simp [φ, evenOddEquiv, show 2 * (2 * j) + 13 = 4 * j + 13 by omega]
        · simp [φ, evenOddEquiv, show 2 * (2 * j + 1) + 13 = 4 * j + 15 by omega,
            show 2 * j + 1 + 4 = 2 * j + 5 by omega]
      have hsB : Summable fun j : ℕ ↦ ((X : PS) ^ (4 * j + 13) + X ^ (4 * j + 15) +
          X ^ (6 * j + 20)) * tailOddProd (j + 4) := by
        apply summable_of_tendsto_order_atTop_nhds_top
        refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k ↦
          Filter.eventually_atTop.mpr ⟨k + 1, fun j hj ↦ ?_⟩
        refine lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : k < 4 * j + 13))
          (PowerSeries.le_order _ _ fun i hi ↦ ?_)
        have hi' := Nat.cast_lt.mp hi
        exact coeff_mul_eq_zero_of_lt (a := 4 * j + 13) (b := 0) (fun r hr ↦ by
          simp only [map_add, coeff_X_pow, iteR (by omega : r ≠ 4 * j + 13),
            iteR (by omega : r ≠ 4 * j + 15), iteR (by omega : r ≠ 6 * j + 20), add_zero])
          (fun _ hr ↦ absurd hr (Nat.not_lt_zero _)) (by omega)
      have hsev : Summable fun j : ℕ ↦ (X : PS) ^ (4 * j + 13) * tailOddProd (2 * j + 4) := by
        apply summable_of_tendsto_order_atTop_nhds_top
        refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k ↦
          Filter.eventually_atTop.mpr ⟨k + 1, fun j hj ↦ ?_⟩
        refine lt_of_lt_of_le ?_ (le_trans le_self_add (PowerSeries.le_order_mul _ _))
        rw [PowerSeries.order_X_pow]; norm_cast; omega
      have hsod : Summable fun j : ℕ ↦ (X : PS) ^ (4 * j + 15) * tailOddProd (2 * j + 5) := by
        apply summable_of_tendsto_order_atTop_nhds_top
        refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k ↦
          Filter.eventually_atTop.mpr ⟨k + 1, fun j hj ↦ ?_⟩
        refine lt_of_lt_of_le ?_ (le_trans le_self_add (PowerSeries.le_order_mul _ _))
        rw [PowerSeries.order_X_pow]; norm_cast; omega
      have hdiff : ((X : PS) ^ 5 * tailSum 1 - X * tailSum 3) - (X : PS) ^ 6 * tailSum 3 =
          ∑' j : ℕ, ((X : PS) ^ (4 * j + 13) * (tailOddProd (j + 4) - tailOddProd (2 * j + 4)) +
            (X : PS) ^ (4 * j + 15) * (tailOddProd (j + 4) - tailOddProd (2 * j + 5)) +
            (X : PS) ^ (6 * j + 20) * tailOddProd (j + 4)) := by
        rw [hA16, hA5, ← sub_sub, ← hsB.tsum_sub hsev, ← (hsB.sub hsev).tsum_sub hsod]
        exact tsum_congr fun j ↦ by ring
      have hsplit : (X : PS) ^ 5 * tailSum 1 + (X : PS) ^ 5 * tailSum 2 + (X : PS) ^ 2 * tailSum 2 -
          (X : PS) ^ 4 * tailSum 2 - (X : PS) ^ 6 * tailSum 3 - X * tailSum 3 =
          (((X : PS) ^ 5 * tailSum 1 - X * tailSum 3) - (X : PS) ^ 6 * tailSum 3) +
            (X : PS) ^ 5 * tailSum 2 + ((X : PS) ^ 2 * tailSum 2 - (X : PS) ^ 4 * tailSum 2) := by
        ring
      rw [hsplit, hdiff]
      refine ((SeriesNonneg.tsum ((hsB.sub hsev).sub hsod |>.congr fun j ↦ by ring) fun j ↦
          (((seriesNonneg_X_pow _).mul (seriesNonneg_tailOddProd_sub (by omega))).add
            ((seriesNonneg_X_pow _).mul (seriesNonneg_tailOddProd_sub (by omega)))).add
            ((seriesNonneg_X_pow _).mul (seriesNonneg_tailOddProd _))).add
        ((seriesNonneg_X_pow _).mul (seriesNonneg_tailSum _))).add (seriesNonneg_prelim2 2 2)
    · rw [phiGmPS_two_spec]
      have heq : ((X : PS) ^ 5 + X ^ 7 + X ^ 8) * tailOddProd 2 - (X : PS) ^ 3 * tailSum 2 =
          (X : PS) ^ 5 + (X : PS) ^ 7 * tailOddProd 2 +
            (X : PS) ^ 8 * (tailOddProd 2 - tailOddProd 3) +
            ((X : PS) ^ 5 * tailSum 2 - (X : PS) ^ 3 * tailSum 3) := by
        have h1 : (X : PS) ^ 5 * tailOddProd 2 = (X : PS) ^ 5 + (X : PS) ^ 5 * tailSum 2 := by
          rw [tailOddProd_eq_one_add_tailSum 2, mul_add, mul_one]
        have h2 : (X : PS) ^ 3 * tailSum 2 =
            (X : PS) ^ 8 * tailOddProd 3 + (X : PS) ^ 3 * tailSum 3 := by
          rw [tailSum_step 2, mul_add, ← mul_assoc, ← pow_add, show 3 + (2 * 2 + 1) = 8 by omega]
        rw [add_mul, add_mul, h1, h2]; ring
      rw [heq]
      exact (((seriesNonneg_X_pow 5).add ((seriesNonneg_X_pow 7).mul
        (seriesNonneg_tailOddProd 2))).add ((seriesNonneg_X_pow 8).mul
        (seriesNonneg_tailOddProd_sub (by omega)))).add (seriesNonneg_prelim1 3 1 2)
    · rw [phiGmPS_three_spec]
      have hs3 : tailSum 3 - tailSum 4 = (X : PS) ^ 7 * tailOddProd 4 := by
        rw [tailSum_step 3]; ring
      have hs4 : tailSum 4 - tailSum 5 = (X : PS) ^ 9 * tailOddProd 5 := by
        rw [tailSum_step 4]; ring
      have hp34 : SeriesNonneg (tailSum 3 - tailSum 4) := by
        rw [hs3]; exact (seriesNonneg_X_pow _).mul (seriesNonneg_tailOddProd _)
      have hp45 : SeriesNonneg (tailSum 4 - tailSum 5) := by
        rw [hs4]; exact (seriesNonneg_X_pow _).mul (seriesNonneg_tailOddProd _)
      have heq : ((X : PS) ^ 9 + 2 * X ^ 10 + X ^ 12 + X ^ 13) * tailSum 3 +
          ((X : PS) ^ 7 + X ^ 14) * tailSum 4 -
          ((X : PS) ^ 8 + X ^ 15 + X ^ 12) * tailSum 4 - ((X : PS) ^ 5 + X ^ 14) * tailSum 5 =
          ((X : PS) ^ 9 + X ^ 10) * tailSum 3 +
            ((X : PS) ^ 10 * tailSum 3 - (X : PS) ^ 8 * tailSum 4) +
            (X : PS) ^ 12 * (tailSum 3 - tailSum 4) +
            ((X : PS) ^ 7 * tailSum 4 - (X : PS) ^ 5 * tailSum 5) +
            (X : PS) ^ 14 * (tailSum 4 - tailSum 5) +
            (X : PS) ^ 13 * (tailSum 3 - tailSum 4) +
            ((X : PS) ^ 13 * tailSum 4 - (X : PS) ^ 15 * tailSum 4) := by ring
      rw [heq]
      exact (((((((((seriesNonneg_X_pow 9).add (seriesNonneg_X_pow 10)).mul
        (seriesNonneg_tailSum 3)).add (seriesNonneg_prelim1 8 1 3)).add
        ((seriesNonneg_X_pow 12).mul hp34)).add
        (seriesNonneg_prelim1 5 1 4)).add
        ((seriesNonneg_X_pow 14).mul hp45)).add
        ((seriesNonneg_X_pow 13).mul hp34)).add
        (seriesNonneg_prelim2 13 4))
  · rw [phiGmPS_four_plus_spec le_rfl]
    have hp4 : punctProd 3 (4 - 1) = tailOddProd 4 := by
      rw [show 4 - 1 = 3 by omega, punctProd_step 3 3, iteR (by omega : ¬ (3 ≠ 3)), one_mul,
        punctProd, tailOddProd]
      exact tprod_congr fun j ↦ iteL (by omega)
    have hps4 : punctSum 3 (4 - 1) = tailSum 4 := by
      have h1 := (summable_punctProd_terms 3 3).sum_add_tsum_nat_add 1
      rw [Finset.sum_range_one] at h1
      rw [show 4 - 1 = 3 by omega, punctSum, tailSum, ← h1, iteR (by omega : ¬ (3 + 0 ≠ 3)),
        zero_add]
      refine tsum_congr fun j ↦ ?_
      rw [show 3 + (j + 1) = 4 + j by omega, iteL (by omega : 4 + j ≠ 3)]
      congr 1; rw [punctProd, tailOddProd]; exact tprod_congr fun r ↦ iteL (by omega)
    have ht4 : tailSum 4 = (X : PS) ^ 9 * tailOddProd 5 + tailSum 5 := tailSum_step 4
    have heq : (-(X : PS) ^ (2 * 4 - 1) - X ^ (2 * 4 + 2) + X ^ (2 * 4 + 1) + X ^ (2 * 4 + 3) +
          X ^ (2 * 4 + 4)) * tailSum 4 +
        (2 * X ^ (2 * 4 + 6) + X ^ (2 * 4 + 8) + 2 * X ^ (2 * 4 + 9) + X ^ (2 * 4 + 11) +
          X ^ (2 * 4 + 12)) * tailOddProd 4 =
        ((X : PS) ^ 9 * tailSum 4 - (X : PS) ^ 7 * tailSum 5) +
          ((X : PS) ^ 12 * tailSum 4 - (X : PS) ^ 10 * tailSum 5) +
          (X : PS) ^ 11 * tailSum 4 +
          (X : PS) ^ 16 * (tailOddProd 4 - tailOddProd 5) +
          (X : PS) ^ 19 * (tailOddProd 4 - tailOddProd 5) +
          (2 * X ^ 14 + 2 * X ^ 17 + X ^ 20) * tailOddProd 4 := by
      rw [ht4]; norm_num; ring
    have hrem : SeriesNonneg ((2 * (X : PS) ^ 14 + 2 * X ^ 17 + X ^ 20) * tailOddProd 4) := by
      have h1 : (2 * (X : PS) ^ 14 + 2 * X ^ 17 + X ^ 20) =
          (X ^ 14 + X ^ 14) + (X ^ 17 + X ^ 17) + X ^ 20 := by ring
      rw [h1]
      exact ((((seriesNonneg_X_pow 14).add (seriesNonneg_X_pow 14)).add
        ((seriesNonneg_X_pow 17).add (seriesNonneg_X_pow 17))).add
        (seriesNonneg_X_pow 20)).mul (seriesNonneg_tailOddProd 4)
    rw [hp4, hps4, heq]
    exact (((((seriesNonneg_prelim1 7 1 4).add (seriesNonneg_prelim1 10 1 4)).add
      ((seriesNonneg_X_pow 11).mul (seriesNonneg_tailSum 4))).add
      ((seriesNonneg_X_pow 16).mul (seriesNonneg_tailOddProd_sub (by omega)))).add
      ((seriesNonneg_X_pow 19).mul (seriesNonneg_tailOddProd_sub (by omega)))).add hrem
  · rw [phiGmPS_four_plus_spec (by omega)]
    let f : ℕ → PS := fun ℓ ↦
      if 3 ≤ ℓ ∧ ℓ ≠ m - 1 then (X : PS) ^ (2 * ℓ + 1) * punctProd (ℓ + 1) (m - 1) else 0
    let g : ℕ → PS := fun ℓ' ↦
      if 3 ≤ ℓ' ∧ ℓ' ≠ m - 2 ∧ ℓ' ≠ m - 1 then
        (X : PS) ^ (2 * ℓ' + 1) * punctProd (ℓ' + 2) (m - 1) else 0
    have hsf : Summable f := summable_punctProd_four_plus m
    have hsg : Summable g := by
      apply summable_of_tendsto_order_atTop_nhds_top
      refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k ↦
        Filter.eventually_atTop.mpr ⟨k + 1, fun ℓ' hℓ' ↦ ?_⟩
      dsimp only [g]; by_cases h : 3 ≤ ℓ' ∧ ℓ' ≠ m - 2 ∧ ℓ' ≠ m - 1
      · rw [iteL h]
        refine lt_of_lt_of_le ?_ (le_trans le_self_add (PowerSeries.le_order_mul _ _))
        rw [PowerSeries.order_X_pow]; norm_cast; omega
      · rw [iteR h, PowerSeries.order_zero]; exact ENat.natCast_lt_top k
    have hps_eq : punctSum 3 (m - 1) = ∑' ℓ : ℕ, f ℓ := punctSum_three_eq_tsum_nat m
    have hsplit : punctSum 3 (m - 1) = f 3 + f m + (X : PS) ^ 2 * ∑' ℓ' : ℕ, g ℓ' := by
      rw [hps_eq, ps_mul_tsum _ hsg]
      have hsh : (∑' ℓ' : ℕ, (X : PS) ^ 2 * g ℓ') =
          ∑' ℓ : ℕ, if ℓ = 3 ∨ ℓ = m then 0 else f ℓ := by
        have hs0 : Summable fun ℓ : ℕ ↦ if ℓ = 3 ∨ ℓ = m then (0 : PS) else f ℓ := by
          apply summable_of_tendsto_order_atTop_nhds_top
          refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k ↦
            Filter.eventually_atTop.mpr ⟨k + 4, fun ℓ hℓ ↦ ?_⟩
          by_cases h3m : ℓ = 3 ∨ ℓ = m
          · rw [iteL h3m, PowerSeries.order_zero]; exact ENat.natCast_lt_top k
          · rw [iteR h3m]; dsimp only [f]; by_cases hf : 3 ≤ ℓ ∧ ℓ ≠ m - 1
            · rw [iteL hf]
              refine lt_of_lt_of_le ?_ (le_trans le_self_add (PowerSeries.le_order_mul _ _))
              rw [PowerSeries.order_X_pow]; norm_cast; omega
            · rw [iteR hf, PowerSeries.order_zero]; exact ENat.natCast_lt_top k
        have hstep1 := hs0.sum_add_tsum_nat_add 1
        rw [Finset.sum_range_one] at hstep1
        rw [iteR (by omega : ¬ (0 = 3 ∨ 0 = m)), show f 0 = 0 from iteR (by omega), zero_add]
          at hstep1
        rw [← hstep1]; refine tsum_congr fun ℓ' ↦ ?_
        dsimp only [f, g]
        by_cases h1 : ℓ' + 1 = 3 ∨ ℓ' + 1 = m
        · rw [iteL h1]; have hneg : ¬ (3 ≤ ℓ' ∧ ℓ' ≠ m - 2 ∧ ℓ' ≠ m - 1) := by omega
          rw [iteR hneg, mul_zero]
        · rw [iteR h1]; by_cases h2 : 3 ≤ ℓ' ∧ ℓ' ≠ m - 2 ∧ ℓ' ≠ m - 1
          · have h2' : 3 ≤ ℓ' + 1 ∧ ℓ' + 1 ≠ m - 1 := by omega
            rw [iteL h2, iteL h2', ← mul_assoc, ← pow_add, show 2 + (2 * ℓ' + 1) =
              2 * (ℓ' + 1) + 1 by omega, show ℓ' + 1 + 1 = ℓ' + 2 by omega]
          · have h2' : ¬ (3 ≤ ℓ' + 1 ∧ ℓ' + 1 ≠ m - 1) := by omega
            rw [iteR h2, iteR h2', mul_zero]
      have hsub : Summable fun ℓ : ℕ ↦ if ℓ = 3 ∨ ℓ = m then f ℓ else 0 :=
        summable_of_ne_finset_zero (s := {3, m}) fun ℓ hℓ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ; rw [iteR hℓ]
      have hsub2 : Summable fun ℓ : ℕ ↦ if ℓ = 3 ∨ ℓ = m then 0 else f ℓ :=
        (hsf.sub hsub).congr fun ℓ ↦ by by_cases h : ℓ = 3 ∨ ℓ = m <;> simp [h]
      have h3m : (∑' ℓ : ℕ, if ℓ = 3 ∨ ℓ = m then f ℓ else 0) = f 3 + f m := by
        rw [tsum_eq_sum (s := ({3, m} : Finset ℕ)) fun ℓ hℓ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ; rw [iteR hℓ],
          Finset.sum_pair (by omega : (3 : ℕ) ≠ m), iteL (Or.inl rfl), iteL (Or.inr rfl)]
      rw [← h3m, hsh, ← hsub.tsum_add hsub2]
      exact tsum_congr fun ℓ ↦ by by_cases h : ℓ = 3 ∨ ℓ = m <;> simp [h]
    set T : PS := ∑' ℓ' : ℕ, g ℓ'
    have hf3 : f 3 = (X : PS) ^ 7 * punctProd 4 (m - 1) := by
      dsimp only [f]; rw [iteL (by omega : 3 ≤ 3 ∧ 3 ≠ m - 1)]
    have hfm : f m = (X : PS) ^ (2 * m + 1) * punctProd (m + 1) (m - 1) := by
      dsimp only [f]; rw [iteL (by omega : 3 ≤ m ∧ m ≠ m - 1)]
    have hf_m2 : f (m - 2) = (X : PS) ^ (2 * m - 3) * punctProd (m - 1) (m - 1) := by
      dsimp only [f]; rw [iteL (by omega : 3 ≤ m - 2 ∧ m - 2 ≠ m - 1),
        show 2 * (m - 2) + 1 = 2 * m - 3 by omega, show m - 2 + 1 = m - 1 by omega]
    have hneg_split : (-(X : PS) ^ (2 * m - 1) - X ^ (2 * m + 2)) * punctSum 3 (m - 1) =
        -((X : PS) ^ (2 * m + 6) + X ^ (2 * m + 9)) * punctProd 4 (m - 1) -
          ((X : PS) ^ (4 * m) + X ^ (4 * m + 3)) * punctProd (m + 1) (m - 1) -
          ((X : PS) ^ (2 * m + 1) + X ^ (2 * m + 4)) * T := by
      rw [hsplit, hf3, hfm]
      have e1 : (X : PS) ^ (2 * m - 1) * (X : PS) ^ 7 = X ^ (2 * m + 6) := by
        rw [← pow_add, show 2 * m - 1 + 7 = 2 * m + 6 by omega]
      have e2 : (X : PS) ^ (2 * m + 2) * (X : PS) ^ 7 = X ^ (2 * m + 9) := by
        rw [← pow_add]
      have e3 : (X : PS) ^ (2 * m - 1) * (X : PS) ^ (2 * m + 1) = X ^ (4 * m) := by
        rw [← pow_add, show 2 * m - 1 + (2 * m + 1) = 4 * m by omega]
      have e4 : (X : PS) ^ (2 * m + 2) * (X : PS) ^ (2 * m + 1) = X ^ (4 * m + 3) := by
        rw [← pow_add, show 2 * m + 2 + (2 * m + 1) = 4 * m + 3 by omega]
      have e5 : (X : PS) ^ (2 * m - 1) * (X : PS) ^ 2 = X ^ (2 * m + 1) := by
        rw [← pow_add, show 2 * m - 1 + 2 = 2 * m + 1 by omega]
      have e6 : (X : PS) ^ (2 * m + 2) * (X : PS) ^ 2 = X ^ (2 * m + 4) := by
        rw [← pow_add]
      calc (-(X : PS) ^ (2 * m - 1) - X ^ (2 * m + 2)) *
            (X ^ 7 * punctProd 4 (m - 1) + X ^ (2 * m + 1) * punctProd (m + 1) (m - 1) + X ^ 2 * T)
          = -((X : PS) ^ (2 * m - 1) * X ^ 7 + X ^ (2 * m + 2) * X ^ 7) * punctProd 4 (m - 1) -
              ((X : PS) ^ (2 * m - 1) * X ^ (2 * m + 1) +
                X ^ (2 * m + 2) * X ^ (2 * m + 1)) * punctProd (m + 1) (m - 1) -
              ((X : PS) ^ (2 * m - 1) * X ^ 2 + X ^ (2 * m + 2) * X ^ 2) * T := by ring
        _ = _ := by rw [e1, e2, e3, e4, e5, e6]
    have hP1 : SeriesNonneg (punctSum 3 (m - 1) - T) := by
      rw [hps_eq, show (∑' ℓ, f ℓ) - T = ∑' ℓ, (f ℓ - g ℓ) from (hsf.tsum_sub hsg).symm]
      refine SeriesNonneg.tsum (hsf.sub hsg) fun ℓ ↦ ?_
      dsimp only [f, g]
      by_cases h1 : 3 ≤ ℓ ∧ ℓ ≠ m - 2 ∧ ℓ ≠ m - 1
      · rw [iteL ⟨h1.1, h1.2.2⟩, iteL h1, ← mul_sub]
        exact (seriesNonneg_X_pow _).mul (seriesNonneg_punctProd_sub (by omega))
      · by_cases h2 : 3 ≤ ℓ ∧ ℓ ≠ m - 1
        · rw [iteL h2, iteR h1, sub_zero]
          exact (seriesNonneg_X_pow _).mul (seriesNonneg_punctProd _ _)
        · rw [iteR h2, iteR (fun h ↦ h2 ⟨h.1, h.2.2⟩), sub_zero]; exact seriesNonneg_zero
    have hP2 : SeriesNonneg ((X : PS) ^ (2 * m + 3) * punctSum 3 (m - 1) -
        (X : PS) ^ (4 * m) * punctProd (m + 1) (m - 1)) := by
      have hsub1 : Summable fun ℓ : ℕ ↦ if ℓ = m - 2 then f ℓ else 0 :=
        summable_of_ne_finset_zero (s := {m - 2}) fun ℓ hℓ ↦ by
          simp only [Finset.mem_singleton] at hℓ; rw [iteR hℓ]
      have hsub2 : Summable fun ℓ : ℕ ↦ if ℓ = m - 2 then 0 else f ℓ :=
        (hsf.sub hsub1).congr fun ℓ ↦ by by_cases h : ℓ = m - 2 <;> simp [h]
      have hfm2_sum : punctSum 3 (m - 1) = f (m - 2) + ∑' ℓ, if ℓ = m - 2 then 0 else f ℓ := by
        have hm2 : (∑' ℓ, if ℓ = m - 2 then f ℓ else 0) = f (m - 2) := by
          rw [tsum_eq_single (m - 2) fun ℓ hℓ ↦ iteR hℓ, iteL rfl]
        have hadd : (∑' ℓ, if ℓ = m - 2 then f ℓ else 0) +
            (∑' ℓ, if ℓ = m - 2 then 0 else f ℓ) = ∑' ℓ, f ℓ := by
          rw [← hsub1.tsum_add hsub2]
          exact tsum_congr fun ℓ ↦ by by_cases h : ℓ = m - 2 <;> simp [h]
        rw [hps_eq, ← hadd, hm2]
      have h4m : (X : PS) ^ (2 * m + 3) * f (m - 2) =
          (X : PS) ^ (4 * m) * punctProd (m - 1) (m - 1) := by
        rw [hf_m2, ← mul_assoc, ← pow_add, show 2 * m + 3 + (2 * m - 3) = 4 * m by omega]
      have heq : (X : PS) ^ (2 * m + 3) * punctSum 3 (m - 1) -
          (X : PS) ^ (4 * m) * punctProd (m + 1) (m - 1) =
          (X : PS) ^ (2 * m + 3) * (∑' ℓ, if ℓ = m - 2 then (0 : PS) else f ℓ) +
            (X : PS) ^ (4 * m) * (punctProd (m - 1) (m - 1) - punctProd (m + 1) (m - 1)) := by
        rw [hfm2_sum, mul_add, h4m]; ring
      rw [heq]
      refine ((seriesNonneg_X_pow _).mul (SeriesNonneg.tsum hsub2 fun ℓ ↦ ?_)).add
        ((seriesNonneg_X_pow _).mul (seriesNonneg_punctProd_sub (by omega)))
      by_cases h : ℓ = m - 2
      · rw [iteL h]; exact seriesNonneg_zero
      · rw [iteR h]; dsimp only [f]; by_cases h' : 3 ≤ ℓ ∧ ℓ ≠ m - 1
        · rw [iteL h']; exact (seriesNonneg_X_pow _).mul (seriesNonneg_punctProd _ _)
        · rw [iteR h']; exact seriesNonneg_zero
    have hP3 : SeriesNonneg ((X : PS) ^ (2 * m + 6) * punctProd 3 (m - 1) -
        (X : PS) ^ (4 * m + 3) * punctProd (m + 1) (m - 1)) := by
      let R : PS := ∏ r ∈ Fr (m - 5), if 3 + r ≠ m - 1 then oddFactor (3 + r) else 1
      have hR_pos : SeriesNonneg R ∧ coeff 0 R = 1 := by
        dsimp only [R]; clear hneg_split hsplit
        induction m - 5 with
        | zero => simp only [prod_range_zero]; exact ⟨seriesNonneg_one, by rw [coeff_one, iteL rfl]⟩
        | succ d ih =>
          rw [prod_range_succ]; by_cases h : 3 + d ≠ m - 1
          · rw [iteL h]; refine ⟨ih.1.mul (seriesNonneg_oddFactor _), ?_⟩
            rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ih.2, oddFactor,
              map_add, coeff_one, iteL rfl, coeff_X_pow, iteR (by omega)]; norm_num
          · rw [iteR h, mul_one]; exact ih
      have hR1 : SeriesNonneg (R - 1) := seriesNonneg_iff.mpr fun k ↦ by
        rcases k with _ | k
        · rw [map_sub, hR_pos.2, coeff_one, iteL rfl, sub_self]
        · rw [map_sub, coeff_one, iteR (Nat.succ_ne_zero k), sub_zero]
          exact seriesNonneg_iff.mp hR_pos.1 _
      have hpr : punctProd 3 (m - 1) =
          R * (1 + (X : PS) ^ (2 * m - 3)) * punctProd (m - 1) (m - 1) := by
        have h1 := punctProd_split_prefix 3 (m - 1) (m - 5)
        rw [show 3 + (m - 5) = m - 2 by omega, punctProd_step (m - 2) (m - 1),
          iteL (by omega : m - 2 ≠ m - 1), oddFactor, show 2 * (m - 2) + 1 = 2 * m - 3 by omega,
          show m - 2 + 1 = m - 1 by omega] at h1
        rw [h1]; ring
      have he4m3 : (X : PS) ^ (2 * m + 6) * (X : PS) ^ (2 * m - 3) = X ^ (4 * m + 3) := by
        rw [← pow_add, show 2 * m + 6 + (2 * m - 3) = 4 * m + 3 by omega]
      have heq : (X : PS) ^ (2 * m + 6) * punctProd 3 (m - 1) -
          (X : PS) ^ (4 * m + 3) * punctProd (m + 1) (m - 1) =
          (X : PS) ^ (2 * m + 6) * R * punctProd (m - 1) (m - 1) +
            (X : PS) ^ (4 * m + 3) * R *
              (punctProd (m - 1) (m - 1) - punctProd (m + 1) (m - 1)) +
            (X : PS) ^ (4 * m + 3) * (R - 1) * punctProd (m + 1) (m - 1) := by
        rw [hpr]
        calc (X : PS) ^ (2 * m + 6) *
              (R * (1 + (X : PS) ^ (2 * m - 3)) * punctProd (m - 1) (m - 1)) -
              (X : PS) ^ (4 * m + 3) * punctProd (m + 1) (m - 1)
            = (X : PS) ^ (2 * m + 6) * R * punctProd (m - 1) (m - 1) +
                ((X : PS) ^ (2 * m + 6) * (X : PS) ^ (2 * m - 3)) * R *
                  punctProd (m - 1) (m - 1) -
                (X : PS) ^ (4 * m + 3) * punctProd (m + 1) (m - 1) := by ring
          _ = _ := by rw [he4m3]; ring
      rw [heq]
      exact ((((seriesNonneg_X_pow _).mul hR_pos.1).mul (seriesNonneg_punctProd _ _)).add
        (((seriesNonneg_X_pow _).mul hR_pos.1).mul (seriesNonneg_punctProd_sub (by omega)))).add
        (((seriesNonneg_X_pow _).mul hR1).mul (seriesNonneg_punctProd _ _))
    have hsplit_all :
        (-(X : PS) ^ (2 * m - 1) - X ^ (2 * m + 2) + X ^ (2 * m + 1) + X ^ (2 * m + 3) +
            X ^ (2 * m + 4)) * punctSum 3 (m - 1) +
          (2 * X ^ (2 * m + 6) + X ^ (2 * m + 8) + 2 * X ^ (2 * m + 9) + X ^ (2 * m + 11) +
            X ^ (2 * m + 12)) * punctProd 3 (m - 1) =
        ((X : PS) ^ (2 * m + 1) + X ^ (2 * m + 4)) * (punctSum 3 (m - 1) - T) +
          ((X : PS) ^ (2 * m + 3) * punctSum 3 (m - 1) -
            (X : PS) ^ (4 * m) * punctProd (m + 1) (m - 1)) +
          (X : PS) ^ (2 * m + 6) * (punctProd 3 (m - 1) - punctProd 4 (m - 1)) +
          ((X : PS) ^ (2 * m + 6) * punctProd 3 (m - 1) -
            (X : PS) ^ (4 * m + 3) * punctProd (m + 1) (m - 1)) +
          (X : PS) ^ (2 * m + 9) * (punctProd 3 (m - 1) - punctProd 4 (m - 1)) +
          ((X : PS) ^ (2 * m + 8) + X ^ (2 * m + 9) + X ^ (2 * m + 11) + X ^ (2 * m + 12)) *
            punctProd 3 (m - 1) := by
      have hh : (-(X : PS) ^ (2 * m - 1) - X ^ (2 * m + 2) + X ^ (2 * m + 1) + X ^ (2 * m + 3) +
          X ^ (2 * m + 4)) * punctSum 3 (m - 1) =
          (-(X : PS) ^ (2 * m - 1) - X ^ (2 * m + 2)) * punctSum 3 (m - 1) +
            ((X : PS) ^ (2 * m + 1) + X ^ (2 * m + 4)) * punctSum 3 (m - 1) +
            X ^ (2 * m + 3) * punctSum 3 (m - 1) := by ring
      rw [hh, hneg_split]; ring
    rw [hsplit_all]
    exact (((((((seriesNonneg_X_pow _).add (seriesNonneg_X_pow _)).mul hP1).add hP2).add
      ((seriesNonneg_X_pow _).mul (seriesNonneg_punctProd_sub (by omega)))).add hP3).add
      ((seriesNonneg_X_pow _).mul (seriesNonneg_punctProd_sub (by omega)))).add
      (((((seriesNonneg_X_pow _).add (seriesNonneg_X_pow _)).add (seriesNonneg_X_pow _)).add
        (seriesNonneg_X_pow _)).mul (seriesNonneg_punctProd _ _))

/-- Coefficients of $g_m(q)$ vanish below `phiGmOrderBound m`. -/
theorem coeff_phiGmPS_eq_zero_of_lt {m : ℕ} (hm : 1 ≤ m) {k : ℕ}
    (hk : k < phiGmOrderBound m) : PowerSeries.coeff k (phiGmPS m) = 0 := by
  rcases Nat.lt_trichotomy m 4 with hm4 | hm4 | hm4
  · have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl | rfl
    · rw [phiGmOrderBound_one] at hk; rw [phiGmPS_one_spec]
      have h1 : coeff k ((X : PS) ^ 5 * tailSum 1) = 0 :=
        coeff_mul_eq_zero_of_lt (a := 5) (b := 3) (fun i hi ↦ by rw [coeff_X_pow, iteR (by omega)])
          (fun j hj ↦ coeff_tailSum_of_lt 1 j (by omega)) (by omega)
      have h2 : coeff k ((X : PS) ^ 5 * tailSum 2) = 0 :=
        coeff_mul_eq_zero_of_lt (a := 5) (b := 5) (fun i hi ↦ by rw [coeff_X_pow, iteR (by omega)])
          (fun j hj ↦ coeff_tailSum_of_lt 2 j (by omega)) (by omega)
      have h3 : coeff k ((X : PS) ^ 2 * tailSum 2) = 0 :=
        coeff_mul_eq_zero_of_lt (a := 2) (b := 5) (fun i hi ↦ by rw [coeff_X_pow, iteR (by omega)])
          (fun j hj ↦ coeff_tailSum_of_lt 2 j (by omega)) (by omega)
      have h4 : coeff k ((X : PS) ^ 4 * tailSum 2) = 0 :=
        coeff_mul_eq_zero_of_lt (a := 4) (b := 5) (fun i hi ↦ by rw [coeff_X_pow, iteR (by omega)])
          (fun j hj ↦ coeff_tailSum_of_lt 2 j (by omega)) (by omega)
      have h5 : coeff k ((X : PS) ^ 6 * tailSum 3) = 0 :=
        coeff_mul_eq_zero_of_lt (a := 6) (b := 7) (fun i hi ↦ by rw [coeff_X_pow, iteR (by omega)])
          (fun j hj ↦ coeff_tailSum_of_lt 3 j (by omega)) (by omega)
      have h6 : coeff k (X * tailSum 3) = 0 :=
        coeff_mul_eq_zero_of_lt (a := 1) (b := 7)
          (fun i hi ↦ by rw [PowerSeries.coeff_X, iteR (by omega)])
          (fun j hj ↦ coeff_tailSum_of_lt 3 j (by omega)) (by omega)
      simp only [map_sub, map_add, h1, h2, h3, h4, h5, h6, add_zero, sub_zero]
    · rw [phiGmOrderBound_two] at hk; rw [phiGmPS_two_spec]
      have h1 : coeff k (((X : PS) ^ 5 + X ^ 7 + X ^ 8) * tailOddProd 2) = 0 :=
        coeff_mul_eq_zero_of_lt (a := 5) (b := 0) (fun i hi ↦ by
          rw [map_add, map_add, coeff_X_pow, coeff_X_pow, coeff_X_pow, iteR (by omega),
            iteR (by omega), iteR (by omega), add_zero, add_zero])
          (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)) (by omega)
      have h2 : coeff k ((X : PS) ^ 3 * tailSum 2) = 0 :=
        coeff_mul_eq_zero_of_lt (a := 3) (b := 5) (fun i hi ↦ by rw [coeff_X_pow, iteR (by omega)])
          (fun j hj ↦ coeff_tailSum_of_lt 2 j (by omega)) (by omega)
      rw [map_sub, h1, h2, sub_zero]
    · rw [phiGmOrderBound_three] at hk; rw [phiGmPS_three_spec]
      have h1 : coeff k (((X : PS) ^ 9 + 2 * X ^ 10 + X ^ 12 + X ^ 13) * tailSum 3) = 0 :=
        coeff_mul_eq_zero_of_lt (a := 9) (b := 7) (fun i hi ↦ by
          rw [map_add, map_add, map_add, coeff_X_pow, iteR (by omega),
            coeff_two_mul_X_pow i 10 (by omega), coeff_X_pow, iteR (by omega), coeff_X_pow,
            iteR (by omega), add_zero, add_zero, add_zero])
          (fun j hj ↦ coeff_tailSum_of_lt 3 j (by omega)) (by omega)
      have h2 : coeff k (((X : PS) ^ 7 + X ^ 14) * tailSum 4) = 0 :=
        coeff_mul_eq_zero_of_lt (a := 7) (b := 9) (fun i hi ↦ by
          rw [map_add, coeff_X_pow, coeff_X_pow, iteR (by omega), iteR (by omega), add_zero])
          (fun j hj ↦ coeff_tailSum_of_lt 4 j (by omega)) (by omega)
      have h3 : coeff k (((X : PS) ^ 8 + X ^ 15 + X ^ 12) * tailSum 4) = 0 :=
        coeff_mul_eq_zero_of_lt (a := 8) (b := 9) (fun i hi ↦ by
          rw [map_add, map_add, coeff_X_pow, coeff_X_pow, coeff_X_pow, iteR (by omega),
            iteR (by omega), iteR (by omega), add_zero, add_zero])
          (fun j hj ↦ coeff_tailSum_of_lt 4 j (by omega)) (by omega)
      have h4 : coeff k (((X : PS) ^ 5 + X ^ 14) * tailSum 5) = 0 :=
        coeff_mul_eq_zero_of_lt (a := 5) (b := 11) (fun i hi ↦ by
          rw [map_add, coeff_X_pow, coeff_X_pow, iteR (by omega), iteR (by omega), add_zero])
          (fun j hj ↦ coeff_tailSum_of_lt 5 j (by omega)) (by omega)
      simp only [map_sub, map_add, h1, h2, h3, h4, add_zero, sub_zero]
  · rw [phiGmOrderBound_of_four_le (le_of_eq hm4.symm)] at hk
    rw [phiGmPS_four_plus_spec (le_of_eq hm4.symm)]
    have h1 : coeff k ((-(X : PS) ^ (2 * m - 1) - X ^ (2 * m + 2) + X ^ (2 * m + 1) +
        X ^ (2 * m + 3) + X ^ (2 * m + 4)) * punctSum 3 (m - 1)) = 0 :=
      coeff_mul_eq_zero_of_lt (a := 2 * m - 1) (b := 7) (fun i hi ↦ by
        simp only [map_add, map_sub, map_neg, coeff_X_pow,
          iteR (by omega : i ≠ 2 * m - 1), iteR (by omega : i ≠ 2 * m + 2),
          iteR (by omega : i ≠ 2 * m + 1), iteR (by omega : i ≠ 2 * m + 3),
          iteR (by omega : i ≠ 2 * m + 4)]; simp)
        (fun j hj ↦ coeff_punctSum_of_lt 3 (m - 1) j (by omega)) (by omega)
    have h2 : coeff k ((2 * (X : PS) ^ (2 * m + 6) + X ^ (2 * m + 8) + 2 * X ^ (2 * m + 9) +
        X ^ (2 * m + 11) + X ^ (2 * m + 12)) * punctProd 3 (m - 1)) = 0 :=
      coeff_mul_eq_zero_of_lt (a := 2 * m + 6) (b := 0) (fun i hi ↦ by
        rw [map_add, map_add, map_add, map_add, coeff_two_mul_X_pow i (2 * m + 6) (by omega),
          coeff_X_pow, iteR (by omega : i ≠ 2 * m + 8),
          coeff_two_mul_X_pow i (2 * m + 9) (by omega),
          coeff_X_pow, iteR (by omega : i ≠ 2 * m + 11),
          coeff_X_pow, iteR (by omega : i ≠ 2 * m + 12),
          add_zero, add_zero, add_zero, add_zero])
        (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)) (by omega)
    rw [map_add, h1, h2, add_zero]
  · rw [phiGmOrderBound_of_four_le (by omega)] at hk
    rw [phiGmPS_four_plus_spec (by omega)]
    have h1 : coeff k ((-(X : PS) ^ (2 * m - 1) - X ^ (2 * m + 2) + X ^ (2 * m + 1) +
        X ^ (2 * m + 3) + X ^ (2 * m + 4)) * punctSum 3 (m - 1)) = 0 :=
      coeff_mul_eq_zero_of_lt (a := 2 * m - 1) (b := 7) (fun i hi ↦ by
        simp only [map_add, map_sub, map_neg, coeff_X_pow,
          iteR (by omega : i ≠ 2 * m - 1), iteR (by omega : i ≠ 2 * m + 2),
          iteR (by omega : i ≠ 2 * m + 1), iteR (by omega : i ≠ 2 * m + 3),
          iteR (by omega : i ≠ 2 * m + 4)]; simp)
        (fun j hj ↦ coeff_punctSum_of_lt 3 (m - 1) j (by omega)) (by omega)
    have h2 : coeff k ((2 * (X : PS) ^ (2 * m + 6) + X ^ (2 * m + 8) + 2 * X ^ (2 * m + 9) +
        X ^ (2 * m + 11) + X ^ (2 * m + 12)) * punctProd 3 (m - 1)) = 0 :=
      coeff_mul_eq_zero_of_lt (a := 2 * m + 6) (b := 0) (fun i hi ↦ by
        rw [map_add, map_add, map_add, map_add, coeff_two_mul_X_pow i (2 * m + 6) (by omega),
          coeff_X_pow, iteR (by omega : i ≠ 2 * m + 8),
          coeff_two_mul_X_pow i (2 * m + 9) (by omega),
          coeff_X_pow, iteR (by omega : i ≠ 2 * m + 11),
          coeff_X_pow, iteR (by omega : i ≠ 2 * m + 12),
          add_zero, add_zero, add_zero, add_zero])
        (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)) (by omega)
    rw [map_add, h1, h2, add_zero]

private lemma summable_phiFmPS_succ : Summable fun m : ℕ ↦ phiFmPS (m + 1) := by
  apply summable_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k ↦ Filter.eventually_atTop.mpr ⟨k + 4, ?_⟩
  intro m hm
  rw [phiFmPS_of_four_le (by omega)]
  refine lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : k < 2 * (m + 1) - 1))
    (PowerSeries.le_order _ _ fun i hi ↦ ?_)
  have hi' := Nat.cast_lt.mp hi
  simp only [map_add, map_sub, map_neg, coeff_X_pow,
    iteR (by omega : i ≠ 2 * (m + 1) - 1), iteR (by omega : i ≠ 2 * (m + 1) + 1),
    iteR (by omega : i ≠ 2 * (m + 1) + 2), iteR (by omega : i ≠ 2 * (m + 1) + 3),
    iteR (by omega : i ≠ 2 * (m + 1) + 4)]
  simp

private lemma summable_phiGmPS_succ : Summable fun m : ℕ ↦ phiGmPS (m + 1) := by
  apply summable_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k ↦ Filter.eventually_atTop.mpr ⟨k + 4, ?_⟩
  intro m hm
  refine lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : k < 2 * (m + 1) + 6)) ?_
  exact PowerSeries.le_order _ _ fun i hi ↦
    coeff_phiGmPS_eq_zero_of_lt (by omega)
      (lt_of_lt_of_le (Nat.cast_lt.mp hi) (by rw [phiGmOrderBound_of_four_le (by omega)]))

/-- Strong analytic inequality `(q^4 + q - 1) F_2(q) ≻_{1, 3, 4, 6, 8} 0`. -/
theorem seriesNonnegExcept_poly_mul_phiF2PS :
    SeriesNonnegExcept ({1, 3, 4, 6, 8} : Set ℕ)
      (((X : PowerSeries ℤ) ^ 4 + X - 1) * phiF2PS) := by
  have hts : ((X : PS) ^ 4 + X - 1) * phiF2PS =
      (∑' m : ℕ, phiFmPS (m + 1)) + ∑' m : ℕ, phiGmPS (m + 1) := by
    have hmul : ∀ m : ℕ, ((X : PS) ^ 4 + X - 1) * ((X : PS) ^ (2 * m + 1) *
          ∏' ℓ : {ℓ : ℕ // ℓ ≠ m}, (1 + (X : PS) ^ (2 * ℓ.1 + 1))) =
        phiFmPS (m + 1) + phiGmPS (m + 1) := fun m ↦ by
      have h0 : ((X : PS) ^ 4 + X - 1) * (X : PS) ^ (2 * (m + 1) - 1) *
          (∏' ℓ : {ℓ : ℕ // ℓ ≠ m + 1 - 1}, (1 + (X : PS) ^ (2 * ℓ.1 + 1))) =
          phiFmPS (m + 1) + phiGmPS (m + 1) := puncturedOddProd_mul_poly_eq (by omega)
      change ((X : PS) ^ 4 + X - 1) * (X : PS) ^ (2 * m + 1) *
          (∏' ℓ : {ℓ : ℕ // ℓ ≠ m}, (1 + (X : PS) ^ (2 * ℓ.1 + 1))) =
          phiFmPS (m + 1) + phiGmPS (m + 1) at h0
      rw [← mul_assoc]; exact h0
    have hsum : Summable fun m : ℕ ↦ (X : PS) ^ (2 * m + 1) *
        ∏' ℓ : {ℓ : ℕ // ℓ ≠ m}, (1 + (X : PS) ^ (2 * ℓ.1 + 1)) := by
      apply summable_of_tendsto_order_atTop_nhds_top
      refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k ↦
        Filter.eventually_atTop.mpr ⟨k + 1, fun m hm ↦ ?_⟩
      refine lt_of_lt_of_le ?_ (le_trans le_self_add (PowerSeries.le_order_mul _ _))
      rw [PowerSeries.order_X_pow]; norm_cast; omega
    rw [phiF2PS_eq_tsum_prod_ne, ps_mul_tsum _ hsum]
    simp_rw [hmul]
    exact summable_phiFmPS_succ.tsum_add summable_phiGmPS_succ
  have htel_sum : Summable fun j : ℕ ↦ (X : PS) ^ (2 * j + 11) := by
    apply summable_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k ↦ Filter.eventually_atTop.mpr ⟨k + 1, ?_⟩
    intro j hj; rw [PowerSeries.order_X_pow]; norm_cast; omega
  have htail_sum : Summable fun j : ℕ ↦ (X : PS) ^ (2 * j + 17) := by
    apply summable_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k ↦ Filter.eventually_atTop.mpr ⟨k + 1, ?_⟩
    intro j hj; rw [PowerSeries.order_X_pow]; norm_cast; omega
  have htel11 : (∑' j : ℕ, (X : PS) ^ (2 * j + 11)) =
      (X : PS) ^ 11 + X ^ 13 + X ^ 15 + ∑' j : ℕ, (X : PS) ^ (2 * j + 17) := by
    have hsh : (∑' j : ℕ, (X : PS) ^ (2 * (j + 3) + 11)) = ∑' j : ℕ, (X : PS) ^ (2 * j + 17) :=
      tsum_congr fun j ↦ by rw [show 2 * (j + 3) + 11 = 2 * j + 17 by omega]
    rw [← htel_sum.sum_add_tsum_nat_add 3, hsh, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
  have hf_sum : (∑' m : ℕ, phiFmPS (m + 1)) =
      (-X + X ^ 2 - X ^ 3 - X ^ 4 + X ^ 5 - X ^ 6 - X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11 +
          2 * X ^ 13) + ∑' j : ℕ, (X : PS) ^ (2 * j + 17) := by
    rw [← summable_phiFmPS_succ.sum_add_tsum_nat_add 3]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, phiFmPS_one,
      phiFmPS_two, phiFmPS_three]
    have htel : (∑' j : ℕ, phiFmPS (j + 3 + 1)) = -(X ^ 7 + X ^ 10) +
        ∑' j : ℕ, (X : PS) ^ (2 * j + 11) := by
      ext k
      have hsj : Summable fun j : ℕ ↦ phiFmPS (j + 3 + 1) :=
        (summable_phiFmPS_succ.comp_injective (add_left_injective 3)).congr fun _ ↦ rfl
      rw [hsj.map_tsum _ (continuous_coeff ℤ k), map_add,
        htel_sum.map_tsum _ (continuous_coeff ℤ k)]
      have hcut (N : ℕ) (hk : k < 2 * N + 7) :
          (∑' j : ℕ, coeff k (phiFmPS (j + 3 + 1))) =
            ∑ j ∈ Fr N, coeff k (phiFmPS (j + 3 + 1)) := by
        refine tsum_eq_sum fun j hj ↦ ?_
        rw [mem_range] at hj
        rw [phiFmPS_of_four_le (by omega)]
        simp only [map_add, map_sub, map_neg, coeff_X_pow,
          iteR (by omega : k ≠ 2 * (j + 3 + 1) - 1), iteR (by omega : k ≠ 2 * (j + 3 + 1) + 1),
          iteR (by omega : k ≠ 2 * (j + 3 + 1) + 2), iteR (by omega : k ≠ 2 * (j + 3 + 1) + 3),
          iteR (by omega : k ≠ 2 * (j + 3 + 1) + 4)]; simp
      have hcut2 (N : ℕ) (hk : k < 2 * N + 11) :
          (∑' j : ℕ, coeff k ((X : PS) ^ (2 * j + 11))) =
            ∑ j ∈ Fr N, coeff k ((X : PS) ^ (2 * j + 11)) :=
        tsum_eq_sum fun j hj ↦ by rw [mem_range] at hj; rw [coeff_X_pow, iteR (by omega)]
      rw [hcut (k + 1) (by omega), hcut2 (k + 1) (by omega)]
      have hfin (N : ℕ) : (∑ j ∈ Fr (N + 1), phiFmPS (j + 3 + 1)) =
          -((X : PS) ^ 7 + X ^ 10) + ((X : PS) ^ (2 * (N + 1) + 7) + X ^ (2 * (N + 1) + 10)) +
            ∑ j ∈ Fr (N + 1), (X : PS) ^ (2 * j + 11) := by
        induction N with
        | zero =>
          rw [Finset.sum_range_one, Finset.sum_range_one, phiFmPS_of_four_le (by omega)]
          norm_num; ring
        | succ N ih =>
          rw [sum_range_succ, ih, sum_range_succ _ (N + 1), phiFmPS_of_four_le (by omega)]
          have e1 : 2 * (N + 1 + 3 + 1) - 1 = 2 * (N + 1) + 7 := by omega
          have e2 : 2 * (N + 1 + 3 + 1) + 1 = 2 * (N + 1) + 9 := by omega
          have e3 : 2 * (N + 1 + 3 + 1) + 2 = 2 * (N + 1) + 10 := by omega
          have e4 : 2 * (N + 1 + 3 + 1) + 3 = 2 * (N + 1) + 11 := by omega
          have e5 : 2 * (N + 1 + 3 + 1) + 4 = 2 * (N + 1) + 12 := by omega
          have e6 : 2 * (N + 1) + 9 = 2 * (N + 1 + 1) + 7 := by omega
          have e7 : 2 * (N + 1) + 12 = 2 * (N + 1 + 1) + 10 := by omega
          rw [e1, e2, e3, e4, e5, e6, e7]; ring
      rw [← map_sum, hfin k, ← map_sum, map_add, map_add, map_add,
        coeff_X_pow, iteR (by omega : k ≠ 2 * (k + 1) + 7),
        coeff_X_pow, iteR (by omega : k ≠ 2 * (k + 1) + 10), add_zero, add_zero]
    rw [htel, htel11]; ring
  have hpoly : SeriesNonnegExcept ({1, 3, 4, 6, 8} : Set ℕ)
      (-X + X ^ 2 - X ^ 3 - X ^ 4 + X ^ 5 - X ^ 6 - X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11 +
        2 * X ^ 13) := by
    rw [seriesNonnegExcept_iff]; intro n hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    simp only [map_add, map_sub, map_neg, PowerSeries.coeff_X, coeff_X_pow,
      show coeff n (2 * (X : PS) ^ 13) = if n = 13 then 2 else 0 by
        rw [two_mul, map_add, coeff_X_pow]; split_ifs <;> omega]
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;>
      simp at hn ⊢
  have hg_nonneg : SeriesNonneg (∑' m : ℕ, phiGmPS (m + 1)) :=
    SeriesNonneg.tsum summable_phiGmPS_succ fun m ↦ seriesNonneg_phiGmPS (by omega)
  have htel_nonneg : SeriesNonneg (∑' j : ℕ, (X : PS) ^ (2 * j + 17)) :=
    SeriesNonneg.tsum htail_sum fun _ ↦ seriesNonneg_X_pow _
  rw [hts, hf_sum]
  have h1 := hpoly.add (htel_nonneg.seriesNonnegExcept ∅)
  have h2 := h1.add (hg_nonneg.seriesNonnegExcept ∅)
  simpa using h2

/-- Weakened range form `(q^4 + q - 1) F_2(q) ≻_{Finset.range 9} 0`. -/
theorem seriesNonnegExcept_poly_mul_phiF2PS_range :
    SeriesNonnegExcept (Finset.range 9 : Set ℕ)
      (((X : PowerSeries ℤ) ^ 4 + X - 1) * phiF2PS) :=
  seriesNonnegExcept_poly_mul_phiF2PS.mono fun n hn ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
      Finset.mem_range] at hn ⊢
    omega

/-- Coefficient inequality `coeff n phiF2PS ≤ coeff (n - 1) phiF2PS + coeff (n - 4) phiF2PS` for
all `9 ≤ n`. -/
theorem coeff_phiF2PS_le_sub_one_add_sub_four {n : ℕ} (hn : 9 ≤ n) :
    PowerSeries.coeff n phiF2PS ≤
      PowerSeries.coeff (n - 1) phiF2PS + PowerSeries.coeff (n - 4) phiF2PS := by
  have h0 := seriesNonnegExcept_iff.mp seriesNonnegExcept_poly_mul_phiF2PS_range n (by
    simp only [Finset.mem_coe, Finset.mem_range]; omega)
  have h1 : coeff n (((X : PS) ^ 4 + X - 1) * phiF2PS) =
      coeff (n - 4) phiF2PS + coeff (n - 1) phiF2PS - coeff n phiF2PS := by
    rw [sub_mul, add_mul, one_mul, map_sub, map_add, coeff_X_pow_mul', iteL (by omega),
      show (X : PS) * phiF2PS = (X : PS) ^ 1 * phiF2PS by rw [pow_one],
      coeff_X_pow_mul', iteL (by omega)]
  omega

end Papers.arxiv_2202_03329
