module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang and Csaba Sándor,
   "On function SX of additive complements", arXiv:2210.09680 (2022-10-18),
   https://arxiv.org/abs/2210.09680. Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2210_09680.TheoremThree

/-!
# Infimum and Supremum of $SX(A, B)$ for Perfect Additive Complements

Formalization of the sharp lower bound, exact infimum $\sqrt[4]{4.5}$, and unbounded supremum
$\infty$ of the Erdős–Freud function $SX(A, B)$ over perfect additive complements $(A, B)$ in
Fang–Sándor, *On function $SX$ of additive complements* (`arXiv:2210.09680v1`), together with an
explicit asymptotic additive complement witness strictly inside the subcritical density regime
$(0, C_0)$.

## Main declarations

- **Mixed-radix peak-product bound and odd-to-even radix ratio**:
  - `Papers.arxiv_2210_09680.radixOddEvenRatio`,
    `Papers.arxiv_2210_09680.radixOddEvenRatio_def`,
    `Papers.arxiv_2210_09680.inv_evenPeakRatio_sq_mul_inv_oddPeakRatio_sq`,
    `Papers.arxiv_2210_09680.inv_evenPeakRatio_sq_mul_inv_oddPeakRatio_sq_le`,
    `Papers.arxiv_2210_09680.fourthRoot_four_point_five_le_max_peakRatio_of_three_le`,
    `Papers.arxiv_2210_09680.
      sxValue_mixedRadix_eq_top_of_eventually_two_odd_frequently_three_even`,
    `Papers.arxiv_2210_09680.sxValue_mixedRadix_of_eventually_two`,
    `Papers.arxiv_2210_09680.fourthRoot_four_point_five_le_sxValue_mixedRadix`.
- **Approximating family achieving the infimum $\sqrt[4]{4.5}$**:
  - `Papers.arxiv_2210_09680.approxOptimalRadix`,
    `Papers.arxiv_2210_09680.approxOptimalRadix_def`,
    `Papers.arxiv_2210_09680.approxOptimalSX`,
    `Papers.arxiv_2210_09680.approxOptimalSX_def`,
    `Papers.arxiv_2210_09680.sxValue_approxOptimalRadix`,
    `Papers.arxiv_2210_09680.tendsto_approxOptimalSX`,
    `Papers.arxiv_2210_09680.tendsto_sxValue_approxOptimalRadix`.
- **Exact infimum of $SX(A, B)$ for perfect additive complements**:
  - `Papers.arxiv_2210_09680.fourthRoot_four_point_five_bounds`,
    `Papers.arxiv_2210_09680.fourthRoot_four_point_five_le_sxValue`,
    `Papers.arxiv_2210_09680.fourthRoot_four_point_five_le_limsup_real`,
    `Papers.arxiv_2210_09680.sInf_sxValue_perfectAdditiveComplement`,
    `Papers.arxiv_2210_09680.sInf_sxValue_infinite_perfectAdditiveComplement`,
    `Papers.arxiv_2210_09680.nonempty_real_sxValue_perfectAdditiveComplement`,
    `Papers.arxiv_2210_09680.bddBelow_real_sxValue_perfectAdditiveComplement`,
    `Papers.arxiv_2210_09680.sInf_sxValue_perfectAdditiveComplement_real`.
- **Unbounded supremum of $SX(A, B)$ for perfect additive complements**:
  - `Papers.arxiv_2210_09680.alternatingTwoThreeRadix`,
    `Papers.arxiv_2210_09680.alternatingTwoThreeRadix_def`,
    `Papers.arxiv_2210_09680.isPerfectAdditiveComplement_alternatingTwoThreeRadix`,
    `Papers.arxiv_2210_09680.tendsto_oddPeakRatio_alternatingTwoThreeRadix_atTop`,
    `Papers.arxiv_2210_09680.sxValue_alternatingTwoThreeRadix_eq_top`,
    `Papers.arxiv_2210_09680.sSup_sxValue_infinite_perfectAdditiveComplement`,
    `Papers.arxiv_2210_09680.sSup_sxValue_perfectAdditiveComplement`.
- **Concrete subcritical density witness in $(0, C_0)$**:
  - `Papers.arxiv_2210_09680.isAdditiveComplement_witness_delta_one_fiftieth`.

## Source correspondence

- `main.tex` (`arXiv:2210.09680v1`):
  - Approximating mixed-radix family $(A^{(k)}, B^{(k)})$ with $m_2^{(k)} / m_1^{(k)} \to \sqrt{2}$
    and $m_n^{(k)} = 2$ for $n \ge 3$ (lines 441–443): `approxOptimalRadix`, `approxOptimalSX`,
    `sxValue_approxOptimalRadix`, `tendsto_approxOptimalSX`, `tendsto_sxValue_approxOptimalRadix`.
  - Squared-reciprocal product bound $\le 2 / 9$ when $m_{2s} \ge 3$ (lines 460–515):
    `inv_evenPeakRatio_sq_mul_inv_oddPeakRatio_sq`,
    `inv_evenPeakRatio_sq_mul_inv_oddPeakRatio_sq_le`,
    `fourthRoot_four_point_five_le_max_peakRatio_of_three_le`.
  - Remaining cases $m_{2s} = 2$ eventually with $m_{2t-1} \ge 3$ infinitely often vs. $m_t = 2$
    eventually (lines 516–536):
    `sxValue_mixedRadix_eq_top_of_eventually_two_odd_frequently_three_even`,
    `sxValue_mixedRadix_of_eventually_two`, `fourthRoot_four_point_five_le_sxValue_mixedRadix`.
  -  (lines 300–302, proof lines 441–538):
    `fourthRoot_four_point_five_le_sxValue`, `fourthRoot_four_point_five_le_limsup_real`,
    `sInf_sxValue_perfectAdditiveComplement`, `sInf_sxValue_infinite_perfectAdditiveComplement`,
    `sInf_sxValue_perfectAdditiveComplement_real`.
  - Remark after  (lines 305–306): `alternatingTwoThreeRadix`,
    `sxValue_alternatingTwoThreeRadix_eq_top`, `sSup_sxValue_infinite_perfectAdditiveComplement`,
    `sSup_sxValue_perfectAdditiveComplement`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09680

/-! ### 1. Mixed-radix prefix identities, odd-to-even ratio, and three-case lower bound -/

section MixedRadixLowerBound

/-- Odd-to-even cumulative radix ratio
`(∏ i < s, m (2 * i + 1)) / (∏ i < s, m (2 * i))`. -/
noncomputable def radixOddEvenRatio (m : ℕ → ℕ) (s : ℕ) : ℝ :=
  (∏ i ∈ Finset.range s, (m (2 * i + 1) : ℝ)) / (∏ i ∈ Finset.range s, (m (2 * i) : ℝ))

/-- Definitional unfolding of `radixOddEvenRatio`. -/
theorem radixOddEvenRatio_def (m : ℕ → ℕ) (s : ℕ) :
    radixOddEvenRatio m s =
      (∏ i ∈ Finset.range s, (m (2 * i + 1) : ℝ)) /
        (∏ i ∈ Finset.range s, (m (2 * i) : ℝ)) := rfl

@[simp]
theorem radixOddEvenRatio_zero (m : ℕ → ℕ) : radixOddEvenRatio m 0 = 1 := by
  simp [radixOddEvenRatio_def]

/-- One-step recurrence for `radixOddEvenRatio`. -/
theorem radixOddEvenRatio_succ (m : ℕ → ℕ) (s : ℕ) :
    radixOddEvenRatio m (s + 1) =
      radixOddEvenRatio m s * ((m (2 * s + 1) : ℝ) / (m (2 * s) : ℝ)) := by
  rw [radixOddEvenRatio_def, Finset.prod_range_succ, Finset.prod_range_succ, mul_div_mul_comm,
    ← radixOddEvenRatio_def]

/-- Positivity of `radixOddEvenRatio m s` when `∀ i, 2 ≤ m i`. -/
theorem radixOddEvenRatio_pos {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (s : ℕ) :
    0 < radixOddEvenRatio m s := by
  rw [radixOddEvenRatio_def]
  refine div_pos (Finset.prod_pos fun i _ ↦ ?_) (Finset.prod_pos fun i _ ↦ ?_)
  · exact_mod_cast (by have := hm (2 * i + 1); omega : 0 < m (2 * i + 1))
  · exact_mod_cast (by have := hm (2 * i); omega : 0 < m (2 * i))

private lemma fourthRoot_le_of_le_pow_four {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x)
    (h : c ≤ x ^ 4) : c ^ (1 / 4 : ℝ) ≤ x := by
  calc
    c ^ (1 / 4 : ℝ) ≤ (x ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hc h (by norm_num)
    _ = (x ^ ((4 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := by rw [Real.rpow_natCast]
    _ = x ^ (((4 : ℕ) : ℝ) * (1 / 4 : ℝ)) := (Real.rpow_mul hx _ _).symm
    _ = x := by rw [show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]

private lemma sqrt_sqrt_eq_fourthRoot {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (Real.sqrt c) = c ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hc]
  congr 1
  norm_num

private lemma fourthRoot_four_point_five_le_max_of_mul_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : (4.5 : ℝ) ≤ (a * b) ^ 2) :
    (4.5 : ℝ) ^ (1 / 4 : ℝ) ≤ max a b := by
  set M := max a b
  have hM_nn : 0 ≤ M := le_max_of_le_left ha
  have hab_le_M : a * b ≤ M ^ 2 := by
    rw [sq]
    exact mul_le_mul (le_max_left a b) (le_max_right a b) hb hM_nn
  have hpow4 : (4.5 : ℝ) ≤ M ^ 4 := by
    calc
      (4.5 : ℝ) ≤ (a * b) ^ 2 := hab
      _ ≤ (M ^ 2) ^ 2 := pow_le_pow_left₀ (mul_nonneg ha hb) hab_le_M 2
      _ = M ^ 4 := by ring
  exact fourthRoot_le_of_le_pow_four (by norm_num) hM_nn hpow4

private lemma mixedRadixProd_two_mul (m : ℕ → ℕ) (s : ℕ) :
    Nat.mixedRadixProd m (2 * s) =
      (∏ i ∈ Finset.range s, m (2 * i)) * (∏ i ∈ Finset.range s, m (2 * i + 1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2 * (s + 1) = 2 * s + 1 + 1 by omega, Nat.mixedRadixProd_succ,
      Nat.mixedRadixProd_succ, ih, Finset.prod_range_succ, Finset.prod_range_succ]
    ring

private lemma sum_range_two_mul_split (g : ℕ → ℕ) (s : ℕ) :
    ∑ j ∈ Finset.range (2 * s), g j =
      (∑ i ∈ Finset.range s, g (2 * i)) + (∑ i ∈ Finset.range s, g (2 * i + 1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2 * (s + 1) = 2 * s + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private lemma mixedRadixEvenPrefixMax_add_oddPrefixMax_add_one {m : ℕ → ℕ}
    (hm : ∀ i, 2 ≤ m i) (s : ℕ) :
    Nat.mixedRadixEvenPrefixMax m s + Nat.mixedRadixOddPrefixMax m s + 1 =
      Nat.mixedRadixProd m (2 * s) := by
  have h1 := Nat.one_add_sum_pred_mul_mixedRadixProd (m := m) (k := 2 * s)
    fun i _ ↦ by have := hm i; omega
  rw [sum_range_two_mul_split, ← Nat.mixedRadixEvenPrefixMax_def,
    ← Nat.mixedRadixOddPrefixMax_def] at h1
  omega

private lemma mixedRadixEvenPrefixMax_succ (m : ℕ → ℕ) (s : ℕ) :
    Nat.mixedRadixEvenPrefixMax m (s + 1) =
      Nat.mixedRadixEvenPrefixMax m s + (m (2 * s) - 1) * Nat.mixedRadixProd m (2 * s) := by
  rw [Nat.mixedRadixEvenPrefixMax_def, Finset.sum_range_succ, ← Nat.mixedRadixEvenPrefixMax_def]

private lemma mixedRadixOddPrefixMax_succ (m : ℕ → ℕ) (s : ℕ) :
    Nat.mixedRadixOddPrefixMax m (s + 1) =
      Nat.mixedRadixOddPrefixMax m s +
        (m (2 * s + 1) - 1) * Nat.mixedRadixProd m (2 * s + 1) := by
  rw [Nat.mixedRadixOddPrefixMax_def, Finset.sum_range_succ, ← Nat.mixedRadixOddPrefixMax_def]

private lemma mixedRadixEvenPrefixMax_succ_lt {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (s : ℕ) :
    Nat.mixedRadixEvenPrefixMax m (s + 1) < Nat.mixedRadixProd m (2 * s + 1) := by
  have hpart := mixedRadixEvenPrefixMax_add_oddPrefixMax_add_one hm s
  have hm_ge1 : 1 ≤ m (2 * s) := by have := hm (2 * s); omega
  calc
    Nat.mixedRadixEvenPrefixMax m (s + 1)
        = Nat.mixedRadixEvenPrefixMax m s + (m (2 * s) - 1) * Nat.mixedRadixProd m (2 * s) :=
          mixedRadixEvenPrefixMax_succ m s
    _ < Nat.mixedRadixProd m (2 * s) + (m (2 * s) - 1) * Nat.mixedRadixProd m (2 * s) :=
        Nat.add_lt_add_right (by omega) _
    _ = (1 + (m (2 * s) - 1)) * Nat.mixedRadixProd m (2 * s) := by ring
    _ = m (2 * s) * Nat.mixedRadixProd m (2 * s) := by rw [Nat.add_sub_of_le hm_ge1]
    _ = Nat.mixedRadixProd m (2 * s + 1) := by rw [Nat.mixedRadixProd_succ, mul_comm]

private lemma cast_mixedRadixEvenPrefixMax {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (s : ℕ) :
    (Nat.mixedRadixEvenPrefixMax m s : ℝ) =
      ∑ i ∈ Finset.range s, ((m (2 * i) : ℝ) - 1) * (Nat.mixedRadixProd m (2 * i) : ℝ) := by
  rw [Nat.mixedRadixEvenPrefixMax_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_mul, Nat.cast_sub (by have := hm (2 * i); omega), Nat.cast_one]

private lemma cast_mixedRadixOddPrefixMax {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (s : ℕ) :
    (Nat.mixedRadixOddPrefixMax m s : ℝ) =
      ∑ i ∈ Finset.range s,
        ((m (2 * i + 1) : ℝ) - 1) * (Nat.mixedRadixProd m (2 * i + 1) : ℝ) := by
  rw [Nat.mixedRadixOddPrefixMax_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_mul, Nat.cast_sub (by have := hm (2 * i + 1); omega), Nat.cast_one]

/-- Exact algebraic identity expressing the product of squared reciprocals of `evenPeakRatio` and
`oddPeakRatio` in terms of `Nat.mixedRadixEvenPrefixMax`, `Nat.mixedRadixOddPrefixMax`, and
`Nat.mixedRadixProd m (2 * s)`. -/
theorem inv_evenPeakRatio_sq_mul_inv_oddPeakRatio_sq {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    {s : ℕ} (hs : 1 ≤ s) :
    (1 / (evenPeakRatio m s) ^ 2) * (1 / (oddPeakRatio m s) ^ 2) =
      ((Nat.mixedRadixEvenPrefixMax m s : ℝ) * (Nat.mixedRadixOddPrefixMax m s : ℝ)) /
        (Nat.mixedRadixProd m (2 * s) : ℝ) ^ 2 := by
  rw [inv_evenPeakRatio_sq hm hs, inv_oddPeakRatio_sq hm hs,
    ← cast_mixedRadixEvenPrefixMax hm s, ← cast_mixedRadixOddPrefixMax hm s,
    div_mul_div_comm, ← mul_pow, mixedRadixProd_two_mul]
  push_cast
  rfl

/-- Whenever `∀ i, 2 ≤ m i` and `3 ≤ m (2 * s + 1)`, the product of squared reciprocals of
`evenPeakRatio m (s + 1)` and `oddPeakRatio m (s + 1)` is at most `2 / 9`. -/
theorem inv_evenPeakRatio_sq_mul_inv_oddPeakRatio_sq_le {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    {s : ℕ} (hm3 : 3 ≤ m (2 * s + 1)) :
    (1 / (evenPeakRatio m (s + 1)) ^ 2) * (1 / (oddPeakRatio m (s + 1)) ^ 2) ≤ 2 / 9 := by
  set X : ℝ := (Nat.mixedRadixEvenPrefixMax m (s + 1) : ℝ)
  set Y : ℝ := (Nat.mixedRadixOddPrefixMax m (s + 1) : ℝ)
  set P₁ : ℝ := (Nat.mixedRadixProd m (2 * s + 1) : ℝ)
  set y : ℝ := (m (2 * s + 1) : ℝ)
  set P₂ : ℝ := (Nat.mixedRadixProd m (2 * (s + 1)) : ℝ)
  have hP₂_eq : P₂ = P₁ * y := by
    dsimp only [P₂, P₁, y]
    rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, Nat.mixedRadixProd_succ, Nat.cast_mul]
  have hP₂_pos : 0 < P₂ := by
    dsimp only [P₂]
    exact_mod_cast Nat.mixedRadixProd_pos fun i _ ↦ by have := hm i; omega
  have hX_nn : 0 ≤ X := Nat.cast_nonneg _
  have hP₁_nn : 0 ≤ P₁ := Nat.cast_nonneg _
  have hX_le : X ≤ P₁ := by
    dsimp only [X, P₁]
    exact_mod_cast (mixedRadixEvenPrefixMax_succ_lt hm s).le
  have hXY_le : X + Y ≤ P₁ * y := by
    have hpart : X + Y + 1 = P₂ := by
      dsimp only [X, Y, P₂]
      exact_mod_cast mixedRadixEvenPrefixMax_add_oddPrefixMax_add_one hm (s + 1)
    linarith [hP₂_eq]
  have hy3 : (3 : ℝ) ≤ y := by dsimp only [y]; exact_mod_cast hm3
  have hXY_prod : X * Y ≤ P₁ ^ 2 * (y - 1) := by
    have h1 : X * Y ≤ X * (P₁ * y - X) := mul_le_mul_of_nonneg_left (by linarith) hX_nn
    have h2 : 0 ≤ (P₁ - X) * (P₁ * (y - 1) - X) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  have hy_quad : 9 * (y - 1) ≤ 2 * y ^ 2 := by
    have hnonneg : 0 ≤ (y - 3) * (2 * y - 3) := mul_nonneg (by linarith) (by linarith)
    linarith
  have h9 : 9 * (X * Y) ≤ 2 * P₂ ^ 2 := by
    calc
      9 * (X * Y) ≤ P₁ ^ 2 * (9 * (y - 1)) := by linarith
      _ ≤ P₁ ^ 2 * (2 * y ^ 2) := mul_le_mul_of_nonneg_left hy_quad (sq_nonneg P₁)
      _ = 2 * P₂ ^ 2 := by rw [hP₂_eq]; ring
  rw [inv_evenPeakRatio_sq_mul_inv_oddPeakRatio_sq hm (Nat.succ_pos s),
    div_le_div_iff₀ (sq_pos_of_pos hP₂_pos) (by norm_num)]
  dsimp only [X, Y, P₂] at h9
  linarith

/-- Pointwise peak lower bound: whenever `∀ i, 2 ≤ m i` and `3 ≤ m (2 * s + 1)`,
`4.5 ^ (1 / 4) ≤ max (evenPeakRatio m (s + 1)) (oddPeakRatio m (s + 1))`. -/
theorem fourthRoot_four_point_five_le_max_peakRatio_of_three_le {m : ℕ → ℕ}
    (hm : ∀ i, 2 ≤ m i) {s : ℕ} (hm3 : 3 ≤ m (2 * s + 1)) :
    (4.5 : ℝ) ^ (1 / 4 : ℝ) ≤ max (evenPeakRatio m (s + 1)) (oddPeakRatio m (s + 1)) := by
  set e := evenPeakRatio m (s + 1)
  set o := oddPeakRatio m (s + 1)
  have he_pos : 0 < e := evenPeakRatio_pos hm (Nat.succ_pos s)
  have ho_pos : 0 < o := oddPeakRatio_pos hm (Nat.succ_pos s)
  have heo_pos : 0 < (e * o) ^ 2 := sq_pos_of_pos (mul_pos he_pos ho_pos)
  have hdiv : 1 / (e * o) ^ 2 ≤ 2 / 9 := by
    calc
      1 / (e * o) ^ 2 = (1 / e ^ 2) * (1 / o ^ 2) := by ring
      _ ≤ 2 / 9 := inv_evenPeakRatio_sq_mul_inv_oddPeakRatio_sq_le hm hm3
  rw [div_le_div_iff₀ heo_pos (by norm_num)] at hdiv
  exact fourthRoot_four_point_five_le_max_of_mul_sq he_pos.le ho_pos.le (by linarith)

private lemma prod_parity_cast_ne_zero {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (b s : ℕ) :
    (∏ i ∈ Finset.range s, (m (2 * i + b) : ℝ)) ≠ 0 :=
  (Finset.prod_pos fun i _ ↦ by
    exact_mod_cast (by have := hm (2 * i + b); omega : 0 < m (2 * i + b))).ne'

private lemma inv_evenPeakRatio_sq_eq_frac_mul_ratio {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    {s : ℕ} (hs : 1 ≤ s) :
    1 / (evenPeakRatio m s) ^ 2 =
      ((Nat.mixedRadixEvenPrefixMax m s : ℝ) / (Nat.mixedRadixProd m (2 * s) : ℝ)) *
        radixOddEvenRatio m s := by
  have hA : (∏ i ∈ Finset.range s, (m (2 * i) : ℝ)) ≠ 0 := by
    simpa using prod_parity_cast_ne_zero hm 0 s
  have hB := prod_parity_cast_ne_zero hm 1 s
  rw [inv_evenPeakRatio_sq hm hs, ← cast_mixedRadixEvenPrefixMax hm s, mixedRadixProd_two_mul,
    Nat.cast_mul, Nat.cast_prod, Nat.cast_prod, radixOddEvenRatio_def]
  field_simp [hA, hB]

private lemma inv_oddPeakRatio_sq_eq_frac_div_ratio {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    {s : ℕ} (hs : 1 ≤ s) :
    1 / (oddPeakRatio m s) ^ 2 =
      ((Nat.mixedRadixOddPrefixMax m s : ℝ) / (Nat.mixedRadixProd m (2 * s) : ℝ)) /
        radixOddEvenRatio m s := by
  have hA : (∏ i ∈ Finset.range s, (m (2 * i) : ℝ)) ≠ 0 := by
    simpa using prod_parity_cast_ne_zero hm 0 s
  have hB := prod_parity_cast_ne_zero hm 1 s
  rw [inv_oddPeakRatio_sq hm hs, ← cast_mixedRadixOddPrefixMax hm s, mixedRadixProd_two_mul,
    Nat.cast_mul, Nat.cast_prod, Nat.cast_prod, radixOddEvenRatio_def]
  field_simp [hA, hB]

private lemma evenPrefixFrac_le_one {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (s : ℕ) :
    (Nat.mixedRadixEvenPrefixMax m s : ℝ) / (Nat.mixedRadixProd m (2 * s) : ℝ) ≤ 1 := by
  have hpart := mixedRadixEvenPrefixMax_add_oddPrefixMax_add_one hm s
  have hP_pos : (0 : ℝ) < (Nat.mixedRadixProd m (2 * s) : ℝ) := by
    exact_mod_cast Nat.mixedRadixProd_pos fun i _ ↦ by have := hm i; omega
  rw [div_le_one hP_pos]
  exact_mod_cast (by omega : Nat.mixedRadixEvenPrefixMax m s ≤ Nat.mixedRadixProd m (2 * s))

private lemma oddPrefixFrac_le_one {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (s : ℕ) :
    (Nat.mixedRadixOddPrefixMax m s : ℝ) / (Nat.mixedRadixProd m (2 * s) : ℝ) ≤ 1 := by
  have hpart := mixedRadixEvenPrefixMax_add_oddPrefixMax_add_one hm s
  have hP_pos : (0 : ℝ) < (Nat.mixedRadixProd m (2 * s) : ℝ) := by
    exact_mod_cast Nat.mixedRadixProd_pos fun i _ ↦ by have := hm i; omega
  rw [div_le_one hP_pos]
  exact_mod_cast (by omega : Nat.mixedRadixOddPrefixMax m s ≤ Nat.mixedRadixProd m (2 * s))

private lemma tendsto_atTop_of_inv_sq_tendsto_zero {f : ℕ → ℝ}
    (hf_pos : ∀ᶠ s in Filter.atTop, 0 < f s)
    (hinv : Filter.Tendsto (fun s ↦ 1 / (f s) ^ 2) Filter.atTop (nhds 0)) :
    Filter.Tendsto f Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  set M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hM_inv : 0 < 1 / M ^ 2 := by positivity
  have hev := hinv.eventually (gt_mem_nhds hM_inv)
  filter_upwards [hf_pos, hev] with s hfs hlt
  have hsq_gt : M ^ 2 < (f s) ^ 2 := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hfs) (sq_pos_of_pos hM_pos)] at hlt
    linarith
  have hM_lt : M < f s := by
    by_contra hle
    have hle' : f s ≤ M := not_lt.mp hle
    nlinarith
  exact (le_max_left B 1).trans hM_lt.le

private lemma tendsto_sqrt_inv_of_inv_sq_tendsto {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf_pos : ∀ᶠ s in Filter.atTop, 0 < f s)
    (hinv : Filter.Tendsto (fun s ↦ 1 / (f s) ^ 2) Filter.atTop (nhds c)) :
    Filter.Tendsto f Filter.atTop (nhds (Real.sqrt (1 / c))) := by
  have hdiv : Filter.Tendsto (fun s ↦ 1 / (1 / (f s) ^ 2)) Filter.atTop (nhds (1 / c)) :=
    tendsto_const_nhds.div hinv hc.ne'
  have hsqrt :
      Filter.Tendsto (fun s ↦ Real.sqrt (1 / (1 / (f s) ^ 2))) Filter.atTop
        (nhds (Real.sqrt (1 / c))) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp hdiv
  refine hsqrt.congr' ?_
  filter_upwards [hf_pos] with s hfs
  rw [one_div_one_div, Real.sqrt_sq hfs.le]

private lemma limsup_coe_eq_of_tendsto {α : Type*} [Nonempty α] [SemilatticeSup α] {g : α → ℝ}
    {L : ℝ} (hg : Filter.Tendsto g Filter.atTop (nhds L)) :
    Filter.limsup (fun x : α ↦ (g x : EReal)) Filter.atTop = (L : EReal) := by
  apply le_antisymm
  · rw [Filter.limsup_le_iff]
    intro y hy
    induction y using EReal.rec with
    | bot => exact (not_lt_of_ge (EReal.bot_lt_coe L).le hy).elim
    | coe r =>
      exact (hg.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.mp hy))).mono fun _ hx ↦
        EReal.coe_lt_coe_iff.mpr hx
    | top => exact Filter.Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
  · rw [Filter.le_limsup_iff]
    intro y hy
    induction y using EReal.rec with
    | bot => exact Filter.Frequently.of_forall fun _ ↦ EReal.bot_lt_coe _
    | coe r =>
      exact ((hg.eventually (lt_mem_nhds (EReal.coe_lt_coe_iff.mp hy))).frequently).mono
        fun _ hx ↦ EReal.coe_lt_coe_iff.mpr hx
    | top => exact (not_lt_of_ge (EReal.coe_lt_top L).le hy).elim

private lemma limsup_coe_eq_top_of_tendsto_atTop {g : ℕ → ℝ}
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop) :
    Filter.limsup (fun s : ℕ ↦ (g s : EReal)) Filter.atTop = ⊤ := by
  rw [← top_le_iff, Filter.le_limsup_iff]
  intro y hy
  induction y using EReal.rec with
  | bot => exact Filter.Frequently.of_forall fun _ ↦ EReal.bot_lt_coe _
  | coe r =>
    exact ((Filter.tendsto_atTop.mp hg (r + 1)).frequently).mono fun _ hx ↦
      EReal.coe_lt_coe_iff.mpr (by linarith)
  | top => exact (lt_irrefl (⊤ : EReal) hy).elim

/-- Divergence of `sxValue` to `⊤` for mixed-radix complements when `m (2 * s + 1) = 2` eventually
and `3 ≤ m (2 * t)` for infinitely many `t`. -/
theorem sxValue_mixedRadix_eq_top_of_eventually_two_odd_frequently_three_even {m : ℕ → ℕ}
    (hm : ∀ i, 2 ≤ m i) {S₀ : ℕ} (hodd : ∀ s ≥ S₀, m (2 * s + 1) = 2)
    (heven : ∃ᶠ t in Filter.atTop, 3 ≤ m (2 * t)) :
    sxValue (Set.mixedRadixEvenSet m) (Set.mixedRadixOddSet m) = ⊤ := by
  have hmono : ∀ {a b : ℕ}, S₀ ≤ a → a ≤ b → radixOddEvenRatio m b ≤ radixOddEvenRatio m a := by
    intro a b ha hab
    induction b with
    | zero =>
      obtain rfl : a = 0 := Nat.le_zero.mp hab
      exact le_rfl
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
        have hbS : S₀ ≤ b := ha.trans hab'
        have hfac : ((m (2 * b + 1) : ℝ) / (m (2 * b) : ℝ)) ≤ 1 := by
          rw [hodd b hbS]
          have hm2 : (2 : ℝ) ≤ (m (2 * b) : ℝ) := by exact_mod_cast hm (2 * b)
          exact div_le_one_of_le₀ hm2 (by positivity)
        calc
          radixOddEvenRatio m (b + 1)
              = radixOddEvenRatio m b * ((m (2 * b + 1) : ℝ) / (m (2 * b) : ℝ)) :=
                radixOddEvenRatio_succ m b
          _ ≤ radixOddEvenRatio m b * 1 :=
              mul_le_mul_of_nonneg_left hfac (radixOddEvenRatio_pos hm b).le
          _ = radixOddEvenRatio m b := mul_one _
          _ ≤ radixOddEvenRatio m a := ih hab'
  have hdecay : ∀ n : ℕ, ∃ s ≥ S₀,
      radixOddEvenRatio m s ≤ radixOddEvenRatio m S₀ * (2 / 3 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => exact ⟨S₀, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨s, hsS, hs_bd⟩ := ih
      obtain ⟨t, ht_ge, ht3⟩ := (Filter.frequently_atTop.mp heven) s
      have htS : S₀ ≤ t := hsS.trans ht_ge
      have hfac : ((m (2 * t + 1) : ℝ) / (m (2 * t) : ℝ)) ≤ 2 / 3 := by
        rw [hodd t htS]
        have hm3 : (3 : ℝ) ≤ (m (2 * t) : ℝ) := by exact_mod_cast ht3
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm3
      refine ⟨t + 1, by omega, ?_⟩
      calc
        radixOddEvenRatio m (t + 1)
            = radixOddEvenRatio m t * ((m (2 * t + 1) : ℝ) / (m (2 * t) : ℝ)) :=
              radixOddEvenRatio_succ m t
        _ ≤ radixOddEvenRatio m s * (2 / 3 : ℝ) :=
            mul_le_mul (hmono hsS ht_ge) hfac (by positivity) (radixOddEvenRatio_pos hm s).le
        _ ≤ (radixOddEvenRatio m S₀ * (2 / 3 : ℝ) ^ n) * (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right hs_bd (by norm_num)
        _ = radixOddEvenRatio m S₀ * (2 / 3 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  have hR_zero : Filter.Tendsto (radixOddEvenRatio m) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hgeom : Filter.Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hpow0 :
        Filter.Tendsto (fun n : ℕ ↦ radixOddEvenRatio m S₀ * (2 / 3 : ℝ) ^ n) Filter.atTop
          (nhds 0) := by
      simpa using tendsto_const_nhds.mul hgeom
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hpow0.eventually (gt_mem_nhds hε))
    obtain ⟨sN, hsN_ge, hsN_bd⟩ := hdecay N
    refine ⟨sN, fun s hs ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (radixOddEvenRatio_pos hm s)]
    exact ((hmono hsN_ge hs).trans hsN_bd).trans_lt (hN N le_rfl)
  have hinv_zero :
      Filter.Tendsto (fun s ↦ 1 / (evenPeakRatio m s) ^ 2) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR_zero
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with s hs
    rw [inv_evenPeakRatio_sq_eq_frac_mul_ratio hm hs]
    exact mul_le_of_le_one_left (radixOddEvenRatio_pos hm s).le (evenPrefixFrac_le_one hm s)
  have heven_top : Filter.Tendsto (evenPeakRatio m) Filter.atTop Filter.atTop :=
    tendsto_atTop_of_inv_sq_tendsto_zero
      ((Filter.eventually_ge_atTop 1).mono fun s hs ↦ evenPeakRatio_pos hm hs) hinv_zero
  rw [sxValue_mixedRadix hm]
  exact limsup_coe_eq_top_of_tendsto_atTop
    (Filter.tendsto_atTop_mono (fun _ ↦ le_max_left _ _) heven_top)

private lemma tendsto_of_quarter_step {f : ℕ → ℝ} {S₀ : ℕ} {L : ℝ}
    (hstep : ∀ s ≥ S₀, f (s + 1) = (f s + 3 * L) / 4) :
    Filter.Tendsto f Filter.atTop (nhds L) := by
  have hclosed : ∀ k : ℕ, f (S₀ + k) = L + (f S₀ - L) * (1 / 4 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show S₀ + (k + 1) = (S₀ + k) + 1 by omega, hstep (S₀ + k) (by omega), ih, pow_succ]
      ring
  have hpow4 : Filter.Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [← Filter.tendsto_add_atTop_iff_nat S₀]
  have hshift : (fun k : ℕ ↦ f (k + S₀)) = fun k : ℕ ↦ L + (f S₀ - L) * (1 / 4 : ℝ) ^ k := by
    funext k; rw [add_comm, hclosed]
  rw [hshift]
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow4)

/-- Exact evaluation of `sxValue` for mixed-radix complements whose radices satisfy
`m (2 * s) = 2` and `m (2 * s + 1) = 2` for all `s ≥ S₀`. -/
theorem sxValue_mixedRadix_of_eventually_two {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {S₀ : ℕ}
    (htwo : ∀ s ≥ S₀, m (2 * s) = 2 ∧ m (2 * s + 1) = 2) :
    sxValue (Set.mixedRadixEvenSet m) (Set.mixedRadixOddSet m) =
      ((max (Real.sqrt (3 / radixOddEvenRatio m S₀))
          (Real.sqrt (3 * radixOddEvenRatio m S₀ / 2)) : ℝ) : EReal) := by
  let u : ℕ → ℝ :=
    fun s ↦ (Nat.mixedRadixEvenPrefixMax m s : ℝ) / (Nat.mixedRadixProd m (2 * s) : ℝ)
  let v : ℕ → ℝ :=
    fun s ↦ (Nat.mixedRadixOddPrefixMax m s : ℝ) / (Nat.mixedRadixProd m (2 * s) : ℝ)
  set R₀ : ℝ := radixOddEvenRatio m S₀
  have hR₀_pos : 0 < R₀ := radixOddEvenRatio_pos hm S₀
  have hR_const : ∀ k : ℕ, radixOddEvenRatio m (S₀ + k) = R₀ := by
    intro k
    induction k with
    | zero => simp [R₀]
    | succ k ih =>
      obtain ⟨he, ho⟩ := htwo (S₀ + k) (by omega)
      rw [show S₀ + (k + 1) = (S₀ + k) + 1 by omega, radixOddEvenRatio_succ, he, ho]
      norm_num [ih]
  have hP2 : ∀ s ≥ S₀,
      (Nat.mixedRadixProd m (2 * (s + 1)) : ℝ) = (Nat.mixedRadixProd m (2 * s) : ℝ) * 4 := by
    intro s hs
    obtain ⟨he, ho⟩ := htwo s hs
    rw [show 2 * (s + 1) = 2 * s + 1 + 1 by omega, Nat.mixedRadixProd_succ,
      Nat.mixedRadixProd_succ, he, ho]
    push_cast; ring
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds (1 / 3)) :=
    tendsto_of_quarter_step (S₀ := S₀) fun s hs ↦ by
      obtain ⟨he, _⟩ := htwo s hs
      have hP_ne : (Nat.mixedRadixProd m (2 * s) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.mixedRadixProd_pos fun i _ ↦ by have := hm i; omega).ne'
      dsimp only [u]
      rw [mixedRadixEvenPrefixMax_succ, he, hP2 s hs]
      push_cast; field_simp [hP_ne]
  have hv_lim : Filter.Tendsto v Filter.atTop (nhds (2 / 3)) :=
    tendsto_of_quarter_step (S₀ := S₀) fun s hs ↦ by
      obtain ⟨he, ho⟩ := htwo s hs
      have hP_ne : (Nat.mixedRadixProd m (2 * s) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.mixedRadixProd_pos fun i _ ↦ by have := hm i; omega).ne'
      dsimp only [v]
      rw [mixedRadixOddPrefixMax_succ, Nat.mixedRadixProd_succ, he, ho, hP2 s hs]
      push_cast; field_simp [hP_ne]
  have hR_lim : Filter.Tendsto (radixOddEvenRatio m) Filter.atTop (nhds R₀) := by
    rw [← Filter.tendsto_add_atTop_iff_nat S₀]
    have hshift : (fun k : ℕ ↦ radixOddEvenRatio m (k + S₀)) = fun _ ↦ R₀ := by
      funext k; rw [add_comm, hR_const]
    rw [hshift]
    exact tendsto_const_nhds
  have heven_inv :
      Filter.Tendsto (fun s ↦ 1 / (evenPeakRatio m s) ^ 2) Filter.atTop (nhds ((1 / 3) * R₀)) := by
    refine (hu_lim.mul hR_lim).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with s hs
    exact (inv_evenPeakRatio_sq_eq_frac_mul_ratio hm hs).symm
  have hodd_inv :
      Filter.Tendsto (fun s ↦ 1 / (oddPeakRatio m s) ^ 2) Filter.atTop (nhds ((2 / 3) / R₀)) := by
    refine (hv_lim.div hR_lim hR₀_pos.ne').congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with s hs
    exact (inv_oddPeakRatio_sq_eq_frac_div_ratio hm hs).symm
  have heven_lim :
      Filter.Tendsto (evenPeakRatio m) Filter.atTop (nhds (Real.sqrt (3 / R₀))) := by
    have h := tendsto_sqrt_inv_of_inv_sq_tendsto (by positivity)
      ((Filter.eventually_ge_atTop 1).mono fun s hs ↦ evenPeakRatio_pos hm hs) heven_inv
    rwa [show 1 / ((1 / 3) * R₀) = 3 / R₀ by field_simp [hR₀_pos.ne']] at h
  have hodd_lim :
      Filter.Tendsto (oddPeakRatio m) Filter.atTop (nhds (Real.sqrt (3 * R₀ / 2))) := by
    have h := tendsto_sqrt_inv_of_inv_sq_tendsto (by positivity)
      ((Filter.eventually_ge_atTop 1).mono fun s hs ↦ oddPeakRatio_pos hm hs) hodd_inv
    rwa [show 1 / ((2 / 3) / R₀) = 3 * R₀ / 2 by field_simp [hR₀_pos.ne']] at h
  rw [sxValue_mixedRadix hm]
  exact limsup_coe_eq_of_tendsto (heven_lim.max hodd_lim)

/-- Universal mixed-radix lower bound: for every sequence `m : ℕ → ℕ` with `∀ i, 2 ≤ m i`,
`4.5 ^ (1 / 4) ≤ sxValue (Set.mixedRadixEvenSet m) (Set.mixedRadixOddSet m)`. -/
theorem fourthRoot_four_point_five_le_sxValue_mixedRadix {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) :
    (((4.5 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : EReal) ≤
      sxValue (Set.mixedRadixEvenSet m) (Set.mixedRadixOddSet m) := by
  by_cases hfreq_odd : ∃ᶠ s in Filter.atTop, 3 ≤ m (2 * s + 1)
  · rw [sxValue_mixedRadix_succ hm]
    refine Filter.le_limsup_of_frequently_le (hfreq_odd.mono fun s hs ↦ ?_)
    exact EReal.coe_le_coe (fourthRoot_four_point_five_le_max_peakRatio_of_three_le hm hs)
  · have hev_odd : ∀ᶠ s in Filter.atTop, m (2 * s + 1) = 2 := by
      rw [Filter.not_frequently] at hfreq_odd
      refine hfreq_odd.mono fun s hs ↦ ?_
      have := hm (2 * s + 1)
      omega
    obtain ⟨S₁, hS₁⟩ := Filter.eventually_atTop.mp hev_odd
    by_cases hfreq_even : ∃ᶠ t in Filter.atTop, 3 ≤ m (2 * t)
    · rw [sxValue_mixedRadix_eq_top_of_eventually_two_odd_frequently_three_even hm hS₁ hfreq_even]
      exact le_top
    · have hev_even : ∀ᶠ t in Filter.atTop, m (2 * t) = 2 := by
        rw [Filter.not_frequently] at hfreq_even
        refine hfreq_even.mono fun t ht ↦ ?_
        have := hm (2 * t)
        omega
      obtain ⟨S₂, hS₂⟩ := Filter.eventually_atTop.mp hev_even
      let S₀ := max S₁ S₂
      have htwo : ∀ s ≥ S₀, m (2 * s) = 2 ∧ m (2 * s + 1) = 2 := fun s hs ↦
        ⟨hS₂ s ((le_max_right S₁ S₂).trans hs), hS₁ s ((le_max_left S₁ S₂).trans hs)⟩
      rw [sxValue_mixedRadix_of_eventually_two hm htwo]
      refine EReal.coe_le_coe ?_
      set R₀ := radixOddEvenRatio m S₀
      have hR₀_pos : 0 < R₀ := radixOddEvenRatio_pos hm S₀
      have hab_sq : (4.5 : ℝ) ≤ (Real.sqrt (3 / R₀) * Real.sqrt (3 * R₀ / 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hR₀_pos.ne']
        norm_num
      exact fourthRoot_four_point_five_le_max_of_mul_sq
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hab_sq

end MixedRadixLowerBound

/-! ### 2. Explicit approximating family achieving the infimum `4.5 ^ (1 / 4)` -/

section ApproximatingFamily

/-- Sequence of mixed-radix bases `m^(k)` with `m^(k) 0 = k + 2`,
`m^(k) 1 = ⌊√2 * (k + 2)⌋₊`, and `m^(k) n = 2` for `n ≥ 2`, whose associated perfect additive
complements have `SX` converging to `4.5 ^ (1 / 4)`. -/
noncomputable def approxOptimalRadix (k : ℕ) : ℕ → ℕ
  | 0 => k + 2
  | 1 => ⌊Real.sqrt 2 * ((k + 2 : ℕ) : ℝ)⌋₊
  | _ + 2 => 2

/-- Definitional unfolding of `approxOptimalRadix`. -/
theorem approxOptimalRadix_def (k n : ℕ) :
    approxOptimalRadix k n =
      match n with
      | 0 => k + 2
      | 1 => ⌊Real.sqrt 2 * ((k + 2 : ℕ) : ℝ)⌋₊
      | _ + 2 => 2 := rfl

private lemma two_le_approxOptimalRadix (k i : ℕ) : 2 ≤ approxOptimalRadix k i := by
  match i with
  | 0 => dsimp [approxOptimalRadix]; omega
  | 1 =>
    dsimp [approxOptimalRadix]
    apply Nat.le_floor
    rw [Nat.cast_ofNat]
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hs2_gt : 1.4 ≤ Real.sqrt 2 := by nlinarith
    have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    nlinarith
  | _ + 2 => exact le_rfl

/-- Real value of `SX(A^(k), B^(k))` for the `k`-th approximating mixed-radix complement pair. -/
noncomputable def approxOptimalSX (k : ℕ) : ℝ :=
  max
    (Real.sqrt (3 / ((approxOptimalRadix k 1 : ℝ) / (approxOptimalRadix k 0 : ℝ))))
    (Real.sqrt (3 * ((approxOptimalRadix k 1 : ℝ) / (approxOptimalRadix k 0 : ℝ)) / 2))

/-- Definitional unfolding of `approxOptimalSX`. -/
theorem approxOptimalSX_def (k : ℕ) :
    approxOptimalSX k =
      max
        (Real.sqrt (3 / ((approxOptimalRadix k 1 : ℝ) / (approxOptimalRadix k 0 : ℝ))))
        (Real.sqrt (3 * ((approxOptimalRadix k 1 : ℝ) / (approxOptimalRadix k 0 : ℝ)) / 2)) :=
  rfl

/-- Exact evaluation of `sxValue` on the `k`-th approximating mixed-radix pair. -/
theorem sxValue_approxOptimalRadix (k : ℕ) :
    sxValue (Set.mixedRadixEvenSet (approxOptimalRadix k))
        (Set.mixedRadixOddSet (approxOptimalRadix k)) =
      ((approxOptimalSX k : ℝ) : EReal) := by
  have htwo : ∀ s ≥ 1, approxOptimalRadix k (2 * s) = 2 ∧ approxOptimalRadix k (2 * s + 1) = 2 := by
    intro s hs
    refine ⟨?_, ?_⟩
    · rw [show 2 * s = (2 * s - 2) + 2 by omega]; rfl
    · rw [show 2 * s + 1 = (2 * s - 1) + 2 by omega]; rfl
  rw [sxValue_mixedRadix_of_eventually_two (two_le_approxOptimalRadix k) htwo]
  have hR1 :
      radixOddEvenRatio (approxOptimalRadix k) 1 =
        (approxOptimalRadix k 1 : ℝ) / (approxOptimalRadix k 0 : ℝ) := by
    simp [radixOddEvenRatio_def]
  rw [hR1, ← approxOptimalSX_def]

/-- Convergence `approxOptimalSX k → 4.5 ^ (1 / 4)` as `k → ∞`. -/
theorem tendsto_approxOptimalSX :
    Filter.Tendsto approxOptimalSX Filter.atTop (nhds ((4.5 : ℝ) ^ (1 / 4 : ℝ))) := by
  let r : ℕ → ℝ := fun k ↦ (approxOptimalRadix k 1 : ℝ) / (approxOptimalRadix k 0 : ℝ)
  have hr_lim : Filter.Tendsto r Filter.atTop (nhds (Real.sqrt 2)) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0) := by
      have hcast : Filter.Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2)
      exact tendsto_inv_atTop_zero.comp hcast
    have hlow_lim :
        Filter.Tendsto (fun k : ℕ ↦ Real.sqrt 2 - (((k + 2 : ℕ) : ℝ))⁻¹) Filter.atTop
          (nhds (Real.sqrt 2)) := by
      simpa using tendsto_const_nhds.sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds
      (fun k ↦ ?_) (fun k ↦ ?_)
    · have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hlt := (Nat.lt_floor_add_one (Real.sqrt 2 * ((k + 2 : ℕ) : ℝ))).le
      dsimp only [r, approxOptimalRadix]
      calc
        Real.sqrt 2 - (((k + 2 : ℕ) : ℝ))⁻¹
            = (Real.sqrt 2 * ((k + 2 : ℕ) : ℝ) - 1) / ((k + 2 : ℕ) : ℝ) := by
                field_simp [hk_pos.ne']
        _ ≤ (⌊Real.sqrt 2 * ((k + 2 : ℕ) : ℝ)⌋₊ : ℝ) / ((k + 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hk_pos.le
    · have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hle := Nat.floor_le (by positivity : 0 ≤ Real.sqrt 2 * ((k + 2 : ℕ) : ℝ))
      dsimp only [r, approxOptimalRadix]
      exact (div_le_iff₀ hk_pos).mpr hle
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1_eq : Real.sqrt (3 / Real.sqrt 2) = (4.5 : ℝ) ^ (1 / 4 : ℝ) := by
    have harg : 3 / Real.sqrt 2 = Real.sqrt 4.5 := by
      have hsq : (3 / Real.sqrt 2) ^ 2 = 4.5 := by
        rw [div_pow, hs2_sq]; norm_num
      rw [← hsq, Real.sqrt_sq (by positivity)]
    rw [harg, sqrt_sqrt_eq_fourthRoot (by norm_num)]
  have h2_eq : Real.sqrt (3 * Real.sqrt 2 / 2) = (4.5 : ℝ) ^ (1 / 4 : ℝ) := by
    have harg : 3 * Real.sqrt 2 / 2 = Real.sqrt 4.5 := by
      have hsq : (3 * Real.sqrt 2 / 2) ^ 2 = 4.5 := by
        rw [div_pow, mul_pow, hs2_sq]; norm_num
      rw [← hsq, Real.sqrt_sq (by positivity)]
    rw [harg, sqrt_sqrt_eq_fourthRoot (by norm_num)]
  have hleft :
      Filter.Tendsto (fun k ↦ Real.sqrt (3 / r k)) Filter.atTop
        (nhds ((4.5 : ℝ) ^ (1 / 4 : ℝ))) := by
    rw [← h1_eq]
    exact (Real.continuous_sqrt.continuousAt.tendsto).comp
      (tendsto_const_nhds.div hr_lim hs2_pos.ne')
  have hright :
      Filter.Tendsto (fun k ↦ Real.sqrt (3 * r k / 2)) Filter.atTop
        (nhds ((4.5 : ℝ) ^ (1 / 4 : ℝ))) := by
    rw [← h2_eq]
    exact (Real.continuous_sqrt.continuousAt.tendsto).comp
      ((tendsto_const_nhds.mul hr_lim).div_const 2)
  have hmax := hleft.max hright
  rw [max_self] at hmax
  exact hmax

/-- Convergence in `EReal` of `sxValue` along the approximating mixed-radix family to
`4.5 ^ (1 / 4)`. -/
theorem tendsto_sxValue_approxOptimalRadix :
    Filter.Tendsto
      (fun k ↦
        sxValue (Set.mixedRadixEvenSet (approxOptimalRadix k))
          (Set.mixedRadixOddSet (approxOptimalRadix k)))
      Filter.atTop (nhds (((4.5 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : EReal)) := by
  have hcoe :
      Filter.Tendsto (fun k ↦ ((approxOptimalSX k : ℝ) : EReal)) Filter.atTop
        (nhds (((4.5 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.continuousAt.tendsto).comp tendsto_approxOptimalSX
  exact hcoe.congr fun k ↦ (sxValue_approxOptimalRadix k).symm

end ApproximatingFamily

/-! ### 3. Exact infimum of `SX(A, B)` over perfect additive complements -/

section InfimumTheorem

/-- Explicit numerical bounds `1.456475 < 4.5 ^ (1 / 4) < 1.456476`. -/
theorem fourthRoot_four_point_five_bounds :
    1.456475 < (4.5 : ℝ) ^ (1 / 4 : ℝ) ∧ (4.5 : ℝ) ^ (1 / 4 : ℝ) < 1.456476 := by
  have hpow : ((4.5 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 4.5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hnn : 0 ≤ (4.5 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
  constructor
  · by_contra hle
    have h1 : (4.5 : ℝ) ^ (1 / 4 : ℝ) ≤ 1.456475 := not_lt.mp hle
    have h4 : ((4.5 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ (1.456475 : ℝ) ^ 4 := pow_le_pow_left₀ hnn h1 4
    rw [hpow] at h4
    norm_num at h4
  · by_contra hge
    have h1 : (1.456476 : ℝ) ≤ (4.5 : ℝ) ^ (1 / 4 : ℝ) := not_lt.mp hge
    have h4 : (1.456476 : ℝ) ^ 4 ≤ ((4.5 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) h1 4
    rw [hpow] at h4
    norm_num at h4

/-- Universal lower bound on `sxValue` for all perfect additive complements:
every perfect additive complement pair `(A, B)` satisfies `4.5 ^ (1 / 4) ≤ sxValue A B`. -/
theorem fourthRoot_four_point_five_le_sxValue {A B : Set ℕ}
    (hAB : A.IsPerfectAdditiveComplement B) :
    (((4.5 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : EReal) ≤ sxValue A B := by
  by_cases hfin : A.Finite ∨ B.Finite
  · rw [sxValue_eq_top_of_tendsto_atTop (hAB.tendsto_max_div_sqrt_of_finite hfin)]
    exact le_top
  · rw [not_or] at hfin
    obtain ⟨m, hm, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hAB.eq_mixedRadix_of_infinite hfin.1 hfin.2
    · exact fourthRoot_four_point_five_le_sxValue_mixedRadix hm
    · rw [sxValue_comm]
      exact fourthRoot_four_point_five_le_sxValue_mixedRadix hm

/-- Guarded real `Filter.limsup` lower bound for perfect additive complements when
`max(A(x), B(x)) / √x` is eventually bounded above. -/
theorem fourthRoot_four_point_five_le_limsup_real {A B : Set ℕ}
    (hAB : A.IsPerfectAdditiveComplement B)
    (hb : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun x : ℝ ↦ (max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x)) :
    (4.5 : ℝ) ^ (1 / 4 : ℝ) ≤
      Filter.limsup
        (fun x : ℝ ↦ (max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x)
        Filter.atTop := by
  have h := fourthRoot_four_point_five_le_sxValue hAB
  rw [sxValue_eq_coe_limsup_of_isBoundedUnder hb] at h
  exact EReal.coe_le_coe_iff.mp h

private lemma ereal_le_coe_of_forall_pos_le_add {x : EReal} {c : ℝ}
    (h : ∀ ε > 0, x ≤ ((c + ε : ℝ) : EReal)) :
    x ≤ (c : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | coe r =>
    exact EReal.coe_le_coe_iff.mpr
      (le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε))
  | top => exact (not_top_lt (lt_of_le_of_lt (h 1 zero_lt_one) (EReal.coe_lt_top _))).elim

/-- Exact `EReal` infimum of `sxValue A B` over all infinite perfect additive complements `(A, B)`,
equal to `4.5 ^ (1 / 4)`. -/
theorem sInf_sxValue_infinite_perfectAdditiveComplement :
    sInf {v : EReal |
        ∃ A B : Set ℕ, A.IsPerfectAdditiveComplement B ∧ A.Infinite ∧ B.Infinite ∧
          v = sxValue A B} =
      (((4.5 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : EReal) := by
  apply le_antisymm
  · refine ereal_le_coe_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev := tendsto_approxOptimalSX.eventually
      (gt_mem_nhds (by linarith : (4.5 : ℝ) ^ (1 / 4 : ℝ) < (4.5 : ℝ) ^ (1 / 4 : ℝ) + ε))
    obtain ⟨k, hk⟩ := hev.exists
    have hmem :
        ((approxOptimalSX k : ℝ) : EReal) ∈
          {v : EReal |
            ∃ A B : Set ℕ, A.IsPerfectAdditiveComplement B ∧ A.Infinite ∧ B.Infinite ∧
              v = sxValue A B} :=
      ⟨Set.mixedRadixEvenSet (approxOptimalRadix k),
        Set.mixedRadixOddSet (approxOptimalRadix k),
        Set.isPerfectAdditiveComplement_mixedRadixEvenSet_oddSet (two_le_approxOptimalRadix k),
        Set.mixedRadixEvenSet_infinite (two_le_approxOptimalRadix k),
        Set.mixedRadixOddSet_infinite (two_le_approxOptimalRadix k),
        (sxValue_approxOptimalRadix k).symm⟩
    exact (sInf_le hmem).trans (EReal.coe_le_coe hk.le)
  · refine le_sInf ?_
    rintro v ⟨A, B, hAB, _, _, rfl⟩
    exact fourthRoot_four_point_five_le_sxValue hAB

/-- Exact `EReal` infimum of `sxValue A B` over all perfect additive complements `(A, B)`,
equal to `4.5 ^ (1 / 4)`. -/
theorem sInf_sxValue_perfectAdditiveComplement :
    sInf {v : EReal | ∃ A B : Set ℕ, A.IsPerfectAdditiveComplement B ∧ v = sxValue A B} =
      (((4.5 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : EReal) := by
  apply le_antisymm
  · rw [← sInf_sxValue_infinite_perfectAdditiveComplement]
    refine sInf_le_sInf ?_
    rintro v ⟨A, B, hAB, _, _, rfl⟩
    exact ⟨A, B, hAB, rfl⟩
  · refine le_sInf ?_
    rintro v ⟨A, B, hAB, rfl⟩
    exact fourthRoot_four_point_five_le_sxValue hAB

/-- Nonemptiness of the set of finite real values attained by `sxValue A B` on perfect additive
complements. -/
theorem nonempty_real_sxValue_perfectAdditiveComplement :
    {r : ℝ |
      ∃ A B : Set ℕ, A.IsPerfectAdditiveComplement B ∧ sxValue A B = (r : EReal)}.Nonempty :=
  ⟨approxOptimalSX 0,
    Set.mixedRadixEvenSet (approxOptimalRadix 0),
    Set.mixedRadixOddSet (approxOptimalRadix 0),
    Set.isPerfectAdditiveComplement_mixedRadixEvenSet_oddSet (two_le_approxOptimalRadix 0),
    sxValue_approxOptimalRadix 0⟩

/-- Lower-boundedness of the set of finite real values attained by `sxValue A B` on perfect
additive complements. -/
theorem bddBelow_real_sxValue_perfectAdditiveComplement :
    BddBelow
      {r : ℝ | ∃ A B : Set ℕ, A.IsPerfectAdditiveComplement B ∧ sxValue A B = (r : EReal)} := by
  refine ⟨(4.5 : ℝ) ^ (1 / 4 : ℝ), ?_⟩
  rintro r ⟨A, B, hAB, hr⟩
  have h := fourthRoot_four_point_five_le_sxValue hAB
  rw [hr] at h
  exact EReal.coe_le_coe_iff.mp h

/-- Exact real `sInf` of finite `SX(A, B)` values over perfect additive complements, equal to
`4.5 ^ (1 / 4)`. -/
theorem sInf_sxValue_perfectAdditiveComplement_real :
    sInf {r : ℝ | ∃ A B : Set ℕ, A.IsPerfectAdditiveComplement B ∧ sxValue A B = (r : EReal)} =
      (4.5 : ℝ) ^ (1 / 4 : ℝ) := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev := tendsto_approxOptimalSX.eventually
      (gt_mem_nhds (by linarith : (4.5 : ℝ) ^ (1 / 4 : ℝ) < (4.5 : ℝ) ^ (1 / 4 : ℝ) + ε))
    obtain ⟨k, hk⟩ := hev.exists
    have hmem :
        approxOptimalSX k ∈
          {r : ℝ | ∃ A B : Set ℕ, A.IsPerfectAdditiveComplement B ∧ sxValue A B = (r : EReal)} :=
      ⟨Set.mixedRadixEvenSet (approxOptimalRadix k),
        Set.mixedRadixOddSet (approxOptimalRadix k),
        Set.isPerfectAdditiveComplement_mixedRadixEvenSet_oddSet (two_le_approxOptimalRadix k),
        sxValue_approxOptimalRadix k⟩
    exact (csInf_le bddBelow_real_sxValue_perfectAdditiveComplement hmem).trans hk.le
  · refine le_csInf nonempty_real_sxValue_perfectAdditiveComplement ?_
    rintro r ⟨A, B, hAB, hr⟩
    have h := fourthRoot_four_point_five_le_sxValue hAB
    rw [hr] at h
    exact EReal.coe_le_coe_iff.mp h

end InfimumTheorem

/-! ### 4. Unbounded supremum of `SX(A, B)` via alternating radices `2, 3, 2, 3, ...` -/

section SupremumRemark

/-- Alternating mixed-radix sequence `2, 3, 2, 3, ...` (`m (2 * i) = 2` and `m (2 * i + 1) = 3`,
matching 1-indexed `m_{2i-1} = 2` and `m_{2i} = 3`). -/
def alternatingTwoThreeRadix (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 else 3

/-- Definitional unfolding of `alternatingTwoThreeRadix`. -/
theorem alternatingTwoThreeRadix_def (n : ℕ) :
    alternatingTwoThreeRadix n = if n % 2 = 0 then 2 else 3 := rfl

@[simp]
theorem alternatingTwoThreeRadix_two_mul (i : ℕ) :
    alternatingTwoThreeRadix (2 * i) = 2 := by
  simp [alternatingTwoThreeRadix_def]

@[simp]
theorem alternatingTwoThreeRadix_two_mul_add_one (i : ℕ) :
    alternatingTwoThreeRadix (2 * i + 1) = 3 := by
  rw [alternatingTwoThreeRadix_def]
  simp [Nat.add_mod]

private lemma two_le_alternatingTwoThreeRadix (n : ℕ) : 2 ≤ alternatingTwoThreeRadix n := by
  rw [alternatingTwoThreeRadix_def]
  split_ifs <;> omega

/-- The Cantor sets associated with `alternatingTwoThreeRadix` form an infinite perfect additive
complement. -/
theorem isPerfectAdditiveComplement_alternatingTwoThreeRadix :
    (Set.mixedRadixEvenSet alternatingTwoThreeRadix).IsPerfectAdditiveComplement
        (Set.mixedRadixOddSet alternatingTwoThreeRadix) ∧
      (Set.mixedRadixEvenSet alternatingTwoThreeRadix).Infinite ∧
      (Set.mixedRadixOddSet alternatingTwoThreeRadix).Infinite :=
  ⟨Set.isPerfectAdditiveComplement_mixedRadixEvenSet_oddSet two_le_alternatingTwoThreeRadix,
    Set.mixedRadixEvenSet_infinite two_le_alternatingTwoThreeRadix,
    Set.mixedRadixOddSet_infinite two_le_alternatingTwoThreeRadix⟩

/-- Divergence `oddPeakRatio alternatingTwoThreeRadix s → +∞` as `s → ∞`. -/
theorem tendsto_oddPeakRatio_alternatingTwoThreeRadix_atTop :
    Filter.Tendsto (oddPeakRatio alternatingTwoThreeRadix) Filter.atTop Filter.atTop := by
  have hR : ∀ s : ℕ, radixOddEvenRatio alternatingTwoThreeRadix s = (3 / 2 : ℝ) ^ s := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [radixOddEvenRatio_succ, ih, alternatingTwoThreeRadix_two_mul,
        alternatingTwoThreeRadix_two_mul_add_one, pow_succ]
      norm_num
  have hinv_zero :
      Filter.Tendsto (fun s ↦ 1 / (oddPeakRatio alternatingTwoThreeRadix s) ^ 2)
        Filter.atTop (nhds 0) := by
    have hgeom : Filter.Tendsto (fun s : ℕ ↦ (2 / 3 : ℝ) ^ s) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with s hs
    rw [inv_oddPeakRatio_sq_eq_frac_div_ratio two_le_alternatingTwoThreeRadix hs, hR s]
    have hfrac := oddPrefixFrac_le_one two_le_alternatingTwoThreeRadix s
    calc
      ((Nat.mixedRadixOddPrefixMax alternatingTwoThreeRadix s : ℝ) /
            (Nat.mixedRadixProd alternatingTwoThreeRadix (2 * s) : ℝ)) / (3 / 2 : ℝ) ^ s
          ≤ 1 / (3 / 2 : ℝ) ^ s := div_le_div_of_nonneg_right hfrac (by positivity)
      _ = (2 / 3 : ℝ) ^ s := by rw [one_div, ← inv_pow]; norm_num
  exact tendsto_atTop_of_inv_sq_tendsto_zero
    ((Filter.eventually_ge_atTop 1).mono fun s hs ↦
      oddPeakRatio_pos two_le_alternatingTwoThreeRadix hs)
    hinv_zero

/-- Exact divergence `sxValue = ⊤` for the alternating `2, 3, 2, 3, ...` mixed-radix perfect
additive complement. -/
theorem sxValue_alternatingTwoThreeRadix_eq_top :
    sxValue (Set.mixedRadixEvenSet alternatingTwoThreeRadix)
        (Set.mixedRadixOddSet alternatingTwoThreeRadix) = ⊤ := by
  rw [sxValue_mixedRadix two_le_alternatingTwoThreeRadix]
  exact limsup_coe_eq_top_of_tendsto_atTop
    (Filter.tendsto_atTop_mono (fun _ ↦ le_max_right _ _)
      tendsto_oddPeakRatio_alternatingTwoThreeRadix_atTop)

/-- The supremum of `sxValue A B` over all infinite perfect additive complements is `⊤`. -/
theorem sSup_sxValue_infinite_perfectAdditiveComplement :
    sSup {v : EReal |
        ∃ A B : Set ℕ, A.IsPerfectAdditiveComplement B ∧ A.Infinite ∧ B.Infinite ∧
          v = sxValue A B} = ⊤ := by
  rw [eq_top_iff]
  have hperf := isPerfectAdditiveComplement_alternatingTwoThreeRadix
  exact le_sSup
    ⟨Set.mixedRadixEvenSet alternatingTwoThreeRadix,
      Set.mixedRadixOddSet alternatingTwoThreeRadix,
      hperf.1, hperf.2.1, hperf.2.2, sxValue_alternatingTwoThreeRadix_eq_top.symm⟩

/-- The supremum of `sxValue A B` over all perfect additive complements is `⊤`. -/
theorem sSup_sxValue_perfectAdditiveComplement :
    sSup {v : EReal | ∃ A B : Set ℕ, A.IsPerfectAdditiveComplement B ∧ v = sxValue A B} = ⊤ := by
  rw [eq_top_iff, ← sSup_sxValue_infinite_perfectAdditiveComplement]
  refine sSup_le_sSup ?_
  rintro v ⟨A, B, hAB, _, _, rfl⟩
  exact ⟨A, B, hAB, rfl⟩

end SupremumRemark

/-! ### 5. Explicit subcritical additive complement witness in `(0, constC0)` -/

section SubcriticalWitness

private lemma natCount_pair_zero_one {N : ℕ} (hN : 1 ≤ N) :
    ({0, 1} : Set ℕ).natCount N = 2 := by
  have hinter : ({0, 1} : Set ℕ) ∩ Set.Iic N = {0, 1} := by
    ext k
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Iic]
    omega
  rw [Set.natCount_def, hinter]
  exact Set.ncard_pair (by decide)

private lemma natCount_even_or_mod100_eq_one {N : ℕ} (hN : 1 ≤ N) :
    ({n : ℕ | n % 2 = 0 ∨ n % 100 = 1} : Set ℕ).natCount N =
      (N / 2 + 1) + ((N - 1) / 100 + 1) := by
  let S₁ : Set ℕ := {n : ℕ | n % 2 = 0} ∩ Set.Iic N
  let S₂ : Set ℕ := {n : ℕ | n % 100 = 1} ∩ Set.Iic N
  have hunion :
      ({n : ℕ | n % 2 = 0 ∨ n % 100 = 1} : Set ℕ) ∩ Set.Iic N = S₁ ∪ S₂ := by
    ext n
    simp only [S₁, S₂, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Iic]
    tauto
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun n hn1 hn2 ↦ by
    have h1 : n % 2 = 0 := hn1.1
    have h2 : n % 100 = 1 := hn2.1
    omega
  have hfin₁ : S₁.Finite := (Set.finite_Iic N).subset Set.inter_subset_right
  have hfin₂ : S₂.Finite := (Set.finite_Iic N).subset Set.inter_subset_right
  have hcard₁ : S₁.ncard = N / 2 + 1 := by
    have himg : ((Finset.range (N / 2 + 1)).image (fun k ↦ 2 * k) : Set ℕ) = S₁ := by
      ext n
      simp only [S₁, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range,
        Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iic]
      refine ⟨fun ⟨k, hk, hkn⟩ ↦ ⟨by omega, by omega⟩,
        fun ⟨heven, hle⟩ ↦ ⟨n / 2, by omega, by omega⟩⟩
    rw [← himg, Set.ncard_coe_finset,
      Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
  have hcard₂ : S₂.ncard = (N - 1) / 100 + 1 := by
    have himg :
        ((Finset.range ((N - 1) / 100 + 1)).image (fun k ↦ 100 * k + 1) : Set ℕ) = S₂ := by
      ext n
      simp only [S₂, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range,
        Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iic]
      refine ⟨fun ⟨k, hk, hkn⟩ ↦ ⟨by omega, by omega⟩,
        fun ⟨hmod, hle⟩ ↦ ⟨(n - 1) / 100, by omega, by omega⟩⟩
    rw [← himg, Set.ncard_coe_finset,
      Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
  rw [Set.natCount_def, hunion, Set.ncard_union_eq hdisj hfin₁ hfin₂, hcard₁, hcard₂]

/-- Concrete subcritical additive complement witness `A = {0, 1}` and
`B = {n : ℕ | n % 2 = 0 ∨ n % 100 = 1}` satisfying `0 < 1 / 50 < constC0` and
`A(x) * B(x) / x → 1 + 1 / 50` as `x → ∞`. -/
theorem isAdditiveComplement_witness_delta_one_fiftieth :
    let A : Set ℕ := {0, 1}
    let B : Set ℕ := {n : ℕ | n % 2 = 0 ∨ n % 100 = 1}
    A.IsAdditiveComplement B ∧
      (0 : ℝ) < 1 / 50 ∧ (1 / 50 : ℝ) < constC0 ∧
      Filter.Tendsto (fun x : ℝ ↦ ((A.realCount x * B.realCount x : ℝ) / x))
        Filter.atTop (nhds (1 + 1 / 50)) ∧
      Filter.limsup (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
        Filter.atTop = ((1 + 1 / 50 : ℝ) : EReal) := by
  intro A B
  have hAB : A.IsAdditiveComplement B := by
    rw [Set.isAdditiveComplement_iff]
    refine ⟨0, fun n _ ↦ ?_⟩
    by_cases hpar : n % 2 = 0
    · exact ⟨0, Or.inl rfl, n, Or.inl hpar, zero_add n⟩
    · exact ⟨1, Or.inr rfl, n - 1, Or.inl (by omega), by omega⟩
  have hpos : (0 : ℝ) < 1 / 50 := by norm_num
  have hlt_C0 : (1 / 50 : ℝ) < constC0 := by linarith [constC0_bounds.1]
  have hinv0 : Filter.Tendsto (fun x : ℝ ↦ x⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero
  have hlow :
      Filter.Tendsto (fun x : ℝ ↦ (1 + 1 / 50 : ℝ) - (102 / 100 : ℝ) * x⁻¹) Filter.atTop
        (nhds (1 + 1 / 50)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv0)
  have hhigh :
      Filter.Tendsto (fun x : ℝ ↦ (1 + 1 / 50 : ℝ) + (4 : ℝ) * x⁻¹) Filter.atTop
        (nhds (1 + 1 / 50)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv0)
  have hbounds :
      ∀ᶠ x : ℝ in Filter.atTop,
        (1 + 1 / 50 : ℝ) - (102 / 100 : ℝ) * x⁻¹ ≤ (A.realCount x * B.realCount x : ℝ) / x ∧
          (A.realCount x * B.realCount x : ℝ) / x ≤ (1 + 1 / 50 : ℝ) + (4 : ℝ) * x⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx1
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    set N : ℕ := ⌊x⌋₊
    have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx1)
    have hN_le : (N : ℝ) ≤ x := Nat.floor_le hx0.le
    have hx_lt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have hA_rc : A.realCount x = 2 := by
      rw [Set.realCount_eq_natCount_floor A hx0.le]
      exact natCount_pair_zero_one hN1
    have hB_rc : B.realCount x = (N / 2 + 1) + ((N - 1) / 100 + 1) := by
      rw [Set.realCount_eq_natCount_floor B hx0.le]
      exact natCount_even_or_mod100_eq_one hN1
    have hnat :
        51 * N ≤ 100 * ((N / 2 + 1) + ((N - 1) / 100 + 1)) ∧
          100 * ((N / 2 + 1) + ((N - 1) / 100 + 1)) ≤ 51 * N + 200 := ⟨by omega, by omega⟩
    have hreal_lo : 51 * (N : ℝ) ≤ 100 * (B.realCount x : ℝ) := by
      rw [hB_rc]; exact_mod_cast hnat.1
    have hreal_hi : 100 * (B.realCount x : ℝ) ≤ 51 * (N : ℝ) + 200 := by
      rw [hB_rc]; exact_mod_cast hnat.2
    have hnum_lo : (102 * x - 102) / 100 ≤ (A.realCount x * B.realCount x : ℝ) := by
      rw [hA_rc]; push_cast; linarith
    have hnum_hi : (A.realCount x * B.realCount x : ℝ) ≤ (102 * x + 400) / 100 := by
      rw [hA_rc]; push_cast; linarith
    refine ⟨?_, ?_⟩
    · calc
        (1 + 1 / 50 : ℝ) - (102 / 100 : ℝ) * x⁻¹
            = ((102 * x - 102) / 100) / x := by field_simp [hx0.ne']; ring
        _ ≤ (A.realCount x * B.realCount x : ℝ) / x :=
            div_le_div_of_nonneg_right hnum_lo hx0.le
    · calc
        (A.realCount x * B.realCount x : ℝ) / x
            ≤ ((102 * x + 400) / 100) / x := div_le_div_of_nonneg_right hnum_hi hx0.le
        _ = (1 + 1 / 50 : ℝ) + (4 : ℝ) * x⁻¹ := by field_simp [hx0.ne']; ring
  have htend :
      Filter.Tendsto (fun x : ℝ ↦ ((A.realCount x * B.realCount x : ℝ) / x))
        Filter.atTop (nhds (1 + 1 / 50)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
      (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)
  exact ⟨hAB, hpos, hlt_C0, htend, limsup_coe_eq_of_tendsto htend⟩

end SubcriticalWitness

end Papers.arxiv_2210_09680
