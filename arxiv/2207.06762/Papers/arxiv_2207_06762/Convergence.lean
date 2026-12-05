module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Uysal, Ilker Inam, Engin Ozkan, "A
   Short Note on the Pell-Lucas-Eisenstein Series", arXiv:2207.06762,
   https://arxiv.org/abs/2207.06762, DOI: https://doi.org/10.1142/S1793557122502199. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06762.PellLucas
public import Papers.arxiv_2207_06762.Series
import Mathlib.NumberTheory.Real.Irrational

/-!
# Sharp Convergence Characterization of the Pell–Lucas–Eisenstein Series

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
the Binet denominator decompositions and sharp global convergence criterion on $\mathbb{C}$ for
the Pell–Lucas–Eisenstein series studied in Mine Uysal, Ilker Inam, and Engin Özkan,
*A Short Note on the Pell-Lucas-Eisenstein Series* (`arXiv:2207.06762v1`,
`main.tex`), built on the canonical two-sided integer Pell–Lucas
sequence `Int.pellLucas`:

1. **Binet decompositions of $Q_j z + Q_{j - 1}$**: algebraic identities expressing the linear
   denominator in terms of the Pell–Lucas characteristic roots $\alpha = 1 + \sqrt{2}$ and
   $\beta = 1 - \sqrt{2}$ for arbitrary $j \in \mathbb{Z}$ and for negative indices $j = -n$.
2. **Pole-free accumulation points $1 \pm \sqrt{2}$**: every denominator $Q_j z + Q_{j - 1}$ is
   nonzero at $z = 1 - \sqrt{2}$ and $z = 1 + \sqrt{2}$ by irrationality of $\sqrt{2}$, yet
   exponential decay of the denominators causes the series to diverge at both points for every
   integer weight $m \ge 1$.
3. **Sharp convergence and half-series splitting**: for every integer weight $m \ge 1$, the
   positive-index half-series converges iff $z \ne 1 - \sqrt{2}$, the nonpositive-index half-series
   converges iff $z \ne 1 + \sqrt{2}$, and the two-sided series is absolutely summable iff
   $z \notin \{1 - \sqrt{2}, 1 + \sqrt{2}\}$ (in particular on `pellLucasDomain`), splitting as
   $Q_m(z) = Q_m^-(z) + Q_m^+(z)$.
-/

public section

namespace Papers.arxiv_2207_06762

/-! ### Elementary algebraic properties of $1 \pm \sqrt{2}$ -/

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma one_add_sqrt_two_mul_one_sub_sqrt_two :
    ((1 + Real.sqrt 2 : ℝ) : ℂ) * ((1 - Real.sqrt 2 : ℝ) : ℂ) = -1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : (1 + Real.sqrt 2) * (1 - Real.sqrt 2) = -1 := by linear_combination -hsq
  exact_mod_cast hr

private lemma one_add_sqrt_two_ne_zero : ((1 + Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  intro h
  have hp := one_add_sqrt_two_mul_one_sub_sqrt_two
  rw [h, zero_mul] at hp
  exact one_ne_zero (neg_eq_zero.mp hp.symm)

private lemma one_sub_sqrt_two_ne_zero : ((1 - Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  intro h
  have hp := one_add_sqrt_two_mul_one_sub_sqrt_two
  rw [h, mul_zero] at hp
  exact one_ne_zero (neg_eq_zero.mp hp.symm)

private lemma two_le_norm_one_add_sqrt_two :
    (2 : ℝ) ≤ ‖((1 + Real.sqrt 2 : ℝ) : ℂ)‖ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [one_lt_sqrt_two])]
  linarith [one_lt_sqrt_two]

private lemma norm_one_sub_sqrt_two_lt_one :
    ‖((1 - Real.sqrt 2 : ℝ) : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [one_lt_sqrt_two])]
  linarith [sqrt_two_lt_two]

/-! ### Binet decompositions of the Pell–Lucas denominator -/

/-- Complex Binet decomposition of `pellLucasDenom`: for $\alpha = 1 + \sqrt{2}$ and
$\beta = 1 - \sqrt{2}$,
$Q_j z + Q_{j - 1} = \alpha^{j - 1} (\alpha z + 1) + \beta^{j - 1} (\beta z + 1)$. -/
theorem pellLucasDenom_eq_binet (j : ℤ) (z : ℂ) :
    pellLucasDenom j z =
      ((1 + Real.sqrt 2 : ℝ) : ℂ) ^ (j - 1) * (((1 + Real.sqrt 2 : ℝ) : ℂ) * z + 1) +
      ((1 - Real.sqrt 2 : ℝ) : ℂ) ^ (j - 1) * (((1 - Real.sqrt 2 : ℝ) : ℂ) * z + 1) := by
  have hj : j = j - 1 + 1 := by omega
  have hα : ((1 + Real.sqrt 2 : ℝ) : ℂ) ^ j =
      ((1 + Real.sqrt 2 : ℝ) : ℂ) ^ (j - 1) * ((1 + Real.sqrt 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hj]
    rw [zpow_add₀ one_add_sqrt_two_ne_zero, zpow_one]
  have hβ : ((1 - Real.sqrt 2 : ℝ) : ℂ) ^ j =
      ((1 - Real.sqrt 2 : ℝ) : ℂ) ^ (j - 1) * ((1 - Real.sqrt 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hj]
    rw [zpow_add₀ one_sub_sqrt_two_ne_zero, zpow_one]
  rw [pellLucasDenom_apply, cast_pellLucas_complex j, cast_pellLucas_complex (j - 1), hα, hβ]
  ring

/-- Negative-index Binet decomposition of `pellLucasDenom`: for $\alpha = 1 + \sqrt{2}$ and
$\beta = 1 - \sqrt{2}$,
$Q_{-n} z + Q_{-n - 1} = (-\alpha)^n (z - \alpha) + (-\beta)^n (z - \beta)$ for all
$n \in \mathbb{N}$. -/
theorem pellLucasDenom_neg_natCast_eq_binet (n : ℕ) (z : ℂ) :
    pellLucasDenom (-(n : ℤ)) z =
      (-((1 + Real.sqrt 2 : ℝ) : ℂ)) ^ n * (z - ((1 + Real.sqrt 2 : ℝ) : ℂ)) +
      (-((1 - Real.sqrt 2 : ℝ) : ℂ)) ^ n * (z - ((1 - Real.sqrt 2 : ℝ) : ℂ)) := by
  have hn1 : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by omega
  rw [pellLucasDenom_apply, hn1, cast_pellLucas_neg (K := ℂ) (n : ℤ),
    cast_pellLucas_neg (K := ℂ) ((n + 1 : ℕ) : ℤ), cast_pellLucas_complex (n : ℤ),
    cast_pellLucas_complex ((n + 1 : ℕ) : ℤ)]
  simp only [zpow_natCast]
  rw [mul_add, mul_add, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
  simp only [neg_one_mul, pow_succ]
  ring

/-! ### Non-vanishing and divergence at $1 \pm \sqrt{2}$ -/

/-- At $z = 1 - \sqrt{2}$, every Pell–Lucas denominator $Q_j z + Q_{j - 1}$ is nonzero. -/
theorem pellLucasDenom_ne_zero_one_sub_sqrt_two (j : ℤ) :
    pellLucasDenom j ((1 - Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  intro h
  have hr : (Int.pellLucas j : ℝ) * (1 - Real.sqrt 2) + (Int.pellLucas (j - 1) : ℝ) = 0 := by
    have hc : (((Int.pellLucas j : ℝ) * (1 - Real.sqrt 2) +
        (Int.pellLucas (j - 1) : ℝ) : ℝ) : ℂ) = 0 := by
      simpa [pellLucasDenom_apply] using h
    exact Complex.ofReal_eq_zero.mp hc
  have hq : (Int.pellLucas j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (pellLucas_ne_zero j)
  have hrat : Real.sqrt 2 =
      (((Int.pellLucas j + Int.pellLucas (j - 1) : ℤ) : ℚ) / (Int.pellLucas j : ℚ) : ℚ) := by
    push_cast
    rw [eq_div_iff hq]
    linarith
  exact irrational_sqrt_two.ne_rat _ hrat

/-- At $z = 1 + \sqrt{2}$, every Pell–Lucas denominator $Q_j z + Q_{j - 1}$ is nonzero. -/
theorem pellLucasDenom_ne_zero_one_add_sqrt_two (j : ℤ) :
    pellLucasDenom j ((1 + Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  intro h
  have hr : (Int.pellLucas j : ℝ) * (1 + Real.sqrt 2) + (Int.pellLucas (j - 1) : ℝ) = 0 := by
    have hc : (((Int.pellLucas j : ℝ) * (1 + Real.sqrt 2) +
        (Int.pellLucas (j - 1) : ℝ) : ℝ) : ℂ) = 0 := by
      simpa [pellLucasDenom_apply] using h
    exact Complex.ofReal_eq_zero.mp hc
  have hq : (Int.pellLucas j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (pellLucas_ne_zero j)
  have hrat : Real.sqrt 2 =
      (((-(Int.pellLucas j + Int.pellLucas (j - 1)) : ℤ) : ℚ) / (Int.pellLucas j : ℚ) : ℚ) := by
    push_cast
    rw [eq_div_iff hq]
    linarith
  exact irrational_sqrt_two.ne_rat _ hrat

private lemma not_summable_zpow_neg_of_norm_lt_one {m : ℕ} (hm : 1 ≤ m) {v B : ℂ}
    (hv : ‖v‖ < 1) (hd : ∀ k : ℕ, v ^ k * B ≠ 0) :
    ¬ Summable (fun k : ℕ ↦ (v ^ k * B) ^ (-(m : ℤ))) := by
  intro hs
  have ht0 : Filter.Tendsto (fun k : ℕ ↦ v ^ k * B) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hv).mul_const B
  have htm : Filter.Tendsto (fun k : ℕ ↦ (v ^ k * B) ^ m) Filter.atTop (nhds 0) := by
    simpa [zero_pow (by omega : m ≠ 0)] using ht0.pow m
  have hprod : Filter.Tendsto
      (fun k : ℕ ↦ (v ^ k * B) ^ m * (v ^ k * B) ^ (-(m : ℤ))) Filter.atTop (nhds 0) := by
    simpa using htm.mul hs.tendsto_atTop_zero
  have hone : (fun k : ℕ ↦ (v ^ k * B) ^ m * (v ^ k * B) ^ (-(m : ℤ))) = fun _ ↦ (1 : ℂ) := by
    ext k
    rw [← zpow_natCast, ← zpow_add₀ (hd k), add_neg_cancel, zpow_zero]
  rw [hone, tendsto_const_nhds_iff] at hprod
  exact one_ne_zero hprod

private lemma not_summable_pellLucasEisensteinPos_one_sub_sqrt_two {m : ℕ} (hm : 1 ≤ m) :
    ¬ Summable (fun k : ℕ ↦
      pellLucasEisensteinTerm (m : ℤ) ((1 - Real.sqrt 2 : ℝ) : ℂ) ((k + 1 : ℕ) : ℤ)) := by
  let β : ℂ := ((1 - Real.sqrt 2 : ℝ) : ℂ)
  have hdenom : ∀ k : ℕ, pellLucasDenom ((k + 1 : ℕ) : ℤ) β = β ^ k * (β * β + 1) := by
    intro k
    rw [pellLucasDenom_eq_binet, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
      one_add_sqrt_two_mul_one_sub_sqrt_two, neg_add_cancel, mul_zero, zero_add, zpow_natCast]
  have hd : ∀ k : ℕ, β ^ k * (β * β + 1) ≠ 0 := by
    intro k
    rw [← hdenom k]
    exact pellLucasDenom_ne_zero_one_sub_sqrt_two ((k + 1 : ℕ) : ℤ)
  have hns := not_summable_zpow_neg_of_norm_lt_one hm norm_one_sub_sqrt_two_lt_one hd
  intro hs
  apply hns
  refine hs.congr (fun k ↦ ?_)
  rw [pellLucasEisensteinTerm_apply, hdenom k]

private lemma not_summable_pellLucasEisensteinNeg_one_add_sqrt_two {m : ℕ} (hm : 1 ≤ m) :
    ¬ Summable (fun k : ℕ ↦
      pellLucasEisensteinTerm (m : ℤ) ((1 + Real.sqrt 2 : ℝ) : ℂ) (-(k : ℤ))) := by
  let α : ℂ := ((1 + Real.sqrt 2 : ℝ) : ℂ)
  let β : ℂ := ((1 - Real.sqrt 2 : ℝ) : ℂ)
  have hdenom : ∀ k : ℕ, pellLucasDenom (-(k : ℤ)) α = (-β) ^ k * (α - β) := by
    intro k
    rw [pellLucasDenom_neg_natCast_eq_binet, sub_self, mul_zero, zero_add]
  have hd : ∀ k : ℕ, (-β) ^ k * (α - β) ≠ 0 := by
    intro k
    rw [← hdenom k]
    exact pellLucasDenom_ne_zero_one_add_sqrt_two (-(k : ℤ))
  have hv : ‖-β‖ < 1 := by simpa only [norm_neg] using norm_one_sub_sqrt_two_lt_one
  have hns := not_summable_zpow_neg_of_norm_lt_one hm hv hd
  intro hs
  apply hns
  refine hs.congr (fun k ↦ ?_)
  rw [pellLucasEisensteinTerm_apply, hdenom k]

/-- For every integer weight $m \ge 1$, the Pell–Lucas–Eisenstein series diverges at the pole-free
accumulation point $z = 1 - \sqrt{2}$. -/
theorem not_summable_pellLucasEisensteinTerm_one_sub_sqrt_two {m : ℤ} (hm : 1 ≤ m) :
    ¬ Summable (pellLucasEisensteinTerm m ((1 - Real.sqrt 2 : ℝ) : ℂ)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k := ⟨m.toNat, by omega⟩
  intro hs
  exact not_summable_pellLucasEisensteinPos_one_sub_sqrt_two (by omega)
    (hs.comp_injective (fun _ _ h ↦ by omega))

/-- For every integer weight $m \ge 1$, the Pell–Lucas–Eisenstein series diverges at the pole-free
accumulation point $z = 1 + \sqrt{2}$. -/
theorem not_summable_pellLucasEisensteinTerm_one_add_sqrt_two {m : ℤ} (hm : 1 ≤ m) :
    ¬ Summable (pellLucasEisensteinTerm m ((1 + Real.sqrt 2 : ℝ) : ℂ)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k := ⟨m.toNat, by omega⟩
  intro hs
  exact not_summable_pellLucasEisensteinNeg_one_add_sqrt_two (by omega)
    (hs.comp_injective (neg_injective.comp Nat.cast_injective))

/-! ### Geometric convergence away from $1 \pm \sqrt{2}$ and half-series splitting -/

private lemma summable_norm_zpow_neg_of_binet {m : ℕ} (hm : 1 ≤ m) {u v A B : ℂ}
    (hu : 2 ≤ ‖u‖) (hv : ‖v‖ ≤ 1) (hA : A ≠ 0) :
    Summable (fun k : ℕ ↦ ‖(u ^ k * A + v ^ k * B) ^ (-(m : ℤ))‖) := by
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hhalf_pos : 0 < ‖A‖ / 2 := half_pos hA_pos
  have hu_pos : 0 < ‖u‖ := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * ‖B‖ / ‖A‖)
  let r : ℝ := ‖u‖⁻¹ ^ m
  have hr_nonneg : 0 ≤ r := pow_nonneg (inv_nonneg.mpr hu_pos.le) m
  have hr_lt : r < 1 :=
    pow_lt_one₀ (inv_nonneg.mpr hu_pos.le) (inv_lt_one_of_one_lt₀ (by linarith)) (by omega)
  have hgeom : Summable (fun k : ℕ ↦ ((‖A‖ / 2)⁻¹ ^ m * r ^ K) * r ^ k) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left _
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
  have hk_pow : (2 * ‖B‖ / ‖A‖) < ‖u‖ ^ (k + K) := by
    calc
      2 * ‖B‖ / ‖A‖ < (K : ℝ) := hK
      _ ≤ ((k + K : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left K k
      _ ≤ (2 : ℝ) ^ (k + K) := by exact_mod_cast (Nat.lt_two_pow_self (n := k + K)).le
      _ ≤ ‖u‖ ^ (k + K) := pow_le_pow_left₀ (by norm_num) hu (k + K)
  have hB_lt : ‖B‖ < ‖u‖ ^ (k + K) * (‖A‖ / 2) := by
    have hmul := mul_lt_mul_of_pos_right hk_pow hhalf_pos
    have hcancel : (2 * ‖B‖ / ‖A‖) * (‖A‖ / 2) = ‖B‖ := by field_simp [hA_pos.ne']
    rwa [hcancel] at hmul
  have hv_le : ‖v ^ (k + K) * B‖ ≤ ‖B‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg B) (pow_le_one₀ (norm_nonneg v) hv)
  have htri : ‖u ^ (k + K) * A‖ - ‖v ^ (k + K) * B‖ ≤ ‖u ^ (k + K) * A + v ^ (k + K) * B‖ := by
    have h := norm_sub_le (u ^ (k + K) * A + v ^ (k + K) * B) (v ^ (k + K) * B)
    rw [add_sub_cancel_right] at h
    linarith
  have hlow : ‖u‖ ^ (k + K) * (‖A‖ / 2) ≤ ‖u ^ (k + K) * A + v ^ (k + K) * B‖ := by
    rw [norm_mul, norm_pow] at htri
    linarith
  have hpos_low : 0 < ‖u‖ ^ (k + K) * (‖A‖ / 2) := mul_pos (pow_pos hu_pos (k + K)) hhalf_pos
  have hpow_le : (‖u‖ ^ (k + K) * (‖A‖ / 2)) ^ m ≤ ‖u ^ (k + K) * A + v ^ (k + K) * B‖ ^ m :=
    pow_le_pow_left₀ hpos_low.le hlow m
  rw [zpow_neg, zpow_natCast, norm_inv, norm_pow]
  calc
    (‖u ^ (k + K) * A + v ^ (k + K) * B‖ ^ m)⁻¹ ≤ ((‖u‖ ^ (k + K) * (‖A‖ / 2)) ^ m)⁻¹ :=
      inv_anti₀ (pow_pos hpos_low m) hpow_le
    _ = ((‖A‖ / 2)⁻¹ ^ m * r ^ K) * r ^ k := by
      dsimp [r]
      rw [mul_pow, mul_inv]
      simp only [← inv_pow, ← pow_mul]
      rw [add_mul, mul_comm k m, mul_comm K m, pow_add]
      ring

private lemma summable_norm_pellLucasEisensteinPos_of_ne {m : ℕ} (hm : 1 ≤ m) {z : ℂ}
    (hz : z ≠ ((1 - Real.sqrt 2 : ℝ) : ℂ)) :
    Summable (fun k : ℕ ↦ ‖pellLucasEisensteinTerm (m : ℤ) z ((k + 1 : ℕ) : ℤ)‖) := by
  let α : ℂ := ((1 + Real.sqrt 2 : ℝ) : ℂ)
  let β : ℂ := ((1 - Real.sqrt 2 : ℝ) : ℂ)
  have hA : α * z + 1 ≠ 0 := by
    have hfac : α * z + 1 = α * (z - β) := by
      calc
        α * z + 1 = α * z - (-1) := by ring
        _ = α * z - α * β := by rw [one_add_sqrt_two_mul_one_sub_sqrt_two]
        _ = α * (z - β) := by ring
    rw [hfac]
    exact mul_ne_zero one_add_sqrt_two_ne_zero (sub_ne_zero.mpr hz)
  have hb := summable_norm_zpow_neg_of_binet hm two_le_norm_one_add_sqrt_two
    norm_one_sub_sqrt_two_lt_one.le hA (B := β * z + 1)
  refine hb.congr (fun k ↦ ?_)
  rw [pellLucasEisensteinTerm_apply, pellLucasDenom_eq_binet,
    show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, zpow_natCast, zpow_natCast]

private lemma summable_norm_pellLucasEisensteinNeg_of_ne {m : ℕ} (hm : 1 ≤ m) {z : ℂ}
    (hz : z ≠ ((1 + Real.sqrt 2 : ℝ) : ℂ)) :
    Summable (fun k : ℕ ↦ ‖pellLucasEisensteinTerm (m : ℤ) z (-(k : ℤ))‖) := by
  let α : ℂ := ((1 + Real.sqrt 2 : ℝ) : ℂ)
  let β : ℂ := ((1 - Real.sqrt 2 : ℝ) : ℂ)
  have hu : (2 : ℝ) ≤ ‖-α‖ := by simpa only [norm_neg] using two_le_norm_one_add_sqrt_two
  have hv : ‖-β‖ ≤ 1 := by simpa only [norm_neg] using norm_one_sub_sqrt_two_lt_one.le
  have hb := summable_norm_zpow_neg_of_binet hm hu hv (sub_ne_zero.mpr hz) (B := z - β)
  refine hb.congr (fun k ↦ ?_)
  rw [pellLucasEisensteinTerm_apply, pellLucasDenom_neg_natCast_eq_binet]

/-- Sharp convergence criterion for the positive-index half-series $Q_m^+(z)$ ($m \ge 1$):
it converges if and only if $z \ne 1 - \sqrt{2}$. -/
theorem summable_pellLucasEisensteinPos_iff {m : ℤ} (hm : 1 ≤ m) {z : ℂ} :
    Summable (fun k : ℕ ↦ pellLucasEisensteinTerm m z ((k + 1 : ℕ) : ℤ)) ↔
      z ≠ ((1 - Real.sqrt 2 : ℝ) : ℂ) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k := ⟨m.toNat, by omega⟩
  refine ⟨?_, fun hz ↦ (summable_norm_pellLucasEisensteinPos_of_ne (by omega) hz).of_norm⟩
  rintro hs rfl
  exact not_summable_pellLucasEisensteinPos_one_sub_sqrt_two (by omega) hs

/-- Sharp convergence criterion for the nonpositive-index half-series $Q_m^-(z)$ ($m \ge 1$):
it converges if and only if $z \ne 1 + \sqrt{2}$. -/
theorem summable_pellLucasEisensteinNeg_iff {m : ℤ} (hm : 1 ≤ m) {z : ℂ} :
    Summable (fun k : ℕ ↦ pellLucasEisensteinTerm m z (-(k : ℤ))) ↔
      z ≠ ((1 + Real.sqrt 2 : ℝ) : ℂ) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k := ⟨m.toNat, by omega⟩
  refine ⟨?_, fun hz ↦ (summable_norm_pellLucasEisensteinNeg_of_ne (by omega) hz).of_norm⟩
  rintro hs rfl
  exact not_summable_pellLucasEisensteinNeg_one_add_sqrt_two (by omega) hs

/-- For every integer weight $m \ge 1$ and every $z \in \mathbb{C} \setminus \{1 - \sqrt{2},
1 + \sqrt{2}\}$, the Pell–Lucas–Eisenstein series is absolutely summable. -/
theorem summable_norm_pellLucasEisensteinTerm_of_ne {m : ℤ} (hm : 1 ≤ m) {z : ℂ}
    (h1 : z ≠ ((1 - Real.sqrt 2 : ℝ) : ℂ)) (h2 : z ≠ ((1 + Real.sqrt 2 : ℝ) : ℂ)) :
    Summable (fun j : ℤ ↦ ‖pellLucasEisensteinTerm m z j‖) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k := ⟨m.toNat, by omega⟩
  have hk : 1 ≤ k := by exact_mod_cast hm
  rw [← (Equiv.neg ℤ).summable_iff]
  refine Summable.of_nat_of_neg_add_one
    (summable_norm_pellLucasEisensteinNeg_of_ne hk h2) ?_
  refine (summable_norm_pellLucasEisensteinPos_of_ne hk h1).congr (fun n ↦ ?_)
  change ‖pellLucasEisensteinTerm (k : ℤ) z (-(-((n : ℤ) + 1)))‖ =
    ‖pellLucasEisensteinTerm (k : ℤ) z ((n + 1 : ℕ) : ℤ)‖
  rw [neg_neg, Nat.cast_add, Nat.cast_one]

/-- For every integer weight $m \ge 1$ and every $z \in \mathbb{C} \setminus \{1 - \sqrt{2},
1 + \sqrt{2}\}$, the Pell–Lucas–Eisenstein series is summable. -/
theorem summable_pellLucasEisensteinTerm_of_ne {m : ℤ} (hm : 1 ≤ m) {z : ℂ}
    (h1 : z ≠ ((1 - Real.sqrt 2 : ℝ) : ℂ)) (h2 : z ≠ ((1 + Real.sqrt 2 : ℝ) : ℂ)) :
    Summable (pellLucasEisensteinTerm m z) :=
  (summable_norm_pellLucasEisensteinTerm_of_ne hm h1 h2).of_norm

/-- Exact global convergence characterization of the Pell–Lucas–Eisenstein series on $\mathbb{C}$
for integer weight $m \ge 1$: it is summable if and only if $z \ne 1 - \sqrt{2}$ and
$z \ne 1 + \sqrt{2}$. -/
theorem summable_pellLucasEisensteinTerm_iff {m : ℤ} (hm : 1 ≤ m) {z : ℂ} :
    Summable (pellLucasEisensteinTerm m z) ↔
      z ≠ ((1 - Real.sqrt 2 : ℝ) : ℂ) ∧ z ≠ ((1 + Real.sqrt 2 : ℝ) : ℂ) := by
  refine ⟨fun hs ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ summable_pellLucasEisensteinTerm_of_ne hm h1 h2⟩
  · rintro rfl
    exact not_summable_pellLucasEisensteinTerm_one_sub_sqrt_two hm hs
  · rintro rfl
    exact not_summable_pellLucasEisensteinTerm_one_add_sqrt_two hm hs

/-- For every integer weight $m \ge 1$ and every $z \in \mathrm{pellLucasDomain}$, the
Pell–Lucas–Eisenstein series is summable. -/
theorem summable_pellLucasEisensteinTerm_of_mem_pellLucasDomain {m : ℤ} (hm : 1 ≤ m) {z : ℂ}
    (hz : z ∈ pellLucasDomain) :
    Summable (pellLucasEisensteinTerm m z) := by
  have hmem := mem_pellLucasDomain_iff.mp hz
  exact summable_pellLucasEisensteinTerm_of_ne hm hmem.2.1 hmem.2.2

/-- Two-sided splitting $Q_m(z) = Q_m^-(z) + Q_m^+(z)$ into nonpositive and positive half-series
for every integer weight $m \ge 1$ and $z \in \mathrm{pellLucasDomain}$. -/
theorem pellLucasEisenstein_eq_neg_add_pos {m : ℤ} (hm : 1 ≤ m) {z : ℂ}
    (hz : z ∈ pellLucasDomain) :
    pellLucasEisenstein m z = pellLucasEisensteinNeg m z + pellLucasEisensteinPos m z := by
  have hmem := mem_pellLucasDomain_iff.mp hz
  have hneg : Summable (fun k : ℕ ↦ pellLucasEisensteinTerm m z (-(k : ℤ))) :=
    (summable_pellLucasEisensteinNeg_iff hm).mpr hmem.2.2
  have hpos : Summable (fun k : ℕ ↦ pellLucasEisensteinTerm m z (-(-((k : ℤ) + 1)))) := by
    refine ((summable_pellLucasEisensteinPos_iff hm).mpr hmem.2.1).congr (fun k ↦ ?_)
    rw [neg_neg, Nat.cast_add, Nat.cast_one]
  rw [pellLucasEisenstein_def, pellLucasEisensteinNeg_eq_tsum_nat,
    pellLucasEisensteinPos_eq_tsum_nat]
  calc
    (∑' j : ℤ, pellLucasEisensteinTerm m z j) =
        ∑' j : ℤ, pellLucasEisensteinTerm m z ((Equiv.neg ℤ) j) :=
      ((Equiv.neg ℤ).tsum_eq (pellLucasEisensteinTerm m z)).symm
    _ = ∑' j : ℤ, pellLucasEisensteinTerm m z (-j) := tsum_congr (fun _ ↦ rfl)
    _ = (∑' k : ℕ, pellLucasEisensteinTerm m z (-(k : ℤ))) +
          ∑' k : ℕ, pellLucasEisensteinTerm m z (-(-((k : ℤ) + 1))) :=
      tsum_of_nat_of_neg_add_one (f := fun j : ℤ ↦ pellLucasEisensteinTerm m z (-j)) hneg hpos
    _ = (∑' k : ℕ, pellLucasEisensteinTerm m z (-(k : ℤ))) +
          ∑' k : ℕ, pellLucasEisensteinTerm m z ((k + 1 : ℕ) : ℤ) := by
      refine congrArg (_ + ·) (tsum_congr fun k ↦ ?_)
      rw [neg_neg, Nat.cast_add, Nat.cast_one]

end Papers.arxiv_2207_06762

end
