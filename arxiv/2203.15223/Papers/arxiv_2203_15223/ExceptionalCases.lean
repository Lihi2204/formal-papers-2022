module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kyle Hammer, Kevin McGown, and Skip Moses, "Euclidean rings of $S$-integers in complex quadratic
fields", arXiv:2203.15223 (v1), https://arxiv.org/abs/2203.15223. Original paper copyright (c) 2022
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2203_15223.BoostedCircles
public import Papers.arxiv_2203_15223.Defs
public import Papers.arxiv_2203_15223.IntervalCover
public import Papers.arxiv_2203_15223.SinglePrimeObstruction

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exceptional Cases and Complete Single-Prime Classification

Formalization of the remaining exceptional cases $(d, p) \in \{(10, 2), (15, 3), (15, 5)\}$ in
Section 5 and assembly of the complete bidirectional classification in
Theorem 3 of Hammer, McGown, and Moses (`arXiv:2203.15223v1`).

## Main declarations

- `projectedInterval_ten_two_covers_punctured_unitInterval`: the dyadic projected intervals
  $I_j^{2^n}$ for $d = 10$ cover $[0, 1] \setminus \{1 / 3, 2 / 3\}$.
- `exists_sNorm_ten_two_lt_one_of_coordY_eq_one_third`,
  `exists_sNorm_ten_two_lt_one_of_coordY_eq_two_thirds`: pointwise approximation in
  $\mathbb{Q}(\sqrt{-10})$ for vertical coordinates $1 / 3$ and $2 / 3$ using
  $\alpha \in \{w / 2, (2 + w) / 2, (2 + w) / 4\}$.
- `isSNormEuclidean_ten_two`: $\mathbb{Q}(\sqrt{-10})$ is $\{2\}$-norm-Euclidean.
- `projectedInterval_fifteen_three_covers_punctured_unitInterval`,
  `projectedInterval_fifteen_five_covers_punctured_unitInterval`: the $3$-adic and $5$-adic
  projected intervals $I_j^{p^n}$ for $d = 15$ cover $[0, 1] \setminus \{1 / 2\}$.
- `exists_sNorm_fifteen_lt_one_of_coordY_eq_half`, `isSNormEuclidean_fifteen_three`,
  `isSNormEuclidean_fifteen_five`, `isSNormEuclidean_fifteen_three_and_five`:
  $\mathbb{Q}(\sqrt{-15})$ is $\{3\}$-norm-Euclidean and $\{5\}$-norm-Euclidean.
- `isSNormEuclidean_singleton_two_iff`, `isSNormEuclidean_singleton_three_iff`,
  `isSNormEuclidean_singleton_five_iff`, `isSNormEuclidean_singleton_seven_iff`,
  `isSNormEuclidean_singleton_classification`: complete bidirectional single-prime classification
  matching Theorem 3.

## Source correspondence

- `S_Euclidean_paper_arxiv.tex` (`arXiv:2203.15223v1`):
  - , , :
    `projectedInterval_ten_two_covers_punctured_unitInterval`,
    `exists_sNorm_ten_two_lt_one_of_coordY_eq_one_third`,
    `exists_sNorm_ten_two_lt_one_of_coordY_eq_two_thirds`,
    `isSNormEuclidean_ten_two`.
  -  (second proposition, $d = 15$):
    `projectedInterval_fifteen_three_covers_punctured_unitInterval`,
    `projectedInterval_fifteen_five_covers_punctured_unitInterval`,
    `exists_sNorm_fifteen_lt_one_of_coordY_eq_half`,
    `isSNormEuclidean_fifteen_three`,
    `isSNormEuclidean_fifteen_five`,
    `isSNormEuclidean_fifteen_three_and_five`.
  - , :
    `isSNormEuclidean_singleton_two_iff`,
    `isSNormEuclidean_singleton_three_iff`,
    `isSNormEuclidean_singleton_five_iff`,
    `isSNormEuclidean_singleton_seven_iff`,
    `isSNormEuclidean_singleton_classification`.

## Formalization Notes

- In , Proposition 1 (, $d = 10, S = \{2\}$) writes the numerator of
  $\alpha - \xi_0$ for $\alpha = w / 2$ and $\xi_0 = r / s + w / 3$ with $+6r$ instead of $-6r$;
  the norm $N(\alpha - \xi_0) = (18 r^2 + 5 s^2) / (2 \cdot 3^2 s^2)$ and conclusion are
  unaffected.
- In , the second proposition ($d = 15$, $S = \{3\}$ or $\{5\}$) states at
  $\xi = w / 2$ that $N(\xi) = 15 / 16 < 1$; since $w = (1 + \sqrt{-15}) / 2$, one has
  $w / 2 = (1 + \sqrt{-15}) / 4$ and $N(w / 2) = 1$. The proposition itself holds as stated because
  $\alpha = -1 + w \in \mathcal{O}_{\{3\}}$ yields $N_{\{3\}}(w / 2 - \alpha) = 1 / 2 < 1$ and
  $\alpha = 1 + w \in \mathcal{O}_{\{5\}}$ yields $N_{\{5\}}(w / 2 - \alpha) = 1 / 2 < 1$.
-/

@[expose] public section

namespace Papers.arxiv_2203_15223

open QuadraticAlgebra
open scoped Papers.arxiv_2203_15223

/-! ### Fractional-part to coprime projected-interval helper -/

private lemma exists_coprime_projectedInterval_superset {d j c : ℕ} (hc : 0 < c) (hjc : j ≤ c)
    {y : ℝ} (hy : y ∈ projectedInterval d j c) :
    ∃ c' : ℕ, c' ∣ c ∧ 0 < c' ∧ ∃ j' ≤ c', j'.Coprime c' ∧ y ∈ projectedInterval d j' c' := by
  let g := Nat.gcd j c
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right j hc
  have hgj : g ∣ j := Nat.gcd_dvd_left j c
  have hgc : g ∣ c := Nat.gcd_dvd_right j c
  let j' := j / g
  let c' := c / g
  have hc'_pos : 0 < c' := Nat.div_pos (Nat.le_of_dvd hc hgc) hg_pos
  have hj'c' : j' ≤ c' := Nat.div_le_div_right hjc
  have hcop : j'.Coprime c' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hc'_le_c : c' ≤ c := Nat.div_le_self c g
  have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
  have hc'R : (0 : ℝ) < c' := Nat.cast_pos.mpr hc'_pos
  have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hj_eq : (j : ℝ) = (g : ℝ) * (j' : ℝ) := by
    have := (Nat.mul_div_cancel' hgj).symm
    exact_mod_cast this
  have hc_eq : (c : ℝ) = (g : ℝ) * (c' : ℝ) := by
    have := (Nat.mul_div_cancel' hgc).symm
    exact_mod_cast this
  have hrad_nn : 0 ≤ Real.sqrt (3 / (absDiscr d : ℝ)) := Real.sqrt_nonneg _
  rw [mem_projectedInterval_iff] at hy
  have hratio : (j : ℝ) / (c : ℝ) = (j' : ℝ) / (c' : ℝ) := by
    rw [hj_eq, hc_eq]
    field_simp [hgR.ne', hc'R.ne']
  have hrad_le : Real.sqrt (3 / (absDiscr d : ℝ)) / (c : ℝ) ≤
      Real.sqrt (3 / (absDiscr d : ℝ)) / (c' : ℝ) :=
    div_le_div_of_nonneg_left hrad_nn hc'R (by exact_mod_cast hc'_le_c)
  rw [sub_div, hratio] at hy
  rw [add_div, hratio] at hy
  refine ⟨c', Nat.div_dvd_of_dvd hgc, hc'_pos, j', hj'c', hcop, ?_⟩
  rw [mem_projectedInterval_iff, sub_div, add_div]
  exact ⟨by linarith, by linarith⟩

private lemma exists_mem_projectedInterval_of_fract_lt {d c : ℕ} [NeZero d] (hsf : Squarefree d)
    (hc : 0 < c) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hfract : Int.fract ((c : ℝ) * y) < Real.sqrt (3 / (absDiscr d : ℝ)) ∨
      1 - Real.sqrt (3 / (absDiscr d : ℝ)) < Int.fract ((c : ℝ) * y)) :
    ∃ c' : ℕ, c' ∣ c ∧ 0 < c' ∧ ∃ j' ≤ c', j'.Coprime c' ∧ y ∈ projectedInterval d j' c' := by
  have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hD3 : (3 : ℝ) ≤ absDiscr d := by exact_mod_cast three_le_absDiscr hsf
  have hD_pos : (0 : ℝ) < absDiscr d := by linarith
  have hrad_pos : 0 < Real.sqrt (3 / (absDiscr d : ℝ)) := by positivity
  have hrad_le_one : Real.sqrt (3 / (absDiscr d : ℝ)) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((div_le_one hD_pos).mpr hD3)
  have hmem_raw : ∃ j ≤ c, y ∈ projectedInterval d j c := by
    rcases eq_or_lt_of_le hy1 with rfl | hy_lt_one
    · refine ⟨c, le_rfl, ?_⟩
      rw [mem_projectedInterval_iff, sub_div, add_div, div_self hcR.ne']
      have hpos_div : 0 < Real.sqrt (3 / (absDiscr d : ℝ)) / (c : ℝ) := div_pos hrad_pos hcR
      constructor <;> linarith
    · have hcy_nn : 0 ≤ (c : ℝ) * y := mul_nonneg hcR.le hy0
      have hcy_lt : (c : ℝ) * y < (c : ℝ) := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hy_lt_one hcR
      let m : ℕ := ⌊(c : ℝ) * y⌋₊
      have hm_lt : m < c := Nat.cast_lt.mp ((Nat.floor_le hcy_nn).trans_lt hcy_lt)
      have hfract_eq : Int.fract ((c : ℝ) * y) = (c : ℝ) * y - (m : ℝ) := by
        have hfl : ⌊(c : ℝ) * y⌋ = (m : ℤ) := by
          rw [Int.floor_eq_iff, Int.cast_natCast]
          exact ⟨Nat.floor_le hcy_nn, Nat.lt_floor_add_one _⟩
        rw [Int.fract, hfl, Int.cast_natCast]
      rcases hfract with hlo | hhi
      · refine ⟨m, hm_lt.le, ?_⟩
        rw [mem_projectedInterval_iff, div_lt_iff₀ hcR, lt_div_iff₀ hcR]
        have hfr_nn : 0 ≤ Int.fract ((c : ℝ) * y) := Int.fract_nonneg _
        rw [hfract_eq] at hlo hfr_nn
        constructor <;> linarith
      · refine ⟨m + 1, hm_lt, ?_⟩
        rw [mem_projectedInterval_iff, div_lt_iff₀ hcR, lt_div_iff₀ hcR, Nat.cast_add,
          Nat.cast_one]
        have hfr_lt : Int.fract ((c : ℝ) * y) < 1 := Int.fract_lt_one _
        rw [hfract_eq] at hhi hfr_lt
        constructor <;> linarith
  obtain ⟨j, hjc, hy_mem⟩ := hmem_raw
  exact exists_coprime_projectedInterval_superset hc hjc hy_mem

/-! ### Proposition 1: $\mathbb{Q}(\sqrt{-10})$ is $\{2\}$-norm-Euclidean -/

private lemma two_pow_mod_three_decomp (n : ℕ) :
    (∃ k : ℕ, 2 ^ n = 3 * k + 1 ∧ Even n) ∨ (∃ k : ℕ, 2 ^ n = 3 * k + 2 ∧ Odd n) := by
  induction n with
  | zero => exact Or.inl ⟨0, rfl, Even.zero⟩
  | succ n ih =>
    rcases ih with ⟨k, hk, he⟩ | ⟨k, hk, ho⟩
    · exact Or.inr ⟨2 * k, by rw [pow_succ, hk]; ring, he.add_odd odd_one⟩
    · exact Or.inl ⟨2 * k + 1, by rw [pow_succ, hk]; ring, ho.add_odd odd_one⟩

private lemma fract_sub_natCast_eq (x : ℝ) (k : ℕ) :
    Int.fract (x - (k : ℝ)) = Int.fract x := by
  have hk : (k : ℝ) = ((k : ℤ) : ℝ) := Int.cast_natCast k
  rw [hk, Int.fract_sub_intCast]

private lemma eq_one_third_of_fract_two_pow_mem_Icc {y : ℝ} (hy_lo : 1 / 4 ≤ y) (hy_hi : y ≤ 1 / 2)
    (h : ∀ n : ℕ, 1 / 4 ≤ Int.fract ((2 ^ n : ℝ) * y) ∧ Int.fract ((2 ^ n : ℝ) * y) ≤ 3 / 4) :
    y = 1 / 3 := by
  have hind : ∀ n : ℕ,
      (Even n ∧ -(1 / 4 : ℝ) ≤ 3 * (2 ^ n : ℝ) * y - (2 ^ n : ℝ) ∧
        3 * (2 ^ n : ℝ) * y - (2 ^ n : ℝ) ≤ 1 / 2) ∨
      (Odd n ∧ -(1 / 2 : ℝ) ≤ 3 * (2 ^ n : ℝ) * y - (2 ^ n : ℝ) ∧
        3 * (2 ^ n : ℝ) * y - (2 ^ n : ℝ) ≤ 1 / 4) := by
    intro n
    induction n with
    | zero =>
      left
      simp only [pow_zero, mul_one]
      exact ⟨Even.zero, by linarith, by linarith⟩
    | succ n ih =>
      obtain ⟨hfr_lo, hfr_hi⟩ := h (n + 1)
      have hpow : (2 ^ (n + 1) : ℝ) = 2 * (2 ^ n : ℝ) := pow_succ' (2 : ℝ) n
      rcases ih with ⟨he, hlo, hhi⟩ | ⟨ho, hlo, hhi⟩
      · right
        have hodd : Odd (n + 1) := he.add_odd odd_one
        have hev_not : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr hodd
        obtain ⟨k, hk, _⟩ | ⟨k, hk, _⟩ := two_pow_mod_three_decomp (n + 1)
        · exact absurd ‹Even (n + 1)› hev_not
        · have hkR : (2 ^ (n + 1) : ℝ) = 3 * (k : ℝ) + 2 := by exact_mod_cast hk
          let u : ℝ := (2 ^ (n + 1) : ℝ) * y - ((k + 1 : ℕ) : ℝ)
          have hu_rel : 3 * u = 3 * (2 ^ (n + 1) : ℝ) * y - (2 ^ (n + 1) : ℝ) - 1 := by
            dsimp [u]; rw [hkR, Nat.cast_add, Nat.cast_one]; ring
          have hδ_step : 3 * (2 ^ (n + 1) : ℝ) * y - (2 ^ (n + 1) : ℝ) =
              2 * (3 * (2 ^ n : ℝ) * y - (2 ^ n : ℝ)) := by
            rw [hpow]; ring
          have hu_lo : -(1 / 2 : ℝ) ≤ u := by linarith
          have hu_hi : u ≤ 0 := by linarith
          have hfr_u : Int.fract u = Int.fract ((2 ^ (n + 1) : ℝ) * y) :=
            fract_sub_natCast_eq _ (k + 1)
          have hu_ne_zero : u ≠ 0 := by
            intro hu0
            rw [hu0, Int.fract_zero] at hfr_u
            linarith
          have hu_lt_zero : u < 0 := lt_of_le_of_ne hu_hi hu_ne_zero
          have hfl_u : ⌊u⌋ = -1 := by
            rw [Int.floor_eq_iff]
            exact ⟨by push_cast; linarith, by push_cast; linarith⟩
          have hfr_eq : Int.fract u = u + 1 := by
            rw [Int.fract, hfl_u]; push_cast; ring
          have hu_le : u ≤ -(1 / 4 : ℝ) := by linarith [hfr_u, hfr_hi, hfr_eq]
          exact ⟨hodd, by linarith, by linarith⟩
      · left
        have hev : Even (n + 1) := ho.add_odd odd_one
        have hodd_not : ¬ Odd (n + 1) := Nat.not_odd_iff_even.mpr hev
        obtain ⟨k, hk, _⟩ | ⟨k, hk, _⟩ := two_pow_mod_three_decomp (n + 1)
        · have hkR : (2 ^ (n + 1) : ℝ) = 3 * (k : ℝ) + 1 := by exact_mod_cast hk
          let u : ℝ := (2 ^ (n + 1) : ℝ) * y - (k : ℝ)
          have hu_rel : 3 * u = 3 * (2 ^ (n + 1) : ℝ) * y - (2 ^ (n + 1) : ℝ) + 1 := by
            dsimp [u]; rw [hkR]; ring
          have hδ_step : 3 * (2 ^ (n + 1) : ℝ) * y - (2 ^ (n + 1) : ℝ) =
              2 * (3 * (2 ^ n : ℝ) * y - (2 ^ n : ℝ)) := by
            rw [hpow]; ring
          have hu_lo : 0 ≤ u := by linarith
          have hu_hi : u ≤ 1 / 2 := by linarith
          have hfr_u : Int.fract u = Int.fract ((2 ^ (n + 1) : ℝ) * y) :=
            fract_sub_natCast_eq _ k
          have hfr_eq : Int.fract u = u := Int.fract_eq_self.mpr ⟨hu_lo, by linarith⟩
          have hu_ge : 1 / 4 ≤ u := by linarith [hfr_u, hfr_lo, hfr_eq]
          exact ⟨hev, by linarith, by linarith⟩
        · exact absurd ‹Odd (n + 1)› hodd_not
  have hbound : ∀ n : ℕ, (2 ^ n : ℝ) * |3 * y - 1| ≤ 1 / 2 := by
    intro n
    have hδ_abs : |3 * (2 ^ n : ℝ) * y - (2 ^ n : ℝ)| ≤ 1 / 2 := by
      rw [abs_le]
      rcases hind n with ⟨_, hlo, hhi⟩ | ⟨_, hlo, hhi⟩ <;> constructor <;> linarith
    have hfac : 3 * (2 ^ n : ℝ) * y - (2 ^ n : ℝ) = (2 ^ n : ℝ) * (3 * y - 1) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by positivity)] at hδ_abs
    exact hδ_abs
  by_contra hne
  have hpos : 0 < |3 * y - 1| := abs_pos.mpr (sub_ne_zero.mpr fun h1 ↦ hne (by linarith))
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 / 2 : ℝ) / |3 * y - 1|)
  have hn_lt_pow : (n : ℝ) < (2 ^ n : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
  have h1 : 1 / 2 < (n : ℝ) * |3 * y - 1| := (div_lt_iff₀ hpos).mp hn
  have h2 : (n : ℝ) * |3 * y - 1| < (2 ^ n : ℝ) * |3 * y - 1| :=
    mul_lt_mul_of_pos_right hn_lt_pow hpos
  linarith [hbound n]

private lemma fract_natCast_mul_one_sub {c : ℕ} {y : ℝ}
    (hfr : Int.fract ((c : ℝ) * y) ≠ 0) :
    Int.fract ((c : ℝ) * (1 - y)) = 1 - Int.fract ((c : ℝ) * y) := by
  have hsub : (c : ℝ) * (1 - y) = -((c : ℝ) * y) + ((c : ℤ) : ℝ) := by push_cast; ring
  simp [hsub, Int.fract_neg, hfr]

/-- Covering of $[0, 1] \setminus \{1 / 3, 2 / 3\}$ by the dyadic projected intervals $I_j^{2^n}$
for $K = \mathbb{Q}(\sqrt{-10})$ and $S = \{2\}$. -/
theorem projectedInterval_ten_two_covers_punctured_unitInterval {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hy13 : y ≠ 1 / 3) (hy23 : y ≠ 2 / 3) :
    ∃ n : ℕ, ∃ j ≤ 2 ^ n, j.Coprime (2 ^ n) ∧ y ∈ projectedInterval 10 j (2 ^ n) := by
  have hsf10 : Squarefree 10 :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 2 5)).mpr
      ⟨Nat.prime_two.squarefree, (by decide : Nat.Prime 5).squarefree⟩
  have hD10 : (absDiscr 10 : ℝ) = 40 := by
    have : absDiscr 10 = 40 := absDiscr_of_neg_mod_four_ne_one (by decide)
    exact_mod_cast this
  have hquarter_lt : (1 / 4 : ℝ) < Real.sqrt (3 / (absDiscr 10 : ℝ)) := by
    rw [hD10]
    have h1 : (1 / 4 : ℝ) ^ 2 < 3 / 40 := by norm_num
    have h2 := Real.sqrt_lt_sqrt (by positivity) h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hex : ∃ n : ℕ,
      Int.fract ((2 ^ n : ℝ) * y) < 1 / 4 ∨ 3 / 4 < Int.fract ((2 ^ n : ℝ) * y) := by
    by_contra hall
    push Not at hall
    obtain ⟨h0_lo, h0_hi⟩ := hall 0
    have hy_ne1 : y ≠ 1 := by
      rintro rfl
      simp only [pow_zero, one_mul, Int.fract_one] at h0_lo
      linarith
    have hfr0 : Int.fract ((2 ^ 0 : ℝ) * y) = y := by
      rw [pow_zero, one_mul]
      exact Int.fract_eq_self.mpr ⟨hy0, lt_of_le_of_ne hy1 hy_ne1⟩
    rw [hfr0] at h0_lo h0_hi
    rcases le_total y (1 / 2) with hy_le | hy_ge
    · exact hy13 (eq_one_third_of_fract_two_pow_mem_Icc h0_lo hy_le hall)
    · have h1y_hall : ∀ n : ℕ,
          1 / 4 ≤ Int.fract ((2 ^ n : ℝ) * (1 - y)) ∧
            Int.fract ((2 ^ n : ℝ) * (1 - y)) ≤ 3 / 4 := by
        intro n
        obtain ⟨hlo, hhi⟩ := hall n
        have hne0 : Int.fract (((2 ^ n : ℕ) : ℝ) * y) ≠ 0 := by
          push_cast
          linarith
        have hrew := fract_natCast_mul_one_sub (c := 2 ^ n) (y := y) hne0
        push_cast at hrew
        rw [hrew]
        exact ⟨by linarith, by linarith⟩
      have h1y := eq_one_third_of_fract_two_pow_mem_Icc (by linarith) (by linarith) h1y_hall
      exact hy23 (by linarith)
  obtain ⟨n, hn⟩ := hex
  have hfract_rad : Int.fract (((2 ^ n : ℕ) : ℝ) * y) < Real.sqrt (3 / (absDiscr 10 : ℝ)) ∨
      1 - Real.sqrt (3 / (absDiscr 10 : ℝ)) < Int.fract (((2 ^ n : ℕ) : ℝ) * y) := by
    push_cast
    rcases hn with h1 | h2
    · exact Or.inl (h1.trans hquarter_lt)
    · exact Or.inr (by linarith)
  obtain ⟨c', hc'_dvd, _, j', hj'c', hcop', hy_mem⟩ :=
    exists_mem_projectedInterval_of_fract_lt hsf10 (pow_pos (by norm_num) n) hy0 hy1 hfract_rad
  obtain ⟨m, hm_le, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hc'_dvd
  exact ⟨m, j', hj'c', hcop', hy_mem⟩

private lemma div_ratCast_qa {a : ℚ} (ξ : QuadraticAlgebra ℚ a 0) (q : ℚ) :
    ξ / (q : QuadraticAlgebra ℚ a 0) = ⟨ξ.re / q, ξ.im / q⟩ := by
  by_cases hq : q = 0
  · subst hq
    rw [show ((0 : ℚ) : QuadraticAlgebra ℚ a 0) = 0 from rfl, div_zero]
    ext <;> simp
  · have h1 : (q : QuadraticAlgebra ℚ a 0) = ⟨q, 0⟩ := rfl
    rw [h1, div_def]
    ext <;> simp <;> field_simp [hq]

private lemma coordX_div_intCast_ten (ξ : QuadraticAlgebra ℚ (-(10 : ℚ)) 0) (z : ℤ) :
    coordX 10 (ξ / (z : _)) = coordX 10 ξ / (z : ℚ) := by
  have hz : ((z : ℤ) : QuadraticAlgebra ℚ (-(10 : ℚ)) 0) = ((z : ℚ) : _) := by norm_cast
  rw [hz, div_ratCast_qa]; simp [coordX_def]

private lemma coordY_div_intCast_ten (ξ : QuadraticAlgebra ℚ (-(10 : ℚ)) 0) (z : ℤ) :
    coordY 10 (ξ / (z : _)) = coordY 10 ξ / (z : ℚ) := by
  have hz : ((z : ℤ) : QuadraticAlgebra ℚ (-(10 : ℚ)) 0) = ((z : ℚ) : _) := by norm_cast
  rw [hz, div_ratCast_qa]; simp [coordY_def]

/-- Pointwise $\{2\}$-norm covering for $\xi = r / s + w / 3 \in \mathcal{F}$ in
$\mathbb{Q}(\sqrt{-10})$ with $s$ odd. -/
theorem exists_sNorm_ten_two_lt_one_of_coordY_eq_one_third
    {ξ : QuadraticAlgebra ℚ (-(10 : ℚ)) 0} {x y z : ℤ} (hz : z ≠ 0) (hz_odd : ¬ (2 : ℤ) ∣ z)
    (hξ : ξ = ((x : _) + (y : _) * intGen 10) / (z : _))
    (hfd : canonComplexEmbedding 10 ξ ∈ fundamentalDomain 10)
    (hy : coordY 10 ξ = 1 / 3) :
    ∃ α ∈ sIntSubring 10 {2}, sNorm 10 {2} (ξ - α) < 1 := by
  have hd4 : (-(10 : ℤ)) % 4 ≠ 1 := by decide
  have hw : intGen 10 = ω := intGen_of_neg_mod_four_ne_one hd4
  have hbounds := (canonComplexEmbedding_mem_fundamentalDomain_iff 10 ξ).mp hfd
  have hx0 : 0 ≤ coordX 10 ξ := hbounds.1
  have hx1 : coordX 10 ξ ≤ 1 := hbounds.2.1
  have hcast : ((x : ℤ) : QuadraticAlgebra ℚ (-(10 : ℚ)) 0) +
      ((y : ℤ) : _) * intGen 10 = (((x : ℚ) : _) + ((y : ℚ) : _) * intGen 10) := by norm_cast
  have hzQ : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hx_eq : coordX 10 ξ = (x : ℚ) / (z : ℚ) := by
    rw [hξ, coordX_div_intCast_ten, hcast, coordX_add_mul_intGen]
  have hy_eq : coordY 10 ξ = (y : ℚ) / (z : ℚ) := by
    rw [hξ, coordY_div_intCast_ten, hcast, coordY_add_mul_intGen]
  have hzy : 3 * y = z := by
    have hq : 3 * (y : ℚ) = (z : ℚ) := by
      have := hy_eq.symm.trans hy
      field_simp [hzQ] at this
      linarith
    exact_mod_cast hq
  have h2_mem : (2 : ℕ) ∈ sProdSubmonoid {2} :=
    mem_sProdSubmonoid_of_mem (Finset.mem_singleton_self 2) Nat.prime_two
  have h4_mem : (4 : ℕ) ∈ sProdSubmonoid {2} := by
    rw [show (4 : ℕ) = 2 * 2 from rfl]; exact mul_mem h2_mem h2_mem
  have hz_abs_ne : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hz_abs_odd : ¬ 2 ∣ z.natAbs := fun h ↦ hz_odd (Int.natCast_dvd.mpr h)
  have h9z_ne : 9 * z.natAbs ^ 2 ≠ 0 := by positivity
  have h9z_odd : ¬ 2 ∣ 9 * z.natAbs ^ 2 := by
    intro h2
    rcases Nat.prime_two.dvd_mul.mp h2 with h29 | h2z
    · omega
    · exact hz_abs_odd (Nat.prime_two.dvd_of_dvd_pow h2z)
  have h9z_strip : natStripPrimes {2} (9 * z.natAbs ^ 2) = 9 * z.natAbs ^ 2 :=
    natStripPrimes_eq_self_of_forall_not_dvd fun p hpS hp ↦ by
      rw [Finset.mem_singleton.mp hpS]; exact h9z_odd
  have hz_sq : ((z.natAbs : ℚ) ^ 2) = (z : ℚ) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
  have h_half_bound : ∀ (a : ℤ) (N : ℕ),
      (N : ℤ) = 18 * (x - a * z) ^ 2 + 5 * z ^ 2 →
      sNorm 10 {2} (ξ - (((2 * a : ℤ) : _) + (1 : _) * intGen 10) / ((2 : ℕ) : _)) =
        2 * (coordX 10 ξ - (a : ℚ)) ^ 2 + 5 / 9 := by
    intro a N hN
    have hNQ : (N : ℚ) = 18 * ((x : ℚ) - (a : ℚ) * (z : ℚ)) ^ 2 + 5 * (z : ℚ) ^ 2 := by
      exact_mod_cast hN
    let α : QuadraticAlgebra ℚ (-(10 : ℚ)) 0 :=
      (((2 * a : ℤ) : _) + (1 : _) * intGen 10) / ((2 : ℕ) : _)
    have hdiff : ξ - α =
        (((2 * (x - a * z) : ℤ) : _) + ((2 * y - z : ℤ) : _) * intGen 10) /
          (((2 * z : ℤ) : _)) := by
      have h2_rat : (2 : QuadraticAlgebra ℚ (-(10 : ℚ)) 0) = ((2 : ℚ) : _) := rfl
      have hz_rat : ((z : ℤ) : QuadraticAlgebra ℚ (-(10 : ℚ)) 0) = ((z : ℚ) : _) := by norm_cast
      have h2z_rat : (((2 * z : ℤ) : QuadraticAlgebra ℚ (-(10 : ℚ)) 0)) =
          (((2 * z : ℤ) : ℚ) : _) := by norm_cast
      dsimp [α]
      rw [hξ, h2_rat, hz_rat, h2z_rat, div_ratCast_qa, div_ratCast_qa, div_ratCast_qa]
      ext <;> simp [hw] <;> field_simp [hzQ]
    have hnorm : Algebra.norm ℚ (ξ - α) = ((N : ℚ) / (((2 * (9 * z.natAbs ^ 2) : ℕ) : ℚ))) := by
      have h2z_rat : (((2 * z : ℤ) : QuadraticAlgebra ℚ (-(10 : ℚ)) 0)) =
          (((2 * z : ℤ) : ℚ) : _) := by norm_cast
      rw [hdiff, h2z_rat, div_ratCast_qa, norm_eq_re_sq_add_im_sq]
      simp only [re_add, im_add, re_mul, im_mul, re_intCast, im_intCast, hw, re_omega, im_omega]
      push_cast
      rw [hNQ, hz_sq]
      have hnum_rel : 9 * ((2 * (x - a * z)) ^ 2 + 10 * (2 * y - z) ^ 2) =
          2 * (18 * (x - a * z) ^ 2 + 5 * z ^ 2) := by
        rw [← hzy]; ring
      have hlin : 9 * ((2 * ((x : ℚ) - (a : ℚ) * (z : ℚ))) ^ 2 + 10 * (2 * (y : ℚ) - (z : ℚ)) ^ 2) =
          2 * (18 * ((x : ℚ) - (a : ℚ) * (z : ℚ)) ^ 2 + 5 * (z : ℚ) ^ 2) := by
        exact_mod_cast hnum_rel
      have hnum_expand :
          ((2 * ((x : ℚ) - (a : ℚ) * (z : ℚ)) + ((2 * (y : ℚ) - (z : ℚ)) * 0 + -10 * 0 * 1)) /
              (2 * (z : ℚ))) ^ 2 +
            10 * ((0 + ((2 * (y : ℚ) - (z : ℚ)) * 1 + 0 * 0 + 0 * 0 * 1)) /
              (2 * (z : ℚ))) ^ 2 =
          ((2 * ((x : ℚ) - (a : ℚ) * (z : ℚ))) ^ 2 + 10 * (2 * (y : ℚ) - (z : ℚ)) ^ 2) /
            (4 * (z : ℚ) ^ 2) := by
        ring
      rw [hnum_expand]
      have hlin' : (2 * ((x : ℚ) - (a : ℚ) * (z : ℚ))) ^ 2 + 10 * (2 * (y : ℚ) - (z : ℚ)) ^ 2 =
          2 * (18 * ((x : ℚ) - (a : ℚ) * (z : ℚ)) ^ 2 + 5 * (z : ℚ) ^ 2) / 9 := by
        linarith
      rw [hlin']
      field_simp [hzQ]
      ring
    have hN_odd : ¬ 2 ∣ N := by
      intro h2N
      have h2Z : (2 : ℤ) ∣ 18 * (x - a * z) ^ 2 + 5 * z ^ 2 := by
        rw [← hN]; exact Int.natCast_dvd_natCast.mpr h2N
      have h2z2 : (2 : ℤ) ∣ z ^ 2 := by
        have hsub : (2 : ℤ) ∣ 5 * z ^ 2 - 4 * z ^ 2 :=
          dvd_sub ((dvd_add_right ⟨9 * (x - a * z) ^ 2, by ring⟩).mp h2Z) ⟨2 * z ^ 2, by ring⟩
        rwa [show 5 * z ^ 2 - 4 * z ^ 2 = z ^ 2 by ring] at hsub
      exact hz_odd ((Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2z2)
    have hN_strip : natStripPrimes {2} N = N :=
      natStripPrimes_eq_self_of_forall_not_dvd fun p hpS hp ↦ by
        rw [Finset.mem_singleton.mp hpS]; exact hN_odd
    have hden_ne : 2 * (9 * z.natAbs ^ 2) ≠ 0 := by positivity
    rw [sNorm_def, hnorm, ratStripPrimes_div_natCast {2} N hden_ne, hN_strip, natStripPrimes_mul,
      natStripPrimes_of_prime_mem Nat.prime_two (Finset.mem_singleton_self 2), one_mul, h9z_strip]
    push_cast
    rw [hNQ, hz_sq, hx_eq]
    field_simp [hzQ]
    ring
  by_cases hr1 : coordX 10 ξ ≤ 2 / 5
  · refine ⟨(((0 : ℤ) : _) + (1 : _) * intGen 10) / ((2 : ℕ) : _),
      ⟨0, 1, 2, h2_mem, rfl⟩, ?_⟩
    have hnn : 0 ≤ 18 * (x - 0 * z) ^ 2 + 5 * z ^ 2 := by positivity
    have hb := h_half_bound 0 (18 * (x - 0 * z) ^ 2 + 5 * z ^ 2).toNat
      (Int.toNat_of_nonneg hnn)
    simp only [mul_zero, Int.cast_zero, sub_zero] at hb
    rw [Int.cast_zero, hb]
    nlinarith [sq_nonneg (coordX 10 ξ)]
  · push Not at hr1
    by_cases hr2 : 3 / 5 ≤ coordX 10 ξ
    · refine ⟨(((2 : ℤ) : _) + (1 : _) * intGen 10) / ((2 : ℕ) : _),
        ⟨2, 1, 2, h2_mem, rfl⟩, ?_⟩
      have hnn : 0 ≤ 18 * (x - 1 * z) ^ 2 + 5 * z ^ 2 := by positivity
      have hb := h_half_bound 1 (18 * (x - 1 * z) ^ 2 + 5 * z ^ 2).toNat
        (Int.toNat_of_nonneg hnn)
      simp only [mul_one, Int.cast_one] at hb
      rw [hb]
      nlinarith [sq_nonneg (coordX 10 ξ - 1)]
    · push Not at hr2
      refine ⟨(((2 : ℤ) : _) + (1 : _) * intGen 10) / ((4 : ℕ) : _),
        ⟨2, 1, 4, h4_mem, rfl⟩, ?_⟩
      let α : QuadraticAlgebra ℚ (-(10 : ℚ)) 0 :=
        (((2 : ℤ) : _) + (1 : _) * intGen 10) / ((4 : ℕ) : _)
      have hdiff : ξ - α =
          (((2 * (2 * x - z) : ℤ) : _) + ((4 * y - z : ℤ) : _) * intGen 10) /
            (((4 * z : ℤ) : _)) := by
        have h4_rat : (4 : QuadraticAlgebra ℚ (-(10 : ℚ)) 0) = ((4 : ℚ) : _) := rfl
        have hz_rat : ((z : ℤ) : QuadraticAlgebra ℚ (-(10 : ℚ)) 0) = ((z : ℚ) : _) := by norm_cast
        have h4z_rat : (((4 * z : ℤ) : QuadraticAlgebra ℚ (-(10 : ℚ)) 0)) =
            (((4 * z : ℤ) : ℚ) : _) := by norm_cast
        dsimp [α]
        rw [hξ, h4_rat, hz_rat, h4z_rat, div_ratCast_qa, div_ratCast_qa, div_ratCast_qa]
        ext <;> simp [hw] <;> field_simp [hzQ]; ring
      have hnn : 0 ≤ 18 * (2 * x - z) ^ 2 + 5 * z ^ 2 := by positivity
      let M : ℕ := (18 * (2 * x - z) ^ 2 + 5 * z ^ 2).toNat
      have hM : (M : ℤ) = 18 * (2 * x - z) ^ 2 + 5 * z ^ 2 := Int.toNat_of_nonneg hnn
      have hMQ : (M : ℚ) = 18 * (2 * (x : ℚ) - (z : ℚ)) ^ 2 + 5 * (z : ℚ) ^ 2 := by
        exact_mod_cast hM
      have hnorm : Algebra.norm ℚ (ξ - α) = (M : ℚ) / (((8 * (9 * z.natAbs ^ 2) : ℕ) : ℚ)) := by
        have h4z_rat : (((4 * z : ℤ) : QuadraticAlgebra ℚ (-(10 : ℚ)) 0)) =
            (((4 * z : ℤ) : ℚ) : _) := by norm_cast
        rw [hdiff, h4z_rat, div_ratCast_qa, norm_eq_re_sq_add_im_sq]
        simp only [re_add, im_add, re_mul, im_mul, re_intCast, im_intCast, hw, re_omega, im_omega]
        push_cast
        rw [hMQ, hz_sq]
        have hnum_rel : 9 * ((2 * (2 * x - z)) ^ 2 + 10 * (4 * y - z) ^ 2) =
            2 * (18 * (2 * x - z) ^ 2 + 5 * z ^ 2) := by
          rw [← hzy]; ring
        have hlin : 9 * ((2 * (2 * (x : ℚ) - (z : ℚ))) ^ 2 + 10 * (4 * (y : ℚ) - (z : ℚ)) ^ 2) =
            2 * (18 * (2 * (x : ℚ) - (z : ℚ)) ^ 2 + 5 * (z : ℚ) ^ 2) := by
          exact_mod_cast hnum_rel
        have hnum_expand :
            ((2 * (2 * (x : ℚ) - (z : ℚ)) + ((4 * (y : ℚ) - (z : ℚ)) * 0 + -10 * 0 * 1)) /
                (4 * (z : ℚ))) ^ 2 +
              10 * ((0 + ((4 * (y : ℚ) - (z : ℚ)) * 1 + 0 * 0 + 0 * 0 * 1)) /
                (4 * (z : ℚ))) ^ 2 =
            ((2 * (2 * (x : ℚ) - (z : ℚ))) ^ 2 + 10 * (4 * (y : ℚ) - (z : ℚ)) ^ 2) /
              (16 * (z : ℚ) ^ 2) := by
          ring
        rw [hnum_expand]
        have hlin' : (2 * (2 * (x : ℚ) - (z : ℚ))) ^ 2 + 10 * (4 * (y : ℚ) - (z : ℚ)) ^ 2 =
            2 * (18 * (2 * (x : ℚ) - (z : ℚ)) ^ 2 + 5 * (z : ℚ) ^ 2) / 9 := by
          linarith
        rw [hlin']
        field_simp [hzQ]
        ring
      have hM_odd : ¬ 2 ∣ M := by
        intro h2M
        have h2Z : (2 : ℤ) ∣ 18 * (2 * x - z) ^ 2 + 5 * z ^ 2 := by
          rw [← hM]; exact Int.natCast_dvd_natCast.mpr h2M
        have h2z2 : (2 : ℤ) ∣ z ^ 2 := by
          have hsub : (2 : ℤ) ∣ 5 * z ^ 2 - 4 * z ^ 2 :=
            dvd_sub ((dvd_add_right ⟨9 * (2 * x - z) ^ 2, by ring⟩).mp h2Z) ⟨2 * z ^ 2, by ring⟩
          rwa [show 5 * z ^ 2 - 4 * z ^ 2 = z ^ 2 by ring] at hsub
        exact hz_odd ((Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2z2)
      have hM_strip : natStripPrimes {2} M = M :=
        natStripPrimes_eq_self_of_forall_not_dvd fun p hpS hp ↦ by
          rw [Finset.mem_singleton.mp hpS]; exact hM_odd
      have h8_strip : natStripPrimes {2} 8 = 1 := by
        rw [show (8 : ℕ) = 2 ^ 3 from rfl, natStripPrimes_pow,
          natStripPrimes_of_prime_mem Nat.prime_two (Finset.mem_singleton_self 2), one_pow]
      have hden_ne : 8 * (9 * z.natAbs ^ 2) ≠ 0 := by positivity
      have hsNorm_eq : sNorm 10 {2} (ξ - α) = 8 * (1 / 2 - coordX 10 ξ) ^ 2 + 5 / 9 := by
        rw [sNorm_def, hnorm, ratStripPrimes_div_natCast {2} M hden_ne, hM_strip,
          natStripPrimes_mul, h8_strip, one_mul, h9z_strip]
        push_cast
        rw [hMQ, hz_sq, hx_eq]
        field_simp [hzQ]
        ring
      rw [hsNorm_eq]
      nlinarith [sq_nonneg (1 / 2 - coordX 10 ξ)]

/-- Pointwise $\{2\}$-norm covering for $\xi = r / s + 2 w / 3 \in \mathcal{F}$ in
$\mathbb{Q}(\sqrt{-10})$ with $s$ odd, obtained by doubling $\xi$ and translating into
$\mathcal{F}$. -/
theorem exists_sNorm_ten_two_lt_one_of_coordY_eq_two_thirds
    {ξ : QuadraticAlgebra ℚ (-(10 : ℚ)) 0} {x y z : ℤ} (hz : z ≠ 0) (hz_odd : ¬ (2 : ℤ) ∣ z)
    (hξ : ξ = ((x : _) + (y : _) * intGen 10) / (z : _))
    (hfd : canonComplexEmbedding 10 ξ ∈ fundamentalDomain 10)
    (hy : coordY 10 ξ = 2 / 3) :
    ∃ α ∈ sIntSubring 10 {2}, sNorm 10 {2} (ξ - α) < 1 := by
  have hd4 : (-(10 : ℤ)) % 4 ≠ 1 := by decide
  have hw : intGen 10 = ω := intGen_of_neg_mod_four_ne_one hd4
  have hbounds := (canonComplexEmbedding_mem_fundamentalDomain_iff 10 ξ).mp hfd
  have hx0 : 0 ≤ coordX 10 ξ := hbounds.1
  have hx1 : coordX 10 ξ ≤ 1 := hbounds.2.1
  have h2_mem : (2 : ℕ) ∈ sProdSubmonoid {2} :=
    mem_sProdSubmonoid_of_mem (Finset.mem_singleton_self 2) Nat.prime_two
  let a₀ : ℤ := if coordX 10 ξ ≤ 1 / 2 then 0 else 1
  let δ : QuadraticAlgebra ℚ (-(10 : ℚ)) 0 := (a₀ : _) + (1 : _) * intGen 10
  let ξ' : QuadraticAlgebra ℚ (-(10 : ℚ)) 0 := ((2 : ℕ) : _) * ξ - δ
  have hcast_δ : δ = ((a₀ : ℚ) : _) + ((1 : ℚ) : _) * intGen 10 := by dsimp [δ]; norm_cast
  have hξ'_rat : ξ' = ((2 : ℚ) : _) * ξ - δ := by dsimp [ξ']; norm_cast
  have hx'_coord : coordX 10 ξ' = 2 * coordX 10 ξ - (a₀ : ℚ) := by
    rw [hξ'_rat, coordX_sub, coordX_ratCast_mul, hcast_δ, coordX_add_mul_intGen]
  have hy'_coord : coordY 10 ξ' = 1 / 3 := by
    rw [hξ'_rat, coordY_sub, coordY_ratCast_mul, hcast_δ, coordY_add_mul_intGen, hy]; ring
  have hfd' : canonComplexEmbedding 10 ξ' ∈ fundamentalDomain 10 := by
    rw [canonComplexEmbedding_mem_fundamentalDomain_iff]
    refine ⟨?_, ?_, by linarith [hy'_coord], by linarith [hy'_coord]⟩
    · dsimp [a₀] at hx'_coord
      split_ifs at hx'_coord with hle <;> push_cast at hx'_coord <;> linarith
    · dsimp [a₀] at hx'_coord
      split_ifs at hx'_coord with hle <;> push_cast at hx'_coord <;> linarith
  have hzQ : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hξ'_eq :
      ξ' = (((2 * x - a₀ * z : ℤ) : _) + ((2 * y - z : ℤ) : _) * intGen 10) / (z : _) := by
    have hz_rat : ((z : ℤ) : QuadraticAlgebra ℚ (-(10 : ℚ)) 0) = ((z : ℚ) : _) := by norm_cast
    dsimp [ξ', δ]
    rw [hξ, hz_rat, div_ratCast_qa, div_ratCast_qa]
    ext <;> simp [hw] <;> field_simp [hzQ]
  obtain ⟨α', hα'_mem, hlt'⟩ :=
    exists_sNorm_ten_two_lt_one_of_coordY_eq_one_third hz hz_odd hξ'_eq hfd' hy'_coord
  have hδ_mem : δ ∈ sIntSubring 10 {2} :=
    add_mem (intCast_mem_sIntSubring 10 {2} a₀)
      (mul_mem (intCast_mem_sIntSubring 10 {2} 1) (intGen_mem_sIntSubring 10 {2}))
  refine ⟨(δ + α') / ((2 : ℕ) : _), div_mem_sIntSubring (add_mem hδ_mem hα'_mem) h2_mem, ?_⟩
  have hmul_eq : ((2 : ℕ) : QuadraticAlgebra ℚ (-(10 : ℚ)) 0) *
      (ξ - (δ + α') / ((2 : ℕ) : _)) = ξ' - α' := by
    have h2_rat : (2 : QuadraticAlgebra ℚ (-(10 : ℚ)) 0) = ((2 : ℚ) : _) := rfl
    dsimp [ξ']
    rw [h2_rat, div_ratCast_qa]
    ext <;> (simp; ring)
  have hsNorm_eq : sNorm 10 {2} (ξ - (δ + α') / ((2 : ℕ) : _)) = sNorm 10 {2} (ξ' - α') := by
    calc sNorm 10 {2} (ξ - (δ + α') / ((2 : ℕ) : _))
        = sNorm 10 {2} ((2 : ℕ) : _) * sNorm 10 {2} (ξ - (δ + α') / ((2 : ℕ) : _)) := by
          rw [sNorm_natCast_of_mem_sProdSubmonoid (d := 10) h2_mem, one_mul]
      _ = sNorm 10 {2} (((2 : ℕ) : _) * (ξ - (δ + α') / ((2 : ℕ) : _))) :=
          (sNorm_mul 10 {2} _ _).symm
      _ = sNorm 10 {2} (ξ' - α') := by rw [hmul_eq]
  rwa [hsNorm_eq]

private lemma exists_fundamentalDomain_reduced_repr {d : ℕ} [NeZero d] (S : Finset ℕ)
    (ξ : QuadraticAlgebra ℚ (-(d : ℚ)) 0) :
    ∃ (x₂ y₂ : ℤ) (z₀ : ℕ), 0 < z₀ ∧
      (∀ q ∈ S, q.Prime → ¬ (q : ℤ) ∣ (z₀ : ℤ)) ∧
      ∃ ξ₂ : QuadraticAlgebra ℚ (-(d : ℚ)) 0,
        canonComplexEmbedding d ξ₂ ∈ fundamentalDomain d ∧
        ξ₂ = ((x₂ : _) + (y₂ : _) * intGen d) / ((z₀ : ℤ) : _) ∧
        (∀ α ∈ sIntSubring d S, sNorm d S (ξ₂ - α) < 1 →
          ∃ β ∈ sIntSubring d S, sNorm d S (ξ - β) < 1) := by
  let x := coordX d ξ
  let y := coordY d ξ
  obtain ⟨x₁, y₁, m, hm_pos, hξ⟩ : ∃ (x₁ y₁ : ℤ) (m : ℕ), 0 < m ∧
      ξ = ((x₁ : _) + (y₁ : _) * intGen d) / (m : _) := by
    refine ⟨x.num * y.den, y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos, ?_⟩
    have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    have hm0 : ((x.den * y.den : ℕ) : QuadraticAlgebra ℚ (-(d : ℚ)) 0) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_pos x.den_pos y.den_pos).ne'
    have hx : ((x.num * y.den : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) = x := by
      calc ((x.num * y.den : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ)
          = ((x.num : ℚ) / (x.den : ℚ)) * ((y.den : ℚ) / (y.den : ℚ)) := by
            push_cast; rw [div_mul_div_comm]
        _ = x := by rw [div_self hy0, mul_one, Rat.num_div_den]
    have hy : ((y.num * x.den : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) = y := by
      calc ((y.num * x.den : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ)
          = ((y.num : ℚ) / (y.den : ℚ)) * ((x.den : ℚ) / (x.den : ℚ)) := by
            push_cast; rw [mul_comm (x.den : ℚ), div_mul_div_comm]
        _ = y := by rw [div_self hx0, mul_one, Rat.num_div_den]
    conv_lhs =>
      rw [eq_coordX_add_coordY_mul_intGen d ξ]
      change ((x : ℚ) : QuadraticAlgebra ℚ (-(d : ℚ)) 0) + (y : _) * intGen d
      rw [← hx, ← hy]
    push_cast; field_simp [hm0]
  obtain ⟨u, hu, hm_eq, hz₀S⟩ :=
    exists_eq_natStripPrimes_mul_mem_sProdSubmonoid (S := S) hm_pos.ne'
  set z₀ := natStripPrimes S m
  have hz₀_pos : 0 < z₀ := natStripPrimes_pos hm_pos
  have hu0 : ((u : ℕ) : QuadraticAlgebra ℚ (-(d : ℚ)) 0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_zero_of_mem_sProdSubmonoid hu)
  have hz₀Z : ((z₀ : ℤ) : QuadraticAlgebra ℚ (-(d : ℚ)) 0) ≠ 0 :=
    Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr hz₀_pos.ne')
  set ξ₁ : QuadraticAlgebra ℚ (-(d : ℚ)) 0 := (u : _) * ξ with hξ₁_def
  have hξ₁ : ξ₁ = ((x₁ : _) + (y₁ : _) * intGen d) / ((z₀ : ℤ) : _) := by
    rw [hξ₁_def, hξ, hm_eq, Nat.cast_mul,
      mul_comm _ ((u : ℕ) : QuadraticAlgebra ℚ (-(d : ℚ)) 0),
      ← mul_div_assoc, mul_div_mul_left _ _ hu0]
    push_cast; rfl
  obtain ⟨p_a, p_b, hξ₂_mem⟩ := exists_sub_int_mem_fundamentalDomain d ξ₁
  set δ : QuadraticAlgebra ℚ (-(d : ℚ)) 0 := (p_a : _) + (p_b : _) * intGen d with hδ_def
  set ξ₂ : QuadraticAlgebra ℚ (-(d : ℚ)) 0 := ξ₁ - δ with hξ₂_def
  have hξ₂ : ξ₂ =
      (((x₁ - (z₀ : ℤ) * p_a : ℤ) : _) + (((y₁ - (z₀ : ℤ) * p_b : ℤ) : _) * intGen d)) /
        ((z₀ : ℤ) : _) := by
    rw [hξ₂_def, hξ₁, hδ_def, div_sub' hz₀Z]; congr 1; push_cast; ring
  have hzS_int : ∀ q ∈ S, q.Prime → ¬ (q : ℤ) ∣ (z₀ : ℤ) :=
    fun q hqS hq hpz ↦ hz₀S q hqS hq (Int.natCast_dvd_natCast.mp hpz)
  have hδ_mem : δ ∈ sIntSubring d S :=
    add_mem (intCast_mem_sIntSubring d S p_a)
      (mul_mem (intCast_mem_sIntSubring d S p_b) (intGen_mem_sIntSubring d S))
  refine ⟨x₁ - (z₀ : ℤ) * p_a, y₁ - (z₀ : ℤ) * p_b, z₀, hz₀_pos, hzS_int,
    ξ₂, hξ₂_mem, hξ₂, fun α hα_mem hsNorm_ξ₂ ↦ ?_⟩
  refine ⟨(δ + α) / (u : _), div_mem_sIntSubring (add_mem hδ_mem hα_mem) hu, ?_⟩
  have hu_mul : (u : QuadraticAlgebra ℚ (-(d : ℚ)) 0) * (ξ - (δ + α) / (u : _)) = ξ₂ - α := by
    rw [mul_sub, mul_div_cancel₀ _ hu0, hξ₂_def, hξ₁_def]
    ring
  have hsNorm_eq : sNorm d S (ξ - (δ + α) / (u : _)) = sNorm d S (ξ₂ - α) := by
    calc sNorm d S (ξ - (δ + α) / (u : _))
        = sNorm d S (u : _) * sNorm d S (ξ - (δ + α) / (u : _)) := by
          rw [sNorm_natCast_of_mem_sProdSubmonoid hu, one_mul]
      _ = sNorm d S ((u : _) * (ξ - (δ + α) / (u : _))) := (sNorm_mul d S _ _).symm
      _ = sNorm d S (ξ₂ - α) := by rw [hu_mul]
  rwa [hsNorm_eq]

/-- $\mathbb{Q}(\sqrt{-10})$ is $\{2\}$-norm-Euclidean. -/
theorem isSNormEuclidean_ten_two : IsSNormEuclidean 10 {2} := by
  have hsf10 : Squarefree 10 :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 2 5)).mpr
      ⟨Nat.prime_two.squarefree, (by decide : Nat.Prime 5).squarefree⟩
  rw [isSNormEuclidean_iff]
  intro ξ
  obtain ⟨x₂, y₂, z₀, hz₀_pos, hzS_int, ξ₂, hξ₂_mem, hξ₂, hlift⟩ :=
    exists_fundamentalDomain_reduced_repr {2} ξ
  have hz_odd : ¬ (2 : ℤ) ∣ (z₀ : ℤ) := hzS_int 2 (Finset.mem_singleton_self 2) Nat.prime_two
  have hbounds := (canonComplexEmbedding_mem_fundamentalDomain_iff 10 ξ₂).mp hξ₂_mem
  have hξ₂_cov : ∃ α ∈ sIntSubring 10 {2}, sNorm 10 {2} (ξ₂ - α) < 1 := by
    by_cases hy13 : coordY 10 ξ₂ = 1 / 3
    · exact exists_sNorm_ten_two_lt_one_of_coordY_eq_one_third
        (Int.natCast_ne_zero.mpr hz₀_pos.ne') hz_odd hξ₂ hξ₂_mem hy13
    · by_cases hy23 : coordY 10 ξ₂ = 2 / 3
      · exact exists_sNorm_ten_two_lt_one_of_coordY_eq_two_thirds
          (Int.natCast_ne_zero.mpr hz₀_pos.ne') hz_odd hξ₂ hξ₂_mem hy23
      · have hy0R : (0 : ℝ) ≤ (coordY 10 ξ₂ : ℝ) := by exact_mod_cast hbounds.2.2.1
        have hy1R : (coordY 10 ξ₂ : ℝ) ≤ 1 := by exact_mod_cast hbounds.2.2.2
        have hy13R : (coordY 10 ξ₂ : ℝ) ≠ 1 / 3 := fun h ↦
          hy13 (Rat.cast_injective (h.trans (by norm_num)))
        have hy23R : (coordY 10 ξ₂ : ℝ) ≠ 2 / 3 := fun h ↦
          hy23 (Rat.cast_injective (h.trans (by norm_num)))
        obtain ⟨n, j, hjk, _, hy_int⟩ :=
          projectedInterval_ten_two_covers_punctured_unitInterval hy0R hy1R hy13R hy23R
        exact exists_sNorm_lt_one_of_coordY_mem_projectedInterval hsf10
          (pow_mem_sProdSubmonoid (Finset.mem_singleton_self 2) Nat.prime_two n) hjk
          (Int.natCast_ne_zero.mpr hz₀_pos.ne') hzS_int hξ₂ hξ₂_mem hy_int
  obtain ⟨α, hα_mem, hsNorm_ξ₂⟩ := hξ₂_cov
  exact hlift α hα_mem hsNorm_ξ₂

/-! ### Proposition 2: $\mathbb{Q}(\sqrt{-15})$ is $S$-norm-Euclidean -/

private lemma odd_prime_pow_two_mul_add_one {p : ℕ} (hp_odd : p % 2 = 1) (n : ℕ) :
    ∃ k : ℕ, p ^ n = 2 * k + 1 := by
  have hpow_odd : p ^ n % 2 = 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Nat.mul_mod, ih, hp_odd]
  exact ⟨p ^ n / 2, by omega⟩

private lemma eq_half_of_fract_odd_prime_pow_mem_Icc {p : ℕ} (hp_odd : p % 2 = 1)
    (hp_gt1 : 1 < p) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (hstep : (p : ℝ) * (1 / 2 - ε) ≤ 1 / 2) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (h : ∀ n : ℕ,
      ε ≤ Int.fract ((p ^ n : ℝ) * y) ∧ Int.fract ((p ^ n : ℝ) * y) ≤ 1 - ε) :
    y = 1 / 2 := by
  have hind : ∀ n : ℕ, |2 * (p ^ n : ℝ) * y - (p ^ n : ℝ)| ≤ 1 - 2 * ε := by
    intro n
    induction n with
    | zero =>
      obtain ⟨hlo, hhi⟩ := h 0
      simp only [pow_zero, one_mul] at hlo hhi ⊢
      have hy_ne1 : y ≠ 1 := by
        rintro rfl
        rw [Int.fract_one] at hlo
        linarith
      have hfr : Int.fract y = y := Int.fract_eq_self.mpr ⟨hy0, lt_of_le_of_ne hy1 hy_ne1⟩
      rw [hfr] at hlo hhi
      rw [abs_le]
      constructor <;> linarith
    | succ n ih =>
      obtain ⟨hlo, hhi⟩ := h (n + 1)
      obtain ⟨k, hk⟩ := odd_prime_pow_two_mul_add_one hp_odd (n + 1)
      have hkR : (p ^ (n + 1) : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
      let u : ℝ := (p ^ (n + 1) : ℝ) * y - (k : ℝ)
      have hu_rel : 2 * u - 1 = 2 * (p ^ (n + 1) : ℝ) * y - (p ^ (n + 1) : ℝ) := by
        dsimp [u]; rw [hkR]; ring
      have hpR_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      have hpow_step : 2 * (p ^ (n + 1) : ℝ) * y - (p ^ (n + 1) : ℝ) =
          (p : ℝ) * (2 * (p ^ n : ℝ) * y - (p ^ n : ℝ)) := by
        rw [pow_succ']; ring
      have hδ_abs : |2 * (p ^ (n + 1) : ℝ) * y - (p ^ (n + 1) : ℝ)| ≤ 1 := by
        rw [hpow_step, abs_mul, abs_of_pos hpR_pos]
        have hmul := mul_le_mul_of_nonneg_left ih hpR_pos.le
        have hrhs : (p : ℝ) * (1 - 2 * ε) = 2 * ((p : ℝ) * (1 / 2 - ε)) := by ring
        linarith
      have hu_bounds : 0 ≤ u ∧ u ≤ 1 := by
        rw [← hu_rel, abs_le] at hδ_abs
        constructor <;> linarith
      have hfr_u : Int.fract u = Int.fract ((p ^ (n + 1) : ℝ) * y) :=
        fract_sub_natCast_eq _ k
      have hu_ne1 : u ≠ 1 := by
        intro hu1
        rw [hu1, Int.fract_one] at hfr_u
        linarith
      have hfr_eq : Int.fract u = u :=
        Int.fract_eq_self.mpr ⟨hu_bounds.1, lt_of_le_of_ne hu_bounds.2 hu_ne1⟩
      rw [← hu_rel, abs_le]
      constructor <;> linarith [hfr_u, hfr_eq]
  have hbound : ∀ n : ℕ, (p ^ n : ℝ) * |2 * y - 1| ≤ 1 - 2 * ε := by
    intro n
    have h1 := hind n
    have hfac : 2 * (p ^ n : ℝ) * y - (p ^ n : ℝ) = (p ^ n : ℝ) * (2 * y - 1) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by positivity)] at h1
    exact h1
  by_contra hne
  have hpos : 0 < |2 * y - 1| := abs_pos.mpr (sub_ne_zero.mpr fun h1 ↦ hne (by linarith))
  have h1_sub_nn : 0 ≤ 1 - 2 * ε := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 - 2 * ε) / |2 * y - 1|)
  have hn_lt_pow : (n : ℝ) < (p ^ n : ℝ) := by
    exact_mod_cast Nat.lt_pow_self hp_gt1
  have h1 : 1 - 2 * ε < (n : ℝ) * |2 * y - 1| := (div_lt_iff₀ hpos).mp hn
  have h2 : (n : ℝ) * |2 * y - 1| < (p ^ n : ℝ) * |2 * y - 1| :=
    mul_lt_mul_of_pos_right hn_lt_pow hpos
  linarith [hbound n]

private lemma projectedInterval_fifteen_punctured_unitInterval {p : ℕ} (hp : p.Prime)
    (hp_odd : p % 2 = 1) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (hstep : (p : ℝ) * (1 / 2 - ε) ≤ 1 / 2)
    (hε_rad : ε < Real.sqrt (3 / (absDiscr 15 : ℝ)))
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hy_half : y ≠ 1 / 2) :
    ∃ n : ℕ, ∃ j ≤ p ^ n, j.Coprime (p ^ n) ∧ y ∈ projectedInterval 15 j (p ^ n) := by
  have hsf15 : Squarefree 15 :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr
      ⟨Nat.prime_three.squarefree, (by decide : Nat.Prime 5).squarefree⟩
  have hex : ∃ n : ℕ,
      Int.fract ((p ^ n : ℝ) * y) < ε ∨ 1 - ε < Int.fract ((p ^ n : ℝ) * y) := by
    by_contra hall
    push Not at hall
    exact hy_half (eq_half_of_fract_odd_prime_pow_mem_Icc hp_odd hp.one_lt hε0 hε_half hstep
      hy0 hy1 hall)
  obtain ⟨n, hn⟩ := hex
  have hfract_rad : Int.fract (((p ^ n : ℕ) : ℝ) * y) < Real.sqrt (3 / (absDiscr 15 : ℝ)) ∨
      1 - Real.sqrt (3 / (absDiscr 15 : ℝ)) < Int.fract (((p ^ n : ℕ) : ℝ) * y) := by
    push_cast
    rcases hn with h1 | h2
    · exact Or.inl (h1.trans hε_rad)
    · exact Or.inr (by linarith)
  obtain ⟨c', hc'_dvd, _, j', hj'c', hcop', hy_mem⟩ :=
    exists_mem_projectedInterval_of_fract_lt hsf15 (pow_pos hp.pos n) hy0 hy1 hfract_rad
  obtain ⟨m, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hc'_dvd
  exact ⟨m, j', hj'c', hcop', hy_mem⟩

/-- Covering of $[0, 1] \setminus \{1 / 2\}$ by the $3$-adic projected intervals $I_j^{3^n}$ for
$K = \mathbb{Q}(\sqrt{-15})$. -/
theorem projectedInterval_fifteen_three_covers_punctured_unitInterval {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hy_half : y ≠ 1 / 2) :
    ∃ n : ℕ, ∃ j ≤ 3 ^ n, j.Coprime (3 ^ n) ∧ y ∈ projectedInterval 15 j (3 ^ n) := by
  have hD15 : (absDiscr 15 : ℝ) = 15 := by
    have : absDiscr 15 = 15 := absDiscr_of_neg_mod_four_eq_one (by decide)
    exact_mod_cast this
  have hrad : (1 / 3 : ℝ) < Real.sqrt (3 / (absDiscr 15 : ℝ)) := by
    rw [hD15]
    have h1 : (1 / 3 : ℝ) ^ 2 < 3 / 15 := by norm_num
    have h2 := Real.sqrt_lt_sqrt (by positivity) h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  exact projectedInterval_fifteen_punctured_unitInterval Nat.prime_three (by decide)
    (by norm_num) (by norm_num) (by norm_num) hrad hy0 hy1 hy_half

/-- Covering of $[0, 1] \setminus \{1 / 2\}$ by the $5$-adic projected intervals $I_j^{5^n}$ for
$K = \mathbb{Q}(\sqrt{-15})$. -/
theorem projectedInterval_fifteen_five_covers_punctured_unitInterval {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hy_half : y ≠ 1 / 2) :
    ∃ n : ℕ, ∃ j ≤ 5 ^ n, j.Coprime (5 ^ n) ∧ y ∈ projectedInterval 15 j (5 ^ n) := by
  have hD15 : (absDiscr 15 : ℝ) = 15 := by
    have : absDiscr 15 = 15 := absDiscr_of_neg_mod_four_eq_one (by decide)
    exact_mod_cast this
  have hrad : (2 / 5 : ℝ) < Real.sqrt (3 / (absDiscr 15 : ℝ)) := by
    rw [hD15]
    have h1 : (2 / 5 : ℝ) ^ 2 < 3 / 15 := by norm_num
    have h2 := Real.sqrt_lt_sqrt (by positivity) h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  exact projectedInterval_fifteen_punctured_unitInterval Nat.prime_five (by decide)
    (by norm_num) (by norm_num) (by norm_num) hrad hy0 hy1 hy_half

/-- Pointwise $\{p\}$-norm covering ($p \in \{3, 5\}$) for $\xi = r / s + w / 2 \in \mathcal{F}$ in
$\mathbb{Q}(\sqrt{-15})$ with $\gcd(p, s) = 1$. -/
theorem exists_sNorm_fifteen_lt_one_of_coordY_eq_half {p : ℕ} (hp : p = 3 ∨ p = 5)
    {ξ : QuadraticAlgebra ℚ (-(15 : ℚ)) 0} {x y z : ℤ} (hz : z ≠ 0) (hzp : ¬ (p : ℤ) ∣ z)
    (hξ : ξ = ((x : _) + (y : _) * intGen 15) / (z : _))
    (hfd : canonComplexEmbedding 15 ξ ∈ fundamentalDomain 15)
    (hy : coordY 15 ξ = 1 / 2) :
    ∃ α ∈ sIntSubring 15 {p}, sNorm 15 {p} (ξ - α) < 1 := by
  have hd4 : (-(15 : ℤ)) % 4 = 1 := by decide
  have hw_eq : intGen 15 = ⟨1 / 2, 1 / 2⟩ := by rw [intGen_def]; simp [hd4]
  have hbounds := (canonComplexEmbedding_mem_fundamentalDomain_iff 15 ξ).mp hfd
  have hx0 : 0 ≤ coordX 15 ξ := hbounds.1
  have hx1 : coordX 15 ξ ≤ 1 := hbounds.2.1
  have hint_mem : ∀ a b : ℤ,
      ((a : QuadraticAlgebra ℚ (-(15 : ℚ)) 0) + (b : _) * intGen 15) ∈ sIntSubring 15 {p} :=
    fun a b ↦ add_mem (intCast_mem_sIntSubring 15 {p} a)
      (mul_mem (intCast_mem_sIntSubring 15 {p} b) (intGen_mem_sIntSubring 15 {p}))
  have hnorm_formula : ∀ a b : ℤ,
      Algebra.norm ℚ (ξ - ((a : _) + (b : _) * intGen 15)) =
        (coordX 15 ξ - (a : ℚ)) ^ 2 + (coordX 15 ξ - (a : ℚ)) * (1 / 2 - (b : ℚ)) +
          4 * (1 / 2 - (b : ℚ)) ^ 2 := by
    intro a b
    have hcast : ((a : ℤ) : QuadraticAlgebra ℚ (-(15 : ℚ)) 0) +
        ((b : ℤ) : _) * intGen 15 = (((a : ℚ) : _) + ((b : ℚ) : _) * intGen 15) := by norm_cast
    have hx_sub : coordX 15 (ξ - ((a : _) + (b : _) * intGen 15)) = coordX 15 ξ - (a : ℚ) := by
      rw [coordX_sub, hcast, coordX_add_mul_intGen]
    have hy_sub : coordY 15 (ξ - ((a : _) + (b : _) * intGen 15)) = 1 / 2 - (b : ℚ) := by
      rw [coordY_sub, hcast, coordY_add_mul_intGen, hy]
    set Δ := ξ - ((a : _) + (b : _) * intGen 15)
    have hΔ : Δ = (coordX 15 Δ : _) + (coordY 15 Δ : _) * intGen 15 :=
      eq_coordX_add_coordY_mul_intGen 15 Δ
    rw [hΔ, hw_eq, norm_eq_re_sq_add_im_sq]
    simp only [re_add, im_add, re_mul, im_mul, re_ratCast, im_ratCast, hx_sub, hy_sub]
    push_cast
    ring
  have hsNorm_le_norm : ∀ a b : ℤ,
      sNorm 15 {p} (ξ - ((a : _) + (b : _) * intGen 15)) ≤
        Algebra.norm ℚ (ξ - ((a : _) + (b : _) * intGen 15)) := by
    intro a b
    have hα_eq : ((a : QuadraticAlgebra ℚ (-(15 : ℚ)) 0) + (b : _) * intGen 15) =
        ((a : _) + (b : _) * intGen 15) / ((1 : ℕ) : _) := by
      have h1 : (((1 : ℕ) : QuadraticAlgebra ℚ (-(15 : ℚ)) 0)) = ((1 : ℚ) : _) := by norm_cast
      rw [h1, div_ratCast_qa]
      ext <;> simp
    have hle := sNorm_sub_le_sq_mul_norm (d := 15) (S := {p}) hz
      (fun q hqS _ ↦ (Finset.mem_singleton.mp hqS) ▸ hzp) (one_mem _) hξ hα_eq
    simpa using hle
  have h_half_val : ∀ a b : ℤ,
      Algebra.norm ℚ (ξ - ((a : _) + (b : _) * intGen 15)) = ((p : ℚ) / 2) →
      sNorm 15 {p} (ξ - ((a : _) + (b : _) * intGen 15)) < 1 := by
    intro a b hnorm
    rw [sNorm_def, hnorm]
    rcases hp with rfl | rfl
    · have h32 : ((3 : ℕ) : ℚ) / 2 = ((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) := by norm_num
      rw [h32, ratStripPrimes_div_natCast {3} 3 (by norm_num),
        natStripPrimes_of_prime_mem Nat.prime_three (Finset.mem_singleton_self 3),
        natStripPrimes_of_prime_notMem Nat.prime_two (by simp)]
      norm_num
    · have h52 : ((5 : ℕ) : ℚ) / 2 = ((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) := by norm_num
      rw [h52, ratStripPrimes_div_natCast {5} 5 (by norm_num),
        natStripPrimes_of_prime_mem (by decide : Nat.Prime 5) (Finset.mem_singleton_self 5),
        natStripPrimes_of_prime_notMem Nat.prime_two (by simp)]
      norm_num
  by_cases hx_zero : coordX 15 ξ = 0
  · rcases hp with rfl | rfl
    · refine ⟨((-1 : ℤ) : _) + (1 : _) * intGen 15, hint_mem (-1) 1, ?_⟩
      refine h_half_val (-1) 1 ?_
      rw [hnorm_formula, hx_zero]; norm_num
    · refine ⟨((1 : ℤ) : _) + (1 : _) * intGen 15, hint_mem 1 1, ?_⟩
      refine h_half_val 1 1 ?_
      rw [hnorm_formula, hx_zero]; norm_num
  · by_cases hx_half : coordX 15 ξ = 1 / 2
    · rcases hp with rfl | rfl
      · refine ⟨((0 : ℤ) : _) + (0 : _) * intGen 15, hint_mem 0 0, ?_⟩
        refine h_half_val 0 0 ?_
        rw [hnorm_formula, hx_half]; norm_num
      · refine ⟨((2 : ℤ) : _) + (0 : _) * intGen 15, hint_mem 2 0, ?_⟩
        refine h_half_val 2 0 ?_
        rw [hnorm_formula, hx_half]; norm_num
    · by_cases hx_one : coordX 15 ξ = 1
      · rcases hp with rfl | rfl
        · refine ⟨((0 : ℤ) : _) + (1 : _) * intGen 15, hint_mem 0 1, ?_⟩
          refine h_half_val 0 1 ?_
          rw [hnorm_formula, hx_one]; norm_num
        · refine ⟨((2 : ℤ) : _) + (1 : _) * intGen 15, hint_mem 2 1, ?_⟩
          refine h_half_val 2 1 ?_
          rw [hnorm_formula, hx_one]; norm_num
      · by_cases hx_lt_half : coordX 15 ξ < 1 / 2
        · refine ⟨((0 : ℤ) : _) + (1 : _) * intGen 15, hint_mem 0 1, ?_⟩
          have h1 := hsNorm_le_norm 0 1
          rw [hnorm_formula] at h1
          have hx_pos : 0 < coordX 15 ξ := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
          have hsq : (coordX 15 ξ - 1 / 4) ^ 2 < (1 / 4 : ℚ) ^ 2 := by nlinarith
          push_cast at h1 ⊢
          nlinarith
        · refine ⟨((1 : ℤ) : _) + (0 : _) * intGen 15, hint_mem 1 0, ?_⟩
          have h1 := hsNorm_le_norm 1 0
          rw [hnorm_formula] at h1
          have hx_gt : 1 / 2 < coordX 15 ξ :=
            lt_of_le_of_ne (not_lt.mp hx_lt_half) (Ne.symm hx_half)
          have hx_lt1 : coordX 15 ξ < 1 := lt_of_le_of_ne hx1 hx_one
          have hsq : (coordX 15 ξ - 3 / 4) ^ 2 < (1 / 4 : ℚ) ^ 2 := by nlinarith
          push_cast at h1 ⊢
          nlinarith

private lemma isSNormEuclidean_fifteen_of_prime {p : ℕ} (hp : p = 3 ∨ p = 5) :
    IsSNormEuclidean 15 {p} := by
  have hp_prime : p.Prime := by rcases hp with rfl | rfl <;> decide
  have hsf15 : Squarefree 15 :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr
      ⟨Nat.prime_three.squarefree, (by decide : Nat.Prime 5).squarefree⟩
  rw [isSNormEuclidean_iff]
  intro ξ
  obtain ⟨x₂, y₂, z₀, hz₀_pos, hzS_int, ξ₂, hξ₂_mem, hξ₂, hlift⟩ :=
    exists_fundamentalDomain_reduced_repr {p} ξ
  have hzp : ¬ (p : ℤ) ∣ (z₀ : ℤ) := hzS_int p (Finset.mem_singleton_self p) hp_prime
  have hbounds := (canonComplexEmbedding_mem_fundamentalDomain_iff 15 ξ₂).mp hξ₂_mem
  have hξ₂_cov : ∃ α ∈ sIntSubring 15 {p}, sNorm 15 {p} (ξ₂ - α) < 1 := by
    by_cases hy_half : coordY 15 ξ₂ = 1 / 2
    · exact exists_sNorm_fifteen_lt_one_of_coordY_eq_half hp
        (Int.natCast_ne_zero.mpr hz₀_pos.ne') hzp hξ₂ hξ₂_mem hy_half
    · have hy0R : (0 : ℝ) ≤ (coordY 15 ξ₂ : ℝ) := by exact_mod_cast hbounds.2.2.1
      have hy1R : (coordY 15 ξ₂ : ℝ) ≤ 1 := by exact_mod_cast hbounds.2.2.2
      have hy_neR : (coordY 15 ξ₂ : ℝ) ≠ 1 / 2 := fun h ↦
        hy_half (Rat.cast_injective (h.trans (by norm_num)))
      obtain ⟨n, j, hjk, _, hy_int⟩ :
          ∃ n : ℕ, ∃ j ≤ p ^ n, j.Coprime (p ^ n) ∧
            (coordY 15 ξ₂ : ℝ) ∈ projectedInterval 15 j (p ^ n) := by
        rcases hp with rfl | rfl
        · exact projectedInterval_fifteen_three_covers_punctured_unitInterval hy0R hy1R hy_neR
        · exact projectedInterval_fifteen_five_covers_punctured_unitInterval hy0R hy1R hy_neR
      exact exists_sNorm_lt_one_of_coordY_mem_projectedInterval hsf15
        (pow_mem_sProdSubmonoid (Finset.mem_singleton_self p) hp_prime n) hjk
        (Int.natCast_ne_zero.mpr hz₀_pos.ne') hzS_int hξ₂ hξ₂_mem hy_int
  obtain ⟨α, hα_mem, hsNorm_ξ₂⟩ := hξ₂_cov
  exact hlift α hα_mem hsNorm_ξ₂

/-- $\mathbb{Q}(\sqrt{-15})$ is $\{3\}$-norm-Euclidean. -/
theorem isSNormEuclidean_fifteen_three : IsSNormEuclidean 15 {3} :=
  isSNormEuclidean_fifteen_of_prime (Or.inl rfl)

/-- $\mathbb{Q}(\sqrt{-15})$ is $\{5\}$-norm-Euclidean. -/
theorem isSNormEuclidean_fifteen_five : IsSNormEuclidean 15 {5} :=
  isSNormEuclidean_fifteen_of_prime (Or.inr rfl)

/-- $\mathbb{Q}(\sqrt{-15})$ is both $\{3\}$-norm-Euclidean and $\{5\}$-norm-Euclidean. -/
theorem isSNormEuclidean_fifteen_three_and_five :
    IsSNormEuclidean 15 {3} ∧ IsSNormEuclidean 15 {5} :=
  ⟨isSNormEuclidean_fifteen_three, isSNormEuclidean_fifteen_five⟩

/-! ### Complete bidirectional single-prime classification (Theorem 3, ) -/

private lemma isSNormEuclidean_mono_set {d : ℕ} [NeZero d]
    {S₁ S₂ : Finset ℕ} (hS : S₁ ⊆ S₂) (hE : IsSNormEuclidean d S₁) :
    IsSNormEuclidean d S₂ := by
  rw [isSNormEuclidean_iff] at hE ⊢
  intro ξ
  let x := coordX d ξ
  let y := coordY d ξ
  obtain ⟨x₁, y₁, m, hm_pos, hξ⟩ : ∃ (x₁ y₁ : ℤ) (m : ℕ), 0 < m ∧
      ξ = ((x₁ : _) + (y₁ : _) * intGen d) / (m : _) := by
    refine ⟨x.num * y.den, y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos, ?_⟩
    have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    have hm0 : ((x.den * y.den : ℕ) : QuadraticAlgebra ℚ (-(d : ℚ)) 0) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_pos x.den_pos y.den_pos).ne'
    have hx : ((x.num * y.den : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) = x := by
      calc ((x.num * y.den : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ)
          = ((x.num : ℚ) / (x.den : ℚ)) * ((y.den : ℚ) / (y.den : ℚ)) := by
            push_cast; rw [div_mul_div_comm]
        _ = x := by rw [div_self hy0, mul_one, Rat.num_div_den]
    have hy : ((y.num * x.den : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) = y := by
      calc ((y.num * x.den : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ)
          = ((y.num : ℚ) / (y.den : ℚ)) * ((x.den : ℚ) / (x.den : ℚ)) := by
            push_cast; rw [mul_comm (x.den : ℚ), div_mul_div_comm]
        _ = y := by rw [div_self hx0, mul_one, Rat.num_div_den]
    conv_lhs =>
      rw [eq_coordX_add_coordY_mul_intGen d ξ]
      change ((x : ℚ) : QuadraticAlgebra ℚ (-(d : ℚ)) 0) + (y : _) * intGen d
      rw [← hx, ← hy]
    push_cast; field_simp [hm0]
  obtain ⟨u, hu, hm_eq, hz₀S⟩ :=
    exists_eq_natStripPrimes_mul_mem_sProdSubmonoid (S := S₂) hm_pos.ne'
  set z₀ := natStripPrimes S₂ m
  have hz₀_pos : 0 < z₀ := natStripPrimes_pos hm_pos
  have hu0 : (u : QuadraticAlgebra ℚ (-(d : ℚ)) 0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_zero_of_mem_sProdSubmonoid hu)
  have hz₀0 : (z₀ : QuadraticAlgebra ℚ (-(d : ℚ)) 0) ≠ 0 := Nat.cast_ne_zero.mpr hz₀_pos.ne'
  set ξ₁ : QuadraticAlgebra ℚ (-(d : ℚ)) 0 := (u : _) * ξ with hξ₁_def
  have hξ₁ : ξ₁ = ((x₁ : _) + (y₁ : _) * intGen d) / (z₀ : _) := by
    rw [hξ₁_def, hξ, hm_eq, Nat.cast_mul,
      mul_comm _ ((u : ℕ) : QuadraticAlgebra ℚ (-(d : ℚ)) 0),
      ← mul_div_assoc, mul_div_mul_left _ _ hu0]
  obtain ⟨γ₁, hγ₁_mem, hlt₁⟩ := hE ξ₁
  obtain ⟨a, b, v, hv, hγ₁⟩ := mem_sIntSubring_iff.mp hγ₁_mem
  have hv_pos : 0 < v := pos_of_mem_sProdSubmonoid hv
  have hv0 : (v : QuadraticAlgebra ℚ (-(d : ℚ)) 0) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
  let A : ℤ := x₁ * (v : ℤ) - (z₀ : ℤ) * a
  let B : ℤ := y₁ * (v : ℤ) - (z₀ : ℤ) * b
  have hdiff : ξ₁ - γ₁ = ((A : _) + (B : _) * intGen d) / ((z₀ * v : ℕ) : _) := by
    dsimp [A, B]; rw [hξ₁, hγ₁, div_sub_div _ _ hz₀0 hv0]; congr 1
    · push_cast; ring
    · push_cast; ring
  obtain ⟨M, hM⟩ := exists_nat_norm_int_add_mul_intGen d A B
  set D : ℕ := (z₀ * v) ^ 2
  have hD_pos : 0 < D := by positivity
  have hnorm_den : Algebra.norm ℚ ((z₀ * v : ℕ) : QuadraticAlgebra ℚ (-(d : ℚ)) 0) = (D : ℚ) := by
    rw [norm_eq_re_sq_add_im_sq]; simp [D]
  have hnorm_diff : Algebra.norm ℚ (ξ₁ - γ₁) = (M : ℚ) / (D : ℚ) := by
    have hden_ne : ((z₀ * v : ℕ) : QuadraticAlgebra ℚ (-(d : ℚ)) 0) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by positivity)
    rw [eq_div_iff (by positivity : (D : ℚ) ≠ 0), ← hnorm_den, ← map_mul, hdiff,
      div_mul_cancel₀ _ hden_ne, hM]
  have hden_eq : natStripPrimes S₂ D = natStripPrimes S₁ D := by
    apply Nat.eq_of_factorization_eq (natStripPrimes_eq_zero_iff.not.mpr hD_pos.ne')
      (natStripPrimes_eq_zero_iff.not.mpr hD_pos.ne')
    intro q
    rw [factorization_natStripPrimes hD_pos.ne', factorization_natStripPrimes hD_pos.ne']
    split_ifs with hq2 hq1 hq1
    · rfl
    · by_cases hq : q.Prime
      · have hnot_z₀ : ¬ q ∣ z₀ := hz₀S q hq2 hq
        have hnot_v : ¬ q ∣ v := fun hqv ↦ hq1 ((mem_sProdSubmonoid_iff.mp hv).2 q hq hqv)
        have hnot_D : ¬ q ∣ D := fun hqD ↦
          (hq.dvd_mul.mp (hq.dvd_of_dvd_pow hqD)).elim hnot_z₀ hnot_v
        exact (Nat.factorization_eq_zero_of_not_dvd hnot_D).symm
      · exact (Nat.factorization_eq_zero_of_not_prime D hq).symm
    · exact absurd (hS hq1) hq2
    · rfl
  have hnum_le : (natStripPrimes S₂ M : ℚ) ≤ (natStripPrimes S₁ M : ℚ) := by
    rcases eq_or_ne M 0 with hM0 | hM0
    · simp [hM0]
    · have hdvd : natStripPrimes S₂ M ∣ natStripPrimes S₁ M := by
        rw [← Nat.factorization_le_iff_dvd (natStripPrimes_eq_zero_iff.not.mpr hM0)
          (natStripPrimes_eq_zero_iff.not.mpr hM0)]
        intro q
        rw [factorization_natStripPrimes hM0, factorization_natStripPrimes hM0]
        split_ifs with hq2 hq1 hq1
        · exact le_rfl
        · exact Nat.zero_le _
        · exact absurd (hS hq1) hq2
        · exact le_rfl
      exact Nat.cast_le.mpr (Nat.le_of_dvd (natStripPrimes_pos (Nat.pos_of_ne_zero hM0)) hdvd)
  have hsNorm_le : sNorm d S₂ (ξ₁ - γ₁) ≤ sNorm d S₁ (ξ₁ - γ₁) := by
    rw [sNorm_def, sNorm_def, hnorm_diff, ratStripPrimes_div_natCast S₂ M hD_pos.ne',
      ratStripPrimes_div_natCast S₁ M hD_pos.ne', hden_eq]
    exact div_le_div_of_nonneg_right hnum_le (Nat.cast_nonneg _)
  refine ⟨γ₁ / (u : _), div_mem_sIntSubring (sIntSubring_mono hS hγ₁_mem) hu, ?_⟩
  have hu_mul : (u : QuadraticAlgebra ℚ (-(d : ℚ)) 0) * (ξ - γ₁ / (u : _)) = ξ₁ - γ₁ := by
    rw [mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (ne_zero_of_mem_sProdSubmonoid hu)),
      hξ₁_def]
  have hsNorm_eq : sNorm d S₂ (ξ - γ₁ / (u : _)) = sNorm d S₂ (ξ₁ - γ₁) := by
    calc sNorm d S₂ (ξ - γ₁ / (u : _))
        = sNorm d S₂ (u : _) * sNorm d S₂ (ξ - γ₁ / (u : _)) := by
          rw [sNorm_natCast_of_mem_sProdSubmonoid hu, one_mul]
      _ = sNorm d S₂ ((u : _) * (ξ - γ₁ / (u : _))) := (sNorm_mul d S₂ _ _).symm
      _ = sNorm d S₂ (ξ₁ - γ₁) := by rw [hu_mul]
  rw [hsNorm_eq]
  exact lt_of_le_of_lt hsNorm_le hlt₁

/-- Theorem 3, Part 2: for squarefree $d > 0$ with $-d \not\equiv 1 \pmod{8}$,
$\mathbb{Q}(\sqrt{-d})$ is $\{2\}$-norm-Euclidean if and only if
$d \in \{1, 2, 3, 5, 6, 10, 11, 19\}$. -/
theorem isSNormEuclidean_singleton_two_iff {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd8 : (-(d : ℤ)) % 8 ≠ 1) :
    IsSNormEuclidean d {2} ↔ d ∈ ({1, 2, 3, 5, 6, 10, 11, 19} : Finset ℕ) := by
  refine ⟨mem_list_of_isSNormEuclidean_singleton_two hsf hd8, fun hd ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isSNormEuclidean_two_of_mem_list (by decide)
  · exact isSNormEuclidean_two_of_mem_list (by decide)
  · exact isSNormEuclidean_two_of_mem_list (by decide)
  · exact isSNormEuclidean_two_of_mem_list (by decide)
  · exact isSNormEuclidean_two_of_mem_list (by decide)
  · exact isSNormEuclidean_ten_two
  · exact isSNormEuclidean_two_of_mem_list (by decide)
  · exact isSNormEuclidean_two_of_mem_list (by decide)

/-- Theorem 3, Part 3 ($p = 3$, ): for squarefree $d > 0$ with $(-d / 3) \neq 1$,
$\mathbb{Q}(\sqrt{-d})$ is $\{3\}$-norm-Euclidean if and only if $d \in \{1, 3, 7, 11, 15\}$. -/
theorem isSNormEuclidean_singleton_three_iff {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hleg : legendreSym 3 (-(d : ℤ)) ≠ 1) :
    IsSNormEuclidean d {3} ↔ d ∈ ({1, 3, 7, 11, 15} : Finset ℕ) := by
  refine ⟨mem_list_of_isSNormEuclidean_singleton_three hsf hleg, fun hd ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact isSNormEuclidean_mono_set (by simp) (isSNormEuclidean_empty_of_mem_list (by decide))
  · exact isSNormEuclidean_mono_set (by simp) (isSNormEuclidean_empty_of_mem_list (by decide))
  · exact isSNormEuclidean_mono_set (by simp) (isSNormEuclidean_empty_of_mem_list (by decide))
  · exact isSNormEuclidean_mono_set (by simp) (isSNormEuclidean_empty_of_mem_list (by decide))
  · exact isSNormEuclidean_fifteen_three

/-- Theorem 3, Part 3 ($p = 5$, ): for squarefree $d > 0$ with $(-d / 5) \neq 1$,
$\mathbb{Q}(\sqrt{-d})$ is $\{5\}$-norm-Euclidean if and only if $d \in \{2, 3, 7, 15, 35\}$. -/
theorem isSNormEuclidean_singleton_five_iff {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hleg : legendreSym 5 (-(d : ℤ)) ≠ 1) :
    IsSNormEuclidean d {5} ↔ d ∈ ({2, 3, 7, 15, 35} : Finset ℕ) := by
  refine ⟨mem_list_of_isSNormEuclidean_singleton_five hsf hleg, fun hd ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact isSNormEuclidean_mono_set (by simp) (isSNormEuclidean_empty_of_mem_list (by decide))
  · exact isSNormEuclidean_mono_set (by simp) (isSNormEuclidean_empty_of_mem_list (by decide))
  · exact isSNormEuclidean_mono_set (by simp) (isSNormEuclidean_empty_of_mem_list (by decide))
  · exact isSNormEuclidean_fifteen_five
  · exact isSNormEuclidean_thirtyFive_five

/-- Theorem 3, Part 3 ($p = 7$, ): for squarefree $d > 0$ with $(-d / 7) \neq 1$,
$\mathbb{Q}(\sqrt{-d})$ is $\{7\}$-norm-Euclidean if and only if $d \in \{1, 2, 7, 11, 35\}$. -/
theorem isSNormEuclidean_singleton_seven_iff {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hleg : legendreSym 7 (-(d : ℤ)) ≠ 1) :
    IsSNormEuclidean d {7} ↔ d ∈ ({1, 2, 7, 11, 35} : Finset ℕ) := by
  refine ⟨mem_list_of_isSNormEuclidean_singleton_seven hsf hleg, fun hd ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact isSNormEuclidean_mono_set (by simp) (isSNormEuclidean_empty_of_mem_list (by decide))
  · exact isSNormEuclidean_mono_set (by simp) (isSNormEuclidean_empty_of_mem_list (by decide))
  · exact isSNormEuclidean_mono_set (by simp) (isSNormEuclidean_empty_of_mem_list (by decide))
  · exact isSNormEuclidean_mono_set (by simp) (isSNormEuclidean_empty_of_mem_list (by decide))
  · exact isSNormEuclidean_thirtyFive_seven

/-- Complete single-prime classification (Theorem 3, ): for squarefree $d > 0$ and a
prime $p$:
1. If $p \ge 11$ and $(-d / p) \neq 1$, then $\mathbb{Q}(\sqrt{-d})$ is $\{p\}$-norm-Euclidean
   only if $d \in \{1, 2, 3, 7, 11\}$.
2. If $p = 2$ and $-d \not\equiv 1 \pmod{8}$, then $\mathbb{Q}(\sqrt{-d})$ is
   $\{2\}$-norm-Euclidean iff $d \in \{1, 2, 3, 5, 6, 10, 11, 19\}$.
3. If $p \in \{3, 5, 7\}$ and $(-d / p) \neq 1$, then $\mathbb{Q}(\sqrt{-d})$ is
   $\{p\}$-norm-Euclidean iff $(p = 3 \wedge d \in \{1, 3, 7, 11, 15\})$,
   $(p = 5 \wedge d \in \{2, 3, 7, 15, 35\})$, or $(p = 7 \wedge d \in \{1, 2, 7, 11, 35\})$. -/
theorem isSNormEuclidean_singleton_classification {d p : ℕ} [NeZero d] [Fact p.Prime]
    (hsf : Squarefree d) :
    (11 ≤ p → legendreSym p (-(d : ℤ)) ≠ 1 → IsSNormEuclidean d {p} →
      d ∈ ({1, 2, 3, 7, 11} : Finset ℕ)) ∧
    (p = 2 → (-(d : ℤ)) % 8 ≠ 1 →
      (IsSNormEuclidean d {2} ↔ d ∈ ({1, 2, 3, 5, 6, 10, 11, 19} : Finset ℕ))) ∧
    (p ∈ ({3, 5, 7} : Finset ℕ) → legendreSym p (-(d : ℤ)) ≠ 1 →
      (IsSNormEuclidean d {p} ↔
        (p = 3 ∧ d ∈ ({1, 3, 7, 11, 15} : Finset ℕ)) ∨
        (p = 5 ∧ d ∈ ({2, 3, 7, 15, 35} : Finset ℕ)) ∨
        (p = 7 ∧ d ∈ ({1, 2, 7, 11, 35} : Finset ℕ)))) := by
  refine ⟨fun hp11 hleg hE ↦ mem_list_of_isSNormEuclidean_singleton_ge_eleven hsf hp11 hleg hE,
    fun hp2 hd8 ↦ isSNormEuclidean_singleton_two_iff hsf hd8,
    fun hp357 hleg ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp357
  rcases hp357 with rfl | rfl | rfl
  · rw [isSNormEuclidean_singleton_three_iff hsf hleg]
    exact ⟨fun hd ↦ Or.inl ⟨rfl, hd⟩, by rintro (⟨_, hd⟩ | ⟨h5, _⟩ | ⟨h7, _⟩) <;> simp_all⟩
  · rw [isSNormEuclidean_singleton_five_iff hsf hleg]
    exact ⟨fun hd ↦ Or.inr (Or.inl ⟨rfl, hd⟩), by rintro (⟨h3, _⟩ | ⟨_, hd⟩ | ⟨h7, _⟩) <;> simp_all⟩
  · rw [isSNormEuclidean_singleton_seven_iff hsf hleg]
    exact ⟨fun hd ↦ Or.inr (Or.inr ⟨rfl, hd⟩), by rintro (⟨h3, _⟩ | ⟨h5, _⟩ | ⟨_, hd⟩) <;> simp_all⟩

end Papers.arxiv_2203_15223
