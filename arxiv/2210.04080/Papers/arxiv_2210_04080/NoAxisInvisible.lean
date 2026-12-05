module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales-Ponce, "Delivery to Safety with Two Cooperating Robots",
   arXiv:2210.04080, https://arxiv.org/abs/2210.04080. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04080.ZigZagAlg

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Invisible Boundary Model: Theorems 4.4–4.5 and Algorithm 6

This module proves the competitive-ratio upper and lower bounds of Section 4.3
(`NoAxis / InvisibleBoundary`) of Coleman, Kranakis, Krizanc, and Morales-Ponce
(`arXiv:2210.04080`):

- **Theorem 4.4 (`hm:zigzag`, `main.tex:748-933`)**:
  `theorem_zigzag_upper` proves that Algorithm 5 (`invisibleBoundaryAlg`, constructed in
  `ZigZagAlg`) achieves competitive ratio at most `zzCR = (7 + √17) / 2` across all instances
  with `1 ≤ I.radius` and all disoriented local frames `O₁, O₂ : O(2)`.
- **Algorithm 6 (`alg:line2`, `main.tex:985-999`)** and **Theorem 4.5 (`thm0-lb`,
  `main.tex:1025-1065`)**:
  `ZigZagStrategy` formalizes an arbitrary strictly increasing unbounded sequence of turning points
  `0 < x_0 < x_1 < ... → ∞`, and `theorem_zigzag_lower` proves that every `ZigZagStrategy` has
  competitive ratio at least `2 + √5` (even restricted to `1 ≤ I.radius`), using a corrected
  finite-speed golden-ratio adversary `v₂ = (1 + √5) / 2` that resolves the factor-of-2
  round-trip typo in `main.tex:1041-1058`.

## Main definitions

- `ZigZagStrategy`: Algorithm 6 turning-point strategy (`turn`, `prefixSum`, `coverRound`,
  `deliveryTime`, `HasCompetitiveRatio`).

## Main results

- `theorem_zigzag_upper`: Theorem 4.4 (`CR ≤ (7 + √17) / 2` for `invisibleBoundaryAlg`).
- `theorem_zigzag_lower`: Theorem 4.5 (`CR ≥ 2 + √5` for every `ZigZagStrategy`).

## References

- Jared Coleman, Evangelos Kranakis, Danny Krizanc, and Oscar Morales-Ponce,
  *Delivery to Safety with Two Cooperating Robots*, `arXiv:2210.04080`, Section 4.3.
-/

public section

namespace Papers.arxiv_2210_04080

/-! ### Theorem 4.4 (`hm:zigzag`, `main.tex:748-933`): Competitive ratio `(7 + √17) / 2` -/

/-- Auxiliary bound on `zzRoundStart v n`: for `D ≥ 1`, `n = zzDelivRound D`,
`zzRoundStart v n ≤ (2 * zzA / (zzA - 1)) * (D / v)`. -/
private lemma zzRoundStart_deliv_le {v D : ℝ} (hv : 0 < v) (hD : 1 ≤ D) :
    zzRoundStart v (zzDelivRound D) ≤ (2 * zzA / (zzA - 1)) * (D / v) := by
  have hns := zzDelivRound_spec D
  set n := zzDelivRound D
  by_cases hn1 : n = 1
  · rw [hn1, zzRoundStart_one]
    have h1 : 1 ≤ zzA / (zzA - 1) := by
      rw [one_le_div zzA_sub_one_pos]; linarith
    have h2 : 2 / v = (2 / v) * 1 := by ring
    have h3 : (2 * zzA / (zzA - 1)) * (D / v) = (2 / v) * (zzA / (zzA - 1) * D) := by ring
    rw [h3]
    have hmul : 1 ≤ zzA / (zzA - 1) * D := by nlinarith
    nlinarith [div_pos two_pos hv]
  · have hm : 1 ≤ n - 1 := by omega
    have hlt : zzA ^ (n - 1) < D := hns.2.2 (n - 1) hm (by omega)
    have hpow : zzA ^ n = zzA * zzA ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [zzRoundStart_eq_geom]
    have hnum : zzA ^ n - 1 ≤ zzA * D := by nlinarith [zzA_pos]
    have hdiv : (zzA ^ n - 1) / (zzA - 1) ≤ zzA * D / (zzA - 1) :=
      div_le_div_of_nonneg_right hnum zzA_sub_one_pos.le
    have hmul := mul_le_mul_of_nonneg_left hdiv (div_pos two_pos hv).le
    have hR : 2 / v * (zzA * D / (zzA - 1)) = (2 * zzA / (zzA - 1)) * (D / v) := by ring
    linarith

/-- Auxiliary lower bound on `zzRoundStart v n`: for `n = zzDelivRound D`,
`D / v ≤ (zzA / 2) * zzRoundStart v n`. -/
private lemma div_le_zzRoundStart_deliv {v D : ℝ} (hv : 0 < v) :
    D / v ≤ (zzA / 2) * zzRoundStart v (zzDelivRound D) := by
  have hns := zzDelivRound_spec D
  set n := zzDelivRound D
  have h1 : zzA ^ n ≤ zzA * ((zzA ^ n - 1) / (zzA - 1)) := by
    have hnum : zzA ^ (n - 1) * (zzA - 1) ≤ zzA ^ n - 1 := by
      have hpow : zzA ^ n = zzA * zzA ^ (n - 1) := by
        have : n = (n - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have hge1 : (1 : ℝ) ≤ zzA ^ (n - 1) := one_le_pow₀ zzA_gt_one.le
      nlinarith
    have hdiv : zzA ^ (n - 1) ≤ (zzA ^ n - 1) / (zzA - 1) := by
      rw [le_div_iff₀ zzA_sub_one_pos]; linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv zzA_pos.le
    have hpow : zzA * zzA ^ (n - 1) = zzA ^ n := by
      have : n = (n - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
    linarith
  have h2 : D ≤ zzA * ((zzA ^ n - 1) / (zzA - 1)) := hns.2.1.trans h1
  have hdiv := div_le_div_of_nonneg_right h2 hv.le
  have hR : zzA * ((zzA ^ n - 1) / (zzA - 1)) / v = (zzA / 2) * zzRoundStart v n := by
    rw [zzRoundStart_eq_geom]; ring
  linarith

private lemma zz_upper_slow_after_wait (I : Instance) (hD : 1 ≤ I.radius)
    (h12 : I.speed₁ ≤ I.speed₂) (hslow : I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂)
    (hwait : ¬ I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁ + 2 / I.speed₁) :
    (if I.radius ≤ zzA ^ zzRoundIdx I.speed₁ (I.dist₂ / I.speed₂ - I.dist₁ / I.speed₁) then
        I.dist₁ / I.speed₁ + zzRoundStart I.speed₁ (zzDelivRound I.radius) + I.radius / I.speed₁
      else
        I.dist₁ / I.speed₁ +
          zzRoundStart I.speed₁
            (zzRoundIdx I.speed₁ (I.dist₂ / I.speed₂ - I.dist₁ / I.speed₁) + 1) +
          I.radius / max I.speed₁ I.speed₂) ≤
      zzCR * optTimeOrdered I.dist₁ I.dist₂ I.speed₁ I.speed₂ I.radius := by
  let t₁ := I.dist₁ / I.speed₁
  let t₂ := I.dist₂ / I.speed₂
  have ht₁_nn : 0 ≤ t₁ := div_nonneg I.dist₁_nonneg I.speed₁_pos.le
  have hCR_ge1 : 1 ≤ zzCR := by linarith [zzCR_gt_four]
  simp only [max_eq_right h12]
  have hgt : 2 / I.speed₁ < t₂ - t₁ := by dsimp only [t₁, t₂]; linarith
  set i := zzRoundIdx I.speed₁ (t₂ - t₁)
  have hi1 : 1 ≤ i := zzRoundIdx_ge_one I.speed₁_pos hgt
  have hispec := zzRoundIdx_spec I.speed₁_pos (lt_trans (div_pos two_pos I.speed₁_pos) hgt)
  split_ifs with hDi
  · -- Subcase 1b: Solo delivery at `t₁ + zzRoundStart v₁ n + D / v₁` (`n ≤ i`).
    set n := zzDelivRound I.radius
    have hns := zzDelivRound_spec I.radius
    have hn_le_i : n ≤ i := by
      by_contra hgt_n
      linarith [hns.2.2 i hi1 (lt_of_not_ge hgt_n)]
    set A := zzRoundStart I.speed₁ n + I.radius / I.speed₁
    have hA_le_solo : A ≤ zzCR * (I.radius / I.speed₁) := by
      have h1 := zzRoundStart_deliv_le I.speed₁_pos hD
      have h2 : zzCR * (I.radius / I.speed₁) =
          (2 * zzA / (zzA - 1)) * (I.radius / I.speed₁) + I.radius / I.speed₁ := by
        rw [← zzCR_eq_right]; ring
      dsimp only [A]; linarith
    by_cases hfar : I.radius * (I.speed₁ + I.speed₂) ≤ I.speed₁ * I.dist₂ - I.speed₂ * I.dist₁
    · rw [optTimeOrdered_eq_first I.speed₁_pos I.speed₂_pos h12 I.radius_pos hfar]
      have hsp : (I.dist₁ + I.radius) / I.speed₁ = t₁ + I.radius / I.speed₁ := by
        dsimp only [t₁]; ring
      rw [hsp]
      have : t₁ + zzRoundStart I.speed₁ n + I.radius / I.speed₁ = t₁ + A := by
        dsimp only [A]; ring
      rw [this]; nlinarith
    · rw [optTimeOrdered_shift I.speed₁_pos I.speed₂_pos]
      let d₂' := I.dist₂ - (I.speed₂ / I.speed₁) * I.dist₁
      have hd₂'_nn : 0 ≤ d₂' := by
        have h := (div_le_div_iff₀ I.speed₁_pos I.speed₂_pos).mp hslow
        have h2 : I.speed₂ / I.speed₁ * I.dist₁ ≤ I.dist₂ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ I.speed₁_pos]; linarith
        linarith
      have hmeet' : I.speed₁ * d₂' - I.speed₂ * 0 ≤ I.radius * (I.speed₁ + I.speed₂) := by
        have hlt := lt_of_not_ge hfar
        have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
        have : I.speed₁ * d₂' = I.speed₁ * I.dist₂ - I.speed₂ * I.dist₁ := by
          dsimp only [d₂']; field_simp
        linarith
      rw [optTimeOrdered_eq_third I.speed₁_pos I.speed₂_pos h12
        (by simp [div_nonneg hd₂'_nn I.speed₂_pos.le]) hmeet']
      have hd₂'_div : d₂' / I.speed₂ = t₂ - t₁ := by
        dsimp only [d₂', t₁, t₂]; have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
        have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'; field_simp
      have hprev_lt : zzRoundStart I.speed₁ n < d₂' / I.speed₂ := by
        have h1 := (zzRoundStart_strictMono I.speed₁_pos).monotone hn_le_i
        linarith [hispec.1]
      have hA_le_prev : A ≤ (zzCR / 2) * (d₂' / I.speed₂) := by
        have h1 := div_le_zzRoundStart_deliv (v := I.speed₁) (D := I.radius) I.speed₁_pos
        have h2 : A ≤ (1 + zzA / 2) * zzRoundStart I.speed₁ n := by dsimp only [A]; linarith
        have h3 : 1 + zzA / 2 ≤ zzCR / 2 := by rw [← zzCR_eq_left]; linarith [zzA_pos]
        nlinarith [zzRoundStart_nonneg I.speed₁_pos n]
      let r := I.speed₁ / I.speed₂
      have hr0 : 0 < r := div_pos I.speed₁_pos I.speed₂_pos
      have hr1 : r ≤ 1 := (div_le_one I.speed₂_pos).mpr h12
      have hpart1 : r * A ≤ zzCR * (I.radius / I.speed₂) := by
        have hmul := mul_le_mul_of_nonneg_left hA_le_solo hr0.le
        have hR : r * (zzCR * (I.radius / I.speed₁)) = zzCR * (I.radius / I.speed₂) := by
          dsimp only [r]; have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'; field_simp
        linarith
      have hpart2 : (1 - r) * A ≤ zzCR * ((1 - r) * (d₂' / (I.speed₁ + I.speed₂))) := by
        have h1 : d₂' / (2 * I.speed₂) ≤ d₂' / (I.speed₁ + I.speed₂) :=
          div_le_div_of_nonneg_left hd₂'_nn (by linarith [I.speed₁_pos, I.speed₂_pos]) (by linarith)
        have h2 : (zzCR / 2) * (d₂' / I.speed₂) = zzCR * (d₂' / (2 * I.speed₂)) := by ring
        have h3 : A ≤ zzCR * (d₂' / (I.speed₁ + I.speed₂)) := by nlinarith
        have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hr1)
        linarith
      have hopt_eq : (I.radius - d₂') / I.speed₂ + 2 * (0 + d₂') / (I.speed₁ + I.speed₂) =
          I.radius / I.speed₂ + (1 - r) * (d₂' / (I.speed₁ + I.speed₂)) := by
        dsimp only [r]; have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
        have hv12 : I.speed₁ + I.speed₂ ≠ 0 := by linarith [I.speed₁_pos, I.speed₂_pos]
        field_simp; ring
      have hsum : A = r * A + (1 - r) * A := by ring
      have hlhs : t₁ + zzRoundStart I.speed₁ n + I.radius / I.speed₁ = t₁ + A := by
        dsimp only [A]; ring
      rw [hlhs, hopt_eq]
      nlinarith
  · -- Subcase 1c: Handover after round `i` (`zzA ^ i < D`), delivery `t₁ + A + D / v₂`.
    have hDi_lt : zzA ^ i < I.radius := lt_of_not_ge hDi
    set A := zzRoundStart I.speed₁ (i + 1)
    have hA_le_D : A ≤ (2 * zzA / (zzA - 1)) * (I.radius / I.speed₁) := by
      dsimp only [A]; rw [zzRoundStart_eq_geom]
      have hpow : zzA ^ (i + 1) - 1 ≤ zzA * I.radius := by
        rw [pow_succ']; nlinarith [zzA_pos]
      have hdiv : (zzA ^ (i + 1) - 1) / (zzA - 1) ≤ zzA * I.radius / (zzA - 1) :=
        div_le_div_of_nonneg_right hpow zzA_sub_one_pos.le
      have hmul := mul_le_mul_of_nonneg_left hdiv (div_pos two_pos I.speed₁_pos).le
      have hR : 2 / I.speed₁ * (zzA * I.radius / (zzA - 1)) =
          (2 * zzA / (zzA - 1)) * (I.radius / I.speed₁) := by ring
      linarith
    by_cases hfar : I.radius * (I.speed₁ + I.speed₂) ≤ I.speed₁ * I.dist₂ - I.speed₂ * I.dist₁
    · rw [optTimeOrdered_eq_first I.speed₁_pos I.speed₂_pos h12 I.radius_pos hfar]
      have hsp : (I.dist₁ + I.radius) / I.speed₁ = t₁ + I.radius / I.speed₁ := by
        dsimp only [t₁]; ring
      have hD21 : I.radius / I.speed₂ ≤ I.radius / I.speed₁ :=
        div_le_div_of_nonneg_left I.radius_pos.le I.speed₁_pos h12
      have hsum : A + I.radius / I.speed₂ ≤ zzCR * (I.radius / I.speed₁) := by
        have h2 : zzCR * (I.radius / I.speed₁) =
            (2 * zzA / (zzA - 1)) * (I.radius / I.speed₁) + I.radius / I.speed₁ := by
          rw [← zzCR_eq_right]; ring
        linarith
      rw [hsp]; nlinarith
    · rw [optTimeOrdered_shift I.speed₁_pos I.speed₂_pos]
      let d₂' := I.dist₂ - (I.speed₂ / I.speed₁) * I.dist₁
      have hd₂'_nn : 0 ≤ d₂' := by
        have h := (div_le_div_iff₀ I.speed₁_pos I.speed₂_pos).mp hslow
        have h2 : I.speed₂ / I.speed₁ * I.dist₁ ≤ I.dist₂ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ I.speed₁_pos]; linarith
        linarith
      have hmeet' : I.speed₁ * d₂' - I.speed₂ * 0 ≤ I.radius * (I.speed₁ + I.speed₂) := by
        have hlt := lt_of_not_ge hfar
        have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
        have : I.speed₁ * d₂' = I.speed₁ * I.dist₂ - I.speed₂ * I.dist₁ := by
          dsimp only [d₂']; field_simp
        linarith
      rw [optTimeOrdered_eq_third I.speed₁_pos I.speed₂_pos h12
        (by simp [div_nonneg hd₂'_nn I.speed₂_pos.le]) hmeet']
      have hd₂'_div : d₂' / I.speed₂ = t₂ - t₁ := by
        dsimp only [d₂', t₁, t₂]; have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
        have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'; field_simp
      have hprev_ge : 2 / I.speed₁ ≤ zzRoundStart I.speed₁ i := by
        rw [← zzRoundStart_one (v := I.speed₁)]
        exact (zzRoundStart_strictMono I.speed₁_pos).monotone hi1
      have hA_le_prev : A ≤ (zzCR / 2) * (d₂' / I.speed₂) := by
        have hrec : A = zzA * zzRoundStart I.speed₁ i + 2 / I.speed₁ := zzRoundStart_rec i
        have h1 : A ≤ (zzA + 1) * zzRoundStart I.speed₁ i := by linarith
        have h2 : zzA + 1 = zzCR / 2 := by rw [← zzCR_eq_left]; ring
        nlinarith [hispec.1, zzA_pos]
      let r := I.speed₁ / I.speed₂
      have hr0 : 0 < r := div_pos I.speed₁_pos I.speed₂_pos
      have hr1 : r ≤ 1 := (div_le_one I.speed₂_pos).mpr h12
      have hpart1 : r * A ≤ (zzCR - 1) * (I.radius / I.speed₂) := by
        have hmul := mul_le_mul_of_nonneg_left hA_le_D hr0.le
        have hR : r * ((2 * zzA / (zzA - 1)) * (I.radius / I.speed₁)) =
            (zzCR - 1) * (I.radius / I.speed₂) := by
          dsimp only [r]; have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
          have hC : zzCR - 1 = 2 * zzA / (zzA - 1) := by linarith [zzCR_eq_right]
          rw [hC]; field_simp
        linarith
      have hpart2 : (1 - r) * A ≤ zzCR * ((1 - r) * (d₂' / (I.speed₁ + I.speed₂))) := by
        have h1 : d₂' / (2 * I.speed₂) ≤ d₂' / (I.speed₁ + I.speed₂) :=
          div_le_div_of_nonneg_left hd₂'_nn (by linarith [I.speed₁_pos, I.speed₂_pos]) (by linarith)
        have h2 : (zzCR / 2) * (d₂' / I.speed₂) = zzCR * (d₂' / (2 * I.speed₂)) := by ring
        have h3 : A ≤ zzCR * (d₂' / (I.speed₁ + I.speed₂)) := by nlinarith
        have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hr1)
        linarith
      have hopt_eq : (I.radius - d₂') / I.speed₂ + 2 * (0 + d₂') / (I.speed₁ + I.speed₂) =
          I.radius / I.speed₂ + (1 - r) * (d₂' / (I.speed₁ + I.speed₂)) := by
        dsimp only [r]; have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
        have hv12 : I.speed₁ + I.speed₂ ≠ 0 := by linarith [I.speed₁_pos, I.speed₂_pos]
        field_simp; ring
      have hsum : A = r * A + (1 - r) * A := by ring
      rw [hopt_eq]
      nlinarith

private lemma zz_upper_ordered (I : Instance) (hD : 1 ≤ I.radius) (h12 : I.speed₁ ≤ I.speed₂) :
    zzDeliveryTime I ≤ zzCR * offlineOptTime I := by
  let t₁ := I.dist₁ / I.speed₁
  let t₂ := I.dist₂ / I.speed₂
  have ht₁_nn : 0 ≤ t₁ := div_nonneg I.dist₁_nonneg I.speed₁_pos.le
  have ht₂_nn : 0 ≤ t₂ := div_nonneg I.dist₂_nonneg I.speed₂_pos.le
  have hCR_pos : 0 < zzCR := by linarith [zzCR_gt_four]
  have hCR_ge1 : 1 ≤ zzCR := by linarith [zzCR_gt_four]
  rw [offlineOptTime_of_le h12, zzDeliveryTime_eq]
  by_cases h1first : t₁ < t₂ ∨ (t₁ = t₂ ∧ I.speed₂ ≤ I.speed₁)
  · -- Slow robot arrives at `S` first (`t₁ ≤ t₂`).
    simp only [show I.dist₁ / I.speed₁ < I.dist₂ / I.speed₂ ∨
      (I.dist₁ / I.speed₁ = I.dist₂ / I.speed₂ ∧ I.speed₂ ≤ I.speed₁) from h1first, ↓reduceIte]
    have hslow : t₁ ≤ t₂ := by rcases h1first with h | ⟨h, _⟩ <;> linarith
    rw [zzDeliveryTime₁_eq]; dsimp only
    by_cases hwait : t₂ ≤ t₁ + 2 / I.speed₁
    · -- Case 1a: Fast robot arrives during initial waiting period (`t₂ ≤ t₁ + 2 / v₁`), CR `≤ 4`.
      simp only [show I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁ + 2 / I.speed₁ from hwait,
        ↓reduceIte, max_eq_right (show I.dist₁ / I.speed₁ ≤ I.dist₂ / I.speed₂ from hslow),
        max_eq_right h12]
      by_cases hfar : I.radius * (I.speed₁ + I.speed₂) ≤ I.speed₁ * I.dist₂ - I.speed₂ * I.dist₁
      · rw [optTimeOrdered_eq_first I.speed₁_pos I.speed₂_pos h12 I.radius_pos hfar]
        have hD1 : 2 / I.speed₁ ≤ 2 * I.radius / I.speed₁ :=
          div_le_div_of_nonneg_right (by linarith) I.speed₁_pos.le
        have hD2 : I.radius / I.speed₂ ≤ I.radius / I.speed₁ :=
          div_le_div_of_nonneg_left I.radius_pos.le I.speed₁_pos h12
        have hle3 : t₂ + I.radius / I.speed₂ ≤ 3 * ((I.dist₁ + I.radius) / I.speed₁) := by
          have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
          have h3 : 3 * ((I.dist₁ + I.radius) / I.speed₁) =
              3 * t₁ + 3 * I.radius / I.speed₁ := by dsimp only [t₁]; field_simp
          have h23 : 2 * I.radius / I.speed₁ + I.radius / I.speed₁ =
              3 * I.radius / I.speed₁ := by ring
          linarith
        have hopt_nn : 0 ≤ (I.dist₁ + I.radius) / I.speed₁ :=
          div_nonneg (by linarith [I.dist₁_nonneg, I.radius_pos]) I.speed₁_pos.le
        nlinarith [zzCR_gt_four]
      · rw [optTimeOrdered_shift I.speed₁_pos I.speed₂_pos]
        let d₂' := I.dist₂ - (I.speed₂ / I.speed₁) * I.dist₁
        have hd₂'_nn : 0 ≤ d₂' := by
          have h := (div_le_div_iff₀ I.speed₁_pos I.speed₂_pos).mp hslow
          have h2 : I.speed₂ / I.speed₁ * I.dist₁ ≤ I.dist₂ := by
            rw [div_mul_eq_mul_div, div_le_iff₀ I.speed₁_pos]; linarith
          linarith
        have hmeet' : I.speed₁ * d₂' - I.speed₂ * 0 ≤ I.radius * (I.speed₁ + I.speed₂) := by
          have hlt := lt_of_not_ge hfar
          have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
          have : I.speed₁ * d₂' = I.speed₁ * I.dist₂ - I.speed₂ * I.dist₁ := by
            dsimp only [d₂']; field_simp
          linarith
        rw [optTimeOrdered_eq_third I.speed₁_pos I.speed₂_pos h12
          (by simp [div_nonneg hd₂'_nn I.speed₂_pos.le]) hmeet']
        have ht₂_sh : t₂ + I.radius / I.speed₂ = t₁ + (d₂' + I.radius) / I.speed₂ := by
          dsimp only [t₁, t₂, d₂']; have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
          have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'; field_simp; ring
        have hwd : I.speed₁ * d₂' ≤ 2 * I.speed₂ := by
          have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
          have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
          have h1 : d₂' / I.speed₂ ≤ 2 / I.speed₁ := by
            have : d₂' / I.speed₂ = t₂ - t₁ := by dsimp only [d₂', t₁, t₂]; field_simp
            linarith
          have := (div_le_div_iff₀ I.speed₂_pos I.speed₁_pos).mp h1; linarith
        have hzero : (d₂' + I.radius) / I.speed₂ ≤
            4 * ((I.radius - d₂') / I.speed₂ + 2 * (0 + d₂') / (I.speed₁ + I.speed₂)) := by
          have hv12_pos : 0 < I.speed₁ + I.speed₂ := by linarith [I.speed₁_pos, I.speed₂_pos]
          have hden : 0 < I.speed₂ * (I.speed₁ + I.speed₂) := mul_pos I.speed₂_pos hv12_pos
          have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
          have hv12 : I.speed₁ + I.speed₂ ≠ 0 := hv12_pos.ne'
          suffices hpoly : (d₂' + I.radius) * (I.speed₁ + I.speed₂) ≤
              4 * ((I.radius - d₂') * (I.speed₁ + I.speed₂) + 2 * d₂' * I.speed₂) by
            have hL : (d₂' + I.radius) / I.speed₂ * (I.speed₂ * (I.speed₁ + I.speed₂)) =
                (d₂' + I.radius) * (I.speed₁ + I.speed₂) := by field_simp
            have hR : 4 * ((I.radius - d₂') / I.speed₂ + 2 * (0 + d₂') / (I.speed₁ + I.speed₂)) *
                (I.speed₂ * (I.speed₁ + I.speed₂)) =
                4 * ((I.radius - d₂') * (I.speed₁ + I.speed₂) + 2 * d₂' * I.speed₂) := by
              field_simp; ring
            exact le_of_mul_le_mul_right (by linarith) hden
          rcases le_total (5 * I.speed₁) (3 * I.speed₂) with h53 | h53
          · nlinarith [I.radius_pos, I.speed₁_pos, I.speed₂_pos, hd₂'_nn]
          · have hmul : 0 ≤ (3 * I.radius * (I.speed₁ + I.speed₂) +
                d₂' * (3 * I.speed₂ - 5 * I.speed₁)) * I.speed₁ := by
              have hpos : 0 ≤ 3 * I.speed₁ * (I.speed₁ + I.speed₂) := by
                have := I.speed₁_pos; have := I.speed₂_pos; positivity
              have h1 : 3 * I.speed₁ * (I.speed₁ + I.speed₂) ≤
                  3 * I.radius * (I.speed₁ + I.speed₂) * I.speed₁ := by
                have hmulD := mul_le_mul_of_nonneg_right hD hpos
                linarith
              have h2 : 2 * I.speed₂ * (3 * I.speed₂ - 5 * I.speed₁) ≤
                  (I.speed₁ * d₂') * (3 * I.speed₂ - 5 * I.speed₁) := by nlinarith
              have hsos : 0 ≤ 3 * (I.speed₁ - (7 / 6 : ℝ) * I.speed₂) ^ 2 +
                  (23 / 12 : ℝ) * I.speed₂ ^ 2 := by positivity
              nlinarith
            linarith [nonneg_of_mul_nonneg_left hmul I.speed₁_pos]
        have hopt_sh_pos :
            0 < (I.radius - d₂') / I.speed₂ + 2 * (0 + d₂') / (I.speed₁ + I.speed₂) := by
          have := optTimeOrdered_pos le_rfl hd₂'_nn I.speed₁_pos I.speed₂_pos h12 I.radius_pos
          rwa [optTimeOrdered_eq_third I.speed₁_pos I.speed₂_pos h12
            (by simp [div_nonneg hd₂'_nn I.speed₂_pos.le]) hmeet'] at this
        rw [ht₂_sh]
        nlinarith [zzCR_gt_four]
    · -- Case 1b/1c: Fast robot arrives after initial waiting period (`t₁ + 2 / v₁ < t₂`).
      simp only [show ¬ I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁ + 2 / I.speed₁ from hwait,
        ↓reduceIte]
      exact zz_upper_slow_after_wait I hD h12 hslow hwait
  · -- Case 2: Fast robot arrives at `S` first (`t₂ ≤ t₁`), `T_opt = (d₂ + D) / v₂ = t₂ + D / v₂`.
    simp only [show ¬ (I.dist₁ / I.speed₁ < I.dist₂ / I.speed₂ ∨
      (I.dist₁ / I.speed₁ = I.dist₂ / I.speed₂ ∧ I.speed₂ ≤ I.speed₁)) from h1first, ↓reduceIte]
    have hfast : t₂ ≤ t₁ := by
      by_contra hlt; exact h1first (Or.inl (lt_of_not_ge hlt))
    rw [optTimeOrdered_eq_second I.speed₁_pos I.speed₂_pos h12 I.radius_pos hfast]
    have hopt_eq : (I.dist₂ + I.radius) / I.speed₂ = t₂ + I.radius / I.speed₂ := by
      dsimp only [t₂]; ring
    rw [hopt_eq]
    rw [zzDeliveryTime₁_eq, Instance.dist₁_swap, Instance.dist₂_swap, Instance.swap_radius,
      Instance.swap_speed₁, Instance.swap_speed₂]
    by_cases hwait : t₁ ≤ t₂ + 2 / I.speed₂
    · simp only [show I.dist₁ / I.speed₁ ≤
        I.dist₂ / I.speed₂ + 2 / I.speed₂ from hwait, ↓reduceIte,
        max_eq_right (show I.dist₂ / I.speed₂ ≤ I.dist₁ / I.speed₁ from hfast), max_eq_left h12]
      have hD2 : 2 / I.speed₂ ≤ 2 * I.radius / I.speed₂ :=
        div_le_div_of_nonneg_right (by linarith) I.speed₂_pos.le
      dsimp only [t₁] at hwait
      rw [mul_div_assoc] at hD2
      nlinarith [div_pos I.radius_pos I.speed₂_pos, zzCR_gt_four]
    · simp only [show ¬ I.dist₁ / I.speed₁ ≤
        I.dist₂ / I.speed₂ + 2 / I.speed₂ from hwait, ↓reduceIte, max_eq_left h12]
      split_ifs with hDi
      · have h1 := zzRoundStart_deliv_le I.speed₂_pos hD
        have h2 : zzCR * (I.radius / I.speed₂) =
            (2 * zzA / (zzA - 1)) * (I.radius / I.speed₂) + I.radius / I.speed₂ := by
          rw [← zzCR_eq_right]; ring
        nlinarith
      · set j := zzRoundIdx I.speed₂ (t₁ - t₂)
        have hDj_lt : zzA ^ j < I.radius := lt_of_not_ge hDi
        have hA_le : zzRoundStart I.speed₂ (j + 1) ≤
            (2 * zzA / (zzA - 1)) * (I.radius / I.speed₂) := by
          rw [zzRoundStart_eq_geom]
          have hpow : zzA ^ (j + 1) - 1 ≤ zzA * I.radius := by
            rw [pow_succ']; nlinarith [zzA_pos]
          have hdiv : (zzA ^ (j + 1) - 1) / (zzA - 1) ≤ zzA * I.radius / (zzA - 1) :=
            div_le_div_of_nonneg_right hpow zzA_sub_one_pos.le
          have hmul := mul_le_mul_of_nonneg_left hdiv (div_pos two_pos I.speed₂_pos).le
          have hR : 2 / I.speed₂ * (zzA * I.radius / (zzA - 1)) =
              (2 * zzA / (zzA - 1)) * (I.radius / I.speed₂) := by ring
          linarith
        have h2 : zzCR * (I.radius / I.speed₂) =
            (2 * zzA / (zzA - 1)) * (I.radius / I.speed₂) + I.radius / I.speed₂ := by
          rw [← zzCR_eq_right]; ring
        nlinarith

/-- **Theorem 4.4 (`hm:zigzag`, `main.tex:748-933`)**:
Algorithm 5 (`invisibleBoundaryAlg`) achieves competitive ratio at most `(7 + √17) / 2` across
all instances with `1 ≤ I.radius` and all disoriented local frames `O₁, O₂ : O(2)`. -/
public theorem theorem_zigzag_upper :
    invisibleBoundaryAlg.HasCompetitiveRatio ((7 + Real.sqrt 17) / 2) := by
  intro I hD O₁ O₂
  rw [invisibleBoundaryAlg_deliveryTime]
  change zzDeliveryTime I ≤ zzCR * offlineOptTime I
  by_cases h12 : I.speed₁ ≤ I.speed₂
  · exact zz_upper_ordered I hD h12
  · have h21 : I.speed₂ ≤ I.speed₁ := le_of_not_ge h12
    have hneq : I.speed₁ ≠ I.speed₂ := ne_of_gt (lt_of_not_ge h12)
    rw [zzDeliveryTime_swap I hneq, ← offlineOptTime_swap I]
    exact zz_upper_ordered I.swap hD h21

/-! ### Algorithm 6 (`ZigZagStrategy`) and Theorem 4.5 (`thm0-lb`, `main.tex:985-1065`) -/

/-- **Algorithm 6 (`alg:line2`, `main.tex:985-999`)**: a zigzag delivery strategy specified by an
infinite strictly increasing unbounded sequence of positive turning points
`0 < turn 0 < turn 1 < ... → ∞`. -/
@[ext]
public structure ZigZagStrategy where
  /-- Sequence of positive turning-point distances from `S` (0-indexed: `turn k` is `x_{k+1}`). -/
  turn : ℕ → ℝ
  /-- Positivity of every turning point. -/
  turn_pos : ∀ k, 0 < turn k
  /-- Strict monotonicity (`x_k < x_{k+1}`). -/
  strictMono : StrictMono turn
  /-- Unboundedness (`lim_{k → ∞} x_k = +∞`), required to solve every critical distance `D`. -/
  unbounded : ∀ M : ℝ, ∃ k : ℕ, M < turn k

namespace ZigZagStrategy

/-- Prefix sum `∑_{j < k} turn j` of turning-point distances strictly before round `k`. -/
@[expose]
public noncomputable def prefixSum (X : ZigZagStrategy) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, X.turn j

/-- First round `k` whose turning point satisfies `D ≤ turn k`. -/
public noncomputable def coverRound (X : ZigZagStrategy) (D : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, D ≤ X.turn k then Nat.find h else 0

private lemma coverRound_spec (X : ZigZagStrategy) (D : ℝ) :
    D ≤ X.turn (X.coverRound D) ∧ ∀ j < X.coverRound D, X.turn j < D := by
  classical
  have hex : ∃ k : ℕ, D ≤ X.turn k := by
    obtain ⟨k, hk⟩ := X.unbounded D; exact ⟨k, hk.le⟩
  have heq : X.coverRound D = Nat.find hex := by
    unfold coverRound; simp only [hex, ↓reduceDIte]
  rw [heq]
  refine ⟨Nat.find_spec hex, fun j hj ↦ ?_⟩
  by_contra hle; exact Nat.find_min hex hj (not_lt.mp hle)

private lemma coverRound_eq (X : ZigZagStrategy) {D : ℝ} {k : ℕ}
    (hhi : D ≤ X.turn k) (hlo : ∀ j < k, X.turn j < D) :
    X.coverRound D = k := by
  have hs := X.coverRound_spec D
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hlo _ hlt, hs.1]
  · linarith [hs.2 k hgt]

/-- Exact delivery time of Algorithm 6 (`ZigZagStrategy X`) when the slow robot (`r₁`, speed `v₁`)
starts at `S` and executes `X` while the faster robot (`r₂`, speed `v₂`) starts at distance `d₂`
and waits at `S` upon arrival at time `t₂ = d₂ / v₂`:
- if `r₂` arrives at `t₂ = 0`, `r₂` delivers directly in `D / v₂`;
- if `r₂` arrives during round `i < coverRound D` (i.e., `2 * prefixSum i / v₁ < t₂ ≤
  2 * prefixSum (i + 1) / v₁`), `r₁` returns to `S` at `2 * prefixSum (i + 1) / v₁` and hands off
  to `r₂` for `+ D / v₂`;
- otherwise `r₂` arrives after `r₁` leaves `S` on the delivering round `k = coverRound D`, so `r₁`
  delivers solo at `2 * prefixSum k / v₁ + D / v₁`. -/
public noncomputable def deliveryTime (X : ZigZagStrategy) (I : Instance) : ℝ := by
  classical
  exact
    let k := X.coverRound I.radius
    let t₂ := I.dist₂ / I.speed₂
    if t₂ ≤ 0 then
      I.radius / max I.speed₁ I.speed₂
    else if h : ∃ i < k, t₂ ≤ 2 * X.prefixSum (i + 1) / I.speed₁ then
      let i := Nat.find h
      2 * X.prefixSum (i + 1) / I.speed₁ + I.radius / max I.speed₁ I.speed₂
    else
      2 * X.prefixSum k / I.speed₁ + I.radius / I.speed₁

/-- Competitive ratio bound predicate for a `ZigZagStrategy` over instances with slow robot at `S`
and `1 ≤ I.radius` (matching `main.tex:936, 982-1026`). -/
@[expose]
public def HasCompetitiveRatio (X : ZigZagStrategy) (c : ℝ) : Prop :=
  ∀ I : Instance, 1 ≤ I.radius → I.pos₁ = I.source → I.speed₁ = 1 → 1 < I.speed₂ →
    X.deliveryTime I ≤ c * offlineOptTime I

end ZigZagStrategy

/-- **Theorem 4.5 (`thm0-lb`, `main.tex:1025-1065`)**:
Every `ZigZagStrategy X` has competitive ratio at least `2 + √5`, even when restricted to
instances with `1 ≤ I.radius`, `pos₁ = source`, `v₁ = 1 < v₂`. -/
public theorem theorem_zigzag_lower (X : ZigZagStrategy) (c : ℝ)
    (hc : X.HasCompetitiveRatio c) :
    2 + Real.sqrt 5 ≤ c := by
  classical
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt2 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  -- Pick a turning point `k` with `1 < X.turn k` so every adversary instance satisfies `1 ≤ D`.
  obtain ⟨k, hk1⟩ := X.unbounded 1
  set xk := X.turn k
  set xk1 := X.turn (k + 1)
  set s := X.prefixSum k
  have hxk_pos : 0 < xk := X.turn_pos k
  have hxk_lt : xk < xk1 := X.strictMono (Nat.lt_succ_self k)
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ (X.turn_pos j).le
  have hpref_succ : X.prefixSum (k + 1) = s + xk := by
    simp [ZigZagStrategy.prefixSum, Finset.sum_range_succ, s, xk]
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hφ_gt1 : 1 < φ := by dsimp only [φ]; linarith
  have hφ_pos : 0 < φ := lt_trans zero_lt_one hφ_gt1
  have hφ_sq : φ ^ 2 = φ + 1 := by dsimp only [φ]; nlinarith [hs5]
  by_contra hlt_c
  set ε : ℝ := (2 + Real.sqrt 5) - c
  have hε : 0 < ε := sub_pos.mpr (lt_of_not_ge hlt_c)
  -- Exact finite-speed golden-ratio adversary `v₂ = φ`, `d₂ = φ * (2 * s + δ)`, `D = x_k + δ`,
  -- yielding `(2 + √5) * T_opt ≤ T_alg + 3 * δ` uniformly for all `s ≥ 0`.
  let δ : ℝ := min ((xk1 - xk) / 2) (min xk (ε * xk / (4 * φ)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min hxk_pos (by positivity))
  have hδ_lt_gap : δ < xk1 - xk := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le_xk : δ ≤ xk := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_eps : δ ≤ ε * xk / (4 * φ) := (min_le_right _ _).trans (min_le_right _ _)
  let D : ℝ := xk + δ
  let d₂ : ℝ := φ * (2 * s + δ)
  have hD_ge1 : 1 ≤ D := by dsimp only [D]; linarith
  have hD_pos : 0 < D := by linarith
  have hd₂_pos : 0 < d₂ := mul_pos hφ_pos (by linarith)
  let I : Instance :=
    { source := 0
      radius := D
      radius_pos := hD_pos
      pos₁ := 0
      pos₂ := d₂ • eastVec
      speed₁ := 1
      speed₂ := φ
      speed₁_pos := zero_lt_one
      speed₂_pos := hφ_pos }
  have hd₁ : I.dist₁ = 0 := by simp [I, Instance.dist₁_eq_dist]
  have hd₂ : I.dist₂ = d₂ := by
    simp [I, Instance.dist₂_eq_dist, norm_smul, norm_eastVec, Real.norm_eq_abs, abs_of_pos hd₂_pos]
  have hcov : X.coverRound D = k + 1 :=
    X.coverRound_eq (by dsimp only [D]; linarith) fun j hj ↦ by
    have hjle : j ≤ k := Nat.lt_succ_iff.mp hj
    have htj : X.turn j ≤ xk := X.strictMono.monotone hjle
    dsimp only [D]; linarith
  have ht₂_val : d₂ / φ = 2 * s + δ := by
    dsimp only [d₂]; rw [mul_div_cancel_left₀ _ hφ_pos.ne']
  have hT_alg : X.deliveryTime I = 2 * (s + xk) + D / φ := by
    unfold ZigZagStrategy.deliveryTime
    rw [hcov, hd₂]
    dsimp only [I]
    rw [ht₂_val, max_eq_right hφ_gt1.le]
    simp only [div_one]
    have hn1 : ¬ 2 * s + δ ≤ 0 := by linarith
    have hex : ∃ i < k + 1, 2 * s + δ ≤ 2 * X.prefixSum (i + 1) :=
      ⟨k, Nat.lt_succ_self k, by rw [hpref_succ]; linarith⟩
    have hfind : Nat.find hex = k := by
      have hle : Nat.find hex ≤ k := Nat.find_min' hex ⟨Nat.lt_succ_self k, by
        rw [hpref_succ]; linarith⟩
      have hge : k ≤ Nat.find hex := by
        by_contra hlt
        have h1 : Nat.find hex + 1 ≤ k := lt_of_not_ge hlt
        have hsum_le : X.prefixSum (Nat.find hex + 1) ≤ s := by
          dsimp only [ZigZagStrategy.prefixSum, s]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h1)
            fun j _ _ ↦ (X.turn_pos j).le
        have hsp := (Nat.find_spec hex).2
        linarith
      exact le_antisymm hle hge
    simp only [hn1, hex, ↓reduceIte, ↓reduceDIte, hfind, hpref_succ]
  have hT_opt_le : offlineOptTime I ≤ D / φ + (2 * s + δ) * (Real.sqrt 5 - 2) := by
    rw [offlineOptTime_of_le hφ_gt1.le, hd₁, hd₂]
    have h := optTimeOrdered_le_third 0 d₂ 1 φ D
    have heq : (D - d₂) / φ + 2 * (0 + d₂) / (1 + φ) =
        D / φ + (2 * s + δ) * (Real.sqrt 5 - 2) := by
      have hcoef : 2 / φ - 1 = Real.sqrt 5 - 2 := by
        dsimp only [φ]
        have h1 : (1 + Real.sqrt 5) / 2 ≠ 0 := hφ_pos.ne'
        field_simp
        nlinarith [hs5]
      have h1 : 1 + φ = φ ^ 2 := by linarith [hφ_sq]
      have h2 : φ ≠ 0 := hφ_pos.ne'
      have h3 : 1 + φ ≠ 0 := by linarith
      dsimp only [d₂]
      calc (D - φ * (2 * s + δ)) / φ + 2 * (0 + φ * (2 * s + δ)) / (1 + φ)
          = D / φ + (2 * s + δ) * (2 * φ / (1 + φ) - 1) := by field_simp; ring
        _ = D / φ + (2 * s + δ) * (2 / φ - 1) := by rw [h1]; field_simp
        _ = D / φ + (2 * s + δ) * (Real.sqrt 5 - 2) := by rw [hcoef]
    dsimp only [I]
    linarith
  have hopt_ge : xk / φ < offlineOptTime I := by
    rw [offlineOptTime_of_le hφ_gt1.le]
    have h := radius_div_speed₂_le_optTimeOrdered I.dist₁_nonneg I.dist₂_nonneg
      I.speed₁_pos I.speed₂_pos hφ_gt1.le I.radius_pos
    have hlt : xk / φ < D / φ := div_lt_div_of_pos_right (by dsimp only [D]; linarith) hφ_pos
    exact lt_of_lt_of_le hlt h
  have hkey : (2 + Real.sqrt 5) * (D / φ + (2 * s + δ) * (Real.sqrt 5 - 2)) =
      (2 * (s + xk) + D / φ) + 3 * δ := by
    have hprod : (2 + Real.sqrt 5) * (Real.sqrt 5 - 2) = 1 := by nlinarith [hs5]
    have hdiv : (2 + Real.sqrt 5) / φ = 2 + 1 / φ := by
      dsimp only [φ]
      have h1 : (1 + Real.sqrt 5) / 2 ≠ 0 := hφ_pos.ne'
      field_simp
      nlinarith [hs5]
    have hmulD : (2 + Real.sqrt 5) * (D / φ) = (2 + 1 / φ) * D := by
      rw [← mul_div_assoc, mul_comm (2 + Real.sqrt 5) D, mul_div_assoc, hdiv]; ring
    dsimp only [D] at hmulD ⊢
    have h1 : (2 + Real.sqrt 5) * ((xk + δ) / φ + (2 * s + δ) * (Real.sqrt 5 - 2)) =
        (2 + Real.sqrt 5) * ((xk + δ) / φ) +
        (2 * s + δ) * ((2 + Real.sqrt 5) * (Real.sqrt 5 - 2)) := by ring
    rw [h1, hmulD, hprod]
    ring
  have h3δ : 3 * δ < ε * offlineOptTime I := by
    have h1 : 3 * δ < 4 * δ := by linarith
    have h2 : 4 * δ ≤ ε * (xk / φ) := by
      have hmul := mul_le_mul_of_nonneg_left hδ_le_eps (by norm_num : (0 : ℝ) ≤ 4)
      have hR : 4 * (ε * xk / (4 * φ)) = ε * (xk / φ) := by field_simp
      linarith
    have h3 : ε * (xk / φ) < ε * offlineOptTime I := mul_lt_mul_of_pos_left hopt_ge hε
    linarith
  have hbd := hc I hD_ge1 rfl rfl hφ_gt1
  rw [hT_alg] at hbd
  have hc_eq : c = (2 + Real.sqrt 5) - ε := by dsimp only [ε]; ring
  have h1 : (2 + Real.sqrt 5) * offlineOptTime I ≤
      (2 + Real.sqrt 5) * (D / φ + (2 * s + δ) * (Real.sqrt 5 - 2)) :=
    mul_le_mul_of_nonneg_left hT_opt_le (by linarith)
  nlinarith

end Papers.arxiv_2210_04080
end
