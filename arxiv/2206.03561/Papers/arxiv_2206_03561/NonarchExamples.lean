module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idir Sadani, "Stability of a new
   generalized reciprocal type functional equation", arXiv:2206.03561,
   https://arxiv.org/abs/2206.03561. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03561.NonarchStability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $p$-Adic Non-Vacuity Witnesses and Section 4 Counterexamples

This module provides concrete $p$-adic witnesses and counterexamples in $\mathbb{Q}_2$ and
$\mathbb{Q}_3$ accompanying `Papers.arxiv_2206_03561.NonarchStability` (`Theorem \ref{theo2}`
and `Corollaries 5–9` of Idir Sadani, *"Stability of a new generalized reciprocal type functional
equation"*, `arXiv:2206.03561`).

## Main declarations

- `Papers.arxiv_2206_03561.nonarch_stability_padic3_witness`:
  non-degenerate nowhere-zero non-reciprocal witness $f(x) = x^{-2} + 3 \cdot \mathbf{1}_{|x|=1}$
  in $\mathbb{Q}_3$ directly invoking `nonarch_stability_general_two` and converging to the
  nonzero reciprocal limit $g(x) = x^{-2}$ with $\|f(1) - g(1)\|_3 = 1/3$.
- `Papers.arxiv_2206_03561.nonarch_stability_general_padic3_witness`:
  non-degenerate nowhere-zero non-reciprocal witness $f(x) = x^{-1} + 3 \cdot \mathbf{1}_{|x|=1}$
  in $\mathbb{Q}_3$ directly invoking `nonarch_stability_general` at $l = 1$ and converging to the
  nonzero reciprocal limit $g(x) = x^{-1}$ with $\|f(1) - g(1)\|_3 = 1/3$.
- `Papers.arxiv_2206_03561.nonarch_stability_forward_padic3_witness`:
  non-degenerate nowhere-zero non-reciprocal witness in $\mathbb{Q}_3$ directly invoking
  `nonarch_stability_forward_two`.
- `Papers.arxiv_2206_03561.counterexample_theo2_vanishing_padic3`:
  complete counterexample in $\mathbb{Q}_3$ to uniqueness in `Theorem \ref{theo2}` when vanishing
  solutions are permitted: under all hypotheses including (\ref{c0}), two distinct global
  reciprocal solutions $g_1 = 0$ and $g_2(x) = x^{-2} \cdot \mathbf{1}_{|x|_3 \le 1/3}$ satisfy
  the Theorem 2 bound (\ref{c2}).
- `Papers.arxiv_2206_03561.counterexample_theo2_uniqueness_padic3`:
  sharpness witness in $\mathbb{Q}_3$ showing that at the critical exponent $a = -2$, omitting
  (\ref{c0}) allows distinct global reciprocal solutions $g_1 = 0$ and $g_2(x) = x^{-2}$ within
  the Theorem 2 bound (\ref{c2}).
- `Papers.arxiv_2206_03561.counterexample_cor5_8_nonexistence_padic2`:
  direct $\mathbb{Q}_2$ non-existence disproof of `Corollaries 5–8` showing that $f(x) = 1$
  satisfies $\|\Lambda_f(x, y)\|_2 \le 1/8$ everywhere on the well-defined domain, yet no
  reciprocal solution $g : \mathbb{Q}_2^\times \to \mathbb{Q}_2$ exists within distance $1/8$.
- `Papers.arxiv_2206_03561.counterexample_cor5_padic2`,
  `Papers.arxiv_2206_03561.counterexample_cor5_padic3`:
  demonstrates that constant error bounds violate Theorem 2's hypothesis (\ref{c0}) in every
  non-Archimedean field and that backward iteration diverges in both $\mathbb{Q}_2$ and
  $\mathbb{Q}_3$.
- `Papers.arxiv_2206_03561.counterexample_cor6_padic`:
  demonstrates that $a \ne -l$ alone fails in $\mathbb{Q}_2$ (where $|3|_2 = 1$).
- `Papers.arxiv_2206_03561.counterexample_cor8_padic`:
  explicit $\mathbb{Q}_2 \to \mathbb{Q}_3$ non-existence disproof of `Corollary 8` showing that
  $f(x) = 1$ satisfies the Corollary 8 inequality for $l = 1, a = 0, \mu = 1$, yet no reciprocal
  solution $g : \mathbb{Q}_2^\times \to \mathbb{Q}_3$ exists within the stated bound $1/3$.
- `Papers.arxiv_2206_03561.counterexample_cor9_vacuous_hypotheses`:
  proves that the stated hypotheses of `Corollary 9` ($\alpha(0) > 0$, $\alpha(|3|^{-1} t) \le
  \alpha(|3|^{-1})\alpha(t)$ for $t \ge 0$, and $|3^{-l}|_B \alpha(|3|^{-1}) < 1$) are jointly
  inconsistent in every non-Archimedean field $\mathbb{B}$.
-/

public section

namespace Papers.arxiv_2206_03561

private lemma norm_sub_le_max_ultrametric {B : Type*} [NormedField B] [IsUltrametricDist B]
    (a b : B) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max a (-b)).trans ?_
  rw [norm_neg]

private lemma norm_three_padic3 : ‖(3 : ℚ_[3])‖ = 1 / 3 := by
  have h : (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) := by norm_num
  rw [h, Padic.norm_p]
  norm_num

private lemma norm_one_div_three_padic3 : ‖(1 : ℚ_[3]) / (3 : ℚ_[3])‖ = 3 := by
  rw [one_div, norm_inv, norm_three_padic3]
  norm_num

private lemma norm_one_div_three_sq_padic3 : ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 2‖ = 9 := by
  rw [one_div, norm_inv, norm_pow, norm_three_padic3]
  norm_num

private lemma norm_three_sq_padic3 : ‖(3 : ℚ_[3]) ^ 2‖ = 1 / 9 := by
  rw [norm_pow, norm_three_padic3]
  norm_num

private lemma norm_nine_padic3 : ‖(9 : ℚ_[3])‖ = 1 / 9 := by
  have h : (9 : ℚ_[3]) = (3 : ℚ_[3]) ^ 2 := by norm_num
  rw [h, norm_three_sq_padic3]

private lemma norm_eight_padic3 : ‖(8 : ℚ_[3])‖ = 1 := by
  have h8 : (8 : ℚ_[3]) = (9 : ℚ_[3]) + (-1) := by norm_num
  have hne : ‖(9 : ℚ_[3])‖ ≠ ‖(-1 : ℚ_[3])‖ := by
    rw [norm_neg, norm_one, norm_nine_padic3]
    norm_num
  rw [h8, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_neg, norm_one,
    norm_nine_padic3]
  norm_num

private lemma norm_ten_padic3 : ‖(10 : ℚ_[3])‖ = 1 := by
  have h10 : (10 : ℚ_[3]) = (1 : ℚ_[3]) + (3 : ℚ_[3]) ^ 2 := by norm_num
  have hne : ‖(1 : ℚ_[3])‖ ≠ ‖(3 : ℚ_[3]) ^ 2‖ := by
    rw [norm_one, norm_three_sq_padic3]
    norm_num
  rw [h10, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one,
    norm_three_sq_padic3]
  norm_num

private lemma norm_ten_div_nine_padic3 : ‖(10 : ℚ_[3]) / 9‖ = 9 := by
  rw [norm_div, norm_ten_padic3, norm_nine_padic3]
  norm_num

private lemma norm_two_padic3 : ‖(2 : ℚ_[3])‖ = 1 := by
  have h2 : (2 : ℚ_[3]) = (3 : ℚ_[3]) + (-1) := by norm_num
  have hne : ‖(3 : ℚ_[3])‖ ≠ ‖(-1 : ℚ_[3])‖ := by
    rw [norm_neg, norm_one, norm_three_padic3]
    norm_num
  rw [h2, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_neg, norm_one,
    norm_three_padic3]
  norm_num

private lemma norm_three_padic2 : ‖(3 : ℚ_[2])‖ = 1 := by
  have h3 : (3 : ℚ_[2]) = (1 : ℚ_[2]) + ((2 : ℕ) : ℚ_[2]) := by norm_num
  have h2 : ‖((2 : ℕ) : ℚ_[2])‖ = 1 / 2 := by
    rw [Padic.norm_p]
    norm_num
  have hne : ‖(1 : ℚ_[2])‖ ≠ ‖((2 : ℕ) : ℚ_[2])‖ := by
    rw [norm_one, h2]
    norm_num
  rw [h3, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one, h2]
  norm_num

private lemma norm_nine_padic2 : ‖(9 : ℚ_[2])‖ = 1 := by
  have h9 : (9 : ℚ_[2]) = (3 : ℚ_[2]) ^ 2 := by norm_num
  rw [h9, norm_pow, norm_three_padic2]
  norm_num

private lemma norm_one_div_three_sq_padic2 : ‖(1 : ℚ_[2]) / (3 : ℚ_[2]) ^ 2‖ = 1 := by
  rw [one_div, norm_inv, norm_pow, norm_three_padic2]
  norm_num

private lemma norm_eight_padic2 : ‖(8 : ℚ_[2])‖ = 1 / 8 := by
  have h8 : (8 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) ^ 3 := by norm_num
  rw [h8, norm_pow, Padic.norm_p]
  norm_num

private lemma norm_sixteen_padic2 : ‖(16 : ℚ_[2])‖ = 1 / 16 := by
  have h16 : (16 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) ^ 4 := by norm_num
  rw [h16, norm_pow, Padic.norm_p]
  norm_num

private lemma eventually_inv_three_pow_norm_gt_one (w : ℚ_[3]) (hw : w ≠ 0) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (1 : ℝ) < ‖(((Units.mk0 (3 : ℚ_[3]) (by norm_num))⁻¹ ^ m : ℚ_[3]ˣ) : ℚ_[3]) * w‖ := by
  set u3 : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖w‖)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hscale : ‖((u3⁻¹ ^ m : ℚ_[3]ˣ) : ℚ_[3]) * w‖ = 3 ^ m * ‖w‖ := by
    simp only [u3, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0,
      norm_mul, norm_pow, norm_inv, norm_three_padic3, one_div, inv_inv]
  rw [hscale]
  have hpow : (N : ℝ) < 3 ^ m := by
    have h1 : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
    have h2 : (m : ℝ) < (3 : ℝ) ^ m := by
      exact_mod_cast Nat.lt_two_pow_self.trans_le
        (Nat.pow_le_pow_left (by norm_num : 2 ≤ 3) m)
    linarith
  exact (div_lt_iff₀ hw_pos).mp (hN.trans hpow)

private lemma eventually_inv_three_pow_norm_ne_one (w : ℚ_[3]) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ‖(((Units.mk0 (3 : ℚ_[3]) (by norm_num))⁻¹ ^ m : ℚ_[3]ˣ) : ℚ_[3]) * w‖ ≠ 1 := by
  by_cases hw : w = 0
  · refine ⟨0, fun m _ ↦ ?_⟩
    rw [hw, mul_zero, norm_zero]
    norm_num
  · obtain ⟨N, hN⟩ := eventually_inv_three_pow_norm_gt_one w hw
    exact ⟨N, fun m hm ↦ (hN m hm).ne'⟩

private lemma isReciprocalEqNonarch_one_const_div {B : Type*} [Field B] (root : B → B) (c : B) :
    IsReciprocalEqNonarch 1 root (fun x : Bˣ ↦ c / (x : B)) := by
  rw [isReciprocalEqNonarch_def]
  intro x y hplus hminus hden
  rw [diffOpNonarch_eq_of_ne 1 root _ hplus hminus]
  have heven : (Finset.range 2).filter Even = {0} := by decide
  rw [heven, Finset.sum_singleton]
  simp only [nonarchRatPow_of_dvd root _ (by decide : 1 ∣ 0),
    nonarchRatPow_of_dvd root _ (by decide : 1 ∣ 1),
    nonarchRatPow_of_dvd root _ (by decide : 1 ∣ 2),
    Nat.div_one, pow_zero, pow_one,
    Nat.choose_zero_right, Nat.cast_one, Units.val_mk0]
  have hxne : (x : B) ≠ 0 := x.ne_zero
  have hyne : (y : B) ≠ 0 := y.ne_zero
  have hden' : 4 * (c / (y : B)) ^ 2 - (c / (x : B)) ^ 2 ≠ 0 := by
    simpa only [nonarchRatPow_of_dvd root _ (by decide : 1 ∣ 2), Nat.div_one] using hden
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hden'
  have h4 : 4 * (c / (y : B)) ^ 2 - (c / (x : B)) ^ 2 =
      c ^ 2 * (2 * (x : B) + (y : B)) * (2 * (x : B) - (y : B)) / ((x : B) ^ 2 * (y : B) ^ 2) := by
    field_simp
    ring
  rw [h4]
  field_simp
  ring

private lemma diffOpNonarch_const_bound {A B : Type*} [Field A] [NormedField B]
    [IsUltrametricDist B] (c : B) (x y : Aˣ) :
    ‖diffOpNonarch 2 id (fun _ : Aˣ ↦ c) x y‖ ≤
      max ‖c‖ ‖(2 * c * c * (4 * c + c)) / (4 * c - c) ^ 2‖ := by
  classical
  rw [diffOpNonarch_def]
  set t1 : B := if h : 2 * (x : A) + (y : A) = 0 then 0 else c
  set t2 : B := if h : 2 * (x : A) - (y : A) = 0 then 0 else c
  have ht1 : ‖t1‖ ≤ ‖c‖ := by
    dsimp only [t1]
    split_ifs <;> simp
  have ht2 : ‖t2‖ ≤ ‖c‖ := by
    dsimp only [t2]
    split_ifs <;> simp
  have heven : (Finset.range 3).filter Even = {0, 2} := by decide
  rw [heven, Finset.sum_pair (by decide)]
  have hsub20 : 2 - 0 = 2 := rfl
  rw [hsub20, Nat.sub_self]
  simp only [nonarchRatPow_of_dvd id _ (by decide : 2 ∣ 0),
    nonarchRatPow_of_dvd id _ (by decide : 2 ∣ 2),
    Nat.zero_div, Nat.div_self (by norm_num : 0 < 2), pow_zero, pow_one,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
  have hsum : 2 ^ 2 * 1 * 1 * c + 1 * 1 * c * 1 = 4 * c + c := by ring
  rw [hsum]
  refine (norm_sub_le_max_ultrametric (t1 + t2) _).trans ?_
  exact max_le
    ((IsUltrametricDist.norm_add_le_max t1 t2).trans
      (max_le (ht1.trans (le_max_left _ _)) (ht2.trans (le_max_left _ _))))
    (le_max_right _ _)

private lemma not_isReciprocalEqNonarch_const {A B : Type*} [Field A] [NormedField B]
    (h3A : (3 : A) ≠ 0) (h2B : (2 : B) ≠ 0) (h3B : (3 : B) ≠ 0) {c : B} (hc : c ≠ 0) :
    ¬ IsReciprocalEqNonarch 2 id (fun _ : Aˣ ↦ c) := by
  intro hrec
  rw [isReciprocalEqNonarch_def] at hrec
  have hp : 2 * ((1 : Aˣ) : A) + ((1 : Aˣ) : A) ≠ 0 := by
    simp only [Units.val_one]
    have h3 : (2 : A) * 1 + 1 = 3 := by ring
    rw [h3]
    exact h3A
  have hm : 2 * ((1 : Aˣ) : A) - ((1 : Aˣ) : A) ≠ 0 := by
    simp only [Units.val_one]
    have h1 : (2 : A) * 1 - 1 = 1 := by ring
    rw [h1]
    exact one_ne_zero
  have hden : 4 * nonarchRatPow id c 2 2 - nonarchRatPow id c 2 2 ≠ 0 := by
    rw [nonarchRatPow_two_two]
    have h3c : 4 * c - c = 3 * c := by ring
    rw [h3c]
    exact mul_ne_zero h3B hc
  have hzero := hrec 1 1 hp hm hden
  rw [diffOpNonarch_two_self h3A h3B (fun _ : Aˣ ↦ c) 1] at hzero
  have h89 : c - 1 / (3 : B) ^ 2 * c = (8 / 9 : B) * c := by
    have h9 : (3 : B) ^ 2 = 9 := by norm_num
    rw [h9]
    have h9_ne : (9 : B) ≠ 0 := h9 ▸ pow_ne_zero 2 h3B
    field_simp [h9_ne]
    ring
  rw [h89, mul_eq_zero, or_iff_left hc] at hzero
  have h8 : (8 : B) ≠ 0 := by
    have h8_eq : (8 : B) = (2 : B) ^ 3 := by norm_num
    rw [h8_eq]
    exact pow_ne_zero 3 h2B
  have h9 : (9 : B) ≠ 0 := by
    have h9_eq : (9 : B) = (3 : B) ^ 2 := by norm_num
    rw [h9_eq]
    exact pow_ne_zero 2 h3B
  exact div_ne_zero h8 h9 hzero

/-- Non-degenerate nowhere-zero non-reciprocal witness in `ℚ_[3]` directly invoking
`nonarch_stability_general_two`: `f(x) = 1 / x ^ 2 + (if ‖x‖ = 1 then 3 else 0)` vanishes nowhere,
satisfies the guarded stability bound for an eventually-zero decay bound `G`, is not a reciprocal
solution, and converges under backward iteration to the nonzero reciprocal limit `g(x) = 1 / x ^ 2`
with `‖f 1 - g 1‖ = 1 / 3`. -/
theorem nonarch_stability_padic3_witness :
    ∃ (f : ℚ_[3]ˣ → ℚ_[3]) (G : ℚ_[3]ˣ → ℚ_[3]ˣ → ℝ),
      (∀ x : ℚ_[3]ˣ, f x ≠ 0) ∧
      (∀ x y : ℚ_[3]ˣ, 0 ≤ G x y) ∧
      (∀ x y : ℚ_[3]ˣ, Filter.Tendsto
        (fun m : ℕ ↦ ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 2‖ ^ m *
          G ((Units.mk0 (3 : ℚ_[3]) (by norm_num))⁻¹ ^ (m + 1) * x)
            ((Units.mk0 (3 : ℚ_[3]) (by norm_num))⁻¹ ^ (m + 1) * y))
        Filter.atTop (nhds 0)) ∧
      (∀ x y : ℚ_[3]ˣ,
        2 * (x : ℚ_[3]) + (y : ℚ_[3]) ≠ 0 →
        2 * (x : ℚ_[3]) - (y : ℚ_[3]) ≠ 0 →
        4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
        ‖diffOpNonarch 2 id f x y‖ ≤ G x y) ∧
      ¬ IsReciprocalEqNonarch 2 id f ∧
      ∃ g : ℚ_[3]ˣ → ℚ_[3],
        IsReciprocalEqNonarch 2 id g ∧
        g = (fun x : ℚ_[3]ˣ ↦ 1 / (x : ℚ_[3]) ^ 2) ∧
        ‖f 1 - g 1‖ = 1 / 3 := by
  classical
  set u3 : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
  let f : ℚ_[3]ˣ → ℚ_[3] := fun x ↦ 1 / (x : ℚ_[3]) ^ 2 + (if ‖(x : ℚ_[3])‖ = 1 then 3 else 0)
  let G : ℚ_[3]ˣ → ℚ_[3]ˣ → ℝ := fun x y ↦
    if ‖2 * (x : ℚ_[3]) + (y : ℚ_[3])‖ = 1 ∨ ‖2 * (x : ℚ_[3]) - (y : ℚ_[3])‖ = 1 ∨
        ‖(x : ℚ_[3])‖ = 1 ∨ ‖(y : ℚ_[3])‖ = 1
    then ‖diffOpNonarch 2 id f x y‖ else 0
  have hf_ne : ∀ x : ℚ_[3]ˣ, f x ≠ 0 := by
    intro x
    dsimp only [f]
    split_ifs with hx
    · have h1 : ‖1 / (x : ℚ_[3]) ^ 2‖ = 1 := by
        rw [one_div, norm_inv, norm_pow, hx, one_pow, inv_one]
      have hne : ‖1 / (x : ℚ_[3]) ^ 2‖ ≠ ‖(3 : ℚ_[3])‖ := by
        rw [h1, norm_three_padic3]
        norm_num
      have hnorm : ‖1 / (x : ℚ_[3]) ^ 2 + (3 : ℚ_[3])‖ = 1 := by
        rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, h1, norm_three_padic3]
        norm_num
      exact norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
    · rw [add_zero]
      exact one_div_ne_zero (pow_ne_zero 2 x.ne_zero)
  have hG_nonneg : ∀ x y : ℚ_[3]ˣ, 0 ≤ G x y := by
    intro x y
    dsimp only [G]
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  have hG_lim : ∀ x y : ℚ_[3]ˣ, Filter.Tendsto
      (fun m : ℕ ↦ ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 2‖ ^ m *
        G (u3⁻¹ ^ (m + 1) * x) (u3⁻¹ ^ (m + 1) * y))
      Filter.atTop (nhds 0) := by
    intro x y
    obtain ⟨N1, hN1⟩ := eventually_inv_three_pow_norm_ne_one (2 * (x : ℚ_[3]) + (y : ℚ_[3]))
    obtain ⟨N2, hN2⟩ := eventually_inv_three_pow_norm_ne_one (2 * (x : ℚ_[3]) - (y : ℚ_[3]))
    obtain ⟨N3, hN3⟩ := eventually_inv_three_pow_norm_ne_one (x : ℚ_[3])
    obtain ⟨N4, hN4⟩ := eventually_inv_three_pow_norm_ne_one (y : ℚ_[3])
    refine tendsto_atTop_of_eventually_const (i₀ := max (max N1 N2) (max N3 N4)) fun m hm ↦ ?_
    have hm1 : N1 ≤ m + 1 :=
      Nat.le_succ_of_le (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm)
    have hm2 : N2 ≤ m + 1 :=
      Nat.le_succ_of_le (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm)
    have hm3 : N3 ≤ m + 1 :=
      Nat.le_succ_of_le (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm)
    have hm4 : N4 ≤ m + 1 :=
      Nat.le_succ_of_le (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm)
    have hG0 : G (u3⁻¹ ^ (m + 1) * x) (u3⁻¹ ^ (m + 1) * y) = 0 := by
      dsimp only [G]
      have ha : 2 * ((u3⁻¹ ^ (m + 1) * x : ℚ_[3]ˣ) : ℚ_[3]) +
          ((u3⁻¹ ^ (m + 1) * y : ℚ_[3]ˣ) : ℚ_[3]) =
          ((u3⁻¹ ^ (m + 1) : ℚ_[3]ˣ) : ℚ_[3]) * (2 * (x : ℚ_[3]) + (y : ℚ_[3])) := by
        simp only [Units.val_mul]; ring
      have hb : 2 * ((u3⁻¹ ^ (m + 1) * x : ℚ_[3]ˣ) : ℚ_[3]) -
          ((u3⁻¹ ^ (m + 1) * y : ℚ_[3]ˣ) : ℚ_[3]) =
          ((u3⁻¹ ^ (m + 1) : ℚ_[3]ˣ) : ℚ_[3]) * (2 * (x : ℚ_[3]) - (y : ℚ_[3])) := by
        simp only [Units.val_mul]; ring
      rw [ha, hb, Units.val_mul, Units.val_mul]
      split_ifs with h
      · exfalso
        rcases h with h | h | h | h
        · exact hN1 (m + 1) hm1 h
        · exact hN2 (m + 1) hm2 h
        · exact hN3 (m + 1) hm3 h
        · exact hN4 (m + 1) hm4 h
      · rfl
    rw [hG0, mul_zero]
  have hf_bound : ∀ x y : ℚ_[3]ˣ,
      2 * (x : ℚ_[3]) + (y : ℚ_[3]) ≠ 0 →
      2 * (x : ℚ_[3]) - (y : ℚ_[3]) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤ G x y := by
    intro x y hplus hminus hden
    dsimp only [G]
    split_ifs with h
    · exact le_rfl
    · push Not at h
      rcases h with ⟨h1, h2, hx, hy⟩
      let f0 : ℚ_[3]ˣ → ℚ_[3] := fun z ↦ 1 / (z : ℚ_[3]) ^ 2
      have hagree : ∀ z : ℚ_[3]ˣ, ‖(z : ℚ_[3])‖ ≠ 1 → f z = f0 z := by
        intro z hz
        simp only [f, f0, ite_eq_right hz, add_zero]
      have hdiff0 : diffOpNonarch 2 id f x y = diffOpNonarch 2 id f0 x y := by
        rw [diffOpNonarch_eq_of_ne 2 id f hplus hminus,
          diffOpNonarch_eq_of_ne 2 id f0 hplus hminus,
          hagree _ (by simpa only [Units.val_mk0] using h1),
          hagree _ (by simpa only [Units.val_mk0] using h2),
          hagree x hx, hagree y hy]
      have hden0 : 4 * nonarchRatPow id (f0 y) 2 2 - nonarchRatPow id (f0 x) 2 2 ≠ 0 := by
        rw [← hagree x hx, ← hagree y hy]
        exact hden
      rw [hdiff0, isReciprocalEqNonarch_const_div_sq id (1 : ℚ_[3]) x y hplus hminus hden0,
        norm_zero]
  have hnot_recip : ¬ IsReciprocalEqNonarch 2 id f := by
    intro hrec
    rw [isReciprocalEqNonarch_def] at hrec
    have hp : 2 * ((1 : ℚ_[3]ˣ) : ℚ_[3]) + ((1 : ℚ_[3]ˣ) : ℚ_[3]) ≠ 0 := by norm_num
    have hm : 2 * ((1 : ℚ_[3]ˣ) : ℚ_[3]) - ((1 : ℚ_[3]ˣ) : ℚ_[3]) ≠ 0 := by norm_num
    have hf1 : f 1 = 4 := by
      dsimp only [f]
      rw [ite_eq_left (by simp)]
      norm_num
    have hden : 4 * nonarchRatPow id (f 1) 2 2 - nonarchRatPow id (f 1) 2 2 ≠ 0 := by
      rw [nonarchRatPow_two_two, hf1]
      norm_num
    have hzero := hrec 1 1 hp hm hden
    rw [diffOpNonarch_two_self (by norm_num : (3 : ℚ_[3]) ≠ 0)
      (by norm_num : (3 : ℚ_[3]) ≠ 0) f 1, mul_one] at hzero
    have hfu3 : f u3 = 1 / 9 := by
      dsimp only [f]
      have h3n : ‖(u3 : ℚ_[3])‖ ≠ 1 := by
        simp only [u3, Units.val_mk0, norm_three_padic3]
        norm_num
      rw [ite_eq_right h3n]
      simp only [u3, Units.val_mk0]
      norm_num
    rw [hfu3, hf1] at hzero
    norm_num at hzero
  obtain ⟨g, ⟨hg_lim, hg_recip, _, _, _, _⟩⟩ :=
    nonarch_stability_general_two (by norm_num : (3 : ℚ_[3]) ≠ 0) (by norm_num : (3 : ℚ_[3]) ≠ 0)
      G hG_nonneg hG_lim f hf_ne hf_bound
  have hg_eq : g = (fun x : ℚ_[3]ˣ ↦ 1 / (x : ℚ_[3]) ^ 2) := by
    ext x
    obtain ⟨N, hN⟩ := eventually_inv_three_pow_norm_ne_one (x : ℚ_[3])
    have hev : ∀ᶠ m in Filter.atTop,
        (1 / (3 : ℚ_[3]) ^ 2) ^ m * f (u3⁻¹ ^ m * x) = 1 / (x : ℚ_[3]) ^ 2 := by
      rw [Filter.eventually_atTop]
      refine ⟨N, fun m hm ↦ ?_⟩
      have hnm : ‖((u3⁻¹ ^ m * x : ℚ_[3]ˣ) : ℚ_[3])‖ ≠ 1 := by
        rw [Units.val_mul]
        exact hN m hm
      dsimp only [f]
      rw [ite_eq_right hnm, add_zero]
      simp only [u3, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
        Units.val_mk0]
      have hxne : (x : ℚ_[3]) ≠ 0 := x.ne_zero
      rw [show (1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 2 = (1 / (3 : ℚ_[3])) ^ 2 by norm_num, ← pow_mul,
        mul_comm 2 m, pow_mul]
      field_simp
    exact tendsto_nhds_unique (hg_lim x) (tendsto_const_nhds.congr' (hev.mono fun _ hm ↦ hm.symm))
  have hf1 : f 1 = 4 := by
    dsimp only [f]
    rw [ite_eq_left (by simp)]
    norm_num
  have hg1 : g 1 = 1 := by
    rw [hg_eq]
    norm_num
  exact ⟨f, G, hf_ne, hG_nonneg, hG_lim, hf_bound, hnot_recip, g, hg_recip, hg_eq, by
    rw [hf1, hg1]
    have h41 : (4 : ℚ_[3]) - 1 = 3 := by norm_num
    rw [h41, norm_three_padic3]⟩

/-- Non-degenerate nowhere-zero non-reciprocal witness in `ℚ_[3]` directly invoking general-`l`
`nonarch_stability_general` at `l = 1` and `root = id`: `f(x) = 1 / x + (if ‖x‖ = 1 then 3 else 0)`
vanishes nowhere, satisfies the guarded stability bound, is not a reciprocal solution, and converges
under backward iteration to the nonzero reciprocal limit `g(x) = 1 / x` with
`‖f 1 - g 1‖ = 1 / 3`. -/
theorem nonarch_stability_general_padic3_witness :
    ∃ (f : ℚ_[3]ˣ → ℚ_[3]) (G : ℚ_[3]ˣ → ℚ_[3]ˣ → ℝ),
      (∀ x : ℚ_[3]ˣ, f x ≠ 0) ∧
      (∀ x y : ℚ_[3]ˣ, 0 ≤ G x y) ∧
      (∀ x y : ℚ_[3]ˣ, Filter.Tendsto
        (fun m : ℕ ↦ ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 1‖ ^ m *
          G ((Units.mk0 (3 : ℚ_[3]) (by norm_num))⁻¹ ^ (m + 1) * x)
            ((Units.mk0 (3 : ℚ_[3]) (by norm_num))⁻¹ ^ (m + 1) * y))
        Filter.atTop (nhds 0)) ∧
      (∀ x y : ℚ_[3]ˣ,
        2 * (x : ℚ_[3]) + (y : ℚ_[3]) ≠ 0 →
        2 * (x : ℚ_[3]) - (y : ℚ_[3]) ≠ 0 →
        4 * nonarchRatPow id (f y) 2 1 - nonarchRatPow id (f x) 2 1 ≠ 0 →
        ‖diffOpNonarch 1 id f x y‖ ≤ G x y) ∧
      ¬ IsReciprocalEqNonarch 1 id f ∧
      ∃ g : ℚ_[3]ˣ → ℚ_[3],
        IsReciprocalEqNonarch 1 id g ∧
        g = (fun x : ℚ_[3]ˣ ↦ 1 / (x : ℚ_[3])) ∧
        ‖f 1 - g 1‖ = 1 / 3 := by
  classical
  set u3 : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
  let f : ℚ_[3]ˣ → ℚ_[3] := fun x ↦ 1 / (x : ℚ_[3]) + (if ‖(x : ℚ_[3])‖ = 1 then 3 else 0)
  let G : ℚ_[3]ˣ → ℚ_[3]ˣ → ℝ := fun x y ↦
    if ‖2 * (x : ℚ_[3]) + (y : ℚ_[3])‖ = 1 ∨ ‖2 * (x : ℚ_[3]) - (y : ℚ_[3])‖ = 1 ∨
        ‖(x : ℚ_[3])‖ = 1 ∨ ‖(y : ℚ_[3])‖ = 1
    then ‖diffOpNonarch 1 id f x y‖ else 0
  have hf_ne : ∀ x : ℚ_[3]ˣ, f x ≠ 0 := by
    intro x
    dsimp only [f]
    split_ifs with hx
    · have h1 : ‖1 / (x : ℚ_[3])‖ = 1 := by
        rw [one_div, norm_inv, hx, inv_one]
      have hne : ‖1 / (x : ℚ_[3])‖ ≠ ‖(3 : ℚ_[3])‖ := by
        rw [h1, norm_three_padic3]
        norm_num
      have hnorm : ‖1 / (x : ℚ_[3]) + (3 : ℚ_[3])‖ = 1 := by
        rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, h1, norm_three_padic3]
        norm_num
      exact norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
    · rw [add_zero]
      exact one_div_ne_zero x.ne_zero
  have hG_nonneg : ∀ x y : ℚ_[3]ˣ, 0 ≤ G x y := by
    intro x y
    dsimp only [G]
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  have hG_lim : ∀ x y : ℚ_[3]ˣ, Filter.Tendsto
      (fun m : ℕ ↦ ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 1‖ ^ m *
        G (u3⁻¹ ^ (m + 1) * x) (u3⁻¹ ^ (m + 1) * y))
      Filter.atTop (nhds 0) := by
    intro x y
    obtain ⟨N1, hN1⟩ := eventually_inv_three_pow_norm_ne_one (2 * (x : ℚ_[3]) + (y : ℚ_[3]))
    obtain ⟨N2, hN2⟩ := eventually_inv_three_pow_norm_ne_one (2 * (x : ℚ_[3]) - (y : ℚ_[3]))
    obtain ⟨N3, hN3⟩ := eventually_inv_three_pow_norm_ne_one (x : ℚ_[3])
    obtain ⟨N4, hN4⟩ := eventually_inv_three_pow_norm_ne_one (y : ℚ_[3])
    refine tendsto_atTop_of_eventually_const (i₀ := max (max N1 N2) (max N3 N4)) fun m hm ↦ ?_
    have hm1 : N1 ≤ m + 1 :=
      Nat.le_succ_of_le (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm)
    have hm2 : N2 ≤ m + 1 :=
      Nat.le_succ_of_le (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm)
    have hm3 : N3 ≤ m + 1 :=
      Nat.le_succ_of_le (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm)
    have hm4 : N4 ≤ m + 1 :=
      Nat.le_succ_of_le (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm)
    have hG0 : G (u3⁻¹ ^ (m + 1) * x) (u3⁻¹ ^ (m + 1) * y) = 0 := by
      dsimp only [G]
      have ha : 2 * ((u3⁻¹ ^ (m + 1) * x : ℚ_[3]ˣ) : ℚ_[3]) +
          ((u3⁻¹ ^ (m + 1) * y : ℚ_[3]ˣ) : ℚ_[3]) =
          ((u3⁻¹ ^ (m + 1) : ℚ_[3]ˣ) : ℚ_[3]) * (2 * (x : ℚ_[3]) + (y : ℚ_[3])) := by
        simp only [Units.val_mul]; ring
      have hb : 2 * ((u3⁻¹ ^ (m + 1) * x : ℚ_[3]ˣ) : ℚ_[3]) -
          ((u3⁻¹ ^ (m + 1) * y : ℚ_[3]ˣ) : ℚ_[3]) =
          ((u3⁻¹ ^ (m + 1) : ℚ_[3]ˣ) : ℚ_[3]) * (2 * (x : ℚ_[3]) - (y : ℚ_[3])) := by
        simp only [Units.val_mul]; ring
      rw [ha, hb, Units.val_mul, Units.val_mul]
      split_ifs with h
      · exfalso
        rcases h with h | h | h | h
        · exact hN1 (m + 1) hm1 h
        · exact hN2 (m + 1) hm2 h
        · exact hN3 (m + 1) hm3 h
        · exact hN4 (m + 1) hm4 h
      · rfl
    rw [hG0, mul_zero]
  have hf_bound : ∀ x y : ℚ_[3]ˣ,
      2 * (x : ℚ_[3]) + (y : ℚ_[3]) ≠ 0 →
      2 * (x : ℚ_[3]) - (y : ℚ_[3]) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 1 - nonarchRatPow id (f x) 2 1 ≠ 0 →
      ‖diffOpNonarch 1 id f x y‖ ≤ G x y := by
    intro x y hplus hminus hden
    dsimp only [G]
    split_ifs with h
    · exact le_rfl
    · push Not at h
      rcases h with ⟨h1, h2, hx, hy⟩
      let f0 : ℚ_[3]ˣ → ℚ_[3] := fun z ↦ 1 / (z : ℚ_[3])
      have hagree : ∀ z : ℚ_[3]ˣ, ‖(z : ℚ_[3])‖ ≠ 1 → f z = f0 z := by
        intro z hz
        simp only [f, f0, ite_eq_right hz, add_zero]
      have hdiff0 : diffOpNonarch 1 id f x y = diffOpNonarch 1 id f0 x y := by
        rw [diffOpNonarch_eq_of_ne 1 id f hplus hminus,
          diffOpNonarch_eq_of_ne 1 id f0 hplus hminus,
          hagree _ (by simpa only [Units.val_mk0] using h1),
          hagree _ (by simpa only [Units.val_mk0] using h2),
          hagree x hx, hagree y hy]
      have hden0 : 4 * nonarchRatPow id (f0 y) 2 1 - nonarchRatPow id (f0 x) 2 1 ≠ 0 := by
        rw [← hagree x hx, ← hagree y hy]
        exact hden
      rw [hdiff0, isReciprocalEqNonarch_one_const_div id (1 : ℚ_[3]) x y hplus hminus hden0,
        norm_zero]
  have hnot_recip : ¬ IsReciprocalEqNonarch 1 id f := by
    intro hrec
    rw [isReciprocalEqNonarch_def] at hrec
    have hp : 2 * ((1 : ℚ_[3]ˣ) : ℚ_[3]) + ((1 : ℚ_[3]ˣ) : ℚ_[3]) ≠ 0 := by norm_num
    have hm : 2 * ((1 : ℚ_[3]ˣ) : ℚ_[3]) - ((1 : ℚ_[3]ˣ) : ℚ_[3]) ≠ 0 := by norm_num
    have hf1 : f 1 = 4 := by
      dsimp only [f]
      rw [ite_eq_left (by simp)]
      norm_num
    have hden : 4 * nonarchRatPow id (f 1) 2 1 - nonarchRatPow id (f 1) 2 1 ≠ 0 := by
      simp only [nonarchRatPow_of_dvd id _ (by decide : 1 ∣ 2), Nat.div_one, hf1]
      norm_num
    have hzero := hrec 1 1 hp hm hden
    rw [diffOpNonarch_self (by norm_num : (3 : ℚ_[3]) ≠ 0)
      (by norm_num : (3 : ℚ_[3]) ≠ 0) (by norm_num : 0 < 1) id f (hf_ne 1) (by simp),
      mul_one] at hzero
    have hfu3 : f u3 = 1 / 3 := by
      dsimp only [f]
      have h3n : ‖(u3 : ℚ_[3])‖ ≠ 1 := by
        simp only [u3, Units.val_mk0, norm_three_padic3]
        norm_num
      rw [ite_eq_right h3n]
      simp only [u3, Units.val_mk0, add_zero]
    rw [hfu3, hf1] at hzero
    norm_num at hzero
  obtain ⟨g, ⟨hg_lim, hg_recip, _, _, _, _⟩⟩ :=
    nonarch_stability_general (by norm_num : (3 : ℚ_[3]) ≠ 0) (by norm_num : (3 : ℚ_[3]) ≠ 0)
      (by norm_num : 0 < 1) id G hG_nonneg hG_lim f hf_ne (fun _ ↦ by simp)
      (fun _ _ ↦ continuousAt_id) (fun _ ↦ by simp) hf_bound
  have hg_eq : g = (fun x : ℚ_[3]ˣ ↦ 1 / (x : ℚ_[3])) := by
    ext x
    obtain ⟨N, hN⟩ := eventually_inv_three_pow_norm_ne_one (x : ℚ_[3])
    have hev : ∀ᶠ m in Filter.atTop,
        (1 / (3 : ℚ_[3]) ^ 1) ^ m * f (u3⁻¹ ^ m * x) = 1 / (x : ℚ_[3]) := by
      rw [Filter.eventually_atTop]
      refine ⟨N, fun m hm ↦ ?_⟩
      have hnm : ‖((u3⁻¹ ^ m * x : ℚ_[3]ˣ) : ℚ_[3])‖ ≠ 1 := by
        rw [Units.val_mul]
        exact hN m hm
      dsimp only [f]
      rw [ite_eq_right hnm, add_zero]
      simp only [u3, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
        Units.val_mk0]
      have hxne : (x : ℚ_[3]) ≠ 0 := x.ne_zero
      field_simp
    exact tendsto_nhds_unique (hg_lim x) (tendsto_const_nhds.congr' (hev.mono fun _ hm ↦ hm.symm))
  have hf1 : f 1 = 4 := by
    dsimp only [f]
    rw [ite_eq_left (by simp)]
    norm_num
  have hg1 : g 1 = 1 := by
    rw [hg_eq]
    norm_num
  exact ⟨f, G, hf_ne, hG_nonneg, hG_lim, hf_bound, hnot_recip, g, hg_recip, hg_eq, by
    rw [hf1, hg1]
    have h41 : (4 : ℚ_[3]) - 1 = 3 := by norm_num
    rw [h41, norm_three_padic3]⟩

/-- Non-degenerate nowhere-zero non-reciprocal witness in `ℚ_[3]` directly invoking
`nonarch_stability_forward_two`: the constant map `f(x) = 1` vanishes nowhere, satisfies
`‖diffOpNonarch 2 id f x y‖ ≤ 9` on the well-defined domain, is not a reciprocal solution, and
converges under forward iteration to `g = 0` with `‖f 1 - g 1‖ = 1`. -/
theorem nonarch_stability_forward_padic3_witness :
    ∃ (f : ℚ_[3]ˣ → ℚ_[3]) (G : ℚ_[3]ˣ → ℚ_[3]ˣ → ℝ),
      (∀ x : ℚ_[3]ˣ, f x ≠ 0) ∧
      (∀ x y : ℚ_[3]ˣ, 0 ≤ G x y) ∧
      (∀ x y : ℚ_[3]ˣ, Filter.Tendsto
        (fun m : ℕ ↦ ‖(3 : ℚ_[3]) ^ (2 * (m + 1))‖ *
          G (Units.mk0 (3 : ℚ_[3]) (by norm_num) ^ m * x)
            (Units.mk0 (3 : ℚ_[3]) (by norm_num) ^ m * y))
        Filter.atTop (nhds 0)) ∧
      (∀ x y : ℚ_[3]ˣ,
        2 * (x : ℚ_[3]) + (y : ℚ_[3]) ≠ 0 →
        2 * (x : ℚ_[3]) - (y : ℚ_[3]) ≠ 0 →
        4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
        ‖diffOpNonarch 2 id f x y‖ ≤ G x y) ∧
      ¬ IsReciprocalEqNonarch 2 id f ∧
      ∃ g : ℚ_[3]ˣ → ℚ_[3],
        IsReciprocalEqNonarch 2 id g ∧
        (∀ x : ℚ_[3]ˣ, g (Units.mk0 (3 : ℚ_[3]) (by norm_num) * x) =
          (1 / (3 : ℚ_[3]) ^ 2) * g x) ∧
        ‖f 1 - g 1‖ = 1 := by
  let f : ℚ_[3]ˣ → ℚ_[3] := fun _ ↦ 1
  let G : ℚ_[3]ˣ → ℚ_[3]ˣ → ℝ := fun _ _ ↦ 9
  have hf_ne : ∀ x : ℚ_[3]ˣ, f x ≠ 0 := fun _ ↦ one_ne_zero
  have hG_lim : ∀ x y : ℚ_[3]ˣ, Filter.Tendsto
      (fun m : ℕ ↦ ‖(3 : ℚ_[3]) ^ (2 * (m + 1))‖ *
        G (Units.mk0 (3 : ℚ_[3]) (by norm_num) ^ m * x)
          (Units.mk0 (3 : ℚ_[3]) (by norm_num) ^ m * y))
      Filter.atTop (nhds 0) := by
    intro _ _
    have heq : (fun m : ℕ ↦ ‖(3 : ℚ_[3]) ^ (2 * (m + 1))‖ * (9 : ℝ)) =
        fun m : ℕ ↦ 1 * (1 / 9 : ℝ) ^ m := by
      ext m
      rw [norm_pow, pow_mul, ← norm_pow, pow_succ', norm_three_sq_padic3]
      ring
    rw [heq]
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hf_bound : ∀ x y : ℚ_[3]ˣ,
      2 * (x : ℚ_[3]) + (y : ℚ_[3]) ≠ 0 →
      2 * (x : ℚ_[3]) - (y : ℚ_[3]) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤ G x y := by
    intro x y _ _ _
    refine (diffOpNonarch_const_bound (1 : ℚ_[3]) x y).trans ?_
    have hquot : (2 * (1 : ℚ_[3]) * 1 * (4 * 1 + 1)) / (4 * 1 - 1) ^ 2 = (10 : ℚ_[3]) / 9 := by
      norm_num
    rw [norm_one, hquot, norm_ten_div_nine_padic3]
    norm_num
  have hnot_recip : ¬ IsReciprocalEqNonarch 2 id f :=
    not_isReciprocalEqNonarch_const (by norm_num : (3 : ℚ_[3]) ≠ 0)
      (by norm_num : (2 : ℚ_[3]) ≠ 0) (by norm_num : (3 : ℚ_[3]) ≠ 0) one_ne_zero
  obtain ⟨g, ⟨_, hg_recip, hg_scale, hg_bound, hg_uniq⟩⟩ :=
    nonarch_stability_forward_two (by norm_num : (3 : ℚ_[3]) ≠ 0) (by norm_num : (3 : ℚ_[3]) ≠ 0)
      G (fun _ _ ↦ by norm_num) hG_lim f hf_ne hf_bound
  have hg_zero : g = 0 := by
    have h0_rec : IsReciprocalEqNonarch 2 id (0 : ℚ_[3]ˣ → ℚ_[3]) := by
      convert isReciprocalEqNonarch_const_div_sq id (0 : ℚ_[3]) using 1
      ext x
      simp
    refine (hg_uniq 0 h0_rec (fun _ ↦ by simp) fun x ↦ ?_).symm
    simp only [Pi.zero_apply, sub_zero, f, norm_one]
    have h0 : ‖(3 : ℚ_[3]) ^ (2 * (0 + 1))‖ *
        G (Units.mk0 (3 : ℚ_[3]) (by norm_num) ^ 0 * x)
          (Units.mk0 (3 : ℚ_[3]) (by norm_num) ^ 0 * x) = 1 := by
      dsimp only [G]
      rw [norm_three_sq_padic3]
      norm_num
    exact h0 ▸ le_ciSup (hG_lim x x).bddAbove_range 0
  exact ⟨f, G, hf_ne, fun _ _ ↦ by norm_num, hG_lim, hf_bound, hnot_recip, g, hg_recip, hg_scale, by
    rw [hg_zero]
    simp [f]⟩

/-- Complete counterexample in `ℚ_[3]` refuting the uniqueness claim in `Theorem \ref{theo2}`
(`main.tex` lines 288–298) when vanishing solutions are permitted: under ALL hypotheses of
`Theorem \ref{theo2}` INCLUDING the asymptotic decay condition (\ref{c0}), for
`f = g₂ = fun x ↦ if ‖x‖ ≤ 1 / 3 then 1 / x ^ 2 else 0` and
`G(x, y) = (if ‖x‖ ≤ 1 then 1 / ‖3 * x‖ ^ 2 else 0) + (if ‖y‖ ≤ 1 then 1 / ‖3 * y‖ ^ 2 else 0)`,
both `g₁ = 0` and `g₂` are global reciprocal solutions satisfying the Theorem 2 bound (\ref{c2}),
yet `g₁ ≠ g₂`. -/
theorem counterexample_theo2_vanishing_padic3 :
    let u3 : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
    let g₂ : ℚ_[3]ˣ → ℚ_[3] := fun x ↦ if ‖(x : ℚ_[3])‖ ≤ 1 / 3 then 1 / (x : ℚ_[3]) ^ 2 else 0
    let f : ℚ_[3]ˣ → ℚ_[3] := g₂
    let g₁ : ℚ_[3]ˣ → ℚ_[3] := fun _ ↦ 0
    let G : ℚ_[3]ˣ → ℚ_[3]ˣ → ℝ := fun x y ↦
      (if ‖(x : ℚ_[3])‖ ≤ 1 then 1 / ‖3 * (x : ℚ_[3])‖ ^ 2 else 0) +
        (if ‖(y : ℚ_[3])‖ ≤ 1 then 1 / ‖3 * (y : ℚ_[3])‖ ^ 2 else 0)
    (∀ x y : ℚ_[3]ˣ, 0 ≤ G x y) ∧
    (∀ x y : ℚ_[3]ˣ, Filter.Tendsto
      (fun m : ℕ ↦ ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 2‖ ^ m *
        G (u3⁻¹ ^ (m + 1) * x) (u3⁻¹ ^ (m + 1) * y))
      Filter.atTop (nhds 0)) ∧
    IsReciprocalEqNonarch 2 id g₁ ∧
    IsReciprocalEqNonarch 2 id g₂ ∧
    (∀ x y : ℚ_[3]ˣ,
      2 * (x : ℚ_[3]) + (y : ℚ_[3]) ≠ 0 →
      2 * (x : ℚ_[3]) - (y : ℚ_[3]) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤ G x y) ∧
    (∀ x : ℚ_[3]ˣ, ‖f x - g₁ x‖ ≤
      ⨆ k : ℕ, ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 2‖ ^ (k + 1) *
        G (u3⁻¹ ^ (k + 1) * x) (u3⁻¹ ^ (k + 1) * x)) ∧
    (∀ x : ℚ_[3]ˣ, ‖f x - g₂ x‖ ≤
      ⨆ k : ℕ, ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 2‖ ^ (k + 1) *
        G (u3⁻¹ ^ (k + 1) * x) (u3⁻¹ ^ (k + 1) * x)) ∧
    g₁ ≠ g₂ := by
  classical
  intro u3 g₂ f g₁ G
  have hG_nonneg : ∀ x y : ℚ_[3]ˣ, 0 ≤ G x y := by
    intro x y
    dsimp only [G]
    refine add_nonneg ?_ ?_
    · split_ifs
      · positivity
      · exact le_rfl
    · split_ifs
      · positivity
      · exact le_rfl
  have hG_ev : ∀ x y : ℚ_[3]ˣ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      G (u3⁻¹ ^ (m + 1) * x) (u3⁻¹ ^ (m + 1) * y) = 0 := by
    intro x y
    obtain ⟨Nx, hNx⟩ := eventually_inv_three_pow_norm_gt_one (x : ℚ_[3]) x.ne_zero
    obtain ⟨Ny, hNy⟩ := eventually_inv_three_pow_norm_gt_one (y : ℚ_[3]) y.ne_zero
    refine ⟨max Nx Ny, fun m hm ↦ ?_⟩
    have hmx : ¬ (‖((u3⁻¹ ^ (m + 1) * x : ℚ_[3]ˣ) : ℚ_[3])‖ ≤ 1) := by
      rw [Units.val_mul]
      exact not_le_of_gt (hNx (m + 1) (Nat.le_succ_of_le (le_trans (le_max_left _ _) hm)))
    have hmy : ¬ (‖((u3⁻¹ ^ (m + 1) * y : ℚ_[3]ˣ) : ℚ_[3])‖ ≤ 1) := by
      rw [Units.val_mul]
      exact not_le_of_gt (hNy (m + 1) (Nat.le_succ_of_le (le_trans (le_max_right _ _) hm)))
    simp only [G, ite_eq_right hmx, ite_eq_right hmy, add_zero]
  have hG_lim : ∀ x y : ℚ_[3]ˣ, Filter.Tendsto
      (fun m : ℕ ↦ ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 2‖ ^ m *
        G (u3⁻¹ ^ (m + 1) * x) (u3⁻¹ ^ (m + 1) * y))
      Filter.atTop (nhds 0) := by
    intro x y
    obtain ⟨N, hN⟩ := hG_ev x y
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ ?_
    rw [hN m hm, mul_zero]
  have hg1_rec : IsReciprocalEqNonarch 2 id g₁ := by
    convert isReciprocalEqNonarch_const_div_sq id (0 : ℚ_[3]) using 1
    ext x
    simp [g₁]
  have hg2_rec : IsReciprocalEqNonarch 2 id g₂ := by
    rw [isReciprocalEqNonarch_def]
    intro x y hplus hminus hden
    by_cases hx : ‖(x : ℚ_[3])‖ ≤ 1 / 3
    · by_cases hy : ‖(y : ℚ_[3])‖ ≤ 1 / 3
      · have hp_le : ‖(Units.mk0 (2 * (x : ℚ_[3]) + (y : ℚ_[3])) hplus : ℚ_[3])‖ ≤ 1 / 3 := by
          simp only [Units.val_mk0]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hy)
          rw [norm_mul, norm_two_padic3, one_mul]
          exact hx
        have hm_le : ‖(Units.mk0 (2 * (x : ℚ_[3]) - (y : ℚ_[3])) hminus : ℚ_[3])‖ ≤ 1 / 3 := by
          simp only [Units.val_mk0]
          refine (norm_sub_le_max_ultrametric _ _).trans (max_le ?_ hy)
          rw [norm_mul, norm_two_padic3, one_mul]
          exact hx
        let g0 : ℚ_[3]ˣ → ℚ_[3] := fun z ↦ 1 / (z : ℚ_[3]) ^ 2
        have hagree : ∀ z : ℚ_[3]ˣ, ‖(z : ℚ_[3])‖ ≤ 1 / 3 → g₂ z = g0 z := by
          intro z hz
          exact ite_eq_left hz
        have hdiff0 : diffOpNonarch 2 id g₂ x y = diffOpNonarch 2 id g0 x y := by
          rw [diffOpNonarch_eq_of_ne 2 id g₂ hplus hminus,
            diffOpNonarch_eq_of_ne 2 id g0 hplus hminus,
            hagree _ hp_le, hagree _ hm_le, hagree x hx, hagree y hy]
        have hden0 : 4 * nonarchRatPow id (g0 y) 2 2 - nonarchRatPow id (g0 x) 2 2 ≠ 0 := by
          rw [← hagree x hx, ← hagree y hy]
          exact hden
        rw [hdiff0]
        exact isReciprocalEqNonarch_const_div_sq id (1 : ℚ_[3]) x y hplus hminus hden0
      · have hy_gt : 1 / 3 < ‖(y : ℚ_[3])‖ := lt_of_not_ge hy
        have hne_y : ‖2 * (x : ℚ_[3])‖ ≠ ‖(y : ℚ_[3])‖ := by
          rw [norm_mul, norm_two_padic3, one_mul]
          linarith
        have hne_ny : ‖2 * (x : ℚ_[3])‖ ≠ ‖-(y : ℚ_[3])‖ := by
          rw [norm_neg]
          exact hne_y
        have hp_gt : ¬ (‖(Units.mk0 (2 * (x : ℚ_[3]) + (y : ℚ_[3])) hplus : ℚ_[3])‖ ≤ 1 / 3) := by
          simp only [Units.val_mk0]
          rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne_y]
          exact not_le_of_gt (lt_of_lt_of_le hy_gt (le_max_right _ _))
        have hm_gt : ¬ (‖(Units.mk0 (2 * (x : ℚ_[3]) - (y : ℚ_[3])) hminus : ℚ_[3])‖ ≤ 1 / 3) := by
          simp only [Units.val_mk0, sub_eq_add_neg]
          rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne_ny, norm_neg]
          exact not_le_of_gt (lt_of_lt_of_le hy_gt (le_max_right _ _))
        rw [diffOpNonarch_eq_of_ne 2 id g₂ hplus hminus]
        have hgp : g₂ (Units.mk0 (2 * (x : ℚ_[3]) + (y : ℚ_[3])) hplus) = 0 := ite_eq_right hp_gt
        have hgm : g₂ (Units.mk0 (2 * (x : ℚ_[3]) - (y : ℚ_[3])) hminus) = 0 := ite_eq_right hm_gt
        have hgy : g₂ y = 0 := ite_eq_right hy
        rw [hgp, hgm, hgy]
        simp
    · by_cases hy : ‖(y : ℚ_[3])‖ ≤ 1 / 3
      · have hx_gt : 1 / 3 < ‖(x : ℚ_[3])‖ := lt_of_not_ge hx
        have hne_y : ‖2 * (x : ℚ_[3])‖ ≠ ‖(y : ℚ_[3])‖ := by
          rw [norm_mul, norm_two_padic3, one_mul]
          linarith
        have hne_ny : ‖2 * (x : ℚ_[3])‖ ≠ ‖-(y : ℚ_[3])‖ := by
          rw [norm_neg]
          exact hne_y
        have hp_gt : ¬ (‖(Units.mk0 (2 * (x : ℚ_[3]) + (y : ℚ_[3])) hplus : ℚ_[3])‖ ≤ 1 / 3) := by
          simp only [Units.val_mk0]
          rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne_y, norm_mul, norm_two_padic3,
            one_mul]
          exact not_le_of_gt (lt_of_lt_of_le hx_gt (le_max_left _ _))
        have hm_gt : ¬ (‖(Units.mk0 (2 * (x : ℚ_[3]) - (y : ℚ_[3])) hminus : ℚ_[3])‖ ≤ 1 / 3) := by
          simp only [Units.val_mk0, sub_eq_add_neg]
          rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne_ny, norm_mul, norm_two_padic3,
            one_mul]
          exact not_le_of_gt (lt_of_lt_of_le hx_gt (le_max_left _ _))
        rw [diffOpNonarch_eq_of_ne 2 id g₂ hplus hminus]
        have hgp : g₂ (Units.mk0 (2 * (x : ℚ_[3]) + (y : ℚ_[3])) hplus) = 0 := ite_eq_right hp_gt
        have hgm : g₂ (Units.mk0 (2 * (x : ℚ_[3]) - (y : ℚ_[3])) hminus) = 0 := ite_eq_right hm_gt
        have hgx : g₂ x = 0 := ite_eq_right hx
        rw [hgp, hgm, hgx]
        simp
      · exfalso
        have hgx : g₂ x = 0 := ite_eq_right hx
        have hgy : g₂ y = 0 := ite_eq_right hy
        rw [nonarchRatPow_two_two, nonarchRatPow_two_two, hgx, hgy] at hden
        norm_num at hden
  have hbdd : ∀ x : ℚ_[3]ˣ, BddAbove (Set.range fun k : ℕ ↦
      ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 2‖ ^ (k + 1) *
        G (u3⁻¹ ^ (k + 1) * x) (u3⁻¹ ^ (k + 1) * x)) := by
    intro x
    obtain ⟨N, hN⟩ := hG_ev x x
    have htend : Filter.Tendsto (fun k : ℕ ↦
        ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 2‖ ^ (k + 1) *
          G (u3⁻¹ ^ (k + 1) * x) (u3⁻¹ ^ (k + 1) * x)) Filter.atTop (nhds 0) :=
      tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ by rw [hN k hk, mul_zero]
    exact htend.bddAbove_range
  refine ⟨hG_nonneg, hG_lim, hg1_rec, hg2_rec, ?_, ?_, ?_, ?_⟩
  · intro x y hplus hminus hden
    rw [hg2_rec x y hplus hminus hden, norm_zero]
    exact hG_nonneg x y
  · intro x
    by_cases hx : ‖(x : ℚ_[3])‖ ≤ 1 / 3
    · have h0_le : ‖f x - g₁ x‖ ≤
          ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 2‖ ^ (0 + 1) *
            G (u3⁻¹ ^ (0 + 1) * x) (u3⁻¹ ^ (0 + 1) * x) := by
        have hfx : f x = 1 / (x : ℚ_[3]) ^ 2 := ite_eq_left hx
        rw [hfx]
        simp only [g₁, sub_zero, one_div, norm_inv, norm_pow, norm_three_padic3, zero_add, pow_one]
        have hu1x : ‖((u3⁻¹ * x : ℚ_[3]ˣ) : ℚ_[3])‖ ≤ 1 := by
          simp only [u3, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, norm_mul,
            norm_inv, norm_three_padic3, one_div, inv_inv]
          linarith
        have h3u1x : ‖3 * ((u3⁻¹ * x : ℚ_[3]ˣ) : ℚ_[3])‖ = ‖(x : ℚ_[3])‖ := by
          have heq : 3 * ((u3⁻¹ * x : ℚ_[3]ˣ) : ℚ_[3]) = (x : ℚ_[3]) := by
            simp only [u3, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
            field_simp
          rw [heq]
        have hG0 : G (u3⁻¹ * x) (u3⁻¹ * x) = 2 / ‖(x : ℚ_[3])‖ ^ 2 := by
          dsimp only [G]
          rw [ite_eq_left hu1x, h3u1x]
          ring
        rw [hG0]
        have hpos : 0 ≤ (‖(x : ℚ_[3])‖ ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
        have h9 : ((3⁻¹ : ℝ) ^ 2)⁻¹ = 9 := by norm_num
        rw [h9, div_eq_mul_inv]
        linarith
      exact h0_le.trans (le_ciSup (hbdd x) 0)
    · have hfx : f x = 0 := ite_eq_right hx
      simp only [hfx, g₁, sub_self, norm_zero]
      have hterm0 : 0 ≤ ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 2‖ ^ (0 + 1) *
          G (u3⁻¹ ^ (0 + 1) * x) (u3⁻¹ ^ (0 + 1) * x) :=
        mul_nonneg (pow_nonneg (norm_nonneg _) _) (hG_nonneg _ _)
      exact hterm0.trans (le_ciSup (hbdd x) 0)
  · intro x
    simp only [f, g₂, sub_self, norm_zero]
    have hterm0 : 0 ≤ ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 2‖ ^ (0 + 1) *
        G (u3⁻¹ ^ (0 + 1) * x) (u3⁻¹ ^ (0 + 1) * x) :=
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (hG_nonneg _ _)
    exact hterm0.trans (le_ciSup (hbdd x) 0)
  · intro h
    have hu3 := congr_fun h u3
    have hu3_le : ‖(u3 : ℚ_[3])‖ ≤ 1 / 3 := by
      simp only [u3, Units.val_mk0, norm_three_padic3, le_rfl]
    simp only [g₁, g₂, ite_eq_left hu3_le, u3, Units.val_mk0] at hu3
    norm_num at hu3

/-- Sharpness witness in `ℚ_[3]` for `Theorem \ref{theo2}` (`main.tex` lines 288–298) at the
critical exponent `a = -2`, where the asymptotic decay condition (\ref{c0}) fails: for `f = 0` and
`G(x, y) = ‖x‖ ^ (-2) + ‖y‖ ^ (-2)`, both `g₁ = 0` and `g₂(x) = 1 / x ^ 2` are global reciprocal
solutions satisfying the Theorem 2 bound (\ref{c2}), yet `g₁ ≠ g₂`. -/
theorem counterexample_theo2_uniqueness_padic3 :
    let G : ℚ_[3]ˣ → ℚ_[3]ˣ → ℝ :=
      fun x y ↦ ‖(x : ℚ_[3])‖ ^ (-2 : ℝ) + ‖(y : ℚ_[3])‖ ^ (-2 : ℝ)
    let f : ℚ_[3]ˣ → ℚ_[3] := fun _ ↦ 0
    let g₁ : ℚ_[3]ˣ → ℚ_[3] := fun _ ↦ 0
    let g₂ : ℚ_[3]ˣ → ℚ_[3] := fun x ↦ 1 / (x : ℚ_[3]) ^ 2
    (∀ x y : ℚ_[3]ˣ,
      2 * (x : ℚ_[3]) + (y : ℚ_[3]) ≠ 0 →
      2 * (x : ℚ_[3]) - (y : ℚ_[3]) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤ G x y) ∧
    IsReciprocalEqNonarch 2 id g₁ ∧
    IsReciprocalEqNonarch 2 id g₂ ∧
    (∀ x : ℚ_[3]ˣ, ‖f x - g₁ x‖ ≤
      ⨆ k : ℕ, ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 2‖ ^ (k + 1) *
        G ((Units.mk0 (3 : ℚ_[3]) (by norm_num))⁻¹ ^ (k + 1) * x)
          ((Units.mk0 (3 : ℚ_[3]) (by norm_num))⁻¹ ^ (k + 1) * x)) ∧
    (∀ x : ℚ_[3]ˣ, ‖f x - g₂ x‖ ≤
      ⨆ k : ℕ, ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 2‖ ^ (k + 1) *
        G ((Units.mk0 (3 : ℚ_[3]) (by norm_num))⁻¹ ^ (k + 1) * x)
          ((Units.mk0 (3 : ℚ_[3]) (by norm_num))⁻¹ ^ (k + 1) * x)) ∧
    g₁ ≠ g₂ := by
  intro G f g₁ g₂
  set u3 : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
  have hterm : ∀ (k : ℕ) (x : ℚ_[3]ˣ),
      ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 2‖ ^ (k + 1) *
        G (u3⁻¹ ^ (k + 1) * x) (u3⁻¹ ^ (k + 1) * x) = 2 * ‖(x : ℚ_[3])‖ ^ (-2 : ℝ) := by
    intro k x
    dsimp only [G]
    rw [norm_one_div_three_sq_padic3]
    have hx : ‖((u3⁻¹ ^ (k + 1) * x : ℚ_[3]ˣ) : ℚ_[3])‖ ^ (-2 : ℝ) =
        ((1 : ℝ) / 9) ^ (k + 1) * ‖(x : ℚ_[3])‖ ^ (-2 : ℝ) := by
      have hu : ‖((u3⁻¹ ^ (k + 1) * x : ℚ_[3]ˣ) : ℚ_[3])‖ = 3 ^ (k + 1) * ‖(x : ℚ_[3])‖ := by
        simp only [u3, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
          Units.val_mk0, norm_mul, norm_pow, norm_inv, norm_three_padic3, one_div, inv_inv]
      rw [hu, Real.mul_rpow (pow_nonneg (by norm_num) _) (norm_nonneg _), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      have hexp : ((k + 1 : ℕ) : ℝ) * (-2 : ℝ) = (-2 : ℝ) * ((k + 1 : ℕ) : ℝ) := by ring
      rw [hexp, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast]
      have h3m2 : (3 : ℝ) ^ (-2 : ℝ) = 1 / 9 := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]
        norm_num
      rw [h3m2]
    rw [hx]
    have h9 : (9 : ℝ) ^ (k + 1) * ((1 / 9 : ℝ) ^ (k + 1) * ‖(x : ℚ_[3])‖ ^ (-2 : ℝ) +
        (1 / 9 : ℝ) ^ (k + 1) * ‖(x : ℚ_[3])‖ ^ (-2 : ℝ)) =
        2 * ((9 * (1 / 9 : ℝ)) ^ (k + 1)) * ‖(x : ℚ_[3])‖ ^ (-2 : ℝ) := by
      rw [mul_pow]
      ring
    rw [h9]
    norm_num
  have hsup : ∀ x : ℚ_[3]ˣ,
      (⨆ k : ℕ, ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 2‖ ^ (k + 1) *
        G (u3⁻¹ ^ (k + 1) * x) (u3⁻¹ ^ (k + 1) * x)) = 2 * ‖(x : ℚ_[3])‖ ^ (-2 : ℝ) := by
    intro x
    simp only [hterm, ciSup_const]
  have hg1_rec : IsReciprocalEqNonarch 2 id g₁ := by
    convert isReciprocalEqNonarch_const_div_sq id (0 : ℚ_[3]) using 1
    ext x
    simp [g₁]
  refine ⟨?_, hg1_rec, isReciprocalEqNonarch_const_div_sq id (1 : ℚ_[3]), ?_, ?_, ?_⟩
  · intro x y _ _ _
    have hf0 : diffOpNonarch 2 id f x y = 0 := by
      rw [diffOpNonarch_def]
      simp [f]
    rw [hf0, norm_zero]
    exact add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x
    rw [hsup x]
    simp only [f, g₁, sub_self, norm_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x
    rw [hsup x]
    simp only [f, g₂, zero_sub, norm_neg, one_div, norm_inv, norm_pow]
    have hx_pos : 0 < ‖(x : ℚ_[3])‖ := norm_pos_iff.mpr x.ne_zero
    have hpow : ‖(x : ℚ_[3])‖ ^ (-2 : ℝ) = (‖(x : ℚ_[3])‖ ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
    rw [hpow]
    linarith [inv_nonneg.mpr (sq_nonneg ‖(x : ℚ_[3])‖)]
  · intro h
    have h1 := congr_fun h 1
    simp [g₁, g₂] at h1

/-- Direct `ℚ_[2]` non-existence disproof of `Corollaries 5–8` (`main.tex` lines 340–377):
for `f(x) = 1`, `‖diffOpNonarch 2 id f x y‖ = ‖8 / 9‖_2 = 1 / 8` on the entire well-defined
domain, yet NO reciprocal solution `g : ℚ_[2]ˣ → ℚ_[2]` satisfies `‖f x - g x‖ ≤ 1 / 8` for all
`x ∈ ℚ_[2]ˣ`. -/
theorem counterexample_cor5_8_nonexistence_padic2 :
    let f : ℚ_[2]ˣ → ℚ_[2] := fun _ ↦ 1
    (∀ x y : ℚ_[2]ˣ,
      2 * (x : ℚ_[2]) + (y : ℚ_[2]) ≠ 0 →
      2 * (x : ℚ_[2]) - (y : ℚ_[2]) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤ 1 / 8) ∧
    ¬ ∃ g : ℚ_[2]ˣ → ℚ_[2],
      IsReciprocalEqNonarch 2 id g ∧ ∀ x : ℚ_[2]ˣ, ‖f x - g x‖ ≤ 1 / 8 := by
  intro f
  refine ⟨?_, ?_⟩
  · intro x y hplus hminus _
    rw [diffOpNonarch_eq_of_ne 2 id f hplus hminus]
    have heven : (Finset.range 3).filter Even = {0, 2} := by decide
    rw [heven, Finset.sum_pair (by decide)]
    have hsub20 : 2 - 0 = 2 := rfl
    rw [hsub20, Nat.sub_self]
    simp only [f, nonarchRatPow_of_dvd id _ (by decide : 2 ∣ 0),
      nonarchRatPow_of_dvd id _ (by decide : 2 ∣ 2),
      Nat.zero_div, Nat.div_self (by norm_num : 0 < 2), pow_zero, pow_one,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
    have hval : (1 : ℚ_[2]) + 1 -
        (2 * 1 * 1 * (2 ^ 2 * 1 * 1 * 1 + 1 * 1 * 1 * 1)) / (4 * 1 - 1) ^ 2 = (8 : ℚ_[2]) / 9 := by
      norm_num
    rw [hval, norm_div, norm_eight_padic2, norm_nine_padic2, div_one]
  · rintro ⟨g, hg_rec, hg_close⟩
    have mul_le_one_nn : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 :=
      fun hx0 hx1 hy0 hy1 ↦ (mul_le_mul hx1 hy1 hy0 zero_le_one).trans_eq (mul_one 1)
    let u : ℚ_[2]ˣ → ℚ_[2] := fun z ↦ (g z - 1) / 8
    have hg_eq : ∀ z : ℚ_[2]ˣ, g z = 1 + 8 * u z := fun z ↦ by
      dsimp only [u]
      ring
    have hu_norm : ∀ z : ℚ_[2]ˣ, ‖u z‖ ≤ 1 := by
      intro z
      dsimp only [u]
      rw [norm_div, norm_eight_padic2, ← norm_neg, neg_sub]
      have hz := hg_close z
      dsimp only [f] at hz
      linarith
    have hpair : ∀ x y : ℚ_[2]ˣ,
        ∀ (hplus : 2 * (x : ℚ_[2]) + (y : ℚ_[2]) ≠ 0)
          (hminus : 2 * (x : ℚ_[2]) - (y : ℚ_[2]) ≠ 0),
        ‖g (Units.mk0 (2 * (x : ℚ_[2]) + (y : ℚ_[2])) hplus) +
          g (Units.mk0 (2 * (x : ℚ_[2]) - (y : ℚ_[2])) hminus) - 10 / 9‖ ≤ 1 / 16 := by
      intro x y hplus hminus
      set a : ℚ_[2] := u x
      set b : ℚ_[2] := u y
      have ha : ‖a‖ ≤ 1 := hu_norm x
      have hb : ‖b‖ ≤ 1 := hu_norm y
      have h4ba : ‖4 * b - a‖ ≤ 1 := by
        refine (norm_sub_le_max_ultrametric (4 * b) a).trans (max_le ?_ ha)
        rw [norm_mul]
        exact mul_le_one_nn (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[2] 4)
          (norm_nonneg b) hb
      have hlin_norm : ‖4 * g y - g x‖ = 1 := by
        have hlin : 4 * g y - g x = 3 + 8 * (4 * b - a) := by
          rw [hg_eq y, hg_eq x]
          ring
        have h8ba : ‖8 * (4 * b - a)‖ ≤ 1 / 8 := by
          rw [norm_mul, norm_eight_padic2]
          linarith
        have hne : ‖(3 : ℚ_[2])‖ ≠ ‖8 * (4 * b - a)‖ := by
          rw [norm_three_padic2]
          linarith
        rw [hlin, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_three_padic2]
        exact max_eq_left (by linarith)
      have hden_ne : 4 * nonarchRatPow id (g y) 2 2 - nonarchRatPow id (g x) 2 2 ≠ 0 := by
        rw [nonarchRatPow_two_two, nonarchRatPow_two_two]
        exact norm_ne_zero_iff.mp (by rw [hlin_norm]; norm_num)
      have hzero := hg_rec x y hplus hminus hden_ne
      rw [diffOpNonarch_eq_of_ne 2 id g hplus hminus] at hzero
      have heven : (Finset.range 3).filter Even = {0, 2} := by decide
      rw [heven, Finset.sum_pair (by decide)] at hzero
      have hsub20 : 2 - 0 = 2 := rfl
      rw [hsub20, Nat.sub_self] at hzero
      simp only [nonarchRatPow_of_dvd id _ (by decide : 2 ∣ 0),
        nonarchRatPow_of_dvd id _ (by decide : 2 ∣ 2),
        Nat.zero_div, Nat.div_self (by norm_num : 0 < 2), pow_zero, pow_one,
        Nat.choose_zero_right, Nat.choose_self, Nat.cast_one] at hzero
      have hsum_eq : g (Units.mk0 (2 * (x : ℚ_[2]) + (y : ℚ_[2])) hplus) +
          g (Units.mk0 (2 * (x : ℚ_[2]) - (y : ℚ_[2])) hminus) =
          (2 * g x * g y * (4 * g y + g x)) / (4 * g y - g x) ^ 2 := by
        rw [← sub_eq_zero]
        convert hzero using 2
        ring
      set num : ℚ_[2] := 2 * g x * g y * (4 * g y + g x)
      set den : ℚ_[2] := (4 * g y - g x) ^ 2
      have hden_norm : ‖den‖ = 1 := by
        dsimp only [den]
        rw [norm_pow, hlin_norm, one_pow]
      have hden_sub : ‖den - 9‖ ≤ 1 / 16 := by
        have hfac : den - 9 = 16 * (3 * (4 * b - a) + 4 * (4 * b - a) ^ 2) := by
          dsimp only [den]
          rw [hg_eq x, hg_eq y]
          ring
        have hinner : ‖3 * (4 * b - a) + 4 * (4 * b - a) ^ 2‖ ≤ 1 := by
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · rw [norm_mul, norm_three_padic2, one_mul]
            exact h4ba
          · rw [norm_mul, norm_pow]
            exact mul_le_one_nn (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[2] 4)
              (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) h4ba)
        rw [hfac, norm_mul, norm_sixteen_padic2]
        linarith
      have hnum_sub : ‖num - 10‖ ≤ 1 / 16 := by
        have hfac : num - 10 =
            16 * (6 * a + 9 * b + 8 * (5 * a * b + a * (4 * b + a) +
              b * (4 * b + a) + 8 * a * b * (4 * b + a))) := by
          dsimp only [num]
          rw [hg_eq x, hg_eq y]
          ring
        have h4ba' : ‖4 * b + a‖ ≤ 1 := by
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ha)
          rw [norm_mul]
          exact mul_le_one_nn (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[2] 4)
            (norm_nonneg b) hb
        have h6a : ‖6 * a‖ ≤ 1 := by
          rw [norm_mul]
          exact mul_le_one_nn (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[2] 6)
            (norm_nonneg a) ha
        have h9b : ‖9 * b‖ ≤ 1 := by
          rw [norm_mul, norm_nine_padic2, one_mul]
          exact hb
        have h5ab : ‖5 * a * b‖ ≤ 1 := by
          rw [mul_assoc, norm_mul, norm_mul]
          exact mul_le_one_nn (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[2] 5)
            (mul_nonneg (norm_nonneg a) (norm_nonneg b))
            (mul_le_one_nn (norm_nonneg a) ha (norm_nonneg b) hb)
        have ha4 : ‖a * (4 * b + a)‖ ≤ 1 := by
          rw [norm_mul]
          exact mul_le_one_nn (norm_nonneg a) ha (norm_nonneg _) h4ba'
        have hb4 : ‖b * (4 * b + a)‖ ≤ 1 := by
          rw [norm_mul]
          exact mul_le_one_nn (norm_nonneg b) hb (norm_nonneg _) h4ba'
        have h8ab4 : ‖8 * a * b * (4 * b + a)‖ ≤ 1 := by
          rw [mul_assoc (8 : ℚ_[2]), mul_assoc (8 : ℚ_[2]), norm_mul, norm_mul, norm_mul,
            norm_eight_padic2]
          have h1 : ‖a‖ * (‖b‖ * ‖4 * b + a‖) ≤ 1 :=
            mul_le_one_nn (norm_nonneg a) ha (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_le_one_nn (norm_nonneg b) hb (norm_nonneg _) h4ba')
          linarith
        have hbig : ‖8 * (5 * a * b + a * (4 * b + a) +
            b * (4 * b + a) + 8 * a * b * (4 * b + a))‖ ≤ 1 := by
          rw [norm_mul, norm_eight_padic2]
          have hsum4 : ‖5 * a * b + a * (4 * b + a) +
              b * (4 * b + a) + 8 * a * b * (4 * b + a)‖ ≤ 1 := by
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ h8ab4)
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hb4)
            exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h5ab ha4)
          linarith
        have hinner : ‖6 * a + 9 * b + 8 * (5 * a * b + a * (4 * b + a) +
            b * (4 * b + a) + 8 * a * b * (4 * b + a))‖ ≤ 1 := by
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hbig)
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h6a h9b)
        rw [hfac, norm_mul, norm_sixteen_padic2]
        linarith
      have hden0 : den ≠ 0 := norm_ne_zero_iff.mp (by rw [hden_norm]; norm_num)
      have h90 : (9 : ℚ_[2]) ≠ 0 := by norm_num
      have hdiff_eq : num / den - 10 / 9 = (9 * (num - 10) - 10 * (den - 9)) / (9 * den) := by
        field_simp
        ring
      rw [hsum_eq, hdiff_eq, norm_div, norm_mul, norm_nine_padic2, hden_norm, one_mul, div_one]
      refine (norm_sub_le_max_ultrametric _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, norm_nine_padic2, one_mul]
        exact hnum_sub
      · rw [norm_mul]
        calc
          ‖(10 : ℚ_[2])‖ * ‖den - 9‖ ≤ 1 * (1 / 16) :=
            mul_le_mul (IsUltrametricDist.norm_natCast_le_one ℚ_[2] 10) hden_sub
              (norm_nonneg _) zero_le_one
          _ = 1 / 16 := one_mul _
    set u1 : ℚ_[2]ˣ := 1
    set u2 : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
    set u3 : ℚ_[2]ˣ := Units.mk0 (3 : ℚ_[2]) (by norm_num)
    set u5 : ℚ_[2]ˣ := Units.mk0 (5 : ℚ_[2]) (by norm_num)
    set u3_2 : ℚ_[2]ˣ := Units.mk0 ((3 : ℚ_[2]) / 2) (by norm_num)
    have hp1 : 2 * (u1 : ℚ_[2]) + (u1 : ℚ_[2]) ≠ 0 := by simp [u1]; norm_num
    have hm1 : 2 * (u1 : ℚ_[2]) - (u1 : ℚ_[2]) ≠ 0 := by simp [u1]; norm_num
    have h11 := hpair u1 u1 hp1 hm1
    have h11_p : Units.mk0 (2 * (u1 : ℚ_[2]) + (u1 : ℚ_[2])) hp1 = u3 := by
      ext; simp [u1, u3]; norm_num
    have h11_m : Units.mk0 (2 * (u1 : ℚ_[2]) - (u1 : ℚ_[2])) hm1 = u1 := by
      ext; simp [u1]; norm_num
    rw [h11_p, h11_m] at h11
    have hp2 : 2 * (u2 : ℚ_[2]) + (u1 : ℚ_[2]) ≠ 0 := by simp [u2, u1]; norm_num
    have hm2 : 2 * (u2 : ℚ_[2]) - (u1 : ℚ_[2]) ≠ 0 := by simp [u2, u1]; norm_num
    have h21 := hpair u2 u1 hp2 hm2
    have h21_p : Units.mk0 (2 * (u2 : ℚ_[2]) + (u1 : ℚ_[2])) hp2 = u5 := by
      ext; simp [u2, u1, u5]; norm_num
    have h21_m : Units.mk0 (2 * (u2 : ℚ_[2]) - (u1 : ℚ_[2])) hm2 = u3 := by
      ext; simp [u2, u1, u3]; norm_num
    rw [h21_p, h21_m] at h21
    have hp3 : 2 * (u3_2 : ℚ_[2]) + (u2 : ℚ_[2]) ≠ 0 := by simp [u3_2, u2]; norm_num
    have hm3 : 2 * (u3_2 : ℚ_[2]) - (u2 : ℚ_[2]) ≠ 0 := by simp [u3_2, u2]; norm_num
    have h32 := hpair u3_2 u2 hp3 hm3
    have h32_p : Units.mk0 (2 * (u3_2 : ℚ_[2]) + (u2 : ℚ_[2])) hp3 = u5 := by
      ext; simp [u3_2, u2, u5]; norm_num
    have h32_m : Units.mk0 (2 * (u3_2 : ℚ_[2]) - (u2 : ℚ_[2])) hm3 = u1 := by
      ext; simp [u3_2, u2, u1]; norm_num
    rw [h32_p, h32_m] at h32
    have h2g3_le : ‖2 * g u3 - 10 / 9‖ ≤ 1 / 16 := by
      have hcomb : 2 * g u3 - 10 / 9 =
          (g u3 + g u1 - 10 / 9) + (g u5 + g u3 - 10 / 9) - (g u5 + g u1 - 10 / 9) := by ring
      rw [hcomb]
      refine (norm_sub_le_max_ultrametric _ _).trans (max_le ?_ h32)
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h11 h21)
    have h2g3_eq : ‖2 * g u3 - 10 / 9‖ = 1 / 8 := by
      have hexp : 2 * g u3 - 10 / 9 = (8 : ℚ_[2]) / 9 + 16 * u u3 := by
        rw [hg_eq u3]
        ring
      have h89 : ‖(8 : ℚ_[2]) / 9‖ = 1 / 8 := by
        rw [norm_div, norm_eight_padic2, norm_nine_padic2, div_one]
      have h16u : ‖16 * u u3‖ ≤ 1 / 16 := by
        rw [norm_mul, norm_sixteen_padic2]
        have hu3 := hu_norm u3
        linarith
      have hne : ‖(8 : ℚ_[2]) / 9‖ ≠ ‖16 * u u3‖ := by
        rw [h89]
        linarith
      rw [hexp, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, h89]
      exact max_eq_left (by linarith)
    linarith

/-- Counterexample in `ℚ_[2]` to `Corollary 5` (`main.tex` lines 340–342): `f(x) = 1` satisfies
`‖diffOpNonarch 2 id f x y‖ ≤ 1` on the well-defined domain in `ℚ_[2]ˣ`, yet Theorem 2's decay
hypothesis `lim_{m→∞} ‖1 / 3 ^ 2‖ ^ m * 1 = 0` fails (`‖1 / 3 ^ 2‖_2 = 1`) and the backward
sequence `m ↦ (1 / 3 ^ 2) ^ m * f (3⁻¹ ^ m * 1)` is not Cauchy in `ℚ_[2]`. -/
theorem counterexample_cor5_padic2 :
    let f : ℚ_[2]ˣ → ℚ_[2] := fun _ ↦ 1
    let u3 : ℚ_[2]ˣ := Units.mk0 (3 : ℚ_[2]) (by norm_num)
    (∀ x y : ℚ_[2]ˣ,
      2 * (x : ℚ_[2]) + (y : ℚ_[2]) ≠ 0 →
      2 * (x : ℚ_[2]) - (y : ℚ_[2]) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤ 1) ∧
    ¬ Filter.Tendsto (fun m : ℕ ↦ ‖(1 : ℚ_[2]) / (3 : ℚ_[2]) ^ 2‖ ^ m * (1 : ℝ))
      Filter.atTop (nhds 0) ∧
    ¬ CauchySeq (fun m : ℕ ↦ (1 / (3 : ℚ_[2]) ^ 2) ^ m * f (u3⁻¹ ^ m * 1)) := by
  intro f u3
  refine ⟨?_, ?_, ?_⟩
  · intro x y _ _ _
    refine (diffOpNonarch_const_bound (1 : ℚ_[2]) x y).trans ?_
    have hquot : (2 * (1 : ℚ_[2]) * 1 * (4 * 1 + 1)) / (4 * 1 - 1) ^ 2 = (10 : ℚ_[2]) / 9 := by
      norm_num
    rw [norm_one, hquot]
    have h10_9 : ‖(10 : ℚ_[2]) / 9‖ ≤ 1 := by
      rw [norm_div, norm_nine_padic2, div_one]
      exact IsUltrametricDist.norm_natCast_le_one ℚ_[2] 10
    exact max_le le_rfl h10_9
  · intro hlim
    have heq : (fun m : ℕ ↦ ‖(1 : ℚ_[2]) / (3 : ℚ_[2]) ^ 2‖ ^ m * (1 : ℝ)) = fun _ ↦ 1 := by
      ext m
      rw [norm_one_div_three_sq_padic2]
      ring
    rw [heq] at hlim
    exact zero_ne_one (tendsto_nhds_unique hlim (tendsto_const_nhds (x := (1 : ℝ))))
  · intro hcauchy
    rw [Metric.cauchySeq_iff] at hcauchy
    obtain ⟨N, hN⟩ := hcauchy (1 / 8) (by norm_num)
    have hdiff := hN (N + 1) (by omega) N le_rfl
    rw [dist_eq_norm] at hdiff
    have hstep : (1 / (3 : ℚ_[2]) ^ 2) ^ (N + 1) * f (u3⁻¹ ^ (N + 1) * 1) -
        (1 / (3 : ℚ_[2]) ^ 2) ^ N * f (u3⁻¹ ^ N * 1) =
        (1 / (3 : ℚ_[2]) ^ 2) ^ (N + 1) * (-8 : ℚ_[2]) := by
      dsimp only [f]
      rw [pow_succ']
      ring
    rw [hstep, norm_mul, norm_pow, norm_one_div_three_sq_padic2, one_pow, one_mul, norm_neg,
      norm_eight_padic2] at hdiff
    linarith

/-- Counterexample in `ℚ_[3]` to `Corollary 5` (`main.tex` lines 340–342): `f(x) = 3` satisfies
`‖diffOpNonarch 2 id f x y‖ ≤ 3` on the well-defined domain in `ℚ_[3]ˣ`, yet Theorem 2's
hypothesis `lim_{m→∞} ‖1 / 3 ^ 2‖ ^ m * 3 = 0` fails (`9 ^ m * 3 → ∞`) and the backward sequence
`m ↦ (1 / 3 ^ 2) ^ m * f (3⁻¹ ^ m * 1)` diverges in norm. -/
theorem counterexample_cor5_padic3 :
    let f : ℚ_[3]ˣ → ℚ_[3] := fun _ ↦ 3
    let u3 : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
    (∀ x y : ℚ_[3]ˣ,
      2 * (x : ℚ_[3]) + (y : ℚ_[3]) ≠ 0 →
      2 * (x : ℚ_[3]) - (y : ℚ_[3]) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤ 3) ∧
    ¬ Filter.Tendsto (fun m : ℕ ↦ ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 2‖ ^ m * (3 : ℝ))
      Filter.atTop (nhds 0) ∧
    ¬ CauchySeq (fun m : ℕ ↦ (1 / (3 : ℚ_[3]) ^ 2) ^ m * f (u3⁻¹ ^ m * 1)) := by
  intro f u3
  refine ⟨?_, ?_, ?_⟩
  · intro x y _ _ _
    refine (diffOpNonarch_const_bound (3 : ℚ_[3]) x y).trans ?_
    have hquot : (2 * (3 : ℚ_[3]) * 3 * (4 * 3 + 3)) / (4 * 3 - 3) ^ 2 = (10 : ℚ_[3]) / 3 := by
      norm_num
    rw [norm_three_padic3, hquot, norm_div, norm_ten_padic3, norm_three_padic3]
    norm_num
  · intro hlim
    have hge : ∀ m : ℕ, 3 ≤ ‖(1 : ℚ_[3]) / (3 : ℚ_[3]) ^ 2‖ ^ m * (3 : ℝ) := by
      intro m
      rw [norm_one_div_three_sq_padic3]
      have h1 : (1 : ℝ) ≤ 9 ^ m := one_le_pow₀ (by norm_num)
      linarith
    have h0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Filter.Eventually.of_forall hge)
    linarith
  · intro hcauchy
    rw [Metric.cauchySeq_iff] at hcauchy
    obtain ⟨N, hN⟩ := hcauchy 1 zero_lt_one
    have hdiff := hN (N + 1) (by omega) N le_rfl
    rw [dist_eq_norm] at hdiff
    have hstep : (1 / (3 : ℚ_[3]) ^ 2) ^ (N + 1) * f (u3⁻¹ ^ (N + 1) * 1) -
        (1 / (3 : ℚ_[3]) ^ 2) ^ N * f (u3⁻¹ ^ N * 1) =
        (1 / (3 : ℚ_[3]) ^ 2) ^ (N + 1) * (-24 : ℚ_[3]) := by
      dsimp only [f]
      rw [pow_succ']
      ring
    have h24 : ‖(-24 : ℚ_[3])‖ = 1 / 3 := by
      rw [norm_neg]
      have h24_eq : (24 : ℚ_[3]) = 3 * 8 := by norm_num
      rw [h24_eq, norm_mul, norm_three_padic3, norm_eight_padic3]
      norm_num
    rw [hstep, norm_mul, norm_pow, norm_one_div_three_sq_padic3, h24] at hdiff
    have h1 : (1 : ℝ) ≤ 9 ^ (N + 1) * (1 / 3) := by
      have hp : (9 : ℝ) ^ (N + 1) = 9 * 9 ^ N := by rw [pow_succ']
      have h9N : (1 : ℝ) ≤ 9 ^ N := one_le_pow₀ (by norm_num)
      linarith
    linarith

/-- Counterexample in `ℚ_[2]` to `Corollary 6` (`main.tex` lines 345–352): even when `a = 1 ≠ -2`,
`f(x) = 0` satisfies `‖diffOpNonarch 2 id f x y‖ ≤ 1 * (‖x‖ ^ 1 + ‖y‖ ^ 1)` on the well-defined
domain in `ℚ_[2]ˣ`, yet Theorem 2's decay condition (\ref{c0}) fails because `‖3‖_2 = 1`. -/
theorem counterexample_cor6_padic :
    let f : ℚ_[2]ˣ → ℚ_[2] := fun _ ↦ 0
    let u3 : ℚ_[2]ˣ := Units.mk0 (3 : ℚ_[2]) (by norm_num)
    (∀ x y : ℚ_[2]ˣ,
      2 * (x : ℚ_[2]) + (y : ℚ_[2]) ≠ 0 →
      2 * (x : ℚ_[2]) - (y : ℚ_[2]) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤ 1 * (‖(x : ℚ_[2])‖ ^ (1 : ℝ) + ‖(y : ℚ_[2])‖ ^ (1 : ℝ))) ∧
    ¬ Filter.Tendsto
      (fun m : ℕ ↦ ‖(1 : ℚ_[2]) / (3 : ℚ_[2]) ^ 2‖ ^ m *
        (1 * (‖((u3⁻¹ ^ (m + 1) * 1 : ℚ_[2]ˣ) : ℚ_[2])‖ ^ (1 : ℝ) +
          ‖((u3⁻¹ ^ (m + 1) * 1 : ℚ_[2]ˣ) : ℚ_[2])‖ ^ (1 : ℝ))))
      Filter.atTop (nhds 0) := by
  intro f u3
  refine ⟨?_, ?_⟩
  · intro x y _ _ _
    have hf0 : diffOpNonarch 2 id f x y = 0 := by
      rw [diffOpNonarch_def]
      simp [f]
    rw [hf0, norm_zero, one_mul, Real.rpow_one, Real.rpow_one]
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  · intro hlim
    have heq : (fun m : ℕ ↦ ‖(1 : ℚ_[2]) / (3 : ℚ_[2]) ^ 2‖ ^ m *
        (1 * (‖((u3⁻¹ ^ (m + 1) * 1 : ℚ_[2]ˣ) : ℚ_[2])‖ ^ (1 : ℝ) +
          ‖((u3⁻¹ ^ (m + 1) * 1 : ℚ_[2]ˣ) : ℚ_[2])‖ ^ (1 : ℝ)))) = fun _ ↦ 2 := by
      ext m
      have hu : ‖((u3⁻¹ ^ (m + 1) * 1 : ℚ_[2]ˣ) : ℚ_[2])‖ = 1 := by
        simp [u3, norm_three_padic2]
      rw [norm_one_div_three_sq_padic2, hu, Real.rpow_one]
      ring
    rw [heq] at hlim
    exact absurd (tendsto_nhds_unique hlim tendsto_const_nhds) (by norm_num)

/-- Explicit `ℚ_[2] → ℚ_[3]` non-existence disproof of `Corollary 8` (`main.tex` lines 366–377):
for `l = 1`, `a = 0 > -1`, `μ = 1`, and constant `f(x) = 1`, `f` satisfies the Corollary 8
inequality on the well-defined domain, yet NO reciprocal solution `g : ℚ_[2]ˣ → ℚ_[3]` satisfies
`‖f(x) - g(x)‖_3 ≤ (‖(3 : ℚ_[3])‖ * 1 / ‖(3 : ℚ_[2])‖ ^ 0) * ‖x‖_2 ^ 0 = 1 / 3` for all
`x ∈ ℚ_[2]ˣ`. -/
theorem counterexample_cor8_padic :
    let f : ℚ_[2]ˣ → ℚ_[3] := fun _ ↦ 1
    (∀ x y : ℚ_[2]ˣ,
      2 * (x : ℚ_[2]) + (y : ℚ_[2]) ≠ 0 →
      2 * (x : ℚ_[2]) - (y : ℚ_[2]) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 1 - nonarchRatPow id (f x) 2 1 ≠ 0 →
      ‖diffOpNonarch 1 id f x y‖ ≤
        1 * (‖(x : ℚ_[2])‖ ^ ((0 : ℝ) / 2) * ‖(y : ℚ_[2])‖ ^ ((0 : ℝ) / 2) +
          ‖(x : ℚ_[2])‖ ^ (0 : ℝ) + ‖(y : ℚ_[2])‖ ^ (0 : ℝ))) ∧
    ¬ ∃ g : ℚ_[2]ˣ → ℚ_[3],
      IsReciprocalEqNonarch 1 id g ∧
      ∀ x : ℚ_[2]ˣ, ‖f x - g x‖ ≤
        (‖(3 : ℚ_[3])‖ * 1 / ‖(3 : ℚ_[2])‖ ^ (0 : ℝ)) * ‖(x : ℚ_[2])‖ ^ (0 : ℝ) := by
  classical
  intro f
  refine ⟨?_, ?_⟩
  · intro x y _ _ _
    rw [diffOpNonarch_def]
    set t1 : ℚ_[3] := if h : 2 * (x : ℚ_[2]) + (y : ℚ_[2]) = 0 then 0 else 1
    set t2 : ℚ_[3] := if h : 2 * (x : ℚ_[2]) - (y : ℚ_[2]) = 0 then 0 else 1
    have ht1 : ‖t1‖ ≤ 1 := by
      dsimp only [t1]
      split_ifs <;> simp
    have ht2 : ‖t2‖ ≤ 1 := by
      dsimp only [t2]
      split_ifs <;> simp
    have heven : (Finset.range 2).filter Even = {0} := by decide
    rw [heven, Finset.sum_singleton]
    simp only [f, nonarchRatPow_def, Nat.one_dvd, ↓reduceIte, Nat.div_one, pow_one,
      pow_zero, Nat.choose_zero_right, Nat.cast_one]
    have hquot : (2 * (1 : ℚ_[3]) * 1 * (2 ^ (1 - 0) * 1 * 1 * 1 ^ (1 - 0))) /
        (4 * 1 ^ 2 - 1 ^ 2) = (4 : ℚ_[3]) / 3 := by norm_num
    rw [hquot]
    have h4_3 : ‖(4 : ℚ_[3]) / 3‖ = 3 := by
      have h4 : ‖(4 : ℚ_[3])‖ = 1 := by
        have h4_eq : (4 : ℚ_[3]) = (1 : ℚ_[3]) + 3 := by norm_num
        have hne : ‖(1 : ℚ_[3])‖ ≠ ‖(3 : ℚ_[3])‖ := by
          rw [norm_one, norm_three_padic3]
          norm_num
        rw [h4_eq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one,
          norm_three_padic3]
        norm_num
      rw [norm_div, h4, norm_three_padic3]
      norm_num
    have hlhs : ‖t1 + t2 - (4 : ℚ_[3]) / 3‖ ≤ 3 := by
      refine (norm_sub_le_max_ultrametric (t1 + t2) ((4 : ℚ_[3]) / 3)).trans ?_
      rw [h4_3]
      exact max_le ((IsUltrametricDist.norm_add_le_max t1 t2).trans (max_le ht1 ht2) |>.trans
        (by norm_num)) le_rfl
    have hrhs : 1 * (‖(x : ℚ_[2])‖ ^ ((0 : ℝ) / 2) * ‖(y : ℚ_[2])‖ ^ ((0 : ℝ) / 2) +
        ‖(x : ℚ_[2])‖ ^ (0 : ℝ) + ‖(y : ℚ_[2])‖ ^ (0 : ℝ)) = 3 := by
      norm_num
    rw [hrhs]
    exact hlhs
  · rintro ⟨g, hg_rec, hg_bound⟩
    have hg_norm : ∀ x : ℚ_[2]ˣ, ‖g x‖ = 1 := by
      intro x
      have hx := hg_bound x
      simp only [f, Real.rpow_zero, div_one, mul_one, norm_three_padic3] at hx
      have hne : ‖(1 : ℚ_[3])‖ ≠ ‖g x - 1‖ := by
        rw [norm_one, ← norm_neg, neg_sub]
        linarith
      have hdecomp : g x = 1 + (g x - 1) := by ring
      rw [hdecomp, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one,
        ← norm_neg, neg_sub]
      exact max_eq_left (by linarith)
    have hg1_ne : g 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hg_norm 1]; norm_num)
    have hden : 4 * nonarchRatPow id (g 1) 2 1 - nonarchRatPow id (g 1) 2 1 ≠ 0 := by
      simp only [nonarchRatPow_of_dvd id _ (by decide : 1 ∣ 2), Nat.div_one]
      have h3 : 4 * (g 1) ^ 2 - (g 1) ^ 2 = 3 * (g 1) ^ 2 := by ring
      rw [h3]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hg1_ne)
    have hzero := hg_rec 1 1 (by norm_num) (by norm_num) hden
    rw [diffOpNonarch_self (by norm_num : (3 : ℚ_[2]) ≠ 0) (by norm_num : (3 : ℚ_[3]) ≠ 0)
      (by norm_num : 0 < 1) id g hg1_ne (by simp), sub_eq_zero] at hzero
    have hnorm_eq := congrArg norm hzero
    rw [hg_norm _, norm_mul, pow_one, norm_one_div_three_padic3, hg_norm 1] at hnorm_eq
    norm_num at hnorm_eq

/-- Vacuity refutation for `Corollary 9` (`main.tex` lines 383–395): in any non-Archimedean
field `B` with `(3 : B) ≠ 0`, any function `α : ℝ → ℝ` with `0 < α 0` and
`α (‖(3 : B)‖⁻¹ * 0) ≤ α ‖(3 : B)‖⁻¹ * α 0` satisfies `1 ≤ α ‖(3 : B)‖⁻¹`, which contradicts
`‖(1 : B) / (3 : B) ^ l‖ * α ‖(3 : B)‖⁻¹ < 1` because `‖(1 : B) / (3 : B) ^ l‖ ≥ 1`. -/
theorem counterexample_cor9_vacuous_hypotheses {B : Type*} [NormedField B] [IsUltrametricDist B]
    (h3B : (3 : B) ≠ 0) (l : ℕ) (α : ℝ → ℝ)
    (hα0 : 0 < α 0)
    (hα_sub0 : α (‖(3 : B)‖⁻¹ * 0) ≤ α ‖(3 : B)‖⁻¹ * α 0) :
    ¬ (‖(1 : B) / (3 : B) ^ l‖ * α ‖(3 : B)‖⁻¹ < 1) := by
  rw [mul_zero] at hα_sub0
  have hα_ge1 : 1 ≤ α ‖(3 : B)‖⁻¹ := (le_mul_iff_one_le_left hα0).mp hα_sub0
  have h3_le : ‖(3 : B)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one B 3
  have h3_pos : 0 < ‖(3 : B)‖ := norm_pos_iff.mpr h3B
  have h3_inv_ge : 1 ≤ ‖(3 : B)‖⁻¹ := (one_le_inv₀ h3_pos).mpr h3_le
  have hcoeff_ge : 1 ≤ ‖(1 : B) / (3 : B) ^ l‖ := by
    simpa only [one_div, norm_inv, norm_pow, inv_pow] using one_le_pow₀ h3_inv_ge
  intro hlt
  linarith [mul_le_mul hcoeff_ge hα_ge1 zero_le_one (zero_le_one.trans hcoeff_ge)]

end Papers.arxiv_2206_03561
