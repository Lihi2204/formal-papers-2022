module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, I. A. Sattarov, and
   A. M. Tukhtabaev, "Periodic points of a p-adic operator and their p-adic Gibbs measures",
   arXiv:2207.04379 (v1), https://arxiv.org/abs/2207.04379. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2207_04379.OddTwoPeriodic

import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Classification of $2$-Periodic Points of the $2$-adic Hard-Core Operator ($p = 2$)

This module formalizes the dyadic classification and cardinality formulas for the set of minimal
$2$-periodic points `twoPeriodicPointSet lam` of the nonlinear $2$-adic operator
$F_\lambda : C_0(\mathbb{N}, \mathbb{Q}_2) \to C_0(\mathbb{N}, \mathbb{Q}_2)$ from Theorem 8
(`\label{Tp2}`, `\eqref{no2}`) of `arXiv:2207.04379v1`:

1. **Quarter-norm shell characterizations ($|\theta|_2 = 1/4$)**:
   `exists_sq_twoPeriodicDiscriminant_two_of_norm_eq_quarter_iff` and
   `exists_sq_twoPeriodicDiscriminant_two_of_norm_eq_quarter_digits_iff`.
2. **Full dyadic squareness criterion and shell classification**:
   `exists_sq_twoPeriodicDiscriminant_two_iff`, `natCard_twoPeriodicPointSet_two`, and the
   individual shell theorems across $|\theta|_2 > 1$, $|\theta|_2 = 1$, $|\theta|_2 = 1/2$,
   $|\theta|_2 = 1/4$, $|\theta|_2 = 1/8$, $|\theta|_2 = 1/16$, and $|\theta|_2 \le 1/32$.
3. **Concrete $C_0(\mathbb{N}, \mathbb{Q}_2)$ witnesses and counterexamples**:
   explicit parameter sequences at $\theta \in \{5, 2, 52, 84, 68, 80, 48, 64, 448\}$.

## Main declarations

- `Papers.arxiv_2207_04379.exists_sq_twoPeriodicDiscriminant_two_of_norm_eq_quarter_iff`,
  `Papers.arxiv_2207_04379.exists_sq_twoPeriodicDiscriminant_two_of_norm_eq_quarter_digits_iff`,
  `Papers.arxiv_2207_04379.exists_sq_twoPeriodicDiscriminant_two_iff`,
  `Papers.arxiv_2207_04379.natCard_twoPeriodicPointSet_two`.

## Source correspondence

- `main.tex` (`arXiv:2207.04379v1`):
  - §3.2, Theorem 8 (`\label{Tp2}`, `\eqref{no2}`, lines 471–509):
    `exists_sq_twoPeriodicDiscriminant_two_of_norm_eq_quarter_iff`,
    `exists_sq_twoPeriodicDiscriminant_two_of_norm_eq_quarter_digits_iff`,
    `exists_sq_twoPeriodicDiscriminant_two_iff`,
    `natCard_twoPeriodicPointSet_two_of_one_lt_norm`,
    `natCard_twoPeriodicPointSet_two_of_norm_eq_one`,
    `natCard_twoPeriodicPointSet_two_of_norm_eq_half`,
    `natCard_twoPeriodicPointSet_two_of_norm_eq_quarter`,
    `natCard_twoPeriodicPointSet_two_of_norm_eq_quarter_of_digit_one`,
    `natCard_twoPeriodicPointSet_two_of_norm_eq_eighth`,
    `natCard_twoPeriodicPointSet_two_of_norm_eq_sixteenth_eq_two`,
    `natCard_twoPeriodicPointSet_two_of_norm_eq_sixteenth_eq_zero`,
    `natCard_twoPeriodicPointSet_two_of_norm_le_thirtySecond_of_not_even`,
    `natCard_twoPeriodicPointSet_two_of_norm_le_thirtySecond_eq_two`,
    `natCard_twoPeriodicPointSet_two_of_norm_le_thirtySecond_eq_zero`,
    `natCard_twoPeriodicPointSet_two`.

## Source formalization notes

- **Theorem 8 (`\label{Tp2}`, eq. `\eqref{no2}`, lines 476, 479–481, 484–485, 487–488 of
  `arXiv:2207.04379v1`)**:
  Carry bits from $-1 = 1 + 2 + 4 + \cdots \in \mathbb{Z}_2$ and the $2^3 \theta_2$ term of
  $\theta^2$ at $|\theta|_2 = 1$ modify five shells: $|\theta|_2 = 1$ and $|\theta|_2 = 1/2$ yield
  $|\mathrm{Per}_2(F)| = 0$ unconditionally
  (`natCard_twoPeriodicPointSet_two_five_counterexample`,
  `natCard_twoPeriodicPointSet_two_two_counterexample`); at $|\theta|_2 = 1/4$ ($\theta \neq 4$),
  count $2$ holds iff $(\theta_1, \theta_2, \theta_3, \theta_4) = (0, 1, 0, 1)$ or
  $\theta_1 = \theta_2 = 0$, $2 \mid \mathrm{ord}_2(\theta - 4)$, and
  $(\theta - 4)_1 = (\theta - 4)_2 = 0$
  (`natCard_twoPeriodicPointSet_two_fiftyTwo_counterexample`,
  `natCard_twoPeriodicPointSet_two_eightyFour_witness`,
  `natCard_twoPeriodicPointSet_two_sixtyEight_witness`); at $|\theta|_2 = 1/16$, count $2$ holds
  iff $(\theta_1, \theta_2) = (1, 0)$
  (`natCard_twoPeriodicPointSet_two_eighty_counterexample`,
  `natCard_twoPeriodicPointSet_two_fortyEight_counterexample`); and at
  $0 < |\theta|_2 \le 1/32$, count $2$ holds iff $2 \mid \mathrm{ord}_2 \theta$ and
  $\theta_1 = \theta_2 = 1$ (`natCard_twoPeriodicPointSet_two_sixtyFour_counterexample`,
  `natCard_twoPeriodicPointSet_two_fourFortyEight_counterexample`).
-/

public section

namespace Papers.arxiv_2207_04379

open scoped ZeroAtInfty

section DyadicCase

private lemma ite_two_zero_eq_two {P : Prop} {d : Decidable P} (h : P) :
    @ite ℕ P d 2 0 = 2 := by
  cases d with
  | isFalse hn => exact (hn h).elim
  | isTrue _ => rfl

private lemma ite_two_zero_eq_zero {P : Prop} {d : Decidable P} (h : ¬ P) :
    @ite ℕ P d 2 0 = 0 := by
  cases d with
  | isFalse _ => rfl
  | isTrue hp => exact (h hp).elim

private lemma ite_two_zero_congr {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    (h : P ↔ Q) : @ite ℕ P dP 2 0 = @ite ℕ Q dQ 2 0 := by
  by_cases hP : P
  · rw [ite_two_zero_eq_two hP, ite_two_zero_eq_two (h.mp hP)]
  · rw [ite_two_zero_eq_zero hP, ite_two_zero_eq_zero (mt h.mpr hP)]

private lemma toZMod_ne_zero_of_isUnit {p : ℕ} [Fact p.Prime] {z : ℤ_[p]} (hz : IsUnit z) :
    PadicInt.toZMod z ≠ 0 := fun h0 ↦
  PadicInt.not_isUnit_iff_dvd.mpr ((PadicInt.toZMod_eq_zero_iff_dvd z).mp h0) hz

private lemma one_lt_norm_iff_valuation_lt_zero {p : ℕ} [hp : Fact p.Prime] {x : ℚ_[p]} :
    1 < ‖x‖ ↔ x ≠ 0 ∧ x.valuation < 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [Padic.norm_eq_zpow_neg_valuation hx, ← _root_.zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ hp1]
  exact ⟨fun h ↦ ⟨hx, by omega⟩, fun ⟨_, h⟩ ↦ by omega⟩

private lemma dyadic_valuation_zpow_mul_coe_of_isUnit (m : ℤ) {z : ℤ_[2]} (hz : IsUnit z) :
    ((2 : ℚ_[2]) ^ m * (z : ℚ_[2])).valuation = m := by
  have hv := Padic.valuation_p_zpow_mul (p := 2) m (PadicInt.coe_ne_zero.mpr hz.ne_zero)
  rw [Nat.cast_ofNat] at hv
  rw [hv, PadicInt.valuation_coe, PadicInt.valuation_eq_zero_of_isUnit hz, Nat.cast_zero, add_zero]

private lemma dyadic_unitPart_zpow_mul_coe_of_isUnit (m : ℤ) {z : ℤ_[2]} (hz : IsUnit z) :
    unitPart ((2 : ℚ_[2]) ^ m * (z : ℚ_[2])) = z := by
  have hu := unitPart_zpow_mul (p := 2) (PadicInt.coe_ne_zero.mpr hz.ne_zero) m
  rw [Nat.cast_ofNat] at hu
  rw [hu, unitPart_coe_of_isUnit hz]

private lemma dyadic_eq_zpow_valuation_mul_unitPart (x : ℚ_[2]) :
    x = (2 : ℚ_[2]) ^ x.valuation * (unitPart x : ℚ_[2]) := by
  simpa only [Nat.cast_ofNat] using eq_zpow_valuation_mul_unitPart x

private lemma dyadic_digit_zero_of_isUnit {u : ℤ_[2]} (hu : IsUnit u) : u.digit 0 = 1 := by
  have hlt : u.digit 0 < 2 := u.digit_lt 0
  have hne : u.digit 0 ≠ 0 := fun h0 ↦ toZMod_ne_zero_of_isUnit hu <| by
    have hz := (PadicInt.toZMod_eq_zero_iff_dvd _).mpr
      ⟨u.digitShift, (PadicInt.mul_digitShift u).symm⟩
    rwa [h0, Nat.cast_zero, sub_zero] at hz
  omega

private lemma dyadic_appr_three_of_isUnit {u : ℤ_[2]} (hu : IsUnit u) :
    u.appr 3 = 1 + u.digit 1 * 2 + u.digit 2 * 4 := by
  rw [PadicInt.appr_eq_sum_digit_mul_pow u 3, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, dyadic_digit_zero_of_isUnit hu]; ring

private lemma dyadic_appr_five_of_isUnit {u : ℤ_[2]} (hu : IsUnit u) :
    u.appr 5 = 1 + u.digit 1 * 2 + u.digit 2 * 4 + u.digit 3 * 8 + u.digit 4 * 16 := by
  rw [PadicInt.appr_eq_sum_digit_mul_pow u 5, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    dyadic_digit_zero_of_isUnit hu]; ring

private lemma dyadic_digit_one_two_eq_zero_iff_toZModPow_three {u : ℤ_[2]} (hu : IsUnit u) :
    (u.digit 1 = 0 ∧ u.digit 2 = 0) ↔ PadicInt.toZModPow 3 u = 1 := by
  have : Fact (1 < 2 ^ 3) := ⟨by decide⟩
  have hd1 := u.digit_lt 1; have hd2 := u.digit_lt 2
  rw [← (ZMod.val_injective (2 ^ 3)).eq_iff, PadicInt.val_toZModPow_eq_appr, ZMod.val_one,
    dyadic_appr_three_of_isUnit hu]; omega

private lemma dyadic_toZModPow_three_eq_iff_digits {u w : ℤ_[2]} (hu : IsUnit u) (hw : IsUnit w) :
    PadicInt.toZModPow 3 u = PadicInt.toZModPow 3 w ↔
      u.digit 1 = w.digit 1 ∧ u.digit 2 = w.digit 2 := by
  have hd1 := u.digit_lt 1; have hd2 := u.digit_lt 2
  have hwd1 := w.digit_lt 1; have hwd2 := w.digit_lt 2
  rw [← (ZMod.val_injective (2 ^ 3)).eq_iff, PadicInt.val_toZModPow_eq_appr,
    PadicInt.val_toZModPow_eq_appr, dyadic_appr_three_of_isUnit hu, dyadic_appr_three_of_isUnit hw]
  omega

private lemma dyadic_toZModPow_three_eq_three_iff {u : ℤ_[2]} (hu : IsUnit u) :
    PadicInt.toZModPow 3 u = 3 ↔ u.digit 1 = 1 ∧ u.digit 2 = 0 := by
  have hd1 := u.digit_lt 1; have hd2 := u.digit_lt 2
  rw [← (ZMod.val_injective (2 ^ 3)).eq_iff, PadicInt.val_toZModPow_eq_appr,
    dyadic_appr_three_of_isUnit hu,
    show (3 : ZMod (2 ^ 3)) = ((3 : ℕ) : ZMod (2 ^ 3)) by norm_cast,
    ZMod.val_natCast_of_lt (by decide : 3 < 2 ^ 3)]; omega

private lemma dyadic_toZModPow_three_eq_seven_iff {u : ℤ_[2]} (hu : IsUnit u) :
    PadicInt.toZModPow 3 u = 7 ↔ u.digit 1 = 1 ∧ u.digit 2 = 1 := by
  have hd1 := u.digit_lt 1; have hd2 := u.digit_lt 2
  rw [← (ZMod.val_injective (2 ^ 3)).eq_iff, PadicInt.val_toZModPow_eq_appr,
    dyadic_appr_three_of_isUnit hu,
    show (7 : ZMod (2 ^ 3)) = ((7 : ℕ) : ZMod (2 ^ 3)) by norm_cast,
    ZMod.val_natCast_of_lt (by decide : 7 < 2 ^ 3)]; omega

private lemma dyadic_norm_eq_zpow_iff {x : ℚ_[2]} (k : ℤ) :
    ‖x‖ = (2 : ℝ) ^ (-k) ↔ x ≠ 0 ∧ x.valuation = k := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [norm_zero, ne_eq, not_true_eq_false, false_and, iff_false]
    exact (zpow_ne_zero (-k) (by norm_num : (2 : ℝ) ≠ 0)).symm
  have hnorm : ‖x‖ = (2 : ℝ) ^ (-x.valuation) := by simpa using Padic.norm_eq_zpow_neg_valuation hx
  rw [hnorm, zpow_right_inj₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
  exact ⟨fun h ↦ ⟨hx, by omega⟩, fun ⟨_, h⟩ ↦ by omega⟩

private lemma dyadic_norm_le_thirtySecond_iff {x : ℚ_[2]} (hx : x ≠ 0) :
    ‖x‖ ≤ 1 / 32 ↔ 5 ≤ x.valuation := by
  have hnorm : ‖x‖ = (2 : ℝ) ^ (-x.valuation) := by simpa using Padic.norm_eq_zpow_neg_valuation hx
  rw [hnorm, show (1 / 32 : ℝ) = (2 : ℝ) ^ (-5 : ℤ) by norm_num,
    zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]; omega

private lemma exists_sq_disc_two_iff_of_eq {θ : ℚ_[2]} (h0 : θ ≠ 0) (h4 : θ ≠ 4)
    (m : ℤ) {z : ℤ_[2]} (hz_sq : PadicInt.toZModPow 3 z * PadicInt.toZModPow 3 z = 1)
    (hD : twoPeriodicDiscriminant θ = (2 : ℚ_[2]) ^ m * (z : ℚ_[2])) :
    (∃ w : ℚ_[2], w ^ 2 = twoPeriodicDiscriminant θ) ↔
      Even m ∧ PadicInt.toZModPow 3 z = 1 := by
  have hz : IsUnit z := PadicInt.isUnit_iff_toZModPow_three_mul_self.mpr hz_sq
  rw [exists_sq_eq_two_iff (twoPeriodicDiscriminant_ne_zero h0 h4), hD,
    dyadic_valuation_zpow_mul_coe_of_isUnit m hz, canonicalDigit_def, canonicalDigit_def,
    dyadic_unitPart_zpow_mul_coe_of_isUnit m hz,
    dyadic_digit_one_two_eq_zero_iff_toZModPow_three hz]

/-- On the dyadic norm shell $|\theta|_2 = 1/4$ ($\theta \neq 4$), `twoPeriodicDiscriminant θ`
is a square in $\mathbb{Q}_2$ if and only if $v_2(\theta - 4)$ is even and the canonical digits of
$\theta$ and $\theta - 4$ agree at indices $1$ and $2$. -/
theorem exists_sq_twoPeriodicDiscriminant_two_of_norm_eq_quarter_iff {θ : ℚ_[2]}
    (hnorm : ‖θ‖ = 1 / 4) (h4 : θ ≠ 4) :
    (∃ w : ℚ_[2], w ^ 2 = twoPeriodicDiscriminant θ) ↔
      Even (θ - 4).valuation ∧
        canonicalDigit θ 1 = canonicalDigit (θ - 4) 1 ∧
        canonicalDigit θ 2 = canonicalDigit (θ - 4) 2 := by
  obtain ⟨h0, hval2⟩ := (dyadic_norm_eq_zpow_iff 2).mp (by rw [hnorm]; norm_num)
  set m : ℤ := (θ - 4).valuation
  set u : ℤ_[2] := unitPart θ
  set w : ℤ_[2] := unitPart (θ - 4)
  have hu : IsUnit u := isUnit_unitPart_of_ne_zero h0
  have hw : IsUnit w := isUnit_unitPart_of_ne_zero (sub_ne_zero.mpr h4)
  have hθ_eq : θ = (2 : ℚ_[2]) ^ (2 : ℤ) * (u : ℚ_[2]) := by
    rw [dyadic_eq_zpow_valuation_mul_unitPart θ, hval2]
  have hw_eq : θ - 4 = (2 : ℚ_[2]) ^ m * (w : ℚ_[2]) :=
    dyadic_eq_zpow_valuation_mul_unitPart (θ - 4)
  have hD_eq : twoPeriodicDiscriminant θ =
      (2 : ℚ_[2]) ^ (2 + m) * ((u * w : ℤ_[2]) : ℚ_[2]) := by
    rw [twoPeriodicDiscriminant_eq_mul_sub_four, hw_eq]
    conv_lhs => rw [hθ_eq]
    rw [zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0), PadicInt.coe_mul]; ring
  have huw_sq := PadicInt.isUnit_iff_toZModPow_three_mul_self.mp (hu.mul hw)
  rw [exists_sq_disc_two_iff_of_eq h0 h4 _ huw_sq hD_eq, map_mul]
  have heven_iff : Even (2 + m) ↔ Even m :=
    ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩⟩
  have key : ∀ a b : ZMod (2 ^ 3), a * a = 1 → b * b = 1 → (a * b = 1 ↔ a = b) := by decide
  rw [heven_iff, key _ _ (PadicInt.isUnit_iff_toZModPow_three_mul_self.mp hu)
      (PadicInt.isUnit_iff_toZModPow_three_mul_self.mp hw),
    dyadic_toZModPow_three_eq_iff_digits hu hw,
    ← canonicalDigit_def, ← canonicalDigit_def, ← canonicalDigit_def, ← canonicalDigit_def]

/-- Explicit binary-digit characterization on $|\theta|_2 = 1/4$ ($\theta \neq 4$):
`twoPeriodicDiscriminant θ` is a square in $\mathbb{Q}_2$ if and only if either
$(\theta_1, \theta_2, \theta_3, \theta_4) = (0, 1, 0, 1)$ (corresponding to
$v_2(\theta - 4) = 4$) or $\theta_1 = \theta_2 = 0$, $v_2(\theta - 4)$ is even (hence $\ge 6$), and
the canonical digits of $\theta - 4$ at indices $1$ and $2$ vanish. -/
theorem exists_sq_twoPeriodicDiscriminant_two_of_norm_eq_quarter_digits_iff {θ : ℚ_[2]}
    (hnorm : ‖θ‖ = 1 / 4) (h4 : θ ≠ 4) :
    (∃ w : ℚ_[2], w ^ 2 = twoPeriodicDiscriminant θ) ↔
      (canonicalDigit θ 1 = 0 ∧ canonicalDigit θ 2 = 1 ∧
        canonicalDigit θ 3 = 0 ∧ canonicalDigit θ 4 = 1) ∨
      (canonicalDigit θ 1 = 0 ∧ canonicalDigit θ 2 = 0 ∧
        Even (θ - 4).valuation ∧
        canonicalDigit (θ - 4) 1 = 0 ∧ canonicalDigit (θ - 4) 2 = 0) := by
  rw [exists_sq_twoPeriodicDiscriminant_two_of_norm_eq_quarter_iff hnorm h4]
  obtain ⟨h0, hval2⟩ := (dyadic_norm_eq_zpow_iff 2).mp (by rw [hnorm]; norm_num)
  set u : ℤ_[2] := unitPart θ
  set w : ℤ_[2] := unitPart (θ - 4)
  have hu : IsUnit u := isUnit_unitPart_of_ne_zero h0
  have hw : IsUnit w := isUnit_unitPart_of_ne_zero (sub_ne_zero.mpr h4)
  have hθ_eq : θ = (2 : ℚ_[2]) ^ (2 : ℤ) * (u : ℚ_[2]) := by
    rw [dyadic_eq_zpow_valuation_mul_unitPart θ, hval2]
  have hu1_ne : (u - 1 : ℤ_[2]) ≠ 0 := fun heq ↦ h4 <| by
    rw [hθ_eq, sub_eq_zero.mp heq, PadicInt.coe_one]; norm_num
  have hsub_eq : θ - 4 = (2 : ℚ_[2]) ^ (2 : ℤ) * ((u - 1 : ℤ_[2]) : ℚ_[2]) := by
    rw [hθ_eq, PadicInt.coe_sub, PadicInt.coe_one]; ring
  generalize hs : (u - 1).valuation = s
  have hval_sub : (θ - 4).valuation = 2 + (s : ℤ) := by
    have hv := Padic.valuation_p_zpow_mul (p := 2) 2 (PadicInt.coe_ne_zero.mpr hu1_ne)
    rw [Nat.cast_ofNat] at hv; rw [hsub_eq, hv, PadicInt.valuation_coe, hs]
  have hu_eq : u = 1 + (2 : ℤ_[2]) ^ s * w := by
    apply Subtype.ext
    have hw_eq : θ - 4 = (2 : ℚ_[2]) ^ (θ - 4).valuation * (w : ℚ_[2]) :=
      dyadic_eq_zpow_valuation_mul_unitPart (θ - 4)
    rw [hval_sub, zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0), zpow_natCast, mul_assoc, hsub_eq]
      at hw_eq
    have hcancel := mul_left_cancel₀ (by norm_num : (2 : ℚ_[2]) ^ (2 : ℤ) ≠ 0) hw_eq
    rw [PadicInt.coe_sub, PadicInt.coe_one] at hcancel
    rw [PadicInt.coe_add, PadicInt.coe_one, PadicInt.coe_mul, PadicInt.coe_pow,
      show ((2 : ℤ_[2]) : ℚ_[2]) = 2 by norm_cast]
    linear_combination hcancel
  simp_rw [canonicalDigit_def, show unitPart θ = u from rfl, show unitPart (θ - 4) = w from rfl]
  have hu_sq := PadicInt.isUnit_iff_toZModPow_three_mul_self.mp hu
  have hw_sq := PadicInt.isUnit_iff_toZModPow_three_mul_self.mp hw
  rcases s with _ | _ | _ | t
  · exfalso
    have heq3 := congrArg (PadicInt.toZModPow 3) hu_eq
    rw [pow_zero, one_mul, map_add, map_one] at heq3
    exact (by decide : ∀ a b : ZMod (2 ^ 3), a * a = 1 → b * b = 1 → a ≠ 1 + b) _ _ hu_sq hw_sq heq3
  · have hnot_even : ¬ Even (θ - 4).valuation := by rw [hval_sub]; decide
    have heq3 := congrArg (PadicInt.toZModPow 3) hu_eq
    rw [pow_one, map_add, map_one, map_mul, map_ofNat] at heq3
    have hu_d1 : u.digit 1 = 1 := by
      have hd1 := u.digit_lt 1; have hd2 := u.digit_lt 2
      have hval3 := congrArg ZMod.val heq3
      rw [PadicInt.val_toZModPow_eq_appr, dyadic_appr_three_of_isUnit hu] at hval3
      have hb := (by decide : ∀ b : ZMod (2 ^ 3), b * b = 1 →
        (1 + 2 * b).val = 3 ∨ (1 + 2 * b).val = 7) _ hw_sq
      omega
    simp [hnot_even, hu_d1]
  · have heven : Even (θ - 4).valuation := by rw [hval_sub]; exact ⟨2, rfl⟩
    have hd1 := u.digit_lt 1; have hd2 := u.digit_lt 2
    have hd3 := u.digit_lt 3; have hd4 := u.digit_lt 4
    have hwd1 := w.digit_lt 1; have hwd2 := w.digit_lt 2
    have h5 : u.appr 5 = 1 + 4 * (1 + w.digit 1 * 2 + w.digit 2 * 4) := by
      have hw_shift := PadicInt.eq_appr_add_pow_mul_iterate_digitShift w 3
      rw [dyadic_appr_three_of_isUnit hw] at hw_shift
      have hdvd : (2 : ℤ_[2]) ^ 5 ∣
          u - ((1 + 4 * (1 + w.digit 1 * 2 + w.digit 2 * 4) : ℕ) : ℤ_[2]) := by
        refine ⟨(PadicInt.digitShift (p := 2))^[3] w, ?_⟩
        rw [hu_eq]; push_cast at hw_shift ⊢; linear_combination (4 : ℤ_[2]) * hw_shift
      have hmod5 := congrArg ZMod.val ((PadicInt.toZModPow_eq_iff_dvd_sub 5).mpr hdvd).symm
      rwa [PadicInt.val_toZModPow_eq_appr, map_natCast,
        ZMod.val_natCast_of_lt (by omega : 1 + 4 * (1 + w.digit 1 * 2 + w.digit 2 * 4) < 2 ^ 5)]
        at hmod5
    rw [dyadic_appr_five_of_isUnit hu] at h5
    have hdigs : u.digit 1 = 0 ∧ u.digit 2 = 1 ∧ u.digit 3 = w.digit 1 ∧
        u.digit 4 = w.digit 2 := by omega
    rcases hdigs with ⟨hu1, hu2, hu3, hu4⟩
    simp [heven, hu1, hu2, hu3, hu4, eq_comm]
  · have hu_mod3 : PadicInt.toZModPow 3 u = 1 := by
      rw [hu_eq, show t + 3 = 3 + t by omega, pow_add, map_add, map_one, map_mul, map_mul,
        map_pow, map_ofNat, show (2 : ZMod (2 ^ 3)) ^ 3 = 0 by decide, zero_mul, zero_mul, add_zero]
    obtain ⟨hu1, hu2⟩ := (dyadic_digit_one_two_eq_zero_iff_toZModPow_three hu).mpr hu_mod3
    simp [hu1, hu2, eq_comm]

private lemma exists_sq_disc_two_of_valuation_neg {θ : ℚ_[2]} (h0 : θ ≠ 0) (h4 : θ ≠ 4)
    (hneg : θ.valuation < 0) : ∃ w : ℚ_[2], w ^ 2 = twoPeriodicDiscriminant θ := by
  set γ := θ.valuation
  set u := unitPart θ
  have hu_sq := PadicInt.isUnit_iff_toZModPow_three_mul_self.mp (isUnit_unitPart_of_ne_zero h0)
  have hθ_eq : θ = (2 : ℚ_[2]) ^ γ * (u : ℚ_[2]) := dyadic_eq_zpow_valuation_mul_unitPart θ
  let k : ℕ := (-γ).toNat
  have hk_eq : (k : ℤ) = -γ := Int.toNat_of_nonneg (by omega)
  set z : ℤ_[2] := u ^ 2 - (2 : ℤ_[2]) ^ (k + 2) * u
  have hz_mod3 : PadicInt.toZModPow 3 z = 1 := by
    dsimp only [z]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k + 2 by omega)
    rw [ht, pow_add, map_sub, sq, map_mul, map_mul, map_mul, map_pow, map_ofNat,
      show (2 : ZMod (2 ^ 3)) ^ 3 = 0 by decide, zero_mul, zero_mul, sub_zero, hu_sq]
  have hD_eq : twoPeriodicDiscriminant θ = (2 : ℚ_[2]) ^ (2 * γ) * (z : ℚ_[2]) := by
    rw [twoPeriodicDiscriminant_def]; conv_lhs => rw [hθ_eq]
    dsimp only [z]
    rw [PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_mul, PadicInt.coe_pow,
      show ((2 : ℤ_[2]) : ℚ_[2]) = 2 by norm_cast, pow_add, ← zpow_natCast (2 : ℚ_[2]) k, hk_eq]
    have hzpow1 : ((2 : ℚ_[2]) ^ γ) ^ 2 = (2 : ℚ_[2]) ^ (2 * γ) := by
      rw [sq, ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0), two_mul]
    have hzpow2 : (2 : ℚ_[2]) ^ (2 * γ) * (2 : ℚ_[2]) ^ (-γ) = (2 : ℚ_[2]) ^ γ := by
      rw [← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]; congr 1; omega
    calc ((2 : ℚ_[2]) ^ γ * (u : ℚ_[2])) ^ 2 - 4 * ((2 : ℚ_[2]) ^ γ * (u : ℚ_[2]))
        = ((2 : ℚ_[2]) ^ γ) ^ 2 * (u : ℚ_[2]) ^ 2 -
            4 * (((2 : ℚ_[2]) ^ (2 * γ) * (2 : ℚ_[2]) ^ (-γ)) * (u : ℚ_[2])) := by rw [hzpow2]; ring
      _ = (2 : ℚ_[2]) ^ (2 * γ) *
            ((u : ℚ_[2]) ^ 2 - (2 : ℚ_[2]) ^ (-γ) * (2 : ℚ_[2]) ^ 2 * (u : ℚ_[2])) := by
            rw [hzpow1]; ring
  exact (exists_sq_disc_two_iff_of_eq h0 h4 (2 * γ) (by rw [hz_mod3]; rfl) hD_eq).mpr
    ⟨⟨γ, by ring⟩, hz_mod3⟩

private lemma exists_sq_disc_two_of_valuation_ge_five_iff {θ : ℚ_[2]} (h0 : θ ≠ 0) (h4 : θ ≠ 4)
    (hge5 : 5 ≤ θ.valuation) :
    (∃ w : ℚ_[2], w ^ 2 = twoPeriodicDiscriminant θ) ↔
      Even θ.valuation ∧ canonicalDigit θ 1 = 1 ∧ canonicalDigit θ 2 = 1 := by
  set γ := θ.valuation
  set u := unitPart θ
  have hu : IsUnit u := isUnit_unitPart_of_ne_zero h0
  have hu_sq := PadicInt.isUnit_iff_toZModPow_three_mul_self.mp hu
  have hθ_eq : θ = (2 : ℚ_[2]) ^ γ * (u : ℚ_[2]) := dyadic_eq_zpow_valuation_mul_unitPart θ
  let k : ℕ := (γ - 2).toNat
  have hk_eq : (k : ℤ) = γ - 2 := Int.toNat_of_nonneg (by omega)
  set z : ℤ_[2] := (2 : ℤ_[2]) ^ k * u ^ 2 - u
  have hz_mod3 : PadicInt.toZModPow 3 z = -PadicInt.toZModPow 3 u := by
    dsimp only [z]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
    rw [ht, pow_add, map_sub, map_mul, map_mul, map_pow, map_ofNat,
      show (2 : ZMod (2 ^ 3)) ^ 3 = 0 by decide, zero_mul, zero_mul, zero_sub]
  have hz_props : PadicInt.toZModPow 3 z * PadicInt.toZModPow 3 z = 1 ∧
      (PadicInt.toZModPow 3 z = 1 ↔ PadicInt.toZModPow 3 u = 7) := by
    rw [hz_mod3]
    exact (by decide : ∀ a : ZMod (2 ^ 3), a * a = 1 → (-a) * (-a) = 1 ∧ (-a = 1 ↔ a = 7)) _ hu_sq
  have hD_eq : twoPeriodicDiscriminant θ = (2 : ℚ_[2]) ^ (γ + 2) * (z : ℚ_[2]) := by
    rw [twoPeriodicDiscriminant_def]; conv_lhs => rw [hθ_eq]
    dsimp only [z]
    rw [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_pow,
      show ((2 : ℤ_[2]) : ℚ_[2]) = 2 by norm_cast, ← zpow_natCast (2 : ℚ_[2]) k, hk_eq]
    have hzpow : (2 : ℚ_[2]) ^ (γ + 2) * (2 : ℚ_[2]) ^ (γ - 2) = ((2 : ℚ_[2]) ^ γ) ^ 2 := by
      rw [sq, ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0),
        ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]; congr 1; omega
    calc ((2 : ℚ_[2]) ^ γ * (u : ℚ_[2])) ^ 2 - 4 * ((2 : ℚ_[2]) ^ γ * (u : ℚ_[2]))
        = ((2 : ℚ_[2]) ^ (γ + 2) * (2 : ℚ_[2]) ^ (γ - 2)) * (u : ℚ_[2]) ^ 2 -
            (2 : ℚ_[2]) ^ (γ + 2) * (u : ℚ_[2]) := by
            rw [hzpow, zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]; ring
      _ = (2 : ℚ_[2]) ^ (γ + 2) * ((2 : ℚ_[2]) ^ (γ - 2) * (u : ℚ_[2]) ^ 2 - (u : ℚ_[2])) := by
            ring
  rw [exists_sq_disc_two_iff_of_eq h0 h4 (γ + 2) hz_props.1 hD_eq, hz_props.2,
    dyadic_toZModPow_three_eq_seven_iff hu, ← canonicalDigit_def, ← canonicalDigit_def]
  have heven_iff : Even (γ + 2) ↔ Even θ.valuation := by dsimp only [γ]; simp
  rw [heven_iff]

/-- Necessary and sufficient criterion across all dyadic norm shells for
`twoPeriodicDiscriminant θ` ($\theta \notin \{0, 4\}$) to be a square in $\mathbb{Q}_2$. -/
theorem exists_sq_twoPeriodicDiscriminant_two_iff {θ : ℚ_[2]} (h0 : θ ≠ 0) (h4 : θ ≠ 4) :
    (∃ w : ℚ_[2], w ^ 2 = twoPeriodicDiscriminant θ) ↔
      (1 < ‖θ‖) ∨
      (‖θ‖ = 1 / 4 ∧
        ((canonicalDigit θ 1 = 0 ∧ canonicalDigit θ 2 = 1 ∧
          canonicalDigit θ 3 = 0 ∧ canonicalDigit θ 4 = 1) ∨
         (canonicalDigit θ 1 = 0 ∧ canonicalDigit θ 2 = 0 ∧
          Even (θ - 4).valuation ∧
          canonicalDigit (θ - 4) 1 = 0 ∧ canonicalDigit (θ - 4) 2 = 0))) ∨
      (‖θ‖ = 1 / 16 ∧ canonicalDigit θ 1 = 1 ∧ canonicalDigit θ 2 = 0) ∨
      (‖θ‖ ≤ 1 / 32 ∧ Even θ.valuation ∧
        canonicalDigit θ 1 = 1 ∧ canonicalDigit θ 2 = 1) := by
  set γ : ℤ := θ.valuation
  set u : ℤ_[2] := unitPart θ
  have hu : IsUnit u := isUnit_unitPart_of_ne_zero h0
  have hu_sq := PadicInt.isUnit_iff_toZModPow_three_mul_self.mp hu
  have hθ_eq : θ = (2 : ℚ_[2]) ^ γ * (u : ℚ_[2]) := dyadic_eq_zpow_valuation_mul_unitPart θ
  have hnorm_θ : ‖θ‖ = (2 : ℝ) ^ (-γ) := by simpa using Padic.norm_eq_zpow_neg_valuation h0
  by_cases hγ_neg : γ < 0
  · exact iff_of_true (exists_sq_disc_two_of_valuation_neg h0 h4 hγ_neg)
      (Or.inl (one_lt_norm_iff_valuation_lt_zero.mpr ⟨h0, hγ_neg⟩))
  rcases eq_or_ne γ 0 with hγ0 | hγ_ne0
  · have hnorm1 : ‖θ‖ = 1 := by rw [hnorm_θ, hγ0]; norm_num
    set z : ℤ_[2] := u ^ 2 - 4 * u
    have hz_mod3 : PadicInt.toZModPow 3 z = 5 := by
      dsimp only [z]; rw [map_sub, sq, map_mul, map_mul, map_ofNat]
      exact (by decide : ∀ a : ZMod (2 ^ 3), a * a = 1 → a * a - 4 * a = 5) _ hu_sq
    have hD_eq : twoPeriodicDiscriminant θ = (2 : ℚ_[2]) ^ (0 : ℤ) * (z : ℚ_[2]) := by
      rw [twoPeriodicDiscriminant_def]; conv_lhs => rw [hθ_eq]
      rw [hγ0, _root_.zpow_zero]; dsimp only [z]
      rw [PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_mul,
        show ((4 : ℤ_[2]) : ℚ_[2]) = 4 by norm_cast]; ring
    rw [exists_sq_disc_two_iff_of_eq h0 h4 0 (by rw [hz_mod3]; decide) hD_eq, hz_mod3]
    exact iff_of_false (fun ⟨_, h⟩ ↦ absurd h (by decide)) (by rw [hnorm1]; norm_num)
  rcases eq_or_ne γ 1 with hγ1 | hγ_ne1
  · have hnorm_half : ‖θ‖ = 1 / 2 := by rw [hnorm_θ, hγ1]; norm_num
    set z : ℤ_[2] := u ^ 2 - 2 * u
    have hz_props : PadicInt.toZModPow 3 z * PadicInt.toZModPow 3 z = 1 ∧
        PadicInt.toZModPow 3 z ≠ 1 := by
      dsimp only [z]; rw [map_sub, sq, map_mul, map_mul, map_ofNat]
      exact (by decide : ∀ a : ZMod (2 ^ 3), a * a = 1 →
        (a * a - 2 * a) * (a * a - 2 * a) = 1 ∧ a * a - 2 * a ≠ 1) _ hu_sq
    have hD_eq : twoPeriodicDiscriminant θ = (2 : ℚ_[2]) ^ (2 : ℤ) * (z : ℚ_[2]) := by
      rw [twoPeriodicDiscriminant_def]; conv_lhs => rw [hθ_eq]; rw [hγ1]
      rw [PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_mul,
        show ((2 : ℤ_[2]) : ℚ_[2]) = 2 by norm_cast]; ring
    rw [exists_sq_disc_two_iff_of_eq h0 h4 2 hz_props.1 hD_eq]
    exact iff_of_false (fun ⟨_, h⟩ ↦ hz_props.2 h) (by rw [hnorm_half]; norm_num)
  rcases eq_or_ne γ 2 with hγ2 | hγ_ne2
  · have hnorm_q : ‖θ‖ = 1 / 4 := by rw [hnorm_θ, hγ2]; norm_num
    rw [exists_sq_twoPeriodicDiscriminant_two_of_norm_eq_quarter_digits_iff hnorm_q h4]
    refine ⟨fun h ↦ Or.inr (Or.inl ⟨hnorm_q, h⟩), ?_⟩
    rintro (hgt | ⟨-, h⟩ | ⟨h16, -⟩ | ⟨hle, -⟩) <;> first | exact h | linarith
  rcases eq_or_ne γ 3 with hγ3 | hγ_ne3
  · have hnorm_8 : ‖θ‖ = 1 / 8 := by rw [hnorm_θ, hγ3]; norm_num
    set z : ℤ_[2] := 2 * u ^ 2 - u
    have hz_sq : PadicInt.toZModPow 3 z * PadicInt.toZModPow 3 z = 1 := by
      dsimp only [z]; rw [map_sub, map_mul, sq, map_mul, map_ofNat]
      exact (by decide : ∀ a : ZMod (2 ^ 3), a * a = 1 →
        (2 * (a * a) - a) * (2 * (a * a) - a) = 1) _ hu_sq
    have hD_eq : twoPeriodicDiscriminant θ = (2 : ℚ_[2]) ^ (5 : ℤ) * (z : ℚ_[2]) := by
      rw [twoPeriodicDiscriminant_def]; conv_lhs => rw [hθ_eq]; rw [hγ3]
      rw [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow,
        show ((2 : ℤ_[2]) : ℚ_[2]) = 2 by norm_cast]; ring
    rw [exists_sq_disc_two_iff_of_eq h0 h4 5 hz_sq hD_eq]
    exact iff_of_false (fun ⟨hev, _⟩ ↦ (by decide : ¬ Even (5 : ℤ)) hev) (by rw [hnorm_8]; norm_num)
  rcases eq_or_ne γ 4 with hγ4 | hγ_ne4
  · have hnorm_16 : ‖θ‖ = 1 / 16 := by rw [hnorm_θ, hγ4]; norm_num
    set z : ℤ_[2] := 4 * u ^ 2 - u
    have hz_props : PadicInt.toZModPow 3 z * PadicInt.toZModPow 3 z = 1 ∧
        (PadicInt.toZModPow 3 z = 1 ↔ PadicInt.toZModPow 3 u = 3) := by
      dsimp only [z]; rw [map_sub, map_mul, sq, map_mul, map_ofNat]
      exact (by decide : ∀ a : ZMod (2 ^ 3), a * a = 1 →
        (4 * (a * a) - a) * (4 * (a * a) - a) = 1 ∧ (4 * (a * a) - a = 1 ↔ a = 3)) _ hu_sq
    have hD_eq : twoPeriodicDiscriminant θ = (2 : ℚ_[2]) ^ (6 : ℤ) * (z : ℚ_[2]) := by
      rw [twoPeriodicDiscriminant_def]; conv_lhs => rw [hθ_eq]; rw [hγ4]
      rw [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow,
        show ((4 : ℤ_[2]) : ℚ_[2]) = 4 by norm_cast]; ring
    rw [exists_sq_disc_two_iff_of_eq h0 h4 6 hz_props.1 hD_eq, hz_props.2,
      dyadic_toZModPow_three_eq_three_iff hu, ← canonicalDigit_def, ← canonicalDigit_def]
    refine ⟨fun ⟨_, hd⟩ ↦ Or.inr (Or.inr (Or.inl ⟨hnorm_16, hd⟩)), ?_⟩
    rintro (hgt | ⟨hq, -⟩ | ⟨-, hd⟩ | ⟨hle, -⟩) <;> first | exact ⟨⟨3, rfl⟩, hd⟩ | linarith
  · have hγ_ge5 : 5 ≤ γ := by omega
    have hle_32 : ‖θ‖ ≤ 1 / 32 := (dyadic_norm_le_thirtySecond_iff h0).mpr hγ_ge5
    rw [exists_sq_disc_two_of_valuation_ge_five_iff h0 h4 hγ_ge5]
    refine ⟨fun ⟨hev, hd1, hd2⟩ ↦ Or.inr (Or.inr (Or.inr ⟨hle_32, hev, hd1, hd2⟩)), ?_⟩
    rintro (hgt | ⟨hq, -⟩ | ⟨h16, -⟩ | ⟨-, hev, hd1, hd2⟩) <;>
      first | exact ⟨hev, hd1, hd2⟩ | linarith

/-- Exhaustive classification of the number of minimal $2$-periodic points of `hcOperator lam`
on $C_0(\mathbb{N}, \mathbb{Q}_2)$ across all parameter sequences `lam`. -/
theorem natCard_twoPeriodicPointSet_two (lam : C₀(ℕ, ℚ_[2])) :
    Nat.card (twoPeriodicPointSet lam) =
      @ite ℕ
        ((1 < ‖hcSum lam‖) ∨
         (‖hcSum lam‖ = 1 / 4 ∧
           ((canonicalDigit (hcSum lam) 1 = 0 ∧ canonicalDigit (hcSum lam) 2 = 1 ∧
             canonicalDigit (hcSum lam) 3 = 0 ∧ canonicalDigit (hcSum lam) 4 = 1) ∨
            (hcSum lam ≠ 4 ∧ canonicalDigit (hcSum lam) 1 = 0 ∧
             canonicalDigit (hcSum lam) 2 = 0 ∧ Even (hcSum lam - 4).valuation ∧
             canonicalDigit (hcSum lam - 4) 1 = 0 ∧ canonicalDigit (hcSum lam - 4) 2 = 0))) ∨
         (‖hcSum lam‖ = 1 / 16 ∧
           canonicalDigit (hcSum lam) 1 = 1 ∧ canonicalDigit (hcSum lam) 2 = 0) ∨
         (‖hcSum lam‖ ≤ 1 / 32 ∧ Even (hcSum lam).valuation ∧
           canonicalDigit (hcSum lam) 1 = 1 ∧ canonicalDigit (hcSum lam) 2 = 1))
        (Classical.propDecidable _) 2 0 := by
  rcases eq_or_ne (hcSum lam) 0 with h0 | h0
  · rw [natCard_twoPeriodicPointSet_of_eq_zero_or_eq_four (Or.inl h0)]
    exact (ite_two_zero_eq_zero (by simp [h0])).symm
  rcases eq_or_ne (hcSum lam) 4 with h4 | h4
  · rw [natCard_twoPeriodicPointSet_of_eq_zero_or_eq_four (Or.inr h4)]
    have h4_eq : (4 : ℚ_[2]) = (2 : ℚ_[2]) ^ (2 : ℤ) * ((1 : ℤ_[2]) : ℚ_[2]) := by
      rw [PadicInt.coe_one]; norm_num
    have hval4 : (4 : ℚ_[2]).valuation = 2 := by
      rw [h4_eq, dyadic_valuation_zpow_mul_coe_of_isUnit 2 isUnit_one]
    have hnorm4 : ‖(4 : ℚ_[2])‖ = 1 / 4 := by
      have hn := (dyadic_norm_eq_zpow_iff (x := 4) 2).mpr ⟨by norm_num, hval4⟩
      rwa [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num] at hn
    have hd4_2 : canonicalDigit (4 : ℚ_[2]) 2 = 0 := by
      rw [h4_eq, canonicalDigit_def, dyadic_unitPart_zpow_mul_coe_of_isUnit 2 isUnit_one,
        PadicInt.digit_eq_appr_div, show (1 : ℤ_[2]) = ((1 : ℕ) : ℤ_[2]) by norm_cast,
        PadicInt.appr_natCast]; decide
    refine (ite_two_zero_eq_zero ?_).symm
    rintro (hgt | ⟨-, ⟨_, hd2, _⟩ | ⟨hne4, _⟩⟩ | ⟨h16, -⟩ | ⟨hle, -⟩)
    · rw [h4, hnorm4] at hgt; norm_num at hgt
    · rw [h4, hd4_2] at hd2; omega
    · exact hne4 h4
    · rw [h4, hnorm4] at h16; norm_num at h16
    · rw [h4, hnorm4] at hle; norm_num at hle
  rw [natCard_twoPeriodicPointSet h0 h4]
  have hiff := exists_sq_twoPeriodicDiscriminant_two_iff h0 h4
  rw [twoPeriodicDiscriminant_def] at hiff
  refine ite_two_zero_congr (hiff.trans ?_)
  simp only [h4, ne_eq, not_false_eq_true, true_and]

/-- On $C_0(\mathbb{N}, \mathbb{Q}_2)$, when $\left|\sum_n \lambda_n\right|_2 > 1$,
`hcOperator lam` has exactly $2$ minimal $2$-periodic points. -/
theorem natCard_twoPeriodicPointSet_two_of_one_lt_norm {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : 1 < ‖hcSum lam‖) :
    Nat.card (twoPeriodicPointSet lam) = 2 := by
  rw [natCard_twoPeriodicPointSet_two lam]; exact ite_two_zero_eq_two (Or.inl hnorm)

/-- On $C_0(\mathbb{N}, \mathbb{Q}_2)$, when $\left|\sum_n \lambda_n\right|_2 = 1$,
`hcOperator lam` has $0$ minimal $2$-periodic points (for both $\theta_2 = 0$ and
$\theta_2 = 1$). -/
theorem natCard_twoPeriodicPointSet_two_of_norm_eq_one {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : ‖hcSum lam‖ = 1) :
    Nat.card (twoPeriodicPointSet lam) = 0 := by
  rw [natCard_twoPeriodicPointSet_two lam]
  exact ite_two_zero_eq_zero (by rw [hnorm]; norm_num)

/-- On $C_0(\mathbb{N}, \mathbb{Q}_2)$, when $\left|\sum_n \lambda_n\right|_2 = 1/2$,
`hcOperator lam` has $0$ minimal $2$-periodic points (for both $\theta_1 = 0$ and
$\theta_1 = 1$). -/
theorem natCard_twoPeriodicPointSet_two_of_norm_eq_half {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : ‖hcSum lam‖ = 1 / 2) :
    Nat.card (twoPeriodicPointSet lam) = 0 := by
  rw [natCard_twoPeriodicPointSet_two lam]
  exact ite_two_zero_eq_zero (by rw [hnorm]; norm_num)

/-- On $C_0(\mathbb{N}, \mathbb{Q}_2)$ with $\left|\sum_n \lambda_n\right|_2 = 1/4$,
`hcOperator lam` has $2$ minimal $2$-periodic points if either
$(\theta_1, \theta_2, \theta_3, \theta_4) = (0, 1, 0, 1)$ or $\sum_n \lambda_n \neq 4$,
$\theta_1 = \theta_2 = 0$, $v_2(\sum_n \lambda_n - 4)$ is even, and the canonical digits of
$\sum_n \lambda_n - 4$ at indices $1, 2$ vanish, and $0$ minimal $2$-periodic points otherwise. -/
theorem natCard_twoPeriodicPointSet_two_of_norm_eq_quarter {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : ‖hcSum lam‖ = 1 / 4) :
    Nat.card (twoPeriodicPointSet lam) =
      @ite ℕ
        ((canonicalDigit (hcSum lam) 1 = 0 ∧ canonicalDigit (hcSum lam) 2 = 1 ∧
           canonicalDigit (hcSum lam) 3 = 0 ∧ canonicalDigit (hcSum lam) 4 = 1) ∨
         (hcSum lam ≠ 4 ∧ canonicalDigit (hcSum lam) 1 = 0 ∧
           canonicalDigit (hcSum lam) 2 = 0 ∧ Even (hcSum lam - 4).valuation ∧
           canonicalDigit (hcSum lam - 4) 1 = 0 ∧ canonicalDigit (hcSum lam - 4) 2 = 0))
        (Classical.propDecidable _) 2 0 := by
  rw [natCard_twoPeriodicPointSet_two lam]
  refine ite_two_zero_congr ⟨?_, fun h ↦ Or.inr (Or.inl ⟨hnorm, h⟩)⟩
  rintro (hgt | ⟨-, hq⟩ | ⟨h16, -⟩ | ⟨hle, -⟩) <;> first | exact hq | linarith

/-- On $C_0(\mathbb{N}, \mathbb{Q}_2)$, when $\left|\sum_n \lambda_n\right|_2 = 1/4$ and
$\theta_1 = 1$, `hcOperator lam` has $0$ minimal $2$-periodic points. -/
theorem natCard_twoPeriodicPointSet_two_of_norm_eq_quarter_of_digit_one {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : ‖hcSum lam‖ = 1 / 4) (hd1 : canonicalDigit (hcSum lam) 1 = 1) :
    Nat.card (twoPeriodicPointSet lam) = 0 := by
  rw [natCard_twoPeriodicPointSet_two_of_norm_eq_quarter hnorm]
  exact ite_two_zero_eq_zero (by simp [hd1])

/-- On $C_0(\mathbb{N}, \mathbb{Q}_2)$, when $\left|\sum_n \lambda_n\right|_2 = 1/8$,
`hcOperator lam` has $0$ minimal $2$-periodic points. -/
theorem natCard_twoPeriodicPointSet_two_of_norm_eq_eighth {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : ‖hcSum lam‖ = 1 / 8) :
    Nat.card (twoPeriodicPointSet lam) = 0 := by
  rw [natCard_twoPeriodicPointSet_two lam]
  exact ite_two_zero_eq_zero (by rw [hnorm]; norm_num)

/-- On $C_0(\mathbb{N}, \mathbb{Q}_2)$, when $\left|\sum_n \lambda_n\right|_2 = 1/16$,
$\theta_1 = 1$, and $\theta_2 = 0$, `hcOperator lam` has exactly $2$ minimal $2$-periodic
points. -/
theorem natCard_twoPeriodicPointSet_two_of_norm_eq_sixteenth_eq_two {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : ‖hcSum lam‖ = 1 / 16) (hd1 : canonicalDigit (hcSum lam) 1 = 1)
    (hd2 : canonicalDigit (hcSum lam) 2 = 0) :
    Nat.card (twoPeriodicPointSet lam) = 2 := by
  rw [natCard_twoPeriodicPointSet_two lam]
  exact ite_two_zero_eq_two (Or.inr (Or.inr (Or.inl ⟨hnorm, hd1, hd2⟩)))

/-- On $C_0(\mathbb{N}, \mathbb{Q}_2)$, when $\left|\sum_n \lambda_n\right|_2 = 1/16$ and either
$\theta_1 = 0$ or $\theta_2 = 1$, `hcOperator lam` has $0$ minimal $2$-periodic points. -/
theorem natCard_twoPeriodicPointSet_two_of_norm_eq_sixteenth_eq_zero {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : ‖hcSum lam‖ = 1 / 16)
    (h : canonicalDigit (hcSum lam) 1 = 0 ∨ canonicalDigit (hcSum lam) 2 = 1) :
    Nat.card (twoPeriodicPointSet lam) = 0 := by
  rw [natCard_twoPeriodicPointSet_two lam]
  refine ite_two_zero_eq_zero ?_
  rintro (hgt | ⟨hq, -⟩ | ⟨-, hd1, hd2⟩ | ⟨hle, -⟩) <;> try linarith
  rcases h with h0 | h1 <;> omega

/-- On $C_0(\mathbb{N}, \mathbb{Q}_2)$, when $\left|\sum_n \lambda_n\right|_2 \le 1/32$ and
$v_2(\sum_n \lambda_n)$ is odd, `hcOperator lam` has $0$ minimal $2$-periodic points. -/
theorem natCard_twoPeriodicPointSet_two_of_norm_le_thirtySecond_of_not_even {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : ‖hcSum lam‖ ≤ 1 / 32) (hodd : ¬ Even (hcSum lam).valuation) :
    Nat.card (twoPeriodicPointSet lam) = 0 := by
  rw [natCard_twoPeriodicPointSet_two lam]
  refine ite_two_zero_eq_zero ?_
  rintro (hgt | ⟨hq, -⟩ | ⟨h16, -⟩ | ⟨-, hev, -⟩) <;> first | exact hodd hev | linarith

/-- On $C_0(\mathbb{N}, \mathbb{Q}_2)$, when $\left|\sum_n \lambda_n\right|_2 \le 1/32$,
$v_2(\sum_n \lambda_n)$ is even, and $\theta_1 = \theta_2 = 1$, `hcOperator lam` has exactly
$2$ minimal $2$-periodic points. -/
theorem natCard_twoPeriodicPointSet_two_of_norm_le_thirtySecond_eq_two {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : ‖hcSum lam‖ ≤ 1 / 32) (heven : Even (hcSum lam).valuation)
    (hd1 : canonicalDigit (hcSum lam) 1 = 1) (hd2 : canonicalDigit (hcSum lam) 2 = 1) :
    Nat.card (twoPeriodicPointSet lam) = 2 := by
  rw [natCard_twoPeriodicPointSet_two lam]
  exact ite_two_zero_eq_two (Or.inr (Or.inr (Or.inr ⟨hnorm, heven, hd1, hd2⟩)))

/-- On $C_0(\mathbb{N}, \mathbb{Q}_2)$, when $\left|\sum_n \lambda_n\right|_2 \le 1/32$ and either
$\theta_1 = 0$ or $\theta_2 = 0$, `hcOperator lam` has $0$ minimal $2$-periodic points. -/
theorem natCard_twoPeriodicPointSet_two_of_norm_le_thirtySecond_eq_zero {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : ‖hcSum lam‖ ≤ 1 / 32)
    (h : canonicalDigit (hcSum lam) 1 = 0 ∨ canonicalDigit (hcSum lam) 2 = 0) :
    Nat.card (twoPeriodicPointSet lam) = 0 := by
  rw [natCard_twoPeriodicPointSet_two lam]
  refine ite_two_zero_eq_zero ?_
  rintro (hgt | ⟨hq, -⟩ | ⟨h16, -⟩ | ⟨-, -, hd1, hd2⟩) <;> try linarith
  rcases h with h0 | h0 <;> omega

end DyadicCase

/-! ### Dyadic concrete counterexamples and witnesses -/

section DyadicExamples

private lemma dyadic_nat_props {n k m : ℕ} {r : ℝ} (h : n = 2 ^ k * m) (hm : Nat.Coprime 2 m)
    (hr : (2 : ℝ) ^ (-(k : ℤ)) = r) :
    ((n : ℕ) : ℚ_[2]) ≠ 0 ∧ ((n : ℕ) : ℚ_[2]).valuation = (k : ℤ) ∧
      ‖((n : ℕ) : ℚ_[2])‖ = r ∧
      ∀ j : ℕ, canonicalDigit ((n : ℕ) : ℚ_[2]) j = (m % 2 ^ (j + 1)) / 2 ^ j := by
  have hu : IsUnit (m : ℤ_[2]) := PadicInt.isUnit_natCast_of_coprime hm
  have heq : ((n : ℕ) : ℚ_[2]) = (2 : ℚ_[2]) ^ (k : ℤ) * ((m : ℤ_[2]) : ℚ_[2]) := by
    rw [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_natCast, PadicInt.coe_natCast]
  have hval : ((n : ℕ) : ℚ_[2]).valuation = (k : ℤ) := by
    rw [heq, dyadic_valuation_zpow_mul_coe_of_isUnit (k : ℤ) hu]
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hne : ((n : ℕ) : ℚ_[2]) ≠ 0 := by
    rw [h]; exact Nat.cast_ne_zero.mpr (mul_ne_zero (pow_ne_zero k (by omega)) hm0)
  refine ⟨hne, hval, hr ▸ (dyadic_norm_eq_zpow_iff (k : ℤ)).mpr ⟨hne, hval⟩, fun j ↦ ?_⟩
  rw [heq, canonicalDigit_def, dyadic_unitPart_zpow_mul_coe_of_isUnit (k : ℤ) hu,
    PadicInt.digit_eq_appr_div, PadicInt.appr_natCast]

private lemma dyadic_single_props {n k m : ℕ} {r : ℝ} (hn4 : n ≠ 4)
    (h : n = 2 ^ k * m) (hm : Nat.Coprime 2 m) (hr : (2 : ℝ) ^ (-(k : ℤ)) = r) :
    let lam : C₀(ℕ, ℚ_[2]) := ZeroAtInftyContinuousMap.single 0 (n : ℚ_[2])
    hcSum lam ≠ 0 ∧ hcSum lam ≠ 4 ∧ (hcSum lam).valuation = (k : ℤ) ∧
      ‖hcSum lam‖ = r ∧
      ∀ j : ℕ, canonicalDigit (hcSum lam) j = (m % 2 ^ (j + 1)) / 2 ^ j := by
  dsimp only
  rw [hcSum_single]
  obtain ⟨hne, hval, hnorm, hdig⟩ := dyadic_nat_props h hm hr
  refine ⟨hne, ?_, hval, hnorm, hdig⟩
  rw [show (4 : ℚ_[2]) = ((4 : ℕ) : ℚ_[2]) by norm_num]
  exact Nat.cast_injective.ne hn4

/-- Concrete witness on $C_0(\mathbb{N}, \mathbb{Q}_2)$ at $\lambda = 5 e_0$: $\theta = 5 \notin
\{0, 4\}$ satisfies $|\theta|_2 = 1$ and $\theta_2 = 1$, while `twoPeriodicPointSet lam` has
cardinality $0$. -/
theorem natCard_twoPeriodicPointSet_two_five_counterexample :
    let lam : C₀(ℕ, ℚ_[2]) := ZeroAtInftyContinuousMap.single 0 5
    hcSum lam ≠ 0 ∧ hcSum lam ≠ 4 ∧ ‖hcSum lam‖ = 1 ∧ canonicalDigit (hcSum lam) 2 = 1 ∧
      Nat.card (twoPeriodicPointSet lam) = 0 := by
  obtain ⟨h0, h4, -, hnorm, hdig⟩ :=
    dyadic_single_props (n := 5) (k := 0) (m := 5) (r := 1) (by decide) rfl (by decide)
      (by norm_num)
  rw [Nat.cast_ofNat] at h0 h4 hnorm hdig
  exact ⟨h0, h4, hnorm, by rw [hdig 2]; decide,
    natCard_twoPeriodicPointSet_two_of_norm_eq_one hnorm⟩

/-- Concrete witness on $C_0(\mathbb{N}, \mathbb{Q}_2)$ at $\lambda = 2 e_0$: $\theta = 2 \notin
\{0, 4\}$ satisfies $|\theta|_2 = 1/2$ and $\theta_1 = 0$, while `twoPeriodicPointSet lam` has
cardinality $0$. -/
theorem natCard_twoPeriodicPointSet_two_two_counterexample :
    let lam : C₀(ℕ, ℚ_[2]) := ZeroAtInftyContinuousMap.single 0 2
    hcSum lam ≠ 0 ∧ hcSum lam ≠ 4 ∧ ‖hcSum lam‖ = 1 / 2 ∧ canonicalDigit (hcSum lam) 1 = 0 ∧
      Nat.card (twoPeriodicPointSet lam) = 0 := by
  obtain ⟨h0, h4, -, hnorm, hdig⟩ :=
    dyadic_single_props (n := 2) (k := 1) (m := 1) (r := 1 / 2) (by decide) rfl (by decide)
      (by norm_num)
  rw [Nat.cast_ofNat] at h0 h4 hnorm hdig
  exact ⟨h0, h4, hnorm, by rw [hdig 1]; decide,
    natCard_twoPeriodicPointSet_two_of_norm_eq_half hnorm⟩

/-- Concrete witness on $C_0(\mathbb{N}, \mathbb{Q}_2)$ at $\lambda = 52 e_0$ ($\theta = 4 \cdot
13$): $\theta \notin \{0, 4\}$ satisfies $|\theta|_2 = 1/4$ and
$(\theta_1, \theta_2, \theta_3, \theta_4) = (0, 1, 1, 0)$, while `twoPeriodicPointSet lam` has
cardinality $0$. -/
theorem natCard_twoPeriodicPointSet_two_fiftyTwo_counterexample :
    let lam : C₀(ℕ, ℚ_[2]) := ZeroAtInftyContinuousMap.single 0 52
    hcSum lam ≠ 0 ∧ hcSum lam ≠ 4 ∧ ‖hcSum lam‖ = 1 / 4 ∧
      canonicalDigit (hcSum lam) 1 = 0 ∧ canonicalDigit (hcSum lam) 2 = 1 ∧
      canonicalDigit (hcSum lam) 3 = 1 ∧ canonicalDigit (hcSum lam) 4 = 0 ∧
      Nat.card (twoPeriodicPointSet lam) = 0 := by
  obtain ⟨h0, h4, -, hnorm, hdig⟩ :=
    dyadic_single_props (n := 52) (k := 2) (m := 13) (r := 1 / 4) (by decide) rfl (by decide)
      (by norm_num)
  rw [Nat.cast_ofNat] at h0 h4 hnorm hdig
  have hd2 : canonicalDigit (hcSum (ZeroAtInftyContinuousMap.single 0 (52 : ℚ_[2]))) 2 = 1 := by
    rw [hdig 2]; decide
  have hd3 : canonicalDigit (hcSum (ZeroAtInftyContinuousMap.single 0 (52 : ℚ_[2]))) 3 = 1 := by
    rw [hdig 3]; decide
  refine ⟨h0, h4, hnorm, by rw [hdig 1]; decide, hd2, hd3, by rw [hdig 4]; decide, ?_⟩
  rw [natCard_twoPeriodicPointSet_two_of_norm_eq_quarter hnorm]
  refine ite_two_zero_eq_zero ?_
  rintro (⟨-, -, h3, -⟩ | ⟨-, -, h2, -⟩) <;> omega

/-- Concrete positive witness on $C_0(\mathbb{N}, \mathbb{Q}_2)$ at $\lambda = 84 e_0$ ($\theta =
4 \cdot 21$): $\theta \notin \{0, 4\}$ satisfies $|\theta|_2 = 1/4$ and
$(\theta_1, \theta_2, \theta_3, \theta_4) = (0, 1, 0, 1)$, giving $2$ minimal $2$-periodic points.
-/
theorem natCard_twoPeriodicPointSet_two_eightyFour_witness :
    let lam : C₀(ℕ, ℚ_[2]) := ZeroAtInftyContinuousMap.single 0 84
    hcSum lam ≠ 0 ∧ hcSum lam ≠ 4 ∧ ‖hcSum lam‖ = 1 / 4 ∧
      canonicalDigit (hcSum lam) 1 = 0 ∧ canonicalDigit (hcSum lam) 2 = 1 ∧
      canonicalDigit (hcSum lam) 3 = 0 ∧ canonicalDigit (hcSum lam) 4 = 1 ∧
      Nat.card (twoPeriodicPointSet lam) = 2 := by
  obtain ⟨h0, h4, -, hnorm, hdig⟩ :=
    dyadic_single_props (n := 84) (k := 2) (m := 21) (r := 1 / 4) (by decide) rfl (by decide)
      (by norm_num)
  rw [Nat.cast_ofNat] at h0 h4 hnorm hdig
  have hd1 : canonicalDigit (hcSum (ZeroAtInftyContinuousMap.single 0 (84 : ℚ_[2]))) 1 = 0 := by
    rw [hdig 1]; decide
  have hd2 : canonicalDigit (hcSum (ZeroAtInftyContinuousMap.single 0 (84 : ℚ_[2]))) 2 = 1 := by
    rw [hdig 2]; decide
  have hd3 : canonicalDigit (hcSum (ZeroAtInftyContinuousMap.single 0 (84 : ℚ_[2]))) 3 = 0 := by
    rw [hdig 3]; decide
  have hd4 : canonicalDigit (hcSum (ZeroAtInftyContinuousMap.single 0 (84 : ℚ_[2]))) 4 = 1 := by
    rw [hdig 4]; decide
  refine ⟨h0, h4, hnorm, hd1, hd2, hd3, hd4, ?_⟩
  rw [natCard_twoPeriodicPointSet_two_of_norm_eq_quarter hnorm]
  exact ite_two_zero_eq_two (Or.inl ⟨hd1, hd2, hd3, hd4⟩)

/-- Concrete positive witness on $C_0(\mathbb{N}, \mathbb{Q}_2)$ at $\lambda = 68 e_0$ ($\theta =
4 \cdot 17 = 4 + 64$): $\theta \notin \{0, 4\}$ satisfies $|\theta|_2 = 1/4$,
$\theta_1 = \theta_2 = 0$, $v_2(\theta - 4) = 6$ even, and $(\theta - 4)_1 = (\theta - 4)_2 = 0$,
giving $2$ minimal $2$-periodic points. -/
theorem natCard_twoPeriodicPointSet_two_sixtyEight_witness :
    let lam : C₀(ℕ, ℚ_[2]) := ZeroAtInftyContinuousMap.single 0 68
    hcSum lam ≠ 0 ∧ hcSum lam ≠ 4 ∧ ‖hcSum lam‖ = 1 / 4 ∧
      canonicalDigit (hcSum lam) 1 = 0 ∧ canonicalDigit (hcSum lam) 2 = 0 ∧
      canonicalDigit (hcSum lam) 3 = 0 ∧ canonicalDigit (hcSum lam) 4 = 1 ∧
      Even (hcSum lam - 4).valuation ∧
      canonicalDigit (hcSum lam - 4) 1 = 0 ∧ canonicalDigit (hcSum lam - 4) 2 = 0 ∧
      Nat.card (twoPeriodicPointSet lam) = 2 := by
  obtain ⟨h0, h4, -, hnorm, hdig⟩ :=
    dyadic_single_props (n := 68) (k := 2) (m := 17) (r := 1 / 4) (by decide) rfl (by decide)
      (by norm_num)
  rw [Nat.cast_ofNat] at h0 h4 hnorm hdig
  obtain ⟨-, hval_sub, -, hdig_sub⟩ :=
    dyadic_nat_props (n := 64) (k := 6) (m := 1) (r := 1 / 64) rfl (by decide) (by norm_num)
  have hsub : hcSum (ZeroAtInftyContinuousMap.single 0 (68 : ℚ_[2])) - 4 = ((64 : ℕ) : ℚ_[2]) := by
    rw [hcSum_single]; norm_num
  have hd1 : canonicalDigit (hcSum (ZeroAtInftyContinuousMap.single 0 (68 : ℚ_[2]))) 1 = 0 := by
    rw [hdig 1]; decide
  have hd2 : canonicalDigit (hcSum (ZeroAtInftyContinuousMap.single 0 (68 : ℚ_[2]))) 2 = 0 := by
    rw [hdig 2]; decide
  have hev_sub : Even (hcSum (ZeroAtInftyContinuousMap.single 0 (68 : ℚ_[2])) - 4).valuation := by
    rw [hsub, hval_sub]; exact ⟨3, rfl⟩
  have hsd1 :
      canonicalDigit (hcSum (ZeroAtInftyContinuousMap.single 0 (68 : ℚ_[2])) - 4) 1 = 0 := by
    rw [hsub, hdig_sub 1]; decide
  have hsd2 :
      canonicalDigit (hcSum (ZeroAtInftyContinuousMap.single 0 (68 : ℚ_[2])) - 4) 2 = 0 := by
    rw [hsub, hdig_sub 2]; decide
  refine ⟨h0, h4, hnorm, hd1, hd2, by rw [hdig 3]; decide, by rw [hdig 4]; decide,
    hev_sub, hsd1, hsd2, ?_⟩
  rw [natCard_twoPeriodicPointSet_two_of_norm_eq_quarter hnorm]
  exact ite_two_zero_eq_two (Or.inr ⟨h4, hd1, hd2, hev_sub, hsd1, hsd2⟩)

/-- Concrete witness on $C_0(\mathbb{N}, \mathbb{Q}_2)$ at $\lambda = 80 e_0$ ($\theta = 16 \cdot
5$): $\theta \notin \{0, 4\}$ satisfies $|\theta|_2 = 1/16$ and $(\theta_1, \theta_2) = (0, 1)$,
while `twoPeriodicPointSet lam` has cardinality $0$. -/
theorem natCard_twoPeriodicPointSet_two_eighty_counterexample :
    let lam : C₀(ℕ, ℚ_[2]) := ZeroAtInftyContinuousMap.single 0 80
    hcSum lam ≠ 0 ∧ hcSum lam ≠ 4 ∧ ‖hcSum lam‖ = 1 / 16 ∧
      canonicalDigit (hcSum lam) 1 = 0 ∧ canonicalDigit (hcSum lam) 2 = 1 ∧
      Nat.card (twoPeriodicPointSet lam) = 0 := by
  obtain ⟨h0, h4, -, hnorm, hdig⟩ :=
    dyadic_single_props (n := 80) (k := 4) (m := 5) (r := 1 / 16) (by decide) rfl (by decide)
      (by norm_num)
  rw [Nat.cast_ofNat] at h0 h4 hnorm hdig
  have hd1 : canonicalDigit (hcSum (ZeroAtInftyContinuousMap.single 0 (80 : ℚ_[2]))) 1 = 0 := by
    rw [hdig 1]; decide
  exact ⟨h0, h4, hnorm, hd1, by rw [hdig 2]; decide,
    natCard_twoPeriodicPointSet_two_of_norm_eq_sixteenth_eq_zero hnorm (Or.inl hd1)⟩

/-- Concrete witness on $C_0(\mathbb{N}, \mathbb{Q}_2)$ at $\lambda = 48 e_0$ ($\theta = 16 \cdot
3$): $\theta \notin \{0, 4\}$ satisfies $|\theta|_2 = 1/16$ and $(\theta_1, \theta_2) = (1, 0)$,
while `twoPeriodicPointSet lam` has cardinality $2$. -/
theorem natCard_twoPeriodicPointSet_two_fortyEight_counterexample :
    let lam : C₀(ℕ, ℚ_[2]) := ZeroAtInftyContinuousMap.single 0 48
    hcSum lam ≠ 0 ∧ hcSum lam ≠ 4 ∧ ‖hcSum lam‖ = 1 / 16 ∧
      canonicalDigit (hcSum lam) 1 = 1 ∧ canonicalDigit (hcSum lam) 2 = 0 ∧
      Nat.card (twoPeriodicPointSet lam) = 2 := by
  obtain ⟨h0, h4, -, hnorm, hdig⟩ :=
    dyadic_single_props (n := 48) (k := 4) (m := 3) (r := 1 / 16) (by decide) rfl (by decide)
      (by norm_num)
  rw [Nat.cast_ofNat] at h0 h4 hnorm hdig
  have hd1 : canonicalDigit (hcSum (ZeroAtInftyContinuousMap.single 0 (48 : ℚ_[2]))) 1 = 1 := by
    rw [hdig 1]; decide
  have hd2 : canonicalDigit (hcSum (ZeroAtInftyContinuousMap.single 0 (48 : ℚ_[2]))) 2 = 0 := by
    rw [hdig 2]; decide
  exact ⟨h0, h4, hnorm, hd1, hd2,
    natCard_twoPeriodicPointSet_two_of_norm_eq_sixteenth_eq_two hnorm hd1 hd2⟩

/-- Concrete witness on $C_0(\mathbb{N}, \mathbb{Q}_2)$ at $\lambda = 64 e_0$ ($\theta = 2^6$):
$\theta \notin \{0, 4\}$ satisfies $0 < |\theta|_2 \le 1/32$, $v_2(\theta) = 6$ even, and
$\theta_1 = \theta_2 = 0$, while `twoPeriodicPointSet lam` has cardinality $0$. -/
theorem natCard_twoPeriodicPointSet_two_sixtyFour_counterexample :
    let lam : C₀(ℕ, ℚ_[2]) := ZeroAtInftyContinuousMap.single 0 64
    hcSum lam ≠ 0 ∧ hcSum lam ≠ 4 ∧ 0 < ‖hcSum lam‖ ∧ ‖hcSum lam‖ ≤ 1 / 32 ∧
      Even (hcSum lam).valuation ∧
      canonicalDigit (hcSum lam) 1 = 0 ∧ canonicalDigit (hcSum lam) 2 = 0 ∧
      Nat.card (twoPeriodicPointSet lam) = 0 := by
  obtain ⟨h0, h4, hval, hnorm, hdig⟩ :=
    dyadic_single_props (n := 64) (k := 6) (m := 1) (r := 1 / 64) (by decide) rfl (by decide)
      (by norm_num)
  rw [Nat.cast_ofNat] at h0 h4 hval hnorm hdig
  have hle : ‖hcSum (ZeroAtInftyContinuousMap.single 0 (64 : ℚ_[2]))‖ ≤ 1 / 32 := by
    rw [hnorm]; norm_num
  have hd1 : canonicalDigit (hcSum (ZeroAtInftyContinuousMap.single 0 (64 : ℚ_[2]))) 1 = 0 := by
    rw [hdig 1]; decide
  exact ⟨h0, h4, by rw [hnorm]; norm_num, hle, by rw [hval]; exact ⟨3, rfl⟩, hd1,
    by rw [hdig 2]; decide,
    natCard_twoPeriodicPointSet_two_of_norm_le_thirtySecond_eq_zero hle (Or.inl hd1)⟩

/-- Concrete witness on $C_0(\mathbb{N}, \mathbb{Q}_2)$ at $\lambda = 448 e_0$ ($\theta = 2^6 \cdot
7$): $\theta \notin \{0, 4\}$ satisfies $0 < |\theta|_2 \le 1/32$, $v_2(\theta) = 6$ even, and
$\theta_1 = \theta_2 = 1$, while `twoPeriodicPointSet lam` has cardinality $2$. -/
theorem natCard_twoPeriodicPointSet_two_fourFortyEight_counterexample :
    let lam : C₀(ℕ, ℚ_[2]) := ZeroAtInftyContinuousMap.single 0 448
    hcSum lam ≠ 0 ∧ hcSum lam ≠ 4 ∧ 0 < ‖hcSum lam‖ ∧ ‖hcSum lam‖ ≤ 1 / 32 ∧
      Even (hcSum lam).valuation ∧
      canonicalDigit (hcSum lam) 1 = 1 ∧ canonicalDigit (hcSum lam) 2 = 1 ∧
      Nat.card (twoPeriodicPointSet lam) = 2 := by
  obtain ⟨h0, h4, hval, hnorm, hdig⟩ :=
    dyadic_single_props (n := 448) (k := 6) (m := 7) (r := 1 / 64) (by decide) rfl (by decide)
      (by norm_num)
  rw [Nat.cast_ofNat] at h0 h4 hval hnorm hdig
  have hle : ‖hcSum (ZeroAtInftyContinuousMap.single 0 (448 : ℚ_[2]))‖ ≤ 1 / 32 := by
    rw [hnorm]; norm_num
  have hev : Even (hcSum (ZeroAtInftyContinuousMap.single 0 (448 : ℚ_[2]))).valuation := by
    rw [hval]; exact ⟨3, rfl⟩
  have hd1 : canonicalDigit (hcSum (ZeroAtInftyContinuousMap.single 0 (448 : ℚ_[2]))) 1 = 1 := by
    rw [hdig 1]; decide
  have hd2 : canonicalDigit (hcSum (ZeroAtInftyContinuousMap.single 0 (448 : ℚ_[2]))) 2 = 1 := by
    rw [hdig 2]; decide
  exact ⟨h0, h4, by rw [hnorm]; norm_num, hle, hev, hd1, hd2,
    natCard_twoPeriodicPointSet_two_of_norm_le_thirtySecond_eq_two hle hev hd1 hd2⟩

end DyadicExamples

end Papers.arxiv_2207_04379
