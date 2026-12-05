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

public import Papers.arxiv_2207_04379.OddDepressedCubic

import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Classification of Fixed Points of the $p$-adic Hard-Core Operator ($p \ge 5$)

This module formalizes §3.1 (Case $p > 3$, Lemma 2 `\label{existsol}` and Theorem 3 `\label{N1}`)
of `arXiv:2207.04379v1` for the $p$-adic Hard-Core operator
$F_\lambda : C_0(\mathbb{N}, \mathbb{Q}_p) \to C_0(\mathbb{N}, \mathbb{Q}_p)$:

1. **Solvability of $t^3 - t/3 - (\theta + 2/27) = 0$ in $\mathbb{Q}_p$ ($p \ge 5$)**:
   `exists_hcDepressedCubic_odd_iff` (Lemma 2).
2. **Exact cardinality of `fixedPointSet lam` ($p \ge 5$)**:
   `natCard_fixedPointSet_of_five_le` (Theorem 3), incorporating the $\theta = 0$
   pole exclusion and the corrected degenerate-discriminant and modulo-$p$ discriminant
   conditions.
3. **Concrete $p = 5$ counterexamples and witnesses on $C_0(\mathbb{N}, \mathbb{Q}_5)$**:
   `depressedCubic_five_seventyNine_div_twentySeven_counterexample`,
   `natCard_fixedPointSet_five_zero_witness`, and
   `natCard_fixedPointSet_five_neg_four_div_twentySeven_witness`.

## Main declarations

- `Papers.arxiv_2207_04379.exists_hcDepressedCubic_odd_iff`.
- `Papers.arxiv_2207_04379.natCard_fixedPointSet_of_five_le`.
- `Papers.arxiv_2207_04379.depressedCubic_five_seventyNine_div_twentySeven_counterexample`.
- `Papers.arxiv_2207_04379.natCard_fixedPointSet_five_zero_witness`.
- `Papers.arxiv_2207_04379.natCard_fixedPointSet_five_neg_four_div_twentySeven_witness`.

## Source correspondence

- `main.tex` (`arXiv:2207.04379v1`):
  - §3.1, Lemma 2 (`\label{existsol}`, lines 292–298): `exists_hcDepressedCubic_odd_iff`.
  - §3.1, Theorem 3 (`\label{N1}`, lines 305–322): `natCard_fixedPointSet_of_five_le`.

## Source formalization notes

- In §3.1 (line 289), the modulo-$p$ discriminant is printed as $D_0 = -4 a_0^3 - 27 b_0^3$ instead
  of $\bar{D}_0 = -4 a_0^3 - 27 b_0^2 \pmod p$ (`cubicUnitDiscMod`), witnessed over
  $\mathbb{Q}_5$ at $\lambda = (79/27) e_0$ by
  `depressedCubic_five_seventyNine_div_twentySeven_counterexample`.
- In Theorem 3 (`\label{N1}`, line 310), the degenerate discriminant branch
  $|\theta + 2/27|_p = 1, D = 0$ is listed with fixed-point count $3$, whereas when
  $\theta \neq 0$ (`b = \theta + 2/27 \neq 0`) the equation $t^3 - t/3 = \theta + 2/27$ has one
  double root and one simple root (`2` fixed points, witnessed at $\lambda = (-4/27) e_0$ by
  `natCard_fixedPointSet_five_neg_four_div_twentySeven_witness`), and when $\theta = 0$ the
  double root $t = -1/3$ corresponds to the excluded pole $z = -1$ (`1` fixed point, witnessed
  at $\lambda = 0$ by `natCard_fixedPointSet_five_zero_witness`).
-/

public section

namespace Papers.arxiv_2207_04379

open scoped ZeroAtInfty

/-! ### Lemma 2, Theorem 3, and $p = 5$ witnesses for the Hard-Core operator -/

section HardCoreOdd

private lemma neg_one_div_three_props {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (-1 / 3 : ℚ_[p]) ≠ 0 ∧ ‖(-1 / 3 : ℚ_[p])‖ = 1 ∧
      (-1 / 3 : ℚ_[p]).valuation = 0 ∧ Even (-1 / 3 : ℚ_[p]).valuation := by
  obtain ⟨-, -, -, -, -, h3q, -, h3u⟩ := prime_five_le_props hp5
  have hne : (-1 / 3 : ℚ_[p]) ≠ 0 := div_ne_zero (by norm_num) h3q
  have hnorm : ‖(-1 / 3 : ℚ_[p])‖ = 1 := by
    rw [norm_div, norm_neg, norm_one, show ‖(3 : ℚ_[p])‖ = ‖(3 : ℤ_[p])‖ from rfl,
      PadicInt.isUnit_iff.mp h3u, div_one]
  have hval : (-1 / 3 : ℚ_[p]).valuation = 0 := by
    rw [valuation_div_eq (by norm_num) h3q, valuation_neg_eq, Padic.valuation_one,
      show (3 : ℚ_[p]) = ((3 : ℤ_[p]) : ℚ_[p]) by norm_cast, PadicInt.valuation_coe,
      PadicInt.valuation_eq_zero_of_isUnit h3u]; simp
  exact ⟨hne, hnorm, hval, by rw [hval]; exact Even.zero⟩

private lemma ite_eq_of_iff {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    {a₁ a₂ b₁ b₂ : ℕ} (h : P ↔ Q) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    @ite ℕ P dP a₁ b₁ = @ite ℕ Q dQ a₂ b₂ := by
  by_cases hP : P
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hP),
      ite_eq_left_of_eq_true _ _ (eq_true (h.mp hP)), ha]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hP),
      ite_eq_right_of_eq_false _ _ (eq_false (mt h.mpr hP)), hb]

/-- Solvability criterion for the fixed-point depressed cubic $t^3 - t/3 - (\theta + 2/27) = 0$
in $\mathbb{Q}_p$ for any prime $p \ge 5$ and $\theta \neq -2/27$. -/
theorem exists_hcDepressedCubic_odd_iff {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {θ : ℚ_[p]} (hθ : θ ≠ -2 / 27) :
    (∃ t : ℚ_[p], t ^ 3 - t / 3 - (θ + 2 / 27) = 0) ↔
      (1 < ‖θ + 2 / 27‖ ∧ (3 : ℤ) ∣ (θ + 2 / 27).valuation ∧
        (canonicalDigit (θ + 2 / 27) 0 : ZMod p) ^ ((p - 1) / Nat.gcd 3 (p - 1)) = 1) ∨
      (‖θ + 2 / 27‖ = 1 ∧
        cubicUnitDiscMod (-1 / 3) (θ + 2 / 27) *
          (cubicRecurrenceSeq (canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ZMod p)
            (canonicalDigit (θ + 2 / 27) 0 : ZMod p) (p - 2)) ^ 2 ≠
            9 * (canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ZMod p) ^ 2) ∨
      (‖θ + 2 / 27‖ < 1) := by
  obtain ⟨ha, hnorm_a, -, -⟩ := neg_one_div_three_props (p := p) hp5
  have hb : θ + 2 / 27 ≠ 0 := fun h0 ↦ hθ (by linear_combination h0)
  have heq_set : (∃ t : ℚ_[p], t ^ 3 - t / 3 - (θ + 2 / 27) = 0) ↔
      ∃ x : ℚ_[p], x ^ 3 + (-1 / 3 : ℚ_[p]) * x = θ + 2 / 27 :=
    ⟨fun ⟨t, ht⟩ ↦ ⟨t, by linear_combination ht⟩, fun ⟨x, hx⟩ ↦ ⟨x, by linear_combination hx⟩⟩
  have hnn := norm_nonneg (θ + 2 / 27)
  have h1 : ‖(-1 / 3 : ℚ_[p])‖ ^ 3 < ‖θ + 2 / 27‖ ^ 2 ↔ 1 < ‖θ + 2 / 27‖ := by
    rw [hnorm_a, one_pow]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have h2 : ‖(-1 / 3 : ℚ_[p])‖ ^ 3 = ‖θ + 2 / 27‖ ^ 2 ↔ ‖θ + 2 / 27‖ = 1 := by
    rw [hnorm_a, one_pow]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by rw [h]; norm_num⟩
  have h3 : ‖θ + 2 / 27‖ ^ 2 < ‖(-1 / 3 : ℚ_[p])‖ ^ 3 ↔ ‖θ + 2 / 27‖ < 1 := by
    rw [hnorm_a, one_pow]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [heq_set, exists_depressedCubic_odd_iff hp5 ha hb, h1, h2, h3]

/-- Exact cardinality of the non-singular fixed-point set `fixedPointSet lam` of `hcOperator lam`
on $C_0(\mathbb{N}, \mathbb{Q}_p)$ for every prime $p \ge 5$ and every parameter sequence `lam`. -/
theorem natCard_fixedPointSet_of_five_le {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (lam : C₀(ℕ, ℚ_[p])) :
    Nat.card (fixedPointSet lam) =
      @ite ℕ
        ((1 < ‖hcSum lam + 2 / 27‖ ∧ (3 : ℤ) ∣ (hcSum lam + 2 / 27).valuation ∧
            p % 3 = 1 ∧
            (canonicalDigit (hcSum lam + 2 / 27) 0 : ZMod p) ^ ((p - 1) / 3) = 1) ∨
         (‖hcSum lam + 2 / 27‖ = 1 ∧
            0 < ‖cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)‖ ∧
            ‖cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)‖ < 1 ∧
            Even (cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)).valuation ∧
            legendreSym p
              (canonicalDigit (cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)) 0 : ℤ) = 1) ∨
         (‖hcSum lam + 2 / 27‖ = 1 ∧
            ‖cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)‖ = 1 ∧
            cubicRecurrenceSeq (canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ZMod p)
              (canonicalDigit (hcSum lam + 2 / 27) 0 : ZMod p) (p - 2) = 0) ∨
         (‖hcSum lam + 2 / 27‖ < 1 ∧
            legendreSym p (-(canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ℤ)) = 1))
        (Classical.propDecidable _) 3
        (@ite ℕ
          (hcSum lam ≠ 0 ∧ ‖hcSum lam + 2 / 27‖ = 1 ∧
            cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27) = 0)
          (Classical.propDecidable _) 2
          (@ite ℕ
            (hcSum lam = 0 ∨
             (1 < ‖hcSum lam + 2 / 27‖ ∧ (3 : ℤ) ∣ (hcSum lam + 2 / 27).valuation ∧
                p % 3 = 2) ∨
             (‖hcSum lam + 2 / 27‖ = 1 ∧
                0 < ‖cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)‖ ∧
                ‖cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)‖ < 1 ∧
                (¬ Even (cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)).valuation ∨
                  legendreSym p
                    (canonicalDigit (cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)) 0 : ℤ) ≠ 1)) ∨
             (‖hcSum lam + 2 / 27‖ = 1 ∧
                cubicUnitDiscMod (-1 / 3) (hcSum lam + 2 / 27) *
                  (cubicRecurrenceSeq (canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ZMod p)
                    (canonicalDigit (hcSum lam + 2 / 27) 0 : ZMod p) (p - 2)) ^ 2 ≠ 0 ∧
                cubicUnitDiscMod (-1 / 3) (hcSum lam + 2 / 27) *
                  (cubicRecurrenceSeq (canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ZMod p)
                    (canonicalDigit (hcSum lam + 2 / 27) 0 : ZMod p) (p - 2)) ^ 2 ≠
                  9 * (canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ZMod p) ^ 2) ∨
             (‖hcSum lam + 2 / 27‖ < 1 ∧
                legendreSym p (-(canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ℤ)) ≠ 1))
            (Classical.propDecidable _) 1 0)) := by
  classical
  obtain ⟨ha, hnorm_a, -, hev_a⟩ := neg_one_div_three_props (p := p) hp5
  obtain ⟨hp2, -, -, -, -, h3q, h2u, h3u⟩ := prime_five_le_props hp5
  set θ := hcSum lam
  by_cases hθ0 : θ = 0
  · rw [natCard_fixedPointSet_of_hcSum_eq_zero hθ0]
    have h27u : IsUnit (27 : ℤ_[p]) := by
      rw [show (27 : ℤ_[p]) = 3 ^ 3 by norm_num]; exact h3u.pow 3
    have hD0 : cubicUnitDisc (-1 / 3 : ℚ_[p]) (2 / 27) = 0 := by
      have ha_eq : (-1 / 3 : ℚ_[p]) * (p : ℚ_[p]) ^ (-(-1 / 3 : ℚ_[p]).valuation) = -1 / 3 := by
        rw [(neg_one_div_three_props hp5).2.2.1, neg_zero, _root_.zpow_zero, mul_one]
      have hb_val : (2 / 27 : ℚ_[p]).valuation = 0 := by
        rw [valuation_div_eq (by norm_num) (by norm_num),
          show (2 : ℚ_[p]) = ((2 : ℤ_[p]) : ℚ_[p]) by norm_cast, PadicInt.valuation_coe,
          PadicInt.valuation_eq_zero_of_isUnit h2u,
          show (27 : ℚ_[p]) = ((27 : ℤ_[p]) : ℚ_[p]) by norm_cast, PadicInt.valuation_coe,
          PadicInt.valuation_eq_zero_of_isUnit h27u]; simp
      rw [cubicUnitDisc_def, ha_eq, hb_val, neg_zero, _root_.zpow_zero, mul_one]
      field_simp; ring
    have hnorm_b : ‖(2 / 27 : ℚ_[p])‖ = 1 := by
      rw [norm_div, show ‖(2 : ℚ_[p])‖ = ‖(2 : ℤ_[p])‖ from rfl,
        show ‖(27 : ℚ_[p])‖ = ‖(27 : ℤ_[p])‖ from rfl,
        PadicInt.isUnit_iff.mp h2u, PadicInt.isUnit_iff.mp h27u, div_one]
    have hb_eq : hcSum lam + 2 / 27 = 2 / 27 := by rw [show hcSum lam = θ from rfl, hθ0, zero_add]
    have hnot3 : ¬ ((1 < ‖hcSum lam + 2 / 27‖ ∧ (3 : ℤ) ∣ (hcSum lam + 2 / 27).valuation ∧
          p % 3 = 1 ∧
          (canonicalDigit (hcSum lam + 2 / 27) 0 : ZMod p) ^ ((p - 1) / 3) = 1) ∨
        (‖hcSum lam + 2 / 27‖ = 1 ∧ 0 < ‖cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)‖ ∧
          ‖cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)‖ < 1 ∧
          Even (cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)).valuation ∧
          legendreSym p (canonicalDigit (cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)) 0 : ℤ) = 1) ∨
        (‖hcSum lam + 2 / 27‖ = 1 ∧ ‖cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)‖ = 1 ∧
          cubicRecurrenceSeq (canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ZMod p)
            (canonicalDigit (hcSum lam + 2 / 27) 0 : ZMod p) (p - 2) = 0) ∨
        (‖hcSum lam + 2 / 27‖ < 1 ∧
          legendreSym p (-(canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ℤ)) = 1)) := by
      rw [hb_eq, hD0, hnorm_b, norm_zero]; norm_num
    have hnot2 : ¬ (hcSum lam ≠ 0 ∧ ‖hcSum lam + 2 / 27‖ = 1 ∧
        cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27) = 0) := fun h ↦ h.1 hθ0
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot3),
      ite_eq_right_of_eq_false _ _ (eq_false hnot2),
      ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hθ0))]
  · rw [natCard_fixedPointSet_eq_depressedCubic_of_ne_zero hθ0]
    by_cases hθ27 : θ = -2 / 27
    · have hb0 : hcSum lam + 2 / 27 = 0 := by rw [show hcSum lam = θ from rfl, hθ27]; ring
      have hset0 : {t : ℚ_[p] | t ^ 3 - t / 3 = 0} = {0} ∪ {t : ℚ_[p] | t ^ 2 = 1 / 3} := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
        rw [show t ^ 3 - t / 3 = t * (t ^ 2 - 1 / 3) by ring, mul_eq_zero, sub_eq_zero]
      have hdisj : Disjoint ({0} : Set ℚ_[p]) {t : ℚ_[p] | t ^ 2 = 1 / 3} := by
        rw [Set.disjoint_singleton_left, Set.mem_ofPred_eq]; norm_num
      have hfin_sq : {t : ℚ_[p] | t ^ 2 = 1 / 3}.Finite := by
        by_cases hsq : ∃ w : ℚ_[p], w ^ 2 = 1 / 3
        · obtain ⟨w, hw⟩ := hsq
          refine (({w, -w} : Finset ℚ_[p]).finite_toSet).subset fun t ht ↦ ?_
          rw [Set.mem_ofPred_eq, ← hw, sq_eq_sq_iff_eq_or_eq_neg] at ht; simpa using ht
        · have hempty : {t : ℚ_[p] | t ^ 2 = 1 / 3} = ∅ := by
            ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            exact fun ht ↦ hsq ⟨t, ht⟩
          rw [hempty]; exact Set.finite_empty
      have hcard_union : Nat.card {t : ℚ_[p] | t ^ 3 - t / 3 = 0} =
          1 + Nat.card {t : ℚ_[p] | t ^ 2 = 1 / 3} := by
        rw [hset0, Nat.card_coe_set_eq, Set.ncard_union_eq hdisj (Set.finite_singleton 0) hfin_sq,
          ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_unique]
      have h13_ne : (1 / 3 : ℚ_[p]) ≠ 0 := div_ne_zero one_ne_zero h3q
      have h13_eq : (1 / 3 : ℚ_[p]) = -(-1 / 3 : ℚ_[p]) := by ring
      rw [hb0, hcard_union, natCard_sq_eq h13_ne, h13_eq,
        exists_sq_eq_iff_legendreSym hp2 (neg_ne_zero.mpr ha), valuation_neg_eq,
        legendreSym_neg_canonicalDigit]
      have hnorm0 : ‖(0 : ℚ_[p])‖ < 1 := by simp
      have hnot2 : ¬ (hcSum lam ≠ 0 ∧ ‖(0 : ℚ_[p])‖ = 1 ∧
          cubicUnitDisc (-1 / 3) (0 : ℚ_[p]) = 0) := by simp
      by_cases hleg : legendreSym p (-(canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ℤ)) = 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hev_a, hleg⟩),
          ite_eq_left_of_eq_true _ _ (eq_true (Or.inr (Or.inr (Or.inr ⟨hnorm0, hleg⟩))))]
      · have hnot3 : ¬ ((1 < ‖(0 : ℚ_[p])‖ ∧ (3 : ℤ) ∣ (0 : ℚ_[p]).valuation ∧ p % 3 = 1 ∧
              (canonicalDigit (0 : ℚ_[p]) 0 : ZMod p) ^ ((p - 1) / 3) = 1) ∨
            (‖(0 : ℚ_[p])‖ = 1 ∧ 0 < ‖cubicUnitDisc (-1 / 3) (0 : ℚ_[p])‖ ∧
              ‖cubicUnitDisc (-1 / 3) (0 : ℚ_[p])‖ < 1 ∧
              Even (cubicUnitDisc (-1 / 3) (0 : ℚ_[p])).valuation ∧
              legendreSym p (canonicalDigit (cubicUnitDisc (-1 / 3) (0 : ℚ_[p])) 0 : ℤ) = 1) ∨
            (‖(0 : ℚ_[p])‖ = 1 ∧ ‖cubicUnitDisc (-1 / 3) (0 : ℚ_[p])‖ = 1 ∧
              cubicRecurrenceSeq (canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ZMod p)
                (canonicalDigit (0 : ℚ_[p]) 0 : ZMod p) (p - 2) = 0) ∨
            (‖(0 : ℚ_[p])‖ < 1 ∧
              legendreSym p (-(canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ℤ)) = 1)) := by
          simp [hleg]
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun ⟨_, h⟩ ↦ hleg h),
          ite_eq_right_of_eq_false _ _ (eq_false hnot3),
          ite_eq_right_of_eq_false _ _ (eq_false hnot2),
          ite_eq_left_of_eq_true _ _
            (eq_true (Or.inr (Or.inr (Or.inr (Or.inr ⟨hnorm0, hleg⟩)))))]
    · have hb : θ + 2 / 27 ≠ 0 := fun h0 ↦ hθ27 (by linear_combination h0)
      have heq_set : {t : ℚ_[p] | t ^ 3 - t / 3 = θ + 2 / 27} =
          {x : ℚ_[p] | x ^ 3 + (-1 / 3 : ℚ_[p]) * x = θ + 2 / 27} := by
        ext t; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linear_combination h
      have hnn := norm_nonneg (θ + 2 / 27)
      have h1 : (1 : ℝ) < ‖θ + 2 / 27‖ ^ 2 ↔ 1 < ‖θ + 2 / 27‖ :=
        ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
      have h2 : (1 : ℝ) = ‖θ + 2 / 27‖ ^ 2 ↔ ‖θ + 2 / 27‖ = 1 :=
        ⟨fun h ↦ by nlinarith, fun h ↦ by rw [h]; norm_num⟩
      have h3 : ‖θ + 2 / 27‖ ^ 2 < (1 : ℝ) ↔ ‖θ + 2 / 27‖ < 1 :=
        ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
      rw [show hcSum lam = θ from rfl, heq_set, natCard_depressedCubic_odd hp5 ha hb]
      refine ite_eq_of_iff
        (by rw [hnorm_a, one_pow]; simp only [h1, h2, h3, hev_a, true_and]) rfl ?_
      refine ite_eq_of_iff
        (by rw [hnorm_a, one_pow]; simp only [h2, hθ0, ne_eq, not_false_eq_true, true_and]) rfl ?_
      exact ite_eq_of_iff
        (by
          rw [hnorm_a, one_pow]
          simp only [h1, h2, h3, hθ0, hev_a, not_true_eq_false, false_or])
        rfl rfl

private lemma padic_five_unit_rat_props {n d : ℤ} (hn : ¬ (5 : ℤ) ∣ n) (hd : ¬ (5 : ℤ) ∣ d) :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ((n : ℚ_[5]) / (d : ℚ_[5])) ≠ 0 ∧
      ‖(n : ℚ_[5]) / (d : ℚ_[5])‖ = 1 ∧
      (canonicalDigit ((n : ℚ_[5]) / (d : ℚ_[5])) 0 : ZMod 5) =
        (n : ZMod 5) * (d : ZMod 5)⁻¹ := by
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hnu : IsUnit (n : ℤ_[5]) := PadicInt.isUnit_intCast_iff.mpr hn
  have hdu : IsUnit (d : ℤ_[5]) := PadicInt.isUnit_intCast_iff.mpr hd
  have hn0 : (n : ℚ_[5]) ≠ 0 := PadicInt.coe_ne_zero.mpr hnu.ne_zero
  have hd0 : (d : ℚ_[5]) ≠ 0 := PadicInt.coe_ne_zero.mpr hdu.ne_zero
  have hnorm : ‖(n : ℚ_[5]) / (d : ℚ_[5])‖ = 1 := by
    rw [norm_div, show ‖(n : ℚ_[5])‖ = ‖(n : ℤ_[5])‖ from rfl,
      show ‖(d : ℚ_[5])‖ = ‖(d : ℤ_[5])‖ from rfl,
      PadicInt.isUnit_iff.mp hnu, PadicInt.isUnit_iff.mp hdu, div_one]
  let u : ℤ_[5] := (n : ℤ_[5]) * (hdu.unit⁻¹ : ℤ_[5]ˣ)
  have hu : IsUnit u := hnu.mul (Units.isUnit _)
  have hdu_inv : (d : ℤ_[5]) * ((hdu.unit⁻¹ : ℤ_[5]ˣ) : ℤ_[5]) = 1 := by
    calc (d : ℤ_[5]) * ((hdu.unit⁻¹ : ℤ_[5]ˣ) : ℤ_[5])
        = (hdu.unit : ℤ_[5]) * ((hdu.unit⁻¹ : ℤ_[5]ˣ) : ℤ_[5]) := by rw [IsUnit.unit_spec]
      _ = ((hdu.unit * hdu.unit⁻¹ : ℤ_[5]ˣ) : ℤ_[5]) := by rw [Units.val_mul]
      _ = 1 := by rw [mul_inv_cancel, Units.val_one]
  have hcoe : (u : ℚ_[5]) = (n : ℚ_[5]) / (d : ℚ_[5]) := by
    dsimp only [u]
    rw [PadicInt.coe_mul, PadicInt.coe_intCast, div_eq_mul_inv]
    congr 1
    apply mul_left_cancel₀ hd0
    have hmul := congrArg ((↑) : ℤ_[5] → ℚ_[5]) hdu_inv
    rw [PadicInt.coe_mul, PadicInt.coe_intCast, PadicInt.coe_one] at hmul
    rw [hmul, mul_inv_cancel₀ hd0]
  refine ⟨div_ne_zero hn0 hd0, hnorm, ?_⟩
  rw [natCast_canonicalDigit_zero, ← hcoe, unitPart_coe_of_isUnit hu]
  dsimp only [u]
  rw [map_mul, map_intCast, ← div_eq_mul_inv, eq_div_iff (by
    rw [← map_intCast (PadicInt.toZMod (p := 5)) d]
    exact fun h0 ↦ PadicInt.not_isUnit_iff_dvd.mpr ((PadicInt.toZMod_eq_zero_iff_dvd _).mp h0) hdu)]
  have hinv_d : ((hdu.unit⁻¹ : ℤ_[5]ˣ) : ℤ_[5]) * (d : ℤ_[5]) = 1 := by
    rw [mul_comm]; exact hdu_inv
  have hm := congrArg (PadicInt.toZMod (p := 5)) hinv_d
  rw [map_mul, map_intCast, map_one] at hm
  rw [mul_assoc, hm, mul_one]

/-- Concrete counterexample at $p = 5$ for
$\lambda = (79/27) e_0 \in C_0(\mathbb{N}, \mathbb{Q}_5)$: here $a = -1/3$,
$b = \theta + 2/27 = 3$, $a_0 = 3$, $b_0 = 3$, and $u_3 = b_0 = 3$. Using $-4 a_0^3 - 27 b_0^3$
yields $(-4 a_0^3 - 27 b_0^3) u_3^2 \neq 9 a_0^2 \pmod 5$, whereas the corrected modulo-$5$
discriminant $\bar{D}_0 = -4 a_0^3 - 27 b_0^2 \equiv 4 \pmod 5$ satisfies
$\bar{D}_0 u_3^2 = 9 a_0^2$ and `fixedPointSet lam` is empty. -/
theorem depressedCubic_five_seventyNine_div_twentySeven_counterexample :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let lam : C₀(ℕ, ℚ_[5]) := ZeroAtInftyContinuousMap.single 0 (79 / 27)
    let a₀ : ZMod 5 := (canonicalDigit (-1 / 3 : ℚ_[5]) 0 : ZMod 5)
    let b₀ : ZMod 5 := (canonicalDigit (hcSum lam + 2 / 27) 0 : ZMod 5)
    ‖hcSum lam + 2 / 27‖ = 1 ∧
      (-4 * a₀ ^ 3 - 27 * b₀ ^ 3) * (cubicRecurrenceSeq a₀ b₀ 3) ^ 2 ≠ 9 * a₀ ^ 2 ∧
      cubicUnitDiscMod (-1 / 3) (hcSum lam + 2 / 27) * (cubicRecurrenceSeq a₀ b₀ 3) ^ 2 =
        9 * a₀ ^ 2 ∧
      fixedPointSet lam = ∅ := by
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  set lam : C₀(ℕ, ℚ_[5]) := ZeroAtInftyContinuousMap.single 0 (79 / 27)
  have hsum : hcSum lam = 79 / 27 := hcSum_single 0 (79 / 27)
  have hb_eq : hcSum lam + 2 / 27 = ((3 : ℤ) : ℚ_[5]) / ((1 : ℤ) : ℚ_[5]) := by
    rw [hsum]; norm_num
  have ha_eq : (-1 / 3 : ℚ_[5]) = ((-1 : ℤ) : ℚ_[5]) / ((3 : ℤ) : ℚ_[5]) := by norm_num
  obtain ⟨-, hnorm_b, hb₀⟩ := padic_five_unit_rat_props (n := 3) (d := 1) (by decide) (by decide)
  obtain ⟨-, -, ha₀⟩ := padic_five_unit_rat_props (n := -1) (d := 3) (by decide) (by decide)
  rw [← hb_eq] at hnorm_b hb₀
  rw [← ha_eq] at ha₀
  have h3inv : (3 : ZMod 5)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by rfl)
  have ha₀_val : (canonicalDigit (-1 / 3 : ℚ_[5]) 0 : ZMod 5) = 3 := by
    rw [ha₀]; push_cast; rw [h3inv]
    have hz : ((((-1) * 2 - 3 : ℤ) : ZMod 5)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr (by decide)
    push_cast at hz; linear_combination hz
  have hb₀_val : (canonicalDigit (hcSum lam + 2 / 27) 0 : ZMod 5) = 3 := by
    rw [hb₀]; push_cast; rw [inv_one]; rfl
  have hD_eq1 : ‖cubicUnitDisc (-1 / 3 : ℚ_[5]) (hcSum lam + 2 / 27)‖ = 1 := by
    rw [norm_cubicUnitDisc_eq_one_iff (neg_one_div_three_props (le_refl 5)).1
      (fun h0 ↦ by rw [h0, norm_zero] at hnorm_b; norm_num at hnorm_b),
      cubicUnitDiscMod_def, ha₀_val, hb₀_val]
    intro h0
    have hz : (((-4 * (3 : ℤ) ^ 3 - 27 * 3 ^ 2 : ℤ) : ZMod 5)) = 0 := by
      push_cast; linear_combination h0
    exact (by decide : ¬ (5 : ℤ) ∣ (-4 * 3 ^ 3 - 27 * 3 ^ 2))
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hz)
  have h9eq_val : (-4 * (3 : ZMod 5) ^ 3 - 27 * 3 ^ 2) * 3 ^ 2 = 9 * 3 ^ 2 := by
    have hz : ((((-4 * 3 ^ 3 - 27 * 3 ^ 2) * 3 ^ 2 - 9 * 3 ^ 2 : ℤ) : ZMod 5)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr (by decide)
    push_cast at hz; linear_combination hz
  have hcard0 : Nat.card (fixedPointSet lam) = 0 := by
    have hθ0 : hcSum lam ≠ 0 := by rw [hsum]; norm_num
    have hD_ne0 : cubicUnitDisc (-1 / 3 : ℚ_[5]) (hcSum lam + 2 / 27) ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hD_eq1; norm_num at hD_eq1
    have h9eq : cubicUnitDiscMod (-1 / 3 : ℚ_[5]) (hcSum lam + 2 / 27) *
        (cubicRecurrenceSeq (canonicalDigit (-1 / 3 : ℚ_[5]) 0 : ZMod 5)
          (canonicalDigit (hcSum lam + 2 / 27) 0 : ZMod 5) 3) ^ 2 =
        9 * (canonicalDigit (-1 / 3 : ℚ_[5]) 0 : ZMod 5) ^ 2 := by
      rw [cubicUnitDiscMod_def, cubicRecurrenceSeq_three, ha₀_val, hb₀_val]
      exact h9eq_val
    rw [natCard_fixedPointSet_of_five_le (le_refl 5) lam,
      show (5 - 2 : ℕ) = 3 by rfl, h9eq]
    simp only [hθ0, hnorm_b, hD_eq1, hD_ne0, ha₀_val, hb₀_val, ne_eq, not_true_eq_false,
      and_false, false_and, or_false, lt_self_iff_false, not_false_eq_true, true_and, ite_false]
    have hcu : cubicRecurrenceSeq (3 : ZMod 5) 3 3 ≠ 0 := by
      rw [cubicRecurrenceSeq_three]
      intro h0
      have hz : (((3 : ℤ) : ZMod 5)) = 0 := by push_cast; exact h0
      exact (by decide : ¬ (5 : ℤ) ∣ 3) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hz)
    simp only [false_or, ite_eq_right hcu]
  have hθ0 : hcSum lam ≠ 0 := by rw [hsum]; norm_num
  have hfin_t : Finite {x : ℚ_[5] | x ^ 3 + (-1 / 3 : ℚ_[5]) * x = hcSum lam + 2 / 27} :=
    (finite_depressedCubic_set (a := (-1 / 3 : ℚ_[5]))
      (fun h0 ↦ by rw [h0, norm_zero] at hnorm_b; norm_num at hnorm_b)).to_subtype
  have hset_eq : {t : ℚ_[5] | t ^ 3 - t / 3 = hcSum lam + 2 / 27} =
      {x : ℚ_[5] | x ^ 3 + (-1 / 3 : ℚ_[5]) * x = hcSum lam + 2 / 27} := by
    ext t; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linear_combination h
  have hfin : Finite (fixedPointSet lam) := by
    have : Finite {t : ℚ_[5] | t ^ 3 - t / 3 = hcSum lam + 2 / 27} := by rwa [hset_eq]
    exact Finite.of_equiv _ (fixedPointEquivDepressedCubic hθ0).symm
  have hempty : fixedPointSet lam = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty]
    rintro ⟨x, hx⟩
    have hpos := Nat.card_pos_iff.mpr ⟨⟨⟨x, hx⟩⟩, hfin⟩
    omega
  refine ⟨hnorm_b, ?_, ?_, hempty⟩
  · rw [cubicRecurrenceSeq_three, ha₀_val, hb₀_val]
    intro h
    have hz : (((-4 * (3 : ℤ) ^ 3 - 27 * 3 ^ 3) * 3 ^ 2 - 9 * 3 ^ 2 : ℤ) : ZMod 5) = 0 := by
      push_cast; linear_combination h
    exact (by decide : ¬ (5 : ℤ) ∣ ((-4 * 3 ^ 3 - 27 * 3 ^ 3) * 3 ^ 2 - 9 * 3 ^ 2))
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hz)
  · rw [cubicUnitDiscMod_def, cubicRecurrenceSeq_three, ha₀_val, hb₀_val]
    exact h9eq_val

/-- Concrete witness at $p = 5$ for $\lambda = 0 \in C_0(\mathbb{N}, \mathbb{Q}_5)$:
$\theta = 0$ has $|\theta + 2/27|_5 = 1$ and $D = 0$, while `fixedPointSet lam` has cardinality $1$
(not $3$) because $t = -1/3$ corresponds to the excluded pole $z = -1$. -/
theorem natCard_fixedPointSet_five_zero_witness :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let lam : C₀(ℕ, ℚ_[5]) := 0
    ‖hcSum lam + 2 / 27‖ = 1 ∧
      cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27) = 0 ∧
      Nat.card (fixedPointSet lam) = 1 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  set lam : C₀(ℕ, ℚ_[5]) := 0
  have hsum : hcSum lam = 0 := hcSum_zero
  have hb_eq : hcSum lam + 2 / 27 = ((2 : ℤ) : ℚ_[5]) / ((27 : ℤ) : ℚ_[5]) := by
    rw [hsum]; norm_num
  obtain ⟨-, hnorm_b, -⟩ := padic_five_unit_rat_props (n := 2) (d := 27) (by decide) (by decide)
  rw [← hb_eq] at hnorm_b
  have hD0 : cubicUnitDisc (-1 / 3 : ℚ_[5]) (hcSum lam + 2 / 27) = 0 := by
    have ha_val : (-1 / 3 : ℚ_[5]).valuation = 0 := (neg_one_div_three_props (le_refl 5)).2.2.1
    have hb_val : (hcSum lam + 2 / 27).valuation = 0 := by
      have hb0 : hcSum lam + 2 / 27 ≠ 0 := by rw [hsum]; norm_num
      rw [Padic.norm_eq_zpow_neg_valuation hb0, ← _root_.zpow_zero ((5 : ℕ) : ℝ),
        zpow_right_inj₀ (by norm_num) (by norm_num)] at hnorm_b
      omega
    rw [cubicUnitDisc_def, ha_val, hb_val, neg_zero, _root_.zpow_zero, mul_one, mul_one, hsum]
    field_simp; ring
  exact ⟨hnorm_b, hD0, natCard_fixedPointSet_of_hcSum_eq_zero hsum⟩

/-- Concrete witness at $p = 5$ for $\lambda = (-4/27) e_0 \in C_0(\mathbb{N}, \mathbb{Q}_5)$:
$\theta = -4/27$ has $|\theta + 2/27|_5 = 1$ and $D = 0$, and `fixedPointSet lam` has cardinality
$2$ (not $3$), corresponding to one double root and one simple root of $t^3 - t/3 = -2/27$. -/
theorem natCard_fixedPointSet_five_neg_four_div_twentySeven_witness :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let lam : C₀(ℕ, ℚ_[5]) := ZeroAtInftyContinuousMap.single 0 (-4 / 27)
    ‖hcSum lam + 2 / 27‖ = 1 ∧
      cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27) = 0 ∧
      Nat.card (fixedPointSet lam) = 2 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  set lam : C₀(ℕ, ℚ_[5]) := ZeroAtInftyContinuousMap.single 0 (-4 / 27)
  have hsum : hcSum lam = -4 / 27 := hcSum_single 0 (-4 / 27)
  have hθ0 : hcSum lam ≠ 0 := by rw [hsum]; norm_num
  have hb_eq : hcSum lam + 2 / 27 = ((-2 : ℤ) : ℚ_[5]) / ((27 : ℤ) : ℚ_[5]) := by
    rw [hsum]; norm_num
  obtain ⟨-, hnorm_b, -⟩ := padic_five_unit_rat_props (n := -2) (d := 27) (by decide) (by decide)
  rw [← hb_eq] at hnorm_b
  have hD0 : cubicUnitDisc (-1 / 3 : ℚ_[5]) (hcSum lam + 2 / 27) = 0 := by
    have ha_val : (-1 / 3 : ℚ_[5]).valuation = 0 := (neg_one_div_three_props (le_refl 5)).2.2.1
    have hb_val : (hcSum lam + 2 / 27).valuation = 0 := by
      have hb0 : hcSum lam + 2 / 27 ≠ 0 := by rw [hsum]; norm_num
      rw [Padic.norm_eq_zpow_neg_valuation hb0, ← _root_.zpow_zero ((5 : ℕ) : ℝ),
        zpow_right_inj₀ (by norm_num) (by norm_num)] at hnorm_b
      omega
    rw [cubicUnitDisc_def, ha_val, hb_val, neg_zero, _root_.zpow_zero, mul_one, mul_one, hsum]
    field_simp; ring
  refine ⟨hnorm_b, hD0, ?_⟩
  rw [natCard_fixedPointSet_of_five_le (le_refl 5) lam,
    ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnorm_b, hD0, norm_zero]; norm_num)),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨hθ0, hnorm_b, hD0⟩)]

end HardCoreOdd

end Papers.arxiv_2207_04379
