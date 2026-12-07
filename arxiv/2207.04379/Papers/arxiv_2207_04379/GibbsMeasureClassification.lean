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

public import Papers.arxiv_2207_04379.DyadicTwoPeriodic
public import Papers.arxiv_2207_04379.GibbsMeasures
public import Papers.arxiv_2207_04379.OddFixedPoints
public import Papers.arxiv_2207_04379.OddTwoPeriodic
public import Papers.arxiv_2207_04379.TriadicFixedPoints

/-!
# Classification of Translation-Invariant and $2$-Periodic Generalized $p$-adic Gibbs Measures

This module formalizes §4.2 and §4.3 (Theorems 10–13 and Remarks 3–4) of `arXiv:2207.04379v1` on
a Cayley tree $\Gamma^2 = (V, L)$ of order $2$ (`IsCayleyTree G 2`), connecting compatible
boundary fields directly to the fixed-point and $2$-periodic-point classifications of `hcOperator`:

1. **Translation-invariant GpGMs for $p \ge 5$** (Theorem 10, lines 609–627; Remark
   3, lines 628–630):
   `natCard_translationInvariantGpGM_of_five_le` (for infinite-volume `PadicCylinderMeasure`s
   under $\theta \neq -1/8$), `natCard_translationInvariantCompatible_of_five_le`, all regime
   corollaries (`3`, `2`, `1`), concrete `SimpleGraph.involutionCayleyTree (Fin 3)` witnesses at
   $p = 5$ (`79/27`, `0`, `-4/27`), and the $Z_1 = 0$ singularity witness at $p = 5, \theta = -1/8$
   (`involutionCayleyTree_two_five_neg_one_div_eight_z1_zero_witness`).
2. **Translation-invariant GpGMs for $p = 3$** (Theorem 11, lines 631–642):
   `natCard_translationInvariantGpGM_three`, the unconditional outer-shell uniqueness theorems
   `natCard_translationInvariantGpGM_three_of_norm_sq_lt_twentySeven` and
   `natCard_translationInvariantGpGM_three_of_twentySeven_lt_norm`,
   `natCard_translationInvariantCompatible_three`, compatible subregimes, and all four shell-$27$
   `SimpleGraph.involutionCayleyTree (Fin 3)` witnesses realizing `0`, `1`, `2`, and `3`
   translation-invariant GpGMs.
3. **Two-periodic ($G_2^{(2)}$-periodic) GpGMs for $p \ge 3$** (Theorem 12,
   lines 647–660):
   `natCard_twoPeriodicGpGM_of_three_le`, `natCard_twoPeriodicGpGM_of_three_le_eq_zero_or_two`,
   the $Z_1 = 0$ singularity witness at $p = 7, \theta = 1$
   (`involutionCayleyTree_two_seven_one_z1_zero_witness`),
   `natCard_twoPeriodicCompatible_of_three_le`,
   `natCard_twoPeriodicCompatible_of_three_le_eq_zero_or_two`, all seven regime corollaries, and
   concrete `SimpleGraph.involutionCayleyTree (Fin 3)` witnesses at $p = 5$ (`3`, `2`) and
   $p = 3$ (`13`).
4. **Two-periodic ($G_2^{(2)}$-periodic) GpGMs for $p = 2$** (Theorem 13, eq. (4.7),
   lines 662–681; Remark 4, lines 682–684):
   unconditional `natCard_twoPeriodicGpGM_two` and `natCard_twoPeriodicGpGM_two_eq_zero_or_two`,
   `natCard_twoPeriodicCompatible_two`, `natCard_twoPeriodicCompatible_two_eq_zero_or_two`, all
   shell/digit regime corollaries, and all nine concrete `SimpleGraph.involutionCayleyTree (Fin 3)`
   witnesses/counterexamples at $\theta \in \{5, 2, 52, 84, 68, 80, 48, 64, 448\}$.

## Main declarations

- `Papers.arxiv_2207_04379.natCard_translationInvariantGpGM_of_five_le`,
  `Papers.arxiv_2207_04379.natCard_translationInvariantCompatible_of_five_le`.
- `Papers.arxiv_2207_04379.natCard_translationInvariantGpGM_three`,
  `Papers.arxiv_2207_04379.natCard_translationInvariantGpGM_three_of_norm_sq_lt_twentySeven`,
  `Papers.arxiv_2207_04379.natCard_translationInvariantGpGM_three_of_twentySeven_lt_norm`,
  `Papers.arxiv_2207_04379.natCard_translationInvariantCompatible_three`.
- `Papers.arxiv_2207_04379.natCard_twoPeriodicGpGM_of_three_le`,
  `Papers.arxiv_2207_04379.natCard_twoPeriodicGpGM_of_three_le_eq_zero_or_two`,
  `Papers.arxiv_2207_04379.natCard_twoPeriodicCompatible_of_three_le`.
- `Papers.arxiv_2207_04379.natCard_twoPeriodicGpGM_two`,
  `Papers.arxiv_2207_04379.natCard_twoPeriodicGpGM_two_eq_zero_or_two`,
  `Papers.arxiv_2207_04379.natCard_twoPeriodicCompatible_two`.
- `Papers.arxiv_2207_04379.involutionCayleyTree_two_five_neg_one_div_eight_z1_zero_witness`,
  `Papers.arxiv_2207_04379.involutionCayleyTree_two_seven_one_z1_zero_witness`.

## Source correspondence

- `main.tex` (`arXiv:2207.04379v1`):
  - §4.2, Theorem 10 (eq. (4.5), lines 609–627) and Remark 3 (lines 628–630):
    `natCard_translationInvariantGpGM_of_five_le`,
    `natCard_translationInvariantCompatible_of_five_le`, regime corollaries, and $p = 5$ witnesses
    on `SimpleGraph.involutionCayleyTree (Fin 3)`.
  - §4.2, Theorem 11 (lines 631–642):
    `natCard_translationInvariantGpGM_three`,
    `natCard_translationInvariantGpGM_three_of_norm_sq_lt_twentySeven`,
    `natCard_translationInvariantGpGM_three_of_twentySeven_lt_norm`,
    `natCard_translationInvariantCompatible_three`, compatible uniqueness corollaries, and
    shell-$27$ witnesses on `SimpleGraph.involutionCayleyTree (Fin 3)`.
  - §4.3, Theorem 12 (eq. (4.6), lines 647–660):
    `natCard_twoPeriodicGpGM_of_three_le`, `natCard_twoPeriodicGpGM_of_three_le_eq_zero_or_two`,
    `natCard_twoPeriodicCompatible_of_three_le`, regime corollaries, and $p = 5, 3, 7$ witnesses on
    `SimpleGraph.involutionCayleyTree (Fin 3)`.
  - §4.3, Theorem 13 (eq. (4.7), lines 662–681) and Remark 4 (lines 682–684):
    `natCard_twoPeriodicGpGM_two`, `natCard_twoPeriodicGpGM_two_eq_zero_or_two`,
    `natCard_twoPeriodicCompatible_two`, `natCard_twoPeriodicCompatible_two_eq_zero_or_two`,
    dyadic shell corollaries, and nine $p = 2$ witnesses on
    `SimpleGraph.involutionCayleyTree (Fin 3)`.

## Source formalization notes

- In §4.2 line 605, $D_0$ is printed as $-4 a_0^3 - 27 b_0^3$ instead of
  $\bar{D}_0 = -4 a_0^3 - 27 b_0^2 \pmod p$ (witnessed on `SimpleGraph.involutionCayleyTree (Fin 3)`
  at $p = 5$, $\lambda = (79/27) e_0$).
- In Theorem 10 (eq. (4.5), line 615), $|b|_p = 1, D = 0$ yields `2` translation-invariant
  GpGMs when $\theta \neq 0$ (witnessed at $p = 5$, $\lambda = (-4/27) e_0$) and `1` when
  $\theta = 0$ (witnessed at $p = 5$, $\lambda = 0$), rather than `3`.
- In Theorem 11 (lines 631–642), the shell $|\theta + 2/27|_3 = 27$ yields `0`,
  `1`, `2`, or `3` translation-invariant GpGMs (witnessed on
  `SimpleGraph.involutionCayleyTree (Fin 3)` at $\theta \in \{23/27, 50/27, -4/27, 239/27\}$), so
  uniqueness does not hold unconditionally.
- In Theorem 12 (eq. (4.6), lines 656–657), the last two $|\theta|_p = 1$ branches omit the
  condition $|\theta - 4|_p < 1$ (witnessed at $p = 5$, $\theta \in \{3, 2\}$).
- In Theorem 13 (eq. (4.7), lines 667–678), five dyadic shells differ from the printed
  table because of binary carry terms (witnessed at $\theta \in \{5, 2, 52, 84, 68, 80, 48, 64,
  448\}$).
- For normalized finite-volume Hard-Core Gibbs distributions ($\lambda_0 \nu(0) = 1$, $z_{0,x}=1$),
  $Z_1$ vanishes at $\theta = -1/8$ on the fixed point $z = -1/2$ (leaving `0` TIGpGMs at $p = 5$,
  $\theta = -1/8$ despite `1` fixed point:
  `involutionCayleyTree_two_five_neg_one_div_eight_z1_zero_witness`), and at $\theta = 1$ for
  every $2$-periodic boundary field (leaving `0` $2$-periodic GpGMs at $p = 7$, $\theta = 1$
  despite `2` $2$-periodic points: `involutionCayleyTree_two_seven_one_z1_zero_witness`).
-/

public section

namespace Papers.arxiv_2207_04379

open scoped ZeroAtInfty

/-! ### Translation-invariant GpGMs on the Cayley tree of order $2$ ($p \ge 5$) -/

section TranslationInvariantOdd

/-- Exact cardinality of translation-invariant compatible boundary fields for the countable-spin
Hard-Core model on a Cayley tree of order $2$ at any prime $p \ge 5$. -/
theorem natCard_translationInvariantCompatible_of_five_le {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (lam : C₀(ℕ, ℚ_[p])) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
        IsTranslationInvariantField z ∧ IsCompatibleBoundaryField G x₀ lam z} =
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
  rw [natCard_translationInvariantCompatible_eq_fixedPointSet hG x₀ lam]
  exact natCard_fixedPointSet_of_five_le hp5 lam

/-- For $p \ge 5$, when $|b|_p > 1$, $3 \mid v_p(b)$, $p \equiv 1 \pmod 3$, and
$b_0^{(p-1)/3} \equiv 1 \pmod p$ for $b = \sum_n \lambda_n + 2/27$, there are exactly $3$
translation-invariant compatible boundary fields on a Cayley tree of order $2$. -/
theorem natCard_translationInvariantCompatible_of_five_le_gt_one_eq_three {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p) {lam : C₀(ℕ, ℚ_[p])}
    (h1 : 1 < ‖hcSum lam + 2 / 27‖) (h2 : (3 : ℤ) ∣ (hcSum lam + 2 / 27).valuation)
    (h3 : p % 3 = 1) (h4 : (canonicalDigit (hcSum lam + 2 / 27) 0 : ZMod p) ^ ((p - 1) / 3) = 1) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
        IsTranslationInvariantField z ∧ IsCompatibleBoundaryField G x₀ lam z} = 3 := by
  rw [natCard_translationInvariantCompatible_of_five_le hG x₀ hp5 lam]
  exact ite_eq_left_of_eq_true _ _ (eq_true (Or.inl ⟨h1, h2, h3, h4⟩))

/-- For $p \ge 5$, when $\sum_n \lambda_n \neq 0$, $|b|_p = 1$, and $D = 0$, there are exactly
$2$ translation-invariant compatible boundary fields on a Cayley tree of order $2$. -/
theorem natCard_translationInvariantCompatible_of_five_le_disc_eq_zero_eq_two {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p) {lam : C₀(ℕ, ℚ_[p])} (hθ : hcSum lam ≠ 0)
    (hnorm : ‖hcSum lam + 2 / 27‖ = 1)
    (hD : cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27) = 0) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
        IsTranslationInvariantField z ∧ IsCompatibleBoundaryField G x₀ lam z} = 2 := by
  rw [natCard_translationInvariantCompatible_of_five_le hG x₀ hp5 lam,
    ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnorm, hD, norm_zero]; norm_num)),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨hθ, hnorm, hD⟩)]

/-- For $p \ge 5$, when $|b|_p = 1$, $0 < |D|_p < 1$, $v_p(D)$ is even, and
$\left(\frac{d_0}{p}\right) = 1$, there are exactly $3$ translation-invariant compatible boundary
fields on a Cayley tree of order $2$. -/
theorem natCard_translationInvariantCompatible_of_five_le_disc_lt_one_eq_three {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p) {lam : C₀(ℕ, ℚ_[p])}
    (hnorm : ‖hcSum lam + 2 / 27‖ = 1)
    (hpos : 0 < ‖cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)‖)
    (hlt : ‖cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)‖ < 1)
    (hev : Even (cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)).valuation)
    (hleg : legendreSym p
      (canonicalDigit (cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)) 0 : ℤ) = 1) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
        IsTranslationInvariantField z ∧ IsCompatibleBoundaryField G x₀ lam z} = 3 := by
  rw [natCard_translationInvariantCompatible_of_five_le hG x₀ hp5 lam]
  exact ite_eq_left_of_eq_true _ _ (eq_true (Or.inr (Or.inl ⟨hnorm, hpos, hlt, hev, hleg⟩)))

/-- For $p \ge 5$, when $|b|_p = 1$, $|D|_p = 1$, and $u_{p-2} = 0$ modulo $p$, there are
exactly $3$ translation-invariant compatible boundary fields on a Cayley tree of order $2$. -/
theorem natCard_translationInvariantCompatible_of_five_le_disc_eq_one_eq_three {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p) {lam : C₀(ℕ, ℚ_[p])}
    (hnorm : ‖hcSum lam + 2 / 27‖ = 1)
    (hD : ‖cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)‖ = 1)
    (hu : cubicRecurrenceSeq (canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ZMod p)
      (canonicalDigit (hcSum lam + 2 / 27) 0 : ZMod p) (p - 2) = 0) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
        IsTranslationInvariantField z ∧ IsCompatibleBoundaryField G x₀ lam z} = 3 := by
  rw [natCard_translationInvariantCompatible_of_five_le hG x₀ hp5 lam]
  exact ite_eq_left_of_eq_true _ _ (eq_true (Or.inr (Or.inr (Or.inl ⟨hnorm, hD, hu⟩))))

/-- For $p \ge 5$, when $|b|_p < 1$ and $\left(\frac{-a_0}{p}\right) = 1$, there are exactly $3$
translation-invariant compatible boundary fields on a Cayley tree of order $2$. -/
theorem natCard_translationInvariantCompatible_of_five_le_lt_one_eq_three {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p) {lam : C₀(ℕ, ℚ_[p])}
    (hlt : ‖hcSum lam + 2 / 27‖ < 1)
    (hleg : legendreSym p (-(canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ℤ)) = 1) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
        IsTranslationInvariantField z ∧ IsCompatibleBoundaryField G x₀ lam z} = 3 := by
  rw [natCard_translationInvariantCompatible_of_five_le hG x₀ hp5 lam]
  exact ite_eq_left_of_eq_true _ _ (eq_true (Or.inr (Or.inr (Or.inr ⟨hlt, hleg⟩))))

private lemma natCard_translationInvariantCompatible_of_five_le_eq_one_aux {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p) (lam : C₀(ℕ, ℚ_[p]))
    (h1 : hcSum lam = 0 ∨
      (1 < ‖hcSum lam + 2 / 27‖ ∧ (3 : ℤ) ∣ (hcSum lam + 2 / 27).valuation ∧ p % 3 = 2) ∨
      (‖hcSum lam + 2 / 27‖ = 1 ∧ 0 < ‖cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)‖ ∧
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
    (hn3 : ¬ ((1 < ‖hcSum lam + 2 / 27‖ ∧ (3 : ℤ) ∣ (hcSum lam + 2 / 27).valuation ∧ p % 3 = 1 ∧
        (canonicalDigit (hcSum lam + 2 / 27) 0 : ZMod p) ^ ((p - 1) / 3) = 1) ∨
      (‖hcSum lam + 2 / 27‖ = 1 ∧ 0 < ‖cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)‖ ∧
        ‖cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)‖ < 1 ∧
        Even (cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)).valuation ∧
        legendreSym p
          (canonicalDigit (cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)) 0 : ℤ) = 1) ∨
      (‖hcSum lam + 2 / 27‖ = 1 ∧ ‖cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)‖ = 1 ∧
        cubicRecurrenceSeq (canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ZMod p)
          (canonicalDigit (hcSum lam + 2 / 27) 0 : ZMod p) (p - 2) = 0) ∨
      (‖hcSum lam + 2 / 27‖ < 1 ∧
        legendreSym p (-(canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ℤ)) = 1)))
    (hn2 : ¬ (hcSum lam ≠ 0 ∧ ‖hcSum lam + 2 / 27‖ = 1 ∧
      cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27) = 0)) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
        IsTranslationInvariantField z ∧ IsCompatibleBoundaryField G x₀ lam z} = 1 := by
  rw [natCard_translationInvariantCompatible_of_five_le hG x₀ hp5 lam,
    ite_eq_right_of_eq_false _ _ (eq_false hn3),
    ite_eq_right_of_eq_false _ _ (eq_false hn2),
    ite_eq_left_of_eq_true _ _ (eq_true h1)]

/-- For $p \ge 5$, when $|b|_p > 1$, $3 \mid v_p(b)$, and $p \equiv 2 \pmod 3$, there is a unique
translation-invariant compatible boundary field on a Cayley tree of order $2$. -/
theorem natCard_translationInvariantCompatible_of_five_le_gt_one_eq_one {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p) {lam : C₀(ℕ, ℚ_[p])}
    (h1 : 1 < ‖hcSum lam + 2 / 27‖) (h2 : (3 : ℤ) ∣ (hcSum lam + 2 / 27).valuation)
    (h3 : p % 3 = 2) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
        IsTranslationInvariantField z ∧ IsCompatibleBoundaryField G x₀ lam z} = 1 := by
  refine natCard_translationInvariantCompatible_of_five_le_eq_one_aux hG x₀ hp5 lam
    (Or.inr (Or.inl ⟨h1, h2, h3⟩)) ?_ (fun h ↦ by linarith [h.2.1])
  rintro (⟨-, -, hp1, -⟩ | ⟨heq, -⟩ | ⟨heq, -⟩ | ⟨hlt, -⟩) <;> first | omega | linarith

/-- For $p \ge 5$, when $|b|_p = 1$, $0 < |D|_p < 1$, and either $v_p(D)$ is odd or
$\left(\frac{d_0}{p}\right) \neq 1$, there is a unique translation-invariant compatible boundary
field on a Cayley tree of order $2$. -/
theorem natCard_translationInvariantCompatible_of_five_le_disc_lt_one_eq_one {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p) {lam : C₀(ℕ, ℚ_[p])}
    (hnorm : ‖hcSum lam + 2 / 27‖ = 1)
    (hpos : 0 < ‖cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)‖)
    (hlt : ‖cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)‖ < 1)
    (hbad : ¬ Even (cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)).valuation ∨
      legendreSym p
        (canonicalDigit (cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)) 0 : ℤ) ≠ 1) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
        IsTranslationInvariantField z ∧ IsCompatibleBoundaryField G x₀ lam z} = 1 := by
  refine natCard_translationInvariantCompatible_of_five_le_eq_one_aux hG x₀ hp5 lam
    (Or.inr (Or.inr (Or.inl ⟨hnorm, hpos, hlt, hbad⟩))) ?_ (by
      rintro ⟨-, -, hD0⟩; rw [hD0, norm_zero] at hpos; exact lt_irrefl 0 hpos)
  rintro (⟨hgt, -⟩ | ⟨-, -, -, hev, hleg⟩ | ⟨-, hD1, -⟩ | ⟨hltb, -⟩)
  · linarith
  · exact hbad.elim (fun h ↦ h hev) (fun h ↦ h hleg)
  · linarith
  · linarith

/-- For $p \ge 5$, when $|b|_p = 1$, $\bar{D}_0 u_{p-2}^2 \not\equiv 0 \pmod p$, and
$\bar{D}_0 u_{p-2}^2 \not\equiv 9 a_0^2 \pmod p$, there is a unique translation-invariant
compatible boundary field on a Cayley tree of order $2$. -/
theorem natCard_translationInvariantCompatible_of_five_le_mod_eq_one {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p) {lam : C₀(ℕ, ℚ_[p])}
    (hnorm : ‖hcSum lam + 2 / 27‖ = 1)
    (hne0 : cubicUnitDiscMod (-1 / 3) (hcSum lam + 2 / 27) *
      (cubicRecurrenceSeq (canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ZMod p)
        (canonicalDigit (hcSum lam + 2 / 27) 0 : ZMod p) (p - 2)) ^ 2 ≠ 0)
    (hne9 : cubicUnitDiscMod (-1 / 3) (hcSum lam + 2 / 27) *
      (cubicRecurrenceSeq (canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ZMod p)
        (canonicalDigit (hcSum lam + 2 / 27) 0 : ZMod p) (p - 2)) ^ 2 ≠
      9 * (canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ZMod p) ^ 2) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
        IsTranslationInvariantField z ∧ IsCompatibleBoundaryField G x₀ lam z} = 1 := by
  have h3q := (prime_five_le_props hp5).2.2.2.2.2.1
  have ha : (-1 / 3 : ℚ_[p]) ≠ 0 := div_ne_zero (by norm_num) h3q
  have hb : hcSum lam + 2 / 27 ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hD0_ne : cubicUnitDiscMod (-1 / 3) (hcSum lam + 2 / 27) ≠ 0 := left_ne_zero_of_mul hne0
  have hu_ne : cubicRecurrenceSeq (canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ZMod p)
      (canonicalDigit (hcSum lam + 2 / 27) 0 : ZMod p) (p - 2) ≠ 0 := fun hu0 ↦ by
    apply hne0
    rw [hu0, zero_pow two_ne_zero, mul_zero]
  have hD_eq1 : ‖cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27)‖ = 1 :=
    (norm_cubicUnitDisc_eq_one_iff ha hb).mpr hD0_ne
  refine natCard_translationInvariantCompatible_of_five_le_eq_one_aux hG x₀ hp5 lam
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨hnorm, hne0, hne9⟩)))) ?_ (by
      rintro ⟨-, -, hD0⟩; rw [hD0, norm_zero] at hD_eq1; norm_num at hD_eq1)
  rintro (⟨hgt, -⟩ | ⟨-, -, hDlt, -⟩ | ⟨-, -, hu0⟩ | ⟨hltb, -⟩)
  · linarith
  · linarith
  · exact hu_ne hu0
  · linarith

/-- For $p \ge 5$, when $|b|_p < 1$ and $\left(\frac{-a_0}{p}\right) \neq 1$, there is a unique
translation-invariant compatible boundary field on a Cayley tree of order $2$. -/
theorem natCard_translationInvariantCompatible_of_five_le_lt_one_eq_one {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p) {lam : C₀(ℕ, ℚ_[p])}
    (hlt : ‖hcSum lam + 2 / 27‖ < 1)
    (hleg : legendreSym p (-(canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ℤ)) ≠ 1) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
        IsTranslationInvariantField z ∧ IsCompatibleBoundaryField G x₀ lam z} = 1 := by
  refine natCard_translationInvariantCompatible_of_five_le_eq_one_aux hG x₀ hp5 lam
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨hlt, hleg⟩)))) ?_ (fun h ↦ by linarith [h.2.1])
  rintro (⟨hgt, -⟩ | ⟨heq, -⟩ | ⟨heq, -⟩ | ⟨-, hl⟩)
  · linarith
  · linarith
  · linarith
  · exact hleg hl

/-- Concrete $p = 5$ counterexample on `SimpleGraph.involutionCayleyTree (Fin 3)` at
$\lambda = (79/27) e_0$: $b = \theta + 2/27 = 3$ satisfies $|b|_5 = 1$,
$(-4 a_0^3 - 27 b_0^3) u_3^2 \neq 9 a_0^2 \pmod 5$ whereas $\bar{D}_0 u_3^2 = 9 a_0^2 \pmod 5$,
and there is no translation-invariant compatible boundary field. -/
theorem involutionCayleyTree_two_five_seventyNine_div_twentySeven_counterexample :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let lam : C₀(ℕ, ℚ_[5]) := ZeroAtInftyContinuousMap.single 0 (79 / 27)
    let a₀ : ZMod 5 := (canonicalDigit (-1 / 3 : ℚ_[5]) 0 : ZMod 5)
    let b₀ : ZMod 5 := (canonicalDigit (hcSum lam + 2 / 27) 0 : ZMod 5)
    ‖hcSum lam + 2 / 27‖ = 1 ∧
      (-4 * a₀ ^ 3 - 27 * b₀ ^ 3) * (cubicRecurrenceSeq a₀ b₀ 3) ^ 2 ≠ 9 * a₀ ^ 2 ∧
      cubicUnitDiscMod (-1 / 3) (hcSum lam + 2 / 27) * (cubicRecurrenceSeq a₀ b₀ 3) ^ 2 =
        9 * a₀ ^ 2 ∧
      IsEmpty {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[5]) //
        IsTranslationInvariantField z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} := by
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨h1, h2, h3, hemp⟩ := depressedCubic_five_seventyNine_div_twentySeven_counterexample
  refine ⟨h1, h2, h3, ⟨fun z ↦ ?_⟩⟩
  have hmem := (translationInvariantCompatibleEquivFixedPoint
    (isCayleyTree_involutionCayleyTree (by omega)) 1 _ z).2
  exact hemp.subset hmem

/-- Concrete $p = 5$ witness on `SimpleGraph.involutionCayleyTree (Fin 3)` at $\lambda = 0$: even
though $|\theta + 2/27|_5 = 1$ and $D = 0$, the degenerate root $t = -1/3$ corresponds to the
excluded pole $z = -1$, so there is a unique translation-invariant compatible boundary field
(`Nat.card = 1`). -/
theorem involutionCayleyTree_two_five_zero_witness :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let lam : C₀(ℕ, ℚ_[5]) := 0
    ‖hcSum lam + 2 / 27‖ = 1 ∧
      cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27) = 0 ∧
      Nat.card {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[5]) //
        IsTranslationInvariantField z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} = 1 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨h1, h2, hcard⟩ := natCard_fixedPointSet_five_zero_witness
  refine ⟨h1, h2, ?_⟩
  rwa [natCard_translationInvariantCompatible_eq_fixedPointSet
    (isCayleyTree_involutionCayleyTree (by omega)) 1]

/-- Concrete $p = 5$ witness on `SimpleGraph.involutionCayleyTree (Fin 3)` at
$\lambda = (-4/27) e_0$: here $\theta \neq 0$, $|b|_5 = 1$, and $D = 0$, yielding $2$ (not $3$)
translation-invariant compatible boundary fields. -/
theorem involutionCayleyTree_two_five_neg_four_div_twentySeven_counterexample :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let lam : C₀(ℕ, ℚ_[5]) := ZeroAtInftyContinuousMap.single 0 (-4 / 27)
    ‖hcSum lam + 2 / 27‖ = 1 ∧
      cubicUnitDisc (-1 / 3) (hcSum lam + 2 / 27) = 0 ∧
      Nat.card {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[5]) //
        IsTranslationInvariantField z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} = 2 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨h1, h2, hcard⟩ := natCard_fixedPointSet_five_neg_four_div_twentySeven_witness
  refine ⟨h1, h2, ?_⟩
  rwa [natCard_translationInvariantCompatible_eq_fixedPointSet
    (isCayleyTree_involutionCayleyTree (by omega)) 1]

end TranslationInvariantOdd

/-! ### Translation-invariant GpGMs on the Cayley tree of order $2$ ($p = 3$) -/

section TranslationInvariantTriadic

/-- Unconditional exact cardinality of translation-invariant compatible boundary fields for the
countable-spin $3$-adic Hard-Core model on a Cayley tree of order $2$. -/
theorem natCard_translationInvariantCompatible_three {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) (lam : C₀(ℕ, ℚ_[3])) :
    Nat.card {z : V → C₀(ℕ, ℚ_[3]) //
        IsTranslationInvariantField z ∧ IsCompatibleBoundaryField G x₀ lam z} =
      let θ := hcSum lam
      let b := θ + 2 / 27
      @ite ℕ (θ = 0) (Classical.propDecidable _) 1
        (@ite ℕ (‖b‖ ^ 2 < 27) (Classical.propDecidable _) 1
          (@ite ℕ (‖b‖ = 27) (Classical.propDecidable _)
            (@ite ℕ (unitPart b ∈ triadicUnitCylinder [1, 2, 2]) (Classical.propDecidable _)
              (triadicCubicIntegralCard (b + 2 / 27))
              (@ite ℕ (unitPart b ∈ triadicUnitCylinder [2, 0, 0]) (Classical.propDecidable _)
                (triadicCubicIntegralCard (-(b - 2 / 27))) 0))
            (@ite ℕ (3 ∣ b.valuation ∧
                unitPart b ∈ triadicUnitCylinder [1, 0] ∪ triadicUnitCylinder [2, 2])
              (Classical.propDecidable _) 1 0))) := by
  rw [natCard_translationInvariantCompatible_eq_fixedPointSet hG x₀ lam]
  exact natCard_fixedPointSet_three lam

/-- When $|\sum_n \lambda_n + 2/27|_3^2 < 27$, there is a unique translation-invariant compatible
boundary field for the countable-spin $3$-adic Hard-Core model on a Cayley tree of order $2$. -/
theorem natCard_translationInvariantCompatible_three_of_norm_sq_lt_twentySeven {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {lam : C₀(ℕ, ℚ_[3])}
    (h : ‖hcSum lam + 2 / 27‖ ^ 2 < 27) :
    Nat.card {z : V → C₀(ℕ, ℚ_[3]) //
        IsTranslationInvariantField z ∧ IsCompatibleBoundaryField G x₀ lam z} = 1 := by
  rw [natCard_translationInvariantCompatible_eq_fixedPointSet hG x₀ lam]
  exact natCard_fixedPointSet_three_of_norm_sq_lt_twentySeven h

/-- When $|\sum_n \lambda_n + 2/27|_3 > 27$, $3 \mid v_3(\sum_n \lambda_n + 2/27)$, and
$b^* \in \mathbb{Z}_3^*[1, 0] \cup \mathbb{Z}_3^*[2, 2]$, there is a unique
translation-invariant compatible boundary field for the countable-spin $3$-adic Hard-Core model on
a Cayley tree of order $2$. -/
theorem natCard_translationInvariantCompatible_three_of_twentySeven_lt_norm {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {lam : C₀(ℕ, ℚ_[3])}
    (h27 : 27 < ‖hcSum lam + 2 / 27‖)
    (hdiv : 3 ∣ (hcSum lam + 2 / 27).valuation)
    (hu : unitPart (hcSum lam + 2 / 27) ∈
      triadicUnitCylinder [1, 0] ∪ triadicUnitCylinder [2, 2]) :
    Nat.card {z : V → C₀(ℕ, ℚ_[3]) //
        IsTranslationInvariantField z ∧ IsCompatibleBoundaryField G x₀ lam z} = 1 := by
  rw [natCard_translationInvariantCompatible_eq_fixedPointSet hG x₀ lam]
  exact natCard_fixedPointSet_three_of_twentySeven_lt_norm h27 hdiv hu

/-- Concrete shell-$27$ witness on `SimpleGraph.involutionCayleyTree (Fin 3)` at $p = 3$,
$\lambda = (23/27) e_0$: there is no translation-invariant compatible boundary field
(`Nat.card = 0`). -/
theorem involutionCayleyTree_two_three_twentyThree_div_twentySeven_witness :
    let lam : C₀(ℕ, ℚ_[3]) := ZeroAtInftyContinuousMap.single 0 (23 / 27)
    ‖hcSum lam + 2 / 27‖ = 27 ∧
      unitPart (hcSum lam + 2 / 27) ∈ triadicUnitCylinder [1, 2, 2] ∧
      IsEmpty {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[3]) //
        IsTranslationInvariantField z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} ∧
      Nat.card {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[3]) //
        IsTranslationInvariantField z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} = 0 := by
  obtain ⟨h1, h2, hemp, hcard⟩ :=
    natCard_fixedPointSet_three_twentyThree_div_twentySeven_witness
  refine ⟨h1, h2, ⟨fun z ↦ ?_⟩, ?_⟩
  · have hmem := (translationInvariantCompatibleEquivFixedPoint
      (isCayleyTree_involutionCayleyTree (by omega)) 1 _ z).2
    exact hemp.subset hmem
  · rwa [natCard_translationInvariantCompatible_eq_fixedPointSet
      (isCayleyTree_involutionCayleyTree (by omega)) 1]

/-- Concrete shell-$27$ witness on `SimpleGraph.involutionCayleyTree (Fin 3)` at $p = 3$,
$\lambda = (50/27) e_0$: $|\theta + 2/27|_3 = 27$, and there is a unique translation-invariant
compatible boundary field (`Nat.card = 1`). -/
theorem involutionCayleyTree_two_three_fifty_div_twentySeven_counterexample :
    let lam : C₀(ℕ, ℚ_[3]) := ZeroAtInftyContinuousMap.single 0 (50 / 27)
    ‖hcSum lam + 2 / 27‖ = 27 ∧
      Nat.card {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[3]) //
        IsTranslationInvariantField z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} = 1 := by
  obtain ⟨h1, -, hcard⟩ := natCard_fixedPointSet_three_fifty_div_twentySeven_counterexample
  refine ⟨h1, ?_⟩
  rwa [natCard_translationInvariantCompatible_eq_fixedPointSet
    (isCayleyTree_involutionCayleyTree (by omega)) 1]

/-- Concrete shell-$27$ counterexample on `SimpleGraph.involutionCayleyTree (Fin 3)` at $p = 3$,
$\lambda = (-4/27) e_0$: $|\theta + 2/27|_3 = 27$, and there are $2$ distinct translation-invariant
compatible boundary fields, witnessing non-uniqueness in the $p = 3$ Hard-Core model. -/
theorem involutionCayleyTree_two_three_neg_four_div_twentySeven_counterexample :
    let lam : C₀(ℕ, ℚ_[3]) := ZeroAtInftyContinuousMap.single 0 (-4 / 27)
    ‖hcSum lam + 2 / 27‖ = 27 ∧
      Nat.card {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[3]) //
        IsTranslationInvariantField z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} = 2 := by
  obtain ⟨h1, -, -, -, hcard⟩ :=
    natCard_fixedPointSet_three_neg_four_div_twentySeven_counterexample
  refine ⟨h1, ?_⟩
  rwa [natCard_translationInvariantCompatible_eq_fixedPointSet
    (isCayleyTree_involutionCayleyTree (by omega)) 1]

/-- Concrete shell-$27$ counterexample on `SimpleGraph.involutionCayleyTree (Fin 3)` at $p = 3$,
$\lambda = (239/27) e_0$: $|\theta + 2/27|_3 = 27$, $b^* \in \mathbb{Z}_3^*[1, 2, 2]$, and there
are $3$ distinct translation-invariant compatible boundary fields. -/
theorem involutionCayleyTree_two_three_twoThirtyNine_div_twentySeven_witness :
    let lam : C₀(ℕ, ℚ_[3]) := ZeroAtInftyContinuousMap.single 0 (239 / 27)
    ‖hcSum lam + 2 / 27‖ = 27 ∧
      unitPart (hcSum lam + 2 / 27) ∈ triadicUnitCylinder [1, 2, 2] ∧
      Nat.card {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[3]) //
        IsTranslationInvariantField z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} = 3 := by
  obtain ⟨h1, h2, hcard⟩ := natCard_fixedPointSet_three_twoThirtyNine_div_twentySeven_witness
  refine ⟨h1, h2, ?_⟩
  rwa [natCard_translationInvariantCompatible_eq_fixedPointSet
    (isCayleyTree_involutionCayleyTree (by omega)) 1]

end TranslationInvariantTriadic

/-! ### Two-periodic ($G_2^{(2)}$-periodic) GpGMs on the Cayley tree of order $2$ ($p \ge 3$) -/

section TwoPeriodicOdd

/-- Exhaustive cardinality formula for strictly $2$-periodic ($G_2^{(2)}$-periodic) compatible
boundary fields of the countable-spin Hard-Core model on a Cayley tree of order $2$ for any odd
prime $p \ge 3$. -/
theorem natCard_twoPeriodicCompatible_of_three_le {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (lam : C₀(ℕ, ℚ_[p])) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} =
      @ite ℕ
        ((1 < ‖hcSum lam‖) ∨
         (‖hcSum lam‖ < 1 ∧ Even (hcSum lam).valuation ∧
           legendreSym p (-(canonicalDigit (hcSum lam) 0 : ℤ)) = 1) ∨
         (‖hcSum lam‖ = 1 ∧
           legendreSym p
             ((canonicalDigit (hcSum lam) 0 : ℤ) ^ 2 - 4 * canonicalDigit (hcSum lam) 0) = 1) ∨
         (‖hcSum lam‖ = 1 ∧ ‖hcSum lam - 4‖ < 1 ∧ Even (hcSum lam - 4).valuation ∧
           legendreSym p (canonicalDigit (hcSum lam - 4) 0 : ℤ) = 1))
        (Classical.propDecidable _) 2 0 := by
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam]
  exact natCard_twoPeriodicPointSet_of_three_le hp3 lam

/-- For any odd prime $p \ge 3$, the number of $G_2^{(2)}$-periodic compatible boundary fields on a
Cayley tree of order $2$ is always either $0$ or $2$. -/
theorem natCard_twoPeriodicCompatible_of_three_le_eq_zero_or_two {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (lam : C₀(ℕ, ℚ_[p])) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 0 ∨
      Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 2 := by
  rw [natCard_twoPeriodicCompatible_of_three_le hG x₀ hp3 lam]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- For an odd prime $p \ge 3$ and $\left|\sum_n \lambda_n\right|_p > 1$, there are exactly $2$
$G_2^{(2)}$-periodic compatible boundary fields on a Cayley tree of order $2$. -/
theorem natCard_twoPeriodicCompatible_of_three_le_of_one_lt_norm {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {lam : C₀(ℕ, ℚ_[p])} (hnorm : 1 < ‖hcSum lam‖) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 2 := by
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam]
  exact natCard_twoPeriodicPointSet_of_three_le_of_one_lt_norm hp3 hnorm

/-- For an odd prime $p \ge 3$, when $\left|\sum_n \lambda_n\right|_p < 1$,
$v_p(\sum_n \lambda_n)$ is even, and $\left(\frac{-\theta_0}{p}\right) = 1$, there are exactly
$2$ $G_2^{(2)}$-periodic compatible boundary fields on a Cayley tree of order $2$. -/
theorem natCard_twoPeriodicCompatible_of_three_le_of_norm_lt_one_eq_two {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ}
    [Fact p.Prime] (hp3 : 3 ≤ p) {lam : C₀(ℕ, ℚ_[p])} (hnorm : ‖hcSum lam‖ < 1)
    (heven : Even (hcSum lam).valuation)
    (hleg : legendreSym p (-(canonicalDigit (hcSum lam) 0 : ℤ)) = 1) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 2 := by
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam]
  exact natCard_twoPeriodicPointSet_of_three_le_of_norm_lt_one_eq_two hp3 hnorm heven hleg

/-- For an odd prime $p \ge 3$, when $\left|\sum_n \lambda_n\right|_p < 1$ and either
$v_p(\sum_n \lambda_n)$ is odd or $\left(\frac{-\theta_0}{p}\right) = -1$, there are no
$G_2^{(2)}$-periodic compatible boundary fields on a Cayley tree of order $2$. -/
theorem natCard_twoPeriodicCompatible_of_three_le_of_norm_lt_one_eq_zero {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ}
    [Fact p.Prime] (hp3 : 3 ≤ p) {lam : C₀(ℕ, ℚ_[p])} (hnorm : ‖hcSum lam‖ < 1)
    (h : ¬ Even (hcSum lam).valuation ∨
      legendreSym p (-(canonicalDigit (hcSum lam) 0 : ℤ)) = -1) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 0 := by
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam]
  exact natCard_twoPeriodicPointSet_of_three_le_of_norm_lt_one_eq_zero hp3 hnorm h

/-- For an odd prime $p \ge 3$, when $\left|\sum_n \lambda_n\right|_p = 1$ and
$\left(\frac{\theta_0^2 - 4\theta_0}{p}\right) = 1$, there are exactly $2$
$G_2^{(2)}$-periodic compatible boundary fields on a Cayley tree of order $2$. -/
theorem natCard_twoPeriodicCompatible_of_three_le_of_norm_eq_one_eq_two {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ}
    [Fact p.Prime] (hp3 : 3 ≤ p) {lam : C₀(ℕ, ℚ_[p])} (hnorm : ‖hcSum lam‖ = 1)
    (hleg : legendreSym p
      ((canonicalDigit (hcSum lam) 0 : ℤ) ^ 2 - 4 * canonicalDigit (hcSum lam) 0) = 1) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 2 := by
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam]
  exact natCard_twoPeriodicPointSet_of_three_le_of_norm_eq_one_eq_two hp3 hnorm hleg

/-- For an odd prime $p \ge 3$, when $\left|\sum_n \lambda_n\right|_p = 1$ and
$\left(\frac{\theta_0^2 - 4\theta_0}{p}\right) = -1$, there are no $G_2^{(2)}$-periodic
compatible boundary fields on a Cayley tree of order $2$. -/
theorem natCard_twoPeriodicCompatible_of_three_le_of_norm_eq_one_eq_zero {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ}
    [Fact p.Prime] (hp3 : 3 ≤ p) {lam : C₀(ℕ, ℚ_[p])} (hnorm : ‖hcSum lam‖ = 1)
    (hleg : legendreSym p
      ((canonicalDigit (hcSum lam) 0 : ℤ) ^ 2 - 4 * canonicalDigit (hcSum lam) 0) = -1) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 0 := by
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam]
  exact natCard_twoPeriodicPointSet_of_three_le_of_norm_eq_one_eq_zero hp3 hnorm hleg

/-- For an odd prime $p \ge 3$, when $\left|\sum_n \lambda_n\right|_p = 1$,
$\left|\sum_n \lambda_n - 4\right|_p < 1$, $v_p(\sum_n \lambda_n - 4)$ is even, and
$\left(\frac{(\theta - 4)_0}{p}\right) = 1$, there are exactly $2$ $G_2^{(2)}$-periodic
compatible boundary fields on a Cayley tree of order $2$. -/
theorem natCard_twoPeriodicCompatible_of_three_le_of_norm_sub_four_lt_one_eq_two {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ}
    [Fact p.Prime] (hp3 : 3 ≤ p) {lam : C₀(ℕ, ℚ_[p])} (hnorm : ‖hcSum lam‖ = 1)
    (hsub : ‖hcSum lam - 4‖ < 1) (heven : Even (hcSum lam - 4).valuation)
    (hleg : legendreSym p (canonicalDigit (hcSum lam - 4) 0 : ℤ) = 1) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 2 := by
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam]
  exact natCard_twoPeriodicPointSet_of_three_le_of_norm_sub_four_lt_one_eq_two hp3 hnorm hsub
    heven hleg

/-- For an odd prime $p \ge 3$, when $\left|\sum_n \lambda_n\right|_p = 1$,
$\left|\sum_n \lambda_n - 4\right|_p < 1$, and either $v_p(\sum_n \lambda_n - 4)$ is odd or
$\left(\frac{(\theta - 4)_0}{p}\right) = -1$, there are no $G_2^{(2)}$-periodic compatible
boundary fields on a Cayley tree of order $2$. -/
theorem natCard_twoPeriodicCompatible_of_three_le_of_norm_sub_four_lt_one_eq_zero {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ}
    [Fact p.Prime] (hp3 : 3 ≤ p) {lam : C₀(ℕ, ℚ_[p])} (hnorm : ‖hcSum lam‖ = 1)
    (hsub : ‖hcSum lam - 4‖ < 1)
    (h : ¬ Even (hcSum lam - 4).valuation ∨
      legendreSym p (canonicalDigit (hcSum lam - 4) 0 : ℤ) = -1) :
    Nat.card {z : V → C₀(ℕ, ℚ_[p]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 0 := by
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam]
  exact natCard_twoPeriodicPointSet_of_three_le_of_norm_sub_four_lt_one_eq_zero hp3 hnorm hsub h

/-- Concrete $p = 5$ counterexample on `SimpleGraph.involutionCayleyTree (Fin 3)` at
$\lambda = 3 e_0$: $\theta = 3$ satisfies $|\theta|_5 = 1$, $2 \mid v_5(\theta - 4)$, and
$\left(\frac{(\theta - 4)_0}{5}\right) = 1$, yet $|\theta - 4|_5 = 1 \not< 1$ and there are $0$
$G_2^{(2)}$-periodic compatible boundary fields. -/
theorem involutionCayleyTree_two_five_three_counterexample :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let lam : C₀(ℕ, ℚ_[5]) := ZeroAtInftyContinuousMap.single 0 3
    ‖hcSum lam‖ = 1 ∧ Even (hcSum lam - 4).valuation ∧
      legendreSym 5 (canonicalDigit (hcSum lam - 4) 0 : ℤ) = 1 ∧
      Nat.card {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[5]) //
        IsTwoPeriodicBipartiteField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} = 0 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨-, -, h1, h2, h3, -, hcard⟩ := natCard_twoPeriodicPointSet_five_three_counterexample
  refine ⟨h1, h2, h3, ?_⟩
  rwa [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet
    (isCayleyTree_involutionCayleyTree (by omega)) 1]

/-- Concrete $p = 5$ counterexample on `SimpleGraph.involutionCayleyTree (Fin 3)` at
$\lambda = 2 e_0$: $\theta = 2$ satisfies $|\theta|_5 = 1$ and
$\left(\frac{(\theta - 4)_0}{5}\right) = -1$, yet $|\theta - 4|_5 = 1 \not< 1$ and there are $2$
$G_2^{(2)}$-periodic compatible boundary fields. -/
theorem involutionCayleyTree_two_five_two_counterexample :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let lam : C₀(ℕ, ℚ_[5]) := ZeroAtInftyContinuousMap.single 0 2
    ‖hcSum lam‖ = 1 ∧ legendreSym 5 (canonicalDigit (hcSum lam - 4) 0 : ℤ) = -1 ∧
      Nat.card {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[5]) //
        IsTwoPeriodicBipartiteField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} = 2 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨-, -, h1, h2, -, hcard⟩ := natCard_twoPeriodicPointSet_five_two_counterexample
  refine ⟨h1, h2, ?_⟩
  rwa [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet
    (isCayleyTree_involutionCayleyTree (by omega)) 1]

/-- Concrete $p = 3$ witness on `SimpleGraph.involutionCayleyTree (Fin 3)` at $\lambda = 13 e_0$:
$\theta = 13$ satisfies $|\theta|_3 = 1$, $0 < |\theta - 4|_3 < 1$, $v_3(\theta - 4) = 2$, and
$\left(\frac{(\theta - 4)_0}{3}\right) = 1$, yielding $2$ $G_2^{(2)}$-periodic compatible boundary
fields. -/
theorem involutionCayleyTree_two_three_thirteen_witness :
    let lam : C₀(ℕ, ℚ_[3]) := ZeroAtInftyContinuousMap.single 0 13
    ‖hcSum lam‖ = 1 ∧ 0 < ‖hcSum lam - 4‖ ∧ ‖hcSum lam - 4‖ < 1 ∧
      Even (hcSum lam - 4).valuation ∧
      legendreSym 3 (canonicalDigit (hcSum lam - 4) 0 : ℤ) = 1 ∧
      Nat.card {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[3]) //
        IsTwoPeriodicBipartiteField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} = 2 := by
  obtain ⟨h1, h2, h3, h4, h5, hcard⟩ := natCard_twoPeriodicPointSet_three_thirteen_witness
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rwa [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet
    (isCayleyTree_involutionCayleyTree (by omega)) 1]

end TwoPeriodicOdd

/-! ### Two-periodic ($G_2^{(2)}$-periodic) GpGMs on the Cayley tree of order $2$ ($p = 2$) -/

section TwoPeriodicDyadic

/-- Exhaustive dyadic cardinality formula for $G_2^{(2)}$-periodic compatible boundary fields of
the countable-spin $2$-adic Hard-Core model on a Cayley tree of order $2$. -/
theorem natCard_twoPeriodicCompatible_two {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : IsCayleyTree G 2) (x₀ : V) (lam : C₀(ℕ, ℚ_[2])) :
    Nat.card {z : V → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} =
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
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam]
  exact natCard_twoPeriodicPointSet_two lam

/-- For $p = 2$, the number of $G_2^{(2)}$-periodic compatible boundary fields on a Cayley tree of
order $2$ is always either $0$ or $2$. -/
theorem natCard_twoPeriodicCompatible_two_eq_zero_or_two {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) (lam : C₀(ℕ, ℚ_[2])) :
    Nat.card {z : V → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 0 ∨
      Nat.card {z : V → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 2 := by
  rw [natCard_twoPeriodicCompatible_two hG x₀ lam]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- For $p = 2$ and $\left|\sum_n \lambda_n\right|_2 > 1$, there are $2$ $G_2^{(2)}$-periodic
compatible boundary fields on a Cayley tree of order $2$. -/
theorem natCard_twoPeriodicCompatible_two_of_one_lt_norm {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : 1 < ‖hcSum lam‖) :
    Nat.card {z : V → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 2 := by
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam]
  exact natCard_twoPeriodicPointSet_two_of_one_lt_norm hnorm

/-- For $p = 2$ and $\left|\sum_n \lambda_n\right|_2 = 1$, there are $0$ $G_2^{(2)}$-periodic
compatible boundary fields on a Cayley tree of order $2$. -/
theorem natCard_twoPeriodicCompatible_two_of_norm_eq_one {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : ‖hcSum lam‖ = 1) :
    Nat.card {z : V → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 0 := by
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam]
  exact natCard_twoPeriodicPointSet_two_of_norm_eq_one hnorm

/-- For $p = 2$ and $\left|\sum_n \lambda_n\right|_2 = 1/2$, there are $0$ $G_2^{(2)}$-periodic
compatible boundary fields on a Cayley tree of order $2$. -/
theorem natCard_twoPeriodicCompatible_two_of_norm_eq_half {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : ‖hcSum lam‖ = 1 / 2) :
    Nat.card {z : V → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 0 := by
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam]
  exact natCard_twoPeriodicPointSet_two_of_norm_eq_half hnorm

/-- Exact shell-$1/4$ formula for $G_2^{(2)}$-periodic compatible boundary fields at $p = 2$. -/
theorem natCard_twoPeriodicCompatible_two_of_norm_eq_quarter {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : ‖hcSum lam‖ = 1 / 4) :
    Nat.card {z : V → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} =
      @ite ℕ
        ((canonicalDigit (hcSum lam) 1 = 0 ∧ canonicalDigit (hcSum lam) 2 = 1 ∧
           canonicalDigit (hcSum lam) 3 = 0 ∧ canonicalDigit (hcSum lam) 4 = 1) ∨
         (hcSum lam ≠ 4 ∧ canonicalDigit (hcSum lam) 1 = 0 ∧
           canonicalDigit (hcSum lam) 2 = 0 ∧ Even (hcSum lam - 4).valuation ∧
           canonicalDigit (hcSum lam - 4) 1 = 0 ∧ canonicalDigit (hcSum lam - 4) 2 = 0))
        (Classical.propDecidable _) 2 0 := by
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam]
  exact natCard_twoPeriodicPointSet_two_of_norm_eq_quarter hnorm

/-- For $p = 2$, $\left|\sum_n \lambda_n\right|_2 = 1/4$, and $\theta_1 = 1$, there are $0$
$G_2^{(2)}$-periodic compatible boundary fields on a Cayley tree of order $2$. -/
theorem natCard_twoPeriodicCompatible_two_of_norm_eq_quarter_of_digit_one {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : ‖hcSum lam‖ = 1 / 4) (hd1 : canonicalDigit (hcSum lam) 1 = 1) :
    Nat.card {z : V → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 0 := by
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam]
  exact natCard_twoPeriodicPointSet_two_of_norm_eq_quarter_of_digit_one hnorm hd1

/-- For $p = 2$ and $\left|\sum_n \lambda_n\right|_2 = 1/8$, there are $0$ $G_2^{(2)}$-periodic
compatible boundary fields on a Cayley tree of order $2$. -/
theorem natCard_twoPeriodicCompatible_two_of_norm_eq_eighth {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : ‖hcSum lam‖ = 1 / 8) :
    Nat.card {z : V → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 0 := by
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam]
  exact natCard_twoPeriodicPointSet_two_of_norm_eq_eighth hnorm

/-- For $p = 2$, $\left|\sum_n \lambda_n\right|_2 = 1/16$, $\theta_1 = 1$, and $\theta_2 = 0$,
there are $2$ $G_2^{(2)}$-periodic compatible boundary fields on a Cayley tree of order $2$. -/
theorem natCard_twoPeriodicCompatible_two_of_norm_eq_sixteenth_eq_two {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : ‖hcSum lam‖ = 1 / 16) (hd1 : canonicalDigit (hcSum lam) 1 = 1)
    (hd2 : canonicalDigit (hcSum lam) 2 = 0) :
    Nat.card {z : V → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 2 := by
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam]
  exact natCard_twoPeriodicPointSet_two_of_norm_eq_sixteenth_eq_two hnorm hd1 hd2

/-- For $p = 2$, $\left|\sum_n \lambda_n\right|_2 = 1/16$, and $\theta_1 = 0$ or $\theta_2 = 1$,
there are $0$ $G_2^{(2)}$-periodic compatible boundary fields on a Cayley tree of order $2$. -/
theorem natCard_twoPeriodicCompatible_two_of_norm_eq_sixteenth_eq_zero {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : ‖hcSum lam‖ = 1 / 16)
    (h : canonicalDigit (hcSum lam) 1 = 0 ∨ canonicalDigit (hcSum lam) 2 = 1) :
    Nat.card {z : V → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 0 := by
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam]
  exact natCard_twoPeriodicPointSet_two_of_norm_eq_sixteenth_eq_zero hnorm h

/-- For $p = 2$, $\left|\sum_n \lambda_n\right|_2 \le 1/32$, and $v_2(\sum_n \lambda_n)$ odd,
there are $0$ $G_2^{(2)}$-periodic compatible boundary fields on a Cayley tree of order $2$. -/
theorem natCard_twoPeriodicCompatible_two_of_norm_le_thirtySecond_of_not_even {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : ‖hcSum lam‖ ≤ 1 / 32) (hodd : ¬ Even (hcSum lam).valuation) :
    Nat.card {z : V → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 0 := by
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam]
  exact natCard_twoPeriodicPointSet_two_of_norm_le_thirtySecond_of_not_even hnorm hodd

/-- For $p = 2$, $\left|\sum_n \lambda_n\right|_2 \le 1/32$, $v_2(\sum_n \lambda_n)$ even, and
$\theta_1 = \theta_2 = 1$, there are $2$ $G_2^{(2)}$-periodic compatible boundary fields on a Cayley
tree of order $2$. -/
theorem natCard_twoPeriodicCompatible_two_of_norm_le_thirtySecond_eq_two {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : ‖hcSum lam‖ ≤ 1 / 32) (heven : Even (hcSum lam).valuation)
    (hd1 : canonicalDigit (hcSum lam) 1 = 1) (hd2 : canonicalDigit (hcSum lam) 2 = 1) :
    Nat.card {z : V → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 2 := by
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam]
  exact natCard_twoPeriodicPointSet_two_of_norm_le_thirtySecond_eq_two hnorm heven hd1 hd2

/-- For $p = 2$, $\left|\sum_n \lambda_n\right|_2 \le 1/32$, and $\theta_1 = 0$ or $\theta_2 = 0$,
there are $0$ $G_2^{(2)}$-periodic compatible boundary fields on a Cayley tree of order $2$. -/
theorem natCard_twoPeriodicCompatible_two_of_norm_le_thirtySecond_eq_zero {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {lam : C₀(ℕ, ℚ_[2])}
    (hnorm : ‖hcSum lam‖ ≤ 1 / 32)
    (h : canonicalDigit (hcSum lam) 1 = 0 ∨ canonicalDigit (hcSum lam) 2 = 0) :
    Nat.card {z : V → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField G x₀ z ∧ IsCompatibleBoundaryField G x₀ lam z} = 0 := by
  rw [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet hG x₀ lam]
  exact natCard_twoPeriodicPointSet_two_of_norm_le_thirtySecond_eq_zero hnorm h

/-- Concrete $p = 2$ counterexample on `SimpleGraph.involutionCayleyTree (Fin 3)` at
$\lambda = 5 e_0$: $|\theta|_2 = 1$ and $\theta_2 = 1$, yet there are $0$ $G_2^{(2)}$-periodic
compatible boundary fields. -/
theorem involutionCayleyTree_two_two_five_counterexample :
    let lam : C₀(ℕ, ℚ_[2]) := ZeroAtInftyContinuousMap.single 0 5
    ‖hcSum lam‖ = 1 ∧ canonicalDigit (hcSum lam) 2 = 1 ∧
      Nat.card {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} = 0 := by
  obtain ⟨-, -, h1, h2, hcard⟩ := natCard_twoPeriodicPointSet_two_five_counterexample
  refine ⟨h1, h2, ?_⟩
  rwa [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet
    (isCayleyTree_involutionCayleyTree (by omega)) 1]

/-- Concrete $p = 2$ counterexample on `SimpleGraph.involutionCayleyTree (Fin 3)` at
$\lambda = 2 e_0$: $|\theta|_2 = 1/2$ and $\theta_1 = 0$, yet there are $0$ $G_2^{(2)}$-periodic
compatible boundary fields. -/
theorem involutionCayleyTree_two_two_two_counterexample :
    let lam : C₀(ℕ, ℚ_[2]) := ZeroAtInftyContinuousMap.single 0 2
    ‖hcSum lam‖ = 1 / 2 ∧ canonicalDigit (hcSum lam) 1 = 0 ∧
      Nat.card {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} = 0 := by
  obtain ⟨-, -, h1, h2, hcard⟩ := natCard_twoPeriodicPointSet_two_two_counterexample
  refine ⟨h1, h2, ?_⟩
  rwa [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet
    (isCayleyTree_involutionCayleyTree (by omega)) 1]

/-- Concrete $p = 2$ counterexample on `SimpleGraph.involutionCayleyTree (Fin 3)` at
$\lambda = 52 e_0$: $|\theta|_2 = 1/4$ and $(\theta_1, \theta_2, \theta_3, \theta_4) =
(0, 1, 1, 0)$, yet there are $0$ $G_2^{(2)}$-periodic compatible boundary fields. -/
theorem involutionCayleyTree_two_two_fiftyTwo_counterexample :
    let lam : C₀(ℕ, ℚ_[2]) := ZeroAtInftyContinuousMap.single 0 52
    ‖hcSum lam‖ = 1 / 4 ∧ canonicalDigit (hcSum lam) 1 = 0 ∧ canonicalDigit (hcSum lam) 2 = 1 ∧
      canonicalDigit (hcSum lam) 3 = 1 ∧ canonicalDigit (hcSum lam) 4 = 0 ∧
      Nat.card {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} = 0 := by
  obtain ⟨-, -, h1, h2, h3, h4, h5, hcard⟩ :=
    natCard_twoPeriodicPointSet_two_fiftyTwo_counterexample
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rwa [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet
    (isCayleyTree_involutionCayleyTree (by omega)) 1]

/-- Concrete $p = 2$ witness on `SimpleGraph.involutionCayleyTree (Fin 3)` at $\lambda = 84 e_0$:
$|\theta|_2 = 1/4$ and $(\theta_1, \theta_2, \theta_3, \theta_4) = (0, 1, 0, 1)$, yielding $2$
$G_2^{(2)}$-periodic compatible boundary fields. -/
theorem involutionCayleyTree_two_two_eightyFour_witness :
    let lam : C₀(ℕ, ℚ_[2]) := ZeroAtInftyContinuousMap.single 0 84
    ‖hcSum lam‖ = 1 / 4 ∧ canonicalDigit (hcSum lam) 1 = 0 ∧ canonicalDigit (hcSum lam) 2 = 1 ∧
      canonicalDigit (hcSum lam) 3 = 0 ∧ canonicalDigit (hcSum lam) 4 = 1 ∧
      Nat.card {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} = 2 := by
  obtain ⟨-, -, h1, h2, h3, h4, h5, hcard⟩ := natCard_twoPeriodicPointSet_two_eightyFour_witness
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rwa [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet
    (isCayleyTree_involutionCayleyTree (by omega)) 1]

/-- Concrete $p = 2$ witness on `SimpleGraph.involutionCayleyTree (Fin 3)` at $\lambda = 68 e_0$:
$|\theta|_2 = 1/4$, $\theta_1 = \theta_2 = 0$, $v_2(\theta - 4) = 6$, and
$(\theta - 4)_1 = (\theta - 4)_2 = 0$, yielding $2$ $G_2^{(2)}$-periodic compatible boundary
fields. -/
theorem involutionCayleyTree_two_two_sixtyEight_witness :
    let lam : C₀(ℕ, ℚ_[2]) := ZeroAtInftyContinuousMap.single 0 68
    ‖hcSum lam‖ = 1 / 4 ∧ canonicalDigit (hcSum lam) 1 = 0 ∧ canonicalDigit (hcSum lam) 2 = 0 ∧
      Even (hcSum lam - 4).valuation ∧
      canonicalDigit (hcSum lam - 4) 1 = 0 ∧ canonicalDigit (hcSum lam - 4) 2 = 0 ∧
      Nat.card {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} = 2 := by
  obtain ⟨-, -, h1, h2, h3, -, -, h4, h5, h6, hcard⟩ :=
    natCard_twoPeriodicPointSet_two_sixtyEight_witness
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  rwa [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet
    (isCayleyTree_involutionCayleyTree (by omega)) 1]

/-- Concrete $p = 2$ counterexample on `SimpleGraph.involutionCayleyTree (Fin 3)` at
$\lambda = 80 e_0$: $|\theta|_2 = 1/16$ and $(\theta_1, \theta_2) = (0, 1)$, yet there are $0$
$G_2^{(2)}$-periodic compatible boundary fields. -/
theorem involutionCayleyTree_two_two_eighty_counterexample :
    let lam : C₀(ℕ, ℚ_[2]) := ZeroAtInftyContinuousMap.single 0 80
    ‖hcSum lam‖ = 1 / 16 ∧ canonicalDigit (hcSum lam) 1 = 0 ∧ canonicalDigit (hcSum lam) 2 = 1 ∧
      Nat.card {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} = 0 := by
  obtain ⟨-, -, h1, h2, h3, hcard⟩ := natCard_twoPeriodicPointSet_two_eighty_counterexample
  refine ⟨h1, h2, h3, ?_⟩
  rwa [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet
    (isCayleyTree_involutionCayleyTree (by omega)) 1]

/-- Concrete $p = 2$ counterexample on `SimpleGraph.involutionCayleyTree (Fin 3)` at
$\lambda = 48 e_0$: $|\theta|_2 = 1/16$ and $(\theta_1, \theta_2) = (1, 0)$, yielding $2$
$G_2^{(2)}$-periodic compatible boundary fields. -/
theorem involutionCayleyTree_two_two_fortyEight_counterexample :
    let lam : C₀(ℕ, ℚ_[2]) := ZeroAtInftyContinuousMap.single 0 48
    ‖hcSum lam‖ = 1 / 16 ∧ canonicalDigit (hcSum lam) 1 = 1 ∧ canonicalDigit (hcSum lam) 2 = 0 ∧
      Nat.card {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} = 2 := by
  obtain ⟨-, -, h1, h2, h3, hcard⟩ := natCard_twoPeriodicPointSet_two_fortyEight_counterexample
  refine ⟨h1, h2, h3, ?_⟩
  rwa [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet
    (isCayleyTree_involutionCayleyTree (by omega)) 1]

/-- Concrete $p = 2$ counterexample on `SimpleGraph.involutionCayleyTree (Fin 3)` at
$\lambda = 64 e_0$: $0 < |\theta|_2 \le 1/32$, $v_2(\theta) = 6$, and $\theta_1 = \theta_2 = 0$,
yet there are $0$ $G_2^{(2)}$-periodic compatible boundary fields. -/
theorem involutionCayleyTree_two_two_sixtyFour_counterexample :
    let lam : C₀(ℕ, ℚ_[2]) := ZeroAtInftyContinuousMap.single 0 64
    0 < ‖hcSum lam‖ ∧ ‖hcSum lam‖ ≤ 1 / 32 ∧ Even (hcSum lam).valuation ∧
      canonicalDigit (hcSum lam) 1 = 0 ∧ canonicalDigit (hcSum lam) 2 = 0 ∧
      Nat.card {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} = 0 := by
  obtain ⟨-, -, h1, h2, h3, h4, h5, hcard⟩ :=
    natCard_twoPeriodicPointSet_two_sixtyFour_counterexample
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rwa [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet
    (isCayleyTree_involutionCayleyTree (by omega)) 1]

/-- Concrete $p = 2$ counterexample on `SimpleGraph.involutionCayleyTree (Fin 3)` at
$\lambda = 448 e_0$: $0 < |\theta|_2 \le 1/32$, $v_2(\theta) = 6$, and $\theta_1 = \theta_2 = 1$,
yielding $2$ $G_2^{(2)}$-periodic compatible boundary fields. -/
theorem involutionCayleyTree_two_two_fourFortyEight_counterexample :
    let lam : C₀(ℕ, ℚ_[2]) := ZeroAtInftyContinuousMap.single 0 448
    0 < ‖hcSum lam‖ ∧ ‖hcSum lam‖ ≤ 1 / 32 ∧ Even (hcSum lam).valuation ∧
      canonicalDigit (hcSum lam) 1 = 1 ∧ canonicalDigit (hcSum lam) 2 = 1 ∧
      Nat.card {z : Group.InvolutionFreeProduct (Fin 3) → C₀(ℕ, ℚ_[2]) //
        IsTwoPeriodicBipartiteField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 z ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1 lam z} = 2 := by
  obtain ⟨-, -, h1, h2, h3, h4, h5, hcard⟩ :=
    natCard_twoPeriodicPointSet_two_fourFortyEight_counterexample
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rwa [natCard_twoPeriodicCompatible_eq_twoPeriodicPointSet
    (isCayleyTree_involutionCayleyTree (by omega)) 1]

end TwoPeriodicDyadic

/-! ### Infinite-volume generalized $p$-adic Gibbs measures (Theorems 10–13) -/

section InfiniteVolumeGpGMTheorems

open Filter Topology

/-- **Theorem 10 (`arXiv:2207.04379v1`, §4.2, eq. (4.5))**: exact cardinality of infinite-volume
translation-invariant generalized $p$-adic Gibbs measures (`IsTranslationInvariantGpGM`) on a
Cayley tree of order $2$ for any prime $p \ge 5$, under vacuum normalization $\lambda_0 \nu(0) = 1$,
$\lambda_i \nu(i) \to 0$, and $\theta = \sum_j \lambda^{\mathrm{eff}}_j \neq -1/8$. -/
theorem natCard_translationInvariantGpGM_of_five_le {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (lam nu : ℕ → ℚ_[p]) (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (h0 : lam 0 * nu 0 = 1) (hne : hcSum (effectiveActivity lam nu htend) ≠ -1 / 8) :
    let lam_eff := effectiveActivity lam nu htend
    Nat.card {μ : PadicCylinderMeasure hG x₀ p // IsTranslationInvariantGpGM hG x₀ lam nu μ} =
      @ite ℕ
        ((1 < ‖hcSum lam_eff + 2 / 27‖ ∧ (3 : ℤ) ∣ (hcSum lam_eff + 2 / 27).valuation ∧
            p % 3 = 1 ∧
            (canonicalDigit (hcSum lam_eff + 2 / 27) 0 : ZMod p) ^ ((p - 1) / 3) = 1) ∨
         (‖hcSum lam_eff + 2 / 27‖ = 1 ∧
            0 < ‖cubicUnitDisc (-1 / 3) (hcSum lam_eff + 2 / 27)‖ ∧
            ‖cubicUnitDisc (-1 / 3) (hcSum lam_eff + 2 / 27)‖ < 1 ∧
            Even (cubicUnitDisc (-1 / 3) (hcSum lam_eff + 2 / 27)).valuation ∧
            legendreSym p
              (canonicalDigit (cubicUnitDisc (-1 / 3) (hcSum lam_eff + 2 / 27)) 0 : ℤ) = 1) ∨
         (‖hcSum lam_eff + 2 / 27‖ = 1 ∧
            ‖cubicUnitDisc (-1 / 3) (hcSum lam_eff + 2 / 27)‖ = 1 ∧
            cubicRecurrenceSeq (canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ZMod p)
              (canonicalDigit (hcSum lam_eff + 2 / 27) 0 : ZMod p) (p - 2) = 0) ∨
         (‖hcSum lam_eff + 2 / 27‖ < 1 ∧
            legendreSym p (-(canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ℤ)) = 1))
        (Classical.propDecidable _) 3
        (@ite ℕ
          (hcSum lam_eff ≠ 0 ∧ ‖hcSum lam_eff + 2 / 27‖ = 1 ∧
            cubicUnitDisc (-1 / 3) (hcSum lam_eff + 2 / 27) = 0)
          (Classical.propDecidable _) 2
          (@ite ℕ
            (hcSum lam_eff = 0 ∨
             (1 < ‖hcSum lam_eff + 2 / 27‖ ∧
                (3 : ℤ) ∣ (hcSum lam_eff + 2 / 27).valuation ∧ p % 3 = 2) ∨
             (‖hcSum lam_eff + 2 / 27‖ = 1 ∧
                0 < ‖cubicUnitDisc (-1 / 3) (hcSum lam_eff + 2 / 27)‖ ∧
                ‖cubicUnitDisc (-1 / 3) (hcSum lam_eff + 2 / 27)‖ < 1 ∧
                (¬ Even (cubicUnitDisc (-1 / 3) (hcSum lam_eff + 2 / 27)).valuation ∨
                  legendreSym p
                    (canonicalDigit (cubicUnitDisc (-1 / 3) (hcSum lam_eff + 2 / 27)) 0 : ℤ) ≠
                    1)) ∨
             (‖hcSum lam_eff + 2 / 27‖ = 1 ∧
                cubicUnitDiscMod (-1 / 3) (hcSum lam_eff + 2 / 27) *
                  (cubicRecurrenceSeq (canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ZMod p)
                    (canonicalDigit (hcSum lam_eff + 2 / 27) 0 : ZMod p) (p - 2)) ^ 2 ≠ 0 ∧
                cubicUnitDiscMod (-1 / 3) (hcSum lam_eff + 2 / 27) *
                  (cubicRecurrenceSeq (canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ZMod p)
                    (canonicalDigit (hcSum lam_eff + 2 / 27) 0 : ZMod p) (p - 2)) ^ 2 ≠
                  9 * (canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ZMod p) ^ 2) ∨
             (‖hcSum lam_eff + 2 / 27‖ < 1 ∧
                legendreSym p (-(canonicalDigit (-1 / 3 : ℚ_[p]) 0 : ℤ)) ≠ 1))
            (Classical.propDecidable _) 1 0)) := by
  rw [natCard_translationInvariantGpGM_eq_fixedPointSet hG x₀ lam nu htend h0 hne,
    natCard_fixedPointSet_of_five_le hp5]

/-- Concrete $Z_1 = 0$ singularity witness at $p = 5$, $\theta = -1/8$ on
`SimpleGraph.involutionCayleyTree (Fin 3)`: using the geometric $5$-adic probability measure
$\nu(i) = (1 - 5) 5^i$, there exist $\lambda$ with $\lambda_0 \nu(0) = 1$ and effective total
activity $\theta = -1/8$ such that `fixedPointSet (effectiveActivity lam nu htend)` has
cardinality $1$ (the unique fixed point has $z = -1/2$), yet $Z_1 = 0$ prevents any normalized
infinite-volume translation-invariant GpGM from existing (`IsEmpty`). -/
theorem involutionCayleyTree_two_five_neg_one_div_eight_z1_zero_witness :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let nu : ℕ → ℚ_[5] := fun i ↦ (1 - (5 : ℚ_[5])) * (5 : ℚ_[5]) ^ i
    let hG : IsCayleyTree (SimpleGraph.involutionCayleyTree (Fin 3)) 2 :=
      isCayleyTree_involutionCayleyTree (k := 2) (by decide)
    ∃ (lam : ℕ → ℚ_[5]) (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0)),
      lam 0 * nu 0 = 1 ∧ IsPadicProbMeasure nu ∧
        hcSum (effectiveActivity lam nu htend) = -1 / 8 ∧
        Nat.card (fixedPointSet (effectiveActivity lam nu htend)) = 1 ∧
        IsEmpty {μ : PadicCylinderMeasure hG 1 5 // IsTranslationInvariantGpGM hG 1 lam nu μ} := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let nu : ℕ → ℚ_[5] := fun i ↦ (1 - (5 : ℚ_[5])) * (5 : ℚ_[5]) ^ i
  let hG : IsCayleyTree (SimpleGraph.involutionCayleyTree (Fin 3)) 2 :=
    isCayleyTree_involutionCayleyTree (k := 2) (by decide)
  have hnu : IsPadicProbMeasure nu :=
    (exists_consistent_finiteVolumeGibbs_involutionCayleyTree_two 5).choose_spec.choose_spec.1
  have h5_ne : (5 : ℚ_[5]) ≠ 0 := by norm_num
  have h1m5_ne : 1 - (5 : ℚ_[5]) ≠ 0 := by norm_num
  let lam : ℕ → ℚ_[5]
    | 0 => (1 - (5 : ℚ_[5]))⁻¹
    | 1 => (-1 / 8 : ℚ_[5]) / ((1 - (5 : ℚ_[5])) * 5)
    | _ + 2 => 0
  have h0 : lam 0 * nu 0 = 1 := by simp [lam, nu, h1m5_ne]
  have h1 : lam 1 * nu 1 = -1 / 8 := by
    simp only [lam, nu, pow_one]; field_simp [h1m5_ne, h5_ne]
  have hge2 : ∀ m : ℕ, lam (m + 2) * nu (m + 2) = 0 := fun m ↦ by simp [lam]
  have htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℚ_[5]))).congr' (Filter.eventually_cofinite.mpr
      (((Set.finite_singleton 0).union (Set.finite_singleton 1)).subset fun i hi ↦ by
        rcases i with _ | _ | m <;> simp [lam] at hi ⊢))
  have heff : effectiveActivity lam nu htend = ZeroAtInftyContinuousMap.single 0 (-1 / 8) := by
    ext i; rcases i with _ | m <;> simp [h1, hge2]
  have hθ : hcSum (effectiveActivity lam nu htend) = -1 / 8 := by rw [heff, hcSum_single]
  have huniq : ∀ s : ℚ_[5], s * (1 + s) ^ 2 = -1 / 8 → s = -1 / 2 := fun s hs ↦ by
    have hfac : (2 * s + 1) * (4 * s ^ 2 + 6 * s + 1) = 0 := by linear_combination 8 * hs
    rcases mul_eq_zero.mp hfac with hlin | hquad
    · linear_combination (1 / 2 : ℚ_[5]) * hlin
    · exfalso
      have hsq : (4 * s + 3) ^ 2 = (5 : ℚ_[5]) := by linear_combination 4 * hquad
      have hw0 : 4 * s + 3 ≠ 0 := fun hw ↦ by rw [hw, zero_pow two_ne_zero] at hsq; norm_num at hsq
      have hv := congrArg Padic.valuation hsq
      rw [Padic.valuation_pow,
        show (5 : ℚ_[5]) = ((5 : ℕ) : ℚ_[5]) by norm_num, Padic.valuation_p] at hv
      omega
  have hcard_fp : Nat.card (fixedPointSet (effectiveActivity lam nu htend)) = 1 := by
    rw [Nat.card_congr (fixedPointEquiv (effectiveActivity lam nu htend)), hθ]
    let pt : {z : ℚ_[5] // z ≠ -1 ∧ z * (1 + z) ^ 2 = -1 / 8} := ⟨-1 / 2, by norm_num, by norm_num⟩
    have hsub : Subsingleton {z : ℚ_[5] // z ≠ -1 ∧ z * (1 + z) ^ 2 = -1 / 8} :=
      ⟨fun a b ↦ Subtype.ext ((huniq a.1 a.2.2).trans (huniq b.1 b.2.2).symm)⟩
    have hne_pt : Nonempty {z : ℚ_[5] // z ≠ -1 ∧ z * (1 + z) ^ 2 = -1 / 8} := ⟨pt⟩
    exact Nat.card_unique
  have his_empty : IsEmpty
      {μ : PadicCylinderMeasure hG 1 5 // IsTranslationInvariantGpGM hG 1 lam nu μ} := by
    refine ⟨fun ⟨μ, hμ⟩ ↦ ?_⟩
    rcases isTranslationInvariantGpGM_iff.mp hμ with ⟨z, htend', hz, hti_raw, hz0, hcons, _⟩
    have hti_eff : IsTranslationInvariantField (effectiveBoundaryField lam nu z htend' hz) :=
      isTranslationInvariantField_iff.mpr fun x y ↦ by
        have hxy : z x = z y := hti_raw x y
        ext i; simp only [effectiveBoundaryField_apply, hxy]
    have hcomp : IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1
        (effectiveActivity lam nu htend') (effectiveBoundaryField lam nu z htend' hz) :=
      (isConsistentGibbsFamily_iff_isCompatibleBoundaryField hG 1 lam nu z htend' hz h0 hz0
        ((isConsistentGibbsFamily_iff.mp hcons).1 1 le_rfl)).mp hcons
    obtain ⟨hu_ne, hZ1⟩ :=
      finiteVolumePartitionFunction_one_ti_eq hG 1 lam nu z htend' hz h0 hz0 hti_eff hcomp
    obtain ⟨x₁, hd1⟩ := exists_dist_eq_one_of_isCayleyTree hG 1
    have hx₁_ne : x₁ ≠ 1 := fun h ↦ by simp [h] at hd1
    have hti_eff_eq := isTranslationInvariantField_iff.mp hti_eff
    have hrec := ((isCompatibleBoundaryField_iff.mp hcomp) x₁ hx₁_ne).2
    rw [finprod_directSuccessors_const hG hx₁_ne (fun y _ ↦
        congrArg (fun f ↦ (1 + hcSum f)⁻¹) (hti_eff_eq y 1)),
      hti_eff_eq x₁ 1] at hrec
    have hs_eq : hcSum (effectiveBoundaryField lam nu z htend' hz 1) *
        (1 + hcSum (effectiveBoundaryField lam nu z htend' hz 1)) ^ 2 = -1 / 8 := by
      have hsum := congrArg hcSum hrec
      rw [hcSum_smul, inv_pow, show hcSum (effectiveActivity lam nu htend') = -1 / 8 from hθ]
        at hsum
      field_simp [hu_ne] at hsum
      linear_combination (1 / 8 : ℚ_[5]) * hsum
    have hu_eq : 1 + hcSum (effectiveBoundaryField lam nu z htend' hz 1) = 1 / 2 := by
      rw [huniq _ hs_eq]; norm_num
    rw [hu_eq] at hZ1
    have hZ1_zero : finiteVolumePartitionFunction hG 1 1 lam nu z = 0 := by
      rw [hZ1]; norm_num
    exact (isConsistentGibbsFamily_iff.mp hcons).1 1 le_rfl hZ1_zero
  exact ⟨lam, htend, h0, hnu, hθ, hcard_fp, his_empty⟩

/-- **Theorem 11 (`arXiv:2207.04379v1`, §4.2, $p = 3$)**: unconditional exact cardinality of
infinite-volume translation-invariant generalized $3$-adic Gibbs measures
(`IsTranslationInvariantGpGM`) on a Cayley tree of order $2$ whenever $\lambda_0 \nu(0) = 1$,
$\lambda_i \nu(i) \to 0$, and $\theta = \sum_j \lambda^{\mathrm{eff}}_j \neq -1/8$. -/
theorem natCard_translationInvariantGpGM_three {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : IsCayleyTree G 2) (x₀ : V) (lam nu : ℕ → ℚ_[3])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (h0 : lam 0 * nu 0 = 1) (hne : hcSum (effectiveActivity lam nu htend) ≠ -1 / 8) :
    Nat.card {μ : PadicCylinderMeasure hG x₀ 3 // IsTranslationInvariantGpGM hG x₀ lam nu μ} =
      let θ := hcSum (effectiveActivity lam nu htend)
      let b := θ + 2 / 27
      @ite ℕ (θ = 0) (Classical.propDecidable _) 1
        (@ite ℕ (‖b‖ ^ 2 < 27) (Classical.propDecidable _) 1
          (@ite ℕ (‖b‖ = 27) (Classical.propDecidable _)
            (@ite ℕ (unitPart b ∈ triadicUnitCylinder [1, 2, 2]) (Classical.propDecidable _)
              (triadicCubicIntegralCard (b + 2 / 27))
              (@ite ℕ (unitPart b ∈ triadicUnitCylinder [2, 0, 0]) (Classical.propDecidable _)
                (triadicCubicIntegralCard (-(b - 2 / 27))) 0))
            (@ite ℕ (3 ∣ b.valuation ∧
                unitPart b ∈ triadicUnitCylinder [1, 0] ∪ triadicUnitCylinder [2, 2])
              (Classical.propDecidable _) 1 0))) := by
  rw [natCard_translationInvariantGpGM_eq_fixedPointSet hG x₀ lam nu htend h0 hne,
    natCard_fixedPointSet_three]

private lemma norm_neg_eleven_div_twoSixteen_three : ‖(-11 / 216 : ℚ_[3])‖ = 27 := by
  have h3 : ‖(3 : ℚ_[3])‖ = 1 / 3 := by
    rw [show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num
  have h4 : ‖(4 : ℚ_[3])‖ = 1 := by
    rw [show (4 : ℚ_[3]) = 1 + 3 by norm_num,
      norm_add_eq_max_of_ne (by rw [norm_one, h3]; norm_num), norm_one, h3]
    norm_num
  have h11 : ‖(11 : ℚ_[3])‖ = 1 := by
    have h12 : ‖(4 : ℚ_[3]) * 3‖ < 1 := by rw [norm_mul, h4, h3]; norm_num
    rw [show (11 : ℚ_[3]) = -1 + 4 * 3 by norm_num,
      norm_add_eq_max_of_ne (by rw [norm_neg, norm_one]; exact h12.ne'),
      norm_neg, norm_one, max_eq_left h12.le]
  have h8 : ‖(8 : ℚ_[3])‖ = 1 := by
    have h9 : ‖(3 : ℚ_[3]) ^ 2‖ < 1 := by rw [norm_pow, h3]; norm_num
    rw [show (8 : ℚ_[3]) = -1 + 3 ^ 2 by norm_num,
      norm_add_eq_max_of_ne (by rw [norm_neg, norm_one]; exact h9.ne'),
      norm_neg, norm_one, max_eq_left h9.le]
  have h216 : (-11 / 216 : ℚ_[3]) = -(11 : ℚ_[3]) / ((8 : ℚ_[3]) * (3 : ℚ_[3]) ^ 3) := by
    norm_num
  rw [h216, norm_div, norm_neg, norm_mul, norm_pow, h11, h8, h3]
  norm_num

/-- **Theorem 11 (unconditional inner-shell uniqueness, $p = 3$)**: when $|\theta + 2/27|_3^2 < 27$
(which automatically excludes $\theta = -1/8$ since $|-1/8 + 2/27|_3 = 27$), there is a unique
infinite-volume translation-invariant GpGM on a Cayley tree of order $2$. -/
theorem natCard_translationInvariantGpGM_three_of_norm_sq_lt_twentySeven {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) (lam nu : ℕ → ℚ_[3])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0)) (h0 : lam 0 * nu 0 = 1)
    (h : ‖hcSum (effectiveActivity lam nu htend) + 2 / 27‖ ^ 2 < 27) :
    Nat.card {μ : PadicCylinderMeasure hG x₀ 3 //
      IsTranslationInvariantGpGM hG x₀ lam nu μ} = 1 := by
  have hne : hcSum (effectiveActivity lam nu htend) ≠ -1 / 8 := fun hθ ↦ by
    rw [hθ, show (-1 / 8 + 2 / 27 : ℚ_[3]) = -11 / 216 by norm_num,
      norm_neg_eleven_div_twoSixteen_three] at h
    norm_num at h
  rw [natCard_translationInvariantGpGM_eq_fixedPointSet hG x₀ lam nu htend h0 hne,
    natCard_fixedPointSet_three_of_norm_sq_lt_twentySeven h]

/-- **Theorem 11 (unconditional outer-shell uniqueness, $p = 3$)**: when $|\theta + 2/27|_3 > 27$
(which automatically excludes $\theta = -1/8$), $3 \mid v_3(\theta + 2/27)$, and
$b^* \in \mathbb{Z}_3^*[1, 0] \cup \mathbb{Z}_3^*[2, 2]$, there is a unique infinite-volume
translation-invariant GpGM on a Cayley tree of order $2$. -/
theorem natCard_translationInvariantGpGM_three_of_twentySeven_lt_norm {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) (lam nu : ℕ → ℚ_[3])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0)) (h0 : lam 0 * nu 0 = 1)
    (h27 : 27 < ‖hcSum (effectiveActivity lam nu htend) + 2 / 27‖)
    (hdiv : 3 ∣ (hcSum (effectiveActivity lam nu htend) + 2 / 27).valuation)
    (hu : unitPart (hcSum (effectiveActivity lam nu htend) + 2 / 27) ∈
      triadicUnitCylinder [1, 0] ∪ triadicUnitCylinder [2, 2]) :
    Nat.card {μ : PadicCylinderMeasure hG x₀ 3 //
      IsTranslationInvariantGpGM hG x₀ lam nu μ} = 1 := by
  have hne : hcSum (effectiveActivity lam nu htend) ≠ -1 / 8 := fun hθ ↦ by
    rw [hθ, show (-1 / 8 + 2 / 27 : ℚ_[3]) = -11 / 216 by norm_num,
      norm_neg_eleven_div_twoSixteen_three] at h27
    linarith
  rw [natCard_translationInvariantGpGM_eq_fixedPointSet hG x₀ lam nu htend h0 hne,
    natCard_fixedPointSet_three_of_twentySeven_lt_norm h27 hdiv hu]

/-- **Theorem 12 (`arXiv:2207.04379v1`, §4.3, eq. (4.6))**: exhaustive cardinality of
infinite-volume $2$-periodic ($G_2^{(2)}$-periodic) generalized $p$-adic Gibbs measures
(`IsTwoPeriodicGpGM`) on a Cayley tree of order $2$ for any odd prime $p \ge 3$ whenever
$\lambda_0 \nu(0) = 1$, $\lambda_i \nu(i) \to 0$, and $\theta = \sum_j \lambda^{\mathrm{eff}}_j
\neq 1$. -/
theorem natCard_twoPeriodicGpGM_of_three_le {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (lam nu : ℕ → ℚ_[p]) (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (h0 : lam 0 * nu 0 = 1) (hne : hcSum (effectiveActivity lam nu htend) ≠ 1) :
    let lam_eff := effectiveActivity lam nu htend
    Nat.card {μ : PadicCylinderMeasure hG x₀ p // IsTwoPeriodicGpGM hG x₀ lam nu μ} =
      @ite ℕ
        ((1 < ‖hcSum lam_eff‖) ∨
         (‖hcSum lam_eff‖ < 1 ∧ Even (hcSum lam_eff).valuation ∧
           legendreSym p (-(canonicalDigit (hcSum lam_eff) 0 : ℤ)) = 1) ∨
         (‖hcSum lam_eff‖ = 1 ∧
           legendreSym p
             ((canonicalDigit (hcSum lam_eff) 0 : ℤ) ^ 2 - 4 * canonicalDigit (hcSum lam_eff) 0) =
             1) ∨
         (‖hcSum lam_eff‖ = 1 ∧ ‖hcSum lam_eff - 4‖ < 1 ∧ Even (hcSum lam_eff - 4).valuation ∧
           legendreSym p (canonicalDigit (hcSum lam_eff - 4) 0 : ℤ) = 1))
        (Classical.propDecidable _) 2 0 := by
  rw [natCard_twoPeriodicGpGM_eq_twoPeriodicPointSet hG x₀ lam nu htend h0 hne,
    natCard_twoPeriodicPointSet_of_three_le hp3]

/-- Unconditional $0$-or-$2$ dichotomy for infinite-volume $2$-periodic GpGMs on a Cayley tree of
order $2$ for any odd prime $p \ge 3$ (including $\theta = 1$, where $Z_1 = 0$ forces count $0$). -/
theorem natCard_twoPeriodicGpGM_of_three_le_eq_zero_or_two {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (lam nu : ℕ → ℚ_[p]) (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (h0 : lam 0 * nu 0 = 1) :
    Nat.card {μ : PadicCylinderMeasure hG x₀ p // IsTwoPeriodicGpGM hG x₀ lam nu μ} = 0 ∨
      Nat.card {μ : PadicCylinderMeasure hG x₀ p // IsTwoPeriodicGpGM hG x₀ lam nu μ} = 2 := by
  by_cases h1 : hcSum (effectiveActivity lam nu htend) = 1
  · exact Or.inl (natCard_twoPeriodicGpGM_of_hcSum_eq_one hG x₀ lam nu htend h0 h1)
  · rw [natCard_twoPeriodicGpGM_of_three_le hG x₀ hp3 lam nu htend h0 h1]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

private lemma zmod7_one_sub_four_ne_zero : ((1 : ZMod 7) ^ 2 - 4 * 1 : ZMod 7) ≠ 0 := by decide

private lemma zmod7_one_sub_four_eq : ((1 : ZMod 7) ^ 2 - 4 * 1 : ZMod 7) = 2 * 2 := by decide

/-- Concrete $Z_1 = 0$ singularity witness at $p = 7$, $\theta = 1$ on
`SimpleGraph.involutionCayleyTree (Fin 3)`: using the geometric $7$-adic probability measure
$\nu(i) = (1 - 7) 7^i$, there exist $\lambda$ with $\lambda_0 \nu(0) = 1$ and effective total
activity $\theta = 1$ such that `twoPeriodicPointSet (effectiveActivity lam nu htend)` has
cardinality $2$ ($1^2 - 4 \cdot 1 = -3 \equiv 2^2 \pmod 7$), yet $Z_1 = 0$ leaves `0`
infinite-volume $2$-periodic GpGMs (`IsEmpty`). -/
theorem involutionCayleyTree_two_seven_one_z1_zero_witness :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    let nu : ℕ → ℚ_[7] := fun i ↦ (1 - (7 : ℚ_[7])) * (7 : ℚ_[7]) ^ i
    let hG : IsCayleyTree (SimpleGraph.involutionCayleyTree (Fin 3)) 2 :=
      isCayleyTree_involutionCayleyTree (k := 2) (by decide)
    ∃ (lam : ℕ → ℚ_[7]) (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0)),
      lam 0 * nu 0 = 1 ∧ IsPadicProbMeasure nu ∧
        hcSum (effectiveActivity lam nu htend) = 1 ∧
        Nat.card (twoPeriodicPointSet (effectiveActivity lam nu htend)) = 2 ∧
        IsEmpty {μ : PadicCylinderMeasure hG 1 7 // IsTwoPeriodicGpGM hG 1 lam nu μ} := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let nu : ℕ → ℚ_[7] := fun i ↦ (1 - (7 : ℚ_[7])) * (7 : ℚ_[7]) ^ i
  let hG : IsCayleyTree (SimpleGraph.involutionCayleyTree (Fin 3)) 2 :=
    isCayleyTree_involutionCayleyTree (k := 2) (by decide)
  have hnu : IsPadicProbMeasure nu :=
    (exists_consistent_finiteVolumeGibbs_involutionCayleyTree_two 7).choose_spec.choose_spec.1
  have h7_ne : (7 : ℚ_[7]) ≠ 0 := by norm_num
  have h1m7_ne : 1 - (7 : ℚ_[7]) ≠ 0 := by norm_num
  let lam : ℕ → ℚ_[7]
    | 0 => (1 - (7 : ℚ_[7]))⁻¹
    | 1 => 1 / ((1 - (7 : ℚ_[7])) * 7)
    | _ + 2 => 0
  have h0 : lam 0 * nu 0 = 1 := by simp [lam, nu, h1m7_ne]
  have h1 : lam 1 * nu 1 = 1 := by simp only [lam, nu, pow_one]; field_simp [h1m7_ne, h7_ne]
  have hge2 : ∀ m : ℕ, lam (m + 2) * nu (m + 2) = 0 := fun m ↦ by simp [lam]
  have htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℚ_[7]))).congr' (Filter.eventually_cofinite.mpr
      (((Set.finite_singleton 0).union (Set.finite_singleton 1)).subset fun i hi ↦ by
        rcases i with _ | _ | m <;> simp [lam] at hi ⊢))
  have heff : effectiveActivity lam nu htend = ZeroAtInftyContinuousMap.single 0 1 := by
    ext i; rcases i with _ | m <;> simp [h1, hge2]
  have hθ : hcSum (effectiveActivity lam nu htend) = 1 := by rw [heff, hcSum_single]
  have hcard : Nat.card (twoPeriodicPointSet (effectiveActivity lam nu htend)) = 2 := by
    rw [natCard_twoPeriodicPointSet_of_three_le (p := 7) (by decide), hθ]
    have hdig : (canonicalDigit (1 : ℚ_[7]) 0 : ZMod 7) = 1 := by
      rw [natCast_canonicalDigit_zero, ← PadicInt.coe_one, unitPart_coe_of_isUnit isUnit_one,
        map_one]
    have hleg : legendreSym 7
        ((canonicalDigit (1 : ℚ_[7]) 0 : ℤ) ^ 2 - 4 * canonicalDigit (1 : ℚ_[7]) 0) = 1 := by
      have hne0 : (((canonicalDigit (1 : ℚ_[7]) 0 : ℤ) ^ 2 -
          4 * canonicalDigit (1 : ℚ_[7]) 0 : ℤ) : ZMod 7) ≠ 0 := by
        push_cast; rw [hdig]; exact zmod7_one_sub_four_ne_zero
      refine (legendreSym.eq_one_iff 7 hne0).mpr ⟨2, ?_⟩
      push_cast; rw [hdig]; exact zmod7_one_sub_four_eq
    exact ite_eq_left (Or.inr (Or.inr (Or.inl ⟨norm_one, hleg⟩)))
  exact ⟨lam, htend, h0, hnu, hθ, hcard,
    isEmpty_twoPeriodicGpGM_of_hcSum_eq_one hG 1 lam nu htend h0 hθ⟩

/-- **Theorem 13 (`arXiv:2207.04379v1`, §4.3, eq. (4.7), $p = 2$)**: unconditional exhaustive
dyadic cardinality formula for infinite-volume $2$-periodic ($G_2^{(2)}$-periodic) generalized
$2$-adic Gibbs measures (`IsTwoPeriodicGpGM`) on a Cayley tree of order $2$ whenever
$\lambda_0 \nu(0) = 1$ and $\lambda_i \nu(i) \to 0$. At $\theta = 1$, both the $Z_1 = 0$
singularity (`natCard_twoPeriodicGpGM_of_hcSum_eq_one`) and the $|\theta|_2 = 1$ dyadic branch
yield $0$. -/
theorem natCard_twoPeriodicGpGM_two {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : IsCayleyTree G 2) (x₀ : V) (lam nu : ℕ → ℚ_[2])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0)) (h0 : lam 0 * nu 0 = 1) :
    let lam_eff := effectiveActivity lam nu htend
    Nat.card {μ : PadicCylinderMeasure hG x₀ 2 // IsTwoPeriodicGpGM hG x₀ lam nu μ} =
      @ite ℕ
        ((1 < ‖hcSum lam_eff‖) ∨
         (‖hcSum lam_eff‖ = 1 / 4 ∧
           ((canonicalDigit (hcSum lam_eff) 1 = 0 ∧ canonicalDigit (hcSum lam_eff) 2 = 1 ∧
             canonicalDigit (hcSum lam_eff) 3 = 0 ∧ canonicalDigit (hcSum lam_eff) 4 = 1) ∨
            (hcSum lam_eff ≠ 4 ∧ canonicalDigit (hcSum lam_eff) 1 = 0 ∧
             canonicalDigit (hcSum lam_eff) 2 = 0 ∧ Even (hcSum lam_eff - 4).valuation ∧
             canonicalDigit (hcSum lam_eff - 4) 1 = 0 ∧
             canonicalDigit (hcSum lam_eff - 4) 2 = 0))) ∨
         (‖hcSum lam_eff‖ = 1 / 16 ∧
           canonicalDigit (hcSum lam_eff) 1 = 1 ∧ canonicalDigit (hcSum lam_eff) 2 = 0) ∨
         (‖hcSum lam_eff‖ ≤ 1 / 32 ∧ Even (hcSum lam_eff).valuation ∧
           canonicalDigit (hcSum lam_eff) 1 = 1 ∧ canonicalDigit (hcSum lam_eff) 2 = 1))
        (Classical.propDecidable _) 2 0 := by
  by_cases h1 : hcSum (effectiveActivity lam nu htend) = 1
  · rw [natCard_twoPeriodicGpGM_of_hcSum_eq_one hG x₀ lam nu htend h0 h1]
    dsimp only
    rw [h1, norm_one]
    norm_num
  · rw [natCard_twoPeriodicGpGM_eq_twoPeriodicPointSet hG x₀ lam nu htend h0 h1,
      natCard_twoPeriodicPointSet_two]

/-- **Remark 4 (`arXiv:2207.04379v1`, §4.3, $p = 2$)**: unconditionally for every normalized
activity and discrete $2$-adic probability measure, there are either $0$ or $2$ infinite-volume
$2$-periodic GpGMs on a Cayley tree of order $2$. -/
theorem natCard_twoPeriodicGpGM_two_eq_zero_or_two {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsCayleyTree G 2) (x₀ : V) (lam nu : ℕ → ℚ_[2])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0)) (h0 : lam 0 * nu 0 = 1) :
    Nat.card {μ : PadicCylinderMeasure hG x₀ 2 // IsTwoPeriodicGpGM hG x₀ lam nu μ} = 0 ∨
      Nat.card {μ : PadicCylinderMeasure hG x₀ 2 // IsTwoPeriodicGpGM hG x₀ lam nu μ} = 2 := by
  rw [natCard_twoPeriodicGpGM_two hG x₀ lam nu htend h0]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Explicit positive non-vacuity witness for `IsTwoPeriodicGpGM`: on
`SimpleGraph.involutionCayleyTree (Fin 3)` over $\mathbb{Q}_2$ with the geometric $2$-adic
probability measure $\nu(i) = (1 - 2) 2^i$ and $\theta = 84$, there exists a genuine infinite-volume
`PadicCylinderMeasure` satisfying `IsTwoPeriodicGpGM` and `IsGeneralizedPadicGibbsMeasure`, and
there are exactly $2$ such $2$-periodic GpGMs. -/
theorem exists_twoPeriodicGpGM_involutionCayleyTree_two :
    let nu : ℕ → ℚ_[2] := fun i ↦ (1 - (2 : ℚ_[2])) * (2 : ℚ_[2]) ^ i
    let hG : IsCayleyTree (SimpleGraph.involutionCayleyTree (Fin 3)) 2 :=
      isCayleyTree_involutionCayleyTree (k := 2) (by decide)
    ∃ (lam : ℕ → ℚ_[2]) (μ : PadicCylinderMeasure hG 1 2),
      lam 0 * nu 0 = 1 ∧ IsPadicProbMeasure nu ∧
        IsTwoPeriodicGpGM hG 1 lam nu μ ∧
        IsGeneralizedPadicGibbsMeasure hG 1 lam nu μ ∧
        Nat.card {μ' : PadicCylinderMeasure hG 1 2 // IsTwoPeriodicGpGM hG 1 lam nu μ'} = 2 := by
  let nu : ℕ → ℚ_[2] := fun i ↦ (1 - (2 : ℚ_[2])) * (2 : ℚ_[2]) ^ i
  let hG : IsCayleyTree (SimpleGraph.involutionCayleyTree (Fin 3)) 2 :=
    isCayleyTree_involutionCayleyTree (k := 2) (by decide)
  have hnu : IsPadicProbMeasure nu :=
    (exists_consistent_finiteVolumeGibbs_involutionCayleyTree_two 2).choose_spec.choose_spec.1
  have h2_ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have h1m2_ne : 1 - (2 : ℚ_[2]) ≠ 0 := by norm_num
  let lam : ℕ → ℚ_[2]
    | 0 => (1 - (2 : ℚ_[2]))⁻¹
    | 1 => (84 : ℚ_[2]) / ((1 - (2 : ℚ_[2])) * 2)
    | _ + 2 => 0
  have h0 : lam 0 * nu 0 = 1 := by simp [lam, nu, h1m2_ne]
  have h1 : lam 1 * nu 1 = 84 := by simp only [lam, nu, pow_one]; field_simp [h1m2_ne, h2_ne]
  have hge2 : ∀ m : ℕ, lam (m + 2) * nu (m + 2) = 0 := fun m ↦ by simp [lam]
  have htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℚ_[2]))).congr' (Filter.eventually_cofinite.mpr
      (((Set.finite_singleton 0).union (Set.finite_singleton 1)).subset fun i hi ↦ by
        rcases i with _ | _ | m <;> simp [lam] at hi ⊢))
  have heff : effectiveActivity lam nu htend = ZeroAtInftyContinuousMap.single 0 84 := by
    ext i; rcases i with _ | m <;> simp [h1, hge2]
  have hne1 : hcSum (effectiveActivity lam nu htend) ≠ 1 := by
    rw [heff, hcSum_single]; norm_num
  have hcard : Nat.card {μ' : PadicCylinderMeasure hG 1 2 //
      IsTwoPeriodicGpGM hG 1 lam nu μ'} = 2 := by
    rw [natCard_twoPeriodicGpGM_eq_twoPeriodicPointSet hG 1 lam nu htend h0 hne1, heff]
    exact natCard_twoPeriodicPointSet_two_eightyFour_witness.2.2.2.2.2.2.2
  have hpos : 0 < Nat.card {μ' : PadicCylinderMeasure hG 1 2 //
      IsTwoPeriodicGpGM hG 1 lam nu μ'} := by rw [hcard]; decide
  obtain ⟨⟨μ, hμ⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨lam, μ, h0, hnu, hμ, hμ.isGeneralizedPadicGibbsMeasure, hcard⟩

end InfiniteVolumeGpGMTheorems

end Papers.arxiv_2207_04379
