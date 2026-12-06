module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Sibbertsen, Timm Lampert, Karsten
   Müller, Michael Taktikos, "Do algebraic numbers follow Khinchin's Law?", arXiv:2208.14359 (v1),
   https://arxiv.org/abs/2208.14359v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import PaperLib.Algebra.ContinuedFractions.QuadraticPeriodic
public import PaperLib.Algebra.GeneralisedGaussKuzmin.KhinchinLaw
public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Algebra.ContinuedFractions.Approximation
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation Speed, Unreachable Khinchin Speed (C3), and Continued-Fraction Bounds

Formalizes the Diophantine approximation-speed predicates, Conjecture C3, linear partial-quotient
bounds, Lévy error-bound refutation, and almost-everywhere vs deterministic speed results from
Sections 2, 4, and 6 of Sibbertsen, Lampert, Müller, and Taktikos (*Do algebraic numbers follow
Khinchin's Law?*, `arXiv:2208.14359v1`) under standard Lean axioms:

1. **Approximation-speed hierarchy & Legendre equivalence**: defines `LangClassicalSpeedAt`,
   `StrongKhinchinBoundedAwayAt`, Conjecture C3 (`UnreachableKhinchinSpeedAt`), the proposed cubic
   scale `proposedSpeedScale`, and the Lang--Trotter ratio `langTrotterRatio`. Proves automatic
   denominator divergence `tendsto_den_atTop_of_irrational_tendsto_div`, the implication chain
   `UnreachableKhinchinSpeedAt a → StrongKhinchinBoundedAwayAt a → LangClassicalSpeedAt a`,
   continued-fraction characterizations of `UnreachableKhinchinSpeedAt a` via
   `log q_k / (a_{k+1} + 2) → +∞`, `a_{k+1} / log q_k → 0`, and `langTrotterRatio a k → 0`, and
   the metric contrast showing Lebesgue-almost all `x ∈ [0, 1)` violate both
   `UnreachableKhinchinSpeedAt`, `StrongKhinchinBoundedAwayAt`, and `HasLinearPartialQuotientBound`.
2. **Linear partial-quotient bounds & refutation of Lévy's uniform error bound**: defines
   `HasLinearPartialQuotientBound` (`b_n < K n`), `HasBoundedArithmeticMeans`, complete-quotient
   remainders `completeQuotRem`, and prefix empirical frequencies `empiricalPrefixProb`. Proves that
   `HasLinearPartialQuotientBound a` implies `StrongKhinchinBoundedAwayAt a`,
   `LangClassicalSpeedAt a`, linear growth of partial-quotient arithmetic means, and refutation of
   Lévy's uniform `C * 0.7 ^ n` bound for both point-mass and prefix empirical distributions; also
   proves that superlinear growth of `log q_n` (in particular any linear arithmetic-progression
   subsequence of partial quotients) upgrades `HasLinearPartialQuotientBound a` to
   `UnreachableKhinchinSpeedAt a`.
3. **Continued-fraction tail bridge and quadratic irrationals**: proves exact partial quotients
   `partialQuotient_infEvalInt` and tail-recurrence uniqueness
   `eq_infEvalInt_zero_of_gaussBranch_rec` for `GenContFract.infEvalInt`, and derives
   `UnreachableKhinchinSpeedAt`, `StrongKhinchinBoundedAwayAt`, `LangClassicalSpeedAt`,
   `HasLinearPartialQuotientBound`, and `HasBoundedArithmeticMeans` for every quadratic irrational
   (`Real.IsQuadraticIrrational`), with a comprehensive witness at `√2` (while Hurwitz-type
   examples `Real.tanh (1 / m)` and `Real.exp 1` are proved in
   `Papers.arxiv_2208_14359.SpecialApproximationExamples`).

## Main declarations

- `LangClassicalSpeedAt`, `StrongKhinchinBoundedAwayAt`, `UnreachableKhinchinSpeedAt`,
  `proposedSpeedScale`, `langTrotterRatio`
- `tendsto_den_atTop_of_irrational_tendsto_div`,
  `UnreachableKhinchinSpeedAt.strongKhinchinBoundedAwayAt`,
  `StrongKhinchinBoundedAwayAt.langClassicalSpeedAt`,
  `tendsto_proposedSpeedScale_div_khinchinSpeed`,
  `unreachableKhinchinSpeedAt_of_proposedSpeedScale`,
  `unreachableKhinchinSpeedAt_iff_tendsto_log_den_div_partialQuotient`,
  `unreachableKhinchinSpeedAt_iff_tendsto_partialQuotient_div_log_den`,
  `unreachableKhinchinSpeedAt_iff_tendsto_langTrotterRatio`,
  `ae_not_strongKhinchinBoundedAwayAt`, `ae_not_unreachableKhinchinSpeedAt`,
  `ae_not_hasLinearPartialQuotientBound`, `theoremT3_khinchinApproximationSpeed`
- `HasLinearPartialQuotientBound`, `HasBoundedArithmeticMeans`,
  `HasLinearPartialQuotientBound.strongKhinchinBoundedAwayAt`,
  `hasLinearPartialQuotientBound_arithmetic_mean_lt`,
  `unreachableKhinchinSpeedAt_of_linear_growth_and_subseq`,
  `not_levy_error_bound_point_of_hasLinearPartialQuotientBound`,
  `not_levy_error_bound_empirical_of_hasLinearPartialQuotientBound`
- `partialQuotient_infEvalInt`, `eq_infEvalInt_zero_of_gaussBranch_rec`,
  `hasBoundedPartialQuotients_of_isQuadraticIrrational`,
  `unreachableKhinchinSpeedAt_of_isQuadraticIrrational`,
  `sqrt_two_approximationSpeed_witness`

## Source correspondence

- Section 2, items 7--8 (`arXiv:2208.14359v1`): `HasLinearPartialQuotientBound`,
  `HasBoundedArithmeticMeans`, `langTrotterRatio`,
  `not_levy_error_bound_point_of_hasLinearPartialQuotientBound`,
  `not_levy_error_bound_empirical_of_hasLinearPartialQuotientBound`.
- Section 4 (`arXiv:2208.14359v1`): `LangClassicalSpeedAt`, `StrongKhinchinBoundedAwayAt`,
  `StrongKhinchinBoundedAwayAt.langClassicalSpeedAt`,
  `strongKhinchinBoundedAwayAt_of_isQuadraticIrrational`.
- Section 6 (`arXiv:2208.14359v1`): Theorem T3 (`theoremT3_khinchinApproximationSpeed`,
  `ae_frequently_convergent_err_mul_sq_mul_log_lt`, `ae_not_strongKhinchinBoundedAwayAt`),
  Conjecture C3 (`UnreachableKhinchinSpeedAt`), `proposedSpeedScale`,
  `unreachableKhinchinSpeedAt_of_proposedSpeedScale`,
  `unreachableKhinchinSpeedAt_iff_tendsto_partialQuotient_div_log_den`,
  `unreachableKhinchinSpeedAt_of_isQuadraticIrrational`.

## Formalization Notes

See `README.md#formalization-notes`. In particular:
- `levy_unshifted_threshold_erratum_counterexample` constructs an explicit irrational
  `a = [0; 1, 1, 4, 1, 7, 1, …]` (`a_{2m+1} = 3m + 1`, `a_{2m+2} = 1`) with `K = 3 / 2`
  satisfying `a.partialQuotient m < K * (m + 1)` for all `m`, yet at every even index `2 * m`,
  `completeQuotRem a (2 * m) < 1 / (K * (2 * m + 1))` and
  `0 < empiricalPrefixProb a (2 * m) (1 / (K * (2 * m + 1)))` (with `= 1` at `m = 0`); replacing
  `1 / (K * (n + 1))` by `1 / (K * (n + 1) + 1)` repairs the refutation unconditionally for all
  `K > 0`.
- `HasLinearPartialQuotientBound` (`b_n < K n`) alone implies a linear upper bound on
  partial-quotient arithmetic means rather than bounded arithmetic means (witnessed by
  `Real.tanh 1` and `Real.exp 1` in `SpecialApproximationExamples.lean`).
-/

public section

open Filter GenContFract MeasureTheory Set Topology
open scoped Nat

namespace Papers.arxiv_2208_14359

/-! ### 1. Approximation-Speed Predicates, Automatic Denominator Divergence, and Hierarchy -/

/-- If `a : ℝ` is irrational and `A n / B n → a` with `0 < B n`, then `B n → +∞`. -/
theorem tendsto_den_atTop_of_irrational_tendsto_div {a : ℝ} (ha : Irrational a)
    {A : ℕ → ℤ} {B : ℕ → ℕ} (hB : ∀ n, 0 < B n)
    (hlim : Tendsto (fun n ↦ (A n : ℝ) / (B n : ℝ)) atTop (𝓝 a)) :
    Tendsto B atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  by_cases hM : M = 0
  · subst hM; exact ⟨0, fun n _ ↦ (hB n).le⟩
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM
  let K : ℤ := ⌈(M : ℝ) * (|a| + 1)⌉
  let S : Finset (ℤ × ℕ) := Finset.Icc (-K) K ×ˢ Finset.Icc 1 M
  have hK_nn : 0 ≤ K := Int.ceil_nonneg (by positivity)
  have hS_ne : S.Nonempty := ⟨(0, 1), Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨neg_nonpos.mpr hK_nn, hK_nn⟩,
      Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩⟩⟩
  let δ : ℝ := min 1 (S.inf' hS_ne fun pq ↦ |a - (pq.1 : ℝ) / (pq.2 : ℝ)|)
  have hS_pos : ∀ pq ∈ S, (0 : ℝ) < |a - (pq.1 : ℝ) / (pq.2 : ℝ)| := fun pq hpq ↦ by
    have hq_pos : 0 < pq.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpq).2).1
    refine abs_pos.mpr (sub_ne_zero.mpr ?_)
    simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
      ha.ne_rat ((pq.1 : ℚ) / (pq.2 : ℚ))
  have hδ : 0 < δ := lt_min zero_lt_one ((Finset.lt_inf'_iff hS_ne).mpr hS_pos)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  by_contra hlt
  have hBn_le : B n ≤ M := by omega
  have hdist : |a - (A n : ℝ) / (B n : ℝ)| < δ := by
    simpa [Real.dist_eq, abs_sub_comm] using hN n hn
  have hlt1 : |a - (A n : ℝ) / (B n : ℝ)| < 1 := hdist.trans_le (min_le_left _ _)
  have hBn_pos : (0 : ℝ) < B n := Nat.cast_pos.mpr (hB n)
  have hAn_abs : |(A n : ℝ)| ≤ (M : ℝ) * (|a| + 1) := by
    have hdiv : |(A n : ℝ) / (B n : ℝ)| ≤ |a| + 1 := by
      have := abs_sub_abs_le_abs_sub ((A n : ℝ) / (B n : ℝ)) a
      rw [abs_sub_comm] at hlt1; linarith
    rw [abs_div, abs_of_pos hBn_pos, div_le_iff₀ hBn_pos] at hdiv
    have hBnM : (B n : ℝ) ≤ M := Nat.cast_le.mpr hBn_le
    exact calc |(A n : ℝ)| ≤ (|a| + 1) * (B n : ℝ) := hdiv
      _ ≤ (|a| + 1) * (M : ℝ) := mul_le_mul_of_nonneg_left hBnM (by positivity)
      _ = (M : ℝ) * (|a| + 1) := mul_comm _ _
  have hAn_K : A n ∈ Finset.Icc (-K) K := by
    obtain ⟨h1, h2⟩ := abs_le.mp (hAn_abs.trans (Int.le_ceil _))
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hmem : (A n, B n) ∈ S :=
    Finset.mem_product.mpr ⟨hAn_K, Finset.mem_Icc.mpr ⟨hB n, hBn_le⟩⟩
  have hge : δ ≤ |a - (A n : ℝ) / (B n : ℝ)| :=
    (min_le_right _ _).trans (Finset.inf'_le (f := fun pq : ℤ × ℕ ↦
      |a - (pq.1 : ℝ) / (pq.2 : ℝ)|) hmem)
  linarith

/-- Lang's classical approximation-speed property at `a : ℝ`: for every rational sequence
`A n / B n → a` (`0 < B n`, `B n → ∞`) and every `ε > 0`, `|a - A n / B n| * B n ^ 2 *
(log (B n)) ^ (1 + ε)` is eventually bounded away from `0`. -/
def LangClassicalSpeedAt (a : ℝ) : Prop :=
  ∀ (A : ℕ → ℤ) (B : ℕ → ℕ), (∀ n, 0 < B n) → Tendsto B atTop atTop →
    Tendsto (fun n ↦ (A n : ℝ) / (B n : ℝ)) atTop (𝓝 a) →
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c ≤ |a - (A n : ℝ) / (B n : ℝ)| * (B n : ℝ) ^ 2 * (Real.log (B n : ℝ)) ^ (1 + ε)

theorem langClassicalSpeedAt_def (a : ℝ) :
    LangClassicalSpeedAt a =
      (∀ (A : ℕ → ℤ) (B : ℕ → ℕ), (∀ n, 0 < B n) → Tendsto B atTop atTop →
        Tendsto (fun n ↦ (A n : ℝ) / (B n : ℝ)) atTop (𝓝 a) →
        ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
          c ≤ |a - (A n : ℝ) / (B n : ℝ)| * (B n : ℝ) ^ 2 *
            (Real.log (B n : ℝ)) ^ (1 + ε)) := by rfl

theorem langClassicalSpeedAt_iff (a : ℝ) :
    LangClassicalSpeedAt a ↔
      ∀ (A : ℕ → ℤ) (B : ℕ → ℕ), (∀ n, 0 < B n) → Tendsto B atTop atTop →
        Tendsto (fun n ↦ (A n : ℝ) / (B n : ℝ)) atTop (𝓝 a) →
        ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
          c ≤ |a - (A n : ℝ) / (B n : ℝ)| * (B n : ℝ) ^ 2 *
            (Real.log (B n : ℝ)) ^ (1 + ε) := by rfl

/-- For irrational `a`, `Tendsto B atTop atTop` is automatic in `LangClassicalSpeedAt a`. -/
theorem langClassicalSpeedAt_iff_of_irrational {a : ℝ} (ha : Irrational a) :
    LangClassicalSpeedAt a ↔
      ∀ (A : ℕ → ℤ) (B : ℕ → ℕ), (∀ n, 0 < B n) →
        Tendsto (fun n ↦ (A n : ℝ) / (B n : ℝ)) atTop (𝓝 a) →
        ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
          c ≤ |a - (A n : ℝ) / (B n : ℝ)| * (B n : ℝ) ^ 2 *
            (Real.log (B n : ℝ)) ^ (1 + ε) :=
  ⟨fun h A B hB hlim ε hε ↦
      h A B hB (tendsto_den_atTop_of_irrational_tendsto_div ha hB hlim) hlim ε hε,
    fun h A B hB _ hlim ε hε ↦ h A B hB hlim ε hε⟩

/-- Every real number satisfying `LangClassicalSpeedAt` is irrational. -/
theorem LangClassicalSpeedAt.irrational {a : ℝ} (h : LangClassicalSpeedAt a) : Irrational a := by
  rintro ⟨r, rfl⟩
  let A : ℕ → ℤ := fun n ↦ (n + 1 : ℕ) * r.num
  let B : ℕ → ℕ := fun n ↦ (n + 1) * r.den
  have hB : ∀ n, 0 < B n := fun n ↦ Nat.mul_pos (Nat.succ_pos n) r.pos
  have hB_top : Tendsto B atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right (n + 1) r.pos) (tendsto_add_atTop_nat 1)
  have hdiv_eq : ∀ n, (A n : ℝ) / (B n : ℝ) = (r : ℝ) := fun n ↦ by
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hd : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    simp only [A, B, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, Rat.cast_def]
    field_simp [hn, hd]
  obtain ⟨c, hc, hev⟩ := h A B hB hB_top
    (Tendsto.congr (fun n ↦ (hdiv_eq n).symm) tendsto_const_nhds) 1 zero_lt_one
  obtain ⟨n, hn⟩ := hev.exists
  rw [hdiv_eq n, sub_self, abs_zero, zero_mul, zero_mul] at hn; linarith

/-- Strong Khinchin bounded-away speed at `a : ℝ`: for every rational sequence `A n / B n → a`
(`0 < B n`), `|a - A n / B n| * B n ^ 2 * log (B n)` is eventually bounded below by some `c > 0`.
-/
def StrongKhinchinBoundedAwayAt (a : ℝ) : Prop :=
  ∀ (A : ℕ → ℤ) (B : ℕ → ℕ), (∀ n, 0 < B n) →
    Tendsto (fun n ↦ (A n : ℝ) / (B n : ℝ)) atTop (𝓝 a) → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c ≤ |a - (A n : ℝ) / (B n : ℝ)| * (B n : ℝ) ^ 2 * Real.log (B n : ℝ)

theorem strongKhinchinBoundedAwayAt_def (a : ℝ) :
    StrongKhinchinBoundedAwayAt a =
      (∀ (A : ℕ → ℤ) (B : ℕ → ℕ), (∀ n, 0 < B n) →
        Tendsto (fun n ↦ (A n : ℝ) / (B n : ℝ)) atTop (𝓝 a) → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
          c ≤ |a - (A n : ℝ) / (B n : ℝ)| * (B n : ℝ) ^ 2 * Real.log (B n : ℝ)) := by rfl

theorem strongKhinchinBoundedAwayAt_iff (a : ℝ) :
    StrongKhinchinBoundedAwayAt a ↔
      ∀ (A : ℕ → ℤ) (B : ℕ → ℕ), (∀ n, 0 < B n) →
        Tendsto (fun n ↦ (A n : ℝ) / (B n : ℝ)) atTop (𝓝 a) → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
          c ≤ |a - (A n : ℝ) / (B n : ℝ)| * (B n : ℝ) ^ 2 * Real.log (B n : ℝ) := by rfl

/-- Every real number satisfying `StrongKhinchinBoundedAwayAt` is irrational. -/
theorem StrongKhinchinBoundedAwayAt.irrational {a : ℝ} (h : StrongKhinchinBoundedAwayAt a) :
    Irrational a := by
  rintro ⟨r, rfl⟩
  obtain ⟨c, hc, hev⟩ := h (fun _ ↦ r.num) (fun _ ↦ r.den) (fun _ ↦ r.pos)
    (by simp [Rat.cast_def])
  obtain ⟨n, hn⟩ := hev.exists
  rw [← Rat.cast_def, sub_self, abs_zero, zero_mul, zero_mul] at hn; linarith

/-- `StrongKhinchinBoundedAwayAt a` implies `LangClassicalSpeedAt a`. -/
theorem StrongKhinchinBoundedAwayAt.langClassicalSpeedAt {a : ℝ}
    (h : StrongKhinchinBoundedAwayAt a) : LangClassicalSpeedAt a := by
  intro A B hB hB_top hlim ε hε
  obtain ⟨c, hc, hev⟩ := h A B hB hlim
  refine ⟨c, hc, ?_⟩
  have hev_exp : ∀ᶠ n in atTop, Real.exp 1 ≤ (B n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hB_top).eventually_ge_atTop (Real.exp 1)
  filter_upwards [hev, hev_exp] with n hn hBn
  have hlog_ge : 1 ≤ Real.log (B n : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hBn
  have hrpow : Real.log (B n : ℝ) ≤ (Real.log (B n : ℝ)) ^ (1 + ε) := by
    calc Real.log (B n : ℝ) = (Real.log (B n : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (Real.log (B n : ℝ)) ^ (1 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hlog_ge (by linarith)
  exact hn.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))

/-- **Conjecture C3** (`UnreachableKhinchinSpeedAt`): for every rational sequence `A n / B n → a`
with `0 < B n`, `|a - A n / B n| * B n ^ 2 * log (B n)` diverges to `+∞`. -/
def UnreachableKhinchinSpeedAt (a : ℝ) : Prop :=
  ∀ (A : ℕ → ℤ) (B : ℕ → ℕ), (∀ n, 0 < B n) →
    Tendsto (fun n ↦ (A n : ℝ) / (B n : ℝ)) atTop (𝓝 a) →
    Tendsto (fun n ↦ |a - (A n : ℝ) / (B n : ℝ)| * (B n : ℝ) ^ 2 * Real.log (B n : ℝ))
      atTop atTop

theorem unreachableKhinchinSpeedAt_def (a : ℝ) :
    UnreachableKhinchinSpeedAt a =
      (∀ (A : ℕ → ℤ) (B : ℕ → ℕ), (∀ n, 0 < B n) →
        Tendsto (fun n ↦ (A n : ℝ) / (B n : ℝ)) atTop (𝓝 a) →
        Tendsto (fun n ↦ |a - (A n : ℝ) / (B n : ℝ)| * (B n : ℝ) ^ 2 * Real.log (B n : ℝ))
          atTop atTop) := by rfl

theorem unreachableKhinchinSpeedAt_iff (a : ℝ) :
    UnreachableKhinchinSpeedAt a ↔
      ∀ (A : ℕ → ℤ) (B : ℕ → ℕ), (∀ n, 0 < B n) →
        Tendsto (fun n ↦ (A n : ℝ) / (B n : ℝ)) atTop (𝓝 a) →
        Tendsto (fun n ↦ |a - (A n : ℝ) / (B n : ℝ)| * (B n : ℝ) ^ 2 * Real.log (B n : ℝ))
          atTop atTop := by rfl

/-- Every real number satisfying `UnreachableKhinchinSpeedAt` is irrational. -/
theorem UnreachableKhinchinSpeedAt.irrational {a : ℝ} (h : UnreachableKhinchinSpeedAt a) :
    Irrational a := by
  rintro ⟨r, rfl⟩
  have htop := h (fun _ ↦ r.num) (fun _ ↦ r.den) (fun _ ↦ r.pos) (by simp [Rat.cast_def])
  obtain ⟨n, hn⟩ := (htop.eventually_ge_atTop 1).exists
  rw [← Rat.cast_def, sub_self, abs_zero, zero_mul, zero_mul] at hn; linarith

/-- `UnreachableKhinchinSpeedAt a` implies `StrongKhinchinBoundedAwayAt a`. -/
theorem UnreachableKhinchinSpeedAt.strongKhinchinBoundedAwayAt {a : ℝ}
    (h : UnreachableKhinchinSpeedAt a) : StrongKhinchinBoundedAwayAt a :=
  fun A B hB hlim ↦ ⟨1, zero_lt_one, (h A B hB hlim).eventually_ge_atTop 1⟩

/-- `UnreachableKhinchinSpeedAt a` implies `LangClassicalSpeedAt a`. -/
theorem UnreachableKhinchinSpeedAt.langClassicalSpeedAt {a : ℝ}
    (h : UnreachableKhinchinSpeedAt a) : LangClassicalSpeedAt a :=
  h.strongKhinchinBoundedAwayAt.langClassicalSpeedAt

/-- Proposed cubic-irrational approximation speed scale `B ^ 2 * √(log B) / log (log B)`. -/
noncomputable def proposedSpeedScale (B : ℕ) : ℝ :=
  (B : ℝ) ^ 2 * (Real.sqrt (Real.log (B : ℝ)) / Real.log (Real.log (B : ℝ)))

theorem proposedSpeedScale_def (B : ℕ) :
    proposedSpeedScale B =
      (B : ℝ) ^ 2 * (Real.sqrt (Real.log (B : ℝ)) / Real.log (Real.log (B : ℝ))) := by rfl

private lemma tendsto_sqrt_log_mul_log_log_atTop :
    Tendsto (fun B : ℕ ↦ Real.sqrt (Real.log (B : ℝ)) * Real.log (Real.log (B : ℝ)))
      atTop atTop := by
  have hlog : Tendsto (fun B : ℕ ↦ Real.log (B : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun B : ℕ ↦ Real.log (Real.log (B : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  rw [tendsto_atTop_atTop]
  intro M
  have hev1 : ∀ᶠ B : ℕ in atTop, (max M 1) ^ 2 ≤ Real.log (B : ℝ) :=
    hlog.eventually_ge_atTop ((max M 1) ^ 2)
  have hev2 : ∀ᶠ B : ℕ in atTop, 1 ≤ Real.log (Real.log (B : ℝ)) :=
    hloglog.eventually_ge_atTop 1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev1.and hev2)
  refine ⟨N, fun B hBN ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN B hBN
  have hsqrt : max M 1 ≤ Real.sqrt (Real.log (B : ℝ)) :=
    Real.le_sqrt_of_sq_le h1
  have hm1 : M ≤ max M 1 := le_max_left M 1
  have hm_pos : 0 ≤ max M 1 := le_trans zero_le_one (le_max_right M 1)
  nlinarith

private lemma eventually_khinchinSpeed_div_proposedSpeedScale_eq :
    ∀ᶠ B : ℕ in atTop,
      Real.exp (Real.exp 1) < (B : ℝ) ∧
        0 < proposedSpeedScale B ∧
        ((B : ℝ) ^ 2 * Real.log (B : ℝ)) / proposedSpeedScale B =
          Real.sqrt (Real.log (B : ℝ)) * Real.log (Real.log (B : ℝ)) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (Real.exp (Real.exp 1))]
    with B hB
  have hB_pos : (0 : ℝ) < B := (Real.exp_pos _).trans hB
  have hlogB_gt : Real.exp 1 < Real.log (B : ℝ) := by rwa [Real.lt_log_iff_exp_lt hB_pos]
  have hlogB_pos : 0 < Real.log (B : ℝ) := (Real.exp_pos 1).trans hlogB_gt
  have hloglog_gt : 1 < Real.log (Real.log (B : ℝ)) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hlogB_gt
  have hsqrt_pos : 0 < Real.sqrt (Real.log (B : ℝ)) := Real.sqrt_pos.mpr hlogB_pos
  have hps_pos : 0 < proposedSpeedScale B := by
    unfold proposedSpeedScale; exact mul_pos (pow_pos hB_pos 2) (div_pos hsqrt_pos (by linarith))
  refine ⟨hB, hps_pos, ?_⟩
  have hsq : Real.sqrt (Real.log (B : ℝ)) ^ 2 = Real.log (B : ℝ) :=
    Real.sq_sqrt hlogB_pos.le
  rw [proposedSpeedScale_def]
  field_simp [hB_pos.ne', hsqrt_pos.ne', (by linarith : Real.log (Real.log (B : ℝ)) ≠ 0)]
  rw [hsq]

/-- The proposed cubic speed `B ^ 2 * √(log B) / log (log B)` is strictly slower than Khinchin's
speed `B ^ 2 * log B`: their ratio tends to `0`. -/
theorem tendsto_proposedSpeedScale_div_khinchinSpeed :
    Tendsto (fun B : ℕ ↦ proposedSpeedScale B / ((B : ℝ) ^ 2 * Real.log (B : ℝ)))
      atTop (𝓝 0) := by
  refine (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
    tendsto_sqrt_log_mul_log_log_atTop).congr' ?_
  filter_upwards [eventually_khinchinSpeed_div_proposedSpeedScale_eq] with B ⟨_, _, hdiv⟩
  rw [← hdiv, one_div_div]

/-- Any real number satisfying a positive lower bound with respect to `proposedSpeedScale`
automatically satisfies Conjecture C3 (`UnreachableKhinchinSpeedAt a`). -/
theorem unreachableKhinchinSpeedAt_of_proposedSpeedScale {a : ℝ}
    (h : ∀ (A : ℕ → ℤ) (B : ℕ → ℕ), (∀ n, 0 < B n) →
      Tendsto (fun n ↦ (A n : ℝ) / (B n : ℝ)) atTop (𝓝 a) → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
        c ≤ |a - (A n : ℝ) / (B n : ℝ)| * proposedSpeedScale (B n)) :
    UnreachableKhinchinSpeedAt a := by
  have ha : Irrational a := by
    rintro ⟨r, rfl⟩
    obtain ⟨c, hc, hev⟩ := h (fun _ ↦ r.num) (fun _ ↦ r.den) (fun _ ↦ r.pos)
      (by simp [Rat.cast_def])
    obtain ⟨n, hn⟩ := hev.exists
    rw [← Rat.cast_def, sub_self, abs_zero, zero_mul] at hn; linarith
  intro A B hB hlim
  have hB_top : Tendsto B atTop atTop := tendsto_den_atTop_of_irrational_tendsto_div ha hB hlim
  obtain ⟨c, hc, hev_c⟩ := h A B hB hlim
  have hratio_top : Tendsto
      (fun n ↦ c * (((B n : ℝ) ^ 2 * Real.log (B n : ℝ)) / proposedSpeedScale (B n)))
      atTop atTop := by
    refine ((tendsto_sqrt_log_mul_log_log_atTop.comp hB_top).congr' ?_).const_mul_atTop hc
    filter_upwards [hB_top.eventually eventually_khinchinSpeed_div_proposedSpeedScale_eq]
      with n ⟨_, _, hdiv⟩
    exact hdiv.symm
  refine tendsto_atTop_mono' atTop ?_ hratio_top
  filter_upwards [hev_c, hB_top.eventually eventually_khinchinSpeed_div_proposedSpeedScale_eq]
    with n hn ⟨_, hps_pos, _⟩
  have hnn : 0 ≤ ((B n : ℝ) ^ 2 * Real.log (B n : ℝ)) / proposedSpeedScale (B n) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast hB n))) hps_pos.le
  calc c * (((B n : ℝ) ^ 2 * Real.log (B n : ℝ)) / proposedSpeedScale (B n))
      ≤ (|a - (A n : ℝ) / (B n : ℝ)| * proposedSpeedScale (B n)) *
          (((B n : ℝ) ^ 2 * Real.log (B n : ℝ)) / proposedSpeedScale (B n)) :=
        mul_le_mul_of_nonneg_right hn hnn
    _ = |a - (A n : ℝ) / (B n : ℝ)| * (B n : ℝ) ^ 2 * Real.log (B n : ℝ) := by
        field_simp [hps_pos.ne']

/-- Lang--Trotter convergent ratio `r_n(a) = B_{n+1} / (B_n * log B_n)`. -/
noncomputable def langTrotterRatio (a : ℝ) (n : ℕ) : ℝ :=
  ((a.convergent (n + 1)).den : ℝ) /
    (((a.convergent n).den : ℝ) * Real.log ((a.convergent n).den : ℝ))

theorem langTrotterRatio_def (a : ℝ) (n : ℕ) :
    langTrotterRatio a n =
      ((a.convergent (n + 1)).den : ℝ) /
        (((a.convergent n).den : ℝ) * Real.log ((a.convergent n).den : ℝ)) := by rfl

/-! ### 2. Legendre Reduction and Continued-Fraction Characterization of C3 -/

private lemma ratCast_div_den_le {A : ℤ} {B : ℕ} (hB : 0 < B) :
    ((A : ℚ) / (B : ℚ)).den ≤ B := by
  have hdvd : (((A : ℚ) / (B : ℚ)).den : ℤ) ∣ (B : ℤ) := by
    rw [← Int.cast_natCast B, Rat.intCast_div_eq_divInt]; exact Rat.den_dvd A (B : ℤ)
  exact_mod_cast Int.le_of_dvd (Int.natCast_pos.mpr hB) hdvd

private lemma tendsto_convergent_of_irrational {a : ℝ} (ha : Irrational a) :
    Tendsto (fun k ↦ (a.convergent k : ℝ)) atTop (𝓝 a) := by
  refine (tendsto_iff_norm_sub_tendsto_zero).mpr ?_
  have hden : Tendsto (fun k ↦ ((a.convergent k).den : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Real.tendsto_den_convergent ha)
  have hg : Tendsto (fun k ↦ 1 / ((a.convergent k).den : ℝ)) atTop (𝓝 0) := by
    have heq : (fun k ↦ 1 / ((a.convergent k).den : ℝ)) =
        (fun x : ℝ ↦ x⁻¹) ∘ (fun k ↦ ((a.convergent k).den : ℝ)) := by ext k; simp [one_div]
    rw [heq]; exact tendsto_inv_atTop_zero.comp hden
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hg
  rw [Real.norm_eq_abs, abs_sub_comm]
  have h1 : (1 : ℝ) ≤ (a.convergent (k + 1)).den := by exact_mod_cast (a.convergent (k + 1)).pos
  have hq : (0 : ℝ) < (a.convergent k).den := Nat.cast_pos.mpr (a.convergent k).pos
  exact (Real.abs_sub_convergent_le a k).trans
    (one_div_le_one_div_of_le hq (le_mul_of_one_le_right hq.le h1))

private lemma tendsto_log_den_convergent {a : ℝ} (ha : Irrational a) :
    Tendsto (fun k ↦ Real.log ((a.convergent k).den : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Real.tendsto_den_convergent ha))

private lemma eventually_two_le_den_convergent {a : ℝ} (ha : Irrational a) :
    ∀ᶠ k in atTop, 2 ≤ (a.convergent k).den :=
  (Real.tendsto_den_convergent ha).eventually_ge_atTop 2

private lemma eventually_log_den_convergent_pos {a : ℝ} (ha : Irrational a) :
    ∀ᶠ k in atTop, 0 < Real.log ((a.convergent k).den : ℝ) :=
  (eventually_two_le_den_convergent ha).mono fun _ hk ↦
    Real.log_pos (by exact_mod_cast (by omega : 1 < _))

private lemma eventually_speed_ge_min_of_irrational {a : ℝ} (ha : Irrational a)
    {K : ℕ} {c : ℝ}
    (hK : ∀ k ≥ K, 2 ≤ (a.convergent k).den ∧
      c ≤ Real.log ((a.convergent k).den : ℝ) / ((a.partialQuotient k : ℝ) + 2))
    {A : ℕ → ℤ} {B : ℕ → ℕ} (hB : ∀ n, 0 < B n)
    (hlim : Tendsto (fun n ↦ (A n : ℝ) / (B n : ℝ)) atTop (𝓝 a)) :
    ∀ᶠ n in atTop,
      min c (Real.log (B n : ℝ) / 2) ≤
        |a - (A n : ℝ) / (B n : ℝ)| * (B n : ℝ) ^ 2 * Real.log (B n : ℝ) := by
  have hB_top : Tendsto B atTop atTop := tendsto_den_atTop_of_irrational_tendsto_div ha hB hlim
  have hev_B2 : ∀ᶠ n in atTop, 2 ≤ B n := hB_top.eventually_ge_atTop 2
  let δ : ℝ := if hK0 : K = 0 then 1 else
    (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK0)
      fun k ↦ |a - (a.convergent k : ℝ)|
  have hδ : 0 < δ := by
    dsimp [δ]; split_ifs with hK0
    · exact zero_lt_one
    · exact (Finset.lt_inf'_iff _).mpr fun k _ ↦
        abs_pos.mpr (sub_ne_zero.mpr (ha.ne_rat (a.convergent k)))
  have hev_close : ∀ᶠ n in atTop, |a - (A n : ℝ) / (B n : ℝ)| < δ := by
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim δ hδ)] with n hn
    simpa [Real.dist_eq, abs_sub_comm] using hn
  filter_upwards [hev_B2, hev_close] with n hB2 hclose
  let r : ℚ := (A n : ℚ) / (B n : ℚ)
  have hr_cast : (r : ℝ) = (A n : ℝ) / (B n : ℝ) := by
    simp [r, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  have hr_den_le : r.den ≤ B n := ratCast_div_den_le (hB n)
  have hr_den_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  have hB_pos : (0 : ℝ) < B n := Nat.cast_pos.mpr (hB n)
  have hlogB_pos : 0 < Real.log (B n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < B n))
  by_cases hleg : |a - (r : ℝ)| < 1 / (2 * (r.den : ℝ) ^ 2)
  · obtain ⟨k, hk_eq⟩ := Real.exists_rat_eq_convergent hleg
    have hk_ge : K ≤ k := by
      by_contra hk_lt
      have hδ_le : δ ≤ |a - (a.convergent k : ℝ)| := by
        dsimp [δ]; split_ifs with hK0
        · omega
        · exact Finset.inf'_le (f := fun j ↦ |a - (a.convergent j : ℝ)|)
            (Finset.mem_range.mpr (Nat.lt_of_not_le hk_lt))
      rw [← hr_cast, hk_eq] at hclose; linarith
    obtain ⟨hqk2, hqk_c⟩ := hK k hk_ge
    have hqk_le_B : (a.convergent k).den ≤ B n := by rw [← hk_eq]; exact hr_den_le
    have hqk_pos : (0 : ℝ) < (a.convergent k).den := Nat.cast_pos.mpr (a.convergent k).pos
    have hlog_qk_pos : 0 < Real.log ((a.convergent k).den : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < (a.convergent k).den))
    have hlog_le : Real.log ((a.convergent k).den : ℝ) ≤ Real.log (B n : ℝ) :=
      Real.log_le_log hqk_pos (by exact_mod_cast hqk_le_B)
    have hsq_le : ((a.convergent k).den : ℝ) ^ 2 ≤ (B n : ℝ) ^ 2 :=
      pow_le_pow_left₀ hqk_pos.le (by exact_mod_cast hqk_le_B) 2
    have hlower := ha.one_div_partialQuotient_add_two_mul_sq_lt_abs_sub_convergent k
    have hprod_ge :
        Real.log ((a.convergent k).den : ℝ) / ((a.partialQuotient k : ℝ) + 2) ≤
          |a - (a.convergent k : ℝ)| * ((a.convergent k).den : ℝ) ^ 2 *
            Real.log ((a.convergent k).den : ℝ) := by
      have ha2_pos : (0 : ℝ) < (a.partialQuotient k : ℝ) + 2 := by positivity
      calc Real.log ((a.convergent k).den : ℝ) / ((a.partialQuotient k : ℝ) + 2)
          = (1 / (((a.partialQuotient k : ℝ) + 2) * ((a.convergent k).den : ℝ) ^ 2)) *
              ((a.convergent k).den : ℝ) ^ 2 * Real.log ((a.convergent k).den : ℝ) := by
            field_simp [ha2_pos.ne', hqk_pos.ne']
        _ ≤ |a - (a.convergent k : ℝ)| * ((a.convergent k).den : ℝ) ^ 2 *
              Real.log ((a.convergent k).den : ℝ) := by
            gcongr
    refine (min_le_left _ _).trans (hqk_c.trans (hprod_ge.trans ?_))
    rw [← hr_cast, hk_eq]
    gcongr
  · have hfar : 1 / (2 * (r.den : ℝ) ^ 2) ≤ |a - (r : ℝ)| := le_of_not_gt hleg
    have hsq_le : (r.den : ℝ) ^ 2 ≤ (B n : ℝ) ^ 2 :=
      pow_le_pow_left₀ hr_den_pos.le (by exact_mod_cast hr_den_le) 2
    have hfarB : 1 / (2 * (B n : ℝ) ^ 2) ≤ |a - (A n : ℝ) / (B n : ℝ)| := by
      rw [← hr_cast]; exact (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans hfar
    refine (min_le_right _ _).trans ?_
    calc Real.log (B n : ℝ) / 2
        = (1 / (2 * (B n : ℝ) ^ 2)) * (B n : ℝ) ^ 2 * Real.log (B n : ℝ) := by
          field_simp [hB_pos.ne']
      _ ≤ |a - (A n : ℝ) / (B n : ℝ)| * (B n : ℝ) ^ 2 * Real.log (B n : ℝ) := by gcongr

/-- **Exact continued-fraction characterization of Conjecture C3**:
`UnreachableKhinchinSpeedAt a` holds iff `a` is irrational and
`log q_k / (a_{k+1} + 2) → +∞`. -/
theorem unreachableKhinchinSpeedAt_iff_tendsto_log_den_div_partialQuotient (a : ℝ) :
    UnreachableKhinchinSpeedAt a ↔
      Irrational a ∧
        Tendsto (fun k ↦ Real.log ((a.convergent k).den : ℝ) / ((a.partialQuotient k : ℝ) + 2))
          atTop atTop := by
  constructor
  · intro h
    have ha : Irrational a := h.irrational
    refine ⟨ha, ?_⟩
    have hconv := h (fun k ↦ (a.convergent k).num) (fun k ↦ (a.convergent k).den)
      (fun k ↦ (a.convergent k).pos) (by
        simpa [Rat.cast_def] using tendsto_convergent_of_irrational ha)
    rw [tendsto_atTop_atTop] at hconv ⊢
    intro M
    obtain ⟨N₁, hN₁⟩ := hconv (3 * max M 0)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (eventually_log_den_convergent_pos ha)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have h1 := hN₁ k (le_trans (le_max_left _ _) hk)
    rw [← Rat.cast_def] at h1
    have hlog_pos : 0 < Real.log ((a.convergent k).den : ℝ) :=
      hN₂ k (le_trans (le_max_right _ _) hk)
    have hupper := ha.abs_sub_convergent_le_one_div_partialQuotient_mul_sq k
    have ha1 : (1 : ℝ) ≤ (a.partialQuotient k : ℝ) := by
      exact_mod_cast ha.one_le_partialQuotient k
    have ha_pos : (0 : ℝ) < (a.partialQuotient k : ℝ) := zero_lt_one.trans_le ha1
    have hqk_pos : (0 : ℝ) < (a.convergent k).den := Nat.cast_pos.mpr (a.convergent k).pos
    have hle1 : |a - (a.convergent k : ℝ)| * ((a.convergent k).den : ℝ) ^ 2 *
          Real.log ((a.convergent k).den : ℝ) ≤
        Real.log ((a.convergent k).den : ℝ) / (a.partialQuotient k : ℝ) := by
      calc |a - (a.convergent k : ℝ)| * ((a.convergent k).den : ℝ) ^ 2 *
            Real.log ((a.convergent k).den : ℝ)
          ≤ (1 / ((a.partialQuotient k : ℝ) * ((a.convergent k).den : ℝ) ^ 2)) *
              ((a.convergent k).den : ℝ) ^ 2 * Real.log ((a.convergent k).den : ℝ) := by gcongr
        _ = Real.log ((a.convergent k).den : ℝ) / (a.partialQuotient k : ℝ) := by
            field_simp [ha_pos.ne', hqk_pos.ne']
    have hdiv_ge : 3 * max M 0 ≤ Real.log ((a.convergent k).den : ℝ) / (a.partialQuotient k : ℝ) :=
      h1.trans hle1
    have hratio : Real.log ((a.convergent k).den : ℝ) / (3 * (a.partialQuotient k : ℝ)) ≤
        Real.log ((a.convergent k).den : ℝ) / ((a.partialQuotient k : ℝ) + 2) :=
      div_le_div_of_nonneg_left hlog_pos.le (by positivity) (by linarith)
    calc M ≤ max M 0 := le_max_left M 0
      _ = (3 * max M 0) / 3 := by ring
      _ ≤ (Real.log ((a.convergent k).den : ℝ) / (a.partialQuotient k : ℝ)) / 3 := by gcongr
      _ = Real.log ((a.convergent k).den : ℝ) / (3 * (a.partialQuotient k : ℝ)) := by ring
      _ ≤ Real.log ((a.convergent k).den : ℝ) / ((a.partialQuotient k : ℝ) + 2) := hratio
  · rintro ⟨ha, hdiv⟩ A B hB hlim
    rw [tendsto_atTop_atTop]
    intro M
    have hB_top : Tendsto B atTop atTop := tendsto_den_atTop_of_irrational_tendsto_div ha hB hlim
    let M' : ℝ := max M 1
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      ((eventually_two_le_den_convergent ha).and (hdiv.eventually_ge_atTop M'))
    have hev := eventually_speed_ge_min_of_irrational ha hK hB hlim
    have hev_logB : ∀ᶠ n in atTop, 2 * M' ≤ Real.log (B n : ℝ) :=
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hB_top)).eventually_ge_atTop
        (2 * M')
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and hev_logB)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hmin, hlogB⟩ := hN n hn
    exact (le_max_left M 1).trans ((le_min le_rfl (by linarith)).trans hmin)

/-- **Partial-quotient ratio characterization of Conjecture C3**:
`UnreachableKhinchinSpeedAt a` holds iff `a` is irrational and `a_{k+1} / log q_k → 0`. -/
theorem unreachableKhinchinSpeedAt_iff_tendsto_partialQuotient_div_log_den (a : ℝ) :
    UnreachableKhinchinSpeedAt a ↔
      Irrational a ∧
        Tendsto (fun k ↦ (a.partialQuotient k : ℝ) / Real.log ((a.convergent k).den : ℝ))
          atTop (𝓝 0) := by
  rw [unreachableKhinchinSpeedAt_iff_tendsto_log_den_div_partialQuotient]
  constructor
  · rintro ⟨ha, hdiv⟩
    refine ⟨ha, ?_⟩
    have hinv : Tendsto (fun k ↦ ((a.partialQuotient k : ℝ) + 2) /
        Real.log ((a.convergent k).den : ℝ)) atTop (𝓝 0) := by
      have heq : (fun k ↦ ((a.partialQuotient k : ℝ) + 2) / Real.log ((a.convergent k).den : ℝ)) =
          (fun x : ℝ ↦ x⁻¹) ∘ (fun k ↦
            Real.log ((a.convergent k).den : ℝ) / ((a.partialQuotient k : ℝ) + 2)) := by
        ext k; simp [inv_div]
      rw [heq]; exact tendsto_inv_atTop_zero.comp hdiv
    refine squeeze_zero' (Eventually.of_forall fun k ↦ div_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (a.convergent k).pos))) ?_ hinv
    filter_upwards [eventually_log_den_convergent_pos ha] with k hlog
    exact div_le_div_of_nonneg_right (by linarith) hlog.le
  · rintro ⟨ha, hzero⟩
    refine ⟨ha, ?_⟩
    have hsum : Tendsto (fun k ↦ ((a.partialQuotient k : ℝ) + 2) /
        Real.log ((a.convergent k).den : ℝ)) atTop (𝓝 0) := by
      simpa [add_div] using hzero.add (tendsto_const_nhds.div_atTop (tendsto_log_den_convergent ha))
    have hpos : ∀ᶠ k in atTop,
        0 < ((a.partialQuotient k : ℝ) + 2) / Real.log ((a.convergent k).den : ℝ) :=
      (eventually_log_den_convergent_pos ha).mono fun k hlog ↦ div_pos (by positivity) hlog
    have heq : (fun k ↦ Real.log ((a.convergent k).den : ℝ) / ((a.partialQuotient k : ℝ) + 2)) =
        (fun x : ℝ ↦ x⁻¹) ∘ (fun k ↦
          ((a.partialQuotient k : ℝ) + 2) / Real.log ((a.convergent k).den : ℝ)) := by
      ext k; simp [inv_div]
    rw [heq]
    exact tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsum hpos)

/-- **Lang--Trotter ratio characterization of Conjecture C3**:
`UnreachableKhinchinSpeedAt a` holds iff `a` is irrational and `langTrotterRatio a k → 0`. -/
theorem unreachableKhinchinSpeedAt_iff_tendsto_langTrotterRatio (a : ℝ) :
    UnreachableKhinchinSpeedAt a ↔ Irrational a ∧ Tendsto (langTrotterRatio a) atTop (𝓝 0) := by
  rw [unreachableKhinchinSpeedAt_iff_tendsto_partialQuotient_div_log_den]
  constructor
  · rintro ⟨ha, hzero⟩
    refine ⟨ha, squeeze_zero' ?_ ?_ (by simpa using hzero.const_mul 2)⟩
    · filter_upwards [eventually_log_den_convergent_pos ha] with k hlog
      unfold langTrotterRatio; positivity
    · filter_upwards [eventually_log_den_convergent_pos ha] with k hlog
      have hqk : (0 : ℝ) < (a.convergent k).den := Nat.cast_pos.mpr (a.convergent k).pos
      have hden_le : ((a.convergent (k + 1)).den : ℝ) ≤
          ((a.partialQuotient k : ℝ) + 1) * ((a.convergent k).den : ℝ) := by
        exact_mod_cast ha.den_convergent_succ_le_partialQuotient_add_one_mul k
      have ha1 : (1 : ℝ) ≤ (a.partialQuotient k : ℝ) := by
        exact_mod_cast ha.one_le_partialQuotient k
      calc langTrotterRatio a k
          ≤ (((a.partialQuotient k : ℝ) + 1) * ((a.convergent k).den : ℝ)) /
              (((a.convergent k).den : ℝ) * Real.log ((a.convergent k).den : ℝ)) := by
            unfold langTrotterRatio; gcongr
        _ = ((a.partialQuotient k : ℝ) + 1) / Real.log ((a.convergent k).den : ℝ) := by
            field_simp [hqk.ne', hlog.ne']
        _ ≤ 2 * ((a.partialQuotient k : ℝ) / Real.log ((a.convergent k).den : ℝ)) := by
            rw [mul_div_assoc']; gcongr; linarith
  · rintro ⟨ha, hlt⟩
    refine ⟨ha, squeeze_zero' ?_ ?_ hlt⟩
    · filter_upwards [eventually_log_den_convergent_pos ha] with k hlog
      exact div_nonneg (Nat.cast_nonneg _) hlog.le
    · filter_upwards [eventually_log_den_convergent_pos ha] with k hlog
      have hqk : (0 : ℝ) < (a.convergent k).den := Nat.cast_pos.mpr (a.convergent k).pos
      have hden_ge : (a.partialQuotient k : ℝ) * ((a.convergent k).den : ℝ) ≤
          ((a.convergent (k + 1)).den : ℝ) := by
        exact_mod_cast ha.partialQuotient_mul_den_convergent_le k
      calc (a.partialQuotient k : ℝ) / Real.log ((a.convergent k).den : ℝ)
          = ((a.partialQuotient k : ℝ) * ((a.convergent k).den : ℝ)) /
              (((a.convergent k).den : ℝ) * Real.log ((a.convergent k).den : ℝ)) := by
            field_simp [hqk.ne', hlog.ne']
        _ ≤ langTrotterRatio a k := by unfold langTrotterRatio; gcongr

/-- Sufficient continued-fraction condition for `StrongKhinchinBoundedAwayAt a`. -/
theorem strongKhinchinBoundedAwayAt_of_bounded_partialQuotient_div_log_den {a : ℝ}
    (ha : Irrational a) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ k in atTop,
      c ≤ Real.log ((a.convergent k).den : ℝ) / ((a.partialQuotient k : ℝ) + 2)) :
    StrongKhinchinBoundedAwayAt a := by
  intro A B hB hlim
  have hB_top : Tendsto B atTop atTop := tendsto_den_atTop_of_irrational_tendsto_div ha hB hlim
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((eventually_two_le_den_convergent ha).and h)
  have hev := eventually_speed_ge_min_of_irrational ha hK hB hlim
  have hev_logB : ∀ᶠ n in atTop, 2 * c ≤ Real.log (B n : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hB_top)).eventually_ge_atTop
      (2 * c)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev, hev_logB] with n hmin hlogB
  exact (le_min le_rfl (by linarith)).trans hmin

/-! ### 3. Linear Partial-Quotient Bounds, Arithmetic Means, and Lévy Refutation -/

/-- Linear partial-quotient growth bound (`b_n < K * n` in 1-indexed notation, i.e.
`a.partialQuotient n < K * (n + 1)` for all `n : ℕ`). -/
def HasLinearPartialQuotientBound (a : ℝ) : Prop :=
  Irrational a ∧ ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, (a.partialQuotient n : ℝ) < K * ((n : ℝ) + 1)

theorem hasLinearPartialQuotientBound_def (a : ℝ) :
    HasLinearPartialQuotientBound a =
      (Irrational a ∧ ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, (a.partialQuotient n : ℝ) < K * ((n : ℝ) + 1)) := by
  rfl

theorem hasLinearPartialQuotientBound_iff (a : ℝ) :
    HasLinearPartialQuotientBound a ↔
      Irrational a ∧ ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, (a.partialQuotient n : ℝ) < K * ((n : ℝ) + 1) := by
  rfl

/-- Every real number satisfying `HasLinearPartialQuotientBound` is irrational. -/
theorem HasLinearPartialQuotientBound.irrational {a : ℝ}
    (h : HasLinearPartialQuotientBound a) : Irrational a := h.1

/-- Boundedness of the arithmetic means `(1 / N) ∑_{j < N} a_{j+1}` of partial quotients. -/
def HasBoundedArithmeticMeans (a : ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 1 ≤ N →
    (∑ j ∈ Finset.range N, (a.partialQuotient j : ℝ)) / (N : ℝ) < M

theorem hasBoundedArithmeticMeans_def (a : ℝ) :
    HasBoundedArithmeticMeans a =
      (∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 1 ≤ N →
        (∑ j ∈ Finset.range N, (a.partialQuotient j : ℝ)) / (N : ℝ) < M) := by rfl

theorem hasBoundedArithmeticMeans_iff (a : ℝ) :
    HasBoundedArithmeticMeans a ↔
      ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 1 ≤ N →
        (∑ j ∈ Finset.range N, (a.partialQuotient j : ℝ)) / (N : ℝ) < M := by rfl

/-- Bounded partial quotients imply a linear partial-quotient bound. -/
theorem hasLinearPartialQuotientBound_of_hasBoundedPartialQuotients {a : ℝ}
    (h : a.HasBoundedPartialQuotients) : HasLinearPartialQuotientBound a := by
  obtain ⟨ha, M, hM⟩ := Real.hasBoundedPartialQuotients_iff.mp h
  refine ⟨ha, (M : ℝ) + 1, by positivity, fun n ↦ ?_⟩
  have h1 : (a.partialQuotient n : ℝ) ≤ M := Nat.cast_le.mpr (hM n)
  exact h1.trans_lt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

/-- Bounded partial quotients imply bounded arithmetic means. -/
theorem hasBoundedArithmeticMeans_of_hasBoundedPartialQuotients {a : ℝ}
    (h : a.HasBoundedPartialQuotients) : HasBoundedArithmeticMeans a := by
  obtain ⟨_, M, hM⟩ := Real.hasBoundedPartialQuotients_iff.mp h
  refine ⟨(M : ℝ) + 1, by positivity, fun N hN ↦ ?_⟩
  have hsum : ∑ j ∈ Finset.range N, (a.partialQuotient j : ℝ) ≤ (N : ℝ) * (M : ℝ) := by
    calc ∑ j ∈ Finset.range N, (a.partialQuotient j : ℝ)
        ≤ ∑ _ ∈ Finset.range N, (M : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ Nat.cast_le.mpr (hM j)
      _ = (N : ℝ) * (M : ℝ) := by simp
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [div_lt_iff₀ hN_pos]
  nlinarith

private lemma sum_range_add_one (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j : ℝ) + 1) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- If `(a.partialQuotient n : ℝ) < K * ((n : ℝ) + 1)` for all `n : ℕ`, then the arithmetic
mean over the first `N ≥ 1` partial quotients is strictly bounded by `K * (N + 1) / 2`. -/
theorem hasLinearPartialQuotientBound_arithmetic_mean_lt {a K : ℝ}
    (hb : ∀ n : ℕ, (a.partialQuotient n : ℝ) < K * ((n : ℝ) + 1)) {N : ℕ} (hN : 1 ≤ N) :
    (∑ j ∈ Finset.range N, (a.partialQuotient j : ℝ)) / (N : ℝ) < K * ((N : ℝ) + 1) / 2 := by
  have hsum : ∑ j ∈ Finset.range N, (a.partialQuotient j : ℝ) <
      ∑ j ∈ Finset.range N, K * ((j : ℝ) + 1) :=
    Finset.sum_lt_sum (fun j _ ↦ (hb j).le) ⟨0, Finset.mem_range.mpr hN, hb 0⟩
  rw [← Finset.mul_sum, sum_range_add_one] at hsum
  rw [div_lt_iff₀ (Nat.cast_pos.mpr hN)]
  linarith [show K * ((N : ℝ) * ((N : ℝ) + 1) / 2) = K * ((N : ℝ) + 1) / 2 * (N : ℝ) by ring]

private lemma two_pow_half_le_fib_succ (m : ℕ) : 2 ^ (m / 2) ≤ Nat.fib (m + 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · decide
    · decide
    · have ih0 := ih k (by omega)
      have hmono : Nat.fib (k + 1) ≤ Nat.fib (k + 2) := Nat.fib_mono (by omega)
      have hrec : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      rw [show k + 2 + 1 = k + 3 by omega, show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ']
      omega

/-- Every irrational number with `HasLinearPartialQuotientBound` satisfies
`StrongKhinchinBoundedAwayAt` (and hence `LangClassicalSpeedAt`). -/
theorem HasLinearPartialQuotientBound.strongKhinchinBoundedAwayAt {a : ℝ}
    (h : HasLinearPartialQuotientBound a) : StrongKhinchinBoundedAwayAt a := by
  obtain ⟨ha, K, hK, hlin⟩ := h
  let c : ℝ := Real.log 2 / (4 * (K + 2))
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by positivity)
  refine strongKhinchinBoundedAwayAt_of_bounded_partialQuotient_div_log_den ha hc ?_
  filter_upwards [eventually_ge_atTop 3] with k hk
  have hfib : (2 : ℝ) ^ (k / 2) ≤ (a.convergent k).den := by
    exact_mod_cast (two_pow_half_le_fib_succ k).trans (Real.fib_succ_le_den_convergent ha k)
  have hlog2 : (k / 2 : ℕ) * Real.log 2 ≤ Real.log ((a.convergent k).den : ℝ) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k / 2)) hfib
  have hhalf_ge : ((k : ℝ) + 1) / 4 ≤ (k / 2 : ℕ) := by
    have h4 : k + 1 ≤ 4 * (k / 2) := by omega
    have h4R : (k : ℝ) + 1 ≤ 4 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast h4
    linarith
  have hlog_ge : ((k : ℝ) + 1) * (Real.log 2 / 4) ≤ Real.log ((a.convergent k).den : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc ((k : ℝ) + 1) * (Real.log 2 / 4) = (((k : ℝ) + 1) / 4) * Real.log 2 := by ring
      _ ≤ (k / 2 : ℕ) * Real.log 2 := by gcongr
      _ ≤ Real.log ((a.convergent k).den : ℝ) := hlog2
  have hden_le : (a.partialQuotient k : ℝ) + 2 ≤ (K + 2) * ((k : ℝ) + 1) := by
    nlinarith [hlin k, Nat.cast_nonneg (α := ℝ) k]
  calc c = (((k : ℝ) + 1) * (Real.log 2 / 4)) / ((K + 2) * ((k : ℝ) + 1)) := by
        have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        dsimp [c]; field_simp [hk1]
    _ ≤ Real.log ((a.convergent k).den : ℝ) / ((a.partialQuotient k : ℝ) + 2) :=
        div_le_div₀ (by positivity) hlog_ge (by positivity) hden_le

/-- Irrationals with `HasLinearPartialQuotientBound` satisfy `LangClassicalSpeedAt`. -/
theorem HasLinearPartialQuotientBound.langClassicalSpeedAt {a : ℝ}
    (h : HasLinearPartialQuotientBound a) : LangClassicalSpeedAt a :=
  h.strongKhinchinBoundedAwayAt.langClassicalSpeedAt

/-- If `HasLinearPartialQuotientBound a` holds and `log q_n / (n + 1) → +∞`, then `a` satisfies
Conjecture C3 (`UnreachableKhinchinSpeedAt a`). -/
theorem unreachableKhinchinSpeedAt_of_hasLinearPartialQuotientBound_of_tendsto_log_den_div
    {a : ℝ} (hlin : HasLinearPartialQuotientBound a)
    (hlog : Tendsto (fun n ↦ Real.log ((a.convergent n).den : ℝ) / ((n : ℝ) + 1)) atTop atTop) :
    UnreachableKhinchinSpeedAt a := by
  obtain ⟨ha, K, hK, hb⟩ := hlin
  rw [unreachableKhinchinSpeedAt_iff_tendsto_partialQuotient_div_log_den]
  refine ⟨ha, ?_⟩
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / Real.log ((a.convergent n).den : ℝ))
      atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) / Real.log ((a.convergent n).den : ℝ)) =
        (fun x : ℝ ↦ x⁻¹) ∘ (fun n : ℕ ↦
          Real.log ((a.convergent n).den : ℝ) / ((n : ℝ) + 1)) := by
      ext n; simp [inv_div]
    rw [heq]; exact tendsto_inv_atTop_zero.comp hlog
  refine squeeze_zero' ?_ ?_ (by simpa using h0.const_mul K)
  · filter_upwards [eventually_log_den_convergent_pos ha] with n hn
    exact div_nonneg (Nat.cast_nonneg _) hn.le
  · filter_upwards [eventually_log_den_convergent_pos ha] with n hn
    calc (a.partialQuotient n : ℝ) / Real.log ((a.convergent n).den : ℝ)
        ≤ (K * ((n : ℝ) + 1)) / Real.log ((a.convergent n).den : ℝ) :=
          div_le_div_of_nonneg_right (hb n).le hn.le
      _ = K * (((n : ℝ) + 1) / Real.log ((a.convergent n).den : ℝ)) := by ring

/-- Any arithmetic-progression subsequence of partial quotients growing at least linearly forces
superlinear growth `log q_n / (n + 1) → +∞`. -/
theorem tendsto_log_den_div_of_linear_subseq {a : ℝ} (ha : Irrational a)
    {d : ℕ} (hd : 1 ≤ d) (r : ℕ) {c : ℝ} (hc : 0 < c)
    (hsub : ∀ j : ℕ, c * ((j : ℝ) + 1) ≤ (a.partialQuotient (d * j + r) : ℝ)) :
    Tendsto (fun n ↦ Real.log ((a.convergent n).den : ℝ) / ((n : ℝ) + 1)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  let M' : ℝ := max M 1
  obtain ⟨j₁, hj₁⟩ := exists_nat_gt (Real.exp (4 * (d : ℝ) * M') / c)
  have hj₁_log : 4 * (d : ℝ) * M' ≤ Real.log (c * ((j₁ : ℝ) + 1)) := by
    have hlt : Real.exp (4 * (d : ℝ) * M') < c * ((j₁ : ℝ) + 1) := by
      linarith [(div_lt_iff₀' hc).mp hj₁]
    simpa [Real.log_exp] using (Real.log_le_log (Real.exp_pos _) hlt.le)
  have hstep_sub : ∀ j : ℕ, j₁ ≤ j →
      4 * (d : ℝ) * M' + Real.log ((a.convergent (d * j + r)).den : ℝ) ≤
        Real.log ((a.convergent (d * (j + 1) + r)).den : ℝ) := fun j hj ↦ by
    have hc_le : c * ((j₁ : ℝ) + 1) ≤ (a.partialQuotient (d * j + r) : ℝ) := by
      have hle : (j₁ : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hj 1
      exact (mul_le_mul_of_nonneg_left hle hc.le).trans (hsub j)
    have ha_pos : (0 : ℝ) < (a.partialQuotient (d * j + r) : ℝ) :=
      Nat.cast_pos.mpr (ha.one_le_partialQuotient _)
    have hq_pos : (0 : ℝ) < ((a.convergent (d * j + r)).den : ℝ) :=
      Nat.cast_pos.mpr (a.convergent (d * j + r)).pos
    have hq1_le : ((a.convergent (d * j + r + 1)).den : ℝ) ≤
        ((a.convergent (d * (j + 1) + r)).den : ℝ) := by
      exact_mod_cast Real.monotone_den_convergent a (by nlinarith)
    have hmul0 : (a.partialQuotient (d * j + r) : ℝ) *
        ((a.convergent (d * j + r)).den : ℝ) ≤
        ((a.convergent (d * j + r + 1)).den : ℝ) := by
      exact_mod_cast ha.partialQuotient_mul_den_convergent_le (d * j + r)
    have hlog_mul := Real.log_le_log (mul_pos ha_pos hq_pos) (hmul0.trans hq1_le)
    rw [Real.log_mul ha_pos.ne' hq_pos.ne'] at hlog_mul
    linarith [hj₁_log.trans (Real.log_le_log (by positivity) hc_le)]
  have hchain : ∀ k : ℕ, (k : ℝ) * (4 * (d : ℝ) * M') ≤
      Real.log ((a.convergent (d * (j₁ + k) + r)).den : ℝ) := fun k ↦ by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      exact Real.log_nonneg (by exact_mod_cast (a.convergent (d * j₁ + r)).pos)
    | succ k ih =>
      have h1 := hstep_sub (j₁ + k) (by omega)
      rw [show d * (j₁ + (k + 1)) + r = d * ((j₁ + k) + 1) + r by ring]; push_cast; linarith
  let N₀ : ℕ := 2 * d * (j₁ + 2 + r) + r + 1
  refine ⟨N₀, fun n hn ↦ ?_⟩
  let q : ℕ := (n - r) / d
  let k : ℕ := q - j₁
  have hnr_ge : 2 * d * (j₁ + 2 + r) + 1 ≤ n - r := by dsimp [N₀] at hn; omega
  have hq_ge : 2 * j₁ + 4 + 2 * r ≤ q := (Nat.le_div_iff_mul_le hd).mpr (by
    calc (2 * j₁ + 4 + 2 * r) * d = 2 * d * (j₁ + 2 + r) := by ring
      _ ≤ n - r := by omega)
  have hdiv_le : d * q ≤ n - r := Nat.mul_div_le (n - r) d
  have hdiv_lt : n - r < d * q + d := by
    simpa [q, Nat.mul_comm] using Nat.lt_div_mul_add (a := n - r) hd
  have hle_n : d * (j₁ + k) + r ≤ n := by
    have hk : j₁ + k = q := by omega
    rw [hk]; dsimp [N₀] at hn; omega
  have hlog_mono : Real.log ((a.convergent (d * (j₁ + k) + r)).den : ℝ) ≤
      Real.log ((a.convergent n).den : ℝ) := by
    have hpos : (0 : ℝ) < (a.convergent (d * (j₁ + k) + r)).den :=
      Nat.cast_pos.mpr (a.convergent _).pos
    exact Real.log_le_log hpos (by exact_mod_cast Real.monotone_den_convergent a hle_n)
  have hk_lower : ((n : ℝ) + 1) ≤ 4 * (d : ℝ) * (k : ℝ) := by
    have hj1_le_k : j₁ + r ≤ k := by omega
    have hdk : d * q = d * j₁ + d * k := by
      rw [← mul_add, show j₁ + k = q by omega]
    have hle1 : d * j₁ + d * r ≤ d * k := by
      rw [← mul_add]; exact Nat.mul_le_mul_left d hj1_le_k
    have hr_le : r ≤ d * r := Nat.le_mul_of_pos_left r hd
    have hd_le : d ≤ d * k := Nat.le_mul_of_pos_right d (by omega)
    have h1 : n - r + r = n := by dsimp [N₀] at hn; omega
    have hdk4 : 4 * d * k = d * k + d * k + d * k + d * k := by ring
    have hnat : n + 1 ≤ 4 * d * k := by omega
    exact_mod_cast hnat
  have hfinal : M' * ((n : ℝ) + 1) ≤ Real.log ((a.convergent n).den : ℝ) := by
    calc M' * ((n : ℝ) + 1) ≤ M' * (4 * (d : ℝ) * (k : ℝ)) := by gcongr
      _ = (k : ℝ) * (4 * (d : ℝ) * M') := by ring
      _ ≤ Real.log ((a.convergent (d * (j₁ + k) + r)).den : ℝ) := hchain k
      _ ≤ Real.log ((a.convergent n).den : ℝ) := hlog_mono
  have hM' : 0 < M' := by positivity
  exact (le_max_left M 1).trans ((le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr hfinal)

/-- Upgrading criterion for C3: linear upper growth of all partial quotients together with a
linear lower bound on an arithmetic-progression subsequence implies
`UnreachableKhinchinSpeedAt a`. -/
theorem unreachableKhinchinSpeedAt_of_linear_growth_and_subseq {a : ℝ}
    (hlin : HasLinearPartialQuotientBound a) {d : ℕ} (hd : 1 ≤ d) (r : ℕ) {c : ℝ} (hc : 0 < c)
    (hsub : ∀ j : ℕ, c * ((j : ℝ) + 1) ≤ (a.partialQuotient (d * j + r) : ℝ)) :
    UnreachableKhinchinSpeedAt a :=
  unreachableKhinchinSpeedAt_of_hasLinearPartialQuotientBound_of_tendsto_log_den_div hlin
    (tendsto_log_den_div_of_linear_subseq hlin.irrational hd r hc hsub)

/-! #### Metric contrast: Lebesgue-almost every `x ∈ [0, 1)` fails C3, strong, and linear bounds -/

/-- For Lebesgue-almost every `x ∈ [0, 1)`, `StrongKhinchinBoundedAwayAt x` fails (T3). -/
theorem ae_not_strongKhinchinBoundedAwayAt :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), ¬ StrongKhinchinBoundedAwayAt x := by
  have hirr : ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), Irrational x := by
    rw [ae_iff]
    refine measure_mono_null (fun x (hx : ¬ Irrational x) ↦ ?_)
      ((Set.countable_range (Rat.cast : ℚ → ℝ)).measure_zero (volume.restrict (Ico (0 : ℝ) 1)))
    by_contra hnot
    exact hx ((irrational_iff_ne_rational x).mpr fun a b _ heq ↦
      hnot ⟨(a : ℚ) / b, by push_cast; exact heq.symm⟩)
  filter_upwards [ae_frequently_convergent_err_mul_sq_mul_log_lt, hirr] with x hfreq hxirr hstrong
  obtain ⟨c, hc, hev⟩ := hstrong (fun n ↦ (x.convergent n).num) (fun n ↦ (x.convergent n).den)
    (fun n ↦ (x.convergent n).pos) (by
      simpa [Rat.cast_def] using tendsto_convergent_of_irrational hxirr)
  obtain ⟨n, hn1, hn2⟩ := ((hfreq c hc).and_eventually hev).exists
  rw [← Rat.cast_def] at hn2; linarith

/-- For Lebesgue-almost every `x ∈ [0, 1)`, `UnreachableKhinchinSpeedAt x` (Conjecture C3)
fails. -/
theorem ae_not_unreachableKhinchinSpeedAt :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), ¬ UnreachableKhinchinSpeedAt x :=
  ae_not_strongKhinchinBoundedAwayAt.mono fun _ hnot hc3 ↦ hnot hc3.strongKhinchinBoundedAwayAt

/-- For Lebesgue-almost every `x ∈ [0, 1)`, `HasLinearPartialQuotientBound x` fails. -/
theorem ae_not_hasLinearPartialQuotientBound :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), ¬ HasLinearPartialQuotientBound x :=
  ae_not_strongKhinchinBoundedAwayAt.mono fun _ hnot hlin ↦ hnot hlin.strongKhinchinBoundedAwayAt

/-- **Theorem T3 (Khinchin's approximation speed)**: for Lebesgue-almost every `x ∈ [0, 1)`,
`|x - x.convergent n| * q_n ^ 2 * log q_n < ε` holds infinitely often for every `ε > 0`,
`langTrotterRatio x n` exceeds every threshold infinitely often, and both
`StrongKhinchinBoundedAwayAt x` and Conjecture C3 (`UnreachableKhinchinSpeedAt x`) fail. -/
theorem theoremT3_khinchinApproximationSpeed :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
      (∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
        |x - (x.convergent n : ℝ)| * ((x.convergent n).den : ℝ) ^ 2 *
          Real.log ((x.convergent n).den : ℝ) < ε) ∧
      (∀ M : ℝ, ∃ᶠ n : ℕ in atTop, M < langTrotterRatio x n) ∧
      ¬ StrongKhinchinBoundedAwayAt x ∧
      ¬ UnreachableKhinchinSpeedAt x :=
  ae_frequently_convergent_err_mul_sq_mul_log_lt.and
    (GenContFract.ae_frequently_den_convergent_div_gt.and
      (ae_not_strongKhinchinBoundedAwayAt.and ae_not_unreachableKhinchinSpeedAt))

/-! #### Refutation of Lévy's uniform error bound under linear partial-quotient growth -/

/-- Complete-quotient remainder `x_{n+1}(a) = T^n(fract a) ∈ [0, 1)` of a real number `a`. -/
noncomputable def completeQuotRem (a : ℝ) (n : ℕ) : ℝ :=
  GenContFract.gaussMap^[n] (Int.fract a)

theorem completeQuotRem_def (a : ℝ) (n : ℕ) :
    completeQuotRem a n = GenContFract.gaussMap^[n] (Int.fract a) := by rfl

private lemma cfDigit_fract_eq_partialQuotient {a : ℝ} (ha : Irrational a) (n : ℕ) :
    GenContFract.cfDigit (Int.fract a) (n + 1) = a.partialQuotient n := by
  have hx : Int.fract a ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg a, Int.fract_lt_one a⟩
  have hnt : ¬ (GenContFract.of (Int.fract a)).TerminatedAt n :=
    (ha.sub_intCast ⌊a⌋).not_of_terminatedAt n
  have hpd := GenContFract.of_partDens_get?_eq_cfDigit hx hnt
  have hpq : (Int.fract a).partialQuotient n = a.partialQuotient n := by
    have hfl : a = Int.fract a + (⌊a⌋ : ℤ) := by linarith [Int.floor_add_fract a]
    conv_rhs => rw [hfl, Real.partialQuotient_add_intCast]
  rw [← hpq, Real.partialQuotient_def, hpd]
  exact (Nat.floor_natCast _).symm

private lemma irrational_iterate_gaussMap {x : ℝ} (hx : Irrational x) (n : ℕ) :
    Irrational (GenContFract.gaussMap^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact GenContFract.Irrational.gaussMap ih

/-- For irrational `a`, every complete-quotient remainder `x_{n+1}(a)` satisfies
`1 / (a_{n+1} + 1) < x_{n+1}(a) < 1 / a_{n+1}`. -/
theorem inv_partialQuotient_add_one_lt_completeQuotRem {a : ℝ} (ha : Irrational a) (n : ℕ) :
    ((a.partialQuotient n : ℝ) + 1)⁻¹ < completeQuotRem a n ∧
      completeQuotRem a n < (a.partialQuotient n : ℝ)⁻¹ := by
  have hx : Int.fract a ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg a, Int.fract_lt_one a⟩
  have hy_mem : completeQuotRem a n ∈ Ico (0 : ℝ) 1 :=
    GenContFract.iterate_gaussMap_mem_Ico hx n
  have hy_irr : Irrational (completeQuotRem a n) :=
    irrational_iterate_gaussMap (ha.sub_intCast ⌊a⌋) n
  have hy_ne0 : completeQuotRem a n ≠ 0 := hy_irr.ne_zero
  have hy_pos : 0 < completeQuotRem a n := lt_of_le_of_ne hy_mem.1 (Ne.symm hy_ne0)
  have hdig : (a.partialQuotient n : ℤ) = GenContFract.gaussDigit (completeQuotRem a n) := by
    have h1 := cfDigit_fract_eq_partialQuotient ha n
    rw [GenContFract.cfDigit_succ, ← completeQuotRem_def] at h1
    have hnonneg : 0 ≤ GenContFract.gaussDigit (completeQuotRem a n) := by
      rw [GenContFract.gaussDigit_eq_floor_inv]
      exact Int.floor_nonneg.mpr (inv_nonneg.mpr hy_pos.le)
    rw [← h1, Int.toNat_of_nonneg hnonneg]
  have hfl_le : (a.partialQuotient n : ℝ) ≤ (completeQuotRem a n)⁻¹ := by
    rw [← Int.cast_natCast, hdig, GenContFract.gaussDigit_eq_floor_inv]; exact Int.floor_le _
  have hfl_lt : (completeQuotRem a n)⁻¹ < (a.partialQuotient n : ℝ) + 1 := by
    rw [← Int.cast_natCast, hdig, GenContFract.gaussDigit_eq_floor_inv]
    exact Int.lt_floor_add_one _
  have hne : (completeQuotRem a n)⁻¹ ≠ (a.partialQuotient n : ℝ) := fun h ↦
    hy_irr.inv ⟨(a.partialQuotient n : ℚ), by simpa using h.symm⟩
  have hlt1 : (a.partialQuotient n : ℝ) < (completeQuotRem a n)⁻¹ :=
    lt_of_le_of_ne hfl_le (Ne.symm hne)
  have ha_pos : (0 : ℝ) < a.partialQuotient n := Nat.cast_pos.mpr (ha.one_le_partialQuotient n)
  have hlo : ((a.partialQuotient n : ℝ) + 1)⁻¹ < ((completeQuotRem a n)⁻¹)⁻¹ :=
    inv_strictAnti₀ (by positivity) hfl_lt
  have hhi : ((completeQuotRem a n)⁻¹)⁻¹ < (a.partialQuotient n : ℝ)⁻¹ :=
    inv_strictAnti₀ ha_pos hlt1
  rw [inv_inv] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Under `HasLinearPartialQuotientBound a` with constant `K > 0`, for all `i ≤ n`,
`1 / (K * (n + 1) + 1) < completeQuotRem a i`. -/
theorem inv_linear_lt_completeQuotRem_of_le {a : ℝ} (ha : Irrational a) {K : ℝ} (hK : 0 < K)
    (hb : ∀ m : ℕ, (a.partialQuotient m : ℝ) < K * ((m : ℝ) + 1)) {i n : ℕ} (hin : i ≤ n) :
    1 / (K * ((n : ℝ) + 1) + 1) < completeQuotRem a i := by
  have hrem := (inv_partialQuotient_add_one_lt_completeQuotRem ha i).1
  have hden_lt : (a.partialQuotient i : ℝ) + 1 < K * ((n : ℝ) + 1) + 1 := by
    have : (i : ℝ) ≤ n := Nat.cast_le.mpr hin
    linarith [hb i, mul_le_mul_of_nonneg_left (by linarith : (i : ℝ) + 1 ≤ (n : ℝ) + 1) hK.le]
  have hinv_le : 1 / (K * ((n : ℝ) + 1) + 1) ≤ ((a.partialQuotient i : ℝ) + 1)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by positivity) hden_lt.le
  exact hinv_le.trans_lt hrem

/-- Prefix empirical distribution `P_n(s) = (1 / (n + 1)) #{0 ≤ i ≤ n : x_{i+1}(a) ≤ s}` of the
complete-quotient remainders of `a`. -/
noncomputable def empiricalPrefixProb (a : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (((Finset.range (n + 1)).filter fun i ↦ completeQuotRem a i ≤ s).card : ℝ) / ((n : ℝ) + 1)

theorem empiricalPrefixProb_def (a : ℝ) (n : ℕ) (s : ℝ) :
    empiricalPrefixProb a n s =
      (((Finset.range (n + 1)).filter fun i ↦ completeQuotRem a i ≤ s).card : ℝ) /
        ((n : ℝ) + 1) := by rfl

/-- At `s_n = 1 / (K * (n + 1) + 1)`, the empirical prefix frequency `empiricalPrefixProb a n s_n`
vanishes identically under a linear partial-quotient bound. -/
theorem empiricalPrefixProb_eq_zero_of_hasLinearPartialQuotientBound {a : ℝ} (ha : Irrational a)
    {K : ℝ} (hK : 0 < K) (hb : ∀ m : ℕ, (a.partialQuotient m : ℝ) < K * ((m : ℝ) + 1))
    (n : ℕ) :
    empiricalPrefixProb a n (1 / (K * ((n : ℝ) + 1) + 1)) = 0 := by
  rw [empiricalPrefixProb_def]
  have hempty : ((Finset.range (n + 1)).filter
      fun i ↦ completeQuotRem a i ≤ 1 / (K * ((n : ℝ) + 1) + 1)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i hi
    exact not_le.mpr (inv_linear_lt_completeQuotRem_of_le ha hK hb
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  rw [hempty]; simp

private lemma tendsto_nat_mul_seven_tenths_pow_zero :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (0.7 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
  have h_le : ∀ k : ℕ, ((k + 10 : ℕ) : ℝ) + 1 ≤ 11 * ((8 / 7 : ℝ) ^ k) := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hk1 : (11 : ℝ) ≤ ((k + 10 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : 11 ≤ k + 10 + 1)
      calc (((k + 1) + 10 : ℕ) : ℝ) + 1 = (((k + 10 : ℕ) : ℝ) + 1) + 1 := by push_cast; ring
        _ ≤ (((k + 10 : ℕ) : ℝ) + 1) * (8 / 7 : ℝ) := by linarith
        _ ≤ (11 * ((8 / 7 : ℝ) ^ k)) * (8 / 7 : ℝ) := by gcongr
        _ = 11 * ((8 / 7 : ℝ) ^ (k + 1)) := by ring
  have hpow : Tendsto (fun k : ℕ ↦ (11 * (7 / 10 : ℝ) ^ 11) * (4 / 5 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5)
      (by norm_num : (4 / 5 : ℝ) < 1)).const_mul (11 * (7 / 10 : ℝ) ^ 11)
  have hshift : Tendsto (fun k : ℕ ↦ (((k + 10 : ℕ) : ℝ) + 1) * (0.7 : ℝ) ^ (k + 10 + 1))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) hpow
    have h07 : (0.7 : ℝ) ^ (k + 10 + 1) = (7 / 10 : ℝ) ^ 11 * (7 / 10 : ℝ) ^ k := by
      have h7 : (0.7 : ℝ) = 7 / 10 := by norm_num
      rw [h7, show k + 10 + 1 = 11 + k by omega, pow_add]
    calc (((k + 10 : ℕ) : ℝ) + 1) * (0.7 : ℝ) ^ (k + 10 + 1)
        = (((k + 10 : ℕ) : ℝ) + 1) * ((7 / 10 : ℝ) ^ 11 * (7 / 10 : ℝ) ^ k) := by rw [h07]
      _ ≤ (11 * (8 / 7 : ℝ) ^ k) * ((7 / 10 : ℝ) ^ 11 * (7 / 10 : ℝ) ^ k) := by
          gcongr; exact h_le k
      _ = (11 * (7 / 10 : ℝ) ^ 11) * ((8 / 7 : ℝ) * (7 / 10 : ℝ)) ^ k := by
          rw [mul_pow]; ring
      _ = (11 * (7 / 10 : ℝ) ^ 11) * (4 / 5 : ℝ) ^ k := by norm_num
  exact (tendsto_add_atTop_iff_nat 10).mp (by simpa [Nat.add_comm 10, Nat.add_assoc] using hshift)

/-- For any `c > 0`, `log_2 (1 + 1 / (c * (n + 1) + 1)) / (0.7) ^ (n + 1) → +∞`. -/
theorem tendsto_logb_two_one_add_inv_div_pow_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦
      Real.logb 2 (1 + 1 / (c * ((n : ℝ) + 1) + 1)) / (0.7 : ℝ) ^ (n + 1)) atTop atTop := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h07 : (0 : ℝ) < (0.7 : ℝ) := by norm_num
  let s : ℕ → ℝ := fun n ↦ 1 / (c * ((n : ℝ) + 1) + 1)
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ by dsimp [s]; positivity
  have hs_le1 : ∀ n : ℕ, s n ≤ 1 := fun n ↦ by
    dsimp [s]; exact div_le_one_of_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hlow : ∀ n : ℕ,
      1 / (2 * Real.log 2 * (c + 1) * (((n : ℝ) + 1) * (0.7 : ℝ) ^ (n + 1))) ≤
        Real.logb 2 (1 + s n) / (0.7 : ℝ) ^ (n + 1) := fun n ↦ by
    have hlog_step : s n / 2 ≤ Real.log (1 + s n) := by
      have h1 : 1 - (1 + s n)⁻¹ ≤ Real.log (1 + s n) :=
        Real.one_sub_inv_le_log_of_pos (by linarith [hs_pos n])
      have hpos1 : 0 < 1 + s n := by linarith [hs_pos n]
      have heq : 1 - (1 + s n)⁻¹ = s n / (1 + s n) := by field_simp [hpos1.ne']; ring
      exact (div_le_div_of_nonneg_left (hs_pos n).le hpos1 (by linarith [hs_le1 n])).trans
        (heq ▸ h1)
    have hlogb_ge : s n / (2 * Real.log 2) ≤ Real.logb 2 (1 + s n) := by
      rw [Real.logb]
      calc s n / (2 * Real.log 2) = (s n / 2) / Real.log 2 := by ring
        _ ≤ Real.log (1 + s n) / Real.log 2 := div_le_div_of_nonneg_right hlog_step hlog2.le
    have hs_ge : 1 / ((c + 1) * ((n : ℝ) + 1)) ≤ s n :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hpow_pos : (0 : ℝ) < (0.7 : ℝ) ^ (n + 1) := pow_pos h07 _
    have hc1n : 0 < (c + 1) * ((n : ℝ) + 1) := by positivity
    calc 1 / (2 * Real.log 2 * (c + 1) * (((n : ℝ) + 1) * (0.7 : ℝ) ^ (n + 1)))
        = (1 / ((c + 1) * ((n : ℝ) + 1))) / (2 * Real.log 2) / (0.7 : ℝ) ^ (n + 1) := by
          field_simp [hlog2.ne', hc1n.ne', hpow_pos.ne']
      _ ≤ (s n / (2 * Real.log 2)) / (0.7 : ℝ) ^ (n + 1) := by gcongr
      _ ≤ Real.logb 2 (1 + s n) / (0.7 : ℝ) ^ (n + 1) := by gcongr
  have hden_tend : Tendsto (fun n : ℕ ↦
      2 * Real.log 2 * (c + 1) * (((n : ℝ) + 1) * (0.7 : ℝ) ^ (n + 1))) atTop (𝓝 0) := by
    simpa using tendsto_nat_mul_seven_tenths_pow_zero.const_mul (2 * Real.log 2 * (c + 1))
  have hden_pos : ∀ᶠ n : ℕ in atTop,
      0 < 2 * Real.log 2 * (c + 1) * (((n : ℝ) + 1) * (0.7 : ℝ) ^ (n + 1)) :=
    Eventually.of_forall fun n ↦
      mul_pos (by positivity) (mul_pos (by positivity) (pow_pos h07 _))
  have htop : Tendsto (fun n : ℕ ↦
      1 / (2 * Real.log 2 * (c + 1) * (((n : ℝ) + 1) * (0.7 : ℝ) ^ (n + 1)))) atTop atTop := by
    have heq : (fun n : ℕ ↦
        1 / (2 * Real.log 2 * (c + 1) * (((n : ℝ) + 1) * (0.7 : ℝ) ^ (n + 1)))) =
        (fun x : ℝ ↦ x⁻¹) ∘ (fun n : ℕ ↦
          2 * Real.log 2 * (c + 1) * (((n : ℝ) + 1) * (0.7 : ℝ) ^ (n + 1))) := by
      ext n; simp [one_div]
    rw [heq]
    exact tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_tend hden_pos)
  exact tendsto_atTop_mono hlow htop

/-- **Refutation of Lévy's uniform error bound (point-mass law)** under
`HasLinearPartialQuotientBound a`. -/
theorem not_levy_error_bound_point_of_hasLinearPartialQuotientBound {a : ℝ}
    (h : HasLinearPartialQuotientBound a) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
      |(if completeQuotRem a n ≤ s then (1 : ℝ) else 0) - Real.logb 2 (1 + s)| ≤
        C * (0.7 : ℝ) ^ (n + 1) := by
  rintro ⟨C, hC⟩
  obtain ⟨ha, K, hK, hb⟩ := h
  obtain ⟨n, hn⟩ := ((tendsto_logb_two_one_add_inv_div_pow_atTop hK).eventually_gt_atTop C).exists
  let s : ℝ := 1 / (K * ((n : ℝ) + 1) + 1)
  have hs_mem : s ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
  have hgt : s < completeQuotRem a n := inv_linear_lt_completeQuotRem_of_le ha hK hb le_rfl
  have hbound := hC n s hs_mem
  split_ifs at hbound with hle
  · exact absurd hle (not_le.mpr hgt)
  · rw [zero_sub, abs_neg,
      abs_of_nonneg (Real.logb_nonneg (by norm_num) (by linarith [hs_mem.1]))] at hbound
    have hpow_pos : (0 : ℝ) < (0.7 : ℝ) ^ (n + 1) := pow_pos (by norm_num) _
    linarith [(lt_div_iff₀ hpow_pos).mp hn]

/-- **Refutation of Lévy's uniform error bound (empirical prefix distribution)** under
`HasLinearPartialQuotientBound a`. -/
theorem not_levy_error_bound_empirical_of_hasLinearPartialQuotientBound {a : ℝ}
    (h : HasLinearPartialQuotientBound a) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
      |empiricalPrefixProb a n s - Real.logb 2 (1 + s)| ≤ C * (0.7 : ℝ) ^ (n + 1) := by
  rintro ⟨C, hC⟩
  obtain ⟨ha, K, hK, hb⟩ := h
  obtain ⟨n, hn⟩ := ((tendsto_logb_two_one_add_inv_div_pow_atTop hK).eventually_gt_atTop C).exists
  let s : ℝ := 1 / (K * ((n : ℝ) + 1) + 1)
  have hs_mem : s ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
  have hbound := hC n s hs_mem
  rw [empiricalPrefixProb_eq_zero_of_hasLinearPartialQuotientBound ha hK hb n, zero_sub, abs_neg,
    abs_of_nonneg (Real.logb_nonneg (by norm_num) (by linarith [hs_mem.1]))] at hbound
  have hpow_pos : (0 : ℝ) < (0.7 : ℝ) ^ (n + 1) := pow_pos (by norm_num) _
  linarith [(lt_div_iff₀ hpow_pos).mp hn]

private def altDigits : ℕ → ℕ
  | 0 => 0
  | n + 1 => if n % 2 = 0 then 3 * (n / 2) + 1 else 1

/-- **Section 6 erratum witness for `s_n = 1 / (K * (n + 1))` vs `1 / (K * (n + 1) + 1)`**:
without shifting `+ 1` (or taking `K` integer), the paper's unshifted choice `s_n = 1 / (K * n)`
(1-indexed) does *not* force `P(x_n ≤ s_n) = 0` for all `n ≥ 1`, even infinitely often. Explicitly,
taking `a = [0; 1, 1, 4, 1, 7, 1, …]` (`a_{2m+1} = 3m + 1`, `a_{2m+2} = 1`) and `K = 3 / 2 > 0`,
we have `a.partialQuotient k < K * (k + 1)` for every `k : ℕ`, yet for *every* `m : ℕ`,
`completeQuotRem a (2 * m) < 1 / (K * (2 * m + 1))` and hence
`0 < empiricalPrefixProb a (2 * m) (1 / (K * (2 * m + 1)))` (with value `1` at `m = 0`). Shifting to
`1 / (K * (n + 1) + 1)` (`empiricalPrefixProb_eq_zero_of_hasLinearPartialQuotientBound`) repairs
the refutation for all `K > 0`. -/
theorem levy_unshifted_threshold_erratum_counterexample :
    ∃ (a : ℝ) (K : ℝ), Irrational a ∧ 0 < K ∧
      (∀ m : ℕ, (a.partialQuotient m : ℝ) < K * ((m : ℝ) + 1)) ∧
      empiricalPrefixProb a 0 (1 / (K * ((0 : ℝ) + 1))) = 1 ∧
      ∀ m : ℕ, completeQuotRem a (2 * m) < 1 / (K * ((2 * m : ℝ) + 1)) ∧
        0 < empiricalPrefixProb a (2 * m) (1 / (K * ((2 * m : ℝ) + 1))) := by
  have ha_pos : ∀ i, 1 ≤ i → 1 ≤ altDigits i := fun i hi ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; dsimp [altDigits]; split_ifs <;> omega
  let a : ℝ := GenContFract.infEvalInt 0 altDigits
  have ha_irr : Irrational a := GenContFract.irrational_infEvalInt 0 ha_pos
  have ha01 : a ∈ Ico (0 : ℝ) 1 :=
    ⟨(GenContFract.infEvalInt_zero_pos ha_pos).le, GenContFract.infEvalInt_zero_lt_one ha_pos⟩
  have hpq : ∀ k : ℕ, a.partialQuotient k = altDigits (k + 1) := fun k ↦ by
    rw [GenContFract.partialQuotient_eq_cfDigit_of_mem_Ico ha01 ha_irr k,
      GenContFract.cfDigit_infEvalInt_zero ha_pos (by omega)]
  have hlin : ∀ k : ℕ, (a.partialQuotient k : ℝ) < (3 / 2 : ℝ) * ((k : ℝ) + 1) := fun k ↦ by
    rw [hpq k]; dsimp [altDigits]
    split_ifs with hk
    · have hcast : ((3 * (k / 2) + 1 : ℕ) : ℝ) = 3 * ((k / 2 : ℕ) : ℝ) + 1 := by push_cast; ring
      have h2 : (2 : ℝ) * ((k / 2 : ℕ) : ℝ) = k := by
        exact_mod_cast (by omega : 2 * (k / 2) = k)
      rw [hcast]; linarith
    · have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast; linarith
  have heven : ∀ m : ℕ,
      completeQuotRem a (2 * m) < 1 / ((3 / 2 : ℝ) * (((2 * m : ℕ) : ℝ) + 1)) := fun m ↦ by
    rw [completeQuotRem_def, Int.fract_eq_self.mpr ha01,
      GenContFract.iterate_gaussMap_infEvalInt_zero ha_pos (2 * m)]
    let b : ℕ → ℕ := fun i ↦ altDigits (2 * m + i)
    have hb : ∀ i, 1 ≤ i → 1 ≤ b i := fun i hi ↦ ha_pos _ (by omega)
    let c : ℕ → ℕ := fun i ↦ b (i + 1)
    have hc : ∀ i, 1 ≤ i → 1 ≤ c i := fun i hi ↦ hb (i + 1) (by omega)
    have hb1 : b 1 = 3 * m + 1 := by
      dsimp [b, altDigits]
      rw [ite_eq_left (by omega : (2 * m) % 2 = 0), show 2 * m / 2 = m by omega]
    have hc1 : c 1 = 1 := by
      dsimp [c, b, altDigits]
      exact ite_eq_right (by omega : ¬ (2 * m + 1) % 2 = 0)
    have htail := (GenContFract.one_half_lt_infEvalInt_zero_of_one hc hc1).1
    have hgt : (3 / 2 : ℝ) * (((2 * m : ℕ) : ℝ) + 1) < (b 1 : ℝ) + GenContFract.infEvalInt 0 c := by
      rw [hb1]; push_cast; linarith
    rw [GenContFract.infEvalInt_zero_eq_gaussBranch hb, GenContFract.gaussBranch_eq_inv, one_div]
    exact inv_strictAnti₀ (by positivity) hgt
  refine ⟨a, 3 / 2, ha_irr, by norm_num, hlin, ?_, fun m ↦ ?_⟩
  · have h0 := heven 0
    rw [empiricalPrefixProb_def]
    simp only [Nat.mul_zero, Nat.cast_zero, zero_add, mul_one, one_div, Finset.range_one,
      Finset.filter_singleton] at h0 ⊢
    rw [ite_eq_left h0.le]; norm_num
  · have hm : completeQuotRem a (2 * m) < 1 / ((3 / 2 : ℝ) * ((2 * m : ℝ) + 1)) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using heven m
    refine ⟨hm, ?_⟩
    rw [empiricalPrefixProb_def]
    refine div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨2 * m, Finset.mem_filter.mpr ?_⟩))
      (by positivity)
    exact ⟨Finset.mem_range.mpr (by omega), hm.le⟩

/-! ### 4. Continued-Fraction Tail Bridge and Quadratic Irrationals -/

/-- Exact `k`-th partial quotient of `GenContFract.infEvalInt a₀ a` when all `a i ≥ 1` (`i ≥ 1`).
-/
theorem partialQuotient_infEvalInt (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i)
    (k : ℕ) : (GenContFract.infEvalInt a₀ a).partialQuotient k = a (k + 1) := by
  have hx : GenContFract.infEvalInt 0 a ∈ Ico (0 : ℝ) 1 :=
    ⟨(GenContFract.infEvalInt_zero_pos ha).le, GenContFract.infEvalInt_zero_lt_one ha⟩
  have hnt : ¬ (GenContFract.of (GenContFract.infEvalInt 0 a)).TerminatedAt k :=
    (GenContFract.irrational_infEvalInt 0 ha).not_of_terminatedAt k
  have hpd := GenContFract.of_partDens_get?_eq_cfDigit hx hnt
  rw [GenContFract.infEvalInt_eq_add a₀ ha, add_comm, Real.partialQuotient_add_intCast,
    Real.partialQuotient_def, hpd, GenContFract.cfDigit_infEvalInt_zero ha (by omega)]
  exact Nat.floor_natCast _

private lemma eq_foldr_gaussBranch_of_rec {a : ℕ → ℕ} {r : ℕ → ℝ}
    (hr_rec : ∀ n, r n = GenContFract.gaussBranch (a (n + 1) : ℝ) (r (n + 1))) (n : ℕ) :
    r 0 = ((List.range n).map fun i ↦ (a (i + 1) : ℝ)).foldr GenContFract.gaussBranch (r n) := by
  induction n generalizing a r with
  | zero => simp
  | succ n ih =>
    have hshift : r 1 = ((List.range n).map fun i ↦ (a (i + 1 + 1) : ℝ)).foldr
        GenContFract.gaussBranch (r (n + 1)) :=
      ih (a := fun i ↦ a (i + 1)) (r := fun i ↦ r (i + 1)) (fun k ↦ hr_rec (k + 1))
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.foldr_cons]
    dsimp [Function.comp_def]
    rw [← hshift, ← hr_rec 0]

/-- Tail-recurrence uniqueness: if `r n ≥ 0` satisfies `r n = 1 / (a (n + 1) + r (n + 1))` for all
`n` and `a i ≥ 1` (`i ≥ 1`), then `r 0 = GenContFract.infEvalInt 0 a`. -/
theorem eq_infEvalInt_zero_of_gaussBranch_rec {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i)
    {r : ℕ → ℝ} (hr_nn : ∀ n, 0 ≤ r n)
    (hr_rec : ∀ n, r n = GenContFract.gaussBranch (a (n + 1) : ℝ) (r (n + 1))) :
    r 0 = GenContFract.infEvalInt 0 a := by
  have hr_le1 : ∀ n, r n ≤ 1 := fun n ↦ by
    rw [hr_rec n, GenContFract.gaussBranch_eq_inv]
    have ha1 : (1 : ℝ) ≤ a (n + 1) := by exact_mod_cast ha (n + 1) (by omega)
    exact inv_le_one_of_one_le₀ (by linarith [hr_nn (n + 1)])
  have htend : Tendsto (fun n ↦ |r 0 - GenContFract.finEvalInt 0 a n|) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ 2)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)) atTop atTop :=
        (tendsto_pow_atTop (by omega : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
      have heq : (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ 2)) =
          (fun x : ℝ ↦ x⁻¹) ∘ (fun n : ℕ ↦ (n : ℝ) ^ 2) := by ext n; simp [one_div]
      rw [heq]; exact tendsto_inv_atTop_zero.comp h2
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ 2)) ?_ hsq
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs, abs_abs, eq_foldr_gaussBranch_of_rec hr_rec n]
    have hmob := GenContFract.add_foldr_gaussBranch_eq_mobius 0 (a := a) hn
      (fun j hj _ ↦ ha j hj) (hr_nn n)
    rw [Int.cast_zero, zero_add] at hmob
    rw [hmob, GenContFract.finEvalInt_eq_div 0 fun j hj _ ↦ ha j hj]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel]
    have hqm : (0 : ℝ) < GenContFract.cfDenSeq a m :=
      Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun j hj _ ↦ ha j hj)
    have hqm1 : (0 : ℝ) < GenContFract.cfDenSeq a (m + 1) :=
      Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun j hj _ ↦ ha j hj)
    have hden_pos : 0 < (GenContFract.cfDenSeq a (m + 1) : ℝ) +
        r (m + 1) * (GenContFract.cfDenSeq a m : ℝ) :=
      add_pos_of_pos_of_nonneg hqm1 (mul_nonneg (hr_nn _) hqm.le)
    have hcas : (GenContFract.cfNumSeqInt 0 a m : ℝ) * (GenContFract.cfDenSeq a (m + 1) : ℝ) -
        (GenContFract.cfNumSeqInt 0 a (m + 1) : ℝ) * (GenContFract.cfDenSeq a m : ℝ) =
        (-1 : ℝ) ^ (m + 1) := by
      exact_mod_cast GenContFract.cfNumSeqInt_mul_cfDenSeq_sub 0 a m
    have hdiff : ((GenContFract.cfNumSeqInt 0 a (m + 1) : ℝ) +
          r (m + 1) * (GenContFract.cfNumSeqInt 0 a m : ℝ)) /
          ((GenContFract.cfDenSeq a (m + 1) : ℝ) + r (m + 1) * (GenContFract.cfDenSeq a m : ℝ)) -
          (GenContFract.cfNumSeqInt 0 a (m + 1) : ℝ) / (GenContFract.cfDenSeq a (m + 1) : ℝ) =
        r (m + 1) * (-1 : ℝ) ^ (m + 1) /
          ((GenContFract.cfDenSeq a (m + 1) : ℝ) *
            ((GenContFract.cfDenSeq a (m + 1) : ℝ) +
              r (m + 1) * (GenContFract.cfDenSeq a m : ℝ))) := by
      field_simp [hqm1.ne', hden_pos.ne']; linear_combination r (m + 1) * hcas
    rw [hdiff, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_nonneg (hr_nn _), abs_of_pos (mul_pos hqm1 hden_pos)]
    have hlin : ((m + 1 : ℕ) : ℝ) ≤ (GenContFract.cfDenSeq a (m + 1) : ℝ) := by
      exact_mod_cast GenContFract.le_cfDenSeq (a := a) (n := m + 1) fun j hj _ ↦ ha j hj
    have hden_ge : ((m + 1 : ℕ) : ℝ) ≤
        (GenContFract.cfDenSeq a (m + 1) : ℝ) + r (m + 1) * (GenContFract.cfDenSeq a m : ℝ) :=
      hlin.trans (le_add_of_nonneg_right (mul_nonneg (hr_nn _) hqm.le))
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    calc r (m + 1) / ((GenContFract.cfDenSeq a (m + 1) : ℝ) *
          ((GenContFract.cfDenSeq a (m + 1) : ℝ) + r (m + 1) * (GenContFract.cfDenSeq a m : ℝ)))
        ≤ 1 / ((GenContFract.cfDenSeq a (m + 1) : ℝ) *
          ((GenContFract.cfDenSeq a (m + 1) : ℝ) + r (m + 1) * (GenContFract.cfDenSeq a m : ℝ))) :=
          div_le_div_of_nonneg_right (hr_le1 _) (mul_pos hqm1 hden_pos).le
      _ ≤ 1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
          rw [sq]; exact one_div_le_one_div_of_le (mul_pos hm1_pos hm1_pos)
            (mul_le_mul hlin hden_ge hm1_pos.le hqm1.le)
  exact tendsto_nhds_unique ((tendsto_iff_norm_sub_tendsto_zero).mpr (by
    simpa [Real.norm_eq_abs, abs_sub_comm] using htend)) (GenContFract.tendsto_finEvalInt 0 ha)

/-- Every real number with bounded partial quotients satisfies Conjecture C3. -/
theorem unreachableKhinchinSpeedAt_of_hasBoundedPartialQuotients {a : ℝ}
    (h : a.HasBoundedPartialQuotients) : UnreachableKhinchinSpeedAt a := by
  obtain ⟨ha, M, hM⟩ := Real.hasBoundedPartialQuotients_iff.mp h
  rw [unreachableKhinchinSpeedAt_iff_tendsto_partialQuotient_div_log_den]
  refine ⟨ha, squeeze_zero' ?_ ?_
    (tendsto_const_nhds (x := (M : ℝ)).div_atTop (tendsto_log_den_convergent ha))⟩
  · filter_upwards [eventually_log_den_convergent_pos ha] with k hlog
    exact div_nonneg (Nat.cast_nonneg _) hlog.le
  · filter_upwards [eventually_log_den_convergent_pos ha] with k hlog
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hM k)) hlog.le

/-- Every quadratic irrational satisfies `Real.HasBoundedPartialQuotients`. -/
theorem hasBoundedPartialQuotients_of_isQuadraticIrrational {a : ℝ}
    (h : Real.IsQuadraticIrrational a) : a.HasBoundedPartialQuotients :=
  TauCeti.badlyApproximable_iff_hasBoundedPartialQuotients.mp h.badlyApproximable

/-- Every quadratic irrational satisfies `HasLinearPartialQuotientBound`. -/
theorem hasLinearPartialQuotientBound_of_isQuadraticIrrational {a : ℝ}
    (h : Real.IsQuadraticIrrational a) : HasLinearPartialQuotientBound a :=
  hasLinearPartialQuotientBound_of_hasBoundedPartialQuotients
    (hasBoundedPartialQuotients_of_isQuadraticIrrational h)

/-- Every quadratic irrational satisfies `HasBoundedArithmeticMeans`. -/
theorem hasBoundedArithmeticMeans_of_isQuadraticIrrational {a : ℝ}
    (h : Real.IsQuadraticIrrational a) : HasBoundedArithmeticMeans a :=
  hasBoundedArithmeticMeans_of_hasBoundedPartialQuotients
    (hasBoundedPartialQuotients_of_isQuadraticIrrational h)

/-- Every quadratic irrational satisfies Conjecture C3 (`UnreachableKhinchinSpeedAt`). -/
theorem unreachableKhinchinSpeedAt_of_isQuadraticIrrational {a : ℝ}
    (h : Real.IsQuadraticIrrational a) : UnreachableKhinchinSpeedAt a :=
  unreachableKhinchinSpeedAt_of_hasBoundedPartialQuotients
    (hasBoundedPartialQuotients_of_isQuadraticIrrational h)

/-- Every quadratic irrational satisfies `StrongKhinchinBoundedAwayAt`. -/
theorem strongKhinchinBoundedAwayAt_of_isQuadraticIrrational {a : ℝ}
    (h : Real.IsQuadraticIrrational a) : StrongKhinchinBoundedAwayAt a :=
  (unreachableKhinchinSpeedAt_of_isQuadraticIrrational h).strongKhinchinBoundedAwayAt

/-- Every quadratic irrational satisfies `LangClassicalSpeedAt`. -/
theorem langClassicalSpeedAt_of_isQuadraticIrrational {a : ℝ}
    (h : Real.IsQuadraticIrrational a) : LangClassicalSpeedAt a :=
  (unreachableKhinchinSpeedAt_of_isQuadraticIrrational h).langClassicalSpeedAt

/-- Comprehensive witness at `√2`: satisfies `UnreachableKhinchinSpeedAt`,
`StrongKhinchinBoundedAwayAt`, `LangClassicalSpeedAt`, `HasLinearPartialQuotientBound`,
`HasBoundedArithmeticMeans`, and fails Lévy's uniform `0.7 ^ n` error bound. -/
theorem sqrt_two_approximationSpeed_witness :
    UnreachableKhinchinSpeedAt √2 ∧ StrongKhinchinBoundedAwayAt √2 ∧ LangClassicalSpeedAt √2 ∧
      HasLinearPartialQuotientBound √2 ∧ HasBoundedArithmeticMeans √2 ∧
      ¬ ∃ C : ℝ, ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
        |empiricalPrefixProb √2 n s - Real.logb 2 (1 + s)| ≤ C * (0.7 : ℝ) ^ (n + 1) :=
  ⟨unreachableKhinchinSpeedAt_of_isQuadraticIrrational Real.isQuadraticIrrational_sqrt_two,
    strongKhinchinBoundedAwayAt_of_isQuadraticIrrational Real.isQuadraticIrrational_sqrt_two,
    langClassicalSpeedAt_of_isQuadraticIrrational Real.isQuadraticIrrational_sqrt_two,
    hasLinearPartialQuotientBound_of_isQuadraticIrrational Real.isQuadraticIrrational_sqrt_two,
    hasBoundedArithmeticMeans_of_isQuadraticIrrational Real.isQuadraticIrrational_sqrt_two,
    not_levy_error_bound_empirical_of_hasLinearPartialQuotientBound
      (hasLinearPartialQuotientBound_of_isQuadraticIrrational Real.isQuadraticIrrational_sqrt_two)⟩

end Papers.arxiv_2208_14359
