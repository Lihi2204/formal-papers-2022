module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Tyrovolas, Prodromos Vasileios
   Mekikis, Sotiris A Tegos, Panagiotis D Diamantoulakis, Christos K Liaskos, George K
   Karagiannidis, "Energy-Aware Design of UAV-mounted RIS Networks for IoT Data Collection",
   arXiv:2208.06016 (v1), https://arxiv.org/abs/2208.06016. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# Beta-Binomial and Slotted-ALOHA Code-Combining Combinatorial Identities

This module formalizes the exact combinatorial and finite-horizon probability identities
underlying the performance analysis of UAV-mounted RIS IoT data collection with truncated
Code Combining (CC) and Slotted ALOHA in `arXiv:2208.06016v1`:

1. **Beta-Binomial Alternating Sum & Algebraic Collapse**:
   - `betaBinomialAltSum`: the alternating sum
     `∑ nu ∈ Finset.range (mu + 1), (mu.choose nu : ℝ) * (-1) ^ (mu - nu) / (kb + mu - nu)`.
   - `betaBinomialAltSum_eq`: closed-form Beta evaluation
     `((kb - 1)! * mu! : ℝ) / ((kb + mu)! : ℝ)` for `1 ≤ kb`.
   - `ccRoundTripleSum`, `ccRoundTripleSum_eq_sub`, `ccRoundTripleSum_one_eq`: exact
     algebraic collapse of the triple-sum CC round coverage expression to a difference of
     consecutive partial sums (and the `l = 1` boundary formula missing the `0`-th term).

2. **Finite Slotted-ALOHA Slot-Collision Measure & Binomial Hitting-Time Laws**:
   - `slotCleanMeasure`: the `L`-slot Bernoulli(`q`) product probability measure on
     `Fin L → Bool` recording collision-free slots (`true`).
   - `isProbabilityMeasure_slotCleanMeasure`: probability-measure theorem.
   - `cleanPrefixCount`: count of collision-free slots in the first `t` slots.
   - `measureReal_cleanPrefixCount_eq` & `measureReal_cleanHitting_eq`: exact binomial
     laws for prefix clean-slot counts and `j`-th clean-slot hitting times at slot `i`.

3. **Slotted-ALOHA + Truncated CC Normalization & Statement Discrepancies**:
   - `roundTerminationProb`, `sum_roundTerminationProb_eq_one`: exact round-termination
     distribution over `1 ≤ i ≤ L` and proof that its sum equals `1` for every `1 ≤ L`.
   - `macSuccessProb`, `macSuccessProb_add_allFail_eq_one`, `macAvgTransmissions`: exact
     MAC decoding-success probability and average transmission count.
   - `paperRoundTerminationProb`, `paperMacAvgTransmissions`, `paperMacSuccessProb`:
     the un-binomialed formulas written in the paper, proofs that they agree with the
     binomial formulas for `L ≤ 2`, and explicit counterexamples at `L = 3` (`q = 1/2`,
     `pc 1 = 1/2`, `pc 2 = 4/5`, `pc 3 = 9/10`) where the un-binomialed termination weights
     sum to `7/8 < 1` and strictly underestimate both average transmissions and success
     probability.

## Source correspondence (`arXiv:2208.06016v1`)

- Section III-C (`\label{analysis}`), Eq. `\eqref{psucL}`: `ccRoundTripleSum`,
  `ccRoundTripleSum_eq_sub`, `ccRoundTripleSum_one_eq`.
- Section III-A & III-C (`\label{aloha}`): `slotCleanMeasure`, `cleanPrefixCount`,
  `measureReal_cleanPrefixCount_eq`, `measureReal_cleanHitting_eq`.
- Section III-C, Eqs. (33)–(37) (`\label{psuc4}`): `roundTerminationProb`,
  `sum_roundTerminationProb_eq_one`, `macSuccessProb`, `macSuccessProb_add_allFail_eq_one`,
  `macAvgTransmissions`, and comparison with `paperRoundTerminationProb`,
  `paperMacAvgTransmissions`, `paperMacSuccessProb`.

## Formalization notes

- In Eq. (26) (`\eqref{psucL}`, `l = 1`), the first sum starts at `j = 1` instead of `j = 0`,
  omitting the `0`-th summand (`ccRoundTripleSum_one_eq`).
- In the MAC throughput analysis (Eqs. (33)–(37)), the binomial coefficients counting the
  positions of collision-free slots across rounds are omitted, which agrees with the exact
  combinatorial expressions for `L ≤ 2` (`paperRoundTerminationProb_eq_of_le_two`,
  `paperMacAvgTransmissions_eq_of_le_two`, `paperMacSuccessProb_eq_of_le_two`) but yields a
  sub-normalized round-termination weight family (`sum < 1`) and strictly smaller success
  probability and average transmission count for `L ≥ 3`
  (`sum_paperRoundTerminationProb_three_lt_one`, `paperMacAvgTransmissions_three_lt`,
  `paperMacSuccessProb_three_lt`).
-/

@[expose] public section

namespace Papers.arxiv_2208_06016

noncomputable section

open MeasureTheory
open scoped Finset

/-! ### 1. Beta-Binomial Alternating Sum & Algebraic Collapse -/

/-- Alternating binomial sum arising in the Code-Combining gamma convolution integral:
`∑ ν = 0..μ, choose μ ν * (-1)^(μ - ν) / (kb + μ - ν)`. -/
def betaBinomialAltSum (kb mu : ℕ) : ℝ :=
  ∑ nu ∈ Finset.range (mu + 1),
    (mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu) / (kb + mu - nu : ℝ)

/-- Definitional unfolding of `betaBinomialAltSum`. -/
theorem betaBinomialAltSum_def (kb mu : ℕ) :
    betaBinomialAltSum kb mu =
      ∑ nu ∈ Finset.range (mu + 1),
        (mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu) / (kb + mu - nu : ℝ) :=
  rfl

private lemma integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, Nat.succ_ne_zero, ne_eq,
      not_false_eq_true, zero_pow, sub_zero, Nat.factorial_zero, Nat.cast_one, add_zero,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    have ha : (a : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    field_simp
  | succ b ih =>
    let u : ℝ → ℝ := fun t ↦ (1 - t) ^ (b + 1)
    let u' : ℝ → ℝ := fun t ↦ -((b + 1 : ℝ) * (1 - t) ^ b)
    let v : ℝ → ℝ := fun t ↦ t ^ (a + 1) / (a + 1 : ℝ)
    let v' : ℝ → ℝ := fun t ↦ t ^ a
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' x) x := by
      intro x _
      have h0 := ((hasDerivAt_id x).const_sub (1 : ℝ)).pow (b + 1)
      convert h0 using 1
      · ext t
        simp [u]
      · dsimp [u']
        push_cast
        ring
    have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' x) x := by
      intro x _
      have h0 := (hasDerivAt_pow (a + 1) x).div_const ((a : ℝ) + 1)
      convert h0 using 1
      dsimp [v']
      push_cast
      field_simp
    have hu' : IntervalIntegrable u' volume 0 1 :=
      (by fun_prop : Continuous u').intervalIntegrable 0 1
    have hv' : IntervalIntegrable v' volume 0 1 :=
      (by fun_prop : Continuous v').intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hlhs : ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (b + 1) =
        ∫ x in (0 : ℝ)..1, u x * v' x := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp [u, v']
      ring
    have hrhs : ∫ x in (0 : ℝ)..1, u' x * v x =
        -((b + 1 : ℝ) / (a + 1 : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ (a + 1) * (1 - t) ^ b := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp [u', v]
      ring
    rw [hlhs, hibp, hrhs, ih (a + 1)]
    have hu1 : u 1 = 0 := by simp [u]
    have hv0 : v 0 = 0 := by simp [v]
    rw [hu1, hv0, zero_mul, mul_zero, sub_self, zero_sub, neg_mul_eq_neg_mul, neg_neg]
    have hfa : ((a + 1).factorial : ℝ) = ((a : ℝ) + 1) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfb : ((b + 1).factorial : ℝ) = ((b : ℝ) + 1) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hab : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hfa, hfb, hab]
    field_simp

/-- Closed-form Beta evaluation of `betaBinomialAltSum`: for `1 ≤ kb` and any `mu : ℕ`,
`betaBinomialAltSum kb mu = ((kb - 1)! * mu! : ℝ) / ((kb + mu)! : ℝ)`. -/
@[simp, grind =]
theorem betaBinomialAltSum_eq {kb : ℕ} (hkb : 1 ≤ kb) (mu : ℕ) :
    betaBinomialAltSum kb mu =
      ((kb - 1).factorial * mu.factorial : ℝ) / ((kb + mu).factorial : ℝ) := by
  have hint : ∫ t in (0 : ℝ)..1, t ^ (kb - 1) * (1 - t) ^ mu = betaBinomialAltSum kb mu := by
    have hexp : ∀ t : ℝ, t ^ (kb - 1) * (1 - t) ^ mu =
        ∑ nu ∈ Finset.range (mu + 1),
          ((mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu)) * t ^ (kb - 1 + (mu - nu)) := by
      intro t
      have hbin : (1 - t) ^ mu =
          ∑ nu ∈ Finset.range (mu + 1),
            (1 : ℝ) ^ nu * (-t) ^ (mu - nu) * (mu.choose nu : ℝ) := by
        simpa [sub_eq_add_neg] using add_pow (1 : ℝ) (-t) mu
      rw [hbin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun nu _ ↦ ?_
      rw [one_pow, one_mul, show (-t) = (-1 : ℝ) * t by ring, mul_pow, pow_add]
      ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum fun nu _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦
        ((mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu)) * t ^ (kb - 1 + (mu - nu))).intervalIntegrable
        0 1]
    rw [betaBinomialAltSum_def]
    refine Finset.sum_congr rfl fun nu hnu ↦ ?_
    have hnu_le : nu ≤ mu := Nat.lt_succ_iff.mp (Finset.mem_range.mp hnu)
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero]
    have hden : ((kb - 1 + (mu - nu) : ℕ) : ℝ) + 1 = (kb + mu - nu : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hnu_le, Nat.cast_sub hkb, Nat.cast_one]
      ring
    rw [hden, mul_one_div]
  rw [← hint, integral_pow_mul_one_sub_pow (kb - 1) mu,
    show kb - 1 + mu + 1 = kb + mu by omega]

/-- Triple-sum Code-Combining coverage expression at round `l` with integer shape `kb`. -/
def ccRoundTripleSum (θ w R : ℝ) (l kb : ℕ) (a : ℕ → ℝ) : ℝ :=
  let ka := (l - 1) * kb
  (θ / (R ^ 2 * w)) * (∑ j ∈ Finset.Ico 1 kb, a j - ∑ i ∈ Finset.Ico 1 ka, a i) +
    (1 / (Real.Gamma (kb : ℝ) * θ ^ kb)) *
      ∑ mu ∈ Finset.range ka,
        (1 / ((mu.factorial : ℝ) * θ ^ mu)) *
          ∑ nu ∈ Finset.range (mu + 1),
            (mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu) * w ^ (kb + mu) /
              ((kb + mu - nu : ℝ) * R ^ 2) * (θ / w) ^ (mu + kb + 1) *
              ((mu + kb).factorial : ℝ) * a (mu + kb)

/-- Definitional unfolding of `ccRoundTripleSum`. -/
theorem ccRoundTripleSum_def (θ w R : ℝ) (l kb : ℕ) (a : ℕ → ℝ) :
    ccRoundTripleSum θ w R l kb a =
      (θ / (R ^ 2 * w)) *
          (∑ j ∈ Finset.Ico 1 kb, a j - ∑ i ∈ Finset.Ico 1 ((l - 1) * kb), a i) +
        (1 / (Real.Gamma (kb : ℝ) * θ ^ kb)) *
          ∑ mu ∈ Finset.range ((l - 1) * kb),
            (1 / ((mu.factorial : ℝ) * θ ^ mu)) *
              ∑ nu ∈ Finset.range (mu + 1),
                (mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu) * w ^ (kb + mu) /
                  ((kb + mu - nu : ℝ) * R ^ 2) * (θ / w) ^ (mu + kb + 1) *
                  ((mu + kb).factorial : ℝ) * a (mu + kb) :=
  rfl

/-- Algebraic collapse of `ccRoundTripleSum` for `2 ≤ l` and `1 ≤ kb`: the alternating
double sum telescopes with the initial partial sums to `(θ / (R^2 * w))` times the
difference of partial sums `∑ i < l * kb, a i - ∑ i < (l - 1) * kb, a i`. -/
@[simp, grind =]
theorem ccRoundTripleSum_eq_sub {θ w R : ℝ} {l kb : ℕ}
    (hl : 2 ≤ l) (hkb : 1 ≤ kb) (hθ : θ ≠ 0) (hw : w ≠ 0) (hR : R ≠ 0) (a : ℕ → ℝ) :
    ccRoundTripleSum θ w R l kb a =
      (θ / (R ^ 2 * w)) *
        (∑ i ∈ Finset.range (l * kb), a i - ∑ i ∈ Finset.range ((l - 1) * kb), a i) := by
  rw [ccRoundTripleSum_def, Finset.mul_sum]
  set ka := (l - 1) * kb
  have hgam : Real.Gamma (kb : ℝ) = ((kb - 1).factorial : ℝ) := by
    have hkb_eq : (kb : ℝ) = ((kb - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hkb).symm
    rw [hkb_eq, Real.Gamma_nat_eq_factorial]
  have hsum :
      (∑ mu ∈ Finset.range ka,
        (1 / (Real.Gamma (kb : ℝ) * θ ^ kb)) *
          ((1 / ((mu.factorial : ℝ) * θ ^ mu)) *
            ∑ nu ∈ Finset.range (mu + 1),
              (mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu) * w ^ (kb + mu) /
                ((kb + mu - nu : ℝ) * R ^ 2) * (θ / w) ^ (mu + kb + 1) *
                ((mu + kb).factorial : ℝ) * a (mu + kb))) =
        (θ / (R ^ 2 * w)) * ∑ mu ∈ Finset.range ka, a (mu + kb) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    have hinner :
        (∑ nu ∈ Finset.range (mu + 1),
          (mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu) * w ^ (kb + mu) /
            ((kb + mu - nu : ℝ) * R ^ 2) * (θ / w) ^ (mu + kb + 1) *
            ((mu + kb).factorial : ℝ) * a (mu + kb)) =
          betaBinomialAltSum kb mu *
            (w ^ (kb + mu) / R ^ 2 * (θ / w) ^ (mu + kb + 1) *
              ((mu + kb).factorial : ℝ) * a (mu + kb)) := by
      rw [betaBinomialAltSum_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun nu _ ↦ ?_
      have hterm :
          (mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu) * w ^ (kb + mu) /
              ((kb + mu - nu : ℝ) * R ^ 2) * (θ / w) ^ (mu + kb + 1) *
              ((mu + kb).factorial : ℝ) * a (mu + kb) =
            ((mu.choose nu : ℝ) * (-1 : ℝ) ^ (mu - nu) / (kb + mu - nu : ℝ)) *
              (w ^ (kb + mu) / R ^ 2 * (θ / w) ^ (mu + kb + 1) *
                ((mu + kb).factorial : ℝ) * a (mu + kb)) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
      exact hterm
    rw [hinner, betaBinomialAltSum_eq hkb mu, hgam]
    have hkbf : ((kb - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (kb - 1))
    have hmuf : (mu.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero mu)
    have hkmf : ((kb + mu).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (kb + mu))
    have hcomm : kb + mu = mu + kb := add_comm kb mu
    have hexp : mu + kb + 1 = (kb + mu) + 1 := by omega
    rw [hexp, div_pow, pow_succ, pow_succ, ← hcomm]
    field_simp
    rw [← pow_add θ kb mu]
    ring
  rw [hsum, ← mul_add]
  congr 1
  have hshift : ∑ mu ∈ Finset.range ka, a (mu + kb) = ∑ i ∈ Finset.Ico kb (l * kb), a i := by
    have hlkb : l * kb - kb = ka := by
      rw [← Nat.sub_one_mul]
    rw [Finset.sum_Ico_eq_sum_range, hlkb]
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [add_comm kb mu]
  have hkb_le : kb ≤ l * kb := Nat.le_mul_of_pos_left kb (by omega)
  have hconsec :
      ∑ j ∈ Finset.Ico 1 kb, a j + ∑ i ∈ Finset.Ico kb (l * kb), a i =
        ∑ i ∈ Finset.Ico 1 (l * kb), a i :=
    Finset.sum_Ico_consecutive a hkb hkb_le
  have hlkb_pos : 0 < l * kb := Nat.mul_pos (by omega) hkb
  have hka_pos : 0 < ka := Nat.mul_pos (Nat.sub_pos_of_lt hl) hkb
  rw [hshift, ← add_sub_right_comm, hconsec,
    Finset.sum_range_eq_add_Ico a hlkb_pos, Finset.sum_range_eq_add_Ico a hka_pos]
  ring

/-- Boundary identity for `ccRoundTripleSum` at `l = 1`: when `1 ≤ kb`, the triple sum
reduces to `(θ / (R^2 * w)) * (∑ i ∈ Finset.range kb, a i - a 0)`. -/
@[simp, grind =]
theorem ccRoundTripleSum_one_eq (θ w R : ℝ) {kb : ℕ} (hkb : 1 ≤ kb) (a : ℕ → ℝ) :
    ccRoundTripleSum θ w R 1 kb a =
      (θ / (R ^ 2 * w)) * (∑ i ∈ Finset.range kb, a i - a 0) := by
  rw [ccRoundTripleSum_def]
  simp only [Nat.sub_self, zero_mul, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
  have hico : Finset.Ico 1 0 = ∅ := Finset.Ico_eq_empty_of_le (by omega)
  rw [hico, Finset.sum_empty, sub_zero, Finset.sum_range_eq_add_Ico a hkb]
  ring

/-! ### 2. Finite Slotted-ALOHA Slot-Collision Measure & Binomial Hitting-Time Laws -/

/-- Product probability measure on `Fin L → Bool` where each slot is independently
collision-free (`true`) with probability `q` and experiences a collision (`false`) with
probability `1 - q`. -/
def slotCleanMeasure (L : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Measure (Fin L → Bool) :=
  Measure.pi fun _ : Fin L ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨q, ⟨hq0, hq1⟩⟩

/-- Definitional unfolding of `slotCleanMeasure`. -/
theorem slotCleanMeasure_def (L : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    slotCleanMeasure L q hq0 hq1 =
      Measure.pi fun _ : Fin L ↦
        ProbabilityTheory.bernoulliMeasure true false ⟨q, ⟨hq0, hq1⟩⟩ :=
  rfl

/-- `slotCleanMeasure L q hq0 hq1` is a probability measure. -/
theorem isProbabilityMeasure_slotCleanMeasure (L : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (slotCleanMeasure L q hq0 hq1) := by
  rw [slotCleanMeasure_def]
  infer_instance

/-- Number of collision-free (`true`) slots among the first `t` slots of `c : Fin L → Bool`. -/
def cleanPrefixCount {L : ℕ} (c : Fin L → Bool) (t : ℕ) : ℕ :=
  #{s : Fin L | s.1 < t ∧ c s = true}

/-- Definitional unfolding of `cleanPrefixCount`. -/
theorem cleanPrefixCount_def {L : ℕ} (c : Fin L → Bool) (t : ℕ) :
    cleanPrefixCount c t = #{s : Fin L | s.1 < t ∧ c s = true} :=
  rfl

/-- Zero prefix slots contain zero collision-free transmissions. -/
@[simp, grind =]
theorem cleanPrefixCount_zero {L : ℕ} (c : Fin L → Bool) :
    cleanPrefixCount c 0 = 0 := by
  simp [cleanPrefixCount_def]

private def boolFunEquivFinset (L : ℕ) : (Fin L → Bool) ≃ Finset (Fin L) where
  toFun c := Finset.univ.filter fun s ↦ c s = true
  invFun A s := decide (s ∈ A)
  left_inv c := by ext s; simp
  right_inv A := by ext s; simp

private lemma sum_powerset_filter_card {α : Type*}
    (S : Finset α) (q : ℝ) (m : ℕ) (hm : m ≤ S.card) :
    (∑ A ∈ S.powerset,
      if A.card = m then q ^ A.card * (1 - q) ^ (S.card - A.card) else 0) =
      (S.card.choose m : ℝ) * q ^ m * (1 - q) ^ (S.card - m) := by
  classical
  rw [← Finset.sum_filter]
  have hfilt : S.powerset.filter (fun A ↦ A.card = m) = S.powersetCard m := by
    ext A
    simp [Finset.mem_powersetCard]
  rw [hfilt]
  have hcongr :
      (∑ A ∈ S.powersetCard m, q ^ A.card * (1 - q) ^ (S.card - A.card)) =
        ∑ _A ∈ S.powersetCard m, q ^ m * (1 - q) ^ (S.card - m) := by
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [(Finset.mem_powersetCard.mp hA).2]
  rw [hcongr, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
    ← Nat.sub_add_cancel hm]
  ring

private lemma sum_powerset_filter_subset {α : Type*} [DecidableEq α]
    (W B : Finset α) (hBW : B ⊆ W) (q : ℝ) :
    (∑ A ∈ W.powerset,
      if B ⊆ A then q ^ A.card * (1 - q) ^ (W.card - A.card) else 0) =
      q ^ B.card := by
  rw [← Finset.sum_filter]
  have hbij :
      (∑ A ∈ W.powerset.filter (fun A ↦ B ⊆ A),
        q ^ A.card * (1 - q) ^ (W.card - A.card)) =
        ∑ A₃ ∈ (W \ B).powerset,
          q ^ B.card * (q ^ A₃.card * (1 - q) ^ ((W \ B).card - A₃.card)) := by
    refine Finset.sum_bij'
      (fun A _ ↦ A \ B)
      (fun A₃ _ ↦ B ∪ A₃)
      ?_ ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powerset] at hA
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hA.1 le_rfl)
    · intro A₃ hA₃
      rw [Finset.mem_powerset] at hA₃
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset hBW (hA₃.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro A hA
      rw [Finset.mem_filter] at hA
      exact Finset.union_sdiff_of_subset hA.2
    · intro A₃ hA₃
      rw [Finset.mem_powerset] at hA₃
      exact Finset.union_sdiff_cancel_left (disjoint_sdiff_self_right.mono_right hA₃)
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powerset] at hA
      have hdisj : Disjoint B (A \ B) := disjoint_sdiff_self_right
      have hcard : A.card = B.card + (A \ B).card := by
        rw [← Finset.card_union_of_disjoint hdisj, Finset.union_sdiff_of_subset hA.2]
      have hsdiff : W.card - A.card = (W \ B).card - (A \ B).card := by
        rw [Finset.card_sdiff_of_subset hBW, hcard]
        omega
      rw [hsdiff, hcard, pow_add]
      ring
  rw [hbij, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow q (1 - q) (W \ B)]
  simp

private lemma sum_finset_inter_card_subset {L : ℕ}
    (S B : Finset (Fin L)) (hSB : Disjoint S B) (q : ℝ) (m : ℕ) (hm : m ≤ S.card) :
    (∑ A : Finset (Fin L),
      if (A ∩ S).card = m ∧ B ⊆ A then q ^ A.card * (1 - q) ^ (L - A.card) else 0) =
      (S.card.choose m : ℝ) * (1 - q) ^ (S.card - m) * q ^ (m + B.card) := by
  let W : Finset (Fin L) := Finset.univ \ S
  have hSW : Disjoint S W := disjoint_sdiff_self_right
  have hBW : B ⊆ W := Finset.subset_sdiff.mpr ⟨Finset.subset_univ B, hSB.symm⟩
  have hcardSW : S.card + W.card = L := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have hle : S.card ≤ L := by
      simpa [Fintype.card_fin] using Finset.card_le_univ S
    omega
  have hbij :
      (∑ A : Finset (Fin L),
        if (A ∩ S).card = m ∧ B ⊆ A then q ^ A.card * (1 - q) ^ (L - A.card) else 0) =
        ∑ p ∈ S.powerset ×ˢ W.powerset,
          (if p.1.card = m then q ^ p.1.card * (1 - q) ^ (S.card - p.1.card) else 0) *
            (if B ⊆ p.2 then q ^ p.2.card * (1 - q) ^ (W.card - p.2.card) else 0) := by
    refine Finset.sum_bij'
      (fun A _ ↦ (A ∩ S, A ∩ W))
      (fun p _ ↦ p.1 ∪ p.2)
      ?_ ?_ ?_ ?_ ?_
    · intro A _
      exact Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
         Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    · intro _ _
      exact Finset.mem_univ _
    · intro A _
      rw [← Finset.inter_union_distrib_left,
        Finset.union_sdiff_of_subset (Finset.subset_univ S), Finset.inter_univ]
    · rintro ⟨A₁, A₂⟩ hp
      simp only [Finset.mem_product, Finset.mem_powerset] at hp
      apply Prod.ext
      · dsimp only
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.1,
          Finset.disjoint_iff_inter_eq_empty.mp (hSW.mono_right hp.2).symm, Finset.union_empty]
      · dsimp only
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.2,
          Finset.disjoint_iff_inter_eq_empty.mp (hSW.mono_left hp.1), Finset.empty_union]
    · intro A _
      have hdisj : Disjoint (A ∩ S) (A ∩ W) :=
        hSW.mono Finset.inter_subset_right Finset.inter_subset_right
      have hA_eq : A = (A ∩ S) ∪ (A ∩ W) := by
        rw [← Finset.inter_union_distrib_left,
          Finset.union_sdiff_of_subset (Finset.subset_univ S), Finset.inter_univ]
      have hcardA : A.card = (A ∩ S).card + (A ∩ W).card := by
        conv_lhs => rw [hA_eq]
        exact Finset.card_union_of_disjoint hdisj
      have hBA : B ⊆ A ↔ B ⊆ A ∩ W :=
        ⟨fun hBA' ↦ Finset.subset_inter hBA' hBW, fun h ↦ h.trans Finset.inter_subset_left⟩
      have hs1 : (A ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
      have hs2 : (A ∩ W).card ≤ W.card := Finset.card_le_card Finset.inter_subset_right
      have hrem : L - A.card = (S.card - (A ∩ S).card) + (W.card - (A ∩ W).card) := by
        omega
      simp only [hBA]
      by_cases hmA : (A ∩ S).card = m <;> by_cases hB : B ⊆ A ∩ W <;>
        simp only [hmA, hB, and_self, and_true, and_false, ↓reduceIte, mul_zero, zero_mul]
      rw [hrem, hcardA, hmA, pow_add, pow_add]
      ring
  rw [hbij, Finset.sum_product]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_powerset_filter_card S q m hm, sum_powerset_filter_subset W B hBW q, pow_add]
  ring

/-- Probability mass of a single slot-outcome trajectory `c : Fin L → Bool` under
`slotCleanMeasure L q hq0 hq1`. -/
@[simp]
theorem slotCleanMeasure_real_singleton {L : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (c : Fin L → Bool) :
    (slotCleanMeasure L q hq0 hq1).real {c} =
      ∏ s : Fin L, if c s = true then q else 1 - q := by
  rw [measureReal_def, slotCleanMeasure_def, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [← measureReal_def]
  cases hcs : c s
  · simp [ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem]
  · simp [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem]

private lemma slotCleanMeasure_real_filter {L : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : Finset (Fin L) → Prop) [DecidablePred P] :
    (slotCleanMeasure L q hq0 hq1).real
        {c : Fin L → Bool | P (Finset.univ.filter fun s ↦ c s = true)} =
      ∑ A : Finset (Fin L), if P A then q ^ A.card * (1 - q) ^ (L - A.card) else 0 := by
  classical
  have hprob : IsProbabilityMeasure (slotCleanMeasure L q hq0 hq1) :=
    isProbabilityMeasure_slotCleanMeasure L q hq0 hq1
  let E : Finset (Fin L → Bool) :=
    Finset.univ.filter fun c ↦ P (Finset.univ.filter fun s ↦ c s = true)
  have hset :
      {c : Fin L → Bool | P (Finset.univ.filter fun s ↦ c s = true)} =
        (E : Set (Fin L → Bool)) := by
    ext c
    simp [E]
  rw [hset, ← sum_measureReal_singleton E]
  have hsumE :
      (∑ c ∈ E, (slotCleanMeasure L q hq0 hq1).real {c}) =
        ∑ c : Fin L → Bool,
          if P (Finset.univ.filter fun s ↦ c s = true) then
            ∏ s : Fin L, (if c s = true then q else 1 - q)
          else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs
    · simp [slotCleanMeasure_real_singleton]
    · rfl
  rw [hsumE]
  refine Fintype.sum_equiv (boolFunEquivFinset L) _ _ fun c ↦ ?_
  dsimp [boolFunEquivFinset]
  split_ifs with hP
  · let A := Finset.univ.filter fun s ↦ c s = true
    have hite :
        (fun s : Fin L ↦ if c s = true then q else 1 - q) =
          fun s ↦ if s ∈ A then q else 1 - q := by
      ext s
      dsimp only [A]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hA : (Finset.univ : Finset (Fin L)).filter (fun s ↦ s ∈ A) = A := by
      ext s
      simp
    have hAc : (Finset.univ : Finset (Fin L)).filter (fun s ↦ s ∉ A) = Finset.univ \ A := by
      ext s
      simp
    rw [hite, Finset.prod_ite, hA, hAc, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
  · rfl

private lemma card_filter_lt_eq {L t : ℕ} (ht : t ≤ L) :
    ((Finset.univ : Finset (Fin L)).filter fun s ↦ s.1 < t).card = t := by
  trans (Finset.range t).card
  · refine Finset.card_bij
      (fun s _ ↦ s.1)
      ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter] at hs
      exact Finset.mem_range.mpr hs.2
    · intro s₁ _ s₂ _ h
      exact Fin.ext h
    · intro k hk
      exact ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) ht⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
  · exact Finset.card_range t

/-- Binomial law for the number of collision-free slots in the first `t` slots (`t ≤ L`,
`m ≤ t`). -/
@[simp]
theorem measureReal_cleanPrefixCount_eq {L : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {t m : ℕ} (ht : t ≤ L) (hm : m ≤ t) :
    (slotCleanMeasure L q hq0 hq1).real {c | cleanPrefixCount c t = m} =
      (t.choose m : ℝ) * (1 - q) ^ (t - m) * q ^ m := by
  let S : Finset (Fin L) := Finset.univ.filter fun s ↦ s.1 < t
  have hScard : S.card = t := card_filter_lt_eq ht
  have hev : {c : Fin L → Bool | cleanPrefixCount c t = m} =
      {c : Fin L → Bool | ((Finset.univ.filter fun s ↦ c s = true) ∩ S).card = m ∧ ∅ ⊆
        Finset.univ.filter fun s ↦ c s = true} := by
    ext c
    have hsub :
        (Finset.univ.filter fun s : Fin L ↦ s.1 < t ∧ c s = true) =
          (Finset.univ.filter fun s : Fin L ↦ c s = true) ∩ S := by
      ext s
      simp [S, and_comm]
    simp only [Set.mem_ofPred_eq, Finset.empty_subset, and_true, cleanPrefixCount_def, hsub]
  rw [hev, slotCleanMeasure_real_filter hq0 hq1
    (fun A ↦ (A ∩ S).card = m ∧ ∅ ⊆ A),
    sum_finset_inter_card_subset S ∅ (Finset.disjoint_empty_right S) q m (hScard.symm ▸ hm),
    hScard, Finset.card_empty, add_zero]

/-- Hitting-time law for the `j`-th collision-free slot occurring at slot `i` (`1 ≤ j ≤ i ≤ L`):
the prefix of `i - 1` slots has `j - 1` collision-free slots and slot `i` is collision-free. -/
@[simp]
theorem measureReal_cleanHitting_eq {L : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {i j : ℕ} (hi1 : 1 ≤ i) (hiL : i ≤ L) (hj1 : 1 ≤ j) (hji : j ≤ i) :
    (slotCleanMeasure L q hq0 hq1).real
        {c | cleanPrefixCount c (i - 1) = j - 1 ∧ c ⟨i - 1, by omega⟩ = true} =
      ((i - 1).choose (j - 1) : ℝ) * (1 - q) ^ (i - j) * q ^ j := by
  let s₀ : Fin L := ⟨i - 1, by omega⟩
  let S : Finset (Fin L) := Finset.univ.filter fun s ↦ s.1 < i - 1
  let B : Finset (Fin L) := {s₀}
  have hScard : S.card = i - 1 := card_filter_lt_eq (by omega)
  have hSB : Disjoint S B := by
    rw [Finset.disjoint_singleton_right, Finset.mem_filter]
    intro h
    exact Nat.lt_irrefl (i - 1) h.2
  have hev :
      {c : Fin L → Bool | cleanPrefixCount c (i - 1) = j - 1 ∧ c s₀ = true} =
        {c : Fin L → Bool |
          ((Finset.univ.filter fun s ↦ c s = true) ∩ S).card = j - 1 ∧
            B ⊆ Finset.univ.filter fun s ↦ c s = true} := by
    ext c
    have hsub :
        (Finset.univ.filter fun s : Fin L ↦ s.1 < i - 1 ∧ c s = true) =
          (Finset.univ.filter fun s : Fin L ↦ c s = true) ∩ S := by
      ext s
      simp [S, and_comm]
    simp only [Set.mem_ofPred_eq, cleanPrefixCount_def, hsub, B, Finset.singleton_subset_iff,
      Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hev, slotCleanMeasure_real_filter hq0 hq1
    (fun A ↦ (A ∩ S).card = j - 1 ∧ B ⊆ A),
    sum_finset_inter_card_subset S B hSB q (j - 1) (hScard.symm ▸ Nat.sub_le_sub_right hji 1),
    hScard]
  have hBcard : B.card = 1 := Finset.card_singleton s₀
  rw [hBcard, show (i - 1) - (j - 1) = i - j by omega, show (j - 1) + 1 = j by omega]

/-! ### 3. Slotted-ALOHA + Truncated CC Normalization & Statement Discrepancies -/

/-- Round-termination probability at slot `i` (`1 ≤ i ≤ L`) for truncated Code Combining
with maximum `L` transmissions, collision-free slot probability `q`, cumulative decoding
probabilities `pc`, and incremental decoding probabilities `ps`. -/
def roundTerminationProb (q : ℝ) (pc ps : ℕ → ℝ) (L i : ℕ) : ℝ :=
  if i < L then
    ∑ j ∈ Finset.Icc 1 i,
      ((i - 1).choose (j - 1) : ℝ) * (1 - q) ^ (i - j) * q ^ j * ps j
  else
    ∑ m ∈ Finset.range L,
      ((L - 1).choose m : ℝ) * (1 - q) ^ (L - 1 - m) * q ^ m * (1 - pc m)

/-- Definitional unfolding of `roundTerminationProb`. -/
theorem roundTerminationProb_def (q : ℝ) (pc ps : ℕ → ℝ) (L i : ℕ) :
    roundTerminationProb q pc ps L i =
      if i < L then
        ∑ j ∈ Finset.Icc 1 i,
          ((i - 1).choose (j - 1) : ℝ) * (1 - q) ^ (i - j) * q ^ j * ps j
      else
        ∑ m ∈ Finset.range L,
          ((L - 1).choose m : ℝ) * (1 - q) ^ (L - 1 - m) * q ^ m * (1 - pc m) :=
  rfl

/-- Evaluation of `roundTerminationProb` for strict interior rounds `i < L`. -/
@[simp, grind =]
theorem roundTerminationProb_of_lt {q : ℝ} {pc ps : ℕ → ℝ} {L i : ℕ} (hi : i < L) :
    roundTerminationProb q pc ps L i =
      ∑ j ∈ Finset.Icc 1 i,
        ((i - 1).choose (j - 1) : ℝ) * (1 - q) ^ (i - j) * q ^ j * ps j := by
  rw [roundTerminationProb_def]
  split_ifs
  rfl

/-- Evaluation of `roundTerminationProb` at the truncation boundary `L ≤ i`. -/
@[simp, grind =]
theorem roundTerminationProb_of_le {q : ℝ} {pc ps : ℕ → ℝ} {L i : ℕ} (hi : L ≤ i) :
    roundTerminationProb q pc ps L i =
      ∑ m ∈ Finset.range L,
        ((L - 1).choose m : ℝ) * (1 - q) ^ (L - 1 - m) * q ^ m * (1 - pc m) := by
  rw [roundTerminationProb_def]
  split_ifs
  · omega
  · rfl

/-- Overall packet decoding success probability across at most `L` transmission rounds. -/
def macSuccessProb (q : ℝ) (ps : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 L,
    ∑ j ∈ Finset.Icc 1 i,
      ((i - 1).choose (j - 1) : ℝ) * (1 - q) ^ (i - j) * q ^ j * ps j

/-- Definitional unfolding of `macSuccessProb`. -/
theorem macSuccessProb_def (q : ℝ) (ps : ℕ → ℝ) (L : ℕ) :
    macSuccessProb q ps L =
      ∑ i ∈ Finset.Icc 1 L,
        ∑ j ∈ Finset.Icc 1 i,
          ((i - 1).choose (j - 1) : ℝ) * (1 - q) ^ (i - j) * q ^ j * ps j :=
  rfl

private lemma sum_binomial_one_sub_sub (q : ℝ) (pc : ℕ → ℝ) (n : ℕ) :
    (∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) * (1 - q) ^ (n - m) * q ^ m * (1 - pc m)) =
      1 - ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) * (1 - q) ^ (n - m) * q ^ m * pc m := by
  have hone :
      (∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) * (1 - q) ^ (n - m) * q ^ m) = 1 := by
    calc
      (∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) * (1 - q) ^ (n - m) * q ^ m)
        = ∑ m ∈ Finset.range (n + 1),
            q ^ m * (1 - q) ^ (n - m) * (n.choose m : ℝ) := by
          refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = (q + (1 - q)) ^ n := (add_pow q (1 - q) n).symm
      _ = 1 := by simp
  have hsub :
      (∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) * (1 - q) ^ (n - m) * q ^ m * (1 - pc m)) =
        (∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) * (1 - q) ^ (n - m) * q ^ m) -
        (∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) * (1 - q) ^ (n - m) * q ^ m * pc m) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsub, hone]

private lemma pascal_step_identity (q : ℝ) (pc : ℕ → ℝ) (hpc0 : pc 0 = 0) (n : ℕ) :
    (∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) * (1 - q) ^ (n - m) * q ^ (m + 1) * (pc (m + 1) - pc m)) +
      (∑ m ∈ Finset.range (n + 2),
        ((n + 1).choose m : ℝ) * (1 - q) ^ (n + 1 - m) * q ^ m * (1 - pc m)) =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) * (1 - q) ^ (n - m) * q ^ m * (1 - pc m) := by
  rw [sum_binomial_one_sub_sub q pc (n + 1), sum_binomial_one_sub_sub q pc n]
  have hpas :
      (∑ m ∈ Finset.range (n + 2),
        ((n + 1).choose m : ℝ) * (1 - q) ^ (n + 1 - m) * q ^ m * pc m) =
        (∑ k ∈ Finset.range (n + 1),
          (n.choose (k + 1) : ℝ) * (1 - q) ^ (n - k) * q ^ (k + 1) * pc (k + 1)) +
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (1 - q) ^ (n - k) * q ^ (k + 1) * pc (k + 1)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_zero, mul_one, hpc0,
      mul_zero, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, add_comm ((n.choose k : ℝ))]
    simp only [Nat.succ_sub_succ_eq_sub]
    ring
  have hshift :
      (∑ k ∈ Finset.range (n + 1),
        (n.choose (k + 1) : ℝ) * (1 - q) ^ (n - k) * q ^ (k + 1) * pc (k + 1)) =
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) * (1 - q) ^ (n + 1 - m) * q ^ m * pc m := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
      Nat.cast_zero, zero_mul, zero_mul, zero_mul, add_zero]
    symm
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_zero, mul_one, hpc0,
      mul_zero, add_zero, Nat.succ_sub_succ_eq_sub]
  rw [hpas, hshift]
  have hcomb :
      (∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) * (1 - q) ^ (n - m) * q ^ (m + 1) * pc m) +
      (∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) * (1 - q) ^ (n + 1 - m) * q ^ m * pc m) =
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) * (1 - q) ^ (n - m) * q ^ m * pc m := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [show n + 1 - m = (n - m) + 1 by omega, pow_succ, pow_succ]
    ring
  have hdiff :
      (∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) * (1 - q) ^ (n - m) * q ^ (m + 1) * (pc (m + 1) - pc m)) =
        (∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) * (1 - q) ^ (n - m) * q ^ (m + 1) * pc (m + 1)) -
        (∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) * (1 - q) ^ (n - m) * q ^ (m + 1) * pc m) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  linarith

private lemma macSuccessProb_add_allFail_eq_one_aux (q : ℝ) (pc ps : ℕ → ℝ)
    (hpc0 : pc 0 = 0) (hps : ∀ j, 1 ≤ j → ps j = pc j - pc (j - 1)) (n : ℕ) :
    macSuccessProb q ps n +
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) * (1 - q) ^ (n - m) * q ^ m * (1 - pc m) = 1 := by
  induction n with
  | zero =>
    simp [macSuccessProb_def, hpc0]
  | succ n ih =>
    have hmac :
        macSuccessProb q ps (n + 1) =
          macSuccessProb q ps n +
            ∑ m ∈ Finset.range (n + 1),
              (n.choose m : ℝ) * (1 - q) ^ (n - m) * q ^ (m + 1) * (pc (m + 1) - pc m) := by
      rw [macSuccessProb_def, macSuccessProb_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      congr 1
      have hico : Finset.Icc 1 (n + 1) = Finset.Ico 1 (n + 2) := rfl
      rw [hico, Finset.sum_Ico_eq_sum_range, show n + 2 - 1 = n + 1 by omega]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hps (1 + m) (by omega), Nat.add_sub_cancel n 1, show 1 + m - 1 = m by omega,
        show n + 1 - (1 + m) = n - m by omega, show 1 + m = m + 1 by omega]
    rw [hmac, add_assoc, pascal_step_identity q pc hpc0 n, ih]

/-- Normalization identity for the MAC success probability plus the `(L + 1)`-term
all-failure probability: their sum equals `1` for every `1 ≤ L`. -/
theorem macSuccessProb_add_allFail_eq_one (q : ℝ) (pc ps : ℕ → ℝ)
    (hpc0 : pc 0 = 0) (hps : ∀ j, 1 ≤ j → ps j = pc j - pc (j - 1))
    {L : ℕ} (hL : 1 ≤ L) :
    macSuccessProb q ps L +
      ∑ m ∈ Finset.range (L + 1),
        (L.choose m : ℝ) * (1 - q) ^ (L - m) * q ^ m * (1 - pc m) = 1 := by
  induction L, hL using Nat.le_induction with
  | base => exact macSuccessProb_add_allFail_eq_one_aux q pc ps hpc0 hps 1
  | succ k _ _ => exact macSuccessProb_add_allFail_eq_one_aux q pc ps hpc0 hps (k + 1)

/-- Normalization identity for the round-termination distribution: for any `1 ≤ L`,
`∑ i ∈ Finset.Icc 1 L, roundTerminationProb q pc ps L i = 1`. -/
@[simp, grind =]
theorem sum_roundTerminationProb_eq_one (q : ℝ) (pc ps : ℕ → ℝ)
    (hpc0 : pc 0 = 0) (hps : ∀ j, 1 ≤ j → ps j = pc j - pc (j - 1))
    {L : ℕ} (hL : 1 ≤ L) :
    ∑ i ∈ Finset.Icc 1 L, roundTerminationProb q pc ps L i = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), roundTerminationProb_of_le le_rfl]
  have hprefix :
      (∑ i ∈ Finset.Icc 1 n, roundTerminationProb q pc ps (n + 1) i) = macSuccessProb q ps n := by
    rw [macSuccessProb_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact roundTerminationProb_of_lt (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  rw [hprefix]
  exact macSuccessProb_add_allFail_eq_one_aux q pc ps hpc0 hps n

/-- Average number of transmissions under truncated Code Combining with maximum `L` rounds. -/
def macAvgTransmissions (q : ℝ) (pc ps : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 L, (i : ℝ) * roundTerminationProb q pc ps L i

/-- Definitional unfolding of `macAvgTransmissions`. -/
theorem macAvgTransmissions_def (q : ℝ) (pc ps : ℕ → ℝ) (L : ℕ) :
    macAvgTransmissions q pc ps L =
      ∑ i ∈ Finset.Icc 1 L, (i : ℝ) * roundTerminationProb q pc ps L i :=
  rfl

/-- Un-binomialed round-termination expression written in the source preprint. -/
def paperRoundTerminationProb (q : ℝ) (pc ps : ℕ → ℝ) (L i : ℕ) : ℝ :=
  if i < L then
    ∑ j ∈ Finset.Icc 1 i, (1 - q) ^ (i - j) * q ^ j * ps j
  else
    ∑ m ∈ Finset.range L, (1 - q) ^ (L - 1 - m) * q ^ m * (1 - pc m)

/-- Definitional unfolding of `paperRoundTerminationProb`. -/
theorem paperRoundTerminationProb_def (q : ℝ) (pc ps : ℕ → ℝ) (L i : ℕ) :
    paperRoundTerminationProb q pc ps L i =
      if i < L then
        ∑ j ∈ Finset.Icc 1 i, (1 - q) ^ (i - j) * q ^ j * ps j
      else
        ∑ m ∈ Finset.range L, (1 - q) ^ (L - 1 - m) * q ^ m * (1 - pc m) :=
  rfl

/-- Evaluation of `paperRoundTerminationProb` for `i < L`. -/
@[simp, grind =]
theorem paperRoundTerminationProb_of_lt {q : ℝ} {pc ps : ℕ → ℝ} {L i : ℕ} (hi : i < L) :
    paperRoundTerminationProb q pc ps L i =
      ∑ j ∈ Finset.Icc 1 i, (1 - q) ^ (i - j) * q ^ j * ps j := by
  rw [paperRoundTerminationProb_def]
  split_ifs
  rfl

/-- Evaluation of `paperRoundTerminationProb` for `L ≤ i`. -/
@[simp, grind =]
theorem paperRoundTerminationProb_of_le {q : ℝ} {pc ps : ℕ → ℝ} {L i : ℕ} (hi : L ≤ i) :
    paperRoundTerminationProb q pc ps L i =
      ∑ m ∈ Finset.range L, (1 - q) ^ (L - 1 - m) * q ^ m * (1 - pc m) := by
  rw [paperRoundTerminationProb_def]
  split_ifs
  · omega
  · rfl

/-- Explicit `m = 0` split of `roundTerminationProb` at `i = L` (`1 ≤ L`, `pc 0 = 0`). -/
theorem roundTerminationProb_at_truncation (q : ℝ) (pc ps : ℕ → ℝ)
    (hpc0 : pc 0 = 0) {L : ℕ} (hL : 1 ≤ L) :
    roundTerminationProb q pc ps L L =
      (∑ m ∈ Finset.Ico 1 L,
        ((L - 1).choose m : ℝ) * (1 - q) ^ (L - 1 - m) * q ^ m * (1 - pc m)) +
        (1 - q) ^ (L - 1) := by
  rw [roundTerminationProb_of_le le_rfl, Finset.sum_range_eq_add_Ico _ hL]
  simp only [Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_zero, mul_one, hpc0, one_mul]
  ring

/-- Explicit `m = 0` split of `paperRoundTerminationProb` at `i = L` (`1 ≤ L`, `pc 0 = 0`). -/
theorem paperRoundTerminationProb_at_truncation (q : ℝ) (pc ps : ℕ → ℝ)
    (hpc0 : pc 0 = 0) {L : ℕ} (hL : 1 ≤ L) :
    paperRoundTerminationProb q pc ps L L =
      (∑ m ∈ Finset.Ico 1 L, (1 - q) ^ (L - 1 - m) * q ^ m * (1 - pc m)) +
        (1 - q) ^ (L - 1) := by
  rw [paperRoundTerminationProb_of_le le_rfl, Finset.sum_range_eq_add_Ico _ hL]
  simp only [tsub_zero, pow_zero, mul_one, hpc0]
  ring

/-- Un-binomialed average transmission count written in the source preprint. -/
def paperMacAvgTransmissions (q : ℝ) (pc ps : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 L, (i : ℝ) * paperRoundTerminationProb q pc ps L i

/-- Definitional unfolding of `paperMacAvgTransmissions`. -/
theorem paperMacAvgTransmissions_def (q : ℝ) (pc ps : ℕ → ℝ) (L : ℕ) :
    paperMacAvgTransmissions q pc ps L =
      ∑ i ∈ Finset.Icc 1 L, (i : ℝ) * paperRoundTerminationProb q pc ps L i :=
  rfl

/-- Un-binomialed overall decoding success probability written in the source preprint. -/
def paperMacSuccessProb (q : ℝ) (ps : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 L,
    ∑ j ∈ Finset.Icc 1 i, (1 - q) ^ (i - j) * q ^ j * ps j

/-- Definitional unfolding of `paperMacSuccessProb`. -/
theorem paperMacSuccessProb_def (q : ℝ) (ps : ℕ → ℝ) (L : ℕ) :
    paperMacSuccessProb q ps L =
      ∑ i ∈ Finset.Icc 1 L,
        ∑ j ∈ Finset.Icc 1 i, (1 - q) ^ (i - j) * q ^ j * ps j :=
  rfl

private lemma choose_eq_one_of_le_one {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ a) :
    (a.choose b : ℝ) = 1 := by
  interval_cases a <;> interval_cases b <;> norm_num

/-- Agreement of the un-binomialed and binomial round-termination formulas for `L ≤ 2`. -/
theorem paperRoundTerminationProb_eq_of_le_two {L : ℕ} (hL : L ≤ 2)
    (q : ℝ) (pc ps : ℕ → ℝ) (i : ℕ) :
    paperRoundTerminationProb q pc ps L i = roundTerminationProb q pc ps L i := by
  by_cases hi : i < L
  · rw [paperRoundTerminationProb_of_lt hi, roundTerminationProb_of_lt hi]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [choose_eq_one_of_le_one (by omega) (by omega), one_mul]
  · have hLi : L ≤ i := Nat.not_lt.mp hi
    rw [paperRoundTerminationProb_of_le hLi, roundTerminationProb_of_le hLi]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [choose_eq_one_of_le_one (by omega) (by omega), one_mul]

/-- Agreement of the un-binomialed and binomial average transmission formulas for `L ≤ 2`. -/
theorem paperMacAvgTransmissions_eq_of_le_two {L : ℕ} (hL : L ≤ 2)
    (q : ℝ) (pc ps : ℕ → ℝ) :
    paperMacAvgTransmissions q pc ps L = macAvgTransmissions q pc ps L := by
  rw [paperMacAvgTransmissions_def, macAvgTransmissions_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [paperRoundTerminationProb_eq_of_le_two hL]

/-- Agreement of the un-binomialed and binomial MAC success probability formulas for `L ≤ 2`. -/
theorem paperMacSuccessProb_eq_of_le_two {L : ℕ} (hL : L ≤ 2)
    (q : ℝ) (ps : ℕ → ℝ) :
    paperMacSuccessProb q ps L = macSuccessProb q ps L := by
  rw [paperMacSuccessProb_def, macSuccessProb_def]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hi hj
  rw [choose_eq_one_of_le_one (by omega) (by omega), one_mul]

/-- Counterexample cumulative decoding probabilities at `L = 3`:
`pc 0 = 0`, `pc 1 = 1/2`, `pc 2 = 4/5`, `pc 3 = 9/10`. -/
def counterexamplePc : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 2
  | 2 => 4 / 5
  | _ => 9 / 10

/-- Definitional unfolding of `counterexamplePc`. -/
theorem counterexamplePc_def (m : ℕ) :
    counterexamplePc m =
      match m with
      | 0 => 0
      | 1 => 1 / 2
      | 2 => 4 / 5
      | _ => 9 / 10 :=
  rfl

/-- Counterexample incremental decoding probabilities `ps j = pc j - pc (j - 1)`. -/
def counterexamplePs (j : ℕ) : ℝ :=
  counterexamplePc j - counterexamplePc (j - 1)

/-- Definitional unfolding of `counterexamplePs`. -/
theorem counterexamplePs_def (j : ℕ) :
    counterexamplePs j = counterexamplePc j - counterexamplePc (j - 1) :=
  rfl

private lemma sum_icc_one_three (f : ℕ → ℝ) : ∑ i ∈ Finset.Icc 1 3, f i = f 1 + f 2 + f 3 := by
  have h : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  rw [h]
  simp [add_assoc]

private lemma sum_icc_one_two (f : ℕ → ℝ) : ∑ i ∈ Finset.Icc 1 2, f i = f 1 + f 2 := by
  have h : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  rw [h]
  simp

private lemma sum_icc_one_one (f : ℕ → ℝ) : ∑ i ∈ Finset.Icc 1 1, f i = f 1 := by
  have h : (Finset.Icc 1 1 : Finset ℕ) = {1} := by decide
  rw [h]
  simp

private lemma sum_range_three (f : ℕ → ℝ) : ∑ i ∈ Finset.range 3, f i = f 0 + f 1 + f 2 := by
  have h : (Finset.range 3 : Finset ℕ) = {0, 1, 2} := by decide
  rw [h]
  simp [add_assoc]

/-- Counterexample at `L = 3`: the un-binomialed round-termination weights sum to `7/8 < 1`. -/
theorem sum_paperRoundTerminationProb_three_lt_one :
    ∑ i ∈ Finset.Icc 1 3,
      paperRoundTerminationProb (1 / 2) counterexamplePc counterexamplePs 3 i < 1 := by
  simp_rw [sum_icc_one_three, paperRoundTerminationProb_of_lt (by omega : 1 < 3),
    paperRoundTerminationProb_of_lt (by omega : 2 < 3),
    paperRoundTerminationProb_of_le (by omega : 3 ≤ 3),
    sum_icc_one_one, sum_icc_one_two, sum_range_three,
    counterexamplePs_def, counterexamplePc_def]
  norm_num

/-- Counterexample at `L = 3`: the un-binomialed average transmission formula is strictly
smaller than the binomial average transmission formula. -/
theorem paperMacAvgTransmissions_three_lt :
    paperMacAvgTransmissions (1 / 2) counterexamplePc counterexamplePs 3 <
      macAvgTransmissions (1 / 2) counterexamplePc counterexamplePs 3 := by
  simp_rw [paperMacAvgTransmissions_def, macAvgTransmissions_def, sum_icc_one_three,
    paperRoundTerminationProb_of_lt (by omega : 1 < 3),
    paperRoundTerminationProb_of_lt (by omega : 2 < 3),
    paperRoundTerminationProb_of_le (by omega : 3 ≤ 3),
    roundTerminationProb_of_lt (by omega : 1 < 3),
    roundTerminationProb_of_lt (by omega : 2 < 3),
    roundTerminationProb_of_le (by omega : 3 ≤ 3),
    sum_icc_one_one, sum_icc_one_two, sum_range_three,
    counterexamplePs_def, counterexamplePc_def]
  norm_num

/-- Counterexample at `L = 3`: the un-binomialed MAC decoding success probability is
strictly smaller than the binomial MAC decoding success probability. -/
theorem paperMacSuccessProb_three_lt :
    paperMacSuccessProb (1 / 2) counterexamplePs 3 <
      macSuccessProb (1 / 2) counterexamplePs 3 := by
  simp_rw [paperMacSuccessProb_def, macSuccessProb_def, sum_icc_one_three,
    sum_icc_one_one, sum_icc_one_two,
    counterexamplePs_def, counterexamplePc_def]
  norm_num

/-- Joint existential witness at `L = 3` with valid `[0, 1]` probability parameters and
monotone cumulative decoding probabilities showing all three strict discrepancies
simultaneously. -/
theorem exists_counterexample_three :
    ∃ (q : ℝ) (pc ps : ℕ → ℝ),
      0 < q ∧ q < 1 ∧ pc 0 = 0 ∧ Monotone pc ∧ (∀ m, 0 ≤ pc m ∧ pc m ≤ 1) ∧
      (∀ j, 1 ≤ j → ps j = pc j - pc (j - 1)) ∧
      (∑ i ∈ Finset.Icc 1 3, paperRoundTerminationProb q pc ps 3 i < 1) ∧
      paperMacAvgTransmissions q pc ps 3 < macAvgTransmissions q pc ps 3 ∧
      paperMacSuccessProb q ps 3 < macSuccessProb q ps 3 := by
  refine ⟨1 / 2, counterexamplePc, counterexamplePs, by norm_num, by norm_num, rfl, ?_, ?_,
    fun j _ ↦ rfl, sum_paperRoundTerminationProb_three_lt_one,
    paperMacAvgTransmissions_three_lt, paperMacSuccessProb_three_lt⟩
  · intro a b hab
    rcases le_or_gt a 2 with ha | ha <;> rcases le_or_gt b 2 with hb | hb
    · interval_cases a <;> interval_cases b <;> simp [counterexamplePc_def] <;> norm_num
    · interval_cases a <;>
        obtain ⟨k, rfl⟩ : ∃ k, b = k + 3 := ⟨b - 3, by omega⟩ <;>
        simp [counterexamplePc_def] <;> norm_num
    · omega
    · obtain ⟨k₁, rfl⟩ : ∃ k₁, a = k₁ + 3 := ⟨a - 3, by omega⟩
      obtain ⟨k₂, rfl⟩ : ∃ k₂, b = k₂ + 3 := ⟨b - 3, by omega⟩
      simp [counterexamplePc_def]
  · intro m
    rcases le_or_gt m 2 with hm | hm
    · interval_cases m <;> simp [counterexamplePc_def] <;> norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      simp [counterexamplePc_def]
      norm_num

end

end Papers.arxiv_2208_06016
