module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Wang, He Chen, "Age of Information in
   Reservation Multi-Access Networks with Stochastic Arrivals", arXiv:2206.00874 (v1),
   https://arxiv.org/abs/2206.00874. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Renewal.DiscreteHittingBlocks

/-!
# Geometric Moments and Discrete I.I.D. Hitting-Time Renewal Blocks

This module recalls the canonical discrete hitting-time renewal infrastructure from
`PaperLib.Probability.Renewal.DiscreteHittingBlocks` inside `namespace Papers.arxiv_2206_00874`
under standard Lean axioms:

1. First and second moments (and `L²` membership) of `ProbabilityTheory.geometricMeasure p`.
2. Successive hitting times, inter-hit renewal gaps, and i.i.d. renewal blocks on the countable
   product probability space `Measure.infinitePi (fun _ : ℕ ↦ μ)`.
3. A strong law of large numbers for 1-dependent functions of consecutive renewal blocks.

## Main declarations

- `integrable_geometricMeasure_cast`, `integrable_geometricMeasure_sq`,
  `memLp_two_geometricMeasure_cast`, `integral_geometricMeasure_cast`,
  `integral_geometricMeasure_sq`, `integral_geometricMeasure_succ`,
  `integral_geometricMeasure_succ_sq`: integrability, `L²` membership, and first/second moments of
  `ProbabilityTheory.geometricMeasure p` and its shifted trial count `n + 1`.
- `infinitelyOften`, `firstHitFrom`, `hitTime`, `renewalGap`, `renewalBlock` (with API lemmas
  `mem_infinitelyOften_iff`, `firstHitFrom_def`, `firstHitFrom_eq_find`,
  `firstHitFrom_eq_zero_of_not_exists`, `hitTime_zero`, `hitTime_succ`, `renewalGap_zero`,
  `renewalGap_succ`, `renewalBlock_def`, `hitTime_mem_of_infinitelyOften`, `hitTime_strictMono`,
  `hitTime_succ_eq`, `no_hit_between_of_infinitelyOften`, `no_hit_before_zero_of_infinitelyOften`).
- `cycleMeasure` (`cycleMeasure_def`, `isProbabilityMeasure_cycleMeasure`), `ae_infinitelyOften`,
  `measurable_firstHitFrom`, `measurable_hitTime`, `measurable_renewalGap`,
  `measurable_renewalBlock`, `map_renewalBlocks_eq_infinitePi`, `hasLaw_renewalBlock`,
  `iIndepFun_renewalBlock`, and `strong_law_one_dependent_ae`.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2206_00874

section GeometricMoments

/-- The natural-to-real coercion is integrable with respect to `geometricMeasure p`
for every nonzero success probability `p`. -/
theorem integrable_geometricMeasure_cast (p : unitInterval) (hp : p ≠ 0) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (ProbabilityTheory.geometricMeasure p) :=
  ProbabilityTheory.integrable_geometricMeasure_cast p hp

/-- The square of the natural-to-real coercion is integrable with respect to
`geometricMeasure p` for every nonzero success probability `p`. -/
theorem integrable_geometricMeasure_sq (p : unitInterval) (hp : p ≠ 0) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (ProbabilityTheory.geometricMeasure p) :=
  ProbabilityTheory.integrable_geometricMeasure_sq p hp

/-- The natural-to-real coercion belongs to `L²` of `geometricMeasure p`
for every nonzero success probability `p`. -/
theorem memLp_two_geometricMeasure_cast (p : unitInterval) (hp : p ≠ 0) :
    MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (ProbabilityTheory.geometricMeasure p) :=
  ProbabilityTheory.memLp_two_geometricMeasure_cast p hp

/-- The mean of `geometricMeasure p` (number of failures before first success)
equals `(1 - p) / p`. -/
theorem integral_geometricMeasure_cast (p : unitInterval) (hp : p ≠ 0) :
    ∫ n : ℕ, (n : ℝ) ∂ProbabilityTheory.geometricMeasure p = (1 - (p : ℝ)) / (p : ℝ) :=
  ProbabilityTheory.integral_geometricMeasure_cast p hp

/-- The second moment of `geometricMeasure p` equals `(p^2 - 3p + 2) / p^2`. -/
theorem integral_geometricMeasure_sq (p : unitInterval) (hp : p ≠ 0) :
    ∫ n : ℕ, (n : ℝ) ^ 2 ∂ProbabilityTheory.geometricMeasure p =
      ((p : ℝ) ^ 2 - 3 * (p : ℝ) + 2) / (p : ℝ) ^ 2 :=
  ProbabilityTheory.integral_geometricMeasure_sq p hp

/-- The mean of `n + 1` under `geometricMeasure p` (number of trials up to and
including the first success) equals `1 / p`. -/
theorem integral_geometricMeasure_succ (p : unitInterval) (hp : p ≠ 0) :
    ∫ n : ℕ, ((n + 1 : ℕ) : ℝ) ∂ProbabilityTheory.geometricMeasure p = 1 / (p : ℝ) :=
  ProbabilityTheory.integral_geometricMeasure_succ p hp

/-- The second moment of `n + 1` under `geometricMeasure p` equals `(2 - p) / p^2`. -/
theorem integral_geometricMeasure_succ_sq (p : unitInterval) (hp : p ≠ 0) :
    ∫ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 ∂ProbabilityTheory.geometricMeasure p =
      (2 - (p : ℝ)) / (p : ℝ) ^ 2 :=
  ProbabilityTheory.integral_geometricMeasure_succ_sq p hp

end GeometricMoments

section DeterministicRenewal

variable {E : Type*}

/-- The event that an infinite sequence `ω : ℕ → E` visits the set `A` infinitely often. -/
abbrev infinitelyOften (A : Set E) : Set (ℕ → E) :=
  ProbabilityTheory.infinitelyOften A

/-- Membership characterization of `infinitelyOften`. -/
theorem mem_infinitelyOften_iff {A : Set E} {ω : ℕ → E} :
    ω ∈ infinitelyOften A ↔ ∀ n, ∃ k ≥ n, ω k ∈ A :=
  ProbabilityTheory.mem_infinitelyOften_iff

/-- Number of non-`A` steps starting from time `start` until the first visit to `A`
(totalized to `0` if `A` is never visited from `start` onward). -/
noncomputable abbrev firstHitFrom (A : Set E) (ω : ℕ → E) (start : ℕ) : ℕ :=
  ProbabilityTheory.firstHitFrom A ω start

/-- When `A` is visited at or after `start`, `firstHitFrom A ω start` equals `Nat.find` for any
decidability instance on the visit predicate. -/
theorem firstHitFrom_eq_find {A : Set E} {ω : ℕ → E} {start : ℕ}
    [DecidablePred fun d : ℕ ↦ ω (start + d) ∈ A]
    (h : ∃ d : ℕ, ω (start + d) ∈ A) :
    firstHitFrom A ω start = Nat.find h :=
  ProbabilityTheory.firstHitFrom_eq_find h

/-- When `A` is never visited at or after `start`, `firstHitFrom A ω start` equals `0`. -/
theorem firstHitFrom_eq_zero_of_not_exists {A : Set E} {ω : ℕ → E} {start : ℕ}
    (h : ¬ ∃ d : ℕ, ω (start + d) ∈ A) :
    firstHitFrom A ω start = 0 :=
  ProbabilityTheory.firstHitFrom_eq_zero_of_not_exists h

/-- Unfolding formula for `firstHitFrom` under arbitrary decidability instances. -/
theorem firstHitFrom_def (A : Set E) (ω : ℕ → E) (start : ℕ)
    [DecidablePred fun d : ℕ ↦ ω (start + d) ∈ A]
    [Decidable (∃ d : ℕ, ω (start + d) ∈ A)] :
    firstHitFrom A ω start =
      if h : ∃ d : ℕ, ω (start + d) ∈ A then Nat.find h else 0 :=
  ProbabilityTheory.firstHitFrom_def A ω start

/-- The `i`-th hitting time of `A` along the sample path `ω : ℕ → E` (0-indexed). -/
noncomputable abbrev hitTime (A : Set E) (ω : ℕ → E) : ℕ → ℕ :=
  ProbabilityTheory.hitTime A ω

/-- Base case `i = 0` of `hitTime`. -/
theorem hitTime_zero (A : Set E) (ω : ℕ → E) :
    hitTime A ω 0 = firstHitFrom A ω 0 :=
  ProbabilityTheory.hitTime_zero A ω

/-- Recursive step of `hitTime`. -/
theorem hitTime_succ (A : Set E) (ω : ℕ → E) (i : ℕ) :
    hitTime A ω (i + 1) = hitTime A ω i + 1 + firstHitFrom A ω (hitTime A ω i + 1) :=
  ProbabilityTheory.hitTime_succ A ω i

/-- The `i`-th inter-hit waiting gap (number of non-`A` steps before the `i`-th hit). -/
noncomputable abbrev renewalGap (A : Set E) (ω : ℕ → E) : ℕ → ℕ :=
  ProbabilityTheory.renewalGap A ω

/-- Base case `i = 0` of `renewalGap`. -/
theorem renewalGap_zero (A : Set E) (ω : ℕ → E) :
    renewalGap A ω 0 = firstHitFrom A ω 0 :=
  ProbabilityTheory.renewalGap_zero A ω

/-- Step formula of `renewalGap`. -/
theorem renewalGap_succ (A : Set E) (ω : ℕ → E) (i : ℕ) :
    renewalGap A ω (i + 1) = firstHitFrom A ω (hitTime A ω i + 1) :=
  ProbabilityTheory.renewalGap_succ A ω i

/-- The `i`-th renewal block `(gap, landing state)` at the `i`-th visit to `A`. -/
noncomputable abbrev renewalBlock (A : Set E) (ω : ℕ → E) (i : ℕ) : ℕ × E :=
  ProbabilityTheory.renewalBlock A ω i

/-- Unfolding formula for `renewalBlock`. -/
theorem renewalBlock_def (A : Set E) (ω : ℕ → E) (i : ℕ) :
    renewalBlock A ω i = (renewalGap A ω i, ω (hitTime A ω i)) :=
  ProbabilityTheory.renewalBlock_def A ω i

/-- Along any sample path visiting `A` infinitely often, the sample at every hitting time
belongs to `A`. -/
theorem hitTime_mem_of_infinitelyOften {A : Set E} {ω : ℕ → E}
    (hω : ω ∈ infinitelyOften A) (i : ℕ) : ω (hitTime A ω i) ∈ A :=
  ProbabilityTheory.hitTime_mem_of_infinitelyOften hω i

/-- The hitting times are strictly increasing. -/
theorem hitTime_strictMono (A : Set E) (ω : ℕ → E) : StrictMono (hitTime A ω) :=
  ProbabilityTheory.hitTime_strictMono A ω

/-- Recurrence relating consecutive hitting times and the intervening renewal gap. -/
theorem hitTime_succ_eq (A : Set E) (ω : ℕ → E) (i : ℕ) :
    hitTime A ω (i + 1) = hitTime A ω i + 1 + renewalGap A ω (i + 1) :=
  ProbabilityTheory.hitTime_succ_eq A ω i

/-- Along any sample path visiting `A` infinitely often, no visit to `A` occurs strictly
between consecutive hitting times. -/
theorem no_hit_between_of_infinitelyOften {A : Set E} {ω : ℕ → E}
    (hω : ω ∈ infinitelyOften A) (i t : ℕ)
    (ht1 : hitTime A ω i < t) (ht2 : t < hitTime A ω (i + 1)) : ω t ∉ A :=
  ProbabilityTheory.no_hit_between_of_infinitelyOften hω i t ht1 ht2

/-- Along any sample path visiting `A` infinitely often, no visit to `A` occurs strictly
before the zeroth hitting time. -/
theorem no_hit_before_zero_of_infinitelyOften {A : Set E} {ω : ℕ → E}
    (hω : ω ∈ infinitelyOften A) (t : ℕ) (ht : t < hitTime A ω 0) : ω t ∉ A :=
  ProbabilityTheory.no_hit_before_zero_of_infinitelyOften hω t ht

end DeterministicRenewal

section RenewalMeasure

variable {E : Type*} [MeasurableSpace E]

/-- The product distribution on `ℕ × E` of one renewal block: geometric waiting gap with
success probability `μ.real A` paired independently with `μ` conditioned on `A`. -/
noncomputable abbrev cycleMeasure (μ : Measure E) [IsProbabilityMeasure μ] (A : Set E) :
    Measure (ℕ × E) :=
  ProbabilityTheory.cycleMeasure μ A

/-- Unfolding formula for `cycleMeasure`. -/
theorem cycleMeasure_def (μ : Measure E) [IsProbabilityMeasure μ] (A : Set E) :
    cycleMeasure μ A =
      (ProbabilityTheory.geometricMeasure
        ⟨μ.real A, measureReal_nonneg, measureReal_le_one⟩).prod (ProbabilityTheory.cond μ A) :=
  ProbabilityTheory.cycleMeasure_def μ A

/-- If `μ.real A > 0`, then `cycleMeasure μ A` is a probability measure. -/
theorem isProbabilityMeasure_cycleMeasure {μ : Measure E} [IsProbabilityMeasure μ]
    {A : Set E} (hA : 0 < μ.real A) : IsProbabilityMeasure (cycleMeasure μ A) :=
  ProbabilityTheory.isProbabilityMeasure_cycleMeasure hA

variable [DiscreteMeasurableSpace E]

/-- Under an i.i.d. product measure with `μ.real A > 0`, sample paths visit `A`
infinitely often almost surely. -/
theorem ae_infinitelyOften {μ : Measure E} [IsProbabilityMeasure μ] {A : Set E}
    (hA : 0 < μ.real A) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ μ), ω ∈ infinitelyOften A :=
  ProbabilityTheory.ae_infinitelyOften hA

/-- The waiting time `firstHitFrom A · start` is measurable. -/
theorem measurable_firstHitFrom (A : Set E) (start : ℕ) :
    Measurable (fun ω : ℕ → E ↦ firstHitFrom A ω start) :=
  ProbabilityTheory.measurable_firstHitFrom A start

/-- The `i`-th hitting time `hitTime A · i` is measurable. -/
theorem measurable_hitTime (A : Set E) (i : ℕ) :
    Measurable (fun ω : ℕ → E ↦ hitTime A ω i) :=
  ProbabilityTheory.measurable_hitTime A i

/-- The `i`-th inter-hit renewal gap `renewalGap A · i` is measurable. -/
theorem measurable_renewalGap (A : Set E) (i : ℕ) :
    Measurable (fun ω : ℕ → E ↦ renewalGap A ω i) :=
  ProbabilityTheory.measurable_renewalGap A i

/-- The `i`-th renewal block `renewalBlock A · i` is measurable. -/
theorem measurable_renewalBlock (A : Set E) (i : ℕ) :
    Measurable (fun ω : ℕ → E ↦ renewalBlock A ω i) :=
  ProbabilityTheory.measurable_renewalBlock A i

variable [Countable E]

/-- The sequence of renewal blocks under `Measure.infinitePi (fun _ ↦ μ)` has the i.i.d.
product law `Measure.infinitePi (fun _ ↦ cycleMeasure μ A)`. -/
theorem map_renewalBlocks_eq_infinitePi {μ : Measure E} [IsProbabilityMeasure μ]
    {A : Set E} (hA : 0 < μ.real A) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (fun ω i ↦ renewalBlock A ω i) =
      Measure.infinitePi (fun _ : ℕ ↦ cycleMeasure μ A) :=
  ProbabilityTheory.map_renewalBlocks_eq_infinitePi hA

/-- Each renewal block `renewalBlock A · i` has distribution `cycleMeasure μ A`. -/
theorem hasLaw_renewalBlock {μ : Measure E} [IsProbabilityMeasure μ]
    {A : Set E} (hA : 0 < μ.real A) (i : ℕ) :
    ProbabilityTheory.HasLaw (fun ω ↦ renewalBlock A ω i) (cycleMeasure μ A)
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
  ProbabilityTheory.hasLaw_renewalBlock hA i

/-- The renewal blocks `(renewalBlock A · i)_{i : ℕ}` are mutually independent under
`Measure.infinitePi (fun _ ↦ μ)`. -/
theorem iIndepFun_renewalBlock {μ : Measure E} [IsProbabilityMeasure μ]
    {A : Set E} (hA : 0 < μ.real A) :
    ProbabilityTheory.iIndepFun (fun i ω ↦ renewalBlock A ω i)
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
  ProbabilityTheory.iIndepFun_renewalBlock hA

/-- Strong law of large numbers for 1-dependent functions of consecutive renewal blocks. -/
theorem strong_law_one_dependent_ae {μ : Measure E} [IsProbabilityMeasure μ]
    {A : Set E} (hA : 0 < μ.real A) (g : (ℕ × E) → (ℕ × E) → ℝ)
    (hint : Integrable (fun ω ↦ g (renewalBlock A ω 0) (renewalBlock A ω 1))
      (Measure.infinitePi (fun _ : ℕ ↦ μ))) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ μ),
      Filter.Tendsto
        (fun n : ℕ ↦
          (∑ i ∈ Finset.range n, g (renewalBlock A ω i) (renewalBlock A ω (i + 1))) / (n : ℝ))
        Filter.atTop
        (nhds (∫ ω', g (renewalBlock A ω' 0) (renewalBlock A ω' 1)
          ∂Measure.infinitePi (fun _ : ℕ ↦ μ))) :=
  ProbabilityTheory.strong_law_one_dependent_ae hA g hint

end RenewalMeasure

end Papers.arxiv_2206_00874
