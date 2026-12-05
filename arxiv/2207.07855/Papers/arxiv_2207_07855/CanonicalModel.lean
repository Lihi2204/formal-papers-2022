module

/- Source paper attribution (adapted work):
   Adapted from: Alexander Fradkov, "Dynamics and Stability under Iterated Sanctions and
   Counter-sanctions", arXiv:2207.07855 (2022-07-16), https://arxiv.org/abs/2207.07855.
   Copyright (c) 2022 Alexander Fradkov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2207_07855.StochasticStability
public import Papers.arxiv_2207_07855.StochasticAlmostSure

import Mathlib.Probability.Independence.InfinitePi

/-!
# Canonical Infinite-Product Probability Model for Stochastic Sanctions Dynamics

Constructs a genuine, non-degenerate infinite-product probability space supporting the stochastic
sanctions and counter-sanctions dynamics of `Papers.arxiv_2207_07855` and verifies that all
standing assumptions and main stability, divergence, and boundary theorem hypotheses of
`Papers.arxiv_2207_07855.Deterministic`, `Papers.arxiv_2207_07855.Stochastic`,
`Papers.arxiv_2207_07855.StochasticStability`, and
`Papers.arxiv_2207_07855.StochasticAlmostSure` hold simultaneously in the stable, unstable,
mixed, and boundary regimes.

## Main declarations

- **Canonical symmetric Bernoulli noise space**:
  - `Papers.arxiv_2207_07855.canonicalNoiseMeasure`,
    `Papers.arxiv_2207_07855.canonicalNoiseMeasure_def`,
    `Papers.arxiv_2207_07855.instIsProbabilityMeasureCanonicalNoiseMeasure`.
  - `Papers.arxiv_2207_07855.canonicalXi`, `Papers.arxiv_2207_07855.canonicalXi_def`,
    `Papers.arxiv_2207_07855.canonicalXi_zero`, `Papers.arxiv_2207_07855.canonicalXi_succ`,
    `Papers.arxiv_2207_07855.measurable_canonicalXi`,
    `Papers.arxiv_2207_07855.canonicalEta`, `Papers.arxiv_2207_07855.canonicalEta_def`,
    `Papers.arxiv_2207_07855.canonicalEta_zero`, `Papers.arxiv_2207_07855.canonicalEta_succ`,
    `Papers.arxiv_2207_07855.measurable_canonicalEta`.
  - `Papers.arxiv_2207_07855.stochasticNoiseFamily_canonical`,
    `Papers.arxiv_2207_07855.iIndepFun_canonicalNoise`,
    `Papers.arxiv_2207_07855.hasLaw_canonicalXi`,
    `Papers.arxiv_2207_07855.hasLaw_canonicalEta`,
    `Papers.arxiv_2207_07855.identDistrib_canonicalXi`,
    `Papers.arxiv_2207_07855.identDistrib_canonicalEta`,
    `Papers.arxiv_2207_07855.memLp_canonicalXi`,
    `Papers.arxiv_2207_07855.memLp_canonicalEta`,
    `Papers.arxiv_2207_07855.integral_canonicalXi_eq_zero`,
    `Papers.arxiv_2207_07855.integral_canonicalEta_eq_zero`,
    `Papers.arxiv_2207_07855.integral_canonicalXi_sq`,
    `Papers.arxiv_2207_07855.integral_canonicalEta_sq`,
    `Papers.arxiv_2207_07855.ae_canonicalXi_mem`,
    `Papers.arxiv_2207_07855.ae_canonicalEta_mem`,
    `Papers.arxiv_2207_07855.ae_abs_canonicalXi_le`,
    `Papers.arxiv_2207_07855.ae_abs_canonicalEta_le`,
    `Papers.arxiv_2207_07855.ae_add_canonicalXi_ne_zero`,
    `Papers.arxiv_2207_07855.ae_add_canonicalEta_ne_zero`,
    `Papers.arxiv_2207_07855.integrable_log_abs_add_canonicalXi`,
    `Papers.arxiv_2207_07855.integrable_log_abs_add_canonicalEta`,
    `Papers.arxiv_2207_07855.integral_log_abs_add_canonicalXi`,
    `Papers.arxiv_2207_07855.integral_log_abs_add_canonicalEta`.
- **Concrete intended-domain regime witnesses**:
  - `Papers.arxiv_2207_07855.canonical_stable_regime`: non-degenerate stable regime
    ($\alpha = \beta = \sigma_x = \sigma_y = 1/2$, $\bar q = 1/4 < 1$), verifying deterministic and
    mean-square stability criteria, mean-square convergence of `(stochasticIncV, stochasticIncW)`
    to `0`, and convergence of `(sanctionsX, sanctionsY)` to their exact cumulative limits.
  - `Papers.arxiv_2207_07855.canonical_unstable_regime`: non-degenerate unstable regime
    ($\beta = 2, \sigma_x = 1/2, \sigma_y = 1$, $\alpha = 2$, $\bar q = 85/4 > 1$), verifying
    `Papers.arxiv_2207_07855.exists_alpha_ae_and_meanSquare_divergence_of_bounded_noise` together
    with all hypotheses of
    `Papers.arxiv_2207_07855.meanSquare_divergence_of_one_lt_averagedGain`,
    `Papers.arxiv_2207_07855.ae_tendsto_atTop_of_log_integral_pos`, and
    `Papers.arxiv_2207_07855.ae_tendsto_abs_atTop_of_log_integral_pos`.
  - `Papers.arxiv_2207_07855.canonical_deterministic_stable_stochastic_unstable_regime`:
    concrete witness with $\alpha = 3/4, \beta = 1/2, \sigma_x = 1/2, \sigma_y = 1$
    ($q = 3/8 < 1 < 65/64 = \bar q$) where deterministic trajectories stabilize while stochastic
    mean-square energy diverges.
  - `Papers.arxiv_2207_07855.canonical_boundary_regime`: non-degenerate stochastic boundary
    witness ($\alpha = \beta = \sigma_x = \sigma_y = 1/\sqrt{2}$, $q = 1/2 < 1$, $\bar q = 1$),
    verifying 2-periodic second moments (`meanSquare_periodic_two_of_averagedGain_eq_one`),
    mean-square Lyapunov stability (`meanSquare_lyapunovStable_of_averagedGain_eq_one`), and
    zero 2D Lebesgue measure of the boundary curve (`volume_averagedGain_eq_one`).

## Source correspondence

- Grounded canonical model for Sections 2–4 of Alexander Fradkov, *Dynamics and Stability under
  Iterated Sanctions and Counter-sanctions*, `arXiv:2207.07855`
  (`main.tex`, lines 96–231), instantiating all standing hypotheses
  of `Papers.arxiv_2207_07855`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_07855

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

section CanonicalNoiseSpace

/-- Canonical infinite-product probability measure on `Bool × ℕ → ℝ` whose `(true, k)` coordinates
have symmetric Bernoulli law `Ber(σx, -σx, 1/2)` and whose `(false, k)` coordinates have
symmetric Bernoulli law `Ber(σy, -σy, 1/2)`. -/
noncomputable def canonicalNoiseMeasure (σx σy : ℝ) : Measure (Bool × ℕ → ℝ) :=
  Measure.infinitePi fun p : Bool × ℕ ↦
    if p.1 then bernoulliMeasure σx (-σx) ⟨1 / 2, by norm_num⟩
    else bernoulliMeasure σy (-σy) ⟨1 / 2, by norm_num⟩

/-- Definitional unfolding of `Papers.arxiv_2207_07855.canonicalNoiseMeasure`. -/
theorem canonicalNoiseMeasure_def (σx σy : ℝ) :
    canonicalNoiseMeasure σx σy =
      Measure.infinitePi fun p : Bool × ℕ ↦
        if p.1 then bernoulliMeasure σx (-σx) ⟨1 / 2, by norm_num⟩
        else bernoulliMeasure σy (-σy) ⟨1 / 2, by norm_num⟩ := by
  rfl

/-- `Papers.arxiv_2207_07855.canonicalNoiseMeasure` is a probability measure for all noise
amplitudes `σx, σy`. -/
instance instIsProbabilityMeasureCanonicalNoiseMeasure (σx σy : ℝ) :
    IsProbabilityMeasure (canonicalNoiseMeasure σx σy) := by
  rw [canonicalNoiseMeasure_def]
  infer_instance

/-- Canonical first opponent noise process `ξ n` evaluated at coordinate `(true, n - 1)` for
`n ≥ 1` (and `0` at `n = 0`). -/
noncomputable def canonicalXi (n : ℕ) (ω : Bool × ℕ → ℝ) : ℝ :=
  if n = 0 then 0 else ω (true, n - 1)

/-- Definitional unfolding of `Papers.arxiv_2207_07855.canonicalXi`. -/
theorem canonicalXi_def (n : ℕ) (ω : Bool × ℕ → ℝ) :
    canonicalXi n ω = if n = 0 then 0 else ω (true, n - 1) := by rfl

/-- Value of `Papers.arxiv_2207_07855.canonicalXi` at `n = 0`. -/
@[simp, grind =]
theorem canonicalXi_zero (ω : Bool × ℕ → ℝ) : canonicalXi 0 ω = 0 := by rfl

/-- Evaluation of `Papers.arxiv_2207_07855.canonicalXi` at `n + 1`. -/
@[simp, grind =]
theorem canonicalXi_succ (n : ℕ) (ω : Bool × ℕ → ℝ) : canonicalXi (n + 1) ω = ω (true, n) := by rfl

/-- Measurability of `Papers.arxiv_2207_07855.canonicalXi n` on `Bool × ℕ → ℝ`. -/
theorem measurable_canonicalXi (n : ℕ) : Measurable (canonicalXi n) := by
  cases n with
  | zero =>
    rw [show canonicalXi 0 = fun _ ↦ 0 from funext canonicalXi_zero]
    exact measurable_const
  | succ k =>
    rw [show canonicalXi (k + 1) = fun ω ↦ ω (true, k) from funext (canonicalXi_succ k)]
    exact measurable_pi_apply (true, k)

/-- Canonical second opponent noise process `η n` evaluated at coordinate `(false, n - 1)` for
`n ≥ 1` (and `0` at `n = 0`). -/
noncomputable def canonicalEta (n : ℕ) (ω : Bool × ℕ → ℝ) : ℝ :=
  if n = 0 then 0 else ω (false, n - 1)

/-- Definitional unfolding of `Papers.arxiv_2207_07855.canonicalEta`. -/
theorem canonicalEta_def (n : ℕ) (ω : Bool × ℕ → ℝ) :
    canonicalEta n ω = if n = 0 then 0 else ω (false, n - 1) := by rfl

/-- Value of `Papers.arxiv_2207_07855.canonicalEta` at `n = 0`. -/
@[simp, grind =]
theorem canonicalEta_zero (ω : Bool × ℕ → ℝ) : canonicalEta 0 ω = 0 := by rfl

/-- Evaluation of `Papers.arxiv_2207_07855.canonicalEta` at `n + 1`. -/
@[simp, grind =]
theorem canonicalEta_succ (n : ℕ) (ω : Bool × ℕ → ℝ) : canonicalEta (n + 1) ω = ω (false, n) := by
  rfl

/-- Measurability of `Papers.arxiv_2207_07855.canonicalEta n` on `Bool × ℕ → ℝ`. -/
theorem measurable_canonicalEta (n : ℕ) : Measurable (canonicalEta n) := by
  cases n with
  | zero =>
    rw [show canonicalEta 0 = fun _ ↦ 0 from funext canonicalEta_zero]
    exact measurable_const
  | succ k =>
    rw [show canonicalEta (k + 1) = fun ω ↦ ω (false, k) from funext (canonicalEta_succ k)]
    exact measurable_pi_apply (false, k)

/-- Under `Papers.arxiv_2207_07855.canonicalXi` and `Papers.arxiv_2207_07855.canonicalEta`,
`Papers.arxiv_2207_07855.stochasticNoiseFamily` reduces to coordinate projection `ω p`. -/
@[simp, grind =]
theorem stochasticNoiseFamily_canonical (p : Bool × ℕ) (ω : Bool × ℕ → ℝ) :
    stochasticNoiseFamily canonicalXi canonicalEta p ω = ω p := by
  rcases p with ⟨b, k⟩
  cases b <;> simp only [stochasticNoiseFamily_apply, canonicalXi_succ, canonicalEta_succ,
    Bool.false_eq_true, ↓reduceIte]

/-- Mutual independence of the canonical noise family
`Papers.arxiv_2207_07855.stochasticNoiseFamily` under
`Papers.arxiv_2207_07855.canonicalNoiseMeasure`. -/
theorem iIndepFun_canonicalNoise (σx σy : ℝ) :
    iIndepFun (stochasticNoiseFamily canonicalXi canonicalEta) (canonicalNoiseMeasure σx σy) := by
  have heq : stochasticNoiseFamily canonicalXi canonicalEta = fun p ω ↦ ω p := by
    ext p ω
    exact stochasticNoiseFamily_canonical p ω
  rw [heq, canonicalNoiseMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id

/-- For `n ≥ 1`, `Papers.arxiv_2207_07855.canonicalXi n` has symmetric Bernoulli law
`Ber(σx, -σx, 1/2)` under `Papers.arxiv_2207_07855.canonicalNoiseMeasure σx σy`. -/
theorem hasLaw_canonicalXi (σx σy : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (canonicalXi n)
      (bernoulliMeasure σx (-σx) ⟨1 / 2, by norm_num⟩) (canonicalNoiseMeasure σx σy) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨(measurable_canonicalXi (k + 1)).aemeasurable, ?_⟩
  have heq : canonicalXi (k + 1) = fun ω ↦ ω (true, k) := funext (canonicalXi_succ k)
  rw [heq, canonicalNoiseMeasure_def, Measure.infinitePi_map_eval]
  rfl

/-- For `n ≥ 1`, `Papers.arxiv_2207_07855.canonicalEta n` has symmetric Bernoulli law
`Ber(σy, -σy, 1/2)` under `Papers.arxiv_2207_07855.canonicalNoiseMeasure σx σy`. -/
theorem hasLaw_canonicalEta (σx σy : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (canonicalEta n)
      (bernoulliMeasure σy (-σy) ⟨1 / 2, by norm_num⟩) (canonicalNoiseMeasure σx σy) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨(measurable_canonicalEta (k + 1)).aemeasurable, ?_⟩
  have heq : canonicalEta (k + 1) = fun ω ↦ ω (false, k) := funext (canonicalEta_succ k)
  rw [heq, canonicalNoiseMeasure_def, Measure.infinitePi_map_eval]
  rfl

/-- Identical distribution of `Papers.arxiv_2207_07855.canonicalXi n` with
`Papers.arxiv_2207_07855.canonicalXi 1` for `n ≥ 1`. -/
theorem identDistrib_canonicalXi (σx σy : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    IdentDistrib (canonicalXi n) (canonicalXi 1)
      (canonicalNoiseMeasure σx σy) (canonicalNoiseMeasure σx σy) :=
  (hasLaw_canonicalXi σx σy hn).identDistrib (hasLaw_canonicalXi σx σy le_rfl)

/-- Identical distribution of `Papers.arxiv_2207_07855.canonicalEta n` with
`Papers.arxiv_2207_07855.canonicalEta 1` for `n ≥ 1`. -/
theorem identDistrib_canonicalEta (σx σy : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    IdentDistrib (canonicalEta n) (canonicalEta 1)
      (canonicalNoiseMeasure σx σy) (canonicalNoiseMeasure σx σy) :=
  (hasLaw_canonicalEta σx σy hn).identDistrib (hasLaw_canonicalEta σx σy le_rfl)

private lemma identDistrib_id_of_hasLaw_symmBernoulli {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {s : ℝ}
    (hX : HasLaw X (bernoulliMeasure s (-s) ⟨1 / 2, by norm_num⟩) μ) :
    IdentDistrib id X (bernoulliMeasure s (-s) ⟨1 / 2, by norm_num⟩) μ :=
  ⟨measurable_id.aemeasurable, hX.aemeasurable, by simp [hX.map_eq]⟩

private lemma memLp_two_of_hasLaw_symmBernoulli {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {s : ℝ}
    (hX : HasLaw X (bernoulliMeasure s (-s) ⟨1 / 2, by norm_num⟩) μ) :
    MemLp X 2 μ := by
  have hmem : MemLp (id : ℝ → ℝ) 2 (bernoulliMeasure s (-s) ⟨1 / 2, by norm_num⟩) := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    exact integrable_bernoulliMeasure s (-s) _ _
  exact (identDistrib_id_of_hasLaw_symmBernoulli hX).memLp_snd hmem

private lemma integral_eq_zero_of_hasLaw_symmBernoulli {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {s : ℝ}
    (hX : HasLaw X (bernoulliMeasure s (-s) ⟨1 / 2, by norm_num⟩) μ) :
    ∫ ω, X ω ∂μ = 0 := by
  rw [← (identDistrib_id_of_hasLaw_symmBernoulli hX).integral_eq, integral_bernoulliMeasure]
  simp only [smul_eq_mul, id_eq]
  ring

private lemma integral_sq_of_hasLaw_symmBernoulli {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {s : ℝ}
    (hX : HasLaw X (bernoulliMeasure s (-s) ⟨1 / 2, by norm_num⟩) μ) :
    ∫ ω, X ω ^ 2 ∂μ = s ^ 2 := by
  have hid2 := (identDistrib_id_of_hasLaw_symmBernoulli hX).sq
  rw [← hid2.integral_eq, integral_bernoulliMeasure]
  simp only [smul_eq_mul, id_eq]
  ring

private lemma ae_mem_pair_of_hasLaw_symmBernoulli {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {s : ℝ}
    (hX : HasLaw X (bernoulliMeasure s (-s) ⟨1 / 2, by norm_num⟩) μ) :
    ∀ᵐ ω ∂μ, X ω = s ∨ X ω = -s := by
  have hT : MeasurableSet ({s, -s} : Set ℝ) := (measurableSet_singleton (-s)).insert s
  have hae : ∀ᵐ z ∂bernoulliMeasure s (-s) ⟨1 / 2, by norm_num⟩, z ∈ ({s, -s} : Set ℝ) := by
    rw [ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem _ hT.compl (by simp) (by simp)
  exact (identDistrib_id_of_hasLaw_symmBernoulli hX).ae_snd hT hae

private lemma add_ne_zero_of_abs_ne_abs {a x s : ℝ} (h : |a| ≠ |s|) (hx : x = s ∨ x = -s) :
    a + x ≠ 0 := by
  intro h0
  have heq : a = -x := eq_neg_of_add_eq_zero_left h0
  rcases hx with rfl | rfl
  · exact h (by simp [heq])
  · exact h (by simp [heq])

private lemma integrable_log_abs_add_of_hasLaw_symmBernoulli {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} {s : ℝ}
    (hX : HasLaw X (bernoulliMeasure s (-s) ⟨1 / 2, by norm_num⟩) μ)
    {a : ℝ} (h : |a| ≠ |s|) :
    Integrable (fun ω ↦ Real.log |a + X ω|) μ := by
  have hc : 0 < min |a + s| |a - s| := lt_min
    (abs_pos.mpr (add_ne_zero_of_abs_ne_abs h (Or.inl rfl)))
    (abs_pos.mpr (by rw [sub_eq_add_neg]; exact add_ne_zero_of_abs_ne_abs h (Or.inr rfl)))
  have hae : ∀ᵐ ω ∂μ, Real.log |a + X ω| ∈
      Set.Icc (Real.log (min |a + s| |a - s|)) (Real.log (max |a + s| |a - s|)) := by
    filter_upwards [ae_mem_pair_of_hasLaw_symmBernoulli hX] with ω hω
    rcases hω with hω | hω <;> rw [hω]
    · exact ⟨Real.log_le_log hc (min_le_left _ _),
        Real.log_le_log (lt_of_lt_of_le hc (min_le_left _ _)) (le_max_left _ _)⟩
    · rw [← sub_eq_add_neg]
      exact ⟨Real.log_le_log hc (min_le_right _ _),
        Real.log_le_log (lt_of_lt_of_le hc (min_le_right _ _)) (le_max_right _ _)⟩
  exact Integrable.of_mem_Icc (Real.log (min |a + s| |a - s|)) (Real.log (max |a + s| |a - s|))
    (Real.measurable_log.comp_aemeasurable
      (continuous_abs.measurable.comp_aemeasurable (hX.aemeasurable.const_add a))) hae

private lemma integral_log_abs_add_of_hasLaw_symmBernoulli {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {s : ℝ}
    (hX : HasLaw X (bernoulliMeasure s (-s) ⟨1 / 2, by norm_num⟩) μ) (a : ℝ) :
    ∫ ω, Real.log |a + X ω| ∂μ = (Real.log |a + s| + Real.log |a - s|) / 2 := by
  have hm : Measurable fun z : ℝ ↦ Real.log |a + z| :=
    Real.measurable_log.comp (continuous_abs.measurable.comp (measurable_const_add a))
  have hid_log : IdentDistrib (fun z : ℝ ↦ Real.log |a + z|) (fun ω ↦ Real.log |a + X ω|)
      (bernoulliMeasure s (-s) ⟨1 / 2, by norm_num⟩) μ :=
    (identDistrib_id_of_hasLaw_symmBernoulli hX).comp hm
  rw [← hid_log.integral_eq, integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  rw [← sub_eq_add_neg]
  ring

private lemma integral_log_abs_add_eq_half_log_sq_diff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {s a : ℝ}
    (hX : HasLaw X (bernoulliMeasure s (-s) ⟨1 / 2, by norm_num⟩) μ) (h : |a| ≠ |s|) :
    ∫ ω, Real.log |a + X ω| ∂μ = Real.log |a ^ 2 - s ^ 2| / 2 := by
  rw [integral_log_abs_add_of_hasLaw_symmBernoulli hX a]
  have h1 : |a + s| ≠ 0 := abs_ne_zero.mpr (add_ne_zero_of_abs_ne_abs h (Or.inl rfl))
  have h2 : |a - s| ≠ 0 := abs_ne_zero.mpr (by
    rw [sub_eq_add_neg]
    exact add_ne_zero_of_abs_ne_abs h (Or.inr rfl))
  rw [← Real.log_mul h1 h2, ← abs_mul, show (a + s) * (a - s) = a ^ 2 - s ^ 2 by ring]

/-- Square-integrability of `Papers.arxiv_2207_07855.canonicalXi n` under
`Papers.arxiv_2207_07855.canonicalNoiseMeasure`. -/
theorem memLp_canonicalXi (σx σy : ℝ) (n : ℕ) :
    MemLp (canonicalXi n) 2 (canonicalNoiseMeasure σx σy) := by
  cases n with
  | zero =>
    rw [show canonicalXi 0 = fun _ ↦ 0 from funext canonicalXi_zero]
    exact memLp_const 0
  | succ k =>
    exact memLp_two_of_hasLaw_symmBernoulli (hasLaw_canonicalXi σx σy (Nat.succ_pos k))

/-- Square-integrability of `Papers.arxiv_2207_07855.canonicalEta n` under
`Papers.arxiv_2207_07855.canonicalNoiseMeasure`. -/
theorem memLp_canonicalEta (σx σy : ℝ) (n : ℕ) :
    MemLp (canonicalEta n) 2 (canonicalNoiseMeasure σx σy) := by
  cases n with
  | zero =>
    rw [show canonicalEta 0 = fun _ ↦ 0 from funext canonicalEta_zero]
    exact memLp_const 0
  | succ k =>
    exact memLp_two_of_hasLaw_symmBernoulli (hasLaw_canonicalEta σx σy (Nat.succ_pos k))

/-- Zero mean of `Papers.arxiv_2207_07855.canonicalXi n` under
`Papers.arxiv_2207_07855.canonicalNoiseMeasure`. -/
theorem integral_canonicalXi_eq_zero (σx σy : ℝ) (n : ℕ) :
    ∫ ω, canonicalXi n ω ∂canonicalNoiseMeasure σx σy = 0 := by
  cases n with
  | zero => simp [canonicalXi_zero]
  | succ k =>
    exact integral_eq_zero_of_hasLaw_symmBernoulli (hasLaw_canonicalXi σx σy (Nat.succ_pos k))

/-- Zero mean of `Papers.arxiv_2207_07855.canonicalEta n` under
`Papers.arxiv_2207_07855.canonicalNoiseMeasure`. -/
theorem integral_canonicalEta_eq_zero (σx σy : ℝ) (n : ℕ) :
    ∫ ω, canonicalEta n ω ∂canonicalNoiseMeasure σx σy = 0 := by
  cases n with
  | zero => simp [canonicalEta_zero]
  | succ k =>
    exact integral_eq_zero_of_hasLaw_symmBernoulli (hasLaw_canonicalEta σx σy (Nat.succ_pos k))

/-- Second moment of `Papers.arxiv_2207_07855.canonicalXi n` equals `σx ^ 2` for every
`n ≥ 1`. -/
theorem integral_canonicalXi_sq (σx σy : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, canonicalXi n ω ^ 2 ∂canonicalNoiseMeasure σx σy = σx ^ 2 :=
  integral_sq_of_hasLaw_symmBernoulli (hasLaw_canonicalXi σx σy hn)

/-- Second moment of `Papers.arxiv_2207_07855.canonicalEta n` equals `σy ^ 2` for every
`n ≥ 1`. -/
theorem integral_canonicalEta_sq (σx σy : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, canonicalEta n ω ^ 2 ∂canonicalNoiseMeasure σx σy = σy ^ 2 :=
  integral_sq_of_hasLaw_symmBernoulli (hasLaw_canonicalEta σx σy hn)

/-- Almost-sure two-point support `{σx, -σx}` of `Papers.arxiv_2207_07855.canonicalXi n` for
`n ≥ 1`. -/
theorem ae_canonicalXi_mem (σx σy : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ω ∂canonicalNoiseMeasure σx σy, canonicalXi n ω = σx ∨ canonicalXi n ω = -σx :=
  ae_mem_pair_of_hasLaw_symmBernoulli (hasLaw_canonicalXi σx σy hn)

/-- Almost-sure two-point support `{σy, -σy}` of `Papers.arxiv_2207_07855.canonicalEta n` for
`n ≥ 1`. -/
theorem ae_canonicalEta_mem (σx σy : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ω ∂canonicalNoiseMeasure σx σy, canonicalEta n ω = σy ∨ canonicalEta n ω = -σy :=
  ae_mem_pair_of_hasLaw_symmBernoulli (hasLaw_canonicalEta σx σy hn)

/-- Almost-sure uniform bound `|canonicalXi n ω| ≤ |σx|` for every `n : ℕ`. -/
theorem ae_abs_canonicalXi_le (σx σy : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂canonicalNoiseMeasure σx σy, |canonicalXi n ω| ≤ |σx| := by
  cases n with
  | zero =>
    filter_upwards with ω
    simp [canonicalXi_zero]
  | succ k =>
    filter_upwards [ae_canonicalXi_mem σx σy (by omega : 1 ≤ k + 1)] with ω hω
    rcases hω with h | h
    · rw [h]
    · rw [h, abs_neg]

/-- Almost-sure uniform bound `|canonicalEta n ω| ≤ |σy|` for every `n : ℕ`. -/
theorem ae_abs_canonicalEta_le (σx σy : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂canonicalNoiseMeasure σx σy, |canonicalEta n ω| ≤ |σy| := by
  cases n with
  | zero =>
    filter_upwards with ω
    simp [canonicalEta_zero]
  | succ k =>
    filter_upwards [ae_canonicalEta_mem σx σy (by omega : 1 ≤ k + 1)] with ω hω
    rcases hω with h | h
    · rw [h]
    · rw [h, abs_neg]

/-- Almost-sure non-vanishing of `α + canonicalXi n ω` for `n ≥ 1` whenever `|α| ≠ |σx|`. -/
theorem ae_add_canonicalXi_ne_zero {α σx : ℝ} (σy : ℝ) (h : |α| ≠ |σx|) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ω ∂canonicalNoiseMeasure σx σy, α + canonicalXi n ω ≠ 0 :=
  (ae_canonicalXi_mem σx σy hn).mono fun _ hω ↦ add_ne_zero_of_abs_ne_abs h hω

/-- Almost-sure non-vanishing of `β + canonicalEta n ω` for `n ≥ 1` whenever `|β| ≠ |σy|`. -/
theorem ae_add_canonicalEta_ne_zero {β σy : ℝ} (σx : ℝ) (h : |β| ≠ |σy|) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ω ∂canonicalNoiseMeasure σx σy, β + canonicalEta n ω ≠ 0 :=
  (ae_canonicalEta_mem σx σy hn).mono fun _ hω ↦ add_ne_zero_of_abs_ne_abs h hω

/-- Integrability of `Real.log |α + canonicalXi 1 ω|` whenever `|α| ≠ |σx|` (ensuring
`α + canonicalXi 1 ω ≠ 0` almost surely). -/
theorem integrable_log_abs_add_canonicalXi {α σx : ℝ} (σy : ℝ) (h : |α| ≠ |σx|) :
    Integrable (fun ω ↦ Real.log |α + canonicalXi 1 ω|) (canonicalNoiseMeasure σx σy) :=
  integrable_log_abs_add_of_hasLaw_symmBernoulli (hasLaw_canonicalXi σx σy le_rfl) h

/-- Integrability of `Real.log |β + canonicalEta 1 ω|` whenever `|β| ≠ |σy|` (ensuring
`β + canonicalEta 1 ω ≠ 0` almost surely). -/
theorem integrable_log_abs_add_canonicalEta {β σy : ℝ} (σx : ℝ) (h : |β| ≠ |σy|) :
    Integrable (fun ω ↦ Real.log |β + canonicalEta 1 ω|) (canonicalNoiseMeasure σx σy) :=
  integrable_log_abs_add_of_hasLaw_symmBernoulli (hasLaw_canonicalEta σx σy le_rfl) h

/-- Exact value of `∫ ω, Real.log |α + canonicalXi 1 ω| ∂canonicalNoiseMeasure σx σy` whenever
`|α| ≠ |σx|`. -/
theorem integral_log_abs_add_canonicalXi {α σx : ℝ} (σy : ℝ) (h : |α| ≠ |σx|) :
    ∫ ω, Real.log |α + canonicalXi 1 ω| ∂canonicalNoiseMeasure σx σy =
      Real.log |α ^ 2 - σx ^ 2| / 2 :=
  integral_log_abs_add_eq_half_log_sq_diff (hasLaw_canonicalXi σx σy le_rfl) h

/-- Exact value of `∫ ω, Real.log |β + canonicalEta 1 ω| ∂canonicalNoiseMeasure σx σy` whenever
`|β| ≠ |σy|`. -/
theorem integral_log_abs_add_canonicalEta {β σy : ℝ} (σx : ℝ) (h : |β| ≠ |σy|) :
    ∫ ω, Real.log |β + canonicalEta 1 ω| ∂canonicalNoiseMeasure σx σy =
      Real.log |β ^ 2 - σy ^ 2| / 2 :=
  integral_log_abs_add_eq_half_log_sq_diff (hasLaw_canonicalEta σx σy le_rfl) h

end CanonicalNoiseSpace

section IntendedDomainRegimes

private lemma canonical_meanSquare_divergence_of_one_lt {α β σx σy v₁ w₁ : ℝ}
    (hq : 1 < averagedGain α β (σx ^ 2) (σy ^ 2)) (hne : v₁ ≠ 0 ∨ w₁ ≠ 0)
    {v w : ℕ → (Bool × ℕ → ℝ) → ℝ} (hv₁ : v 1 = fun _ ↦ v₁) (hw₁ : w 1 = fun _ ↦ w₁)
    (hsys : IsStochasticIncrementSystem α β canonicalXi canonicalEta v w) :
    Tendsto (fun n ↦ ∫ ω, (v n ω ^ 2 + w n ω ^ 2) ∂canonicalNoiseMeasure σx σy) atTop atTop ∧
    Tendsto (fun n ↦ max (∫ ω, v n ω ^ 2 ∂canonicalNoiseMeasure σx σy)
      (∫ ω, w n ω ^ 2 ∂canonicalNoiseMeasure σx σy)) atTop atTop := by
  have hinit : 0 < ∫ ω, v 1 ω ^ 2 ∂canonicalNoiseMeasure σx σy +
      ∫ ω, w 1 ω ^ 2 ∂canonicalNoiseMeasure σx σy := by
    simp only [hv₁, hw₁, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rcases hne with hv1 | hw1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv1) (sq_nonneg w₁)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg v₁) (sq_pos_of_ne_zero hw1)
  have hind := iIndepFun_stochasticStateNoiseFamily_const v₁ w₁ (iIndepFun_canonicalNoise σx σy)
  rw [← hv₁, ← hw₁] at hind
  exact meanSquare_divergence_of_one_lt_averagedGain hq hinit hsys
    (by rw [hv₁]; exact measurable_const) (by rw [hw₁]; exact measurable_const)
    (by rw [hv₁]; exact memLp_const v₁) (by rw [hw₁]; exact memLp_const w₁)
    (fun n _ ↦ measurable_canonicalXi n) (fun n _ ↦ measurable_canonicalEta n)
    (fun n _ ↦ memLp_canonicalXi σx σy n) (fun n _ ↦ memLp_canonicalEta σx σy n)
    (fun n _ ↦ integral_canonicalXi_eq_zero σx σy n)
    (fun n _ ↦ integral_canonicalEta_eq_zero σx σy n)
    (fun _ hn ↦ integral_canonicalXi_sq σx σy hn)
    (fun _ hn ↦ integral_canonicalEta_sq σx σy hn)
    hind

/-- Concrete non-degenerate stable intended-domain witness (`α = β = σx = σy = 1/2`,
`σxSq = σySq = 1/4`, `totalGain = 1/4 < 1`, `averagedGain = 1/4 < 1`) simultaneously verifying
every standing and stability hypothesis of `Papers.arxiv_2207_07855.Deterministic` and
`Papers.arxiv_2207_07855.Stochastic`, mean-square convergence of the constructive stochastic
trajectory `(stochasticIncV, stochasticIncW)` to `0`, and cumulative convergence of
`(sanctionsX, sanctionsY)` to their exact closed-form limits. -/
theorem canonical_stable_regime :
    (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 / 4 ∧
    totalGain (1 / 2) (1 / 2) = 1 / 4 ∧ totalGain (1 / 2) (1 / 2) < 1 ∧
    averagedGain (1 / 2) (1 / 2) (1 / 4) (1 / 4) = 1 / 4 ∧
    averagedGain (1 / 2) (1 / 2) (1 / 4) (1 / 4) < 1 ∧
    IsProbabilityMeasure (canonicalNoiseMeasure (1 / 2) (1 / 2)) ∧
    iIndepFun (stochasticNoiseFamily canonicalXi canonicalEta)
      (canonicalNoiseMeasure (1 / 2) (1 / 2)) ∧
    (∀ n ≥ 1, Measurable (canonicalXi n) ∧ Measurable (canonicalEta n)) ∧
    (∀ n ≥ 1, MemLp (canonicalXi n) 2 (canonicalNoiseMeasure (1 / 2) (1 / 2)) ∧
      MemLp (canonicalEta n) 2 (canonicalNoiseMeasure (1 / 2) (1 / 2))) ∧
    (∀ n ≥ 1, ∫ ω, canonicalXi n ω ∂canonicalNoiseMeasure (1 / 2) (1 / 2) = 0 ∧
      ∫ ω, canonicalEta n ω ∂canonicalNoiseMeasure (1 / 2) (1 / 2) = 0) ∧
    (∀ n ≥ 1, ∫ ω, canonicalXi n ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) (1 / 2) = 1 / 4 ∧
      ∫ ω, canonicalEta n ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) (1 / 2) = 1 / 4) ∧
    ((∀ v w : ℕ → ℝ, IsSanctionsIncrementSystem (1 / 2) (1 / 2) v w →
        Tendsto v atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 0)) ↔ totalGain (1 / 2) (1 / 2) < 1) ∧
    ((∀ x y : ℕ → ℝ, IsSanctionsSystem (1 / 2) (1 / 2) x y →
        Tendsto (sanctionsIncrement x) atTop (𝓝 0) ∧
        Tendsto (sanctionsIncrement y) atTop (𝓝 0)) ↔ totalGain (1 / 2) (1 / 2) < 1) ∧
    ((∀ v₁ w₁ : ℝ, ∀ v w : ℕ → (Bool × ℕ → ℝ) → ℝ,
        v 1 = (fun _ ↦ v₁) → w 1 = (fun _ ↦ w₁) →
        IsStochasticIncrementSystem (1 / 2) (1 / 2) canonicalXi canonicalEta v w →
        Tendsto (fun n ↦ ∫ ω, v n ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) (1 / 2)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∫ ω, w n ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) (1 / 2)) atTop (𝓝 0)) ↔
      averagedGain (1 / 2) (1 / 2) (1 / 4) (1 / 4) < 1) ∧
    (∀ v₁ w₁ : ℝ,
      iIndepFun (stochasticStateNoiseFamily canonicalXi canonicalEta (fun _ ↦ v₁) (fun _ ↦ w₁))
        (canonicalNoiseMeasure (1 / 2) (1 / 2)) ∧
      IsStochasticIncrementSystem (1 / 2) (1 / 2) canonicalXi canonicalEta
        (stochasticIncV (1 / 2) (1 / 2) canonicalXi canonicalEta (fun _ ↦ v₁) (fun _ ↦ w₁))
        (stochasticIncW (1 / 2) (1 / 2) canonicalXi canonicalEta (fun _ ↦ v₁) (fun _ ↦ w₁)) ∧
      Tendsto (fun n ↦ ∫ ω, stochasticIncV (1 / 2) (1 / 2) canonicalXi canonicalEta
        (fun _ ↦ v₁) (fun _ ↦ w₁) n ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) (1 / 2)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ ω, stochasticIncW (1 / 2) (1 / 2) canonicalXi canonicalEta
        (fun _ ↦ v₁) (fun _ ↦ w₁) n ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) (1 / 2))
        atTop (𝓝 0)) ∧
    (∀ x₀ x₁ y₀ y₁ : ℝ,
      Tendsto (sanctionsX (1 / 2) (1 / 2) x₀ x₁ y₀ y₁) atTop
        (𝓝 (x₀ + ((x₁ - x₀) + (1 / 2) * (y₁ - y₀)) / (1 - totalGain (1 / 2) (1 / 2)))) ∧
      Tendsto (sanctionsY (1 / 2) (1 / 2) x₀ x₁ y₀ y₁) atTop
        (𝓝 (y₀ + ((y₁ - y₀) + (1 / 2) * (x₁ - x₀)) / (1 - totalGain (1 / 2) (1 / 2))))) := by
  have hq_eq : totalGain (1 / 2) (1 / 2) = 1 / 4 := by
    rw [totalGain_def]; norm_num
  have hq_lt : totalGain (1 / 2) (1 / 2) < 1 := by linarith
  have hqb_eq : averagedGain (1 / 2) (1 / 2) (1 / 4) (1 / 4) = 1 / 4 := by
    rw [averagedGain_def]; norm_num
  have hqb_lt : averagedGain (1 / 2) (1 / 2) (1 / 4) (1 / 4) < 1 := by linarith
  have hmeas : ∀ n ≥ 1, Measurable (canonicalXi n) ∧ Measurable (canonicalEta n) :=
    fun n _ ↦ ⟨measurable_canonicalXi n, measurable_canonicalEta n⟩
  have hmem : ∀ n ≥ 1, MemLp (canonicalXi n) 2 (canonicalNoiseMeasure (1 / 2) (1 / 2)) ∧
      MemLp (canonicalEta n) 2 (canonicalNoiseMeasure (1 / 2) (1 / 2)) :=
    fun n _ ↦ ⟨memLp_canonicalXi (1 / 2) (1 / 2) n, memLp_canonicalEta (1 / 2) (1 / 2) n⟩
  have hmean : ∀ n ≥ 1, ∫ ω, canonicalXi n ω ∂canonicalNoiseMeasure (1 / 2) (1 / 2) = 0 ∧
      ∫ ω, canonicalEta n ω ∂canonicalNoiseMeasure (1 / 2) (1 / 2) = 0 :=
    fun n _ ↦ ⟨integral_canonicalXi_eq_zero (1 / 2) (1 / 2) n,
      integral_canonicalEta_eq_zero (1 / 2) (1 / 2) n⟩
  have hsq : ∀ n ≥ 1, ∫ ω, canonicalXi n ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) (1 / 2) = 1 / 4 ∧
      ∫ ω, canonicalEta n ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) (1 / 2) = 1 / 4 := by
    intro n hn
    refine ⟨?_, ?_⟩
    · simpa only [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num] using
        integral_canonicalXi_sq (1 / 2) (1 / 2) hn
    · simpa only [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num] using
        integral_canonicalEta_sq (1 / 2) (1 / 2) hn
  have hms_iff := meanSquare_stability_iff (α := 1 / 2) (β := 1 / 2) (σxSq := 1 / 4) (σySq := 1 / 4)
    (fun n hn ↦ (hmeas n hn).1) (fun n hn ↦ (hmeas n hn).2)
    (fun n hn ↦ (hmem n hn).1) (fun n hn ↦ (hmem n hn).2)
    (fun n hn ↦ (hmean n hn).1) (fun n hn ↦ (hmean n hn).2)
    (fun n hn ↦ (hsq n hn).1) (fun n hn ↦ (hsq n hn).2)
    (iIndepFun_canonicalNoise (1 / 2) (1 / 2))
  refine ⟨by norm_num, by norm_num, hq_eq, hq_lt, hqb_eq, hqb_lt,
    inferInstance, iIndepFun_canonicalNoise (1 / 2) (1 / 2),
    hmeas, hmem, hmean, hsq,
    deterministic_asymptotic_stability_iff (by norm_num) (by norm_num),
    deterministic_asymptotic_stability_sanctionsSystem_iff (by norm_num) (by norm_num),
    hms_iff, ?_, ?_⟩
  · intro v₁ w₁
    have hind := iIndepFun_stochasticStateNoiseFamily_const v₁ w₁
      (iIndepFun_canonicalNoise (1 / 2) (1 / 2))
    have hsys := isStochasticIncrementSystem_stochasticInc (1 / 2) (1 / 2)
      canonicalXi canonicalEta (fun _ ↦ v₁) (fun _ ↦ w₁)
    have hv1 : stochasticIncV (1 / 2) (1 / 2) canonicalXi canonicalEta
        (fun _ ↦ v₁) (fun _ ↦ w₁) 1 = fun _ ↦ v₁ :=
      funext (stochasticIncV_one (1 / 2) (1 / 2) canonicalXi canonicalEta (fun _ ↦ v₁) (fun _ ↦ w₁))
    have hw1 : stochasticIncW (1 / 2) (1 / 2) canonicalXi canonicalEta
        (fun _ ↦ v₁) (fun _ ↦ w₁) 1 = fun _ ↦ w₁ :=
      funext (stochasticIncW_one (1 / 2) (1 / 2) canonicalXi canonicalEta (fun _ ↦ v₁) (fun _ ↦ w₁))
    have hlim := (hms_iff.mpr hqb_lt) v₁ w₁ _ _ hv1 hw1 hsys
    exact ⟨hind, hsys, hlim.1, hlim.2⟩
  · intro x₀ x₁ y₀ y₁
    have hlim := sanctionsSystem_tendsto_of_totalGain_lt_one (α := 1 / 2) (β := 1 / 2)
      (by norm_num) (by norm_num) hq_lt (isSanctionsSystem_sanctions (1 / 2) (1 / 2) x₀ x₁ y₀ y₁)
    simpa only [sanctionsX_zero, sanctionsX_one, sanctionsY_zero, sanctionsY_one] using hlim

/-- Concrete non-degenerate unstable intended-domain witness (`β = 2, σx = 1/2, σy = 1`,
`σxSq = 1/4, σySq = 1`, `M = 1/2`, `0 < β - σy = 1`): simultaneously verifies all hypotheses of
`Papers.arxiv_2207_07855.exists_alpha_ae_and_meanSquare_divergence_of_bounded_noise`, and
verifies that at the explicit escalation gain `α = 2` (`averagedGain = 85/4 > 1`, positive
log-Lyapunov sum) all hypotheses and conclusions of
`Papers.arxiv_2207_07855.meanSquare_divergence_of_one_lt_averagedGain`,
`Papers.arxiv_2207_07855.ae_tendsto_atTop_of_log_integral_pos`, and
`Papers.arxiv_2207_07855.ae_tendsto_abs_atTop_of_log_integral_pos` hold simultaneously. -/
theorem canonical_unstable_regime :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 4 ∧ (0 : ℝ) < 1 ∧
    IsProbabilityMeasure (canonicalNoiseMeasure (1 / 2) 1) ∧
    iIndepFun (stochasticNoiseFamily canonicalXi canonicalEta) (canonicalNoiseMeasure (1 / 2) 1) ∧
    (∀ n ≥ 1, Measurable (canonicalXi n) ∧ Measurable (canonicalEta n)) ∧
    (∀ n ≥ 1, MemLp (canonicalXi n) 2 (canonicalNoiseMeasure (1 / 2) 1) ∧
      MemLp (canonicalEta n) 2 (canonicalNoiseMeasure (1 / 2) 1)) ∧
    (∀ n ≥ 1, ∫ ω, canonicalXi n ω ∂canonicalNoiseMeasure (1 / 2) 1 = 0 ∧
      ∫ ω, canonicalEta n ω ∂canonicalNoiseMeasure (1 / 2) 1 = 0) ∧
    (∀ n ≥ 1, ∫ ω, canonicalXi n ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) 1 = 1 / 4 ∧
      ∫ ω, canonicalEta n ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) 1 = 1) ∧
    (∀ n ≥ 1,
      IdentDistrib (canonicalXi n) (canonicalXi 1)
        (canonicalNoiseMeasure (1 / 2) 1) (canonicalNoiseMeasure (1 / 2) 1) ∧
      IdentDistrib (canonicalEta n) (canonicalEta 1)
        (canonicalNoiseMeasure (1 / 2) 1) (canonicalNoiseMeasure (1 / 2) 1)) ∧
    (∀ᵐ ω ∂canonicalNoiseMeasure (1 / 2) 1, |canonicalXi 1 ω| ≤ 1 / 2) ∧
    (∀ᵐ ω ∂canonicalNoiseMeasure (1 / 2) 1, (2 : ℝ) + canonicalEta 1 ω ≠ 0) ∧
    Integrable (fun ω ↦ Real.log |(2 : ℝ) + canonicalEta 1 ω|) (canonicalNoiseMeasure (1 / 2) 1) ∧
    (∃ α₀ > 0, ∀ α > α₀, ∀ v₁ w₁ : ℝ, v₁ ≠ 0 ∨ w₁ ≠ 0 →
      ∀ v w : ℕ → (Bool × ℕ → ℝ) → ℝ, v 1 = (fun _ ↦ v₁) → w 1 = (fun _ ↦ w₁) →
        IsStochasticIncrementSystem α 2 canonicalXi canonicalEta v w →
        Tendsto (fun n ↦ max (∫ ω, v n ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) 1)
          (∫ ω, w n ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) 1)) atTop atTop ∧
        ∀ᵐ ω ∂canonicalNoiseMeasure (1 / 2) 1, Tendsto (fun n ↦ max |v n ω| |w n ω|) atTop atTop) ∧
    totalGain 2 2 = 4 ∧ 1 < totalGain 2 2 ∧
    averagedGain 2 2 (1 / 4) 1 = 85 / 4 ∧ 1 < averagedGain 2 2 (1 / 4) 1 ∧
    (∀ᵐ ω ∂canonicalNoiseMeasure (1 / 2) 1, (2 : ℝ) + canonicalXi 1 ω ≠ 0) ∧
    Integrable (fun ω ↦ Real.log |(2 : ℝ) + canonicalXi 1 ω|) (canonicalNoiseMeasure (1 / 2) 1) ∧
    0 < (∫ ω, Real.log |(2 : ℝ) + canonicalXi 1 ω| ∂canonicalNoiseMeasure (1 / 2) 1) +
      ∫ ω, Real.log |(2 : ℝ) + canonicalEta 1 ω| ∂canonicalNoiseMeasure (1 / 2) 1 ∧
    (∀ v₁ w₁ : ℝ, v₁ ≠ 0 ∨ w₁ ≠ 0 →
      iIndepFun (stochasticStateNoiseFamily canonicalXi canonicalEta (fun _ ↦ v₁) (fun _ ↦ w₁))
        (canonicalNoiseMeasure (1 / 2) 1) ∧
      0 < ∫ ω, (fun _ ↦ v₁) ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) 1 +
        ∫ ω, (fun _ ↦ w₁) ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) 1 ∧
      IsStochasticIncrementSystem 2 2 canonicalXi canonicalEta
        (stochasticIncV 2 2 canonicalXi canonicalEta (fun _ ↦ v₁) (fun _ ↦ w₁))
        (stochasticIncW 2 2 canonicalXi canonicalEta (fun _ ↦ v₁) (fun _ ↦ w₁)) ∧
      ∀ v w : ℕ → (Bool × ℕ → ℝ) → ℝ, v 1 = (fun _ ↦ v₁) → w 1 = (fun _ ↦ w₁) →
        IsStochasticIncrementSystem 2 2 canonicalXi canonicalEta v w →
        Tendsto (fun n ↦ ∫ ω, (v n ω ^ 2 + w n ω ^ 2) ∂canonicalNoiseMeasure (1 / 2) 1)
          atTop atTop ∧
        Tendsto (fun n ↦ max (∫ ω, v n ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) 1)
          (∫ ω, w n ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) 1)) atTop atTop ∧
        ∀ᵐ ω ∂canonicalNoiseMeasure (1 / 2) 1,
          Tendsto (fun n ↦ max |v n ω| |w n ω|) atTop atTop) ∧
    (∀ v₁ w₁ : ℝ, v₁ ≠ 0 → w₁ ≠ 0 →
      ∀ v w : ℕ → (Bool × ℕ → ℝ) → ℝ, v 1 = (fun _ ↦ v₁) → w 1 = (fun _ ↦ w₁) →
        IsStochasticIncrementSystem 2 2 canonicalXi canonicalEta v w →
        ∀ᵐ ω ∂canonicalNoiseMeasure (1 / 2) 1,
          Tendsto (fun n ↦ |v n ω|) atTop atTop ∧ Tendsto (fun n ↦ |w n ω|) atTop atTop) := by
  have hindep := iIndepFun_canonicalNoise (1 / 2) 1
  have hmeas : ∀ n ≥ 1, Measurable (canonicalXi n) ∧ Measurable (canonicalEta n) :=
    fun n _ ↦ ⟨measurable_canonicalXi n, measurable_canonicalEta n⟩
  have hmem : ∀ n ≥ 1, MemLp (canonicalXi n) 2 (canonicalNoiseMeasure (1 / 2) 1) ∧
      MemLp (canonicalEta n) 2 (canonicalNoiseMeasure (1 / 2) 1) :=
    fun n _ ↦ ⟨memLp_canonicalXi (1 / 2) 1 n, memLp_canonicalEta (1 / 2) 1 n⟩
  have hmean : ∀ n ≥ 1, ∫ ω, canonicalXi n ω ∂canonicalNoiseMeasure (1 / 2) 1 = 0 ∧
      ∫ ω, canonicalEta n ω ∂canonicalNoiseMeasure (1 / 2) 1 = 0 :=
    fun n _ ↦ ⟨integral_canonicalXi_eq_zero (1 / 2) 1 n, integral_canonicalEta_eq_zero (1 / 2) 1 n⟩
  have hsq : ∀ n ≥ 1, ∫ ω, canonicalXi n ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) 1 = 1 / 4 ∧
      ∫ ω, canonicalEta n ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) 1 = 1 := by
    intro n hn
    refine ⟨?_, ?_⟩
    · simpa only [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num] using
        integral_canonicalXi_sq (1 / 2) 1 hn
    · simpa only [one_pow] using integral_canonicalEta_sq (1 / 2) 1 hn
  have hident : ∀ n ≥ 1,
      IdentDistrib (canonicalXi n) (canonicalXi 1)
        (canonicalNoiseMeasure (1 / 2) 1) (canonicalNoiseMeasure (1 / 2) 1) ∧
      IdentDistrib (canonicalEta n) (canonicalEta 1)
        (canonicalNoiseMeasure (1 / 2) 1) (canonicalNoiseMeasure (1 / 2) 1) :=
    fun n hn ↦ ⟨identDistrib_canonicalXi (1 / 2) 1 hn, identDistrib_canonicalEta (1 / 2) 1 hn⟩
  have hbound : ∀ᵐ ω ∂canonicalNoiseMeasure (1 / 2) 1, |canonicalXi 1 ω| ≤ 1 / 2 := by
    simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
      ae_abs_canonicalXi_le (1 / 2) 1 1
  have hne_y : ∀ᵐ ω ∂canonicalNoiseMeasure (1 / 2) 1, (2 : ℝ) + canonicalEta 1 ω ≠ 0 :=
    ae_add_canonicalEta_ne_zero (1 / 2) (by norm_num) le_rfl
  have hint_y : Integrable (fun ω ↦ Real.log |(2 : ℝ) + canonicalEta 1 ω|)
      (canonicalNoiseMeasure (1 / 2) 1) :=
    integrable_log_abs_add_canonicalEta (1 / 2) (by norm_num)
  have hesc := exists_alpha_ae_and_meanSquare_divergence_of_bounded_noise
    (β := 2) (σxSq := 1 / 4) (σySq := 1) (M := 1 / 2) (by norm_num)
    hmeas (hmem 1 le_rfl).1 (hmem 1 le_rfl).2 (hmean 1 le_rfl).1 (hmean 1 le_rfl).2
    (hsq 1 le_rfl).1 (hsq 1 le_rfl).2 hident hindep hbound hne_y hint_y
  have hq_eq : totalGain 2 2 = 4 := by rw [totalGain_def]; norm_num
  have hq_gt : 1 < totalGain 2 2 := by linarith
  have hqb_eq : averagedGain 2 2 (1 / 4) 1 = 85 / 4 := by rw [averagedGain_def]; norm_num
  have hqb_gt : 1 < averagedGain 2 2 (1 / 4) 1 := by linarith
  have hqb_pow : 1 < averagedGain 2 2 ((1 / 2 : ℝ) ^ 2) ((1 : ℝ) ^ 2) := by
    simpa only [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num, one_pow] using hqb_gt
  have hne_x : ∀ᵐ ω ∂canonicalNoiseMeasure (1 / 2) 1, (2 : ℝ) + canonicalXi 1 ω ≠ 0 :=
    ae_add_canonicalXi_ne_zero 1 (by norm_num) le_rfl
  have hint_x : Integrable (fun ω ↦ Real.log |(2 : ℝ) + canonicalXi 1 ω|)
      (canonicalNoiseMeasure (1 / 2) 1) :=
    integrable_log_abs_add_canonicalXi 1 (by norm_num)
  have hlog_pos : 0 < (∫ ω, Real.log |(2 : ℝ) + canonicalXi 1 ω| ∂canonicalNoiseMeasure (1 / 2) 1) +
      ∫ ω, Real.log |(2 : ℝ) + canonicalEta 1 ω| ∂canonicalNoiseMeasure (1 / 2) 1 := by
    rw [integral_log_abs_add_canonicalXi 1 (by norm_num),
      integral_log_abs_add_canonicalEta (1 / 2) (by norm_num)]
    have h1 : 0 < Real.log (15 / 4) := Real.log_pos (by norm_num)
    have h2 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    norm_num
    linarith
  refine ⟨by norm_num, by norm_num, by norm_num, inferInstance, hindep,
    hmeas, hmem, hmean, hsq, hident, hbound, hne_y, hint_y, hesc,
    hq_eq, hq_gt, hqb_eq, hqb_gt, hne_x, hint_x, hlog_pos, ?_, ?_⟩
  · intro v₁ w₁ hne
    have hinit : 0 < ∫ ω, (fun _ ↦ v₁) ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) 1 +
        ∫ ω, (fun _ ↦ w₁) ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) 1 := by
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      rcases hne with hv1 | hw1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv1) (sq_nonneg w₁)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg v₁) (sq_pos_of_ne_zero hw1)
    refine ⟨iIndepFun_stochasticStateNoiseFamily_const v₁ w₁ hindep, hinit,
      isStochasticIncrementSystem_stochasticInc 2 2 canonicalXi canonicalEta _ _,
      fun v w hv₁ hw₁ hsys ↦ ?_⟩
    have hms := canonical_meanSquare_divergence_of_one_lt hqb_pow hne hv₁ hw₁ hsys
    have hae := ae_tendsto_atTop_of_log_integral_pos hindep hident hne_x hne_y hint_x hint_y
      hlog_pos hsys hv₁ hw₁ hne
    exact ⟨hms.1, hms.2, hae⟩
  · intro v₁ w₁ hv1 hw1 v w hv₁ hw₁ hsys
    exact ae_tendsto_abs_atTop_of_log_integral_pos hindep hident hne_x hne_y hint_x hint_y
      hlog_pos hsys hv₁ hw₁ hv1 hw1

/-- Concrete non-degenerate witness separating deterministic stability from stochastic instability:
with `α = 3/4, β = 1/2, σx = 1/2, σy = 1`, we have `totalGain = 3/8 < 1` (so every deterministic
trajectory converges to `(0, 0)`), whereas `averagedGain = 65/64 > 1` (so every stochastic
trajectory with nonzero deterministic initial increment diverges in mean square under
`Papers.arxiv_2207_07855.canonicalNoiseMeasure (1/2) 1`). -/
theorem canonical_deterministic_stable_stochastic_unstable_regime :
    totalGain (3 / 4) (1 / 2) = 3 / 8 ∧ totalGain (3 / 4) (1 / 2) < 1 ∧
    averagedGain (3 / 4) (1 / 2) (1 / 4) 1 = 65 / 64 ∧
    1 < averagedGain (3 / 4) (1 / 2) (1 / 4) 1 ∧
    (∀ v w : ℕ → ℝ, IsSanctionsIncrementSystem (3 / 4) (1 / 2) v w →
      Tendsto v atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 0)) ∧
    (∀ v₁ w₁ : ℝ, v₁ ≠ 0 ∨ w₁ ≠ 0 →
      ∀ v w : ℕ → (Bool × ℕ → ℝ) → ℝ, v 1 = (fun _ ↦ v₁) → w 1 = (fun _ ↦ w₁) →
        IsStochasticIncrementSystem (3 / 4) (1 / 2) canonicalXi canonicalEta v w →
        Tendsto (fun n ↦ ∫ ω, (v n ω ^ 2 + w n ω ^ 2) ∂canonicalNoiseMeasure (1 / 2) 1)
          atTop atTop ∧
        Tendsto (fun n ↦ max (∫ ω, v n ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) 1)
          (∫ ω, w n ω ^ 2 ∂canonicalNoiseMeasure (1 / 2) 1)) atTop atTop) := by
  have hq_eq : totalGain (3 / 4) (1 / 2) = 3 / 8 := by rw [totalGain_def]; norm_num
  have hq_lt : totalGain (3 / 4) (1 / 2) < 1 := by linarith
  have hqb_eq : averagedGain (3 / 4) (1 / 2) (1 / 4) 1 = 65 / 64 := by
    rw [averagedGain_def]; norm_num
  have hqb_gt : 1 < averagedGain (3 / 4) (1 / 2) (1 / 4) 1 := by linarith
  have hqb_pow : 1 < averagedGain (3 / 4) (1 / 2) ((1 / 2 : ℝ) ^ 2) ((1 : ℝ) ^ 2) := by
    simpa only [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num, one_pow] using hqb_gt
  refine ⟨hq_eq, hq_lt, hqb_eq, hqb_gt, ?_, ?_⟩
  · exact (deterministic_asymptotic_stability_iff (by norm_num) (by norm_num)).mpr hq_lt
  · intro v₁ w₁ hne v w hv₁ hw₁ hsys
    exact canonical_meanSquare_divergence_of_one_lt hqb_pow hne hv₁ hw₁ hsys

/-- Concrete non-degenerate boundary witness (`α = β = σx = σy = 1 / √2`, `σxSq = σySq = 1/2`,
`totalGain = 1/2 < 1`, `averagedGain = 1`): simultaneously verifies all noise hypotheses,
2-periodic second moments
(`Papers.arxiv_2207_07855.meanSquare_periodic_two_of_averagedGain_eq_one`),
mean-square Lyapunov stability
(`Papers.arxiv_2207_07855.meanSquare_lyapunovStable_of_averagedGain_eq_one`),
non-emptiness of the boundary curve in the positive quadrant, and zero 2D Lebesgue measure of
the boundary curve (`Papers.arxiv_2207_07855.volume_averagedGain_eq_one`). -/
theorem canonical_boundary_regime :
    0 < 1 / Real.sqrt 2 ∧ (0 : ℝ) < 1 / 2 ∧
    totalGain (1 / Real.sqrt 2) (1 / Real.sqrt 2) = 1 / 2 ∧
    totalGain (1 / Real.sqrt 2) (1 / Real.sqrt 2) < 1 ∧
    averagedGain (1 / Real.sqrt 2) (1 / Real.sqrt 2) (1 / 2) (1 / 2) = 1 ∧
    IsProbabilityMeasure (canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2)) ∧
    iIndepFun (stochasticNoiseFamily canonicalXi canonicalEta)
      (canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2)) ∧
    (∀ n ≥ 1, Measurable (canonicalXi n) ∧ Measurable (canonicalEta n)) ∧
    (∀ n ≥ 1,
      MemLp (canonicalXi n) 2 (canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2)) ∧
      MemLp (canonicalEta n) 2 (canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2))) ∧
    (∀ n ≥ 1,
      ∫ ω, canonicalXi n ω ∂canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2) = 0 ∧
      ∫ ω, canonicalEta n ω ∂canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2) = 0) ∧
    (∀ n ≥ 1,
      ∫ ω, canonicalXi n ω ^ 2 ∂canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2) =
        1 / 2 ∧
      ∫ ω, canonicalEta n ω ^ 2 ∂canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2) =
        1 / 2) ∧
    (∀ v₁ w₁ : ℝ,
      iIndepFun (stochasticStateNoiseFamily canonicalXi canonicalEta (fun _ ↦ v₁) (fun _ ↦ w₁))
        (canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2)) ∧
      IsStochasticIncrementSystem (1 / Real.sqrt 2) (1 / Real.sqrt 2) canonicalXi canonicalEta
        (stochasticIncV (1 / Real.sqrt 2) (1 / Real.sqrt 2) canonicalXi canonicalEta
          (fun _ ↦ v₁) (fun _ ↦ w₁))
        (stochasticIncW (1 / Real.sqrt 2) (1 / Real.sqrt 2) canonicalXi canonicalEta
          (fun _ ↦ v₁) (fun _ ↦ w₁)) ∧
      ∀ v w : ℕ → (Bool × ℕ → ℝ) → ℝ,
        v 1 = (fun _ ↦ v₁) → w 1 = (fun _ ↦ w₁) →
        IsStochasticIncrementSystem (1 / Real.sqrt 2) (1 / Real.sqrt 2) canonicalXi canonicalEta
          v w →
        ∀ k : ℕ,
          (∫ ω, v (2 * k + 1) ω ^ 2 ∂canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2) =
              v₁ ^ 2 ∧
            ∫ ω, w (2 * k + 1) ω ^ 2 ∂canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2) =
              w₁ ^ 2) ∧
          (∫ ω, v (2 * k + 2) ω ^ 2 ∂canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2) =
              w₁ ^ 2 ∧
            ∫ ω, w (2 * k + 2) ω ^ 2 ∂canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2) =
              v₁ ^ 2)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ v₁ w₁ : ℝ, max (v₁ ^ 2) (w₁ ^ 2) < δ →
      ∀ v w : ℕ → (Bool × ℕ → ℝ) → ℝ,
        v 1 = (fun _ ↦ v₁) → w 1 = (fun _ ↦ w₁) →
        IsStochasticIncrementSystem (1 / Real.sqrt 2) (1 / Real.sqrt 2) canonicalXi canonicalEta
          v w →
        ∀ n ≥ 1,
          max (∫ ω, v n ω ^ 2 ∂canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2))
            (∫ ω, w n ω ^ 2 ∂canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2)) < ε) ∧
    ((1 / Real.sqrt 2, 1 / Real.sqrt 2) ∈
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ averagedGain p.1 p.2 (1 / 2) (1 / 2) = 1}) ∧
    MeasureTheory.volume
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ averagedGain p.1 p.2 (1 / 2) (1 / 2) = 1} = 0 := by
  have hpos : 0 < 1 / Real.sqrt 2 := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hsq_half : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [one_div_pow, Real.sq_sqrt (by norm_num)]
  have hq_eq : totalGain (1 / Real.sqrt 2) (1 / Real.sqrt 2) = 1 / 2 := by
    rw [totalGain_def, ← sq, hsq_half]
  have hq_lt : totalGain (1 / Real.sqrt 2) (1 / Real.sqrt 2) < 1 := by linarith
  have hqb_eq : averagedGain (1 / Real.sqrt 2) (1 / Real.sqrt 2) (1 / 2) (1 / 2) = 1 := by
    rw [averagedGain_def, hsq_half]; norm_num
  have hindep := iIndepFun_canonicalNoise (1 / Real.sqrt 2) (1 / Real.sqrt 2)
  have hmeas : ∀ n ≥ 1, Measurable (canonicalXi n) ∧ Measurable (canonicalEta n) :=
    fun n _ ↦ ⟨measurable_canonicalXi n, measurable_canonicalEta n⟩
  have hmem : ∀ n ≥ 1,
      MemLp (canonicalXi n) 2 (canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2)) ∧
      MemLp (canonicalEta n) 2 (canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2)) :=
    fun n _ ↦ ⟨memLp_canonicalXi (1 / Real.sqrt 2) (1 / Real.sqrt 2) n,
      memLp_canonicalEta (1 / Real.sqrt 2) (1 / Real.sqrt 2) n⟩
  have hmean : ∀ n ≥ 1,
      ∫ ω, canonicalXi n ω ∂canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2) = 0 ∧
      ∫ ω, canonicalEta n ω ∂canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2) = 0 :=
    fun n _ ↦ ⟨integral_canonicalXi_eq_zero (1 / Real.sqrt 2) (1 / Real.sqrt 2) n,
      integral_canonicalEta_eq_zero (1 / Real.sqrt 2) (1 / Real.sqrt 2) n⟩
  have hsq : ∀ n ≥ 1,
      ∫ ω, canonicalXi n ω ^ 2 ∂canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2) =
        1 / 2 ∧
      ∫ ω, canonicalEta n ω ^ 2 ∂canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2) =
        1 / 2 := by
    intro n hn
    refine ⟨?_, ?_⟩
    · simpa only [hsq_half] using
        integral_canonicalXi_sq (1 / Real.sqrt 2) (1 / Real.sqrt 2) hn
    · simpa only [hsq_half] using
        integral_canonicalEta_sq (1 / Real.sqrt 2) (1 / Real.sqrt 2) hn
  refine ⟨hpos, by norm_num, hq_eq, hq_lt, hqb_eq, inferInstance, hindep,
    hmeas, hmem, hmean, hsq, ?_, ?_, ⟨hpos, hpos, hqb_eq⟩, volume_averagedGain_eq_one _ _⟩
  · intro v₁ w₁
    refine ⟨iIndepFun_stochasticStateNoiseFamily_const v₁ w₁ hindep,
      isStochasticIncrementSystem_stochasticInc _ _ canonicalXi canonicalEta _ _,
      fun v w hv₁ hw₁ hsys k ↦ ?_⟩
    have hind := iIndepFun_stochasticStateNoiseFamily_const v₁ w₁ hindep
    rw [← hv₁, ← hw₁] at hind
    have hper := meanSquare_periodic_two_of_averagedGain_eq_one hqb_eq hsys
      (by rw [hv₁]; exact measurable_const) (by rw [hw₁]; exact measurable_const)
      (by rw [hv₁]; exact memLp_const v₁) (by rw [hw₁]; exact memLp_const w₁)
      (fun n hn ↦ (hmeas n hn).1) (fun n hn ↦ (hmeas n hn).2)
      (fun n hn ↦ (hmem n hn).1) (fun n hn ↦ (hmem n hn).2)
      (fun n hn ↦ (hmean n hn).1) (fun n hn ↦ (hmean n hn).2)
      (fun n hn ↦ (hsq n hn).1) (fun n hn ↦ (hsq n hn).2) hind k
    have hv1_sq :
        ∫ ω, v 1 ω ^ 2 ∂canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2) = v₁ ^ 2 := by
      simp [hv₁, probReal_univ]
    have hw1_sq :
        ∫ ω, w 1 ω ^ 2 ∂canonicalNoiseMeasure (1 / Real.sqrt 2) (1 / Real.sqrt 2) = w₁ ^ 2 := by
      simp [hw₁, probReal_univ]
    have hcoeff : (1 / Real.sqrt 2) ^ 2 + (1 / 2 : ℝ) = 1 := by linarith
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [hper.1.1, hv1_sq]
    · rw [hper.1.2, hw1_sq]
    · rw [hper.2.1, hw1_sq, hcoeff, one_mul]
    · rw [hper.2.2, hv1_sq, hcoeff, one_mul]
  · exact meanSquare_lyapunovStable_of_averagedGain_eq_one hqb_eq
      (fun n hn ↦ (hmeas n hn).1) (fun n hn ↦ (hmeas n hn).2)
      (fun n hn ↦ (hmem n hn).1) (fun n hn ↦ (hmem n hn).2)
      (fun n hn ↦ (hmean n hn).1) (fun n hn ↦ (hmean n hn).2)
      (fun n hn ↦ (hsq n hn).1) (fun n hn ↦ (hsq n hn).2) hindep

end IntendedDomainRegimes

end Papers.arxiv_2207_07855

end
