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

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Counterexamples for Source Statement Discrepancies

Explicit Lean 4 counterexamples on genuine mathematical carriers satisfying the standing assumptions
of Alexander Fradkov, *Dynamics and Stability under Iterated Sanctions and Counter-sanctions*,
`arXiv:2207.07855` (`main.tex`, lines 147–232), covering five
compiled-source statement discrepancies.

## Main declarations

- **Closed-form cumulative trajectory (Eq. (6))**:
  - `Papers.arxiv_2207_07855.counterexample_eq6`,
    `Papers.arxiv_2207_07855.counterexample_eq6_zero_x_init`.
- **Averaged gain versus total gain ($\bar q > q$)**:
  - `Papers.arxiv_2207_07855.counterexample_averagedGain_lt_totalGain`.
- **Variance-sum threshold ($\sigma_x^2 + \sigma_y^2 < 1$)**:
  - `Papers.arxiv_2207_07855.counterexample_variance_sum_ge_one_stable`.
- **Pairwise uncorrelatedness versus mean-square recurrence (Eq. (8))**:
  - `Papers.arxiv_2207_07855.uncorrSampleSpace`,
    `Papers.arxiv_2207_07855.uncorrMeasure`,
    `Papers.arxiv_2207_07855.uncorrMeasure_def`,
    `Papers.arxiv_2207_07855.uncorrXi`,
    `Papers.arxiv_2207_07855.uncorrXi_def`,
    `Papers.arxiv_2207_07855.uncorrEta`,
    `Papers.arxiv_2207_07855.uncorrEta_def`,
    `Papers.arxiv_2207_07855.counterexample_uncorrelated_insufficient`.
- **Unconditional almost-sure divergence under unilateral gain escalation**:
  - `Papers.arxiv_2207_07855.collapseMeasure`,
    `Papers.arxiv_2207_07855.collapseMeasure_def`,
    `Papers.arxiv_2207_07855.collapseXi`,
    `Papers.arxiv_2207_07855.collapseXi_def`,
    `Papers.arxiv_2207_07855.collapseXi_zero`,
    `Papers.arxiv_2207_07855.collapseXi_succ`,
    `Papers.arxiv_2207_07855.collapseEta`,
    `Papers.arxiv_2207_07855.collapseEta_def`,
    `Papers.arxiv_2207_07855.collapseEta_zero`,
    `Papers.arxiv_2207_07855.collapseEta_succ`,
    `Papers.arxiv_2207_07855.counterexample_unconditional_ae_instability`.

## Source correspondence

- Eq. (6) (lines 154–166): `Papers.arxiv_2207_07855.counterexample_eq6`,
  `Papers.arxiv_2207_07855.counterexample_eq6_zero_x_init`.
- Gain comparison $\bar q > q$ (line 213):
  `Papers.arxiv_2207_07855.counterexample_averagedGain_lt_totalGain`.
- Variance threshold $\sigma_x^2 + \sigma_y^2 < 1$ (lines 214–215, 229):
  `Papers.arxiv_2207_07855.counterexample_variance_sum_ge_one_stable`.
- Uncorrelated errors and Eq. (8) (lines 199–209):
  `Papers.arxiv_2207_07855.uncorrSampleSpace`,
  `Papers.arxiv_2207_07855.uncorrMeasure`,
  `Papers.arxiv_2207_07855.uncorrXi`,
  `Papers.arxiv_2207_07855.uncorrEta`,
  `Papers.arxiv_2207_07855.counterexample_uncorrelated_insufficient`.
- Probability-1 divergence under gain escalation (line 224):
  `Papers.arxiv_2207_07855.collapseMeasure`,
  `Papers.arxiv_2207_07855.collapseXi`,
  `Papers.arxiv_2207_07855.collapseEta`,
  `Papers.arxiv_2207_07855.counterexample_unconditional_ae_instability`.

## Formalization Notes

- Statement discrepancy in Eq. (6) (lines 156–166): the preprint formula omits the initial offset
  $x_0$, omits the $(x_1 - x_0)$ geometric sum in $x_{2n}$ and the $\alpha(y_1 - y_0)$ term in
  $x_{2n+1}$, divides by $\beta$ instead of multiplying by $\alpha$, and uses exponent $q^n$
  instead of $q^{n+1}$ in $x_{2n+1}$.
- Statement discrepancy in $\bar q > q$ (line 213): for small gains and variances (for example
  $\alpha = \beta = 1/2$, $\sigma_x^2 = \sigma_y^2 = 1/100$), $\bar q = 676/10000 < 1/4 = q$; the
  valid comparison is $\bar q \ge q^2$.
- Statement discrepancy in $\sigma_x^2 + \sigma_y^2 < 1$ (lines 214–215, 229): $\sigma_x^2 +
  \sigma_y^2 < 1$ is sufficient for mean-square stabilizability, not necessary; for
  $\alpha = \beta = 1/4$ and $\sigma_x^2 = \sigma_y^2 = 3/4$, $\sigma_x^2 + \sigma_y^2 = 3/2 \ge 1$
  while $\bar q = 169/256 < 1$.
- Statement discrepancy on uncorrelatedness (lines 199–209): pairwise uncorrelatedness
  $E[\xi_n \eta_m] = 0$ (even together with temporal uncorrelatedness) does not force Eq. (8) or
  $E[v_{n+1}^2] = \bar q E[v_{n-1}^2]$.
- Statement discrepancy on unconditional probability-1 divergence (line 224): unilateral escalation
  of $\alpha$ forces mean-square divergence when $\beta > 0$ and $\sigma_y^2 > 0$, yet when
  $P(\beta + \eta_n = 0) > 0$ trajectories can hit $0$ in finite time almost surely for every
  $\alpha > 0$.
-/

public section

namespace Papers.arxiv_2207_07855

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

section PrivateBernoulliHelpers

private lemma integral_bernoulli_symm (a : ℝ) (f : ℝ → ℝ) :
    ∫ z, f z ∂Ber(a, -a, ⟨1 / 2, by norm_num⟩) =
      (1 / 2 : ℝ) * f a + (1 / 2 : ℝ) * f (-a) := by
  rw [integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  norm_num

private lemma ae_mem_pair_bernoulli (a : ℝ) :
    ∀ᵐ z ∂Ber(a, -a, ⟨1 / 2, by norm_num⟩), z = a ∨ z = -a := by
  rw [ae_iff]
  have hs : MeasurableSet ({a, -a} : Set ℝ)ᶜ :=
    ((measurableSet_singleton a).union (measurableSet_singleton (-a))).compl
  have ha : a ∉ ({a, -a} : Set ℝ)ᶜ := by simp
  have hna : -a ∉ ({a, -a} : Set ℝ)ᶜ := by simp
  have hmeas : Ber(a, -a, ⟨1 / 2, by norm_num⟩) ({a, -a} : Set ℝ)ᶜ = 0 :=
    bernoulliMeasure_apply_of_notMem_of_notMem ⟨1 / 2, by norm_num⟩ hs ha hna
  convert hmeas using 2
  ext z
  simp [not_or]

private lemma integrable_eval_infinitePi {ι : Type*} (P : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] (i : ι) {f : ℝ → ℝ} (hf : Measurable f)
    (hint : Integrable f (P i)) :
    Integrable (fun ω : ι → ℝ ↦ f (ω i)) (Measure.infinitePi P) :=
  (measurePreserving_eval_infinitePi P i).integrable_comp hf.aestronglyMeasurable |>.mpr hint

private lemma memLp_eval_infinitePi {ι : Type*} (P : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] (i : ι) (hint : Integrable (fun z : ℝ ↦ z ^ 2) (P i)) :
    MemLp (fun ω : ι → ℝ ↦ ω i) 2 (Measure.infinitePi P) := by
  rw [memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable]
  exact integrable_eval_infinitePi P i (measurable_id.pow_const 2) hint

private lemma integral_eval_infinitePi {ι : Type*} (P : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] (i : ι) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω : ι → ℝ, f (ω i) ∂Measure.infinitePi P = ∫ z, f z ∂P i := by
  rw [← integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable,
    Measure.infinitePi_map_eval]

private lemma ae_eval_infinitePi {ι : Type*} (P : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] (i : ι) {p : ℝ → Prop}
    (hp : ∀ᵐ z ∂P i, p z) :
    ∀ᵐ ω : ι → ℝ ∂Measure.infinitePi P, p (ω i) :=
  (measurePreserving_eval_infinitePi P i).quasiMeasurePreserving.ae hp

private lemma symmBerProduct_props (a b : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
      IsProbabilityMeasure μ ∧
      ∃ ξ η : ℕ → Ω → ℝ,
        (∀ n, Measurable (ξ n) ∧ Measurable (η n)) ∧
        (∀ n, MemLp (ξ n) 2 μ ∧ MemLp (η n) 2 μ) ∧
        (∀ n, ∫ ω, ξ n ω ∂μ = 0 ∧ ∫ ω, η n ω ∂μ = 0) ∧
        (∀ n, ∫ ω, ξ n ω ^ 2 ∂μ = a ^ 2 ∧ ∫ ω, η n ω ^ 2 ∂μ = b ^ 2) ∧
        (∀ m n, IdentDistrib (ξ m) (ξ n) μ μ ∧ IdentDistrib (η m) (η n) μ μ) ∧
        iIndepFun (stochasticNoiseFamily ξ η) μ := by
  let P : Bool × ℕ → Measure ℝ := fun p ↦
    if p.1 then Ber(a, -a, ⟨1 / 2, by norm_num⟩) else Ber(b, -b, ⟨1 / 2, by norm_num⟩)
  have _ : ∀ p : Bool × ℕ, IsProbabilityMeasure (P p) := fun p ↦ by
    cases p.1 <;> dsimp only [P] <;> split_ifs <;> infer_instance
  let μ : Measure (Bool × ℕ → ℝ) := Measure.infinitePi P
  let ξ : ℕ → (Bool × ℕ → ℝ) → ℝ := fun n ω ↦ ω (true, n)
  let η : ℕ → (Bool × ℕ → ℝ) → ℝ := fun n ω ↦ ω (false, n)
  refine ⟨Bool × ℕ → ℝ, inferInstance, μ, inferInstance, ξ, η, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨measurable_pi_apply (true, n), measurable_pi_apply (false, n)⟩
  · intro n
    refine ⟨memLp_eval_infinitePi P (true, n) ?_, memLp_eval_infinitePi P (false, n) ?_⟩
    · simp only [P, ↓reduceIte]
      exact integrable_bernoulliMeasure a (-a) ⟨1 / 2, by norm_num⟩ _
    · simp only [P, Bool.false_eq_true, ↓reduceIte]
      exact integrable_bernoulliMeasure b (-b) ⟨1 / 2, by norm_num⟩ _
  · intro n
    refine ⟨?_, ?_⟩
    · dsimp only [μ, ξ]
      rw [integral_eval_infinitePi P (true, n) (f := fun z : ℝ ↦ z) measurable_id]
      simp only [P, ↓reduceIte, integral_bernoulli_symm]
      ring
    · dsimp only [μ, η]
      rw [integral_eval_infinitePi P (false, n) (f := fun z : ℝ ↦ z) measurable_id]
      simp only [P, Bool.false_eq_true, ↓reduceIte, integral_bernoulli_symm]
      ring
  · intro n
    refine ⟨?_, ?_⟩
    · dsimp only [μ, ξ]
      rw [integral_eval_infinitePi P (true, n) (f := fun z : ℝ ↦ z ^ 2)
        (measurable_id.pow_const 2)]
      simp only [P, ↓reduceIte, integral_bernoulli_symm]
      ring
    · dsimp only [μ, η]
      rw [integral_eval_infinitePi P (false, n) (f := fun z : ℝ ↦ z ^ 2)
        (measurable_id.pow_const 2)]
      simp only [P, Bool.false_eq_true, ↓reduceIte, integral_bernoulli_symm]
      ring
  · intro m n
    refine ⟨?_, ?_⟩
    · refine ⟨(measurable_pi_apply (true, m)).aemeasurable,
        (measurable_pi_apply (true, n)).aemeasurable, ?_⟩
      change (Measure.infinitePi P).map (fun ω : Bool × ℕ → ℝ ↦ ω (true, m)) =
        (Measure.infinitePi P).map (fun ω : Bool × ℕ → ℝ ↦ ω (true, n))
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
    · refine ⟨(measurable_pi_apply (false, m)).aemeasurable,
        (measurable_pi_apply (false, n)).aemeasurable, ?_⟩
      change (Measure.infinitePi P).map (fun ω : Bool × ℕ → ℝ ↦ ω (false, m)) =
        (Measure.infinitePi P).map (fun ω : Bool × ℕ → ℝ ↦ ω (false, n))
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  · have hind : iIndepFun (fun p (ω : Bool × ℕ → ℝ) ↦ ω p) μ :=
      iIndepFun_infinitePi (P := P) (X := fun _ ↦ id) (fun _ ↦ measurable_id)
    let g : Bool × ℕ → Bool × ℕ := fun p ↦ (p.1, p.2 + 1)
    have hg : Function.Injective g := by
      intro p₁ p₂ h
      cases p₁; cases p₂
      simp only [g, Prod.mk.injEq, Nat.add_right_cancel_iff] at h
      exact Prod.ext h.1 h.2
    have hcomp : (fun p ω ↦ ω (g p)) = stochasticNoiseFamily ξ η := by
      ext p ω
      cases p with
      | mk b' k =>
        cases b' <;> simp [g, stochasticNoiseFamily_apply, ξ, η]
    rw [← hcomp]
    exact hind.precomp hg

end PrivateBernoulliHelpers

section DiscrepancyEq6

/-- Counterexample to the simplified trajectory formula `(q ^ n - 1) / (q - 1) * (y 1 - y 0) / β`
and `(q ^ n - 1) / (q - 1) * (x 1 - x 0) / β`: taking `α = 2`, `β = 2`, `x 0 = 0`, `x 1 = 1`,
`y 0 = 0`, and `y 1 = 1` gives `totalGain α β = 4 ≠ 1`, `x 2 = 3`, and `x 3 = 7`, whereas those
expressions evaluate at `n = 1` to `1 / 2` for both `x (2 * 1)` and `x (2 * 1 + 1)`. -/
theorem counterexample_eq6 :
    ∃ α > 0, ∃ β > 0, ∃ x y : ℕ → ℝ,
      IsSanctionsSystem α β x y ∧ totalGain α β ≠ 1 ∧
      x (2 * 1) ≠ (totalGain α β ^ 1 - 1) / (totalGain α β - 1) * (y 1 - y 0) / β ∧
      x (2 * 1 + 1) ≠ (totalGain α β ^ 1 - 1) / (totalGain α β - 1) * (x 1 - x 0) / β := by
  let x := sanctionsX 2 2 0 1 0 1
  let y := sanctionsY 2 2 0 1 0 1
  refine ⟨2, by norm_num, 2, by norm_num, x, y,
    isSanctionsSystem_sanctions 2 2 0 1 0 1, ?_, ?_, ?_⟩
  · rw [totalGain_def]
    norm_num
  · have hx0 : x 0 = 0 := sanctionsX_zero 2 2 0 1 0 1
    have hx1 : x 1 = 1 := sanctionsX_one 2 2 0 1 0 1
    have hy0 : y 0 = 0 := sanctionsY_zero 2 2 0 1 0 1
    have hy1 : y 1 = 1 := sanctionsY_one 2 2 0 1 0 1
    have hx2 : x 2 = x 1 + 2 * (y 1 - y 0) := sanctionsX_add_two 2 2 0 1 0 1 0
    rw [totalGain_def]
    norm_num [hx2, hx1, hy1, hy0]
  · have hx0 : x 0 = 0 := sanctionsX_zero 2 2 0 1 0 1
    have hx1 : x 1 = 1 := sanctionsX_one 2 2 0 1 0 1
    have hy0 : y 0 = 0 := sanctionsY_zero 2 2 0 1 0 1
    have hy1 : y 1 = 1 := sanctionsY_one 2 2 0 1 0 1
    have hx2 : x 2 = x 1 + 2 * (y 1 - y 0) := sanctionsX_add_two 2 2 0 1 0 1 0
    have hy2 : y 2 = y 1 + 2 * (x 1 - x 0) := sanctionsY_add_two 2 2 0 1 0 1 0
    have hx3 : x 3 = x 2 + 2 * (y 2 - y 1) := sanctionsX_add_two 2 2 0 1 0 1 1
    rw [totalGain_def]
    norm_num [hx3, hx2, hy2, hx1, hx0, hy1, hy0]

/-- Counterexample to the same simplified trajectory formula even when `x 0 = 0` and `x 1 = 0`:
taking `α = 2`, `β = 2`, `y 0 = 0`, and `y 1 = 1` gives `totalGain α β = 4 ≠ 1`, `x 2 = 2`, and
`x 3 = 2`, whereas `(q ^ 1 - 1) / (q - 1) * (y 1 - y 0) / β = 1 / 2` (reflecting the `1 / β`
versus `α` factor) and `(q ^ 1 - 1) / (q - 1) * (x 1 - x 0) / β = 0` (reflecting the omitted
`α * (y 1 - y 0)` term). -/
theorem counterexample_eq6_zero_x_init :
    ∃ α > 0, ∃ β > 0, ∃ x y : ℕ → ℝ,
      IsSanctionsSystem α β x y ∧ totalGain α β ≠ 1 ∧
      x 0 = 0 ∧ x 1 = 0 ∧
      x (2 * 1) ≠ (totalGain α β ^ 1 - 1) / (totalGain α β - 1) * (y 1 - y 0) / β ∧
      x (2 * 1 + 1) ≠ (totalGain α β ^ 1 - 1) / (totalGain α β - 1) * (x 1 - x 0) / β := by
  let x := sanctionsX 2 2 0 0 0 1
  let y := sanctionsY 2 2 0 0 0 1
  refine ⟨2, by norm_num, 2, by norm_num, x, y,
    isSanctionsSystem_sanctions 2 2 0 0 0 1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [totalGain_def]
    norm_num
  · exact sanctionsX_zero 2 2 0 0 0 1
  · exact sanctionsX_one 2 2 0 0 0 1
  · have hx1 : x 1 = 0 := sanctionsX_one 2 2 0 0 0 1
    have hy0 : y 0 = 0 := sanctionsY_zero 2 2 0 0 0 1
    have hy1 : y 1 = 1 := sanctionsY_one 2 2 0 0 0 1
    have hx2 : x 2 = x 1 + 2 * (y 1 - y 0) := sanctionsX_add_two 2 2 0 0 0 1 0
    rw [totalGain_def]
    norm_num [hx2, hx1, hy1, hy0]
  · have hx0 : x 0 = 0 := sanctionsX_zero 2 2 0 0 0 1
    have hx1 : x 1 = 0 := sanctionsX_one 2 2 0 0 0 1
    have hy0 : y 0 = 0 := sanctionsY_zero 2 2 0 0 0 1
    have hy1 : y 1 = 1 := sanctionsY_one 2 2 0 0 0 1
    have hx2 : x 2 = x 1 + 2 * (y 1 - y 0) := sanctionsX_add_two 2 2 0 0 0 1 0
    have hy2 : y 2 = y 1 + 2 * (x 1 - x 0) := sanctionsY_add_two 2 2 0 0 0 1 0
    have hx3 : x 3 = x 2 + 2 * (y 2 - y 1) := sanctionsX_add_two 2 2 0 0 0 1 1
    rw [totalGain_def]
    norm_num [hx3, hx2, hy2, hx1, hx0, hy1, hy0]

end DiscrepancyEq6

section DiscrepancyGainComparison

/-- Counterexample to the claim `averagedGain α β σxSq σySq > totalGain α β`: for `α = 1 / 2`,
`β = 1 / 2`, and symmetric Bernoulli errors of variance `σxSq = σySq = 1 / 100` on an infinite
product probability space, `averagedGain α β σxSq σySq = 676 / 10000 < 1 / 4 = totalGain α β`. -/
theorem counterexample_averagedGain_lt_totalGain :
    ∃ α > 0, ∃ β > 0, ∃ σxSq > 0, ∃ σySq > 0,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
        IsProbabilityMeasure μ ∧
        ∃ ξ η : ℕ → Ω → ℝ,
          (∀ n, Measurable (ξ n) ∧ Measurable (η n)) ∧
          (∀ n, MemLp (ξ n) 2 μ ∧ MemLp (η n) 2 μ) ∧
          (∀ n, ∫ ω, ξ n ω ∂μ = 0 ∧ ∫ ω, η n ω ∂μ = 0) ∧
          (∀ n, ∫ ω, ξ n ω ^ 2 ∂μ = σxSq ∧ ∫ ω, η n ω ^ 2 ∂μ = σySq) ∧
          (∀ m n, IdentDistrib (ξ m) (ξ n) μ μ ∧ IdentDistrib (η m) (η n) μ μ) ∧
          iIndepFun (stochasticNoiseFamily ξ η) μ ∧
          averagedGain α β σxSq σySq < totalGain α β := by
  obtain ⟨Ω, mΩ, μ, hprob, ξ, η, hmeas, hmem, hmean, hsq, hident, hind⟩ :=
    symmBerProduct_props (1 / 10) (1 / 10)
  have hsq' : ∀ n, ∫ ω, ξ n ω ^ 2 ∂μ = (1 / 100 : ℝ) ∧ ∫ ω, η n ω ^ 2 ∂μ = (1 / 100 : ℝ) := by
    intro n
    obtain ⟨hx, hy⟩ := hsq n
    norm_num at hx hy
    exact ⟨hx, hy⟩
  refine ⟨1 / 2, by norm_num, 1 / 2, by norm_num, 1 / 100, by norm_num, 1 / 100, by norm_num,
    Ω, mΩ, μ, hprob, ξ, η, hmeas, hmem, hmean, hsq', hident, hind, ?_⟩
  rw [averagedGain_def, totalGain_def]
  norm_num

end DiscrepancyGainComparison

section DiscrepancyVarianceSum

/-- Counterexample to the necessity of `σxSq + σySq < 1` for mean-square stability: with
`α = β = 1 / 4` and independent symmetric Bernoulli errors taking values `± √3 / 2` (so
`σxSq = σySq = 3 / 4` and `σxSq + σySq = 3 / 2 ≥ 1`), the averaged gain satisfies
`averagedGain α β σxSq σySq = 169 / 256 < 1`, and every solution from arbitrary deterministic
initial increments `(v₁, w₁)` is mean-square stable. -/
theorem counterexample_variance_sum_ge_one_stable :
    ∃ α > 0, ∃ β > 0, ∃ σxSq > 0, ∃ σySq > 0,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
        IsProbabilityMeasure μ ∧
        ∃ ξ η : ℕ → Ω → ℝ,
          (∀ n, Measurable (ξ n) ∧ Measurable (η n)) ∧
          (∀ n, MemLp (ξ n) 2 μ ∧ MemLp (η n) 2 μ) ∧
          (∀ n, ∫ ω, ξ n ω ∂μ = 0 ∧ ∫ ω, η n ω ∂μ = 0) ∧
          (∀ n, ∫ ω, ξ n ω ^ 2 ∂μ = σxSq ∧ ∫ ω, η n ω ^ 2 ∂μ = σySq) ∧
          (∀ m n, IdentDistrib (ξ m) (ξ n) μ μ ∧ IdentDistrib (η m) (η n) μ μ) ∧
          iIndepFun (stochasticNoiseFamily ξ η) μ ∧
          ¬ (σxSq + σySq < 1) ∧
          averagedGain α β σxSq σySq < 1 ∧
          (∀ v₁ w₁ : ℝ, ∀ v w : ℕ → Ω → ℝ,
            v 1 = (fun _ ↦ v₁) → w 1 = (fun _ ↦ w₁) →
            IsStochasticIncrementSystem α β ξ η v w →
            Tendsto (fun n ↦ ∫ ω, v n ω ^ 2 ∂μ) atTop (𝓝 0) ∧
            Tendsto (fun n ↦ ∫ ω, w n ω ^ 2 ∂μ) atTop (𝓝 0)) := by
  obtain ⟨Ω, mΩ, μ, hprob, ξ, η, hmeas, hmem, hmean, hsq, hident, hind⟩ :=
    symmBerProduct_props (Real.sqrt 3 / 2) (Real.sqrt 3 / 2)
  have hsq_val : (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsq' : ∀ n, ∫ ω, ξ n ω ^ 2 ∂μ = (3 / 4 : ℝ) ∧ ∫ ω, η n ω ^ 2 ∂μ = (3 / 4 : ℝ) := by
    intro n
    obtain ⟨hx, hy⟩ := hsq n
    rw [hsq_val] at hx hy
    exact ⟨hx, hy⟩
  have hq : averagedGain (1 / 4) (1 / 4) (3 / 4) (3 / 4) < 1 := by
    rw [averagedGain_def]
    norm_num
  refine ⟨1 / 4, by norm_num, 1 / 4, by norm_num, 3 / 4, by norm_num, 3 / 4, by norm_num,
    Ω, mΩ, μ, hprob, ξ, η, hmeas, hmem, hmean, hsq', hident, hind, by norm_num, hq, ?_⟩
  exact (meanSquare_stability_iff (fun n _ ↦ (hmeas n).1) (fun n _ ↦ (hmeas n).2)
    (fun n _ ↦ (hmem n).1) (fun n _ ↦ (hmem n).2)
    (fun n _ ↦ (hmean n).1) (fun n _ ↦ (hmean n).2)
    (fun n _ ↦ (hsq' n).1) (fun n _ ↦ (hsq' n).2) hind).mpr hq

end DiscrepancyVarianceSum

section DiscrepancyUncorrelated

/-- Sample space `Option (Bool × ℕ) → ℝ` for the pairwise-uncorrelated, non-independent noise
counterexample. -/
abbrev uncorrSampleSpace : Type := Option (Bool × ℕ) → ℝ

/-- Infinite product of symmetric Rademacher Bernoulli measures `Ber 1 (-1) (1 / 2)` on
`Papers.arxiv_2207_07855.uncorrSampleSpace`. -/
noncomputable def uncorrMeasure : Measure uncorrSampleSpace :=
  Measure.infinitePi fun _ ↦ bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩

/-- Definitional unfolding of `Papers.arxiv_2207_07855.uncorrMeasure`. -/
theorem uncorrMeasure_def :
    uncorrMeasure =
      Measure.infinitePi fun _ ↦ bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩ := by rfl

/-- `Papers.arxiv_2207_07855.uncorrMeasure` is a probability measure. -/
instance instIsProbabilityMeasureUncorrMeasure : IsProbabilityMeasure uncorrMeasure := by
  rw [uncorrMeasure_def]
  infer_instance

/-- First noise sequence `((1 + ω none) / 2) * ω (some (true, n))` for the uncorrelatedness
counterexample. -/
noncomputable def uncorrXi (n : ℕ) (ω : uncorrSampleSpace) : ℝ :=
  ((1 + ω none) / 2) * ω (some (true, n))

/-- Definitional unfolding of `Papers.arxiv_2207_07855.uncorrXi`. -/
theorem uncorrXi_def (n : ℕ) (ω : uncorrSampleSpace) :
    uncorrXi n ω = ((1 + ω none) / 2) * ω (some (true, n)) := by rfl

/-- Second noise sequence `((1 - ω none) / 2) * ω (some (false, n))` for the uncorrelatedness
counterexample. -/
noncomputable def uncorrEta (n : ℕ) (ω : uncorrSampleSpace) : ℝ :=
  ((1 - ω none) / 2) * ω (some (false, n))

/-- Definitional unfolding of `Papers.arxiv_2207_07855.uncorrEta`. -/
theorem uncorrEta_def (n : ℕ) (ω : uncorrSampleSpace) :
    uncorrEta n ω = ((1 - ω none) / 2) * ω (some (false, n)) := by rfl

private lemma iIndepFun_uncorrMeasure :
    iIndepFun (fun (i : Option (Bool × ℕ)) (ω : uncorrSampleSpace) ↦ ω i) uncorrMeasure := by
  rw [uncorrMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)

private lemma ae_uncorrMeasure_none :
    ∀ᵐ ω ∂uncorrMeasure, ω none = 1 ∨ ω none = -1 := by
  rw [uncorrMeasure_def]
  exact ae_eval_infinitePi
    (fun _ : Option (Bool × ℕ) ↦ bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩)
    none (ae_mem_pair_bernoulli 1)

private lemma memLp_two_uncorrCoord (i : Option (Bool × ℕ)) :
    MemLp (fun ω : uncorrSampleSpace ↦ ω i) 2 uncorrMeasure := by
  rw [uncorrMeasure_def]
  exact memLp_eval_infinitePi _ i (integrable_bernoulliMeasure 1 (-1) ⟨1 / 2, by norm_num⟩ _)

private lemma integral_uncorrCoord_pow_one (i : Option (Bool × ℕ)) :
    ∫ ω : uncorrSampleSpace, ω i ∂uncorrMeasure = 0 := by
  rw [uncorrMeasure_def, integral_eval_infinitePi _ i (f := fun z : ℝ ↦ z) measurable_id]
  simp only [integral_bernoulli_symm]
  norm_num

private lemma integral_uncorrCoord_sq (i : Option (Bool × ℕ)) :
    ∫ ω : uncorrSampleSpace, ω i ^ 2 ∂uncorrMeasure = 1 := by
  rw [uncorrMeasure_def,
    integral_eval_infinitePi _ i (f := fun z : ℝ ↦ z ^ 2) (measurable_id.pow_const 2)]
  simp only [integral_bernoulli_symm]
  norm_num

private lemma measurable_uncorrGate (s : ℝ) :
    Measurable (fun ω : uncorrSampleSpace ↦ (1 + s * ω none) / 2) :=
  (measurable_const.add (measurable_const.mul (measurable_pi_apply none))).div_const 2

private lemma memLp_two_uncorrGate (s : ℝ) :
    MemLp (fun ω : uncorrSampleSpace ↦ (1 + s * ω none) / 2) 2 uncorrMeasure := by
  rw [memLp_two_iff_integrable_sq (measurable_uncorrGate s).aestronglyMeasurable]
  rw [uncorrMeasure_def]
  exact integrable_eval_infinitePi _ none
    (by fun_prop : Measurable fun z : ℝ ↦ ((1 + s * z) / 2) ^ 2)
    (integrable_bernoulliMeasure 1 (-1) ⟨1 / 2, by norm_num⟩ _)

private lemma integral_uncorrGate_sq (s : ℝ) (hs : s ^ 2 = 1) :
    ∫ ω : uncorrSampleSpace, ((1 + s * ω none) / 2) ^ 2 ∂uncorrMeasure = 1 / 2 := by
  rw [uncorrMeasure_def,
    integral_eval_infinitePi _ none (by fun_prop : Measurable fun z : ℝ ↦ ((1 + s * z) / 2) ^ 2)]
  simp only [integral_bernoulli_symm]
  calc
    1 / 2 * ((1 + s * 1) / 2) ^ 2 + 1 / 2 * ((1 + s * -1) / 2) ^ 2
        = (1 + s ^ 2) / 4 := by ring
    _ = 1 / 2 := by rw [hs]; norm_num

private lemma indepFun_uncorrGate (s : ℝ) (p : Bool × ℕ) :
    IndepFun (fun ω : uncorrSampleSpace ↦ (1 + s * ω none) / 2)
      (fun ω : uncorrSampleSpace ↦ ω (some p)) uncorrMeasure := by
  have hne : (none : Option (Bool × ℕ)) ≠ some p := by simp
  exact (iIndepFun_uncorrMeasure.indepFun hne).comp
    (by fun_prop : Measurable fun z : ℝ ↦ (1 + s * z) / 2) measurable_id

private lemma uncorrGateProd_props (s : ℝ) (hs : s ^ 2 = 1) (p : Bool × ℕ) :
    Measurable (fun ω : uncorrSampleSpace ↦ ((1 + s * ω none) / 2) * ω (some p)) ∧
    MemLp (fun ω : uncorrSampleSpace ↦ ((1 + s * ω none) / 2) * ω (some p)) 2 uncorrMeasure ∧
    ∫ ω : uncorrSampleSpace, ((1 + s * ω none) / 2) * ω (some p) ∂uncorrMeasure = 0 ∧
    ∫ ω : uncorrSampleSpace, (((1 + s * ω none) / 2) * ω (some p)) ^ 2 ∂uncorrMeasure =
      1 / 2 := by
  have hm : Measurable (fun ω : uncorrSampleSpace ↦ ((1 + s * ω none) / 2) * ω (some p)) :=
    (measurable_uncorrGate s).mul (measurable_pi_apply (some p))
  have hmem : MemLp (fun ω : uncorrSampleSpace ↦ ((1 + s * ω none) / 2) * ω (some p))
      2 uncorrMeasure := by
    have hint : Integrable (fun ω ↦ (((1 + s * ω none) / 2) ^ 2) *
        (ω (some p) ^ 2)) uncorrMeasure :=
      ((indepFun_uncorrGate s p).comp (measurable_id.pow_const 2)
        (measurable_id.pow_const 2)).integrable_mul
        (memLp_two_uncorrGate s).integrable_sq (memLp_two_uncorrCoord _).integrable_sq
    have heq : (fun ω : uncorrSampleSpace ↦ (((1 + s * ω none) / 2) * ω (some p)) ^ 2) =
        fun ω : uncorrSampleSpace ↦ (((1 + s * ω none) / 2) ^ 2) * (ω (some p) ^ 2) := by
      ext ω; ring
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable, heq]
    exact hint
  have hmean :
      ∫ ω : uncorrSampleSpace, ((1 + s * ω none) / 2) * ω (some p) ∂uncorrMeasure = 0 := by
    rw [(indepFun_uncorrGate s p).integral_fun_mul_eq_mul_integral
      (measurable_uncorrGate s).aestronglyMeasurable (measurable_pi_apply _).aestronglyMeasurable,
      integral_uncorrCoord_pow_one (some p), mul_zero]
  have hsq :
      ∫ ω : uncorrSampleSpace, (((1 + s * ω none) / 2) * ω (some p)) ^ 2 ∂uncorrMeasure =
        1 / 2 := by
    have hsq_eq : (fun ω : uncorrSampleSpace ↦ (((1 + s * ω none) / 2) * ω (some p)) ^ 2) =
        fun ω : uncorrSampleSpace ↦ ((1 + s * ω none) / 2) ^ 2 * ω (some p) ^ 2 := by
      ext ω; ring
    have hind2 : IndepFun (fun ω : uncorrSampleSpace ↦ ((1 + s * ω none) / 2) ^ 2)
        (fun ω : uncorrSampleSpace ↦ ω (some p) ^ 2) uncorrMeasure :=
      (indepFun_uncorrGate s p).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    rw [hsq_eq, hind2.integral_fun_mul_eq_mul_integral
      ((measurable_uncorrGate s).pow_const 2).aestronglyMeasurable
      ((measurable_pi_apply _).pow_const 2).aestronglyMeasurable,
      integral_uncorrGate_sq s hs, integral_uncorrCoord_sq (some p), mul_one]
  exact ⟨hm, hmem, hmean, hsq⟩

private lemma ae_uncorrXi_mul_uncorrEta (m n : ℕ) :
    ∀ᵐ ω ∂uncorrMeasure, uncorrXi n ω * uncorrEta m ω = 0 := by
  filter_upwards [ae_uncorrMeasure_none] with ω hω
  simp only [uncorrXi_def, uncorrEta_def]
  rcases hω with h1 | h1 <;> { rw [h1]; norm_num }

/-- Counterexample showing that zero means, constant variances, cross-uncorrelatedness, and even
temporal uncorrelatedness do not imply the product formula `averagedGain` or the two-step
mean-square recurrence without stronger independence: `uncorrXi` and `uncorrEta` satisfy all
second-order uncorrelatedness conditions with variances `1 / 2`, yet for `α = 1`, `β = 1` and
deterministic initial condition `(v₁, w₁) = (1, 0)`, every solution has
`∫ ω, v 3 ω ^ 2 ∂uncorrMeasure = 2`, whereas
`averagedGain 1 1 (1 / 2) (1 / 2) * ∫ ω, v 1 ω ^ 2 ∂uncorrMeasure = 9 / 4`. -/
theorem counterexample_uncorrelated_insufficient :
    IsProbabilityMeasure uncorrMeasure ∧
    (∀ n, Measurable (uncorrXi n) ∧ Measurable (uncorrEta n) ∧
      MemLp (uncorrXi n) 2 uncorrMeasure ∧ MemLp (uncorrEta n) 2 uncorrMeasure) ∧
    (∀ n, ∫ ω, uncorrXi n ω ∂uncorrMeasure = 0 ∧
      ∫ ω, uncorrEta n ω ∂uncorrMeasure = 0) ∧
    (∀ n, ∫ ω, uncorrXi n ω ^ 2 ∂uncorrMeasure = 1 / 2 ∧
      ∫ ω, uncorrEta n ω ^ 2 ∂uncorrMeasure = 1 / 2) ∧
    (∀ m n, ∫ ω, uncorrXi n ω * uncorrEta m ω ∂uncorrMeasure = 0) ∧
    (∀ m n, m ≠ n →
      ∫ ω, uncorrXi m ω * uncorrXi n ω ∂uncorrMeasure = 0 ∧
      ∫ ω, uncorrEta m ω * uncorrEta n ω ∂uncorrMeasure = 0) ∧
    (∃ v w : ℕ → uncorrSampleSpace → ℝ,
      v 1 = (fun _ ↦ 1) ∧ w 1 = (fun _ ↦ 0) ∧
      IsStochasticIncrementSystem 1 1 uncorrXi uncorrEta v w) ∧
    (∀ v w : ℕ → uncorrSampleSpace → ℝ,
      v 1 = (fun _ ↦ 1) → w 1 = (fun _ ↦ 0) →
      IsStochasticIncrementSystem 1 1 uncorrXi uncorrEta v w →
      ∫ ω, v 3 ω ^ 2 ∂uncorrMeasure = 2 ∧
      averagedGain 1 1 (1 / 2) (1 / 2) * ∫ ω, v 1 ω ^ 2 ∂uncorrMeasure = 9 / 4 ∧
      ∫ ω, v 3 ω ^ 2 ∂uncorrMeasure ≠
        averagedGain 1 1 (1 / 2) (1 / 2) * ∫ ω, v 1 ω ^ 2 ∂uncorrMeasure) := by
  have hxi_eq : ∀ n, uncorrXi n =
      fun ω ↦ ((1 + 1 * ω none) / 2) * ω (some (true, n)) := fun n ↦ by
    ext ω; simp only [uncorrXi_def, one_mul]
  have heta_eq : ∀ n, uncorrEta n =
      fun ω ↦ ((1 + (-1) * ω none) / 2) * ω (some (false, n)) := fun n ↦ by
    ext ω; simp only [uncorrEta_def]; ring
  have hxi_props := fun n ↦ uncorrGateProd_props 1 (by norm_num) (true, n)
  have heta_props := fun n ↦ uncorrGateProd_props (-1) (by norm_num) (false, n)
  have hmem_xi : ∀ n, MemLp (uncorrXi n) 2 uncorrMeasure :=
    fun n ↦ (hxi_eq n).symm ▸ (hxi_props n).2.1
  have hmem_eta : ∀ n, MemLp (uncorrEta n) 2 uncorrMeasure :=
    fun n ↦ (heta_eq n).symm ▸ (heta_props n).2.1
  have hmean_xi : ∀ n, ∫ ω, uncorrXi n ω ∂uncorrMeasure = 0 :=
    fun n ↦ by rw [hxi_eq n]; exact (hxi_props n).2.2.1
  have hmean_eta : ∀ n, ∫ ω, uncorrEta n ω ∂uncorrMeasure = 0 :=
    fun n ↦ by rw [heta_eq n]; exact (heta_props n).2.2.1
  have hsq_xi : ∀ n, ∫ ω, uncorrXi n ω ^ 2 ∂uncorrMeasure = 1 / 2 :=
    fun n ↦ by rw [hxi_eq n]; exact (hxi_props n).2.2.2
  have hsq_eta : ∀ n, ∫ ω, uncorrEta n ω ^ 2 ∂uncorrMeasure = 1 / 2 :=
    fun n ↦ by rw [heta_eq n]; exact (heta_props n).2.2.2
  refine ⟨inferInstance, fun n ↦ ⟨(hxi_eq n).symm ▸ (hxi_props n).1,
      (heta_eq n).symm ▸ (heta_props n).1, hmem_xi n, hmem_eta n⟩,
    fun n ↦ ⟨hmean_xi n, hmean_eta n⟩, fun n ↦ ⟨hsq_xi n, hsq_eta n⟩, ?_, ?_, ?_, ?_⟩
  · intro m n
    rw [integral_congr_ae (ae_uncorrXi_mul_uncorrEta m n), integral_zero]
  · intro m n hne
    have hprod_mk : ∀ b : Bool, IndepFun
        (fun ω : uncorrSampleSpace ↦ (ω none, ω (some (b, m))))
        (fun ω : uncorrSampleSpace ↦ ω (some (b, n))) uncorrMeasure := fun b ↦
      iIndepFun_uncorrMeasure.indepFun_prodMk (fun i ↦ measurable_pi_apply i)
        none (some (b, m)) (some (b, n)) (by simp)
        (by intro h; simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h; exact hne h)
    refine ⟨?_, ?_⟩
    · have hind_sq : IndepFun
          (fun ω : uncorrSampleSpace ↦ ((1 + ω none) / 2) ^ 2 * ω (some (true, m)))
          (fun ω : uncorrSampleSpace ↦ ω (some (true, n))) uncorrMeasure :=
        (hprod_mk true).comp
          (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ((1 + p.1) / 2) ^ 2 * p.2) measurable_id
      have hm_left : Measurable
          (fun ω : uncorrSampleSpace ↦ ((1 + ω none) / 2) ^ 2 * ω (some (true, m))) :=
        (((measurable_const.add (measurable_pi_apply none)).div_const 2).pow_const 2).mul
          (measurable_pi_apply _)
      have hmul_eq : (fun ω ↦ uncorrXi m ω * uncorrXi n ω) =
          fun ω ↦ (((1 + ω none) / 2) ^ 2 * ω (some (true, m))) * ω (some (true, n)) := by
        ext ω; simp only [uncorrXi_def]; ring
      rw [hmul_eq, hind_sq.integral_fun_mul_eq_mul_integral
        hm_left.aestronglyMeasurable (measurable_pi_apply _).aestronglyMeasurable,
        integral_uncorrCoord_pow_one (some (true, n)), mul_zero]
    · have hind_sq : IndepFun
          (fun ω : uncorrSampleSpace ↦ ((1 - ω none) / 2) ^ 2 * ω (some (false, m)))
          (fun ω : uncorrSampleSpace ↦ ω (some (false, n))) uncorrMeasure :=
        (hprod_mk false).comp
          (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ((1 - p.1) / 2) ^ 2 * p.2) measurable_id
      have hm_left : Measurable
          (fun ω : uncorrSampleSpace ↦ ((1 - ω none) / 2) ^ 2 * ω (some (false, m))) :=
        (((measurable_const.sub (measurable_pi_apply none)).div_const 2).pow_const 2).mul
          (measurable_pi_apply _)
      have hmul_eq : (fun ω ↦ uncorrEta m ω * uncorrEta n ω) =
          fun ω ↦ (((1 - ω none) / 2) ^ 2 * ω (some (false, m))) * ω (some (false, n)) := by
        ext ω; simp only [uncorrEta_def]; ring
      rw [hmul_eq, hind_sq.integral_fun_mul_eq_mul_integral
        hm_left.aestronglyMeasurable (measurable_pi_apply _).aestronglyMeasurable,
        integral_uncorrCoord_pow_one (some (false, n)), mul_zero]
  · refine ⟨stochasticIncV 1 1 uncorrXi uncorrEta (fun _ ↦ 1) (fun _ ↦ 0),
      stochasticIncW 1 1 uncorrXi uncorrEta (fun _ ↦ 1) (fun _ ↦ 0),
      funext fun ω ↦ stochasticIncV_one 1 1 uncorrXi uncorrEta _ _ ω,
      funext fun ω ↦ stochasticIncW_one 1 1 uncorrXi uncorrEta _ _ ω,
      isStochasticIncrementSystem_stochasticInc 1 1 uncorrXi uncorrEta _ _⟩
  · intro v w hv₁ _ hsys
    have hv3 : ∀ ω, v 3 ω = (1 + uncorrXi 2 ω) * (1 + uncorrEta 1 ω) := fun ω ↦ by
      have h1 := (isStochasticIncrementSystem_two_mul_add_one hsys 1 ω).1
      simpa only [Finset.prod_range_one, hv₁, mul_one] using h1
    have hae_sq : (fun ω ↦ v 3 ω ^ 2) =ᵐ[uncorrMeasure]
        fun ω ↦ 1 + 2 * uncorrXi 2 ω + 2 * uncorrEta 1 ω +
          uncorrXi 2 ω ^ 2 + uncorrEta 1 ω ^ 2 := by
      filter_upwards [ae_uncorrXi_mul_uncorrEta 1 2] with ω hω
      rw [hv3 ω]
      have hexp : ((1 + uncorrXi 2 ω) * (1 + uncorrEta 1 ω)) ^ 2 =
          1 + 2 * uncorrXi 2 ω + 2 * uncorrEta 1 ω + uncorrXi 2 ω ^ 2 + uncorrEta 1 ω ^ 2 +
            (4 + 2 * uncorrXi 2 ω + 2 * uncorrEta 1 ω + uncorrXi 2 ω * uncorrEta 1 ω) *
              (uncorrXi 2 ω * uncorrEta 1 ω) := by ring
      rw [hexp, hω, mul_zero, add_zero]
    have i1 : Integrable (fun _ : uncorrSampleSpace ↦ (1 : ℝ)) uncorrMeasure := integrable_const 1
    have i2 : Integrable (fun ω ↦ 2 * uncorrXi 2 ω) uncorrMeasure :=
      ((hmem_xi 2).integrable one_le_two).const_mul 2
    have i3 : Integrable (fun ω ↦ 2 * uncorrEta 1 ω) uncorrMeasure :=
      ((hmem_eta 1).integrable one_le_two).const_mul 2
    have i4 : Integrable (fun ω ↦ uncorrXi 2 ω ^ 2) uncorrMeasure := (hmem_xi 2).integrable_sq
    have i5 : Integrable (fun ω ↦ uncorrEta 1 ω ^ 2) uncorrMeasure := (hmem_eta 1).integrable_sq
    have i12 : Integrable (fun ω ↦ 1 + 2 * uncorrXi 2 ω) uncorrMeasure := i1.add i2
    have i123 : Integrable (fun ω ↦ 1 + 2 * uncorrXi 2 ω + 2 * uncorrEta 1 ω) uncorrMeasure :=
      i12.add i3
    have i1234 : Integrable
        (fun ω ↦ 1 + 2 * uncorrXi 2 ω + 2 * uncorrEta 1 ω + uncorrXi 2 ω ^ 2) uncorrMeasure :=
      i123.add i4
    have hlhs : ∫ ω, v 3 ω ^ 2 ∂uncorrMeasure = 2 := by
      rw [integral_congr_ae hae_sq,
        integral_add (f := fun ω ↦ 1 + 2 * uncorrXi 2 ω + 2 * uncorrEta 1 ω + uncorrXi 2 ω ^ 2)
          i1234 i5,
        integral_add (f := fun ω ↦ 1 + 2 * uncorrXi 2 ω + 2 * uncorrEta 1 ω) i123 i4,
        integral_add (f := fun ω ↦ 1 + 2 * uncorrXi 2 ω) i12 i3,
        integral_add (f := fun _ : uncorrSampleSpace ↦ (1 : ℝ)) i1 i2,
        integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_const_mul, hmean_xi 2, mul_zero,
        integral_const_mul, hmean_eta 1, mul_zero,
        hsq_xi 2, hsq_eta 1]
      norm_num
    have hrhs : averagedGain 1 1 (1 / 2) (1 / 2) * ∫ ω, v 1 ω ^ 2 ∂uncorrMeasure = 9 / 4 := by
      rw [averagedGain_def, hv₁]
      simp only [one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one]
      norm_num
    exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

end DiscrepancyUncorrelated

section DiscrepancyUnconditionalInstability

private lemma isProbabilityMeasure_collapse (p : Bool × ℕ) :
    IsProbabilityMeasure (if p.1 then bernoulliMeasure (1 / 2 : ℝ) (-1 / 2) ⟨1 / 2, by norm_num⟩
      else bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩) := by
  cases p.1 <;> split_ifs <;> infer_instance

/-- Infinite product probability measure on `Bool × ℕ → ℝ` with `Ber (1 / 2) (-1 / 2) (1 / 2)`
on `true`-coordinates and `Ber 1 (-1) (1 / 2)` on `false`-coordinates. -/
noncomputable def collapseMeasure : Measure (Bool × ℕ → ℝ) :=
  Measure.infinitePi fun p : Bool × ℕ ↦
    if p.1 then bernoulliMeasure (1 / 2 : ℝ) (-1 / 2) ⟨1 / 2, by norm_num⟩
    else bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩

/-- Definitional unfolding of `Papers.arxiv_2207_07855.collapseMeasure`. -/
theorem collapseMeasure_def :
    collapseMeasure = Measure.infinitePi fun p : Bool × ℕ ↦
      if p.1 then bernoulliMeasure (1 / 2 : ℝ) (-1 / 2) ⟨1 / 2, by norm_num⟩
      else bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩ := by rfl

/-- `Papers.arxiv_2207_07855.collapseMeasure` is a probability measure. -/
instance instIsProbabilityMeasureCollapseMeasure : IsProbabilityMeasure collapseMeasure := by
  rw [collapseMeasure_def]
  have _ := isProbabilityMeasure_collapse
  infer_instance

/-- First noise sequence `if n = 0 then 0 else ω (true, n - 1)` for the almost-sure collapse
counterexample. -/
noncomputable def collapseXi (n : ℕ) (ω : Bool × ℕ → ℝ) : ℝ :=
  if n = 0 then 0 else ω (true, n - 1)

/-- Definitional unfolding of `Papers.arxiv_2207_07855.collapseXi`. -/
theorem collapseXi_def (n : ℕ) (ω : Bool × ℕ → ℝ) :
    collapseXi n ω = if n = 0 then 0 else ω (true, n - 1) := by rfl

/-- Evaluation of `Papers.arxiv_2207_07855.collapseXi` at `0`. -/
@[simp, grind =]
theorem collapseXi_zero (ω : Bool × ℕ → ℝ) : collapseXi 0 ω = 0 := by
  simp only [collapseXi_def, ↓reduceIte]

/-- Evaluation of `Papers.arxiv_2207_07855.collapseXi` at `n + 1`. -/
@[simp, grind =]
theorem collapseXi_succ (n : ℕ) (ω : Bool × ℕ → ℝ) : collapseXi (n + 1) ω = ω (true, n) := by
  simp only [collapseXi_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]

/-- Second noise sequence `if n = 0 then 0 else ω (false, n - 1)` for the almost-sure collapse
counterexample. -/
noncomputable def collapseEta (n : ℕ) (ω : Bool × ℕ → ℝ) : ℝ :=
  if n = 0 then 0 else ω (false, n - 1)

/-- Definitional unfolding of `Papers.arxiv_2207_07855.collapseEta`. -/
theorem collapseEta_def (n : ℕ) (ω : Bool × ℕ → ℝ) :
    collapseEta n ω = if n = 0 then 0 else ω (false, n - 1) := by rfl

/-- Evaluation of `Papers.arxiv_2207_07855.collapseEta` at `0`. -/
@[simp, grind =]
theorem collapseEta_zero (ω : Bool × ℕ → ℝ) : collapseEta 0 ω = 0 := by
  simp only [collapseEta_def, ↓reduceIte]

/-- Evaluation of `Papers.arxiv_2207_07855.collapseEta` at `n + 1`. -/
@[simp, grind =]
theorem collapseEta_succ (n : ℕ) (ω : Bool × ℕ → ℝ) : collapseEta (n + 1) ω = ω (false, n) := by
  simp only [collapseEta_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]

private lemma ae_exists_neg_one_of_inj {f : ℕ → ℕ} (hf : Function.Injective f) :
    ∀ᵐ ω ∂collapseMeasure, ∃ j : ℕ, ω (false, f j) = -1 := by
  rw [ae_iff]
  have hle : ∀ k : ℕ, collapseMeasure {ω : Bool × ℕ → ℝ | ∀ j : ℕ, ω (false, f j) ≠ -1} ≤
      (1 / 2 : ENNReal) ^ k := by
    intro k
    let g : ℕ → Bool × ℕ := fun j ↦ (false, f j)
    have hg : Function.Injective g := fun i j hij ↦ by
      simp only [g, Prod.mk.injEq, true_and] at hij
      exact hf hij
    let s : Finset (Bool × ℕ) := (Finset.range k).image g
    let t : Bool × ℕ → Set ℝ := fun _ ↦ ({(-1 : ℝ)} : Set ℝ)ᶜ
    have hsub : {ω : Bool × ℕ → ℝ | ∀ j : ℕ, ω (false, f j) ≠ -1} ⊆
        (s : Set (Bool × ℕ)).pi t := by
      intro ω hω p hp
      simp only [s, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hp
      obtain ⟨j, _, rfl⟩ := hp
      simpa [t, g] using hω j
    have hmt : ∀ p ∈ s, MeasurableSet (t p) := fun _ _ ↦ (measurableSet_singleton (-1 : ℝ)).compl
    have hmeas_s : collapseMeasure ((s : Set (Bool × ℕ)).pi t) = (1 / 2 : ENNReal) ^ k := by
      rw [collapseMeasure_def]
      have _ := isProbabilityMeasure_collapse
      rw [Measure.infinitePi_pi _ hmt]
      have hprod : ∏ p ∈ s, (if p.1 then bernoulliMeasure (1 / 2 : ℝ) (-1 / 2) ⟨1 / 2, by norm_num⟩
          else bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩) (t p) =
          ∏ _ ∈ s, (1 / 2 : ENNReal) := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        simp only [s, Finset.mem_image, Finset.mem_range] at hp
        obtain ⟨j, _, rfl⟩ := hp
        simp only [g, Bool.false_eq_true, ↓reduceIte, t]
        rw [bernoulliMeasure_apply_of_mem_of_notMem ⟨1 / 2, by norm_num⟩
          (measurableSet_singleton (-1 : ℝ)).compl (by norm_num) (by simp)]
        conv_rhs =>
          rw [one_div, ← ENNReal.coe_ofNat, ← ENNReal.coe_inv (by norm_num : (2 : NNReal) ≠ 0)]
        exact ENNReal.coe_inj.mpr (Subtype.ext (by norm_num))
      rw [hprod, Finset.prod_const, Finset.card_image_of_injective _ hg, Finset.card_range]
    calc
      collapseMeasure {ω : Bool × ℕ → ℝ | ∀ j : ℕ, ω (false, f j) ≠ -1}
          ≤ collapseMeasure ((s : Set (Bool × ℕ)).pi t) := measure_mono hsub
      _ = (1 / 2 : ENNReal) ^ k := hmeas_s
  have hzero : collapseMeasure {ω : Bool × ℕ → ℝ | ∀ j : ℕ, ω (false, f j) ≠ -1} = 0 := by
    refine le_antisymm ?_ bot_le
    have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ENNReal) ^ k) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    exact ge_of_tendsto htend (Filter.Eventually.of_forall hle)
  convert hzero using 2
  ext ω
  simp

private lemma zero_step_chain {Ω : Type*} {α β : ℝ} {ξ η v w : ℕ → Ω → ℝ}
    (h : IsStochasticIncrementSystem α β ξ η v w) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {ω : Ω}
    (hw : w n₀ ω = 0) (m : ℕ) :
    w (n₀ + 2 * m) ω = 0 ∧ v (n₀ + 2 * m + 1) ω = 0 := by
  induction m with
  | zero =>
    simp only [mul_zero, add_zero, hw, true_and]
    rw [h.v_step hn₀ ω, hw, mul_zero]
  | succ m ih =>
    have hstep1 := h.w_step (n := n₀ + 2 * m + 1) (by omega) ω
    have hstep2 := h.v_step (n := n₀ + 2 * m + 2) (by omega) ω
    have hw_next : w (n₀ + 2 * (m + 1)) ω = 0 := by
      have heq : n₀ + 2 * (m + 1) = (n₀ + 2 * m + 1) + 1 := by omega
      rw [heq, hstep1, ih.2, mul_zero]
    refine ⟨hw_next, ?_⟩
    have heq : n₀ + 2 * (m + 1) + 1 = (n₀ + 2 * m + 2) + 1 := by omega
    rw [heq, hstep2]
    have heq2 : n₀ + 2 * m + 2 = n₀ + 2 * (m + 1) := by omega
    rw [heq2, hw_next, mul_zero]

private lemma tendsto_atTop_of_odd_even_succ_ce {f : ℕ → ℝ}
    (hodd : Tendsto (fun k ↦ f (2 * k + 1)) atTop atTop)
    (heven : Tendsto (fun k ↦ f (2 * k + 2)) atTop atTop) :
    Tendsto f atTop atTop := by
  rw [← tendsto_add_atTop_iff_nat 1, Filter.tendsto_atTop]
  intro b
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hodd.eventually_ge_atTop b)
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (heven.eventually_ge_atTop b)
  refine Filter.eventually_atTop.mpr ⟨2 * max K₁ K₂, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · have hk1 : K₁ ≤ k := by omega
    have heq : n + 1 = 2 * k + 1 := by omega
    rw [heq]
    exact hK₁ k hk1
  · have hk2 : K₂ ≤ k := by omega
    have heq : n + 1 = 2 * k + 2 := by omega
    rw [heq]
    exact hK₂ k hk2

/-- Counterexample showing that unilateral gain escalation alone need not imply almost-sure
divergence: `collapseXi` and `collapseEta` are mutually independent i.i.d. zero-mean
square-integrable noise sequences with constant variances (`σxSq = 1 / 4 > 0`, `σySq = 1 > 0`);
for every `α > 1 / 2`, `1 < averagedGain α 1 (1 / 4) 1` and the mean-square energies from
`(1, 1)` diverge to `+∞`; yet for every `α > 0` and every deterministic initial pair `(v₁, w₁)`,
every solution `(v, w)` vanishes eventually and hence converges to `(0, 0)` almost surely. -/
theorem counterexample_unconditional_ae_instability :
    IsProbabilityMeasure collapseMeasure ∧
    (∀ n ≥ 1, Measurable (collapseXi n) ∧ Measurable (collapseEta n) ∧
      MemLp (collapseXi n) 2 collapseMeasure ∧ MemLp (collapseEta n) 2 collapseMeasure) ∧
    (∀ n ≥ 1, ∫ ω, collapseXi n ω ∂collapseMeasure = 0 ∧
      ∫ ω, collapseEta n ω ∂collapseMeasure = 0) ∧
    (∀ n ≥ 1, ∫ ω, collapseXi n ω ^ 2 ∂collapseMeasure = 1 / 4 ∧
      ∫ ω, collapseEta n ω ^ 2 ∂collapseMeasure = 1) ∧
    (∀ n ≥ 1, IdentDistrib (collapseXi n) (collapseXi 1) collapseMeasure collapseMeasure ∧
      IdentDistrib (collapseEta n) (collapseEta 1) collapseMeasure collapseMeasure) ∧
    iIndepFun (stochasticNoiseFamily collapseXi collapseEta) collapseMeasure ∧
    (∀ α : ℝ, 1 / 2 < α →
      1 < averagedGain α 1 (1 / 4) 1 ∧
      ∀ v w : ℕ → (Bool × ℕ → ℝ) → ℝ,
        v 1 = (fun _ ↦ 1) → w 1 = (fun _ ↦ 1) →
        IsStochasticIncrementSystem α 1 collapseXi collapseEta v w →
        Tendsto (fun n ↦ ∫ ω, v n ω ^ 2 ∂collapseMeasure) atTop atTop ∧
        Tendsto (fun n ↦ ∫ ω, w n ω ^ 2 ∂collapseMeasure) atTop atTop) ∧
    (∀ α : ℝ, 0 < α → ∀ v₁ w₁ : ℝ, ∀ v w : ℕ → (Bool × ℕ → ℝ) → ℝ,
      v 1 = (fun _ ↦ v₁) → w 1 = (fun _ ↦ w₁) →
      IsStochasticIncrementSystem α 1 collapseXi collapseEta v w →
      (∀ᵐ ω ∂collapseMeasure, ∃ N, ∀ n ≥ N, v n ω = 0 ∧ w n ω = 0) ∧
      (∀ᵐ ω ∂collapseMeasure,
        Tendsto (fun n ↦ v n ω) atTop (𝓝 0) ∧ Tendsto (fun n ↦ w n ω) atTop (𝓝 0))) := by
  have _ := isProbabilityMeasure_collapse
  have hmeas : ∀ n ≥ 1, Measurable (collapseXi n) ∧ Measurable (collapseEta n) := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hxi : collapseXi (k + 1) = fun ω : Bool × ℕ → ℝ ↦ ω (true, k) :=
      funext fun ω ↦ collapseXi_succ k ω
    have heta : collapseEta (k + 1) = fun ω : Bool × ℕ → ℝ ↦ ω (false, k) :=
      funext fun ω ↦ collapseEta_succ k ω
    rw [hxi, heta]
    exact ⟨measurable_pi_apply (true, k), measurable_pi_apply (false, k)⟩
  have hmem : ∀ n ≥ 1,
      MemLp (collapseXi n) 2 collapseMeasure ∧ MemLp (collapseEta n) 2 collapseMeasure := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hxi : collapseXi (k + 1) = fun ω : Bool × ℕ → ℝ ↦ ω (true, k) :=
      funext fun ω ↦ collapseXi_succ k ω
    have heta : collapseEta (k + 1) = fun ω : Bool × ℕ → ℝ ↦ ω (false, k) :=
      funext fun ω ↦ collapseEta_succ k ω
    rw [hxi, heta, collapseMeasure_def]
    refine ⟨memLp_eval_infinitePi _ (true, k) ?_, memLp_eval_infinitePi _ (false, k) ?_⟩
    · simp only [↓reduceIte]
      exact integrable_bernoulliMeasure (1 / 2 : ℝ) (-1 / 2) ⟨1 / 2, by norm_num⟩ _
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact integrable_bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩ _
  have hmean : ∀ n ≥ 1,
      ∫ ω, collapseXi n ω ∂collapseMeasure = 0 ∧
      ∫ ω, collapseEta n ω ∂collapseMeasure = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp_rw [collapseXi_succ, collapseEta_succ]
    rw [collapseMeasure_def,
      integral_eval_infinitePi _ (true, k) (f := fun z : ℝ ↦ z) measurable_id,
      integral_eval_infinitePi _ (false, k) (f := fun z : ℝ ↦ z) measurable_id]
    simp only [↓reduceIte, Bool.false_eq_true, show (-1 : ℝ) / 2 = -(1 / 2) by ring,
      integral_bernoulli_symm]
    constructor <;> ring
  have hsq : ∀ n ≥ 1,
      ∫ ω, collapseXi n ω ^ 2 ∂collapseMeasure = 1 / 4 ∧
      ∫ ω, collapseEta n ω ^ 2 ∂collapseMeasure = 1 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp_rw [collapseXi_succ, collapseEta_succ]
    rw [collapseMeasure_def,
      integral_eval_infinitePi _ (true, k) (f := fun z : ℝ ↦ z ^ 2) (measurable_id.pow_const 2),
      integral_eval_infinitePi _ (false, k) (f := fun z : ℝ ↦ z ^ 2) (measurable_id.pow_const 2)]
    simp only [↓reduceIte, Bool.false_eq_true, show (-1 : ℝ) / 2 = -(1 / 2) by ring,
      integral_bernoulli_symm]
    constructor <;> norm_num
  have hident : ∀ n ≥ 1,
      IdentDistrib (collapseXi n) (collapseXi 1) collapseMeasure collapseMeasure ∧
      IdentDistrib (collapseEta n) (collapseEta 1) collapseMeasure collapseMeasure := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hxi : collapseXi (k + 1) = fun ω : Bool × ℕ → ℝ ↦ ω (true, k) :=
      funext fun ω ↦ collapseXi_succ k ω
    have hxi1 : collapseXi 1 = fun ω : Bool × ℕ → ℝ ↦ ω (true, 0) :=
      funext fun ω ↦ collapseXi_succ 0 ω
    have heta : collapseEta (k + 1) = fun ω : Bool × ℕ → ℝ ↦ ω (false, k) :=
      funext fun ω ↦ collapseEta_succ k ω
    have heta1 : collapseEta 1 = fun ω : Bool × ℕ → ℝ ↦ ω (false, 0) :=
      funext fun ω ↦ collapseEta_succ 0 ω
    rw [hxi, hxi1, heta, heta1]
    refine ⟨⟨(measurable_pi_apply _).aemeasurable, (measurable_pi_apply _).aemeasurable, ?_⟩,
      ⟨(measurable_pi_apply _).aemeasurable, (measurable_pi_apply _).aemeasurable, ?_⟩⟩
    · rw [collapseMeasure_def, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
    · rw [collapseMeasure_def, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hind : iIndepFun (stochasticNoiseFamily collapseXi collapseEta) collapseMeasure := by
    have hcomp : stochasticNoiseFamily collapseXi collapseEta =
        fun (p : Bool × ℕ) (ω : Bool × ℕ → ℝ) ↦ ω p := by
      ext p ω
      cases p with
      | mk b k =>
        cases b <;> simp [stochasticNoiseFamily_apply, collapseXi_succ, collapseEta_succ]
    rw [hcomp, collapseMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  refine ⟨inferInstance,
    fun n hn ↦ ⟨(hmeas n hn).1, (hmeas n hn).2, (hmem n hn).1, (hmem n hn).2⟩,
    hmean, hsq, hident, hind, ?_, ?_⟩
  · intro α hα
    have hq : 1 < averagedGain α 1 (1 / 4) 1 := by
      rw [averagedGain_def]
      nlinarith
    refine ⟨hq, fun v w hv₁ hw₁ hsys ↦ ?_⟩
    have hst : iIndepFun
        (stochasticStateNoiseFamily collapseXi collapseEta (v 1) (w 1)) collapseMeasure := by
      rw [hv₁, hw₁]
      exact iIndepFun_stochasticStateNoiseFamily_const 1 1 hind
    have hodd := fun k ↦ integral_sq_two_mul_add_one hsys
      (by rw [hv₁]; exact measurable_const) (by rw [hw₁]; exact measurable_const)
      (by rw [hv₁]; exact memLp_const 1) (by rw [hw₁]; exact memLp_const 1)
      (fun n hn ↦ (hmeas n hn).1) (fun n hn ↦ (hmeas n hn).2)
      (fun n hn ↦ (hmem n hn).1) (fun n hn ↦ (hmem n hn).2)
      (fun n hn ↦ (hmean n hn).1) (fun n hn ↦ (hmean n hn).2)
      (fun n hn ↦ (hsq n hn).1) (fun n hn ↦ (hsq n hn).2) hst k
    have heven := fun k ↦ integral_sq_two_mul_add_two hsys
      (by rw [hv₁]; exact measurable_const) (by rw [hw₁]; exact measurable_const)
      (by rw [hv₁]; exact memLp_const 1) (by rw [hw₁]; exact memLp_const 1)
      (fun n hn ↦ (hmeas n hn).1) (fun n hn ↦ (hmeas n hn).2)
      (fun n hn ↦ (hmem n hn).1) (fun n hn ↦ (hmem n hn).2)
      (fun n hn ↦ (hmean n hn).1) (fun n hn ↦ (hmean n hn).2)
      (fun n hn ↦ (hsq n hn).1) (fun n hn ↦ (hsq n hn).2) hst k
    have hunit_v : ∫ ω, v 1 ω ^ 2 ∂collapseMeasure = 1 := by
      simp [hv₁, probReal_univ]
    have hunit_w : ∫ ω, w 1 ω ^ 2 ∂collapseMeasure = 1 := by
      simp [hw₁, probReal_univ]
    have hpow : Tendsto (fun k : ℕ ↦ averagedGain α 1 (1 / 4) 1 ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hq
    refine ⟨tendsto_atTop_of_odd_even_succ_ce ?_ ?_,
        tendsto_atTop_of_odd_even_succ_ce ?_ ?_⟩
    · have heq : (fun k ↦ ∫ ω, v (2 * k + 1) ω ^ 2 ∂collapseMeasure) =
          fun k ↦ averagedGain α 1 (1 / 4) 1 ^ k := by
        ext k; rw [(hodd k).1, hunit_v, mul_one]
      rw [heq]; exact hpow
    · have heq : (fun k ↦ ∫ ω, v (2 * k + 2) ω ^ 2 ∂collapseMeasure) =
          fun k ↦ averagedGain α 1 (1 / 4) 1 ^ k * (α ^ 2 + 1 / 4) := by
        ext k; rw [(heven k).1, hunit_w, mul_one]
      rw [heq]; exact hpow.atTop_mul_const (by positivity)
    · have heq : (fun k ↦ ∫ ω, w (2 * k + 1) ω ^ 2 ∂collapseMeasure) =
          fun k ↦ averagedGain α 1 (1 / 4) 1 ^ k := by
        ext k; rw [(hodd k).2, hunit_w, mul_one]
      rw [heq]; exact hpow
    · have heq : (fun k ↦ ∫ ω, w (2 * k + 2) ω ^ 2 ∂collapseMeasure) =
          fun k ↦ averagedGain α 1 (1 / 4) 1 ^ k * ((1 : ℝ) ^ 2 + 1) := by
        ext k; rw [(heven k).2, hunit_v, mul_one]
      rw [heq]; exact hpow.atTop_mul_const (by norm_num)
  · intro α _ _ _ v w _ _ hsys
    have heven_hit : ∀ᵐ ω ∂collapseMeasure, ∃ j₁ : ℕ, ω (false, 2 * j₁) = -1 :=
      ae_exists_neg_one_of_inj (fun i j h ↦ by omega)
    have hodd_hit : ∀ᵐ ω ∂collapseMeasure, ∃ j₂ : ℕ, ω (false, 2 * j₂ + 1) = -1 :=
      ae_exists_neg_one_of_inj (fun i j h ↦ by omega)
    have hae_ev : ∀ᵐ ω ∂collapseMeasure, ∃ N, ∀ n ≥ N, v n ω = 0 ∧ w n ω = 0 := by
      filter_upwards [heven_hit, hodd_hit] with ω ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
      have hw_even0 : w (2 * j₁ + 2) ω = 0 := by
        have hstep := hsys.w_step (n := 2 * j₁ + 1) (by omega) ω
        have heq1 : (2 * j₁ + 1) + 1 = 2 * j₁ + 2 := by omega
        rw [heq1] at hstep
        rw [hstep, collapseEta_succ, hj₁]
        ring
      have hw_odd0 : w (2 * j₂ + 3) ω = 0 := by
        have hstep := hsys.w_step (n := 2 * j₂ + 2) (by omega) ω
        have heq1 : (2 * j₂ + 2) + 1 = 2 * j₂ + 3 := by omega
        rw [heq1] at hstep
        rw [hstep, collapseEta_succ, hj₂]
        ring
      have hc1 := zero_step_chain hsys (n₀ := 2 * j₁ + 2) (by omega) hw_even0
      have hc2 := zero_step_chain hsys (n₀ := 2 * j₂ + 3) (by omega) hw_odd0
      refine ⟨max (2 * j₁ + 3) (2 * j₂ + 4), fun n hn ↦ ?_⟩
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have h1 : 2 * k = (2 * j₁ + 2) + 2 * (k - (j₁ + 1)) := by omega
        have h2 : 2 * k = (2 * j₂ + 3) + 2 * (k - (j₂ + 2)) + 1 := by omega
        exact ⟨h2 ▸ (hc2 (k - (j₂ + 2))).2, h1 ▸ (hc1 (k - (j₁ + 1))).1⟩
      · have h1 : 2 * k + 1 = (2 * j₁ + 2) + 2 * (k - (j₁ + 1)) + 1 := by omega
        have h2 : 2 * k + 1 = (2 * j₂ + 3) + 2 * (k - (j₂ + 1)) := by omega
        exact ⟨h1 ▸ (hc1 (k - (j₁ + 1))).2, h2 ▸ (hc2 (k - (j₂ + 1))).1⟩
    refine ⟨hae_ev, ?_⟩
    filter_upwards [hae_ev] with ω ⟨N, hN⟩
    exact ⟨tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ (hN n hn).1.symm⟩),
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ (hN n hn).2.symm⟩)⟩

end DiscrepancyUnconditionalInstability

end Papers.arxiv_2207_07855

end
