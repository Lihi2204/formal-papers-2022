module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ilmun Kim,
"Comments on \"Testing Conditional Independence of Discrete Distributions\"",
arXiv:2207.02819 (v1), https://arxiv.org/abs/2207.02819.
Original paper copyright (c) 2022 Ilmun Kim, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2207_02819.ConditionalIndependenceSet
public import Papers.arxiv_2207_02819.PoissonWeightVariance

/-!
# Poissonized Conditional Independence Test Statistic and Variance Bound

This module formalizes Lemma 2 (, reproving Lemma 5.3 of Canonne,
Diakonikolas, Kane, and Stewart, 2018) of `arXiv:2207.02819v1`:

- `sliceProb`, `slicePoissonRate`: the marginal probability $p(Z = z)$ and Poissonized slice
  arrival rate $m \, p(Z = z)$ for a discrete distribution $p$ on
  $\mathrm{Fin}\,\ell_1 \times \mathrm{Fin}\,\ell_2 \times \mathrm{Fin}\,n$ and sample-size
  parameter $m : \mathbb{R}_{\ge 0}$.
- `condIndepTestStat`: the Poissonized conditional-independence test statistic
  $D = \sum_{z \in \mathrm{Fin}\,n} \sigma_z \omega_z \varepsilon_z'^2 \mathbf{1}(\sigma_z \ge 4)$,
  expressed via `scaledSliceTvDefect` and `poissonTruncWeight`.
- `memLp_condIndepTestStat`, `integrable_condIndepTestStat`, `integral_condIndepTestStat_eq_sum`,
  and `variance_condIndepTestStat_eq_sum`: $L^2$-integrability of $D$ and the independent-sum
  variance identity
  $\mathrm{Var}[D] = \sum_z \varepsilon_z'^4 \mathrm{Var}[\sigma_z \omega_z \mathbf{1}_{z}]$.
- `variance_condIndepTestStat_le` and `exists_const_variance_condIndepTestStat_le`:
  existence of an absolute constant $C > 0$ such that $\mathrm{Var}[D] \le C \, \mathbb{E}[D]$
  for all domain sizes $(\ell_1, \ell_2, n)$, distributions $p$, rates $m \ge 0$, and independent
  Poisson counts $\sigma_z \sim \mathrm{Poisson}(m \, p(Z = z))$.
- `exists_condIndepTestStat_witness_fin_two`: concrete joint inhabitation on
  $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ for a separated alternative
  distribution $p \in \mathcal{P}_1(1/6)$ with strictly positive expectation $\mathbb{E}[D] > 0$.

## Main declarations

- `sliceProb`, `sliceProb_def`, `coe_sliceProb`,
  `slicePoissonRate`, `slicePoissonRate_def`, `coe_slicePoissonRate`.
- `condIndepTestStat`, `condIndepTestStat_def`, `condIndepTestStat_nonneg`,
  `memLp_condIndepTestStat`, `integrable_condIndepTestStat`,
  `integral_condIndepTestStat_eq_sum`, `variance_condIndepTestStat_eq_sum`.
- `variance_condIndepTestStat_le`, `exists_const_variance_condIndepTestStat_le`.
- `exists_condIndepTestStat_witness_fin_two`.

## Source correspondence

Formalizes Section 2 (, lines 171–187) of
`main.tex` (`arXiv:2207.02819v1`):

- Slice Poisson parameters $m \mathbb{P}(Z = z)$: `sliceProb`, `slicePoissonRate`.
- Test statistic
  $D = \sum_{z \in [n]} \sigma_z \omega_z \varepsilon_z'^2 \mathbf{1}(\sigma_z \ge 4)$:
  `condIndepTestStat`.
- Variance expansion
  $\mathrm{Var}[D] = \sum_z \varepsilon_z'^4 \mathrm{Var}[\sigma_z \omega_z \mathbf{1}_{z}]$:
  `variance_condIndepTestStat_eq_sum`.
- Lemma 2 (, Lemma 5.3 of Canonne et al., 2018):
  `variance_condIndepTestStat_le`, `exists_const_variance_condIndepTestStat_le`.
-/

public section

namespace Papers.arxiv_2207_02819

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

noncomputable section

/-! ### 1. Slice marginal probabilities and Poissonized test statistic $D$ -/

/-- The marginal probability $p(Z = z)$ of slice $z \in \mathrm{Fin}\,n$ under a discrete
measure $p$ on $\mathrm{Fin}\,\ell_1 \times \mathrm{Fin}\,\ell_2 \times \mathrm{Fin}\,n$,
packaged as `ℝ≥0`. -/
def sliceProb {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) : ℝ≥0 :=
  ⟨(p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ ω.2.2) ⁻¹' {z}), measureReal_nonneg⟩

/-- Definitional unfolding of `sliceProb`. -/
theorem sliceProb_def {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) :
    sliceProb p z =
      ⟨(p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ ω.2.2) ⁻¹' {z}),
        measureReal_nonneg⟩ := by
  rfl

@[simp, grind =]
theorem coe_sliceProb {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (z : Fin n) :
    (sliceProb p z : ℝ) =
      (p : Measure (Fin ℓ₁ × Fin ℓ₂ × Fin n)).real ((fun ω ↦ ω.2.2) ⁻¹' {z}) := by
  rfl

/-- The Poissonized slice arrival rate $m \, p(Z = z)$ for sample-size parameter
$m : \mathbb{R}_{\ge 0}$ and slice $z \in \mathrm{Fin}\,n$. -/
def slicePoissonRate {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (m : ℝ≥0) (z : Fin n) : ℝ≥0 :=
  m * sliceProb p z

/-- Definitional unfolding of `slicePoissonRate`. -/
theorem slicePoissonRate_def {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (m : ℝ≥0) (z : Fin n) :
    slicePoissonRate p m z = m * sliceProb p z := by
  rfl

@[simp, grind =]
theorem coe_slicePoissonRate {ℓ₁ ℓ₂ n : ℕ}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (m : ℝ≥0) (z : Fin n) :
    (slicePoissonRate p m z : ℝ) = (m : ℝ) * (sliceProb p z : ℝ) := by
  rfl

/-- The Poissonized conditional-independence test statistic
$D = \sum_z \sigma_z \omega_z \varepsilon_z'^2 \mathbf{1}_{4 \le \sigma_z}$
with $\omega_z = \sqrt{\min(\sigma_z, \ell_1)\min(\sigma_z, \ell_2)}$ and
$\varepsilon_z' = \varepsilon_z / \sqrt{4\ell_1\ell_2}$. -/
def condIndepTestStat {ℓ₁ ℓ₂ n : ℕ} {Ω : Type*}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (σ : Fin n → Ω → ℕ) (ω : Ω) : ℝ :=
  ∑ z : Fin n, (scaledSliceTvDefect p z) ^ 2 * poissonTruncWeight (ℓ₁ : ℝ) (ℓ₂ : ℝ) (σ z ω)

/-- Definitional unfolding of `condIndepTestStat`. -/
theorem condIndepTestStat_def {ℓ₁ ℓ₂ n : ℕ} {Ω : Type*}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (σ : Fin n → Ω → ℕ) (ω : Ω) :
    condIndepTestStat p σ ω =
      ∑ z : Fin n,
        (scaledSliceTvDefect p z) ^ 2 * poissonTruncWeight (ℓ₁ : ℝ) (ℓ₂ : ℝ) (σ z ω) := by
  rfl

/-- Pointwise nonnegativity of the test statistic `condIndepTestStat p σ`. -/
theorem condIndepTestStat_nonneg {ℓ₁ ℓ₂ n : ℕ} {Ω : Type*}
    (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (σ : Fin n → Ω → ℕ) (ω : Ω) :
    0 ≤ condIndepTestStat p σ ω := by
  rw [condIndepTestStat_def]
  exact Finset.sum_nonneg fun z _ ↦
    mul_nonneg (sq_nonneg _) (poissonTruncWeight_nonneg (ℓ₁ : ℝ) (ℓ₂ : ℝ) (σ z ω))

/-! ### 2. $L^2$-integrability, expectation, and variance decomposition of $D$ -/

section TestStatMoments

variable {ℓ₁ ℓ₂ n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)} {m : ℝ≥0} {σ : Fin n → Ω → ℕ}

/-- When each slice count `σ z` has law `Po(slicePoissonRate p m z)` under `P`, the test statistic
`condIndepTestStat p σ` belongs to `L^q(P)` for every `q : ℝ≥0`. -/
theorem memLp_condIndepTestStat
    (hσ : ∀ z : Fin n, HasLaw (σ z) Po(slicePoissonRate p m z) P) (q : ℝ≥0) :
    MemLp (condIndepTestStat p σ) q P := by
  have hfun : condIndepTestStat p σ = fun ω ↦
      ∑ z : Fin n,
        (scaledSliceTvDefect p z) ^ 2 * poissonTruncWeight (ℓ₁ : ℝ) (ℓ₂ : ℝ) (σ z ω) :=
    funext (condIndepTestStat_def p σ)
  rw [hfun]
  exact memLp_finsetSum Finset.univ fun z _ ↦
    (memLp_poissonTruncWeight_of_hasLaw (hσ z) (ℓ₁ : ℝ) (ℓ₂ : ℝ) q).const_mul _

/-- Integrability of `condIndepTestStat p σ` under `P` when each `σ z` is Poisson-distributed. -/
theorem integrable_condIndepTestStat
    (hσ : ∀ z : Fin n, HasLaw (σ z) Po(slicePoissonRate p m z) P) :
    Integrable (condIndepTestStat p σ) P := by
  have hfun : condIndepTestStat p σ = fun ω ↦
      ∑ z : Fin n,
        (scaledSliceTvDefect p z) ^ 2 * poissonTruncWeight (ℓ₁ : ℝ) (ℓ₂ : ℝ) (σ z ω) :=
    funext (condIndepTestStat_def p σ)
  rw [hfun]
  exact integrable_finsetSum Finset.univ fun z _ ↦
    (integrable_poissonTruncWeight_of_hasLaw (hσ z) (ℓ₁ : ℝ) (ℓ₂ : ℝ)).const_mul _

/-- Linearity expansion of the expectation $\mathbb{E}[D]$ as a sum over slices
$z \in \mathrm{Fin}\,n$. -/
theorem integral_condIndepTestStat_eq_sum
    (hσ : ∀ z : Fin n, HasLaw (σ z) Po(slicePoissonRate p m z) P) :
    ∫ ω, condIndepTestStat p σ ω ∂P =
      ∑ z : Fin n,
        (scaledSliceTvDefect p z) ^ 2 *
          ∫ ω, poissonTruncWeight (ℓ₁ : ℝ) (ℓ₂ : ℝ) (σ z ω) ∂P := by
  simp_rw [condIndepTestStat_def]
  rw [integral_finsetSum _ fun z _ ↦
    (integrable_poissonTruncWeight_of_hasLaw (hσ z) (ℓ₁ : ℝ) (ℓ₂ : ℝ)).const_mul _]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [integral_const_mul]

/-- Exact variance expansion for $D$ under independent Poisson slice counts:
$\mathrm{Var}[D] = \sum_z \varepsilon_z'^4 \mathrm{Var}[\sigma_z \omega_z \mathbf{1}_{z}]$.
-/
theorem variance_condIndepTestStat_eq_sum
    (hindep : iIndepFun σ P)
    (hσ : ∀ z : Fin n, HasLaw (σ z) Po(slicePoissonRate p m z) P) :
    Var[condIndepTestStat p σ; P] =
      ∑ z : Fin n,
        (scaledSliceTvDefect p z) ^ 4 *
          Var[fun ω ↦ poissonTruncWeight (ℓ₁ : ℝ) (ℓ₂ : ℝ) (σ z ω); P] := by
  have hfun : condIndepTestStat p σ =
      ∑ z : Fin n, fun ω ↦
        (scaledSliceTvDefect p z) ^ 2 * poissonTruncWeight (ℓ₁ : ℝ) (ℓ₂ : ℝ) (σ z ω) := by
    ext ω
    simp [condIndepTestStat_def]
  rw [hfun, IndepFun.variance_sum
    (fun z _ ↦ (memLp_poissonTruncWeight_of_hasLaw (hσ z) (ℓ₁ : ℝ) (ℓ₂ : ℝ) 2).const_mul _)
    (fun i _ j _ hij ↦ (hindep.indepFun hij).comp
      (measurable_const.mul (measurable_poissonTruncWeight (ℓ₁ : ℝ) (ℓ₂ : ℝ)))
      (measurable_const.mul (measurable_poissonTruncWeight (ℓ₁ : ℝ) (ℓ₂ : ℝ))))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [variance_const_mul]
  ring

/-! ### 3. Main Lemma 2: Variance bound for $D$ -/

/-- Explicit linear variance-to-expectation bound for the Poissonized conditional-independence
test statistic $D$ (, Lemma 5.3 of Canonne et al., 2018):
`Var[D; P] ≤ (28 + 115200 * exp 16) * ∫ ω, D ω ∂P`. -/
theorem variance_condIndepTestStat_le
    (hindep : iIndepFun σ P)
    (hσ : ∀ z : Fin n, HasLaw (σ z) Po(slicePoissonRate p m z) P) :
    Var[condIndepTestStat p σ; P] ≤
      (28 + 115200 * exp 16) * ∫ ω, condIndepTestStat p σ ω ∂P := by
  rw [variance_condIndepTestStat_eq_sum hindep hσ,
    integral_condIndepTestStat_eq_sum hσ, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  rcases Nat.eq_zero_or_pos ℓ₁ with rfl | h₁
  · exfalso
    have huniv : (p : Measure (Fin 0 × Fin ℓ₂ × Fin n)) Set.univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at huniv
    exact zero_ne_one huniv
  rcases Nat.eq_zero_or_pos ℓ₂ with rfl | h₂
  · exfalso
    have huniv : (p : Measure (Fin ℓ₁ × Fin 0 × Fin n)) Set.univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at huniv
    exact zero_ne_one huniv
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h₁) with rfl | h₁'
  · simp [scaledSliceTvDefect_def, sliceTvDefect_eq_zero_of_fst_eq_one]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h₂) with rfl | h₂'
  · simp [scaledSliceTvDefect_def, sliceTvDefect_eq_zero_of_snd_eq_one]
  have ha2 : (2 : ℝ) ≤ (ℓ₁ : ℝ) := by exact_mod_cast h₁'
  have hb2 : (2 : ℝ) ≤ (ℓ₂ : ℝ) := by exact_mod_cast h₂'
  have hvar_z :
      Var[fun ω ↦ poissonTruncWeight (ℓ₁ : ℝ) (ℓ₂ : ℝ) (σ z ω); P] ≤
        (28 + 115200 * exp 16) * ((ℓ₁ : ℝ) * (ℓ₂ : ℝ)) *
          ∫ ω, poissonTruncWeight (ℓ₁ : ℝ) (ℓ₂ : ℝ) (σ z ω) ∂P := by
    rw [variance_poissonTruncWeight_of_hasLaw (hσ z),
      integral_poissonTruncWeight_of_hasLaw (hσ z)]
    exact variance_poissonTruncWeight_le_of_two_le ha2 hb2
  have hdefect := scaledSliceTvDefect_pow_four_mul_le_sq h₁ h₂ p z
  have hint_nonneg : 0 ≤ ∫ ω, poissonTruncWeight (ℓ₁ : ℝ) (ℓ₂ : ℝ) (σ z ω) ∂P :=
    integral_nonneg fun ω ↦ poissonTruncWeight_nonneg (ℓ₁ : ℝ) (ℓ₂ : ℝ) (σ z ω)
  have hC_nonneg : 0 ≤ 28 + 115200 * exp 16 := by positivity
  calc
    (scaledSliceTvDefect p z) ^ 4 *
        Var[fun ω ↦ poissonTruncWeight (ℓ₁ : ℝ) (ℓ₂ : ℝ) (σ z ω); P]
        ≤ (scaledSliceTvDefect p z) ^ 4 *
            ((28 + 115200 * exp 16) * ((ℓ₁ : ℝ) * (ℓ₂ : ℝ)) *
              ∫ ω, poissonTruncWeight (ℓ₁ : ℝ) (ℓ₂ : ℝ) (σ z ω) ∂P) :=
          mul_le_mul_of_nonneg_left hvar_z (by positivity)
    _ = (28 + 115200 * exp 16) *
          ((scaledSliceTvDefect p z) ^ 4 * (ℓ₁ : ℝ) * (ℓ₂ : ℝ)) *
          ∫ ω, poissonTruncWeight (ℓ₁ : ℝ) (ℓ₂ : ℝ) (σ z ω) ∂P := by ring
    _ ≤ (28 + 115200 * exp 16) * (scaledSliceTvDefect p z) ^ 2 *
          ∫ ω, poissonTruncWeight (ℓ₁ : ℝ) (ℓ₂ : ℝ) (σ z ω) ∂P :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdefect hC_nonneg) hint_nonneg
    _ = (28 + 115200 * exp 16) *
          ((scaledSliceTvDefect p z) ^ 2 *
            ∫ ω, poissonTruncWeight (ℓ₁ : ℝ) (ℓ₂ : ℝ) (σ z ω) ∂P) := by ring

end TestStatMoments

/-- Existential statement of Lemma 2 (, Lemma 5.3 of Canonne et al.,
2018): there exists an absolute constant $C > 0$ such that for every discrete domain
$[\ell_1] \times [\ell_2] \times [n]$, every joint distribution $p$, every rate $m \ge 0$, and every
independent family of Poisson slice counts $\sigma_z \sim \mathrm{Poisson}(m \, p(Z = z))$, the test
statistic $D = \sum_{z \in [n]} \sigma_z \omega_z \varepsilon_z'^2 \mathbf{1}(\sigma_z \ge 4)$
satisfies $\mathrm{Var}[D] \le C \, \mathbb{E}[D]$. -/
theorem exists_const_variance_condIndepTestStat_le :
    ∃ C > (0 : ℝ), ∀ (ℓ₁ ℓ₂ n : ℕ)
      (p : ProbabilityMeasure (Fin ℓ₁ × Fin ℓ₂ × Fin n)) (m : ℝ≥0)
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {σ : Fin n → Ω → ℕ},
      iIndepFun σ P →
      (∀ z : Fin n, HasLaw (σ z) Po(slicePoissonRate p m z) P) →
      Var[condIndepTestStat p σ; P] ≤ C * ∫ ω, condIndepTestStat p σ ω ∂P :=
  ⟨28 + 115200 * exp 16, by positivity, fun _ _ _ _ _ _ _ _ _ hindep hσ ↦
    variance_condIndepTestStat_le hindep hσ⟩

/-! ### 4. Joint non-vacuity witness on a separated alternative distribution -/

private lemma integral_poissonTruncWeight_pos_of_pos {r : ℝ≥0} (hr : 0 < r)
    {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    0 < ∫ x, poissonTruncWeight a b x ∂Po(r) := by
  have hmin : 0 < min ((r : ℝ) * √(min (r : ℝ) a * min (r : ℝ) b)) ((r : ℝ) ^ 4) := by
    refine lt_min ?_ (pow_pos hr 4)
    have h0a : 0 < min (r : ℝ) a := lt_min hr (by linarith)
    have h0b : 0 < min (r : ℝ) b := lt_min hr (by linarith)
    exact mul_pos hr (Real.sqrt_pos.mpr (mul_pos h0a h0b))
  exact lt_of_lt_of_le (mul_pos (by positivity) hmin)
    (expectation_poissonTruncWeight_ge ha hb)

/-- Concrete intended-domain inhabitation check for Lemma 2: on
$\mathrm{Fin}\,2 \times \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ with unit Poisson rate $m = 1$,
there exist a separated alternative distribution $p \in \mathcal{P}_1(1/6) \setminus \mathcal{P}_0$,
a probability space $(\Omega, P)$, and independent Poisson slice counts
$\sigma_z \sim \mathrm{Poisson}(p(Z = z))$ such that $\mathbb{E}[D] > 0$ and
$\mathrm{Var}[D] \le (28 + 115200 \exp(16)) \, \mathbb{E}[D]$. -/
theorem exists_condIndepTestStat_witness_fin_two :
    ∃ (p : ProbabilityMeasure (Fin 2 × Fin 2 × Fin 2))
      (P : Measure (Fin 2 → ℕ)),
      IsProbabilityMeasure P ∧
      p ∉ condIndepNullSet 2 2 2 ∧
      p ∈ condIndepAltSet 2 2 2 (1 / 6) ∧
      iIndepFun (fun z (ω : Fin 2 → ℕ) ↦ ω z) P ∧
      (∀ z : Fin 2, HasLaw (fun ω : Fin 2 → ℕ ↦ ω z) Po(slicePoissonRate p 1 z) P) ∧
      0 < ∫ ω, condIndepTestStat p (fun z (ω : Fin 2 → ℕ) ↦ ω z) ω ∂P ∧
      Var[condIndepTestStat p (fun z (ω : Fin 2 → ℕ) ↦ ω z); P] ≤
        (28 + 115200 * exp 16) *
          ∫ ω, condIndepTestStat p (fun z (ω : Fin 2 → ℕ) ↦ ω z) ω ∂P := by
  obtain ⟨p, hp_not_null, hp_alt⟩ := exists_mem_condIndepAltSet_fin_two
  let μ : Fin 2 → Measure ℕ := fun z ↦ Po(slicePoissonRate p 1 z)
  let P : Measure (Fin 2 → ℕ) := Measure.pi μ
  let σ : Fin 2 → (Fin 2 → ℕ) → ℕ := fun z ω ↦ ω z
  have hindep : iIndepFun σ P :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ z : Fin 2, HasLaw (σ z) Po(slicePoissonRate p 1 z) P := fun z ↦
    (measurePreserving_eval μ z).hasLaw
  have hex_z : ∃ z₀ : Fin 2, sliceTvDefect p z₀ ≠ 0 := by
    by_contra! hall
    exact hp_not_null (mem_condIndepNullSet_iff_forall_sliceTvDefect_eq_zero.mpr hall)
  obtain ⟨z₀, hz₀_def⟩ := hex_z
  have hz₀_prob : (p : Measure (Fin 2 × Fin 2 × Fin 2)) ((fun ω ↦ ω.2.2) ⁻¹' {z₀}) ≠ 0 := by
    intro h0
    apply hz₀_def
    rw [sliceTvDefect_def, sliceCondDist_eq_zero_of_measure_eq_zero h0,
      sliceMargProdDist_eq_zero_of_measure_eq_zero h0, probTvDist_self]
  have hrate_pos : 0 < slicePoissonRate p 1 z₀ := by
    rw [← NNReal.coe_pos, coe_slicePoissonRate, NNReal.coe_one, one_mul, coe_sliceProb,
      Measure.real]
    exact ENNReal.toReal_pos hz₀_prob (measure_ne_top _ _)
  have hterm_pos :
      0 < (scaledSliceTvDefect p z₀) ^ 2 *
        ∫ ω, poissonTruncWeight 2 2 (σ z₀ ω) ∂P := by
    have hdef_pos : 0 < scaledSliceTvDefect p z₀ := by
      rw [scaledSliceTvDefect_def]
      exact div_pos (lt_of_le_of_ne (sliceTvDefect_nonneg p z₀) (Ne.symm hz₀_def))
        (by positivity)
    rw [integral_poissonTruncWeight_of_hasLaw (hlaw z₀)]
    exact mul_pos (sq_pos_of_pos hdef_pos)
      (integral_poissonTruncWeight_pos_of_pos hrate_pos le_rfl le_rfl)
  have hint_pos : 0 < ∫ ω, condIndepTestStat p σ ω ∂P := by
    rw [integral_condIndepTestStat_eq_sum hlaw]
    exact Finset.sum_pos'
      (fun z _ ↦ mul_nonneg (sq_nonneg _)
        (integral_nonneg fun ω ↦ poissonTruncWeight_nonneg 2 2 (σ z ω)))
      ⟨z₀, Finset.mem_univ z₀, hterm_pos⟩
  exact ⟨p, P, inferInstance, hp_not_null, hp_alt, hindep, hlaw, hint_pos,
    variance_condIndepTestStat_le hindep hlaw⟩

end

end Papers.arxiv_2207_02819
