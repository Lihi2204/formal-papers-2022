module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, "On Solving Robust
   Log-Optimal Portfolio: A Supporting Hyperplane Approximation Approach", arXiv:2202.03858,
   https://arxiv.org/abs/2202.03858, DOI: https://doi.org/10.1016/j.ejor.2023.09.040. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03858.DrawdownMetrics

/-!
# Convex Drawdown Surrogate and Drawdown-Constrained Robust Portfolio Optimization

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
convex expected logarithmic drawdown surrogate constraint set $\mathcal{D}_{K,\delta}$, discrete
product-PMF specialization, joint domain convexity and objective concavity, and global Weierstrass
attainment for drawdown-constrained distributionally robust log-optimal portfolios from Section
6.2 of Chung-Han Hsieh, *On Solving Robust Log-Optimal Portfolio: A Supporting Hyperplane
Approximation Approach* (`arXiv:2202.03858v1`, `main.tex`).

## Main declarations

- `expectedLogDrawdown`, `drawdownSurrogateSet`, `zero_mem_drawdownSurrogateSet`,
  `mem_drawdownSurrogateSet_of_ae_le`, `concaveOn_expectedLogDrawdown`,
  `convex_drawdownSurrogateSet`, `abs_expectedLogDrawdown_sub_le`,
  `continuousOn_expectedLogDrawdown`.
- `samplePathMeasure`, `isProbabilityMeasure_samplePathMeasure`, `integral_samplePathMeasure`,
  `expectedLogDrawdown_samplePathMeasure`, `discreteDrawdownSurrogateSet`,
  `discreteDrawdownSurrogateSet_eq_drawdownSurrogateSet`, `convex_discreteDrawdownSurrogateSet`.
- `drawdown_robust_log_optimal_portfolio_concave`, `exists_isMaxOn_drawdown_robust_portfolio`,
  `exists_isMaxOn_admissible_drawdown_robust_portfolio`,
  `exists_twoAsset_twoPeriod_drawdown_witness`.

## Source correspondence

- `main.tex` (`arXiv:2202.03858v1`):
  - Section 6.2 ( and Theorem 6.1, `lines 1865–1915`):
    `expectedLogDrawdown`, `drawdownSurrogateSet`, `convex_drawdownSurrogateSet`,
    `discreteDrawdownSurrogateSet`, `drawdown_robust_log_optimal_portfolio_concave`,
    `exists_isMaxOn_drawdown_robust_portfolio`,
    `exists_isMaxOn_admissible_drawdown_robust_portfolio`,
    `exists_twoAsset_twoPeriod_drawdown_witness`.
-/

open MeasureTheory Set
open scoped Topology

@[expose] public section

namespace Papers.arxiv_2202_03858

/-- Expected logarithmic complementary drawdown surrogate functional
`∫ ω, pathLogDrawdownSum hN (fun t ↦ X t ω) K ∂μ`. -/
noncomputable def expectedLogDrawdown {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n N : ℕ} (hN : 0 < N) (X : ℕ → Ω → Fin n → ℝ) (K : Fin n → ℝ) : ℝ :=
  ∫ ω, pathLogDrawdownSum hN (fun t ↦ X t ω) K ∂μ

theorem expectedLogDrawdown_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n N : ℕ} (hN : 0 < N) (X : ℕ → Ω → Fin n → ℝ) (K : Fin n → ℝ) :
    expectedLogDrawdown μ hN X K = ∫ ω, pathLogDrawdownSum hN (fun t ↦ X t ω) K ∂μ := rfl

@[simp, grind =]
theorem expectedLogDrawdown_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n N : ℕ} (hN : 0 < N) (X : ℕ → Ω → Fin n → ℝ) :
    expectedLogDrawdown μ hN X 0 = 0 := by simp [expectedLogDrawdown_def]

/-- Convex drawdown surrogate constraint set consisting of strictly solvent portfolio weights `K`
satisfying `log (1 - δ) ≤ expectedLogDrawdown μ hN X K`. -/
noncomputable def drawdownSurrogateSet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m n N : ℕ} (hN : 0 < N) (x : Fin m → Fin n → ℝ) (X : ℕ → Ω → Fin n → ℝ) (δ : ℝ) :
    Set (Fin n → ℝ) :=
  {K | (∀ j : Fin m, 0 < 1 + ∑ a, K a * x j a) ∧ Real.log (1 - δ) ≤ expectedLogDrawdown μ hN X K}

theorem drawdownSurrogateSet_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m n N : ℕ} (hN : 0 < N) (x : Fin m → Fin n → ℝ) (X : ℕ → Ω → Fin n → ℝ) (δ : ℝ) :
    drawdownSurrogateSet μ hN x X δ =
      {K | (∀ j : Fin m, 0 < 1 + ∑ a, K a * x j a) ∧
        Real.log (1 - δ) ≤ expectedLogDrawdown μ hN X K} := rfl

@[simp, grind =]
theorem mem_drawdownSurrogateSet_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m n N : ℕ} {hN : 0 < N} {x : Fin m → Fin n → ℝ} {X : ℕ → Ω → Fin n → ℝ} {δ : ℝ}
    {K : Fin n → ℝ} :
    K ∈ drawdownSurrogateSet μ hN x X δ ↔
      (∀ j : Fin m, 0 < 1 + ∑ a, K a * x j a) ∧
        Real.log (1 - δ) ≤ expectedLogDrawdown μ hN X K := Iff.rfl

/-- For every drawdown tolerance `δ ∈ (0, 1)`, the zero portfolio weight `0` belongs to
`drawdownSurrogateSet μ hN x X δ`. -/
theorem zero_mem_drawdownSurrogateSet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m n N : ℕ} (hN : 0 < N) (x : Fin m → Fin n → ℝ) (X : ℕ → Ω → Fin n → ℝ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (0 : Fin n → ℝ) ∈ drawdownSurrogateSet μ hN x X δ := by
  rw [mem_drawdownSurrogateSet_iff, expectedLogDrawdown_zero]
  exact ⟨fun _ ↦ by simp, (Real.log_neg (by linarith [hδ.2]) (by linarith [hδ.1])).le⟩

/-- Any strictly solvent portfolio weight `K` whose almost-sure maximum percentage drawdown is at
most `δ ∈ (0, 1)` belongs to `drawdownSurrogateSet μ hN x X δ`. -/
theorem mem_drawdownSurrogateSet_of_ae_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m n N : ℕ} (hN : 0 < N) {v₀ : ℝ} (hv₀ : 0 < v₀)
    {x : Fin m → Fin n → ℝ} {X : ℕ → Ω → Fin n → ℝ} {K : Fin n → ℝ} {δ : ℝ}
    (hX_meas : ∀ i < N, Measurable (X i))
    (hX_supp : ∀ i < N, ∀ ω, X i ω ∈ Set.range x)
    (hK : ∀ j : Fin m, 0 < 1 + ∑ a, K a * x j a)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hae : ∀ᵐ ω ∂μ, maxPercentageDrawdown hN
      (fun k : Fin (N + 1) ↦ accountValue 0 K v₀ (fun t ↦ X t ω) k) ≤ δ) :
    K ∈ drawdownSurrogateSet μ hN x X δ := by
  refine ⟨hK, ?_⟩
  rw [expectedLogDrawdown_def, ← expected_log_complementaryDrawdown_eq μ hN hv₀ hX_supp hK]
  exact log_one_sub_le_expected_log_complementaryDrawdown μ hN hv₀ hX_meas hX_supp hK hδ hae

private lemma one_add_sum_comb_mul {n : ℕ} (K₁ K₂ v : Fin n → ℝ) {a b : ℝ} (hab : a + b = 1) :
    1 + ∑ c, (a • K₁ + b • K₂) c * v c =
      a * (1 + ∑ c, K₁ c * v c) + b * (1 + ∑ c, K₂ c * v c) := by
  have hsum : ∑ c, (a • K₁ + b • K₂) c * v c =
      a * (∑ c, K₁ c * v c) + b * ∑ c, K₂ c * v c := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hsum]
  calc
    1 + (a * (∑ c, K₁ c * v c) + b * ∑ c, K₂ c * v c)
        = (a + b) + (a * (∑ c, K₁ c * v c) + b * ∑ c, K₂ c * v c) := by rw [hab]
    _ = a * (1 + ∑ c, K₁ c * v c) + b * (1 + ∑ c, K₂ c * v c) := by ring

private lemma path_solv_of_supp {Ω : Type*} {m n N : ℕ} {x : Fin m → Fin n → ℝ}
    {X : ℕ → Ω → Fin n → ℝ} {K : Fin n → ℝ} (hX_supp : ∀ i < N, ∀ ω, X i ω ∈ Set.range x)
    (hK : ∀ j : Fin m, 0 < 1 + ∑ a, K a * x j a) (ω : Ω) {i : ℕ} (hi : i < N) :
    0 < 1 + ∑ a, K a * X i ω a := by
  rcases hX_supp i hi ω with ⟨j, hj⟩; rw [← hj]; exact hK j

/-- Concavity of `expectedLogDrawdown μ hN X` on any convex strictly solvent domain `S`. -/
theorem concaveOn_expectedLogDrawdown {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m n N : ℕ} (hN : 0 < N)
    {x : Fin m → Fin n → ℝ} {X : ℕ → Ω → Fin n → ℝ} {S : Set (Fin n → ℝ)}
    (hX_meas : ∀ i < N, Measurable (X i))
    (hX_supp : ∀ i < N, ∀ ω, X i ω ∈ Set.range x)
    (hSconv : Convex ℝ S) (hsolv : IsStrictlySolventOn x S) :
    ConcaveOn ℝ S (expectedLogDrawdown μ hN X) := by
  refine ⟨hSconv, fun K₁ hK₁ K₂ hK₂ a b ha hb hab ↦ ?_⟩
  simp only [expectedLogDrawdown_def, smul_eq_mul]
  have hint₁ := integrable_pathLogDrawdownSum μ hN hX_meas hX_supp K₁
  have hint₂ := integrable_pathLogDrawdownSum μ hN hX_meas hX_supp K₂
  have hint_comb := integrable_pathLogDrawdownSum μ hN hX_meas hX_supp (a • K₁ + b • K₂)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint₁.const_mul a) (hint₂.const_mul b)]
  refine integral_mono ((hint₁.const_mul a).add (hint₂.const_mul b)) hint_comb fun ω ↦ ?_
  have hpath_conc := concaveOn_pathLogDrawdownSum hN (fun t ↦ X t ω) hSconv
    fun K hK _ hi ↦ path_solv_of_supp hX_supp (isStrictlySolventOn_iff.mp hsolv K hK) ω hi
  simpa only [smul_eq_mul] using hpath_conc.2 hK₁ hK₂ ha hb hab

/-- Convexity of the drawdown surrogate constraint set `drawdownSurrogateSet μ hN x X δ`. -/
theorem convex_drawdownSurrogateSet {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m n N : ℕ} (hN : 0 < N)
    {x : Fin m → Fin n → ℝ} {X : ℕ → Ω → Fin n → ℝ}
    (hX_meas : ∀ i < N, Measurable (X i))
    (hX_supp : ∀ i < N, ∀ ω, X i ω ∈ Set.range x) (δ : ℝ) :
    Convex ℝ (drawdownSurrogateSet μ hN x X δ) := by
  let S₀ : Set (Fin n → ℝ) := {K | ∀ j : Fin m, 0 < 1 + ∑ a, K a * x j a}
  have hS₀_conv : Convex ℝ S₀ := by
    intro K₁ hK₁ K₂ hK₂ a b ha hb hab j
    set u₁ : ℝ := 1 + ∑ c, K₁ c * x j c
    set u₂ : ℝ := 1 + ∑ c, K₂ c * x j c
    rw [show 1 + ∑ c, (a • K₁ + b • K₂) c * x j c = a * u₁ + b * u₂ from
      one_add_sum_comb_mul K₁ K₂ (x j) hab]
    have hmin_pos : 0 < min u₁ u₂ := lt_min (hK₁ j) (hK₂ j)
    have h1 := mul_le_mul_of_nonneg_left (min_le_left u₁ u₂) ha
    have h2 := mul_le_mul_of_nonneg_left (min_le_right u₁ u₂) hb
    have hcomb : a * min u₁ u₂ + b * min u₁ u₂ = min u₁ u₂ := by rw [← add_mul, hab, one_mul]
    linarith
  have hS₀_solv : IsStrictlySolventOn x S₀ := isStrictlySolventOn_iff.mpr fun K hK j ↦ hK j
  have hconc := concaveOn_expectedLogDrawdown μ hN hX_meas hX_supp hS₀_conv hS₀_solv
  intro K₁ hK₁ K₂ hK₂ a b ha hb hab
  refine ⟨hS₀_conv hK₁.1 hK₂.1 ha hb hab, ?_⟩
  have hineq := hconc.2 hK₁.1 hK₂.1 ha hb hab
  simp only [smul_eq_mul] at hineq
  have hlow : Real.log (1 - δ) ≤
      a * expectedLogDrawdown μ hN X K₁ + b * expectedLogDrawdown μ hN X K₂ := by
    calc
      Real.log (1 - δ) = (a + b) * Real.log (1 - δ) := by rw [hab, one_mul]
      _ = a * Real.log (1 - δ) + b * Real.log (1 - δ) := add_mul a b _
      _ ≤ a * expectedLogDrawdown μ hN X K₁ + b * expectedLogDrawdown μ hN X K₂ :=
            add_le_add (mul_le_mul_of_nonneg_left hK₁.2 ha) (mul_le_mul_of_nonneg_left hK₂.2 hb)
  exact hlow.trans hineq

/-- Uniform difference bound on `expectedLogDrawdown μ hN X` across any probability space `(Ω, μ)`
for measurable return processes `X` supported on `Set.range x`. -/
theorem abs_expectedLogDrawdown_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m n N : ℕ} (hN : 0 < N)
    {x : Fin m → Fin n → ℝ} {X : ℕ → Ω → Fin n → ℝ}
    (hX_meas : ∀ i < N, Measurable (X i))
    (hX_supp : ∀ i < N, ∀ ω, X i ω ∈ Set.range x) (K₁ K₂ : Fin n → ℝ) :
    |expectedLogDrawdown μ hN X K₁ - expectedLogDrawdown μ hN X K₂| ≤
      (N : ℝ) * ∑ j : Fin m, |scenarioLogReturn x K₁ j - scenarioLogReturn x K₂ j| := by
  let C : ℝ := (N : ℝ) * ∑ j : Fin m, |scenarioLogReturn x K₁ j - scenarioLogReturn x K₂ j|
  rw [expectedLogDrawdown_def, expectedLogDrawdown_def,
    ← integral_sub (integrable_pathLogDrawdownSum μ hN hX_meas hX_supp K₁)
      (integrable_pathLogDrawdownSum μ hN hX_meas hX_supp K₂),
    ← Real.norm_eq_abs]
  calc
    ‖∫ ω, (pathLogDrawdownSum hN (fun t ↦ X t ω) K₁ -
        pathLogDrawdownSum hN (fun t ↦ X t ω) K₂) ∂μ‖
        ≤ ∫ ω, ‖pathLogDrawdownSum hN (fun t ↦ X t ω) K₁ -
            pathLogDrawdownSum hN (fun t ↦ X t ω) K₂‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ω : Ω, C ∂μ := by
          refine integral_mono
            (((integrable_pathLogDrawdownSum μ hN hX_meas hX_supp K₁).sub
              (integrable_pathLogDrawdownSum μ hN hX_meas hX_supp K₂)).norm)
            (integrable_const C) fun ω ↦ ?_
          rw [Real.norm_eq_abs]
          exact abs_pathLogDrawdownSum_sub_le hN (fun i hi ↦ hX_supp i hi ω) K₁ K₂
    _ = C := by simp [integral_const]

/-- Continuity of `expectedLogDrawdown μ hN X` on any strictly solvent portfolio set `S`. -/
theorem continuousOn_expectedLogDrawdown {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m n N : ℕ} (hN : 0 < N)
    {x : Fin m → Fin n → ℝ} {X : ℕ → Ω → Fin n → ℝ} {S : Set (Fin n → ℝ)}
    (hX_meas : ∀ i < N, Measurable (X i)) (hX_supp : ∀ i < N, ∀ ω, X i ω ∈ Set.range x)
    (hsolv : IsStrictlySolventOn x S) : ContinuousOn (expectedLogDrawdown μ hN X) S := by
  intro K₀ hK₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  let U : (Fin n → ℝ) → ℝ :=
    fun K ↦ (N : ℝ) * ∑ j : Fin m, |scenarioLogReturn x K j - scenarioLogReturn x K₀ j|
  have hupper : ContinuousOn U S := continuousOn_const.mul (continuousOn_finsetSum _ fun j _ ↦
    ((continuousOn_scenarioLogReturn x j
      fun K hK ↦ isStrictlySolventOn_iff.mp hsolv K hK j).sub continuousOn_const).abs)
  have h0 : U K₀ = 0 := by simp [U]
  have hnonneg : ∀ K, 0 ≤ U K :=
    fun _ ↦ mul_nonneg (Nat.cast_nonneg N) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rcases Metric.continuousWithinAt_iff.mp (hupper K₀ hK₀) ε hε with ⟨η, hη, hball⟩
  refine ⟨η, hη, fun K hK hdist ↦ ?_⟩
  have hbound := hball hK hdist
  rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg (hnonneg K)] at hbound
  rw [Real.dist_eq]
  exact (abs_expectedLogDrawdown_sub_le μ hN hX_meas hX_supp K K₀).trans_lt hbound

/-- Product probability measure on discrete `N`-period scenario paths `Fin N → Fin m` assigning
mass `∏ t : Fin N, p (ω t)` to each trajectory `ω`. -/
noncomputable def samplePathMeasure {m : ℕ} (N : ℕ) (p : Fin m → ℝ) : Measure (Fin N → Fin m) :=
  ∑ ω : Fin N → Fin m, ENNReal.ofReal (∏ t : Fin N, p (ω t)) • Measure.dirac ω

theorem samplePathMeasure_def {m : ℕ} (N : ℕ) (p : Fin m → ℝ) :
    samplePathMeasure N p =
      ∑ ω : Fin N → Fin m, ENNReal.ofReal (∏ t : Fin N, p (ω t)) • Measure.dirac ω := rfl

private lemma sum_prod_probSimplex {m : ℕ} (N : ℕ) {p : Fin m → ℝ}
    (hp : p ∈ Optimization.probSimplex m) :
    ∑ ω : Fin N → Fin m, (∏ t : Fin N, p (ω t)) = 1 := by
  have hp_sum : ∑ j : Fin m, p j = 1 := (Optimization.mem_probSimplex_iff.mp hp).2
  have hpi := (Finset.prod_univ_sum (fun _ : Fin N ↦ (Finset.univ : Finset (Fin m)))
    (fun _ j ↦ p j)).symm
  rw [Fintype.piFinset_univ] at hpi; rw [hpi]; simp [hp_sum]

/-- Whenever `p ∈ Optimization.probSimplex m`, `samplePathMeasure N p` is a probability measure on
`Fin N → Fin m`. -/
theorem isProbabilityMeasure_samplePathMeasure {m : ℕ} (N : ℕ) {p : Fin m → ℝ}
    (hp : p ∈ Optimization.probSimplex m) : IsProbabilityMeasure (samplePathMeasure N p) := by
  have hp_nonneg : ∀ j : Fin m, 0 ≤ p j := (Optimization.mem_probSimplex_iff.mp hp).1
  refine ⟨?_⟩; rw [samplePathMeasure_def, sum_apply]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ Finset.prod_nonneg fun t _ ↦ hp_nonneg (ω t),
    sum_prod_probSimplex N hp, ENNReal.ofReal_one]

/-- Integration against `samplePathMeasure N p` reduces to the finite product-probability sum over
`ω : Fin N → Fin m` whenever `0 ≤ p`. -/
theorem integral_samplePathMeasure {m N : ℕ} {p : Fin m → ℝ} (hp : ∀ j : Fin m, 0 ≤ p j)
    (f : (Fin N → Fin m) → ℝ) :
    (∫ ω, f ω ∂samplePathMeasure N p) = ∑ ω : Fin N → Fin m, (∏ t : Fin N, p (ω t)) * f ω := by
  rw [samplePathMeasure_def]
  suffices h : ∀ s : Finset (Fin N → Fin m),
      Integrable f (∑ ω ∈ s, ENNReal.ofReal (∏ t : Fin N, p (ω t)) • Measure.dirac ω) ∧
        (∫ ω, f ω ∂(∑ ω ∈ s, ENNReal.ofReal (∏ t : Fin N, p (ω t)) • Measure.dirac ω)) =
          ∑ ω ∈ s, (∏ t : Fin N, p (ω t)) * f ω from (h Finset.univ).2
  intro s; classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [integral_zero_measure]⟩
  | insert a t hat ih =>
      have ha_int : Integrable f (ENNReal.ofReal (∏ t' : Fin N, p (a t')) • Measure.dirac a) :=
        (integrable_dirac (a := a) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
      rw [Finset.sum_insert hat, Finset.sum_insert hat]
      refine ⟨ha_int.add_measure ih.1, ?_⟩
      rw [integral_add_measure ha_int ih.1, ih.2, integral_smul_measure, integral_dirac,
        smul_eq_mul, ENNReal.toReal_ofReal (Finset.prod_nonneg fun t' _ ↦ hp (a t'))]

/-- On `samplePathMeasure N p`, `expectedLogDrawdown` coincides with the discrete product-PMF
expectation of `pathLogDrawdownSum`. -/
theorem expectedLogDrawdown_samplePathMeasure {m n N : ℕ} (hN : 0 < N) (x : Fin m → Fin n → ℝ)
    {p : Fin m → ℝ} (hp : ∀ j : Fin m, 0 ≤ p j) (K : Fin n → ℝ) :
    expectedLogDrawdown (samplePathMeasure N p) hN (fun t ω ↦ samplePathReturns x ω t) K =
      ∑ ω : Fin N → Fin m,
        (∏ t : Fin N, p (ω t)) * pathLogDrawdownSum hN (samplePathReturns x ω) K := by
  rw [expectedLogDrawdown_def, integral_samplePathMeasure hp]

/-- Discrete product-PMF drawdown surrogate constraint set over `Fin N → Fin m` under `p`. -/
noncomputable def discreteDrawdownSurrogateSet {m n N : ℕ} (hN : 0 < N)
    (x : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (δ : ℝ) : Set (Fin n → ℝ) :=
  {K | (∀ j : Fin m, 0 < 1 + ∑ a, K a * x j a) ∧
    Real.log (1 - δ) ≤
      ∑ ω : Fin N → Fin m, (∏ t : Fin N, p (ω t)) * pathLogDrawdownSum hN (samplePathReturns x ω) K}

theorem discreteDrawdownSurrogateSet_def {m n N : ℕ} (hN : 0 < N)
    (x : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (δ : ℝ) :
    discreteDrawdownSurrogateSet hN x p δ =
      {K | (∀ j : Fin m, 0 < 1 + ∑ a, K a * x j a) ∧ Real.log (1 - δ) ≤
        ∑ ω : Fin N → Fin m,
          (∏ t : Fin N, p (ω t)) * pathLogDrawdownSum hN (samplePathReturns x ω) K} := rfl

@[simp, grind =]
theorem mem_discreteDrawdownSurrogateSet_iff {m n N : ℕ} {hN : 0 < N}
    {x : Fin m → Fin n → ℝ} {p : Fin m → ℝ} {δ : ℝ} {K : Fin n → ℝ} :
    K ∈ discreteDrawdownSurrogateSet hN x p δ ↔
      (∀ j : Fin m, 0 < 1 + ∑ a, K a * x j a) ∧ Real.log (1 - δ) ≤
        ∑ ω : Fin N → Fin m,
          (∏ t : Fin N, p (ω t)) * pathLogDrawdownSum hN (samplePathReturns x ω) K := Iff.rfl

/-- Whenever `0 ≤ p`, `discreteDrawdownSurrogateSet hN x p δ` coincides with `drawdownSurrogateSet`
on `samplePathMeasure N p`. -/
theorem discreteDrawdownSurrogateSet_eq_drawdownSurrogateSet {m n N : ℕ} (hN : 0 < N)
    (x : Fin m → Fin n → ℝ) {p : Fin m → ℝ} (hp : ∀ j : Fin m, 0 ≤ p j) (δ : ℝ) :
    discreteDrawdownSurrogateSet hN x p δ =
      drawdownSurrogateSet (samplePathMeasure N p) hN x (fun t ω ↦ samplePathReturns x ω t) δ := by
  ext K; simp [expectedLogDrawdown_samplePathMeasure hN x hp K]

/-- Convexity of `discreteDrawdownSurrogateSet hN x p δ` for `p ∈ Optimization.probSimplex m`. -/
theorem convex_discreteDrawdownSurrogateSet {m n N : ℕ} (hN : 0 < N)
    (x : Fin m → Fin n → ℝ) {p : Fin m → ℝ} (hp : p ∈ Optimization.probSimplex m) (δ : ℝ) :
    Convex ℝ (discreteDrawdownSurrogateSet hN x p δ) := by
  have hprob : IsProbabilityMeasure (samplePathMeasure N p) :=
    isProbabilityMeasure_samplePathMeasure N hp
  rw [discreteDrawdownSurrogateSet_eq_drawdownSurrogateSet hN x
    (Optimization.mem_probSimplex_iff.mp hp).1 δ]
  exact convex_drawdownSurrogateSet (samplePathMeasure N p) hN (fun _ _ ↦ measurable_of_finite _)
    (fun i hi ω ↦ ⟨ω ⟨i, hi⟩, (samplePathReturns_of_lt x ω hi).symm⟩) δ

/-! ### 3. Drawdown-Constrained Log-Optimal Portfolio Optimization -/

/-- Concave optimization structure of the drawdown-constrained distributionally robust log-optimal
portfolio problem: for any convex portfolio set `Kset` and nonempty ambiguity set
`Pset ⊆ Optimization.probSimplex m`, `Kset ∩ drawdownSurrogateSet μ hN x X δ` is convex and
`worstCaseLogGrowth x Pset` is concave on that domain. -/
theorem drawdown_robust_log_optimal_portfolio_concave {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m n N : ℕ} (hN : 0 < N)
    {x : Fin m → Fin n → ℝ} {X : ℕ → Ω → Fin n → ℝ}
    (hX_meas : ∀ i < N, Measurable (X i)) (hX_supp : ∀ i < N, ∀ ω, X i ω ∈ Set.range x)
    {Kset : Set (Fin n → ℝ)} (hKconv : Convex ℝ Kset)
    {Pset : Set (Fin m → ℝ)} (hPne : Pset.Nonempty) (hPsub : Pset ⊆ Optimization.probSimplex m)
    (δ : ℝ) :
    Convex ℝ (Kset ∩ drawdownSurrogateSet μ hN x X δ) ∧
      ConcaveOn ℝ (Kset ∩ drawdownSurrogateSet μ hN x X δ) (worstCaseLogGrowth x Pset) := by
  have hconv := hKconv.inter (convex_drawdownSurrogateSet μ hN hX_meas hX_supp δ)
  have hsolv : IsStrictlySolventOn x (Kset ∩ drawdownSurrogateSet μ hN x X δ) :=
    isStrictlySolventOn_iff.mpr fun _ hK j ↦ hK.2.1 j
  exact ⟨hconv, concaveOn_worstCaseLogGrowth hPne hPsub hconv hsolv⟩

/-- Global Weierstrass attainment for drawdown-constrained distributionally robust log-optimal
portfolios: when `Kset` is compact, contains `0`, and is strictly solvent across all scenarios, and
`δ ∈ (0, 1)`, the feasible domain `Kset ∩ drawdownSurrogateSet μ hN x X δ` is nonempty, closed, and
compact, and `worstCaseLogGrowth x Pset` attains its global maximum on that domain. -/
theorem exists_isMaxOn_drawdown_robust_portfolio {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m n N : ℕ} (hN : 0 < N)
    {x : Fin m → Fin n → ℝ} {X : ℕ → Ω → Fin n → ℝ}
    (hX_meas : ∀ i < N, Measurable (X i)) (hX_supp : ∀ i < N, ∀ ω, X i ω ∈ Set.range x)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {Kset : Set (Fin n → ℝ)} (hKcomp : IsCompact Kset) (hK0 : (0 : Fin n → ℝ) ∈ Kset)
    (hsolv : IsStrictlySolventOn x Kset)
    {Pset : Set (Fin m → ℝ)} (hPne : Pset.Nonempty) (hPsub : Pset ⊆ Optimization.probSimplex m) :
    (Kset ∩ drawdownSurrogateSet μ hN x X δ).Nonempty ∧
      IsClosed (Kset ∩ drawdownSurrogateSet μ hN x X δ) ∧
      IsCompact (Kset ∩ drawdownSurrogateSet μ hN x X δ) ∧
      ∃ Kstar ∈ Kset ∩ drawdownSurrogateSet μ hN x X δ,
        IsMaxOn (worstCaseLogGrowth x Pset) (Kset ∩ drawdownSurrogateSet μ hN x X δ) Kstar := by
  let F := Kset ∩ drawdownSurrogateSet μ hN x X δ
  have hF_ne : F.Nonempty := ⟨0, hK0, zero_mem_drawdownSurrogateSet μ hN x X hδ⟩
  have hF_eq : F = Kset ∩ (expectedLogDrawdown μ hN X) ⁻¹' Set.Ici (Real.log (1 - δ)) := by
    ext K
    simp only [F, Set.mem_inter_iff, mem_drawdownSurrogateSet_iff, Set.mem_preimage, Set.mem_Ici]
    exact ⟨fun ⟨hK, _, hle⟩ ↦ ⟨hK, hle⟩,
      fun ⟨hK, hle⟩ ↦ ⟨hK, fun j ↦ isStrictlySolventOn_iff.mp hsolv K hK j, hle⟩⟩
  have hF_closed : IsClosed F := hF_eq ▸ (continuousOn_expectedLogDrawdown μ hN hX_meas hX_supp
    hsolv).preimage_isClosed_of_isClosed hKcomp.isClosed isClosed_Ici
  have hF_comp : IsCompact F := IsCompact.of_isClosed_subset hKcomp hF_closed Set.inter_subset_left
  have hF_solv : IsStrictlySolventOn x F := isStrictlySolventOn_iff.mpr fun _ hK j ↦ hK.2.1 j
  exact ⟨hF_ne, hF_closed, hF_comp,
    exists_isMaxOn_worstCaseLogGrowth hF_ne hF_comp hF_solv hPne hPsub⟩

/-- Specialization of `exists_isMaxOn_drawdown_robust_portfolio` to strictly solvent
`admissibleWeightSet hm x L kMin kMax` with `0 ≤ L`, `kMin ≤ 0`, and `0 ≤ kMax`. -/
theorem exists_isMaxOn_admissible_drawdown_robust_portfolio {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m n N : ℕ} (hm : 0 < m) (hN : 0 < N)
    {x : Fin m → Fin n → ℝ} {X : ℕ → Ω → Fin n → ℝ}
    (hX_meas : ∀ i < N, Measurable (X i)) (hX_supp : ∀ i < N, ∀ ω, X i ω ∈ Set.range x)
    {L : ℝ} {kMin kMax : Fin n → ℝ} (hL : 0 ≤ L) (hkMin : ∀ i, kMin i ≤ 0)
    (hkMax : ∀ i, 0 ≤ kMax i) (hsolv : IsStrictlySolventOn x (admissibleWeightSet hm x L kMin kMax))
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {Pset : Set (Fin m → ℝ)} (hPne : Pset.Nonempty) (hPsub : Pset ⊆ Optimization.probSimplex m) :
    (admissibleWeightSet hm x L kMin kMax ∩ drawdownSurrogateSet μ hN x X δ).Nonempty ∧
      IsClosed (admissibleWeightSet hm x L kMin kMax ∩ drawdownSurrogateSet μ hN x X δ) ∧
      IsCompact (admissibleWeightSet hm x L kMin kMax ∩ drawdownSurrogateSet μ hN x X δ) ∧
      ∃ Kstar ∈ admissibleWeightSet hm x L kMin kMax ∩ drawdownSurrogateSet μ hN x X δ,
        IsMaxOn (worstCaseLogGrowth x Pset)
          (admissibleWeightSet hm x L kMin kMax ∩ drawdownSurrogateSet μ hN x X δ) Kstar :=
  exists_isMaxOn_drawdown_robust_portfolio μ hN hX_meas hX_supp hδ
    (isCompact_admissibleWeightSet hm x L kMin kMax)
    (zero_mem_admissibleWeightSet hm x hL hkMin hkMax) hsolv hPne hPsub

/-- Concrete two-asset, two-scenario, two-period (`n = 2, m = 2, N = 2`) non-vacuity witness
exhibiting a nonzero hedged portfolio `![1 / 4, 1 / 4] ≠ 0` inside
`admissibleWeightSet ∩ drawdownSurrogateSet` together with strict solvency and global robust
log-optimal portfolio attainment. -/
theorem exists_twoAsset_twoPeriod_drawdown_witness :
    let x : Fin 2 → Fin 2 → ℝ := ![![1 / 10, -1 / 10], ![-1 / 4, 3 / 10]]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let μ : Measure (Fin 2 → Fin 2) := samplePathMeasure 2 p
    let X : ℕ → (Fin 2 → Fin 2) → Fin 2 → ℝ := fun t ω ↦ samplePathReturns x ω t
    let Kset := admissibleWeightSet Nat.zero_lt_two x 1 ![0, 0] ![1 / 2, 1 / 2]
    let Dset := drawdownSurrogateSet μ Nat.zero_lt_two x X (1 / 2)
    (∀ j i, -1 < x j i) ∧ IsProbabilityMeasure μ ∧ (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (![1 / 4, 1 / 4] : Fin 2 → ℝ) ≠ 0 ∧ (![1 / 4, 1 / 4] : Fin 2 → ℝ) ∈ Kset ∩ Dset ∧
      IsStrictlySolventOn x Kset ∧
      ∃ Kstar ∈ Kset ∩ Dset,
        IsMaxOn (worstCaseLogGrowth x (Optimization.probSimplex 2)) (Kset ∩ Dset) Kstar := by
  dsimp only
  let x : Fin 2 → Fin 2 → ℝ := ![![1 / 10, -1 / 10], ![-1 / 4, 3 / 10]]
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let hm : 0 < 2 := Nat.zero_lt_two; let hN : 0 < 2 := Nat.zero_lt_two
  let μ : Measure (Fin 2 → Fin 2) := samplePathMeasure 2 p
  let X : ℕ → (Fin 2 → Fin 2) → Fin 2 → ℝ := fun t ω ↦ samplePathReturns x ω t
  let Kset := admissibleWeightSet hm x 1 ![0, 0] ![1 / 2, 1 / 2]
  let Dset := drawdownSurrogateSet μ hN x X (1 / 2)
  let Kwit : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  have hx : ∀ j i, -1 < x j i := fun j i ↦ by fin_cases j <;> fin_cases i <;> norm_num [x]
  have hp_mem : p ∈ Optimization.probSimplex 2 := by
    rw [Optimization.mem_probSimplex_iff]
    exact ⟨fun j ↦ by fin_cases j <;> norm_num [p], by rw [Fin.sum_univ_two]; norm_num [p]⟩
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_samplePathMeasure 2 hp_mem
  have hδ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hKne : Kwit ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; norm_num [Kwit] at h0
  have hmin0 : -1 / 4 ≤ scenarioMin hm x 0 := by
    rw [le_scenarioMin_iff]; intro j; fin_cases j <;> norm_num [x]
  have hmin1 : -1 / 10 ≤ scenarioMin hm x 1 := by
    rw [le_scenarioMin_iff]; intro j; fin_cases j <;> norm_num [x]
  have hKwit_K : Kwit ∈ Kset := by
    rw [mem_admissibleWeightSet_iff]
    refine ⟨by rw [Fin.sum_univ_two]; norm_num [Kwit],
      fun i ↦ by fin_cases i <;> norm_num [Kwit], ?_⟩
    rw [survivalLossExpr_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [posWeight_apply, negWeight_apply, Kwit, Matrix.cons_val_zero, Matrix.cons_val_one]
    have ha0 : |min (scenarioMin hm x 0) 0| ≤ 1 / 4 := by
      rw [abs_of_nonpos (min_le_right _ 0)]
      linarith [le_min hmin0 (by norm_num : (-1 / 4 : ℝ) ≤ 0)]
    have ha1 : |min (scenarioMin hm x 1) 0| ≤ 1 / 10 := by
      rw [abs_of_nonpos (min_le_right _ 0)]
      linarith [le_min hmin1 (by norm_num : (-1 / 10 : ℝ) ≤ 0)]
    have hp14 : max (1 / 4 : ℝ) 0 = 1 / 4 := by norm_num
    have hn14 : min (1 / 4 : ℝ) 0 = 0 := by norm_num
    rw [hp14, hn14]; linarith
  have hKwit_scen : ∀ j : Fin 2, 1 ≤ 1 + ∑ a, Kwit a * x j a := fun j ↦ by
    fin_cases j <;> rw [Fin.sum_univ_two] <;> norm_num [Kwit, x]
  have hKwit_D : Kwit ∈ Dset := by
    rw [mem_drawdownSurrogateSet_iff]
    refine ⟨fun j ↦ lt_of_lt_of_le zero_lt_one (hKwit_scen j), ?_⟩
    have hexp_nonneg : 0 ≤ expectedLogDrawdown μ hN X Kwit := by
      rw [expectedLogDrawdown_samplePathMeasure hN x (Optimization.mem_probSimplex_iff.mp hp_mem).1]
      refine Finset.sum_nonneg fun ω _ ↦ mul_nonneg
        (Finset.prod_nonneg fun t _ ↦ (Optimization.mem_probSimplex_iff.mp hp_mem).1 (ω t)) ?_
      rw [pathLogDrawdownSum_def, Finset.le_inf'_iff]; intro q _
      refine Finset.sum_nonneg fun i hi ↦ ?_
      have hi_lt : i < 2 := (Finset.mem_Ico.mp hi).2.trans_le (Nat.lt_succ_iff.mp q.2.isLt)
      rw [samplePathReturns_of_lt x ω hi_lt]
      exact Real.log_nonneg (hKwit_scen (ω ⟨i, hi_lt⟩))
    exact (Real.log_neg (by norm_num) (by norm_num)).le.trans hexp_nonneg
  have hsolv : IsStrictlySolventOn x Kset := by
    rw [isStrictlySolventOn_iff]; intro K hK j
    have hbox := (mem_admissibleWeightSet_iff.mp hK).2.1
    have hb0 := hbox 0; have hb1 := hbox 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb0 hb1
    fin_cases j <;> rw [Fin.sum_univ_two] <;> norm_num [x] <;> linarith
  have hatt := (exists_isMaxOn_admissible_drawdown_robust_portfolio μ hm hN
    (fun _ _ ↦ measurable_of_finite _)
    (fun i hi ω ↦ ⟨ω ⟨i, hi⟩, (samplePathReturns_of_lt x ω hi).symm⟩)
    (by norm_num) (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    hsolv hδ (Optimization.probSimplex_nonempty hm) Subset.rfl).2.2.2
  exact ⟨hx, hprob, hδ, hKne, ⟨hKwit_K, hKwit_D⟩, hsolv, hatt⟩

end Papers.arxiv_2202_03858
