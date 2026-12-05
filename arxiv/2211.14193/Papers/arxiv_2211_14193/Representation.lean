module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Null recurrence and transience for a binomial catastrophe model in
   random environment", arXiv:2211.14193v1, https://arxiv.org/abs/2211.14193. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14193.Defs
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import TauCeti.MeasureTheory.Integral.Bind
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Representation Lemma, PGF Identities, and Return Integral Bridge

This module formalizes Lemma 1 (`\label{lem:rep}`, `main.tex:168-205`), the binomial thinning
identity (`main.tex:201-204`), the probability generating function iteration of Section 4.3
(`main.tex:491-514`), the time-reversal / exchangeability identity (`main.tex:215-225`),
Equation (4) (`\label{eq:I}`, `main.tex:228-234`), and the Markov chain recurrence criterion
bridge (`main.tex:207-208`) of Fontes, Machado, and Schinazi (`arXiv:2211.14193v1`).
-/

public section

namespace Papers.arxiv_2211_14193

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped ENNReal NNReal Topology unitInterval MeasureTheory

/-! ### Part 1: Elementary binomial thinning fact (`main.tex:201-204`) -/

private lemma isProbabilityMeasure_bind {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {K : α → Measure β} (hK : AEMeasurable K μ)
    [∀ a, IsProbabilityMeasure (K a)] :
    IsProbabilityMeasure (μ.bind K) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ hK]
  simp

private lemma pgf_bind {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {K : α → Measure ℕ} (hK : AEMeasurable K μ) [∀ a, IsProbabilityMeasure (K a)]
    {t : ℝ} (ht : |t| ≤ 1) :
    pgf id (μ.bind K) t = ∫ a, pgf id (K a) t ∂μ := by
  have : IsProbabilityMeasure (μ.bind K) := isProbabilityMeasure_bind μ hK
  simp only [pgf_def, id_eq]
  exact Measure.integral_bind hK (integrable_pow_of_abs_le_one aemeasurable_id ht)

/-- Elementary binomial thinning at the measure level (`main.tex:201-204`): sampling `k ~ Bin(N, p)`
and then `Bin(k, f)` yields `Bin(N, p * f)`. -/
theorem binomial_bind_binomial (N : ℕ) (p f : unitInterval) :
    (binomial N p).bind (fun k ↦ binomial k f) = binomial N (p * f) := by
  have : IsProbabilityMeasure ((binomial N p).bind (fun k ↦ binomial k f)) :=
    isProbabilityMeasure_bind (binomial N p) Measurable.of_discrete.aemeasurable
  refine measure_eq_of_pgf_eqOn fun t ht ↦ ?_
  have htabs : |t| ≤ 1 := abs_le.mpr ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  rw [pgf_bind (binomial N p) Measurable.of_discrete.aemeasurable htabs]
  simp_rw [pgf_binomial]
  have hpgf : (∫ k : ℕ, (1 - (f : ℝ) + (f : ℝ) * t) ^ k ∂binomial N p) =
      pgf id (binomial N p) (1 - (f : ℝ) + (f : ℝ) * t) := by
    simp [pgf_def]
  rw [hpgf, pgf_binomial, Set.Icc.coe_mul]
  ring

/-- The `k`-fold convolution power of `Ber(1, 0, f)` is `Bin(k, f)`. -/
theorem convolutionPower_bernoulliMeasure (f : unitInterval) (k : ℕ) :
    (bernoulliMeasure (1 : ℕ) 0 f).convolutionPower k = binomial k f := by
  induction k with
  | zero => simp [Measure.convolutionPower_zero, binomial_zero]
  | succ k ih =>
    rw [Measure.convolutionPower_succ, ih, ← binomial_one_eq_bernoulliMeasure,
      binomial_conv_binomial]

/-- Elementary binomial thinning in random-variable form (`main.tex:201-204`): if `X : Ω → ℕ`
has law `Bin(N, p)` and is independent of an i.i.d. Bernoulli sequence `ξ : ℕ → Ω → ℕ` with
parameter `f`, then `∑ i ∈ Finset.range (X ω), ξ i ω` has law `Bin(N, p * f)`. -/
theorem hasLaw_sum_range_bernoulli_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {p f : unitInterval} {X : Ω → ℕ} {ξ : ℕ → Ω → ℕ}
    (hX : HasLaw X (binomial N p) P) (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ i, HasLaw (ξ i) (bernoulliMeasure (1 : ℕ) 0 f) P)
    (hXξ : IndepFun X (fun ω i ↦ ξ i ω) P) :
    HasLaw (fun ω ↦ ∑ i ∈ Finset.range (X ω), ξ i ω) (binomial N (p * f)) P := by
  have hraw := hξ_indep.hasLaw_sum_range_bind hξ_law hX hXξ
  have hconv : (bernoulliMeasure (1 : ℕ) 0 f).convolutionPower = fun k ↦ binomial k f :=
    funext (convolutionPower_bernoulliMeasure f)
  rwa [hconv, binomial_bind_binomial] at hraw

/-! ### Part 2: Lemma 1 — Conditional representation and Markov chain law (`main.tex:168-205`) -/

/-- The `unitInterval`-valued cumulative survival product `β_{i,n} = ∏_{j=i+1}^n β_j`
(`main.tex:172`, `main.tex:492`). -/
def unitSurvivalProd {Ω : Type*} (β : ℕ → Ω → unitInterval) (i n : ℕ) (ω : Ω) : unitInterval :=
  ∏ j ∈ Finset.Ico (i + 1) (n + 1), β j ω

/-- Definitional unfolding of `unitSurvivalProd`. -/
theorem unitSurvivalProd_def {Ω : Type*} (β : ℕ → Ω → unitInterval) (i n : ℕ) (ω : Ω) :
    unitSurvivalProd β i n ω = ∏ j ∈ Finset.Ico (i + 1) (n + 1), β j ω := by rfl

/-- Coercion of `unitSurvivalProd` to `ℝ` agrees with `survivalProd`. -/
@[simp]
theorem coe_unitSurvivalProd {Ω : Type*} (β : ℕ → Ω → unitInterval) (i n : ℕ) (ω : Ω) :
    (unitSurvivalProd β i n ω : ℝ) = survivalProd (fun j ω ↦ (β j ω : ℝ)) i n ω := by
  rw [unitSurvivalProd_def, survivalProd_def]
  exact map_prod Set.Icc.coeMonoidWithZeroHom (fun j ↦ β j ω) (Finset.Ico (i + 1) (n + 1))

/-- Convention `β_{n,n} = 1` in `unitInterval` (`main.tex:174`). -/
@[simp]
theorem unitSurvivalProd_self {Ω : Type*} (β : ℕ → Ω → unitInterval) (n : ℕ) (ω : Ω) :
    unitSurvivalProd β n n ω = 1 := by
  ext
  simp

/-- Step recursion `β_{i, n+1} = β_{i, n} * β_{n+1}` in `unitInterval` for `i ≤ n`. -/
theorem unitSurvivalProd_succ_right {Ω : Type*} (β : ℕ → Ω → unitInterval) {i n : ℕ}
    (hin : i ≤ n) (ω : Ω) :
    unitSurvivalProd β i (n + 1) ω = unitSurvivalProd β i n ω * β (n + 1) ω := by
  ext
  simp [survivalProd_succ_right _ hin]

/-- The `unitInterval`-valued forward survival product `∏_{j=1}^i β_j` (`main.tex:229`). -/
def unitForwardSurvivalProd {Ω : Type*} (β : ℕ → Ω → unitInterval) (i : ℕ) (ω : Ω) :
    unitInterval :=
  ∏ j ∈ Finset.Icc 1 i, β j ω

/-- Definitional unfolding of `unitForwardSurvivalProd`. -/
theorem unitForwardSurvivalProd_def {Ω : Type*} (β : ℕ → Ω → unitInterval) (i : ℕ) (ω : Ω) :
    unitForwardSurvivalProd β i ω = ∏ j ∈ Finset.Icc 1 i, β j ω := by rfl

/-- Coercion of `unitForwardSurvivalProd` to `ℝ` agrees with `forwardSurvivalProd`. -/
@[simp]
theorem coe_unitForwardSurvivalProd {Ω : Type*} (β : ℕ → Ω → unitInterval) (i : ℕ) (ω : Ω) :
    (unitForwardSurvivalProd β i ω : ℝ) = forwardSurvivalProd (fun j ω ↦ (β j ω : ℝ)) i ω := by
  rw [unitForwardSurvivalProd_def, forwardSurvivalProd_def]
  exact map_prod Set.Icc.coeMonoidWithZeroHom (fun j ↦ β j ω) (Finset.Icc 1 i)

/-- At `i = 0`, `unitForwardSurvivalProd β 0 ω = 1`. -/
@[simp]
theorem unitForwardSurvivalProd_zero {Ω : Type*} (β : ℕ → Ω → unitInterval) (ω : Ω) :
    unitForwardSurvivalProd β 0 ω = 1 := by
  ext
  simp

/-- Step recursion for `unitForwardSurvivalProd`. -/
theorem unitForwardSurvivalProd_succ {Ω : Type*} (β : ℕ → Ω → unitInterval) (i : ℕ) (ω : Ω) :
    unitForwardSurvivalProd β (i + 1) ω = unitForwardSurvivalProd β i ω * β (i + 1) ω := by
  ext
  simp [forwardSurvivalProd_succ]

/-- Iterated convolution `ν 1 ∗ ν 2 ∗ ⋯ ∗ ν m` of a sequence of measures on `ℕ`. -/
noncomputable def finsetConv : ℕ → (ℕ → Measure ℕ) → Measure ℕ
  | 0, _ => Measure.dirac 0
  | m + 1, ν => finsetConv m ν ∗ ν (m + 1)

@[simp]
theorem finsetConv_zero (ν : ℕ → Measure ℕ) :
    finsetConv 0 ν = Measure.dirac 0 := by rfl

@[simp]
theorem finsetConv_succ (m : ℕ) (ν : ℕ → Measure ℕ) :
    finsetConv (m + 1) ν = finsetConv m ν ∗ ν (m + 1) := by rfl

instance instIsProbabilityMeasureFinsetConv (m : ℕ) (ν : ℕ → Measure ℕ)
    [∀ i, IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (finsetConv m ν) := by
  induction m with
  | zero =>
    rw [finsetConv_zero]
    infer_instance
  | succ m ih =>
    rw [finsetConv_succ]
    infer_instance

/-- Probability generating function of an iterated convolution `finsetConv m ν`. -/
theorem pgf_finsetConv (m : ℕ) (ν : ℕ → Measure ℕ) [∀ i, IsProbabilityMeasure (ν i)]
    {s : ℝ} (hs : |s| ≤ 1) :
    pgf id (finsetConv m ν) s = ∏ i ∈ Finset.Icc 1 m, pgf id (ν i) s := by
  induction m with
  | zero =>
    simp [pgf_def]
  | succ m ih =>
    rw [finsetConv_succ, Measure.pgf_conv_of_abs_le_one _ _ hs, ih]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.prod_insert (by simp), mul_comm]

/-- The conditional representation measure of Lemma 1 (`\label{lem:rep}`, `main.tex:168-174`):
given environment-influx realization `ω`, the convolution of `Bin(Z_i(ω), ∏_{j=i+1}^n β_j(ω))`
for `1 ≤ i ≤ n`. -/
noncomputable def condRepMeasure {Ω : Type*} (β : ℕ → Ω → unitInterval) (Z : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) : Measure ℕ :=
  finsetConv n (fun i ↦ binomial (Z i ω) (unitSurvivalProd β i n ω))

/-- Definitional unfolding of `condRepMeasure`. -/
theorem condRepMeasure_def {Ω : Type*} (β : ℕ → Ω → unitInterval) (Z : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) :
    condRepMeasure β Z n ω =
      finsetConv n (fun i ↦ binomial (Z i ω) (unitSurvivalProd β i n ω)) := by rfl

instance instIsProbabilityMeasureCondRepMeasure {Ω : Type*} (β : ℕ → Ω → unitInterval)
    (Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    IsProbabilityMeasure (condRepMeasure β Z n ω) := by
  rw [condRepMeasure_def]
  infer_instance

/-- The conditional representation measure at time `n` starting from initial population `x₀ : ℕ`:
`Bin(x₀, ∏_{j=1}^n β_j(ω)) ∗ condRepMeasure β Z n ω`. -/
noncomputable def condRepMeasureFrom {Ω : Type*} (x₀ : ℕ) (β : ℕ → Ω → unitInterval)
    (Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : Measure ℕ :=
  binomial x₀ (unitForwardSurvivalProd β n ω) ∗ condRepMeasure β Z n ω

/-- Definitional unfolding of `condRepMeasureFrom`. -/
theorem condRepMeasureFrom_def {Ω : Type*} (x₀ : ℕ) (β : ℕ → Ω → unitInterval)
    (Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    condRepMeasureFrom x₀ β Z n ω =
      binomial x₀ (unitForwardSurvivalProd β n ω) ∗ condRepMeasure β Z n ω := by rfl

instance instIsProbabilityMeasureCondRepMeasureFrom {Ω : Type*} (x₀ : ℕ)
    (β : ℕ → Ω → unitInterval) (Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    IsProbabilityMeasure (condRepMeasureFrom x₀ β Z n ω) := by
  rw [condRepMeasureFrom_def]
  infer_instance

/-- From initial state `0`, `condRepMeasureFrom 0` reduces to `condRepMeasure`. -/
@[simp]
theorem condRepMeasureFrom_zero_left {Ω : Type*} (β : ℕ → Ω → unitInterval)
    (Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    condRepMeasureFrom 0 β Z n ω = condRepMeasure β Z n ω := by
  refine measure_eq_of_pgf_eqOn fun s hs ↦ ?_
  have hsabs : |s| ≤ 1 := abs_le.mpr ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  rw [condRepMeasureFrom_def, Measure.pgf_conv_of_abs_le_one _ _ hsabs, pgf_binomial, pow_zero,
    one_mul]

/-- At time `0`, `condRepMeasure β Z 0 ω = Measure.dirac 0`. -/
@[simp]
theorem condRepMeasure_zero {Ω : Type*} (β : ℕ → Ω → unitInterval) (Z : ℕ → Ω → ℕ) (ω : Ω) :
    condRepMeasure β Z 0 ω = Measure.dirac 0 := by rfl

/-- At time `0`, `condRepMeasureFrom x₀ β Z 0 ω = Measure.dirac x₀`. -/
@[simp]
theorem condRepMeasureFrom_zero_right {Ω : Type*} (x₀ : ℕ) (β : ℕ → Ω → unitInterval)
    (Z : ℕ → Ω → ℕ) (ω : Ω) :
    condRepMeasureFrom x₀ β Z 0 ω = Measure.dirac x₀ := by
  refine measure_eq_of_pgf_eqOn fun s hs ↦ ?_
  have hsabs : |s| ≤ 1 := abs_le.mpr ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  rw [condRepMeasureFrom_def, condRepMeasure_zero, Measure.pgf_conv_of_abs_le_one _ _ hsabs,
    pgf_binomial]
  simp [pgf_def]

/-- Probability generating function of `condRepMeasure β Z n ω` (`main.tex:170-173`,
`main.tex:507-508`). -/
theorem pgf_condRepMeasure {Ω : Type*} (β : ℕ → Ω → unitInterval) (Z : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) {s : ℝ} (hs : |s| ≤ 1) :
    pgf id (condRepMeasure β Z n ω) s =
      ∏ i ∈ Finset.Icc 1 n,
        (1 - (1 - s) * survivalProd (fun j ω ↦ (β j ω : ℝ)) i n ω) ^ (Z i ω) := by
  rw [condRepMeasure_def, pgf_finsetConv n _ hs]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [pgf_binomial, coe_unitSurvivalProd]
  ring

/-- Probability generating function of `condRepMeasureFrom x₀ β Z n ω`. -/
theorem pgf_condRepMeasureFrom {Ω : Type*} (x₀ : ℕ) (β : ℕ → Ω → unitInterval)
    (Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) {s : ℝ} (hs : |s| ≤ 1) :
    pgf id (condRepMeasureFrom x₀ β Z n ω) s =
      (1 - (1 - s) * forwardSurvivalProd (fun j ω ↦ (β j ω : ℝ)) n ω) ^ x₀ *
        ∏ i ∈ Finset.Icc 1 n,
          (1 - (1 - s) * survivalProd (fun j ω ↦ (β j ω : ℝ)) i n ω) ^ (Z i ω) := by
  rw [condRepMeasureFrom_def, Measure.pgf_conv_of_abs_le_one _ _ hs, pgf_binomial,
    coe_unitForwardSurvivalProd, pgf_condRepMeasure β Z n ω hs]
  ring

private lemma abs_one_sub_add_mul_le_one (p : unitInterval) {s : ℝ} (hs : |s| ≤ 1) :
    |1 - (p : ℝ) + (p : ℝ) * s| ≤ 1 := by
  rcases abs_le.mp hs with ⟨hs1, hs2⟩
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  refine abs_le.mpr ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Inductive step of Lemma 1 (`main.tex:179-204`) from initial state `x₀`: evolving
`condRepMeasureFrom x₀ β Z n ω` by one step of `catastropheStepMeasure · (β_{n+1}(ω), Z_{n+1}(ω))`
yields `condRepMeasureFrom x₀ β Z (n + 1) ω`. -/
theorem condRepMeasureFrom_bind_catastropheStepMeasure {Ω : Type*} (x₀ : ℕ)
    (β : ℕ → Ω → unitInterval) (Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    (condRepMeasureFrom x₀ β Z n ω).bind
        (fun x ↦ catastropheStepMeasure x (β (n + 1) ω, Z (n + 1) ω)) =
      condRepMeasureFrom x₀ β Z (n + 1) ω := by
  have : IsProbabilityMeasure
      ((condRepMeasureFrom x₀ β Z n ω).bind
        (fun x ↦ catastropheStepMeasure x (β (n + 1) ω, Z (n + 1) ω))) :=
    isProbabilityMeasure_bind _ Measurable.of_discrete.aemeasurable
  refine measure_eq_of_pgf_eqOn fun s hs ↦ ?_
  have hsabs : |s| ≤ 1 := abs_le.mpr ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  set s' : ℝ := 1 - (β (n + 1) ω : ℝ) + (β (n + 1) ω : ℝ) * s
  have hs'abs : |s'| ≤ 1 := abs_one_sub_add_mul_le_one (β (n + 1) ω) hsabs
  rw [pgf_bind _ Measurable.of_discrete.aemeasurable hsabs]
  simp_rw [pgf_catastropheStepMeasure]
  rw [integral_const_mul]
  have hpgf : (∫ x : ℕ, s' ^ x ∂condRepMeasureFrom x₀ β Z n ω) =
      pgf id (condRepMeasureFrom x₀ β Z n ω) s' := by
    simp [pgf_def]
  rw [hpgf, pgf_condRepMeasureFrom x₀ β Z n ω hs'abs,
    pgf_condRepMeasureFrom x₀ β Z (n + 1) ω hsabs]
  have h1s' : 1 - s' = (1 - s) * (β (n + 1) ω : ℝ) := by
    dsimp [s']
    ring
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.prod_insert (by simp), survivalProd_self, forwardSurvivalProd_succ, h1s']
  have hprod :
      (∏ i ∈ Finset.Icc 1 n,
        (1 - (1 - s) * (β (n + 1) ω : ℝ) *
          survivalProd (fun j ω ↦ (β j ω : ℝ)) i n ω) ^ (Z i ω)) =
      ∏ i ∈ Finset.Icc 1 n,
        (1 - (1 - s) * survivalProd (fun j ω ↦ (β j ω : ℝ)) i (n + 1) ω) ^ (Z i ω) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
    rw [survivalProd_succ_right _ hin]
    ring
  rw [hprod]
  ring

/-- Inductive step of Lemma 1 (`main.tex:179-204`): evolving `condRepMeasure β Z n ω` by one step
of `catastropheStepMeasure · (β_{n+1}(ω), Z_{n+1}(ω))` yields `condRepMeasure β Z (n + 1) ω`. -/
theorem condRepMeasure_bind_catastropheStepMeasure {Ω : Type*}
    (β : ℕ → Ω → unitInterval) (Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    (condRepMeasure β Z n ω).bind
        (fun x ↦ catastropheStepMeasure x (β (n + 1) ω, Z (n + 1) ω)) =
      condRepMeasure β Z (n + 1) ω := by
  simpa using condRepMeasureFrom_bind_catastropheStepMeasure 0 β Z n ω

/-- Countable convolution expansion on `ℕ`. -/
theorem conv_apply_tsum (μ₁ μ₂ : Measure ℕ) [SFinite μ₂] (s : Set ℕ) :
    (μ₁ ∗ μ₂) s = ∑' x : ℕ, (∑' y : ℕ, s.indicator 1 (x + y) * μ₂ {y}) * μ₁ {x} := by
  rw [Measure.conv, Measure.map_apply (by fun_prop) MeasurableSet.of_discrete,
    Measure.prod_apply MeasurableSet.of_discrete, lintegral_countable']
  refine tsum_congr fun x ↦ ?_
  congr 1
  have hpre : (Prod.mk x ⁻¹' ((fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' s)) = (fun y ↦ x + y) ⁻¹' s := rfl
  rw [hpre, ← lintegral_indicator_one MeasurableSet.of_discrete, lintegral_countable']
  rfl

private lemma measurable_conv_nat {α : Type*} [MeasurableSpace α] {μ₁ μ₂ : α → Measure ℕ}
    [∀ a, SFinite (μ₂ a)] (h₁ : Measurable μ₁) (h₂ : Measurable μ₂) :
    Measurable (fun a ↦ μ₁ a ∗ μ₂ a) := by
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  simp_rw [conv_apply_tsum]
  refine Measurable.tsum fun x ↦ Measurable.mul ?_ ?_
  · refine Measurable.tsum fun y ↦ ?_
    exact ((Measure.measurable_coe (measurableSet_singleton y)).comp h₂).const_mul _
  · exact (Measure.measurable_coe (measurableSet_singleton x)).comp h₁

private lemma measurable_finsetConv {α : Type*} [MeasurableSpace α] (m : ℕ)
    {ν : ℕ → α → Measure ℕ}
    (hν : ∀ i ∈ Finset.Icc 1 m, Measurable (ν i)) :
    Measurable (fun a ↦ finsetConv m (fun i ↦ ν i a)) := by
  induction m with
  | zero =>
    simp only [finsetConv_zero]
    exact measurable_const
  | succ m ih =>
    simp only [finsetConv_succ]
    refine measurable_conv_nat (ih fun i hi ↦ hν i ?_) (hν (m + 1) ?_)
    · rw [Finset.mem_Icc] at hi ⊢
      omega
    · rw [Finset.mem_Icc]
      omega

private lemma measurable_unitSurvivalProd {α : Type*} [MeasurableSpace α]
    {β : ℕ → α → unitInterval} (i n : ℕ)
    (hβ : ∀ j ∈ Finset.Icc 1 n, Measurable (β j)) :
    Measurable (unitSurvivalProd β i n) := by
  have hsub : ∀ j ∈ Finset.Ico (i + 1) (n + 1), Measurable (fun a ↦ (β j a : ℝ)) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact measurable_subtype_coe.comp (hβ j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hprod : Measurable (fun a ↦ (unitSurvivalProd β i n a : ℝ)) := by
    simp_rw [coe_unitSurvivalProd, survivalProd_def]
    exact Finset.measurable_prod _ hsub
  exact hprod.subtype_mk

private lemma measurable_unitForwardSurvivalProd {α : Type*} [MeasurableSpace α]
    {β : ℕ → α → unitInterval} (n : ℕ)
    (hβ : ∀ j ∈ Finset.Icc 1 n, Measurable (β j)) :
    Measurable (unitForwardSurvivalProd β n) := by
  have hsub : ∀ j ∈ Finset.Icc 1 n, Measurable (fun a ↦ (β j a : ℝ)) :=
    fun j hj ↦ measurable_subtype_coe.comp (hβ j hj)
  have hprod : Measurable (fun a ↦ (unitForwardSurvivalProd β n a : ℝ)) := by
    simp_rw [coe_unitForwardSurvivalProd, forwardSurvivalProd_def]
    exact Finset.measurable_prod _ hsub
  exact hprod.subtype_mk

private lemma measurable_binomial_comp {α : Type*} [MeasurableSpace α]
    {f : α → ℕ} {g : α → unitInterval} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ binomial (f a) (g a)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hsum : (fun a ↦ binomial (f a) (g a) s) =
      fun a ↦ ∑' k : ℕ, s.indicator 1 k *
        ENNReal.ofReal (((f a).choose k : ℝ) * (g a : ℝ) ^ k * (1 - (g a : ℝ)) ^ (f a - k)) := by
    funext a
    rw [← lintegral_indicator_one hs, lintegral_countable']
    refine tsum_congr fun k ↦ ?_
    rw [binomial_singleton]
  rw [hsum]
  refine Measurable.tsum fun k ↦ Measurable.const_mul ?_ _
  refine ENNReal.continuous_ofReal.measurable.comp ?_
  have h1 : Measurable (fun a ↦ ((f a).choose k : ℝ)) :=
    (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n.choose k : ℝ))).comp hf
  have h2 : Measurable (fun a ↦ (g a : ℝ) ^ k) :=
    (measurable_subtype_coe.comp hg).pow_const k
  have hpow : Measurable (fun p : ℕ × ℝ ↦ p.2 ^ p.1) :=
    measurable_from_prod_countable_right fun m ↦ measurable_id.pow_const m
  have h3 : Measurable (fun a ↦ (1 - (g a : ℝ)) ^ (f a - k)) :=
    hpow.comp (((Measurable.of_discrete : Measurable (fun n : ℕ ↦ n - k)).comp hf).prodMk
      (measurable_const.sub (measurable_subtype_coe.comp hg)))
  exact (h1.mul h2).mul h3

/-- Measurability of `ω ↦ condRepMeasure β Z n ω`. -/
theorem measurable_condRepMeasure {α : Type*} [MeasurableSpace α]
    {β : ℕ → α → unitInterval} {Z : ℕ → α → ℕ} (n : ℕ)
    (hβ : ∀ j ∈ Finset.Icc 1 n, Measurable (β j))
    (hZ : ∀ j ∈ Finset.Icc 1 n, Measurable (Z j)) :
    Measurable (condRepMeasure β Z n) := by
  have hEq : condRepMeasure β Z n =
      fun a ↦ finsetConv n (fun i ↦ binomial (Z i a) (unitSurvivalProd β i n a)) :=
    funext (condRepMeasure_def β Z n)
  rw [hEq]
  exact measurable_finsetConv n
    (ν := fun i a ↦ binomial (Z i a) (unitSurvivalProd β i n a))
    fun i hi ↦ measurable_binomial_comp (hZ i hi) (measurable_unitSurvivalProd i n hβ)

/-- Measurability of `ω ↦ condRepMeasureFrom x₀ β Z n ω`. -/
theorem measurable_condRepMeasureFrom {α : Type*} [MeasurableSpace α] (x₀ : ℕ)
    {β : ℕ → α → unitInterval} {Z : ℕ → α → ℕ} (n : ℕ)
    (hβ : ∀ j ∈ Finset.Icc 1 n, Measurable (β j))
    (hZ : ∀ j ∈ Finset.Icc 1 n, Measurable (Z j)) :
    Measurable (condRepMeasureFrom x₀ β Z n) := by
  have hEq : condRepMeasureFrom x₀ β Z n =
      fun a ↦ binomial x₀ (unitForwardSurvivalProd β n a) ∗ condRepMeasure β Z n a :=
    funext (condRepMeasureFrom_def x₀ β Z n)
  rw [hEq]
  exact measurable_conv_nat
    (measurable_binomial_comp measurable_const (measurable_unitForwardSurvivalProd n hβ))
    (measurable_condRepMeasure n hβ hZ)

private noncomputable def condRepFromPrefix (x₀ n : ℕ) :
    (Finset.Icc 1 n → unitInterval × ℕ) → Measure ℕ :=
  condRepMeasureFrom x₀
    (fun j v ↦ if h : j ∈ Finset.Icc 1 n then (v ⟨j, h⟩).1 else 0)
    (fun j v ↦ if h : j ∈ Finset.Icc 1 n then (v ⟨j, h⟩).2 else 0) n

private lemma measurable_condRepFromPrefix (x₀ n : ℕ) :
    Measurable (condRepFromPrefix x₀ n) := by
  refine measurable_condRepMeasureFrom x₀ n (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · have : (fun v : Finset.Icc 1 n → unitInterval × ℕ ↦
        if h : j ∈ Finset.Icc 1 n then (v ⟨j, h⟩).1 else 0) =
        fun v ↦ (v ⟨j, hj⟩).1 := by
      funext v
      split_ifs; rfl
    rw [this]
    exact measurable_fst.comp (measurable_pi_apply (⟨j, hj⟩ : Finset.Icc 1 n))
  · have : (fun v : Finset.Icc 1 n → unitInterval × ℕ ↦
        if h : j ∈ Finset.Icc 1 n then (v ⟨j, h⟩).2 else 0) =
        fun v ↦ (v ⟨j, hj⟩).2 := by
      funext v
      split_ifs; rfl
    rw [this]
    exact measurable_snd.comp (measurable_pi_apply (⟨j, hj⟩ : Finset.Icc 1 n))

private lemma condRepMeasureFrom_eq_comp_prefix {Ω : Type*} (x₀ : ℕ)
    (β : ℕ → Ω → unitInterval) (Z : ℕ → Ω → ℕ) (n : ℕ) :
    condRepMeasureFrom x₀ β Z n =
      (condRepFromPrefix x₀ n) ∘ (fun ω (i : Finset.Icc 1 n) ↦ (β i.val ω, Z i.val ω)) := by
  funext ω
  simp only [Function.comp_apply, condRepFromPrefix, condRepMeasureFrom_def]
  congr 1
  · congr 1
    simp only [unitForwardSurvivalProd_def]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    exact (ite_eq_left_iff.mpr fun h ↦ (h hj).elim).symm
  · simp only [condRepMeasure_def]
    have hfn : ∀ k ≤ n,
        finsetConv k (fun i ↦ binomial (Z i ω) (unitSurvivalProd β i n ω)) =
          finsetConv k (fun i ↦ binomial
            (if h : i ∈ Finset.Icc 1 n then Z i ω else 0)
            (unitSurvivalProd
              (fun j (v : Finset.Icc 1 n → unitInterval × ℕ) ↦
                if h : j ∈ Finset.Icc 1 n then (v ⟨j, h⟩).1 else 0)
              i n (fun i : Finset.Icc 1 n ↦ (β i.val ω, Z i.val ω)))) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [finsetConv_succ, ih (by omega)]
        have hk1 : k + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hk⟩
        congr 1
        congr 1
        · exact (ite_eq_left_iff.mpr fun h ↦ (h hk1).elim).symm
        · simp only [unitSurvivalProd_def]
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          have hj1 : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          exact (ite_eq_left_iff.mpr fun h ↦ (h hj1).elim).symm
    exact hfn n le_rfl

/-- `AEMeasurable` for `condRepMeasureFrom x₀ β Z n`. -/
theorem aemeasurable_condRepMeasureFrom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (x₀ : ℕ) {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ} (n : ℕ)
    (hβ : ∀ j ∈ Finset.Icc 1 n, AEMeasurable (β j) P)
    (hZ : ∀ j ∈ Finset.Icc 1 n, AEMeasurable (Z j) P) :
    AEMeasurable (condRepMeasureFrom x₀ β Z n) P := by
  rw [condRepMeasureFrom_eq_comp_prefix]
  refine (measurable_condRepFromPrefix x₀ n).comp_aemeasurable ?_
  exact aemeasurable_pi_iff.mpr fun i ↦ (hβ i.val i.2).prodMk (hZ i.val i.2)

private lemma indepFun_condRepMeasureFrom_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (β i ω, Z i ω)) P)
    (h_meas : ∀ i, AEMeasurable (fun ω ↦ (β i ω, Z i ω)) P) (x₀ n : ℕ) :
    IndepFun (condRepMeasureFrom x₀ β Z n) (fun ω ↦ (β (n + 1) ω, Z (n + 1) ω)) P := by
  have hdisj : Disjoint (Finset.Icc 1 n) ({n + 1} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_Icc]
    omega
  have hUV := h_indep.indepFun_finset₀ (Finset.Icc 1 n) ({n + 1} : Finset ℕ) hdisj h_meas
  rw [condRepMeasureFrom_eq_comp_prefix]
  exact hUV.comp (measurable_condRepFromPrefix x₀ n)
    (measurable_pi_apply (⟨n + 1, Finset.mem_singleton_self (n + 1)⟩ : ({n + 1} : Finset ℕ)))

/-- **Lemma 1** (`\label{lem:rep}`, `main.tex:168-205`): for an i.i.d. sequence `(β_i, Z_i)` with
joint law `ν : Measure (unitInterval × ℕ)`, the `n`-step transition distribution
`((catastropheKernel ν) ^ n) x₀` equals the mixture `P.bind (condRepMeasureFrom x₀ β Z n)`. -/
theorem catastropheKernel_pow_eq_bind {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (unitInterval × ℕ)} {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (β i ω, Z i ω)) P)
    (h_law : ∀ i, HasLaw (fun ω ↦ (β i ω, Z i ω)) ν P) (x₀ n : ℕ) :
    ((catastropheKernel ν) ^ n) x₀ = P.bind (condRepMeasureFrom x₀ β Z n) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (h_law 0).isProbabilityMeasure_iff.mp ‹_›
  have hβ : ∀ j, AEMeasurable (β j) P :=
    fun j ↦ measurable_fst.comp_aemeasurable (h_law j).aemeasurable
  have hZ : ∀ j, AEMeasurable (Z j) P :=
    fun j ↦ measurable_snd.comp_aemeasurable (h_law j).aemeasurable
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    have h0 : condRepMeasureFrom x₀ β Z 0 = fun _ ↦ Measure.dirac x₀ :=
      funext (condRepMeasureFrom_zero_right x₀ β Z)
    rw [h0, Measure.bind_const, measure_univ, one_smul]
  | succ n ih =>
    have hpow : (catastropheKernel ν) ^ (n + 1) =
        (catastropheKernel ν) ∘ₖ ((catastropheKernel ν) ^ n) := by
      rw [Nat.add_comm n 1, Kernel.pow_add, pow_one]
    rw [hpow, Kernel.comp_apply, ih]
    have hMn : AEMeasurable (condRepMeasureFrom x₀ β Z n) P :=
      aemeasurable_condRepMeasureFrom x₀ n (fun j _ ↦ hβ j) (fun j _ ↦ hZ j)
    have hMn1 : AEMeasurable (condRepMeasureFrom x₀ β Z (n + 1)) P :=
      aemeasurable_condRepMeasureFrom x₀ (n + 1) (fun j _ ↦ hβ j) (fun j _ ↦ hZ j)
    have hind : IndepFun (condRepMeasureFrom x₀ β Z n) (fun ω ↦ (β (n + 1) ω, Z (n + 1) ω)) P :=
      indepFun_condRepMeasureFrom_succ h_indep (fun i ↦ (h_law i).aemeasurable) x₀ n
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_countable',
      Measure.bind_apply hs hMn1]
    simp_rw [← condRepMeasureFrom_bind_catastropheStepMeasure x₀ β Z n,
      Measure.bind_apply hs Measurable.of_discrete.aemeasurable, lintegral_countable']
    rw [lintegral_tsum]
    · refine tsum_congr fun x ↦ ?_
      have hstep_meas : Measurable (fun q : unitInterval × ℕ ↦ catastropheStepMeasure x q s) :=
        (Measure.measurable_coe hs).comp (measurable_catastropheStepMeasure x)
      rw [Measure.bind_apply (measurableSet_singleton x) hMn, catastropheKernel_apply,
        ← (h_law (n + 1)).map_eq,
        lintegral_map' hstep_meas.aemeasurable (h_law (n + 1)).aemeasurable]
      have hind_x : IndepFun
          (fun ω ↦ catastropheStepMeasure x (β (n + 1) ω, Z (n + 1) ω) s)
          (fun ω ↦ condRepMeasureFrom x₀ β Z n ω {x}) P :=
        (hind.comp (Measure.measurable_coe (measurableSet_singleton x)) hstep_meas).symm
      exact (lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
        (hstep_meas.comp_aemeasurable (h_law (n + 1)).aemeasurable)
        ((Measure.measurable_coe (measurableSet_singleton x)).comp_aemeasurable hMn)
        hind_x).symm
    · intro x
      have hstep_meas : Measurable (fun q : unitInterval × ℕ ↦ catastropheStepMeasure x q s) :=
        (Measure.measurable_coe hs).comp (measurable_catastropheStepMeasure x)
      exact (hstep_meas.comp_aemeasurable (h_law (n + 1)).aemeasurable).mul
        ((Measure.measurable_coe (measurableSet_singleton x)).comp_aemeasurable hMn)

/-- **Lemma 1** from initial state `0` (`main.tex:168-174`): `((catastropheKernel ν) ^ n) 0` equals
the expectation of the conditional representation convolution `condRepMeasure β Z n`. -/
theorem catastropheKernel_pow_zero_eq_bind {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (unitInterval × ℕ)} {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (β i ω, Z i ω)) P)
    (h_law : ∀ i, HasLaw (fun ω ↦ (β i ω, Z i ω)) ν P) (n : ℕ) :
    ((catastropheKernel ν) ^ n) 0 = P.bind (condRepMeasure β Z n) := by
  rw [catastropheKernel_pow_eq_bind h_indep h_law 0 n]
  congr 1
  exact funext (condRepMeasureFrom_zero_left β Z n)

/-! ### Sample-path distributional connection for `populationX` (`main.tex:158-204`) -/

/-- At step `1`, `condRepMeasure β Z 1 ω = Measure.dirac (Z 1 ω)` (`main.tex:179`). -/
theorem condRepMeasure_one {Ω : Type*} (β : ℕ → Ω → unitInterval) (Z : ℕ → Ω → ℕ) (ω : Ω) :
    condRepMeasure β Z 1 ω = Measure.dirac (Z 1 ω) := by
  rw [condRepMeasure_def]
  refine measure_eq_of_pgf_eqOn fun s hs ↦ ?_
  have hsabs : |s| ≤ 1 := abs_le.mpr ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  rw [pgf_finsetConv 1 _ hsabs, Finset.Icc_self, Finset.prod_singleton,
    unitSurvivalProd_self, pgf_binomial]
  simp [pgf_def]

/-- Mixing the one-step conditional transition distribution
`catastropheStepMeasure x (β ω, Z ω)` over `(β, Z) ~ ν` yields `catastropheKernel ν x`
(`main.tex:69-70`, `158-163`). -/
theorem bind_catastropheStepMeasure_eq_catastropheKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure (unitInterval × ℕ)}
    {β : Ω → unitInterval} {Z : Ω → ℕ}
    (h_law : HasLaw (fun ω ↦ (β ω, Z ω)) ν P) (x : ℕ) :
    P.bind (fun ω ↦ catastropheStepMeasure x (β ω, Z ω)) = catastropheKernel ν x := by
  rw [catastropheKernel_def, ← h_law.map_eq,
    Measure.bind_map h_law.aemeasurable (measurable_catastropheStepMeasure x).aemeasurable]

private lemma measurable_stepEval :
    Measurable (fun p : ℕ × ((ℕ → ℕ) × ℕ) ↦
      (∑ i ∈ Finset.range p.1, p.2.1 i) + p.2.2) := by
  refine measurable_from_prod_countable_right fun x ↦ ?_
  exact (Finset.measurable_sum (Finset.range x) fun i _ ↦
    (measurable_pi_apply i).comp measurable_fst).add measurable_snd

/-- One-step sample-path transition law (`main.tex:158-163`): if `X : Ω → ℕ` has law `μ` and is
independent of `(ξ_step, Z_step)`, and for every `x : ℕ`,
`(∑_{i < x} ξ_step i(ω)) + Z_step(ω)` has law `catastropheKernel ν x`, then
`(∑_{i < X(ω)} ξ_step i(ω)) + Z_step(ω)` has law `μ.bind (catastropheKernel ν)`. -/
theorem hasLaw_sum_range_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure (unitInterval × ℕ)} {μ : Measure ℕ}
    {X : Ω → ℕ} {ξ_step : ℕ → Ω → ℕ} {Z_step : Ω → ℕ}
    (hX : HasLaw X μ P) (hξ_meas : ∀ i, AEMeasurable (ξ_step i) P)
    (hZ_meas : AEMeasurable Z_step P)
    (hind : IndepFun X (fun ω ↦ (fun i ↦ ξ_step i ω, Z_step ω)) P)
    (hstep : ∀ x : ℕ, HasLaw (fun ω ↦ (∑ i ∈ Finset.range x, ξ_step i ω) + Z_step ω)
      (catastropheKernel ν x) P) :
    HasLaw (fun ω ↦ (∑ i ∈ Finset.range (X ω), ξ_step i ω) + Z_step ω)
      (μ.bind (catastropheKernel ν)) P := by
  let Y : Ω → (ℕ → ℕ) × ℕ := fun ω ↦ (fun i ↦ ξ_step i ω, Z_step ω)
  have hY : AEMeasurable Y P := (aemeasurable_pi_iff.mpr hξ_meas).prodMk hZ_meas
  let Φ : ℕ × ((ℕ → ℕ) × ℕ) → ℕ := fun p ↦ (∑ i ∈ Finset.range p.1, p.2.1 i) + p.2.2
  have hΦ : Measurable Φ := measurable_stepEval
  have hcomp : (fun ω ↦ (∑ i ∈ Finset.range (X ω), ξ_step i ω) + Z_step ω) =
      Φ ∘ (fun ω ↦ (X ω, Y ω)) := rfl
  refine ⟨hΦ.comp_aemeasurable (hX.aemeasurable.prodMk hY), ?_⟩
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (hX.aemeasurable.prodMk hY),
    hind.map_prod_eq_prod_map_map hX.aemeasurable hY, hX.map_eq]
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  ext s hs
  rw [Measure.map_apply hΦ hs, Measure.prod_apply (hΦ hs),
    Measure.bind_apply hs (Kernel.aemeasurable _)]
  refine lintegral_congr fun x ↦ ?_
  have hslice : Prod.mk x ⁻¹' (Φ ⁻¹' s) =
      ((fun u : (ℕ → ℕ) × ℕ ↦ (∑ i ∈ Finset.range x, u.1 i) + u.2) ⁻¹' s) := rfl
  have hux : Measurable (fun u : (ℕ → ℕ) × ℕ ↦ (∑ i ∈ Finset.range x, u.1 i) + u.2) :=
    (Finset.measurable_sum (Finset.range x) fun i _ ↦
      (measurable_pi_apply i).comp measurable_fst).add measurable_snd
  rw [hslice, ← Measure.map_apply hux hs,
    AEMeasurable.map_map_of_aemeasurable hux.aemeasurable hY]
  have hsum_law : P.map ((fun u : (ℕ → ℕ) × ℕ ↦ (∑ i ∈ Finset.range x, u.1 i) + u.2) ∘ Y) =
      catastropheKernel ν x := (hstep x).map_eq
  rw [hsum_law]

/-- Sample-path Markov law for `populationX Z ξ n` (`main.tex:68-70`, `158-204`): for `n ≥ 1`,
`populationX Z ξ n` has law `((catastropheKernel ν) ^ n) 0`. -/
theorem hasLaw_populationX_catastropheKernel_pow_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure (unitInterval × ℕ)}
    {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ} {ξ : ℕ → ℕ → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (β i ω, Z i ω)) P)
    (h_law : ∀ i, HasLaw (fun ω ↦ (β i ω, Z i ω)) ν P)
    (hξ_meas : ∀ i k, AEMeasurable (ξ i k) P)
    (hind_step : ∀ m ≥ 1,
      IndepFun (populationX Z ξ m) (fun ω ↦ (fun i ↦ ξ i (m + 1) ω, Z (m + 1) ω)) P)
    (hstep_law : ∀ m ≥ 1, ∀ x : ℕ,
      HasLaw (fun ω ↦ (∑ i ∈ Finset.range x, ξ i (m + 1) ω) + Z (m + 1) ω)
        (P.bind (fun ω ↦ catastropheStepMeasure x (β (m + 1) ω, Z (m + 1) ω))) P)
    {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (populationX Z ξ n) (((catastropheKernel ν) ^ n) 0) P := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    rw [Nat.zero_add, funext (populationX_one Z ξ),
      catastropheKernel_pow_zero_eq_bind h_indep h_law 1,
      funext (condRepMeasure_one β Z)]
    have hZ1 : AEMeasurable (Z 1) P :=
      measurable_snd.comp_aemeasurable (h_law 1).aemeasurable
    refine ⟨hZ1, ?_⟩
    exact ((Measure.bind_map hZ1 Measure.measurable_dirac.aemeasurable).symm.trans
      Measure.bind_dirac).symm
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    have hprev := ih hk1
    have hrec : populationX Z ξ (k + 1 + 1) =
        fun ω ↦ (∑ i ∈ Finset.range (populationX Z ξ (k + 1) ω), ξ i (k + 1 + 1) ω) +
          Z (k + 1 + 1) ω := by
      funext ω
      rw [populationX_succ, survivorsB_succ]
    have hpow : (catastropheKernel ν) ^ (k + 1 + 1) =
        (catastropheKernel ν) ∘ₖ ((catastropheKernel ν) ^ (k + 1)) := by
      rw [Nat.add_comm (k + 1) 1, Kernel.pow_add, pow_one]
    rw [hrec, hpow, Kernel.comp_apply]
    refine hasLaw_sum_range_add_of_indepFun hprev (fun i ↦ hξ_meas i (k + 1 + 1))
      (measurable_snd.comp_aemeasurable (h_law (k + 1 + 1)).aemeasurable)
      (hind_step (k + 1) hk1) fun x ↦ ?_
    have hstep := hstep_law (k + 1) hk1 x
    rwa [bind_catastropheStepMeasure_eq_catastropheKernel (h_law (k + 1 + 1)) x] at hstep

/-- **Lemma 1 (Sample-Path Representation)** (`\label{lem:rep}`, `main.tex:168-204`): for `n ≥ 1`,
the sample-path population `populationX Z ξ n` has law `P.bind (condRepMeasure β Z n)`. -/
theorem hasLaw_populationX_bind_condRepMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure (unitInterval × ℕ)}
    {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ} {ξ : ℕ → ℕ → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (β i ω, Z i ω)) P)
    (h_law : ∀ i, HasLaw (fun ω ↦ (β i ω, Z i ω)) ν P)
    (hξ_meas : ∀ i k, AEMeasurable (ξ i k) P)
    (hind_step : ∀ m ≥ 1,
      IndepFun (populationX Z ξ m) (fun ω ↦ (fun i ↦ ξ i (m + 1) ω, Z (m + 1) ω)) P)
    (hstep_law : ∀ m ≥ 1, ∀ x : ℕ,
      HasLaw (fun ω ↦ (∑ i ∈ Finset.range x, ξ i (m + 1) ω) + Z (m + 1) ω)
        (P.bind (fun ω ↦ catastropheStepMeasure x (β (m + 1) ω, Z (m + 1) ω))) P)
    {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (populationX Z ξ n) (P.bind (condRepMeasure β Z n)) P := by
  rw [← catastropheKernel_pow_zero_eq_bind h_indep h_law n]
  exact hasLaw_populationX_catastropheKernel_pow_zero h_indep h_law hξ_meas hind_step hstep_law hn

/-- Probability generating function of `((catastropheKernel ν) ^ n) x₀` (`main.tex:170-173`,
`main.tex:507-508`). -/
theorem pgf_catastropheKernel_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (unitInterval × ℕ)} {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (β i ω, Z i ω)) P)
    (h_law : ∀ i, HasLaw (fun ω ↦ (β i ω, Z i ω)) ν P)
    (x₀ n : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    pgf id (((catastropheKernel ν) ^ n) x₀) s =
      ∫ ω, (1 - (1 - s) * forwardSurvivalProd (fun j ω ↦ (β j ω : ℝ)) n ω) ^ x₀ *
        ∏ i ∈ Finset.Icc 1 n,
          (1 - (1 - s) * survivalProd (fun j ω ↦ (β j ω : ℝ)) i n ω) ^ (Z i ω) ∂P := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hβ : ∀ j, AEMeasurable (β j) P :=
    fun j ↦ measurable_fst.comp_aemeasurable (h_law j).aemeasurable
  have hZ : ∀ j, AEMeasurable (Z j) P :=
    fun j ↦ measurable_snd.comp_aemeasurable (h_law j).aemeasurable
  have hMn : AEMeasurable (condRepMeasureFrom x₀ β Z n) P :=
    aemeasurable_condRepMeasureFrom x₀ n (fun j _ ↦ hβ j) (fun j _ ↦ hZ j)
  rw [catastropheKernel_pow_eq_bind h_indep h_law x₀ n, pgf_bind P hMn hs]
  simp_rw [pgf_condRepMeasureFrom x₀ β Z n _ hs]

/-- Probability generating function of `((catastropheKernel ν) ^ n) 0` (`main.tex:507-511`). -/
theorem pgf_catastropheKernel_pow_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (unitInterval × ℕ)} {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (β i ω, Z i ω)) P)
    (h_law : ∀ i, HasLaw (fun ω ↦ (β i ω, Z i ω)) ν P)
    (n : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    pgf id (((catastropheKernel ν) ^ n) 0) s =
      ∫ ω, ∏ i ∈ Finset.Icc 1 n,
        (1 - (1 - s) * survivalProd (fun j ω ↦ (β j ω : ℝ)) i n ω) ^ (Z i ω) ∂P := by
  simpa using pgf_catastropheKernel_pow h_indep h_law 0 n hs

/-! ### Part 3: PGF iteration formula (`main.tex:491-514`) -/

/-- Left step recursion `β_{i, n} = β_{i+1} * β_{i+1, n}` for `i < n` (`main.tex:492`). -/
theorem survivalProd_succ_left {Ω : Type*} (β : ℕ → Ω → ℝ) {i n : ℕ} (hin : i < n) (ω : Ω) :
    survivalProd β i n ω = β (i + 1) ω * survivalProd β (i + 1) n ω := by
  rw [survivalProd_def, survivalProd_def]
  have hIco : Finset.Ico (i + 1) (n + 1) = insert (i + 1) (Finset.Ico (i + 1 + 1) (n + 1)) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [hIco, Finset.prod_insert (by simp)]

/-- The iterated PGF parameter `s_i = 1 - (1 - s) * β_{i,n}` of Section 4.3 (`main.tex:495`). -/
def pgfIterParam {Ω : Type*} (β : ℕ → Ω → ℝ) (s : ℝ) (i n : ℕ) (ω : Ω) : ℝ :=
  1 - (1 - s) * survivalProd β i n ω

/-- Definitional unfolding of `pgfIterParam`. -/
theorem pgfIterParam_def {Ω : Type*} (β : ℕ → Ω → ℝ) (s : ℝ) (i n : ℕ) (ω : Ω) :
    pgfIterParam β s i n ω = 1 - (1 - s) * survivalProd β i n ω := by rfl

/-- Boundary condition `s_n = s` (`main.tex:496`). -/
@[simp]
theorem pgfIterParam_self {Ω : Type*} (β : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω) :
    pgfIterParam β s n n ω = s := by
  simp [pgfIterParam_def]

/-- Downward step relation `1 - β_{i+1} + β_{i+1} * s_{i+1} = s_i` for `i < n`
(`main.tex:500-506`). -/
theorem pgfIterParam_step {Ω : Type*} (β : ℕ → Ω → ℝ) (s : ℝ) {i n : ℕ} (hin : i < n) (ω : Ω) :
    1 - β (i + 1) ω + β (i + 1) ω * pgfIterParam β s (i + 1) n ω = pgfIterParam β s i n ω := by
  rw [pgfIterParam_def, pgfIterParam_def, survivalProd_succ_left β hin ω]
  ring

/-- Top step relation `1 - β_n + β_n * s_n = s_{n-1}` for `1 ≤ n` (`main.tex:500-501`). -/
theorem pgfIterParam_top_step {Ω : Type*} (β : ℕ → Ω → ℝ) (s : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    1 - β n ω + β n ω * pgfIterParam β s n n ω = pgfIterParam β s (n - 1) n ω := by
  have h := pgfIterParam_step β s (i := n - 1) (n := n) (by omega) ω
  rwa [Nat.sub_add_cancel hn] at h

/-- Iterated conditional expectation formula (`main.tex:506-508`):
`E(s_n^{X_n} | ℱ_n) = ∏_{i=1}^n s_i^{Z_i}`. -/
theorem pgf_condRepMeasure_eq_prod_pgfIterParam {Ω : Type*}
    (β : ℕ → Ω → unitInterval) (Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) {s : ℝ} (hs : |s| ≤ 1) :
    pgf id (condRepMeasure β Z n ω) s =
      ∏ i ∈ Finset.Icc 1 n,
        (pgfIterParam (fun j ω ↦ (β j ω : ℝ)) s i n ω) ^ (Z i ω) := by
  rw [pgf_condRepMeasure β Z n ω hs]
  rfl

/-- Exponential-logarithm rewrite of `∏_{i=1}^n s_i^{Z_i}` for `s ∈ (0, 1]` (`main.tex:507-511`). -/
theorem prod_pgfIterParam_eq_exp_sum {Ω : Type*}
    (β : ℕ → Ω → unitInterval) (Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (∏ i ∈ Finset.Icc 1 n,
      (pgfIterParam (fun j ω ↦ (β j ω : ℝ)) s i n ω) ^ (Z i ω)) =
    Real.exp (∑ i ∈ Finset.Icc 1 n,
      (Z i ω : ℝ) *
        Real.log (1 - survivalProd (fun j ω ↦ (β j ω : ℝ)) i n ω * (1 - s))) := by
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [pgfIterParam_def, ← coe_unitSurvivalProd]
  have hp1 : (unitSurvivalProd β i n ω : ℝ) ≤ 1 := (unitSurvivalProd β i n ω).2.2
  have hpos : 0 < 1 - (unitSurvivalProd β i n ω : ℝ) * (1 - s) := by nlinarith
  have hcomm : 1 - (1 - s) * (unitSurvivalProd β i n ω : ℝ) =
      1 - (unitSurvivalProd β i n ω : ℝ) * (1 - s) := by ring
  rw [hcomm, Real.exp_nat_mul, Real.exp_log hpos]

/-- First expectation formula of Section 4.3 (`main.tex:511`): for `0 < s ≤ 1`,
`E[s^{X_n}] = E[exp(∑_{i=1}^n Z_i ln(1 - β_{i,n}(1 - s)))]`. -/
theorem pgf_catastropheKernel_pow_zero_eq_integral_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure (unitInterval × ℕ)}
    {β : ℕ → Ω → unitInterval} {Z : ℕ → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (β i ω, Z i ω)) P)
    (h_law : ∀ i, HasLaw (fun ω ↦ (β i ω, Z i ω)) ν P)
    (n : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    pgf id (((catastropheKernel ν) ^ n) 0) s =
      ∫ ω, Real.exp (∑ i ∈ Finset.Icc 1 n,
        (Z i ω : ℝ) *
          Real.log (1 - survivalProd (fun j ω ↦ (β j ω : ℝ)) i n ω * (1 - s))) ∂P := by
  have hsabs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, hs1⟩
  rw [pgf_catastropheKernel_pow_zero h_indep h_law n hsabs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact prod_pgfIterParam_eq_exp_sum β Z n ω hs0 hs1

end Papers.arxiv_2211_14193
