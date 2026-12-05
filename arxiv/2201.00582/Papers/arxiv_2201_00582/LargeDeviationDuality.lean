module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Carugno, Pierpaolo Vivo, Francesco
   Coghi, "Graph-combinatorial approach for large deviations of Markov chains", arXiv:2201.00582
   (v1), https://arxiv.org/abs/2201.00582, DOI: https://doi.org/10.1088/1751-8121/ac79e6.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00582.SaddlePointSpectral
public import Papers.arxiv_2201_00582.CombinatorialMGF
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import PaperLib.Probability.MarkovChain.KernelConvergence
public import TauCeti.Probability.LargeDeviations.Contraction

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Large Deviation Principle Bridge, Rate Functional Properties, Asymptotics, and Duality

This module bridges the finite-time combinatorial and spectral analysis of `arXiv:2201.00582v1`
to canonical Markov-chain path laws, discrete Kullback–Leibler divergence, contraction principles,
and asymptotic large-deviation duality under standard Lean axioms:

1. **Canonical Markov chain prefix law bridge**: `stochasticMatrixToKernel`, `initMeasureOfProb`,
   `markovChainPrefixLaw_singleton_toReal_eq_pathProb`, and
   `markovChainPrefixLaw_pairEmpirical_toReal`.
2. **Pair empirical rate functional & contraction**: balanced pair probability measures
   `IsBalancedPairProb`, identification with `InformationTheory.discreteKLDiv`, nonnegativity
   `rateFunctional_nonneg`, characterization of zeros `rateFunctional_eq_zero_iff` at stationary
   pair measures, contraction rate `contractedPairRate`, and physical observables
   `empiricalCurrent` and `occupationMeasure`.
3. **Exponential tilting boundary negligibility**: Radon–Nikodym ratio bounds
   `radon_nikodym_pairEmpirical_ratio_bounds` and vanishing of the initial-state boundary term
   as `n → ∞`.
4. **Long-time asymptotics & Legendre–Fenchel duality**: Stirling graph-entropy limit
   `tendsto_inv_mul_log_comb_factor_eq_actionGraphEntropy`, spectral SCGF limit
   `tendsto_inv_mul_log_trajMGF_eq_log_perronRoot`, Euler–Lagrange partial derivative
   `actionFunctional_hasDerivAt_entry`, saddle-point criticality `isSaddlePoint_iff_deriv_zero`,
   existence `exists_isSaddlePoint_of_pos`, variational upper bound
   `tilted_action_le_log_perronRoot`, and Legendre–Fenchel duality
   `legendreFenchel_sup_eq_rateFunctional`.

## Source correspondence

* `arXiv:2201.00582v1` (`Main_Combinatorial.tex`): Sections 1, 2, and 3.3, `eq:SCGFdef`–
  `eq:nuT`, `eq:SCGF`, `eq:FinAct`–`eq:LegFenSCGF`, and lines 338–423.
-/

namespace Papers.arxiv_2201_00582

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

public section

/-! ### 1. Canonical Markov Chain Prefix Law Bridge -/

section PrefixLawBridge

/-- Wrap a real row-stochastic matrix `P` into a canonical Markov kernel on a finite measurable
state space `V`. -/
noncomputable def stochasticMatrixToKernel {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (P : Matrix V V ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P) :
    ProbabilityTheory.Kernel V V :=
  Matrix.rowStochastic.toKernel
    ⟨Matrix.of fun i j ↦ Real.toNNReal (P i j),
      (Matrix.mem_rowStochastic_iff_sum).mpr
        ⟨fun _ _ ↦ zero_le, fun i ↦ by
          apply NNReal.coe_injective
          simp only [NNReal.coe_sum, Matrix.of_apply, NNReal.coe_one]
          simp_rw [Real.coe_toNNReal _ (hP.nonneg i _)]
          exact hP.row_sum i⟩⟩

theorem stochasticMatrixToKernel_def {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (P : Matrix V V ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P) :
    stochasticMatrixToKernel P hP =
      Matrix.rowStochastic.toKernel
        ⟨Matrix.of fun i j ↦ Real.toNNReal (P i j),
          (Matrix.mem_rowStochastic_iff_sum).mpr
            ⟨fun _ _ ↦ zero_le, fun i ↦ by
              apply NNReal.coe_injective
              simp only [NNReal.coe_sum, Matrix.of_apply, NNReal.coe_one]
              simp_rw [Real.coe_toNNReal _ (hP.nonneg i _)]
              exact hP.row_sum i⟩⟩ := by
  rfl

instance instIsMarkovKernelStochasticMatrixToKernel {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (P : Matrix V V ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P) :
    ProbabilityTheory.IsMarkovKernel (stochasticMatrixToKernel P hP) := by
  rw [stochasticMatrixToKernel_def]
  infer_instance

@[simp]
theorem stochasticMatrixToKernel_apply_singleton {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (P : Matrix V V ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P) (a b : V) :
    stochasticMatrixToKernel P hP a {b} = ENNReal.ofReal (P a b) := by
  rw [stochasticMatrixToKernel_def, Matrix.rowStochastic.toKernel_apply_singleton]
  simp [ENNReal.ofReal]

/-- Initial measure on a finite state space `V` induced by a nonnegative weight vector `p₀`. -/
noncomputable def initMeasureOfProb {V : Type*} [Fintype V] [MeasurableSpace V]
    (p₀ : V → ℝ) : Measure V :=
  ∑ i : V, ENNReal.ofReal (p₀ i) • Measure.dirac i

theorem initMeasureOfProb_def {V : Type*} [Fintype V] [MeasurableSpace V] (p₀ : V → ℝ) :
    initMeasureOfProb p₀ = ∑ i : V, ENNReal.ofReal (p₀ i) • Measure.dirac i := by
  rfl

private lemma measure_finset_sum_apply {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (μ : β → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

@[simp]
theorem initMeasureOfProb_apply_singleton {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (p₀ : V → ℝ) (v : V) :
    initMeasureOfProb p₀ {v} = ENNReal.ofReal (p₀ v) := by
  classical
  rw [initMeasureOfProb_def, measure_finset_sum_apply]
  simp [Pi.single_apply]

theorem isProbabilityMeasure_initMeasureOfProb {V : Type*} [Fintype V]
    [MeasurableSpace V] (p₀ : V → ℝ)
    (hp₀ : ∀ i : V, 0 ≤ p₀ i) (hp₀_sum : ∑ i : V, p₀ i = 1) :
    IsProbabilityMeasure (initMeasureOfProb p₀) := by
  classical
  refine ⟨?_⟩
  rw [initMeasureOfProb_def, measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp₀ i), hp₀_sum, ENNReal.ofReal_one]

private lemma ennreal_ofReal_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, ENNReal.ofReal (f i)) = ENNReal.ofReal (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ENNReal.ofReal_mul (hf a (Finset.mem_insert_self a s))]

private lemma toReal_sum_of_ne_top {α : Type*} (s : Finset α)
    (f : α → ℝ≥0∞) (hf : ∀ x ∈ s, f x ≠ ⊤) :
    (∑ x ∈ s, f x).toReal = ∑ x ∈ s, (f x).toReal := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ENNReal.toReal_add (hf a (Finset.mem_insert_self a s))
        (ne_of_lt (ENNReal.sum_lt_top.mpr fun x hx ↦
          lt_top_iff_ne_top.mpr (hf x (Finset.mem_insert_of_mem hx)))),
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]

/-- Exact bridge between the canonical Markov chain prefix law singleton mass and `pathProb`. -/
theorem markovChainPrefixLaw_singleton_toReal_eq_pathProb
    {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (p₀ : V → ℝ) (P : Matrix V V ℝ) (hp₀ : ∀ i : V, 0 ≤ p₀ i)
    (hP : ProbabilityTheory.IsStochasticMatrix P) (n : ℕ) (X : Fin (n + 1) → V) :
    (ProbabilityTheory.markovChainPrefixLaw (initMeasureOfProb p₀)
      (stochasticMatrixToKernel P hP) n {X}).toReal = pathProb p₀ P X := by
  rw [ProbabilityTheory.markovChainPrefixLaw_apply_singleton, initMeasureOfProb_apply_singleton]
  simp_rw [stochasticMatrixToKernel_apply_singleton]
  rw [ennreal_ofReal_prod_nonneg _ _ (fun ℓ _ ↦ hP.nonneg _ _),
    ← ENNReal.ofReal_mul (hp₀ (X 0)), ← pathProb_def]
  exact ENNReal.toReal_ofReal (mul_nonneg (hp₀ (X 0))
    (Finset.prod_nonneg fun ℓ _ ↦ hP.nonneg _ _))

/-- Exact bridge between the canonical Markov chain prefix law on a pair-empirical cylinder set
`{X | pairEmpirical X = ν}` and the sum of `pathProb p₀ P X`. -/
theorem markovChainPrefixLaw_pairEmpirical_toReal
    {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (p₀ : V → ℝ) (P : Matrix V V ℝ) (hp₀ : ∀ i : V, 0 ≤ p₀ i)
    (hP : ProbabilityTheory.IsStochasticMatrix P) (n : ℕ) (ν : Matrix V V ℝ) :
    (ProbabilityTheory.markovChainPrefixLaw (initMeasureOfProb p₀)
      (stochasticMatrixToKernel P hP) n
      {X : Fin (n + 1) → V | pairEmpirical X = ν}).toReal =
      ∑ X ∈ Finset.univ.filter (fun X : Fin (n + 1) → V ↦ pairEmpirical X = ν),
        pathProb p₀ P X := by
  let S : Finset (Fin (n + 1) → V) :=
    Finset.univ.filter (fun X : Fin (n + 1) → V ↦ pairEmpirical X = ν)
  have hset : {X : Fin (n + 1) → V | pairEmpirical X = ν} = (S : Set (Fin (n + 1) → V)) := by
    ext X; simp [S]
  rw [hset, ← MeasureTheory.sum_measure_singleton]
  have hne : ∀ X ∈ S, ProbabilityTheory.markovChainPrefixLaw (initMeasureOfProb p₀)
      (stochasticMatrixToKernel P hP) n {X} ≠ ⊤ := by
    intro X _
    rw [ProbabilityTheory.markovChainPrefixLaw_apply_singleton, initMeasureOfProb_apply_singleton]
    simp_rw [stochasticMatrixToKernel_apply_singleton]
    rw [ennreal_ofReal_prod_nonneg _ _ (fun ℓ _ ↦ hP.nonneg _ _),
      ← ENNReal.ofReal_mul (hp₀ (X 0))]
    exact ENNReal.ofReal_ne_top
  rw [toReal_sum_of_ne_top _ _ hne]
  exact Finset.sum_congr rfl fun X _ ↦
    markovChainPrefixLaw_singleton_toReal_eq_pathProb p₀ P hp₀ hP n X

end PrefixLawBridge

/-! ### 2. Rate Functional, KL Divergence, Contraction, and Physical Observables -/

section RateFunctionalAndContraction

variable {V : Type*}

/-- Balanced pair probability distribution: entrywise nonnegative, summing to `1`, and satisfying
Kirchhoff global balance `∑_j ν_{ij} = ∑_j ν_{ji}`. -/
def IsBalancedPairProb [Fintype V] (ν : Matrix V V ℝ) : Prop :=
  (∀ i j : V, 0 ≤ ν i j) ∧ (∑ i : V, ∑ j : V, ν i j = 1) ∧
  (∀ i : V, ∑ j : V, ν i j = ∑ j : V, ν j i)

theorem isBalancedPairProb_def [Fintype V] (ν : Matrix V V ℝ) :
    IsBalancedPairProb ν =
      ((∀ i j : V, 0 ≤ ν i j) ∧ (∑ i : V, ∑ j : V, ν i j = 1) ∧
       (∀ i : V, ∑ j : V, ν i j = ∑ j : V, ν j i)) := by
  rfl

@[simp]
theorem isBalancedPairProb_iff [Fintype V] (ν : Matrix V V ℝ) :
    IsBalancedPairProb ν ↔
      (∀ i j : V, 0 ≤ ν i j) ∧ (∑ i : V, ∑ j : V, ν i j = 1) ∧
      (∀ i : V, ∑ j : V, ν i j = ∑ j : V, ν j i) := by
  exact Iff.rfl

theorem IsBalancedPairProb.nonneg [Fintype V] {ν : Matrix V V ℝ} (hν : IsBalancedPairProb ν)
    (i j : V) : 0 ≤ ν i j := hν.1 i j

theorem IsBalancedPairProb.sum_eq_one [Fintype V] {ν : Matrix V V ℝ} (hν : IsBalancedPairProb ν) :
    ∑ i : V, ∑ j : V, ν i j = 1 := hν.2.1

theorem IsBalancedPairProb.globalBalance [Fintype V] {ν : Matrix V V ℝ}
    (hν : IsBalancedPairProb ν) (i : V) : ∑ j : V, ν i j = ∑ j : V, ν j i := hν.2.2 i

/-- Identification of the Markov pair empirical rate functional `H[ν]` with `discreteKLDiv` on
`V × V`. -/
theorem rateFunctional_eq_discreteKLDiv [Fintype V] (P ν : Matrix V V ℝ) :
    rateFunctional P ν =
      InformationTheory.discreteKLDiv
        (fun x : V × V ↦ ν x.1 x.2)
        (fun x : V × V ↦ (∑ k : V, ν x.1 k) * P x.1 x.2) := by
  rw [rateFunctional_def, InformationTheory.discreteKLDiv_eq_sum, Fintype.sum_prod_type]

/-- Identification of the i.i.d. pair empirical rate functional `H_{i.i.d.}[ν]` with
`discreteKLDiv` on `V × V`. -/
theorem iidRateFunctional_eq_discreteKLDiv [Fintype V] (ζ : V → ℝ) (ν : Matrix V V ℝ) :
    iidRateFunctional ζ ν =
      InformationTheory.discreteKLDiv
        (fun x : V × V ↦ ν x.1 x.2)
        (fun x : V × V ↦ (∑ k : V, ν x.1 k) * ζ x.2) := by
  rw [iidRateFunctional_def, InformationTheory.discreteKLDiv_eq_sum, Fintype.sum_prod_type]

private lemma mul_log_div_eq_mul_klFun {u v : ℝ} (huv : v = 0 → u = 0) :
    u * Real.log (u / v) = v * InformationTheory.klFun (u / v) + (u - v) := by
  by_cases hv0 : v = 0
  · simp [hv0, huv hv0]
  · rw [InformationTheory.klFun_apply]
    have hmul : v * (u / v * Real.log (u / v) + 1 - u / v) =
        u * Real.log (u / v) + (v - u) := by
      field_simp [hv0]; ring
    linarith

/-- Sum-of-`klFun` representation of `rateFunctional P ν` for a stochastic matrix `P` when
`supp(ν) ⊆ supp(μ ⊗ P)`. -/
theorem rateFunctional_eq_sum_klFun [Fintype V] {P ν : Matrix V V ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P)
    (hsupp : ∀ i j : V, (∑ k : V, ν i k) * P i j = 0 → ν i j = 0) :
    rateFunctional P ν =
      ∑ i : V, ∑ j : V,
        ((∑ k : V, ν i k) * P i j) *
          InformationTheory.klFun (ν i j / ((∑ k : V, ν i k) * P i j)) := by
  rw [rateFunctional_def]
  have hterm : ∀ i j : V,
      ν i j * Real.log (ν i j / ((∑ k : V, ν i k) * P i j)) =
        ((∑ k : V, ν i k) * P i j) *
          InformationTheory.klFun (ν i j / ((∑ k : V, ν i k) * P i j)) +
          (ν i j - (∑ k : V, ν i k) * P i j) := fun i j ↦
    mul_log_div_eq_mul_klFun (hsupp i j)
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hmarg : ∑ i : V, ∑ j : V, (∑ k : V, ν i k) * P i j = ∑ i : V, ∑ j : V, ν i j :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, hP.row_sum i, mul_one]
  rw [hmarg, sub_self, add_zero]

/-- Nonnegativity of the pair empirical rate functional `H[ν] ≥ 0` (Gibbs' inequality). -/
theorem rateFunctional_nonneg [Fintype V] {P ν : Matrix V V ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hν : ∀ i j : V, 0 ≤ ν i j)
    (hsupp : ∀ i j : V, (∑ k : V, ν i k) * P i j = 0 → ν i j = 0) :
    0 ≤ rateFunctional P ν := by
  rw [rateFunctional_eq_sum_klFun hP hsupp]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (mul_nonneg (Finset.sum_nonneg fun k _ ↦ hν i k) (hP.nonneg i j))
    (InformationTheory.klFun_nonneg (div_nonneg (hν i j)
      (mul_nonneg (Finset.sum_nonneg fun k _ ↦ hν i k) (hP.nonneg i j))))

/-- Zero characterization of `H[ν]`: under stochastic `P` and support domination, `H[ν] = 0` iff
`ν_{ij} = (∑_k ν_{ik}) P_{ij}` everywhere. -/
theorem rateFunctional_eq_zero_iff [Fintype V] {P ν : Matrix V V ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hν : ∀ i j : V, 0 ≤ ν i j)
    (hsupp : ∀ i j : V, (∑ k : V, ν i k) * P i j = 0 → ν i j = 0) :
    rateFunctional P ν = 0 ↔ ∀ i j : V, ν i j = (∑ k : V, ν i k) * P i j := by
  constructor
  · intro hz i j
    rw [rateFunctional_eq_sum_klFun hP hsupp] at hz
    have hnn_j : ∀ a b : V, 0 ≤ ((∑ k : V, ν a k) * P a b) *
        InformationTheory.klFun (ν a b / ((∑ k : V, ν a k) * P a b)) := fun a b ↦
      mul_nonneg (mul_nonneg (Finset.sum_nonneg fun k _ ↦ hν a k) (hP.nonneg a b))
        (InformationTheory.klFun_nonneg (div_nonneg (hν a b)
          (mul_nonneg (Finset.sum_nonneg fun k _ ↦ hν a k) (hP.nonneg a b))))
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ hnn_j a b).mp hz i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hnn_j i b).mp hi j (Finset.mem_univ j)
    by_cases hv : (∑ k : V, ν i k) * P i j = 0
    · rw [hsupp i j hv, hv]
    · have hkl : InformationTheory.klFun (ν i j / ((∑ k : V, ν i k) * P i j)) = 0 :=
        (mul_eq_zero.mp hij).resolve_left hv
      exact (div_eq_one_iff_eq hv).mp ((InformationTheory.klFun_eq_zero_iff (div_nonneg (hν i j)
        (mul_nonneg (Finset.sum_nonneg fun k _ ↦ hν i k) (hP.nonneg i j)))).mp hkl)
  · intro heq
    rw [rateFunctional_def]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h0 : ν i j = 0
    · simp [h0]
    · rw [heq i j, div_self (by simpa [heq i j] using h0), Real.log_one, mul_zero]

/-- If a balanced pair measure satisfies `ν_{ij} = (∑_k ν_{ik}) P_{ij}`, then its marginal
`π_i = ∑_k ν_{ik}` is a stationary measure for `P`. -/
theorem isStationaryMeasure_rowSum_of_eq_mul [Fintype V] {P ν : Matrix V V ℝ}
    (hbal : IsBalancedPairProb ν) (heq : ∀ i j : V, ν i j = (∑ k : V, ν i k) * P i j) :
    ProbabilityTheory.IsStationaryMeasure P (fun i : V ↦ ∑ k : V, ν i k) := by
  rw [ProbabilityTheory.isStationaryMeasure_iff]
  ext j
  simp only [Matrix.vecMul, dotProduct]
  have hterm : ∀ i : V, (∑ k : V, ν i k) * P i j = ν i j := fun i ↦ (heq i j).symm
  simp_rw [hterm]
  exact (hbal.globalBalance j).symm

/-- Unique-zero characterization on balanced pair probability measures: `H[ν] = 0` iff `ν` is the
stationary pair measure `(∑_k ν_{ik}) P_{ij}` with stationary marginal `∑_k ν_{ik}`. -/
theorem rateFunctional_eq_zero_iff_stationary [Fintype V] {P ν : Matrix V V ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hbal : IsBalancedPairProb ν)
    (hsupp : ∀ i j : V, (∑ k : V, ν i k) * P i j = 0 → ν i j = 0) :
    rateFunctional P ν = 0 ↔
      (∀ i j : V, ν i j = (∑ k : V, ν i k) * P i j) ∧
      ProbabilityTheory.IsStationaryMeasure P (fun i : V ↦ ∑ k : V, ν i k) := by
  rw [rateFunctional_eq_zero_iff hP hbal.nonneg hsupp]
  exact ⟨fun h ↦ ⟨h, isStationaryMeasure_rowSum_of_eq_mul hbal h⟩, fun h ↦ h.1⟩

/-- Contracted large-deviation rate function `I(c)` for the observable
`c = ∑_{i,j} f(i,j) ν_{ij}` obtained by minimizing `H[ν]` over balanced pair probability
measures satisfying `supp(ν) ⊆ supp(μ ⊗ P)`. -/
noncomputable def contractedPairRate [Fintype V] (P : Matrix V V ℝ)
    (f : V → V → ℝ) (c : ℝ) : ℝ≥0∞ :=
  TauCeti.Probability.contractedRate
    (fun ν : Matrix V V ℝ ↦ ∑ i : V, ∑ j : V, f i j * ν i j)
    (fun ν : Matrix V V ℝ ↦
      @ite ℝ≥0∞
        (IsBalancedPairProb ν ∧ ∀ i j : V, (∑ k : V, ν i k) * P i j = 0 → ν i j = 0)
        (Classical.propDecidable _)
        (ENNReal.ofReal (rateFunctional P ν)) ⊤)
    c

theorem contractedPairRate_def [Fintype V] (P : Matrix V V ℝ) (f : V → V → ℝ) (c : ℝ) :
    contractedPairRate P f c =
      @TauCeti.Probability.contractedRate (Matrix V V ℝ) ℝ
        (fun ν : Matrix V V ℝ ↦ ∑ i : V, ∑ j : V, f i j * ν i j)
        (fun ν : Matrix V V ℝ ↦
          @ite ℝ≥0∞
            (IsBalancedPairProb ν ∧ ∀ i j : V, (∑ k : V, ν i k) * P i j = 0 → ν i j = 0)
            (Classical.propDecidable _)
            (ENNReal.ofReal (rateFunctional P ν)) ⊤)
        c := by
  rfl

theorem contractedPairRate_apply [Fintype V] (P : Matrix V V ℝ) (f : V → V → ℝ) (c : ℝ) :
    contractedPairRate P f c =
      ⨅ (ν : Matrix V V ℝ)
        (_ : (∑ i : V, ∑ j : V, f i j * ν i j = c) ∧ IsBalancedPairProb ν ∧
          (∀ i j : V, (∑ k : V, ν i k) * P i j = 0 → ν i j = 0)),
        ENNReal.ofReal (rateFunctional P ν) := by
  classical
  rw [contractedPairRate_def, TauCeti.Probability.contractedRate_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun ν hν ↦ iInf_le_of_le ν (iInf_le_of_le hν.1 ?_)
    split_ifs with hbal
    · exact le_rfl
    · exact absurd ⟨hν.2.1, hν.2.2⟩ hbal
  · refine le_iInf₂ fun ν hν ↦ ?_
    split_ifs with hbal
    · exact iInf_le_of_le ν (iInf_le_of_le ⟨hν, hbal.1, hbal.2⟩ le_rfl)
    · exact le_top

/-- When no balanced pair probability measure supported on `P` achieves observable value `c`,
the contracted rate evaluates to `⊤`. -/
theorem contractedPairRate_eq_top [Fintype V] {P : Matrix V V ℝ} {f : V → V → ℝ} {c : ℝ}
    (hinfeas : ∀ ν : Matrix V V ℝ,
      (∑ i : V, ∑ j : V, f i j * ν i j = c) → IsBalancedPairProb ν →
        (∀ i j : V, (∑ k : V, ν i k) * P i j = 0 → ν i j = 0) → False) :
    contractedPairRate P f c = ⊤ := by
  rw [contractedPairRate_apply, eq_top_iff, le_iInf₂_iff]
  exact fun ν ⟨hc, hbal, hsupp⟩ ↦ absurd hsupp (hinfeas ν hc hbal)

/-- Vanishing of the contracted rate function at the typical stationary value
`c* = ∑_{i,j} f(i, j) π_i P_{ij}` for any stationary probability distribution `π` of `P`. -/
theorem contractedPairRate_typical_eq_zero [Fintype V] {P : Matrix V V ℝ} {p_st : V → ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P)
    (hp0 : ∀ i : V, 0 ≤ p_st i) (hp1 : ∑ i : V, p_st i = 1)
    (hstat : ProbabilityTheory.IsStationaryMeasure P p_st) (f : V → V → ℝ) :
    contractedPairRate P f (∑ i : V, ∑ j : V, f i j * (p_st i * P i j)) = 0 := by
  let ν₀ : Matrix V V ℝ := Matrix.of fun i j ↦ p_st i * P i j
  have hrow : ∀ i : V, ∑ k : V, ν₀ i k = p_st i := fun i ↦ by
    simp [ν₀, ← Finset.mul_sum, hP.row_sum i]
  have hbal : IsBalancedPairProb ν₀ := by
    refine ⟨fun i j ↦ mul_nonneg (hp0 i) (hP.nonneg i j), ?_, fun i ↦ ?_⟩
    · simp_rw [ν₀, Matrix.of_apply, ← Finset.mul_sum, hP.row_sum, mul_one, hp1]
    · simp only [ν₀, Matrix.of_apply, ← Finset.mul_sum, hP.row_sum, mul_one]
      exact (congrFun (ProbabilityTheory.isStationaryMeasure_iff P p_st |>.mp hstat) i).symm
  have hsupp : ∀ i j : V, (∑ k : V, ν₀ i k) * P i j = 0 → ν₀ i j = 0 := fun i j h ↦ by
    rw [hrow i] at h
    simpa [ν₀] using h
  have hrate : rateFunctional P ν₀ = 0 := by
    rw [rateFunctional_def]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hrow i]
    by_cases h0 : p_st i * P i j = 0
    · simp [ν₀, h0]
    · simp [ν₀, div_self h0]
  rw [← nonpos_iff_eq_zero, contractedPairRate_apply]
  refine iInf₂_le_of_le ν₀ ⟨rfl, hbal, hsupp⟩ ?_
  rw [hrate, ENNReal.ofReal_zero]

/-- Antisymmetric empirical current `J_n(i, j) = L_n^{(2)}(i, j) - L_n^{(2)}(j, i)`. -/
noncomputable def empiricalCurrent [DecidableEq V] {n : ℕ} (X : Fin (n + 1) → V)
    (i j : V) : ℝ :=
  pairEmpirical X i j - pairEmpirical X j i

theorem empiricalCurrent_def [DecidableEq V] {n : ℕ} (X : Fin (n + 1) → V) :
    empiricalCurrent X = fun i j ↦ pairEmpirical X i j - pairEmpirical X j i := by
  rfl

@[simp]
theorem empiricalCurrent_apply [DecidableEq V] {n : ℕ} (X : Fin (n + 1) → V) (i j : V) :
    empiricalCurrent X i j = pairEmpirical X i j - pairEmpirical X j i := by
  rfl

theorem empiricalCurrent_antisymm [DecidableEq V] {n : ℕ} (X : Fin (n + 1) → V) (i j : V) :
    empiricalCurrent X j i = - empiricalCurrent X i j := by
  simp only [empiricalCurrent_apply]; ring

/-- Single-state empirical occupation measure `L_n(i) = ∑_j L_n^{(2)}(i, j)`. -/
noncomputable def occupationMeasure [Fintype V] [DecidableEq V] {n : ℕ}
    (X : Fin (n + 1) → V) (i : V) : ℝ :=
  ∑ j : V, pairEmpirical X i j

theorem occupationMeasure_def [Fintype V] [DecidableEq V] {n : ℕ} (X : Fin (n + 1) → V) :
    occupationMeasure X = fun i ↦ ∑ j : V, pairEmpirical X i j := by
  rfl

@[simp]
theorem occupationMeasure_apply [Fintype V] [DecidableEq V] {n : ℕ}
    (X : Fin (n + 1) → V) (i : V) :
    occupationMeasure X i = ∑ j : V, pairEmpirical X i j := by
  rfl

theorem sum_occupationMeasure [Fintype V] [DecidableEq V] {n : ℕ} (hn : 0 < n)
    (X : Fin (n + 1) → V) :
    ∑ i : V, occupationMeasure X i = 1 := by
  simp_rw [occupationMeasure_apply]
  exact sum_pairEmpirical hn X

/-- Representation of an antisymmetric two-point observable via `empiricalCurrent`. -/
theorem observable_empiricalCurrent [Fintype V] [DecidableEq V] (f : V → V → ℝ) {n : ℕ}
    (hn : 0 < n) (X : Fin (n + 1) → V) :
    observable (fun i j ↦ f i j - f j i) X =
      ∑ i : V, ∑ j : V, f i j * empiricalCurrent X i j := by
  rw [observable_eq_sum_pairEmpirical _ hn]
  simp_rw [sub_mul, Finset.sum_sub_distrib, empiricalCurrent_apply, mul_sub,
    Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]

/-- Representation of a single-state observable via `occupationMeasure`. -/
theorem observable_occupationMeasure [Fintype V] [DecidableEq V] (g : V → ℝ) {n : ℕ}
    (hn : 0 < n) (X : Fin (n + 1) → V) :
    observable (fun i _ ↦ g i) X = ∑ i : V, g i * occupationMeasure X i := by
  rw [observable_eq_sum_pairEmpirical _ hn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, occupationMeasure_apply]

end RateFunctionalAndContraction

/-! ### 3. Exponential Tilting and Boundary Negligibility -/

section ExponentialTiltingBoundary

/-- Finite-time Radon–Nikodym log-probability decomposition with explicit positive boundary factor
`R ∈ [c_min, c_max]` independent of `n` and `ν`. -/
theorem radon_nikodym_pairEmpirical_ratio_bounds
    {V : Type*} [Fintype V] [DecidableEq V]
    (p₀ ζ : V → ℝ) (P : Matrix V V ℝ)
    (hp₀ : ∀ i : V, 0 < p₀ i) (hP : ∀ i j : V, 0 < P i j) (hζ : ∀ i : V, 0 < ζ i)
    {c_min c_max : ℝ} (hc_pos : 0 < c_min)
    (hc_bounds : ∀ i : V, c_min ≤ p₀ i / ζ i ∧ p₀ i / ζ i ≤ c_max)
    {n : ℕ} (hn : 0 < n) (ν : Matrix V V ℝ)
    (hne : ∃ X : Fin (n + 1) → V, pairEmpirical X = ν) :
    let S := Finset.univ.filter (fun X : Fin (n + 1) → V ↦ pairEmpirical X = ν)
    let Q := ∑ X ∈ S, pathProb ζ (Matrix.of fun _ j ↦ ζ j) X
    let M := ∑ X ∈ S, pathProb p₀ P X
    0 < Q ∧ 0 < M ∧
      ∃ R : ℝ, c_min ≤ R ∧ R ≤ c_max ∧
        -(n : ℝ)⁻¹ * Real.log M =
          (∑ i : V, ∑ j : V, ν i j * Real.log (ζ j / P i j)) -
            (n : ℝ)⁻¹ * Real.log Q - (n : ℝ)⁻¹ * Real.log R := by
  intro S Q M
  obtain ⟨X₀, hX₀⟩ := hne
  have hX₀_mem : X₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ X₀, hX₀⟩
  have hQ_term_pos : ∀ X : Fin (n + 1) → V, 0 < pathProb ζ (Matrix.of fun _ j ↦ ζ j) X :=
    fun X ↦ mul_pos (hζ (X 0)) (Finset.prod_pos fun ℓ _ ↦ hζ (X ℓ.succ))
  have hM_term_pos : ∀ X : Fin (n + 1) → V, 0 < pathProb p₀ P X :=
    fun X ↦ mul_pos (hp₀ (X 0)) (Finset.prod_pos fun ℓ _ ↦ hP (X ℓ.castSucc) (X ℓ.succ))
  have hQ_pos : 0 < Q := Finset.sum_pos (fun X _ ↦ hQ_term_pos X) ⟨X₀, hX₀_mem⟩
  have hM_pos : 0 < M := Finset.sum_pos (fun X _ ↦ hM_term_pos X) ⟨X₀, hX₀_mem⟩
  let A : ℝ := ∑ i : V, ∑ j : V, ν i j * Real.log (ζ j / P i j)
  let W : ℝ := ∑ X ∈ S, (p₀ (X 0) / ζ (X 0)) * pathProb ζ (Matrix.of fun _ j ↦ ζ j) X
  let R : ℝ := W / Q
  have hRN : M = Real.exp (-(n : ℝ) * A) * W := by
    have hbase := radon_nikodym_pairEmpirical p₀ ζ P hP hζ hn ν
    dsimp only [M]
    rw [hbase, Finset.mul_sum]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    have hexp : ∑ i : V, ∑ j : V,
          pairEmpirical X i j * (Real.log (P i j) - Real.log (ζ j)) = -A := by
      rw [(Finset.mem_filter.mp hX).2]
      dsimp only [A]
      simp_rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.log_div (hζ j).ne' (hP i j).ne']; ring
    rw [hexp, mul_neg, ← neg_mul]; ring
  have hW_lo : c_min * Q ≤ W := by
    dsimp only [W, Q]; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_right (hc_bounds (X 0)).1
      (hQ_term_pos X).le
  have hW_hi : W ≤ c_max * Q := by
    dsimp only [W, Q]; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_right (hc_bounds (X 0)).2
      (hQ_term_pos X).le
  have hR_lo : c_min ≤ R := (le_div_iff₀ hQ_pos).mpr hW_lo
  have hR_hi : R ≤ c_max := (div_le_iff₀ hQ_pos).mpr hW_hi
  have hR_pos : 0 < R := lt_of_lt_of_le hc_pos hR_lo
  have hM_eq : M = Real.exp (-(n : ℝ) * A) * (R * Q) := by
    rw [hRN]; dsimp only [R]; rw [div_mul_cancel₀ _ hQ_pos.ne']
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨hQ_pos, hM_pos, R, hR_lo, hR_hi, ?_⟩
  rw [hM_eq, Real.log_mul (Real.exp_ne_zero _) (mul_pos hR_pos hQ_pos).ne',
    Real.log_mul hR_pos.ne' hQ_pos.ne', Real.log_exp]
  field_simp [hn0]; ring

/-- Existence of uniform positive bounds `[c_min, c_max]` on `p₀ i / ζ i` over a nonempty finite
state space `V`. -/
theorem exists_boundary_ratio_bounds {V : Type*} [Finite V] [Nonempty V] (p₀ ζ : V → ℝ)
    (hp₀ : ∀ i : V, 0 < p₀ i) (hζ : ∀ i : V, 0 < ζ i) :
    ∃ c_min c_max : ℝ, 0 < c_min ∧ ∀ i : V, c_min ≤ p₀ i / ζ i ∧ p₀ i / ζ i ≤ c_max := by
  let : Fintype V := Fintype.ofFinite V
  let f : V → ℝ := fun i ↦ p₀ i / ζ i
  refine ⟨Finset.univ.inf' Finset.univ_nonempty f, Finset.univ.sup' Finset.univ_nonempty f,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ div_pos (hp₀ i) (hζ i),
    fun i ↦ ⟨Finset.inf'_le f (Finset.mem_univ i), Finset.le_sup' f (Finset.mem_univ i)⟩⟩

/-- Vanishing of `(n : ℝ)⁻¹ * Real.log (R n) → 0` for any sequence bounded in `[c_min, c_max]` with
`0 < c_min`. -/
theorem tendsto_inv_mul_log_of_mem_Icc {c_min c_max : ℝ} (hc_pos : 0 < c_min) (R : ℕ → ℝ)
    (hR : ∀ᶠ n in atTop, R n ∈ Set.Icc c_min c_max) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (R n)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hinv.mul_const (Real.log c_min))
    (by simpa using hinv.mul_const (Real.log c_max)) ?_ ?_
  · filter_upwards [hR] with n hnR
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hc_pos hnR.1)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  · filter_upwards [hR] with n hnR
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (lt_of_lt_of_le hc_pos hnR.1) hnR.2)
      (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Asymptotic negligibility of the Radon–Nikodym initial-state boundary term along any sequence
of realizable pair empirical measures `ν n`. -/
theorem radon_nikodym_boundary_error_tendsto
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (p₀ ζ : V → ℝ) (P : Matrix V V ℝ)
    (hp₀ : ∀ i : V, 0 < p₀ i) (hP : ∀ i j : V, 0 < P i j) (hζ : ∀ i : V, 0 < ζ i)
    (ν : ℕ → Matrix V V ℝ)
    (hne : ∀ᶠ n in atTop, ∃ X : Fin (n + 1) → V, pairEmpirical X = ν n) :
    ∃ R : ℕ → ℝ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (R n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        (let S := Finset.univ.filter (fun X : Fin (n + 1) → V ↦ pairEmpirical X = ν n);
         let Q := ∑ X ∈ S, pathProb ζ (Matrix.of fun _ j ↦ ζ j) X;
         let M := ∑ X ∈ S, pathProb p₀ P X;
         -(n : ℝ)⁻¹ * Real.log M =
           (∑ i : V, ∑ j : V, ν n i j * Real.log (ζ j / P i j)) -
             (n : ℝ)⁻¹ * Real.log Q - (n : ℝ)⁻¹ * Real.log (R n)) := by
  classical
  obtain ⟨c_min, c_max, hc_pos, hc_bounds⟩ := exists_boundary_ratio_bounds p₀ ζ hp₀ hζ
  have hmem : ∀ᶠ n in atTop, 0 < n ∧ ∃ X : Fin (n + 1) → V, pairEmpirical X = ν n :=
    (eventually_gt_atTop 0).and hne
  let R : ℕ → ℝ := fun n ↦
    if h : 0 < n ∧ ∃ X : Fin (n + 1) → V, pairEmpirical X = ν n then
      (radon_nikodym_pairEmpirical_ratio_bounds p₀ ζ P hp₀ hP hζ hc_pos hc_bounds
        h.1 (ν n) h.2).2.2.choose
    else c_min
  have hR_Icc : ∀ᶠ n in atTop, R n ∈ Set.Icc c_min c_max := by
    filter_upwards [hmem] with n hn
    dsimp only [R]; split_ifs
    have hs := (radon_nikodym_pairEmpirical_ratio_bounds p₀ ζ P hp₀ hP hζ hc_pos hc_bounds
      hn.1 (ν n) hn.2).2.2.choose_spec
    exact ⟨hs.1, hs.2.1⟩
  refine ⟨R, tendsto_inv_mul_log_of_mem_Icc hc_pos R hR_Icc, ?_⟩
  filter_upwards [hmem] with n hn
  dsimp only [R]; split_ifs
  exact (radon_nikodym_pairEmpirical_ratio_bounds p₀ ζ P hp₀ hP hζ hc_pos hc_bounds
    hn.1 (ν n) hn.2).2.2.choose_spec.2.2

end ExponentialTiltingBoundary

/-! ### 4. Asymptotics, Saddle-Point Criticality, and Legendre–Fenchel Duality -/

section AsymptoticsAndDuality

private lemma actionGraphEntropy_eq {V : Type*} [Fintype V] (ν : Matrix V V ℝ) :
    actionGraphEntropy ν =
      ∑ i : V, ∑ j : V, ν i j * (Real.log (∑ k : V, ν i k) - Real.log (ν i j)) :=
  rfl

private lemma actionConstraints_eq {V : Type*} [Fintype V] (ν : Matrix V V ℝ) (ε : ℝ)
    (η : V → ℝ) :
    actionConstraints ν ε η =
      ε * ((∑ i : V, ∑ j : V, ν i j) - 1) +
        ∑ i : V, η i * ((∑ j : V, ν i j) - (∑ j : V, ν j i)) :=
  rfl

/-- Stirling's asymptotic for normalized log-factorials: `k⁻¹ log(k!) - (log k - 1) → 0`. -/
theorem tendsto_inv_mul_log_factorial_sub_log_sub_one :
    Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ * Real.log (k.factorial : ℝ) - (Real.log (k : ℝ) - 1))
      atTop (𝓝 0) := by
  obtain ⟨a, ha_pos, ha_lim⟩ := Stirling.stirlingSeq_has_pos_limit_a
  have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlog_a : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ * Real.log (Stirling.stirlingSeq k))
      atTop (𝓝 0) := by
    simpa using hinv.mul (ha_lim.log ha_pos.ne')
  have hlog_k : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ * Real.log (k : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, div_eq_inv_mul] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hlog_2k : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * ((k : ℝ)⁻¹ * Real.log (2 * (k : ℝ))))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) *
        ((k : ℝ)⁻¹ * Real.log 2 + (k : ℝ)⁻¹ * Real.log (k : ℝ))) atTop (𝓝 0) := by
      simpa using ((hinv.mul_const (Real.log 2)).add hlog_k).const_mul (1 / 2 : ℝ)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr hk.ne')]; ring
  have hsum : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ * Real.log (Stirling.stirlingSeq k) +
      (1 / 2 : ℝ) * ((k : ℝ)⁻¹ * Real.log (2 * (k : ℝ)))) atTop (𝓝 0) := by
    simpa using hlog_a.add hlog_2k
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hst := Stirling.log_stirlingSeq_formula k
  rw [Real.log_div hk0 (Real.exp_ne_zero 1), Real.log_exp] at hst
  rw [hst]; field_simp [hk0]; ring

private lemma tendsto_stirling_rescaled {k : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ((k n).factorial : ℝ) -
        ((k n : ℝ) / (n : ℝ)) * Real.log (n : ℝ))
      atTop (𝓝 (c * (Real.log c - 1))) := by
  have hk_top : Tendsto k atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun M ↦ ?_
    have h1 : ∀ᶠ n : ℕ in atTop, c / 2 ≤ (k n : ℝ) / (n : ℝ) :=
      hk.eventually (le_mem_nhds (by linarith))
    have h2 : ∀ᶠ n : ℕ in atTop, (M : ℝ) / (c / 2) ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    obtain ⟨N, hN⟩ := (h1.and (h2.and (eventually_gt_atTop 0))).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hk_ge, hn_ge, hn_pos⟩ := hN n hn
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hc2 : 0 < c / 2 := by linarith
    exact Nat.cast_le.mp <| calc (M : ℝ)
        = ((M : ℝ) / (c / 2)) * (c / 2) := by field_simp [hc2.ne']
      _ ≤ (n : ℝ) * (c / 2) := mul_le_mul_of_nonneg_right hn_ge hc2.le
      _ ≤ (n : ℝ) * ((k n : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_left hk_ge hn_r.le
      _ = (k n : ℝ) := mul_div_cancel₀ _ hn_r.ne'
  have herr := tendsto_inv_mul_log_factorial_sub_log_sub_one.comp hk_top
  have hterm1 : Tendsto (fun n : ℕ ↦ ((k n : ℝ) / (n : ℝ)) *
      ((k n : ℝ)⁻¹ * Real.log ((k n).factorial : ℝ) - (Real.log (k n : ℝ) - 1))) atTop (𝓝 0) := by
    simpa using hk.mul herr
  have hterm2 : Tendsto (fun n : ℕ ↦
      ((k n : ℝ) / (n : ℝ)) * (Real.log ((k n : ℝ) / (n : ℝ)) - 1))
      atTop (𝓝 (c * (Real.log c - 1))) :=
    hk.mul ((hk.log hc.ne').sub_const 1)
  have hsum : Tendsto (fun n : ℕ ↦
      ((k n : ℝ) / (n : ℝ)) *
        ((k n : ℝ)⁻¹ * Real.log ((k n).factorial : ℝ) - (Real.log (k n : ℝ) - 1)) +
      ((k n : ℝ) / (n : ℝ)) * (Real.log ((k n : ℝ) / (n : ℝ)) - 1))
      atTop (𝓝 (c * (Real.log c - 1))) := by
    simpa using hterm1.add hterm2
  refine hsum.congr' ?_
  filter_upwards [hk_top.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hk_n hn
  have hk0 : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_n.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Real.log_div hk0 hn0]; field_simp [hk0, hn0]; ring

private lemma tendsto_finset_sum' {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {g : ι → ℝ}
    {l : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Stirling asymptotic limit of the graph-combinatorial multiplicity factor: under global balance
`∑_j T_{ij} = ∑_j T_{ji}`, `∑_{i,j} T_{ij} = n`, and `(T_n)_{ij} / n → ν_{ij} > 0`,
`n⁻¹ log Θ_{T_n}^{comb} → λ₁[ν] = actionGraphEntropy ν`. -/
theorem tendsto_inv_mul_log_comb_factor_eq_actionGraphEntropy
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (v₀ : V) (ν : Matrix V V ℝ)
    (hν_pos : ∀ i j : V, 0 < ν i j) (hν_sum : ∑ i : V, ∑ j : V, ν i j = 1)
    (T : ℕ → Matrix V V ℕ)
    (hT_bal : ∀ᶠ n in atTop,
      (∑ i : V, ∑ j : V, T n i j = n) ∧ (∀ i : V, ∑ j : V, T n i j = ∑ j : V, T n j i))
    (hT_lim : ∀ i j : V,
      Tendsto (fun n : ℕ ↦ (T n i j : ℝ) / (n : ℝ)) atTop (𝓝 (ν i j))) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        (((∑ j : V, T n j v₀).factorial : ℝ) *
          (∏ i ∈ Finset.univ.erase v₀, (((∑ j : V, T n j i - 1).factorial : ℝ))) /
          ∏ i : V, ∏ j : V, ((T n i j).factorial : ℝ)))
      atTop (𝓝 (actionGraphEntropy ν)) := by
  let C : V → ℕ → ℕ := fun i n ↦ ∑ j : V, T n j i
  let μ : V → ℝ := fun i ↦ ∑ k : V, ν i k
  have hμ_pos : ∀ i : V, 0 < μ i := fun i ↦
    Finset.sum_pos (fun k _ ↦ hν_pos i k) Finset.univ_nonempty
  have hC_lim : ∀ i : V, Tendsto (fun n : ℕ ↦ (C i n : ℝ) / (n : ℝ)) atTop (𝓝 (μ i)) := by
    intro i
    refine (tendsto_finset_sum' Finset.univ fun j _ ↦ hT_lim i j).congr' ?_
    filter_upwards [hT_bal] with n hn
    dsimp only [C]; rw [← hn.2 i, Nat.cast_sum, Finset.sum_div]
  have hC_pos_all : ∀ᶠ n : ℕ in atTop, ∀ i : V, 0 < C i n := by
    rw [eventually_all]
    intro i
    filter_upwards [(hC_lim i).eventually (lt_mem_nhds (half_lt_self (hμ_pos i))),
      eventually_gt_atTop 0] with n hcn hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpos : 0 < (C i n : ℝ) / (n : ℝ) := lt_trans (half_pos (hμ_pos i)) hcn
    have hmul : 0 < (C i n : ℝ) := by
      rw [← div_mul_cancel₀ (C i n : ℝ) hn_pos.ne']
      exact mul_pos hpos hn_pos
    exact Nat.cast_pos.mp hmul
  have hC_stirling := tendsto_finset_sum' Finset.univ fun i _ ↦
    tendsto_stirling_rescaled (hμ_pos i) (hC_lim i)
  have hT_stirling := tendsto_finset_sum' Finset.univ fun i _ ↦
    tendsto_finset_sum' Finset.univ fun j _ ↦ tendsto_stirling_rescaled (hν_pos i j) (hT_lim i j)
  have hC_deg : ∀ i : V, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (C i n : ℝ)) atTop (𝓝 0) := by
    intro i
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlog_n : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def, div_eq_inv_mul] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
    have hsum : Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * Real.log ((C i n : ℝ) / (n : ℝ)) + (n : ℝ)⁻¹ * Real.log (n : ℝ))
        atTop (𝓝 0) := by
      simpa using (hinv.mul ((hC_lim i).log (hμ_pos i).ne')).add hlog_n
    refine hsum.congr' ?_
    filter_upwards [hC_pos_all, eventually_gt_atTop 0] with n hCpos hn
    have hc0 : (C i n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hCpos i).ne'
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [← mul_add, ← Real.log_mul (div_ne_zero hc0 hn0) hn0, div_mul_cancel₀ _ hn0]
  have hdeg_sum : Tendsto (fun n : ℕ ↦
      ∑ i ∈ Finset.univ.erase v₀, (n : ℝ)⁻¹ * Real.log (C i n : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum' (Finset.univ.erase v₀) fun i _ ↦ hC_deg i
  have hlim_eq : (∑ i : V, μ i * (Real.log (μ i) - 1)) -
      (∑ i : V, ∑ j : V, ν i j * (Real.log (ν i j) - 1)) - 0 = actionGraphEntropy ν := by
    have h1 : ∑ i : V, μ i * (Real.log (μ i) - 1) = (∑ i : V, μ i * Real.log (μ i)) - 1 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      dsimp only [μ]; rw [hν_sum]
    have h2 : ∑ i : V, ∑ j : V, ν i j * (Real.log (ν i j) - 1) =
        (∑ i : V, ∑ j : V, ν i j * Real.log (ν i j)) - 1 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hν_sum]
    have h3 : ∑ i : V, μ i * Real.log (μ i) = ∑ i : V, ∑ j : V, ν i j * Real.log (μ i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul]
    rw [h1, h2, sub_zero, sub_sub_sub_cancel_right, actionGraphEntropy_eq, h3]
    have hsub : ∑ i : V, ∑ j : V, ν i j * Real.log (μ i) -
          ∑ i : V, ∑ j : V, ν i j * Real.log (ν i j) =
        ∑ i : V, ∑ j : V, (ν i j * Real.log (μ i) - ν i j * Real.log (ν i j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_sub_distrib _ _).symm
    rw [hsub]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [μ]; ring
  have hcomb := (hC_stirling.sub hT_stirling).sub hdeg_sum
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hT_bal, hC_pos_all, eventually_gt_atTop 0] with n hn hCpos hn_pos
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hsum_C_nat : ∑ i : V, C i n = n := by dsimp only [C]; rw [Finset.sum_comm]; exact hn.1
  have hlogn_cancel : (∑ i : V, ((C i n : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) =
      ∑ i : V, ∑ j : V, ((T n i j : ℝ) / (n : ℝ)) * Real.log (n : ℝ) := by
    rw [← Finset.sum_mul, ← Finset.sum_div]
    have hl : ((∑ i : V, C i n : ℕ) : ℝ) = (n : ℝ) := congrArg Nat.cast hsum_C_nat
    push_cast at hl; rw [hl, div_self hn0]
    simp_rw [← Finset.sum_mul, ← Finset.sum_div]
    have hr : ((∑ i : V, ∑ j : V, T n i j : ℕ) : ℝ) = (n : ℝ) := congrArg Nat.cast hn.1
    push_cast at hr; rw [hr, div_self hn0]
  have hC_fac_pos : ∀ i : V, (0 : ℝ) < ((C i n).factorial : ℝ) := fun i ↦
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hT_fac_pos : ∀ i j : V, (0 : ℝ) < ((T n i j).factorial : ℝ) := fun i j ↦
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hprod_erase : ((C v₀ n).factorial : ℝ) *
        ∏ i ∈ Finset.univ.erase v₀, (((C i n - 1).factorial : ℝ)) =
      (∏ i : V, ((C i n).factorial : ℝ)) / ∏ i ∈ Finset.univ.erase v₀, (C i n : ℝ) := by
    have hsplit : (∏ i : V, ((C i n).factorial : ℝ)) =
        ((C v₀ n).factorial : ℝ) * ∏ i ∈ Finset.univ.erase v₀, ((C i n).factorial : ℝ) :=
      (Finset.mul_prod_erase Finset.univ (fun i ↦ ((C i n).factorial : ℝ))
        (Finset.mem_univ v₀)).symm
    have hstep : ∏ i ∈ Finset.univ.erase v₀, ((C i n).factorial : ℝ) =
        (∏ i ∈ Finset.univ.erase v₀, (C i n : ℝ)) *
          ∏ i ∈ Finset.univ.erase v₀, (((C i n - 1).factorial : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (hCpos i).ne'
      rw [hm, Nat.succ_sub_one, Nat.factorial_succ]; push_cast; ring
    have hden_ne : (∏ i ∈ Finset.univ.erase v₀, (C i n : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (hCpos i).ne'
    rw [hsplit, hstep]; field_simp [hden_ne]
  have hdenT_pos : (0 : ℝ) < ∏ i : V, ∏ j : V, ((T n i j).factorial : ℝ) :=
    Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ hT_fac_pos i j
  have hdenC_pos : (0 : ℝ) < ∏ i ∈ Finset.univ.erase v₀, (C i n : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hCpos i)
  have hprodC_pos : (0 : ℝ) < ∏ i : V, ((C i n).factorial : ℝ) :=
    Finset.prod_pos fun i _ ↦ hC_fac_pos i
  change _ = (n : ℝ)⁻¹ * Real.log
    (((C v₀ n).factorial : ℝ) * (∏ i ∈ Finset.univ.erase v₀, (((C i n - 1).factorial : ℝ))) /
      ∏ i : V, ∏ j : V, ((T n i j).factorial : ℝ))
  rw [hprod_erase, Real.log_div (div_pos hprodC_pos hdenC_pos).ne' hdenT_pos.ne',
    Real.log_div hprodC_pos.ne' hdenC_pos.ne',
    Real.log_prod (fun i _ ↦ (hC_fac_pos i).ne'),
    Real.log_prod (fun i _ ↦ Nat.cast_ne_zero.mpr (hCpos i).ne'),
    Real.log_prod (fun i _ ↦ (Finset.prod_pos fun j _ ↦ hT_fac_pos i j).ne')]
  have hlogT : ∑ i : V, Real.log (∏ j : V, ((T n i j).factorial : ℝ)) =
      ∑ i : V, ∑ j : V, Real.log ((T n i j).factorial : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ Real.log_prod (fun j _ ↦ (hT_fac_pos i j).ne')
  have hL1 : (∑ i : V, ((n : ℝ)⁻¹ * Real.log ((C i n).factorial : ℝ) -
        ((C i n : ℝ) / (n : ℝ)) * Real.log (n : ℝ))) =
      (∑ i : V, (n : ℝ)⁻¹ * Real.log ((C i n).factorial : ℝ)) -
        ∑ i : V, ((C i n : ℝ) / (n : ℝ)) * Real.log (n : ℝ) :=
    Finset.sum_sub_distrib _ _
  have hL2 : (∑ i : V, ∑ j : V, ((n : ℝ)⁻¹ * Real.log ((T n i j).factorial : ℝ) -
        ((T n i j : ℝ) / (n : ℝ)) * Real.log (n : ℝ))) =
      (∑ i : V, ∑ j : V, (n : ℝ)⁻¹ * Real.log ((T n i j).factorial : ℝ)) -
        ∑ i : V, ∑ j : V, ((T n i j : ℝ) / (n : ℝ)) * Real.log (n : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_sub_distrib _ _
  have hR3 : (n : ℝ)⁻¹ * ∑ i : V, ∑ j : V, Real.log ((T n i j).factorial : ℝ) =
      ∑ i : V, ∑ j : V, (n : ℝ)⁻¹ * Real.log ((T n i j).factorial : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [hlogT, hL1, hL2, hlogn_cancel, mul_sub, mul_sub, hR3, Finset.mul_sum, Finset.mul_sum]
  ring

/-- Spectral limit of the scaled cumulant generating function: `n⁻¹ log Z_{N,n}(s) → log ρ(Π_s)`
when `Π_s` is primitive. -/
theorem tendsto_inv_mul_log_trajMGF_eq_log_perronRoot
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (p₀ : V → ℝ) (P s : Matrix V V ℝ)
    (hp₀_nonneg : ∀ i : V, 0 ≤ p₀ i) (hp₀_sum : ∑ i : V, p₀ i = 1)
    (hprim : (tiltedMatrix P s).IsPrimitive) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (trajMGF p₀ P s n))
      atTop (𝓝 (Real.log (tiltedMatrix P s).perronRoot)) := by
  let A : Matrix V V ℝ := tiltedMatrix P s
  let r : ℝ := A.perronRoot
  let proj : Matrix V V ℝ := hprim.isIrreducible.perronProjection
  have hr_pos : 0 < r := Matrix.perronRoot_pos_of_isIrreducible hprim.isIrreducible
  let c : ℕ → ℝ := fun n ↦ ∑ i : V, ∑ j : V, p₀ i * ((r⁻¹ • A) ^ n) i j
  let c₀ : ℝ := ∑ i : V, ∑ j : V, p₀ i * proj i j
  have hc_lim : Tendsto c atTop (𝓝 c₀) := by
    refine tendsto_finset_sum' Finset.univ fun i _ ↦
      tendsto_finset_sum' Finset.univ fun j _ ↦ ?_
    exact ((continuous_apply j).continuousAt.tendsto.comp
      ((continuous_apply i).continuousAt.tendsto.comp
        hprim.tendsto_pow_perronRoot_inv_smul)).const_mul (p₀ i)
  have hc₀_pos : 0 < c₀ := by
    have hi₀ : ∃ i₀ : V, 0 < p₀ i₀ := by
      by_contra hnone; push Not at hnone
      linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ hnone i]
    obtain ⟨i₀, hi₀_pos⟩ := hi₀
    have hnn : ∀ i j : V, 0 ≤ p₀ i * proj i j := fun i j ↦
      mul_nonneg (hp₀_nonneg i) (hprim.isIrreducible.perronProjection_pos i j).le
    exact Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j)
      ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ ↦ hnn i₀ j)
        ⟨i₀, Finset.mem_univ i₀,
          mul_pos hi₀_pos (hprim.isIrreducible.perronProjection_pos i₀ i₀)⟩⟩
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun n : ℕ ↦
      Real.log r + (n : ℝ)⁻¹ * Real.log (c n)) atTop (𝓝 (Real.log r)) := by
    simpa using tendsto_const_nhds.add (hinv.mul (hc_lim.log hc₀_pos.ne'))
  refine hsum.congr' ?_
  filter_upwards [hc_lim.eventually (lt_mem_nhds hc₀_pos), eventually_gt_atTop 0] with n hcn hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpow : ∀ i j : V, (A ^ n) i j = r ^ n * ((r⁻¹ • A) ^ n) i j := fun i j ↦ by
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero n hr_pos.ne'), one_mul]
  have hmgf : trajMGF p₀ P s n = r ^ n * c n := by
    rw [trajMGF_eq_sum_mul_pow]
    dsimp only [c]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow_ij : (tiltedMatrix P s ^ n) i j = r ^ n * ((r⁻¹ • A) ^ n) i j := hpow i j
    rw [hpow_ij]; ring
  rw [hmgf, Real.log_mul (pow_pos hr_pos n).ne' hcn.ne', Real.log_pow]
  field_simp [hn0]

private lemma update_matrix_apply {V : Type*} [DecidableEq V]
    (ν : Matrix V V ℝ) (i j : V) (t : ℝ) (a b : V) :
    Function.update ν i (Function.update (ν i) j t) a b =
      if a = i ∧ b = j then t else ν a b := by
  let f : V → (V → ℝ) := ν
  let g : V → ℝ := f i
  change Function.update f i (Function.update g j t) a b = if a = i ∧ b = j then t else f a b
  by_cases ha : a = i
  · subst ha
    rw [Function.update_self]
    by_cases hb : b = j
    · subst hb; rw [Function.update_self]; simp
    · rw [Function.update_of_ne hb]; simp [g, hb]
  · rw [Function.update_of_ne ha]; simp [ha]

private lemma update_matrix_self {V : Type*} [DecidableEq V]
    (ν : Matrix V V ℝ) (i j : V) (t : ℝ) :
    Function.update ν i (Function.update (ν i) j t) i j = t := by
  rw [update_matrix_apply]; simp

private lemma update_matrix_ne {V : Type*} [DecidableEq V]
    (ν : Matrix V V ℝ) {i j a b : V} (h : a ≠ i ∨ b ≠ j) (t : ℝ) :
    Function.update ν i (Function.update (ν i) j t) a b = ν a b := by
  rw [update_matrix_apply]; simp [not_and_or.mpr h]

private lemma update_row_sum {V : Type*} [Fintype V] [DecidableEq V]
    (ν : Matrix V V ℝ) (i j : V) (t : ℝ) :
    (∑ c : V, Function.update ν i (Function.update (ν i) j t) i c) =
      t + ∑ c ∈ Finset.univ.erase j, ν i c := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), update_matrix_self]
  exact congrArg (t + ·) (Finset.sum_congr rfl fun c hc ↦
    update_matrix_ne ν (Or.inr (Finset.mem_erase.mp hc).1) t)

private lemma hasDerivAt_actionGraphEntropy_entry {V : Type*} [Fintype V] [DecidableEq V]
    (ν : Matrix V V ℝ) (hν : ∀ a b : V, 0 < ν a b) (i j : V) :
    HasDerivAt
      (fun t : ℝ ↦ actionGraphEntropy (Function.update ν i (Function.update (ν i) j t)))
      (Real.log (∑ k : V, ν i k) - Real.log (ν i j)) (ν i j) := by
  let S_rem : ℝ := ∑ c ∈ Finset.univ.erase j, ν i c
  let S : ℝ := ∑ k : V, ν i k
  have hS_eq : ν i j + S_rem = S :=
    Finset.add_sum_erase Finset.univ (fun k ↦ ν i k) (Finset.mem_univ j)
  have hS_pos : 0 < S := Finset.sum_pos (fun k _ ↦ hν i k) ⟨j, Finset.mem_univ j⟩
  have hrow_deriv : HasDerivAt (fun t : ℝ ↦ t + S_rem) 1 (ν i j) := by
    simpa using (hasDerivAt_id' (ν i j)).add_const S_rem
  have hlog_row : HasDerivAt (fun t : ℝ ↦ Real.log (t + S_rem)) (1 / S) (ν i j) := by
    simpa [hS_eq] using hrow_deriv.log (by rw [hS_eq]; exact hS_pos.ne')
  have hdiff : HasDerivAt (fun t : ℝ ↦ Real.log (t + S_rem) - Real.log t)
      (1 / S - (ν i j)⁻¹) (ν i j) :=
    (hlog_row.sub (Real.hasDerivAt_log (hν i j).ne')).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hmain : HasDerivAt (fun t : ℝ ↦ t * (Real.log (t + S_rem) - Real.log t))
      (1 * (Real.log S - Real.log (ν i j)) + ν i j * (1 / S - (ν i j)⁻¹)) (ν i j) := by
    refine ((hasDerivAt_id' (ν i j)).mul hdiff).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    rw [hS_eq]
  have hother : HasDerivAt
      (fun t : ℝ ↦ ∑ b ∈ Finset.univ.erase j, ν i b * (Real.log (t + S_rem) - Real.log (ν i b)))
      (∑ b ∈ Finset.univ.erase j, ν i b * (1 / S)) (ν i j) :=
    HasDerivAt.fun_sum fun b _ ↦
      ((hlog_row.sub_const (Real.log (ν i b))).const_mul (ν i b)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hrow_i := (hmain.add hother).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hderiv_val : (1 * (Real.log S - Real.log (ν i j)) + ν i j * (1 / S - (ν i j)⁻¹)) +
      (∑ b ∈ Finset.univ.erase j, ν i b * (1 / S)) = Real.log S - Real.log (ν i j) := by
    rw [← Finset.sum_mul]
    have hν0 : ν i j ≠ 0 := (hν i j).ne'
    have h1 : ν i j * (1 / S - (ν i j)⁻¹) + S_rem * (1 / S) = (ν i j + S_rem) / S - 1 := by
      field_simp [hν0, hS_pos.ne']; ring
    rw [add_assoc, h1, hS_eq, div_self hS_pos.ne']; ring
  rw [hderiv_val] at hrow_i
  have htotal := (hrow_i.add (hasDerivAt_const (ν i j)
    (∑ a ∈ Finset.univ.erase i, ∑ b : V,
      ν a b * (Real.log (∑ c : V, ν a c) - Real.log (ν a b))))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [add_zero] at htotal
  refine htotal.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  let μt : Matrix V V ℝ := Function.update ν i (Function.update (ν i) j t)
  have hself : μt i j = t := update_matrix_self ν i j t
  have hne : ∀ {a b : V}, a ≠ i ∨ b ≠ j → μt a b = ν a b := fun h ↦ update_matrix_ne ν h t
  have hrow : ∑ c : V, μt i c = t + S_rem := update_row_sum ν i j t
  change actionGraphEntropy μt =
    (t * (Real.log (t + S_rem) - Real.log t) +
      ∑ b ∈ Finset.univ.erase j, ν i b * (Real.log (t + S_rem) - Real.log (ν i b))) +
      ∑ a ∈ Finset.univ.erase i, ∑ b : V,
        ν a b * (Real.log (∑ c : V, ν a c) - Real.log (ν a b))
  rw [actionGraphEntropy_eq μt, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · rw [hrow, hself]
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [hrow, hne (Or.inr (Finset.mem_erase.mp hb).1)]
  · refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hai : a ≠ i := (Finset.mem_erase.mp ha).1
    have hrow_eq : ∑ c : V, μt a c = ∑ c : V, ν a c :=
      Finset.sum_congr rfl fun c _ ↦ hne (Or.inl hai)
    rw [hne (Or.inl hai), hrow_eq]

/-- Euler–Lagrange partial derivative of `actionFunctional P s ν ε η` with respect to entry
`ν_{ij}`. -/
theorem actionFunctional_hasDerivAt_entry
    {V : Type*} [Fintype V] [DecidableEq V]
    (P s ν : Matrix V V ℝ) (ε : ℝ) (η : V → ℝ)
    (hν : ∀ i j : V, 0 < ν i j) (i j : V) :
    HasDerivAt
      (fun t : ℝ ↦
        actionFunctional P s (Function.update ν i (Function.update (ν i) j t)) ε η)
      (Real.log (∑ k : V, ν i k) - Real.log (ν i j) + Real.log (P i j) +
        s i j + ε + η i - η j)
      (ν i j) := by
  have h1 := hasDerivAt_actionGraphEntropy_entry ν hν i j
  have hlin : ∀ (w : Matrix V V ℝ), HasDerivAt
      (fun t : ℝ ↦ ∑ a : V, ∑ b : V, w a b *
        Function.update ν i (Function.update (ν i) j t) a b)
      (w i j) (ν i j) := by
    intro w
    let C : ℝ := (∑ a : V, ∑ b : V, w a b * ν a b) - w i j * ν i j
    have heq : (fun t : ℝ ↦ ∑ a : V, ∑ b : V, w a b *
          Function.update ν i (Function.update (ν i) j t) a b) =
        fun t : ℝ ↦ C + w i j * t := by
      funext t
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hmid : ∑ b ∈ Finset.univ.erase j, w i b *
            Function.update ν i (Function.update (ν i) j t) i b =
          ∑ b ∈ Finset.univ.erase j, w i b * ν i b :=
        Finset.sum_congr rfl fun b hb ↦ by
          rw [update_matrix_ne ν (Or.inr (Finset.mem_erase.mp hb).1) t]
      have hrest : ∑ a ∈ Finset.univ.erase i, ∑ b : V, w a b *
            Function.update ν i (Function.update (ν i) j t) a b =
          ∑ a ∈ Finset.univ.erase i, ∑ b : V, w a b * ν a b :=
        Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b _ ↦ by
          rw [update_matrix_ne ν (Or.inl (Finset.mem_erase.mp ha).1) t]
      rw [hmid, hrest, update_matrix_self]
      dsimp only [C]
      have hfull := Finset.add_sum_erase Finset.univ (fun a : V ↦ ∑ b : V, w a b * ν a b)
        (Finset.mem_univ i)
      have hrow := Finset.add_sum_erase Finset.univ (fun b : V ↦ w i b * ν i b)
        (Finset.mem_univ j)
      linarith
    rw [heq]
    exact (((hasDerivAt_const (ν i j) C).add
      ((hasDerivAt_id' (ν i j)).const_mul (w i j))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ actionDynamicsEntropy P
      (Function.update ν i (Function.update (ν i) j t))) (Real.log (P i j)) (ν i j) :=
    hlin (Matrix.of fun a b ↦ Real.log (P a b))
  have h3 : HasDerivAt (fun t : ℝ ↦ actionTilting s
      (Function.update ν i (Function.update (ν i) j t))) (s i j) (ν i j) := hlin s
  have h4a : HasDerivAt (fun t : ℝ ↦ ε *
      ((∑ a : V, ∑ b : V, Function.update ν i (Function.update (ν i) j t) a b) - 1))
      ε (ν i j) := by
    have hsum_all : HasDerivAt
        (fun t : ℝ ↦ ∑ a : V, ∑ b : V, Function.update ν i (Function.update (ν i) j t) a b)
        1 (ν i j) := by
      simpa only [Matrix.of_apply, one_mul] using hlin (Matrix.of fun _ _ ↦ (1 : ℝ))
    exact ((hsum_all.sub_const 1).const_mul ε).congr_deriv (by simp)
  have h4b_out : HasDerivAt (fun t : ℝ ↦ ∑ a : V, η a *
      ∑ b : V, Function.update ν i (Function.update (ν i) j t) a b) (η i) (ν i j) := by
    simpa [Finset.mul_sum] using hlin (Matrix.of fun a _ ↦ η a)
  have h4b_in : HasDerivAt (fun t : ℝ ↦ ∑ a : V, η a *
      ∑ b : V, Function.update ν i (Function.update (ν i) j t) b a) (η j) (ν i j) := by
    have hswap : (fun t : ℝ ↦ ∑ a : V, η a *
          ∑ b : V, Function.update ν i (Function.update (ν i) j t) b a) =
        fun t : ℝ ↦ ∑ b : V, ∑ a : V, η a *
          Function.update ν i (Function.update (ν i) j t) b a := by
      funext t; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
    rw [hswap]; exact hlin (Matrix.of fun _ a ↦ η a)
  have h4 : HasDerivAt (fun t : ℝ ↦ actionConstraints
      (Function.update ν i (Function.update (ν i) j t)) ε η) (ε + η i - η j) (ν i j) := by
    have heq4 : (fun t : ℝ ↦ actionConstraints
          (Function.update ν i (Function.update (ν i) j t)) ε η) =
        fun t : ℝ ↦ ε * ((∑ a : V, ∑ b : V,
          Function.update ν i (Function.update (ν i) j t) a b) - 1) +
          ((∑ a : V, η a * ∑ b : V, Function.update ν i (Function.update (ν i) j t) a b) -
            (∑ a : V, η a * ∑ b : V, Function.update ν i (Function.update (ν i) j t) b a)) := by
      funext t
      let μt : Matrix V V ℝ := Function.update ν i (Function.update (ν i) j t)
      change actionConstraints μt ε η =
        ε * ((∑ a : V, ∑ b : V, μt a b) - 1) +
          ((∑ a : V, η a * ∑ b : V, μt a b) - (∑ a : V, η a * ∑ b : V, μt b a))
      rw [actionConstraints_eq μt]
      simp [mul_sub, Finset.sum_sub_distrib]
    rw [heq4, add_sub_assoc]
    exact (h4a.add (h4b_out.sub h4b_in)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact (((((h1.add h2).add h3).add h4).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring))

/-- Equivalence between vanishing of all Euler–Lagrange entry derivatives of `λ_N` and the
saddle-point characterization `IsSaddlePoint`. -/
theorem isSaddlePoint_iff_deriv_zero
    {V : Type*} [Fintype V] [DecidableEq V]
    (P s ν : Matrix V V ℝ) (ε : ℝ) (η : V → ℝ)
    (hP : ∀ i j : V, 0 < P i j) (hν : ∀ i j : V, 0 < ν i j)
    (hsum : ∑ i : V, ∑ j : V, ν i j = 1)
    (hbal : ∀ i : V, ∑ j : V, ν i j = ∑ j : V, ν j i) :
    (∀ i j : V,
      deriv (fun t : ℝ ↦
        actionFunctional P s (Function.update ν i (Function.update (ν i) j t)) ε η)
        (ν i j) = 0) ↔
      IsSaddlePoint P s ν ε η := by
  have hderiv : ∀ i j : V,
      deriv (fun t : ℝ ↦
        actionFunctional P s (Function.update ν i (Function.update (ν i) j t)) ε η)
        (ν i j) =
      Real.log (∑ k : V, ν i k) - Real.log (ν i j) + Real.log (P i j) +
        s i j + ε + η i - η j := fun i j ↦
    (actionFunctional_hasDerivAt_entry P s ν ε η hν i j).deriv
  simp_rw [hderiv, isSaddlePoint_iff]
  refine ⟨fun h ↦ ⟨hsum, hbal, hν, fun i j ↦ ?_⟩, fun h i j ↦ ?_⟩
  · have hij := h i j
    have hμ_pos : 0 < ∑ k : V, ν i k := Finset.sum_pos (fun k _ ↦ hν i k) ⟨j, Finset.mem_univ j⟩
    have hlog_eq : Real.log (ν i j) =
        Real.log (P i j) + s i j - η j + ε + η i + Real.log (∑ k : V, ν i k) := by linarith
    have hexp := congrArg Real.exp hlog_eq
    rw [Real.exp_log (hν i j)] at hexp
    rw [hexp, tiltedMatrix_apply]
    simp only [Real.exp_add, Real.exp_sub, Real.exp_log (hP i j), Real.exp_log hμ_pos,
      Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  · have hμ_pos : 0 < ∑ k : V, ν i k := Finset.sum_pos (fun k _ ↦ hν i k) ⟨j, Finset.mem_univ j⟩
    have hst := h.2.2.2 i j
    rw [tiltedMatrix_apply] at hst
    have h1 : 0 < P i j * Real.exp (s i j) := mul_pos (hP i j) (Real.exp_pos (s i j))
    have h2 : 0 < Real.exp (-η j) / (Real.exp (-ε) * Real.exp (-η i)) :=
      div_pos (Real.exp_pos (-η j)) (mul_pos (Real.exp_pos (-ε)) (Real.exp_pos (-η i)))
    have hlog := congrArg Real.log hst
    rw [Real.log_mul (mul_pos h1 h2).ne' hμ_pos.ne', Real.log_mul h1.ne' h2.ne',
      Real.log_mul (hP i j).ne' (Real.exp_pos (s i j)).ne',
      Real.log_div (Real.exp_pos (-η j)).ne'
        (mul_pos (Real.exp_pos (-ε)) (Real.exp_pos (-η i))).ne',
      Real.log_mul (Real.exp_pos (-ε)).ne' (Real.exp_pos (-η i)).ne',
      Real.log_exp, Real.log_exp, Real.log_exp, Real.log_exp] at hlog
    linarith

private lemma isIrreducible_of_entry_pos {V : Type*} {A : Matrix V V ℝ}
    (hA : ∀ i j : V, 0 < A i j) : A.IsIrreducible := by
  refine ⟨fun i j ↦ (hA i j).le, ?_⟩
  rw [Quiver.isSStronglyConnected_iff]
  intro i j
  let : Quiver V := A.toQuiver
  exact ⟨Quiver.Hom.toPath (⟨hA i j⟩ : i ⟶ j), by simp⟩

/-- Existence of a saddle point `(ν*, ε, η)` of `actionFunctional P s` for any positive matrix `P`,
realized via the Perron–Frobenius eigenvectors of `Π_s`. -/
theorem exists_isSaddlePoint_of_pos
    {V : Type*} [Fintype V] [Nonempty V] (P s : Matrix V V ℝ)
    (hP : ∀ i j : V, 0 < P i j) :
    ∃ (ν : Matrix V V ℝ) (ε : ℝ) (η : V → ℝ),
      IsSaddlePoint P s ν ε η ∧
      Real.exp (-ε) = (tiltedMatrix P s).perronRoot ∧
      actionFunctional P s ν ε η = Real.log (tiltedMatrix P s).perronRoot := by
  let A : Matrix V V ℝ := tiltedMatrix P s
  have hA_pos : ∀ i j : V, 0 < A i j := fun i j ↦ mul_pos (hP i j) (Real.exp_pos (s i j))
  obtain ⟨r, hr_pos, hr_eq, v, w, hv, hw, hAv, hAw, hwv⟩ :=
    (isIrreducible_of_entry_pos hA_pos).exists_normalized_perron_eigenvectors
  let ε : ℝ := -Real.log r
  let η : V → ℝ := fun i ↦ -Real.log (v i)
  let ν : Matrix V V ℝ := Matrix.of fun i j ↦ w i * A i j * v j / r
  have hexp_ε : Real.exp (-ε) = r := by simp [ε, Real.exp_log hr_pos]
  have hexp_η : ∀ i : V, Real.exp (-η i) = v i := fun i ↦ by simp [η, Real.exp_log (hv i)]
  have hrow_ν : ∀ i : V, ∑ j : V, ν i j = w i * v i := fun i ↦ by
    have hmul : ∑ j : V, A i j * v j = r * v i := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hAv i
    calc ∑ j : V, ν i j
        = (w i / r) * ∑ j : V, A i j * v j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp only [ν, Matrix.of_apply]; ring
      _ = (w i / r) * (r * v i) := by rw [hmul]
      _ = w i * v i := by field_simp [hr_pos.ne']
  have hcol_ν : ∀ i : V, ∑ j : V, ν j i = w i * v i := fun i ↦ by
    have hmul : ∑ j : V, A j i * w j = r * w i := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hAw i
    calc ∑ j : V, ν j i
        = (v i / r) * ∑ j : V, A j i * w j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp only [ν, Matrix.of_apply]; ring
      _ = (v i / r) * (r * w i) := by rw [hmul]
      _ = w i * v i := by field_simp [hr_pos.ne']
  have hsp : IsSaddlePoint P s ν ε η := by
    rw [isSaddlePoint_iff]
    refine ⟨?_, fun i ↦ (hrow_ν i).trans (hcol_ν i).symm,
      fun i j ↦ div_pos (mul_pos (mul_pos (hw i) (hA_pos i j)) (hv j)) hr_pos, fun i j ↦ ?_⟩
    · simp_rw [hrow_ν]; exact hwv
    · rw [hrow_ν i, hexp_ε, hexp_η i, hexp_η j]; simp only [ν, Matrix.of_apply, A]
      field_simp [hr_pos.ne', (hv i).ne']
  refine ⟨ν, ε, η, hsp, hexp_ε.trans hr_eq, ?_⟩
  rw [saddlePoint_action_eq_neg_eps hsp hP]
  dsimp only [ε]
  rw [neg_neg, ← hr_eq]

/-- Variational upper bound: for every balanced pair probability measure `ν`,
`∑_{i,j} s_{ij} ν_{ij} - H[ν] ≤ log ρ(Π_s)`. -/
theorem tilted_action_le_log_perronRoot
    {V : Type*} [Fintype V] [Nonempty V]
    (P s ν : Matrix V V ℝ) (hP : ∀ i j : V, 0 < P i j) (hν : IsBalancedPairProb ν) :
    (∑ i : V, ∑ j : V, s i j * ν i j) - rateFunctional P ν ≤
      Real.log (tiltedMatrix P s).perronRoot := by
  let A : Matrix V V ℝ := tiltedMatrix P s
  have hA_pos : ∀ i j : V, 0 < A i j := fun i j ↦ mul_pos (hP i j) (Real.exp_pos (s i j))
  obtain ⟨ρ, hρ_pos, hρ_eq, r, _, hr, _, hAr, _, _⟩ :=
    (isIrreducible_of_entry_pos hA_pos).exists_normalized_perron_eigenvectors
  let Q : Matrix V V ℝ := Matrix.of fun i j ↦ A i j * r j / (ρ * r i)
  have hQ_pos : ∀ i j : V, 0 < Q i j := fun i j ↦
    div_pos (mul_pos (hA_pos i j) (hr j)) (mul_pos hρ_pos (hr i))
  have hQ_stoch : ProbabilityTheory.IsStochasticMatrix Q := by
    rw [ProbabilityTheory.isStochasticMatrix_iff]
    refine ⟨fun i j ↦ (hQ_pos i j).le, fun i ↦ ?_⟩
    have hmul : ∑ j : V, A i j * r j = ρ * r i := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hAr i
    simp only [Q, Matrix.of_apply, ← Finset.sum_div]
    rw [hmul, div_self (mul_pos hρ_pos (hr i)).ne']
  have hsupp : ∀ i j : V, (∑ k : V, ν i k) * Q i j = 0 → ν i j = 0 := fun i j hij ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hν.nonneg i k).mp
      ((mul_eq_zero.mp hij).resolve_right (hQ_pos i j).ne') j (Finset.mem_univ j)
  have hnonneg : 0 ≤ rateFunctional Q ν := rateFunctional_nonneg hQ_stoch hν.nonneg hsupp
  have hident : rateFunctional Q ν =
      rateFunctional P ν - (∑ i : V, ∑ j : V, s i j * ν i j) + Real.log ρ := by
    have hterm : ∀ i j : V,
        ν i j * Real.log (ν i j / ((∑ k : V, ν i k) * Q i j)) =
          ν i j * Real.log (ν i j / ((∑ k : V, ν i k) * P i j)) - s i j * ν i j +
            ν i j * Real.log ρ + (ν i j * Real.log (r i) - ν i j * Real.log (r j)) := by
      intro i j
      by_cases hij0 : ν i j = 0
      · simp [hij0]
      · have hij_pos : 0 < ν i j := lt_of_le_of_ne (hν.nonneg i j) (Ne.symm hij0)
        have hμ_pos : 0 < ∑ k : V, ν i k := by
          linarith [Finset.single_le_sum (fun k _ ↦ hν.nonneg i k) (Finset.mem_univ j)]
        have h1 : 0 < ((∑ k : V, ν i k) * P i j) := mul_pos hμ_pos (hP i j)
        have h2 : 0 < Real.exp (s i j) * r j := mul_pos (Real.exp_pos (s i j)) (hr j)
        have h3 : 0 < ρ * r i := mul_pos hρ_pos (hr i)
        have hdiv_eq : ν i j / ((∑ k : V, ν i k) * Q i j) =
            (ν i j / ((∑ k : V, ν i k) * P i j)) * (ρ * r i) / (Real.exp (s i j) * r j) := by
          simp only [Q, Matrix.of_apply, A, tiltedMatrix_apply]
          field_simp [h1.ne', h2.ne', h3.ne']
        rw [hdiv_eq, Real.log_div (mul_pos (div_pos hij_pos h1) h3).ne' h2.ne',
          Real.log_mul (div_pos hij_pos h1).ne' h3.ne', Real.log_mul hρ_pos.ne' (hr i).ne',
          Real.log_mul (Real.exp_pos (s i j)).ne' (hr j).ne', Real.log_exp]
        ring
    rw [rateFunctional_def, rateFunctional_def]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hswap : ∑ i : V, ∑ j : V, ν i j * Real.log (r j) =
        ∑ i : V, ∑ j : V, ν i j * Real.log (r i) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← hν.globalBalance j]
    have hnorm_log : ∑ i : V, ∑ j : V, ν i j * Real.log ρ = Real.log ρ := by
      simp_rw [← Finset.sum_mul, hν.sum_eq_one, one_mul]
    rw [hnorm_log, hswap, sub_self, add_zero]
  rw [← hρ_eq]
  linarith

/-- Legendre–Fenchel duality identity: for any strictly positive balanced pair probability measure
`ν`, `sup_s (∑_{i,j} s_{ij} ν_{ij} - log ρ(Π_s)) = H[ν]`. -/
theorem legendreFenchel_sup_eq_rateFunctional
    {V : Type*} [Fintype V] [Nonempty V]
    (P ν : Matrix V V ℝ) (hP : ∀ i j : V, 0 < P i j)
    (hν : IsBalancedPairProb ν) (hν_pos : ∀ i j : V, 0 < ν i j) :
    (⨆ s : Matrix V V ℝ,
      (∑ i : V, ∑ j : V, s i j * ν i j) - Real.log (tiltedMatrix P s).perronRoot) =
      rateFunctional P ν := by
  have hub : ∀ s : Matrix V V ℝ,
      (∑ i : V, ∑ j : V, s i j * ν i j) - Real.log (tiltedMatrix P s).perronRoot ≤
        rateFunctional P ν := fun s ↦ by
    linarith [tilted_action_le_log_perronRoot P s ν hP hν]
  refine le_antisymm (ciSup_le hub) ?_
  let s_star : Matrix V V ℝ := Matrix.of fun i j ↦ Real.log (ν i j / ((∑ k : V, ν i k) * P i j))
  have hbdd : BddAbove (Set.range fun s : Matrix V V ℝ ↦
      (∑ i : V, ∑ j : V, s i j * ν i j) - Real.log (tiltedMatrix P s).perronRoot) :=
    ⟨rateFunctional P ν, fun _ ⟨s, hs⟩ ↦ hs ▸ hub s⟩
  have htilted_eq : tiltedMatrix P s_star = drivenMatrix ν := by
    ext i j
    have hμ_pos : 0 < ∑ k : V, ν i k := Finset.sum_pos (fun k _ ↦ hν_pos i k) Finset.univ_nonempty
    rw [tiltedMatrix_apply, drivenMatrix_apply]
    dsimp only [s_star, Matrix.of_apply]
    rw [Real.exp_log (div_pos (hν_pos i j) (mul_pos hμ_pos (hP i j)))]
    field_simp [(hP i j).ne', hμ_pos.ne']
  have hdriven_irr : (drivenMatrix ν).IsIrreducible := isIrreducible_of_entry_pos fun i j ↦ by
    rw [drivenMatrix_apply]
    exact div_pos (hν_pos i j) (Finset.sum_pos (fun k _ ↦ hν_pos i k) Finset.univ_nonempty)
  have hdriven_vec : drivenMatrix ν *ᵥ (fun _ : V ↦ (1 : ℝ)) =
      (1 : ℝ) • (fun _ : V ↦ (1 : ℝ)) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_one,
      drivenMatrix_apply, ← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun k _ ↦ hν_pos i k) Finset.univ_nonempty).ne'
  have hperron : (tiltedMatrix P s_star).perronRoot = 1 := by
    rw [htilted_eq]
    exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hdriven_irr zero_le_one
      (fun _ ↦ one_pos) hdriven_vec
  have heval : (∑ i : V, ∑ j : V, s_star i j * ν i j) -
      Real.log (tiltedMatrix P s_star).perronRoot = rateFunctional P ν := by
    rw [hperron, Real.log_one, sub_zero, rateFunctional_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [s_star, Matrix.of_apply]; ring
  rw [← heval]
  exact le_ciSup hbdd s_star

end AsymptoticsAndDuality

end

end Papers.arxiv_2201_00582
