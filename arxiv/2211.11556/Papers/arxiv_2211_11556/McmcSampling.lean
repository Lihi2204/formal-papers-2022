module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Vandenbroucque, Ezequiel Ignacio
   Rodríguez Chiacchio, Ewan Munro, "The Houdayer Algorithm: Overview, Extensions, and
   Applications", arXiv:2211.11556 (v1), https://arxiv.org/abs/2211.11556. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_11556.GeneticAlgorithm
public import Papers.arxiv_2211_11556.HoudayerDistributions
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import PaperLib.Probability.MarkovChain.FiniteMixing

import Mathlib.Tactic.FinCases

/-!
# Markov Chain Monte-Carlo Sampling and Houdayer Ergodicity

Formalization of the Boltzmann–Gibbs distribution, zero-temperature ground-state limit,
Metropolis–Hastings transition kernels, single-flip irreducibility, pair and multi-replica
Houdayer MCMC kernels, level-set non-irreducibility, combined single-flip + Houdayer primitivity
and total-variation ergodicity, and canonical bridges to `ProbabilityTheory.mhKernel`,
`IsStochasticMatrix`, `IsReversibleMeasure`, `IsStationaryMeasure`, and `Matrix.IsPrimitive` from
Section 5.1 of `arXiv:2211.11556v1`, proved in Lean with standard Lean axioms.

## Main declarations
- **Boltzmann–Gibbs & zero-temperature limit**: `boltzmannWeight`, `partitionFunction`,
  `boltzmannDist`, `isProbDist_boltzmannDist`, `boltzmannDist_eq_isingGibbsMeasure_real`,
  `sum_boltzmannDist_mul_eq_isingExpect`, `zeroTempDist`, `isProbDist_zeroTempDist`,
  `tendsto_boltzmannDist_atTop`.
- **Metropolis–Hastings & single-flip chain**: `mhAcceptance`,
  `mhAcceptance_boltzmannDist_of_symm`, `mhKernel`, `mhKernel_detailed_balance`,
  `sum_mul_mhKernel_eq`, `singleFlipProposal`, `mhKernel_boltzmannDist_singleFlip_pow_pos`,
  `exists_pow_mhKernel_singleFlip_pos`.
- **Pair & replica Houdayer MCMC**: `pairHamiltonian`, `pairBoltzmannDist`, `origClusterWeight`,
  `houdayerClusterKernel`, `houdayerClusterKernel_symm`,
  `mhAcceptance_pairBoltzmannDist_houdayerClusterKernel`, `houdayerClusterKernel_detailed_balance`,
  `pairHamiltonian_eq_of_houdayerClusterKernel_pow_ne_zero`, `houdayerClusterKernel_pow_diag_pair`,
  `pairSingleFlipMHKernel`, `combinedHoudayerMHKernel`, `combinedHoudayerMHKernel_pow_pos`,
  `exists_pow_combinedHoudayerMHKernel_pos`, `pairSingleFlip_pow_mul_houdayer_pos`,
  `replicaBoltzmannDist`, `replicaSingleFlipMHKernel`, `replicaHoudayerKernel`,
  `sum_replicaBoltzmannDist_mul_replicaHoudayerKernel`.
- **Canonical MH, Markov-chain, and ergodicity bridges**: `mhAcceptance_eq_mhAcceptProb_toReal`,
  `mhKernel_eq_probabilityTheory_mhKernel_real`, `isStochasticMatrix_mhKernel`,
  `isReversibleMeasure_mhKernel`, `isStationaryMeasure_mhKernel`,
  `isIrreducible_mhKernel_singleFlip`, `isPrimitive_mhKernel_singleFlip`,
  `not_isIrreducible_houdayerClusterKernel`, `isStochasticMatrix_combinedHoudayerMHKernel`,
  `isStationaryMeasure_combinedHoudayerMHKernel`, `isPrimitive_combinedHoudayerMHKernel`,
  `isIrreducible_combinedHoudayerMHKernel`, `isAperiodic_combinedHoudayerMHKernel`,
  `tendsto_maxTvDist_combinedHoudayerMHKernel`.

## Source correspondence
In `applications/improved_mcmc_sampling.tex` (Section 5.1,
`arXiv:2211.11556v1`): Eq. (12) `\label{equation:boltzmann_distribution}` (`boltzmannWeight`,
`partitionFunction`, `boltzmannDist`), Remark 5.1 (`zeroTempDist`, `tendsto_boltzmannDist_atTop`),
Eq. (13) `\label{equation:metropolis_acceptance}` (`mhAcceptance`, `mhKernel`,
`singleFlipProposal`, `mhKernel_boltzmannDist_singleFlip_pow_pos`), Section 5.1
(`\subsubsection{Sampling and Houdayer moves}`) & Remark 5.2 (`pairHamiltonian`,
`pairBoltzmannDist`, `houdayerClusterKernel`, `combinedHoudayerMHKernel`,
`tendsto_maxTvDist_combinedHoudayerMHKernel`, `replicaBoltzmannDist`,
`sum_replicaBoltzmannDist_mul_replicaHoudayerKernel`).
-/

public section

namespace Papers.arxiv_2211_11556

open Finset SimpleGraph MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### Boltzmann–Gibbs distribution and zero-temperature limit -/

section BoltzmannAndZeroTemp

variable {V : Type*} [Fintype V]

/-- Unnormalized Boltzmann–Gibbs weight $\exp(-\beta \mathcal{H}(\sigma(\omega)))$. -/
noncomputable def boltzmannWeight (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ)
    (ω : V → Bool) : ℝ := Real.exp (-β * graphHamiltonian G J h (spinReal ω))
/-- Definitional unfolding of `boltzmannWeight`. -/
theorem boltzmannWeight_def (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ)
    (ω : V → Bool) :
    boltzmannWeight G J h β ω = Real.exp (-β * graphHamiltonian G J h (spinReal ω)) := by rfl
/-- Every Boltzmann weight is strictly positive. -/
theorem boltzmannWeight_pos (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ)
    (ω : V → Bool) : 0 < boltzmannWeight G J h β ω := Real.exp_pos _
/-- At zero inverse temperature $\beta = 0$, every Boltzmann weight equals $1$. -/
@[simp, grind =] theorem boltzmannWeight_zero_beta (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (ω : V → Bool) : boltzmannWeight G J h 0 ω = 1 := by simp [boltzmannWeight_def]
/-- Bridge equating `boltzmannWeight` to `ProbabilityTheory.isingBoltzmannWeight`. -/
theorem boltzmannWeight_eq_isingBoltzmannWeight (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ)
    (β : ℝ) (ω : V → Bool) : boltzmannWeight G J h β ω =
      ProbabilityTheory.isingBoltzmannWeight β (adjCouplingMatrix G J) h ω := by
  rw [boltzmannWeight_def, graphHamiltonian_spinReal_eq_isingHamiltonian,
    ProbabilityTheory.isingBoltzmannWeight_def]

/-- Partition function $Z_\beta = \sum_{\omega \in \{0,1\}^V} \exp(-\beta \mathcal{H}(\omega))$. -/
noncomputable def partitionFunction (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ) :
    ℝ := let _ := Classical.decEq V; ∑ ω : V → Bool, boltzmannWeight G J h β ω
/-- Definitional unfolding of `partitionFunction`. -/
theorem partitionFunction_def [DecidableEq V] (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ)
    (β : ℝ) : partitionFunction G J h β = ∑ ω : V → Bool, boltzmannWeight G J h β ω := by
  dsimp only [partitionFunction]
  exact congrArg (fun inst ↦ @Finset.sum (V → Bool) ℝ _ (@Finset.univ _ inst) _)
    (Subsingleton.elim _ _)
/-- The partition function is strictly positive. -/
theorem partitionFunction_pos (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ) :
    0 < partitionFunction G J h β := by
  classical
  rw [partitionFunction_def]
  exact Finset.sum_pos (fun ω _ ↦ boltzmannWeight_pos G J h β ω) Finset.univ_nonempty
/-- At $\beta = 0$, the partition function equals $2^{|V|}$. -/
@[simp, grind =] theorem partitionFunction_zero_beta (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) : partitionFunction G J h 0 = (2 : ℝ) ^ Fintype.card V := by
  classical
  rw [partitionFunction_def]; simp
/-- Bridge equating `partitionFunction` to `ProbabilityTheory.isingPartition`. -/
theorem partitionFunction_eq_isingPartition (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ)
    (β : ℝ) : partitionFunction G J h β =
      ProbabilityTheory.isingPartition β (adjCouplingMatrix G J) h := by
  classical
  rw [partitionFunction_def, ProbabilityTheory.isingPartition_def]
  simp_rw [boltzmannWeight_eq_isingBoltzmannWeight]
  exact congrArg (fun inst ↦ @Finset.sum (V → Bool) ℝ _ (@Finset.univ _ inst) _)
    (Subsingleton.elim _ _)

/-- Normalized Boltzmann–Gibbs distribution $\mu_\beta(\omega) = e^{-\beta \mathcal{H}(\omega)} /
Z_\beta$. -/
noncomputable def boltzmannDist (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ)
    (ω : V → Bool) : ℝ := boltzmannWeight G J h β ω / partitionFunction G J h β
/-- Definitional unfolding of `boltzmannDist`. -/
theorem boltzmannDist_def (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ)
    (ω : V → Bool) :
    boltzmannDist G J h β ω = boltzmannWeight G J h β ω / partitionFunction G J h β := by rfl
/-- Every Boltzmann–Gibbs probability mass is strictly positive. -/
theorem boltzmannDist_pos (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ)
    (ω : V → Bool) : 0 < boltzmannDist G J h β ω :=
  div_pos (boltzmannWeight_pos G J h β ω) (partitionFunction_pos G J h β)
/-- Every Boltzmann–Gibbs probability mass is nonnegative. -/
theorem boltzmannDist_nonneg (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ)
    (ω : V → Bool) : 0 ≤ boltzmannDist G J h β ω := (boltzmannDist_pos G J h β ω).le
/-- The Boltzmann–Gibbs weights sum to $1$. -/
theorem sum_boltzmannDist_eq_one [DecidableEq V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (β : ℝ) : ∑ ω : V → Bool, boltzmannDist G J h β ω = 1 := by
  simp_rw [boltzmannDist_def, ← Finset.sum_div, ← partitionFunction_def]
  exact div_self (partitionFunction_pos G J h β).ne'
/-- `boltzmannDist G J h β` is a probability distribution on `V → Bool`. -/
theorem isProbDist_boltzmannDist [DecidableEq V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (β : ℝ) : ProbabilityTheory.IsProbDist (boltzmannDist G J h β) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨boltzmannDist_nonneg G J h β, sum_boltzmannDist_eq_one G J h β⟩
/-- At $\beta = 0$, `boltzmannDist` equals the uniform weight $2^{-|V|}$. -/
@[simp, grind =] theorem boltzmannDist_zero_beta (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (ω : V → Bool) : boltzmannDist G J h 0 ω = 1 / (2 : ℝ) ^ Fintype.card V := by
  rw [boltzmannDist_def, boltzmannWeight_zero_beta, partitionFunction_zero_beta]
/-- Bridge between `boltzmannDist` and singleton masses of `ProbabilityTheory.isingGibbsMeasure`. -/
theorem boltzmannDist_eq_isingGibbsMeasure_real (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ)
    (β : ℝ) (ω : V → Bool) : boltzmannDist G J h β ω =
      (ProbabilityTheory.isingGibbsMeasure β (adjCouplingMatrix G J) h).real {ω} := by
  rw [boltzmannDist_def, boltzmannWeight_eq_isingBoltzmannWeight,
    partitionFunction_eq_isingPartition, ProbabilityTheory.isingGibbsMeasure_real_singleton]
/-- Bridge between finite expectation under `boltzmannDist` and `ProbabilityTheory.isingExpect`. -/
theorem sum_boltzmannDist_mul_eq_isingExpect [DecidableEq V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (β : ℝ) (f : (V → Bool) → ℝ) :
    ∑ ω : V → Bool, boltzmannDist G J h β ω * f ω =
      ProbabilityTheory.isingExpect β (adjCouplingMatrix G J) h f := by
  rw [ProbabilityTheory.isingExpect_eq_sum]
  simp_rw [boltzmannDist_def, div_mul_eq_mul_div, ← Finset.sum_div,
    boltzmannWeight_eq_isingBoltzmannWeight, partitionFunction_eq_isingPartition]
  exact congrArg (· / _) (congrArg (fun inst ↦ @Finset.sum (V → Bool) ℝ _ (@Finset.univ _ inst) _)
    (Subsingleton.elim _ _))

/-- Uniform probability distribution $\mu_\infty$ over `groundStates G J h`. -/
noncomputable def zeroTempDist [DecidableEq V] (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ)
    (ω : V → Bool) : ℝ :=
  if ω ∈ groundStates G J h then 1 / ((groundStates G J h).card : ℝ) else 0
/-- Definitional unfolding of `zeroTempDist`. -/
theorem zeroTempDist_def [DecidableEq V] (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ)
    (ω : V → Bool) : zeroTempDist G J h ω =
      if ω ∈ groundStates G J h then 1 / ((groundStates G J h).card : ℝ) else 0 := by rfl
/-- Evaluation of `zeroTempDist` on a ground state. -/
@[simp, grind =] theorem zeroTempDist_of_mem [DecidableEq V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) {ω : V → Bool} (hω : ω ∈ groundStates G J h) :
    zeroTempDist G J h ω = 1 / ((groundStates G J h).card : ℝ) := by
  rw [zeroTempDist_def, ite_eq_left_iff.mpr fun hn ↦ absurd hω hn]
/-- `zeroTempDist` vanishes outside `groundStates G J h`. -/
@[simp, grind =] theorem zeroTempDist_of_notMem [DecidableEq V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) {ω : V → Bool} (hω : ω ∉ groundStates G J h) :
    zeroTempDist G J h ω = 0 := by
  rw [zeroTempDist_def, ite_eq_right_iff.mpr fun hm ↦ absurd hm hω]
/-- `zeroTempDist G J h` is a probability distribution on `V → Bool`. -/
theorem isProbDist_zeroTempDist [DecidableEq V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) : ProbabilityTheory.IsProbDist (zeroTempDist G J h) := by
  refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun ω ↦ by rw [zeroTempDist_def]; split_ifs <;>
    positivity, ?_⟩
  simp_rw [zeroTempDist_def, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  exact mul_one_div_cancel
    (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (groundStates_nonempty G J h)).ne')

private lemma tendsto_sum_finset {α : Type*} {s : Finset α} {f : α → ℝ → ℝ} {l : α → ℝ}
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds (l a))) :
    Filter.Tendsto (fun x : ℝ ↦ ∑ a ∈ s, f a x) Filter.atTop (nhds (∑ a ∈ s, l a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Zero-temperature convergence: as $\beta \to +\infty$, `boltzmannDist G J h β ω` converges to
`zeroTempDist G J h ω`. -/
theorem tendsto_boltzmannDist_atTop [DecidableEq V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (ω : V → Bool) :
    Filter.Tendsto (fun β : ℝ ↦ boltzmannDist G J h β ω) Filter.atTop
      (nhds (zeroTempDist G J h ω)) := by
  let g : (V → Bool) → ℝ → ℝ := fun η β ↦
    Real.exp (-β * (graphHamiltonian G J h (spinReal η) - groundEnergy G J h))
  have hg_lim : ∀ η : V → Bool, Filter.Tendsto (g η) Filter.atTop
      (nhds (if η ∈ groundStates G J h then (1 : ℝ) else 0)) := fun η ↦ by
    by_cases hη : η ∈ groundStates G J h
    · simp only [hη, ↓reduceIte, g, (mem_groundStates_iff G J h η).mp hη, sub_self, mul_zero,
        Real.exp_zero, tendsto_const_nhds]
    · simp only [hη, ↓reduceIte]
      have hpos : 0 < graphHamiltonian G J h (spinReal η) - groundEnergy G J h :=
        sub_pos.mpr (lt_of_le_of_ne (groundEnergy_le G J h η)
          (fun heq ↦ hη ((mem_groundStates_iff G J h η).mpr heq.symm)))
      exact Real.tendsto_exp_atBot.comp ((Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.atTop_mul_const hpos Filter.tendsto_id)).congr fun β ↦ by simp [neg_mul])
  have hcard : (∑ η : V → Bool, if η ∈ groundStates G J h then (1 : ℝ) else 0) =
      ((groundStates G J h).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hsum_lim := hcard ▸ tendsto_sum_finset fun η (_ : η ∈ Finset.univ) ↦ hg_lim η
  have hcard_ne : ((groundStates G J h).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (groundStates_nonempty G J h)).ne'
  have htarget : (if ω ∈ groundStates G J h then (1 : ℝ) else 0) /
      ((groundStates G J h).card : ℝ) = zeroTempDist G J h ω := by
    rw [zeroTempDist_def]; split_ifs <;> simp
  have hdiv : Filter.Tendsto (fun β : ℝ ↦ g ω β / ∑ η : V → Bool, g η β) Filter.atTop
      (nhds (zeroTempDist G J h ω)) := htarget ▸ (hg_lim ω).div hsum_lim hcard_ne
  refine hdiv.congr fun β ↦ ?_
  symm; rw [boltzmannDist_def, partitionFunction_def,
    ← mul_div_mul_right _ _ (Real.exp_ne_zero (β * groundEnergy G J h)), Finset.sum_mul]
  have hexp : ∀ η, boltzmannWeight G J h β η * Real.exp (β * groundEnergy G J h) = g η β :=
    fun η ↦ by rw [boltzmannWeight_def, ← Real.exp_add]; dsimp only [g]; congr 1; ring
  simp_rw [hexp]

end BoltzmannAndZeroTemp

/-! ### Metropolis–Hastings kernel, detailed balance, and single-flip irreducibility -/

section MetropolisHastings

/-- Metropolis–Hastings acceptance probability $\min(1, \pi(y) Q(y,x) / (\pi(x) Q(x,y)))$. -/
noncomputable def mhAcceptance {X : Type*} (π : X → ℝ) (Q : X → X → ℝ) (x y : X) : ℝ :=
  let _ := Classical.propDecidable (π x * Q x y = 0)
  if π x * Q x y = 0 then 1 else min 1 ((π y * Q y x) / (π x * Q x y))
/-- Definitional unfolding of `mhAcceptance`. -/
theorem mhAcceptance_def {X : Type*} (π : X → ℝ) (Q : X → X → ℝ) (x y : X)
    [Decidable (π x * Q x y = 0)] : mhAcceptance π Q x y =
      if π x * Q x y = 0 then 1 else min 1 ((π y * Q y x) / (π x * Q x y)) := by
  dsimp only [mhAcceptance]
  exact congrArg (fun inst ↦ @ite ℝ _ inst 1 _) (Subsingleton.elim _ _)
/-- Self-proposals have acceptance probability $1$. -/
@[simp, grind =] theorem mhAcceptance_self {X : Type*} (π : X → ℝ) (Q : X → X → ℝ) (x : X) :
    mhAcceptance π Q x x = 1 := by
  classical rw [mhAcceptance_def]; split_ifs with h0 <;> [rfl; rw [div_self h0, min_self]]
/-- Whenever `π` and `Q` are nonnegative, `mhAcceptance π Q x y ∈ [0, 1]`. -/
theorem mhAcceptance_mem_Icc {X : Type*} {π : X → ℝ} {Q : X → X → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hQ : ∀ x y, 0 ≤ Q x y) (x y : X) :
    mhAcceptance π Q x y ∈ Set.Icc 0 1 := by
  classical rw [mhAcceptance_def]; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_min zero_le_one (div_nonneg (mul_nonneg (hπ y) (hQ y x))
      (mul_nonneg (hπ x) (hQ x y))), min_le_left 1 _⟩

private lemma mul_mhAcceptance_eq_min {X : Type*} {π : X → ℝ} {Q : X → X → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hQ : ∀ x y, 0 ≤ Q x y) (x y : X) :
    π x * Q x y * mhAcceptance π Q x y = min (π x * Q x y) (π y * Q y x) := by
  classical rw [mhAcceptance_def]; split_ifs with h0
  · rw [h0, mul_one, eq_comm, min_eq_left (mul_nonneg (hπ y) (hQ y x))]
  · rw [mul_min_of_nonneg _ _ (mul_nonneg (hπ x) (hQ x y)), mul_one, mul_div_cancel₀ _ h0]

/-- Symmetric-proposal Metropolis acceptance formula for `boltzmannDist`. -/
theorem mhAcceptance_boltzmannDist_of_symm {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ) {Q : (V → Bool) → (V → Bool) → ℝ}
    {ω τ : V → Bool} (hsymm : Q ω τ = Q τ ω) (hQpos : 0 < Q ω τ) :
    mhAcceptance (boltzmannDist G J h β) Q ω τ =
      min 1 (Real.exp (-β * (graphHamiltonian G J h (spinReal τ) -
        graphHamiltonian G J h (spinReal ω)))) := by
  classical
  have hden : 0 < boltzmannDist G J h β ω * Q ω τ := mul_pos (boltzmannDist_pos G J h β ω) hQpos
  rw [mhAcceptance_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hden.ne', ← hsymm,
    mul_div_mul_right _ _ hQpos.ne', boltzmannDist_def, boltzmannDist_def,
    div_div_div_cancel_right₀ (partitionFunction_pos G J h β).ne', boltzmannWeight_def,
    boltzmannWeight_def, ← Real.exp_sub]
  congr 2; ring

/-- Metropolis–Hastings Markov transition kernel on a finite state space `X`. -/
noncomputable def mhKernel {X : Type*} [Fintype X] (π : X → ℝ) (Q : X → X → ℝ) (x y : X) : ℝ :=
  let _ := Classical.decEq X
  if x = y then Q x x + ∑ z ∈ Finset.univ.erase x, Q x z * (1 - mhAcceptance π Q x z)
  else Q x y * mhAcceptance π Q x y
/-- Definitional unfolding of `mhKernel`. -/
theorem mhKernel_def {X : Type*} [Fintype X] [DecidableEq X] (π : X → ℝ) (Q : X → X → ℝ)
    (x y : X) : mhKernel π Q x y =
      if x = y then Q x x + ∑ z ∈ Finset.univ.erase x, Q x z * (1 - mhAcceptance π Q x z)
      else Q x y * mhAcceptance π Q x y := by
  classical dsimp only [mhKernel]; split_ifs with hxy <;> [ (subst hxy; congr 2; ext z; simp); rfl ]
/-- Off-diagonal evaluation of `mhKernel`. -/
theorem mhKernel_of_ne {X : Type*} [Fintype X] (π : X → ℝ) (Q : X → X → ℝ) {x y : X}
    (hxy : x ≠ y) : mhKernel π Q x y = Q x y * mhAcceptance π Q x y := by
  classical rw [mhKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
/-- Diagonal evaluation of `mhKernel`. -/
theorem mhKernel_diag {X : Type*} [Fintype X] [DecidableEq X] (π : X → ℝ) (Q : X → X → ℝ)
    (x : X) :
    mhKernel π Q x x = Q x x + ∑ z ∈ Finset.univ.erase x, Q x z * (1 - mhAcceptance π Q x z) := by
  rw [mhKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
/-- Nonnegativity of `mhKernel π Q` when `π` and `Q` are nonnegative. -/
theorem mhKernel_nonneg {X : Type*} [Fintype X] {π : X → ℝ} {Q : X → X → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hQ : ∀ x y, 0 ≤ Q x y) (x y : X) : 0 ≤ mhKernel π Q x y := by
  classical rw [mhKernel_def]; split_ifs
  · exact add_nonneg (hQ x x) (Finset.sum_nonneg fun z _ ↦
      mul_nonneg (hQ x z) (sub_nonneg.mpr (mhAcceptance_mem_Icc hπ hQ x z).2))
  · exact mul_nonneg (hQ x y) (mhAcceptance_mem_Icc hπ hQ x y).1
/-- Row stochasticity of `mhKernel π Q` whenever `Q` has unit row sums. -/
theorem sum_mhKernel_eq_one {X : Type*} [Fintype X] (π : X → ℝ) {Q : X → X → ℝ}
    (hQ_sum : ∀ x, ∑ y : X, Q x y = 1) (x : X) : ∑ y : X, mhKernel π Q x y = 1 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ (fun y ↦ mhKernel π Q x y) (Finset.mem_univ x),
    mhKernel_diag, Finset.sum_congr rfl fun y hy ↦
      mhKernel_of_ne π Q (Finset.ne_of_mem_erase hy).symm, add_assoc, ← Finset.sum_add_distrib]
  have hsum : ∑ z ∈ Finset.univ.erase x,
      (Q x z * (1 - mhAcceptance π Q x z) + Q x z * mhAcceptance π Q x z) =
      ∑ z ∈ Finset.univ.erase x, Q x z := Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, Finset.add_sum_erase Finset.univ (Q x) (Finset.mem_univ x), hQ_sum x]
/-- Detailed balance (reversibility) of `mhKernel π Q` with respect to `π`. -/
theorem mhKernel_detailed_balance {X : Type*} [Fintype X] {π : X → ℝ} {Q : X → X → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hQ : ∀ x y, 0 ≤ Q x y) (x y : X) :
    π x * mhKernel π Q x y = π y * mhKernel π Q y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [mhKernel_of_ne π Q hxy, mhKernel_of_ne π Q (Ne.symm hxy), ← mul_assoc, ← mul_assoc,
      mul_mhAcceptance_eq_min hπ hQ x y, mul_mhAcceptance_eq_min hπ hQ y x, min_comm]
/-- Stationarity of `π` under `mhKernel π Q`. -/
theorem sum_mul_mhKernel_eq {X : Type*} [Fintype X] {π : X → ℝ} {Q : X → X → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hQ : ∀ x y, 0 ≤ Q x y) (hQ_sum : ∀ x, ∑ y : X, Q x y = 1) (y : X) :
    ∑ x : X, π x * mhKernel π Q x y = π y := by
  simp_rw [mhKernel_detailed_balance hπ hQ _ y, ← Finset.mul_sum, sum_mhKernel_eq_one π hQ_sum y,
    mul_one]

/-- Uniform single-site spin-flip proposal kernel on `V → Bool`. -/
noncomputable def singleFlipProposal (V : Type*) [Fintype V] (ω τ : V → Bool) : ℝ :=
  let _ := Classical.decEq (V → Bool)
  if τ ∈ singleSiteMutate ω then 1 / (Fintype.card V : ℝ) else 0
/-- Definitional unfolding of `singleFlipProposal`. -/
theorem singleFlipProposal_def (V : Type*) [Fintype V] [DecidableEq (V → Bool)]
    (ω τ : V → Bool) : singleFlipProposal V ω τ =
      if τ ∈ singleSiteMutate ω then 1 / (Fintype.card V : ℝ) else 0 := by
  dsimp only [singleFlipProposal]
  exact congrArg (fun inst ↦ @ite ℝ _ (@Finset.decidableMem _ inst τ _) _ 0) (Subsingleton.elim _ _)
/-- Evaluation of `singleFlipProposal` on a single-flip neighbor. -/
@[simp, grind =] theorem singleFlipProposal_of_mem {V : Type*} [Fintype V] {ω τ : V → Bool}
    (hτ : τ ∈ singleSiteMutate ω) : singleFlipProposal V ω τ = 1 / (Fintype.card V : ℝ) := by
  classical rw [singleFlipProposal_def, ite_eq_left_iff.mpr fun h ↦ absurd hτ h]
/-- `singleFlipProposal` vanishes on non-neighbors. -/
@[simp, grind =] theorem singleFlipProposal_of_notMem {V : Type*} [Fintype V] {ω τ : V → Bool}
    (hτ : τ ∉ singleSiteMutate ω) : singleFlipProposal V ω τ = 0 := by
  classical rw [singleFlipProposal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hτ]
/-- Nonnegativity of `singleFlipProposal`. -/
theorem singleFlipProposal_nonneg (V : Type*) [Fintype V] (ω τ : V → Bool) :
    0 ≤ singleFlipProposal V ω τ := by
  classical rw [singleFlipProposal_def]; split_ifs <;> positivity

private lemma mem_singleSiteMutate_comm {V : Type*} [Fintype V] (ω τ : V → Bool) :
    τ ∈ singleSiteMutate ω ↔ ω ∈ singleSiteMutate τ := by
  classical simp only [mem_singleSiteMutate_iff]
  refine ⟨?_, ?_⟩ <;> rintro ⟨i, rfl⟩ <;> refine ⟨i, funext fun j ↦ ?_⟩ <;>
    by_cases hji : j = i <;> simp [hji]

/-- Symmetry of `singleFlipProposal`. -/
theorem singleFlipProposal_symm (V : Type*) [Fintype V] (ω τ : V → Bool) :
    singleFlipProposal V ω τ = singleFlipProposal V τ ω := by
  classical simp only [singleFlipProposal_def, mem_singleSiteMutate_comm ω τ]
/-- Row-sum normalization of `singleFlipProposal` when `V` is nonempty. -/
theorem sum_singleFlipProposal_eq_one (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]
    (ω : V → Bool) : ∑ τ : V → Bool, singleFlipProposal V ω τ = 1 := by
  simp_rw [singleFlipProposal_def, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, card_singleSiteMutate, nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Strict single-step positivity of the Boltzmann single-flip MH kernel along every hypercube
edge `τ ∈ singleSiteMutate ω`. -/
theorem mhKernel_boltzmannDist_singleFlip_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ) {ω τ : V → Bool}
    (hτ : τ ∈ singleSiteMutate ω) :
    0 < mhKernel (boltzmannDist G J h β) (singleFlipProposal V) ω τ := by
  have hne : ω ≠ τ := fun heq ↦ by
    have hd := hammingDistance_singleSiteMutate hτ
    rw [← heq, hammingDistance_self] at hd; exact zero_ne_one hd
  obtain ⟨i₀, _⟩ := (mem_singleSiteMutate_iff ω τ).mp hτ
  have _ : Nonempty V := ⟨i₀⟩
  have hQpos : 0 < singleFlipProposal V ω τ := by rw [singleFlipProposal_of_mem hτ]; positivity
  rw [mhKernel_of_ne _ _ hne,
    mhAcceptance_boltzmannDist_of_symm G J h β (singleFlipProposal_symm V ω τ) hQpos]
  exact mul_pos hQpos (lt_min zero_lt_one (Real.exp_pos _))

private lemma matrix_pow_nonneg {X : Type*} [Fintype X] [DecidableEq X] {M : Matrix X X ℝ}
    (hM : ∀ x y, 0 ≤ M x y) : ∀ (n : ℕ) (x y : X), 0 ≤ (M ^ n) x y
  | 0, x, y => by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | n + 1, x, y => by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (matrix_pow_nonneg hM n x z) (hM z y)
private lemma matrix_pow_add_pos {X : Type*} [Fintype X] [DecidableEq X] {M : Matrix X X ℝ}
    (hM : ∀ x y, 0 ≤ M x y) {a b : ℕ} {x y z : X} (ha : 0 < (M ^ a) x y)
    (hb : 0 < (M ^ b) y z) : 0 < (M ^ (a + b)) x z := by
  rw [pow_add, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos ha hb) (Finset.single_le_sum (fun u _ ↦
    mul_nonneg (matrix_pow_nonneg hM a x u) (matrix_pow_nonneg hM b u z)) (Finset.mem_univ y))
private lemma exists_singleFlip_step_closer {V : Type*} [Fintype V]
    {x τ : V → Bool} {k : ℕ} (hx : hammingDistance x τ = k + 1) :
    ∃ x' ∈ singleSiteMutate x, hammingDistance x' τ = k := by
  classical
  have hpos : 0 < (Finset.univ.filter (fun i : V ↦ x i ≠ τ i)).card := by
    rw [← hammingDistance_def, hx]; exact Nat.succ_pos k
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  have hxi : x i ≠ τ i := (Finset.mem_filter.mp hi).2
  let x' : V → Bool := Function.update x i (!x i)
  refine ⟨x', (mem_singleSiteMutate_iff x x').mpr ⟨i, rfl⟩, ?_⟩
  have hfilt : Finset.univ.filter (fun j : V ↦ x j ≠ τ j) =
      insert i (Finset.univ.filter (fun j : V ↦ x' j ≠ τ j)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hji : j = i <;> [ (subst hji; simp [hxi]); simp [x', hji] ]
  have hi_not : i ∉ Finset.univ.filter (fun j : V ↦ x' j ≠ τ j) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, x', Function.update_self]
    cases hx_val : x i <;> cases hτ_val : τ i <;> simp_all
  have hcard := congrArg Finset.card hfilt
  rw [Finset.card_insert_of_notMem hi_not, ← hammingDistance_def, ← hammingDistance_def,
    hx] at hcard
  omega
/-- Multi-step positivity of the Boltzmann single-flip MH kernel in `hammingDistance ω τ` steps. -/
theorem mhKernel_boltzmannDist_singleFlip_pow_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ) (ω τ : V → Bool) :
    0 < (Matrix.of (mhKernel (boltzmannDist G J h β) (singleFlipProposal V)) ^
      hammingDistance ω τ) ω τ := by
  set M := Matrix.of (mhKernel (boltzmannDist G J h β) (singleFlipProposal V))
  have hM_nn : ∀ x y, 0 ≤ M x y := fun x y ↦
    mhKernel_nonneg (boltzmannDist_nonneg G J h β) (singleFlipProposal_nonneg V) x y
  suffices ∀ d : ℕ, ∀ x : V → Bool, hammingDistance x τ = d → 0 < (M ^ d) x τ from
    this (hammingDistance ω τ) ω rfl
  intro d; induction d with
  | zero => intro x hx; rw [(hammingDistance_eq_zero_iff x τ).mp hx, pow_zero, Matrix.one_apply_eq]
            exact zero_lt_one
  | succ k ih =>
      intro x hx; obtain ⟨x', hx'm, hx'd⟩ := exists_singleFlip_step_closer hx
      simpa only [Nat.add_comm k 1, pow_one] using matrix_pow_add_pos hM_nn
        (by simpa [M] using mhKernel_boltzmannDist_singleFlip_pos G J h β hx'm) (ih x' hx'd)
/-- Irreducibility of the Boltzmann single-flip MH chain on `V → Bool`. -/
theorem exists_pow_mhKernel_singleFlip_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ) (ω τ : V → Bool) :
    ∃ n : ℕ, 0 < (Matrix.of (mhKernel (boltzmannDist G J h β) (singleFlipProposal V)) ^ n) ω τ :=
  ⟨hammingDistance ω τ, mhKernel_boltzmannDist_singleFlip_pow_pos G J h β ω τ⟩
private lemma mhKernel_singleFlip_prim_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {J : Sym2 V → ℝ} {h : V → ℝ} {β : ℝ} (hβ : 0 < β)
    (hH : ∃ ω₁ ω₂ : V → Bool,
      graphHamiltonian G J h (spinReal ω₁) ≠ graphHamiltonian G J h (spinReal ω₂))
    {m : ℕ} (hm : 2 * Fintype.card V ≤ m) (ω τ : V → Bool) :
    0 < (Matrix.of (mhKernel (boltzmannDist G J h β) (singleFlipProposal V)) ^ m) ω τ := by
  have hex_edge : ∃ ω₀ τ₀ : V → Bool, τ₀ ∈ singleSiteMutate ω₀ ∧
      graphHamiltonian G J h (spinReal ω₀) < graphHamiltonian G J h (spinReal τ₀) := by
    by_contra hno; push Not at hno; obtain ⟨ω₁, ω₂, hne⟩ := hH
    have heq_edge : ∀ x y, y ∈ singleSiteMutate x →
        graphHamiltonian G J h (spinReal x) = graphHamiltonian G J h (spinReal y) := fun x y hxy ↦
      le_antisymm (hno y x ((mem_singleSiteMutate_comm x y).mp hxy)) (hno x y hxy)
    suffices ∀ d : ℕ, ∀ x, hammingDistance x ω₂ = d →
        graphHamiltonian G J h (spinReal x) = graphHamiltonian G J h (spinReal ω₂) from
      hne (this (hammingDistance ω₁ ω₂) ω₁ rfl)
    intro d; induction d with
    | zero => intro x hx; rw [(hammingDistance_eq_zero_iff x ω₂).mp hx]
    | succ k ih =>
        intro x hx; obtain ⟨x', hx'm, hx'd⟩ := exists_singleFlip_step_closer hx
        exact (heq_edge x x' hx'm).trans (ih x' hx'd)
  obtain ⟨ω₀, τ₀, hτ₀, hlt⟩ := hex_edge
  set M := Matrix.of (mhKernel (boltzmannDist G J h β) (singleFlipProposal V))
  have hM_nn : ∀ x y, 0 ≤ M x y := fun x y ↦
    mhKernel_nonneg (boltzmannDist_nonneg G J h β) (singleFlipProposal_nonneg V) x y
  have hself : 0 < M ω₀ ω₀ := by
    obtain ⟨i₀, _⟩ := (mem_singleSiteMutate_iff ω₀ τ₀).mp hτ₀
    have _ : Nonempty V := ⟨i₀⟩
    have hne : τ₀ ≠ ω₀ := fun heq ↦ hlt.ne (congrArg (graphHamiltonian G J h ∘ spinReal) heq.symm)
    have hQpos : 0 < singleFlipProposal V ω₀ τ₀ := by rw [singleFlipProposal_of_mem hτ₀]; positivity
    have hA_lt : mhAcceptance (boltzmannDist G J h β) (singleFlipProposal V) ω₀ τ₀ < 1 := by
      rw [mhAcceptance_boltzmannDist_of_symm G J h β (singleFlipProposal_symm V ω₀ τ₀) hQpos]
      exact min_lt_iff.mpr (Or.inr (Real.exp_lt_one_iff.mpr (by nlinarith [sub_pos.mpr hlt])))
    change 0 < mhKernel (boltzmannDist G J h β) (singleFlipProposal V) ω₀ ω₀; rw [mhKernel_diag]
    exact add_pos_of_nonneg_of_pos (singleFlipProposal_nonneg V ω₀ ω₀)
      (lt_of_lt_of_le (mul_pos hQpos (sub_pos.mpr hA_lt)) (Finset.single_le_sum (fun z _ ↦
        mul_nonneg (singleFlipProposal_nonneg V ω₀ z) (sub_nonneg.mpr
          (mhAcceptance_mem_Icc (boltzmannDist_nonneg G J h β)
            (singleFlipProposal_nonneg V) ω₀ z).2))
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)))
  have hself1 : 0 < (M ^ 1) ω₀ ω₀ := by rw [pow_one]; exact hself
  have hself_pow : ∀ r : ℕ, 0 < (M ^ r) ω₀ ω₀ := fun r ↦ by
    induction r with | zero => simp | succ r ih => exact matrix_pow_add_pos hM_nn ih hself1
  have hd1 := hammingDistance_le_card ω ω₀; have hd2 := hammingDistance_le_card ω₀ τ
  have hsplit : m = hammingDistance ω ω₀ + (m - hammingDistance ω ω₀ - hammingDistance ω₀ τ) +
      hammingDistance ω₀ τ := by omega
  rw [hsplit]
  exact matrix_pow_add_pos hM_nn (matrix_pow_add_pos hM_nn
    (mhKernel_boltzmannDist_singleFlip_pow_pos G J h β ω ω₀) (hself_pow _))
    (mhKernel_boltzmannDist_singleFlip_pow_pos G J h β ω₀ τ)
end MetropolisHastings

/-! ### Pair & multi-replica Houdayer MCMC kernels and combined ergodicity -/

section PairAndReplicaHoudayerMCMC
variable {V : Type*} [Fintype V]
/-- Total Hamiltonian $\mathcal{H}^{\mathrm{pairs}}(p) = \mathcal{H}(p_1) + \mathcal{H}(p_2)$. -/
noncomputable def pairHamiltonian (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ)
    (p : (V → Bool) × (V → Bool)) : ℝ :=
  graphHamiltonian G J h (spinReal p.1) + graphHamiltonian G J h (spinReal p.2)
/-- Definitional unfolding of `pairHamiltonian`. -/
theorem pairHamiltonian_def (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ)
    (p : (V → Bool) × (V → Bool)) : pairHamiltonian G J h p =
      graphHamiltonian G J h (spinReal p.1) + graphHamiltonian G J h (spinReal p.2) := by rfl
/-- Joint Boltzmann–Gibbs distribution $\mu_\beta^{\mathrm{pairs}}(p) = \mu_\beta(p_1)
\mu_\beta(p_2)$ on independent configuration pairs. -/
noncomputable def pairBoltzmannDist (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ)
    (p : (V → Bool) × (V → Bool)) : ℝ := boltzmannDist G J h β p.1 * boltzmannDist G J h β p.2
/-- Definitional unfolding of `pairBoltzmannDist`. -/
theorem pairBoltzmannDist_def (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ)
    (p : (V → Bool) × (V → Bool)) :
    pairBoltzmannDist G J h β p = boltzmannDist G J h β p.1 * boltzmannDist G J h β p.2 := by rfl
/-- Exponential ratio form $\exp(-\beta \mathcal{H}^{\mathrm{pairs}}(p)) / Z_\beta^2$. -/
theorem pairBoltzmannDist_eq_exp_div_sq (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ)
    (p : (V → Bool) × (V → Bool)) : pairBoltzmannDist G J h β p =
      Real.exp (-β * pairHamiltonian G J h p) / (partitionFunction G J h β) ^ 2 := by
  rw [pairBoltzmannDist_def, boltzmannDist_def, boltzmannDist_def, div_mul_div_comm, ← sq,
    boltzmannWeight_def, boltzmannWeight_def, ← Real.exp_add, pairHamiltonian_def]
  congr 2; ring
/-- `pairBoltzmannDist G J h β` is a probability distribution on `(V → Bool) × (V → Bool)`. -/
theorem isProbDist_pairBoltzmannDist [DecidableEq V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (β : ℝ) : ProbabilityTheory.IsProbDist (pairBoltzmannDist G J h β) := by
  refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun p ↦ mul_nonneg
    (boltzmannDist_nonneg G J h β p.1) (boltzmannDist_nonneg G J h β p.2), ?_⟩
  simp_rw [pairBoltzmannDist_def, Fintype.sum_prod_type, ← Finset.sum_mul_sum,
    sum_boltzmannDist_eq_one, mul_one]
/-- At $\beta = 0$, `pairBoltzmannDist` equals $2^{-2|V|}$. -/
@[simp, grind =] theorem pairBoltzmannDist_zero_beta (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (p : (V → Bool) × (V → Bool)) :
    pairBoltzmannDist G J h 0 p = 1 / (2 : ℝ) ^ (2 * Fintype.card V) := by
  rw [pairBoltzmannDist_def, boltzmannDist_zero_beta, boltzmannDist_zero_beta, div_mul_div_comm,
    one_mul, ← pow_add, two_mul]
omit [Fintype V] in
/-- Self-loop-completed original Houdayer cluster weight. -/
noncomputable def origClusterWeight (C T : Finset (Finset V)) : ℝ :=
  let _ := Classical.decEq V
  if C = ∅ then (if T = ∅ then 1 else 0)
  else if T ∈ C.powerset ∧ T.card = 1 then
    (clusterFlipCount T : ℝ) /
      ((∑ S ∈ C.powerset.filter (fun S ↦ S.card = 1), clusterFlipCount S : ℕ) : ℝ)
  else 0
omit [Fintype V] in
/-- Definitional unfolding of `origClusterWeight`. -/
theorem origClusterWeight_def [DecidableEq V] (C T : Finset (Finset V)) :
    origClusterWeight C T = if C = ∅ then (if T = ∅ then 1 else 0)
      else if T ∈ C.powerset ∧ T.card = 1 then (clusterFlipCount T : ℝ) /
        ((∑ S ∈ C.powerset.filter (fun S ↦ S.card = 1), clusterFlipCount S : ℕ) : ℝ) else 0 := by
  classical dsimp only [origClusterWeight]; split_ifs <;> rfl
/-- Markov transition kernel on pairs pushing forward `w` along `houdayerMove p`. -/
noncomputable def houdayerClusterKernel {α : Type*} (G : SimpleGraph V)
    (w : Finset (Finset V) → Finset (Finset V) → ℝ) (p q : (V → α) × (V → α)) : ℝ :=
  let _ := Classical.decEq ((V → α) × (V → α))
  ∑ T ∈ (houdayerClusters G p).powerset.filter (fun T ↦ houdayerMove p T = q),
    w (houdayerClusters G p) T
/-- Definitional unfolding of `houdayerClusterKernel`. -/
theorem houdayerClusterKernel_def {α : Type*} [DecidableEq ((V → α) × (V → α))]
    (G : SimpleGraph V) (w : Finset (Finset V) → Finset (Finset V) → ℝ)
    (p q : (V → α) × (V → α)) : houdayerClusterKernel G w p q =
      ∑ T ∈ (houdayerClusters G p).powerset.filter (fun T ↦ houdayerMove p T = q),
        w (houdayerClusters G p) T := by
  dsimp only [houdayerClusterKernel]; congr 1
  exact congrArg (fun inst ↦ @Finset.filter _ _ inst _) (Subsingleton.elim _ _)
/-- Bridge: `houdayerClusterKernel` with uniform $2^{-|\mathcal{C}|}$ weights equals
`uccTransitionProb`. -/
theorem houdayerClusterKernel_ucc {α : Type*} (G : SimpleGraph V) (p q : (V → α) × (V → α)) :
    houdayerClusterKernel G (fun C _ ↦ (1 : ℝ) / (2 : ℝ) ^ C.card) p q =
      uccTransitionProb G p q := by
  classical
  rw [houdayerClusterKernel_def, uccTransitionProb_def]
  exact Finset.sum_congr rfl fun T hT ↦ (uccDist_apply_of_mem G p (Finset.mem_filter.mp hT).1).symm
/-- Bridge: for `p.1 ≠ p.2`, `houdayerClusterKernel G origClusterWeight` equals
`origTransitionProb`. -/
theorem houdayerClusterKernel_orig {α : Type*} (G : SimpleGraph V) {p : (V → α) × (V → α)}
    (hp : p.1 ≠ p.2) (q : (V → α) × (V → α)) :
    houdayerClusterKernel G origClusterWeight p q = origTransitionProb G p q := by
  classical
  have hne : houdayerClusters G p ≠ ∅ := mt (houdayerClusters_eq_empty_iff G p).mp hp
  rw [houdayerClusterKernel_def, origTransitionProb_def]
  exact Finset.sum_congr rfl fun T _ ↦ by
    rw [origClusterWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne, origDist_def]
/-- Evaluation of `houdayerClusterKernel` at a reachable pair `houdayerMove p T`. -/
theorem houdayerClusterKernel_move_of_mem {α : Type*} (G : SimpleGraph V)
    (w : Finset (Finset V) → Finset (Finset V) → ℝ) (p : (V → α) × (V → α))
    {T : Finset (Finset V)} (hT : T ∈ (houdayerClusters G p).powerset) :
    houdayerClusterKernel G w p (houdayerMove p T) = w (houdayerClusters G p) T := by
  classical
  rw [houdayerClusterKernel_def]
  have hfilt : (houdayerClusters G p).powerset.filter
      (fun S ↦ houdayerMove p S = houdayerMove p T) = {T} := by
    ext S; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hS, heq⟩ ↦ houdayerMove_injOn_powerset G p hS hT heq,
      fun hST ↦ by subst hST; exact ⟨hT, rfl⟩⟩
  rw [hfilt, Finset.sum_singleton]
/-- Nonnegativity of `houdayerClusterKernel` when `w` is nonnegative on `C.powerset`. -/
theorem houdayerClusterKernel_nonneg {α : Type*} (G : SimpleGraph V)
    {w : Finset (Finset V) → Finset (Finset V) → ℝ}
    (hw : ∀ C T, T ∈ C.powerset → 0 ≤ w C T) (p q : (V → α) × (V → α)) :
    0 ≤ houdayerClusterKernel G w p q := by
  classical
  rw [houdayerClusterKernel_def]
  exact Finset.sum_nonneg fun T hT ↦ hw _ T (Finset.mem_filter.mp hT).1
/-- Row stochasticity of `houdayerClusterKernel` when `w C` sums to $1$ over `C.powerset`. -/
theorem sum_houdayerClusterKernel_eq_one {α : Type*} [DecidableEq V] [Fintype α]
    (G : SimpleGraph V) {w : Finset (Finset V) → Finset (Finset V) → ℝ}
    (hw_sum : ∀ C, ∑ T ∈ C.powerset, w C T = 1) (p : (V → α) × (V → α)) :
    ∑ q : (V → α) × (V → α), houdayerClusterKernel G w p q = 1 := by
  classical
  simp_rw [houdayerClusterKernel_def]
  exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).trans (hw_sum _)
/-- Symmetry of `houdayerClusterKernel G w` for every cluster-weight family `w`. -/
theorem houdayerClusterKernel_symm {α : Type*} (G : SimpleGraph V)
    (w : Finset (Finset V) → Finset (Finset V) → ℝ) (p q : (V → α) × (V → α)) :
    houdayerClusterKernel G w p q = houdayerClusterKernel G w q p := by
  classical
  rw [houdayerClusterKernel_def, houdayerClusterKernel_def]
  have hfilt : (houdayerClusters G p).powerset.filter (fun T ↦ houdayerMove p T = q) =
      (houdayerClusters G q).powerset.filter (fun T ↦ houdayerMove q T = p) := by
    ext T; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hT, hq⟩ ↦ by subst hq; exact ⟨by simpa using hT, houdayerMove_involutive p T⟩,
      fun ⟨hT, hp⟩ ↦ by subst hp; exact ⟨by simpa using hT, houdayerMove_involutive q T⟩⟩
  rw [hfilt]; refine Finset.sum_congr rfl fun T hT ↦ ?_
  obtain ⟨_, hp⟩ := Finset.mem_filter.mp hT; subst hp; rw [houdayerClusters_houdayerMove]
/-- Energy conservation along any nonzero transition of `houdayerClusterKernel`. -/
theorem pairHamiltonian_eq_of_houdayerClusterKernel_ne_zero (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) {w : Finset (Finset V) → Finset (Finset V) → ℝ}
    {p q : (V → Bool) × (V → Bool)} (hne : houdayerClusterKernel G w p q ≠ 0) :
    pairHamiltonian G J h q = pairHamiltonian G J h p := by
  classical
  rw [houdayerClusterKernel_def] at hne
  obtain ⟨T, hT, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hTp, rfl⟩ := Finset.mem_filter.mp hT
  exact graphHamiltonian_spinReal_houdayerMove_add G J h p (Finset.mem_powerset.mp hTp)
/-- Every positive-probability Houdayer proposal has MH acceptance $1$ under `pairBoltzmannDist`. -/
theorem mhAcceptance_pairBoltzmannDist_houdayerClusterKernel (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (β : ℝ) {w : Finset (Finset V) → Finset (Finset V) → ℝ}
    {p q : (V → Bool) × (V → Bool)} (hpos : 0 < houdayerClusterKernel G w p q) :
    mhAcceptance (pairBoltzmannDist G J h β) (houdayerClusterKernel G w) p q = 1 := by
  classical
  have hπ : pairBoltzmannDist G J h β q = pairBoltzmannDist G J h β p := by
    rw [pairBoltzmannDist_eq_exp_div_sq, pairBoltzmannDist_eq_exp_div_sq,
      pairHamiltonian_eq_of_houdayerClusterKernel_ne_zero G J h hpos.ne']
  have hden : 0 < pairBoltzmannDist G J h β p * houdayerClusterKernel G w p q :=
    mul_pos (mul_pos (boltzmannDist_pos G J h β p.1) (boltzmannDist_pos G J h β p.2)) hpos
  rw [mhAcceptance_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hden.ne', hπ,
    houdayerClusterKernel_symm G w q p, div_self hden.ne', min_self]
/-- The MH kernel with proposal `houdayerClusterKernel G w` equals `houdayerClusterKernel G w`. -/
theorem mhKernel_pairBoltzmannDist_houdayerClusterKernel_eq [DecidableEq V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ) {w : Finset (Finset V) → Finset (Finset V) → ℝ}
    (hw : ∀ C T, T ∈ C.powerset → 0 ≤ w C T) (p q : (V → Bool) × (V → Bool)) :
    mhKernel (pairBoltzmannDist G J h β) (houdayerClusterKernel G w) p q =
      houdayerClusterKernel G w p q := by
  rw [mhKernel_def]; split_ifs with hpq
  · subst hpq; rw [Finset.sum_eq_zero fun z _ ↦ ?_, add_zero]
    rcases eq_or_lt_of_le (houdayerClusterKernel_nonneg G hw p z) with h0 | hpos
    · rw [← h0, zero_mul]
    · rw [mhAcceptance_pairBoltzmannDist_houdayerClusterKernel G J h β hpos, sub_self, mul_zero]
  · rcases eq_or_lt_of_le (houdayerClusterKernel_nonneg G hw p q) with h0 | hpos
    · rw [← h0, zero_mul]
    · rw [mhAcceptance_pairBoltzmannDist_houdayerClusterKernel G J h β hpos, mul_one]
/-- Detailed balance of `houdayerClusterKernel G w` with respect to `pairBoltzmannDist`. -/
theorem houdayerClusterKernel_detailed_balance (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ)
    (β : ℝ) (w : Finset (Finset V) → Finset (Finset V) → ℝ) (p q : (V → Bool) × (V → Bool)) :
    pairBoltzmannDist G J h β p * houdayerClusterKernel G w p q =
      pairBoltzmannDist G J h β q * houdayerClusterKernel G w q p := by
  by_cases h0 : houdayerClusterKernel G w p q = 0
  · rw [houdayerClusterKernel_symm G w q p, h0, mul_zero, mul_zero]
  · rw [pairBoltzmannDist_eq_exp_div_sq, pairBoltzmannDist_eq_exp_div_sq,
      pairHamiltonian_eq_of_houdayerClusterKernel_ne_zero G J h h0,
      houdayerClusterKernel_symm G w p q]
/-- Stationarity of `pairBoltzmannDist` under `houdayerClusterKernel G w`. -/
theorem sum_pairBoltzmannDist_mul_houdayerClusterKernel [DecidableEq V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ) {w : Finset (Finset V) → Finset (Finset V) → ℝ}
    (hw_sum : ∀ C, ∑ T ∈ C.powerset, w C T = 1) (q : (V → Bool) × (V → Bool)) :
    ∑ p : (V → Bool) × (V → Bool),
      pairBoltzmannDist G J h β p * houdayerClusterKernel G w p q =
      pairBoltzmannDist G J h β q := by
  simp_rw [houdayerClusterKernel_detailed_balance G J h β w _ q, ← Finset.mul_sum,
    sum_houdayerClusterKernel_eq_one G hw_sum q, mul_one]

/-- Level-set confinement (non-irreducibility) of pure Houdayer iterations: every $n$-step
transition with nonzero weight preserves `pairHamiltonian`. -/
theorem pairHamiltonian_eq_of_houdayerClusterKernel_pow_ne_zero [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ)
    (w : Finset (Finset V) → Finset (Finset V) → ℝ) :
    ∀ {n : ℕ} {p q : (V → Bool) × (V → Bool)},
      (Matrix.of (houdayerClusterKernel G w) ^ n) p q ≠ 0 →
      pairHamiltonian G J h q = pairHamiltonian G J h p
  | 0, p, q, hne => by
      rw [pow_zero] at hne; by_contra hpq
      exact hne (Matrix.one_apply_ne fun h0 ↦ hpq (h0 ▸ rfl))
  | n + 1, p, q, hne => by
      rw [pow_succ, Matrix.mul_apply] at hne
      obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact (pairHamiltonian_eq_of_houdayerClusterKernel_ne_zero G J h
        (right_ne_zero_of_mul hr)).trans
        (pairHamiltonian_eq_of_houdayerClusterKernel_pow_ne_zero G J h w (left_ne_zero_of_mul hr))

/-- Diagonal pairs `(ω, ω)` are absorbing under `houdayerClusterKernel G w` whenever `w ∅ ∅ = 1`. -/
theorem houdayerClusterKernel_pow_diag_pair [DecidableEq V] (G : SimpleGraph V)
    {w : Finset (Finset V) → Finset (Finset V) → ℝ} (hw0 : w ∅ ∅ = 1) (ω : V → Bool) :
    ∀ (n : ℕ) (q : (V → Bool) × (V → Bool)),
      (Matrix.of (houdayerClusterKernel G w) ^ n) (ω, ω) q = if q = (ω, ω) then 1 else 0
  | 0, q => by simp [Matrix.one_apply, eq_comm]
  | n + 1, q => by
      have hstep : ∀ r, houdayerClusterKernel G w (ω, ω) r = if r = (ω, ω) then 1 else 0 :=
        fun r ↦ by
          by_cases hr : r = (ω, ω)
          · subst hr
            have hm := houdayerClusterKernel_move_of_mem G w (ω, ω) (Finset.empty_mem_powerset _)
            rw [houdayerMove_empty, (houdayerClusters_eq_empty_iff G (ω, ω)).mpr rfl, hw0] at hm
            rw [hm, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          · rw [houdayerClusterKernel_def, (houdayerClusters_eq_empty_iff G (ω, ω)).mpr rfl,
              Finset.powerset_empty, ite_eq_right_iff.mpr fun h ↦ absurd h hr]
            exact Finset.sum_eq_zero fun T hT ↦ absurd
              (((Finset.mem_singleton.mp (Finset.mem_filter.mp hT).1 ▸ houdayerMove_empty (ω, ω)
                |>.symm).trans (Finset.mem_filter.mp hT).2).symm) hr
      rw [pow_succ, Matrix.mul_apply]
      simp only [houdayerClusterKernel_pow_diag_pair G hw0 ω n, Matrix.of_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hstep q]

/-- Synchronous independent single-flip MH kernel on configuration pairs. -/
noncomputable def pairSingleFlipMHKernel [DecidableEq V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (β : ℝ) (p q : (V → Bool) × (V → Bool)) : ℝ :=
  mhKernel (boltzmannDist G J h β) (singleFlipProposal V) p.1 q.1 *
    mhKernel (boltzmannDist G J h β) (singleFlipProposal V) p.2 q.2
/-- Definitional unfolding of `pairSingleFlipMHKernel`. -/
theorem pairSingleFlipMHKernel_def [DecidableEq V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (β : ℝ) (p q : (V → Bool) × (V → Bool)) : pairSingleFlipMHKernel G J h β p q =
      mhKernel (boltzmannDist G J h β) (singleFlipProposal V) p.1 q.1 *
        mhKernel (boltzmannDist G J h β) (singleFlipProposal V) p.2 q.2 := by rfl

/-- Composed MCMC transition matrix performing a pair single-flip MH step followed by a Houdayer
cluster move. -/
noncomputable def combinedHoudayerMHKernel [DecidableEq V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (β : ℝ) (w : Finset (Finset V) → Finset (Finset V) → ℝ) :
    Matrix ((V → Bool) × (V → Bool)) ((V → Bool) × (V → Bool)) ℝ :=
  Matrix.of (pairSingleFlipMHKernel G J h β) * Matrix.of (houdayerClusterKernel G w)
/-- Definitional unfolding of `combinedHoudayerMHKernel`. -/
theorem combinedHoudayerMHKernel_def [DecidableEq V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (β : ℝ) (w : Finset (Finset V) → Finset (Finset V) → ℝ) :
    combinedHoudayerMHKernel G J h β w =
      Matrix.of (pairSingleFlipMHKernel G J h β) * Matrix.of (houdayerClusterKernel G w) := by rfl

/-- Stationarity of `pairBoltzmannDist` under `combinedHoudayerMHKernel`. -/
theorem sum_pairBoltzmannDist_mul_combinedHoudayerMHKernel [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ)
    {w : Finset (Finset V) → Finset (Finset V) → ℝ}
    (hw_sum : ∀ C, ∑ T ∈ C.powerset, w C T = 1) (q : (V → Bool) × (V → Bool)) :
    ∑ p : (V → Bool) × (V → Bool),
      pairBoltzmannDist G J h β p * combinedHoudayerMHKernel G J h β w p q =
      pairBoltzmannDist G J h β q := by
  have hsf : ∀ r, ∑ p, pairBoltzmannDist G J h β p * pairSingleFlipMHKernel G J h β p r =
      pairBoltzmannDist G J h β r := fun r ↦ by
    rw [pairBoltzmannDist_def,
      ← sum_mul_mhKernel_eq (boltzmannDist_nonneg G J h β) (singleFlipProposal_nonneg V)
        (sum_singleFlipProposal_eq_one V) r.1,
      ← sum_mul_mhKernel_eq (boltzmannDist_nonneg G J h β) (singleFlipProposal_nonneg V)
        (sum_singleFlipProposal_eq_one V) r.2,
      Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      rw [pairBoltzmannDist_def, pairSingleFlipMHKernel_def]; ring
  simp_rw [combinedHoudayerMHKernel_def, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum,
    ← mul_assoc]
  rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hsf]
  exact sum_pairBoltzmannDist_mul_houdayerClusterKernel G J h β hw_sum q

private lemma pairSingleFlipMHKernel_pow_apply [DecidableEq V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ) :
    ∀ (m : ℕ) (p q : (V → Bool) × (V → Bool)),
      (Matrix.of (pairSingleFlipMHKernel G J h β) ^ m) p q =
        (Matrix.of (mhKernel (boltzmannDist G J h β) (singleFlipProposal V)) ^ m) p.1 q.1 *
          (Matrix.of (mhKernel (boltzmannDist G J h β) (singleFlipProposal V)) ^ m) p.2 q.2
  | 0, p, q => by
      simp only [pow_zero, Matrix.one_apply, Prod.ext_iff]
      by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]
  | m + 1, p, q => by
      simp_rw [pow_succ, Matrix.mul_apply, pairSingleFlipMHKernel_pow_apply G J h β m,
        Matrix.of_apply, pairSingleFlipMHKernel_def, mul_mul_mul_comm, Fintype.sum_prod_type,
        ← Finset.sum_mul_sum]

private lemma matrix_pow_pos_of_imp {X : Type*} [Fintype X] [DecidableEq X]
    {A B : Matrix X X ℝ} (hA : ∀ x y, 0 ≤ A x y) (hB : ∀ x y, 0 ≤ B x y)
    (himp : ∀ x y, 0 < A x y → 0 < B x y) :
    ∀ {n : ℕ} {x y : X}, 0 < (A ^ n) x y → 0 < (B ^ n) x y
  | 0, x, y, h => by simpa only [pow_zero] using h
  | n + 1, x, y, h => by
      rw [pow_succ, Matrix.mul_apply] at h ⊢
      have hex : ∃ z : X, 0 < (A ^ n) x z * A z y := by
        by_contra hno; push Not at hno; exact absurd (Finset.sum_nonpos fun z _ ↦ hno z) h.not_ge
      obtain ⟨z, hz⟩ := hex
      have h1 : 0 < (A ^ n) x z := lt_of_le_of_ne (matrix_pow_nonneg hA n x z)
        (fun h0 ↦ hz.ne' (by rw [← h0, zero_mul]))
      have h2 : 0 < A z y := lt_of_le_of_ne (hA z y) (fun h0 ↦ hz.ne' (by rw [← h0, mul_zero]))
      exact lt_of_lt_of_le (mul_pos (matrix_pow_pos_of_imp hA hB himp h1) (himp z y h2))
        (Finset.single_le_sum (fun u _ ↦ mul_nonneg (matrix_pow_nonneg hB n x u) (hB u y))
          (Finset.mem_univ z))

/-- Strict positivity (irreducibility and aperiodicity) of `combinedHoudayerMHKernel ^ m` for
all `m ≥ 2 * Fintype.card V` when `0 < β`, the Hamiltonian is non-constant, and `0 < w C ∅`. -/
theorem combinedHoudayerMHKernel_pow_pos [DecidableEq V] {G : SimpleGraph V} {J : Sym2 V → ℝ}
    {h : V → ℝ} {β : ℝ} (hβ : 0 < β)
    (hH : ∃ ω₁ ω₂ : V → Bool,
      graphHamiltonian G J h (spinReal ω₁) ≠ graphHamiltonian G J h (spinReal ω₂))
    {w : Finset (Finset V) → Finset (Finset V) → ℝ}
    (hw : ∀ C T, T ∈ C.powerset → 0 ≤ w C T) (hw0 : ∀ C, 0 < w C ∅)
    {m : ℕ} (hm : 2 * Fintype.card V ≤ m) (p q : (V → Bool) × (V → Bool)) :
    0 < (combinedHoudayerMHKernel G J h β w ^ m) p q := by
  set P := Matrix.of (pairSingleFlipMHKernel G J h β)
  have hP_nn : ∀ r₁ r₂, 0 ≤ P r₁ r₂ := fun r₁ r₂ ↦
    mul_nonneg (mhKernel_nonneg (boltzmannDist_nonneg G J h β) (singleFlipProposal_nonneg V) _ _)
      (mhKernel_nonneg (boltzmannDist_nonneg G J h β) (singleFlipProposal_nonneg V) _ _)
  have hC_nn : ∀ r₁ r₂, 0 ≤ combinedHoudayerMHKernel G J h β w r₁ r₂ := fun r₁ r₂ ↦ by
    rw [combinedHoudayerMHKernel_def, Matrix.mul_apply]
    exact Finset.sum_nonneg fun u _ ↦
      mul_nonneg (hP_nn r₁ u) (houdayerClusterKernel_nonneg G hw u r₂)
  refine matrix_pow_pos_of_imp hP_nn hC_nn (fun r₁ r₂ hpos ↦ ?_) ?_
  · rw [combinedHoudayerMHKernel_def, Matrix.mul_apply]
    have hself : houdayerClusterKernel G w r₂ r₂ = w (houdayerClusters G r₂) ∅ := by
      simpa using houdayerClusterKernel_move_of_mem G w r₂ (Finset.empty_mem_powerset _)
    exact lt_of_lt_of_le (mul_pos hpos (hself ▸ hw0 _)) (Finset.single_le_sum
      (fun u _ ↦ mul_nonneg (hP_nn r₁ u) (houdayerClusterKernel_nonneg G hw u r₂))
      (Finset.mem_univ r₂))
  · dsimp only [P]; rw [pairSingleFlipMHKernel_pow_apply]
    exact mul_pos (mhKernel_singleFlip_prim_pos hβ hH hm p.1 q.1)
      (mhKernel_singleFlip_prim_pos hβ hH hm p.2 q.2)

/-- Irreducibility of `combinedHoudayerMHKernel` when `0 < β`, non-constant `H`, and `0 < w C ∅`. -/
theorem exists_pow_combinedHoudayerMHKernel_pos [DecidableEq V] {G : SimpleGraph V}
    {J : Sym2 V → ℝ} {h : V → ℝ} {β : ℝ} (hβ : 0 < β)
    (hH : ∃ ω₁ ω₂ : V → Bool,
      graphHamiltonian G J h (spinReal ω₁) ≠ graphHamiltonian G J h (spinReal ω₂))
    {w : Finset (Finset V) → Finset (Finset V) → ℝ}
    (hw : ∀ C T, T ∈ C.powerset → 0 ≤ w C T) (hw0 : ∀ C, 0 < w C ∅)
    (p q : (V → Bool) × (V → Bool)) :
    ∃ n : ℕ, 0 < (combinedHoudayerMHKernel G J h β w ^ n) p q :=
  ⟨2 * Fintype.card V, combinedHoudayerMHKernel_pow_pos hβ hH hw hw0 le_rfl p q⟩

/-- Positive reachability in one macro-iteration of `m ≥ 2 * Fintype.card V` single-flip sweeps
followed by one Houdayer move for any row-stochastic cluster law `w` (including
`origClusterWeight`). -/
theorem pairSingleFlip_pow_mul_houdayer_pos [DecidableEq V] {G : SimpleGraph V} {J : Sym2 V → ℝ}
    {h : V → ℝ} {β : ℝ} (hβ : 0 < β)
    (hH : ∃ ω₁ ω₂ : V → Bool,
      graphHamiltonian G J h (spinReal ω₁) ≠ graphHamiltonian G J h (spinReal ω₂))
    {w : Finset (Finset V) → Finset (Finset V) → ℝ}
    (hw : ∀ C T, T ∈ C.powerset → 0 ≤ w C T) (hw_sum : ∀ C, ∑ T ∈ C.powerset, w C T = 1)
    {m : ℕ} (hm : 2 * Fintype.card V ≤ m) (p q : (V → Bool) × (V → Bool)) :
    0 < ((Matrix.of (pairSingleFlipMHKernel G J h β) ^ m *
      Matrix.of (houdayerClusterKernel G w) : Matrix _ _ ℝ) p q) := by
  have hcol : ∑ r, houdayerClusterKernel G w r q = 1 := by
    simp_rw [houdayerClusterKernel_symm G w _ q]; exact sum_houdayerClusterKernel_eq_one G hw_sum q
  have hex : ∃ r, 0 < houdayerClusterKernel G w r q := by
    by_contra hno; push Not at hno; linarith [Finset.sum_nonpos fun r (_ : r ∈ Finset.univ) ↦ hno r]
  obtain ⟨r, hr⟩ := hex
  have hP_nn : ∀ r₁ r₂, 0 ≤ (Matrix.of (pairSingleFlipMHKernel G J h β)) r₁ r₂ := fun r₁ r₂ ↦
    mul_nonneg (mhKernel_nonneg (boltzmannDist_nonneg G J h β) (singleFlipProposal_nonneg V) _ _)
      (mhKernel_nonneg (boltzmannDist_nonneg G J h β) (singleFlipProposal_nonneg V) _ _)
  rw [Matrix.mul_apply]
  refine lt_of_lt_of_le (mul_pos ?_ hr) (Finset.single_le_sum (fun u _ ↦
    mul_nonneg (matrix_pow_nonneg hP_nn m p u) (houdayerClusterKernel_nonneg G hw u q))
    (Finset.mem_univ r))
  rw [pairSingleFlipMHKernel_pow_apply]
  exact mul_pos (mhKernel_singleFlip_prim_pos hβ hH hm p.1 r.1)
    (mhKernel_singleFlip_prim_pos hβ hH hm p.2 r.2)

/-- $R$-replica independent Boltzmann–Gibbs product distribution
$\prod_{r=1}^R \mu_\beta(\sigma_r)$. -/
noncomputable def replicaBoltzmannDist (R : ℕ) (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ)
    (β : ℝ) (σs : Fin R → V → Bool) : ℝ := ∏ r : Fin R, boltzmannDist G J h β (σs r)
/-- Definitional unfolding of `replicaBoltzmannDist`. -/
theorem replicaBoltzmannDist_def (R : ℕ) (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ)
    (β : ℝ) (σs : Fin R → V → Bool) :
    replicaBoltzmannDist R G J h β σs = ∏ r : Fin R, boltzmannDist G J h β (σs r) := by rfl
/-- `replicaBoltzmannDist R G J h β` is a probability distribution on `Fin R → V → Bool`. -/
theorem isProbDist_replicaBoltzmannDist [DecidableEq V] (R : ℕ) (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ) :
    ProbabilityTheory.IsProbDist (replicaBoltzmannDist R G J h β) := by
  refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun σs ↦ Finset.prod_nonneg fun r _ ↦
    boltzmannDist_nonneg G J h β (σs r), ?_⟩
  simp_rw [replicaBoltzmannDist_def, ← Fintype.prod_sum, sum_boltzmannDist_eq_one,
    Finset.prod_const_one]

/-- Independent replica-wise single-flip MH kernel on `R` replicas. -/
noncomputable def replicaSingleFlipMHKernel [DecidableEq V] (R : ℕ) (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ) (σs τs : Fin R → V → Bool) : ℝ :=
  ∏ r : Fin R, mhKernel (boltzmannDist G J h β) (singleFlipProposal V) (σs r) (τs r)
/-- Definitional unfolding of `replicaSingleFlipMHKernel`. -/
theorem replicaSingleFlipMHKernel_def [DecidableEq V] (R : ℕ) (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ) (σs τs : Fin R → V → Bool) :
    replicaSingleFlipMHKernel R G J h β σs τs =
      ∏ r : Fin R, mhKernel (boltzmannDist G J h β) (singleFlipProposal V) (σs r) (τs r) := by rfl
/-- Stationarity of `replicaBoltzmannDist` under `replicaSingleFlipMHKernel`. -/
theorem sum_replicaBoltzmannDist_mul_replicaSingleFlip [DecidableEq V] [Nonempty V] (R : ℕ)
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ) (τs : Fin R → V → Bool) :
    ∑ σs : Fin R → V → Bool,
      replicaBoltzmannDist R G J h β σs * replicaSingleFlipMHKernel R G J h β σs τs =
      replicaBoltzmannDist R G J h β τs := by
  simp_rw [replicaBoltzmannDist_def, replicaSingleFlipMHKernel_def, ← Finset.prod_mul_distrib,
    ← Fintype.prod_sum (fun r x ↦ boltzmannDist G J h β x *
      mhKernel (boltzmannDist G J h β) (singleFlipProposal V) x (τs r)),
    sum_mul_mhKernel_eq (boltzmannDist_nonneg G J h β) (singleFlipProposal_nonneg V)
      (sum_singleFlipProposal_eq_one V)]

/-- Pairwise Houdayer Markov kernel acting on distinct replicas `r₁ ≠ r₂` while holding all other
replicas fixed. -/
noncomputable def replicaHoudayerKernel (R : ℕ) (G : SimpleGraph V)
    (w : Finset (Finset V) → Finset (Finset V) → ℝ) (r₁ r₂ : Fin R)
    (σs τs : Fin R → V → Bool) : ℝ :=
  let _ := Classical.propDecidable (∀ r, r ≠ r₁ → r ≠ r₂ → σs r = τs r)
  if ∀ r, r ≠ r₁ → r ≠ r₂ → σs r = τs r then houdayerClusterKernel G w (σs r₁, σs r₂) (τs r₁, τs r₂)
  else 0
/-- Definitional unfolding of `replicaHoudayerKernel`. -/
theorem replicaHoudayerKernel_def (R : ℕ) (G : SimpleGraph V)
    (w : Finset (Finset V) → Finset (Finset V) → ℝ) (r₁ r₂ : Fin R)
    (σs τs : Fin R → V → Bool) [Decidable (∀ r, r ≠ r₁ → r ≠ r₂ → σs r = τs r)] :
    replicaHoudayerKernel R G w r₁ r₂ σs τs =
      if ∀ r, r ≠ r₁ → r ≠ r₂ → σs r = τs r then
        houdayerClusterKernel G w (σs r₁, σs r₂) (τs r₁, τs r₂) else 0 := by
  dsimp only [replicaHoudayerKernel]
  exact congrArg (fun inst ↦ @ite ℝ _ inst _ 0) (Subsingleton.elim _ _)

/-- Detailed balance and stationarity of `replicaBoltzmannDist` under `replicaHoudayerKernel` on
any pair of distinct replicas `r₁ ≠ r₂`. -/
theorem sum_replicaBoltzmannDist_mul_replicaHoudayerKernel [DecidableEq V] (R : ℕ)
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ)
    {w : Finset (Finset V) → Finset (Finset V) → ℝ}
    (hw_sum : ∀ C, ∑ T ∈ C.powerset, w C T = 1) {r₁ r₂ : Fin R} (hne : r₁ ≠ r₂)
    (τs : Fin R → V → Bool) :
    (∀ σs, replicaBoltzmannDist R G J h β σs * replicaHoudayerKernel R G w r₁ r₂ σs τs =
      replicaBoltzmannDist R G J h β τs * replicaHoudayerKernel R G w r₁ r₂ τs σs) ∧
    ∑ σs : Fin R → V → Bool,
      replicaBoltzmannDist R G J h β σs * replicaHoudayerKernel R G w r₁ r₂ σs τs =
      replicaBoltzmannDist R G J h β τs := by
  have hdb : ∀ σs, replicaBoltzmannDist R G J h β σs * replicaHoudayerKernel R G w r₁ r₂ σs τs =
      replicaBoltzmannDist R G J h β τs * replicaHoudayerKernel R G w r₁ r₂ τs σs := fun σs ↦ by
    classical
    rw [replicaHoudayerKernel_def, replicaHoudayerKernel_def]
    have hiff : (∀ r, r ≠ r₁ → r ≠ r₂ → σs r = τs r) ↔ (∀ r, r ≠ r₁ → r ≠ r₂ → τs r = σs r) :=
      forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ eq_comm
    by_cases hcond : ∀ r, r ≠ r₁ → r ≠ r₂ → σs r = τs r
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mp hcond) hn]
      have hsplit : ∀ ηs : Fin R → V → Bool, replicaBoltzmannDist R G J h β ηs =
          pairBoltzmannDist G J h β (ηs r₁, ηs r₂) *
            ∏ r ∈ (Finset.univ.erase r₁).erase r₂, boltzmannDist G J h β (ηs r) := fun ηs ↦ by
        rw [replicaBoltzmannDist_def, pairBoltzmannDist_def,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₁),
          ← Finset.mul_prod_erase (Finset.univ.erase r₁) _
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩), ← mul_assoc]
      have hrest : (∏ r ∈ (Finset.univ.erase r₁).erase r₂, boltzmannDist G J h β (σs r)) =
          ∏ r ∈ (Finset.univ.erase r₁).erase r₂, boltzmannDist G J h β (τs r) :=
        Finset.prod_congr rfl fun r hr ↦ by
          obtain ⟨hr2, hr1⟩ := Finset.mem_erase.mp hr
          rw [hcond r (Finset.ne_of_mem_erase hr1) hr2]
      rw [hsplit σs, hsplit τs, hrest, mul_right_comm,
        houdayerClusterKernel_detailed_balance G J h β w (σs r₁, σs r₂) (τs r₁, τs r₂),
        mul_right_comm]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
        ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mpr h) hcond, mul_zero, mul_zero]
  refine ⟨hdb, ?_⟩; simp_rw [hdb, ← Finset.mul_sum]
  suffices ∑ σs, replicaHoudayerKernel R G w r₁ r₂ τs σs = 1 by rw [this, mul_one]
  classical
  let emb : (V → Bool) × (V → Bool) → (Fin R → V → Bool) :=
    fun q ↦ Function.update (Function.update τs r₂ q.2) r₁ q.1
  have hinj : Function.Injective emb := fun q₁ q₂ hq ↦ Prod.ext
    (by simpa [emb] using congrFun hq r₁) (by simpa [emb, hne.symm] using congrFun hq r₂)
  have hsupp : ∀ σs ∉ Finset.univ.image emb, replicaHoudayerKernel R G w r₁ r₂ τs σs = 0 :=
    fun σs hnot ↦ by
      rw [replicaHoudayerKernel_def]; split_ifs with hcond <;> [exfalso; rfl]
      refine hnot (Finset.mem_image.mpr ⟨(σs r₁, σs r₂), Finset.mem_univ _, funext fun r ↦ ?_⟩)
      by_cases hr1 : r = r₁ <;> [ (subst hr1; simp [emb]); (by_cases hr2 : r = r₂ <;>
        [ (subst hr2; simp [emb, hne.symm]); simp [emb, hr1, hr2, (hcond r hr1 hr2).symm] ]) ]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) (fun x _ hx ↦ hsupp x hx),
    Finset.sum_image fun x _ y _ hxy ↦ hinj hxy]
  have heval : ∀ q, replicaHoudayerKernel R G w r₁ r₂ τs (emb q) =
      houdayerClusterKernel G w (τs r₁, τs r₂) q := fun q ↦ by
    have hcond : ∀ r, r ≠ r₁ → r ≠ r₂ → τs r = emb q r := fun r hr1 hr2 ↦ by simp [emb, hr1, hr2]
    rw [replicaHoudayerKernel_def, ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn]
    simp [emb, hne.symm]
  simp_rw [heval]; exact sum_houdayerClusterKernel_eq_one G hw_sum (τs r₁, τs r₂)

end PairAndReplicaHoudayerMCMC

/-! ### Canonical bridges to `ProbabilityTheory.mhKernel`, Markov chains, and ergodicity -/

section CanonicalMCMCBridges

/-- Exact bridge equating `mhAcceptance` with `(ProbabilityTheory.mhAcceptProb ...).toReal`
from `PaperLib.Probability.MonteCarlo.MetropolisHastings`. -/
theorem mhAcceptance_eq_mhAcceptProb_toReal {X : Type*} {π : X → ℝ} {Q : X → X → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hQ : ∀ x y, 0 ≤ Q x y) (x y : X) :
    mhAcceptance π Q x y =
      (ProbabilityTheory.mhAcceptProb (fun a ↦ ENNReal.ofReal (π a))
        (fun a b ↦ ENNReal.ofReal (Q a b)) x y).toReal := by
  classical
  rw [mhAcceptance_def,
    ProbabilityTheory.mhAcceptProb_ofReal_toReal (hπ x) (hπ y) (hQ x y) (hQ y x)]

/-- Exact bridge identifying `mhKernel π Q x y` with the singleton transition mass of
`ProbabilityTheory.mhKernel Measure.count` on any finite measurable space with measurable
singletons. -/
theorem mhKernel_eq_probabilityTheory_mhKernel_real {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {π : X → ℝ} {Q : X → X → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hQ : ∀ x y, 0 ≤ Q x y) (hQ_sum : ∀ x, ∑ y : X, Q x y = 1)
    (x y : X) :
    (ProbabilityTheory.mhKernel (Measure.count : Measure X)
      (fun a ↦ ENNReal.ofReal (π a)) (fun a b ↦ ENNReal.ofReal (Q a b)) x).real {y} =
      mhKernel π Q x y := by
  classical
  let πE : X → ℝ≥0∞ := fun a ↦ ENNReal.ofReal (π a)
  let qE : X → X → ℝ≥0∞ := fun a b ↦ ENNReal.ofReal (Q a b)
  have hmeas_fn : ∀ (f : X → ℝ≥0∞), Measurable f :=
    fun f t _ ↦ (Set.toFinite (f ⁻¹' t)).measurableSet
  have hmeas_pair : ∀ (g : X × X → ℝ≥0∞), Measurable g :=
    fun g t _ ↦ (Set.toFinite (g ⁻¹' t)).measurableSet
  have hπE : Measurable πE := hmeas_fn πE
  have hqE : Measurable (Function.uncurry qE) := hmeas_pair (Function.uncurry qE)
  have hqE_top : ∀ a b, qE a b ≠ ⊤ := fun _ _ ↦ ENNReal.ofReal_ne_top
  have hα_meas : Measurable (Function.uncurry (ProbabilityTheory.mhAcceptProb πE qE)) :=
    ProbabilityTheory.measurable_uncurry_mhAcceptProb hπE hqE
  have hprob : ∀ a, ∫⁻ b, qE a b ∂Measure.count = 1 := fun a ↦ by
    rw [MeasureTheory.lintegral_count, tsum_fintype]
    simp_rw [qE, ← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ hQ a b, hQ_sum a, ENNReal.ofReal_one]
  have hP_isSFinite :
      ProbabilityTheory.IsSFiniteKernel
        (ProbabilityTheory.proposalDensityKernel (Measure.count : Measure X) qE) :=
    ProbabilityTheory.isSFiniteKernel_proposalDensityKernel Measure.count hqE_top
  have hacc_singleton : ∀ z : X,
      ((Measure.count.withDensity (qE x)).withDensity
        (ProbabilityTheory.mhAcceptProb πE qE x)) {z} =
        qE x z * ProbabilityTheory.mhAcceptProb πE qE x z := fun z ↦ by
    simp only [MeasureTheory.withDensity_apply _ (measurableSet_singleton z),
      MeasureTheory.lintegral_singleton, Measure.count_singleton, mul_one, mul_comm]
  have hacc_real : ∀ z : X,
      (qE x z * ProbabilityTheory.mhAcceptProb πE qE x z).toReal =
        Q x z * mhAcceptance π Q x z := fun z ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hQ x z),
      mhAcceptance_eq_mhAcceptProb_toReal hπ hQ x z]
  rw [Measure.real_def, ProbabilityTheory.mhKernel_apply Measure.count hπE hqE hqE_top x,
    add_apply, hacc_singleton y, smul_apply, smul_eq_mul,
    Measure.dirac_apply' x (measurableSet_singleton y)]
  by_cases hxy : x = y
  · subst hxy
    have hrej : ProbabilityTheory.acceptRejectRejectionProb
        (ProbabilityTheory.proposalDensityKernel (Measure.count : Measure X) qE)
        (ProbabilityTheory.mhAcceptProb πE qE) x =
        ∑ z ∈ Finset.univ.erase x, qE x z * (1 - ProbabilityTheory.mhAcceptProb πE qE x z) := by
      rw [ProbabilityTheory.acceptRejectRejectionProb_apply,
        ProbabilityTheory.proposalDensityKernel_apply Measure.count hqE x,
        MeasureTheory.lintegral_withDensity_eq_lintegral_mul Measure.count (hmeas_fn (qE x))
          (hmeas_fn _),
        MeasureTheory.lintegral_count, tsum_fintype,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
      have hself : ProbabilityTheory.mhAcceptProb πE qE x x = 1 :=
        ProbabilityTheory.mhAcceptProb_self (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hqE_top x x))
      simp [hself]
    have hterm_ne_top : ∀ z : X,
        qE x z * (1 - ProbabilityTheory.mhAcceptProb πE qE x z) ≠ ⊤ := fun z ↦
      ENNReal.mul_ne_top (hqE_top x z)
        (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
    have hself_acc : ProbabilityTheory.mhAcceptProb πE qE x x = 1 :=
      ProbabilityTheory.mhAcceptProb_self (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hqE_top x x))
    rw [Set.indicator_of_mem (Set.mem_singleton x), Pi.one_apply, mul_one, hrej,
      ENNReal.toReal_add (ENNReal.mul_ne_top (hqE_top x x)
        (ProbabilityTheory.mhAcceptProb_ne_top πE qE x x))
        (ENNReal.sum_ne_top.mpr fun z _ ↦ hterm_ne_top z),
      hself_acc, mul_one, ENNReal.toReal_ofReal (hQ x x),
      ENNReal.toReal_sum fun z _ ↦ hterm_ne_top z, mhKernel_diag]
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hQ x z),
      ENNReal.toReal_sub_of_le (ProbabilityTheory.mhAcceptProb_le_one πE qE x z)
        ENNReal.one_ne_top,
      ENNReal.toReal_one, mhAcceptance_eq_mhAcceptProb_toReal hπ hQ x z]
  · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxy), mul_zero, add_zero,
      hacc_real y, mhKernel_of_ne π Q hxy]

/-- `Matrix.of (mhKernel π Q)` is row-stochastic (`ProbabilityTheory.IsStochasticMatrix`) whenever
`π` is nonnegative and `Q` is nonnegative with unit row sums. -/
theorem isStochasticMatrix_mhKernel {X : Type*} [Fintype X] {π : X → ℝ} {Q : X → X → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hQ : ∀ x y, 0 ≤ Q x y) (hQ_sum : ∀ x, ∑ y : X, Q x y = 1) :
    ProbabilityTheory.IsStochasticMatrix (Matrix.of (mhKernel π Q)) :=
  ⟨mhKernel_nonneg hπ hQ, sum_mhKernel_eq_one π hQ_sum⟩

/-- `π` is reversible (`ProbabilityTheory.IsReversibleMeasure`) under `Matrix.of (mhKernel π Q)`. -/
theorem isReversibleMeasure_mhKernel {X : Type*} [Fintype X] {π : X → ℝ} {Q : X → X → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hQ : ∀ x y, 0 ≤ Q x y) :
    ProbabilityTheory.IsReversibleMeasure (Matrix.of (mhKernel π Q)) π :=
  mhKernel_detailed_balance hπ hQ

/-- `π` is stationary (`ProbabilityTheory.IsStationaryMeasure`) under `Matrix.of (mhKernel π Q)`. -/
theorem isStationaryMeasure_mhKernel {X : Type*} [Fintype X] {π : X → ℝ} {Q : X → X → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hQ : ∀ x y, 0 ≤ Q x y) (hQ_sum : ∀ x, ∑ y : X, Q x y = 1) :
    ProbabilityTheory.IsStationaryMeasure (Matrix.of (mhKernel π Q)) π :=
  funext fun y ↦ sum_mul_mhKernel_eq hπ hQ hQ_sum y

/-- `Matrix.of (houdayerClusterKernel G w)` is row-stochastic whenever `w` is a cluster
distribution family. -/
theorem isStochasticMatrix_houdayerClusterKernel {V α : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] (G : SimpleGraph V) {w : Finset (Finset V) → Finset (Finset V) → ℝ}
    (hw : ∀ C T, T ∈ C.powerset → 0 ≤ w C T) (hw_sum : ∀ C, ∑ T ∈ C.powerset, w C T = 1) :
    ProbabilityTheory.IsStochasticMatrix (Matrix.of (houdayerClusterKernel G w :
      (V → α) × (V → α) → (V → α) × (V → α) → ℝ)) :=
  ⟨houdayerClusterKernel_nonneg G hw, sum_houdayerClusterKernel_eq_one G hw_sum⟩

/-- `pairBoltzmannDist G J h β` is reversible under `Matrix.of (houdayerClusterKernel G w)`. -/
theorem isReversibleMeasure_houdayerClusterKernel {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ) (w : Finset (Finset V) → Finset (Finset V) → ℝ) :
    ProbabilityTheory.IsReversibleMeasure (Matrix.of (houdayerClusterKernel G w))
      (pairBoltzmannDist G J h β) :=
  houdayerClusterKernel_detailed_balance G J h β w

/-- `pairBoltzmannDist G J h β` is stationary under `Matrix.of (houdayerClusterKernel G w)`. -/
theorem isStationaryMeasure_houdayerClusterKernel {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ)
    {w : Finset (Finset V) → Finset (Finset V) → ℝ}
    (hw_sum : ∀ C, ∑ T ∈ C.powerset, w C T = 1) :
    ProbabilityTheory.IsStationaryMeasure (Matrix.of (houdayerClusterKernel G w))
      (pairBoltzmannDist G J h β) :=
  funext fun q ↦ sum_pairBoltzmannDist_mul_houdayerClusterKernel G J h β hw_sum q

/-- On any nonempty vertex set `V`, pure Houdayer iterations with `w ∅ ∅ = 1` fail
`Matrix.IsIrreducible` because diagonal pairs `(ω, ω)` are absorbing. -/
theorem not_isIrreducible_houdayerClusterKernel {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) {w : Finset (Finset V) → Finset (Finset V) → ℝ}
    (hw0 : w ∅ ∅ = 1) :
    ¬ (Matrix.of (houdayerClusterKernel G w :
      (V → Bool) × (V → Bool) → (V → Bool) × (V → Bool) → ℝ)).IsIrreducible := by
  classical
  intro hIrr
  let ω₁ : V → Bool := fun _ ↦ true
  let ω₂ : V → Bool := fun _ ↦ false
  have hne : (ω₁, ω₁) ≠ (ω₂, ω₂) := fun heq ↦ by
    have h0 := congrFun (congrArg Prod.fst heq) (Classical.arbitrary V)
    simp [ω₁, ω₂] at h0
  have hpow := (Matrix.isIrreducible_iff_exists_pow_pos hIrr.nonneg).mp hIrr (ω₁, ω₁) (ω₂, ω₂)
  obtain ⟨k, _, hk⟩ := hpow
  rw [houdayerClusterKernel_pow_diag_pair G hw0 ω₁ k (ω₂, ω₂),
    ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm] at hk
  exact lt_irrefl 0 hk

/-- `Matrix.of (mhKernel (boltzmannDist G J h β) (singleFlipProposal V))` is irreducible on
`V → Bool` whenever `V` is nonempty. -/
theorem isIrreducible_mhKernel_singleFlip {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ) :
    (Matrix.of (mhKernel (boltzmannDist G J h β) (singleFlipProposal V))).IsIrreducible := by
  set M := Matrix.of (mhKernel (boltzmannDist G J h β) (singleFlipProposal V))
  have hM_nn : ∀ x y, 0 ≤ M x y := fun x y ↦
    mhKernel_nonneg (boltzmannDist_nonneg G J h β) (singleFlipProposal_nonneg V) x y
  refine (Matrix.isIrreducible_iff_exists_pow_pos hM_nn).mpr fun ω τ ↦ ?_
  by_cases hωτ : ω = τ
  · subst hωτ
    obtain ⟨i₀⟩ := ‹Nonempty V›
    let ω' : V → Bool := Function.update ω i₀ (!ω i₀)
    have hm1 : ω' ∈ singleSiteMutate ω := (mem_singleSiteMutate_iff ω ω').mpr ⟨i₀, rfl⟩
    have hm2 : ω ∈ singleSiteMutate ω' := (mem_singleSiteMutate_comm ω ω').mp hm1
    have h1 : 0 < (M ^ 1) ω ω' := by
      simpa only [M, pow_one, Matrix.of_apply] using
        mhKernel_boltzmannDist_singleFlip_pos G J h β hm1
    have h2 : 0 < (M ^ 1) ω' ω := by
      simpa only [M, pow_one, Matrix.of_apply] using
        mhKernel_boltzmannDist_singleFlip_pos G J h β hm2
    exact ⟨2, by decide, matrix_pow_add_pos hM_nn h1 h2⟩
  · have hd : 0 < hammingDistance ω τ :=
      Nat.pos_of_ne_zero fun h0 ↦ hωτ ((hammingDistance_eq_zero_iff ω τ).mp h0)
    exact ⟨hammingDistance ω τ, hd, mhKernel_boltzmannDist_singleFlip_pow_pos G J h β ω τ⟩

/-- `Matrix.of (mhKernel (boltzmannDist G J h β) (singleFlipProposal V))` is primitive when
`0 < β` and the Ising Hamiltonian is non-constant. -/
theorem isPrimitive_mhKernel_singleFlip {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {J : Sym2 V → ℝ} {h : V → ℝ} {β : ℝ} (hβ : 0 < β)
    (hH : ∃ ω₁ ω₂ : V → Bool,
      graphHamiltonian G J h (spinReal ω₁) ≠ graphHamiltonian G J h (spinReal ω₂)) :
    (Matrix.of (mhKernel (boltzmannDist G J h β) (singleFlipProposal V))).IsPrimitive := by
  have hne_V : Nonempty V := by
    by_contra hno; rw [not_nonempty_iff] at hno
    obtain ⟨ω₁, ω₂, hne⟩ := hH
    exact hne (congrArg (graphHamiltonian G J h ∘ spinReal) (Subsingleton.elim ω₁ ω₂))
  exact ⟨mhKernel_nonneg (boltzmannDist_nonneg G J h β) (singleFlipProposal_nonneg V),
    2 * Fintype.card V, Nat.mul_pos (by decide) Fintype.card_pos, fun ω τ ↦
      mhKernel_singleFlip_prim_pos hβ hH le_rfl ω τ⟩

/-- `combinedHoudayerMHKernel G J h β w` is row-stochastic whenever `V` is nonempty and `w` is
a cluster distribution family. -/
theorem isStochasticMatrix_combinedHoudayerMHKernel {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ)
    {w : Finset (Finset V) → Finset (Finset V) → ℝ}
    (hw : ∀ C T, T ∈ C.powerset → 0 ≤ w C T) (hw_sum : ∀ C, ∑ T ∈ C.powerset, w C T = 1) :
    ProbabilityTheory.IsStochasticMatrix (combinedHoudayerMHKernel G J h β w) := by
  have hP_nn : ∀ r₁ r₂, 0 ≤ pairSingleFlipMHKernel G J h β r₁ r₂ := fun r₁ r₂ ↦
    mul_nonneg (mhKernel_nonneg (boltzmannDist_nonneg G J h β) (singleFlipProposal_nonneg V) _ _)
      (mhKernel_nonneg (boltzmannDist_nonneg G J h β) (singleFlipProposal_nonneg V) _ _)
  have hP_sum : ∀ r₁, ∑ r₂ : (V → Bool) × (V → Bool), pairSingleFlipMHKernel G J h β r₁ r₂ = 1 :=
    fun r₁ ↦ by
      simp_rw [pairSingleFlipMHKernel_def, Fintype.sum_prod_type, ← Finset.sum_mul_sum,
        sum_mhKernel_eq_one _ (sum_singleFlipProposal_eq_one V), mul_one]
  refine ⟨fun p q ↦ ?_, fun p ↦ ?_⟩
  · rw [combinedHoudayerMHKernel_def, Matrix.mul_apply]
    exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (hP_nn p u) (houdayerClusterKernel_nonneg G hw u q)
  · rw [combinedHoudayerMHKernel_def]
    simp_rw [Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_houdayerClusterKernel_eq_one G hw_sum, mul_one, hP_sum p]

/-- `pairBoltzmannDist G J h β` is stationary under `combinedHoudayerMHKernel G J h β w`. -/
theorem isStationaryMeasure_combinedHoudayerMHKernel {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ)
    {w : Finset (Finset V) → Finset (Finset V) → ℝ}
    (hw_sum : ∀ C, ∑ T ∈ C.powerset, w C T = 1) :
    ProbabilityTheory.IsStationaryMeasure (combinedHoudayerMHKernel G J h β w)
      (pairBoltzmannDist G J h β) :=
  funext fun q ↦ sum_pairBoltzmannDist_mul_combinedHoudayerMHKernel G J h β hw_sum q

/-- `combinedHoudayerMHKernel G J h β w` is primitive (`Matrix.IsPrimitive`) when `0 < β`,
the Hamiltonian is non-constant, and `0 < w C ∅`. -/
theorem isPrimitive_combinedHoudayerMHKernel {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {J : Sym2 V → ℝ} {h : V → ℝ} {β : ℝ} (hβ : 0 < β)
    (hH : ∃ ω₁ ω₂ : V → Bool,
      graphHamiltonian G J h (spinReal ω₁) ≠ graphHamiltonian G J h (spinReal ω₂))
    {w : Finset (Finset V) → Finset (Finset V) → ℝ}
    (hw : ∀ C T, T ∈ C.powerset → 0 ≤ w C T) (hw0 : ∀ C, 0 < w C ∅) :
    (combinedHoudayerMHKernel G J h β w).IsPrimitive := by
  have hne_V : Nonempty V := by
    by_contra hno; rw [not_nonempty_iff] at hno
    obtain ⟨ω₁, ω₂, hne⟩ := hH
    exact hne (congrArg (graphHamiltonian G J h ∘ spinReal) (Subsingleton.elim ω₁ ω₂))
  have hP_nn : ∀ r₁ r₂, 0 ≤ pairSingleFlipMHKernel G J h β r₁ r₂ := fun r₁ r₂ ↦
    mul_nonneg (mhKernel_nonneg (boltzmannDist_nonneg G J h β) (singleFlipProposal_nonneg V) _ _)
      (mhKernel_nonneg (boltzmannDist_nonneg G J h β) (singleFlipProposal_nonneg V) _ _)
  refine ⟨fun p q ↦ ?_,
    2 * Fintype.card V, Nat.mul_pos (by decide) Fintype.card_pos, fun p q ↦
      combinedHoudayerMHKernel_pow_pos hβ hH hw hw0 le_rfl p q⟩
  rw [combinedHoudayerMHKernel_def, Matrix.mul_apply]
  exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (hP_nn p u) (houdayerClusterKernel_nonneg G hw u q)

/-- `combinedHoudayerMHKernel G J h β w` is irreducible (`Matrix.IsIrreducible`) when `0 < β`,
the Hamiltonian is non-constant, and `0 < w C ∅`. -/
theorem isIrreducible_combinedHoudayerMHKernel {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {J : Sym2 V → ℝ} {h : V → ℝ} {β : ℝ} (hβ : 0 < β)
    (hH : ∃ ω₁ ω₂ : V → Bool,
      graphHamiltonian G J h (spinReal ω₁) ≠ graphHamiltonian G J h (spinReal ω₂))
    {w : Finset (Finset V) → Finset (Finset V) → ℝ}
    (hw : ∀ C T, T ∈ C.powerset → 0 ≤ w C T) (hw0 : ∀ C, 0 < w C ∅) :
    (combinedHoudayerMHKernel G J h β w).IsIrreducible :=
  (isPrimitive_combinedHoudayerMHKernel hβ hH hw hw0).isIrreducible

/-- `combinedHoudayerMHKernel G J h β w` is aperiodic (`Matrix.IsAperiodic`) when `0 < β`,
the Hamiltonian is non-constant, and `0 < w C ∅`. -/
theorem isAperiodic_combinedHoudayerMHKernel {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {J : Sym2 V → ℝ} {h : V → ℝ} {β : ℝ} (hβ : 0 < β)
    (hH : ∃ ω₁ ω₂ : V → Bool,
      graphHamiltonian G J h (spinReal ω₁) ≠ graphHamiltonian G J h (spinReal ω₂))
    {w : Finset (Finset V) → Finset (Finset V) → ℝ}
    (hw : ∀ C T, T ∈ C.powerset → 0 ≤ w C T) (hw0 : ∀ C, 0 < w C ∅) :
    (combinedHoudayerMHKernel G J h β w).IsAperiodic :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp
    (isPrimitive_combinedHoudayerMHKernel hβ hH hw hw0)).2

/-- **Total-variation ergodicity of the combined single-flip + Houdayer MCMC chain**: for every
finite graph `G` with non-constant Ising Hamiltonian, `0 < β`, and cluster law `w` satisfying
`0 < w C ∅`, the worst-case total variation distance to `pairBoltzmannDist G J h β` converges
to `0` as `t → ∞`. -/
theorem tendsto_maxTvDist_combinedHoudayerMHKernel {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {J : Sym2 V → ℝ} {h : V → ℝ} {β : ℝ} (hβ : 0 < β)
    (hH : ∃ ω₁ ω₂ : V → Bool,
      graphHamiltonian G J h (spinReal ω₁) ≠ graphHamiltonian G J h (spinReal ω₂))
    {w : Finset (Finset V) → Finset (Finset V) → ℝ}
    (hw : ∀ C T, T ∈ C.powerset → 0 ≤ w C T) (hw_sum : ∀ C, ∑ T ∈ C.powerset, w C T = 1)
    (hw0 : ∀ C, 0 < w C ∅) :
    Filter.Tendsto
      ((combinedHoudayerMHKernel G J h β w).maxTvDist (pairBoltzmannDist G J h β))
      Filter.atTop (nhds 0) := by
  have _ : Nonempty V := by
    by_contra hno; rw [not_nonempty_iff] at hno
    obtain ⟨ω₁, ω₂, hne⟩ := hH
    exact hne (congrArg (graphHamiltonian G J h ∘ spinReal) (Subsingleton.elim ω₁ ω₂))
  exact (isPrimitive_combinedHoudayerMHKernel hβ hH hw hw0).tendsto_maxTvDist
    (isStochasticMatrix_combinedHoudayerMHKernel G J h β hw hw_sum)
    (isStationaryMeasure_combinedHoudayerMHKernel G J h β hw_sum)
    (isProbDist_pairBoltzmannDist G J h β)

end CanonicalMCMCBridges

end Papers.arxiv_2211_11556
