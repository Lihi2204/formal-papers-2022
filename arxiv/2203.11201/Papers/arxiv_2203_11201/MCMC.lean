module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoze Wu, Aleksandar Zeljić, Guy Katz,
   Clark Barrett, "Efficient Neural Network Analysis with Sum-of-Infeasibilities",
   arXiv:2203.11201 (v1), https://arxiv.org/abs/2203.11201. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11201.Relaxation
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import TauCeti.Probability.MarkovChain.FiniteEntrance
public import TauCeti.Probability.Kernel.Reachability

/-!
# Metropolis–Hastings Sampling over Phase Patterns and Convergence

Formalizes the Boltzmann target weights, Metropolis acceptance ratio, symmetric single-ReLU-flip
proposal kernel, and Metropolis–Hastings Markov kernel (`deepSoIMHKernel`) built on
`ProbabilityTheory.mhKernel` (`PaperLib.Probability.MonteCarlo.MetropolisHastings`), together
with detailed balance, stationarity, counting-measure irreducibility, and the almost-sure hitting
and limit-probability-1 convergence theorem of Appendix C.

## Main declarations

- `patternCost`, `boltzmannWeight`, `boltzmannNormalizedTarget`: pattern cost `cost(f_π, \rlx{φ})`,
  unnormalized Boltzmann weight `exp(-β * cost)`, and normalized probability distribution.
- `boltzmannAcceptProb_eq_metropolisRatio`, `boltzmannAcceptProb_eq_one_of_le`,
  `boltzmannAcceptProb_pos`: exact Metropolis ratio `min(1, exp(-β * (c' - c)))`, greedy
  acceptance of non-increasing proposals (`0 ≤ β`), and universal positivity.
- `singleFlip`, `singleFlipProposalDensity`, `singleFlipProposalKernel`: single-ReLU-flip
  proposal distribution and its symmetry and Markov normalization.
- `deepSoIMHKernel`, `isReversible_deepSoIMHKernel`, `invariant_deepSoIMHKernel`:
  Metropolis–Hastings kernel via `ProbabilityTheory.mhKernel`, detailed balance, and stationarity.
- `deepSoIMHKernel_reaches`, `isIrreducible_deepSoIMHKernel`: finite-step reachability by Hamming
  distance and irreducibility with respect to counting measure.
- `ae_hittingAfter_ne_top_deepSoIMH`, `tendsto_prob_ever_samples_pattern_one`,
  `tendsto_prob_ever_samples_phaseCostFun_one`: Appendix C convergence theorem establishing that
  the probability of ever sampling any target activation pattern or phase pattern `s ∈ S_soi`
  converges to `1`.

## Source correspondence

From `arXiv:2203.11201v1`, Sections 4.2, 5.1, and Appendix C (`31soi.tex`, `32complete.tex`,
`90appendix.tex`):
- `31soi.tex:255-275`: `boltzmannWeight`, `boltzmannNormalizedTarget`,
  `boltzmannAcceptProb_eq_metropolisRatio`, `boltzmannAcceptProb_eq_one_of_le`.
- `32complete.tex:87-94`: `singleFlip`, `singleFlipProposalDensity`, `singleFlipProposalKernel`,
  `deepSoIMHKernel`, `instIsMarkovKernelDeepSoIMH`.
- `90appendix.tex:244-265` (Appendix C, , Theorem 1 of Appendix C — the second
  theorem of the paper): `deepSoIMHKernel_reaches`, `isIrreducible_deepSoIMHKernel`,
  `ae_hittingAfter_ne_top_deepSoIMH`, `tendsto_prob_ever_samples_pattern_one`,
  `tendsto_prob_ever_samples_phaseCostFun_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_11201

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal BigOperators

/-! ### 1. Boltzmann Weights and the Metropolis Acceptance Ratio -/

section BoltzmannAndMetropolis

variable {N : Type*} [Fintype N] (net : ReluNetwork N)

/-- Optimal phase-pattern objective value `costOf net (phaseCostFun net π)` over the Planet
feasible set `{α | PlanetModels q b α}`. -/
noncomputable def patternCost (q : VerificationQuery net) (b : NeuronBounds net)
    (π : ActivationPattern net) : ℝ :=
  costOf net (phaseCostFun net π) {α : Assignment net | PlanetModels q b α}

lemma patternCost_def (q : VerificationQuery net) (b : NeuronBounds net)
    (π : ActivationPattern net) :
    patternCost net q b π =
      costOf net (phaseCostFun net π) {α : Assignment net | PlanetModels q b α} :=
  rfl

/-- Unnormalized Boltzmann target weight `exp(-β * patternCost net q b π)` in `ℝ≥0∞`. -/
noncomputable def boltzmannWeight (q : VerificationQuery net) (b : NeuronBounds net)
    (β : ℝ) (π : ActivationPattern net) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-β * patternCost net q b π))

lemma boltzmannWeight_def (q : VerificationQuery net) (b : NeuronBounds net)
    (β : ℝ) (π : ActivationPattern net) :
    boltzmannWeight net q b β π =
      ENNReal.ofReal (Real.exp (-β * patternCost net q b π)) :=
  rfl

@[simp]
lemma boltzmannWeight_pos (q : VerificationQuery net) (b : NeuronBounds net)
    (β : ℝ) (π : ActivationPattern net) : 0 < boltzmannWeight net q b β π :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

lemma boltzmannWeight_ne_zero (q : VerificationQuery net) (b : NeuronBounds net)
    (β : ℝ) (π : ActivationPattern net) : boltzmannWeight net q b β π ≠ 0 :=
  (boltzmannWeight_pos net q b β π).ne'

lemma boltzmannWeight_ne_top (q : VerificationQuery net) (b : NeuronBounds net)
    (β : ℝ) (π : ActivationPattern net) : boltzmannWeight net q b β π ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- Measurability of `boltzmannWeight net q b β` on `ActivationPattern net`. -/
theorem measurable_boltzmannWeight (q : VerificationQuery net) (b : NeuronBounds net) (β : ℝ) :
    Measurable (boltzmannWeight net q b β) :=
  fun s _ ↦ (Set.toFinite (boltzmannWeight net q b β ⁻¹' s)).measurableSet

/-- Normalized Boltzmann probability measure `p(π) = Z⁻¹ exp(-β * patternCost net q b π)` over
`ActivationPattern net`. -/
noncomputable def boltzmannNormalizedTarget (q : VerificationQuery net) (b : NeuronBounds net)
    (β : ℝ) : Measure (ActivationPattern net) :=
  ProbabilityTheory.normalizedDensityMeasure Measure.count (boltzmannWeight net q b β)

/-- `boltzmannNormalizedTarget` is always a probability measure because `ActivationPattern net`
is finite and nonempty and every weight is strictly positive and finite. -/
theorem isProbabilityMeasure_boltzmannNormalizedTarget (q : VerificationQuery net)
    (b : NeuronBounds net) (β : ℝ) :
    IsProbabilityMeasure (boltzmannNormalizedTarget net q b β) := by
  refine ProbabilityTheory.isProbabilityMeasure_normalizedDensityMeasure ?_ ?_
  · classical
    rw [lintegral_count, tsum_fintype]
    have hπ₀ : ActivationPattern net := fun _ ↦ .active
    exact lt_of_lt_of_le (boltzmannWeight_pos net q b β hπ₀)
      (Finset.single_le_sum (fun π _ ↦ (boltzmannWeight_pos net q b β π).le)
        (Finset.mem_univ hπ₀))
  · classical
    rw [lintegral_count, tsum_fintype]
    exact ne_of_lt (ENNReal.sum_lt_top.mpr fun π _ ↦
      lt_top_iff_ne_top.mpr (boltzmannWeight_ne_top net q b β π))

/-- Exact Metropolis ratio formula:
`targetRatioAcceptProb (boltzmannWeight ...) π π' = min 1 (exp(-β * (c' - c)))`. -/
theorem boltzmannAcceptProb_eq_metropolisRatio (q : VerificationQuery net) (b : NeuronBounds net)
    (β : ℝ) (π π' : ActivationPattern net) :
    ProbabilityTheory.targetRatioAcceptProb (boltzmannWeight net q b β) π π' =
      ENNReal.ofReal (min 1
        (Real.exp (-β * (patternCost net q b π' - patternCost net q b π)))) := by
  have hne := boltzmannWeight_ne_zero net q b β π
  rw [ProbabilityTheory.targetRatioAcceptProb_of_ne_zero hne, boltzmannWeight_def,
    boltzmannWeight_def, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_min]
  congr 3
  ring

/-- Every proposal that does not increase cost is accepted with probability `1` whenever `0 ≤ β`. -/
theorem boltzmannAcceptProb_eq_one_of_le (q : VerificationQuery net) (b : NeuronBounds net)
    {β : ℝ} (hβ : 0 ≤ β) {π π' : ActivationPattern net}
    (hle : patternCost net q b π' ≤ patternCost net q b π) :
    ProbabilityTheory.targetRatioAcceptProb (boltzmannWeight net q b β) π π' = 1 := by
  rw [boltzmannAcceptProb_eq_metropolisRatio]
  have hexp : 1 ≤ Real.exp (-β * (patternCost net q b π' - patternCost net q b π)) := by
    rw [Real.one_le_exp_iff]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hβ) (sub_nonpos.mpr hle)
  rw [min_eq_left hexp, ENNReal.ofReal_one]

/-- The Metropolis acceptance probability between any two activation patterns is strictly positive.
-/
theorem boltzmannAcceptProb_pos (q : VerificationQuery net) (b : NeuronBounds net) (β : ℝ)
    (π π' : ActivationPattern net) :
    0 < ProbabilityTheory.targetRatioAcceptProb (boltzmannWeight net q b β) π π' := by
  rw [boltzmannAcceptProb_eq_metropolisRatio, ENNReal.ofReal_pos]
  exact lt_min zero_lt_one (Real.exp_pos _)

end BoltzmannAndMetropolis

/-! ### 2. Symmetric Single-ReLU-Flip Proposal Distribution -/

section SingleFlipProposal

variable {N : Type*} (net : ReluNetwork N)

/-- Flip the phase of a single intermediate ReLU neuron `r` in activation pattern `π`. -/
def singleFlip [DecidableEq N] (π : ActivationPattern net) (r : net.ReluNeuron) :
    ActivationPattern net :=
  Function.update π r (π r).flip

lemma singleFlip_def [DecidableEq N] (π : ActivationPattern net) (r : net.ReluNeuron) :
    singleFlip net π r = Function.update π r (π r).flip :=
  rfl

@[simp, grind =]
lemma singleFlip_apply_self [DecidableEq N] (π : ActivationPattern net) (r : net.ReluNeuron) :
    singleFlip net π r r = (π r).flip := by
  simp [singleFlip]

@[simp, grind =]
lemma singleFlip_apply_ne [DecidableEq N] (π : ActivationPattern net) {r r' : net.ReluNeuron}
    (hne : r' ≠ r) : singleFlip net π r r' = π r' := by
  simp [singleFlip, hne]

@[simp, grind =]
theorem singleFlip_singleFlip [DecidableEq N] (π : ActivationPattern net) (r : net.ReluNeuron) :
    singleFlip net (singleFlip net π r) r = π := by
  funext s
  by_cases hs : s = r
  · subst hs; simp
  · simp [hs]

theorem singleFlip_ne_self [DecidableEq N] (π : ActivationPattern net) (r : net.ReluNeuron) :
    singleFlip net π r ≠ π := by
  intro h
  have h0 := congrFun h r
  rw [singleFlip_apply_self] at h0
  exact ReluPhase.flip_ne_self (π r) h0

theorem singleFlip_injective [DecidableEq N] (π : ActivationPattern net) :
    Function.Injective (singleFlip net π) := by
  intro r₁ r₂ heq
  by_contra hne
  have h1 := congrFun heq r₁
  rw [singleFlip_apply_self, singleFlip_apply_ne net π hne] at h1
  exact ReluPhase.flip_ne_self (π r₁) h1

/-- Symmetric proposal density `q(π, π')` with respect to counting measure: picks a ReLU neuron
`r` uniformly at random and flips its phase (defaulting to `1` on the unique pattern when
`net.ReluNeuron` is empty). -/
noncomputable def singleFlipProposalDensity [Fintype N] [DecidableEq N]
    (π π' : ActivationPattern net) : ℝ≥0∞ :=
  if 0 < Fintype.card net.ReluNeuron then
    if ∃ r : net.ReluNeuron, π' = singleFlip net π r then
      (Fintype.card net.ReluNeuron : ℝ≥0∞)⁻¹
    else 0
  else 1

lemma singleFlipProposalDensity_def [Fintype N] [DecidableEq N]
    (π π' : ActivationPattern net) :
    singleFlipProposalDensity net π π' =
      if 0 < Fintype.card net.ReluNeuron then
        if ∃ r : net.ReluNeuron, π' = singleFlip net π r then
          (Fintype.card net.ReluNeuron : ℝ≥0∞)⁻¹
        else 0
      else 1 :=
  rfl

/-- Symmetry of the single-ReLU-flip proposal density: `q(π, π') = q(π', π)`. -/
theorem singleFlipProposalDensity_symm [Fintype N] [DecidableEq N]
    (π π' : ActivationPattern net) :
    singleFlipProposalDensity net π π' = singleFlipProposalDensity net π' π := by
  dsimp [singleFlipProposalDensity]
  split_ifs with hne h1 h2 h2
  · rfl
  · exfalso
    obtain ⟨r, rfl⟩ := h1
    exact h2 ⟨r, (singleFlip_singleFlip net π r).symm⟩
  · exfalso
    obtain ⟨r, rfl⟩ := h2
    exact h1 ⟨r, (singleFlip_singleFlip net π' r).symm⟩
  · rfl
  · rfl

theorem singleFlipProposalDensity_ne_top [Fintype N] [DecidableEq N]
    (π π' : ActivationPattern net) : singleFlipProposalDensity net π π' ≠ ⊤ := by
  dsimp [singleFlipProposalDensity]
  split_ifs with hne h1
  · have hpos : (Fintype.card net.ReluNeuron : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr hne.ne'
    exact ENNReal.inv_ne_top.mpr hpos
  · exact ENNReal.zero_ne_top
  · exact ENNReal.one_ne_top

theorem singleFlipProposalDensity_singleFlip_pos [Fintype N] [DecidableEq N]
    (π : ActivationPattern net) (r : net.ReluNeuron) :
    0 < singleFlipProposalDensity net π (singleFlip net π r) := by
  dsimp [singleFlipProposalDensity]
  have hcard : 0 < Fintype.card net.ReluNeuron := Fintype.card_pos_iff.mpr ⟨r⟩
  rw [ite_eq_left hcard, ite_eq_left ⟨r, rfl⟩, ENNReal.inv_pos]
  exact ENNReal.natCast_ne_top _

theorem measurable_singleFlipProposalDensity [Fintype N] [DecidableEq N] :
    Measurable (Function.uncurry (singleFlipProposalDensity net)) :=
  fun s _ ↦ (Set.toFinite (Function.uncurry (singleFlipProposalDensity net) ⁻¹' s)).measurableSet

/-- Normalization of the single-flip proposal density under counting measure: total mass equals
`1` from every starting pattern `π`. -/
theorem lintegral_singleFlipProposalDensity_eq_one [Fintype N] [DecidableEq N]
    (π : ActivationPattern net) :
    ∫⁻ π', singleFlipProposalDensity net π π' ∂Measure.count = 1 := by
  rw [lintegral_count, tsum_fintype]
  by_cases hne : 0 < Fintype.card net.ReluNeuron
  · have hsum :
        (∑ π' : ActivationPattern net, singleFlipProposalDensity net π π') =
          ∑ π' ∈ Finset.univ.image (singleFlip net π),
            (Fintype.card net.ReluNeuron : ℝ≥0∞)⁻¹ := by
      calc (∑ π' : ActivationPattern net, singleFlipProposalDensity net π π')
          = ∑ π' : ActivationPattern net,
              if π' ∈ Finset.univ.image (singleFlip net π) then
                (Fintype.card net.ReluNeuron : ℝ≥0∞)⁻¹
              else 0 := by
            refine Finset.sum_congr rfl fun π' _ ↦ ?_
            dsimp [singleFlipProposalDensity]
            rw [ite_eq_left hne]
            simp [eq_comm]
        _ = ∑ π' ∈ Finset.univ.image (singleFlip net π),
              (Fintype.card net.ReluNeuron : ℝ≥0∞)⁻¹ := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsum, Finset.sum_const, Finset.card_image_of_injective _ (singleFlip_injective net π),
      Finset.card_univ, nsmul_eq_mul]
    have hcard_pos : (Fintype.card net.ReluNeuron : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr hne.ne'
    exact ENNReal.mul_inv_cancel hcard_pos (ENNReal.natCast_ne_top _)
  · have hzero : Fintype.card net.ReluNeuron = 0 := Nat.eq_zero_of_not_pos hne
    have hcard : Fintype.card (ActivationPattern net) = 1 := by
      rw [card_activationPattern, hzero, pow_zero]
    have hsum : (∑ π' : ActivationPattern net, singleFlipProposalDensity net π π') =
        ∑ _ : ActivationPattern net, (1 : ℝ≥0∞) := by
      refine Finset.sum_congr rfl fun π' _ ↦ ?_
      dsimp [singleFlipProposalDensity]
      exact ite_eq_right hne
    rw [hsum, Finset.sum_const, Finset.card_univ, hcard, one_nsmul]

/-- The single-ReLU-flip Markov proposal kernel on `ActivationPattern net`. -/
noncomputable def singleFlipProposalKernel [Fintype N] [DecidableEq N] :
    Kernel (ActivationPattern net) (ActivationPattern net) :=
  ProbabilityTheory.proposalDensityKernel Measure.count (singleFlipProposalDensity net)

instance instIsMarkovKernelSingleFlipProposal [Fintype N] [DecidableEq N] :
    IsMarkovKernel (singleFlipProposalKernel net) :=
  ProbabilityTheory.isMarkovKernel_proposalDensityKernel Measure.count
    (measurable_singleFlipProposalDensity net) (lintegral_singleFlipProposalDensity_eq_one net)

end SingleFlipProposal

/-! ### 3. DeepSoI Metropolis–Hastings Kernel, Detailed Balance, and Convergence -/

section DeepSoIMHKernel

variable {N : Type*} [Fintype N] [DecidableEq N] (net : ReluNetwork N)

/-- The `DeepSoI` Metropolis–Hastings transition kernel on `ActivationPattern net` constructed via
`ProbabilityTheory.mhKernel` (`PaperLib.Probability.MonteCarlo.MetropolisHastings`). -/
noncomputable def deepSoIMHKernel (q : VerificationQuery net) (b : NeuronBounds net)
    (β : ℝ) : Kernel (ActivationPattern net) (ActivationPattern net) :=
  ProbabilityTheory.mhKernel Measure.count (boltzmannWeight net q b β)
    (singleFlipProposalDensity net)

lemma deepSoIMHKernel_def (q : VerificationQuery net) (b : NeuronBounds net) (β : ℝ) :
    deepSoIMHKernel net q b β =
      ProbabilityTheory.mhKernel Measure.count (boltzmannWeight net q b β)
        (singleFlipProposalDensity net) :=
  rfl

instance instIsMarkovKernelDeepSoIMH (q : VerificationQuery net) (b : NeuronBounds net) (β : ℝ) :
    IsMarkovKernel (deepSoIMHKernel net q b β) :=
  ProbabilityTheory.isMarkovKernel_mhKernel Measure.count (measurable_boltzmannWeight net q b β)
    (measurable_singleFlipProposalDensity net) (lintegral_singleFlipProposalDensity_eq_one net)

/-- Reduction of `deepSoIMHKernel` to the symmetric target-ratio accept–reject kernel. -/
theorem deepSoIMHKernel_eq_acceptReject (q : VerificationQuery net) (b : NeuronBounds net)
    (β : ℝ) :
    deepSoIMHKernel net q b β =
      ProbabilityTheory.acceptRejectKernel (singleFlipProposalKernel net)
        (ProbabilityTheory.targetRatioAcceptProb (boltzmannWeight net q b β)) :=
  ProbabilityTheory.mhKernel_eq_acceptRejectKernel_of_symm Measure.count
    (measurable_boltzmannWeight net q b β) (measurable_singleFlipProposalDensity net)
    (singleFlipProposalDensity_symm net) (singleFlipProposalDensity_ne_top net)

/-- Exact correspondence between `mhAcceptProb` of `deepSoIMHKernel` and the Metropolis ratio on
every single-flip neighbor. -/
theorem mhAcceptProb_boltzmann_eq_metropolisRatio (q : VerificationQuery net)
    (b : NeuronBounds net) (β : ℝ) (π : ActivationPattern net) (r : net.ReluNeuron) :
    ProbabilityTheory.mhAcceptProb (boltzmannWeight net q b β) (singleFlipProposalDensity net)
        π (singleFlip net π r) =
      ENNReal.ofReal (min 1 (Real.exp (-β * (patternCost net q b (singleFlip net π r) -
        patternCost net q b π)))) := by
  rw [ProbabilityTheory.mhAcceptProb_eq_targetRatioAcceptProb_of_symm
    (singleFlipProposalDensity_symm net _ _) (singleFlipProposalDensity_singleFlip_pos net π r)
    (singleFlipProposalDensity_ne_top net _ _), boltzmannAcceptProb_eq_metropolisRatio]

/-- Detailed balance (reversibility) of `deepSoIMHKernel` with respect to the normalized Boltzmann
distribution `boltzmannNormalizedTarget`. -/
theorem isReversible_deepSoIMHKernel (q : VerificationQuery net) (b : NeuronBounds net) (β : ℝ) :
    (deepSoIMHKernel net q b β).IsReversible (boltzmannNormalizedTarget net q b β) :=
  ProbabilityTheory.isReversible_mhKernel_normalizedDensityMeasure Measure.count
    (measurable_boltzmannWeight net q b β) (measurable_singleFlipProposalDensity net)
    (boltzmannWeight_ne_top net q b β) (singleFlipProposalDensity_ne_top net)

/-- Stationarity of the Boltzmann distribution `boltzmannNormalizedTarget` under `deepSoIMHKernel`.
-/
theorem invariant_deepSoIMHKernel (q : VerificationQuery net) (b : NeuronBounds net) (β : ℝ) :
    (deepSoIMHKernel net q b β).Invariant (boltzmannNormalizedTarget net q b β) :=
  ProbabilityTheory.invariant_mhKernel_normalizedDensityMeasure Measure.count
    (measurable_boltzmannWeight net q b β) (measurable_singleFlipProposalDensity net)
    (boltzmannWeight_ne_top net q b β) (singleFlipProposalDensity_ne_top net)
    (lintegral_singleFlipProposalDensity_eq_one net)

/-- Every single-ReLU flip has strictly positive one-step transition probability under
`deepSoIMHKernel`. -/
theorem deepSoIMHKernel_singleFlip_pos (q : VerificationQuery net) (b : NeuronBounds net)
    (β : ℝ) (π : ActivationPattern net) (r : net.ReluNeuron) :
    0 < deepSoIMHKernel net q b β π {singleFlip net π r} := by
  let π' := singleFlip net π r
  have hα : Measurable (Function.uncurry
      (ProbabilityTheory.targetRatioAcceptProb (boltzmannWeight net q b β))) :=
    ProbabilityTheory.measurable_uncurry_targetRatioAcceptProb
      (measurable_boltzmannWeight net q b β)
  rw [deepSoIMHKernel_eq_acceptReject,
    ProbabilityTheory.acceptRejectKernel_apply' _ hα π (measurableSet_singleton π')]
  refine lt_of_lt_of_le ?_ le_self_add
  rw [lintegral_singleton]
  have hprop : singleFlipProposalKernel net π {π'} = singleFlipProposalDensity net π π' := by
    rw [singleFlipProposalKernel,
      ProbabilityTheory.proposalDensityKernel_apply' Measure.count
        (measurable_singleFlipProposalDensity net) π {π'},
      lintegral_singleton, Measure.count_singleton, mul_one]
  rw [hprop]
  exact ENNReal.mul_pos (boltzmannAcceptProb_pos net q b β π π').ne'
    (singleFlipProposalDensity_singleFlip_pos net π r).ne'

/-- Mutual reachability (ergodicity): any activation pattern `π₂` is reachable in finite steps from
any activation pattern `π₁` under `deepSoIMHKernel`. -/
theorem deepSoIMHKernel_reaches (q : VerificationQuery net) (b : NeuronBounds net) (β : ℝ)
    (π₁ π₂ : ActivationPattern net) :
    (deepSoIMHKernel net q b β).Reaches π₁ π₂ := by
  have h : ∀ (k : ℕ) (π : ActivationPattern net),
      (Finset.univ.filter (fun r : net.ReluNeuron ↦ π r ≠ π₂ r)).card = k →
        (deepSoIMHKernel net q b β).Reaches π π₂ := by
    intro k
    induction k with
    | zero =>
      intro π hk
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hk
      have heq : π = π₂ := funext fun r ↦ not_not.mp (hk (Finset.mem_univ r))
      subst heq
      exact ProbabilityTheory.Kernel.Reaches.refl π
    | succ k ih =>
      intro π hk
      have hne : (Finset.univ.filter (fun r : net.ReluNeuron ↦ π r ≠ π₂ r)).Nonempty :=
        Finset.card_pos.mp (hk ▸ Nat.succ_pos k)
      obtain ⟨r₀, hr₀⟩ := hne
      have hr₀_ne : π r₀ ≠ π₂ r₀ := (Finset.mem_filter.mp hr₀).2
      let π' := singleFlip net π r₀
      have hstep : (deepSoIMHKernel net q b β).Reaches π π' :=
        ProbabilityTheory.Kernel.reaches_of_pos
          (deepSoIMHKernel_singleFlip_pos net q b β π r₀)
      have hflip : π' r₀ = π₂ r₀ := by
        dsimp [π']
        rw [singleFlip_apply_self]
        cases hp1 : π r₀ <;> cases hp2 : π₂ r₀ <;> simp_all
      have hsub : Finset.univ.filter (fun r : net.ReluNeuron ↦ π' r ≠ π₂ r) =
          (Finset.univ.filter (fun r : net.ReluNeuron ↦ π r ≠ π₂ r)).erase r₀ := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hrr : r = r₀
        · subst hrr
          simp [hflip]
        · have hpr : π' r = π r := singleFlip_apply_ne net π hrr
          simp [hrr, hpr]
      have hcard : (Finset.univ.filter (fun r : net.ReluNeuron ↦ π' r ≠ π₂ r)).card = k := by
        rw [hsub, Finset.card_erase_of_mem hr₀, hk, Nat.succ_sub_one]
      exact hstep.trans (ih π' hcard)
  exact h _ π₁ rfl

/-- Counting-measure irreducibility of `deepSoIMHKernel` on `ActivationPattern net`. -/
theorem isIrreducible_deepSoIMHKernel (q : VerificationQuery net) (b : NeuronBounds net)
    (β : ℝ) : (deepSoIMHKernel net q b β).IsIrreducible Measure.count :=
  ProbabilityTheory.Kernel.isIrreducible_count_iff_forall_reaches.mpr
    (deepSoIMHKernel_reaches net q b β)

/-- Almost-sure finite hitting time: from any initial distribution `ν`, the Metropolis–Hastings
Markov chain hits every target activation pattern `s` in finite time almost surely. -/
theorem ae_hittingAfter_ne_top_deepSoIMH (q : VerificationQuery net) (b : NeuronBounds net)
    (β : ℝ) (ν : Measure (ActivationPattern net)) (s : ActivationPattern net) :
    ∀ᵐ ω ∂markovChainLaw ν (deepSoIMHKernel net q b β),
      MeasureTheory.hittingAfter (fun n w ↦ w n) {s} 0 ω ≠ ⊤ :=
  ProbabilityTheory.Kernel.ae_hittingAfter_ne_top_of_finite (deepSoIMHKernel net q b β)
    (measurableSet_singleton s)
    (fun x ↦ (ProbabilityTheory.Kernel.reaches_def x s).mp
      (deepSoIMHKernel_reaches net q b β x s))
    ν

/-- The event that an activation pattern `s` is sampled at some finite step has probability `1`. -/
theorem prob_ever_hits_eq_one_deepSoIMH (q : VerificationQuery net) (b : NeuronBounds net)
    (β : ℝ) (ν : Measure (ActivationPattern net)) [IsProbabilityMeasure ν]
    (s : ActivationPattern net) :
    markovChainLaw ν (deepSoIMHKernel net q b β) {ω | ∃ k : ℕ, ω k = s} = 1 := by
  have hae := ae_hittingAfter_ne_top_deepSoIMH net q b β ν s
  rw [ae_iff] at hae
  have hcompl_eq : {ω : ℕ → ActivationPattern net | ∃ k : ℕ, ω k = s}ᶜ =
      {ω : ℕ → ActivationPattern net |
        ¬ (MeasureTheory.hittingAfter (fun n w ↦ w n) {s} 0 ω ≠ ⊤)} := by
    ext ω
    simp [MeasureTheory.hittingAfter_eq_top_iff]
  have hm' : MeasurableSet {ω : ℕ → ActivationPattern net | ∃ k : ℕ, ω k = s} := by
    have hm0 : MeasurableSet
        (⋃ k : ℕ, (fun ω : ℕ → ActivationPattern net ↦ ω k) ⁻¹' {s}) :=
      MeasurableSet.iUnion fun k ↦
        (measurableSet_singleton s).preimage (measurable_pi_apply k)
    convert hm0 using 1
    ext ω
    simp
  have hcompl : markovChainLaw ν (deepSoIMHKernel net q b β)
      {ω : ℕ → ActivationPattern net | ∃ k : ℕ, ω k = s}ᶜ = 0 := by
    rw [hcompl_eq]
    exact hae
  rw [← compl_compl {ω : ℕ → ActivationPattern net | ∃ k : ℕ, ω k = s},
    measure_compl hm'.compl (measure_ne_top _ _), measure_univ, hcompl, tsub_zero]

/-- Under any initial probability distribution `ν`, the probability that the `DeepSoI`
Metropolis–Hastings Markov chain samples an arbitrary activation pattern `s` within the first `n`
steps converges to `1` as `n → ∞`. -/
theorem tendsto_prob_ever_samples_pattern_one (q : VerificationQuery net) (b : NeuronBounds net)
    (β : ℝ) (ν : Measure (ActivationPattern net)) [IsProbabilityMeasure ν]
    (s : ActivationPattern net) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (markovChainLaw ν (deepSoIMHKernel net q b β)).real {ω | ∃ k ≤ n, ω k = s})
      Filter.atTop (nhds 1) := by
  let A : ℕ → Set (ℕ → ActivationPattern net) := fun n ↦ {ω | ∃ k ≤ n, ω k = s}
  have hmono : Monotone A := fun m n hmn ω ⟨k, hkm, hks⟩ ↦ ⟨k, hkm.trans hmn, hks⟩
  have hU : ⋃ n : ℕ, A n = {ω | ∃ k : ℕ, ω k = s} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A]
    exact ⟨fun ⟨_, k, _, h⟩ ↦ ⟨k, h⟩, fun ⟨k, h⟩ ↦ ⟨k, k, le_rfl, h⟩⟩
  have hlim : Filter.Tendsto
      (fun n ↦ markovChainLaw ν (deepSoIMHKernel net q b β) (A n)) Filter.atTop (nhds 1) := by
    have h1 := MeasureTheory.tendsto_measure_iUnion_atTop
      (μ := markovChainLaw ν (deepSoIMHKernel net q b β)) hmono
    rwa [hU, prob_ever_hits_eq_one_deepSoIMH net q b β ν s] at h1
  have hcomp := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim
  rw [ENNReal.toReal_one] at hcomp
  exact hcomp

/-- For every linear phase pattern `f ∈ phasePatternSet net` (`S_soi`), the probability that the
`DeepSoI` Metropolis–Hastings Markov chain samples a pattern inducing `f` within the first `n`
steps converges to `1` as `n → ∞`. -/
theorem tendsto_prob_ever_samples_phaseCostFun_one (q : VerificationQuery net)
    (b : NeuronBounds net) (β : ℝ) (ν : Measure (ActivationPattern net)) [IsProbabilityMeasure ν]
    {f : Assignment net → ℝ} (hf : f ∈ phasePatternSet net) :
    Filter.Tendsto
      (fun n : ℕ ↦ (markovChainLaw ν (deepSoIMHKernel net q b β)).real
        {ω | ∃ k ≤ n, phaseCostFun net (ω k) = f})
      Filter.atTop (nhds 1) := by
  obtain ⟨s, rfl⟩ := hf
  have heq : ∀ n : ℕ,
      {ω : ℕ → ActivationPattern net | ∃ k ≤ n, phaseCostFun net (ω k) = phaseCostFun net s} =
        {ω : ℕ → ActivationPattern net | ∃ k ≤ n, ω k = s} := fun n ↦ by
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact exists_congr fun k ↦ and_congr_right fun _ ↦ (phaseCostFun_injective net).eq_iff
  simp_rw [heq]
  exact tendsto_prob_ever_samples_pattern_one net q b β ν s

end DeepSoIMHKernel

end Papers.arxiv_2203_11201
