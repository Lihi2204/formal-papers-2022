# Efficient Neural Network Analysis with Sum-of-Infeasibilities (`arXiv:2203.11201v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, and verification algorithms from Haoze Wu, Aleksandar Zeljić, Guy Katz, and Clark Barrett, *Efficient Neural Network Analysis with Sum-of-Infeasibilities* (`arXiv:2203.11201v1`), **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Efficient Neural Network Analysis with Sum-of-Infeasibilities*
- **Author(s)**: Haoze Wu, Aleksandar Zeljić, Guy Katz, Clark Barrett
- **Copyright**: Copyright © 2022 Haoze Wu, Aleksandar Zeljić, Guy Katz, Clark Barrett (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.11201 (`arXiv:2203.11201v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, properties, theorems, and algorithmic correctness results in Sections 3, 4, 5, and Appendix C of `arXiv:2203.11201v1`:

- **Section 3 (Preliminaries & Algorithm 1)**: Layered feedforward/convolutional/residual ReLU networks (`ReluNetwork`), variable assignments and verification-as-satisfiability (`VerificationQuery`, `isSat_iff_not_holds`), the Planet linear relaxation (`reluTriangle`, `planetNeuronRel`, `planetRelaxation_sound_unsat`), and complete branch-and-bound verification (`completeSearch`, `completeSearch_sound_and_complete`).
- **Section 4.1 (Sum-of-Infeasibilities & Theorem 1)**: Condition 1 (`SoICondition`), individual ReLU infeasibility `reluError` (`E(n) = min(n^a - n^b, n^a)`), global SoI `soiFun`, proof of **Theorem 1** (`soi_satisfies_condition_one`), and the Eq. (5) rearrangement over `2 ^ |R(N)|` linear phase-pattern objectives (`phaseCostFun`, `soiFun_eq_sInf_phaseCostFun`, `sInf_soiFun_eq_sInf_costOf`).
- **Section 4.2 & Appendix C (MCMC Sampling & Convergence Theorem)**: Boltzmann distribution over phase patterns (`boltzmannNormalizedTarget`), Metropolis acceptance ratio (`boltzmannAcceptProb_eq_metropolisRatio`), symmetric single-ReLU-flip proposal kernel (`singleFlipProposalKernel`), the Metropolis–Hastings Markov kernel (`deepSoIMHKernel`) via `ProbabilityTheory.mhKernel`, detailed balance, stationarity, counting-measure irreducibility (`isIrreducible_deepSoIMHKernel`), almost-sure hitting, and the **Appendix C theorem** (`tendsto_prob_ever_samples_pattern_one`, `tendsto_prob_ever_samples_phaseCostFun_one`; numbered Theorem 1 in Appendix C, the second theorem of the paper).
- **Section 5 (DeepSoI & Pseudo-Impact Branching)**: Two-phase `DeepSoI` algorithm (Algorithm 2: `deepSoISolve`, `DeepSoIInvariant`, `deepSoISolve_sound`), existence of linear phase-pattern optima on compact feasible sets (`compactOptSat`), the EMA pseudo-impact branching heuristic (`emaUpdate`, `pseudoImpactRun`, `selectPseudoImpactRelu`, `selectBranchRelu`), and full soundness and completeness of Algorithm 1 instantiated with `DeepSoI` (`completeSearchWithDeepSoI_iff_isSat`).
- **Concrete Witnesses & Canonical Bridges**: Embedding `ReluNetwork.ofMLPSpec` of `TauCeti.Neuromanifold.MLPSpec` with exact forward evaluation (`evalPost_ofMLPSpec`, `evalOutput_ofMLPSpec`), joint instantiation of the main theorems (`twoLayerMLPSpec_theorems`), and explicit 4-neuron 3-layer residual ReLU network SAT/UNSAT witnesses (`resNet`, `resRelaxedAssign_planetSat`, `resExactSatAssign_witness`, `resQueryUnsat_verified_by_completeSearch`, `resQueryClosedUnsat_verified_by_completeSearchWithDeepSoI`).

**Scoped exclusions**: Section 2 (related work), Section 6 and Appendices A–B (experimental setup details and additional empirical evaluations on MNIST, CIFAR10, TaxiNet, and GTSR benchmarks), and concrete LP Simplex / bound-propagation implementations (abstracted via exact soundness contracts for `optSat` and `BoundsRefines`) are outside the formalized theorem scope.

## Module Inventory

| Source section (`arXiv:2203.11201v1`) | Lean module (`Papers/arxiv_2203_11201/`) | Key declarations |
|:--- |:--- |:--- |
| Sec. 3 (`30background.tex`) | `Network.lean` | `ReluNetwork`, `NetVar`, `VerificationQuery`, `isSat_iff_not_holds`, `ActivationPattern`, `card_activationPattern` |
| Sec. 3–4.1 (`30background.tex`, `31soi.tex`, `plots/relu.tex`) | `Relaxation.lean` | `reluTriangle`, `planetNeuronRel`, `PlanetModels`, `planetRelaxation_sound_unsat`, `reluError`, `soiFun`, `SoICondition`, `soi_satisfies_condition_one`, `phaseCostFun`, `sInf_soiFun_eq_sInf_costOf` |
| Sec. 4.2, Sec. 5.1, App. C (`31soi.tex`, `32complete.tex`, `90appendix.tex`) | `MCMC.lean` | `boltzmannNormalizedTarget`, `boltzmannAcceptProb_eq_metropolisRatio`, `singleFlipProposalKernel`, `deepSoIMHKernel`, `isIrreducible_deepSoIMHKernel`, `tendsto_prob_ever_samples_pattern_one`, `tendsto_prob_ever_samples_phaseCostFun_one` |
| Sec. 5.1–5.2 (`32complete.tex`) | `Algorithm.lean` | `DeepSoIOutcome`, `DeepSoIIter`, `DeepSoIInvariant`, `deepSoISolve`, `deepSoISolve_sound`, `compactOptSat`, `emaUpdate`, `pseudoImpactRun`, `selectPseudoImpactRelu`, `selectBranchRelu` |
| Sec. 3, Sec. 5.2 (`30background.tex`, `32complete.tex`) | `CompleteSearch.lean` | `branchQuery`, `NeuronBounds.splitActive`, `NeuronBounds.splitInactive`, `BoundsRefines`, `completeSearch`, `completeSearch_sound_and_complete`, `completeSearchWithDeepSoI_iff_isSat` |
| Canonical `MLPSpec` bridge | `MLPSpecBridge.lean` | `ReluNetwork.ofMLPSpec`, `evalPost_ofMLPSpec`, `evalOutput_ofMLPSpec`, `twoLayerMLPSpec_theorems` |
| Concrete residual-network witnesses | `Examples.lean` | `resNet`, `resRelaxedAssign_planetSat`, `resExactSatAssign_witness`, `resQueryUnsat_verified_by_completeSearch`, `resQueryClosedUnsat_verified_by_completeSearchWithDeepSoI`, `not_reluTriangle_of_pos_interval` |
| Root export | `Papers/arxiv_2203_11201.lean` | Imports and re-exports all seven submodules |
