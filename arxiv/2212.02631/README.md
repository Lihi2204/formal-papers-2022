# Formalization of `arXiv:2212.02631`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *Branching with selection and mutation I: Mutant fitness of Fréchet type* (`arXiv:2212.02631`, DOI `10.1007/s10955-023-03125-3`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Source & Attribution

- **Title**: *Branching with selection and mutation I: Mutant fitness of Fr\'echet type*
- **Author(s)**: Su-Chan Park, Joachim Krug, Léo Touzo, Peter Mörters
- **Copyright**: Copyright © 2022 Su-Chan Park, Joachim Krug, Léo Touzo, Peter Mörters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.02631 (`arXiv:2212.02631v1`); DOI: https://doi.org/10.1007/s10955-023-03125-3; Springer Mathematics Journals (Rank #176)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, lemma, proposition, theorem, and analytic remark in `fre_arxiv.tex` is formalized in `Papers.arxiv_2212_02631` under standard Lean axioms, together with a joint non-vacuity witness on `paretoMeasure 1 1` (`α = 1`, `T = 3`, `ν(1) = (1/3) log 3`, `β = 1/2`, `f = 2`). Note that numerical plots (`Fig:makea`, `Fig:1conf`, `Fig:infa`) are empirical illustrations rather than theorems, and the large-`α` empirical frequency limit (`Eq:Rpre`, `fre_arxiv.tex:1714`) is explicitly stated in the paper as a heuristic conjecture (while all supporting asymptotic theorems `T(α)/α → e`, `ν(α)α → 1/e`, `α(exp(ν(α)) - 1) → 1/e`, `O(α⁻²)` multiplier convergence, and the homogeneous profile identity are proved).

## Module Overview

| Module | Source Coverage | Key Lean Declarations |
|:--- |:--- |:--- |
| `NuAndRecursion.lean` | `lem:nu`, `Rem:alphaT`, `Eq:naive`, `ideal_conv`, `Th:Tp`, `Re:Tp` | `alphaBoundary`, `timeLag`, `nu`, `isGreatest_nu`, `naiveNu_isGreatest`, `chi`, `tendsto_log_chi_div`, `exists_bound_sub_maxIndex`, `chi_eq_sup'_Icc_sub` |
| `BranchingBounds.lean` | `Th:galton`, `Th:tdG`, Markov shift infrastructure | `poissonKernel`, `markovChainLaw_prefix_inter_shift`, `markovChainLaw_poisson_gw_lower_bound`, `inhomGW_tdG_bound` |
| `Periodicity.lean` | `Lem:xl`, `Prop:periodic`, `Eq:restrictphi`, `Eq:ctex`, `Eq:indu` | `lem_xl`, `eventually_periodic_normalizedChi`, `AdmissibleMultipliers`, `realizationSeq`, `normalizedChi_realizationSeq_periodic` |
| `Models.lean` | `FMM`/`MMM` models, `Th:Wa`, `Th:thmmut`, `Re:Zm`, `Th:Wun` | `PopState`, `fmmLaw`, `mmmLaw`, `thmmut_prob_gt`, `reZm_markov`, `reZm_chebyshev`, `reZm_zero`, `fmmStepKernel_real_lt_maxMutant`, `fmm_survival_inter_bounded_maxMutant_real_eq_zero`, `fmm_maxMutant_unbounded_on_survival` |
| `Couplings.lean` | Population dominance couplings, `Th:nonmut` | `PopDom`, `fmmLaw_real_survival_le_mmmLaw`, `fmmLaw_real_le_mmmLaw_of_mono`, `fmmLaw_real_le_markovChainLaw_of_popDom_of_mono`, `thNonmut` |
| `LowerBoundSetup.lean` | Lineage-tagged `FMM` coupling & persistence | `TaggedFmmState`, `taggedFmmLaw`, `taggedFmmStepKernel_map_fmmUntag`, `inhomMarkovChainLaw_taggedFmmKernel_lineage_gw_lower_bound` |
| `LowerBound.lean` | `Th:mainlow`, `Eq:mainl`, `Eq:main1` | `thMainlow_fmm`, `thMainlow_mmm`, `eqMainl_fmm`, `eqMainl_mmm`, `eqMain1_fmm`, `eqMain1_mmm` |
| `UpperBoundSetup.lean` | `Eq:theta`, tagged shifted `MMM` kernel & class bounds | `theta`, `upAlpha'`, `upClassOf`, `taggedMmmLaw`, `taggedMmmKernel_real_classCount_ne_zero_le`, `taggedMmm_nonmut_bound` |
| `UpperBoundCore.lean` | `ValidTaggedSet`, inductive envelopes, `GoodState` | `ValidTaggedSet`, `initBound`, `zeroBound`, `midBound`, `GoodState`, `popSize_le_of_goodState` |
| `UpperBound.lean` | `Th:mainup`, `Eq:tbd`, `Eq:main2` | `thMainup_mmm`, `eqTbd_mmm`, `eqMain2_mmm`, `eqMain2_fmm` |
| `MainTheorem.lean` | Survival positivity, `Th:mainthm` (`Eq:finala`), Pareto witness, `Eq:naive` `< 7%`, `Sec:steady` asymptotics | `fmmLaw_real_survival_pos`, `mmmLaw_real_survival_pos`, `thMainthm`, `exists_pareto_survival_pos_and_mainthm_witness`, `naiveNu_rel_err_lt`, `tendsto_timeLag_div_atTop`, `tendsto_nu_mul_atTop`, `admissibleMultipliers_sub_exp_nu_eventually_le_div_sq` |
