# Combinations of Mixing Rates for Strictly Stationary, Reversible Markov Chains

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Richard C. Bradley's paper *On some possible combinations of mixing rates for strictly stationary, reversible Markov chains* (`arXiv:2210.00355`, October 2022 LaTeX source in `main.tex`). All definitions, intermediate lemmas, propositions, constructions, and theorems are formalized inside `namespace Papers.arxiv_2210_00355` and proved completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms, no open-conjecture assumptions, and no formalization notes.

## Source & Attribution

- **Title**: *On some possible combinations of mixing rates for strictly stationary, reversible Markov chains*
- **Author(s)**: Richard C. Bradley
- **Copyright**: Copyright © 2022 Richard C. Bradley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.00355 (`arXiv:2210.00355v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

Every formalizable result in `main.tex` is proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Asymptotic and Mixing Framework (Setting 1.1)**:
  - Strong mixing (`alphaDep`, `alphaMixingCoeff`, `IsStrongMixing`), absolute regularity (`betaDep`, `betaMixingCoeff`, `IsAbsolutelyRegular`), and maximal correlation (`rhoDep`, `rhoMixingCoeff`, `IsRhoMixing`), built on shared Mathlib and `PaperLib` carriers.
  - Comparison inequalities (`0 ≤ 2 α ≤ β ≤ 1`, `0 ≤ 4 α ≤ ρ ≤ 1`), independence characterizations, shift invariance, and monotonicity (`Dependence.Foundations`, `Dependence.MaximalCorr`).
  - Two-sided Markov property (`IsMarkovChain`), past–future reduction (`α_X(n) = α(σ(X_0), σ(X_n))`, similarly for `β` and `ρ`), submultiplicativity of `ρ_X(n)`, equivalence of `∃ m ≥ 1, ρ_X(m) < 1`, `IsRhoMixing`, and exponential `ρ`-decay (`MarkovMixing.Basic`, `MarkovMixing.Part4`).
  - Time-reversal symmetry (`IsReversible`), pairwise characterization `(X 1, X 0) ≍ (X 0, X 1)`, Longla's identity `ρ_X(n) = ρ_X(1)^n`, and automatic reversibility of strictly stationary two-state Markov chains (`MarkovMixing`).
- **Four-Way Reversible Mixing-Rate Equivalence (Theorem 1.2)**:
  - `tfae_mixing_rates_of_reversible_markov`: equivalence of `ρ_X(1) ≤ r`, `∀ n ≥ 1, ρ_X(n) ≤ r^n`, `∀ n ≥ 1, α_X(n) ≤ r^n`, and `α_X(n) = O(r^n)` for reversible strictly stationary Markov chains and `0 < r < 1` (`MarkovMixing`).
- **Main Construction & Prescribed Mixing Rates (Theorem 1.3 and Remark 1.4)**:
  - `theorem_1_3_canonical`, `theorem_1_3_nat_valued`, and `theorem_1_3`: for every `r ∈ (0, 1]` and every continuous, strictly decreasing, log-convex function `f : [0, ∞) → (0, 1/2]` tending to `0` slower than every exponential `u^x` (`u ∈ (0, 1)`), any atomless standard-Borel probability space `(Ω, P)` carries a strictly stationary, countable-state (`ℕ`-valued with strictly positive point masses), reversible Markov chain `X` satisfying `ρ_X(n) = r^n` and `(1 / 2) r^n f(n) ≤ α_X(n) ≤ β_X(n) ≤ 12 r^n f(n)` for all `n ≥ 1` (`MainTheorem`).
  - `remark_1_4_example_one` (`r = 1`, non-`ρ`-mixing) and `remark_1_4_example_two` (`0 < r < 1`, `ρ`-mixing): stretched-exponential-logarithmic examples with rate `r^n exp(-q n^a) n^b (log n)^c` (`MainTheorem`, `Scaffolding`).
  - Concrete intended-domain non-vacuity witnesses `nonvacuity_theorem_1_3_unitInterval` and `nonvacuity_remark_1_4_unitInterval` on `(unitInterval, volume)`.
- **Two-State Building Blocks and Independent Joins (Section 2)**:
  - $2 \times 2$ joint and transition matrices (`jointProbMatrix`, `transProbMatrix`), semigroup identity, Condition `S(ε, θ)` (`SatisfiesCondS`), exact `n`-step mixing coefficients, and canonical two-sided trajectory law `twoSidedCondSLaw` (`TwoState.Matrix`, `TwoState`).
  - Independent-join `β`-subadditivity (`betaDep_iSup_le_tsum`) and Csáki–Fischer `ρ`-supremum identity (`rhoDep_iSup_eq_iSup`) (`Dependence.IndepJoin`).
- **Log-Convexity Chord Scaffolding and Assembly (Section 3)**:
  - Recursive unit-gap chord construction (`scaffY`, `scaffS`, `scaffL`, `scaffA`), upper series bound `∑' j, 2^(a_j + s_j x) ≤ 6 r^x f(x)`, and slope limit `sup s_j = log₂ r` (`Scaffolding`).
  - Independent countable product space `(ProductOmega, productProb)`, Borel–Cantelli finite-support event `goodEvent`, and binary-expansion assembly `assembledChain` (`MainTheorem.ProductSpace`, `MainTheorem.Assembly`).

## Source-to-Module Mapping

| Source location | Lean module | Main declarations |
|:--- |:--- |:--- |
| Setting 1.1 intro, Parts 1–3 | `Papers/arxiv_2210_00355/Dependence/Foundations.lean`, `MaximalCorr.lean` | `IsAsympEquiv`, `TendstoExpFast`, `IsStrictlyStationary`, `alphaDep`, `betaDep`, `rhoDep`, `alphaMixingCoeff`, `betaMixingCoeff`, `rhoMixingCoeff`, `IsStrongMixing`, `IsAbsolutelyRegular`, `IsRhoMixing` |
| Setting 1.1 Part 4 | `Papers/arxiv_2210_00355/MarkovMixing/Part4.lean` | `IsMarkovChain.alphaMixingCoeff_eq_rvSigma`, `IsMarkovChain.betaMixingCoeff_eq_rvSigma`, `IsMarkovChain.rhoMixingCoeff_eq_rvSigma`, `IsMarkovChain.rhoMixingCoeff_add_le`, `tfae_isRhoMixing_of_isMarkovChain` |
| Setting 1.1 Part 5, Theorem 1.2 | `Papers/arxiv_2210_00355/MarkovMixing.lean` (`Basic.lean`) | `IsMarkovChain`, `IsReversible`, `IsCountableState`, `IsTwoState`, `IsReversible.rhoMixingCoeff_eq_pow`, `IsTwoState.isReversible`, `tfae_mixing_rates_of_reversible_markov` |
| Notations 2.1, Lemmas 2.2–2.3, Definition 2.4 | `Papers/arxiv_2210_00355/TwoState/Matrix.lean` | `jointProbMatrix`, `rankOneRowMatrix`, `transProbMatrix`, `SatisfiesCondS` |
| Lemma 2.5 & Remark | `Papers/arxiv_2210_00355/TwoState.lean` | `SatisfiesCondS.isReversible`, `SatisfiesCondS.trans_nStep`, `SatisfiesCondS.rhoMixingCoeff_eq`, `SatisfiesCondS.le_alphaMixingCoeff`, `SatisfiesCondS.betaMixingCoeff_le`, `twoSidedCondSLaw` |
| Lemma 2.6 | `Papers/arxiv_2210_00355/Dependence/IndepJoin.lean` | `betaDep_iSup_le_tsum`, `rhoDep_iSup_eq_iSup`, `alphaDep_le_alphaDep_iSup` |
| Section 3 Steps A–O, Remark 1.4 (`η`) | `Papers/arxiv_2210_00355/Scaffolding.lean` | `IsAdmissibleRateFun`, `scaffG`, `scaffY`, `scaffS`, `scaffL`, `scaffA`, `tsum_two_rpow_scaff_le`, `iSup_two_rpow_scaffS_pow_eq`, `kestenOBrienEta`, `exists_admissible_kestenOBrienEta` |
| Section 3 Step P | `Papers/arxiv_2210_00355/MainTheorem/ProductSpace.lean` | `ProductOmega`, `productProb`, `goodEvent`, `productProb_goodEvent_compl`, `coordChain`, `iIndepFun_coordChain`, `satisfiesCondS_coordChain` |
| Section 3 Step Q | `Papers/arxiv_2210_00355/MainTheorem/Assembly.lean` | `bitReal`, `assembledChain`, `rvSigma_assembledChain_eq_iSup`, `assembledChain_prob_pos`, `isStrictlyStationary_assembledChain`, `isMarkovChain_assembledChain`, `isReversible_assembledChain` |
| Section 3 Step R, Theorem 1.3, Remark 1.4 | `Papers/arxiv_2210_00355/MainTheorem.lean` | `rhoMixingCoeff_assembledChain_eq`, `le_alphaMixingCoeff_assembledChain`, `betaMixingCoeff_assembledChain_le`, `theorem_1_3_canonical`, `theorem_1_3_nat_valued`, `theorem_1_3`, `remark_1_4_example_one`, `remark_1_4_example_two`, `nonvacuity_theorem_1_3_unitInterval`, `nonvacuity_remark_1_4_unitInterval` |
