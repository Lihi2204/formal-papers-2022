# Analyzing Robustness of Angluin's L* Algorithm in Presence of Noise

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Igor Khmelnitsky, Serge Haddad, Lina Ye, Benoît Barbot, Benedikt Bollig,
Martin Leucker, Daniel Neider, and Rajarshi Roy, *Analyzing Robustness of Angluin's L\* Algorithm
in Presence of Noise* (`arXiv:2209.10315`, DOI `10.4204/EPTCS.370.6`).

All mathematical results in the paper are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no
megatheorems.

## Source & Attribution

- **Title**: *Analyzing Robustness of Angluin's L* Algorithm in Presence of Noise*
- **Author(s)**: Igor Khmelnitsky, Serge Haddad, Lina Ye, Benoît Barbot, Benedikt Bollig, Martin Leucker, Daniel Neider, Rajarshi Roy
- **Copyright**: Copyright © 2022 Igor Khmelnitsky, Serge Haddad, Lina Ye, Benoît Barbot, Benedikt Bollig, Martin Leucker, Daniel Neider, Rajarshi Roy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.10315 (`arXiv:2209.10315v1`); DOI: https://doi.org/10.4204/EPTCS.370.6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, lemma, proposition, theorem, and analytic claim in the
compiled source (`main.tex`, Sections 2, 3, 4.4, and 5) is formalized inside
`namespace Papers.arxiv_2209_10315` and exported via `Papers/arxiv_2209_10315.lean`. Empirical
benchmark tables and experimental plots from Section 4 (including external PDF figures
`NoiseDiagram.pdf`, `numRounds/*.pdf`, and `dfawawoprop.pdf`) are out of formal scope.

## Modules

- `Papers/arxiv_2209_10315.lean`: Top-level umbrella importing all submodules.
- `Papers/arxiv_2209_10315/Defs.lean`: Word distributions (`geomWordPMF`), language distance
  (`languageDist`), information gain (`informationGain`), independent random languages
  (`RandomLanguage`, constructed via `MeasureTheory.Measure.infinitePi` and
  `ProbabilityTheory.bernoulliMeasure`), noisy-output (`noisyOutput`, `noisyOutputDFA`),
  noisy-input (`noisyInput`, `noisyInputDFA`, and the coupled perturbed-word equivalence
  `map_infinitePi_noisyWordPMF_eq_noisyInput`), counter DFAs (`counterEval`, `counterLanguage`),
  and DFA graph concepts (`DFAReaches`, `IsBSCC`, `EqualLengthDistinguishing`,
  `EveryCircuitInBSCC`).
- `Papers/arxiv_2209_10315/Preliminaries.lean`: Expected word length `1 / μ - 1` under `D_μ`
  (and `99` at `μ = 1 / 100`), expected noisy-output distance `p`, Chernoff–Hoeffding statistical
  distance bound (`hoeffding_languageDist_le`, `hoeffding_languageDist_bound`), PAC `L*`
  approximate equivalence-query round and union bounds (`pac_round_miss_prob_lt`,
  `pac_union_bound_lt`), computability and recursive enumerability of counter DFA languages
  (`counterLanguage_computablePred`, `counterLanguage_rePred`), and noisy-input invariance for
  `α*` and odd-length languages (`noisyInput_top_ae_eq`, `noisyInput_oddLength_ae_eq`).
- `Papers/arxiv_2209_10315/NonRE.lean`: Countability of recursively enumerable languages
  (`countable_rePred_languages`), **Lemma 1** (`lemma_nonre_single`, `lemma_nonre_countable`,
  `lemma_nonre`), and **Theorem 1** (`theorem_un_countable`, `theorem_un`).
- `Papers/arxiv_2209_10315/NoisyInputMarkov.lean`: Noisy-input DFA Markov chain (`noisyStepKernel`),
  periodic finite irreducible Markov chain return-probability convergence
  (`exists_pos_tendsto_pow_period_mul_apply_singleton`, `exists_period_pos_tendsto_bscc`),
  **Theorem 2** (`theorem_deux_countable`, `theorem_deux`), and the quadratic-time product-graph
  BSCC decision characterization (`prodDFA`, `exists_isBSCC_prodDFA_iff`,
  `equalLengthDistinguishing_iff_prodBSCC`).
- `Papers/arxiv_2209_10315/NecessaryAndCounterexample.lean`: **Proposition 1**
  (`proposition_one_of_support`, `proposition_one_of_length_preserving`, `proposition_one_ae`),
  the Figure `fig:counter-example` 3-state DFA (`counterExampleDFA`, language `(a + b)* a`),
  **Proposition 2** (`counterExampleDFA_noisyInputProb_two_thirds`,
  `counterExample_all_have_c_le_exp`, `proposition_two_countable`, `proposition_two`), and
  concrete non-vacuity witnesses (`theorem_deux_witness`, `proposition_one_witness`).

## Main Results Mapping

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2209_10315.*`) | Summary |
| :--- | :--- | :--- |
| Section 2 (`L359–365`, `L819`) | `geomWordPMF`, `geomWordPMF_expected_length`, `geomWordPMF_expected_length_hundredth` | Geometric word distribution `D_μ` with expected length `1 / μ - 1` (`99` at `μ = 1/100`) |
| Section 2 (`L369–380`) | `languageDist`, `hoeffding_languageDist_le`, `hoeffding_languageDist_bound` | Language distance `d_D(L₁, L₂)` and Chernoff–Hoeffding tail bound (`≤ 2 exp(-2 m ε²)`, `≤ γ`) |
| Section 2 (`L422–426`) | `pac_round_miss_prob_lt`, `pac_union_bound_lt` | PAC `L*` per-round miss bound `< δ / 2^(r+1)` and union bound `< δ` |
| Section 3.1–3.2 (`L506–598`) | `informationGain`, `RandomLanguage`, `noisyOutput`, `noisyInput`, `counterLanguage` | Information gain, independent random languages, noisy output/input, and counter DFAs |
| Section 3.2 (`L582`) | `expected_languageDist_noisyOutput` | Expected distance `𝔼[d_D(L, L^{→ p})] = p` |
| Section 5 (`L859`) | `counterLanguage_computablePred`, `counterLanguage_rePred` | Every counter DFA language is computable and recursively enumerable |
| Lemma 1 (`L864–879`, `lemma:nonre`) | `lemma_nonre_single`, `lemma_nonre_countable`, `lemma_nonre` | If `ρ_n → 0`, then a.s. `R ∉ F` for every countable `F` (in particular, not r.e.) |
| Theorem 1 (`L884–893`, `theorem:un`) | `theorem_un_countable`, `theorem_un` | For any `L` over a nonempty alphabet and `0 < p < 1`, a.s. `L^{→ p}` is not r.e. |
| Section 5 (`L896–900`) | `noisyInput_top_ae_eq`, `noisyInput_oddLength_ae_eq` | Noisy-input invariance of `α*` and odd-length languages |
| Definition 1 (`L906–912`) | `IsBSCC`, `EqualLengthDistinguishing` | BSCCs and equal-length-distinguishing DFAs |
| Theorem 2 (`L916–953`, `theorem:deux`) | `theorem_deux_countable`, `theorem_deux` | If `|α| > 1`, `A` is equal-length-distinguishing, and `0 < p < 1`, a.s. `L(A^{← p})` is not r.e. |
| Section 5 (`L957–960`) | `prodDFA`, `equalLengthDistinguishing_iff_prodBSCC` | Quadratic-time product-graph BSCC characterization of `EqualLengthDistinguishing` |
| Proposition 1 (`L974–985`) | `proposition_one_of_support`, `proposition_one_of_length_preserving`, `proposition_one_ae` | If `A` is not equal-length-distinguishing and every circuit lies in a BSCC, every sampling of `L(A^{← p})` is regular |
| Figure `fig:counter-example` (`L986–1016`) | `CounterAlphabet`, `CounterState`, `counterExampleDFA`, `counterExampleDFA_accepts_eq_regex` | 3-state DFA over `{a, b, c}` recognizing `(a + b)* a` |
| Proposition 2 (`L1018–1045`) | `counterExampleDFA_not_equalLengthDistinguishing`, `proposition_two_countable`, `proposition_two` | `counterExampleDFA` is not equal-length-distinguishing, yet a.s. `L(A^{← 2/3})` is not r.e. |

## Upstream Libraries Reused

- **Mathlib**: `DFA`, `Language.IsRegular`, `RegularExpression`, `REPred`, `ComputablePred`,
  `Primrec.dom_finite`, `ProbabilityTheory.bernoulliMeasure`, `MeasureTheory.Measure.infinitePi`,
  `hasSum_coe_mul_geometric_of_norm_lt_one`.
- **TauCeti**: `TauCeti.Probability.Kernel.PMF.ofPMF`, `TauCeti.Probability.Kernel.Reachability`,
  `TauCeti.Probability.Kernel.ClosedClass.Basic`, `TauCeti.Probability.Kernel.Composition.Power`,
  `TauCeti.Probability.MarkovChain.{Period, Invariant, Equilibrium}`,
  `TauCeti.MeasureTheory.Measure.TotalVariation.Basic`.
- **Cslib**: `Cslib.Computability.Languages.RegularLanguage`
  (`Cslib.Language.IsRegular.{zero, one, char, mul}`).
- **CslibFrontier**: `CslibFrontier.Foundations.Computability.ComputablePred.rePred_iff_exists_code`,
  `Cslib.Probability.hasSubgaussianMGF_integral_sub_sum_div`.

## Proof Remarks

- In the proof of **Theorem 2** (`NoisyInputMarkov.lean`), changing a letter of the prefix `w` to
  match `w'` has exact single-letter perturbation probability `p / (|α| - 1)` (as defined in
  Section 3.2), so `theorem_deux_countable` uses the exact positive prefix lower bound
  `min (p / (|α| - 1)) (1 - p) ^ ℓ > 0` rather than `min p (1 - p) ^ ℓ`.
- In `Preliminaries.lean`, `hoeffding_languageDist_bound` establishes the standard non-strict
  Chernoff–Hoeffding tail bound `≤ γ` for `m ≥ log(2 / γ) / (2 ε²)`, while `pac_round_miss_prob_lt`
  and `pac_union_bound_lt` establish the strict `< δ / 2^(r + 1)` and `< δ` PAC bounds.
