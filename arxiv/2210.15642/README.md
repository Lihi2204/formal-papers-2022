# Existential Definability over the Subword Ordering

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 (`v4.36.0`) formalization of all definitions, lemmas, theorems,
corollaries, observations, examples, and remarks in `arXiv:2210.15642` (LMCS 19(4):35, 2023),
proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero megatheorems.

## Source & Attribution

- **Title**: *Existential Definability over the Subword Ordering*
- **Author(s)**: Pascal Baumann, Moses Ganardi, Ramanathan S. Thinniyam, Georg Zetzsche
- **Copyright**: Copyright © 2022 Pascal Baumann, Moses Ganardi, Ramanathan S. Thinniyam, Georg Zetzsche (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.15642 (`arXiv:2210.15642v4`); DOI: https://doi.org/10.46298/lmcs-19(4:35)2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results & 1:1 Source Mapping

All declarations live in `namespace Papers.arxiv_2210_15642` and are re-exported by
`Papers/arxiv_2210_15642.lean`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| **Theorem `thm:main`** (`main.tex:244-246`): `Σ₁`-definable over `(A*, ≼, (w)_{w ∈ A*})` iff RE (`\|A\| ≥ 3`) | `sigma1_definable_iff_rePred`, `lang_sigma1_definable_iff_rePred` | `MainTheorem.lean` |
| **Corollary `level-by-level-constants`** (`main.tex:255-257`): `Σᵢ`-definable over `(A*, ≼, (w)_{w ∈ A*})` iff `Σᵢ⁰` (`\|A\| ≥ 3`, `i ≥ 1`) | `sigma_definable_iff_arithmetical` | `Consequences.lean` |
| **Remark `rem:single-constant`** (`main.tex:265-268`): `thm:main` and `level-by-level-constants` hold over a single constant `(A*, ≼, W)` (`\|A\| ≥ 3`) | `exists_single_constant_sigma_iff_arithmetical`, `sigma_definable_magicWord_iff_arithmetical` | `Consequences.lean` |
| **Corollary `level-by-level-pure`** (`main.tex:285-289`): `Σᵢ`-definable over pure `(A*, ≼)` iff automorphism-invariant and in `Σᵢ⁰` (`\|A\| ≥ 3`, `i ≥ 2`) | `sigma_definable_pure_iff_autInvariant_arithmetical`, `sigma2_pure_orbit_magicWord` | `Consequences.lean` |
| **Observation `sigma1-pure`** (`main.tex:304-308`): for `\|A\| ≥ 2`, undecidable binary pure `Σ₁` relation exists, yet `⋃_{a ∈ A} a*` is automorphism-invariant, regular, and not pure `Σ₁`-definable | `obs_sigma1_pure`, `exists_undecidable_binary_sigma1_pure`, `sigma1_pure_lang_closed_under_factors`, `autInvariant_unionUnaryStars`, `isRegular_unionUnaryStars`, `not_sigma1_pure_unionUnaryStars` | `Consequences.lean` |
| **Example** (`main.tex:395-415`, `abba-example-1`, `abba-example-2`): characterizing `{ab, ba}` and `{ab#, ba#}*` | `mem_ab_ba_iff`, `mem_ab_ba_sep_kstar_iff` | `KleeneStar.lean` |
| **Lemma `lem:x-rep`** (`main.tex:417-421`): `X = A^{≥ ℓ} ∩ ⋂_{p ∈ P} p↓` for nonempty `X ⊆ A^{=ℓ}` | `exists_finset_subword_rep`, `exists_finset_subword_rep_subalphabet` | `KleeneStar.lean` |
| **Lemma `lem:x-star`** (`main.tex:448-453`): `(X # Y #)*` and `X*` are `Σ₁`-definable over `B` (`# ∈ B \ A`) | `sigma1_kstar_pair_sep`, `sigma1_kstar_fixed_len` | `KleeneStar.lean` |
| **Lemma `lem:blockwise`** (`main.tex:489-493`): blockwise transductions are `Σ₁`-definable over `B` (`\|B\| ≥ \|A\| + 1`) | `sigma1_blockwise_transduction` | `Blockwise.lean` |
| **Lemma `lem:transductions`** (`main.tex:513-517`): rational transductions over `A ⊆ B` are `Σ₁`-definable over `B` (`\|A\| + 1 ≤ \|B\|`, `\|B\| ≥ 3`) | `sigma1_rational_transduction`, `isRegular_iff_rationalTransduction` | `Transducers.lean` |
| **Remark** (`main.tex:571-586`): `lem:transductions` holds without `\|B\| ≥ 3` (unary coordinates for `\|B\| = 2`) | `sigma1_rational_transduction_without_card_three`, `sigma1_rational_transduction_unary_coords` | `TransducerRemark.lean` |
| **Lemma `lem:replacement`** (`main.tex:594-596`): `{ab, #}*` is `Σ₁`-definable over `{a, b, #}` | `sigma1_ab_sep_star` | `Generator.lean` |
| **Lemma `lem:generator`** (`main.tex:606-610`): generator languages `G_#` and `G` are `Σ₁`-definable over `A` (`\|A\| ≥ 3`) | `sigma1_genLangSep`, `sigma1_genLang` | `Generator.lean` |
| **Lemma `hartmanis-hopcroft`** (`main.tex:630-633`): every RE language has the form `α(T₁ G_# ∩ T₂ G_#)` | `exists_hartmanis_hopcroft` | `HartmanisHopcroft.lean` |
| **Lemma `re-transducer`** (`main.tex:659-664`): every `k`-ary binary RE relation equals `T(G × G)` for a rational transduction `T` | `exists_re_transducer` | `HartmanisHopcroft.lean` |
| **Lemma `binaryGPRM`** (`main.tex:701-705`): every binary RE relation is `Σ₁`-definable over `A` (`\|A\| ≥ 3`) | `sigma1_re_binary` | `HartmanisHopcroft.lean` |
| **Lemma `lem:binaryprojections`** (`main.tex:719-722`): a word over `\|A\| ≥ 2` is determined by its binary projections | `eq_of_binary_proj` | `WordCombinatorics.lean` |
| **Lemma `lem:encoding`** (`main.tex:741-743`): binary-projection encoding `A* → ({a, b}*)^{choose \|A\| 2}` is `Σ₁`-definable (`\|A\| ≥ 3`) | `sigma1_binary_encoding`, `binEncode_injective` | `MainTheorem.lean` |
| **Theorem `thm:GPRM`** (`main.tex:764-767`): every RE relation `R ⊆ (A*)^k` is `Σ₁`-definable over `A` (`\|A\| ≥ 3`) | `sigma1_re_of_card_ge_three` | `MainTheorem.lean` |
| **Theorem `thm:GPRM-1c`** (`main.tex:792-795`): fixed single word `W ∈ A*` suffices for `Σ₁`-definability of all RE relations (`\|A\| ≥ 3`) | `sigma1_re_single_constant`, `sigma1_of_basicConsts_magicWord`, `sigma1_const_le_of_magicWord` | `SingleConstant.lean` |
| **Lemma `lem:uniquely-defining-subwords`** (`main.tex:800-803`): words of length `≥ 3` are uniquely determined by their strict subwords | `eq_iff_strict_subwords_eq` | `WordCombinatorics.lean` |
| **Remark** (`main.tex:894-902`): infinite family `W_{m'} = a₁^{m'+1} ⋯ a_d^{m'+d}` (`m' ≥ 5`) of valid single constants | `sigma1_re_magicWord_family`, `magicWord_injective` | `SingleConstant.lean` |
| **Observation `thm:magicConstantUndecidable`** (`main.tex:1013-1017`): for `\|A\| ≥ 2`, there exists `W ∈ A*` whose pure `Σ₁` truth problem `W ⊨ φ(x)` is undecidable | `exists_magicConstant_sigma1_pure_undecidable`, `exists_undecidable_unary_sigma1_single_const` | `MagicConstantUndecidable.lean` |

## Upstream Libraries Reused

- **`Mathlib`**: `FirstOrder.Language.order`, `BoundedFormula.IsQF`, `BoundedFormula.IsExistential`, `List.Sublist`, `Language.IsRegular` (`DFA`/`NFA`), `Computability.REPred`, `Computability.Primrec`, `Computability.TM0`, `NumberTheory.Dioph` (`Dioph`, `DiophFn`, `pow_dioph`).
- **`TauCeti`**: `TauCeti.ArithmeticalHierarchy` (`IsSigma`, `IsPi`, `isSigma_one_empty_iff_rePred`) and `TauCeti.ModelTheory.Encoding` (`BoundedFormula.code`, `FormulaCode`).
- **`CslibFrontier`**: `ComputablePred` (`CslibFrontier.Foundations.Computability.ComputablePred`).

## Module Structure

1. `Logic.lean` — First-order subword structures, quantifier-alternation fragments `Σᵢ`/`Πᵢ`, automorphisms, and definability combinators.
2. `WordCombinatorics.lean` — Subalphabets, projections, primitive words, `lem:binaryprojections`, and `lem:uniquely-defining-subwords`.
3. `BasicRelations.lean`, `BasicConcat.lean` — Unconditional `Σ₁`-definability of basic Halfon–Schnoebelen–Zetzsche word relations over `basicConsts`.
4. `KleeneStar.lean` — `{ab, ba}*` example, `lem:x-rep`, and `lem:x-star`.
5. `Blockwise.lean` — `lem:blockwise`.
6. `Transducers.lean`, `TransducerOps.lean` — Finite-state transducers, `lem:transductions`, and rational-relation closure operations.
7. `Generator.lean` — `lem:replacement` and `lem:generator`.
8. `CounterMachines.lean`, `L1RSimulation.lean`, `HartmanisHopcroft.lean` — Unconditional 3-counter machine universality, `L₁^R` simulation, `hartmanis-hopcroft`, `re-transducer`, and `binaryGPRM`.
9. `MainTheorem.lean` — `lem:encoding`, `thm:GPRM`, arithmetical-hierarchy soundness, and `thm:main`.
10. `SingleConstant.lean` — `magicWord`, `thm:GPRM-1c`, and the Section 4 Remark.
11. `DiophantineDigits.lean`, `DiophantineCM3Pack.lean`, `DiophantineCM3.lean` — Unconditional proof of MRDP (`rePred_nat_dioph`, `exists_undecidable_dioph`) via Jones–Matiyasevich 3-counter-machine base-`Q` digit packing.
12. `MagicConstantUndecidable.lean` — Diophantine-to-`Σ₁` encoding over `{magicWord e m}` (`|A| ≥ 2`) and `thm:magicConstantUndecidable`.
13. `Consequences.lean` — `rem:single-constant`, `level-by-level-constants`, `level-by-level-pure`, `sigma1-pure`, and concrete non-vacuity witnesses (`witness_main_and_pure_fin3`, `witness_binary_observations_fin2`).
14. `TransducerRemark.lean` — `k`-ary MRDP (`rePred_fin_dioph`) and the Section 3 Remark (`lem:transductions` without `|B| ≥ 3`).
