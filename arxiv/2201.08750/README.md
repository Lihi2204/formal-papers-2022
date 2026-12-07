# Characterizing Counterfactuals and Dependencies over Causal and Generalized Causal Teams

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fausto Barbero and Fan Yang, *"Characterizing counterfactuals and
dependencies over causal and generalized causal teams"* (`arXiv:2201.08750v1`, 2022-01-21).

## Formalization Notes

The following three minor statement discrepancies in `arXiv:2201.08750v1`
(`BarberoYang.tex`, submitted 2022-01-21) were identified during
formalization. Each item is accompanied by a counterexample on concrete `CausalSignature`,
`CausalEqns`, `RecCausalState`, and `CausalTeam` carriers in
`Papers/arxiv_2201_08750/Errata.lean` and a amended statement proved in the main formalization.

---

### 1. Distinctness Side Condition in Rule `Recur` (`arXiv:2201.08750v1`, §4.2, Definition , `BarberoYang.tex` L2721–2745)

- **Compiled statement**: In Definition  (and inherited by Definitions
   and ), the rule `\textsf{Recur}` infers
  `¬(X_k ⇝ X_1)` from `X_1 ⇝ X_2, …, X_{k-1} ⇝ X_k` without listing a side condition requiring the
  variables `X_1, …, X_k` to be pairwise distinct (with `k ≥ 2`).
- **Note**: For `k = 2` and `X_1 = X_2 = X` on any signature where `|Ran(X)| ≥ 2`, the
  formula `X ⇝ X` holds on every singleton team (intervening `do(X = x)` yields `X = x` and
  intervening `do(X = x')` yields `X = x'`), whereas `¬(X ⇝ X)` fails on that singleton team.
- **Lean counterexample (`Errata.lean`)**: Over `sigBool1` (`Dom := PUnit`, `Ran _ := Bool`),
  `erratum1_not_semEntailsGCT_recur_uncond` and `erratum1_not_semEntailsCT_recur_uncond` prove
  `¬ FormulaCO.SemEntailsGCT {affects sigBool1 PUnit.unit PUnit.unit} (.neg (affects sigBool1 PUnit.unit PUnit.unit))`
  and the corresponding negation for `FormulaCO.SemEntailsCT`.
- **Amended formalization (`DeductionCO.lean`)**: `ProvableCO.recur` (and the corresponding `recur`
  constructors in `ProvableCOVG`, `ProvableCODG`, `ProvableCOVC`, `ProvableCOVCUnf`,
  `ProvableCODC`, and `ProvableCODCUnf`) includes `(hnd : xs.Nodup)` and `(hlen : 2 ≤ xs.length)`,
  under which soundness and completeness hold (`ProvableCO.soundGCT`, `ProvableCO.completenessGCT`,
  `ProvableCO.completenessCT`).

---

### 2. Variable-Count Hypothesis for Undefinability of `□→` (`arXiv:2201.08750v1`, §4.1, Proposition at `BarberoYang.tex` L2559–2576)

- **Compiled statement**: The unlabelled proposition at `BarberoYang.tex` L2559–2561 assumes only
  that `|Ran(V)| ≥ 2` for at least one variable `V ∈ Dom`, and claims there exists a `CO`-definable
  class of (generalized) causal teams that is not definable by any `□→`-free `CO` formula; its
  proof (L2568) asserts that under this hypothesis there exist recursive function components
  `H ≁ F`.
- **Note**: Every endogenous variable `V` in a recursive structural equation system `F` must
  depend only on `PA_V ⊆ Dom \ {V}`. If at most one variable in `Dom` has range cardinality `≥ 2`
  (either `|Dom| = 1`, or every variable `U ≠ V` satisfies `|Ran(U)| = 1`), then `Ran(PA_V)` is a
  singleton for every `V`, so every endogenous structural function `F_V` is constant (`End(F) =
  Con(F)`). Consequently `End(F) \ Con(F) = ∅` for all `F`, making all recursive equation systems
  `~`-equivalent and every `CO` formula semantically equivalent to a `□→`-free `CO` formula.
- **Lean counterexamples (`Errata.lean`)**: `exists_isCfFree_semEquiv_of_not_two_vars` proves that
  whenever `sig` does not have two distinct variables with range size `≥ 2`, every `α: FormulaCO
  sig` is equivalent over both `GenCausalTeam` and `CausalTeam` to a `□→`-free formula. Concrete
  specializations are proved both for `|Dom| = 1` (`sigBool1_no_cf_undefinable_GCT`,
  `sigBool1_no_cf_undefinable_CT`) and for `|Dom| = 2` (`sigMixed2_no_cf_undefinable_GCT`,
  `sigMixed2_no_cf_undefinable_CT`).
- **Amended formalization (`ExpressivityCO.lean`)**: `exists_not_similar_iff_two_vars_ge_two`
  proves that two non-similar recursive equation systems exist iff there are distinct `u ≠ v` in
  `sig.Dom` with `2 ≤ Fintype.card (sig.Ran u)` and `2 ≤ Fintype.card (sig.Ran v)`, and
  `undefinable_without_cf_GCT` / `undefinable_without_cf_CT` prove the proposition under that exact
  necessary and sufficient condition.

---

### 3. Equivalence Closure in the Causal-Team Flatness Characterization (`arXiv:2201.08750v1`, §4.1, Fact at `BarberoYang.tex` L2008–2012)

- **Compiled statement**: The Fact at `BarberoYang.tex` L2008–2012 states simultaneously for
  generalized causal teams and causal teams that a class `K` is flat iff `K` contains the empty
  team, is causally downward closed, and is closed under causal unions (Definition
  , L1940–1950).
- **Note**: For generalized causal teams this equivalence holds unconditionally
  (`GCTClass.isFlat_iff`). For causal teams, however, Definition  sets
  `End(H) = End(F) \ Con(F)` in `S ∪ T = (S^- ∪ T^-, H)`, stripping constant endogenous variables
  from the function component even when taking the union of two subteams sharing the same equation
  system `F` (`Con(F) ≠ ∅`). Without closure of `K` under causal equivalence `≈`, a flat downward-
  closed class containing `∅` can fail union closure (when `(T^-, F) ∈ K` with `Con(F) ≠ ∅` but
  `(T^-, F_{conFree}) ∉ K`), and conversely an `∅`-containing downward- and union-closed class can
  contain `({s_0}, F)` and `({s_1}, F)` without containing `({s_0, s_1}, F)` (because their causal
  union produces `({s_0, s_1}, F_{conFree})`, which is `≈`-equivalent but not identical to
  `({s_0, s_1}, F)`). Note that in Theorem  both sides already include
  closure under equivalence, so Theorem  itself is unaffected.
- **Lean counterexamples (`Errata.lean`)**: Over `sigBool2` (`Dom := Bool`, `Ran _ := Bool`),
  `K_flat_not_union_isFlat` and `K_flat_not_union_not_isUnionClosed` refute the left-to-right
  implication, while `erratum3_empty_mem_K_union_not_flat`,
  `K_union_not_flat_isDownwardClosed`, `K_union_not_flat_isUnionClosed`, and
  `K_union_not_flat_not_isFlat` refute the right-to-left implication.
- **Amended formalization (`ExpressivityCO.lean`)**: `CTClass.isFlat_iff_of_isEquivClosed` proves
  the causal-team characterization assuming `(heq : K.IsEquivClosed)`.

## Source & Attribution

- **Title**: *Characterizing counterfactuals and dependencies over causal and generalized causal teams*
- **Author(s)**: Fausto Barbero, Fan Yang
- **Copyright**: Copyright © 2022 Fausto Barbero, Fan Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.08750 (`arXiv:2201.08750v1`); arXiv math.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries of Sections 2–5 of
`arXiv:2201.08750v1` (`BarberoYang.tex`) are formalized in
`namespace Papers.arxiv_2201_08750` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no additional axioms or external assumptions. Directed causal graphs and
recursiveness are formulated on `Digraph` and `Digraph.IsAcyclic` from
`PaperLib.Combinatorics.Digraph.Acyclic`.

Section 6 (`Conclusion`) is narrative discussion of prospective extensions (such as non-recursive
unique-solution causal teams and disjunctive counterfactual antecedents) without formal theorem
statements or proofs, and is not formalized. Three minor statement adjustments (with accompanying
counterexamples on concrete causal signatures and teams in `Errata.lean`) are documented in
`## Formalization Notes`:

1. Explicit distinctness (`xs.Nodup`, with `2 ≤ xs.length`) on variable cycles in the `Recur`
   rule.
2. Strengthening the range hypothesis in the `cf`-undefinability proposition of Section 4.1 from
   at least one variable with `|Ran(V)| ≥ 2` to at least two distinct variables with range size
   `≥ 2` (`exists_not_similar_iff_two_vars_ge_two`, `undefinable_without_cf_GCT`,
   `undefinable_without_cf_CT`).
3. Adding closure under causal equivalence `≈` (`CTClass.IsEquivClosed`) to the flatness
   characterization for classes of causal teams (`CTClass.isFlat_iff_of_isEquivClosed`).

## Section-to-Module Mapping

| Paper Section | Module | Main Contents |
|:--- |:--- |:--- |
| §2.1 | `Syntax.lean` | `FormulaCO`, `FormulaCOV`, `FormulaCOD`, embeddings, `IsCfFree`, `CODCtx`, `CODTemplate` |
| §2.2–§2.3 | `Defs.lean`, `Semantics.lean`, `SemanticProps.lean` | `CausalSignature`, `CausalEqns`, `CausalTeam`, `GenCausalTeam`, interventions, `ModelsCT`, `ModelsGCT`, `TEOGENDW`, `LEMIDENTIFY`, `gct_sem_cons_2_ct` |
| §3.1 | `Defs.lean`, `SemanticProps.lean`, `CausalEquiv.lean` | Dummy-argument similarity `Similar`, `LEMINTSIM1`, state/team equivalence `≈`, `PROPEQUIV` |
| §3.2 | `CharEqns.lean` | Characteristic formulas `phiEqns` (`LEMPHIF`), `unfCOV` (`LEMCHARCT`, `LEM_unf_ct`, `LEMCTMODELS`), `splitting_prop`, `LEMORCOLLAPSE` |
| §4.1 | `ExpressivityCO.lean` | `CausalTeam.union` (`union_ct_df`), `IsFlat`, `Preceq` (`fct_preccurlyeq_closure`, `preccurlyeq_prop`), `thetaFormula`, `charSubFormula` (`LEMCHARSUB`, `COROCHARSUB`), `TEOCHARCOCT`, `LEMWOCF`, `cf`-undefinability |
| §4.2 | `DeductionCO.lean`, `CompletenessCO.lean` | `affects` (`X ⇝ Y`), `ProvableCO` (`co-system-df`), soundness, `derivable_rules_co`, canonical model construction, `completeness_co` |
| §5.1 | `ExpressivityExt.lean` | Quotient cardinality `cardQuot`, `muFormula`, `chiFormula` (`phi_u_lm`), `chiCardFormula` (`LEM_chi_prop`), `xiExtFormula` (`LEMNOTSUB`), `char_cov_cod` (`TEOCHARCODGCT` / `TEOCHARCDU`) |
| §5.2 | `DeductionCOV.lean` | `ProvableCOVG` (`COV_system_df`), soundness, `derivable_rules_covvee`, `FormulaCOV.resolutions` (`normal_form_derivable`), `TEOCOMPLCOU` |
| §5.3 | `DeductionCOD.lean` | `ProvableCODG` (`system_cod_g`), `plug_mono` (`monotonicity_derivations`), `derivable_rules_cod`, `cod_constancy_nf`, `instantiation_form`, `instantiation_nf_sem`, `instantiation_prop`, `instantiation_2_form` (`LEMTRACE1COD`), `TEOCOMPCODG` |
| §5.4 | `DeductionCOVC.lean`, `DeductionCODC.lean` | `ProvableCOVC` & `ProvableCODC` (`FunE`), `ProvableCOVCUnf` (`Unf_⋎`), `ProvableCODCUnf` (`Unf_D`), `FunE_lm`, causal-team completeness, uniformity characterization by `Unf_D`, and system equivalences |
| Formalization notes counterexamples | `Errata.lean` | Concrete counterexamples over `sigBool1`, `sigMixed2`, and `sigBool2` accompanying `## Formalization Notes` |
