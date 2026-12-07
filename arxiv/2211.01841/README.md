# Grounding Game Semantics in Categorical Algebra (`arXiv:2211.01841`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jérémie Koenig, *"Grounding Game Semantics in Categorical
Algebra"* (`arXiv:2211.01841`, EPTCS 372, ACT 2021), verified entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

All compiled definitions, examples, propositions, adjunctions, and theorems in
`main.tex` are formalized faithfully under
`namespace Papers.arxiv_2211_01841`, reusing Mathlib's `PFunctor`, `PFunctor.M`,
`CompletePartialOrder`, `ScottContinuous`, `Order.Ideal`, `PartOrd`, and `Endofunctor.Algebra` /
`Coalgebra` together with Cslib's `PFunctor.FreeM`. Theorem `\ref{thm:stratspec}` and the
partial-coterm bijection $\bar{S}_E(X) \simeq E^\infty(X_\bot)$ are proved unconditionally for all
effect signatures (including infinite arities), while Theorem `\ref{thm:idealstrat}` is refined
with its sharp necessary and sufficient finitary-arity condition (together with a compactness
counterexample on infinite-arity signatures such as `readnatSig`; see
[Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Grounding Game Semantics in Categorical Algebra*
- **Author(s)**: Jérémie Koenig
- **Copyright**: Copyright © 2022 Jérémie Koenig (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.01841 (`arXiv:2211.01841v1`); DOI: https://doi.org/10.4204/EPTCS.372.26
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Finitary-arity hypothesis in Theorem `\ref{thm:idealstrat}` (`main.tex:1433-1473`, `arXiv:2211.01841`)

Section 2.2 (`main.tex:418-424`) allows effect signatures with infinite arity sets (giving
$\mathsf{readnat} : \mathbb{N}$ as a motivating example, formalized as
`Papers.arxiv_2211_01841.readnatSig`). Theorem `\ref{thm:idealstrat}` (`main.tex:1433-1438`)
then states that $\bar{S}_E(X) \cong \mathcal{I} E^*(X_\bot)$ for an arbitrary effect signature $E$
and set $X$.

When $E$ contains an operation $m$ whose arity $\mathsf{ar}(m)$ is infinite, no partial-order
isomorphism $\bar{S}_E(X) \simeq_o \mathcal{I} E^*(X_\bot)$ exists (for any outcome set $X$,
including $X = \varnothing$): every order-theoretically compact element of $\bar{S}_E(X)$ is a
finite set of coplays and therefore has only finitely many costrategies below it, whereas in
$\mathcal{I} E^*(X_\bot)$ the principal ideal ${\downarrow}\underline{m}(b_0)_n$ (with
$b_0 := \underline{m}(\underline{\bot})_k$) is compact yet dominates infinitely many distinct
principal ideals ${\downarrow}\underline{m}(n \mapsto \text{if } n = n_0 \text{ then } b_0
\text{ else } \underline{\bot})$ for $n_0 \in \mathsf{ar}(m)$. In the paper's proof sketch
(`main.tex:1444-1471`), the map $\hat{c}^E_X$ fails to be inverse to $\hat{d}^E_X$ when
$\mathsf{ar}(m)$ is infinite, because an ideal of finitely supported $\underline{m}$-terms has the
same coordinate projections as ${\downarrow}\underline{m}(b_0)_n$.

This is proved and sharply repaired in `Papers/arxiv_2211_01841/IdealStrategies.lean`:

- **General counterexample**:
  `Papers.arxiv_2211_01841.isEmpty_orderIso_costrategy_idealTerm_of_infinite_arity` proves
  `IsEmpty (Costrategy E X ≃o Order.Ideal (PartialTerm E (Flat X)))` for every $E$ with some
  $m \in E$ satisfying `Infinite (E.B m)` and every $X$.
- **Concrete counterexamples on `readnatSig`**:
  `Papers.arxiv_2211_01841.not_nonempty_orderIso_readnat_punit` and
  `Papers.arxiv_2211_01841.not_nonempty_orderIso_readnat_pempty`.
- **Sharp repair**: assuming `[∀ m : E.A, Finite (E.B m)]`,
  `Papers.arxiv_2211_01841.costrategyIsoIdealTerm` and
  `Papers.arxiv_2211_01841.costrategyOrderIsoIdealTerm` establish
  $\bar{S}_E(X) \cong \mathcal{I} E^*(X_\bot)$ in $\mathbf{DCPO}_{\bot!}$ and as partial orders,
  following the paper's algebra/coalgebra construction together with an explicit minimal-invariance
  proof, and `Papers.arxiv_2211_01841.idealTermEquivCoterm` deduces
  $\mathcal{I} E^*(X_\bot) \simeq E^\infty(X_\bot)$ (`main.tex:1475-1477`).
- **Exact necessary and sufficient characterization**:
  `Papers.arxiv_2211_01841.nonempty_orderIso_costrategy_idealTerm_iff` proves
  `Nonempty (Costrategy E X ≃o Order.Ideal (PartialTerm E (Flat X))) ↔ ∀ m : E.A, Finite (E.B m)`.
- **Unconditional results**: Theorem `\ref{thm:stratspec}`
  (`Papers.arxiv_2211_01841.costrategyAlg_isInitial`,
  `Papers.arxiv_2211_01841.costrategyCoalg_isTerminal`) and the bijection
  $\bar{S}_E(X) \simeq E^\infty(X_\bot)$ (`Papers.arxiv_2211_01841.costrategyEquivCoterm`) hold
  unconditionally for all effect signatures $E$ (including `readnatSig`), as witnessed jointly in
  `Papers.arxiv_2211_01841.readnat_stratspec_holds_while_idealstrat_fails` and
  `Papers.arxiv_2211_01841.greeting_nonvacuity`.

## Structure & Coverage

| Source Section / Item (`main.tex`) | Module | Main Declarations |
| :--- | :--- | :--- |
| Ex. 1 (`ex:monadic`, 287–331) | `Signatures.lean` | `GreetingMonad`, `GreetingMonad.mu_eta`, `GreetingMonad.mu_map_eta`, `GreetingMonad.mu_assoc`, `GreetingMonad.greeting`, `GreetingMonad.greeting_apply` |
| Ex. 2 & §2.2 (`ex:algebraic`, 355–424) | `Signatures.lean` | `EffectSignature` (`PFunctor`), `Term` (`PFunctor.FreeM`), `greetingSig`, `greetingTerm`, `readnatSig` |
| §2.3 (`def:sigendo`, 435–572) | `Signatures.lean` | `sigFunctor`, `sigPlusFunctor`, `evalTerm`, `evalCounit`, `freeAlgAdjunction`, `termAlg_initial`, `termPlusAlg_initial` |
| §2.4 (655–695) | `Signatures.lean` | `Coterm` (`PFunctor.M`), `cotermDest`, `cotermCoalg`, `cotermCorec`, `cotermCoalg_terminal` |
| §3.3 (1096–1148) | `PointedDCPO.lean` | `PointedDCPO`, `PiObj`, `Lifted`, `Flat`, `flatDomainAdj` |
| §3.3 coalesced sums (1125–1131) | `CoalescedSum.lean` | `CoalescedSum`, `CoalescedBinSum`, `PointedDCPO.coalescedInj_comp_desc`, `PointedDCPO.coalescedDesc_unique`, `PointedDCPO.binInl_comp_desc`, `PointedDCPO.binInr_comp_desc`, `PointedDCPO.binDesc_unique` |
| §3.3 $\mu F = \nu F$ (1150–1157) | `Bilimit.lean` | `LocallyContinuous`, `isInitial_of_minimalInvariant`, `isTerminal_of_minimalInvariant`, `exists_coinciding_initial_algebra_terminal_coalgebra` |
| §3.2 (`def:costrat`, Prop., 937–1071) | `Costrategies.lean` | `Coplay`, `Coplay.Prefix`, `Coplay.Coherent`, `Costrategy`, `Costrategy.instCompletePartialOrder`, `costrategyOfTerm_injective` |
| §3.4 (`def:endocpo`, `thm:stratspec`, 1177–1251) | `Costrategies.lean` | `sigDCPOFunctor`, `sigPlusDCPOFunctor`, `locallyContinuous_sigPlusDCPOFunctor`, `costrategyAlg_isInitial`, `costrategyCoalg_isTerminal` |
| §3.5 $\bar{S}_E(X) \simeq E^\infty(X_\bot)$ (1475–1483) | `CotermEquiv.lean` | `cotermOfCostrategy`, `costrategyOfCoterm`, `costrategyEquivCoterm` |
| §3.5 ideals & square (1291–1398) | `IdealCompletion.lean` | `IdealCompletion`, `idealCompletionDCPOAdj`, `idealCompletionPointedAdj`, `liftDCPOAdj`, `liftPartOrdAdj`, `OrderedSigObj`, `PartialTerm`, `PartialTerm.isLUB_pair_boundedSup` |
| §3.5 (`thm:idealstrat`, 1433–1477) | `IdealStrategies.lean` | `isEmpty_orderIso_costrategy_idealTerm_of_infinite_arity`, `not_nonempty_orderIso_readnat_punit`, `costrategyIsoIdealTerm`, `costrategyOrderIsoIdealTerm`, `nonempty_orderIso_costrategy_idealTerm_iff`, `idealTermEquivCoterm` |
| §4.3 (1636–1685) & witnesses | `MultiSorted.lean` | `MultiSortedSignature`, `EffectSignature.toMultiSorted`, `greeting_nonvacuity`, `readnat_stratspec_holds_while_idealstrat_fails`, `multiSorted_nonvacuity` |
