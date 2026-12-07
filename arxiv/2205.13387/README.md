# Coalgebraic Fuzzy Geometric Logic (`arXiv:2205.13387v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Litan Kumar Das, Kumar Sankar Ray, and Prakash Chandra Mali, *Coalgebraic Fuzzy geometric logic* (`arXiv:2205.13387v2`). Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Coalgebraic Fuzzy geometric logic*
- **Author(s)**: Litan Kumar Das, Kumar Sankar Ray, Prakash Chandra Mali
- **Copyright**: Copyright © 2022 Litan Kumar Das, Kumar Sankar Ray, Prakash Chandra Mali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.13387 (`arXiv:2205.13387v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The formalization covers all definitions, lemmas, propositions, theorems, and corollaries of the source preprint (`arXiv:2205.13387v2`), reusing Mathlib's `unitInterval`, `Order.Frame`, `FrameHom`, `Frm`, `CategoryTheory.ObjectProperty.FullSubcategory`, `CategoryTheory.Endofunctor.Coalgebra`, and `CategoryTheory.Limits.IsTerminal`.

### Modules

- `Papers/arxiv_2205_13387/FuzzyTopology.lean`: Section 2 preliminaries (fuzzy sets, Chang fuzzy topological spaces, frames of fuzzy open sets, categories **FS** and **Fuzzy-Top**, functors $\mathcal{Q}$, $\mathcal{P}$, and $\mathit{PT}$, frame presentations, Kotzé sobriety (**Corollary 1**), coalgebras, and **Theorem 1**).
- `Papers/arxiv_2205_13387/CoalgebraicLogic.lean`: Section 3 coalgebraic fuzzy geometric logic (fuzzy-open predicate liftings, dual predicate liftings with clopenness counterexamples, signatures, modal language **FGML($\Sigma$)**, fuzzy geometric models `FMOD(T)`, truth-degree semantics, **Proposition 1**, **Proposition 2**, and their sober counterparts on **SFuzzy-Top**).
- `Papers/arxiv_2205_13387/FinalModel.lean`: Section 4 canonical and final models (**Proposition 3**, **Lemma 1**, **Proposition 4**, sharp necessary-and-sufficient smallness repair of **Theorem 2**, and the unconditional proof of **Theorem 3**).
- `Papers/arxiv_2205_13387/FreeFrameCounterexample.lean`: free frame `FreeFrame X`, free-frame endofunctor `freeFrameEndofunctor` with 1-operator characteristic signature `freeFrameCharSignature`, and disproof of the unqualified existence claim in **Theorem 2** (`no_final_model_for_freeFrameEndofunctor`).
- `Papers/arxiv_2205_13387/Bisimulation.lean`: Section 5 bisimulations (relational fuzzy images, Aczel–Mendler bisimulations, $\mathcal{R}$-coherence, **Lemma 2**, $\Sigma$-bisimulations, **Corollary 2**, **Corollary 3**, **Theorem 4**, the Conclusion corollary on sober models, and intended-domain non-vacuity witnesses).

## Main Results Correspondence

| Source item (`arXiv:2205.13387v2`) | Lean declaration (`Papers.arxiv_2205_13387.*`) | Notes |
| :--- | :--- | :--- |
| Definition 5 (Section 2) | `FuzzySet.preimage_iSup`, `FuzzySet.preimage_iInf` | Inverse image preserves joins/meets |
| Note 3, Remark 2 (Section 2) | `IsFramePresentation`, `IsFramePresentation.lift` | Frame presentations universal property |
| Corollary 1 (Section 2) | `etaMap`, `IsSober`, `etaIso` | Kotzé sobriety characterization $X \cong \mathit{PT}(\mathcal{P}(X))$ |
| Theorem 1 (Section 2) | `spatialFrmDualEquivSFuzzyTop` | Dual equivalence **S-FRM**$^{\mathrm{op}} \simeq$ **SFuzzy-Top** |
| Definition 25 (Section 3) | `PredicateLifting`, `PredicateLifting.dualApp`, `PredicateLifting.exists_not_open_compl`, `PredicateLifting.exists_dualApp_not_open` | Predicate liftings and sharp clopenness repair for duals (see Notes) |
| Proposition 1 (Section 3) | `FuzzyGeometricModel.hom_preserves_grade`, `SoberModel.hom_preserves_grade` | Model morphisms preserve truth degrees |
| Proposition 2 (Section 3) | `FuzzyGeometricModel.behavEquiv_implies_modalEquiv`, `SoberModel.behavEquiv_implies_modalEquiv` | Behavioural $\Rightarrow$ modal equivalence |
| Proposition 3 (Section 4) | `RelFormulaFrame.instFrame` | Lindenbaum–Tarski quotient is a frame |
| Definition 34, Note 5 (Section 4) | `relEvalMap`, `relEvalMap_preimage_psi` | Continuous evaluation map $\tilde{f} : B \to \mathit{PT}(\mathcal{E})$ |
| Lemma 1, Definition 35 (Section 4) | `relXi_well_defined`, `relXiHom`, `relXiHom_gen` | Well-definedness of $\xi : \mathcal{G}(\mathcal{E}) \to \mathcal{E}$ |
| Proposition 4 (Section 4) | `relEvalMapHom`, `relCanonicalModel_eval` | $\tilde{f}$ is a model morphism; truth lemma |
| Theorem 2 (Section 4) | `no_final_model_for_freeFrameEndofunctor`, `finalModelIsTerminal`, `hasFinalModel_iff_small` | Disproof of unqualified version + sharp `Small` repair (see Notes) |
| Theorem 3 & Remark 3 (Section 4) | `modalEquiv_implies_behavEquiv`, `modalEquiv_iff_behavEquiv` | Unconditional on **SFuzzy-Top** (no smallness hypothesis) |
| Definition 39 (Section 5) | `IsAczelMendlerBisim` | Aczel–Mendler bisimulation with subspace topology `relSubspaceSpace R` (see Notes) |
| Lemma 2 (Section 5) | `isRelCoherent_iff_preimage_eq` | $\mathcal{R}$-coherence $\iff \pi_1^{-1}(\mu) = \pi_2^{-1}(\eta)$ |
| Corollary 2 (Section 5) | `sigmaBisimilar_implies_modalEquiv` | $\Sigma$-bisimilarity $\Rightarrow$ modal equivalence |
| Corollary 3 (Section 5) | `aczelMendlerBisim_is_sigmaBisim` | Aczel–Mendler $\Rightarrow$ $\Sigma$-bisimulation (without monotonicity) |
| Theorem 4 (Section 5) | `sUnion_self_sigmaBisim_is_sigmaBisim`, `iSup_sigmaBisim_is_sigmaBisim` | Union of all $\Sigma$-bisimulations is a $\Sigma$-bisimulation |
| Conclusion (Section 6) | `sober_sigmaBisimilar_implies_behavEquiv` | $\Sigma$-bisimilarity $\Rightarrow$ behavioural equivalence on **SFuzzy-Top** |

## Formalization Notes

1. **Smallness condition for final model existence (Section 4, Theorem 2, `main.tex:599-605`, `arXiv:2205.13387v2`)**:
   In Section 4, the construction of a single universal final model $\mathfrak{F} = (\mathit{PT}(\mathcal{E}), \phi, \mathcal{V}_{\mathcal{F}})$ for an arbitrary endofunctor $T$ on **SFuzzy-Top** with a characteristic signature $\Sigma$ forms the global quotient $\mathcal{E}$ of the infinitary language **FGML($\Sigma$)** and applies $T$ to $\mathit{PT}(\mathcal{E})$. This implicitly assumes that $\mathcal{E}$ is set-sized (small in the ambient universe). Without a size or accessibility hypothesis on $T$, no final model need exist in general: `Papers.arxiv_2205_13387.no_final_model_for_freeFrameEndofunctor` proves under standard Lean axioms that for the free-frame endofunctor `freeFrameEndofunctor` ($S \mapsto \mathit{PT}(\mathrm{FreeFrame}(\mathcal{P}(S)))$) equipped with its single-operator unary characteristic signature `freeFrameCharSignature` (`freeFrameCharSignature_isCharacteristic`), the category `FMOD(T)` has no final (terminal) object for any set $\Phi$ of propositional variables (via a Lambek-style isomorphism $\mathcal{F} \cong \mathit{PT}(\mathrm{FreeFrame}(\mathcal{P}(\mathcal{F}) \oplus \Phi))$ contradicting Cantor's theorem).

   The sharp necessary and sufficient condition is that the global Lindenbaum–Tarski quotient `GlobalFormulaQuotient T sig Φ` is small (`Small.{u}`). Under this exact hypothesis, `Papers.arxiv_2205_13387.finalModelIsTerminal` proves that the paper's canonical model `finalModel` is terminal in `FMOD(T)`, and `Papers.arxiv_2205_13387.hasFinalModel_iff_small` establishes that `Small.{u} (GlobalFormulaQuotient T sig Φ)` is both necessary and sufficient for a final model to exist. Non-vacuity on nontrivial models is witnessed by `Papers.arxiv_2205_13387.id_finalModel_nonvacuity` for the identity endofunctor on **SFuzzy-Top** and the two-state flip-flop model `flipFlopModel`.

   Notably, **Theorem 3** (Section 4, `main.tex:607-613`) does **not** require a global final model or any smallness hypothesis: `Papers.arxiv_2205_13387.modalEquiv_implies_behavEquiv` proves unconditionally that modal equivalence implies behavioural equivalence for every endofunctor $T$ on **SFuzzy-Top** with a characteristic signature by constructing the set-sized relative canonical model `relCanonicalModel` over the pair $\{\mathcal{B}_1, \mathcal{B}_2\}$.

2. **Clopenness guard for dual predicate liftings (Section 3, Definition 25, `main.tex:368-375`, `arXiv:2205.13387v2`)**:
   Definition 25 defines the dual $\breve{\lambda}(\mu_1, \dots, \mu_n) = 1 - \lambda(1 - \mu_1, \dots, 1 - \mu_n)$ for $\mu_i \in \mathcal{Q}(S)$. In an arbitrary Chang fuzzy topological space $(S, \tau_S)$, fuzzy open sets are not closed under complementation: `Papers.arxiv_2205_13387.PredicateLifting.exists_not_open_compl` constructs a 2-point Sierpinski fuzzy space where $\mu \in \mathcal{Q}(S)$ has $1 - \mu \notin \mathcal{Q}(S)$, and `Papers.arxiv_2205_13387.PredicateLifting.exists_dualApp_not_open` shows that even for clopen inputs $\mu_i$, the complement $1 - \lambda_S(1 - \mu_1, \dots, 1 - \mu_n)$ need not lie in $\mathcal{Q}(TS)$. Accordingly, `Papers.arxiv_2205_13387.PredicateLifting.dualApp` requires the sharp clopenness hypothesis `∀ i, FuzzySet.compl (μ i).val ∈ S.top.IsOpen` so that $\lambda_S(1 - \mu_1, \dots, 1 - \mu_n)$ is well-typed, and returns a `FuzzySet (T.obj S)` rather than `FuzzyOpens (T.obj S)`.

3. **Induced fuzzy subspace topology on bisimulation relations (Section 2, Definition 21, `main.tex:306-318`; Section 5, Definition 39 and Lemma 2, `main.tex:630-643` and `main.tex:659-672`, `arXiv:2205.13387v2`)**:
   Definitions 21 and 39 treat a relation $\mathcal{R} \subseteq B_1 \times B_2$ as a fuzzy topological space with continuous projections $\pi_1 : \mathcal{R} \to B_1$ and $\pi_2 : \mathcal{R} \to B_2$ without explicitly naming its fuzzy topology until Lemma 2 (`main.tex:659-660`, *"equipped with the fuzzy subspace topology"*). Following Lemma 2, `IsCoalgebraBisim` and `IsAczelMendlerBisim` fix the canonical induced subspace fuzzy topology `relSubspaceSpace R` generated by $\pi_1^{-1}(\tau_{B_1}) \cup \pi_2^{-1}(\tau_{B_2})$ (the coarsest fuzzy topology making both projections fuzzy continuous).

4. **Generalization of Corollary 3 (Section 5, `main.tex:684-717`, `arXiv:2205.13387v2`)**:
   The source proof of Corollary 3 passes through intermediate inequalities involving $\pi_2^{-1}(\mathcal{R}[\mu_i])$ using monotonicity of $\Sigma$, although $\mathcal{R}[\mu_i]$ need not be fuzzy open in general. Because Lemma 2 (`isRelCoherent_iff_preimage_eq`) already yields the exact equality $\pi_1^{-1}(\mu_i) = \pi_2^{-1}(\eta_i)$ for every $\mathcal{R}$-coherent pair $(\mu_i, \eta_i)$ of fuzzy open sets, naturality of $\lambda$ directly establishes equality in `Papers.arxiv_2205_13387.aczelMendlerBisim_is_sigmaBisim` without assuming monotonicity of $\Sigma$.
