# Formalization of `arXiv:2203.13970v1`: *An Epistemic Interpretation of Tensor Disjunction*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations refer to the compiled LaTeX source of `arXiv:2203.13970v1` (`arxivtensor.tex`, lines 1–1635 before `\end{document}`).

### 1. Side Condition on Universal Instantiation (`\subforall`) and Soundness (Theorem 22 & Theorem 38)

- **Source location**: `arXiv:2203.13970v1` (`arxivtensor.tex`), Section 4, `\subforall` in the system table (line 887) and side-condition clause (line 918), Theorem 22 (`thm.soundness`, lines 1125–1129), and Section 5.1 Theorem 38.
- **Note**: The paper states axiom schema `\subforall` as $\forall p\,\varphi \to \varphi[\psi/p]$ under the sole side condition that $\psi$ is free for $p$ in $\varphi$, with no syntactic restriction on $\psi$ or on the occurrence positions of $p$ in $\varphi$. Under this condition alone, Theorem 22 (`thm.soundness`)—and consequently Theorem 38 for $\mathsf{S5KhPAL\Pi^+ G}$—does not hold over all epistemic models, for two distinct reasons:
  1. **Occurrences of $p$ inside $\mathsf{Kh}$**: Even for a purely propositional replacement $\psi = q \lor \neg q$, which is free for $p$ in $\varphi = (\mathsf{Kh}\, p \leftrightarrow \mathsf{K}\, p)$, the universal formula $\forall p\,(\mathsf{Kh}\, p \leftrightarrow \mathsf{K}\, p)$ is globally valid while $\varphi[\psi/p] = (\mathsf{Kh}(q \lor \neg q) \leftrightarrow \mathsf{K}(q \lor \neg q))$ fails on a two-world model where $q$ is true at one world and false at the other. Moreover, if $\psi$ contains epistemic or dynamic modalities and $p$ occurs inside $\mathsf{Kh}$, the literal syntactic substitution $\varphi[\psi/p]$ is not well-formed in $\mathbf{PALKh\Pi}$ (since $\mathsf{Kh}$ only takes $\mathbf{PL}^\otimes$-formulas).
  2. **Occurrences of $p$ inside public announcements $[\cdot]$ (within $\mathbf{PAL\Pi}$)**: Even when both $\varphi$ and $\psi$ are quantifier-free and $\mathsf{Kh}$-free, taking $\varphi = ([r] p \leftrightarrow (r \to p))$ ($r \neq p$) and $\psi = \mathsf{K}\, q$ yields a globally valid universal formula $\forall p\,\varphi$ (by `\Anp`) where $\psi$ is free for $p$ in $\varphi$, yet $\varphi[\psi/p] = ([r]\mathsf{K}\, q \leftrightarrow (r \to \mathsf{K}\, q))$ fails on a two-world model in which $r$ and $q$ both hold at exactly one of the two worlds (evaluated at that world).
- **Lean counterexamples**: Both counterexamples are formalized and proved on the genuine two-world epistemic model `World := ULift Bool` with `val := fun _ ↦ {b | b.down = true}` in [`Substitution.lean`](Papers/arxiv_2203_13970/Substitution.lean):
  - `PALKhPiFormula.not_valid_subforall_kh_ofPL`
  - `PALKhPiFormula.not_valid_subforall_announce_k`
- **Formalized statement**: Both `SKhPALPiProvable.subforall` ([`ProofSystem.lean`](Papers/arxiv_2203_13970/ProofSystem.lean)) and `SKhPALPiGProvable.subforall` ([`GenTensorProofSystem.lean`](Papers/arxiv_2203_13970/GenTensorProofSystem.lean)) replace the side condition with `AdmissibleSubst p ψ φ` ([`Substitution.lean`](Papers/arxiv_2203_13970/Substitution.lean), [`GenTensorSubstitution.lean`](Papers/arxiv_2203_13970/GenTensorSubstitution.lean)): `ψ.IsFreeFor p φ` AND either `∃ q, ψ = .var q` (arbitrary atom-for-atom substitution, valid even inside $\mathsf{Kh}$ and $[\cdot]$) OR (`¬ φ.OccursFreeInKh p` and either `¬ φ.OccursFreeInAnnounceBody p` or `ψ.IsClassicalProp`). Under `AdmissibleSubst`, the Semantic Substitution Lemma (`satisfies_substVar_iff`) and soundness of both $\mathsf{S5KhPAL\Pi^+}$ (`SKhPALPiProvable.valid`, Theorem 22) and $\mathsf{S5KhPAL\Pi^+ G}$ (`SKhPALPiGProvable.valid`, Theorem 38) hold universally, and every application of `\subforall` in the paper's proofs ($\Anid$, $\Anexists$, `lem.anrank`, and $\mathsf{S5\Pi^+}$) satisfies `AdmissibleSubst`.

### 2. Boundary Case in Proposition 45 (3) (`prop.TBred`)

- **Source location**: `arXiv:2203.13970v1` (`arxivtensor.tex`), Section 5.3, Proposition 45 (3) (`prop.TBred`).
- **Note**: Item (3) in the source states $1 \le k \le n$ for reducing $\otimes_n^k(\alpha_1, \dots, \alpha_{n-1}, \top)$ to $\otimes_{n-1}^{k-1}(\alpha_1, \dots, \alpha_{n-1})$. At the boundary $k = 1$, the reduced index $k - 1 = 0$ falls outside the $1 \le k' \le n - 1$ range of $\otimes_{n-1}^{k'}$.
- **Formalized statement**: The formalization splits the cases in [`Undefinability.lean`](Papers/arxiv_2203_13970/Undefinability.lean): `PLGenTensorFormula.supports_genTensor_top_last_iff` proves the reduction to $\otimes_{n-1}^{k-1}(\alpha_1, \dots, \alpha_{n-1})$ for `2 ≤ k ≤ n` (with `3 ≤ n`), while `PLGenTensorFormula.supports_genTensor_top_last_one_iff` proves that at `k = 1` the formula $\otimes_n^1(\alpha_1, \dots, \alpha_{n-1}, \top)$ is support-equivalent to $\top$.

## Source & Attribution

- **Title**: *An Epistemic Interpretation of Tensor Disjunction*
- **Author(s)**: Haoyu Wang, Yanjing Wang, Yunsong Wang
- **Copyright**: Copyright © 2022 Haoyu Wang, Yanjing Wang, Yunsong Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.13970 (`arXiv:2203.13970v1`); arXiv math.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all formalizable definitions, propositions, lemmas, theorems, and corollaries in Sections 2–5 of `arXiv:2203.13970v1` (`arxivtensor.tex`, lines 1–1635 before `\end{document}`, excluding `%`-commented draft/appendix material), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Statements build directly on canonical shared propositional dependence and inquisitive logic carriers (`PropAssignment`, `PropTeam`, `IntFormula`, `DepFormula`, `inqB`, `inqBTensor`) from `PaperLib.Logic.TeamSemantics.DependenceSyntax`.

### Explicit Side Conditions and Scope Notes

- **Substitution admissibility (`\subforall`, Theorem 22, and Theorem 38, Sections 4 & 5.1)**: The paper's statement of `\subforall` ($\forall p\,\varphi \to \varphi[\psi/p]$ requiring only that $\psi$ is free for $p$ in $\varphi$) is unsound over $\mathbf{PALKh\Pi}$ through both $\mathsf{Kh}$ and $[\cdot]$. The formalization equips `SKhPALPiProvable.subforall` and `SKhPALPiGProvable.subforall` with the sharp admissibility condition `AdmissibleSubst` and includes compiling two-world counterexamples (`not_valid_subforall_kh_ofPL`, `not_valid_subforall_announce_k`) in `Substitution.lean`; see `## Formalization Notes`.
- **Distinctness in `\SU` (Section 4) and `\Khgt` (Section 5.1)**: `SKhPALPiProvable.su` requires `p ≠ q`, and `valid_kh_genTensor_biimp` / `SKhPALPiGProvable.khGt` require the fresh atoms `ps : Fin n → P` to be pairwise distinct (`Function.Injective ps`) and not free in any argument $\alpha_j$.
- **Infinite propositional vocabulary (`[Infinite P]`)**: Expressive reduction (`lem.redkh`, `lem.anrank`, `lem.redan`, `lem.express`, `thm.express`, $\mathbf{PALKh\Pi G} \equiv \mathbf{PALKh\Pi}$), Henkin completeness (`prop.s5+`, `thm.comppalkhpi`, and Section 5.1 completeness of $\mathsf{S5KhPAL\Pi^+ G}$), and uniform non-definability (`thm.definegt`) explicitly take the paper's standing `[Infinite P]` hypothesis.
- **Boundary case in Proposition 45 (3) (`prop.TBred`, Section 5.3)**: `supports_genTensor_top_last_iff` handles `2 ≤ k ≤ n` and `supports_genTensor_top_last_one_iff` handles `k = 1`; see `## Formalization Notes`.
- **Semantic equivalence between $\mathbf{PL}^{\otimes}$ and $\mathbf{DepFormula}$**: `PLTensorFormula.mem_inqLTensor_iff_toDepFormula_mem_inqBTensor` establishes the semantic equivalence between inquisitive support validity of $\mathbf{PL}^{\otimes}$ and propositional dependence team validity.

## Section-to-Module Mapping

| Source Section | Source Items | Lean Module |
|:--- |:--- |:--- |
| Section 2 (`sec.def`) | $\mathbf{PL}^\otimes$, epistemic models, support semantics, downward closure, $\mathbf{InqL}^\otimes$, team-logic bridge | [`Defs.lean`](Papers/arxiv_2203_13970/Defs.lean) |
| Section 3 (`sec.deldef`) | Resolution spaces/sets (`def.rs`, `def.resolution`), `prop.negation`, `prop.rind`, $\mathbf{PALKh\Pi}$ (`def.semantics`), `prop.nept`, `prop.Kh2K`, `prop.K2Kh`, `prop.rRE` | [`Defs.lean`](Papers/arxiv_2203_13970/Defs.lean), [`PALKhPi.lean`](Papers/arxiv_2203_13970/PALKhPi.lean) |
| Section 3.1–3.2 (`sec.exp`) | `prop.khtensor`, `prop.khreduction`, `prop.anreduction`, `lem.modelstate`, `rem.equivsemantics`, `ent` ($\mathbf{KhL} = \mathbf{InqL}^\otimes$) | [`Expressivity.lean`](Papers/arxiv_2203_13970/Expressivity.lean) |
| Section 4 (`sec.axiom`) | `evalProp`, `AdmissibleSubst`, $\mathtt{SUB_\forall}$ counterexamples | [`Substitution.lean`](Papers/arxiv_2203_13970/Substitution.lean) |
| Section 4 (`sec.axiom`) | Systems $\mathsf{S5KhPAL\Pi^+}$ and $\mathsf{S5\Pi^+}$, `thm.soundness`, alpha-renaming | [`ProofSystem.lean`](Papers/arxiv_2203_13970/ProofSystem.lean) |
| Section 4.1 | $\Anid$, $\Anexists$, `lem.redkh`, `arank`, `lem.anrank`, `lem.redan`, `lem.express`, `thm.express` | [`ProofReduction.lean`](Papers/arxiv_2203_13970/ProofReduction.lean) |
| Section 4.2 (`prop.s5+`, `thm.comppalkhpi`) | Countable-fragment pullback, Henkin saturation, Truth Lemma, Fine's bounded equivalence, completeness of $\mathsf{S5\Pi^+}$ and $\mathsf{S5KhPAL\Pi^+}$ | [`S5PiSmallModel.lean`](Papers/arxiv_2203_13970/S5PiSmallModel.lean), [`S5PiHenkinModel.lean`](Papers/arxiv_2203_13970/S5PiHenkinModel.lean), [`S5PiCompleteness.lean`](Papers/arxiv_2203_13970/S5PiCompleteness.lean) |
| Section 5.1 (`sec.gtensor`) | $\mathbf{PL}^{\otimes_n^k}$, $\mathbf{PALKh\Pi G}$, generalized resolutions (`def.general R`), `prop.KhTeq`, `def.gt`, resolution non-emptiness, `prop.semantic tensor`, $\mathbf{PALKh\Pi G} \equiv \mathbf{PALKh\Pi}$, $\mathsf{S5KhPAL\Pi^+ G}$ soundness and completeness | [`GeneralTensor.lean`](Papers/arxiv_2203_13970/GeneralTensor.lean), [`GenTensorSubstitution.lean`](Papers/arxiv_2203_13970/GenTensorSubstitution.lean), [`GenTensorValidities.lean`](Papers/arxiv_2203_13970/GenTensorValidities.lean), [`GenTensorProofSystem.lean`](Papers/arxiv_2203_13970/GenTensorProofSystem.lean) |
| Section 5.2 | Support semantics for $\otimes_n^k$, `prop.modelstateT`, $\mathbf{KhL}^{\otimes_n^k} = \mathbf{InqL}^{\otimes_n^k}$, realizations (`def.RR`), normal form (`prop.INF`), equal expressivity with $\mathbf{InqB}$ | [`Realizations.lean`](Papers/arxiv_2203_13970/Realizations.lean) |
| Section 5.2 Corollary | General tensors in $\mathbf{PD}$, $\mathbf{PD}^\vee$, $\mathbf{PID}$, and $\mathbf{InqB}$ (equal expressivity across all eight team logics) | [`TeamExpressivity.lean`](Papers/arxiv_2203_13970/TeamExpressivity.lean) |
| Section 5.3 (`T23`) | `prop.TBred`, contexts, uniform definability, relativized equivalence ($\equiv_s$), 6-world countermodel, `lem.T23`, non-definability of $\otimes_3^2$, `thm.definegt` | [`Undefinability.lean`](Papers/arxiv_2203_13970/Undefinability.lean), [`DefinabilityClassification.lean`](Papers/arxiv_2203_13970/DefinabilityClassification.lean) |
| Umbrella module | Re-exports all 17 leaf modules | [`../arxiv-2203.13970.lean`](Papers/arxiv_2203_13970/) |
