# Elements of a Lie algebra acting nilpotently in all its representations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

No mathematical discrepancies were found in the compiled statements or proofs of O. G. Styrt, *Elements of a Lie algebra acting nilpotently in all its representations* (`arXiv:2209.13309`, 2022). Routine tacit conventions from the paper—specifically finite-dimensionality of the Lie algebra and its representations, $V \ne 0$ in Theorem 3(i), and $\dim V \ge 2$ for the simplicity of $\mathfrak{sl}(V)$—are recorded explicitly as hypotheses in the Lean signatures.

## Source & Attribution

- **Title**: *Elements of a Lie algebra acting nilpotently in all its representations*
- **Author(s)**: O. G. Styrt
- **Copyright**: Copyright © 2022 O. G. Styrt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.13309 (`arXiv:2209.13309v1`); arXiv math.AG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This repository formalizes O. G. Styrt's paper *Elements of a Lie algebra acting nilpotently in all its representations* (`arXiv:2209.13309`, 2022). Given a finite-dimensional Lie algebra $\mathfrak{g}$ over an algebraically closed field $k$ of characteristic zero, let $\pi \colon \mathfrak{g} \twoheadrightarrow \mathfrak{h} := \mathfrak{g}/\operatorname{rad}\mathfrak{g}$ denote the canonical projection onto its semisimple quotient, and let $N_{\mathfrak{h}} = \{e \in \mathfrak{h} \mid \operatorname{ad}_{\mathfrak{h}} e \text{ is nilpotent}\}$ be the nilpotent cone of $\mathfrak{h}$.

The main result (Theorem 1) characterizes the elements $a \in \mathfrak{g}$ that act nilpotently in every finite-dimensional representation of $\mathfrak{g}$ by the intrinsic condition
$$
a \in [\mathfrak{g}, \mathfrak{g}] \quad \text{and} \quad \pi(a) \in N_{\mathfrak{g}/\operatorname{rad}\mathfrak{g}}.
$$

The proof combines:
1. **Derivations and generalized eigenspaces (§2, Lemma 1)**: For any derivation $d$ of a finite-dimensional algebra $A$ over an algebraically closed field $k$ with $\operatorname{char} k = 0$ or $\operatorname{char} k > \dim A$, products of generalized eigenvectors add eigenvalues, so left and right multiplication by any element in a nonzero generalized eigenspace of $d$ are nilpotent.
2. **Killing-form orthogonality in semisimple Lie algebras (§2, Lemma 2 & Theorem 2)**: In a finite-dimensional semisimple Lie algebra $\mathfrak{h}$ over $k$, every $e \in N_{\mathfrak{h}}$ is Killing-orthogonal to its centralizer $\mathfrak{z}_{\mathfrak{h}}(e)$, yielding $e \in N_{\mathfrak{h}} \iff e \in [e, \mathfrak{h}]$, as well as the corresponding operator criterion $X \text{ nilpotent} \iff X \in [X, \mathfrak{gl}(V)]$ on $\mathfrak{gl}(V)$ and $\mathfrak{sl}(V)$.
3. **Weight subspaces and Lie's theorem (§2, Theorem 3 & Corollaries 1–3)**: For any ideal $\mathfrak{a} \trianglelefteq \mathfrak{g}$ and weight $\xi \in P_{\mathfrak{a}}$, $[\mathfrak{g}, \mathfrak{a}] \subseteq \ker \xi$ and the weight subspace $V_{\xi}(\mathfrak{a})$ is $\mathfrak{g}$-invariant. In particular, on every finite-dimensional irreducible $\mathfrak{g}$-module $V$, $\operatorname{rad} \mathfrak{g}$ acts by scalar multiples of the identity and $(\operatorname{rad} \mathfrak{g}) \cap [\mathfrak{g}, \mathfrak{g}]$ acts by zero.
4. **Main characterization (§3)**: Passing to representations factored through $[\mathfrak{g}, \mathfrak{g}]$ and $\operatorname{rad}\mathfrak{g}$ yields necessity, while decomposing $a \in [\mathfrak{g}, \mathfrak{g}]$ with $\pi(a) \in N_{\mathfrak{h}}$ into $[a, \mathfrak{g}] + ((\operatorname{rad} \mathfrak{g}) \cap [\mathfrak{g}, \mathfrak{g}])$ and filtering any finite-dimensional representation by irreducible composition factors establishes sufficiency.

## Scope

All definitions and proofs are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom axioms. Following the paper's standing conventions, Lie algebras and their representations are finite-dimensional over an algebraically closed field $k$ of characteristic zero (with Lemma 1 also formalized for algebraically closed fields of characteristic $p > \operatorname{finrank}_k A$, and $2 \le \operatorname{finrank}_k V$ made explicit for the simplicity remark on $\mathfrak{sl}(V)$).

## Module Structure & Source Mapping

All declarations live in the namespace `Papers.arxiv_2209_13309`.

- `Papers/arxiv_2209_13309.lean` — Top-level umbrella exporting all four modules.
- `Papers/arxiv_2209_13309/Derivations.lean` — §2: Eigenspace and generalized-eigenspace product properties under derivations (`mul_mem_eigenspace_add`, `mul_mem_maxGenEigenspace_add`) and Lemma 1 (`mul_pow_finrank_eq_zero_of_mem_maxGenEigenspace`, `mulFlip_pow_finrank_eq_zero_of_mem_maxGenEigenspace`, `isNilpotent_mul_of_mem_maxGenEigenspace`, `isNilpotent_mulFlip_of_mem_maxGenEigenspace`).
- `Papers/arxiv_2209_13309/Semisimple.lean` — §1–§2: Nilpotent cone `nilpotentSet` ($N_{\mathfrak{h}}$), Killing-orthogonality of centralizers (`orthogonal_ker_ad_eq_range_ad`), Lemma 2 (`killingForm_eq_zero_of_mem_nilpotentSet_of_lie_eq_zero`), Theorem 2 (`mem_nilpotentSet_iff_mem_range_ad`, `mem_nilpotentSet_iff_exists_lie_eq`), and the $\mathfrak{sl}(V)$ / $\mathfrak{gl}(V)$ operator nilpotence criterion (`traceZeroEnd`, `isKilling_traceZeroEnd`, `isSimple_traceZeroEnd`, `isNilpotent_iff_mem_traceZeroEnd_and_mem_nilpotentSet`, `range_ad_end_le_traceZeroEnd`, `mem_range_ad_end_iff_exists_traceZero`, `range_ad_end_eq_map_traceZeroEnd`, `isNilpotent_end_iff_mem_range_ad`, `isNilpotent_end_iff_exists_lie_eq`).
- `Papers/arxiv_2209_13309/Weights.lean` — §2: Weight subspaces `weightSubspace` ($V_\xi(\mathfrak{a})$), weight sets `weightSet` ($P_{\mathfrak{a}}$), Theorem 3 (`weightSet_top_nonempty_of_isSolvable`, `apply_lie_eq_zero_of_mem_weightSet`, `lieIdeal_bracket_le_ker_of_mem_weightSet`), Corollary 1 (`lie_mem_weightSubspace`, `weightLieSubmodule`), Corollary 2 (`exists_toEnd_eq_smul_id_of_mem_radical`), and Corollary 3 (`toEnd_eq_zero_of_mem_radical_inf_derivedSeries`).
- `Papers/arxiv_2209_13309/Main.lean` — §1 & §3: Quotient-induced representations (`toEnd_compHom_mkQ`), necessity and sufficiency directions (`mem_derivedSeries_one_of_forall_isNilpotent`, `quotientRadical_mem_nilpotentSet_of_forall_isNilpotent`, `exists_lie_add_mem_radical_inf_derivedSeries`, `isNilpotent_toEnd_of_isIrreducible`, `exists_compositionSeries_lieSubmodule`, `isNilpotent_toEnd_of_mem_derivedSeries_and_quotientRadical`), Theorem 1 (`forall_isNilpotent_toEnd_iff_mem_derivedSeries_and_quotientRadical`), and concrete $\mathfrak{gl}_2(k)$ non-vacuity and sharpness checks.
