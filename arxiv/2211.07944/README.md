# Formalization of "Cohomology of modified Rota-Baxter Leibniz algebra of weight $\lambda$"

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Definition 4.1 (`main.tex`, Section 4, lines 327 and 330)**:
   - **Note**: In the definition of the chain map
     $\phi^n : C^n_{LA}(\mathfrak{g}, V) \to C^n_{mRBO}(\mathfrak{g}, V)$, line 327 writes
     $\phi^0(f) = \mathrm{Id}_V$ (whereas $C^0_{LA}(\mathfrak{g}, V) \cong V$ and
     $C^0_{mRBO}(\mathfrak{g}, V) \cong V$, so $\phi^0(f) = f$, i.e., $\phi^0 = \mathrm{id}_V$),
     and line 330 writes the even-$r$ ($r \ge 2$) summand as
     $$-\sum_{1 \le i_1 < i_2 < \cdots < i_r \le n,\; r\text{ even}} (-\lambda)^{\frac{r}{2} + 1} (T_V \circ f)(T(a_1), \ldots, a_{i_1}, \ldots, a_{i_r}, \ldots, T(a_n)),$$
     which has an extra factor of $-\lambda$ (giving $-(-\lambda)^{r/2+1} = +(-\lambda)^{r/2}\lambda$
     instead of $+(-\lambda)^{r/2}$) and an extra outer composition with $T_V$.
     In degree $n = 2$, the paper's own calculation of $\phi^2(\mu_1)(a_1, a_2)$ in Section 5
     (`main.tex`, line 420) uses the corrected even-$r$ term $-\lambda \mu_1(a_1, a_2)$ without
     $T_V$.
   - **Counterexample**: Formalized in
     [`Papers.arxiv_2211_07944.literalDef41_fails_lemma42`](Papers/arxiv_2211_07944/Examples.lean) on the paper's
     two-dimensional non-Lie left Leibniz algebra `DemirLeibniz2` (Example 2.2) equipped with the
     modified Rota–Baxter operator `demirMRBOperator` of weight $\lambda = -1$ (Example 2.7),
     showing that for $f = \mathrm{id}_{\mathfrak{g}} \in C^1_{LA}(\mathfrak{g}, \mathfrak{g})$,
     the literal formula gives
     $\phi^2_{\mathrm{lit}}(\delta^1(\mathrm{id}))(e_2, e_2) \ne \partial^1(\phi^1(\mathrm{id}))(e_2, e_2)$,
     contradicting Lemma 4.2 (`main.tex`, line 335).
   - **Formalized statement**: Define $\phi^0 = \mathrm{id}_{C^0_{LA}(\mathfrak{g}, V)}$ and, for
     $n \ge 1$ and $1 \le r \le n$, give every $r$-subset $S \subseteq \{1, \ldots, n\}$ the
     coefficient $-(-\lambda)^{(r-1)/2} (T_V \circ f)(\dots)$ when $r$ is odd and
     $+(-\lambda)^{r/2} f(\dots)$ when $r$ is even (`mrbChainMap` in
     [`Papers/arxiv-2211.07944/CochainComplex.lean`](Papers/arxiv_2211_07944/CochainComplex.lean)). Under this
     definition, $\phi^{n+1} \circ \delta^n = \partial^n \circ \phi^n$ holds in all degrees
     $n \ge 0$ (`mrbChainMap_comp_coboundary`).

## Source & Attribution

- **Title**: *Cohomology of modified Rota-Baxter Leibniz algebra of weight $\lambda$*
- **Author(s)**: Bibhash Mondal, Ripan Saha
- **Copyright**: Copyright © 2022 Bibhash Mondal, Ripan Saha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.07944 (`arXiv:2211.07944v2`); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes the definitions, constructions, propositions, theorems, and concrete
examples of Sections 2–6 of `arXiv:2211.07944` (with scalars generalized from a characteristic-zero
field to an arbitrary commutative ring `K` wherever division by `2` or vector-space section
splitting is not used). All theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Section-to-Module Mapping

- **Sections 2–3 — Modified Rota–Baxter Operators and Induced
  Structures**: [`Papers/arxiv-2211.07944/Operators.lean`](Papers/arxiv_2211_07944/Operators.lean)
  - Rota–Baxter and modified Rota–Baxter operators of weight `λ` (`IsLeibnizRotaBaxterOp`,
    `IsModifiedRotaBaxterOp`, `isModifiedRotaBaxterOp_zero_iff`)
  - Affine and sign correspondences (`isModifiedRotaBaxterOp_neg_smul_id_sub_two_smul`,
    `isModifiedRotaBaxterOp_neg_iff`, Remark 2.9)
  - Morphisms, equivalences, representations, and adjoint representation (`MRBLeibnizHom`,
    `MRBLeibnizEquiv`, `IsMRBLeibnizBimodule`, `adjoint_isMRBLeibnizBimodule`, Definitions 2.10–2.11)
  - Induced modified Rota–Baxter Leibniz algebra `(𝔤, [·, ·]_T, T)` (Theorem 3.1:
    `InducedMRBLeibniz`, `InducedMRBLeibniz.instLeftLeibnizAlgebra`,
    `InducedMRBLeibniz.instIsModifiedRotaBaxterOp`)
  - Induced representation `(V, l_V', r_V', T_V)` (Theorem 3.2: `inducedLeibnizBimodule`,
    `inducedLeibnizBimodule_isMRBLeibnizBimodule`)
- **Section 4 — Cochain Complex and Cohomology**:
  - [`Papers/arxiv-2211.07944/CochainComplex.lean`](Papers/arxiv_2211_07944/CochainComplex.lean): chain map
    `φ^n : C^n_{LA}(𝔤, V) →ₗ[K] C^n_{mRBO}(𝔤, V)` (`mrbChainMap`, Definition 4.1) and
    commutativity with the Loday–Pirashvili coboundary `LeibnizBimodule.coboundary`
    `φ^{n+1} ∘ δ^n = ∂^n ∘ φ^n` (Lemma 4.2: `mrbChainMap_comp_coboundary`).
  - [`Papers/arxiv-2211.07944/Cohomology.lean`](Papers/arxiv_2211_07944/Cohomology.lean): total cochain spaces
    `C^n_{mRBLA}(𝔤, V)` (`MRBCochain`), coboundary `d^n` (`mrbDifferential`, Definition 4.3),
    `d^{n+1} ∘ d^n = 0` (`mrbDifferential_comp_mrbDifferential`, Theorem 4.4), cocycles
    `Z^n_{mRBLA}(𝔤, V)` (`MRBCocycle`), coboundaries `B^n_{mRBLA}(𝔤, V)` (`MRBCoboundary`), and
    cohomology groups `H^n_{mRBLA}(𝔤, V)` (`MRBCohomology`).
- **Section 5 — Formal Deformations and Rigidity**:
  - [`Papers/arxiv-2211.07944/Deformation.lean`](Papers/arxiv_2211_07944/Deformation.lean): one-parameter formal
    deformations `(μ_t, T_t)` (`MRBFormalDeformation`, Definition 5.1) and coefficient equations
    (5.1)–(5.2) (`mrBFormalDeformation_iff_coeff`), infinitesimal `2`-cocycles `(μ₁, T₁)`
    (`infinitesimal_mem_mrbCocycle`, Theorem 5.2, Definition 5.3), formal isomorphisms `ψ_t`
    (`MRBFormalIso`, Definition 5.4, Equations (5.3)–(5.6)), and cohomology invariance of
    infinitesimals (`infinitesimal_cohomology_eq_of_formalIso`, Theorem 5.5).
  - [`Papers/arxiv-2211.07944/Rigidity.lean`](Papers/arxiv_2211_07944/Rigidity.lean): trivial deformations
    (`mrBFormalDeformation_trivial`, Definition 5.6), rigidity (`IsMRBRigid`), and cohomological
    rigidity `H^2_{mRBLA}(𝔤, 𝔤) = 0 → IsMRBRigid` (`isMRBRigid_of_subsingleton_mrbCohomology`,
    Theorem 5.7).
- **Section 6 — Abelian Extensions**:
  - [`Papers/arxiv-2211.07944/AbelianExtension.lean`](Papers/arxiv_2211_07944/AbelianExtension.lean): abelian extensions
    `0 → (V, 0, T_V) → (𝔤̂, [·, ·]_∧, T̂) → (𝔤, [·, ·], T) → 0` (`AbelianMRBExtension`,
    Definition 6.1), extension isomorphisms (`AbelianMRBExtensionIso`, Definition 6.2), linear
    sections (`AbelianMRBSection`, Definition 6.3), induced representations
    (`AbelianMRBExtension.inducedBimodule`, Theorem 6.4; `inducedBimodule_eq_of_sections`,
    Proposition 6.5), characteristic `2`-cocycles in `H^2_{mRBLA}(𝔤, V)`
    (`sectionCohomologyClass_eq_of_sections`, Proposition 6.6), and isomorphism invariance
    (`AbelianMRBExtensionIso.exists_section_induced_eq_of_iso`, Theorem 6.7).
  - [`Papers/arxiv-2211.07944/CocycleExtension.lean`](Papers/arxiv_2211_07944/CocycleExtension.lean): canonical split
    cocycle abelian extension on `B.CocycleExt` (`cocycleAbelianExtension`, `cocycleZeroSection`,
    `cocycleAbelianExtension_sectionCohomologyClass`).
- **Examples and Counterexample**: [`Papers/arxiv-2211.07944/Examples.lean`](Papers/arxiv_2211_07944/Examples.lean)
  - Two-dimensional non-Lie left Leibniz algebra (`DemirLeibniz2`, Example 2.2) and modified
    Rota–Baxter operator `[[1, 4], [0, -3]]` of weight `-1` (`demirMRBOperator`, Example 2.7),
    joint non-vacuity checks, and counterexample to literal Definition 4.1 (`## Formalization Notes`).
