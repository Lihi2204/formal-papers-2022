# Formalization of `arXiv:2208.00143`: *Cross-Connections in Clifford Semigroups*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- In the proof of Theorem 2.5 (`main.tex`, line 164), the source text cites Proposition 2.4 and prints "surjective" a second time where injectivity of $\bar{\rho}$ is meant; `principalConeHom_injective` and `principalConeHom_bijective` establish the full bijection cleanly without altering any mathematical statement.

## Source & Attribution

- **Title**: *Cross-connections in Clifford semigroups*
- **Author(s)**: P. A. Azeef Muhammed, C. S. Preenu
- **Copyright**: Copyright © 2022 P. A. Azeef Muhammed, C. S. Preenu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.00143v1 (`arXiv:2208.00143v1`, submitted `2022-07-30`); arXiv math.GR, math.CT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`, matching `project.license` in `formalization.yaml`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical content of P. A. Azeef Muhammed and C. S. Preenu, *Cross-connections in Clifford semigroups* (`arXiv:2208.00143v1`, `main.tex`, submitted `2022-07-30`), in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero open-conjecture hypotheses:

- **Section 1 — Characterization of Clifford semigroups & collapse of Green's relations** (`Characterization.lean`):
  - Collapse of Green's relations $\mathcal{L} = \mathcal{R} = \mathcal{H} = \mathcal{D}$ in any Clifford semigroup (`clifford_greenR_iff_greenL`, `clifford_greenD_iff_greenH`, `clifford_greenL_iff_greenH`, `clifford_greenR_iff_greenH`, `clifford_greenL_iff_greenD`, `clifford_greenR_iff_greenD`), equality of related idempotents (`clifford_eq_of_greenL_of_isIdempotentElem`, `clifford_eq_of_greenR_of_isIdempotentElem`, `clifford_eq_of_greenD_of_isIdempotentElem`), and existence and uniqueness of the idempotent `InverseSemigroup.idem a` in each $\mathcal{H}$-class (`clifford_existsUnique_idempotent_greenH`, `clifford_idem_greenH_and_mul`).
  - Theorem 1.1 (`clifford_characterization_tfae`): five-way equivalence for an arbitrary semigroup $S$ between admitting a compatible Clifford inverse semigroup structure, being a full semilattice decomposition of subgroup sets, being isomorphic to a strong semilattice of groups, being von Neumann regular with central idempotents, and having a unique idempotent in every $\mathcal{D}$-class.
  - Equivalence with Clifford's original definition (`clifford_iff_isUnionOfGroups_and_comm_idempotents`) and with semilattice partitions into nonempty subgroup subsemigroups (`clifford_iff_exists_isSemilatticePartition`).

- **Section 2 — Normal categories $\mathbb{L}(S)$, normal cones, normal duals, and cross-connections** (`CliffordCones.lean` and `CrossConnections.lean`):
  - Proposition 2.1 (`leftIdealCat_iso_iff_eq`, `leftIdealCat_mkObj_iso_iff_eq`, `leftIdealCat_mkObj_eq_iff`): two objects in $\mathbb{L}(S)$ are isomorphic if and only if they are identical ($Se \cong Sf \iff Se = Sf$).
  - Proposition 2.2 (`leftIdealCat_rMor_eq_iff`, `leftIdealCat_rMor_sigma_eq_iff`): morphism equality in $\mathbb{L}(S)$ satisfies $\rho(e, u, f) = \rho(g, v, h) \iff e = g \land u = v \land f = h$.
  - Definition 2.1 and principal cone identities (`principalCone_app_idem_self`, `principalCone_vertex_mkObj_idem`, `principalCone_app_mkObj`), Proposition 2.3 (`exists_principalCone_eq`: every normal cone in $\mathbb{L}(S)$ is a principal cone $\rho^u$), Proposition 2.4 (`principalCone_eq_iff`, `principalConeHom_injective`, `principalConeHom_bijective`: $\rho^a = \rho^b \iff a = b$), and Theorem 2.5 (`cliffordPrincipalConeMulEquiv`, `coneLeftIdealCatMulEquiv`: $S \simeq^* \widehat{\mathbb{L}(S)}$ even when $S$ is not a monoid).
  - Theorem 2.6 (`normalDualLeftIdealCatNormalCatIsoRight`, `normalDualLeftIdealCatNormalCatIsoRight_inverse`, `normalDualLeftIdealCatNormalCatIsoRight_functor`): the normal dual $N^*\mathbb{L}(S)$ is isomorphic as a normal category to $\mathbb{R}(S)$, with inverse cross-connection functor $\Gamma : \mathbb{R}(S) \to N^*\mathbb{L}(S)$.
  - Theorem 2.7 (`isCliffordSemigroup_mulOpposite`, `principalRightCone_eq_iff`, `exists_principalRightCone_eq`, `cliffordPrincipalRightConeAntiEquiv`, `coneRightIdealCatAntiEquiv`, `cliffordPrincipalRightConeEquiv`, `cliffordPrincipalRightConeEquiv_mul`, `normalDualRightIdealCatNormalCatIsoLeft`, `normalDualRightIdealCatNormalCatIsoLeft_inverse`): the semigroup $\widehat{\mathbb{R}(S)}$ of normal cones in $\mathbb{R}(S)$ is anti-isomorphic to $S$, and $N^*\mathbb{R}(S)$ is isomorphic as a normal category to $\mathbb{L}(S)$ with inverse $\Delta$.
  - Cross-connection degeneration remark (`clifford_gammaNormalCatIso`, `clifford_deltaNormalCatIso`, `clifford_gammaFunctor_isEquivalence`, `clifford_deltaFunctor_isEquivalence`): both cross-connection functors $\Gamma : \mathbb{R}(S) \to N^*\mathbb{L}(S)$ and $\Delta : \mathbb{L}(S) \to N^*\mathbb{R}(S)$ are normal-category isomorphisms (and categorical equivalences).

- **Section 3 — Specialization to semilattices & concrete separation witnesses** (`CrossConnections.lean`):
  - Theorems 3.1, 3.2, and cross-connection degeneration formalized across three standard semilattice formulations: order-theoretic meet-semilattices `Semigroup.InfSemigroup Y` (`semilattice_isCliffordSemigroup`, `semilattice_principalConeMulEquiv`, `semilattice_coneLeftIdealCatMulEquiv`, `semilattice_normalDualLeftIdealCatNormalCatIsoRight`, `semilattice_normalDualRightIdealCatNormalCatIsoLeft`, `semilattice_gammaNormalCatIso`, `semilattice_deltaNormalCatIso`, `semilattice_gammaFunctor_isEquivalence`, `semilattice_deltaFunctor_isEquivalence`), all-idempotent inverse semigroups (`isCliffordSemigroup_of_forall_isIdempotentElem`, `allIdempotent_principalConeMulEquiv`, `allIdempotent_normalDualLeftIdealCatNormalCatIsoRight`, `allIdempotent_normalDualRightIdealCatNormalCatIsoLeft`, `allIdempotent_gammaNormalCatIso`, `allIdempotent_deltaNormalCatIso`), and idempotent commutative semigroups (`commIdem_exists_clifford`).
  - Concrete `[Nontrivial]` non-monoid non-commutative Clifford witness over $\mathbb{N}$ with $S_3$ fibers (`nonMonoid_nonComm_clifford_witness`), non-monoid semilattice witness `Semigroup.InfSemigroup ℕ` (`semilattice_nonMonoid_witness`), and non-Clifford Brandt sharpness witness $\mathcal{B}^0(\mathbb{Z}, \mathrm{Fin}\, 2)$ with distinct isomorphic objects in $\mathbb{L}(S)$ (`brandt_nonClifford_witness`).

## Module Mapping

| Source Section (`main.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| Section 1 (Theorem 1.1, Clifford's original definition, Green's collapse) | Green's relations collapse $\mathcal{L}=\mathcal{R}=\mathcal{H}=\mathcal{D}$, unique idempotents in $\mathcal{H}$-classes, 5-way TFAE characterization, union of groups & semilattice partition equivalences | [`Characterization.lean`](Papers/arxiv_2208_00143/Characterization.lean) |
| Section 2 (Propositions 2.1–2.4, Definition 2.1, Theorem 2.5) | Rigidity of objects and morphisms in $\mathbb{L}(S)$, every normal cone in $\mathbb{L}(S)$ is principal, faithfulness of $\bar{\rho}$, semigroup isomorphism $S \simeq^* \widehat{\mathbb{L}(S)}$ | [`CliffordCones.lean`](Papers/arxiv_2208_00143/CliffordCones.lean) |
| Section 2 (Theorems 2.6–2.7, degeneration remark) & Section 3 (Theorems 3.1–3.2) | Normal dual isomorphisms $N^*\mathbb{L}(S) \cong \mathbb{R}(S)$ and $N^*\mathbb{R}(S) \cong \mathbb{L}(S)$, anti-isomorphism $S \leftrightarrow \widehat{\mathbb{R}(S)}$, isomorphisms $\Gamma$ and $\Delta$, semilattice specializations, and concrete non-monoid / Brandt witnesses | [`CrossConnections.lean`](Papers/arxiv_2208_00143/CrossConnections.lean) |
| Umbrella re-export | Publicly re-exports all three section modules under `Papers.arxiv_2208_00143` | [`Papers/arxiv_2208_00143.lean`](Papers/arxiv_2208_00143/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2208_00143
lake exe axioms --module Papers.arxiv_2208_00143
```
