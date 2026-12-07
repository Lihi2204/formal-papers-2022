# Formalization of *Polarization identities* (`arXiv:2204.12014v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Paper**: Chase Bender and Debraj Chakrabarti, *Polarization identities* (`arXiv:2204.12014v2`, `polarization_revised.tex`, DOI `10.1016/j.laa.2023.02.006`).

### 1. Proposition 5.2, item (2) (`polarization_revised.tex`, `arXiv:2204.12014v2`): `Pin(2)` misidentified as `O(2)`

- **Compiled statement**: In Proposition 5.2, item (2), the paper lists the one-dimensional polarizing subgroup
  $$H = \{\cos\theta + i\sin\theta : 0 \le \theta \le 2\pi\} \cup \{j\cos\phi + k\sin\phi : 0 \le \phi \le 2\pi\} \subset Sp(1)$$
  and describes it in apposition as *"a Lie group isomorphic to $O(2)$"*.
- **Note**: $H$ is the group $\mathrm{Pin}(2)$ (a non-split central double cover of $O(2)$), not $O(2)$ itself. Every element of the non-identity coset $j\cos\phi + k\sin\phi$ satisfies $(j\cos\phi + k\sin\phi)^2 = -1$, so $H$ contains only two solutions to $g^2 = 1$ (namely $\pm 1$), whereas $O(2)$ contains infinitely many reflections satisfying $A^2 = I_2$ (for instance $I_2$, $\mathrm{diag}(1, -1)$, and $\mathrm{diag}(-1, 1)$). Thus $H$ and $O(2)$ are not isomorphic even as abstract groups.
- **Formal disproof** (proved under standard Lean axioms):
  - `Papers.arxiv_2204_12014.not_nonempty_mulEquiv_o2LikeSubgroup_orthogonalGroup` in `Papers/arxiv_2204_12014/ExamplesDivAlgebras.lean`.
- **Impact and adjusted formulation**: The classification of polarizing subgroups of $Sp(1)$ in Proposition 5.2 (and all downstream results, including Proposition 5.3) holds verbatim for the explicitly defined subgroup $H$ (`o2LikeSubgroup`). What is isomorphic to $O(2)$ is the quotient $H / \{\pm 1\}$ (equivalently, the image of $H$ under the double cover $\Phi : Sp(1) \to SO(3)$, as correctly noted in Remark 2 following Proposition 5.2 in `polarization_revised.tex`). The sharp quotient isomorphism is formalized in `Papers/arxiv_2204_12014/ExamplesDivAlgebras.lean` via:
  - `Papers.arxiv_2204_12014.o2LikeToOrthogonal` (continuous surjective homomorphism $H \to O(2)$ with kernel $\{\pm 1\} = Z(H)$),
  - `Papers.arxiv_2204_12014.o2LikeSubgroup_quotient_mulEquiv_orthogonalGroup` ($H / \ker \cong O(2)$).

## Source & Attribution

- **Title**: *Polarization identities*
- **Author(s)**: Chase Bender, Debraj Chakrabarti
- **Copyright**: Copyright © 2023 Chase Bender, Debraj Chakrabarti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.12014v2 (`arXiv:2204.12014v2`); DOI: https://doi.org/10.1016/j.laa.2023.02.006; *Linear Algebra and its Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all definitions, lemmas, propositions, theorems, and examples in Sections 1–5 of Chase Bender and Debraj Chakrabarti, *Polarization identities* (`polarization_revised.tex`, `arXiv:2204.12014v2`). All declarations in `Papers/arxiv_2204_12014/` live inside `namespace Papers.arxiv_2204_12014` and are exported through `Papers/arxiv_2204_12014.lean`.

One minor statement discrepancy was identified and resolved: in Proposition 5.2, item (2) (`polarization_revised.tex`), the one-dimensional polarizing subgroup $H \subset Sp(1)$ (`o2LikeSubgroup`) is described as *"a Lie group isomorphic to $O(2)$"*, whereas $H \cong \mathrm{Pin}(2)$ is the non-split central double cover of $O(2)$ and is not isomorphic to $O(2)$. Both the formal disproof (`not_nonempty_mulEquiv_o2LikeSubgroup_orthogonalGroup`) and the adjusted formulation ($H / \{\pm 1\} \cong O(2)$, `o2LikeSubgroup_quotient_mulEquiv_orthogonalGroup`) are proved, while Proposition 5.2's classification of polarizing subgroups and all downstream results hold verbatim. See [Formalization Notes](#formalization-notes) for details.

## Reusable Library Contributions (`PaperLib/`)

Three genuinely paper-independent prerequisites were contributed to `PaperLib/`:

- `PaperLib/Algebra/Star/MatrixInvolution/CongruenceNormalForm.lean` — congruence normal forms over $\mathbb{R}$, $\mathbb{C}$, and $\mathbb{H}$ for symmetric, skew-symmetric, Hermitian, and skew-Hermitian matrices (Sylvester inertia, symplectic normal forms, Takagi/complex orthogonal reduction, and quaternionic skew-Hermitian normal forms).
- `PaperLib/GroupTheory/CompactLie/CircleSubgroups.lean` — classification of closed subgroups of `Circle` ($S^1$) as either `⊤` or cyclic roots-of-unity subgroups `Circle.rootsOfUnitySubgroup N`, real span criteria, and root-of-unity power sums.
- `PaperLib/MeasureTheory/Group/CompactSemidirectHaar.lean` — Haar measures and modular characters on topological semidirect products $N \rtimes_\varphi G$ and Fubini disintegration for internal compact semidirect products.

## Module Map (`Papers/arxiv_2204_12014/`)

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2204_12014.lean` | Public umbrella importing all 17 submodules |
| `Defs.lean` | Finite-dimensional real $*$-algebra topology, unitary groups, vector-valued Haar integral, `GeneratesStarAlgebra`, `IsPolarizable`, `IsPolarizing`, moments `unitMoment`/`unitaryMoment`/`algebraSecondMoment`, `polarizationConst`, `IsHermitianForm`, `IsQuadrance`, `ClassicalParallelogram`, `RealDivAlgTag` |
| `ScharlauInvolutions.lean` | Lemma 2.3: involutions on $M_n(\mathbb{D})$ via multiplicative congruence and first/second kind over $\mathbb{C}$ |
| `MatrixInvolutions.lean` | Propositions 2.1–2.2: complete table of non-isomorphic involutions on $M_n(\mathbb{D})$ and compactness characterization of their unitary groups |
| `Semisimplicity.lean` | Propositions 2.4 & 2.6: invariant inner product, faithful $*$-representation into $M_d(\mathbb{R})$, polarizability of direct products, and diagonal-permutation polarizing subgroups of $M_n(\mathfrak{A})$ |
| `Moments.lean` | Propositions 3.1–3.3, Remark following Proposition 3.3 (Eq. (3.3)), and first part of Proposition 3.6 (Eq. (3.7)): centrality/vanishing of moments, second-moment invariance, and $\mu_2(\mathbb{D})$ for $\mathbb{R}, \mathbb{C}, \mathbb{H}$ |
| `MatrixMoments.lean` | Propositions 2.7, 3.4, 3.5, and second part of Proposition 3.6 (Eqs. (3.6), (3.8)): prepolarization identity, polarizability of direct sums of matrix algebras, and $\mu_2(M_n(\mathfrak{A}))$ |
| `MainTheorems.lean` | Proposition 2.5, Theorem 1.1, and Theorem 1.2: Artin–Wedderburn/Frobenius $*$-structure of polarizable algebras, generalized polarization identity, and closed formula for $\kappa(\mathfrak{A}, *)$ |
| `Quadrance.lean` | Propositions 4.1–4.2 and Theorem 1.3: generalized parallelogram identity, polarization of quadrances, and generalized Jordan–von Neumann–Jamison theorem |
| `QuaternionInfinite.lean` | Proposition 5.1 (`isPolarizing_quaternion_units_iff`), explicit generators of the binary polyhedral/dihedral groups and `o2LikeSubgroup`, and infinite classification (Proposition 5.2, items 1–2) |
| `PolyhedralOrbitCounting.lean` | Double cover $Sp(1) \to SO(3)$ action on $S^2$, group orders ($24, 48, 120, 4n$), and Burnside pole-orbit signature classification (`classify_pole_signature`) |
| `PolyhedralDihedralTetrahedral.lean` | Conjugacy classification for binary dihedral ($2D_{2n}$) and binary tetrahedral ($2A_4$) cases |
| `PolyhedralOctahedral.lean` | Conjugacy classification for the binary octahedral ($2S_4$) case |
| `PolyhedralIcosahedral.lean` | Conjugacy classification for the binary icosahedral ($2A_5$) case |
| `ExamplesDivAlgebras.lean` | Section 5.1: classification and polarization formulas over $\mathbb{R}$ and $\mathbb{C}$, full Proposition 5.2, `Pin(2)` vs. `O(2)` disproof & repair, and Proposition 5.3 |
| `ExamplesGroupAlgebra.lean` | Section 5.2 / Proposition 5.4: real group algebra $\mathbb{R}[G]$ polarizability and Frobenius–Schur character formula for $\kappa(\mathbb{R}[G], *)$ |
| `ExamplesClifford.lean` | Section 5.3 / Proposition 5.5: real Clifford algebra $\mathsf{C}_{p,q}$ polarizability and trigonometric formula for $\kappa(\mathsf{C}_{p,q})$ |
| `ExamplesMatrixGroups.lean` | Section 5.4 / Propositions 5.6–5.7: Burnside irreducibility characterization of polarizing subgroups of $O(n)$ and $U(n)$, and polarizability of $SO(n)$ and $SU(n)$ iff $n \ge 3$ |

## Main Paper Statements Index

| Paper Reference (`polarization_revised.tex`) | Lean Declaration (`Papers.arxiv_2204_12014.*`) |
| --- | --- |
| Def. 1.1 | `IsPolarizable` (`Defs.lean`) |
| Def. 1.2 | `IsPolarizing` (`Defs.lean`) |
| Thm. 1.1 (Eq. (1.8)) | `thm_main`, `polarization_identity_const` (`MainTheorems.lean`) |
| Thm. 1.2 (Eqs. (1.11)–(1.12)) | `thm_kappa` (`MainTheorems.lean`) |
| Def. 1.3 | `IsQuadrance` (`Defs.lean`) |
| Thm. 1.3 (Eq. (1.15)) | `thm_jvn`, `thm_jvn_iff`, `thm_jvn_unique` (`Quadrance.lean`) |
| Prop. 2.1 | `starAlgEquiv_conjTranspose_of_isPolarizable` (`MatrixInvolutions.lean`) |
| Prop. 2.2 | `existsUnique_starAlgEquiv_involutionRow`, `exists_involutionRow_starAlgEquiv_unitary` (`MatrixInvolutions.lean`) |
| Lem. 2.3 | `exists_unit_conj_involution`, `starAlgEquiv_iff_multCong` (`ScharlauInvolutions.lean`) |
| Prop. 2.4 | `exists_invariant_inner_product`, `exists_starAlgHom_injective_matrix`, `isPolarizable_of_generatesStarAlgebra` (`Semisimplicity.lean`) |
| Prop. 2.5 | `exists_starAlgEquiv_pi_matrix_realDivAlgTag` (`MainTheorems.lean`) |
| Prop. 2.6 | `isPolarizing_diagPermSubgroup` (`Semisimplicity.lean`) |
| Prop. 2.7 | `isPolarizable_pi_matrix_realDivAlgTag` (`MatrixMoments.lean`) |
| Prop. 3.1 | `unitMoment_commute_of_mem_adjoin`, `unitaryMoment_commute_of_generatesStarAlgebra` (`Moments.lean`) |
| Prop. 3.2 | `unitMoment_one_eq_zero`, `unitaryMoment_one_eq_zero` (`Moments.lean`) |
| Prop. 3.3 & Rem. (Eq. (3.3)) | `haarIntegral_mul_self_mul_eq_star_mul_unitaryMoment`, `unitaryMoment_two_eq_algebraSecondMoment_of_compactSpace` (`Moments.lean`), `unitaryMoment_two_eq_algebraSecondMoment` (`MatrixMoments.lean`) |
| Prop. 3.4 | `prepolarization_identity` (`MatrixMoments.lean`) |
| Prop. 3.5 | `algebraSecondMoment_matrix` (`MatrixMoments.lean`) |
| Prop. 3.6 (Eqs. (3.7)–(3.8)) | `algebraSecondMoment_realDivAlgTag` (`Moments.lean`), `algebraSecondMoment_matrix_realDivAlgTag` (`MatrixMoments.lean`) |
| Prop. 4.1 | `isQuadrance_of_isHermitianForm`, `generalized_parallelogram_of_isHermitianForm`, `classicalParallelogram_of_isHermitianForm` (`Quadrance.lean`) |
| Prop. 4.2 | `polarizeQuadrance_diag`, `star_polarizeQuadrance`, `polarizeQuadrance_smul_unitary_left`, `isHermitianForm_polarizeQuadrance` (`Quadrance.lean`) |
| §5.1.1–5.1.2 (real & complex polarization) | `isPolarizing_real_iff`, `polarization_real`, `isPolarizing_complex_iff`, `polarization_complex_rootsOfUnity`, `polarization_complex_four`, `polarization_complex_integral` (`ExamplesDivAlgebras.lean`) |
| Prop. 5.1 (§5.1.3) | `isPolarizing_quaternion_units_iff`, `isPolarizing_quaternion_unitary_iff` (`QuaternionInfinite.lean`) |
| Prop. 5.2 | `isPolarizing_quaternion_classification` (`ExamplesDivAlgebras.lean`); `Pin(2)` vs. `O(2)` disproof/repair in [Formalization Notes](#formalization-notes) |
| Prop. 5.3 | `exists_finite_isPolarizing` (`ExamplesDivAlgebras.lean`) |
| Prop. 5.4 (§5.2) | `isPolarizable_realGroupAlg`, `isPolarizing_signedGroupSubgroup`, `polarizationConst_realGroupAlg` (`ExamplesGroupAlgebra.lean`) |
| Prop. 5.5 (§5.3) | `isPolarizable_realCliffordAlg`, `isPolarizing_cliffordUnitSubgroup`, `polarizationConst_realCliffordAlg` (`ExamplesClifford.lean`) |
| Prop. 5.6 (§5.4) | `isPolarizing_realMatrix_iff`, `isPolarizing_complexMatrix_iff` (`ExamplesMatrixGroups.lean`) |
| Prop. 5.7 (§5.4) | `isPolarizing_soSubgroup_iff`, `isPolarizing_suSubgroup_iff` (`ExamplesMatrixGroups.lean`) |
