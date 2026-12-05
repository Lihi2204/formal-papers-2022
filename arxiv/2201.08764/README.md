# Group Lattices over Division Rings

Lean 4 formalization of P. G. Romeo and Alanka Thomas, *Group lattices over division rings: A tribute to the renowned Indian Mathematician K.S.S. Nambooripad* (`arXiv:2201.08764v1`).

## Formalization Notes

The notes below record two minor statement discrepancies identified while formalizing P. G. Romeo and Alanka Thomas, *Group lattices over division rings: A tribute to the renowned Indian Mathematician K.S.S. Nambooripad* (`arXiv:2201.08764v1`, compiled `main.tex`).

### 1. Identity Normalization in Proposition 1

- **Source location**: Section 3, Proposition 1 (`main.tex` lines 173–192), referencing Definition 3 (semilinear projective representation, `main.tex` lines 89–98) and factor-system condition `(E3)` (`[1, 1] = 1`, `main.tex` line 157).
- **Note**: Definition 3 defines a semilinear projective representation of $G$ on a $K$-module $V$ as a map $\rho : G \to \mathrm{SGL}(V)$ satisfying $\rho(g)\rho(h) = \alpha(g, h)\rho(gh)$ for scalars $\alpha(g, h) \in K^\times$, without requiring $\rho(1) = \mathrm{id}_V$ (and Definition 4 on lines 96–98 permits scaling $\tilde{\rho}(g) = \eta(g)\rho(g)$ by arbitrary $\eta : G \to K^\times$ without $\eta(1) = 1$). Proposition 1 states that for any representation $\rho$ of $G$ over $K$, the pair $(\chi, [-,-])$ satisfies `(E1)`–`(E3)`, writing on line 191 that `[1, 1] = 1` is immediate. However, when $\rho(1) = c \cdot \mathrm{id}_V$ with $c \in K^\times \setminus \{1\}$, the unique projective factor at $(1, 1)$ is $[1, 1] = c \neq 1$.
- **Lean counterexample**: In `Papers/arxiv_2201_08764/SchreierExtensions.lean`, `scaleTwoC3Rep` defines $\rho : C_3 \to \mathrm{SGL}(\mathbb{R}^3)$ on the rank-$3$ vector space $\mathbb{R}^3$ (`rank_fin_three_real : Module.rank ℝ (Fin 3 → ℝ) = 3`) by $\rho(g) = 2 \cdot \mathrm{id}_{\mathbb{R}^3}$ for all $g \in C_3$. It satisfies Definition 3 (`scaleTwoC3Rep_isProjectiveLinear`), yet `not_factor_one_one_eq_one_scaleTwoC3Rep` proves `scaleTwoC3Rep.factor 1 1 ≠ 1`.
- **Formalized statement**: On any nontrivial $K$-module $V$, `(E1)` (`SemilinearProjectiveRep.ringAut_comp_apply`) and `(E2)` (`SemilinearProjectiveRep.factor_assoc`) hold unconditionally for every representation $\rho$, while `[1, 1] = 1` holds if and only if $\rho(1) = \mathrm{id}_V$ (`SemilinearProjectiveRep.factor_one_one_eq_one_iff`). Consequently, `SemilinearProjectiveRep.toRingFactorSet` constructs the factor system $(\chi, [-,-])$ under `(hnorm : ρ.IsNormalized)`, and `SemilinearProjectiveRep.normalizedRingFactorSet` extracts a canonical factor system from any unnormalized $\rho$ via its scalar-equivalent normalization `ρ.normalize` (which induces the identical $G$-lattice action on `Submodule K V`).

### 2. Transposed Shifted-Hyperplane Equations in Example 4

- **Source location**: Section 3, Example 4 (`main.tex` lines 245–248).
- **Note**: On lines 245–246, for the cyclic group $C_3 = \{1, a, a^2\}$ acting on $L(\mathbb{R}^3)$ by shifting vector components to the right — explicitly $\rho(a)(x, y, z) = (z, x, y)$ and $\rho(a^2)(x, y, z) = (y, z, x)$ on line 248 (where line 248 also contains a minor typographical slip $\rho(1)(x, y, z) = (x, y, x)$ for $(x, y, z)$) — and the subspace $W = \{(x, y, z) \in \mathbb{R}^3 \mid x + y = z\}$, the text writes $aW = \{(x, y, z) \in \mathbb{R}^3 \mid x + z = y\}$ and $a^2 W = \{(x, y, z) \in \mathbb{R}^3 \mid y + z = x\}$. Because $(u, v, w) = (z, x, y) \in aW$ satisfies $x + y = z \iff v + w = u$, the defining equations of $aW$ and $a^2 W$ are transposed: $(1, 2, 3) \in W$ shifts under $a$ to $(3, 1, 2) \in aW$, which satisfies $1 + 2 = 3$ ($y + z = x$) rather than $3 + 2 = 1$ ($x + z = y$).
- **Lean counterexample**: In `Papers/arxiv_2201_08764/Correspondence.lean`, `c3ShiftGLattice_smul_genC3_ne_shiftTwo` proves `c3ShiftGLattice.smul genC3 exam4Hyperplane ≠ exam4HyperplaneShiftTwo` (where `exam4HyperplaneShiftTwo` is $\{(x, y, z) \in \mathbb{R}^3 \mid x + z = y\}$), and `c3ShiftGLattice_smul_genC3_sq_ne_shiftOne` proves `c3ShiftGLattice.smul (genC3 ^ 2) exam4Hyperplane ≠ exam4HyperplaneShiftOne`.
- **Formalized statement**: `c3ShiftGLattice_smul_genC3_hyperplane` proves $aW = \{(x, y, z) \in \mathbb{R}^3 \mid y + z = x\}$ (`exam4HyperplaneShiftOne`), and `c3ShiftGLattice_smul_genC3_sq_hyperplane` proves $a^2 W = \{(x, y, z) \in \mathbb{R}^3 \mid x + z = y\}$ (`exam4HyperplaneShiftTwo`), while `c3ShiftRep_one_vec3` records $\rho(1)(x, y, z) = (x, y, z)$.

## Source & Attribution

- **Title**: *Group lattices over division rings: A tribute to the renowned Indian Mathematician K.S.S. Nambooripad*
- **Author(s)**: P. G. Romeo, Alanka Thomas
- **Copyright**: Copyright © 2022 P. G. Romeo, Alanka Thomas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.08764 (`arXiv:2201.08764v1`, submitted 2022-01-21); arXiv math.GR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2201_08764.lean` and `Papers/arxiv_2201_08764/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every definition, example, remark, proposition, and theorem in Sections 1–3 of `arXiv:2201.08764v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using no external megatheorems and no open-conjecture hypotheses:

- **Arbitrary division rings and infinite rank**: All module and representation results in Sections 1–3 are formalized over an arbitrary (not necessarily commutative) `DivisionRing K` and arbitrary left `K`-modules `V` satisfying the paper's rank bound `3 ≤ Module.rank K V` (without imposing commutativity or finite-dimensionality).
- **Unconditional coordinatizability**: While Section 2 remarks that lattice morphisms on `Submodule K V` (`3 ≤ Module.rank K V`) are assumed coordinatizable, `DivisionRingLattices.lean` proves the coordinate-free Artin–Faure Fundamental Theorem of Projective Geometry directly on `Submodule K V` over any division ring `K`, establishing coordinatizability of every lattice automorphism `Submodule K V ≃o Submodule K V` unconditionally.
- **Intended-domain verification**: All main correspondence and classification theorems are instantiated on concrete rank-3 spaces over `ℝ` (`Example 4` and `Remark 1`), over `ℂ` with complex conjugation (`conjC2GLattice`), and over Hamilton's noncommutative quaternion division ring `ℍ` (`quatC3ShiftGLattice`).

See `## Formalization Notes` for two minor statement discrepancies noted during formalization (the identity normalization condition in Proposition 1 and transposed shifted-hyperplane equations in Example 4).

## Section-to-Module Mapping

| Paper Section | Module | Key Formalized Results |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2201_08764.lean` | Public re-export of all paper modules |
| §1 Group lattices (lines 54–110) | `Papers/arxiv_2201_08764/GroupLattices.lean` | Definition 1 (`IsGroupLattice`, `GroupLatticeAction`, `GroupSublattice`, `GroupLatticeEquiv`), Examples 1–3 (`conjSubgroupLatticeAction`, `normalSubgroupSublattice`, `powerSetGroupLatticeAction`, `submoduleLatticeAction`), $\mathrm{SGL}(V)$ and $\mathrm{GL}(V)$ (`SemilinearTrans`, `SemilinearAut`, `linearAutSubgroup`), Definitions 3–4 (`SemilinearProjectiveRep`, `SemilinearProjectiveRep.Equiv`), Theorem 1 (`groupLatticeActionEquivAutHom`) |
| §2 $G$-lattices over a division ring (lines 111–145) | `Papers/arxiv_2201_08764/DivisionRingLattices.lean` | Arguesian geomodular lattices & coordinatizability (`IsArguesianGeomodularLattice`, `IsCoordinatizable`, `exists_semilinearAut_of_submoduleOrderIso`), scalar rigidity (`mapSubmodule_eq_iff`), Theorem 2 (`exists_semilinearProjectiveRep_of_rank_ge_three`, `exists_semilinearProjectiveRep_of_orderIso`), Theorem 3 & bijection (`submoduleLatticeAction_eq_iff_equiv`, `repQuotientEquivGroupLatticeAction`) |
| §3A Schreier extensions & factor systems (lines 146–220) | `Papers/arxiv_2201_08764/SchreierExtensions.lean` | General factor systems `(E1)`–`(E6)` & Schreier extensions (`SchreierFactorSet`, `SchreierExt`, `ofTransversal`, `equiv_iff_nonempty_extEquiv`), central/projective/split/direct extensions (`IsCentralExt`, `IsProjectiveExt`, `IsSplitExt`, `IsDirectExt`), division-ring factor systems (`RingFactorSet`, `RingSchreierExt`), Proposition 1 (`toRingFactorSet`, `not_factor_one_one_eq_one_scaleTwoC3Rep`), Proposition 2 (`ringFactorSet_equiv_iff_exists_associated_equiv`) |
| §3B Twisted group rings & Proposition 3 (lines 221–230, 280–298) | `Papers/arxiv_2201_08764/TwistedGroupRings.lean` | Twisted group ring $K(G; H)$ (`TwistedGroupRing`, `basis`, `toTwistedGroupRingEquiv`, `leftRegRep`, `diagLeftRegRep`), central $K$-algebra criterion (`isCentralKAlgebra_iff`, `twistedGroupRingAlgebra`), Proposition 3 (`twistedGroupRingModule`, `repOfModule`, `compHom_toTwistedGroupRingEquiv`) |
| §3B Correspondence, Examples & Algebra Criterion (lines 231–280, 298) | `Papers/arxiv_2201_08764/Correspondence.lean` | Theorem 4 (`DeterminesExt`, `existsUnique_determinedExtClass`, `determinesExt_leftRegRep`, `exists_gLattice_determining_ext`), Example 4 (`c3ShiftGLattice`, `exam4GroupLatticeEquiv`), Remark 1 (`s3PermGLattice`, `nonempty_twistedGroupRing_s3_linearEquiv_fin6`, `isEmpty_r3_linearEquiv_twistedGroupRing_s3`), Theorem 5 (`extension_taxonomy_of_determinesExt`), Theorem 6 (`twistedGroupRing_isCentralKAlgebra_iff_of_determinesExt`), module–lattice summary (`determinesExt_repOfModule`, `exists_ext_and_twistedModule_of_gLattice`), $\mathbb{H}^3$ and $\mathbb{C}^3$ witnesses |
