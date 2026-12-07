# The finest locally convex topology of an extended locally convex space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: `reference_file.tex` (*The finest locally convex topology of an extended locally convex space*, Akshay Kumar and Varun Jindal, `arXiv:2208.00389v1`, submitted `2022-07-31`, CC BY 4.0).

All compiled definitions, examples, lemmas, propositions, theorems, and corollaries hold as stated and are proved cleanly in Lean 4 under standard Lean axioms. No mathematical discrepancies or counterexamples were required.

### Minor Typographical & Indexing Notes

1. **Corollary 4.2 subscript typo (`reference_file.tex`, line 459 vs. line 462)**:
   The statement introduces the subspace as $Y \subseteq X$ and concludes $\hat{f}|_M = f$, while the proof immediately writes $\hat{f}|_Y = f$. The Lean theorem `ExtendedLocallyConvex.exists_continuous_linearMap_extension` (`Constructions.lean`) uses `Y` consistently.

2. **Section 5 boundedness facts numbering (`reference_file.tex`, lines 568–575)**:
   The compiled list of properties of bounded subsets in an elcs labels its items `(a)`, `(b)`, `(c)`, `(e)`, `(f)`, `(g)`, omitting label `(d)`. All six listed properties are formalized in `Boundedness.lean`.

3. **Zero-based sequence indexing in Examples 5.5 and 5.12 (`reference_file.tex`, lines 581–586, 646–652)**:
   Both examples index sequences starting at $1$ (`1 \le i \le n` and $e_n$ for $n \in \mathbb{N}$), whereas the Lean formalizations index sequences over zero-based `ℕ` (`x n = 0` in `example55Seminorm` and `i ≤ n` in `example512Norm`), preserving the same topologies, finite subspaces, and separating properties.

### Documented Generalizations

1. **Proposition 3.13 & Theorem 3.14 (`Separation.lean`)**:
   Hausdorffness (`T2Space`) is omitted from `exists_separating_functional_iff` and `isClosed_flc_iff_core_and_isClosed` as neither proof requires separation of points. In Proposition 3.13 (`exists_separating_functional_iff`), separation of a point $b$ from a convex set $A$ is stated with an explicit intermediate scalar $\alpha$ ($f(b) < \alpha \le f(x)$ for all $x \in A$), which is equivalent to $f(b) < \inf_{x \in A} f(x)$ whenever $A$ is nonempty while avoiding the real infimum convention on the empty set.

2. **Theorem 4.3 (`Constructions.lean`)**:
   `flcTopology_quotient_eq` and `continuous_linearMap_quotient_iff_flc` hold for an arbitrary submodule `Y : Submodule 𝕜 X` without assuming `Y` is closed.

3. **Remark 5.3 (`Boundedness.lean`)**:
   `isElcsBounded_iff_isVonNBounded` assumes only `[ContinuousSMul 𝕜 X]` and `[LocallyConvexSpace ℝ X]`, without requiring `IsTopologicalAddGroup X`.

4. **Proposition 5.9 (`Metrizability.lean`)**:
   `exists_not_continuous_linearMap_of_infiniteDimensional` holds for any infinite-dimensional space with `[ContinuousSMul 𝕜 X]` and `[FirstCountableTopology X]`, without requiring `T2Space X` or `LocallyConvexSpace`.

5. **Theorem 5.16 (`MackeyBarrelled.lean`)**:
   `flcTopology_eq_seminorm_of_dual_eq` holds for any `Seminorm 𝕜 X` having the same continuous linear functionals as `(X, τ)`, without requiring `q` to be positive definite (a norm) or `(X, τ)` to be Hausdorff.

## Source & Attribution

- **Title**: *The finest locally convex topology of an extended locally convex space*
- **Author(s)**: Akshay Kumar, Varun Jindal
- **Copyright**: Copyright © 2022 Akshay Kumar, Varun Jindal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.00389 (`arXiv:2208.00389v1`, submitted `2022-07-31`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, examples, lemmas, propositions, theorems, and corollaries in the compiled text of `reference_file.tex` (`arXiv:2208.00389v1`, Sections 2 through 5, Definition 2.1 through Corollary 5.19). All results are proved completely with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or imported external pillar axioms.

All declarations live inside `namespace Papers.arxiv_2208_00389` and reuse canonical upstream carriers and theory:
- `Mathlib`: `Seminorm`, `WithSeminorms`, `LocallyConvexSpace`, `BarrelledSpace`, `Bornology.IsVonNBounded`, `StrongDual`, `WeakDual`, `geometric_hahn_banach_point_closed`, `ZeroAtInftyContinuousMap` (`C₀(ℕ, ℝ)`), `ContinuousMap` (`C(X, ℝ)`), `Submodule.Quotient`, and `Module.Basis`.
- `PaperLib`: `PaperLib.Topology.Bornology.Base` (`Bornology.IsBase`), `PaperLib.Analysis.LocallyConvex.MackeyTopology` (`LinearMap.IsMackeyDisk`, `LinearMap.mackeyTopology`, `MackeySpace`, `LinearMap.forall_continuous_iff_mackeyTopology_le_and_le_weakBilin`), and `PaperLib.Analysis.LocallyConvex.Bornological` (`IsBarrel`, `barrelledSpace_iff_forall_isBarrel_mem_nhds`, `Bornology.isVonNBounded_iff_forall_strongDual_isBounded`, `FirstCountableTopology.instBornologicalSpace`, `BornologicalSpace.continuous_of_isVonNBounded_image_locallyConvex`).

## Module Map

| Module | Source Coverage | Key Declarations (`Papers.arxiv_2208_00389.*`) |
|:--- |:--- |:--- |
| `Basic.lean` | Sec. 2 (Def. 2.1, Def. 2.4, extended norms & Banach spaces, Minkowski functionals) | `ExtendedSeminorm`, `ExtendedNorm`, `ExtendedNorm.baireSpace`, `extendedGauge`, `minkowskiExtendedSeminorm` |
| `Structure.lean` | Sec. 2 (Defs. 2.2–2.3, $X_{\mathrm{fin}}$, Salas–Tapia-García), Sec. 3 (Prop. 3.1) | `IsExtendedSeminormedSpace`, `IsFundamentalExtendedLocallyConvex`, `IsExtendedLocallyConvex`, `ExtendedLocallyConvex.finiteSubspace`, `isExtendedLocallyConvex_tfae`, `exists_absConvex_nhds_basis_minkowski` |
| `FinestTopology.lean` | Sec. 3 (Thm. 3.2, Def. 3.3, Lem. 3.4, Thm. 3.5, Cor. 3.6, Def. 3.7, Prop. 3.9, Cor. 3.10) | `IsLocallyConvexTopology`, `flcTopology`, `exists_unique_flcTopology`, `continuous_seminorm_iff_flc`, `continuous_linearMap_iff_flc`, `IsFinitelyCompatibleNorm`, `flcTopology_eq_finitelyCompatible`, `t2Space_iff_flc`, `exists_continuous_linearMap_ne_zero` |
| `Separation.lean` | Sec. 3 (Ex. 3.8, Ex. 3.11, Def. 3.12, Prop. 3.13, Thm. 3.14) | `algebraicCore`, `exists_separating_functional_iff`, `isClosed_flc_iff_core_and_isClosed`, `example_same_flc_different_elcs`, `example_closed_convex_not_flc_closed` |
| `FunctionSpace.lean` | Sec. 3 (Thm. 3.15 on $C(X, \mathbb{R})$) | `IsShield`, `IsShieldedFromClosedSets`, `uniformBornologyTopology`, `strongUniformBornologyTopology`, `flc_uniform_eq_strong_tfae` |
| `Constructions.lean` | Sec. 4 (Thm. 4.1, Cor. 4.2, Thm. 4.3, Thm. 4.4) | `flcTopology_submodule_eq`, `exists_continuous_linearMap_extension`, `flcTopology_quotient_eq`, `flcTopology_pi_eq` |
| `Boundedness.lean` | Sec. 5 (Defs. 5.1–5.2, Rems. 5.3–5.4, Facts (a)–(g), Ex. 5.5, Prop. 5.6, Lem. 5.7, Thm. 5.8) | `IsElcsBounded`, `isElcsBounded_iff_isVonNBounded`, `example55_bounded_not_finite_add`, `minkowskiExtendedNorm_of_isElcsBounded_nhds`, `eq_of_eq_on_open_submodule`, `exists_extendedNorm_of_isElcsBounded_nhds` |
| `Metrizability.lean` | Sec. 5 (Prop. 5.9, Thm. 5.10, Cor. 5.11, Exs. 5.12–5.13) | `exists_not_continuous_linearMap_of_infiniteDimensional`, `metrizableSpace_flc_iff`, `metrizableSpace_flc_iff_of_extendedNorm`, `example512_flc_eq_supNorm`, `example513_not_metrizableSpace_flc` |
| `MackeyBarrelled.lean` | Sec. 5 (Def. 5.14, Prop. 5.15, Thm. 5.16, Def. 5.17, Thm. 5.18, Cor. 5.19) | `hasBasis_nhds_zero_mackeyTopology_bipolar`, `mackeyTopology_isCompatible`, `eq_mackeyTopology_of_firstCountable`, `flcTopology_eq_seminorm_of_dual_eq`, `barrelledSpace_flc_of_complete`, `mackeySpace_flc_of_complete` |

## Generalized Results

Several theorems are formalized under strictly weaker hypotheses than in the source preprint without weakening their conclusions:
- **Proposition 3.13 & Theorem 3.14** (`exists_separating_functional_iff`, `isClosed_flc_iff_core_and_isClosed`): proved without requiring the space to be Hausdorff.
- **Theorem 4.3** (`flcTopology_quotient_eq`, `continuous_linearMap_quotient_iff_flc`): proved for any subspace $Y \subseteq X$ without requiring $Y$ to be closed.
- **Remark 5.3** (`isElcsBounded_iff_isVonNBounded`): proved assuming only continuous scalar multiplication and real local convexity, without requiring a topological additive group structure.
- **Proposition 5.9** (`exists_not_continuous_linearMap_of_infiniteDimensional`): proved for any infinite-dimensional first-countable vector space with continuous scalar multiplication, without requiring Hausdorffness or local convexity.
- **Theorem 5.16** (`flcTopology_eq_seminorm_of_dual_eq`): proved for any seminorm $q$ sharing the continuous dual of $(X, \tau)$, without requiring $q$ to be a norm or $(X, \tau)$ to be Hausdorff.
