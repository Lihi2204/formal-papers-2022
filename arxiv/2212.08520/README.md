# On Categories of Spaces with $L$-Fuzzy Partitions, $L$-Fuzzy Closure System Spaces and Coalgebras (Dialgebras)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2212.08520v1`, with all paper declarations scoped inside `namespace Papers.arxiv_2212_08520`.

## Source & Attribution

- **Title**: *On categories of spaces with $L$-fuzzy partitions, $L$-fuzzy closure system spaces and coalgebras (dialgebras)*
- **Authors / Creators**: Abha Tripathi and S. P. Tiwari (Department of Mathematics & Computing, Indian Institute of Technology (ISM), Dhanbad-826004, India)
- **Source**: https://arxiv.org/abs/2212.08520 — exact formalized version: `arXiv:2212.08520v1` (December 16, 2022)
- **Copyright**: Copyright © 2022 Abha Tripathi and S. P. Tiwari (retained under the source license)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0` (Disclaimer of Warranties and Limitation of Liability), the licensed source work and this adaptation are provided "as-is" and "as-available", without warranties or conditions of any kind.
- **Modification / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2212_08520/` (together with `Papers/arxiv_2212_08520.lean` and `README.md`) constitute an AI-generated mathematical formalization adapted and modified from the `arXiv:2212.08520v1` LaTeX preprint, including explicit hypothesis clarifications, counterexamples, and repaired statements documented under `## Formalization Notes`.
- **Non-Endorsement**: Nothing in this formalization implies that the original authors or licensors endorse this adaptation or its use.

## Mathematical Scope

This formalization covers Sections 2–5 of `arXiv:2212.08520v1` using canonical upstream carriers (`FuzzySet.LFuzzySet` from `PaperLib.Logic.ManyValued.FuzzySet`, `MultiplicativeLattice.IsIntegral` / `IsDomain` / `OfFrame` from `PaperLib.Order.MultiplicativeLattice.Basic`, `IsQuantale` from `Mathlib.Algebra.Order.Quantale`, `ClosureOperator` from `Mathlib.Order.Closure`, and `CategoryTheory.Endofunctor.Coalgebra` from `Mathlib.CategoryTheory.Endofunctor.Algebra`):

1. **Categorical and Lattice-Theoretic Foundations (Section 2)**:
   Initial, terminal, and zero objects with zero morphisms (`zeroHom`); semiadditive categories (`Semiadditive`, `Semiadditive.ofPreadditive`); endofunctor coalgebras and `(F, G)`-dialgebras (`Dialgebra`); universal-arrow adjunctions (`IsUniversalArrowLeftAdjoint`); integral commutative quantales without bottom divisors instantiated on `unitInterval` and `MultiplicativeLattice.OfFrame unitInterval`; Zadeh extension operators `zadehPush` and `zadehPull`; $L$-fuzzy approximation spaces (`LFuzzyApproxSpace`, `upperApprox`); and Kuratowski and Moore $L$-fuzzy closure spaces (`LFuzzyClosureSpace`, `LFuzzyMooreClosureSpace`).
2. **$L$-Fuzzy Partition Spaces, Direct $F^\uparrow$-Transforms, and `FAS` (Section 3)**:
   `LFuzzyPartitionSpace`, surjective core index map `indexMap` ($\xi : X \to J$) and `Setoid.IsPartition` equivalence, Cartesian products and parity partitions on `ℕ × ℤ` over `unitInterval`, `FPMap` and `FPS`, weak binary products vs categorical binary products on `GraphLFuzzyPartitionSpace`, `upperFTransform` (`Props. 3.3–3.5`), `FAS` (`Props. 3.6–3.7`), and functor $F_1$ (`fpsToFasFunctor`).
3. **$L$-Fuzzy Closure System Spaces and Functorial Relationships (Section 4)**:
   `FCSS` (`LFuzzyClosureSystemSpace`) and `EFCSS` (`EnrichedLFuzzyClosureSystemSpace`), initiality of `emptyFCSS` and terminality of `minUnitFCSS`, semiadditivity on `AddMonoidLFuzzyClosureSystemSpace`, partition-induced closure systems (`partitionClosureSys`), functor $F_3$ (`fpsToEfcssFunctor`), functors $F_2, F_2^{-1}, F_4, F_4^{-1}, F_5, F_5^{-1}$ and Figure 3 commutativity, fuzzy preorder duality, and strong Moore closure round-trip identities.
4. **Coalgebras, Dialgebras, Isomorphism, and Adjunction (Section 5)**:
   Centered partitions (`CenteredLFuzzyPartitionSpace`, `FPS¹`), endofunctors `t1Functor`, `t2Functor`, `t3Functor`, `COA` (`T1Coalgebra`) and `DIA` (`T2T3Dialgebra`), Zadeh injectivity/surjectivity morphism transfers (`Props. 5.11–5.12`), functors $F$ and $F'$ on `StrictCenteredLFuzzyPartitionSpace` and graded `FPS¹`, triangle $T \circ F = F'$, and category isomorphisms and adjunctions $T \dashv T'$ on `MonoT1Coalgebra ≌ MonoT2T3Dialgebra` and `BijT1Coalgebra ≌ BijT2T3Dialgebra`.

Where compiled statements in `arXiv:2212.08520v1` omit hypotheses (or contain typographical mismatches), the formalization provides compiling `[0, 1]` counterexamples alongside the sharp repaired theorems (no downstream results are omitted); see `## Formalization Notes` below.

## Section-to-Module Mapping

| Paper Section (`arXiv:2212.08520v1`) | Lean Module | Key Contents |
| :--- | :--- | :--- |
| Core definitions (Sections 2–4) | `Papers/arxiv_2212_08520/Defs.lean` | `Semiadditive`, `Dialgebra`, `IsUniversalArrowLeftAdjoint`, `LFuzzyApproxSpace`, `LFuzzyMooreClosureSpace`, `LFuzzyClosureSpace`, `LFuzzyPartitionSpace`, `LFuzzyClosureSystemSpace` |
| Section 2.1 (Definition 2.5, Fig. 1) | `Papers/arxiv_2212_08520/CategoryPrelims.lean` | `zeroHom`, `Semiadditive.ofPreadditive`, `Dialgebra.instCategory`, `nonempty_adjunction_iff_exists_isUniversalArrowLeftAdjoint` |
| Section 2.2 & Prop. 5.10 | `Papers/arxiv_2212_08520/ResiduatedLattice.lean` | `isQuantale_of_residuation`, Prop. 2.1 residuation laws, `unitInterval` and `OfFrame unitInterval` instances, `zadehPush` / `zadehPull`, `upperApprox`, `IsLFuzzyClosureOp` |
| Section 3.1 (Def. 3.1, Rem. 3.1, Ex. 3.1) | `Papers/arxiv_2212_08520/PartitionSpaces.lean` | `LFuzzyPartitionSpace.indexMap`, `isPartition_range_fuzzyCore`, `LFuzzyPartitionSpace.prod`, `natParityPartition`, `intParityPartition` |
| Section 3.2–3.5 (Defs. 3.2–3.4, Props. 3.1–3.8) | `Papers/arxiv_2212_08520/PartitionCategories.lean` | `FPMap` & `FPS`, `IdxLFuzzyPartitionSpace`, `StrictLFuzzyPartitionSpace`, `GraphLFuzzyPartitionSpace.instHasBinaryProducts`, `upperFTransform`, `FAS`, `fpsToFasFunctor` |
| Section 4 (Defs. 4.1–4.3, Props. 4.1–4.4, 4.8) | `Papers/arxiv_2212_08520/ClosureCategories.lean` | `FCSS`, `EFCSS`, `isInitialEmptyFCSS`, `isTerminalMinUnitFCSS`, `AddMonoidLFuzzyClosureSystemSpace`, `FCS`, `SFCS`, Moore variants |
| Section 4 (Prop. 4.9(4)–(5)) | `Papers/arxiv_2212_08520/ClosureDualities.lean` | `closureSysToOp`, `closureOpToSys`, `fcsToFcssFunctor` ($F_4^{-1}$), `sfcsToEfcssFunctor` ($F_5^{-1}$), `closureSysToOp_closureOpToSys_eq`, `fcssToMooreFunctor` ($F_4$), `efcssToStrongMooreFunctor` ($F_5$) |
| Section 4 (Props. 4.5–4.7, 4.9(1)–(3), Fig. 3) | `Papers/arxiv_2212_08520/PartitionClosureFunctors.lean` | `partitionClosureSys`, `fpsToEfcssFunctor` ($F_3$), `fasToFcssFunctor` ($F_2$), `fcssToFasFunctor` ($F_2^{-1}$), `fcssToFasRepFunctor`, `IsFuzzyPreorder`, Fig. 3 commutativity, parity witness |
| Section 5 (Props. 5.1–5.2, 5.5–5.7, 5.11–5.12) | `Papers/arxiv_2212_08520/CoalgebraCategories.lean` | `t1Functor`, `t2Functor`, `t3Functor`, `T1Coalgebra` (`COA`), `T2T3Dialgebra` (`DIA`), `GradedT1Coalgebra`, `GradedT2T3Dialgebra`, Props. 5.11–5.12 |
| Section 5 (Props. 5.13–5.15, 5.17) | `Papers/arxiv_2212_08520/CoalgebraEquivalence.lean` | `[0, 1]` counterexamples, `monoCoaEquivDia`, `monoCoaDiaAdjunction`, `gradedMonoCoaEquivDia`, `bijCoaEquivDia`, `bijCoaDiaAdjunction` |
| Section 5 (`FPS¹`, Props. 5.3–5.4, 5.8–5.9, 5.16) | `Papers/arxiv_2212_08520/PartitionCoalgebra.lean` | `CenteredLFuzzyPartitionSpace` (`FPS¹`), `directUpperFOp`, `strictFps1ToMonoCoaFunctor` ($F$), `strictFps1ToMonoDiaFunctor` ($F'$), graded functors, triangle $T \circ F = F'$ |
| Umbrella | `Papers/arxiv_2212_08520.lean` | Public re-export of all modules |

## Formalization Notes

Throughout `arXiv:2212.08520v1` (`main.tex`, line 129), $L$ is a complete residuated lattice without zero divisors (with tacit nontriviality $0 < 1$ so $1 \in L \setminus \{0\}$). Each note below pairs a compiling `unitInterval` ($[0, 1]$ with standard real multiplication) counterexample with the sharp repaired theorem in `namespace Papers.arxiv_2212_08520`:

1. **Currying identity in Section 2.2 (Proposition 2.1(iv), `main.tex:118`, `arXiv:2212.08520v1`)**:
   The first displayed formula writes $a \otimes (b \to c) = a \to (b \to c)$, which fails at $a = 0, b = c = 1$ on $[0, 1]$ (`Papers.arxiv_2212_08520.not_forall_mul_rightMulResiduation_eq_unitInterval`). Subsequent proofs (`main.tex:413, 498, 514`) use $(a \otimes b) \to c = a \to (b \to c)$, proved as `Papers.arxiv_2212_08520.mul_rightMulResiduation` alongside the second inequality `Papers.arxiv_2212_08520.mul_rightMulResiduation_le_rightMulResiduation`.

2. **Graph inclusion in FP-map composition (Definition 3.2 & Proposition 3.1, `main.tex:220–251`, `arXiv:2212.08520v1`)**:
   Reading $(A_j, B_{\psi(j)}) \in \mathcal{W}$ as a conditional guard alongside $\mathrm{dom}(\mathcal{W}) = \mathcal{P}_X$ is not closed under relation composition (`Papers.arxiv_2212_08520.not_comp_isConditionalFPMap_unitInterval`). Requiring $(A_j, B_{\psi(j)}) \in \mathcal{W}$ for every $j \in J_1$ (matching `main.tex:248, 291`) yields the category `Papers.arxiv_2212_08520.LFuzzyPartitionSpace.instCategory`.

3. **Binary products in `FPS` (Proposition 3.2, `main.tex:253–266`, `arXiv:2212.08520v1`)**:
   Arbitrary supersets $\mathcal{W} \supseteq \mathrm{Graph}(\psi)$ break uniqueness of mediating morphisms by a pigeonhole count on `Bool × Bool` (`Papers.arxiv_2212_08520.not_hasBinaryProducts_lFuzzyPartitionSpace_unitInterval`). Existence of a mediating morphism holds in full `FPS` (`Papers.arxiv_2212_08520.LFuzzyPartitionSpace.exists_prodLift`), and restricting to functional graph relations $\mathcal{W} = \mathrm{Graph}(\psi)$ (matching `main.tex:255`) yields categorical binary products (`Papers.arxiv_2212_08520.GraphLFuzzyPartitionSpace.instHasBinaryProducts`).

4. **Existential quantification of $l \in L \setminus \{0\}$ in transform characterizations (Propositions 3.4, 3.5, 3.7, & Section 5 `main.tex:284, 308, 332, 541–545`, `arXiv:2212.08520v1`)**:
   In these displays, $l \in L \setminus \{0\}$ appears on the right of $\forall$, which would force $l = 1$ even for morphisms with $0 < l < 1$. Counterexamples at $l = 1$ are proved in `not_forall_scale_upperFTransform_zadehPull_le_unitInterval`, `not_forall_scale_upperApprox_zadehPull_le_unitInterval`, `not_forall_scale_directUpperFOp_zadehPull_le_unitInterval`, and `not_forall_scale_directUpperFOp_zadehPush_le_unitInterval`, and the existential characterizations matching Definitions 3.2 and 3.4 (`main.tex:288–307`) are proved in `exists_fpMap_iff_upperFTransform_zadehPull`, `FPMap.exists_upperFTransform_zadehPush_le`, `LFuzzyApproxSpace.exists_scale_rel_le_iff_upperApprox_zadehPull`, `CenteredLFuzzyPartitionSpace.Hom.exists_directUpperFOp_zadehPull_le`, and `CenteredLFuzzyPartitionSpace.Hom.exists_directUpperFOp_zadehPush_le`.

5. **Index compatibility $\xi' \circ \phi = \psi \circ \xi$ and functors $F_1, F_3$ (Remarks 3.2(ii), 3.4, Propositions 3.8, 4.6, 4.7, `main.tex:231, 335–341, 426–443`, `arXiv:2212.08520v1`)**:
   Index compatibility holds automatically for strict ($l = 1$) FP-maps (`FPMap.IsStrict.isIndexCompatible`), whereas for $0 < l < 1$ on $[0, 1]$ it can fail (`exists_fpMap_not_isIndexCompatible_unitInterval`, `exists_fpMap_not_fasHom_unitInterval`, `exists_fpMap_not_fcssHom_unitInterval`). Both `fpsToFasFunctor` ($F_1$) and `fpsToEfcssFunctor` ($F_3$) are well-defined on `IdxLFuzzyPartitionSpace` and `StrictLFuzzyPartitionSpace`.

6. **Singleton terminal object in `FCSS` (Proposition 4.3, `main.tex:382–384`, `arXiv:2212.08520v1`)**:
   Even on a singleton $\{*\}$, the maximal closure system $\Upsilon_{\max}(f) = 1$ admits no `FCSS`-morphism from the minimal system $\Upsilon_{\min}$ (`isEmpty_hom_minUnitFCSS_maxUnitFCSS`, `not_nonempty_isTerminal_maxUnitFCSS`). The minimal singleton space `minUnitFCSS` is terminal (`isTerminalMinUnitFCSS`) and is the unique terminal structure on `PUnit` (`nonempty_isTerminal_punit_iff_eq_minUnitFCSS`).

7. **Semiadditive structure on closure system spaces (Proposition 4.4, `main.tex:385–392`, `arXiv:2212.08520v1`)**:
   Unrestricted fuzzy sets on `ℕ` do not all satisfy $f(x + y) = f(x) \wedge f(y)$, the zero map need not be continuous in `FCSS`, and left-distributivity requires additive morphisms (`not_forall_add_eq_inf_nat_unitInterval`, `not_fcssHom_zero_nat_unitInterval`, `not_comp_add_const_one_nat`). Restricting closure systems to normalized add-to-meet support and morphisms to additive monoid homomorphisms (`AddMonoidLFuzzyClosureSystemSpace.instSemiadditive`) validates all identities of `main.tex:385–391`, witnessed non-idempotently on `ℕ × ℕ` (`natProdAddMonoidFCSS`, `natProdId_add_id_ne_id`).

8. **Inverse functor claims in Figure 3 (Proposition 4.9, `main.tex:461–535`, `arXiv:2212.08520v1`)**:
   - **Pair $(F_2, F_2^{-1})$**: `fasToFcssFunctor` ($F_2$) and `fcssToFasFunctor` ($F_2^{-1}$) are functors and the left square commutes (`fpsToFasFunctor_comp_fasToFcssFunctor`). Because $R_\Upsilon(x, x) = 1$ (`closureSysToRel_self`), neither composite equals the identity in general (`not_fcssToFas_comp_fasToFcss_eq_id_unitInterval`, `not_fasToFcss_comp_fcssToFas_eq_id_unitInterval`), and `closureSysToRel` can fail transitivity on $[0, 1]$ (`exists_efcss_not_isFuzzyPreorder_closureSysToRel_unitInterval`, holding under `IsIdempotentMul`). On fuzzy preorders, `closureSysToRel` recovers the transpose $R(z, x)$ (`IsFuzzyPreorder.closureSysToRel_approxToClosureSys`) while `closureSysToRelRep` recovers $R$ (`IsFuzzyPreorder.closureSysToRelRep_approxToClosureSys`).
   - **Pairs $(F_4, F_4^{-1})$ and $(F_5, F_5^{-1})$**: $F_4^{-1}$ (`fcsToFcssFunctor`), $F_5^{-1}$ (`sfcsToEfcssFunctor`), and $c_{\Upsilon_c} = c$ for strong Moore/Kuratowski operators (`closureSysToOp_closureOpToSys_eq`) hold unconditionally. On `[0, 1]` with product multiplication, $c_\Upsilon$ can fail binary join preservation (`exists_fcss_not_kuratowski_closureSysToOp_unitInterval`) and idempotence (`exists_efcss_not_idempotent_closureSysToOp_unitInterval`). Over idempotent quantales (`IsIdempotentMul L`, instantiated on `MultiplicativeLattice.OfFrame unitInterval`), `fcssToMooreFunctor` ($F_4$) and `efcssToStrongMooreFunctor` ($F_5$) are functors satisfying Figure 3's right-hand square (`efcssInclusion_comp_fcssToMooreFunctor`) and the strong Moore round-trip (`strongMooreFcsToEfcssFunctor_comp_efcssToStrongMooreFunctor`).

9. **Scale $l = 1$ vs graded functors on `FPS¹` (Propositions 5.3, 5.4, 5.8, 5.9, `main.tex:586–606, 648–668`, `arXiv:2212.08520v1`)**:
   An `FPS¹`-morphism with $0 < l < 1$ need not induce an ungraded `COA`- or `DIA`-morphism (`exists_fps1Hom_not_coaHom_unitInterval`, `exists_fps1Hom_not_diaHom_unitInterval`). Restricting to $l = 1$ (`StrictCenteredLFuzzyPartitionSpace`) yields functors $F$ and $F'$ into `COA` and `DIA` (landing in `MonoT1Coalgebra` and `MonoT2T3Dialgebra`), and keeping $l > \bot$ yields graded functors (`fps1ToGradedMonoCoaFunctor`, `fps1ToGradedMonoDiaFunctor`).

10. **Monotonicity and bijectivity in the `COA`–`DIA` isomorphism and adjunction (Propositions 5.13, 5.14, 5.15, 5.16, 5.17, `main.tex:724–787`, `arXiv:2212.08520v1`)**:
    For non-monotone structure maps, non-injective `COA`-morphisms need not be `DIA`-morphisms and non-surjective `DIA`-morphisms need not be `COA`-morphisms (`exists_coaHom_not_diaHom_unitInterval`, `exists_diaHom_not_coaHom_unitInterval`). Consistent with `main.tex:790` (*"under certain conditions"*), strict category isomorphisms $T \circ T' = \mathrm{id}$, $T' \circ T = \mathrm{id}$, universal-arrow adjunctions $T \dashv T'$, and the commutative triangle $T \circ F = F'$ hold both (a) on `MonoT1Coalgebra` and `MonoT2T3Dialgebra` for all carrier maps (`monoCoaEquivDia`, `monoCoaDiaAdjunction`, `strictFps1ToMonoCoaFunctor_comp_monoCoaToDiaFunctor`) and (b) on `BijT1Coalgebra` and `BijT2T3Dialgebra` for Zadeh-bijective morphisms (`bijCoaEquivDia`, `bijCoaDiaAdjunction`).
