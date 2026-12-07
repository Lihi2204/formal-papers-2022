# Towards the Standard Majorana Representations of 3-Transposition Groups (`arXiv:2203.10801v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Albert Gevorgyan, *"Towards the standard Majorana representations of 3-transposition groups"* (`arXiv:2203.10801v1`, `math.RT`, 2022), organized under `Papers/arxiv_2203_10801/` inside `namespace Papers.arxiv_2203_10801`.

## Source & Attribution

- **Title**: *Towards the standard Majorana representations of 3-transposition groups*
- **Author(s)**: Albert Gevorgyan
- **Copyright**: Copyright © 2022 Albert Gevorgyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.10801 (`arXiv:2203.10801`, formalized version `arXiv:2203.10801v1`); arXiv math.RT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, and geometrical representations in `arXiv:2203.10801v1`:

- **proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - Definition 1 (`Papers/arxiv_2203_10801/Majorana.lean`: Majorana representations `IsMajoranaRepresentation` encoding axioms (M1)–(M8) of `[Iv10]`, including the 2A-subalgebra third-axis identity $\psi(t_1 t_2) = \psi(t_1) + \psi(t_2) - 8\,\psi(t_1)\psi(t_2)$, while omitting finite-dimensionality and algebra generation by $\mathrm{range}(\psi)$ so subgroup restriction preserves the ambient algebra $W$ as in `main.tex:49`, plus subgroup restriction and concrete non-vacuity witness `isMajoranaRepresentation_perm_prod` on the 4-dimensional real orthogonal (`2B`) Ising-axis algebra `Fin 2 → IsingAxis2D`), Definition 2 ($n$-transposition and $3$-transposition groups), and Definition 3 (transposition chains and $\varphi(G)$);
  - Theorem 1 (Norton's $6$-transposition theorem for products of distinct commuting $3$-transpositions);
  - Lemma 1 (`big`, $\varphi(G) = m + 1$ via Coxeter $A_m$ presentation and normal subgroups of $S_{m+1}$) and Lemma 3 (`small`, linear independence of vectors underlying bilinear and sesquilinear transvection/reflection chains);
  - Propositions 1–8: exact formulas for $\varphi(S_n)$, $\varphi(Sp_{2k}(2))$, $\varphi(U_n(2))$, $\varphi(SU_n(2))$, $\varphi(PSU_n(2))$, $\varphi(PO_n^{+,+}(3))$, $\varphi(PO_n^{-,+}(3))$, $\varphi(O_{2k}^+(2))$, $\varphi(O_{2k+2}^-(2))$, and all low-dimensional classical base cases ($n \le 4$);
  - Section 5 (Subsections 5.1–5.4): explicit faithful geometrical embeddings of $S_{\varphi(G)}$ into symplectic spaces over $\mathbb{F}_2$, unitary spaces over $\mathbb{F}_4$, orthogonal spaces over $\mathbb{F}_3$ (via $4 \times 4$ Hadamard zero-sum reduction), and orthogonal spaces over $\mathbb{F}_2$;
  - the classical cutoff witnesses for Theorem 3 (`symEmbedBound_cutoff_thirteen_witnesses`), all classical clauses of Theorem 4, and **every** boundary counterexample and obstruction theorem in `## Formalization Notes` below (including the classical $5$-chain non-extension theorems `exists_orthPlusPlusF3_six_fiveChain_no_extend` and `exists_unitaryF4_six_fiveChain_no_prepend` for Lemma 5).
- **invoking allowlisted external `PaperLib` megatheorems**:
  - Fischer's classification of finite centerless $3$-transposition groups with simple derived subgroup (Theorem 2, `fischer_classification_theorem`), Theorem 3 on Fischer's explicit list (`symEmbedBound_le_twelve_iff_of_isFischer`, via its sporadic $Fi_{22}/Fi_{23}/Fi_{24}$ clauses), the combined entry point `main_candidate_classification` (Theorems 2 + 3), and the sporadic clause of Theorem 4 (`fischer_family_symEmbedBound_summary`);
  - Finiteness (via the CFSG carrier-finiteness corollaries `PaperLib.Group.finite_fi22Group` and `PaperLib.Group.finite_fi23Group`) and local single/double transposition centralizer structure of the presented sporadic Fischer groups $Fi_{22}$, $Fi_{23}$, and $Fi_{24}$ used in Propositions 9, 10, and 11 (`symEmbedBound_fi22`, `symEmbedBound_fi23`, `symEmbedBound_fi24`) and in the $Fi_{22}$ $8$-chain characterization (`fi22_eightChain_unique_extend_of_tail_extends`, `fi22_eightChain_unique_extend_iff`). Both `isThreeTranspositionGroup_fi22` (derived from `fi23_centralizerQuot_equiv`, `isThreeTranspositionGroup_fi23Group`, and `TauCeti.Sporadic.fi22Presentation`) and the $Fi_{23}$ $8$-chain $5$-tail extension step for Proposition 10 (derived via an explicit pair of $8$-chains in $PO_7^{-,+}(3)$) are proved directly inside this package.

Statement discrepancies in `arXiv:2203.10801v1` (boundary hypotheses, Lemma 5's linear-independence condition, Proposition 11's centralizer-quotient step, Subsection 5.4's odd-$n$ parity condition, and four transcription typos in Theorem 4's summary list) are documented with formal counterexamples and repaired statements in `## Formalization Notes` below.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2203_10801/Basic.lean` | Definitions 2–3, Theorem 1 (`norton_sixTranspositionGroup`), Lemmas 1 and 3, Proposition 1 (`symEmbedBound_perm`), central-quotient chain preservation |
| `Papers/arxiv_2203_10801/Majorana.lean` | Definition 1 (`IsMajoranaRepresentation` with axioms (M1)–(M8)), subgroup restriction (`restrict_subgroup`, `restrict_of_conj_closed`), counterexample `not_conj_invariant_swap_pair_perm_three`, and concrete non-vacuity witness `isMajoranaRepresentation_perm_prod` |
| `Papers/arxiv_2203_10801/Symplectic.lean` | Symplectic transvections over $\mathbb{F}_2$, Witt chain extension, Proposition 2 (`symEmbedBound_symplecticF2`), Proposition 8 (`Sp_2(2)`) |
| `Papers/arxiv_2203_10801/UnitaryBasic.lean` | Singular unitary transvections over $\mathbb{F}_4$, $\mathbb{F}_4$ arithmetic, and Witt chain-extension API |
| `Papers/arxiv_2203_10801/UnitaryCore.lean` | Proposition 3 (`symEmbedBound_unitaryF4_odd`, `symEmbedBound_unitaryF4_even`), $\varphi(SU_n(2)) = \varphi(U_n(2))$, Proposition 8 (`U_1(2), U_2(2), U_3(2)`) |
| `Papers/arxiv_2203_10801/Unitary.lean` | $U_6(2)$ chain-extension classification (`unitaryF4_six_fiveChain_neighbor_card`, `exists_unitaryF4_six_fiveChain_no_prepend`, `unitaryF4_six_sixChain_unique_prepend`, `unitaryF4_six_sixChain_unique_append`) |
| `Papers/arxiv_2203_10801/OrthogonalCharThree/Basic.lean` | Quadratic forms `orthFormPlusF3` / `orthFormMinusF3` over $\mathbb{F}_3$, discriminant non-equivalence, scalar center of $O_n^{\mu,+}(3)$, reflection 3-transposition structure |
| `Papers/arxiv_2203_10801/OrthogonalCharThree/Bounds.lean` | Propositions 4 and 5 (`symEmbedBound_projOrthPlusPlusF3`, `symEmbedBound_projOrthMinusPlusF3`), Proposition 8 over $\mathbb{F}_3$, $PO_6^{+,+}(3)$ 5-chain extension uniqueness (`k_6 = 1`) and dependent counterexample |
| `Papers/arxiv_2203_10801/OrthogonalCharTwo/Basic.lean` | Orthogonal transvections over $\mathbb{F}_2$, hyperbolic/anisotropic standard forms `stdPlusZMod2` / `stdMinusZMod2`, generation for $O_{2k}^+(2)$ ($k = 1$ or $k \ge 3$) and $O_{2k+2}^-(2)$, $O_4^+(2)$ non-generation witness |
| `Papers/arxiv_2203_10801/OrthogonalCharTwo/PermModel.lean` | Coordinate-permutation quadratic models on even-weight subspaces over $\mathbb{F}_2$, explicit Arf-type equivalences modulo $8$ |
| `Papers/arxiv_2203_10801/OrthogonalCharTwo/Bounds.lean` | Propositions 6 and 7 (`symEmbedBound_orthPlusF2`, `symEmbedBound_orthMinusF2`), Proposition 8 (`O_2^+(2), O_4^+(2), O_2^-(2)`) |
| `Papers/arxiv_2203_10801/GeometricReps/SymplecticUnitary.lean` | Section 5 faithfulness criterion (`n ≥ 5`), Subsection 5.1 (`geomSympEmbed`), Subsection 5.2 (`geomUnitaryEmbed`, `geomSpecialUnitaryEmbed`) |
| `Papers/arxiv_2203_10801/GeometricReps/OrthogonalCharThreeMod12.lean` | Projective faithfulness modulo center, $4 \times 4$ Hadamard zero-sum reduction, Subsection 5.3 for $n \equiv 1, 2 \pmod 3$ |
| `Papers/arxiv_2203_10801/GeometricReps/OrthogonalCharThreeMod0.lean` | Subsection 5.3 for $3 \mid n$ into $PO_{n-2}^{-,+}(3)$ and $PO_{n-1}^{+,+}(3)$ |
| `Papers/arxiv_2203_10801/GeometricReps/OrthogonalCharTwo.lean` | Subsection 5.4 embeddings for $4 \mid n$, $n \equiv 2 \pmod 4$, and odd $n$, plus boundary refutations for `main.tex:305` |
| `Papers/arxiv_2203_10801/FischerSporadic/Centralizer.lean` | Local centralizer chain projection and unique-lift lemmas for 3-transposition groups |
| `Papers/arxiv_2203_10801/FischerSporadic/OrthBridge.lean` | Classical bridges for $PO_n^{\mu,+}(3)$ |
| `Papers/arxiv_2203_10801/FischerSporadic/UnitaryBridge.lean` | Classical bridges for $PSU_n(2)$ ($\varphi(PSU_n(2)) = \varphi(U_n(2))$, $PSU_6(2)$ chain uniqueness) |
| `Papers/arxiv_2203_10801/FischerSporadic/Basic.lean` | Re-export hub for sporadic centralizer and classical bridges |
| `Papers/arxiv_2203_10801/FischerSporadic/Fi22.lean` | `isThreeTranspositionGroup_fi22`, Proposition 9 (`symEmbedBound_fi22`), and sharp repaired Lemma 5 (`fi22_eightChain_unique_extend_of_tail_extends`, `fi22_eightChain_unique_extend_iff`) |
| `Papers/arxiv_2203_10801/FischerSporadic/Bounds.lean` | Propositions 10 and 11 (`symEmbedBound_fi23`, `symEmbedBound_fi24`), explicit two-chain $PO_7^{-,+}(3)$ construction for Proposition 10, and $M(23) \not\le M(24)$ parity obstruction (`not_exists_transpositionHom_fi23_to_fi24_erratum`) |
| `Papers/arxiv_2203_10801/MainTheorems.lean` | Classical bridges to Fischer's list, Theorem 2 (`fischer_classification_theorem`), Theorem 3 (`symEmbedBound_le_twelve_iff_of_isFischer`, `main_candidate_classification`), repaired Theorem 4 (`fischer_family_symEmbedBound_summary`), and Theorem 4 errata counterexamples |

## Source-to-Lean Declaration Map

| Paper Item (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2203_10801`) | Megatheorems Used |
| :--- | :--- | :--- |
| Definition 1 & restriction (lines 42–49) | `IsMajoranaRepresentation`, `IsMajoranaRepresentation.restrict_of_conj_closed`, `isMajoranaRepresentation_perm_prod`, `not_conj_invariant_swap_pair_perm_three` | None |
| Definition 2 (lines 52–53) | `IsNTranspositionGroup`, `IsThreeTranspositionGroup` | None |
| Theorem 1 (lines 56–58) | `norton_sixTranspositionGroup` | None |
| Theorem 2 (lines 60–70) | `fischer_classification_theorem`, `fischer_perm_three`, `fischer_perm_of_five_le`, `fischer_counterexample_perm_four`, `fischer_counterexample_perm_three_prod_two` | `fischer_classification_threeTransposition` (on general `G` only) |
| Theorem 3 (lines 72–82) | `IsBoundedFischerCandidate`, `symEmbedBound_le_twelve_iff_of_isFischer`, `main_candidate_classification`, `symEmbedBound_cutoff_thirteen_witnesses`, `prop6_theorem3_erratum_orthF2_four_dvd` | Sporadic bounds on `Fi22`/`Fi23`/`Fi24` (`0` megatheorems on `prop6_theorem3_erratum_orthF2_four_dvd`; `fischer_classification_threeTransposition` in `main_candidate_classification`) |
| Section 2 & Definition 3 (lines 85–99) | `symEmbedBound`, `IsTranspositionChain`, `maxChainLength`, `closure_unitaryTransvectionSet_ne_top` | None |
| Lemma 1 (`big`, lines 100–106) | `symEmbedBound_eq_maxChainLength_add_one` | None |
| Lemma 2 (`Witt`, lines 108–110) | `LinearMap.BilinForm.IsAlt.exists_isometryGroup_extend`, `LinearMap.BilinForm.IsSymm.exists_isometryGroup_extend`, `LinearMap.IsSymm.exists_sesqIsometryGroup_extend`, `QuadraticForm.exists_orthogonalGroup_extend_of_charTwo` (`PaperLib`) | None |
| Lemma 3 (`small`, lines 111–115) | `linearIndependent_of_bilinChain`, `linearIndependent_of_sesqChain` | None |
| Lemma 4 (`main`, lines 116–120) | `exists_extend_symplecticChain`, `exists_extend_unitaryF4Chain`, `exists_extend_orthF3Chain`, `exists_extend_orthF2Chain` | None |
| Proposition 1 (lines 124–126) | `symEmbedBound_perm` | None |
| Proposition 2 (lines 127–139) | `symEmbedBound_symplecticF2`, `symEmbedBound_stdSymplecticZMod2` | None |
| Proposition 3 (lines 140–155) | `symEmbedBound_unitaryF4_odd`, `symEmbedBound_unitaryF4_even`, `symEmbedBound_specialUnitary_eq`, `symEmbedBound_projSpecialUnitaryGroupF4_eq` | None |
| Proposition 4 (lines 156–168) | `symEmbedBound_projOrthPlusPlusF3`, `symEmbedBound_pglOrthPlusPlusF3`, `symEmbedBound_projOrthPlusZMod3` | None |
| Proposition 5 (lines 169–188) | `symEmbedBound_projOrthMinusPlusF3`, `symEmbedBound_pglOrthMinusPlusF3`, `symEmbedBound_projOrthMinusZMod3` | None |
| Proposition 6 (lines 190–220) | `symEmbedBound_orthPlusF2`, `symEmbedBound_stdOrthPlusZMod2` | None |
| Proposition 7 (lines 221–227) | `symEmbedBound_orthMinusF2`, `symEmbedBound_stdOrthMinusZMod2` | None |
| Proposition 8 (lines 228–239) | `symEmbedBound_symplecticF2_one`, `symEmbedBound_unitaryF4_one`, `symEmbedBound_unitaryF4_two`, `symEmbedBound_unitaryF4_three`, `symEmbedBound_pglOrthPlusPlusF3_one`, `symEmbedBound_pglOrthPlusPlusF3_two`, `symEmbedBound_pglOrthMinusPlusF3_one`, `symEmbedBound_pglOrthMinusPlusF3_two`, `symEmbedBound_pglOrthMinusPlusF3_three`, `symEmbedBound_projOrthPlusPlusF3_one`, `symEmbedBound_orthPlusPlusF3_two_group`, `symEmbedBound_projOrthPlusPlusF3_two`, `symEmbedBound_orthMinusPlusF3_one_group`, `symEmbedBound_orthMinusPlusF3_two_group`, `symEmbedBound_orthMinusPlusF3_three_group`, `symEmbedBound_orthPlusF2_two`, `symEmbedBound_orthPlusF2_four`, `symEmbedBound_orthMinusF2_two` | None |
| Proposition 9 (lines 244–249) | `isThreeTranspositionGroup_fi22`, `symEmbedBound_fi22` | $Fi_{22}, Fi_{23}$ local centralizer megatheorems |
| Proposition 10 & Lemma 5 (lines 250–260) | `symEmbedBound_fi23`, `fi22_eightChain_unique_extend_of_tail_extends`, `fi22_eightChain_unique_extend_iff`, `lemma5_po6_fiveChain_no_extend`, `lemma5_u6_fiveChain_no_prepend`, `exists_orthPlusPlusF3_six_fiveChain_no_extend`, `exists_unitaryF4_six_fiveChain_no_prepend` | $Fi_{22}, Fi_{23}$ local centralizer megatheorems (`0` megatheorems on classical $5$-chain counterexamples) |
| Proposition 11 (lines 261–265) | `symEmbedBound_fi24`, `not_exists_transpositionHom_fi23_to_fi24_erratum` | $Fi_{22}, Fi_{23}, Fi_{24}$ local centralizer megatheorems (`0` megatheorems on `not_exists_transpositionHom_fi23_to_fi24_erratum`) |
| Subsections 5.1–5.2 (lines 268–272) | `injective_of_perm_five_le_swap_ne`, `geomSympEmbed`, `geomUnitaryEmbed`, `geomSpecialUnitaryEmbed` | None |
| Subsection 5.3 (lines 273–301) | `geomProjOrthF3Mod1PlusEmbed`, `geomProjOrthF3Mod2MinusEmbed`, `geomProjOrthF3Mod0MinusEmbed`, `geomProjOrthF3Mod0PlusEmbed` | None |
| Subsection 5.4 (lines 302–305) | `geomOrthF2EightDvdPlusEmbed`, `geomOrthF2FourModEightMinusEmbed`, `geomOrthF2TwoModFourPlusEmbed`, `geomOrthF2TwoModFourMinusEmbed`, `geomOrthF2OddPlusEmbed`, `geomOrthF2OddMinusEmbed`, `permSymmetricForm_ones_two_mod_four`, `not_exists_symEmbed_five_orthPlusF2_four` | None |
| Theorem 4 (lines 307–318) | `fischer_family_symEmbedBound_summary`, `theorem4_erratum_unitaryF4_two`, `theorem4_erratum_projOrthPlusPlusF3_two`, `theorem4_erratum_projOrthMinusPlusF3_mod_swap`, `theorem4_erratum_orthMinusF2_label` | Sporadic bounds on last clause only (`0` megatheorems on all classical bounds & errata) |

## Formalization Notes

The following statement discrepancies and boundary conditions were identified while formalizing Albert Gevorgyan, *"Towards the standard Majorana representations of 3-transposition groups"* (`arXiv:2203.10801v1`, `2022-03-21`). Every item below is repairable: all headline theorems and propositions of the paper hold once the local boundary conditions and summary-table entries are stated in their sharp forms. Every counterexample and obstruction theorem listed below is proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorem dependencies.

### 1. Subgroup Restriction of Majorana Representations (`main.tex:49`, `arXiv:2203.10801v1`)

- **Source text (`main.tex:49`)**: After Definition 1 (`main.tex:42`), the paper remarks that for any subset $T' \subseteq T$ and $H = \langle T' \rangle$, restricting $\varphi$ and $\psi$ yields a Majorana representation $(H, T', W, \varphi|_H, \psi|_{T'})$ of $H$.
- **Boundary condition**: Definition 1 requires the distinguishing involution set to be stable under conjugation in the group. An arbitrary subset $T' \subseteq T$ need not be invariant under conjugation by $H = \langle T' \rangle$: in $S_3$, $T' = \{(0\,1), (1\,2)\}$ generates $S_3$ while $(0\,1)(1\,2)(0\,1)^{-1} = (0\,2) \notin T'$.
- **Counterexample (`0` megatheorems)**: `Papers.arxiv_2203_10801.not_conj_invariant_swap_pair_perm_three`
- **Repaired statement**: `Papers.arxiv_2203_10801.IsMajoranaRepresentation.restrict_of_conj_closed` (requiring $\forall s, t \in T',\, s t s^{-1} \in T'$).

### 2. Classical Parameter Restrictions in Fischer's List (`main.tex:63–66, 88–89`, `arXiv:2203.10801v1`)

- **Symmetric group $S_n$ (`main.tex:63`)**: Theorem 2 lists $G \cong S_n$ under the standing hypotheses $Z(G) = 1$ and $[G, G]$ simple (`main.tex:61`). For $n = 4$, $(S_4, \mathrm{isSwap})$ is a centerless $3$-transposition group, but $[S_4, S_4] = A_4$ is not simple (its Klein four-subgroup is normal).
  - **Counterexample (`0` megatheorems)**: `Papers.arxiv_2203_10801.fischer_counterexample_perm_four` (and `Papers.arxiv_2203_10801.fischer_counterexample_perm_three_prod_two` for omitting $Z(G) = 1$).
  - **Repaired parameters**: $n = 3$ or $n \ge 5$ (`Group.IsFischerClassicalOrSporadic`, verified unconditionally in `Papers.arxiv_2203_10801.fischer_perm_three` and `Papers.arxiv_2203_10801.fischer_perm_of_five_le`).
- **Unitary group $U_n(2)$ vs. $PSU_n(2)$ (`main.tex:65, 88`)**: `main.tex:88` defines $U_n(2)$ as the full unitary isometry group over $\mathbb{F}_4$ and states that it is generated by singular unitary transvections. Every singular unitary transvection over $\mathbb{F}_4$ has determinant $1$, whereas $U_n(2)$ ($n \ge 1$) contains elements of determinant $\alpha \in \mathbb{F}_4^\times \setminus \{1\}$.
  - **Obstruction (`0` megatheorems)**: `Papers.arxiv_2203_10801.closure_unitaryTransvectionSet_ne_top`.
  - **Resolution**: The centerless simple-commutator $3$-transposition group in Fischer's classification is $PSU_n(2) = SU_n(2) / Z(SU_n(2))$ ($n \ge 4$), and quotienting by scalar matrices preserves $\varphi$: $\varphi(PSU_n(2)) = \varphi(SU_n(2)) = \varphi(U_n(2))$ for all $n \ge 3$ (`Papers.arxiv_2203_10801.symEmbedBound_specialUnitary_eq`, `Papers.arxiv_2203_10801.symEmbedBound_projSpecialUnitaryGroupF4_eq`).
- **Orthogonal group $O_4^+(2)$ (`main.tex:89`)**: `main.tex:89` states that $O_n^\epsilon(2)$ is generated by orthogonal transvections along non-singular vectors. At $(n, \epsilon) = (4, +)$, $O_4^+(2) \cong S_3 \wr S_2$ has order $72$, whereas its $6$ orthogonal transvections generate an index-$2$ subgroup isomorphic to $S_3 \times S_3$ of order $36$ (and $[O_4^+(2), O_4^+(2)]$ is not simple).
  - **Counterexample (`0` megatheorems)**: `Papers.arxiv_2203_10801.closure_orthTransvectionSetF2_stdPlusZMod2_four_ne_top`.
  - **Repaired parameters**: $O_2^+(2)$ and $O_{2k}^+(2)$ for all $k \ge 3$ are generated by orthogonal transvections (`Papers.arxiv_2203_10801.isThreeTranspositionGroup_orthPlusF2_two`, `Papers.arxiv_2203_10801.isThreeTranspositionGroup_orthPlusF2`), and $\varphi(O_4^+(2)) = 3$ still holds for the ambient isometry group (`Papers.arxiv_2203_10801.symEmbedBound_orthPlusF2_four`).

### 3. Low-Dimensional Orthogonal vs. Projective Orthogonal Groups over $\mathbb{F}_3$ (`main.tex:232–235`, `arXiv:2203.10801v1`)

- **Source text (`main.tex:232–235`)**: Proposition 8 states $\varphi(PO_n^{\mu,+}(3)) = 2$ for dimensions $n = 2$ (sign $+,+$) and $n = 1, 2, 3$ (sign $-,+$).
- **Clarification**: For $n \ge 3$ (sign $+,+$) and $n \ge 4$ (sign $-,+$), the scalar subgroup $O_n^{\mu,+}(3) \cap \{\pm I\}$ equals $Z(O_n^{\mu,+}(3))$, so the $PGL$-quotient `pglOrthGroupF3` ($O_n^{\mu,+}(3) / (O_n^{\mu,+}(3) \cap \{\pm I\})$) and the central quotient `projOrthGroupF3` ($O_n^{\mu,+}(3) / Z(O_n^{\mu,+}(3))$) are canonically transposition-isomorphic (`transpositionMulEquiv_pglOrthPlusF3`, `transpositionMulEquiv_pglOrthMinusF3`). In the four low-dimensional abelian cases:
  - Under the classical $PGL$-quotient `pglOrthGroupF3 = O / (O ∩ {±I})`, Proposition 8 holds verbatim with $\varphi = 2$ for $PO_2^{+,+}(3) \cong C_2$, $PO_2^{-,+}(3) \cong C_2$, and $PO_3^{-,+}(3) \cong C_2^2$, while only $PO_1^{-,+}(3) = \{\pm I\}/\{\pm I\} = \{1\}$ drops to $\varphi = 1$ (whereas $O_1^{-,+}(3) \cong C_2$ has $\varphi = 2$): `Papers.arxiv_2203_10801.symEmbedBound_pglOrthPlusPlusF3_two`, `Papers.arxiv_2203_10801.symEmbedBound_pglOrthMinusPlusF3_two`, `Papers.arxiv_2203_10801.symEmbedBound_pglOrthMinusPlusF3_three`, and `Papers.arxiv_2203_10801.symEmbedBound_pglOrthMinusPlusF3_one` (with `symEmbedBound_pglOrthPlusPlusF3_one` $= 1$).
  - Under the unquotiented reflection group $O_n^{\mu,+}(3)$, all four cases have $\varphi = 2$: `Papers.arxiv_2203_10801.symEmbedBound_orthPlusPlusF3_two_group`, `Papers.arxiv_2203_10801.symEmbedBound_orthMinusPlusF3_one_group`, `Papers.arxiv_2203_10801.symEmbedBound_orthMinusPlusF3_two_group`, `Papers.arxiv_2203_10801.symEmbedBound_orthMinusPlusF3_three_group`.
  - Under the full central quotient `projOrthGroupF3 = O / Z(O)` (matching `PaperLib`'s `Group.ProjOrthGroupZMod3`), all four abelian cases collapse to $\{1\}$ with $\varphi = 1$: `Papers.arxiv_2203_10801.symEmbedBound_projOrthPlusPlusF3_two`, `Papers.arxiv_2203_10801.symEmbedBound_projOrthMinusPlusF3_one`, `Papers.arxiv_2203_10801.symEmbedBound_projOrthMinusPlusF3_two`, `Papers.arxiv_2203_10801.symEmbedBound_projOrthMinusPlusF3_three`.

### 4. Linear-Independence Condition in Lemma 5 (`main.tex:254–258`, `arXiv:2203.10801v1`)

- **Source text (`main.tex:254–258`)**: Inside the proof of Proposition 10, Lemma 5 states that for any $8$-chain $g_1, \dots, g_8$ in a group $H$ of type $M(22)$ ($Fi_{22}$), there exists a unique $g_9$ extending $g_1, \dots, g_8$ to a $9$-chain. Its proof (`main.tex:256–257`) asserts that any $5$-chain in $PO_6^{+,+}(3)$ has $k_6 = 1$ extending reflection and any $5$-chain in $U_6(2)$ ($PSU_6(2)$) has $2$ extending transvections by Witt's lemma.
- **Discrepancy**: Lemma 3 (`small`, `main.tex:111`) guarantees linear independence of proper prefixes of a chain, so a $5$-chain itself can have linearly dependent center vectors:
  1. In $PO_6^{+,+}(3)$, the $5$-chain of reflections along $(1,-1,0,0,0,0)$, $(0,1,-1,0,0,0)$, $(0,0,1,-1,0,0)$, $(0,0,0,1,-1,0)$, and $(1,1,1,1,-1,0)$ is $\mathbb{F}_3$-linearly dependent ($v_5 = v_1 + 2 v_2 + v_4$, generating $S_6 \cong PO_4^{-,+}(3)$) and admits **zero** $6$-chain extensions on either side.
  2. In $U_6(2)$, an $\mathbb{F}_4$-linearly dependent $5$-chain supported in a nondegenerate $5$-dimensional subspace $U_5(2) \le U_6(2)$ admits **zero** left extensions (`0` neighbors rather than `2`).
- **Counterexamples (`0` megatheorems)**:
  - `Papers.arxiv_2203_10801.exists_orthPlusPlusF3_six_fiveChain_no_extend` (also exported as `Papers.arxiv_2203_10801.lemma5_po6_fiveChain_no_extend`)
  - `Papers.arxiv_2203_10801.exists_unitaryF4_six_fiveChain_no_prepend` (also exported as `Papers.arxiv_2203_10801.lemma5_u6_fiveChain_no_prepend`)
- **Repaired statements**:
  - `Papers.arxiv_2203_10801.existsUnique_extend_orthPlusPlusF3SixIndepFiveChain` and `Papers.arxiv_2203_10801.unitaryF4_six_fiveChain_neighbor_card` (`0` megatheorems, for linearly independent $5$-chains);
  - `Papers.arxiv_2203_10801.fi22_eightChain_unique_extend_of_tail_extends` and `Papers.arxiv_2203_10801.fi22_eightChain_unique_extend_iff` (an $8$-chain in $Fi_{22}$ extends — and then uniquely — if and only if its $5$-tail $g_4, \dots, g_8$ extends to a $6$-chain in $G_{g_1, g_2}$), which suffices to establish Proposition 10 (`Papers.arxiv_2203_10801.symEmbedBound_fi23`) via an explicit pair of $8$-chains in $PO_7^{-,+}(3)$ whose reversed $5$-tails cannot both be $\mathbb{F}_3$-linearly dependent in $PO_6^{+,+}(3)$.

### 5. Centralizer Quotient vs. Subgroup in Proposition 11 (`main.tex:264`, `arXiv:2203.10801v1`)

- **Source text (`main.tex:264`)**: In Proposition 11 ($G$ of type $M(24)$, i.e. $Fi_{24} = Fi_{24}' \cdot 2$), the lower bound $\varphi(Fi_{24}) \ge 12$ is justified by writing that $G$ has a subgroup of type $M(23)$ ($Fi_{23}$).
- **Obstruction**: Every $3$-transposition of $Fi_{24} = Fi_{24}' \cdot 2$ maps to the nontrivial element of $\mathbb{Z}/2\mathbb{Z}$ under the outer parity homomorphism, whereas $Fi_{23}$ is simple and admits only the trivial homomorphism to $\mathbb{Z}/2\mathbb{Z}$; hence $C_{Fi_{24}}(d) \cong 2 \times Fi_{23}$ embeds $Fi_{23}$ inside the derived subgroup $Fi_{24}'$ where involutions are products $d \cdot t \notin D(Fi_{24})$, and no transposition-preserving homomorphism $Fi_{23} \to Fi_{24}$ exists.
- **Obstruction theorem (`0` megatheorems)**: `Papers.arxiv_2203_10801.not_exists_transpositionHom_fi23_to_fi24_erratum`
- **Repaired lower bound**: Lifting an $11$-chain from the centralizer **quotient** $C_{Fi_{24}}(d) / \langle d \rangle \cong Fi_{23}$ via `Group.exists_lift_chain_of_centralizerQuot` yields an $11$-chain in $Fi_{24}$ directly (`Papers.arxiv_2203_10801.symEmbedBound_fi24`).

### 6. Odd-$n$ Parity and Sign Restrictions in Subsection 5.4 (`main.tex:305`, `arXiv:2203.10801v1`)

- **Source text (`main.tex:305`)**: For $n \equiv 1 \pmod 4$, `main.tex:305` considers $v_1, \dots, v_{n+1}$ with $(v_i, v_j) = 1$ ($i \ne j$) and $Q(v_1) = \dots = Q(v_{n+1}) = 0$, writes $Q(v_1 + \dots + v_{n+1}) = \frac{(n+1)n}{4} = 0 \in \mathbb{Z}_2$, sets $W' = \{w_1 + \dots + w_{n+1}\}$, and concludes that $S_n$ embeds into $O_{n-1}^\epsilon(2)$.
- **Discrepancy**: For $n = 4t + 1$, $\binom{n+1}{2} = (2t + 1)(4t + 1) \equiv 1 \pmod 2$, so $Q(v_1 + \dots + v_{n+1}) = 1 \ne 0$ in $\mathbb{F}_2$; moreover, the sign $\epsilon$ of $O_{n-1}^\epsilon(2)$ is determined by $n \pmod 8$ rather than free (for instance, at $n = 5$ and $\epsilon = +$, $\varphi(O_4^+(2)) = 3 < 5$).
- **Counterexamples (`0` megatheorems)**: `Papers.arxiv_2203_10801.permSymmetricForm_ones_two_mod_four` and `Papers.arxiv_2203_10801.not_exists_symEmbed_five_orthPlusF2_four`.
- **Repaired constructions (`0` megatheorems)**: Even-weight hyperplane representations of $S_n$ ($n = 2m + 1$) into $O_{2m}^+(2)$ when $m \equiv 0, 3 \pmod 4$ (`Papers.arxiv_2203_10801.geomOrthF2OddPlusEmbed`) and into $O_{2m}^-(2)$ when $m \equiv 1, 2 \pmod 4$ (`Papers.arxiv_2203_10801.geomOrthF2OddMinusEmbed`).

### 7. $4 \mid n$ vs. $8 \mid n$ Arf-Invariant Split over $\mathbb{F}_2$ and $O_{12}^+(2)$ in Theorem 3 (`main.tex:79, 190, 206–212, 221, 314–315`, `arXiv:2203.10801v1`)

- **Source text (`main.tex:190, 206–212, 221, 314–315`)**: Proposition 6 (`main.tex:190`) and Theorem 4 (`main.tex:314`) state $\varphi(O_n^+(2)) = n + 1$ for all $4 \mid n$ ($n \ge 8$), and Proposition 7 (`main.tex:221`) and Theorem 4 (`main.tex:315`) state $\varphi(O_n^-(2)) = n + 1$ for all $4 \mid n$ ($n \ge 4$). Consequently, Theorem 3 (`main.tex:79`) restricts $O_n^\epsilon(2)$ to $n \le 11$.
- **Discrepancy**: In the $n \equiv 4 \pmod 8$ branch of Proposition 6 (`main.tex:206–210`), the last two displayed vectors $v_1 + \dots + v_{n-2}$ and $(v_3 + v_4) + (v_7 + v_8) + \dots + (v_{n-5} + v_{n-4}) + v_n$ are orthogonal rather than adjacent. In fact, any $2k$-chain in a nondegenerate $2k$-dimensional orthogonal space over $\mathbb{F}_2$ forms a basis isometric to the $A_{2k}$ even-weight hyperplane (`Papers.arxiv_2203_10801.equivalent_permEvenForm_of_orthF2Chain_finrank`), which has $+$-type Arf invariant iff $2k \equiv 0, 6 \pmod 8$ and $-$-type Arf invariant iff $2k \equiv 2, 4 \pmod 8$. Hence:
  1. For $n = 2k \ge 6$ with $n \equiv 4 \pmod 8$, $\varphi(O_{2k}^+(2)) = 2k$ (not $2k + 1$). At $n = 12$ ($k = 6$), $\varphi(O_{12}^+(2)) = 12 \le 12$, so $O_{12}^+(2)$ satisfies $\varphi(G) \le 12$ in Theorem 3.
  2. Dually, for $n = 2k + 2 \ge 8$ with $8 \mid n$, $\varphi(O_{2k+2}^-(2)) = 2k + 2 = n$ (not $n + 1$; e.g. $\varphi(O_8^-(2)) = 8 \ne 9$).
- **Counterexamples (`0` megatheorems)**: `Papers.arxiv_2203_10801.prop6_theorem3_erratum_orthF2_four_dvd`
- **Repaired statements**: `Papers.arxiv_2203_10801.symEmbedBound_orthPlusF2`, `Papers.arxiv_2203_10801.symEmbedBound_orthMinusF2`, and `3 ≤ k ≤ 6` for $O_{2k}^+(2)$ in `Papers.arxiv_2203_10801.IsBoundedFischerCandidate` (`Papers.arxiv_2203_10801.symEmbedBound_le_twelve_iff_of_isFischer`).

### 8. Summary-List Transcription Discrepancies in Theorem 4 (`main.tex:311–315`, `arXiv:2203.10801v1`)

Comparing the summary bullets of Theorem 4 (`main.tex:311–315`) against Propositions 3, 4, 5, 6, 7, and 8 reveals four transcription discrepancies, all refuted under standard Lean axioms (`0` megatheorems) and repaired in `Papers.arxiv_2203_10801.fischer_family_symEmbedBound_summary`:

1. **Unitary base case $n = 2$ (`main.tex:311`)**: `main.tex:311` writes $\varphi(U_n(2)) = n$ for $n \le 3$, predicting $2$ at $n = 2$, whereas Proposition 8 (`main.tex:229`) proves $\varphi(U_2(2)) = 3 \ne 2$.
   - **Counterexample (`0` megatheorems)**: `Papers.arxiv_2203_10801.theorem4_erratum_unitaryF4_two`
2. **Projective orthogonal $PO_n^{+,+}(3)$ at $n = 2$ (`main.tex:312`)**: `main.tex:312` omits $n \ge 3$ in $\varphi(PO_n^{+,+}(3)) = n + 1$ for $n \not\equiv 1 \pmod 3$, predicting $3$ at $n = 2$, whereas $\varphi(PO_2^{+,+}(3)) = 1$ and $\varphi(O_2^{+,+}(3)) = 2$.
   - **Counterexample (`0` megatheorems)**: `Papers.arxiv_2203_10801.theorem4_erratum_projOrthPlusPlusF3_two`
3. **Swapped $0 \pmod 3$ and $2 \pmod 3$ cases for $PO_n^{-,+}(3)$ (`main.tex:313`)**: `main.tex:313` writes $n + 1$ if $n \equiv 0 \pmod 3$ and $n$ if $n \equiv 2 \pmod 3$, reversing Proposition 5 (`main.tex:169`: $n$ if $n \equiv 0 \pmod 3$ and $n + 1$ if $n \equiv 2 \pmod 3$ for $n \ge 4$). For example, $\varphi(PO_6^{-,+}(3)) = 6 \ne 7$ and $\varphi(PO_5^{-,+}(3)) = 6 \ne 5$.
   - **Counterexample (`0` megatheorems)**: `Papers.arxiv_2203_10801.theorem4_erratum_projOrthMinusPlusF3_mod_swap`
4. **Sign superscript in the $O_n^-(2)$ bullet (`main.tex:315`)**: `main.tex:315` begins with $\varphi(O_2^-(2)) = 3$ and then writes $O_n^+(2)$ three times in place of $O_n^-(2)$ for even $n \ge 4$ (cf. Proposition 7, `main.tex:221`). For example, $\varphi(O_6^-(2)) = 6 \ne 8 = \varphi(O_6^+(2))$ and $\varphi(O_{10}^-(2)) = 12 \ne 10 = \varphi(O_{10}^+(2))$.
   - **Counterexample (`0` megatheorems)**: `Papers.arxiv_2203_10801.theorem4_erratum_orthMinusF2_label`
