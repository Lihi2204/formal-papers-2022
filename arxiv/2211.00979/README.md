# Characteristic Polynomials and Finite-Dimensional Representations of Simple Lie Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amin Geng, Shoumin Liu, and Xumin Wang, *Characteristic polynomials and finitely dimensional representations of simple Lie Algebras* (`arXiv:2211.00979`, `main.tex`).

## Source & Attribution

- **Title**: *Characteristic polynomials and finitely dimensional representations of simple Lie Algebras*
- **Author(s)**: Amin Geng, Shoumin Liu, Xumin Wang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2211.00979 (`arXiv:2211.00979v1`); arXiv math.RT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage (`main.tex`, Sections 2–6, lines 433–947)**: All definitions, propositions, theorems, corollaries, remarks, and Table 1 computations across Sections 2–6 are formalized (`Section 1` is expository background citing prior literature, including the $\mathfrak{sl}_2(\mathbb{C})$ formula proved in `PaperLib.Algebra.LieCharPoly.Sl2CharPoly`, and Remark 6.5 is a concluding remark). In `TauCeti.DynkinType`, non-redundant simple Dynkin types satisfy $n \ge 1$ ($A_n$), $n \ge 2$ ($B_n$), $n \ge 3$ ($C_n$), and $n \ge 4$ ($D_n$); rank-2 $C_2 \cong B_2$ is covered directly via `thm5_4_typeC_two_long`/`thm5_4_typeC_two_short` (and uniformly for all $n \in \mathbb{N}$ under `TauCeti.HasCartanType _ _ (.C n)` via `thm5_4_typeC_long_of_hasCartanType`/`thm5_4_typeC_short_of_hasCartanType`), with concrete `lieAlgebraBaseChange` witnesses `table1_lieAlgebraBaseChange_C_two_long` and `table1_lieAlgebraBaseChange_C_two_short` (`Section5Witnesses.lean`), while `rem5_3_typeC_rootSystem_realization` (`Section5RootSystem.lean`) covers `typeCSimplyConnectedRootDatum n` for all $n \in \mathbb{N}$.
- **Formalization Discrepancies & Repairs**: Several printed formulas and scope statements in `arXiv:2211.00979` require minor corrections under the paper's standing hypotheses (Corollary 2.3, Theorem 2.4, Corollary 2.5(i)–(ii), Theorem 5.1 Eq. (5.1), Theorem 5.4, and 11 of the 13 rows in Table 1). For each item, the paper modules prove the mathematically exact repaired statement on canonical carriers and include a compiling genuine-carrier counterexample to the printed statement under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2211_00979/Errata.lean); see `## Formalization Notes` below.

## Formalization Notes

Every item below documents a compiled mathematical statement or proof calculation in `main.tex` (`arXiv:2211.00979`) that does not hold as printed under the paper's standing hypotheses, together with a compiling genuine-carrier counterexample proved under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2211_00979/Errata.lean) and the mathematically exact repaired statement proved in [`Section2.lean`](Papers/arxiv_2211_00979/Section2.lean) or [`Section5.lean`](Papers/arxiv_2211_00979/Section5.lean).

1. **Corollary 2.3 (`main.tex:493`, `arXiv:2211.00979`) — `D` vs `D⁻¹` in projective spectrum transformation**:
   The text writes $\sigma(f_{\phi,\mathcal{B}_2}(z)) = \sigma(f_{\phi,\mathcal{B}_1}(z)) D$ as a consequence of Theorem 2.2 ($f_{\phi,\mathcal{B}_2}(z) = f_{\phi,\mathcal{B}_1}(z D)$). Because $z \in \sigma(f_{\phi,\mathcal{B}_2})$ if and only if $z D \in \sigma(f_{\phi,\mathcal{B}_1})$, the right-hand factor must be $D^{-1}$: $\sigma(f_{\phi,\mathcal{B}_2}) = \sigma(f_{\phi,\mathcal{B}_1}) D^{-1}$.
   - **Counterexample**: `Papers.arxiv_2211_00979.errata_cor2_3_counterexample` (`Errata.lean`) on $\mathfrak{g} = \mathfrak{sl}_2(\mathbb{C})$ acting on its standard `2`-dimensional representation with $\mathcal{B}_2 = 2 \mathcal{B}_1$ ($D = \mathrm{diag}(1,2,2,2)$) and $z = (2,-1,0,0)$.
   - **Repaired formalization**: `Papers.arxiv_2211_00979.cor2_3_projectiveSpectrum_eq` and `Papers.arxiv_2211_00979.projectiveSpectrumHomeomorph` (`Section2.lean`).

2. **Theorem 2.4 (`main.tex:501–522`, `arXiv:2211.00979`) — full automorphism invariance fails for outer automorphisms**:
   Theorem 2.4 asserts $f_{\phi,\mathcal{B}}(z) = f_{\phi,\tau\mathcal{B}}(z)$ for every $\tau \in \mathrm{Aut}(\mathfrak{g})$ and every finite-dimensional representation $\phi$ of a complex simple Lie algebra $\mathfrak{g}$, arguing that representations are independent of Cartan decomposition. In fact $\phi$ and $\phi \circ \tau$ need not be isomorphic when $\tau$ is an outer automorphism (in which case $\phi \circ \tau$ twists the highest weight by the induced Dynkin diagram symmetry).
   - **Counterexample**: `Papers.arxiv_2211_00979.errata_thm2_4_counterexample` (`Errata.lean`) on $\mathfrak{g} = \mathfrak{sl}_3(\mathbb{C})$ acting on $\mathbb{C}^3$ with the outer automorphism $\tau(X) = -X^T$ (dualizing the standard representation to $\overline{\mathbb{C}^3}$).
   - **Repaired formalization**: `Papers.arxiv_2211_00979.thm2_4_innerAut_eq`, `Papers.arxiv_2211_00979.thm2_4_intLieAlgebra_eq`, `Papers.arxiv_2211_00979.thm2_4_equiv_eq`, and `Papers.arxiv_2211_00979.thm2_4_adjoint_eq` (`Section2.lean`), covering inner automorphisms, $\mathrm{Int}(\mathfrak{g})$, pullback-equivalent representations ($\phi \circ \tau \simeq \phi$), and all automorphisms in the adjoint representation.

3. **Corollary 2.5(i) (`main.tex:527–531`, `arXiv:2211.00979`) — disconnected classical Lie groups**:
   Corollary 2.5(i) asserts $f_{\phi,\mathcal{B}}(z) = f_{\phi,\mathrm{Ad}(x)\mathcal{B}}(z)$ for every $x \in G$ where $G$ is any classical Lie group with complex simple Lie algebra $\mathfrak{g}$. For disconnected classical groups such as $\mathrm{O}(8,\mathbb{C})$, elements $x_0 \in \mathrm{O}(8,\mathbb{C}) \setminus \mathrm{SO}(8,\mathbb{C})$ induce outer automorphisms of $\mathfrak{so}_8(\mathbb{C})$ that swap the two half-spin representations, changing the characteristic polynomial of a half-spin module.
   - **Counterexample**: `Papers.arxiv_2211_00979.errata_cor2_5_i_counterexample` (`Errata.lean`) on $\mathfrak{so}_8(\mathbb{C}) = \mathrm{typeD}(\mathrm{Fin}\ 4, \mathbb{C})$ with orthogonal reflection $x_0$ satisfying $x_0^T J_D x_0 = J_D$ and $\det x_0 = -1$ acting on the half-spin representation `spinPlus`.
   - **Repaired formalization**: `Papers.arxiv_2211_00979.cor2_5_inner_conj`, `Papers.arxiv_2211_00979.cor2_5_group_inner_conj`, `Papers.arxiv_2211_00979.cor2_5_intLieAlgebra_conj`, `Papers.arxiv_2211_00979.slConj_mem_intLieAlgebra`, `Papers.arxiv_2211_00979.cor2_5_sl_conj_std`, `Papers.arxiv_2211_00979.cor2_5_sl_conj`, `Papers.arxiv_2211_00979.cor2_5_sl_conj_of_two_le_card`, `Papers.arxiv_2211_00979.cor2_5_sp_conj`, `Papers.arxiv_2211_00979.cor2_5_so_conj`, `Papers.arxiv_2211_00979.cor2_5_so_conj_of_three_le_card`, `Papers.arxiv_2211_00979.cor2_5_typeD_conj`, and `Papers.arxiv_2211_00979.cor2_5_typeD_conj_of_two_le_card` (`Section2.lean`), backed by `Papers.arxiv_2211_00979.spConj_mem_intLieAlgebra` (`Section2Classical.lean`), `Papers.arxiv_2211_00979.soConj_mem_intLieAlgebra`, and `Papers.arxiv_2211_00979.typeDConj_mem_intLieAlgebra` (`Section2Orthogonal.lean`), establishing invariance under inner conjugation and the connected classical groups $\mathrm{SL}_n(\mathbb{C})$, $\mathrm{Sp}_{2n}(\mathbb{C})$, $\mathrm{SO}_n(\mathbb{C})$, and $\mathrm{SO}(J_D, \mathbb{C})$.

4. **Corollary 2.5(ii) (`main.tex:532–534`, `arXiv:2211.00979`) — Weyl action on root vectors requires normalized Chevalley signs**:
   Corollary 2.5(ii) states that for a root-vector family $\{E_\alpha\}_{\alpha \in \Phi}$ and $a \in W$, defining $a(E_\alpha) = E_{a\alpha}$ extends to a Lie algebra automorphism $\tau_a$ with $f_{\phi,\mathcal{B}}(z) = f_{\phi,\tau_a\mathcal{B}}(z)$. Two obstructions arise: (a) arbitrary $\mathfrak{sl}_2$-normalized root-vector scalings violate bracket compatibility under $E_\alpha \mapsto E_{s\alpha}$, and (b) even for a Chevalley system, Chevalley's Weyl reflection automorphisms carry essential $\pm$ signs ($w_\alpha(E_\beta) = \pm E_{s_\alpha \beta}$); already on $\mathfrak{sl}_2(\mathbb{C})$, $w(e_0) = -f_0 \neq +f_0$.
   - **Counterexamples**: `Papers.arxiv_2211_00979.errata_cor2_5_ii_sl2System_counterexample` ($\mathfrak{sl}_3(\mathbb{C})$ rescaled `IsSl2System`), `Papers.arxiv_2211_00979.errata_cor2_5_ii_chevalley_counterexample` ($\mathfrak{sl}_4(\mathbb{C})$ Chevalley system `IsChevalleySystem`), and `Papers.arxiv_2211_00979.errata_cor2_5_ii_weylAut_sign` ($\mathfrak{sl}_2(\mathbb{C})$ Chevalley reflection sign) (`Errata.lean`).
   - **Repaired formalization**: `Papers.arxiv_2211_00979.cor2_5_weylAut`, `Papers.arxiv_2211_00979.cor2_5_weylAut_chevalley`, `Papers.arxiv_2211_00979.cor2_5_weylGroup_exists_innerAut`, `Papers.arxiv_2211_00979.cor2_5_weylGroup_chevalley_exists_innerAut`, and `Papers.arxiv_2211_00979.cor2_5_weylGroup_invariance` (`Section2.lean`).

5. **Theorem 5.1, Eq. (5.1) (`main.tex:737`, `arXiv:2211.00979`) — $z_0^{2 k_0}$ vs $z_0^{k_0}$**:
   Eq. (5.1) writes $\prod_{i=0}^{3} (z_0^2 - i^2(z_1^2 + z_2 z_3))^{k_i}$, whose $i=0$ factor is $z_0^{2 k_0}$ instead of $z_0^{k_0}$. This gives total degree $2 k_0 + 2(k_1 + k_2 + k_3) \neq \dim\mathfrak{L}$ whenever $k_0 > 0$.
   - **Counterexamples**: `Papers.arxiv_2211_00979.errata_thm5_1_counterexample` and `Papers.arxiv_2211_00979.errata_thm5_1_embedding_counterexample` (`Errata.lean`) on $\mathfrak{L} = \mathfrak{sl}_2(\mathbb{C})$, where $\dim \mathfrak{L} = 3$ and $(k_0, k_1, k_2, k_3) = (1, 0, 1, 0)$, giving paper degree $4 \neq 3$.
   - **Repaired formalization**: `Papers.arxiv_2211_00979.thm5_1_charPoly_ad_of_isSl2Triple` and `Papers.arxiv_2211_00979.thm5_1_charPoly_ad_sl2Triple` (`Section5.lean`).

6. **Theorem 5.4 (`main.tex:773, 787, 791`, `arXiv:2211.00979`) — `Cₙ` long-root multiplicities and proof Cartan omission**:
   - In Eq. (5.2) (`main.tex:773`) and Table 1 (`main.tex:811`), the `Cₙ` long-root formula prints $(k_0, k_1, k_2, k_3) = (2n^2 - 3n + 6, 2n - 4, 1, 0)$, whereas the true multiplicities for $n \ge 3$ (and rank-2 $C_2 \cong B_2$) are $(2n^2 - 3n + 2, 2n - 2, 1, 0)$.
   - In the proof (`main.tex:787, 791`), the root-system pairing counts omit $\dim\mathfrak{h} = n$ in $k_0$, printing $k_0 = 2n^2 - 4n + 6$ (`12` at $n = 3$) for long roots and $k_0 = 2n^2 - 8n + 10$ (`4` at $n = 3$) for short roots (while Eq. (5.3) at `main.tex:777` gives the true short-root formula $k_0 = 2n^2 - 7n + 10$).
   - **Counterexamples**: `Papers.arxiv_2211_00979.errata_thm5_4_table1_Cn_long_counterexample` and `Papers.arxiv_2211_00979.errata_thm5_4_proof_Cn_short_counterexample` (`Errata.lean`) at $n = 3$ ($\dim\mathfrak{sp}_6(\mathbb{C}) = 21$).
   - **Repaired formalization**: `Papers.arxiv_2211_00979.thm5_4_typeC_long`, `Papers.arxiv_2211_00979.thm5_4_typeC_short`, `Papers.arxiv_2211_00979.thm5_4_typeC_two_long`, `Papers.arxiv_2211_00979.thm5_4_typeC_two_short`, `Papers.arxiv_2211_00979.thm5_4_typeC_long_of_hasCartanType`, and `Papers.arxiv_2211_00979.thm5_4_typeC_short_of_hasCartanType` (`Section5.lean`).

7. **Table 1 (`main.tex:805–829`, `arXiv:2211.00979`) — multiplicity entries across 11 of the 13 rows**:
   In Table 1, two rows (`Cₙ` short root at `main.tex:813` and `Dₙ` at `main.tex:815`) match the exact multiplicities; the remaining 11 rows differ from the actual eigenvalues of $\mathrm{ad}\,h_\alpha$ (primarily omitting $\dim\mathfrak{h}$ in $k_0$ for $G_2, F_4, E_6, E_7, E_8$, duplicating the $F_4$ long row for $F_4$ short, and miscomputing $k_0, k_1, k_2$ in $A_n, B_n, C_n\text{ long}, E_6, E_7, E_8$).

   | Row (`main.tex` line) | Printed $(k_0, k_1, k_2, k_3)$ | True $(k_0, k_1, k_2, k_3)$ | Counterexample (`Errata.lean`) |
   | :--- | :--- | :--- | :--- |
   | $A_n$ (`805`, $n \ge 1$) | $(n^2-5n+6,\ 2n-4,\ 1,\ 0)$ | $(n^2-2n+2,\ 2n-2,\ 1,\ 0)$ | `Papers.arxiv_2211_00979.errata_table1_An_counterexample` |
   | $B_n$ long (`807`, $n \ge 2$) | $(2n^2-7n+14,\ 4n-8,\ 1,\ 0)$ | $(2n^2-7n+10,\ 4n-6,\ 1,\ 0)$ | `Papers.arxiv_2211_00979.errata_table1_Bn_long_counterexample` |
   | $B_n$ short (`809`, $n \ge 2$) | $(2n^2-3n-2,\ 0,\ 2n+1,\ 0)$ | $(2n^2-3n+2,\ 0,\ 2n-1,\ 0)$ | `Papers.arxiv_2211_00979.errata_table1_Bn_short_counterexample` |
   | $C_n$ long (`811`, $n \ge 3$) | $(2n^2-3n+6,\ 2n-4,\ 1,\ 0)$ | $(2n^2-3n+2,\ 2n-2,\ 1,\ 0)$ | `Papers.arxiv_2211_00979.errata_thm5_4_table1_Cn_long_counterexample` |
   | $G_2$ long (`817`) | $(2,\ 4,\ 1,\ 0)$ | $(4,\ 4,\ 1,\ 0)$ | `Papers.arxiv_2211_00979.errata_table1_G2_long_counterexample` |
   | $G_2$ short (`819`) | $(2,\ 2,\ 1,\ 2)$ | $(4,\ 2,\ 1,\ 2)$ | `Papers.arxiv_2211_00979.errata_table1_G2_short_counterexample` |
   | $F_4$ long (`821`) | $(18,\ 14,\ 1,\ 0)$ | $(22,\ 14,\ 1,\ 0)$ | `Papers.arxiv_2211_00979.errata_table1_F4_long_counterexample` |
   | $F_4$ short (`823`) | $(18,\ 14,\ 1,\ 0)$ | $(22,\ 8,\ 7,\ 0)$ | `Papers.arxiv_2211_00979.errata_table1_F4_short_counterexample` |
   | $E_6$ (`825`) | $(30,\ 12,\ 9,\ 0)$ | $(36,\ 20,\ 1,\ 0)$ | `Papers.arxiv_2211_00979.errata_table1_E6_counterexample` |
   | $E_7$ (`827`) | $(60,\ 16,\ 17,\ 0)$ | $(67,\ 32,\ 1,\ 0)$ | `Papers.arxiv_2211_00979.errata_table1_E7_counterexample` |
   | $E_8$ (`829`) | $(126,\ 24,\ 33,\ 0)$ | $(134,\ 56,\ 1,\ 0)$ | `Papers.arxiv_2211_00979.errata_table1_E8_counterexample` |

   - **Characteristic-polynomial refutations**: `Papers.arxiv_2211_00979.errata_table1_charPoly_counterexample` (`Errata.lean`) refutes the $\mathfrak{sl}_2$-restricted adjoint characteristic polynomials for all 11 rows above on `TauCeti.DynkinType.lieAlgebraBaseChange`.
   - **Repaired formalizations**: `Papers.arxiv_2211_00979.table1_typeA` through `Papers.arxiv_2211_00979.table1_typeE8` (`Papers.arxiv_2211_00979.thm5_4_typeC_long`, `thm5_4_typeC_short`, `thm5_4_typeC_two_long`, `thm5_4_typeC_two_short`, `thm5_4_typeC_long_of_hasCartanType`, and `thm5_4_typeC_short_of_hasCartanType` for $C_n$, `Section5.lean`) and their concrete realizations `Papers.arxiv_2211_00979.table1_lieAlgebraBaseChange_*` including `table1_lieAlgebraBaseChange_C_two_long` and `table1_lieAlgebraBaseChange_C_two_short` (`Section5Witnesses.lean`).

## Module Map

### Paper Formalization (`Papers.arxiv_2211_00979`)

- [`Section2Classical.lean`](Papers/arxiv_2211_00979/Section2Classical.lean): symplectic conjugation `spConj` of `Matrix.symplecticGroup l ℂ` on `sp l ℂ`, `spConj_mem_intLieAlgebra`, Killing nondegeneracy `isKilling_sp` and `isKilling_so`, and shared exponential/inner-automorphism helpers.
- [`Section2Orthogonal.lean`](Papers/arxiv_2211_00979/Section2Orthogonal.lean): orthogonal conjugations `soConj` of `Matrix.specialOrthogonalGroup n ℂ` on `so n ℂ` and `typeDConj` of `SO(J_D, ℂ)` on `typeD l ℂ`, `soConj_mem_intLieAlgebra`, `typeDConj_mem_intLieAlgebra`, and Killing nondegeneracy `isKilling_typeD`.
- [`Section2.lean`](Papers/arxiv_2211_00979/Section2.lean): Section 2 (`def2_1_*`, canonical Cartan–Weyl basis `cartanWeylBasis`, `exists_cartanWeylBasis`, and `canonicalCharPoly`, `thm2_2_*`, repaired `cor2_3_*` with `D⁻¹`, repaired `thm2_4_*` for inner/`Int g`/pullback-equivalent/adjoint actions, and `cor2_5_*` for inner conjugation, classical `SL(n, ℂ)`, `Sp(2n, ℂ)`, `SO(n, ℂ)`, and `SO(J_D, ℂ)` actions, and Chevalley's `TauCeti.weylAut`).
- [`Section3_4.lean`](Papers/arxiv_2211_00979/Section3_4.lean): Sections 3–4 (`def3_1_*` Cartan linearization, `exists_extendedBasis_of_cartan`, `def3_1_linearization_eq_restrict_canonical`, sets $\mathbf{CP}_{\mathfrak{g}}, \widetilde{\mathbf{CP}_{\mathfrak{g}}}$, `prop3_2_restrictionMap_bijective`, `prop3_2_canonical_restrictionMap_bijective`, `prop3_2_complete_decomposition`, `thm3_3_*` representation reconstruction, `resolutionMul`, `prop4_2_resolutionMul_eq_tensorProduct`, `instCommMonoidLinearizedCharPolySet`, `thm4_4_*` monoid structure and isomorphism including `canonicalRestrictionMulEquiv`, plus `sl (Fin 2) ℂ` witnesses).
- [`Section5RootSystem.lean`](Papers/arxiv_2211_00979/Section5RootSystem.lean): Remark 5.3 (`rem5_3_typeC_rootSystem_realization`, explicit $\mathbb{R}^n$ realization of `typeCSimplyConnectedRootDatum n` for all $n \in \mathbb{N}$).
- [`Section5.lean`](Papers/arxiv_2211_00979/Section5.lean): Section 5 (repaired `thm5_1_charPoly_ad_of_isSl2Triple`, `thm5_1_toLieHom_injective`, and `thm5_1_charPoly_ad_sl2Triple` with $z_0^{k_0}$, `rem5_2_*` including same-length Weyl transitivity and simple long/short reduction, repaired `thm5_4_typeC_*` covering `C₁`, `C₂ ≅ B₂`, and `Cₙ` (`3 ≤ n`), and all 13 repaired rows of Table 1 via `TauCeti.DynkinType.pairingMult`).
- [`Section5Witnesses.lean`](Papers/arxiv_2211_00979/Section5Witnesses.lean): concrete `TauCeti.DynkinType.lieAlgebraBaseChange` non-vacuity instantiations (`lieAlgebraBaseChange_isSimple`, `lieAlgebraBaseChange_classifiedDynkinType_eq`, and `table1_lieAlgebraBaseChange_A` through `table1_lieAlgebraBaseChange_E8`, including `table1_lieAlgebraBaseChange_C_two_long` and `table1_lieAlgebraBaseChange_C_two_short`) for every valid Dynkin type.
- [`Section6.lean`](Papers/arxiv_2211_00979/Section6.lean): Section 6 (`IsSpectralMatrix`/`spectralMatrix`, `thm6_2_rank_spectralMatrix_of_eq_sup_rootSpace`, `thm6_2_rank_spectralMatrix_of_eq_sup_span_rootVectors`, and `thm6_2_*` Borel spectral-matrix rank $\dim\mathfrak{h}$, `rem6_3_*` nilradical quotient $\dim(\mathfrak{b}/\mathrm{Nil}(\mathfrak{b}))$, `thm6_4_*` including universe-polymorphic `thm6_4_isBorelSubalgebra_iff_forall_splitsLinear_univ`, and witnesses on `typeD (Fin 4) ℂ` and `sl (Fin 2) ℂ`).
- [`Errata.lean`](Papers/arxiv_2211_00979/Errata.lean): compiling genuine-carrier counterexamples (`errata_cor2_3_counterexample`, `errata_thm2_4_counterexample`, `errata_cor2_5_i_counterexample`, `errata_cor2_5_ii_*`, `errata_thm5_1_counterexample`, `errata_thm5_1_embedding_counterexample`, `errata_thm5_4_*`, `errata_table1_*`, and `errata_table1_charPoly_counterexample`).

### Supporting Reusable Infrastructure (`PaperLib.Algebra.LieCharPoly.*`)

- `PaperLib.Algebra.LieCharPoly.Basic`: multivariable characteristic polynomial of finite-dimensional Lie modules, change-of-basis transformation law, and projective spectrum.
- `PaperLib.Algebra.LieCharPoly.LinearFactors`: multivariable linear-factor products, weight polynomials, resolution multiplication, uniqueness of linear factorizations, and `SplitsLinear`.
- `PaperLib.Algebra.LieCharPoly.SolvableSplitting`: Cartan subalgebra splitting and Hu–Zhang linear factorization for solvable Lie modules over algebraically closed fields.
- `PaperLib.Algebra.LieCharPoly.Sl2CharPoly`: characteristic polynomial formula for finite-dimensional $\mathfrak{sl}_2$-representations.
- `PaperLib.Algebra.LieCharPoly.Solvable`: solvable Lie-algebra linear-splitting criterion (`IsFaithful` / adjoint / universal).
- `PaperLib.Algebra.LieCharPoly.HighestWeightCharacters`: formal characters, Weyl's theorem, and highest-weight reconstruction for semisimple/simple Lie modules.
- `PaperLib.Algebra.LieCharPoly.Characters`: Cartan restriction bijectivity and uniqueness of modules from characteristic polynomials.
- `PaperLib.Algebra.LieCharPoly.BorelSpectral`: spectral matrices, nilradical identification and rank for Borel subalgebras, and parabolic-vs-Borel characterization.
- `PaperLib.Algebra.LieCharPoly.DynkinRootMultiplicities`: root-pairing multiplicities `(k₀, k₁, k₂, k₃)` across every valid `TauCeti.DynkinType`.
