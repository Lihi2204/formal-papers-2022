# Formalization of *Bohr sets in sumsets II: countable abelian groups* (`arXiv:2207.04150v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of John T. Griesmer, Anh N. Le, and Thái Hoàng Lê, *Bohr sets in sumsets II: countable abelian groups* (`arXiv:2207.04150v3`, DOI `10.1017/fms.2023.49`, Forum of Mathematics, Sigma; source in `main.tex`).

## Overview & Scope

All compiled definitions, lemmas, propositions, theorems, corollaries, remarks, and open questions of `arXiv:2207.04150v3` are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorem axioms:

- **Theorem A (Bogolyubov)** & quantitative countable abelian version: `Papers.arxiv_2207_04150.bogolyubov_int`, `Papers.arxiv_2207_04150.bogolyubov_countable` (`Background.lean`).
- **Theorem B (Bergelson–Ruzsa)** & necessity of $s_1 + s_2 + s_3 = 0$: `Papers.arxiv_2207_04150.th_br`, `Papers.arxiv_2207_04150.not_containsBohrSet_of_sum_ne_zero_int` (`DensitySumsets.lean`).
- **Theorem C (i)–(ii) (Le–Lê)**: `Papers.arxiv_2207_04150.th_ll_part_i`, `Papers.arxiv_2207_04150.exists_forall_finiteIndex_containsBohrSet_sub_add_image`, `Papers.arxiv_2207_04150.th_ll_part_ii` (`PartitionSumsets.lean`).
- **Theorem D (i)–(ii) (Le–Lê)**: `Papers.arxiv_2207_04150.th_ll_compact_density`, `Papers.arxiv_2207_04150.th_ll_compact_partition` (`DensitySumsets.lean`).
- **Theorem 1.2** & automorphism remark: `Papers.arxiv_2207_04150.th_main_density`, `Papers.arxiv_2207_04150.th_main_density_of_isEquiv` (`DensitySumsets.lean`).
- **Theorem 1.4** (valid for all discrete abelian groups without countability) & partition-regularity, automorphism, and non-finite-index remarks: `Papers.arxiv_2207_04150.th_main_partition`, `Papers.arxiv_2207_04150.th_main_partition_rado`, `Papers.arxiv_2207_04150.th_main_partition_of_isEquiv_left`, `Papers.arxiv_2207_04150.th_main_partition_of_isEquiv_right`, `Papers.arxiv_2207_04150.not_th_main_partition_without_finiteIndex_second` (`PartitionSumsets.lean`).
- **Corollary 1.6 (i)–(ii)**: `Papers.arxiv_2207_04150.cor_numberfields_i`, `Papers.arxiv_2207_04150.cor_numberfields_ii` (`NumberFields.lean`).
- **Theorem 1.7** & compact counterpart Proposition 10.1: `Papers.arxiv_2207_04150.thm_B_add_C_add_Ai_discrete`, `Papers.arxiv_2207_04150.thm_B_add_C_add_Ai_discrete_quant`, `Papers.arxiv_2207_04150.thm_B_add_C_add_Ai_compact` (`ThirdCorrespondence.lean`).
- **Three Correspondence Principles**:
  1. First Correspondence Principle (Propositions 6.1 and 6.2): `Papers.arxiv_2207_04150.lem_support_bohr_countable`, `Papers.arxiv_2207_04150.lem_correspondence_funny` (`DensitySumsets.lean`).
  2. Second Correspondence Principle (Proposition 7.1 and Claim 7.2): counterexample `Papers.arxiv_2207_04150.prop_correspondence_principle_bohr_counterexample` and sharp repairs `Papers.arxiv_2207_04150.claim_decomp_phi_repaired`, `Papers.arxiv_2207_04150.prop_correspondence_principle_bohr_repaired` (`SecondCorrespondence.lean`).
  3. Third Correspondence Principle (Lemmas 9.2, 9.4, 9.5, and Proposition 9.6): `Papers.arxiv_2207_04150.lem_PWBohrSumsets`, `Papers.arxiv_2207_04150.lem_PrecConvolution`, `Papers.arxiv_2207_04150.lem_D_A_counterexample`, `Papers.arxiv_2207_04150.lem_D_A_repaired`, `Papers.arxiv_2207_04150.prop_B_add_C_sub_A` (`ThirdCorrespondence.lean`).
- **Open Questions & Conjectures (Question 1.1 and Section 11)**: defined as `Prop` predicates in `Papers/arxiv_2207_04150/OpenQuestions.lean` (re-exporting `TopologicalAddGroup.KatznelsonRuzsaQuestion`, `TopologicalAddGroup.BohrEndomorphismDensityConjecture`, `TopologicalAddGroup.BohrEndomorphismPartitionConjecture`, and related questions from `PaperLib.Combinatorics.BohrRank.SumsetConjectures`, and directly stating Questions 11.1 (partition), 11.2, and 11.4) along with partial reductions and base cases.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Question 1.1 and all open problems and conjectures in Section 11 (Conjecture 11.5, Conjecture 11.6, the optimal-bounds and syndetic-summand questions, and the noncommuting/multi-term endomorphism questions) are formalized purely as `Prop` definitions (`Papers.arxiv_2207_04150.katznelsonRuzsaQuestion`, `Papers.arxiv_2207_04150.bohrEndomorphismDensityConjecture`, `Papers.arxiv_2207_04150.bohrEndomorphismPartitionConjecture`, etc.), never assumed as axioms.

## Formalization Notes

Four localized intermediate statements in `main.tex` (`arXiv:2207.04150v3`) require minor technical adjustments relative to their literal wording; in each case we formalize both a concrete counterexample to the literal statement and the sharp adjusted statement used by the downstream main theorems. All main theorems (Theorem 1.2, Theorem 1.4, Corollary 1.6, and Theorem 1.7) hold verbatim.

1. **Lemma 2.3 (`main.tex:821–824`, `arXiv:2207.04150v3`)**: The literal wording asserts that for an endomorphism $\phi : G \to G$ with $[G : \phi(G)] < \infty$ and a $\mathrm{Bohr}\text{-}(k, \eta)$ set $B \subset G$, the image $\phi(B)$ *is* a $\mathrm{Bohr}\text{-}(k', \eta')$ set. In general, $\phi(B)$ *contains* a $\mathrm{Bohr}\text{-}(k', \eta')$ set rather than coinciding with one. On $G = \mathbb{Z}/12\mathbb{Z}$ with $\phi(x) = 2x$ and the $\mathrm{Bohr}\text{-}(2, 3/2)$ set $B = \{0, 2, 3, 9, 10\}$ cut out by $\chi_1, \chi_5$, the image $\phi(B) = \{0, 4, 6, 8\}$ is not a Bohr set (`Papers.arxiv_2207_04150.not_isBohrSet_image_finiteIndex_zmod_twelve` in `Background.lean`). The sharp statement that $\phi(B)$ contains a $\mathrm{Bohr}\text{-}(k', \sqrt{2})$ set with $k'$ depending only on $k, \eta, [G : \phi(G)]$ is proved in `Papers.arxiv_2207_04150.containsBohrSetOfRank_image_of_finiteIndex_discrete` (`Background.lean`) and suffices for all downstream applications.
2. **Claim 7.2 and Proposition 7.1 (`main.tex:1631–1690`, `arXiv:2207.04150v3`)**: Passing from mean convolution $1_B *_\lambda 1_{-B}$ to convolution on $bG$ reverses the sign of the summation variable in the second factor, replacing $\lambda$ by its inversion-conjugate mean $\tilde{\lambda}(h) := \lambda(s \mapsto h(-s))$ (`TauCeti.Mean.invConj`). Because an extremal invariant mean $\lambda$ on an infinite discrete abelian group need not satisfy $\tilde{\lambda} = \lambda$, the literal inclusion $\tau^{-1}(\operatorname{supp}(\rho_A^\nu * \rho_B^\lambda * \rho_{-B}^\lambda)) \subset A + B - B$ fails on $G = \mathbb{Z}$ with $P = \{n > 0 : n \equiv 1 \pmod 3\}$, $A = P$, $B = P \cup (-P)$, and an extremal invariant mean supported on $\mathbb{N}_{>0}$ (`Papers.arxiv_2207_04150.prop_correspondence_principle_bohr_counterexample` in `SecondCorrespondence.lean`). The sharp formulations with $\rho_{-B}^{\tilde{\lambda}}$ are proved in `Papers.arxiv_2207_04150.claim_decomp_phi_repaired` and `Papers.arxiv_2207_04150.prop_correspondence_principle_bohr_repaired` (`SecondCorrespondence.lean`), and the sign aligns with $\rho_{-\phi_2(A)}^{\tilde{\nu}_2}(z) = \rho_{\phi_2(A)}^{\nu_2}(-z)$ a.e. in Section 8 so that Theorem 1.4 holds verbatim.
3. **Lemma 8.4 (`main.tex:1963–2010`, `arXiv:2207.04150v3`)**: For a finite-index subgroup $H \le G$, dense homomorphism $\tau : G \to K$, $K_H = \overline{\tau(H)}$, invariant mean $\mu$ on $H$, and its canonical extension $\nu$ to $G$, the normalized Haar measures satisfy $m_K|_{K_H} = [K : K_H]^{-1}\,m_{K_H}$, so $\rho_B^\nu = ([K : K_H] / [G : H])\,\rho_B^\mu$ a.e. on $K_H$ rather than $\rho_B^\nu = \rho_B^\mu$ unless $[K : K_H] = [G : H]$. On $G = \mathbb{Z}$, $H = 2\mathbb{Z}$, $K = \mathbb{Z}/3\mathbb{Z}$, and $\tau(n) = n \bmod 3$, $[K : K_H] = 1 \neq 2 = [G : H]$ gives $\rho_H^\nu \equiv 1/2 \neq 1 \equiv \rho_H^\mu$ (`Papers.arxiv_2207_04150.lem_H_G_nu_mu_counterexample` in `PartitionSumsets.lean`). The exact scaling law is proved in `Papers.arxiv_2207_04150.lem_H_G_nu_mu_repaired`, and for $K = bG$ (`Papers.arxiv_2207_04150.lem_H_G_nu_mu_bohr`) $[bG : \overline{\tau(H)}] = [G : H]$ holds automatically, yielding $\rho_B^\nu = \rho_B^\mu$ a.e. as required for Theorem 1.4.
4. **Lemma 9.5 (`main.tex:2386–2419`, `arXiv:2207.04150v3`)**: Expanding $((h \circ \tau) *_\lambda 1_A)(g) = \lambda(s \mapsto h(\tau(s))\,1_A(g - s))$ reflects the argument of $1_A$, so the density factor is governed by the inversion-conjugate mean $\tilde{\lambda}$ rather than $\lambda$. On $G = \mathbb{Z}$, $K = \mathbb{Z}/2\mathbb{Z}$, $h \equiv 1$, $A = \mathbb{N}_{>0}$, and an invariant mean $\lambda$ with $\lambda(1_{\mathbb{N}_{>0}}) = 1$, $((h \circ \tau) *_\lambda 1_A)(0) = 0 \neq 1 = (h * \rho_A^\lambda)(\tau(0))$ (`Papers.arxiv_2207_04150.lem_D_A_counterexample` in `ThirdCorrespondence.lean`). The exact identities $((h \circ \tau) *_\lambda 1_A)(g) = (h * \rho_A^{\tilde{\lambda}})(\tau(g))$ (`Papers.arxiv_2207_04150.lem_D_A_repaired`) and $(1_A *_\lambda (h \circ \tau))(g) = (h * \rho_A^\lambda)(\tau(g))$ (`Papers.arxiv_2207_04150.lem_D_A_swapped`) supply Proposition 9.6 (`Papers.arxiv_2207_04150.prop_B_add_C_sub_A`) and Theorem 1.7 (`Papers.arxiv_2207_04150.thm_B_add_C_add_Ai_discrete`) verbatim.

## Module Structure

- [`Papers/arxiv_2207_04150.lean`](Papers/arxiv_2207_04150/): Umbrella module re-exporting all formalization files.
- [`Papers/arxiv_2207_04150/FolnerMean.lean`](Papers/arxiv_2207_04150/FolnerMean.lean): Additive Følner sequences, upper Banach density, uniform Cesàro limits, invariant-mean duality, and finite embeddability (`§§1.2, 2.1–2.5, 4, 9`).
- [`Papers/arxiv_2207_04150/FurstenbergShift.lean`](Papers/arxiv_2207_04150/FurstenbergShift.lean): Compact metrizable symbolic shift systems, Griesmer's return-time finite embeddability lemma, and Furstenberg's correspondence principle (`§§6, 9`).
- [`Papers/arxiv_2207_04150/Background.lean`](Papers/arxiv_2207_04150/Background.lean): Extremal invariant-mean Fubini factorization (`§2.5`), quantitative Bogolyubov (`§1.1`), Bohr-set preimages/images and Lemma 2.3 note (`§2.7`), and dense group rotations (`§3`).
- [`Papers/arxiv_2207_04150/RadonNikodym.lean`](Papers/arxiv_2207_04150/RadonNikodym.lean): Radon–Nikodym densities $\rho_f^\nu$ on compact closures and character-annihilator pushforward bounds (`§4`).
- [`Papers/arxiv_2207_04150/FirstCorrespondence.lean`](Papers/arxiv_2207_04150/FirstCorrespondence.lean): Well-distribution, Kronecker triple averages (Lemma 5.1), and reduction to compact group integrals (Proposition 5.2, `§§2.4, 5`).
- [`Papers/arxiv_2207_04150/SecondCorrespondence.lean`](Papers/arxiv_2207_04150/SecondCorrespondence.lean): Second Correspondence Principle (Proposition 7.1 and Claim 7.2) with inversion-conjugate counterexample and repair (`§7`).
- [`Papers/arxiv_2207_04150/ThirdCorrespondence.lean`](Papers/arxiv_2207_04150/ThirdCorrespondence.lean) (`§§9–10`):
  - Third Correspondence Principle (Lemmas 9.2, 9.4, 9.5, and Proposition 9.6) with Lemma 9.5 counterexample and repair.
  - Proposition 10.1 (compact counterpart) and Theorem 1.7.
- [`Papers/arxiv_2207_04150/DensitySumsets.lean`](Papers/arxiv_2207_04150/DensitySumsets.lean) (`§§1.1–1.3, 6`):
  - Theorem D (compact density and partition results).
  - First Correspondence Principle (Propositions 6.1 and 6.2).
  - Theorem 1.2 and Theorem B (Bergelson–Ruzsa).
- [`Papers/arxiv_2207_04150/PartitionSumsets.lean`](Papers/arxiv_2207_04150/PartitionSumsets.lean) (`§§1.1, 1.3, 8`):
  - Finite-index subgroup mean extensions and Lemma 8.4 scaling note (`§8`).
  - Theorem 1.4 and Theorem C (i)–(ii).
- [`Papers/arxiv_2207_04150/NumberFields.lean`](Papers/arxiv_2207_04150/NumberFields.lean): Algebraic number field rings of integers corollaries (Corollary 1.6 (i)–(ii), `§1.3`).
- [`Papers/arxiv_2207_04150/OpenQuestions.lean`](Papers/arxiv_2207_04150/OpenQuestions.lean): Question 1.1 and Section 11 open problems, conjectures, and partial finite-index reductions (`§§1.1, 11`).
- Reusable library modules in `PaperLib/`:
  - `PaperLib/Combinatorics/BohrRank/{Basic,BohrRegularity,BrauerCombinatorics,CompactBrauer,CompactConvolution,CompactRoth,CompactSumsets,SumsetConjectures,TrilinearUniformity}.lean`
  - `PaperLib/Dynamics/Ergodic/{AbelianKronecker,SpatialKroneckerFactor}.lean`
  - `PaperLib/GroupTheory/Amenable/{CompactDensity,MeanConvolution,PositiveDefiniteDecomp,SubgroupDensity}.lean`
  - `PaperLib/Topology/Algebra/Group/{BohrCompactification,DenseGroupRotation}.lean`

## Source & Attribution

- **Title**: *Bohr sets in sumsets II: countable abelian groups*
- **Author(s)**: John T. Griesmer, Anh N. Le, Thái Hoàng Lê
- **Copyright**: Copyright © 2023 John T. Griesmer, Anh N. Le, Thái Hoàng Lê (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.04150 (`arXiv:2207.04150v3`); DOI: https://doi.org/10.1017/fms.2023.49; Forum of Mathematics, Sigma
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
