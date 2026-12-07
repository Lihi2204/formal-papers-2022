# Bispectrality of $AG_2$ Calogero–Moser–Sutherland system (`arXiv:2204.03677v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Misha Feigin and Martin Vrabec, *"Bispectrality of $AG_2$ Calogero–Moser–Sutherland system"* (`arXiv:2204.03677v1`, [https://arxiv.org/abs/2204.03677](https://arxiv.org/abs/2204.03677), DOI: [https://doi.org/10.1007/s11040-022-09440-7](https://doi.org/10.1007/s11040-022-09440-7)).

All declarations in this formalization live inside `namespace Papers.arxiv_2204_03677` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

Three typographical, arithmetic, or boundary-domain discrepancies in the compiled source `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`) are documented below with both the repaired statements and explicit counterexamples to the literal printed expressions:

1. **Section 2 regularity-locus hypotheses on Baker–Akhiezer leading and subleading terms (`AG2RationalBispectrality.tex:299-301, 344-346, 353-356, 380-387`, `arXiv:2204.03677v1`):**
   Lemmas 2.5 and 2.6, Proposition 1, and Lemma 2.9 are stated for arbitrary $(z, x \in \mathbb{C}^n)$, whereas their proofs divide by $\sinh\langle\gamma, x\rangle$ and express $P_1(z, x) / P_0(z, x)$ in terms of $\coth\langle\gamma, x\rangle$, which has poles along the root hyperplanes $\sinh\langle\gamma, x\rangle = 0$. At $x = 0$, $P(z) = 1$ satisfies the quasi-invariance conditions with $P_0 = 1$ (not divisible by $\langle\alpha, z\rangle^{m_\alpha + m_{2\alpha}}$), and $P_c(z) = z_1^2 + c z_2$ satisfies `IsBakerAkhiezerAt` for the rank-1 configuration $R_+ = \{e_1\}$ ($m = 2$) with arbitrary subleading component $c z_2$.
   - Repaired statements on off-hyperplane parameters `hsinh1 : Complex.sinh (bilinPair α x) ≠ 0`, `hsinh2`, and `hx : x ∈ cfg.regularLocus`: `Papers.arxiv_2204_03677.dotLinearForm_pow_dvd_homogeneousComponent`, `Papers.arxiv_2204_03677.topHomogeneous_dvd_homogeneousComponent`, `Papers.arxiv_2204_03677.IsBakerAkhiezerAt.eq`, `Papers.arxiv_2204_03677.IsBakerAkhiezer.eq_on_regularLocus` (`BakerAkhiezerAxioms.lean`), and `Papers.arxiv_2204_03677.subleadingHomogeneous_eq_of_isBakerAkhiezerAt`, `Papers.arxiv_2204_03677.eval_subleading_div_topHomogeneous_of_isBakerAkhiezerAt` (`SubleadingCoefficient.lean`).
   - Counterexamples at $x = 0$: `Papers.arxiv_2204_03677.not_dotLinearForm_dvd_at_zero`, `Papers.arxiv_2204_03677.not_topHomogeneous_dvd_at_zero` (`BakerAkhiezerAxioms.lean`), and `Papers.arxiv_2204_03677.exists_subleading_nonunique_at_zero` (`SubleadingCoefficient.lean`).

2. **Section 4 limiting factor (`AG2RationalBispectrality.tex:881, 891`, `arXiv:2204.03677v1`):**
   The proposition states $\lim_{\omega \to 0} \frac{\mathcal{D}_1}{72\omega^2} = \Delta - \sum_{\gamma \in \{\widetilde{\beta}_i, \widetilde{\alpha}_i : i = 1, 2, 3\}} \frac{2(m_\gamma + m_{2\gamma})}{\langle \gamma, z \rangle} \partial_\gamma$, asserting in the proof that $12 \sum_{j=1}^3 \partial_{\widetilde{\beta}_j}^2 + 4 \sum_{j=1}^3 \partial_{\widetilde{\alpha}_j}^2 = 72 \Delta$. In fact $\sum_{j=1}^3 \partial_{\widetilde{\beta}_j}^2 = \frac{3}{2}\Delta$ and $\sum_{j=1}^3 \partial_{\widetilde{\alpha}_j}^2 = \frac{9}{2}\Delta$, so the second-order sum equals $12(\frac{3}{2}\Delta) + 4(\frac{9}{2}\Delta) = 36\Delta$ (matching the first-order term $-72(3m+1)\partial_{\widetilde{\beta}_1} / 36 = -2(m_{\beta_1}+m_{2\beta_1})\partial_{\widetilde{\beta}_1}$).
   - Repaired limit ($36\omega^2$): `Papers.arxiv_2204_03677.tendsto_applyEntire_ag2FirstDualOp_div` (`FirstDualLimit.lean`).
   - Literal $72\omega^2$ limit ($\frac{1}{2}$ of the CMS limit): `Papers.arxiv_2204_03677.tendsto_applyEntire_ag2FirstDualOp_div_72` (`FirstDualLimit.lean`).
   - Counterexample at $z = (1, 1)$ on $p(z) = z_1^2 + z_2^2$ ($m \ge 1$): `Papers.arxiv_2204_03677.firstDualLimit_72_counterexample` (`FirstDualLimit.lean`).

3. **Sections 5 & 6 seed polynomial $Q(z)$ (`AG2RationalBispectrality.tex:986, 1000, 1225`, `arXiv:2204.03677v1`):**
   The printed seed polynomial $Q(z) = \prod_{\gamma \in G_{2,+}} \prod_{s \in A_\gamma} (\langle \gamma, z \rangle^2 - s^2 \gamma^2)$ omits the square on $\gamma^2 = \langle \gamma, \gamma \rangle$. Because $\langle \gamma, z \pm s\gamma \rangle = \pm s \langle \gamma, \gamma \rangle$ along $\langle \gamma, z \rangle = 0$, quasi-invariance requires the factors $(\langle \gamma, z \rangle^2 - (s \langle \gamma, \gamma \rangle)^2)$.
   - Repaired seed polynomial and quasi-invariance: `Papers.arxiv_2204_03677.ag2SeedPoly` and `Papers.arxiv_2204_03677.eval_ag2SeedPoly_mul_exp_mem` (`ChalykhSeed.lean`).
   - Counterexample showing the literal expression fails quasi-invariance along $\langle \alpha_1, z \rangle = 0$ at $\omega = 1$, $z = 0$, $s = 1$, $x = (0, 1)$ for all $m \ge 1$: `Papers.arxiv_2204_03677.ag2SeedPolyTeX` and `Papers.arxiv_2204_03677.ag2SeedPolyTeX_mul_exp_notMem_ag2QuasiInvariantSubring` (`ChalykhSeed.lean`).

## Modules and Source Correspondence

Root umbrella module: `Papers/arxiv_2204_03677.lean` (`Papers.arxiv_2204_03677`).

### Sections 1–2: Generalized CMS Hamiltonian, $AG_2$ Configuration, and Modified Baker–Akhiezer Functions
- `Defs.lean`: complex-bilinear inner product `bilinPair`, coroots `coroot`, reflections `orthoReflect`, affine hyperplane divisibility, analytic hyperplane division `hypDiv`, non-isotropic configurations `RootConfig`, quasi-invariant rings `quasiInvariantPolySubring` and `quasiInvariantAnalyticSubring`, and Definition (`def: BA modified`, L194) via `IsBakerAkhiezerAt` and `IsBakerAkhiezer`.
- `AG2Config.lean`: $AG_2$ root/vector configuration (`ag2Alpha`, `ag2Beta`, `g2PosRoots`, `a2PosRoots`, `ag2PosRoots`, `ag2Config`), multiplicities `ag2Mult`, coupling constants `ag2Config_couplingConst_*`, quasi-invariant ring `ag2QuasiInvariantSubring`, and $(A, B)$ coordinate automorphism `abCoordAlgEquiv`.
- `BakerAkhiezerAxioms.lean`:
  - Lemma (`lemma: alt axiomatics one-dim - additional lemma`, L228): `even_at_iff_shift_even_of_symmDiff1D_eq_mul`.
  - Lemma (`lemma: alt axiomatics one-dim`, L236): `isAltQuasiInvariant1D_iff_forall_even`.
  - Lemma (`lemma: alt axiomatics abstract`, L207): `isQuasiInvariant_singleton_iff_isAltQuasiInvariant`, `isQuasiInvariant_iff_forall_isAltQuasiInvariant`.
  - Lemma (`lemma: h.o.t. of BA modified ax`, L299): `dotLinearForm_pow_dvd_homogeneousComponent`.
  - Lemma (`lemma: h.o.t. of BA for AG2`, L344): `topHomogeneous_dvd_homogeneousComponent`.
  - Proposition (`prop: uniqueness of BA function for AG2`, L353): `IsBakerAkhiezerAt.eq`, `IsBakerAkhiezer.eq_on_regularLocus`, and dense-locus extension `exists_isBakerAkhiezer_of_dense`.
- `SubleadingCoefficient.lean`: Lemma (`lemma: n.h.o.t. of BA modified`, L380) via `eval_subleading_div_topHomogeneous_of_isBakerAkhiezerAt` and `eval_bakerAkhiezerPoly_subleading_div_topHomogeneous`.
- `HolomorphicPDO.lean`, `PDOActionPoly.lean`, `DifferentialOperators.lean`: Theorem (`thm: ring of differential operators for AG2`, L372) via `bakerAkhiezerDiffOp`, `bakerAkhiezerDiffOp_apply_bakerAkhiezer`, `order_bakerAkhiezerDiffOp_sub_constCoeffPDO_lt`, and `commute_bakerAkhiezerDiffOp`.
- `CMSHamiltonian.lean`: Proposition (`prop: Lz2 relates to generalised H`, L515) via `cmsOperator`, `bakerAkhiezerDiffOp_normSq`, `cmsOperator_apply_bakerAkhiezer`, `commute_cmsOperator_bakerAkhiezerDiffOp`, and rank-one witness `exists_rankOne_bakerAkhiezer_cms`.

### Section 3: Generalized Macdonald–Ruijsenaars Operators
- `RatFuncHyperplane.lean`, `RationalShiftOp.lean`, `WeylSingularitySet.lean`, `MacdonaldRuijsenaars.lean`:
  - Lemma (`lemma: symmetry of S_tau`, L574): `mem_singularitySet_weylGroup_iff` (`WeylSingularitySet.lean`).
  - Theorem (`thm: sufficient conditions for ring preservation`, L594): `hasEntireApplication_diffOp_of_residueCond`, `applyEntire_diffOp_shift_eq_of_offAxiomatics`, and `applyEntire_diffOp_mem_quasiInvariantAnalyticSubring` (`MacdonaldRuijsenaars.lean`).
  - Lemma (`lemma: symmetry of the residues`, L686): `hyperplaneResidue_add_weylGroup`, `hyperplaneResidue_add_weylGroup_eq_zero`.
  - Corollary (`cor: symmetry of the residues`, L698): `satisfiesResidueCondAt_weylGroup`, `isNonSingularAtHyperplane_weylGroup`.
  - Lemma (`lemma: symmetry in the off-axiomatics`, L707): `satisfiesOffAxiomatics_weylGroup`.
  - Remark (`rem: symmetry in the off-axiomatics`, L723): `satisfiesOffAxiomaticsAt_weylGroup_iff_of_fix`.

### Sections 4–6: First and Second Dual Difference Operators, Chalykh Constructions, and Bispectrality
- `AG2WeylGroup.lean`, `RatListHelpers.lean`, `ShiftOpFaithfulness.lean`: $G_2$ Weyl group, rational factor helpers, and faithfulness `ext_of_applyEntire_bakerAkhiezer_eq`.
- `FirstDualDefs.lean`, `FirstDualSingularity.lean`, `FirstDualResidues.lean`, `FirstDualOperator.lean`, `FirstDualLimit.lean`:
  - Lemma (`lemma: G2 symmetry of another D`, L771): `satisfiesSymmetryCond_ag2FirstCoeff`.
  - Theorem (`thm: another operator for AG2 preserves the ring`, L792): `hasEntireApplication_ag2FirstDualOp`, `applyEntire_ag2FirstDualOp_mem_ag2QuasiInvariantSubring`.
  - Limiting Proposition (L878): `tendsto_applyEntire_ag2FirstDualOp_div`, `tendsto_applyEntire_ag2FirstDualOp_div_72`, `firstDualLimit_72_counterexample`.
- `SecondDualDefs.lean`, `SecondDualSingularity.lean`, `SecondDualResidues.lean`, `SecondDualOperator.lean`:
  - Lemma (`lemma: G2 symmetry of D`, L1124): `satisfiesSymmetryCond_ag2SecondCoeff`.
  - Theorem (`secondDpreserves`, L1136): `hasEntireApplication_ag2SecondDualOp`, `applyEntire_ag2SecondDualOp_mem_ag2QuasiInvariantSubring`.
- `ChalykhSeed.lean`, `ChalykhIteration.lean`, `AG2BakerAkhiezer.lean`:
  - Lemma (`lemma: another a_tau expanded`, L916): `exists_ag2FirstCoeff_expanded`.
  - Lemma (`lemma: one application of another D`, L935): `chalykh_one_step`.
  - Theorem (`thm: another construction of BA for AG2`, L974): `chalykh_M_step_firstDualOp`, `chalykh_eigenfunction_firstDualOp`, `ag2FirstBAFormula`, `ag2FirstBA`, `isBakerAkhiezer_ag2FirstBA`, `ag2FirstBA_eigenfunction`.
  - Section 2 Existence Theorem (L526) and Uniqueness Proposition (`prop: uniqueness of BA function for AG2`, L353): `exists_isBakerAkhiezer_ag2`, `ag2_bakerAkhiezer_unique`.
  - Theorem (`thm: construction of BA for AG2`, L1213): `chalykh_M_step_secondDualOp`, `chalykh_eigenfunction_secondDualOp`, `ag2SecondBAFormula`, `ag2FirstBA_eq_ag2SecondBAFormula`, `ag2SecondBA_eigenfunction`.
  - Full Bispectrality, Remark (`[D_1, D_2] = 0`, L1239), and non-vacuity: `ag2_bispectrality`, `commute_ag2FirstDualOp_ag2SecondDualOp`, `ag2_nonvacuity`.

### Section 7: Relation with $A_2$ and $A_1$ Macdonald–Ruijsenaars Systems
- `A2LimitSystem.lean`: Proposition (L1274) for $D_0$: `d0Op`, `hasEntireApplication_d0Op`, `applyEntire_d0Op_mem_a2PlaneQuasiInvariantSubring`.
- `A2StandardDefs.lean`, `A2StandardSystem.lean`: Proposition (L1285) for $\widetilde{D}_0$ on $\mathbb{C}^3$: `a2StdTildeD0`, `hasEntireApplication_a2StdTildeD0`, `applyEntire_a2StdTildeD0_mem_a2StdQuasiInvariantSubring`, and explicit evaluation `applyEntire_a2StdTildeD0_sum3`.
- `A1SplitDefs.lean`, `A1SplitSystem.lean`: Proposition and symmetry remark (L1307–1338) for $\widehat{D}_0 = D_1 + D_2$, $D^{\mathrm{msl}}$, and $D^{\mathrm{qm}}$: `a1HatD0_eq_add`, `applyEntire_a1SplitD1_mem_a1QuasiInvariantSubring`, `applyEntire_a1SplitD2_mem_a1QuasiInvariantSubring`, `applyEntire_a1HatD0_mem_a1QuasiInvariantSubring`, `commute_a1SplitD1_a1SplitD2`, `commute_a1SplitD1_a1MslD`, `commute_a1SplitD2_a1MslD`, `diagSim_a1HatD0_sq`, `diagSim_a1SplitD1_mul_a1SplitD2_qm`, `diagSim_a1QmD_msl_sq`, `diagSim_a1SplitD1_mul_a1SplitD2_msl_sq`, `applyEntire_a1QmD_mem_a1QuasiInvariantSubring`, and `a1WitnessPoly_mem_and_constAlongDiag`.

## Source & Attribution

- **Title:** Bispectrality of $AG_2$ Calogero–Moser–Sutherland system
- **Authors:** Misha Feigin, Martin Vrabec
- **Original copyright:** Copyright © 2022 the author(s)
- **Source identifier:** `arXiv:2204.03677v1` ([https://arxiv.org/abs/2204.03677](https://arxiv.org/abs/2204.03677)), DOI: [https://doi.org/10.1007/s11040-022-09440-7](https://doi.org/10.1007/s11040-022-09440-7)
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`, [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty disclaimer (§5):** This adapted work is provided as-is, without warranties of any kind.
- **Modifications & non-endorsement:** Adapted as an AI-generated Lean 4 formalization translating and formalizing the mathematical definitions, statements, and proofs (with the repairs noted under `## Formalization Notes`). No endorsement by the original authors is implied.
