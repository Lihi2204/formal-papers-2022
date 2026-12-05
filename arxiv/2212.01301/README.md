# Semilinearity of Families of Languages (`arXiv:2212.01301`)

This package is a Lean 4 (`v4.36.0`) formalization of Oscar H. Ibarra and Ian McQuillan,
*Semilinearity of Families of Languages* (`arXiv:2212.01301v1`, *International Journal of Foundations
of Computer Science* 31(8), 2020).

All results across Sections 2–6 are formalized in `namespace Papers.arxiv_2212_01301` and proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero custom or megatheorem axioms. Two equality claims in Section 4 (Corollary 3,
`main.tex:630`, and Proposition 6, `main.tex:638`) do not hold literally as written because
$\mathrm{NCM}$ is not closed under Kleene star and
$\hat{\mathcal{F}}(\mathrm{NCM}) \subsetneq \hat{\mathcal{F}}_{\mathrm{NCM}}(\mathrm{RNCSA})$;
for both items, the package provides public disproof theorems together with sharp repaired
statements (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Semilinearity of Families of Languages*
- **Author(s)**: Oscar H. Ibarra, Ian McQuillan
- **Copyright**: Copyright © 2022 Oscar H. Ibarra, Ian McQuillan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.01301 (`arXiv:2212.01301v1`); DOI: https://doi.org/10.1142/S0129054120420095
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Two Section 4 statements in `main.tex` (`arXiv:2212.01301v1`)
conflate the full-trio closure $\hat{\mathcal{T}}(\mathrm{RNCSA} \wedge \mathrm{NCM}) = \mathrm{NCM}$,
the full-AFL closure $\hat{\mathcal{F}}(\mathrm{RNCSA} \wedge \mathrm{NCM}) = \hat{\mathcal{F}}(\mathrm{NCM})$,
and the iterated $\mathrm{NCM}$-intersection full-AFL closure
$\hat{\mathcal{F}}_{\mathrm{NCM}}(\mathrm{RNCSA})$. Both are proved false as written under
standard Lean axioms via concrete witness languages in `NCMSeparations.lean` and
`CheckingStackCounters.lean`, and are accompanied by sharp repaired theorems that preserve all
intended Section 4 conclusions:

1. **Section 4, Corollary 3 (`main.tex:630–633`)**: The source states
   $\hat{\mathcal{F}}(\mathrm{RNCSA} \wedge \mathrm{NCM}) = \hat{\mathcal{F}}_{\mathrm{NCM}}(\mathrm{RNCSA}) = \hat{\mathcal{F}}(\mathrm{NCM})$.
   Since $\mathrm{RNCSA} = \mathrm{REG}$ (`Papers.arxiv_2212_01301.prop_reg_rncsa`), the outer
   equality $\hat{\mathcal{F}}(\mathrm{RNCSA} \wedge \mathrm{NCM}) = \hat{\mathcal{F}}(\mathrm{NCM})$
   holds, but $\hat{\mathcal{F}}(\mathrm{NCM}) \subsetneq \hat{\mathcal{F}}_{\mathrm{NCM}}(\mathrm{RNCSA})$
   strictly. Indeed, the language
   `Papers.arxiv_2212_01301.abcBlockLang`
   $= \{ a^{n_1} b^{n_1} \cdots a^{n_m} b^{n_m} c^{n_1 + \cdots + n_m} \mid m \ge 1,\; n_i \ge 1 \}$
   lies in
   $\hat{\mathcal{F}}_{\mathrm{NCM}}(\mathrm{REG}) = \hat{\mathcal{F}}_{\mathrm{NCM}}(\mathrm{RNCSA})$
   (`Papers.arxiv_2212_01301.abcBlockLang_mem_aflNcmClosure_reg`), whereas every language in
   $\hat{\mathcal{F}}(\mathrm{NCM})$ fails to contain `abcBlockLang`
   (`Papers.arxiv_2212_01301.abcBlockLang_not_mem_aflClosure_ncm`).
   - **Public disproof**: `Papers.arxiv_2212_01301.not_aflClosure_ncm_eq_aflNcmClosure_rncsa`
     (`CheckingStackCounters.lean`).
   - **Sharp repair**: `Papers.arxiv_2212_01301.cor_section4_repair`
     (`CheckingStackCounters.lean`), establishing
     $\hat{\mathcal{F}}(\mathrm{RNCSA} \wedge \mathrm{NCM}) = \hat{\mathcal{F}}(\mathrm{NCM}) < \hat{\mathcal{F}}_{\mathrm{NCM}}(\mathrm{RNCSA})$
     and showing that all three families are semilinear full AFLs.

2. **Section 4, Proposition 6 (`main.tex:638–642`)**: The source states
   $\hat{\mathcal{F}}_{\mathrm{NCM}}(\mathrm{RNCSA}) = \mathrm{NCM} \subsetneq \mathrm{RNCSA}_c$
   and deduces that $\mathrm{RNCSA}_c$ is not semilinear. However, $\mathrm{NCM}$ is not closed
   under Kleene star (hence not a full AFL): the language
   `Papers.arxiv_2212_01301.abBlockLang` $= \{ a^n b^n \mid n \ge 1 \}^*$ lies in
   $\hat{\mathcal{F}}(\mathrm{NCM}) \subseteq \hat{\mathcal{F}}_{\mathrm{NCM}}(\mathrm{RNCSA})$
   (`Papers.arxiv_2212_01301.abBlockLang_mem_aflClosure_ncm`), whereas `abBlockLang` $\notin \mathrm{NCM}$
   (`Papers.arxiv_2212_01301.abBlockLang_not_mem_ncmFamily`).
   - **Public disproof**: `Papers.arxiv_2212_01301.not_aflNcmClosure_rncsa_eq_ncm`
     (`CheckingStackCounters.lean`).
   - **Sharp repair**: `Papers.arxiv_2212_01301.prop_non_semi_repair`
     (`CheckingStackCounters.lean`), establishing the exact trio identity
     $\hat{\mathcal{T}}(\mathrm{RNCSA} \wedge \mathrm{NCM}) = \mathrm{NCM} < \mathrm{RNCSA}_c$,
     constructing the non-semilinear divisibility language
     `Papers.arxiv_2212_01301.divLang` $= \{ a^i b^j \mid i, j \ge 1,\; i \mid j \} \in \mathrm{RDCSA}_c \subseteq \mathrm{RNCSA}_c$,
     and proving that neither $\mathrm{RDCSA}_c$ nor $\mathrm{RNCSA}_c$ is semilinear and that
     $\mathrm{RNCSA}_c \not\subseteq \hat{\mathcal{F}}_{\mathrm{NCM}}(\mathrm{RNCSA})$.

## Complete 1:1 Formalization Inventory

Every compiled definition, lemma, proposition, corollary, and example in
`main.tex` (29 core items + 1 example) is formalized under
`namespace Papers.arxiv_2212_01301`:

### Section 3 — Full AFLs Containing Counter Languages

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Proposition 1 (`main.tex:333`) | `prop1_trioClosure_inter_ncm`, `prop1_normal_form` | `Section3.lean` |
| Lemma 1 (`main.tex:425`) | `lemma2_aflClosure_semilinear` | `AFLSubst.lean` |
| Proposition 2 (`main.tex:434`) | `prop_fullAFL_inter_ncm` | `Section3.lean` |
| Proposition 3 (`main.tex:443`) | `prop_fullAFLClosed`, `aflNcmClosure_eq_iSup_iterAFLNcm` | `Section3.lean` |
| Corollary 1 (`main.tex:461–474`, six families) | `cor_semilinear_fullAFL_six_families` | `IndexedInterReg.lean` |
| Corollary 2 (`main.tex:495–498`, effective decidability & strict recursion) | `cor_effective_decidable_and_strict_recursive`, `EffectiveTrio`, `effRegTrio` | `EffectiveClosure.lean` |
| Proposition 4 (`main.tex:532–539`, disjoint simple-set decomposition) | `prop_disjoint_simple_decomp` (non-effective); `prop_disjoint_simple_decomp_effective`, `prop_disjoint_simple_decomp_effectiveTrio`, `exists_computable_rawDisjointProper` (computable) | `Section3.lean`, `EffectiveIto.lean` |

### Section 4 — Application to General Multi-Store Machine Models

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Proposition 5 (`main.tex:604`) | `prop_reg_rncsa`, `RNCSA`, `rncsaFamily` | `CheckingStack.lean` |
| Corollary 3 (`main.tex:630–633`) | `not_aflClosure_ncm_eq_aflNcmClosure_rncsa` (disproof), `cor_section4_repair` (sharp repair) | `CheckingStackCounters.lean` |
| Proposition 6 (`main.tex:638–642`) | `not_aflNcmClosure_rncsa_eq_ncm` (disproof), `prop_non_semi_repair` (sharp repair), `RNCSA_c`, `rncsaC_Family`, `rdcsaC_Family`, `divLang` | `CheckingStackCounters.lean` |

### Section 5 — Properties of Semilinear Language Families

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:729–743`, closure families) | `complFamily`, `diffFamily`, `unionFamily`, `interSelfFamily`, `concatFamily`, `starFamily`, `rquotFamily`, `lquotFamily`, `homFamily`, `invHomFamily`, `invWeakCodingFamily` | `SemilinearFamilies.lean` |
| Proposition 7 (`main.tex:752–753`, non-semilinear closures & positive closures) | `prop_non_semilinear_closures`, `isSemilinearFamily_starFamily`, `isSemilinearFamily_unionFamily`, `isSemilinearFamily_concatFamily`, `isSemilinearFamily_homFamily`, `isSemilinearFamily_invWeakCodingFamily` | `SemilinearFamilies.lean` |
| Definition 2 (`main.tex:786–790`, well-behaved languages) | `IsWellBehaved`, `wellBehavedFamily` | `SemilinearFamilies.lean` |
| Proposition 8 (`main.tex:793–799`, basic properties of $\mathcal{L}_{WB}$) | `prop_wellBehaved_basic` | `SemilinearFamilies.lean` |
| Proposition 9 (`main.tex:816–818`, $\mathcal{L}_{WB}$ is the largest semilinear full trio) | `prop_wellBehavedFamily_largest` | `SemilinearFamilies.lean` |
| Proposition 10 (`main.tex:836–838`, bounded languages in $\mathcal{L}_{WB}$) | `prop_bounded_wellBehaved_ginsburg`, `IsBoundedBy`, `IsBoundedGinsburgSemilinear` | `SemilinearFamilies.lean` |
| Proposition 11 (`main.tex:846–849`, weak-coding characterization) | `prop_wellBehaved_iff_weakCoding_inter_reg` | `SemilinearFamilies.lean` |

### Section 6 — Applications to Indexed Grammars with Counters

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 3 (`main.tex:866–879`, indexed grammars) | `IndexedGrammar`, `IndexedGrammar.lang`, `IndexedGrammar.IsLinear`, `IndexedGrammar.IsRightLinear`, `IndexedGrammar.IsUncontrolledFiniteIndex`, `ilinFamily`, `irlinFamily`, `ufinFamily` | `IndexedGrammars.lean` |
| Definition 4 (`main.tex:907–924`, indexed grammars with counters, Eq. (1)) | `CounterIndexedGrammar`, `CounterIndexedGrammar.lang`, `ilinC_Family`, `irlinC_Family` | `CounterIndexedGrammars.lean` |
| Example 1 (`main.tex:955–968`) | `exampleCounterIG`, `exampleCounterIG_isLinear`, `exampleCounterIG_lang`, `witness_exampleCounterIG_mem`, `witness_exampleCounterIG_not_mem` | `CounterIndexedGrammars.lean` |
| Lemma 2 (`main.tex:984–988`) | `lemma_lem0_ncm`, `lemma_lem0_npcm` | `Lem0.lean` |
| Lemma 3 (`main.tex:1006–1010`) | `lemma_lem1` | `CounterIndexedMain.lean` |
| Corollary 4 (`main.tex:1031–1034`) | `cor1_ilinC` | `CounterIndexedMain.lean` |
| Lemma 4 (`main.tex:1038–1043`) | `lemma_lem2` | `CounterIndexedMain.lean` |
| Proposition 12 (`main.tex:1064–1068`) | `prop_thm1`, `ilinC_Family_le_aflNcmClosure_ilinFamily` | `CounterIndexedMain.lean` |
| Corollary 5 (`main.tex:1078–1080`, $\mathrm{ILIN}_c$ effective decidability) | `cor_ilinC_effective_decidable` | `CounterIndexedMain.lean` |
| Proposition 13 (`main.tex:1110–1112`, $\mathrm{IRLIN}_c = \mathrm{NPCM}$) | `prop_thm2` | `CounterIndexedMain.lean` |
| Definition 5 (`main.tex:1180–1184`, uncontrolled index-$r$ / finite-index) | `CounterIndexedGrammar.IsUncontrolledIndex`, `CounterIndexedGrammar.IsUncontrolledFiniteIndex`, `ufinC_Family` | `CounterIndexedGrammars.lean` |
| Proposition 14 (`main.tex:1192–1196`) | `prop_thm3`, `ufinC_Family_le_aflNcmClosure_ufinFamily` | `CounterIndexedMain.lean` |
| Corollary 6 (`main.tex:1203–1205`, $\mathrm{UFIN}_c$ effective decidability) | `cor_ufinC_effective_decidable` | `CounterIndexedMain.lean` |

## Module Architecture & Reused Upstream Foundations

The formalization is organized into 43 submodules under `Papers/arxiv_2212_01301/` exported via
`Papers/arxiv_2212_01301.lean`:

- **Semilinearity & AFL Foundations**: `Semilinear.lean`, `AFL.lean`, `AFLSubst.lean`,
  `ItoDecomp.lean`, `Section3.lean`, `SemilinearFamilies.lean`.
- **Reversal-Bounded Counter Machines (`NCM`, `DCM`, `NPDA`, `NPCM`)**: `CounterMachines.lean`,
  `NCMTrace.lean`, `NCMClosures.lean`, `NCMTrio.lean`, `NCMSwap.lean`, `NCMSeparations.lean`,
  `Lem0.lean`.
- **Six Semilinear Full Trios (Section 3, Corollary 1)**: `ParikhCFG.lean`, `CFLNPDA.lean` (CFL /
  NPDA), `ET0L.lean`, `ET0LTrio.lean` (finite-index ET0L), `OrderedMPDA.lean`,
  `OrderedMPDASemilinear.lean` (ordered multi-pushdown automata), `FinCrossNTM.lean`,
  `FinCrossNTMSemilinear.lean` (finite-crossing worktape NTMs), `KFlipPDA.lean`,
  `KFlipPDASemilinear.lean` ($k$-flip PDAs), plus `Indexed*.lean` (uncontrolled finite-index
  indexed grammars).
- **Effective Semilinearity, Decidability & Computable Ito Decomposition**: `RawDFA.lean`,
  `EffectiveSemilinear.lean`, `EffectiveSemilinearOps.lean`, `EffectiveClosure.lean`,
  `EffectiveCFG.lean`, `EffectiveUFINBase.lean`, `EffectiveUFIN.lean`, `EffectiveItoBase.lean`,
  `EffectiveItoCut.lean`, `EffectiveItoCert.lean`, `EffectiveIto.lean`.
- **Checking Stack Automata (Section 4)**: `CheckingStack.lean`, `CheckingStackCounters.lean`.
- **Indexed Grammars with Counters (Section 6)**: `IndexedGrammars.lean`, `IndexedIRLIN.lean`,
  `IndexedSemilinear.lean`, `IndexedTrio.lean`, `IndexedInterReg.lean`,
  `CounterIndexedGrammars.lean`, `CounterIndexedMain.lean`.

### Upstream Libraries Reused

- **`Mathlib`**: `Language`, `ContextFreeGrammar`, `Primrec`/`Computable`/`Partrec`/`Primcodable`,
  `Finsupp`, `LinearIndependent`, `Module.finrank`, `Matrix`, `Finset`/`Fintype`.
- **`TauCeti`**: `TauCeti.Computability.Enumeration.Code`, `TauCeti.Computability.Partrec.List`,
  `TauCeti.Computability.Primrec.List`, `TauCeti.Data.List.Sections`.
- **`Cslib`**: `Cslib.Computability.Languages.LanguageHom`,
  `Cslib.Computability.Languages.RegularLanguage`, `Cslib.Computability.Automata.EpsilonNA.Basic`,
  `Cslib.Computability.Automata.TwoWayNA.Basic`.
- **`CslibFrontier`**: `CslibFrontier.Foundations.Computability.ContextFreeGrammar` (reused for
  CFG reachability/productive-symbol infrastructure in `ParikhCFG.lean`).
