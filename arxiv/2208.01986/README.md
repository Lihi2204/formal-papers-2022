# The $S$-Flat Topology (`arXiv:2208.01986v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Mohamed Aqalmoun**, *"The $S$-flat topology"* (`arXiv:2208.01986v2`,
2022).

## Source & Attribution

- **Title**: *The $S$-flat topology*
- **Author(s)**: Mohamed Aqalmoun
- **Copyright**: Copyright © 2022 Mohamed Aqalmoun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.01986 (`arXiv:2208.01986v2`); arXiv math.AC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled definitions, remarks, lemmas, propositions, theorems, and corollaries of Sections 1–6
of `arXiv:2208.01986v2` are formalized inside `namespace Papers.arxiv_2208_01986` and verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
axiomatized pillars or conditional conjecture hypotheses.

Section 7 of the preprint poses a concluding open question regarding going-down for $S$-prime
ideals and states no theorems. Two `\iffalse ... \fi` blocks in `main.tex` are uncompiled in the
source manuscript; concrete counterparts over $\mathbb{Z}$, $\mathbb{Z}/12\mathbb{Z}$, and
$\mathbb{Z}/30\mathbb{Z}$ with $S = \{2^n \mid n \in \mathbb{N}\}$ are proved as benchmark theorems
in `ConnectivityNoetherian.lean`.

## Module Map

- `Papers/arxiv_2208_01986/Defs.lean` — $S$-prime ideals (`IsSPrime`), the $S$-prime spectrum
  `SPrimeSpectrum R S`, existence and uniqueness of the prime colon ideal $(P : s_P)$
  (`SPrimeSpectrum.toPrimeSpectrum`), the $S$-variety operator `sZeroLocus`, basic opens
  `sBasicOpenIdeal` and `sBasicOpen`, and the $S$-Zariski topology (Sections 1–2 and first remark
  of Section 3).
- `Papers/arxiv_2208_01986/SZariski.lean` — the $S$-radical `sRadical`, prime-intersection formula
  `sRadical_eq_sInf`, correspondence `sZeroLocus_sRadical_correspondence`, multiplicative identity
  `sRadical_sRadical_mul`, $S$-radically finite ideals `IsSRadicallyFinite`, quasi-compactness
  `isCompact_sBasicOpenIdeal_iff`, and $S$-Zariski Noetherian characterizations
  `sZariski_noetherianSpace_tfae` and `sZariski_noetherianSpace_iff_acc_sRadical` (Section 2 and
  first lemma of Section 4).
- `Papers/arxiv_2208_01986/SFlatCompactness.lean` — `flatTopology`, `WithFlatTopology`,
  `sFlatTopology`, `WithSFlatTopology`, unit-submonoid homeomorphism `withSFlatHomeomorphWithFlat`,
  continuity of `toPrimeSpectrum` (`continuous_toPrimeSpectrum_sFlat`) and `comapS`
  (`continuous_comapS_sFlat`), quasi-compactness of $S$-varieties `isCompact_sFlat_sZeroLocus`, and
  characterizations of quasi-compact open subsets `isCompact_and_isOpen_withSFlatTopology_iff`,
  `instCompactSpaceWithSFlatTopology`, and `isOpen_sFlat_sZeroLocus_iff` (Section 3 and first part
  of Section 4).
- `Papers/arxiv_2208_01986/Irreducibility.lean` — $S$-flat point closure `sFlatClosure` and
  algebraic characterization `sFlatClosure_eq`, generic points `exists_isGenericPoint_withSFlatTopology`
  (`instQuasiSoberWithSFlatTopology`), scalar-multiple invariance `sFlatClosure_smulSPrime`,
  uniqueness on prime ideals `sFlatClosure_eq_iff_of_isPrime`, bijections
  `localizationSpecOrderIsoIrreducibleCloseds` and
  `maximalIdealsLocalizationEquivIrreducibleComponents`, and $T_0$ characterization
  `t0Space_withSFlatTopology_iff` (second part of Section 4).
- `Papers/arxiv_2208_01986/ConnectivityNoetherian.lean` — unit-submonoid $S$-Zariski homeomorphism
  `sPrimeSpectrumHomeomorphPrimeSpectrum`, clopen-partition equivalence
  `sZariski_sFlat_closed_partition_tfae`, connectedness equivalences
  `preconnectedSpace_withSFlatTopology_iff` and `connectedSpace_withSFlatTopology_iff`, closure
  inclusion `sFlatClosure_subset_sBasicOpenIdeal`, $S$-flat Noetherianness equivalence
  `sFlat_noetherianSpace_tfae`, and concrete benchmarks over $\mathbb{Z}$,
  $\mathbb{Z}/12\mathbb{Z}$, and $\mathbb{Z}/30\mathbb{Z}$ (Sections 5–6).
- `Papers/arxiv_2208_01986.lean` — top-level umbrella module re-exporting all modules above.
