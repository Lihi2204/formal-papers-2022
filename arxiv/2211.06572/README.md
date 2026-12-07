# Quasi-Hermitian Pair and Co-Amenability (`arXiv:2211.06572v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Quasi-Hermitian pair and co-amenability*
- **Author(s)**: Bat-Od Battseren
- **Copyright**: Copyright © 2022 Bat-Od Battseren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.06572 (`arXiv:2211.06572v1`, 11 November 2022); arXiv math.GR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, lemmas, propositions, theorems, corollaries,
and examples of `arXiv:2211.06572v1`, proved completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Two minor discrepancies in the compiled source text (and their
repaired formalizations with concrete counterexamples) are recorded in
[Formalization Notes](#formalization-notes).

## Canonical Carriers

All definitions and theorems are stated directly on canonical library types:

- Discrete group algebra and group $C^*$-algebras: `CStarAlgebra.GroupAlgebra`,
  `CStarAlgebra.GroupCStarAlgebra`, `CStarAlgebra.ReducedGroupCStarAlgebra`,
  `CStarAlgebra.canonicalQuotient`, and `DiscreteConvolution.MonoidLpOneAlgebra`.
- Enveloping $C^*$-algebras of Banach $*$-algebras: `StarAlgebra.EnvelopingCStarAlgebra`,
  `StarAlgebra.toEnveloping`, and `StarAlgebra.envelopingLiftEquiv`.
- Amenability and co-amenability: `Subgroup.IsCoamenable`, `TauCeti.HasFoelnerSets`,
  `TauCeti.Amenable`, and the concrete separation subgroup `Subgroup.freeGroupParitySubgroup`
  in `FreeGroup (Fin 2)`.

## Section-to-Module Mapping

All declarations live inside `namespace Papers.arxiv_2211_06572` and are exported by
`Papers/arxiv_2211_06572.lean`:

| Paper Section / Result (`arXiv:2211.06572v1`) | Lean Module | Key Declarations |
| --- | --- | --- |
| §2.1 Banach $*$-algebras, Prop. 2 (`prop 2.6`), Thm. 3 (`thm 3.4`), Barnes–Hulanicki | `Papers/arxiv_2211_06572/BanachStarSpectral.lean` | `IsQuasiHermitianIn`, `IsQuasiSymmetricIn`, `IsNestedPair`, `IsNestedTriple`, `HasInvariantSpectralRadius`, `IsSpectralSubalgebra`, `IsSpectralInterpolation`, `envelopingCStarEquivOfInvariantSpectralRadius`, `cstarAlgebraEquivEnvelopingOfInvariantSpectralRadius`, `spectralRadius_eq_of_isSpectralInterpolation`, `envelopingCStarEquivOfSpectralInterpolation`, `isSpectralSubalgebra_of_hasInvariantSpectralRadius_of_isHermitian` |
| §2.2–2.3 Coset convolution algebra $\ell^1(G:H)$ and $\lambda^p_{G/H}$ | `Papers/arxiv_2211_06572/CosetConvolution.lean` | `CosetL1Algebra`, `cosetMap`, `groupAlgebraToCosetL1`, `cosetGroupAlgebra`, `lambdaLpHom`, `lambdaLpQuot`, `lambdaTwoQuotStar`, `cosetKernelSubmodule`, `tildeCosetSum` |
| §2.2 Def. 4 (`defn GH repn`), $C^*(G:H)$, $C^*_{\lambda_{G/H}}(G)$, normal-subgroup identifications | `Papers/arxiv_2211_06572/CosetCStarAlgebras.lean` | `IsGHRepresentation`, `tfae_isGHRepresentation`, `CosetGroupCStarAlgebra`, `ReducedCosetCStarAlgebra`, `canonicalCosetQuotient`, `surjective_canonicalCosetQuotient`, `injective_canonicalCosetQuotient_iff_normal` |
| §2.3 Pseudofunction algebras $PF^*_p(G:H)$, Lem. 5 (`lem injective`), §3.1 Def. 6 (`defn q-Her`), Ex. 7 (finite index), Prop. 9 (`prop PF spectral interpolation`) | `Papers/arxiv_2211_06572/PseudoFunction.lean` | `pfStarNorm`, `PseudoFunctionAlgebra`, `toPF`, `groupAlgebraToPF`, `pfGroupAlgebra`, `pfMap`, `pfMap_injective`, `IsQuasiHermitianPair`, `IsQuasiSymmetricPair`, `IsQuasiHermitianGroup`, `IsQuasiSymmetricGroup`, `finiteDimensional_pseudoFunctionAlgebra_of_finiteIndex`, `isHermitianStarAlgebra_pseudoFunctionAlgebra_of_finiteIndex`, `isQuasiHermitianPair_of_finiteIndex`, `isNestedTriple_pfMap`, `isSpectralInterpolation_pseudoFunctionAlgebra` |
| §3.1 Thm. 10 (`thm char q-Her`), normal-subgroup reduction to $G/H$ | `Papers/arxiv_2211_06572/QuasiHermitianChar.lean` | `pfTwoEquivReducedCosetCStar`, `pfToReduced`, `tfae_quasiHermitianPair`, `IsQuasiHermitianPair.isSpectralSubalgebra_pfOne_to_reduced`, `IsQuasiHermitianPair.hasInvariantSpectralRadius_pfOne_to_reduced`, `pfOneNormalEquiv`, `isQuasiHermitianPair_iff_normal`, `perm_fin_three_proof_display_counterexample` |
| §3.2 Def. 11 (`defn co-amen`), Hulanicki's theorem, Prop. 12 (`thm char co-amen`) | `Papers/arxiv_2211_06572/Coamenability.lean` | `pfOneToReduced`, `envelopingPFOneToReduced`, `cosetGroupCStarToEnvelopingPFOne`, `hulanicki_injective_canonicalQuotient`, `injective_envelopingPFOneToReduced_of_injective_canonicalCosetQuotient`, `isCoamenable_of_injective_envelopingPFOneToReduced`, `injective_canonicalCosetQuotient_of_isCoamenable_normal`, `prop_char_coamenable`, `tfae_char_coamenable_normal` |
| §1 Thm. 1 (`thm A`), §3.1 Ex. 8 (`exam 1`), §3.2 Cor. 13 (`cor1`) | `Papers/arxiv_2211_06572/QuasiHermitianCoamenability.lean` | `envelopingPFOneEquivReducedOfIsQuasiHermitianPair`, `injective_envelopingPFOneToReduced_of_isQuasiHermitianPair`, `isCoamenable_of_isQuasiHermitianPair`, `hasFoelnerSets_of_isQuasiHermitianGroup`, `amenable_of_isQuasiHermitianGroup`, `example_normal_nonamenable_quasiHermitian_quotient`, `freeGroupParitySubgroup_example`, `free_group_two_literal_vi_counterexample` |

## Formalization Notes

This document records two minor discrepancies identified in the compiled LaTeX source of
Bat-Od Battseren, *Quasi-Hermitian pair and co-amenability* (`arXiv:2211.06572v1`,
`Quasi-Hermitian_pair.tex`), together with concrete Lean 4 counterexamples to the literal text
and the repaired statements proved in the formalization.

---

### 1. Index typo in Theorem 10, condition `(vi)`

- **Source location**: `arXiv:2211.06572v1`, `Quasi-Hermitian_pair.tex`, line 244, Theorem 10, item `(vi)`.
- **Discrepancy**: Item `(vi)` is written as:
  > For all $f \in \mathbb{C}G$, $\operatorname{Sp}([f], PF^*_1(G:H))$ is independent of
  > $p \in [1, 2]$.

  Because the subscript is fixed at $1$ rather than $p$, the expression
  $\operatorname{Sp}([f], PF^*_1(G:H))$ does not depend on $p$ for any discrete group pair
  $(G, H)$, so the literal condition holds tautologically even when $(G, H)$ is not
  quasi-Hermitian. The intended statement—matching the summary in the introduction
  (`Quasi-Hermitian_pair.tex`, line 111)—is that $\operatorname{Sp}([f], PF^*_p(G:H))$ is
  independent of $p \in [1, 2]$.
- **Lean counterexample**: `Papers.arxiv_2211_06572.free_group_two_literal_vi_counterexample`
  in `Papers/arxiv_2211_06572/QuasiHermitianCoamenability.lean` proves on the discrete group pair
  `(FreeGroup (Fin 2), ⊥)` that the literal `PF^*_1` condition holds for every
  `f : CStarAlgebra.GroupAlgebra (FreeGroup (Fin 2))` while
  `¬ IsQuasiHermitianPair (FreeGroup (Fin 2)) ⊥`.
- **Repaired statement**: Condition `(vi)` in `Papers.arxiv_2211_06572.tfae_quasiHermitianPair`
  (`Papers/arxiv_2211_06572/QuasiHermitianChar.lean`) asserts that
  `spectrum ℂ (groupAlgebraToPF H p₁ hp₁ f) = spectrum ℂ (groupAlgebraToPF H p₂ hp₂ f)` for all
  `f` and all `p₁, p₂ ∈ Set.Icc (1 : ℝ) 2`, under which all six conditions `(i)`–`(vi)` are
  equivalent.

---

### 2. Missing self-adjointness condition in the proof of Theorem 10 `(ii) ⇒ (iii)`

- **Source location**: `arXiv:2211.06572v1`, `Quasi-Hermitian_pair.tex`, line 253, proof of
  Theorem 10, implication `(ii) ⇒ (iii)`.
- **Discrepancy**: Applying Theorem 3 to the spectral interpolation triple
  $(PF^*_1(G:H), PF^*_p(G:H), C^*_{\lambda_{G/H}}(G))$ for $1 < p < 2$, the proof asserts:
  > $r([f], PF^*_p(G:H)) = \|\lambda_{G/H}(f)\|$ for all $f \in \mathbb{C}G$.

  Theorem 3 yields invariant spectral radius on self-adjoint elements ($f = f^*$), and equality
  between the $C^*$-spectral radius $r([f], C^*_{\lambda_{G/H}}(G))$ and the operator norm
  $\|\lambda_{G/H}(f)\|$ likewise requires normality (in particular, self-adjointness). Without
  $f = f^*$, the display fails already for finite non-abelian groups (which are quasi-Hermitian):
  a nonzero nilpotent element $f \in \mathbb{C}G$ has $r([f], PF^*_p(G:H)) = 0$ while
  $\|\lambda_{G/H}(f)\| > 0$.
- **Lean counterexample**: `Papers.arxiv_2211_06572.perm_fin_three_proof_display_counterexample`
  in `Papers/arxiv_2211_06572/QuasiHermitianChar.lean` proves for every $p \in [1, 2]$ that
  `(Equiv.Perm (Fin 3), ⊥)` is quasi-Hermitian, yet the nilpotent element
  $(1 - \delta_\sigma)\delta_c(1 + \delta_\sigma) \in \mathbb{C}[S_3]$ (with $\sigma = (0\;1)$
  and $c = (0\;1\;2)$) satisfies $r([f], PF^*_p(S_3 : \{1\})) = 0 \ne \|\lambda_{S_3}(f)\|$.
- **Repaired step**: Restricting the display to self-adjoint elements $f = f^* \in \mathbb{C}G$
  (the only case used in the remainder of the proof, starting on line 254) follows directly from
  Theorem 3 and is formalized in `Papers.arxiv_2211_06572.tfae_quasiHermitianPair`
  (`Papers/arxiv_2211_06572/QuasiHermitianChar.lean`).
