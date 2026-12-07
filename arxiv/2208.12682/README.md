# Formalization of `arXiv:2208.12682v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Saturation of multidimensional 0-1 matrices** by Shen-Fu Tsai.

## Source & Attribution

- **Title**: *Saturation of multidimensional 0-1 matrices*
- **Author**: Shen-Fu Tsai
- **Source**: [arXiv:2208.12682v1](https://arxiv.org/abs/2208.12682) (`arXiv:2208.12682v1`, `arxiv-202208.tex`)
- **Copyright**: Copyright © 2022 Shen-Fu Tsai (retained under the source license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [License Deed](https://creativecommons.org/licenses/by/4.0/) | [Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: In accordance with Section 5 of the CC BY 4.0 legal code, the source work and this adapted formalization are provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2208_12682/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint.
- **Non-Endorsement**: Neither the original author nor the licensors endorse this adapted work or its maintainers.

## Scope

This formalization covers all mathematical definitions, lemmas, and theorems in Sections 1, 3, and 4
of `arXiv:2208.12682v1` (`arxiv-202208.tex`), together with the cited
properties of diagonals and complete staircases (maximal antichains) in strict chain product posets
from Tsai (2020) recalled in Section 3 (Section 2 of the preprint is a narrative survey of prior
literature). All paper declarations live inside `namespace Papers.arxiv_2208_12682`:

1. **Multidimensional 0-1 matrices, cross sections, and extremal functions**
   (`Papers/arxiv_2208_12682/{Defs,Basics,Extremal}.lean`): `d`-dimensional 0-1 matrices on
   `∀ i : Fin d, Fin (n i)`, entry weight, coordinatewise strictly increasing grid embeddings,
   submatrices, pattern containment and avoidance, creation of new copies and potential matching,
   saturating and semisaturating matrices, greedy saturation extension, diagonal concatenation,
   cross sections, faces, orthogonality, hyperplanes, `i`-rows, and the extremal functions `ex`,
   `sat`, and `ssat` (`ssat ≤ sat ≤ ex`).
2. **Strict chain product posets and complete staircases** (`PaperLib/Order/Chain/StrictProduct.lean`):
   the strict product order `Order.StrictChainLT`, diagonals `Order.SameDiagonal`, canonical
   diagonal origins, Tsai's theorem that every complete staircase meets every diagonal in a unique
   entry and has size `(∏ i, n i) - ∏ i, (n i - 1)`, complete-staircase trichotomy, and uniqueness
   of the boundary shell `Order.strictChainShell`.
3. **Complete-staircase extraction and identity-matrix saturation**
   (`Papers/arxiv_2208_12682/{DiagonalLemma,IdentitySaturation}.lean`): complete-staircase
   extraction for patterns whose shell contains only the corner as a `1`-entry, additive shell recurrences for `sat` and `ex` under double diagonal
   concatenation with `1 × ⋯ × 1` identity matrices, exact saturation and
   extremal values `(∏ i, n i) - ∏ i, (n i - k)` and `n ^ d - (n - k) ^ d = Θ(n ^ (d - 1))`
   (`0 < k`), and the decomposition of the `1`-entries of every matrix saturating for the
   `(k + 1) × ⋯ × (k + 1)` identity matrix into `k` pairwise disjoint staircases of prescribed
   weights.
4. **General saturation asymptotics and bounded semisaturation**
   (`Papers/arxiv_2208_12682/{SaturationAsymptotics,CrossSectionLowerBound,Semisaturation}.lean`):
   the boundary-frame construction proving `sat(n; P, d) = O(n ^ (d - 1))` for every `P`, the
   `i`-row transition argument proving `sat(n; diagConcat A B, d) = Θ(n ^ (d - 1))` for nonzero
   `A` and `B`, the cross-section double-counting lower bound `ssat(n; P, d) = Ω(n ^ (d - d'))`, and the necessary and sufficient condition for `ssat(n; P, d) = O(1)`.

## Formalization Notes

Every declaration in `Papers.arxiv_2208_12682` and `PaperLib.Order.Chain.StrictProduct` is
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s. The following boundary-case clarifications and proof-step notes apply to
`arxiv-202208.tex` (`arXiv:2208.12682v1`):

1. **All-zero pattern boundary in `ssat ≤ sat ≤ ex` (`arxiv-202208.tex:39`)**:
   Under the paper's containment definition (`arxiv-202208.tex:37`), when the pattern $P$ of
   dimensions $l_1 \times \dots \times l_d$ has no $1$-entries ($P = 0$) and $l_i \le n_i$ for
   every $i \in [d]$, every $n_1 \times \dots \times n_d$ 0-1 matrix already contains $P$ (by
   changing all $1$-entries of any $l_1 \times \dots \times l_d$ submatrix to $0$). Consequently,
   no $n_1 \times \dots \times n_d$ 0-1 matrix avoids or saturates for $P = 0$ (matching
   $\mathrm{sat}(n; P, d) = 0$ noted at `arxiv-202208.tex:106` via Lean's `Nat.sInf` empty
   convention), while only the all-$1$ matrix is semisaturating for $P = 0$
   (`ssat n (zeroMatrix l) = ∏ i, n i`), so $\mathrm{ssat} \le \mathrm{sat}$ fails when
   $0 < \prod_i n_i$ and $l_i \le n_i$.
   - *Formal counterexamples* (`Papers/arxiv_2208_12682/{Basics,Extremal}.lean`):
     `Papers.arxiv_2208_12682.ZeroOneMatrix.contains_zeroMatrix_of_le`,
     `Papers.arxiv_2208_12682.ZeroOneMatrix.not_exists_isSaturating_zeroMatrix`,
     `Papers.arxiv_2208_12682.ZeroOneMatrix.isSemisaturating_zeroMatrix_iff`,
     `Papers.arxiv_2208_12682.ZeroOneMatrix.ssat_zeroMatrix_eq_prod`,
     `Papers.arxiv_2208_12682.ZeroOneMatrix.sat_zeroMatrix_eq_zero`, and
     `Papers.arxiv_2208_12682.ZeroOneMatrix.not_ssat_le_sat_zeroMatrix`.
   - *Formalized statements*:
     `Papers.arxiv_2208_12682.ZeroOneMatrix.ssat_le_sat` assumes an avoiding matrix exists
     (`∃ M, Avoids M P`), specialized to every nonzero pattern via `ssat_le_sat_of_isNonzero`;
     `Papers.arxiv_2208_12682.ZeroOneMatrix.sat_le_ex` (`Extremal.lean`) and Lemma 3's
     `Papers.arxiv_2208_12682.ZeroOneMatrix.satUnif_isBigO_pow` (`SaturationAsymptotics.lean`,
     `arxiv-202208.tex:102–108`) hold unconditionally for every pattern `P`.

2. **Boundary case `k = 0` in the `Θ(n^{d-1})` clause of Theorem 1 (`arxiv-202208.tex:91–96`)**:
   At $k = 0$ ($P = I_1$, the $1 \times \dots \times 1$ identity matrix), the exact algebraic
   formulas $\mathrm{sat} = \mathrm{ex} = \prod_i n_i - \prod_i (n_i - k)$ and
   $n^d - (n - k)^d$ (as well as the $k$-staircase decomposition) hold, but $n^d - (n - 0)^d = 0$
   is not $\Theta(n^{d-1})$ for $d \ge 1$.
   - *Formal counterexamples* (`IdentitySaturation.lean`):
     `Papers.arxiv_2208_12682.ZeroOneMatrix.not_satUnif_identityMatrix_one_isTheta_pow` and
     `Papers.arxiv_2208_12682.ZeroOneMatrix.not_exUnif_identityMatrix_one_isTheta_pow`.
   - *Repaired statements* (`IdentitySaturation.lean`):
     `Papers.arxiv_2208_12682.ZeroOneMatrix.satUnif_identityMatrix_isTheta_pow` and
     `Papers.arxiv_2208_12682.ZeroOneMatrix.exUnif_identityMatrix_isTheta_pow` assume `0 < k`,
     while the exact weight formulas (`sat_identityMatrix_eq`, `ex_identityMatrix_eq`,
     `satUnif_identityMatrix_eq`, `exUnif_identityMatrix_eq`) and
     `exists_staircase_decomp_of_isSaturating_identityMatrix` hold for all `k : ℕ`.

3. **Restricted staircase remark in the proof of Lemma 2 (`arxiv-202208.tex:87`)**:
   In the second paragraph of the proof of Lemma 2, removing the boundary shell of $N$
   after erasing the bottommost all-$1$ complete staircase $T$ leaves an empty preimage $T' = \emptyset$
   in $N'$ when $T$ coincides with the boundary shell of $N$, rather than a complete staircase of $N'$.
   The statement of Lemma 2 is unaffected and proved directly via complete-staircase
   trichotomy in $N$.
   - *Formal counterexample* (`IdentitySaturation.lean`):
     `Papers.arxiv_2208_12682.ZeroOneMatrix.not_isCompleteStaircase_preimage_strictChainShell`.
   - *Repaired proof and theorem* (`IdentitySaturation.lean`):
     `Papers.arxiv_2208_12682.ZeroOneMatrix.isSaturating_eraseStaircaseRestrict_of_isSaturating`,
     `Papers.arxiv_2208_12682.ZeroOneMatrix.sat_diagConcat_one_twice`, and
     `Papers.arxiv_2208_12682.ZeroOneMatrix.ex_diagConcat_one_twice`.

4. **Minor proof-prose notes in Theorem 2 (`arxiv-202208.tex:134, 148`)**:
   Line 134 writes "saturating for $P$" where semisaturating is meant (and double-counting all
   $1$-entries of $M$ avoids restricting neighbors of $f'$ to $M - f'$); line 148 writes
   $\{z_i, n - l_i + 2, n - l_i + 1, \dots, n\}$ where $\{z_i, n - l_i + 2, n - l_i + 3, \dots, n\}$
   is intended. The statement of Theorem 2 holds as written for all $d > 0$
   (`Papers.arxiv_2208_12682.ZeroOneMatrix.ssatUnif_isBigO_one_iff`).

## Module and Source Map

| Source section / label | Lean module | Main declarations (in `Papers.arxiv_2208_12682`) |
| :--- | :--- | :--- |
| Abstract, Section 1 (lines 19–40), Section 3 (lines 55–59), Section 4 (`diagConcat`, line 73) | `Papers/arxiv_2208_12682/Defs.lean` | `ZeroOneMatrix`, `GridEmb`, `zeroMatrix`, `onesMatrix`, `identityMatrix`, `weight`, `IsNonzero`, `flipEntry`, `submatrix`, `IsCopy`, `Contains`, `Avoids`, `IntroducesNewCopy`, `PotentiallyMatches`, `IsSaturating`, `IsSemisaturating`, `diagConcat`, `CrossSection`, `ex`, `sat`, `ssat`, `exUnif`, `satUnif`, `ssatUnif` |
| Section 1, 3, 4 basic API (`GridEmb`, containment, `diagConcat`) | `Papers/arxiv_2208_12682/Basics.lean` | `GridEmb.applyPoint_injective`, `GridEmb.val_le_applyPoint`, `GridEmb.applyPoint_add_sub_le`, `potentiallyMatches_iff`, `IsSaturating.isSemisaturating`, `exists_isSaturating_le_weight_of_avoids`, `diagConcat_eq_true_iff`, `diagConcat_identityMatrix_one` |
| Section 1 (`ssat ≤ sat ≤ ex`, line 39) & Section 3 (`CrossSection` API) | `Papers/arxiv_2208_12682/Extremal.lean` | `CrossSection.card_toFinset`, `CrossSection.dim_eq_sub_one_iff_exists_hyperplane`, `CrossSection.exists_crossSection_dim_eq_and_mem_iff`, `ex_eq_sSup_isSaturating`, `ssat_le_sat`, `sat_le_ex`, `not_exists_isSaturating_zeroMatrix`, `ssat_zeroMatrix_eq_prod`, `not_ssat_le_sat_zeroMatrix` |
| Section 3 (lines 54–61; Tsai 2020) | `PaperLib/Order/Chain/StrictProduct.lean` | `Order.StrictChainLT`, `Order.SameDiagonal`, `Order.IsStaircase`, `Order.IsCompleteStaircase`, `Order.IsCompleteStaircase.existsUnique_sameDiagonal`, `Order.IsCompleteStaircase.card_eq`, `Order.IsCompleteStaircase.trichotomy`, `Order.strictChainShell`, `Order.eq_strictChainShell_iff_isCompleteStaircase_and_mem` |
| Section 4 (Lemma 1, lines 65–71; Lemma 2 extension) | `Papers/arxiv_2208_12682/DiagonalLemma.lean` | `ZeroOneMatrix.supportFinset`, `ZeroOneMatrix.staircaseWeight`, `ZeroOneMatrix.exists_completeStaircase_of_isSaturating`, `ZeroOneMatrix.shellExtend`, `ZeroOneMatrix.weight_shellExtend`, `ZeroOneMatrix.isSaturating_shellExtend_of_isSaturating` |
| Section 4 (Lemma 2 & Theorem 1, lines 76–98) | `Papers/arxiv_2208_12682/IdentitySaturation.lean` | `ZeroOneMatrix.eraseStaircaseRestrict`, `ZeroOneMatrix.isSaturating_eraseStaircaseRestrict_of_isSaturating`, `ZeroOneMatrix.sat_diagConcat_one_twice`, `ZeroOneMatrix.ex_diagConcat_one_twice`, `ZeroOneMatrix.sat_identityMatrix_eq`, `ZeroOneMatrix.ex_identityMatrix_eq`, `ZeroOneMatrix.satUnif_identityMatrix_eq`, `ZeroOneMatrix.exUnif_identityMatrix_eq`, `ZeroOneMatrix.satUnif_identityMatrix_isTheta_pow`, `ZeroOneMatrix.exUnif_identityMatrix_isTheta_pow`, `ZeroOneMatrix.exists_staircase_decomp_of_isSaturating_identityMatrix` |
| Section 4 (Lemma 3 & Lemma 4, lines 102–115) | `Papers/arxiv_2208_12682/SaturationAsymptotics.lean` | `ZeroOneMatrix.frameMatrix`, `ZeroOneMatrix.isSaturating_frameMatrix`, `ZeroOneMatrix.satUnif_le`, `ZeroOneMatrix.satUnif_isBigO_pow`, `ZeroOneMatrix.exists_true_mem_iRow_of_isSaturating_diagConcat`, `ZeroOneMatrix.satUnif_diagConcat_isTheta_pow` |
| Section 4 (Lemma 5, lines 117–126) | `Papers/arxiv_2208_12682/CrossSectionLowerBound.lean` | `ZeroOneMatrix.IsUniqueOneInCrossSectionsOfDim`, `ZeroOneMatrix.le_mul_ssatUnif_of_not_exists_uniqueOne`, `ZeroOneMatrix.pow_isBigO_ssatUnif` |
| Section 4 (Theorem 2, lines 128–149) | `Papers/arxiv_2208_12682/Semisaturation.lean` | `ZeroOneMatrix.HasFaceOrthogonalIsolatedOne`, `ZeroOneMatrix.HasHyperplaneIsolatedOne`, `ZeroOneMatrix.cornerBoxMatrix`, `ZeroOneMatrix.isSemisaturating_cornerBoxMatrix`, `ZeroOneMatrix.ssatUnif_isBigO_one_iff`, `ZeroOneMatrix.exists_forall_ssatUnif_le_iff` |

## Verification

- Build: `lake build`
- Lint & axiom audit: `lake exe runLinter --no-build`
- Module system: `lake env .lake/build/bin/module-system 'Papers.arxiv_2208_12682'`
