# Formalization of `arXiv:2210.08337v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Spectral properties of balanced trees and dendrimers*
- **Authors**: Ivan Damnjanović, Slobodan Filipovski, Dragan Stevanović
- **Source**: `main.tex` (`arXiv:2210.08337v1`, DOI: https://doi.org/10.1016/j.laa.2022.10.020, Linear Algebra Appl. 657 (2023) 163–196)
- **Umbrella target**: `Papers.arxiv_2210_08337` ([`Papers/arxiv_2210_08337.lean`](Papers/arxiv_2210_08337/))

## Source & Attribution

- **Title**: *Spectral properties of balanced trees and dendrimers*
- **Author(s)**: Ivan Damnjanović, Slobodan Filipovski, Dragan Stevanović
- **Copyright**: Copyright © 2022 Ivan Damnjanović, Slobodan Filipovski, Dragan Stevanović (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.08337 (`arXiv:2210.08337v1`); DOI: https://doi.org/10.1016/j.laa.2022.10.020; Linear Algebra Appl. 657 (2023) 163-196
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers

Every graph theorem is proved on canonical `SimpleGraph V` trees (`SimpleGraph.IsTree`) with
intrinsic balanced-tree (`SimpleGraph.IsTree.IsBalancedTree`) and dendrimer
(`Papers.arxiv_2210_08337.IsDendrimer`) characterizations alongside the canonical constructors
`SimpleGraph.balancedTree` and `Papers.arxiv_2210_08337.dendrimer`, over general commutative
rings `R` for characteristic polynomials and `ℝ` for spectra, graph energy, and asymptotics. All
paper-specific declarations live inside `namespace Papers.arxiv_2210_08337`.

## Architecture & Module Map

### Shared Library Foundations (`PaperLib/` & `TauCeti/`)

- [`PaperLib/Combinatorics/SpectralGraph/BalancedTree.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SpectralGraph/BalancedTree.lean):
  Rojo–Soto (2005) characteristic polynomial factorization and eigenvalue characterization for
  arbitrary finite balanced trees over any commutative ring `R`, binary level-incidence matrices
  `Matrix.levelIncidence`, degree characterization, and isomorphism classification.
- `PaperLib.Combinatorics.SimpleGraph.{RootedTree,Spectrum,Energy}`: rooted-tree parent/child
  machinery, real symmetric adjacency eigenvalues and path-graph eigenvalues, and graph energy.
- `TauCeti.RingTheory.Polynomial.Dickson`: Dickson polynomials `Polynomial.dickson` and Chebyshev
  evaluation bridges.

### Paper Modules (`Papers/arxiv_2210_08337/`)

1. [`Defs.lean`](Papers/arxiv_2210_08337/Defs.lean): `Papers.arxiv_2210_08337.dendrimerBranching`,
   `Papers.arxiv_2210_08337.dendrimer`, `Papers.arxiv_2210_08337.IsDendrimer`, degree and
   isomorphism classifications, `Papers.arxiv_2210_08337.dendrimerIsoPathGraph`,
   `Papers.arxiv_2210_08337.dendrimerPoly`, `Papers.arxiv_2210_08337.geronimusPoly`,
   `Papers.arxiv_2210_08337.absRootsSum`, and
   `Papers.arxiv_2210_08337.energy_eq_absRootsSum_charpoly`.
2. [`AnalyticLemmas.lean`](Papers/arxiv_2210_08337/AnalyticLemmas.lean): finite cosine sums
   (`Papers.arxiv_2210_08337.sum_abs_cos_pi_div`), Geronimus cosine bounds
   (`Papers.arxiv_2210_08337.sum_cos_geronimus_upper`, `sum_cos_geronimus_lower`,
   `tan_pi_div_add_two_mul_cos_lt`), monotonicity and `8 / π` convergence of
   `dendrimerSeqA`/`dendrimerSeqB`, and summability/positivity of `dendrimerAsympConst`.
3. [`Charpoly.lean`](Papers/arxiv_2210_08337/Charpoly.lean): Section 2 balanced-tree bridges, general and low-height
   (`l = 1, 2, 3`) dendrimer characteristic polynomial factorizations, and the Bokhary–Tabassum
   comparison remark.
4. [`Spectrum.lean`](Papers/arxiv_2210_08337/Spectrum.lean): general (`k ≥ 3`) and `k = 2` dendrimer eigenvalue
   characterizations, Dickson polynomial real roots, trigonometric spectra, and Geronimus root
   interlacing, symmetry, root-set decomposition, and root-sum bounds
   (`Papers.arxiv_2210_08337.geronimusRoot*`).
5. [`Energy.lean`](Papers/arxiv_2210_08337/Energy.lean): exact closed forms for `(dendrimerPoly ℝ l k j).absRootsSum`
   (`j ≤ l`), two-sided bounds for `(dendrimerPoly ℝ l k (l + 1)).absRootsSum`, exact energies for
   `k = 2` and heights `l = 1, 2`, the telescoping energy identity, and general `k ≥ 3` energy bounds.
6. [`Asymptotics.lean`](Papers/arxiv_2210_08337/Asymptotics.lean): quotient bounds, single-variable limits and asymptotic
   equivalences (`k → ∞` and `l → ∞`), sharp `l ≥ 2, k ≥ 3` energy bounds, uniform ratio bounds,
   bivariate `Θ` asymptotics (`Filter.atTop ×ˢ Filter.atTop`), and joint intended-domain witnesses.

## Source-to-Lean Inventory

| Source reference (`main.tex`) | Lean declaration(s) (in `Papers.arxiv_2210_08337` unless noted) |
| :--- | :--- |
| Section 1 / Theorem 1 (L85–101) & Section 5 / Theorem 1 (restated, Eqs. (15)–(16), L733–749) | `tendsto_energy_dendrimer_div_atTop_k`, `isEquivalent_energy_dendrimer_atTop_k`, `tendsto_energy_of_isDendrimer_div_atTop_k`, `isEquivalent_energy_of_isDendrimer_atTop_k`, `tendsto_energy_dendrimer_div_atTop_l`, `isEquivalent_energy_dendrimer_atTop_l`, `tendsto_energy_of_isDendrimer_div_atTop_l`, `isEquivalent_energy_of_isDendrimer_atTop_l`, `asymptotic_behavior`, `summable_dendrimerAsympConst`, `dendrimerAsympConst_pos` |
| Section 1 / Theorem 2 (L102–108) & Section 5 / Theorem 2 (restated, Eqs. (19)–(20), L909–915) | `energy_of_isDendrimer_lt_best`, `energy_dendrimer_lt_best`, `energy_of_isDendrimer_gt_best`, `energy_dendrimer_gt_best` |
| Section 2 / Balanced-tree setup, vertex count & `B_{α,β}` | `card_eq_sum_levelCard_of_isBalancedTree` (`Charpoly.lean`), `Matrix.levelIncidence*` (`PaperLib.Combinatorics.SpectralGraph.BalancedTree`) |
| Section 2 / Theorem 3 & Eq. (1) (L125–193) | `SimpleGraph.charpoly_adjMatrix_balancedTree`, `SimpleGraph.charpoly_adjMatrix_of_isBalancedTree`, `SimpleGraph.charpoly_adjMatrix_balancedTree_eq_mul_prod`, `SimpleGraph.charpoly_adjMatrix_of_isBalancedTree_eq_mul_prod`, `SimpleGraph.signedAdjCharpoly_of_isBalancedTree` (`PaperLib.Combinatorics.SpectralGraph.BalancedTree`) |
| Section 2 / Theorem 4 & Remark 5 (L245–255) | `SimpleGraph.range_adjEigenvalues_of_isBalancedTree`, `SimpleGraph.mem_range_adjEigenvalues_iff_of_isBalancedTree`, `SimpleGraph.mem_balancedTreeActiveLevels_iff_ne_one` (`PaperLib.Combinatorics.SpectralGraph.BalancedTree`), `mem_balancedTreeActiveLevels_iff_eq_or_ne_one` (`Charpoly.lean`) |
| Section 3 / Theorem 6 & Eqs. (3)–(4) (L265–279) | `dendrimerPoly*` (`Defs.lean`), `charpoly_adjMatrix_of_isDendrimer`, `charpoly_adjMatrix_dendrimer`, `signedAdjCharpoly_*` (`Charpoly.lean`) |
| Section 3 / Eqs. (5)–(6) (`l = 1`, `l = 2`) & `l = 3` (L293–332) | `charpoly_adjMatrix_{dendrimer,of_isDendrimer}_{one,two,three}` (`Charpoly.lean`), `energy_{dendrimer,of_isDendrimer}_height_{one,two}` (`Energy.lean`) |
| Section 3 / Remark 7 (Bokhary–Tabassum, L334–337) | `dendrimerPoly_three_four_eq_bokhary_iff`, `dendrimerPoly_three_three_four_ne_bokhary` (`Charpoly.lean`) |
| Section 4 / Theorem 8 (L344–353) | `range_adjEigenvalues_{of_isDendrimer,dendrimer}{,_two}` (`Spectrum.lean`) |
| Section 4 / Eq. (7) (Dickson polynomials, L359–373) | `dendrimerPoly_eq_dickson` (`Defs.lean`), `roots_dickson_two_real`, `nodup_roots_dickson_two_real`, `roots_dendrimerPoly_of_le`, `eval_dendrimerPoly_eq_zero_iff_of_le` (`Spectrum.lean`) |
| Section 4 / Theorem 9 & Eq. (8) (L378–394) | `iUnion_rootSet_dendrimerPoly_of_le`, `range_adjEigenvalues_{of_isDendrimer,dendrimer}{,_two}_trig` (`Spectrum.lean`) |
| Section 4 / Lemma 10 & Eqs. (9)–(11) (L415–448) | `geronimusPoly*` (`Defs.lean`), `geronimusRoot`, `geronimusRoot_{gt_cos,lt_cos,rev,pos,neg,mid_eq_zero}`, `strictAnti_geronimusRoot`, `roots_dendrimerPoly_succ`, `nodup_roots_dendrimerPoly_succ`, `rootSet_dendrimerPoly_succ_of_{even,odd}` (`Spectrum.lean`) |
| Section 5 / Theorem 11 & Eqs. (12)–(14) (L465–481, L639–730) | `energy_{of_isDendrimer,dendrimer}_{two,eq_sum_sub,lt,gt}`, `absRootsSum_dendrimerPoly_add_two_sub` (`Energy.lean`) |
| Section 5 / Lemma 12 (L485–491) | `sum_abs_cos_pi_div` (`AnalyticLemmas.lean`), `absRootsSum_dendrimerPoly_of_{le,even,odd}` (`Energy.lean`) |
| Section 5 / Lemma 13 (L541–546) | `tan_pi_div_add_two_mul_cos_lt`, `sum_cos_geronimus_{upper,lower}` (`AnalyticLemmas.lean`), `absRootsSum_dendrimerPoly_succ_{lt,gt}{,_of_even,_of_odd}` (`Energy.lean`) |
| Section 5 / Lemma 14 (L752–759) | `dendrimerSeqA`, `dendrimerSeqB`, `strictMono_dendrimerSeqA`, `strictAnti_dendrimerSeqB`, `tendsto_dendrimerSeqA`, `tendsto_dendrimerSeqB` (`AnalyticLemmas.lean`) |
| Section 5 / Eqs. (17)–(18) (L856–862) | `energy_{of_isDendrimer,dendrimer}_div_{lt,gt}` (`Asymptotics.lean`) |
| Section 5 / Corollary 15 (L997–1022) | `two_lt_energy_{of_isDendrimer,dendrimer}_div`, `energy_{of_isDendrimer,dendrimer}_div_lt_const`, `isTheta_energy_dendrimer` (`Asymptotics.lean`) |

## Formalization Notes

A few minor typographical slips in the source preprint (`arXiv:2210.08337v1`) were resolved cleanly during formalization without affecting any mathematical claims:

- **Section 2, proof of Theorem 3 (`Charpoly.lean`)**: In the first block-matrix display of the proof, the `(2, 2)` diagonal block is printed as `x W_1(x) I_{n_{l-1}}` where `x Q_1(x) I_{n_{l-1}}` is intended. The formalization uses `Q_1(x)`. In addition, Remark 7's comparison with Bokhary–Tabassum (Theorem 3.5) for `P_x(d(3, k))` is directly formalized in `dendrimerPoly_three_four_eq_bokhary_iff` and `dendrimerPoly_three_three_four_ne_bokhary`.
- **Section 4, Theorem 8 (`Spectrum.lean`)**: In the `k = 2` branch of Theorem 8, the polynomials `W_{l, l+1}(x, k)` and `W_{l, l}(x, k)` are printed with the parameter `k` where `2` is intended; the formalization (`range_adjEigenvalues_of_isDendrimer_two`, `range_adjEigenvalues_dendrimer_two`) uses `2`.
- **Section 4, Geronimus polynomial recurrence (`Defs.lean`)**: In the recurrence for `G_j(x, a)` (`j ≥ 3`), the term `G_{j-2}(x, c)` is printed with a stray parameter `c` where `a` is intended; `geronimusPoly` uses `a`.
- **Section 5, proof of Theorem 11 (`Energy.lean`)**: In the telescoping rewrite of `E(d(l, k))`, `(k - 1) Ψ(W_{l, k}(x, k))` is printed where `(k - 1) Ψ(W_{l, l}(x, k))` is intended; the formalization uses the index `l`.
- **Section 5, proof of Corollary 15 (`Asymptotics.lean`)**: In the `l = 1` case of the proof, `d(2, k)` is printed in place of `d(1, k)`; the formalization handles `d(1, k)` directly.
