# Representability of the Direct Sum of $q$-Matroids (`arXiv:2211.11626`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Heide Gluesing-Luerssen and Benjamin Jany, *"Representability of the Direct Sum of $q$-Matroids"*, `arXiv:2211.11626` (DOI `10.1007/s10801-025-01438-y`, Journal of Algebraic Combinatorics, 2025).

All compiled definitions, examples, remarks, propositions, and theorems from `main.tex` are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2211_11626`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. Two boundary discrepancies at rank $k = 1$ (and $k = 0$) in `P-PavDS` and `T-SuppCPerp` are documented with verified counterexamples and sharp repairs (`k ≠ 1` and `2 ≤ k`) in [Formalization Notes](#formalization-notes); all downstream results apply these at $k = 2$ and hold unconditionally. The open questions stated in `Open Problem` (`main.tex`, lines 898–905) are posed as open research questions in the paper rather than theorems.

## Source & Attribution

- **Title**: *Representability of the Direct Sum of $q$-Matroids*
- **Author(s)**: Heide Gluesing-Luerssen, Benjamin Jany
- **Copyright**: Copyright © 2025 Heide Gluesing-Luerssen, Benjamin Jany (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.11626 (`arXiv:2211.11626v2`); DOI: https://doi.org/10.1007/s10801-025-01438-y; Journal of Algebraic Combinatorics (Rank #208)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/arxiv_2211_11626.lean`](Papers/arxiv_2211_11626/) (`Papers.arxiv_2211_11626`): umbrella module re-exporting all five modules.
- [`Defs.lean`](Papers/arxiv_2211_11626/Defs.lean): coordinate splitting `prodFinFunEquiv`, block-diagonal/concatenated matrix constructors (`blockDiagMatrix`, `appendZeroCols`, `appendCols`), cryptomorphism uniqueness (`ext_of_isDep_iff`, `ext_of_isCircuit_iff`, `ext_of_isOpen_iff`), representability bridges, `IsPaving`, and `exists_matrix_of_colSupport_eq`.
- [`DirectSumBackground.lean`](Papers/arxiv_2211_11626/DirectSumBackground.lean): uniform $q$-matroid representability (`E-UnifRepr`), classical vs. $q$-matroid direct sums and block-diagonal failure (`R-DirSumClassMatr`), excess-set rank formulas (`T-DirSum`), loop-space lifting (`R-M1prime`), and property-space strictness witnesses (`R-DSPropSpaces`).
- [`PavingObstruction.lean`](Papers/arxiv_2211_11626/PavingObstruction.lean): paving $q$-matroids from subspace families (`E-Pav`), $k$-dimensional circuits of direct sums (`P-PavDS` + rank-`1` counterexample and `k ≠ 1` repair), block-diagonal representability (`T-DSReprMat`), and dual rank-support obstruction (`T-SuppCPerp` + rank-`1` counterexample and `2 ≤ k` repair).
- [`NonRepresentableCounterexample.lean`](Papers/arxiv_2211_11626/NonRepresentableCounterexample.lean): binary $4$-dimensional rank-`2` spread $q$-matroid `M₁` over $\mathbb{F}_4$ whose direct sum `M₁ ⊕ M₁` is non-representable over every field extension $K / \mathbb{F}_2$ (`E-DSNonRepr1`).
- [`ExtensionBoundExample.lean`](Papers/arxiv_2211_11626/ExtensionBoundExample.lean): degree-`4` representability threshold for `U_{1,2}(F) ⊕ U_{1,2}(F)` (`E-DSNonRepr3`) and rank formula / representability preservation for `(free F E₁).directSum M₂` (Section 3 Proposition `free ⊕ M₂`).

## Correspondence with `main.tex`

| Source label (`main.tex` lines) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| `D-qMatroid` (L221–234) | `QMatroid`, `isFlat_iff_maximal_rk_eq` | Canonical `QMatroid` in `PaperLib.Combinatorics.QMatroid.Basic`; maximal-rank flat equiv in `Defs.lean`. |
| `R-Crypto` (L238–243) | `QMatroid.ext_of_isIndep_iff`, `ext_of_isDep_iff`, `ext_of_isCircuit_iff`, `ext_of_isOpen_iff`, `QMatroid.ext_of_isCyclicFlat` | Cryptomorphisms for independent spaces, dependent spaces, circuits, open spaces, and cyclic flats. |
| `T-ReprqMatr` (L249–266) | `QMatroid.ofMatrix`, `exists_matrix_rowSpace_eq`, `ofMatrix_eq_of_span_range_eq`, `exists_fullRowRank_ofMatrix_eq`, `isRepresentable_iff_exists_eq_ofMatrix` | Canonical `ofMatrix`/`IsRepresentable` in `PaperLib.Combinatorics.QMatroid.Representable` plus matrix bridges in `Defs.lean`. |
| `E-UnifRepr` (L274–284) | `uniform_zero_eq_trivial`, `trivial_isRepresentable`, `uniform_finrank_eq_free`, `free_isRepresentable`, `ofMatrix_eq_uniform_iff_forall_rank_mul_transpose`, `ofMatrix_uniform_singleton_bound`, `ofMatrix_mooreMatrix_eq_uniform`, `uniform_isRepresentable_iff` | Proves `U_{k,n}(F)` (`0 < k < n`) is `K`-representable iff `n ≤ [K : F]` via MRD codes and Moore matrices (`DirectSumBackground.lean`). |
| `R-DirSumClassMatr` (L297–329) | `classical_disjointSum_indep_iff`, `classical_disjointSum_isCircuit_iff`, `classical_disjointSum_isFlat_iff`, `classical_disjointSum_isCyclic_iff`, `classical_disjointSum_isRepresentableOver`, `classical_sum_vectorMatroid_eq_fromBlocks`, `exists_blockDiagMatrix_ne_of_same_qMatroid` | Parts (a)–(e) for classical matroids and explicit failure of block-diagonal representability for `U_{1,2}(F₂)` over `F₄`. |
| `Nota` (L339–347) | `prodFinFunEquiv`, `blockDiagMatrix`, `appendZeroCols`, `appendCols` | Coordinate splitting `(Fin n₁ → F) × (Fin n₂ → F) ≃ₗ[F] (Fin (n₁ + n₂) → F)` (`Defs.lean`). |
| `T-DirSum` (L351–374) | `QMatroid.liftFst`, `QMatroid.liftSnd`, `QMatroid.directSum`, `directSum_rk_coe_int_eq_sInf_excessSet`, `directSum_rk_coe_int_eq_sInf_le`, `directSum_isDep_iff_exists_excessSet`, `QMatroid.directSum_isCircuit_iff_minimal_excessSet` | Excess-set and integer-valued direct-sum rank formulas `(e-rho)` and `(e-rhoDSAlt)`. |
| `T-DirSumProp` (L379–385) | `QMatroid.liftFst_rk_map_inl`, `QMatroid.liftSnd_rk_map_inl`, `QMatroid.liftSnd_rk_map_inr`, `QMatroid.liftFst_rk_map_inr`, `QMatroid.directSum_rk_prod`, `QMatroid.directSum_rank` | Additivity on product spaces and ambient rank from `PaperLib.Combinatorics.QMatroid.Union`. |
| `R-M1prime` (L391–403, L822–823) | `directSum_trivial_right_eq_liftFst`, `trivial_directSum_left_eq_liftSnd`, `liftFst_ofMatrix_eq`, `directSum_trivial_right_ofMatrix_eq`, `IsRepresentable.liftFst`, `IsRepresentable.liftSnd`, `IsRepresentable.directSum_trivial_right`, `IsRepresentable.trivial_directSum_left` | Loop-space lifting represented by `(G | 0)` and preservation of representability (`DirectSumBackground.lean`). |
| `R-DSPropSpaces` (L413–422) | `directSum_uniform_one_zmod_two_isIndep_strict`, `directSum_uniform_one_zmod_two_isFlat_strict`, `directSum_uniform_one_zmod_two_isCircuit_isOpen_strict`, `directSum_propSpaces_summary` | Strictness witnesses for independent spaces, flats, circuits, and open spaces, vs. equality for cyclic flats (`DirectSumBackground.lean`). |
| `D-Pav` (L442–444, L479) | `IsPaving`, `isPaving_iff_forall_isDep`, `isCircuit_rk_add_one_eq_finrank` | Paving predicate and circuit rank identity (`Defs.lean`). |
| `E-Pav` (L450–461) | `ofPavingFamily`, `ofPavingFamily_rank`, `ofPavingFamily_isIndep_iff`, `ofPavingFamily_isCircuit_iff`, `ofPavingFamily_isPaving` | Paving $q$-matroids from $k$-subspace families with pairwise intersection dim `≤ k - 2` (`PavingObstruction.lean`). |
| `P-PavDS` (L467–508) | `directSum_isCircuit_finrank_ge_of_isPaving`, `directSum_isCircuit_finrank_eq_iff_of_isPaving`, `paving_directSum_isCircuit_finrank_eq_one_counterexample` | Lower bound holds for all `k`; equality holds sharply for `k ≠ 1`, refuted at `k = 1` (see [Formalization Notes](#formalization-notes)). |
| `T-DSReprMat` (L513–551) | `directSum_isRepresentable_exists_blockDiagMatrix`, `directSum_isRepresentable_exists_blockDiagMatrix'`, `isRepresentable_components_of_directSum` | Block-diagonal normal form for any `K`-representation of `M₁ ⊕ M₂` (`PavingObstruction.lean`). |
| `D-Supp` (L560–566) | `RankMetric.colSupport`, `RankMetric.vectorRankWeight`, `exists_matrix_of_colSupport_eq` | Canonical rank support and rank weight from `PaperLib.InformationTheory.Coding` (`Defs.lean`). |
| `T-SuppCPerp` (L570–606) | `directSum_ne_ofMatrix_blockDiagMatrix_of_isPaving`, `suppCPerp_rank_one_counterexample` | Dual rank-support obstruction holds sharply for `2 ≤ k`, refuted at `k = 1` (see [Formalization Notes](#formalization-notes)). |
| `E-DSNonRepr1` (L611–679) | `g₁Matrix`, `g₁MatrixConj`, `pavingSpreadSet`, `ofMatrix_g₁Matrix_eq_ofPavingFamily`, `ofMatrix_eq_g₁Matrix_iff`, `directSum_g₁Matrix_not_isRepresentable`, `exists_galoisField_four_directSum_nonRepresentable`, `exists_galoisField_four_directSum_nonRepresentable_galoisField` | `M₁ = ofMatrix (ZMod 2) (g₁Matrix ω)` is `F₄`-representable yet `M₁ ⊕ M₁` is non-representable over every field extension `K / ZMod 2` (`NonRepresentableCounterexample.lean`). |
| `E-DSNonRepr3` (L687–813) | `ofMatrix_one_alpha_eq_uniform_one_two`, `uniform_one_two_isRepresentable_of_two_le_finrank`, `directSum_uniform_one_two_rk_finrank_one`, `directSum_uniform_one_two_rk_finrank_two`, `directSum_uniform_one_two_isDep_iff`, `directSum_uniform_one_two_repr_normal_form`, `directSum_uniform_one_two_not_isRepresentable_of_finrank_lt_four`, `ofMatrix_one_z_zSq_eq_directSum_uniform_one_two`, `directSum_uniform_one_two_isRepresentable_iff`, `directSum_uniform_one_two_zmod_galoisField_witness` | `U_{1,2}(F)` is representable for `2 ≤ [K : F]`, while `U_{1,2}(F) ⊕ U_{1,2}(F)` is `K`-representable iff `4 ≤ [K : F]` (`ExtensionBoundExample.lean`). |
| Prop `free ⊕ M₂` (L828–893) | `free_directSum_rk_eq`, `free_directSum_ofMatrix_eq`, `IsRepresentable.free_directSum` | Rank formula `(e-rhoDSG)`, `blockDiagMatrix 1 G₂` representation, and `K`-representability preservation (`ExtensionBoundExample.lean`). |
| `Open Problem` (L898–905) | Open research questions (no claim to formalize) | Asks for a general characterization of representability and minimal extension degree of `M₁ ⊕ M₂`. |

## Verification

Verified on a single frozen commit using:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2211_11626'
lake exe axioms --module 'Papers.arxiv_2211_11626'
```

All declarations compile with zero `sorry`s, pass all linters and module-system checks, and depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records statement discrepancies identified during the formalization of:

> Heide Gluesing-Luerssen and Benjamin Jany, *"Representability of the Direct Sum of $q$-Matroids"*, `arXiv:2211.11626` (DOI `10.1007/s10801-025-01438-y`).

Line numbers refer to `main.tex`. Each discrepancy below is accompanied by a verified counterexample and a sharp repair proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2211_11626/PavingObstruction.lean`. All downstream results in the paper invoke these theorems at rank $k = 2$ and remain unconditionally valid.

---

### 1. Proposition `P-PavDS` (`main.tex`, lines 467–508)

- **Compiled source claim**: Let $\mathcal{M}_i = (\mathbb{F}^{n_i}, \rho_i)$ ($i = 1, 2$) be paving $q$-matroids with $\rho_1(\mathcal{M}_1) = \rho_2(\mathcal{M}_2) = k$, and set $\mathcal{M} = \mathcal{M}_1 \oplus \mathcal{M}_2$. Then every circuit $C$ of $\mathcal{M}$ has dimension at least $k$, and
  $$\{C \in \mathcal{C}(\mathcal{M}) \mid \dim C = k\} = \{C_1 \oplus 0 \mid C_1 \in \mathcal{C}(\mathcal{M}_1),\ \dim C_1 = k\} \cup \{0 \oplus C_2 \mid C_2 \in \mathcal{C}(\mathcal{M}_2),\ \dim C_2 = k\}.$$
- **Discrepancy**: While the lower bound $\dim C \ge k$ (`Papers.arxiv_2211_11626.directSum_isCircuit_finrank_ge_of_isPaving`) holds for every $k \in \mathbb{N}$, the characterization of $k$-dimensional circuits fails at $k = 1$ whenever both $\mathcal{M}_1$ and $\mathcal{M}_2$ contain loops ($1$-dimensional subspaces of rank $0$). In the proof at lines 500–501, the conditions $\rho_1(\pi_1(C)) = k - 1$ and $\rho_2(\pi_2(C)) = 0$ do not force $\pi_2(C) = 0$ when $k = 1$, because in a rank-$1$ paving $q$-matroid a $1$-dimensional circuit has rank $0$.
- **Verified counterexample**: `Papers.arxiv_2211_11626.paving_directSum_isCircuit_finrank_eq_one_counterexample` (`Papers/arxiv_2211_11626/PavingObstruction.lean`). Taking $\mathbb{F} = \mathbb{F}_2$ (`ZMod 2`), $n_1 = n_2 = 2$, and $\mathcal{M}_1 = \mathcal{M}_2 = \mathcal{M}_{G_0}$ with $G_0 = \begin{pmatrix} 0 & 1 \end{pmatrix}$, both summands are paving $q$-matroids of rank $1$. Yet the diagonal line $C = \langle ((1, 0), (1, 0)) \rangle \le \mathbb{F}_2^2 \times \mathbb{F}_2^2$ has $\dim C = 1$, $\rho_1(\pi_1(C)) = \rho_2(\pi_2(C)) = 0$, and is a $1$-dimensional circuit of $\mathcal{M}_1 \oplus \mathcal{M}_2$ not of the form $C_1 \oplus 0$ or $0 \oplus C_2$.
- **Sharp repair**: Requiring $k \neq 1$ (`Papers.arxiv_2211_11626.directSum_isCircuit_finrank_eq_iff_of_isPaving`) is both necessary and sufficient (at $k = 0$, both sides are empty since the zero subspace is never a circuit).

---

### 2. Theorem `T-SuppCPerp` (`main.tex`, lines 570–606)

- **Compiled source claim**: For $i = 1, 2$, let $G_i \in \mathbb{F}_{q^m}^{k \times n_i}$ have rank $k$ such that $\mathcal{M}_i = \mathcal{M}_{G_i}$ are paving. If there exist $v_i \in \ker G_i$ with $\mathrm{wt}_{\mathrm{rk}}(v_1) = \mathrm{wt}_{\mathrm{rk}}(v_2) = k$ and $\mathrm{supp}(v_1) = \mathrm{supp}(v_2)$, then $\mathcal{M}_1 \oplus \mathcal{M}_2$ is not represented by $G = \mathrm{diag}(G_1, G_2)$.
- **Discrepancy**: The proof at lines 586 and 602 invokes Proposition `P-PavDS` at rank $k$ to rule out mixed circuits of dimension $k$, which fails at $k = 1$ (and trivially at $k = 0$, where $G_i$ has zero rows, $v_i = 0$ has rank-weight $0$, and both $\mathcal{M}_1 \oplus \mathcal{M}_2$ and $\mathcal{M}_G$ are the trivial $q$-matroid).
- **Verified counterexample**: `Papers.arxiv_2211_11626.suppCPerp_rank_one_counterexample` (`Papers/arxiv_2211_11626/PavingObstruction.lean`). For $k = 1$ ($0 < k$) over $\mathbb{F} = \mathbb{F}_{q^m} = \mathbb{F}_2$ (`ZMod 2`) with $n_1 = n_2 = 2$, $G_1 = G_2 = \begin{pmatrix} 0 & 1 \end{pmatrix}$, and $v_1 = v_2 = (1, 0)$, every hypothesis of `T-SuppCPerp` holds ($\mathrm{rk}(G_i) = 1$, $\mathcal{M}_{G_i}$ is paving, $G_i v_i^{\mathrm{T}} = 0$, $\mathrm{wt}_{\mathrm{rk}}(v_i) = 1$, and $\mathrm{supp}(v_1) = \mathrm{supp}(v_2) = \mathbb{F}_2$), yet $\mathcal{M}_1 \oplus \mathcal{M}_2$ equals the $q$-matroid represented by $\mathrm{diag}(G_1, G_2)$.
- **Sharp repair**: Requiring $2 \le k$ (`Papers.arxiv_2211_11626.directSum_ne_ofMatrix_blockDiagMatrix_of_isPaving`) sharply repairs the theorem. Downstream Proposition `E-DSNonRepr1` (`main.tex`, lines 611–679) invokes `T-SuppCPerp` with $k = 2$ and therefore holds without modification.
