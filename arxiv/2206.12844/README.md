# Formalization of *Schröder T-quasigroups* (`arXiv:2206.12844v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern the compiled LaTeX source `main.tex` (strictly prior to `\end{document}`, dated 2022-06-26, `arXiv:2206.12844v1`). Text appearing after `\end{document}` is uncompiled and excluded.

---

### 1. Subsection 1.2: Missing Domain Restrictions in the `GF(2^r)` Example

- **Source location**: `main.tex`, Subsection 1.2, Example 1 (lines 229–236).
- **Note**: The example defines `x * y = a · x + (a + 1) · y` over `GF(2^r)` for an unrestricted element `a ∈ GF(2^r)` and states that `(GF(2^r), *)` is an idempotent medial Schröder quasigroup. When `a = 0`, the operation reduces to `x * y = y`, which violates right cancellation when `|GF(2^r)| > 1`; when `a = 1`, it reduces to `x * y = x`, violating left cancellation. Consequently, over `GF(2)` (`r = 1`), no choice of `a` defines a quasigroup.
- **Lean counterexamples**: `Papers.arxiv_2206_12844.not_isRightQuasigroup_fieldAffineMagma_zero`, `Papers.arxiv_2206_12844.not_isLeftQuasigroup_fieldAffineMagma_one`, `Papers.arxiv_2206_12844.zmod2_fieldAffineMagma_not_quasigroup`, `Papers.arxiv_2206_12844.galoisField_two_one_fieldAffineMagma_not_quasigroup`, and `Papers.arxiv_2206_12844.galoisField_two_pow_fieldAffineMagma_counterexample` in `Papers/arxiv_2206_12844/SchroderIdentities.lean`.
- **Amended formalization**: Assuming `a ≠ 0` and `a ≠ 1` (which is satisfiable over `GaloisField 2 r` whenever `2 ≤ r`), `Papers.arxiv_2206_12844.gfTwoPowQuasigroup` yields a genuine idempotent medial Schröder T-quasigroup (`gfTwoPowQuasigroup_isIdempotent`, `gfTwoPowQuasigroup_isMedial`, `gfTwoPowQuasigroup_isSchroder`, `exists_gfTwoPow_schroder`).

### 2. Subsection 1.2: Swapped Identities on the Order-4 Comparison Tables

- **Source location**: `main.tex`, Subsection 1.2, lines 265–287.
- **Note**: The accompanying text (lines 267–268) states that the first order-4 table `(Q, *)` satisfies the Schröder identity `(x · y) · (y · x) = x` and fails Stein's third identity `(x · y) · (y · x) = y`, while the second table `(Q, ∘)` satisfies Stein's third identity and fails Schröder's identity. In fact, the two tables satisfy the opposite identities: `(0 * 1) * (1 * 0) = 1 * 2 = 1 ≠ 0` for `(Q, *)` (which satisfies Stein's third identity), while `(0 ∘ 1) ∘ (1 ∘ 0) = 2 ∘ 3 = 0 ≠ 1` for `(Q, ∘)` (which satisfies Schröder's identity).
- **Lean verification**: `Papers.arxiv_2206_12844.ast4_isSteinThird`, `Papers.arxiv_2206_12844.ast4_not_isSchroder`, `Papers.arxiv_2206_12844.circ4_isSchroder`, and `Papers.arxiv_2206_12844.circ4_not_isSteinThird` in `Papers/arxiv_2206_12844/SchroderIdentities.lean`.

### 3. Subsection 1.3: Printed Order-12 Cayley Table Fails `x(y · yx) = y`

- **Source location**: `main.tex`, Subsection 1.3, lines 378–393.
- **Note**: The 12×12 Cayley table listed among quasigroups satisfying `x(y · yx) = y` defines a valid quasigroup, but violates `x(y · yx) = y` at `(x, y) = (0, 0)` since `0 * (0 * (0 * 0)) = 0 * (0 * 1) = 0 * 0 = 1 ≠ 0`. Note that the Subsection 1.3 existence lemma (Lemma 3, lines 404–413) does not depend on this table (as `12 = 3 · 4` is formed by direct product of the valid order-3 and order-4 tables) and holds as stated.
- **Counterexample and formalization**: `Papers.arxiv_2206_12844.not_isXYYX_xyyx12Invalid` refutes the printed table, while `Papers.arxiv_2206_12844.isXYYX_xyyx3_prod_xyyx4`, `Papers.arxiv_2206_12844.exists_isXYYX_card_eq_twelve`, and `Papers.arxiv_2206_12844.exists_isXYYX_card_eq_pow_prod` establish the valid order-12 construction and full Subsection 1.3 spectrum in `Papers/arxiv_2206_12844/XYYXSpectrum.lean`.

### 4. Subsection 1.4: Printed Cayley Tables of Orders 6–10 and Order-Spectrum Lemma

- **Source location**: `main.tex`, Subsection 1.4, Cayley tables (lines 439–501) and Lemma 4 (lines 504–513).
- **Note**:
  1. The five printed Cayley tables of orders `6, 7, 8, 9, 10` (lines 439–501) are valid quasigroups, but each violates Stein's third identity `xy · yx = y` at `(0, 0)` because `0 * 0 = 1` and `1 * 1 = 1`, yielding `(0 * 0) * (0 * 0) = 1 ≠ 0`.
  2. Lemma 4 (lines 504–513) asserts that quasigroups with `xy · yx = y` exist for all products `4^{n_1} · 5^{n_2} · 6^{n_3} · 7^{n_4} · 8^{n_5} · 9^{n_6} · 10^{n_7} · 13^{n_8} · 17^{n_9} · 29^{n_{10}}`. However, for any finite magma `(Q, ·)` satisfying `(x · y) · (y · x) = y`, the map `(x, y) ↦ (x · y, y · x)` generates a free `ℤ/4ℤ`-action on `{(x, y) ∈ Q × Q | x ≠ y}`, forcing `|Q| ≡ 0` or `1 (mod 4)`. Consequently, no magma or quasigroup of order `6`, `7`, or `10` (or any `n ≡ 2, 3 (mod 4)`) satisfies Stein's third identity.
- **Lean counterexamples**: `Papers.arxiv_2206_12844.not_isSteinThird_stein6Invalid` through `Papers.arxiv_2206_12844.not_isSteinThird_stein10Invalid`, `Papers.arxiv_2206_12844.IsSteinThird.card_mod_four`, `Papers.arxiv_2206_12844.not_exists_isSteinThird_card_mod_four_ne`, `Papers.arxiv_2206_12844.not_exists_isSteinThird_card_eq_six`, `Papers.arxiv_2206_12844.not_exists_isSteinThird_card_eq_seven`, `Papers.arxiv_2206_12844.not_exists_isSteinThird_card_eq_ten`, and `Papers.arxiv_2206_12844.not_forall_exists_isSteinThird_paper_spectrum` in `Papers/arxiv_2206_12844/SteinSpectrum.lean`.
- **Amended formalization**: Using the valid Cayley tables of orders `4`, `5`, and `8` (`Papers.arxiv_2206_12844.isSteinThird_stein4`, `Papers.arxiv_2206_12844.isSteinThird_stein5`, and `Papers.arxiv_2206_12844.isSteinThird_stein8Valid`), a non-medial T-quasigroup of order `9` on `ZMod 3 × ZMod 3` (`Papers.arxiv_2206_12844.isSteinThird_tQuasigroup_stein9`), and the medial T-quasigroups of orders `13, 17, 29`, `Papers.arxiv_2206_12844.exists_isSteinThird_card_eq_pow_prod` establishes existence for all products `4^{n_1} · 5^{n_2} · 8^{n_3} · 9^{n_4} · 13^{n_5} · 17^{n_6} · 29^{n_7}`.

### 5. Subsection 2.1: Missing Order-Sign Hypothesis in the Generalized Associativity Characterization and `GL(3, 2)` Example

- **Source location**: `main.tex`, Subsection 2.1, Theorem 2 (lines 523–561), Corollary 1 (lines 563–568), and Example 3 (lines 570–625).
- **Discrepancy (Theorem 2 & Corollary 1)**: In the proof of Theorem 2 (lines 549–552), the necessary identity `ψ^{-7} = I` (where `I x = -x`) is squared to `ψ^{14} = ε` and `φ^7 = ε`, and the stated `⇐` direction of both Theorem 2 and Corollary 1 retains only `φ^7 = ε` and `ψ^{14} = ε` alongside `φ = ψ^{-2}` and `φ ψ + ψ φ = 0` (or `(Q, +)` being an abelian 2-group). Those weaker conditions are insufficient: on the abelian 2-group `Q = ZMod 2 × ZMod 2` with `φ = id` and `ψ(a, b) = (b, a)` (order `2`), all stated hypotheses (including mediality) hold, yet `(y · z) · (z · (x · y)) = x` fails at `x = (0, 0)`, `y = (1, 0)`, `z = (0, 0)`.
- **Counterexample and formalization**: `Papers.arxiv_2206_12844.kleinSwapCounterexample_refutes_converse` refutes the unguarded reverse direction in `Papers/arxiv_2206_12844/TQuasigroupGenAssoc.lean`. The sharp characterizations `Papers.arxiv_2206_12844.isSchroderGenAssoc_tQuasigroup_iff`, `Papers.arxiv_2206_12844.isSchroderGenAssoc_tQuasigroup_iff_twoGroup`, and `Papers.arxiv_2206_12844.isSchroderGenAssoc_medial_tQuasigroup_iff` strengthen `φ^7 = id, ψ^{14} = id` to `ψ^7 = I` (equivalently `ψ^7 = id` together with `∀ x, x + x = 0`).
- **Discrepancy (`GL(3, 2)` Example)**:
  1. Line 582 prints `4 + 3 = 1` (`(0, 1, 1) + (0, 1, 0) = (0, 0, 0)`) in the addition table of `(Z₂³, +)` instead of `2` (`(0, 0, 1)`), verified in `Papers.arxiv_2206_12844.gl32_line582_addition_refutation`.
  2. Lines 595–608 give `3 × 3` matrices over `ZMod 2` satisfying `φ = ψ^3` (hence `ψ = φ^{-2}`) rather than `φ = ψ^{-2}` as written on line 606. Consequently, `x ∘ y = φ x + ψ y` (`Papers.arxiv_2206_12844.gl32PrintedTbl`, `TQuasigroup gl32PhiEquiv gl32PsiEquiv 0`) fails generalized associativity (`Papers.arxiv_2206_12844.gl32PrintedTbl_not_isSchroderGenAssoc`, `Papers.arxiv_2206_12844.gl32PhiPsi_not_isSchroderGenAssoc`), whereas swapping the roles of `φ` and `ψ` to `x ∘' y = ψ x + φ y` yields a valid medial T-quasigroup satisfying `IsSchroderGenAssoc` (`Papers.arxiv_2206_12844.gl32PsiPhi_isMedial`, `Papers.arxiv_2206_12844.gl32PsiPhi_isSchroderGenAssoc`).

### 6. Minor Typographical Notes

- **Subsection 2.1, Example 3, line 571**: The prose writes that `GL(3, 2)` has order `8` and `|Aut(GL(3, 2))| = 168`; the intended values are `|(Z_2^3, +)| = 8` and `|Aut(Z_2^3)| = |GL(3, 2)| = 168`.
- **Subsection 2.4, Example 11, line 826**: The check equation prints `y = y (mod 65)` at the end of the modulus-`29` verification; the modulus-`29` T-quasigroup `x · y = 8x + 20y (mod 29)` itself is valid and verified in `Papers.arxiv_2206_12844.ex11ZMod29` (`Papers/arxiv_2206_12844/TQuasigroupLaws.lean`).

## Source & Attribution

- **Title**: *Schröder T-quasigroups*
- **Author**: V. A. Shcherbacov (Victor Shcherbacov)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: [https://arxiv.org/abs/2206.12844v1](https://arxiv.org/abs/2206.12844v1) (`arXiv:2206.12844v1`, dated 2022-06-26)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/); legal code: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Adaptation / Provenance Notice**: This Lean 4 formalization (`Papers/arxiv_2206_12844.lean`, `Papers/arxiv_2206_12844/*.lean`) and its accompanying documentation (`README.md`) are an AI-generated adaptation of the mathematical definitions, theorems, proofs, and examples from the source preprint. No endorsement by or affiliation with the original author is implied.

## Scope

This formalization covers all compiled mathematical definitions, lemmas, theorems, corollaries, and examples of `main.tex` (strictly prior to `\end{document}`). All paper declarations reside strictly inside `namespace Papers.arxiv_2206_12844`.

Where a statement or printed Cayley table in the preprint exhibits a mathematical discrepancy, the formalization provides a compiling Lean counterexample on genuine mathematical carriers together with the sharp amended theorem; see [Formalization Notes](#formalization-notes) for details.

## Module Overview & Section Mapping

### Upstream Reusable Carriers (`PaperLib/`)

- `PaperLib/Algebra/Loop/Basic.lean`: `Quasigroup`, `Loop`, product quasigroups, and basic division/cancellation laws.
- `PaperLib/Algebra/TQuasigroup/Basic.lean`: `Quasigroup.IsLeftQuasigroup`, `Quasigroup.IsRightQuasigroup`, `Quasigroup.IsBirkhoffEquational`, `Quasigroup.IsMedial`, `Quasigroup.IsIdempotent`, diagonal-division identity criteria, unbundled `Quasigroup.IsTQuasigroup`/`Quasigroup.IsAffineOp`, and bundled `TQuasigroup φ ψ a`.
- `PaperLib/Combinatorics/LatinSquare/Orthogonality.lean`: `LatinSquare`, `LatinSquare.transpose`, and `LatinSquare.Orthogonal`.

### Paper Modules (`Papers/arxiv_2206_12844/`)

| Source Section | Module | Main Contents |
|:--- |:--- |:--- |
| Section 1 (Defs 1–7, Eqs. `(2)`–`(11)`, Lemma 2) | `Defs.lean` | `IsClassicalSchroderGenAssoc`, `IsSchroderGenAssoc`, `IsSchroder`, `IsSteinThird`, `IsXYYX`, equational equivalences, binary/`Pi`/`PUnit` product preservation, `zmodMulAddEquiv` |
| Finite Cayley-table & field-affine carriers | `FinTable.lean` | `FinTableQuasigroup`, `ofFinTable`, `ofFinTableAuto`, decidable equational reductions, `FieldAffineMagma` |
| Subsections 1.1–1.2 (Table 1, Pushkashu characterization, 2-groups, Lemma 1, Theorem 1, `GF(2^r)`, order-5 Stein & order-4 comparison tables) | `SchroderIdentities.lean` | `table1Tbl` non-loop witness, left/right-identity & diagonal-division exponent-2 group theorems (+ nontrivial witness), square/commutator cancellation, `v ≡ 0, 1 (mod 4)` proof, repaired `GF(2^r)` family & sharpness counterexamples, order-5 Stein & order-4 comparison tables |
| Subsection 1.2 (nonexistence of order-5 Schröder quasigroups) | `OrderFiveSchroder.lean` | `not_exists_isSchroder_finFive`, `not_isSchroder_of_card_eq_five` via involution conjugation and verified MRV search |
| Subsection 1.3 (`x(y · yx) = y` tables & spectrum) | `XYYXSpectrum.lean` | Valid `IsXYYX` tables (orders `3, 4, 5, 7, 8, 9, 11`), order-12 refutation & product repair, order-23 T-quasigroup, `exists_isXYYX_card_eq_pow_prod` |
| Subsection 1.4 (`xy · yx = y` tables, obstruction & repaired spectrum) | `SteinSpectrum.lean` | Valid tables (orders `4, 5`), refutation of printed tables `6..10`, self-orthogonality (`IsSteinThird` & `IsSchroder`), `IsSteinThird.card_mod_four`, refutation of orders `6, 7, 10` & literal 10-generator spectrum, valid order-8 table & order-9 non-medial T-quasigroup, orders `13, 17, 29`, repaired spectrum over `{4, 5, 8, 9, 13, 17, 29}` |
| Subsection 2.1 (generalized associativity in T-quasigroups & `GL(3, 2)` example) | `TQuasigroupGenAssoc.lean` | `IsSchroderGenAssoc` forward theorem, `ZMod 2 × ZMod 2` converse counterexample, repaired iff characterizations (pointwise, `AddMonoid.End`, abelian 2-group, medial), `GL(3, 2)` analysis |
| Subsections 2.2–2.4 (`IsSchroder`, `IsXYYX`, `IsSteinThird` in T-quasigroups & modular examples) | `TQuasigroupLaws.lean` | `IsSchroder` characterizations (+ nontrivial medial witness), `IsXYYX` characterizations + automatic mediality (`ZMod 15, 23, 161`), `IsSteinThird` characterizations (`ZMod 5, 13, 17, 29, 65`) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2206_12844
```
