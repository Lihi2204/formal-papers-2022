# New MDS Entanglement-Assisted Quantum Codes from MDS Hermitian Self-Orthogonal Codes

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Hao Chen, *"New MDS Entanglement-Assisted Quantum Codes from MDS Hermitian Self-Orthogonal Codes"* (`arXiv:2206.13995v5`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *New MDS Entanglement-Assisted Quantum Codes from MDS Hermitian Self-Orthogonal Codes*
- **Author(s)**: Hao Chen
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2206.13995 (`arXiv:2206.13995v5`); arXiv cs.IT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
| --- | --- |
| [`Papers/arxiv_2206_13995.lean`](Papers/arxiv_2206_13995/) | Root umbrella re-exporting all 12 submodules. |
| [`Defs.lean`](Papers/arxiv_2206_13995/Defs.lean) | `l`-Galois and Hermitian hulls (`galoisHull`, `galoisHullDim`, `hermitianHull`, `hermitianHullDim`), unit-diagonal dual scaling (`galoisDual_unitDiagScale`, `hermitianDual_unitDiagScale`), fixed subfield `𝔽_q ⊂ 𝔽_{q^2}` (`fixedSubfield`), symplectic phase-space equivalence (`hermitianPhaseSpaceEquiv`), and Hermitian EAQEC stabilizer realization (`hermitianEAQECC`, `isEAQECCMDS_hermitianEAQECC_iff`) on canonical `TauCeti.IsEAQECCMDS`. |
| [`GeneratorMatrices.lean`](Papers/arxiv_2206_13995/GeneratorMatrices.lean) | Propositions 2.1 and 2.2 (`proposition_2_1_euclidean`, `proposition_2_1_hermitian`, `proposition_2_2`), unified Galois-hull dimension reduction (`exists_unitDiagScale_galoisHullDim_eq`), Theorem 2.1 (`theorem_2_1`), sharp Corollary 2.1 (`corollary_2_1`), and Corollary 2.2 (`corollary_2_2_hull`, `corollary_2_2_eaqecc`). |
| [`EAQECC.lean`](Papers/arxiv_2206_13995/EAQECC.lean) | Hermitian dual MDS invariance (`isMDS_hermitianDual_iff`), Corollary 3.1 (`corollary_3_1`, `corollary_3_1_mds`), Corollary 3.7 (`corollary_3_7`), and sharp Corollary 3.8 (`corollary_3_8` for `2 ≤ n ≤ q ^ 2 + 1`). |
| [`BallVilarCodes.lean`](Papers/arxiv_2206_13995/BallVilarCodes.lean) | Finite-field power sums (`sum_pow_eq_zero_of_not_dvd`, `sum_pow_eq_zero_of_lt`, `sum_pow_eq_neg_one_of_dvd`), GRS/extended-GRS Hermitian self-orthogonality criteria, and Ball–Vilar Hermitian self-orthogonal MDS theorems (`theorem_2_2`, `theorem_2_3`, `theorem_2_4_of_poly`, `theorem_2_4_grs`). |
| [`BallVilarCorollaries.lean`](Papers/arxiv_2206_13995/BallVilarCorollaries.lean) | Sharp Example 3.5 (`ballVilar_example_3_5_of_poly`, `ballVilar_example_3_5`), Corollary 2.3 (`corollary_2_3_part1`, `corollary_2_3_part2`, `corollary_2_3_part2_mds`), Corollary 3.2 and Table 1 Rows 1–2 (`corollary_3_2_part1`, `corollary_3_2_part2`), and Corollary 3.3 and Table 1 Row 3 (`corollary_3_3_part1`, `corollary_3_3_part2`). |
| [`CyclotomicCodes.lean`](Papers/arxiv_2206_13995/CyclotomicCodes.lean) | Subgroup power-sum vanishing (`sum_subgroup_pow_eq_zero_of_not_dvd`), Corollary 3.4 (`corollary_3_4`, `corollary_3_4_lambda`), Corollary 3.5 and Table 1 Row 7 (`corollary_3_5`), and Corollary 3.6 and Table 1 Row 8 (`corollary_3_6_of_even_dvd`, `table1_row8`, `corollary_3_6`). |
| [`Table1Row4And6.lean`](Papers/arxiv_2206_13995/Table1Row4And6.lean) | Table 1 Row 4 (`table1_row4`, `table1_row4_exact`), Row 6 (`table1_row6`), and Row 9 (`table1_row9`). |
| [`ConstacyclicBCH.lean`](Papers/arxiv_2206_13995/ConstacyclicBCH.lean) | Constacyclic BCH minimum-distance bound (`add_one_le_hammingNorm_constacyclic_of_aeval_pow_eq_zero`, `le_hammingMinDist_constacyclicCodeOfGenPoly_of_aeval_pow_eq_zero`), generator-polynomial presentation (`exists_genPoly_of_isConstacyclicCode`), and constacyclic impossibility at `k = 2` (`constacyclic_not_isMDS_hermitianSelfOrthogonal_k_eq_two`). |
| [`Table1Row5Cayley.lean`](Papers/arxiv_2206_13995/Table1Row5Cayley.lean) | Cayley unitary `[10, 5, 6]_{49}` MDS construction covering all `1 ≤ k ≤ 5` at `q = 7` (`table1_row5_q7`). |
| [`Table1Row5Odd.lean`](Papers/arxiv_2206_13995/Table1Row5Odd.lean) | Table 1 Row 5 for odd dimensions `1 ≤ k ≤ (q + 3) / 2` at `q ≥ 7` via `(q + 1)`-constacyclic BCH codes and Cayley codes (`table1_row5_odd`). |
| [`Table1Row5Even.lean`](Papers/arxiv_2206_13995/Table1Row5Even.lean) | Table 1 Row 5 at `q = 3, k = 1` (`table1_row5_q3_k1`), even dimensions `2 ≤ k ≤ (q + 1) / 2` via `𝔽_{q^2}`-rational hyperplane subcodes (`table1_row5_even`, `table1_row5_k_eq_two`), and unified Row 5 (`table1_row5`). |
| [`Errata.lean`](Papers/arxiv_2206_13995/Errata.lean) | Compiling genuine-carrier counterexamples documenting the six boundary and hypothesis refinements for `arXiv:2206.13995v5` (`errata_galoisDual_unitDiagScale_counterexample`, `errata_corollary_2_1_counterexample`, `errata_theorem_2_4_counterexample`, `errata_example_3_5_poly_counterexample`, `errata_corollary_3_3_counterexample`, `errata_corollary_3_8_counterexample`, `errata_table1_row5_counterexample`). |

## Scope & Status

All results in `arXiv:2206.13995v5`—together with the cited external MDS Hermitian self-orthogonal code constructions (Theorems 2.2–2.4, Example 3.5, and Table 1 Rows 1–9)—are formalized and proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Definitions & Symplectic EAQEC Realization)**: coordinatewise unit scaling of Galois and Hermitian duals (`galoisDual_unitDiagScale`, `hermitianDual_unitDiagScale`), symplectic embedding `(ι → 𝔽_{q^2}) ≃ₗ[𝔽_q] (ι → 𝔽_q) × (ι → 𝔽_q)` (`hermitianPhaseSpaceEquiv`), and exact parameter/MDS characterization of `hermitianEAQECC`.
- **Section 2 (Hull Scaling & Ball–Vilar Prerequisites)**: Propositions 2.1–2.2 (`proposition_2_1_euclidean`, `proposition_2_1_hermitian`, `proposition_2_2`), Theorem 2.1 (`theorem_2_1`), Corollary 2.1 (`corollary_2_1`, with sharp non-divisibility hypothesis), Corollary 2.2 (`corollary_2_2_hull`, `corollary_2_2_eaqecc`), Theorems 2.2–2.4 (`theorem_2_2`, `theorem_2_3`, `theorem_2_4_of_poly`, `theorem_2_4_grs`), Example 3.5 (`ballVilar_example_3_5_of_poly`, `ballVilar_example_3_5`), and Corollary 2.3 (`corollary_2_3_part1`, `corollary_2_3_part2`, `corollary_2_3_part2_mds`).
- **Section 3 (MDS EAQEC Constructions & Table 1 Rows 1–9)**: Corollaries 3.1–3.8 (`corollary_3_1`, `corollary_3_1_mds`, `corollary_3_2_part1`, `corollary_3_2_part2`, `corollary_3_3_part1`, `corollary_3_3_part2`, `corollary_3_4`, `corollary_3_4_lambda`, `corollary_3_5`, `corollary_3_6`, `corollary_3_7`, `corollary_3_8`), Table 1 Rows 1–9 (`table1_row4`, `table1_row4_exact`, `table1_row5`, `table1_row6`, `table1_row8`, `table1_row9`), and full proofs of the cited constacyclic BCH and Cayley unitary / hyperplane-subcode Row 5 constructions (`Table1Row5Cayley.lean`, `Table1Row5Odd.lean`, `Table1Row5Even.lean`).

## Formalization Notes

Six boundary and hypothesis discrepancies in `arXiv:2206.13995v5` (`main.tex`) were identified during formalization; each is accompanied by a compiling standard-Lean-axioms counterexample in [`Errata.lean`](Papers/arxiv_2206_13995/Errata.lean) and a sharp formalized statement:

1. **Scaling exponent of the $l$-Galois dual (`main.tex:43`, `arXiv:2206.13995v5`)**:
   - Line 43 defines $\mathbf{C}^{\perp_l} = \{\mathbf{c} : \sum_{i=1}^n c_i x_i^{p^l} = 0,\; \forall \mathbf{x} \in \mathbf{C}\}$ and states $(\mathbf{v} \cdot \mathbf{C})^{\perp_l} = \mathbf{v}^{-p^e} \cdot \mathbf{C}^{\perp_l}$. Because $v_i^{p^e} = v_i$ in $\mathbf{F}_{p^e}$, the stated factor $\mathbf{v}^{-p^e}$ equals $\mathbf{v}^{-1}$.
   - Under `main.tex:43`'s inner-product convention ($\sum c_i x_i^{p^l} = 0$), the exact identity is $(\mathbf{v} \cdot \mathbf{C})^{\perp_l} = \mathbf{v}^{-p^l} \cdot \mathbf{C}^{\perp_l}$. Under `TauCeti`'s `RingEquiv.galoisDual` convention (`y ∈ σ.galoisDual C ↔ ∀ x ∈ C, ∑ i, x i * σ (y i) = 0`), the exact identity is `σ.galoisDual (C.unitDiagScale u) = (σ.galoisDual C).unitDiagScale fun i ↦ (Units.map σ.symm.toMonoidHom (u i))⁻¹` (`Papers.arxiv_2206_13995.galoisDual_unitDiagScale` in [`Defs.lean`](Papers/arxiv_2206_13995/Defs.lean)), which gives $\mathbf{v}^{-p^{e-l}}$ for $\sigma(x) = x^{p^l}$ (equivalently $\mathbf{v}^{-p^l}$ for $\sigma^{-1}(x) = x^{p^{e-l}}$, matching `main.tex:43`). Both reduce to $\mathbf{v}^{-q} \cdot \mathbf{C}^{\perp_H}$ on line 40 when $e$ is even and $l = e/2$.
   - Over $\mathbf{F}_{2^4}$ ($p = 2, e = 4$) with $\sigma = \mathrm{Frob}_2^1$ ($l = 1$ in `TauCeti`'s convention, equivalently $l = 3$ in `main.tex:43`'s convention), $\mathbf{C} = \mathrm{span}_{\mathbf{F}_{16}}\{(1, 1)\}$, and $\mathbf{v} = (1, a)$ ($a \ne 1$), $\mathbf{v}^{-16} = \mathbf{v}^{-1}$ fails: proved in `Papers.arxiv_2206_13995.errata_galoisDual_unitDiagScale_counterexample`.

2. **Non-divisibility hypothesis in Corollary 2.1 (`main.tex:141`, `arXiv:2206.13995v5`)**:
   - Line 141 assumes only $q \ge 3$ and $\mathbf{C} \subset \mathbf{C}^{\perp_l}$ for an $[n, k]_{p^e}$ code to assert an equivalent code of $l$-Galois hull dimension $h$ for all $0 \le h \le k$.
   - At $p^e = 3$ ($p = 3, e = 1$), $l = 0$, $\mathbf{C} = \mathrm{span}_{\mathbf{F}_3}\{(1, 1, 1)\}$, every unit $\lambda \in \mathbf{F}_3^\times$ satisfies $\lambda^{p^l + 1} = \lambda^2 = 1$, so every monomially equivalent code retains hull dimension $1 \ne 0$: proved in `Papers.arxiv_2206_13995.errata_corollary_2_1_counterexample`.
   - The sharp condition is $p^e - 1 \nmid p^l + 1$, formalized in `Papers.arxiv_2206_13995.corollary_2_1` ([`GeneratorMatrices.lean`](Papers/arxiv_2206_13995/GeneratorMatrices.lean)).

3. **Code-family hypothesis in Theorem 2.4 (`main.tex:169`, `arXiv:2206.13995v5`)**:
   - Line 169 (recalling Theorem 3.4 of Ball–Vilar) states the polynomial characterization as an equivalence for arbitrary *linear* $[n, k, n - k + 1]_{q^2}$ Hermitian self-orthogonal MDS codes ($n \le q^2$, $k \le q - 1$).
   - At $q = 4, k = 3, n = 6$, the systematic generator matrix $[I_3 \mid P]$ with $P = \begin{pmatrix} 1 & y & y \\ y & 1 & y \\ y & y & 1 \end{pmatrix}$ ($y^4 + y^3 + 1 = 0$ in $\mathbf{F}_{16}$) spans a linear $[6, 3, 4]_{16}$ Hermitian self-dual MDS code, yet no polynomial $g \in \mathbf{F}_{16}[x]$ of degree $\le (4 - 3) \cdot 4 - 1 = 3$ yields $10$ roots of $g(x) + g(x)^4$ in $\mathbf{F}_{16}$: proved in `Papers.arxiv_2206_13995.errata_theorem_2_4_counterexample`.
   - The equivalence holds for truncated generalized Reed–Solomon codes (`Papers.arxiv_2206_13995.theorem_2_4_grs`), and the polynomial-to-code implication yields Hermitian self-orthogonal MDS GRS codes (`Papers.arxiv_2206_13995.theorem_2_4_of_poly` in [`BallVilarCodes.lean`](Papers/arxiv_2206_13995/BallVilarCodes.lean)).

4. **Length positivity and polynomial conditions in Example 3.5, Corollary 3.3(2), and Table 1 Row 3 (`main.tex:171,211,251`, `arXiv:2206.13995v5`)**:
   - Sentence 1 of line 171 omits $N = 1 + t(q - 1) + M < q^2$, $t + (q + 1)\deg(f) \le (q - k)q - 1$, $f \in \mathbf{F}_q[x]$, and the Ball–Vilar multiplier/disjointness conditions for $g(x) = \omega x^t f(x^{q+1})$; counterexamples at $(q, k, t, f) = (3, 1, 4, 1)$, $(5, 2, 3, x^2 - 1)$, $(4, 2, 5, x - 1)$, and over $\mathbf{F}_9$ are proved in `Papers.arxiv_2206_13995.errata_example_3_5_poly_counterexample`.
   - Sentence 2 of line 171, Corollary 3.3(2) (line 211), and Table 1 Row 3 (line 251) omit $1 + t(q - 1) + u(q + 1) < q^2$ (allowing $n = 0$ at $(q, k, t, u) = (3, 1, 2, 1)$ and signed length $-6 < 0$ at $(5, 1, 3, 3)$), and line 211 also omits `Odd q` (admitting $q = 4$): proved in `Papers.arxiv_2206_13995.errata_corollary_3_3_counterexample`.
   - The sharp statements are proved in `Papers.arxiv_2206_13995.ballVilar_example_3_5_of_poly`, `Papers.arxiv_2206_13995.ballVilar_example_3_5`, and `Papers.arxiv_2206_13995.corollary_3_3_part2` ([`BallVilarCorollaries.lean`](Papers/arxiv_2206_13995/BallVilarCorollaries.lean)).

5. **Block-length lower bound $n \ge 2$ in Corollary 3.8 (`main.tex:237`, `arXiv:2206.13995v5`)**:
   - Line 237 asserts an MDS EAQEC code with $c > 0$ for every length $n \le q^2 + 1$. At $n = 1$ over $\mathbf{F}_3$, any stabilizer submodule satisfies $d_Q \le 1$ and $k_Q \le 1$, contradicting $k_Q + 2d_Q = 1 + c + 2 \ge 4$: proved in `Papers.arxiv_2206_13995.errata_corollary_3_8_counterexample`.
   - The sharp range $2 \le n \le q^2 + 1$ (with $d_Q \le (n + 2)/2$) is proved unconditionally in `Papers.arxiv_2206_13995.corollary_3_8` ([`EAQECC.lean`](Papers/arxiv_2206_13995/EAQECC.lean)).

6. **Boundary case $q = 3, k \in \{2, 3\}$ in Table 1 Row 5 (`main.tex:253`, `arXiv:2206.13995v5`)**:
   - Line 253 lists $[[n, n - k - h, k + 1, k - h]]_q$ MDS EAQEC codes for $n = (q^2 + 1)/5$, $q = 20m + 3$ or $20m + 7$, $1 \le k \le (q + 3)/2$, $0 \le h \le k$. At $m = 0$ ($q = 3, n = 2$), the range allows $k \in \{2, 3\}$, requiring distance $k + 1 \in \{3, 4\} > n = 2$: proved in `Papers.arxiv_2206_13995.errata_table1_row5_counterexample`.
   - Furthermore, at $k = 2$ for $q \ge 7$, no $(q + 1)$-constacyclic Hermitian self-orthogonal $[n, 2]_{q^2}$ code is MDS (`Papers.arxiv_2206_13995.constacyclic_not_isMDS_hermitianSelfOrthogonal_k_eq_two` in [`ConstacyclicBCH.lean`](Papers/arxiv_2206_13995/ConstacyclicBCH.lean)), so even dimensions require non-constacyclic constructions.
   - All valid Row 5 parameters — $(q = 3, k = 1)$ and $(q \ge 7,\; q \equiv 3, 7 \pmod{20},\; 1 \le k \le (q + 3)/2)$ — are proved in `Papers.arxiv_2206_13995.table1_row5` ([`Table1Row5Even.lean`](Papers/arxiv_2206_13995/Table1Row5Even.lean), combining [`Table1Row5Odd.lean`](Papers/arxiv_2206_13995/Table1Row5Odd.lean) and [`Table1Row5Cayley.lean`](Papers/arxiv_2206_13995/Table1Row5Cayley.lean)).
