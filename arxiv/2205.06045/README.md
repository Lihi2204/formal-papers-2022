# On generalization of Lipschitz groups and spin groups (`arXiv:2205.06045`)

## Formalization Notes

Source paper: Ekaterina Filimoshina and Dmitry Shirokov, *"On generalization of Lipschitz groups and
spin groups"*, `arXiv:2205.06045` (`wileyNJD-Doc.tex`; DOI:
`10.1002/mma.8530`).

All counterexamples and adjusted formulations in Notes 1–4 below are formalized under standard Lean
axioms in `Papers/arxiv_2205_06045/Errata.lean`; Note 5 documents the algebraic Lie-algebra
formulation used for Theorem 5 in `Papers/arxiv_2205_06045/LieAlgebras.lean`.

### 1. Non-closure of $\mathrm{A}'$, $\mathrm{B}'$, $\mathfrak{a}'$, and $\mathfrak{b}'$ when $n \equiv 0 \pmod{4}$

- **Location**: `wileyNJD-Doc.tex:764-769` (Section 5), `wileyNJD-Doc.tex:1431,1433` (Table 1),
  and `wileyNJD-Doc.tex:1450-1480` (Theorem 5).
- **Statement in source**: The sets
  $\mathrm{A}' = \{T \in \mathcal{G}^\times : \widetilde{T}T \in (\mathcal{G}^0 \oplus \mathcal{G}^n)^\times\}$
  and
  $\mathrm{B}' = \{T \in \mathcal{G}^\times : \widehat{\widetilde{T}}T \in (\mathcal{G}^0 \oplus \mathcal{G}^n)^\times\}$
  are referred to as groups for arbitrary $n \ge 1$, and
  $\mathfrak{a}' = \mathcal{G}^{0\overline{23}n}$ ($n \equiv 0, 1 \pmod 4$) and
  $\mathfrak{b}' = \mathcal{G}^{0\overline{12}n}$ ($n \equiv 0, 3 \pmod 4$) are listed as their
  Lie algebras.
- **Note**: When $n \ge 4$ and $n \equiv 0 \pmod{4}$, the top-grade volume element
  $e_{1\ldots n} \in \mathcal{G}^n$ is not central (it anticommutes with all odd elements).
  Consequently, $\mathrm{A}'$ and $\mathrm{B}'$ are not closed under multiplication, and
  $\mathfrak{a}'$ and $\mathfrak{b}'$ are not closed under the commutator bracket. (By contrast,
  $\mathrm{Q}' = \mathrm{A}' \cap \mathrm{B}'$ and $\mathfrak{q}'$ remain closed because
  $\mathrm{Q}' \subseteq \mathrm{P}^\pm$ for even $n$ and $\mathfrak{q}' \subseteq \mathcal{G}^{(0)}$,
  and $e_{1\ldots n}$ commutes with all even elements.)
- **Formalized counterexamples**:
  - `Papers.arxiv_2205_06045.exists_aPrimeSet_not_mul_closed_of_mod_four_eq_zero`
    (instantiated at $n = 4$ in
    `Papers.arxiv_2205_06045.exists_aPrimeSet_not_mul_closed_realCliffordForm_four` and
    `Papers.arxiv_2205_06045.exists_aPrimeSet_not_mul_closed_complexCliffordForm_four`)
  - `Papers.arxiv_2205_06045.exists_bPrimeSet_not_mul_closed_of_mod_four_eq_zero`
    (instantiated at $n = 4$ in
    `Papers.arxiv_2205_06045.exists_bPrimeSet_not_mul_closed_realCliffordForm_four` and
    `Papers.arxiv_2205_06045.exists_bPrimeSet_not_mul_closed_complexCliffordForm_four`)
  - `Papers.arxiv_2205_06045.exists_lieAPrimeSubspace_not_lie_closed_of_mod_four_eq_zero`
    (instantiated in
    `Papers.arxiv_2205_06045.exists_lieAPrimeSubspace_not_lie_closed_realCliffordForm_four` and
    `Papers.arxiv_2205_06045.exists_lieAPrimeSubspace_not_lie_closed_complexCliffordForm_four`)
  - `Papers.arxiv_2205_06045.exists_lieBPrimeSubspace_not_lie_closed_of_mod_four_eq_zero`
    (instantiated in
    `Papers.arxiv_2205_06045.exists_lieBPrimeSubspace_not_lie_closed_realCliffordForm_four` and
    `Papers.arxiv_2205_06045.exists_lieBPrimeSubspace_not_lie_closed_complexCliffordForm_four`)
- **Formalization**: For all $n \not\equiv 0 \pmod{4}$, $\mathrm{A}' = \mathrm{A}$ and
  $\mathrm{B}' = \mathrm{B}$ are subgroups of $\mathcal{G}^\times$, and $\mathfrak{a}'$ and
  $\mathfrak{b}'$ are closed under the Lie bracket:
  - `Papers.arxiv_2205_06045.aPrimeSet_eq_aGroup_of_mod_four_ne_zero`,
    `Papers.arxiv_2205_06045.bPrimeSet_eq_bGroup_of_mod_four_ne_zero`
  - `Papers.arxiv_2205_06045.aPrimeSet_mul_mem_of_mod_four_ne_zero`,
    `Papers.arxiv_2205_06045.bPrimeSet_mul_mem_of_mod_four_ne_zero`
  - `Papers.arxiv_2205_06045.lie_mem_lieAPrimeSubspace_of_mod_four_ne_zero`,
    `Papers.arxiv_2205_06045.lie_mem_lieBPrimeSubspace_of_mod_four_ne_zero`

### 2. Dimension formula for $\mathfrak{s}^{\mathrm{Q}} = \mathcal{G}^{\overline{2}}$ in Table 1

- **Location**: `wileyNJD-Doc.tex:1438` (Table 1, row for $\mathrm{Pin}^{\mathrm{Q}}, \dots, \mathrm{Spin}^{\mathrm{Q}}_+$).
- **Statement in source**: Table 1 lists the dimension of $\mathfrak{s}^{\mathrm{Q}} = \mathcal{G}^{\overline{2}}$
  as $2^{n-1} - 2^{\frac{n}{2}-1}(\sin(\frac{\pi n}{4}) + \cos(\frac{\pi n}{4}))$, which is the
  dimension of $\mathcal{G}^{\overline{23}}$ from the next row (`wileyNJD-Doc.tex:1439`). The
  proof of Theorem 5 (`wileyNJD-Doc.tex:1514`) gives the correct formula
  $\dim \mathcal{G}^{\overline{2}} = 2^{n-2} - 2^{\frac{n}{2}-1}\cos(\frac{\pi n}{4})$.
- **Note**: At $n = 3$, $\dim \mathfrak{s}^{\mathrm{Q}} = \binom{3}{2} = 3$, whereas the
  Table 1 entry evaluates to $2^2 - 2^{1/2}(\frac{\sqrt{2}}{2} - \frac{\sqrt{2}}{2}) = 4 \neq 3$.
- **Formalized counterexample**:
  `Papers.arxiv_2205_06045.finrank_lieSpinQ_ne_table1_formula_three`.
- **Formalization**:
  `Papers.arxiv_2205_06045.finrank_lieSpinQ_real_eq` and
  `Papers.arxiv_2205_06045.finrank_lieSpinQ_real_zpow_eq`
  prove $\dim \mathfrak{s}^{\mathrm{Q}} = 2^{n-2} - 2^{\frac{n}{2}-1}\cos(\frac{\pi n}{4})$ for
  every $n \ge 1$.

### 3. Small-dimension display typos in Section 7 ($n = 3$ and $n = 5$)

- **Location**: `wileyNJD-Doc.tex:1263` ($n = 3$) and `wileyNJD-Doc.tex:1287` ($n = 5$).
- **Discrepancies**:
  1. At $n = 3$ (`wileyNJD-Doc.tex:1263`), the final term in the fourth equality class is written
     $\mathrm{Z}^\times \mathcal{G}^{0\times}$ (scalar units) instead of
     $\mathrm{Z}^\times \mathcal{G}^{(0)\times}$ (even units, as written in the analogous $n = 5$
     display on `wileyNJD-Doc.tex:1285`). Since $\mathcal{G}^{0\times} \subseteq \mathrm{Z}^\times$,
     $\mathrm{Z}^\times \mathcal{G}^{0\times} = \mathrm{Z}^\times \neq \mathrm{P}$ for $n = 3$
     (e.g., $e_{12} \in \mathrm{P} \setminus \mathrm{Z}^\times$).
  2. At $n = 5$ (`wileyNJD-Doc.tex:1287`), the fourth equality class ($\mathrm{Q}^\pm$) lists
     $\Gamma^{\overline{2}}$ (adjoint stabilizer, missing the check accent) instead of
     $\check{\Gamma}^{\overline{2}}$, while $\Gamma^{\overline{2}}$ also appears in the distinct
     $\mathrm{Q}$ class on `wileyNJD-Doc.tex:1289`. At $n = 5$,
     $\Gamma^{\overline{2}} = \mathrm{Q} \neq \mathrm{Q}^\pm$.
- **Formalized counterexamples**:
  - `Papers.arxiv_2205_06045.pGroup_ne_centerUnits_sup_scalarUnits_of_two_le`,
    `Papers.arxiv_2205_06045.pGroup_ne_centerUnits_sup_scalarUnits_realCliffordForm_three`
  - `Papers.arxiv_2205_06045.gammaAdj_quatSubspace_two_ne_qPlusMinus_realCliffordForm_five`
- **Adjusted formulations**:
  - `Papers.arxiv_2205_06045.pGroup_eq_centerUnits_sup_pPlus_of_odd`,
    `Papers.arxiv_2205_06045.pGroup_eq_centerUnits_sup_pPlus_of_finrank_eq_three`
  - `Papers.arxiv_2205_06045.gammaCheck_quatSubspace_two_eq_qPlusMinus_of_finrank_eq_five`,
    `Papers.arxiv_2205_06045.gammaAdj_quatSubspace_two_eq_qGroup_of_finrank_eq_five`

### 4. Vector-product length bound for $\Gamma^\pm$ and $\Gamma^+$ at $n = 1$

- **Location**: `wileyNJD-Doc.tex:1319` and `wileyNJD-Doc.tex:1324` (Section 8).
- **Statement in source**: Equations `(Lip31)` and `(Lip3+)` write
  $\Gamma^\pm = \{v_1 \cdots v_m : m \le n,\, v_j \in \mathcal{G}^{1\times}\}$ and
  $\Gamma^+ = \{v_1 \cdots v_{2m} : 2m \le n,\, v_j \in \mathcal{G}^{1\times}\}$.
- **Note**: When $n = 1$, a product of $m \le 1$ invertible vectors is either the empty
  product $1$ ($m = 0$) or an odd vector $v_1 \in \mathcal{G}^{1\times}$ ($m = 1$). Thus any
  non-identity invertible scalar $\lambda \cdot 1 \in \Gamma^+ \subseteq \Gamma^\pm$ ($\lambda \ne 1$,
  e.g. $\lambda = 2$) cannot be written as a product of at most $n = 1$ invertible vectors (it
  requires two factors, $(\lambda e_1) e_1^{-1}$).
- **Formalized counterexamples**:
  - `Papers.arxiv_2205_06045.exists_lipschitzGroup_not_prod_le_one_realCliffordForm_one`
  - `Papers.arxiv_2205_06045.exists_lipschitzEven_not_even_prod_le_one_realCliffordForm_one`
- **Adjusted formulations**: The length bound $m \le n$ (and $2m \le n$) holds for all $n \ge 2$, and
  $m \le \max(n, 2)$ (and $2m \le \max(n, 2)$) holds for all $n \ge 1$:
  - `Papers.arxiv_2205_06045.mem_lipschitzGroup_iff_exists_prod_le_finrank`,
    `Papers.arxiv_2205_06045.mem_lipschitzEven_iff_exists_even_prod_le_finrank`
  - `Papers.arxiv_2205_06045.mem_lipschitzGroup_iff_exists_prod_le_max_two`,
    `Papers.arxiv_2205_06045.mem_lipschitzEven_iff_exists_even_prod_le_max_two`

### 5. Algebraic Lie-algebra formulation for Theorem 5

- **Location**: Section 9 (Theorem 5 and Table 1, `wileyNJD-Doc.tex:1410-1520`).
- **Modeling note**: Rather than constructing the Lie algebras as smooth-manifold tangent spaces
  at the identity via `NormedSpace.exp`, `Papers/arxiv_2205_06045/LieAlgebras.lean` formalizes the
  Lie algebras of Theorem 5 directly as explicit `LieSubalgebra`s of `CliffordAlgebra Q` closed
  under the commutator bracket, linked to the corresponding groups via algebraic first-order
  infinitesimal conditions (`infinitesimalTwistedAd`, `reverse x + x`, and `star x + x`). This
  algebraic formulation holds over general fields with `Invertible (2 : K)` (and `[CharZero K]`
  where strictness witnesses are used) and yields all inclusion, equality, separation, and Table 1
  dimension results of Theorem 5.

## Source & Attribution

- **Title**: *On generalization of Lipschitz groups and spin groups*
- **Author(s)**: Ekaterina Filimoshina, Dmitry Shirokov
- **Copyright**: Copyright © 2022 Ekaterina Filimoshina, Dmitry Shirokov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.06045 (`arXiv:2205.06045`); DOI: https://doi.org/10.1002/mma.8530; Mathematical Methods in the Applied Sciences, 47:3 (2024), 1375–1400.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Ekaterina Filimoshina and
Dmitry Shirokov, *"On generalization of Lipschitz groups and spin groups"* (`arXiv:2205.06045`),
verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no
external megatheorems.

The paper studies subgroups of the group of invertible elements $\mathcal{G}^\times$ of real and
complex geometric (Clifford) algebras $\mathcal{G}_{p,q}$ and $\mathcal{G}_n(\mathbb{C})$ that
preserve fixed subspaces—parity subspaces, quaternion-type subspaces and their direct sums, and
fixed-grade subspaces—under the twisted adjoint representation $\check{\mathrm{ad}}$ and the
adjoint representation $\mathrm{ad}$, together with the associated generalized spin groups and Lie
algebras. Where the algebraic proofs hold over an arbitrary field $K$ with `Invertible (2 : K)`
(or `[CharZero K]` when strictness witnesses use integer scalars) and a finite-dimensional
nondegenerate quadratic form $Q$, the main theorems are proved in that full generality and
instantiated on the real and complex Clifford forms `realCliffordForm p q` and
`complexCliffordForm n`.

Four minor compiled-source discrepancies (non-closure of $\mathrm{A}', \mathrm{B}', \mathfrak{a}', \mathfrak{b}'$
when $n \equiv 0 \pmod{4}$; the Table 1 dimension entry for $\mathfrak{s}^{\mathrm{Q}}$;
two small-dimension display typos at $n = 3$ and $n = 5$; and the $n = 1$ vector-product length
bound for $\Gamma^\pm$ and $\Gamma^+$) are documented with formal counterexamples and adjusted formulations
in `## Formalization Notes` and `Papers/arxiv_2205_06045/Errata.lean`.

## Module Structure

Reusable Clifford-algebra fixed-grade infrastructure (`gradeSubmodule`, `gradeProj`, basis and
`finrank` formulas, and Hodge duality) lives in `PaperLib.LinearAlgebra.CliffordAlgebra.Grade`.
All paper-specific declarations live in `namespace Papers.arxiv_2205_06045` and are re-exported
by `Papers/arxiv_2205_06045.lean`:

| Module | Sections / Contents |
|---|---|
| `Subspaces.lean` | `complexCliffordForm`, quaternion-type subspaces `quatSubspace`, projections `quatProj`, direct-sum decomposition, `gradePair`, and center identification |
| `Defs.lean` | `ad`, `twistedAd`, stabilizers `gammaAdj` ($\Gamma$), `gammaCheck` ($\check{\Gamma}$), and core subgroups `centerUnits`, `scalarUnits`, `pPlus`, `pPlusMinus`, `pGroup`, `aGroup`, `bGroup`, `aPlusMinus`, `bPlusMinus`, `qGroup`, `qPlusMinus` |
| `SpinDefs.lean` | `aPrimeSet`, `bPrimeSet`, `qPrime`, positive-norm subgroups (`aPlus`, `bPlus`, `qPlusMinusPosA`, `qPlusMinusPosB`, `qPlusPos`, `qPlusPlusMinus`), `lipschitzEven`, standard Pin/Spin (`pinStd`, `pinStdPosA`, `pinStdPosB`, `spinStd`, `spinStdPos`), and generalized Pin/Spin (`pinA`, `pinAPos`, `pinB`, `pinBPos`, `pinQ`, `pinQPosA`, `pinQPosB`, `spinQ`, `spinQPos`) |
| `ParityStabilizers.lean` | Section 1 kernels/reflections and Section 2 parity/grade-$0$/grade-$n$ stabilizers (Lemmas 1–3, Theorem 1) |
| `NormStabilizers.lean` | Sections 3–4 norm stabilizers $\mathrm{A}_\pm, \mathrm{B}_\pm, \mathrm{A}, \mathrm{B}$ (Lemma 4, Theorem 2, Lemma 5, Theorem 3) |
| `QuaternionStabilizers.lean` | Section 5 relations for $\mathrm{Q}^\pm, \mathrm{Q}, \mathrm{Q}', \mathrm{A}', \mathrm{B}'$ (Lemmas 6–7) |
| `QuaternionCheckStabilizers.lean` | Section 5 characterization of $\check{\Gamma}^{\overline{k}}$ (Theorem 4) |
| `QuaternionChains.lean` | Section 5 chains relating $\Gamma^{\overline{k}}$ and $\check{\Gamma}^{\overline{k}}$ for all $n \ge 1$ (Remark 1) |
| `GradeStabilizers.lean` | Section 6 fixed-grade stabilizers $\check{\Gamma}^k$ and $\Gamma^k$ (Lemmas 8–12, Remark 2) |
| `SmallDimensions.lean` | Section 7 small-dimension chains (Lemmas 13–15) and full group classifications for $n = 1, 2, 3, 4$ |
| `SmallDimensionsFiveSix.lean` | Section 7 full group classifications and pairwise distinctness for $n = 5, 6$, plus instantiations on `realCliffordForm` and `complexCliffordForm` |
| `GeneralizedSpin.lean` | Section 8 equivalent characterizations of Lipschitz and generalized spin groups, Cartan–Dieudonné length bounds, two-sheeted covering of $\mathrm{O}(p, q)$, $n \le 5$ coincidences, and $n \ge 6$ strict inclusions |
| `LieAlgebras.lean` | Section 9 Lie subalgebras, infinitesimal twisted-adjoint characterizations, and Theorem 5 inclusion/equality relations |
| `LieDimensions.lean` | Section 9 and Table 1 exact natural-number and trigonometric dimension formulas for all subspaces and Lie algebras |
| `Errata.lean` | Formal counterexamples and adjusted formulations for the four discrepancies listed in `## Formalization Notes` |

## Paper-to-Lean Correspondence

| Paper Reference (`wileyNJD-Doc.tex`) | Key Lean Declarations (`Papers.arxiv_2205_06045`) |
|---|---|
| Sec. 1: $\ker(\mathrm{ad})$, $\ker(\check{\mathrm{ad}})$, reflections | `ker_ad_eq_centerUnits`, `ker_twistedAd_eq_scalarUnits`, `twistedAd_unitι_ι_eq_reflection` |
| Sec. 2: Lemma 1 (`lemmag0'gn'`) | `gammaCheck_gradeSubmodule_zero`, `gammaCheck_gradeSubmodule_top_of_odd`, `gammaCheck_gradeSubmodule_top_of_even` |
| Sec. 2: Lemma 2 (`Gamma0n`) | `gammaAdj_gradePair_zero_top_of_odd`, `gammaAdj_gradePair_zero_top_of_even`, `gammaCheck_gradePair_zero_top` |
| Sec. 2: Lemma 3 (`an1.3lemma`) | `centralizer_evenOdd_zero`, `twistedCentralizer_evenOdd_zero_of_even`, `twistedCentralizer_evenOdd_zero_of_odd` |
| Sec. 2: Theorem 1 (`theoremP*G0'G1'`) | `gammaCheck_evenOdd_zero`, `gammaCheck_evenOdd_one`, `gammaAdj_evenOdd_zero`, `gammaAdj_evenOdd_one` |
| Sec. 3: Lemma 4 (`modd^XU=UX`) & Theorem 2 (`Acoincide`) | `involute_mul_list_prod_eq`, `aPlusMinus_eq_gammaCheck_quatSubspace_one_two_and_zero_three`, `bGroup_eq_gammaAdj_quatSubspace_one_two_and_zero_three` |
| Sec. 4: Lemma 5 (`pab23`) & Theorem 3 (`Bcoincide`) | `pPlusMinus_eq_aPlusMinus_ne_bPlusMinus_eq_top_of_one_or_two`, `pPlusMinus_aPlusMinus_bPlusMinus_pairwise_ne`, `bPlusMinus_eq_gammaCheck_quatSubspace_zero_one_and_two_three`, `aGroup_eq_gammaAdj_quatSubspace_zero_one_and_two_three` |
| Sec. 5: Lemmas 6–7 (`lemmaQABP`, `lemmaq*q'pp*`) | `qPlusMinus_eq_aPlusMinus_inf_pPlusMinus`, `qPlusMinus_eq_aPlusMinus_inf_bPlusMinus`, `qPlusMinus_le_qPrime`, `qPrime_le_pPlusMinus_of_even`, `qPlusMinus_eq_qPrime_of_mod_four_eq_two`, `qPrime_eq_pPlusMinus_of_finrank_eq_four` |
| Sec. 5: Theorem 4 (`maintheoremQ*`) & Remark 1 (`q*qsmall`) | `gammaCheck_quatSubspace_one`, `gammaCheck_quatSubspace_three_of_three_le`, `gammaCheck_quatSubspace_two_of_three_le`, `gammaCheck_quatSubspace_zero_of_three_le`, `qPlusMinus_ne_qPrime_of_mod_four_eq_zero`, `gammaCheck_quatSubspace_of_finrank_one_or_two`, `iInf_gammaCheck_quatSubspace`, `quatStabilizer_chain_of_four_le_and_mod_four_odd`, `quatStabilizer_chain_of_four_le_and_mod_four_eq_two`, `quatStabilizer_chain_of_four_le_and_mod_four_eq_zero`, `quatStabilizer_chain_of_finrank_eq_{one,two,three}` |
| Sec. 6: Lemma 8, Remark 2, Lemmas 9–12 | `gammaCheck_gradeSubmodule_le_qPlusMinus_of_odd`, `gammaCheck_gradeSubmodule_le_qPlusMinus_of_mod_four_ne_zero`, `gammaCheck_gradeSubmodule_le_qPrime_of_even`, `not_gammaCheck_gradeSubmodule_le_qPlusMinus_of_even_of_mod_four_eq_zero`, `gammaCheck_gradeSubmodule_le_pPlusMinus`, `gammaCheck_gradeSubmodule_one_le`, `iInf_gammaCheck_gradeSubmodule`, `gammaCheck_gradeSubmodule_one_eq_qPlusMinus_of_finrank_le_five`, `gammaCheck_gradeSubmodule_one_lt_qPlusMinus_of_six_le`, `gammaCheck_gradeSubmodule_sub`, `gammaAdj_gradeSubmodule_sub` |
| Sec. 7: Lemmas 13–15 & $n \le 6$ classifications | `gradeStabilizer_chain_of_finrank_eq_{one,two,three,four,five,six}`, `gammaCheck_gradeSubmodule_two_eq_qPlusMinus_of_finrank_eq_six`, `stabilizer_classification_of_finrank_eq_{one,two,three,four,five,six}`, `stabilizer_*_injective_of_finrank_eq_*` |
| Sec. 8: Lipschitz & generalized spin groups | `lipschitzGroup_eq_gammaCheck_gradeSubmodule_one`, `mem_lipschitzGroup_iff_exists_vector_prod_le_finrank`, `exists_pinStd_realCliffordForm_twistedAd_eq`, `pinStd_eq_pinQ_of_finrank_le_five`, `spinStdPos_eq_spinQPos_of_finrank_le_five`, `pinStd_realCliffordForm_zero_lt_pinQ`, `spinStdPos_complexCliffordForm_lt_spinQPos` |
| Sec. 9: Table 1 & Theorem 5 (`alg1`–`s2`) | `setOf_infinitesimalTwistedAd_evenOdd_zero_eq_liePPlusMinus`, `setOf_infinitesimalTwistedAd_gradeSubmodule_one_eq_lieLipschitz`, `lieQPlusMinus_eq_lieAPlusMinus_inf_lieBPlusMinus`, `lieLipschitz_eq_lieQPlusMinus_of_finrank_le_five`, `lieLipschitz_ne_lieQPlusMinus_of_finrank_eq_six`, `finrank_quatSubspace_*_real`, `finrank_gradeZero_sup_*_real` |

## Verification

Build and check the entire formalization from the repository root with:

```bash
lake build PaperLib.LinearAlgebra.CliffordAlgebra.Grade
lake exe runLinter --no-build PaperLib.LinearAlgebra.CliffordAlgebra.Grade
lake exe module-system Papers.arxiv_2205_06045 PaperLib.LinearAlgebra.CliffordAlgebra.Grade
lake exe axioms --module Papers.arxiv_2205_06045
lake exe axioms --module PaperLib.LinearAlgebra.CliffordAlgebra.Grade
```
