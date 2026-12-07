# Elementary Proofs of Infinite Families of Congruences for Merca's Cubic Partitions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Robson da Silva and James A. Sellers, *"Elementary Proofs of Infinite Families of Congruences for Merca's Cubic Partitions"* (`arXiv:2208.11249v1`, DOI `10.1007/s11139-022-00660-7`).

## Formalization Notes

All compiled theorem statements, lemma statements, and generating-function identities in `main.tex` (`arXiv:2208.11249v1`) hold as stated. The two items below concern the inductive-step substitutions in the proofs of Theorems 3.2 and 3.3.

### 1. Non-integer substitution in the proof of Theorem 3.2

- **Source location**: `main.tex` (`arXiv:2208.11249v1`), Section 3, proof of Theorem 3.2, lines 311–329.
- **Note**: In the induction step for $j \to j + 1$, the proof writes
  $$9^{j+2} n + \frac{39 \cdot 9^{j+1} + 1}{8} = 27 \left(3 \cdot 9^j n + \frac{13 \cdot 9^j}{8} - \frac{7}{24}\right) + 8$$
  and applies Theorem 3.1 (Eq. (6), $A(27 m + 8) \equiv A(3 m + 1) \pmod 3$) to $m = 3 \cdot 9^j n + \frac{13 \cdot 9^j}{8} - \frac{7}{24}$. Although the algebraic equality holds in $\mathbb{Q}$, the quantity $m$ is not an integer for any $j, n \ge 0$ (for example, at $j = n = 0$, $m = \frac{13}{8} - \frac{7}{24} = \frac{4}{3}$; in general $24 m \equiv -7 \equiv 2 \pmod 3$), and the target index $9^{j+2} n + \frac{39 \cdot 9^{j+1} + 1}{8}$ is congruent to $17 \pmod{27}$ rather than $8 \pmod{27}$, so Theorem 3.1 (Eq. (6)) does not apply to this index.
- **Formal verification**:
  - `Papers.arxiv_2208_11249.infinite_family_one_source_arg_not_int` (in [`InfiniteFamilies.lean`](Papers/arxiv_2208_11249/InfiniteFamilies.lean)): proves that for all $j, n \in \mathbb{N}$, there is no $m \in \mathbb{Z}$ with $(m : \mathbb{Q}) = 3 \cdot 9^j n + \frac{13 \cdot 9^j}{8} - \frac{7}{24}$.
  - `Papers.arxiv_2208_11249.infinite_family_one_index_ne_twenty_seven_mul_add_eight` (in [`InfiniteFamilies.lean`](Papers/arxiv_2208_11249/InfiniteFamilies.lean)): proves that for all $j, n, m \in \mathbb{N}$, $9^{j+2} n + (39 \cdot 9^{j+1} + 1) / 8 \ne 27 m + 8$.
- **Amended proof**: Extracting the $q^{3n+1}$ dissection of Eq. (5) and applying Jacobi's quartic identity $f_2^{24} = f_1^{16} f_4^8 + 16 q f_1^8 f_4^{16}$ modulo $3$ yields the companion internal congruence
  $$A(27 m + 17) \equiv -A(3 m + 2) \pmod 3 \qquad (m \ge 0),$$
  formalized as `Papers.arxiv_2208_11249.cubicPartitionAltCount_twenty_seven_mul_add_seventeen_modEq` in [`InternalCongruences.lean`](Papers/arxiv_2208_11249/InternalCongruences.lean). Setting the integer index $m = 3 \cdot 9^j n + (13 \cdot 9^j - 5) / 8$ satisfies $27 m + 17 = 9^{j+2} n + (39 \cdot 9^{j+1} + 1) / 8$ and $3 m + 2 = 9^{j+1} n + (39 \cdot 9^j + 1) / 8$, completing the induction in `Papers.arxiv_2208_11249.cubicPartitionAltCount_infinite_family_one` ([`InfiniteFamilies.lean`](Papers/arxiv_2208_11249/InfiniteFamilies.lean)).

### 2. Non-integer substitution in the proof of Theorem 3.3

- **Source location**: `main.tex` (`arXiv:2208.11249v1`), Section 3, proof of Theorem 3.3, lines 351–369.
- **Note**: In the induction step for $j \to j + 1$, the proof writes
  $$3 \cdot 9^{j+2} n + \frac{23 \cdot 9^{j+2} + 1}{8} = 27 \left(9^{j+1} n + \frac{3 \cdot 23 \cdot 9^j}{8} - \frac{7}{24}\right) + 8$$
  and applies Theorem 3.1 (Eq. (6)) to $m = 9^{j+1} n + \frac{3 \cdot 23 \cdot 9^j}{8} - \frac{7}{24}$. As in Theorem 3.2, this rational expression is never an integer for any $j, n \ge 0$ (for example, at $j = n = 0$, $m = \frac{69}{8} - \frac{7}{24} = \frac{25}{3}$; in general $24 m \equiv -7 \equiv 2 \pmod 3$), and the target index is congruent to $17 \pmod{27}$ rather than $8 \pmod{27}$.
- **Formal verification**:
  - `Papers.arxiv_2208_11249.infinite_family_two_source_arg_not_int` (in [`InfiniteFamilies.lean`](Papers/arxiv_2208_11249/InfiniteFamilies.lean)): proves that for all $j, n \in \mathbb{N}$, there is no $m \in \mathbb{Z}$ with $(m : \mathbb{Q}) = 9^{j+1} n + \frac{3 \cdot 23 \cdot 9^j}{8} - \frac{7}{24}$.
  - `Papers.arxiv_2208_11249.infinite_family_two_index_ne_twenty_seven_mul_add_eight` (in [`InfiniteFamilies.lean`](Papers/arxiv_2208_11249/InfiniteFamilies.lean)): proves that for all $j, n, m \in \mathbb{N}$, $3 \cdot 9^{j+2} n + (23 \cdot 9^{j+2} + 1) / 8 \ne 27 m + 8$.
- **Amended proof**: Applying `cubicPartitionAltCount_twenty_seven_mul_add_seventeen_modEq` with the integer index $m = 9^{j+1} n + (69 \cdot 9^j - 5) / 8$ satisfies $27 m + 17 = 3 \cdot 9^{j+2} n + (23 \cdot 9^{j+2} + 1) / 8$ and $3 m + 2 = 3 \cdot 9^{j+1} n + (23 \cdot 9^{j+1} + 1) / 8$, completing the induction in `Papers.arxiv_2208_11249.cubicPartitionAltCount_infinite_family_two` ([`InfiniteFamilies.lean`](Papers/arxiv_2208_11249/InfiniteFamilies.lean)).

## Source & Attribution

- **Title**: *Elementary Proofs of Infinite Families of Congruences for Merca's Cubic Partitions*
- **Author(s)**: Robson da Silva, James A. Sellers
- **Copyright**: Copyright © 2022 Robson da Silva, James A. Sellers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.11249 (`arXiv:2208.11249v1`, submitted 2022-08-23); DOI: https://doi.org/10.1007/s11139-022-00660-7; *The Ramanujan Journal*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, generating-function identities, $3$-dissection lemmas (Lemmas 1.2–1.5), and congruence theorems (Theorem 1.1, Theorem 3.1, Theorem 3.2, and Theorem 3.3) in `main.tex` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms.

As noted in `## Formalization Notes`, the compiled statements of Theorems 3.2 and 3.3 hold exactly as written, while the inductive steps in their source proofs substitute non-integer rational arguments into Theorem 3.1 (Eq. (6), $A(27m+8) \equiv A(3m+1) \pmod 3$). The formalization proves both Theorem 3.1 as stated and a companion internal congruence $A(27m+17) \equiv -A(3m+2) \pmod 3$ (via Jacobi's quartic identity $f_2^{24} = f_1^{16} f_4^8 + 16 q f_1^8 f_4^{16}$), from which Theorems 3.2 and 3.3 follow by induction on $j$.

## Mathematical Overview and Module Map

All declarations live in `namespace Papers.arxiv_2208_11249` and are built directly on `Mathlib`'s `Nat.Partition`, `PowerSeries`, and `ZMod 3`, together with Ramanujan's theta functions and Euler's pentagonal series from `PaperLib.NumberTheory.QSeries.RamanujanTheta` and `PowerSeries.expand` / `dissect` calculus from `TauCeti.RingTheory.PowerSeries.Expand`.

| Paper Section / Result | Module | Key Declarations |
|---|---|---|
| Section 1: Cubic partitions $A(n)$, $(q;q^2)_\infty (q^2;q^4)_\infty = f_1/f_4$ | [`CubicPartitions.lean`](Papers/arxiv_2208_11249/CubicPartitions.lean) | `CubicPartition`, `cubicPartitionEvenCount`, `cubicPartitionOddCount`, `cubicPartitionAltCount`, `cubicPartitionAltSeries_eq_tprod`, `cubicPartitionAltSeries_mul_expand_four` |
| Section 1: Eq. (3) ($\sum A(n) q^n = \varphi(-q)/\psi(-q)$), $3$-dissection & mod-$3$ Frobenius | [`ThetaQuotients.lean`](Papers/arxiv_2208_11249/ThetaQuotients.lean) | `cubicPartitionAltSeries_eq_phi_mul_inv_psi`, `rescale_neg_one_ramanujanPhi_mul_expand_two`, `rescale_neg_one_ramanujanPsi_mul_expand_two`, `expand_three_eq_pow_three_zmod3` |
| Section 1: Lemma 1.2, $3$-dissection of $\varphi(-q)$ | [`ThetaDissections.lean`](Papers/arxiv_2208_11249/ThetaDissections.lean) | `rescale_neg_one_ramanujanPhi_eq_three_dissect`, `dissect_three_{zero,one,two}_rescale_neg_one_ramanujanPhi` |
| Section 1: $3$-dissection of $\psi(q)$ | [`PsiDissection.lean`](Papers/arxiv_2208_11249/PsiDissection.lean) | `ramanujanPsi_eq_three_dissect`, `dissect_three_{zero,one,two}_ramanujanPsi` |
| Section 1: Cubic norms for $f_1, f_2, \varphi(-q), \psi(q)$ | [`CubicNorms.lean`](Papers/arxiv_2208_11249/CubicNorms.lean) | `pentagonalSeries_cubic_norm`, `ramanujanPhi_neg_cubic_norm`, `ramanujanPsi_cubic_norm`, `rescale_neg_one_ramanujanPhi_mul_inv_dissect_three`, `ramanujanPsi_mul_inv_dissect_three` |
| Section 1: Lemmas 1.3, 1.4, and 1.5 | [`ThetaInverseDissections.lean`](Papers/arxiv_2208_11249/ThetaInverseDissections.lean) | `ringInverse_rescale_neg_one_ramanujanPsi_eq_three_dissect`, `ringInverse_rescale_neg_one_ramanujanPhi_eq_three_dissect`, `ringInverse_ramanujanPsi_eq_three_dissect` |
| Section 2: Eqs. (4)–(5), Theorem 1.1 (Eqs. (1)–(2)) | [`MercaCongruences.lean`](Papers/arxiv_2208_11249/MercaCongruences.lean) | `dissect_three_two_cubicPartitionAltSeries_zmod3`, `dissect_nine_eight_cubicPartitionAltSeries_zmod3`, `cubicPartitionAltCount_nine_mul_add_five_modEq_zero`, `cubicPartitionAltCount_twenty_seven_mul_add_twenty_six_modEq_zero`, `merca_congruences_mod_three` |
| Section 3: Jacobi's quartic identity $f_2^{24} = f_1^{16} f_4^8 + 16 q f_1^8 f_4^{16}$ | [`JacobiQuartic.lean`](Papers/arxiv_2208_11249/JacobiQuartic.lean) | `ramanujanPhi_sq_eq_expand_two_add_four_X_mul_psi_sq`, `ramanujanPhi_pow_four_sub_rescale_neg_one`, `jacobi_quartic_pentagonal` |
| Section 3: Eq. (7), Theorem 3.1 (Eq. (6)), companion internal congruence | [`InternalCongruences.lean`](Papers/arxiv_2208_11249/InternalCongruences.lean) | `dissect_twenty_seven_eight_cubicPartitionAltSeries_zmod3`, `cubicPartitionAltCount_twenty_seven_mul_add_eight_modEq`, `cubicPartitionAltCount_twenty_seven_mul_add_seventeen_modEq` |
| Section 3: Theorems 3.2 & 3.3, divisibility guards | [`InfiniteFamilies.lean`](Papers/arxiv_2208_11249/InfiniteFamilies.lean) | `eight_dvd_thirty_nine_mul_nine_pow_add_one`, `eight_dvd_twenty_three_mul_nine_pow_succ_add_one`, `cubicPartitionAltCount_infinite_family_one`, `cubicPartitionAltCount_infinite_family_two` |

## Main Formalized Theorems

- **Theorem 1.1** (`merca_congruences_mod_three`, Eqs. (1)–(2)): for all $n \ge 0$,
  $A(9n + 5) \equiv 0 \pmod 3$ and $A(27n + 26) \equiv 0 \pmod 3$.
- **Theorem 3.1** (`cubicPartitionAltCount_twenty_seven_mul_add_eight_modEq`, Eq. (6)): for all $n \ge 0$,
  $A(27n + 8) \equiv A(3n + 1) \pmod 3$.
- **Theorem 3.2** (`cubicPartitionAltCount_infinite_family_one`): for all $j, n \ge 0$,
  $A\!\left(9^{j+1} n + \frac{39 \cdot 9^j + 1}{8}\right) \equiv 0 \pmod 3$.
- **Theorem 3.3** (`cubicPartitionAltCount_infinite_family_two`): for all $j, n \ge 0$,
  $A\!\left(3 \cdot 9^{j+1} n + \frac{23 \cdot 9^{j+1} + 1}{8}\right) \equiv 0 \pmod 3$.
