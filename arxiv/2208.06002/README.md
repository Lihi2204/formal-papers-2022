# A review of cryptosystems based on multi layer chaotic mappings (`arXiv:2208.06002`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, identities, and theorems in
*A review of cryptosystems based on multi layer chaotic mappings* (`arXiv:2208.06002`),
proved unconditionally under standard Lean axioms in `namespace Papers.arxiv_2208_06002`.

## Source & Attribution

- **Title**: *A review of cryptosystems based on multi layer chaotic mappings*
- **Author(s)**: Awnon Bhowmik, Emon Hossain, Mahmudul Hasan
- **Copyright**: Copyright © 2022 Awnon Bhowmik, Emon Hossain, Mahmudul Hasan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.06002 (`arXiv:2208.06002v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules and Formalized Results

All declarations live in `namespace Papers.arxiv_2208_06002` and are re-exported by
`Papers/arxiv_2208_06002.lean`:

| Module | Source section (`main.tex`) | Main formalized declarations |
| :--- | :--- | :--- |
| `Defs.lean` | §§3–4, 5.2.2, 6.1–6.2, 7.1, 7.5–7.6 (`main.tex:93-344`) | `logisticMap`, `generalizedLogisticMap`, `arnoldCatMatrix`, `arnoldCatMatrixInv`, `genCatMatrix`, `genCatMatrixInv`, `fibMatrix`, `arnoldMinPeriod` (Definition 1, `main.tex:126-129`), `genCatMinPeriod`, `fib` (Definition 2, `main.tex:205-208`), `arnoldTorusMap`, `arnoldFractMap`, `genCatMapZMod`, `HexSecretKey`, `encryptMatrix`, `decryptMatrix`, `shannonEntropyBase`, `shannonEntropy`, `det_arnoldCatMatrix`, `det_genCatMatrix`, `swapMatrix_mul_arnoldCatMatrix_mul_swapMatrix` |
| `FibonacciAndCatMap.lean` | §4 (`main.tex:98-129`), §5.2.2 (`main.tex:202-217`) | `arnoldTorusMap_leftInverse`, `arnoldTorusMap_rightInverse`, `arnoldFractMap_leftInverse`, `arnoldFractMap_rightInverse`, `genCatMapZMod_leftInverse`, `genCatMapZMod_rightInverse`, `arnoldCatMapZMod_periodic`, `genCatMapZMod_periodic`, `fib_recurrence`, `fibMatrix_pow`, `fibMatrix_sq`, `arnoldCatMatrix_pow`, `arnoldCatMatrixZMod_pow_eq_one_iff`, `arnoldMinPeriod_eq_sInf_fib`, exact periods `arnoldMinPeriod_one` through `arnoldMinPeriod_seven` |
| `DysonFalk.lean` | §5.2.1 Theorem 1, eqs. `eq.1`–`eq.5` (`main.tex:173-199`) | `arnoldMinPeriod_mul_of_coprime`, `arnoldMinPeriod_prime_pow_dvd`, `arnoldMinPeriod_five_pow`, `arnoldMinPeriod_prime_dvd_half_sub_or_add`, `theorem1_eq1`, `theorem1_eq2`, `theorem1_eq3`, `theorem1_eq4`, `theorem1_eq5`, `theorem1_eq5_rat`, `theorem1_eq5_real`, `theorem1_dyson_falk`, `theorem1_sharpness_witnesses` |
| `GeneralizedCatMap.lean` | §6.2.1 Theorem 2 (`main.tex:240-251`) | `genCatMatrixZMod_add_inv`, `genCatMatrixZMod_sq`, `theorem2_case1`, `theorem2_case1_of_one_lt_mul`, `theorem2_case2`, `theorem2_case3`, `theorem2_case4`, `theorem2_case5`, `theorem2_case6`, `theorem2_generalized_cat_map`, `theorem2_witness_two_three` |
| `CryptosystemAnalysis.lean` | §§3, 6.1.1, 7.1–7.3, 7.5, 7.6.2 (`main.tex:90-96, 227-235, 256-344`) | `logisticMap_mem_Ioo`, `logisticMap_iterate_mem_Ioo`, `logisticMap_le_div_four`, `generalizedLogisticMap_zero`, `generalizedLogisticMap_peak`, `generalizedLogisticMap_one`, `generalizedLogisticMap_mem_Icc`, `generalizedLogisticMap_continuous`, `generalizedLogisticMap_half`, `card_hexSecretKey`, `card_hexKeyPrefix30`, `card_hexKeyPrefix30_gt_two_pow_100`, `decryptMatrix_encryptMatrix`, `encryptMatrix_decryptMatrix`, `shannonEntropyBase_two_eq_cslib`, `shannonEntropy_nonneg`, `shannonEntropy_le_log_card`, `shannonEntropy_fin256_le_eight`, `shannonEntropy_uniform_fin256` |

## Upstream Declarations Reused

- `Mathlib`: `Nat.fib` (`Mathlib.Data.Nat.Fib.Basic`), `orderOf` (`Mathlib.GroupTheory.OrderOfElement`), `ZMod.chineseRemainder` (`Mathlib.Data.ZMod.Basic`), `UnitAddCircle` (`Mathlib.Topology.Instances.AddCircle.Real`), `Int.fract` (`Mathlib.Algebra.Order.Floor.Defs`), `Real.logb` (`Mathlib.Analysis.SpecialFunctions.Log.Base`).
- `TauCeti`: `TauCeti.catMap` (`TauCeti.Dynamics.CatMap`, shown conjugate via coordinate swap to `arnoldCatMatrix` in `swapMatrix_mul_arnoldCatMatrix_mul_swapMatrix`).
- `Cslib` & `CslibFrontier`: `Cslib.Probability.PMF.uniformOfFintype` (`Cslib.Probability.PMF`) and `Cslib.Probability.PMF.entropy` along with `entropy_eq_sum`, `entropy_nonneg`, `entropy_uniform`, and `entropy_le_log_card` (`CslibFrontier.Probability.Entropy`).

## Scope & Formalization Notes

- **Scope**: All formal mathematical definitions, equations, and theorems in `main.tex` (Definitions 1–2, Theorems 1–2, Arnold's and generalized cat map dynamics and Fibonacci matrix formulas, logistic and generalized logistic map invariants, hexadecimal key-space sizes, two-layer cat-map/XOR decryption invertibility, and Shannon entropy bounds) are formalized and proved under standard Lean axioms. Empirical simulation tables (Tables 1–3, `main.tex:322-379`), numerical Lyapunov exponent plots (Figure 1, `main.tex:154-159`), and informal cryptographic commentary (Sections 1–2, 5.1, 5.2.3, 7.2, 7.4, 7.6.1, 7.7, 8) are descriptive/experimental sections outside theorem formalization.
- **Exponent ranges in Theorem 1 (`main.tex:173-199`, `arXiv:2208.06002`)**: In equations `eq.2` (`N = 2 \cdot 5^y`) and `eq.4` (`N = 5^y`, `N = 6 \cdot 5^y`), the source omits the explicit lower bound on the integer exponent `y`. Because `m_2 = 3 \ne 6 = 3 \cdot 2` (`arnoldMinPeriod_two`) and `m_1 = 1 \ne 2 = 2 \cdot 1` (`arnoldMinPeriod_one`), while `m_6 = 12 = 2 \cdot 6` (`arnoldMinPeriod_six`), no single uniform choice of `y \ge 0` or `y \ge 1` fits all three families simultaneously. Following Dyson and Falk (1992), `theorem1_eq2`, `theorem1_eq4`, and `theorem1_eq5` state `y \ge 1` for `2 \cdot 5^y` and `5^y` and `y \ge 0` for `6 \cdot 5^y`, and `theorem1_sharpness_witnesses` records the boundary values `m_1 = 1`, `m_2 = 3`, `m_5 = 10`, `m_6 = 12`, `m_{10} = 30`, and `m_{14} = 24`.
- **Notation and parameter domains in Definition 1 and Theorem 2**: In Definition 1 (`main.tex:128`), `A_n` denotes the matrix power `A^n` (as written in `main.tex:214,216`), and the minimal period is variously denoted `\prod_A(N)`, `m_N`, and `\Gamma(N)` across sections. In Theorem 2 (`main.tex:240-251`), the generalized cat map parameters `a, b` are positive integers (`0 < a`, `0 < b`, matching Bao and Yang 2012, since `a = 0` or `b = 0` yields a degenerate shear with smaller period). In item 1 (`N = ab + 1`), `theorem2_case1` matches the paper's hypotheses `a \ne 1` and `b \ne 1`, while `theorem2_case1_of_one_lt_mul` records the slightly sharper sufficient condition `1 < a b`.
