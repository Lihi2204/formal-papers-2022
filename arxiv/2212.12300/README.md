# Matrix Based Adaptive Short Block Cipher (`arXiv:2212.12300`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, theorems, algebraic cipher
constructions, and inversion proofs in Awnon Bhowmik, *Matrix Based Adaptive Short Block Cipher*
(`arXiv:2212.12300`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Matrix Based Adaptive Short Block Cipher*
- **Author(s)**: Awnon Bhowmik
- **Copyright**: Copyright © 2022 Awnon Bhowmik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.12300 (`arXiv:2212.12300v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all mathematical definitions, theorem statements, algebraic identities,
and encryption/decryption round-trip properties in `main.tex`
(`arXiv:2212.12300`):

- **Section 3** (`main.tex:83-115`): invertible matrix cipher round-trip (`hill_decrypt_encrypt`,
  `hill_decrypt_encrypt_right`).
- **Section 6** (, `main.tex:124-154`): Cantor pairing function (`eq:1`) with explicit
  inverse bijection and primitive-recursiveness proof (`primrec_cantorPair`), **Theorem 1**
  (, product of `n` consecutive integers is divisible by `n`, proved by the
  pigeonhole principle as in the paper, plus the factorial strengthening), divisibility
  `6 ∣ n³ - n`, cubic initial encoding (`eq:encode`), positivity for prime keys, and exact
  computable natural-number decoding.
- **Sections 7–8** (`main.tex:156-234`): general-to-depressed cubic reduction, discriminant and
  unconditional integer non-singularity via Mathlib's `Cubic.discr`, derivative and strict
  monotonicity of `f(x) = x³ - x - 6t` on `(1/√3, ∞)` and `ℤ⁺`, uniqueness of real and positive
  integer roots, exact real Cardano closed-form decoding, and the worked example (`'A'`, `x = 65`,
  `y = 13`, `t = 79079`, `n = 78`).
- **Section 9** (`main.tex:235-270`): `2 × 2` block packing with `0`-padding, Fibonacci `Q`-matrix
  powers `Qⁿ` and unimodular inverse `(Qⁿ)⁻¹`, 2D rotation matrices `R(θ)` and quarter-turn
  integer matrices `θ = m π / 2`, single-block and full end-to-end encryption/decryption
  round-trips (both exact real Cardano and computable integer/rational variants), plus an
  unconditional non-degenerate 2-block witness (`cipher_end_to_end_nonvacuity_witness`).
- **Sections 10–12** (`main.tex:271-317`): determinant properties (`Matrix.det_transpose`,
  `Matrix.det_smul`), orthogonality (`R⁻¹ = Rᵀ`, `Matrix.specialOrthogonalGroup`, bridge to
  `TauCeti`'s `Matrix.SpecialLinearGroup.rotation`), exact characterization of integer-valued 2D
  rotation matrices, rectangular Gram-matrix symmetry and invertibility criteria, odd-order
  skew-symmetric singularity, and automated `2 × 2` key non-singularity via column linear
  independence.

Qualitative prose remarks regarding empirical runtime, security heuristics, credit-card industry
deployment, and external implementation code (`main.tex:56, 81, 256-257, 269, 318-319`) are
non-mathematical commentary and are outside the scope of formalization.

## Module Structure

| Module | Source sections (`main.tex`) | Key declarations (`namespace Papers.arxiv_2212_12300`) |
| :--- | :--- | :--- |
| `Papers.arxiv_2212_12300.InitialEncoding` | Section 6 (`124–154`) | `cantorPair`, `cantorPairEquiv`, `primrec_cantorPair`, `dvd_prod_consecutive`, `factorial_dvd_prod_consecutive`, `six_dvd_cube_sub_self`, `encodePair`, `encodePair_pos_of_prime`, `decodePairNat`, `decodePairNat_encodePair_of_prime` |
| `Papers.arxiv_2212_12300.DepressedCubic` | Sections 7–8 (`156–234`) | `depressed_cubic_reduction`, `encodingCubic_discr`, `encodingCubic_discr_ne_zero_int`, `encodingCubic_singularity_iff_real`, `encodingCubic_neg_singularity_counterexample`, `hasDerivAt_encodingCubicEval`, `strictMonoOn_encodingCubicEval_Ioi`, `strictMonoOn_encodingCubicEval_posInt`, `cardanoRoot`, `cardanoDecodeReal_encodePair_of_prime`, `example_encode_65_13`, `example_cardanoRoot_79079` |
| `Papers.arxiv_2212_12300.MatrixProperties` | Sections 3, 9–12 (`83–115, 242–253, 271–317`) | `hill_decrypt_encrypt`, `det_transpose_eq`, `det_smul_eq`, `fibQ`, `fibQ_pow`, `det_fibQ_pow`, `fibQPowInv`, `rotMatrix`, `rotMatrix_eq_tauCeti_rotation_neg`, `rotMatrix_mem_specialOrthogonalGroup`, `rotMatrix_int_entries_iff_quarter_turn`, `isUnit_transpose_mul_self_iff_injective`, `det_transpose_mul_self_eq_zero_of_lt`, `transpose_mul_self_singular_1x2_witness`, `det_eq_zero_of_odd_skewSymm`, `colIndep2x2_iff_det_ne_zero`, `colIndep2x2_iff_isUnit` |
| `Papers.arxiv_2212_12300.BlockCipher` | Sections 9 & 11 (`235–270, 283–284`) | `packBlocks4`, `unpackBlocks4`, `unpackBlocks4_packBlocks4`, `encryptBlock`, `decryptBlock`, `decryptBlock_encryptBlock`, `decryptBlockRotKey_encryptBlock`, `decryptBlockRat_encryptBlockInt`, `encryptMessage`, `decryptMessageCardano_encryptMessage`, `decryptMessageCardano_encryptMessage_of_colIndep`, `decryptMessageInt_encryptMessageInt`, `cipher_end_to_end_nonvacuity_witness` |
| `Papers.arxiv_2212_12300` | Umbrella re-export | Re-exports all four modules above. |

## Formalization Notes

1. **Real singularity roots of the depressed cubic (`main.tex:166-167`, `arXiv:2212.12300`)**:
   In Section 7, the non-singularity condition `27(-6t)² + 4(-1)³ = 4(243t² - 1) ≠ 0` is simplified
   on line 167 to `t ≠ √3 / 27`, omitting the negative real root `t = -√3 / 27`. Over `ℝ`,
   `Papers.arxiv_2212_12300.encodingCubic_neg_singularity_counterexample` exhibits
   `t = -√3 / 27 ≠ √3 / 27` with `243t² - 1 = 0`, and
   `Papers.arxiv_2212_12300.encodingCubic_singularity_iff_real` establishes the exact real
   characterization `t = √3 / 27 ∨ t = -√3 / 27`. Since neither root is an integer, the paper's
   conclusion for `t ∈ ℤ` holds unconditionally (`encodingCubic_non_singular_int`,
   `encodingCubic_discr_ne_zero_int`).

2. **Rectangular Gram-matrix dimensions and invertibility (`main.tex:285`, `arXiv:2212.12300`)**:
   In Section 11, line 285 states that for an `m × n` matrix `M` (with `Mᵀ` of order `n × m`),
   the product `Mᵀ M` is a square symmetric matrix of order `m × m`. In fact, `Mᵀ M` has order
   `n × n` (`isSymm_transpose_mul_self_order`), whereas `M Mᵀ` has order `m × m`
   (`isSymm_mul_transpose_self_order`). Furthermore, `Mᵀ M` is not automatically invertible as a
   key matrix `K`: whenever `m < n`, `det(Mᵀ M) = 0` (`det_transpose_mul_self_eq_zero_of_lt`,
   illustrated by the nonzero `1 × 2` witness `transpose_mul_self_singular_1x2_witness`). Over `ℝ`,
   `Mᵀ M` is invertible if and only if `M` has full column rank
   (`isUnit_transpose_mul_self_iff_injective`).

3. **Exact Cardano evaluation and block unpadding order (`main.tex:208-209, 265-266`)**:
   In Section 8, lines 208–209 display decimal approximations (`474474` and `7.9 × 10⁻⁸`) for the
   resolvent roots of `t = 79079`; our formalization proves the exact real Cardano identity
   `cardanoRoot 79079 = 78` (`example_cardanoRoot_79079`) and its general form
   `cardanoRoot_encodePair` for all `2 ≤ x + y`. In Section 9.2, steps 5–6 list initial decoding
   before flattening `2 × 2` blocks and stripping `0`-padding; because padded zeros carry no
   paired prime while every encoded value with prime `y` is strictly positive
   (`encodePair_pos_of_prime`), end-to-end decryption (`decryptMessageCardano`,
   `decryptMessageInt`) flattens the decrypted blocks and strips trailing zeros before invoking
   the pairwise decoder.
