# Formalization of *A novel public key cryptography based on generalized Lucas matrices* (`arXiv:2202.08156v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled LaTeX source `5thLucasCryptography.tex` (`arXiv:2202.08156v1`).

### 1. General $k \times k$ Display Template for the Initial Lucas Matrix $L_k^{(0)}$

- **Source location**: Section 3.2, Equation (3.7) (and the $n = 1$ display in the proof of Theorem 3.3).
- **Note**: Evaluating the defining recurrence matrix $L_k^{(n)}$ (Equation (3.6)) at $n = 0$ gives, for column $j \ge 1$ and row $i$,
  $$(L_k^{(0)})_{i, j} = \sum_{r = j - i - 1}^{k - i - 2} l_{k, r}.$$
  Using $l_{k, 0} = k$, $l_{k, r} = 2^r - 1$ for $1 \le r < k$, and $l_{k, -m} = -1$ for $1 \le m < k$, the exact closed-form entries are:
  - for $i + 1 < j$: $2^{k - 1 - i} - 2^{j - 1 - i} - (k - j)$, which equals $7 \cdot 2^{k - 4 - i} - 3$ at $j = k - 3$ and $3 \cdot 2^{k - 3 - i} - 2$ at $j = k - 2$;
  - for $i + 1 = j$: $2^{k - 1 - i} + i$, which equals $2^{k - 3} + 2$ in row $3$ ($i = 2$, $j = 3$).

  In the printed general-$k$ template in Equation (3.7), the entries in columns $k - 3$ and $k - 2$ are printed as $7 \cdot 2^{k-4}, 7 \cdot 2^{k-5}, 7 \cdot 2^{k-6}$ and $3 \cdot 2^{k-3}, 3 \cdot 2^{k-4}, 3 \cdot 2^{k-5}$ without the additive offsets $-3$ and $-2$ (and similarly in $L_k^{(1)}$ in the proof of Theorem 3.3), and row $3$, column $4$ is printed as $2^{k-3} + 1$ rather than $2^{k-3} + 2$. Notably, all four concrete matrices in Example 1 ($k = 2, 3, 4, 5$) agree with the exact recurrence values rather than the abbreviated template.
- **Lean counterexample & amended theorem**:
  - `Papers.arxiv_2202_08156.erratum_initial_lucas_matrix_six` ([GenLucasMatrix.lean](Papers/arxiv_2202_08156/GenLucasMatrix.lean)) constructs the literal displayed template `displayedInitLucasMatrixSix` at $k = 6$ and proves that it differs from `genLucasMatrix 6 0` at entries $(0, 3)$ ($28 \ne 25$), $(0, 4)$ ($24 \ne 22$), and $(2, 3)$ ($7 \ne 10$, as well as $2^{6-3} + 1 = 9 \ne 10$), and violates $Q_6^1 L = L_6^{(1)}$.
  - `Papers.arxiv_2202_08156.genLucasMatrix_zero_apply` ([GenLucasMatrix.lean](Papers/arxiv_2202_08156/GenLucasMatrix.lean)) establishes the exact closed-form entry formula for `genLucasMatrix k 0` for all $k \ge 2$, and `Papers.arxiv_2202_08156.genLucasMatrix_eq_fib_mul` proves $L_k^{(n)} = Q_k^n L_k^{(0)}$ for all $k \ge 2$ and $n \in \mathbb{Z}$.

### 2. Invertibility of $H = (L_\lambda^{(0)})^2 \pmod p$ in Section 4.1

- **Source location**: Section 4.1 (Algorithm: Encryption and Decryption Algorithms).
- **Note**: In Step 3 of the Decryption Algorithm, the receiver computes $K^* \leftarrow L_\lambda^{(-s)} H^{-1} \pmod p$ where $H = (L_\lambda^{(0)})^2$, without requiring $\gcd(\det(L_\lambda^{(0)}), p) = 1$ (equivalently $p \nmid \det(L_\lambda^{(0)})$). When $p \mid \det(L_\lambda^{(0)})$, $H$ is not invertible modulo $p$ and the Affine-Hill encryption map fails to be injective even when all stated ElGamal key-generation hypotheses hold and $\lambda \ge 2$.
- **Lean counterexample & amended theorem**:
  - `Papers.arxiv_2202_08156.erratum_algorithm_singular_modulus_eleven` ([LucasCryptosystem.lean](Papers/arxiv_2202_08156/LucasCryptosystem.lean)) takes the odd prime $p = 11$, primitive root $\alpha = 2 \pmod{11}$, receiver secret $d = 7$ ($1 < 7 < \phi(11) = 10$), and sender ephemeral exponent $e = 4$ ($1 < 4 < 10$), yielding signature $s \equiv 5 \pmod{11}$ and shared secret order $\lambda \equiv 3 \pmod{11}$ ($\lambda \ge 2$). Because $\det(L_3^{(0)}) = 44 = 4 \cdot 11 \equiv 0 \pmod{11}$, $H \pmod{11}$ is not a unit in $M_3(\mathbb{Z}/11\mathbb{Z})$ and distinct plaintext blocks $[0, 0, 0]$ and $[2, 1, 5]$ encrypt to the same ciphertext block.
  - `Papers.arxiv_2202_08156.lucasCryptosystem_correct` ([LucasCryptosystem.lean](Papers/arxiv_2202_08156/LucasCryptosystem.lean)) includes the explicit hypothesis `¬ (p : ℤ) ∣ (genLucasMatrix lamAlice.val 0).det` and proves full encryption–decryption roundtrip correctness.

### 3. Order Lower Bound $\lambda \ge 2$ in Section 4.1

- **Source location**: Section 4.1 (Algorithm: Encryption and Decryption Algorithms).
- **Note**: Generalized Lucas sequences $\{l_{k,n}\}$ and matrices $L_k^{(n)}$ are defined in Section 3.2 for order $k \ge 2$. In Section 4.1, $\lambda \equiv E_2^e \pmod p$ is taken as the order of the Lucas sequence for $1 < D < \phi(p)$ and $1 < e < \phi(p)$, without excluding the case $E_2^e \equiv 1 \pmod p$ (which occurs whenever the multiplicative order of $E_2$ divides $e$).
- **Lean counterexample & amended theorem**:
  - `Papers.arxiv_2202_08156.erratum_algorithm_order_one_thirtyseven` ([LucasCryptosystem.lean](Papers/arxiv_2202_08156/LucasCryptosystem.lean)) uses the paper's own public key from Example 2 ($p = 37$, $\alpha = 17$, $d = 10$, $E_2 \equiv 28 \pmod{37}$) with ephemeral exponent $e = 18$ ($1 < 18 < \phi(37) = 36$), yielding $\lambda \equiv 28^{18} \equiv 1 \pmod{37}$, outside the $k \ge 2$ domain of generalized Lucas matrices.
  - `Papers.arxiv_2202_08156.lucasCryptosystem_correct` ([LucasCryptosystem.lean](Papers/arxiv_2202_08156/LucasCryptosystem.lean)) includes the explicit hypothesis `2 ≤ lamAlice.val`, and `Papers.arxiv_2202_08156.exists_valid_lucasCryptosystem_session` verifies that all hypotheses of `lucasCryptosystem_correct` hold jointly on the paper's session $(p, \alpha, d, e) = (37, 17, 10, 23)$.

## Source & Attribution

- **Title**: *A novel public key cryptography based on generalized Lucas matrices*
- **Author(s)**: Kalika Prasad, Hrishikesh Mahato, Munesh Kumari
- **Copyright**: Copyright © 2022 Kalika Prasad, Hrishikesh Mahato, Munesh Kumari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.08156 (`arXiv:2202.08156v1`); DOI: https://doi.org/10.22049/CCO.2024.28022.1419; Communications in Combinatorics and Optimization 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, lemmas, theorems, corollaries, encryption/decryption algorithms, worked numerical examples, and key-space formulas in `5thLucasCryptography.tex` (`arXiv:2202.08156v1`).

- **Cryptographic hardness remarks**: Section 5's computational hardness commentary regarding discrete logarithms is informal security discussion in the preprint; the algebraic key-space formula $\lvert\mathrm{GL}_\lambda(\mathbb{F}_p)\rvert = \prod_{i=0}^{\lambda-1} (p^\lambda - p^i)$ and the lower bound $\lvert\mathrm{GL}_{50}(\mathbb{F}_{37})\rvert > 3 \times 10^{3920}$ are formalized as proved theorems.
- **Formalization notes**: Three minor side conditions and display offsets in `arXiv:2202.08156v1` are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module |
|:--- |:--- |:--- |
| Section 2 (Equations (2.1)–(2.3), Section 2.1) | Affine-Hill cipher over commutative rings and `ZMod p`, primitive roots modulo $n$, Gauss's primitive root criterion, ElGamal setup & key recovery | [ElGamalAffineHill.lean](Papers/arxiv_2202_08156/ElGamalAffineHill.lean) |
| Section 3.1 (Equations (3.1)–(3.2), Theorem 3.1, Lemma 3.2) | Two-sided $k$-step Fibonacci sequence $\{f_{k,n}\}_{n \in \mathbb{Z}}$, matrices $Q_k^n$, row-shift action, $\mathrm{GL}_k(\mathbb{Z})$ power laws, determinants | [GenFibonacciMatrix.lean](Papers/arxiv_2202_08156/GenFibonacciMatrix.lean) |
| Section 3.2 (Equations (3.3)–(3.7), Example 1, Theorems 3.3–3.8, Lemma 3.9, Theorem 3.10) | Two-sided generalized Lucas sequence $\{l_{k,n}\}$ via matrix trace, $L_k^{(n)}$, initial matrix $L_k^{(0)}$, Example 1, factorization $L_k^{(n)} = Q_k^n L_k^{(0)} = L_k^{(0)} Q_k^n$, determinant, inverse $L_k^{(-n)} H^{-1}$, modular determinant reduction | [GenLucasMatrix.lean](Papers/arxiv_2202_08156/GenLucasMatrix.lean) |
| Section 4 (Sections 4.1–4.2, Examples 2–3, Table 1) | Generalized Lucas ElGamal–Affine-Hill encryption/decryption, end-to-end correctness (`lucasCryptosystem_correct`), Table 1 and `NOBLE2022` worked example over $\mathbb{F}_{37}$ | [LucasCryptosystem.lean](Papers/arxiv_2202_08156/LucasCryptosystem.lean) |
| Section 5 (Equation (5.1)) | Key-space cardinality $\lvert\mathrm{GL}_\lambda(\mathbb{F}_p)\rvert$ and numerical lower bound at $p = 37, \lambda = 50$ | [ElGamalAffineHill.lean](Papers/arxiv_2202_08156/ElGamalAffineHill.lean) |
| Umbrella Export | Re-exports all modules under `Papers.arxiv_2202_08156` | [../arxiv_2202_08156.lean](Papers/arxiv_2202_08156/) |
