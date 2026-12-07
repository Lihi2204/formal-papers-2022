# RSA Cryptosystem for Rings with Commuting Ideals (`arXiv:2206.14775v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line references below refer to the compiled LaTeX source `main.tex` (`arXiv:2206.14775v1`, Marat Nasrutdinov and Serge Tronin, *RSA cryptosystem for rings with commuting ideals*).

### 1. Denominator in Euler's Function for Quadratic Integer Rings (Section 3, Example 3, lines 198–202)

- **Source statement**: For $R = \mathbb{Z}[\sqrt{k}]$ and $m = a + b\sqrt{k} \in R$, Example 3 writes
  $$\varphi(m) = |\nu(m)| \prod_{p \mid m} \left(1 - \frac{1}{N(m)}\right),$$
  with $N(m)$ rather than $|N(p)|$ inside the product over prime divisors $p \mid m$ (without absolute value bars when $N(p) < 0$), and without noting that prime-element / prime-ideal factorization requires $\mathbb{Z}[\sqrt{k}]$ to be a PID / Dedekind domain.
- **Counterexample**: In $R = \mathbb{Z}[\sqrt{-1}] = \mathbb{Z}[i]$ and $m = 2 = -i(1 + i)^2$, the unique Gaussian prime divisor up to associates is $p = 1 + i$ with $N(p) = 2$, while $\nu(2) = |R / (2)| = 4$ and $N(2) = 4$. The actual cardinality of the unit group is $\varphi((2)) = |(\mathbb{Z}[i] / (2))^\times| = 2$, whereas $|\nu(m)| \prod_{p \mid m} (1 - 1 / N(m)) = 4 (1 - 1/4) = 3 \ne 2$. Formalized in `Papers.arxiv_2206_14775.gaussianInt_eulerTotient_two_ne_literal_example3`.
- **Formalization resolution**: `Papers.arxiv_2206_14775.zsqrtd_eulerTotient_span_eq_prod_primes` uses $|N(p)|$ under `[IsDomain (ℤ√d)] [IsPrincipalIdealRing (ℤ√d)]` (and `zsqrtd_eulerTotient_span_eq_prod_heightOneSpectrum` gives the general `[IsDedekindDomain (ℤ√d)]` prime-ideal formula using $N(\mathfrak{p})$).

### 2. Final Factor Subscript in Multiplicativity of Euler's Function (Section 3, Theorem 3, lines 207 and 214)

- **Source statement**: Both the statement of Theorem 3 (line 207) and the end of its proof (line 214) print $\varphi(A_1) \varphi(A_2) \dots \varphi(A_1)$ with final subscript $1$ instead of $n$, even though the intermediate expression on line 214 writes $\prod_{i=1}^n |U(R / A_i)|$.
- **Counterexample**: In $R = \mathbb{Z}$ with pairwise comaximal ideals $A_1 = 2\mathbb{Z}$ and $A_2 = 3\mathbb{Z}$, $\varphi(A_1 A_2) = \varphi(6\mathbb{Z}) = 2 = \varphi(A_1)\varphi(A_2)$, whereas $\varphi(A_1)\varphi(A_1) = 1 \cdot 1 = 1 \ne 2$. Formalized in `Papers.arxiv_2206_14775.eulerTotient_int_two_mul_three_ne_sq_first`.
- **Formalization resolution**: `Papers.arxiv_2206_14775.eulerTotient_finProd` and `Papers.arxiv_2206_14775.eulerTotient_noncommProd` state the intended product $\prod_{i=1}^n \varphi(A_i)$.

### 3. Omitted Power-Reproduction Hypothesis in Theorem 4 (Section 4, lines 245–249)

- **Source statement**: Line 245 introduces Theorem 4 as a direct consequence of Jacobson's commutativity theorem for rings satisfying $x^{n(x)} = x$, while the formal statement of Theorem 4 (line 248) reads *"Let $A$ be an ideal of a CI-ring $R$ then $R/A$ is a commutative ring"* without repeating the hypothesis from Definition 3 that $x^{n(x)} \equiv x \pmod{A}$ (or that $A$ is an RSA-ideal). (In Definition 3, line 240 also prints $ed \equiv 1 + \varphi(A)t$ instead of the intended equality $ed = 1 + \varphi(A)t$ from line 221.)
- **Counterexample**: The matrix ring $R = M_2(\mathbb{Z})$ is a unital CI-ring (`Ring.isCommutingIdealRing_matrix_fin_two_int`), yet for the zero two-sided ideal $A = \{0\}$ the quotient $R / A \cong M_2(\mathbb{Z})$ is noncommutative. Formalized in `Papers.arxiv_2206_14775.exists_not_comm_quotient_of_isCommutingIdealRing`.
- **Formalization resolution**: `Papers.arxiv_2206_14775.quotient_mul_comm_of_forall_exists_pow_sub_mem` and `Papers.arxiv_2206_14775.quotient_mul_comm_of_isRSAIdeal` include the power-reproduction and RSA-ideal hypotheses respectively.

### 4. Distinctness and Field-Quotient Conditions in Theorem 5 (Section 4, lines 253–292)

- **Source statement**: Theorem 5 (line 254) characterizes RSA-ideals $A$ of a CI-ring $R$ by $A = M_1 M_2 \cdots M_k$ for maximal ideals $M_i$, without explicitly requiring $M_1, \dots, M_k$ to be pairwise distinct or requiring the simple quotients $R / M_j$ to be skew fields (assumed on line 283 when applying the Chinese Remainder Theorem and Lagrange's theorem).
- **Counterexamples**:
  1. *Repeated maximal ideals*: In $R = \mathbb{Z}$, $M_1 = M_2 = 3\mathbb{Z}$ are maximal ideals whose product $A = M_1 M_2 = 9\mathbb{Z}$ has finite quotient and $\varphi(9\mathbb{Z}) = 6 > 2$, yet $A$ is not an RSA-ideal because $e = d = 5$ satisfies $1 < 5 < 6$, $\gcd(5, 6) = 1$, and $5 \cdot 5 = 1 + 6 \cdot 4$, while $3^{25} \equiv 0 \not\equiv 3 \pmod{9}$. Formalized in `Papers.arxiv_2206_14775.not_isRSAIdeal_int_span_nine`.
  2. *Non-field simple quotients*: In the unital CI-ring $R = M_2(\mathbb{Z})$, the two-sided ideal $M_1 = M_2(2\mathbb{Z})$ is maximal with finite quotient $R / M_1 \cong M_2(\mathbb{F}_2)$ and $\varphi(M_1) = |\mathrm{GL}_2(\mathbb{F}_2)| = 6 > 2$, yet $M_1$ is not an RSA-ideal because the nonzero nilpotent matrix unit $E_{0,1}$ satisfies $E_{0,1}^2 = 0$, so $E_{0,1}^{25} \equiv 0 \not\equiv E_{0,1} \pmod{M_2(2\mathbb{Z})}$. Formalized in `Papers.arxiv_2206_14775.not_isRSAIdeal_matrix_fin_two_span_two`.
- **Formalization resolution**: `Papers.arxiv_2206_14775.isRSAIdeal_iff_exists_finProd_isMaximal` (and `isRSAIdeal_iff_exists_iInf_isMaximal`) requires `Finite (R ⧸ A)`, `2 < eulerTotient A`, pairwise distinctness `Pairwise (fun i j ↦ M i ≠ M j)`, and reduced quotients `∀ i, IsReduced (R ⧸ M i)` (which holds automatically over commutative rings in `isRSAIdeal_iff_exists_finProd_isMaximal_of_commRing`).

## Source & Attribution

- **Title**: *RSA cryptosystem for rings with commuting ideals*
- **Author(s)**: Marat Nasrutdinov, Serge Tronin
- **Copyright**: Copyright © 2022 Marat Nasrutdinov, Serge Tronin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.14775 (`arXiv:2206.14775v1`); DOI: https://doi.org/10.1134/S1995080222150227; published in *Lobachevskii Journal of Mathematics*, Vol. 43, No. 12, pp. 3587–3592 (2022).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization covers the mathematical definitions, propositions, theorems, corollaries, and algebraic examples of Marat Nasrutdinov and Serge Tronin, *RSA cryptosystem for rings with commuting ideals* (`main.tex`, `arXiv:2206.14775v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. All paper-specific declarations reside inside `namespace Papers.arxiv_2206_14775`.

Scope notes:
- **Section 2, Example 3 (Leavitt path algebras)**: line 145 cites Rangaswamy (*The Multiplicative Ideal Theory of Leavitt Path Algebras of Directed Graphs - A Survey*, Theorem 4.2) for directed graphs; this formalization proves the CI-ring property for arbitrary directed graphs (including infinite vertex sets, infinite emitters, and directed cycles) on `Quiver.RowFiniteLeavittPathAlgebra` and for arbitrary finite-vertex directed graphs (including infinite emitters and directed cycles) on unital `Quiver.LeavittPathAlgebra` over any field, together with concrete acyclic, cyclic, and infinite-emitter (`Quiver.InfiniteEmitterTwoQuiver`) graph witnesses.
- **Section 5 (Conclusions and open problems)**: lines 297–325 consist of informal cryptographic commentary and open problems without formal theorem statements.

## Module Structure

- [`Papers/arxiv_2206_14775/LeavittPathApproximation.lean`](Papers/arxiv_2206_14775/LeavittPathApproximation.lean): finite-support reduction of ideal commutativity for `RowFiniteLeavittPathAlgebra` over arbitrary directed graphs to finite row-finite truncations and idempotent corners.
- [`Papers/arxiv_2206_14775/CommutingIdeals.lean`](Papers/arxiv_2206_14775/CommutingIdeals.lean): Section 2 — rings with commuting ideals (CI-rings, Definition 1), permanence under homomorphic images, finite direct products, matrix rings, and idempotent corners (Theorem 1), noncommutative principal ideal domains (Example 2), Hurwitz quaternions (Example 2.1), skew polynomial rings $K[x; \alpha, \delta]$ over division rings (Example 2.2), Leavitt path algebras of arbitrary directed graphs (Example 3), the noncommutative Chinese Remainder Theorem (Theorem 2), and the comaximal product-equals-intersection identity (Corollary 1).
- [`Papers/arxiv_2206_14775/EulerTotient.lean`](Papers/arxiv_2206_14775/EulerTotient.lean): Section 3 — Euler's function $\varphi(A) = |U(R / A)|$ for two-sided ideals (Definition 2), multiplicativity on pairwise comaximal ideals in CI-rings (Theorem 3), and closed-form formulas and witnesses on $\mathbb{Z}$, $\mathbb{Z}[i]$, $\mathbb{Z}[\sqrt{k}]$, and $\mathbb{F}_q[X]$ (Examples 1–4).
- [`Papers/arxiv_2206_14775/RSACryptosystem.lean`](Papers/arxiv_2206_14775/RSACryptosystem.lean): Section 4 — RSA encryption/decryption and complete systems of remainders modulo $A$, RSA-ideals (Definition 3), commutativity of $R / A$ via Jacobson's Commutativity Theorem (Theorem 4), characterization of RSA-ideals as products and intersections of pairwise distinct maximal ideals with reduced quotients (Theorem 5), unrestricted coprime encryption exponents (Corollary 2), and commutative and noncommutative RSA-ideal witnesses.
- `## Formalization Notes`: formalization notes and machine-checked counterexamples documenting minor statement discrepancies in `arXiv:2206.14775v1`.

## Reusable Library Foundations

- `PaperLib.RingTheory.TwoSidedIdeal.Commuting`: `Ring.IsCommutingIdealRing`, closure properties, four-way noncommutative CRT `TwoSidedIdeal.crt_tfae`, and comaximal ideal product laws.
- `PaperLib.RingTheory.Jacobson.Commutativity`: Jacobson's Commutativity Theorem for power-reproducing rings and two-sided ideal quotients.

## Build & Verification

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_2206_14775.LeavittPathApproximation Papers.arxiv_2206_14775.CommutingIdeals Papers.arxiv_2206_14775.EulerTotient Papers.arxiv_2206_14775.RSACryptosystem
lake exe axioms --module Papers.arxiv_2206_14775.RSACryptosystem
```
