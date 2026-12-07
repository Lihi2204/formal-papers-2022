# On a Conjecture of R. M. Murty and V. K. Murty (`arXiv:2208.06704v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains an unconditional, `sorry`-free Lean 4 formalization of Yuchen Ding's paper
*On a conjecture of R. M. Murty and V. K. Murty* (`arXiv:2208.06704v1`), verified in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero custom axioms.

## Formalization Notes

The notes below record a statement discrepancy in an auxiliary identity quoted in Yuchen Ding,
*On a conjecture of R. M. Murty and V. K. Murty* (`arXiv:2208.06704v1`,
`main.tex`). Both main results of the paper — Theorem 1
(line 112) and the Corollary on line 154 — are mathematically true as stated and
are proved unconditionally in `Papers/arxiv_2208_06704/MainTheorem.lean`.

---

### 1. Omitted $\mathrm{lcm}(p - 1, q - 1) \le x$ Restriction in Equation (1) and Line 156

- **Compiled source location (`arXiv:2208.06704v1`)**:
  - `main.tex`, lines 117–120, Equation (1), citing
    R. M. Murty and V. K. Murty, *A variant of the Hardy–Ramanujan theorem*, Hardy–Ramanujan J.
    **44** (2021), 32–40, equation (4.10):
    \[
      \sum_{n \le x} \omega^*(n)^2
      = x \sum_{d \le x} \varphi(d)
          \left(\sum_{\substack{p \le x \\ p \equiv 1 \pmod d}} \frac{1}{p - 1}\right)^2 + O(x).
    \]
  - `main.tex`, line 156, citing Murty and Murty (2021), page 6,
    last line:
    \[
      \sum_{n \le x} \omega^*(n)^2 = \sum_{p, q \le x} \frac{x}{[p - 1, q - 1]} + O(x).
    \]
  - Downstream step in Equation (3) (line 128), which substitutes Equation (2) into
    Equation (1) on $p \in [x^{3/4}, x]$ and $d \le x^{1/3}$.

- **Mathematical explanation**:
  Expanding $\omega^*(n)^2$ over $1 \le n \le \lfloor x \rfloor_+$ and interchanging summation
  gives, up to the $O(\sqrt{x})$ boundary contribution from a possible prime $p = \lfloor x \rfloor_+ + 1$,
  \[
    \sum_{1 \le n \le x} \omega^*(n)^2
    = \sum_{p, q \le x} \left\lfloor \frac{x}{\mathrm{lcm}(p - 1, q - 1)} \right\rfloor + O(\sqrt{x}).
  \]
  Whenever $\mathrm{lcm}(p - 1, q - 1) > x$, the floor $\lfloor x / \mathrm{lcm}(p - 1, q - 1) \rfloor$
  vanishes identically. Using Murty and Murty's linear pair bound
  $\#\{(p, q) : \mathrm{lcm}(p - 1, q - 1) \le x\} = O(x)$, replacing
  $\lfloor x / \mathrm{lcm}(p - 1, q - 1) \rfloor$ by $x / \mathrm{lcm}(p - 1, q - 1)$ incurs an
  error of $O(x)$ on the **restricted** range $\mathrm{lcm}(p - 1, q - 1) \le x$.

  However, in the unrestricted sum $\sum_{p, q \le x} x / \mathrm{lcm}(p - 1, q - 1)$ (which equals
  $x \sum_{d \le x} \varphi(d) \bigl(\sum_{p \le x,\, p \equiv 1 \pmod d} (p - 1)^{-1}\bigr)^2$
  identically via $\gcd(a, b) = \sum_{d \mid \gcd(a, b)} \varphi(d)$), the tail over prime pairs
  $p, q \le x$ with $\mathrm{lcm}(p - 1, q - 1) > x$ is of order $x \log x$, rather than $O(x)$.
  In particular, for primes $p, q \in (x^{3/4} + 1, x]$ with $\gcd(p - 1, q - 1) \le x^{1/3}$, one
  has $\mathrm{lcm}(p - 1, q - 1) = (p - 1)(q - 1)/\gcd(p - 1, q - 1) > x^{7/6} > x$, and the
  Bombieri–Vinogradov theorem shows that these tail pairs alone contribute at least $c x \log x$
  for an absolute constant $c > 0$ and all sufficiently large $x$.

- **Machine-checked disproof (`Papers/arxiv_2208_06704/ErrataDisproof.lean`)**:
  - `Papers.arxiv_2208_06704.exists_le_unrestricted_lcm_sub_sum_omegaStar_sq` and
    `Papers.arxiv_2208_06704.exists_le_totient_primesCongrOne_sq_sub_sum_omegaStar_sq` prove that
    there exist $c > 0$ and $X_0 \ge 2$ such that for all $x \ge X_0$, both
    $\sum_{p, q \le x} x / \mathrm{lcm}(p - 1, q - 1) - \sum_{1 \le n \le x} \omega^*(n)^2$ and
    $x \sum_{d \le x} \varphi(d) \bigl(\sum_{p \le x,\, p \equiv 1 \pmod d} (p - 1)^{-1}\bigr)^2 - \sum_{1 \le n \le x} \omega^*(n)^2$
    are at least $c x \log x$.
  - `Papers.arxiv_2208_06704.not_isBigO_sum_omegaStar_sq_sub_unrestricted_lcm`,
    `Papers.arxiv_2208_06704.not_exists_abs_sum_omegaStar_sq_sub_unrestricted_lcm_le`,
    `Papers.arxiv_2208_06704.not_isBigO_sum_omegaStar_sq_sub_totient_primesCongrOne_sq`, and
    `Papers.arxiv_2208_06704.not_exists_abs_sum_omegaStar_sq_sub_totient_primesCongrOne_sq_le`
    refute the $O(x)$ remainder claims in Equation (1) and line 156 as $x \to \infty$.

- **Sharp amended statements and proof of Theorem 1 & Corollary**:
  - **Amended restricted-LCM asymptotic (`ErrataDisproof.lean`)**:
    `Papers.arxiv_2208_06704.exists_abs_sum_omegaStar_sq_sub_restricted_lcm_le` and
    `Papers.arxiv_2208_06704.isBigO_sum_omegaStar_sq_sub_restricted_lcm` prove that retaining the
    truncation $\mathrm{lcm}(p - 1, q - 1) \le \lfloor x \rfloor_+$ gives an exact $O(x)$ remainder
    for all $x \ge 1$.
  - **Truncated lower inequality and unconditional proof of Theorem 1 (`ShiftedPrimeOmega.lean`, `MainTheorem.lean`)**:
    Truncating $\omega^*(n)$ to primes $p \le \sqrt{x}$ guarantees
    $\mathrm{lcm}(p - 1, q - 1) \le (p - 1)(q - 1) < x$ for every pair $p, q \le \sqrt{x}$, giving
    the unconditional lower bound (`Nat.mul_sum_totient_primesCongrOne_sqrt_sub_le_sum_Icc_omegaStar_sq`)
    \[
      \sum_{1 \le n \le \lfloor x \rfloor_+} \omega^*(n)^2
      \ge x \sum_{1 \le d \le \lfloor \sqrt{x} \rfloor_+} \varphi(d)
            \left(\sum_{\substack{p \le \sqrt{x} \\ p \equiv 1 \pmod d}} \frac{1}{p - 1}\right)^2 - x.
    \]
    Applying Ding's Bombieri–Vinogradov dyadic-shell lower bound
    (`Papers.arxiv_2208_06704.exists_le_sum_totient_primesCongrOne_sq`) at scale $\sqrt{x}$ yields
    $\sum_{1 \le n \le \lfloor x \rfloor_+} \omega^*(n)^2 \ge a_1 x \log x$, and the upper
    inequality $\lfloor x / L \rfloor \le x / L$ (`Nat.sum_Icc_omegaStar_sq_le_mul_sum_inv_lcm_add`)
    combined with `Papers.arxiv_2208_06704.exists_sum_primesLE_inv_lcm_sub_one_le` establishes
    both Theorem 1 (`Papers.arxiv_2208_06704.exists_omegaStar_sq_sum_bounds`,
    `Papers.arxiv_2208_06704.isTheta_sum_omegaStar_sq`) and the Corollary
    (`Papers.arxiv_2208_06704.exists_sum_primesLE_inv_lcm_sub_one_bounds`,
    `Papers.arxiv_2208_06704.isTheta_sum_primesLE_inv_lcm_sub_one`).

## Source & Attribution

- **Title**: *On a conjecture of R. M. Murty and V. K. Murty*
- **Author**: Yuchen Ding (School of Mathematical Science, Yangzhou University)
- **Copyright**: Copyright © 2022 Yuchen Ding, retained under the license below.
- **Source**: https://arxiv.org/abs/2208.06704 (`arXiv:2208.06704v1`, submitted 2022-08-13)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as
  set forth in Section 5 of the CC BY 4.0 license
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2208_06704.lean` and
  `Papers/arxiv_2208_06704/*.lean`) and companion documentation (`README.md`) are
  an AI-generated formalization adapted from the source preprint by translating and formalizing its
  mathematical definitions, theorem statements, and proofs in Lean 4 (with a repaired truncation on
  the quoted auxiliary identity in Equation (1) and line 156 documented in `## Formalization Notes`). No
  endorsement by or affiliation with the original author is implied.

## Mathematical Scope

For a positive integer $n$, let $\omega^*(n)$ (`Nat.omegaStar n`) be the number of primes $p$ such
that $p - 1$ divides $n$, introduced by Prachar (1955). R. M. Murty and V. K. Murty (2021) proved
$x (\log \log x)^3 \ll \sum_{n \le x} \omega^*(n)^2 \ll x \log x$ and conjectured that
$\sum_{n \le x} \omega^*(n)^2 \sim C x \log x$ as $x \to \infty$ for some constant $C > 0$
(`Nat.MurtyOmegaStarConjecture`).

Ding establishes the exact order of magnitude of the second moment of $\omega^*$:

1. **Theorem 1 (`Papers.arxiv_2208_06704.exists_omegaStar_sq_sum_bounds`,
   `Papers.arxiv_2208_06704.isTheta_sum_omegaStar_sq`)**: There exist positive absolute constants
   $a_1, a_2 > 0$ such that for every real $x \ge 2$,
   \[
     a_1 x \log x \le \sum_{1 \le n \le \lfloor x \rfloor_+} \omega^*(n)^2 \le a_2 x \log x,
   \]
   and equivalently $\sum_{1 \le n \le \lfloor x \rfloor_+} \omega^*(n)^2 \asymp x \log x$ as
   $x \to \infty$.
2. **Reciprocal Prime-Pair LCM Corollary
   (`Papers.arxiv_2208_06704.exists_sum_primesLE_inv_lcm_sub_one_bounds`,
   `Papers.arxiv_2208_06704.isTheta_sum_primesLE_inv_lcm_sub_one`)**: There exist positive
   absolute constants $c_1, c_2 > 0$ such that for every real $x \ge 2$,
   \[
     c_1 \log x \le \sum_{p, q \le x} \frac{1}{\mathrm{lcm}(p - 1, q - 1)} \le c_2 \log x,
   \]
   and equivalently $\sum_{p, q \le x} \mathrm{lcm}(p - 1, q - 1)^{-1} \asymp \log x$ as
   $x \to \infty$.

All analytic prerequisites invoked in the paper — including the composite-modulus
Bombieri–Vinogradov theorem in supremum logarithmic-integral form
(`Nat.exists_sum_Icc_maxPrimeCountingLiModError_le` in
`PaperLib.NumberTheory.Sieve.BombieriVinogradovLi`) and Murty and Murty's $O(y)$ bound on prime
pairs with $\mathrm{lcm}(p - 1, q - 1) \le y$
(`Papers.arxiv_2208_06704.exists_card_prime_pairs_lcm_sub_one_le` in
`Papers.arxiv_2208_06704.UpperBound`) — are proved unconditionally under standard Lean axioms.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `PaperLib/NumberTheory/ArithmeticFunction/ShiftedPrimeOmega.lean` | Reusable definition of $\omega^*(n)$ (`Nat.omegaStar`) and truncated $\omega^*_{\le y}(n)$ (`Nat.omegaStarLE`), exact floor-LCM and Euler-totient GCD identities, $\sqrt{x}$-truncated lower-bound inequality, integration by parts for $\sum_{p \le x,\, p \equiv 1 \pmod d} 1/p$ (Equation (2)), and `Nat.MurtyOmegaStarConjecture`. |
| `PaperLib/NumberTheory/Sieve/CompositeConductorBV.lean` | Unconditional composite-modulus Bombieri–Vinogradov theorems for $\psi(x; q, a)$ and $\vartheta(x; q, a)$ up to $Q \le \sqrt{x} / (\log x)^B$. |
| `PaperLib/NumberTheory/Sieve/BombieriVinogradovLi.lean` | Gallagher one-step Riesz de-smoothing and continuous Abel summation establishing the supremum composite-modulus Bombieri–Vinogradov theorem for $\max_{\gcd(a,q)=1} \sup_{2 \le y \le z} \lvert\pi(y; q, a) - \mathrm{Li}(y)/\varphi(q)\rvert$. |
| `Papers/arxiv_2208_06704/UpperBound.lean` | Simultaneous two-linear-form Selberg upper bound for $a d + 1, b d + 1$, totient-ratio moments, Murty–Murty's $O(y)$ bound on prime pairs with $\mathrm{lcm}(p - 1, q - 1) \le y$, and the $O(\log x)$ upper bound on $\sum_{p, q \le x} \mathrm{lcm}(p - 1, q - 1)^{-1}$. |
| `Papers/arxiv_2208_06704/MainTheorem.lean` | Dyadic scale $Q_j = 2^j x^{1/4}$, weak Bombieri–Vinogradov exception bounds (Equations (4)–(5)), progression-square lower bound, Theorem 1, and the Corollary (line 154). |
| `Papers/arxiv_2208_06704/ErrataDisproof.lean` | Sharp restricted-LCM $O(x)$ asymptotic and $\Omega(x \log x)$ tail lower bound refuting the un-truncated $O(x)$ remainder in Equation (1) and line 156 (see `## Formalization Notes`). |
| `Papers/arxiv_2208_06704.lean` | Top-level paper umbrella re-exporting `UpperBound`, `MainTheorem`, and `ErrataDisproof`. |
