# Formalization of *A note on the paper arXiv:2112.14547* (`arXiv:2201.01106v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Michael E. Zieve, *"A note on the paper arXiv:2112.14547"*, `arXiv:2201.01106v2` (`main.tex`).

### 1. Exponent-Offset Discrepancy in Section 3, Lines 284–287 (`arXiv:2201.01106v2`)

- **Source location**: `main.tex`, Section 3, lines 284–288 (`arXiv:2201.01106v2`), immediately following Proposition 3.1.
- **Statement in source**: In the case where $\ell$ is even and $m$ is odd, the text sets $s := m$, $t := \ell$, and
  $$r \equiv -d_3 - (Q + R)(q - 1) \pmod{q^2 - 1},$$
  and states that the polynomial $g(X) = X^r \bigl(X^{(S + T)(q - 1)} + X^{T(q - 1)} + 1\bigr)$ from Proposition 3.1 (with $S = 2^s = R$ and $T = 2^t = Q$) and the trinomial $f(X) = X^{d_1} + X^{d_2} + X^{d_3}$ from Theorem 1.1 satisfy
  $$f(X) \equiv g(X^{q^2 - 2}) \pmod{X^{q^2} - X}.$$
- **Mathematical explanation**: Substituting $X^{q^2 - 2}$ (which acts as $X \mapsto X^{-1}$ on $\mathbb{F}_{q^2}$) into $g(X) = X^{r + (Q + R)(q - 1)} + X^{r + Q(q - 1)} + X^r$ yields exponents congruent modulo $q^2 - 1$ to
  $$-r - (Q + R)(q - 1), \qquad -r - Q(q - 1), \qquad -r.$$
  Under the congruences of Theorem 1.1, one has $d_2 \equiv d_3 - (Q + R)(q - 1) \pmod{q^2 - 1}$ and $d_1 \equiv d_3 - Q(q - 1) \pmod{q^2 - 1}$. Matching the three exponents of $g(X^{q^2 - 2})$ with $d_2, d_1, d_3$ therefore requires $-r \equiv d_3 \pmod{q^2 - 1}$, i.e., $r \equiv -d_3 \pmod{q^2 - 1}$. Including the extra term $-(Q + R)(q - 1)$ in the congruence for $r$ shifts $r \bmod (q + 1)$ from $Q + R$ to $3(Q + R)$ (since $q - 1 \equiv -2 \pmod{q + 1}$) and shifts the middle exponent of $g(X^{q^2 - 2})$ away from $f(X)$.
- **Counterexample in Lean**: `Papers.arxiv_2201_01106.wydm_even_odd_source_offset_counterexample_gf16` in `Papers/arxiv_2201_01106/PreviousResults.lean` instantiates $\mathbb{F}_{16} = \mathrm{GF}(2^4)$ with $k = 2$ ($q = 4$), $\ell = 2$ (even), $m = 1$ (odd), $u = 0$, $d_1 = 2$, $d_2 = 11$, and $d_3 = 14$, verifying all hypotheses of Theorem 1.1 simultaneously and proving that every $r \in \mathbb{N}$ satisfying $r \equiv -14 - 6 \cdot 3 \equiv 13 \pmod{15}$ fails both the Proposition 3.1 hypothesis $r \equiv S + T \pmod{q + 1}$ ($13 \not\equiv 6 \pmod{5}$) and the polynomial congruence $f(X) \equiv g(X^{14}) \pmod{X^{16} - X}$.
- **Sharp amended statement in Lean**: Replacing the congruence for $r$ by
  $$r \equiv -d_3 \pmod{q^2 - 1}$$
  with $r > 0$ restores both $r \equiv R + Q = S + T \pmod{q + 1}$ and $f(X) \equiv g(X^{q^2 - 2}) \pmod{X^{q^2} - X}$, establishing the multiplicative equivalence claimed in Section 1 item (2) (line 135) and Section 3 (line 288). This repaired reduction is formalized in `Papers.arxiv_2201_01106.wydm_reduction_of_even_of_odd`, `Papers.arxiv_2201_01106.exists_wydm_reduction_of_even_of_odd`, `Papers.arxiv_2201_01106.wydm_repaired_even_odd_gf16`, and `Papers.arxiv_2201_01106.exists_wydm_isMultiplicativelyEquivalent_of_not_modEq` in `Papers/arxiv_2201_01106/PreviousResults.lean`.

## Source & Attribution

- **Title**: *A note on the paper arXiv:2112.14547*
- **Author(s)**: Michael E. Zieve
- **Copyright**: Copyright © 2022 Michael E. Zieve (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.01106 (`arXiv:2201.01106`, formalized from `arXiv:2201.01106v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory contains a Lean 4 formalization of all mathematical definitions, lemmas, propositions, theorems, and explicit reductions in Michael E. Zieve's note *"A note on the paper arXiv:2112.14547"* (`arXiv:2201.01106v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external axioms or unproven hypotheses.

All declarations live in `namespace Papers.arxiv_2201_01106` and are re-exported by `Papers/arxiv_2201_01106.lean`. Bibliographic remarks in Section 1 items (1), (4)–(7), lines 149–150, and Section 3 lines 328–329 cite external papers without reproducing their theorem statements in `main.tex` and are documented as prose remarks rather than separate formal statements. One minor exponent-offset discrepancy in the even-$\ell$, odd-$m$ reduction of Section 3 (`main.tex`, lines 284–287) is documented with a verified counterexample over $\mathbb{F}_{16}$ and a sharp amended theorem in `## Formalization Notes` and `PreviousResults.lean`.

## Mathematical Overview

Let $q = 2^k$, $Q = 2^\ell$, and $R = 2^m$ over a finite field $\mathbb{F}_{q^2}$ of cardinality $(2^k)^2$.

1. **Main permutation trinomial theorem** (Theorem 1.1): for positive integers $d_1, d_2, d_3$ satisfying
   $$d_1 \equiv Q - R + u(q + 1), \quad d_2 \equiv Q + R + (u - R)(q + 1), \quad d_3 \equiv -(Q + R) + (u + Q)(q + 1) \pmod{q^2 - 1}$$
   with $\gcd(d_1, q^2 - 1) = 1$, the trinomial $f(X) = X^{d_1} + X^{d_2} + X^{d_3}$ permutes $\mathbb{F}_{q^2}$.
2. **Conceptual derivation via projective rational conjugation** (Section 2): writing $f(X) \equiv X^{d_2} A(X^{q - 1}) \pmod{X^{q^2} - X}$ for $A(X) = X^{Q + R} + X^R + 1$, the permutation property on $\mathbb{F}_{q^2}$ reduces to $g(X) = X^{Q + R} A^{(q)}(1/X) / A(X) = (X^{Q + R} + X^Q + 1) / (X^{Q + R} + X^R + 1)$ permuting the subgroup $\mu_{q + 1} \subseteq \mathbb{F}_{q^2}^\times$ with $A$ nonvanishing on $\mu_{q + 1}$. Using an order-$3$ element $\omega \in \mathbb{F}_{q^2}^\times$ and the degree-one Möbius involution $\rho(X) = (X + \omega) / (\omega X + 1)$, one has
   $$X^{(-1)^m} \circ \frac{X^{Q + R} + X^Q + 1}{X^{Q + R} + X^R + 1} = \begin{cases} \rho \circ X^{R - Q} \circ \rho & \text{if } \ell \equiv m \pmod{2}, \\ \rho \circ X^{R + Q} \circ \rho & \text{if } \ell \not\equiv m \pmod{2}, \end{cases}$$
   reducing the bijection on $\mu_{q + 1}$ to monomial bijections on $\mu_{q + 1}$ (for even $k$) or $\mathbb{P}^1(\mathbb{F}_q)$ (for odd $k$).
3. **Multiplicative equivalence and connection to previous results** (Section 1 & Section 3): two polynomials $f, g \in \mathbb{F}_q[X]$ are *multiplicatively equivalent* if $f(X) \equiv \alpha g(\beta X^n) \pmod{X^q - X}$ for $\alpha, \beta \in \mathbb{F}_q^\times$ and $n > 0$ with $\gcd(n, q - 1) = 1$. Every Theorem 1.1 trinomial with $\ell \not\equiv m \pmod{2}$ is multiplicatively equivalent to a permutation trinomial of Wu–Yuan–Ding–Ma (Proposition 3.1), and every Theorem 1.1 trinomial (of arbitrary parity) is multiplicatively equivalent to a permutation trinomial of Li–Helleseth (Proposition 3.2).

## Module Mapping

| Source section (`main.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section 1, Definition 1.2 & Properties (1)–(3) (lines 109–123) | `Papers/arxiv_2201_01106/MultiplicativeEquivalence.lean` | `IsMultiplicativelyEquivalent`, `equivalence_isMultiplicativelyEquivalent`, `multiplicativeEquivalenceSetoid`, `IsMultiplicativelyEquivalent.isPermutation_iff`, `IsMultiplicativelyEquivalent.card_support_le_of_degree_lt` |
| Section 2, Lemmas 2.1, 2.2, 2.3, & Conjugation (lines 157–190) | `Papers/arxiv_2201_01106/RationalProjective.lean` | `unitCircleSet`, `unitCircleP1`, `sublineP1`, `coeffPowPoly`, `evalRatFuncP1`, `ratFuncComp`, `evalRatFuncP1_ratFuncComp`, `isPermutation_X_pow_mul_comp_X_pow_sub_one_iff`, `bijOn_associatedMuRatFunc_iff`, `rhoRatFunc`, `bijOn_rhoRatFunc_unitCircleP1_of_even`, `bijOn_rhoRatFunc_interchange_of_odd`, `bijOn_rho_conj_unitCircleP1_iff_of_even`, `bijOn_rho_conj_unitCircleP1_iff_of_odd` |
| Section 1, Theorem 1.1 & Remark; Section 2, Lemma 2.4 & Proof of Theorem 1.1 (lines 94–107, 191–263) | `Papers/arxiv_2201_01106/MainTheorem.lean` | `trinomialLowDegRatFunc`, `ratFuncComp_X_zpow_trinomialLowDegRatFunc`, `bijOn_trinomialLowDegRatFunc_of_modEq`, `bijOn_trinomialLowDegRatFunc_of_not_modEq`, `isPermutation_trinomial_of_congr`, `isPermutation_trinomial_galoisField`, `isPermutation_trinomial_oppositeParity_gf16`, `isPermutation_trinomial_sameParity_gf256`, `not_isPermutation_trinomial_zero_exp_gf4` |
| Section 1, Claims (2)–(3); Section 3, Propositions 3.1 & 3.2 & reductions (lines 135, 137, 271–327) | `Papers/arxiv_2201_01106/PreviousResults.lean` | `isPermutation_wydm_iff`, `wydm_reduction_of_odd_of_even`, `wydm_even_odd_source_offset_counterexample_gf16`, `wydm_reduction_of_even_of_odd`, `exists_wydm_reduction_of_even_of_odd`, `exists_wydm_isMultiplicativelyEquivalent_of_not_modEq`, `isPermutation_li_helleseth`, `exists_li_helleseth_isMultiplicativelyEquivalent` |
| Paper umbrella | `Papers/arxiv_2201_01106.lean` | Re-exports all four modules above |
