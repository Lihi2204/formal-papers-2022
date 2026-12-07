# Formalization of `arXiv:2206.14027v6`

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Title**: *Remarks on Catalan's equation over function fields*
* **Author**: Anwesh Ray
* **Publication**: *Finite Fields and Their Applications*, Vol. 91 (2023), 102271
* **Source**: `arXiv:2206.14027v6` (`main.tex`)

## Source & Attribution

- **Title**: *Remarks on Catalan's equation over function fields*
- **Author(s)**: Anwesh Ray
- **Copyright**: Copyright © 2022 Anwesh Ray (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.14027 (`arXiv:2206.14027v6`); DOI: https://doi.org/10.1016/j.ffa.2023.102271; Finite Fields & their Applications (2023), Vol. 91, no. 102271
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Overview

This formalization covers all definitions, lemmas, the main theorem, the characteristic-`ℓ`
necessity construction in the final remark, and the rational-function-field specialization in
Sections 1–2 of `arXiv:2206.14027v6`. Section 1 historical background references (Mihăilescu,
Silverman, Koymans) and the open-ended heuristic second bullet of Remark 1 concerning general
equations `X^m = f(Y)` are background commentary rather than formal results in the source text.

The proof models global function fields `F / \kappa`, places `Place \kappa F`, the ring of
integers `\mathcal{O}_F = holomorphyRing ({P_\infty}ᶜ)`, the compositum `F' = F \cdot \bar{\kappa}`,
the compositum ring `A = \mathcal{O}_F \cdot \bar{\kappa}`, cyclotomic constant extensions
`F(\mu_m)`, and degree-zero divisor class numbers `h_{F(\mu_m)} = \#\mathrm{Cl}^0(F(\mu_m))`.
Two factual discrepancies in the compiled source text—the valuation argument at `P_\infty` during
divisor descent and the class number of a rational function field (`1` rather than `0`)—are
documented with compiling counterexamples and repaired statements in
[Formalization Notes](#formalization-notes).

## Source-to-Module Mapping

| Source section / result (`main.tex`) | Module | Principal declarations |
| :--- | :--- | :--- |
| Section 1 (`\mathcal{O}_F`, line 215) | [`ConstantExtensionSetup.lean`](Papers/arxiv_2206_14027/ConstantExtensionSetup.lean) | `Papers.arxiv_2206_14027.ringOfIntegers` |
| Section 2 (`F'`, `A`, `P'_\infty`, lines 233–234) | [`ConstantExtensionSetup.lean`](Papers/arxiv_2206_14027/ConstantExtensionSetup.lean) | `Papers.arxiv_2206_14027.constClosure`, `Papers.arxiv_2206_14027.constExtField`, `Papers.arxiv_2206_14027.infPlaceExt`, `Papers.arxiv_2206_14027.extRingOfIntegers`, `Papers.arxiv_2206_14027.extRingOfIntegers_eq_holomorphyRing` |
| Section 2, Lemma 1 (`\label{lemma 1}`, lines 234–248) | [`ConstantExtensionSetup.lean`](Papers/arxiv_2206_14027/ConstantExtensionSetup.lean) | `Papers.arxiv_2206_14027.infPoleOrder`, `Papers.arxiv_2206_14027.infPoleOrder_eq_zero_iff_mem_range_algebraMap`, `Papers.arxiv_2206_14027.infPoleOrder_mul`, `Papers.arxiv_2206_14027.infPoleOrder_add_eq_left_of_lt`, `Papers.arxiv_2206_14027.infPoleOrder_nonneg_and_pos_iff` |
| Section 2, Lemma 2 (`\label{lemma 2}`, lines 249–256) | [`ConstantExtensionSetup.lean`](Papers/arxiv_2206_14027/ConstantExtensionSetup.lean) | `Papers.arxiv_2206_14027.mem_range_algebraMap_of_add_pow_sub_pow_eq` |
| Section 1 & 2 (`F(\mu_m)`, `h_{F(\mu_m)}`, lines 216, 266–285) | [`DivisorDescent.lean`](Papers/arxiv_2206_14027/DivisorDescent.lean) | `Papers.arxiv_2206_14027.kappaCyclotomic`, `Papers.arxiv_2206_14027.cycExtField`, `Papers.arxiv_2206_14027.cyclotomicClassNumber`, `Papers.arxiv_2206_14027.cyclotomicClassNumber_eq_of_isSplittingField`, `Papers.arxiv_2206_14027.exists_isPrimitiveRoot_kappaCyclotomic`, `Papers.arxiv_2206_14027.X_pow_sub_one_eq_fin_prod`, `Papers.arxiv_2206_14027.exists_mem_extRingOfIntegers_pow_eq_of_prod_eq_pow` |
| Section 1, Theorem (`\label{main}`, lines 217–224) | [`CatalanTheorem.lean`](Papers/arxiv_2206_14027/CatalanTheorem.lean) | `Papers.arxiv_2206_14027.catalan_no_nonconstant_solution_prime`, `Papers.arxiv_2206_14027.catalan_no_nonconstant_solution` |
| Section 1, rational specialization (line 227) | [`CatalanTheorem.lean`](Papers/arxiv_2206_14027/CatalanTheorem.lean) | `Papers.arxiv_2206_14027.cyclotomicClassNumber_ratFunc`, `Papers.arxiv_2206_14027.ratFunc_catalan_no_nonconstant_solution` |
| Section 2, Remark (`\label{remark}`, line 292) | [`CatalanTheorem.lean`](Papers/arxiv_2206_14027/CatalanTheorem.lean) | `Papers.arxiv_2206_14027.exists_nonconstant_ringOfIntegers`, `Papers.arxiv_2206_14027.catalan_characteristic_prime_nonconstant_solutions_left`, `Papers.arxiv_2206_14027.catalan_characteristic_prime_nonconstant_solutions_right` |
| Errata counterexamples, repairs & witnesses | [`ErrataAndWitnesses.lean`](Papers/arxiv_2206_14027/ErrataAndWitnesses.lean) | `Papers.arxiv_2206_14027.exists_mem_support_principal_inter_of_notMem_range`, `Papers.arxiv_2206_14027.ratFunc_zmod_three_shared_infty_support`, `Papers.arxiv_2206_14027.disjoint_finite_support_principal_sub_const`, `Papers.arxiv_2206_14027.classNumber_ratFunc_zmod_two_ne_zero`, `Papers.arxiv_2206_14027.ratFunc_zmod_two_joint_witness` |
| Umbrella module | [`../arxiv-2206.14027.lean`](Papers/arxiv_2206_14027/) | Re-exports all four submodules |

## Formalization Notes

All line numbers and labels refer to the compiled LaTeX source
`main.tex` of Anwesh Ray, *Remarks on Catalan's equation over
function fields* (`arXiv:2206.14027v6`).

### 1. Shared Support at the Infinite Place in Divisor Factorization (`Section 2`, lines 270–271 and 277–278)

* **Source claim (`arXiv:2206.14027v6`, `main.tex`, lines 270–271 and 277–278)**:
  During the proof of Theorem `\ref{main}`, the paper defines the support of a divisor
  $D = \sum_v n_v v$ on $F(\mu_p)$ to be the set of primes $v$ with $n_v \neq 0$ (line 266),
  and asserts that because $(X - \zeta^i) - (X - \zeta^j) = \zeta^j - \zeta^i$ is a nonzero
  constant for $i \neq j$, the principal divisors $\mathrm{div}(X - \zeta^i)$ and
  $\mathrm{div}(X - \zeta^j)$ have disjoint supports (and likewise $\mathrm{div}(Y + \zeta^i)$
  and $\mathrm{div}(Y + \zeta^j)$ on lines 277–278). It then deduces $\mathrm{div}(X - \zeta^i) = q D_i$
  from $\sum_{j=0}^{p-1} \mathrm{div}(X - \zeta^j) = q\,\mathrm{div}(Y)$.
* **Statement discrepancy**:
  Whenever $X \in \mathcal{O}_F \setminus \kappa$ is non-constant, every factor $X - \zeta^j$
  has a pole of strictly negative valuation at the unique prime $P_\infty$ of $F(\mu_p)$ lying
  above the infinite place of $F$. Consequently $P_\infty$ belongs to the support of
  $\mathrm{div}(X - \zeta^j)$ for every $j$, so the principal divisors $\mathrm{div}(X - \zeta^i)$
  and $\mathrm{div}(X - \zeta^j)$ never have disjoint supports for $i \neq j$. (The same applies
  to $Y + \zeta^j$ when $Y$ is non-constant.)
* **Compiling counterexample ([`ErrataAndWitnesses.lean`](Papers/arxiv_2206_14027/ErrataAndWitnesses.lean))**:
  * `Papers.arxiv_2206_14027.exists_mem_support_principal_inter_of_notMem_range` proves that for
    any global function field $F / \kappa$, degree-one place $P_\infty$, $p \in \mathbb{N}$,
    $\zeta \in \kappa(\mu_p)$, non-constant $X \in \mathcal{O}_F \setminus \kappa$, and indices
    $i, j \in \mathrm{Fin}\,p$ (in particular for $p \ge 2$, $i \neq j$, and primitive roots
    $\zeta$), the infinite place of $F(\mu_p)$ lies in the intersection of the supports of
    $\mathrm{div}(X - \zeta^i)$ and $\mathrm{div}(X - \zeta^j)$.
  * `Papers.arxiv_2206_14027.ratFunc_zmod_three_shared_infty_support` exhibits an explicit instance
    on $F = \mathbb{F}_3(T)$ with $p = 2$, $\zeta = -1$, and $X = T$, where $P_\infty$ lies in
    the support of both $\mathrm{div}(T - 1)$ and $\mathrm{div}(T + 1)$.
* **Sharp repair**:
  At all finite places $Q \neq P_\infty$, each factor $X - \zeta^j$ is regular
  ($\mathrm{ord}_Q(X - \zeta^j) \ge 0$), and pairwise differences are nonzero constants, so
  the finite parts of the supports are disjoint
  (`Papers.arxiv_2206_14027.disjoint_finite_support_principal_sub_const`)
  and hence $q \mid \mathrm{ord}_Q(X - \zeta^j)$. At the infinite place $P_\infty$, all $p$
  factors share the valuation $\mathrm{ord}_{P_\infty}(X)$, giving
  $p \cdot \mathrm{ord}_{P_\infty}(X) = q \cdot \mathrm{ord}_{P_\infty}(Y)$; since $p \neq q$
  are distinct primes, $\gcd(p, q) = 1$ forces $q \mid \mathrm{ord}_{P_\infty}(X - \zeta^j)$. This
  unified argument (covering also the $p = 2$ and $q = 2$ cases with factor counts $q$ and $2$) is
  proved in `Papers.arxiv_2206_14027.exists_mem_extRingOfIntegers_pow_eq_of_prod_eq_pow` in
  [`DivisorDescent.lean`](Papers/arxiv_2206_14027/DivisorDescent.lean).

### 2. Class Number of Rational Function Fields (`Section 1`, line 227)

* **Source claim (`arXiv:2206.14027v6`, `main.tex`, line 227)**:
  When explaining why Theorem `\ref{main}` specializes to Nathanson's theorem for $\mathbb{F}(T)$
  over a finite field $\mathbb{F}$, the text states: *"This is because the class number of any
  rational function field is equal to $0$."*
* **Statement discrepancy**:
  In Section 1 (line 216), the paper defines the class number $h_F$ as the **cardinality** of the
  finite group $\mathrm{Cl}^0(F)$ of degree-zero divisor classes. Because $\mathrm{Cl}^0(\mathbb{F}(T))$
  is the trivial one-element group, its cardinality is $1$, not $0$. Moreover, Conditions (2) and
  (3) of Theorem `\ref{main}` test non-divisibility $q \nmid h_{F(\mu_p)}$ and
  $p \nmid h_{F(\mu_q)}$; since every prime divides $0$, literal equality $h = 0$ would make those
  hypotheses fail for $F = \mathbb{F}(T)$ whenever $p \neq q$, whereas $h_{\mathbb{F}(\mu_m)(T)} = 1$
  is divisible by no prime.
* **Compiling counterexample ([`ErrataAndWitnesses.lean`](Papers/arxiv_2206_14027/ErrataAndWitnesses.lean))**:
  `Papers.arxiv_2206_14027.classNumber_ratFunc_zmod_two_ne_zero` proves
  $h_{\mathbb{F}_2(T)} \neq 0$ (as $h_{\mathbb{F}_2(T)} = 1$).
* **Sharp repair**:
  `Papers.arxiv_2206_14027.cyclotomicClassNumber_ratFunc` proves
  $h_{k(T)(\mu_m)} = 1$ for every field $k$ and every $m : \mathbb{N}$, from which
  `Papers.arxiv_2206_14027.ratFunc_catalan_no_nonconstant_solution` derives the rational-function-field
  specialization of Theorem `\ref{main}` directly.
