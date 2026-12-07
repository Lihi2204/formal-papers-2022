# Euclidean Rings of $S$-Integers in Complex Quadratic Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kyle Hammer, Kevin McGown, and Skip Moses, *Euclidean rings of $S$-integers in complex quadratic fields* (`arXiv:2203.15223v1`).

## Formalization Notes

All references below are to the compiled LaTeX source `S_Euclidean_paper_arxiv.tex` of Kyle Hammer, Kevin McGown, and Skip Moses, *Euclidean rings of $S$-integers in complex quadratic fields* (`arXiv:2203.15223v1`).

### 1. Displayed Generator Denominator for $K = \mathbb{Q}(\sqrt{-163})$ and $S = \{2, 3, 5, 7\}$

- **Source location**: Section 1, displayed equation (lines 198–205 of `S_Euclidean_paper_arxiv.tex`).
- **Note**: For $K = \mathbb{Q}(\sqrt{-163})$ and $S = \{2, 3, 5, 7\}$, the paper displays
  $$\mathcal{O}_S = \mathbb{Z}\left[\frac{1 + \sqrt{-163}}{2}, \frac{1}{120}\right] = \mathbb{Z}\left[\sqrt{-163}, \frac{1}{120}\right].$$
  Because $120 = 2^3 \cdot 3 \cdot 5$ omits the prime $7 \in S$, the element $1 / 7 \in \mathcal{O}_S$ does not belong to $\mathbb{Z}[w, 1 / 120]$. Replacing $1 / 120$ by $1 / 210$, where $210 = 2 \cdot 3 \cdot 5 \cdot 7$, yields exact equality:
  $$\mathcal{O}_S = \mathbb{Z}\left[\frac{1 + \sqrt{-163}}{2}, \frac{1}{210}\right] = \mathbb{Z}\left[\sqrt{-163}, \frac{1}{210}\right].$$
- **Lean counterexample & repairs (`Papers/arxiv_2203_15223/IntervalCover.lean`)**:
  - Counterexample: `Papers.arxiv_2203_15223.one_seventh_mem_sIntSubring_163_and_notMem_closure_120` proves that $(1 / 7 : \mathbb{Q}(\sqrt{-163}))$ belongs to `sIntSubring 163 {2, 3, 5, 7}` but not to `Subring.closure {intGen 163, 1 / 120}`.
  - Amended identities: `Papers.arxiv_2203_15223.sIntSubring_163_eq_closure_210` and `Papers.arxiv_2203_15223.sIntSubring_163_eq_closure_omega_210` establish equality with `Subring.closure {intGen 163, 1 / 210}` and `Subring.closure {ω, 1 / 210}`.

### 2. Non-Statement-Affecting Proof and Notation Notes

The following minor typographical slips appear inside prose definitions or intermediate proof steps of `arXiv:2203.15223v1`; none affects the truth of any theorem, proposition, lemma, or corollary in the paper:

1. **Ceiling prose wording (, line 180)**: The text describes $\lceil x \rceil$ in words as "the smallest integer greater than $x$", whereas standard notation and the proof of Theorem 2 use the least integer $\ge x$. Both the `Int.ceil` version (`isSNormEuclidean_of_primes_lt_ceil_sqrt_absDiscr_div_three`) and the `Nat.ceil` version (`isSNormEuclidean_of_primes_lt_natCeil_sqrt_absDiscr_div_three`) hold as stated in `Papers/arxiv_2203_15223/IntervalCover.lean`.
2. **Intermediate norm exponents in Theorem 3, $p = 2, d = 13$ (Section 4, lines 830–838)**: For $\xi_0 = w / 3$ and $\alpha = (a + b w) / 2^n$, the display writes $6^2$ in the denominator of $N(\alpha - \xi_0)$ (whereas the next line uses $3^2 = 9$ to obtain $13 / 9 \ge 1$), and two lines later writes $(3^3 + 13) / 18 \ge 1$ for the ramified bound when $3 \mid A$ and $A \neq 0$, where the exact square bound is $(3^2 + 13) / 18 = 22 / 18 \ge 1$. The conclusion `not_isSNormEuclidean_thirteen_two` holds as stated in `Papers/arxiv_2203_15223/SinglePrimeObstruction.lean`.
3. **Sign in $\alpha - \xi_0$ in Proposition 1 (, Section 5, line 1005)**: For $\xi_0 = r / s + w / 3$ and $\alpha = w / 2$, the displayed numerator of $\alpha - \xi_0$ writes $+6r$ instead of $-6r$; the norm $N(\alpha - \xi_0) = (18 r^2 + 5 s^2) / (2 \cdot 3^2 s^2)$ and Proposition 1 (`isSNormEuclidean_ten_two` in `Papers/arxiv_2203_15223/ExceptionalCases.lean`) hold as stated.
4. **Norm at $\xi = w / 2$ in Proposition 2 (Section 5, line 1050)**: For $K = \mathbb{Q}(\sqrt{-15})$ ($w = (1 + \sqrt{-15}) / 2$) and $S \in \{\{3\}, \{5\}\}$, the proof states at $\xi = w / 2$ that $N(\xi) = 15 / 16 < 1$; in fact $w / 2 = (1 + \sqrt{-15}) / 4$ has norm $N(w / 2) = 1 / 16 + 15 / 16 = 1$. The proposition (`isSNormEuclidean_fifteen_three_and_five` in `Papers/arxiv_2203_15223/ExceptionalCases.lean`) holds as stated because $\alpha = -1 + w \in \mathcal{O}_{\{3\}}$ yields $N_{\{3\}}(w / 2 - \alpha) = 1 / 2 < 1$ and $\alpha = 1 + w \in \mathcal{O}_{\{5\}}$ yields $N_{\{5\}}(w / 2 - \alpha) = 1 / 2 < 1$.

## Source & Attribution

- **Title**: *Euclidean rings of $S$-integers in complex quadratic fields*
- **Author(s)**: Kyle Hammer, Kevin McGown, Skip Moses
- **Copyright**: Copyright © 2022 Kyle Hammer, Kevin McGown, Skip Moses (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.15223 (`arXiv:2203.15223v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, propositions, theorems, worked numerical examples, and algebraic number theory comparisons in `S_Euclidean_paper_arxiv.tex` (`arXiv:2203.15223v1`, Sections 1–6), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms:

- **Elementary $S$-integers & $S$-norm**: Defines prime-stripping on $\mathbb{N}$ and $\mathbb{Q}$, the multiplicative submonoid $T(S) \subseteq \mathbb{N}$ generated by primes in $S$, the integral basis generator $w$ and discriminant magnitude $D$ of $K = \mathbb{Q}(\sqrt{-d})$ ($d > 0$ squarefree), the ring of $S$-integers $\mathcal{O}_S = \{(a + b w) / c : a, b \in \mathbb{Z}, c \in T(S)\}$, the $S$-norm $N_S$, and the equivalence between $S$-norm-Euclideanity and $\mathcal{O}_S$ being a Euclidean domain with respect to $N_S$.
- **Fundamental-domain & interval-covering criteria (Theorems 1 & 2)**: Proves the upper bound $N_S(\xi - \alpha) \le c^2 N(\xi - \alpha)$ (Lemma 1), the minimal $S$-denominator covering criterion on the fundamental domain $\mathcal{F} = \{x + y w : 0 \le x, y \le 1\} \subseteq \mathbb{C}$ (Lemma 2), the projected-interval covering criterion $I_j^k = ((j - \sqrt{3 / D}) / k, (j + \sqrt{3 / D}) / k)$ (Lemma 3), the fractional-part criterion (Corollary 1) and its $D \le 3 q^2$ obstruction for omitted primes $q \notin S$, the quantitative prime bound $\lceil \sqrt{D} / \sqrt{3} \rceil$ via pigeonhole on fractional parts (Theorem 2), and the explicit tables of $S$-norm-Euclidean fields for $S \in \{\emptyset, \{2\}, \{2, 3\}, \{2, 3, 5\}\}$ (Theorem 1).
- **Single-prime classification (Theorem 3 & Propositions 1–3)**: Proves the obstruction bounds for $S = \{p\}$ when $p$ is odd with $(-d / p) \neq 1$ and when $p = 2$ with $-d \not\equiv 1 \pmod{8}$, the exceptional cases $(10, 2)$ (Proposition 1) and $(15, 3), (15, 5)$ (Proposition 2) via iterated fractional-part interval shrinking and explicit pointwise approximations, the boosted-radius bound $N_S(\xi - \alpha) \le (c^2 / p) N(\xi - \alpha)$ when $-d \equiv 1 \pmod{4}$ and $p \mid d$ (Lemma 4) together with the 14-circle and 20-circle coverings for $(35, 5)$ and $(35, 7)$ (Proposition 3), and the complete bidirectional classification for $S = \{p\}$ (Theorem 3).
- **Algebraic number theory comparisons (Appendix)**: Identifies $\mathcal{O}_S$ and $N_S$ with the Dedekind ring of $S$-integers and the place-product $S$-norm $\prod_{v \in S_K} |\xi|_v$, proves Dirichlet's $S$-unit rank formula $\mathrm{rank}(\mathcal{O}_S^\times) = \#S_K - 1$ and characterizes $\mathrm{rank}(\mathcal{O}_{\{p\}}^\times) = 1$, proves triviality of the $S$-class group $\mathrm{Cl}_S(K)$ and prime generation of $\mathrm{Cl}(K)$ whenever $K$ is $S$-norm-Euclidean, verifies $1 / \sqrt{3} < 2 / \pi$, and deduces class number $1$ (when $p$ is inert), class number $1$ or $2$ (when $p$ ramifies), and cyclicity of $\mathrm{Cl}(K)$ (for any $S = \{p\}$).

The two open questions posed in Section 1 (whether infinitely many squarefree $d > 0$ admit a prime $p$ with $\mathbb{Q}(\sqrt{-d})$ $\{p\}$-norm-Euclidean, and whether infinitely many squarefree $d > 0$ have $\mathbb{Q}(\sqrt{-d})$ $\{2, 3\}$-norm-Euclidean) are noted in the paper as open problems rather than theorems.

## Module Structure

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root export | `Papers/arxiv_2203_15223.lean` | Umbrella re-export of all six submodules |
| Sections 1–2 | `Papers/arxiv_2203_15223/Defs.lean` | `natStripPrimes`, `ratStripPrimes`, `sProdSubmonoid`, `intGen`, `absDiscr`, `canonComplexEmbedding`, `sIntSubring`, `sNorm`, `sNormNat`, `IsSNormEuclidean`, `fundamentalDomain`, `denomS`, `sNorm_sub_le_sq_mul_norm`, `isSNormEuclidean_of_forall_mem_fundamentalDomain` |
| Sections 1–3 | `Papers/arxiv_2203_15223/IntervalCover.lean` | `fundamentalGridPoint`, `horizontalStrip`, `projectedInterval`, `isSNormEuclidean_of_rat_unitInterval_subset_iUnion_projectedInterval`, `isSNormEuclidean_of_forall_rat_exists_fract_lt`, `isSNormEuclidean_of_primes_lt_ceil_sqrt_absDiscr_div_three`, `isSNormEuclidean_empty_of_mem_list`, `isSNormEuclidean_two_of_mem_list`, `isSNormEuclidean_two_three_of_mem_list`, `isSNormEuclidean_two_three_five_of_mem_list` |
| Section 4 ( obstruction) | `Papers/arxiv_2203_15223/SinglePrimeObstruction.lean` | `not_isSNormEuclidean_singleton_odd_of_neg_mod_four_ne_one`, `not_isSNormEuclidean_singleton_odd_of_neg_mod_four_eq_one`, `mem_list_of_isSNormEuclidean_singleton_ge_eleven`, `mem_list_of_isSNormEuclidean_singleton_three`, `mem_list_of_isSNormEuclidean_singleton_five`, `mem_list_of_isSNormEuclidean_singleton_seven`, `mem_list_of_isSNormEuclidean_singleton_two` |
| Section 5 (, , Proposition 3) | `Papers/arxiv_2203_15223/BoostedCircles.lean` | `sNorm_sub_le_sq_div_prime_mul_norm`, `isSNormEuclidean_of_forall_mem_fundamentalDomain_boosted`, `thirtyFiveFiveCircles`, `thirtyFiveSevenCircles`, `isSNormEuclidean_thirtyFive_five`, `isSNormEuclidean_thirtyFive_seven` |
| Sections 1 & 5 (, , Proposition 2, ) | `Papers/arxiv_2203_15223/ExceptionalCases.lean` | `projectedInterval_ten_two_covers_punctured_unitInterval`, `isSNormEuclidean_ten_two`, `projectedInterval_fifteen_three_covers_punctured_unitInterval`, `projectedInterval_fifteen_five_covers_punctured_unitInterval`, `isSNormEuclidean_fifteen_three_and_five`, `isSNormEuclidean_singleton_classification` |
| Section 6 | `Papers/arxiv_2203_15223/Appendix.lean` | `finitePlacesAbove`, `dedekindSIntegerEquivSIntSubring`, `placeSNorm`, `placeSNorm_eq_sNorm`, `unitsRank_eq_zero`, `finrank_sUnitsModTorsion_eq_card_finitePlacesAbove`, `subsingleton_sClassGroup_of_isSNormEuclidean`, `closure_classGroupMk_finitePlacesAbove_eq_top_of_isSNormEuclidean`, `classNumber_eq_one_of_isSNormEuclidean_singleton_inert_odd`, `classNumber_eq_one_or_two_of_isSNormEuclidean_singleton_ramified`, `isCyclic_classGroup_of_isSNormEuclidean_singleton` |
