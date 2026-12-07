# Conjugacy Classes of Maximal Cyclic Subgroups and Nilpotence Class of $p$-Groups (`arXiv:2201.05642v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of **Mariagrazia Bianchi, Rachel D. Camina, and Mark L. Lewis, *Conjugacy classes of maximal cyclic subgroups and nilpotence class of $p$-groups*** (`arXiv:2201.05642v1`), with all declarations scoped inside `namespace Papers.arxiv_2201_05642`.

## Formalization Notes

Source: Mariagrazia Bianchi, Rachel D. Camina, and Mark L. Lewis, *Conjugacy classes of maximal cyclic subgroups and nilpotence class of $p$-groups*, `arXiv:2201.05642v1` (January 14, 2022).

None.

## Source & Attribution

- **Title**: *Conjugacy classes of maximal cyclic subgroups and nilpotence class of $p$-groups*
- **Authors**: Mariagrazia Bianchi, Rachel D. Camina, and Mark L. Lewis
- **Source**: [https://arxiv.org/abs/2201.05642](https://arxiv.org/abs/2201.05642) (`arXiv:2201.05642v1`, January 14, 2022)
- **Copyright**: Copyright © 2022 Mariagrazia Bianchi, Rachel D. Camina, and Mark L. Lewis (retained under the Creative Commons license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind, as set out in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This formalization (`Papers/arxiv-2201.05642.lean`, `Papers/arxiv-2201.05642/*.lean`, and `README.md`) is an AI-generated adapted work translating and formalizing the mathematical definitions, theorems, and proofs of `arXiv:2201.05642v1` in Lean 4 (formalization code licensed under Apache-2.0).
- **Non-Endorsement**: Nothing in this repository implies endorsement by or affiliation with Mariagrazia Bianchi, Rachel D. Camina, Mark L. Lewis, or any affiliated institution.

## Scope

- **Scope**: Formalizes all mathematical definitions, lemmas, theorems, corollaries, and cited monotonicity steps in **Sections 1–3** of `main.tex` (`arXiv:2201.05642v1`), including:
  - Group coverings, irredundant and normal coverings, the characterization of maximal cyclic subgroups as the unique irredundant covering by cyclic subgroups for finite noncyclic groups, the invariant $\eta(G)$ (`maxCyclicConjCount`), and its coincidence with the cardinality of an irredundant cyclic covering on finite noncyclic abelian groups.
  - Complete proofs from first principles of the two auxiliary monotonicity bounds $\eta(G/N) \le \eta(G)$ and $\eta(Z(G)) \le \eta(G)$ cited from the authors' companion work.
  - Exact evaluations and sharp lower bounds for abelian $p$-groups (Lemmas 2.1–2.3, Theorem 2.4, Corollary 2.5), the lower-central-series exponent bound $\exp(G^l) \mid p^{\lfloor n/(l+1) \rfloor}$ (Lemma 3.1), the main nilpotency-class lower bound $\eta(G) \ge (p - 1)(n/l - 2) + p + 1$ (Theorem 1.1) with its $\log_p |G|$ rearrangement, and exact evaluations on dihedral, generalized quaternion, and semidihedral $2$-groups ($\eta = 3$) and odd-prime Heisenberg groups of order $p^3$ ($\eta = p + 2$).
- **Modeling Notes**:
  - All declarations in this formalization live inside `namespace Papers.arxiv_2201_05642`.
  - Following Section 1's standing convention that groups are finite, general monotonicity and covering statements carry `[Finite G]` (while theorems assuming `Nat.card G = p ^ n` with `p.Prime` derive finiteness and `IsPGroup p G` directly from the order hypothesis without extra binders).
  - Cyclic factors $C_{p^a}$ in Section 2 are modeled by `Multiplicative (ZMod (p ^ a))` with positive prime-power exponents (`1 ≤ a`, `1 ≤ b`, and `[Nontrivial H]` in Lemma 2.3 and the $G \setminus G^{\{p\}}$ generator criterion), matching Section 2's positive-exponent convention (`main.tex:107`).
  - Mathlib's `0`-indexed `(⊤ : Subgroup G).lowerCentralSeries (l - 1)` corresponds to the paper's $1$-indexed $G^l$, and `Group.nilpotencyClass G` matches the paper's nilpotence class $l$ ($G^{l+1} = 1$ and $G^l > 1$) for all $l \ge 1$. Rational/real ratios in Theorem 1.1 and Corollary 2.5 are stated over `ℝ` (and `ℚ`), while $\lfloor n/(l+1) \rfloor$ in Lemma 3.1 uses exact natural-number floor division `n / (l + 1)`.

## Modules

| Module | Coverage |
|:--- |:--- |
| [`Papers/arxiv-2201.05642.lean`](Papers/arxiv_2201_05642/) | Umbrella module re-exporting all submodules |
| [`Defs.lean`](Papers/arxiv_2201_05642/Defs.lean) | Section 1, Section 2 (line 50), & Section 3 preliminaries: group coverings, `IsMaximalCyclic`, `maxCyclicConjCount` ($\eta(G)$), isomorphism/commutative/cyclic characterizations, and surjective/quotient and center monotonicity ($\eta(G/N) \le \eta(G)$, $\eta(Z(G)) \le \eta(G)$) |
| [`Abelian.lean`](Papers/arxiv_2201_05642/Abelian.lean) | Section 2: $p$-th power set $G^{\{p\}}$, maximal cyclic generator criterion, Lemma 2.1, $g_p(a,b)$ and Lemma 2.2, Lemma 2.3, Theorem 2.4, and Corollary 2.5 |
| [`LowerCentralExponent.lean`](Papers/arxiv_2201_05642/LowerCentralExponent.lean) | Section 3 (Part 1): central commutator power laws, quotient nilpotency-class descent, $n \ge l + 1$, and Lemma 3.1 ($\exp(G^l) \mid p^{\lfloor n/(l+1) \rfloor}$) |
| [`SpecificPGroups.lean`](Papers/arxiv_2201_05642/SpecificPGroups.lean) | Section 1 & Section 3 concrete families: $\eta = 3$ for dihedral, generalized quaternion, and semidihedral $2$-groups, and $\eta = p + 2$ and sharp $G^2$ exponent for odd-prime Heisenberg groups $\mathrm{Heis}_3(\mathbb{Z}/p\mathbb{Z})$ |
| [`NilpotentClass.lean`](Papers/arxiv_2201_05642/NilpotentClass.lean) | Section 1 & Section 3 (Part 2): Main Theorem 1.1, the $\log_p |G|$ uncertainty-principle rearrangement, and intended-domain sharpness/non-vacuity witnesses on $C_9 \times C_3$, $D_8$, and $\mathrm{Heis}_3(\mathbb{Z}/3\mathbb{Z})$ |

## Paper-to-Lean Correspondence

All Lean identifiers below are in `namespace Papers.arxiv_2201_05642`:

| Paper Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Sec. 1 & Sec. 2 (line 50): Group coverings, irredundant & normal coverings, unique irredundant cyclic covering | `IsCovering`, `not_isCovering_of_isCyclic`, `IsIrredundantCovering`, `IsNormalCovering`, `isIrredundantCovering_setOf_isMaximalCyclic`, `isNormalCovering_setOf_isMaximalCyclic`, `isIrredundantCovering_and_forall_isCyclic_iff`, `natCard_eq_maxCyclicConjCount_of_isIrredundantCovering` |
| Sec. 1: Maximal cyclic subgroups & $\eta(G)$ | `IsMaximalCyclic`, `MaximalCyclic`, `MaximalCyclicConjClasses`, `maxCyclicConjCount`, `maxCyclicConjCount_eq_of_mulEquiv`, `maxCyclicConjCount_eq_natCard_maximalCyclic`, `maxCyclicConjCount_eq_one_iff` |
| Sec. 1: $\eta = 3$ on dihedral, quaternion, semidihedral $2$-groups; $\eta = p + 2$ at order $p^3$ | `maxCyclicConjCount_dihedralGroup_two_pow`, `maxCyclicConjCount_quaternionGroup_two_pow`, `maxCyclicConjCount_semidihedralGroup`, `maxCyclicConjCount_heisenbergGroup_zmod` |
| Thm. 1.1 ($\eta(G) \ge (p-1)(n/l - 2) + p + 1$) & Sec. 3 $\log_p \|G\|$ bound | `le_maxCyclicConjCount_of_nilpotencyClass`, `rat_le_maxCyclicConjCount_of_nilpotencyClass`, `exponent_le_of_nilpotencyClass`, `logb_natCard_le_of_nilpotencyClass` |
| Sec. 2: $G^{\{p\}} = \{g^p \mid g \in G\}$ and maximal cyclic generator criterion | `powSet`, `isMaximalCyclic_zpowers_iff` |
| Lem. 2.1 ($\eta(C_{p^a} \times C_{p^b}) = p^{b-1}((a-b)(p-1)+p+1) \ge a+b$) | `maxCyclicConjCount_zmod_pow_prod`, `maxCyclicConjCount_of_mulEquiv_zmod_pow_prod` |
| Sec. 2 & Lem. 2.2 ($g_p(a,b) \ge (p-1)(a+b-2) + p + 1 \ge a+b+1$) | `twoCyclicMaxCyclicCount`, `maxCyclicConjCount_zmod_pow_prod_eq_twoCyclicMaxCyclicCount`, `le_twoCyclicMaxCyclicCount` |
| Lem. 2.3 ($\eta(H \times C_{p^a}) \ge (a+1)\eta(H) + 1$) | `le_maxCyclicConjCount_prod_zmod_pow`, `le_maxCyclicConjCount_of_mulEquiv_prod_zmod_pow` |
| Thm. 2.4 ($\eta(G) \ge (p-1)(n-2) + p + 1 \ge n + 1$ for noncyclic abelian $\|G\| = p^n$) | `le_maxCyclicConjCount_of_commGroup`, `two_le_of_not_isCyclic_of_natCard_eq_pow` |
| Cor. 2.5 ($\eta(G) \ge \frac{p+1}{2} n$ for odd $p$ and noncyclic abelian $\|G\| = p^n$) | `odd_prime_mul_le_maxCyclicConjCount_of_commGroup`, `odd_prime_div_two_mul_le_maxCyclicConjCount_of_commGroup` |
| Lem. 3.1 ($\exp(G^l) \mid p^{\lfloor n/(l+1) \rfloor}$ for class $l \ge 2$) | `exponent_lowerCentralSeries_dvd`, `not_isCyclic_lowerCentralSeries_of_lt_card`, `nilpotencyClass_quotient_lowerCentralSeries_pred`, `succ_le_of_nilpotencyClass_of_natCard_eq_pow` |
| Sec. 3: Monotonicity $\eta(G) \ge \eta(G/N)$ and $\eta(G) \ge \eta(Z(G))$ | `maxCyclicConjCount_le_of_surjective`, `maxCyclicConjCount_quotient_le`, `maxCyclicConjCount_le_of_le_center`, `maxCyclicConjCount_center_le` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2201_05642'
```
