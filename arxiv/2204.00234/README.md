# Periodicity of power Fibonacci sequences modulus a Fibonacci number (`arXiv:2204.00234v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 formalization of Josep M. Brunat and Joan-C. Lario, *Periodicity of power
Fibonacci sequences modulus a Fibonacci number* (`arXiv:2204.00234v1`,
`main.tex`).

## Formalization Notes

1. **Section 4, Theorem 5 (`arXiv:2204.00234v1`, `main.tex`, lines 464–467)**:
   - **Note**: The cited statement of Carmichael's theorem for Fibonacci numbers reads: *"Let $j$ be an integer with $j \ge 3$ and $j \ne 12$. Then, there exists a prime $p$ such that $p \mid F_j$ but $p \nmid F_i$ for all $i \in \{1, \ldots, j-1\}$."* This statement omits the second classical Fibonacci exception $j \ne 6$: at $j = 6$, one has $F_6 = 8 = 2^3$, whose sole prime divisor $p = 2$ already divides $F_3 = 2$ ($3 \in \{1, \dots, 5\}$). Downstream results in the paper (Proposition 6 and Theorem 7) are unaffected because both explicitly require $j \ne 6$, and the $j = 6$ case is treated separately in Proposition 4.
   - **Compiling counterexample**: `Papers.arxiv_2204_00234.carmichael_thm_six_counterexample` in [`PowerPeriodicity.lean`](Papers/arxiv_2204_00234/PowerPeriodicity.lean) (via `Nat.not_exists_prime_dvd_fib_six` in `PaperLib.NumberTheory.LehmerSequence.RealPrimitiveDivisor`) proves `3 ≤ 6 ∧ 6 ≠ 12 ∧ ¬ ∃ p : ℕ, p.Prime ∧ p ∣ Nat.fib 6 ∧ ∀ i : ℕ, 1 ≤ i → i < 6 → ¬ p ∣ Nat.fib i`.
   - **Sharp amended statement**: `Papers.arxiv_2204_00234.fib_carmichael_primitive_divisor` in [`PowerPeriodicity.lean`](Papers/arxiv_2204_00234/PowerPeriodicity.lean) (and `Nat.exists_prime_dvd_fib_and_forall_lt_not_dvd_iff` in `PaperLib.NumberTheory.LehmerSequence.RealPrimitiveDivisor`) adds `j ≠ 6` and establishes existence of a primitive prime divisor of `Nat.fib j` for every `j ≥ 3` if and only if `j ≠ 6 ∧ j ≠ 12`.

2. **Minor typographical and proof-detail notes (`arXiv:2204.00234v1`, `main.tex`)**:
   - **Abstract (line 65)**: writes $0 \le \rho_i < F_j - 1$, whereas Section 1 (line 81) states the intended range $0 \le \rho_i(F_j, e) \le F_j - 1$ (formalized in `Papers.arxiv_2204_00234.fibPowMod_lt` and `Papers.arxiv_2204_00234.fibPowMod_le_pred`).
   - **Section 3 worked examples (lines 404 and 411)**: writes $t = 4$ and $t = 6$ in the prose preceding the worked examples for $j = 6$ and $j = 7$ (where $t = \lfloor j / 2 \rfloor = 3$), while the displayed residue blocks are exact (`Papers.arxiv_2204_00234.fibPowMod_six_two_eq` and `Papers.arxiv_2204_00234.fibPowMod_seven_two_eq`).
   - **Section 4, proof of Proposition 4 (lines 433–460)**: line 446 writes $\alpha \ge 1$ (covering odd $e \ge 5$, while $e = 1, 3$ were already listed explicitly on lines 436 and 438).
   - **Section 4, proof of Theorem 7(ii.3) (lines 577–599)**: line 577 writes $e = 2\alpha + 1$ while lines 581–598 display the $4\alpha + 1$ calculation (omitting $e \equiv 3 \pmod{4}$), and line 596 drops the complement sign on $F_{3j + 1} \equiv F_j - F_{j - 1} = F_{j - 2} \pmod{F_j}$ (since $3j + 1$ is even for odd $j$, and $F_{j - 2} > 1$ for $j \ge 5$); both $e \equiv 1 \pmod{4}$ and $e \equiv 3 \pmod{4}$ hold and are proved directly in [`PowerPeriodicity.lean`](Papers/arxiv_2204_00234/PowerPeriodicity.lean).

## Source & Attribution

- **Title**: *Periodicity of power Fibonacci sequences modulus a Fibonacci number*
- **Authors**: Josep M. Brunat and Joan-C. Lario
- **Copyright**: Copyright © 2022 Josep M. Brunat and Joan-C. Lario, retained under the source
  license below.
- **Source**: [https://arxiv.org/abs/2204.00234v1](https://arxiv.org/abs/2204.00234v1) (`arXiv:2204.00234v1`,
  `arXiv math.NT`, 2022-04-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is
  without warranties of any kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modification / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2204_00234/` and
  `Papers/arxiv_2204_00234.lean`, together with `README.md`, are an AI-generated
  formalization adapted from the source preprint, translating and formalizing the mathematical
  definitions, statements, and proofs into Lean 4. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Mathematical Scope

- **Axioms**: Every declaration in `Papers.arxiv_2204_00234` and its dependencies is proved in
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with **zero**
  open-conjecture hypotheses, **zero** custom axioms, and **zero** `sorry`s. In particular,
  Carmichael's primitive prime divisor theorem for Fibonacci numbers (used in Section 4) is proved
  under standard Lean axioms in
  `PaperLib.NumberTheory.LehmerSequence.RealPrimitiveDivisor` rather than assumed as an axiom.
- **Scope**: Covers all compiled definitions, boundary cases ($j \in \{0, 1, 2, 3\}$), Fibonacci
  identities, explicit residue tables, and periodicity theorems across Sections 1–4 of
  `main.tex` (`arXiv:2204.00234v1`).
- **Formalization notes**: See [Formalization Notes](#formalization-notes) above for the omitted
  $j \ne 6$ hypothesis in the stated form of Theorem 5 (lines 464–467) and the minor
  typographical and proof-detail notes in `main.tex`.

## Module Structure

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2204_00234/Defs.lean) | Section 1 (Introduction, lines 71–117) | `Papers.arxiv_2204_00234.fibPowMod`, `Papers.arxiv_2204_00234.fibPowMod_eq_iff`, `Papers.arxiv_2204_00234.fibPowMod_add_exp`, `Papers.arxiv_2204_00234.fibMinPeriod`, `Papers.arxiv_2204_00234.fibMinPeriod_dvd_of_periodic`, `Papers.arxiv_2204_00234.exists_pos_periodic_fibPowMod`, `Papers.arxiv_2204_00234.fibMinPeriod_mul_exp_dvd`, `Papers.arxiv_2204_00234.fibMinPeriod_zero_of_pos`, `Papers.arxiv_2204_00234.fibMinPeriod_one`, `Papers.arxiv_2204_00234.fibMinPeriod_two`, `Papers.arxiv_2204_00234.fibMinPeriod_three`, `Papers.arxiv_2204_00234.fib_add_eq_pred_mul_add_mul_succ`, `Papers.arxiv_2204_00234.fib_sq_sub_fib_sub_mul_fib_add`, `Papers.arxiv_2204_00234.fib_sq_sub_fib_pred_mul_fib_succ`, `Papers.arxiv_2204_00234.cast_fib_real_eq_binet` |
| [`LinearResidues.lean`](Papers/arxiv_2204_00234/LinearResidues.lean) | Section 2 (Linear residues, lines 118–283; worked examples $j \in \{4, 5, 6, 7\}$, Theorem 1) | `Papers.arxiv_2204_00234.fibPowMod_four_one_eq`, `Papers.arxiv_2204_00234.fibPowMod_five_one_eq`, `Papers.arxiv_2204_00234.fibPowMod_six_one_eq`, `Papers.arxiv_2204_00234.fibPowMod_seven_one_eq`, `Papers.arxiv_2204_00234.fibMinPeriod_one_small_cases`, `Papers.arxiv_2204_00234.fibPowMod_one_eq_of_even`, `Papers.arxiv_2204_00234.fibMinPeriod_one_of_even`, `Papers.arxiv_2204_00234.fibPowMod_one_eq_of_odd`, `Papers.arxiv_2204_00234.fibMinPeriod_one_of_odd`, `Papers.arxiv_2204_00234.fibMinPeriod_one_of_four_le` |
| [`SquareResidues.lean`](Papers/arxiv_2204_00234/SquareResidues.lean) | Section 3 (Square sequences, lines 285–420; Lemma 2, Theorem 3, examples $j = 6, 7$) | `Papers.arxiv_2204_00234.fib_sq_lt_fib_two_mul`, `Papers.arxiv_2204_00234.fib_add_sq_modEq_fib_sub_sq`, `Papers.arxiv_2204_00234.fib_succ_sq_lt_fib_two_mul_add_one`, `Papers.arxiv_2204_00234.fib_succ_add_sq_modEq_neg_fib_sub_sq`, `Papers.arxiv_2204_00234.fibMinPeriod_two_of_even`, `Papers.arxiv_2204_00234.fibPowMod_two_eq_of_even`, `Papers.arxiv_2204_00234.fibMinPeriod_two_of_odd`, `Papers.arxiv_2204_00234.fibPowMod_two_of_odd_le`, `Papers.arxiv_2204_00234.fibPowMod_two_of_odd_mid`, `Papers.arxiv_2204_00234.fibPowMod_two_of_odd_eq`, `Papers.arxiv_2204_00234.fibPowMod_two_of_odd_refl`, `Papers.arxiv_2204_00234.fibPowMod_six_two_eq`, `Papers.arxiv_2204_00234.fibPowMod_seven_two_eq` |
| [`PowerPeriodicity.lean`](Papers/arxiv_2204_00234/PowerPeriodicity.lean) | Section 4 (Power sequences, lines 421–601; Proposition 4, Theorem 5, Proposition 6, Theorem 7) | `Papers.arxiv_2204_00234.fibPowMod_six_odd_ge_three_eq`, `Papers.arxiv_2204_00234.fibPowMod_six_even_ge_four_eq`, `Papers.arxiv_2204_00234.fibMinPeriod_six_cases`, `Papers.arxiv_2204_00234.carmichael_thm_six_counterexample`, `Papers.arxiv_2204_00234.fib_carmichael_primitive_divisor`, `Papers.arxiv_2204_00234.fib_pow_dvd_iff_dvd`, `Papers.arxiv_2204_00234.fibMinPeriod_of_even_of_even`, `Papers.arxiv_2204_00234.fibMinPeriod_of_even_of_odd`, `Papers.arxiv_2204_00234.fibMinPeriod_of_odd_of_four_dvd`, `Papers.arxiv_2204_00234.fibMinPeriod_of_odd_of_mod_four_eq_two`, `Papers.arxiv_2204_00234.fibMinPeriod_of_odd_of_odd`, `Papers.arxiv_2204_00234.fibMinPeriod_of_four_le_ne_six`, `Papers.arxiv_2204_00234.fibMinPeriod_classification`, `Papers.arxiv_2204_00234.powerPeriodicity_intended_domain_witnesses` |
| [`arxiv_2204_00234.lean`](Papers/arxiv_2204_00234/) | Root umbrella (`Papers.arxiv_2204_00234`) | Re-exports all four paper modules |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2204_00234'
```
