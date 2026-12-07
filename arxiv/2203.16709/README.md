# Class Numbers and Pell's Equation $x^2 + 105y^2 = z^2$ (`arXiv:2203.16709v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 (`v4.36.0`) formalization of Thomas Jaklitsch, Thomas C. Martinez,
Steven J. Miller, and Sagnik Mukherjee, *Class Numbers and Pell's Equation $x^2 + 105y^2 = z^2$*
(`arXiv:2203.16709v1`, `GenPythagTriplesSurvey_polymath40.tex`).

## Formalization Notes

Source: Thomas Jaklitsch, Thomas C. Martinez, Steven J. Miller, and Sagnik Mukherjee,
*Class Numbers and Pell's Equation $x^2 + 105y^2 = z^2$*, `arXiv:2203.16709v1`
(`GenPythagTriplesSurvey_polymath40.tex`, compiled content before
`\end{document}`).

1. **Legendre-symbol hypothesis in Lemma 1.5 (Lemma 3.5 of `[JMMM]`)**
   - **Location**: `arXiv:2203.16709v1`, Section 1.3, Lemma 1.5 (Lemma 3.5 of `[JMMM]`),
     lines 508–510:
     > *"Let $p$ be an odd prime. Then the equation $x^2 + Dy^2 = z^2$ has a unique normalized
     > solution of the form $(a,b,p)$."*
   - **Note**: The statement omits the splitting hypothesis $\bigl(\frac{-D}{p}\bigr) = 1$
     (which appears immediately above on line 503 in the definition of the generating set
     $\{\zeta_p\}$). Without $\bigl(\frac{-D}{p}\bigr) = 1$, an odd prime $p$ has zero positive
     integral solutions $(a, b, p)$ to $a^2 + D b^2 = p^2$.
   - **Machine-checked counterexample**:
     `Papers.arxiv_2203_16709.lemma_3_5_missing_legendre_counterexample` in
     [`MainResults.lean`](Papers/arxiv_2203_16709/MainResults.lean) verifies on $D = 105$ (satisfying $D > 1$,
     squarefree $D$, $D \equiv 1 \pmod 4$, and $C(-420) \simeq (\mathbb{Z}/2\mathbb{Z})^3$) that
     neither $p = 3$ nor the unramified odd prime $p = 17$ admits any normalized solution $(a, b, p)$.
   - **Sharp amended statement**: `Papers.arxiv_2203_16709.lemma_3_5_jmmm` and
     `Papers.arxiv_2203_16709.exists_normalizedPellSolution_prime_iff_legendreSym` prove that
     under the standing hypotheses, an odd prime $p$ admits a unique normalized solution $(a, b, p)$
     if and only if $\bigl(\frac{-D}{p}\bigr) = 1$.

2. **Denominator lower bound and oddness of prime factors in Theorem 1.8 (Theorem 4.1 of `[JMMM]`)**
   - **Location**: `arXiv:2203.16709v1`, Section 1.3, Theorem 1.8 (Theorem 4.1 of `[JMMM]`),
     lines 524–526:
     > *"Given an integer $c > 0$ with prime factorization $p_1^{n_1} \cdots p_k^{n_k}$ there are
     > normalized solution of the form $(a,b,c)$ if and only if $\left(\frac{-D}{p_i}\right) = 1$
     > for all $i \le k$. In fact if $\left(\frac{-D}{p_i}\right) = 1$ for all $i \le k$ then
     > there are exactly $2^{k-1}$ normalized solutions to (1.7) of the form $(a,b,c)$."*
   - **Discrepancies**:
     - The theorem writes $c > 0$ rather than $c > 1$ (unlike Theorem 1.3 (Theorem 5.3 of `[Ye]`) on
       line 474 and the set $T_1$ on line 529, both of which require $c > 1$). When $c = 1$, $c$
       has $k = 0$ prime factors so the condition $\bigl(\frac{-D}{p_i}\bigr) = 1$ holds vacuously,
       yet there are zero positive integral solutions $(a, b, 1)$ to $a^2 + D b^2 = 1$ (and $k = 0$
       makes $2^{k - 1}$ non-integral).
     - The theorem leaves $p_i \neq 2$ implicit in the Legendre symbol $\bigl(\frac{-D}{p_i}\bigr)$.
       For $p = 2$, $a^2 + D b^2 = 4$ has no positive integral solution when $D \equiv 1, 2 \pmod 4$,
       whereas in conventions extending the quadratic residue symbol to $p = 2$ (including Mathlib's
       `legendreSym 2 (-105) = 1` and the Kronecker/Jacobi value `jacobiSym (-105) 2 = 1`), the
       symbol evaluates to $1$ at $p = 2$.
   - **Machine-checked counterexamples**:
     `Papers.arxiv_2203_16709.theorem_4_1_c_eq_one_counterexample` ($D = 105$, $c = 1$) and
     `Papers.arxiv_2203_16709.theorem_4_1_even_prime_counterexample` ($D = 105$, $c = 2$) in
     [`MainResults.lean`](Papers/arxiv_2203_16709/MainResults.lean).
   - **Sharp amended statement**: `Papers.arxiv_2203_16709.theorem_4_1_jmmm` proves the
     existence equivalence and exact $2^{\omega(c) - 1}$ count for all $c > 1$ in terms of odd
     primes $p \neq 2$ satisfying $\bigl(\frac{-D}{p}\bigr) = 1$.

3. **Exponent in Yekutieli's generator formula (line 470)**
   - **Location**: `arXiv:2203.16709v1`, Section 1.2, line 470:
     > *"$\left\{\zeta_p:= \frac{x_0 + y_0\sqrt{-1}}{x_0 - y_0\sqrt{-1}}; \text{ where }
     > p \equiv 1 \pmod 4 \text{ and } x_0^2 + y_0^2 = p^2, x_0, y_0 > 0\right\}$."*
   - **Note**: The condition $x_0^2 + y_0^2 = p^2$ is a typographical slip for
     $x_0^2 + y_0^2 = p$ (the Gaussian prime factorization of $p$ in $\mathbb{Z}[i]$). Taking
     $x_0^2 + y_0^2 = p^2$ yields $(x_0 + y_0 i)/(x_0 - y_0 i) = ((x_0^2 - y_0^2) + 2 x_0 y_0 i)/p^2$,
     which has reduced denominator $p^2$ rather than $p$.
   - **Machine-checked counterexample & amended identity**:
     `Papers.arxiv_2203_16709.yekutieli_zeta_footnote_counterexample` (showing at $p = 5$ that
     every positive solution to $x_0^2 + y_0^2 = 5^2$, such as $(3, 4)$, gives reduced denominator
     $25 \neq 5$), `Papers.arxiv_2203_16709.rat_circle_from_prime_sum_sq` (showing
     $x_0^2 + y_0^2 = p$ gives reduced denominator $p$), and
     `Papers.arxiv_2203_16709.exists_sum_sq_prime_eq_unit_mul_yekutieliPrimeGen` (showing every
     prime $p \equiv 1 \pmod 4$ admits $x_0, y_0 > 0$ with $x_0^2 + y_0^2 = p$ whose quotient
     agrees with `yekutieliPrimeGen` up to a Gaussian unit and sign) in
     [`MainResults.lean`](Papers/arxiv_2203_16709/MainResults.lean).

4. **Section 2 worked-example notation slips (lines 710 and 788)**
   - **Location**: `arXiv:2203.16709v1`, Section 2, Example 3 (line 710) and Example 4 Table 4
     (line 788).
   - **Discrepancies**:
     - On line 710 inside Example 3 ($c = 11 \cdot 19$), the prose repeats
       $\zeta_{13}\zeta_{19}$ and $\zeta_{13}\zeta_{19}^{-1}$ from Example 2 instead of
       $-\zeta_{11}^{-1}\zeta_{19}^{-1}$ and $\zeta_{11}\zeta_{19}^{-1}$ (which are stated
       correctly immediately below on lines 711–712 and in lines 738–739).
     - On line 788 in Table 4 ($c = 11^2 \cdot 13^3$), the first coset representative is written
       $\overline{-\zeta_{11}^{-2}\zeta_{13}^3}$ while line 761 writes
       $\overline{\zeta_{11}^{-2}\zeta_{13}^3}$ (and line 749 equates $(251792 + 8321\sqrt{-105}) /
       (11^2 \cdot 13^3)$ to $+\zeta_{11}^{-2}\zeta_{13}^3$). While $-\zeta_{11}^{-2}\zeta_{13}^3$
       has negative coordinates and differs from $(251792 + 8321\sqrt{-105}) / (11^2 \cdot 13^3)$
       in $G_{105}(\mathbb{Q})$, both lie in the same $\Gamma$-orbit in $T_2 / \Gamma$.
   - **Machine-checked verification**: `Papers.arxiv_2203_16709.ex3_prose_typo_neq`,
     `Papers.arxiv_2203_16709.ex4_table_sign_counterexample`, and
     `Papers.arxiv_2203_16709.ex4_table_coset_eq` in [`CaseD105.lean`](Papers/arxiv_2203_16709/CaseD105.lean).

5. **Standing squarefree/$1, 2 \pmod 4$ hypotheses and $D = 8$ in the convenient-number list (line 885)**
   - **Location**: `arXiv:2203.16709v1`, Abstract (line 314) and Section 2 (lines 885–886):
     > *"Therefore if we take the subset of these numbers [Euler's 65 convenient numbers] that are
     > square free and equivalent to 1 or 2 mod 4 we get the following list ...: 1, 2, 5, 6, 8,
     > 10, ..., 1365."*
   - **Note**:
     - The Section 1.3 results (`theorem_group_structure_jmmm`, `lemma_3_5_jmmm`,
       `theorem_3_6_jmmm`, `theorem_3_9_jmmm`, `theorem_4_1_jmmm`) make explicit the standing
       hypotheses `Squarefree D` and `D ≡ 1, 2 (mod 4)` stated in the abstract (line 314) and
       Section 2 (lines 885–886). Dropping $D \equiv 1, 2 \pmod 4$ fails even when $D$ is
       squarefree with trivial class group: for $D = 3$, `(normalizedPellSolutions 3 2).Nonempty`
       is witnessed by $(1, 1, 2)$ solving $x^2 + 3y^2 = 2^2$, even though $p = 2$ is not an odd
       split prime (`¬ IsSplitOddPrime 3 2`; Kronecker symbol $\bigl(\frac{-3}{2}\bigr) = -1$).
     - $D = 8 = 2^3$ is one of Euler's $65$ convenient numbers ($C(-32) \simeq
       \mathbb{Z}/2\mathbb{Z}$), and Theorem 1.8 (Theorem 4.1 of `[JMMM]`) remains valid at $D = 8$
       by reduction to $D = 2$,
       but $8$ is neither squarefree ($2^2 \mid 8$) nor congruent to $1$ or $2 \pmod 4$
       ($8 \equiv 0 \pmod 4$). Removing $8$ leaves the $34$ squarefree values $D \equiv 1, 2 \pmod 4$.
   - **Machine-checked verification**:
     `Papers.arxiv_2203_16709.eight_mem_paperConvenientDList_not_squarefree`,
     `Papers.arxiv_2203_16709.forall_paperConvenientDList_pic_sq_eq_one`,
     `Papers.arxiv_2203_16709.forall_squarefreeConvenientDList_hypotheses`, and
     `Papers.arxiv_2203_16709.card_normalizedPellSolutions_eight` in [`CaseD105.lean`](Papers/arxiv_2203_16709/CaseD105.lean),
     together with `Papers.arxiv_2203_16709.eight_counterexample_mod_four_squarefree` and
     `Papers.arxiv_2203_16709.three_counterexample_mod_four` in
     [`MainResults.lean`](Papers/arxiv_2203_16709/MainResults.lean).

## Source & Attribution

- **Title**: *Class Numbers and Pell's Equation $x^2 + 105y^2 = z^2$*
- **Author(s)**: Thomas Jaklitsch, Thomas C. Martinez, Steven J. Miller, and Sagnik Mukherjee
- **Source**: [https://arxiv.org/abs/2203.16709](https://arxiv.org/abs/2203.16709) (`arXiv:2203.16709v1`, 2022-03-30)
- **Copyright**: Copyright © 2022 Thomas Jaklitsch, Thomas C. Martinez, Steven J. Miller, and
  Sagnik Mukherjee (retained by the original authors under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its
  disclaimer of warranties and limitation of liability (Section 5 of
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules
  (`Papers/arxiv_2203_16709/PellStructure.lean`, `Papers/arxiv_2203_16709/PellCounting.lean`,
  `Papers/arxiv_2203_16709/MainResults.lean`, `Papers/arxiv_2203_16709/CaseD105.lean`) and
  accompanying `README.md` files are an AI-generated formalization adapted from the
  source preprint: definitions, lemmas, claims, theorems, and worked examples from the compiled
  source have been translated and formalized into machine-checked Lean 4 proofs (with statement
  boundary discrepancies recorded in `## Formalization Notes`). No endorsement by, or affiliation
  with, the original authors or copyright holders is implied.

## Scope

- **Compiled-paper coverage**: Formalizes every mathematical definition, theorem, lemma, claim,
  worked example, and closing parameter verification in Sections 1–2 of `arXiv:2203.16709v1`
  (Mordell's theorem, Yekutieli's rational unit circle decomposition and Pythagorean triple count,
  the general imaginary quadratic norm-one ellipse structure and counting theorems, Cox's
  order-$\le 2$ criterion, the class group $C(-420) \simeq (\mathbb{Z}/2\mathbb{Z})^3$, all five
  worked denominators for $D = 105$, and all 35 values in the closing convenient-number list).

## Module Structure

- Library target: `Papers_arxiv_2203_16709` (concrete leaf modules under
  [`Papers/arxiv_2203_16709/`](Papers/arxiv_2203_16709/)).
- Reusable mathematical infrastructure:
  - [`PaperLib/NumberTheory/BinaryQuadraticForm/Ambiguous.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/BinaryQuadraticForm/Ambiguous.lean):
    Cox's ambiguity criterion (`picClass_sq_eq_one_iff_of_mem_primitiveReducedForms`,
    `orderOf_picClass_le_two_iff_of_mem_primitiveReducedForms`), finite elementary-2 abelian group
    structure theorem, and `ClassGroup (𝓞 ℚ(√(-D))) ≃* Pic(O_{-4D})` transfer.
  - [`PaperLib/NumberTheory/QuadraticOrder/NormOneEllipse.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/QuadraticOrder/NormOneEllipse.lean):
    norm-one group `unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)`, canonical reduced coordinates
    (`reducedDenom`, `reducedRe`, `reducedIm`), normalized Pell and Pythagorean solutions
    (`normalizedPellSolutions`, `normalizedPythagTriples`), and positive-representative bijections.
  - [`PaperLib/NumberTheory/QuadraticOrder/NormOneSplitting.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/QuadraticOrder/NormOneSplitting.lean):
    split odd primes `IsSplitOddPrime`, canonical prime-denominator solutions, prime generators
    `splitPrimeGen`, and split prime ideals `splitPrimeIdeal`.

| Module | Source section (`arXiv:2203.16709v1`) | Key Lean declarations (`namespace Papers.arxiv_2203_16709`) |
|:--- |:--- |:--- |
| [`PellStructure.lean`](Papers/arxiv_2203_16709/PellStructure.lean) | Section 1.2–1.3 ($G_D(\mathbb{Q}) = U \times F$, factorization) | `units_eq_one_or_neg_one_of_one_lt`, `unitToUnitary`, `splitValHom`, `unitaryMulEquiv`, `eq_sign_mul_prod_splitPrimeGen_of_reduced`, `reducedDenom_mul_prod_splitPrimeGen` |
| [`PellCounting.lean`](Papers/arxiv_2203_16709/PellCounting.lean) | Section 1.2–1.3 (Klein $\Gamma$ & $D_4$ orbits, $2^{\omega(c)-1}$ counts) | `pellTripleOfNormOne_eq_iff_orbitRel`, `pythagTripleOfNormOne_eq_iff_orbitRel`, `card_normalizedPellSolutions_of_one_lt`, `card_normalizedPythagTriples` |
| [`MainResults.lean`](Papers/arxiv_2203_16709/MainResults.lean) | Section 1 (Mordell, Yekutieli, general $D > 1$) | `mordell_theorem`, `group_decomposition_one`, `yekutieli_bijection`, `yekutieli_theorem_part1`, `yekutieli_theorem_part2`, `exists_sum_sq_prime_eq_unit_mul_yekutieliPrimeGen`, `theorem_group_structure_jmmm`, `lemma_3_5_jmmm`, `theorem_3_6_jmmm`, `theorem_3_9_jmmm`, `theorem_4_1_bijection`, `theorem_4_1_jmmm`, counterexamples |
| [`CaseD105.lean`](Papers/arxiv_2203_16709/CaseD105.lean) | Section 2 ($D = 105$, Claims 2.1–2.2, Examples 1–5, 35-value list) | `claim_order_le_two_iff`, `primitiveReducedForms_420_eq`, `nonempty_pic_420_mulEquiv_zmod_two_prod`, `joint_hypotheses_105`, `zeta11`, `zeta13`, `zeta19`, `normalizedPellSolutions_105_143` / `_247` / `_209` / `_265837` / `_2717`, `ex1_bijection`–`ex5_bijection`, `forall_paperConvenientDList_pic_sq_eq_one`, `card_normalizedPellSolutions_eight` |
