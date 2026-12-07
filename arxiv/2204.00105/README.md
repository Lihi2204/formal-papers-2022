# Formalization of `arxiv-2204.00105`: Refinements of Beck-Type Partition Identities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of T. Amdeberhan, G. E. Andrews, and C. Ballantine,
*Refinements of Beck-type partition identities* (`arXiv:2204.00105`).

## Formalization Notes

Source file: `main.tex` (*Refinements of Beck-type partition
identities* by T. Amdeberhan, G. E. Andrews, and C. Ballantine).

### 1. Theorem 7.3: Boundary Failure of the Shift Identity at $d = 1$

1. **Exact source location**:
   `main.tex`, Section 7, Theorem 7.3, lines 483–485:
   > Let $r \ge 2$ and $1 \le d < r$. Denote by $\mathcal{G}_r^{(d)}(M)$ the set of partitions with
   > perimeter $M$ and having parts congruent to $d$ modulo $r$, and let's denote
   > $g_r^{(d)}(M) = |\mathcal{G}_r^{(d)}(M)|$. Then, the generating function for $g_r^{(d)}(M)$ is
   > $$\sum_{M \ge 1} g_r^{(d)}(M)\,z^M = \frac{z^d}{1 - z - z^r}.$$
   > In particular, $g_r^{(d)}(M) = g_r^{(d-1)}(M-1)$ for each $1 \le d < r$.

2. **Mathematical counterexample**:
   While the generating function $\sum_{M \ge 1} g_r^{(d)}(M) z^M = \frac{z^d}{1 - z - z^r}$ holds
   for all $r \ge 2$ and $1 \le d < r$, the concluding shift identity
   $g_r^{(d)}(M) = g_r^{(d-1)}(M - 1)$ fails at the lower boundary $d = 1$.

   When $d = 1$, $d - 1 = 0$, so $\mathcal{G}_r^{(0)}(M - 1)$ is the set of nonempty partitions of
   perimeter $M - 1$ whose parts are all congruent to $0$ modulo $r$ (positive multiples of $r$).
   Because partition parts are positive integers, the smallest positive integer congruent to $0$
   modulo $r$ is $r$ (not $0$), so the generating function of $g_r^{(0)}(M)$ is
   $\frac{z^r}{1 - z - z^r}$ rather than $\frac{z^0}{1 - z - z^r}$. Explicitly, for any $r \ge 2$:
   - At $M = 2$ and $d = 1$ (e.g., $r = 2, d = 1, M = 2$, where $M - 1 = 1 \ge 1$):
     $\mathcal{G}_r^{(1)}(2) = \{(1, 1)\}$ has cardinality $g_r^{(1)}(2) = 1$, whereas the unique
     partition $(1)$ of perimeter $1$ has part $1 \not\equiv 0 \pmod r$, giving
     $\mathcal{G}_r^{(0)}(1) = \emptyset$ and $g_r^{(0)}(1) = 0 \ne 1$.
   - Similarly, at $M = 1$ and $d = 1$: $\mathcal{G}_r^{(1)}(1) = \{(1)\}$ gives $g_r^{(1)}(1) = 1$,
     whereas $\mathcal{G}_r^{(0)}(0) = \emptyset$ gives $g_r^{(0)}(0) = 0 \ne 1$.

3. **Compiling Lean disproofs** (`Papers/arxiv-2204.00105/ModularPerimeter.lean`):
   - `Nat.Partition.card_modEqWithPerimeter_one_two`: proves that for every $r \ge 2$,
     `#(modEqWithPerimeter r 1 2) = 1 ∧ #(modEqWithPerimeter r 0 1) = 0`.
   - `Nat.Partition.card_modEqWithPerimeter_one_one`: proves that for every $r \ge 2$,
     `#(modEqWithPerimeter r 1 1) = 1 ∧ #(modEqWithPerimeter r 0 0) = 0`.
   - `Nat.Partition.not_forall_card_modEqWithPerimeter_eq_pred`: refutes the universally quantified
     statement `∀ (r d M : ℕ), 2 ≤ r → 1 ≤ d → d < r → 1 ≤ M → #(modEqWithPerimeter r d M) = #(modEqWithPerimeter r (d - 1) (M - 1))`
     at $r = 2, d = 1, M = 2$.

4. **Sharp amended theorems** (`Papers/arxiv-2204.00105/ModularPerimeter.lean`):
   - The generating function identity holds unconditionally for all $2 \le r$ and $1 \le d < r$:
     `Nat.Partition.powerSeries_modEqWithPerimeter_eq` and
     `Nat.Partition.powerSeries_modEqWithPerimeter_mul_eq`.
   - Restricting $d$ to $2 \le d < r$ (so $1 \le d - 1 < r$), the shift identity holds for all
     $2 \le r$, $2 \le d < r$, and $1 \le M$:
     `Nat.Partition.card_modEqWithPerimeter_eq_pred`.
   - For the residue class $0 \equiv r \pmod r$, the generating function is $\frac{z^r}{1 - z - z^r}$
     (`Nat.Partition.powerSeries_modEqWithPerimeter_zero_eq`) and the corresponding shift identity
     is $g_r^{(0)}(M) = g_r^{(r - 1)}(M - 1)$ for all $2 \le r$ and $1 \le M$:
     `Nat.Partition.card_modEqWithPerimeter_zero_eq_pred`.

### 2. Minor Typographical Notes in Prose and Proofs (No Repair Needed on Theorem Statements)

- **Section 1, line 78**: In the prose definition preceding Theorem 1.1,
  $\alpha_u^{(r)}(u) = |\mathcal{O}_u(n; r, 1)|$ and $\beta^{(r)}(u) = |\mathcal{D}_u(n; r, 1)|$ are
  typographical slips for $\alpha_u^{(r)}(n)$ and $\beta_u^{(r)}(n)$, which appear correctly in the
  statement of Theorem 1.1 on line 79.
- **Section 3, line 234**: In the combinatorial proof of Theorem 1.1, writing $m_u = q r + s$
  with $q \ge 1$ and $0 \le s < r$, the expressions $(u^{rs})$ and $((rs)^u)$ in the formula for
  $\psi^{-1}(\eta)$ are typographical slips for $(u^{qr})$ and $((qr)^u)$, formalized in
  `Nat.Partition.divPartExactCountEquiv`.
- **Section 4, lines 282 and 295**: On the left-hand sides of the displayed derivations for $g_1(M)$
  and $h_1(M)$, $\sum_{M \ge 0} g_1(M) q^M$ and $\sum_{M \ge 0} h_1(M) q^M$ write $q^M$ for $z^M$.
- **Section 5, lines 365 and 400**: Line 365 states that $b(\lambda)$ for $\lambda \in \mathcal{G}_1(M)$
  has a unique initial substring ending in $0$ with an even number of $1$'s (when the unique even
  part is repeated, multiple consecutive $0$'s share that same even count of preceding $1$'s); line
  400 writes $\mathcal{H}''_1(M)$ for $\mathcal{H}'''_1(M)$. Neither affects Theorem 1.6.

## Source & Attribution

- **Title**: *Refinements of Beck-type partition identities*
- **Author(s)**: Tewodros Amdeberhan, George E. Andrews, Cristina Ballantine
- **Copyright**: Copyright © 2022 Tewodros Amdeberhan, George E. Andrews, Cristina Ballantine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.00105 (`arXiv:2204.00105v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All definitions and theorems are formalized on Mathlib's canonical `Nat.Partition`, `Nat.fib`,
`Polynomial`, and `PowerSeries` carriers, building on Layer 3's
`PaperLib.Combinatorics.Enumerative.{PartitionStats,RectangularPartition}` and
`PaperLib.RingTheory.HabiroRing.QAnalogue`:

- **`Papers/arxiv-2204.00105/PerimeterPartition.lean`**:
  - Rectangular-box $q$-binomial generating polynomials over arbitrary semirings
    (`QAnalogue.coeff_polyQBinom_eq_card_rectPartitions`), perimeter $\pi(\lambda) = \lambda_1 +
    \ell(\lambda) - 1$ (`Nat.Partition.perimeter`), signed index $\iota(\lambda) = \ell(\lambda) -
    1 - \lfloor \lambda_1 / 2 \rfloor$ (`Nat.Partition.partIndex`), and finite fixed-perimeter
    partition sets `Nat.Partition.withPerimeter` and `Nat.Partition.withPerimeterSize`.
  - Section 2: outer-hook $q$-binomial bijection (`Nat.Partition.outerHookEquiv`,
    `Nat.Partition.powerSeries_withPerimeterSize_eq`), border bit-string encoding
    `Nat.Partition.withPerimeterEquivBorderBits` with $2^{M-1}$ enumeration, and the
    $(6, 6, 3, 2, 2, 1)$ example witness.
- **`Papers/arxiv-2204.00105/FranklinBeck.lean`**:
  - Franklin partition sets $\mathcal{O}(n; r, j)$ (`Nat.Partition.divPartFinset`) and
    $\mathcal{D}(n; r, j)$ (`Nat.Partition.repeatedPartFinset`), and their $j = 1$ refinements
    $\mathcal{O}_u(n; r, 1)$ (`Nat.Partition.divPartExactCount`) and $\mathcal{D}_u(n; r, 1)$
    (`Nat.Partition.repeatedPartExactVal`).
  - Section 1 (Theorem 1.1) and Section 3: explicit Glaisher-based bijection
    `Nat.Partition.divPartExactCountEquiv`, refined Franklin identity
    `Nat.Partition.card_divPartExactCount_eq_card_repeatedPartExactVal`, $j = 1$ corollary
    `Nat.Partition.card_divPartFinset_one_eq_card_repeatedPartFinset_one`, and general Franklin
    identity `Nat.Partition.card_divPartFinset_eq_card_repeatedPartFinset` for all $r \ge 2$ and
    $j \in \mathbb{N}$.
  - Section 1 (`[Andrews]`): Andrews's Beck-type companion identity
    `Nat.Partition.andrews_beck_identity` and `Nat.Partition.andrews_beck_identity_nat`.
- **`Papers/arxiv-2204.00105/PerimeterBeck.lean`**:
  - Section 1 & Section 2: fixed-perimeter sets $\mathcal{G}(M)$, $\mathcal{H}(M)$,
    $\mathcal{G}_1(M)$, $\mathcal{H}_1(M)$ and totals $g(M)$, $h(M)$, $g_1(M)$, $h_1(M)$; bivariate
    $q$-binomial generating series `Nat.Partition.powerSeries_bivariate_withPerimeterSize_eq`;
    Fu--Tang's explicit border-bit bijection `Nat.Partition.fuTangEquiv`; Straub's Fibonacci theorem
    (Theorem 1.3: `Nat.Partition.card_distinctWithPerimeter_eq_fib`,
    `Nat.Partition.card_oddWithPerimeter_eq_fib`).
  - Section 5 (Theorem 1.6, Corollary 1.7, Corollary 1.8): combinatorial second-order recurrences
    for $g(M)$, $h(M)$, $g_1(M)$, and $h_1(M)$ (`M ≥ 2`), Fibonacci convolution formulas, and the
    Beck-type fixed-perimeter companion identity `Nat.Partition.sumOddWithPerimeterParts_sub_eq_card_not_one`
    via `Nat.Partition.oddExceptOneEvenWithOneEquiv`.
- **`Papers/arxiv-2204.00105/PerimeterGenerating.lean`**:
  - Section 4 (Theorem 1.4, Equations (1)–(2), Corollary 1.5, Remark): closed-form binomial sum
    identities and rational formal power-series identities over any commutative ring `R` (in both
    cleared-denominator and `PowerSeries.invOfUnit ((1 - X - X ^ 2) ^ 2) 1` forms) for $g$, $h$,
    $g_1$, $h_1$, first differences of $g_1$ and $h_1$, $g - h$, and Fibonacci series.
  - Section 6 (Theorem 6.1): signed-index identity
    `Nat.Partition.sumOddWithPerimeterParts_sub_eq_sum_partIndex`, binomial formula, nonnegativity
    `Nat.Partition.sum_partIndex_oddWithPerimeter_nonneg`, $M = 4$ example, $r = 2$ specialization
    bridges, and joint intended-domain witnesses.
- **`Papers/arxiv-2204.00105/ModularPerimeter.lean`**:
  - Section 7 (Theorems 7.1, 7.2, and 7.3): fixed-perimeter $r$-regular
    (`Nat.Partition.regularWithPerimeter`), $r$-multiplicity-restricted
    (`Nat.Partition.countRestrictedWithPerimeter`), and residue-restricted
    (`Nat.Partition.modEqWithPerimeter`) partition sets; strict failure of the fixed-perimeter
    Glaisher analogue for all $r \ge 3$ at $M = r + 1$; rational formal power series over arbitrary
    commutative rings for $h_r(M)$, $g_r(M)$, and $g_r^{(d)}(M)$; 4-point formalization notes disproof at $d = 1$
    (`Nat.Partition.not_forall_card_modEqWithPerimeter_eq_pred`) and sharp repaired shift theorem
    for $2 \le d < r$ (`Nat.Partition.card_modEqWithPerimeter_eq_pred`) plus $d = 0$ companion
    (`Nat.Partition.card_modEqWithPerimeter_zero_eq_pred`); and $r = 2$ Euler specialization.
