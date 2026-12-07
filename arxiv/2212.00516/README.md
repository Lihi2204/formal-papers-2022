# Formalization of `arXiv:2212.00516v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alain Lasjaunias, *"On A Family Of 2-Automatic Sequences Derived From Ultimately Periodic Sequences And Generating Algebraic Continued Fractions In F2((1/T))"* (`arXiv:2212.00516v1`, 2022-12-01).

## Formalization Notes

The notes below record statement discrepancies identified during the formalization of Alain Lasjaunias, *"On A Family Of 2-Automatic Sequences Derived From Ultimately Periodic Sequences And Generating Algebraic Continued Fractions In F2((1/T))"* (`arXiv:2212.00516v1`, `main.tex`), together with their compiling Lean 4 counterexamples and verified repairs in [`Papers/arxiv_2212_00516/ExamplesAndErrata.lean`](Papers/arxiv_2212_00516/ExamplesAndErrata.lean) and [`Papers/arxiv_2212_00516/MainTheorem.lean`](Papers/arxiv_2212_00516/MainTheorem.lean).

### 1. Center Index of the Word $W_n$ (`main.tex:36`)

- **Source statement (`arXiv:2212.00516v1`, `main.tex:36`)**:
  > *"Note that, for all $n \geq 1$, $W_n$ is a palindrome, centered in $\varepsilon_n$, of length $2^n-1$."*
- **Note**: With $W_0 = []$ and $W_{n+1} = W_n \,\varepsilon_n\, W_n$, the word $W_n$ ($n \ge 1$) is centered at $\varepsilon_{n-1}$ (at $0$-based index $2^{n-1} - 1$), not at $\varepsilon_n$. In particular, $W_1 = [\varepsilon_0]$ has center letter $\varepsilon_0$ rather than $\varepsilon_1$.
- **Compiling counterexample**: [`Papers.arxiv_2212_00516.erratum_wordSeq_center_L36`](Papers/arxiv_2212_00516/ExamplesAndErrata.lean#L1075-L1087) uses $\boldsymbol{\varepsilon} = (t, t+1)^\infty$ over $\mathbb{F}_2[t]$ (explicitly satisfying both ultimate periodicity of type $(0, 2)$ and the non-constant polynomial condition) and proves `(wordSeq ε 1)[0]? ≠ some (ε 1)`.
- **Verified repair**: [`Papers.arxiv_2212_00516.wordSeq_center`](Papers/arxiv_2212_00516/Sequence.lean#L97-L101) proves `(wordSeq ε n)[2 ^ (n - 1) - 1]? = some (ε (n - 1))` for every $n \ge 1$.

### 2. Unstated Nonsingularity Requirement in Cramer's Rule (`main.tex:126–129`)

- **Source statement (`arXiv:2212.00516v1`, `main.tex:126–129`)**: Applies Cramer's rule $\beta_j = \Delta(j, d)/\Delta(d)$ and derives `Eq(*)` unconditionally for every type-$(l, d)$ sequence ($d \ge 2$) of non-constant polynomials in $\mathbb{F}_2[t]$, without assuming $\Delta(d) \ne 0$.
- **Note**: Even when $\varepsilon_0, \dots, \varepsilon_{l+d-1} \in \mathbb{F}_2[t]$ are pairwise distinct non-constant polynomials, $\Delta(d) = \det M(d)$ can vanish identically, leaving $\Delta(j, d)/\Delta(d)$ undefined as written.
- **Compiling counterexample**: [`Papers.arxiv_2212_00516.erratum_cramer_singularity_L126`](Papers/arxiv_2212_00516/ExamplesAndErrata.lean#L1092-L1115) takes the type-$(0, 3)$ sequence `ex3Seq a b c` with pairwise distinct non-constant polynomials $a = t$, $b = (t + 1)^3$, $c = t^3(t + 1) \in \mathbb{F}_2[t]$ and proves `cramerDet (ex3Seq a b c) 0 3 = 0`.
- **Verified repair**:
  - [`Papers.arxiv_2212_00516.theorem_beta_eq_nonsingular`](Papers/arxiv_2212_00516/MainTheorem.lean#L808-L824) formalizes the Cramer representation `Eq(*)` explicitly under the additional hypothesis `cramerDet ε l d ≠ 0`.
  - [`Papers.arxiv_2212_00516.theorem_beta_eq`](Papers/arxiv_2212_00516/MainTheorem.lean#L1080-L1095) and [`Papers.arxiv_2212_00516.mainTheorem`](Papers/arxiv_2212_00516/MainTheorem.lean#L1101-L1178) establish the full conclusion of the Main Theorem ($\beta^{2^d} = A + \sum_{k < d} B_k \beta^{2^k}$ and $\deg_x P = 2^d$ over $\mathbb{F}_2(\boldsymbol{\varepsilon})$) unconditionally for all $l \ge 0, d \ge 1$: when $\Delta(d) = 0$, the proof extracts a nonzero left-kernel vector of $M(d)$ over $\mathbb{F}_2(\boldsymbol{\varepsilon})$ to eliminate $\beta_0, \dots, \beta_{d-1}$ and raises the resulting linear relation between $\beta^{2^k}$ ($k \le r < d$) to the $2^{d-r}$-th Frobenius power.
  - [`Papers.arxiv_2212_00516.erratum_cramer_singularity_repaired`](Papers/arxiv_2212_00516/ExamplesAndErrata.lean#L1120-L1133) instantiates `mainTheorem` directly on the singular witness above.

### 3. Example 3: $\Delta(1, 3)$ and $\delta_1$ Expressions (`main.tex:214, 224`)

- **Source statements (`arXiv:2212.00516v1`, `main.tex:214, 224`)**:
  - `main.tex:214` prints
    $$\Delta(1, 3) = (a + b)\beta^4 + (a^2 b + a c^2)\beta^2 + ab(a^2 + c^2)\beta + \delta_1,$$
    repeating the $\beta^4, \beta^2, \beta$ coefficients of $\Delta(0, 3)$ from `main.tex:208`.
  - `main.tex:224` prints
    $$\delta_1 = c b(a^2 + b^2) + (a^2 b + b^2 c) z_1 + (a + b) z_2,$$
    omitting the factor $z_0$ from the first term and writing $(a + b) z_2$ instead of $(b + c) z_2$.
- **Compiling counterexample**: [`Papers.arxiv_2212_00516.erratum_ex3_delta1_L214_L224`](Papers/arxiv_2212_00516/ExamplesAndErrata.lean#L1185-L1369) takes the nonsingular type-$(0, 3)$ witness $(a, b, c) = (t, t + 1, t^2)$ ($\Delta(3) \ne 0$, pairwise distinct non-constant polynomials in $\mathbb{F}_2[t]$) and proves both $\delta_1^{\mathrm{paper}} \ne \delta_1^{\mathrm{true}}$ and that `cramerColDet (ex3Seq a b c) 0 3 1 β` differs from the `main.tex:214` formula (whether paired with $\delta_1^{\mathrm{paper}}$ or $\delta_1^{\mathrm{true}}$).
- **Verified repair**: [`Papers.arxiv_2212_00516.cramerColDet_ex3_one_repaired`](Papers/arxiv_2212_00516/ExamplesAndErrata.lean#L775-L798) proves
  $$\Delta(1, 3) = (b + c)\beta^4 + (a^2 b + b^2 c)\beta^2 + b c(a^2 + b^2)\beta + \delta_1^{\mathrm{true}}, \qquad \delta_1^{\mathrm{true}} = b c(a^2 + b^2) z_0 + (a^2 b + b^2 c) z_1 + (b + c) z_2,$$
  which combines with $\Delta(0, 3)$ and $\Delta(2, 3)$ to give the exact `Eq(**)` coefficients in [`Papers.arxiv_2212_00516.ex3_eq_double_star`](Papers/arxiv_2212_00516/ExamplesAndErrata.lean#L901-L1065).

### 4. Example 3: $\delta_2$ and $\Delta(2, 3)$ Expressions (`main.tex:221, 225`)

- **Source statements (`arXiv:2212.00516v1`, `main.tex:221, 225`)**:
  - `main.tex:225` prints
    $$\delta_2 = a c(c^2 + b^2) + (c^2 a + b^2 c) z_1 + (b + c) z_2,$$
    omitting the factor $z_0$ from the first term and writing $(b + c) z_2$ instead of $(a + c) z_2$. Because `main.tex:221` defines $\Delta(2, 3) = (a + c)\beta^4 + (a c^2 + b^2 c)\beta^2 + a c(c^2 + b^2)\beta + \delta_2$ in terms of $\delta_2$, the printed $\Delta(2, 3)$ expression inherits this discrepancy.
- **Compiling counterexample**: [`Papers.arxiv_2212_00516.erratum_ex3_delta2_L221_L225`](Papers/arxiv_2212_00516/ExamplesAndErrata.lean#L1374-L1470) uses the same nonsingular witness $(a, b, c) = (t, t + 1, t^2)$ ($\Delta(3) \ne 0$, $b + c \ne a + c$) and proves $\delta_2^{\mathrm{paper}} \ne \delta_2^{\mathrm{true}}$ and that `cramerColDet (ex3Seq a b c) 0 3 2 β` differs from the `main.tex:221` formula with $\delta_2^{\mathrm{paper}}$.
- **Verified repair**: [`Papers.arxiv_2212_00516.cramerColDet_ex3_two_repaired`](Papers/arxiv_2212_00516/ExamplesAndErrata.lean#L802-L825) proves
  $$\Delta(2, 3) = (a + c)\beta^4 + (a c^2 + b^2 c)\beta^2 + a c(c^2 + b^2)\beta + \delta_2^{\mathrm{true}}, \qquad \delta_2^{\mathrm{true}} = a c(c^2 + b^2) z_0 + (c^2 a + b^2 c) z_1 + (a + c) z_2,$$
  which enters [`Papers.arxiv_2212_00516.ex3_eq_double_star`](Papers/arxiv_2212_00516/ExamplesAndErrata.lean#L901-L1065).

## Source & Attribution

- **Title**: *On A Family Of 2-Automatic Sequences Derived From Ultimately Periodic Sequences And Generating Algebraic Continued Fractions In F2((1/T))*
- **Author(s)**: Alain Lasjaunias
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2212.00516 (`arXiv:2212.00516v1`, 2022-12-01); arXiv math.NT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, theorems, worked examples, and formalization notes disproofs/repairs from `main.tex` (`arXiv:2212.00516v1`, lines 29–245) are formalized inside `namespace Papers.arxiv_2212_00516` unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero extra axioms, and zero conjectural hypotheses:

- **Combinatorics, $2$-automaticity, and convergents**: palindromic word construction $W_n$, derived $2$-adic sequence $\mathbf{s}(\boldsymbol{\varepsilon})$, type-$(l, d)$ characterization, unconditional $2$-automaticity via finite $2$-kernels, eventual periodicity ($2^l$) and all-base $p$-automaticity when $d = 1$, and Euler–Muir continuant proofs of the convergent recurrence $(R)$ and squaring weights $\varepsilon(n, i)$.
- **Main Theorem (`mainTheorem`, `theorem_beta_eq`)**: explicit algebraic relation $\beta^{2^d} = A + \sum_{k=0}^{d-1} B_k \beta^{2^k}$ over $\mathbb{F}_2(\boldsymbol{\varepsilon})$ and annihilating polynomial $P \in \mathbb{F}_2(\boldsymbol{\varepsilon})[x]$ of degree $2^d$ for $\alpha = CF(\mathbf{s}(\boldsymbol{\varepsilon}))$, covering $d = 1$, the nonsingular Cramer regime ($\Delta(d) \ne 0$), and the singular regime ($\Delta(d) = 0$) via left-kernel elimination and Frobenius squaring.
- **Unconditional resolution of the paper's Conjecture**: decomposition of the generating series $\gamma(\boldsymbol{\varepsilon}) = \sum_{n \ge 0} s_n t^{-n} \in K((1/t))$ into Frobenius powers of `baseSubseries`, yielding both an unconditional degree-$2^{d-1}$ algebraicity proof over $K(t)$ for any field $K$ of characteristic $2$ (`seriesGamma_algebraic_of_isTypeOf`) and the existential finite-field embedding statement (`conjecture_true_exists_galoisField`) from `main.tex:243`, alongside a direct proof of the Period-Doubling identity $\gamma^2 + t\gamma = t^2 / (t^2 + 1)$ (`seriesGamma_periodDoubling_eq`) and the Christol-theorem link (`powerSeries_isAlgebraic_via_christol`).
- **Worked Examples and Formalization notes**: full verification of Examples 1–3 (`Eq(*)` and `Eq(**)`, reading the un-superscripted `a^4b2c` at `main.tex:234` as $a^4 b^2 c$) plus compiling counterexamples and verified repairs for four statement discrepancies in `arXiv:2212.00516v1` (see `## Formalization Notes`).

## Module Map

| Module | Source lines (`main.tex`) | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2212_00516.lean`](Papers/arxiv_2212_00516/) | L19–245 | Root umbrella exporting all four paper modules |
| [`Papers/arxiv_2212_00516/Sequence.lean`](Papers/arxiv_2212_00516/Sequence.lean) | L29–96, L239–241 | `wordSeq`, `derivedSeq`, `IsTypeOf`, `derivedSeq_isAutomatic_two`, Case 1/2, $d = 1$ periodicity & $p$-automaticity, `uSeq`/`vSeq` recurrence `(R)`, `epsPow` |
| [`Papers/arxiv_2212_00516/MainTheorem.lean`](Papers/arxiv_2212_00516/MainTheorem.lean) | L56–133 | `coeffField`, `caseOne_isQuadratic`, `theorem_d_eq_one`, `eq_system_row`, `coeffMatrix`, Cramer & singular left-kernel elimination, `theorem_beta_eq`, `mainTheorem`, `mainTheorem_nonvacuous` |
| [`Papers/arxiv_2212_00516/AlgebraicSeries.lean`](Papers/arxiv_2212_00516/AlgebraicSeries.lean) | L239–244 | `seriesGamma`, `seriesGamma_rational_of_type_one`, `seriesGamma_periodDoubling_eq`, `baseSubseries_eval_poly_eq_zero`, `seriesGamma_decomp`, `seriesGamma_algebraic_of_isTypeOf`, `conjecture_true_exists_galoisField`, `powerSeries_isAlgebraic_via_christol` |
| [`Papers/arxiv_2212_00516/ExamplesAndErrata.lean`](Papers/arxiv_2212_00516/ExamplesAndErrata.lean) | L36, L59, L126–238 | Examples 1–3 (`ex1_*`, `caseTwo_deg4_poly`, `ex2_*`, `ex3_*`), plus disproofs & repairs (`erratum_wordSeq_center_L36`, `erratum_cramer_singularity_L126`, `erratum_cramer_singularity_repaired`, `erratum_ex3_delta1_L214_L224`, `erratum_ex3_delta2_L221_L225`) |

## Key Declarations

- [`Papers.arxiv_2212_00516.derivedSeq_isAutomatic_two`](Papers/arxiv_2212_00516/Sequence.lean): unconditional $2$-automaticity of $\mathbf{s}(\boldsymbol{\varepsilon})$ for every type-$(l, d)$ sequence.
- [`Papers.arxiv_2212_00516.uSeq_succ`](Papers/arxiv_2212_00516/Sequence.lean), [`Papers.arxiv_2212_00516.vSeq_succ`](Papers/arxiv_2212_00516/Sequence.lean): characteristic-$2$ continuant recurrence $(R)$.
- [`Papers.arxiv_2212_00516.theorem_beta_eq`](Papers/arxiv_2212_00516/MainTheorem.lean), [`Papers.arxiv_2212_00516.mainTheorem`](Papers/arxiv_2212_00516/MainTheorem.lean): main algebraicity theorem ($\deg_x(P) = 2^d$ and $\beta^{2^d} = A + \sum_{k < d} B_k \beta^{2^k}$) for all $l \ge 0$, $d \ge 1$.
- [`Papers.arxiv_2212_00516.conjecture_true_exists_galoisField`](Papers/arxiv_2212_00516/AlgebraicSeries.lean): unconditional proof of the paper's degree-$2^{d-1}$ algebraicity conjecture for $\gamma(\boldsymbol{\varepsilon}) \in \mathbb{F}_q((1/t))$.
- [`Papers.arxiv_2212_00516.seriesGamma_periodDoubling_eq`](Papers/arxiv_2212_00516/AlgebraicSeries.lean): exact period-doubling generating series identity $\gamma^2 + t\gamma = t^2 / (t^2 + 1)$.

## Shared Dependencies

- **Continued fractions & Laurent series**: `PaperLib.RingTheory.LaurentSeries.ContinuedFraction`, `PaperLib.RingTheory.LaurentSeries.PeriodicContinuedFraction`, `PaperLib.Algebra.ContinuedFractions.Continuant`, `TauCeti.RingTheory.LaurentSeries.Convergence`.
- **Automatic sequences & Christol's theorem**: `PaperLib.Computability.AutomaticSequence.PeriodDoubling`, `TauCeti.Computability.AutomaticSequence.{Kernel,Cobham}`, `TauCeti.RingTheory.PowerSeries.Christol`.
- **Polynomials, rational functions & finite fields (`Mathlib`)**: `Polynomial`, `RatFunc`, `LaurentSeries`, `GaloisField`, `IntermediateField`, `Matrix.cramer`, `padicValNat`.
