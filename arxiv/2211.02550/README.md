# Counting Permutations Where The Difference Between Entries Located $r$ Places Apart Can never be $s$ (`arXiv:2211.02550`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of George Spahn and Doron Zeilberger, *Counting Permutations Where The Difference Between Entries Located $r$ Places Apart Can never be $s$ (For any given positive integers $r$ and $s$)* (`arXiv:2211.02550`, dated December 5, 2022 in `main.tex`).

## Scope

All formalizations in `Papers.arxiv_2211_02550` and the companion library module `PaperLib.RingTheory.PowerSeries.BorelLaplaceUmbra` are proved strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero megatheorems.

- **Complete paper coverage**: Every mathematical definition, formula, recurrence, bijection, concrete example ($f_{3,5}$, $f_{3,7}$, $a_{4,4}(1..5)$), and both proofs of Riordan's recurrence in `main.tex` are formalized.
- **Unconditional P-recursiveness of $b_{1,s}(n)$**: The paper's "Semi-Rigorous Theorem" (`main.tex:394-399`) for $b_{1,s}(n)$ is proved rigorously for all $s \ge 1$ (`Papers.arxiv_2211_02550.b1s_isPRecursive`) by constructing the exact transfer-matrix rational kernel $K_s(x, z)$ (`robbinsKernel s`) and applying the general Borel–Laplace rationality theorem (`PowerSeries.isDFinite_borelLaplaceUmbra_of_rational`).
- **Open challenges (`main.tex:478-497`)**: Challenge 3 (holonomicity of $a_{r,s}(n)$ and $b_{r,s}(n)$ for all $r, s > 1$) is open in the paper and formalized as the predicate `Papers.arxiv_2211_02550.Challenge3Conjecture`. Challenges 1, 2, and 2' refer to externally conjectured recurrences (in [KK], OEIS A189281, and Matsuo–Kauers–Koutschan) not written explicitly in `main.tex`, and Maple links, timing figures, and OEIS tables are empirical notes rather than theorems.
- **Statement discrepancies and repairs**: Three minor statement issues in `main.tex` (Navarrete's corollary domain $n \le s$, the $i = 0$ empty inner sum in Robbins's double sum, and the undirected exemption index in the Matsuo Postscript) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Formalization Notes

All discrepancies listed below refer to the compiled plain-TeX source in `main.tex` (`arXiv:2211.02550`, dated December 5, 2022). Every mathematical repair and counterexample is verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Domain of Navarrete's Corollary (`main.tex:131-134`)

- **Source statement**: For $s \ge 1$ and $n \ge 2$,
  $$a_{1,s}(n) = (n - 1)\, a_{1,s}(n - 1) + (n - s - 1)\, a_{1,s}(n - 2).$$
- **Note**: When $2 \le n \le s$, there are no indices $i$ with $1 \le i \le n - 1$ satisfying $\pi_{i+1} - \pi_i = s$, so $a_{1,s}(k) = k!$ for all $0 \le k \le s$. Substituting $s = 2, n = 2$ gives $a_{1,2}(2) = 2$ on the left-hand side, whereas $(2 - 1)\, a_{1,2}(1) + (2 - 2 - 1)\, a_{1,2}(0) = 1 \cdot 1 + (-1) \cdot 1 = 0$ on the right-hand side.
- **Lean counterexample**: `Papers.arxiv_2211_02550.navarrete_corollary_counterexample` (`Navarrete.lean`).
- **Formalization**: The recurrence holds for all $s \ge 1$ and $n \ge s + 1$ (which coincides with $n \ge 2$ when $s = 1$), proved in `Papers.arxiv_2211_02550.navarrete_corollary_repaired` (`Navarrete.lean`).

### 2. The `i = 0` Summand in Robbins's Double Sum (`main.tex:151`)

- **Source statement**:
  $$b_{1,1}(n) = \sum_{i=0}^{n-1} (-1)^i (n - i)! \sum_{c=1}^{i} \binom{i - 1}{i - c} \binom{n - i}{c} 2^c.$$
- **Note**: Under the standard convention that an empty sum $\sum_{c=1}^0 (\cdots)$ equals $0$, the $i = 0$ term contributes $0$ rather than the zero-violation inclusion-exclusion term $n!$. Thus the literal sum evaluates to $0 \neq 1 = b_{1,1}(1)$ at $n = 1$ and $-22 \neq 2 = b_{1,1}(4)$ at $n = 4$ (off by $n!$).
- **Lean counterexamples**: `Papers.arxiv_2211_02550.robbins_literal_counterexample_one` and `Papers.arxiv_2211_02550.robbins_literal_counterexample_four` (`RobbinsKernel.lean`, evaluating `robbinsLiteralSum`).
- **Formalization**: Separating the $i = 0$ contribution $n!$,
  $$b_{1,1}(n) = n! + \sum_{i=1}^{n-1} (-1)^i (n - i)! \sum_{c=1}^{i} \binom{i - 1}{i - c} \binom{n - i}{c} 2^c$$
  holds for every $n \ge 1$, proved in `Papers.arxiv_2211_02550.robbins_formula` (`RobbinsKernel.lean`).

### 3. Value-Exemption Condition in the Undirected Matsuo Postscript (`main.tex:556-558`)

- **Source statement**: In the Postscript, the absolute-value analog of $R_{A,B}(n)$ is stated as counting permutations $\sigma \in S_n$ such that $|\sigma_{i+1} - \sigma_i| \neq 1$ except that $|\sigma_{i+1} - \sigma_i| = 1$ is allowed whenever $i \in A$ or $\sigma_i \in B$, for $n \ge \max(A \cup B)$ (applied to $b_{2,2}(n)$ with $A = B = \{\lfloor (n+1)/2 \rfloor\}$).
- **Note**: Under Matsuo's residue-class bijection $\varphi$, an adjacent value step $|\sigma_{i+1} - \sigma_i| = 1$ corresponds to $|\pi_{j+r} - \pi_j| = s$ unless either the position pair crosses a residue-class boundary ($i \in A$) or the value pair $\{\sigma_i, \sigma_{i+1}\} = \{v, v + 1\}$ crosses a residue-class boundary ($v \in B$). For rising pairs ($\sigma_{i+1} = \sigma_i + 1$) this is $\sigma_i \in B$, whereas for falling pairs ($\sigma_{i+1} = \sigma_i - 1$) the smaller value is $\sigma_{i+1}$, so the boundary test is $\min(\sigma_i, \sigma_{i+1}) \in B$ rather than $\sigma_i \in B$. For $n = 4$ and $A = B = \{2\}$, the literal $\sigma_i \in B$ condition counts $12$ permutations whereas $b_{2,2}(4) = 16$.
- **Lean counterexample**: `Papers.arxiv_2211_02550.matsuoAbsLiteral_counterexample` (`MatsuoBijection.lean`, using `countMatsuoAbsLiteral`).
- **Formalization**: Replacing $\sigma_i \in B$ by $\min(\sigma_i, \sigma_{i+1}) \in B$ (`AvoidsMatsuoAbsDiff` / `countMatsuoAbsAllowed`) yields exact equality $b_{r,s}(n) = R^{\mathrm{abs}}_{A_{n,r}, B_{n,s}}(n)$ for all $r, s \ge 1$ and $n \in \mathbb{N}$ (in particular $b_{2,2}(n) = R^{\mathrm{abs}}_{\{\lfloor(n+1)/2\rfloor\}, \{\lfloor(n+1)/2\rfloor\}}(n)$ for all $n$), proved in `Papers.arxiv_2211_02550.countAvoidAbsDiff_eq_countMatsuoAbsAllowed` and `Papers.arxiv_2211_02550.countAvoidAbsDiff_two_two_eq_matsuo` (`MatsuoBijection.lean`).

### 4. Minor Typographical Notes in `main.tex`

- **`main.tex:107, 111`**: The displayed definitions of $a_{r,s}(n)$ and $b_{r,s}(n)$ print $\pi_{i+r} - \pi_r$ in place of $\pi_{i+r} - \pi_i$ (the surrounding text at `main.tex:88, 178, 204` uses $\pi_{i+r} - \pi_i$).
- **`main.tex:272`**: In the worked example for $a_{2,3}(9)$, the input tiling lists $\{2\},\{4\},\{5\},\{8\}$ instead of $\{2\},\{4\},\{6\},\{8\}$ (printed correctly at `main.tex:209`).
- **`main.tex:294`**: The second bullet prints $\{1, 1+r, 1+2s\}$ in place of $\{1, 1+s, 1+2s\}$ (`main.tex:259`).
- **`main.tex:429`**: The proof of Proposition 1 introduces $f_i$ for "$1 \le i \le n$ that maps permutations $\pi$ of length $n$ to permutations of length $n + 1$" before correctly counting $n - 1$ choices of $i$ in the bijection proving $b(n) = (n - 1) a(n - 1)$.
- **`main.tex:447, 453`**: Line 447 defines $C(n)$ via position index $i = n - 1$, whereas Lemma 1 (`main.tex:451, 453`) uses the equal-cardinality value-pair variant (unique violation involving $\{n - 1, n\}$, reconciled via $\pi \mapsto \pi^{-1}$ in `countLastPosAbsViolation_eq_countLastPairAbsViolation`). Line 453 also prints $B(n) \setminus C(n)$ for $B(n - 1) \setminus C(n - 1)$ before stating $a(n) = (n - 2)a(n - 1) + b(n - 1) - c(n - 1)$.
- **`main.tex:473`**: The eliminated recurrence operator prints $[1 - (n + 1) + (n - 2)N^2 + (n - 5)N^3 - (n - 3)N^4]a = 0$, omitting the factor $N$ in $(n + 1)N$ (restored at `main.tex:475`).

## Source & Attribution

- **Title**: *Counting Permutations Where The Difference Between Entries Located $r$ Places Apart Can never be $s$ (For any given positive integers $r$ and $s$)*
- **Author(s)**: George Spahn, Doron Zeilberger
- **Copyright**: Copyright © 2022 George Spahn, Doron Zeilberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.02550 (`arXiv:2211.02550v3`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Paper Modules (`Papers.arxiv_2211_02550`)

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2211_02550.lean](Papers/arxiv_2211_02550/) | Root entry module re-exporting all 12 paper modules |
| [Defs.lean](Papers/arxiv_2211_02550/Defs.lean) | Core definitions (`countAvoidDiff`, `countAvoidAbsDiff`, `IsStepRTiling`, `tilingWeightPoly`, `tilingCoeff`, violation sets, Matsuo exemption counts, `IsPRecursiveNat`, `Challenge3Conjecture`) |
| [TilingArcs.lean](Papers/arxiv_2211_02550/TilingArcs.lean) | Step-`r` arithmetic-progression tile API and connected-component bijection `stepRTilingEquivArcSubset` |
| [TilingDP.lean](Papers/arxiv_2211_02550/TilingDP.lean) | Residue-class factorization of `f_{r,n}`, dynamic programming for `f_{1,n}`, `tilingWeightPoly_3_5`, `tilingWeightPoly_3_7`, and `tilingCoeff_one_mul_factorial` |
| [TilingFibers.lean](Papers/arxiv_2211_02550/TilingFibers.lean) | 1-based permutation bridge (`iccEquivFin`, `permNat`), `SizeMatching`, orientation classification (`abs_step_prog`), and reconstruction equivalence `permFromDataEquiv` |
| [TilingFormula.lean](Papers/arxiv_2211_02550/TilingFormula.lean) | Inclusion-exclusion tiling formulas (`countAvoidDiff_eq_sum_tilings`, `countAvoidAbsDiff_eq_sum_tilings`), `countAvoidAbsDiff_one_eq_sum_stepS`, and `countAvoidDiff_4_4_1`..`5` |
| [Navarrete.lean](Papers/arxiv_2211_02550/Navarrete.lean) | Navarrete's formula (`navarrete_formula`), counterexample at `s = 2, n = 2` (`navarrete_corollary_counterexample`), and repaired recurrence (`navarrete_corollary_repaired`) |
| [RobbinsKernel.lean](Papers/arxiv_2211_02550/RobbinsKernel.lean) | Robbins's double-sum formula (`robbins_formula`) and literal `i = 0` counterexamples; rational kernels `robbinsKernel s`, Borel–Laplace identity, real Laplace integral, and `b1s_isPRecursive` |
| [RobbinsAZ.lean](Papers/arxiv_2211_02550/RobbinsAZ.lean) | Explicit kernel `K_1(x, z)`, Almkvist–Zeilberger differential certificate (`robbinsK1_az_certificate`), inhomogeneous ODE (`robbins_b11_ode`), first proof of Riordan's recurrence (`robbins_riordan_recurrence`), and analytic integral verification (`integral_az_ode_K1`) |
| [Prop1Proof.lean](Papers/arxiv_2211_02550/Prop1Proof.lean) | Insertion/removal of the maximum (`insertMax`), expansion/collapse (`expandVal`, `collapsePerm`), and combinatorial proof of Proposition 1 (`prop1_a11_recurrence`) |
| [CombinatorialProofs.lean](Papers/arxiv_2211_02550/CombinatorialProofs.lean) | Inversion bijection for $C(n)$ (`countLastPosAbsViolation_eq_countLastPairAbsViolation`), `lemma1_abs_recurrence`, `lemma3_abs_recurrence`, and `lemma3_abs_recurrence_pos` |
| [Prop2Proof.lean](Papers/arxiv_2211_02550/Prop2Proof.lean) | 3-way collapse/expansion proof of `lemma2_abs_recurrence` and shift-operator elimination (`negShift`) yielding the second proof of Riordan's recurrence (`prop2_riordan_recurrence`) |
| [MatsuoBijection.lean](Papers/arxiv_2211_02550/MatsuoBijection.lean) | General and `r = s = 2` Matsuo bijections (`countAvoidDiff_eq_countMatsuoAllowed`, `countAvoidDiff_two_two_eq_matsuo`), repaired undirected bijection (`countAvoidAbsDiff_eq_countMatsuoAbsAllowed`, `countAvoidAbsDiff_two_two_eq_matsuo`), and literal counterexample (`matsuoAbsLiteral_counterexample`) |

### Reusable Library Module

- `PaperLib.RingTheory.PowerSeries.BorelLaplaceUmbra`: Polynomial and power-series Borel–Laplace umbral operator (`Polynomial.polyUmbra`, `PowerSeries.borelLaplaceUmbra`), formal integration by parts, real improper integral $\int_0^\infty p(z) e^{-z}\, dz = \mathcal{U}(p)$, inhomogeneous-ODE D-finiteness criterion (`PowerSeries.isDFinite_of_inhomogeneous_ode`), and `PowerSeries.isDFinite_borelLaplaceUmbra_of_rational`.

## Main Formalized Results

- **Navarrete (`main.tex:124-134`)**: `navarrete_formula`, `navarrete_corollary_counterexample`, `navarrete_corollary_repaired`.
- **Inclusion-Exclusion Tiling Formulas (`main.tex:188-336`)**: `stepRTilingEquivArcSubset`, `tilingWeightPoly_eq_prod_residue`, `tilingWeightPoly_3_5`, `tilingWeightPoly_3_7`, `countAvoidDiff_eq_sum_tilings`, `countAvoidAbsDiff_eq_sum_tilings`, `countAvoidDiff_4_4_1`..`countAvoidDiff_4_4_5`.
- **Robbins Formula, Rational Kernels, and Almkvist–Zeilberger Proof (`main.tex:143-152, 373-405`)**: `robbins_literal_counterexample_one`, `robbins_literal_counterexample_four`, `robbins_formula`, `coeff_robbinsKernel`, `borelLaplaceUmbra_robbinsKernel`, `integral_coeff_robbinsKernel`, `b1s_isPRecursive`, `robbinsKernel_one_eq`, `robbinsK1_az_certificate`, `robbins_b11_ode`, `robbins_riordan_recurrence`, `integral_az_ode_K1`.
- **Combinatorial Proofs of Proposition 1 and Proposition 2 (`main.tex:419-475`)**: `countAvoidDiff_one_one_recurrence_aux`, `countSingleUpViolation_eq`, `prop1_a11_recurrence`, `countLastPosAbsViolation_eq_countLastPairAbsViolation`, `lemma1_abs_recurrence`, `lemma2_abs_recurrence`, `lemma3_abs_recurrence`, `lemma3_abs_recurrence_pos`, `prop2_riordan_recurrence`.
- **Matsuo's Bijection (`main.tex:501-565`)**: `matsuoEquiv`, `matsuoBoundarySet_two_of_two_le`, `countAvoidDiff_eq_countMatsuoAllowed`, `countAvoidDiff_two_two_eq_matsuo`, `countAvoidAbsDiff_eq_countMatsuoAbsAllowed`, `countAvoidAbsDiff_two_two_eq_matsuo`, `matsuoAbsLiteral_counterexample`.
