# Semilinear Elliptic Problems in $\mathbb{R}^N$: Potential and Nonlinearity Interplay

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Elves Alves de Barros e Silva and Sergio H. Monari Soares, *"Semilinear elliptic problems in $\mathbb{R}^N$: the interplay between the potential and the nonlinear term"* (`arXiv:2212.13300v2`, 2022; updated 2024).

## Source & Attribution

- **Title**: *Semilinear elliptic problems in $\mathbb{R}^N$: the interplay between the potential and the nonlinear term*
- **Author(s)**: Elves Alves de Barros e Silva, Sergio H. Monari Soares
- **Copyright**: Copyright © 2022 Elves Alves de Barros e Silva, Sergio H. Monari Soares (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.13300 (`arXiv:2212.13300v2`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All paper declarations reside strictly inside `namespace Papers.arxiv_2212_13300`.
- **Coverage**: All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, and quantitative remarks in `main.tex` (`arXiv:2212.13300v2`, Sections 1--5) are formalized on canonical $D^{1,2}(\mathbb{R}^N)$ and weighted Sobolev spaces (`WeightedD12 N V`), including:
  - Positive and negative solutions under polynomial and exponential potential-nonlinearity interplay (Theorems 1.1, 1.2, 4.1, 4.2, and the Section 1 `±` remark).
  - Multiple pairs of nontrivial solutions and infinitely many pairs of nontrivial solutions, including non-coercive potentials with $\liminf_{\lvert x\rvert\to\infty} V(x) = \alpha$ (Theorem 1.3, Propositions 1.4 and 5.3, Theorem 5.4, Remark 5.5, and the Section 1 non-coercive potential construction).
  - Formalization notes are documented in [`## Formalization Notes`](#formalization-notes) and [`ErrataWitnesses.lean`](Papers/arxiv_2212_13300/ErrataWitnesses.lean), covering:
    - the minor typographical omission of exponent $2$ in Eq. (5.4),
    - the additive threshold $D_l$ in Proposition 5.2,
    - the uniform $(V_1)$ parameter and baseline-potential quantification in threshold statements, and
    - standard domain guards.
  - The cited finite-genus symmetric multiplicity theorem of Bartolo, Benci, and Fortunato (Theorem 5.1) is established from scratch under standard Lean axioms in [`PaperLib.Analysis.CalculusOfVariations.FiniteGenusMultiplicity`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/CalculusOfVariations/FiniteGenusMultiplicity.lean).

## Module Overview

### Supporting `PaperLib` Module

- [`PaperLib/Analysis/CalculusOfVariations/FiniteGenusMultiplicity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/CalculusOfVariations/FiniteGenusMultiplicity.lean): proves the Bartolo--Benci--Fortunato finite-genus symmetric multiplicity theorem (`bartoloBenciFortunato_multiplicity`, `bartoloBenciFortunato_multiplicity_of_isPalaisSmale`, `bartoloBenciFortunato_multiplicity_of_sphere_barrier`) and a 3-dimensional witness under standard Lean axioms.

### Paper Modules (`Papers/arxiv_2212_13300/`)

| Module | Mathematical Contents & Source Mapping |
| :--- | :--- |
| [`Hypotheses.lean`](Papers/arxiv_2212_13300/Hypotheses.lean) | Ambient `RN N`, sharp Sobolev constant `bestSobolevConst`, primitive `primitive`, potential conditions `(V12)`, `(V_1)`--`(V_2)`, normalized `(V_2)` (`SatisfiesV3`), `(V_3)` (`SatisfiesV4`), `(V_4)` (`SatisfiesV5`), `(V_5)`/`(V_6)` (`SatisfiesV6`), nonlinearity conditions `(f_1)`, `(\widehat{f_1})`, `(f_2)`--`(f_4)`, Carathéodory regularity, and `(g_1)`--`(g_2)`. |
| [`GrowthBounds.lean`](Papers/arxiv_2212_13300/GrowthBounds.lean) | Subcritical near-zero bounds, primitive power lower bounds (Eq. (2.12)), exponential decay estimates (Eq. (4.4)), and Ambrosetti--Rabinowitz lower bounds (Eq. (2.15)). |
| [`Penalization.lean`](Papers/arxiv_2212_13300/Penalization.lean) | One-sided and odd penalized nonlinearities `penG`, `penGOdd` with `k = 2\theta/(\theta - 2)`, primitives, `(g_1)`/`(g_2)` verification, and penalized Ambrosetti--Rabinowitz inequalities. |
| [`AdmissiblePotential.lean`](Papers/arxiv_2212_13300/AdmissiblePotential.lean) | Homogeneous Sobolev space `D12 N`, Euclidean Sobolev inequality, admissible potential structure `IsAdmissiblePot`, local `L^2` estimate (Eq. (2.1)), and negative-part control. |
| [`WeightedSpace.lean`](Papers/arxiv_2212_13300/WeightedSpace.lean) | Weighted Hilbert space `WeightedD12 N V hV` (`E`), equivalence `memWeightedD12_iff_integrable_pot_mul_sq` with $\int_{\mathbb{R}^N} V(x)u^2\,dx < \infty$, Hilbert coercivity (Eq. (2.3)), Sobolev embeddings, test-function inclusion `ofTestFunctionₗ`, and weak/local-$L^\sigma$/a.e. compactness (Eq. (2.17)). |
| [`Truncation.lean`](Papers/arxiv_2212_13300/Truncation.lean) | Lipschitz-$C^1$ chain rule in $D^{1,2}(\mathbb{R}^N)$ and `WeightedD12 N V`, shifted positive/negative parts $u^+$, $u^-$, and smooth-cutoff Moser test functions $w_m, v_m$ (Eq. (3.2)). |
| [`WeakSolutions.lean`](Papers/arxiv_2212_13300/WeakSolutions.lean) | Global $C^1 \cap D^{1,2}$ elements, exterior test approximation, weak vs. distributional solution compatibility (`IsWeakSol.isDistributionalSol`), and disjointly supported test families. |
| [`MoserEstimates.lean`](Papers/arxiv_2212_13300/MoserEstimates.lean) | Potential sign outside $B_R(0)$, weak solution symmetry, and uniform Moser $L^\infty$ iteration (Lemma 3.1, Remark 3.2). |
| [`Estimates.lean`](Papers/arxiv_2212_13300/Estimates.lean) | Global De Giorgi continuity, exterior `|x|^{2-N}` decay (Lemma 3.3), and strong positivity in $\mathbb{R}^N$. |
| [`PenalizedEnergy.lean`](Papers/arxiv_2212_13300/PenalizedEnergy.lean) | $C^1$ regularity of `penEnergy` and `penOddEnergy`, sphere barriers, Palais--Smale compactness (Lemma 2.2, Remark 2.3), and squared coercivity estimates (Corollary 2.4, Remark 2.5, sharp Eq. (5.4)). |
| [`Variational.lean`](Papers/arxiv_2212_13300/Variational.lean) | Mountain Pass geometry (Proposition 2.1, Remark 2.3), Theorem 5.1 (`even_functional_multiplicity`), Proposition 5.2 (`penOddEnergy_geometry`), and uniform existence/norm estimates (Eq. (5.4)). |
| [`PositiveSolutions.lean`](Papers/arxiv_2212_13300/PositiveSolutions.lean) | Positive and negative solution existence theorems: Theorems 1.1 (`exists_pos_solution_of_satisfiesV1_satisfiesV2`), 4.1 (`..._satisfiesV3`), 1.2 (`..._satisfiesV4`), 4.2 (`..._satisfiesV6`), and simultaneous `±` solutions (`exists_pos_and_neg_solutions_of_satisfiesV1_satisfiesV2`, `..._satisfiesV4`). |
| [`Multiplicity.lean`](Papers/arxiv_2212_13300/Multiplicity.lean) | Multiplicity and infinitely-many-solution theorems: Theorem 1.3 (`exists_multiplicity_of_satisfiesV1_satisfiesV2`), Propositions 1.4 (`exists_infinitely_many_solutions_of_satisfiesV5_limsup`) and 5.3 (`exists_seq_threshold_of_satisfiesV1With_satisfiesV5`, `exists_seq_threshold_of_satisfiesV5`), Theorem 5.4 (`..._satisfiesV4`), and Remark 5.5 (`exists_infinitely_many_solutions_exp_zero_S0`, `exists_infinitely_many_solutions_exp_general_S0`). |
| [`Witnesses.lean`](Papers/arxiv_2212_13300/Witnesses.lean) | Section 1 non-coercive potential construction (`exists_noncoercive_satisfiesV1_satisfiesV5_limsup`) and domain-authentic joint non-vacuity witnesses on `RN 3` across `S₀ = 0` and `S₀ > 0` regimes (`witness_prop5_3_and_S0_pos_infinite_sols`, `witness_rem5_5_general_S0_exp`, etc.). |
| [`ErrataWitnesses.lean`](Papers/arxiv_2212_13300/ErrataWitnesses.lean) | Concrete witnesses in `WeightedD12 3 V`: Proposition 5.2 disjoint-support additivity (`prop_5_2_disjoint_additivity_exceeds_max`) and Eq. (5.4) missing-square counterexample + sharp squared bound (`erratum_eq_5_4_missing_square_false`). |
| [`Papers/arxiv_2212_13300.lean`](Papers/arxiv_2212_13300/) | Root module re-exporting all 15 formalized modules. |

## Formalization Notes

All main results of `main.tex` (`arXiv:2212.13300v2`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The following minor clarifications align the printed prose with the formal Lean 4 statements:

1. **Eq. (5.4) critical-point norm estimate (`main.tex:1196-1197`, `arXiv:2212.13300v2`)**:
   - In the proof of Theorem 1.3 (`main.tex:1191-1199`), the norm estimate for critical points $u_i$ with $\beta \le \hat{J}(u_i) \le D_l$ is printed as $\|u_i\| \le K^{-1}(D_l + C\lvert B_R(0)\rvert)$ (a minor typographical omission of the exponent $2$ on $\|u_i\|$, which appears in Corollary 2.4 at `main.tex:609`, $\|u\|^2 \le K^{-1}[d + C\lvert B_R(0)\rvert]$).
   - For $N = 3$, $V(x) = (2/\max(\|x\|, 2))^2$, and $f_\lambda(x, s) = \lambda s^3$ with sufficiently large $\lambda$, $K^{-1}(D_1 + C\lvert B_2(0)\rvert) = O(\lambda^{-1})$ while every nontrivial critical point obeys $\|u_0\| \gtrsim \lambda^{-1/2}$; this counterexample (covering both $C = 0$ from Remark 2.5 and $C > 0$ from Eq. (2.15)) alongside the sharp squared bound is formalized under standard Lean axioms in [`Papers.arxiv_2212_13300.erratum_eq_5_4_missing_square_false`](Papers/arxiv_2212_13300/ErrataWitnesses.lean).
   - The sharp squared estimate $\|u_i\|^2 \le K^{-1}(D_l + C\lvert B_R(0)\rvert)$ holds for every critical point of $\hat{J}$ with $\hat{J}(u_i) \le D_l$ and drives all downstream multiplicity results ([`norm_sq_le_of_fderiv_penOddEnergy_eq_zero`](Papers/arxiv_2212_13300/PenalizedEnergy.lean), [`exists_uniform_penOdd_multiplicity`](Papers/arxiv_2212_13300/Variational.lean)).

2. **Proposition 5.2 additive bound $D_l$ (`main.tex:1172-1187`, `arXiv:2212.13300v2`)**:
   - In `arXiv:2212.13300v2` (`main.tex:1186`), the proof takes $D_l = \sum_{i=1}^l d_i$ (revising `v1`'s $\max\{d_i\}$). Because `penOddEnergy_geometry` quantifies over all $l \in \mathbb{N}$ (including $l = 0$) and enforces strict inequality $\hat{J}(u) < D_l$ with $D_l > 0$, [`Variational.lean`](Papers/arxiv_2212_13300/Variational.lean) sets $D_l = \bigl(\sum_{i=1}^l d_i\bigr) + 1$ (still independent of $R$ and exterior $V$).
   - [`Papers.arxiv_2212_13300.prop_5_2_disjoint_additivity_exceeds_max`](Papers/arxiv_2212_13300/ErrataWitnesses.lean) illustrates on $l = 2$ why disjoint-support additivity requires the additive sum in place of `v1`'s maximum while verifying the strict additive bound on $W_2$.

3. **Uniform `(V_1)` parameter and baseline-potential quantification in threshold statements**:
   - In Theorems 1.1--1.3, 4.1--4.2, 5.4, Proposition 5.3, and the general-$S_0$ case of Remark 5.5, the threshold constants (`Λ^*`, `\widetilde{\Lambda}^*`, `μ^*`, `Λ^*_{j,l}`, `μ^*_{j,l}`) depend only on the interior `(V_1)` data (`(x_0, r_0, V_\infty, \alpha, \omega)`, or the baseline restriction `V_0` on `B_{r_{\mathrm{in}}}(0)` with `r_{\mathrm{in}} < R` / `r_{\mathrm{in}} < R_j`, reflecting `main.tex:288-290` that `R_j > r_0 + |x_0|`) and not on exterior values of `V`.
   - Accordingly, each theorem is stated both in uniform-family form (`SatisfiesV1With`) and in baseline-potential form (agreeing with `V_0` on `B_{r_{\mathrm{in}}}(0)` and nonnegative outside), quantifying `V` and the exterior decay parameters strictly *inside* the existential quantifiers for the thresholds. In [`Witnesses.lean`](Papers/arxiv_2212_13300/Witnesses.lean), `witness_prop5_3_and_S0_pos_infinite_sols` and `witness_rem5_5_general_S0_exp` instantiate `exists_seq_threshold_of_satisfiesV5` and `exists_infinitely_many_solutions_exp_general_S0` directly before constructing the exterior staircase potential `V`.

4. **Standard domain guards**:
   - **`s ≠ 0` in `(f_3)` (`SatisfiesF3`, [`Hypotheses.lean`](Papers/arxiv_2212_13300/Hypotheses.lean))**: when $S_0 = 0$, the literal condition $s f(x,s) \ge \theta F(x,s) > 0$ fails at $s = 0$ because $F(x,0) = 0$; `SatisfiesF3` guards with `s ≠ 0` (matching the intended domain $|s| \ge S_0$, $s \neq 0$).
   - **`IsClosed (X₂ : Set X)` in Theorem 5.1 (`even_functional_multiplicity`, [`Variational.lean`](Papers/arxiv_2212_13300/Variational.lean))**: in Mathlib, `IsCompl X₁ X₂` is purely algebraic, whereas the Bartolo--Benci--Fortunato theorem assumes a topological direct sum $X = X_1 \oplus X_2$ in a Banach space (`hX₂_closed : IsClosed (X₂ : Set X)`).
   - **Joint continuity in `(\widehat{f_1})` (`SatisfiesF1Hat`, [`Hypotheses.lean`](Papers/arxiv_2212_13300/Hypotheses.lean))**: carries forward the standing continuity $f \in C(\mathbb{R}^N \times \mathbb{R}, \mathbb{R})$ introduced in `(f_1)` and used in Section 4 (`main.tex:1079`).

## Verification

```bash
lake build PaperLib.Analysis.CalculusOfVariations.FiniteGenusMultiplicity
lake exe runLinter --no-build PaperLib.Analysis.CalculusOfVariations.FiniteGenusMultiplicity
lake exe module-system Papers.arxiv_2212_13300 PaperLib.Analysis.CalculusOfVariations.FiniteGenusMultiplicity
```
