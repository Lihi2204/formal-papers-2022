# Formalization of `arXiv:2212.11200`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrea Braides, *"A simplified counterexample to the integral representation of the relaxation of double integrals"* (`arXiv:2212.11200v1`, 2022; published in *Comptes Rendus. Mathématique*, 2024, DOI `10.5802/crmath.558`; compiled source `main.tex`).

All definitions, intermediate lemmas, characterization theorems, non-representability results, and coercive finite-integrand approximation theorems are formalized in full inside `namespace Papers.arxiv_2212_11200` and proved **under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)** with zero `sorry`. Two statement discrepancies identified in the source text are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Formalization Notes

The notes below record mathematical discrepancies identified while formalizing Andrea Braides, *"A simplified counterexample to the integral representation of the relaxation of double integrals"* (`arXiv:2212.11200v1`, 2022; *Comptes Rendus. Mathématique*, 2024, DOI `10.5802/crmath.558`; `main.tex`). Each entry records the compiled source location, a compiling counterexample under the paper's standing assumptions, and the amended statement proved in `Papers/arxiv_2212_11200/`.

### 1. Sign of the linear term in the recovery-sequence value

- **Source location**: `main.tex`, line 122 (`arXiv:2212.11200v1`).
- **Source statement**: For $u$ and $z$ satisfying Eq. (7), the text states that there exist $u_j \in \{z, z+1\}$ weakly converging to $u$ such that the value $2t^2 + 2t + 1$ is achieved with $t = \int_{(0,1)} u\,dx - z$.
- **Mathematical note**: Comparing with Eq. (8) ($t^2 + (t - 1)^2 = 2t^2 - 2t + 1$, line 112) and Eq. (10) (lines 125–128), the linear term has a sign slip (`+ 2t` in place of `- 2t`). Whenever $t \neq 0$, every sequence $u_j \in \{z, z+1\}$ converging weakly in $L^1(0,1)$ to $u$ has $F(u_j) \to 2t^2 - 2t + 1 \neq 2t^2 + 2t + 1$.
- **Compiling counterexample**: [`not_exists_recoverySeq_two_mul_sq_add_const_half`](Papers/arxiv_2212_11200/Recovery.lean) (via [`not_exists_recoverySeq_achieving_two_mul_sq_add`](Papers/arxiv_2212_11200/Recovery.lean)) proves that for the constant function $u = 1/2$ and $z = 0$ (where Eq. (7) holds with $t = 1/2$), no $\{0, 1\}$-valued sequence converging weakly in $L^1(0,1)$ to $u$ achieves limit $2t^2 + 2t + 1 = 5/2$.
- **Formalized statement**: [`exists_recoverySeq_achieving_two_mul_sq_sub`](Papers/arxiv_2212_11200/Recovery.lean) constructs `recoveryLp 1 u z` converging weakly in $L^1(0,1)$ (and in $L^p(0,1)$ for $1 \le p < \infty$ via [`tendsto_toWeakSpace_recoveryLp`](Papers/arxiv_2212_11200/Recovery.lean)) to $u$ and achieving energy $2t^2 - 2t + 1$.

### 2. Coercivity and lower semicontinuity needed for monotone finite-integrand approximation

- **Source location**: `main.tex`, lines 196–200 (`arXiv:2212.11200v1`).
- **Source statement**: The remark states that if $f_n$ is a sequence of (finite) functions increasingly converging to `braidesIntegrand` (Eq. (2)), then the weak lower-semicontinuous envelopes $\overline{F}_n$ converge to $\overline{F}$.
- **Mathematical note**: Monotone pointwise convergence $f_n \uparrow f$ alone is insufficient when the approximating integrands lack coercivity at infinity: if $f_n$ is bounded (for example, $f_n(z) = \min(f(z), n)$), sequences with vanishing-measure spikes to $n+1$ can weakly approximate functions outside the effective domain $\{\mathrm{ess\text{-}sup}\,u - \mathrm{ess\text{-}inf}\,u \le 1\}$ at bounded energy. Adding lower semicontinuity of each $f_n$ and a uniform superlinear coercivity bound $\Phi(|z|) \le f_{n_0}(z)$ (with $\Phi(t)/t \to +\infty$ as $t \to +\infty$) yields convergence $\overline{F}_n(u) \to \overline{F}(u)$ for every $u \in L^1(0,1)$.
- **Compiling counterexample**: [`not_tendsto_weakLscEnvelope_of_monotone_only`](Papers/arxiv_2212_11200/MonotoneTruncation.lean) and [`not_tendsto_weakSeqLscEnvelope_of_monotone_only`](Papers/arxiv_2212_11200/MonotoneTruncation.lean) construct the everywhere-finite monotone truncation [`boundedMonotoneApprox`](Papers/arxiv_2212_11200/MonotoneTruncation.lean) ($f_n(z) = \min(f(z), n)$) and the two-step function [`twoStepLp`](Papers/arxiv_2212_11200/MonotoneTruncation.lean) ($2 \cdot 1_{(0, 1/2]}$), proving that $\overline{F}_n(\mathrm{twoStepLp}) \le 3/2$ for every $n \ge 1$ whereas $\overline{F}(\mathrm{twoStepLp}) = +\infty$.
- **Amended theorems**: [`tendsto_weakLscEnvelope_of_monotone_lsc_coercive`](Papers/arxiv_2212_11200/Approximation.lean) and [`tendsto_weakSeqLscEnvelope_of_monotone_lsc_coercive`](Papers/arxiv_2212_11200/Approximation.lean) prove pointwise convergence of both topological and sequential weak-$L^1$ envelopes under lower semicontinuity and uniform superlinear coercivity; [`coerciveApprox`](Papers/arxiv_2212_11200/Approximation.lean), [`tendsto_weakLscEnvelope_coerciveApprox`](Papers/arxiv_2212_11200/Approximation.lean), and [`not_eventually_doubleIntegral_eq_coerciveApprox`](Papers/arxiv_2212_11200/Approximation.lean) realize this with an explicit continuous, quadratic-coercive, everywhere-finite sequence whose relaxations are eventually non-representable as double integrals.

## Source & Attribution

- **Title**: *A simplified counterexample to the integral representation of the relaxation of double integrals*
- **Author(s)**: Andrea Braides
- **Copyright**: Copyright © 2022, 2024 Andrea Braides (`arXiv:2212.11200v1`, 2022; *Comptes Rendus. Mathématique*, 2024; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.11200 (`arXiv:2212.11200v1`, submitted 2022-12-21); published in *Comptes Rendus. Mathématique* (2024), DOI: https://doi.org/10.5802/crmath.558
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Map

The root module [`Papers/arxiv_2212_11200.lean`](Papers/arxiv_2212_11200/) publicly re-exports the 11 leaf modules below:

| Module | Contents & Key Declarations |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2212_11200/Defs.lean) | Probability measure `unitLebesgue` on `unitIntervalOpen`, triple-well potential `braidesIntegrand`, double integral `doubleIntegral`, energy `braidesEnergy`, topological and sequential weak-$L^p$ lower-semicontinuous envelopes `weakLscEnvelope` / `weakSeqLscEnvelopeLp`. |
| [`Biconjugate.lean`](Papers/arxiv_2212_11200/Biconjugate.lean) | Guarded `EReal` essential extrema `essInfEReal` / `essSupEReal`, Fenchel biconjugate `braidesIntegrandBiconjugate`, oscillation functional `braidesLowerFunctional` ($F_0$), and finiteness domain `essSup - essInf ≤ 1` (`memLp_top_of_weakLscEnvelope_lt_top`). |
| [`LowerBound.lean`](Papers/arxiv_2212_11200/LowerBound.lean) | Two-value finite-energy structure (`exists_ae_mem_pair_of_braidesEnergy_lt_top`), `braidesConstraint`, characterization functional `braidesCharacFormula`, weak-$L^1$ lower bound `braidesCharacFormula_le_weakLscEnvelope`, and global lower bound `half_le_weakLscEnvelope_braidesEnergy` ($\ge 1/2$). |
| [`StepFunctions.lean`](Papers/arxiv_2212_11200/StepFunctions.lean) | Evaluation of integrals, essential extrema, and double integrals on constant functions (`Lp.const`) and indicator step functions (`stepIndicatorLp`). |
| [`Recovery.lean`](Papers/arxiv_2212_11200/Recovery.lean) | Cell-splitting recovery sequence `recoveryLp`, weak convergence in $L^p(0,1)$ for $1 \le p < \infty$ (`tendsto_toWeakSpace_recoveryLp`), repaired optimal energy `exists_recoverySeq_achieving_two_mul_sq_sub` ($2t^2 - 2t + 1$), and disproof `not_exists_recoverySeq_two_mul_sq_add_const_half` of the `+ 2t` sign slip. |
| [`Relaxation.lean`](Papers/arxiv_2212_11200/Relaxation.lean) | Exact relaxation theorems `weakLscEnvelope_braidesEnergy_eq` and `weakSeqLscEnvelopeLp_braidesEnergy_eq`, expanded and symmetric (`braidesCharacFormula_eq_w`, `weakLscEnvelope_braidesEnergy_eq_centered`) forms, non-weak-LSC proof `not_lowerSemicontinuous_weakSpace_braidesEnergy`, constant-function oscillating recovery (`exists_recoverySeq_osc_of_lpConst`), and two-valued self-recovery (`weakLscEnvelope_braidesEnergy_eq_self_of_ae_mem_pair`). |
| [`NonRepresentability.lean`](Papers/arxiv_2212_11200/NonRepresentability.lean) | Extreme oscillation formulas ($\mathrm{ess\text{-}sup}\,u - \mathrm{ess\text{-}inf}\,u \le 1/2$ giving $1/2$ and $\mathrm{ess\text{-}sup}\,u - \mathrm{ess\text{-}inf}\,u = 1$), symmetrization `symmIntegrand`, and non-representability of $\overline{F}$ (and $\overline{F}_{\mathrm{seq}}$, $L^p$ variants) as any double integral with codomain `ℝ≥0∞`, `ℝ` on the finite-energy domain, or `EReal`, without measurability or evenness hypotheses. |
| [`MonotoneTruncation.lean`](Papers/arxiv_2212_11200/MonotoneTruncation.lean) | Counterexample `boundedMonotoneApprox` ($f_n = \min(f, n)$) and `twoStepLp` proving `not_tendsto_weakLscEnvelope_of_monotone_only` and `not_tendsto_weakSeqLscEnvelope_of_monotone_only` when coercivity at infinity is absent. |
| [`ApproxCompactness.lean`](Papers/arxiv_2212_11200/ApproxCompactness.lean) | Dunford–Pettis weak-$L^1$ sublevel compactness and uniform pointwise lower bounds under monotone convergence, lower semicontinuity, and uniform superlinear coercivity. |
| [`ApproxPartition.lean`](Papers/arxiv_2212_11200/ApproxPartition.lean) | Three-way domain partition and asymptotic characterization upper bound `braidesCharacFormula_le_of_forall_weakLscEnvelope_lt`. |
| [`Approximation.lean`](Papers/arxiv_2212_11200/Approximation.lean) | Envelope convergence `tendsto_weakLscEnvelope_of_monotone_lsc_coercive` / `tendsto_weakSeqLscEnvelope_of_monotone_lsc_coercive`, continuous quadratic-coercive witness `coerciveApprox`, eventual non-representability `not_eventually_doubleIntegral_eq_coerciveApprox` (topological and sequential), and two-valued self-recovery witness `weakLscEnvelope_braidesEnergy_eq_self_stepIndicator_half`. |
