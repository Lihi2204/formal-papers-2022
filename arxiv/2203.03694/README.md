# Multiscale Linearization of Nonautonomous Systems (`arXiv:2203.03694v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Lucas Backes and Davor Dragičević, *Multiscale linearization of nonautonomous systems* (`arXiv:2203.03694v1`, snapshot dated `2022-03-07`, DOI `10.1017/prm.2022.63`, source `main.tex`).

All definitions, theorems, counterexamples, and concrete witnesses live in `namespace Papers.arxiv_2203_03694` and are verified with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

**Upfront Scope and Source-Discrepancy Notice**:
- **Section 2**: Theorem 1, Palmer's discrete exponential-dichotomy specialization (Remark 2.4), and Example 2.1 (restoring the omitted homeomorphism hypothesis along $K^c$ refuted in `Papers.arxiv_2203_03694.exm2_missing_homeo_counterexample`) are proved completely.
- **Section 3**: Two parts of Theorem 2 (`main.tex:609–645`) and Example 3.1 (`main.tex:866–882`) do not hold verbatim under the paper's stated hypotheses when $K^c \neq \emptyset$ or $P^k(t)$ is only measurable: (i) without assuming a global nonlinear evolution family $U(t, s)$ (`IsHalfLineNonlinearEvol A f U`), Peano non-uniqueness along $K^c$ refutes existence of a boundedly deviating $\bar H$ (`Papers.arxiv_2203_03694.counterexample_barH_center_nonunique`, `Papers.arxiv_2203_03694.counterexample_barH_center_nonunique_classical`, and on Example 3.1's exact data `Papers.arxiv_2203_03694.exm3_witness_center_nonunique`); (ii) when $t \mapsto P^k(t)$ is only measurable, jump discontinuities prevent classical everywhere-differentiable solutions in Eq. (30) and Eq. (31) (`Papers.arxiv_2203_03694.counterexample_sde1_not_classical`, `Papers.arxiv_2203_03694.counterexample_sde2_not_classical`). Each claim is sharply repaired rather than axiomatized or dropped: forward quasi-conjugacy holds unconditionally (`continuous_multiscale_forward_quasi_conjugacy`), full quasi-conjugacy holds under `IsHalfLineNonlinearEvol A f U` (`continuous_multiscale_quasi_conjugacy`) with integral/a.e. solutions upgrading to classical solutions when `P k` is continuous on `[0, ∞)`, and the center-zero topological linearization holds unconditionally (`continuous_multiscale_linearization`). See `## Refuted Source Formulations and Sharp Repairs` and [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Multiscale linearization of nonautonomous systems*
- **Author(s)**: Lucas Backes, Davor Dragičević
- **Copyright**: Copyright © 2022 Lucas Backes, Davor Dragičević (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.03694 (`arXiv:2203.03694v1`); DOI: https://doi.org/10.1017/prm.2022.63; Cambridge University Press Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Source Formulations and Sharp Repairs

1. **Unconditional $\bar H$ in Theorem 2 (`main.tex:628–635`) and Example 3.1 (`main.tex:866–882`) when $K^c \neq \emptyset$**
   - **Refuting theorems**: `Papers.arxiv_2203_03694.counterexample_barH_center_nonunique`, `Papers.arxiv_2203_03694.counterexample_barH_center_nonunique_classical` (`Counterexamples.lean`), and `Papers.arxiv_2203_03694.exm3_witness_center_nonunique` (`Examples.lean`).
   - **Standing-hypothesis non-vacuity**: `Papers.arxiv_2203_03694.ce1_isContinuousMultiscale`, `Papers.arxiv_2203_03694.ce1_hasContinuousStandingAssumptions`, `Papers.arxiv_2203_03694.exm3_isContinuousMultiscale`, `Papers.arxiv_2203_03694.exm3_hasContinuousStandingAssumptions`, `Papers.arxiv_2203_03694.exm3_witness_nonlinear`, and `Papers.arxiv_2203_03694.ell2_continuous_multiscale_witness`.
   - **Scope / sharp repairs**: No conditional wrapper assuming a refuted statement is proved. Instead, `continuous_multiscale_forward_quasi_conjugacy` (`exm3_forward_quasi_conjugacy`) establishes $H$ unconditionally; `continuous_multiscale_quasi_conjugacy` (`exm3_quasi_conjugacy`) establishes both $H$ and $\bar H$ sharply under `IsHalfLineNonlinearEvol A f U`; and `continuous_multiscale_linearization` (`exm3_linearization_center_zero`) proves unconditional existence of $U, H, \bar H$ and full topological conjugacy when the center component vanishes (`Kc = ∅` or `∀ k ∈ Kc, P k t (f t x) = 0`).

2. **Classical everywhere-differentiable solutions in Eq. (30)–Eq. (31) (`main.tex:587, 624–631`) under measurable projections**
   - **Refuting theorems**: `Papers.arxiv_2203_03694.counterexample_sde1_not_classical` and `Papers.arxiv_2203_03694.counterexample_sde2_not_classical` (`Counterexamples.lean`).
   - **Standing-hypothesis non-vacuity**: `Papers.arxiv_2203_03694.ce2_isContinuousMultiscale` and `Papers.arxiv_2203_03694.ce2_hasContinuousStandingAssumptions`.
   - **Scope / sharp repairs**: `continuous_multiscale_forward_quasi_conjugacy` and `continuous_multiscale_quasi_conjugacy` yield Carathéodory integral solutions (`IsHalfLineForcedIntegralSol`) and a.e.-differentiability (`∀ᵐ t ∂(volume.restrict (Ici 0)), HasDerivAt ...`), upgrading automatically to classical everywhere-differentiable solutions (`IsHalfLineForcedSol`) when `ContinuousOn (P k) (Ici 0)` holds (and unconditionally in the center-zero theorem `continuous_multiscale_linearization`).

3. **Omitted homeomorphism hypothesis along $K^c$ in Example 2.1 (`main.tex:275–291`)**
   - **Refuting theorem**: `Papers.arxiv_2203_03694.exm2_missing_homeo_counterexample` (`Examples.lean`).
   - **Standing-hypothesis non-vacuity & repair**: `Papers.arxiv_2203_03694.exm2_isDiscreteMultiscale`, `Papers.arxiv_2203_03694.exm2_hasDiscreteStandingAssumptions`, `Papers.arxiv_2203_03694.exm2_linearization`, and `Papers.arxiv_2203_03694.exm2_witness_nonlinear`.

Additional minor indexing/typographic notes in `main.tex` are logged in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2203_03694/Discrete.lean`](Papers/arxiv_2203_03694/Discrete.lean): two-sided linear cocycle identities (`discreteEvolEquiv_succ_left`, `discreteEvolEquiv_succ_right`, `discreteEvolEquiv_comp`), homeomorphism cocycle `homeomorphCocycle`, discrete multiscale splitting `IsDiscreteMultiscale` (with idempotence and internal direct-sum decomposition), standing bounds `HasDiscreteStandingAssumptions`, Theorem 1 (`discrete_multiscale_linearization`), and Palmer's discrete theorem (`palmer_discrete_linearization`).
- [`Papers/arxiv_2203_03694/ContinuousEvol.lean`](Papers/arxiv_2203_03694/ContinuousEvol.lean): half-line linear propagator `halfLineLinearEvol` built from `PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator`, solution predicates (`IsHalfLineLinearSol`, `IsHalfLineForcedSol`, `IsHalfLineForcedIntegralSol`, `IsHalfLineForcedMildSol`, `IsHalfLineNonlinearSol`, `IsHalfLineNonlinearIntegralSol`, `IsHalfLineNonlinearEvol`), variation-of-constants equivalences, `IsContinuousMultiscale`, and `HasContinuousStandingAssumptions`.
- [`Papers/arxiv_2203_03694/NonlinearPropagator.lean`](Papers/arxiv_2203_03694/NonlinearPropagator.lean): global nonlinear evolution family construction `exists_isHalfLineNonlinearEvol_of_intervalIntegrable_lip` (via Bielecki norms and contraction mapping) and center-zero derivation `exists_intervalIntegrable_lip_of_center_zero`, `exists_isHalfLineNonlinearEvol_of_center_zero`.
- [`Papers/arxiv_2203_03694/Continuous.lean`](Papers/arxiv_2203_03694/Continuous.lean): continuous-time Green operators and `continuous_multiscale_forward_quasi_conjugacy`, `continuous_multiscale_quasi_conjugacy`, and `continuous_multiscale_linearization`.
- [`Papers/arxiv_2203_03694/Counterexamples.lean`](Papers/arxiv_2203_03694/Counterexamples.lean): genuine-carrier counterexamples `counterexample_barH_center_nonunique`, `counterexample_barH_center_nonunique_classical`, `counterexample_sde1_not_classical`, and `counterexample_sde2_not_classical`.
- [`Papers/arxiv_2203_03694/Examples.lean`](Papers/arxiv_2203_03694/Examples.lean): Examples 2.1 and 3.1 on `EuclideanSpace ℝ (Fin 5)` and infinite-dimensional Hilbert-space witnesses `ell2_discrete_multiscale_witness` and `ell2_continuous_multiscale_witness` on `lp (fun _ : ℕ ↦ ℝ) 2`.
- [Formalization Notes](#formalization-notes): detailed record of statement discrepancies, counterexamples, sharp repairs, and minor typographic corrections.

Canonical shared upstream carriers imported from `PaperLib`:
- `PaperLib.Dynamics.NonautonomousDichotomy.Discrete` (`Dynamics.discreteEvolEquiv`)
- `PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator` (`Dynamics.linearODEEvol`, `Dynamics.IsLinearODEEvol`, `Dynamics.IsWholeLineEvolutionFamily`, `Dynamics.IsHalfLineEvolutionFamily`)

## Formalization Notes

All compiled references below refer to `main.tex` (`arXiv:2203.03694v1`, snapshot dated `2022-03-07`, DOI `10.1017/prm.2022.63`). Counterexamples and sharp repairs are formalized in `Papers.arxiv_2203_03694` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 2 (`main.tex:609–645`) and Example 3.1 (`main.tex:866–882`): Non-Unique Center Flows and Nonlinear Evolution Family $U(t, s)$

- **Compiled source statement (`main.tex:572–581, 609–645, 751–796, 866–882`)**:
  Section 3 introduces $U(t, s) v = x(t)$ as the nonlinear evolution family corresponding to $x' = A(t)x + f(t, x)$ assuming only joint continuity of $f \colon [0, \infty) \times X \to X$ and continuity of $A \colon [0, \infty) \to \mathcal{B}(X)$ (`main.tex:572–581`). The proof of Theorem 2 (`main.tex:751–796`) defines $\bar h$ using $U(s, t)$ and invokes the cocycle identity $U(r, t) U(t, s) = U(r, s)$. However, when $K^c \neq \emptyset$, no Lipschitz or growth control is imposed on $f$ along $K^c$, so solutions to the initial-value problem Eq. (22) need not exist globally on $[0, \infty)$ or be unique, and no evolution family $U(t, s)$ need exist.
- **Disproofs under all standing and local source hypotheses**:
  1. `Papers.arxiv_2203_03694.counterexample_barH_center_nonunique` and `Papers.arxiv_2203_03694.counterexample_barH_center_nonunique_classical` (`Papers/arxiv_2203_03694/Counterexamples.lean`) exhibit continuous $A, f$ on `EuclideanSpace ℝ (Fin 2)` with $K^s = \emptyset$, $K^u = \{0\}$, $K^c = \{1\}$, $A(t)(x_1, x_2) = (x_1, 0)$, and a Peano-type nonlinearity $f$ satisfying all standing hypotheses (`ce1_isContinuousMultiscale`, `ce1_hasContinuousStandingAssumptions`, Eq. (28), Eq. (29), and Eq. (10)), for which **no** boundedly deviating $\bar H \colon [0, \infty) \times X \to X$ can send every classical solution $y$ of Eq. (22) to an integral or classical solution of Eq. (31).
  2. `Papers.arxiv_2203_03694.exm3_witness_center_nonunique` (`Papers/arxiv_2203_03694/Examples.lean`) establishes the same impossibility directly on the exact 5-dimensional data `(exm3A, exmKs, exmKu, exmKc, exm3P, exm3Lam, exm3Mu, exm3Nu)` of Example 3.1 (`main.tex:866–882`), proving that every explicit hypothesis stated in Example 3.1 holds for `exm3PeanoF` while no boundedly deviating $\bar H$ satisfies Eq. (31).
- **Sharp repairs**:
  1. Forward quasi-conjugacy (constructing $H$ satisfying Eq. (32), integral/a.e.-differentiable Eq. (30), and the variation-of-constants identity) requires no nonlinear evolution family and is proved unconditionally in `Papers.arxiv_2203_03694.continuous_multiscale_forward_quasi_conjugacy` (`Continuous.lean`) and `Papers.arxiv_2203_03694.exm3_forward_quasi_conjugacy` (`Examples.lean`).
  2. The full quasi-conjugacy ($H$, $\bar H$, Eq. (30), Eq. (31), Eq. (32)) is proved in `Papers.arxiv_2203_03694.continuous_multiscale_quasi_conjugacy` (`Continuous.lean`) and `Papers.arxiv_2203_03694.exm3_quasi_conjugacy` (`Examples.lean`) under the explicit hypothesis `IsHalfLineNonlinearEvol A f U` (making explicit the global nonlinear evolution family used on `main.tex:751–796`).
  3. In the center-zero case ($K^c = \emptyset$ or $P^k(t) f(t, \cdot) \equiv 0$ on $K^c$), global existence, uniqueness, cocycle property, and continuity of `U` are derived unconditionally from Eq. (25), Eq. (27), and Eq. (29) in `Papers.arxiv_2203_03694.exists_isHalfLineNonlinearEvol_of_center_zero` (`NonlinearPropagator.lean`), yielding unconditional topological linearization in `Papers.arxiv_2203_03694.continuous_multiscale_linearization` (`Continuous.lean`) and `Papers.arxiv_2203_03694.exm3_linearization_center_zero` (`Examples.lean`).

### 2. Theorem 2 (`main.tex:587, 624–631`): Measurable Projections vs. Everywhere-Differentiable Solutions

- **Compiled source statement (`main.tex:587, 624–631`)**:
  Section 3 assumes only that $t \mapsto P^k(t)$ is measurable (`main.tex:587`), while Eq. (30) and Eq. (31) (`main.tex:624–631`) assert that $t \mapsto H(t, x(t))$ and $t \mapsto \bar H(t, y(t))$ are classical solutions on $[0, \infty)$. When $t \mapsto P^k(t)$ has a jump discontinuity, the forcing term $\sum_{k} P^k(t) f(t, \cdot)$ is discontinuous in $t$, preventing everywhere differentiability on $[0, \infty)$ by Darboux's theorem.
- **Disproofs under all standing and local source hypotheses**:
  `Papers.arxiv_2203_03694.counterexample_sde1_not_classical` and `Papers.arxiv_2203_03694.counterexample_sde2_not_classical` (`Papers/arxiv_2203_03694/Counterexamples.lean`) exhibit `X = ℝ`, $A(t) = -\mathrm{id}$, $f(t, x) = 1$, $K^s = \{0\}$, $K^u = \emptyset$, $K^c = \{1\}$, and step projections $P^0(t) = \mathbf{1}_{[0, 1)}(t)\,\mathrm{id}$, $P^1(t) = \mathbf{1}_{[1, \infty)}(t)\,\mathrm{id}$ satisfying all standing hypotheses (`ce2_isContinuousMultiscale`, `ce2_hasContinuousStandingAssumptions`, Eq. (28), Eq. (29), Eq. (10)), yet **no** continuous map $H$ or $\bar H$ sends every classical linear/nonlinear solution to an everywhere-differentiable classical solution (`IsHalfLineForcedSol`) of Eq. (30) or Eq. (31).
- **Sharp repairs**:
  1. Under general measurable projections `IsContinuousMultiscale`, `continuous_multiscale_forward_quasi_conjugacy` and `continuous_multiscale_quasi_conjugacy` (`Continuous.lean`) prove that $t \mapsto H(t, x(t))$ and $t \mapsto \bar H(t, y(t))$ are integral / Carathéodory solutions (`IsHalfLineForcedIntegralSol`) and are differentiable almost everywhere (`∀ᵐ t ∂(volume.restrict (Ici 0)), HasDerivAt ...`), and also prove automatic upgrade to classical everywhere-differentiable solutions (`IsHalfLineForcedSol`) whenever `ContinuousOn (P k) (Ici 0)` holds (as in `exm3_forward_quasi_conjugacy` and `exm3_quasi_conjugacy`).
  2. When the center component vanishes (`continuous_multiscale_linearization`), Eq. (30) reduces to Eq. (22) (since $\sum_{k \in K^s \cup K^u} P^k(t) f(t, \cdot) = f(t, \cdot)$ is continuous) and Eq. (31) reduces to Eq. (23), so classical everywhere-differentiable solutions hold unconditionally even for discontinuous measurable $P^k(t)$.

### 3. Example 2.1 (`main.tex:275–291`): Omitted Homeomorphism Hypothesis Along $K^c$

- **Compiled source statement (`main.tex:275–291`)**:
  Example 2.1 specifies continuous $f_n \colon \mathbb{R}^5 \to \mathbb{R}^5$ with boundedness and Lipschitz hypotheses along $\{1, 2, 4, 5\} = K^s \cup K^u$ and states that Theorem 1 applies, omitting the Theorem 1 hypothesis (`main.tex:199`) that $A_n + f_n$ is a homeomorphism for every $n \in \mathbb{N}$ (which is unconstrained along $K^c = \{3\}$).
- **Disproof under all explicit hypotheses of Example 2.1**:
  `Papers.arxiv_2203_03694.exm2_missing_homeo_counterexample` (`Papers/arxiv_2203_03694/Examples.lean`) shows that the continuous center-supported perturbation `exm2BadF` satisfies all explicit hypotheses of Example 2.1 (Eq. (8), Eq. (9), plus standing assumptions `exm2_isDiscreteMultiscale` and `exm2_hasDiscreteStandingAssumptions`), yet $x \mapsto A_0 x + f_0(x)$ collapses the $K^c$-coordinate to $0$ and is not a homeomorphism.
- **Sharp repair**:
  `Papers.arxiv_2203_03694.exm2_linearization` (`Examples.lean`) restores the Theorem 1 homeomorphism hypothesis `∀ n, IsHomeomorph (fun x ↦ exm2A n x + f n x)`, inhabited by the nontrivial witness `Papers.arxiv_2203_03694.exm2_witness_nonlinear`.

### 4. Minor Indexing and Typographic Notes

1. `main.tex:207, 475`: writes $n \in \mathbb{N}$ instead of $n \ge 1$ where $f_{n-1}$ appears in Eq. (9) and in the center-zero hypothesis (matching `main.tex:203, 235`); formalized with `1 ≤ n`.
2. `main.tex:231`: $\bar\tau_n(x) = -\tau_n$ omits the argument `(x)` on the right-hand side (`barτ n x = -τ n x`).
3. `main.tex:430`: in the proof of Theorem 1, the backward branch of $\mathcal{F}(m, n)$ for $m < n$ is written $F_{m+1}^{-1} \circ \dots \circ F_n^{-1}$ instead of $F_m^{-1} \circ \dots \circ F_{n-1}^{-1}$ (matching Section 2.1 at `main.tex:147` and the cocycle step at `main.tex:445`); formalized accurately in `homeomorphCocycle`.
4. `main.tex:548–549, 556–557`: the Lipschitz estimate in the proof of $H_n \circ \bar H_n = \mathrm{Id}$ writes $\mu^k_{l-1}$ instead of $\mu^k_l$ (matching Eq. (9), Eq. (5), and Eq. (7)).
5. `main.tex:874`: Example 3.1 prints $\mu^k_n = \frac{1}{5} e^{-t}$ instead of $\mu^k(t) = \frac{1}{5} e^{-t}$.
