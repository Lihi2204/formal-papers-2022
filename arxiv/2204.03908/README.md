# Formalization of `arXiv:2204.03908v3`: Second-Order Differential Equation with Indefinite and Repulsive Singularities

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record verified statement discrepancies between the compiled LaTeX source `indefinite-repulsive-2022-4-27.tex` (`arXiv:2204.03908v3`, submitted 2022-04-08, revised 2022-04-29, `DOI: 10.1007/s40840-023-01497-z`) and our Lean 4 formalization under `Papers.arxiv_2204_03908`, together with compiling witnesses and counterexamples.

### 1. Integrand in the Chu–Fan–Torres Weight `ς₁` (`arXiv:2204.03908v3`, Section 2, line 159)

- **Source text**: Preceding Lemma 2.2 (citing Chu, Fan, and Torres, *J. Math. Anal. Appl.* 388 (2012), Corollary 2.6), line 159 defines
  $$\varsigma(p)(t) = \exp\!\left(\int_0^t p(s)\,ds\right), \qquad \varsigma_1(p)(t) = \varsigma(p)(\omega)\int_0^t p(s)\,ds + \int_t^\omega \varsigma(p)(s)\,ds.$$
- **Note**: In Chu–Fan–Torres (2012), the first integrand in $\varsigma_1(p)(t)$ is $\varsigma(p)(s)$ rather than $p(s)$: $\varsigma_1(p)(t) = \varsigma(p)(\omega)\int_0^t \varsigma(p)(s)\,ds + \int_t^\omega \varsigma(p)(s)\,ds$.
- **Lean formalization & counterexample**:
  - `ODE.periodicWeightWindow` (`PaperLib/Analysis/ODE/PeriodicGreen/Positivity.lean`) uses the Chu–Fan–Torres integrand $\varsigma(p)(s)$, under which `ODE.isPositivePeriodicGreen_of_chuFanTorres` holds under standard Lean axioms.
  - `Papers.arxiv_2204_03908.corruptedWeightWindow` and `Papers.arxiv_2204_03908.exists_counterexample_corruptedWeightWindow` (`Papers/arxiv_2204_03908/Corollaries.lean`) prove that for $\omega = 1$, $p \equiv 2$, and $l \equiv -1$, the printed integral inequalities hold ($\int_0^1 l(s)\varsigma(p)(s)\varsigma_1^{\mathrm{printed}}(-p)(s)\,ds = (1 + e^{-2})/4 \ge 0$ and Lyapunov product $0 \le 4$), yet `ODE.IsPositivePeriodicGreen` fails because $u \equiv -1$ solves $u'' + 2u' - u = 1$.

### 2. Boundedness of the Outer Open Set `Λ₂` in `Lemma 3.1` (`arXiv:2204.03908v3`, Section 3, lines 218–230)

- **Source text**: `Lemma 3.1` (citing O'Regan, 1997) assumes that $\Lambda_1, \Lambda_2$ are open subsets of a Banach space $X$ with $0 \in \Lambda_1$ and $\overline{\Lambda}_1 \subset \Lambda_2$, and concludes that a continuous, completely continuous operator $\mathcal{T} : K \cap (\overline{\Lambda}_2 \setminus \Lambda_1) \to K$ satisfying $(i)$ and $(ii)$ has a fixed point in $K \cap (\overline{\Lambda}_2 \setminus \Lambda_1)$, omitting the standard Guo–Lakshmikantham hypothesis that $\Lambda_2$ is bounded.
- **Note**: Without boundedness of $\Lambda_2$, the boundary $\partial \Lambda_2$ can be empty (making condition $(i)$ vacuous) and fixed-point-free translations exist. In Theorems 3.1–3.3 of the paper, $\Lambda_1 = B_r(0)$ and $\Lambda_2 = B_R(0)$ are open balls, so boundedness holds automatically in every application.
- **Lean formalization & counterexample**:
  - `FixedPoint.exists_fixedPoint_coneShell_of_ray_of_isCompletelyContinuousOn` (and `FixedPoint.exists_fixedPoint_coneShell_of_ray` in `PaperLib/Analysis/FixedPoint/ConeDegree.lean`) prove the full Banach-space cone-shell theorem via local homology degree under `Bornology.IsBounded Λ₂`, specializing to balls via `FixedPoint.exists_fixedPoint_coneAnnulus_of_ray_norm_le_of_isCompletelyContinuousOn`.
  - `FixedPoint.exists_counterexample_coneShell_without_isBounded` (`PaperLib/Analysis/FixedPoint/ConeDegree.lean`) shows that omitting `Bornology.IsBounded Λ₂` breaks Lemma 3.1 even on $X = \mathbb{R}$ with $K = [0, \infty)$, $\Lambda_1 = (-1, 1)$, $\Lambda_2 = \mathbb{R}$, $T(y) = y + 1$, and $y_0 = 1$: every stated hypothesis holds while $T$ has no fixed point.

### 3. Quantifier Scope for `(r, R)` and Case I Inner Radius (`arXiv:2204.03908v3`, `Theorem 3.1`, `Theorem 3.2`, `Theorem 3.3`, `Corollary 3.3`)

- **Source text**:
  - `Theorem 3.1` (line 238), `Theorem 3.2` (line 372), and `Theorem 3.3` (line 411) quantify `∃ R > r > 0` *before* `(H₁)`–`(H₄)` and Case I ($b_* + c_* \ge 0$), even though $R$ never appears in `(H₁)`–`(H₄)` and neither $r$ nor $R$ appears in $b_* + c_* \ge 0$. In the proofs, $R > r$ is chosen sufficiently large via `(H₂)` (and in Case I, $r > 0$ is chosen sufficiently small in `(3.7)`).
  - `Corollary 3.3` (lines 489–494) writes "equation (2.3)" instead of inequality `(2.3)` ($\xi < \pi/\omega$), leaves $r$ and $R$ unquantified in `r ≤ ‖y‖ ≤ R`, omits the smallness requirement on $r$ in Case I and largeness requirement on $R$, and refers to `y(t)` as a solution of `(1.9)` rather than `(3.1)` (whereas $x(t) = y(t)^\alpha$ solves `(1.9)`).
- **Lean formalization & counterexample**:
  - `Papers/arxiv_2204_03908/MainTheorems.lean` provides both fixed-annulus versions (`theorem_3_1_of_outerBound`, `theorem_3_2_of_outerBound`, `theorem_3_3_case_one_of_bounds`, `theorem_3_3_case_two_of_outerBound`) and existential-radius versions (`theorem_3_1`, `theorem_3_2`, `theorem_3_3_case_one`, `theorem_3_3_case_two`, `theorem_3_3`), with corresponding undamped corollaries in `Papers/arxiv_2204_03908/Corollaries.lean`.
  - `Papers.arxiv_2204_03908.no_undampedSol_in_coneAnnulus_large_radius` (`Papers/arxiv_2204_03908/Corollaries.lean`) shows that for $\omega = 1$, $p \equiv 0$, $q \equiv 1/40$, $b \equiv 0$, $c \equiv 1$, $e \equiv 1$, $\rho_1 = \rho_2 = 3/2$, both $\xi < \pi/\omega$ and $b_* + c_* = 1 \ge 0$ hold, yet for $r = 10^8$ and every $R > r$, no $y \in K \cap (\overline{B}_R(0) \setminus B_r(0))$ yields a solution $x = y^{2/5}$ of `(1.9)`.

### 4. Sign of `b_*` in Conditions `(H₁)` and `(H₃)` (`arXiv:2204.03908v3`, `Theorem 3.1`, `Theorem 3.2`)

- **Source text**: Conditions `(H₁)` (line 240) and `(H₃)` (line 374) state $\frac{1}{\sigma}\left(-\frac{b_*}{e_*}\right)^{\frac{1}{1-\alpha}} \le r$.
- **Note**: Because $e_* > 0$ and $1/(1 - \alpha) = 1 + 1/\rho_1$ is generally non-integer, $(-b_* / e_*)^{1/(1-\alpha)}$ is only well-defined as a real fractional power when $b_* \le 0$. In inequality `(3.2)` of the proof, the lower bound is used solely to ensure $e_* (\sigma r)^{1-\alpha} + b_* \ge 0$, which holds automatically for every $r > 0$ whenever $b_* \ge 0$.
- **Lean formalization & witness**: `H1Condition` and `H3Condition` (`Papers/arxiv_2204_03908/MainTheorems.lean`) clamp the base via `max 0 (-periodicFunMin ω b / periodicFunMin ω e)`, agreeing verbatim with the source expression whenever $b_* \le 0$ (`h1Condition_of_nonpos`, `h3Condition_of_nonpos`). `h1Condition_pos_b_witness` verifies that `H1Condition` is inhabited when $b \equiv 1 > 0$.

### 5. Derivative Kernel Supremum in Example 4.1 (`arXiv:2204.03908v3`, lines 514–515, inherited by Examples 4.2–4.3)

- **Source text**: For $q(t) = 1/40$, $\rho_1 = 3/2$, $\alpha = 2/5$, $\xi = 1/4$, $\omega = 2\pi/3$ ($\xi\omega/2 = \pi/12$), lines 514–515 evaluate $G_* = \frac{2\sqrt{2+\sqrt{3}}}{\sqrt{2-\sqrt{3}}}$ and $G^* = \frac{4}{\sqrt{2-\sqrt{3}}}$, and then state
  $$\max_{0 \le s,t \le \omega}\left|\frac{\partial G(t,s)}{\partial t}\right| = \frac{\sqrt{2-\sqrt{3}}}{2}, \qquad \sigma = \frac{4\sqrt{2+\sqrt{3}}}{10-\sqrt{3}}, \qquad \delta = \frac{2-\sqrt{3}}{4\sqrt{2+\sqrt{3}}}.$$
- **Note**: Differentiating `(2.2)` gives
  $$\frac{\partial G(t,s)}{\partial t} = \begin{cases} -\dfrac{\sin\xi(t - s - \omega/2)}{2\sin(\xi\omega/2)}, & 0 \le s < t \le \omega, \\ -\dfrac{\sin\xi(t - s + \omega/2)}{2\sin(\xi\omega/2)}, & 0 \le t < s \le \omega. \end{cases}$$
  On $[0, \omega]^2 \setminus \{t = s\}$, $|t - s \mp \omega/2| \le \omega/2$ reaches its maximum $\omega/2$ on the diagonal limits $t \to s^\pm$ and at $(2\pi/3, 0)$ (where $\partial_t G(2\pi/3, 0) = -1/2$), whereas the paper evaluated $\sin(\xi\omega/2)$ rather than $\sin(\xi\omega/2) / (2\sin(\xi\omega/2)) = 1/2$. Indeed, for any nonresonant periodic Green's function, the unit jump across $t = s$ forces $\sup_{t \ne s} |\partial_t G(t,s)| \ge 1/2$ (`ODE.one_half_le_periodicGreenDtMax`). Consequently, the exact constants are
  $$M_G = \frac{1}{2}, \qquad \sigma = \frac{4\sqrt{2+\sqrt{3}}}{8+\sqrt{2-\sqrt{3}}}, \qquad \delta = \frac{2-\sqrt{3}}{4}.$$
- **Lean formalization & counterexample**:
  - `periodicGreenMin_example`, `periodicGreenMax_example`, `periodicGreenDtMax_example`, `periodicConeSigma_example`, and `periodicConeDelta_example` (`Papers/arxiv_2204_03908/Examples.lean`) prove these exact values.
  - `not_abs_periodicGreenDt_le_paper_val` proves both $\frac{\sqrt{2-\sqrt{3}}}{2} < M_G$ and $\neg \forall t, s \in [0, 2\pi/3],\, t \ne s \to |\partial_t G(t,s)| \le \frac{\sqrt{2-\sqrt{3}}}{2}$ (witnessed at $(2\pi/3, 0)$).
  - With the exact constants, `h2Condition_example`, `h1Condition_example`, `h3Condition_example`, and `h4Condition_example` unconditionally verify `(H₁)`–`(H₄)` at $r = 1$, yielding positive $2\pi/3$-periodic solutions in `example_4_1`, `example_4_2`, and `example_4_3`.

## Source & Attribution

- **Title**: *Second-order differential equation with indefinite and repulsive singularities*
- **Author(s)**: Xiaoxiao Cui, Yonghui Xia
- **Copyright**: Copyright © 2022 Xiaoxiao Cui, Yonghui Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.03908 (`arXiv:2204.03908v3`, source file `indefinite-repulsive-2022-4-27.tex`, submitted 2022-04-08, revised 2022-04-29); DOI: https://doi.org/10.1007/s40840-023-01497-z
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, background criteria, fixed-point theorems, main existence theorems, undamped corollaries, illustrative examples, and counterexamples in this formalization are completely proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

- **Reusable mathematical prerequisites (`PaperLib`)**:
  - `PaperLib.Analysis.FunctionalSpaces.PeriodicC1`: Banach space `FunctionalSpaces.PeriodicC1` with sum norm `‖u‖ = ‖u.toFun‖ + ‖u.derivFun‖`, periodic Arzelà–Ascoli compactness, period extrema (`periodicFunMin`, `periodicFunMax`), and the Harnack/derivative cone `posPeriodicCone`.
  - `PaperLib.Analysis.FixedPoint.ConeDegree`: `FixedPoint.IsCompletelyContinuousOn` and the Guo–Lakshmikantham / O'Regan cone shell fixed-point theorem (`exists_fixedPoint_coneShell_of_ray_of_isCompletelyContinuousOn` and `exists_fixedPoint_coneAnnulus_of_ray_norm_le_of_isCompletelyContinuousOn`, proving `Lemma 3.1`) via finite-dimensional local-degree excision and homotopy invariance.
  - `PaperLib.Analysis.ODE.PeriodicGreen.{Basic,Positivity,ConstantCoeff}`: Floquet nonresonance, canonical periodic Green's kernel `ODE.periodicGreen`, positivity criteria by first-order factorization (Lemma 2.1) and Chu–Fan–Torres (Lemma 2.2), and closed-form constant-coefficient undamped kernel extrema and cone constants (`0 < ξ < π / ω`, Lemma 2.3) with sharpness witnesses.
- **Paper formalization (`Papers.arxiv_2204_03908`)**:
  - [Equations.lean](Papers/arxiv_2204_03908/Equations.lean): singular ODE predicates `IsSol` (equation `(1.8)`) and `IsUndampedSol` (equation `(1.9)`), regularizing substitution `x = y ^ α` (`α = 1 / (ρ₁ + 1)`, equation `(3.1)`), exponent regimes `(i)`–`(iii)`, two-way equivalence `isSol_iff_isTransformedSol`, `PeriodicC1` ODE equivalence, uniform continuity of `rhsFun` on cone annuli, and constant-solution witnesses.
  - [OperatorProperties.lean](Papers/arxiv_2204_03908/OperatorProperties.lean): nonlinear Green operator `integralOp`, fixed-point soundness (`isSol_of_fixedPoint`), cone invariance, Arzelà–Ascoli complete continuity, condition `(H₂)` (`H2Condition`), outer sphere norm bound and asymptotic radius selection, inner sphere ray avoidance, combined cone-annulus existence (`exists_sol_of_coneAnnulus_bounds`), and unconditional damped Green kernel bounds (`isPositivePeriodicGreen_and_h2Condition_damped_half`).
  - [MainTheorems.lean](Papers/arxiv_2204_03908/MainTheorems.lean): conditions `(H₁)`, `(H₃)`, `(H₄)` (`H1Condition`, `H3Condition`, `H4Condition`), explicit outer/inner bounds, Theorems 3.1 (`theorem_3_1`), 3.2 (`theorem_3_2`), and 3.3 (`theorem_3_3`, Cases I and II), and unconditional damped existence witnesses (`theorem_3_1_witness`, `theorem_3_2_witness`, `theorem_3_3_witness`).
  - [Corollaries.lean](Papers/arxiv_2204_03908/Corollaries.lean): Corollaries 3.1–3.3 (`corollary_3_1`, `corollary_3_2`, `corollary_3_3`), the Cheng–Cui (2021) single-singularity specialization (`remark_chengCui2021_special_case`, Remark 3.1 / equation `(1.7)`, covering both `0 ≤ b_*` and `b_* < 0` with `(H₄)` at `c ≡ 0`), and compiling counterexamples (`exists_counterexample_corruptedWeightWindow`, `no_undampedSol_in_coneAnnulus_large_radius`).
  - [Examples.lean](Papers/arxiv_2204_03908/Examples.lean): exact period extrema (`b_* = -1`, `c_* = e^{-2}`, `e_* = 9`, `b̄⁺ = 2/3 + √3 / π`), exact Green kernel constants (`G_*`, `G^*`, `M_G = 1/2`, `σ`, `δ`), disproof of the printed derivative supremum in Example 4.1 (`not_abs_periodicGreenDt_le_paper_val`), unconditional verification of `(H₁)`–`(H₄)`, and existence of positive `2π/3`-periodic solutions in Examples 4.1–4.3 (`example_4_1`, `example_4_2`, `example_4_3`).

Five statement discrepancies in the compiled source text (detailed with compiling Lean counterexamples in `## Formalization Notes`) are handled explicitly by correcting the Chu–Fan–Torres weight integrand, adding the boundedness hypothesis on `Λ₂` in Lemma 3.1, repairing quantifier scopes, clamping `(-b_*/e_*)` for positive `b_*`, and evaluating Examples 4.1–4.3 with the exact derivative supremum `M_G = 1/2`.

## Build & Verification

```bash
lake build
```
