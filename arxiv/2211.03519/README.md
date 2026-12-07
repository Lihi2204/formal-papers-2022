# Unbounded Eigenfunctions in the Stability Problem for a Three-Layer Flow in Porous Media

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`,
with zero custom axioms or external assumptions) of:

> Gelu Paşa, *Unbounded eigenfunctions in the stability problem for a three-layer flow in porous
> media*, `arXiv:2211.03519` (`arXiv:2211.03519v1`, submitted 31 October 2022).

## Formalization Notes

The following six statement discrepancies were identified while formalizing Gelu Paşa,
*Unbounded eigenfunctions in the stability problem for a three-layer flow in porous media*
(`arXiv:2211.03519`, version `arXiv:2211.03519v1`). For each item, the Lean modules provide
counterexamples satisfying all standing physical assumptions of the paper ($0 < \mu_L < \mu < \mu_R$,
$a < b \le 0$, $U > 0$, $T_a > 0$, $T_b > 0$, $k > 0$) together with the sharp amended theorems.

---

### 1. Viscosity Normalization Between – and –

- **Source location**: `arXiv:2211.03519v1`, Section 2, equations ,
  , and  (`main.tex`, lines 217–235) and Section 3, equations
  – (`main.tex`, lines 266–280).
- **Note**: Equation  defines $E_a(k) = ((\mu - \mu_L) U k - T(a) k^3) / \mu$ and
  $E_b(k) = ((\mu_R - \mu) U k - T(b) k^3) / \mu$ already divided by $\mu$, whereas  and
   write $f_x^+(a, k) = [-k E_a(k) / \sigma(k) + \mu_L k / \mu] f(a, k)$ and
  $f_x^-(b, k) = [k E_b(k) / \sigma(k) - \mu_R k / \mu] f(b, k)$ without dividing the $E_a / \sigma$
  and $E_b / \sigma$ terms by $\mu$. Substituting $f(x, k) = A(k) e^{k x} + B(k) e^{-k x}$ and multiplying by $\mu / k$ yields coefficients $\mu_L \mp \mu - \mu E_a(k) /
  \sigma(k)$ and $\mu_R \pm \mu - \mu E_b(k) / \sigma(k)$, which coincide with –
  when $\mu = 1$ (or after replacing $\sigma$ by $\sigma / \mu$), but differ whenever $\mu \ne 1$.
- **Lean counterexample**: `Papers.arxiv_2211_03519.interfaceJump_not_unscaled_isAmplitudeSolution`
  (`StabilityProblem.lean`), on $(\mu_L, \mu, \mu_R, U, a, b, T_a, T_b, k, \sigma) =
  (1, 2, 3, 4, -2, -1, 1, 3, 1, 1)$ with $(A, B) = (0, 1)$.
- **Amended theorems**: `Papers.arxiv_2211_03519.isInterfaceJumpSolution_modalProfile_iff` and
  `Papers.arxiv_2211_03519.isInterfaceJumpSolution_modalProfile_iff_of_mu_eq_one`
  (`StabilityProblem.lean`).

---

### 2. Finite-Wavenumber Resonance Loci and Sign in Section 3, Remark 1

- **Source location**: `arXiv:2211.03519v1`, Section 3, Remark 1, equations 
  and  (`main.tex`, lines 300–355).
- **Note**: Equation  asserts that $c(k), d(k), g(k), h(k) \ne 0$ for all $k > 0$.
  In the elimination argument for $d(m) = 0$ (, lines 323–334), substituting
  $f(x, m) = B(m) e^{-m x}$ ($A(m) = 0$, $B(m) \ne 0$) into the downstream equation requires
  $h(m) = 0$, i.e. $E_b(m) / \sigma(m) = \mu_R - \mu$ and $E_a(m) / (\mu_L + \mu) = E_b(m) /
  (\mu_R - \mu)$, rather than $\mu_R + \mu$ as written in . Under the standing
  assumptions $0 < \mu_L < \mu < \mu_R$, $U > 0$, and $T_a, T_b > 0$, both cross-interface
  resonances $(\mu_R - \mu) E_a(m) = (\mu_L + \mu) E_b(m)$ ($d(m) = h(m) = 0$) and
  $(\mu_R + \mu) E_a(n) = (\mu_L - \mu) E_b(n)$ ($c(n) = g(n) = 0$) can occur independently at
  positive wavenumbers along valid global dispersion branches solving  for all $k > 0$.
- **Lean counterexamples**: `Papers.arxiv_2211_03519.resonanceGrowthRate_counterexample` (on
  $(1, 2, 3, 4, -2, -1, 1, 3)$ at $k = 1$, where $d(1) = h(1) = 0$ and $E_a(1) / (\mu_L + \mu) \ne
  E_b(1) / (\mu_R + \mu)$) and `Papers.arxiv_2211_03519.resonanceGrowthRateCG_counterexample` (on
  $(1, 2, 3, 4, -2, -1, 1, 19)$ at $k = 1$, where $c(1) = g(1) = 0$ while $(\mu_R - \mu) E_a(1) \ne
  (\mu_L + \mu) E_b(1)$) (`StabilityProblem.lean`).
- **Amended theorems**: `Papers.arxiv_2211_03519.coeffD_eq_zero_iff_coeffH_eq_zero`,
  `Papers.arxiv_2211_03519.resonance_of_coeffD_eq_zero`,
  `Papers.arxiv_2211_03519.coeffC_eq_zero_iff_coeffG_eq_zero`,
  `Papers.arxiv_2211_03519.resonance_of_coeffC_eq_zero`, and
  `Papers.arxiv_2211_03519.coeffs_ne_zero_of_nonresonant` (`StabilityProblem.lean`).

---

### 3. Surface-Tension Ratio Resonance in Section 3, Remark 2

- **Source location**: `arXiv:2211.03519v1`, Section 3, Remark 2, equations 
  and  (`main.tex`, lines 359–393).
- **Note**: Remark 2 derives the exact limits $\lim_{k \to \infty} c(k) = -2\mu$,
  $\lim_{k \to \infty} g(k) = \mu_R + \mu - (T_b / T_a)(\mu_L + \mu)$, and $\lim_{k \to \infty}
  h(k) = \mu_R - \mu - (T_b / T_a)(\mu_L + \mu)$ when $d(k) \to 0$ (and symmetrically when
  $g(k) \to 0$), and states that all three limits are nonzero. While $-2\mu \ne 0$ holds whenever
  $\mu \ne 0$ (and $\lim_{k \to \infty} c(k) < 0$ holds unconditionally when $g(k) \to 0$ under
  $0 \le \mu_L < \mu < \mu_R$ and $T_a, T_b > 0$), the limits of $g(k)$ and $h(k)$ under
  $d(k) \to 0$ vanish when $T_b / T_a = (\mu_R + \mu) / (\mu_L + \mu)$ or
  $T_b / T_a = (\mu_R - \mu) / (\mu_L + \mu)$, and the limit of $d(k)$ under $g(k) \to 0$ vanishes
  when $T_a / T_b = (\mu_L + \mu) / (\mu_R + \mu)$.
- **Lean counterexamples**: `Papers.arxiv_2211_03519.remark2_coeffG_zero_counterexample`,
  `Papers.arxiv_2211_03519.remark2_coeffH_zero_counterexample`, and
  `Papers.arxiv_2211_03519.remark2_coeffD_zero_counterexample` (`AsymptoticDispersion.lean`).
- **Amended theorems**: `Papers.arxiv_2211_03519.remark2_limits_ne_zero_of_tendsto_coeffD` and
  `Papers.arxiv_2211_03519.remark2_limits_ne_zero_of_tendsto_coeffG`
  (`AsymptoticDispersion.lean`).

---

### 4. High-Wavenumber Branch Continuity in Section 3, Proposition 1

- **Source location**: `arXiv:2211.03519v1`, Section 3, Proposition 1, equation
   (`main.tex`, lines 433–513).
- **Note**: Proposition 1 shows from  that $c(k)$ and $h(k)$ remain bounded as
  $k \to \infty$, hence $e^{2 k (a - b)} c(k) h(k) \to 0$ and $d(k) g(k) \to 0$, and concludes that
  either $d(k) \to 0$ or $g(k) \to 0$. Because  constrains $\sigma(k)$ pointwise at
  each $k$, whenever $(\mu_L + \mu) / T_a \ne (\mu_R + \mu) / T_b$ a growth-rate function $\sigma(k)$
  can alternate between the two quadratic roots `dispersionBranch1` and `dispersionBranch2` on
  successive wavenumber intervals so that $d(k) g(k) \to 0$ while neither $d(k) \to 0$ nor
  $g(k) \to 0$. Assuming continuity of $\sigma$ on $[K, \infty)$ for some $K \in \mathbb{R}$ (or
  $(\mu_L + \mu) / T_a = (\mu_R + \mu) / T_b$) prevents branch switching and yields
  $d(k) \to 0 \lor g(k) \to 0$.
- **Lean counterexample**: `Papers.arxiv_2211_03519.alternatingGrowthRate_counterexample`
  (`AsymptoticDispersion.lean`), on $(\mu_L, \mu, \mu_R, U, a, b, T_a, T_b) = (1, 2, 3, 1, -2, -1, 1, 2)$.
- **Amended theorems**: `Papers.arxiv_2211_03519.tendsto_coeffD_mul_coeffG`,
  `Papers.arxiv_2211_03519.tendsto_coeffD_and_coeffG_of_ratio_eq`, and
  `Papers.arxiv_2211_03519.tendsto_coeffD_or_coeffG_of_continuousOn` (`AsymptoticDispersion.lean`).

---

### 5. Surface-Tension Ratio Non-Degeneracy in Section 3, Proposition 2 (`Y(k)` and Cases i, iii)

- **Source location**: `arXiv:2211.03519v1`, Section 3, Proof of Proposition 2 (`main.tex`,
  lines 561–604).
- **Note**: Along a branch with $d(k) \to 0$, the proof of Proposition 2 defines
  $Y(k) = -g(k) / h(k)$, states from – that $Y(k)$ is bounded for large $k$,
  and concludes in Cases i and iii (for $a = -10$, $b = -1$, where $2 b - a = 8 > 0$) that constant
  or polynomial $A(k)$ forces $|B(k) e^{-k a}| \to \infty$. While the headline existence claim of
  Proposition 2, Case ii decay ($2 b - a < 0$, under $U > 0$), and bounded oscillatory
  non-convergence hold unconditionally without any surface-tension ratio restriction, two distinct
  intermediate claims in the proof depend on excluding a resonant surface-tension ratio from Item 3:
  1. **Boundedness of $Y(k)$**: If $T_b / T_a = (\mu_R - \mu) / (\mu_L + \mu)$, then $h(k) \to 0$
     while $g(k) \to 2\mu > 0$, so $|Y(k)| \to \infty$ rather than remaining bounded (though under
     $U > 0$, $|Y(k)| = O(k^2)$ grows only quadratically so Case ii still decays and Cases i and iii
     still diverge).
  2. **Blow-up in Cases i and iii**: If $T_b / T_a = (\mu_R + \mu) / (\mu_L + \mu)$ and
     $E_b(k) = (T_b / T_a) E_a(k)$, then $d(k)$ and $g(k)$ vanish at rate $O(e^{k (a - b)})$, so on
     $(a, b) = (-10, -1)$ with constant $A(k) = 1$ one has $|B(k) e^{-k a}| = O(e^{-k}) \to 0$ and
     $f(a, k) \to 0$ instead of diverging. Thus Cases i and iii require the single condition
     $T_b / T_a \ne (\mu_R + \mu) / (\mu_L + \mu)$.
- **Lean counterexamples**: `Papers.arxiv_2211_03519.coeffRatioY_unbounded_counterexample` (on
  $(1, 2, 5, 1, -2, -3 / 2, 1, 1)$) and
  `Papers.arxiv_2211_03519.constant_amplitude_degenerate_ratio_counterexample` (on
  $(1, 2, 4, 1, -10, -1, 1, 2)$) (`UnboundedEigenfunctions.lean`).
- **Amended theorems**: `Papers.arxiv_2211_03519.eventually_abs_coeffRatioY_bounded`,
  `Papers.arxiv_2211_03519.constant_amplitude_unbounded_of_pos`,
  `Papers.arxiv_2211_03519.polynomial_amplitude_unbounded_of_pos`, and unconditional
  `Papers.arxiv_2211_03519.constant_amplitude_tendsto_zero_of_neg`,
  `Papers.arxiv_2211_03519.exists_bounded_eigenfunction_not_tendsto`, and
  `Papers.arxiv_2211_03519.exists_unbounded_eigenfunction` (`UnboundedEigenfunctions.lean`).

---

### 6. Isolated Finite-Wavenumber Degeneracies in Section 3, Remark 4

- **Source location**: `arXiv:2211.03519v1`, Section 3, Remark 4 (`main.tex`, lines
  624–632).
- **Note**: Remark 4 fixes a wavenumber $k > 0$ with $b = 0$ ($b - a = L > 0$) and upstream
  normalization $A_L = e^{-k a} = e^{k L}$, using $B_L e^{-k a} = Y_L(k) e^{2 k L}$
  to conclude that the eigenfunction amplitude can grow exponentially in $L = b - a$. While this
  exponential width growth holds unconditionally for all sufficiently large fixed wavenumbers $k$
  under the standing assumptions $0 < \mu_L < \mu < \mu_R$, $U > 0$, and $T_a, T_b > 0$, at two
  isolated finite wavenumbers $k > 0$ every dispersion-branch solution with $A_L = e^{k L}$ remains
  uniformly bounded in $L$:
  1. When $E_a(k) = 0$ ($k \le \mathrm{branchThreshold}$), $d(k) = \mu_L + \mu$ is independent of
     $\sigma$, forcing $f_L(-L, k) = 2\mu / (\mu_L + \mu)$ identically for all $L > 0$.
  2. When $(\mu_R - \mu) E_a(k) = (\mu_L + \mu) E_b(k)$ at $k > \mathrm{branchThreshold}$, the
     $E_a(k) / (\mu_L + \mu)$ root satisfies $d(k) = h(k) = 0$ (admitting no solution with
     $A_L = e^{k L}$), and every dispersion root admitting an amplitude solution with $A_L = e^{k L}$
     can remain strictly bounded uniformly in $L$.
- **Lean counterexamples**: `Papers.arxiv_2211_03519.remark4_zero_edgeTermA_constant_counterexample`
  (on $(1, 2, 3, 1, 1, 2)$ at $k = 1$, where $f_L(-L, 1) = 4 / 3$) and
  `Papers.arxiv_2211_03519.remark4_resonant_coeffH_bounded_counterexample` (on
  $(1, 2, 5, 1, 10, 11)$ at $k = \sqrt{2} > \mathrm{branchThreshold}$, where $|f_L(-L, \sqrt{2})| < 1$
  for all $L > 0$) (`LayerThickness.lean`).
- **Amended theorems**: `Papers.arxiv_2211_03519.remark4_widthDispersionBranch_growth_in_width`
  and unconditional `Papers.arxiv_2211_03519.remark4_eventually_fixed_k_exponential_growth` and
  `Papers.arxiv_2211_03519.remark4_exists_fixed_k_exponential_growth` (`LayerThickness.lean`).

## Source & Attribution

- **Title**: *Unbounded eigenfunctions in the stability problem for a three-layer flow in porous media*
- **Author(s)**: Gelu Paşa
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2211.03519 (`arXiv:2211.03519`, formalized version `arXiv:2211.03519v1`); arXiv math.AP (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every differential equation, boundary condition, algebraic identity, remark, and proposition across
Sections 1–4 of `arXiv:2211.03519v1` is formalized under standard Lean axioms inside
`namespace Papers.arxiv_2211_03519` (with zero imported megatheorems or omitted sections, and
sharp amended hypotheses for six statement discrepancies documented in `## Formalization Notes`):

- **Linearized Hele-Shaw normal-mode boundary-value problem (Sections 1–2)**:
  Three Stokes fluids of constant effective viscosities $0 < \mu_L < \mu < \mu_R$ move with
  upstream velocity $U > 0$ across planar interfaces $x = a$ and $x = b$ ($a < b \le 0$) subject to
  surface tensions $T_a, T_b > 0$. Normal-mode velocity perturbations at wavenumber $k > 0$ and
  growth rate $\sigma(k)$ satisfy exponential far-field decay on $(-\infty, a]$ and $[b, \infty)$
  (`IsOuterDecayProfile`), the second-order ODE $f''(x) - k^2 f(x) = 0$ on $(a, b)$
  (`IsMiddleLayerODESolution`), and lateral derivative jump conditions at $a^+$ and $b^-$
  (`IsInterfaceJumpSolution`) governed by $E_a(k)$ (`edgeTermA`) and $E_b(k)$ (`edgeTermB`).
- **General solution and variable-coefficient stability system (Section 3, –)**:
  Every continuous solution of $f''(x) - k^2 f(x) = 0$ on $(a, b)$ is uniquely of the form
  $A e^{k x} + B e^{-k x}$ (`isMiddleLayerODESolution_iff_exists_exp`, `exp_combo_eq_on_Icc_iff`),
  extending via outer decay to `modalProfile`. The homogeneous $2 \times 2$ interface system
  `IsAmplitudeSolution` admits a nontrivial solution $(A, B) \ne (0, 0)$ if and only if
  `dispersionLHS = 0` (`exists_nontrivial_isAmplitudeSolution_iff`), and matches the lateral
  interface jump conditions on `modalProfile` after scaling the growth rate by $1 / \mu$
  (`isInterfaceJumpSolution_modalProfile_iff`).
- **High-wavenumber dispersion asymptotics (Section 3, Remark 2, Proposition 1, Remark 3)**:
  As $k \to \infty$, $E_b(k) / E_a(k) \to T_b / T_a$ (`tendsto_edgeTermB_div_edgeTermA`). Every
  solution of `dispersionLHS = 0` has eventually bounded coefficients $c(k), d(k), g(k), h(k)$ and
  satisfies $d(k) g(k) \to 0$ unconditionally (`tendsto_coeffD_mul_coeffG`), and any branch
  continuous on $[K, \infty)$ satisfies $d(k) \to 0 \lor g(k) \to 0$
  (`tendsto_coeffD_or_coeffG_of_continuousOn`). Solving the dispersion quadratic explicitly produces
  the two continuous real branches `dispersionBranch1` ($\sigma_1(k) \sim E_a(k) / (\mu_L + \mu)$)
  and `dispersionBranch2` ($\sigma_2(k) \sim E_b(k) / (\mu_R + \mu)$).
- **Unbounded eigenfunctions and intermediate-layer width dependence (Section 3, Proposition 2 &
  Remark 4; Section 4)**:
  Unbounded normal-mode eigenfunction families exist unconditionally for all $0 < \mu_L < \mu <
  \mu_R$, $U \in \mathbb{R}$, $a < b$, and $T_a, T_b > 0$ (`exists_unbounded_eigenfunction` and
  `exists_unbounded_interfaceJump_eigenfunction`), as do bounded oscillatory normal-mode families
  whose upstream trace $f(a, k)$ has no limit as $k \to \infty$
  (`exists_bounded_eigenfunction_not_tendsto`). Under the standing physical assumptions ($U > 0$),
  constant-amplitude decay when $2 b - a < 0$ (`constant_amplitude_tendsto_zero_of_neg`, including
  $(a, b) = (-2, -3 / 2)$) and fixed-wavenumber exponential blow-up in the intermediate-layer
  thickness $L = b - a$ at $b = 0$ for all sufficiently large $k$
  (`remark4_eventually_fixed_k_exponential_growth`) also hold unconditionally without any
  surface-tension ratio restriction, while constant-amplitude and nonzero polynomial-amplitude
  blow-up when $2 b - a > 0$ (including $(a, b) = (-10, -1)$) hold under the sharp non-degeneracy
  condition $T_b / T_a \ne (\mu_R + \mu) / (\mu_L + \mu)$ (`constant_amplitude_unbounded_of_pos`,
  `polynomial_amplitude_unbounded_of_pos`).

Six subtle statement discrepancies in `arXiv:2211.03519v1` are documented with compiling
standing-assumption-compliant counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`arXiv:2211.03519v1`) | Lean module | Main contents |
|:--- |:--- |:--- |
| Sections 1–2; Section 3 (–, Remark 1) | `Papers/arxiv_2211_03519/StabilityProblem.lean` | `edgeTermA`, `edgeTermB`, `IsOuterDecayProfile`, `modalProfile`, `IsMiddleLayerODESolution`, `isMiddleLayerODESolution_iff_exists_exp`, `IsInterfaceJumpSolution`, `IsAmplitudeSolution`, `dispersionLHS`, `exists_nontrivial_isAmplitudeSolution_iff`, `isInterfaceJumpSolution_modalProfile_iff`, `coeffs_ne_zero_of_nonresonant` |
| Section 3 (Remark 2, Proposition 1, Remark 3) | `Papers/arxiv_2211_03519/AsymptoticDispersion.lean` | `tendsto_edgeTermB_div_edgeTermA`, `remark2_limits_ne_zero_of_tendsto_coeffD`, `remark2_limits_ne_zero_of_tendsto_coeffG`, `eventually_coeffs_bounded`, `tendsto_coeffD_mul_coeffG`, `tendsto_coeffD_or_coeffG_of_continuousOn`, `dispersionBranch1`, `dispersionBranch2`, `tendsto_dispersionBranch1_ratio`, `tendsto_dispersionBranch2_ratio` |
| Section 3 (Proposition 2); Section 4 | `Papers/arxiv_2211_03519/UnboundedEigenfunctions.lean` | `coeffRatioY`, `tendsto_neg_two_mu_mul_exp_of_bounded`, `B_mul_exp_neg_eq_coeffRatioY`, `exists_unbounded_eigenfunction`, `exists_unbounded_interfaceJump_eigenfunction`, `constant_amplitude_unbounded_of_pos`, `constant_amplitude_tendsto_zero_of_neg`, `polynomial_amplitude_unbounded_of_pos`, `exists_bounded_eigenfunction_not_tendsto` |
| Section 3 (Remark 4) & Joint Benchmark | `Papers/arxiv_2211_03519/LayerThickness.lean` | `remark4_width_formula`, `widthDispersionBranch`, `remark4_widthDispersionBranch_growth_in_width`, `remark4_eventually_fixed_k_exponential_growth`, `remark4_exists_fixed_k_exponential_growth`, `intendedDomain_joint_benchmark` |
| Paper umbrella | `Papers/arxiv_2211_03519.lean` | Re-exports all modules above |
