# Formalization of `arXiv:2205.03141`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Every formalization discrepancy and adjusted formulation hypothesis recorded while formalizing Krzysztof
Burdzy and Adam J. Ostaszewski, *Freezing in space-time: A functional equation linked with a PDE
system* (`arXiv:2205.03141`, `main.tex`), is documented below with
(1) exact source location, (2) mathematical counterexample, (3) compiling Lean 4 disproof
satisfying all remaining original hypotheses, and (4) sharp amended Lean theorem.

---

### 1. Proposition 2.1(v) and Remark 2.2(ii): Disjoint Adjacent Intervals and the Zero Solution

1. **Source location**: `main.tex`, Proposition 2.1(v) (line 185) and Remark 2.2(ii) (line 214).
2. **Counterexamples**:
   - Assuming only that $I \cup J$ is an interval (where $J = \varphi(I)$ and
     $\varphi(x) = x + F(x)$) does not imply that $\varphi$ is continuous on $I \cup J$ or strictly
     decreasing on $J$. For the global solution $F(x) = (-1)^{\lceil x \rceil - 1}$ and the
     globally maximal continuity interval $I = (0, 1]$, we have $J = \varphi(I) = (1, 2]$ and
     $I \cup J = (0, 2]$ is an interval, yet $\varphi$ jumps at $1$ (from $2$ to $0^+$) and is
     strictly increasing on $J$ ($\varphi(x) = x - 1$).
   - Even when $I \cap J \neq \emptyset$, the identically zero global solution $F \equiv 0$ on the
     globally maximal interval $I = \mathbb{R}$ has $J = \mathbb{R}$ and $\varphi = \mathrm{id}$,
     which is strictly increasing rather than strictly decreasing on $J$, and has every real number
     as a fixed point (counterexample to the uniqueness of $x_0$ and strict sign partition in Remark 2.2(ii)).
3. **Compiling Lean 4 disproofs** (`Papers/arxiv_2205_03141/Involution.lean`):
   - `Papers.arxiv_2205_03141.exists_counterexample_prop_m19_1_v_disjoint_union`
   - `Papers.arxiv_2205_03141.exists_counterexample_prop_m19_1_v_zero`
4. **Sharp amended theorems** (`Papers/arxiv_2205_03141/Involution.lean`):
   - `Papers.arxiv_2205_03141.SolvesFreezingEqOn.eq_zero_or_strictAntiOn_freezingAssocMap_of_inter_nonempty`
     (replacing "$I \cup J$ is an interval" with $(I \cap \varphi(I)) \neq \emptyset$ yields
     continuity on $I \cup J$ and the sharp dichotomy $F \equiv 0$ on $I \cup J$ or strictly
     decreasing $\varphi$).
   - `Papers.arxiv_2205_03141.SolvesFreezingEqOn.continuousOn_and_strictAntiOn_freezingAssocMap_of_inter_nonempty`
     (adding $\exists x \in I, F(x) \neq 0$ restores strict antitonicity on $I \cup J$ and $J$).
   - `Papers.arxiv_2205_03141.SolvesFreezingEqOn.existsUnique_zero_and_sign_of_inter_nonempty`
     (repaired Remark 2.2(ii)).

---

### 2. Proposition 2.5: Continuity Pasting on Disjoint Adjacent Intervals

1. **Source location**: `main.tex`, Proposition 2.5 (lines 225–232).
2. **Counterexample**: Continuity and strict monotonicity of an involution $\varphi$ on $I$
   sending $I \to J$ and $J \to I$ guarantee continuity of $F(x) = \varphi(x) - x$ on $I$ and on
   $J$ separately, and domain-invariant solvability on $I \cup J$, but do **not** guarantee
   continuity of $F$ on $I \cup J$. Taking $I = (0, 1]$, $J = (1, 2]$, $\varphi(x) = x + 1$ for
   $x \le 1$, and $\varphi(x) = x - 1$ for $x > 1$ satisfies every original hypothesis, yet
   $F(1) = 1$ while $\lim_{t \to 1^+} F(t) = -1$.
3. **Compiling Lean 4 disproof** (`Papers/arxiv_2205_03141/Involution.lean`):
   - `Papers.arxiv_2205_03141.exists_counterexample_prop_m19_3`
4. **Sharp amended theorems** (`Papers/arxiv_2205_03141/Involution.lean`):
   - `Papers.arxiv_2205_03141.isFreezingEqOn_freezingOfInvolution_and_continuousOn_parts`
     (unconditional separate continuity on $I$ and $J$ and domain-invariant solvability on
     $I \cup J$).
   - `Papers.arxiv_2205_03141.continuousOn_union_freezingOfInvolution_and_isFreezingEqOn`
     (restores continuity on $I \cup J$ under the sharp topological pasting condition
     $(I \cap J) \neq \emptyset \lor (\overline{I} \cap J = \emptyset \land I \cap \overline{J} = \emptyset)$).

---

### 3. Example 3.1: Continuity on $[x_1, x_2]$ for the Open-Interval Extension

1. **Source location**: `main.tex`, Example 3.1 (lines 297–304).
2. **Counterexample**: The literal statement assumes only that $\varphi \colon (x_1, x_2) \to \mathbb{R}$
   is strictly increasing (resp. decreasing) and sets $y_1 = \varphi(x_1)$, $y_2 = \varphi(x_2)$,
   without assuming continuity on $[x_1, x_2]$. For $x_1 = 0 < 1 = x_2$ and
   $\varphi(x) = x + 2$ ($x \le 0$), $\varphi(x) = x + 4$ ($x > 0$), $\varphi$ is continuous on
   $(0, 1)$ and strictly increasing on $[0, 1]$ with $(0, 1) \cap (2, 5) = \emptyset$, yet
   $\varphi((0, 1)) = (4, 5)$ misses $3 \in (2, 5) = (\varphi(0), \varphi(1))$, so $\varphi^{-1}$
   does not exist on $(2, 5)$ and the inverse extension fails to be an involution or freezing
   solution on $(0, 1) \cup (2, 5)$.
3. **Compiling Lean 4 disproof** (`Papers/arxiv_2205_03141/Examples.lean`):
   - `Papers.arxiv_2205_03141.exists_counterexample_example_3_1_without_continuousOn`
4. **Sharp amended theorems** (`Papers/arxiv_2205_03141/Examples.lean`):
   - `Papers.arxiv_2205_03141.isFreezingEqOn_openIntervalInvolutionExt_of_strictMonoOn`
     (adding `ContinuousOn φ (Set.Icc x₁ x₂)`).
   - `Papers.arxiv_2205_03141.isFreezingEqOn_openIntervalInvolutionExt_of_strictAntiOn`
     (adding `ContinuousOn φ (Set.Icc x₁ x₂)`).

---

### 4. Example 3.2: Value Bound $|\psi(x)| < 1$ vs. Derivative Bound $|\psi'(x)| < 1$

1. **Source location**: `main.tex`, Example 3.2 (line 311).
2. **Counterexample**: Line 311 writes $|\psi(x)| < 1$ on $(-d, d)$ instead of $|\psi'(x)| < 1$
   (as required to invoke Lemma 2.7). Taking $d = 1/4$ and
   $\psi(x) = \tfrac{1}{2}(1 - 16 x^2)$ gives a real-analytic even function with $\psi(1/4) = 0$
   and $|\psi(x)| < 1$ on $(-1/4, 1/4)$, yet $u \mapsto u + \psi(u)$ is not injective on
   $(-1/4, 1/4)$ (taking the value $1/2$ at both $u = 0$ and $u = 1/8$).
3. **Compiling Lean 4 disproof** (`Papers/arxiv_2205_03141/Examples.lean`):
   - `Papers.arxiv_2205_03141.exists_counterexample_example_m29_1_without_deriv_bound`
4. **Sharp amended theorems** (`Papers/arxiv_2205_03141/Examples.lean`):
   - `Papers.arxiv_2205_03141.isFreezingEqOn_and_analyticAt_zampieri_Ioo`
     (replacing $|\psi(x)| < 1$ by $|\psi'(x)| < 1$).
   - `Papers.arxiv_2205_03141.exists_nonAffine_analytic_isFreezingEqOn_Ioo`.

---

### 5. Example 3.7: Hyperbolic Base Signs for $\Delta > 0$ and $\Delta < 0$

1. **Source location**: `main.tex`, Example 3.7 (lines 386–390).
2. **Counterexamples**: For $G(x) = -2(a x^2 + b x + c)/(2 a x + b)$ with $a \neq 0$ and
   $\Delta = b^2 - 4ac \neq 0$, completing the square gives
   $G(x) = -\bigl((x + \tfrac{b}{2a}) - \tfrac{\Delta}{4a^2}(x + \tfrac{b}{2a})^{-1}\bigr)$.
   Thus $\Delta > 0$ reduces to the minus-sign hyperbolic base $F(x) = -(x - x^{-1})$ and
   $\Delta < 0$ reduces to the plus-sign base $F(x) = -(x + x^{-1})$, swapped relative to lines
   386–390:
   - At $(a, b, c) = (1, 0, -1)$ ($\Delta = 4 > 0$, $d = 1$), $G(1) = 0 \neq -2 = F_1^\times(1)$ for
     $F(x) = -(x + x^{-1})$.
   - At $(a, b, c) = (1, 0, 1)$ ($\Delta = -4 < 0$, $d = 1$), $G(1) = -2 \neq 0 = F_1^\times(1)$ for
     $F(x) = -(x - x^{-1})$.
3. **Compiling Lean 4 disproofs** (`Papers/arxiv_2205_03141/Examples.lean`):
   - `Papers.arxiv_2205_03141.not_quadraticFreezing_pos_discriminant_eq_add_inv`
   - `Papers.arxiv_2205_03141.not_quadraticFreezing_neg_discriminant_eq_sub_inv`
4. **Sharp amended theorems** (`Papers/arxiv_2205_03141/Examples.lean`):
   - `Papers.arxiv_2205_03141.quadraticFreezing_eq_of_discriminant_pos`
   - `Papers.arxiv_2205_03141.quadraticFreezing_eq_of_discriminant_neg`

---

### 6. Theorem 4.1 and Remark 4.2(vi): Nonnegativity $T \ge 0$ of the Freezing Time

1. **Source location**: `main.tex`, Theorem 4.1 (lines 398–413) and Remark 4.2(vi) (line 475).
2. **Counterexamples**: Every set $\{t \ge 0 : \sigma(x, t) = 0\}$ has infimum $\ge 0$, so
   $\inf\{t \ge 0 : \sigma(x, t) = 0\} = T(x)$ is impossible whenever $T$ takes a negative value.
   - Finite interval $[-1, 1]$: $a = 1$, $h(x) = x$, and $T(x) = -1 - \tfrac{1}{4} x^2$ satisfy
     every stated hypothesis of Theorem 4.1, yet $T(0) = -1 < 0$.
   - Full line $\mathbb{R}$: $h(x) = x$ and $T(x) = -1 - \tfrac{1}{2}\sqrt{x^2 + 1}$ satisfy every
     global hypothesis of Remark 4.2(vi), yet $T(0) = -3/2 < 0$.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2205_03141.not_exists_freezing_pde_solution_without_nonneg`
     (`Papers/arxiv_2205_03141/FreezingPDE.lean`)
   - `Papers.arxiv_2205_03141.not_exists_global_freezing_pde_solution_without_nonneg`
     (`Papers/arxiv_2205_03141/GlobalPDE.lean`)
4. **Sharp amended theorems**:
   - `Papers.arxiv_2205_03141.exists_freezing_pde_solution` (adding `0 ≤ T a`, which by evenness
     and strict antitonicity on $[0, a]$ is equivalent to $\forall x \in [-a, a], 0 \le T(x)$) and
     `Papers.arxiv_2205_03141.freezingStdDev_and_freezingMeanVel_spec`
     (`Papers/arxiv_2205_03141/FreezingPDE.lean`).
   - `Papers.arxiv_2205_03141.exists_global_freezing_pde_solution` (adding `∀ x, 0 ≤ T x`) and
     `Papers.arxiv_2205_03141.globalFreezingStdDev_and_globalFreezingMeanVel_spec`
     (`Papers/arxiv_2205_03141/GlobalPDE.lean`).

---

### 7. Example 4.4: Time Range $t \ge 0$ Cutoff for the Logarithmic Formula

1. **Source location**: `main.tex`, Example 4.4 (line 602).
2. **Counterexample**: Line 602 states that
   $\sigma(x, t) = \log(x - t + 2) + \log(-x - t + 2) + 4$ and
   $\mu(x, t) = \log(x - t + 2) - \log(-x - t + 2)$ hold for all $t \ge 0$ and $x \in [-a, a]$,
   omitting the freezing cutoff $t \le T(x)$. At $x = 0 \in [-a, a]$ and
   $t = 2 - \tfrac{1}{2} e^{-2} > T(0) = 2 - e^{-2} \ge 0$, both logarithmic arguments remain
   strictly positive ($\tfrac{1}{2} e^{-2} > 0$), yet
   $\log(0 - t + 2) + \log(-0 - t + 2) + 4 = -2 \log 2 < 0$, violating $\sigma \ge 0$ and
   disagreeing with the frozen value $\sigma(0, t) = 0$.
3. **Compiling Lean 4 disproof** (`Papers/arxiv_2205_03141/PDEExamples.lean`):
   - `Papers.arxiv_2205_03141.not_logWave_formulas_for_all_nonneg_t`
4. **Sharp amended theorem** (`Papers/arxiv_2205_03141/PDEExamples.lean`):
   - `Papers.arxiv_2205_03141.freezingStdDev_and_freezingMeanVel_logWave_eq` (restricting the
     logarithmic formulas to $t \le T(x)$, with $\sigma = 0$ and $\mu = h(x)$ for $t \ge T(x)$).

---

### 8. Example 4.5: Sign of $\mu(x, t)$ for $x < -t$ and $t \le 1$ Cutoff

1. **Source location**: `main.tex`, Example 4.5 (lines 631 and 641).
2. **Counterexamples**:
   - Line 641 states $\mu(x, t) = 2 t$ for $|x| > t$. With $f(z) = 1 - |z|$, for $x = -1/2 \in (-1, 1)$
     and $t = 1/4 \ge 0$ (where $|x| > t$), one has
     $f(x - t) - f(-x - t) = f(-3/4) - f(1/4) = 1/4 - 3/4 = -1/2 = -2 t \neq 2 t$. Moreover,
     $\partial_t(2t) = 2 \neq -2 = -\partial_x(2 + 2x) = -\partial_x \sigma$ on $x < -t$.
   - Line 631 states the formulas for all $t \ge 0$ without restricting $t \le 1 = T(x)$: at
     $x = 0$ and $t = 2$, $f(0 - 2) + f(-0 - 2) = 2 - 2 t = -2 < 0$.
3. **Compiling Lean 4 disproofs** (`Papers/arxiv_2205_03141/PDEExamples.lean`):
   - `Papers.arxiv_2205_03141.not_simultaneousMeanVel_two_mul_t_of_neg`
   - `Papers.arxiv_2205_03141.not_simultaneousStdDev_formula_for_all_nonneg_t`
4. **Sharp amended theorems** (`Papers/arxiv_2205_03141/PDEExamples.lean`):
   - `Papers.arxiv_2205_03141.simultaneousStdDev_and_simultaneousMeanVel_eq_wave` (with
     $0 \le t \le 1$, $\mu = 2 t$ for $x > t$, $\mu = -2 t$ for $x < -t$, $\mu = 2 x$ for
     $|x| \le t$).
   - `Papers.arxiv_2205_03141.simultaneousStdDev_and_simultaneousMeanVel_spec` (including freezing
     to $\sigma = 0$, $\mu = 2 x$ for $t \ge 1$ and direct PDE verification on all three open
     subregions).

---

### 9. Example 4.6: Terminal Profile $h(x) \equiv 1$ vs. $h(x) = x$

1. **Source location**: `main.tex`, Example 4.6 (line 657).
2. **Counterexample**: Line 657 writes $h(x) \equiv 1$, which is neither odd nor strictly
   increasing, would yield $f(z) = \tfrac{1}{2} h(g^{-1}(z)) \equiv \tfrac{1}{2}$ and hence
   $\sigma(x, T(x)) = 1 \neq 0$, and disagrees with every displayed formula in lines 694–737
   (in particular $\mu(0, 1/2) = 0 \neq 1$). Restoring $h(x) = x$ yields
   $f(z) = \tfrac{1}{2} g^{-1}(z)$ and reproduces every displayed coefficient in lines 679–738.
3. **Compiling Lean 4 disproof** (`Papers/arxiv_2205_03141/MixedFreezingPDE.lean`):
   - `Papers.arxiv_2205_03141.not_mixed_const_one_terminal_profile`
4. **Sharp amended theorems**:
   - `Papers.arxiv_2205_03141.mixedStdDev_and_mixedMeanVel_five_regions`
     (`Papers/arxiv_2205_03141/MixedFreezingPDE.lean`)
   - `Papers.arxiv_2205_03141.mixedStdDev_and_mixedMeanVel_zero_five_regions`
     (`Papers/arxiv_2205_03141/MixedFreezingPDE.lean`)
   - `Papers.arxiv_2205_03141.mixedStdDev_and_mixedMeanVel_spec`
     (`Papers/arxiv_2205_03141/MixedFreezingPDE.lean`)
   - `Papers.arxiv_2205_03141.mixedApproxT_hypotheses_and_uniform_convergence`
     (`Papers/arxiv_2205_03141/MixedFreezingApprox.lean`)

---

### 10. Section 6 Addenda (Line 847): Unguarded $+\infty$ Derivative Remark

1. **Source location**: `main.tex`, Section 6 (*Addenda*, line 847),
   asserting that Proposition 6.1's conclusion $\lim_{x \to +\infty} F'(x) = -1$ is unchanged if
   $\lim_{x \to w^+} F'(x) = +\infty$.
2. **Counterexample**: When $\lim_{x \to w^+} F'(x) = +\infty$, $\varphi(x) = x + F(x)$ is strictly
   increasing on $(w, \infty)$ and maps $(w, \infty)$ onto an interval $(-\infty, c)$ disjoint from
   $(w, \infty)$, so the involution identity $\varphi(\varphi(x)) = x$ imposes no derivative
   constraint on $\varphi$ as $x \to +\infty$. Defining
   $\varphi_0(x) = -1/x + \sum_{n=0}^{\infty} 2^{-n}(\arctan(2^n(x - n)) - \pi/2)$ on $(0, \infty)$
   and extending by $\varphi_0^{-1}$ on $\varphi_0((0, \infty))$ and $\mathrm{id}$ elsewhere yields
   a global solution $F(x) = \varphi(x) - x$ of $F(x + F(x)) = -F(x)$ on $\mathbb{R}$,
   differentiable on $(0, \infty)$, with $|F(x)| \to +\infty$ and $F'(x) \to +\infty$ as
   $x \to 0^+$, yet $F'(k) \ge 0$ for every $k \in \mathbb{N}$ (so $F'(x) \not\to -1$ as
   $x \to +\infty$).
3. **Compiling Lean 4 disproof** (`Papers/arxiv_2205_03141/Addenda.lean`):
   - `Papers.arxiv_2205_03141.exists_counterexample_addenda_deriv_atTop`
4. **Sharp amended theorem** (`Papers/arxiv_2205_03141/Addenda.lean`):
   - `Papers.arxiv_2205_03141.tendsto_deriv_atTop_neg_one_of_tendsto_deriv_atTop` (assuming
     existence of a finite asymptotic slope $\lim_{x \to +\infty} F'(x) = L$ forces $L = -1$,
     witnessed by `Papers.arxiv_2205_03141.witness_addenda_deriv_atTop`).

## Source & Attribution

- **Title**: *Freezing in space-time: A functional equation linked with a PDE system*
- **Author(s)**: Krzysztof Burdzy, Adam J. Ostaszewski
- **Copyright**: Copyright © 2023 Krzysztof Burdzy, Adam J. Ostaszewski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.03141 (`arXiv:2205.03141v2`); DOI: https://doi.org/10.1016/j.jmaa.2023.127018; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

**Namespace**: `namespace Papers.arxiv_2205_03141` (all paper modules live under `Papers/arxiv_2205_03141/`).
**Source TeX**: `main.tex` (`arXiv:2205.03141`).

---

## Shared Mathematical Prerequisites

Reusable real-analytic interval-involution theory (Aczél–Zampieri dichotomy, interval pasting,
fixed-point uniqueness, and Zampieri's rotated-graph construction) lives in:

- `PaperLib/Analysis/FunctionalEquation/IntervalInvolution.lean`

---

## Module Architecture & Source Correspondence

| Module (`Papers/arxiv_2205_03141/`) | Source (`main.tex`) | Contents |
|:--- |:--- |:--- |
| `Basic.lean` | §1 (Eqs. (1.1)–(1.2), L135–159), §2 Lemma 2.6 (L242–261) | `freezingAssocMap`, `freezingOfInvolution`, `SolvesFreezingEqOn`, `IsFreezingEqOn`, `IsFreezingEq`, Gołąb–Schinzel comparison, scaling/shift/reflection invariance |
| `Involution.lean` | §2 Prop 2.1, Rem 2.2, Prop 2.5, Lem 2.7, L160–292 | Maximal continuity intervals, involution equivalence, pasting disproofs & repairs, Zampieri criterion |
| `InvolutionDecomposition.lean` | §2 Cor 2.3, Rem 2.4, L217–223 | Canonical disjoint maximal-interval decomposition and cardinality/block-shape realizations |
| `Examples.lean` | §3 (Examples 3.1–3.7, L295–393) | Open-interval extensions, analytic Zampieri solutions, disjoint patching, affine classification, piecewise-constant, hyperbolic, and quadratic rational families + disproofs/repairs |
| `FreezingPDE.lean` | §4 Thm 4.1 (Eqs. (4.1)–(4.4)), Rem 4.2(iii)–(iv) (Eqs. (4.5)–(4.7)), Rem 4.3 (Eqs. (4.17)–(4.18)), L394–589 | Generator equation $G(x - 2G(x)) = -G(x)$, traveling-wave PDE system, wave equation, superluminal front speed, finite-interval freezing PDE existence under $0 \le T(a)$, quadratic witness |
| `PDEExamples.lean` | §4 Examples 4.4–4.5 (L595–652) | Progressive logarithmic freezing example and simultaneous linear freezing example, counterexamples and adjusted formulations |
| `MixedFreezingPDE.lean` | §4 Example 4.6 (L654–743) | Mixed outer-progressive / inner-simultaneous freezing on $[-2, 2]$, $h \equiv 1$ typo disproof, five-region and $t=0$ formulas, direct PDE verification |
| `MixedFreezingApprox.lean` | §4 Example 4.6 (L744–745) | Explicit smooth approximations $T_n \to T$ satisfying Theorem 4.1 hypotheses and uniform convergence on $[-2, 2] \times \mathbb{R}$ |
| `GlobalPDE.lean` | §4 Rem 4.2(iv), Rem 4.2(vi), Rem 4.7 (L466–476, 747–751) | Generator recovery $T(x) = x - G^{-1}(x)$, full-line freezing PDE existence on $\mathbb{R} \times \mathbb{R}$ under $T \ge 0$, rational witness, Dini & Pólya–Szegő stability |
| `Addenda.lean` | §6 Addenda (Prop 6.1, L847, L850–851, Prop 6.2, L829–904) | Vertical-asymptote slope limit at $+\infty$ and $-\infty$, arctan-series counterexample & finite-limit repair for $+\infty$ derivative, real-analytic dichotomy at $0$ |

---

## Verification

```bash
lake build --no-ansi -q PaperLib.Analysis.FunctionalEquation.IntervalInvolution Papers_arxiv_2205_03141
lake exe runLinter --no-build PaperLib.Analysis.FunctionalEquation.IntervalInvolution \
  Papers.arxiv_2205_03141.{Basic,Involution,InvolutionDecomposition,Examples,FreezingPDE,PDEExamples,MixedFreezingPDE,MixedFreezingApprox,GlobalPDE,Addenda}
lake exe module-system PaperLib.Analysis.FunctionalEquation.IntervalInvolution \
  Papers.arxiv_2205_03141.{Basic,Involution,InvolutionDecomposition,Examples,FreezingPDE,PDEExamples,MixedFreezingPDE,MixedFreezingApprox,GlobalPDE,Addenda}
lake exe axioms --module PaperLib.Analysis.FunctionalEquation.IntervalInvolution \
  --module Papers.arxiv_2205_03141.Basic --module Papers.arxiv_2205_03141.Involution \
  --module Papers.arxiv_2205_03141.InvolutionDecomposition --module Papers.arxiv_2205_03141.Examples \
  --module Papers.arxiv_2205_03141.FreezingPDE --module Papers.arxiv_2205_03141.PDEExamples \
  --module Papers.arxiv_2205_03141.MixedFreezingPDE --module Papers.arxiv_2205_03141.MixedFreezingApprox \
  --module Papers.arxiv_2205_03141.GlobalPDE --module Papers.arxiv_2205_03141.Addenda
```
