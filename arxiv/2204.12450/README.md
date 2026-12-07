# On the Basic Theory of Some Generalized and Fractional Derivatives

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Leila Gholizadeh Zivlaei and Angelo B. Mingarelli, *"On the basic theory of some generalized and fractional derivatives"* (`arXiv:2204.12450`).

## Formalization Notes

This document records statement discrepancies identified during the formalization of the compiled text of Leila Gholizadeh Zivlaei and Angelo B. Mingarelli, *"On the basic theory of some generalized and fractional derivatives"* (`arXiv:2204.12450`, `main.tex` lines 1–664 up to `\end{document}`), together with compiling Lean 4 counterexamples on genuine carriers and the amended formulations proved in Lean.

---

### 1. Domain and Non-Vanishing Hypotheses in Theorem 2.1, Theorem 3.1, Corollary 3.1, and Corollary 4.2

- **Source locations**: `main.tex`, line 139 (standing parameters), line 199 (Section 2), line 212 (Theorem 2.1), line 248 (Theorem 3.1), line 255 (Corollary 3.1), and line 361 (Corollary 4.2).
- **Note**:
  1. For the trigonometric kernel (1.10), $p(t, h) = t + \sin(h)(\cos t)^{1-\alpha}$, lines 178 and 353 restrict $t$ to $[0, b]$ with $b < \pi/2$, whereas Theorem 2.1 and Corollary 4.2 state the equivalence with ordinary differentiability for $t \ge 0$. At $t = \pi/2 \ge 0$, $\cos(\pi/2) = 0$, so $p(\pi/2, h) = \pi/2$ for every $h$, making every function (1.10)-differentiable at $\pi/2$ with derivative $0$.
  2. For (1.8), $p(t, h) = t + h F(t, \alpha)$, the weight $F$ is left unspecified in Theorem 2.1, Theorem 3.1, and Corollary 3.1; when $F(t, \alpha) = 0$, every function (including discontinuous functions) is $p$-differentiable at $t$, while Hypothesis `(H)` fails.
  3. Line 139 states global parameter bounds $0 < \alpha < 1$, $\beta \neq 0$, $\beta \notin \mathbf{Z}^-$, which permit $\beta - \alpha + 1 \in \mathbf{Z}_{\le 0}$ (e.g., $\alpha = 1/2, \beta = -1/2$ gives $\beta - \alpha + 1 = 0$), hitting a pole of $\Gamma(\beta - \alpha + 1)$ in (1.6).
  4. Minor typographical notes: line 199 prints the Guzmán $N$-derivative formula (1.7) as $e^{t^\alpha} f'(t)$ instead of $e^{t^{-\alpha}} f'(t)$, and line 128 swaps the citations `\cite{kat}` and `\cite{kha}` relative to (1.4)–(1.5).
- **Lean counterexamples**:
  - `Papers.arxiv_2204_12450.trigKernel_half_pi_counterexample` (`Errata.lean`): with $\alpha = 1/2$, $t = \pi/2 \ge 0$, and $f(x) = |x - \pi/2|$, `PDifferentiableAt (trigKernel (1/2)) f (Real.pi / 2)` holds while `¬ DifferentiableAt ℝ f (Real.pi / 2)` and `¬ HasHypHAt (trigKernel (1/2)) (Real.pi / 2)`.
  - `Papers.arxiv_2204_12450.vivasCortezKernel_zero_weight_counterexample` (`Errata.lean`): with $F \equiv 0$, $\alpha = 1/2$, $t = 1$, and $f(x) = \mathbf{1}_{\{1\}}(x)$, $f$ is `vivasCortezKernel F (1/2)`-differentiable at $1$ yet neither continuous nor differentiable at $1$, and `HasHypHAt` fails.
  - `Papers.arxiv_2204_12450.abuShadyKaabarKernel_gamma_pole` (`Errata.lean`): at $\alpha = 1/2, \beta = -1/2$, all standing bounds on line 139 hold while $\beta - \alpha + 1 = 0$ is a pole of $\Gamma$ (`Tendsto (fun x ↦ |Real.Gamma x|) (𝓝[≠] 0) atTop`).
  - `Papers.arxiv_2204_12450.guzmanKernel_line199_typo_witness` (`Errata.lean`): at $\alpha = 1/2, t = 4 > 0$, $D_p(\mathrm{id})(4) = e^{1/2} \neq e^{2} = e^{4^{1/2}} \mathrm{id}'(4)$.
- **Amended statements**: Guard `trigKernel` with $0 < \cos t$ (specialized to $t \in [0, b], b < \pi/2$), guard `vivasCortezKernel` with $F(t, \alpha) \neq 0$, and guard `abuShadyKaabarKernel` with $\beta - \alpha + 1 \notin -\mathbb{N}$ (specialized to $\alpha \le 1, 0 < \beta$); see `FractionalKernels.lean`.

---

### 2. Omitted Continuity Limit $p(c, h) \to c$ in Theorem 3.3

- **Source location**: `main.tex`, Section 3, Theorem 3.3 (lines 288–298).
- **Note**: Theorem 3.3 assumes only (3.3) ($p(t, h) < t$ for $h < 0$) and (3.4) ($p(t, h) > t$ for $h > 0$) without requiring $p(c, h) \to c$ as $h \to 0$ (or Hypothesis `(H)`). Its proof asserts $f(p(c, h)) \le f(c)$ from a *local* maximum of $f$ at $c$, which requires $p(c, h)$ to remain in a neighborhood of $c$ as $h \to 0$.
- **Lean counterexample**: `Papers.arxiv_2204_12450.exists_localMax_hasPDerivAt_ne_zero_of_sign_cond` (`Basic.lean`): with $f(x) = x^4 - x^2$ (continuous on $[-2, 2]$ with strict local maximum at $0$ on $(-1, 1)$) and $p(0, h) = 1 + h$ for $h > 0$, $p(0, h) = -1 - h$ for $h < 0$, $p(0, 0) = 0$, $p(t, h) = t + (4 - t^2)h/4$ for $t \neq 0$, range containment $p([-2, 2] \times (-1/2, 1/2)) \subseteq [-2, 2]$ and both (3.3) and (3.4) hold on $(-2, 2)$ and $f$ is $p$-differentiable on $(-2, 2)$, yet $D_p f(0) = 2 \neq 0$.
- **Formalized statement**: Assuming `Tendsto (p c) (𝓝[≠] 0) (𝓝 c)` (in particular under `HasHypHAt p c`), any local extremum $c$ satisfies $D_p f(c) = 0$ even without (3.3)–(3.4) (`Papers.arxiv_2204_12450.hasPDerivAt_eq_zero_of_isLocalMax` and `hasPDerivAt_eq_zero_of_isLocalMin` in `Basic.lean`).

---

### 3. Omitted Lower Boundary Term in Generalized Integration by Parts

- **Source location**: `main.tex`, Section 4, Corollary 4.3 (lines 440–442).
- **Note**: For the definite operator $I_p(h)(t) = \int_a^t \frac{h(x)}{p_h(x, 0)}\, dx$ of Definition 4.1, the corollary writes $I_p(f D_p(g)) = f g - I_p(D_p(f) g)$ without the lower-endpoint evaluation $- f(a) g(a)$ and without continuity/integrability conditions on $D_p f, D_p g$ and $1 / p_h(\cdot, 0)$.
- **Lean counterexample**: `Papers.arxiv_2204_12450.ibp_without_lower_boundary_counterexample` (`Errata.lean`): for $p(t, h) = t + h$, $[a, b] = [0, 1]$, and $f = g = 1$, $I_p(f D_p g)(1) = 0 \neq 1 = f(1) g(1) - I_p((D_p f) g)(1)$.
- **Formalized statement**: Under Hypothesis `(H)`, $p_h(x, 0) \neq 0$ on $(a, b)$, $(p_h(\cdot, 0))^{-1} \in L^1([a, b])$, and continuity of $f, g, D_p f, D_p g$ on $[a, b]$, $I_p(f D_p g)(t) = f(t)g(t) - f(a)g(a) - I_p((D_p f) g)(t)$ for all $t \in [a, b]$ (`Papers.arxiv_2204_12450.pIntegral_mul_pDeriv_eq_sub_of_mem_Icc` in `Calculus.lean`).

---

### 4. Pointwise Vanishing Claim in Theorem 5.1

- **Source location**: `main.tex`, Section 5, Theorem 5.1 (lines 455–460).
- **Note**: Theorem 5.1 claims that if $p_h(t, 0) = 0$, $p(t, 0) = t$, (3.3)–(3.4) hold, $f$ is continuous on $[a, b]$, and $D_p f(t)$ exists, then $D_p f(t) = 0$. The proof invokes Theorem 3.5, which only produces *some* interior point $c \in (a, b)$ with $D_p f(c) = 0$ rather than forcing $D_p f(t) = 0$ at every point $t \in (a, b)$.
- **Lean counterexample**: `Papers.arxiv_2204_12450.th5_1xx_counterexample` (`Errata.lean`): for $p(t, h) = t + h^3$ and the odd cube root $f(x) = \mathrm{sgn}(x)|x|^{1/3}$, $p$ satisfies Hypothesis `(H)` everywhere, $p(t, 0) = t$, $p_h(t, 0) = 0$, both strict sign conditions (3.3)–(3.4) hold for all $t, h$, $f$ is continuous on $\mathbb{R}$, and $f$ is $p$-differentiable everywhere on $\mathbb{R}$, yet $D_p f(0) = 1 \neq 0$.
- **Amended statements**:
  1. Existence of a zero on every subinterval $(a, b)$: `Papers.arxiv_2204_12450.exists_pDeriv_eq_zero_of_deriv_zero` (`ExceptionalAndWeierstrass.lean`).
  2. Pointwise vanishing everywhere on $(a, b)$ when $D_p f$ is continuous on $(a, b)$: `Papers.arxiv_2204_12450.pDeriv_eq_zero_of_continuousOn_of_deriv_zero` (`ExceptionalAndWeierstrass.lean`).

---

### 5. Missing Initial-Value Bound and Interior Non-Vanishing / Continuity Hypotheses in the Section 6 Riccati Theorem

- **Source location**: `main.tex`, Section 6, Theorem 6.1 and (6.1)–(6.2) (lines 577–604), and Remark (lines 605–612).
- **Discrepancies**:
  1. **Omitted $|u_0|$ bound**: In the proof (line 600), the operator $F(u)(t) = u_0 + I_p(q - u^2)(t)$ on $B = \{u \in C[0, T] : \|u\|_\infty \le b\}$ is estimated while omitting $u_0$, yielding (6.1) with $b / (\|q\|_\infty + b^2)$ in place of $(b - |u_0|) / (\|q\|_\infty + b^2)$. Without a bound on $|u_0|$, solutions can blow up in finite time inside $[0, T]$.
  2. **Omitted non-vanishing and continuity of $p_h(\cdot, 0)$**: Remark line 606 states that there are no sign restrictions on $p_h(t, 0)$, yet differentiating the integral fixed point $u(t) = u_0 + \int_0^t \frac{q(s) - u(s)^2}{p_h(s, 0)}\, ds$ via Theorem 4.3 requires $p_h(t, 0) \neq 0$ and continuity of $p_h(\cdot, 0)$ at $t$. At an interior zero of $p_h(\cdot, 0)$ (even when $(p_h(\cdot, 0))^{-1} \in L^1[0, T]$ and `(H)` holds everywhere), no continuous pointwise solution to the Riccati IVP need exist on $[0, T]$.
  3. **Minor notes**: Lines 607 and 611 write $\le$ rather than strict $<$ needed for the contraction constant $k < 1$, and contraction on $B$ alone only gives uniqueness within $B$ rather than in $C[0, T]$ without an integral-representation plus Grönwall argument.
- **Lean counterexamples**:
  - `Papers.arxiv_2204_12450.riccati_large_u0_blowup_counterexample` (`Errata.lean`): for $p(t, h) = t + h$, $T = 1/4$, $q \equiv 0$, $b = 1$, and $u_0 = -10$, $\|1 / p_h\|_{L^1[0, 1/4]} = 1/4 < 1/2 = \min(b/(\|q\|_\infty + b^2), 1/(2b))$, yet the Riccati IVP $u'(t) + u(t)^2 = 0$, $u(0) = -10$ admits no continuous solution on $[0, 1/4]$ (blow-up at $t = 1/10$).
  - `Papers.arxiv_2204_12450.riccati_interior_zero_ph_counterexample` (`Errata.lean`): for $p(t, h) = t + 100 |t - 1/2|^{1/2} h + h^3$, $T = 1$, $q \equiv 1$, $b = 1$, and $u_0 = 0$, $p$ satisfies `(H)` everywhere and $\|1 / p_h\|_{L^1[0, 1]} \le 4/100 < 1/2$, yet the unique continuous fixed point $u$ of the integral operator satisfies $D_p u(t) + u(t)^2 = 1$ on $(0, 1) \setminus \{1/2\}$ while $D_p u(1/2) = 0$ and $D_p u(1/2) + u(1/2)^2 < 1$, and no continuous function $v$ on $[0, 1]$ with $v(0) = 0$ satisfies $D_p v(t) + v(t)^2 = 1$ for all $t \in (0, 1)$.
- **Formalized statement**: Replacing $b / (\|q\|_\infty + b^2)$ by $(b - |u_0|) / (\|q\|_\infty + b^2)$ and requiring Hypothesis `(H)`, $p_h(t, 0) \neq 0$, and continuity of $p_h(\cdot, 0)$ on $(0, T)$ yields existence, Picard contraction convergence on $B$, and global uniqueness among all continuous solutions on $[0, T]$ (`Papers.arxiv_2204_12450.riccati_existsUnique_and_picard_convergence` and `existsUnique_continuousOn_pRiccati` in `Riccati.lean`).

---

### 6. Proof Gap for Even $a$ in Section 5.2 (Statement Remains True)

- **Source location**: `main.tex`, Section 5.2, Theorem and proof (lines 508–568).
- **Observation**: The theorem statement (line 513) assumes only that $a$ is a positive integer, whereas line 543 of the proof assumes $a$ is odd to evaluate $\cos(a^{n-m}\pi(\alpha_m + 1)) = (-1)^{\alpha_m + 1}$. The theorem statement itself remains valid for every positive integer $a$ (odd or even) satisfying $a^{1/\alpha} b > 1 + \frac{3}{2}\pi$, and is proved in full generality in `Papers.arxiv_2204_12450.not_hasPDerivRightAt_weierstrassFun` and `not_pDifferentiableAt_weierstrassFun` (`ExceptionalAndWeierstrass.lean`) via complex-exponential interval integrals.

---

### 7. Additional Standing Assumptions and Technical Clarifications

- **Proposition 3.2**: Non-constancy and global continuity of `f` on `I` are unnecessary under Hypothesis `(H)` at `t`.
- **Section 4 Example (`exampleQuadCubicKernel`)**: Conditions (3.3)–(3.4) fail for `t ≤ 0`, yet `p(t, 0) = t` and differentiability of `p t` at `0` suffice for Theorem 3.5.
- **Remark after Proposition 4.1**: Under Hypothesis `(H)`, (4.1) already implies `p_h(t, 0) ≠ 0` and agrees with `p_h(t, 0)`.
- **Theorem 4.2**: The hypothesis `D_p g(t) ≠ 0` on `(a, b)` is used to divide by `g(b) - g(a)` without first showing `g(b) ≠ g(a)`; the Lean formalization proves `g b ≠ g a` explicitly. Moreover, Rolle's theorem holds for `f a = f b` under Hypothesis `(H)` even without `deriv (p t) 0 ≠ 0`.
- **Definition 4.1, Theorem 4.3, and Theorem 4.4**: The Section 4 standing assumptions `deriv (p ·) 0 ≠ 0` and `IntervalIntegrable (fun x ↦ (deriv (p x) 0)⁻¹) volume a b` (together with `a ≤ b`, interior membership `t ∈ (a, b)`, and continuity of `deriv (p ·) 0` at `t` in Theorem 4.3) are stated explicitly.
- **Section 4 Remark (line 382)**: Specializing `abuShadyKaabarKernel α β` with `g(t) = t^α / Γ(α)` requires non-pole Gamma parameters (such as `0 < β`) and `0 < α < 1` on `0 < a < b`, whereas the Katugampola specialization (`katugampolaKernel α`, `g(t) = t^α / α`) holds on `0 < a < b` for every `α > 0`.

## Source & Attribution

- **Title**: On the basic theory of some generalized and fractional derivatives
- **Authors**: Leila Gholizadeh Zivlaei and Angelo B. Mingarelli (School of Mathematics and Statistics, Carleton University, Ottawa, Canada)
- **Copyright**: Copyright © 2022 the authors, retained under the source license.
- **Source**: <https://arxiv.org/abs/2204.12450> (`arXiv:2204.12450v3`; publication date 2022-04-26; staged source `main.tex` lines 1–664 dated 2022-08-24)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source preprint is provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2204.12450/`, `Papers/arxiv-2204.12450.lean`, and `Papers/arxiv-2204.12450/README.md` constitute an AI-generated formalization adapted from the source preprint (mathematical statements, proofs, and repaired statements translated and formalized in Lean 4, licensed under Apache-2.0). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source scope**: Covers every compiled definition, theorem, proposition, corollary, example, and remark specialization in `main.tex` strictly before `\end{document}` (lines 1–664), excluding the open question in Section 7. Text appearing after `\end{document}` in the staged LaTeX file is not part of the compiled paper and is excluded.
- **Canonical carriers & namespace**: All declarations live strictly in `namespace Papers.arxiv_2204_12450`, reusing `FractionalCalculus.{HasPathDerivAt,PathDifferentiableAt,pathDeriv}` from `PaperLib.Analysis.FractionalCalculus.KernelDerivative` (with explicit bridges to `HasConformableDerivAt`, `HasKatugampolaDerivAt`, `HasNonConformableDerivAt`, and `HasKernelLocalDerivAt`) and `MeasureTheory.ae_eq_zero_of_ae_le_setIntegral` from `PaperLib.Analysis.ODE.LebesgueGronwall`.
- **Amended statements**: Several statements in the compiled preprint require sharper hypotheses or corrected boundary terms; each discrepancy, a machine-checked counterexample, and the amended statement are documented in [Formalization Notes](#formalization-notes).

## Module-to-Section Mapping

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| [Papers/arxiv-2204.12450.lean](Papers/arxiv_2204_12450/) | Umbrella | Re-exports all modules in `Papers.arxiv_2204_12450` |
| [Basic.lean](Papers/arxiv_2204_12450/Basic.lean) | Sec. 3, Sec. 4 Example | `HasPDerivAt`/`PDifferentiableAt`/`pDeriv` (reusing `FractionalCalculus`), Hypothesis `(H)`, continuity (Theorem 3.2), sum/product/quotient (Proposition 3.1), chain rule (Proposition 3.2), weak extremum (Theorem 3.3), MVTs (Theorems 3.4, 3.5), `t + th + t^3h^3` example (`exampleQuadCubicKernel_abs_mvt_cases`) |
| [FractionalKernels.lean](Papers/arxiv_2204_12450/FractionalKernels.lean) | Secs. 1–4 | Transformation to ordinary derivatives (Proposition 4.1, (4.1), (4.2)), `PaperLib` bridges, order-1 reductions (`\alpha = 1`), and all 6 fractional/generalized kernels (`khalilKernel`, `katugampolaKernel`, `abuShadyKaabarKernel`, `guzmanKernel`, `vivasCortezKernel`, `trigKernel`) with Theorem 2.1, Theorem 3.1, Corollary 3.1, Corollary 3.2, Corollary 4.1, Corollary 4.2, and chain rule |
| [Calculus.lean](Papers/arxiv_2204_12450/Calculus.lean) | Sec. 4 | Stronger MVT (Theorem 4.1), generalized Cauchy MVT (Theorem 4.2), Rolle's theorem, `pIntegral` (Definition 4.1), FTC Part 1 & 2 (Theorems 4.3, 4.4), repaired integration by parts (Corollary 4.3) |
| [ExceptionalAndWeierstrass.lean](Papers/arxiv_2204_12450/ExceptionalAndWeierstrass.lean) | Sec. 5 | `quadKernel`, `sqrt` & `abs` examples (Example 5.1, Example 5.2), repaired Theorem 5.1, `IsPolygonal` (Theorem 5.2), `weierstrassFun` nowhere ordinary & `p`-differentiability for `\alpha > 1` and all positive integers `a`, and existential witness `exists_weierstrassFun_nowhere_pDifferentiable` |
| [Riccati.lean](Papers/arxiv_2204_12450/Riccati.lean) | Sec. 6, Sec. 4 Remarks | Repaired Riccati IVP existence, Picard convergence, and global uniqueness (Theorem 6.1, (6.1)–(6.2)), concrete non-vacuity witness (`riccati_nonvacuity_witness`), Khalil (`\alpha > 0`) & Abu-Shady–Kaabar (`0 < \alpha \le 1, \beta > 0`) specializations, Section 4 & Section 6 Katugampola/Abu-Shady–Kaabar remark corollaries |
| [Formalization Notes](#formalization-notes) & [Errata.lean](Papers/arxiv_2204_12450/Errata.lean) | Secs. 1–6 | Statement discrepancies, amended formulations, and compiling counterexamples |
