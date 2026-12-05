# Fourier Series in Fractional Dimensional Space (`arXiv:2212.00049v1`)

## Formalization Notes

The notes below record typographical and formula discrepancies observed in the compiled LaTeX source (`FFD.tex`) of Ali Dorostkar and Ahmad Sabihi, *Fourier Series in Fractional Dimensional Space* (`arXiv:2212.00049v1`), together with their sharp mathematical formulations and compiling Lean 4 counterexamples in [ComplexAndDeriv.lean](Papers/arxiv_2212_00049/ComplexAndDeriv.lean).

### 1. Constant-Mode Formula $D^\alpha\{1\} = \cos(\pi\alpha/2)$ in Lemma 1, Eq. (5) (`FFD.tex:166`) and Section 4, Eq. (33) (`FFD.tex:352–353`)

- **Compiled source statement**: In Lemma 1, Eq. (5) (`FFD.tex:165–167`) and Section 4, Eq. (33) (`FFD.tex:352–353`), the preprint writes $D^\alpha\{1\} = \cos(\pi\alpha/2)$ for general fractional order $\alpha$, while Lemma 1's proof (`FFD.tex:172–177`) obtains $\cos(\pi\alpha/2)$ as the normalized zero-frequency limit $\lim_{\lambda \to 0^+} \lambda^{-\alpha} D^\alpha\{\cos(\lambda t)\}$. (Similarly, Lemma 2, Eq. (22) writes $\phi_0^\alpha = D^\alpha\{1\} = e^{i\pi\alpha/2}$, which likewise corresponds to the normalized zero-frequency limit rather than the direct periodic Weyl derivative of the constant $1$.)
- **Note**: Under the periodic Weyl fractional derivative $D^\alpha$ on $T$-periodic functions ($D^\alpha(e_n) = (i n\omega)^\alpha e_n$ for $n \neq 0$ and $D^\alpha(1) = 0$ for $\alpha \neq 0$, $D^0(1) = 1$), $D^\alpha\{1\} = 0 \neq \cos(\pi\alpha/2)$ whenever $\alpha \neq 0$ and $\cos(\pi\alpha/2) \neq 0$; $\varphi_0^\alpha(t) = \cos(\pi\alpha/2)$ is specifically the normalized zero-frequency limit $\lim_{\lambda \to 0^+} \lambda^{-\alpha} D^\alpha\{\cos(\lambda t)\}$ (and the $\alpha = 0$ value).
- **Counterexample and formalization**: `erratum_lemma1_const_one_counterexample` in [ComplexAndDeriv.lean](Papers/arxiv_2212_00049/ComplexAndDeriv.lean) verifies at $\alpha = 1/3$ and $T = 2\pi$ that `periodicWeylDeriv (1 / 3) (fun _ ↦ 1) 0 = 0 ≠ cos(π/6)`. Both the exact constant-mode evaluation (`periodicWeylDeriv_const`) and the normalized zero-frequency limit (`tendsto_normalized_weylFracDerivCos_zero`) are proved in [Basis.lean](Papers/arxiv_2212_00049/Basis.lean).

### 2. Missing Factor of $1/2$ in Eq. (15), First Sub-Equation (Theorem 1, `FFD.tex:230`)

- **Compiled source statement**: In Theorem 1, the first sub-equation of Eq. (15) (`FFD.tex:229–234`) writes
  $$a_0 \cos\left(\frac{\pi\alpha}{2}\right) = \frac{2}{T}\int_{-T/2}^{T/2} f(t; \alpha)\,dt,$$
  whereas Eq. (16) in the proof (`FFD.tex:238–240`) writes
  $$A_0 = \frac{2}{T}\int_{-T/2}^{T/2} f(t; \alpha)\,dt = 2 a_0 \cos\left(\frac{\pi\alpha}{2}\right).$$
- **Note**: Because $f(t; \alpha) = a_0 \cos(\pi\alpha/2) + \sum_{n=1}^\infty (\dots) = \frac{A_0}{2} + \sum_{n=1}^\infty (\dots)$, integrating over $[-T/2, T/2]$ and dividing by $T$ gives $\frac{1}{T}\int_{-T/2}^{T/2} f(t; \alpha)\,dt = a_0 \cos(\pi\alpha/2) = \frac{A_0}{2}$. Thus Eq. (15a) has a factor of $\frac{2}{T}$ where $\frac{1}{T}$ is required whenever $a_0 \cos(\pi\alpha/2) \neq 0$.
- **Counterexample and formalization**: `erratum_eq15a_counterexample` in [ComplexAndDeriv.lean](Papers/arxiv_2212_00049/ComplexAndDeriv.lean) verifies that for $T = 2\pi$, $\alpha = 0$, $a_0 = 1$, and $a_n = b_n = 0$ ($f(t; 0) = 1$), $\frac{2}{T}\int_{-T/2}^{T/2} f(t; 0)\,dt = 2 \neq 1 = a_0 \cos(0)$. Both exact identities $a_0 \cos(\pi\alpha/2) = \frac{1}{T}\int_{-T/2}^{T/2} f(t; \alpha)\,dt$ and $A_0 = \frac{2}{T}\int_{-T/2}^{T/2} f(t; \alpha)\,dt$ are proved in `integral_fractionalFourierSeries_eq` and `two_div_period_integral_fractionalFourierSeries_eq` in [RealSeries.lean](Papers/arxiv_2212_00049/RealSeries.lean).

### 3. Sign of Phase for Negative Indices $n < 0$ in Lemma 2, Eq. (21) (`FFD.tex:285–289`)

- **Compiled source statement**: In Lemma 2 (`FFD.tex:285–289`), the preprint asserts that for both $n > 0$ and $n < 0$,
  $$\phi_n^\alpha = \frac{1}{(n\omega)^\alpha} D^\alpha\{e^{in\omega t}\} = \frac{1}{(n\omega)^\alpha}(in\omega)^\alpha e^{in\omega t} = e^{i(n\omega t + \pi\alpha/2)}.$$
- **Note**: For $n = -k < 0$ ($k \ge 1$), the Weyl fractional derivative of $e^{-ik\omega t}$ carries multiplier $(-ik\omega)^\alpha = (k\omega)^\alpha e^{-i\pi\alpha/2}$ (phase $-\pi\alpha/2$, not $+\pi\alpha/2$), while $(n\omega)^\alpha = (-k\omega)^\alpha$ is not real-positive for non-integer $\alpha$. Consequently, the formula $(k\omega)^{-\alpha} D^\alpha\{e^{ik\omega t}\} = e^{i(k\omega t + \pi\alpha/2)}$ holds for $n = k \ge 1$, whereas negative indices $n = -k \le -1$ satisfy $(k\omega)^{-\alpha} D^\alpha\{e^{-ik\omega t}\} = e^{i(-k\omega t - \pi\alpha/2)} = e^{-i\pi\alpha}\phi_{-k}^\alpha(t)$.
- **Counterexample and formalization**: `erratum_lemma2_neg_index_counterexample` in [ComplexAndDeriv.lean](Papers/arxiv_2212_00049/ComplexAndDeriv.lean) verifies at $n = -1$, $T = 2\pi$ ($\omega = 1$), $\alpha = 1/2$, and $t = 0$ that `periodicWeylDeriv (1 / 2) (fourier (-1 : ℤ)) 0 = e^{-i\pi/4} ≠ e^{i\pi/4} = complexFracBasis (1 / 2) (-1) 1 0`. `complexFracBasis_eq_normalized_periodicWeylDeriv` ([ComplexAndDeriv.lean](Papers/arxiv_2212_00049/ComplexAndDeriv.lean)) proves the positive-index identity $k \ge 1$, and `periodicWeylDeriv_fourier_neg` ([Basis.lean](Papers/arxiv_2212_00049/Basis.lean)) proves the exact negative-index formula with phase $-\pi\alpha/2$.

### 4. Subscript Typo $c_{-n}^\alpha$ vs. $c_n^\alpha$ in Eq. (29c) (Theorem 2, `FFD.tex:324`)

- **Compiled source statement**: In Theorem 2, Eq. (29) (`FFD.tex:321–325`) states
  $$c_{-n}^\alpha = \frac{1}{2}(a_{-n} + i b_{-n}) e^{-i\pi\alpha} \quad \text{if } n \le -1,$$
  whereas Eq. (31) of the proof (`FFD.tex:339–340`) derives the negative-index summand for $n \le -1$ as
  $$\sum_{n=-\infty}^{n=-1}\left(\frac{a_{-n}}{2} - \frac{b_{-n}}{2i}\right)e^{-i\pi\alpha} e^{i(n\omega t + \frac{\pi\alpha}{2})} = \sum_{n=-\infty}^{+\infty} c_n^\alpha e^{i(n\omega t + \frac{\pi\alpha}{2})}.$$
- **Note**: For $n \le -1$, $-n \ge 1$ is a positive index at which $a_{-n}, b_{-n}$ are defined, so the left-hand side of Eq. (29c) should be $c_n^\alpha$ (or equivalently $c_{-k}^\alpha = \frac{1}{2}(a_k + i b_k)e^{-i\pi\alpha}$ for $k \ge 1$). Writing $c_{-n}^\alpha$ when $n \le -1$ conflicts with $c_k^\alpha = \frac{1}{2}(a_k - i b_k)$ for $k = -n \ge 1$.
- **Counterexample and formalization**: `erratum_eq29c_index_counterexample` in [ComplexAndDeriv.lean](Papers/arxiv_2212_00049/ComplexAndDeriv.lean) evaluates both sides at $\alpha = 1/2$, $a_0 = 0$, $a_1 = 1$, $b_1 = 0$, and $n = -1$, showing $c_{-(-1)}^{1/2} = c_1^{1/2} = \frac{1}{2} \neq -\frac{i}{2} = \frac{1}{2}(a_1 + i b_1)e^{-i\pi/2}$. `complexFfsCoeff` and `complexFractionalFourierSeries_eq_complexRealSeries` in [ComplexAndDeriv.lean](Papers/arxiv_2212_00049/ComplexAndDeriv.lean) formalize the exact formula $c_n^\alpha = \frac{1}{2}(a_{-n} + i b_{-n})e^{-i\pi\alpha}$ for $n \le -1$.

### 5. Omitted Frequency Scaling $(n\omega)^\alpha$ in Eq. (33) (Section 4, `FFD.tex:352`)

- **Compiled source statement**: Section 4 (`FFD.tex:347–354`) applies $D^\alpha$ termwise to $f(t) = \frac{A_0}{2}\varphi_0 + \sum_{n=1}^\infty A_n \varphi_1 + \sum_{n=1}^\infty B_n \varphi_2$ in Eq. (32) and then writes in Eq. (33):
  $$D^\alpha f(t) = f(t; \alpha) = \frac{A_0}{2}\cos\left(\frac{\pi}{2}\alpha\right) + \sum_{n=1}^\infty A_n \cos\left(n\omega t + \frac{\pi}{2}\alpha\right) + \sum_{n=1}^\infty B_n \sin\left(n\omega t + \frac{\pi}{2}\alpha\right).$$
- **Note**: By Definition 2, Eqs. (3)–(4) (`FFD.tex:150–153`), $D^\alpha\{\cos(n\omega t)\} = (n\omega)^\alpha \cos(n\omega t + \frac{\pi\alpha}{2})$ and $D^\alpha\{\sin(n\omega t)\} = (n\omega)^\alpha \sin(n\omega t + \frac{\pi\alpha}{2})$. Omitting the factors $(n\omega)^\alpha$ produces the normalized fractional-space series $f(t; \alpha)$ rather than the unnormalized fractional derivative $D^\alpha f(t)$.
- **Counterexample and formalization**: `erratum_eq33_scaling_counterexample` in [ComplexAndDeriv.lean](Papers/arxiv_2212_00049/ComplexAndDeriv.lean) verifies at $\alpha = 1$, $\omega = 2$, $t = \pi/4$ that $D^1\{\cos(2t)\} = -2 \neq -1 = \cos(2t + \pi/2)$. Section 4 of [ComplexAndDeriv.lean](Papers/arxiv_2212_00049/ComplexAndDeriv.lean) formalizes both the normalized fractional-space expansion (`normalizedFracFourierSeries_eq_modified_classical`) and the exact $(n\omega)^\alpha$-scaled periodic Weyl fractional derivative expansion including the $A_0 / 2$ mode (`periodicWeylDeriv_classicalFourierSeries_eq_classical`, `periodicWeylDeriv_classicalFourierSeries_zero`, and `periodicWeylDeriv_classicalFourierSeries_one`).

## Source & Attribution

- **Title**: *Fourier Series in Fractional Dimensional Space*
- **Author(s)**: Ali Dorostkar, Ahmad Sabihi
- **Copyright**: Copyright © 2022 Ali Dorostkar, Ahmad Sabihi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.00049 (`arXiv:2212.00049v1`); arXiv math.GM, math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, lemmas, theorems, and proof arguments of Ali Dorostkar and Ahmad Sabihi, *Fourier Series in Fractional Dimensional Space* (`arXiv:2212.00049v1`), in Lean 4 on canonical `Mathlib` and `PaperLib` carriers (`ℝ`, `ℂ`, `AddCircle T`, `fourier`, `fourierCoeff`, `MeasureTheory.weylComplexDifferintegral`, `Matrix (Fin 2) (Fin 2) ℝ`, `Real.cos`, `Real.sin`, `Complex.exp`, `tsum`, and `intervalIntegral`).

All results are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) for arbitrary real fractional order $\alpha \in \mathbb{R}$, positive period $T > 0$ (fundamental angular frequency $\omega = 2\pi / T$), and absolutely summable real or complex Fourier coefficient sequences $(a_n)_{n \ge 1}, (b_n)_{n \ge 1}$. Five typographical and formula discrepancies in the preprint are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- [Papers/arxiv_2212_00049.lean](Papers/arxiv_2212_00049/) — root export importing all formalization modules.
- [Basis.lean](Papers/arxiv_2212_00049/Basis.lean) — Section 2 (Eqs. (1)–(7), Definition 2, Lemma 1): classical and fractional-order trigonometric basis functions $\varphi_0^\alpha, \varphi_{1,n}^\alpha, \varphi_{2,n}^\alpha$, spectral periodic Weyl fractional derivative `periodicWeylDeriv` on `AddCircle T`, Abel-regularized ($\varepsilon \to 0^+$) derivation from the whole-line Weyl differintegral `MeasureTheory.weylComplexDifferintegral`, positive-frequency ($\lambda > 0$) evaluations $D^\alpha\{e^{i\lambda t}\}$, $D^\alpha\{\cos(\lambda t)\}$, $D^\alpha\{\sin(\lambda t)\}$, zero-frequency limit $\lim_{\lambda \to 0^+} \lambda^{-\alpha} D^\alpha\{\cos(\lambda t)\} = \cos(\pi\alpha/2)$, and $L^2([-T/2, T/2], \frac{2}{T}\,dt)$ orthonormality and mixed inner-product identities.
- [RealSeries.lean](Papers/arxiv_2212_00049/RealSeries.lean) — Section 2 (Eqs. (8)–(19), Definitions 3–4, Figure 1, Theorem 1): real fractional Fourier series $f(t; \alpha)$, reduction at $\alpha = 0$, trigonometric expansion into classical harmonics, specialization at $\alpha = 1/2$, clockwise rotation matrix $R(-\pi\alpha/2) \in \mathrm{SO}(2)$ acting on basis vectors and Fourier coefficients, forward/inverse coefficient transformations, term-by-term integral projection formulas on $[-T/2, T/2]$, and bridge to `AddCircle.fourierCoeff`.
- [ComplexAndDeriv.lean](Papers/arxiv_2212_00049/ComplexAndDeriv.lean) — Section 3 (Eqs. (20)–(31), Lemma 2, Theorem 2) and Section 4 (Eqs. (32)–(35)): complex fractional basis functions $\phi_n^\alpha(t) = e^{i(n\omega t + \pi\alpha/2)}$, real/imaginary projections, sharp characterization of conjugate symmetry $\phi_{-n}^\alpha = (\phi_n^\alpha)^* \iff e^{i\pi\alpha} = 1$, full complex-valued bilateral fractional Fourier series $\sum_{n \in \mathbb{Z}} c_n^\alpha e^{i(n\omega t + \pi\alpha/2)}$ and inverse coefficient formulas, connection to `AddCircle.fourierCoeff`, action of `periodicWeylDeriv` on classical Fourier series including the $A_0 / 2$ mode, intended-domain non-vacuity checks, and compiling counterexamples to formalization notes.
- `## Formalization Notes` — formal statement discrepancies and compiling counterexamples.
