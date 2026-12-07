# Quadratic-Phase Wave Packet Transform (`arXiv:2202.12942v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Quadratic phase wave packet transform"* by Mohd Younus Bhat, Aamir Hamid
Dar, Didar Urynbassarova, and Altyn Urynbassarova (`arXiv:2202.12942v1`).

## Formalization Notes

This document records statement and proof-step discrepancies identified while formalizing
`main.tex` (`arXiv:2202.12942v1`, *"Quadratic phase wave packet
transform"*, by Mohd Younus Bhat, Aamir Hamid Dar, Didar Urynbassarova, and Altyn Urynbassarova).
Each item below is accompanied by a compiling counterexample on genuine non-degenerate
$L^2(\mathbb{R}, \mathbb{C})$ or $\mathcal{S}(\mathbb{R}, \mathbb{C})$ carriers satisfying all
standing hypotheses ($b \neq 0$, $\alpha > 0$) in `CounterexamplesQPFT.lean`,
`CounterexamplesQPWPT.lean`, or `CounterexamplesUncertainty.lean`, together with the repaired
Lean 4 theorem(s).

---

### 1. Extraneous Factor $b$ in Classical Windowed Fourier Inversion (Subsection 2.3, Eq. (2.4), `main.tex:163`)

- **Compiled statement**: Equation (2.4) (`main.tex:163`) states the classical
  windowed Fourier inversion formula as
  $$
  f(t) = \frac{b}{2\pi \langle \phi, \psi \rangle} \int_{\mathbb{R}} \int_{\mathbb{R}}
    \mathcal{G}_\phi[f](\xi, \beta)\, e^{i \xi t}\, \psi(t - \beta)\, d\xi\, d\beta,
  $$
  introducing an unbound parameter $b$ absent from Eq. (2.3) (`main.tex:159`, which also prints
  $w$ on the left-hand side and $\xi$ in the integrand).
- **Counterexample**: For $b = 2$ and $\phi = \psi = f = g_0$ (the unit-norm Gaussian
  `Gabor.gaussianWindow`), the printed prefactor evaluates to $2 g_0(0) \neq g_0(0)$
  (`counterexample_wftSynthesisFun_extra_b` in `CounterexamplesQPFT.lean`).
- **Formalization**: The classical WFT synthesis prefactor is $(2\pi \langle \phi, \psi \rangle_{\mathbb{C}})^{-1}$
  (where Lean's inner product `⟪φ, ψ⟫_ℂ` is conjugate-linear in `φ` and linear in `ψ`, matching
  the standard convention for $\int_{\mathbb{R}} \overline{\phi(t)}\,\psi(t)\,dt$), formalized as
  `wftSynthesisFun_wft_ae_eq` and `wftSynthesisFun_wft_eq_of_continuous` (`ClassicalTransforms.lean`).

---

### 2. Wavelet Dilation Scaling Exponents and Remark 3.1 Specializations (Subsection 2.4, Eq. (2.5), Lemma 2.1, `main.tex:171, 177`; Section 3, Definition 3.1, Remark 3.1, `main.tex:256, 258–283`)

- **Compiled statements**:
  1. Line `main.tex:171` defines $\psi_\alpha(t - \beta) = \psi((t - \beta)/\alpha)$ without
     amplitude normalization, whereas Lemma 2.1 (`main.tex:177`) claims
     $\|\psi_\alpha(\cdot - \beta)\|_{L^p(\mathbb{R})} = \alpha^{1/p - 1/2} \|\psi\|_{L^p(\mathbb{R})}$.
     For the unscaled dilation, substitution $u = (t - \beta)/\alpha$ gives $\alpha^{1/p}$, not
     $\alpha^{1/p - 1/2}$.
  2. Conversely, Definition 3.1 (`main.tex:256`) writes
     $\psi_\alpha(t) = \frac{1}{\alpha}\psi(t/\alpha)$, whose $L^2$ norm is
     $\alpha^{-1/2}\|\psi\|_{L^2} \neq \|\psi\|_{L^2}$ for $\alpha \neq 1$, conflicting with
     Subsection 2.6 (`main.tex:238`, Lemma 2.2), Theorem 3.2, Lemma
     3.1, Theorem 3.4, and the proof of Theorem 3.6 (`main.tex:440`, where
     $|\psi_\alpha|^2$ carries factor $1/\alpha = (1/\sqrt{\alpha})^2$).
  3. Remark 3.1 (`main.tex:258–283`) omits the $\alpha^{-1/2}$ normalization factor in all four
     unnumbered specialization integrals (`main.tex:264, 270, 274, 280`), leaves the literal
     parameter $d$ unsubstituted inside $e^{i(t^2 - \beta^2) + i d(t - \beta)}$ in the Fresnel
     specialization $\mu = (1, b, 0, 1, 0)$ (`main.tex:272–275`), and identifies
     $\mu = (0, -1, 1, 0, 0)$ with the classical wave packet transform (`main.tex:276–281`), whereas
     $W^{(0,-1,1,0,0)}_f(\xi, \beta, \alpha) = e^{i(\pi/4 + \xi^2)} W^{\mathrm{WPT}}_f(\xi, \beta, \alpha)$
     relative to Eq. (2.5).
- **Counterexamples**: At $\alpha = 4$ and $p = 2$ on `Gabor.gaussianWindow`, the unscaled dilation
  has $L^2$ norm $2 \neq 1$ (`counterexample_unscaledDilateWavelet_norm`), while the $1/\alpha$
  dilation has $L^2$ norm $1/2 \neq 1$ (`counterexample_l1DilateWavelet_norm` in
  `CounterexamplesQPFT.lean`). For Remark 3.1, `counterexample_qpwptFun_remark_specializations`
  (`CounterexamplesQPWPT.lean`) refutes the omitted $\alpha^{-1/2}$ factor at $\alpha = 4$ across
  the classical, LCT, fractional, and Fresnel ($d = 1$) specializations, refutes the
  unsubstituted $d$ in the Fresnel bullet at $d = 0$, and verifies
  $W^{(0,-1,1,0,0)}_g(0, 0, 1) \neq W^{\mathrm{WPT}}_g(0, 0, 1)$.
- **Formalization**: The $L^2$-normalized wavelet dilation `dilateWavelet α ψ t = (√α)⁻¹ * ψ (t / α)`
  satisfies Lemma 2.1 (`eLpNorm_dilateWavelet_translate`, `eLpNorm_dilateWavelet_translate_ennreal`)
  and Lemma 2.2 (`eLpNorm_qpwFun_two`, `norm_qpwLp`) consistently across Sections 2–4; the unscaled
  dilation law $\alpha^{1/p}\|\psi\|_{L^p}$ is also recorded in
  `eLpNorm_unscaledDilateWavelet_translate` (`Defs.lean`, `ClassicalTransforms.lean`), and the four
  Remark 3.1 specializations with $\alpha^{-1/2}$, $d = 1$, and exact phase $e^{i(\pi/4 + \xi^2)}$
  are proved in `qpwptFun_lct`, `qpwptFun_frft`, `qpwptFun_fresnel`, `qpwptFun_classicalWPT`, and
  `qpwptFun_classicalWPT_eq_wptFun` (`QPWPT.lean`).

---

### 3. Omitted Imaginary Unit $i$ and $\xi^2$ in the QPFT Kernel (Subsection 2.5, Definition 2.1, Eq. (2.7), `main.tex:189`)

- **Compiled statement**: Equation (2.7) (`main.tex:189`) prints
  $$
  K_\mu(t, \xi) = \sqrt{\frac{b}{2\pi i}}\, e^{(a t^2 + b t \xi + c \xi + d t + e \xi)},
  $$
  omitting the imaginary unit $i$ in the exponent and writing $c \xi$ instead of $c \xi^2$ (compare
  `main.tex:254, 297`, which write $e^{i(a t^2 + b t \xi + c \xi^2 + d t + e \xi)}$).
- **Counterexample**: Without $i$, at $\mu = (4, 1, 0, 0, 0)$ ($a = 4 > \pi$) and $\xi = 0$, the
  product of the printed kernel against `Gabor.gaussianWindow` $\in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$
  grows like $e^{(4 - \pi)t^2}$ and fails to be Lebesgue integrable on $\mathbb{R}$
  (`counterexample_qpftKernel_missing_I` in `CounterexamplesQPFT.lean`).
- **Formalization**: `qpftKernel` uses the oscillatory quadratic phase
  $\exp(i(a t^2 + b t \xi + c \xi^2 + d t + e \xi))$, yielding the unitary $L^2(\mathbb{R})$
  transform `qpftLIE` (`Defs.lean`, `QPFT.lean`).

---

### 4. Phase Signs and Frequency Shift in QPFT Translation and Modulation Covariance (Subsection 2.5, Theorem 2.2, `main.tex:211, 213`)

- **Compiled statements**:
  1. Bullet 2 (`main.tex:211`) states
     $\mathcal{Q}_\mu[f(t - \tau)](\xi) = e^{-i(a\tau^2 + b\tau\xi + d\tau)} \mathcal{Q}_\mu[e^{-2i a\tau t} f(t)](\xi)$.
     Substituting $u = t - \tau$ ($t = u + \tau$) gives $+i$ in both exponentials.
  2. Bullet 4 (`main.tex:213`) states
     $\mathcal{Q}_\mu[e^{i\alpha t} f(t)](\xi) = \exp\{i(\alpha^2 + 2\alpha b\xi + \alpha e b)/b\}\mathcal{Q}_\mu[f](w + a/b)$,
     mixing $\xi$ with $w$, shifting by $a/b$ instead of $\alpha/b$, and omitting the parameter $c$
     when completing the square in $c(\xi + \alpha/b)^2 + e(\xi + \alpha/b)$.
- **Counterexamples**: Both printed formulas fail on `Gabor.gaussianWindow` at
  $\mu = (0, 1, 0, 0, 0)$ (`counterexample_qpftFun_translate_sign` and
  `counterexample_qpftFun_modulate_printed` in `CounterexamplesQPFT.lean`).
- **Formalization**: Proved with $+i(a\tau^2 + b\tau\xi + d\tau)$ and $e^{+2i a\tau t}$ in
  `qpftFun_translate` / `qpftLIE_translate`, and with frequency shift $\xi + \alpha/b$ and phase
  $\exp(-i(c(\alpha/b)^2 + 2 c(\alpha/b)\xi + e(\alpha/b)))$ in `qpftFun_modulate` /
  `qpftLIE_modulate` (`QPFTProperties.lean`).

---

### 5. Non-Closure of $L^2(\mathbb{R})$ Under QPFT Convolution (Subsection 2.5, Theorem 2.3, `main.tex:217–223`)

- **Compiled statement**: Theorem 2.3 (`main.tex:217–219`) states that for all
  $f, g \in L^2(\mathbb{R})$,
  $$
  \mathcal{Q}_\mu[f *_\mu g](\xi) = \sqrt{\frac{2\pi i}{b}}\, e^{-i(c\xi^2 + e\xi)}\,
    \mathcal{Q}_\mu[f](\xi)\, \mathcal{Q}_\mu[e^{-i a(\cdot)^2 - i d(\cdot)} g](\xi),
  $$
  with Eq. (2.12) (`main.tex:222`) also mixing dummy variables $x$ and $z$ inside the
  integral. For general $f, g \in L^2(\mathbb{R})$, the right-hand side is a product of two
  $L^2(\mathbb{R})$ functions, which lies in $L^1(\mathbb{R})$ by Cauchy–Schwarz but need not
  belong to $L^2(\mathbb{R})$.
- **Counterexample**: For every $\mu = (a, b, c, d, e)$ with $b \neq 0$, choosing $f \in L^2(\mathbb{R})$
  with $\mathcal{Q}_\mu[f](\xi) = \mathbf{1}_{(0, 1]}(\xi)\,\xi^{-1/3}$ and
  $g(t) = e^{i(a t^2 + d t)} f(t) \in L^2(\mathbb{R})$ yields a spectral product behaving like
  $\xi^{-2/3} \notin L^2((0, 1])$, so no $h \in L^2(\mathbb{R})$ has $\mathcal{Q}_\mu[h]$ equal
  almost everywhere to the right-hand side (`counterexample_qpftConv_not_memLp_two` in
  `CounterexamplesQPFT.lean`).
- **Formalization**: Formalized in three complementary forms in `QPFTConvolution.lean`: pointwise on
  $L^1(\mathbb{R}) \times L^1(\mathbb{R})$ (`qpftFun_qpftConv`), in $L^2(\mathbb{R})$ on
  $(L^1(\mathbb{R}) \cap L^2(\mathbb{R})) \times L^2(\mathbb{R})$ via Young's inequality
  (`qpftLIE_qpftConv`), and unconditionally for all $f, g \in L^2(\mathbb{R})$ via the inverse
  QPFT of the $L^1(\mathbb{R})$ spectral product (`qpftInvFun_mul_qpftLIE_eq_qpftConv`).

---

### 6. Missing Conjugation, Phase Sign, and Kernel Argument Order in the Spectral QP-WPT Formula (Section 3, Theorem 3.2, `main.tex:286–287, 313–316`)

- **Compiled statement**: Theorem 3.2 (`main.tex:286–287`) writes
  $$
  W^\mu_f(\xi, \beta, \alpha) = \sqrt{\alpha}\int_{\mathbb{R}} K_\mu(w, \beta)\,
    e^{-i[c(\alpha w)^2 + e(\alpha w) - 2 c w \xi]}\,
    \mathcal{Q}_\mu[e^{i(a(\cdot)^2 + d(\cdot))} f](w + \xi)\,
    \mathcal{Q}_\mu[e^{-i(a(\cdot)^2 + d(\cdot))} \psi](\alpha w)\, dw.
  $$
  In `main.tex:300, 305, 313–316`, the inner product
  $\langle \mathcal{Q}_\mu[f_{\xi,\mu}], \mathcal{Q}_\mu[\psi^\mu_{\beta,\alpha}] \rangle$ keeps
  $\sqrt{\alpha}\sqrt{b/(2\pi i)}$ outside the integral while conjugating the second slot: this
  conjugates $\mathcal{Q}_\mu[e^{-i(a(\cdot)^2 + d(\cdot))}\psi](\alpha w)$, negates the
  $\psi^\mu_{\beta,\alpha}$ exponential phase to
  $e^{-i(a\beta^2 + b\beta w + c w^2 + d\beta + e w - c(\alpha w)^2 - e(\alpha w) + 2 c w \xi)}$,
  and evaluates $K_\mu$ at $(\beta, w)$ rather than $(w, \beta)$ (swapping $(w, \beta)$ fails when
  $d \neq e$).
- **Counterexamples**: On `Gabor.gaussianWindow` at $\mu = (0, -1, 0, 0, 0)$, $\alpha = 1$,
  $\xi = \beta = 0$, the printed unconjugated integral equals $\mathrm{qpftConst}(-1) \cdot i \neq \mathrm{qpftConst}(-1) = W^\mu_g(0, 0, 1)$
  (`counterexample_qpwptFun_spectral_printed`), and $K_\mu(0, \pi/2) \neq K_\mu(\pi/2, 0)$ at
  $\mu = (0, 1, 0, 1, 0)$ (`counterexample_qpftKernel_arg_swap` in `CounterexamplesQPWPT.lean`).
- **Formalization**: Formalized in both pointwise (`qpwptFun_eq_integral_qpftFun`) and $L^2(\mathbb{R})$
  (`qpwpt_eq_integral_qpftLIE`) forms in `QPWPTSpectral.lean`.

---

### 7. Frequency Sign $-b\xi$ and Window Conjugation in WFT and FT Bridge Identities (Section 3, Proposition 3.1, Eq. (3.5), `main.tex:340`; Section 4, Lemma 4.1, Eq. (4.7)–(4.8), `main.tex:544, 547`)

- **Compiled statements**: Proposition 3.1 (Eq. (3.5), `main.tex:340`) writes
  $W^\mu_f(\xi, \beta, \alpha) = e^{i(c\xi^2 + e\xi - a\beta^2 - d\beta)} \mathcal{G}_{\psi_\alpha}[h](b\xi, \beta)$,
  and Lemma 4.1 (Eq. (4.7)–(4.8), `main.tex:544, 547`) writes
  $W^\mu_f(\xi, \beta, \alpha) = e^{i(c\xi^2 + e\xi - a\beta^2 - d\beta)} \sqrt{b/i}\,\mathcal{F}[g](b\xi)$
  with unconjugated $g(t) = e^{i(2a t^2 + 2d t)} f(t)\,\psi_\alpha(t - \beta)$. Because
  Eq. (2.3) (`main.tex:159`) and Eq. (2.1) (`main.tex:137`) use kernel $e^{-i\omega t}$, an
  integrand carrying $e^{+i b t \xi}$ evaluates $\mathcal{G}$ and $\mathcal{F}$ at $-b\xi$ rather
  than $+b\xi$, and $g(t)$ requires $\overline{\psi_\alpha(t - \beta)}$ as in `main.tex:543`.
- **Counterexamples**: Refuted on `Gabor.gaussianWindow` by `counterexample_qpwptFun_wftFun_pos_sign`
  and `counterexample_qpwptFun_paperFourier_unconj` (`CounterexamplesQPWPT.lean`).
- **Formalization**: Proved with frequency argument $-b\xi$ and conjugated window in `qpwptFun_eq_wftFun`,
  `qpwpt_eq_wft` (`QPWPT.lean`), and `qpwptFun_eq_paperFourier` (`LiebUncertainty.lean`), with
  consistent prefactor `qpftConst μ.b * √(2π)` matching the branch of `qpftConst`.

---

### 8. Wavelet Unit-Norm Hypothesis $\|\psi\|_{L^2} = 1$ in Reconstruction, Energy Conservation, and Reproducing Kernel (Subsection 3.1, Theorem 3.5, Eq. (3.13), Remark 3.7 / Eq. (3.14), Theorem 3.8, `main.tex:401, 450, 454, 460`)

- **Compiled statements**: Theorem 3.5 (`main.tex:401`), Remark 3.7
  (`Energy conservation`, Eq. (3.14), `main.tex:454`), and Theorem 3.8
  (`main.tex:460`, where the left-hand side prints $(\xi, \beta, \alpha)$ in place of
  $(\xi_0, \beta_0, \alpha)$ clarified on `main.tex:462, 476`) omit the hypothesis
  $\|\psi\|_{L^2(\mathbb{R})} = 1$ from their statements (though `main.tex:420` specializes
  $\langle \phi, \psi \rangle = 1$ inside the reconstruction proof). In addition, bullet 3 after
  Moyal's formula (Eq. (3.13), `main.tex:450`) writes *"If $\psi = \phi = 1$"*, conflating
  the constant function $1 \notin L^2(\mathbb{R})$ with the normalization
  $\|\psi\|_{L^2(\mathbb{R})} = 1$.
- **Counterexamples**: For $\psi = 2 g_0 \in L^2(\mathbb{R})$ ($\|\psi\|_{L^2} = 2$) and $f = g_0$,
  synthesis, phase-space energy, and the reproducing-kernel integral all carry an extra factor
  $\|\psi\|_{L^2}^2 = 4 \neq 1$ (`counterexample_subsection31_unnormalized_wavelet`), and the
  constant function $1 : \mathbb{R} \to \mathbb{C}$ does not belong to $L^2(\mathbb{R})$
  (`counterexample_constant_one_not_memLp_two` in `CounterexamplesQPWPT.lean`).
- **Formalization**: `QPWPTMoyalRecon.lean` proves both the general formulas carrying $\|\psi\|_{L^2}^2$ or
  $\langle \psi, \phi \rangle$ (`qpwptSynthesis_qpwptCLM_inv`, `integral_norm_qpwpt_sq`,
  `qpwpt_mul_norm_sq_eq_reproducing`) and the unit-wavelet formulas under `‖ψ‖ = 1`
  (`qpwptSynthesis_qpwptCLM_of_norm_eq_one`, `qpwptSynthesisFun_qpwpt_eq_of_norm_eq_one`,
  `integral_norm_qpwpt_sq_of_norm_eq_one`, `qpwpt_reproducing_of_norm_eq_one`, and the necessary
  and sufficient $L^2(\mathbb{R}^2)$ range characterization `exists_eq_qpwpt_iff_reproducing`).

---

### 9. Angular-Frequency Factor $(2\pi)^{1/p}$ and Modulus $|b|$ in Subsection 3.1 Norm Bounds and Lieb's Uncertainty Principle (Subsection 3.1, Lemma 3.1, Theorems 3.3–3.4, `main.tex:350, 371, 377`; Section 4, Theorem 4.1 / Eq. (4.1), `main.tex:504–506, 512, 523–531`)

- **Compiled statements**: Theorem 4.1 (Eq. (4.1), `main.tex:504–506`) states
  $$
  \int_{\mathbb{R}} \int_{\mathbb{R}} |W^\mu_f(\xi, \beta, \alpha)|^p\, d\xi\, d\beta \le
    \frac{2}{p}\, M_\mu^p\, (\|f\|_2 \|\psi\|_2)^p, \qquad
    M_\mu = (2\pi)^{-1/2} |b|^{1/2 - 1/p},
  $$
  citing Lieb's STFT inequality Eq. (4.2) (`main.tex:512`) with constant $2/p$. However, $2/p$
  is the sharp constant for unitary cycle-frequency STFT ($e^{-2\pi i \omega t}$); for the
  angular-frequency WFT Eq. (2.3) ($e^{-i\xi t}$), the change of variables $\xi = 2\pi \omega$
  multiplies the integral by $2\pi$, giving $(4\pi / p)(\|f\|_2 \|\psi\|_2)^p$ in Eq. (4.2) and
  an extra factor $(2\pi)^{1/p}$ in $M_\mu$. Moreover, Lemma 3.1 (`main.tex:350`),
  Theorem 3.3 (`main.tex:371`), Theorem 3.4 (`main.tex:377`), and steps (4.4)–(4.5) and the
  unnumbered simplification (`main.tex:523–531`) write $\sqrt{b/(2\pi)}$ or $b/(2\pi)$ without $|b|$
  in $|\sqrt{b/(2\pi i)}| = \sqrt{|b|/(2\pi)}$, making $b/(2\pi) < 0$ when $b < 0$ (e.g. $b = -1$
  for the classical WPT specialization `main.tex:276`).
- **Counterexamples**:
  1. For Subsection 3.1 (`b = -1`, `μ = QPFTParam.classicalWPT`, `ψ = f = g₀`),
     `counterexample_qpwptBounds_neg_b` (`CounterexamplesQPWPT.lean`) verifies $b/(2\pi) < 0$ while
     both $|W^\mu_{g_0}(0, 0, 1)| > 0$ and $\|W^\mu_{g_0}(0, \cdot, 1)\|_{L^2(\mathbb{R})} > 0$,
     refuting the literal $\sqrt{b/(2\pi)}$ bounds of Lemma 3.1, Theorem 3.3, and Theorem 3.4.
  2. For Theorem 4.1 at $p = 2$, $\alpha = 1$, and $\psi = f = g_0$ (`‖g₀‖₂ = 1`), the phase-space
     integral equals $1$ by Moyal's identity, whereas for $b = 1$ the printed bound evaluates to
     $(2\pi)^{-1} < 1$ (`counterexample_lieb_printed_constant`), and for $b = -1$ the un-absoluted
     step at `main.tex:531` evaluates to $-1/(2\pi) < 0 < 1$ (`counterexample_lieb_neg_b_printed_step`
     in `CounterexamplesUncertainty.lean`).
- **Formalization**: Proved for all $2 \le p < \infty$ with the sharp constant
  $M_\mu = (2\pi)^{1/p - 1/2} |b|^{1/2 - 1/p}$ (equivalently
  $\frac{2}{p} (2\pi)^{1 - p/2} |b|^{p/2 - 1} (\|f\|_2 \|\psi\|_2)^p$) in
  `integral_rpow_norm_qpwpt_le`, `integral_integral_rpow_norm_qpwpt_le`, and
  `integral_integral_rpow_norm_qpwpt_le'`, with sharpness verified on `Gabor.gaussianWindowLp` at
  $p = 2$ (`integral_rpow_norm_qpwpt_gaussian_two_eq` in `LiebUncertainty.lean`); modulus $|b|$ is
  likewise used throughout `QPWPTBounds.lean` (`norm_qpwptFun_le`, `norm_qpwpt_le`,
  `eLpNorm_qpwptFun_beta_le`).

---

### 10. Wavelet Schwartz Regularity and $|b|$ Scaling Jacobian in the Logarithmic Uncertainty Principle (Section 4, Theorem 4.2, `main.tex:550–595`)

- **Compiled statement**: Theorem 4.2 (`main.tex:550–555`) assumes only
  $\psi \in L^2(\mathbb{R})$ and $f \in \mathcal{S}(\mathbb{R})$, claims at `main.tex:562` that the
  windowed signal $g_\beta(t) = e^{i(2a t^2 + 2d t)} f(t)\,\overline{\psi_\alpha(t - \beta)}$
  belongs to $\mathcal{S}(\mathbb{R})$, and at Eq. (4.10) (`main.tex:568`) changes variables
  $\xi \mapsto b\xi$ with signed factor $b$ instead of $|b|^{-1}$ (after multiplying by $|b|^2$ via
  Lemma 4.1, one needs $|b|$ rather than $b$).
- **Counterexamples** (`CounterexamplesUncertainty.lean`):
  1. For $\psi = \mathbf{1}_{[0, 1]} \in L^2(\mathbb{R})$ and
     $f = g_0 \in \mathcal{S}(\mathbb{R})$, $g_0(t)$ has a jump discontinuity at $t = 0$ and is not
     in $\mathcal{S}(\mathbb{R})$ (`counterexample_log_window_not_schwartz`).
  2. There exists a nonzero $\psi \in L^2(\mathbb{R})$ (defined via
     $\widehat{\psi}(\omega) = \mathbf{1}_{(e, \infty)}(\omega)\,(\sqrt{\omega}\ln\omega)^{-1}$)
     such that for $f = g_0 \in \mathcal{S}(\mathbb{R})$ and $\mu = (0, -1, 0, 0, 0)$, the
     phase-space integrand $(\xi, \beta) \mapsto \ln|\xi|\,|W^\mu_f(\xi, \beta, 1)|^2$ has $+\infty$
     positive-part Lebesgue integral on $\mathbb{R}^2$ and fails to be integrable
     (`counterexample_log_qpwpt_not_integrable_L2`).
  3. At $b = -1 < 0$, the signed intermediate inequality Eq. (4.10) (`main.tex:568`) fails on
     the dilated Schwartz Gaussian $g(t) = e^{5/2} g_0(e^5 t)$
     (`counterexample_log3_neg_b_jacobian`).
- **Formalization**: Strengthening $\psi \in L^2(\mathbb{R})$ to $\psi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$
  ensures $g_\beta \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ (`qpwptFourierWindowSchwartz`) and
  unconditional Lebesgue integrability of $(\xi, \beta) \mapsto \ln|\xi|\,|W^\mu_f(\xi, \beta, \alpha)|^2$
  on $\mathbb{R}^2$ (`integrable_log_abs_mul_norm_qpwpt_sq_schwartz`). Moreover, because
  Eq. (2.1) uses angular frequency, the sharp Beckner constant is
  $\Gamma'(1/4)/\Gamma(1/4) + \ln 2 - \ln|b|$ (`logarithmic_uncertainty_qpwpt_sharp`), which
  strictly implies the paper's stated bound with $\Gamma'(1/4)/\Gamma(1/4) - \ln\pi - \ln|b|$
  (`logarithmic_uncertainty_qpwpt`, `logarithmic_uncertainty_qpwptFun` in `LogUncertainty.lean`).

## Source & Attribution

- **Title**: *Quadratic phase wave packet transform*
- **Author(s)**: Mohd Younus Bhat, Aamir Hamid Dar, Didar Urynbassarova, Altyn Urynbassarova
- **Copyright**: Copyright © 2022 Mohd Younus Bhat, Aamir Hamid Dar, Didar Urynbassarova, Altyn Urynbassarova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.12942 (`arXiv:2202.12942v1`); arXiv eess.SP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, and remark in Sections 2, 3, and 4 of
`arXiv:2202.12942v1` (`main.tex`) is formalized inside
`namespace Papers.arxiv_2202_12942` and proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional conjecture or
preprint hypotheses. (Sections 1 and 5 of `main.tex` are introductory and concluding prose with no
mathematical statements.)

Where printed formulas in `arXiv:2202.12942v1` contain sign, normalization, conjugation, Jacobian,
or function-space domain discrepancies, `## Formalization Notes` documents each item
alongside a compiling genuine-carrier counterexample (`CounterexamplesQPFT.lean`,
`CounterexamplesQPWPT.lean`, `CounterexamplesUncertainty.lean`) and the corresponding sharp
amended theorem.

## Mathematical Overview & Canonical Carriers

For a real parameter tuple $\mu = (a, b, c, d, e)$ with $b \neq 0$ (`QPFTParam`), a mother wavelet
$\psi \in L^2(\mathbb{R}, \mathbb{C})$, a signal $f \in L^2(\mathbb{R}, \mathbb{C})$, and scale
$\alpha > 0$, the quadratic-phase wave packet transform (QP-WPT) combines the quadratic-phase
Fourier kernel
$$
K_\mu(t, \xi) = \sqrt{\frac{b}{2\pi i}}\,e^{i(a t^2 + b t \xi + c \xi^2 + d t + e \xi)}
$$
with the $L^2$-normalized quadratic-phase wavelet
$$
\psi^\mu_{\beta, \alpha}(t) = \frac{1}{\sqrt{\alpha}}\,\psi\!\left(\frac{t - \beta}{\alpha}\right)
e^{-i(a(t^2 - \beta^2) + d(t - \beta))}.
$$

All statements are formulated on shared upstream carriers:
- Lebesgue spaces `MeasureTheory.Lp ℂ p volume` and `MeasureTheory.MemLp` (`Mathlib`),
- Schwartz space `SchwartzMap ℝ ℂ` (`𝓢(ℝ, ℂ)`, `Mathlib`),
- Euclidean short-time Fourier transform `Gabor.Euclidean.stft` and Moyal orthogonality
  (`PaperLib.Analysis.Gabor.Euclidean`, `PaperLib.Analysis.Gabor.Moyal`),
- One-dimensional angular Fourier transform and linear canonical phase factors
  (`PaperLib.Analysis.LinearCanonicalTransform.OneDim`),
- Sharp Hausdorff–Young inequality (`PaperLib.Analysis.Fourier.SharpHausdorffYoung.OneDimBeckner`), Lieb's
  phase-space $L^p$ STFT inequality (`PaperLib.Analysis.Gabor.LiebUncertainty`), real-line
  angular Beckner logarithmic uncertainty (`PaperLib.Analysis.Fourier.Uncertainty.BecknerLogReal`),
  and $L^2$ directional Heisenberg–Pauli–Weyl uncertainty
  (`PaperLib.Analysis.Fourier.Uncertainty.HeisenbergL2`).

## Module Map

| Module | Paper Section(s) | Summary of Formalized Content |
|:--- |:--- |:--- |
| `Defs.lean` | §2, §3 | `QPFTParam` (with `fourier`, `lct`, `frft`, `fresnel`, `classicalWPT`), `qpftConst`, `qpftKernel`, `dilateWavelet`, `unscaledDilateWavelet`, `paperFourier`, `cwtFun`, `wftFun`, `wft`, `wptFun`, `qpftFun`, `qpftInvFun`, `qpftConv`, `qpwFun`, `cqpwtFun`, `qpwptFun`, `qpwptAtom` |
| `ClassicalTransforms.lean` | §2.1–2.4, §2.6 | Classical Fourier comparisons, CWT, WFT synthesis/inversion (`wftSynthesisFun_wft_ae_eq`), WPT, `L^p` norm scaling of wavelet dilations (Lemma 2.1), quadratic-phase wavelet isometry (Lemma 2.2), `cqpwt` |
| `QPFT.lean` | §2.5 | Unitary $L^2(\mathbb{R})$ QPFT (`qpftLIE`), inversion (Theorem 2.1), Parseval identity (`inner_qpftLIE`), Plancherel identity (`integral_norm_sq_qpftLIE`) |
| `QPFTProperties.lean` | §2.5 | Pointwise and $L^2(\mathbb{R})$ linearity, translation, reflection, modulation, and conjugation covariance (Theorem 2.2) |
| `QPFTConvolution.lean` | §2.5 | Quadratic-phase convolution regularity and $L^1 \times L^1$, $L^1 \times L^2$, and $L^2 \times L^2$ spectral factorization (Theorem 2.3) |
| `QPWPT.lean` | §3 | Hilbert-space QP-WPT (`qpwpt`), LCT/FrFT/Fresnel/WPT specializations, wave-packet atoms (`qpwptAtomLp`), WFT/STFT bridge (Proposition 3.1), joint continuity and $L^2(\mathbb{R}^2)$ membership |
| `QPWPTSpectral.lean` | §3 | Pointwise and $L^2(\mathbb{R})$ spectral QPFT representations of the QP-WPT (Theorem 3.2) |
| `QPWPTBounds.lean` | §3.1 | Hölder pointwise bounds (Lemma 3.1), $L^2$ pointwise boundedness, Minkowski $L^p_\beta$ norm bounds |
| `QPWPTMoyalRecon.lean` | §3.1 | Continuous linear operator `qpwptCLM` and its norm, Moyal orthogonality (Theorem 3.6), energy conservation (Remark 3.7 / Eq. (3.14)), signal synthesis/reconstruction (Theorem 3.5), reproducing kernel characterization (Theorem 3.8) |
| `LiebUncertainty.lean` | §4 | Sharp phase-space $L^p$ Lieb uncertainty inequality (Theorem 4.1 / Eq. (4.1), $2 \le p < \infty$), Gaussian equality at $p = 2$, angular Fourier bridge (Lemma 4.1) |
| `LogUncertainty.lean` | §4 | Schwartz-window realization (`qpwptFourierWindowSchwartz`), unconditional logarithmic phase-space integrability, sharp and paper-constant Beckner logarithmic uncertainty inequalities (Theorem 4.2) |
| `QPFTHeisenberg.lean` | §4 | Unconditional `ℝ≥0∞`, Bochner $L^2$, and Schwartz Heisenberg–Pauli–Weyl inequalities in the QPFT domain (Eq. (4.15)) |
| `HeisenbergUncertainty.lean` | §4 | Unconditional `ℝ≥0∞`, Bochner $L^2$, iterated, square-root, and Schwartz Heisenberg-type inequalities for the QP-WPT (Theorem 4.3) and LCT/FrFT/classical WPT specializations (Remark 4.4) |
| `CounterexamplesQPFT.lean` | §2 | Genuine-carrier counterexamples for Section 2 discrepancies (`## Formalization Notes` Items 1–5) |
| `CounterexamplesQPWPT.lean` | §3 | Genuine-carrier counterexamples for Section 3 discrepancies (`## Formalization Notes` Items 2, 6–9) |
| `CounterexamplesUncertainty.lean` | §4 | Genuine-carrier counterexamples for Section 4 discrepancies (`## Formalization Notes` Items 9–10) |
