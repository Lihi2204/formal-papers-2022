# From Generalisation Error to Transportation-cost Inequalities and Back

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical inaccuracies identified in the compiled LaTeX source `conference_041818.tex` of Amedeo Roberto Esposito and Michael Gastpar, *From Generalisation Error to Transportation-cost Inequalities and Back* (`arXiv:2202.03956v3`). For each item below, [`Errata.lean`](Papers/arxiv_2202_03956/Errata.lean) provides a compiling Lean 4 counterexample on canonical carriers, while [`Duality.lean`](Papers/arxiv_2202_03956/Duality.lean), [`Transport.lean`](Papers/arxiv_2202_03956/Transport.lean), and [`HellingerTransport.lean`](Papers/arxiv_2202_03956/HellingerTransport.lean) prove the amended statements under their sharpened hypotheses.

### 1. Theorem 1 (, line 235): Primal vs. Conjugate Generalized Inverse

- **Compiled statement**: Theorem 1 writes the generalized inverse in the conclusion as
  $${\phi^\star}^{-1}(t) = \inf\{s : \phi(s) \ge t\},$$
  taking the level set of $\phi$ (without restricting $s \ge 0$) rather than the half-line level set of the conjugate $\phi^\star$.
- **Why the printed formula fails**: With $\phi(\lambda) = 2\lambda^2$ ($1$-strongly convex on $\mathbb{R}$, so $\phi^\star(y) = y^2 / 8$ on $[0, \infty)$), $\mu = \tfrac{1}{2}\delta_{\mathrm{true}} + \tfrac{1}{2}\delta_{\mathrm{false}}$ on $\mathrm{Bool}$, $\psi(g) = \log \int \exp(g)\,d\mu$, $f(\mathrm{true}) = 1$, $f(\mathrm{false}) = -1$, and $\nu = \delta_{\mathrm{true}}$, every hypothesis of Theorem 1 holds ($\psi(\lambda f) = \log \cosh(\lambda) \le \lambda^2 / 2 \le 2\lambda^2 = \phi(\lambda)$ for all $\lambda > 0$, $\psi^\star(\nu) = \log 2$, and $(\phi')^{-1}((\phi^\star)^{-1}(\log 2)) = \sqrt{2 \log 2} > 0$), yet $\nu(f) = 1$ exceeds both $\inf\{s \ge 0 : \phi(s) \ge \log 2\} = \sqrt{(\log 2)/2} \approx 0.5887$ and $\inf\{s \in \mathbb{R} : \phi(s) \ge \log 2\} = -\sqrt{(\log 2)/2}$.
- **Counterexample and formalization**:
  - Counterexample: [`Papers.arxiv_2202_03956.erratum1_theorem1_primal_genInv_counterexample`](Papers/arxiv_2202_03956/Errata.lean).
  - Amended theorem: [`Papers.arxiv_2202_03956.ccSignedPairing_le_halfLineGenInv_real_of_strongConvexOn`](Papers/arxiv_2202_03956/Duality.lean) (and [`Papers.arxiv_2202_03956.integral_le_halfLineGenInv_of_strongConvexOn`](Papers/arxiv_2202_03956/Duality.lean)) using `halfLineGenInv φ_star t = sInf {s : ℝ | 0 ≤ s ∧ t ≤ φ_star s}` (`√(8 * log 2) ≈ 2.3548 ≥ 1` in the witness).

### 2. Corollary 1 (, lines 288–295): Omitted Normalization $\nu \in \mathcal{P}(\mathcal{X})$

- **Compiled statement**: Corollary 1 asserts that for every measure $\nu \ll \mu$ with $\nu(X) < +\infty$,
  $$\nu(X) \le \sqrt{2\sigma^2 D(\nu \Vert \mu)},$$
  without requiring $\nu$ to be a probability measure (even though the proof explicitly writes "and thus $\psi^\star(\nu) = D(\nu \Vert \mu)$ with $\nu \in \mathcal{P}(\mathcal{X})$").
- **Why the printed formula fails**: Scaling $\nu$ by $M > 0$ multiplies $\nu(X)$ linearly by $M$ while $D(\nu \Vert \mu)$ grows only as $O(M \log M)$, so $\sqrt{2\sigma^2 D(\nu \Vert \mu)} = O(\sqrt{M \log M})$ fails to dominate $\nu(X)$ for large $M$. Concretely, on $\mathrm{Bool}$ with $\mu = \tfrac{1}{2}\delta_{\mathrm{true}} + \tfrac{1}{2}\delta_{\mathrm{false}}$, $X(\mathrm{true}) = 1$, $X(\mathrm{false}) = -1$ (zero-mean and $(1/4)$-sub-Gaussian under $\mu$), and $\nu = 10\,\delta_{\mathrm{true}} \ll \mu$, one has $\nu(X) = 10$ whereas $D(\nu \Vert \mu) = 10 \log 20$ and $\sqrt{2 \cdot (1/4) \cdot 10 \log 20} = \sqrt{5 \log 20} < 4 < 10$.
- **Counterexample and formalization**:
  - Counterexample: [`Papers.arxiv_2202_03956.erratum2_corollary1_unnormalized_measure_counterexample`](Papers/arxiv_2202_03956/Errata.lean).
  - Amended theorem: [`Papers.arxiv_2202_03956.integral_le_sqrt_two_mul_klDiv_of_ne_top`](Papers/arxiv_2202_03956/Duality.lean) (with `[IsProbabilityMeasure ν]`).

### 3. Theorem$^\diamond$ (Eq. `(4)`, lines 174–184): Omitted Centering $\mu(f) = 0$

- **Compiled statement**: Theorem$^\diamond$ states that there exists $c$ such that for every $\lambda \in \mathbb{R}$ and every $1$-Lipschitz function $f$,
  $$\log \mu(\exp(\lambda f)) \le \frac{c\lambda^2}{2}$$
  if and only if $\mu$ satisfies $T_1(c)$.
- **Why the printed formula fails**: Adding a nonzero constant preserves the $1$-Lipschitz property while shifting $\log \mu(\exp(\lambda f))$ linearly in $\lambda$. For any metric space $\mathcal{X}$, any probability measure $\mu$, and any $c \in \mathbb{R}$, the constant $1$-Lipschitz function $f \equiv 1$ gives $\log \mu(\exp(\lambda f)) = \lambda$, which strictly exceeds $c\lambda^2 / 2$ at $\lambda = 1$ when $c \le 0$ and at $\lambda = 1 / (c + 1)$ when $c > 0$.
- **Counterexample and formalization**:
  - Counterexample: [`Papers.arxiv_2202_03956.erratum3_theoremDiamond_uncentered_lipschitz_counterexample`](Papers/arxiv_2202_03956/Errata.lean).
  - Amended theorems: [`Papers.arxiv_2202_03956.bobkovGotze_equivalence`](Papers/arxiv_2202_03956/Transport.lean) and [`Papers.arxiv_2202_03956.bobkovGotze_integral_exp_equivalence`](Papers/arxiv_2202_03956/Transport.lean) for centered functions $x \mapsto f(x) - \int y, f(y)\,d\mu$.

### 4. Theorem 2 (, lines 402–417): Omitted Nonnegativity $0 \le \psi(\nu)$

- **Compiled statement**: Theorem 2 assumes $\psi : \mathcal{M}(\mathcal{X}) \to \mathbb{R}$ and $\nu(f) \le {\phi^\star}^{-1}(\psi(\nu))$ for all $\nu$, concluding $\psi^\star(\lambda f) \le \phi(\lambda)$ for all $\lambda > 0$, without requiring $\psi(\nu) \ge 0$ (or $\phi(\lambda) \ge 0$).
- **Why the printed formula fails**: Because ${\phi^\star}^{-1}(t) = \inf\{s \ge 0 : \phi^\star(s) \ge t\}$ vanishes identically for $t \le 0$ whenever $\phi^\star(0) = 0$, taking $\phi(\lambda) = \lambda^2 / 2$, $f \equiv 0$, and the constant negative functional $\psi(\nu) = -1$ satisfies $\nu(f) = 0 \le 0 = {\phi^\star}^{-1}(\psi(\nu))$ for every $\nu \in \mathcal{M}(\mathrm{Bool})$, while $\psi^\star(1 \cdot f) = \sup_\nu (0 - (-1)) = 1 > 1/2 = \phi(1)$.
- **Counterexample and formalization**:
  - Counterexample: [`Papers.arxiv_2202_03956.erratum4_theorem2_negative_psi_counterexample`](Papers/arxiv_2202_03956/Errata.lean).
  - Amended theorems: [`Papers.arxiv_2202_03956.fenchelConjugate_ccSignedPairing_smul_le`](Papers/arxiv_2202_03956/Duality.lean) and [`Papers.arxiv_2202_03956.measureDual_smul_le`](Papers/arxiv_2202_03956/Duality.lean) assuming `∀ ν, 0 ≤ ψ ν` and `∀ lam > 0, 0 ≤ φ lam`.

### 5. Theorem 3 (, Eqs. `(25)`–`(27)`, lines 498–522): Omitted Centering / $\lambda > 0$ and Fixed-$c$ Converse Constant

- **Compiled statement**: Theorem 3 asserts that for $\mu \in \mathcal{P}_1(\mathcal{X})$ and $\beta > 1$, there exists $c$ such that for every $\lambda$ and every $1$-Lipschitz $f$,
  $$\mu(|\lambda f|^\beta) \le (c\lambda)^\beta$$
  if and only if for every $\nu \ll \mu$, $W_1(\mu, \nu) \le (\alpha c^\alpha H_\alpha(\nu \Vert \mu))^{1/\alpha}$ (and at $\beta = 2$, $W_1(\mu, \nu) \le \sqrt{c^2 2(\chi^2(\nu \Vert \mu) + 1)}$).
- **Why the printed formula fails**:
  1. Without $\mu(f) = 0$ and $\lambda > 0$, nonzero constant $1$-Lipschitz functions violate $\mu(|\lambda f|^\beta) \le (c\lambda)^\beta$, and negative $\lambda$ makes $(c\lambda)^\beta$ negative for odd integer $\beta$ (or undefined for non-integer $\beta$).
  2. In the proof (line 537), passing from $W_1(\mu, \nu) \le (\alpha c^\alpha H_\alpha(\nu \Vert \mu))^{1/\alpha}$ to $\mu(|f|^\beta) \le c^\beta$ requires testing against signed measures $\nu$ of both signs; restricting $\nu$ to probability measures $\nu \ll \mu$ bounds the positive part $\mu(\max(f, 0)^\beta) \le c^\beta$ and the negative part $\mu(\max(-f, 0)^\beta) \le c^\beta$ separately, yielding $\mu(|f|^\beta) \le 2 c^\beta$ (constant $2^{1/\beta} c$ on the moment side rather than the same fixed $c$). Specifically, for $\mu = \tfrac{1}{2}\delta_1 + \tfrac{1}{2}\delta_{-1}$ (`rademacherMeasure` on $\mathbb{R}$) and $c = 1/\sqrt{2}$, every probability measure $\nu \ll \mu$ satisfies $W_1(\mu, \nu) \le \sqrt{c^2(\chi^2(\nu \Vert \mu) + 1)}$ (and a fortiori $\le \sqrt{c^2 2(\chi^2(\nu \Vert \mu) + 1)}$), whereas the centered $1$-Lipschitz function $f(x) = x$ attains $\mu(f^2) = 1 > 1/2 = c^2$.
- **Counterexample and formalization**:
  - Counterexample: [`Papers.arxiv_2202_03956.erratum5_theorem3_fixed_const_converse_counterexample`](Papers/arxiv_2202_03956/Errata.lean).
  - Amended theorems: [`Papers.arxiv_2202_03956.wassersteinEDist_one_le_of_forall_lipschitzWith_integral_rpow`](Papers/arxiv_2202_03956/HellingerTransport.lean) (forward bound with constant `c`), [`Papers.arxiv_2202_03956.integral_rpow_le_two_mul_of_forall_wassersteinEDist_le`](Papers/arxiv_2202_03956/HellingerTransport.lean) (converse bound with sharp constant `2 ^ (1 / β) * c`), [`Papers.arxiv_2202_03956.exists_lipschitzWith_integral_rpow_iff_exists_wassersteinEDist_le`](Papers/arxiv_2202_03956/HellingerTransport.lean) (existential equivalence over `c ≥ 0`), and the $\beta = 2$ specialization [`Papers.arxiv_2202_03956.exists_lipschitzWith_integral_sq_iff_exists_wassersteinEDist_le_chiSqDiv`](Papers/arxiv_2202_03956/HellingerTransport.lean) with Rademacher calibration [`Papers.arxiv_2202_03956.exists_rademacherMeasure_chiSqDiv_sharp_witness`](Papers/arxiv_2202_03956/HellingerTransport.lean).

## Source & Attribution

- **Title**: *From Generalisation Error to Transportation-cost Inequalities and Back*
- **Author(s)**: Amedeo Roberto Esposito, Michael Gastpar
- **Copyright**: Copyright © 2022 Amedeo Roberto Esposito, Michael Gastpar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.03956 (`arXiv:2202.03956v3`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of every mathematical definition, theorem, corollary, remark, and example in Amedeo Roberto Esposito and Michael Gastpar, *From Generalisation Error to Transportation-cost Inequalities and Back* (`arXiv:2202.03956v3`, compiled source `conference_041818.tex`).

All declarations live inside `namespace Papers.arxiv_2202_03956` and are verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

## Module Map

| Module | Paper Section & Reference | Main Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2202_03956.lean`](Papers/arxiv_2202_03956/) | Umbrella export | Public re-export of all five formalization modules. |
| [`Duality.lean`](Papers/arxiv_2202_03956/Duality.lean) | Section II; Section III Theorem 1, Remark 1, Corollary 1; Section V Theorem 2 | `youngConjugate`, `halfLineGenInv`, `ccSignedPairing`, `integral_le_halfLineGenInv_youngConjugate`, `ccSignedPairing_le_halfLineGenInv_of_strongConvexOn`, `exists_theorem1_ccSignedPairing_witness`, `integral_le_sqrt_two_mul_klDiv_of_ne_top`, `fenchelConjugate_ccSignedPairing_smul_le`, `measureDual_smul_le`. |
| [`Transport.lean`](Papers/arxiv_2202_03956/Transport.lean) | Section II-A Definition 1 (`W_p`), Definition 2 (, `T_p(c)`), Theorem$^\diamond$ (Bobkov–Götze), Example 1 (discrete Hamming metric) | `wassersteinDist`, `wassersteinEDist_eq_iInf_lintegral_rpow`, `HasLpTransportEntropy`, `hasLpTransportEntropy_one_iff_hasTransportEntropy`, `bobkovGotze_equivalence`, `bobkovGotze_integral_exp_equivalence`, `two_mul_wassersteinEDist_one_eq_etvDist_of_discrete`, `hasTransportEntropy_hamming_unit_quarter`, `hasTransportEntropy_hamming_bool_quarter`. |
| [`HellingerTransport.lean`](Papers/arxiv_2202_03956/HellingerTransport.lean) | Section V-A Theorem 3 (, , Eqs. `(25)`–`(27)`) | `scaledHellingerIntegral`, `scaledHellingerIntegral_eq_fDiv`, `wassersteinEDist_one_le_of_forall_lipschitzWith_integral_rpow`, `integral_rpow_le_two_mul_of_forall_wassersteinEDist_le`, `exists_lipschitzWith_integral_rpow_iff_exists_wassersteinEDist_le`, `wassersteinEDist_one_le_sqrt_chiSqDiv`, `wassersteinEDist_one_le_sqrt_two_mul_chiSqDiv`, `exists_lipschitzWith_integral_sq_iff_exists_wassersteinEDist_le_chiSqDiv`, `exists_rademacherMeasure_chiSqDiv_sharp_witness`. |
| [`Generalization.lean`](Papers/arxiv_2202_03956/Generalization.lean) | Section II-B Definition 3; Section IV Corollaries 2–4 & Remark 3; Section IV-A (`\cite{ismi}`, `\cite{conditionalMI}`) | `populationRisk`, `empiricalRisk`, `genError`, `expectedGenError`, `algorithmJointMeasure`, `halfLineGenInv_div_nat`, `expectedGenError_le_halfLineGenInv_fDiv`, `hasSubgaussianMGF_empiricalRisk_sub_populationRisk`, `expectedGenError_le_sqrt_two_mul_mutualInfo_div`, `integral_sq_empiricalRisk_sub_populationRisk_le`, `expectedGenError_le_sqrt_two_mul_chiSqDiv_div`, `integral_sq_le_two_mul_exp_of_hasSubgaussianMGF`, `expectedGenError_le_average_sqrt_mutualInfo`, `expectedGenError_le_average_sqrt_chiSqDiv`, `supersampleGenError_le_integral_sqrt_cmi`, `supersampleGenError_le_integral_sqrt_condChiSq`, `exists_generalization_bound_witness`. |
| [`Errata.lean`](Papers/arxiv_2202_03956/Errata.lean) | Formalization notes verification (`arXiv:2202.03956v3`) | Formal counterexamples on canonical carriers for all five unamended statements documented in `## Formalization Notes`. |

## Scope & Mathematical Notes

- **Axiomatic foundation**: Every theorem and lemma in `Papers.arxiv_2202_03956` is proved from the foundational axioms of Lean 4 (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib`, `TauCeti`, and `PaperLib`.
- **Formalization notes & repairs**: Five statements in `arXiv:2202.03956v3` omit standard normalization/centering conditions or invert a primal rather than dual function as printed. Each unamended statement is refuted by an explicit, compiling counterexample in [`Errata.lean`](Papers/arxiv_2202_03956/Errata.lean), and the sharpened hypotheses under which the results hold are proved in [`Duality.lean`](Papers/arxiv_2202_03956/Duality.lean), [`Transport.lean`](Papers/arxiv_2202_03956/Transport.lean), and [`HellingerTransport.lean`](Papers/arxiv_2202_03956/HellingerTransport.lean); see `## Formalization Notes` for full details.
