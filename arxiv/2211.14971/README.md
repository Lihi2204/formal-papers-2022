# A Note on Squeezing Function and Its Generalizations (`arXiv:2211.14971`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A note on squeezing function and its generalizations*
- **Author(s)**: Naveen Gupta, Sanjay Kumar Pant
- **Copyright**: Copyright © 2022 Naveen Gupta, Sanjay Kumar Pant (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.14971 (`arXiv:2211.14971v2`); arXiv math.CV (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This repository directory contains a Lean 4 formalization of all definitions, propositions, remarks, corollaries, theorems, lemmas, and examples in Sections 1–4 of Naveen Gupta and Sanjay Kumar Pant, *A note on squeezing function and its generalizations* (`arXiv:2211.14971`, submitted November 27, 2022). Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Key highlights of the formalization include:

- **Self-contained proofs of external analytic ingredients**: Osgood's theorem and the holomorphic inverse function theorem on $\mathbb{C}^n$ (`HolomorphicInverse.lean`), the Rong–Yang identity $c_\Omega^*(0, z) = h_\Omega(z)$ (`CaratheodoryBharali.lean`), and Bharali's Lempert estimate $h_{d,\Omega}(z)^L \le \tanh l_\Omega(0, z)$ (`BharaliEstimate.lean`, `arXiv:0601107`, Theorem 1.6 Half A) are proved from scratch under standard Lean axioms.
- **Sharp circumradius analysis and Section 3 comparison theorems**: For general bounded convex $d$-balanced domains $\Omega \subseteq \mathbb{C}^n$ with even weights, $\Omega \subseteq \mathbb{B}^n(0, R)$ and $\Omega \subseteq \mathbb{B}^n(0, R + 1)$ fail (`ErrataSec3.lean`), while $\Omega \subseteq \mathbb{B}^n(0, \sqrt{2(1 - 1/(L+1))}\,R) \subseteq \mathbb{B}^n(0, \sqrt{2}\,R)$ holds universally and $\Omega \subseteq \mathbb{B}^n(0, R)$ holds when all weights $d_i$ are odd (`BharaliEstimate.lean`). Both the sharp unconditional forms, the $\sqrt{2}$ universal forms, and the explicit ball-inclusion / odd-weight forms of Proposition 3.2 and Corollary 3.3, together with HHR invariance and Theorem 3.4 (proved without assuming homogeneity), are established in `DBalancedComparison.lean`.
- **Source discrepancies & repairs**: Five source discrepancies documented in [Formalization Notes](#formalization-notes) are accompanied by formal refutations and counterexamples on genuine domains in [`ErrataSec3.lean`](Papers/arxiv_2211_14971/ErrataSec3.lean) and [`Errata.lean`](Papers/arxiv_2211_14971/Errata.lean), together with repaired theorems in [`BalancedComparison.lean`](Papers/arxiv_2211_14971/BalancedComparison.lean), [`DBalancedComparison.lean`](Papers/arxiv_2211_14971/DBalancedComparison.lean), and [`ComplexEllipsoid.lean`](Papers/arxiv_2211_14971/ComplexEllipsoid.lean).

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2211_14971.lean`](Papers/arxiv_2211_14971/) | Top-level entry point re-exporting all 11 formalization submodules. |
| [`Defs.lean`](Papers/arxiv_2211_14971/Defs.lean) | Univalent holomorphic maps $\mathcal{O}_u(D, \Omega)$, classical squeezing function $S_D$, `IsHHR`, $S_{\mathbb{B}^n}(z) = 1$, Minkowski functional $h_\Omega$, sublevels $\Omega(r)$, generalized squeezing function $S_D^\Omega$, and `IsGeneralizedHHR`. |
| [`DBalanced.lean`](Papers/arxiv_2211_14971/DBalanced.lean) | Weighted $d$-dilations, $d$-balanced domains (`IsDBalanced`), $d$-Minkowski functional $h_{d,\Omega}$, sublevels $\Omega^d(r)$, $d$-balanced squeezing function $S_{d,D}^\Omega$ (Definition 1.1), `IsDBalancedHHR`, Result 3.1, and Lemma 3.5. |
| [`HolomorphicInverse.lean`](Papers/arxiv_2211_14971/HolomorphicInverse.lean) | One-dimensional nonvanishing derivative of injective holomorphic functions, holomorphic inverse function theorem, and Osgood's theorem on $\mathbb{C}^n$. |
| [`CaratheodoryBharali.lean`](Papers/arxiv_2211_14971/CaratheodoryBharali.lean) | Inradius $\alpha(\Omega) = \mathrm{dist}(0, \partial\Omega)$, half-diameter $R(\Omega) = \frac{1}{2}\mathrm{diam}(\Omega)$, exact Carathéodory distance on balls, Rong–Yang identity $c_\Omega^*(0, z) = h_\Omega(z)$, and initial Lempert/Carathéodory bounds on $d$-balanced domains. |
| [`BalancedComparison.lean`](Papers/arxiv_2211_14971/BalancedComparison.lean) | Proposition 2.1, interior positivity `squeezingFunction_pos_of_isOpen_isBounded`, Remark 2.2 repair (`eq_ball_of_rel_sq_gensq_eq`, `eq_ball_of_rel_sq_gensq_eq_of_mem`), Corollary 2.3, and HHR invariance for $S_D^\Omega$. |
| [`BharaliEstimate.lean`](Papers/arxiv_2211_14971/BharaliEstimate.lean) | Sharp circumradius bounds $\Omega \subseteq \mathbb{B}^n(0, \sqrt{2(1 - 1/(L+1))}\,R)$ and $\Omega \subseteq \mathbb{B}^n(0, R)$ (odd weights), and Bharali's Lempert estimate $h_{d,\Omega}(z)^L \le \tanh l_\Omega(0, z)$. |
| [`DBalancedComparison.lean`](Papers/arxiv_2211_14971/DBalancedComparison.lean) | Proposition 3.2 (unconditional sharp-circumradius, $\sqrt{2}$, explicit ball-inclusion, and odd-weight forms), Corollary 3.3, HHR invariance for $S_{d,D}^\Omega$, and Theorem 3.4 (with corrected weight indices and without homogeneity). |
| [`ComplexEllipsoid.lean`](Papers/arxiv_2211_14971/ComplexEllipsoid.lean) | Complex ellipsoids $E(m)$, generalized complex ellipsoids $E(p, m)$, limit ellipsoids $E(p, \infty) = \mathbb{B}^{p_1} \times \dots \times \mathbb{B}^{p_k}$, homogeneity, inradius and half-diameter of $E(p, \infty)$, Lemma 4.1 (`lem_ellipsoid_radius_le`, `lem_ellipsoid_radius_sharp`), and Example 4.2 (`generalizedSqueezingFunction_ball_limitComplexEllipsoid`, polydisc specializations). |
| [`SupportDomain.lean`](Papers/arxiv_2211_14971/SupportDomain.lean) | Open convex $d$-balanced support-domain constructor (`supportDomain`), inradius/diameter bounds, and Cauchy–Fourier/Parseval helpers. |
| [`ErrataSec3.lean`](Papers/arxiv_2211_14971/ErrataSec3.lean) | Formal refutations of the literal $\alpha / P$ and $\alpha / R$ bounds in Proposition 3.2 and Corollary 3.3 (`erratum_prop_sq_dbal_{one,two}_false`, `erratum_cor_dbal_{one,two}_false`, `erratum_sec3_hypotheses_nonempty`). |
| [`Errata.lean`](Papers/arxiv_2211_14971/Errata.lean) | Compiling counterexamples on genuine domains in $\mathbb{C}^n$ for Remark 2.2, the intermediate scaling claim in Proposition 3.2(1), and the weight index typo in Theorem 3.4. |

## Source Correspondence

All line numbers refer to `main.tex` (`arXiv:2211.14971`):

- **Section 1 (`\section{introduction}`, lines 57–146)**:
  - $\mathcal{O}_u(D, \Omega)$: `univalentHolomorphicMaps` (`Defs.lean`)
  - $S_D(z)$, HHR, and $S_{\mathbb{B}^n}(z) = 1$: `squeezingFunction`, `IsHHR`, `squeezingFunction_ball_eq_one` (`Defs.lean`)
  - $h_\Omega(z)$, $\Omega(r)$, $S_D^\Omega(z)$, and generalized HHR: `minkowskiFunction`, `minkowskiFunction_eq_gauge`, `minkowskiSublevel`, `generalizedSqueezingFunction`, `IsGeneralizedHHR` (`Defs.lean`)
  - $d$-balanced domains, $h_{d,\Omega}(z)$, $\Omega^d(r)$, and **Definition 1.1** (, lines 117–126): `dBalancedDilate`, `IsDBalanced`, `isDBalanced_one_iff_balanced`, `dMinkowskiFunction`, `dMinkowskiSublevel`, `dBalancedSqueezingFunction`, `IsDBalancedHHR` (`DBalanced.lean`)
- **Section 2 (`\section{$S_D$ and $S_D^{\Omega}$}`, lines 149–283)**:
  - Carathéodory–Minkowski identity $c_\Omega^*(0, z) = h_\Omega(z)$ (line 160): `caratheodoryDistOn_zero_eq_minkowskiFunction` (`CaratheodoryBharali.lean`)
  - **Proposition 2.1** (, lines 162–210): `squeezingFunction_ge_of_generalizedSqueezingFunction`, `generalizedSqueezingFunction_ge_of_squeezingFunction`, `prop_rel_sq_gensq` (`BalancedComparison.lean`)
  - **Remark 2.2** (lines 213–217): `squeezingFunction_pos_of_isOpen_isBounded`, `eq_ball_of_rel_sq_gensq_eq`, `eq_ball_of_rel_sq_gensq_eq_of_mem` (`BalancedComparison.lean`)
  - **Corollary 2.3** (, lines 230–245): `cor_rel_gensq`, `isHHR_iff_isGeneralizedHHR`, `isGeneralizedHHR_iff_isGeneralizedHHR` (`BalancedComparison.lean`)
- **Section 3 (`\section{$S_D$ and $S_{d,D}^{\Omega}$}`, lines 284–458)**:
  - **Result 3.1** (, lines 287–297): `mem_iff_dMinkowskiFunction_lt_one`, `dMinkowskiFunction_dBalancedDilate`, `upperSemicontinuous_dMinkowskiFunction` (`DBalanced.lean`)
  - Carathéodory/Lempert bounds in terms of $h_{d,\Omega}$ (lines 298–300): `lempertDistOn_zero_le_artanh_dMinkowskiFunction`, `caratheodoryDistOn_zero_le_dMinkowskiFunction`, `caratheodoryDistOn_zero_ge_dMinkowskiFunction_pow` (`CaratheodoryBharali.lean`); `dMinkowskiFunction_pow_le_tanh_lempertDistOn`, `dMinkowskiFunction_pow_le_norm_div_innerBoundaryDist` (`BharaliEstimate.lean`)
  - **Proposition 3.2** (, lines 304–336): `prop_sq_dbal_one_uncond`, `prop_sq_dbal_one_sqrt_two`, `prop_sq_dbal_one_of_subset_ball`, `prop_sq_dbal_one_of_odd`, `prop_sq_dbal_two_uncond`, `prop_sq_dbal_two_sqrt_two`, `prop_sq_dbal_two_of_subset_ball`, `prop_sq_dbal_two_of_odd` (`DBalancedComparison.lean`)
  - **Corollary 3.3** (, lines 341–354): `cor_dbal_uncond`, `cor_dbal_sqrt_two`, `cor_dbal_of_subset_ball`, `cor_dbal_of_odd`, `isHHR_iff_isDBalancedHHR`, `isDBalancedHHR_iff_isDBalancedHHR` (`DBalancedComparison.lean`)
  - **Theorem 3.4** (, lines 394–403, 419–457): `thm_analogue` (`DBalancedComparison.lean`)
  - **Lemma 3.5** (, lines 407–417): `dMinkowskiFunction_dMinkowskiSublevel` (`DBalanced.lean`)
- **Section 4 (`\section{generalized squeezing function for complex ellipsoid}`, lines 459–524)**:
  - Complex ellipsoids $E(m)$, $E(p, m)$, and $E(p, \infty)$ (lines 460–488): `complexEllipsoid`, `complexEllipsoid_one_eq_ball`, `complexEllipsoid_top_eq_polydisc`, `convex_complexEllipsoid`, `generalizedComplexEllipsoid`, `limitComplexEllipsoid`, `isHomogeneous_limitComplexEllipsoid`, `innerBoundaryDist_limitComplexEllipsoid`, `halfDiam_limitComplexEllipsoid` (`ComplexEllipsoid.lean`)
  - **Lemma 4.1** (, lines 491–507): `lem_ellipsoid_radius_le`, `lem_ellipsoid_radius_sharp` (`ComplexEllipsoid.lean`)
  - **Example 4.2** (lines 509–523): `generalizedSqueezingFunction_ball_limitComplexEllipsoid`, `generalizedSqueezingFunction_ball_polydisc`, `generalizedSqueezingFunction_ball_complexEllipsoid_top`, `generalizedSqueezingFunction_ball_unitPolydisc` (`ComplexEllipsoid.lean`)

## Formalization Notes

This section records five statement and proof discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:2211.14971`, submitted November 27, 2022) during formalization in Lean 4, together with refutations and counterexamples verified in [`Errata.lean`](Papers/arxiv_2211_14971/Errata.lean) and [`ErrataSec3.lean`](Papers/arxiv_2211_14971/ErrataSec3.lean) and repaired statements in [`BalancedComparison.lean`](Papers/arxiv_2211_14971/BalancedComparison.lean), [`BharaliEstimate.lean`](Papers/arxiv_2211_14971/BharaliEstimate.lean), [`DBalancedComparison.lean`](Papers/arxiv_2211_14971/DBalancedComparison.lean), and [`ComplexEllipsoid.lean`](Papers/arxiv_2211_14971/ComplexEllipsoid.lean).

---

### 1. Radius Normalization in Remark 2.2

- **Source location**: Section 2, Remark 2.2 (`main.tex`, lines 213–217):
  > "The two inequalities in the above theorem can not be attained simultaneously unless $\Omega = \mathbb{B}^n$. To see this, note that the two inequalities are attained simultaneously only when $\alpha = R$."
- **Discrepancy**:
  In Proposition 2.1, $D \subseteq \mathbb{C}^n$ is a bounded domain with $a \in D$ (which ensures $S_D(a) > 0$, proved in `squeezingFunction_pos_of_isOpen_isBounded`), and $\Omega \subseteq \mathbb{C}^n$ is an arbitrary bounded, balanced, convex domain without a normalization fixing $\alpha = \mathrm{dist}(0, \partial\Omega) = 1$ or $R = \frac{1}{2}\mathrm{diam}(\Omega) = 1$. Simultaneous equality in Proposition 2.1(1)–(2) implies $\alpha = R$, which characterizes concentric Euclidean balls $\Omega = \mathbb{B}^n(0, R)$ of arbitrary radius $R > 0$; $\Omega = \mathbb{B}^n = \mathbb{B}^n(0, 1)$ holds only under the additional normalization $R = 1$ (equivalently $\alpha = 1$).
- **Lean counterexample**:
  `Papers.arxiv_2211_14971.erratum_remark_ball_radius_two` in [`Errata.lean`](Papers/arxiv_2211_14971/Errata.lean) constructs $D = \mathbb{B}^n$ and $\Omega = \mathbb{B}^n(0, 2)$ in $\mathbb{C}^n$ ($n \ge 1$), verifying all standing domain assumptions on $D$ and $\Omega$, $\alpha(\Omega) = R(\Omega) = 2$, and $S_D(0) = 1 = S_D^\Omega(0)$, so both inequalities in Proposition 2.1 hold with equality at $0 \in D$ while $\Omega \ne \mathbb{B}^n$.
- **Repaired formalization**:
  `Papers.arxiv_2211_14971.squeezingFunction_pos_of_isOpen_isBounded`, `Papers.arxiv_2211_14971.eq_ball_of_rel_sq_gensq_eq`, and `Papers.arxiv_2211_14971.eq_ball_of_rel_sq_gensq_eq_of_mem` in [`BalancedComparison.lean`](Papers/arxiv_2211_14971/BalancedComparison.lean) prove that for any bounded open domain $D$, $a \in D$, and open, nonempty, bounded, balanced $\Omega$, simultaneous attainment implies $\alpha(\Omega) = R(\Omega)$ and $\Omega = \mathbb{B}^n(0, R(\Omega))$.

---

### 2. Circumradius Constants in Proposition 3.2 and Corollary 3.3

- **Source location**: Section 3, Proposition 3.2 (, `main.tex`, lines 304–313, 320) and Corollary 3.3 (, lines 341–350).
- **Discrepancy**:
  When $\Omega \subseteq \mathbb{C}^n$ is balanced ($d = (1, \dots, 1)$), symmetry $z \in \Omega \implies -z \in \Omega$ gives $\Omega \subseteq \mathbb{B}^n(0, R)$ where $R = \frac{1}{2}\mathrm{diam}(\Omega)$. For a general $d$-balanced convex domain with an even weight $d_i$, $-z$ need not lie in $\Omega$: only the sharp circumradius inclusion
  $$\Omega \subseteq \mathbb{B}^n\!\left(0, \sqrt{2\left(1 - \frac{1}{L + 1}\right)}\, R\right) \subseteq \mathbb{B}^n(0, \sqrt{2}\, R) \qquad (L = \max_{1 \le i \le n} d_i)$$
  holds unconditionally (while $\Omega \subseteq \mathbb{B}^n(0, R)$ holds when every $d_i$ is odd). Consequently, Proposition 3.2(1) ($S_D(a) \ge \frac{\alpha}{R + 1} S_{d,D}^\Omega(a)^L$), Proposition 3.2(2) ($S_{d,D}^\Omega(a) \ge \frac{\alpha}{R} S_D(a)$), and both parts of Corollary 3.3 fail in full generality without $\Omega \subseteq \mathbb{B}^n(0, R)$ / $\Omega \subseteq \mathbb{B}^n(0, R + 1)$.
- **Lean refutations**:
  [`ErrataSec3.lean`](Papers/arxiv_2211_14971/ErrataSec3.lean) (building on the open convex $d$-balanced support-domain constructor in [`SupportDomain.lean`](Papers/arxiv_2211_14971/SupportDomain.lean)) formalizes explicit finite-witness convex $d$-balanced domains in $\mathbb{C}^2$ satisfying all standing assumptions (`erratum_sec3_hypotheses_nonempty`) and proves literal negations of all four inequalities:
  - `erratum_prop_sq_dbal_one_false` (using $D = \Omega = 100\,K_1$ with $d = (2, 5)$),
  - `erratum_prop_sq_dbal_two_false` (using $D = \mathbb{B}^2$, $\Omega = K_0$ with $d = (1, 2)$),
  - `erratum_cor_dbal_one_false` and `erratum_cor_dbal_two_false` (combining $K_0$ with $\mathbb{B}^2(0, 200)$).
- **Repaired formalization**:
  [`BharaliEstimate.lean`](Papers/arxiv_2211_14971/BharaliEstimate.lean) proves the sharp circumradius inclusions `subset_ball_sqrt_one_sub_inv_mul_halfDiam`, `subset_ball_sqrt_two_mul_halfDiam`, and `subset_ball_halfDiam_of_odd`. [`DBalancedComparison.lean`](Papers/arxiv_2211_14971/DBalancedComparison.lean) proves four variants of Proposition 3.2 and Corollary 3.3:
  1. Sharp-circumradius unconditional bounds with denominator $\sqrt{2(1 - 1/(L+1))}\, R$ (`prop_sq_dbal_one_uncond`, `prop_sq_dbal_two_uncond`, `cor_dbal_uncond`).
  2. Universal $\sqrt{2}\, R$ bounds (`prop_sq_dbal_one_sqrt_two`, `prop_sq_dbal_two_sqrt_two`, `cor_dbal_sqrt_two`).
  3. Original $R$ and $P = R + 1$ constants under the explicit ball-inclusion hypotheses $\Omega \subseteq \mathbb{B}^n(0, R)$ and $\Omega \subseteq \mathbb{B}^n(0, P)$ (`prop_sq_dbal_one_of_subset_ball`, `prop_sq_dbal_two_of_subset_ball`, `cor_dbal_of_subset_ball`).
  4. Original $R$ (and hence $P$) constants when every weight $d_i$ is odd (`prop_sq_dbal_one_of_odd`, `prop_sq_dbal_two_of_odd`, `cor_dbal_of_odd`).

  Moreover, `isHHR_iff_isDBalancedHHR` and `isDBalancedHHR_iff_isDBalancedHHR` hold unconditionally.

---

### 3. Intermediate Weighted-Scaling Estimate in the Proof of Proposition 3.2(1)

- **Source location**: Section 3, proof of Proposition 3.2(1) (, `main.tex`, lines 317–334).
- **Discrepancy**:
  Given $f \in \mathcal{O}_u(D, \Omega)$ with $f(a) = 0$ and $\Omega^d(r) \subseteq f(D)$, the proof defines the weighted $d$-dilation
  $$g(z) := \delta_{1/P}^d(f(z)) = \left(\frac{f_1(z)}{P^{d_1}}, \dots, \frac{f_n(z)}{P^{d_n}}\right), \qquad P = R + 1 > 1,$$
  and claims on line 323 that $\Omega^d\left(\frac{\alpha r^L}{P}\right) \subseteq g(D)$, deducing on lines 331–333 from $h_{d,\Omega}(z)^L \le \frac{1}{\alpha}|z| < r^L$ that $h_{d,\Omega}(z) < \frac{\alpha r}{P}$ and hence $z \in g(D)$. However, by Result 3.1(2), $h_{d,\Omega}(\delta_P^d(z)) = P\, h_{d,\Omega}(z)$, so $\delta_P^d(z) \in \Omega^d(r) \iff h_{d,\Omega}(z) < r / P$ (and $\delta_{1/P}^d(\Omega^d(r)) = \Omega^d(r / P)$); whenever $\alpha > 1$, $\frac{\alpha r^L}{P}$ and $\frac{\alpha r}{P}$ can exceed $\frac{r}{P}$, so $z \in \Omega^d(\alpha r^L / P)$ does not yield $\delta_P^d(z) \in \Omega^d(r)$ or $z \in g(D)$, and line 331 itself only gives $h_{d,\Omega}(z) < r$.
- **Lean counterexample**:
  `Papers.arxiv_2211_14971.erratum_prop_sq_dbal_intermediate_step` in [`Errata.lean`](Papers/arxiv_2211_14971/Errata.lean) exhibits $D = \Omega = \mathbb{B}^2(0, 10) \subseteq \mathbb{C}^2$ with weight $d = (2, 2)$ ($L = 2$), $f = \mathrm{id}$, and $r = 1$, where $\alpha(\Omega) = R(\Omega) = 10$, $P = 11$, and $\Omega^d(1) \subseteq f(D)$: for $z = (8, 0)$, we have $z \in \Omega^d(\alpha r^L / P) = \Omega^d(10/11)$, yet $\delta_P^d(z) = (968, 0) \notin \Omega^d(1)$ and $z \notin g(D)$.
- **Repaired formalization**:
  In [`DBalancedComparison.lean`](Papers/arxiv_2211_14971/DBalancedComparison.lean) (`prop_sq_dbal_one_core` and its four specializations), replacing the weighted dilation $\delta_{1/P}^d \circ f$ by the linear scaling $g(z) := R_0^{-1} f(z)$ (for any circumradius bound $\Omega \subseteq \mathbb{B}^n(0, R_0)$) yields $\mathbb{B}^n(0, \alpha r^L / R_0) \subseteq g(D)$ directly from `dMinkowskiFunction_pow_le_norm_div_innerBoundaryDist`.

---

### 4. Weight Index Typo in Theorem 3.4

- **Source location**: Section 3, Theorem 3.4 (, `main.tex`, lines 394–403 and line 425):
  > 1. $S_{d', D}^{\Omega_2}(z) \ge S_{d, \Omega_1}^{\Omega_2}(0)\, S_{d, D}^{\Omega_1}(z)^L$,
  > 2. $S_{d, D}^{\Omega_1}(z) \ge S_{d', \Omega_2}^{\Omega_1}(0)\, S_{d', D}^{\Omega_2}(z)^{L'}$,
  >
  > and line 425: "Let $\alpha = S_{d, \Omega_1}^{\Omega_2}(0)$, then using Theorem 4.6 of [6], there exists an injective holomorphic map $g : \Omega_1 \to \Omega_2$ with $g(0) = 0$ such that $\Omega_2^{d'}(\alpha) \subseteq g(\Omega_1)$."
- **Discrepancy**:
  By Definition 1.1 (`main.tex` lines 117–126), the weight index in $S_{w, X}^Y$ belongs to the $w$-balanced target domain $Y$ via the sublevel $\Omega_Y^w(\alpha)$. Because $\Omega_2$ is $d'$-balanced and $\Omega_1$ is $d$-balanced, $\Omega_2^{d'}(\alpha) \subseteq g(\Omega_1)$ requires $\alpha = S_{d', \Omega_1}^{\Omega_2}(0)$ (with weight $d'$) in (1), and symmetrically $S_{d, \Omega_2}^{\Omega_1}(0)$ (with weight $d$) in (2).
- **Lean counterexample**:
  `Papers.arxiv_2211_14971.erratum_thm_analogue_weight_index` in [`Errata.lean`](Papers/arxiv_2211_14971/Errata.lean) evaluates both expressions for the bounded convex homogeneous domains $D = \Omega_1 = \mathbb{B}^2$ ($d = (1, 2)$, $L = 2$) and $\Omega_2 = \mathbb{D}^2$ ($d' = (1, 1)$) at $z = 0$: here $S_{d', D}^{\Omega_2}(0) = 1/\sqrt{2}$ and $S_{d, D}^{\Omega_1}(0) = 1$, while $S_{d, \Omega_1}^{\Omega_2}(0) \ge 3/4 > 1/\sqrt{2}$, so the inequality with $S_{d, \Omega_1}^{\Omega_2}(0)$ fails.
- **Repaired formalization**:
  `Papers.arxiv_2211_14971.thm_analogue` in [`DBalancedComparison.lean`](Papers/arxiv_2211_14971/DBalancedComparison.lean) proves Theorem 3.4 with the corrected weight indices $S_{d', \Omega_1}^{\Omega_2}(0)$ in (1) and $S_{d, \Omega_2}^{\Omega_1}(0)$ in (2), without even requiring homogeneity of $\Omega_1$ and $\Omega_2$.

---

### 5. Inequality Direction Typo in the Final Line of Example 4.2

- **Source location**: Section 4, proof of Example 4.2 (`main.tex`, lines 520–521):
  > "On the other hand, using Lemma \ref{lem:E}, we get $S_D^{\Omega}(z)\geq \dfrac{1}{\sqrt{k}}$."
- **Discrepancy**:
  Lemma 4.1 bounds every admissible radius $r > 0$ from above by $r \le \frac{1}{\sqrt{k}}$, which yields the upper bound $S_D^\Omega(z) \le \frac{1}{\sqrt{k}}$ (combining with the lower bound $S_D^\Omega(z) \ge \frac{1}{\sqrt{k}}$ on line 519 to conclude $S_D^\Omega(z) = \frac{1}{\sqrt{k}}$). Line 521 prints $\ge$ in place of $\le$.
- **Repaired formalization**:
  `Papers.arxiv_2211_14971.generalizedSqueezingFunction_ball_limitComplexEllipsoid` in [`ComplexEllipsoid.lean`](Papers/arxiv_2211_14971/ComplexEllipsoid.lean) proves the upper bound $S_{\mathbb{B}^n}^{E(p, \infty)}(z) \le \frac{1}{\sqrt{k}}$ from `lem_ellipsoid_radius_le` and combines it with the lower bound to obtain $S_{\mathbb{B}^n}^{E(p, \infty)}(z) = \frac{1}{\sqrt{k}}$.
