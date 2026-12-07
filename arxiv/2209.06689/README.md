# A Newman Type Bound for $L_p[-1,1]$-Means of the Logarithmic Derivative of Polynomials Having All Zeros on the Unit Circle

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Mikhail A. Komarov, *A Newman type bound for $L_p[-1,1]$-means of the logarithmic derivative of polynomials having all zeros on the unit circle*, `arXiv:2209.06689` (`main.tex`).

None.

## Source & Attribution

- **Title**: *A Newman type bound for $L_p[-1,1]$-means of the logarithmic derivative of polynomials having all zeros on the unit circle*
- **Author(s)**: Mikhail A. Komarov
- **Copyright**: Copyright © 2023 Mikhail A. Komarov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.06689 (`arXiv:2209.06689v1`); DOI: https://doi.org/10.1007/s00365-023-09622-8; *Constructive Approximation* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all definitions, auxiliary lemmas, main theorems, sharpness estimates, remarks, and Turán-type corollaries from `arXiv:2209.06689` (`main.tex`), proved unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Theorem 1 (`Papers.arxiv_2209_06689.theorem1_lintegral_weighted_gt`, `theorem1_lintegral_gt`, `theorem1_integral_gt_of_integrableOn`)**: For every $n \ge 1$, every $n$-tuple $z_1, \dots, z_n \in \mathbb{C}$ with $|z_k| = 1$, and every $p > 0$,
  $$\int_{-1}^1 |g_n(x)|^p\,dx > \int_{-1}^1 |g_n(x)|^p |x|^p\,dx > C_p n^{p-1}, \qquad C_p = \frac{3 p^p (p+1)^{1-p}}{2^{p+5}(1+2p)^2},$$
  formulated both via extended Lebesgue integrals (`ℝ≥0∞`, valid unconditionally even when a pole lies at $\pm 1$ and $p \ge 1$) and via Bochner integrals (`ℝ`) whenever $|g_n(x)|^p$ is integrable on $[-1, 1]$. Specializing to $p = 1$ yields the interval bound $> 1/192$ (`newman_interval_lintegral_gt`) and Newman's unit-disk area bound $> \pi/192$ (`newman_disk_area_bound`).
- **Theorem 2 (`Papers.arxiv_2209_06689.theorem2_measure_inter_ge`, `theorem2_measure_ge`) & Remark 4 (`remark4_exists_interval_subset`)**: For $n \ge 1$, $|z_k| = 1$, and $0 < \delta < 1/2$, the superlevel set $E_\delta(g_n) = \{x \in [-1, 1] : |\mathrm{Re}(x g_n(x))| \ge \delta n\}$ satisfies $\mu(E_\delta(g_n) \cap \Delta_{n,\delta}) \ge K(\delta) n^{-1}$ with $K(\delta) = \frac{3(1-2\delta)}{32(1+2\delta)^2}$ and contains an open interval $(\alpha, \beta) \subseteq \Delta_{n,\delta}$ of length at least $\frac{1}{2} K(\delta) n^{-1}$.
- **Sharpness & Remark 1 (`extremal_poles_on_sphere`, `extremal_lp_upper_bound`, `extremal_measure_upper_bound`, `remark1_extremal_measure_zero`)**: For the extremal logarithmic derivative $\tilde{g}_n(x) = n x^{n-1}/(x^n + i)$, establishes the matching $O(n^{p-1})$ and $O(n^{-1})$ upper bounds for $0 < \delta < 1/2$ and $\mu(E_\delta(\tilde{g}_n)) = 0$ for $\delta \ge 1/2$.
- **Section 2 Poisson Kernel Lemmas (`lemma1_poisson_ge`, `lemma1_volume_SStar_gt`, `lemma2_poisson_lt`)**: Level-set lower and upper bounds for the unit Poisson kernel $P(v; x)$ governed by the threshold function $T(h) = \sqrt{1 + \rho^2 - 2\rho/h}$.
- **Remarks 2–3 & Corollaries 1–2 (`remark2_govorov_lapenko`, `remark2_komarov2019_halfDisk_turan`, `remark2_erdelyi2020_turan`, `remark3_endpoint_measure_pos`, `corollary1_unitDisk_turan`, `corollary2_unitDisk_signed_turan`)**: Harmonic weak-type $(1,1)$ Govorov–Lapenko bound, Komarov's 2019 half-disk Turán inequality, Erdélyi's 2020 Turán inequality for polynomials with at least $n - k$ roots in the upper half-disk ($1 \le k \le 10^{-5} n$), endpoint measure positivity on $[-1, 0]$ and $[0, 1]$, and uniform Turán lower bounds $\|p_n'\| \ge \frac{1}{4}\|p_n\|$ and $\|p_n'\| \ge \max\{\frac{1}{4}, \frac{1}{900}\sqrt{\frac{\max\{n^+, n^-\} + n_0}{2\min\{n^+, n^-\} + 1}}\}\|p_n\|$ for polynomials with all roots in the closed unit disk.

## Module Map

- `Papers/arxiv_2209_06689.lean`: Root umbrella module importing all paper modules.
- `Papers/arxiv_2209_06689/Basic.lean`: Unit-circle logarithmic derivative sum `unitCircleLogDeriv`, nodal polynomial bridge `exists_unitCirclePoles_of_roots_on_sphere`, unit Poisson kernel `unitPoissonKernel`, Poisson identity, threshold `komarovT`, and core sets and constants.
- `Papers/arxiv_2209_06689/PoissonLevelSets.lean`: Section 2 level-set lemmas (Lemma 1 and Lemma 2).
- `Papers/arxiv_2209_06689/MeasureBound.lean`: Section 3 superlevel measure estimate (Theorem 2), open subinterval concentration (Remark 4), and extremal sharpness (Remark 1).
- `Papers/arxiv_2209_06689/NewmanBound.lean`: Theorem 1 (`L_p[-1,1]` lower bounds), `p = 1` interval and disk area bounds, and `L_p` sharpness bound.
- `Papers/arxiv_2209_06689/TuranCorollaries.lean`: Remarks 2–3 and Corollaries 1–2.
- `PaperLib/Analysis/Polynomial/HalfDiskTuran/WeakType.lean`: Reusable lower-half-plane Cayley transform, harmonic weak-type $(1,1)$ boundary inequality on $[-1, 1]$, Govorov–Lapenko inequality, and unconditional weak-type $(1,1)$ upper-tail inequality for polynomial logarithmic derivatives.
