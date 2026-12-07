# Minimal Subsystems of Given Mean Dimension in Bernstein Spaces (`arXiv:2204.03902`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This file logs mathematical statements and explicit formulas in the compiled source (`main.tex`, `arXiv:2204.03902`) that do not hold as stated under the paper's standing assumptions, together with compiling Lean 4 counterexamples and adjusted formulations.

---

### 1. Missing upper bound $\varepsilon \le 1$ in Lemma 2.1 (`main.tex:460-465`)

- **Compiled statement**: Lemma 2.1 asserts that $\mathrm{Widim}_\varepsilon([0, 1]^l, \|\cdot\|_\infty) = l$ "for any $\varepsilon > 0$ and any positive integer $l$".
- **Counterexample** (`Papers.arxiv_2204_03902.lemma2_1_counterexample_gt_one` in `Papers/arxiv-2204.03902/SubshiftTower.lean`): Take $\varepsilon = 2 > 0$ and $l = 1$. Since $\mathrm{diam}([0, 1]^1, \|\cdot\|_\infty) = 1 < 2$, the constant map $[0, 1]^1 \to \mathrm{PUnit}$ is a $2$-embedding into a $0$-dimensional space, yielding $\mathrm{Widim}_2([0, 1]^1, \|\cdot\|_\infty) = 0 \ne 1$.
- **Repair** (`Papers.arxiv_2204_03902.lemma2_1_widim_unitCube`): Add the standard hypothesis $\varepsilon \le 1$, so $0 < \varepsilon \le 1$ and $1 \le l$ imply $\mathrm{Widim}_\varepsilon([0, 1]^l, \|\cdot\|_\infty) = l$.

---

### 2. Real codomain instead of complex codomain in Corollary 2.4 (`main.tex:489-493`)

- **Compiled statement**: Corollary 2.4 asserts that for $u, v \in \mathbb{N}$ and $t_1 < t_2$ with $\frac{v}{u} + 1 < t_2 - t_1$, there exists a *real-valued* rapidly decreasing function $f : \mathbb{R} \to \mathbb{R}$ band-limited in $[t_1, t_2]$ satisfying $f(0) = 1$ and $f(\frac{u}{v} n) = 0$ for all $n \in \mathbb{Z} \setminus \{0\}$.
- **Counterexample** (`Papers.arxiv_2204_03902.cor2_4_real_counterexample` in `Papers/arxiv-2204.03902/SamplingAndInterpolation.lean`): Take $u = v = 1$, $t_1 = 1$, and $t_2 = 4$, which satisfy $1/1 + 1 < 4 - 1$. Because real-valued functions satisfy $\mathrm{supp}(\mathcal{F} f) = -\mathrm{supp}(\mathcal{F} f)$, any real-valued Schwartz function band-limited in $[1, 4]$ has spectral support contained in $[1, 4] \cap [-4, -1] = \emptyset$, forcing $f = 0$ and $f(0) \ne 1$. Notice also that the proof (`main.tex:499`) constructs a complex-valued function $g(\frac{v}{u} x) e^{2\pi i x x_0}$ and Section 3 (`main.tex:630`) applies the corollary to a complex-valued function $f : \mathbb{R} \to \mathbb{C}$.
- **Repair** (`Papers.arxiv_2204_03902.cor2_4_interpolation` and `cor2_4_interpolation_paper`): State the conclusion for complex-valued Schwartz functions $f : \mathcal{S}(\mathbb{R}, \mathbb{C})$ (and note that $\frac{v}{u} < t_2 - t_1$ suffices).

---

### 3. Unsatisfiable $+1$ margin and integer-positivity assumption in parameter choice (`main.tex:512`)

- **Compiled statement**: At the start of the proof of Main Theorem 1 (1) (`main.tex:510-512`), the text fixes $p, q \in \mathbb{N}$ and $\varepsilon_0, c \in \mathbb{R}$ satisfying $\frac{s}{2} < \frac{q}{p} < b - a$, $0 < \varepsilon_0 < b - a$, $a < c < a + \frac{\varepsilon_0}{2}$, $\frac{q}{p} + \varepsilon_0 + 1 < b - a$, and $c p \in \mathbb{N}$.
- **Counterexample** (`Papers.arxiv_2204_03902.erratum_param_overshoot` in `Papers/arxiv-2204.03902/MainResults.lean`): For $a = 0$, $b = 1/2$, and $s = 1/2$ (valid hypotheses $a < b$ and $0 \le s < 2(b - a)$), positivity of $p, q, \varepsilon_0$ makes $\frac{q}{p} + \varepsilon_0 + 1 > 1 > \frac{1}{2} = b - a$, so no parameters satisfy $\frac{q}{p} + \varepsilon_0 + 1 < b - a$ (nor can $c p \in \mathbb{N}$ hold when $b \le 0$). In addition, $H$ is injective on $\mathbb{Z}_p$ only when $p \nmid c p$.
- **Repair** (`SignalParams`, `exists_signalParams` in `Papers/arxiv-2204.03902/SubshiftTower.lean`): Replace $\frac{q}{p} + \varepsilon_0 + 1 < b - a$ with the sharp bandwidth margin $\frac{q}{p} + \varepsilon_0 < b - a$ (which suffices for complex lattice interpolation on $[a + \varepsilon_0, b]$), and take $c = m / p$ with $m \in \mathbb{Z}$ and $p \nmid m$.

---

### 4. Opposite frequency sign in the carrier wave $H$ (`main.tex:666, 740`)

- **Compiled statement**: Line 666 defines $H : \mathbb{Z}_p \to \mathcal{B}^{\mathbb{C}}([a, a + \frac{\varepsilon_0}{2}])$ by $H(i)(x) = e^{-2\pi i c (x + i)}$, and line 740 asserts that $e^{-2\pi i c x} \in \mathcal{B}^{\mathbb{C}}([a, a + \frac{\varepsilon_0}{2}])$ for $c \in (a, a + \frac{\varepsilon_0}{2})$.
- **Counterexample** (`Papers.arxiv_2204_03902.erratum_carrier_sign` in `Papers/arxiv-2204.03902/MainResults.lean`): Under the paper's Fourier transform convention $\mathcal{F}(f)(\xi) = \int_{-\infty}^{+\infty} e^{-2\pi i t \xi} f(t)\,dt$ (`main.tex:383`), the complex exponential $x \mapsto e^{-2\pi i c x}$ has distributional Fourier transform $\delta_{-c}$ supported at $\{-c\}$, not $\{+c\}$. For $a = 1$, $\varepsilon_0 = 1/2$, and $c = 9/8 \in (1, 5/4)$, $x \mapsto e^{-2\pi i (9/8) x}$ fails to be band-limited on $[1, 5/4]$ (since $\{-9/8\}$ is disjoint from $[1, 5/4]$ and the function is nonzero).
- **Repair** (`carrierWave` in `Papers/arxiv-2204.03902/SignalEmbedding.lean`): Use $H(i)(x) = e^{+2\pi i c (x + i)}$, whose distributional Fourier support is $\{+c\} \subseteq [a, a + \frac{\varepsilon_0}{2}]$.

---

### 5. Unrescaled sampling codomain $[0, 1]^{\mathbb{Z}}$ in the proof of Main Theorem 2 (`main.tex:894`)

- **Compiled statement**: In the proof of Main Theorem 2 (`main.tex:894`), the embedding map $H_1 : \mathcal{B}([-a/2, a/2]) \to [0, 1]^{\mathbb{Z}}$ is defined by $H_1(f) = (f(n))_{n \in \mathbb{Z}}$.
- **Counterexample** (`Papers.arxiv_2204_03902.erratum_unit_range` in `Papers/arxiv-2204.03902/MainResults.lean`): Because $\mathcal{B}([-a/2, a/2])$ consists of band-limited functions satisfying $\|f\|_{L^\infty} \le 1$, their values lie in $[-1, 1]$ rather than $[0, 1]$. For $a = 1/2$, the constant function $-1$ belongs to $\mathcal{B}([-1/4, 1/4])$ with $(-1)(0) = -1 \notin [0, 1]$.
- **Repair** (`sampleToUnitCube` in `Papers/arxiv-2204.03902/MainResults.lean`): Compose with the affine homeomorphism $[-1, 1] \to [0, 1]$ via $H_1(f) = \bigl((f(n) + 1)/2\bigr)_{n \in \mathbb{Z}}$, which preserves continuity, injectivity (by oversampled uniqueness applied to $(f_1 - f_2)/2$), and shift equivariance.

## Source & Attribution

- **Title**: *Minimal subsystems of given mean dimension in Bernstein spaces*
- **Author(s)**: Jianjie Zhao
- **Copyright**: Copyright © 2023 Jianjie Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.03902v1 (`arXiv:2204.03902v1`); DOI: https://doi.org/10.1007/s10884-022-10245-z; Journal of Dynamics and Differential Equations
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a formalization in Lean 4 of Jianjie Zhao's paper *Minimal subsystems of given mean dimension in Bernstein spaces* (`main.tex`, `arXiv:2204.03902`).

All definitions, constructions, intermediate lemmas, claims, and theorems in Sections 1–3 of `main.tex` are formalized without `sorry` and verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Main Theorem 1 (1)** (`Papers.arxiv_2204_03902.mainTheorem1_part1`, `main.tex:408`): For any real numbers $a < b$ and $0 \le s < 2(b - a)$, there exists a minimal closed shift-invariant subsystem $(X, \sigma)$ of $(\mathcal{B}^{\mathbb{C}}([a, b]), \sigma)$ with topological mean dimension $s$.
- **Main Theorem 1 (2)** (`Papers.arxiv_2204_03902.mainTheorem1_part2`, `main.tex:410`): For any $c > 0$ and $0 \le t < 2c$, there exists a minimal closed shift-invariant subsystem $(X, \sigma)$ of $(\mathcal{B}([-c, c]), \sigma)$ with topological mean dimension $t$.
- **Main Theorem 1** (`Papers.arxiv_2204_03902.mainTheorem1`, `main.tex:405-412`): Combined statement of parts (1) and (2).
- **Main Theorem 2** (`Papers.arxiv_2204_03902.mainTheorem2`, `main.tex:415-417`): For any $0 \le a < 1$ and $0 \le r < a$, there exists a minimal topological dynamical system $(X, T)$ of mean dimension $r$ embedding dynamically into both $(\mathcal{B}([-a/2, a/2]), \sigma)$ and $([0, 1]^{\mathbb{Z}}, \sigma)$.

The formalization builds directly on canonical reusable components from `PaperLib` and `Mathlib`, including tempered-distribution band-limitation and Bernstein spaces (`PaperLib.Analysis.Fourier.BernsteinSpace`), oversampled uniqueness and Schwartz interpolation (`PaperLib.Analysis.Fourier.BernsteinSampling`), topological covering and Gromov width dimension (`PaperLib.Topology.Dimension.CoveringDimension`, `PaperLib.Dynamics.Amenable.Widim`), and topological mean dimension, minimal subsystems, and dynamical embeddings (`PaperLib.Dynamics.Amenable.GromovMeanDimension`, `PaperLib.Dynamics.Topological.{AlmostWeakSpecification,Embedding,Recurrence}`).

Five mathematical discrepancies found in `main.tex` (with Lean counterexamples and adjusted formulations) are documented in `## Formalization Notes`.

## Module Map

- `Papers/arxiv-2204.03902.lean` — Root export module re-exporting all modules below.
- `Papers/arxiv-2204.03902/SubshiftTower.lean` — Section 2.2 (`lemma2_1_widim_unitCube` and $\varepsilon > 1$ counterexample) and Section 3 Part 1 (`SignalParams`, `exists_signalParams`, `CubeAlphabet`, wildcard templates `Template`, block sets `blockSet`, finite dense palettes `densePalette`, and inductive Toeplitz subshift tower `stepBlock`, `stepSubshift`, `toeplitzSubshift`).
- `Papers/arxiv-2204.03902/SkewShift.lean` — Skew-shift homeomorphism `skewShiftHomeomorph` on $Y \times \mathbb{Z}_p$ and compatible metric `skewShiftMetricSpace`.
- `Papers/arxiv-2204.03902/SubshiftMinimality.lean` — Section 3 Part 3 proof of minimality of $(Y \times \mathbb{Z}_p, S)$ (`isMinimalSubset_toeplitzSkewShift`) and conjugacy transfer lemmas.
- `Papers/arxiv-2204.03902/SamplingAndInterpolation.lean` — Section 2.3 sampling uniqueness (`thm2_2_sampling`), real cardinal and complex lattice Schwartz interpolation (`thm2_3_interpolation`, `cor2_4_interpolation`), real-codomain counterexample (`cor2_4_real_counterexample`), and `InterpolationKernel`.
- `Papers/arxiv-2204.03902/MeanDimensionCalc.lean` — Section 3 Part 4 exact mean dimension computation $\mathrm{mdim}(Y \times \mathbb{Z}_p, S) = s$, including block insertion `blockInsert`, Claim 3.1 (`claim1_distance_increasing`), window projection `upperWindowMap`, and Claim 3.2 (`claim2_eps_embedding`).
- `Papers/arxiv-2204.03902/SignalSeries.lean` — Normalization constant `signalNormConst`, uniform quadratic-tail estimates, and band-limited Schwartz lattice series `signalOfPoint`.
- `Papers/arxiv-2204.03902/SignalMap.lean` — Shift map `bernsteinSkewShift` ($T$) and embedding `signalMap` ($F : Y \times \mathbb{Z}_p \to \mathcal{B}^{\mathbb{C}}([a + \varepsilon_0, b]) \times \mathbb{Z}_p$) with continuity, injectivity, and semiconjugacy.
- `Papers/arxiv-2204.03902/SignalEmbedding.lean` — Section 3 Part 2 carrier wave `carrierWave` ($H$), spectral-separation embedding `embedToBernstein` ($G$), combined embedding `signalEmbedding` ($G \circ F$), subsystem `signalSystem` ($X$), and topological conjugacy `signalSystemConjugacy`.
- `Papers/arxiv-2204.03902/MainResults.lean` — `mainTheorem1_part1`, `mainTheorem1_part2`, `mainTheorem1`, `mainTheorem2`, joint non-vacuity witnesses (`nonvacuity_mainTheorem1_part1`, `nonvacuity_mainTheorem1_part2`, `nonvacuity_mainTheorem2`), and formalization notes counterexamples.
