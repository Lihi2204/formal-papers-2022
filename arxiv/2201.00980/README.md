# Formalization of `arXiv:2201.00980v1`: Discrete and Continuous Welch Bounds for Banach Spaces with Applications

Lean 4 formalization of K. Mahesh Krishna, *Discrete and Continuous Welch Bounds for Banach Spaces
with Applications*, Journal of Classical Analysis, Vol. 22, No. 2 (2023), 81–111
(`arXiv:2201.00980v1`). Every sound theorem, corollary, proposition, definition,
conjecture statement, and open question in Sections 1–5 — including the full general `n > d`
Bukh–Cox coherence lower bound of Theorem 2.15(i) — is formalized in `Papers.arxiv_2201_00980`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems
(`0 sorry`, `0` custom axioms). Theorem 3.8 (existence of discrete Grassmannian frames in every
dimension for every Banach space) is refuted at `(d, n) = (2, 3)` over $\mathbb{R}$ via an explicit
smooth strictly convex 2-dimensional real Banach space `CEPlane` (see `## Refuted Key Results` and
`## Formalization Notes` #4).

## Refuted Key Results

- **Theorem 3.8 (`WELCH.tex:755`, `arXiv:2201.00980v1`)**: Asserts that discrete Grassmannian frames
  exist in every dimension for every Banach space. Refuted under standard Lean axioms by
  `Papers.arxiv_2201_00980.not_exists_discreteGrassmannianFrame_banach_dim_two_three` and
  `Papers.arxiv_2201_00980.not_forall_exists_discreteGrassmannianFrame_banach`
  (`GrassmannianCounterexample.lean`) on the smooth strictly convex 2-dimensional real Banach space
  `Papers.arxiv_2201_00980.CEPlane` (`Module.finrank ℝ CEPlane = 2`, `CompleteSpace CEPlane`),
  whose length-3 admissible locus `IsUnitDiagNonnegASF` is nonempty by the standing-hypothesis
  non-vacuity witness `Papers.arxiv_2201_00980.exists_unitDiagNonnegASF_cePlane_three`.
  No downstream results depend on refuted Theorem 3.8 (all subsequent results in Sections 3–5 are
  independent of Theorem 3.8 and are formalized; valid special cases of Theorem 3.8 for $n = d$
  in general Banach spaces and $n \ge d$ in Hilbert spaces remain proved in
  `DiscreteApplications.lean`).

## Formalization Notes

This section records mathematical divergences and minor statement discrepancies encountered while
formalizing K. Mahesh Krishna, *Discrete and Continuous Welch Bounds for Banach Spaces with
Applications*, Journal of Classical Analysis, Vol. 22, No. 2 (2023), 81–111 (`arXiv:2201.00980v1`).
Each entry pairs a machine-checked Lean counterexample under standard Lean axioms on the shared
Banach/Hilbert carrier with either the sharp amended theorem (entries 1–3, 5–8) or the full
refutation and surviving special cases (entry 4).

---

### 1. Theorem 1.2 (`WELCH.tex`, lines 142–147) — Omitted Unit-Norm Normalization in Datta's Bound

- **Source statement**: Theorem 1.2 (citing Datta, Howard, and Cochran) states the continuous
  Welch integral inequality on projective space $\mathbb{P}(\mathcal{V})$ with probability measure
  $\mu$:
  $$\iint_{\mathbb{P}(\mathcal{V}) \times \mathbb{P}(\mathcal{V})}
      |\langle \tau_\alpha, \tau_\beta \rangle|^{2m}\, d(\mu \times \mu)(\alpha, \beta)
    \ge \frac{1}{\binom{d + m - 1}{m}}$$
  for a continuous frame $\{\tau_\alpha\}$ in a $d$-dimensional Hilbert subspace $\mathcal{H}$,
  without stating that the lift vectors satisfy $\|\tau_\alpha\| = 1$. Rescaling $\tau_\alpha \mapsto
  c \tau_\alpha$ (`c ≠ 0`) preserves the continuous frame condition while scaling the integral by
  $|c|^{4m}$.
- **Lean counterexample**: `Papers.arxiv_2201_00980.datta_theorem_counterexample_unnormalized`
  (`ContinuousWelch.lean`) constructs a probability measure $\mu$ on `Projectivization ℂ V` and a
  bijective continuous frame (`IsContinuousASF`) in the $1$-dimensional subspace `⊤ : Submodule ℂ ℂ`
  scaled by $1 / 2$, for which the $m = 1$ integral equals $1 / 16 < 1 = 1 / \binom{1}{1}$.
- **Formalization**: `Papers.arxiv_2201_00980.datta_welch_bound` (`ContinuousWelch.lean`) proves
  Theorem 1.2 on `Projectivization ℂ V` under the intended unit-norm condition `∀ α, ‖(τ α : H₀)‖ = 1`.

---

### 2. Theorems 2.5 and 2.7 (`WELCH.tex`, lines 342 and 449) — Zero-Frame-Operator Equality Case

- **Source statement**: Theorem 2.5 asserts that equality holds in the unnormalized sum inequality
  $$\sum_{j=1}^n \sum_{k=1}^n f_j(\tau_k) f_k(\tau_j)
    \ge \frac{1}{d} \left(\sum_{j=1}^n f_j(\tau_j)\right)^2$$
  if and only if $(\{f_j\}_{j=1}^n, \{\tau_j\}_{j=1}^n)$ is a tight ASF for $\mathcal{X}$. By
  Definition 2.3 (`WELCH.tex`, line 253), a tight ASF requires $S_{f,\tau} = \lambda I_{\mathcal{X}}$
  with $\lambda \neq 0$. However, when $S_{f,\tau} = 0$, both sides equal $0$ without $(f, \tau)$
  being a tight ASF. The same zero-scalar edge case appears in the $m$-th order symmetric-tensor
  version, Theorem 2.7.
- **Lean counterexample**: `Papers.arxiv_2201_00980.firstWelchBanach_equality_counterexample`
  (`DiscreteWelch.lean`) constructs a unit-norm family $(f, \tau)$ with $S_{f,\tau} = 0$,
  satisfying `IsDiagNonnegSpec (discreteFrameOp f τ)` and achieving equality $0 = 0$ in the
  unnormalized sum inequality while `¬ IsTightDiscreteASF f τ`.
- **Lean repairs**:
  - `Papers.arxiv_2201_00980.firstWelchBanach_eq_iff_scalar` and
    `Papers.arxiv_2201_00980.welchBanach_eq_iff_scalar` (`DiscreteWelch.lean`) characterize
    unnormalized equality by $\exists c \ge 0,\; S = c \cdot I$ (including $c = 0$).
  - `Papers.arxiv_2201_00980.firstWelchBanach_eq_iff_tight`,
    `Papers.arxiv_2201_00980.firstWelchBanach_normalized_eq_iff_tight`, and
    `Papers.arxiv_2201_00980.welchBanach_eq_iff_tight_symPow` (`DiscreteWelch.lean`) prove the
    exact `IsTightDiscreteASF` characterization whenever $\sum_j f_j(\tau_j) \neq 0$ (in particular,
    whenever $f_j(\tau_j) = 1$ and $n \ge 1$).

---

### 3. Theorem 2.10 (`WELCH.tex`, lines 535–543) — Omitted `f_j(τ_j) = 1` and `d ≤ n` Hypotheses

- **Source statement**: Theorem 2.10 states that for $p \in (2, \infty)$, if $S_{f,\tau}$ is
  diagonalizable with nonnegative eigenvalues, then
  $$\sum_{1 \le j, k \le n} |f_j(\tau_k) f_k(\tau_j)|^{p/2}
    \ge n(n - 1) \left(\frac{n - d}{d(n - 1)}\right)^{p/2} + n.$$
  The theorem statement omits both the unit-diagonal normalization $f_j(\tau_j) = 1$ (used in the
  proof to rewrite $\operatorname{Tr}(S_{f,\tau}) = n$ and evaluate the $n$ diagonal terms as $1$)
  and the dimension condition $d \le n$ (needed so $\frac{n - d}{d(n - 1)} \ge 0$ before raising to
  the real power $p / 2$).
- **Lean counterexamples**:
  - `Papers.arxiv_2201_00980.discreteArbitrary2_counterexample_unnormalized` (`DiscreteWelch.lean`)
    exhibits an unnormalized family $(f, \tau)$ satisfying `IsDiagNonnegSpec (discreteFrameOp f τ)`
    for which the left-hand side $\sum_{1 \le j, k \le n} |f_j(\tau_k) f_k(\tau_j)|^{p/2}$ is
    strictly smaller than $n(n - 1)\left(\frac{n - d}{d(n - 1)}\right)^{p/2} + n$.
  - `Papers.arxiv_2201_00980.discreteArbitrary2_counterexample_lt_finrank` (`DiscreteWelch.lean`)
    exhibits a unit-diagonal family ($f_j(\tau_j) = 1$) with $n < d$ satisfying `IsDiagNonnegSpec`
    for which the base $\frac{n - d}{d(n - 1)}$ is negative and the full-sum bound fails (at even
    integer powers such as $p = 4$, the right-hand side strictly exceeds the diagonal sum $n$).
- **Formalization**: `Papers.arxiv_2201_00980.discreteArbitrary2_bound` (`DiscreteWelch.lean`)
  proves Theorem 2.10 assuming `∀ j, f j (τ j) = 1` and `Module.finrank 𝕜 X ≤ n` (along with
  `0 < d`, `1 < n`, and `2 < p`).

---

### 4. Theorem 3.8 (`WELCH.tex:755`, lines 755–794, `arXiv:2201.00980v1`) — Refutation of General Banach Grassmannian Frame Existence at `(d, n) = (2, 3)`

- **Source statement**: Theorem 3.8 claims that discrete Grassmannian frames exist in every
  dimension for every finite-dimensional Banach space by asserting that the admissible set
  $$W = \{(g, \omega) \in (\mathcal{X}^*)^n \times \mathcal{X}^n :
    (g, \omega) \text{ is an ASF},\; \|g_j\| = \|\omega_j\| = g_j(\omega_j) = 1,\;
    S_{g,\omega} \text{ has nonnegative diagonalizable spectrum}\}$$
  is compact. Three issues arise:
  1. When $n < d = \dim(\mathcal{X})$, $\operatorname{rank}(S_{g,\omega}) \le n < d$, so $W = \emptyset$.
  2. Even for $n \ge d \ge 2$, both invertibility and diagonalizability are non-closed conditions
     (limits can be singular or defective Jordan blocks), so $W$ is not compact.
  3. Most decisively, **Theorem 3.8 itself is false for general overcomplete ($n > d$) Banach
     spaces**: on a smooth strictly convex 2-dimensional real Banach space `CEPlane` defined by a
     five-harmonic $\pi$-periodic polar gauge `ceG`, the admissible locus $W$ at $n = 3$ is
     nonempty, yet the infimum of frame correlation $M(f, \tau)$ is approached on the defective
     Jordan-block boundary $\det S = 9/4$ ($S \neq \frac{3}{2} I$, non-diagonalizable) and is
     never attained in $W$.
- **Lean refutation and non-vacuity witness** (standard Lean axioms only):
  - `Papers.arxiv_2201_00980.exists_unitDiagNonnegASF_cePlane_three`
    (`GrassmannianCounterexample.lean`): proves `Module.finrank ℝ CEPlane = 2` (with
    `CompleteSpace CEPlane`) and constructs an explicit length-3 admissible `IsUnitDiagNonnegASF`
    pair on `CEPlane` with correlation strictly below `ceMCap = 53534 / 100000`.
  - `Papers.arxiv_2201_00980.not_exists_discreteGrassmannianFrame_banach_dim_two_three` and
    `Papers.arxiv_2201_00980.not_forall_exists_discreteGrassmannianFrame_banach`
    (`GrassmannianCounterexample.lean`): prove that `CEPlane` admits no discrete Grassmannian
    frame of length $n = 3$, refuting Theorem 3.8 for general finite-dimensional Banach spaces
    with $n \ge d$.
  - `Papers.arxiv_2201_00980.not_exists_isDiscreteASF_of_lt_finrank` and
    `Papers.arxiv_2201_00980.not_isCompact_unitDiagNonnegASF_fin_two`
    (`DiscreteApplications.lean`): document the $n < d$ obstruction and non-compactness of $W$.
- **Surviving positive special cases**:
  - `Papers.arxiv_2201_00980.exists_discreteGrassmannianFrame_banach`
    (`DiscreteApplications.lean`): existence of discrete Grassmannian frames for every
    finite-dimensional Banach space when $n = d$ via Auerbach bases (attaining $M(f, \tau) = 0$).
  - `Papers.arxiv_2201_00980.exists_discreteGrassmannianFrame_hilbert`
    (`DiscreteApplications.lean`): existence of discrete Grassmannian frames for all $n \ge d$
    ($n > 1$) in finite-dimensional Hilbert spaces.

---

### 5. Theorem 3.11 (`WELCH.tex`, lines 812–818) — Squared vs. Unsquared Equiangularity Parameter `γ`

- **Source statement**: Definition 3.9 (`WELCH.tex`, lines 799–803) defines a discrete ASF to be
  $\gamma$-equiangular when $|f_j(\tau_k)|^2 = \gamma$ for all $j \neq k$ (whereas the continuous
  analogue, Definition 5.9 on line 1220, uses $|f_\alpha(\tau_\beta)| = \gamma$ without a square).
  Theorem 3.11 then sets $\gamma \coloneqq \sqrt{(n - d) / (d(n - 1))}$ and claims that if $(f, \tau)$
  is $\gamma$-equiangular, then $M(f, \tau) \coloneqq \max_{j \neq k} |f_j(\tau_k)| = \gamma$. Under
  Definition 3.9, $\gamma$-equiangularity gives $|f_j(\tau_k)| = \sqrt{\gamma}$, so $M(f, \tau) = \gamma$
  instead requires $\gamma^2$-equiangularity ($|f_j(\tau_k)|^2 = (n - d) / (d(n - 1))$).
- **Lean counterexample**: `Papers.arxiv_2201_00980.cng2_counterexample_gamma_equiangular`
  (`DiscreteApplications.lean`) constructs an admissible `IsUnitDiagNonnegASF` pair of $n = 3$
  vectors in $\mathbb{C}^2$ ($d = 2$, so $\gamma = \sqrt{(3 - 2) / (2 \cdot 2)} = 1 / 2$) satisfying
  `IsDiscreteEquiangular f τ γ` ($|\langle \tau_j, \tau_k \rangle|^2 = 1 / 2$ for $j \neq k$), for
  which $M(f, \tau) = 1 / \sqrt{2} \neq 1 / 2 = \gamma$.
- **Lean repairs**:
  - `Papers.arxiv_2201_00980.discreteGrassmannian_welch_lower_bound` (`DiscreteApplications.lean`)
    proves the Welch lower bound $M(f, \tau) \ge \gamma$.
  - `Papers.arxiv_2201_00980.discreteFrameCorrelation_eq_sqrt_of_equiangular` and
    `Papers.arxiv_2201_00980.discreteFrameCorrelation_eq_of_equiangular_sq`
    (`DiscreteApplications.lean`) prove $M(f, \tau) = \sqrt{\gamma}$ under `IsDiscreteEquiangular f τ γ`
    and $M(f, \tau) = \gamma$ under `IsDiscreteEquiangular f τ (γ ^ 2)`, with optimality in
    `Papers.arxiv_2201_00980.isDiscreteGrassmannianFrame_of_equiangular_welch`.

---

### 6. Theorem 4.2 (`WELCH.tex`, lines 867–885) — Positive Cell-Measure Hypothesis for Continuous ASFs

- **Source statement**: Theorem 4.2 states that if $(\Omega, \mu)$ contains $n \ge \dim(\mathcal{X})$
  pairwise disjoint measurable subsets $\Omega_1, \dots, \Omega_n$ with $\mu(\Omega_j) < \infty$,
  then $\mathcal{X}$ admits a continuous ASF on $(\Omega, \mu)$. Line 877 of the proof defines
  $f_\alpha \coloneqq \mu(\Omega_j)^{-1/2} g_j$ and $\tau_\alpha \coloneqq \mu(\Omega_j)^{-1/2} \omega_j$
  for $\alpha \in \Omega_j$, which requires $\mu(\Omega_j) > 0$: null sets contribute zero to the
  Pettis integral and cannot increase the rank of $S_{f,\tau}$.
- **Lean counterexample**: `Papers.arxiv_2201_00980.not_exists_continuousASF_fin_two_dirac`
  (`ContinuousWelch.lean`) shows that on $\Omega = \mathrm{Fin}\, 2$ with Dirac measure
  $\mu = \delta_0$, the disjoint measurable singletons $\{0\}, \{1\}$ have finite measure, yet
  $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) admits no continuous ASF because every Pettis integral
  with respect to $\delta_0$ has rank at most $1$.
- **Formalization**: `Papers.arxiv_2201_00980.exists_continuousASF_of_measurablePartition`
  (`ContinuousWelch.lean`) proves existence of a tight continuous ASF (with $S_{f,\tau} = I$)
  whenever $\Omega$ contains $d = \dim(\mathcal{X})$ pairwise disjoint measurable subsets satisfying
  $0 < \mu(\Omega_j) < \infty$.

---

### 7. Theorems 4.4 and 4.5 (`WELCH.tex`, lines 942 and 999) — Continuous Zero-Frame-Operator Case

- **Source statement**: Theorems 4.4 and 4.5 state that equality holds in the integral Welch bound
  $$\iint_{\Omega \times \Omega} f_\alpha(\tau_\beta) f_\beta(\tau_\alpha)\, d(\mu \times \mu)(\alpha, \beta)
    \ge \frac{1}{d} \left(\int_\Omega f_\alpha(\tau_\alpha)\, d\mu(\alpha)\right)^2$$
  (and its $m$-th symmetric-tensor generalization on $\operatorname{Sym}^m(\mathcal{X})$) if and
  only if $(f, \tau)$ is a tight continuous ASF ($\lambda I_{\mathcal{X}}$ with $\lambda \neq 0$),
  again overlooking the $\lambda = 0$ case $S_{f,\tau} = 0$, and dividing by
  $(\mu \times \mu)((\Omega \times \Omega) \setminus \Delta)$ in the off-diagonal supremum bound
  without explicitly stating positivity of the off-diagonal measure and boundedness above of the
  off-diagonal kernel.
- **Lean counterexample**: `Papers.arxiv_2201_00980.firstOrderContinuous_equality_counterexample`
  (`ContinuousWelch.lean`) constructs a continuous approximate Bessel family $(f, \tau)$ with
  $S_{f,\tau} = 0$, satisfying `IsDiagNonnegSpec (continuousFrameOp μ f τ)` and achieving integral
  equality $0 = 0$ while `¬ IsTightContinuousASF μ f τ`.
- **Lean repairs**: `Papers.arxiv_2201_00980.firstOrderContinuous_integral_bound`,
  `Papers.arxiv_2201_00980.firstOrderContinuous_offDiag_bound`,
  `Papers.arxiv_2201_00980.firstOrderContinuous_normalized_bound`,
  `Papers.arxiv_2201_00980.continuousWelch_integral_bound`,
  `Papers.arxiv_2201_00980.continuousWelch_offDiag_bound`, and
  `Papers.arxiv_2201_00980.continuousWelch_normalized_bound` (`ContinuousWelch.lean`) prove both
  the full scalar-multiple characterization ($\exists c \ge 0,\; S = c \cdot I$) and the tight
  continuous ASF characterization when $\int_\Omega f_\alpha(\tau_\alpha)\, d\mu(\alpha) \neq 0$,
  with explicit off-diagonal measure positivity and `BddAbove` hypotheses for the `sSup` bounds.

---

### 8. Theorem 4.10 (`WELCH.tex`, lines 1089–1099) — Positivity of `μ(Ω)² / d - (μ × μ)(Δ)` for `p`-Welch

- **Source statement**: Theorem 4.10 states that for $p \in (2, \infty)$ and a unit-diagonal
  continuous Bessel family ($f_\alpha(\tau_\alpha) = 1$) with nonnegative diagonalizable frame
  operator on a finite measure space,
  $$\iint_{\Omega \times \Omega}
      |f_\alpha(\tau_\beta) f_\beta(\tau_\alpha)|^{p/2}\, d(\mu \times \mu)(\alpha, \beta)
    \ge \frac{1}{((\mu \times \mu)((\Omega \times \Omega) \setminus \Delta))^{(p-2)/2}}
      \left[\frac{\mu(\Omega)^2}{d} - (\mu \times \mu)(\Delta)\right]^{p/2}
      + (\mu \times \mu)(\Delta).$$
  Unlike the discrete case with counting measure and $n \ge d$ (where
  $\mu(\Omega)^2 / d - (\mu \times \mu)(\Delta) = n^2 / d - n \ge 0$), on a general finite measure
  space or when $d$ exceeds $\mu(\Omega)^2 / (\mu \times \mu)(\Delta)$ one can have
  $\mu(\Omega)^2 / d < (\mu \times \mu)(\Delta)$ even when
  $(\mu \times \mu)((\Omega \times \Omega) \setminus \Delta) > 0$. Applying Hölder's inequality to
  a negative base fails for even powers such as $p = 4$ ($p / 2 = 2$) and is ill-defined as a real
  power for general $p \in (2, \infty)$.
- **Lean counterexample**: `Papers.arxiv_2201_00980.pwelch_counterexample_p_four`
  (`ContinuousWelch.lean`) exhibits a unit-diagonal continuous approximate Bessel family at $p = 4$
  with $\mu(\Omega)^2 / d < (\mu \times \mu)(\Delta)$ and positive off-diagonal measure for which
  the full-domain $p$-Welch inequality strictly fails (the squared negative term adds a strictly
  positive excess above the diagonal integral $(\mu \times \mu)(\Delta)$).
- **Formalization**: `Papers.arxiv_2201_00980.continuous_p_welch_bound` (`ContinuousWelch.lean`)
  proves Theorem 4.10 under the sharp nonnegativity condition
  `((μ.prod μ) (Set.diagonal Ω)).toReal ≤ (μ Set.univ).toReal ^ 2 / d`, together with positive
  off-diagonal product measure and $L^{p/2}$-integrability.

## Source & Attribution

- **Title**: *Discrete and Continuous Welch Bounds for Banach Spaces with Applications*
- **Author**: K. Mahesh Krishna (Statistics and Mathematics Unit, Indian Statistical Institute,
  Bangalore Centre)
- **Journal**: *Journal of Classical Analysis*, Vol. 22, No. 2 (2023), pp. 81–111,
  DOI: `https://doi.org/10.7153/jca-2023-22-07`
- **arXiv**: `arXiv:2201.00980v1` (`https://arxiv.org/abs/2201.00980v1`, `math.FA`)
- **Copyright & License**: Original work copyright (c) 2022 the author(s), distributed under the
  Creative Commons Attribution 4.0 International License (`CC-BY-4.0`,
  `http://creativecommons.org/licenses/by/4.0/`; legal code:
  `https://creativecommons.org/licenses/by/4.0/legalcode`). Provided without warranties of any kind.
- **Adaptation Notice**: This directory contains an AI-generated Lean 4 adaptation formalizing the
  definitions, statements, proofs, and sharp boundary repairs of the original work; no endorsement
  by the original author is implied.

## Module Architecture

### Paper Modules (`Papers/arxiv_2201_00980*`)

- `Papers/arxiv_2201_00980.lean`: Root umbrella importing all leaf modules.
- `Papers/arxiv_2201_00980/Defs.lean`: Spectral diagonalizability with nonnegative eigenvalues
  (`IsDiagNonnegSpec`, `IsDiagNonnegSpecMatrix`), real-power trace `rpowTrace` and Jensen/Hölder
  trace inequalities, discrete analysis/synthesis/frame operators (Definition 2.1, Proposition 2.2),
  discrete approximate Schauder frames (Definition 2.3), frame-operator trace formulas (Theorem 2.4),
  and off-diagonal coherence maximum `discreteOffDiagMax`.
- `Papers/arxiv_2201_00980/SymmetricTensor.lean`: Permutation-invariant $m$-fold tensor power
  `SymPow 𝕜 X m`, symmetric tensor vectors `symTensorPow` and dual functionals `symDualPow`,
  stars-and-bars dimension formula `finrank_symPow` (Theorem 2.6, $\binom{d + m - 1}{m}$), and
  Hilbert symmetric power positivity `hilbert_symPow_linFrameOp_isDiagNonnegSpec`.
- `Papers/arxiv_2201_00980/DiscreteWelch.lean`: Classical Welch bound (Theorem 1.1) and Section 2
  discrete Banach-space Welch bounds (first-order Theorem 2.5, $m$-th symmetric-tensor Theorem 2.7,
  Hilbert Corollary 2.8, arbitrary $r$-power trace and $p$-Welch bounds Theorems 2.9–2.10, and
  Gram matrix and Hadamard-power rank bounds Definition 2.11 and Theorems 2.12–2.13).
- `Papers/arxiv_2201_00980/DiscreteCoherence.lean`: Section 2 classical Hilbert coherence lower
  bounds beyond Welch — Gerzon's bound (Definition 2.14) and Theorem 2.15(i)–(iv): full general
  $n > d$ Bukh–Cox bound, Orthoplex/Rankin bound, Levenstein bound, and Nelson–Temlyakov
  exponential bound — together with the Banach-space Question 2.16 predicates.
- `Papers/arxiv_2201_00980/DiscreteApplications.lean`: Section 3 discrete applications to
  root-mean-square cross-correlation (Definition 3.1, Theorem 3.2), pseudo frame potential
  (Definition 3.3, Theorem 3.4, Question 3.5), Grassmannian ASFs (Definitions 3.6–3.7, surviving
  $n = d$ Banach and $n \ge d$ Hilbert special cases of Theorem 3.8), equiangular ASFs and Banach
  Zauner's conjecture (Definition 3.9, Conjecture 3.10, Theorem 3.11, Question 3.12).
- `Papers/arxiv_2201_00980/GrassmannianCounterexample{Defs,Space,Local,BnbData,BnbBounds,Bnb,}.lean`:
  Refutation of Theorem 3.8 at `(d, n) = (2, 3)` over $\mathbb{R}$ via the smooth strictly convex
  2-dimensional real Banach space `CEPlane` (five-harmonic gauge `ceG`, supporting-hyperplane
  uniqueness and monotone Weierstrass reduction, explicit admissible witness `ceUWit` and local
  constant-vector descent, kernel-verified fixed-point branch-and-bound outside `ceInUBnb`, and
  top-level assembly `not_exists_discreteGrassmannianFrame_banach_dim_two_three` and
  `not_forall_exists_discreteGrassmannianFrame_banach`).
- `Papers/arxiv_2201_00980/ContinuousWelch.lean`: Datta's continuous Welch bound (Theorem 1.2) and
  Section 4 Pettis-integral continuous ASFs (Definition 4.1), measurable-partition existence
  (Theorem 4.2), continuous frame-operator trace formulas (Theorem 4.3), first-order and $m$-th order
  continuous Banach Welch bounds (Theorems 4.4–4.5), discrete reduction via counting measure
  (Corollary 4.6), continuous Hilbert-space specialization (Theorems 1.3 and 4.7), and $r$-power /
  $p$-Welch continuous bounds (Theorems 4.9–4.10).
- `Papers/arxiv_2201_00980/ContinuousCoherence.lean`: Section 4 open problems Question 4.8
  (measure-space classification for continuous ASFs) and Question 4.11(i)–(iv) (continuous Banach
  versions of the Bukh–Cox, Orthoplex, Levenstein, and exponential bounds).
- `Papers/arxiv_2201_00980/ContinuousApplications.lean`: Section 5 continuous applications to
  root-mean-square cross-correlation (Definition 5.1, Theorem 5.2), continuous pseudo frame
  potential (Definition 5.3, Theorem 5.4, Question 5.5), continuous Grassmannian frames (Definitions
  5.6–5.7, Question 5.8), and continuous equiangularity / continuous Zauner's conjecture (Definition
  5.9, Conjecture 5.10, Theorem 5.11, Question 5.12).
- `Papers/arxiv_2201_00980/ModularWelch.lean`: Discrete and continuous modular Welch bounds for
  Hilbert $C^*$-modules over commutative unital $C^*$-algebras $A = C(K, \mathbb{C})$ and general
  $W^*$/unital $C^*$-algebras via positive states (Theorems 1.4–1.6).

### Reusable Upstream `PaperLib` Modules

- `PaperLib/Analysis/EquiangularTightFrame/BukhCoxBound.lean`: Reusable proof of the general
  $n > d$ Bukh–Cox coherence lower bound (`InnerProductSpace.bukh_cox_bound`) for real and complex
  Hilbert spaces via dual Parseval frames, $\ell_1$-isotropic reduction, and Hermitian traceless
  duality under standard Lean axioms.
- `PaperLib/Analysis/EquiangularTightFrame/BukhCox.lean`: Reusable base cases ($n = d + 1$ and
  $d = 1$) and sharpness for the Bukh–Cox coherence bound.
- `PaperLib/Analysis/EquiangularTightFrame/CoherenceBounds.lean`: Reusable proofs of the Gerzon
  dimension barrier, Orthoplex/Rankin bound, first-level Levenstein bound, and
  Kabatyanskii–Levenshtein / Nelson–Temlyakov exponential bound.

## Section-by-Section Correspondence (`WELCH.tex` ↔ Lean 4)

| Paper Item (`WELCH.tex`) | Topic | Lean Declaration(s) in `Papers.arxiv_2201_00980` | Module |
|:--- |:--- |:--- |:--- |
| **Theorem 1.1** | Welch's classical discrete bound on $\mathbb{C}^d$ | `welchTheorem_complexEuclidean` | `DiscreteWelch.lean` |
| **Theorem 1.2** | Datta–Howard–Cochran continuous Welch bound | `datta_welch_bound`, `datta_theorem_counterexample_unnormalized` | `ContinuousWelch.lean` |
| **Theorem 1.3** | Higher-order continuous Hilbert-space Welch bound | `continuous_hilbert_welch_integral_bound`, `continuous_hilbert_welch_bound` | `ContinuousWelch.lean` |
| **Theorem 1.4** | Discrete modular Welch bounds in standard module $\mathcal{A}^d$ | `standardModularWelch_higher_order_sum_bound`, `standardModularWelch_higher_sum_bound`, `standardModularWelch_higher_offDiag_bound`, `standardModularWelch_bounds` | `ModularWelch.lean` |
| **Theorem 1.5** | Discrete modular Welch bounds in rank-$d$ Hilbert $C^*$-modules | `modularWelch_higher_order_sum_bound`, `modularWelch_higher_sum_bound`, `modularWelch_higher_offDiag_bound`, `wstarModularWelch_bounds` | `ModularWelch.lean` |
| **Theorem 1.6** | Continuous modular Welch bounds in rank-$d$ Hilbert $C^*$-modules | `continuousModularWelch_higher_integral_bound`, `continuousModularWelch_higher_offDiag_bound`, `wstarContinuousModularWelch_bounds` | `ModularWelch.lean` |
| **Definition 2.1** | Discrete frame, analysis, and synthesis operators | `discreteFrameOp`, `discreteAnalysisOp`, `discreteSynthesisOp` | `Defs.lean` |
| **Proposition 2.2** | Factorization $S_{f,\tau} = \theta_\tau \theta_f$ | `discreteFrameOp_eq_comp` | `Defs.lean` |
| **Definition 2.3** | Discrete approximate Schauder frame (ASF) and tight ASF | `IsDiscreteASF`, `IsTightDiscreteASF` | `Defs.lean` |
| **Theorem 2.4** | Trace formulas $\operatorname{Tra}(S_{f,\tau})$ and $\operatorname{Tra}(S_{f,\tau}^2)$ | `trace_discreteFrameOp`, `trace_discreteFrameOp_sq` | `Defs.lean` |
| **Theorem 2.5** | First-order discrete Banach-space Welch bound & equality characterization | `firstWelchBanach_im_sum_eq_zero`, `firstWelchBanach_im_double_sum_eq_zero`, `firstWelchBanach_sum_bound`, `firstWelchBanach_offDiag_bound`, `firstWelchBanach_normalized_bound`, `firstWelchBanach_eq_iff_scalar`, `firstWelchBanach_eq_iff_tight`, `firstWelchBanach_normalized_eq_iff_tight`, `firstWelchBanach_equality_counterexample` | `DiscreteWelch.lean` |
| **Theorem 2.6** | Dimension of symmetric $m$-tensors $\dim(\operatorname{Sym}^m(\mathcal{V})) = \binom{d+m-1}{m}$ | `SymPow`, `finrank_symPow` | `SymmetricTensor.lean` |
| **Theorem 2.7** | $m$-th order discrete Banach-space Welch bound via $\operatorname{Sym}^m(\mathcal{X})$ | `welchBanach_sum_bound`, `welchBanach_offDiag_bound`, `welchBanach_normalized_bound`, `welchBanach_eq_iff_scalar`, `welchBanach_eq_iff_tight_symPow` | `DiscreteWelch.lean` |
| **Corollary 2.8** | Specialization to general Hilbert spaces ($f_j = \langle \cdot, \tau_j \rangle$) | `hilbertWelch_higher_sum_bound`, `hilbertWelch_first_sum_bound`, `hilbertWelch_higher_offDiag_bound`, `hilbertWelch_first_offDiag_bound` | `DiscreteWelch.lean` |
| **Theorem 2.9** | Power-trace inequalities $\operatorname{Tr}(S^r)$ for $r \ge 1$ and $0 < r < 1$ | `discreteArbitrary1_ge`, `discreteArbitrary1_le`, `discreteArbitrary1_normalized_ge`, `discreteArbitrary1_normalized_le` | `DiscreteWelch.lean` |
| **Theorem 2.10** | Discrete $p$-Welch bound ($p > 2$) | `discreteArbitrary2_bound`, `discreteArbitrary2_counterexample_unnormalized`, `discreteArbitrary2_counterexample_lt_finrank` | `DiscreteWelch.lean` |
| **Definition 2.11** | Banach-space Gram matrix $G_{f,\tau}$ | `banachGramMatrix` | `DiscreteWelch.lean` |
| **Theorem 2.12** | First-order Gram matrix rank Welch bounds | `gramFirst_sum_bound`, `gramFirst_offDiag_prod_bound`, `gramFirst_offDiag_bound`, `gramFirst_normalized_prod_bound`, `gramFirst_normalized_bound` | `DiscreteWelch.lean` |
| **Theorem 2.13** | Hadamard-power Gram matrix rank Welch bounds | `hadamardPow`, `hadamardGram_sum_bound`, `hadamardGram_offDiag_prod_bound`, `hadamardGram_offDiag_bound`, `hadamardGram_normalized_prod_bound`, `hadamardGram_normalized_bound` | `DiscreteWelch.lean` |
| **Definition 2.14** | Gerzon's bound $\mathcal{Z}(d, \mathbb{K})$ | `gerzonBound`, `gerzonBound_complex_eq`, `gerzonBound_real_eq` | `DiscreteCoherence.lean` |
| **Theorem 2.15(i)** | General Bukh–Cox bound ($0 < d < n$) | `discreteCoherence_bukh_cox_bound`, `discreteCoherence_bukh_cox_bound_succ_finrank`, `discreteCoherence_bukh_cox_bound_finrank_eq_one`, `discreteCoherence_all_bounds` | `DiscreteCoherence.lean` |
| **Theorem 2.15(ii)** | Orthoplex / Rankin bound ($n > \mathcal{Z}(d, \mathbb{K})$) | `discreteCoherence_orthoplex_bound`, `discreteCoherence_all_bounds` | `DiscreteCoherence.lean` |
| **Theorem 2.15(iii)** | Levenstein bound ($n > \mathcal{Z}(d, \mathbb{K})$) | `discreteCoherence_levenstein_bound`, `discreteCoherence_all_bounds` | `DiscreteCoherence.lean` |
| **Theorem 2.15(iv)** | Exponential bound ($1 < d$) | `discreteCoherence_exponential_bound`, `discreteCoherence_three_bounds`, `discreteCoherence_all_bounds` | `DiscreteCoherence.lean` |
| **Question 2.16** | Banach-space analogues of Theorem 2.15(i)–(iv) | `HasBanachBukhCoxBound`, `HasBanachOrthoplexBound`, `HasBanachLevensteinBound`, `HasBanachExponentialBound`, `HasBanachCoherenceLowerBound` | `DiscreteCoherence.lean` |
| **Definition 3.1** | Discrete RMS cross-correlation $I_{\mathrm{RMS}}$ | `discreteRMS` | `DiscreteApplications.lean` |
| **Theorem 3.2** | Welch lower and coherence upper bounds for $I_{\mathrm{RMS}}$ | `discreteRMS_welch_bound`, `discreteRMS_le_offDiagMax`, `discreteRMS_bounds` | `DiscreteApplications.lean` |
| **Definition 3.3** | Discrete pseudo frame potential $\operatorname{PFP}(f, \tau)$ | `discretePFP` | `DiscreteApplications.lean` |
| **Theorem 3.4** | Lower and upper bounds on $\operatorname{PFP}(f, \tau)$ | `discretePFP_lower_bound`, `discretePFP_upper_bound`, `discretePFP_bounds` | `DiscreteApplications.lean` |
| **Question 3.5** | Characterization of equality in Theorem 3.4 | `discretePFP_eq_lower_bound_iff_tight`, `DiscretePFPEqualityCharacterization`, `discretePFPEqualityCharacterization` | `DiscreteApplications.lean` |
| **Definitions 3.6–3.7** | Frame correlation $M(f, \tau)$ and discrete Grassmannian frame | `discreteFrameCorrelation`, `IsUnitDiagNonnegASF`, `IsDiscreteGrassmannianFrame` | `DiscreteApplications.lean` |
| **Theorem 3.8** | Discrete Grassmannian frame existence (**refuted** for general Banach $n > d$; positive for $n = d$ Banach and $n \ge d$ Hilbert) | `not_exists_discreteGrassmannianFrame_banach_dim_two_three`, `not_forall_exists_discreteGrassmannianFrame_banach`, `exists_unitDiagNonnegASF_cePlane_three`, `exists_discreteGrassmannianFrame_banach`, `exists_discreteGrassmannianFrame_hilbert`, `not_exists_isDiscreteASF_of_lt_finrank`, `not_isCompact_unitDiagNonnegASF_fin_two` | `GrassmannianCounterexample.lean`, `DiscreteApplications.lean` |
| **Definition 3.9** | Discrete $\gamma$-equiangular ASF | `IsDiscreteEquiangular` | `DiscreteApplications.lean` |
| **Conjecture 3.10** | Zauner's conjecture for Banach spaces | `AdmitsBanachZaunerFrame`, `IsBanachZaunerDimension`, `BanachZaunerStatement`, `isBanachZaunerDimension_one` | `DiscreteApplications.lean` |
| **Theorem 3.11** | Welch lower bound on $M(f, \tau)$ and equiangular optimality | `discreteGrassmannian_welch_lower_bound`, `discreteFrameCorrelation_eq_sqrt_of_equiangular`, `discreteFrameCorrelation_eq_of_equiangular_sq`, `isDiscreteGrassmannianFrame_of_equiangular_welch`, `cng2_counterexample_gamma_equiangular` | `DiscreteApplications.lean` |
| **Question 3.12** | Converse equiangularity at Welch equality & count-dimension relation | `isDiscreteEquiangular_of_frameCorrelation_eq_welch`, `DiscreteEquiangularEqualityCharacterization`, `discreteEquiangularEqualityCharacterization`, `DiscreteEquiangularCountDimensionRelation` | `DiscreteApplications.lean` |
| **Definition 4.1** | Continuous ASF, tight continuous ASF, continuous Bessel family (Pettis integral) | `IsContinuousBesselFamily`, `continuousFrameOp`, `IsContinuousASF`, `IsTightContinuousASF` | `ContinuousWelch.lean` |
| **Theorem 4.2** | Existence of continuous ASFs from measurable partitions | `exists_continuousASF_of_measurablePartition`, `not_exists_continuousASF_fin_two_dirac` | `ContinuousWelch.lean` |
| **Theorem 4.3** | Continuous frame-operator trace formulas $\operatorname{Tra}(S_{f,\tau})$ and $\operatorname{Tra}(S_{f,\tau}^2)$ | `trace_continuousFrameOp`, `trace_continuousFrameOp_sq` | `ContinuousWelch.lean` |
| **Theorem 4.4** | First-order continuous Banach-space Welch bound | `firstOrderContinuous_integral_bound`, `firstOrderContinuous_offDiag_bound`, `firstOrderContinuous_normalized_bound`, `firstOrderContinuous_equality_counterexample` | `ContinuousWelch.lean` |
| **Theorem 4.5** | $m$-th order continuous Banach-space Welch bound | `continuousWelch_integral_bound`, `continuousWelch_offDiag_bound`, `continuousWelch_normalized_bound` | `ContinuousWelch.lean` |
| **Corollary 4.6** | Recovery of discrete Welch bounds via counting measure | `discreteWelch_of_continuousWelch` | `ContinuousWelch.lean` |
| **Theorem 4.7** | Continuous Hilbert-space Welch bound | `continuous_hilbert_welch_integral_bound`, `continuous_hilbert_welch_bound` | `ContinuousWelch.lean` |
| **Question 4.8** | Classification of measure spaces admitting continuous ASFs | `ContinuousWelchMeasureSpaceClassification` | `ContinuousCoherence.lean` |
| **Theorem 4.9** | Continuous power-trace bounds $\operatorname{Tr}(S_{f,\tau}^r)$ | `continuous_rpow_trace_ge_one`, `continuous_rpow_trace_lt_one`, `continuous_rpow_trace_normalized_ge_one`, `continuous_rpow_trace_normalized_lt_one` | `ContinuousWelch.lean` |
| **Theorem 4.10** | Continuous $p$-Welch bound ($p > 2$) | `continuous_p_welch_bound`, `pwelch_counterexample_p_four` | `ContinuousWelch.lean` |
| **Question 4.11** | Continuous Banach analogues of Bukh–Cox, Orthoplex, Levenstein, and exponential bounds | `HasContinuousBanachBukhCoxBound`, `HasContinuousBanachOrthoplexBound`, `HasContinuousBanachLevensteinBound`, `HasContinuousBanachExponentialBound`, `HasContinuousBanachCoherenceLowerBound` | `ContinuousCoherence.lean` |
| **Definition 5.1** | Continuous RMS cross-correlation $I_{\mathrm{RMS}}$ | `continuousRMS` | `ContinuousApplications.lean` |
| **Theorem 5.2** | Continuous Welch lower and off-diagonal upper bounds on $I_{\mathrm{RMS}}$ | `continuousRMS_welch_bound`, `continuousRMS_le_offDiagSup`, `continuousRMS_bounds` | `ContinuousApplications.lean` |
| **Definition 5.3** | Continuous pseudo frame potential $\operatorname{CPFP}(f, \tau)$ | `continuousPFP` | `ContinuousApplications.lean` |
| **Theorem 5.4** | Lower and upper bounds on $\operatorname{CPFP}(f, \tau)$ | `continuousPFP_lower_bound`, `continuousPFP_upper_bound`, `continuousPFP_bounds` | `ContinuousApplications.lean` |
| **Question 5.5** | Characterization of equality in Theorem 5.4 | `continuousPFP_eq_lower_bound_iff_tight`, `ContinuousPFPEqualityCharacterization`, `continuousPFPEqualityCharacterization` | `ContinuousApplications.lean` |
| **Definitions 5.6–5.7** | Continuous frame correlation and continuous Grassmannian frame | `continuousFrameCorrelation`, `IsUnitDiagNonnegContinuousASF`, `IsContinuousGrassmannianFrame` | `ContinuousApplications.lean` |
| **Question 5.8** | Classification of measure/Banach spaces admitting continuous Grassmannian ASFs | `ContinuousGrassmannianExistenceClassification` | `ContinuousApplications.lean` |
| **Definition 5.9** | Continuous $\gamma$-equiangular ASF | `IsContinuousEquiangular` | `ContinuousApplications.lean` |
| **Conjecture 5.10** | Continuous Zauner's conjecture for Banach spaces | `AdmitsContinuousBanachZaunerFrame`, `IsContinuousBanachZaunerDimension`, `ContinuousBanachZaunerStatement`, `isContinuousBanachZaunerDimension_one` | `ContinuousApplications.lean` |
| **Theorem 5.11** | Continuous Welch lower bound on $M(f, \tau)$ and $\gamma$-equiangular equality | `continuousGrassmannian_welch_lower_bound`, `continuousFrameCorrelation_eq_of_equiangular`, `isContinuousGrassmannianFrame_of_equiangular_welch` | `ContinuousApplications.lean` |
| **Question 5.12** | Converse continuous equiangularity & measure-dimension relation | `ContinuousEquiangularEqualityCharacterization`, `ContinuousEquiangularMeasureDimensionRelation` | `ContinuousApplications.lean` |
