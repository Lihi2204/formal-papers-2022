# `Papers.arxiv_2205_02607`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Harsh Tataria**, *RF Interference in Lens-Based Massive MIMO Systems ---
An Application Note* ([`arXiv:2205.02607v1`](https://arxiv.org/abs/2205.02607), `RFInterferenceLensBasedMassiveMIMO.tex`),
verified completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`SystemModel`](Papers/arxiv_2205_02607/SystemModel.lean) | Section I (System Model), eqs. (1)–(2) | `antennaIndices`, `elementCount`, `elementSpatialAngle`, `elementPosition`, `spatialFreq`, `arrayFactor`, `losChannelVector`, `mrcVector`, `mrcInnerProduct_eq` |
| [`LOSInterference`](Papers/arxiv_2205_02607/LOSInterference.lean) | Section II, Theorem 1, Remarks 1–2, Approximation 1, eqs. (3)–(9) | `pairwiseLOSInterference`, `pairwiseLOSInterferenceIco`, `userLOSInterference`, `totalLOSInterference`, `theorem1_pairwiseLOSInterference_eq`, `pairwiseLOSInterference_le`, `pairwiseLOSInterference_pos_at_unit_sep`, `normalizedSinc_sum_zero_at_integer_sep`, `approxMainlobeInterference`, `errata_*` |
| [`EffectiveInterfererProbability`](Papers/arxiv_2205_02607/EffectiveInterfererProbability.lean) | Section II, Proposition 1, eqs. (10)–(14) | `sectorAngleMeasure`, `effectiveInterfererEvent`, `effectiveInterfererProb`, `normalizedSeparationDensity`, `effectiveInterfererProb_eq_integral`, `normalizedSeparationDensity_zero`, `proposition1_asymptotic_bound`, `proposition1_asymptotic_lower_bound`, `proposition1_effectiveInterfererProb_tendsto`, `proposition1_effectiveInterfererProb_tendsto_M` |

## Verification & Scope

- Every mathematical definition, construction, Theorem 1, Remarks 1–2, Approximation 1, and
  Proposition 1 from the compiled text of `arXiv:2205.02607v1` is formalized and proved
  unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using
  Mathlib carriers (`Real.sinc`, `Real.artanh`, `Real.arcsin`, `Complex.exp`, `MeasureTheory.volume`,
  and `intervalIntegral`).
- Typographical and asymptotic-order discrepancies in the compiled preprint (the sign of
  $\tilde{\Delta}_{\ell,k}$ on line 409, the cosine arguments in eqs. (3), (5), (6), and (9), the
  cross-term sign in the denominator of eqs. (3), (7), and (9), the index-range shift between
  $\mathcal{M}$ and $\{0, \dots, M-1\}$ in eqs. (3), (4), and (9), the `sinc` null-spacing
  convention in Remark 2 item 3, the exponent placement in eq. (12), and the remainder order in
  eq. (14)) are documented with compiling counterexamples/bounds and repaired formalizations in
  `## Formalization Notes`.
- Empirical simulation curves (Figure 1, `SUIvsPhis.eps`) are numerical plots rather than
  mathematical theorems; the concrete array sizes $M \in \{9, 31, 127\}$ ($\tilde{D} \in \{4, 15, 63\}$)
  are verified as non-vacuity checks in `fig1_M9_elementCount`, `fig1_M31_elementCount`,
  `fig1_M127_elementCount`, and `effectiveInterfererProb_pos_of_pos`.

## Formalization Notes

Formalization notes for Harsh Tataria, *RF Interference in Lens-Based Massive MIMO Systems --- An
Application Note*, [`arXiv:2205.02607v1`](https://arxiv.org/abs/2205.02607) (source file
`RFInterferenceLensBasedMassiveMIMO.tex`). In the compiled preprint we record the following
discrepancies, each accompanied by compiling counterexamples/bounds and a repaired formalization in
`Papers/arxiv_2205_02607/LOSInterference.lean` and
`Papers/arxiv_2205_02607/EffectiveInterfererProbability.lean`.

1. **Definition of $\tilde{\Delta}_{\ell,k}$ (Theorem 1 text, `RFInterferenceLensBasedMassiveMIMO.tex`, line 409)**:
   The text following eq. (3) states $\Delta_{\ell,k} = \tilde{\phi}_\ell - \tilde{\phi}_k$ and
   $\tilde{\Delta}_{\ell,k} = \tilde{\phi}_\ell - \tilde{\phi}_k$ (identical to $\Delta_{\ell,k}$),
   whereas the proof (line 451) correctly defines
   $\tilde{\Delta}_{\ell,k} = \tilde{\phi}_\ell - (-\tilde{\phi}_k) = \tilde{\phi}_\ell + \tilde{\phi}_k$.
   We use the proof's sign $\tilde{\Delta}_{\ell,k} = \tilde{\phi}_\ell + \tilde{\phi}_k$ in
   `spatialFreqSum`.

2. **Numerator cosine arguments in Theorem 1 and Approximation 1 (eqs. (3), (5), (6), and (9), lines 406–407, 446–448, 455, and 491)**:
   Applying $\sin x \sin y = \frac{1}{2}[\cos(x - y) - \cos(x + y)]$ to
   $x = m - \tilde{D}\tilde{\phi}_\ell$ and $y = m - \tilde{D}\tilde{\phi}_k$ yields
   $x - y = -\tilde{D}(\tilde{\phi}_\ell - \tilde{\phi}_k) = -\tilde{D}\Delta_{\ell,k}$ and
   $x + y = 2m - \tilde{D}(\tilde{\phi}_\ell + \tilde{\phi}_k) = 2m - \tilde{D}\tilde{\Delta}_{\ell,k}$,
   so
   $$N_\ell^{\mathrm{LOS}} = \frac{A}{2}\left[\cos(\tilde{D}\Delta_{\ell,k}) - \cos(2m - \tilde{D}\tilde{\Delta}_{\ell,k})\right].$$
   The printed equations instead write $\cos(m - \tilde{D}\Delta_{\ell,k}) - \cos(m - \tilde{D}\tilde{\Delta}_{\ell,k})$
   (retaining a stray $m$ in the first cosine and missing the factor $2$ on $m$ in the second).
   `errata_theorem1_numerator_counterexample` proves that at $m = 1$, $A = 1$, $\tilde{D} = 1$,
   $\phi_\ell = \phi_k = 0$, the printed numerator evaluates to $0$ while
   $\sqrt{A}\sin(m - \tilde{D}\tilde{\phi}_\ell)\sqrt{A}\sin(m - \tilde{D}\tilde{\phi}_k) = \sin(1)^2 > 0$.
   The amended formula is formalized in `losNumerator` and `losNumerator_eq` (and used in
   `mainlobeInterference` for Approximation 1).

3. **Denominator cross-term sign in Theorem 1 and Approximation 1 (eqs. (3), (7), and (9), lines 407, 460–462, and 492–493)**:
   Expanding $(m - \tilde{D}\tilde{\phi}_\ell)(m - \tilde{D}\tilde{\phi}_k)$ gives
   $$D_\ell^{\mathrm{LOS}} = m^2 - m\tilde{D}(\tilde{\phi}_\ell + \tilde{\phi}_k) + \tilde{D}^2\tilde{\phi}_\ell\tilde{\phi}_k = m(m - \tilde{D}\tilde{\Delta}_{\ell,k}) + \tilde{D}^2\tilde{\phi}_\ell\tilde{\phi}_k.$$
   The printed equations write $m(m - \tilde{D}\Delta_{\ell,k}) + \tilde{D}^2\tilde{\phi}_\ell\tilde{\phi}_k$
   using the difference $\Delta_{\ell,k}$ rather than the sum $\tilde{\Delta}_{\ell,k}$.
   `errata_theorem1_denominator_counterexample` proves that at $m = 1$, $\tilde{D} = 1$,
   $\phi_\ell = \phi_k = \arcsin(1/2)$, the printed expression evaluates to $5/4$ whereas
   $(m - \tilde{D}\tilde{\phi}_\ell)(m - \tilde{D}\tilde{\phi}_k) = 1/4$.
   The amended formula is formalized in `losDenominator` and `losDenominator_eq` (and used in
   `mainlobeInterference` for Approximation 1).

4. **Summation range and pairwise notation in Theorem 1 and Approximation 1 (eqs. (3), (4), and (9), lines 398–408, 426–434, and 489–493)**:
   Section I defines the symmetric focal-arc element index set
   $\mathcal{M} = \{0, \pm 1, \dots, \pm (M-1)/2\}$ for odd $M$, whereas eqs. (3), (4), and (9)
   index the sum by $m = 0, \dots, M - 1$. Because the summand depends explicitly on $m$,
   shifting the range changes the interference power (`errata_theorem1_index_shift_counterexample`
   proves strict inequality at $M = 3$, $A = 1$, $\tilde{D} = 1$, $\phi_\ell = \phi_k = \arcsin(1/4)$).
   We formalize both conventions as `pairwiseLOSInterference` (over `antennaIndices M`) and
   `pairwiseLOSInterferenceIco` (over `Finset.range M`). In addition, eq. (3) writes
   $I_\ell^{\mathrm{LOS}}$ for the pairwise term involving $\mathbf{g}_\ell^{\mathrm{LOS}}\mathbf{h}_k^{\mathrm{LOS}}$
   while line 398 writes $I^{\mathrm{LOS}} = \sum_{\ell=1}^L I_\ell^{\mathrm{LOS}}$; we distinguish
   pairwise interference `pairwiseLOSInterference`, per-user interference `userLOSInterference`,
   and total interference `totalLOSInterference`. (Note also that Theorem 1 eq. (3) states
   $\frac{1}{M}|\mathbf{g}_\ell^{\mathrm{LOS}} \mathbf{h}_k^{\mathrm{LOS}}|^2$ where $\mathbf{g}_\ell^{\mathrm{LOS}}$
   denotes the row MRC vector $(\mathbf{h}_\ell^{\mathrm{LOS}})^{\mathrm{H}}$ from eq. (4), and
   that the trigonometric ratio form in eq. (3) holds away from the removable coordinate
   singularities $m = \tilde{D}\tilde{\phi}_\ell$ or $m = \tilde{D}\tilde{\phi}_k$, where
   $\mathrm{sinc}(0) = 1$.)

5. **Mainlobe null spacing convention (Remark 2, item 3, lines 473–474)**:
   Remark 2 states first nulls at $\phi_\ell - \phi_m = \pm \frac{1}{Md}$ and mainlobe width
   $\frac{2}{Md}$ (using ULA notation where the normalized aperture $Md$ corresponds to $\tilde{D}$,
   and writing $\phi_\ell - \phi_m$ for the spatial-frequency separation $\Delta_{\ell,k} = \tilde{\phi}_\ell - \tilde{\phi}_k$).
   With the unnormalized $\mathrm{sinc}(x) = \sin(x)/x$ defined in the Notation section (line 364)
   and used in eq. (2) (line 383), the zeros of $\mathrm{sinc}(m - \tilde{D}\tilde{\phi})$ occur
   at nonzero integer multiples of $\pi$: for $M = 1$ ($\mathcal{M} = \{0\}$) and $\tilde{\phi}_\ell = 0$,
   nulls occur at $\Delta_{\ell,k} = n\pi/\tilde{D}$ (`pairwiseLOSInterference_zero_at_integer_sep`,
   which treats $M = 1$ independently of the Section I relation $M = 1 + \lfloor 2\tilde{D} \rfloor$,
   since $M = 1 + \lfloor 2\tilde{D} \rfloor = 1$ would force $\tilde{D} < 1/2$ and hence
   $|n\pi/\tilde{D}| > 2\pi > 1$, whereas for $M > 1$ the $m \ne 0$ terms $\mathrm{sinc}(m) = \sin(m)/m$
   remain nonzero), and under the Section I relation $M = 1 + \lfloor 2\tilde{D} \rfloor$ at
   $\tilde{D} = 2$ ($M = 5$), $A = 1$, $\tilde{\phi}_\ell = 0$, $\phi_k = -\arcsin(1/2)$, where
   $\Delta_{\ell,k} = 1/\tilde{D} = 1/2$, the interference is strictly positive (`pairwiseLOSInterference_pos_at_unit_sep`).
   The integer-spaced nulls $\pm 1/\tilde{D}$ (mainlobe width $2/\tilde{D}$) across all $m \in \mathcal{M}$
   correspond to the normalized convention $\mathrm{sinc}(\pi x)$ (`normalizedSinc_sum_zero_at_integer_sep`).

6. **Misplaced exponent in the convolution PDF (Section II, eq. (12), line 518)**:
   Eq. (12) prints $\sqrt{1 - (\frac{z}{\tilde{D}} + y^2)}$ in the first radical of the integrand,
   whereas the Jacobian of $x = \sin\phi_\ell$ with $x = z/\tilde{D} + y$ and $y = \sin\phi_k$ is
   $\sqrt{1 - x^2} = \sqrt{1 - (\frac{z}{\tilde{D}} + y)^2}$.
   `errata_prop1_density_exponent_counterexample` (in `Papers/arxiv_2205_02607/LOSInterference.lean`)
   checks that at the in-domain point $\tilde{D} = 1$, $z = 1$, $y = -1/2$ (satisfying
   $|z| \le \sqrt{3}\tilde{D}$ and $y \in [y_L, y_U]$), the true radicand is
   $1 - (z/\tilde{D} + y)^2 = 3/4 > 0$ whereas the printed radicand evaluates to
   $1 - (z/\tilde{D} + y^2) = -1/4 < 0$.
   The repaired integrand is formalized in `normalizedSeparationDensity` and matches the exact
   distribution of $\Theta_{\ell,k}$ (`effectiveInterfererProb_eq_integral`).

7. **Asymptotic remainder order in Proposition 1 (Section II, eq. (14), line 529)**:
   Eq. (14) writes $p_k \approx \frac{9}{\tilde{D}\pi^2}\left[\tanh^{-1}\left(\frac{\sqrt{3}}{2}\right) + \mathcal{O}\left(\frac{1}{M^2}\right)\right]$
   (which would give an $\mathcal{O}(1/(\tilde{D} M^2)) = \mathcal{O}(1/\tilde{D}^3)$ overall remainder),
   whereas the moving integration limits $y_U = \sqrt{3}/2 - z/\tilde{D}$ ($z > 0$) and
   $y_L = -\sqrt{3}/2 - z/\tilde{D}$ ($z < 0$) in eq. (12) produce a nonzero linear deficit of
   order $\Theta(1/\tilde{D}) = \Theta(1/M)$ inside the brackets ($\Theta(1/\tilde{D}^2)$ overall).
   `proposition1_asymptotic_bound` proves the explicit upper bound
   $\left|p_k - \frac{9}{\tilde{D}\pi^2}\tanh^{-1}\!\left(\frac{\sqrt{3}}{2}\right)\right| \le \frac{162}{\pi^2\tilde{D}^2}$
   for $\tilde{D} \ge 2$, and `proposition1_asymptotic_lower_bound` proves the matching lower bound
   $\frac{9}{8\pi^2\tilde{D}^2} \le \frac{9}{\tilde{D}\pi^2}\tanh^{-1}\!\left(\frac{\sqrt{3}}{2}\right) - p_k$
   for $\tilde{D} \ge 128$, establishing the sharp $\Theta(1/\tilde{D}^2)$ remainder order.

## Source & Attribution

- **Title**: *RF Interference in Lens-Based Massive MIMO Systems -- An Application Note*
- **Author(s)**: Harsh Tataria
- **Copyright**: Copyright © 2022 Harsh Tataria (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.02607 (`arXiv:2205.02607v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
