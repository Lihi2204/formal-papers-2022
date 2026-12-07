# Bertrand's paradox on a monitor (`arXiv:2211.06749v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Martin Klazar's paper *Bertrand's paradox on a monitor* (`arXiv:2211.06749v2`), proving all continuous, discrete-grid, asymptotic, and integral results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Section 1, Solution 5 coin-flip measure normalization (`main.tex`, lines 79–85, 100–107, and 117–120)**:
   - **Note**: Lines 79–85 specify selecting $a \in C$ uniformly, $d \in (0, 2]$ uniformly, and flipping a fair coin $c \in \{h, t\}$ to obtain $\mathrm{Pr}_{\mathrm{Be}} = 2 - \sqrt{3}$, while lines 100–107 require a probability space $(\Omega, \Sigma, \mu)$ with $\mathrm{Pr}_{\mathrm{Be}} = \mu(F^{-1}[\mathcal{CH}_l])$. Lines 117–120 then equip $\Omega_5 = C \times (0, 2] \times \{h, t\}$ with the product of normalized Lebesgue measures and the counting measure on $\{h, t\}$. With raw counting measure on $\{h, t\}$, the product measure has total mass $2$ rather than $1$, so $(\Omega_5, \Sigma, \mu)$ is not a probability space; if normalized to the fair-coin probability measure giving each coin outcome mass $1/2$, the probability of $\{d > \sqrt{3}\}$ is $(2 - \sqrt{3})/2$ rather than $2 - \sqrt{3}$.
   - **Formalization & Counterexample (`Papers/arxiv_2211_06749/CoinAndContinuumModels.lean`)**: Both variants are formalized on `Solution5Space`: `not_isProbabilityMeasure_solution5UnnormMeasure` and `solution5UnnormMeasure_univ_toReal` prove that the raw counting-measure product `solution5UnnormMeasure` has total mass $2$ (while `bertrandProb_solution5Unnorm` confirms its raw measure of long chords is $2 - \sqrt{3}$), and `bertrandProb_solution5` / `bertrandProb_solution5_ne` prove that under the normalized fair-coin probability measure `solution5Measure`, $\mathrm{Pr}_{\mathrm{Be}} = (2 - \sqrt{3})/2 \ne 2 - \sqrt{3}$.
2. **Section 2, full-chord non-injectivity box indices (`main.tex`, lines 272–275)**:
   - **Note**: For the horizontal non-injectivity example, lines 272–275 write $A = B_{-n,0}(n)$, $A' = B_{n,-1}(n)$, $B = B_{-n,-1}(n)$, and $B' = B_{n,0}(n)$. For $n \ge 1$, the interior of $B_{n,j}(n) = [1, 1 + 1/n] \times [j/n, (j+1)/n]$ lies strictly to the right of $x = 1$, so $B_{n,j}(n)^o \cap C = \emptyset$ and $B_{n,-1}(n), B_{n,0}(n) \notin C(n)$. Replacing the right-hand horizontal index $n$ with $n - 1$ gives $A' = B_{n-1,-1}(n)$ and $B' = B_{n-1,0}(n)$ in $C(n)$ with the stated two-layer horizontal full chord covering $(-1, 1) \times \{0\}$.
   - **Formalization & Counterexample (`Papers/arxiv_2211_06749/GridBoxes.lean`)**: `gridBox_natCast_notMem_circleBoxes` proves `gridBox n (n : ℤ) j ∉ circleBoxes n` for every $n \ge 1$ and $j \in \mathbb{Z}$, while `exists_fullChord_eq_of_pair_ne` proves `(A, A'), (B, B') ∈ discreteChords n`, `{A, A'} ≠ {B, B'}`, and `fullChord n A A' = fullChord n B B'` with $A' = B_{n-1,-1}(n)$ and $B' = B_{n-1,0}(n)$.

## Source & Attribution

- **Title**: *Bertrand's paradox on a monitor*
- **Author(s)**: Martin Klazar
- **Copyright**: Copyright © 2022 Martin Klazar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.06749 (`arXiv:2211.06749v2`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, corollaries, and theorems in `arXiv:2211.06749v2` are formalized in Lean 4.

## Main Results Formalized

- **Continuous Chord Models (Section 1)**:
  - Classical geometric chord probability models on the unit circle $C \subset \mathbb{R}^2$ (`GeometricChord`, `longGeometricChords`, `bertrandProb`):
    - **Solution 1** (random endpoints on $C \times C \setminus \Delta$, surjective and 2-to-1; and bijective half-space restriction $G : S' \to \mathcal{CH}$): $\mathrm{Pr}_{\mathrm{Be}} = 1/3$.
    - **Solution 2** (random signed radius and angle on $[0, \pi) \times (0, 2)$, bijective): $\mathrm{Pr}_{\mathrm{Be}} = 1/2$.
    - **Solution 3** (random midpoint in $D \setminus \{s\}$, injective onto non-diameters; and bijective extension onto $(D \setminus \{s\}) \cup u$): $\mathrm{Pr}_{\mathrm{Be}} = 1/4$.
    - **Solution 4** (Funkenbusch's model on $(C \times \overline{D}) \setminus \{(a,a)\}$, surjective with continuum fibers): $\mathrm{Pr}_{\mathrm{Be}} = 1/3 + \sqrt{3}/(2\pi)$.
    - **Solution 5** (endpoint, chord length in $(0, 2]$, and coin flip on $C \times (0, 2] \times \{h, t\}$): $\mathrm{Pr}_{\mathrm{Be}} = (2 - \sqrt{3})/2$ under the normalized fair-coin probability measure (`bertrandProb_solution5`) and $2 - \sqrt{3}$ under the unnormalized counting-measure product (`bertrandProb_solution5Unnorm`; see `## Formalization Notes`).
    - **Solutions 6 & 7** (continuum-cardinality constructions on $[0, 1]$, achieving every $p \in [0, 1]$ and in particular $\mathrm{Pr}_{\mathrm{Be}} = 2021/2022$).
- **Grid-Box Approximations & Arithmetic Asymptotics (Section 2)**:
  - **Proposition 2.1**: the number of exceptional $\frac{1}{n} \times \frac{1}{n}$ grid boxes (having a corner on $C$) is $O_\varepsilon(n^\varepsilon)$ for every $\varepsilon > 0$.
  - **Proposition 2.2**: Abel's summation formula $\sum_{l < n \le m} a_n f(n) = [A(x)f(x)]_l^m - \int_l^m A(t)f'(t)\,dt$ for continuously differentiable $f$.
  - **Propositions 2.3 & 2.4**: $O(1)$ vertical/horizontal arc-box estimates and quadrant arc-box estimates $|C_{\alpha,\beta}(n)| = [\sin t - \cos t]_\alpha^\beta n + E_n - \Delta_n$ with $E_n = O(1)$ and $0 \le \Delta_n \le O_\varepsilon(n^\varepsilon)$.
  - **Corollary 2.5**: Jacobi divisor-sum formula $|C(n)| = 8n - 4 \sum_{d \mid n^2,\, d = 2e+1} (-1)^e$ and $|C(3)| = 20$.
  - **Corollary 2.6**: $|C(n) \times C(n)| = 64n^2 + O_\varepsilon(n^{1+\varepsilon})$ and $|D(n)| = \pi n^2 + \Delta_n$ with $0 \le \Delta_n \le |C(n)| < 8n$, showing $|D(n)| < \binom{|C(n)|}{2} < |T(n)|$.
  - **Corollary 2.7**: clock-hand proportion $\mathrm{Pr}_{1,3,\Box} = \lim_{n\to\infty} |C_{0,\pi/3}(n)| / |C(n)| = (1 + \sqrt{3}) / 16$.
  - Non-injectivity of full chords $T_{B,B'}(n)$ witnessed at $B_{-n,0}(n), B_{n-1,-1}(n)$ vs. $B_{-n,-1}(n), B_{n-1,0}(n)$ (`exists_fullChord_eq_of_pair_ne`, correcting the right-hand index $n$ to $n-1$; see `## Formalization Notes`).
- **Discrete Monitor Probability (Section 3, Theorem 3.1)**:
  - Counting long physical chords $\mathrm{Ch}(n) = \{(B, B') \in C(n)^2 \mid \exists a \in B^o, b \in (B')^o,\, |ab| > \sqrt{3}\}$ via antipodal subarc decompositions, reflection symmetries, and trigonometric sum asymptotics:
    $$\mathrm{Pr}_{\mathrm{Be},\Box} = \lim_{n\to\infty} \frac{|\mathrm{Ch}(n)|}{|C(n) \times C(n)| - |C(n)|} = \lim_{n\to\infty} \frac{|\mathrm{Ch}(n)|}{|C(n)|^2} = \frac{1+\sqrt{3}}{8} - \frac{\pi(2-\sqrt{3})}{96}.$$
- **Limiting Angular Density & Referee's Double Integral (Section 4)**:
  - For $f(\varphi) = (|\sin\varphi| + |\cos\varphi|)/8$, normalization $\int_0^{2\pi} f(\varphi)\,d\varphi = 1$ and exact evaluation
    $$\int_0^{2\pi} \int_{2\pi/3}^{4\pi/3} f(x) f(x+y)\,dy\,dx = \frac{1+\sqrt{3}}{8} - \frac{\pi(2-\sqrt{3})}{96}.$$

## Module Map

- `Papers/arxiv_2211_06749.lean`: Root umbrella module re-exporting all formalization submodules in `namespace Papers.arxiv_2211_06749`.
- `Papers/arxiv_2211_06749/ContinuousSolutions.lean`: Continuous chord carrier `GeometricChord`, probability operator `bertrandProb`, and Solutions 1, 2, 3, and extended Solution 3.
- `Papers/arxiv_2211_06749/ChordModels.lean`: Bijective half-space restriction of Solution 1 and Funkenbusch's disc-point model (Solution 4).
- `Papers/arxiv_2211_06749/CoinAndContinuumModels.lean`: Coin-flip chord model (Solution 5) and continuum-cardinality models achieving every $p \in [0, 1]$ and $2021/2022$ (Solutions 6 & 7).
- `Papers/arxiv_2211_06749/MonitorDensityIntegral.lean`: Limiting density $f(\varphi) = (|\sin\varphi| + |\cos\varphi|)/8$, decimal bounds, and exact evaluation of the Section 4 double integral.
- `Papers/arxiv_2211_06749/GridBoxes.lean`: Planar $\frac{1}{n} \times \frac{1}{n}$ grid boxes, box approximations $X(n)$, full-chord non-injectivity witness, Proposition 2.1, and Abel's summation formula (Proposition 2.2).
- `Papers/arxiv_2211_06749/ArcCounting.lean`: Counterclockwise entry orientation, vertical/horizontal box partitions, $|C_{\mathrm{v}}(n)| = |C_{\mathrm{h}}(n)| = 4n$, and vertex-entry correspondence with $r_2(n^2)$.
- `Papers/arxiv_2211_06749/CircleBounds.lean`: Propositions 2.3–2.4 and Corollaries 2.5–2.7 (Jacobi divisor-sum formula, $|C(3)| = 20$, disc area bounds, and clock-hand limit).
- `Papers/arxiv_2211_06749/QuadrantSums.lean`: Section 3 subarc index intervals, coordinate-reflection bijections, and $O(1/k)$ trigonometric sum evaluations ($S_1, S_2', S_2''$).
- `Papers/arxiv_2211_06749/AntipodalArcs.lean`: Antipodal arcs $\{a\}^{\mathrm{ap}}$, $\{a\}^{\mathrm{ap},d}$, $X^\cap$, $X^\cup$, $X^{\cup,d}$, box-approximation identities $C_i^\cap(n) = C_{L(i,k)}(n)$ and $C_i^\cup(n) = C_{L'(i,k)}(n)$, and boundary perturbation bounds.
- `Papers/arxiv_2211_06749/LongChords.lean`: Section 3 long physical chords $\mathrm{Ch}(n)$, four-quadrant symmetry $|\mathrm{Ch}(n)| = 4|\mathrm{Ch}_{1\mathrm{q}}(n)|$, and Step 1 subarc product approximation.
- `Papers/arxiv_2211_06749/MonitorBertrandLimit.lean`: Quadrant chord sums $S_1(n), S_2(n), S_3(n), S_2'(n), S_2''(n), S_2'''(n)$, reflection symmetries, asymptotic expansion of $|\mathrm{Ch}(n)|$, and Theorem 3.1 ($\mathrm{Pr}_{\mathrm{Be},\Box}$).
