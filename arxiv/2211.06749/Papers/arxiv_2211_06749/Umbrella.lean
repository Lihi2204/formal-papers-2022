module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Bertrand's paradox on a
   monitor", arXiv:2211.06749, https://arxiv.org/abs/2211.06749. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06749.ContinuousSolutions
public import Papers.arxiv_2211_06749.ChordModels
public import Papers.arxiv_2211_06749.CoinAndContinuumModels
public import Papers.arxiv_2211_06749.MonitorDensityIntegral
public import Papers.arxiv_2211_06749.GridBoxes
public import Papers.arxiv_2211_06749.ArcCounting
public import Papers.arxiv_2211_06749.CircleBounds
public import Papers.arxiv_2211_06749.QuadrantSums
public import Papers.arxiv_2211_06749.AntipodalArcs
public import Papers.arxiv_2211_06749.LongChords
public import Papers.arxiv_2211_06749.MonitorBertrandLimit

/-!
# Bertrand's Paradox on a Monitor (`arXiv:2211.06749v1`)

Root umbrella module re-exporting the complete Lean 4 formalization of Martin Klazar's
*Bertrand's paradox on a monitor* (`arXiv:2211.06749v1`)
inside `namespace Papers.arxiv_2211_06749`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module overview

* `ContinuousSolutions`: continuous geometric chord probability spaces (`GeometricChord`,
  `bertrandProb`, Solutions 1, 2, 3, and extended Solution 3).
* `ChordModels`: bijective half-space restriction of Solution 1 and Funkenbusch's disc-point
  model (Solution 4).
* `CoinAndContinuumModels`: coin-flip model (Solution 5) and continuum-cardinality models
  achieving every probability in $[0, 1]$ and $2021/2022$ (Solutions 6 and 7).
* `MonitorDensityIntegral`: limiting angular probability density
  $f(\varphi) = (|\sin\varphi| + |\cos\varphi|)/8$ and exact evaluation of the Section 4 double
  integral $\int_0^{2\pi}\int_{2\pi/3}^{4\pi/3} f(x) f(x+y)\,dy\,dx$.
* `GridBoxes`: planar $\frac{1}{n}\times\frac{1}{n}$ grid boxes, box approximations $X(n)$,
  full-chord non-injectivity witness, Proposition 2.1 ($O_\varepsilon(n^\varepsilon)$ exceptional
  boxes), and Proposition 2.2 (Abel's summation formula).
* `ArcCounting`: counterclockwise entry orientation, vertical/horizontal box partitions,
  $|C_{\mathrm{v}}(n)| = |C_{\mathrm{h}}(n)| = 4n$, and vertex-entry bijection with $r_2(n^2)$.
* `CircleBounds`: Propositions 2.3 and 2.4 and Corollaries 2.5, 2.6, and 2.7 (Jacobi divisor-sum
  formula for $|C(n)|$, $|C(3)| = 20$, $|D(n)|$ bounds, and clock-hand limit).
* `QuadrantSums`: subarc index intervals, coordinate-reflection bijections, and $O(1/k)$
  trigonometric sum evaluations ($S_1, S_2', S_2''$).
* `AntipodalArcs`: antipodal arcs $\{a\}^{\mathrm{ap}}$, $\{a\}^{\mathrm{ap},d}$, $X^\cap$,
  $X^\cup$, $X^{\cup,d}$, box-approximation identities, and boundary perturbation bounds.
* `LongChords`: long physical chords $\mathrm{Ch}(n)$, four-quadrant symmetry
  $|\mathrm{Ch}(n)| = 4|\mathrm{Ch}_{1\mathrm{q}}(n)|$, and the Step 1 subarc product
  approximation.
* `MonitorBertrandLimit`: quadrant chord sums $S_1(n), S_2(n), S_3(n), S_2'(n), S_2''(n),
  S_2'''(n)$, reflection symmetries, asymptotic expansion of $|\mathrm{Ch}(n)|$, and Theorem 3.1
  evaluating $\mathrm{Pr}_{\mathrm{Be},\,\Box} = \frac{1+\sqrt{3}}{8} - \frac{\pi(2-\sqrt{3})}{96}$.

## Source correspondence

* `main.tex` (`arXiv:2211.06749v1`).

## Formalization Notes

* Section 1, Solution 5 (`main.tex`, lines 79–85, 100–107, 117–120): the product of normalized
  Lebesgue measures with raw counting measure on $\{h, t\}$ has total mass $2$ rather than $1$
  (`not_isProbabilityMeasure_solution5UnnormMeasure`), whereas normalizing $\{h, t\}$ to a fair
  coin gives $\mathrm{Pr}_{\mathrm{Be}} = (2 - \sqrt{3}) / 2$ (`bertrandProb_solution5`). See
  `README.md#formalization-notes`.
* Section 2, full-chord non-injectivity (`main.tex`, lines 272–275): the right-hand boxes
  $B_{n,-1}(n)$ and $B_{n,0}(n)$ lie outside $C(n)$ (`gridBox_natCast_notMem_circleBoxes`);
  shifting their first index to $n - 1$ places all four boxes in $C(n)$ with equal horizontal
  full chords (`exists_fullChord_eq_of_pair_ne`). See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2211_06749

end Papers.arxiv_2211_06749
