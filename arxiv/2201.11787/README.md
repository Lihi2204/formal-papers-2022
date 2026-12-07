# A New Perspective on Impartial and Unbiased Apportionment (`arXiv:2201.11787v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ross Hyman and Nicolaus Tideman, *A New Perspective on Impartial and Unbiased Apportionment* (`arXiv:2201.11787v2`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

All mathematical definitions, identities, optimality results, paradox immunity theorems, counterexamples, power-law limits, and lognormal results formalized from Ross Hyman and Nicolaus Tideman, *A New Perspective on Impartial and Unbiased Apportionment* (`arXiv:2201.11787v2`), hold as stated when standard positivity and non-degeneracy assumptions (such as positive divisor $D > 0$, positive state populations $v_c > 0$, positive family index $f \ge 1$ where singular formulas involve $\log f$ or $f^\beta$ for $\beta < 0$, and positive lognormal parameters $v_g, \sigma > 0$) are made explicit.

### Minor Presentation Notes

- **Table 1 rounded quota display (`main.tex`, lines 112–145)**: Table 1 displays individual state quotas rounded to three decimal places alongside family quota totals computed from unrounded 2020 Census populations; consequently, the sums of the printed 3-decimal state quotas in Families 1, 7, and 9 (`11.882`, `22.845`, `27.732`) differ by `0.001` from the printed family totals (`11.883`, `22.846`, `27.733`), while yielding identical Webster roundings (`12`, `23`, `28`).

## Source & Attribution

- **Title**: *A New Perspective on Impartial and Unbiased Apportionment*
- **Author(s)**: Ross Hyman, Nicolaus Tideman
- **Copyright**: Copyright © 2022 Ross Hyman, Nicolaus Tideman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.11787 (`arXiv:2201.11787v2`); arXiv econ.GN (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical theory developed in Sections 3–11, Figure 1, and Table 1 of `arXiv:2201.11787v2`, proved under standard Lean axioms:

1. **The Apportionment Slide Rule (`SlideRule.lean`, Section 3 & Figure 1)**:
   - Divisor-method quotas $q_c = v_c / D$, valid rounding rules $r(f) \in [f, f+1]$, seat assignment via rounding marks (`slideRuleSeats`), equivalence with the Seats-Ruler segment condition $r(f-1) \le q_c < r(f)$, and standard rules (Adams, Huntington–Hill, Dean, Webster, Jefferson).
   - Definitions of `ImmuneToNewStatesParadox` and `ImmuneToAlabamaParadox`, the general monotonicity criterion ($D \mapsto D \cdot r(f, D)$ non-decreasing on $(0, \infty)$), its smooth and log-derivative forms ($\frac{d \log r}{d \log D} \ge -1$), immunity of all divisor methods, and the Figure 1 slide-rule example ($D = 100$ vs. $D = 130$ on populations $300, 400, 500$).

2. **Families of States & Impartial Apportionment (`Families.lean`, Sections 4–5 & Table 1)**:
   - Partitioning states into $f$-families $\{c \in S \mid \lfloor q_c \rfloor_+ = f\}$, family counts $N_f$, family quotas $Q_f$, family seats $S_f$, and lower/upper seat counts $M_f = (f+1)N_f - S_f$ and $M_{f+1} = S_f - f N_f$ (Eq. 1).
   - Monotone within-family seat assignment (`familyMethod`), uniqueness of state seat allocations and threshold marks (`familyApportionment_unique_on_family`), closeness optimality of Webster rounding (minimizing $|S - Q|$) and Huntington–Hill rounding (minimizing $|\log S - \log Q|$), impartiality (`IsImpartialFamilyMethod`) of family methods depending only on $Q_f$, singleton coincidence with state rounding, and verification of Table 1 on the four differing 2020 Census families (`1`-, `6`-, `7`-, and `9`-families).

3. **Paradoxes for Impartial Family Apportionment (`FamilyParadoxes.lean`, Sections 6–7)**:
   - Boundary-crossing jump identity when a state crosses $q = f + 1$, integer-shift invariance of Webster rounding, immunity of Webster for families to both the Alabama paradox (`websterFamilyMethod_immune_to_alabama`) and the multiple-solution paradox (`websterFamilyMethod_no_multiple_solutions`).
   - Explicit counterexamples for Huntington–Hill applied to families: the two-state total-seat drop (`0.999, 1.43` scaled by `1001/999`), the three-state multiple-solution paradox (`+ 62.4375`, total `65` seats with distinct allocations `(1, 2, 62)` and `(1, 1, 63)`), and the four-state Alabama paradox (`+ 999`).
   - Explicit three-state Alabama paradox counterexample for iterated family-of-families Webster apportionment (`0.99999, 1.7, 2.6`).
   - New States paradox counterexample for Webster for families (`2.6, 5.3` vs. `2.6, 5.3, 2.7`) and the general impossibility theorem (`impartial_not_immune_to_new_states`) showing that no quota-respecting apportionment method on $\ge 3$ states can be both impartial and immune to the New States paradox.

4. **Unbiased Apportionment & Paradox Immunity (`Unbiased.lean`, Sections 8–9)**:
   - Expected family quota $\langle Q_f \rangle$ and expected family seats $\langle S_f \rangle$ (Eqs. 2–3), the integration-by-parts identity $\langle S_f \rangle - \langle Q_f \rangle = \frac{1}{D}\int_{fD}^{(f+1)D} I(v)\,dv - I(rD)$ (Eq. 6), the unbiasedness characterization $I(rD) = \frac{1}{D}\int_{fD}^{(f+1)D} I(v)\,dv$ (Eq. 7), and existence, uniqueness, strict interiority, and inverse-CDF representation of `unbiasedRoundingMark` (Eq. 8).
   - Derivative identities $\frac{d(rD)}{dD} \ge 0$ and $\frac{d\log r}{d\log D} \ge -1$ (Eqs. 9–11) and universal immunity of a priori unbiased apportionment methods to both the New States and Alabama paradoxes (`unbiasedMethod_immune_to_paradoxes`).

5. **Power Law Distributions (`PowerLaw.lean`, Section 10)**:
   - Power-law unbiased rounding marks $r_\beta(f) = \left(\frac{(f+1)^{\beta+1} - f^{\beta+1}}{\beta + 1}\right)^{1/\beta}$ (Eq. 12), unbiasedness and $D$-independence (homogeneous divisor methods), and characterization of scale-invariant continuous densities on $(0, \infty)$ as power laws (`scaleInvariant_density_eq_powerLaw`).
   - Special values and limits at $\beta \in \{-\infty, -2, -1, 0, 1, 2, +\infty\}$ recovering Adams, Huntington–Hill, logarithmic, scale-free, Webster, linear-density, and Jefferson rules (Eqs. 13–19), strict monotonicity of $r_\beta(f)$ in $\beta$ for $f \ge 1$, and non-derivability of Dean's rule from any power law (`deanRule_not_powerLaw`).

6. **Lognormal Distributions (`Lognormal.lean`, Section 11)**:
   - Lognormal cumulative distribution function $I_{LN}(q, \log q_g, \sigma)$ built on `TauCeti.Probability.logNormalMeasure`, its scaling identity $I_{LN}(qD, \log(q_g D), \sigma) = I_{LN}(q, \log q_g, \sigma)$, and the closed-form integral identity for $\int_f^{f+1} I_{LN}(q, \log q_g, \sigma)\,dq$ (Eqs. 20–21).
   - Unbiasedness, strict interiority, paradox immunity when $v_g$ and $\sigma$ are fixed a priori (`logNormalMethod_immune_to_paradoxes`), and non-homogeneity (`logNormalRoundingMark_not_divisor`, proving $r_{LN}(f, D)$ depends nontrivially on $D$ and is therefore not a divisor method).

### Empirical & Numerical Scope Notes

Sections 1–2 and 12 are historical/summary prose. In Section 11, Figure 2 (`distributionbw.eps`) and Table 3 (`logvstats`) display empirical U.S. Census log-population histograms and sample moments (1960–2020) motivating the lognormal model, and Tables 2 and 4 tabulate decimal approximations of power-law and lognormal rounding marks; these empirical data summaries and rounded decimal tables are outside the deductive mathematical theorems formalized above.

## Module Map

- `Papers/arxiv_2201_11787.lean`: Root module re-exporting all six formalization modules.
- `Papers/arxiv_2201_11787/SlideRule.lean`: Section 3 and Figure 1.
- `Papers/arxiv_2201_11787/Families.lean`: Sections 4–5 and Table 1.
- `Papers/arxiv_2201_11787/FamilyParadoxes.lean`: Sections 6–7.
- `Papers/arxiv_2201_11787/Unbiased.lean`: Sections 8–9.
- `Papers/arxiv_2201_11787/PowerLaw.lean`: Section 10.
- `Papers/arxiv_2201_11787/Lognormal.lean`: Section 11.
