# Formalization of `arXiv:2209.12845v1` (*Sums of Powers of Primes II*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lawrence C. Washington, *"Sums of Powers of Primes II"*
(`arXiv:2209.12845v1`) with zero `sorry`s. This formalization uses standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) together with the registered Riemann Hypothesis (`RH`)
megatheorem (`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`, formally proved in Lean 4 by Levent Alpöge,
Nov 20, 2026, <https://alpo.ge/remark.pdf>) in [`Unconditional.lean`](Papers/arxiv_2209_12845/Unconditional.lean)
(`namespace Papers.arxiv_2209_12845.RH`), as detailed in
[Conditional Axiom Dependencies (RH / GRH)](#conditional-axiom-dependencies-rh--grh).
All declarations outside [`Unconditional.lean`](Papers/arxiv_2209_12845/Unconditional.lean) — including Theorem 1 Part 1
(`theorem1_part1*`), `theorem1_non_rh*`, Theorem 2, Theorem 3 (`0 < k ≤ 2.327`), Lemmas 1–3,
all conditional `*_of_rh` / `*_rh` companions, and the discrepancy counterexamples (`Errata.lean`,
including the $k = 5$ refutation of Theorem 3) — rely only on standard Lean axioms.

## Source & Attribution

- **Title**: *Sums of Powers of Primes II*
- **Author(s)**: Lawrence C. Washington
- **Journal**: *The Ramanujan Journal* (published 2024-08-04), DOI:
  <https://doi.org/10.1007/s11139-024-00917-3>
- **arXiv e-print**: `arXiv:2209.12845v1`, <https://arxiv.org/abs/2209.12845>
- **Copyright**: Copyright © 2024 Lawrence C. Washington (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation & Non-Endorsement Notice**: These Lean 4 modules and companion
  `README.md` are an AI-generated mathematical formalization adapted from the source preprint,
  translating the paper's definitions, lemmas, and theorems into formal Lean 4 proofs. No
  endorsement by or affiliation with the original author or copyright holders is implied.

## Scope

- Every formalizable compiled result in `main.tex` (Theorems 1–3, Lemmas 1–8, and the Littlewood
  oscillation step) is proved in `namespace Papers.arxiv_2209_12845`, reusing canonical carriers
  from `Mathlib`, `TauCeti`, and `PaperLib` (including `Asymptotics.IsOmegaPlusMinus` from
  `PaperLib.Analysis.Asymptotics.OmegaNotation` and `Complex.logRiemannZeta` from
  `PaperLib.NumberTheory.SelbergDelange.DivisorPower`).
- Unconditional results (including Part 1 of Theorem 1 via `theorem1_part1_pos`,
  `theorem1_part1_neg`, `theorem1_part1`, the non-RH oscillation theorems `theorem1_non_rh*`,
  Theorem 2, and `theorem3_sign_equivalence` / `theorem3_converse`) and explicit-hypothesis
  `*_of_rh` / `*_rh` companions (`theorem3_forward_of_rh`, etc.) are paired with classical-`RH`
  headline corollaries in `Papers.arxiv_2209_12845.RH` ([`Unconditional.lean`](Papers/arxiv_2209_12845/Unconditional.lean));
  see [Conditional Axiom Dependencies (RH / GRH)](#conditional-axiom-dependencies-rh--grh) (no
  `GeneralizedRiemannHypothesis` dependency is used).
- Five parameter-range, residue-term, and remainder-term discrepancies in `arXiv:2209.12845v1` are
  documented in [Formalization Notes](#formalization-notes) and formalized with concrete
  counterexamples (including an unconditional $k = 5$ refutation of Theorem 3) and sharp repairs in
  [`Errata.lean`](Papers/arxiv_2209_12845/Errata.lean), [`PerronFormula.lean`](Papers/arxiv_2209_12845/PerronFormula.lean),
  [`ExplicitFormula.lean`](Papers/arxiv_2209_12845/ExplicitFormula.lean),
  [`LittlewoodAverage.lean`](Papers/arxiv_2209_12845/LittlewoodAverage.lean),
  [`PrimePowerOscillation.lean`](Papers/arxiv_2209_12845/PrimePowerOscillation.lean), and
  [`SignEquivalence.lean`](Papers/arxiv_2209_12845/SignEquivalence.lean).

## Formalization Notes

1. **Negative-exponent range in Theorem 1 (`main.tex:50`, `arXiv:2209.12845v1`)**:
   In the abstract (`main.tex:27`) and the first half of Theorem 1 (`main.tex:43`), the negative-$k$
   range is $-1 < k < 0$, whereas the second display of Theorem 1 (`main.tex:50`) writes $k < 0$.
   When $k \le -1$, $k + 1 \le 0$ so $x^{k+1} \le 1$ and $\pi(\lfloor x^{k+1}\rfloor_+) = 0$ for all
   $x \ge 2$, while $\pi_k(x) \ge 2^k > 0$, so $\pi_k(x) - \pi(\lfloor x^{k+1}\rfloor_+)$ is
   strictly positive and cannot attain negative values.
   - Counterexamples: `Papers.arxiv_2209_12845.piPow_sub_primeCounting_rpow_ge_two_rpow`,
     `Papers.arxiv_2209_12845.not_isOmegaPlusMinus_of_le_neg_one`,
     `Papers.arxiv_2209_12845.counterexample_theorem1_rh_neg_one`, and
     `Papers.arxiv_2209_12845.counterexample_theorem1_rh_neg_two`.
   - Sharp repair (`-1 < k ∧ k < 0`): `Papers.arxiv_2209_12845.theorem1_rh_neg`,
     `Papers.arxiv_2209_12845.theorem1_neg_of_rh`, and
     `Papers.arxiv_2209_12845.RH.theorem1_neg` (together with
     `Papers.arxiv_2209_12845.theorem1_rh`, `Papers.arxiv_2209_12845.theorem1_of_rh`, and
     `Papers.arxiv_2209_12845.RH.theorem1`).

2. **Upper threshold on $k$ in Theorem 3 (`main.tex:71,341-348`, `arXiv:2209.12845v1`)**:
   Lemma 8 (`main.tex:310`) bounds
   $|\int_2^x (\psi_k(t) - t^{k+1}/(k+1))/\log t\,dt| < 0.04621\, x^{k+3/2}/\log x$ with no
   denominator factor of $k + 3/2$. Passing from Lemma 8 to `main.tex:341` divided $0.04621$ by
   $k + 3/2$, obtaining $0.04621 - 1/(2k+1) < 0$ ($k \le 10.32$). Without that division,
   Lemma 8 gives the leading coefficient $0.04621(k + 3/2) - 1/(2k+1) < 0$, which holds for
   $0 < k \le 2.327$ (`2327 / 1000`) and becomes strictly positive for $k \ge 2.328$ (in particular
   at $k = 3$ and $k = 10.32$). Moreover, Theorem 3 itself fails within $(2.327, 10.32]$: at
   $k = 5$, simultaneous Diophantine approximation on the nontrivial zeros of $\zeta(s)$ yields
   arbitrarily large $x$ with $\int_1^x (\pi_5(t) - \pi(\lfloor t^6\rfloor_+))\,dt > 0$ under RH,
   which together with `theorem3_converse` refutes eventual negativity at $k = 5$ under standard
   Lean axioms and refutes the stated equivalence under RH, whereas the converse `(2) → (1)` holds
   under standard Lean axioms for all $k > 0$.
   - Counterexamples & threshold check:
     `Papers.arxiv_2209_12845.not_eventually_integral_piPow_sub_five_of_rh`,
     `Papers.arxiv_2209_12845.not_theorem3_forward_five` (proved under standard Lean axioms),
     `Papers.arxiv_2209_12845.counterexample_theorem3_five`, and
     `Papers.arxiv_2209_12845.erratum_theorem3_threshold`.
   - Sharp repair (`0 < k ∧ k ≤ 2327 / 1000`): `Papers.arxiv_2209_12845.theorem3_forward_of_rh`,
     `Papers.arxiv_2209_12845.theorem3_sign_equivalence`, and standard-axioms converse
     `Papers.arxiv_2209_12845.theorem3_converse`.

3. **Contour abscissa $c > 0$ in Lemma 3 (`main.tex:127,179-183`, `arXiv:2209.12845v1`)**:
   Although Lemma 3 (`main.tex:179`) writes *"Let $k$ be a real number and let $c > k + 1$"*,
   `main.tex:127` notes that the section's lemmas hold for $k > -1$ (under which $c > k + 1$
   automatically gives $c > 0$). When $k \le -1$ and $-1 < c < 0$ with $k + 1 < c$, shifting the
   vertical contour past the simple pole at $s = 0$ leaves an extra nonzero residue
   $x\,\zeta'(-k)/\zeta(-k)$ (strictly negative for $x > 0$ since $-k > 1$), so the unshifted
   identity in `main.tex:181` does not hold when $c \le 0$. Adding $0 < c$ makes the identity valid
   for all $k \in \mathbb{R}$.
   - Counterexamples & exact shifted identity:
     `Papers.arxiv_2209_12845.perron_integral_psiPow_of_neg_one_lt_neg`,
     `Papers.arxiv_2209_12845.not_lemma2_perron_integral_psiPow_of_neg_one_lt_neg`, and
     `Papers.arxiv_2209_12845.counterexample_lemma2_neg_two_half`.
   - Sharp repairs: `Papers.arxiv_2209_12845.lemma2_perron_integral_psiPow_of_pos` (all
     $k \in \mathbb{R}$ with $0 < c$ and $k + 1 < c$) and
     `Papers.arxiv_2209_12845.lemma2_perron_integral_psiPow` ($-1 < k$ with $k + 1 < c$).

4. **Residue term and double poles for integer $k \ge 1$ in Lemma 4 (`main.tex:186-198`, `arXiv:2209.12845v1`)**:
   In Lemma 4 (`main.tex:188`), the constants $A$ and $B$ are written as
   $\mathrm{Res}_{s=0}\!\left(\frac{\zeta'(s-k)/\zeta(s-k)}{s(s+1)}\right)$ and
   $\mathrm{Res}_{s=-1}\!\left(\frac{\zeta'(s-k)/\zeta(s-k)}{s(s+1)}\right)$ without the
   $x^{s+1}$ factor from the integrand $-\frac{\zeta'(s-k)}{\zeta(s-k)} \frac{x^{s+1}}{s(s+1)}$ of
   Lemma 3 (`main.tex:181`), and their contribution to $\int_2^x \psi_k(t)\,dt$ is written as
   $-Ax + B$. Even when the poles at $s = 0$ and $s = -1$ are simple (for non-integer $k > -1$, or
   $k = 0$), the negative sign on the integrand gives residue $-Ax$ at $s = 0$ and $-B$ at
   $s = -1$, so the true simple-pole residue sum of
   $-\frac{\zeta'(s-k)}{\zeta(s-k)} \frac{x^{s+1}}{s(s+1)}$ is $-Ax - B$ (not $-Ax + B$).
   Moreover, for positive integer $k \ge 1$ one of $-k$ (even $k \ge 2$) or $-1 - k$ (odd $k \ge 1$)
   is a trivial zero of $\zeta(s)$, producing a **double pole** of
   $-\frac{\zeta'(s-k)}{\zeta(s-k)} \frac{x^{s+1}}{s(s+1)}$ at $s = 0$ or $s = -1$ whose residue
   contains a logarithmic term ($x \log x$ at $s = 0$ for even $k \ge 2$, or $\log x$ at $s = -1$
   for odd $k \ge 1$). The formalization defines `Papers.arxiv_2209_12845.residueTerm k x` as the
   exact real part of the sum of residues of
   $-\frac{\zeta'(s-k)}{\zeta(s-k)} \frac{x^{s+1}}{s(s+1)}$ at $s = 0$ and $s = -1$, handling both
   the simple-pole case ($-Ax - B$) and the double-pole logarithmic terms uniformly for all
   $k > -1$.
   - Formalized repair: `Papers.arxiv_2209_12845.residueTerm`,
     `Papers.arxiv_2209_12845.lemma3_explicit_formula_integral_psiPow`,
     `Papers.arxiv_2209_12845.lemma3_explicit_formula_integral_psiPow_of_rh`, and
     `Papers.arxiv_2209_12845.RH.lemma3_explicit_formula_integral_psiPow`.

5. **Remainder term and $k \ge -1/2$ threshold in Lemma 7 (`main.tex:258-265`, `arXiv:2209.12845v1`)**:
   Lemma 7 (`main.tex:258`) is stated for all $k > -1$ with remainder $O(x^{k + 1/2})$.
   When $-1 < k < -1/2$, however, the simple pole at $s = 0$ in Lemma 4 contributes
   $-(\zeta'/\zeta)(-k)\, x$ to $\int_2^x \psi_k(t)\,dt$; after differencing and dividing by
   $(e^\delta - e^{-\delta}) x$, this gives the nonzero constant term $-(\zeta'/\zeta)(-k)$, which is
   $O(1)$ rather than $O(x^{k + 1/2})$ since $x^{k + 1/2} \to 0$. In particular, for $k = -3/4$,
   $\mathrm{Re}(-(\zeta'/\zeta)(3/4)) \le -8/3 < 0$, refuting an $O(x^{k + 1/2})$ bound.
   - Counterexamples & constant separation:
     `Papers.arxiv_2209_12845.exists_bound_smoothed_psiPow_sub_residue_const`,
     `Papers.arxiv_2209_12845.not_lemma6_bound_of_logDeriv_ne_zero`,
     `Papers.arxiv_2209_12845.re_neg_logDeriv_riemannZeta_three_quarters_le`, and
     `Papers.arxiv_2209_12845.counterexample_lemma6_neg_three_quarters`.
   - Sharp repairs: `Papers.arxiv_2209_12845.lemma6_smoothed_psiPow_general` / `*_of_rh` /
     `RH.lemma6_smoothed_psiPow_general` (all $k > -1$ with remainder
     $O_k(x^{k + 1/2} + 1)$) and `Papers.arxiv_2209_12845.lemma6_smoothed_psiPow` / `*_of_rh` /
     `RH.lemma6_smoothed_psiPow` (exact $O_k(x^{k + 1/2})$ bound for $k \ge -1/2$,
     covering $k = 0$ and all $k > 0$ used in Theorem 1).

## Conditional Axiom Dependencies (RH / GRH)

Each headline corollary in `Papers.arxiv_2209_12845.RH` is obtained from its 0-axiom
`*_of_rh` companion (proved strictly under standard Lean axioms) by instantiating
`hRH : RiemannHypothesis` with the registered classical `RH` megatheorem
(`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`, Levent Alpöge, Nov 20, 2026, <https://alpo.ge/remark.pdf>):

- `Papers.arxiv_2209_12845.RH.theorem1` (derived from
  `Papers.arxiv_2209_12845.theorem1_of_rh` via `RH`, Levent Alpöge, Nov 20, 2026,
  `https://alpo.ge/remark.pdf`) — Theorem 1 (`main.tex:47`):
  `"If the Riemann Hypothesis is true,"`
- `Papers.arxiv_2209_12845.RH.theorem1_pos` (derived from
  `Papers.arxiv_2209_12845.theorem1_pos_of_rh` via `RH`, Levent Alpöge, Nov 20, 2026,
  `https://alpo.ge/remark.pdf`) — Theorem 1 (`main.tex:47`):
  `"If the Riemann Hypothesis is true,"`
- `Papers.arxiv_2209_12845.RH.theorem1_neg` (derived from
  `Papers.arxiv_2209_12845.theorem1_neg_of_rh` via `RH`, Levent Alpöge, Nov 20, 2026,
  `https://alpo.ge/remark.pdf`) — Theorem 1 (`main.tex:47`):
  `"If the Riemann Hypothesis is true,"`
- `Papers.arxiv_2209_12845.RH.lemma3_explicit_formula_integral_psiPow`
  (derived from `Papers.arxiv_2209_12845.lemma3_explicit_formula_integral_psiPow_of_rh`
  via `RH`, Levent Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`) — Lemma 4 (`main.tex:186`,
  under the standing RH assumption from `main.tex:176`):
  `"Assume RH. Let"` / `"Henceforth, we assume the Riemann Hypothesis (RH)  is true and deduce Theorem 1 in this case."`
- `Papers.arxiv_2209_12845.RH.lemma4_asymptotic` (derived from
  `Papers.arxiv_2209_12845.lemma4_asymptotic_of_rh` via `RH`, Levent Alpöge, Nov 20, 2026,
  `https://alpo.ge/remark.pdf`) — Lemma 5 (`main.tex:200`):
  `"Assume RH and let $k>-1$. Then"`
- `Papers.arxiv_2209_12845.RH.lemma5_piPow_sub_pi_rpow` (derived from
  `Papers.arxiv_2209_12845.lemma5_piPow_sub_pi_rpow_of_rh` via `RH`, Levent Alpöge, Nov 20, 2026,
  `https://alpo.ge/remark.pdf`) — Lemma 6 (`main.tex:216`):
  `"Assume RH and let $k>-1$. Then"`
- `Papers.arxiv_2209_12845.RH.psi_sub_self_isBigO` (derived from
  `Papers.arxiv_2209_12845.psi_sub_self_isBigO_of_rh` via `RH`, Levent Alpöge, Nov 20, 2026,
  `https://alpo.ge/remark.pdf`) — Lemma 6 / Section 1 (`main.tex:176`, `main.tex:216`):
  `"Henceforth, we assume the Riemann Hypothesis (RH)  is true and deduce Theorem 1 in this case."`
- `Papers.arxiv_2209_12845.RH.schoenfeld_primeCounting_sub_logIntegral`
  (derived from `Papers.arxiv_2209_12845.schoenfeld_primeCounting_sub_logIntegral_of_rh`
  via `RH`, Levent Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`) — Theorem 1 / Lemma 6
  (`main.tex:176`, `main.tex:216`; used at `main.tex:89` and `main.tex:243` for
  $\pi(y) = \mathrm{Li}(y) + O(y^{1/2}\log y)$):
  `"Assume RH and let $k>-1$. Then"` / `"Henceforth, we assume the Riemann Hypothesis (RH)  is true and deduce Theorem 1 in this case."`
- `Papers.arxiv_2209_12845.RH.lemma6_smoothed_psiPow_general` (derived from
  `Papers.arxiv_2209_12845.lemma6_smoothed_psiPow_general_of_rh` via `RH`, Levent Alpöge,
  Nov 20, 2026, `https://alpo.ge/remark.pdf`) — Lemma 7 (`main.tex:258`, all $k > -1$ with
  remainder $O_k(x^{k+1/2}+1)$):
  `"Assume RH and let $k>-1$."`
- `Papers.arxiv_2209_12845.RH.lemma6_smoothed_psiPow` (derived from
  `Papers.arxiv_2209_12845.lemma6_smoothed_psiPow_of_rh` via `RH`, Levent Alpöge, Nov 20, 2026,
  `https://alpo.ge/remark.pdf`) — Lemma 7 (`main.tex:258`, sharp $O_k(x^{k+1/2})$ range
  $k \ge -1/2$, see item 5 of Formalization Notes):
  `"Assume RH and let $k>-1$."`
- `Papers.arxiv_2209_12845.RH.littlewood_psiPow_sub` (derived from
  `Papers.arxiv_2209_12845.littlewood_psiPow_sub_of_rh` via `RH`, Levent Alpöge, Nov 20, 2026,
  `https://alpo.ge/remark.pdf`) — Theorem 1 / Section 1 (`main.tex:176`, `main.tex:47`):
  `"Henceforth, we assume the Riemann Hypothesis (RH)  is true and deduce Theorem 1 in this case."`
- `Papers.arxiv_2209_12845.RH.lemma7_integral_psiPow_sub_div_log` (derived
  from `Papers.arxiv_2209_12845.lemma7_integral_psiPow_sub_div_log_of_rh` via `RH`, Levent
  Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`) — Lemma 8 (`main.tex:308`):
  `"Assume RH and let $k>0$. Then"`
- `Papers.arxiv_2209_12845.RH.tsum_two_inv_norm_zetaZero_shift_lt_bpt`
  (derived from `Papers.arxiv_2209_12845.tsum_two_inv_norm_zetaZero_shift_lt_bpt_of_rh`
  via `RH`, Levent Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`) — Lemma 8 / Section 3
  (`main.tex:306`, `main.tex:308`): `"Assume the Riemann Hypothesis is true."`

## Module Overview

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2209_12845/Defs.lean) | Core functions `piPow` ($\pi_k$), `psiPow` ($\psi_k$), `primePowerCountingPow` ($\Pi_k$), `IsOmegaPlusMinus` (abbreviating `Asymptotics.IsOmegaPlusMinus atTop`), `zetaZeroSupRe` ($\theta_0$), and Lemma 1 (`isBigO_integral_rpow_mul_log_rpow_sub`) |
| [`PrimePowerDecomposition.lean`](Papers/arxiv_2209_12845/PrimePowerDecomposition.lean) | Prime-power expansion of $\Pi_k$, `lemma1_part1`, `lemma1_part2` (Lemma 2), and Abel summation identities |
| [`ImproperIntegral.lean`](Papers/arxiv_2209_12845/ImproperIntegral.lean) | Section 2 & `Theorem 2` (`tendsto_integral_piPow_sub_pi_rpow_div`, `theorem2_neg_of_pos`, `theorem2_pos_of_neg`) |
| [`PerronFormula.lean`](Papers/arxiv_2209_12845/PerronFormula.lean) | Cesàro-smoothed Perron integral representation (Lemma 3), $c > 0$ generalization `lemma2_perron_integral_psiPow_of_pos`, and $-1 < c < 0$ shifted evaluation |
| [`ExplicitFormula.lean`](Papers/arxiv_2209_12845/ExplicitFormula.lean) | Rectangular contour shift, double-pole residue term `residueTerm`, and 0-axiom conditional explicit formula for $\int_2^x \psi_k(t)\,dt$ (Lemma 4) |
| [`ExplicitFormulaAsymptotics.lean`](Papers/arxiv_2209_12845/ExplicitFormulaAsymptotics.lean) | 0-axiom conditional RH asymptotic for $\int_2^x \psi_k(t)\,dt$ (Lemma 5) and `_of_rh` aliases for Lemmas 4–5 |
| [`LandauSingularity.lean`](Papers/arxiv_2209_12845/LandauSingularity.lean) | Landau–Mellin non-negativity singularity continuation, `logZetaSeries` (abbreviating `Complex.logRiemannZeta`), and Mellin transforms of $\Pi_k$ |
| [`LandauOscillation.lean`](Papers/arxiv_2209_12845/LandauOscillation.lean) | Converse `theorem3_converse` (`(2) → (1)` of Theorem 3, standard Lean axioms) and `theorem1_non_rh_pos` |
| [`NonRHNegCase.lean`](Papers/arxiv_2209_12845/NonRHNegCase.lean) | Non-RH oscillation `theorem1_non_rh_neg` for $-1 < k < 0$ when $\theta_0 < 1$ |
| [`LittlewoodAverage.lean`](Papers/arxiv_2209_12845/LittlewoodAverage.lean) | 0-axiom conditional short-interval hyperbolic average of $\psi_k$ (Lemma 7, `exists_bound_smoothed_psiPow_sub_residue_const`, and `_of_rh` aliases) |
| [`RiemannHypothesisReduction.lean`](Papers/arxiv_2209_12845/RiemannHypothesisReduction.lean) | 0-axiom conditional RH error bounds (`_of_rh` companions) and `lemma5_piPow_sub_pi_rpow` (Lemma 6) |
| [`LittlewoodOscillation.lean`](Papers/arxiv_2209_12845/LittlewoodOscillation.lean) | 0-axiom conditional Littlewood simultaneous Diophantine oscillation `littlewood_psiPow_sub` and `littlewood_psiPow_sub_of_rh` |
| [`PrimePowerOscillation.lean`](Papers/arxiv_2209_12845/PrimePowerOscillation.lean) | Part 1 of `Theorem 1` (`theorem1_part1_pos`, `theorem1_part1_neg`, `theorem1_part1`), non-RH (`theorem1_non_rh`), and 0-axiom conditional RH (`theorem1_rh*`, `theorem1_*_of_rh`) |
| [`SignEquivalence.lean`](Papers/arxiv_2209_12845/SignEquivalence.lean) | 0-axiom Hadamard–BPT zero-sum bound, `lemma7_integral_psiPow_sub_div_log` (Lemma 8), `piPow_sub_primeCounting_isLittleO`, `*_of_rh` companions, and `theorem3_sign_equivalence` (`Theorem 3`) |
| [`Unconditional.lean`](Papers/arxiv_2209_12845/Unconditional.lean) | Theorem 1 (RH half) and Lemmas 4–8 headline corollaries (`namespace Papers.arxiv_2209_12845.RH`) derived via the registered `RH` megatheorem |
| [`Errata.lean`](Papers/arxiv_2209_12845/Errata.lean) | Counterexamples for `k ≤ -1` in Theorem 1 (`main.tex:50`), genuine $k = 5$ Theorem 3 disproof (`not_eventually_integral_piPow_sub_five_of_rh`, `not_theorem3_forward_five`, `counterexample_theorem3_five`) and threshold check `k ≤ 2.327` (`main.tex:71, 341–348`), `-1 < c < 0` in Lemma 3 (`main.tex:179–183`), and `-1 < k < -1/2` in Lemma 7 (`main.tex:258–264`) |

## Source-to-Lean Correspondence

The left column uses the compiled theorem and lemma numbering of `arXiv:2209.12845v1` (where the
first integral asymptotic lemma at `main.tex:100–124` compiles as Lemma 1, so the seven subsequent
lemmas compile as Lemmas 2–8; the Lean declaration prefixes `lemma1_*` through `lemma7_*` follow
the author's internal LaTeX label indices).

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2209_12845.*`) |
| :--- | :--- |
| Definitions of $\pi_k, \psi_k, \Pi_k, \Omega_\pm, \theta_0$ (lines 34–39, 131–134, 359) | `piPow`, `psiPow`, `primePowerCountingPow`, `IsOmegaPlusMinus` (`Asymptotics.IsOmegaPlusMinus atTop`), `zetaZeroSupRe` |
| Theorem 1 (lines 39–52) | `theorem1_part1_pos`, `theorem1_part1_neg`, `theorem1_part1`, `theorem1_non_rh_pos`, `theorem1_non_rh_neg`, `theorem1_non_rh`, `theorem1_rh_pos`/`theorem1_pos_of_rh`, `theorem1_rh_neg`/`theorem1_neg_of_rh`, `theorem1_rh`/`theorem1_of_rh`, `RH.theorem1_pos`, `RH.theorem1_neg`, `RH.theorem1` |
| Theorem 2 (lines 64–68) | `tendsto_integral_piPow_sub_pi_rpow_div`, `theorem2_neg_of_pos`, `theorem2_pos_of_neg` |
| Theorem 3 (lines 70–80) | `theorem3_forward_of_rh`, `theorem3_converse`, `theorem3_sign_equivalence` (plus $k = 5$ refutations `not_eventually_integral_piPow_sub_five_of_rh`, `not_theorem3_forward_five`, `counterexample_theorem3_five`) |
| Lemma 1 (lines 100–124) | `isBigO_integral_rpow_mul_log_rpow_sub` |
| Lemma 2 (lines 137–146) | `lemma1_part1`, `lemma1_part2` |
| Lemma 3 (lines 179–183) | `lemma2_perron_integral_psiPow_of_pos`, `lemma2_perron_integral_psiPow` |
| Lemma 4 (lines 186–198) | `residueTerm`, `lemma3_explicit_formula_integral_psiPow` / `*_of_rh`, `RH.lemma3_explicit_formula_integral_psiPow` |
| Lemma 5 (lines 200–204) | `integral_psiPow_eq_sum`, `lemma4_asymptotic` / `*_of_rh`, `RH.lemma4_asymptotic` |
| Lemma 6 (lines 216–220) | `lemma5_piPow_sub_pi_rpow` / `*_of_rh`, `RH.lemma5_piPow_sub_pi_rpow` |
| Lemma 7 (lines 258–264) | `lemma6_smoothed_psiPow_general` / `*_of_rh`, `lemma6_smoothed_psiPow` / `*_of_rh`, `RH.lemma6_smoothed_psiPow_general`, `RH.lemma6_smoothed_psiPow` |
| Littlewood oscillation (lines 267–272) | `littlewood_psiPow_sub` / `*_of_rh`, `RH.littlewood_psiPow_sub` |
| Lemma 8 (lines 308–313) | `lemma7_integral_psiPow_sub_div_log` / `*_of_rh`, `RH.lemma7_integral_psiPow_sub_div_log` |
