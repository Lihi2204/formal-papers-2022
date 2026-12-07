# Formalization of *Feynman checkers: number-theoretic properties* (`arXiv:2210.07306v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Paper:** Fedor Kuyanov and Alexey Slizkov, *Feynman checkers: number-theoretic properties*, `arXiv:2210.07306v1` (2022-10-13; *Reviews in Mathematical Physics* 35(07), 2350022, 2023, DOI: `10.1142/S0129055X23500228`).

During formalization of `main.tex` (`arXiv:2210.07306v1`), four minor boundary or omitted-hypothesis discrepancies were identified in the compiled statements (alongside two minor notational points recorded below). Each substantive discrepancy has a compiling counterexample and a amended theorem proved in `Papers/arxiv_2210_07306/`.

---

### 1. Theorem 2: Omitted Nonzero Shift Hypothesis `d ≠ 0`

- **Source location:** `arXiv:2210.07306v1`, `main.tex`, Section 1, Theorem 2 (`\label{young-middle-theorem}`, lines 71–74; proof at lines 334–336).
- **Printed statement:** For any integer $d$, there exists $w_0$ such that for every $w > w_0$, the number of Young diagrams of size $w \times (w + d)$ with an odd number of steps exceeds the number with an even number of steps if and only if $2w + d \equiv 1, 2, 3, 4 \pmod 8$.
- **Discrepancy:** The proof at lines 334–336 reduces Theorem 2 to Theorem 4 via the substitution $x = d$ and $t = 2w + d - 1$. Theorem 4 requires $x \neq 0$, corresponding to $d \neq 0$. When $d = 0$ ($h = w$), the introductory observation on line 80 gives $\tilde a_1(0, 4n + 3) = 0$ for even $w$ and $(-1)^n 2^{-(4n+1)/2}\binom{2n}{n}$ for odd $w = 2n + 1$, so odd-step diagrams strictly outnumber even-step diagrams if and only if $w \equiv 1 \pmod 4$ (i.e., $2w \equiv 2 \pmod 8$), rather than $2w \equiv 1, 2, 3, 4 \pmod 8$. In particular, for any $w \equiv 2 \pmod 4$, $2w \equiv 4 \pmod 8 \in \{1, 2, 3, 4\}$, yet the odd and even counts are equal.
- **Counterexample (`Papers.arxiv_2210_07306.young_middle_d_zero_counterexample`):** Proves `¬ ∃ w₀ : ℕ, ∀ w : ℕ, w₀ < w → (oddStepCount w w > evenStepCount w w ↔ (2 * w) % 8 ∈ {1, 2, 3, 4})` in `Papers/arxiv_2210_07306/NeighbourRelation.lean` by taking $w = 4w_0 + 2$.
- **Amended statements:** `oddStepCount_gt_evenStepCount_diag_iff` and `card_oddCornerYoungDiagrams_gt_even_diag_iff` (`NeighbourRelation.lean`) prove the exact diagonal ($d = 0$) characterization $w \equiv 1 \pmod 4$, while `oddStepCount_gt_evenStepCount_middle_iff`, `oddStepCount_gt_evenStepCount_middle_height_iff`, `card_oddCornerYoungDiagrams_gt_even_middle_iff`, and `card_oddCornerYoungDiagrams_gt_even_middle_height_iff` (`BehaviourMiddle.lean`) prove Theorem 2 cleanly under the hypothesis $d \neq 0$.

---

### 2. Example 1: `t = ε` Boundary Case

- **Source location:** `arXiv:2210.07306v1`, `main.tex`, Section 2, Example 1 (`\label{boundary-values-example}`, lines 139–149).
- **Printed statement:** For each $t \in \varepsilon\mathbb{Z}$ with $t > 0$,
  $$a(2\varepsilon - t, t, m, \varepsilon) = m\varepsilon(1 + m^2\varepsilon^2)^{(1 - t/\varepsilon)/2}, \qquad a(t - 2\varepsilon, t, m, \varepsilon) = (m\varepsilon + i(2 - t/\varepsilon)m^2\varepsilon^2)(1 + m^2\varepsilon^2)^{(1 - t/\varepsilon)/2}.$$
- **Discrepancy:** When $t = \varepsilon$ ($n_t = 1$), $2\varepsilon - t = \varepsilon$ and $t - 2\varepsilon = -\varepsilon$. By Definition 1, $a(\varepsilon, \varepsilon, m, \varepsilon) = i$ (not $m\varepsilon$), and $a(-\varepsilon, \varepsilon, m, \varepsilon) = 0$ because no checker path through $(\varepsilon, \varepsilon)$ reaches $(-\varepsilon, \varepsilon)$ (not $m\varepsilon + i m^2\varepsilon^2$). Both formulas hold for all $t \ge 2\varepsilon$ ($n_t \ge 2$).
- **Counterexamples (`Papers.arxiv_2210_07306.waveFunction_two_eps_sub_at_eps_ne`, `waveFunction_sub_two_eps_at_eps_ne`):** In `Papers/arxiv_2210_07306/NeighbourRelation.lean`, we prove for all $\varepsilon > 0$ (and $m > 0$ for the second) that `waveFunction (2 * ε - ε) ε m ε` differs from the stated value in its imaginary part, and `waveFunction (ε - 2 * ε) ε m ε = 0` differs from the stated value in its real part.
- **Amended statements (`waveFunction_two_eps_sub`, `waveFunction_sub_two_eps`):** Proved in `Papers/arxiv_2210_07306/BoundaryValues.lean` under $2 \le n_t$.

---

### 3. Proposition 1: `n = 0` Boundary Case for $\tilde a_1(2, 4n + 1)$

- **Source location:** `arXiv:2210.07306v1`, `main.tex`, Section 2, Proposition 1 (`\label{middle-values-proposition}`, line 164).
- **Printed statement:** $\tilde a_1(2, 4n + 1) = \frac{(-1)^n}{2^{(4n-1)/2}} \binom{2n - 1}{n}$.
- **Discrepancy:** For $n \ge 1$ ($t = 4n + 1 \ge 5$), $(2, 4n + 1)$ corresponds to $k = 2n + 1 < t$ in the general formula of Proposition 1, and the binomial identity holds. At $n = 0$ ($t = 1$), however, $k = 1 = t$ lies outside $0 \le k < t$: by definition $\tilde a_1(2, 1) = \operatorname{Re} a(2, 2) = \operatorname{Re}(i(1 + 1)^{-1/2}) = 0$, whereas the stated formula evaluates to $2^{1/2}\binom{-1}{0} = \sqrt{2}$ (under the standard convention $\binom{x}{0} = 1$).
- **Counterexample (`Papers.arxiv_2210_07306.tildeA1_two_one_ne_zero_formula`):** `Papers/arxiv_2210_07306/NeighbourRelation.lean` proves `tildeA1Std 2 1 = 0` (`tildeA1Std_two_one`) and `tildeA1Std 2 1 ≠ (-1 : ℝ)^0 / 2^((-1 : ℝ)/2) * 1`.
- **Amended statement (`tildeA1_two_four_mul_add_one`):** Proved in `Papers/arxiv_2210_07306/MiddleValues.lean` under `1 ≤ n`.

---

### 4. Lemma 2: Omitted Odd-Parity Condition on $x_t + t$

- **Source location:** `arXiv:2210.07306v1`, `main.tex`, Section 5, Lemma 2 (`\label{dips-gamma-lemma}`, lines 397–414).
- **Printed statement:** Fix $m \in (0, 1]$, $T \ge 1$, $v \in (-1/\sqrt{1+m^2}, 1/\sqrt{1+m^2})$, and an integer sequence $x_t = vt + o(t^{1/2})$. Then $\tilde a_1(x_t, t, m) - \tilde a_1(x_t - 2T, t, m) = o(t^{-1/2})$ if and only if $\gamma_t(x_t) \to 0$.
- **Discrepancy:** By Definition 1, $\tilde a_1(x, t, m) = 0$ identically whenever $x + t$ is even. The proof of Lemma 2 applies Proposition 4, which requires $x_t + t$ to be odd. If $x_t + t$ is chosen to be even for all $t$ (for example, $v = 1/2$, $T = 1$, $x_t$ rounded to preserve $x_t \equiv t \pmod 2$), then $\tilde a_1(x_t, t, m) - \tilde a_1(x_t - 2T, t, m) = 0 = o(t^{-1/2})$ trivially, even though $v = 1/2$ is not a dip of order $1$ and no choice of $c \in \mathbb{R}/2\pi\mathbb{Z}$ makes $\gamma_t \to 0$ simultaneously for $x_t$ and $x_t + 2$. Theorem 5 is unaffected because Definition 2 quantifies over *all* sequences $x_t = vt + o(t^{1/2})$, including odd-parity sequences.
- **Counterexample (`Papers.arxiv_2210_07306.not_satisfiesDipLim_iff_gammaSeq_without_parity`):** Proved in `Papers/arxiv_2210_07306/DipsPositions.lean` for $m = 1$, $T = 1$, $v = 1/2$, showing `IsDipSeq (1 / 2) v xSeq` and `SatisfiesDipLim (-1 / 2) m T xSeq` while `¬ Filter.Tendsto (gammaSeq m T xSeq) Filter.atTop (nhds 0)`.
- **Amended statement (`satisfiesDipLim_iff_tendsto_gammaSeq_of_odd`):** Proved in `Papers/arxiv_2210_07306/DipsPositions.lean` under the added standing assumption `∀ᶠ t : ℕ in Filter.atTop, Odd (xSeq t + t)`.

---

### Minor Notational Notes

- **Theorem 3 (`\label{oscillation-outside-theorem}`, `main.tex:232`):** The intermediate display writes the strict lower bound $t / \sqrt{1 + m^2\varepsilon^2} + \varepsilon < x$, while lines 249 and 270 prove and use the non-strict lower bound $t / \sqrt{1 + m^2\varepsilon^2} + \varepsilon \le x$. Using the non-strict bound covers the boundary point $x/t = 1/\sqrt{1 + m^2\varepsilon^2}$ in the odd-parity damping inequality of Theorem 3 as well.
- **Proposition 5 (`\label{lowerbound-sharpness-proposition}`, `main.tex:384`):** The condition $(x + t)/\varepsilon \mathrel{\not\vdots} 2$ is rendered with the non-divisibility symbol between $(x + t)/\varepsilon$ and $2$; from the context of Proposition 5 and Theorem 3, the intended condition is that $(x + t)/\varepsilon$ is an odd integer (i.e., $\exists k \in \mathbb{Z},\; (x + t)/\varepsilon = 2k + 1$, formalized in `exists_sign_ne_below_peak` and `exists_sign_ne_below_peak_lattice`).

## Source & Attribution

- **Title**: *Feynman checkers: number-theoretic properties*
- **Author(s)**: Fedor Kuyanov, Alexey Slizkov
- **Copyright**: Copyright © 2022 Fedor Kuyanov, Alexey Slizkov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.07306 (`arXiv:2210.07306v1`, staged `v1`, 2022-10-13); DOI: https://doi.org/10.1142/S0129055X23500228; *Reviews in Mathematical Physics* 35(07), 2350022, 2023.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2210_07306.lean` and `Papers/arxiv_2210_07306/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes all compiled definitions, examples, remarks, propositions, lemmas, theorems, corollaries, and open-conjecture equivalences of Fedor Kuyanov and Alexey Slizkov (*"Feynman checkers: number-theoretic properties"*, `arXiv:2210.07306v1`, `main.tex`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms:

- **Canonical shared carriers**: Young diagrams are bridged via an explicit bijection (`youngStripeEquivYoungDiagram`, `steps_eq_corners_card`) to Mathlib's `YoungDiagram` and `YoungDiagram.corners`; modular convergence $\rho_{2\pi}$ and $x_n \xrightarrow{2\pi} c$ are formalized via `AddCircle (2 * Real.pi)` (`rhoDist_eq_dist_addCircle`, `TendstoMod`); and the unit-step Feynman checkers propagator and asymptotic integral representation are bridged to the reusable 1D discrete Dirac walk and Morse stationary-phase modules in `PaperLib/Analysis/Fourier/DiracWalkFourier.lean` and `PaperLib/Analysis/Asymptotics/{StationaryPhase1D,MorseRemainder1D,MorseStationaryPhase}.lean`.
- **Unconditional Proposition 4**: The large-time asymptotic formula between the peaks (Section 2, Proposition 4) is proved unconditionally from the exact Fourier integral representation and quantitative 1D Morse stationary-phase estimates under standard Lean axioms.
- **Boundary / omitted-hypothesis repairs**: Four small statement discrepancies in `arXiv:2210.07306v1` (Example 1 at $t = \varepsilon$, Proposition 1 for $\tilde a_1(2, 4n+1)$ at $n = 0$, Theorem 2 at $d = 0$, and the omitted odd-parity assumption in Lemma 2) are shown not to hold as stated via counterexample and proved in sharp amended form; see `## Formalization Notes`.
- **Open Problems Conjecture 1**: The unproved nonvanishing conjecture at the end of the paper is represented as the canonical `Prop` definition `Fourier.DiracWalkNonvanishingConjecture` in `PaperLib/Analysis/Fourier/DiracWalkFourier.lean`, proven equivalent to the paper's `waveFunctionStd` statement (`diracWalkNonvanishingConjecture_iff_waveFunctionStd`) alongside explicit vanishing witnesses at the four excluded loci $(-3, 11)$, $(5, 11)$, $x = 0$, and $x = 2$.
- **Non-theorem figures & numerical remarks**: Figures 1–5 (illustrations of Young diagrams, lattice paths, sign-alternation heatmaps, and numerical plots at $t = 10^4, 10^5$) are visual illustrations; their mathematical content (including the `checker-path` bijection and diagonal observations) is formalized.

## Module Structure & Source Correspondence

| Module | Source Location (`main.tex`, `arXiv:2210.07306v1`) | Principal Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2210_07306/Defs.lean` | §1 (lines 62–65), §2 Def. 1, Remark 2, eq. `\label{theta-definition}` | `YoungStripeDiagram`, `steps`, `oddStepCount`, `evenStepCount`, `youngDiagramFinset`, `oddCornerYoungDiagrams`, `InLattice`, `IsCheckerPath`, `turns`, `waveFunction`, `prob`, `tildeA1`, `tildeA2`, `tildeA`, `theta`, `waveFunction_eps_scaling` |
| `Papers/arxiv_2210_07306/YoungDiagrams.lean` | §1 (lines 62–65) | `youngStripeEquivYoungDiagram`, `steps_eq_corners_card`, `oddStepCount_eq_card_oddCornerYoungDiagrams`, `evenStepCount_eq_card_evenCornerYoungDiagrams` |
| `Papers/arxiv_2210_07306/CheckersYoungBijection.lean` | §2 Young correspondence (lines 130–138) | `turns_pathOfSigns_eq_two_mul_steps_sub_one`, `two_pow_mul_re_waveFunction_eq`, `two_pow_mul_tildeA1_eq`, `oddStepCount_gt_evenStepCount_iff_tildeA1_pos`, `card_oddCornerYoungDiagrams_gt_even_iff_tildeA1_pos` |
| `Papers/arxiv_2210_07306/BoundaryValues.lean` | §2 Example 1 (`\label{boundary-values-example}`, lines 139–149) | `tildeA1_eps1_eq_sum`, `tildeA2_eps1_eq_sum`, `waveFunction_diag`, `waveFunction_out_of_cone`, `waveFunction_two_eps_sub`, `waveFunction_sub_two_eps` |
| `Papers/arxiv_2210_07306/MiddleValues.lean` | §2 Prop. 1 (`\label{middle-values-proposition}`, lines 158–166), Prop. 2 (`\label{a1-symmetry-proposition}`, lines 170–177) | `tildeA1_eq_coeff`, `tildeA1_zero_four_mul_add_one`, `tildeA1_zero_four_mul_add_three`, `tildeA1_two_four_mul_add_one`, `tildeA1_two_four_mul_add_three`, `tildeA1_neg` |
| `Papers/arxiv_2210_07306/EqualTimeRecurrence.lean` | §2 Prop. 3 (`\label{recurrence-proposition}`, lines 179–189) | `tildeA1_recurrence`, `tildeA2_recurrence` |
| `Papers/arxiv_2210_07306/BehaviourOutside.lean` | §3 Theorem 3 (`\label{oscillation-outside-theorem}`, lines 215–274), §1 Theorem 1 (`\label{young-outside-theorem}`, lines 66–69, 276–281) | `tildeA_sign_outside`, `tildeA_abs_lt_outside`, `tildeA_oscillation_outside`, `oddStepCount_gt_evenStepCount_iff_odd_of_ratio_gt`, `card_oddCornerYoungDiagrams_gt_even_iff_odd_of_ratio_gt` |
| `Papers/arxiv_2210_07306/NeighbourRelation.lean` | §1 diagonal (`d = 0`, line 80), §4 Lemma 1 (`\label{neighbour-relation-lemma}`, lines 315–332), `t ≡ 3 (mod 4)` half of Theorem 4, Open Problems Conjecture 1 (lines 512–514), `## Formalization Notes` disproofs | `tildeA1_eps1_eq_diracWalkKernel`, `re_waveFunction_eps1_eq_diracWalkKernel`, `im_waveFunction_eps1_eq_diracWalkDiagKernel`, `diracWalkNonvanishingConjecture_iff_waveFunctionStd`, `neighbour_relation_lemma`, `neighbour_relation_lemma_subtype`, `tildeA1Std_sign_four_mul_add_three`, `oddStepCount_gt_evenStepCount_diag_iff`, `young_middle_d_zero_counterexample`, `waveFunction_two_eps_sub_at_eps_ne`, `waveFunction_sub_two_eps_at_eps_ne`, `tildeA1_two_one_ne_zero_formula` |
| `Papers/arxiv_2210_07306/AsymptoticNonstationary.lean` | §2 Prop. 4 Fourier representation & non-stationary tail | `tildeA1_eps1_eq_im_oscillatory_integral`, `norm_oscillatory_nonstationary_tail_le`, `im_oscillatory_boundary_pi_div_two` |
| `Papers/arxiv_2210_07306/AsymptoticStationary.lean` | §2 Prop. 4 Morse stationary-phase window estimate | `stationary_window_oscillatory_bound` |
| `Papers/arxiv_2210_07306/AsymptoticFormula.lean` | §2 Prop. 4 (`\label{asymptotic-a1-proposition}`, lines 191–205) | `asymptotic_a1_proposition_eps1`, `asymptotic_a1_proposition` |
| `Papers/arxiv_2210_07306/BehaviourMiddle.lean` | §4 Theorem 4 (`\label{oscillation-middle-theorem}`, lines 289–313), Cor. 1 (`\label{a1-nonzero-corollary}`, lines 338–341), §1 Theorem 2 (`\label{young-middle-theorem}`, lines 71–74, 334–336) | `tildeA1Std_sign_middle`, `tildeA1Std_sign_middle_int`, `tildeA1Std_ne_zero_eventually`, `tildeA1Std_ne_zero_eventually_int`, `oddStepCount_gt_evenStepCount_middle_iff`, `oddStepCount_gt_evenStepCount_middle_height_iff`, `card_oddCornerYoungDiagrams_gt_even_middle_iff`, `card_oddCornerYoungDiagrams_gt_even_middle_height_iff` |
| `Papers/arxiv_2210_07306/DipsPhase.lean` | §5 Def. 2 (`\label{dips-seq-estimate}`, lines 349–361), Lemmas 3–4 (`\label{dips-delta-minus-lemma}`, lines 416–473), Remark 3 (lines 374–376), density | `rhoDist`, `rhoDist_eq_dist_addCircle`, `TendstoMod`, `IsDipSeq`, `SatisfiesDipLim`, `IsDipEps1`, `IsDip`, `deltaMinus`, `deltaPlus`, `gammaSeq`, `dipVelocityFormula`, `dispersionEnergy`, `tendsto_sin_theta_sub_zero_iff_gammaSeq`, `tendstoMod_deltaMinus_zero_iff`, `exists_isDipSeq_not_tendstoMod_deltaPlus`, `hasDerivAt_dispersionEnergy_dip`, `exists_odd_dipVelocityFormula_gt` |
| `Papers/arxiv_2210_07306/DipsPositions.lean` | §5 Lemma 2 (`\label{dips-gamma-lemma}`, lines 397–414), Theorem 5 (`\label{dips-a1-theorem}`, lines 365–372, 475–485), Prop. 5 (`\label{lowerbound-sharpness-proposition}`, lines 380–386, 487–503), §1 Remark 1 (lines 76–78) | `tendsto_sqrt_mul_tildeA1_diff_sub_leading`, `satisfiesDipLim_iff_tendsto_gammaSeq_of_odd`, `not_satisfiesDipLim_iff_gammaSeq_without_parity`, `isDipEps1_iff`, `isDip_iff`, `exists_sign_ne_below_peak`, `exists_sign_ne_below_peak_lattice`, `exists_young_outside_counterexample_below_bound`, `card_oddCornerYoungDiagrams_counterexample_below_bound` |
| `Papers/arxiv_2210_07306.lean` | Paper root module | Publicly re-exports all 14 modules above |
