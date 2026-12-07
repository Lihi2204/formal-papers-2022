# Two Types of the Second Hankel Determinant for $\mathcal{U}$ and $\mathcal{S}$ (`arXiv:2212.06771v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Milutin Obradović and Nikola Tuneski, *Two types of the second Hankel determinant for the class $\mathcal{U}$ and the general class $\mathcal{S}$* (`arXiv:2212.06771v1`).

## Source & Attribution

- **Title**: *Two types of the second Hankel determinant for the class $\mathcal{U}$ and the general class $\mathcal{S}$*
- **Author(s)**: Milutin Obradović, Nikola Tuneski
- **Copyright**: Copyright © 2022 Milutin Obradović, Nikola Tuneski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.06771 (`arXiv:2212.06771v1`); arXiv math.CV (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2212_06771.ObradovicTuneskiHankelConjecture` states the open $H_2(n)(f)$ bound for $f \in \mathcal{U}$ with $a_2 = 0$ and $n \ge 3$ as a `Prop` definition (verified for $n \in \{3, 4\}$ in `Papers.arxiv_2212_06771.obradovicTuneskiHankelConjecture_three_four`, with sharpness proved unconditionally in `Papers.arxiv_2212_06771.oddKoebeFun_sharp_for_conjecture`).

## Formalization Notes

All main theorems of `arXiv:2212.06771v1` (Theorems 1(a), 1(b), 2, 3(a), and 3(b)) hold and are proved in Lean 4. Three intermediate algebraic and analytic claims inside the proofs of Theorem 2 (`main.tex:277,309`) and Theorem 3(b) (`main.tex:473–478`) do not hold as written in `arXiv:2212.06771v1`; each is refuted under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Errata.lean`](Papers/arxiv_2212_06771/Errata.lean) alongside a repaired proof preserving the main theorem:

1. **Sign of $c_1^4$ in $H_2(4)(f)$ when $a_2 = 0$ (`main.tex:277`, `arXiv:2212.06771v1`, proof of Theorem 2)**:
   - *Source text*: Expands $H_2(4)(f) = a_4 a_6 - a_5^2$ for $f \in \mathcal{U}$ with $a_2 = 0$ as $c_2 c_4 + 2 c_1 c_2^2 - c_3^2 - 2 c_1^2 c_3 + c_1^4$.
   - *Discrepancy & repair*: Substituting $a_4 = c_2$, $a_5 = c_3 + c_1^2$, and $a_6 = c_4 + 2 c_1 c_2$ gives $-(c_3 + c_1^2)^2 = -c_3^2 - 2 c_1^2 c_3 - c_1^4$, so the last term is $- c_1^4$. Refuted for `oddKoebeFun` ($z \mapsto z/(1 - z^2)$, where $H_2(4) = -1 \ne +1$) in `Papers.arxiv_2212_06771.erratum_thm2_hankel4_sign_counterexample` (`Errata.lean`), and proved with $- c_1^4$ in `Papers.arxiv_2212_06771.secondHankelDet_four_eq_of_a2_zero` (`Errata.lean`) and `Papers.arxiv_2212_06771.secondHankelDet_four_eq_of_isClassU_of_a2_zero` (`ClassUHankel.lean`). Because $\|{-c_1^4}\| = \|c_1\|^4$, Theorem 2 (`Papers.arxiv_2212_06771.thm_2_norm_secondHankelDet_four_le_one`) holds unchanged.

2. **Higher derivatives and critical value of $g_2(t)$ on $[0, 1]$ (`main.tex:309`, `arXiv:2212.06771v1`, proof of Theorem 2)**:
   - *Source text*: For $g_2(t) = \frac{1}{72}(17 t^6 - 12 t^5 + 38 t^4 - 24 t^3 + 17 t^2 + 36 t)$ (`main.tex:306`), states $g_2'''(t) = \frac{1}{72}(1020 t^2 - 288 t + 228)$, $g_2''(t) = \frac{1}{72}(340 t^3 - 144 t^2 + 228 t - 48)$ with $g_2''(0) < 0$, and a minimum value $g_2'(t_*) = 39.028\ldots$ at $t_* = 0.22554\ldots$.
   - *Discrepancy & repair*: Accurate differentiation gives $g_2''(t) = \frac{1}{72}(510 t^4 - 240 t^3 + 456 t^2 - 144 t + 34)$ (with $g_2''(0) = 34/72 > 0$) and $g_2'''(t) = \frac{1}{72}(2040 t^3 - 720 t^2 + 912 t - 144)$, and $0 < g_2'(t) < 4$ throughout $[0, 1]$. Formalized and refuted in `Papers.arxiv_2212_06771.deriv_thm2G2`, `iteratedDeriv_two_thm2G2`, `iteratedDeriv_three_thm2G2`, `erratum_thm2_g2_second_deriv_counterexample`, `erratum_thm2_g2_third_deriv_counterexample`, and `erratum_thm2_g2_deriv_bound_on_unit` (`Errata.lean`); monotonicity on $[0, 1]$ is proved directly from $g_2'(t) \ge 0$ in `Papers.arxiv_2212_06771.monotoneOn_thm2_g2` (`ClassUHankel.lean`), preserving Theorem 2.

3. **Termwise estimate and $h_*(x)$ bound in Theorem 3(b) (`main.tex:473–478`, `arXiv:2212.06771v1`, proof of Theorem 3(b))**:
   - *Source text*: Bounds $3 x^2 y^2 \le \frac{3}{15}(1 - x^2)^2$ and $4 z^2 \le \frac{4}{5}(1 - x^2)^2$ from $3 y^2 \le 1 - x^2$ and $5 z^2 \le 1 - x^2$, and reports that the resulting printed function $h_*(x)$ (`Papers.arxiv_2212_06771.thm3bPaperHStar`) attains maximum $4.8986977\ldots$ on $[0, 1]$.
   - *Discrepancy & repair*: Refuted at $x = y = 1/2$ in `Papers.arxiv_2212_06771.erratum_thm3b_termwise_counterexample`, and `Papers.arxiv_2212_06771.erratum_thm3b_hStar_lt_claimed` proves `thm3bPaperHStar x < 4.89` for all $x \in [0, 1]$. Using the sharp uncoupled bounds $3 x^2 y^2 \le x^2(1 - x^2)$ and $4 z^2 \le \frac{4}{5}(1 - x^2)$ together with AM–GM ($2\sqrt{15}\,yz \le 3 y^2 + 5 z^2 \le 1 - x^2$), `Papers.arxiv_2212_06771.thm_3b_norm_secondHankelDet_three_le_corrected` (`ClassS.lean`) proves $\|H_2(3)(f)\| \le 4.81$ (indeed $\le 93/20 = 4.65$), yielding `Papers.arxiv_2212_06771.thm_3b_norm_secondHankelDet_three_le` ($\|H_2(3)(f)\| \le 4.8986977$) and `Papers.arxiv_2212_06771.thm_3b_norm_secondHankelDet_three_le_approx` ($\|H_2(3)(f)\| \le 4.8986978$).

## Module Structure

### Paper Modules (`Papers/arxiv_2212_06771/`)

| Module | Contents | Axiom profile |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2212_06771/Defs.lean) | `secondHankelDet` (`Complex.taylorSeqHankelDet f n 2`), `IsClassU` (`Complex.IsAksentievClassU`), `oddKoebeFun`, `ObradovicTuneskiHankelConjecture`, non-vacuity witnesses | Standard Lean axioms |
| [`ClassURepresentation.lean`](Papers/arxiv_2212_06771/ClassURepresentation.lean) | `classUSchwarz`, Schwarz representation Eq. (2), Carlson/Schur coefficient bounds Eq. (3), $\mathcal{U} \subset \mathcal{S}$, `‖a₂‖ ≤ 2`, coefficient formulas Eq. (4) | Standard Lean axioms |
| [`ClassUHankel.lean`](Papers/arxiv_2212_06771/ClassUHankel.lean) | Eq. (5) (proof of Theorem 1), Theorem 1(a) & sharpness, Theorem 1(b) (`thm1bRoot`, `thm1bBound`), Theorem 2 & sharpness, Conjecture 1 for $n \in \{3, 4\}$ | Standard Lean axioms (Thm 1(a), Thm 2); `DeBranges` for `‖a₃‖ ≤ 3` (Thm 1(b)) |
| [`ClassSLebedev.lean`](Papers/arxiv_2212_06771/ClassSLebedev.lean) | `oddSchlichtLift` (`Complex.oddSqrtLift`, Eq. (7)), odd Grunsky bounds (Eqs. (8)–(9)), all six Lebedev identities (Eq. (10)), master expansion Eq. (11) | Standard Lean axioms |
| [`ClassS.lean`](Papers/arxiv_2212_06771/ClassS.lean) | Theorem 3(a) (`4 / √21 + 2 / √3 ∈ (2.02757, 2.02758)`), Theorem 3(b) (`≤ 4.81 ≤ 4.8986977`), non-vacuity witness | Standard Lean axioms (Thm 3(a)); `DeBranges` for `‖a₃‖ ≤ 3` (Thm 3(b)) |
| [`Errata.lean`](Papers/arxiv_2212_06771/Errata.lean) | Counterexamples and sharp repairs for intermediate proof discrepancies in `arXiv:2212.06771v1` | Standard Lean axioms |

### Reused `PaperLib` Modules

- `PaperLib.Analysis.SchlichtSubclasses.Subclasses` (`Complex.IsAksentievClassU` and its API)
- `PaperLib.Analysis.UnivalentFunctions.HankelToeplitz` (`Complex.taylorSeqHankelDet` and its API)
- `PaperLib.Analysis.UnivalentFunctions.LebedevGrunsky` (`Complex.oddSqrtLift`, odd Grunsky inequalities, and all six Lebedev identities)
- `PaperLib.Analysis.UnivalentFunctions.SchlichtCoefficients` (`Complex.IsSchlicht.norm_taylorCoeffZero_three_le`)
- `PaperLib.Analysis.Prestarlike.Basic` (`Complex.taylorCoeffZero`)
- `PaperLib.Analysis.UnivalentFunctions.Subordination` (`Complex.IsNormalizedAnalytic`, `Complex.IsSchwarzMap`)
- `PaperLib.Analysis.Complex.UnivalentDistortion.{AreaTheorem,Distortion,DeBranges}` (`Complex.IsSchlicht`, `‖a₂‖ ≤ 2`, `‖a₃‖ ≤ 3`)
- `PaperLib.Analysis.Complex.BohrPhenomenon.{Basic,CarlsonCoefficient}` (`Complex.IsDiskSchur` and Carlson coefficient bounds)

## Main Results

- **Theorem 1(a)** (`thm_1a_norm_secondHankelDet_three_le_one`, `thm_1a_sharp`): if $f \in \mathcal{U}$ and $a_2 = 0$, then $\|H_2(3)(f)\| \le 1$, sharp for $f(z) = z / (1 - z^2)$ (`oddKoebeFun`).
- **Theorem 1(b)** (`thm_1b_norm_secondHankelDet_three_le`, `thm_1b_norm_secondHankelDet_three_le_approx`): for every $f \in \mathcal{U}$, $\|H_2(3)(f)\| \le \mathrm{thm1bBound} \in (1.4846575, 1.48465752)$.
- **Theorem 2** (`thm_2_norm_secondHankelDet_four_le_one`, `thm_2_sharp`): if $f \in \mathcal{U}$ and $a_2 = 0$, then $\|H_2(4)(f)\| \le 1$, sharp for `oddKoebeFun`.
- **Conjecture ($n = 3, 4$)** (`obradovicTuneskiHankelConjecture_three_four`): verifies `ObradovicTuneskiHankelConjecture` for $n \in \{3, 4\}$.
- **Theorem 3(a)** (`thm_3a_norm_secondHankelDet_three_le`, `thm3aBound_bounds`, `thm_3a_norm_secondHankelDet_three_le_approx`): if $f \in \mathcal{S}$ and $a_2 = 0$, then $\|H_2(3)(f)\| \le 4 / \sqrt{21} + 2 / \sqrt{3} \in (2.02757, 2.02758)$.
- **Theorem 3(b)** (`thm_3b_norm_secondHankelDet_three_le_corrected`, `thm_3b_norm_secondHankelDet_three_le`, `thm_3b_norm_secondHankelDet_three_le_approx`): for every $f \in \mathcal{S}$, $\|H_2(3)(f)\| \le 4.81$ (indeed $\le 93 / 20 = 4.65$), establishing $\|H_2(3)(f)\| \le 4.8986977$.
