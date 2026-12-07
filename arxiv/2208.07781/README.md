# Note on the Pinned Distance Problem over Finite Fields (`arXiv:2208.07781v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Doowon Koh**, *Note on the pinned distance problem over finite fields* (`arXiv:2208.07781v1`, submitted 2022-08-16).

Over a finite field $\mathbb{F}_q$ of odd cardinality $q$, the paper studies how many quadratic distances $\lVert x - y \rVert = \sum_{j=1}^d (x_j - y_j)^2$ are determined between a finite subset $E \subseteq \mathbb{F}_q^d$ and a typical pin $y \in \mathbb{F}_q^d$. Using discrete Fourier orthogonality on perpendicular bisector hyperplanes, an exact space-wide second-moment identity for the pinned multiplicity function $\nu_y(t)$, and a Markov/pigeonhole argument, Koh proves that for every $E \subseteq \mathbb{F}_q^d$ and every $a > 1$, at least $\frac{a - 1}{a} q^d$ pins $y \in \mathbb{F}_q^d$ satisfy $|\Delta_y(E)| \ge \min\bigl\{\frac{q}{2a}, \frac{|E|}{2a}\bigr\}$. Consequently, whenever $|E| \ge q$, adjoining a single pin $y$ from a set of density at least $\frac{a - 1}{a}$ guarantees $|\Delta(E \cup \{y\})| \ge \frac{q}{2a}$.

## Formalization Notes

1. **Standing odd-cardinality hypothesis (`ringChar F ≠ 2`)**: The Abstract sets the standing assumption that $\mathbb{F}_q$ has odd cardinality $q$; in Lean this is expressed as `(hF : ringChar F ≠ 2)` wherever quadratic-form polarization or Fourier bisector orthogonality requires $2 \neq 0$ in $\mathbb{F}_q$. `PinnedCounting.lean` also formalizes concrete characteristic-$2$ counterexamples (`bisectorHyperplane_char_two_counterexample`, `lemma_2_1_char_two_counterexample`, `exists_char_two_field_four_not_theorem_1_7`, `exists_char_two_field_eight_not_corollary_1_8`) demonstrating that this standing hypothesis cannot be dropped.
2. **Ambient vector typing of pins**: Lines 124, 166, and 187 of `main.tex` write $y \in \mathbb{F}_q$ typographically for the pin vector, whereas line 175 and the surrounding formulas $\lVert x - y \rVert$ specify $y \in \mathbb{F}_q^d$. All declarations type pins consistently as `y : Fin d → F`.
3. **Zero-division guard on Eq. (2.1)**: The quotient Cauchy–Schwarz inequality $|\Delta_y(E)| \ge |E|^2 / \sum_{t \in \mathbb{F}_q} \nu_y^2(t)$ (`card_pinnedDistanceSet_ge_div_sum_pinnedCount_sq`) assumes `E.Nonempty` so the denominator is strictly positive, whereas the multiplicative form `card_sq_le_card_pinnedDistanceSet_mul_sum_pinnedCount_sq` as well as Lemma 2.1, Lemma 2.2, Theorem 1.7, and Corollary 1.8 hold unconditionally for all finite subsets $E \subseteq \mathbb{F}_q^d$ (including $E = \emptyset$).

## Source & Attribution

- **Title**: *Note on the pinned distance problem over finite fields*
- **Author(s)**: Doowon Koh
- **Copyright**: Copyright © 2022 Doowon Koh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.07781 (`arXiv:2208.07781v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Main results (Abstract, Section 1.1, and Section 2)**: Formalizes the algebraic distance set $\Delta(E)$ (`distanceSet`), the $y$-pinned distance set $\Delta_y(E)$ (`pinnedDistanceSet`), the pinned counting function $\nu_y(t)$ (`pinnedCount`), the Cauchy–Schwarz bound (Eq. (2.1)), the Fourier bisector hyperplane cardinality identity (Eq. (2.3)), Lemma 2.1, Lemma 2.2, Theorem 1.7, Corollary 1.8, and the Abstract's two-sided proportion bounds, together with characteristic-$2$ sharpness counterexamples and concrete finite-field witnesses.
- **Section 1 classical and planar distance results**: Formalizes the Iosevich–Rudnev $(d + 1) / 2$ distance bound (`[IR07]`), the Hart–Iosevich–Koh–Rudnev odd-dimension optimality of $(d + 1) / 2$ (`[HIKR10]`) via explicit totally isotropic subspaces, the Chapman–Erdoğan–Hart–Iosevich–Koh explicit planar $4 / 3$ distance theorem (Theorem 1.2) and uniform corollary (Corollary 1.3, `[CEHIK09]`) via the discrete circle $L^4$ restriction estimate, the $(d + 1) / 2$ pinned distance theorem (Theorem 1.4), the Hanson–Lund–Roche-Newton planar $4 / 3$ pinned distance theorem (Theorem 1.5, `theorem_1_5_hanson_lund_rocheNewton`, `[HLR16]`), and the surveyed Murphy–Petridis–Pham–Rudnev–Stevens prime-field planar pinned distance theorem (Theorem 1.6, `theorem_1_6_mpprs_prime_planar`, `[MPPRS]`; cited with the author spelling Stevenson in the source preprint).
- **Conditional hypothesis (Conjecture 1.1)**: `conjecture_1_1_iosevich_rudnev` is formalized as a theorem taking the open Iosevich–Rudnev conjecture (`PaperLib.FiniteFieldDistance.IosevichRudnevConjecture`) as an explicit propositional hypothesis.

## Axioms

- All main results of the paper (`PinnedCounting.lean`), the planar $4/3$ theorem and corollary (`PlanarFourThirds.lean`), and all Section 1 survey theorems except Theorem 1.6 rely solely on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Surveyed Theorem 1.6 (`theorem_1_6_mpprs_prime_planar` in `IntroductorySurvey.lean`) additionally depends on the `PaperLib` `@[megatheorem]` declaration `PaperLib.FiniteFieldIncidence.murphy_petridis_pham_rudnev_stevens_nonzeroIsoscelesTriples` (Murphy–Petridis–Pham–Rudnev–Stevens, *J. Lond. Math. Soc.* (2) **105** (2022), no. 1, 469–499, Theorem 4), transparently recorded in `status.axioms` in `formalization.yaml`.

## Module Structure & Source Correspondence

| Module | Source locations in `main.tex` (`arXiv:2208.07781v1`) | Key Lean declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2208_07781/PinnedCounting.lean` | Abstract (lines 82–84); definitions of $\Delta(E)$, $\Delta_y(E)$, and $\nu_y(t)$ (lines 92–93, 124–125, 175–176); Section 1.1 Theorem 1.7 (lines 154–156) and Corollary 1.8 (lines 160–168); Section 2 Eq. (2.1) (line 179), Lemma 2.1 (lines 183–185), Eqs. (2.2)–(2.3) (lines 190–200), Lemma 2.2 (lines 204–232), and Section 2.2 proof of Theorem 1.7 (lines 234–237) | `distanceSet`, `pinnedDistanceSet`, `pinnedCount`, `card_sq_le_card_pinnedDistanceSet_mul_sum_pinnedCount_sq`, `card_pinnedDistanceSet_ge_div_sum_pinnedCount_sq`, `card_bisectorHyperplane_eq`, `lemma_2_1_avg_sum_pinnedCount_sq`, `lemma_2_2_exists_pins_sum_pinnedCount_sq_le`, `theorem_1_7_main_sharper`, `theorem_1_7_main`, `corollary_1_8_insert_pin`, `abstract_pinned_and_insert_proportion`, `not_theorem_1_7_of_char_two_card_ge_four`, `not_corollary_1_8_of_char_two_card_ge_eight` |
| `Papers/arxiv_2208_07781/PlanarFourThirds.lean` | Section 1 Theorem 1.2 (lines 107–114), positivity/limit/uniform lower bound of $C_q$ (line 116), and Corollary 1.3 (lines 117–119) | `sphereSpectralMass_le_sqrt_three`, `sum_distCount_sq_planar_eq`, `sum_ne_zero_distCount_sq_planar_le`, `sub_distCount_zero_sq_le_card_distanceSet_mul`, `cehikConst`, `cehikConst_pos`, `theorem_1_2_mod_four_eq_three`, `theorem_1_2_mod_four_eq_one`, `theorem_1_2_wolff_planar`, `tendsto_cehikConst_atTop`, `cehikConst_ge_of_three_le`, `exists_pos_lower_bound_cehikConst`, `corollary_1_3_planar_four_thirds` |
| `Papers/arxiv_2208_07781/IntroductorySurvey.lean` | Section 1 `[IR07]` $(d + 1) / 2$ bound (line 95), `[HIKR10]` odd-dimension optimality of $(d + 1) / 2$ (lines 95–96), Conjecture 1.1 (lines 98–101), Theorem 1.4 (lines 128–131), Theorem 1.5 (`[HLR16]`, lines 137–138), and Theorem 1.6 (`[MPPRS]`, lines 141–143) | `iosevich_rudnev_intro`, `hikr_odd_isotropic_product_exists`, `hikr_odd_exponent_optimal`, `hikr_odd_mod_four_eq_one_optimal_not_isSquare`, `conjecture_1_1_iosevich_rudnev`, `theorem_1_4_cehik_pinned`, `theorem_1_5_hanson_lund_rocheNewton`, `theorem_1_6_mpprs_prime_planar` |
