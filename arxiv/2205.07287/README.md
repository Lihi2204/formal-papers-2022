# Formalization of *Skew left braces and the Yang-Baxter equation* (`arXiv:2205.07287v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Lindsay N. Childs's note *Skew left braces and the Yang-Baxter equation* (`arXiv:2205.07287v2`), covering every definition, lemma, proposition, and theorem in the source manuscript (`main.tex`, lines 1–245). All proofs run under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without imported megatheorems, unproven conjectures, or `sorry`.

## Formalization Notes

All mathematical statements and proofs in the source manuscript (`main.tex`, lines 1–245) hold as stated under the paper's standing skew left brace assumptions. Two minor expositional points are noted below:

- **Bijectivity vs. injectivity phrasing (lines 50 and 62)**: The source remarks that $\sigma_x$ and $\tau_y$ are "one-to-one maps from $B$ to $B$" and deduces that $R$ is non-degenerate. Because $\sigma_x$ and $\tau_y$ belong to `Equiv.Perm B` with explicit two-sided inverses $\sigma_{\overline{x}}$ and $\tau_{\overline{y}}$ (`sigma_inv_cancel`, `sigma_cancel_inv`, `tau_inv_cancel`, `tau_cancel_inv`), both families are indeed bijections on $B$, matching `YangBaxter.IsNondegenerateYBESolution`.
- **Minor typographical glitches in prose**: On line 174, "definition of $\sigma_x(q)$" stands for $\sigma_x(y)$ (written correctly in the immediately following equation on line 175); lines 40, 178, and 186 contain minor unmatched parentheses; and line 40 cites `[Dr92]` whereas line 217 labels Drinfel'd's reference `[Ge92]`. None of these affect any mathematical statement or proof.

## Source & Attribution

- **Title**: *Skew left braces and the Yang-Baxter equation*
- **Author(s)**: Lindsay N. Childs
- **Copyright**: Copyright © 2022 Lindsay N. Childs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.07287v2 (`arXiv:2205.07287v2`); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*Revision note*: Formalized against arXiv revision `v2` (submitted `2022-05-15`, updated `2022-06-04`; manuscript date `June 1, 2022`).

## Scope and Proof Strategy

- **Scope**: Formalizes all mathematical content of Sections 1 and 2 of `main.tex`: the common-identity deduction, the fundamental factorization of $\sigma$ and $\tau$, Lemma 1, Proposition 1, the parenthetical Guarnieri–Vendramin characterization of skew left distributivity, Proposition 2, the abstract three-property derivation of the Yang–Baxter equation, and Theorem 1 showing that $R(a, b) = (\sigma_a(b), \tau_b(a))$ is a bijective, non-degenerate set-theoretic solution of the Yang–Baxter equation.
- **Faithfulness to Childs's self-contained proof**: Rather than invoking pre-existing Guarnieri–Vendramin theorems by shortcut, the modules prove Childs's exact self-contained proof chain directly from the skew left distributivity axiom `SkewLeftBrace.mul_add` (`(#)`), including Lemma 1, Proposition 1, `sigma_mul_right`, Proposition 2, and the abstract group-level three-property Yang–Baxter derivation `isYBESolution_of_hom_antiHom_mul`.
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Canonical Carriers and Notation Alignment

The formalization builds on the canonical `SkewLeftBrace` and `YangBaxter` definitions in `PaperLib`:

| Paper notation (`main.tex`) | Lean representation (`SkewLeftBrace`, `YangBaxter`) |
|:--- |:--- |
| First group $(B, \cdot)$, identity $1$, inverse $x^{-1}$ | `AddGroup B`: $+$, $0$, $-x$ |
| Second group $(B, \circ)$, identity $1$, inverse $\overline{x}$ | `Group B`: $\ast$, $1$, $x^{-1}$ |
| Compatibility $x \circ (y \cdot z) = (x \circ y) \cdot x^{-1} \cdot (x \circ z)$ (`#`) | `SkewLeftBrace.mul_add`: $x \ast (y + z) = x \ast y - x + x \ast z$ |
| $\sigma_x(y) = x^{-1} \cdot (x \circ y)$ | `SkewLeftBrace.lambdaFun x y` ($-x + x \ast y$) |
| $\tau_y(x) = \overline{\sigma_x(y)} \circ x \circ y$ | `SkewLeftBrace.rhoFun y x` ($(-x + x \ast y)^{-1} \ast x \ast y$) |
| $R(a, b) = (\sigma_a(b), \tau_b(a))$ | `SkewLeftBrace.toBraidSolution B` |
| $(R \times \mathrm{id})(\mathrm{id} \times R)(R \times \mathrm{id}) = (\mathrm{id} \times R)(R \times \mathrm{id})(\mathrm{id} \times R)$ (`*`) | `YangBaxter.IsYBESolution` (`map12`, `map23`) |
| Non-degenerate YBE solution ($\sigma_a$, $\tau_b$ bijective) | `YangBaxter.IsNondegenerateYBESolution` |

## Module Structure and Source Correspondence

- [`Papers/arxiv_2205_07287.lean`](Papers/arxiv_2205_07287/): Top-level umbrella module re-exporting all paper declarations under `Papers.arxiv_2205_07287`.
- [`Papers/arxiv_2205_07287/SigmaTauActions.lean`](Papers/arxiv_2205_07287/SigmaTauActions.lean):
  - **Section 1 (lines 31–34)**: Common identity $1 = 0$ (`mul_zero_of_skewDistrib`, `common_identity_of_skewDistrib`, `zero_mul_of_skewDistrib`, `mul_zero_eq`, `one_eq_zero'`, `zero_mul_eq`).
  - **Section 2 (lines 45–55, 73)**: Factorization $\sigma_x(y) \circ \tau_y(x) = x \circ y$ (`sigma_mul_tau`, `toBraidSolution_mul_eq`).
  - **Lemma 1 (lines 133–144)**: $a^{-1} \cdot (a \circ b^{-1}) \cdot a^{-1} = (a \circ b)^{-1}$ (`neg_add_mul_neg_sub`, `neg_add_mul_neg_add_neg`).
  - **Proposition 1 (lines 148–162) & property (i) (lines 67–68)**: $\sigma_{x \circ y}(z) = \sigma_x(\sigma_y(z))$, inverse cancellations, bijectivity, and `sigmaPerm` / `sigmaPermHom : B →* Equiv.Perm B`.
  - **Guarnieri–Vendramin characterization (lines 164–166)**: Equivalence between the $\sigma$-action law and skew left distributivity (`sigma_mul_iff_skewDistrib`, `skewLeftBraceOfSigmaMul`).
  - **Proposition 2 (lines 170–195) & property (ii) (line 71)**: Right-product rule $\sigma_x(y \circ z) = \sigma_x(y) \circ \sigma_{\tau_y(x)}(z)$ (`sigma_mul_right`), $\tau_{y \circ z}(x) = \tau_z(\tau_y(x))$ (`tau_mul`), inverse cancellations, bijectivity, and `tauPerm` / `tauPermOpHom : Bᵐᵒᵖ →* Equiv.Perm B` / `tauPermAntiHom : B →* (Equiv.Perm B)ᵐᵒᵖ`.
- [`Papers/arxiv_2205_07287/YangBaxterTheorem.lean`](Papers/arxiv_2205_07287/YangBaxterTheorem.lean):
  - **Proof of Theorem 1 (lines 64–129)**: Abstract three-property derivation (`isYBESolution_of_hom_antiHom_mul`, `isNondegenerateYBESolution_of_hom_antiHom_mul`, `isNondegenerateYBESolution_of_permHom`).
  - **Theorem 1 (lines 59–62)**: Main result that `SkewLeftBrace.toBraidSolution B` is a bijective, non-degenerate set-theoretic Yang–Baxter solution (`toBraidSolution_isYBESolution`, `toBraidSolution_isNondegenerateYBESolution`, `toBraidSolution_bijective`).
  - **Intended-domain witnesses**: Concrete non-trivial left brace (`ZMod4LeftBrace`), non-abelian trivial skew left brace (`TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))`), separation from `Prod.swap` (`zmod4_toBraidSolution_ne_swap`), and joint non-abelian non-trivial skew left brace witness (`exists_nonabelian_nontrivial_skewLeftBrace_ybe`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2205_07287
lake exe axioms --module Papers.arxiv_2205_07287
```
