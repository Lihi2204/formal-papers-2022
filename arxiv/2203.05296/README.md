# Tietze's Theorem on Semi-Regular Continued Fractions (`arXiv:2203.05296`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A new proof of a theorem of Tietze*
- **Author(s)**: Daniel Duverney, Iekata Shiokawa
- **Copyright**: Copyright © 2022 Daniel Duverney, Iekata Shiokawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.05296 (`arXiv:2203.05296v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This repository contains a complete, `sorry`-free Lean 4 formalization of every definition, identity, lemma, and theorem in Daniel Duverney and Iekata Shiokawa, *A new proof of a theorem of Tietze* (`arXiv:2203.05296`, staged in `main.tex`).

- **Canonical representation**: Infinite continued fractions are represented directly on Mathlib's `GenContFract ℝ`, with convergents `g.convs` (`pₙ / qₙ`) and direct nested fractions `g.convs'` (`b₀ + a₁ / (b₁ + ⋯ + aₙ / bₙ)`), numerator/denominator continuants `g.nums`/`g.dens`, auxiliary shifted continuants `g.contsAux`, and finite tail fractions `GenContFract.convs'Aux (g.s.drop n) k`.
- **Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2203_05296`.

## Modules

- [`Papers/arxiv_2203_05296.lean`](Papers/arxiv_2203_05296/): Top-level export module re-exporting both submodules.
- [`Continuants.lean`](Papers/arxiv_2203_05296/Continuants.lean): Sequence constructor `ofSeq`, sequence accessors `partNumSeq`/`partDenSeq`, semi-regularity predicate `IsTietze`, continuant recurrences, determinant and Euler sum identities, the negative continued fraction (`aₙ = -1`) special case, Offer's denominator lower bounds `1 ≤ qₙ` and `1 ≤ qₙ + aₙ₊₁ qₙ₋₁`, and divergence `qₙ → ∞`.
- [`TietzeTheorem.lean`](Papers/arxiv_2203_05296/TietzeTheorem.lean): Finite tail fractions `tailFrac` (`x_{n,k}`), sign and unit-interval bounds, tail Möbius identity, convergent equivalence `convs n = convs' n`, Cauchy remainder estimate, the complete proof of Tietze's convergence theorem (`tietze_theorem` and `tietze_theorem_seq`), and non-vacuity and boundary-sharpness witnesses.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) | Summary |
|:--- |:--- |:--- |
| Eqs. `(\ref{Int1})`, `(\ref{Int2})` | `ofSeq`, `partNumSeq`, `partDenSeq`, `IsTietze`, `isTietze_ofSeq_iff` | Infinite semi-regular continued fraction (`aₙ ∈ {-1, 1}`, `1 ≤ bₙ`, `1 ≤ bₙ + aₙ₊₁`) |
| Eq. `(\ref{Int5})` | `nums_succ_eq`, `dens_succ_eq` | Continuant recurrences `pₙ = bₙ pₙ₋₁ + aₙ pₙ₋₂`, `qₙ = bₙ qₙ₋₁ + aₙ qₙ₋₂` |
| Eq. `(\ref{Int6})` | `convs_eq_convs'` | Equality of `g.convs n = pₙ / qₙ` and direct nested fraction `g.convs' n` |
| Eq. `(\ref{Int7})` | `nums_mul_dens_sub_eq`, `abs_contsAux_a_mul_dens_sub_eq_one` | Determinant identity `pₙ qₙ₋₁ - pₙ₋₁ qₙ = (-1)^{n-1} a₁ ⋯ aₙ` |
| Eq. `(\ref{Int8})` | `convs_eq_sum_partNum_prod` | Telescoping Euler sum formula for `pₙ / qₙ` |
| `Lemma \ref{LemNCF}` | `dens_ge_succ_of_partNum_eq_neg_one`, `tendsto_convs_of_partNum_eq_neg_one`, `tendsto_convs_and_convs'_of_partNum_eq_neg_one` | Negative continued fraction special case (`aₙ = -1` for all `n ≥ 1`): `n + 1 ≤ qₙ` and convergence |
| `Lemma \ref{Lem1}`, `(\ref{Offer})`, `(\ref{A1})`, `(\ref{A2})` | `one_le_dens`, `dens_ne_zero`, `one_le_dens_add_partNum_mul_contsAux_b`, `dens_add_partNum_mul_mono`, `dens_add_partNum_mul_le_dens_succ` | Offer's lower bounds `1 ≤ qₙ` and `1 ≤ qₙ + aₙ₊₁ qₙ₋₁` and monotonicity |
| `Lemma \ref{LemInf}`, `(\ref{A3})` | `dens_add_partNum_mul_le_dens_of_lt`, `tendsto_dens_atTop` | Comparison `qₘ + aₘ₊₁ qₘ₋₁ ≤ qₙ` (`m < n`) and divergence `qₙ → ∞` |
| `Lemma \ref{Lem-x-n,k}`, `(\ref{x-n-k-0})`–`(\ref{x-n-k-3})` | `tailFrac`, `tailFrac_succ`, `one_le_partDenSeq_add_tailFrac`, `tailFrac_pos_and_le_one`, `neg_one_le_tailFrac_and_neg`, `abs_tailFrac_le_one`, `tailFrac_ne_zero` | Bounds `0 < x_{n,k} ≤ 1` (`aₙ₊₁ = 1`) and `-1 ≤ x_{n,k} < 0` (`aₙ₊₁ = -1`), plus `1 ≤ bₙ₊₁ + x_{n+1,k}` |
| `Lemma \ref{LemYes}`, `(\ref{FormYes})` | `one_le_dens_add_tailFrac_mul_contsAux_b`, `convs_add_eq_mobius_tailFrac` | Tail Möbius identity `p_{n+k}/q_{n+k} = (pₙ + x_{n,k} pₙ₋₁)/(qₙ + x_{n,k} qₙ₋₁)` |
| Eq. `(\ref{FormYoup})` | `abs_convs_add_sub_convs_le` | Convergent difference bound `\|p_{n+k}/q_{n+k} - pₙ/qₙ\| ≤ 1 / (qₙ \|qₙ + x_{n,k} qₙ₋₁\|)` |
| `Theorem \ref{TietzeTh}` | `tietze_theorem`, `tietze_theorem_seq` | Convergence of both `g.convs` and `g.convs'` to a common real limit |
| Non-monotone / sharpness remarks | `alternating_semiregular_witness`, `negative_cf_witness`, `semiregular_boundary_counterexample` | Non-vacuity with `q₂ < q₁`, negative CF witness, and boundary `q₂ = 0` without `1 ≤ b₁ + a₂` |

## Verification

- Build: `lake build`
- Linter: `lake exe runLinter --no-build`
- Module system: `lake exe module-system 'Papers.arxiv_2203_05296'`
- Axiom check: `lake exe axioms --module 'Papers.arxiv_2203_05296'`
- Formalization notes: none (`## Formalization Notes` reports `None.`).
