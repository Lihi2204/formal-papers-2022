# Formalization of *Continuity of the Roots of a Polynomial* (`arXiv:2206.13013v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
*Continuity of the roots of a polynomial* by Melvyn B. Nathanson and David A. Ross
(`arXiv:2206.13013v3`, dated November 7, 2023 in `main.tex`; published in *Communications in
Algebra* 52 (2024), 2509--2518, DOI `10.1080/00927872.2023.2301540`).

## Formalization Notes

This section records two statement/proof-step discrepancies encountered while formalizing
`arXiv:2206.13013v3` (`main.tex`), together with the corresponding compiling counterexamples and
amended statements. No results in Sections 3–4 depend on the Section 2 inverse theorem, so no
downstream claims are omitted.

### 1. Quantifier Dependence in the Section 2 Inverse Theorem

- **Source location**: Section 2 (*The inverse theorem*), second theorem and proof
  (`main.tex`, lines 353–426, `arXiv:2206.13013v3`).
- **Note**: The theorem statement asserts that for every $\delta > 0$ there exists
  $\varepsilon = \varepsilon(\delta) > 0$ such that any $\varepsilon$-aligned polynomials $f(z)$
  and $g(z)$ of degree $n$ satisfy that $g(z)$ is a $\delta$-deformation of $cf(z)$ for some
  $c \neq 0$. However, the proof (lines 408–423) relies on continuity of the elementary symmetric
  functions at the roots $(\zeta_1, \dots, \zeta_n)$ of $f$ with tolerance $\delta / |b_n|$, which
  depends both on $f$ and on the leading coefficient $b_n$ of $g$. Without fixing $f$ and either
  normalizing or bounding $|b_n|$, the uniform statement fails even for mutually
  $\varepsilon$-aligned polynomials over $\mathbb{C}$.
- **Compiling counterexamples** (`Papers/arxiv_2206_13013/InverseTheorem.lean`):
  - `Papers.arxiv_2206_13013.not_inverse_literal_degree_one`: direct disproof over $\mathbb{C}$
    in degree $1$ of the literal uniform quantifier order.
  - `Papers.arxiv_2206_13013.not_inverse_uniform_monic_degree_two`: over $\mathbb{C}$ with
    $\delta = 1$ and arbitrary $\varepsilon > 0$, taking $R = \max(4/\varepsilon, 3\varepsilon)$,
    $f(z) = z(z - R)$, and $g(z) = (z - \varepsilon/2)(z - R)$ gives monic degree-$2$
    polynomials that are mutually $\varepsilon$-aligned, yet the constant coefficient of $cf$ is
    $0$ while $|g(0)| = R\varepsilon/2 \ge 2 > \delta$ for every $c \in \mathbb{C}^\times$.
  - `Papers.arxiv_2206_13013.not_inverse_fixed_poly_unbounded_lead`: even with $f(z) = z - 1$
    fixed of degree $1$ and $\delta = 1$, for arbitrary $\varepsilon > 0$ the polynomial
    $g(z) = \frac{4}{\varepsilon}(z - (1 + \varepsilon/2))$ is mutually $\varepsilon$-aligned
    with $f$, yet the triangle inequality yields
    $|(M - c) + (-M(1 + \varepsilon/2) + c)| = 2$ for $M = 4/\varepsilon$, preventing
    $|b_1 - c| < 1$ and $|b_0 + c| < 1$ simultaneously for any $c \in \mathbb{C}^\times$.
- **Amended statements** (`Papers/arxiv_2206_13013/InverseTheorem.lean`):
  - `Papers.arxiv_2206_13013.exists_eps_isPolyDeltaDeformation_normalized_of_isEpsAligned`
    (fixed $f$, arbitrary degree-$n$ polynomial $g$, comparing the monic normalizations
    $a_n^{-1} f$ and $b_n^{-1} g$).
  - `Papers.arxiv_2206_13013.exists_eps_isPolyDeltaDeformation_of_isEpsAligned_monic` (fixed
    monic $f$ and monic $g$).
  - `Papers.arxiv_2206_13013.exists_eps_isPolyDeltaDeformation_of_isEpsAligned_bounded` and
    `Papers.arxiv_2206_13013.exists_eps_exists_C_mul_isPolyDeltaDeformation_of_isEpsAligned_bounded`
    (fixed $f$ and arbitrary degree-$n$ polynomial $g$ with $\|g.\mathrm{leadingCoeff}\| \le B$).

### 2. Inductive Proof-Step Scope in Section 4

- **Source location**: Section 4 (*Polynomials with nonzero roots*), proof of
   (`main.tex`, lines 754–838, `arXiv:2206.13013v3`).
- **Note**: In `arXiv:2206.13013v3`, the authors updated the statement and proof parameters of
   to display the dependence on $f$
  ($\delta = \delta(f,\varepsilon)$, $\lambda = \lambda(\hat{f},\varepsilon)$,
  $\delta_1 = \delta_1(f,\kappa)$). The statement itself holds as written
  (`Papers.arxiv_2206_13013.exists_delta_isEpsAligned_of_exists_nonzero_root`). In the inductive
  proof (lines 772–785), however, the degree $n - 1$ induction hypothesis—stated only for
  polynomials having a nonzero root—is invoked directly on the deflated polynomial
  $\hat{f}(z) = f(z)/(z - \zeta_1)$. When $\zeta_1$ is the unique nonzero root of $f$ and has
  multiplicity $1$, $\hat{f}(z)$ has only $0$ as a root, so the nonzero-root assumption of the
  induction hypothesis is not met.
- **Compiling witness** (`Papers/arxiv_2206_13013/ContinuityOfRoots.lean`):
  - `Papers.arxiv_2206_13013.not_nonzero_root_quotient_witness`: for
    $f(z) = z(z - 1) \in \mathbb{C}[z]$ of degree $2$ with nonzero root $\zeta_1 = 1$, the
    deflated polynomial $f / (z - 1) = z$ has no nonzero root.
- **Completed inductive proof** (`Papers/arxiv_2206_13013/ContinuityOfRoots.lean`):
  - `Papers.arxiv_2206_13013.exists_delta_isEpsAligned` conducts the degree induction across all
    degree-$n$ polynomials, dispatching the case with no nonzero root via Section 3
    (,
    `Papers.arxiv_2206_13013.exists_delta_noNonzeroRoot`) and the nonzero-root case via Theorem
    
    (`Papers.arxiv_2206_13013.exists_delta_forall_isRoot_exists_isRoot_norm_lt`) and Lemma
    
    (`Papers.arxiv_2206_13013.exists_kappa_divByMonic_isPolyDeltaDeformation`).

## Source & Attribution

- **Title**: *Continuity of the roots of a polynomial*
- **Author(s)**: Melvyn B. Nathanson, David A. Ross
- **Copyright**: Copyright © 2022 Melvyn B. Nathanson, David A. Ross (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.13013 (`arXiv:2206.13013v3`); Communications in Algebra 52 (2024), 2509--2518, DOI `10.1080/00927872.2023.2301540`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

- Covers all definitions, lemmas, and theorems across Sections 1–4 of `main.tex`
  (`arXiv:2206.13013v3`), including the `v3` generalization of 
  to arbitrary degree $n \ge 0$ and the `v3` theorem  on
  preservation of simple roots (`Polynomial.Separable`), over arbitrary algebraically closed
  normed fields `[NormedField K] [IsAlgClosed K]` (requiring neither `[ProperSpace K]` nor
  nontriviality of the absolute value), together with explicit transfers to unbundled
  `AbsoluteValue K ℝ` via `WithAbs` and non-degenerate instantiations on `ℂ`, `PadicAlgCl 2`, and
  `ℂ_[2]`.
- The Section 2 inverse theorem is formalized in its sharp fixed-`f` normalized, monic, and
  bounded-leading-coefficient forms, accompanied by compiling counterexamples over `ℂ` to the
  literal uniform quantifier order; see [Formalization Notes](#formalization-notes) above.

## Module Structure

| Source Section | Module | Main Contents |
| :--- | :--- | :--- |
| Umbrella | [`Papers/arxiv_2206_13013.lean`](Papers/arxiv_2206_13013/) | Re-exports all paper modules |
| Section 1 | [`Defs.lean`](Papers/arxiv_2206_13013/Defs.lean) | `Papers.arxiv_2206_13013.IsSeqDeltaDeformation`, `Papers.arxiv_2206_13013.IsPolyDeltaDeformation`, `Papers.arxiv_2206_13013.pairwiseDisjoint_ball_of_le_half_min` (`ContRoot:lemma:ball`), `Papers.arxiv_2206_13013.IsEpsAligned`, `Papers.arxiv_2206_13013.isEpsAligned_iff_rel_roots_of_separated`, `Papers.arxiv_2206_13013.IsEpsAligned.exists_perm_isSeqDeltaDeformation_of_separated`, `Papers.arxiv_2206_13013.isAlgClosed_withAbs` |
| Section 2 | [`InverseTheorem.lean`](Papers/arxiv_2206_13013/InverseTheorem.lean) | `Papers.arxiv_2206_13013.forall_isEpsAligned_iff_exists_C_mul`, `Papers.arxiv_2206_13013.exists_eps_isPolyDeltaDeformation_normalized_of_isEpsAligned`, `Papers.arxiv_2206_13013.exists_eps_isPolyDeltaDeformation_of_isEpsAligned_monic`, `Papers.arxiv_2206_13013.exists_eps_isPolyDeltaDeformation_of_isEpsAligned_bounded`, and counterexamples `Papers.arxiv_2206_13013.not_inverse_uniform_monic_degree_two`, `Papers.arxiv_2206_13013.not_inverse_fixed_poly_unbounded_lead`, `Papers.arxiv_2206_13013.not_inverse_literal_degree_one` |
| Section 3 | [`ZeroRoot.lean`](Papers/arxiv_2206_13013/ZeroRoot.lean) | `Papers.arxiv_2206_13013.exists_delta_noNonzeroRoot_of_natDegree_le`, `Papers.arxiv_2206_13013.isEpsAligned_of_forall_isRoot_norm_lt`, `Papers.arxiv_2206_13013.exists_delta_noNonzeroRoot` (`ContRoot:theorem:NoNonzeroRoot`) |
| Section 4 (Part 1) | [`AllRoots.lean`](Papers/arxiv_2206_13013/AllRoots.lean) | `Papers.arxiv_2206_13013.exists_delta_forall_isRoot_exists_isRoot_norm_lt` (`ContRoot:theorem:AllRoots`), `Papers.arxiv_2206_13013.exists_delta_separable_forall_isRoot_exists_isRoot_norm_lt` (`ContRoot:theorem:AllRootsSimple`), `Papers.arxiv_2206_13013.divByMonic_X_sub_C_degree`, `Papers.arxiv_2206_13013.divByMonic_X_sub_C_coeff_eq` (`ContRoot:lemma:ab-hat`), `Papers.arxiv_2206_13013.exists_kappa_divByMonic_isPolyDeltaDeformation` (`ContRoot:lemma:ab-delta`) |
| Section 4 (Part 2) | [`ContinuityOfRoots.lean`](Papers/arxiv_2206_13013/ContinuityOfRoots.lean) | `Papers.arxiv_2206_13013.exists_delta_isEpsAligned`, `Papers.arxiv_2206_13013.exists_delta_isEpsAligned_of_exists_nonzero_root` (`ContRoot:theorem:ContinuityRoots`), `Papers.arxiv_2206_13013.not_nonzero_root_quotient_witness`, `Papers.arxiv_2206_13013.exists_delta_rel_roots_norm_sub_lt`, `Papers.arxiv_2206_13013.exists_delta_perm_isSeqDeltaDeformation_roots`, `Papers.arxiv_2206_13013.exists_delta_isEpsAligned_absVal`, `Papers.arxiv_2206_13013.exists_delta_perm_roots_absVal`, and domain witnesses (`ℂ`, `PadicAlgCl 2`, `ℂ_[2]`, `complex_allRootsSimple_witness`) |
