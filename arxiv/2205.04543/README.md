# `arxiv-2205.04543` — Compactness in Lipschitz Spaces and Around

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero external postulates, of every formalizable definition,
theorem, proposition, lemma, corollary, remark, and counterexample in *Compactness in Lipschitz
spaces and around* (`arXiv:2205.04543`).

## Formalization Notes

None (`## Formalization Notes`).

## Source & Attribution

- **Title**: *Compactness in Lipschitz spaces and around*
- **Author(s)**: Jacek Gulgowski, Piotr Kasprzak, Piotr Maćkowiak
- **Copyright**: Copyright © 2023 Jacek Gulgowski, Piotr Kasprzak, Piotr Maćkowiak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.04543 (`arXiv:2205.04543v3`); DOI: https://doi.org/10.4064/sm221020-16-3; Studia Mathematica
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

The paper establishes necessary and sufficient precompactness (total boundedness) and relative
compactness criteria for subsets of vector-valued function spaces over arbitrary domains and general
real or complex normed target spaces $E$:

1. **Equinormed Abstract Compactness Criterion (Section 2)**: On a normed space $E$ equipped with a
   directed family $\{\|\cdot\|_i\}_{i \in I}$ of seminorms whose supremum recovers $\|\cdot\|_E$, a
   non-empty subset $A \subseteq E$ is precompact if and only if $A - A$ is equinormed and every
   sequence in $A$ admits a subsequence that is Cauchy in each seminorm $\|\cdot\|_i$
   (`totallyBounded_iff_sub_isEquinormed_and_subseq_cauchy`).
2. **Bounded and Continuous Function Spaces $B(X, E)$ and $C(X, E)$ (Sections 3–4)**: Using finite
   supremum seminorms on `lp (fun _ : X ↦ E) ∞` and `X →ᵇ E`, precompactness of $A$ is
   characterized by pointwise precompactness of the evaluation sections $A(x)$ together with
   Condition (B) on the algebraic difference $A - A$ (`totallyBounded_bxe_iff`,
   `totallyBounded_cxe_iff`), with open-cover and closed-cover refinements on $C(X, E)$. The
   relationship with the Dunford–Schwartz Condition (DS) is characterized via precompactness of the
   total range $A(X)$ (`conditionDS_and_sections_iff_conditionB_sub_and_totalSection`), yielding
   finite-dimensional criteria, compact-domain equivalences, the Arzelà–Ascoli theorem
   (`totallyBounded_cxe_compactMetric_iff`), and infinite-dimensional counterexamples via Riesz's
   lemma and Banach–Alaoglu weak* compactness.
3. **Generalized Lipschitz, Bounded Lipschitz, Pointed Lipschitz, and Little Lipschitz Spaces
   (Section 5)**: For any concave comparison function $\varphi : [0, +\infty) \to [0, +\infty)$
   (`ComparisonFunction`), de Leeuw's difference-quotient operator $\Phi$ embeds
   $\mathrm{Lip}_\varphi(X, E)$ and $\mathrm{BLip}_\varphi(X, E)$ isometrically into
   $E \times_{\ell^1} C(\tilde{X}, E)$ and $C(X, E) \times_{\ell^1} C(\tilde{X}, E)$, yielding
   arbitrary-domain precompactness criteria via Conditions (L) and (LDS)
   (`totallyBounded_lipSpace_iff`, `totallyBounded_blipSpace_iff`), localized near-diagonal
   criteria via Condition ($\Lambda$) on compact metric spaces
   (`totallyBounded_lipSpace_compactSpace_iff`), uniform-local-flatness precompactness criteria in
   little Lipschitz spaces $\mathrm{lip}_\varphi(X, E)$ and $\mathrm{lip}_0(X, E)$
   (`totallyBounded_littleLipSpace_iff`, `totallyBounded_littleLipZeroSpace_iff`), and all
   accompanying sharpness counterexamples on $[0, 2]$, $\mathbb{R}$, $\mathbb{Z} \setminus \{0\}$,
   and $\ell^\infty$.

All declarations live inside `namespace Papers.arxiv_2205_04543` and depend only on the standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Section-to-Module Mapping

- `Papers/arxiv_2205_04543.lean`: Top-level umbrella re-exporting all six modules below.
- `Papers/arxiv_2205_04543/BoundedAndContinuous.lean` (**Sections 2, 3.1, 3.2, and 4**):
  Precompactness (`TotallyBounded`) and relative compactness (`IsCompact (closure A)`) equivalences;
  Conditions (A1) and (A2), equinormed sets, Theorem 1, and
  Remark 2; Definition 3 (Condition (B)), Theorem 4, Remark 5, and Lemmas 6–8
  (`\label{lem:5}`, unlabelled Lemma 7); Condition (DS), Proposition 11, and Theorem 12; Theorem 13, Remarks 14 and 19, Corollary 15, Theorem 17, finite-dimensional equivalences in Remark 18, and Theorem 20 (`\label{thm:compactness_in_CXE_3}`, Arzelà–Ascoli).
- `Papers/arxiv_2205_04543/SharpnessExamples.lean` (**Sections 3.2, 4, and 5.6 counterexamples**):
  Riesz half-separated unit sequences in infinite-dimensional normed spaces; Proposition 9 on finitely-supported $0$-$1$ sequences; Example 10 on the unit sphere of an infinite-dimensional normed space; the weak* dual
  closed unit ball counterexample of Remark 18; and Example 32 on
  $\mathbb{Z} \setminus \{0\}$ showing necessity of compactness in Lemma 31.
- `Papers/arxiv_2205_04543/ComparisonLipschitz.lean` (**Sections 5.1–5.3**):
  Off-diagonal metric space $\tilde{X}$ (`OffDiag X`); `ComparisonFunction`, Lemma 21
  (`\label{lem:comparision_function}` parts (a)–(f)), benchmark comparison functions $t^\alpha$,
  $t$, and $\ln(1 + t)$, and deformed metric $d_\varphi = \varphi \circ d$; normed/Banach spaces
  $\mathrm{Lip}_\varphi(X, E)$ (`LipSpace`), $\mathrm{BLip}_\varphi(X, E)$ (`BLipSpace`), and
  $\mathrm{Lip}_0(X, E)$ (`LipZeroSpace`), basepoint equivalence, bounded/compact-domain
  equivalence, quotient isometry $\mathrm{Lip}(X, E) / \mathrm{Lip}_0(X, E) \simeq_{\ell i} E$; and
  de Leeuw's map $\Phi$ with $\ell^1$-product isometric embeddings.
- `Papers/arxiv_2205_04543/ArbitraryDomainLipschitz.lean` (**Sections 5.4–5.5**):
  Conditions (LDS) and (L) with open-cover and closed-cover equivalences in Remark 22; Theorems 23 and 24, Remark 25, Example 26 refuting open-ball covers on $[0, 2]$, Theorems 27 and 28, and Example 29 (moving-tent
  sequence on $\mathbb{R}$) separating $\mathrm{Lip}(\mathbb{R}, \mathbb{R})$ and
  $\mathrm{BLip}(\mathbb{R}, \mathbb{R})$ precompactness.
- `Papers/arxiv_2205_04543/LittleLipschitz.lean` (**Section 5.6 Lemmas 30–31 and Section 5.7**):
  Off-diagonal compact strips $\tilde{X}_\delta$ and Lemma 30; uniform
  diagonal tube Lemma 31; local flatness and uniform local flatness, closed
  subspace $\mathrm{lip}_\varphi(X, E)$ (`LittleLipSpace`), constancy of
  $\mathrm{lip}([0, 1], \mathbb{R})$, continuous diagonal extension of de Leeuw's map to
  $X \times X$, Theorem 37, Remark 38 ($\mathrm{lip}_0(X, E)$
  specialization), and concrete Hölder benchmark families on $[0, 1]$.
- `Papers/arxiv_2205_04543/CompactDomainCriteria.lean` (**Section 5.6 main results**):
  Oscillation identity $\sup_{x, y \in U} |g(x) - g(y)| = \sup_U g - \inf_U g$, localized
  near-diagonal Condition ($\Lambda$), Proposition 33, Theorem 34, compact-domain $\mathrm{BLip}_\varphi(X, E)$ and Remark 35
  ($\mathrm{Lip}_0(X, E)$) criteria, and Example 36 (compact convergent-sequence example in
  $\ell^\infty$) refuting replacement of Condition ($\Lambda$)/(L) by Condition (LDS) in infinite
  dimensions.
