# A Unified Approach to Reverse Engineering and Data Selection for Unique Network Identification

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2212.05348v2` inside `namespace Papers.arxiv_2212_05348`.

## Formalization Notes

Source: Alan Veliz-Cuba, Vanessa Newsome-Slade, and Elena S. Dimitrova, *"A unified approach to
reverse engineering and data selection for unique network identification"*, `arXiv:2212.05348v2`
(*SIAM Journal on Applied Dynamical Systems*, DOI: `https://doi.org/10.1137/22m1540570`).

### 1. Coefficient Characteristic $\neq 2$ for the Signed Pseudomonomial Ideal $I^{\mathrm{sgn}}$

- **Source location**: Section 2.2 (`main.tex:270–279`), Section 3.2 Example 3.5
  (, `main.tex:432–452`), and Section 3.3
  Proposition 3.8 (, `main.tex:510–517`) in `arXiv:2212.05348v2`.
- **Note**: Proposition 3.8 states over a general polynomial ring $R = \mathbb{F}[x_1, \dots, x_n]$
  that if both $x_k - 1$ and $x_k + 1$ belong to $I^{\mathrm{sgn}}$, then $\mathcal{D}$ does not
  come from a unate function (while its proof at `main.tex:515–516` specializes to
  $R = \mathbb{F}_3[x_1, \dots, x_n]$). Likewise, Example 3.5 (`main.tex:450`) simplifies
  $\langle x_1 - 1, x_1 + 1, x_3 - 1, x_3 + 1 \rangle$ to the unit ideal for a dataset with points
  in $\mathbb{F}_2^3$. Over a polynomial ring of characteristic $2$, however, $x_k + 1 = x_k - 1$,
  so the linear factors encoding activation and inhibition coincide: for the unate Boolean identity
  function $f(x_1) = x_1$ and $\mathcal{D} = \{(0, 0), (1, 1)\}$, $I^{\mathrm{sgn}} = \langle x_1 - 1 \rangle$
  in $\mathbb{F}_2[x_1]$ contains both $x_1 - 1$ and $x_1 + 1$ even though $\mathcal{D}$ comes from $f$.
- **Lean counterexample**: `Papers.arxiv_2212_05348.charTwo_counterexample_signedDataIdeal_conj`
  (`Papers/arxiv_2212_05348/AlgebraicUniqueness.lean`).
- **Amended statements**: Separating the linearly ordered state alphabet $\alpha$ (including
  Boolean states) from the polynomial coefficient ring $R$ / field $K$ with `IsUnit (2 : R)` or
  `(2 : K) ≠ 0` (following Veliz-Cuba, *Bull. Math. Biol.* 74 (2012), 2792–2806) yields the sharp
  results in `signedDataIdeal_eq_inf_map_signedEvalAlgHom`,
  `isMinimalPrimaryDecomposition_signedDataIdeal_field`
  (`Papers/arxiv_2212_05348/StanleyReisnerIdeals.lean`), `not_exists_unate_of_exists_conj_mem`,
  `not_exists_unate_of_exists_conj_mem_field` (`Papers/arxiv_2212_05348/AlgebraicUniqueness.lean`),
  and `signedDataIdeal_example35Data` (`Papers/arxiv_2212_05348/UnifiedExamples.lean`).

### 2. Properness ($I \neq \top$) in Condition (e) of Theorem 2.12

- **Source location**: Section 2.2 Theorem 2.12 (, `main.tex:297–307`) in
  `arXiv:2212.05348v2`.
- **Note**: For a squarefree monomial ideal $I \subseteq \mathbb{F}[x_1, \dots, x_n]$,
  conditions (a)–(d) (unique facet of $\Delta_I$, minimal nonfaces of dimension $0$, generation by
  a subset of the variables, and primality of $I$) are equivalent for all squarefree monomial ideals
  and are all false when $I = \langle 1 \rangle = \mathbb{F}[x_1, \dots, x_n]$. Condition (e) ("for
  each multivariate monomial $m \in M$, there exists a univariate monomial in $M$ that divides $m$")
  holds vacuously at $I = \langle 1 \rangle$ with generating set $M = \{1\}$, because $1$ is the
  empty squarefree product of degree $0$.
- **Lean counterexample**:
  `Papers.arxiv_2212_05348.not_prime_top_despite_vacuous_univariate_divisors`
  (`Papers/arxiv_2212_05348/StanleyReisnerIdeals.lean`).
- **Amended statements**: `isPrime_squarefreeMonomialIdeal_tfae` proves the unconditional four-way
  equivalence of (a)–(d) over any integral domain, and `isPrime_squarefreeMonomialIdeal_ne_top_tfae`
  proves the full five-way equivalence of (a)–(e) under $I \neq \top$ (which holds automatically for
  the data ideals of any output assignment on an input set $V$, as shown in
  `extendedDataIdeal_ioDataOf_ne_top`).

### 3. Enumeration of $\mathrm{Mod}^{\mathrm{sgn}}(\mathcal{D})$ in Example 2.6

- **Source location**: Section 2.1 Example 2.6 (, `main.tex:163–169`) in
  `arXiv:2212.05348v2`.
- **Note**: For the Boolean dataset
  $\mathcal{D} = \{((1, 1, 1), 0), ((0, 0, 0), 0), ((1, 1, 0), 1)\}$ on $\{0, 1\}^3$, the text
  lists four elements in $\mathrm{Mod}^{\mathrm{sgn}}(\mathcal{D})$, considering only functions
  nondecreasing in $x_1$ and $x_2$. Two additional unate Boolean functions fit $\mathcal{D}$ with
  $x_1$ or $x_2$ acting as an inhibitor, namely $x_2 \wedge (\neg x_1 \vee \neg x_3)$ and
  $x_1 \wedge (\neg x_2 \vee \neg x_3)$, giving $|\mathrm{Mod}^{\mathrm{sgn}}(\mathcal{D})| = 6$.
  Because their signed supports $\{\overline{x_1}, x_2, \overline{x_3}\}$ and
  $\{x_1, \overline{x_2}, \overline{x_3}\}$ strictly contain $\{x_2, \overline{x_3}\}$ and
  $\{x_1, \overline{x_3}\}$, the unsigned cardinality $32$ and the unsigned and signed min-sets in
  Example 2.6 remain unchanged.
- **Lean witnesses and amended statements**:
  `Papers.arxiv_2212_05348.mem_signedModelSpace_example26Data_inhibitor_witness`,
  `Papers.arxiv_2212_05348.mem_signedModelSpace_example26Data_iff`,
  `Papers.arxiv_2212_05348.card_signedModelSpace_example26Data`,
  `Papers.arxiv_2212_05348.unsignedMinSets_example26Data`, and
  `Papers.arxiv_2212_05348.signedMinSets_example26Data`
  (`Papers/arxiv_2212_05348/MinSets.lean`).

### Minor Typographical Notes in Prose

In the caption of Figure 1 (`main.tex:134`), the third support label is printed as
`supp^{sgn}(f_2)={x_1,x_3}` for `f_3` (`signedVarSupport_example24BoolNet_two`). In the remark
after Theorem 3.10 (`main.tex:552`) recalling Example 3.5, the unique signed min-set corresponding
to $I^{\mathrm{sgn}} = \langle x_2 - 1 \rangle$ is $\{x_2\}$ as computed in `main.tex:450`
(`signedMinSets_example35Data`, `signedMinSets_type2SingleSignedWitness`). In Example 3.11
(`main.tex:557`), the final candidate monomial label is printed as `p(s_3, s_2) = x_3 + 1` for
`p(s_4, s_3)` (`candidateExtSupports_example311Inputs`). In Example 4.14 (`main.tex:834`),
`I^{sgn}=\<x_1\>\cap \<x_2\>` and one occurrence of "signed min-set" refer to the unsigned ideal
$I = \langle x_1 \rangle \cap \langle x_2 \rangle$ and unsigned min-sets
(`unsignedMinSets_example414`, `unsignedMinSets_insert_opt_example414`).

## Source & Attribution

- **Title**: *A unified approach to reverse engineering and data selection for unique network identification*
- **Author(s)**: Alan Veliz-Cuba, Vanessa Newsome-Slade, Elena S. Dimitrova
- **Copyright**: Copyright © 2022 Alan Veliz-Cuba, Vanessa Newsome-Slade, Elena S. Dimitrova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.05348 (`arXiv:2212.05348v2`); DOI: https://doi.org/10.1137/22m1540570; SIAM Journal on Applied Dynamical Systems
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, worked examples, and mathematical
figure constructions from Sections 2–4 of `arXiv:2212.05348v2` are formalized and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or
megatheorems. The empirical timing histogram in Figure 3 (`hist_speed.pdf`, `main.tex:367–375`) is
non-mathematical simulation output and is not formalized. Statement discrepancies and formalization
notes (coefficient characteristic $\neq 2$ for the signed pseudomonomial ideal $I^{\mathrm{sgn}}$,
properness $I \neq \top$ in Theorem 2.12(e), and the six-element signed model space in Example 2.6)
are documented with compiling counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Section 2.1 (`main.tex:89–136`) | `Papers/arxiv_2212_05348/WiringDiagram.lean` | Polynomial dynamical systems over finite fields (`evalSystem`, `IsPolynomialDynamicalSystem`, `isPolynomialDynamicalSystem_of_finiteField`), coordinate dependence and unsigned/signed supports (`DependsOnCoord`, `varSupport`, `posVarSupport`, `negVarSupport`, `signedVarSupport`, `IsUnate`), network wiring edges (`HasWiringEdge`, `HasPosWiringEdge`, `HasNegWiringEdge`), Examples 2.3 and 2.4 |
| Sections 2.1–2.2 & Proposition 3.7 (`main.tex:137–237, 478–488`) | `Papers/arxiv_2212_05348/MinSets.lean` | Model spaces (`modelSpace`, `signedModelSpace`, `ioDataOf`), disposable/feasible sets and min-sets (`IsUnsignedDisposable`, `IsSignedDisposable`, `IsUnsignedFeasible`, `IsSignedFeasible`, `IsUnsignedMinSet`, `IsSignedMinSet`), constructive hitting-set characterizations, sign-dropping min-set containment (`exists_isUnsignedMinSet_subset_dropSigns`), Example 2.6 |
| Sections 2.2, 3.1 & 3.2 (`main.tex:238–366, 429`) | `Papers/arxiv_2212_05348/StanleyReisnerIdeals.lean` | Theorem 2.12 (`isPrime_squarefreeMonomialIdeal_tfae`, `isPrime_squarefreeMonomialIdeal_ne_top_tfae`), disposable Stanley–Reisner complex (`unsignedDisposableComplex`), unsigned, extended, and signed data ideals (`unsignedDataIdeal`, `extendedDataIdeal`, `signedDataIdeal`), Lemma 3.2 substitution intersections, Theorem 3.3 unified min-set encoding (`signedMinSets_eq_sep_extMinSets`, `unsignedMinSets_eq_minimal_dropSigns_extMinSets`, `isMinimalPrimaryDecomposition_signedDataIdeal_field`), component count bounds, Examples 2.10, 2.11, and 3.1 |
| Section 3.2 & Example 4.5 Ideals (`main.tex:378–475, 639–642`) | `Papers/arxiv_2212_05348/UnifiedExamples.lean` | Worked primary decompositions and min-set cardinalities for Example 3.4 ($\mathbb{F}_5^5$), Example 3.5 ($\mathbb{F}_2^3$), Example 3.6 ($\mathbb{F}_3^3$), and Example 4.5 ideals |
| Section 3.3 (`main.tex:495–579`) | `Papers/arxiv_2212_05348/AlgebraicUniqueness.lean` | Candidate monomial families $\mathcal{M}_\Omega(V)$ and $\mathcal{M}(V)$, Types 1, 2, 3a, and 3b (`IsExtType1`–`IsExtType3b`, `IsUnsignedType1`–`IsUnsignedType3b`), Proposition 3.8 (`not_exists_unate_of_exists_conj_mem_field`) and `ZMod 2` counterexample, Example 3.9, Theorem 3.10 (`subsingleton_signedMinSets_ioDataOf_of_isExtType1_or_isExtType3a`), Example 3.11, Corollary 3.12 (`existsUnique_isUnsignedMinSet_ioDataOf_of_isUnsignedType1_or_isUnsignedType3a`) |
| Sections 4.1 & 4.2 (`main.tex:580–805`) | `Papers/arxiv_2212_05348/CombinatorialUniqueness.lean` | Diagonals and corner points (`HasDiagonalOfLength`, `IsCornerPoint`), Theorems 4.1, 4.3, and 4.4 (`exists_le_ncard_unsignedMinSets_of_hasDiagonalOfLength`, `exists_le_ncard_signedMinSets_bool_of_hasDiagonalOfLength`, `exists_le_ncard_signedMinSets_of_hasDiagonalOfLengthAt_isCornerPoint`), cylinders and cylindrical connectedness (`IsCylinder`, `pairCylinder`, `IsHammingConnected`, `IsCylindricallyConnected`), Theorem 4.9 (`unsignedMinSet_unique_tfae`), Theorem 4.12 (`signedMinSets_bool_subsingleton_tfae`) |
| Sections 4.1–4.3 (`main.tex:588–844`) | `Papers/arxiv_2212_05348/ExperimentalDesign.lean` | Figure 4 diagonal sets, Examples 4.2 and 4.10, Example 4.5 min-sets, Figure 5 cylinders, Example 4.8 (Figures 6a, 6b, 7, and 8), Example 4.11, and design-of-experiments Examples 4.13 (Figure 9) and 4.14 (Figure 10) |
| Umbrella | `Papers/arxiv_2212_05348.lean` | Re-exports all seven modules |
