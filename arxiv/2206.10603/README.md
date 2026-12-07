# Quasirandom Groups Enjoy Interleaved Mixing

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Harm Derksen and Emanuele Viola, *"Quasirandom groups enjoy interleaved
mixing"* (`arXiv:2206.10603v2`, submitted 2022-06-19, updated 2023-08-31; source file
`viola2023.tex`).

## Formalization Notes

The formalized statements and proofs align directly with the pinned v2 manuscript
(`viola2023.tex`, `arXiv:2206.10603v2`). Both main theorem statements—the abstract interleaved
mixing bound (`viola2023.tex`, lines 117–123) and the uniform-density illustration
(`viola2023.tex`, lines 167–169)—are formalized with the standard positivity conditions $d \ge 1$
and $t \ge 1$ (and nonemptiness of the support sets for uniform distributions) made explicit.

For historical completeness, `InterleavedMixing.lean` also records two formal counterexamples
corresponding to minor proof-prose typographical discrepancies that appeared only in the earlier
v1 preprint (`DV-group-mix-arxiv.tex`, submitted 2022-06-19) and are already corrected in
`viola2023.tex` (v2):

### 1. Dimension Scaling Exponent in the Cauchy–Schwarz Step (v1 preprint only; fixed in v2)

- **v1 preprint text**: Line 159 of the v1 preprint (`DV-group-mix-arxiv.tex`) wrote: *"Plugging
  Inequality (2) into (1) and multiplying by $d_{\rho}^{t}/d^{t}$ which is $\ge 1$ for
  $\rho\ne 1$, the error is at most
  $\frac{|G|^{2t-1}}{d^{t-1}}\sum_{\rho\ne 1}(d_{\rho}^{t/2}|\hat{X}(\rho^{\otimes t})|_2)(d_{\rho}^{t/2}|\hat{Y}(\rho^{\otimes t})|_2)$."*
- **Note**: Each summand in Equation (1) already carries a factor of $d_\rho$, so multiplying
  $d_\rho$ by $d_\rho^t / d^t$ produces $d_\rho^{t+1} / d^t$ rather than $d_\rho^t / d^{t-1}$. The
  correct multiplier is $(d_\rho / d)^{t-1} \ge 1$ (valid for $d_\rho \ge d \ge 1$ and $t \ge 1$),
  which satisfies $d_\rho \cdot (d_\rho / d)^{t-1} = d_\rho^t / d^{t-1}$. This is already corrected
  in `viola2023.tex` (v2, line 202), which multiplies by $(d_\rho / d)^{t-1}$.
- **Counterexample (to the v1 multiplier)**: For $G = A_5$ (`alternatingGroup (Fin 5)`), $d = 2$,
  and $t = 2$, $G$ is finite, non-abelian, and $2$-quasirandom
  (`alternatingGroup_five_simple_nonabelian_card`), and admits a non-trivial unitary irreducible
  representation of dimension $d_\rho \ge 3$ (since $\sum_\rho d_\rho^2 = 60$ and $4 \nmid 59$).
  For this representation, $d_\rho \cdot (d_\rho^2 / 2^2) = d_\rho^3 / 4 > d_\rho^2 / 2 =
  d_\rho^2 / 2^{2-1}$ (formalized in `Papers.arxiv_2206_10603.erratum_exponent_counterexample`).
- **Formalized proof**: `Papers.arxiv_2206_10603.interleaved_mixing_pmf` follows `viola2023.tex`
  (v2) directly using the multiplier $(d_\rho / d)^{t - 1} \ge 1$ for $d \ge 1$ and $t \ge 1$.

### 2. Multi-Index Ordering in the Critical Trace Identity (v1 preprint only; fixed in v2)

- **v1 preprint text**: Line 192 of the v1 preprint (`DV-group-mix-arxiv.tex`) wrote
  $$|G|^{2t-1}\sum_{i,i_{2},i_{3},\ldots,i_{2t}}\left(\hat{X}(\bar{\rho}^{\otimes t})_{i,i_{2},i_{3},\ldots,i_{2t}}\right)\left(\hat{Y}(\bar{\rho}^{\otimes t})_{i,i_{2},i_{3},\ldots,i_{2t}}\right).$$
- **Note**: In the preceding display, the $k$-th matrix factor of $X$ is indexed by
  $(i_{2k-1}, i_{2k})$ (with $i_1 = i$), whereas the $k$-th matrix factor of $Y$ is indexed by
  $(i_{2k}, i_{2k+1})$ (with $i_{2t+1} = i$). Writing $a = (i_1, i_3, \dots, i_{2t-1})$ and
  $b = (i_2, i_4, \dots, i_{2t})$, the $X$-tensor entry has indices $(a, b)$, while the $Y$-tensor
  entry has cyclically shifted indices $(b, \sigma(a))$ where $\sigma(a)_k = a_{k+1}$ (and under the
  convention $\hat{Z}(\rho) = \mathbb{E}_g Z(g)\overline{\rho(g)}$, the coefficients are evaluated
  at $\rho^{\otimes t}$ rather than $\bar{\rho}^{\otimes t}$). This is already corrected in
  `viola2023.tex` (v2, line 238), which writes
  $\hat{X}(\rho^{\otimes t})_{i,i_{2},i_{3},\ldots,i_{2t}}\,\hat{Y}(\rho^{\otimes t})_{i_{2},i_{3},\ldots,i_{2t},i}$.
- **Counterexample (to the v1 unshifted pairing)**: On $G = A_5$ (`alternatingGroup (Fin 5)`) at
  $t = 1$ with a non-trivial unitary irreducible model $m$, choosing $g \in A_5$ whose matrix
  $m(g)$ is non-symmetric and taking point-mass distributions $X = \delta_g$, $Y = \delta_{g^{-1}}$
  gives $\operatorname{tr}(\widehat{Z}(m)) = \dim(m) / |A_5|$, whereas the unshifted pairing
  $|A_5| \sum_{u, v} \widehat{X}(m)_{u, v} \widehat{Y}(m)_{u, v}$ has strictly smaller real part
  (formalized in `Papers.arxiv_2206_10603.erratum_trace_pairing_counterexample`).
- **Formalized proof**: `Papers.arxiv_2206_10603.trace_fourierOp_interleavedDist_eq` matches
  `viola2023.tex` (v2, lines 234–239) with the cyclic shift $\sigma(a)_k = a_{k+1}$:
  $\operatorname{tr}(\widehat{Z}(m)) = |G|^{2t-1} \sum_{a, b} \widehat{X}(m^{\otimes t})_{a, b}\,\widehat{Y}(m^{\otimes t})_{b, \sigma(a)}$.

## Source & Attribution

- **Title**: *Quasirandom groups enjoy interleaved mixing*
- **Author(s)**: Harm Derksen, Emanuele Viola
- **Copyright**: Copyright © 2022 Harm Derksen, Emanuele Viola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.10603 (`arXiv:2206.10603v2`, submitted 2022-06-19, updated
  2023-08-31; source file `viola2023.tex`); arXiv math.CO / math.GR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source paper. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `PaperLib/GroupTheory/Finite/Quasirandom.lean`: Reusable, universe-polymorphic theory of
  Gowers' $d$-quasirandom groups (`Group.IsQuasirandom`), including dimension lower bounds over
  arbitrary finite-dimensional complex vector spaces, isomorphism invariance, equivalence with
  lower bounds on irreducible and unitary model representations for finite groups, and a proof
  that every non-abelian simple group is $2$-quasirandom (`Group.isQuasirandom_two_of_isSimpleGroup`).
- `Papers/arxiv_2206_10603/Fourier.lean`: Finite-group non-abelian Fourier analysis on unitary
  irreducible models (`TauCeti.IrrepClass ℂ G`), identification of the trivial irreducible class,
  the Fourier inversion error bound at the identity (`abs_pmf_one_sub_inv_card_le`), and the
  Bessel / Parseval inequality for tensor-power representations $\rho^{\otimes t}$
  (`sum_dim_pow_mul_tensorFourierSqNorm_le`).
- `Papers/arxiv_2206_10603/TraceBound.lean`: The interleaved product `interleavedProd`, its
  distribution `interleavedDist`, the critical cyclic trace identity
  (`trace_fourierOp_interleavedDist_eq`), and the Cauchy–Schwarz trace bound
  (`norm_trace_fourierOp_interleavedDist_le`).
- `Papers/arxiv_2206_10603/InterleavedMixing.lean`: The main interleaved mixing theorem in both
  `PMF` (`interleaved_mixing_pmf`) and `ProbabilityTheory.IndepFun`
  (`interleaved_mixing_indepFun`) forms, the uniform-density corollary
  (`interleaved_mixing_uniformOn`), concrete non-degenerate intended-domain witnesses on the
  alternating group $A_5$ (`alternatingGroup_five_interleaved_mixing_witness`,
  `alternatingGroup_five_interleaved_mixing_proper_witness`, and
  `alternatingGroup_five_interleaved_mixing_indepFun_witness`), and formal counterexamples
  illustrating the two v1 proof-prose typos documented in `## Formalization Notes`.
- `Papers/arxiv_2206_10603.lean`: Root export module importing `Fourier`, `TraceBound`, and
  `InterleavedMixing`.

## Source-to-Lean Correspondence

| Source (`viola2023.tex`, `arXiv:2206.10603v2`) | Lean declaration |
|:--- |:--- |
| Definition of $d$-quasirandom group (lines 117–118, 132–133) | `Group.IsQuasirandom`, `Group.IsQuasirandom.le_dim_irrepModel` |
| Non-abelian simple groups are $2$-quasirandom (lines 154–156) | `Group.isQuasirandom_two_of_isSimpleGroup` |
| Fourier inversion bound, Equation (1) (lines 190–192) | `Papers.arxiv_2206_10603.abs_pmf_one_sub_inv_card_le` |
| Parseval bound for $\rho^{\otimes t}$ (lines 215–219) | `Papers.arxiv_2206_10603.sum_dim_pow_mul_tensorFourierSqNorm_le` |
| Critical trace identity (lines 234–239) | `Papers.arxiv_2206_10603.trace_fourierOp_interleavedDist_eq` |
| Trace Cauchy–Schwarz bound, Equation (2) (lines 197–199, 240–241) | `Papers.arxiv_2206_10603.norm_trace_fourierOp_interleavedDist_le` |
| Main theorem (Abstract, lines 117–123) | `Papers.arxiv_2206_10603.interleaved_mixing_pmf`, `Papers.arxiv_2206_10603.interleaved_mixing_indepFun` |
| Uniform-density corollary (lines 167–169) | `Papers.arxiv_2206_10603.interleaved_mixing_uniformOn` |
