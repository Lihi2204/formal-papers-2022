# Tiling and weak tiling in $(\mathbb{Z}_p)^d$ (`arXiv:2212.05513`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *Tiling and weak tiling in $(\mathbb{Z}_p)^d$* by Gergely Kiss,
Dávid Matolcsi, Máté Matolcsi, and Gábor Somlai (`main.tex`,
lines 1–633 up to `\end{document}`), built entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external axiomatized theorems and zero `sorry`s.

## Source & Attribution

- **Title**: *Tiling and weak tiling in $(\mathbb{Z}_p)^d$*
- **Author(s)**: Gergely Kiss, Dávid Matolcsi, Máté Matolcsi, Gábor Somlai
- **Copyright**: Copyright © 2022 Gergely Kiss, Dávid Matolcsi, Máté Matolcsi, Gábor Somlai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.05513 (`arXiv:2212.05513v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable compiled definition, lemma, proposition, theorem, and corollary in
`main.tex` (up to `\end{document}`) is proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`). Five statement discrepancies discovered
during formalization (the $h = |G|/|A|$ normalization remark, missing nonemptiness in the spectral
weak-tiling lemma, missing odd-prime hypotheses in $d \ge 4$ non-flatness and Example `David`
dispersiveness/non-averaging, missing non-concurrency in Example `David`, and inverted dispersive
quantifier wording) are documented with compiling counterexamples and repaired theorems in
[Formalization Notes](#formalization-notes).

Boundary notes on informal remarks in Section 3:
- The higher-$k$ generalization of Example `David` mentioned briefly in `main.tex` line 534
  explicitly omits its defining formulas in the source ("The exact formulae are somewhat cumbersome,
  so we choose to omit them"); the formalized $k = 3$ construction is Example `David`.
- Rédei's conjecture (`main.tex` lines 542–546) is an open problem rather than a claimed theorem; it
  is formalized as the predicate `HasRedeiSubgroupProperty` and verified for $(\mathbb{Z}/2\mathbb{Z})^3$
  (`hasRedeiSubgroupProperty_zmodTwo_three`).

## Module Overview

All paper-specific declarations live inside `namespace Papers.arxiv_2212_05513` and are exported
via [`Papers/arxiv_2212_05513.lean`](Papers/arxiv_2212_05513/). Reusable finite-abelian Fourier and
subspace foundations are organized into shared `PaperLib` modules:

### Supporting Reusable Modules (`PaperLib`)

| Module | Contents |
| :--- | :--- |
| [`PaperLib.Analysis.Fourier.WeakTiling.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/WeakTiling/Basic.lean) | Real discrete convolution (`AddChar.realConv`), real DFT (`AddChar.realDft`, `AddChar.realDftRe`), double-dual inversion, translational tilings (`Finset.IsAddTiling`, `Finset.IsAddTile`), character spectra (`Finset.IsCharSpectrum`, `Finset.IsSpectral`), weak and functional pd-tilings (`Finset.IsWeakPdTiling`, `Finset.IsWeakPdTile`, `AddChar.IsFunctionalPdTiling`), pd-flatness (`AddCommGroup.IsPdFlat`), support separation, and Lemma `pdtile`. |
| [`PaperLib.Analysis.Fourier.WeakTiling.Elementary`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/WeakTiling/Elementary.lean) | Pontryagin pairing `ZMod.stdAddCharVec` / `ZMod.stdAddCharVecEquiv` on $(\mathbb{Z}/p\mathbb{Z})^d$, subspace orthogonal annihilator Fourier transform (`AddChar.realDft_indicator_submodule_stdAddCharVec`), double-orthogonal involution, and cyclotomic zero-line invariance for indicators (`ZMod.realDft_indicator_image_smul_eq_zero_iff`). |
| [`PaperLib.Analysis.Fourier.WeakTiling.FergusonSothanaphan`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/WeakTiling/FergusonSothanaphan.lean) | Explicit $2p$-element spectral non-tiling sets of Ferguson–Sothanaphan in $(\mathbb{Z}/p\mathbb{Z})^4$ and constructive non-pd-flatness of $(\mathbb{Z}/p\mathbb{Z})^d$ for every odd prime $p \ne 2$ and $d \ge 4$ (`AddCommGroup.not_isPdFlat_zmod_pow`). |

### Paper Modules (`Papers.arxiv_2212_05513`)

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| [`WeakTilingBasics.lean`](Papers/arxiv_2212_05513/WeakTilingBasics.lean) | Section 1 | `IsWeakTilingOf`, `IsWeakTileOf`, `isWeakTilingOf_compl_of_isWeakPdTiling`, `const_div_card_realConv_eq`, `realConv_card_div_card_ne_one_of_nontrivial`, `isWeakTilingOf_support_sub_inter_support_of_apply_zero`, `support_autocorr_indicator`, `isCharSpectrum_iff_basis`, `isWeakPdTile_of_isSpectral_of_nonempty`, `exists_isSpectral_not_isWeakPdTile`, `IsSpectralToTileGroup`, `IsTileToSpectralGroup`, `IsFugledeGroup`, `isSpectralToTileGroup_of_isPdFlat`. |
| [`Averaging.lean`](Papers/arxiv_2212_05513/Averaging.lean) | Section 2 | `IsRayType`, `aveLeft`, `aveRight`, `isWeakPdTiling_image_smul`, `isFunctionalPdTiling_aveLeft`, `isFunctionalPdTiling_aveLeft_aveRight`, `IsComplementaryQuadruple`, `sum_aveLeft_eq_card`, `isComplementaryQuadruple_aveLeft_aveRight`, `exists_isComplementaryQuadruple_of_isAddTile`, `exists_isComplementaryQuadruple_of_isSpectral`. |
| [`LowDimFlatness.lean`](Papers/arxiv_2212_05513/LowDimFlatness.lean) | Section 3 (Part 1) | `apply_le_apply_zero_of_realDftRe_nonneg`, `isComplementaryQuadruple_dimOne_iff`, `isPdFlat_zmod_one`, `isPdFlat_zmod`, `rayType_dimTwo_decomposition`, `isComplementaryQuadruple_dimTwo_iff`, `isPdFlat_zmod_two`, `not_isPdFlat_zmod_of_four_le`, `isPdFlat_zmodTwo_four`, `exists_prime_four_le_isPdFlat`, `isPdFlat_zmodTwo_three`. |
| [`DimThreeDecomp.lean`](Papers/arxiv_2212_05513/DimThreeDecomp.lean) | Section 3 (Part 2a) | `planesThree`, `linesThree`, `card_linesThree`, `card_planesThree`, `IsComplementaryQuadruple.dual`, `GreedyStepMax`, `rayType_greedy_decomp_unique`, `rayType_decomp`, `realDftRe_rayType_decomp`, `rayType_decomp_of_support_ne_univ`. |
| [`DimThreeDispersive.lean`](Papers/arxiv_2212_05513/DimThreeDispersive.lean) | Section 3 (Part 2b) | `IsDispersive`, `isAddTile_or_isDispersive_of_isWeakPdTiling_three`, `isAddTile_or_isDispersive_of_isSpectral_three`, `HasDispersiveLineDecomp`, `dispersive_rayType_line_decomp`, `dispersive_complementaryQuadruple_line_decomp`, `exists_coordLine_addTile_not_isDispersive_zmod3`. |
| [`DavidExample.lean`](Papers/arxiv_2212_05513/DavidExample.lean) | Section 3 (Part 3a) | `davidF0`, `davidH0`, `davidFHat0`, `davidHHat0`, `davidF`, `davidH`, `davidFHat`, `davidHHat`, `realDftRe_davidF`, `realDftRe_davidH`, `davidFHat0_eq_dual_davidH0`, `davidHHat0_eq_dual_davidF0`, `david_dft_zero_eq`, `isComplementaryQuadruple_david`. |
| [`DavidDispersive.lean`](Papers/arxiv_2212_05513/DavidDispersive.lean) | Section 3 (Part 3b) | `isDispersive_davidF_of_ne_two`, `isDispersive_davidH_of_ne_two`, `isDispersive_davidFHat_of_ne_two`, `isDispersive_davidHHat_of_ne_two`, `isDispersive_david_of_ne_two`, `hasDispersiveLineDecomp_david_of_ne_two`, `davidF_eq_disp_sum`, `davidH_eq_disp_sum`, `davidF_ne_aveLeft`, `davidH_ne_aveLeft`. |
| [`DavidCounterexamples.lean`](Papers/arxiv_2212_05513/DavidCounterexamples.lean) | Section 3 (Part 3c) | `coordPlane0`, `coordPlane1`, `coordPlane2`, `david_zmodThree_witness`, `diagPlane01`, `davidH_concurrent_neg`, `not_isComplementaryQuadruple_david_concurrent`, `david_zmodTwo_counterexample`, `HasRedeiSubgroupProperty`, `hasRedeiSubgroupProperty_zmodTwo_three`. |

## Verification

On the frozen repository commit, all modules in `Papers.arxiv_2212_05513` and the supporting
`PaperLib.Analysis.Fourier.WeakTiling.{Basic,Elementary,FergusonSothanaphan}` modules compile
cleanly with `lake build`, pass `lake exe runLinter --no-build`, satisfy `lake exe module-system`
and `lake exe axioms --module` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and pass static/TeX hygiene checks.

## Formalization Notes

This document records mathematical statement discrepancies observed while formalizing compiled
`main.tex` (`arXiv:2212.05513`, up to `\end{document}`) in Lean 4
under standard Lean axioms, together with compiling counterexamples and repaired formal statements
inside `namespace Papers.arxiv_2212_05513`.

---

### 1. Constant-weight normalization remark (Section 1, `main.tex` line 183)

- **Source location**: `main.tex` (`arXiv:2212.05513`), line 183.
- **Discrepancy**: After Definition `\ref{weaktile}`, the remark states that the hypothesis
  $h(0) = 1$ is essential because *"otherwise the constant function $h = \frac{|G|}{|A|}$ would
  provide a weak pd-tiling for any set $A \subset G$"*. Under the paper's own convolution
  definition $(1_A * h)(x) = \sum_{a \in A} h(x - a)$, taking $h \equiv |G|/|A|$ (for nonempty
  $A$) gives $(1_A * h)(x) = |G|$ rather than $1_G$ whenever $|G| > 1$, and $A = \emptyset$ has
  a zero denominator. The actual constant weight solving $1_A * h = 1_G$ (with $h \ge 0$ and
  $\widehat{h} \ge 0$) is $h \equiv 1/|A|$, which satisfies $h(0) = 1$ only when $|A| = 1$.
- **Compiling counterexamples and repair** ([`WeakTilingBasics.lean`](Papers/arxiv_2212_05513/WeakTilingBasics.lean)):
  - `card_div_card_realConv_eq` and `realConv_card_div_card_ne_one_of_nontrivial`: for every
    nontrivial finite abelian group $G$ and nonempty $A \subseteq G$,
    $1_A * (|G|/|A|) = |G| \neq 1_G$; instantiated concretely on $\mathbb{Z}/2\mathbb{Z}$ with
    $A = \{0\}$ in `not_realConv_card_div_card_eq_one_zmodTwo`.
  - `const_div_card_realConv_eq`, `const_div_card_realDft_im_re`,
    `const_div_card_isWeakTilingOf_univ`, `const_div_card_not_isWeakPdTiling`, and concrete
    witness `const_div_card_zmodThree_zeroOne`: for every nonempty $A \subseteq G$, $h \equiv 1/|A|$
    satisfies $h \ge 0$, $\widehat{h} \ge 0$, and $1_A * h = 1_G$, failing $h(0) = 1$ iff
    $|A| > 1$.

---

### 2. Missing nonemptiness hypothesis in Lemma `\ref{pdspectral}` (Section 1, `main.tex` lines 216–222)

- **Source location**: `main.tex` (`arXiv:2212.05513`),
  Lemma `\ref{pdspectral}`, lines 216–222.
- **Discrepancy**: Lemma `\ref{pdspectral}` states without assuming $A \neq \emptyset$ that every
  spectral subset $A \subset G$ pd-tiles $G$ weakly, and its proof defines
  $h_1 = \frac{1}{|A|^2}|\widehat{1_S}|^2$. For $A = \emptyset$, the space $L^2(\emptyset)$ is
  $0$-dimensional and admits the empty character spectrum $S = \emptyset$ (so $\emptyset$ is
  spectral), yet no weak pd-tiling by $\emptyset$ can exist because $1_\emptyset * h_1 = 0 \neq 1_G$
  for any finite group $G$.
- **Compiling counterexamples and repair** ([`WeakTilingBasics.lean`](Papers/arxiv_2212_05513/WeakTilingBasics.lean)):
  - `isSpectral_empty` and `not_isWeakPdTile_empty`: $\emptyset$ is spectral in any finite
    abelian group $G$ (`exists_isSpectral_not_isWeakPdTile`) and specifically in $\mathbb{Z}/2\mathbb{Z}$
    (`exists_isSpectral_not_isWeakPdTile_zmodTwo`), yet does not weakly pd-tile $G$.
  - `isWeakPdTile_of_isSpectral_of_nonempty` (and `Finset.IsCharSpectrum.isWeakPdTiling` in
    [`Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/WeakTiling/Basic.lean)): adding `A.Nonempty`
    repairs the lemma.

---

### 3. Missing odd-prime restriction for $d \ge 4$ in Proposition `\ref{zp}` (Section 3, `main.tex` lines 383 & 414)

- **Source location**: `main.tex` (`arXiv:2212.05513`),
  Proposition `\ref{zp}`, lines 382–384 and 414.
- **Discrepancy**: Proposition `\ref{zp}` states without restricting $p \neq 2$ that
  *"Also, $G$ is not pd-flat for $d \ge 4$"*, appealing in line 414 to the spectral non-tiling
  examples in $(\mathbb{Z}_p)^d$ from `\cite{mattheus, ferguson}` (whereas the preceding
  paragraph at line 376 explicitly states "(and $p$ being odd)"). When $p = 2$ and $d = 4$, the
  group $(\mathbb{Z}/2\mathbb{Z})^4$ is in fact pd-flat: any weak pd-tile $A$ of cardinality
  $1, 2, 4, 8, 16$ tiles $(\mathbb{Z}/2\mathbb{Z})^4$, while cardinalities $3, 5, 6, 7$ and
  $9\text{--}15$ admit no weak pd-tiling.
- **Compiling counterexample and repair** ([`LowDimFlatness.lean`](Papers/arxiv_2212_05513/LowDimFlatness.lean)):
  - `isPdFlat_zmodTwo_four`, `exists_prime_four_le_isPdFlat`, and
    `isSpectralToTileGroup_zmodTwo_four`: constructive proof that $(\mathbb{Z}/2\mathbb{Z})^4$ is
    pd-flat (and hence also $(\mathbb{Z}/2\mathbb{Z})^3$ via `isPdFlat_zmodTwo_three`), refuting
    the unrestricted $d \ge 4$ non-flatness claim at $p = 2$.
  - `not_isPdFlat_zmod_of_four_le` (via `AddCommGroup.not_isPdFlat_zmod_pow` in
    [`FergusonSothanaphan.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/WeakTiling/FergusonSothanaphan.lean)):
    adding $p \neq 2$ recovers non-pd-flatness of $(\mathbb{Z}/p\mathbb{Z})^d$ for all odd primes
    $p$ and all $d \ge 4$.

---

### 4. Example `\ref{David}`: non-concurrency, odd-prime hypothesis, and "none" vs. "all" (Section 3, `main.tex` lines 506–521)

- **Source location**: `main.tex` (`arXiv:2212.05513`),
  Example `\ref{David}`, lines 506–521.
- **Discrepancies**:
  1. **Missing non-concurrency hypothesis ($S_1 \cap S_2 \cap S_3 = \{0\}$)**: Line 507 assumes only
     that $S_1, S_2, S_3$ are three distinct planes through the origin in $(\mathbb{Z}_p)^3$. If
     the three distinct planes share a common line (e.g., $S_1 = \{x_0 = 0\}$, $S_2 = \{x_1 = 0\}$,
     $S_3 = \{x_0 = x_1\}$), then $h(0, 0, 1) = -3/(2p - 3) < 0$ for every prime $p$, violating
     nonnegativity of $h$ in a complementary 4-tuple.
  2. **Missing $p \neq 2$ hypothesis and "none" vs. "all" wording (line 521)**: Context at
     lines 494–503 motivates Example `David` as an instance where **all** four functions have the
     dispersive property of Proposition `\ref{de3}`, whereas line 521 writes *"none of the appearing
     functions have the dispersive property"*. At $p = 2$, even for non-concurrent planes,
     Example `David` yields a complementary 4-tuple in which none of $f, h, \widehat{f}, \widehat{h}$
     is dispersive (e.g. $f = \delta_0$ up to support $(1,1,1)$ on coordinate planes); for every
     odd prime $p \neq 2$ and non-concurrent $S_1, S_2, S_3$, **all** four functions are dispersive.
- **Compiling counterexamples and repairs**
  ([`DavidExample.lean`](Papers/arxiv_2212_05513/DavidExample.lean), [`DavidDispersive.lean`](Papers/arxiv_2212_05513/DavidDispersive.lean),
  [`DavidCounterexamples.lean`](Papers/arxiv_2212_05513/DavidCounterexamples.lean)):
  - `davidH_concurrent_neg` and `not_isComplementaryQuadruple_david_concurrent`: for every prime
    $p$, the distinct concurrent planes `coordPlane0 p`, `coordPlane1 p`, `diagPlane01 p` give
    `davidH ... ![0, 0, 1] < 0` and fail `IsComplementaryQuadruple`.
  - `isComplementaryQuadruple_david`: adding `S₁ ⊓ S₂ ⊓ S₃ = ⊥` repairs the complementary 4-tuple
    property for every prime $p$.
  - `david_zmodTwo_counterexample`: on $(\mathbb{Z}/2\mathbb{Z})^3$ with the three coordinate
    planes, `(davidF, davidH, davidFHat, davidHHat)` is a complementary 4-tuple in which all four
    functions fail `IsDispersive`.
  - `isDispersive_david_of_ne_two`, `hasDispersiveLineDecomp_david_of_ne_two`, `davidF_eq_disp_sum`,
    `davidH_eq_disp_sum`, and concrete witness `david_zmodThree_witness`: adding `p ≠ 2` and
    `S₁ ⊓ S₂ ⊓ S₃ = ⊥` proves `IsDispersive` and the explicit line-sum form `\eqref{disp}` for
    all four functions.

---

### 5. Non-averaging for Example `\ref{David}` at $p = 2$ (Section 3, `main.tex` line 530)

- **Source location**: `main.tex` (`arXiv:2212.05513`), line 530.
- **Discrepancy**: Line 530 states without excluding $p = 2$ that neither $f$ nor $h$ in Example
  `David` can come from averaging an indicator function $1_A$ as in Lemma `\ref{ave1}`, remarking
  *"for $p = 2, 3$ it is easy to check (with a finite case-by-case analysis) that $f$ and $h$
  cannot be a result of averaging an indicator function of any set $A$"*. At $p = 2$, taking
  $S_1, S_2, S_3$ to be the three coordinate planes gives $f(0) = 1$, $f(1,1,1) = 1$, and $f = 0$
  elsewhere, which equals `aveLeft 2 A` for the $2$-element additive tile $A = \{(0,0,0), (1,1,1)\}$,
  and $h(0) = h(0,1,1) = h(1,0,1) = h(1,1,0) = 1$ with $h = 0$ elsewhere, which equals `aveLeft 2 B`
  for the complementary $4$-element tile $B = \{(0,0,0), (0,1,1), (1,0,1), (1,1,0)\}$.
- **Compiling counterexample and repair**
  ([`DavidCounterexamples.lean`](Papers/arxiv_2212_05513/DavidCounterexamples.lean), [`DavidDispersive.lean`](Papers/arxiv_2212_05513/DavidDispersive.lean)):
  - `david_zmodTwo_counterexample`: exhibits explicit complementary tiles $A, B \subseteq (\mathbb{Z}/2\mathbb{Z})^3$
    with $A \oplus B = (\mathbb{Z}/2\mathbb{Z})^3$, `davidF S₁ S₂ S₃ = aveLeft 2 A`, and
    `davidH S₁ S₂ S₃ = aveLeft 2 B`.
  - `davidF_ne_aveLeft` and `davidH_ne_aveLeft`: adding `p ≠ 2` (and `S₁ ⊓ S₂ ⊓ S₃ = ⊥`) proves
    that neither $f$ nor $h$ equals `aveLeft p A` for any subset $A \subseteq (\mathbb{Z}/p\mathbb{Z})^3$,
    including the $p = 3$ finite divisibility argument via the $10 = 3 \sum_k \mathrm{count}(k)$
    congruence obstruction.
