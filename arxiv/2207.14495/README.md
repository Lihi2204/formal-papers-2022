# Formalization of `arXiv:2207.14495`: Wang-Sun Formula in $\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Compiled source audited: `sun_sums.tex` (`arXiv:2207.14495`, dated
29 July 2022; published in *Integers* 23 (2023), Paper No. A37).

All main theorems (Theorem 1, Conjecture 1, Theorem 2) and all numerical entries in Tables 1 and 2
are mathematically correct as intended and verified without modification in Lean 4. Two minor
notational/editorial discrepancies appear in the compiled LaTeX source:

### 1. Section 4 (, lines 275–281): swapped parity words ("even" / "odd")

In Section 4 ("Some final remarks"), the informal summary of Theorems 1 and 2 swaps the parities of
$k$:

- Line 275–277 writes: *"for $2k$-tone equal temperaments with $k$ even, there is always a
  quasipolarity such that a consonance and a dissonance are separated by a tritone (which always
  corresponds to $k$)."*
  - Theorem 1 actually proves that when $k$ is **odd**, *every*
    quasipolarity $\pi \in Q_k$ admits $j \in \mathbb{Z}/2k\mathbb{Z}$ with $j - \pi(j) = k$
    (`Papers.arxiv_2207_14495.exists_sub_smul_eq_half_of_odd`).
  - When $k$ is **even**, while $e^k . 1 \in Q_k$ does have a tritone pair, not every quasipolarity
    does: for instance, $e^1 . (-1) \in Q_2$ and $e^1 . (-1) \in Q_4$ are tritone-free
    (`Papers.arxiv_2207_14495.tritone_even_counterexample`).
- Line 279–281 writes: *"When $k$ is odd, the proof of Theorem 2 tells us that Wang-Sun sum counts
  quasipolarities represented by even unitary divisors..."*
  - By Theorem 2, the Wang–Sun sum over $Q_k$ vanishes when $k$ is
    **odd** (`Papers.arxiv_2207_14495.wangSunSumQ_of_odd`) and equals the strictly positive count
    of tritone-free quasipolarities — the sum of even unitary divisors of $k$,
    $s_1^*(2k) - s_1^*(k)$ — when $k$ is **even**
    (`Papers.arxiv_2207_14495.card_tritoneFree_quasipolarities_pos_iff`).

### 2. Displayed product upper index (`n-1` for `2k-1`) and Table 2 column header

- In Theorems 1 and 2, Conjecture 1, and Section 3 (lines 65, 123–124, 151, 219), the displayed
  products write $\prod_{j=0}^{n-1}$ whereas the domain is $\mathbb{Z}/2k\mathbb{Z}$ and the proof
  prose (lines 73, 184, 192) and Maxima code (line 230, `for k1:0 thru (2*kk-1)`) explicitly specify
  $0 \le j \le 2k - 1$ (so $n = 2k$).
- In Table 2 (, lines 258–270), the left column header reads $k$ with
  entries $6, 8, 10, 12, 14, 16, 18$, whereas the preceding text (line 251) specifies that the code
  was executed for $k = 3, \dots, 9$ (so the tabulated left-column values are the modulus $n = 2k$
  for $k = 3, 4, 5, 6, 7, 8, 9$). All seven rational values in the right column are exact for
  $k = 3, \dots, 9$, as verified in `Papers.arxiv_2207_14495.Computations`
  (`wangSunSumDelta_three` through `wangSunSumDelta_nine`).

## Source & Attribution

- **Title**: *Wang-Sun Formula in $\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$*
- **Author(s)**: Octavio A. Agustín-Aquino
- **Copyright**: Copyright © 2022 Octavio A. Agustín-Aquino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.14495 (`arXiv:2207.14495v1`, dated 29 July 2022); DOI: https://doi.org/10.5281/zenodo.7997988; published in *Integers* 23 (2023), Paper No. A37, 7 pp.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every mathematical
definition, theorem, conjecture, structural characterization, and tabulated computation in
Octavio A. Agustín-Aquino's paper *Wang-Sun Formula in $\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$*
(`arXiv:2207.14495`, compiled source `sun_sums.tex`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no
external axioms or megatheorems.

All declarations live inside `namespace Papers.arxiv_2207_14495` and are stated on canonical
shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
- `TauCeti.AffineGroup (ZMod (2 * k))` for the general affine group
  $\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$,
- `derangements` (`Mathlib.Combinatorics.Derangements.Basic`) and `Equiv.Perm.sign` for
  derangements and permutation signs,
- `Nat.unitaryDivisors` and `ArithmeticFunction.unitarySigma`
  (`PaperLib.NumberTheory.ArithmeticFunction.UnitaryConvolution`) for unitary divisors and
  $s_1^*(n)$,
- `IsPrimitiveRoot` (`Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots`) for primitive $2k$-th roots
  of unity in an arbitrary field `K` (and `[CharZero K]` for the rational evaluations of Section 3).

The cited external structure results of Agustín-Aquino (`[oA12, Theorem 3.1]` and
`[oA14, Proposition 2.3]`, $|Q_k| = s_1^*(k)$) are proved directly from first principles in
`Quasipolarities.lean` under standard Lean axioms. The paper's introductory citation of Wang and
Sun's full symmetric-group formula (`[WS22]`, `arXiv:2206.02589`) is contextual motivation only and
is not used in any proof in Sections 2–3.

## Module Map

| Module | Contents | Source Correspondence |
|:--- |:--- |:--- |
| [`Papers/arxiv_2207_14495.lean`](Papers/arxiv_2207_14495/) | Umbrella module re-exporting all submodules | Full paper |
| [`Defs.lean`](Papers/arxiv_2207_14495/Defs.lean) | `affineElem`, `affineGroupFinset`, `affineDerangements` ($\Delta_k$), `quasipolarities` ($Q_k$), `sign_of_involutive_mem_derangements`, `sign_toPerm_of_mem_quasipolarities`, `sigmaParam` ($\sigma(v)$), `tauParam` ($\tau(v)$), `wangSunTerm`, `wangSunSumQ`, `wangSunSumDelta`, and concrete witnesses | Sections 1–3 |
| [`Quasipolarities.lean`](Papers/arxiv_2207_14495/Quasipolarities.lean) | Proofs of $\sigma(v)\tau(v) = 4k$, $u \equiv \sigma(v)q + 2k/\tau(v) \pmod{2k}$, Bezout construction `unitaryRepUnit`, bijection `quasipolaritiesEquiv` ($Q_k \simeq \Sigma_{d \parallel k} \mathrm{Fin}(k/d)$), `card_quasipolarities` ($|Q_k| = s_1^*(k)$), and `unitarySigma_two_mul_sub_of_even` | Section 2 (, lines 74–77, 133–146, 162–176, 200–212) |
| [`WangSunQ.lean`](Papers/arxiv_2207_14495/WangSunQ.lean) | Tritone characterization (`exists_sub_smul_eq_half_iff`), Theorem 1 (`wangSunSumQ_of_odd`), Conjecture 1 proved (`wangSunSumQ_eq_sum_indicator`), and Theorem 2 (`wangSunSumQ_eq_ite_card_sub`, `wangSunSumQ_eq_ite_unitarySigma_sub`) | Section 2 |
| [`WangSunDelta.lean`](Papers/arxiv_2207_14495/WangSunDelta.lean) | Sign decomposition (`sign_toPerm_affineElem`), coset-product reduction (`wangSunTerm_eq_pow_of_affineElem`, `wangSunSumDelta_eq_sum_units`), and Cayley-root Newton power-sum evaluation (`cotPowerSum_eq_rat`, `wangSunSumDelta_eq_rat`) | Section 3 |
| [`Computations.lean`](Papers/arxiv_2207_14495/Computations.lean) | Exact verification of Table 1 ($k = 3, \dots, 12$), OEIS A054785 divergence at $k = 18$, all seven rows of Table 2 (`wangSunSumDelta_three`–`wangSunSumDelta_nine`, plus $k = 1, 2$), and Section 4 parity-swap witnesses | Table 1, OEIS remark, Table 2, Section 4 |
