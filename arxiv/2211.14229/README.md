# `arxiv-2211.14229`: On fractal patterns in Ulam words

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of **all** compiled mathematical definitions, lemmas, propositions,
theorems, and corollaries in:

> Andrei Mandelshtam, *"On fractal patterns in Ulam words"*,
> *Advances in Applied Mathematics* (2026),
> [`arXiv:2211.14229v2`](https://arxiv.org/abs/2211.14229) (superseding `v1`),
> DOI: [10.1016/j.aam.2025.102954](https://doi.org/10.1016/j.aam.2025.102954).

All compiled definitions, lemmas, propositions, theorems, and corollaries from the compiled
LaTeX source (`arXiv:2211.14229v2`, ending at `main.tex` line 263; uncompiled
draft files `conclusion.tex`, `conjecture.tex`, and `side-thm.tex` are excluded) are formalized
inside `namespace Papers.arxiv_2211_14229`. Nine minor boundary/positivity discrepancies in
compiled statements are paired with compiling counterexamples and sharp repaired theorems
documented in [`## Formalization Notes`](#formalization-notes).

## Source & Attribution

- **Title**: *On fractal patterns in Ulam words*
- **Author(s)**: Andrei Mandelshtam
- **Copyright**: Copyright © 2026 Andrei Mandelshtam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.14229 (`arXiv:2211.14229v2`);
  DOI: https://doi.org/10.1016/j.aam.2025.102954; Advances in Applied Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Shared Mathematical Carriers

Statements are formulated on canonical upstream carriers:

- Binary words and free group embedding: `List Bool` and `FreeGroup Bool`
  (`Mathlib.GroupTheory.FreeGroup.Basic`)
- Bitwise carry-free binomial parity (`odd_choose_add_iff_land_eq_zero`) and binary popcount
  identities (`Nat.popcount_two_pow_sub_one_sub`): `PaperLib.Data.Nat.Popcount`
- `2`-adic integers and canonical dyadic approximations: `ℤ_[2]` (`PadicInt 2`), `PadicInt.appr`
  (`Mathlib.NumberTheory.Padics.PadicIntegers`, `Mathlib.NumberTheory.Padics.RingHoms`,
  `TauCeti.NumberTheory.Padics.RingHoms`)
- Non-Archimedean ultrametric labeling space: `MetricSpace`, `IsUltrametricDist`
  (`Mathlib.Topology.MetricSpace.Ultra.Basic`)

## Module Map

All declarations live in `namespace Papers.arxiv_2211_14229` and are re-exported by
[`Papers/arxiv_2211_14229.lean`](Papers/arxiv_2211_14229/):

| Module | Paper Section | Key Formalized Contents |
| :--- | :--- | :--- |
| [`BinaryUlam.lean`](Papers/arxiv_2211_14229/BinaryUlam.lean) | Sec. 1–2 | Binary Ulam set `ulamWords`/`ulamSet` on `List Bool`, run-length words `binWord₁`/`binWord₂`, Lucas characterization, `culam`/`culamCount`, slice classifications, and Zumkeller characterization |
| [`FreeGroupUlam.lean`](Papers/arxiv_2211_14229/FreeGroupUlam.lean) | Sec. 1–2 | Binary Ulam set `ulamFreeGroupWords`/`ulamFreeGroupSet` in `FreeGroup Bool` and single-`0` Ulam word characterizations |
| [`CavemanAndBiperiodic.lean`](Papers/arxiv_2211_14229/CavemanAndBiperiodic.lean) | Sec. 1, 4–5 | Caveman operations `cavemanAdd`/`cavemanMul`, base evaluations `culam 0`/`culam 1`, and biperiodicity predicates `IsBiperiodic`/`IsBiperiodicFun` |
| [`Parity.lean`](Papers/arxiv_2211_14229/Parity.lean) | Sec. 1, 4 | Equal-sum cancellation, parity propagation, checkerboard theorem, `culam`-to-`ulam` reduction, almost-checkerboard case, `\label{biperiodic}`/`\label{culam-biperiodic}`, and `\label{odd-even-equal}` |
| [`ZumkellerCases.lean`](Papers/arxiv_2211_14229/ZumkellerCases.lean) | Sec. 1, 5, App. A.1 | Explicit descriptions of `ulamPairSet` for all three Zumkeller families, biperiodicity dichotomy and eventual biperiodicity, odd-even coincidence, and elimination of `IsProbablyNotUlam` words |
| [`DyadicTiles.lean`](Papers/arxiv_2211_14229/DyadicTiles.lean) | Sec. 1, 6, App. A.2 | Caveman block/grid tensor products, universal dyadic tiles `tileE₁`, `tileE₂`, `tileO₁`, `tileO₂`, and modified power-of-two `culam` characterizations |
| [`TensorStructure.lean`](Papers/arxiv_2211_14229/TensorStructure.lean) | Sec. 1, 6 | Right-extension tensor theorems, four-part block partition, power-of-two block decomposition, quadrant containment, and left-extension tensor theorems |
| [`Hierarchy.lean`](Papers/arxiv_2211_14229/Hierarchy.lean) | Sec. 1, 3, 6 | Internal and external hierarchical structures and the dual hierarchical structure theorem |
| [`PadicFractal.lean`](Papers/arxiv_2211_14229/PadicFractal.lean) | Sec. 1, 3, 6 | Quadrant lattice `Q`, labeling space `QLabeling`, agreement ultrametric `qDist`, `2`-adic limit map `tildeU : ℤ_[2] → QLabeling (Fin 3)`, continuity on `ℤ_[2] \ ℕ`, and Sierpinski gasket evaluation `tildeU (-1)` |
| [`SharpBounds.lean`](Papers/arxiv_2211_14229/SharpBounds.lean) | Sec. 1, 4, 7 | Sharp lower and upper bounds, filled lower and upper diagonals, minimal biperiod remark (`parity.tex`), and `ulam[117]` figure witness |

## Formalization Notes

Nine minor statement-level boundary or positivity hypotheses omitted in the compiled source
(`arXiv:2211.14229v2`) were identified during formalization. Each is paired with a compiling
standard-Lean-axioms counterexample and a sharp repaired theorem in `Papers.arxiv_2211_14229`:

1. **Lower bound $2 \le m$ in the difference-of-powers Zumkeller characterization**
   (`special-cases.tex:2`, Section `\label{special-section}`): The text characterizes Zumkeller
   numbers (defined in `introduction.tex:58` as positive integers with at most one $0$ in binary)
   as $2^m - 2^k - 1$ for $0 \le k < m$, but $(m, k) = (1, 0)$ gives $2^1 - 2^0 - 1 = 0 \notin \mathbb{Z}_{>0}$.
   `Papers.arxiv_2211_14229.not_isZumkeller_zero` in [`BinaryUlam.lean`](Papers/arxiv_2211_14229/BinaryUlam.lean) proves
   `¬ IsZumkeller 0`, and `Papers.arxiv_2211_14229.isZumkeller_iff_exists_two_pow_sub` adds `2 ≤ m`.

2. **Positivity $0 < k$ in the $y = 2^{k+1} - 2$ characterization**
   (`special-cases.tex:3`, Theorem `\label{special-case}` part 2; `introduction.tex:138`,
   Theorem `\label{zumkeller}` item 2): At $k = 0$, $2^{0+1} - 2 = 0$, and $(0, 0)$ satisfies
   $x + z = 0$ with $x, z \equiv 0 \pmod 2$ while $w(0, 0, 0) = 11$ is not an Ulam word (unlike
   Lemma `\label{almost-checkerboard}` at `parity.tex:189`, which states $k > 0$).
   `Papers.arxiv_2211_14229.not_mem_ulamPairSet_zero_zero` in [`ZumkellerCases.lean`](Papers/arxiv_2211_14229/ZumkellerCases.lean)
   refutes the $k = 0$ case, and `Papers.arxiv_2211_14229.ulamPairSet_two_pow_sub_two` adds `0 < k`.

3. **Positivity $0 < y$ in the equal-sum cancellation lemma**
   (`parity.tex:21-23`, Lemma `\label{x+z-case}`): For $y = x = z = 0$, $0$ is not Zumkeller and
   $w(0, 0) = 1$ is Ulam, yet $\mathrm{c\text{-}Ulam}[0](0, 0) = 1 \ne 2$.
   `Papers.arxiv_2211_14229.not_culam_zero_add_eq_two` in [`Parity.lean`](Papers/arxiv_2211_14229/Parity.lean) proves
   `¬ IsZumkeller 0 ∧ binWord₁ 0 0 ∈ ulamSet ∧ culam 0 0 0 ≠ 2`, and
   `Papers.arxiv_2211_14229.mem_ulam_not_zumkeller_add_eq` adds `0 < y`.

4. **Intermediate `culamCount = 1` equivalence for $y = 2^{k+1} - 2$**
   (`special-cases.tex:28`, proof of Theorem `\label{special-case}` part 2): The proof claims
   $w(x, 2^{k+1} - 2, z)$ has a unique one-$1$ concatenation iff $x + z \equiv -1 \pmod{2^{k+1}}$.
   At $(k, x, z) = (1, 3, 5)$ ($y = 2$), $a = 0$ gives the unique one-$1$ split
   $w(3, 0) * w(2, 5)$ so $\mathrm{culamCount}(2, 3, 5) = 1$ despite $3 + 5 = 8 \not\equiv 3 \pmod 4$.
   (The parity-filtered conclusion for $\mathrm{Ulam}[2^{k+1} - 2]$ still holds because $3 + 5$ is even.)
   `Papers.arxiv_2211_14229.culamCount_two_three_five_eq_one` in [`Parity.lean`](Papers/arxiv_2211_14229/Parity.lean) proves
   `culamCount 2 3 5 = 1 ∧ (3 + 5) % 4 = 0 ∧ (3, 5) ∉ ulamPairSet 2`, alongside the sharp
   characterization `culamCount_two_pow_sub_two_eq_one_iff_of_odd` and
   `mod_two_pow_eq_zero_of_culamCount_two_pow_sub_two_eq_one_of_even`.

5. **Positivity $0 < d$ in the right-extension tensor theorem**
   (`main-thm.tex:128-143`, Theorem `\label{adding-to-right}`): The tiles $E_1[d], E_2[d], O_1[d], O_2[d]$
   are defined for $d \ge 1$ (`main-thm.tex:74`), and the $\mathrm{c\text{-}Ulam}[2^d y + 1]$ identity
   fails at $(d, y, x, z) = (0, 1, 1, 1)$ ($0 \ne 2$).
   `Papers.arxiv_2211_14229.not_culam_two_pow_mul_add_one_at_zero` in [`TensorStructure.lean`](Papers/arxiv_2211_14229/TensorStructure.lean)
   refutes $d = 0$, and `adding_to_right_even`, `adding_to_right_odd`,
   `culam_two_pow_mul_eq_tensor`, and `culam_two_pow_mul_add_one_eq_tensor` assume `0 < d`.

6. **Positivity $0 < k$ for $\mathrm{c\text{-}Ulam}[2^k + 1]$ parts**
   (`main-thm.tex:222-234`, Lemma `\label{structure-of-power-two}`): At $k = 0$,
   $\mathrm{c\text{-}Ulam}_3[2^0 + 1](0, 0) = \mathrm{c\text{-}Ulam}[2](1, 1) = 2 \ne 0 = O_1[0](0, 0)$.
   `Papers.arxiv_2211_14229.not_culamPart_three_two_pow_succ_at_zero` in
   [`TensorStructure.lean`](Papers/arxiv_2211_14229/TensorStructure.lean) refutes $k = 0$, and
   `Papers.arxiv_2211_14229.structure_of_power_two_odd` assumes `0 < k`.

7. **Base-case vs. inductive step in the external hierarchy definition**
   (`preliminary-information.tex:41-51`, Definition `\label{external}`): Running the recurrence
   $c_j^i(x, z) = c_{j-1}^{I(\dots)}(x', z')$ down to $j = 1$ with a $j = 0$ map
   $c_0 : \{0, \dots, 5\} \times B_0 \to \{0, 1, 2\}$ is inconsistent for $s = 1, d_1 = 2$ ($y = 4$),
   forcing $c_0^0(0, 0) = 2$ at $(i=0, x=0, z=0)$ and $c_0^0(0, 0) = 1$ at $(i=1, x=2, z=2)$
   (whereas `main-thm.tex:368-379` sets $c_1^i$ directly via $L_{d_1,i}^e$ or $L_{d_1,i}^o$ and runs
   the recurrence for $j \ge 2$).
   `Papers.arxiv_2211_14229.not_exhibitsExternalHierarchy_step_at_one_four` in
   [`Hierarchy.lean`](Papers/arxiv_2211_14229/Hierarchy.lean) proves the $j = 1$ impossibility, and
   `Papers.arxiv_2211_14229.ExhibitsExternalHierarchy` sets the base level directly.

8. **Agreement radius $d = 0$ edge case in the quadrant metric $\rho$**
   (`preliminary-information.tex:55-57`, Definition `\label{metric}`): On $Q = \mathbb{N} \times \{-1 - \mathbb{N}\}$,
   every point has $|n| \ge 1$, so whenever $L_1(0, -1) \ne L_2(0, -1)$ the largest $d \ge 0$ with
   agreement on $m, |n| \le d$ is $d = 0$, making $1/d$ undefined.
   `Papers.arxiv_2211_14229.agreeRadius_const_zero_one_eq_zero` and `qDist_const_zero_one_eq_one` in
   [`PadicFractal.lean`](Papers/arxiv_2211_14229/PadicFractal.lean) verify this edge case, and `qDist` defines
   `(max (agreeRadius L₁ L₂) 1 : ℝ)⁻¹` for `L₁ ≠ L₂`, agreeing with $1/d$ for all $d \ge 1$ and
   yielding a valid ultrametric space (`instMetricSpaceQLabeling`, `instIsUltrametricDistQLabeling`).

9. **Zumkeller boundary exception in part 4 of Theorem `\label{cute-thm}`**
   (`consequences.tex:9`, Theorem `\label{cute-thm}` part 4): Unlike Proposition
   `\label{consequential-properties}` (`introduction.tex:306`), part 4 of `\label{cute-thm}` omits
   the exception $x + z = 2^{k+1} - 1$ when $y \in \{2^{k+1} - 1, 2^{k+1} - 2\}$, failing at
   $(y, k, x, z) = (1, 0, 0, 1)$ and $(2, 1, 1, 2)$.
   `Papers.arxiv_2211_14229.not_cute_thm_part4_literal` and `not_mem_ulamPairSet_two_one_two` in
   [`SharpBounds.lean`](Papers/arxiv_2211_14229/SharpBounds.lean) refute the unguarded statement, and `cute_thm_part4` /
   `cute_thm` include the sharp boundary condition from Proposition `\label{consequential-properties}`.

## Build & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2211_14229'
```
