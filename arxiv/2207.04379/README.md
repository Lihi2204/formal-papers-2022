# Periodic points of a $p$-adic operator and their $p$-adic Gibbs measures (`arXiv:2207.04379v1`)

## Source & Attribution

- **Title**: *Periodic points of a $p$-adic operator and their $p$-adic Gibbs measures*
- **Author(s)**: U. A. Rozikov, I. A. Sattarov, A. M. Tukhtabaev
- **Copyright**: Copyright © 2022 U. A. Rozikov, I. A. Sattarov, A. M. Tukhtabaev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.04379 (`arXiv:2207.04379v1`); arXiv math.FA (2022-07-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `main.tex` (`arXiv:2207.04379v1`), proving every mathematical definition, lemma, theorem, and remark in the paper **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms.

Several statements in the source preprint contain algebraic typos, missing domain guards (such as the excluded pole $z = -1$ at $\theta = 0$ and the shell $|\theta + 2/27|_3 = 27$), or carry-bit/discriminant discrepancies. In those cases, the formalization states and proves the corrected sharp theorem together with compiling counterexamples over $\mathbb{Q}_2$, $\mathbb{Q}_3$, $\mathbb{Q}_5$, and the canonical Cayley tree `SimpleGraph.involutionCayleyTree (Fin 3)` (over `Group.InvolutionFreeProduct (Fin 3)`), as detailed in `## Formalization Notes` below.

## Canonical Types & External Foundations

- **Numbers and valuations**: Mathlib's $p$-adic rationals $\mathbb{Q}_p$ (`Padic`), $p$-adic integers $\mathbb{Z}_p$ (`PadicInt`), prime fields `ZMod p`, `legendreSym`, and Hensel lifting (`hensels_lemma`).
- **Base-$p$ digits**: `PaperLib.NumberTheory.Padics.LaurentDigits` (`Padic.unitPart`, `Padic.digit`), `PaperLib.NumberTheory.Padics.DigitPeriodicity` (`PadicInt.digit`, `PadicInt.digitShift`), together with `TauCeti.NumberTheory.Padics.{DyadicUnits,PadicIntegers}`.
- **Operator domain**: TauCeti's non-Archimedean sequence space $C_0(\mathbb{N}, \mathbb{Q}_p)$ (`ZeroAtInftyContinuousMap ℕ ℚ_[p]`) and unconditional summation functional `ZeroAtInftyContinuousMap.tsumCLM`.
- **Trees and countable sums**: Mathlib's `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.IsRegularOfDegree`, `SimpleGraph.LocallyFinite`, `PaperLib.Combinatorics.SimpleGraph.RootedTree` (`SimpleGraph.IsTree.treeParent`, `SimpleGraph.IsTree.children`, `SimpleGraph.IsTree.infinite_of_hasNoTerminalVertices`), `PaperLib.GroupTheory.GeometricGroupTheory.InvolutionCayleyTree` (`Group.InvolutionFreeProduct`, `Group.evenParitySubgroup`, `SimpleGraph.involutionCayleyTree`), and `Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean`.

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2207_04379.lean`](Papers/arxiv_2207_04379/) | Paper entry export | Concrete `public import` of all 14 modules |
| [`PadicPrelims.lean`](Papers/arxiv_2207_04379/PadicPrelims.lean) | §2.1–§2.2, Lemma 1 | `IsBigO`, `IsLittleO`, `unitPart`, `canonicalDigit`, `canonicalDigit_eq_padicDigit`, `exists_sq_eq_iff`, `natCard_sq_eq` |
| [`OperatorEquations.lean`](Papers/arxiv_2207_04379/OperatorEquations.lean) | §3–§3.2 (eqs. (3.1)–(3.4), Remark 1, eqs. (3.7)–(3.12)) | `hcSum`, `hcOperator`, `fixedPointEquiv`, `fixedPointSumEquivDepressedCubic`, `twoPeriodicPointEquiv`, `natCard_twoPeriodicPointSet` |
| [`OddCubicFiniteField.lean`](Papers/arxiv_2207_04379/OddCubicFiniteField.lean) | §2.3 ($p \ge 5$ recurrence, Tschirnhaus reduction, & finite-field cubics) | `cubicRecurrenceSeq`, `cubicUnitDisc`, `cubicUnitDiscMod`, `cubicEquivDepressedCubic`, `zmod_cubic_roots_classification`, `natCard_zmod_cube_eq` |
| [`OddDepressedCubic.lean`](Papers/arxiv_2207_04379/OddDepressedCubic.lean) | §2.3, Theorems 1–2 (eqs. (2.2)–(2.3)) | `exists_depressedCubic_odd_iff`, `natCard_depressedCubic_odd`, `exists_cubic_odd_iff`, `natCard_depressedCubic_five_neg_two_div_twentySeven_witness` |
| [`OddFixedPoints.lean`](Papers/arxiv_2207_04379/OddFixedPoints.lean) | §3.1, Lemma 2, Theorem 3 | `exists_hcDepressedCubic_odd_iff`, `natCard_fixedPointSet_of_five_le`, `depressedCubic_five_seventyNine_div_twentySeven_counterexample` |
| [`TriadicCylinders.lean`](Papers/arxiv_2207_04379/TriadicCylinders.lean) | §3.1 ($p = 3$ cylinders, $\Delta_{ij}$, $\Delta$) | `triadicUnitCylinder`, `triadicDelta11`–`triadicDelta23`, `triadicDelta`, `triadicCubicIntegralSolvable`, `neg_one_mem_triadicDelta11_fst` |
| [`TriadicCubic.lean`](Papers/arxiv_2207_04379/TriadicCubic.lean) | §3.1, Theorems 4–5 (eq. (3.6)) | `natCard_depressedCubic_three`, `exists_depressedCubic_three_iff`, four $p = 3$ counterexamples |
| [`TriadicFixedPoints.lean`](Papers/arxiv_2207_04379/TriadicFixedPoints.lean) | §3.1, Lemma 3, Theorem 6 | `natCard_depressedCubicSet_three`, `exists_hcDepressedCubic_three_iff`, `natCard_fixedPointSet_three`, shell-$27$ witnesses (`0`, `1`, `2`, `3`) |
| [`OddTwoPeriodic.lean`](Papers/arxiv_2207_04379/OddTwoPeriodic.lean) | §3.2, Theorem 7 (eq. (3.13)) | `twoPeriodicDiscriminant`, `exists_sq_twoPeriodicDiscriminant_odd_iff`, `natCard_twoPeriodicPointSet_of_three_le` |
| [`DyadicTwoPeriodic.lean`](Papers/arxiv_2207_04379/DyadicTwoPeriodic.lean) | §3.2, Theorem 8 (eq. (3.14)) | `exists_sq_twoPeriodicDiscriminant_two_iff`, `natCard_twoPeriodicPointSet_two`, nine $p = 2$ witnesses/counterexamples |
| [`CayleyTree.lean`](Papers/arxiv_2207_04379/CayleyTree.lean) | §4.1 Cayley tree $\Gamma^k$ & $G_{k+1}^{(2)}$ parity | `IsCayleyTree`, `cayleySphere`, `cayleyBall`, `directSuccessors`, `isCayleyTree_involutionCayleyTree`, `even_dist_involutionCayleyTree_mul_left_iff` |
| [`FiniteVolumeGibbs.lean`](Papers/arxiv_2207_04379/FiniteVolumeGibbs.lean) | §4.1 (eqs. (4.1)–(4.3)) | `IsAdmissibleConfig`, `IsPadicProbMeasure`, `finiteVolumeGibbsDist`, `tsum_finiteVolumeGibbsDist_eq_one`, `IsConsistentGibbsFamily`, `IsCompatibleBoundaryField`, `isConsistentGibbsFamily_iff_isCompatibleBoundaryField` |
| [`GibbsMeasures.lean`](Papers/arxiv_2207_04379/GibbsMeasures.lean) | §4.1, Definition 1, Theorem 9, & §4.2–§4.3 reductions | `padicGibbsDisc`, `IsPadicGibbsField`, `exists_isPadicGibbsField`, `not_exists_compatible_padicGibbsField_seq`, `not_exists_compatible_isPadicGibbsField`, `translationInvariantCompatibleEquivFixedPoint`, `twoPeriodicCompatibleEquivTwoPeriodicPoint`, `isTwoPeriodicBipartiteField_involutionCayleyTree_iff` |
| [`GibbsMeasureClassification.lean`](Papers/arxiv_2207_04379/GibbsMeasureClassification.lean) | §4.2–§4.3, Theorems 10–13 (eqs. (4.5)–(4.7)), Remarks 3–4 | `natCard_translationInvariantCompatible_of_five_le`, `natCard_translationInvariantCompatible_three`, `natCard_twoPeriodicCompatible_of_three_le`, `natCard_twoPeriodicCompatible_two`, concrete `SimpleGraph.involutionCayleyTree (Fin 3)` witnesses |

## Formalization Notes

Every mathematical discrepancy below was identified while formalizing `main.tex` (`arXiv:2207.04379v1`). Each discrepancy is backed by compiling Lean 4 counterexamples on genuine canonical objects ($\mathbb{Q}_p$, $C_0(\mathbb{N}, \mathbb{Q}_p)$, and `SimpleGraph.involutionCayleyTree (Fin 3)`) and accompanied by the sharp repaired theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Typographical exponent in the modulo-$p$ discriminant $D_0$ (§2.3 line 224, §3.1 line 289, §4.2 line 605)

- **Source text**: On lines 224, 289, and 605, the modulo-$p$ discriminant is written $D_0 = -4 a_0^3 - 27 b_0^3$.
- **Mathematical observation**: Because the unit-normalized discriminant defined on line 233 is $D = -4 (a |a|_p)^3 - 27 (b |b|_p)^2$, reducing modulo $p$ in the regime $|a|_p^3 = |b|_p^2$ (where $v_p(a)$ is even and $v_p(b)$ is divisible by $3$, so $(a |a|_p)^3 \equiv a_0^3$ and $(b |b|_p)^2 \equiv b_0^2 \pmod p$) yields $\bar{D}_0 \equiv -4 a_0^3 - 27 b_0^2 \pmod p$. With exponent $b_0^3$, the solvability criterion $D_0 u_{p-2}^2 \not\equiv 9 a_0^2 \pmod p$ in Theorem 1 and Lemma 2, as well as the single-root condition in Theorems 2, 3, and 10, fail over $\mathbb{Q}_5$.
- **Formalization repair**: `cubicUnitDiscMod` (`OddCubicFiniteField.lean`) defines $\bar{D}_0 = -4 a_0^3 - 27 b_0^2 \pmod p$, used in `exists_depressedCubic_odd_iff`, `natCard_depressedCubic_odd`, `exists_hcDepressedCubic_odd_iff`, `natCard_fixedPointSet_of_five_le`, and `natCard_translationInvariantCompatible_of_five_le`.
- **Compiling counterexamples**: At $p = 5$ with $\lambda = (79/27) e_0$ ($a = -1/3$, $b = \theta + 2/27 = 3$, so $a_0 = b_0 = 3$ and $u_3 = 3$ in $\mathbb{Z}/5\mathbb{Z}$), $(-4 a_0^3 - 27 b_0^3) u_3^2 \neq 9 a_0^2$ in $\mathbb{Z}/5\mathbb{Z}$, whereas $\bar{D}_0 u_3^2 = 9 a_0^2$, and both `fixedPointSet lam` and the set of translation-invariant compatible boundary fields on `SimpleGraph.involutionCayleyTree (Fin 3)` are empty:
  - `Papers.arxiv_2207_04379.depressedCubic_five_seventyNine_div_twentySeven_counterexample` (`OddFixedPoints.lean`)
  - `Papers.arxiv_2207_04379.involutionCayleyTree_two_five_seventyNine_div_twentySeven_counterexample` (`GibbsMeasureClassification.lean`)

### 2. Degenerate discriminant count when $D = 0$ and $|a|_p^3 = |b|_p^2$ (§2.3 Theorem 2 eq. (2.3) line 241, §3.1 Theorem 3 line 310, §4.2 Theorem 10 eq. (4.5) line 615)

- **Source text**: The branch $|a|_p^3 = |b|_p^2, D = 0$ in eq. (2.3) (Theorem 2, line 241), and $|b|_p = 1, D = 0$ in Theorem 3 (line 310) and Theorem 10 (eq. (4.5), line 615), list the root / fixed-point / TIGpGM count as $3$.
- **Mathematical observation**: Whenever $b \neq 0$ and $D = -4 a^3 - 27 b^2 = 0$ over a field of characteristic $\neq 3$, the polynomial $x^3 + a x - b$ factors as $(x - r)^2 (x + 2r)$ where $r = 3b / (2a) \neq 0$ and $r \neq -2r$. Thus there is one double root and one simple root — **two** distinct roots in $\mathbb{Q}_p$, never three. (Note also the exponent $|\theta + 2/27|_p^2 > 1$ for $|\theta + 2/27|_p > 1$ on line 309, which matches $|b|_p^2 > 1$ on line 614 and is equivalent to $|b|_p > 1$.)
- **Formalization repair**: `natCard_depressedCubic_odd`, `natCard_fixedPointSet_of_five_le`, and `natCard_translationInvariantCompatible_of_five_le` assign count `2` when $|a|_p^3 = |b|_p^2$ and $D = 0$ (additionally requiring $\theta \neq 0$ in Theorems 3 and 10 per Item 3 below).
- **Compiling witnesses**: At $p = 5$, $(a, b) = (-1/3, -2/27)$ gives $|a|_5^3 = |b|_5^2 = 1$, $D = 0$, and $2$ roots in $\mathbb{Q}_5$; correspondingly $\lambda = (-4/27) e_0$ gives $\theta = -4/27 \neq 0$, $|b|_5 = 1$, $D = 0$, and `Nat.card = 2`:
  - `Papers.arxiv_2207_04379.natCard_depressedCubic_five_neg_two_div_twentySeven_witness` (`OddDepressedCubic.lean`)
  - `Papers.arxiv_2207_04379.natCard_fixedPointSet_five_neg_four_div_twentySeven_witness` (`OddFixedPoints.lean`)
  - `Papers.arxiv_2207_04379.involutionCayleyTree_two_five_neg_four_div_twentySeven_counterexample` (`GibbsMeasureClassification.lean`)

### 3. Excluded pole $z = -1$ at $\theta = 0$ (§3.1 Theorem 3, Theorem 6; §4.2 Theorem 10, Theorem 11)

- **Source text**: Theorem 3 and Theorem 10 apply the depressed cubic root count directly at $\theta = 0$ (where $|\theta + 2/27|_p = |2/27|_p = 1$ and $D = 0$ for $p \ge 5$, predicting $3$ — or $2$ under Item 2). Similarly, Lemma 3 and Theorem 11 for $p = 3$ place $|b|_3^2 < 27$ as the small-norm regime, whereas at $\theta = 0$ one has $|b|_3 = |2/27|_3 = 27$.
- **Mathematical observation**: In §3.1 line 273, the operator fixed-point equation requires $z \neq -1$, which under $z = t - 2/3$ becomes $t \neq -1/3$ (`sub_two_div_three_eq_neg_one_iff`). For $\theta \neq 0$, $t = -1/3$ cannot solve $t^3 - t/3 = \theta + 2/27$. At $\theta = 0$, however, $t^3 - t/3 = 2/27$ has solutions $\{-1/3, 2/3\}$ (`depressedCubicSet_zero`), and the double root $t = -1/3$ maps to the excluded singularity $z = -1$. Consequently `fixedPointSet lam` consists solely of `lam` (`z = 0`), giving cardinality `1` for every prime $p \ge 2$ (`natCard_fixedPointSet_of_hcSum_eq_zero`), rather than $3$ (or $2$) for $p \ge 5$ or $0$ for $p = 3$.
- **Formalization repair**: `fixedPointSet_of_hcSum_eq_zero`, `natCard_fixedPointSet_of_hcSum_eq_zero`, and `natCard_translationInvariantCompatible_of_hcSum_eq_zero` handle $\theta = 0$ cleanly across all primes, and `natCard_fixedPointSet_of_five_le`, `natCard_fixedPointSet_three`, `natCard_translationInvariantCompatible_of_five_le`, and `natCard_translationInvariantCompatible_three` incorporate the $\theta = 0$ branch explicitly.
- **Compiling witnesses**:
  - `Papers.arxiv_2207_04379.natCard_fixedPointSet_five_zero_witness` (`OddFixedPoints.lean`)
  - `Papers.arxiv_2207_04379.involutionCayleyTree_two_five_zero_witness` (`GibbsMeasureClassification.lean`)
  - `Papers.arxiv_2207_04379.involutionCayleyTree_two_zero_witness` (`GibbsMeasures.lean`, for every prime $p$)

### 4. Subcritical $p = 3$ cubic solvability and root count (§3.1 Theorem 4 lines 335–345, Theorem 5 eq. (3.6) lines 347–361)

- **Source text**: Citing [SM2015], Case 3(i) of Theorem 4 and line 355 of Theorem 5 (eq. (3.6)) state that for $|a|_3^3 < |b|_3^2$, $3 \mid \mathrm{ord}_3 b$, and $|a/3|_3^3 = |b|_3^2$, the cubic $x^3 + a x = b$ has a solution in $\mathbb{Q}_3$ — and in fact a unique solution $N_2 = 1$ — if and only if $(a^*, b^*) \in \mathbb{Z}_3^*[1 \mid 1, 1] \cup \mathbb{Z}_3^*[1 \mid 2, 1] \cup \Delta$.
- **Mathematical observation**: While the $a_0 = 1$ clause ($u_b \in \mathbb{Z}_3^*[1, 1] \cup \mathbb{Z}_3^*[2, 1]$) is exact (`natCard_depressedCubic_three_of_div_three_cube_eq_sq_digit_one`), when $a_0 = 2$ (i.e. $a^* \in \mathbb{Z}_3^*[2]$) the cylinder condition $(a^*, b^*) \in \Delta$ is neither necessary nor sufficient for solvability, and does not force $N_2 = 1$. Writing $u_a = -1 + 3 \alpha$ and $u_b = s + 3 \beta$ with $s = \pm 1$, solvability requires the $3$-adic congruence $|s u_b - 3 u_a - 1|_3 \le 1/27$ (`triadicSubcriticalCongruent`), upon which the solutions correspond bijectively to roots of an auxiliary integral cubic $w^2 (w + 1) = R$ governed by `triadicCubicIntegralCard (triadicSubcriticalReducedRHS a b)`, which takes values in $\{0, 1, 2, 3\}$.
- **Formalization repair**: `exists_depressedCubic_three_iff` and `natCard_depressedCubic_three` (`TriadicCubic.lean`) state and prove the complete necessary and sufficient criterion and exact root count across all $3$-adic regimes.
- **Compiling counterexamples** (`TriadicCubic.lean`):
  - `(a, b) = (6, 19)` lies in $\Delta_{21} \subseteq \Delta$, fails `triadicSubcriticalCongruent`, and has `0` roots (`Papers.arxiv_2207_04379.depressedCubic_three_six_nineteen_counterexample`);
  - `(a, b) = (-1/3, -2/27)` lies in $\Delta_{11} \subseteq \Delta$ and has `2` roots $1/3, -2/3$ (`Papers.arxiv_2207_04379.depressedCubic_three_neg_one_third_neg_two_twentySeventh_counterexample`);
  - `(a, b) = (-1/3, 241/27)` lies in $\Delta_{11} \subseteq \Delta$ and has `3` roots (`Papers.arxiv_2207_04379.depressedCubic_three_neg_one_third_twoFortyOne_twentySeventh_counterexample`);
  - `(a, b) = (-1/3, 29/27)` has $u_a \notin \mathbb{Z}_3^*[1]$ and $(u_a, u_b) \notin \Delta$, yet has `1` root (`Papers.arxiv_2207_04379.depressedCubic_three_neg_one_third_twentyNine_twentySeventh_counterexample`).

### 5. The shell $|\theta + 2/27|_3 = 27$ for $p = 3$ fixed points and TIGpGMs (§3.1 Lemma 3 lines 368–381, Theorem 6 lines 383–394; §4.2 Theorem 11 lines 631–642)

- **Source text**: Line 379 argues that for $a = -1/3$ ($a^* \in \mathbb{Z}_3^*[2, 2, 2, \dots]$), $(a^*, b^*)$ cannot lie in $\mathbb{Z}_3^*[1 \mid 1, 1] \cup \mathbb{Z}_3^*[1 \mid 2, 1] \cup \Delta$, and concludes in Lemma 3, Theorem 6, and Theorem 11 that fixed points and TIGpGMs at $p = 3$ exist only on $|\theta + 2/27|_3^2 < 27$ or $|\theta + 2/27|_3 > 27$ (with $3 \mid \mathrm{ord}_3 b, b^* \in \mathbb{Z}_3^*[1, 0] \cup \mathbb{Z}_3^*[2, 2]$) and are always unique when they exist.
- **Mathematical observation**: In fact $-1 \in \mathbb{Z}_3^*[2, 2, 2]$ belongs to the first factor of $\Delta_{11} \subseteq \Delta$ (`neg_one_mem_triadicDelta11_fst`), and along the missing shell $|\theta + 2/27|_3 = 27$ (with $\theta \neq 0$), fixed points and TIGpGMs can exist and have cardinality `0`, `1`, `2`, or `3` depending on `triadicUnitCylinder [1, 2, 2]` / `[2, 0, 0]` and `triadicCubicIntegralCard`. Thus Lemma 3 / Theorem 11(1) omits valid shell-$27$ parameters, and unconditional uniqueness (Theorem 6 / Theorem 11(2)) fails on $|\theta + 2/27|_3 = 27$. Uniqueness does hold on the two outer shells (and at $\theta = 0$).
- **Formalization repair**: `exists_hcDepressedCubic_three_iff`, `natCard_fixedPointSet_three`, and `natCard_translationInvariantCompatible_three` give the unconditional shell-by-shell classification, while `natCard_fixedPointSet_three_of_norm_sq_lt_twentySeven`, `natCard_fixedPointSet_three_of_twentySeven_lt_norm`, `natCard_translationInvariantCompatible_three_of_norm_sq_lt_twentySeven`, and `natCard_translationInvariantCompatible_three_of_twentySeven_lt_norm` prove the exact uniqueness theorems on the outer shells.
- **Compiling witnesses** (`TriadicFixedPoints.lean`, `GibbsMeasureClassification.lean`), all on $|\theta + 2/27|_3 = 27$:
  - $\theta = 23/27$: `0` solutions (`Papers.arxiv_2207_04379.natCard_fixedPointSet_three_twentyThree_div_twentySeven_witness`, `Papers.arxiv_2207_04379.involutionCayleyTree_two_three_twentyThree_div_twentySeven_witness`);
  - $\theta = 50/27$: `1` solution (`Papers.arxiv_2207_04379.natCard_fixedPointSet_three_fifty_div_twentySeven_counterexample`, `Papers.arxiv_2207_04379.involutionCayleyTree_two_three_fifty_div_twentySeven_counterexample`);
  - $\theta = -4/27$: `2` solutions (`Papers.arxiv_2207_04379.natCard_fixedPointSet_three_neg_four_div_twentySeven_counterexample`, `Papers.arxiv_2207_04379.involutionCayleyTree_two_three_neg_four_div_twentySeven_counterexample`, disproving uniqueness);
  - $\theta = 239/27$: `3` solutions (`Papers.arxiv_2207_04379.natCard_fixedPointSet_three_twoThirtyNine_div_twentySeven_witness`, `Papers.arxiv_2207_04379.involutionCayleyTree_two_three_twoThirtyNine_div_twentySeven_witness`, disproving uniqueness).

### 6. Omitted $|\theta - 4|_p < 1$ guard in the two-periodic odd-prime classification (§3.2 Theorem 7 eq. (3.13) lines 451–452, §4.3 Theorem 12 eq. (4.6) lines 656–657)

- **Source text**: In eq. (3.13) (Theorem 7, lines 451–452) and eq. (4.6) (Theorem 12, lines 656–657), the last two branches for odd $p \ge 3$ write only $|\theta|_p = 1$ together with parity and Legendre-symbol conditions on $\theta - 4$, omitting the guard $|\theta - 4|_p < 1$ ($\theta_0 \equiv 4 \pmod p$) used on line 468 of the proof. Additionally, line 463 prints $\gamma(\theta) < 0$ in place of $\gamma(\theta) = 0$ inside the $|\theta|_p = 1$ case.
- **Mathematical observation**: Without the guard $|\theta - 4|_p < 1$, lines 451–452 overlap and contradict lines 449–450 when $|\theta|_p = |\theta - 4|_p = 1$. Moreover, using the $p$-adic norm guard $|\theta - 4|_p < 1$ (rather than $\theta_0 = 4$) uniformly covers $p = 3$, where $4 \equiv 1 \pmod 3$ gives $\theta_0 = 1$.
- **Formalization repair**: `exists_sq_twoPeriodicDiscriminant_odd_iff`, `natCard_twoPeriodicPointSet_of_three_le`, and `natCard_twoPeriodicCompatible_of_three_le` enforce `‖hcSum lam - 4‖ < 1` on the $(\theta - 4)$ branches (documented also in `natCard_twoPeriodicPointSet_of_three_le_of_norm_sub_four_lt_one_eq_{two,zero}` and their Cayley-tree counterparts).
- **Compiling counterexamples and witness** (`OddTwoPeriodic.lean`, `GibbsMeasureClassification.lean`):
  - $p = 5, \theta = 3$: $|\theta|_5 = 1$, $2 \mid v_5(\theta - 4)$, $\left(\frac{(\theta - 4)_0}{5}\right) = 1$, yet $|\theta - 4|_5 = 1$ and `Nat.card = 0` (`Papers.arxiv_2207_04379.natCard_twoPeriodicPointSet_five_three_counterexample`, `Papers.arxiv_2207_04379.involutionCayleyTree_two_five_three_counterexample`);
  - $p = 5, \theta = 2$: $|\theta|_5 = 1$, $\left(\frac{(\theta - 4)_0}{5}\right) = -1$, yet $|\theta - 4|_5 = 1$ and `Nat.card = 2` (`Papers.arxiv_2207_04379.natCard_twoPeriodicPointSet_five_two_counterexample`, `Papers.arxiv_2207_04379.involutionCayleyTree_two_five_two_counterexample`);
  - $p = 3, \theta = 13$: positive witness under $|\theta - 4|_3 < 1$ with $\theta_0 = 1$ and `Nat.card = 2` (`Papers.arxiv_2207_04379.natCard_twoPeriodicPointSet_three_thirteen_witness`, `Papers.arxiv_2207_04379.involutionCayleyTree_two_three_thirteen_witness`).

### 7. Binary carry terms in the dyadic ($p = 2$) two-periodic discriminant (§3.2 Theorem 8 eq. (3.14) lines 476–488, §4.3 Theorem 13 eq. (4.7) lines 667–678)

- **Source text**: Theorem 8 (§3.2, eq. (3.14)) and Theorem 13 (§4.3, eq. (4.7)) — which share a duplicated internal LaTeX label in `main.tex` — classify $2$-periodic points and $G_2^{(2)}$-periodic GpGMs at $p = 2$ by expanding $D(\theta) = \theta^2 - 4\theta$ in powers of $2$ and applying Lemma 1.
- **Mathematical observation**: In $\mathbb{Z}_2$, the additive inverse $-1 = 1 + 2 + 4 + 8 + \cdots$ complements higher binary digits, and for $|\theta|_2 = 1$ one has $\theta^2 = 1 + 2^3(\theta_1 + \theta_2) + o[8]$ and $\theta^2 - 4\theta \equiv 1 - 4(1) = -3 \equiv 5 \pmod 8$, leaving the $2^2$ bit equal to $1 \pmod 8$ independently of $\theta_2$. Together with carry bits in the remaining shells, five shells of eqs. (3.14) and (4.7) differ from the printed tables (assuming $\theta \notin \{0, 4\}$, where the count is $0$):
  1. $|\theta|_2 = 1$: $D(\theta) = \theta^2 - 4\theta \equiv 5 \pmod 8$, so $(D(\theta)^*)_2 = 1$ and there are unconditionally `0` $2$-periodic points/GpGMs (never `2` when $\theta_2 = 1$).
  2. $|\theta|_2 = 1/2$: $D(\theta) = 4(-2\theta^* + (\theta^*)^2)$ satisfies $(D(\theta)^*)_1 = 1$ in both $\theta_1$ cases ($(D(\theta)^*) \equiv 7 \pmod 8$ when $\theta_1 = 0$, and $(D(\theta)^*) \equiv 3 \pmod 8$ when $\theta_1 = 1$), so the count is unconditionally `0` (never `2` when $\theta_1 = 0$).
  3. $|\theta|_2 = 1/4$ ($\theta \neq 4$): the quadratic $D(\theta)/16 = (\theta^*)^2 - \theta^*$ is square iff either $(\theta_1, \theta_2, \theta_3, \theta_4) = (0, 1, 0, 1)$ (rather than $(0, 1, 1, 0)$) or $\theta_1 = \theta_2 = 0$ with $2 \mid v_2(\theta - 4)$ and $(\theta - 4)_1 = (\theta - 4)_2 = 0$.
  4. $|\theta|_2 = 1/16$: $4(\theta^*)^2 - \theta^* \equiv 3 - 2\theta_1 - 4\theta_2 \equiv 1 \pmod 8$ requires $(\theta_1, \theta_2) = (1, 0)$ rather than $(0, 1)$.
  5. $0 < |\theta|_2 \le 1/32$: $-1 - 2\theta_1 - 4\theta_2 \equiv 1 \pmod 8$ requires $2 \mid v_2(\theta)$ and $\theta_1 = \theta_2 = 1$ rather than $\theta_1 = \theta_2 = 0$.
- **Formalization repair**: `exists_sq_twoPeriodicDiscriminant_two_iff`, `natCard_twoPeriodicPointSet_two`, `natCard_twoPeriodicCompatible_two`, and all shell theorems in `DyadicTwoPeriodic.lean` and `GibbsMeasureClassification.lean` establish the corrected $p = 2$ classification.
- **Compiling witnesses and counterexamples** (in both `DyadicTwoPeriodic.lean` and `GibbsMeasureClassification.lean`):
  - $\theta = 5$ ($|\theta|_2 = 1, \theta_2 = 1$, count `0`): `natCard_twoPeriodicPointSet_two_five_counterexample`, `involutionCayleyTree_two_two_five_counterexample`;
  - $\theta = 2$ ($|\theta|_2 = 1/2, \theta_1 = 0$, count `0`): `natCard_twoPeriodicPointSet_two_two_counterexample`, `involutionCayleyTree_two_two_two_counterexample`;
  - $\theta = 52$ ($|\theta|_2 = 1/4, (0,1,1,0)$, count `0`): `natCard_twoPeriodicPointSet_two_fiftyTwo_counterexample`, `involutionCayleyTree_two_two_fiftyTwo_counterexample`;
  - $\theta = 84$ ($|\theta|_2 = 1/4, (0,1,0,1)$, count `2`): `natCard_twoPeriodicPointSet_two_eightyFour_witness`, `involutionCayleyTree_two_two_eightyFour_witness`;
  - $\theta = 68$ ($|\theta|_2 = 1/4, \theta_1 = \theta_2 = 0$, count `2`): `natCard_twoPeriodicPointSet_two_sixtyEight_witness`, `involutionCayleyTree_two_two_sixtyEight_witness`;
  - $\theta = 80$ ($|\theta|_2 = 1/16, (0,1)$, count `0`): `natCard_twoPeriodicPointSet_two_eighty_counterexample`, `involutionCayleyTree_two_two_eighty_counterexample`;
  - $\theta = 48$ ($|\theta|_2 = 1/16, (1,0)$, count `2`): `natCard_twoPeriodicPointSet_two_fortyEight_counterexample`, `involutionCayleyTree_two_two_fortyEight_counterexample`;
  - $\theta = 64$ ($0 < |\theta|_2 \le 1/32, (0,0)$, count `0`): `natCard_twoPeriodicPointSet_two_sixtyFour_counterexample`, `involutionCayleyTree_two_two_sixtyFour_counterexample`;
  - $\theta = 448$ ($0 < |\theta|_2 \le 1/32, (1,1)$, count `2`): `natCard_twoPeriodicPointSet_two_fourFortyEight_counterexample`, `involutionCayleyTree_two_two_fourFortyEight_counterexample`.

### 8. Notational notes in §4

- On line 532, the activity sequence is printed as $\lambda : \mathbb{N}_0 \mapsto \mathbb{N}_0$, whereas the finite-volume formula (4.1) and compatibility reduction (4.4) (line 595) treat $\lambda = \{\lambda_n\} \in c_0$ valued in $\mathbb{Q}_p$; in eq. (4.4), the index set is written $\mathbb{N}$ after shifting the spin labels from $\mathbb{N}_0$.
- In eq. (4.1) (line 539), dividing by the partition function $Z_n$ implicitly requires $Z_n \neq 0$; `tsum_finiteVolumeGibbsDist_eq_one` states $Z_n \neq 0$ explicitly.
- In Remark 4 (line 683), the conclusion that there are `0` or `2` two-periodic GpGMs holds for every prime $p \ge 2$ (`natCard_twoPeriodicCompatible_of_three_le_eq_zero_or_two` and `natCard_twoPeriodicCompatible_two_eq_zero_or_two`).

## Verification Summary

All 15 Lean files are verified under `Papers.arxiv_2207_04379` using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, warnings, or linter errors.
