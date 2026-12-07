# `arxiv-2204.05722`: A Simplified Algorithm for the Topological Entropy of Multimodal Maps

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A simplified algorithm for the topological entropy of multimodal maps*
- **Author(s)**: José M. Amigó, Angel Giménez
- **Copyright**: Copyright © 2022 José M. Amigó, Angel Giménez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.05722 (`arXiv:2204.05722v1`); DOI: https://doi.org/10.3390/e16020627; arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, theorems, constructive extension, algorithm, and test-map families of José M. Amigó and Angel Giménez, *"A simplified algorithm for the topological entropy of multimodal maps"*, `arXiv:2204.05722v1` (DOI: `10.3390/e16020627`), together with the supporting Misiurewicz–Szlenk and piecewise-affine interval entropy theorems in `PaperLib/Dynamics/TopologicalEntropy/LapEntropy.lean`.

All Lean 4 proofs across both `Papers/arxiv_2204_05722/` and `PaperLib/Dynamics/TopologicalEntropy/LapEntropy.lean` are verified with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only.

### Scope and Verified Discrepancies

- **Both positive and negative shapes**: The paper works mostly in positive shape (`f` increasing on the first lap) while stating the analogous negative-shape transition rules `(transition2)` and boundary conditions `(boundary2)`. All core definitions and theorems in `Papers.arxiv_2204_05722` are parameterized by `posShape : Bool` and verified for both shapes.
- **Verified mathematical errata and repairs**: Six mathematical discrepancies (plus the `(halt)` display typo) found in `arXiv:2204.05722v1` are formalized with explicit counterexamples and repaired downstream theorems (details in [Formalization Notes](#formalization-notes)):
  1. Unanchored Theorem 4 (`SIMPLIFIEDALGOarXiv2022.tex:587`) is refuted by `ce2Map` (`refute_unanchored_theorem4`) and proved sharply under boundary anchoring (`theorem4_of_isBoundaryAnchored`), positive entropy (`theorem4_of_pos_entropy`), or via `extMap` (`theorem4_via_extMap`).
  2. The Appendix fixed-point nonwandering decomposition $\Omega(F) = \Omega(f) \cup C$ (`SIMPLIFIEDALGOarXiv2022.tex:1210-1212`) is refuted by `ce1Map` / `ce1Ext` (`refute_appendix_nonwandering_decomp`); Theorem 3 itself (`theorem3`) is proved directly via iterate lap-number sandwiching (`lapNumber_le_lapNumber_extMap`, `lapNumber_extMap_le`) and Misiurewicz–Szlenk.
  3. Keeping $b' = b$ in the Appendix extension (`SIMPLIFIEDALGOarXiv2022.tex:1199-1200`) when $f(a) \neq a$, $f(b) = a$, and $l$ is odd fails boundary anchoring (`refute_appendix_unextended_right_endpoint`), repaired unconditionally on $[a - 1, b + 1]$ by `extMap`.
  4. The literal single-index and nonzero-derivative clauses of $s_\nu^i$ (`SIMPLIFIEDALGOarXiv2022.tex:436-439`) are refuted by `refute_literal_transversal_single_index` and `refute_literal_transversal_deriv`; `transversalPts` enforces pre-critical exclusion across all critical lines without requiring nonzero derivative.
  5. The unguarded Section 6.1 Gaussian self-map claim (`SIMPLIFIEDALGOarXiv2022.tex:766-771`) fails at $\alpha = 4, \beta = -3/4$ (`refute_gaussianUnimodal_mapsTo`); `gaussianUnimodal_isMultimodal` adds the sharp self-map bound (automatic for $-1/2 \le \beta$ via `gaussianUnimodal_half_isMultimodal`).
  6. The unguarded Section 6.3 quartic ordering and 3-modality claims (`SIMPLIFIEDALGOarXiv2022.tex:915-929`) fail outside $(24 - \sqrt{2}) v_2 < (16 + 4\sqrt{2}) v_3$ (`refute_quarticTrimodal_ordering`, `refute_quarticTrimodal_degenerate`) and hold sharply on that locus (`quarticTrimodal_isMultimodal`).
  - Additionally, the `(halt)` Eq. `(21)` display typo (`SIMPLIFIEDALGOarXiv2022.tex:659`) is documented with `refute_literal_halt_eq`, while `algoRun` implements the intended `(A4)` comparison (`algoRun_eq_some_iff`, `algoRun_correct`, `algoRun_correct_of_isMultimodal`).
- **Section 6 domain notes and empirical outputs**: In `ExamplesBase.lean` and `Examples.lean`, every test-map family from Sections 6.1–6.4 is formalized (`gaussianUnimodal`, `cubicBimodal`, `quarticTrimodal`, `fourModalEx`, `fiveModalEx`), proving exact topological entropy $\log(3/2)$ for the Section 6.4 constant-slope 4-modal and 5-modal maps. Empirical Python timing tables (Tables 1–5), bifurcation/level-set plots (Figs. 1–6), and Remark R1's empirical precision comments are numerical simulation benchmarks rather than formal theorem statements.

## Module Map

| Module | Contents & Paper Correspondence |
| :--- | :--- |
| `PaperLib/Dynamics/TopologicalEntropy/LapEntropy.lean` | Misiurewicz–Szlenk theorem (`Dynamics.coverEntropy_Icc_eq_lapGrowthRate`, `Dynamics.tendsto_log_lapNumber_div_coverEntropy`) and constant-slope piecewise affine entropy (`Dynamics.coverEntropy_Icc_eq_log_abs_slope_of_piecewiseAffine`, Eq. `(1)` and §6.4). |
| `Papers/arxiv_2204_05722/Defs.lean` | $l$-modal interval maps (`IsMultimodal`), breakpoints (`bp`), lap intervals (`lapInterval`), itineraries, kneading sequences, Definition 1 (`minMaxSeq`), bad symbols (`badSyms`), `transversalCount` ($s_\nu^i$), `badIndexSet` ($K_\nu^i$), `badContribution` ($S_\nu^i$), and `IsBoundaryAnchored` (`(boundary)`, `(boundary2)`). |
| `Papers/arxiv_2204_05722/MinMaxBase.lean` | Theorem 1 (both shapes), transition rules `(transition)`/`(transition2)`, initial symbols `(initial)`, and recursive equivalence (`minMaxSeq_eq_minMaxRecSym`). |
| `Papers/arxiv_2204_05722/MinMax.lean` | Pre-critical points `critPts`, disjoint `transversalPts` decomposition, inductive strict-lap subdivisions of $f^n$, `lapNumber_iterate_eq_one_add_ncard_critPts`, and `transversalPts_isLocalExtr`. |
| `Papers/arxiv_2204_05722/LapCountingBase.lean` | Lap-number recursion `(ln-main)` and intrinsic binary boundary defects (`leftBoundaryDefect`, `rightBoundaryDefect`, vanishing under boundary anchoring). |
| `Papers/arxiv_2204_05722/LapCounting.lean` | General unanchored identity `(sinu2)`, summed unanchored bounds, and Theorem 2 `(sinu)`, `(account)`, `(account3)`. |
| `Papers/arxiv_2204_05722/BoundaryExtensionBase.lean` | Appendix `(fact1)` and `(fact2)`, constructive extension `extMap` on $[a - 1, b + 1]$, itinerary/kneading preservation (`itinerary_extMap_eq`, `kneadingSeq_extMap_eq`), and counterexample `ce1Map`/`ce1Ext` (`refute_appendix_nonwandering_decomp`). |
| `Papers/arxiv_2204_05722/BoundaryExtension.lean` | Iterate lap-number sandwiching for `extMap`, direct proof of Theorem 3 (`theorem3`), and `refute_appendix_unextended_right_endpoint`. |
| `Papers/arxiv_2204_05722/AlgorithmBase.lean` | Theorem 4 counterexample `ce2Map` (`refute_unanchored_theorem4`), sharp Theorem 4 (`theorem4_of_isBoundaryAnchored`, `theorem4_of_pos_entropy`, `theorem4_via_extMap`), and Remark R2 (`remark_R2_lapNumber_upper`, `remark_R2_lapNumber_upper_sum`, `remark_R2_lapNumber_upper_of_isBoundaryAnchored`). |
| `Papers/arxiv_2204_05722/Algorithm.lean` | Section 5 algorithm `(A1)-(A5)` (`AlgoLoopState`, `algoInit`, `algoStep`, `algoState`, `algoState_correct`, `algoState_correct_of_isMultimodal`, `algoEstimate`, `algoRun`, `algoRun_eq_some_iff`, `algoRun_eq_none_iff`, `algoRun_correct`, `algoRun_correct_of_isMultimodal`, `algoEstimate_tendsto_coverEntropy`, `algoEstimate_tendsto_coverEntropy_logb`, `algoEstimate_ge_coverEntropy`, `refute_literal_halt_eq`) and bit-vs-nat exit-loop theorems (`exit_loop_bit_ge_nat_raw`, `exit_loop_bit_ge_nat`, `algoRun_exit_bit_ge_nat`, `algoRun_exit_bit_ge_nat_of_isMultimodal`, `algoRun_exit_bit_ge_nat_of_isBoundaryAnchored`). |
| `Papers/arxiv_2204_05722/ExamplesBase.lean` | Section 6.1–6.3 test-map families (`gaussianUnimodal`, `cubicBimodal`, `quarticTrimodal`) and domain/ordering counterexamples (`refute_gaussianUnimodal_mapsTo`, `refute_quarticTrimodal_ordering`, `refute_quarticTrimodal_degenerate`). |
| `Papers/arxiv_2204_05722/Examples.lean` | Section 6.4 constant-slope piecewise linear maps (`fourModalEx`, `fiveModalEx`) with exact $\log(3/2)$ entropy, plus Section 3 $s_\nu^i$ counterexamples (`refute_literal_transversal_single_index`, `refute_literal_transversal_deriv`). |

## Formalization Notes

This document records verified mathematical discrepancies and typographical slips encountered while formalizing José M. Amigó and Angel Giménez, *"A simplified algorithm for the topological entropy of multimodal maps"*, `arXiv:2204.05722v1` (DOI: `10.3390/e16020627`). Every counterexample and repaired theorem below is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers.arxiv_2204_05722`.

### Mathematical Discrepancies (Repaired)

1. **Theorem 4 unanchored entropy formula (`SIMPLIFIEDALGOarXiv2022.tex:585-592`, `arXiv:2204.05722v1`)**
   - **Compiled claim**: Equation `(efficient)` (`SIMPLIFIEDALGOarXiv2022.tex:587`) asserts that for every multimodal self-map $f \in \mathcal{M}_l$,
     $$h(f) = \lim_{\nu \to \infty} \frac{1}{\nu} \log \frac{s_\nu + S_\nu}{l}.$$
   - **Counterexample**: Consider the unanchored continuous unimodal map `Papers.arxiv_2204_05722.ce2Map` on $[0, 1]$,
     $$f(x) = \frac{3}{4} - \frac{1}{8}|2x - 1|, \quad c_0 = \frac{1}{2}.$$
     It satisfies `IsMultimodal ce2Map 0 1 1 (fun _ ↦ 1/2) true` (`ce2Map_isMultimodal`), fails boundary anchoring (`ce2Map_not_isBoundaryAnchored`), and has zero topological entropy (`ce2Map_coverEntropy`). Since $f([0, 1]) = [5/8, 3/4]$ lies strictly above $c_0 = 1/2$, we prove in `Papers.arxiv_2204_05722.refute_unanchored_theorem4` that for every $m \in \mathbb{N}$,
     $$s_{2m+1} = 0 \quad \text{and} \quad S_{2m+1} = 0.$$
     Consequently $\frac{s_\nu + S_\nu}{l} = 0$ at every odd iterate $\nu = 2m + 1$, so $\log\frac{s_\nu + S_\nu}{l}$ is undefined ($-\infty$ in `EReal`) infinitely often and cannot converge in $\mathbb{R}$ or `EReal` on the literal domain $(0, \infty)$.
   - **Repair**: Sharp Theorem 4 is formalized in three forms covering all intended uses:
     - `Papers.arxiv_2204_05722.theorem4_of_isBoundaryAnchored`: holds with strict positivity $s_\nu + S_\nu > 0$ for all $\nu \ge 1$ whenever $f$ is boundary-anchored (`IsBoundaryAnchored f a b`).
     - `Papers.arxiv_2204_05722.theorem4_of_pos_entropy`: holds without boundary anchoring whenever $h_{\mathrm{top}}(f; [a, b]) > 0$ (via the unanchored `(sinu2)` squeeze `sumTransversal_add_sumBadContribution_bounds` and $\ell_\nu \to \infty$).
     - `Papers.arxiv_2204_05722.theorem4_via_extMap`: holds unconditionally for every $f \in \mathcal{M}_l$ upon passing to its constructive boundary-anchored extension `extMap f a b l posShape`.

2. **Appendix fixed-point nonwandering decomposition (`SIMPLIFIEDALGOarXiv2022.tex:1210-1212`, `arXiv:2204.05722v1`)**
   - **Compiled claim**: In the Appendix proof of Theorem 3, the text asserts that for the boundary-anchored extension $F$ on $J \supset I$, $\Omega(F) = \Omega(f) \cup C$ where $C$ is a closed $F$-invariant set containing only fixed points of $F$.
   - **Counterexample**: For the continuous unimodal self-map `Papers.arxiv_2204_05722.ce1Map` on $[0, 1]$ (`ce1Map_isMultimodal`, piecewise linear through $(0, 1/4) \to (1/10, 1) \to (1/4, 1/2) \to (1/2, 1/4) \to (1, 0)$) and its boundary-anchored extension `Papers.arxiv_2204_05722.ce1Ext` on $[-1, 2]$ (`ce1Ext_isMultimodal`, `ce1Ext_isBoundaryAnchored`), the point $0$ is wandering for `ce1Map|_{[0,1]}` (`zero_notMem_nonwanderingSet_ce1Map`, since $[0, 1/30)$ maps into the invariant interval $[1/4, 1/2]$), yet $0$ lies in the nonwandering set of `ce1Ext|_{[-1,2]}` (`zero_mem_nonwanderingSet_ce1Ext`, via backward preimages tending to $0$ from $(-1, 0)$) while `ce1Ext 0 = 1/4 ≠ 0` (`ce1Ext_zero_ne_zero`). Thus no set $C$ of fixed points satisfies $\Omega(F) = \iota(\Omega(f)) \cup C$ (`Papers.arxiv_2204_05722.refute_appendix_nonwandering_decomp`).
   - **Repair**: Theorem 3 itself remains true and is proved directly in `Papers.arxiv_2204_05722.theorem3` by bounding the iterate lap numbers of `extMap f a b l posShape` (`lapNumber_le_lapNumber_extMap`, `lapNumber_extMap_le`) and applying the Misiurewicz–Szlenk theorem (`Dynamics.coverEntropy_Icc_eq_lapGrowthRate`).

3. **Appendix extension endpoint instruction $b' = b$ (`SIMPLIFIEDALGOarXiv2022.tex:1199-1200`, `arXiv:2204.05722v1`)**
   - **Compiled claim**: In constructing $J = [a', b'] \supset I = [a, b]$ in the positive-shape Appendix proof of Theorem 3, the text writes: *"If $f(a) = a$, choose $a' = a$; if $f(b) = a$ ($l$ odd) or $f(b) = b$ ($l$ even), choose $b' = b$."*
   - **Counterexample**: When $f(a) \neq a$, $f(b) = a$, and $l$ is odd (for instance `ce1Map`, where $l = 1$, $f(0) = 1/4 \neq 0$, and $f(1) = 0$), keeping $b' = b$ while extending $a' < a$ gives $F(b') = f(b) = a \notin \{a', b'\}$, so $F$ is not boundary-anchored on $[a', b']$. In `Papers.arxiv_2204_05722.refute_appendix_unextended_right_endpoint`, we prove that for every $a' \le 0$, no extension $F$ agreeing with `ce1Map` on $[0, 1]$ satisfies `IsBoundaryAnchored F a' 1`.
   - **Repair**: `Papers.arxiv_2204_05722.extMap` unconditionally extends to $[a - 1, b + 1]$ on both sides, guaranteeing `extMap_isBoundaryAnchored`, `extMap_isMultimodal`, and `theorem3` without endpoint collisions.

4. **Literal transversal-crossing count $s_\nu^i$ clauses (`SIMPLIFIEDALGOarXiv2022.tex:436-439`, `arXiv:2204.05722v1`)**
   - **Compiled claim**: Lines 436–439 define $s_\nu^i$ as the number of transversal intersections of $y = f^\nu(x)$ with $y = c_i$ on $(a, b)$ requiring $f^\mu(x) \neq c_i$ for all $\mu < \nu$ (only the single critical index $i$) and $(f^\nu)'(x) \neq 0$.
   - **Counterexamples**:
     - Single-index pre-critical exclusion (`Papers.arxiv_2204_05722.refute_literal_transversal_single_index`): For the smooth 2-modal map `f = cubicBimodal (3 / 4) (1 / 4)` on $[0, 1]$ with $c_0 = 1/4, c_1 = 3/4$, we have $f(c_0) = c_1$ and $f(c_1) = c_0$. Checking only $\forall \mu < \nu,\ f^\mu(x) \neq c_i$ retains $x = 1/4$ (for $i = 1$) and $x = 3/4$ (for $i = 0$) at $\nu = 1$, giving $1 + s_0 + s_1^{\mathrm{single}} = 5 \neq 3 = \ell_2$, whereas excluding prior hits across all critical lines $c_k$ (`transversalPts`) gives $s_1 = 0$ and $\ell_2 = 1 + s_0 + s_1 = 3$.
     - Nonzero-derivative requirement (`Papers.arxiv_2204_05722.refute_literal_transversal_deriv`): On $[0, 1]$ with $c_0 = 3/4$, the $C^\infty$ 1-modal map $f(x) = 3/4 + 2(x - 1/2)^3 - 6(x - 1/2)^4$ has a horizontal inflection at $x = 1/2$ with $f(1/2) = c_0$ and $f'(1/2) = 0$. The point $1/2$ is a genuine transversal crossing (`transversalPts f 0 1 c 0 1 = {1/2, 5/6}` and $\ell_2 = 4$), whereas imposing $(f^\nu)'(x) \neq 0$ retains only `{5 / 6}` and yields $1 + s_0 + s_1^{\mathrm{deriv}} = 3 < 4$.
   - **Repair**: `Papers.arxiv_2204_05722.transversalPts` excludes prior hits across all critical lines ($\forall \mu < \nu, \forall k,\ f^\mu(x) \neq c_k$) without requiring differentiability or nonzero derivative, restoring the exact inductive lap decomposition (`lapNumber_iterate_eq_one_add_ncard_critPts`, `lapNumber_iterate_eq`).

5. **Section 6.1 Gaussian self-map condition (`SIMPLIFIEDALGOarXiv2022.tex:766-771`, `arXiv:2204.05722v1`)**
   - **Compiled claim**: Section 6.1 defines $f_{\alpha,\beta}(x) = e^{-\alpha^2 x^2} + \beta$ on $[-(1 + \beta), 1 + \beta]$ for $\alpha > 0$ and $-1 < \beta \le 0$ without an additional self-map inequality.
   - **Counterexample**: At $\alpha = 4 > 0$ and $\beta = -3/4 \in (-1, 0]$, we prove in `Papers.arxiv_2204_05722.refute_gaussianUnimodal_mapsTo` that `gaussianUnimodal 4 (-3 / 4) (1 + (-3 / 4)) = exp(-1) - 3/4 < -1/4 = -(1 + (-3 / 4))`, so $f_{4, -3/4}$ does not map $[-(1 + \beta), 1 + \beta]$ into itself and satisfies neither `IsMultimodal` nor `IsMultimodalMap`.
   - **Repair**: `Papers.arxiv_2204_05722.gaussianUnimodal_isMultimodal` adds the sharp lower bound $-(1 + \beta) \le e^{-\alpha^2 (1 + \beta)^2} + \beta$, and `Papers.arxiv_2204_05722.gaussianUnimodal_half_isMultimodal` verifies it holds automatically whenever $-1/2 \le \beta$.

6. **Section 6.3 quartic critical-point ordering and 3-modality (`SIMPLIFIEDALGOarXiv2022.tex:915-929`, `arXiv:2204.05722v1`)**
   - **Compiled claim**: Section 6.3 introduces the quartic polynomial `quarticTrimodal v₂ v₃` on $[0, 1]$ with $0 \le v_2 < v_3 \le 1$ as a 3-modal map having critical points $0 < c_1 < c_2 = 1/2 < c_3 = (2 + \sqrt{2})/4 < 1$.
   - **Counterexamples**:
     - Ordering reversal (`Papers.arxiv_2204_05722.refute_quarticTrimodal_ordering`): At $v_2 = 99/100$, $v_3 = 1$, we have $0 \le v_2 < v_3 \le 1$ yet $1/2 < c_1(v_2, v_3)$.
     - Degenerate unimodal boundary (`Papers.arxiv_2204_05722.refute_quarticTrimodal_degenerate`): At $v_2 = \frac{16 + 4\sqrt{2}}{24 - \sqrt{2}} \in (0, 1)$, $v_3 = 1$, we have $c_1(v_2, v_3) = 1/2$ and `quarticTrimodal v₂ 1` is strictly increasing on $[0, c_3]$ and strictly decreasing on $[c_3, 1]$, failing `IsMultimodal` and `IsMultimodalMap` for any 3-point critical tuple and shape.
   - **Repair**: `Papers.arxiv_2204_05722.quarticCrit1_lt_half_iff` characterizes $c_1 < 1/2$ as $(24 - \sqrt{2}) v_2 < (16 + 4\sqrt{2}) v_3$, and `Papers.arxiv_2204_05722.quarticTrimodal_isMultimodal` proves 3-modality on that exact locus (covering Table 3 via `quarticTrimodal_table3_isMultimodal`).

### Typographical Notes

- **Halt criterion `(halt)` (`SIMPLIFIEDALGOarXiv2022.tex:659`)**: The displayed inequality writes $(s_\nu + S_\nu)/l$ in both logarithms instead of $(s_{\nu-1} + S_{\nu-1})/l$ in the second logarithm. As explicitly stated in the preceding prose (`SIMPLIFIEDALGOarXiv2022.tex:612-614`, *"the current estimation of $h(f)$ is compared to the previous one"*), the intended criterion compares $|h_\nu - h_{\nu-1}| \le \varepsilon$, which `algoRun` implements (`algoRun_eq_some_iff`, `algoRun_correct`, `algoRun_correct_of_isMultimodal`). On the full tent map at $\nu = 2$, $\varepsilon = 1/10$, `refute_literal_halt_eq` proves that `algoRun` halts while the literal printed Eq. `(21)` expression strictly exceeds $1/10$.
- **Exit-loop comparison displays (`SIMPLIFIEDALGOarXiv2022.tex:687, 692-695, 700, 706`)**: The displayed inequalities compare $\ln \frac{s_\nu + S_\nu}{l} - \ln \frac{s_{\nu-1} + S_{\nu-1}}{l}$ (and base-2 equivalents) without the $1/\nu$ and $1/(\nu-1)$ prefactors. Because $\log_2 u = \frac{\ln u}{\ln 2}$ and $0 < \ln 2 < 1$, the conclusion $n_{\text{bit}} \ge n_{\text{nat}}$ holds identically in both the scaled `(A4)` form (`exit_loop_bit_ge_nat`, `algoRun_exit_bit_ge_nat`, `algoRun_exit_bit_ge_nat_of_isMultimodal`, `algoRun_exit_bit_ge_nat_of_isBoundaryAnchored`) and the literal unscaled display form (`exit_loop_bit_ge_nat_raw`).
- **Appendix `(fact1)` nonwandering condition (`SIMPLIFIEDALGOarXiv2022.tex:1177`)**: The parenthetical description of $\Omega(g)$ prints $f^n(U) \cap U \neq \emptyset$ instead of $g^n(U) \cap U \neq \emptyset$ for the stated map $g$; the identity `(fact1)` itself holds on the canonical nonwandering set (`coverEntropy_univ_eq_nonwanderingSet_subtype`).
