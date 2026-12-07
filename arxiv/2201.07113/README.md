# Three-Weight Ternary Linear Codes from Non-Weakly Regular Bent Functions (`arXiv:2201.07113v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of Rumi Melih Pelen, *Three Weight Ternary Linear Codes from Non-Weakly Regular Bent Functions* (`arXiv:2201.07113v1`), placed inside `namespace Papers.arxiv_2201_07113` and checked with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or external axiomatized pillars. Minor repairable statement discrepancies in the source preprint are formalized with explicit counterexamples and sharp repairs under [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Three Weight Ternary Linear Codes from Non-Weakly Regular Bent Functions*
- **Author(s)**: Rumi Melih Pelen
- **Copyright**: Copyright © 2022 Rumi Melih Pelen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.07113 (`arXiv:2201.07113v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and `formalization.yaml` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Shared Foundations

The formalization builds directly on canonical shared carriers and lemmas from `Mathlib`, `TauCeti`, and `PaperLib`:

- `PaperLib.Combinatorics.BooleanFunction.PAryBent` — $p$-ary Walsh transforms, bentness, KSW duals, sign sets $B_\pm(f)$, weak/non-weak regularity, and types $(\pm)$.
- `PaperLib.Combinatorics.BooleanFunction.PAryDual` — dual parity (`odd_card_fiber_paryBentDual_zero`), involutivity (`paryBentDual_involutive`), sign-set sums, and dual regularity.
- `PaperLib.Combinatorics.BooleanFunction.PAryGMMF` — quadratic bent forms, disjoint-support plateaued bentness, Generalized Maiorana–McFarland (GMMF) constructions, and computable fast $p$-ary Walsh transforms.
- `PaperLib.InformationTheory.Coding.GenericEvaluation` — second generic construction `genericEvalCode` over arbitrary nondegenerate bilinear forms, kernel/dimension characterizations, character-sum weights, weight distributions, and minimum Hamming distance.

## Module Map

- [`Papers/arxiv-2201.07113.lean`](Papers/arxiv_2201_07113/): top-level export module importing all 17 leaf modules below.
- [`PreimageSums.lean`](Papers/arxiv_2201_07113/PreimageSums.lean): Section 2 preimage sets $C_i(f)$ (`bentPosPreimage`) and $D_i(f)$ (`bentNegPreimage`), partial dual sums $S_0(f,y), S_1(f,y)$ (`bentPosCharSum_eq`, `bentNegCharSum_eq`), inverse Walsh relation, and cyclotomic orthogonality.
- [`DualParity.lean`](Papers/arxiv_2201_07113/DualParity.lean): Section 2 evenness preservation (`paryBentDual_neg_and_zero_of_even`), sign-set negation symmetry (`neg_posSet_eq_of_even`, `neg_negSet_eq_of_even`), weakly vs. non-weakly regular sign sets, linear-shift type characterizations (`mem_posSet_iff_sub_bilin_typePlus`, `mem_posSet_iff_add_bilin_typePlus`), and dual-type correspondence (`dual_type_of_even`).
- [`CosetDecomp.lean`](Papers/arxiv_2201_07113/CosetDecomp.lean): non-degenerate subspaces (`IsNonDegenerateSubspace`), orthogonal direct sums, coset decompositions (`dual_posSet_negSet_coset_decomp`), and dual sign-set sizes (`card_dual_posSet_or_negSet_of_nondegenerate`).
- [`PartiallyBent.lean`](Papers/arxiv_2201_07113/PartiallyBent.lean): balanced functions (`IsBalancedOn`), Walsh supports, $s$-plateaued functions (`IsSPlateaued`, `isSPlateaued_bent_add_bilin`, `exists_isSPlateaued_disjointSupport_witness`), directional derivatives, and partially bent functions.
- [`GMMFBent.lean`](Papers/arxiv_2201_07113/GMMFBent.lean): GMMF construction (`pelenGMMF`), Walsh spectra, duals (`pelenGMMF_bent_and_dual`), non-weak regularity (`pelenGMMF_nonWeaklyRegular_iff`), dual-bent criterion (`pelenGMMF_dualBent_iff`), dual Walsh transform (`paryWalshTransform_pelenGMMF_dual`), and dual sign sets (`pelenGMMF_dual_posSet_negSet`).
- [`TernaryWeights.lean`](Papers/arxiv_2201_07113/TernaryWeights.lean): subspace balancedness (`fact_bal`), integer character sums, ternary Hamming weight formulas, $t$-weight code predicate (`IsTWeightCode`), and weight-distribution criteria.
- [`FastTernaryWalsh.lean`](Papers/arxiv_2201_07113/FastTernaryWalsh.lean): computable KSW cyclotomic entry decoder (`decodeKSWEntry3`, `polyDecode_three_eq_of_decodeKSWEntry3`, `decodeKSWEntry3_eq_none_not_bent`).
- [`PosSubspaceEven.lean`](Papers/arxiv_2201_07113/PosSubspaceEven.lean): Section 3 quadratic Walsh spectra (`walsh_quadForm_spectrum`), constructive GMMF subspaces (`exists_even_pelenGMMF_posSet_subspace`, `exists_even_pelenGMMF_negSet_subspace`), even-$n$ preimage cardinalities, kernel/dimension (`ker_and_finrank_posEvenCode`), and the even-$n$ $B_+(f)$ code theorem (`posSubspaceCode_even_threeWeight`).
- [`PosSubspaceOdd.lean`](Papers/arxiv_2201_07113/PosSubspaceOdd.lean): Section 3 odd-$n$ preimage cardinalities, kernel/dimension (`ker_and_finrank_posOddCode`), weight distribution (`posSubspaceCode_odd_weights_and_distribution`), three-weight theorem for $r \ge (n + 3)/2$ (`posSubspaceCode_odd_threeWeight`), and boundary two-weight theorem at $r = (n + 1)/2$ (`posSubspaceCode_odd_boundary_twoWeight`).
- [`NegSubspaceEven.lean`](Papers/arxiv_2201_07113/NegSubspaceEven.lean): Section 4 even-$n$ preimage sizes, kernel/dimension for $\mathcal{C}_{D_{f(0)+2}(f)}$ and $\mathcal{C}_{D_{f(0)+1}(f)}$ (`ker_and_finrank_negEvenCode`), and the even-$n$ $B_-(f)$ code theorem (`negSubspaceCode_even_threeWeight`).
- [`NegSubspaceOdd.lean`](Papers/arxiv_2201_07113/NegSubspaceOdd.lean): Section 4 odd-$n$ preimage sizes, `ConditionOddNegGen` / `ConditionOddNeg`, weights and distribution (`negSubspaceCode_odd_weights_and_distribution`), three-weight and boundary two-weight theorems (`negSubspaceCode_odd_threeWeight`, `negSubspaceCode_odd_boundary_twoWeight`), and negation equivalence (`neg_bent_correspondence_odd`, `isPermutationEquivalent_posOdd_negOdd`).
- [`GMMFExamples.lean`](Papers/arxiv_2201_07113/GMMFExamples.lean): Examples 1 (`[98, 5, 54]_3`), 2 (`[98, 5, 54]_3`), and 5 (`[756, 7, 486]_3`).
- [`OddGMMFExamples.lean`](Papers/arxiv_2201_07113/OddGMMFExamples.lean): Examples 3 (`[270, 6, 162]_3`), 4 (`[270, 6, 162]_3`), 6 (`[36, 4, 18]_3`), and 7 (`[270, 6, 162]_3`).
- [`BoundarySharpness.lean`](Papers/arxiv_2201_07113/BoundarySharpness.lean): explicit counterexamples and boundary witnesses for all source statement discrepancies.
- [`TraceFields.lean`](Papers/arxiv_2201_07113/TraceFields.lean): explicit trinomial models ($\mathbb{F}_{3^6}$ via $X^6 + X^5 + 2$ and $\mathbb{F}_{3^4}$ via $X^4 + X^3 + 2$) and trace bilinear form transport (`traceLinearForm`, `traceMulEquiv6`, `traceMulEquiv4`).
- [`SporadicG1.lean`](Papers/arxiv_2201_07113/SporadicG1.lean): sporadic Example 8 ($g_1(x) = \mathrm{Tr}_6(\lambda x^{20} + \lambda^{41} x^{92})$, dual-bent of type $(-)$, $[36, 4, 18]_3$ code).
- [`SporadicG2.lean`](Papers/arxiv_2201_07113/SporadicG2.lean): sporadic Example 9 ($g_2(x) = \mathrm{Tr}_4(w^{10} x^{22} + x^4)$, non-dual-bent of type $(+)$, $[14, 3, 6]_3$ code).

## Formalization Notes

Every discrepancy observed in `arXiv:2201.07113v1` (`main.tex`) is localized and repairable (`BoundarySharpness.lean`, `OddGMMFExamples.lean`); all structural theorems of the paper hold once stated with the exact hypotheses and constants verified below.

1. **Linear-Shift Sign in Remark 2.3 (`main.tex:269-271`, `arXiv:2201.07113v1`)**
   - **Compiled source statement**: Remark 2.3 states that for any bent function $f : \mathbb{F}_p^n \to \mathbb{F}_p$, $\alpha \in B_\pm(f)$ if and only if $x \mapsto f(x) + \alpha \cdot x$ is of type $(\pm)$.
   - **Discrepancy**: Under the paper's Walsh transform convention $\hat{f}(\alpha) = \sum_{x \in \mathbb{F}_p^n} \zeta_p^{f(x) - \alpha \cdot x}$ (`main.tex:209`), the zero-frequency Walsh coefficient of $g_+(x) = f(x) + \alpha \cdot x$ equals $\hat{f}(-\alpha)$, whereas $\hat{f}(\alpha)$ equals the zero-frequency Walsh coefficient of $g_-(x) = f(x) - \alpha \cdot x$. When $f$ is not even ($f(x) \ne f(-x)$), $B_+(f)$ need not equal $-B_+(f)$, so $\alpha \in B_+(f)$ does not imply that $f(x) + \alpha \cdot x$ is of type $(+)$.
   - **Counterexample and sharp repair**:
     - Counterexample: [`Papers.arxiv_2201_07113.exists_bent_mem_posSet_not_add_bilin_typePlus`](Papers/arxiv_2201_07113/BoundarySharpness.lean) exhibits a 3-variable non-even non-weakly regular ternary GMMF bent function $F$ (`nonEvenGMMFFun`) and a shift $\alpha$ with $\alpha \in B_+(F)$ while $x \mapsto F(x) + \alpha \cdot x$ is of type $(-)$ rather than $(+)$.
     - General equivalence: [`Papers.arxiv_2201_07113.mem_posSet_iff_sub_bilin_typePlus`](Papers/arxiv_2201_07113/DualParity.lean) and [`Papers.arxiv_2201_07113.mem_negSet_iff_sub_bilin_typeMinus`](Papers/arxiv_2201_07113/DualParity.lean) prove $\alpha \in B_\pm(f) \iff (x \mapsto f(x) - \alpha \cdot x \text{ is of type } (\pm))$ for every bent $f$.
     - Standing even-function regime (Sections 3–4): [`Papers.arxiv_2201_07113.mem_posSet_iff_add_bilin_typePlus`](Papers/arxiv_2201_07113/DualParity.lean) and [`Papers.arxiv_2201_07113.mem_negSet_iff_add_bilin_typeMinus`](Papers/arxiv_2201_07113/DualParity.lean) confirm that once $f(x) = f(-x)$, both $+\alpha \cdot x$ and $-\alpha \cdot x$ characterizations hold.

2. **Indexing Set in the Definition of a $t$-Weight Code (`main.tex:561`, `arXiv:2201.07113v1`)**
   - **Compiled source statement**: Section 2.5 writes that $\mathcal{C}$ is a $t$-weight code if $|\{a \in \mathbb{F}_p^\star \mid E_a \ne 0\}| = t$.
   - **Discrepancy**: $E_a$ counts codewords of integer Hamming weight $a \in \{1, \dots, n\}$, matching `main.tex:560` where the weight distribution is $(1, E_1, \dots, E_n)$, rather than elements $a \in \mathbb{F}_p^\star$. For $p = 3$, $|\mathbb{F}_3^\star| = 2 < 3$, so indexing over $\mathbb{F}_3^\star$ cannot yield $t = 3$.
   - **Counterexample and sharp repair**:
     - Counterexample: [`Papers.arxiv_2201_07113.card_units_weightDistribution_lt_three`](Papers/arxiv_2201_07113/BoundarySharpness.lean) proves the unit-indexed count is always $\le 2$, and [`Papers.arxiv_2201_07113.exists_ternary_isTWeightCode_three`](Papers/arxiv_2201_07113/BoundarySharpness.lean) witnesses a genuine three-weight code of Sections 3–4 whose unit-indexed count differs from $3$.
     - Repair: [`Papers.arxiv_2201_07113.IsTWeightCode`](Papers/arxiv_2201_07113/TernaryWeights.lean) defines $t$-weight codes by the cardinality of $\{w : \mathbb{N} \mid w \ne 0 \land E_w \ne 0\}$.

3. **Printed $E_{w_1}$ Multiplicity in Table 1 (`main.tex:691`, `arXiv:2201.07113v1`)**
   - **Compiled source statement**: Table 1 (`main.tex:691`, accompanying Theorem 3.1) prints $E_{2 \cdot 3^{r-2}} = 3^{2r-n-1} + 3^{r - n/2 - 1}$.
   - **Discrepancy**: The proof of Theorem 3.1 at `main.tex:674` derives $E_{w_1} = 3^{2r-n-1} - 3^{r - n/2 - 1} + 3^{r - n/2} - 1$, which agrees with the concrete weight enumerators of Examples 1 and 2 (`main.tex:710, 724`, where $(n, r) = (6, 5)$ gives $E_{54} = 27 - 3 + 9 - 1 = 32$ rather than $27 + 3 = 30$).
   - **Counterexample and sharp repair**:
     - Counterexample: [`Papers.arxiv_2201_07113.exists_posEvenCode_table1_printed_multiplicity_ne`](Papers/arxiv_2201_07113/BoundarySharpness.lean) constructs $(F, W)$ with $(n, r) = (6, 5)$ satisfying all hypotheses of Theorem 3.1 where $E_{54} = 32 \ne 30$.
     - Repair: [`Papers.arxiv_2201_07113.posSubspaceCode_even_threeWeight`](Papers/arxiv_2201_07113/PosSubspaceEven.lean) proves the exact proof formula $E_{2 \cdot 3^{r-2}} = 3^{2r-n-1} - 3^{r - n/2 - 1} + 3^{r - n/2} - 1$.

4. **Boundary $r = (n + 1) / 2$ Two-Weight Collapse and `ConditionOddNeg` Origin Hypothesis (`main.tex:753, 806, 997, 1012-1051`, `arXiv:2201.07113v1`)**
   - **Boundary collapse at $r = (n + 1)/2$**:
     - **Compiled source statement**: Theorem 3.2 (`main.tex:753`, Table 2 at `main.tex:806`) and the odd-$n$ $B_-(f)$ theorem under Condition 1 (`main.tex:1012`, Table 4 at `main.tex:1043`) state the codes are three-weight with minimum distance $2 \cdot 3^{r-2}$ for all $r \ge (n + 1) / 2$.
     - **Discrepancy**: At $r = (n + 1)/2$, the multiplicity formula $E_{2 \cdot 3^{r-2}} = 3^{2r - n - 1} - 1$ equals $3^0 - 1 = 0$. Consequently, the weight $2 \cdot 3^{r-2}$ has zero codewords, the code is **two-weight** rather than three-weight, and its minimum distance is $2(3^{r-2} + 3^{(n-3)/2})$.
     - **Counterexamples and sharp repair**:
       - Counterexamples: [`Papers.arxiv_2201_07113.exists_posOddCode_boundary_not_threeWeight`](Papers/arxiv_2201_07113/BoundarySharpness.lean) and [`Papers.arxiv_2201_07113.exists_negOddCode_boundary_not_threeWeight`](Papers/arxiv_2201_07113/BoundarySharpness.lean) exhibit $(n, r) = (3, 2)$ instances satisfying all hypotheses of Theorem 3.2 and Condition 1 where $E_2 = 0$, the code is two-weight (`¬ IsTWeightCode C 3`), and the minimum distance is $4 > 2$.
       - Sharp repair: [`Papers.arxiv_2201_07113.posSubspaceCode_odd_weights_and_distribution`](Papers/arxiv_2201_07113/PosSubspaceOdd.lean) and [`Papers.arxiv_2201_07113.negSubspaceCode_odd_weights_and_distribution`](Papers/arxiv_2201_07113/NegSubspaceOdd.lean) prove the exact weight distribution for all $r \ge (n + 1)/2$; [`Papers.arxiv_2201_07113.posSubspaceCode_odd_threeWeight`](Papers/arxiv_2201_07113/PosSubspaceOdd.lean) and [`Papers.arxiv_2201_07113.negSubspaceCode_odd_threeWeight`](Papers/arxiv_2201_07113/NegSubspaceOdd.lean) prove three-weightness and minimum distance $2 \cdot 3^{r-2}$ for $r \ge (n + 3)/2$; and [`Papers.arxiv_2201_07113.posSubspaceCode_odd_boundary_twoWeight`](Papers/arxiv_2201_07113/PosSubspaceOdd.lean) and [`Papers.arxiv_2201_07113.negSubspaceCode_odd_boundary_twoWeight`](Papers/arxiv_2201_07113/NegSubspaceOdd.lean) record the exact two-weight boundary at $r = (n + 1)/2$.
   - **Origin hypothesis in Condition 1 (`main.tex:997`)**:
     - Condition 1 writes $f(0) = 0$, whereas the subsequent proof and weight distribution (`main.tex:999, 1012-1050`) and Example 7 (`main.tex:1076-1084`, $j_0 = 2$) work for an arbitrary value $f(0) = j_0 \in \mathbb{F}_3$. Both the general predicate [`Papers.arxiv_2201_07113.ConditionOddNegGen`](Papers/arxiv_2201_07113/NegSubspaceOdd.lean) and the $j_0 = 0$ specialization [`Papers.arxiv_2201_07113.ConditionOddNeg`](Papers/arxiv_2201_07113/NegSubspaceOdd.lean) are formalized.

5. **Lagrange-Interpolated Polynomial Coefficients and Domain/Sign Slips in GMMF Displays & Examples (`main.tex:511, 518, 720, 839, 843, 852, 963, 968, 1063, 1076-1077`, `arXiv:2201.07113v1`)**
   - **Example 2 (`main.tex:720`)**: The printed expression for $(f^{(0)})^*$ omits the constant term $+1$ required for the dual of $f^{(0)}(x) = x_1^2 + 2x_2^2 + 2x_3^2 + x_4^2 + 1$ (counterexample at $x = 0$ in [`Papers.arxiv_2201_07113.ex2Fiber0_dual_printed_formula_ne`](Papers/arxiv_2201_07113/GMMFExamples.lean)); the subsequent Lagrange interpolation for $F^*$ in `main.tex:720` uses the exact dual with $+1$ (formalized in [`Papers.arxiv_2201_07113.ex2Fibers_and_polynomials`](Papers/arxiv_2201_07113/GMMFExamples.lean)).
   - **Example 4 (`main.tex:839, 843, 852`)**:
     - `main.tex:839` writes the ambient domain split as $\mathbb{F}_3^5 \times \mathbb{F}_3 \times \mathbb{F}_3$ and $B_+(F) = \mathbb{F}_3^5 \times \{(0,0),(1,1),(2,2)\} \times \mathbb{F}_3$ instead of $\mathbb{F}_3^3 \times \mathbb{F}_3^2 \times \mathbb{F}_3^2$ ($m = 3, s = 2$).
     - `main.tex:843` prints $+2 x_2^2 x_4 x_5$ in $F^*$ instead of $+x_2^2 x_4 x_5$: proved unequal at $v_0 = ((0, 1, 0), (1, 1), (0, 0))$ in [`Papers.arxiv_2201_07113.ex4Bent_dual_printed_formula_ne`](Papers/arxiv_2201_07113/OddGMMFExamples.lean) and [`Papers.arxiv_2201_07113.ex13_dual_printed_poly_ne`](Papers/arxiv_2201_07113/BoundarySharpness.lean).
     - `main.tex:852` writes $\mathcal{C}_{C_1(f)}$ for $\mathcal{C}_{C_1(F)}$.
   - **Example 7 (`main.tex:1076-1077`)**:
     - `main.tex:1076` omits the constant $+2$ in $f^{(0)}(x_1,\dots,x_5) = 2x_1^2 + x_2^2 + x_3^2 + x_4^2 + x_5^2 + 2$, even though `main.tex:1082` states $j_0 = F(0) = 2$ and the interpolated polynomial $F$ at `main.tex:1077` includes $+2$.
     - `main.tex:1077` prints $+2x_6^2 + 2$ in $F^*$ instead of $+x_6^2 + 2$: both discrepancies are verified in [`Papers.arxiv_2201_07113.ex7Bent_dual_printed_formula_ne`](Papers/arxiv_2201_07113/OddGMMFExamples.lean) and [`Papers.arxiv_2201_07113.ex7_printed_poly_ne`](Papers/arxiv_2201_07113/BoundarySharpness.lean).
   - **Additional typographical notes**:
     - `main.tex:511` (Equation (12)) writes $\xi_\beta^{-1}$ instead of $\xi_{-\gamma}^{-1}$ matching `main.tex:508`, and `main.tex:518` (Equations (13)–(14)) pairs $-W^\pm(F)$ across $B_\pm(F^*)$ according to $p^m \bmod 4$ (both exact identities are proved in [`Papers.arxiv_2201_07113.paryWalshTransform_pelenGMMF_dual`](Papers/arxiv_2201_07113/GMMFBent.lean) and [`Papers.arxiv_2201_07113.pelenGMMF_dual_posSet_negSet`](Papers/arxiv_2201_07113/GMMFBent.lean)).
     - `main.tex:963` repeats 4-variable notation for $(f^{(1)})^*$, `main.tex:968` prints $\mathrm{Dim}(W^+(F))$ for $\mathrm{Dim}(W^-(F)) = 0$, `main.tex:1063` repeats 5-variable notation for $(f^{(1)})^*$, and several displays (`main.tex:635, 678, ...`) omit the dot between `2` and `3^{r-2}`.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

- `lake build`
- `lake exe runLinter --no-build`
- `lake env .lake/build/bin/module-system 'Papers.arxiv_2201_07113'`
