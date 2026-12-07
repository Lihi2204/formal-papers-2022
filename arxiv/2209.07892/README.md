# Biderivations of Low-Dimensional Leibniz Algebras (`arXiv:2209.07892v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Manuel Mancini, *"Biderivations of low-dimensional Leibniz algebras"* (`arXiv:2209.07892v3`). All formalized definitions, structural results, matrix characterizations, dimension formulas, biderivation classifications, and counterexamples hold under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Biderivations of low-dimensional Leibniz algebras*
- **Author**: Manuel Mancini
- **Identifiers**: [`arXiv:2209.07892v3`](https://arxiv.org/abs/2209.07892) (`arXiv:2209.07892v3`, dated 2022-09-16), DOI [`10.1007/978-3-031-32707-0_8`](https://doi.org/10.1007/978-3-031-32707-0_8)
- **Copyright**: Copyright (c) 2022 the author(s)
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)), provided without warranties.
- **Adaptation & Non-Endorsement Notice**: This Lean 4 formalization is an AI-generated derivative adaptation translating the mathematical definitions, statements, and proofs of `arXiv:2209.07892v3` into Lean 4 (with minor algebraic discrepancies repaired and witnessed by explicit counterexamples under `## Formalization Notes` below). No endorsement by the original author is implied.

## Formalization Notes

During the formalization of `arXiv:2209.07892v3` (`Biderivations_of_low-dimensional_Leibniz_algebras.tex`), the following mathematical discrepancies were identified, repaired, and witnessed by explicit counterexamples over `ℚ` in [`ErrataCounterexamples.lean`](Papers/arxiv_2209_07892/ErrataCounterexamples.lean):

1. **Section 1, Left Center (`Biderivations_of_low-dimensional_Leibniz_algebras.tex:124–126`, `arXiv:2209.07892v3`)**:
   - *Source statement*: States that in general $\operatorname{Z}_r(L)$ is an ideal of a right Leibniz algebra $L$, "meanwhile the left center is not even a subalgebra."
   - *Mathematical analysis*: In any right Leibniz algebra $L$, if $x \in \operatorname{Z}_l(L) = \{u \in L \mid [u, L] = 0\}$, then $[x, y] = 0 \in \operatorname{Z}_l(L)$ for every $y \in L$; hence $\operatorname{Z}_l(L)$ is always a subalgebra (and indeed a right ideal with trivial multiplication), though in general it is not a left (hence not a two-sided) ideal.
   - *Formalization & witness*: `Papers.arxiv_2209_07892.leftAnnihilatorSubalgebra` ([`GeneralTheory.lean`](Papers/arxiv_2209_07892/GeneralTheory.lean)) constructs the subalgebra `RightLeibnizSubalgebra R A` on `leftAnnihilator R A`, and `Papers.arxiv_2209_07892.note_section_1_leftAnnihilator_not_leftIdeal` ([`ErrataCounterexamples.lean`](Papers/arxiv_2209_07892/ErrataCounterexamples.lean)) exhibits $e_1 - e_2 \in \operatorname{Z}_l(L_2)$ with $[e_2, e_1 - e_2] = -e_1 \notin \operatorname{Z}_l(L_2)$ on the 2D algebra $L_2$ over $\mathbb{Q}$.

2. **Section 2, Remark 2.4 (`Biderivations_of_low-dimensional_Leibniz_algebras.tex:180–186`, `arXiv:2209.07892v3`)**:
   - *Source statement*: Defines $d \cdot D := [D, d] = D \circ d - d \circ D$ for $d \in \operatorname{Der}(L)$ and $D \in \operatorname{AntiDer}(L)$ and calls it a left $\operatorname{Der}(L)$-module structure.
   - *Mathematical analysis*: By the Jacobi identity in $\operatorname{End}_\F(L)$, $[[D, d_1], d_2] - [[D, d_2], d_1] = [D, [d_1, d_2]]$, so $(D, d) \mapsto [D, d]$ defines a **right** $\operatorname{Der}(L)$-module action, whereas $(d, D) \mapsto [d, D] = d \circ D - D \circ d$ defines a **left** $\operatorname{Der}(L)$-module action.
   - *Formalization & witness*: `Papers.arxiv_2209_07892.antiDeriv_lieDeriv_rightModule` and `Papers.arxiv_2209_07892.antiDeriv_leftAction_leftModule` ([`DieudonneAndTwoDim.lean`](Papers/arxiv_2209_07892/DieudonneAndTwoDim.lean)) establish both module identities; `Papers.arxiv_2209_07892.erratum_remark_2_4_not_left_module` ([`ErrataCounterexamples.lean`](Papers/arxiv_2209_07892/ErrataCounterexamples.lean)) exhibits $d_1, d_2 \in \operatorname{Der}(L_1)$ and $D \in \operatorname{AntiDer}(L_1)$ over $\mathbb{Q}$ violating $[D, [d_1, d_2]] = [[D, d_2], d_1] - [[D, d_1], d_2]$.

3. **Section 2, Example 2.7 (`Biderivations_of_low-dimensional_Leibniz_algebras.tex:251, 257–258, 278–281`, `arXiv:2209.07892v3`)**:
   - *Source statement*: For the 4D Dieudonné algebra $\mathfrak{d}_1$, line 251 writes $-a_{12} - a_{22} - a_{33} = 0$ (instead of $-a_{12} - a_{22} + a_{33} = 0$) and line 258 rewrites $a_{11} + a_{21} + a_{33} = 0$ as $a_{33} = a_{11} + a_{21}$ (omitting the minus sign), yielding top-left $2 \times 2$ block $\begin{pmatrix} \frac{y+x}{2} & \frac{y-x}{2} \\ \frac{y-x}{2} & \frac{y+x}{2} \end{pmatrix}$ for $D$ in $\operatorname{Bider}(\mathfrak{d}_1)$.
   - *Mathematical analysis*: From $a_{11} + a_{21} + a_{33} = 0$, we have $a_{33} = -(a_{11} + a_{21})$ and $a_{22} = -(a_{11} + a_{21}) - a_{12}$, giving the repaired top-left $2 \times 2$ block $\begin{pmatrix} \frac{x-y}{2} & \frac{y-x}{2} \\ -\frac{x+y}{2} & \frac{y+x}{2} \end{pmatrix}$ for $D$ in $\operatorname{Bider}(\mathfrak{d}_1)$.
   - *Formalization & witness*: `Papers.arxiv_2209_07892.dieudonne1_isAntiDerMatrix_iff`, `Papers.arxiv_2209_07892.dieudonne1_isBiderMatrix_iff`, and `Papers.arxiv_2209_07892.dieudonne1_bideriv_iff` ([`DieudonneAndTwoDim.lean`](Papers/arxiv_2209_07892/DieudonneAndTwoDim.lean)); `Papers.arxiv_2209_07892.erratum_example_2_7_dieudonne1_source_matrix_invalid` ([`ErrataCounterexamples.lean`](Papers/arxiv_2209_07892/ErrataCounterexamples.lean)) shows that the printed $D$-matrix with $x = 0, y = 1$ fails `IsAntiDerMatrix` over $\mathbb{Q}$.

4. **Section 3.2, Theorem 3.2 — `L₂(α)` (`Biderivations_of_low-dimensional_Leibniz_algebras.tex:442–460`, `arXiv:2209.07892v3`)**:
   - *Source statement*: Sets $D_{12} = a$ (free) when $\alpha \neq -1$ and $D_{12} = 0$ when $\alpha = -1$.
   - *Mathematical analysis*: Evaluating $D([e_3, e_2]) = [D(e_3), e_2] - [D(e_2), e_3]$ on the $e_1$-coordinate yields $D_{12} = -\alpha D_{12}$, i.e., $(\alpha + 1) D_{12} = 0$. Thus $D_{12} = 0$ when $\alpha \neq -1$ and $D_{12} = a$ is free when $\alpha = -1$ (the two cases are swapped in the printed text).
   - *Formalization & witness*: `Papers.arxiv_2209_07892.threeDimL2_isBiderMatrix_iff_of_ne_neg_one`, `Papers.arxiv_2209_07892.threeDimL2_bideriv_iff_of_ne_neg_one`, `Papers.arxiv_2209_07892.threeDimL2_neg_one_isBiderMatrix_iff`, and `Papers.arxiv_2209_07892.threeDimL2_neg_one_bideriv_iff` ([`ThreeDimPart1.lean`](Papers/arxiv_2209_07892/ThreeDimPart1.lean)); `Papers.arxiv_2209_07892.erratum_theorem_3_2_L2_swapped_branches` ([`ErrataCounterexamples.lean`](Papers/arxiv_2209_07892/ErrataCounterexamples.lean)).

5. **Section 3.2, Theorem 3.2 — `L₅` (`Biderivations_of_low-dimensional_Leibniz_algebras.tex:481–490`, `arXiv:2209.07892v3`)**:
   - *Source statement*: Displays an extra free parameter $z$ in $d_{23} = -z, d_{32} = z$ and $D_{23} = -z, D_{32} = z$.
   - *Mathematical analysis*: Over $\operatorname{char}(\F) \neq 2$, $d([e_2, e_3]) = 0$ gives $d_{32} = d_{23}$, $D([e_2, e_3]) = 0$ gives $D_{32} = -D_{23}$, and compatibility forces $d_{23} = D_{23}$ and $d_{32} = D_{32}$, so $2 z = 0$ and $z = 0$.
   - *Formalization & witness*: `Papers.arxiv_2209_07892.threeDimL5_isBiderMatrix_iff` and `Papers.arxiv_2209_07892.threeDimL5_bideriv_iff` ([`ThreeDimPart1.lean`](Papers/arxiv_2209_07892/ThreeDimPart1.lean)); `Papers.arxiv_2209_07892.erratum_theorem_3_2_L5_nonzero_z_invalid` ([`ErrataCounterexamples.lean`](Papers/arxiv_2209_07892/ErrataCounterexamples.lean)).

6. **Section 3.2, Theorem 3.2 — `L₈` and Dimension Range (`Biderivations_of_low-dimensional_Leibniz_algebras.tex:427–428, 501–510`, `arXiv:2209.07892v3`)**:
   - *Source statement*: Couples $D_{12} = z$ and $D_{13} = t$ to $d_{12} = z$ and $d_{13} = t$ in $\operatorname{Bider}(L_8)$, and remarks at line 427 that the dimensions of the 3D biderivation algebras lie between $3$ and $6$.
   - *Mathematical analysis*: Because $[e_i, e_j] = 0$ unless $(i, j) = (2, 3)$, compatibility imposes no constraint on $D_{12}$ or $D_{13}$; thus $D_{12} = u$ and $D_{13} = v$ are independent parameters, giving $\dim_\F \operatorname{Bider}(L_8) = 7$ and dimension range $3 \le \dim_\F \operatorname{Bider}(L) \le 7$.
   - *Formalization & witness*: `Papers.arxiv_2209_07892.threeDimL8_isBiderMatrix_iff`, `Papers.arxiv_2209_07892.threeDimL8_bideriv_iff` ([`ThreeDimPart2.lean`](Papers/arxiv_2209_07892/ThreeDimPart2.lean)), `Papers.arxiv_2209_07892.threeDimL8_bider_finrank`, `Papers.arxiv_2209_07892.threeDim_bider_finrank_bounds` ([`BiderDimension.lean`](Papers/arxiv_2209_07892/BiderDimension.lean)), and `Papers.arxiv_2209_07892.erratum_theorem_3_2_L8_extra_biderivations` ([`ErrataCounterexamples.lean`](Papers/arxiv_2209_07892/ErrataCounterexamples.lean)).

7. **Section 3.2, Theorem 3.2 — `L₁₃` (`Biderivations_of_low-dimensional_Leibniz_algebras.tex:541–550`, `arXiv:2209.07892v3`)**:
   - *Source statement*: Displays the top-left $2 \times 2$ block of $d$ in $\operatorname{Bider}(L_{13})$ as diagonal $\operatorname{diag}(x, y)$.
   - *Mathematical analysis*: Since $[e_1, e_3] = e_1$, $[e_2, e_3] = e_2$, and $[e_3, e_1] = [e_3, e_2] = 0$, the top-left $2 \times 2$ block of $d$ is an arbitrary $2 \times 2$ matrix $\begin{pmatrix} x & u \\ v & y \end{pmatrix}$ ($u, v \in \F$).
   - *Formalization & witness*: `Papers.arxiv_2209_07892.threeDimL13_isBiderMatrix_iff` and `Papers.arxiv_2209_07892.threeDimL13_bideriv_iff` ([`ThreeDimPart2.lean`](Papers/arxiv_2209_07892/ThreeDimPart2.lean)); `Papers.arxiv_2209_07892.erratum_theorem_3_2_L13_off_diagonal_derivation` ([`ErrataCounterexamples.lean`](Papers/arxiv_2209_07892/ErrataCounterexamples.lean)).

## Overview of Modules

### Shared Library Carriers (`PaperLib`)

- `PaperLib.Algebra.NonAssociative.Leibniz.Right` (existing): canonical `RightLeibnizRing`, `RightLeibnizAlgebra`, `RightLeibnizDerivation`, `rightMul`, `rightMulDeriv`, `bracketSubmodule`, `lowerCentralSeries`, `IsNilpotent`, `IsAbelian`, `rightAnnihilator`, and `center`.
- `PaperLib.Algebra.NonAssociative.Leibniz.RightIdeal` (existing): `RightLeibnizSubalgebra`, `RightLeibnizIdeal`, and quotient structures.
- `PaperLib.Algebra.NonAssociative.Leibniz.Liezation` (existing): `leibnizKernelIdeal`, `Liezation`, and the Liezation adjunction `liezationHomEquiv`.
- `PaperLib.Algebra.NonAssociative.Leibniz.Biderivation` (existing): `IsSymmetric`, `leibnizKernel`, `leftAnnihilator`, `derivedSeries`, `IsSolvable`, `RightLeibnizDerivation.instLieAlgebra`, `RightLeibnizAntiDerivation`, `leftMulAntiDeriv`, `lieDeriv`, `RightLeibnizBiderivation`, `instRightLeibnizAlgebra`, and `innerBideriv`.

### Paper Modules (`namespace Papers.arxiv_2209_07892`)

- [`Papers/arxiv_2209_07892.lean`](Papers/arxiv_2209_07892/): root module re-exporting all formalization modules below.
- [`Defs.lean`](Papers/arxiv_2209_07892/Defs.lean): structure-constant carrier `TableLeibniz F n c`, matrix predicates (`IsDerMatrix`, `IsAntiDerMatrix`, `IsBiderCompatMatrix`, `IsBiderMatrix`), adjoint matrices (`adMatrix`, `adLeftMatrix`), and structure-constant tables for `𝔡₁`, 2D `L₁, L₂`, and 3D `L₁`–`L₁₅`.
- [`TableCore.lean`](Papers/arxiv_2209_07892/TableCore.lean): coordinate `@[simp]` API, `RightLeibnizRing` and `RightLeibnizAlgebra` instances on `TableLeibniz F n c`, right Leibniz proofs for all sixteen tables, Remark 2.2 basis criterion (`isDerivation_iff_basis`), Remark 3.1 commutator identities (`isDerMatrix_iff_comm_adMatrix`, `isAntiDerMatrix_iff_comm_adMatrix`), and `innerBiderivSubalgebra`.
- [`BiderMatrixEquiv.lean`](Papers/arxiv_2209_07892/BiderMatrixEquiv.lean): matrix-to-endomorphism correspondence, `biderMatrixSubmodule` with right Leibniz algebra structure, `biderMatrixEquiv`, `biderMatrixRightLeibnizEquiv`, and `innerBiderMatrix`.
- [`GeneralTheory.lean`](Papers/arxiv_2209_07892/GeneralTheory.lean): coordinate-free Section 1–2 structural results (`isSymmetric_iff_rightAndLeft`, `leibnizKernel_isAbelian`, `leibnizKernelIdeal_le_of_quotient_skew`, `leftAnnihilator_eq_rightAnnihilator_of_lieAlgebra`, `rightAnnihilatorIdeal`, `leftAnnihilatorSubalgebra`, `leftAnnihilatorIdealOfIsSymmetric`, `rightLeibnizRingOfRightMulDeriv`, `derivationEquivAntiDerivation`) and coordinate-free basis-to-table equivalences (`tableEquivOfBasis`, `biderMatrixRightLeibnizEquivOfBasis`).
- [`DieudonneAndTwoDim.lean`](Papers/arxiv_2209_07892/DieudonneAndTwoDim.lean): Remarks 2.4–2.5, Example 2.7 (`dieudonne1_isDerMatrix_iff`, `dieudonne1_isAntiDerMatrix_iff`, `dieudonne1_isBiderMatrix_iff`, `dieudonne1_bideriv_iff`, `dieudonne1_mem_range_innerBideriv_iff`), and Section 3.1 (`oneDim_table_isAbelian`, `oneDim_isAbelian`, `twoDimL1_isSymmetric`, `twoDimL1_isNilpotent`, `twoDimL2_not_isSymmetric`, `twoDimL2_isSolvable`, `twoDimL1_bideriv_iff`, `twoDimL1_mem_range_innerBideriv_iff`, `twoDimL2_bideriv_iff`, `twoDimL2_innerBideriv_surjective`).
- [`ThreeDimPart1.lean`](Papers/arxiv_2209_07892/ThreeDimPart1.lean): Theorem 3.2 cases 1–6 classifying `Bider(L)` for `L₁`, `L₂(α)` (`α ≠ 0`, `α ≠ -1` and `α = -1`), `L₃`, `L₄`, `L₅`, and `L₇(α)` (`α ≠ 0`) over any field `F` with `char(F) ≠ 2`.
- [`ThreeDimPart2.lean`](Papers/arxiv_2209_07892/ThreeDimPart2.lean): Theorem 3.2 cases 7–13 classifying `Bider(L)` for `L₈`, `L₉`, `L₁₀`, `L₁₂(α)` (`α ≠ 0`), `L₁₃`, `L₁₄`, and `L₁₅`, plus `theorem_3_2_classification`.
- [`BiderDimension.lean`](Papers/arxiv_2209_07892/BiderDimension.lean): exact `F`-vector space dimensions (`Module.finrank`) for `Bider(𝔡₁)` (`10`), `Bider(L₁)` (`3`), `Bider(L₂)` (`2`), and all 3D algebras `L₁`–`L₁₅` (`3` to `7`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2209_07892/ErrataCounterexamples.lean): explicit counterexamples and witnesses over `ℚ` for all source discrepancies and prose remarks.

## Source Correspondence

| Source item (`Biderivations_of_low-dimensional_Leibniz_algebras.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Definition 1.1 & symmetric Leibniz (lines 106–118) | `RightLeibnizRing`, `RightLeibnizAlgebra`, `IsSymmetric`, `isSymmetric_iff_rightAndLeft` | Formalized |
| Leibniz kernel & Liezation adjunction (lines 120–121) | `leibnizKernelIdeal`, `Liezation`, `liezationHomEquiv`, `leibnizKernel_isAbelian`, `leibnizKernelIdeal_le_of_quotient_skew` | Formalized |
| Left/right centers & center (lines 122–126) | `leftAnnihilator_eq_rightAnnihilator_of_lieAlgebra`, `rightAnnihilatorIdeal`, `leftAnnihilatorSubalgebra`, `leftAnnihilatorIdealOfIsSymmetric`, `note_section_1_leftAnnihilator_not_leftIdeal` | Formalized (see Notes) |
| Definitions 1.2–1.3 (lines 130–142): nilpotency & solvability | `lowerCentralSeries`, `IsNilpotent`, `derivedSeries`, `IsSolvable` | Shared canonical carrier |
| Definition 2.1 & Remark 2.2 (lines 149–161): `Der(L)` & basis criterion | `RightLeibnizDerivation`, `isDerivation_iff_basis` | Formalized |
| Right/left adjoints & `Inn(L)` (lines 163–164) | `rightMulDeriv`, `rightLeibnizRingOfRightMulDeriv`, `innerDerivIdeal`, `note_section_2_leftMul_not_derivation` | Formalized |
| Definition 2.3 & Lie algebra case (lines 167–178): `AntiDer(L)` & `Ad_x` | `RightLeibnizAntiDerivation`, `leftMulAntiDeriv`, `derivationEquivAntiDerivation` | Formalized |
| Remark 2.4 (lines 180–186): `Der(L)`-module action on `AntiDer(L)` | `antiDeriv_lieDeriv_rightModule`, `antiDeriv_leftAction_leftModule`, `erratum_remark_2_4_not_left_module` | Repaired (see Notes) |
| Remark 2.5 (lines 187–194): `D(Leib(L)) = 0` | `antiDeriv_vanish_leibnizKernel` | Formalized |
| Definition 2.6 (lines 196–220): `Bider(L)` & inner biderivations | `RightLeibnizBiderivation`, `biderMatrixRightLeibnizEquiv`, `innerBideriv`, `innerBiderivSubalgebra` | Formalized |
| Example 2.7 (lines 223–298): `Bider(𝔡₁)` & inner biderivations | `dieudonne1_isDerMatrix_iff`, `dieudonne1_isAntiDerMatrix_iff`, `dieudonne1_isBiderMatrix_iff`, `dieudonne1_bideriv_iff`, `dieudonne1_mem_range_innerBideriv_iff`, `dieudonne1_bider_finrank`, `erratum_example_2_7_dieudonne1_source_matrix_invalid` | Repaired (see Notes) |
| Section 3.1 (lines 302–366): 1D and 2D Leibniz algebras `L₁, L₂` | `oneDim_table_isAbelian`, `oneDim_isAbelian`, `twoDimL1_isSymmetric`, `twoDimL1_isNilpotent`, `twoDimL2_not_isSymmetric`, `twoDimL2_isSolvable`, `twoDimL1_bideriv_iff`, `twoDimL1_mem_range_innerBideriv_iff`, `twoDimL2_bideriv_iff`, `twoDimL2_innerBideriv_surjective`, `twoDimL1_bider_finrank`, `twoDimL2_bider_finrank` | Formalized |
| Remark 3.1 (lines 407–425): commutator matrix equations | `isDerivation_iff_comm_rightMul`, `isAntiDerivation_iff_comm_rightMul`, `isDerMatrix_iff_comm_adMatrix`, `isAntiDerMatrix_iff_comm_adMatrix` | Formalized |
| Theorem 3.2 (lines 427–572): `Bider(L)` & dimensions for 3D algebras | `threeDimL1_bideriv_iff` .. `threeDimL15_bideriv_iff`, `theorem_3_2_classification`, `threeDimL1_bider_finrank` .. `threeDimL15_bider_finrank`, `threeDim_bider_finrank_bounds` | Repaired in `L₂(α)`, `L₅`, `L₈`, `L₁₃` (see Notes) |
