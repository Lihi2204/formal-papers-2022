# Formalization of `arxiv-2212.00274`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Set-theoretical solutions to the Hom-Yang-Baxter equation and Hom-cycle sets*
- **Author(s)**: Kaiqiang Zhang, Xiankun Du
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2212.00274 (`arXiv:2212.00274v1`); arXiv math.RA (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

Classical Yang--Baxter, left quasigroup, and $\Delta$-bijective magma foundations come from
`PaperLib.Algebra.YangBaxter.LeftQuasigroup`, while every paper-specific definition, theorem,
categorical isomorphism, example, counterexample, and separation witness lives strictly inside
`namespace Papers.arxiv_2212_00274` across eleven focused modules under
`Papers/arxiv-2212.00274/`:

| Module | Scope | Lines |
| :--- | :--- | ---: |
| `Papers/arxiv-2212.00274/Defs.lean` | Core definitions, predicates, typeclasses, and morphism structures (`IsHomQuadratic`, `IsHYBESolution`, `IsLNDIHYBESolution`, `IsNDIHYBESolution`, `HomLeftQuasigroup`, `HomCycleSet`, `twistOp`, `IsImCycleSet`) | 323 |
| `Papers/arxiv-2212.00274/Preliminaries.lean` | 1-to-1 recalls of Section 2 classical Yang--Baxter, left quasigroup, and $\Delta$-bijective theorems (Lemma 2.1, Theorems 2.2--2.3, Lemma 2.4, Shcherbacov remarks, Corollary 2.8, Theorem 2.9, Lemmas 2.10--2.11, Theorem 2.12), plus `HomQuadraticEquiv`, Corollary 2.5, and basic set-theoretic HYBE lemmas | 390 |
| `Papers/arxiv-2212.00274/LinearSolution.lean` | Component-map HYBE characterization (Lemma 3.4), linear HYBE on $V \otimes_R V$ (Definition 3.1), basis extension and restriction correspondence over commutative semirings and fields (Theorem 3.3), and separation witnesses | 628 |
| `Papers/arxiv-2212.00274/InvolutiveExamples.lean` | Isomorphism invariance and swap-conjugation symmetry $\tau \circ r \circ \tau$ for LNDI/NDI HYBE solutions, Examples 3.5--3.8, compiling counterexamples (`ex35_fin1_counterexample`, `ex38_fin4_counterexample`), and sharp repairs | 441 |
| `Papers/arxiv-2212.00274/InvolutiveSolution.lean` | Six- and five-condition characterizations (Theorems 3.9, 3.11), $\alpha^2$-commutation (Corollary 3.10), constant-$\alpha$ characterization (Example 3.12), and separation witnesses | 571 |
| `Papers/arxiv-2212.00274/HomLeftQuasigroup.lean` | `HomLeftQuasigroup`, `HomLeftQuasigroupHom`, `HomLeftQuasigroupEquiv` API, Lemma 2.6, categories `HomLeftQuasigroupCat` and `LNDIHomQuadCat`, and strict categorical isomorphism $\mathsf{HQS} \simeq \mathsf{HQG}$ (Theorem 2.7) | 614 |
| `Papers/arxiv-2212.00274/HomCycleSet.lean` | `HomCycleSet` bridge, categories `HomCycleSetCat` and `LNDIHomBraidCat`, strict categorical isomorphism $\mathsf{S}_{\mathrm{hybe}} \simeq \mathsf{HCS}$ (Theorem 4.2), two-equation and TFAE characterizations (Theorems 4.3, 4.10; Lemmas 4.8--4.9), and Examples 4.4--4.6 | 655 |
| `Papers/arxiv-2212.00274/DualHomCycleSet.lean` | Non-degeneracy equivalence (Theorem 4.11), strict categorical isomorphism $\mathsf{ndiS}_{\mathrm{hybe}} \simeq \mathsf{ndHCS}$ (Corollary 4.12), Bonatto's dual Hom-cycle set `HomCycleSet.dual` (Theorem 4.13), order-$4$ square-free degenerate counterexample (Example 4.14), and witnesses | 508 |
| `Papers/arxiv-2212.00274/AffineHomCycleSet.lean` | Affine operations $x \cdot y = \varphi(x) + \psi(y)$ on Abelian groups and modules (Example 4.7), $3 \times 3$ matrix twist counterexample over commutative rings with $2 \neq 0$ and fields of $\mathrm{char}(F) \neq 2$ (Example 5.8, Remark 5.12), and witnesses | 786 |
| `Papers/arxiv-2212.00274/Twist.lean` | Twist endofunctor $T : \mathsf{HQG} \to \mathsf{HQG}$, im-cycle sets and range characterization, Theorems 5.1--5.5, Corollaries 5.2--5.3 and 5.9, Lemma 5.6 (with `ZMod 2` proof-text counterexample), Remarks 5.7 and 5.10, and witnesses | 644 |
| `Papers/arxiv-2212.00274/TwistQuad.lean` | Twisted LNDI Hom-quadratic sets $S \circ T \circ G$ (Theorem 5.11, Remark 5.12), iterate-shift equivalence (Lemma 5.13, Corollary 5.14), and range-restriction YBE bridge (Theorem 5.15) | 505 |
| `Papers/arxiv-2212.00274.lean` | Umbrella module re-exporting all eleven paper modules and `PaperLib.Algebra.YangBaxter.LeftQuasigroup` | 82 |

## Source Correspondence

All declarations below reside in `namespace Papers.arxiv_2212_00274` (`arXiv:2212.00274v1`,
`20221201.tex`):

| Source item (`20221201.tex`) | Module & main declaration(s) | Status |
| :--- | :--- | :--- |
| Lemma 2.1 (Eqs. (2.1)--(2.3)) | `Preliminaries`: `involutive_iff_ybeLeft_ybeRight`, `isLeftNondegenerate_involutive_iff_ybeRight` | Faithful (recalled from `PaperLib`) |
| Theorem 2.2 | `Preliminaries`: `isYBESolution_iff_ybeLeft_ybeRight`; `LinearSolution`: `isHYBESolution_id_right_iff_ybeLeft_ybeRight` | Faithful |
| Theorem 2.3 | `Preliminaries`: `isLeftNondegenerate_isYBESolution_iff_of_involutive`; `InvolutiveSolution`: `isLNDIHYBESolution_id_iff` | Faithful |
| Lemma 2.4 | `Preliminaries`: `isSolHom_iff_ybeLeft_and_ybeRight`, `isSolHom_tfae` | Faithful (recalled from `PaperLib`) |
| Corollary 2.5 | `Preliminaries`: `isHomQuadratic_iff_ybeLeft_ybeRight` | Faithful |
| Shcherbacov image remarks (lines 202--204) | `Preliminaries`: `isLeftQuasigroup_range`, `exists_mulHom_surjective_not_isLeftQuasigroup` | Faithful (recalled from `PaperLib`) |
| Lemma 2.6 (lines 222--225) | `HomLeftQuasigroup`: `isHomQuadraticHom_iff_homLeftQuasigroupHom`, `isHomQuadraticHom_iff_leftPerm_symm`, `HomLeftQuasigroup.isHomQuadraticHom_toQuad_iff` | Faithful |
| Theorem 2.7 | `HomLeftQuasigroup`: `lndiHomQuadEquivHomLeftQuasigroup` (strict $G \circ S = \mathrm{Id}$, $S \circ G = \mathrm{Id}$) | Faithful |
| Corollary 2.8 | `Preliminaries`: `lndiQuadEquivLeftQuasigroup` | Faithful (recalled from `PaperLib`) |
| Theorem 2.9 | `Preliminaries`: `lndiBraidEquivCycleSet` | Faithful (recalled from `PaperLib`) |
| Lemma 2.10 (Eqs. (2.4)--(2.5)) | `Preliminaries`: `isDeltaBijective_iff_exists_dual`, `isDeltaBijective_existsUnique_dual`, `magmaDiagEquiv_symm_apply` | Faithful (recalled from `PaperLib`) |
| Lemma 2.11 | `Preliminaries`: `isDeltaBijective_bijective_sq` | Faithful (recalled from `PaperLib`) |
| Theorem 2.12 (lines 329--334) | `Preliminaries`: `ndiBraidEquivNDCycleSet` | Faithful (recalled from `PaperLib`) |
| Definition 3.1 (lines 342--349) | `LinearSolution`: `LinearHYBE.homTensor12`, `LinearHYBE.homTensor23`, `LinearHYBE.IsHYBESolution` | Generalizes (comm. semirings) |
| Definition 3.2 (lines 354--365) | `Defs` / `Preliminaries`: `homMap12`, `homMap23`, `IsHYBESolution`, `isHYBESolution_id_right_iff` | Faithful |
| Theorem 3.3 (lines 373--384) | `LinearSolution`: `LinearHYBE.isHYBESolution_iff_of_basis_ext`, `LinearHYBE.existsUnique_isHYBESolution_of_mapsTo_basis`, `LinearHYBE.isHYBESolution_iff_of_basis_ext_field`, `LinearHYBE.existsUnique_isHYBESolution_of_mapsTo_basis_field` | Generalizes (nontrivial comm. semirings + fields) |
| Lemma 3.4 | `LinearSolution`: `isHYBESolution_iff_ybeLeft_ybeRight`, `isHYBESolution_iff_ybeLeft_ybeRight_forall` | Faithful |
| Example 3.5 (lines 404--408) | `Preliminaries`: `isHYBESolution_id_left_iff`; `InvolutiveExamples`: `ex35_fin1_counterexample`, `not_forall_bijective_ybeLeft_id`, `not_forall_bijective_ybeRight_id` | Clarified with sharp repair (see `## Formalization Notes`) |
| Example 3.6 (lines 410--415) | `InvolutiveExamples`: `IsHomQuadratic.isHYBESolution_prodMap_comp`, `IsHomQuadratic.isHYBESolution_prodMap_comp_iff` | Faithful |
| Example 3.7 (lines 417--420) | `InvolutiveExamples`: `isNDIHYBESolution_swap` | Faithful |
| Example 3.8 | `InvolutiveExamples`: `isHYBESolution_permQuad_iff`, `ex38_fin4_counterexample`, `isHYBESolution_permQuad_iff_comm`, `isLNDIHYBESolution_permQuad_iff` | Clarified with sharp repair (see `## Formalization Notes`) |
| Theorem 3.9 | `InvolutiveSolution`: `isLNDIHYBESolution_iff_six_perm`, `isLNDIHYBESolution_iff_six_of_bijective` | Faithful |
| Corollary 3.10 | `InvolutiveSolution`: `IsLNDIHYBESolution.ybeLeft_comp_hom_eq_sq`, `IsLNDIHYBESolution.ybeLeft_comp_sq_comm` | Faithful |
| Theorem 3.11 | `InvolutiveSolution`: `isLNDIHYBESolution_iff_five_perm`, `isLNDIHYBESolution_iff_five_of_bijective` | Faithful |
| Example 3.12 | `InvolutiveSolution`: `isLNDIHYBESolution_of_const_iff` | Faithful |
| Definition 4.1 (Eqs. (4.1)--(4.3), lines 670--678) | `Defs`: `HomCycleSet`, `IsHomCycleSet`, `IsHomCycleSetMul` | Faithful |
| Theorem 4.2 | `HomCycleSet`: `lndiHomBraidEquivHomCycleSet` | Faithful |
| Theorem 4.3 (Eqs. (4.4)--(4.5)) | `HomCycleSet`: `HomLeftQuasigroup.isHomCycleSet_iff_sq_comm`, `isHomCycleSetMul_iff_sq_comm_of_isHomLeftQuasigroupMul` | Faithful |
| Examples 4.4--4.6 (lines 746--761) | `HomCycleSet`: `isHomCycleSetMul_const_left_iff`, `HomLeftQuasigroup.isHomCycleSet_of_const_iff`, `isHomCycleSetMul_rightZero`, `toQuad_ofIsHomCycleSetMul_rightZero` | Faithful |
| Example 4.7 | `AffineHomCycleSet`: `affineOp`, `isHomCycleSetMul_affineOp_iff`, `isHomCycleSetMul_affineOp_linear_iff` | Faithful |
| Lemma 4.8 (Eq. (4.6)) | `HomCycleSet`: `HomLeftQuasigroup.mul_hom_sq_mul_hom_eq` | Faithful |
| Lemma 4.9 | `HomCycleSet`: `HomLeftQuasigroup.hom_cycle_eqs_tfae` | Faithful |
| Theorem 4.10 (lines 807--815) | `HomCycleSet`: `HomLeftQuasigroup.isHomCycleSet_iff_sq_and_eq₁`, `isHomCycleSet_iff_sq_and_eq₂`, `isHomCycleSet_iff_sq_and_eq₃`, `isHomCycleSet_iff_sq_and_or` | Faithful |
| Theorem 4.11 | `DualHomCycleSet`: `HomCycleSet.isDeltaBijective_iff_isNDIHYBESolution`, `isDeltaBijectiveMul_iff_isNDIHYBESolution_of_isHomCycleSetMul` | Faithful |
| Corollary 4.12 | `DualHomCycleSet`: `ndiHomBraidEquivNDHomCycleSet` | Faithful |
| Theorem 4.13 | `DualHomCycleSet`: `HomCycleSet.dual`, `HomCycleSet.isHomCycleSetMul_deltaDualOp`, `HomCycleSet.instIsDeltaBijectiveDual` | Faithful |
| Example 4.14 | `DualHomCycleSet`: `ex4orderOp`, `ex4orderHom`, `isHomCycleSetMul_ex4order`, `ex4orderOp_self`, `ex4order_diag_collision`, `not_isDeltaBijectiveMul_ex4order` | Faithful |
| Twist & im-cycle sets (Eqs. (5.1)--(5.2), lines 906--930) | `Defs` / `Twist`: `twistOp`, `HomLeftQuasigroup.twist`, `homLeftQuasigroupTwist`, `IsImCycleSet`, `IsImCycleSetMul`, `HomLeftQuasigroup.isImCycleSet_iff_isCycleSetMul_range` | Faithful |
| Theorem 5.1 | `Twist`: `HomLeftQuasigroup.isImCycleSet_iff_isHomCycleSet_twist`, `isImCycleSetMul_iff_isHomCycleSetMul_twistOp` | Faithful |
| Corollary 5.2 (lines 963--965) | `Twist`: `HomLeftQuasigroup.isHomCycleSet_twist_of_isImCycleSet`, `isHomCycleSetMul_twistOp_of_isImCycleSetMul` | Faithful |
| Corollary 5.3 | `Twist`: `isHomCycleSetMul_twistOp_of_isCycleSetMul`, `cycleSet_isHomCycleSetMul_twistOp_of_endo` | Faithful |
| Theorem 5.4 | `Twist`: `HomCycleSet.isImCycleSet_twist`, `isImCycleSetMul_twistOp_of_isHomCycleSetMul` | Faithful |
| Theorem 5.5 | `Twist`: `HomCycleSet.isDeltaBijective_twist`, `HomCycleSet.deltaDualOp_twist_apply` | Faithful |
| Lemma 5.6 | `Twist`: `HomLeftQuasigroup.isDeltaBijective_twist_of_const`, `HomLeftQuasigroup.isDeltaBijective_twist_of_subsingleton_range`, `zmod2_const_homLeftQuasigroup_not_rightZero` | Faithful (proof note in `## Formalization Notes`) |
| Remark 5.7 (lines 1030--1036) | `Twist`: `isImCycleSetMul_ex4order`, `not_exists_equiv_twist_ex4order`, `not_exists_homCycleSet_equiv_twist_ex4order`, `not_exists_imCycleSet_equiv_twist_ex4order` | Faithful |
| Example 5.8 | `AffineHomCycleSet`: `ex58_counterexample_of_ringChar_ne_two`; `Twist`: `twistOp_ex58Op`, `twistOp_ex58TwistedOp`, `exists_homCycleSet_twist_not_isHomCycleSet` | Generalizes (comm. rings with $2 \neq 0$ + fields) |
| Corollary 5.9 | `Twist`: `HomCycleSet.bijective_hom_mul_self` | Faithful |
| Remark 5.10 (lines 1069--1073) | `Twist`: `ex4order_converse_counterexample` | Faithful |
| Theorem 5.11 (Eqs. (5.4)--(5.5), lines 1082--1104) | `TwistQuad`: `lndiHomQuadTwist`, `twistQuad_apply`, `IsLNDIHYBESolution.twistQuad_apply` | Faithful |
| Remark 5.12 (lines 1107--1109) | `AffineHomCycleSet`: `not_isHYBESolution_ex58Quad_of_ringChar_ne_two`; `TwistQuad`: `twistQuad_ex58TwistedQuad`, `exists_isLNDIHYBESolution_twist_not_isHYBESolution` | Generalizes (comm. rings with $2 \neq 0$ + fields) |
| Lemma 5.13 | `TwistQuad`: `comp_prodMap_iterate_iff` | Faithful |
| Corollary 5.14 (lines 1144--1150) | `TwistQuad`: `IsLNDIHYBESolution.comp_prodMap_sq_hom` | Faithful |
| Theorem 5.15 (lines 1151--1173) | `TwistQuad`: `twistQuad_restrictRange_of_isHYBESolution`, `isHYBESolution_twistQuad_iff`, `isLNDIHYBESolution_twistQuad_iff`, `isLNDIHYBESolution_twistQuad_of_isYBESolution` | Faithful |

## Formalization Notes

During formalization of `20221201.tex` (`arXiv:2212.00274v1`), two
minor statement-level clarifications in Section 3 were encountered and resolved with compiling
counterexamples (under standard Lean axioms) and sharp repairs, together with a few typographical
and proof-text observations that leave all main theorem statements unaffected:

1. **Example 3.5 (`20221201.tex:404-408`, `arXiv:2212.00274v1`) — singleton boundary case**:
   Under the standing hypothesis that $X$ is nonempty, Example 3.5 asserts that for any idempotent
   map $\alpha : X \to X$, $(X, \mathrm{id}_{X \times X}, \alpha)$ is "neither left nor right
   non-degenerate." On a nonempty singleton set $X = \mathrm{Fin}\,1$ with $\alpha = \mathrm{id}$,
   the constant maps $\lambda_0$ and $\rho_0$ are trivially bijective, as proved in
   `Papers.arxiv_2212_00274.ex35_fin1_counterexample` (`InvolutiveExamples.lean`). The sharp
   criterion is proved in `forall_bijective_ybeLeft_id_iff_subsingleton` and
   `forall_bijective_ybeRight_id_iff_subsingleton`: both non-degeneracy properties fail if and only
   if `[Nontrivial X]` (`not_forall_bijective_ybeLeft_id`, `not_forall_bijective_ybeRight_id`).

2. **Example 3.8 (`20221201.tex:422-425`, `arXiv:2212.00274v1`) — forward
   commutation criterion**: Example 3.8 states that $r(x, y) = (f(y), g(x))$ yields a solution
   $(X, r, \alpha)$ to HYBE if and only if $\alpha, f, g$ pairwise commute. The forward implication
   does not hold without an additional hypothesis on $\alpha$: on $X = \mathrm{Fin}\,4$ with
   $f = (1\;2)$, $g = (2\;3)$, and $\alpha \equiv 0$, both sides of HYBE evaluate to $(0, 0, 0)$
   and $\alpha$ commutes with $f$ and $g$, yet $f \circ g \neq g \circ f$
   (`Papers.arxiv_2212_00274.ex38_fin4_counterexample`, `InvolutiveExamples.lean`). The exact
   unconditional equivalence is $\alpha \circ f = f \circ \alpha \wedge \alpha \circ g = g \circ \alpha
   \wedge \alpha \circ f \circ g = \alpha \circ g \circ f$ (`isHYBESolution_permQuad_iff`), which
   reduces to pairwise commutation under `Function.Injective α ∨ Function.Surjective α`
   (`isHYBESolution_permQuad_iff_comm`). The second sentence of Example 3.8 (left non-degenerate
   involutive case) holds unconditionally (`isLNDIHYBESolution_permQuad_iff`).

3. **Typographical and proof-text observations (no theorem statement repair required)**:
   - **Section 2 (`20221201.tex:217`)**: The definition of a morphism of left Hom-quasigroups
     prints $\alpha f = f \alpha'$ rather than $f \alpha = \alpha' f$ (as used in Lemma 2.6 and
     Theorem 2.7); formalized with $f(\alpha(x)) = \alpha'(f(x))$
     (`HomLeftQuasigroupHom.map_hom'`).
   - **Section 2 (`20221201.tex:228`)**: The labels $\mathsf{HQG}$ and $\mathsf{QG}$ are swapped in
     one sentence ("$\mathsf{HQG}$ is a full subcategory of $\mathsf{QG}$"); elsewhere in the paper
     $\mathsf{QG}$ denotes left quasigroups and $\mathsf{HQG}$ denotes left Hom-quasigroups.
   - **Section 3 (`20221201.tex:380`)**: In Theorem 3.3(2), the linear extension $R$ of $r$ is
     printed as $R : V \to V$ instead of $R : V \otimes V \to V \otimes V$.
   - **Section 5, proof of Lemma 5.6 (`20221201.tex:1024-1028`)**: Line 1024
     claims that if $\alpha(X) = \{\theta\}$ in a left Hom-quasigroup then $\theta$ is a right zero
     of $X$ (counterexample on $(\mathbb{Z}/2\mathbb{Z}, +)$ with $\alpha \equiv 0$ in
     `Papers.arxiv_2212_00274.zmod2_const_homLeftQuasigroup_not_rightZero`), and line 1028 omits
     the coordinate swap $\tau$ in $\Delta' = (\sigma_\theta \times \sigma_\theta) \circ \tau$.
     Lemma 5.6 itself holds unconditionally (`HomLeftQuasigroup.isDeltaBijective_twist_of_const`).
   - **Section 5, proof of Theorem 5.15 (`20221201.tex:1166`)**: Line 1166 prints
     $S(X, r, \alpha) = (X, \cdot, \alpha)$ instead of $G(X, r, \alpha) = (X, \cdot, \alpha)$.
