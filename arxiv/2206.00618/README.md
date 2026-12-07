# Finding Global Solutions for a Class of Possibly Nonconvex QCQP Problems Through the S-Lemma

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *Finding global solutions for a class of possibly nonconvex QCQP problems through the S-lemma*
- **Authors**: Ewa M. Bednarczuk and Giovanni Bruccola
- **Source**: `arXiv:2206.00618v1` (2022) — <https://arxiv.org/abs/2206.00618>

## Source & Attribution

- **Title**: Finding global solutions for a class of possibly nonconvex QCQP problems through the S-lemma
- **Authors / Creators**: Ewa M. Bednarczuk, Giovanni Bruccola
- **Copyright**: Copyright © 2022 Ewa M. Bednarczuk and Giovanni Bruccola (retained under CC BY 4.0)
- **Source**: [arXiv:2206.00618v1](https://arxiv.org/abs/2206.00618) (`arXiv:2206.00618`, math.OC, 2022-06-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this adapted formalization are provided
  without warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2206_00618.lean`,
  `Papers/arxiv_2206_00618/*.lean`, and `Papers/arxiv_2206_00618/README.md`) is an AI-generated
  adaptation translating the definitions, theorems, and proofs of `arXiv:2206.00618v1` into Lean 4.
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview & Source Correspondence

| Module | Sections / Results | Main Formalized Content |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2206_00618/Defs.lean) | Sec. 1–2 (`(QCQP)`, `(S-QCQP)`, Def. 2) | Quadratic functionals (`QuadFunc`, `ScalarQuadFunc`), general and scalar QCQP problem formulations (`QCQP`, `ScalarQCQP`, `QCQP.IsScalar`), and hyperplane separation (`HyperplaneSeparates`, `HyperplaneProperlySeparates`) |
| [Preliminaries.lean](Papers/arxiv_2206_00618/Preliminaries.lean) | Sec. 1–2 (Thms. 1–3, Def. 1) | Algebraic operations and Fréchet calculus for `QuadFunc` (`QuadFunc.hasFDerivAt_eval`, `QuadFunc.convexOn_eval_iff`), Yakubovich's S-Lemma (`yakubovich_sLemma`), generalized S-Lemma alternative (`GenSAlternative`, `not_both_genSAlternative`), and first/second-order Fermat rules (`fermat_first_order`, `fermat_second_order`, `hessianMatrix`, `fermat_second_order_posSemidef`, `fermat_convex_iff`) |
| [ConvexSeparation.lean](Papers/arxiv_2206_00618/ConvexSeparation.lean) | Sec. 2 (Thms. 4–5) | Rockafellar proper convex separation via relative and topological interiors (`exists_hyperplaneProperlySeparates_iff_disjoint_intrinsicInterior`, `affineSpan_eq_top_iff_nonempty_interior`, `exists_hyperplaneProperlySeparates_iff_disjoint_interior`, `exists_hyperplaneProperlySeparates_iff_disjoint_interior_of_affineSpan_eq_top`) |
| [Brickman.lean](Papers/arxiv_2206_00618/Brickman.lean) | Sec. 6 (Brickman) | Brickman's spherical joint-range convexity theorem (`convex_sphere_quadFormPair`) and non-diagonal `3 × 3` witness (`exists_brickman_sphere_pair_witness`) |
| [GeneralQCQP.lean](Papers/arxiv_2206_00618/GeneralQCQP.lean) | Sec. 3 (Thms. 6–7, Asm. 3) | Epigraph image cone (`omegaSet`, `QCQP.omegaZero`), generalized S-Lemma under convexity of $\Omega_0$ (`generalized_sLemma_of_convex_omegaSet`), Fritz-John and KKT global optimality characterization (`QCQP.IsFritzJohn`, `QCQP.IsKKT`, `QCQP.exists_isFritzJohn_of_isGlobalMin`, `QCQP.exists_isKKT_of_isGlobalMin`, `QCQP.isGlobalMin_of_isKKT`, `QCQP.isGlobalMin_iff_exists_isKKT`), active witness (`exists_qcqp_kkt_active_witness`), and interior-minimizer counterexample (`exists_qcqp_globalMin_unique_zero_kkt_multiplier`) |
| [ScalarQCQP.lean](Papers/arxiv_2206_00618/ScalarQCQP.lean) | Sec. 4 (Thms. 8–9, Rems. 1–3) | Convexity of $\Omega_0$ for scalar QCQP with $m + 1 < n$ (`convex_omegaSet_of_scalar`, `QCQP.convex_omegaZero_of_isScalar`), Remarks 1–3 (`ScalarQuadFunc.eval_eq_affine_of_quadCoeff_eq_zero`, `rem2_rank_full_eq`, `exists_rem2_perp_not_on_sphere`, `rem2_opposite_quad_sphere`, `rem2_collinear_basis`, `exists_rem2_part3_written_formula_counterexample`), and necessary/sufficient Fritz-John, KKT, and scalar-KKT characterization (`QCQP.isGlobalMin_iff_exists_isKKT_of_isScalar`, `ScalarQCQP.IsScalarKKT`, `ScalarQCQP.isGlobalMin_of_isScalarKKT`, `ScalarQCQP.isGlobalMin_iff_exists_isScalarKKT`) |
| [SDPRelaxation.lean](Papers/arxiv_2206_00618/SDPRelaxation.lean) | Sec. 5 (Thms. 10–11, Rems. 4–5) | Shor `(SDP)` and Ben-Tal–den Hertog `(SDP2)` relaxations (`shorMatrix`, `QCQP.IsSDPGlobalMin`, `QCQP.sdp_lower_bound`, `DiagQCQP.IsBenSDPGlobalMin`, `DiagQCQP.isBenSDPGlobalMin_iff_exists_isSDPGlobalMin`, `DiagQCQP.sdp_exact_of_benSDP_exact`, `QCQP.sdp_exact_of_isDiagonal_benSDP_exact`), exactness for S-QCQP under $m + 1 < n$ and Slater (`ScalarQCQP.benSDP_exact`, `ScalarQCQP.sdp_exact`), rank-one recovery for $\nu > 0$ (`ScalarQCQP.benSDP_exact_of_isBenSDPKKT_pos`, `ScalarQCQP.benSDP_exact_of_isBenSDPKKT_exists_pos`), and `+ c_J` objective counterexample (`exists_written_benSDP_obj_ne_sqcqp_obj`) |
| [SOCPRelaxation.lean](Papers/arxiv_2206_00618/SOCPRelaxation.lean) | Sec. 5 (Thm. 12) | Lorentz `(SOCP)` reformulation (`socLift`, `sq_le_iff_mem_secondOrderCone`, `ScalarQCQP.benSDP_iff_socp`, `ScalarQCQP.socp_isGlobalMin_iff_benSDP_isGlobalMin`, `ScalarQCQP.socp_exact`) and factor-2 linear-term counterexample (`exists_written_socp_not_equiv_benSDP`) |
| [TwoConstraintPencil.lean](Papers/arxiv_2206_00618/TwoConstraintPencil.lean) | Sec. 6 (Thm. 13) | Polyak's homogeneous joint-range convexity (`convex_cone_homogQuadTriple_of_posDef`), Jeyakumar–Lee–Li 2-constraint definite homogenized pencil KKT characterization (`QCQP.exists_isFritzJohn_of_posDef_homogPencil`, `QCQP.exists_isKKT_of_posDef_homogPencil`, `QCQP.isGlobalMin_iff_exists_isKKT_of_posDef_homogPencil`), active witness (`exists_jeyakumar_m2_witness`), and interior zero-multiplier counterexample (`exists_jeyakumar_m2_zero_kkt_multiplier`) |
| [ProjectionP1.lean](Papers/arxiv_2206_00618/ProjectionP1.lean) | Sec. 6 (Rem. 6, Ex. 14, `(P1)`) | Strong-convexity projection problem `(P1)`, center shift (`P1Problem.shiftCenter`), attainment (`P1Problem.exists_globalMin_of_feasible`), KKT equivalence (`P1Problem.isGlobalMin_iff_exists_isKKT`, `P1Problem.kkt_multiplier_ne_zero_of_not_isFeasible_center`), scalar definite-pencil Schur characterization (`posDef_homogMatrix_scalar_iff`, `ScalarQCQP.isGlobalMin_iff_exists_isKKT_of_posDef_homogPencil`), and Locatelli's 1D non-exactness counterexample (`locatelli_example_sdp2_not_exact`) |
| [TwoConstraintsOneActive.lean](Papers/arxiv_2206_00618/TwoConstraintsOneActive.lean) | Sec. 6.1.1 (Thm. 15, Rem. 7) | Single-active-constraint KKT solutions for `(P1)` with $z = 0$: singular $w = 0$ (`p1_isKKTZeroCenter_single_w_zero_iff`, `p1_one_active_w_zero`, `exists_solution_w0_system_of_le`, `norm_sq_leastSquares_le_of_sphere_halfspace_nonpos`, `p1_one_active_w_zero_of_leastSquares`), nonsingular $w > 0$ (`p1_one_active_w_pos`, `p1_one_active_quadratic_roots_iff`, `exists_one_active_distinct_roots_of_pos_discriminant`, `p1_one_active_w_pos_of_quadCoeff_zero`, `no_pos_one_active_of_quadCoeff_zero_of_const_nonpos`), and Section 6.1.1 counterexamples (`exists_one_active_linear_paper_counterexample`, `exists_one_active_zero_discriminant_no_root`, `exists_w0_system_feasible_hyperplane_disjoint_pos`) |
| [TwoConstraintsBothActive.lean](Papers/arxiv_2206_00618/TwoConstraintsBothActive.lean) | Sec. 6.1.2 (Thms. 16–17) | Two-active-constraint KKT analysis for `(P1)` with $z = 0$: strict positivity of both multipliers (`exists_kkt_both_active`), $w > 0$ under linear independence (`w_pos_of_linearIndependent_isKKTZeroCenter`), exact polynomial-linear system (`p1_two_active_polynomial_system_iff`, `p1_two_active_globalMin_of_exact_system`, `exists_exact_two_active_system_of_no_single_active`), and Eq. (6.9) counterexamples (`exists_wpos_system_paper_counterexample`, `exists_wpos_system_written_a2_zero_infeasible_counterexample`, `exists_wpos_system_written_infeasible_counterexample`) |
| [../arxiv_2206_00618.lean](Papers/arxiv_2206_00618/) | Umbrella export | Public re-export of all paper submodules |

## Formalization Notes

All section, theorem, equation, and line references below refer to the compiled source
`BednarczukBruccola.tex` (`arXiv:2206.00618v1`).

### 1. Nonnegative KKT Multipliers at Interior Global Minima

- **Source location**: Section 1 (Assumption 2, line 157), Section 3 (Theorem 7, lines 471 and 505),
  Section 4 (Theorem 9, lines 751–761), and Section 6 (Theorem 13, line 1016; `(KKT-P1)`, line 968;
  `(KKT-P10)`, line 990) of `arXiv:2206.00618v1`.
- **Discrepancy**: The KKT characterizations state the existence of a nonzero multiplier vector
  $\gamma \in \mathbb{R}_+^m \setminus \{\mathbf{0}_m\}$. However, whenever a global minimizer $x^*$
  lies in the strict interior of the feasible region ($f_k(x^*) < 0$ for all $k = 1, \dots, m$),
  complementarity $\gamma_k f_k(x^*) = 0$ forces $\gamma = \mathbf{0}_m$ to be the unique KKT
  multiplier, even when $A_J \succ 0$, Slater's condition holds, and $m + 1 < n$ (or a definite
  pencil $\gamma_1 H_1 + \gamma_2 H_2 \succ 0$ holds).
- **Lean counterexamples**:
  - `Papers.arxiv_2206_00618.exists_qcqp_globalMin_unique_zero_kkt_multiplier`
    (`Papers/arxiv_2206_00618/GeneralQCQP.lean`): 3-variable, 1-constraint strictly convex S-QCQP
    ($J(x) = \|x\|^2$, $f_1(x) = \|x\|^2 - 1 \le 0$) satisfying Slater's condition at $0$,
    Assumption 2, convex $\Omega_0$, and global optimality at $x^* = 0$, where $\gamma = 0$ is the
    unique KKT multiplier and no $\gamma \neq 0$ satisfies KKT.
  - `Papers.arxiv_2206_00618.exists_jeyakumar_m2_zero_kkt_multiplier`
    (`Papers/arxiv_2206_00618/TwoConstraintPencil.lean`): 3-variable, 2-constraint S-QCQP
    ($J(x) = \|x\|^2$, $f_1(x) = \|x\|^2 - 1 \le 0$, $f_2(x) = \|x\|^2 - 2 \le 0$) satisfying
    Slater's condition at $0$, Assumption 2, and $3 H_1 - 2 H_2 = I_4 \succ 0$, where $x^* = 0$
    is globally optimal and $\gamma = 0$ is the unique KKT multiplier.
- **Repaired formalization**: `QCQP.exists_isKKT_of_isGlobalMin` and
  `QCQP.isGlobalMin_iff_exists_isKKT` (`GeneralQCQP.lean`),
  `QCQP.isGlobalMin_iff_exists_isKKT_of_isScalar` and `ScalarQCQP.isGlobalMin_iff_exists_isScalarKKT`
  (`ScalarQCQP.lean`), `QCQP.isGlobalMin_iff_exists_isKKT_of_posDef_homogPencil`
  (`TwoConstraintPencil.lean`), and `P1Problem.isGlobalMin_iff_exists_isKKT` (`ProjectionP1.lean`)
  require only $\gamma \in \mathbb{R}_+^m$ ($\forall k,\, 0 \le \gamma_k$). In Section 6.1,
  `P1Problem.kkt_multiplier_ne_zero_of_not_isFeasible_center` (`ProjectionP1.lean`) proves that
  when $\mathbf{0}_n \notin A$ (after center shift), $\gamma \neq \mathbf{0}_m$ does hold.

### 2. Orthogonality and Normalization in Remark 2(1) and Remark 2(3)

- **Source location**: Section 4, Remark 2(1) (line 717) and Remark 2(3) (lines 735–743) of
  `arXiv:2206.00618v1`.
- **Discrepancies**:
  1. In Remark 2(1), for $\lambda \in (0, 1)$, $\lambda x_v + (1 - \lambda) x_w \in \mathcal{S}^n$
     is equivalent to $x_v = x_w$ (since $\|\lambda x_v + (1-\lambda) x_w\|^2 = \lambda \|x_v\|^2 +
     (1-\lambda)\|x_w\|^2 - \lambda(1-\lambda)\|x_v - x_w\|^2$), rather than
     $\lambda x_v \perp (1 - \lambda) x_w$.
  2. In Remark 2(3), when $\tilde{x} = (\alpha_* \pm 1) m$ with $m = \lambda x_v + (1-\lambda) x_w \neq 0$,
     $\|\tilde{x}\|^2 = \lambda \|x_v\|^2 + (1-\lambda)\|x_w\|^2$ requires
     $|\alpha_* \pm 1| = \sqrt{\lambda \|x_v\|^2 + (1-\lambda)\|x_w\|^2} / \|m\|$, whereas line 741
     omits the square root in the numerator.
- **Lean formalization & counterexamples** (`Papers/arxiv_2206_00618/ScalarQCQP.lean`):
  - `Papers.arxiv_2206_00618.rem2_rank_full_eq` and
    `Papers.arxiv_2206_00618.exists_rem2_perp_not_on_sphere`.
  - `Papers.arxiv_2206_00618.rem2_collinear_basis` and
    `Papers.arxiv_2206_00618.exists_rem2_part3_written_formula_counterexample`.

### 3. Omitted Constant Term $c_J$ in `(SDP)`, Eq. (5.2), and `(SDP2)`

- **Source location**: Section 5 (Eq. (5.1), line 782; `(SDP)`, line 796; Eq. (5.2), line 809;
  `(SDP2)`, line 821; and Theorem 11 proof, line 885) of `arXiv:2206.00618v1`.
- **Discrepancy**: The written objectives of `(SDP)` and `(SDP2)` omit the constant
  term $+c_J$ present in $J(x) = x^T A_J x + 2 b_J^T x + c_J$, whereas Theorem 11 (line 885) states
  that the optimal value of `(SDP2)` coincides with $J(x^*)$.
- **Lean counterexample**: `Papers.arxiv_2206_00618.exists_written_benSDP_obj_ne_sqcqp_obj` in
  `Papers/arxiv_2206_00618/SDPRelaxation.lean` exhibits a 3-variable, 1-constraint S-QCQP
  ($J(x) = \|x\|^2 + 1$, $f_1(x) = \|x\|^2 - 1 \le 0$) with $x^* = 0$, $J(0) = 1$, and written
  relaxation value $0 \neq 1$.
- **Repaired formalization**: `QCQP.sdpObj` and `DiagQCQP.benSDPObj` include `P.obj.const`,
  yielding exact value equality in `ScalarQCQP.benSDP_exact`, `ScalarQCQP.sdp_exact`,
  `DiagQCQP.sdp_exact_of_benSDP_exact`, and `QCQP.sdp_exact_of_isDiagonal_benSDP_exact`
  (`Papers/arxiv_2206_00618/SDPRelaxation.lean`).

### 4. Omitted Factor $2$ on Linear Terms (and $c_J$) in `(SOCP)`

- **Source location**: Section 5, Theorem 12 (`(SOCP)`, lines 900–901, and identity on
  line 930) of `arXiv:2206.00618v1`.
- **Discrepancy**: Line 930 drops the factor of $2$ on $2\sum_{i=1}^n b_{ki} x_i$ when rewriting it
  as $\sum_{i=1}^n (a_k, a_k, b_{ki})^T \mathbf{x}_i$ (and similarly omits the factor of $2$ on
  $b_{Ji}$ and the constant $c_J$ in the objective at line 900).
- **Lean counterexample**: `Papers.arxiv_2206_00618.exists_written_socp_not_equiv_benSDP` in
  `Papers/arxiv_2206_00618/SOCPRelaxation.lean` constructs a 3-variable, 1-constraint S-QCQP
  ($J(x) = \|x\|^2$, $f_1(x) = \|x\|^2 + 2 x_0 - 2 \le 0$) where $(x, y) = ((1, 0, 0), (1, 0, 0))$
  belongs to the second-order cones and satisfies the written `(SOCP)` inequality without the
  factor of $2$ ($0 \le 0$), while failing `(SDP2)` feasibility ($1 > 0$).
- **Repaired formalization**: `ScalarQCQP.socpObj` and `ScalarQCQP.IsSOCPFeasible` include the
  factor `2` on `lin` and `P.obj.const` in the objective, yielding `ScalarQCQP.benSDP_iff_socp`,
  `ScalarQCQP.socp_isGlobalMin_iff_benSDP_isGlobalMin`, and `ScalarQCQP.socp_exact`
  (`Papers/arxiv_2206_00618/SOCPRelaxation.lean`).

### 5. Section 6.1.1 (Eq. (6.6), Eq. (6.7), and Remark 7)

- **Source location**: Section 6.1.1, Remark 7 (lines 1109–1122) and Eqs. (6.6)–(6.7)
  (lines 1136–1149) of `arXiv:2206.00618v1`.
- **Discrepancies**:
  1. In Remark 7 (Eq. (6.4), line 1113), the text concludes from $\mathbf{0}_n \notin A$
     that feasibility of Eq. (6.4) forces the hyperplane $b_2^T x = \alpha$ (where
     $\alpha := a_2 \frac{c_1}{a_1} - c_2$) to intersect or be tangent to $\|x\|^2 = -c_1 / a_1$.
     This necessity holds when $\alpha \le 0$ (`norm_sq_leastSquares_le_of_sphere_halfspace_nonpos`),
     but can fail when $\alpha > 0$ (where the half-space $b_2^T x \le \alpha$ contains the entire
     sphere even when $\|\bar{x}\|^2 > -c_1/a_1$ and $\mathbf{0}_n \notin A$, as shown by
     `exists_w0_system_feasible_hyperplane_disjoint_pos`). Sufficiency of $\|\bar{x}\|^2 \le -c_1/a_1$
     (`exists_solution_w0_system_of_le`) holds unconditionally for all $\alpha \in \mathbb{R}$.
  2. Clearing denominators by $w^2 = (1 + 2\gamma_1 a_1)^2 \neq 0$ in Eq. (6.6) gives
     $a_1 (4 a_1 c_1 - \|b_1\|^2) \gamma_1^2 + (4 a_1 c_1 - \|b_1\|^2) \gamma_1 + c_1 = 0$, whose
     $\gamma_1$-discriminant is $(4 a_1 c_1 - \|b_1\|^2)^2 - 4 a_1 c_1 (4 a_1 c_1 - \|b_1\|^2) =
     \|b_1\|^2 (\|b_1\|^2 - 4 a_1 c_1)$. When $\|b_1\|^2 - 4 a_1 c_1 = 0$ with $a_1 \neq 0$, the
     equation reduces to $c_1 = 0$ ($1/(4a_1) \neq 0$), so for $c_1 > 0$ and $\|b_1\|^2 = 4 a_1 c_1$
     there is no root $\gamma_1$ with $w \neq 0$ (contrary to lines 1136–1138).
  3. In Eq. (6.7) (line 1148), solving $c_1 = \gamma_1 b_1^T b_1$ ($b_1 \neq 0$) gives
     $\gamma_1 = c_1 / (b_1^T b_1)$, whereas Eq. (6.7) writes the reciprocal
     $\gamma_1 = b_1^T b_1 / c_1$.
- **Lean formalization & counterexamples** (`Papers/arxiv_2206_00618/TwoConstraintsOneActive.lean`):
  - `Papers.arxiv_2206_00618.exists_solution_w0_system_of_le`,
    `Papers.arxiv_2206_00618.norm_sq_leastSquares_le_of_sphere_halfspace_nonpos`, and
    `Papers.arxiv_2206_00618.exists_w0_system_feasible_hyperplane_disjoint_pos`.
  - `Papers.arxiv_2206_00618.p1_one_active_quadratic_roots_iff`,
    `Papers.arxiv_2206_00618.exists_one_active_distinct_roots_of_pos_discriminant`, and
    `Papers.arxiv_2206_00618.exists_one_active_zero_discriminant_no_root`.
  - `Papers.arxiv_2206_00618.p1_one_active_w_pos_of_quadCoeff_zero`,
    `Papers.arxiv_2206_00618.no_pos_one_active_of_quadCoeff_zero_of_const_nonpos`, and
    `Papers.arxiv_2206_00618.exists_one_active_linear_paper_counterexample`.

### 6. Sign and Cross-Term Coefficient in the Two-Active-Constraint System Eq. (6.9)

- **Source location**: Section 6.1.2, Theorem 17 (Eq. (6.9), lines 1194, 1198–1200, 1243, and
  1267–1271) of `arXiv:2206.00618v1`.
- **Discrepancies**:
  1. When $a_2 = 0$, substituting $x^* = -\frac{1}{w}(\gamma_1 b_1 + \gamma_2 b_2)$ into
     $b_2^T x^* + c_2 = 0$ gives $-\frac{1}{w} b_2^T(\gamma_1 b_1 + \gamma_2 b_2) + c_2 = 0$,
     whereas lines 1194 and 1243 write $+\frac{1}{w} b_2^T(\gamma_1 b_1 + \gamma_2 b_2) + c_2 = 0$.
  2. In equation `(2.)` (lines 1198–1200 and 1267–1271), expanding
     $\|u\|^2 - \frac{w}{a_1} b_1^T u + w^2 \frac{c_1}{a_1} = 0$ with
     $w = 1 + 2\gamma_1 a_1 + 2\gamma_2 a_2$ cancels $2\gamma_1\gamma_2 b_1^T b_2$ and leaves the
     cross-term $+2\gamma_1\gamma_2\bigl(4 a_2 c_1 - \frac{a_2}{a_1}\|b_1\|^2\bigr)$, whereas the
     text prints $-2\gamma_1\gamma_2\bigl(\frac{a_2}{a_1}\|b_1\|^2 + 4 a_1 a_2\bigr)$.
- **Lean counterexamples** (`Papers/arxiv_2206_00618/TwoConstraintsBothActive.lean`):
  - `Papers.arxiv_2206_00618.exists_wpos_system_paper_counterexample`
  - `Papers.arxiv_2206_00618.exists_wpos_system_written_a2_zero_infeasible_counterexample`
  - `Papers.arxiv_2206_00618.exists_wpos_system_written_infeasible_counterexample`
- **Repaired formalization**: `Papers.arxiv_2206_00618.p1_two_active_polynomial_system_iff`,
  `Papers.arxiv_2206_00618.p1_two_active_globalMin_of_exact_system`, and
  `Papers.arxiv_2206_00618.exists_exact_two_active_system_of_no_single_active` in
  `Papers/arxiv_2206_00618/TwoConstraintsBothActive.lean`.

## Building & Checking

```bash
lake build
```
