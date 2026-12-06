# Formalization of *Motion, Unit Dual Quaternion and Motion Optimization* (`arXiv:2212.11593v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of Liqun Qi's preprint on six-dimensional
rigid motions, unit dual quaternion operators, and unconstrained real least-squares formulations of
hand-eye calibration and pose-graph SLAM, including formal refutations, concrete counterexamples,
and sharp repaired theorems for the two statement discrepancies in Theorem 4.1(c) and
Theorem 4.1(d).

## Source & Attribution

- **Title**: *Motion, Unit Dual Quaternion and Motion Optimization*
- **Author**: Liqun Qi
- **Source**: https://arxiv.org/abs/2212.11593 (`arXiv:2212.11593v1`, submitted 2022-12-22)
- **Copyright**: Copyright © 2022 Liqun Qi (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2212_11593/*.lean`) and
  this `README.md` (`## Formalization Notes`) constitute an AI-generated formal mathematical
  adaptation of the source preprint `arXiv:2212.11593v1`, including formal proofs of Sections 2–4
  and explicit counterexamples and sharp repairs for two statement discrepancies in Section 4.
- **Non-Endorsement Notice**: Nothing in this repository or formalization constitutes or implies
  permission or endorsement by or affiliation with Liqun Qi or any copyright holder.

## Mathematical Scope

Covers the mathematical definitions, propositions, theorems, remarks, and robotics optimization
models across `main.tex` (`arXiv:2212.11593v1`, Sections 1–5;
Sections 1 and 5 are narrative introduction and concluding remarks). Minor typographical slips in
background prose and example notation are quietly accommodated using the intended canonical
mathematical definitions: the fourth component of the quaternion product expansion (`main.tex:114`,
using standard Hamilton multiplication on `ℍ[ℝ]`), index $q_3^2$ in the unit-norm expansion
(`main.tex:162`), the omitted subscript $d$ in $\hat q = \tilde q + \tilde q_d \epsilon$
(`main.tex:231`), the single-variable residual `Papers.arxiv_2212_11593.handEyeResidual`
($z_i = M(\hat a^{(i)}\hat q(\hat q\hat b^{(i)})^{-1})$) for Example 1 (Eqs. (17) and (19)–(20),
where Eq. (19) at `main.tex:301` misprints $\hat p$ for $\hat q$), the Theorem 2.4
non-exceptional pose condition `stdUnit (p i) ≠ negOneUnitary` in Example 3
(`Papers.arxiv_2212_11593.udqOp_motionOp_poses`,
`Papers.arxiv_2212_11593.slamObjective_eq_zero_of_consistent_poses`, and
`Papers.arxiv_2212_11593.isMinOn_univ_slamObjective_of_consistent_poses`, `main.tex:343`), and
$r \in \mathbb{V}$ (rather than $\mathbb{M}$) in Section 4 (`main.tex:361`). For the two statement
discrepancies in Section 4 (Theorem 4.1(c) on non-collinear inverse motions and Theorem 4.1(d) on
double rotations for $\pi < \theta < 2\pi$), the formalization provides compiling
standard-Lean-axioms refutations, concrete counterexamples, non-vacuity witnesses, and sharp
repaired theorems (detailed under `## Refuted Key Results` and `## Formalization Notes` below).

## Refuted Key Results

- **Theorem 4.1(c)** (`main.tex:382`, `arXiv:2212.11593v1`):
  Refuted by `Papers.arxiv_2212_11593.not_forall_udqOp_neg_eq_inv`,
  `Papers.arxiv_2212_11593.not_forall_basic_udqOp_neg_eq_inv`,
  `Papers.arxiv_2212_11593.not_forall_motionOp_inv_eq_neg`, and
  `Papers.arxiv_2212_11593.not_forall_nonexceptional_motionOp_inv_eq_neg` (counterexamples
  `Papers.arxiv_2212_11593.inverseMotionCounterexample` and
  `Papers.arxiv_2212_11593.inverseUDQCounterexample`); replaced by the sharp universal inverse
  formulas `Papers.arxiv_2212_11593.udqOp_inv_eq` and
  `Papers.arxiv_2212_11593.motionOp_inv_eq` and exact fixed-axis characterizations
  `Papers.arxiv_2212_11593.udqOp_neg_eq_inv_iff` and
  `Papers.arxiv_2212_11593.motionOp_inv_eq_neg_iff` (with non-vacuity witness
  `Papers.arxiv_2212_11593.exists_nontrivial_udqOp_neg_eq_inv`).
- **Theorem 4.1(d)** (`main.tex:384–389`, `arXiv:2212.11593v1`):
  Refuted by `Papers.arxiv_2212_11593.not_forall_rotOp_sq_printed` and
  `Papers.arxiv_2212_11593.not_forall_nonexceptional_rotOp_sq_printed` (counterexample
  `Papers.arxiv_2212_11593.doubleRotCounterexample`); replaced by the sharp three-branch
  formula `Papers.arxiv_2212_11593.rotOp_sq_eq`, exact validity characterization
  `Papers.arxiv_2212_11593.rotOp_sq_eq_printed_iff`, and general $k$-fold power laws
  `Papers.arxiv_2212_11593.rotOp_zpow_eq` and `Papers.arxiv_2212_11593.rotOp_pow_eq`.

No subsequent result in `main.tex` depends on the unamended forms of
Theorem 4.1(c)–(d); every compiled definition, proposition, theorem, and example across
Sections 2–4 is formalized alongside these refutations and sharp repaired theorems.

## Formalization Notes

All definitions and results in Sections 2 and 3 (Propositions 2.1–2.3, Theorem 2.4, the weighted
motion norms, and the unconstrained motion optimization models) as well as Theorem 4.1(a)–(b) hold
as stated in `main.tex` (`arXiv:2212.11593v1`). Two statements in
Theorem 4.1 (Section 4) admit concrete counterexamples on the canonical carriers and are accompanied
by both formal refutations of the literal printed statements and sharp repaired theorems:

1. **Theorem 4.1(c) — Adjoint rotation of translation under motion inversion**
   (`main.tex:382`, proof lines `401–405`, `arXiv:2212.11593v1`):
   - *Printed statement*: For any $x \in \mathbb{M}$, $\hat U(-x) = (\hat U(x))^{-1}$, and for any
     $\hat q \in \hat{\mathbb{U}}$, $M(\hat q^{-1}) = -M(\hat q)$.
   - *Mathematical analysis*: For $x = [r, t] \in \mathbb{M}$ with $\tilde t = [0, t]$,
     $\hat U(x) = U(r) + \frac{\epsilon}{2} U(r)\tilde t$, so conjugation reverses the order in the
     dual part:
     $$(\hat U(x))^{-1} = (\hat U(x))^* = U(-r) - \frac{\epsilon}{2}\tilde t\,U(-r), \qquad
       \hat U(-x) = U(-r) - \frac{\epsilon}{2}U(-r)\tilde t,$$
     giving $\hat U(x)\hat U(-x) = \tilde 1 + \frac{\epsilon}{2}\bigl(U(r)\tilde t\,U(r)^{-1} - \tilde t\bigr)$.
     Equality holds if and only if $U(r)$ fixes $t$ under spatial rotation (equivalently, $U(r)$ and
     $\tilde t$ commute). In general, inverting a rigid motion rotates the negated translation by
     $U(r)$.
   - *Formal refutations & counterexamples* (`Papers/arxiv_2212_11593/OperatorProperties.lean`):
     `Papers.arxiv_2212_11593.inverseMotionCounterexample`
     ($x = [(\pi, 0, 0), (0, 1, 0)] \in \mathbb{S} \times \mathbb{V}$,
     `Papers.arxiv_2212_11593.inverseMotionCounterexample_mem_basicRotationSet`) and
     `Papers.arxiv_2212_11593.inverseUDQCounterexample`
     ($\hat q = \hat U(x) = \mathbf{i} + \frac{1}{2}\mathbf{k}\epsilon \in \hat{\mathbb{U}}$,
     `Papers.arxiv_2212_11593.stdUnit_inverseUDQCounterexample_ne_negOne`) witness
     `Papers.arxiv_2212_11593.udqOp_neg_ne_inv_counterexample`,
     `Papers.arxiv_2212_11593.udqOp_mul_neg_ne_one_counterexample`,
     `Papers.arxiv_2212_11593.not_forall_udqOp_neg_eq_inv`,
     `Papers.arxiv_2212_11593.not_forall_basic_udqOp_neg_eq_inv`,
     `Papers.arxiv_2212_11593.motionOp_inv_ne_neg_counterexample`,
     `Papers.arxiv_2212_11593.not_forall_motionOp_inv_eq_neg`, and
     `Papers.arxiv_2212_11593.not_forall_nonexceptional_motionOp_inv_eq_neg`.
   - *Sharp repaired statements & non-vacuity witness*
     (`Papers/arxiv_2212_11593/OperatorProperties.lean`):
     exact product identity `Papers.arxiv_2212_11593.coe_udqOp_mul_udqOp_neg`, universal inverse
     formulas `Papers.arxiv_2212_11593.udqOp_inv_eq`,
     `Papers.arxiv_2212_11593.udqOp_neg_eq_inv_twisted`, `Papers.arxiv_2212_11593.transOp_inv`,
     and `Papers.arxiv_2212_11593.motionOp_inv_eq`, necessary-and-sufficient characterizations
     `Papers.arxiv_2212_11593.udqOp_neg_eq_inv_iff`,
     `Papers.arxiv_2212_11593.udqOp_neg_eq_inv_iff_commute`,
     `Papers.arxiv_2212_11593.motionOp_inv_eq_neg_iff`, and
     `Papers.arxiv_2212_11593.motionOp_inv_eq_neg_iff_commute`, and collinear screw-motion
     corollary and non-vacuity witness `Papers.arxiv_2212_11593.udqOp_neg_eq_inv_of_collinear` and
     `Papers.arxiv_2212_11593.exists_nontrivial_udqOp_neg_eq_inv`.

2. **Theorem 4.1(d) — Double-rotation branch on $\pi < \theta < 2\pi$**
   (`main.tex:384–389`, `arXiv:2212.11593v1`):
   - *Printed statement*: For $\tilde q \in \mathbb{U}$ with $R(\tilde q) = \theta l$, $\|l\|_2 = 1$,
     and $0 \le \theta < 2\pi$, Eq. (30) asserts that $R(\tilde q^2) = 2R(\tilde q)$ if
     $0 \le \theta < \pi$, and $2(\theta - \pi)l$ otherwise.
   - *Mathematical analysis*: Squaring $\tilde q = [\cos(\theta/2), \sin(\theta/2)l]$ yields
     $\tilde q^2 = [\cos\theta, \sin\theta\,l]$. For $\pi < \theta < 2\pi$, we have
     $\arccos(\cos\theta) = 2\pi - \theta$ and $|\sin\theta| = -\sin\theta > 0$, so Eq. (2)
     evaluates to
     $$R(\tilde q^2) = \frac{2(2\pi - \theta)}{-\sin\theta}(\sin\theta\,l) = 2(\theta - 2\pi)l,$$
     which differs from $2(\theta - \pi)l$ by $-2\pi l \neq 0$. At $\theta = \pi$,
     $\tilde q^2 = -\tilde 1$ by Proposition 2.2 and $R(-\tilde 1) = 0$.
   - *Formal refutations, counterexamples & branch witnesses*
     (`Papers/arxiv_2212_11593/DoubleRotation.lean`):
     `Papers.arxiv_2212_11593.doubleRotCounterexample` ($l = (1, 0, 0)$, $\theta = 3\pi/2$,
     with `Papers.arxiv_2212_11593.doubleRotCounterexample_ne_negOneUnitary`) witnesses
     `Papers.arxiv_2212_11593.rotOp_doubleRotCounterexample`,
     `Papers.arxiv_2212_11593.rotOp_sq_doubleRotCounterexample`,
     `Papers.arxiv_2212_11593.rotOp_sq_doubleRotCounterexample_ne_printed`,
     `Papers.arxiv_2212_11593.not_forall_rotOp_sq_printed`, and
     `Papers.arxiv_2212_11593.not_forall_nonexceptional_rotOp_sq_printed`. Concrete branch
     evaluations are witnessed by `Papers.arxiv_2212_11593.rotOp_sq_pi_div_three` ($0 < \theta < \pi$),
     `Papers.arxiv_2212_11593.rotOp_sq_pi` ($\theta = \pi$), and
     `Papers.arxiv_2212_11593.rotOp_cube_witness` ($k = 3$).
   - *Sharp repaired statements* (`Papers/arxiv_2212_11593/DoubleRotation.lean`):
     three-branch formula `Papers.arxiv_2212_11593.rotOp_sq_eq` ($2R(\tilde q)$ on $[0, \pi)$,
     $0$ at $\pi$, and $2(\theta - 2\pi)l$ on $(\pi, 2\pi)$), validity range equivalence
     `Papers.arxiv_2212_11593.rotOp_sq_eq_printed_iff` ($\theta \le \pi$), and general $k$-fold
     power formulas `Papers.arxiv_2212_11593.rotOp_zpow_eq` and
     `Papers.arxiv_2212_11593.rotOp_pow_eq` (`main.tex:411`).

## Canonical Mathematical Carriers

All declarations reside strictly inside `namespace Papers.arxiv_2212_11593` over canonical
Mathlib and shared quaternion / digraph carriers:

- Three-dimensional rotation and translation space $\mathbb{V}$: `EuclideanSpace ℝ (Fin 3)`
- Real Hamilton quaternions $\mathbb{Q}$ and unit quaternions $\mathbb{U}$: `ℍ[ℝ]` (`Quaternion ℝ`)
  and `unitary ℍ[ℝ]`
- Dual numbers and dual quaternions $\hat{\mathbb{Q}}$: `DualNumber ℝ` (`ℝ[ε]`) and `ℍ[ℝ[ε]]`
  (`Quaternion (DualNumber ℝ)` via `Quaternion.dualNumberEquiv`)
- Unit dual quaternions $\hat{\mathbb{U}}$: `unitary ℍ[ℝ[ε]]`
- Six-dimensional motions $\mathbb{M}$ and $n$-component motion vectors $\mathbb{M}^n$:
  `Papers.arxiv_2212_11593.Motion` (`EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)`) and
  `Fin n → Motion`
- Directed pose graphs $G = (V, E)$: `Digraph (Fin n)` and `Digraph.arcSet`
- Quaternion exponential: `NormedSpace.exp` on `ℍ[ℝ]`

## Section-to-Module Mapping

| Paper Section (`arXiv:2212.11593v1`) | Lean Module | Principal Declarations (`namespace Papers.arxiv_2212_11593`) |
| :--- | :--- | :--- |
| Section 2 (core definitions) | [`Papers/arxiv_2212_11593/Defs.lean`](Papers/arxiv_2212_11593/Defs.lean) | `quatInner`, `negOneUnitary`, `uqOpRaw`, `uqOp`, `rotOp`, `basicRotationSet`, `mkDualQuat`, `stdPart`, `dualPart`, `dualQuatMagnitude`, `negOneUnitaryDual`, `Motion`, `dualQuatOp`, `udqOpRaw`, `udqOp`, `stdUnit`, `transQuatOp`, `transOp`, `motionOp` |
| Section 2 (lines 113–163): Unit quaternions, Propositions 2.1–2.2, and Remark | [`Papers/arxiv_2212_11593/UnitQuaternion.lean`](Papers/arxiv_2212_11593/UnitQuaternion.lean) | `norm_quaternion_eq`, `inv_quaternion_eq`, `quatInner_comm`, `quatInner_eq_zero_iff`, `mem_unitary_iff_norm_eq_one`, `inv_coe_unitary`, `uqOp_rotOp`, `rotOp_uqOp`, `uqOp_rotOp_and_rotOp_uqOp`, `basicRotationEquiv`, `uqOp_rotOp_negOneUnitary`, `uqOp_surjective`, `sq_coe_unitary_eq`, `sq_unitary_of_isPure` |
| Section 2 (lines 177–253): Dual quaternions, Proposition 2.3, and Theorem 2.4 | [`Papers/arxiv_2212_11593/UnitDualQuaternion.lean`](Papers/arxiv_2212_11593/UnitDualQuaternion.lean) | `dualQuat_ext`, `mem_unitary_dualNumber_iff_norm_and_orthog`, `mem_unitary_dualNumber_iff_dualQuatMagnitude_eq_one`, `mem_unitary_dualNumber_iff_exists_isPure`, `motionOp_udqOp`, `udqOp_motionOp`, `udqOp_motionOp_ne_of_stdUnit_eq_negOne`, `udqOp_and_motionOp_bijection`, `motionUnitDualQuatEquiv`, `udqOp_surjective`, `screwMotionWitness_roundtrip`, `exists_nondegenerate_screw_motion` |
| Section 2 (lines 269–273) & Section 3 (lines 278–282): Weighted motion norms | [`Papers/arxiv_2212_11593/MotionNorms.lean`](Papers/arxiv_2212_11593/MotionNorms.lean) | `motionNorm`, `motionNorm_eq_coords`, `motionLinearEquivSix`, `norm_motionLinearEquivSix`, `motionNorm_add_le`, `finrank_motion_eq_six`, `motionVecNorm`, `motionVecNorm_eq_coords`, `motionVecNorm_eq_zero_iff`, `motionVecNorm_add_le`, `motionVecLinearEquiv`, `norm_motionVecLinearEquiv`, `finrank_motionVec_eq_six_mul` |
| Section 3 (lines 284–355): Unconstrained motion optimization, Hand-Eye, Robot-World, and SLAM | [`Papers/arxiv_2212_11593/MotionOptimization.lean`](Papers/arxiv_2212_11593/MotionOptimization.lean) | `motionOptObjective`, `motionOptObjective_eq_sum`, `isMinOn_univ_motionOptObjective_of_eq_zero`, `handEyeResidual`, `handEyeObjective`, `isMinOn_univ_handEyeObjective_of_comm_eq`, `handEyeObjective_eq_zero_of_isMinOn_univ`, `exists_nondegenerate_handEye_witness`, `robotWorldResidual`, `robotWorldObjective`, `isMinOn_univ_robotWorldObjective_of_eq`, `robotWorldObjective_eq_zero_of_isMinOn_univ`, `exists_nondegenerate_robotWorld_witness`, `slamArcResidual`, `udqOp_motionOp_poses`, `slamObjective`, `isMinOn_univ_slamObjective_of_consistent_poses`, `slamObjective_eq_zero_of_isMinOn_univ`, `exists_nondegenerate_slam_witness` |
| Section 4 (lines 357–406): Exponential bridge, non-additivity, Theorem 4.1(a)–(c) | [`Papers/arxiv_2212_11593/OperatorProperties.lean`](Papers/arxiv_2212_11593/OperatorProperties.lean) | `exp_half_ofVec_eq_uqOp`, `exp_half_ofVec_rotOp`, `exists_pure_exp_add_ne_mul`, `exists_rotOp_mul_ne_add`, `exists_motionOp_mul_ne_add`, `idle_rotation_and_motion`, `uqOp_neg`, `rotOp_inv`, `coe_udqOp_mul_udqOp_neg`, `udqOp_inv_eq`, `motionOp_inv_eq`, `udqOp_neg_eq_inv_iff`, `motionOp_inv_eq_neg_iff`, `inverseMotionCounterexample`, `udqOp_neg_ne_inv_counterexample`, `not_forall_udqOp_neg_eq_inv`, `motionOp_inv_ne_neg_counterexample`, `not_forall_motionOp_inv_eq_neg`, `exists_nontrivial_udqOp_neg_eq_inv` |
| Section 4 (lines 384–390, 408, 411): Theorem 4.1(d) double rotations, powers & double motions | [`Papers/arxiv_2212_11593/DoubleRotation.lean`](Papers/arxiv_2212_11593/DoubleRotation.lean) | `rotOp_sq_eq`, `rotOp_sq_eq_printed_of_le_pi`, `rotOp_sq_eq_printed_iff`, `doubleRotCounterexample`, `doubleRotCounterexample_ne_negOneUnitary`, `rotOp_sq_doubleRotCounterexample_ne_printed`, `not_forall_rotOp_sq_printed`, `not_forall_nonexceptional_rotOp_sq_printed`, `rotOp_sq_pi_div_three`, `rotOp_sq_pi`, `rotOp_zpow_eq`, `rotOp_pow_eq`, `rotOp_cube_witness`, `transOp_sq`, `exists_motionOp_sq_ne_two_smul` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2212_11593.Defs \
  Papers.arxiv_2212_11593.UnitQuaternion \
  Papers.arxiv_2212_11593.UnitDualQuaternion \
  Papers.arxiv_2212_11593.MotionNorms \
  Papers.arxiv_2212_11593.MotionOptimization \
  Papers.arxiv_2212_11593.OperatorProperties \
  Papers.arxiv_2212_11593.DoubleRotation
```
