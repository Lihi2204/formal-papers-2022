module

/- Source paper attribution (adapted work):
   Adapted from: Kehan Long, Yinzhuang Yi, Jorge Cortés, and Nikolay Atanasov,
   "Safe and Stable Control Synthesis for Uncertain System Models via Distributionally Robust
   Optimization", arXiv:2210.01341 (v1), https://arxiv.org/abs/2210.01341v1.
   Copyright (c) 2022 Kehan Long, Yinzhuang Yi, Jorge Cortés, and Nikolay Atanasov, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2210_01341.ProblemFormulation

import PaperLib.Optimization.DistributionallyRobust.PolyhedralTailRisk

/-!
# Manhattan ($L_1$) Quadratic Program Reformulations for Uncertain Control Synthesis

Formalization of the finite-dimensional quadratic program (QP) reformulations under the $L_1$
uncertainty metric on `PiLp 1 (fun _ : Fin k ↦ ℝ)` from Section IV (lines 644–646) and Appendix
I of Kehan Long, Yinzhuang Yi, Jorge Cortés, and Nikolay Atanasov,
*Safe and Stable Control Synthesis for Uncertain System Models via Distributionally Robust
Optimization* (`arXiv:2210.01341v1`):

1. **Unbounded $L_1$ support ($\Xi = \mathbb{R}^k$) QP reformulation**: quadratic program
   (`Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL1Feasible`,
   `Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL1Optimal`), explicit linear-inequality
   characterization (`Papers.arxiv_2210_01341.isUnboundedDRCCPQPL1Feasible_iff_linear`),
   feasible-projection equivalence, `EReal` optimal-value equality, and exact optimizer
   correspondence via $L_1$/$L_\infty$ Wasserstein duality.
2. **Compact polyhedral $L_1$ support ($\Xi = \{\zeta \in \mathbb{R}^k \mid C \zeta \le d\}$) QP
   reformulations**: per-constraint dual QP
   (`Papers.arxiv_2210_01341.IsBoundedDRCCPQPL1Feasible`,
   `Papers.arxiv_2210_01341.IsBoundedDRCCPQPL1Optimal`) with explicit linear-inequality
   characterization (`Papers.arxiv_2210_01341.isBoundedDRCCPQPL1Feasible_iff_linear`) and exact
   feasible-projection, `EReal` optimal-value, and optimizer equivalences for all $M$; literal
   shared-multiplier dual QP (`Papers.arxiv_2210_01341.IsSharedBoundedDRCCPQPL1Feasible`,
   `Papers.arxiv_2210_01341.IsSharedBoundedDRCCPQPL1Optimal`) with conservative soundness, single-
   constraint ($M = 1$) coincidence, and a standing-assumption-compliant two-constraint ($M = 2$)
   non-equivalence witness on $\Xi = [-1, 1]^2$ in `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`.
3. **Zero-matrix ($C = 0, d = 0$) comparison under the $L_1$ metric**: support identity
   `Papers.arxiv_2210_01341.polyhedron_zero_eq_univ_l1`, exact algebraic reductions of
   `Papers.arxiv_2210_01341.IsBoundedDRCCPQPL1Feasible` and
   `Papers.arxiv_2210_01341.IsBoundedDRCCPQPL1Optimal` at $C = 0, d = 0$ to
   `Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL1Feasible` and
   `Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL1Optimal`
   (`Papers.arxiv_2210_01341.exists_isBoundedDRCCPQPL1Feasible_zero_iff`,
   `Papers.arxiv_2210_01341.exists_isBoundedDRCCPQPL1Optimal_zero_iff`), and a two-constraint
   ($M = 2$) non-reduction witness for the shared-multiplier formulation at $C = 0, d = 0$ on
   `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`.

## Main declarations

- `Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL1Feasible`,
  `Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL1Optimal`,
  `Papers.arxiv_2210_01341.isUnboundedDRCCPQPL1Feasible_iff_linear`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisFeasible_univ_l1_iff_exists_qp`,
  `Papers.arxiv_2210_01341.iInf_generalControlSynthesisObj_univ_l1_eq_qp`,
  `Papers.arxiv_2210_01341.isUnboundedDRCCPQPL1Optimal_imp_optimal`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisOptimal_univ_l1_iff_exists_qpOptimal`.
- `Papers.arxiv_2210_01341.IsBoundedDRCCPQPL1Feasible`,
  `Papers.arxiv_2210_01341.IsBoundedDRCCPQPL1Optimal`,
  `Papers.arxiv_2210_01341.isBoundedDRCCPQPL1Feasible_iff_linear`,
  `Papers.arxiv_2210_01341.IsSharedBoundedDRCCPQPL1Feasible`,
  `Papers.arxiv_2210_01341.IsSharedBoundedDRCCPQPL1Optimal`,
  `Papers.arxiv_2210_01341.isBoundedDRCCPQPL1Feasible_of_shared`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisFeasible_polyhedron_l1_iff_exists_qp`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisFeasible_polyhedron_l1_of_shared`,
  `Papers.arxiv_2210_01341.iInf_generalControlSynthesisObj_polyhedron_l1_eq_qp`,
  `Papers.arxiv_2210_01341.isBoundedDRCCPQPL1Optimal_imp_optimal`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisOptimal_polyhedron_l1_iff_exists_qpOptimal`,
  `Papers.arxiv_2210_01341.exists_isSharedBoundedDRCCPQPL1Feasible_fin_one_iff`,
  `Papers.arxiv_2210_01341.not_equiv_sharedBoundedDRCCPQPL1_fin_two`.
- `Papers.arxiv_2210_01341.polyhedron_zero_eq_univ_l1`,
  `Papers.arxiv_2210_01341.exists_isBoundedDRCCPQPL1Feasible_zero_iff`,
  `Papers.arxiv_2210_01341.exists_isBoundedDRCCPQPL1Optimal_zero_iff`,
  `Papers.arxiv_2210_01341.not_equiv_sharedBoundedDRCCPQPL1_zero_fin_two`.

## Source correspondence

- `tex/Approach.tex` (lines 644–646) and
  `tex/Appendix_qp.tex` (`\label{sec: appendix_l1_qp}`, lines 1–18
  and 44):
  `Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL1Feasible`,
  `Papers.arxiv_2210_01341.isUnboundedDRCCPQPL1Feasible_iff_linear`,
  `Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL1Optimal`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisFeasible_univ_l1_iff_exists_qp`,
  `Papers.arxiv_2210_01341.iInf_generalControlSynthesisObj_univ_l1_eq_qp`,
  `Papers.arxiv_2210_01341.isUnboundedDRCCPQPL1Optimal_imp_optimal`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisOptimal_univ_l1_iff_exists_qpOptimal`.
- `tex/Approach.tex` (lines 644–646) and
  `tex/Appendix_qp.tex` (`\label{sec: appendix_l1_qp}`, lines 25–44):
  `Papers.arxiv_2210_01341.IsBoundedDRCCPQPL1Feasible`,
  `Papers.arxiv_2210_01341.isBoundedDRCCPQPL1Feasible_iff_linear`,
  `Papers.arxiv_2210_01341.IsBoundedDRCCPQPL1Optimal`,
  `Papers.arxiv_2210_01341.IsSharedBoundedDRCCPQPL1Feasible`,
  `Papers.arxiv_2210_01341.IsSharedBoundedDRCCPQPL1Optimal`,
  `Papers.arxiv_2210_01341.isBoundedDRCCPQPL1Feasible_of_shared`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisFeasible_polyhedron_l1_iff_exists_qp`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisFeasible_polyhedron_l1_of_shared`,
  `Papers.arxiv_2210_01341.iInf_generalControlSynthesisObj_polyhedron_l1_eq_qp`,
  `Papers.arxiv_2210_01341.isBoundedDRCCPQPL1Optimal_imp_optimal`,
  `Papers.arxiv_2210_01341.isGeneralControlSynthesisOptimal_polyhedron_l1_iff_exists_qpOptimal`,
  `Papers.arxiv_2210_01341.exists_isSharedBoundedDRCCPQPL1Feasible_fin_one_iff`,
  `Papers.arxiv_2210_01341.not_equiv_sharedBoundedDRCCPQPL1_fin_two`.
- `tex/Approach.tex` (lines 640–646, zero-matrix comparison under
  the $L_1$ metric): `Papers.arxiv_2210_01341.polyhedron_zero_eq_univ_l1`,
  `Papers.arxiv_2210_01341.exists_isBoundedDRCCPQPL1Feasible_zero_iff`,
  `Papers.arxiv_2210_01341.exists_isBoundedDRCCPQPL1Optimal_zero_iff`,
  `Papers.arxiv_2210_01341.not_equiv_sharedBoundedDRCCPQPL1_zero_fin_two`.

## Formalization Notes

- **Per-constraint vs. shared dual multipliers in `Appendix_qp.tex`
  (`\label{eq: CBF_Affine_Reformulation_l1}`, lines 30–38)**:
  In `\label{eq: CBF_Affine_Reformulation_l1}`, the dual variables $\beta \in \mathbb{R}_{\ge 0}$
  and $\eta_i \in \mathbb{R}^q$ appear without a constraint subscript $l \in [M]$, whereas $t_l$ and
  $s_l(i)$ are indexed by $l$. Dualizing each worst-case CVaR constraint $l \in [M]$ separately
  yields per-constraint multipliers $\beta_l$ and $\eta_{l,i}$
  (`Papers.arxiv_2210_01341.IsBoundedDRCCPQPL1Feasible`), which gives an exact QP reformulation
  of `\label{eq: general_control_synthesis}` under the $L_1$ metric for all $M$
  (`Papers.arxiv_2210_01341.isGeneralControlSynthesisFeasible_polyhedron_l1_iff_exists_qp`) and
  reduces algebraically at $C = 0, d = 0$ (for $k \ge 1$) directly to `\label{eq: CBF_Convex_l1}`
  (`Papers.arxiv_2210_01341.exists_isBoundedDRCCPQPL1Feasible_zero_iff`,
  `Papers.arxiv_2210_01341.exists_isBoundedDRCCPQPL1Optimal_zero_iff`). For $M = 1$, the shared
  and per-constraint formulations coincide
  (`Papers.arxiv_2210_01341.exists_isSharedBoundedDRCCPQPL1Feasible_fin_one_iff`). For $M = 2$,
  sharing $(\beta, \eta_i)$ across constraints with opposite perturbation sensitivities is strictly
  more restrictive and can be infeasible on the compact $L_1$ box $\Xi = [-1, 1]^2$ in
  $\mathbb{R}^2$ even when `\label{eq: general_control_synthesis}` admits an optimal control
  (`Papers.arxiv_2210_01341.not_equiv_sharedBoundedDRCCPQPL1_fin_two`,
  `Papers.arxiv_2210_01341.not_equiv_sharedBoundedDRCCPQPL1_zero_fin_two`). In addition, at
  $C = 0, d = 0$, the polyhedron $\Xi = \mathbb{R}^k$ is non-compact whenever $k \ge 1$, so the
  zero-matrix reduction holds algebraically at the level of the QP constraints
  (`Papers.arxiv_2210_01341.exists_isBoundedDRCCPQPL1Feasible_zero_iff`) outside the compactness
  hypothesis of `\label{proposition: affine_l1_qp}`.
-/

@[expose] public section

namespace Papers.arxiv_2210_01341

open Metric Set ChanceConstrained
open scoped Matrix

/-! ## 1. Unbounded $L_1$ Support ($\Xi = \mathbb{R}^k$) QP Reformulation -/

private lemma affineUncertainConstraint_eq_vecMul_dotProduct {m k : ℕ}
    (qVec : Fin (m + 1) → ℝ) (RMat : Matrix (Fin (m + 1)) (Fin k) ℝ) (offset : ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (ζ : Fin k → ℝ) :
    affineUncertainConstraint qVec RMat offset uBar ζ =
      (WithLp.ofLp uBar ᵥ* RMat) ⬝ᵥ ζ + (WithLp.ofLp uBar ⬝ᵥ qVec + offset) := by
  rw [affineUncertainConstraint_def, Matrix.dotProduct_mulVec]; ring

private lemma mul_abs_le_iff_linear {r a b : ℝ} (hr : 0 ≤ r) :
    r * |a| ≤ b ↔ r * a ≤ b ∧ -(r * a) ≤ b := by
  have habs : r * |a| = |r * a| := by rw [abs_mul, abs_of_nonneg hr]
  rw [habs, abs_le']

private lemma norm_toLp_top_le_iff_forall_abs_le {k : ℕ} (v : Fin k → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ‖WithLp.toLp ⊤ v‖ ≤ b ↔ ∀ j : Fin k, |v j| ≤ b := by
  rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hb]; simp only [Real.norm_eq_abs]

private lemma mul_norm_toLp_top_le_iff_forall {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r)
    (v : Fin k → ℝ) (b : ℝ) :
    r * ‖WithLp.toLp ⊤ v‖ ≤ b ↔ ∀ j : Fin k, r * |v j| ≤ b := by
  constructor
  · intro h j
    have hj : |v j| ≤ ‖WithLp.toLp ⊤ v‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp ⊤ v) j
    exact (mul_le_mul_of_nonneg_left hj hr).trans h
  · intro hall
    have hb0 : 0 ≤ b := (mul_nonneg hr (abs_nonneg (v ⟨0, hk⟩))).trans (hall ⟨0, hk⟩)
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp [hb0]
    · rw [← le_div_iff₀' hr_pos, norm_toLp_top_le_iff_forall_abs_le v (div_nonneg hb0 hr)]
      exact fun j ↦ (le_div_iff₀' hr_pos).mpr (hall j)

section UnboundedDefs

variable {m k N M : ℕ} (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
  (kBar : EuclideanSpace ℝ (Fin (m + 1))) (ξ : Fin N → PiLp 1 (fun _ : Fin k ↦ ℝ)) (r ε : ℝ)
  (qVec : Fin M → Fin (m + 1) → ℝ) (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
  (offset : Fin M → ℝ) (uBar : EuclideanSpace ℝ (Fin (m + 1)))
  (t : Fin M → ℝ) (s : Fin M → Fin N → ℝ)

/-- Feasibility predicate for the quadratic program (QP) reformulation of distributionally robust
control synthesis under the $L_1$ uncertainty metric over unbounded support $\Xi = \mathbb{R}^k$ in
`PiLp 1 (fun _ : Fin k ↦ ℝ)`. -/
def IsUnboundedDRCCPQPL1Feasible : Prop :=
  uBar ∈ U ∧ (∀ (l : Fin M) (j : Fin k),
    r * |((RMat l)ᵀ *ᵥ WithLp.ofLp uBar) j| ≤ t l * ε - (N : ℝ)⁻¹ * ∑ i : Fin N, s l i) ∧
    (∀ (l : Fin M) (i : Fin N),
      affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp (ξ i)) +
        t l ≤ s l i ∧ 0 ≤ s l i)

theorem isUnboundedDRCCPQPL1Feasible_def :
    IsUnboundedDRCCPQPL1Feasible U ξ r ε qVec RMat offset uBar t s ↔
      uBar ∈ U ∧ (∀ (l : Fin M) (j : Fin k),
        r * |((RMat l)ᵀ *ᵥ WithLp.ofLp uBar) j| ≤ t l * ε - (N : ℝ)⁻¹ * ∑ i : Fin N, s l i) ∧
        (∀ (l : Fin M) (i : Fin N),
          affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp (ξ i)) +
            t l ≤ s l i ∧ 0 ≤ s l i) := Iff.rfl

/-- Global optimality predicate for the $L_1$ unbounded-support DRCCP quadratic program, minimizing
`Papers.arxiv_2210_01341.generalControlSynthesisObj kBar uBar` across all feasible
`(uBar', t', s')`. -/
def IsUnboundedDRCCPQPL1Optimal : Prop :=
  IsUnboundedDRCCPQPL1Feasible U ξ r ε qVec RMat offset uBar t s ∧
    ∀ uBar' t' s', IsUnboundedDRCCPQPL1Feasible U ξ r ε qVec RMat offset uBar' t' s' →
      generalControlSynthesisObj kBar uBar ≤ generalControlSynthesisObj kBar uBar'

theorem isUnboundedDRCCPQPL1Optimal_def :
    IsUnboundedDRCCPQPL1Optimal U kBar ξ r ε qVec RMat offset uBar t s ↔
      IsUnboundedDRCCPQPL1Feasible U ξ r ε qVec RMat offset uBar t s ∧
        ∀ uBar' t' s', IsUnboundedDRCCPQPL1Feasible U ξ r ε qVec RMat offset uBar' t' s' →
          generalControlSynthesisObj kBar uBar ≤ generalControlSynthesisObj kBar uBar' := Iff.rfl

end UnboundedDefs

section UnboundedIffs

variable {m k N M : ℕ} {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
  {kBar : EuclideanSpace ℝ (Fin (m + 1))} {ξ : Fin N → PiLp 1 (fun _ : Fin k ↦ ℝ)} {r ε : ℝ}
  {qVec : Fin M → Fin (m + 1) → ℝ} {RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ}
  {offset : Fin M → ℝ} {uBar : EuclideanSpace ℝ (Fin (m + 1))}
  {t : Fin M → ℝ} {s : Fin M → Fin N → ℝ}

@[simp, grind =] theorem isUnboundedDRCCPQPL1Feasible_iff :
    IsUnboundedDRCCPQPL1Feasible U ξ r ε qVec RMat offset uBar t s ↔
      uBar ∈ U ∧ (∀ (l : Fin M) (j : Fin k),
        r * |((RMat l)ᵀ *ᵥ WithLp.ofLp uBar) j| ≤ t l * ε - (N : ℝ)⁻¹ * ∑ i : Fin N, s l i) ∧
        (∀ (l : Fin M) (i : Fin N),
          affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp (ξ i)) +
            t l ≤ s l i ∧ 0 ≤ s l i) := Iff.rfl

/-- Explicit linear-inequality characterization of
`Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL1Feasible`: when `0 ≤ r`, each coordinatewise
absolute-value bound splits into a pair of affine inequalities in `(uBar, t, s)`, confirming that
all constraints outside `U` are linear in the decision variables. -/
theorem isUnboundedDRCCPQPL1Feasible_iff_linear (hr : 0 ≤ r) :
    IsUnboundedDRCCPQPL1Feasible U ξ r ε qVec RMat offset uBar t s ↔
      uBar ∈ U ∧ (∀ (l : Fin M) (j : Fin k),
        r * ((RMat l)ᵀ *ᵥ WithLp.ofLp uBar) j ≤ t l * ε - (N : ℝ)⁻¹ * (∑ i : Fin N, s l i) ∧
        -(r * ((RMat l)ᵀ *ᵥ WithLp.ofLp uBar) j) ≤ t l * ε - (N : ℝ)⁻¹ * ∑ i : Fin N, s l i) ∧
        (∀ (l : Fin M) (i : Fin N),
          affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp (ξ i)) +
            t l ≤ s l i ∧ 0 ≤ s l i) := by
  rw [isUnboundedDRCCPQPL1Feasible_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall_congr' fun l ↦ forall_congr' fun j ↦ mul_abs_le_iff_linear hr

@[simp, grind =] theorem isUnboundedDRCCPQPL1Optimal_iff :
    IsUnboundedDRCCPQPL1Optimal U kBar ξ r ε qVec RMat offset uBar t s ↔
      IsUnboundedDRCCPQPL1Feasible U ξ r ε qVec RMat offset uBar t s ∧
        ∀ uBar' t' s', IsUnboundedDRCCPQPL1Feasible U ξ r ε qVec RMat offset uBar' t' s' →
          generalControlSynthesisObj kBar uBar ≤ generalControlSynthesisObj kBar uBar' := Iff.rfl

end UnboundedIffs

section UnboundedEquiv

/-- **Unbounded $L_1$ DRCCP feasible-projection equivalence**: for `0 < k`, `0 < N`, `0 ≤ r`, and
`ε ∈ Set.Ioo (0 : ℝ) 1`, `uBar` is feasible for the general control synthesis problem over
`Ξ = Set.univ` in `PiLp 1 (fun _ : Fin k ↦ ℝ)` if and only if there exist `(t, s)` satisfying
`Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL1Feasible`. -/
theorem isGeneralControlSynthesisFeasible_univ_l1_iff_exists_qp {m k N M : ℕ}
    (hk : 0 < k) (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (ξ : Fin N → PiLp 1 (fun _ : Fin k ↦ ℝ))
    (qVec : Fin M → Fin (m + 1) → ℝ) (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
    (offset : Fin M → ℝ) (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    IsGeneralControlSynthesisFeasible 1 1 U Set.univ ξ r ε qVec RMat offset uBar ↔
      ∃ (t : Fin M → ℝ) (s : Fin M → Fin N → ℝ),
        IsUnboundedDRCCPQPL1Feasible U ξ r ε qVec RMat offset uBar t s := by
  rw [isGeneralControlSynthesisFeasible_iff]
  have hcongr : ∀ l : Fin M,
      IsDRCVaRFeasible (empiricalWassersteinBall 1 Set.univ ξ r)
        (fun ζ : PiLp 1 (fun _ : Fin k ↦ ℝ) ↦
          affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp ζ)) ε ↔
      ∃ (tl : ℝ) (sl : Fin N → ℝ),
        (∀ j : Fin k, r * |((RMat l)ᵀ *ᵥ WithLp.ofLp uBar) j| ≤
          tl * ε - (N : ℝ)⁻¹ * ∑ i : Fin N, sl i) ∧
        (∀ i : Fin N, affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar
          (WithLp.ofLp (ξ i)) + tl ≤ sl i ∧ 0 ≤ sl i) := fun l ↦ by
    have hfun : (fun ζ : PiLp 1 (fun _ : Fin k ↦ ℝ) ↦
        affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp ζ)) =
        fun ζ : PiLp 1 (fun _ : Fin k ↦ ℝ) ↦ (WithLp.ofLp uBar ᵥ* RMat l) ⬝ᵥ WithLp.ofLp ζ +
          (WithLp.ofLp uBar ⬝ᵥ qVec l + offset l) := by
      ext ζ; exact affineUncertainConstraint_eq_vecMul_dotProduct _ _ _ _ _
    rw [hfun, isDRCVaRFeasible_univ_iff_exists_slack 1 ⊤ hN ξ
      (WithLp.ofLp uBar ᵥ* RMat l) (WithLp.ofLp uBar ⬝ᵥ qVec l + offset l) hr hε]
    refine exists_congr fun tl ↦ exists_congr fun sl ↦ ?_
    have hsl : ∀ i : Fin N, (WithLp.ofLp uBar ᵥ* RMat l) ⬝ᵥ WithLp.ofLp (ξ i) +
        (WithLp.ofLp uBar ⬝ᵥ qVec l + offset l) + tl =
        affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp (ξ i)) +
          tl := fun i ↦ by rw [affineUncertainConstraint_eq_vecMul_dotProduct]
    have hbud_iff : r * ‖WithLp.toLp ⊤ (WithLp.ofLp uBar ᵥ* RMat l)‖ +
        (N : ℝ)⁻¹ * (∑ i : Fin N, sl i) - tl * ε ≤ 0 ↔ ∀ j : Fin k,
          r * |((RMat l)ᵀ *ᵥ WithLp.ofLp uBar) j| ≤ tl * ε - (N : ℝ)⁻¹ * ∑ i : Fin N, sl i := by
      rw [← Matrix.mulVec_transpose (RMat l) (WithLp.ofLp uBar)]
      exact (⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ :
        r * ‖WithLp.toLp ⊤ ((RMat l)ᵀ *ᵥ WithLp.ofLp uBar)‖ +
            (N : ℝ)⁻¹ * (∑ i : Fin N, sl i) - tl * ε ≤ 0 ↔
          r * ‖WithLp.toLp ⊤ ((RMat l)ᵀ *ᵥ WithLp.ofLp uBar)‖ ≤
            tl * ε - (N : ℝ)⁻¹ * ∑ i : Fin N, sl i).trans
        (mul_norm_toLp_top_le_iff_forall hk hr _ _)
    simp_rw [hsl, hbud_iff]
    exact ⟨fun ⟨h0, hle, hbud⟩ ↦ ⟨hbud, fun i ↦ ⟨hle i, h0 i⟩⟩,
      fun ⟨hbud, hboth⟩ ↦ ⟨fun i ↦ (hboth i).2, fun i ↦ (hboth i).1, hbud⟩⟩
  simp_rw [hcongr]
  refine ⟨fun ⟨hu, hall⟩ ↦ ?_, fun ⟨t, s, hqp⟩ ↦ ?_⟩
  · choose t s hts using hall
    exact ⟨t, s, isUnboundedDRCCPQPL1Feasible_iff.mpr ⟨hu, fun l ↦ (hts l).1, fun l ↦ (hts l).2⟩⟩
  · rw [isUnboundedDRCCPQPL1Feasible_iff] at hqp
    exact ⟨hqp.1, fun l ↦ ⟨t l, s l, hqp.2.1 l, hqp.2.2 l⟩⟩

/-- **Unbounded $L_1$ DRCCP optimal-value equivalence**: for `0 < k`, `0 < N`, `0 ≤ r`, and
`ε ∈ Set.Ioo (0 : ℝ) 1`, the `EReal` optimal value of the general control synthesis problem over
`Ξ = Set.univ` in `PiLp 1 (fun _ : Fin k ↦ ℝ)` coincides with that of
`Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL1Feasible`. -/
theorem iInf_generalControlSynthesisObj_univ_l1_eq_qp {m k N M : ℕ}
    (hk : 0 < k) (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    (ξ : Fin N → PiLp 1 (fun _ : Fin k ↦ ℝ)) (qVec : Fin M → Fin (m + 1) → ℝ)
    (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ) (offset : Fin M → ℝ) :
    (⨅ (uBar : EuclideanSpace ℝ (Fin (m + 1)))
      (_ : IsGeneralControlSynthesisFeasible 1 1 U Set.univ ξ r ε qVec RMat offset uBar),
      (generalControlSynthesisObj kBar uBar : EReal)) =
    ⨅ (uBar : EuclideanSpace ℝ (Fin (m + 1))) (t : Fin M → ℝ) (s : Fin M → Fin N → ℝ)
      (_ : IsUnboundedDRCCPQPL1Feasible U ξ r ε qVec RMat offset uBar t s),
      (generalControlSynthesisObj kBar uBar : EReal) := by
  refine le_antisymm
    (le_iInf fun uBar ↦ le_iInf fun t ↦ le_iInf fun s ↦ le_iInf fun hqp ↦ iInf₂_le uBar
      ((isGeneralControlSynthesisFeasible_univ_l1_iff_exists_qp hk hN hr hε U ξ qVec RMat offset
        uBar).mpr ⟨t, s, hqp⟩))
    (le_iInf fun uBar ↦ le_iInf fun hfeas ↦ ?_)
  obtain ⟨t, s, hqp⟩ := (isGeneralControlSynthesisFeasible_univ_l1_iff_exists_qp hk hN hr hε U ξ
    qVec RMat offset uBar).mp hfeas
  exact iInf_le_of_le uBar (iInf_le_of_le t (iInf_le_of_le s (iInf_le _ hqp)))

/-- **Unbounded $L_1$ DRCCP optimizer soundness (QP to synthesis)**: for `0 < k`, `0 < N`, `0 ≤ r`,
and `ε ∈ Set.Ioo (0 : ℝ) 1`, every `(uBar, t, s)` satisfying
`Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL1Optimal` yields a globally optimal control `uBar`
for the general control synthesis problem over `Ξ = Set.univ` in
`PiLp 1 (fun _ : Fin k ↦ ℝ)`. -/
theorem isUnboundedDRCCPQPL1Optimal_imp_optimal {m k N M : ℕ}
    (hk : 0 < k) (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} {kBar : EuclideanSpace ℝ (Fin (m + 1))}
    {ξ : Fin N → PiLp 1 (fun _ : Fin k ↦ ℝ)} {qVec : Fin M → Fin (m + 1) → ℝ}
    {RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ} {offset : Fin M → ℝ}
    {uBar : EuclideanSpace ℝ (Fin (m + 1))} {t : Fin M → ℝ} {s : Fin M → Fin N → ℝ}
    (hopt : IsUnboundedDRCCPQPL1Optimal U kBar ξ r ε qVec RMat offset uBar t s) :
    IsGeneralControlSynthesisOptimal 1 1 U kBar Set.univ ξ r ε qVec RMat offset uBar := by
  rw [isUnboundedDRCCPQPL1Optimal_iff] at hopt
  refine isGeneralControlSynthesisOptimal_iff.mpr
    ⟨(isGeneralControlSynthesisFeasible_univ_l1_iff_exists_qp hk hN hr hε U ξ qVec RMat offset
      uBar).mpr ⟨t, s, hopt.1⟩, fun uBar' hfeas' ↦ ?_⟩
  obtain ⟨t', s', hqp'⟩ := (isGeneralControlSynthesisFeasible_univ_l1_iff_exists_qp hk hN hr hε U ξ
    qVec RMat offset uBar').mp hfeas'
  exact hopt.2 uBar' t' s' hqp'

/-- **Unbounded $L_1$ DRCCP optimizer correspondence**: for `0 < k`, `0 < N`, `0 ≤ r`, and
`ε ∈ Set.Ioo (0 : ℝ) 1`, `uBar` is globally optimal for the general control synthesis problem over
`Ξ = Set.univ` in `PiLp 1 (fun _ : Fin k ↦ ℝ)` if and only if there exist `(t, s)` such that
`(uBar, t, s)` satisfies `Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL1Optimal`. -/
theorem isGeneralControlSynthesisOptimal_univ_l1_iff_exists_qpOptimal {m k N M : ℕ}
    (hk : 0 < k) (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    (ξ : Fin N → PiLp 1 (fun _ : Fin k ↦ ℝ)) (qVec : Fin M → Fin (m + 1) → ℝ)
    (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ) (offset : Fin M → ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    IsGeneralControlSynthesisOptimal 1 1 U kBar Set.univ ξ r ε qVec RMat offset uBar ↔
      ∃ t s, IsUnboundedDRCCPQPL1Optimal U kBar ξ r ε qVec RMat offset uBar t s := by
  refine ⟨fun hopt ↦ ?_,
    fun ⟨_, _, hopt⟩ ↦ isUnboundedDRCCPQPL1Optimal_imp_optimal hk hN hr hε hopt⟩
  rw [isGeneralControlSynthesisOptimal_iff] at hopt
  obtain ⟨t, s, hqp⟩ := (isGeneralControlSynthesisFeasible_univ_l1_iff_exists_qp hk hN hr hε U ξ
    qVec RMat offset uBar).mp hopt.1
  refine ⟨t, s, isUnboundedDRCCPQPL1Optimal_iff.mpr ⟨hqp, fun uBar' t' s' hqp' ↦ hopt.2 uBar' ?_⟩⟩
  exact (isGeneralControlSynthesisFeasible_univ_l1_iff_exists_qp hk hN hr hε U ξ qVec RMat offset
    uBar').mpr ⟨t', s', hqp'⟩

end UnboundedEquiv

/-! ## 2. Compact Polyhedral $L_1$ Support -/

section BoundedDefs

variable {m k q N M : ℕ} (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
  (kBar : EuclideanSpace ℝ (Fin (m + 1))) (C : Matrix (Fin q) (Fin k) ℝ) (d : Fin q → ℝ)
  (ξ : Fin N → PiLp 1 (fun _ : Fin k ↦ ℝ)) (r ε : ℝ) (qVec : Fin M → Fin (m + 1) → ℝ)
  (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ) (offset : Fin M → ℝ)
  (uBar : EuclideanSpace ℝ (Fin (m + 1))) (t : Fin M → ℝ) (s : Fin M → Fin N → ℝ)

/-- Feasibility predicate for the quadratic program (QP) reformulation of distributionally robust
control synthesis under the $L_1$ metric over `{ζ : PiLp 1 (fun _ : Fin k ↦ ℝ) | C *ᵥ ζ.ofLp ≤ d}`
with per-constraint dual multipliers `β : Fin M → ℝ` and `η : Fin M → Fin N → Fin q → ℝ`. -/
def IsBoundedDRCCPQPL1Feasible (β : Fin M → ℝ) (η : Fin M → Fin N → Fin q → ℝ) : Prop :=
  uBar ∈ U ∧ (∀ l : Fin M, 0 ≤ β l) ∧
    (∀ l : Fin M, β l * r + (N : ℝ)⁻¹ * (∑ i : Fin N, s l i) - t l * ε ≤ 0) ∧
    (∀ (l : Fin M) (i : Fin N), 0 ≤ s l i) ∧
    (∀ (l : Fin M) (i : Fin N), WithLp.ofLp uBar ⬝ᵥ qVec l + t l +
      (WithLp.ofLp uBar ᵥ* RMat l - η l i ᵥ* C) ⬝ᵥ WithLp.ofLp (ξ i) + η l i ⬝ᵥ d +
      offset l ≤ s l i) ∧
    (∀ (l : Fin M) (i : Fin N),
      (∀ j : Fin k, |((RMat l)ᵀ *ᵥ WithLp.ofLp uBar - Cᵀ *ᵥ η l i) j| ≤ β l) ∧ 0 ≤ η l i)

theorem isBoundedDRCCPQPL1Feasible_def (β : Fin M → ℝ) (η : Fin M → Fin N → Fin q → ℝ) :
    IsBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t s β η ↔
      uBar ∈ U ∧ (∀ l : Fin M, 0 ≤ β l) ∧
        (∀ l : Fin M, β l * r + (N : ℝ)⁻¹ * (∑ i : Fin N, s l i) - t l * ε ≤ 0) ∧
        (∀ (l : Fin M) (i : Fin N), 0 ≤ s l i) ∧
        (∀ (l : Fin M) (i : Fin N), WithLp.ofLp uBar ⬝ᵥ qVec l + t l +
          (WithLp.ofLp uBar ᵥ* RMat l - η l i ᵥ* C) ⬝ᵥ WithLp.ofLp (ξ i) + η l i ⬝ᵥ d +
          offset l ≤ s l i) ∧
        (∀ (l : Fin M) (i : Fin N),
          (∀ j : Fin k, |((RMat l)ᵀ *ᵥ WithLp.ofLp uBar - Cᵀ *ᵥ η l i) j| ≤ β l) ∧
            0 ≤ η l i) := Iff.rfl

/-- Global optimality predicate for the per-constraint compact-polyhedron $L_1$ DRCCP QP,
minimizing `Papers.arxiv_2210_01341.generalControlSynthesisObj kBar uBar` across feasible
tuples. -/
def IsBoundedDRCCPQPL1Optimal (β : Fin M → ℝ) (η : Fin M → Fin N → Fin q → ℝ) : Prop :=
  IsBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t s β η ∧
    ∀ uBar' t' s' β' η',
      IsBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar' t' s' β' η' →
        generalControlSynthesisObj kBar uBar ≤ generalControlSynthesisObj kBar uBar'

theorem isBoundedDRCCPQPL1Optimal_def (β : Fin M → ℝ) (η : Fin M → Fin N → Fin q → ℝ) :
    IsBoundedDRCCPQPL1Optimal U kBar C d ξ r ε qVec RMat offset uBar t s β η ↔
      IsBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t s β η ∧
        ∀ uBar' t' s' β' η',
          IsBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar' t' s' β' η' →
            generalControlSynthesisObj kBar uBar ≤ generalControlSynthesisObj kBar uBar' := Iff.rfl

/-- Feasibility predicate for the shared-multiplier compact-polyhedron $L_1$ DRCCP QP, sharing a
single `β : ℝ` and `η : Fin N → Fin q → ℝ` across all constraints `l : Fin M`. -/
def IsSharedBoundedDRCCPQPL1Feasible (β : ℝ) (η : Fin N → Fin q → ℝ) : Prop :=
  uBar ∈ U ∧ 0 ≤ β ∧
    (∀ l : Fin M, β * r + (N : ℝ)⁻¹ * (∑ i : Fin N, s l i) - t l * ε ≤ 0) ∧
    (∀ (l : Fin M) (i : Fin N), 0 ≤ s l i) ∧
    (∀ (l : Fin M) (i : Fin N), WithLp.ofLp uBar ⬝ᵥ qVec l + t l +
      (WithLp.ofLp uBar ᵥ* RMat l - η i ᵥ* C) ⬝ᵥ WithLp.ofLp (ξ i) + η i ⬝ᵥ d + offset l ≤ s l i) ∧
    (∀ (l : Fin M) (i : Fin N),
      (∀ j : Fin k, |((RMat l)ᵀ *ᵥ WithLp.ofLp uBar - Cᵀ *ᵥ η i) j| ≤ β) ∧ 0 ≤ η i)

theorem isSharedBoundedDRCCPQPL1Feasible_def (β : ℝ) (η : Fin N → Fin q → ℝ) :
    IsSharedBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t s β η ↔
      uBar ∈ U ∧ 0 ≤ β ∧
        (∀ l : Fin M, β * r + (N : ℝ)⁻¹ * (∑ i : Fin N, s l i) - t l * ε ≤ 0) ∧
        (∀ (l : Fin M) (i : Fin N), 0 ≤ s l i) ∧
        (∀ (l : Fin M) (i : Fin N), WithLp.ofLp uBar ⬝ᵥ qVec l + t l +
          (WithLp.ofLp uBar ᵥ* RMat l - η i ᵥ* C) ⬝ᵥ WithLp.ofLp (ξ i) + η i ⬝ᵥ d +
          offset l ≤ s l i) ∧
        (∀ (l : Fin M) (i : Fin N),
          (∀ j : Fin k, |((RMat l)ᵀ *ᵥ WithLp.ofLp uBar - Cᵀ *ᵥ η i) j| ≤ β) ∧ 0 ≤ η i) := Iff.rfl

/-- Global optimality predicate for the shared-multiplier compact-polyhedron $L_1$ DRCCP QP. -/
def IsSharedBoundedDRCCPQPL1Optimal (β : ℝ) (η : Fin N → Fin q → ℝ) : Prop :=
  IsSharedBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t s β η ∧
    ∀ uBar' t' s' β' η',
      IsSharedBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar' t' s' β' η' →
        generalControlSynthesisObj kBar uBar ≤ generalControlSynthesisObj kBar uBar'

theorem isSharedBoundedDRCCPQPL1Optimal_def (β : ℝ) (η : Fin N → Fin q → ℝ) :
    IsSharedBoundedDRCCPQPL1Optimal U kBar C d ξ r ε qVec RMat offset uBar t s β η ↔
      IsSharedBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t s β η ∧
        ∀ uBar' t' s' β' η',
          IsSharedBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar' t' s' β' η' →
            generalControlSynthesisObj kBar uBar ≤ generalControlSynthesisObj kBar uBar' := Iff.rfl

end BoundedDefs

section BoundedIffs

variable {m k q N M : ℕ} {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
  {kBar : EuclideanSpace ℝ (Fin (m + 1))} {C : Matrix (Fin q) (Fin k) ℝ} {d : Fin q → ℝ}
  {ξ : Fin N → PiLp 1 (fun _ : Fin k ↦ ℝ)} {r ε : ℝ} {qVec : Fin M → Fin (m + 1) → ℝ}
  {RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ} {offset : Fin M → ℝ}
  {uBar : EuclideanSpace ℝ (Fin (m + 1))} {t : Fin M → ℝ} {s : Fin M → Fin N → ℝ}

@[simp, grind =] theorem isBoundedDRCCPQPL1Feasible_iff
    {β : Fin M → ℝ} {η : Fin M → Fin N → Fin q → ℝ} :
    IsBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t s β η ↔
      uBar ∈ U ∧ (∀ l : Fin M, 0 ≤ β l) ∧
        (∀ l : Fin M, β l * r + (N : ℝ)⁻¹ * (∑ i : Fin N, s l i) - t l * ε ≤ 0) ∧
        (∀ (l : Fin M) (i : Fin N), 0 ≤ s l i) ∧
        (∀ (l : Fin M) (i : Fin N), WithLp.ofLp uBar ⬝ᵥ qVec l + t l +
          (WithLp.ofLp uBar ᵥ* RMat l - η l i ᵥ* C) ⬝ᵥ WithLp.ofLp (ξ i) + η l i ⬝ᵥ d +
          offset l ≤ s l i) ∧
        (∀ (l : Fin M) (i : Fin N),
          (∀ j : Fin k, |((RMat l)ᵀ *ᵥ WithLp.ofLp uBar - Cᵀ *ᵥ η l i) j| ≤ β l) ∧
            0 ≤ η l i) := Iff.rfl

/-- Explicit linear-inequality characterization of
`Papers.arxiv_2210_01341.IsBoundedDRCCPQPL1Feasible`, rewriting each coordinatewise $L_\infty$
dual-norm bound as a pair of linear inequalities in `(uBar, β, η)`. -/
theorem isBoundedDRCCPQPL1Feasible_iff_linear {β : Fin M → ℝ} {η : Fin M → Fin N → Fin q → ℝ} :
    IsBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t s β η ↔
      uBar ∈ U ∧ (∀ l : Fin M, 0 ≤ β l) ∧
        (∀ l : Fin M, β l * r + (N : ℝ)⁻¹ * (∑ i : Fin N, s l i) - t l * ε ≤ 0) ∧
        (∀ (l : Fin M) (i : Fin N), 0 ≤ s l i) ∧
        (∀ (l : Fin M) (i : Fin N), WithLp.ofLp uBar ⬝ᵥ qVec l + t l +
          (WithLp.ofLp uBar ᵥ* RMat l - η l i ᵥ* C) ⬝ᵥ WithLp.ofLp (ξ i) + η l i ⬝ᵥ d +
          offset l ≤ s l i) ∧
        (∀ (l : Fin M) (i : Fin N),
          (∀ j : Fin k,
            ((RMat l)ᵀ *ᵥ WithLp.ofLp uBar - Cᵀ *ᵥ η l i) j ≤ β l ∧
            -((RMat l)ᵀ *ᵥ WithLp.ofLp uBar - Cᵀ *ᵥ η l i) j ≤ β l) ∧ 0 ≤ η l i) := by
  rw [isBoundedDRCCPQPL1Feasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun l ↦ forall_congr' fun i ↦ and_congr_left fun _ ↦
    forall_congr' fun j ↦ abs_le'

@[simp, grind =] theorem isBoundedDRCCPQPL1Optimal_iff
    {β : Fin M → ℝ} {η : Fin M → Fin N → Fin q → ℝ} :
    IsBoundedDRCCPQPL1Optimal U kBar C d ξ r ε qVec RMat offset uBar t s β η ↔
      IsBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t s β η ∧
        ∀ uBar' t' s' β' η',
          IsBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar' t' s' β' η' →
            generalControlSynthesisObj kBar uBar ≤ generalControlSynthesisObj kBar uBar' := Iff.rfl

@[simp, grind =] theorem isSharedBoundedDRCCPQPL1Feasible_iff {β : ℝ} {η : Fin N → Fin q → ℝ} :
    IsSharedBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t s β η ↔
      uBar ∈ U ∧ 0 ≤ β ∧
        (∀ l : Fin M, β * r + (N : ℝ)⁻¹ * (∑ i : Fin N, s l i) - t l * ε ≤ 0) ∧
        (∀ (l : Fin M) (i : Fin N), 0 ≤ s l i) ∧
        (∀ (l : Fin M) (i : Fin N), WithLp.ofLp uBar ⬝ᵥ qVec l + t l +
          (WithLp.ofLp uBar ᵥ* RMat l - η i ᵥ* C) ⬝ᵥ WithLp.ofLp (ξ i) + η i ⬝ᵥ d +
          offset l ≤ s l i) ∧
        (∀ (l : Fin M) (i : Fin N),
          (∀ j : Fin k, |((RMat l)ᵀ *ᵥ WithLp.ofLp uBar - Cᵀ *ᵥ η i) j| ≤ β) ∧ 0 ≤ η i) := Iff.rfl

@[simp, grind =] theorem isSharedBoundedDRCCPQPL1Optimal_iff {β : ℝ} {η : Fin N → Fin q → ℝ} :
    IsSharedBoundedDRCCPQPL1Optimal U kBar C d ξ r ε qVec RMat offset uBar t s β η ↔
      IsSharedBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t s β η ∧
        ∀ uBar' t' s' β' η',
          IsSharedBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar' t' s' β' η' →
            generalControlSynthesisObj kBar uBar ≤ generalControlSynthesisObj kBar uBar' := Iff.rfl

/-- Every feasible tuple for `Papers.arxiv_2210_01341.IsSharedBoundedDRCCPQPL1Feasible` induces a
feasible tuple for `Papers.arxiv_2210_01341.IsBoundedDRCCPQPL1Feasible` via constant replication
`l ↦ β` and `l ↦ η`. -/
theorem isBoundedDRCCPQPL1Feasible_of_shared {β : ℝ} {η : Fin N → Fin q → ℝ}
    (h : IsSharedBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t s β η) :
    IsBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t s (fun _ ↦ β) (fun _ ↦ η) := by
  rw [isSharedBoundedDRCCPQPL1Feasible_iff] at h; rw [isBoundedDRCCPQPL1Feasible_iff]
  exact ⟨h.1, fun _ ↦ h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end BoundedIffs

section BoundedEquiv

/-- **Compact-polyhedron $L_1$ DRCCP feasible-projection equivalence (per-constraint QP)**:
for `0 < N`, `0 ≤ r`, `ε ∈ Set.Ioo (0 : ℝ) 1`, compact polyhedron
`{ζ : PiLp 1 (fun _ : Fin k ↦ ℝ) | C *ᵥ WithLp.ofLp ζ ≤ d}`, and sample support
`∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d`, `uBar` is feasible for the general control synthesis problem
under the 1-Wasserstein ball if and only if there exist `(t, s, β, η)` satisfying
`Papers.arxiv_2210_01341.IsBoundedDRCCPQPL1Feasible`. -/
theorem isGeneralControlSynthesisFeasible_polyhedron_l1_iff_exists_qp {m k q N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) {C : Matrix (Fin q) (Fin k) ℝ} {d : Fin q → ℝ}
    (hcomp : IsCompact {ζ : PiLp 1 (fun _ : Fin k ↦ ℝ) | C *ᵥ WithLp.ofLp ζ ≤ d})
    {ξ : Fin N → PiLp 1 (fun _ : Fin k ↦ ℝ)} (hξ : ∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d)
    (qVec : Fin M → Fin (m + 1) → ℝ) (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
    (offset : Fin M → ℝ) (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    IsGeneralControlSynthesisFeasible 1 1 U
        {ζ : PiLp 1 (fun _ : Fin k ↦ ℝ) | C *ᵥ WithLp.ofLp ζ ≤ d} ξ r ε qVec RMat offset uBar ↔
      ∃ t s β η, IsBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t s β η := by
  rw [isGeneralControlSynthesisFeasible_iff]
  have hcongr : ∀ l : Fin M,
      IsDRCVaRFeasible
        (empiricalWassersteinBall 1 {ζ : PiLp 1 (fun _ : Fin k ↦ ℝ) | C *ᵥ WithLp.ofLp ζ ≤ d} ξ r)
        (fun ζ : PiLp 1 (fun _ : Fin k ↦ ℝ) ↦
          affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp ζ)) ε ↔
      ∃ (tl : ℝ) (sl : Fin N → ℝ) (βl : ℝ) (ηl : Fin N → Fin q → ℝ),
        0 ≤ βl ∧ (βl * r + (N : ℝ)⁻¹ * (∑ i : Fin N, sl i) - tl * ε ≤ 0) ∧
        (∀ i : Fin N, 0 ≤ sl i) ∧
        (∀ i : Fin N, WithLp.ofLp uBar ⬝ᵥ qVec l + tl +
          (WithLp.ofLp uBar ᵥ* RMat l - ηl i ᵥ* C) ⬝ᵥ WithLp.ofLp (ξ i) + ηl i ⬝ᵥ d +
          offset l ≤ sl i) ∧
        (∀ i : Fin N,
          (∀ j : Fin k, |((RMat l)ᵀ *ᵥ WithLp.ofLp uBar - Cᵀ *ᵥ ηl i) j| ≤ βl) ∧ 0 ≤ ηl i) :=
    fun l ↦ by
    have hfun : (fun ζ : PiLp 1 (fun _ : Fin k ↦ ℝ) ↦
        affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp ζ)) =
        fun ζ : PiLp 1 (fun _ : Fin k ↦ ℝ) ↦
          (WithLp.ofLp uBar ᵥ* RMat l) ⬝ᵥ WithLp.ofLp ζ +
            (WithLp.ofLp uBar ⬝ᵥ qVec l + offset l) := by
      ext ζ; exact affineUncertainConstraint_eq_vecMul_dotProduct _ _ _ _ _
    rw [hfun, isDRCVaRFeasible_polyhedron_iff_exists_dual 1 ⊤ C d hcomp hN ξ hξ
      (WithLp.ofLp uBar ᵥ* RMat l) (WithLp.ofLp uBar ⬝ᵥ qVec l + offset l) hr hε]
    refine exists_congr fun tl ↦ exists_congr fun sl ↦ exists_congr fun βl ↦
      exists_congr fun ηl ↦ ?_
    have htr : ∀ i : Fin N, Cᵀ *ᵥ ηl i = ηl i ᵥ* C := fun i ↦ Matrix.mulVec_transpose C (ηl i)
    have hRtr : (RMat l)ᵀ *ᵥ WithLp.ofLp uBar = WithLp.ofLp uBar ᵥ* RMat l :=
      Matrix.mulVec_transpose (RMat l) (WithLp.ofLp uBar)
    have hlin : ∀ i : Fin N,
        (WithLp.ofLp uBar ⬝ᵥ qVec l + offset l) + tl +
          (WithLp.ofLp uBar ᵥ* RMat l - Cᵀ *ᵥ ηl i) ⬝ᵥ WithLp.ofLp (ξ i) + d ⬝ᵥ ηl i =
        WithLp.ofLp uBar ⬝ᵥ qVec l + tl +
          (WithLp.ofLp uBar ᵥ* RMat l - ηl i ᵥ* C) ⬝ᵥ WithLp.ofLp (ξ i) + ηl i ⬝ᵥ d +
          offset l := fun i ↦ by rw [htr i, dotProduct_comm d (ηl i)]; ring
    simp_rw [hlin, ← hRtr]
    exact ⟨fun ⟨hβ, hs0, hη0, hnorm, hineq, hbud⟩ ↦ ⟨hβ, hbud, hs0, hineq,
        fun i ↦ ⟨(norm_toLp_top_le_iff_forall_abs_le _ hβ).mp (hnorm i), hη0 i⟩⟩,
      fun ⟨hβ, hbud, hs0, hineq, hnh⟩ ↦ ⟨hβ, hs0, fun i ↦ (hnh i).2,
        fun i ↦ (norm_toLp_top_le_iff_forall_abs_le _ hβ).mpr (hnh i).1, hineq, hbud⟩⟩
  simp_rw [hcongr]
  refine ⟨fun ⟨hu, hall⟩ ↦ ?_, fun ⟨t, s, β, η, hqp⟩ ↦ ?_⟩
  · choose t s β η hdual using hall
    exact ⟨t, s, β, η, isBoundedDRCCPQPL1Feasible_iff.mpr ⟨hu, fun l ↦ (hdual l).1,
      fun l ↦ (hdual l).2.1, fun l ↦ (hdual l).2.2.1, fun l ↦ (hdual l).2.2.2.1,
      fun l ↦ (hdual l).2.2.2.2⟩⟩
  · rw [isBoundedDRCCPQPL1Feasible_iff] at hqp
    exact ⟨hqp.1, fun l ↦ ⟨t l, s l, β l, η l, hqp.2.1 l, hqp.2.2.1 l, hqp.2.2.2.1 l,
      hqp.2.2.2.2.1 l, hqp.2.2.2.2.2 l⟩⟩

/-- **Conservative soundness of the shared-multiplier polyhedral $L_1$ QP**: under `0 < N`,
`0 ≤ r`, `ε ∈ Set.Ioo (0 : ℝ) 1`, compact `{ζ | C *ᵥ WithLp.ofLp ζ ≤ d}`, and
`∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d`, every `(uBar, t, s, β, η)` satisfying
`Papers.arxiv_2210_01341.IsSharedBoundedDRCCPQPL1Feasible` projects to a feasible control `uBar`
for `Papers.arxiv_2210_01341.IsGeneralControlSynthesisFeasible`. -/
theorem isGeneralControlSynthesisFeasible_polyhedron_l1_of_shared {m k q N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} {C : Matrix (Fin q) (Fin k) ℝ} {d : Fin q → ℝ}
    (hcomp : IsCompact {ζ : PiLp 1 (fun _ : Fin k ↦ ℝ) | C *ᵥ WithLp.ofLp ζ ≤ d})
    {ξ : Fin N → PiLp 1 (fun _ : Fin k ↦ ℝ)} (hξ : ∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d)
    {qVec : Fin M → Fin (m + 1) → ℝ} {RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ}
    {offset : Fin M → ℝ} {uBar : EuclideanSpace ℝ (Fin (m + 1))}
    {t : Fin M → ℝ} {s : Fin M → Fin N → ℝ} {β : ℝ} {η : Fin N → Fin q → ℝ}
    (h : IsSharedBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t s β η) :
    IsGeneralControlSynthesisFeasible 1 1 U
      {ζ : PiLp 1 (fun _ : Fin k ↦ ℝ) | C *ᵥ WithLp.ofLp ζ ≤ d} ξ r ε qVec RMat offset uBar :=
  (isGeneralControlSynthesisFeasible_polyhedron_l1_iff_exists_qp hN hr hε U hcomp hξ qVec RMat
    offset uBar).mpr ⟨t, s, fun _ ↦ β, fun _ ↦ η, isBoundedDRCCPQPL1Feasible_of_shared h⟩

/-- **Compact-polyhedron $L_1$ DRCCP optimal-value equivalence (per-constraint QP)**: for `0 < N`,
`0 ≤ r`, `ε ∈ Set.Ioo (0 : ℝ) 1`, compact `{ζ | C *ᵥ WithLp.ofLp ζ ≤ d}`, and
`∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d`, the `EReal` optimal value of the general control synthesis
problem coincides with that of `Papers.arxiv_2210_01341.IsBoundedDRCCPQPL1Feasible`. -/
theorem iInf_generalControlSynthesisObj_polyhedron_l1_eq_qp {m k q N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    {C : Matrix (Fin q) (Fin k) ℝ} {d : Fin q → ℝ}
    (hcomp : IsCompact {ζ : PiLp 1 (fun _ : Fin k ↦ ℝ) | C *ᵥ WithLp.ofLp ζ ≤ d})
    {ξ : Fin N → PiLp 1 (fun _ : Fin k ↦ ℝ)} (hξ : ∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d)
    (qVec : Fin M → Fin (m + 1) → ℝ) (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
    (offset : Fin M → ℝ) :
    (⨅ (uBar : EuclideanSpace ℝ (Fin (m + 1)))
      (_ : IsGeneralControlSynthesisFeasible 1 1 U
        {ζ : PiLp 1 (fun _ : Fin k ↦ ℝ) | C *ᵥ WithLp.ofLp ζ ≤ d} ξ r ε qVec RMat offset uBar),
      (generalControlSynthesisObj kBar uBar : EReal)) =
    ⨅ (uBar : EuclideanSpace ℝ (Fin (m + 1))) (t : Fin M → ℝ) (s : Fin M → Fin N → ℝ)
      (β : Fin M → ℝ) (η : Fin M → Fin N → Fin q → ℝ)
      (_ : IsBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t s β η),
      (generalControlSynthesisObj kBar uBar : EReal) := by
  refine le_antisymm
    (le_iInf fun uBar ↦ le_iInf fun t ↦ le_iInf fun s ↦ le_iInf fun β ↦ le_iInf fun η ↦
      le_iInf fun hqp ↦ iInf₂_le uBar
        ((isGeneralControlSynthesisFeasible_polyhedron_l1_iff_exists_qp hN hr hε U hcomp hξ
          qVec RMat offset uBar).mpr ⟨t, s, β, η, hqp⟩))
    (le_iInf fun uBar ↦ le_iInf fun hfeas ↦ ?_)
  obtain ⟨t, s, β, η, hqp⟩ := (isGeneralControlSynthesisFeasible_polyhedron_l1_iff_exists_qp hN hr
    hε U hcomp hξ qVec RMat offset uBar).mp hfeas
  exact iInf_le_of_le uBar (iInf_le_of_le t (iInf_le_of_le s
    (iInf_le_of_le β (iInf_le_of_le η (iInf_le _ hqp)))))

/-- **Compact-polyhedron $L_1$ DRCCP optimizer soundness (per-constraint QP to synthesis)**:
under `0 < N`, `0 ≤ r`, `ε ∈ Set.Ioo (0 : ℝ) 1`, compact `{ζ | C *ᵥ WithLp.ofLp ζ ≤ d}`, and
`∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d`, every `(uBar, t, s, β, η)` satisfying
`Papers.arxiv_2210_01341.IsBoundedDRCCPQPL1Optimal` yields a globally optimal control `uBar` for
the general control synthesis problem. -/
theorem isBoundedDRCCPQPL1Optimal_imp_optimal {m k q N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} {kBar : EuclideanSpace ℝ (Fin (m + 1))}
    {C : Matrix (Fin q) (Fin k) ℝ} {d : Fin q → ℝ}
    (hcomp : IsCompact {ζ : PiLp 1 (fun _ : Fin k ↦ ℝ) | C *ᵥ WithLp.ofLp ζ ≤ d})
    {ξ : Fin N → PiLp 1 (fun _ : Fin k ↦ ℝ)} (hξ : ∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d)
    {qVec : Fin M → Fin (m + 1) → ℝ} {RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ}
    {offset : Fin M → ℝ} {uBar : EuclideanSpace ℝ (Fin (m + 1))}
    {t : Fin M → ℝ} {s : Fin M → Fin N → ℝ} {β : Fin M → ℝ} {η : Fin M → Fin N → Fin q → ℝ}
    (hopt : IsBoundedDRCCPQPL1Optimal U kBar C d ξ r ε qVec RMat offset uBar t s β η) :
    IsGeneralControlSynthesisOptimal 1 1 U kBar
      {ζ : PiLp 1 (fun _ : Fin k ↦ ℝ) | C *ᵥ WithLp.ofLp ζ ≤ d} ξ r ε qVec RMat offset uBar := by
  rw [isBoundedDRCCPQPL1Optimal_iff] at hopt
  refine isGeneralControlSynthesisOptimal_iff.mpr
    ⟨(isGeneralControlSynthesisFeasible_polyhedron_l1_iff_exists_qp hN hr hε U hcomp hξ qVec RMat
      offset uBar).mpr ⟨t, s, β, η, hopt.1⟩, fun uBar' hfeas' ↦ ?_⟩
  obtain ⟨t', s', β', η', hqp'⟩ := (isGeneralControlSynthesisFeasible_polyhedron_l1_iff_exists_qp
    hN hr hε U hcomp hξ qVec RMat offset uBar').mp hfeas'
  exact hopt.2 uBar' t' s' β' η' hqp'

/-- **Compact-polyhedron $L_1$ DRCCP optimizer correspondence (per-constraint QP)**: under `0 < N`,
`0 ≤ r`, `ε ∈ Set.Ioo (0 : ℝ) 1`, compact `{ζ | C *ᵥ WithLp.ofLp ζ ≤ d}`, and
`∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d`, `uBar` is globally optimal for the general control synthesis
problem if and only if there exist `(t, s, β, η)` such that `(uBar, t, s, β, η)` satisfies
`Papers.arxiv_2210_01341.IsBoundedDRCCPQPL1Optimal`. -/
theorem isGeneralControlSynthesisOptimal_polyhedron_l1_iff_exists_qpOptimal {m k q N M : ℕ}
    (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    {C : Matrix (Fin q) (Fin k) ℝ} {d : Fin q → ℝ}
    (hcomp : IsCompact {ζ : PiLp 1 (fun _ : Fin k ↦ ℝ) | C *ᵥ WithLp.ofLp ζ ≤ d})
    {ξ : Fin N → PiLp 1 (fun _ : Fin k ↦ ℝ)} (hξ : ∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d)
    (qVec : Fin M → Fin (m + 1) → ℝ) (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
    (offset : Fin M → ℝ) (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    IsGeneralControlSynthesisOptimal 1 1 U kBar
        {ζ : PiLp 1 (fun _ : Fin k ↦ ℝ) | C *ᵥ WithLp.ofLp ζ ≤ d} ξ r ε qVec RMat offset uBar ↔
      ∃ t s β η, IsBoundedDRCCPQPL1Optimal U kBar C d ξ r ε qVec RMat offset uBar t s β η := by
  refine ⟨fun hopt ↦ ?_,
    fun ⟨_, _, _, _, hopt⟩ ↦ isBoundedDRCCPQPL1Optimal_imp_optimal hN hr hε hcomp hξ hopt⟩
  rw [isGeneralControlSynthesisOptimal_iff] at hopt
  obtain ⟨t, s, β, η, hqp⟩ := (isGeneralControlSynthesisFeasible_polyhedron_l1_iff_exists_qp hN hr
    hε U hcomp hξ qVec RMat offset uBar).mp hopt.1
  refine ⟨t, s, β, η, isBoundedDRCCPQPL1Optimal_iff.mpr
    ⟨hqp, fun uBar' t' s' β' η' hqp' ↦ hopt.2 uBar' ?_⟩⟩
  exact (isGeneralControlSynthesisFeasible_polyhedron_l1_iff_exists_qp hN hr hε U hcomp hξ qVec
    RMat offset uBar').mpr ⟨t', s', β', η', hqp'⟩

/-- **Single-constraint (`M = 1`) coincidence of shared and per-constraint polyhedral $L_1$ QPs**:
for `Fin 1`, existence of shared multipliers `(β, η)` satisfying
`Papers.arxiv_2210_01341.IsSharedBoundedDRCCPQPL1Feasible` is equivalent to existence of indexed
multipliers `(β, η)` satisfying `Papers.arxiv_2210_01341.IsBoundedDRCCPQPL1Feasible`. -/
theorem exists_isSharedBoundedDRCCPQPL1Feasible_fin_one_iff {m k q N : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (C : Matrix (Fin q) (Fin k) ℝ) (d : Fin q → ℝ)
    (ξ : Fin N → PiLp 1 (fun _ : Fin k ↦ ℝ)) (r ε : ℝ) (qVec : Fin 1 → Fin (m + 1) → ℝ)
    (RMat : Fin 1 → Matrix (Fin (m + 1)) (Fin k) ℝ) (offset : Fin 1 → ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (t : Fin 1 → ℝ) (s : Fin 1 → Fin N → ℝ) :
    (∃ β η, IsSharedBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t s β η) ↔
      (∃ β η, IsBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t s β η) := by
  refine ⟨fun ⟨β, η, h⟩ ↦ ⟨fun _ ↦ β, fun _ ↦ η, isBoundedDRCCPQPL1Feasible_of_shared h⟩,
    fun ⟨β, η, h⟩ ↦ ⟨β 0, η 0, ?_⟩⟩
  rw [isBoundedDRCCPQPL1Feasible_iff] at h; rw [isSharedBoundedDRCCPQPL1Feasible_iff]
  refine ⟨h.1, h.2.1 0, fun l ↦ ?_, h.2.2.2.1, fun l i ↦ ?_, fun l i ↦ ?_⟩
  · rw [Subsingleton.elim l 0]; exact h.2.2.1 0
  · rw [Subsingleton.elim l 0]; exact h.2.2.2.2.1 0 i
  · rw [Subsingleton.elim l 0]; exact h.2.2.2.2.2 0 i

private lemma transpose_firstRowConst2_mulVec_apply (a : ℝ) (u : Fin 2 → ℝ) (j : Fin 2) :
    ((Matrix.of ![![a, a], ![0, 0]])ᵀ *ᵥ u) j = u 0 * a := by
  change ∑ p : Fin 2, ![![a, a], ![0, 0]] p j * u p = u 0 * a
  rw [Fin.sum_univ_two]
  fin_cases j <;> (change a * u 0 + 0 * u 1 = u 0 * a; ring)

private lemma transpose_unitBox2_mulVec_zero (w : Fin 4 → ℝ) :
    ((Matrix.of ![![(1 : ℝ), 0], ![-1, 0], ![0, 1], ![0, -1]])ᵀ *ᵥ w) 0 = w 0 - w 1 := by
  change ∑ p : Fin 4, ![![(1 : ℝ), 0], ![-1, 0], ![0, 1], ![0, -1]] p 0 * w p = w 0 - w 1
  rw [Fin.sum_univ_four]; change 1 * w 0 + (-1) * w 1 + 0 * w 2 + 0 * w 3 = w 0 - w 1; ring

private lemma transpose_unitBox2_mulVec_one (w : Fin 4 → ℝ) :
    ((Matrix.of ![![(1 : ℝ), 0], ![-1, 0], ![0, 1], ![0, -1]])ᵀ *ᵥ w) 1 = w 2 - w 3 := by
  change ∑ p : Fin 4, ![![(1 : ℝ), 0], ![-1, 0], ![0, 1], ![0, -1]] p 1 * w p = w 2 - w 3
  rw [Fin.sum_univ_four]; change 0 * w 0 + 0 * w 1 + 1 * w 2 + (-1) * w 3 = w 2 - w 3; ring

private lemma isCompact_and_interior_nonempty_unitBox2_l1 :
    let C : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![-1, 0], ![0, 1], ![0, -1]]
    let d : Fin 4 → ℝ := fun _ ↦ 1
    let Ξ : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := {ζ | C *ᵥ WithLp.ofLp ζ ≤ d}
    IsCompact Ξ ∧ (interior Ξ).Nonempty := by
  intro C d Ξ
  have hsub : Ξ = Metric.closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 2 ∩ Ξ := by
    ext ζ; refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
    have h0 : ζ 0 ≤ 1 := by simpa [C, d, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h 0
    have h1 : -ζ 0 ≤ 1 := by simpa [C, d, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h 1
    have h2 : ζ 1 ≤ 1 := by simpa [C, d, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h 2
    have h3 : -ζ 1 ≤ 1 := by simpa [C, d, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h 3
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    linarith [abs_le.mpr ⟨by linarith, h0⟩, abs_le.mpr ⟨by linarith, h2⟩]
  have hclosed : IsClosed Ξ := by
    have heq : Ξ = ⋂ j : Fin 4, {ζ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) | (C *ᵥ WithLp.ofLp ζ) j ≤ 1} := by
      ext ζ; simp [Ξ, d, Pi.le_def]
    rw [heq]; refine isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
    change Continuous fun ζ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ ∑ p : Fin 2, C j p * ζ p
    exact continuous_finsetSum _ fun p _ ↦ continuous_const.mul (PiLp.continuous_apply 1 _ p)
  have hball : Metric.ball (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 1 ⊆ Ξ := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right, PiLp.norm_eq_of_L1, Fin.sum_univ_two] at hζ
    simp only [Real.norm_eq_abs] at hζ
    have h0 := abs_le.mp ((le_add_of_nonneg_right (abs_nonneg (ζ 1))).trans hζ.le)
    have h1 := abs_le.mp ((le_add_of_nonneg_left (abs_nonneg (ζ 0))).trans hζ.le)
    intro j; change ∑ p : Fin 2, C j p * ζ p ≤ 1; rw [Fin.sum_univ_two]
    fin_cases j <;>
      [change 1 * ζ 0 + 0 * ζ 1 ≤ 1; change (-1) * ζ 0 + 0 * ζ 1 ≤ 1;
       change 0 * ζ 0 + 1 * ζ 1 ≤ 1; change 0 * ζ 0 + (-1) * ζ 1 ≤ 1] <;> linarith
  exact ⟨hsub ▸ (isCompact_closedBall _ 2).inter_right hclosed,
    ⟨0, interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)⟩⟩

/-- **Two-constraint (`M = 2`) non-equivalence witness for shared polyhedral $L_1$ multipliers**:
on the compact two-dimensional box `Ξ = [-1, 1]^2` in `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` (with nonempty
interior, empirical sample `ξ 0 = 0 ∈ Ξ`, positive Wasserstein radius `r = 10`, and risk level
`ε = 1 / 2`), two affine constraints with opposite disturbance sensitivities `(1, 1)` and
`(-1, -1)` and offset `-2` satisfy `ζ 0 + ζ 1 - 2 ≤ 0` and `-ζ 0 - ζ 1 - 2 ≤ 0` everywhere on `Ξ`.
Consequently, `kBar = Papers.arxiv_2210_01341.augmentedControl 0` is globally optimal for
`Papers.arxiv_2210_01341.IsGeneralControlSynthesisOptimal` and for
`Papers.arxiv_2210_01341.IsBoundedDRCCPQPL1Optimal`, whereas
`Papers.arxiv_2210_01341.IsSharedBoundedDRCCPQPL1Feasible` admits no feasible tuple at `kBar`
(and in fact no feasible tuple over `U = Papers.arxiv_2210_01341.augmentedInputSet 1`). -/
theorem not_equiv_sharedBoundedDRCCPQPL1_fin_two :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := augmentedInputSet 1
    let kBar : EuclideanSpace ℝ (Fin 2) := augmentedControl 0
    let C : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![-1, 0], ![0, 1], ![0, -1]]
    let d : Fin 4 → ℝ := fun _ ↦ 1
    let Ξ : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := {ζ | C *ᵥ WithLp.ofLp ζ ≤ d}
    let ξ : Fin 1 → PiLp 1 (fun _ : Fin 2 ↦ ℝ) := fun _ ↦ 0
    let r : ℝ := 10
    let ε : ℝ := 1 / 2
    let qVec : Fin 2 → Fin 2 → ℝ := 0
    let RMat : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.of ![![(1 : ℝ), 1], ![0, 0]], Matrix.of ![![(-1 : ℝ), -1], ![0, 0]]]
    let offset : Fin 2 → ℝ := fun _ ↦ -2
    IsCompact Ξ ∧ (interior Ξ).Nonempty ∧ (∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d) ∧
      0 < r ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsGeneralControlSynthesisOptimal 1 1 U kBar Ξ ξ r ε qVec RMat offset kBar ∧
      (∃ t s β η, IsBoundedDRCCPQPL1Optimal U kBar C d ξ r ε qVec RMat offset kBar t s β η) ∧
      (¬ ∃ t s β η, IsSharedBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset kBar t s β η) ∧
      (¬ ∃ uBar t s β η,
        IsSharedBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t s β η) := by
  intro U kBar C d Ξ ξ r ε qVec RMat offset
  obtain ⟨hcomp, hint_ne⟩ := isCompact_and_interior_nonempty_unitBox2_l1
  have hξ : ∀ i, C *ᵥ WithLp.ofLp (ξ i) ≤ d := fun _ j ↦ by simp [ξ, d]
  have hr_pos : 0 < r := by norm_num [r]
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [ε], by norm_num [ε]⟩
  let ηWit : Fin 2 → Fin 1 → Fin 4 → ℝ :=
    fun l _ ↦ if l = 0 then ![(1 : ℝ), 0, 1, 0] else ![0, 1, 0, 1]
  have hkBar0 : kBar 0 = 1 := augmentedControl_zero 0
  have hfeas_kBar : IsBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset kBar 0 0 0 ηWit := by
    rw [isBoundedDRCCPQPL1Feasible_iff]
    refine ⟨augmentedControl_mem_augmentedInputSet 0, fun _ ↦ le_rfl,
      fun _ ↦ by simp, fun _ _ ↦ le_rfl, ?_, ?_⟩
    · rw [Fin.forall_fin_two]
      constructor <;> intro i <;> fin_cases i <;>
        norm_num [qVec, ξ, ηWit, d, offset, dotProduct, Fin.sum_univ_four]
    · rw [Fin.forall_fin_two]
      constructor <;> intro i
      · refine ⟨fun j ↦ ?_, fun j ↦ by fin_cases j <;> simp [ηWit]⟩
        fin_cases j
        · rw [Pi.sub_apply]
          change |((Matrix.of ![![(1 : ℝ), 1], ![0, 0]])ᵀ *ᵥ WithLp.ofLp kBar) 0 -
            (Cᵀ *ᵥ ![(1 : ℝ), 0, 1, 0]) 0| ≤ 0
          rw [transpose_firstRowConst2_mulVec_apply, transpose_unitBox2_mulVec_zero]
          change |kBar 0 * 1 - (1 - 0)| ≤ 0; rw [hkBar0]; norm_num
        · rw [Pi.sub_apply]
          change |((Matrix.of ![![(1 : ℝ), 1], ![0, 0]])ᵀ *ᵥ WithLp.ofLp kBar) 1 -
            (Cᵀ *ᵥ ![(1 : ℝ), 0, 1, 0]) 1| ≤ 0
          rw [transpose_firstRowConst2_mulVec_apply, transpose_unitBox2_mulVec_one]
          change |kBar 0 * 1 - (1 - 0)| ≤ 0; rw [hkBar0]; norm_num
      · refine ⟨fun j ↦ ?_, fun j ↦ by fin_cases j <;> simp [ηWit]⟩
        fin_cases j
        · rw [Pi.sub_apply]
          change |((Matrix.of ![![(-1 : ℝ), -1], ![0, 0]])ᵀ *ᵥ WithLp.ofLp kBar) 0 -
            (Cᵀ *ᵥ ![(0 : ℝ), 1, 0, 1]) 0| ≤ 0
          rw [transpose_firstRowConst2_mulVec_apply, transpose_unitBox2_mulVec_zero]
          change |kBar 0 * (-1) - (0 - 1)| ≤ 0; rw [hkBar0]; norm_num
        · rw [Pi.sub_apply]
          change |((Matrix.of ![![(-1 : ℝ), -1], ![0, 0]])ᵀ *ᵥ WithLp.ofLp kBar) 1 -
            (Cᵀ *ᵥ ![(0 : ℝ), 1, 0, 1]) 1| ≤ 0
          rw [transpose_firstRowConst2_mulVec_apply, transpose_unitBox2_mulVec_one]
          change |kBar 0 * (-1) - (0 - 1)| ≤ 0; rw [hkBar0]; norm_num
  have hopt_qp : IsBoundedDRCCPQPL1Optimal U kBar C d ξ r ε qVec RMat offset kBar 0 0 0 ηWit :=
    isBoundedDRCCPQPL1Optimal_iff.mpr ⟨hfeas_kBar, fun uBar' _ _ _ _ _ ↦ by
      rw [generalControlSynthesisObj_self]; exact generalControlSynthesisObj_nonneg kBar uBar'⟩
  have hopt_gen : IsGeneralControlSynthesisOptimal 1 1 U kBar Ξ ξ r ε qVec RMat offset kBar :=
    isBoundedDRCCPQPL1Optimal_imp_optimal Nat.one_pos hr_pos.le hε hcomp hξ hopt_qp
  have hno_shared_all : ¬ ∃ uBar t s β η,
      IsSharedBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t s β η := by
    rintro ⟨uBar, t, s, β, η, hsh⟩
    rw [isSharedBoundedDRCCPQPL1Feasible_iff] at hsh
    obtain ⟨hu, _, hbud, hs0, hineq, hnh⟩ := hsh
    have hu0 : uBar 0 = 1 := mem_augmentedInputSet_iff.mp hu
    have hnorm0 := (hnh 0 0).1 0
    have hnorm1 := (hnh 1 0).1 0
    have hv0 : ((RMat 0)ᵀ *ᵥ WithLp.ofLp uBar - Cᵀ *ᵥ η 0) 0 = 1 - (η 0 0 - η 0 1) := by
      rw [Pi.sub_apply]
      change ((Matrix.of ![![(1 : ℝ), 1], ![0, 0]])ᵀ *ᵥ WithLp.ofLp uBar) 0 -
        (Cᵀ *ᵥ η 0) 0 = 1 - (η 0 0 - η 0 1)
      rw [transpose_firstRowConst2_mulVec_apply, transpose_unitBox2_mulVec_zero]
      change uBar 0 * 1 - (η 0 0 - η 0 1) = 1 - (η 0 0 - η 0 1); rw [hu0, one_mul]
    have hv1 : ((RMat 1)ᵀ *ᵥ WithLp.ofLp uBar - Cᵀ *ᵥ η 0) 0 = -1 - (η 0 0 - η 0 1) := by
      rw [Pi.sub_apply]
      change ((Matrix.of ![![(-1 : ℝ), -1], ![0, 0]])ᵀ *ᵥ WithLp.ofLp uBar) 0 -
        (Cᵀ *ᵥ η 0) 0 = -1 - (η 0 0 - η 0 1)
      rw [transpose_firstRowConst2_mulVec_apply, transpose_unitBox2_mulVec_zero]
      change uBar 0 * (-1) - (η 0 0 - η 0 1) = -1 - (η 0 0 - η 0 1); rw [hu0, one_mul]
    rw [hv0] at hnorm0; rw [hv1] at hnorm1
    have hβ1 : 1 ≤ β := by
      linarith [le_abs_self (1 - (η 0 0 - η 0 1)), neg_le_abs (-1 - (η 0 0 - η 0 1))]
    have hη_nn : 0 ≤ η 0 ⬝ᵥ d :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg ((hnh 0 0).2 j) zero_le_one
    have hineq0 := hineq 0 0
    change WithLp.ofLp uBar ⬝ᵥ 0 + t 0 + (WithLp.ofLp uBar ᵥ* RMat 0 - η 0 ᵥ* C) ⬝ᵥ 0 +
      η 0 ⬝ᵥ d + (-2) ≤ s 0 0 at hineq0
    rw [dotProduct_zero, dotProduct_zero] at hineq0
    have hbud0 := hbud 0
    simp only [r, ε, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one] at hbud0
    linarith [hs0 0 0]
  exact ⟨hcomp, hint_ne, hξ, hr_pos, hε, hopt_gen, ⟨0, 0, 0, ηWit, hopt_qp⟩,
    fun ⟨t, s, β, η, h⟩ ↦ hno_shared_all ⟨kBar, t, s, β, η, h⟩, hno_shared_all⟩

end BoundedEquiv

/-! ## 3. Comparison at $C = 0, d = 0$ under the $L_1$ Metric -/

section ZeroMatrixComparison

/-- Setting `C = 0` and `d = 0` makes the $L_1$ polyhedral support set in
`PiLp 1 (fun _ : Fin k ↦ ℝ)` coincide with `Set.univ`. -/
theorem polyhedron_zero_eq_univ_l1 (k q : ℕ) :
    {ζ : PiLp 1 (fun _ : Fin k ↦ ℝ) | (0 : Matrix (Fin q) (Fin k) ℝ) *ᵥ WithLp.ofLp ζ ≤ 0} =
      Set.univ := by ext ζ; simp

/-- **Exact algebraic reduction of the per-constraint polyhedral $L_1$ QP at `C = 0, d = 0`**:
for `0 < k`, `0 < N`, and `0 ≤ r`, there exist per-constraint multipliers `(β, η)` satisfying
`Papers.arxiv_2210_01341.IsBoundedDRCCPQPL1Feasible` at `C = 0, d = 0` if and only if
`(uBar, t, s)` satisfies `Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL1Feasible`. -/
theorem exists_isBoundedDRCCPQPL1Feasible_zero_iff {m k q N M : ℕ}
    (hk : 0 < k) (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (ξ : Fin N → PiLp 1 (fun _ : Fin k ↦ ℝ)) (ε : ℝ)
    (qVec : Fin M → Fin (m + 1) → ℝ) (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
    (offset : Fin M → ℝ) (uBar : EuclideanSpace ℝ (Fin (m + 1)))
    (t : Fin M → ℝ) (s : Fin M → Fin N → ℝ) :
    (∃ β η, IsBoundedDRCCPQPL1Feasible U (0 : Matrix (Fin q) (Fin k) ℝ) (0 : Fin q → ℝ)
        ξ r ε qVec RMat offset uBar t s β η) ↔
      IsUnboundedDRCCPQPL1Feasible U ξ r ε qVec RMat offset uBar t s := by
  have hlin_zero : ∀ (l : Fin M) (i : Fin N) (v : Fin q → ℝ),
      WithLp.ofLp uBar ⬝ᵥ qVec l + t l +
        (WithLp.ofLp uBar ᵥ* RMat l - v ᵥ* (0 : Matrix (Fin q) (Fin k) ℝ)) ⬝ᵥ WithLp.ofLp (ξ i) +
        v ⬝ᵥ (0 : Fin q → ℝ) + offset l =
      affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp (ξ i)) + t l :=
    fun l i v ↦ by
      rw [Matrix.vecMul_zero, sub_zero, dotProduct_zero, add_zero,
        affineUncertainConstraint_def, Matrix.dotProduct_mulVec]; ring
  constructor
  · rintro ⟨β, η, h⟩; rw [isBoundedDRCCPQPL1Feasible_iff] at h
    obtain ⟨hu, _, hbud, hs0, hineq, hnh⟩ := h; rw [isUnboundedDRCCPQPL1Feasible_iff]
    refine ⟨hu, fun l j ↦ ?_, fun l i ↦ ⟨?_, hs0 l i⟩⟩
    · have hj : |((RMat l)ᵀ *ᵥ WithLp.ofLp uBar) j| ≤ β l := by
        simpa only [Matrix.transpose_zero, Matrix.zero_mulVec, sub_zero] using (hnh l ⟨0, hN⟩).1 j
      linarith [hbud l, (mul_comm r |((RMat l)ᵀ *ᵥ WithLp.ofLp uBar) j|).trans_le
        (mul_le_mul_of_nonneg_right hj hr)]
    · have hi := hineq l i; rwa [hlin_zero l i (η l i)] at hi
  · intro h; rw [isUnboundedDRCCPQPL1Feasible_iff] at h; obtain ⟨hu, hbud, hslack⟩ := h
    refine ⟨fun l ↦ ‖WithLp.toLp ⊤ ((RMat l)ᵀ *ᵥ WithLp.ofLp uBar)‖, fun _ _ _ ↦ 0, ?_⟩
    rw [isBoundedDRCCPQPL1Feasible_iff]
    refine ⟨hu, fun _ ↦ norm_nonneg _, fun l ↦ ?_, fun l i ↦ (hslack l i).2, fun l i ↦ ?_,
      fun l _ ↦ ⟨fun j ↦ ?_, fun _ ↦ le_rfl⟩⟩
    · have hnorm := (mul_norm_toLp_top_le_iff_forall hk hr ((RMat l)ᵀ *ᵥ WithLp.ofLp uBar)
        (t l * ε - (N : ℝ)⁻¹ * ∑ i : Fin N, s l i)).mpr (hbud l)
      linarith [mul_comm r ‖WithLp.toLp ⊤ ((RMat l)ᵀ *ᵥ WithLp.ofLp uBar)‖]
    · rw [hlin_zero l i (fun _ ↦ 0)]; exact (hslack l i).1
    · simp only [Matrix.transpose_zero, Matrix.zero_mulVec, sub_zero]
      simpa only [Real.norm_eq_abs] using
        PiLp.norm_apply_le (WithLp.toLp ⊤ ((RMat l)ᵀ *ᵥ WithLp.ofLp uBar)) j

/-- **Exact optimality reduction of the per-constraint polyhedral $L_1$ QP at `C = 0, d = 0`**:
for `0 < k`, `0 < N`, and `0 ≤ r`, there exist per-constraint multipliers `(β, η)` satisfying
`Papers.arxiv_2210_01341.IsBoundedDRCCPQPL1Optimal` at `C = 0, d = 0` if and only if
`(uBar, t, s)` satisfies `Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL1Optimal`. -/
theorem exists_isBoundedDRCCPQPL1Optimal_zero_iff {m k q N M : ℕ}
    (hk : 0 < k) (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    (ξ : Fin N → PiLp 1 (fun _ : Fin k ↦ ℝ)) (ε : ℝ)
    (qVec : Fin M → Fin (m + 1) → ℝ) (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
    (offset : Fin M → ℝ) (uBar : EuclideanSpace ℝ (Fin (m + 1)))
    (t : Fin M → ℝ) (s : Fin M → Fin N → ℝ) :
    (∃ β η, IsBoundedDRCCPQPL1Optimal U kBar (0 : Matrix (Fin q) (Fin k) ℝ) (0 : Fin q → ℝ)
        ξ r ε qVec RMat offset uBar t s β η) ↔
      IsUnboundedDRCCPQPL1Optimal U kBar ξ r ε qVec RMat offset uBar t s := by
  constructor
  · rintro ⟨β, η, hopt⟩
    rw [isBoundedDRCCPQPL1Optimal_iff] at hopt
    rw [isUnboundedDRCCPQPL1Optimal_iff]
    refine ⟨(exists_isBoundedDRCCPQPL1Feasible_zero_iff hk hN hr U ξ ε qVec RMat offset uBar t
      s).mp ⟨β, η, hopt.1⟩, fun uBar' t' s' hfeas' ↦ ?_⟩
    obtain ⟨β', η', hbdd'⟩ := (exists_isBoundedDRCCPQPL1Feasible_zero_iff hk hN hr U ξ ε qVec RMat
      offset uBar' t' s').mpr hfeas'
    exact hopt.2 uBar' t' s' β' η' hbdd'
  · intro hopt
    rw [isUnboundedDRCCPQPL1Optimal_iff] at hopt
    obtain ⟨β, η, hbdd⟩ := (exists_isBoundedDRCCPQPL1Feasible_zero_iff hk hN hr U ξ ε qVec RMat
      offset uBar t s).mpr hopt.1
    refine ⟨β, η, isBoundedDRCCPQPL1Optimal_iff.mpr ⟨hbdd, fun uBar' t' s' β' η' hbdd' ↦ ?_⟩⟩
    exact hopt.2 uBar' t' s' ((exists_isBoundedDRCCPQPL1Feasible_zero_iff hk hN hr U ξ ε qVec RMat
      offset uBar' t' s').mp ⟨β', η', hbdd'⟩)

/-- **Non-reduction of the shared-multiplier polyhedral $L_1$ QP at `C = 0, d = 0` for `M = 2`**:
for `m = 1, k = 2`, arbitrary row count `q : ℕ`, `N = 1, M = 2, r = 1, ε = 1 / 2`, there exists a
concrete two-constraint instance on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` at which `(kBar, ![0, 2], 0)`
satisfies `Papers.arxiv_2210_01341.IsUnboundedDRCCPQPL1Feasible` (and per-constraint
`Papers.arxiv_2210_01341.IsBoundedDRCCPQPL1Feasible` at `C = 0, d = 0`), while
`Papers.arxiv_2210_01341.IsSharedBoundedDRCCPQPL1Feasible` at `C = 0, d = 0` has no solution
`(β, η)` (and in fact no solution `(uBar, t', s', β, η)` over
`U = Papers.arxiv_2210_01341.augmentedInputSet 1`). -/
theorem not_equiv_sharedBoundedDRCCPQPL1_zero_fin_two (q : ℕ) :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := augmentedInputSet 1
    let kBar : EuclideanSpace ℝ (Fin 2) := augmentedControl 0
    let C : Matrix (Fin q) (Fin 2) ℝ := 0
    let d : Fin q → ℝ := 0
    let ξ : Fin 1 → PiLp 1 (fun _ : Fin 2 ↦ ℝ) := fun _ ↦ 0
    let r : ℝ := 1
    let ε : ℝ := 1 / 2
    let qVec : Fin 2 → Fin 2 → ℝ := 0
    let RMat : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![0, Matrix.of ![![(1 : ℝ), 1], ![0, 0]]]
    let offset : Fin 2 → ℝ := ![0, -2]
    let t : Fin 2 → ℝ := ![0, 2]
    let s : Fin 2 → Fin 1 → ℝ := 0
    IsUnboundedDRCCPQPL1Feasible U ξ r ε qVec RMat offset kBar t s ∧
      (∃ β η, IsBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset kBar t s β η) ∧
      (¬ ∃ β η, IsSharedBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset kBar t s β η) ∧
      (¬ ∃ uBar t' s' β η,
        IsSharedBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t' s' β η) := by
  intro U kBar C d ξ r ε qVec RMat offset t s
  have hkBar0 : kBar 0 = 1 := augmentedControl_zero 0
  have hunb : IsUnboundedDRCCPQPL1Feasible U ξ r ε qVec RMat offset kBar t s := by
    rw [isUnboundedDRCCPQPL1Feasible_iff]
    refine ⟨augmentedControl_mem_augmentedInputSet 0, ?_, ?_⟩
    · rw [Fin.forall_fin_two]; refine ⟨fun j ↦ by simp [r, ε, RMat, s, t], fun j ↦ ?_⟩
      have hmul : ((RMat 1)ᵀ *ᵥ WithLp.ofLp kBar) j = 1 := by
        change ((Matrix.of ![![(1 : ℝ), 1], ![0, 0]])ᵀ *ᵥ WithLp.ofLp kBar) j = 1
        rw [transpose_firstRowConst2_mulVec_apply]; change kBar 0 * 1 = 1; rw [hkBar0, one_mul]
      rw [hmul]; norm_num [r, ε, s, t]
    · rw [Fin.forall_fin_two]; constructor <;> intro i <;> fin_cases i <;>
        simp [affineUncertainConstraint_apply, qVec, RMat, offset, ξ, t, s]
  have hper : ∃ β η, IsBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset kBar t s β η :=
    (exists_isBoundedDRCCPQPL1Feasible_zero_iff Nat.two_pos Nat.one_pos (by norm_num [r]) U ξ ε
      qVec RMat offset kBar t s).mpr hunb
  have hno_shared_all : ¬ ∃ uBar t' s' β η,
      IsSharedBoundedDRCCPQPL1Feasible U C d ξ r ε qVec RMat offset uBar t' s' β η := by
    rintro ⟨uBar, t', s', β, η, hsh⟩
    rw [isSharedBoundedDRCCPQPL1Feasible_iff] at hsh; obtain ⟨hu, _, hbud, hs0, hineq, hnh⟩ := hsh
    have hu0 : uBar 0 = 1 := mem_augmentedInputSet_iff.mp hu
    have hnorm1 := (hnh 1 0).1 0
    have hv1 : ((RMat 1)ᵀ *ᵥ WithLp.ofLp uBar - Cᵀ *ᵥ η 0) 0 = 1 := by
      have hC0 : Cᵀ *ᵥ η 0 = 0 := by simp [C]
      rw [hC0, sub_zero]
      change ((Matrix.of ![![(1 : ℝ), 1], ![0, 0]])ᵀ *ᵥ WithLp.ofLp uBar) 0 = 1
      rw [transpose_firstRowConst2_mulVec_apply]; change uBar 0 * 1 = 1; rw [hu0, one_mul]
    rw [hv1] at hnorm1
    have hβ1 : 1 ≤ β := by norm_num at hnorm1; exact hnorm1
    have ht0_le : t' 0 ≤ s' 0 0 := by simpa [qVec, C, d, ξ, offset] using hineq 0 0
    have hbud0 := hbud 0
    simp only [r, ε, mul_one, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one] at hbud0
    linarith [hs0 0 0]
  exact ⟨hunb, hper, fun ⟨β, η, h⟩ ↦ hno_shared_all ⟨kBar, t, s, β, η, h⟩, hno_shared_all⟩

end ZeroMatrixComparison

end Papers.arxiv_2210_01341
