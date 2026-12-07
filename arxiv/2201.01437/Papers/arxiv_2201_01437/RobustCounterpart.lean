module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baichuan Mo, Haris N. Koutsopoulos, Max
   Zuo-Jun Shen, Jinhua Zhao, "Robust Path Recommendations During Public Transit Disruptions
   Under Demand Uncertainty", arXiv:2201.01437v2, https://arxiv.org/abs/2201.01437, DOI:
   https://doi.org/10.1016/j.trb.2023.02.004. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Papers.arxiv_2201_01437.DemandUncertainty

/-!
# Six-Block SOCP Robust Counterpart, Worst-Case Demand, and Stochastic Incident Duration

This module formalizes the six-block second-order cone programming (SOCP) robust counterpart over
the combined ellipsoidal and polyhedral demand uncertainty set, epigraph elimination, the
worst-case demand subproblem `[WD]`, the zero-radius (`ρ = 0`) nominal LP reduction, and the
stochastic incident-duration extension from Baichuan Mo, Haris N. Koutsopoulos, Max Zuo-Jun Shen,
and Jinhua Zhao, *Robust Path Recommendations During Public Transit Disruptions Under Demand
Uncertainty* (`arXiv:2201.01437v2`).

## Main declarations

- **Six-block SOCP robust counterpart and epigraph elimination** (`Papers.arxiv_2201_01437`):
  `RobustCounterpartDual`, `instZeroRobustCounterpartDual`, `ellipsoidalOnlyDual`,
  `RCDualConstraints`, `rcDualConstraints_ellipsoidalOnlyDual`, `rcPenalty`,
  `rcPenalty_ellipsoidalOnlyDual`, `rcCounterpartLHS`, `rcCounterpartLHS_eq_sum_dBar`,
  `rcObjective`, `rcObjective_eq_sum_add_rcPenalty`, `rcObjective_le_iff_exists_secondOrderCone`,
  `rcCounterpartLHS_le_epigraphRHS_iff`, `robust_combined_of_rcDualConstraints`,
  `robust_combined_iff_exists_rcDualVars`, `robust_combined_iff_exists_rcDualVars_of_iInter_ri`,
  `rcEpigraph_feasible_and_isMinOn_iff`, `nominal_vs_perturbed_demand_term_ne_witness`.
- **Worst-case demand and nominal reduction** (`Papers.arxiv_2201_01437`):
  `sum_flowOfShares_perturbedDemand_eq`, `combinedUncertaintySet_zero_eq_singleton`,
  `exists_isMaxOn_worstCaseDemand`, `isLeast_rcObjective_worstCase`,
  `isLeast_rcObjective_iff_eq_worstCase`, `isMinOn_rcObjective_iff_eq_worstCase`,
  `isLeast_rcObjective_zero_iff`, `rcObjective_zero_feasible_and_isMinOn_iff_nominal`.
- **Stochastic incident duration** (`Papers.arxiv_2201_01437`): `expectedRefCost`,
  `expectedMarginalTime`, `expected_linearizedShareTime_eq`,
  `expected_linearizedShareTime_add_rcPenalty_eq`, `expected_rcObjective_eq`,
  `stochastic_robust_combined_iff_exists_rcDualVars`, `rcDualConstraints_depends_on_beta_witness`.

## Source correspondence

- `main.tex`, Section 3.4 (lines 526–564, Eqs. (27a)–(29)): `RobustCounterpartDual`,
  `RCDualConstraints`, `rcPenalty`, `rcCounterpartLHS`, `rcObjective`,
  `robust_combined_of_rcDualConstraints`, `robust_combined_iff_exists_rcDualVars`,
  `robust_combined_iff_exists_rcDualVars_of_iInter_ri`, `rcCounterpartLHS_le_epigraphRHS_iff`,
  `rcEpigraph_feasible_and_isMinOn_iff`, `rcObjective_le_iff_exists_secondOrderCone`.
- `main.tex`, Section 3.5 (lines 568–605, `[RC]` and `[WD]`, and Section 5.2, line 732):
  `rcObjective_eq_sum_add_rcPenalty`, `exists_isMaxOn_worstCaseDemand`,
  `isLeast_rcObjective_worstCase`, `isLeast_rcObjective_iff_eq_worstCase`,
  `isMinOn_rcObjective_iff_eq_worstCase`, `sum_flowOfShares_perturbedDemand_eq`,
  `combinedUncertaintySet_zero_eq_singleton`,
  `isLeast_rcObjective_zero_iff`, `rcObjective_zero_feasible_and_isMinOn_iff_nominal` (line 732).
- `main.tex`, Section 4.2 (Incident duration uncertainty, lines 683–701):
  `expectedRefCost`, `expectedMarginalTime`, `expected_linearizedShareTime_eq`,
  `expected_linearizedShareTime_add_rcPenalty_eq`, `expected_rcObjective_eq`,
  `stochastic_robust_combined_iff_exists_rcDualVars`, `rcDualConstraints_depends_on_beta_witness`.

## Formalization Notes

- `arXiv:2201.01437v2`, Sections 3.4, 3.5, and 4.2 (lines 548, 558, 572, 688, and 695): when
  expanding
  $(\boldsymbol{A}\bar{\boldsymbol{d}})^T \boldsymbol{p} = \sum_{(h,k,r) \in \mathcal{F}}
  \beta_{hkr} \bar{d}_{hk} p_{hkr}$, the overbar on $\bar{d}_{hk}$ is omitted and written $d_{hk}$
  (`rcCounterpartLHS_eq_sum_dBar`, `nominal_vs_perturbed_demand_term_ne_witness`).
- `arXiv:2201.01437v2`, Section 4.2 (line 701): line 701 remarks that
  $\beta_{hkr}(\tilde{\boldsymbol{f}})$ does not enter the robust-counterpart constraints, whereas
  $(\boldsymbol{A}\boldsymbol{D})^T \boldsymbol{p} = \sum_{i=1}^6 \boldsymbol{y}_i$ depends on
  $\boldsymbol{\beta}$ (`rcDualConstraints_depends_on_beta_witness`,
  `stochastic_robust_combined_iff_exists_rcDualVars`).
-/

public section

namespace Papers.arxiv_2201_01437

open Matrix Set VariationalAnalysis WithLp
open scoped BigOperators InnerProductSpace Matrix

private lemma inner_toLp_transpose_mulVec {κ ι : Type*} [Fintype κ] [Fintype ι]
    (M : Matrix κ ι ℝ) (x : κ → ℝ) (z : EuclideanSpace ℝ ι) :
    ⟪WithLp.toLp 2 (Mᵀ *ᵥ x), z⟫_ℝ = (M *ᵥ WithLp.ofLp z) ⬝ᵥ x := by
  rw [PiLp.inner_apply, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp [dotProduct, mul_comm]

private lemma const_beta_transpose_mulVec_of_validPathShares {H_idx K_idx : Type*}
    [Fintype H_idx] [DecidableEq H_idx] [Fintype K_idx] [DecidableEq K_idx]
    {R : K_idx → Type*} [∀ k, Fintype (R k)] {p : PathIndex H_idx K_idx R → ℝ}
    (hp : ValidPathShares R p) (c : ℝ) :
    (demandPathMatrix (fun _ ↦ c))ᵀ *ᵥ p = fun _ ↦ c := by
  ext ⟨h, k⟩; rw [transpose_demandPathMatrix_mulVec, ← Finset.mul_sum, hp.sum_eq_one h k, mul_one]

/-! ### 1. Six-block SOCP robust counterpart, epigraph elimination, and overbar witness -/

/-- Dual multiplier and perturbation decomposition `(u₁, u₂, v₁, v₂, u₃, y₁, ..., y₆)` for the
six-block SOCP robust counterpart over `combinedUncertaintySet`. -/
@[ext]
structure RobustCounterpartDual (H_idx K_idx : Type*) [Fintype H_idx] [Fintype K_idx] where
  /-- Dual multiplier vector for the upper OD box bound `D z ≤ dU - dBar`. -/
  u1 : H_idx × K_idx → ℝ
  /-- Dual multiplier vector for the lower OD box bound `-D z ≤ dBar - dL`. -/
  u2 : H_idx × K_idx → ℝ
  /-- Dual multiplier vector for the upper period-sum bound `(S D) z ≤ dHU - S dBar`. -/
  v1 : H_idx → ℝ
  /-- Dual multiplier vector for the lower period-sum bound `-(S D) z ≤ S dBar - dHL`. -/
  v2 : H_idx → ℝ
  /-- Scalar dual multiplier for the total-demand budget bound `(1ᵀ D) z ≤ (Γ - 1) (1ᵀ dBar)`. -/
  u3 : ℝ
  /-- Dual perturbation vector assigned to `zEllipsoid`. -/
  y1 : EuclideanSpace ℝ (H_idx × K_idx)
  /-- Dual perturbation vector assigned to the upper OD box bound. -/
  y2 : EuclideanSpace ℝ (H_idx × K_idx)
  /-- Dual perturbation vector assigned to the lower OD box bound. -/
  y3 : EuclideanSpace ℝ (H_idx × K_idx)
  /-- Dual perturbation vector assigned to the upper period-sum bound. -/
  y4 : EuclideanSpace ℝ (H_idx × K_idx)
  /-- Dual perturbation vector assigned to the lower period-sum bound. -/
  y5 : EuclideanSpace ℝ (H_idx × K_idx)
  /-- Dual perturbation vector assigned to the total-demand budget bound. -/
  y6 : EuclideanSpace ℝ (H_idx × K_idx)

/-- Zero dual tuple in `RobustCounterpartDual H_idx K_idx`. -/
noncomputable instance instZeroRobustCounterpartDual {H_idx K_idx : Type*}
    [Fintype H_idx] [Fintype K_idx] : Zero (RobustCounterpartDual H_idx K_idx) :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

section PenaltyAndObjective
variable {H_idx K_idx : Type*} [Fintype H_idx] [DecidableEq H_idx] [Fintype K_idx]

/-- Ellipsoidal-plus-polyhedral dual robustness penalty `ρ ‖y₁‖_2 + (dU - dBar)ᵀ u₁ +
(dBar - dL)ᵀ u₂ + (dHU - S dBar)ᵀ v₁ + (S dBar - dHL)ᵀ v₂ + (Γ - 1) (1ᵀ dBar) u₃`. -/
noncomputable def rcPenalty (ρ : ℝ) (dBar dL dU : H_idx × K_idx → ℝ) (dHL dHU : H_idx → ℝ)
    (Γ : ℝ) (dv : RobustCounterpartDual H_idx K_idx) : ℝ :=
  ρ * ‖dv.y1‖ + (dU - dBar) ⬝ᵥ dv.u1 + (dBar - dL) ⬝ᵥ dv.u2 +
    (dHU - periodSumMatrix H_idx K_idx *ᵥ dBar) ⬝ᵥ dv.v1 +
    (periodSumMatrix H_idx K_idx *ᵥ dBar - dHL) ⬝ᵥ dv.v2 +
    (Γ - 1) * ((1 : H_idx × K_idx → ℝ) ⬝ᵥ dBar) * dv.u3

theorem rcPenalty_def (ρ : ℝ) (dBar dL dU : H_idx × K_idx → ℝ) (dHL dHU : H_idx → ℝ) (Γ : ℝ)
    (dv : RobustCounterpartDual H_idx K_idx) : rcPenalty ρ dBar dL dU dHL dHU Γ dv =
      ρ * ‖dv.y1‖ + (dU - dBar) ⬝ᵥ dv.u1 + (dBar - dL) ⬝ᵥ dv.u2 +
        (dHU - periodSumMatrix H_idx K_idx *ᵥ dBar) ⬝ᵥ dv.v1 +
        (periodSumMatrix H_idx K_idx *ᵥ dBar - dHL) ⬝ᵥ dv.v2 +
        (Γ - 1) * ((1 : H_idx × K_idx → ℝ) ⬝ᵥ dBar) * dv.u3 := by rfl

variable {R : K_idx → Type*} [∀ k, Fintype (R k)]

/-- SOCP robust-counterpart objective `Ẑ^{RC}(p, u, v, y)` obtained by adding `rcPenalty` to
`linearizedShareTime Z_ref f_ref β dBar p`. -/
noncomputable def rcObjective (Z_ref : ℝ) (f_ref β : PathIndex H_idx K_idx R → ℝ) (ρ : ℝ)
    (dBar dL dU : H_idx × K_idx → ℝ) (dHL dHU : H_idx → ℝ) (Γ : ℝ)
    (p : PathIndex H_idx K_idx R → ℝ) (dv : RobustCounterpartDual H_idx K_idx) : ℝ :=
  linearizedShareTime Z_ref f_ref β dBar p + rcPenalty ρ dBar dL dU dHL dHU Γ dv

theorem rcObjective_def (Z_ref : ℝ) (f_ref β : PathIndex H_idx K_idx R → ℝ) (ρ : ℝ)
    (dBar dL dU : H_idx × K_idx → ℝ) (dHL dHU : H_idx → ℝ) (Γ : ℝ)
    (p : PathIndex H_idx K_idx R → ℝ) (dv : RobustCounterpartDual H_idx K_idx) :
    rcObjective Z_ref f_ref β ρ dBar dL dU dHL dHU Γ p dv =
      linearizedShareTime Z_ref f_ref β dBar p + rcPenalty ρ dBar dL dU dHL dHU Γ dv := by rfl

/-- Explicit sum-and-penalty expansion of `rcObjective` matching the eliminated SOCP objective
`∑_{idx ∈ F} β_{idx} (dBar_{idx.1} p_{idx} - f_ref_{idx}) + rcPenalty + Z_ref`. -/
theorem rcObjective_eq_sum_add_rcPenalty (Z_ref : ℝ) (f_ref β : PathIndex H_idx K_idx R → ℝ)
    (ρ : ℝ) (dBar dL dU : H_idx × K_idx → ℝ) (dHL dHU : H_idx → ℝ) (Γ : ℝ)
    (p : PathIndex H_idx K_idx R → ℝ) (dv : RobustCounterpartDual H_idx K_idx) :
    rcObjective Z_ref f_ref β ρ dBar dL dU dHL dHU Γ p dv =
      (∑ idx : PathIndex H_idx K_idx R, β idx * (dBar idx.1 * p idx - f_ref idx)) +
        rcPenalty ρ dBar dL dU dHL dHU Γ dv + Z_ref := by
  rw [rcObjective_def (dv := dv), linearizedShareTime_def]; ring

/-- Second-order cone characterization of `rcObjective ≤ t` for `0 ≤ ρ` via membership of
`WithLp.toLp 2 (τ, dv.y1)` in `ProperCone.secondOrderCone`. -/
theorem rcObjective_le_iff_exists_secondOrderCone {ρ : ℝ} (hρ : 0 ≤ ρ) (Z_ref : ℝ)
    (f_ref β : PathIndex H_idx K_idx R → ℝ) (dBar dL dU : H_idx × K_idx → ℝ) (dHL dHU : H_idx → ℝ)
    (Γ : ℝ) (p : PathIndex H_idx K_idx R → ℝ) (dv : RobustCounterpartDual H_idx K_idx) (t : ℝ) :
    rcObjective Z_ref f_ref β ρ dBar dL dU dHL dHU Γ p dv ≤ t ↔
      ∃ τ : ℝ, WithLp.toLp 2 (τ, dv.y1) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (H_idx × K_idx)) ∧
        linearizedShareTime Z_ref f_ref β dBar p + ρ * τ + (dU - dBar) ⬝ᵥ dv.u1 +
          (dBar - dL) ⬝ᵥ dv.u2 + (dHU - periodSumMatrix H_idx K_idx *ᵥ dBar) ⬝ᵥ dv.v1 +
          (periodSumMatrix H_idx K_idx *ᵥ dBar - dHL) ⬝ᵥ dv.v2 +
          (Γ - 1) * ((1 : H_idx × K_idx → ℝ) ⬝ᵥ dBar) * dv.u3 ≤ t := by
  rw [rcObjective_def, rcPenalty_def]
  refine ⟨fun h ↦ ⟨‖dv.y1‖, by rw [ProperCone.mem_secondOrderCone_iff]; simp, by linarith⟩, ?_⟩
  rintro ⟨τ, hcone, hle⟩
  simp only [ProperCone.mem_secondOrderCone_iff, WithLp.toLp_snd, WithLp.toLp_fst] at hcone
  linarith [mul_le_mul_of_nonneg_left hcone hρ]
end PenaltyAndObjective

private abbrev PolyRowIdx (H_idx K_idx : Type*) : Type _ :=
  ((H_idx × K_idx) ⊕ (H_idx × K_idx)) ⊕ ((H_idx ⊕ H_idx) ⊕ Unit)

section StackedPolyhedronOnly
variable {H_idx K_idx : Type*} [Fintype H_idx] [DecidableEq H_idx] [Fintype K_idx]

private noncomputable def combinedPolyMatrix (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) :
    Matrix (PolyRowIdx H_idx K_idx) (H_idx × K_idx) ℝ :=
  Matrix.of fun r hk ↦ match r with
    | .inl (.inl i) => D i hk | .inl (.inr i) => -D i hk
    | .inr (.inl (.inl h)) => (periodSumMatrix H_idx K_idx * D) h hk
    | .inr (.inl (.inr h)) => -(periodSumMatrix H_idx K_idx * D) h hk
    | .inr (.inr ()) => ((1 : H_idx × K_idx → ℝ) ᵥ* D) hk

private noncomputable def combinedPolyRHS (dBar dL dU : H_idx × K_idx → ℝ)
    (dHL dHU : H_idx → ℝ) (Γ : ℝ) : PolyRowIdx H_idx K_idx → ℝ
  | .inl (.inl i) => (dU - dBar) i | .inl (.inr i) => (dBar - dL) i
  | .inr (.inl (.inl h)) => (dHU - periodSumMatrix H_idx K_idx *ᵥ dBar) h
  | .inr (.inl (.inr h)) => (periodSumMatrix H_idx K_idx *ᵥ dBar - dHL) h
  | .inr (.inr ()) => (Γ - 1) * ((1 : H_idx × K_idx → ℝ) ⬝ᵥ dBar)

private lemma polyInter_eq_euclideanPolyhedron (dBar dL dU : H_idx × K_idx → ℝ)
    (dHL dHU : H_idx → ℝ) (Γ : ℝ) (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) :
    zPolyBox dBar D dL dU ∩ zPolyPeriod dBar D dHL dHU ∩ zPolyBudget dBar D Γ =
      PaperLib.Optimization.euclideanPolyhedron (combinedPolyMatrix D)
        (combinedPolyRHS dBar dL dU dHL dHU Γ) := by
  have hneg : ∀ (row z : H_idx × K_idx → ℝ) (ai bi : ℝ),
      (∑ hk, -row hk * z hk ≤ ai - bi) ↔ bi - ai ≤ ∑ hk, row hk * z hk := fun row z ai bi ↦ by
    simp only [neg_mul, Finset.sum_neg_distrib]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  ext z; rw [Set.mem_inter_iff, Set.mem_inter_iff, mem_zPolyBox_iff, mem_zPolyPeriod_iff,
    mem_zPolyBudget_iff_vecMul_le, PaperLib.Optimization.mem_euclideanPolyhedron_iff]
  refine ⟨fun ⟨⟨⟨hBL, hBU⟩, ⟨hPL, hPU⟩⟩, hBud⟩ r ↦ ?_, fun h ↦ ?_⟩
  · rcases r with (i | i) | ((h | h) | ⟨⟩)
    exacts [hBU i, (hneg (D i) z.ofLp (dBar i) (dL i)).mpr (hBL i), hPU h,
      (hneg ((periodSumMatrix H_idx K_idx * D) h) z.ofLp
        ((periodSumMatrix H_idx K_idx *ᵥ dBar) h) (dHL h)).mpr (hPL h), hBud]
  · exact ⟨⟨⟨fun i ↦ (hneg (D i) z.ofLp (dBar i) (dL i)).mp (h (.inl (.inr i))),
        fun i ↦ h (.inl (.inl i))⟩,
      ⟨fun h₀ ↦ (hneg ((periodSumMatrix H_idx K_idx * D) h₀) z.ofLp
        ((periodSumMatrix H_idx K_idx *ᵥ dBar) h₀) (dHL h₀)).mp (h (.inr (.inl (.inr h₀)))),
        fun h₀ ↦ h (.inr (.inl (.inl h₀)))⟩⟩, h (.inr (.inr ()))⟩

private lemma robust_combined_eq_closedBall_inter_poly (ρ : ℝ) (dBar dL dU : H_idx × K_idx → ℝ)
    (dHL dHU : H_idx → ℝ) (Γ : ℝ) (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) :
    combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D =
      Metric.closedBall (0 : EuclideanSpace ℝ (H_idx × K_idx)) ρ ∩
        PaperLib.Optimization.euclideanPolyhedron (combinedPolyMatrix D)
          (combinedPolyRHS dBar dL dU dHL dHU Γ) := by
  rw [combinedUncertaintySet_def, zEllipsoid_def, Set.inter_assoc, Set.inter_assoc,
    ← Set.inter_assoc (zPolyBox dBar D dL dU), polyInter_eq_euclideanPolyhedron]

private noncomputable def packDualMul (dv : RobustCounterpartDual H_idx K_idx) :
    PolyRowIdx H_idx K_idx → ℝ
  | .inl (.inl i) => dv.u1 i | .inl (.inr i) => dv.u2 i
  | .inr (.inl (.inl h)) => dv.v1 h | .inr (.inl (.inr h)) => dv.v2 h | .inr (.inr ()) => dv.u3

private lemma combinedPolyMatrix_transpose_mulVec_pack
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) (dv : RobustCounterpartDual H_idx K_idx) :
    (combinedPolyMatrix D)ᵀ *ᵥ packDualMul dv =
      Dᵀ *ᵥ dv.u1 + -(Dᵀ *ᵥ dv.u2) + (periodSumMatrix H_idx K_idx * D)ᵀ *ᵥ dv.v1 +
        -((periodSumMatrix H_idx K_idx * D)ᵀ *ᵥ dv.v2) +
        dv.u3 • (Dᵀ *ᵥ (1 : H_idx × K_idx → ℝ)) := by
  ext hk
  have h1 : ((1 : H_idx × K_idx → ℝ) ᵥ* D) hk = (Dᵀ *ᵥ (1 : H_idx × K_idx → ℝ)) hk := by
    rw [Matrix.mulVec_transpose]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    Fintype.sum_unique, combinedPolyMatrix, Matrix.of_apply, packDualMul, Pi.add_apply,
    Pi.neg_apply, Pi.smul_apply, smul_eq_mul, h1, neg_mul, Finset.sum_neg_distrib]; ring

private lemma combinedPolyRHS_dotProduct_pack (dBar dL dU : H_idx × K_idx → ℝ)
    (dHL dHU : H_idx → ℝ) (Γ : ℝ) (dv : RobustCounterpartDual H_idx K_idx) :
    combinedPolyRHS dBar dL dU dHL dHU Γ ⬝ᵥ packDualMul dv =
      (dU - dBar) ⬝ᵥ dv.u1 + (dBar - dL) ⬝ᵥ dv.u2 +
        (dHU - periodSumMatrix H_idx K_idx *ᵥ dBar) ⬝ᵥ dv.v1 +
        (periodSumMatrix H_idx K_idx *ᵥ dBar - dHL) ⬝ᵥ dv.v2 +
        (Γ - 1) * ((1 : H_idx × K_idx → ℝ) ⬝ᵥ dBar) * dv.u3 := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, combinedPolyRHS, packDualMul]
  ring
end StackedPolyhedronOnly

section DualConstraintsAndCounterpart
variable {H_idx K_idx : Type*} [Fintype H_idx] [DecidableEq H_idx]
  [Fintype K_idx] [DecidableEq K_idx] {R : K_idx → Type*} [∀ k, Fintype (R k)]

/-- Canonical feasible dual assignment placing `(A D)ᵀ p` onto `y1` with zero polyhedral duals. -/
noncomputable def ellipsoidalOnlyDual (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ)
    (β p : PathIndex H_idx K_idx R → ℝ) : RobustCounterpartDual H_idx K_idx where
  u1 := 0; u2 := 0; v1 := 0; v2 := 0; u3 := 0
  y1 := WithLp.toLp 2 ((demandPathMatrix β * D)ᵀ *ᵥ p)
  y2 := 0; y3 := 0; y4 := 0; y5 := 0; y6 := 0

/-- Linear equality and nonnegativity constraints coupling `dv : RobustCounterpartDual H_idx K_idx`
to `D`, `β`, and `p` in the robust counterpart. -/
def RCDualConstraints (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ)
    (β p : PathIndex H_idx K_idx R → ℝ) (dv : RobustCounterpartDual H_idx K_idx) : Prop :=
  Dᵀ *ᵥ dv.u1 = WithLp.ofLp dv.y2 ∧ -(Dᵀ *ᵥ dv.u2) = WithLp.ofLp dv.y3 ∧
    (periodSumMatrix H_idx K_idx * D)ᵀ *ᵥ dv.v1 = WithLp.ofLp dv.y4 ∧
    -((periodSumMatrix H_idx K_idx * D)ᵀ *ᵥ dv.v2) = WithLp.ofLp dv.y5 ∧
    dv.u3 • (Dᵀ *ᵥ (1 : H_idx × K_idx → ℝ)) = WithLp.ofLp dv.y6 ∧
    WithLp.ofLp (dv.y1 + dv.y2 + dv.y3 + dv.y4 + dv.y5 + dv.y6) =
      (demandPathMatrix β * D)ᵀ *ᵥ p ∧
    0 ≤ dv.u1 ∧ 0 ≤ dv.u2 ∧ 0 ≤ dv.v1 ∧ 0 ≤ dv.v2 ∧ 0 ≤ dv.u3

theorem rcDualConstraints_def (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ)
    (β p : PathIndex H_idx K_idx R → ℝ) (dv : RobustCounterpartDual H_idx K_idx) :
    RCDualConstraints D β p dv =
      (Dᵀ *ᵥ dv.u1 = WithLp.ofLp dv.y2 ∧ -(Dᵀ *ᵥ dv.u2) = WithLp.ofLp dv.y3 ∧
        (periodSumMatrix H_idx K_idx * D)ᵀ *ᵥ dv.v1 = WithLp.ofLp dv.y4 ∧
        -((periodSumMatrix H_idx K_idx * D)ᵀ *ᵥ dv.v2) = WithLp.ofLp dv.y5 ∧
        dv.u3 • (Dᵀ *ᵥ (1 : H_idx × K_idx → ℝ)) = WithLp.ofLp dv.y6 ∧
        WithLp.ofLp (dv.y1 + dv.y2 + dv.y3 + dv.y4 + dv.y5 + dv.y6) =
          (demandPathMatrix β * D)ᵀ *ᵥ p ∧
        0 ≤ dv.u1 ∧ 0 ≤ dv.u2 ∧ 0 ≤ dv.v1 ∧ 0 ≤ dv.v2 ∧ 0 ≤ dv.u3) := by rfl

@[grind =] theorem rcDualConstraints_iff {D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ}
    {β p : PathIndex H_idx K_idx R → ℝ} {dv : RobustCounterpartDual H_idx K_idx} :
    RCDualConstraints D β p dv ↔
      Dᵀ *ᵥ dv.u1 = WithLp.ofLp dv.y2 ∧ -(Dᵀ *ᵥ dv.u2) = WithLp.ofLp dv.y3 ∧
        (periodSumMatrix H_idx K_idx * D)ᵀ *ᵥ dv.v1 = WithLp.ofLp dv.y4 ∧
        -((periodSumMatrix H_idx K_idx * D)ᵀ *ᵥ dv.v2) = WithLp.ofLp dv.y5 ∧
        dv.u3 • (Dᵀ *ᵥ (1 : H_idx × K_idx → ℝ)) = WithLp.ofLp dv.y6 ∧
        WithLp.ofLp (dv.y1 + dv.y2 + dv.y3 + dv.y4 + dv.y5 + dv.y6) =
          (demandPathMatrix β * D)ᵀ *ᵥ p ∧
        0 ≤ dv.u1 ∧ 0 ≤ dv.u2 ∧ 0 ≤ dv.v1 ∧ 0 ≤ dv.v2 ∧ 0 ≤ dv.u3 := by rfl

/-- `ellipsoidalOnlyDual D β p` satisfies `RCDualConstraints D β p` for all `D`, `β`, and `p`. -/
theorem rcDualConstraints_ellipsoidalOnlyDual (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ)
    (β p : PathIndex H_idx K_idx R → ℝ) : RCDualConstraints D β p (ellipsoidalOnlyDual D β p) := by
  simp [RCDualConstraints, ellipsoidalOnlyDual]

@[simp, grind =] theorem rcPenalty_ellipsoidalOnlyDual (ρ : ℝ) (dBar dL dU : H_idx × K_idx → ℝ)
    (dHL dHU : H_idx → ℝ) (Γ : ℝ) (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ)
    (β p : PathIndex H_idx K_idx R → ℝ) :
    rcPenalty ρ dBar dL dU dHL dHU Γ (ellipsoidalOnlyDual D β p) =
      ρ * ‖WithLp.toLp 2 ((demandPathMatrix β * D)ᵀ *ᵥ p)‖ := by
  simp [rcPenalty, ellipsoidalOnlyDual]

/-- Left-hand side `(A *ᵥ dBar) ⬝ᵥ p + rcPenalty` of the robust counterpart inequality `≤ b`. -/
noncomputable def rcCounterpartLHS (ρ : ℝ) (dBar dL dU : H_idx × K_idx → ℝ) (dHL dHU : H_idx → ℝ)
    (Γ : ℝ) (β p : PathIndex H_idx K_idx R → ℝ) (dv : RobustCounterpartDual H_idx K_idx) : ℝ :=
  (demandPathMatrix β *ᵥ dBar) ⬝ᵥ p + rcPenalty ρ dBar dL dU dHL dHU Γ dv

theorem rcCounterpartLHS_def (ρ : ℝ) (dBar dL dU : H_idx × K_idx → ℝ) (dHL dHU : H_idx → ℝ)
    (Γ : ℝ) (β p : PathIndex H_idx K_idx R → ℝ) (dv : RobustCounterpartDual H_idx K_idx) :
    rcCounterpartLHS ρ dBar dL dU dHL dHU Γ β p dv =
      (demandPathMatrix β *ᵥ dBar) ⬝ᵥ p + rcPenalty ρ dBar dL dU dHL dHU Γ dv := by rfl

/-- Summation expansion of `rcCounterpartLHS` showing the nominal demand coefficient `dBar`. -/
theorem rcCounterpartLHS_eq_sum_dBar (ρ : ℝ) (dBar dL dU : H_idx × K_idx → ℝ) (dHL dHU : H_idx → ℝ)
    (Γ : ℝ) (β p : PathIndex H_idx K_idx R → ℝ) (dv : RobustCounterpartDual H_idx K_idx) :
    rcCounterpartLHS ρ dBar dL dU dHL dHU Γ β p dv =
      (∑ idx : PathIndex H_idx K_idx R, β idx * dBar idx.1 * p idx) +
        rcPenalty ρ dBar dL dU dHL dHU Γ dv := by
  rw [rcCounterpartLHS_def (dv := dv), dotProduct_demandPathMatrix_mulVec]

/-- Equivalence between `rcCounterpartLHS ≤ epigraphRHS Z_ref f_ref β t` and `rcObjective ≤ t`. -/
theorem rcCounterpartLHS_le_epigraphRHS_iff (Z_ref : ℝ) (f_ref β : PathIndex H_idx K_idx R → ℝ)
    (ρ : ℝ) (dBar dL dU : H_idx × K_idx → ℝ) (dHL dHU : H_idx → ℝ) (Γ : ℝ)
    (p : PathIndex H_idx K_idx R → ℝ) (dv : RobustCounterpartDual H_idx K_idx) (t : ℝ) :
    rcCounterpartLHS ρ dBar dL dU dHL dHU Γ β p dv ≤ epigraphRHS Z_ref f_ref β t ↔
      rcObjective Z_ref f_ref β ρ dBar dL dU dHL dHU Γ p dv ≤ t := by
  rw [rcCounterpartLHS_def, rcObjective_def, linearizedShareTime_eq_dotProduct_sub, epigraphRHS_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma perturbed_dotProduct_eq_add_inner (dBar : H_idx × K_idx → ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) (β p : PathIndex H_idx K_idx R → ℝ)
    (z : EuclideanSpace ℝ (H_idx × K_idx)) :
    (demandPathMatrix β *ᵥ dBar + (demandPathMatrix β * D) *ᵥ WithLp.ofLp z) ⬝ᵥ p =
      (demandPathMatrix β *ᵥ dBar) ⬝ᵥ p +
        ⟪WithLp.toLp 2 ((demandPathMatrix β * D)ᵀ *ᵥ p), z⟫_ℝ := by
  rw [add_dotProduct, inner_toLp_transpose_mulVec (demandPathMatrix β * D) p z]

section CounterpartEquivalences
variable {ρ : ℝ} {dBar dL dU : H_idx × K_idx → ℝ} {dHL dHU : H_idx → ℝ} {Γ : ℝ}
  {D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ}

/-- Unconditional weak sufficiency for the six-block SOCP robust counterpart (`0 ≤ ρ`). -/
theorem robust_combined_of_rcDualConstraints (hρ : 0 ≤ ρ)
    {β p : PathIndex H_idx K_idx R → ℝ} {b : ℝ} {dv : RobustCounterpartDual H_idx K_idx}
    (hdv : RCDualConstraints D β p dv) (hle : rcCounterpartLHS ρ dBar dL dU dHL dHU Γ β p dv ≤ b) :
    ∀ z ∈ combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D,
      (demandPathMatrix β *ᵥ dBar + (demandPathMatrix β * D) *ᵥ WithLp.ofLp z) ⬝ᵥ p ≤ b := by
  rcases hdv with ⟨hy2, hy3, hy4, hy5, hy6, hsum, hu1, hu2, hv1, hv2, hu3⟩
  rw [robust_combined_eq_closedBall_inter_poly]; intro z hz; rw [perturbed_dotProduct_eq_add_inner]
  refine PaperLib.Optimization.forall_mem_closedBall_inter_euclideanPolyhedron_le_of_exists hρ
    ⟨dv.y1, packDualMul dv, ?_, ?_, ?_⟩ z hz
  · intro r; rcases r with (i | i) | ((h | h) | ⟨⟩); exacts [hu1 i, hu2 i, hv1 h, hv2 h, hu3]
  · rw [combinedPolyMatrix_transpose_mulVec_pack, hy2, hy3, hy4, hy5, hy6, ← hsum]
    ext hk; simp [add_assoc]
  · rw [combinedPolyRHS_dotProduct_pack]; rw [rcCounterpartLHS_def, rcPenalty_def] at hle; linarith

/-- Exact six-block SOCP robust counterpart equivalence under mixed Slater and `0 ≤ ρ`. -/
theorem robust_combined_iff_exists_rcDualVars (hρ : 0 ≤ ρ)
    (hslater : (intrinsicInterior ℝ (zEllipsoid H_idx K_idx ρ) ∩
      (zPolyBox dBar D dL dU ∩ zPolyPeriod dBar D dHL dHU ∩ zPolyBudget dBar D Γ)).Nonempty)
    (β p : PathIndex H_idx K_idx R → ℝ) (b : ℝ) :
    (∀ z ∈ combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D,
        (demandPathMatrix β *ᵥ dBar + (demandPathMatrix β * D) *ᵥ WithLp.ofLp z) ⬝ᵥ p ≤ b) ↔
      ∃ dv : RobustCounterpartDual H_idx K_idx,
        RCDualConstraints D β p dv ∧ rcCounterpartLHS ρ dBar dL dU dHL dHU Γ β p dv ≤ b := by
  refine ⟨fun hrob ↦ ?_, fun ⟨dv, hdv, hle⟩ ↦ robust_combined_of_rcDualConstraints hρ hdv hle⟩
  have hslater' : (intrinsicInterior ℝ (Metric.closedBall (0 : EuclideanSpace ℝ _) ρ) ∩
      PaperLib.Optimization.euclideanPolyhedron (combinedPolyMatrix D)
        (combinedPolyRHS dBar dL dU dHL dHU Γ)).Nonempty := by
    rwa [← zEllipsoid_def, ← polyInter_eq_euclideanPolyhedron]
  have hrob' : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (H_idx × K_idx)) ρ ∩
      PaperLib.Optimization.euclideanPolyhedron (combinedPolyMatrix D)
        (combinedPolyRHS dBar dL dU dHL dHU Γ), (demandPathMatrix β *ᵥ dBar) ⬝ᵥ p +
        ⟪WithLp.toLp 2 ((demandPathMatrix β * D)ᵀ *ᵥ p), z⟫_ℝ ≤ b := fun z hz ↦
    perturbed_dotProduct_eq_add_inner dBar D β p z ▸ hrob z
      ((robust_combined_eq_closedBall_inter_poly ρ dBar dL dU dHL dHU Γ D).symm ▸ hz)
  obtain ⟨y₁, u, hu, hyw, hbound⟩ :=
    (PaperLib.Optimization.forall_mem_closedBall_inter_euclideanPolyhedron_le_iff hρ hslater'
      ((demandPathMatrix β *ᵥ dBar) ⬝ᵥ p) b
      (WithLp.toLp 2 ((demandPathMatrix β * D)ᵀ *ᵥ p))).mp hrob'
  let dv : RobustCounterpartDual H_idx K_idx :=
    { u1 := fun i ↦ u (.inl (.inl i)), u2 := fun i ↦ u (.inl (.inr i)),
      v1 := fun h ↦ u (.inr (.inl (.inl h))), v2 := fun h ↦ u (.inr (.inl (.inr h))),
      u3 := u (.inr (.inr ())), y1 := y₁,
      y2 := WithLp.toLp 2 (Dᵀ *ᵥ fun i ↦ u (.inl (.inl i))),
      y3 := WithLp.toLp 2 (-(Dᵀ *ᵥ fun i ↦ u (.inl (.inr i)))),
      y4 := WithLp.toLp 2 ((periodSumMatrix H_idx K_idx * D)ᵀ *ᵥ fun h ↦ u (.inr (.inl (.inl h)))),
      y5 := WithLp.toLp 2
        (-((periodSumMatrix H_idx K_idx * D)ᵀ *ᵥ fun h ↦ u (.inr (.inl (.inr h))))),
      y6 := WithLp.toLp 2 (u (.inr (.inr ())) • (Dᵀ *ᵥ (1 : H_idx × K_idx → ℝ))) }
  have hpack : packDualMul dv = u := by ext r; rcases r with (i | i) | ((h | h) | ⟨⟩) <;> rfl
  refine ⟨dv, ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun i ↦ hu (.inl (.inl i)), fun i ↦ hu (.inl (.inr i)),
    fun h ↦ hu (.inr (.inl (.inl h))), fun h ↦ hu (.inr (.inl (.inr h))),
    hu (.inr (.inr ()))⟩, ?_⟩
  · rw [← hpack, combinedPolyMatrix_transpose_mulVec_pack] at hyw
    ext hk; have hhk := congrFun hyw hk
    simp only [dv, WithLp.ofLp_add, Pi.add_apply] at hhk ⊢; linarith
  · rw [← hpack, combinedPolyRHS_dotProduct_pack] at hbound
    rw [rcCounterpartLHS_def, rcPenalty_def]; linarith

/-- Corollary of `robust_combined_iff_exists_rcDualVars` under nonempty intersection of all four
individual relative interiors (`intrinsicInterior`). -/
theorem robust_combined_iff_exists_rcDualVars_of_iInter_ri (hρ : 0 ≤ ρ)
    (hri : (intrinsicInterior ℝ (zEllipsoid H_idx K_idx ρ) ∩
      intrinsicInterior ℝ (zPolyBox dBar D dL dU) ∩
      intrinsicInterior ℝ (zPolyPeriod dBar D dHL dHU) ∩
      intrinsicInterior ℝ (zPolyBudget dBar D Γ)).Nonempty)
    (β p : PathIndex H_idx K_idx R → ℝ) (b : ℝ) :
    (∀ z ∈ combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D,
        (demandPathMatrix β *ᵥ dBar + (demandPathMatrix β * D) *ᵥ WithLp.ofLp z) ⬝ᵥ p ≤ b) ↔
      ∃ dv : RobustCounterpartDual H_idx K_idx,
        RCDualConstraints D β p dv ∧ rcCounterpartLHS ρ dBar dL dU dHL dHU Γ β p dv ≤ b := by
  obtain ⟨z₀, ⟨⟨hzE, hzP1⟩, hzP2⟩, hzP3⟩ := hri
  exact robust_combined_iff_exists_rcDualVars hρ
    ⟨z₀, hzE, ⟨⟨intrinsicInterior_subset hzP1, intrinsicInterior_subset hzP2⟩,
      intrinsicInterior_subset hzP3⟩⟩ β p b
end CounterpartEquivalences

/-- Epigraph elimination equivalence for the robust counterpart: `(p, dv, t)` is epigraph-feasible
and minimizes `t` iff `(p, dv)` is feasible, minimizes `rcObjective`, and `t = rcObjective`. -/
theorem rcEpigraph_feasible_and_isMinOn_iff (Z_ref : ℝ) (f_ref β : PathIndex H_idx K_idx R → ℝ)
    (ρ : ℝ) (dBar dL dU : H_idx × K_idx → ℝ) (dHL dHU : H_idx → ℝ) (Γ : ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ)
    (p : PathIndex H_idx K_idx R → ℝ) (dv : RobustCounterpartDual H_idx K_idx) (t : ℝ) :
    ((ValidPathShares R p ∧ RCDualConstraints D β p dv ∧
        rcCounterpartLHS ρ dBar dL dU dHL dHU Γ β p dv ≤ epigraphRHS Z_ref f_ref β t) ∧
      IsMinOn
        (fun pdt : (PathIndex H_idx K_idx R → ℝ) × RobustCounterpartDual H_idx K_idx × ℝ ↦ pdt.2.2)
        {pdt | ValidPathShares R pdt.1 ∧ RCDualConstraints D β pdt.1 pdt.2.1 ∧
          rcCounterpartLHS ρ dBar dL dU dHL dHU Γ β pdt.1 pdt.2.1 ≤
            epigraphRHS Z_ref f_ref β pdt.2.2} (p, dv, t)) ↔
      (ValidPathShares R p ∧ RCDualConstraints D β p dv ∧
        IsMinOn (fun pd : (PathIndex H_idx K_idx R → ℝ) × RobustCounterpartDual H_idx K_idx ↦
            rcObjective Z_ref f_ref β ρ dBar dL dU dHL dHU Γ pd.1 pd.2)
          {pd | ValidPathShares R pd.1 ∧ RCDualConstraints D β pd.1 pd.2} (p, dv) ∧
        t = rcObjective Z_ref f_ref β ρ dBar dL dU dHL dHU Γ p dv) := by
  simp_rw [rcCounterpartLHS_le_epigraphRHS_iff]
  refine ⟨?_, fun ⟨hp, hdv, hmin, hteq⟩ ↦ hteq.symm ▸ ⟨⟨hp, hdv, le_rfl⟩,
    isMinOn_iff.mpr fun ⟨p', dv', _⟩ ⟨hp', hdv', hle'⟩ ↦
      (isMinOn_iff.mp hmin (p', dv') ⟨hp', hdv'⟩).trans hle'⟩⟩
  rintro ⟨⟨hp, hdv, hle⟩, hmin⟩; set obj := rcObjective Z_ref f_ref β ρ dBar dL dU dHL dHU Γ
  have ht_eq : t = obj p dv :=
    le_antisymm (isMinOn_iff.mp hmin (p, dv, obj p dv) ⟨hp, hdv, le_rfl⟩) hle
  exact ⟨hp, hdv, isMinOn_iff.mpr fun ⟨p', dv'⟩ ⟨hp', hdv'⟩ ↦
    ht_eq ▸ isMinOn_iff.mp hmin (p', dv', obj p' dv') ⟨hp', hdv', le_rfl⟩, ht_eq⟩
end DualConstraintsAndCounterpart

/-- Concrete transit witness demonstrating that replacing nominal demand `dBar` by
`perturbedDemand dBar D z` (`z ≠ 0`) strictly alters `∑ idx, β idx * d idx.1 * p idx`. -/
theorem nominal_vs_perturbed_demand_term_ne_witness :
    let R : Fin 1 → Type := fun _ ↦ Fin 2
    let p : PathIndex (Fin 1) (Fin 1) R → ℝ := uniformPathShares R
    let dBar : Fin 1 × Fin 1 → ℝ := fun _ ↦ 1; let D : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 1
    let β : PathIndex (Fin 1) (Fin 1) R → ℝ := fun _ ↦ 1
    let z : EuclideanSpace ℝ (Fin 1 × Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    ValidPathShares R p ∧ D.PosDef ∧ z ∈ zEllipsoid (Fin 1) (Fin 1) 1 ∧ z ≠ 0 ∧
      (∑ idx : PathIndex (Fin 1) (Fin 1) R, β idx * perturbedDemand dBar D z idx.1 * p idx) ≠
        ∑ idx : PathIndex (Fin 1) (Fin 1) R, β idx * dBar idx.1 * p idx := by
  extract_lets R p dBar D β z
  have hp : ValidPathShares R p := validPathShares_uniformPathShares fun _ ↦ inferInstance
  refine ⟨hp, Matrix.PosDef.one, ?_, ?_, ?_⟩
  · rw [mem_zEllipsoid_iff, PiLp.norm_eq_of_L2]; simp [z]
  · intro h0
    have h1 : z (0, 0) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1 × Fin 1) ↦ v (0, 0)) h0
    norm_num [z] at h1
  · rw [← dotProduct_demandPathMatrix_mulVec β (perturbedDemand dBar D z) p,
      ← dotProduct_demandPathMatrix_mulVec β dBar p,
      ← WithLp.ofLp_toLp 2 (perturbedDemand dBar D z), ← WithLp.ofLp_toLp 2 dBar,
      ← inner_toLp_transpose_mulVec (demandPathMatrix β) p,
      ← inner_toLp_transpose_mulVec (demandPathMatrix β) p,
      const_beta_transpose_mulVec_of_validPathShares hp 1, PiLp.inner_apply, PiLp.inner_apply]
    simp [D, dBar, z]

/-! ### 2. Worst-case demand subproblem and zero-radius nominal reduction -/

section WorstCaseAndNominal

/-- Worst-case simulation flow `flowOfShares (perturbedDemand dBar D zStar) p` conserves the
worst-case OD demand at every `(h, k)` for valid path shares `p`. -/
theorem sum_flowOfShares_perturbedDemand_eq {H_idx K_idx : Type*} [Fintype H_idx] [Fintype K_idx]
    {R : K_idx → Type*} [∀ k, Fintype (R k)] {p : PathIndex H_idx K_idx R → ℝ}
    (hp : ValidPathShares R p) (dBar : H_idx × K_idx → ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ)
    (zStar : EuclideanSpace ℝ (H_idx × K_idx)) (h : H_idx) (k : K_idx) :
    ∑ r : R k, flowOfShares (perturbedDemand dBar D zStar) p ⟨(h, k), r⟩ =
      perturbedDemand dBar D zStar (h, k) :=
  sum_flowOfShares_eq_demand hp (perturbedDemand dBar D zStar) h k

/-- At zero ellipsoidal radius `ρ = 0`, when `0` satisfies the three polyhedral demand bounds,
`combinedUncertaintySet` collapses to `{0}`. -/
theorem combinedUncertaintySet_zero_eq_singleton {H_idx K_idx : Type*}
    [Fintype H_idx] [DecidableEq H_idx] [Fintype K_idx]
    {dBar dL dU : H_idx × K_idx → ℝ} {dHL dHU : H_idx → ℝ} {Γ : ℝ}
    {D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ}
    (h0 : (0 : EuclideanSpace ℝ (H_idx × K_idx)) ∈
      zPolyBox dBar D dL dU ∩ zPolyPeriod dBar D dHL dHU ∩ zPolyBudget dBar D Γ) :
    combinedUncertaintySet 0 dBar dL dU dHL dHU Γ D = {0} := by
  ext z; rw [mem_combinedUncertaintySet_iff, zEllipsoid_zero, Set.mem_singleton_iff]
  rcases h0 with ⟨⟨hB, hP⟩, hBud⟩
  exact ⟨fun hz ↦ hz.1, fun hz ↦ by subst hz; exact ⟨rfl, hB, hP, hBud⟩⟩

variable {H_idx K_idx : Type*} [Fintype H_idx] [DecidableEq H_idx]
  [Fintype K_idx] [DecidableEq K_idx] {R : K_idx → Type*} [∀ k, Fintype (R k)]
  {dBar dL dU : H_idx × K_idx → ℝ} {dHL dHU : H_idx → ℝ} {Γ : ℝ}
  {D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ}

/-- Whenever `combinedUncertaintySet` is nonempty, the worst-case demand objective
`z ↦ ((demandPathMatrix β * D) *ᵥ z) ⬝ᵥ p` attains its maximum on `combinedUncertaintySet`. -/
theorem exists_isMaxOn_worstCaseDemand {ρ : ℝ}
    (hne : (combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D).Nonempty)
    (β p : PathIndex H_idx K_idx R → ℝ) :
    ∃ zStar ∈ combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D,
      IsMaxOn (fun z : EuclideanSpace ℝ (H_idx × K_idx) ↦
          ((demandPathMatrix β * D) *ᵥ WithLp.ofLp z) ⬝ᵥ p)
        (combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D) zStar :=
  (isCompact_combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D).exists_isMaxOn hne
    (continuous_finsetSum Finset.univ fun _ _ ↦ (continuous_finsetSum Finset.univ fun hk _ ↦
      continuous_const.mul (PiLp.continuous_apply 2 _ hk)).mul continuous_const).continuousOn

/-- Under `0 ≤ ρ` and mixed Slater, for any maximizer `zStar` of the worst-case demand subproblem,
the dual values `rcObjective ... p dv` over `{dv | RCDualConstraints D β p dv}` have least element
`linearizedShareTime Z_ref f_ref β (perturbedDemand dBar D zStar) p`. -/
theorem isLeast_rcObjective_worstCase {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hslater : (intrinsicInterior ℝ (zEllipsoid H_idx K_idx ρ) ∩
      (zPolyBox dBar D dL dU ∩ zPolyPeriod dBar D dHL dHU ∩ zPolyBudget dBar D Γ)).Nonempty)
    (Z_ref : ℝ) (f_ref β p : PathIndex H_idx K_idx R → ℝ) {zStar : EuclideanSpace ℝ (H_idx × K_idx)}
    (hzStar_mem : zStar ∈ combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D)
    (hzStar_max : IsMaxOn (fun z : EuclideanSpace ℝ (H_idx × K_idx) ↦
        ((demandPathMatrix β * D) *ᵥ WithLp.ofLp z) ⬝ᵥ p)
      (combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D) zStar) :
    IsLeast (rcObjective Z_ref f_ref β ρ dBar dL dU dHL dHU Γ p ''
        {dv : RobustCounterpartDual H_idx K_idx | RCDualConstraints D β p dv})
      (linearizedShareTime Z_ref f_ref β (perturbedDemand dBar D zStar) p) := by
  set tStar := linearizedShareTime Z_ref f_ref β (perturbedDemand dBar D zStar) p
  have hlower : ∀ dv : RobustCounterpartDual H_idx K_idx, RCDualConstraints D β p dv →
      tStar ≤ rcObjective Z_ref f_ref β ρ dBar dL dU dHL dHU Γ p dv := fun dv hdv ↦ by
    have hrob := robust_combined_of_rcDualConstraints hρ hdv
      ((rcCounterpartLHS_le_epigraphRHS_iff Z_ref f_ref β ρ dBar dL dU dHL dHU Γ p dv
        (rcObjective Z_ref f_ref β ρ dBar dL dU dHL dHU Γ p dv)).mpr le_rfl) zStar hzStar_mem
    rwa [← demandPathMatrix_mulVec_perturbedDemand, ← linearizedShareTime_le_iff_dotProduct_le]
      at hrob
  have hprimal : ∀ z ∈ combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D,
      (demandPathMatrix β *ᵥ dBar + (demandPathMatrix β * D) *ᵥ WithLp.ofLp z) ⬝ᵥ p ≤
        epigraphRHS Z_ref f_ref β tStar := fun z hz ↦ by
    rw [← demandPathMatrix_mulVec_perturbedDemand, ← linearizedShareTime_le_iff_dotProduct_le]
    dsimp only [tStar]
    rw [linearizedShareTime_perturbedDemand, linearizedShareTime_perturbedDemand]
    linarith [isMaxOn_iff.mp hzStar_max z hz]
  obtain ⟨dv, hdv, hle⟩ :=
    (robust_combined_iff_exists_rcDualVars hρ hslater β p (epigraphRHS Z_ref f_ref β tStar)).mp
      hprimal
  rw [rcCounterpartLHS_le_epigraphRHS_iff] at hle
  exact ⟨⟨dv, hdv, le_antisymm hle (hlower dv hdv)⟩,
    by rintro _ ⟨dv', hdv', rfl⟩; exact hlower dv' hdv'⟩

/-- Exact primal–dual saddle value characterization: under `0 ≤ ρ` and mixed Slater, `val` is the
least value of `rcObjective` over `{dv | RCDualConstraints D β p dv}` iff
`val = linearizedShareTime Z_ref f_ref β (perturbedDemand dBar D zStar) p`. -/
theorem isLeast_rcObjective_iff_eq_worstCase {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hslater : (intrinsicInterior ℝ (zEllipsoid H_idx K_idx ρ) ∩
      (zPolyBox dBar D dL dU ∩ zPolyPeriod dBar D dHL dHU ∩ zPolyBudget dBar D Γ)).Nonempty)
    (Z_ref : ℝ) (f_ref β p : PathIndex H_idx K_idx R → ℝ) {zStar : EuclideanSpace ℝ (H_idx × K_idx)}
    (hzStar_mem : zStar ∈ combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D)
    (hzStar_max : IsMaxOn (fun z : EuclideanSpace ℝ (H_idx × K_idx) ↦
        ((demandPathMatrix β * D) *ᵥ WithLp.ofLp z) ⬝ᵥ p)
      (combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D) zStar) (val : ℝ) :
    IsLeast (rcObjective Z_ref f_ref β ρ dBar dL dU dHL dHU Γ p ''
        {dv : RobustCounterpartDual H_idx K_idx | RCDualConstraints D β p dv}) val ↔
      val = linearizedShareTime Z_ref f_ref β (perturbedDemand dBar D zStar) p := by
  have hleast := isLeast_rcObjective_worstCase hρ hslater Z_ref f_ref β p hzStar_mem hzStar_max
  exact ⟨fun h ↦ h.unique hleast, fun h ↦ h ▸ hleast⟩

/-- Dual minimizer characterization at fixed `p`: under `0 ≤ ρ` and mixed Slater, a dual feasible
`dv` minimizes `rcObjective` iff its value equals the worst-case `linearizedShareTime`. -/
theorem isMinOn_rcObjective_iff_eq_worstCase {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hslater : (intrinsicInterior ℝ (zEllipsoid H_idx K_idx ρ) ∩
      (zPolyBox dBar D dL dU ∩ zPolyPeriod dBar D dHL dHU ∩ zPolyBudget dBar D Γ)).Nonempty)
    (Z_ref : ℝ) (f_ref β p : PathIndex H_idx K_idx R → ℝ) {zStar : EuclideanSpace ℝ (H_idx × K_idx)}
    (hzStar_mem : zStar ∈ combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D)
    (hzStar_max : IsMaxOn (fun z : EuclideanSpace ℝ (H_idx × K_idx) ↦
        ((demandPathMatrix β * D) *ᵥ WithLp.ofLp z) ⬝ᵥ p)
      (combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D) zStar)
    {dv : RobustCounterpartDual H_idx K_idx} (hdv : RCDualConstraints D β p dv) :
    IsMinOn (rcObjective Z_ref f_ref β ρ dBar dL dU dHL dHU Γ p)
        {dv' : RobustCounterpartDual H_idx K_idx | RCDualConstraints D β p dv'} dv ↔
      rcObjective Z_ref f_ref β ρ dBar dL dU dHL dHU Γ p dv =
        linearizedShareTime Z_ref f_ref β (perturbedDemand dBar D zStar) p := by
  obtain ⟨⟨dv₀, hdv₀, hdv₀_eq⟩, hlb⟩ :=
    isLeast_rcObjective_worstCase hρ hslater Z_ref f_ref β p hzStar_mem hzStar_max
  exact ⟨fun hmin ↦ le_antisymm (hdv₀_eq ▸ isMinOn_iff.mp hmin dv₀ hdv₀) (hlb ⟨dv, hdv, rfl⟩),
    fun heq ↦ isMinOn_iff.mpr fun dv' hdv' ↦ heq ▸ hlb ⟨dv', hdv', rfl⟩⟩

/-- Nominal `ρ = 0` dual-value reduction: when `0` satisfies the polyhedral demand bounds, the least
value of `rcObjective` over `{dv | RCDualConstraints D β p dv}` equals
`linearizedShareTime Z_ref f_ref β dBar p`. -/
theorem isLeast_rcObjective_zero_iff
    (h0 : (0 : EuclideanSpace ℝ (H_idx × K_idx)) ∈
      zPolyBox dBar D dL dU ∩ zPolyPeriod dBar D dHL dHU ∩ zPolyBudget dBar D Γ)
    (Z_ref : ℝ) (f_ref β p : PathIndex H_idx K_idx R → ℝ) (val : ℝ) :
    IsLeast (rcObjective Z_ref f_ref β 0 dBar dL dU dHL dHU Γ p ''
        {dv : RobustCounterpartDual H_idx K_idx | RCDualConstraints D β p dv}) val ↔
      val = linearizedShareTime Z_ref f_ref β dBar p := by
  have hslater : (intrinsicInterior ℝ (zEllipsoid H_idx K_idx 0) ∩
      (zPolyBox dBar D dL dU ∩ zPolyPeriod dBar D dHL dHU ∩ zPolyBudget dBar D Γ)).Nonempty := by
    rw [zEllipsoid_zero, intrinsicInterior_singleton]; exact ⟨0, Set.mem_singleton 0, h0⟩
  have hz0_mem : (0 : EuclideanSpace ℝ (H_idx × K_idx)) ∈
      combinedUncertaintySet 0 dBar dL dU dHL dHU Γ D := by
    rw [combinedUncertaintySet_zero_eq_singleton h0]; exact Set.mem_singleton 0
  have hz0_max : IsMaxOn (fun z : EuclideanSpace ℝ (H_idx × K_idx) ↦
        ((demandPathMatrix β * D) *ᵥ WithLp.ofLp z) ⬝ᵥ p)
      (combinedUncertaintySet 0 dBar dL dU dHL dHU Γ D) 0 := by
    rw [combinedUncertaintySet_zero_eq_singleton h0, isMaxOn_iff]
    intro z hz; rw [Set.mem_singleton_iff.mp hz]
  simpa using isLeast_rcObjective_iff_eq_worstCase le_rfl hslater Z_ref f_ref β p hz0_mem hz0_max
    val

/-- Nominal `ρ = 0` minimizer equivalence between joint `(p, dv)` minimizers of `rcObjective` and
valid path-share minimizers of the nominal LP `linearizedShareTime Z_ref f_ref β dBar`. -/
theorem rcObjective_zero_feasible_and_isMinOn_iff_nominal
    (h0 : (0 : EuclideanSpace ℝ (H_idx × K_idx)) ∈
      zPolyBox dBar D dL dU ∩ zPolyPeriod dBar D dHL dHU ∩ zPolyBudget dBar D Γ)
    (Z_ref : ℝ) (f_ref β p : PathIndex H_idx K_idx R → ℝ) :
    (∃ dv : RobustCounterpartDual H_idx K_idx, ValidPathShares R p ∧ RCDualConstraints D β p dv ∧
        IsMinOn (fun pd : (PathIndex H_idx K_idx R → ℝ) × RobustCounterpartDual H_idx K_idx ↦
            rcObjective Z_ref f_ref β 0 dBar dL dU dHL dHU Γ pd.1 pd.2)
          {pd | ValidPathShares R pd.1 ∧ RCDualConstraints D β pd.1 pd.2} (p, dv)) ↔
      (ValidPathShares R p ∧
        IsMinOn (linearizedShareTime Z_ref f_ref β dBar) {q | ValidPathShares R q} p) := by
  have heval : ∀ q : PathIndex H_idx K_idx R → ℝ,
      rcObjective Z_ref f_ref β 0 dBar dL dU dHL dHU Γ q (ellipsoidalOnlyDual D β q) =
        linearizedShareTime Z_ref f_ref β dBar q := fun q ↦ by simp [rcObjective_def]
  have hlb : ∀ (q : PathIndex H_idx K_idx R → ℝ) (dv' : RobustCounterpartDual H_idx K_idx),
      RCDualConstraints D β q dv' → linearizedShareTime Z_ref f_ref β dBar q ≤
        rcObjective Z_ref f_ref β 0 dBar dL dU dHL dHU Γ q dv' := fun q dv' hdv' ↦
    ((isLeast_rcObjective_zero_iff h0 Z_ref f_ref β q
      (linearizedShareTime Z_ref f_ref β dBar q)).mpr rfl).2 ⟨dv', hdv', rfl⟩
  refine ⟨fun ⟨dv, hp, hdv, hmin⟩ ↦ ⟨hp, isMinOn_iff.mpr fun q hq ↦ (hlb p dv hdv).trans
    ((isMinOn_iff.mp hmin (q, ellipsoidalOnlyDual D β q)
      ⟨hq, rcDualConstraints_ellipsoidalOnlyDual D β q⟩).trans_eq (heval q))⟩,
    fun ⟨hp, hmin⟩ ↦ ⟨ellipsoidalOnlyDual D β p, hp,
      rcDualConstraints_ellipsoidalOnlyDual D β p,
      isMinOn_iff.mpr fun ⟨q, dv'⟩ ⟨hq, hdv'⟩ ↦ ?_⟩⟩
  rw [heval p]; exact (isMinOn_iff.mp hmin q hq).trans (hlb q dv' hdv')
end WorstCaseAndNominal

/-! ### 3. Stochastic incident duration extension -/

section IncidentDurationUncertainty
section ExpectationDefs
variable {Ω H_idx K_idx : Type*} [Fintype Ω] {R : K_idx → Type*}

/-- Expected reference system travel time `Z(f̃; Ω) = ∑_{ξ ∈ Ω} P(ξ) Z(f̃; ξ)`. -/
noncomputable def expectedRefCost (prob : Ω → ℝ) (Z_scen : Ω → ℝ) : ℝ := ∑ ξ : Ω, prob ξ * Z_scen ξ

theorem expectedRefCost_def (prob : Ω → ℝ) (Z_scen : Ω → ℝ) :
    expectedRefCost prob Z_scen = ∑ ξ : Ω, prob ξ * Z_scen ξ := by rfl

/-- Expected marginal path travel time `β_{hkr}(f̃; Ω) = ∑_{ξ ∈ Ω} P(ξ) β_{hkr}(f̃; ξ)`. -/
noncomputable def expectedMarginalTime (prob : Ω → ℝ)
    (β_scen : Ω → PathIndex H_idx K_idx R → ℝ) (idx : PathIndex H_idx K_idx R) : ℝ :=
  ∑ ξ : Ω, prob ξ * β_scen ξ idx

theorem expectedMarginalTime_def (prob : Ω → ℝ) (β_scen : Ω → PathIndex H_idx K_idx R → ℝ) :
    expectedMarginalTime prob β_scen = fun idx ↦ ∑ ξ : Ω, prob ξ * β_scen ξ idx := by rfl

@[simp, grind =] theorem expectedMarginalTime_apply (prob : Ω → ℝ)
    (β_scen : Ω → PathIndex H_idx K_idx R → ℝ) (idx : PathIndex H_idx K_idx R) :
    expectedMarginalTime prob β_scen idx = ∑ ξ : Ω, prob ξ * β_scen ξ idx := by rfl
end ExpectationDefs

section ExpectationTheorems
variable {Ω H_idx K_idx : Type*} [Fintype Ω] [Fintype H_idx] [Fintype K_idx]
  {R : K_idx → Type*} [∀ k, Fintype (R k)]

/-- Scenario-weighted sum of `linearizedShareTime` equals `linearizedShareTime` evaluated at
`expectedRefCost` and `expectedMarginalTime`. -/
theorem expected_linearizedShareTime_eq (prob : Ω → ℝ) (Z_scen : Ω → ℝ)
    (f_ref : PathIndex H_idx K_idx R → ℝ) (β_scen : Ω → PathIndex H_idx K_idx R → ℝ)
    (d : H_idx × K_idx → ℝ) (p : PathIndex H_idx K_idx R → ℝ) :
    (∑ ξ : Ω, prob ξ * linearizedShareTime (Z_scen ξ) f_ref (β_scen ξ) d p) =
      linearizedShareTime (expectedRefCost prob Z_scen) f_ref
        (expectedMarginalTime prob β_scen) d p := by
  simp_rw [linearizedShareTime_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [← expectedRefCost_def]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  simp_rw [← mul_assoc]; rw [← Finset.sum_mul, expectedMarginalTime_apply]

/-- Adding `rcPenalty` to the scenario-weighted `linearizedShareTime` sum recovers `rcObjective` at
`expectedRefCost` and `expectedMarginalTime`. -/
theorem expected_linearizedShareTime_add_rcPenalty_eq [DecidableEq H_idx]
    (prob : Ω → ℝ) (Z_scen : Ω → ℝ) (f_ref : PathIndex H_idx K_idx R → ℝ)
    (β_scen : Ω → PathIndex H_idx K_idx R → ℝ) (ρ : ℝ) (dBar dL dU : H_idx × K_idx → ℝ)
    (dHL dHU : H_idx → ℝ) (Γ : ℝ) (p : PathIndex H_idx K_idx R → ℝ)
    (dv : RobustCounterpartDual H_idx K_idx) :
    (∑ ξ : Ω, prob ξ * linearizedShareTime (Z_scen ξ) f_ref (β_scen ξ) dBar p) +
        rcPenalty ρ dBar dL dU dHL dHU Γ dv =
      rcObjective (expectedRefCost prob Z_scen) f_ref (expectedMarginalTime prob β_scen)
        ρ dBar dL dU dHL dHU Γ p dv := by
  rw [expected_linearizedShareTime_eq, rcObjective_def (dv := dv)]

/-- When scenario probabilities sum to `1`, the expected `rcObjective` across `ξ : Ω` equals
`rcObjective` evaluated at `expectedRefCost` and `expectedMarginalTime`. -/
theorem expected_rcObjective_eq [DecidableEq H_idx] {prob : Ω → ℝ} (hprob : ∑ ξ : Ω, prob ξ = 1)
    (Z_scen : Ω → ℝ) (f_ref : PathIndex H_idx K_idx R → ℝ)
    (β_scen : Ω → PathIndex H_idx K_idx R → ℝ) (ρ : ℝ) (dBar dL dU : H_idx × K_idx → ℝ)
    (dHL dHU : H_idx → ℝ) (Γ : ℝ) (p : PathIndex H_idx K_idx R → ℝ)
    (dv : RobustCounterpartDual H_idx K_idx) :
    (∑ ξ : Ω, prob ξ * rcObjective (Z_scen ξ) f_ref (β_scen ξ) ρ dBar dL dU dHL dHU Γ p dv) =
      rcObjective (expectedRefCost prob Z_scen) f_ref (expectedMarginalTime prob β_scen)
        ρ dBar dL dU dHL dHU Γ p dv := by
  simp_rw [rcObjective_def (dv := dv), mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    hprob, one_mul]
  exact expected_linearizedShareTime_eq prob Z_scen f_ref β_scen dBar p ▸ rfl

/-- Exact SOCP robust counterpart for the stochastic-duration expected objective over
`combinedUncertaintySet` under `0 ≤ ρ` and mixed Slater. -/
theorem stochastic_robust_combined_iff_exists_rcDualVars [DecidableEq H_idx] [DecidableEq K_idx]
    {ρ : ℝ} (hρ : 0 ≤ ρ) {dBar dL dU : H_idx × K_idx → ℝ} {dHL dHU : H_idx → ℝ} {Γ : ℝ}
    {D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ}
    (hslater : (intrinsicInterior ℝ (zEllipsoid H_idx K_idx ρ) ∩
      (zPolyBox dBar D dL dU ∩ zPolyPeriod dBar D dHL dHU ∩ zPolyBudget dBar D Γ)).Nonempty)
    (prob : Ω → ℝ) (Z_scen : Ω → ℝ) (f_ref : PathIndex H_idx K_idx R → ℝ)
    (β_scen : Ω → PathIndex H_idx K_idx R → ℝ) (p : PathIndex H_idx K_idx R → ℝ) (t : ℝ) :
    (∀ z ∈ combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D,
        ∑ ξ : Ω, prob ξ * linearizedShareTime (Z_scen ξ) f_ref (β_scen ξ)
          (perturbedDemand dBar D z) p ≤ t) ↔
      ∃ dv : RobustCounterpartDual H_idx K_idx,
        RCDualConstraints D (expectedMarginalTime prob β_scen) p dv ∧
          rcObjective (expectedRefCost prob Z_scen) f_ref (expectedMarginalTime prob β_scen)
            ρ dBar dL dU dHL dHU Γ p dv ≤ t := by
  simp_rw [expected_linearizedShareTime_eq, linearizedShareTime_le_iff_dotProduct_le,
    demandPathMatrix_mulVec_perturbedDemand]
  rw [robust_combined_iff_exists_rcDualVars hρ hslater]
  simp_rw [rcCounterpartLHS_le_epigraphRHS_iff]
end ExpectationTheorems

/-- Concrete transit witness demonstrating that `RCDualConstraints D β p dv` depends nontrivially on
the marginal travel-time vector `β` through `(demandPathMatrix β * D)ᵀ *ᵥ p`. -/
theorem rcDualConstraints_depends_on_beta_witness :
    let R : Fin 1 → Type := fun _ ↦ Fin 2; let D : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 1
    let p : PathIndex (Fin 1) (Fin 1) R → ℝ := uniformPathShares R
    let β₁ : PathIndex (Fin 1) (Fin 1) R → ℝ := fun _ ↦ 1
    let β₂ : PathIndex (Fin 1) (Fin 1) R → ℝ := fun _ ↦ 2
    let dv : RobustCounterpartDual (Fin 1) (Fin 1) := ellipsoidalOnlyDual D β₁ p
    ValidPathShares R p ∧ D.PosDef ∧ β₁ ≠ β₂ ∧
      RCDualConstraints D β₁ p dv ∧ ¬ RCDualConstraints D β₂ p dv := by
  extract_lets R D p β₁ β₂ dv
  have hp : ValidPathShares R p := validPathShares_uniformPathShares fun _ ↦ inferInstance
  refine ⟨hp, Matrix.PosDef.one, ?_, rcDualConstraints_ellipsoidalOnlyDual D β₁ p, ?_⟩
  · intro h12; have hval := congrFun h12 ⟨(0, 0), 0⟩; norm_num [β₁, β₂] at hval
  · intro hc; have h00 := congrFun hc.2.2.2.2.2.1 (0, 0)
    simp only [dv, ellipsoidalOnlyDual, add_zero, WithLp.ofLp_toLp, D, Matrix.mul_one] at h00
    rw [const_beta_transpose_mulVec_of_validPathShares hp 1,
      const_beta_transpose_mulVec_of_validPathShares hp 2] at h00
    norm_num at h00
end IncidentDurationUncertainty
end Papers.arxiv_2201_01437
