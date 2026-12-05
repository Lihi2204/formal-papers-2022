/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Title: Singularly Perturbed Averaging with Application to Bio-Inspired 3D Source Seeking
   Creators: Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   Source: arXiv:2203.16808 (v1, 2022-03-31), https://arxiv.org/abs/2203.16808
   Copyright: Copyright (c) 2022 Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work.
-/

public import PaperLib.Dynamics.RigidBody.FrameMotion
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2203_16808.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Bio-Inspired 3D Source-Seeking Setup and Reduced Averaged GUAS (`arXiv:2203.16808v1`)

Section III setup, rotating-frame reduction, signal-field assumptions, and set-target LaSalle
global uniform asymptotic stability of the reduced averaged 3D source-seeking dynamics for
Abdelgalil, Eldesoukey, and Taha, *Singularly Perturbed Averaging with Application to Bio-Inspired
3D Source Seeking* (`arXiv:2203.16808v1`, `3d_source_seeking.tex`).

## Main declarations

* `Papers.arxiv_2203_16808.sourcePhaseManifold`, `Papers.arxiv_2203_16808.sourceTargetSet`,
  `Papers.arxiv_2203_16808.isClosed_sourcePhaseManifold`,
  `Papers.arxiv_2203_16808.isCompact_sourceTargetSet`,
  `Papers.arxiv_2203_16808.nonempty_sourceTargetSet`,
  `Papers.arxiv_2203_16808.sourceTargetSet_subset_sourcePhaseManifold`.
* `Papers.arxiv_2203_16808.basisVec1`, `Papers.arxiv_2203_16808.basisVec2`,
  `Papers.arxiv_2203_16808.basisVec3`, `Papers.arxiv_2203_16808.sensorPos`,
  `Papers.arxiv_2203_16808.filterA`,
  `Papers.arxiv_2203_16808.filterB`, `Papers.arxiv_2203_16808.filterC`,
  `Papers.arxiv_2203_16808.sourcePhi0`, `Papers.arxiv_2203_16808.isHurwitzStable_filterA`.
* `Papers.arxiv_2203_16808.IsSourceSeekingClosedLoopSolOn`, `Papers.arxiv_2203_16808.rollRot`,
  `Papers.arxiv_2203_16808.sourceRotSensorPos`,
  `Papers.arxiv_2203_16808.sourceRotAngVel`,
  `Papers.arxiv_2203_16808.IsSourceSeekingRotFrameSolOn`,
  `Papers.arxiv_2203_16808.isSourceSeekingClosedLoopSolOn_iff_rotFrame`,
  `Papers.arxiv_2203_16808.mem_thickening_sourceTargetSet_mul_rollRot_iff`,
  `Papers.arxiv_2203_16808.mem_specialOrthogonalGroup_of_hasDerivWithinAt`.
* `Papers.arxiv_2203_16808.IsSourceSeekingSignal`,
  `Papers.arxiv_2203_16808.IsSourceSeekingSignal.pos_sub_of_ne`,
  `Papers.arxiv_2203_16808.isSourceSeekingSignal_quadratic`.
* `Papers.arxiv_2203_16808.sourceAvgAngVel`, `Papers.arxiv_2203_16808.sourceAvgField`,
  `Papers.arxiv_2203_16808.sourceTargetSet_isAutGUASOn_sourceAvgField`,
  `Papers.arxiv_2203_16808.not_isAutGUASOn_convex_paraboloid_witness`.

## Source correspondence

- `3d_source_seeking.tex` (`arXiv:2203.16808v1`, Section III):
  - , : `Papers.arxiv_2203_16808.sourcePhaseManifold`,
    `Papers.arxiv_2203_16808.sourceTargetSet`,
    `Papers.arxiv_2203_16808.basisVec1`, `Papers.arxiv_2203_16808.basisVec2`,
    `Papers.arxiv_2203_16808.basisVec3`, `Papers.arxiv_2203_16808.sensorPos`,
    `Papers.arxiv_2203_16808.mem_specialOrthogonalGroup_of_hasDerivWithinAt`.
  - `\thlabel{asmp:B}`: `Papers.arxiv_2203_16808.IsSourceSeekingSignal`,
    `Papers.arxiv_2203_16808.IsSourceSeekingSignal.pos_sub_of_ne`,
    `Papers.arxiv_2203_16808.isSourceSeekingSignal_quadratic`,
    `Papers.arxiv_2203_16808.not_isAutGUASOn_convex_paraboloid_witness`.
  - , , ,
    : `Papers.arxiv_2203_16808.filterA`,
    `Papers.arxiv_2203_16808.filterB`, `Papers.arxiv_2203_16808.filterC`,
    `Papers.arxiv_2203_16808.sourcePhi0`,
    `Papers.arxiv_2203_16808.isHurwitzStable_filterA`,
    `Papers.arxiv_2203_16808.IsSourceSeekingClosedLoopSolOn`.
  - , , :
    `Papers.arxiv_2203_16808.rollRot`, `Papers.arxiv_2203_16808.sourceRotSensorPos`,
    `Papers.arxiv_2203_16808.sourceRotAngVel`,
    `Papers.arxiv_2203_16808.IsSourceSeekingRotFrameSolOn`,
    `Papers.arxiv_2203_16808.isSourceSeekingClosedLoopSolOn_iff_rotFrame`,
    `Papers.arxiv_2203_16808.mem_thickening_sourceTargetSet_mul_rollRot_iff`.
  - , , ,
    : `Papers.arxiv_2203_16808.sourceAvgAngVel`,
    `Papers.arxiv_2203_16808.sourceAvgAngVel_cross_basisVec1`,
    `Papers.arxiv_2203_16808.sourceAvgField`,
    `Papers.arxiv_2203_16808.sourceTargetSet_isAutGUASOn_sourceAvgField`.

## Formalization Notes

1. In `\thlabel{asmp:B}` (`arXiv:2203.16808v1`), $c \in \mathcal{C}^3(\mathbb{R}^3; \mathbb{R})$
   is stated to be radially unbounded with unique critical point $\mathbf{p}^*$ and
   $c(\mathbf{p}^*) - c(\mathbf{p}) \le \kappa \|\nabla c(\mathbf{p})\|^2$ ($\mathbb{R}^n$ written
   for $\mathbb{R}^3$). Unoriented radial unboundedness $|c(\mathbf{p})| \to \infty$ with
   $c(\mathbf{p}^*) - c(\mathbf{p}) \le \kappa \|\nabla c(\mathbf{p})\|^2$ holds for convex
   paraboloids such as $c(\mathbf{p}) = \|\mathbf{p}\|^2$ ($\mathbf{p}^* = 0$), along which
   $(\bar{\mathbf{p}}(t), \bar{\mathbf{Q}}(t)) = (e^{2t}\mathbf{e}_1, I)$ diverges
   (`Papers.arxiv_2203_16808.not_isAutGUASOn_convex_paraboloid_witness`).
   `Papers.arxiv_2203_16808.IsSourceSeekingSignal` specifies
   $c(\mathbf{p}^*) - c(\mathbf{p}) \to +\infty$ matching $V_c(\mathbf{p}) = c(\mathbf{p}^*) -
   c(\mathbf{p})$.
2. In  (`arXiv:2203.16808v1`), under the standard hat-map convention
   $\widehat{\mathbf{u}}\mathbf{v} = \mathbf{u} \times \mathbf{v}$, matching
   $\dot{\bar{\mathbf{q}}}_1 = \frac{1}{4}(\bar{\mathbf{q}}_2 \bar{\mathbf{q}}_2^\top +
   \bar{\mathbf{q}}_3 \bar{\mathbf{q}}_3^\top)\nabla c(\bar{\mathbf{p}})$ and
    corresponds to $\bar{\bm{\Lambda}}(\mathbf{p}, \mathbf{Q}) =
   \frac{1}{4}\mathbf{e}_1 \times (\mathbf{Q}^\top \nabla c(\mathbf{p})) =
   -\frac{1}{4}((\mathbf{Q}^\top \nabla c(\mathbf{p})) \times \mathbf{e}_1)$
   (`Papers.arxiv_2203_16808.sourceAvgAngVel`).
-/

@[expose] public section

open Filter Function InnerProductSpace Matrix Metric Set Topology
open scoped Gradient Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2203_16808

open ODE

/-! ### 1. Canonical 3D Rigid-Body and Narrow Band-Pass Filter Carriers -/

section CarriersAndFilter

/-- Embedded 3D rigid-body configuration space `ℝ³ × SO(3)`. -/
def sourcePhaseManifold : Set (EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ) :=
  Set.univ ×ˢ (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ))
theorem sourcePhaseManifold_def : sourcePhaseManifold =
    Set.univ ×ˢ (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) := rfl
@[simp, grind =] theorem mem_sourcePhaseManifold_iff
    {x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ} :
    x ∈ sourcePhaseManifold ↔ x.2 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  simp [sourcePhaseManifold_def]

/-- Compact source-seeking target set `{p_star} × SO(3)`. -/
def sourceTargetSet (p_star : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ) :=
  ({p_star} : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ
    (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ))
theorem sourceTargetSet_def (p_star : EuclideanSpace ℝ (Fin 3)) :
    sourceTargetSet p_star = ({p_star} : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) := rfl
@[simp, grind =] theorem mem_sourceTargetSet_iff {p_star : EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ} :
    x ∈ sourceTargetSet p_star ↔
      x.1 = p_star ∧ x.2 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by simp [sourceTargetSet_def]

private lemma sum_sq_entries_eq_trace_mul_transpose (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ ^ (2 : ℝ)) = (M * Mᵀ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs, sq]

private lemma frobenius_norm_mul_of_mem_orthogonalGroup (A : Matrix (Fin 3) (Fin 3) ℝ)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    ‖A * U‖ = ‖A‖ := by
  have hU1 : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hU
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def,
    sum_sq_entries_eq_trace_mul_transpose, sum_sq_entries_eq_trace_mul_transpose,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ, hU1, Matrix.one_mul]

private lemma frobenius_norm_sub_mul_of_mem_orthogonalGroup (A B : Matrix (Fin 3) (Fin 3) ℝ)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    ‖A * U - B * U‖ = ‖A - B‖ := by
  rw [← Matrix.sub_mul, frobenius_norm_mul_of_mem_orthogonalGroup (A - B) hU]

private lemma isClosed_specialOrthogonalGroup_fin3 :
    IsClosed (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
  have heq : (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) =
      {R | R * Rᵀ = 1 ∧ R.det = 1} := by
    ext R; simp only [SetLike.mem_coe, Matrix.mem_specialOrthogonalGroup_iff,
      Matrix.mem_orthogonalGroup_iff, mem_ofPred_eq]
  rw [heq]
  exact (isClosed_eq (continuous_id.mul continuous_id.matrix_transpose) continuous_const).inter
    (isClosed_eq continuous_id.matrix_det continuous_const)

private lemma isBounded_specialOrthogonalGroup_fin3 :
    Bornology.IsBounded
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖, fun R hR ↦ ?_⟩
  rw [mem_closedBall, dist_zero_right]
  have hnorm : ‖R‖ = ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ := by
    simpa only [Matrix.one_mul] using
      frobenius_norm_mul_of_mem_orthogonalGroup (1 : Matrix (Fin 3) (Fin 3) ℝ) hR.1
  exact hnorm.le

private lemma isCompact_specialOrthogonalGroup_fin3 :
    IsCompact (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_specialOrthogonalGroup_fin3
    isBounded_specialOrthogonalGroup_fin3

/-- `Papers.arxiv_2203_16808.sourcePhaseManifold` is closed in `EuclideanSpace ℝ (Fin 3) × Matrix
(Fin 3) (Fin 3) ℝ`. -/
theorem isClosed_sourcePhaseManifold : IsClosed sourcePhaseManifold :=
  isClosed_univ.prod isClosed_specialOrthogonalGroup_fin3
/-- `Papers.arxiv_2203_16808.sourceTargetSet p_star` is compact for every `p_star`. -/
theorem isCompact_sourceTargetSet (p_star : EuclideanSpace ℝ (Fin 3)) :
    IsCompact (sourceTargetSet p_star) :=
  isCompact_singleton.prod isCompact_specialOrthogonalGroup_fin3
/-- `Papers.arxiv_2203_16808.sourceTargetSet p_star` is nonempty (`(p_star, 1)` belongs to it). -/
theorem nonempty_sourceTargetSet (p_star : EuclideanSpace ℝ (Fin 3)) :
    (sourceTargetSet p_star).Nonempty := ⟨(p_star, 1), mem_singleton p_star, Submonoid.one_mem _⟩
/-- `Papers.arxiv_2203_16808.sourceTargetSet p_star` is contained in
`Papers.arxiv_2203_16808.sourcePhaseManifold`. -/
theorem sourceTargetSet_subset_sourcePhaseManifold (p_star : EuclideanSpace ℝ (Fin 3)) :
    sourceTargetSet p_star ⊆ sourcePhaseManifold := Set.prod_mono (subset_univ _) Subset.rfl

/-- First standard body basis vector `e₁ = ![1, 0, 0]` in `Fin 3 → ℝ`. -/
def basisVec1 : Fin 3 → ℝ := ![1, 0, 0]
theorem basisVec1_def : basisVec1 = ![1, 0, 0] := rfl
/-- Second standard body basis vector `e₂ = ![0, 1, 0]` in `Fin 3 → ℝ`. -/
def basisVec2 : Fin 3 → ℝ := ![0, 1, 0]
theorem basisVec2_def : basisVec2 = ![0, 1, 0] := rfl
/-- Third standard body basis vector `e₃ = ![0, 0, 1]` in `Fin 3 → ℝ`. -/
def basisVec3 : Fin 3 → ℝ := ![0, 0, 1]
theorem basisVec3_def : basisVec3 = ![0, 0, 1] := rfl

/-- Non-collocated sensor position `p_s = p + r • (R *ᵥ e₂)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def sensorPos (r : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) : EuclideanSpace ℝ (Fin 3) :=
  p + r • WithLp.toLp 2 (R *ᵥ basisVec2)
theorem sensorPos_def (r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    sensorPos r p R = p + r • WithLp.toLp 2 (R *ᵥ basisVec2) := rfl
@[simp, grind =] theorem ofLp_sensorPos (r : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) :
    WithLp.ofLp (sensorPos r p R) = WithLp.ofLp p + r • (R *ᵥ basisVec2) := rfl

/-- Narrow band-pass filter state operator `A` on `EuclideanSpace ℝ (Fin 2)` corresponding to
`[[-1, 1], [0, -1]]`. -/
noncomputable def filterA : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
    ((LinearMap.toContinuousLinearMap
      (Matrix.of ![![(-1 : ℝ), 1], ![0, -1]]).mulVecLin).comp
      (EuclideanSpace.equiv (Fin 2) ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ)))
@[simp, grind =] theorem filterA_apply (y : EuclideanSpace ℝ (Fin 2)) :
    filterA y = WithLp.toLp 2 ![-y 0 + y 1, -y 1] := by
  ext i; fin_cases i <;> simp [filterA, dotProduct, Fin.sum_univ_two]
theorem filterA_def (y : EuclideanSpace ℝ (Fin 2)) :
    filterA y = WithLp.toLp 2 ![-y 0 + y 1, -y 1] := filterA_apply y

/-- Narrow band-pass filter input vector `B = [0, 1]ᵀ` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def filterB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
theorem filterB_def : filterB = WithLp.toLp 2 ![0, 1] := rfl

/-- Narrow band-pass filter output functional `C = [-1, 1]` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def filterC : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  -EuclideanSpace.proj 0 + EuclideanSpace.proj 1
theorem filterC_def :
    filterC = (-EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := rfl
@[simp, grind =] theorem filterC_apply (y : EuclideanSpace ℝ (Fin 2)) :
    filterC y = -y 0 + y 1 := rfl

/-- Quasi-steady filter equilibrium manifold `φ₀(p, Q) = c(p) • [1, 1]ᵀ`. -/
noncomputable def sourcePhi0 (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ) : EuclideanSpace ℝ (Fin 2) :=
  c x.1 • WithLp.toLp 2 ![1, 1]
theorem sourcePhi0_def (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ) :
    sourcePhi0 c x = c x.1 • WithLp.toLp 2 ![1, 1] := rfl
/-- `filterA` maps `sourcePhi0 c x` to `-(c x.1 • filterB)`. -/
theorem filterA_sourcePhi0 (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ) :
    filterA (sourcePhi0 c x) = -(c x.1 • filterB) := by
  ext i; fin_cases i <;> simp [filterA_apply, sourcePhi0_def, filterB_def]
/-- Shifted filter identity `filterA (y - sourcePhi0 c x) = filterA y + c x.1 • filterB`. -/
theorem filterA_sub_sourcePhi0 (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    filterA (y - sourcePhi0 c x) = filterA y + c x.1 • filterB := by
  rw [map_sub, filterA_sourcePhi0, sub_neg_eq_add]
/-- `filterC` vanishes identically on `sourcePhi0 c x`. -/
theorem filterC_sourcePhi0 (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ) :
    filterC (sourcePhi0 c x) = 0 := by simp [sourcePhi0_def]
/-- `C^k` regularity of `sourcePhi0 c` from `C^k` regularity of `c`. -/
theorem contDiff_sourcePhi0 {k : WithTop ℕ∞} {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : ContDiff ℝ k c) : ContDiff ℝ k (sourcePhi0 c) :=
  (hc.comp contDiff_fst).smul contDiff_const

/-- The narrow band-pass filter operator `Papers.arxiv_2203_16808.filterA` is Hurwitz stable. -/
theorem isHurwitzStable_filterA : filterA.IsHurwitzStable := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 1], ![0, -1]]
  have hM : M.IsHurwitzStable := by
    refine Matrix.isHurwitzStable_of_weighted_add_offDiagRowSum_neg (d := ![2, 1])
      (fun i ↦ by fin_cases i <;> norm_num) fun i ↦ ?_
    fin_cases i <;> simp [M]
  exact (ContinuousLinearMap.isHurwitzStable_conj_iff (EuclideanSpace.equiv (Fin 2) ℝ).symm
    (LinearMap.toContinuousLinearMap M.mulVecLin)).mpr
    ((Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff M).mpr hM)

end CarriersAndFilter

/-! ### 2. Closed-Loop Kinematics, Roll-Frame Equivalence, and `SO(3)` ODE Invariance -/

section ClosedLoopAndRotatingFrame

private def stdMatEntry (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ if a = i ∧ b = j then 1 else 0
private def matEntryCLM (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  { toLinearMap := Matrix.entryLinearMap ℝ ℝ i j, cont := continuous_id.matrix_elem i j }
private lemma matrix_eq_sum_stdMatEntry (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, M i j • stdMatEntry i j) = M := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [stdMatEntry, Matrix.sum_apply, Fin.sum_univ_three]

private lemma hasDerivWithinAt_matrix_iff {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ} {I : Set ℝ} {t : ℝ} :
    HasDerivWithinAt R R' I t ↔
      ∀ i j : Fin 3, HasDerivWithinAt (fun s ↦ R s i j) (R' i j) I t := by
  refine ⟨fun h i j ↦ (matEntryCLM i j).hasFDerivAt.comp_hasDerivWithinAt t h, fun h ↦ ?_⟩
  have hsum : HasDerivWithinAt (fun s ↦ ∑ i : Fin 3, ∑ j : Fin 3, R s i j • stdMatEntry i j)
      (∑ i : Fin 3, ∑ j : Fin 3, R' i j • stdMatEntry i j) I t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
      (h i j).smul_const (stdMatEntry i j)
  exact (hsum.congr (fun s _ ↦ (matrix_eq_sum_stdMatEntry (R s)).symm)
    (matrix_eq_sum_stdMatEntry (R t)).symm).congr_deriv (matrix_eq_sum_stdMatEntry R')

private lemma hasDerivAt_matrix_iff {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ} :
    HasDerivAt R R' t ↔ ∀ i j : Fin 3, HasDerivAt (fun s ↦ R s i j) (R' i j) t :=
  ⟨fun h i j ↦ hasDerivWithinAt_univ.mp
      ((hasDerivWithinAt_matrix_iff.mp (hasDerivWithinAt_univ.mpr h)) i j),
    fun h ↦ hasDerivWithinAt_univ.mp
      (hasDerivWithinAt_matrix_iff.mpr fun i j ↦ hasDerivWithinAt_univ.mpr (h i j))⟩

private lemma hasDerivWithinAt_matrix_mul {A B : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {A' B' : Matrix (Fin 3) (Fin 3) ℝ} {I : Set ℝ} {t : ℝ}
    (hA : HasDerivWithinAt A A' I t) (hB : HasDerivWithinAt B B' I t) :
    HasDerivWithinAt (fun s ↦ A s * B s) (A' * B t + A t * B') I t := by
  rw [hasDerivWithinAt_matrix_iff] at hA hB ⊢; intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply]
  exact (HasDerivWithinAt.fun_sum fun k _ ↦ (hA i k).mul (hB k j)).congr_deriv
    Finset.sum_add_distrib

private lemma hasDerivWithinAt_matrix_transpose {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {A' : Matrix (Fin 3) (Fin 3) ℝ} {I : Set ℝ} {t : ℝ} (hA : HasDerivWithinAt A A' I t) :
    HasDerivWithinAt (fun s ↦ (A s)ᵀ) A'ᵀ I t := by
  rw [hasDerivWithinAt_matrix_iff] at hA ⊢; exact fun i j ↦ hA j i

/-- **General `SO(3)` ODE forward/interval invariance**: on any convex subset `I ⊆ ℝ` containing
`t₀`, if `Q t₀ ∈ SO(3)` and `Q'(t) = Q(t) * (Λ t)^` within `I` for all `t ∈ I`, then
`Q t ∈ SO(3)` for all `t ∈ I`. -/
theorem mem_specialOrthogonalGroup_of_hasDerivWithinAt {I : Set ℝ} (hI : Convex ℝ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {Q : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Λ : ℝ → Fin 3 → ℝ}
    (hQ0 : Q t₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hderiv : ∀ t ∈ I, HasDerivWithinAt Q (Q t * TauCeti.crossProductMatrix ℝ (Λ t)) I t) :
    ∀ t ∈ I, Q t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  let G : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ Q s * (Q s)ᵀ
  have hG_deriv : ∀ t ∈ I, HasDerivWithinAt G 0 I t := fun t ht ↦
    (hasDerivWithinAt_matrix_mul (hderiv t ht)
      (hasDerivWithinAt_matrix_transpose (hderiv t ht))).congr_deriv <| by
      rw [Matrix.transpose_mul, TauCeti.transpose_crossProductMatrix, Matrix.neg_mul,
        Matrix.mul_neg, ← Matrix.mul_assoc, add_neg_cancel]
  have hG_const : ∀ t ∈ I, G t = G t₀ := fun t ht ↦ by
    have hle := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hG_deriv
      (fun _ _ ↦ norm_zero.le) ht₀ ht
    rw [zero_mul] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have hG0 : G t₀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ0.1
  have hO : ∀ t ∈ I, Q t ∈ Matrix.orthogonalGroup (Fin 3) ℝ := fun t ht ↦
    (Matrix.mem_orthogonalGroup_iff _ _).mpr ((hG_const t ht).trans hG0)
  have hdet_cont : ContinuousOn (fun s ↦ (Q s).det) I :=
    continuous_id.matrix_det.comp_continuousOn fun t ht ↦ (hderiv t ht).continuousWithinAt
  have hdet_sq : ∀ t ∈ I, (Q t).det ^ 2 = 1 := fun t ht ↦ by
    calc (Q t).det ^ 2 = (Q t).det * (Q t)ᵀ.det := by rw [Matrix.det_transpose, sq]
      _ = (G t).det := (Matrix.det_mul (Q t) (Q t)ᵀ).symm
      _ = 1 := by rw [hG_const t ht, hG0, Matrix.det_one]
  have hd0 : (Q t₀).det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hQ0).2
  intro t ht
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hO t ht, ?_⟩
  rcases sq_eq_one_iff.mp (hdet_sq t ht) with h1 | hm1
  · exact h1
  · exfalso
    have hsub : uIcc t t₀ ⊆ I := hI.ordConnected.uIcc_subset ht ht₀
    have h0_mem : (0 : ℝ) ∈ uIcc ((Q t).det) ((Q t₀).det) := by
      rw [hm1, hd0, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; constructor <;> norm_num
    obtain ⟨s, hs_u, hs0⟩ := intermediate_value_uIcc (hdet_cont.mono hsub) h0_mem
    dsimp only at hs0
    have hsq := hdet_sq s (hsub hs_u); rw [hs0] at hsq; norm_num at hsq

/-- Solution predicate for the original closed-loop 3D source-seeking vehicle + narrow band-pass
filter system with sensor offset `r = (√ω)⁻¹` on time set `I` initialized at `t₀`. -/
def IsSourceSeekingClosedLoopSolOn (c : EuclideanSpace ℝ (Fin 3) → ℝ) (ω : ℝ) (I : Set ℝ)
    (t₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 3)) (R₀_init : Matrix (Fin 3) (Fin 3) ℝ)
    (y₀ : EuclideanSpace ℝ (Fin 2)) (p : ℝ → EuclideanSpace ℝ (Fin 3))
    (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  p t₀ = p₀ ∧ R t₀ = R₀_init ∧ y t₀ = y₀ ∧
    ∀ t ∈ I, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      let v := Real.sqrt (4 * ω) *
        Real.cos (2 * ω * t - c (sensorPos (Real.sqrt ω)⁻¹ (p t) (R t)))
      let Ω := ω • basisVec1 + (Real.sqrt ω * filterC (y t)) • basisVec3
      HasDerivWithinAt p (WithLp.toLp 2 (R t *ᵥ (v • basisVec1))) I t ∧
      HasDerivWithinAt R (R t * TauCeti.crossProductMatrix ℝ Ω) I t ∧
      HasDerivWithinAt y
        (ω • filterA (y t) + (ω * c (sensorPos (Real.sqrt ω)⁻¹ (p t) (R t))) • filterB) I t
@[simp, grind =] theorem isSourceSeekingClosedLoopSolOn_iff {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    {ω : ℝ} {I : Set ℝ} {t₀ : ℝ} {p₀ : EuclideanSpace ℝ (Fin 3)}
    {R₀_init : Matrix (Fin 3) (Fin 3) ℝ} {y₀ : EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 3)} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsSourceSeekingClosedLoopSolOn c ω I t₀ p₀ R₀_init y₀ p R y ↔
      p t₀ = p₀ ∧ R t₀ = R₀_init ∧ y t₀ = y₀ ∧
        ∀ t ∈ I, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
          let v := Real.sqrt (4 * ω) *
            Real.cos (2 * ω * t - c (sensorPos (Real.sqrt ω)⁻¹ (p t) (R t)))
          let Ω := ω • basisVec1 + (Real.sqrt ω * filterC (y t)) • basisVec3
          HasDerivWithinAt p (WithLp.toLp 2 (R t *ᵥ (v • basisVec1))) I t ∧
          HasDerivWithinAt R (R t * TauCeti.crossProductMatrix ℝ Ω) I t ∧
          HasDerivWithinAt y (ω • filterA (y t) +
            (ω * c (sensorPos (Real.sqrt ω)⁻¹ (p t) (R t))) • filterB) I t := Iff.rfl

/-- Constant-rate roll rotation matrix `R₀(τ) = exp(τ • e₁^)` about the first body axis `e₁`. -/
noncomputable def rollRot (τ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  NormedSpace.exp (τ • TauCeti.crossProductMatrix ℝ basisVec1)
theorem rollRot_def (τ : ℝ) :
    rollRot τ = NormedSpace.exp (τ • TauCeti.crossProductMatrix ℝ basisVec1) := rfl
@[simp, grind =] theorem rollRot_zero : rollRot 0 = 1 := by simp [rollRot_def]
/-- `Papers.arxiv_2203_16808.rollRot τ` belongs to `SO(3)` for every angle `τ : ℝ`. -/
theorem rollRot_mem_specialOrthogonalGroup (τ : ℝ) :
    rollRot τ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup τ basisVec1
/-- Inverse-transpose symmetry `rollRot (-τ) = (rollRot τ)ᵀ`. -/
theorem rollRot_neg (τ : ℝ) : rollRot (-τ) = (rollRot τ)ᵀ := by
  rw [rollRot_def, rollRot_def, ← Matrix.exp_transpose, Matrix.transpose_smul,
    TauCeti.transpose_crossProductMatrix, smul_neg, neg_smul]
/-- One-parameter subgroup law `rollRot (τ₁ + τ₂) = rollRot τ₁ * rollRot τ₂`. -/
theorem rollRot_add (τ₁ τ₂ : ℝ) : rollRot (τ₁ + τ₂) = rollRot τ₁ * rollRot τ₂ := by
  rw [rollRot_def, rollRot_def, rollRot_def, add_smul]
  exact Matrix.exp_add_of_commute _ _
    ((Commute.refl (TauCeti.crossProductMatrix ℝ basisVec1)).smul_left τ₁ |>.smul_right τ₂)
@[simp] theorem rollRot_mul_transpose (τ : ℝ) : rollRot τ * (rollRot τ)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff _ _).mp (rollRot_mem_specialOrthogonalGroup τ).1
@[simp] theorem transpose_mul_rollRot (τ : ℝ) : (rollRot τ)ᵀ * rollRot τ = 1 :=
  (Matrix.mem_orthogonalGroup_iff' _ _).mp (rollRot_mem_specialOrthogonalGroup τ).1

/-- Derivative of `Papers.arxiv_2203_16808.rollRot` with respect to angle `τ`. -/
theorem hasDerivAt_rollRot (τ : ℝ) :
    HasDerivAt rollRot (rollRot τ * TauCeti.crossProductMatrix ℝ basisVec1) τ :=
  hasDerivAt_matrix_iff.mpr fun i j ↦
    Dynamics.hasDerivAt_exp_smul_entry (TauCeti.crossProductMatrix ℝ basisVec1) τ i j

/-- `rollRot τ` fixes the roll axis `basisVec1`. -/
@[simp, grind =] theorem rollRot_mulVec_basisVec1 (τ : ℝ) : rollRot τ *ᵥ basisVec1 = basisVec1 := by
  have h := Dynamics.eq_exp_mulVec_of_hasDerivAt_cross (f := fun _ : ℝ ↦ basisVec1)
    (ω := basisVec1) (fun t ↦ (hasDerivAt_const t basisVec1).congr_deriv (cross_self _).symm) τ
  exact h.symm

/-- Closed-form action `rollRot τ *ᵥ e₂ = cos τ • e₂ + sin τ • e₃`. -/
theorem rollRot_mulVec_basisVec2 (τ : ℝ) :
    rollRot τ *ᵥ basisVec2 = Real.cos τ • basisVec2 + Real.sin τ • basisVec3 := by
  let f : ℝ → Fin 3 → ℝ := fun t ↦ Real.cos t • basisVec2 + Real.sin t • basisVec3
  have hf_deriv : ∀ t, HasDerivAt f (basisVec1 ⨯₃ f t) t := fun t ↦
    (((Real.hasDerivAt_cos t).smul_const basisVec2).add
      ((Real.hasDerivAt_sin t).smul_const basisVec3)).congr_deriv
      (by ext i; fin_cases i <;>
        simp [f, basisVec1_def, basisVec2_def, basisVec3_def, Matrix.vecHead, Matrix.vecTail])
  have hf0 : f 0 = basisVec2 := by ext i; fin_cases i <;> simp [f, basisVec2_def, basisVec3_def]
  have h := Dynamics.eq_exp_mulVec_of_hasDerivAt_cross hf_deriv τ
  rwa [hf0, eq_comm] at h

/-- Closed-form action `rollRot τ *ᵥ e₃ = -sin τ • e₂ + cos τ • e₃`. -/
theorem rollRot_mulVec_basisVec3 (τ : ℝ) :
    rollRot τ *ᵥ basisVec3 = -Real.sin τ • basisVec2 + Real.cos τ • basisVec3 := by
  let g : ℝ → Fin 3 → ℝ := fun t ↦ -Real.sin t • basisVec2 + Real.cos t • basisVec3
  have hg_deriv : ∀ t, HasDerivAt g (basisVec1 ⨯₃ g t) t := fun t ↦
    (((Real.hasDerivAt_sin t).neg.smul_const basisVec2).add
      ((Real.hasDerivAt_cos t).smul_const basisVec3)).congr_deriv
      (by ext i; fin_cases i <;>
        simp [g, basisVec1_def, basisVec2_def, basisVec3_def, Matrix.vecHead, Matrix.vecTail])
  have hg0 : g 0 = basisVec3 := by ext i; fin_cases i <;> simp [g, basisVec2_def, basisVec3_def]
  have h := Dynamics.eq_exp_mulVec_of_hasDerivAt_cross hg_deriv τ
  rwa [hg0, eq_comm] at h

/-- Algebraic bijection `Q = R * (rollRot θ)ᵀ ↔ R = Q * rollRot θ`. -/
theorem eq_mul_transpose_rollRot_iff {Q R : Matrix (Fin 3) (Fin 3) ℝ} {θ : ℝ} :
    Q = R * (rollRot θ)ᵀ ↔ R = Q * rollRot θ :=
  ⟨fun h ↦ by rw [h, Matrix.mul_assoc, transpose_mul_rollRot, Matrix.mul_one],
    fun h ↦ by rw [h, Matrix.mul_assoc, rollRot_mul_transpose, Matrix.mul_one]⟩

/-- `SO(3)` membership is preserved under right-multiplication by `rollRot θ`. -/
@[simp, grind =] theorem mem_specialOrthogonalGroup_mul_rollRot_iff
    {Q : Matrix (Fin 3) (Fin 3) ℝ} {θ : ℝ} :
    Q * rollRot θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ↔
      Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine ⟨fun h ↦ ?_, fun h ↦ Submonoid.mul_mem _ h (rollRot_mem_specialOrthogonalGroup θ)⟩
  have h' := Submonoid.mul_mem _ h
    (Dynamics.transpose_mem_specialOrthogonalGroup (rollRot_mem_specialOrthogonalGroup θ))
  rwa [Matrix.mul_assoc, rollRot_mul_transpose, Matrix.mul_one] at h'

/-- Frobenius-norm invariance `‖Q * rollRot θ - Q' * rollRot θ‖ = ‖Q - Q'‖`. -/
theorem frobenius_norm_rollRot_sub_eq (Q Q' : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    ‖Q * rollRot θ - Q' * rollRot θ‖ = ‖Q - Q'‖ :=
  frobenius_norm_sub_mul_of_mem_orthogonalGroup Q Q' (rollRot_mem_specialOrthogonalGroup θ).1

/-- Exact metric invariance of `Metric.thickening ε (sourceTargetSet p_star)` under
`(p, Q) ↦ (p, Q * rollRot θ)`. -/
@[simp, grind =] theorem mem_thickening_sourceTargetSet_mul_rollRot_iff {ε θ : ℝ}
    {p p_star : EuclideanSpace ℝ (Fin 3)} {Q : Matrix (Fin 3) (Fin 3) ℝ} :
    (p, Q * rollRot θ) ∈ Metric.thickening ε (sourceTargetSet p_star) ↔
      (p, Q) ∈ Metric.thickening ε (sourceTargetSet p_star) := by
  simp only [Metric.mem_thickening_iff, Prod.exists, mem_sourceTargetSet_iff]
  refine ⟨fun ⟨p', R', ⟨hp', hR'⟩, hdist⟩ ↦ ?_, fun ⟨p', Q', ⟨hp', hQ'⟩, hdist⟩ ↦ ?_⟩
  · refine ⟨p', R' * (rollRot θ)ᵀ, ⟨hp', Submonoid.mul_mem _ hR'
      (Dynamics.transpose_mem_specialOrthogonalGroup (rollRot_mem_specialOrthogonalGroup θ))⟩, ?_⟩
    have heq : dist (p, Q) (p', R' * (rollRot θ)ᵀ) = dist (p, Q * rollRot θ) (p', R') := by
      rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm (a := Q), dist_eq_norm (a := Q * rollRot θ),
        ← frobenius_norm_rollRot_sub_eq Q (R' * (rollRot θ)ᵀ) θ,
        Matrix.mul_assoc, transpose_mul_rollRot, Matrix.mul_one]
    rwa [heq]
  · refine ⟨p', Q' * rollRot θ,
      ⟨hp', Submonoid.mul_mem _ hQ' (rollRot_mem_specialOrthogonalGroup θ)⟩, ?_⟩
    have heq : dist (p, Q * rollRot θ) (p', Q' * rollRot θ) = dist (p, Q) (p', Q') := by
      rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm (a := Q * rollRot θ), dist_eq_norm (a := Q),
        frobenius_norm_rollRot_sub_eq]
    rwa [heq]

/-- Sensor position in the rotating frame `Q` (`R = Q * rollRot τ`). -/
noncomputable def sourceRotSensorPos (r : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  p + r • WithLp.toLp 2 (Real.cos τ • (Q *ᵥ basisVec2) + Real.sin τ • (Q *ᵥ basisVec3))
theorem sourceRotSensorPos_def (r : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (τ : ℝ) : sourceRotSensorPos r p Q τ =
    p + r • WithLp.toLp 2 (Real.cos τ • (Q *ᵥ basisVec2) + Real.sin τ • (Q *ᵥ basisVec3)) := rfl
/-- Exact sensor-location identity under `R = Q * rollRot τ`. -/
theorem sensorPos_mul_rollRot (r : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (τ : ℝ) :
    sensorPos r p (Q * rollRot τ) = sourceRotSensorPos r p Q τ := by
  rw [sensorPos_def, sourceRotSensorPos_def, ← Matrix.mulVec_mulVec, rollRot_mulVec_basisVec2,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- Rotating-frame body angular velocity `Λ(y, τ) = filterC y • (-sin τ • e₂ + cos τ • e₃)`. -/
noncomputable def sourceRotAngVel (y : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) : Fin 3 → ℝ :=
  filterC y • (-Real.sin τ • basisVec2 + Real.cos τ • basisVec3)
theorem sourceRotAngVel_def (y : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    sourceRotAngVel y τ = filterC y • (-Real.sin τ • basisVec2 + Real.cos τ • basisVec3) := rfl

/-- Solution predicate for the rotating-frame source-seeking system `(p, Q, y)`
(`Q(t) = R(t) * (rollRot (ω * t))ᵀ`) with sensor offset `r = (√ω)⁻¹`. -/
def IsSourceSeekingRotFrameSolOn (c : EuclideanSpace ℝ (Fin 3) → ℝ) (ω : ℝ) (I : Set ℝ)
    (t₀ : ℝ) (p₀ : EuclideanSpace ℝ (Fin 3)) (Q₀ : Matrix (Fin 3) (Fin 3) ℝ)
    (y₀ : EuclideanSpace ℝ (Fin 2)) (p : ℝ → EuclideanSpace ℝ (Fin 3))
    (Q : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  p t₀ = p₀ ∧ Q t₀ = Q₀ ∧ y t₀ = y₀ ∧
    ∀ t ∈ I, Q t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      let p_s := sourceRotSensorPos (Real.sqrt ω)⁻¹ (p t) (Q t) (ω * t)
      HasDerivWithinAt p ((2 * Real.sqrt ω * Real.cos (2 * ω * t - c p_s)) •
        WithLp.toLp 2 (Q t *ᵥ basisVec1)) I t ∧
      HasDerivWithinAt Q (Real.sqrt ω •
        (Q t * TauCeti.crossProductMatrix ℝ (sourceRotAngVel (y t) (ω * t)))) I t ∧
      HasDerivWithinAt y (ω • filterA (y t) + (ω * c p_s) • filterB) I t
@[simp, grind =] theorem isSourceSeekingRotFrameSolOn_iff {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    {ω : ℝ} {I : Set ℝ} {t₀ : ℝ} {p₀ : EuclideanSpace ℝ (Fin 3)}
    {Q₀ : Matrix (Fin 3) (Fin 3) ℝ} {y₀ : EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 3)} {Q : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsSourceSeekingRotFrameSolOn c ω I t₀ p₀ Q₀ y₀ p Q y ↔
      p t₀ = p₀ ∧ Q t₀ = Q₀ ∧ y t₀ = y₀ ∧
        ∀ t ∈ I, Q t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
          let p_s := sourceRotSensorPos (Real.sqrt ω)⁻¹ (p t) (Q t) (ω * t)
          HasDerivWithinAt p ((2 * Real.sqrt ω * Real.cos (2 * ω * t - c p_s)) •
            WithLp.toLp 2 (Q t *ᵥ basisVec1)) I t ∧
          HasDerivWithinAt Q (Real.sqrt ω •
            (Q t * TauCeti.crossProductMatrix ℝ (sourceRotAngVel (y t) (ω * t)))) I t ∧
          HasDerivWithinAt y (ω • filterA (y t) + (ω * c p_s) • filterB) I t := Iff.rfl

private lemma sqrt_four_mul_eq (ω : ℝ) : Real.sqrt (4 * ω) = 2 * Real.sqrt ω := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) ω,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

private lemma hasDerivWithinAt_rollRot_mul (ω : ℝ) (I : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun s ↦ rollRot (ω * s))
      (ω • (rollRot (ω * t) * TauCeti.crossProductMatrix ℝ basisVec1)) I t :=
  (((hasDerivAt_rollRot (ω * t)).scomp t
    ((hasDerivAt_id' t).const_mul ω)).congr_deriv (by rw [mul_one])).hasDerivWithinAt

/-- **Exact rotating-frame equivalence** (`R(t) = Q(t) * rollRot (ω * t)`): a trajectory
`(p, Q * rollRot (ω ·), y)` solves the original closed-loop system if and only if `(p, Q, y)`
solves `Papers.arxiv_2203_16808.IsSourceSeekingRotFrameSolOn`. -/
theorem isSourceSeekingClosedLoopSolOn_iff_rotFrame {c : EuclideanSpace ℝ (Fin 3) → ℝ} {ω : ℝ}
    {I : Set ℝ} {t₀ : ℝ} {p₀ : EuclideanSpace ℝ (Fin 3)} {Q₀ : Matrix (Fin 3) (Fin 3) ℝ}
    {y₀ : EuclideanSpace ℝ (Fin 2)} {p : ℝ → EuclideanSpace ℝ (Fin 3)}
    {Q : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsSourceSeekingClosedLoopSolOn c ω I t₀ p₀ (Q₀ * rollRot (ω * t₀)) y₀
        p (fun t ↦ Q t * rollRot (ω * t)) y ↔
      IsSourceSeekingRotFrameSolOn c ω I t₀ p₀ Q₀ y₀ p Q y := by
  have hQ0_iff : Q t₀ * rollRot (ω * t₀) = Q₀ * rollRot (ω * t₀) ↔ Q t₀ = Q₀ := by
    rw [← eq_mul_transpose_rollRot_iff, Matrix.mul_assoc, rollRot_mul_transpose, Matrix.mul_one,
      eq_comm]
  have hp_vel : ∀ t, WithLp.toLp 2 ((Q t * rollRot (ω * t)) *ᵥ ((Real.sqrt (4 * ω) *
      Real.cos (2 * ω * t - c (sensorPos (Real.sqrt ω)⁻¹ (p t) (Q t * rollRot (ω * t))))) •
        basisVec1)) = (2 * Real.sqrt ω *
      Real.cos (2 * ω * t - c (sourceRotSensorPos (Real.sqrt ω)⁻¹ (p t) (Q t) (ω * t)))) •
        WithLp.toLp 2 (Q t *ᵥ basisVec1) := fun t ↦ by
    rw [sensorPos_mul_rollRot, sqrt_four_mul_eq, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
      rollRot_mulVec_basisVec1, WithLp.toLp_smul]
  refine ⟨fun ⟨hp0, hR0, hy0, hsol⟩ ↦ ⟨hp0, hQ0_iff.mp hR0, hy0, fun t ht ↦ ?_⟩,
    fun ⟨hp0, hQ0, hy0, hsol⟩ ↦ ⟨hp0, hQ0_iff.mpr hQ0, hy0, fun t ht ↦ ?_⟩⟩
  · obtain ⟨hR_SO, hp_d, hR_d, hy_d⟩ := hsol t ht
    have hps_eq := sensorPos_mul_rollRot (Real.sqrt ω)⁻¹ (p t) (Q t) (ω * t)
    have hR0t_d := hasDerivWithinAt_matrix_transpose (hasDerivWithinAt_rollRot_mul ω I t)
    have hQ_eq : ∀ s ∈ I, Q s = (Q s * rollRot (ω * s)) * (rollRot (ω * s))ᵀ := fun s _ ↦ by
      rw [Matrix.mul_assoc, rollRot_mul_transpose, Matrix.mul_one]
    have hQ_d : HasDerivWithinAt Q (Real.sqrt ω •
        (Q t * TauCeti.crossProductMatrix ℝ (sourceRotAngVel (y t) (ω * t)))) I t := by
      refine ((hasDerivWithinAt_matrix_mul hR_d hR0t_d).congr hQ_eq (hQ_eq t ht)).congr_deriv ?_
      dsimp only
      set R₀ := rollRot (ω * t)
      have hconj := Dynamics.crossProductMatrix_conj_of_mem_specialOrthogonalGroup
        (rollRot_mem_specialOrthogonalGroup (ω * t)) basisVec3
      rw [map_add, map_smul, map_smul, Matrix.transpose_smul, Matrix.transpose_mul,
        TauCeti.transpose_crossProductMatrix, Matrix.neg_mul, smul_neg, Matrix.mul_neg,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
      have hcanc : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ, A + B + -A = B := fun _ _ ↦ by abel
      rw [hcanc, ← Matrix.mul_assoc R₀, hconj, sourceRotAngVel_def, map_smul, Matrix.mul_smul,
        smul_smul, rollRot_mulVec_basisVec3]
    exact ⟨mem_specialOrthogonalGroup_mul_rollRot_iff.mp hR_SO,
      hp_d.congr_deriv (hp_vel t), hQ_d, by rwa [hps_eq] at hy_d⟩
  · obtain ⟨hQ_SO, hp_d, hQ_d, hy_d⟩ := hsol t ht
    have hps_eq := sensorPos_mul_rollRot (Real.sqrt ω)⁻¹ (p t) (Q t) (ω * t)
    have hR_d : HasDerivWithinAt (fun s ↦ Q s * rollRot (ω * s))
        ((Q t * rollRot (ω * t)) * TauCeti.crossProductMatrix ℝ
          (ω • basisVec1 + (Real.sqrt ω * filterC (y t)) • basisVec3)) I t := by
      refine (hasDerivWithinAt_matrix_mul hQ_d (hasDerivWithinAt_rollRot_mul ω I t)).congr_deriv ?_
      set R₀ := rollRot (ω * t)
      have hconj := Dynamics.crossProductMatrix_conj_of_mem_specialOrthogonalGroup
        (rollRot_mem_specialOrthogonalGroup (ω * t)) basisVec3
      have hΛ : TauCeti.crossProductMatrix ℝ (sourceRotAngVel (y t) (ω * t)) * R₀ =
          filterC (y t) • (R₀ * TauCeti.crossProductMatrix ℝ basisVec3) := by
        rw [sourceRotAngVel_def, ← rollRot_mulVec_basisVec3, map_smul, Matrix.smul_mul, ← hconj,
          Matrix.mul_assoc, transpose_mul_rollRot, Matrix.mul_one]
      rw [Matrix.smul_mul, Matrix.mul_assoc (Q t), hΛ, Matrix.mul_smul, smul_smul,
        Matrix.mul_smul, map_add, map_smul, map_smul, Matrix.mul_add, Matrix.mul_smul,
        Matrix.mul_smul, add_comm]
      simp only [Matrix.mul_assoc]
    exact ⟨mem_specialOrthogonalGroup_mul_rollRot_iff.mpr hQ_SO,
      hp_d.congr_deriv (hp_vel t).symm, hR_d, by rwa [← hps_eq] at hy_d⟩

end ClosedLoopAndRotatingFrame

/-! ### 3. Signal Field Standing Assumptions and Quadratic Witness -/

section SignalAssumptions

/-- Standing assumptions on the 3D scalar signal field `c : EuclideanSpace ℝ (Fin 3) → ℝ` with
source position `p_star`: `C³` smoothness, directional radial unboundedness
`c p_star - c p → +∞`, unique critical point `p_star`, and Polyak–Łojasiewicz dominance. -/
def IsSourceSeekingSignal (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p_star : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContDiff ℝ 3 c ∧ Tendsto (fun p ↦ c p_star - c p) (Bornology.cobounded _) atTop ∧
    (∀ p, gradient c p = 0 ↔ p = p_star) ∧
    (∃ κ > (0 : ℝ), ∀ p, c p_star - c p ≤ κ * ‖gradient c p‖ ^ 2)
theorem isSourceSeekingSignal_def (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p_star : EuclideanSpace ℝ (Fin 3)) :
    IsSourceSeekingSignal c p_star = (ContDiff ℝ 3 c ∧
      Tendsto (fun p ↦ c p_star - c p) (Bornology.cobounded _) atTop ∧
      (∀ p, gradient c p = 0 ↔ p = p_star) ∧
      (∃ κ > (0 : ℝ), ∀ p, c p_star - c p ≤ κ * ‖gradient c p‖ ^ 2)) := rfl
@[grind =] theorem isSourceSeekingSignal_iff {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p_star : EuclideanSpace ℝ (Fin 3)} :
    IsSourceSeekingSignal c p_star ↔ ContDiff ℝ 3 c ∧
      Tendsto (fun p ↦ c p_star - c p) (Bornology.cobounded _) atTop ∧
      (∀ p, gradient c p = 0 ↔ p = p_star) ∧
      (∃ κ > (0 : ℝ), ∀ p, c p_star - c p ≤ κ * ‖gradient c p‖ ^ 2) := Iff.rfl

/-- Every sublevel set `{p | c p_star - c p ≤ M}` of a
`Papers.arxiv_2203_16808.IsSourceSeekingSignal` is bounded. -/
theorem IsSourceSeekingSignal.isBounded_sublevel {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p_star : EuclideanSpace ℝ (Fin 3)} (hc : IsSourceSeekingSignal c p_star) (M : ℝ) :
    Bornology.IsBounded {p : EuclideanSpace ℝ (Fin 3) | c p_star - c p ≤ M} := by
  have hcob : Bornology.IsCobounded {p : EuclideanSpace ℝ (Fin 3) | M + 1 ≤ c p_star - c p} :=
    Bornology.isCobounded_def.mpr (hc.2.1 (Ici_mem_atTop (M + 1)))
  refine hcob.compl.subset fun p hp hm ↦ ?_
  rw [mem_ofPred_eq] at hp hm; linarith

/-- Strict maximization at `p_star`: under `Papers.arxiv_2203_16808.IsSourceSeekingSignal c
p_star`, every `p ≠ p_star`
satisfies `0 < c p_star - c p`. -/
theorem IsSourceSeekingSignal.pos_sub_of_ne {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p_star : EuclideanSpace ℝ (Fin 3)} (hc : IsSourceSeekingSignal c p_star)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ p_star) : 0 < c p_star - c p := by
  let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun q ↦ c p_star - c q
  have hV_cont : Continuous V := continuous_const.sub hc.1.continuous
  have hc_diff : Differentiable ℝ c := hc.1.differentiable (by norm_num)
  have hcrit : ∀ q, IsLocalMin V q → q = p_star := fun q hmin ↦ by
    have hdf : HasFDerivAt V (-(fderiv ℝ c q)) q :=
      ((hasFDerivAt_const (c p_star) q).sub (hc_diff q).hasFDerivAt).congr_fderiv (zero_sub _)
    have hf0 : fderiv ℝ c q = 0 := neg_eq_zero.mp (hdf.fderiv ▸ hmin.fderiv_eq_zero)
    exact (hc.2.2.1 q).mp (by simp [gradient, hf0])
  obtain ⟨R, hR⟩ := (hc.isBounded_sublevel 1).subset_closedBall 0
  have hp_ball : p_star ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R :=
    hR (show c p_star - c p_star ≤ 1 by simp)
  obtain ⟨q₀, _, hq₀_min⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).exists_isMinOn
    ⟨p_star, hp_ball⟩ hV_cont.continuousOn
  have hVq₀_le : V q₀ ≤ 0 := by
    simpa only [V, sub_self] using (show V q₀ ≤ V p_star from hq₀_min hp_ball)
  have hglob : ∀ q, V q₀ ≤ V q := fun q ↦ by
    by_cases hq : q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R
    · exact hq₀_min hq
    · have hgt1 : 1 < V q := by by_contra hle1; push Not at hle1; exact hq (hR hle1)
      linarith
  have hq₀_eq : q₀ = p_star := hcrit q₀ (Eventually.of_forall hglob)
  have hnonneg : ∀ q, 0 ≤ V q := fun q ↦ by
    have h := hglob q; rwa [hq₀_eq, show V p_star = 0 from sub_self _] at h
  exact (hnonneg p).lt_of_ne' fun hVp0 ↦ hp <|
    hcrit p (Eventually.of_forall fun q ↦ by rw [hVp0]; exact hnonneg q)

/-- Global nonnegativity `0 ≤ c p_star - c p` under `Papers.arxiv_2203_16808.IsSourceSeekingSignal
c p_star`. -/
theorem IsSourceSeekingSignal.nonneg_sub {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p_star : EuclideanSpace ℝ (Fin 3)} (hc : IsSourceSeekingSignal c p_star)
    (p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ c p_star - c p := by
  rcases eq_or_ne p p_star with rfl | hne
  · simp
  · exact (hc.pos_sub_of_ne hne).le

/-- Concave quadratic signal fields `c(p) = c₀ - (1 / 2) * ‖p - p_star‖ ^ 2` satisfy
`Papers.arxiv_2203_16808.IsSourceSeekingSignal c p_star`. -/
theorem isSourceSeekingSignal_quadratic (p_star : EuclideanSpace ℝ (Fin 3)) (c₀ : ℝ) :
    IsSourceSeekingSignal (fun p ↦ c₀ - (1 / 2 : ℝ) * ‖p - p_star‖ ^ 2) p_star := by
  let c : EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ c₀ - (1 / 2 : ℝ) * ‖p - p_star‖ ^ 2
  have hc_smooth : ContDiff ℝ 3 c := contDiff_const.sub
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))
  have hsub : ∀ p, c p_star - c p = (1 / 2 : ℝ) * ‖p - p_star‖ ^ 2 := fun p ↦ by simp [c]
  have hgrad : ∀ p, gradient c p = -(p - p_star) := fun p ↦ by
    have hc_eq : c = fun q ↦ (c₀ - (1 / 2 : ℝ) * ‖p_star‖ ^ 2) + innerSL ℝ p_star q -
        (1 / 2 : ℝ) * ‖q‖ ^ 2 := by
      ext q; simp only [c, norm_sub_sq_real, innerSL_apply_apply, real_inner_comm p_star q]; ring
    have hfd : HasFDerivAt c (toDual ℝ (EuclideanSpace ℝ (Fin 3)) (-(p - p_star))) p := by
      rw [hc_eq]
      refine (((hasFDerivAt_const _ p).add (innerSL ℝ p_star).hasFDerivAt).sub
        ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_mul (1 / 2 : ℝ))).congr_fderiv ?_
      ext v; simp [nsmul_eq_mul, innerSL_apply_apply, toDual_apply_apply]
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hcoerc : Tendsto (fun p ↦ c p_star - c p) (Bornology.cobounded _) atTop := by
    rw [Filter.tendsto_atTop]; intro B
    change {p : EuclideanSpace ℝ (Fin 3) | B ≤ c p_star - c p} ∈ Bornology.cobounded _
    rw [← Bornology.isCobounded_def, ← Bornology.isBounded_compl_iff]
    refine (Metric.isBounded_closedBall (x := p_star)
      (r := Real.sqrt (2 * max B 0) + 1)).subset fun p hp ↦ ?_
    rw [mem_compl_iff, mem_ofPred_eq, hsub p] at hp; push Not at hp
    rw [mem_closedBall, dist_eq_norm]
    have hsq_le : ‖p - p_star‖ ^ 2 ≤ 2 * max B 0 := by linarith [le_max_left B 0]
    have hnorm_le : ‖p - p_star‖ ≤ Real.sqrt (2 * max B 0) :=
      le_of_sq_le_sq (by rwa [Real.sq_sqrt (mul_nonneg zero_le_two (le_max_right B 0))])
        (Real.sqrt_nonneg _)
    linarith
  refine ⟨hc_smooth, hcoerc, fun p ↦ ?_, ⟨1 / 2, by norm_num, fun p ↦ ?_⟩⟩
  · rw [hgrad p, neg_eq_zero, sub_eq_zero]
  · rw [hsub p, hgrad p, norm_neg]

end SignalAssumptions

/-! ### 4. Reduced Averaged System, Set-Target LaSalle GUAS, and Sharpness Witness -/

section ReducedAveragedGUAS

/-- Averaged body-frame angular velocity
`\bar{\Lambda}(p, Q) = (1 / 4) • (e₁ ⨯₃ (Qᵀ *ᵥ ∇c(p)))`. -/
noncomputable def sourceAvgAngVel (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (Q : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  (1 / 4 : ℝ) • (basisVec1 ⨯₃ (Qᵀ *ᵥ WithLp.ofLp (gradient c p)))
theorem sourceAvgAngVel_def (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    sourceAvgAngVel c p Q =
      (1 / 4 : ℝ) • (basisVec1 ⨯₃ (Qᵀ *ᵥ WithLp.ofLp (gradient c p))) := rfl
/-- Antisymmetric cross-product rewrite
`sourceAvgAngVel c p Q = -(1 / 4) • ((Qᵀ *ᵥ ∇c(p)) ⨯₃ e₁)`. -/
theorem sourceAvgAngVel_eq_neg_cross (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    sourceAvgAngVel c p Q =
      -(1 / 4 : ℝ) • ((Qᵀ *ᵥ WithLp.ofLp (gradient c p)) ⨯₃ basisVec1) := by
  rw [sourceAvgAngVel_def, ← cross_anticomm (Qᵀ *ᵥ WithLp.ofLp (gradient c p)) basisVec1,
    smul_neg, neg_smul]
/-- Orthogonal projection identity `\bar{\Lambda}(p, Q) ⨯₃ e₁ = (1 / 4)(I - e₁ e₁ᵀ) Qᵀ ∇c(p)`. -/
theorem sourceAvgAngVel_cross_basisVec1 (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    sourceAvgAngVel c p Q ⨯₃ basisVec1 =
      (1 / 4 : ℝ) • (Qᵀ *ᵥ WithLp.ofLp (gradient c p) -
        ((Qᵀ *ᵥ WithLp.ofLp (gradient c p)) ⬝ᵥ basisVec1) • basisVec1) := by
  ext i; fin_cases i <;>
    simp [sourceAvgAngVel_def, basisVec1_def, Matrix.vecHead, Matrix.vecTail, cross_apply,
      dotProduct, Fin.sum_univ_three]

/-- Reduced averaged vector field `\bar{f}(p, Q)` on
`EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def sourceAvgField (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ :=
  (((x.2 *ᵥ basisVec1) ⬝ᵥ WithLp.ofLp (gradient c x.1)) • WithLp.toLp 2 (x.2 *ᵥ basisVec1),
    x.2 * TauCeti.crossProductMatrix ℝ (sourceAvgAngVel c x.1 x.2))
theorem sourceAvgField_def (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ) :
    sourceAvgField c x =
      (((x.2 *ᵥ basisVec1) ⬝ᵥ WithLp.ofLp (gradient c x.1)) • WithLp.toLp 2 (x.2 *ᵥ basisVec1),
        x.2 * TauCeti.crossProductMatrix ℝ (sourceAvgAngVel c x.1 x.2)) := rfl
@[simp, grind =] theorem sourceAvgField_fst (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ) :
    (sourceAvgField c x).1 =
      ((x.2 *ᵥ basisVec1) ⬝ᵥ WithLp.ofLp (gradient c x.1)) • WithLp.toLp 2 (x.2 *ᵥ basisVec1) :=
  rfl
@[simp, grind =] theorem sourceAvgField_snd (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ) :
    (sourceAvgField c x).2 =
      x.2 * TauCeti.crossProductMatrix ℝ (sourceAvgAngVel c x.1 x.2) := rfl

private lemma contDiff_gradient_of_contDiff {k : ℕ} {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : ContDiff ℝ (k + 1) c) : ContDiff ℝ k (gradient c) :=
  (toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearEquiv.contDiff.comp
    (hc.fderiv_right (by exact_mod_cast le_rfl))

/-- If `c` is `C³`, then `Papers.arxiv_2203_16808.sourceAvgField c` is `C²` (and in particular
`C¹`). -/
theorem contDiff_sourceAvgField {c : EuclideanSpace ℝ (Fin 3) → ℝ} (hc : ContDiff ℝ 3 c) :
    ContDiff ℝ 2 (sourceAvgField c) := by
  let E := EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ
  have hgrad : ContDiff ℝ 2 (fun x : E ↦ WithLp.ofLp (gradient c x.1)) :=
    (EuclideanSpace.equiv (Fin 3) ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ)).contDiff.comp
      ((contDiff_gradient_of_contDiff (k := 2) hc).comp contDiff_fst)
  have hgrad_i := contDiff_pi.mp hgrad
  have hQ_ij : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x : E ↦ x.2 i j) :=
    fun i j ↦ (matEntryCLM i j).contDiff.comp contDiff_snd
  have hq1_i : ∀ i : Fin 3, ContDiff ℝ 2 (fun x : E ↦ (x.2 *ᵥ basisVec1) i) := fun i ↦ by
    have heq : (fun x : E ↦ (x.2 *ᵥ basisVec1) i) = fun x : E ↦ x.2 i 0 := by
      ext x; simp [basisVec1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [heq]; exact hQ_ij i 0
  have hdot : ContDiff ℝ 2 (fun x : E ↦ (x.2 *ᵥ basisVec1) ⬝ᵥ WithLp.ofLp (gradient c x.1)) := by
    simp only [dotProduct]; exact ContDiff.sum fun i _ ↦ (hq1_i i).mul (hgrad_i i)
  have hfst : ContDiff ℝ 2 (fun x : E ↦ (sourceAvgField c x).1) :=
    hdot.smul <| ((EuclideanSpace.equiv (Fin 3) ℝ).symm :
      (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).contDiff.comp (contDiff_pi.mpr hq1_i)
  have hw_i : ∀ i : Fin 3,
      ContDiff ℝ 2 (fun x : E ↦ (x.2ᵀ *ᵥ WithLp.ofLp (gradient c x.1)) i) := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact ContDiff.sum fun k _ ↦ (hQ_ij k i).mul (hgrad_i k)
  have hΛ_i : ∀ i : Fin 3, ContDiff ℝ 2 (fun x : E ↦ sourceAvgAngVel c x.1 x.2 i) := fun i ↦ by
    match i with
    | 0 =>
      have heq : (fun x : E ↦ sourceAvgAngVel c x.1 x.2 0) = fun _ ↦ 0 := by
        ext x; simp [sourceAvgAngVel_def, basisVec1_def]
      rw [heq]; exact contDiff_const
    | 1 =>
      have heq : (fun x : E ↦ sourceAvgAngVel c x.1 x.2 1) =
          fun x ↦ -(1 / 4 : ℝ) * (x.2ᵀ *ᵥ WithLp.ofLp (gradient c x.1)) 2 := by
        ext x; simp [sourceAvgAngVel_def, basisVec1_def]
      rw [heq]; exact contDiff_const.mul (hw_i 2)
    | 2 =>
      have heq : (fun x : E ↦ sourceAvgAngVel c x.1 x.2 2) =
          fun x ↦ (1 / 4 : ℝ) * (x.2ᵀ *ᵥ WithLp.ofLp (gradient c x.1)) 1 := by
        ext x; simp [sourceAvgAngVel_def, basisVec1_def]
      rw [heq]; exact contDiff_const.mul (hw_i 1)
  have hhat_ij : ∀ i j : Fin 3,
      ContDiff ℝ 2 (fun x : E ↦ TauCeti.crossProductMatrix ℝ (sourceAvgAngVel c x.1 x.2) i j) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp only [TauCeti.crossProductMatrix_apply]
    all_goals first | exact contDiff_const | exact hΛ_i _ | exact (hΛ_i _).neg
  have hsnd_ij : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x : E ↦ (sourceAvgField c x).2 i j) :=
    fun i j ↦ by
      simp only [sourceAvgField_snd, Matrix.mul_apply]
      exact ContDiff.sum fun k _ ↦ (hQ_ij i k).mul (hhat_ij k j)
  have hsnd : ContDiff ℝ 2 (fun x : E ↦ (sourceAvgField c x).2) := by
    have heq : (fun x : E ↦ (sourceAvgField c x).2) =
        fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, (sourceAvgField c x).2 i j • stdMatEntry i j := by
      ext x a b; rw [matrix_eq_sum_stdMatEntry]
    rw [heq]; exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hsnd_ij i j).smul contDiff_const
  exact hfst.prodMk hsnd

/-- **Global Uniform Asymptotic Stability of `{p*} × SO(3)` for the reduced averaged 3D
source-seeking system**: under `Papers.arxiv_2203_16808.IsSourceSeekingSignal c p_star`,
`Papers.arxiv_2203_16808.sourceTargetSet p_star`
is globally uniformly asymptotically stable on `Papers.arxiv_2203_16808.sourcePhaseManifold` for
`Papers.arxiv_2203_16808.sourceAvgField c`.
-/
theorem sourceTargetSet_isAutGUASOn_sourceAvgField {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p_star : EuclideanSpace ℝ (Fin 3)} (hc : IsSourceSeekingSignal c p_star) :
    IsAutGUASOn (sourceAvgField c) sourcePhaseManifold (sourceTargetSet p_star) := by
  let E := EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ
  let V : E → ℝ := fun x ↦ c p_star - c x.1
  let V' : E → E →L[ℝ] ℝ := fun x ↦ -(fderiv ℝ c x.1).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (Matrix (Fin 3) (Fin 3) ℝ))
  let W : E → ℝ := fun x ↦ ((x.2 *ᵥ basisVec1) ⬝ᵥ WithLp.ofLp (gradient c x.1)) ^ 2
  have hf_c1 : ContDiff ℝ 1 (sourceAvgField c) :=
    (contDiff_sourceAvgField hc.1).of_le (by norm_num)
  have hX_inv : ∀ (T : ℝ) (γ : ℝ → E), 0 < T → γ 0 ∈ sourcePhaseManifold →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt γ (sourceAvgField c (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ sourcePhaseManifold := by
    intro T γ hT hγ0 hγ t ht; rw [mem_sourcePhaseManifold_iff] at hγ0 ⊢
    refine mem_specialOrthogonalGroup_of_hasDerivWithinAt (convex_Ico 0 T)
      (left_mem_Ico.mpr hT) (Q := fun s ↦ (γ s).2)
      (Λ := fun s ↦ sourceAvgAngVel c (γ s).1 (γ s).2) hγ0 (fun s hs ↦ ?_) t ht
    exact (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
      (Matrix (Fin 3) (Fin 3) ℝ)).hasFDerivAt.comp_hasDerivWithinAt s
      ((hγ s hs).mono Ico_subset_Ici_self)
  have hV_cont : ContinuousOn V sourcePhaseManifold :=
    (continuous_const.sub (hc.1.continuous.comp continuous_fst)).continuousOn
  have hc_diff : Differentiable ℝ c := hc.1.differentiable (by norm_num)
  have hV_fderiv : ∀ x ∈ sourcePhaseManifold, HasFDerivAt V (V' x) x := fun x _ ↦
    ((hasFDerivAt_const (c p_star) x).sub
      ((hc_diff x.1).hasFDerivAt.comp x hasFDerivAt_fst)).congr_fderiv (zero_sub _)
  have hV_zero : ∀ y ∈ sourceTargetSet p_star, V y = 0 := fun y hy ↦ by
    dsimp only [V]; rw [(mem_sourceTargetSet_iff.mp hy).1, sub_self]
  have hV_pos : ∀ y ∈ sourcePhaseManifold, y ∉ sourceTargetSet p_star → 0 < V y :=
    fun y hyX hyS ↦ hc.pos_sub_of_ne fun hy1 ↦ hyS (mem_sourceTargetSet_iff.mpr
      ⟨hy1, mem_sourcePhaseManifold_iff.mp hyX⟩)
  have hV_rad : ∀ M : ℝ, Bornology.IsBounded {y ∈ sourcePhaseManifold | V y ≤ M} := fun M ↦
    ((hc.isBounded_sublevel M).prod isBounded_specialOrthogonalGroup_fin3).subset
      fun y ⟨hyX, hyV⟩ ↦ ⟨hyV, mem_sourcePhaseManifold_iff.mp hyX⟩
  have hV_eq : ∀ x : E, V' x (sourceAvgField c x) = -W x := fun x ↦ by
    change -(fderiv ℝ c x.1 (sourceAvgField c x).1) = -W x; dsimp only [W]
    rw [← inner_gradient_left (𝕜 := ℝ), sourceAvgField_fst, real_inner_smul_right, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct]; ring
  have hW_cont : ContinuousOn W sourcePhaseManifold := by
    have heq : W = fun x : E ↦ -(V' x (sourceAvgField c x)) := by ext x; rw [hV_eq, neg_neg]
    rw [heq]
    have hVc : Continuous (fun x : E ↦ V' x) :=
      (((hc.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).continuous_fderiv
        one_ne_zero).comp continuous_fst).clm_comp continuous_const |>.neg
    exact (isBoundedBilinearMap_apply.continuous.comp
      (hVc.prodMk hf_c1.continuous)).neg.continuousOn
  have hW_nonneg : ∀ y ∈ sourcePhaseManifold, 0 ≤ W y := fun _ _ ↦ sq_nonneg _
  have hV_dec : ∀ x ∈ sourcePhaseManifold, V' x (sourceAvgField c x) ≤ -W x :=
    fun x _ ↦ (hV_eq x).le
  have hinv : ∀ z : ℝ → E, (∀ t ≥ 0, HasDerivAt z (sourceAvgField c (z t)) t) →
      (∀ t ≥ 0, z t ∈ {y ∈ sourcePhaseManifold | W y = 0}) →
      ∀ t ≥ 0, z t ∈ sourceTargetSet p_star := by
    intro z hz_d hz_in
    let p : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ (z s).1
    let Q : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ (z s).2
    have hφ0 : ∀ s ≥ 0, (Q s *ᵥ basisVec1) ⬝ᵥ WithLp.ofLp (gradient c (p s)) = 0 :=
      fun s hs ↦ sq_eq_zero_iff.mp (hz_in s hs).2
    have hp_d0 : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt p 0 (Ici 0) s := fun s hs ↦ by
      have hd := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
        (Matrix (Fin 3) (Fin 3) ℝ)).hasFDerivAt.comp_hasDerivAt s (hz_d s hs)
      refine hd.hasDerivWithinAt.congr_deriv ?_
      change ((Q s *ᵥ basisVec1) ⬝ᵥ WithLp.ofLp (gradient c (p s))) •
        WithLp.toLp 2 (Q s *ᵥ basisVec1) = 0
      rw [hφ0 s hs, zero_smul]
    have hp_const : ∀ s ≥ 0, p s = p 0 := fun s hs ↦ by
      have hle := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hp_d0
        (fun _ _ ↦ norm_zero.le) (mem_Ici.mpr le_rfl) hs
      rw [zero_mul] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
    let g₀ : Fin 3 → ℝ := WithLp.ofLp (gradient c (p 0))
    have hQ1_d : HasDerivAt Q
        (Q 1 * TauCeti.crossProductMatrix ℝ (sourceAvgAngVel c (p 0) (Q 1))) 1 := by
      have hd := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
        (Matrix (Fin 3) (Fin 3) ℝ)).hasFDerivAt.comp_hasDerivAt 1 (hz_d 1 zero_le_one)
      refine hd.congr_deriv ?_
      change (sourceAvgField c (z 1)).2 = _
      rw [sourceAvgField_snd, show (z 1).1 = p 0 from hp_const 1 zero_le_one]
    have hmv := (Dynamics.hasDerivAt_mulVec_frame (hasDerivAt_matrix_iff.mp hQ1_d)
      (hasDerivAt_const (1 : ℝ) basisVec1)).congr_deriv (by rw [Matrix.mulVec_zero, zero_add])
    have hqv_d := (Dynamics.hasDerivAt_dotProduct hmv (hasDerivAt_const (1 : ℝ) g₀)).congr_deriv
      (by rw [dotProduct_zero, add_zero])
    have hqv_zero : HasDerivAt (fun r ↦ (Q r *ᵥ basisVec1) ⬝ᵥ g₀) 0 1 := by
      refine (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ici_mem_nhds zero_lt_one] with r hr
      simpa only [g₀, ← hp_const r hr] using hφ0 r hr
    have hsec := hqv_d.unique hqv_zero
    let w : Fin 3 → ℝ := (Q 1)ᵀ *ᵥ g₀
    have hw_e1 : w ⬝ᵥ basisVec1 = 0 := by
      have h := hφ0 1 zero_le_one; rw [hp_const 1 zero_le_one] at h
      calc w ⬝ᵥ basisVec1 = g₀ ⬝ᵥ (Q 1 *ᵥ basisVec1) := by
              dsimp only [w]; rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
        _ = 0 := by rw [dotProduct_comm, h]
    have hw_sq : (1 / 4 : ℝ) * (w ⬝ᵥ w) = 0 := by
      calc (1 / 4 : ℝ) * (w ⬝ᵥ w)
          = ((1 / 4 : ℝ) • (w - (w ⬝ᵥ basisVec1) • basisVec1)) ⬝ᵥ w := by
              rw [hw_e1, zero_smul, sub_zero, smul_dotProduct, smul_eq_mul]
        _ = w ⬝ᵥ (sourceAvgAngVel c (p 0) (Q 1) ⨯₃ basisVec1) := by
              rw [sourceAvgAngVel_cross_basisVec1, dotProduct_comm]
        _ = g₀ ⬝ᵥ (Q 1 *ᵥ (sourceAvgAngVel c (p 0) (Q 1) ⨯₃ basisVec1)) := by
              dsimp only [w]; rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
        _ = ((Q 1 * TauCeti.crossProductMatrix ℝ (sourceAvgAngVel c (p 0) (Q 1))) *ᵥ
              basisVec1) ⬝ᵥ g₀ := by
              rw [dotProduct_comm, ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec]
        _ = 0 := hsec
    have hw0 : w = 0 :=
      dotProduct_self_eq_zero.mp ((mul_eq_zero.mp hw_sq).resolve_left (by norm_num))
    have hQ1_SO := mem_sourcePhaseManifold_iff.mp (hz_in 1 zero_le_one).1
    have hg0 : g₀ = 0 := by
      calc g₀ = (Q 1 * (Q 1)ᵀ) *ᵥ g₀ := by
              rw [(Matrix.mem_orthogonalGroup_iff _ _).mp hQ1_SO.1, Matrix.one_mulVec]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, show (Q 1)ᵀ *ᵥ g₀ = w from rfl, hw0,
              Matrix.mulVec_zero]
    have hp0_eq : p 0 = p_star := (hc.2.2.1 (p 0)).mp (WithLp.ofLp_injective 2 hg0)
    exact fun t ht ↦ mem_sourceTargetSet_iff.mpr
      ⟨(hp_const t ht).trans hp0_eq, mem_sourcePhaseManifold_iff.mp (hz_in t ht).1⟩
  exact isAutGUASOn_of_contDiff_lasalle isClosed_sourcePhaseManifold
    (nonempty_sourceTargetSet p_star) (isCompact_sourceTargetSet p_star)
    (sourceTargetSet_subset_sourcePhaseManifold p_star) hf_c1 hX_inv hV_cont hV_fderiv hV_zero
    hV_pos hV_rad hW_cont hW_nonneg hV_dec hinv

/-- **Sharpness counterexample for radial-unboundedness orientation**: the convex paraboloid
`c(p) = ‖p‖ ^ 2` with `p_star = 0` is `C³`, satisfies unoriented radial unboundedness
`|c p| → +∞`, has unique critical point `0`, and satisfies `c 0 - c p ≤ 1 * ‖gradient c p‖ ^ 2`
everywhere, yet `Papers.arxiv_2203_16808.sourceTargetSet 0` is **not** GUAS on
`Papers.arxiv_2203_16808.sourcePhaseManifold` for
`Papers.arxiv_2203_16808.sourceAvgField c` because `(exp (2 * t) • e₁, 1)` diverges exponentially.
-/
theorem not_isAutGUASOn_convex_paraboloid_witness :
    let c : EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ ‖p‖ ^ 2
    ContDiff ℝ 3 c ∧ Tendsto (fun p ↦ |c p|) (Bornology.cobounded _) atTop ∧
      (∀ p, gradient c p = 0 ↔ p = 0) ∧ (∀ p, c 0 - c p ≤ 1 * ‖gradient c p‖ ^ 2) ∧
      ¬ IsAutGUASOn (sourceAvgField c) sourcePhaseManifold (sourceTargetSet 0) := by
  intro c
  have hgrad : ∀ p : EuclideanSpace ℝ (Fin 3), gradient c p = (2 : ℝ) • p := fun p ↦ by
    have hfd : HasFDerivAt c (toDual ℝ (EuclideanSpace ℝ (Fin 3)) ((2 : ℝ) • p)) p :=
      (hasStrictFDerivAt_norm_sq p).hasFDerivAt.congr_fderiv
        (by ext v; simp [nsmul_eq_mul, innerSL_apply_apply, toDual_apply_apply])
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hcoerc : Tendsto (fun p ↦ |c p|) (Bornology.cobounded _) atTop := by
    rw [Filter.tendsto_atTop]; intro B
    change {p : EuclideanSpace ℝ (Fin 3) | B ≤ |c p|} ∈ Bornology.cobounded _
    rw [← Bornology.isCobounded_def, ← Bornology.isBounded_compl_iff]
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3)))
      (r := Real.sqrt (max B 0) + 1)).subset fun p hp ↦ ?_
    rw [mem_compl_iff, mem_ofPred_eq] at hp; push Not at hp
    rw [mem_closedBall, dist_zero_right]
    have hsq_le : ‖p‖ ^ 2 ≤ max B 0 := by
      have habs : |c p| = ‖p‖ ^ 2 := abs_of_nonneg (sq_nonneg ‖p‖)
      linarith [le_max_left B 0]
    have hnorm_le : ‖p‖ ≤ Real.sqrt (max B 0) :=
      le_of_sq_le_sq (by rwa [Real.sq_sqrt (le_max_right B 0)]) (Real.sqrt_nonneg _)
    linarith
  refine ⟨contDiff_norm_sq ℝ, hcoerc, fun p ↦ ?_, fun p ↦ ?_, fun hguas ↦ ?_⟩
  · rw [hgrad p, smul_eq_zero]; exact ⟨fun h ↦ h.resolve_left two_ne_zero, fun h ↦ Or.inr h⟩
  · exact (show c 0 - c p ≤ 0 by simp [c]).trans (by positivity)
  · let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 basisVec1
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]; simp [e₁, basisVec1_def, Fin.sum_univ_three]
    let x : ℝ → EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ :=
      fun t ↦ (Real.exp (2 * t) • e₁, 1)
    have hx_sol : IsAutForwardSolOn (sourceAvgField c) sourcePhaseManifold 0 (e₁, 1) x := by
      refine ⟨by simp [x], fun t _ ↦ ⟨mem_sourcePhaseManifold_iff.mpr (Submonoid.one_mem _), ?_⟩⟩
      have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (2 * Real.exp (2 * t)) t :=
        (((hasDerivAt_id' t).const_mul (2 : ℝ)).exp).congr_deriv (by ring)
      have hp_d : HasDerivAt (fun s ↦ (x s).1) ((sourceAvgField c (x t)).1) t := by
        refine (hexp_d.smul_const e₁).congr_deriv ?_
        simp only [sourceAvgField_fst, x, Matrix.one_mulVec, hgrad]
        congr 1; simp [e₁, basisVec1_def, dotProduct, Fin.sum_univ_three]
      have hQ_d : HasDerivAt (fun s ↦ (x s).2) ((sourceAvgField c (x t)).2) t := by
        refine (hasDerivAt_const t (1 : Matrix (Fin 3) (Fin 3) ℝ)).congr_deriv ?_
        have hΛ0 : sourceAvgAngVel c (x t).1 1 = 0 := by
          simp only [sourceAvgAngVel_def, x, Matrix.transpose_one, Matrix.one_mulVec, hgrad]
          ext i; fin_cases i <;> simp [e₁, basisVec1_def, cross_apply]
        dsimp only [x]; rw [sourceAvgField_snd, hΛ0, map_zero, Matrix.mul_zero]
      exact (hp_d.prodMk hQ_d).hasDerivWithinAt
    obtain ⟨_, _, _, _, hbdd, _⟩ := isAutGUASOn_iff.mp hguas
    obtain ⟨ε, _, hε_prop⟩ := hbdd 2 zero_lt_two
    have hx0_mem : (e₁, (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∈
        sourcePhaseManifold ∩ Metric.thickening 2 (sourceTargetSet 0) := by
      refine ⟨mem_sourcePhaseManifold_iff.mpr (Submonoid.one_mem _),
        Metric.mem_thickening_iff.mpr ⟨(0, 1), mem_sourceTargetSet_iff.mpr
          ⟨rfl, Submonoid.one_mem _⟩, ?_⟩⟩
      simp [Prod.dist_eq, dist_zero_right, he₁_norm]
    let T : ℝ := max ε 0 + 1
    have hxT := hε_prop 0 (e₁, 1) hx0_mem x hx_sol T (by linarith [le_max_right ε 0])
    obtain ⟨⟨p', R'⟩, hmemS, hdist⟩ := Metric.mem_thickening_iff.mp hxT
    obtain ⟨rfl, -⟩ := mem_sourceTargetSet_iff.mp hmemS
    have hfst_lt : ‖(x T).1‖ < ε := by
      have h1 : dist (x T).1 0 ≤ dist (x T) (0, R') := le_max_left _ _
      rw [dist_zero_right] at h1; exact h1.trans_lt hdist
    have hexp_norm : ‖(x T).1‖ = Real.exp (2 * T) := by
      dsimp only [x]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), he₁_norm, mul_one]
    rw [hexp_norm] at hfst_lt
    linarith [Real.add_one_le_exp (2 * T), le_max_left ε 0, le_max_right ε 0]

end ReducedAveragedGUAS

end Papers.arxiv_2203_16808
