module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Blaschke, Ondřej Nicolas Karpíšek,
   "Mechanization of scalar field theory in 1+1 dimensions", arXiv:2202.05675 (v1),
   https://arxiv.org/abs/2202.05675. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2202_05675.MechLagrangian

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Moduli-Space Riemannian Metric and Factorization

This module formalizes the $2N$-dimensional collective-coordinate moduli-space metric
$\mathbf{g}^{\mathbf{X}\mathbf{X}}$ from Section II.E of Filip Blaschke and Ondřej Nicolas Karpíšek,
*Mechanization of scalar field theory in 1+1 dimensions* (`arXiv:2202.05675v1`):

* **Block-tridiagonal moduli-space metric (`moduliMetricMatrix`, `moduliMetricExtended`)**:
  exact entries of the symmetric blocks $g^{xx}$, $g^{x\phi}$, and $g^{\phi\phi}$ on the
  $2N$-dimensional moduli coordinates $\mathbf{X} = (x_0, \dots, x_N, \phi_1, \dots, \phi_{N-1})$
  and on the extended $(2N+2)$-coordinate representation with $\dot\phi_0 = \dot\phi_N = 0$.
* **Factorization $\mathbf{g}^{\mathbf{X}\mathbf{X}} = J^T Q J$ and kinetic-energy identity**:
  exact factorization through the trace-velocity Jacobian $J$ (`traceVelJacobian`) and the
  segment quadratic-form block matrix $Q$ (`segTraceQuadMatrix`), yielding
  $\frac{1}{2} \dot{\mathbf{X}}^T \mathbf{g}^{\mathbf{X}\mathbf{X}} \dot{\mathbf{X}} = T_M$,
  symmetry, positive semi-definiteness for $\Delta x_a \ge 0$, and strict positive definiteness on
  the nonsingular moduli locus.

For the exact general determinant formula, flat-segment block decoupling, and exponential spacing
coordinates, see `ModuliMetricDet`.

## Main declarations

* `moduliMetricXX`, `moduliMetricXPhiExt`, `moduliMetricPhiPhiExt`, `interiorJointIdx`,
  `moduliMetricMatrix`, `moduliMetricExtended`
* `traceVelJacobian`, `segTraceQuadMatrix`, `traceVelJacobian_mulVec`,
  `moduliMetricMatrix_eq_transpose_mul`, `moduliMetricMatrix_transpose`,
  `mechKineticEnergy_eq_quadForm`, `moduliMetricMatrix_quadForm_nonneg`,
  `moduliMetricMatrix_quadForm_pos`

## Source correspondence

* `master2.tex` (`arXiv:2202.05675v1`), Section II.E,
  Eqs. (33)–(38) (lines 399–414).

## Formalization Notes

None in the metric entry formulas (see `ModuliMetricDet` and `Errata` for the determinant
erratum in Eq. (40), lines 427–429).
-/

@[expose] public section

namespace Papers.arxiv_2202_05675

noncomputable section

open Matrix

/-! ### 1. Block-Tridiagonal Entries of the Moduli-Space Metric -/

section MetricEntries

/-- Extended `(N + 1) × (N + 1)` position block `g^{xx}_{ij}` of the moduli-space metric,
summing contributions from all `N` interior segments `a : Fin N`. -/
def moduliMetricXX {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (i j : Fin (N + 1)) : ℝ :=
  ∑ a : Fin N, segWidth x a * segSlope vL vR x φ a ^ 2 *
    (((if a.castSucc = i then (1 : ℝ) else 0) * (if a.castSucc = j then (1 : ℝ) else 0) +
      (if a.succ = i then (1 : ℝ) else 0) * (if a.succ = j then (1 : ℝ) else 0)) / 3 +
     ((if a.castSucc = i then (1 : ℝ) else 0) * (if a.succ = j then (1 : ℝ) else 0) +
      (if a.succ = i then (1 : ℝ) else 0) * (if a.castSucc = j then (1 : ℝ) else 0)) / 6)

theorem moduliMetricXX_def {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (i j : Fin (N + 1)) :
    moduliMetricXX vL vR x φ i j =
      ∑ a : Fin N, segWidth x a * segSlope vL vR x φ a ^ 2 *
        (((if a.castSucc = i then (1 : ℝ) else 0) * (if a.castSucc = j then (1 : ℝ) else 0) +
          (if a.succ = i then (1 : ℝ) else 0) * (if a.succ = j then (1 : ℝ) else 0)) / 3 +
         ((if a.castSucc = i then (1 : ℝ) else 0) * (if a.succ = j then (1 : ℝ) else 0) +
          (if a.succ = i then (1 : ℝ) else 0) * (if a.castSucc = j then (1 : ℝ) else 0)) /
           6) := rfl

/-- Extended `(N + 1) × (N + 1)` mixed block `g^{xφ}_{ij}` of the moduli-space metric
(including boundary field indices `j = 0` and `j = N` where `φ̇_0 = φ̇_N = 0`). -/
def moduliMetricXPhiExt {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (i j : Fin (N + 1)) : ℝ :=
  ∑ a : Fin N, -(segWidth x a * segSlope vL vR x φ a) *
    (((if a.castSucc = i then (1 : ℝ) else 0) * (if a.castSucc = j then (1 : ℝ) else 0) +
      (if a.succ = i then (1 : ℝ) else 0) * (if a.succ = j then (1 : ℝ) else 0)) / 3 +
     ((if a.castSucc = i then (1 : ℝ) else 0) * (if a.succ = j then (1 : ℝ) else 0) +
      (if a.succ = i then (1 : ℝ) else 0) * (if a.castSucc = j then (1 : ℝ) else 0)) / 6)

theorem moduliMetricXPhiExt_def {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (i j : Fin (N + 1)) :
    moduliMetricXPhiExt vL vR x φ i j =
      ∑ a : Fin N, -(segWidth x a * segSlope vL vR x φ a) *
        (((if a.castSucc = i then (1 : ℝ) else 0) * (if a.castSucc = j then (1 : ℝ) else 0) +
          (if a.succ = i then (1 : ℝ) else 0) * (if a.succ = j then (1 : ℝ) else 0)) / 3 +
         ((if a.castSucc = i then (1 : ℝ) else 0) * (if a.succ = j then (1 : ℝ) else 0) +
          (if a.succ = i then (1 : ℝ) else 0) * (if a.castSucc = j then (1 : ℝ) else 0)) /
           6) := rfl

/-- Extended `(N + 1) × (N + 1)` field block `g^{φφ}_{ij}` of the moduli-space metric. -/
def moduliMetricPhiPhiExt {N : ℕ} (x : Fin (N + 1) → ℝ) (i j : Fin (N + 1)) : ℝ :=
  ∑ a : Fin N, segWidth x a *
    (((if a.castSucc = i then (1 : ℝ) else 0) * (if a.castSucc = j then (1 : ℝ) else 0) +
      (if a.succ = i then (1 : ℝ) else 0) * (if a.succ = j then (1 : ℝ) else 0)) / 3 +
     ((if a.castSucc = i then (1 : ℝ) else 0) * (if a.succ = j then (1 : ℝ) else 0) +
      (if a.succ = i then (1 : ℝ) else 0) * (if a.castSucc = j then (1 : ℝ) else 0)) / 6)

theorem moduliMetricPhiPhiExt_def {N : ℕ} (x : Fin (N + 1) → ℝ) (i j : Fin (N + 1)) :
    moduliMetricPhiPhiExt x i j =
      ∑ a : Fin N, segWidth x a *
        (((if a.castSucc = i then (1 : ℝ) else 0) * (if a.castSucc = j then (1 : ℝ) else 0) +
          (if a.succ = i then (1 : ℝ) else 0) * (if a.succ = j then (1 : ℝ) else 0)) / 3 +
         ((if a.castSucc = i then (1 : ℝ) else 0) * (if a.succ = j then (1 : ℝ) else 0) +
          (if a.succ = i then (1 : ℝ) else 0) * (if a.castSucc = j then (1 : ℝ) else 0)) /
           6) := rfl

/-- Embedding of interior field index `b : Fin (N - 1)` into joint index `Fin (N + 1)`. -/
def interiorJointIdx {N : ℕ} (b : Fin (N - 1)) : Fin (N + 1) :=
  ⟨b.1 + 1, by omega⟩

theorem interiorJointIdx_def {N : ℕ} (b : Fin (N - 1)) :
    interiorJointIdx b = ⟨b.1 + 1, by omega⟩ := rfl

@[simp]
theorem interiorJointIdx_val {N : ℕ} (b : Fin (N - 1)) :
    (interiorJointIdx b).1 = b.1 + 1 := rfl

/-- True `2N × 2N` Riemannian metric matrix `g^{XX}` on the moduli coordinates
`X = (x_0, ..., x_N, φ_1, ..., φ_{N-1}) : Fin (N + 1) ⊕ Fin (N - 1) → ℝ`. -/
def moduliMetricMatrix {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) :
    Matrix (Fin (N + 1) ⊕ Fin (N - 1)) (Fin (N + 1) ⊕ Fin (N - 1)) ℝ :=
  Matrix.fromBlocks
    (Matrix.of (moduliMetricXX vL vR x φ))
    (Matrix.of fun i b ↦ moduliMetricXPhiExt vL vR x φ i (interiorJointIdx b))
    (Matrix.of fun b j ↦ moduliMetricXPhiExt vL vR x φ j (interiorJointIdx b))
    (Matrix.of fun b c ↦ moduliMetricPhiPhiExt x (interiorJointIdx b) (interiorJointIdx c))

/-- Extended `(2N + 2) × (2N + 2)` symmetric matrix form matching the paper's extended
index convention with `φ̇_0 = φ̇_N = 0`. -/
def moduliMetricExtended {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) :
    Matrix (Fin (N + 1) ⊕ Fin (N + 1)) (Fin (N + 1) ⊕ Fin (N + 1)) ℝ :=
  Matrix.fromBlocks
    (Matrix.of (moduliMetricXX vL vR x φ))
    (Matrix.of (moduliMetricXPhiExt vL vR x φ))
    (Matrix.of fun i j ↦ moduliMetricXPhiExt vL vR x φ j i)
    (Matrix.of (moduliMetricPhiPhiExt x))

theorem moduliMetricXX_eq_diagonal {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (i : Fin (N + 1)) :
    moduliMetricXX vL vR x φ i i =
      ∑ a : Fin N, segWidth x a * segSlope vL vR x φ a ^ 2 *
        ((if a.castSucc = i then (1 : ℝ) else 0) + (if a.succ = i then (1 : ℝ) else 0)) / 3 := by
  rw [moduliMetricXX]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hne : a.castSucc ≠ a.succ := a.castSucc_lt_succ.ne
  by_cases h1 : a.castSucc = i <;> by_cases h2 : a.succ = i
  · exact absurd (h1.trans h2.symm) hne
  · simp [h1, h2]; ring
  · simp [h1, h2]; ring
  · simp [h1, h2]

theorem moduliMetricXX_eq_offDiag {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ)
    (φ : Fin (N - 1) → ℝ) (a : Fin N) :
    moduliMetricXX vL vR x φ a.castSucc a.succ =
      segWidth x a * segSlope vL vR x φ a ^ 2 / 6 := by
  rw [moduliMetricXX]
  have hterm : ∀ c : Fin N,
      segWidth x c * segSlope vL vR x φ c ^ 2 *
        (((if c.castSucc = a.castSucc then (1 : ℝ) else 0) *
            (if c.castSucc = a.succ then (1 : ℝ) else 0) +
          (if c.succ = a.castSucc then (1 : ℝ) else 0) *
            (if c.succ = a.succ then (1 : ℝ) else 0)) / 3 +
         ((if c.castSucc = a.castSucc then (1 : ℝ) else 0) *
            (if c.succ = a.succ then (1 : ℝ) else 0) +
          (if c.succ = a.castSucc then (1 : ℝ) else 0) *
            (if c.castSucc = a.succ then (1 : ℝ) else 0)) / 6) =
      if c = a then segWidth x a * segSlope vL vR x φ a ^ 2 / 6 else 0 := fun c ↦ by
    rcases eq_or_ne c a with rfl | hca
    · have hne : c.castSucc ≠ c.succ := c.castSucc_lt_succ.ne
      simp [hne, hne.symm]
      ring
    · have hc1 : c.castSucc ≠ a.castSucc := fun h ↦ hca (Fin.castSucc_inj.mp h)
      have hc4 : c.succ ≠ a.succ := fun h ↦ hca (Fin.succ_inj.mp h)
      have h23 : ¬ (c.castSucc = a.succ ∧ c.succ = a.castSucc) := fun ⟨h1, h2⟩ ↦ by
        have hv1 : c.1 = a.1 + 1 := congrArg Fin.val h1
        have hv2 : c.1 + 1 = a.1 := congrArg Fin.val h2
        omega
      by_cases h2 : c.castSucc = a.succ
      · have h3 : c.succ ≠ a.castSucc := fun h ↦ h23 ⟨h2, h⟩
        simp [hc1, hc4, h3, hca]
      · simp [hc1, hc4, h2, hca]
  rw [Finset.sum_congr rfl fun c _ ↦ hterm c]
  simp

theorem moduliMetricPhiPhiExt_eq_offDiag {N : ℕ} (x : Fin (N + 1) → ℝ) (a : Fin N) :
    moduliMetricPhiPhiExt x a.castSucc a.succ = segWidth x a / 6 := by
  rw [moduliMetricPhiPhiExt]
  have hterm : ∀ c : Fin N,
      segWidth x c *
        (((if c.castSucc = a.castSucc then (1 : ℝ) else 0) *
            (if c.castSucc = a.succ then (1 : ℝ) else 0) +
          (if c.succ = a.castSucc then (1 : ℝ) else 0) *
            (if c.succ = a.succ then (1 : ℝ) else 0)) / 3 +
         ((if c.castSucc = a.castSucc then (1 : ℝ) else 0) *
            (if c.succ = a.succ then (1 : ℝ) else 0) +
          (if c.succ = a.castSucc then (1 : ℝ) else 0) *
            (if c.castSucc = a.succ then (1 : ℝ) else 0)) / 6) =
      if c = a then segWidth x a / 6 else 0 := fun c ↦ by
    rcases eq_or_ne c a with rfl | hca
    · have hne : c.castSucc ≠ c.succ := c.castSucc_lt_succ.ne
      simp [hne, hne.symm]
      ring
    · have hc1 : c.castSucc ≠ a.castSucc := fun h ↦ hca (Fin.castSucc_inj.mp h)
      have hc4 : c.succ ≠ a.succ := fun h ↦ hca (Fin.succ_inj.mp h)
      have h23 : ¬ (c.castSucc = a.succ ∧ c.succ = a.castSucc) := fun ⟨h1, h2⟩ ↦ by
        have hv1 : c.1 = a.1 + 1 := congrArg Fin.val h1
        have hv2 : c.1 + 1 = a.1 := congrArg Fin.val h2
        omega
      by_cases h2 : c.castSucc = a.succ
      · have h3 : c.succ ≠ a.castSucc := fun h ↦ h23 ⟨h2, h⟩
        simp [hc1, hc4, h3, hca]
      · simp [hc1, hc4, h2, hca]
  rw [Finset.sum_congr rfl fun c _ ↦ hterm c]
  simp

end MetricEntries

/-! ### 2. Factorization `g^{XX} = J^T Q J`, Kinetic Energy Identity & Positivity -/

section FactorizationAndPositivity

/-- Segment trace-velocity Jacobian `J` mapping moduli velocities
`(ẋ, φ̇) : Fin (N + 1) ⊕ Fin (N - 1) → ℝ` to segment boundary trace velocities
`(a, 0) ↦ Φ_{a,a}` and `(a, 1) ↦ Φ_{a+1,a}`. -/
def traceVelJacobian {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) :
    Matrix (Fin N × Fin 2) (Fin (N + 1) ⊕ Fin (N - 1)) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | (a, ⟨0, _⟩), Sum.inl i => if a.castSucc = i then -segSlope vL vR x φ a else 0
    | (a, ⟨1, _⟩), Sum.inl i => if a.succ = i then -segSlope vL vR x φ a else 0
    | (a, ⟨0, _⟩), Sum.inr b => if a.castSucc = interiorJointIdx b then 1 else 0
    | (a, ⟨1, _⟩), Sum.inr b => if a.succ = interiorJointIdx b then 1 else 0

/-- Block-diagonal segment quadratic-form matrix `Q` on `(Fin N × Fin 2)` with `2 × 2` blocks
`Δx_a * [[1/3, 1/6], [1/6, 1/3]]`. -/
def segTraceQuadMatrix {N : ℕ} (x : Fin (N + 1) → ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  Matrix.of fun r s ↦
    if r.1 = s.1 then
      segWidth x r.1 * (if r.2 = s.2 then (1 / 3 : ℝ) else (1 / 6 : ℝ))
    else 0

theorem segTraceQuadMatrix_def {N : ℕ} (x : Fin (N + 1) → ℝ) :
    segTraceQuadMatrix x = Matrix.of fun r s ↦
      if r.1 = s.1 then
        segWidth x r.1 * (if r.2 = s.2 then (1 / 3 : ℝ) else (1 / 6 : ℝ))
      else 0 := rfl

@[simp]
theorem segTraceQuadMatrix_apply {N : ℕ} (x : Fin (N + 1) → ℝ) (r s : Fin N × Fin 2) :
    segTraceQuadMatrix x r s =
      if r.1 = s.1 then
        segWidth x r.1 * (if r.2 = s.2 then (1 / 3 : ℝ) else (1 / 6 : ℝ))
      else 0 := rfl

theorem traceVelJacobian_mulVec {N : ℕ} (vL vR : ℝ) (x xdot : Fin (N + 1) → ℝ)
    (φ phidot : Fin (N - 1) → ℝ) (a : Fin N) :
    (traceVelJacobian vL vR x φ *ᵥ Sum.elim xdot phidot) (a, ⟨0, by omega⟩) =
      segVelTraceB vL vR x xdot φ phidot a ∧
    (traceVelJacobian vL vR x φ *ᵥ Sum.elim xdot phidot) (a, ⟨1, by omega⟩) =
      segVelTraceA vL vR x xdot φ phidot a := by
  have hphi_sum : ∀ j : Fin (N + 1),
      (∑ b : Fin (N - 1), (if j = interiorJointIdx b then (1 : ℝ) else 0) * phidot b) =
        jointPhiDot N phidot j := fun j ↦ by
    rw [jointPhiDot_def, jointPhi_def]
    split_ifs with h0 hN
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : j ≠ interiorJointIdx b := fun h ↦ by
        have hv : j.1 = b.1 + 1 := congrArg Fin.val h
        omega
      simp [hne]
    · let b₀ : Fin (N - 1) := ⟨j.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h0) hN⟩
      have hiff : ∀ b : Fin (N - 1), j = interiorJointIdx b ↔ b = b₀ := fun b ↦ by
        rw [Fin.ext_iff, Fin.ext_iff]
        dsimp [interiorJointIdx, b₀]
        omega
      have hterm : ∀ b : Fin (N - 1),
          (if j = interiorJointIdx b then (1 : ℝ) else 0) * phidot b =
            if b = b₀ then phidot b else 0 := fun b ↦ by
        simp only [hiff b]
        split_ifs <;> ring
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hjlt : j.1 < N + 1 := j.isLt
      have hblt : b.1 < N - 1 := b.isLt
      have hne : j ≠ interiorJointIdx b := fun h ↦ by
        have hv : j.1 = b.1 + 1 := congrArg Fin.val h
        omega
      simp [hne]
  constructor
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Matrix.of_apply, traceVelJacobian]
    have hx0 : (∑ i : Fin (N + 1),
        (if a.castSucc = i then -segSlope vL vR x φ a else 0) * xdot i) =
        -segSlope vL vR x φ a * xdot a.castSucc := by
      have hterm : ∀ i : Fin (N + 1),
          (if a.castSucc = i then -segSlope vL vR x φ a else 0) * xdot i =
            if a.castSucc = i then -segSlope vL vR x φ a * xdot i else 0 := fun i ↦ by
        split_ifs <;> ring
      simp_rw [hterm]
      simp
    rw [hx0, hphi_sum a.castSucc, segVelTraceB_def]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Matrix.of_apply, traceVelJacobian]
    have hx1 : (∑ i : Fin (N + 1),
        (if a.succ = i then -segSlope vL vR x φ a else 0) * xdot i) =
        -segSlope vL vR x φ a * xdot a.succ := by
      have hterm : ∀ i : Fin (N + 1),
          (if a.succ = i then -segSlope vL vR x φ a else 0) * xdot i =
            if a.succ = i then -segSlope vL vR x φ a * xdot i else 0 := fun i ↦ by
        split_ifs <;> ring
      simp_rw [hterm]
      simp
    rw [hx1, hphi_sum a.succ, segVelTraceA_def]
    ring

private lemma sum_eq_ite_mul {N : ℕ} (a : Fin N) (c : ℝ) (f : Fin N → ℝ) :
    (∑ b : Fin N, (if a = b then c else 0) * f b) = c * f a := by
  have h : ∀ b : Fin N, (if a = b then c else 0) * f b = if b = a then c * f b else 0 :=
    fun b ↦ by
      by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := fun h ↦ hab h.symm
        simp [hab, hba]
  simp_rw [h]
  simp

private def jacEntry {N : ℕ} (vL vR : ℝ) (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (a : Fin N) (k : Fin 2) : Fin (N + 1) ⊕ Fin (N - 1) → ℝ
  | Sum.inl i =>
      if (if k.1 = 0 then a.castSucc else a.succ) = i then -segSlope vL vR x φ a else 0
  | Sum.inr b =>
      if (if k.1 = 0 then a.castSucc else a.succ) = interiorJointIdx b then 1 else 0

private lemma traceVelJacobian_eq_jacEntry {N : ℕ} (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ)
    (a : Fin N) (k : Fin 2) (c : Fin (N + 1) ⊕ Fin (N - 1)) :
    traceVelJacobian vL vR x φ (a, k) c = jacEntry vL vR x φ a k c := by
  fin_cases k <;> rcases c with i | b <;> rfl

/-- **Exact matrix factorization `g^{XX} = J^T Q J`** of the `2N × 2N` moduli-space metric. -/
theorem moduliMetricMatrix_eq_transpose_mul {N : ℕ} (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) :
    moduliMetricMatrix vL vR x φ =
      (traceVelJacobian vL vR x φ)ᵀ * segTraceQuadMatrix x * traceVelJacobian vL vR x φ := by
  ext c₁ c₂
  have hrhs :
      ((traceVelJacobian vL vR x φ)ᵀ * segTraceQuadMatrix x * traceVelJacobian vL vR x φ) c₁ c₂ =
      ∑ a : Fin N, segWidth x a *
        ((jacEntry vL vR x φ a 0 c₁ * jacEntry vL vR x φ a 0 c₂ +
          jacEntry vL vR x φ a 1 c₁ * jacEntry vL vR x φ a 1 c₂) / 3 +
         (jacEntry vL vR x φ a 0 c₁ * jacEntry vL vR x φ a 1 c₂ +
          jacEntry vL vR x φ a 1 c₁ * jacEntry vL vR x φ a 0 c₂) / 6) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.isValue, traceVelJacobian_eq_jacEntry, segTraceQuadMatrix, Matrix.of_apply]
    simp_rw [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h01, h10, ↓reduceIte]
    have hcomm : ∀ (f : Fin N → Fin N → ℝ),
        (∑ b : Fin N, ∑ a : Fin N, f a b) = ∑ a : Fin N, ∑ b : Fin N, f a b :=
      fun f ↦ Finset.sum_comm
    rw [hcomm (fun a b ↦ jacEntry vL vR x φ a 0 c₁ *
          (if a = b then segWidth x a * (1 / 3 : ℝ) else 0) * jacEntry vL vR x φ b 0 c₂),
      hcomm (fun a b ↦ jacEntry vL vR x φ a 1 c₁ *
          (if a = b then segWidth x a * (1 / 6 : ℝ) else 0) * jacEntry vL vR x φ b 0 c₂),
      hcomm (fun a b ↦ jacEntry vL vR x φ a 0 c₁ *
          (if a = b then segWidth x a * (1 / 6 : ℝ) else 0) * jacEntry vL vR x φ b 1 c₂),
      hcomm (fun a b ↦ jacEntry vL vR x φ a 1 c₁ *
          (if a = b then segWidth x a * (1 / 3 : ℝ) else 0) * jacEntry vL vR x φ b 1 c₂)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hmul_ite : ∀ (u w : ℝ) (g : Fin N → ℝ),
        (∑ b : Fin N, u * (if a = b then w else 0) * g b) = u * w * g a := fun u w g ↦ by
      have h1 : ∀ b : Fin N, u * (if a = b then w else 0) * g b =
          (if a = b then u * w else 0) * g b := fun b ↦ by split_ifs <;> ring
      simp_rw [h1]
      exact sum_eq_ite_mul a (u * w) g
    rw [hmul_ite, hmul_ite, hmul_ite, hmul_ite]
    ring
  rw [hrhs]
  rcases c₁ with i₁ | b₁ <;> rcases c₂ with i₂ | b₂
  · simp only [moduliMetricMatrix, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, moduliMetricXX]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp [jacEntry]
    split_ifs <;> ring
  · simp only [moduliMetricMatrix, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, moduliMetricXPhiExt]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp [jacEntry]
    split_ifs <;> ring
  · simp only [moduliMetricMatrix, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, moduliMetricXPhiExt]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp [jacEntry]
    split_ifs <;> ring
  · simp only [moduliMetricMatrix, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
      moduliMetricPhiPhiExt]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp [jacEntry]

/-- **Symmetry of the moduli-space metric `(g^{XX})^T = g^{XX}`**. -/
theorem moduliMetricMatrix_transpose {N : ℕ} (vL vR : ℝ)
    (x : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) :
    (moduliMetricMatrix vL vR x φ)ᵀ = moduliMetricMatrix vL vR x φ := by
  ext c₁ c₂
  rcases c₁ with i₁ | b₁ <;> rcases c₂ with i₂ | b₂ <;>
    simp only [Matrix.transpose_apply, moduliMetricMatrix, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply]
  · rw [moduliMetricXX, moduliMetricXX]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  · rw [moduliMetricPhiPhiExt, moduliMetricPhiPhiExt]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring

/-- **Exact kinetic-energy metric identity**:
`(1 / 2) Ẋ^T g^{XX} Ẋ = T_M(x, ẋ, φ, φ̇)`. -/
theorem mechKineticEnergy_eq_quadForm {N : ℕ} (vL vR : ℝ)
    (x xdot : Fin (N + 1) → ℝ) (φ phidot : Fin (N - 1) → ℝ) :
    (1 / 2 : ℝ) *
        dotProduct (Sum.elim xdot phidot)
          (moduliMetricMatrix vL vR x φ *ᵥ Sum.elim xdot phidot) =
      mechKineticEnergy vL vR x xdot φ phidot := by
  rw [moduliMetricMatrix_eq_transpose_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  set w := traceVelJacobian vL vR x φ *ᵥ Sum.elim xdot phidot
  have hQ : dotProduct w (segTraceQuadMatrix x *ᵥ w) =
      ∑ a : Fin N, (segWidth x a / 3) *
        (w (a, 0) ^ 2 + w (a, 0) * w (a, 1) + w (a, 1) ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
      segTraceQuadMatrix, Matrix.of_apply]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h01, h10, ↓reduceIte]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h0 : (∑ b : Fin N,
        (if a = b then segWidth x a * (1 / 3 : ℝ) else 0) * w (b, 0) +
        ∑ b : Fin N,
        (if a = b then segWidth x a * (1 / 6 : ℝ) else 0) * w (b, 1)) =
        (segWidth x a / 3) * w (a, 0) + (segWidth x a / 6) * w (a, 1) := by
      rw [sum_eq_ite_mul a (segWidth x a * (1 / 3 : ℝ)) (fun b ↦ w (b, 0)),
        sum_eq_ite_mul a (segWidth x a * (1 / 6 : ℝ)) (fun b ↦ w (b, 1))]
      ring
    have h1 : (∑ b : Fin N,
        (if a = b then segWidth x a * (1 / 6 : ℝ) else 0) * w (b, 0) +
        ∑ b : Fin N,
        (if a = b then segWidth x a * (1 / 3 : ℝ) else 0) * w (b, 1)) =
        (segWidth x a / 6) * w (a, 0) + (segWidth x a / 3) * w (a, 1) := by
      rw [sum_eq_ite_mul a (segWidth x a * (1 / 6 : ℝ)) (fun b ↦ w (b, 0)),
        sum_eq_ite_mul a (segWidth x a * (1 / 3 : ℝ)) (fun b ↦ w (b, 1))]
      ring
    simp_rw [Finset.sum_add_distrib] at h0 h1 ⊢
    rw [h0, h1]
    ring
  rw [hQ, mechKineticEnergy_eq_traceForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hw := traceVelJacobian_mulVec vL vR x xdot φ phidot a
  have h0' : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  have h1' : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  rw [h0', h1'] at hw
  dsimp only [w]
  rw [hw.1, hw.2]
  ring

/-- **Positive semi-definiteness of `g^{XX}`**: whenever all segment widths are nonnegative
(`0 ≤ segWidth x a`), the moduli-space quadratic form `Ẋ^T g^{XX} Ẋ ≥ 0`. -/
theorem moduliMetricMatrix_quadForm_nonneg {N : ℕ} (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, 0 ≤ segWidth x a)
    (xdot : Fin (N + 1) → ℝ) (φ : Fin (N - 1) → ℝ) (phidot : Fin (N - 1) → ℝ) :
    0 ≤ dotProduct (Sum.elim xdot phidot)
      (moduliMetricMatrix vL vR x φ *ᵥ Sum.elim xdot phidot) := by
  have hkin := mechKineticEnergy_eq_quadForm vL vR x xdot φ phidot
  have hnonneg : 0 ≤ mechKineticEnergy vL vR x xdot φ phidot := by
    rw [mechKineticEnergy_eq_posForm]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    have ha := hx a
    positivity
  linarith

/-- **Strict positive definiteness of `g^{XX}` on the nonsingular moduli locus**:
when `0 < segWidth x a` for all `a`, the boundary segments are non-flat (`segJump ≠ 0` at `a = 0`
and `a = N - 1`), and adjacent segments are non-collinear (`k_{b+1} ≠ k_b`), `g^{XX}` is strictly
positive definite (`Ẋ^T g^{XX} Ẋ > 0` for all `Ẋ ≠ 0`). -/
theorem moduliMetricMatrix_quadForm_pos {N : ℕ} (hN : 0 < N) (vL vR : ℝ)
    {x : Fin (N + 1) → ℝ} (hx : ∀ a : Fin N, 0 < segWidth x a)
    {φ : Fin (N - 1) → ℝ}
    (hL : segJump vL vR φ ⟨0, hN⟩ ≠ 0)
    (hR : segJump vL vR φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ≠ 0)
    (hk : ∀ b : Fin (N - 1),
      segSlope vL vR x φ ⟨b.1 + 1, by omega⟩ ≠ segSlope vL vR x φ ⟨b.1, by omega⟩)
    (xdot : Fin (N + 1) → ℝ) (phidot : Fin (N - 1) → ℝ)
    (hne : Sum.elim xdot phidot ≠ 0) :
    0 < dotProduct (Sum.elim xdot phidot)
      (moduliMetricMatrix vL vR x φ *ᵥ Sum.elim xdot phidot) := by
  have hnonneg := moduliMetricMatrix_quadForm_nonneg vL vR (fun a ↦ (hx a).le) xdot φ phidot
  refine lt_of_le_of_ne hnonneg (fun hzero ↦ hne ?_)
  have hkin0 : mechKineticEnergy vL vR x xdot φ phidot = 0 := by
    linarith [mechKineticEnergy_eq_quadForm vL vR x xdot φ phidot]
  rw [mechKineticEnergy_eq_traceForm] at hkin0
  have hterm_nonneg : ∀ a ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ (segWidth x a / 6) *
        (segVelTraceA vL vR x xdot φ phidot a ^ 2 +
          segVelTraceA vL vR x xdot φ phidot a * segVelTraceB vL vR x xdot φ phidot a +
          segVelTraceB vL vR x xdot φ phidot a ^ 2) := fun a _ ↦ by
    have ha := hx a
    nlinarith [sq_nonneg (segVelTraceA vL vR x xdot φ phidot a +
      segVelTraceB vL vR x xdot φ phidot a / 2),
      sq_nonneg (segVelTraceB vL vR x xdot φ phidot a)]
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hkin0
  have htrace0 : ∀ a : Fin N,
      segVelTraceA vL vR x xdot φ phidot a = 0 ∧
      segVelTraceB vL vR x xdot φ phidot a = 0 := fun a ↦ by
    have ha0 := hterm0 a (Finset.mem_univ a)
    have hwa : 0 < segWidth x a := hx a
    have hquad0 : segVelTraceA vL vR x xdot φ phidot a ^ 2 +
        segVelTraceA vL vR x xdot φ phidot a * segVelTraceB vL vR x xdot φ phidot a +
        segVelTraceB vL vR x xdot φ phidot a ^ 2 = 0 := by
      nlinarith
    constructor <;> nlinarith [sq_nonneg (segVelTraceA vL vR x xdot φ phidot a),
      sq_nonneg (segVelTraceB vL vR x xdot φ phidot a),
      sq_nonneg (segVelTraceA vL vR x xdot φ phidot a + segVelTraceB vL vR x xdot φ phidot a)]
  have hphi0 : ∀ b : Fin (N - 1), phidot b = 0 := fun b ↦ by
    let aL : Fin N := ⟨b.1, by omega⟩
    let aR : Fin N := ⟨b.1 + 1, by omega⟩
    have hA := (htrace0 aL).1
    have hB := (htrace0 aR).2
    have hjA : jointPhiDot N phidot aL.succ = phidot b := by
      rw [jointPhiDot_def, jointPhi_def]
      have h1 : (aL.succ : Fin (N + 1)).1 ≠ 0 := by simp [aL]
      have h2 : (aL.succ : Fin (N + 1)).1 < N := by simp [aL]; omega
      have hsub : (⟨(aL.succ : Fin (N + 1)).1 - 1,
          Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h1) h2⟩ : Fin (N - 1)) = b := by
        ext; simp [aL]
      simp only [h1, h2, ↓reduceDIte, hsub]
    have hjB : jointPhiDot N phidot aR.castSucc = phidot b := by
      rw [jointPhiDot_def, jointPhi_def]
      have h1 : (aR.castSucc : Fin (N + 1)).1 ≠ 0 := by simp [aR]
      have h2 : (aR.castSucc : Fin (N + 1)).1 < N := by simp [aR]; omega
      have hsub : (⟨(aR.castSucc : Fin (N + 1)).1 - 1,
          Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h1) h2⟩ : Fin (N - 1)) = b := by
        ext; simp [aR]
      simp only [h1, h2, ↓reduceDIte, hsub]
    have hxa : aL.succ = aR.castSucc := by ext; simp [aL, aR]
    rw [segVelTraceA_def, hjA] at hA
    rw [segVelTraceB_def, hjB, ← hxa] at hB
    have hdiff : (segSlope vL vR x φ aR - segSlope vL vR x φ aL) * xdot aL.succ = 0 := by
      linarith
    have hxdot_mid : xdot aL.succ = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hk b))
    rw [hxdot_mid, mul_zero, sub_zero] at hA
    exact hA
  have hx0 : ∀ i : Fin (N + 1), xdot i = 0 := fun i ↦ by
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = (⟨0, hN⟩ : Fin N).castSucc := by ext; simp [hi0]
      have hB := (htrace0 ⟨0, hN⟩).2
      have hj0 : jointPhiDot N phidot (⟨0, hN⟩ : Fin N).castSucc = 0 := by
        rw [jointPhiDot_def, jointPhi_def]
        simp
      rw [segVelTraceB_def, hj0, zero_sub, neg_eq_zero, mul_eq_zero] at hB
      have hk0 : segSlope vL vR x φ ⟨0, hN⟩ ≠ 0 := by
        rw [segSlope_def]
        exact div_ne_zero hL (hx ⟨0, hN⟩).ne'
      rw [hi_eq]
      exact hB.resolve_left hk0
    · have hiN : i.1 - 1 < N := by omega
      let a : Fin N := ⟨i.1 - 1, hiN⟩
      have hi_eq : i = a.succ := by ext; simp [a]; omega
      have hA := (htrace0 a).1
      have hj_zero : jointPhiDot N phidot a.succ = 0 := by
        rw [jointPhiDot_def, jointPhi_def]
        split_ifs with h1 h2
        · rfl
        · exact hphi0 ⟨(a.succ : Fin (N + 1)).1 - 1,
            Nat.sub_lt_sub_right (Nat.pos_of_ne_zero h1) h2⟩
        · rfl
      rw [segVelTraceA_def, hj_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hA
      rcases hA with hka | hxa
      · by_cases haN : a = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
        · rw [haN] at hka
          have hkR : segSlope vL vR x φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ≠ 0 := by
            rw [segSlope_def]
            exact div_ne_zero hR (hx ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩).ne'
          exact absurd hka hkR
        · have ha_lt : a.1 < N - 1 := by
            have := a.isLt
            have : a.1 ≠ N - 1 := fun h ↦ haN (Fin.ext h)
            omega
          have hk_ne := hk ⟨a.1, ha_lt⟩
          have hB := (htrace0 ⟨a.1 + 1, by omega⟩).2
          have hjB : jointPhiDot N phidot (⟨a.1 + 1, by omega⟩ : Fin N).castSucc = 0 := by
            rw [jointPhiDot_def, jointPhi_def]
            split_ifs with h1 h2
            · rfl
            · exact hphi0 _
            · rfl
          rw [segVelTraceB_def, hjB, zero_sub, neg_eq_zero] at hB
          have hsame : (⟨a.1 + 1, by omega⟩ : Fin N).castSucc = a.succ := by
            ext; simp [a]
          have hk_pos : segSlope vL vR x φ ⟨a.1 + 1, by omega⟩ ≠ 0 := by
            intro hzero
            apply hk_ne
            rw [hzero]
            exact hka.symm
          have hx_pos := (mul_eq_zero.mp hB).resolve_left hk_pos
          rw [hi_eq, ← hsame]
          exact hx_pos
      · rw [hi_eq]; exact hxa
  ext c
  rcases c with i | b
  · exact hx0 i
  · exact hphi0 b

end FactorizationAndPositivity

end
end Papers.arxiv_2202_05675


