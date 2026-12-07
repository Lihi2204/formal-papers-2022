module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Tóth, Zsombor Molnár, Róbert Kovács,
   "Two-field mixed hp-finite elements for time-dependent problems in the refined theories of
   thermodynamics", arXiv:2209.08525 (v2), https://arxiv.org/abs/2209.08525. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod
public import Papers.arxiv_2209_08525.PureNeumannBlocks
public import Papers.arxiv_2209_08525.TransientAnalysis

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Pure-Neumann Implicit `θ`-Method Solvability and Discrete Energy Stability (Section 3)

This module formalizes under standard Lean axioms the implicit $\theta$-method time integration,
step-matrix invertibility, unique solvability (`∃!`), exact discrete energy balances, and
unconditional discrete energy stability (`0 ≤ θ`) for the Section 3 pure-Neumann MCV and GK
semidiscrete block systems (`q(t, 0) = \tilde{q}_0(t)`, `q(t, \ell) = \tilde{q}_\ell(t)`) of Balázs
Tóth, Zsombor Molnár, and Róbert Kovács, *Two-field mixed hp-finite elements for time-dependent
problems in the refined theories of thermodynamics* (`arXiv:2209.08525v2`).

## Main declarations

* Pure-Neumann implicit $\theta$-steps & step matrices: `mcvNeumannThetaStep`,
  `mcvNeumannPosThetaStep`, `gkNeumannThetaStep`, `gkNeumannPosThetaStep`,
  `mcvNeumannStepMatrix`, `mcvNeumannPosStepMatrix`, `gkNeumannStepMatrix`,
  `gkNeumannPosStepMatrix`, `mcvNeumannThetaStep_iff_dividedDiff`,
  `gkNeumannThetaStep_iff_dividedDiff`.
* Step-matrix positivity, bijectivity & unique solvability:
  `dotProduct_mcvNeumannPosStepMatrix_mulVec_pos`, `dotProduct_gkNeumannPosStepMatrix_mulVec_pos`,
  `mcvNeumannStepMatrix_mulVec_bijective`, `isUnit_mcvNeumannStepMatrix_det`,
  `gkNeumannStepMatrix_mulVec_bijective`, `isUnit_gkNeumannStepMatrix_det`,
  `existsUnique_mcvNeumannThetaStep`, `existsUnique_gkNeumannThetaStep`.
* Discrete energies & stability: `mcvNeumannDiscreteEnergy`, `gkNeumannDiscreteEnergy`,
  `mcvNeumannDiscreteEnergy_step_balance`, `mcvNeumannDiscreteEnergy_telescoping_le`,
  `gkNeumannDiscreteEnergy_step_balance_general`, `gkNeumannDiscreteEnergy_step_balance_homog`,
  `gkNeumannDiscreteEnergy_telescoping_le`.

## Source correspondence

* Section 3 (implicit $\theta$-method for pure-Neumann systems): `mcvNeumannThetaStep`,
  `gkNeumannThetaStep`, `mcvNeumannStepMatrix`, `gkNeumannStepMatrix`,
  `existsUnique_mcvNeumannThetaStep`, `existsUnique_gkNeumannThetaStep`,
  `mcvNeumannDiscreteEnergy_step_balance`, `gkNeumannDiscreteEnergy_step_balance_general`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08525

open Finset MeasureTheory Set
open scoped InnerProductSpace Matrix

section PureNeumannThetaIntegration

variable {n : ℕ} {nodes : Fin (n + 1) → ℝ} {ℓ : ℝ}

/-! ### Implicit `θ`-Method Step Equations and Step Matrices -/

/-- Implicit `θ`-method single time step for the pure-Neumann MCV semidiscrete block system. -/
@[expose] def mcvNeumannThetaStep (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ)
    (α_curr α_next : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    Prop :=
  mcvNeumannBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ (α_next - α_curr) +
      dt • (mcvNeumannBlockMatrixB lam hn hmesh p *ᵥ
        NumericalAnalysis.thetaWeight θ α_curr α_next) =
    dt • Sum.elim (neumannLoadVec lam hn hmesh p q₀ q_ℓ) 0

theorem mcvNeumannThetaStep_def (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ)
    (α_curr α_next : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    mcvNeumannThetaStep ρ cV τ lam dt θ hn hmesh p q₀ q_ℓ α_curr α_next ↔
      mcvNeumannBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ (α_next - α_curr) +
          dt • (mcvNeumannBlockMatrixB lam hn hmesh p *ᵥ
            NumericalAnalysis.thetaWeight θ α_curr α_next) =
        dt • Sum.elim (neumannLoadVec lam hn hmesh p q₀ q_ℓ) 0 := Iff.rfl

/-- Sign-flipped positive-energy form of `mcvNeumannThetaStep`. -/
@[expose] def mcvNeumannPosThetaStep (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ)
    (α_curr α_next : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    Prop :=
  mcvNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ (α_next - α_curr) +
      dt • (mcvNeumannDissBlockMatrixB lam hn hmesh p *ᵥ
        NumericalAnalysis.thetaWeight θ α_curr α_next) =
    dt • Sum.elim (-(neumannLoadVec lam hn hmesh p q₀ q_ℓ)) 0

theorem mcvNeumannPosThetaStep_def (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ)
    (α_curr α_next : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    mcvNeumannPosThetaStep ρ cV τ lam dt θ hn hmesh p q₀ q_ℓ α_curr α_next ↔
      mcvNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ (α_next - α_curr) +
          dt • (mcvNeumannDissBlockMatrixB lam hn hmesh p *ᵥ
            NumericalAnalysis.thetaWeight θ α_curr α_next) =
        dt • Sum.elim (-(neumannLoadVec lam hn hmesh p q₀ q_ℓ)) 0 := Iff.rfl

/-- Step-size-cleared implicit `θ`-method single time step for the pure-Neumann GK lifted system on
`HpConformingDOF ⊕ HpHomogBothDOF` with endpoint flux values `(q₀_curr, q_ℓ_curr)` and
`(q₀_next, q_ℓ_next)`. -/
@[expose] def gkNeumannThetaStep (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (q₀_curr q₀_next q_ℓ_curr q_ℓ_next : ℝ)
    (α_curr α_next :
      HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) : Prop :=
  let q₀_w := NumericalAnalysis.thetaWeight θ q₀_curr q₀_next
  let q_ℓ_w := NumericalAnalysis.thetaWeight θ q_ℓ_curr q_ℓ_next
  gkNeumannBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ (α_next - α_curr) +
      dt • (gkNeumannBlockMatrixB lam κ hn hmesh p *ᵥ
        NumericalAnalysis.thetaWeight θ α_curr α_next) =
    Sum.elim
      (dt • (neumannLoadVec lam hn hmesh p q₀_w q_ℓ_w - gkBcLoad1Vec lam hn hmesh p q₀_w q_ℓ_w))
      (-(gkBcLoad2TimeVec τ hn hmesh p (q₀_next - q₀_curr) (q_ℓ_next - q_ℓ_curr) +
        dt • gkBcLoad2SpaceVec κ hn hmesh p q₀_w q_ℓ_w))

theorem gkNeumannThetaStep_def (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (q₀_curr q₀_next q_ℓ_curr q_ℓ_next : ℝ)
    (α_curr α_next :
      HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    gkNeumannThetaStep ρ cV τ lam κ dt θ hn hmesh p q₀_curr q₀_next q_ℓ_curr q_ℓ_next α_curr
        α_next ↔
      let q₀_w := NumericalAnalysis.thetaWeight θ q₀_curr q₀_next
      let q_ℓ_w := NumericalAnalysis.thetaWeight θ q_ℓ_curr q_ℓ_next
      gkNeumannBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ (α_next - α_curr) +
          dt • (gkNeumannBlockMatrixB lam κ hn hmesh p *ᵥ
            NumericalAnalysis.thetaWeight θ α_curr α_next) =
        Sum.elim
          (dt • (neumannLoadVec lam hn hmesh p q₀_w q_ℓ_w -
            gkBcLoad1Vec lam hn hmesh p q₀_w q_ℓ_w))
          (-(gkBcLoad2TimeVec τ hn hmesh p (q₀_next - q₀_curr) (q_ℓ_next - q_ℓ_curr) +
            dt • gkBcLoad2SpaceVec κ hn hmesh p q₀_w q_ℓ_w)) := Iff.rfl

/-- Sign-flipped positive-energy form of `gkNeumannThetaStep`. -/
@[expose] def gkNeumannPosThetaStep (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (q₀_curr q₀_next q_ℓ_curr q_ℓ_next : ℝ)
    (α_curr α_next :
      HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) : Prop :=
  let q₀_w := NumericalAnalysis.thetaWeight θ q₀_curr q₀_next
  let q_ℓ_w := NumericalAnalysis.thetaWeight θ q_ℓ_curr q_ℓ_next
  gkNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ (α_next - α_curr) +
      dt • (gkNeumannDissBlockMatrixB lam κ hn hmesh p *ᵥ
        NumericalAnalysis.thetaWeight θ α_curr α_next) =
    Sum.elim
      (-(dt • (neumannLoadVec lam hn hmesh p q₀_w q_ℓ_w -
        gkBcLoad1Vec lam hn hmesh p q₀_w q_ℓ_w)))
      (-(gkBcLoad2TimeVec τ hn hmesh p (q₀_next - q₀_curr) (q_ℓ_next - q_ℓ_curr) +
        dt • gkBcLoad2SpaceVec κ hn hmesh p q₀_w q_ℓ_w))

theorem gkNeumannPosThetaStep_def (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (q₀_curr q₀_next q_ℓ_curr q_ℓ_next : ℝ)
    (α_curr α_next :
      HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    gkNeumannPosThetaStep ρ cV τ lam κ dt θ hn hmesh p q₀_curr q₀_next q_ℓ_curr q_ℓ_next α_curr
        α_next ↔
      let q₀_w := NumericalAnalysis.thetaWeight θ q₀_curr q₀_next
      let q_ℓ_w := NumericalAnalysis.thetaWeight θ q_ℓ_curr q_ℓ_next
      gkNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ (α_next - α_curr) +
          dt • (gkNeumannDissBlockMatrixB lam κ hn hmesh p *ᵥ
            NumericalAnalysis.thetaWeight θ α_curr α_next) =
        Sum.elim
          (-(dt • (neumannLoadVec lam hn hmesh p q₀_w q_ℓ_w -
            gkBcLoad1Vec lam hn hmesh p q₀_w q_ℓ_w)))
          (-(gkBcLoad2TimeVec τ hn hmesh p (q₀_next - q₀_curr) (q_ℓ_next - q_ℓ_curr) +
            dt • gkBcLoad2SpaceVec κ hn hmesh p q₀_w q_ℓ_w)) := Iff.rfl

private lemma smul_sumElim_zero' {α β : Type*} (c : ℝ) (d : α → ℝ) :
    c • Sum.elim d (0 : β → ℝ) = Sum.elim (c • d) (0 : β → ℝ) := by
  ext x; rcases x with i | j <;> simp

private lemma smul_sumElim_neg_zero' {α β : Type*} (c : ℝ) (d : α → ℝ) :
    c • Sum.elim (-d) (0 : β → ℝ) = Sum.elim (-(c • d)) (0 : β → ℝ) := by
  ext x; rcases x with i | j <;> simp

theorem mcvNeumannThetaStep_iff_pos (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ)
    (α_curr α_next : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    mcvNeumannThetaStep ρ cV τ lam dt θ hn hmesh p q₀ q_ℓ α_curr α_next ↔
      mcvNeumannPosThetaStep ρ cV τ lam dt θ hn hmesh p q₀ q_ℓ α_curr α_next := by
  rw [mcvNeumannThetaStep_def, mcvNeumannPosThetaStep_def, ← Matrix.mulVec_smul,
    ← Matrix.mulVec_smul, smul_sumElim_zero', smul_sumElim_neg_zero']
  exact (mcv_neumann_pos_block_matrix_eq_iff_block ρ cV τ lam hn hmesh p (α_next - α_curr)
    (dt • NumericalAnalysis.thetaWeight θ α_curr α_next)
    (dt • neumannLoadVec lam hn hmesh p q₀ q_ℓ) 0).symm

theorem gkNeumannThetaStep_iff_pos (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (q₀_curr q₀_next q_ℓ_curr q_ℓ_next : ℝ)
    (α_curr α_next :
      HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    gkNeumannThetaStep ρ cV τ lam κ dt θ hn hmesh p q₀_curr q₀_next q_ℓ_curr q_ℓ_next α_curr
        α_next ↔
      gkNeumannPosThetaStep ρ cV τ lam κ dt θ hn hmesh p q₀_curr q₀_next q_ℓ_curr q_ℓ_next α_curr
        α_next := by
  rw [gkNeumannThetaStep_def, gkNeumannPosThetaStep_def, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul]
  exact (gk_neumann_pos_block_matrix_eq_iff_block ρ cV τ lam κ hn hmesh p (α_next - α_curr)
    (dt • NumericalAnalysis.thetaWeight θ α_curr α_next) _ _).symm

private lemma block_step_iff_dividedDiff' {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ)
    {dt : ℝ} (hdt : dt ≠ 0) (z_diff z_w rhs : ι → ℝ) :
    A *ᵥ z_diff + dt • (B *ᵥ z_w) = dt • rhs ↔ A *ᵥ ((1 / dt) • z_diff) + B *ᵥ z_w = rhs := by
  have hmul : (1 / dt) • (A *ᵥ z_diff + dt • (B *ᵥ z_w)) =
      A *ᵥ ((1 / dt) • z_diff) + B *ᵥ z_w := by
    rw [smul_add, Matrix.mulVec_smul, smul_smul, one_div_mul_cancel hdt, one_smul]
  constructor
  · intro h; have h1 := congrArg ((1 / dt) • ·) h
    rwa [hmul, smul_smul, one_div_mul_cancel hdt, one_smul] at h1
  · intro h; have h1 := congrArg (dt • ·) h
    rwa [smul_add, Matrix.mulVec_smul, smul_smul, mul_one_div_cancel hdt, one_smul] at h1

theorem mcvNeumannThetaStep_iff_dividedDiff (ρ cV τ lam : ℝ) {dt : ℝ} (hdt : dt ≠ 0) (θ : ℝ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ)
    (α_curr α_next : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    mcvNeumannThetaStep ρ cV τ lam dt θ hn hmesh p q₀ q_ℓ α_curr α_next ↔
      mcvNeumannBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ ((1 / dt) • (α_next - α_curr)) +
          mcvNeumannBlockMatrixB lam hn hmesh p *ᵥ NumericalAnalysis.thetaWeight θ α_curr α_next =
        Sum.elim (neumannLoadVec lam hn hmesh p q₀ q_ℓ) 0 :=
  (mcvNeumannThetaStep_def ..).trans (block_step_iff_dividedDiff' _ _ hdt _ _ _)

theorem gkNeumannThetaStep_iff_dividedDiff (ρ cV τ lam κ : ℝ) {dt : ℝ} (hdt : dt ≠ 0) (θ : ℝ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (q₀_curr q₀_next q_ℓ_curr q_ℓ_next : ℝ)
    (α_curr α_next :
      HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    let q₀_w := NumericalAnalysis.thetaWeight θ q₀_curr q₀_next
    let q_ℓ_w := NumericalAnalysis.thetaWeight θ q_ℓ_curr q_ℓ_next
    gkNeumannThetaStep ρ cV τ lam κ dt θ hn hmesh p q₀_curr q₀_next q_ℓ_curr q_ℓ_next α_curr
        α_next ↔
      gkNeumannBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ ((1 / dt) • (α_next - α_curr)) +
          gkNeumannBlockMatrixB lam κ hn hmesh p *ᵥ NumericalAnalysis.thetaWeight θ α_curr α_next =
        Sum.elim
          (neumannLoadVec lam hn hmesh p q₀_w q_ℓ_w - gkBcLoad1Vec lam hn hmesh p q₀_w q_ℓ_w)
          (gkBcLoad2Vec τ κ hn hmesh p ((1 / dt) * (q₀_next - q₀_curr))
            ((1 / dt) * (q_ℓ_next - q_ℓ_curr)) q₀_w q_ℓ_w) := by
  intro q₀_w q_ℓ_w
  rw [gkNeumannThetaStep_def]
  dsimp only
  have hdt_rhs :
      Sum.elim
          (dt • (neumannLoadVec lam hn hmesh p q₀_w q_ℓ_w -
            gkBcLoad1Vec lam hn hmesh p q₀_w q_ℓ_w))
          (-(gkBcLoad2TimeVec τ hn hmesh p (q₀_next - q₀_curr) (q_ℓ_next - q_ℓ_curr) +
            dt • gkBcLoad2SpaceVec κ hn hmesh p q₀_w q_ℓ_w)) =
        dt • Sum.elim
          (neumannLoadVec lam hn hmesh p q₀_w q_ℓ_w - gkBcLoad1Vec lam hn hmesh p q₀_w q_ℓ_w)
          (gkBcLoad2Vec τ κ hn hmesh p ((1 / dt) * (q₀_next - q₀_curr))
            ((1 / dt) * (q_ℓ_next - q_ℓ_curr)) q₀_w q_ℓ_w) := by
    have htime : dt • gkBcLoad2TimeVec τ hn hmesh p ((1 / dt) * (q₀_next - q₀_curr))
          ((1 / dt) * (q_ℓ_next - q_ℓ_curr)) =
        gkBcLoad2TimeVec τ hn hmesh p (q₀_next - q₀_curr) (q_ℓ_next - q_ℓ_curr) := by
      rw [← gkBcLoad2TimeVec_smul, ← mul_assoc, mul_one_div_cancel hdt, one_mul,
        ← mul_assoc, mul_one_div_cancel hdt, one_mul]
    ext x; rcases x with i | k
    · simp
    · simp only [Sum.elim_inr, Pi.smul_apply, gkBcLoad2Vec_def, Pi.neg_apply, Pi.add_apply,
        smul_eq_mul]
      have htimek : dt * gkBcLoad2TimeVec τ hn hmesh p ((1 / dt) * (q₀_next - q₀_curr))
          ((1 / dt) * (q_ℓ_next - q_ℓ_curr)) k =
        gkBcLoad2TimeVec τ hn hmesh p (q₀_next - q₀_curr) (q_ℓ_next - q_ℓ_curr) k := by
        simpa only [Pi.smul_apply, smul_eq_mul] using congrFun htime k
      rw [mul_neg, mul_add, htimek]
  rw [hdt_rhs]
  exact block_step_iff_dividedDiff' _ _ hdt _ _ _

theorem gkNeumannThetaStep_homog (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α_curr α_next :
      HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    gkNeumannThetaStep ρ cV τ lam κ dt θ hn hmesh p 0 0 0 0 α_curr α_next ↔
      gkNeumannBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ (α_next - α_curr) +
          dt • (gkNeumannBlockMatrixB lam κ hn hmesh p *ᵥ
            NumericalAnalysis.thetaWeight θ α_curr α_next) = 0 := by
  rw [gkNeumannThetaStep_def, NumericalAnalysis.thetaWeight_def]
  simp only [smul_zero, add_zero, sub_zero, neumannLoadVec_zero, gkBcLoad1Vec_zero,
    gkBcLoad2TimeVec_zero, gkBcLoad2SpaceVec_zero, neg_zero, Sum.elim_zero_zero]

/-- Implicit pure-Neumann MCV step matrix. -/
@[expose] def mcvNeumannStepMatrix (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p))
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p)) ℝ :=
  mcvNeumannBlockMatrixA ρ cV τ lam hn hmesh p +
    (dt * ((1 + θ) / 2)) • mcvNeumannBlockMatrixB lam hn hmesh p

theorem mcvNeumannStepMatrix_def (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    mcvNeumannStepMatrix ρ cV τ lam dt θ hn hmesh p =
      mcvNeumannBlockMatrixA ρ cV τ lam hn hmesh p +
        (dt * ((1 + θ) / 2)) • mcvNeumannBlockMatrixB lam hn hmesh p := rfl

/-- Sign-flipped positive-energy pure-Neumann MCV step matrix. -/
@[expose] def mcvNeumannPosStepMatrix (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p))
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p)) ℝ :=
  mcvNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p +
    (dt * ((1 + θ) / 2)) • mcvNeumannDissBlockMatrixB lam hn hmesh p

theorem mcvNeumannPosStepMatrix_def (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    mcvNeumannPosStepMatrix ρ cV τ lam dt θ hn hmesh p =
      mcvNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p +
        (dt * ((1 + θ) / 2)) • mcvNeumannDissBlockMatrixB lam hn hmesh p := rfl

/-- Implicit pure-Neumann GK step matrix. -/
@[expose] def gkNeumannStepMatrix (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1))
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1)) ℝ :=
  gkNeumannBlockMatrixA ρ cV τ lam hn hmesh p +
    (dt * ((1 + θ) / 2)) • gkNeumannBlockMatrixB lam κ hn hmesh p

theorem gkNeumannStepMatrix_def (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    gkNeumannStepMatrix ρ cV τ lam κ dt θ hn hmesh p =
      gkNeumannBlockMatrixA ρ cV τ lam hn hmesh p +
        (dt * ((1 + θ) / 2)) • gkNeumannBlockMatrixB lam κ hn hmesh p := rfl

/-- Sign-flipped positive-energy pure-Neumann GK step matrix. -/
@[expose] def gkNeumannPosStepMatrix (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1))
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1)) ℝ :=
  gkNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p +
    (dt * ((1 + θ) / 2)) • gkNeumannDissBlockMatrixB lam κ hn hmesh p

theorem gkNeumannPosStepMatrix_def (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    gkNeumannPosStepMatrix ρ cV τ lam κ dt θ hn hmesh p =
      gkNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p +
        (dt * ((1 + θ) / 2)) • gkNeumannDissBlockMatrixB lam κ hn hmesh p := rfl

private lemma block_theta_eq_iff_stepMatrix' {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ)
    (dt θ : ℝ) (α_curr α_next rhs : ι → ℝ) :
    A *ᵥ (α_next - α_curr) + dt • (B *ᵥ NumericalAnalysis.thetaWeight θ α_curr α_next) =
        dt • rhs ↔
      (A + (dt * ((1 + θ) / 2)) • B) *ᵥ α_next =
        A *ᵥ α_curr - (dt * ((1 - θ) / 2)) • (B *ᵥ α_curr) + dt • rhs := by
  have hlhs : A *ᵥ (α_next - α_curr) +
      dt • (B *ᵥ NumericalAnalysis.thetaWeight θ α_curr α_next) =
      (A + (dt * ((1 + θ) / 2)) • B) *ᵥ α_next -
        (A *ᵥ α_curr - (dt * ((1 - θ) / 2)) • (B *ᵥ α_curr)) := by
    rw [Matrix.mulVec_sub, NumericalAnalysis.thetaWeight_def, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add, smul_smul, smul_smul,
      Matrix.add_mulVec, Matrix.smul_mulVec]; abel
  rw [hlhs, sub_eq_iff_eq_add']

private lemma block_theta_eq_iff_stepMatrix_rhs' {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ)
    (dt θ : ℝ) (α_curr α_next rhs_scaled : ι → ℝ) :
    A *ᵥ (α_next - α_curr) + dt • (B *ᵥ NumericalAnalysis.thetaWeight θ α_curr α_next) =
        rhs_scaled ↔
      (A + (dt * ((1 + θ) / 2)) • B) *ᵥ α_next =
        A *ᵥ α_curr - (dt * ((1 - θ) / 2)) • (B *ᵥ α_curr) + rhs_scaled := by
  have hlhs : A *ᵥ (α_next - α_curr) +
      dt • (B *ᵥ NumericalAnalysis.thetaWeight θ α_curr α_next) =
      (A + (dt * ((1 + θ) / 2)) • B) *ᵥ α_next -
        (A *ᵥ α_curr - (dt * ((1 - θ) / 2)) • (B *ᵥ α_curr)) := by
    rw [Matrix.mulVec_sub, NumericalAnalysis.thetaWeight_def, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add, smul_smul, smul_smul,
      Matrix.add_mulVec, Matrix.smul_mulVec]; abel
  rw [hlhs, sub_eq_iff_eq_add']

theorem mcvNeumannThetaStep_iff_stepMatrix (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ)
    (α_curr α_next : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    mcvNeumannThetaStep ρ cV τ lam dt θ hn hmesh p q₀ q_ℓ α_curr α_next ↔
      mcvNeumannStepMatrix ρ cV τ lam dt θ hn hmesh p *ᵥ α_next =
        mcvNeumannBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α_curr -
          (dt * ((1 - θ) / 2)) • (mcvNeumannBlockMatrixB lam hn hmesh p *ᵥ α_curr) +
          dt • Sum.elim (neumannLoadVec lam hn hmesh p q₀ q_ℓ) 0 :=
  (mcvNeumannThetaStep_def ..).trans (block_theta_eq_iff_stepMatrix' _ _ dt θ α_curr α_next _)

theorem gkNeumannThetaStep_iff_stepMatrix (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (q₀_curr q₀_next q_ℓ_curr q_ℓ_next : ℝ)
    (α_curr α_next :
      HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    let q₀_w := NumericalAnalysis.thetaWeight θ q₀_curr q₀_next
    let q_ℓ_w := NumericalAnalysis.thetaWeight θ q_ℓ_curr q_ℓ_next
    gkNeumannThetaStep ρ cV τ lam κ dt θ hn hmesh p q₀_curr q₀_next q_ℓ_curr q_ℓ_next α_curr
        α_next ↔
      gkNeumannStepMatrix ρ cV τ lam κ dt θ hn hmesh p *ᵥ α_next =
        gkNeumannBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α_curr -
          (dt * ((1 - θ) / 2)) • (gkNeumannBlockMatrixB lam κ hn hmesh p *ᵥ α_curr) +
          Sum.elim
            (dt • (neumannLoadVec lam hn hmesh p q₀_w q_ℓ_w -
              gkBcLoad1Vec lam hn hmesh p q₀_w q_ℓ_w))
            (-(gkBcLoad2TimeVec τ hn hmesh p (q₀_next - q₀_curr) (q_ℓ_next - q_ℓ_curr) +
              dt • gkBcLoad2SpaceVec κ hn hmesh p q₀_w q_ℓ_w)) :=
  (gkNeumannThetaStep_def ..).trans (block_theta_eq_iff_stepMatrix_rhs' _ _ dt θ α_curr α_next _)

/-! ### Step-Matrix Positivity, Bijectivity, and Unique Solvability -/

private lemma dotProduct_pos_of_posDef_add_nonneg' {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} {c : ℝ} (hc : 0 ≤ c) (hA : ∀ z ≠ 0, 0 < z ⬝ᵥ (A *ᵥ z))
    (hB : ∀ z, 0 ≤ z ⬝ᵥ (B *ᵥ z)) {z : ι → ℝ} (hz : z ≠ 0) :
    0 < z ⬝ᵥ ((A + c • B) *ᵥ z) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith [hA z hz, mul_nonneg hc (hB z)]

theorem dotProduct_mcvNeumannPosStepMatrix_mulVec_pos {ρ cV τ lam dt θ : ℝ}
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {z : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ} (hz : z ≠ 0) :
    0 < z ⬝ᵥ (mcvNeumannPosStepMatrix ρ cV τ lam dt θ hn hmesh p *ᵥ z) := by
  rw [mcvNeumannPosStepMatrix_def]
  refine dotProduct_pos_of_posDef_add_nonneg' (mul_nonneg hdt.le (by linarith))
    (fun w hw ↦ by simpa only [star_trivial] using
      (posDef_mcvNeumannPosBlockMatrixA hρ hcV hτ hlam hn hmesh p).dotProduct_mulVec_pos hw)
    (fun w ↦ by
      rw [show w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) from
          by ext x; rcases x with i | j <;> rfl,
        dotProduct_mcvNeumannDissBlockMatrixB_mulVec]
      simpa only [star_trivial] using
        (posDef_mcvConductivityMatrix hmesh p).posSemidef.dotProduct_mulVec_nonneg (w ∘ Sum.inr))
    hz

theorem dotProduct_gkNeumannPosStepMatrix_mulVec_pos {ρ cV τ lam dt θ : ℝ} (κ : ℝ)
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {z : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ}
    (hz : z ≠ 0) :
    0 < z ⬝ᵥ (gkNeumannPosStepMatrix ρ cV τ lam κ dt θ hn hmesh p *ᵥ z) := by
  rw [gkNeumannPosStepMatrix_def]
  refine dotProduct_pos_of_posDef_add_nonneg' (mul_nonneg hdt.le (by linarith))
    (fun w hw ↦ by simpa only [star_trivial] using
      (posDef_gkNeumannPosBlockMatrixA hρ hcV hτ hlam hn hmesh p).dotProduct_mulVec_pos hw)
    (fun w ↦ by
      rw [show w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) from
          by ext x; rcases x with i | j <;> rfl,
        dotProduct_gkNeumannDissBlockMatrixB_mulVec]
      simpa only [star_trivial] using
        (posDef_gkNeumannConductivityMatrix κ hn hmesh p).posSemidef.dotProduct_mulVec_nonneg
          (w ∘ Sum.inr))
    hz

private lemma mulVec_injective_of_dotProduct_pos' {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hpos : ∀ z ≠ 0, 0 < z ⬝ᵥ (M *ᵥ z)) : Function.Injective M.mulVec := by
  intro u v huv; by_contra hne
  have hzero : (u - v) ⬝ᵥ (M *ᵥ (u - v)) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero]
  exact (hpos (u - v) (sub_ne_zero.mpr hne)).ne' hzero

private lemma mulVec_bijective_of_injective' {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hinj : Function.Injective M.mulVec) : Function.Bijective M.mulVec :=
  ⟨hinj, LinearMap.injective_iff_surjective.mp (show Function.Injective M.mulVecLin from hinj)⟩

private lemma isUnit_det_of_mulVec_injective' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hinj : Function.Injective M.mulVec) : IsUnit M.det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  exact (Matrix.mulVec_injective_iff_isUnit).mp hinj

theorem row1SignFlipVec_mcvNeumannStepMatrix_mulVec (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (z : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    row1SignFlipVec (mcvNeumannStepMatrix ρ cV τ lam dt θ hn hmesh p *ᵥ z) =
      mcvNeumannPosStepMatrix ρ cV τ lam dt θ hn hmesh p *ᵥ z := by
  rw [mcvNeumannStepMatrix_def, mcvNeumannPosStepMatrix_def]
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
    ext x; rcases x with i | j <;> rfl
  ext x; rcases x with i | j
  · simp only [row1SignFlipVec_inl, Matrix.add_mulVec, Matrix.smul_mulVec,
      mcvNeumannBlockMatrixA_def, mcvNeumannBlockMatrixB_def,
      mcvNeumannPosBlockMatrixA_def, mcvNeumannDissBlockMatrixB_def]
    rw [hz]
    simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.neg_mulVec, zero_add, add_zero,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, Pi.smul_apply, Sum.elim_inl,
      negSpecificHeatNeumannMatrix_def, Matrix.smul_mulVec, neg_smul, Pi.neg_apply,
      smul_eq_mul]
    ring
  · simp only [row1SignFlipVec_inr, Matrix.add_mulVec, Matrix.smul_mulVec,
      mcvNeumannBlockMatrixA_def, mcvNeumannBlockMatrixB_def,
      mcvNeumannPosBlockMatrixA_def, mcvNeumannDissBlockMatrixB_def]
    rw [hz]
    simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add, Sum.elim_comp_inl,
      Sum.elim_comp_inr, Pi.add_apply, Pi.smul_apply, Sum.elim_inr]

theorem row1SignFlipVec_gkNeumannStepMatrix_mulVec (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (z : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    row1SignFlipVec (gkNeumannStepMatrix ρ cV τ lam κ dt θ hn hmesh p *ᵥ z) =
      gkNeumannPosStepMatrix ρ cV τ lam κ dt θ hn hmesh p *ᵥ z := by
  rw [gkNeumannStepMatrix_def, gkNeumannPosStepMatrix_def]
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
    ext x; rcases x with i | j <;> rfl
  ext x; rcases x with i | j
  · simp only [row1SignFlipVec_inl, Matrix.add_mulVec, Matrix.smul_mulVec,
      gkNeumannBlockMatrixA_def, gkNeumannBlockMatrixB_def,
      gkNeumannPosBlockMatrixA_def, gkNeumannDissBlockMatrixB_def]
    rw [hz]
    simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.neg_mulVec, zero_add, add_zero,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, Pi.smul_apply, Sum.elim_inl,
      negSpecificHeatNeumannMatrix_def, Matrix.smul_mulVec, neg_smul, Pi.neg_apply,
      smul_eq_mul]
    ring
  · simp only [row1SignFlipVec_inr, Matrix.add_mulVec, Matrix.smul_mulVec,
      gkNeumannBlockMatrixA_def, gkNeumannBlockMatrixB_def,
      gkNeumannPosBlockMatrixA_def, gkNeumannDissBlockMatrixB_def]
    rw [hz]
    simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add, Sum.elim_comp_inl,
      Sum.elim_comp_inr, Pi.add_apply, Pi.smul_apply, Sum.elim_inr]

theorem mcvNeumannStepMatrix_mulVec_bijective {ρ cV τ lam dt θ : ℝ}
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Function.Bijective (mcvNeumannStepMatrix ρ cV τ lam dt θ hn hmesh p).mulVec := by
  have hposBij := mulVec_bijective_of_injective' (mulVec_injective_of_dotProduct_pos' fun _ hz ↦
    dotProduct_mcvNeumannPosStepMatrix_mulVec_pos hρ hcV hτ hlam hdt hθ hn hmesh p hz)
  have hcomp : (mcvNeumannPosStepMatrix ρ cV τ lam dt θ hn hmesh p).mulVec =
      row1SignFlipVec ∘ (mcvNeumannStepMatrix ρ cV τ lam dt θ hn hmesh p).mulVec :=
    funext fun z ↦ (row1SignFlipVec_mcvNeumannStepMatrix_mulVec ρ cV τ lam dt θ hn hmesh p z).symm
  rw [hcomp] at hposBij
  exact (Function.Bijective.of_comp_iff' row1SignFlipVec_bijective _).mp hposBij

theorem isUnit_mcvNeumannStepMatrix_det {ρ cV τ lam dt θ : ℝ}
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    IsUnit (mcvNeumannStepMatrix ρ cV τ lam dt θ hn hmesh p).det :=
  isUnit_det_of_mulVec_injective'
    (mcvNeumannStepMatrix_mulVec_bijective hρ hcV hτ hlam hdt hθ hn hmesh p).injective

theorem gkNeumannStepMatrix_mulVec_bijective {ρ cV τ lam dt θ : ℝ} (κ : ℝ)
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Function.Bijective (gkNeumannStepMatrix ρ cV τ lam κ dt θ hn hmesh p).mulVec := by
  have hposBij := mulVec_bijective_of_injective' (mulVec_injective_of_dotProduct_pos' fun _ hz ↦
    dotProduct_gkNeumannPosStepMatrix_mulVec_pos κ hρ hcV hτ hlam hdt hθ hn hmesh p hz)
  have hcomp : (gkNeumannPosStepMatrix ρ cV τ lam κ dt θ hn hmesh p).mulVec =
      row1SignFlipVec ∘ (gkNeumannStepMatrix ρ cV τ lam κ dt θ hn hmesh p).mulVec :=
    funext fun z ↦ (row1SignFlipVec_gkNeumannStepMatrix_mulVec ρ cV τ lam κ dt θ hn hmesh p z).symm
  rw [hcomp] at hposBij
  exact (Function.Bijective.of_comp_iff' row1SignFlipVec_bijective _).mp hposBij

theorem isUnit_gkNeumannStepMatrix_det {ρ cV τ lam dt θ : ℝ} (κ : ℝ)
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    IsUnit (gkNeumannStepMatrix ρ cV τ lam κ dt θ hn hmesh p).det :=
  isUnit_det_of_mulVec_injective'
    (gkNeumannStepMatrix_mulVec_bijective κ hρ hcV hτ hlam hdt hθ hn hmesh p).injective

/-- Unique solvability of the pure-Neumann MCV implicit `θ`-method step for arbitrary RHS. -/
theorem existsUnique_mcvNeumannBlockThetaEq {ρ cV τ lam dt θ : ℝ}
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α_curr rhs : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    ∃! α_next, mcvNeumannBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ ((1 / dt) • (α_next - α_curr)) +
      mcvNeumannBlockMatrixB lam hn hmesh p *ᵥ NumericalAnalysis.thetaWeight θ α_curr α_next =
        rhs := by
  simp_rw [← block_step_iff_dividedDiff' _ _ hdt.ne', block_theta_eq_iff_stepMatrix']
  exact (mcvNeumannStepMatrix_mulVec_bijective hρ hcV hτ hlam hdt hθ hn hmesh p).existsUnique _

/-- Unique solvability of `mcvNeumannThetaStep` for all boundary heat fluxes `(q₀, q_ℓ)`. -/
theorem existsUnique_mcvNeumannThetaStep {ρ cV τ lam dt θ : ℝ}
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ)
    (α_curr : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    ∃! α_next, mcvNeumannThetaStep ρ cV τ lam dt θ hn hmesh p q₀ q_ℓ α_curr α_next := by
  simp_rw [mcvNeumannThetaStep_iff_stepMatrix]
  exact (mcvNeumannStepMatrix_mulVec_bijective hρ hcV hτ hlam hdt hθ hn hmesh p).existsUnique _

/-- Unique solvability of the pure-Neumann GK implicit `θ`-method step for arbitrary RHS. -/
theorem existsUnique_gkNeumannBlockThetaEq {ρ cV τ lam dt θ : ℝ} (κ : ℝ)
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α_curr rhs :
      HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    ∃! α_next, gkNeumannBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ ((1 / dt) • (α_next - α_curr)) +
      gkNeumannBlockMatrixB lam κ hn hmesh p *ᵥ NumericalAnalysis.thetaWeight θ α_curr α_next =
        rhs := by
  simp_rw [← block_step_iff_dividedDiff' _ _ hdt.ne', block_theta_eq_iff_stepMatrix']
  exact (gkNeumannStepMatrix_mulVec_bijective κ hρ hcV hτ hlam hdt hθ hn hmesh p).existsUnique _

/-- Unique solvability of `gkNeumannThetaStep` for all endpoint flux transitions
`(q₀_curr → q₀_next, q_ℓ_curr → q_ℓ_next)`. -/
theorem existsUnique_gkNeumannThetaStep {ρ cV τ lam dt θ : ℝ} (κ : ℝ)
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (q₀_curr q₀_next q_ℓ_curr q_ℓ_next : ℝ)
    (α_curr : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    ∃! α_next, gkNeumannThetaStep ρ cV τ lam κ dt θ hn hmesh p q₀_curr q₀_next q_ℓ_curr q_ℓ_next
      α_curr α_next := by
  simp_rw [gkNeumannThetaStep_iff_stepMatrix]
  exact (gkNeumannStepMatrix_mulVec_bijective κ hρ hcV hτ hlam hdt hθ hn hmesh p).existsUnique _

/-! ### Pure-Neumann Discrete Energies and Unconditional Energy Stability -/

/-- `L^2` temperature lift from pure-Neumann MCV block DOF vectors. -/
@[expose] def mcvNeumannTempL2 (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) →ₗ[ℝ] LebesgueL2 ℓ where
  toFun z := TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) (z ∘ Sum.inl))
  map_add' z₁ z₂ := by
    rw [show (z₁ + z₂) ∘ Sum.inl = z₁ ∘ Sum.inl + z₂ ∘ Sum.inl from rfl, map_add,
      ← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  map_smul' c z := by
    rw [show (c • z) ∘ Sum.inl = c • (z ∘ Sum.inl) from rfl, map_smul,
      ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]; rfl

/-- `L^2` heat-flux lift from pure-Neumann MCV block DOF vectors. -/
@[expose] def mcvNeumannFluxL2 (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) →ₗ[ℝ] LebesgueL2 ℓ where
  toFun z := hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) (z ∘ Sum.inr)
  map_add' z₁ z₂ := by
    rw [show (z₁ + z₂) ∘ Sum.inr = z₁ ∘ Sum.inr + z₂ ∘ Sum.inr from rfl, map_add]
  map_smul' c z := by
    rw [show (c • z) ∘ Sum.inr = c • (z ∘ Sum.inr) from rfl, map_smul]; rfl

/-- `L^2` temperature lift from pure-Neumann GK block DOF vectors. -/
@[expose] def gkNeumannTempL2 (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) →ₗ[ℝ]
      LebesgueL2 ℓ where
  toFun z := TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) (z ∘ Sum.inl))
  map_add' z₁ z₂ := by
    rw [show (z₁ + z₂) ∘ Sum.inl = z₁ ∘ Sum.inl + z₂ ∘ Sum.inl from rfl, map_add,
      ← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  map_smul' c z := by
    rw [show (c • z) ∘ Sum.inl = c • (z ∘ Sum.inl) from rfl, map_smul,
      ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]; rfl

/-- `L^2` interior heat-flux value lift from pure-Neumann GK block DOF vectors. -/
@[expose] def gkNeumannFluxIntL2 (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) →ₗ[ℝ]
      LebesgueL2 ℓ where
  toFun z := TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) (z ∘ Sum.inr))
  map_add' z₁ z₂ := by
    rw [show (z₁ + z₂) ∘ Sum.inr = z₁ ∘ Sum.inr + z₂ ∘ Sum.inr from rfl, map_add,
      ← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  map_smul' c z := by
    rw [show (c • z) ∘ Sum.inr = c • (z ∘ Sum.inr) from rfl, map_smul,
      ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]; rfl

/-- `L^2` interior heat-flux gradient lift from pure-Neumann GK block DOF vectors. -/
@[expose] def gkNeumannFluxIntGradL2 (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) →ₗ[ℝ]
      LebesgueL2 ℓ where
  toFun z := TauCeti.W1p.gradient (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) (z ∘ Sum.inr))
  map_add' z₁ z₂ := by
    rw [show (z₁ + z₂) ∘ Sum.inr = z₁ ∘ Sum.inr + z₂ ∘ Sum.inr from rfl, map_add,
      ← TauCeti.W1p.gradientL_apply, map_add, TauCeti.W1p.gradientL_apply,
      TauCeti.W1p.gradientL_apply]
  map_smul' c z := by
    rw [show (c • z) ∘ Sum.inr = c • (z ∘ Sum.inr) from rfl, map_smul,
      ← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]; rfl

/-- Discrete energy `(1 / 2) * α ⬝ᵥ (mcvNeumannPosBlockMatrixA *ᵥ α)` of a pure-Neumann MCV
state vector. -/
@[expose] def mcvNeumannDiscreteEnergy (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (α ⬝ᵥ (mcvNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α))

theorem mcvNeumannDiscreteEnergy_def (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    mcvNeumannDiscreteEnergy ρ cV τ lam hn hmesh p α =
      (1 / 2 : ℝ) * (α ⬝ᵥ (mcvNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α)) := rfl

/-- Discrete energy `(1 / 2) * α ⬝ᵥ (gkNeumannPosBlockMatrixA *ᵥ α)` of a pure-Neumann GK interior
state vector. -/
@[expose] def gkNeumannDiscreteEnergy (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (α ⬝ᵥ (gkNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α))

theorem gkNeumannDiscreteEnergy_def (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    gkNeumannDiscreteEnergy ρ cV τ lam hn hmesh p α =
      (1 / 2 : ℝ) * (α ⬝ᵥ (gkNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α)) := rfl

private lemma mcvNeumannPosBlockMatrixA_dot_eq_inner (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α₁ α₂ : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    α₁ ⬝ᵥ (mcvNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α₂) =
      lam * (ρ * cV) * ⟪mcvNeumannTempL2 hn hmesh p α₁, mcvNeumannTempL2 hn hmesh p α₂⟫_ℝ +
        τ * ⟪mcvNeumannFluxL2 hmesh p α₁, mcvNeumannFluxL2 hmesh p α₂⟫_ℝ := by
  rw [show α₁ = Sum.elim (α₁ ∘ Sum.inl) (α₁ ∘ Sum.inr) from
      by ext x; rcases x with i | j <;> rfl,
    show α₂ = Sum.elim (α₂ ∘ Sum.inl) (α₂ ∘ Sum.inr) from
      by ext x; rcases x with i | j <;> rfl]
  simp only [mcvNeumannTempL2, mcvNeumannFluxL2, LinearMap.coe_mk, AddHom.coe_mk,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  simpa only [omegaL2Inner_eq_inner] using
    dotProduct_mcvNeumannPosBlockMatrixA_mulVec ρ cV τ lam hn hmesh p _ _ _ _

private lemma gkNeumannPosBlockMatrixA_dot_eq_inner (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α₁ α₂ : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    α₁ ⬝ᵥ (gkNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α₂) =
      lam * (ρ * cV) * ⟪gkNeumannTempL2 hn hmesh p α₁, gkNeumannTempL2 hn hmesh p α₂⟫_ℝ +
        τ * ⟪gkNeumannFluxIntL2 hn hmesh p α₁, gkNeumannFluxIntL2 hn hmesh p α₂⟫_ℝ := by
  rw [show α₁ = Sum.elim (α₁ ∘ Sum.inl) (α₁ ∘ Sum.inr) from
      by ext x; rcases x with i | j <;> rfl,
    show α₂ = Sum.elim (α₂ ∘ Sum.inl) (α₂ ∘ Sum.inr) from
      by ext x; rcases x with i | j <;> rfl]
  simp only [gkNeumannTempL2, gkNeumannFluxIntL2, LinearMap.coe_mk, AddHom.coe_mk,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  simpa only [omegaL2Inner_eq_inner] using
    dotProduct_gkNeumannPosBlockMatrixA_mulVec ρ cV τ lam hn hmesh p _ _ _ _

theorem mcvNeumannDiscreteEnergy_nonneg {ρ cV τ lam : ℝ} (hρ : 0 < ρ) (hcV : 0 < cV)
    (hτ : 0 < τ) (hlam : 0 < lam) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    0 ≤ mcvNeumannDiscreteEnergy ρ cV τ lam hn hmesh p α := by
  rw [mcvNeumannDiscreteEnergy_def]
  have hnn : 0 ≤ α ⬝ᵥ (mcvNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α) := by
    simpa only [star_trivial] using
      (posDef_mcvNeumannPosBlockMatrixA hρ hcV hτ hlam hn hmesh p).posSemidef
        |>.dotProduct_mulVec_nonneg α
  exact mul_nonneg (by positivity) hnn

theorem mcvNeumannDiscreteEnergy_pos {ρ cV τ lam : ℝ} (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ)
    (hlam : 0 < lam) (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {α : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ} (hα : α ≠ 0) :
    0 < mcvNeumannDiscreteEnergy ρ cV τ lam hn hmesh p α := by
  rw [mcvNeumannDiscreteEnergy_def]
  exact mul_pos (by positivity) (by simpa only [star_trivial] using
    (posDef_mcvNeumannPosBlockMatrixA hρ hcV hτ hlam hn hmesh p).dotProduct_mulVec_pos hα)

theorem gkNeumannDiscreteEnergy_nonneg {ρ cV τ lam : ℝ} (hρ : 0 < ρ) (hcV : 0 < cV)
    (hτ : 0 < τ) (hlam : 0 < lam) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    0 ≤ gkNeumannDiscreteEnergy ρ cV τ lam hn hmesh p α := by
  rw [gkNeumannDiscreteEnergy_def]
  have hnn : 0 ≤ α ⬝ᵥ (gkNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α) := by
    simpa only [star_trivial] using
      (posDef_gkNeumannPosBlockMatrixA hρ hcV hτ hlam hn hmesh p).posSemidef
        |>.dotProduct_mulVec_nonneg α
  exact mul_nonneg (by positivity) hnn

theorem gkNeumannDiscreteEnergy_pos {ρ cV τ lam : ℝ} (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ)
    (hlam : 0 < lam) (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {α : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ}
    (hα : α ≠ 0) :
    0 < gkNeumannDiscreteEnergy ρ cV τ lam hn hmesh p α := by
  rw [gkNeumannDiscreteEnergy_def]
  exact mul_pos (by positivity) (by simpa only [star_trivial] using
    (posDef_gkNeumannPosBlockMatrixA hρ hcV hτ hlam hn hmesh p).dotProduct_mulVec_pos hα)

private lemma block_energy_theta_identity' {ι : Type*} [Fintype ι] {ℓ : ℝ}
    (A B : Matrix ι ι ℝ) (hAsymm : A.IsSymm) (T q : (ι → ℝ) →ₗ[ℝ] LebesgueL2 ℓ)
    (ρ cV τ lam dt θ : ℝ)
    (hAdot : ∀ u v, u ⬝ᵥ (A *ᵥ v) = lam * (ρ * cV) * ⟪T u, T v⟫_ℝ + τ * ⟪q u, q v⟫_ℝ)
    {α_curr α_next rhs_scaled : ι → ℝ}
    (hpos : A *ᵥ (α_next - α_curr) + dt • (B *ᵥ NumericalAnalysis.thetaWeight θ α_curr α_next) =
      rhs_scaled) :
    let α_w := NumericalAnalysis.thetaWeight θ α_curr α_next
    (1 / 2 : ℝ) * (α_next ⬝ᵥ (A *ᵥ α_next)) - (1 / 2 : ℝ) * (α_curr ⬝ᵥ (A *ᵥ α_curr)) +
        (θ / 2) * (lam * (ρ * cV) * ‖T α_next - T α_curr‖ ^ 2 + τ * ‖q α_next - q α_curr‖ ^ 2) +
        dt * (α_w ⬝ᵥ (B *ᵥ α_w)) = α_w ⬝ᵥ rhs_scaled := by
  intro α_w
  have hdot := congrArg (fun v ↦ α_w ⬝ᵥ v) hpos
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
  have hA_symm : α_w ⬝ᵥ (A *ᵥ (α_next - α_curr)) = (α_next - α_curr) ⬝ᵥ (A *ᵥ α_w) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hAsymm.eq]
  have hE : ∀ u, (1 / 2 : ℝ) * (u ⬝ᵥ (A *ᵥ u)) =
      (1 / 2 : ℝ) * (lam * (ρ * cV) * ‖T u‖ ^ 2 + τ * ‖q u‖ ^ 2) := fun u ↦ by
    rw [hAdot, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hA_inner : (α_next - α_curr) ⬝ᵥ (A *ᵥ α_w) =
      (1 / 2 : ℝ) * (α_next ⬝ᵥ (A *ᵥ α_next)) - (1 / 2 : ℝ) * (α_curr ⬝ᵥ (A *ᵥ α_curr)) +
        (θ / 2) * (lam * (ρ * cV) * ‖T α_next - T α_curr‖ ^ 2 +
          τ * ‖q α_next - q α_curr‖ ^ 2) := by
    rw [hAdot, map_sub, map_sub]
    dsimp only [α_w]
    rw [NumericalAnalysis.map_thetaWeight, NumericalAnalysis.map_thetaWeight,
      NumericalAnalysis.inner_sub_thetaWeight, NumericalAnalysis.inner_sub_thetaWeight,
      hE α_next, hE α_curr]; ring
  rw [hA_symm, hA_inner] at hdot; exact hdot

private lemma sumElim_dot_sumElim'' {α β : Type*} [Fintype α] [Fintype β]
    (a₁ a₂ : α → ℝ) (b₁ b₂ : β → ℝ) :
    Sum.elim a₁ b₁ ⬝ᵥ Sum.elim a₂ b₂ = a₁ ⬝ᵥ a₂ + b₁ ⬝ᵥ b₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Exact single-step discrete energy balance for the pure-Neumann MCV `θ`-method. -/
theorem mcvNeumannDiscreteEnergy_step_balance (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ)
    {α_curr α_next : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ}
    (hstep : mcvNeumannThetaStep ρ cV τ lam dt θ hn hmesh p q₀ q_ℓ α_curr α_next) :
    let α_w := NumericalAnalysis.thetaWeight θ α_curr α_next
    let T_w := hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) (α_w ∘ Sum.inl)
    mcvNeumannDiscreteEnergy ρ cV τ lam hn hmesh p α_next -
        mcvNeumannDiscreteEnergy ρ cV τ lam hn hmesh p α_curr +
      (θ / 2) * (lam * (ρ * cV) *
          ‖mcvNeumannTempL2 hn hmesh p α_next - mcvNeumannTempL2 hn hmesh p α_curr‖ ^ 2 +
        τ * ‖mcvNeumannFluxL2 hmesh p α_next - mcvNeumannFluxL2 hmesh p α_curr‖ ^ 2) +
      dt * ‖mcvNeumannFluxL2 hmesh p α_w‖ ^ 2 =
    dt * lam * (q₀ * leftTraceL (hmesh.lt_of_pos hn) T_w -
      q_ℓ * rightTraceL (hmesh.lt_of_pos hn) T_w) := by
  intro α_w T_w
  have hpos := (mcvNeumannThetaStep_iff_pos ρ cV τ lam dt θ hn hmesh p q₀ q_ℓ α_curr α_next).mp
    hstep
  rw [mcvNeumannPosThetaStep_def] at hpos
  have hid := block_energy_theta_identity' _ _
    (isSymm_mcvNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p)
    (mcvNeumannTempL2 hn hmesh p) (mcvNeumannFluxL2 hmesh p) ρ cV τ lam dt θ
    (mcvNeumannPosBlockMatrixA_dot_eq_inner ρ cV τ lam hn hmesh p) hpos
  have hα_w : α_w = Sum.elim (α_w ∘ Sum.inl) (α_w ∘ Sum.inr) := by
    ext x; rcases x with i | j <;> rfl
  have hB : α_w ⬝ᵥ (mcvNeumannDissBlockMatrixB lam hn hmesh p *ᵥ α_w) =
      ‖mcvNeumannFluxL2 hmesh p α_w‖ ^ 2 := by
    conv_lhs => rw [hα_w, dotProduct_mcvNeumannDissBlockMatrixB_mulVec,
      dotProduct_mcvConductivityMatrix_mulVec]
    rw [omegaL2Inner_eq_inner, real_inner_self_eq_norm_sq]; rfl
  have hrhs : α_w ⬝ᵥ (dt • Sum.elim (-(neumannLoadVec lam hn hmesh p q₀ q_ℓ)) 0) =
      dt * lam * (q₀ * leftTraceL (hmesh.lt_of_pos hn) T_w -
        q_ℓ * rightTraceL (hmesh.lt_of_pos hn) T_w) := by
    rw [dotProduct_smul, smul_eq_mul]
    conv_lhs => arg 2; rw [hα_w, sumElim_dot_sumElim'']
    rw [dotProduct_neg, dotProduct_neumannLoadVec, dotProduct_zero, add_zero]
    dsimp only [T_w]; ring
  dsimp only [α_w] at hB hrhs hid
  rw [← mcvNeumannDiscreteEnergy_def, ← mcvNeumannDiscreteEnergy_def, hB, hrhs] at hid
  linarith

theorem mcvNeumannDiscreteEnergy_step_le {ρ cV τ lam dt θ : ℝ}
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : 0 ≤ θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {α_curr α_next : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ}
    (hstep : mcvNeumannThetaStep ρ cV τ lam dt θ hn hmesh p 0 0 α_curr α_next) :
    mcvNeumannDiscreteEnergy ρ cV τ lam hn hmesh p α_next ≤
      mcvNeumannDiscreteEnergy ρ cV τ lam hn hmesh p α_curr := by
  have hbal := mcvNeumannDiscreteEnergy_step_balance ρ cV τ lam dt θ hn hmesh p 0 0 hstep
  simp only [zero_mul, sub_self, mul_zero] at hbal
  have : 0 ≤ (θ / 2) * (lam * (ρ * cV) *
      ‖mcvNeumannTempL2 hn hmesh p α_next - mcvNeumannTempL2 hn hmesh p α_curr‖ ^ 2 +
      τ * ‖mcvNeumannFluxL2 hmesh p α_next - mcvNeumannFluxL2 hmesh p α_curr‖ ^ 2) := by positivity
  have : 0 ≤ dt * ‖mcvNeumannFluxL2 hmesh p
      (NumericalAnalysis.thetaWeight θ α_curr α_next)‖ ^ 2 := by positivity
  linarith

theorem mcvNeumannDiscreteEnergy_telescoping_le {ρ cV τ lam dt θ : ℝ}
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : 0 ≤ θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {α : ℕ → HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ}
    (hsteps : ∀ k, mcvNeumannThetaStep ρ cV τ lam dt θ hn hmesh p 0 0 (α k) (α (k + 1))) (N : ℕ) :
    mcvNeumannDiscreteEnergy ρ cV τ lam hn hmesh p (α N) ≤
      mcvNeumannDiscreteEnergy ρ cV τ lam hn hmesh p (α 0) := by
  induction N with
  | zero => exact le_rfl
  | succ k ih =>
    exact (mcvNeumannDiscreteEnergy_step_le hρ hcV hτ hlam hdt hθ hn hmesh p (hsteps k)).trans ih

/-- Exact single-step discrete energy balance for the general boundary-driven pure-Neumann GK
`θ`-method. -/
theorem gkNeumannDiscreteEnergy_step_balance_general (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (q₀_curr q₀_next q_ℓ_curr q_ℓ_next : ℝ)
    {α_curr α_next :
      HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ}
    (hstep : gkNeumannThetaStep ρ cV τ lam κ dt θ hn hmesh p
      q₀_curr q₀_next q_ℓ_curr q_ℓ_next α_curr α_next) :
    let α_w := NumericalAnalysis.thetaWeight θ α_curr α_next
    let q₀_w := NumericalAnalysis.thetaWeight θ q₀_curr q₀_next
    let q_ℓ_w := NumericalAnalysis.thetaWeight θ q_ℓ_curr q_ℓ_next
    let T_w := hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) (α_w ∘ Sum.inl)
    let q_bc_w := gkBoundaryLiftSobolevH1 hn hmesh p q₀_w q_ℓ_w
    let q_bc_diff := gkBoundaryLiftSobolevH1 hn hmesh p (q₀_next - q₀_curr) (q_ℓ_next - q_ℓ_curr)
    gkNeumannDiscreteEnergy ρ cV τ lam hn hmesh p α_next -
        gkNeumannDiscreteEnergy ρ cV τ lam hn hmesh p α_curr +
      (θ / 2) * (lam * (ρ * cV) *
          ‖gkNeumannTempL2 hn hmesh p α_next - gkNeumannTempL2 hn hmesh p α_curr‖ ^ 2 +
        τ * ‖gkNeumannFluxIntL2 hn hmesh p α_next - gkNeumannFluxIntL2 hn hmesh p α_curr‖ ^ 2) +
      dt * (‖gkNeumannFluxIntL2 hn hmesh p α_w‖ ^ 2 +
        κ ^ 2 * ‖gkNeumannFluxIntGradL2 hn hmesh p α_w‖ ^ 2) =
    dt * (lam * (q₀_w * leftTraceL (hmesh.lt_of_pos hn) T_w -
          q_ℓ_w * rightTraceL (hmesh.lt_of_pos hn) T_w +
        omegaL2Inner (TauCeti.W1p.value q_bc_w) (TauCeti.W1p.gradient T_w))) -
      (τ * omegaL2Inner (TauCeti.W1p.value q_bc_diff) (gkNeumannFluxIntL2 hn hmesh p α_w) +
        dt * (omegaL2Inner (TauCeti.W1p.value q_bc_w) (gkNeumannFluxIntL2 hn hmesh p α_w) +
          κ ^ 2 * omegaL2Inner (TauCeti.W1p.gradient q_bc_w)
            (gkNeumannFluxIntGradL2 hn hmesh p α_w))) := by
  intro α_w q₀_w q_ℓ_w T_w q_bc_w q_bc_diff
  have hpos := (gkNeumannThetaStep_iff_pos ρ cV τ lam κ dt θ hn hmesh p
    q₀_curr q₀_next q_ℓ_curr q_ℓ_next α_curr α_next).mp hstep
  rw [gkNeumannPosThetaStep_def] at hpos
  have hid := block_energy_theta_identity' _ _
    (isSymm_gkNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p)
    (gkNeumannTempL2 hn hmesh p) (gkNeumannFluxIntL2 hn hmesh p) ρ cV τ lam dt θ
    (gkNeumannPosBlockMatrixA_dot_eq_inner ρ cV τ lam hn hmesh p) hpos
  have hα_w : α_w = Sum.elim (α_w ∘ Sum.inl) (α_w ∘ Sum.inr) := by
    ext x; rcases x with i | j <;> rfl
  have hB : α_w ⬝ᵥ (gkNeumannDissBlockMatrixB lam κ hn hmesh p *ᵥ α_w) =
      ‖gkNeumannFluxIntL2 hn hmesh p α_w‖ ^ 2 +
        κ ^ 2 * ‖gkNeumannFluxIntGradL2 hn hmesh p α_w‖ ^ 2 := by
    conv_lhs => rw [hα_w, dotProduct_gkNeumannDissBlockMatrixB_mulVec,
      dotProduct_gkNeumannConductivityMatrix_mulVec]
    simp only [gkNeumannFluxIntL2, gkNeumannFluxIntGradL2, LinearMap.coe_mk, AddHom.coe_mk,
      omegaL2Inner_eq_inner, real_inner_self_eq_norm_sq]
  have hrhs : α_w ⬝ᵥ Sum.elim
        (-(dt • (neumannLoadVec lam hn hmesh p q₀_w q_ℓ_w -
          gkBcLoad1Vec lam hn hmesh p q₀_w q_ℓ_w)))
        (-(gkBcLoad2TimeVec τ hn hmesh p (q₀_next - q₀_curr) (q_ℓ_next - q_ℓ_curr) +
          dt • gkBcLoad2SpaceVec κ hn hmesh p q₀_w q_ℓ_w)) =
      dt * (lam * (q₀_w * leftTraceL (hmesh.lt_of_pos hn) T_w -
            q_ℓ_w * rightTraceL (hmesh.lt_of_pos hn) T_w +
          omegaL2Inner (TauCeti.W1p.value q_bc_w) (TauCeti.W1p.gradient T_w))) -
        (τ * omegaL2Inner (TauCeti.W1p.value q_bc_diff) (gkNeumannFluxIntL2 hn hmesh p α_w) +
          dt * (omegaL2Inner (TauCeti.W1p.value q_bc_w) (gkNeumannFluxIntL2 hn hmesh p α_w) +
            κ ^ 2 * omegaL2Inner (TauCeti.W1p.gradient q_bc_w)
              (gkNeumannFluxIntGradL2 hn hmesh p α_w))) := by
    conv_lhs => rw [hα_w, sumElim_dot_sumElim'']
    rw [dotProduct_neg, dotProduct_smul, dotProduct_sub, smul_eq_mul, dotProduct_neumannLoadVec,
      dotProduct_gkBcLoad1Vec, dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_gkBcLoad2TimeVec, dotProduct_gkBcLoad2SpaceVec]
    simp only [T_w, q_bc_w, q_bc_diff, gkNeumannFluxIntL2, gkNeumannFluxIntGradL2,
      LinearMap.coe_mk, AddHom.coe_mk]
    ring
  dsimp only [α_w] at hB hrhs hid
  rw [← gkNeumannDiscreteEnergy_def, ← gkNeumannDiscreteEnergy_def, hB, hrhs] at hid
  linarith

/-- Homogeneous (`q₀ = q_ℓ = 0`) specialization of `gkNeumannDiscreteEnergy_step_balance_general`.
-/
theorem gkNeumannDiscreteEnergy_step_balance_homog (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {α_curr α_next :
      HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ}
    (hstep : gkNeumannThetaStep ρ cV τ lam κ dt θ hn hmesh p 0 0 0 0 α_curr α_next) :
    let α_w := NumericalAnalysis.thetaWeight θ α_curr α_next
    gkNeumannDiscreteEnergy ρ cV τ lam hn hmesh p α_next -
        gkNeumannDiscreteEnergy ρ cV τ lam hn hmesh p α_curr +
      (θ / 2) * (lam * (ρ * cV) *
          ‖gkNeumannTempL2 hn hmesh p α_next - gkNeumannTempL2 hn hmesh p α_curr‖ ^ 2 +
        τ * ‖gkNeumannFluxIntL2 hn hmesh p α_next - gkNeumannFluxIntL2 hn hmesh p α_curr‖ ^ 2) +
      dt * (‖gkNeumannFluxIntL2 hn hmesh p α_w‖ ^ 2 +
        κ ^ 2 * ‖gkNeumannFluxIntGradL2 hn hmesh p α_w‖ ^ 2) = 0 := by
  have hbal := gkNeumannDiscreteEnergy_step_balance_general ρ cV τ lam κ dt θ hn hmesh p 0 0 0 0
    hstep
  have htw : NumericalAnalysis.thetaWeight θ (0 : ℝ) 0 = 0 := by
    rw [NumericalAnalysis.thetaWeight_def]; simp
  simp only [htw, sub_self, gkBoundaryLiftSobolevH1_zero, ← TauCeti.W1p.valueL_apply,
    ← TauCeti.W1p.gradientL_apply, map_zero, zero_mul, omegaL2Inner_eq_inner, inner_zero_left,
    add_zero, mul_zero] at hbal
  exact hbal

theorem gkNeumannDiscreteEnergy_step_le {ρ cV τ lam dt θ : ℝ} (κ : ℝ)
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : 0 ≤ θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {α_curr α_next :
      HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ}
    (hstep : gkNeumannThetaStep ρ cV τ lam κ dt θ hn hmesh p 0 0 0 0 α_curr α_next) :
    gkNeumannDiscreteEnergy ρ cV τ lam hn hmesh p α_next ≤
      gkNeumannDiscreteEnergy ρ cV τ lam hn hmesh p α_curr := by
  have hbal := gkNeumannDiscreteEnergy_step_balance_homog ρ cV τ lam κ dt θ hn hmesh p hstep
  have : 0 ≤ (θ / 2) * (lam * (ρ * cV) *
      ‖gkNeumannTempL2 hn hmesh p α_next - gkNeumannTempL2 hn hmesh p α_curr‖ ^ 2 +
      τ * ‖gkNeumannFluxIntL2 hn hmesh p α_next - gkNeumannFluxIntL2 hn hmesh p α_curr‖ ^ 2) := by
    positivity
  have : 0 ≤ dt * (‖gkNeumannFluxIntL2 hn hmesh p
      (NumericalAnalysis.thetaWeight θ α_curr α_next)‖ ^ 2 +
      κ ^ 2 * ‖gkNeumannFluxIntGradL2 hn hmesh p
        (NumericalAnalysis.thetaWeight θ α_curr α_next)‖ ^ 2) := by positivity
  linarith

theorem gkNeumannDiscreteEnergy_telescoping_le {ρ cV τ lam dt θ : ℝ} (κ : ℝ)
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : 0 ≤ θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {α : ℕ → HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ}
    (hsteps : ∀ k, gkNeumannThetaStep ρ cV τ lam κ dt θ hn hmesh p 0 0 0 0 (α k) (α (k + 1)))
    (N : ℕ) :
    gkNeumannDiscreteEnergy ρ cV τ lam hn hmesh p (α N) ≤
      gkNeumannDiscreteEnergy ρ cV τ lam hn hmesh p (α 0) := by
  induction N with
  | zero => exact le_rfl
  | succ k ih =>
    exact (gkNeumannDiscreteEnergy_step_le κ hρ hcV hτ hlam hdt hθ hn hmesh p (hsteps k)).trans ih

end PureNeumannThetaIntegration

end Papers.arxiv_2209_08525
end
