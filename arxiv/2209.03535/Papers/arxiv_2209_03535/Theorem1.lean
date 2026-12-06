module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Taewan Kim, Purnanand Elango, and Behcet Acikmese, "Joint Synthesis of Trajectory and Controlled
Invariant Funnel for Discrete-time Systems with Locally Lipschitz Nonlinearities",
arXiv:2209.03535v3, https://arxiv.org/abs/2209.03535v3.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2209_03535.Ellipsoids

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Lyapunov Contraction Condition, LMI Sufficiency (Theorem 1), and Funnel SDP

Formalization of Sections 3.2.2 and 3.2.3 and Theorem 1 of Taewan Kim, Purnanand Elango, and
Behcet Acikmese, *Joint Synthesis of Trajectory and Controlled Invariant Funnel for Discrete-time
Systems with Locally Lipschitz Nonlinearities* (`arXiv:2209.03535`).

## Source correspondence

Anchored to `wileyNJD-AMA.tex` (`arXiv:2209.03535v3`):
- Section 3.2.2, Eqs. (15)–(16c) (lines 426–437): `lyapunovValue`,
  `SatisfiesLyapunovConditionStep`, `SatisfiesLyapunovCondition`.
- Section 3.2.2, Theorem 1 and Eq. (17) (lines 440–516): `funnelLMIMatrix`,
  `lyapunovSProcedureMatrix`, `funnelLMIMatrix_posSemidef_iff_sProcedure`,
  `lyapunovConditionStep_of_lmi`, `lyapunovCondition_of_lmi` (proved without restricting `α` to
  `(0, 1]`).
- Section 3.2.3, Eqs. (20b)–(20k) (lines 547–575):
  `matrixFrobeniusNorm`, `funnelTrustRegionCost`, `funnelUpdateCost`, `funnelStateConstraintLMI`,
  `funnelInputConstraintLMI`, `IsFunnelSDPFeasible`,
  `IsFunnelSDPFeasible.satisfiesLyapunovAndInputAndBoundary`,
  `IsFunnelSDPFeasible.satisfiesPolytopeFeasibility`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_03535

open scoped Matrix MatrixOrder InnerProductSpace Pointwise

section LyapunovLMI

variable {nx nu nw np nq : ℕ}

private lemma dotProduct_sumElim {α β : Type*} [Fintype α] [Fintype β]
    (u₁ : α → ℝ) (u₂ : β → ℝ) (v₁ : α → ℝ) (v₂ : β → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Quadratic Lyapunov function $V(Q, \eta) = \eta^\top Q^{-1} \eta$ (`eq:Lyapunov_function`). -/
def lyapunovValue (Q : Matrix (Fin nx) (Fin nx) ℝ) (η : EuclideanSpace ℝ (Fin nx)) : ℝ :=
  ⟪η, Q⁻¹.toEuclideanLin η⟫_ℝ

/-- Definitional expansion of `lyapunovValue`. -/
lemma lyapunovValue_def (Q : Matrix (Fin nx) (Fin nx) ℝ) (η : EuclideanSpace ℝ (Fin nx)) :
    lyapunovValue Q η = ⟪η, Q⁻¹.toEuclideanLin η⟫_ℝ := by rfl

/-- Coordinate dot-product form of `lyapunovValue`. -/
theorem lyapunovValue_eq_dotProduct (Q : Matrix (Fin nx) (Fin nx) ℝ)
    (η : EuclideanSpace ℝ (Fin nx)) :
    lyapunovValue Q η = η.ofLp ⬝ᵥ Q⁻¹ *ᵥ η.ofLp := by
  rw [lyapunovValue_def, Matrix.inner_toEuclideanLin_eq_dotProduct]

/-- Relation between `lyapunovValue` and `scaledEllipsoid`. -/
lemma mem_scaledEllipsoid_iff_lyapunovValue {Q : Matrix (Fin nx) (Fin nx) ℝ} {β : ℝ}
    {η : EuclideanSpace ℝ (Fin nx)} :
    η ∈ scaledEllipsoid Q β ↔ lyapunovValue Q η ≤ β := by
  rw [mem_scaledEllipsoid_iff, lyapunovValue_def]

/-- Relation between `lyapunovValue` and `stateEllipsoid`. -/
lemma mem_stateEllipsoid_iff_lyapunovValue {Q : Matrix (Fin nx) (Fin nx) ℝ}
    {η : EuclideanSpace ℝ (Fin nx)} :
    η ∈ stateEllipsoid Q ↔ lyapunovValue Q η ≤ 1 := by
  rw [mem_stateEllipsoid_iff, lyapunovValue_def]

/-- Nonnegativity of `lyapunovValue` when `Q` is positive definite. -/
theorem lyapunovValue_nonneg {Q : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosDef)
    (η : EuclideanSpace ℝ (Fin nx)) : 0 ≤ lyapunovValue Q η := by
  rw [lyapunovValue_eq_dotProduct]
  simpa only [star_trivial] using hQ.inv.posSemidef.dotProduct_mulVec_nonneg η.ofLp

/-- Single-step quadratic stability / Lyapunov contraction condition (`eq:Lyapunov_condition`) at
step `k`: for every state deviation `η`, nonlinearity deviation `δp`, and disturbance `w`
satisfying `‖δp‖ ≤ γ * ‖(C + D * K) η + G w‖` and `lyapunovValue Q η ≥ ‖w‖ ^ 2`, the next state
`η' = (A + B * K) η + F w + E δp` satisfies `lyapunovValue Qnext η' ≤ α * lyapunovValue Q η`. -/
def SatisfiesLyapunovConditionStep
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (E : Matrix (Fin nx) (Fin np) ℝ) (F : Matrix (Fin nx) (Fin nw) ℝ)
    (C : Matrix (Fin nq) (Fin nx) ℝ) (D : Matrix (Fin nq) (Fin nu) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ) (Q Qnext : Matrix (Fin nx) (Fin nx) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (α γ : ℝ) : Prop :=
  ∀ (η : EuclideanSpace ℝ (Fin nx)) (δp : EuclideanSpace ℝ (Fin np))
    (w : EuclideanSpace ℝ (Fin nw)),
    ‖δp‖ ≤ γ * ‖(C + D * K).toEuclideanLin η + G.toEuclideanLin w‖ →
    ‖w‖ ^ 2 ≤ lyapunovValue Q η →
    lyapunovValue Qnext
      ((A + B * K).toEuclideanLin η + F.toEuclideanLin w + E.toEuclideanLin δp) ≤
      α * lyapunovValue Q η

/-- Definitional expansion of `SatisfiesLyapunovConditionStep`. -/
lemma satisfiesLyapunovConditionStep_def
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (E : Matrix (Fin nx) (Fin np) ℝ) (F : Matrix (Fin nx) (Fin nw) ℝ)
    (C : Matrix (Fin nq) (Fin nx) ℝ) (D : Matrix (Fin nq) (Fin nu) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ) (Q Qnext : Matrix (Fin nx) (Fin nx) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (α γ : ℝ) :
    SatisfiesLyapunovConditionStep A B E F C D G Q Qnext K α γ ↔
      ∀ (η : EuclideanSpace ℝ (Fin nx)) (δp : EuclideanSpace ℝ (Fin np))
        (w : EuclideanSpace ℝ (Fin nw)),
        ‖δp‖ ≤ γ * ‖(C + D * K).toEuclideanLin η + G.toEuclideanLin w‖ →
        ‖w‖ ^ 2 ≤ lyapunovValue Q η →
        lyapunovValue Qnext
          ((A + B * K).toEuclideanLin η + F.toEuclideanLin w + E.toEuclideanLin δp) ≤
          α * lyapunovValue Q η := by exact Iff.rfl

/-- Full-horizon quadratic stability condition (`eq:Lyapunov_condition`) across all steps
`k : Fin N`. -/
def SatisfiesLyapunovCondition (N : ℕ)
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (E : Fin N → Matrix (Fin nx) (Fin np) ℝ) (F : Fin N → Matrix (Fin nx) (Fin nw) ℝ)
    (C : Fin N → Matrix (Fin nq) (Fin nx) ℝ) (D : Fin N → Matrix (Fin nq) (Fin nu) ℝ)
    (G : Fin N → Matrix (Fin nq) (Fin nw) ℝ) (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (K : Fin N → Matrix (Fin nu) (Fin nx) ℝ) (α : ℝ) (γ : Fin N → ℝ) : Prop :=
  ∀ k : Fin N,
    SatisfiesLyapunovConditionStep (A k) (B k) (E k) (F k) (C k) (D k) (G k)
      (Q k.castSucc) (Q k.succ) (K k) α (γ k)

/-- Definitional expansion of `SatisfiesLyapunovCondition`. -/
lemma satisfiesLyapunovCondition_def (N : ℕ)
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (E : Fin N → Matrix (Fin nx) (Fin np) ℝ) (F : Fin N → Matrix (Fin nx) (Fin nw) ℝ)
    (C : Fin N → Matrix (Fin nq) (Fin nx) ℝ) (D : Fin N → Matrix (Fin nq) (Fin nu) ℝ)
    (G : Fin N → Matrix (Fin nq) (Fin nw) ℝ) (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (K : Fin N → Matrix (Fin nu) (Fin nx) ℝ) (α : ℝ) (γ : Fin N → ℝ) :
    SatisfiesLyapunovCondition N A B E F C D G Q K α γ ↔
      ∀ k : Fin N,
        SatisfiesLyapunovConditionStep (A k) (B k) (E k) (F k) (C k) (D k) (G k)
          (Q k.castSucc) (Q k.succ) (K k) α (γ k) := by exact Iff.rfl

/-- State-nonlinearity-disturbance stacked index `Fin nx ⊕ (Fin np ⊕ Fin nw)`. -/
abbrev StateNonlinDistIndex (nx np nw : ℕ) : Type :=
  Fin nx ⊕ Fin np ⊕ Fin nw

/-- Block index type `(Fin nx ⊕ Fin np ⊕ Fin nw) ⊕ (Fin nx ⊕ Fin nq)` for the 5-by-5 block LMI
(Theorem 1, Eq. (17)). -/
abbrev LMIIndex (nx np nw nq : ℕ) : Type :=
  StateNonlinDistIndex nx np nw ⊕ (Fin nx ⊕ Fin nq)

/-- Top-left 3-by-3 block-diagonal matrix
$\mathrm{diag}((\alpha - \lambda^w) Q, \nu^p I, \lambda^w I)$ of Eq. (17). -/
def lmiTopLeftBlock (Q : Matrix (Fin nx) (Fin nx) ℝ) (α νp lamW : ℝ) :
    Matrix (StateNonlinDistIndex nx np nw) (StateNonlinDistIndex nx np nw) ℝ :=
  Matrix.fromBlocks ((α - lamW) • Q) 0 0
    (Matrix.fromBlocks (νp • (1 : Matrix (Fin np) (Fin np) ℝ)) 0 0
      (lamW • (1 : Matrix (Fin nw) (Fin nw) ℝ)))

/-- Definitional expansion of `lmiTopLeftBlock`. -/
lemma lmiTopLeftBlock_def (Q : Matrix (Fin nx) (Fin nx) ℝ) (α νp lamW : ℝ) :
    lmiTopLeftBlock (np := np) (nw := nw) Q α νp lamW =
      Matrix.fromBlocks ((α - lamW) • Q) 0 0
        (Matrix.fromBlocks (νp • (1 : Matrix (Fin np) (Fin np) ℝ)) 0 0
          (lamW • (1 : Matrix (Fin nw) (Fin nw) ℝ))) := by rfl

/-- Bottom-left 2-by-3 coupling block of Eq. (17):
$$\begin{bmatrix} A Q + B Y & \nu^p E & F \\ C Q + D Y & 0 & G \end{bmatrix}.$$ -/
def lmiBottomLeftBlock
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (E : Matrix (Fin nx) (Fin np) ℝ) (F : Matrix (Fin nx) (Fin nw) ℝ)
    (C : Matrix (Fin nq) (Fin nx) ℝ) (D : Matrix (Fin nq) (Fin nu) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ) (Q : Matrix (Fin nx) (Fin nx) ℝ)
    (Y : Matrix (Fin nu) (Fin nx) ℝ) (νp : ℝ) :
    Matrix (Fin nx ⊕ Fin nq) (StateNonlinDistIndex nx np nw) ℝ :=
  Matrix.fromRows
    (Matrix.fromCols (A * Q + B * Y) (Matrix.fromCols (νp • E) F))
    (Matrix.fromCols (C * Q + D * Y) (Matrix.fromCols (0 : Matrix (Fin nq) (Fin np) ℝ) G))

/-- Definitional expansion of `lmiBottomLeftBlock`. -/
lemma lmiBottomLeftBlock_def
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (E : Matrix (Fin nx) (Fin np) ℝ) (F : Matrix (Fin nx) (Fin nw) ℝ)
    (C : Matrix (Fin nq) (Fin nx) ℝ) (D : Matrix (Fin nq) (Fin nu) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ) (Q : Matrix (Fin nx) (Fin nx) ℝ)
    (Y : Matrix (Fin nu) (Fin nx) ℝ) (νp : ℝ) :
    lmiBottomLeftBlock A B E F C D G Q Y νp =
      Matrix.fromRows
        (Matrix.fromCols (A * Q + B * Y) (Matrix.fromCols (νp • E) F))
        (Matrix.fromCols (C * Q + D * Y)
          (Matrix.fromCols (0 : Matrix (Fin nq) (Fin np) ℝ) G)) := by rfl

/-- Bottom-right 2-by-2 block-diagonal matrix
$\mathrm{diag}(Q_{\mathrm{next}}, \nu^p \gamma^{-2} I)$ of Eq. (17). -/
def lmiBottomRightBlock (Qnext : Matrix (Fin nx) (Fin nx) ℝ) (γ νp : ℝ) :
    Matrix (Fin nx ⊕ Fin nq) (Fin nx ⊕ Fin nq) ℝ :=
  Matrix.fromBlocks Qnext 0 0 ((νp / γ ^ 2) • (1 : Matrix (Fin nq) (Fin nq) ℝ))

/-- Definitional expansion of `lmiBottomRightBlock`. -/
lemma lmiBottomRightBlock_def (Qnext : Matrix (Fin nx) (Fin nx) ℝ) (γ νp : ℝ) :
    lmiBottomRightBlock (nq := nq) Qnext γ νp =
      Matrix.fromBlocks Qnext 0 0 ((νp / γ ^ 2) • (1 : Matrix (Fin nq) (Fin nq) ℝ)) := by rfl

/-- The 5-by-5 symmetric block matrix of Theorem 1 (Eq. (17)), partitioned into
top-left 3-by-3 block `(η, δp, w)` and bottom-right 2-by-2 Schur block `(Q_{k+1}, ν^p γ⁻² I)`. -/
def funnelLMIMatrix
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (E : Matrix (Fin nx) (Fin np) ℝ) (F : Matrix (Fin nx) (Fin nw) ℝ)
    (C : Matrix (Fin nq) (Fin nx) ℝ) (D : Matrix (Fin nq) (Fin nu) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ) (Q Qnext : Matrix (Fin nx) (Fin nx) ℝ)
    (Y : Matrix (Fin nu) (Fin nx) ℝ) (α γ νp lamW : ℝ) :
    Matrix (LMIIndex nx np nw nq) (LMIIndex nx np nw nq) ℝ :=
  let M21 := lmiBottomLeftBlock A B E F C D G Q Y νp
  Matrix.fromBlocks (lmiTopLeftBlock Q α νp lamW) M21ᵀ M21 (lmiBottomRightBlock Qnext γ νp)

/-- Definitional expansion of `funnelLMIMatrix`. -/
lemma funnelLMIMatrix_def
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (E : Matrix (Fin nx) (Fin np) ℝ) (F : Matrix (Fin nx) (Fin nw) ℝ)
    (C : Matrix (Fin nq) (Fin nx) ℝ) (D : Matrix (Fin nq) (Fin nu) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ) (Q Qnext : Matrix (Fin nx) (Fin nx) ℝ)
    (Y : Matrix (Fin nu) (Fin nx) ℝ) (α γ νp lamW : ℝ) :
    funnelLMIMatrix A B E F C D G Q Qnext Y α γ νp lamW =
      Matrix.fromBlocks (lmiTopLeftBlock Q α νp lamW)
        (lmiBottomLeftBlock A B E F C D G Q Y νp)ᵀ
        (lmiBottomLeftBlock A B E F C D G Q Y νp)
        (lmiBottomRightBlock Qnext γ νp) := by rfl

/-- Action of `lmiTopLeftBlock` on a stacked vector `Sum.elim η (Sum.elim δp w)`. -/
@[simp]
lemma lmiTopLeftBlock_mulVec (Q : Matrix (Fin nx) (Fin nx) ℝ) (α νp lamW : ℝ)
    (η : Fin nx → ℝ) (δp : Fin np → ℝ) (w : Fin nw → ℝ) :
    lmiTopLeftBlock Q α νp lamW *ᵥ Sum.elim η (Sum.elim δp w) =
      Sum.elim (((α - lamW) • Q) *ᵥ η) (Sum.elim (νp • δp) (lamW • w)) := by
  rw [lmiTopLeftBlock_def]
  simp [Matrix.fromBlocks_mulVec, Matrix.smul_mulVec]

/-- Action of `lmiBottomLeftBlock` on a stacked vector `Sum.elim η (Sum.elim δp w)`. -/
@[simp]
lemma lmiBottomLeftBlock_mulVec
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (E : Matrix (Fin nx) (Fin np) ℝ) (F : Matrix (Fin nx) (Fin nw) ℝ)
    (C : Matrix (Fin nq) (Fin nx) ℝ) (D : Matrix (Fin nq) (Fin nu) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ) (Q : Matrix (Fin nx) (Fin nx) ℝ)
    (Y : Matrix (Fin nu) (Fin nx) ℝ) (νp : ℝ)
    (η : Fin nx → ℝ) (δp : Fin np → ℝ) (w : Fin nw → ℝ) :
    lmiBottomLeftBlock A B E F C D G Q Y νp *ᵥ Sum.elim η (Sum.elim δp w) =
      Sum.elim ((A * Q + B * Y) *ᵥ η + νp • (E *ᵥ δp) + F *ᵥ w)
        ((C * Q + D * Y) *ᵥ η + G *ᵥ w) := by
  rw [lmiBottomLeftBlock_def, Matrix.fromRows_mulVec, Matrix.fromCols_mulVec_sumElim,
    Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim,
    Matrix.fromCols_mulVec_sumElim, Matrix.smul_mulVec, Matrix.zero_mulVec, zero_add, add_assoc]

/-- Action of `lmiBottomRightBlock` on a stacked vector `Sum.elim y₁ y₂`. -/
@[simp]
lemma lmiBottomRightBlock_mulVec (Qnext : Matrix (Fin nx) (Fin nx) ℝ) (γ νp : ℝ)
    (y₁ : Fin nx → ℝ) (y₂ : Fin nq → ℝ) :
    lmiBottomRightBlock Qnext γ νp *ᵥ Sum.elim y₁ y₂ =
      Sum.elim (Qnext *ᵥ y₁) ((νp / γ ^ 2) • y₂) := by
  rw [lmiBottomRightBlock_def]
  simp [Matrix.fromBlocks_mulVec, Matrix.smul_mulVec]

/-- Closed-form quadratic form of `funnelLMIMatrix` on a partitioned vector
`z = Sum.elim (Sum.elim η (Sum.elim δp w)) (Sum.elim y₁ y₂)`. -/
theorem funnelLMIMatrix_dotProduct_mulVec
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (E : Matrix (Fin nx) (Fin np) ℝ) (F : Matrix (Fin nx) (Fin nw) ℝ)
    (C : Matrix (Fin nq) (Fin nx) ℝ) (D : Matrix (Fin nq) (Fin nu) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ) (Q Qnext : Matrix (Fin nx) (Fin nx) ℝ)
    (Y : Matrix (Fin nu) (Fin nx) ℝ) (α γ νp lamW : ℝ)
    (η : Fin nx → ℝ) (δp : Fin np → ℝ) (w : Fin nw → ℝ)
    (y₁ : Fin nx → ℝ) (y₂ : Fin nq → ℝ) :
    let z : LMIIndex nx np nw nq → ℝ := Sum.elim (Sum.elim η (Sum.elim δp w)) (Sum.elim y₁ y₂)
    z ⬝ᵥ funnelLMIMatrix A B E F C D G Q Qnext Y α γ νp lamW *ᵥ z =
      (α - lamW) * (η ⬝ᵥ Q *ᵥ η) + νp * (δp ⬝ᵥ δp) + lamW * (w ⬝ᵥ w) +
      2 * (y₁ ⬝ᵥ ((A * Q + B * Y) *ᵥ η + νp • (E *ᵥ δp) + F *ᵥ w) +
           y₂ ⬝ᵥ ((C * Q + D * Y) *ᵥ η + G *ᵥ w)) +
      y₁ ⬝ᵥ Qnext *ᵥ y₁ + (νp / γ ^ 2) * (y₂ ⬝ᵥ y₂) := by
  intro z
  let z₁ : StateNonlinDistIndex nx np nw → ℝ := Sum.elim η (Sum.elim δp w)
  let z₂ : Fin nx ⊕ Fin nq → ℝ := Sum.elim y₁ y₂
  let M21 := lmiBottomLeftBlock A B E F C D G Q Y νp
  have hcross : z₁ ⬝ᵥ M21ᵀ *ᵥ z₂ = z₂ ⬝ᵥ M21 *ᵥ z₁ := by
    calc z₁ ⬝ᵥ M21ᵀ *ᵥ z₂ = (z₁ ᵥ* M21ᵀ) ⬝ᵥ z₂ := Matrix.dotProduct_mulVec z₁ M21ᵀ z₂
      _ = (M21 *ᵥ z₁) ⬝ᵥ z₂ := by rw [Matrix.vecMul_transpose]
      _ = z₂ ⬝ᵥ M21 *ᵥ z₁ := dotProduct_comm _ _
  rw [funnelLMIMatrix_def, Matrix.fromBlocks_mulVec]
  change Sum.elim z₁ z₂ ⬝ᵥ Sum.elim (lmiTopLeftBlock Q α νp lamW *ᵥ z₁ + M21ᵀ *ᵥ z₂)
    (M21 *ᵥ z₁ + lmiBottomRightBlock Qnext γ νp *ᵥ z₂) = _
  rw [dotProduct_sumElim, dotProduct_add, dotProduct_add, hcross]
  have ht1 : z₁ ⬝ᵥ lmiTopLeftBlock Q α νp lamW *ᵥ z₁ =
      (α - lamW) * (η ⬝ᵥ Q *ᵥ η) + νp * (δp ⬝ᵥ δp) + lamW * (w ⬝ᵥ w) := by
    simp [z₁, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, add_assoc]
  have ht2 : z₂ ⬝ᵥ M21 *ᵥ z₁ =
      y₁ ⬝ᵥ ((A * Q + B * Y) *ᵥ η + νp • (E *ᵥ δp) + F *ᵥ w) +
        y₂ ⬝ᵥ ((C * Q + D * Y) *ᵥ η + G *ᵥ w) := by
    simp [z₁, z₂, M21]
  have ht3 : z₂ ⬝ᵥ lmiBottomRightBlock Qnext γ νp *ᵥ z₂ =
      y₁ ⬝ᵥ Qnext *ᵥ y₁ + (νp / γ ^ 2) * (y₂ ⬝ᵥ y₂) := by
    simp [z₂, dotProduct_smul, smul_eq_mul]
  rw [ht1, ht2, ht3]
  ring

/-- The 3-by-3 block S-procedure matrix on `(η, δp, w)` from the proof of Theorem 1:
$$[A^{\mathrm{cl}}\ E\ F]^\top Q_{\mathrm{next}}^{-1} [A^{\mathrm{cl}}\ E\ F]
  - \mathrm{diag}((\alpha - \lambda^w) Q^{-1}, \lambda^p I, \lambda^w I)
  + \lambda^p \gamma^2 [C^{\mathrm{cl}}\ 0\ G]^\top [C^{\mathrm{cl}}\ 0\ G].$$ -/
def lyapunovSProcedureMatrix
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (E : Matrix (Fin nx) (Fin np) ℝ) (F : Matrix (Fin nx) (Fin nw) ℝ)
    (C : Matrix (Fin nq) (Fin nx) ℝ) (D : Matrix (Fin nq) (Fin nu) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ) (Q Qnext : Matrix (Fin nx) (Fin nx) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (α γ lamP lamW : ℝ) :
    Matrix (StateNonlinDistIndex nx np nw) (StateNonlinDistIndex nx np nw) ℝ :=
  let M_dyn : Matrix (Fin nx) (StateNonlinDistIndex nx np nw) ℝ :=
    Matrix.fromCols (A + B * K) (Matrix.fromCols E F)
  let M_arg : Matrix (Fin nq) (StateNonlinDistIndex nx np nw) ℝ :=
    Matrix.fromCols (C + D * K) (Matrix.fromCols (0 : Matrix (Fin nq) (Fin np) ℝ) G)
  let M_diag : Matrix (StateNonlinDistIndex nx np nw) (StateNonlinDistIndex nx np nw) ℝ :=
    Matrix.fromBlocks ((α - lamW) • Q⁻¹) 0 0
      (Matrix.fromBlocks (lamP • (1 : Matrix (Fin np) (Fin np) ℝ)) 0 0
        (lamW • (1 : Matrix (Fin nw) (Fin nw) ℝ)))
  M_dynᵀ * Qnext⁻¹ * M_dyn + (lamP * γ ^ 2) • (M_argᵀ * M_arg) - M_diag

/-- Definitional expansion of `lyapunovSProcedureMatrix`. -/
lemma lyapunovSProcedureMatrix_def
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (E : Matrix (Fin nx) (Fin np) ℝ) (F : Matrix (Fin nx) (Fin nw) ℝ)
    (C : Matrix (Fin nq) (Fin nx) ℝ) (D : Matrix (Fin nq) (Fin nu) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ) (Q Qnext : Matrix (Fin nx) (Fin nx) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (α γ lamP lamW : ℝ) :
    lyapunovSProcedureMatrix A B E F C D G Q Qnext K α γ lamP lamW =
      (Matrix.fromCols (A + B * K) (Matrix.fromCols E F))ᵀ * Qnext⁻¹ *
          Matrix.fromCols (A + B * K) (Matrix.fromCols E F) +
        (lamP * γ ^ 2) •
          ((Matrix.fromCols (C + D * K)
              (Matrix.fromCols (0 : Matrix (Fin nq) (Fin np) ℝ) G))ᵀ *
            Matrix.fromCols (C + D * K)
              (Matrix.fromCols (0 : Matrix (Fin nq) (Fin np) ℝ) G)) -
        Matrix.fromBlocks ((α - lamW) • Q⁻¹) 0 0
          (Matrix.fromBlocks (lamP • (1 : Matrix (Fin np) (Fin np) ℝ)) 0 0
            (lamW • (1 : Matrix (Fin nw) (Fin nw) ℝ))) := by rfl

private lemma posDef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) D).PosDef := by
  cases nonempty_fintype m
  cases nonempty_fintype n
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have hAs : Aᵀ = A := hA.isHermitian
    have hDs : Dᵀ = D := hD.isHermitian
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    simp only [Matrix.fromBlocks_transpose, hAs, hDs, Matrix.transpose_zero]
  · have hquad : star x ⬝ᵥ Matrix.fromBlocks A 0 0 D *ᵥ x =
        star (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) +
          star (x ∘ Sum.inr) ⬝ᵥ D *ᵥ (x ∘ Sum.inr) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    rw [hquad]
    by_cases hx1 : x ∘ Sum.inl = 0
    · have hx2 : x ∘ Sum.inr ≠ 0 := fun h2 ↦ hx <| by
        ext (i | j)
        · exact congrFun hx1 i
        · exact congrFun h2 j
      have hpos2 := hD.dotProduct_mulVec_pos hx2
      have h0 : star (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) = 0 := by
        rw [hx1, star_zero, zero_dotProduct]
      linarith
    · have hpos1 := hA.dotProduct_mulVec_pos hx1
      have hnn2 := hD.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
      linarith

private lemma lmiBottomRightBlock_posDef {Qnext : Matrix (Fin nx) (Fin nx) ℝ}
    (hQnext : Qnext.PosDef) {γ νp : ℝ} (hγ : 0 < γ) (hνp : 0 < νp) :
    (lmiBottomRightBlock (nq := nq) Qnext γ νp).PosDef := by
  rw [lmiBottomRightBlock_def]
  exact posDef_fromBlocks_diag hQnext (Matrix.PosDef.one.smul (div_pos hνp (sq_pos_of_pos hγ)))

private lemma lmiBottomRightBlock_inv {Qnext : Matrix (Fin nx) (Fin nx) ℝ}
    (hQnext : Qnext.PosDef) {γ νp : ℝ} (hγ : 0 < γ) (hνp : 0 < νp) :
    (lmiBottomRightBlock (nq := nq) Qnext γ νp)⁻¹ =
      Matrix.fromBlocks Qnext⁻¹ 0 0 ((γ ^ 2 / νp) • (1 : Matrix (Fin nq) (Fin nq) ℝ)) := by
  let _ : Invertible Qnext := hQnext.isUnit.invertible
  apply Matrix.inv_eq_right_inv
  rw [lmiBottomRightBlock_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_inv_of_invertible, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    smul_smul, smul_zero]
  have hscalar : (γ ^ 2 / νp) * (νp / γ ^ 2) = 1 := by field_simp [hγ.ne', hνp.ne']
  rw [hscalar, one_smul, Matrix.fromBlocks_one]

private lemma lmiBottomLeft_mul_inv_mul_transpose
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (E : Matrix (Fin nx) (Fin np) ℝ) (F : Matrix (Fin nx) (Fin nw) ℝ)
    (C : Matrix (Fin nq) (Fin nx) ℝ) (D : Matrix (Fin nq) (Fin nu) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ)
    {Q Qnext : Matrix (Fin nx) (Fin nx) ℝ} (hQnext : Qnext.PosDef)
    (Y : Matrix (Fin nu) (Fin nx) ℝ) {γ νp : ℝ} (hγ : 0 < γ) (hνp : 0 < νp) :
    let M21 := lmiBottomLeftBlock A B E F C D G Q Y νp
    let R1 : Matrix (Fin nx) (StateNonlinDistIndex nx np nw) ℝ :=
      Matrix.fromCols (A * Q + B * Y) (Matrix.fromCols (νp • E) F)
    let R2 : Matrix (Fin nq) (StateNonlinDistIndex nx np nw) ℝ :=
      Matrix.fromCols (C * Q + D * Y) (Matrix.fromCols (0 : Matrix (Fin nq) (Fin np) ℝ) G)
    M21ᵀ * (lmiBottomRightBlock Qnext γ νp)⁻¹ * M21 =
      R1ᵀ * Qnext⁻¹ * R1 + (γ ^ 2 / νp) • (R2ᵀ * R2) := by
  intro M21 R1 R2
  rw [lmiBottomRightBlock_inv hQnext hγ hνp]
  dsimp only [M21]
  rw [lmiBottomLeftBlock_def]
  change (Matrix.fromRows R1 R2)ᵀ *
      Matrix.fromBlocks Qnext⁻¹ 0 0 ((γ ^ 2 / νp) • (1 : Matrix (Fin nq) (Fin nq) ℝ)) *
      Matrix.fromRows R1 R2 =
    R1ᵀ * Qnext⁻¹ * R1 + (γ ^ 2 / νp) • (R2ᵀ * R2)
  simp only [Matrix.transpose_fromRows, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- **Quadratic form evaluation and congruence of `funnelLMIMatrix`**: when `Q` and `Qnext` are
positive definite, `νp > 0`, `γ > 0`, and `K = Y * Q⁻¹`, the Schur complement of the bottom-right
2-by-2 block of `funnelLMIMatrix` is congruent via `diag(Q⁻¹, (νp)⁻¹ I, I)` to
`-lyapunovSProcedureMatrix ... (νp⁻¹) lamW`. -/
theorem funnelLMIMatrix_posSemidef_iff_sProcedure
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (E : Matrix (Fin nx) (Fin np) ℝ) (F : Matrix (Fin nx) (Fin nw) ℝ)
    (C : Matrix (Fin nq) (Fin nx) ℝ) (D : Matrix (Fin nq) (Fin nu) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ)
    {Q Qnext : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosDef) (hQnext : Qnext.PosDef)
    (Y : Matrix (Fin nu) (Fin nx) ℝ) {α γ νp lamW : ℝ} (hγ : 0 < γ) (hνp : 0 < νp) :
    (funnelLMIMatrix A B E F C D G Q Qnext Y α γ νp lamW).PosSemidef ↔
      lyapunovSProcedureMatrix A B E F C D G Q Qnext (Y * Q⁻¹) α γ νp⁻¹ lamW ≤ 0 := by
  let _ : Invertible Q := hQ.isUnit.invertible
  have hQsymm : Qᵀ = Q := hQ.isHermitian
  have hQinv_symm : (Q⁻¹)ᵀ = Q⁻¹ := hQ.inv.isHermitian
  have h22 : (lmiBottomRightBlock (nq := nq) Qnext γ νp).PosDef :=
    lmiBottomRightBlock_posDef hQnext hγ hνp
  let _ : Invertible (lmiBottomRightBlock (nq := nq) Qnext γ νp) := h22.isUnit.invertible
  rw [funnelLMIMatrix_def]
  have hschur :
      (Matrix.fromBlocks (lmiTopLeftBlock Q α νp lamW)
        (lmiBottomLeftBlock A B E F C D G Q Y νp)ᵀ
        (lmiBottomLeftBlock A B E F C D G Q Y νp)
        (lmiBottomRightBlock Qnext γ νp)).PosSemidef ↔
      (lmiTopLeftBlock Q α νp lamW -
        (lmiBottomLeftBlock A B E F C D G Q Y νp)ᵀ *
          (lmiBottomRightBlock Qnext γ νp)⁻¹ *
          lmiBottomLeftBlock A B E F C D G Q Y νp).PosSemidef := by
    have hH : lmiBottomLeftBlock A B E F C D G Q Y νp =
        ((lmiBottomLeftBlock A B E F C D G Q Y νp)ᵀ)ᴴ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    conv_lhs => rw [hH]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      h22.fromBlocks₂₂ (lmiTopLeftBlock Q α νp lamW) (lmiBottomLeftBlock A B E F C D G Q Y νp)ᵀ
  rw [hschur, lmiBottomLeft_mul_inv_mul_transpose A B E F C D G hQnext Y hγ hνp]
  let P := Matrix.fromBlocks Q⁻¹ 0 0
    (Matrix.fromBlocks (νp⁻¹ • (1 : Matrix (Fin np) (Fin np) ℝ)) 0 0
      (1 : Matrix (Fin nw) (Fin nw) ℝ))
  let Pinv := Matrix.fromBlocks Q 0 0
    (Matrix.fromBlocks (νp • (1 : Matrix (Fin np) (Fin np) ℝ)) 0 0
      (1 : Matrix (Fin nw) (Fin nw) ℝ))
  have hPsymm : Pᵀ = P := by
    simp [P, Matrix.fromBlocks_transpose, hQinv_symm, Matrix.transpose_smul, Matrix.transpose_one]
  have hPinv_symm : Pinvᵀ = Pinv := by
    simp [Pinv, Matrix.fromBlocks_transpose, hQsymm, Matrix.transpose_smul, Matrix.transpose_one]
  have hPPinv : P * Pinv = 1 := by
    simp only [P, Pinv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.inv_mul_of_invertible, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, mul_inv_cancel₀ hνp.ne', one_smul, Matrix.fromBlocks_one,
      smul_zero]
  have hPinvP : Pinv * P = 1 := by
    simp only [P, Pinv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.mul_inv_of_invertible, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, inv_mul_cancel₀ hνp.ne', one_smul, Matrix.fromBlocks_one,
      smul_zero]
  let R1 := Matrix.fromCols (A * Q + B * Y) (Matrix.fromCols (νp • E) F)
  let R2 := Matrix.fromCols (C * Q + D * Y) (Matrix.fromCols (0 : Matrix (Fin nq) (Fin np) ℝ) G)
  let M_dyn := Matrix.fromCols (A + B * (Y * Q⁻¹)) (Matrix.fromCols E F)
  let M_arg := Matrix.fromCols (C + D * (Y * Q⁻¹))
    (Matrix.fromCols (0 : Matrix (Fin nq) (Fin np) ℝ) G)
  have hR1P : R1 * P = M_dyn := by
    dsimp only [R1, P, M_dyn]
    simp only [Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, zero_add, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hνp.ne', one_smul]
  have hR2P : R2 * P = M_arg := by
    dsimp only [R2, P, M_arg]
    simp only [Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  have hTopP :
      Pᵀ * lmiTopLeftBlock (np := np) (nw := nw) Q α νp lamW * P =
        Matrix.fromBlocks ((α - lamW) • Q⁻¹) 0 0
          (Matrix.fromBlocks (νp⁻¹ • (1 : Matrix (Fin np) (Fin np) ℝ)) 0 0
            (lamW • (1 : Matrix (Fin nw) (Fin nw) ℝ))) := by
    rw [hPsymm, lmiTopLeftBlock_def]
    simp only [P, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.inv_mul_of_invertible,
      Matrix.mul_one, smul_smul, mul_inv_cancel₀ hνp.ne', one_mul, mul_one, smul_zero]
  let S_lmi := lmiTopLeftBlock Q α νp lamW - (R1ᵀ * Qnext⁻¹ * R1 + (γ ^ 2 / νp) • (R2ᵀ * R2))
  have hcong_eq :
      Pᵀ * S_lmi * P =
        -lyapunovSProcedureMatrix A B E F C D G Q Qnext (Y * Q⁻¹) α γ νp⁻¹ lamW := by
    have h1 : Pᵀ * (R1ᵀ * Qnext⁻¹ * R1) * P = M_dynᵀ * Qnext⁻¹ * M_dyn := by
      calc Pᵀ * (R1ᵀ * Qnext⁻¹ * R1) * P
          = (R1 * P)ᵀ * Qnext⁻¹ * (R1 * P) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = M_dynᵀ * Qnext⁻¹ * M_dyn := by rw [hR1P]
    have h2 : Pᵀ * ((γ ^ 2 / νp) • (R2ᵀ * R2)) * P = (νp⁻¹ * γ ^ 2) • (M_argᵀ * M_arg) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, div_eq_inv_mul]
      congr 1
      calc Pᵀ * (R2ᵀ * R2) * P = (R2 * P)ᵀ * (R2 * P) := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = M_argᵀ * M_arg := by rw [hR2P]
    simp only [S_lmi, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      hTopP, h1, h2, lyapunovSProcedureMatrix_def, neg_sub]
    rfl
  rw [Matrix.le_iff, zero_sub, ← hcong_eq]
  constructor
  · intro hS
    have hres := hS.conjTranspose_mul_mul_same P
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hres
  · intro hPS
    have hback := hPS.conjTranspose_mul_mul_same Pinv
    have hEq : Pinvᴴ * (Pᵀ * S_lmi * P) * Pinv = S_lmi := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hPinv_symm, hPsymm]
      calc Pinv * (P * S_lmi * P) * Pinv = (Pinv * P) * S_lmi * (P * Pinv) := by
            simp [Matrix.mul_assoc]
        _ = 1 * S_lmi * 1 := by rw [hPinvP, hPPinv]
        _ = S_lmi := by simp
    rwa [hEq] at hback

/-- **Theorem 1 (single-step form)**: if `Q, Qnext ∈ S_{++}^{n_x}`, `Y ∈ ℝ^{n_u × n_x}`,
`νp > 0`, `lamW > 0`, `γ > 0`, and `funnelLMIMatrix A B E F C D G Q Qnext Y α γ νp lamW ⪰ 0`,
then the quadratic Lyapunov contraction condition (`eq:Lyapunov_condition`) holds at this step
with feedback gain `K = Y * Q⁻¹`. -/
theorem lyapunovConditionStep_of_lmi
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (E : Matrix (Fin nx) (Fin np) ℝ) (F : Matrix (Fin nx) (Fin nw) ℝ)
    (C : Matrix (Fin nq) (Fin nx) ℝ) (D : Matrix (Fin nq) (Fin nu) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ)
    {Q Qnext : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosDef) (hQnext : Qnext.PosDef)
    (Y : Matrix (Fin nu) (Fin nx) ℝ) {α γ νp lamW : ℝ}
    (hγ : 0 < γ) (hνp : 0 < νp) (hlamW : 0 < lamW)
    (hLMI : (funnelLMIMatrix A B E F C D G Q Qnext Y α γ νp lamW).PosSemidef) :
    SatisfiesLyapunovConditionStep A B E F C D G Q Qnext (Y * Q⁻¹) α γ := by
  have hsproc : lyapunovSProcedureMatrix A B E F C D G Q Qnext (Y * Q⁻¹) α γ νp⁻¹ lamW ≤ 0 :=
    (funnelLMIMatrix_posSemidef_iff_sProcedure A B E F C D G hQ hQnext Y hγ hνp).mp hLMI
  rw [satisfiesLyapunovConditionStep_def]
  intro η δp w hlip hdist
  let K := Y * Q⁻¹
  let Acl := A + B * K
  let Ccl := C + D * K
  let z : StateNonlinDistIndex nx np nw → ℝ := Sum.elim η.ofLp (Sum.elim δp.ofLp w.ofLp)
  have hquad := Matrix.dotProduct_mulVec_nonpos_of_le_zero hsproc z
  let M_dyn := Matrix.fromCols Acl (Matrix.fromCols E F)
  let M_arg := Matrix.fromCols Ccl (Matrix.fromCols (0 : Matrix (Fin nq) (Fin np) ℝ) G)
  let M_diag := Matrix.fromBlocks ((α - lamW) • Q⁻¹) 0 0
    (Matrix.fromBlocks (νp⁻¹ • (1 : Matrix (Fin np) (Fin np) ℝ)) 0 0
      (lamW • (1 : Matrix (Fin nw) (Fin nw) ℝ)))
  have hMdyn_z :
      M_dyn *ᵥ z = (Acl.toEuclideanLin η + F.toEuclideanLin w + E.toEuclideanLin δp).ofLp := by
    simp only [M_dyn, z, Matrix.fromCols_mulVec_sumElim]
    ext i
    simp only [Pi.add_apply, PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    ring
  have hMarg_z : M_arg *ᵥ z = (Ccl.toEuclideanLin η + G.toEuclideanLin w).ofLp := by
    simp only [M_arg, z, Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec, zero_add]
    rfl
  have hterm1 :
      z ⬝ᵥ (M_dynᵀ * Qnext⁻¹ * M_dyn) *ᵥ z =
        lyapunovValue Qnext (Acl.toEuclideanLin η + F.toEuclideanLin w + E.toEuclideanLin δp) := by
    rw [lyapunovValue_eq_dotProduct, ← hMdyn_z]
    calc z ⬝ᵥ (M_dynᵀ * Qnext⁻¹ * M_dyn) *ᵥ z
        = z ⬝ᵥ M_dynᵀ *ᵥ (Qnext⁻¹ * M_dyn) *ᵥ z := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (z ᵥ* M_dynᵀ) ⬝ᵥ (Qnext⁻¹ * M_dyn) *ᵥ z := by rw [Matrix.dotProduct_mulVec]
      _ = (M_dyn *ᵥ z) ⬝ᵥ Qnext⁻¹ *ᵥ (M_dyn *ᵥ z) := by
            rw [Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
  have hterm2 :
      z ⬝ᵥ ((νp⁻¹ * γ ^ 2) • (M_argᵀ * M_arg)) *ᵥ z =
        νp⁻¹ * (γ ^ 2 * ‖Ccl.toEuclideanLin η + G.toEuclideanLin w‖ ^ 2) := by
    have hinner : z ⬝ᵥ (M_argᵀ * M_arg) *ᵥ z = ‖Ccl.toEuclideanLin η + G.toEuclideanLin w‖ ^ 2 := by
      calc z ⬝ᵥ (M_argᵀ * M_arg) *ᵥ z = z ⬝ᵥ M_argᵀ *ᵥ M_arg *ᵥ z := by
            rw [← Matrix.mulVec_mulVec]
        _ = (z ᵥ* M_argᵀ) ⬝ᵥ M_arg *ᵥ z := by rw [Matrix.dotProduct_mulVec]
        _ = (M_arg *ᵥ z) ⬝ᵥ (M_arg *ᵥ z) := by rw [Matrix.vecMul_transpose]
        _ = ‖Ccl.toEuclideanLin η + G.toEuclideanLin w‖ ^ 2 := by
              rw [hMarg_z, ← euclidean_norm_sq_eq_dotProduct]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hinner]
    ring
  have hterm3 :
      z ⬝ᵥ M_diag *ᵥ z =
        (α - lamW) * lyapunovValue Q η + νp⁻¹ * ‖δp‖ ^ 2 + lamW * ‖w‖ ^ 2 := by
    rw [lyapunovValue_eq_dotProduct, euclidean_norm_sq_eq_dotProduct δp,
      euclidean_norm_sq_eq_dotProduct w]
    simp only [M_diag, z, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sumElim, dotProduct_smul, smul_eq_mul,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    ring
  rw [lyapunovSProcedureMatrix_def] at hquad
  have hquad' :
      z ⬝ᵥ (M_dynᵀ * Qnext⁻¹ * M_dyn + (νp⁻¹ * γ ^ 2) • (M_argᵀ * M_arg) - M_diag) *ᵥ z ≤ 0 :=
    hquad
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
    hterm1, hterm2, hterm3] at hquad'
  have hlip_sq : ‖δp‖ ^ 2 ≤ γ ^ 2 * ‖Ccl.toEuclideanLin η + G.toEuclideanLin w‖ ^ 2 := by
    have hsq : ‖δp‖ ^ 2 ≤ (γ * ‖Ccl.toEuclideanLin η + G.toEuclideanLin w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlip 2
    simpa [mul_pow] using hsq
  have hνp_inv_pos : 0 < νp⁻¹ := inv_pos.mpr hνp
  have h1 : 0 ≤ νp⁻¹ * (γ ^ 2 * ‖Ccl.toEuclideanLin η + G.toEuclideanLin w‖ ^ 2 - ‖δp‖ ^ 2) :=
    mul_nonneg hνp_inv_pos.le (sub_nonneg.mpr hlip_sq)
  have h2 : 0 ≤ lamW * (lyapunovValue Q η - ‖w‖ ^ 2) :=
    mul_nonneg hlamW.le (sub_nonneg.mpr hdist)
  nlinarith

/-- **Theorem 1 (full-horizon form, Section 3.2.2, Eq. (17))**:
suppose there exist `Q k ∈ S_{++}^{n_x}` (`k = 0, ..., N`), `Y k ∈ ℝ^{n_u × n_x}`,
`νp k > 0`, `lamW k > 0`, `γ k > 0` (`k = 0, ..., N - 1`), and `α : ℝ` such that
`funnelLMIMatrix ... ⪰ 0` for all `k : Fin N`. Then the discrete-time Lyapunov contraction
condition (Eqs. (16a)–(16c)) holds for the closed-loop difference system
(Eq. (14)) with feedback gains `K k = Y k * (Q k)⁻¹`. -/
theorem lyapunovCondition_of_lmi {N : ℕ}
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (E : Fin N → Matrix (Fin nx) (Fin np) ℝ) (F : Fin N → Matrix (Fin nx) (Fin nw) ℝ)
    (C : Fin N → Matrix (Fin nq) (Fin nx) ℝ) (D : Fin N → Matrix (Fin nq) (Fin nu) ℝ)
    (G : Fin N → Matrix (Fin nq) (Fin nw) ℝ) (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (Y : Fin N → Matrix (Fin nu) (Fin nx) ℝ) (α : ℝ) (γ νp lamW : Fin N → ℝ)
    (hQ : ∀ k : Fin (N + 1), (Q k).PosDef) (hγ : ∀ k : Fin N, 0 < γ k)
    (hνp : ∀ k : Fin N, 0 < νp k) (hlamW : ∀ k : Fin N, 0 < lamW k)
    (hLMI : ∀ k : Fin N,
      (funnelLMIMatrix (A k) (B k) (E k) (F k) (C k) (D k) (G k)
        (Q k.castSucc) (Q k.succ) (Y k) α (γ k) (νp k) (lamW k)).PosSemidef) :
    SatisfiesLyapunovCondition N A B E F C D G Q (fun k ↦ Y k * (Q k.castSucc)⁻¹) α γ := by
  rw [satisfiesLyapunovCondition_def]
  exact fun k ↦ lyapunovConditionStep_of_lmi (A k) (B k) (E k) (F k) (C k) (D k) (G k)
    (hQ k.castSucc) (hQ k.succ) (Y k) (hγ k) (hνp k) (hlamW k) (hLMI k)

end LyapunovLMI

/-! ### Section 3.2.3: Funnel Update SDP (`eq:funnel_update`) -/

section FunnelSDP

variable {nx nu nw np nq : ℕ}

/-- Matrix Frobenius norm $\lVert M \rVert_F = \sqrt{\sum_{i,j} M_{ij}^2}$ without norm
typeclass collisions. -/
def matrixFrobeniusNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2)

/-- Definitional expansion of `matrixFrobeniusNorm`. -/
lemma matrixFrobeniusNorm_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobeniusNorm M = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2) := by rfl

/-- Nonnegativity of `matrixFrobeniusNorm`. -/
theorem matrixFrobeniusNorm_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixFrobeniusNorm M :=
  Real.sqrt_nonneg _

/-- `matrixFrobeniusNorm` agrees with Mathlib's Frobenius matrix norm
(`Matrix.frobeniusNormedAddCommGroup`). -/
theorem matrixFrobeniusNorm_eq_frobenius_norm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobeniusNorm M =
      @norm (Matrix (Fin m) (Fin n) ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm M := by
  have hnorm :
      @norm (Matrix (Fin m) (Fin n) ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm M =
        (∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin m) (n := Fin n) (α := ℝ)
    exact Matrix.frobenius_norm_def M
  rw [hnorm, matrixFrobeniusNorm_def, Real.sqrt_eq_rpow]
  simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two]

/-- Trust-region penalty term $J_{trf}(Q, Y)$ for the funnel update SDP
(Section 3.2.3, `wileyNJD-AMA.tex` line 573):
$$w_{trf} \sum_{k=0}^{N-1} \bigl(\lVert Q_k - \hat{Q}_k \rVert_F^2
  + \lVert Y_k - \hat{Y}_k \rVert_F^2\bigr).$$ -/
def funnelTrustRegionCost (N : ℕ) (wtrf : ℝ)
    (Q QHat : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (Y YHat : Fin N → Matrix (Fin nu) (Fin nx) ℝ) : ℝ :=
  wtrf * ∑ k : Fin N,
    (matrixFrobeniusNorm (Q k.castSucc - QHat k.castSucc) ^ 2 +
      matrixFrobeniusNorm (Y k - YHat k) ^ 2)

/-- Definitional expansion of `funnelTrustRegionCost`. -/
lemma funnelTrustRegionCost_def (N : ℕ) (wtrf : ℝ)
    (Q QHat : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (Y YHat : Fin N → Matrix (Fin nu) (Fin nx) ℝ) :
    funnelTrustRegionCost N wtrf Q QHat Y YHat =
      wtrf * ∑ k : Fin N,
        (matrixFrobeniusNorm (Q k.castSucc - QHat k.castSucc) ^ 2 +
          matrixFrobeniusNorm (Y k - YHat k) ^ 2) := by rfl

/-- Nonnegativity of `funnelTrustRegionCost` when the weight `wtrf` is nonnegative. -/
theorem funnelTrustRegionCost_nonneg {N : ℕ} {wtrf : ℝ} (hw : 0 ≤ wtrf)
    (Q QHat : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (Y YHat : Fin N → Matrix (Fin nu) (Fin nx) ℝ) :
    0 ≤ funnelTrustRegionCost N wtrf Q QHat Y YHat := by
  rw [funnelTrustRegionCost_def]
  exact mul_nonneg hw (Finset.sum_nonneg fun k _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Objective function of the funnel update SDP (`eq:funnelopt_cost`, Section 3.2.3):
$$w_Q \sum_{k=0}^{N} \mu_k^Q + w_K \sum_{k=0}^{N-1} \mu_k^K + J_{trf}(Q, Y).$$ -/
def funnelUpdateCost (N : ℕ) (wQ wK wtrf : ℝ)
    (Q QHat : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (Y YHat : Fin N → Matrix (Fin nu) (Fin nx) ℝ)
    (ν : Fin (N + 1) → ℝ) (μ : Fin N → ℝ) : ℝ :=
  wQ * (∑ k : Fin (N + 1), ν k) + wK * (∑ k : Fin N, μ k) +
    funnelTrustRegionCost N wtrf Q QHat Y YHat

/-- Definitional expansion of `funnelUpdateCost`. -/
lemma funnelUpdateCost_def (N : ℕ) (wQ wK wtrf : ℝ)
    (Q QHat : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (Y YHat : Fin N → Matrix (Fin nu) (Fin nx) ℝ)
    (ν : Fin (N + 1) → ℝ) (μ : Fin N → ℝ) :
    funnelUpdateCost N wQ wK wtrf Q QHat Y YHat ν μ =
      wQ * (∑ k : Fin (N + 1), ν k) + wK * (∑ k : Fin N, μ k) +
        funnelTrustRegionCost N wtrf Q QHat Y YHat := by rfl

/-- Linearized state funnel-feasibility LMI block (`eq:funnel_state_const`, Section 3.2.3):
$$\begin{bmatrix} ((b_i^x)_k - (a_i^x)_k^\top \bar{x}_k)^2 & (a_i^x)_k^\top Q_k^\top \\
  Q_k (a_i^x)_k & Q_k \end{bmatrix}.$$ -/
def funnelStateConstraintLMI (ax : EuclideanSpace ℝ (Fin nx)) (bx : ℝ)
    (xBar : EuclideanSpace ℝ (Fin nx)) (Q : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin 1 ⊕ Fin nx) (Fin 1 ⊕ Fin nx) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ : Fin 1 ↦ (bx - ⟪ax, xBar⟫_ℝ) ^ 2)
    (Matrix.of fun (_ : Fin 1) j ↦ (Q *ᵥ ax.ofLp) j)
    (Matrix.of fun i (_ : Fin 1) ↦ (Q *ᵥ ax.ofLp) i)
    Q

/-- Definitional expansion of `funnelStateConstraintLMI`. -/
lemma funnelStateConstraintLMI_def (ax : EuclideanSpace ℝ (Fin nx)) (bx : ℝ)
    (xBar : EuclideanSpace ℝ (Fin nx)) (Q : Matrix (Fin nx) (Fin nx) ℝ) :
    funnelStateConstraintLMI ax bx xBar Q =
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Fin 1 ↦ (bx - ⟪ax, xBar⟫_ℝ) ^ 2)
        (Matrix.of fun (_ : Fin 1) j ↦ (Q *ᵥ ax.ofLp) j)
        (Matrix.of fun i (_ : Fin 1) ↦ (Q *ᵥ ax.ofLp) i)
        Q := by rfl

/-- Linearized input funnel-feasibility LMI block (`eq:funnel_input_const`, Section 3.2.3; with
the dimension-consistent transpose $Y_k^\top (a_j^u)_k$):
$$\begin{bmatrix} ((b_j^u)_k - (a_j^u)_k^\top \bar{u}_k)^2 & (a_j^u)_k^\top Y_k \\
  Y_k^\top (a_j^u)_k & Q_k \end{bmatrix}.$$ -/
def funnelInputConstraintLMI (au : EuclideanSpace ℝ (Fin nu)) (bu : ℝ)
    (uBar : EuclideanSpace ℝ (Fin nu))
    (Y : Matrix (Fin nu) (Fin nx) ℝ) (Q : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin 1 ⊕ Fin nx) (Fin 1 ⊕ Fin nx) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ : Fin 1 ↦ (bu - ⟪au, uBar⟫_ℝ) ^ 2)
    (Matrix.of fun (_ : Fin 1) j ↦ (Yᵀ *ᵥ au.ofLp) j)
    (Matrix.of fun i (_ : Fin 1) ↦ (Yᵀ *ᵥ au.ofLp) i)
    Q

/-- Definitional expansion of `funnelInputConstraintLMI`. -/
lemma funnelInputConstraintLMI_def (au : EuclideanSpace ℝ (Fin nu)) (bu : ℝ)
    (uBar : EuclideanSpace ℝ (Fin nu))
    (Y : Matrix (Fin nu) (Fin nx) ℝ) (Q : Matrix (Fin nx) (Fin nx) ℝ) :
    funnelInputConstraintLMI au bu uBar Y Q =
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Fin 1 ↦ (bu - ⟪au, uBar⟫_ℝ) ^ 2)
        (Matrix.of fun (_ : Fin 1) j ↦ (Yᵀ *ᵥ au.ofLp) j)
        (Matrix.of fun i (_ : Fin 1) ↦ (Yᵀ *ᵥ au.ofLp) i)
        Q := by rfl

private lemma posSemidef_finOne_iff (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M.PosSemidef ↔ 0 ≤ M 0 0 := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨_, h⟩
    simpa [dotProduct, Matrix.mulVec] using h (fun _ ↦ 1)
  · intro h0
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j
      simp [Fin.eq_zero i, Fin.eq_zero j]
    · have hsq : 0 ≤ x 0 * x 0 := mul_self_nonneg (x 0)
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_one]
      nlinarith

private lemma row_mul_inv_mul_col {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    (((Matrix.of fun (_ : Fin 1) j ↦ v j) * M *
      (Matrix.of fun (_ : Fin 1) j ↦ v j)ᴴ) 0 0) = v ⬝ᵥ M *ᵥ v := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Schur-complement equivalence for the state funnel-feasibility LMI** (Eq. (20h)):
for `Q.PosDef`, `funnelStateConstraintLMI ax bx xBar Q ⪰ 0`
holds if and only if `⟪ax, Q.toEuclideanLin ax⟫_ℝ ≤ (bx - ⟪ax, xBar⟫_ℝ) ^ 2`. -/
theorem funnelStateConstraintLMI_posSemidef_iff
    {Q : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosDef)
    (ax : EuclideanSpace ℝ (Fin nx)) (bx : ℝ) (xBar : EuclideanSpace ℝ (Fin nx)) :
    (funnelStateConstraintLMI ax bx xBar Q).PosSemidef ↔
      ⟪ax, Q.toEuclideanLin ax⟫_ℝ ≤ (bx - ⟪ax, xBar⟫_ℝ) ^ 2 := by
  let _ : Invertible Q := hQ.isUnit.invertible
  have hT : (Matrix.of fun (_ : Fin 1) j ↦ (Q *ᵥ ax.ofLp) j)ᴴ =
      Matrix.of fun i (_ : Fin 1) ↦ (Q *ᵥ ax.ofLp) i := by
    ext i j
    simp
  rw [funnelStateConstraintLMI_def, ← hT, hQ.fromBlocks₂₂, posSemidef_finOne_iff]
  simp only [Matrix.sub_apply, Matrix.of_apply, sub_nonneg, row_mul_inv_mul_col]
  have hquad : (Q *ᵥ ax.ofLp) ⬝ᵥ Q⁻¹ *ᵥ (Q *ᵥ ax.ofLp) = ⟪ax, Q.toEuclideanLin ax⟫_ℝ := by
    rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec,
      dotProduct_comm, Matrix.inner_toEuclideanLin_eq_dotProduct]
  rw [hquad]

/-- **Schur-complement equivalence for the input funnel-feasibility LMI** (Eq. (20j)):
for `Q.PosDef` and `K = Y * Q⁻¹`,
`funnelInputConstraintLMI au bu uBar Y Q ⪰ 0` holds if and only if
`⟪au, (K * Q * Kᵀ).toEuclideanLin au⟫_ℝ ≤ (bu - ⟪au, uBar⟫_ℝ) ^ 2`. -/
theorem funnelInputConstraintLMI_posSemidef_iff
    {Q : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosDef)
    (au : EuclideanSpace ℝ (Fin nu)) (bu : ℝ) (uBar : EuclideanSpace ℝ (Fin nu))
    (Y : Matrix (Fin nu) (Fin nx) ℝ) :
    (funnelInputConstraintLMI au bu uBar Y Q).PosSemidef ↔
      ⟪au, ((Y * Q⁻¹) * Q * (Y * Q⁻¹)ᵀ).toEuclideanLin au⟫_ℝ ≤ (bu - ⟪au, uBar⟫_ℝ) ^ 2 := by
  let _ : Invertible Q := hQ.isUnit.invertible
  have hQsymm : Qᵀ = Q := hQ.isHermitian
  have hT : (Matrix.of fun (_ : Fin 1) j ↦ (Yᵀ *ᵥ au.ofLp) j)ᴴ =
      Matrix.of fun i (_ : Fin 1) ↦ (Yᵀ *ᵥ au.ofLp) i := by
    ext i j
    simp
  rw [funnelInputConstraintLMI_def, ← hT, hQ.fromBlocks₂₂, posSemidef_finOne_iff]
  simp only [Matrix.sub_apply, Matrix.of_apply, sub_nonneg, row_mul_inv_mul_col]
  have hKQK : (Y * Q⁻¹) * Q * (Y * Q⁻¹)ᵀ = Y * Q⁻¹ * Yᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hQsymm, Matrix.mul_assoc Y Q⁻¹ Q,
      Matrix.inv_mul_of_invertible, Matrix.mul_one, Matrix.mul_assoc]
  have hquad : (Yᵀ *ᵥ au.ofLp) ⬝ᵥ Q⁻¹ *ᵥ (Yᵀ *ᵥ au.ofLp) =
      ⟪au, ((Y * Q⁻¹) * Q * (Y * Q⁻¹)ᵀ).toEuclideanLin au⟫_ℝ := by
    calc (Yᵀ *ᵥ au.ofLp) ⬝ᵥ Q⁻¹ *ᵥ (Yᵀ *ᵥ au.ofLp)
        = (au.ofLp ᵥ* Y) ⬝ᵥ Q⁻¹ *ᵥ (Yᵀ *ᵥ au.ofLp) := by rw [Matrix.mulVec_transpose]
      _ = au.ofLp ⬝ᵥ (Y * Q⁻¹ * Yᵀ) *ᵥ au.ofLp := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
              Matrix.mulVec_mulVec]
      _ = ⟪au, ((Y * Q⁻¹) * Q * (Y * Q⁻¹)ᵀ).toEuclideanLin au⟫_ℝ := by
            rw [hKQK, Matrix.inner_toEuclideanLin_eq_dotProduct]
  rw [hquad]

/-- When `Q.PosDef` and `⟪ax, xBar⟫_ℝ ≤ bx`, `funnelStateConstraintLMI ax bx xBar Q ⪰ 0`
certifies halfspace containment `shiftedEllipsoid xBar Q ⊆ {x | ⟪ax, x⟫_ℝ ≤ bx}`
(Eq. (20h) ↔ Eq. (10)). -/
theorem shiftedEllipsoid_subset_halfspace_of_funnelStateConstraintLMI
    {Q : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosDef)
    {ax : EuclideanSpace ℝ (Fin nx)} {bx : ℝ} {xBar : EuclideanSpace ℝ (Fin nx)}
    (hcenter : ⟪ax, xBar⟫_ℝ ≤ bx)
    (hlmi : (funnelStateConstraintLMI ax bx xBar Q).PosSemidef) :
    shiftedEllipsoid xBar Q ⊆ {x | ⟪ax, x⟫_ℝ ≤ bx} := by
  rw [ellipsoid_subset_halfspace_iff hQ]
  have hsq : ⟪ax, Q.toEuclideanLin ax⟫_ℝ ≤ (bx - ⟪ax, xBar⟫_ℝ) ^ 2 :=
    (funnelStateConstraintLMI_posSemidef_iff hQ ax bx xBar).mp hlmi
  have hsqrt : Real.sqrt ⟪ax, Q.toEuclideanLin ax⟫_ℝ ≤ bx - ⟪ax, xBar⟫_ℝ :=
    Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr hcenter, hsq⟩
  linarith

/-- When `Q.PosDef` and `⟪au, uBar⟫_ℝ ≤ bu`, `funnelInputConstraintLMI au bu uBar Y Q ⪰ 0`
certifies singular-safe linear-image halfspace containment
`{uBar} + (Y * Q⁻¹) '' stateEllipsoid Q ⊆ {u | ⟪au, u⟫_ℝ ≤ bu}`. -/
theorem image_stateEllipsoid_subset_halfspace_of_funnelInputConstraintLMI
    {Q : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosDef)
    {au : EuclideanSpace ℝ (Fin nu)} {bu : ℝ} {uBar : EuclideanSpace ℝ (Fin nu)}
    {Y : Matrix (Fin nu) (Fin nx) ℝ} (hcenter : ⟪au, uBar⟫_ℝ ≤ bu)
    (hlmi : (funnelInputConstraintLMI au bu uBar Y Q).PosSemidef) :
    ({uBar} + (Y * Q⁻¹).toEuclideanLin '' stateEllipsoid Q) ⊆ {u | ⟪au, u⟫_ℝ ≤ bu} := by
  rw [image_stateEllipsoid_subset_halfspace_iff hQ]
  have hsq : ⟪au, ((Y * Q⁻¹) * Q * (Y * Q⁻¹)ᵀ).toEuclideanLin au⟫_ℝ ≤ (bu - ⟪au, uBar⟫_ℝ) ^ 2 :=
    (funnelInputConstraintLMI_posSemidef_iff hQ au bu uBar Y).mp hlmi
  have hsqrt : Real.sqrt ⟪au, ((Y * Q⁻¹) * Q * (Y * Q⁻¹)ᵀ).toEuclideanLin au⟫_ℝ ≤
      bu - ⟪au, uBar⟫_ℝ :=
    Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr hcenter, hsq⟩
  linarith

/-- When `Q.PosDef`, `(K * Q * Kᵀ).PosDef` with `K = Y * Q⁻¹`, and `⟪au, uBar⟫_ℝ ≤ bu`,
`funnelInputConstraintLMI au bu uBar Y Q ⪰ 0` certifies halfspace containment
`shiftedEllipsoid uBar (K * Q * Kᵀ) ⊆ {u | ⟪au, u⟫_ℝ ≤ bu}`
(Eq. (20j) ↔ Eq. (10)). -/
theorem shiftedEllipsoid_subset_halfspace_of_funnelInputConstraintLMI
    {Q : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosDef)
    {au : EuclideanSpace ℝ (Fin nu)} {bu : ℝ} {uBar : EuclideanSpace ℝ (Fin nu)}
    {Y : Matrix (Fin nu) (Fin nx) ℝ}
    (hKQK : ((Y * Q⁻¹) * Q * (Y * Q⁻¹)ᵀ).PosDef)
    (hcenter : ⟪au, uBar⟫_ℝ ≤ bu)
    (hlmi : (funnelInputConstraintLMI au bu uBar Y Q).PosSemidef) :
    shiftedEllipsoid uBar ((Y * Q⁻¹) * Q * (Y * Q⁻¹)ᵀ) ⊆ {u | ⟪au, u⟫_ℝ ≤ bu} := by
  rw [ellipsoid_subset_halfspace_iff hKQK]
  have hsq : ⟪au, ((Y * Q⁻¹) * Q * (Y * Q⁻¹)ᵀ).toEuclideanLin au⟫_ℝ ≤ (bu - ⟪au, uBar⟫_ℝ) ^ 2 :=
    (funnelInputConstraintLMI_posSemidef_iff hQ au bu uBar Y).mp hlmi
  have hsqrt : Real.sqrt ⟪au, ((Y * Q⁻¹) * Q * (Y * Q⁻¹)ᵀ).toEuclideanLin au⟫_ℝ ≤
      bu - ⟪au, uBar⟫_ℝ :=
    Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr hcenter, hsq⟩
  linarith

/-- Feasibility of the funnel update SDP (Eq. (20), Section 3.2.3):
`Q k ≻ 0`, `νp k > 0`, `lamW k > 0`, diameter LMIs `Q_k ⪯ μ_k^Q I` (Eq. (20c)) and
`[[μ_k^K I, Y_k], [Y_kᵀ, Q_k]] ⪰ 0` (Eq. (20e)), contraction LMI (Eq. (17)),
linearized state and input funnel-feasibility LMIs (Eqs. (20h) and (20j)),
and boundary Loewner inclusions `Q_i ⪯ Q_0` and `Q_N ⪯ Q_f` (Eq. (20k)). -/
def IsFunnelSDPFeasible (N mx mu : ℕ)
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (E : Fin N → Matrix (Fin nx) (Fin np) ℝ) (F : Fin N → Matrix (Fin nx) (Fin nw) ℝ)
    (C : Fin N → Matrix (Fin nq) (Fin nx) ℝ) (D : Fin N → Matrix (Fin nq) (Fin nu) ℝ)
    (G : Fin N → Matrix (Fin nq) (Fin nw) ℝ) (Qi Qf : Matrix (Fin nx) (Fin nx) ℝ)
    (ax : Fin N → Fin mx → EuclideanSpace ℝ (Fin nx)) (bx : Fin N → Fin mx → ℝ)
    (au : Fin N → Fin mu → EuclideanSpace ℝ (Fin nu)) (bu : Fin N → Fin mu → ℝ)
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar : Fin N → EuclideanSpace ℝ (Fin nu))
    (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ) (Y : Fin N → Matrix (Fin nu) (Fin nx) ℝ)
    (α : ℝ) (γ νp lamW μ : Fin N → ℝ) (ν : Fin (N + 1) → ℝ) : Prop :=
  (∀ k : Fin (N + 1), (Q k).PosDef) ∧
  (∀ k : Fin N, 0 < νp k ∧ 0 < lamW k) ∧
  (∀ k : Fin (N + 1), Q k ≤ ν k • (1 : Matrix (Fin nx) (Fin nx) ℝ)) ∧
  (∀ k : Fin N,
    (Matrix.fromBlocks (μ k • (1 : Matrix (Fin nu) (Fin nu) ℝ))
      (Y k) (Y k)ᵀ (Q k.castSucc)).PosSemidef) ∧
  (∀ k : Fin N,
    (funnelLMIMatrix (A k) (B k) (E k) (F k) (C k) (D k) (G k)
      (Q k.castSucc) (Q k.succ) (Y k) α (γ k) (νp k) (lamW k)).PosSemidef) ∧
  (∀ (k : Fin N) (i : Fin mx),
    (funnelStateConstraintLMI (ax k i) (bx k i) (xBar k.castSucc) (Q k.castSucc)).PosSemidef) ∧
  (∀ (k : Fin N) (j : Fin mu),
    (funnelInputConstraintLMI (au k j) (bu k j) (uBar k) (Y k) (Q k.castSucc)).PosSemidef) ∧
  Qi ≤ Q 0 ∧ Q (Fin.last N) ≤ Qf

/-- Definitional expansion of `IsFunnelSDPFeasible`. -/
lemma isFunnelSDPFeasible_def (N mx mu : ℕ)
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (E : Fin N → Matrix (Fin nx) (Fin np) ℝ) (F : Fin N → Matrix (Fin nx) (Fin nw) ℝ)
    (C : Fin N → Matrix (Fin nq) (Fin nx) ℝ) (D : Fin N → Matrix (Fin nq) (Fin nu) ℝ)
    (G : Fin N → Matrix (Fin nq) (Fin nw) ℝ) (Qi Qf : Matrix (Fin nx) (Fin nx) ℝ)
    (ax : Fin N → Fin mx → EuclideanSpace ℝ (Fin nx)) (bx : Fin N → Fin mx → ℝ)
    (au : Fin N → Fin mu → EuclideanSpace ℝ (Fin nu)) (bu : Fin N → Fin mu → ℝ)
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar : Fin N → EuclideanSpace ℝ (Fin nu))
    (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ) (Y : Fin N → Matrix (Fin nu) (Fin nx) ℝ)
    (α : ℝ) (γ νp lamW μ : Fin N → ℝ) (ν : Fin (N + 1) → ℝ) :
    IsFunnelSDPFeasible N mx mu A B E F C D G Qi Qf ax bx au bu xBar uBar Q Y α γ νp lamW μ ν ↔
      (∀ k : Fin (N + 1), (Q k).PosDef) ∧
      (∀ k : Fin N, 0 < νp k ∧ 0 < lamW k) ∧
      (∀ k : Fin (N + 1), Q k ≤ ν k • (1 : Matrix (Fin nx) (Fin nx) ℝ)) ∧
      (∀ k : Fin N,
        (Matrix.fromBlocks (μ k • (1 : Matrix (Fin nu) (Fin nu) ℝ))
          (Y k) (Y k)ᵀ (Q k.castSucc)).PosSemidef) ∧
      (∀ k : Fin N,
        (funnelLMIMatrix (A k) (B k) (E k) (F k) (C k) (D k) (G k)
          (Q k.castSucc) (Q k.succ) (Y k) α (γ k) (νp k) (lamW k)).PosSemidef) ∧
      (∀ (k : Fin N) (i : Fin mx),
        (funnelStateConstraintLMI (ax k i) (bx k i) (xBar k.castSucc)
          (Q k.castSucc)).PosSemidef) ∧
      (∀ (k : Fin N) (j : Fin mu),
        (funnelInputConstraintLMI (au k j) (bu k j) (uBar k) (Y k) (Q k.castSucc)).PosSemidef) ∧
      Qi ≤ Q 0 ∧ Q (Fin.last N) ≤ Qf := by exact Iff.rfl

/-- Any feasible solution of the funnel update SDP `IsFunnelSDPFeasible` (with `γ k > 0` and
`Qi.PosDef`) certifies the Lyapunov contraction condition (Eqs. (16a)–(16c)) for
`K k = Y k * (Q k)⁻¹`, the input-ellipsoid Loewner bounds `K_k Q_k K_kᵀ ⪯ μ_k I`
(Eq. (7e)), and the initial/final boundary ellipsoid inclusions
(Eqs. (7g)–(8)). -/
theorem IsFunnelSDPFeasible.satisfiesLyapunovAndInputAndBoundary {N mx mu : ℕ}
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {E : Fin N → Matrix (Fin nx) (Fin np) ℝ} {F : Fin N → Matrix (Fin nx) (Fin nw) ℝ}
    {C : Fin N → Matrix (Fin nq) (Fin nx) ℝ} {D : Fin N → Matrix (Fin nq) (Fin nu) ℝ}
    {G : Fin N → Matrix (Fin nq) (Fin nw) ℝ} {Qi Qf : Matrix (Fin nx) (Fin nx) ℝ}
    {ax : Fin N → Fin mx → EuclideanSpace ℝ (Fin nx)} {bx : Fin N → Fin mx → ℝ}
    {au : Fin N → Fin mu → EuclideanSpace ℝ (Fin nu)} {bu : Fin N → Fin mu → ℝ}
    {xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {uBar : Fin N → EuclideanSpace ℝ (Fin nu)}
    {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ} {Y : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    {α : ℝ} {γ νp lamW μ : Fin N → ℝ} {ν : Fin (N + 1) → ℝ}
    (hQi : Qi.PosDef) (hγ : ∀ k : Fin N, 0 < γ k)
    (hfeas : IsFunnelSDPFeasible N mx mu A B E F C D G Qi Qf ax bx au bu xBar uBar
      Q Y α γ νp lamW μ ν)
    (x0 xf : EuclideanSpace ℝ (Fin nx)) :
    let K : Fin N → Matrix (Fin nu) (Fin nx) ℝ := fun k ↦ Y k * (Q k.castSucc)⁻¹
    SatisfiesLyapunovCondition N A B E F C D G Q K α γ ∧
    (∀ k : Fin N, K k * Q k.castSucc * (K k)ᵀ ≤ μ k • (1 : Matrix (Fin nu) (Fin nu) ℝ)) ∧
    shiftedEllipsoid x0 Qi ⊆ shiftedEllipsoid x0 (Q 0) ∧
    shiftedEllipsoid xf (Q (Fin.last N)) ⊆ shiftedEllipsoid xf Qf := by
  intro K
  rw [isFunnelSDPFeasible_def] at hfeas
  rcases hfeas with ⟨hQ, hpos, -, hminK, hLMI, -, -, hQ0, hQN⟩
  refine ⟨lyapunovCondition_of_lmi A B E F C D G Q Y α γ νp lamW hQ hγ
      (fun k ↦ (hpos k).1) (fun k ↦ (hpos k).2) hLMI,
    fun k ↦ ?_, boundaryEllipsoid_subset_of_loewner x0 hQi hQ0,
    boundaryEllipsoid_subset_of_loewner xf (hQ (Fin.last N)) hQN⟩
  let _ : Invertible (Q k.castSucc) := (hQ k.castSucc).isUnit.invertible
  have hYK : K k * Q k.castSucc = Y k := by
    rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
  exact (schur_inputBound_iff (hQ k.castSucc) (K k) (μ k)).mp (hYK ▸ hminK k)

/-- Any feasible solution of `IsFunnelSDPFeasible` whose nominal trajectory `(xBar, uBar)`
satisfies the linearized halfspace constraints `⟪ax k i, xBar k.castSucc⟫_ℝ ≤ bx k i` and
`⟪au k j, uBar k⟫_ℝ ≤ bu k j` ensures that the state ellipsoids `{xBar k} ⊕ E_{Q k}` and
linear-image input ellipsoids `{uBar k} + K k '' E_{Q k}` lie inside the linearized polytopes
`P_k^x` and `P_k^u` (Eqs. (20h)–(20j)). -/
theorem IsFunnelSDPFeasible.satisfiesPolytopeFeasibility {N mx mu : ℕ}
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {E : Fin N → Matrix (Fin nx) (Fin np) ℝ} {F : Fin N → Matrix (Fin nx) (Fin nw) ℝ}
    {C : Fin N → Matrix (Fin nq) (Fin nx) ℝ} {D : Fin N → Matrix (Fin nq) (Fin nu) ℝ}
    {G : Fin N → Matrix (Fin nq) (Fin nw) ℝ} {Qi Qf : Matrix (Fin nx) (Fin nx) ℝ}
    {ax : Fin N → Fin mx → EuclideanSpace ℝ (Fin nx)} {bx : Fin N → Fin mx → ℝ}
    {au : Fin N → Fin mu → EuclideanSpace ℝ (Fin nu)} {bu : Fin N → Fin mu → ℝ}
    {xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {uBar : Fin N → EuclideanSpace ℝ (Fin nu)}
    {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ} {Y : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    {α : ℝ} {γ νp lamW μ : Fin N → ℝ} {ν : Fin (N + 1) → ℝ}
    (hfeas : IsFunnelSDPFeasible N mx mu A B E F C D G Qi Qf ax bx au bu xBar uBar
      Q Y α γ νp lamW μ ν)
    (hx_center : ∀ (k : Fin N) (i : Fin mx), ⟪ax k i, xBar k.castSucc⟫_ℝ ≤ bx k i)
    (hu_center : ∀ (k : Fin N) (j : Fin mu), ⟪au k j, uBar k⟫_ℝ ≤ bu k j) :
    let K : Fin N → Matrix (Fin nu) (Fin nx) ℝ := fun k ↦ Y k * (Q k.castSucc)⁻¹
    (∀ (k : Fin N) (i : Fin mx),
      shiftedEllipsoid (xBar k.castSucc) (Q k.castSucc) ⊆ {x | ⟪ax k i, x⟫_ℝ ≤ bx k i}) ∧
    (∀ (k : Fin N) (j : Fin mu),
      ({uBar k} + (K k).toEuclideanLin '' stateEllipsoid (Q k.castSucc)) ⊆
        {u | ⟪au k j, u⟫_ℝ ≤ bu k j}) := by
  intro K
  rw [isFunnelSDPFeasible_def] at hfeas
  rcases hfeas with ⟨hQ, -, -, -, -, hstate, hinput, -⟩
  exact ⟨fun k i ↦ shiftedEllipsoid_subset_halfspace_of_funnelStateConstraintLMI
      (hQ k.castSucc) (hx_center k i) (hstate k i),
    fun k j ↦ image_stateEllipsoid_subset_halfspace_of_funnelInputConstraintLMI
      (hQ k.castSucc) (hu_center k j) (hinput k j)⟩

end FunnelSDP

end Papers.arxiv_2209_03535
