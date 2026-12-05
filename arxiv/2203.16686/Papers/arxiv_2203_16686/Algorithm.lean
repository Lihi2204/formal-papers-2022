module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demyan Yarmoshik, Alexander Rogozin, Oleg.
   O. Khamisov, Pavel Dvurechensky, Alexander Gasnikov, "Decentralized convex optimization under
   affine constraints for power systems control", arXiv:2203.16686 (v1),
   https://arxiv.org/abs/2203.16686. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2203_16686.SaddleState

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Decentralized Extragradient Algorithm, Node-wise Clipping, and General Convex Sets

Formalization of Section 5 (`alg:extragrad`) and Remark 1 (`noneuclidian`) of D. Yarmoshik,
A. Rogozin, O. O. Khamisov, P. Dvurechensky, and A. Gasnikov, *Decentralized convex optimization
under affine constraints for power systems control* (`arXiv:2203.16686v1`).

## Main declarations

- **Unweighted and block-weighted decentralized Extragradient**: `decentralizedInit`,
  `decentralizedExtragradientHalf`--`decentralizedExtragradientAvg`,
  `weightedDecentralizedHalf`--`weightedDecentralizedAvg`, and explicit node-wise clipping updates.
- **Omitted shared-adjoint counterexample and general convex-set extension**:
  `literalAlg1TbxHalf`, `literalAlg1Step`, `alg1_omitted_shared_adjoint_counterexample`,
  `remark1_generalConvexSet_saddle_gap_le`.

## Source correspondence

- Section 5 (`alg:extragrad`, `main.tex:403-482`) and Remark 1 (`noneuclidian`, `main.tex:734-736`)
  of `main.tex` (`arXiv:2203.16686v1`).

## Formalization Notes

In Algorithm 1 (`alg:extragrad`, `main.tex:420, 438`), the shared-copy primal updates omit the
shared-constraint adjoint term `- h (Ãᵀ, C̃ᵀ) ỹ^k` arising from differentiating `(eq:sf-sp:d)`
respect to `x̃^k`. Both the repaired operator (`distPrimalGrad`) and the literal unedited step
(`literalAlg1Step`, refuted at a saddle point in `alg1_omitted_shared_adjoint_counterexample`) are
formalized below.
-/

public section

open Module InnerProductSpace
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2203_16686

/-! ### 3. Algorithm 1: Decentralized Extragradient and Node-wise Clipping Updates -/

section DecentralizedExtragradient

/-- Initial state `(bx₀, tbx₀, 0, 0, 0, 0)` of Algorithm 1 (`main.tex:414`). -/
def decentralizedInit {l : ℕ} (P : DistributedProgram l) (bx₀ : PrivateSpace P)
    (tbx₀ : SharedCopies P) : SaddleState P :=
  mkSaddleState P bx₀ tbx₀ 0 0 0 0

theorem decentralizedInit_def {l : ℕ} (P : DistributedProgram l) (bx₀ : PrivateSpace P)
    (tbx₀ : SharedCopies P) : decentralizedInit P bx₀ tbx₀ = mkSaddleState P bx₀ tbx₀ 0 0 0 0 := by
  rfl

/-- Feasibility of `decentralizedInit P bx₀ tbx₀` in `algSaddleSet P`. -/
@[grind =] theorem decentralizedInit_mem_algSaddleSet_iff {l : ℕ} {P : DistributedProgram l}
    {bx₀ : PrivateSpace P} {tbx₀ : SharedCopies P} :
    decentralizedInit P bx₀ tbx₀ ∈ algSaddleSet P ↔
      bx₀ ∈ privateBoxSet P ∧ tbx₀ ∈ sharedCopiesBox P := by
  rw [decentralizedInit_def, mem_algSaddleSet_iff, sumLeftPiLp_mkSaddleState,
    sumRightPiLp_mkSaddleState, mem_algPrimalSet_iff, mem_algDualSet_iff, mem_distPrimalSet_iff,
    mem_distDualSet_iff]
  simp only [mkPrimalState_zero, mkPrimalState_one, mkPrimalState_two, mkDualState_zero,
    mkDualState_one, mkDualState_two, Set.mem_univ, and_true]
  exact and_iff_left ⟨fun _ ↦ zero_mem_dualCone P.m P.h,
    fun _ ↦ zero_mem_dualCone P.mShared P.hShared⟩

/-- Unweighted decentralized Extragradient half-step (`main.tex:416-431`, repaired). -/
noncomputable def decentralizedExtragradientHalf {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z : SaddleState P) : SaddleState P :=
  Optimization.mirrorProxHalf (algSaddleSet P) h (distSaddleOp P W gX gTx) z

theorem decentralizedExtragradientHalf_def {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z : SaddleState P) :
    decentralizedExtragradientHalf P W gX gTx h z =
      Optimization.mirrorProxHalf (algSaddleSet P) h (distSaddleOp P W gX gTx) z := by rfl

/-- Unweighted decentralized Extragradient full step (`main.tex:434-449`, repaired). -/
noncomputable def decentralizedExtragradientStep {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z : SaddleState P) : SaddleState P :=
  Optimization.mirrorProxStep (algSaddleSet P) h (distSaddleOp P W gX gTx) z

theorem decentralizedExtragradientStep_def {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z : SaddleState P) :
    decentralizedExtragradientStep P W gX gTx h z =
      Optimization.mirrorProxStep (algSaddleSet P) h (distSaddleOp P W gX gTx) z := by rfl

/-- Unweighted decentralized Extragradient iterate sequence (`alg:extragrad`). -/
noncomputable def decentralizedExtragradientSeq {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z₀ : SaddleState P) : ℕ → SaddleState P :=
  Optimization.mirrorProxSeq (algSaddleSet P) h (distSaddleOp P W gX gTx) z₀

theorem decentralizedExtragradientSeq_def {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z₀ : SaddleState P) :
    decentralizedExtragradientSeq P W gX gTx h z₀ =
      Optimization.mirrorProxSeq (algSaddleSet P) h (distSaddleOp P W gX gTx) z₀ := by rfl

@[simp, grind =] theorem decentralizedExtragradientSeq_zero {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z₀ : SaddleState P) :
    decentralizedExtragradientSeq P W gX gTx h z₀ 0 = z₀ := by rfl

@[simp, grind =] theorem decentralizedExtragradientSeq_succ {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z₀ : SaddleState P) (i : ℕ) :
    decentralizedExtragradientSeq P W gX gTx h z₀ (i + 1) =
      decentralizedExtragradientStep P W gX gTx h
        (decentralizedExtragradientSeq P W gX gTx h z₀ i) := by rfl

/-- Unweighted decentralized Extragradient half-step iterate sequence. -/
noncomputable def decentralizedExtragradientHalfSeq {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z₀ : SaddleState P) (i : ℕ) : SaddleState P :=
  Optimization.mirrorProxHalfSeq (algSaddleSet P) h (distSaddleOp P W gX gTx) z₀ i

theorem decentralizedExtragradientHalfSeq_def {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z₀ : SaddleState P) (i : ℕ) :
    decentralizedExtragradientHalfSeq P W gX gTx h z₀ i =
      decentralizedExtragradientHalf P W gX gTx h
        (decentralizedExtragradientSeq P W gX gTx h z₀ i) := by rfl

/-- Ergodic half-step average `(1 / N) ∑_{i=0}^{N-1} z_{i + 1/2}` (`main.tex:478`). -/
noncomputable def decentralizedExtragradientAvg {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z₀ : SaddleState P) (N : ℕ) : SaddleState P :=
  Optimization.mirrorProxAvg (algSaddleSet P) h (distSaddleOp P W gX gTx) z₀ N

theorem decentralizedExtragradientAvg_def {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z₀ : SaddleState P) (N : ℕ) :
    decentralizedExtragradientAvg P W gX gTx h z₀ N =
      (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, decentralizedExtragradientHalfSeq P W gX gTx h z₀ i := by
  rfl


/-- Node-wise half-step private primal update (`main.tex:419`) via coordinatewise box clipping. -/
theorem decentralizedExtragradientHalf_bx_apply {l : ℕ} {P : DistributedProgram l}
    (hx : ∀ k i, P.xLo k i ≤ P.xHi k i) (htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z : SaddleState P) (k : Fin l) :
    decentralizedExtragradientHalf P W gX gTx h z (.inl 0) k =
      WithLp.toLp 2 fun i ↦ max (P.xLo k i) (min (P.xHi k i)
        ((z (.inl 0) k - h • gX k (z (.inl 0) k) (z (.inl 1) k) -
          h • localAdjoint P k (z (.inr 0) k)) i)) := by
  rw [decentralizedExtragradientHalf_def, Optimization.mirrorProxHalf_def,
    metricProj_algSaddleSet_apply hx htx _ (.inl 0),
    show Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
      (algPrimalBlocks P) (algDualBlocks P) (.inl 0) = algPrimalBlocks P 0 from rfl,
    algPrimalBlocks_zero]
  change (Optimization.metricProj (privateBoxSet P) _).ofLp k = _
  rw [privateBoxSet_def, Optimization.metricProj_productSet
    (fun j ↦ nonempty_privateBox_iff.mpr (hx j)) (isClosed_privateBox P) (convex_privateBox P),
    metricProj_privateBox (hx k)]
  congr 1; funext i; congr 2
  simp only [PiLp.sub_apply, PiLp.smul_apply, distSaddleOp_inl_zero_apply, PiLp.add_apply,
    smul_eq_mul]
  ring

/-- Node-wise half-step shared-copy primal update (`main.tex:420`, repaired with
`- h • sharedAdjoint P (tby k)`) via coordinatewise box clipping. -/
theorem decentralizedExtragradientHalf_tbx_apply {l : ℕ} {P : DistributedProgram l}
    (hx : ∀ k i, P.xLo k i ≤ P.xHi k i) (htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z : SaddleState P) (k : Fin l) :
    decentralizedExtragradientHalf P W gX gTx h z (.inl 1) k =
      WithLp.toLp 2 fun i ↦ max (P.xTildeLo i) (min (P.xTildeHi i)
        ((z (.inl 1) k - h • gTx k (z (.inl 0) k) (z (.inl 1) k) -
          h • sharedAdjoint P (z (.inr 1) k) - h • commAction W (z (.inr 2)) k) i)) := by
  rw [decentralizedExtragradientHalf_def, Optimization.mirrorProxHalf_def,
    metricProj_algSaddleSet_apply hx htx _ (.inl 1),
    show Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
      (algPrimalBlocks P) (algDualBlocks P) (.inl 1) = algPrimalBlocks P 1 from rfl,
    algPrimalBlocks_one]
  change (Optimization.metricProj (sharedCopiesBox P) _).ofLp k = _
  rw [sharedCopiesBox_def, Optimization.metricProj_productSet
    (fun _ ↦ nonempty_sharedBox_iff.mpr htx) (fun _ ↦ isClosed_sharedBox P)
    (fun _ ↦ convex_sharedBox P), metricProj_sharedBox htx]
  congr 1; funext i; congr 2
  simp only [PiLp.sub_apply, PiLp.smul_apply, distSaddleOp_inl_one_apply, PiLp.add_apply,
    smul_eq_mul]
  ring

/-- Node-wise half-step dual-consensus multiplier update (`main.tex:429`). -/
theorem decentralizedExtragradientHalf_bz_apply {l : ℕ} {P : DistributedProgram l}
    (hx : ∀ k i, P.xLo k i ≤ P.xHi k i) (htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z : SaddleState P) (k : Fin l) :
    decentralizedExtragradientHalf P W gX gTx h z (.inl 2) k =
      z (.inl 2) k - h • commAction W (z (.inr 0)) k := by
  rw [decentralizedExtragradientHalf_def, Optimization.mirrorProxHalf_def,
    metricProj_algSaddleSet_apply hx htx _ (.inl 2),
    show Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
      (algPrimalBlocks P) (algDualBlocks P) (.inl 2) = algPrimalBlocks P 2 from rfl,
    algPrimalBlocks_two]
  change (Optimization.metricProj (Set.univ : Set (DistDualSpace l P.m P.h)) _).ofLp k = _
  rw [Optimization.metricProj_eq_self (Set.mem_univ _)]
  simp only [PiLp.sub_apply, PiLp.smul_apply, distSaddleOp_inl_two_apply]

/-- Node-wise half-step coupled dual multiplier update (`main.tex:422-423`) via cone clipping. -/
theorem decentralizedExtragradientHalf_by_apply {l : ℕ} {P : DistributedProgram l}
    (hx : ∀ k i, P.xLo k i ≤ P.xHi k i) (htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z : SaddleState P) (k : Fin l) :
    decentralizedExtragradientHalf P W gX gTx h z (.inr 0) k =
      let raw := z (.inr 0) k + h • localResidual P k (z (.inl 0) k) +
        h • commAction W (z (.inl 2)) k
      WithLp.toLp 2 (Sum.elim (fun i ↦ raw (Sum.inl i)) (fun j ↦ max 0 (raw (Sum.inr j)))) := by
  rw [decentralizedExtragradientHalf_def, Optimization.mirrorProxHalf_def,
    metricProj_algSaddleSet_apply hx htx _ (.inr 0),
    show Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
      (algPrimalBlocks P) (algDualBlocks P) (.inr 0) = algDualBlocks P 0 from rfl,
    algDualBlocks_zero]
  change (Optimization.metricProj (distDualCone l P.m P.h) _).ofLp k = _
  rw [distDualCone_def, Optimization.metricProj_productSet (fun _ ↦ ⟨0, zero_mem_dualCone _ _⟩)
    (fun _ ↦ isClosed_dualCone _ _) (fun _ ↦ convex_dualCone _ _), metricProj_dualCone]
  have hraw : (z - h • distSaddleOp P W gX gTx z) (.inr 0) k =
      z (.inr 0) k + h • localResidual P k (z (.inl 0) k) + h • commAction W (z (.inl 2)) k := by
    rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply,
      distSaddleOp_inr_zero_apply, smul_neg, sub_neg_eq_add, smul_add, ← add_assoc]
  rw [hraw]

/-- Node-wise half-step shared dual multiplier update (`main.tex:425-426`) via cone clipping. -/
theorem decentralizedExtragradientHalf_tby_apply {l : ℕ} {P : DistributedProgram l}
    (hx : ∀ k i, P.xLo k i ≤ P.xHi k i) (htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z : SaddleState P) (k : Fin l) :
    decentralizedExtragradientHalf P W gX gTx h z (.inr 1) k =
      let raw := z (.inr 1) k + h • sharedResidual P (z (.inl 1) k)
      WithLp.toLp 2 (Sum.elim (fun i ↦ raw (Sum.inl i)) (fun j ↦ max 0 (raw (Sum.inr j)))) := by
  rw [decentralizedExtragradientHalf_def, Optimization.mirrorProxHalf_def,
    metricProj_algSaddleSet_apply hx htx _ (.inr 1),
    show Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
      (algPrimalBlocks P) (algDualBlocks P) (.inr 1) = algDualBlocks P 1 from rfl,
    algDualBlocks_one]
  change (Optimization.metricProj (distDualCone l P.mShared P.hShared) _).ofLp k = _
  rw [distDualCone_def, Optimization.metricProj_productSet (fun _ ↦ ⟨0, zero_mem_dualCone _ _⟩)
    (fun _ ↦ isClosed_dualCone _ _) (fun _ ↦ convex_dualCone _ _), metricProj_dualCone]
  have hraw : (z - h • distSaddleOp P W gX gTx z) (.inr 1) k =
      z (.inr 1) k + h • sharedResidual P (z (.inl 1) k) := by
    rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply,
      distSaddleOp_inr_one_apply, smul_neg, sub_neg_eq_add]
  rw [hraw]

/-- Node-wise half-step primal-consensus multiplier update (`main.tex:430`). -/
theorem decentralizedExtragradientHalf_tbz_apply {l : ℕ} {P : DistributedProgram l}
    (hx : ∀ k i, P.xLo k i ≤ P.xHi k i) (htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z : SaddleState P) (k : Fin l) :
    decentralizedExtragradientHalf P W gX gTx h z (.inr 2) k =
      z (.inr 2) k + h • commAction W (z (.inl 1)) k := by
  rw [decentralizedExtragradientHalf_def, Optimization.mirrorProxHalf_def,
    metricProj_algSaddleSet_apply hx htx _ (.inr 2),
    show Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
      (algPrimalBlocks P) (algDualBlocks P) (.inr 2) = algDualBlocks P 2 from rfl,
    algDualBlocks_two]
  change (Optimization.metricProj (Set.univ : Set (SharedCopies P)) _).ofLp k = _
  rw [Optimization.metricProj_eq_self (Set.mem_univ _)]
  simp only [PiLp.sub_apply, PiLp.smul_apply, distSaddleOp_inr_two_apply, smul_neg,
    sub_neg_eq_add]

/-- Node-wise full-step private primal update (`main.tex:437`). -/
theorem decentralizedExtragradientStep_bx_apply {l : ℕ} {P : DistributedProgram l}
    (hx : ∀ k i, P.xLo k i ≤ P.xHi k i) (htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z : SaddleState P) (k : Fin l) :
    let zh := decentralizedExtragradientHalf P W gX gTx h z
    decentralizedExtragradientStep P W gX gTx h z (.inl 0) k =
      WithLp.toLp 2 fun i ↦ max (P.xLo k i) (min (P.xHi k i)
        ((z (.inl 0) k - h • gX k (zh (.inl 0) k) (zh (.inl 1) k) -
          h • localAdjoint P k (zh (.inr 0) k)) i)) := by
  intro zh
  rw [decentralizedExtragradientStep_def, Optimization.mirrorProxStep_def,
    ← decentralizedExtragradientHalf_def, metricProj_algSaddleSet_apply hx htx _ (.inl 0),
    show Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
      (algPrimalBlocks P) (algDualBlocks P) (.inl 0) = algPrimalBlocks P 0 from rfl,
    algPrimalBlocks_zero]
  change (Optimization.metricProj (privateBoxSet P) _).ofLp k = _
  rw [privateBoxSet_def, Optimization.metricProj_productSet
    (fun j ↦ nonempty_privateBox_iff.mpr (hx j)) (isClosed_privateBox P) (convex_privateBox P),
    metricProj_privateBox (hx k)]
  congr 1; funext i; congr 2
  simp only [PiLp.sub_apply, PiLp.smul_apply, distSaddleOp_inl_zero_apply, PiLp.add_apply,
    smul_eq_mul]
  ring

/-- Node-wise full-step shared-copy primal update (`main.tex:438`, repaired with
`- h • sharedAdjoint P (tby_{1/2} k)`). -/
theorem decentralizedExtragradientStep_tbx_apply {l : ℕ} {P : DistributedProgram l}
    (hx : ∀ k i, P.xLo k i ≤ P.xHi k i) (htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z : SaddleState P) (k : Fin l) :
    let zh := decentralizedExtragradientHalf P W gX gTx h z
    decentralizedExtragradientStep P W gX gTx h z (.inl 1) k =
      WithLp.toLp 2 fun i ↦ max (P.xTildeLo i) (min (P.xTildeHi i)
        ((z (.inl 1) k - h • gTx k (zh (.inl 0) k) (zh (.inl 1) k) -
          h • sharedAdjoint P (zh (.inr 1) k) - h • commAction W (zh (.inr 2)) k) i)) := by
  intro zh
  rw [decentralizedExtragradientStep_def, Optimization.mirrorProxStep_def,
    ← decentralizedExtragradientHalf_def, metricProj_algSaddleSet_apply hx htx _ (.inl 1),
    show Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
      (algPrimalBlocks P) (algDualBlocks P) (.inl 1) = algPrimalBlocks P 1 from rfl,
    algPrimalBlocks_one]
  change (Optimization.metricProj (sharedCopiesBox P) _).ofLp k = _
  rw [sharedCopiesBox_def, Optimization.metricProj_productSet
    (fun _ ↦ nonempty_sharedBox_iff.mpr htx) (fun _ ↦ isClosed_sharedBox P)
    (fun _ ↦ convex_sharedBox P), metricProj_sharedBox htx]
  congr 1; funext i; congr 2
  simp only [PiLp.sub_apply, PiLp.smul_apply, distSaddleOp_inl_one_apply, PiLp.add_apply,
    smul_eq_mul]
  ring

/-- Node-wise full-step dual-consensus multiplier update (`main.tex:447`). -/
theorem decentralizedExtragradientStep_bz_apply {l : ℕ} {P : DistributedProgram l}
    (hx : ∀ k i, P.xLo k i ≤ P.xHi k i) (htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z : SaddleState P) (k : Fin l) :
    let zh := decentralizedExtragradientHalf P W gX gTx h z
    decentralizedExtragradientStep P W gX gTx h z (.inl 2) k =
      z (.inl 2) k - h • commAction W (zh (.inr 0)) k := by
  intro zh
  rw [decentralizedExtragradientStep_def, Optimization.mirrorProxStep_def,
    ← decentralizedExtragradientHalf_def, metricProj_algSaddleSet_apply hx htx _ (.inl 2),
    show Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
      (algPrimalBlocks P) (algDualBlocks P) (.inl 2) = algPrimalBlocks P 2 from rfl,
    algPrimalBlocks_two]
  change (Optimization.metricProj (Set.univ : Set (DistDualSpace l P.m P.h)) _).ofLp k = _
  rw [Optimization.metricProj_eq_self (Set.mem_univ _)]
  simp only [PiLp.sub_apply, PiLp.smul_apply, distSaddleOp_inl_two_apply]
  rfl

/-- Node-wise full-step coupled dual multiplier update (`main.tex:440-441`). -/
theorem decentralizedExtragradientStep_by_apply {l : ℕ} {P : DistributedProgram l}
    (hx : ∀ k i, P.xLo k i ≤ P.xHi k i) (htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z : SaddleState P) (k : Fin l) :
    let zh := decentralizedExtragradientHalf P W gX gTx h z
    let raw := z (.inr 0) k + h • localResidual P k (zh (.inl 0) k) +
      h • commAction W (zh (.inl 2)) k
    decentralizedExtragradientStep P W gX gTx h z (.inr 0) k =
      WithLp.toLp 2 (Sum.elim (fun i ↦ raw (Sum.inl i)) (fun j ↦ max 0 (raw (Sum.inr j)))) := by
  intro zh raw
  rw [decentralizedExtragradientStep_def, Optimization.mirrorProxStep_def,
    ← decentralizedExtragradientHalf_def, metricProj_algSaddleSet_apply hx htx _ (.inr 0),
    show Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
      (algPrimalBlocks P) (algDualBlocks P) (.inr 0) = algDualBlocks P 0 from rfl,
    algDualBlocks_zero]
  change (Optimization.metricProj (distDualCone l P.m P.h) _).ofLp k = _
  rw [distDualCone_def, Optimization.metricProj_productSet (fun _ ↦ ⟨0, zero_mem_dualCone _ _⟩)
    (fun _ ↦ isClosed_dualCone _ _) (fun _ ↦ convex_dualCone _ _), metricProj_dualCone]
  have hraw : (z - h • distSaddleOp P W gX gTx zh) (.inr 0) k = raw := by
    rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply,
      distSaddleOp_inr_zero_apply, smul_neg, sub_neg_eq_add, smul_add, ← add_assoc]
  rw [hraw]

/-- Node-wise full-step shared dual multiplier update (`main.tex:443-444`). -/
theorem decentralizedExtragradientStep_tby_apply {l : ℕ} {P : DistributedProgram l}
    (hx : ∀ k i, P.xLo k i ≤ P.xHi k i) (htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z : SaddleState P) (k : Fin l) :
    let zh := decentralizedExtragradientHalf P W gX gTx h z
    let raw := z (.inr 1) k + h • sharedResidual P (zh (.inl 1) k)
    decentralizedExtragradientStep P W gX gTx h z (.inr 1) k =
      WithLp.toLp 2 (Sum.elim (fun i ↦ raw (Sum.inl i)) (fun j ↦ max 0 (raw (Sum.inr j)))) := by
  intro zh raw
  rw [decentralizedExtragradientStep_def, Optimization.mirrorProxStep_def,
    ← decentralizedExtragradientHalf_def, metricProj_algSaddleSet_apply hx htx _ (.inr 1),
    show Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
      (algPrimalBlocks P) (algDualBlocks P) (.inr 1) = algDualBlocks P 1 from rfl,
    algDualBlocks_one]
  change (Optimization.metricProj (distDualCone l P.mShared P.hShared) _).ofLp k = _
  rw [distDualCone_def, Optimization.metricProj_productSet (fun _ ↦ ⟨0, zero_mem_dualCone _ _⟩)
    (fun _ ↦ isClosed_dualCone _ _) (fun _ ↦ convex_dualCone _ _), metricProj_dualCone]
  have hraw : (z - h • distSaddleOp P W gX gTx zh) (.inr 1) k = raw := by
    rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply,
      distSaddleOp_inr_one_apply, smul_neg, sub_neg_eq_add]
  rw [hraw]

/-- Node-wise full-step primal-consensus multiplier update (`main.tex:448`). -/
theorem decentralizedExtragradientStep_tbz_apply {l : ℕ} {P : DistributedProgram l}
    (hx : ∀ k i, P.xLo k i ≤ P.xHi k i) (htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z : SaddleState P) (k : Fin l) :
    let zh := decentralizedExtragradientHalf P W gX gTx h z
    decentralizedExtragradientStep P W gX gTx h z (.inr 2) k =
      z (.inr 2) k + h • commAction W (zh (.inl 1)) k := by
  intro zh
  rw [decentralizedExtragradientStep_def, Optimization.mirrorProxStep_def,
    ← decentralizedExtragradientHalf_def, metricProj_algSaddleSet_apply hx htx _ (.inr 2),
    show Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
      (algPrimalBlocks P) (algDualBlocks P) (.inr 2) = algDualBlocks P 2 from rfl,
    algDualBlocks_two]
  change (Optimization.metricProj (Set.univ : Set (SharedCopies P)) _).ofLp k = _
  rw [Optimization.metricProj_eq_self (Set.mem_univ _)]
  simp only [PiLp.sub_apply, PiLp.smul_apply, distSaddleOp_inr_two_apply, smul_neg,
    sub_neg_eq_add]
  rfl

/-- Block-weighted decentralized Mirror-Prox / Extragradient half-step on `algSaddleSet P`. -/
noncomputable def weightedDecentralizedHalf {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (w : Fin 3 ⊕ Fin 3 → ℝ) (γ : ℝ) (z : SaddleState P) : SaddleState P :=
  Optimization.weightedExtragradientHalf (algSaddleSet P) w γ (distSaddleOp P W gX gTx) z

theorem weightedDecentralizedHalf_def {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (w : Fin 3 ⊕ Fin 3 → ℝ) (γ : ℝ) (z : SaddleState P) :
    weightedDecentralizedHalf P W gX gTx w γ z =
      Optimization.weightedExtragradientHalf (algSaddleSet P) w γ (distSaddleOp P W gX gTx) z := by
  rfl

/-- Block-weighted decentralized Mirror-Prox / Extragradient full step on `algSaddleSet P`. -/
noncomputable def weightedDecentralizedStep {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (w : Fin 3 ⊕ Fin 3 → ℝ) (γ : ℝ) (z : SaddleState P) : SaddleState P :=
  Optimization.weightedExtragradientStep (algSaddleSet P) w γ (distSaddleOp P W gX gTx) z

theorem weightedDecentralizedStep_def {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (w : Fin 3 ⊕ Fin 3 → ℝ) (γ : ℝ) (z : SaddleState P) :
    weightedDecentralizedStep P W gX gTx w γ z =
      Optimization.weightedExtragradientStep (algSaddleSet P) w γ (distSaddleOp P W gX gTx) z := by
  rfl

/-- Block-weighted decentralized Mirror-Prox / Extragradient iterate sequence. -/
noncomputable def weightedDecentralizedSeq {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (w : Fin 3 ⊕ Fin 3 → ℝ) (γ : ℝ) (z₀ : SaddleState P) : ℕ → SaddleState P :=
  Optimization.weightedExtragradientSeq (algSaddleSet P) w γ (distSaddleOp P W gX gTx) z₀

theorem weightedDecentralizedSeq_def {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (w : Fin 3 ⊕ Fin 3 → ℝ) (γ : ℝ) (z₀ : SaddleState P) :
    weightedDecentralizedSeq P W gX gTx w γ z₀ =
      Optimization.weightedExtragradientSeq (algSaddleSet P) w γ (distSaddleOp P W gX gTx) z₀ := by
  rfl

@[simp, grind =] theorem weightedDecentralizedSeq_zero {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (w : Fin 3 ⊕ Fin 3 → ℝ) (γ : ℝ) (z₀ : SaddleState P) :
    weightedDecentralizedSeq P W gX gTx w γ z₀ 0 = z₀ := by rfl

@[simp, grind =] theorem weightedDecentralizedSeq_succ {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (w : Fin 3 ⊕ Fin 3 → ℝ) (γ : ℝ) (z₀ : SaddleState P) (i : ℕ) :
    weightedDecentralizedSeq P W gX gTx w γ z₀ (i + 1) =
      weightedDecentralizedStep P W gX gTx w γ (weightedDecentralizedSeq P W gX gTx w γ z₀ i) := by
  rfl

/-- Block-weighted decentralized Mirror-Prox / Extragradient half-step iterate sequence. -/
noncomputable def weightedDecentralizedHalfSeq {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (w : Fin 3 ⊕ Fin 3 → ℝ) (γ : ℝ) (z₀ : SaddleState P) (i : ℕ) : SaddleState P :=
  Optimization.weightedExtragradientHalfSeq (algSaddleSet P) w γ (distSaddleOp P W gX gTx) z₀ i

theorem weightedDecentralizedHalfSeq_def {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (w : Fin 3 ⊕ Fin 3 → ℝ) (γ : ℝ) (z₀ : SaddleState P) (i : ℕ) :
    weightedDecentralizedHalfSeq P W gX gTx w γ z₀ i =
      weightedDecentralizedHalf P W gX gTx w γ (weightedDecentralizedSeq P W gX gTx w γ z₀ i) := by
  rfl

/-- Block-weighted ergodic half-step average (`Section 7`, `main.tex:716`). -/
noncomputable def weightedDecentralizedAvg {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (w : Fin 3 ⊕ Fin 3 → ℝ) (γ : ℝ) (z₀ : SaddleState P) (N : ℕ) : SaddleState P :=
  Optimization.weightedExtragradientAvg (algSaddleSet P) w γ (distSaddleOp P W gX gTx) z₀ N

theorem weightedDecentralizedAvg_def {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (w : Fin 3 ⊕ Fin 3 → ℝ) (γ : ℝ) (z₀ : SaddleState P) (N : ℕ) :
    weightedDecentralizedAvg P W gX gTx w γ z₀ N =
      Optimization.weightedExtragradientAvg (algSaddleSet P) w γ (distSaddleOp P W gX gTx) z₀ N :=
  by rfl

/-- Blockwise coordinate formula for `weightedDecentralizedHalf` with effective step `γ / w idx`. -/
theorem weightedDecentralizedHalf_apply {l : ℕ} {P : DistributedProgram l}
    (hx : ∀ k i, P.xLo k i ≤ P.xHi k i) (htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    {w : Fin 3 ⊕ Fin 3 → ℝ} (hw : ∀ idx, 0 < w idx) (γ : ℝ) (z : SaddleState P)
    (idx : Fin 3 ⊕ Fin 3) :
    weightedDecentralizedHalf P W gX gTx w γ z idx =
      Optimization.metricProj (Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
        (algPrimalBlocks P) (algDualBlocks P) idx)
        (z idx - (γ / w idx) • distSaddleOp P W gX gTx z idx) := by
  rw [weightedDecentralizedHalf_def, algSaddleSet_def]
  exact Optimization.weightedExtragradientHalf_productSet_apply
    (nonempty_algBlocks hx htx) (isClosed_algBlocks P) (convex_algBlocks P) hw γ _ z idx

/-- Blockwise coordinate formula for `weightedDecentralizedStep` with effective step `γ / w idx`. -/
theorem weightedDecentralizedStep_apply {l : ℕ} {P : DistributedProgram l}
    (hx : ∀ k i, P.xLo k i ≤ P.xHi k i) (htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    {w : Fin 3 ⊕ Fin 3 → ℝ} (hw : ∀ idx, 0 < w idx) (γ : ℝ) (z : SaddleState P)
    (idx : Fin 3 ⊕ Fin 3) :
    weightedDecentralizedStep P W gX gTx w γ z idx =
      Optimization.metricProj (Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
        (algPrimalBlocks P) (algDualBlocks P) idx)
        (z idx - (γ / w idx) •
          distSaddleOp P W gX gTx (weightedDecentralizedHalf P W gX gTx w γ z) idx) := by
  rw [weightedDecentralizedStep_def, algSaddleSet_def, weightedDecentralizedHalf_def,
    algSaddleSet_def]
  exact Optimization.weightedExtragradientStep_productSet_apply
    (nonempty_algBlocks hx htx) (isClosed_algBlocks P) (convex_algBlocks P) hw γ _ z idx

end DecentralizedExtragradient

/-! ### 4. Omitted Shared-Adjoint Counterexample (`main.tex:420, 438`) -/

section OmittedSharedAdjoint

/-- Literal shared-copy half-step in Algorithm 1 (`main.tex:420`), omitting
`- h • sharedAdjoint P (tby k)`. -/
noncomputable def literalAlg1TbxHalf {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (bx : PrivateSpace P) (tbx : SharedCopies P) (tbz : SharedCopies P) : SharedCopies P :=
  WithLp.toLp 2 fun k ↦
    Optimization.metricProj (sharedBox P)
      (tbx k - h • gTx k (bx k) (tbx k) - h • commAction W tbz k)

theorem literalAlg1TbxHalf_def {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (bx : PrivateSpace P) (tbx : SharedCopies P) (tbz : SharedCopies P) :
    literalAlg1TbxHalf P W gTx h bx tbx tbz = WithLp.toLp 2 fun k ↦
      Optimization.metricProj (sharedBox P)
        (tbx k - h • gTx k (bx k) (tbx k) - h • commAction W tbz k) := by rfl

@[simp, grind =] theorem literalAlg1TbxHalf_apply {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (bx : PrivateSpace P) (tbx : SharedCopies P) (tbz : SharedCopies P) (k : Fin l) :
    literalAlg1TbxHalf P W gTx h bx tbx tbz k =
      Optimization.metricProj (sharedBox P)
        (tbx k - h • gTx k (bx k) (tbx k) - h • commAction W tbz k) := by rfl

/-- Full six-block literal Algorithm 1 step (`main.tex:419-449`), omitting `sharedAdjoint` in both
the intermediate and full `x̃^k` updates (`main.tex:420, 438`). -/
noncomputable def literalAlg1Step {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z : SaddleState P) : SaddleState P :=
  let zh0 := decentralizedExtragradientHalf P W gX gTx h z
  let zh := mkSaddleState P (zh0 (.inl 0))
    (literalAlg1TbxHalf P W gTx h (z (.inl 0)) (z (.inl 1)) (z (.inr 2)))
    (zh0 (.inl 2)) (zh0 (.inr 0)) (zh0 (.inr 1)) (zh0 (.inr 2))
  let zn0 := Optimization.metricProj (algSaddleSet P) (z - h • distSaddleOp P W gX gTx zh)
  mkSaddleState P (zn0 (.inl 0))
    (WithLp.toLp 2 fun k ↦ Optimization.metricProj (sharedBox P)
      (z (.inl 1) k - h • gTx k (zh (.inl 0) k) (zh (.inl 1) k) -
        h • commAction W (zh (.inr 2)) k))
    (zn0 (.inl 2)) (zn0 (.inr 0)) (zn0 (.inr 1)) (zn0 (.inr 2))

theorem literalAlg1Step_def {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (h : ℝ) (z : SaddleState P) :
    let zh0 := decentralizedExtragradientHalf P W gX gTx h z
    let zh := mkSaddleState P (zh0 (.inl 0))
      (literalAlg1TbxHalf P W gTx h (z (.inl 0)) (z (.inl 1)) (z (.inr 2)))
      (zh0 (.inl 2)) (zh0 (.inr 0)) (zh0 (.inr 1)) (zh0 (.inr 2))
    let zn0 := Optimization.metricProj (algSaddleSet P) (z - h • distSaddleOp P W gX gTx zh)
    literalAlg1Step P W gX gTx h z = mkSaddleState P (zn0 (.inl 0))
      (WithLp.toLp 2 fun k ↦ Optimization.metricProj (sharedBox P)
        (z (.inl 1) k - h • gTx k (zh (.inl 0) k) (zh (.inl 1) k) -
          h • commAction W (zh (.inr 2)) k))
      (zn0 (.inl 2)) (zn0 (.inr 0)) (zn0 (.inr 1)) (zn0 (.inr 2)) := by rfl

/-- Counterexample on the two-node complete graph demonstrating that omitting
`- h • sharedAdjoint P (tby k)` in `main.tex:420, 438` prevents the literal Algorithm 1 update
from fixing a genuine distributed saddle point `zStar` for every `0 < h < 1`, whereas the
repaired step `decentralizedExtragradientStep` fixes `zStar` for every `0 < h`. -/
theorem alg1_omitted_shared_adjoint_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let W : Matrix (Fin 2) (Fin 2) ℝ := G.lapMatrix ℝ
    let P : DistributedProgram 2 :=
      { n := fun _ ↦ 1, nShared := 1, m := 0, h := 0, mShared := 1, hShared := 0
        f := fun _ x tx ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + tx 0 ^ 2)
        A := fun _ ↦ 0, b := fun _ ↦ 0, C := fun _ ↦ 0, d := fun _ ↦ 0
        ATilde := Matrix.of fun _ _ ↦ 1, bTilde := fun _ ↦ 1
        CTilde := 0, dTilde := fun _ ↦ 0
        xLo := fun _ _ ↦ -2, xHi := fun _ _ ↦ 2
        xTildeLo := fun _ ↦ -2, xTildeHi := fun _ ↦ 2 }
    let gX : ∀ k : Fin 2, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)) := fun _ x _ ↦ x
    let gTx : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 1) → SharedSpace P → SharedSpace P :=
      fun _ _ tx ↦ tx
    let L : Fin 2 → ℝ := fun _ ↦ 1
    let txStar : SharedSpace P := WithLp.toLp 2 ![1]
    let tyStar : EuclideanSpace ℝ (Fin 1 ⊕ Fin 0) := WithLp.toLp 2 (Sum.elim ![-1] isEmptyElim)
    let zStar : SaddleState P :=
      mkSaddleState P 0 (constSharedCopies P txStar) 0 0 (constDistDual 2 tyStar) 0
    G.Connected ∧ IsCommMatrix G W ∧ HasSmoothConvexObj P gX gTx L ∧
      (∀ k, (privateBox P k).Nonempty ∧ IsCompact (privateBox P k)) ∧
      (sharedBox P).Nonempty ∧ IsCompact (sharedBox P) ∧
      IsDistSaddlePoint P W 0 (constSharedCopies P txStar) 0 0 (constDistDual 2 tyStar) 0 ∧
      (∀ h : ℝ, 0 < h → decentralizedExtragradientStep P W gX gTx h zStar = zStar) ∧
      (∀ h : ℝ, 0 < h → h < 1 → literalAlg1Step P W gX gTx h zStar ≠ zStar) := by
  intro G W P gX gTx L txStar tyStar zStar
  have hG : G.Connected := ⟨fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable huv⟩
  have hW : IsCommMatrix G W := connected_lapMatrix_isCommMatrix hG
  have hObj : HasSmoothConvexObj P gX gTx L :=
    { nonneg_L := fun _ ↦ zero_le_one
      convexOn := fun k ↦ ⟨Optimization.convex_prodSetLp
          (convex_privateBox P k) (convex_sharedBox P),
        fun z₁ _ z₂ _ a b ha hb hab ↦ by
          change (1 / 2 : ℝ) * ((a * z₁.fst 0 + b * z₂.fst 0) ^ 2 +
              (a * z₁.snd 0 + b * z₂.snd 0) ^ 2) ≤
            a * ((1 / 2 : ℝ) * (z₁.fst 0 ^ 2 + z₁.snd 0 ^ 2)) +
            b * ((1 / 2 : ℝ) * (z₂.fst 0 ^ 2 + z₂.snd 0 ^ 2))
          nlinarith [sq_nonneg (z₁.fst 0 - z₂.fst 0), sq_nonneg (z₁.snd 0 - z₂.snd 0),
            mul_nonneg ha hb]⟩
      hasGradientAt := fun _ x tx ↦ by
        let E := WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
        let z₀ : E := WithLp.toLp 2 (x, tx)
        let l₁L : E →ₗ[ℝ] ℝ := ⟨⟨fun z ↦ z.fst 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
        let l₂L : E →ₗ[ℝ] ℝ := ⟨⟨fun z ↦ z.snd 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
        let l₁ : E →L[ℝ] ℝ := ⟨l₁L, l₁L.continuous_of_finiteDimensional⟩
        let l₂ : E →L[ℝ] ℝ := ⟨l₂L, l₂L.continuous_of_finiteDimensional⟩
        have hd := (((l₁.hasFDerivAt (x := z₀)).mul (l₁.hasFDerivAt (x := z₀))).add
          ((l₂.hasFDerivAt (x := z₀)).mul (l₂.hasFDerivAt (x := z₀)))).const_mul (1 / 2 : ℝ)
        have hfun : (fun z : E ↦ (1 / 2 : ℝ) * (z.fst 0 ^ 2 + z.snd 0 ^ 2)) =
            fun z : E ↦ (1 / 2 : ℝ) * ((l₁ z * l₁ z) + (l₂ z * l₂ z)) :=
          funext fun z ↦ by
            change (1 / 2 : ℝ) * (z.fst 0 ^ 2 + z.snd 0 ^ 2) =
              (1 / 2 : ℝ) * (z.fst 0 * z.fst 0 + z.snd 0 * z.snd 0)
            ring
        rw [hasGradientAt_iff_hasFDerivAt, hfun]
        convert hd using 1
        ext v
        rw [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply, PiLp.inner_apply,
          PiLp.inner_apply]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          RCLike.inner_apply, conj_trivial, FunLike.coe_smul, FunLike.coe_add,
          Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        change v.fst 0 * x 0 + v.snd 0 * tx 0 =
          1 / 2 * (x 0 * v.fst 0 + x 0 * v.fst 0 + (tx 0 * v.snd 0 + tx 0 * v.snd 0))
        ring
      grad_lipschitz := fun _ _ _ _ _ _ _ _ _ ↦ by simp [gX, gTx, L] }
  have htx_mem : txStar ∈ sharedBox P := fun i ↦ by fin_cases i; norm_num [P, txStar]
  have hbx0_mem : (0 : PrivateSpace P) ∈ privateBoxSet P := fun _ i ↦ by
    fin_cases i; norm_num [P]
  have hsres_eval (tx : SharedSpace P) :
      (sharedResidual P tx) (Sum.inl 0) = tx 0 - 1 := by
    rw [sharedResidual_inl, sharedEqResidual_def, Pi.sub_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one]
    simp [P]
  have hsres_star : sharedResidual P txStar = 0 := by
    ext (i | j)
    · fin_cases i; simp [hsres_eval, txStar]
    · exact isEmptyElim j
  have hlres_zero (k : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : localResidual P k x = 0 := by
    ext (i | j) <;> exact isEmptyElim ‹_›
  have hsp : IsDistSaddlePoint P W 0 (constSharedCopies P txStar) 0 0
      (constDistDual 2 tyStar) 0 := by
    refine ⟨⟨hbx0_mem, constSharedCopies_mem_sharedCopiesBox_iff.mpr htx_mem, Set.mem_univ _⟩,
      ⟨fun _ j ↦ isEmptyElim j, fun _ j ↦ isEmptyElim j, Set.mem_univ _⟩,
      fun ⟨bx', tbx', bz'⟩ _ ⟨by', tby', tbz'⟩ _ ↦ ?_⟩
    have hlhs : distLagrangian P W (0, constSharedCopies P txStar, 0) (by', tby', tbz') = 1 := by
      simp [distLagrangian_def, hlres_zero, hsres_star, commAction_constSharedCopies hW, P, txStar]
    have hrhs : 1 ≤ distLagrangian P W (bx', tbx', bz') (0, constDistDual 2 tyStar, 0) := by
      rw [distLagrangian_def, Fin.sum_univ_two]
      simp only [PiLp.zero_apply, inner_zero_left, inner_zero_right, commAction_zero, add_zero,
        constDistDual_apply]
      have hterm (k : Fin 2) : (1 / 2 : ℝ) ≤ P.f k (bx' k) (tbx' k) +
          ⟪tyStar, sharedResidual P (tbx' k)⟫_ℝ := by
        rw [PiLp.inner_apply, Fintype.sum_sum_type]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Finset.univ_eq_empty, Finset.sum_empty, add_zero, RCLike.inner_apply, conj_trivial]
        have hres_k : (sharedResidual P (tbx' k)).ofLp (Sum.inl 0) = (tbx' k) 0 - 1 :=
          hsres_eval (tbx' k)
        change _ ≤ (1 / 2 : ℝ) * (bx' k 0 ^ 2 + tbx' k 0 ^ 2) +
          (sharedResidual P (tbx' k)).ofLp (Sum.inl 0) * tyStar (Sum.inl 0)
        rw [hres_k, show tyStar (Sum.inl 0) = -1 from rfl]
        nlinarith [sq_nonneg (bx' k 0), sq_nonneg (tbx' k 0 - 1)]
      linarith [hterm 0, hterm 1]
    linarith
  have hsadj_star : sharedAdjoint P tyStar = -txStar := by
    ext i; fin_cases i
    rw [sharedAdjoint_def, Matrix.toLpLin_apply]
    change ((sharedConMatrix P)ᵀ *ᵥ tyStar.ofLp) 0 = -(txStar 0)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero,
      add_zero, Matrix.transpose_apply, sharedConMatrix_inl]
    simp [P, tyStar, txStar]
  have hop_zero : distSaddleOp P W gX gTx zStar = 0 := by
    ext (i | j)
    · fin_cases i
      · change distSaddleOp P W gX gTx zStar (.inl 0) = 0
        ext k r; fin_cases r; rw [distSaddleOp_inl_zero_apply]; simp [zStar, gX]
      · change distSaddleOp P W gX gTx zStar (.inl 1) = 0
        ext k r; fin_cases r; rw [distSaddleOp_inl_one_apply]; simp [zStar, hsadj_star, gTx]
      · change distSaddleOp P W gX gTx zStar (.inl 2) = 0
        rw [distSaddleOp_inl_two]; simp [zStar]
    · fin_cases j
      · change distSaddleOp P W gX gTx zStar (.inr 0) = 0
        ext k (r | s) <;> exact isEmptyElim ‹_›
      · change distSaddleOp P W gX gTx zStar (.inr 1) = 0
        ext k (r | s)
        · rw [distSaddleOp_inr_one_apply]; simp [zStar, hsres_star]
        · exact isEmptyElim s
      · change distSaddleOp P W gX gTx zStar (.inr 2) = 0
        rw [distSaddleOp_inr_two]; simp [zStar, commAction_constSharedCopies hW]
  have hzStar_mem : zStar ∈ algSaddleSet P := by
    rw [mem_algSaddleSet_iff]
    dsimp only [zStar]
    rw [sumLeftPiLp_mkSaddleState, sumRightPiLp_mkSaddleState, mem_algPrimalSet_iff,
      mem_algDualSet_iff, mkPrimalState_zero, mkPrimalState_one, mkPrimalState_two,
      mkDualState_zero, mkDualState_one, mkDualState_two]
    exact ⟨hsp.1, hsp.2.1⟩
  have hstep_fix (h : ℝ) (_ : 0 < h) :
      decentralizedExtragradientStep P W gX gTx h zStar = zStar := by
    have hhalf : Optimization.mirrorProxHalf (algSaddleSet P) h (distSaddleOp P W gX gTx) zStar =
        zStar := by
      rw [Optimization.mirrorProxHalf_def, hop_zero, smul_zero, sub_zero,
        Optimization.metricProj_eq_self hzStar_mem]
    rw [decentralizedExtragradientStep_def, Optimization.mirrorProxStep_def, hhalf, hop_zero,
      smul_zero, sub_zero, Optimization.metricProj_eq_self hzStar_mem]
  have hlit_ne (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
      literalAlg1Step P W gX gTx h zStar ≠ zStar := by
    intro heq
    have hval := congr_fun (congrArg WithLp.ofLp
      (congr_fun (congrArg WithLp.ofLp (congr_fun (congrArg WithLp.ofLp heq) (.inl 1))) 0)) 0
    have htx_le : ∀ i : Fin P.nShared, P.xTildeLo i ≤ P.xTildeHi i := fun i ↦ by
      fin_cases i; norm_num [P]
    have hzh0 : decentralizedExtragradientHalf P W gX gTx h zStar = zStar := by
      rw [decentralizedExtragradientHalf_def, Optimization.mirrorProxHalf_def, hop_zero,
        smul_zero, sub_zero, Optimization.metricProj_eq_self hzStar_mem]
    have hlit_half : literalAlg1TbxHalf P W gTx h (zStar (.inl 0)) (zStar (.inl 1))
        (zStar (.inr 2)) = constSharedCopies P (WithLp.toLp 2 (fun _ ↦ 1 - h)) := by
      ext k i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [literalAlg1TbxHalf_apply]
      dsimp only [zStar]
      rw [mkSaddleState_inl_zero, mkSaddleState_inl_one, mkSaddleState_inr_two, commAction_zero,
        PiLp.zero_apply, smul_zero, sub_zero, metricProj_sharedBox htx_le]
      have harg : ((constSharedCopies P txStar k -
          h • gTx k (0 : EuclideanSpace ℝ (Fin (P.n k)))
            (constSharedCopies P txStar k)).ofLp 0) = 1 - h := by
        simp [gTx, txStar]
      change max (P.xTildeLo 0) (min (P.xTildeHi 0) _) = 1 - h
      rw [harg, show P.xTildeLo 0 = -2 from rfl, show P.xTildeHi 0 = 2 from rfl,
        min_eq_right (by linarith), max_eq_right (by linarith)]
    have hlhs_coord : (literalAlg1Step P W gX gTx h zStar (.inl 1) 0) 0 = 1 - h * (1 - h) := by
      rw [literalAlg1Step_def]
      simp only [mkSaddleState_inl_one, hzh0, hlit_half, mkSaddleState_inl_zero,
        mkSaddleState_inr_two, WithLp.ofLp_toLp]
      have hzero_comm : commAction W (zStar (.inr 2)) = 0 := by
        dsimp only [zStar]; rw [mkSaddleState_inr_two, commAction_zero]
      have harg : ((zStar (.inl 1) 0 -
          h • gTx 0 (zStar (.inl 0) 0) (constSharedCopies P (WithLp.toLp 2 fun _ ↦ 1 - h) 0) -
          h • commAction W (zStar (.inr 2)) 0) 0) = 1 - h * (1 - h) := by
        rw [hzero_comm, PiLp.zero_apply, smul_zero, sub_zero]
        dsimp only [zStar]
        rw [mkSaddleState_inl_one, constSharedCopies_apply, constSharedCopies_apply]
        simp [gTx, txStar]
      change (Optimization.metricProj (sharedBox P) _ 0) = _
      rw [metricProj_sharedBox htx_le]
      change max (P.xTildeLo 0) (min (P.xTildeHi 0) _) = 1 - h * (1 - h)
      rw [show ((zStar.ofLp (Sum.inl 1) 0 -
            h • gTx 0 (zStar.ofLp (Sum.inl 0) 0)
              (constSharedCopies P (WithLp.toLp 2 fun _ ↦ 1 - h) 0) -
            h • commAction W (zStar.ofLp (Sum.inr 2)) 0).ofLp 0) = 1 - h * (1 - h) from harg,
        show P.xTildeLo 0 = -2 from rfl, show P.xTildeHi 0 = 2 from rfl]
      have hpos : 0 < h * (1 - h) := mul_pos hh0 (by linarith)
      have hlt1 : h * (1 - h) < 1 := by nlinarith
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    have hrhs_coord : (zStar (.inl 1) 0) 0 = 1 := by
      dsimp only [zStar]; rw [mkSaddleState_inl_one, constSharedCopies_apply]; rfl
    change (literalAlg1Step P W gX gTx h zStar (.inl 1) 0) 0 = (zStar (.inl 1) 0) 0 at hval
    rw [hlhs_coord, hrhs_coord] at hval
    nlinarith [mul_pos hh0 (sub_pos.mpr hh1)]
  exact ⟨hG, hW, hObj,
    fun k ↦ ⟨nonempty_privateBox_iff.mpr fun i ↦ by fin_cases i; norm_num [P],
      isCompact_privateBox P k⟩,
    nonempty_sharedBox_iff.mpr fun i ↦ by fin_cases i; norm_num [P],
    isCompact_sharedBox P, hsp, hstep_fix, hlit_ne⟩

end OmittedSharedAdjoint

/-! ### 5. Remark 1: General Closed Convex Constraint Sets (`main.tex:734-736`) -/

section Remark1GeneralConvexSets

/-- Primal-dual splitting of `Optimization.piLpBlockWeightedNormSq` across `sumJoinPiLp`
differences. -/
theorem blockWeightedNormSq_sumJoinPiLp_sub {l : ℕ} {P : DistributedProgram l}
    (w : Fin 3 ⊕ Fin 3 → ℝ) (u₁ u₂ : PrimalState P) (v₁ v₂ : DualState P) :
    Optimization.piLpBlockWeightedNormSq w
        (Optimization.sumJoinPiLp (H := SaddleBlockType P) u₁ v₁ -
          Optimization.sumJoinPiLp (H := SaddleBlockType P) u₂ v₂) =
      Optimization.piLpBlockWeightedNormSq (fun i ↦ w (.inl i)) (u₁ - u₂) +
        Optimization.piLpBlockWeightedNormSq (fun j ↦ w (.inr j)) (v₁ - v₂) := by
  have hsub : Optimization.sumJoinPiLp (H := SaddleBlockType P) u₁ v₁ -
      Optimization.sumJoinPiLp u₂ v₂ = Optimization.sumJoinPiLp (u₁ - u₂) (v₁ - v₂) := by
    ext k; cases k <;> rfl
  rw [hsub, Optimization.piLpBlockWeightedNormSq_def, Fintype.sum_sum_type]
  rfl

/-- Remark 1 (`noneuclidian`, `main.tex:734-736`): replacing the coordinate boxes `privateBox P k`
and `sharedBox P` by arbitrary closed convex subsets `Q k ⊆ privateBox P k` and
`QTilde ⊆ sharedBox P` preserves convexity-concavity, differentiability, and the ergodic `O(1/N)`
block-weighted saddle-gap rate `(1 / (2 * γ * N)) * blockWeightedNormSq w (z₀ - z)`. -/
theorem remark1_generalConvexSet_saddle_gap_le {l : ℕ} {P : DistributedProgram l}
    {W : Matrix (Fin l) (Fin l) ℝ} (hW : W.IsSymm)
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L)
    {Q : ∀ k : Fin l, Set (EuclideanSpace ℝ (Fin (P.n k)))}
    (hQ_cl : ∀ k, IsClosed (Q k)) (hQ_cv : ∀ k, Convex ℝ (Q k))
    (hQ_sub : ∀ k, Q k ⊆ privateBox P k)
    {QTilde : Set (SharedSpace P)} (hQT_cl : IsClosed QTilde) (hQT_cv : Convex ℝ QTilde)
    (hQT_sub : QTilde ⊆ sharedBox P)
    {w : Fin 3 ⊕ Fin 3 → ℝ} (hw : ∀ idx, 0 < w idx) {γ L_ζ : ℝ}
    (hlip : ∀ u₁ ∈ Optimization.productSet (primalBlocksGen P Q QTilde Set.univ),
      ∀ v₁ ∈ algDualSet P,
      ∀ u₂ ∈ Optimization.productSet (primalBlocksGen P Q QTilde Set.univ),
      ∀ v₂ ∈ algDualSet P,
      Optimization.blockWeightedDualNormSq (fun i ↦ w (.inl i))
          (distPrimalGrad P W gX gTx u₁ v₁ - distPrimalGrad P W gX gTx u₂ v₂) +
        Optimization.blockWeightedDualNormSq (fun j ↦ w (.inr j))
          (distDualNegGrad P W u₁ v₁ - distDualNegGrad P W u₂ v₂) ≤
        L_ζ ^ 2 * (Optimization.piLpBlockWeightedNormSq (fun i ↦ w (.inl i)) (u₁ - u₂) +
          Optimization.piLpBlockWeightedNormSq (fun j ↦ w (.inr j)) (v₁ - v₂)))
    {u₀ : PrimalState P} (hu₀ : u₀ ∈ Optimization.productSet (primalBlocksGen P Q QTilde Set.univ))
    {v₀ : DualState P} (hv₀ : v₀ ∈ algDualSet P)
    (hγ : 0 < γ) (hL : 0 ≤ L_ζ) (hγL : γ * L_ζ ≤ 1) {N : ℕ} (hN : 0 < N) :
    let Bx := primalBlocksGen P Q QTilde Set.univ
    let K := Optimization.productSet (Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
      Bx (algDualBlocks P))
    let z₀ : SaddleState P := Optimization.sumJoinPiLp u₀ v₀
    let avg := Optimization.weightedExtragradientAvg K w γ (distSaddleOp P W gX gTx) z₀ N
    (∀ k, Optimization.sumLeftPiLp avg 0 k ∈ Q k) ∧
      (∀ k, Optimization.sumLeftPiLp avg 1 k ∈ QTilde) ∧
      Optimization.sumRightPiLp avg ∈ algDualSet P ∧
      ∀ u ∈ Optimization.productSet Bx, ∀ v ∈ algDualSet P,
        distSaddlePhi P W (Optimization.sumLeftPiLp avg) v -
            distSaddlePhi P W u (Optimization.sumRightPiLp avg) ≤
          (1 / (2 * γ * (N : ℝ))) *
            Optimization.piLpBlockWeightedNormSq w (z₀ - Optimization.sumJoinPiLp u v) := by
  intro Bx K z₀ avg
  have hBx_cl : ∀ i, IsClosed (Bx i) := fun i ↦ by
    fin_cases i
    · change IsClosed (primalBlocksGen P Q QTilde Set.univ 0); rw [primalBlocksGen_zero]
      exact Optimization.isClosed_productSet hQ_cl
    · change IsClosed (primalBlocksGen P Q QTilde Set.univ 1); rw [primalBlocksGen_one]
      exact Optimization.isClosed_productSet fun _ ↦ hQT_cl
    · change IsClosed (primalBlocksGen P Q QTilde Set.univ 2); rw [primalBlocksGen_two]
      exact isClosed_univ
  have hgap := Optimization.weightedExtragradientAvg_saddle_gap_le (H := SaddleBlockType P)
    hBx_cl (isClosed_algDualBlocks P) hw
    (fun v _ ↦ convexOn_distSaddlePhi_primal W hObj hQ_sub hQ_cv hQT_sub hQT_cv convex_univ v)
    (fun u _ ↦ by
      rw [algDualBlocks_def]
      exact concaveOn_distSaddlePhi_dual P W (convex_distDualCone l P.m P.h)
        (convex_distDualCone l P.mShared P.hShared) convex_univ u)
    (fun u _ v _ ↦ hasGradientAt_distSaddlePhi_primal hW hObj u v)
    (fun u _ v _ ↦ hasGradientAt_neg_distSaddlePhi_dual P hW u v)
    (by rwa [← algDualSet_def]) hu₀ (by rwa [← algDualSet_def]) hγ hL hγL hN
  have hF_eq : (fun z : SaddleState P ↦ Optimization.sumJoinPiLp
      (distPrimalGrad P W gX gTx (Optimization.sumLeftPiLp z) (Optimization.sumRightPiLp z))
      (distDualNegGrad P W (Optimization.sumLeftPiLp z) (Optimization.sumRightPiLp z))) =
      distSaddleOp P W gX gTx := funext fun z ↦ (distSaddleOp_def P W gX gTx z).symm
  dsimp only at hgap
  rw [hF_eq, ← algDualSet_def] at hgap
  have h0 : Optimization.sumLeftPiLp avg 0 ∈ Optimization.productSet Q := by
    have hmem := hgap.1 0
    dsimp only [Bx] at hmem; rw [primalBlocksGen_zero] at hmem; exact hmem
  have h1 : Optimization.sumLeftPiLp avg 1 ∈ Optimization.productSet (fun _ : Fin l ↦ QTilde) := by
    have hmem := hgap.1 1
    dsimp only [Bx] at hmem; rw [primalBlocksGen_one] at hmem; exact hmem
  refine ⟨h0, h1, hgap.2.1, fun u hu v hv ↦ ?_⟩
  rw [blockWeightedNormSq_sumJoinPiLp_sub]
  exact hgap.2.2 u hu v hv

end Remark1GeneralConvexSets

end Papers.arxiv_2203_16686
