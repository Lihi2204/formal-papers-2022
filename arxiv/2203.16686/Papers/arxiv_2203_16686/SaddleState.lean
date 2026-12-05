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

public import Papers.arxiv_2203_16686.SaddleEquivalence

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Six-Block Distributed Saddle State, Constraint Domains, and Monotone Operator

Formalization of the six-block product carrier `PrimalState`/`DualState`/`SaddleState`, product
constraint sets `algPrimalSet`/`algDualSet`/`algSaddleSet`, and smooth convex-concave distributed
saddle operator `distSaddleOp = (∇_u G_w, -∇_v G_w)` for Algorithm 1 (`alg:extragrad`) of
D. Yarmoshik, A. Rogozin, O. O. Khamisov, P. Dvurechensky, and A. Gasnikov, *Decentralized convex
optimization under affine constraints for power systems control* (`arXiv:2203.16686v1`).

## Main declarations

- **Six-block saddle carrier and constraint sets**: `PrimalBlockType`, `DualBlockType`,
  `SaddleBlockType`, `PrimalState`, `DualState`, `SaddleState`, `mkPrimalState`, `mkDualState`,
  `mkSaddleState`, `primalBlocksGen`, `dualBlocksGen`, `algPrimalBlocks`, `algDualBlocks`,
  `algPrimalSet`, `algDualSet`, `algSaddleSet`.
- **Block saddle objective and operator**: `distSaddlePhi`,
  `isSaddlePointOn_algSet_iff_isDistSaddlePoint`, `distPrimalGrad`, `distDualNegGrad`,
  `distSaddleOp`, `hasGradientAt_distSaddlePhi_primal`, `hasGradientAt_neg_distSaddlePhi_dual`,
  `convexOn_distSaddlePhi_primal`, `concaveOn_distSaddlePhi_dual`, and blockwise projection and
  operator-evaluation API (`metricProj_algSaddleSet_apply`, `distSaddleOp_*`).

## Source correspondence

- Section 4.1 (`eq:sf-sp:d`) and Section 5 (`alg:extragrad`, `main.tex:403-482`) of
  `main.tex` (`arXiv:2203.16686v1`).

## Formalization Notes

In `main.tex:420, 438`, the shared-copy updates omit `- h (Ãᵀ, C̃ᵀ) ỹ^k`; the exact partial
gradient `distPrimalGrad` retains `sharedAdjoint P (v 1 k)` on block `1`.
-/

public section

open Module InnerProductSpace
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2203_16686

/-! ### 1. Six-Block Saddle State on `Fin 3 ⊕ Fin 3` and Constraint Domains -/

section BlockState

/-- Three-block primal carrier `(PrivateSpace P, SharedCopies P, DistDualSpace l P.m P.h)` on
`Fin 3` for the minimized variables `(x, x̃, z)` in `(eq:sf-sp:d)`. -/
abbrev PrimalBlockType {l : ℕ} (P : DistributedProgram l) : Fin 3 → Type
  | 0 => PrivateSpace P
  | 1 => SharedCopies P
  | 2 => DistDualSpace l P.m P.h

/-- Three-block dual carrier `(DistDualSpace l P.m P.h, DistDualSpace l P.mShared P.hShared,
SharedCopies P)` on `Fin 3` for the maximized variables `(y, ỹ, z̃)` in `(eq:sf-sp:d)`. -/
abbrev DualBlockType {l : ℕ} (P : DistributedProgram l) : Fin 3 → Type
  | 0 => DistDualSpace l P.m P.h
  | 1 => DistDualSpace l P.mShared P.hShared
  | 2 => SharedCopies P

/-- Six-block primal-dual carrier on `Fin 3 ⊕ Fin 3`. -/
abbrev SaddleBlockType {l : ℕ} (P : DistributedProgram l) : Fin 3 ⊕ Fin 3 → Type
  | .inl i => PrimalBlockType P i
  | .inr j => DualBlockType P j

/-- Normed group structure on each primal block `PrimalBlockType P i`. -/
noncomputable instance instNormedAddCommGroupPrimalBlockType {l : ℕ}
    (P : DistributedProgram l) : ∀ i : Fin 3, NormedAddCommGroup (PrimalBlockType P i)
  | 0 => inferInstanceAs (NormedAddCommGroup (PrivateSpace P))
  | 1 => inferInstanceAs (NormedAddCommGroup (SharedCopies P))
  | 2 => inferInstanceAs (NormedAddCommGroup (DistDualSpace l P.m P.h))

/-- Real inner product structure on each primal block `PrimalBlockType P i`. -/
noncomputable instance instInnerProductSpacePrimalBlockType {l : ℕ}
    (P : DistributedProgram l) : ∀ i : Fin 3, InnerProductSpace ℝ (PrimalBlockType P i)
  | 0 => inferInstanceAs (InnerProductSpace ℝ (PrivateSpace P))
  | 1 => inferInstanceAs (InnerProductSpace ℝ (SharedCopies P))
  | 2 => inferInstanceAs (InnerProductSpace ℝ (DistDualSpace l P.m P.h))

/-- Completeness of each primal block `PrimalBlockType P i`. -/
instance instCompleteSpacePrimalBlockType {l : ℕ} (P : DistributedProgram l) :
    ∀ i : Fin 3, CompleteSpace (PrimalBlockType P i)
  | 0 => inferInstanceAs (CompleteSpace (PrivateSpace P))
  | 1 => inferInstanceAs (CompleteSpace (SharedCopies P))
  | 2 => inferInstanceAs (CompleteSpace (DistDualSpace l P.m P.h))

/-- Finite dimensionality of each primal block `PrimalBlockType P i`. -/
instance instFiniteDimensionalPrimalBlockType {l : ℕ} (P : DistributedProgram l) :
    ∀ i : Fin 3, FiniteDimensional ℝ (PrimalBlockType P i)
  | 0 => inferInstanceAs (FiniteDimensional ℝ (PrivateSpace P))
  | 1 => inferInstanceAs (FiniteDimensional ℝ (SharedCopies P))
  | 2 => inferInstanceAs (FiniteDimensional ℝ (DistDualSpace l P.m P.h))

/-- Normed group structure on each dual block `DualBlockType P j`. -/
noncomputable instance instNormedAddCommGroupDualBlockType {l : ℕ}
    (P : DistributedProgram l) : ∀ j : Fin 3, NormedAddCommGroup (DualBlockType P j)
  | 0 => inferInstanceAs (NormedAddCommGroup (DistDualSpace l P.m P.h))
  | 1 => inferInstanceAs (NormedAddCommGroup (DistDualSpace l P.mShared P.hShared))
  | 2 => inferInstanceAs (NormedAddCommGroup (SharedCopies P))

/-- Real inner product structure on each dual block `DualBlockType P j`. -/
noncomputable instance instInnerProductSpaceDualBlockType {l : ℕ}
    (P : DistributedProgram l) : ∀ j : Fin 3, InnerProductSpace ℝ (DualBlockType P j)
  | 0 => inferInstanceAs (InnerProductSpace ℝ (DistDualSpace l P.m P.h))
  | 1 => inferInstanceAs (InnerProductSpace ℝ (DistDualSpace l P.mShared P.hShared))
  | 2 => inferInstanceAs (InnerProductSpace ℝ (SharedCopies P))

/-- Completeness of each dual block `DualBlockType P j`. -/
instance instCompleteSpaceDualBlockType {l : ℕ} (P : DistributedProgram l) :
    ∀ j : Fin 3, CompleteSpace (DualBlockType P j)
  | 0 => inferInstanceAs (CompleteSpace (DistDualSpace l P.m P.h))
  | 1 => inferInstanceAs (CompleteSpace (DistDualSpace l P.mShared P.hShared))
  | 2 => inferInstanceAs (CompleteSpace (SharedCopies P))

/-- Finite dimensionality of each dual block `DualBlockType P j`. -/
instance instFiniteDimensionalDualBlockType {l : ℕ} (P : DistributedProgram l) :
    ∀ j : Fin 3, FiniteDimensional ℝ (DualBlockType P j)
  | 0 => inferInstanceAs (FiniteDimensional ℝ (DistDualSpace l P.m P.h))
  | 1 => inferInstanceAs (FiniteDimensional ℝ (DistDualSpace l P.mShared P.hShared))
  | 2 => inferInstanceAs (FiniteDimensional ℝ (SharedCopies P))

/-- Normed group structure on each saddle block `SaddleBlockType P k`. -/
noncomputable instance instNormedAddCommGroupSaddleBlockType {l : ℕ}
    (P : DistributedProgram l) : ∀ k : Fin 3 ⊕ Fin 3, NormedAddCommGroup (SaddleBlockType P k)
  | .inl i => inferInstanceAs (NormedAddCommGroup (PrimalBlockType P i))
  | .inr j => inferInstanceAs (NormedAddCommGroup (DualBlockType P j))

/-- Real inner product structure on each saddle block `SaddleBlockType P k`. -/
noncomputable instance instInnerProductSpaceSaddleBlockType {l : ℕ}
    (P : DistributedProgram l) : ∀ k : Fin 3 ⊕ Fin 3, InnerProductSpace ℝ (SaddleBlockType P k)
  | .inl i => inferInstanceAs (InnerProductSpace ℝ (PrimalBlockType P i))
  | .inr j => inferInstanceAs (InnerProductSpace ℝ (DualBlockType P j))

/-- Completeness of each saddle block `SaddleBlockType P k`. -/
instance instCompleteSpaceSaddleBlockType {l : ℕ} (P : DistributedProgram l) :
    ∀ k : Fin 3 ⊕ Fin 3, CompleteSpace (SaddleBlockType P k)
  | .inl i => inferInstanceAs (CompleteSpace (PrimalBlockType P i))
  | .inr j => inferInstanceAs (CompleteSpace (DualBlockType P j))

/-- Finite dimensionality of each saddle block `SaddleBlockType P k`. -/
instance instFiniteDimensionalSaddleBlockType {l : ℕ} (P : DistributedProgram l) :
    ∀ k : Fin 3 ⊕ Fin 3, FiniteDimensional ℝ (SaddleBlockType P k)
  | .inl i => inferInstanceAs (FiniteDimensional ℝ (PrimalBlockType P i))
  | .inr j => inferInstanceAs (FiniteDimensional ℝ (DualBlockType P j))

/-- Stacked three-block primal Euclidean space `PiLp 2 (PrimalBlockType P)`. -/
abbrev PrimalState {l : ℕ} (P : DistributedProgram l) : Type := PiLp 2 (PrimalBlockType P)

/-- Stacked three-block dual Euclidean space `PiLp 2 (DualBlockType P)`. -/
abbrev DualState {l : ℕ} (P : DistributedProgram l) : Type := PiLp 2 (DualBlockType P)

/-- Stacked six-block saddle Euclidean space `PiLp 2 (SaddleBlockType P)`. -/
abbrev SaddleState {l : ℕ} (P : DistributedProgram l) : Type := PiLp 2 (SaddleBlockType P)

/-- Constructor assembling `(bx, tbx, bz)` into `PrimalState P`. -/
def mkPrimalState {l : ℕ} (P : DistributedProgram l) (bx : PrivateSpace P)
    (tbx : SharedCopies P) (bz : DistDualSpace l P.m P.h) : PrimalState P :=
  WithLp.toLp 2 fun | 0 => bx | 1 => tbx | 2 => bz

@[simp, grind =] theorem mkPrimalState_zero {l : ℕ} (P : DistributedProgram l)
    (bx : PrivateSpace P) (tbx : SharedCopies P) (bz : DistDualSpace l P.m P.h) :
    mkPrimalState P bx tbx bz 0 = bx := by rfl
@[simp, grind =] theorem mkPrimalState_one {l : ℕ} (P : DistributedProgram l)
    (bx : PrivateSpace P) (tbx : SharedCopies P) (bz : DistDualSpace l P.m P.h) :
    mkPrimalState P bx tbx bz 1 = tbx := by rfl
@[simp, grind =] theorem mkPrimalState_two {l : ℕ} (P : DistributedProgram l)
    (bx : PrivateSpace P) (tbx : SharedCopies P) (bz : DistDualSpace l P.m P.h) :
    mkPrimalState P bx tbx bz 2 = bz := by rfl

/-- Reconstruction of any `u : PrimalState P` from its three blocks. -/
@[simp, grind =] theorem mkPrimalState_eta {l : ℕ} (P : DistributedProgram l)
    (u : PrimalState P) : mkPrimalState P (u 0) (u 1) (u 2) = u := by ext i; fin_cases i <;> rfl
@[simp] theorem mkPrimalState_zero_all {l : ℕ} (P : DistributedProgram l) :
    mkPrimalState P 0 0 0 = 0 := by ext i; fin_cases i <;> rfl

/-- Constructor assembling `(by_, tby, tbz)` into `DualState P`. -/
def mkDualState {l : ℕ} (P : DistributedProgram l) (by_ : DistDualSpace l P.m P.h)
    (tby : DistDualSpace l P.mShared P.hShared) (tbz : SharedCopies P) : DualState P :=
  WithLp.toLp 2 fun | 0 => by_ | 1 => tby | 2 => tbz

@[simp, grind =] theorem mkDualState_zero {l : ℕ} (P : DistributedProgram l)
    (by_ : DistDualSpace l P.m P.h) (tby : DistDualSpace l P.mShared P.hShared)
    (tbz : SharedCopies P) : mkDualState P by_ tby tbz 0 = by_ := by rfl
@[simp, grind =] theorem mkDualState_one {l : ℕ} (P : DistributedProgram l)
    (by_ : DistDualSpace l P.m P.h) (tby : DistDualSpace l P.mShared P.hShared)
    (tbz : SharedCopies P) : mkDualState P by_ tby tbz 1 = tby := by rfl
@[simp, grind =] theorem mkDualState_two {l : ℕ} (P : DistributedProgram l)
    (by_ : DistDualSpace l P.m P.h) (tby : DistDualSpace l P.mShared P.hShared)
    (tbz : SharedCopies P) : mkDualState P by_ tby tbz 2 = tbz := by rfl

/-- Reconstruction of any `v : DualState P` from its three blocks. -/
@[simp, grind =] theorem mkDualState_eta {l : ℕ} (P : DistributedProgram l) (v : DualState P) :
    mkDualState P (v 0) (v 1) (v 2) = v := by ext j; fin_cases j <;> rfl
@[simp] theorem mkDualState_zero_all {l : ℕ} (P : DistributedProgram l) :
    mkDualState P 0 0 0 = 0 := by ext j; fin_cases j <;> rfl

/-- Constructor assembling `(bx, tbx, bz, by_, tby, tbz)` into `SaddleState P`. -/
def mkSaddleState {l : ℕ} (P : DistributedProgram l) (bx : PrivateSpace P)
    (tbx : SharedCopies P) (bz : DistDualSpace l P.m P.h) (by_ : DistDualSpace l P.m P.h)
    (tby : DistDualSpace l P.mShared P.hShared) (tbz : SharedCopies P) : SaddleState P :=
  Optimization.sumJoinPiLp (mkPrimalState P bx tbx bz) (mkDualState P by_ tby tbz)

theorem mkSaddleState_def {l : ℕ} (P : DistributedProgram l) (bx : PrivateSpace P)
    (tbx : SharedCopies P) (bz : DistDualSpace l P.m P.h) (by_ : DistDualSpace l P.m P.h)
    (tby : DistDualSpace l P.mShared P.hShared) (tbz : SharedCopies P) :
    mkSaddleState P bx tbx bz by_ tby tbz =
      Optimization.sumJoinPiLp (mkPrimalState P bx tbx bz) (mkDualState P by_ tby tbz) := by rfl

@[simp, grind =] theorem sumLeftPiLp_mkSaddleState {l : ℕ} (P : DistributedProgram l)
    (bx : PrivateSpace P) (tbx : SharedCopies P) (bz : DistDualSpace l P.m P.h)
    (by_ : DistDualSpace l P.m P.h) (tby : DistDualSpace l P.mShared P.hShared)
    (tbz : SharedCopies P) :
    Optimization.sumLeftPiLp (mkSaddleState P bx tbx bz by_ tby tbz) =
      mkPrimalState P bx tbx bz := by rw [mkSaddleState_def, Optimization.sumLeftPiLp_sumJoinPiLp]

@[simp, grind =] theorem sumRightPiLp_mkSaddleState {l : ℕ} (P : DistributedProgram l)
    (bx : PrivateSpace P) (tbx : SharedCopies P) (bz : DistDualSpace l P.m P.h)
    (by_ : DistDualSpace l P.m P.h) (tby : DistDualSpace l P.mShared P.hShared)
    (tbz : SharedCopies P) :
    Optimization.sumRightPiLp (mkSaddleState P bx tbx bz by_ tby tbz) =
      mkDualState P by_ tby tbz := by rw [mkSaddleState_def, Optimization.sumRightPiLp_sumJoinPiLp]

@[simp, grind =] theorem mkSaddleState_inl_zero {l : ℕ} (P : DistributedProgram l)
    (bx : PrivateSpace P) (tbx : SharedCopies P) (bz : DistDualSpace l P.m P.h)
    (by_ : DistDualSpace l P.m P.h) (tby : DistDualSpace l P.mShared P.hShared)
    (tbz : SharedCopies P) : mkSaddleState P bx tbx bz by_ tby tbz (.inl 0) = bx := by rfl
@[simp, grind =] theorem mkSaddleState_inl_one {l : ℕ} (P : DistributedProgram l)
    (bx : PrivateSpace P) (tbx : SharedCopies P) (bz : DistDualSpace l P.m P.h)
    (by_ : DistDualSpace l P.m P.h) (tby : DistDualSpace l P.mShared P.hShared)
    (tbz : SharedCopies P) : mkSaddleState P bx tbx bz by_ tby tbz (.inl 1) = tbx := by rfl
@[simp, grind =] theorem mkSaddleState_inl_two {l : ℕ} (P : DistributedProgram l)
    (bx : PrivateSpace P) (tbx : SharedCopies P) (bz : DistDualSpace l P.m P.h)
    (by_ : DistDualSpace l P.m P.h) (tby : DistDualSpace l P.mShared P.hShared)
    (tbz : SharedCopies P) : mkSaddleState P bx tbx bz by_ tby tbz (.inl 2) = bz := by rfl
@[simp, grind =] theorem mkSaddleState_inr_zero {l : ℕ} (P : DistributedProgram l)
    (bx : PrivateSpace P) (tbx : SharedCopies P) (bz : DistDualSpace l P.m P.h)
    (by_ : DistDualSpace l P.m P.h) (tby : DistDualSpace l P.mShared P.hShared)
    (tbz : SharedCopies P) : mkSaddleState P bx tbx bz by_ tby tbz (.inr 0) = by_ := by rfl
@[simp, grind =] theorem mkSaddleState_inr_one {l : ℕ} (P : DistributedProgram l)
    (bx : PrivateSpace P) (tbx : SharedCopies P) (bz : DistDualSpace l P.m P.h)
    (by_ : DistDualSpace l P.m P.h) (tby : DistDualSpace l P.mShared P.hShared)
    (tbz : SharedCopies P) : mkSaddleState P bx tbx bz by_ tby tbz (.inr 1) = tby := by rfl
@[simp, grind =] theorem mkSaddleState_inr_two {l : ℕ} (P : DistributedProgram l)
    (bx : PrivateSpace P) (tbx : SharedCopies P) (bz : DistDualSpace l P.m P.h)
    (by_ : DistDualSpace l P.m P.h) (tby : DistDualSpace l P.mShared P.hShared)
    (tbz : SharedCopies P) : mkSaddleState P bx tbx bz by_ tby tbz (.inr 2) = tbz := by rfl

/-- General primal block constraint family `(∏_k Q k, QTilde^l, ZSet)`. -/
def primalBlocksGen {l : ℕ} (P : DistributedProgram l)
    (Q : ∀ k : Fin l, Set (EuclideanSpace ℝ (Fin (P.n k))))
    (QTilde : Set (SharedSpace P)) (ZSet : Set (DistDualSpace l P.m P.h)) :
    ∀ i : Fin 3, Set (PrimalBlockType P i)
  | 0 => Optimization.productSet Q
  | 1 => Optimization.productSet (fun _ : Fin l ↦ QTilde)
  | 2 => ZSet

@[simp, grind =] theorem primalBlocksGen_zero {l : ℕ} (P : DistributedProgram l)
    (Q : ∀ k : Fin l, Set (EuclideanSpace ℝ (Fin (P.n k)))) (QTilde : Set (SharedSpace P))
    (ZSet : Set (DistDualSpace l P.m P.h)) :
    primalBlocksGen P Q QTilde ZSet 0 = Optimization.productSet Q := by rfl
@[simp, grind =] theorem primalBlocksGen_one {l : ℕ} (P : DistributedProgram l)
    (Q : ∀ k : Fin l, Set (EuclideanSpace ℝ (Fin (P.n k)))) (QTilde : Set (SharedSpace P))
    (ZSet : Set (DistDualSpace l P.m P.h)) :
    primalBlocksGen P Q QTilde ZSet 1 = Optimization.productSet (fun _ : Fin l ↦ QTilde) := by rfl
@[simp, grind =] theorem primalBlocksGen_two {l : ℕ} (P : DistributedProgram l)
    (Q : ∀ k : Fin l, Set (EuclideanSpace ℝ (Fin (P.n k)))) (QTilde : Set (SharedSpace P))
    (ZSet : Set (DistDualSpace l P.m P.h)) : primalBlocksGen P Q QTilde ZSet 2 = ZSet := by rfl

/-- General dual block constraint family `(YSet, TYSet, TZSet)`. -/
def dualBlocksGen {l : ℕ} (P : DistributedProgram l)
    (YSet : Set (DistDualSpace l P.m P.h)) (TYSet : Set (DistDualSpace l P.mShared P.hShared))
    (TZSet : Set (SharedCopies P)) : ∀ j : Fin 3, Set (DualBlockType P j)
  | 0 => YSet
  | 1 => TYSet
  | 2 => TZSet

@[simp, grind =] theorem dualBlocksGen_zero {l : ℕ} (P : DistributedProgram l)
    (YSet : Set (DistDualSpace l P.m P.h)) (TYSet : Set (DistDualSpace l P.mShared P.hShared))
    (TZSet : Set (SharedCopies P)) : dualBlocksGen P YSet TYSet TZSet 0 = YSet := by rfl
@[simp, grind =] theorem dualBlocksGen_one {l : ℕ} (P : DistributedProgram l)
    (YSet : Set (DistDualSpace l P.m P.h)) (TYSet : Set (DistDualSpace l P.mShared P.hShared))
    (TZSet : Set (SharedCopies P)) : dualBlocksGen P YSet TYSet TZSet 1 = TYSet := by rfl
@[simp, grind =] theorem dualBlocksGen_two {l : ℕ} (P : DistributedProgram l)
    (YSet : Set (DistDualSpace l P.m P.h)) (TYSet : Set (DistDualSpace l P.mShared P.hShared))
    (TZSet : Set (SharedCopies P)) : dualBlocksGen P YSet TYSet TZSet 2 = TZSet := by rfl

/-- Standard box-constrained primal block family `(X, X̃^l, ℝ^{l(m+h)})` for Algorithm 1. -/
def algPrimalBlocks {l : ℕ} (P : DistributedProgram l) : ∀ i : Fin 3, Set (PrimalBlockType P i) :=
  primalBlocksGen P (privateBox P) (sharedBox P) Set.univ

theorem algPrimalBlocks_def {l : ℕ} (P : DistributedProgram l) :
    algPrimalBlocks P = primalBlocksGen P (privateBox P) (sharedBox P) Set.univ := by rfl
@[simp, grind =] theorem algPrimalBlocks_zero {l : ℕ} (P : DistributedProgram l) :
    algPrimalBlocks P 0 = privateBoxSet P := by rfl
@[simp, grind =] theorem algPrimalBlocks_one {l : ℕ} (P : DistributedProgram l) :
    algPrimalBlocks P 1 = sharedCopiesBox P := by rfl
@[simp, grind =] theorem algPrimalBlocks_two {l : ℕ} (P : DistributedProgram l) :
    algPrimalBlocks P 2 = Set.univ := by rfl

/-- Standard cone-constrained dual block family `(Y^l, Ỹ^l, ℝ^{l ñ})` for Algorithm 1. -/
def algDualBlocks {l : ℕ} (P : DistributedProgram l) : ∀ j : Fin 3, Set (DualBlockType P j) :=
  dualBlocksGen P (distDualCone l P.m P.h) (distDualCone l P.mShared P.hShared) Set.univ

theorem algDualBlocks_def {l : ℕ} (P : DistributedProgram l) : algDualBlocks P =
    dualBlocksGen P (distDualCone l P.m P.h) (distDualCone l P.mShared P.hShared) Set.univ := by rfl
@[simp, grind =] theorem algDualBlocks_zero {l : ℕ} (P : DistributedProgram l) :
    algDualBlocks P 0 = distDualCone l P.m P.h := by rfl
@[simp, grind =] theorem algDualBlocks_one {l : ℕ} (P : DistributedProgram l) :
    algDualBlocks P 1 = distDualCone l P.mShared P.hShared := by rfl
@[simp, grind =] theorem algDualBlocks_two {l : ℕ} (P : DistributedProgram l) :
    algDualBlocks P 2 = Set.univ := by rfl

/-- Product primal constraint domain `Optimization.productSet (algPrimalBlocks P)`. -/
def algPrimalSet {l : ℕ} (P : DistributedProgram l) : Set (PrimalState P) :=
  Optimization.productSet (algPrimalBlocks P)

theorem algPrimalSet_def {l : ℕ} (P : DistributedProgram l) :
    algPrimalSet P = Optimization.productSet (algPrimalBlocks P) := by rfl

/-- Product dual constraint domain `Optimization.productSet (algDualBlocks P)`. -/
def algDualSet {l : ℕ} (P : DistributedProgram l) : Set (DualState P) :=
  Optimization.productSet (algDualBlocks P)

theorem algDualSet_def {l : ℕ} (P : DistributedProgram l) :
    algDualSet P = Optimization.productSet (algDualBlocks P) := by rfl

/-- Six-block product saddle constraint domain for Algorithm 1. -/
def algSaddleSet {l : ℕ} (P : DistributedProgram l) : Set (SaddleState P) :=
  Optimization.productSet (Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
    (algPrimalBlocks P) (algDualBlocks P))

theorem algSaddleSet_def {l : ℕ} (P : DistributedProgram l) :
    algSaddleSet P = Optimization.productSet (Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
      (algPrimalBlocks P) (algDualBlocks P)) := by rfl

/-- `algSaddleSet P` equals `Optimization.sumProductSet (algPrimalSet P) (algDualSet P)`. -/
theorem algSaddleSet_eq_sumProductSet {l : ℕ} (P : DistributedProgram l) :
    algSaddleSet P = Optimization.sumProductSet (algPrimalSet P) (algDualSet P) := by
  rw [algSaddleSet_def, algPrimalSet_def, algDualSet_def]
  exact (Optimization.sumProductSet_productSet (H := SaddleBlockType P)
    (algPrimalBlocks P) (algDualBlocks P)).symm

/-- Every block of `algPrimalBlocks P` is closed. -/
theorem isClosed_algPrimalBlocks {l : ℕ} (P : DistributedProgram l) (i : Fin 3) :
    IsClosed (algPrimalBlocks P i) := by
  fin_cases i
  · exact isClosed_privateBoxSet P
  · exact isClosed_sharedCopiesBox P
  · exact isClosed_univ

/-- Every block of `algPrimalBlocks P` is convex. -/
theorem convex_algPrimalBlocks {l : ℕ} (P : DistributedProgram l) (i : Fin 3) :
    Convex ℝ (algPrimalBlocks P i) := by
  fin_cases i
  · exact convex_privateBoxSet P
  · exact convex_sharedCopiesBox P
  · exact convex_univ

/-- Every block of `algDualBlocks P` is closed. -/
theorem isClosed_algDualBlocks {l : ℕ} (P : DistributedProgram l) (j : Fin 3) :
    IsClosed (algDualBlocks P j) := by
  fin_cases j
  · exact isClosed_distDualCone l P.m P.h
  · exact isClosed_distDualCone l P.mShared P.hShared
  · exact isClosed_univ

/-- Every block of `algDualBlocks P` is convex. -/
theorem convex_algDualBlocks {l : ℕ} (P : DistributedProgram l) (j : Fin 3) :
    Convex ℝ (algDualBlocks P j) := by
  fin_cases j
  · exact convex_distDualCone l P.m P.h
  · exact convex_distDualCone l P.mShared P.hShared
  · exact convex_univ

/-- Nonemptiness of `algPrimalBlocks P` under nonempty local and shared boxes. -/
theorem nonempty_algPrimalBlocks {l : ℕ} {P : DistributedProgram l}
    (hx : ∀ k i, P.xLo k i ≤ P.xHi k i) (htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i) (i : Fin 3) :
    (algPrimalBlocks P i).Nonempty := by
  fin_cases i
  · exact Optimization.nonempty_productSet_iff.mpr fun k ↦ nonempty_privateBox_iff.mpr (hx k)
  · exact Optimization.nonempty_productSet_iff.mpr fun _ ↦ nonempty_sharedBox_iff.mpr htx
  · exact ⟨0, Set.mem_univ 0⟩

/-- Every block of `algDualBlocks P` is nonempty (containing `0`). -/
theorem nonempty_algDualBlocks {l : ℕ} (P : DistributedProgram l) (j : Fin 3) :
    (algDualBlocks P j).Nonempty := by
  fin_cases j
  · exact ⟨0, fun _ ↦ zero_mem_dualCone P.m P.h⟩
  · exact ⟨0, fun _ ↦ zero_mem_dualCone P.mShared P.hShared⟩
  · exact ⟨0, Set.mem_univ 0⟩

/-- `algPrimalSet P` is closed. -/
theorem isClosed_algPrimalSet {l : ℕ} (P : DistributedProgram l) : IsClosed (algPrimalSet P) :=
  Optimization.isClosed_productSet (isClosed_algPrimalBlocks P)

/-- `algPrimalSet P` is convex. -/
theorem convex_algPrimalSet {l : ℕ} (P : DistributedProgram l) : Convex ℝ (algPrimalSet P) :=
  Optimization.convex_productSet (convex_algPrimalBlocks P)

/-- `algDualSet P` is closed. -/
theorem isClosed_algDualSet {l : ℕ} (P : DistributedProgram l) : IsClosed (algDualSet P) :=
  Optimization.isClosed_productSet (isClosed_algDualBlocks P)

/-- `algDualSet P` is convex. -/
theorem convex_algDualSet {l : ℕ} (P : DistributedProgram l) : Convex ℝ (algDualSet P) :=
  Optimization.convex_productSet (convex_algDualBlocks P)

/-- `algSaddleSet P` is closed. -/
theorem isClosed_algSaddleSet {l : ℕ} (P : DistributedProgram l) : IsClosed (algSaddleSet P) :=
  Optimization.isClosed_productSet fun k ↦ by
    cases k with
    | inl i => exact isClosed_algPrimalBlocks P i
    | inr j => exact isClosed_algDualBlocks P j

/-- `algSaddleSet P` is convex. -/
theorem convex_algSaddleSet {l : ℕ} (P : DistributedProgram l) : Convex ℝ (algSaddleSet P) :=
  Optimization.convex_productSet fun k ↦ by
    cases k with
    | inl i => exact convex_algPrimalBlocks P i
    | inr j => exact convex_algDualBlocks P j

/-- Membership equivalence between `algPrimalSet P` and `distPrimalSet P`. -/
theorem mem_algPrimalSet_iff {l : ℕ} {P : DistributedProgram l} {u : PrimalState P} :
    u ∈ algPrimalSet P ↔ (u 0, u 1, u 2) ∈ distPrimalSet P := by
  rw [algPrimalSet_def, Optimization.mem_productSet_iff, mem_distPrimalSet_iff]
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Membership equivalence between `algDualSet P` and `distDualSet P`. -/
theorem mem_algDualSet_iff {l : ℕ} {P : DistributedProgram l} {v : DualState P} :
    v ∈ algDualSet P ↔ (v 0, v 1, v 2) ∈ distDualSet P := by
  rw [algDualSet_def, Optimization.mem_productSet_iff, mem_distDualSet_iff]
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ j ↦ ?_⟩
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

/-- Membership characterization for `algSaddleSet P` via left and right block projections. -/
@[simp, grind =] theorem mem_algSaddleSet_iff {l : ℕ} {P : DistributedProgram l}
    {z : SaddleState P} : z ∈ algSaddleSet P ↔
      Optimization.sumLeftPiLp z ∈ algPrimalSet P ∧
      Optimization.sumRightPiLp z ∈ algDualSet P := by
  rw [algSaddleSet_eq_sumProductSet, Optimization.mem_sumProductSet_iff]

end BlockState

/-! ### 2. Block Saddle Objective, Gradients, and Convexity-Concavity -/

section SaddleOperator

/-- Distributed saddle objective `G_w` (`eq:sf-sp:d`) viewed on `PrimalState P × DualState P`. -/
noncomputable def distSaddlePhi {l : ℕ} (P : DistributedProgram l) (W : Matrix (Fin l) (Fin l) ℝ)
    (u : PrimalState P) (v : DualState P) : ℝ :=
  distLagrangian P W (u 0, u 1, u 2) (v 0, v 1, v 2)

theorem distSaddlePhi_def {l : ℕ} (P : DistributedProgram l) (W : Matrix (Fin l) (Fin l) ℝ)
    (u : PrimalState P) (v : DualState P) :
    distSaddlePhi P W u v = distLagrangian P W (u 0, u 1, u 2) (v 0, v 1, v 2) := by rfl

@[simp]
theorem distSaddlePhi_zero_dual {l : ℕ} (P : DistributedProgram l) (W : Matrix (Fin l) (Fin l) ℝ)
    (u : PrimalState P) : distSaddlePhi P W u 0 = distPrimalObj P (u 0) (u 1) := by
  rw [distSaddlePhi_def]; exact distLagrangian_zero_dual P W (u 0) (u 1) (u 2)

/-- Saddle-point equivalence between `distSaddlePhi` on `algPrimalSet × algDualSet` and
`IsDistSaddlePoint`. -/
theorem isSaddlePointOn_algSet_iff_isDistSaddlePoint {l : ℕ} {P : DistributedProgram l}
    {W : Matrix (Fin l) (Fin l) ℝ} {u : PrimalState P} {v : DualState P} :
    (u ∈ algPrimalSet P ∧ v ∈ algDualSet P ∧
      IsSaddlePointOn (algPrimalSet P) (algDualSet P) (distSaddlePhi P W) u v) ↔
      IsDistSaddlePoint P W (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) := by
  rw [isDistSaddlePoint_def, mem_algPrimalSet_iff, mem_algDualSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ⟨bx, tbx, bz⟩ hp ⟨by_, tby, tbz⟩ hd ↦ ?_,
    fun h u' hu' v' hv' ↦ ?_⟩
  · simpa [distSaddlePhi_def] using h (mkPrimalState P bx tbx bz)
      (by simpa [mem_algPrimalSet_iff] using hp) (mkDualState P by_ tby tbz)
      (by simpa [mem_algDualSet_iff] using hd)
  · rw [distSaddlePhi_def, distSaddlePhi_def]
    exact h (u' 0, u' 1, u' 2) (mem_algPrimalSet_iff.mp hu')
      (v' 0, v' 1, v' 2) (mem_algDualSet_iff.mp hv')

/-- Primal gradient `∇_u G_w(u, v)` of `distSaddlePhi`, including the shared-constraint adjoint
term `sharedAdjoint P (v 1 k)` on block `1`. -/
noncomputable def distPrimalGrad {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (u : PrimalState P) (v : DualState P) : PrimalState P :=
  mkPrimalState P
    (WithLp.toLp 2 fun k ↦ gX k (u 0 k) (u 1 k) + localAdjoint P k (v 0 k))
    (WithLp.toLp 2 fun k ↦ gTx k (u 0 k) (u 1 k) + sharedAdjoint P (v 1 k) + commAction W (v 2) k)
    (commAction W (v 0))

theorem distPrimalGrad_def {l : ℕ} (P : DistributedProgram l) (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (u : PrimalState P) (v : DualState P) :
    distPrimalGrad P W gX gTx u v = mkPrimalState P
      (WithLp.toLp 2 fun k ↦ gX k (u 0 k) (u 1 k) + localAdjoint P k (v 0 k))
      (WithLp.toLp 2 fun k ↦
        gTx k (u 0 k) (u 1 k) + sharedAdjoint P (v 1 k) + commAction W (v 2) k)
      (commAction W (v 0)) := by rfl

@[simp, grind =] theorem distPrimalGrad_zero {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (u : PrimalState P) (v : DualState P) :
    distPrimalGrad P W gX gTx u v 0 =
      WithLp.toLp 2 fun k ↦ gX k (u 0 k) (u 1 k) + localAdjoint P k (v 0 k) := by rfl

@[simp, grind =] theorem distPrimalGrad_one {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (u : PrimalState P) (v : DualState P) :
    distPrimalGrad P W gX gTx u v 1 =
      WithLp.toLp 2 fun k ↦
        gTx k (u 0 k) (u 1 k) + sharedAdjoint P (v 1 k) + commAction W (v 2) k := by rfl

@[simp, grind =] theorem distPrimalGrad_two {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (u : PrimalState P) (v : DualState P) :
    distPrimalGrad P W gX gTx u v 2 = commAction W (v 0) := by rfl

/-- Negative dual gradient `∇_v (-G_w(u, v))` of `distSaddlePhi`. -/
noncomputable def distDualNegGrad {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ) (u : PrimalState P) : DualState P → DualState P :=
  Function.const (DualState P) <| mkDualState P
    (WithLp.toLp 2 fun k ↦ -(localResidual P k (u 0 k) + commAction W (u 2) k))
    (WithLp.toLp 2 fun k ↦ -sharedResidual P (u 1 k))
    (-commAction W (u 1))

theorem distDualNegGrad_def {l : ℕ} (P : DistributedProgram l) (W : Matrix (Fin l) (Fin l) ℝ)
    (u : PrimalState P) (v : DualState P) :
    distDualNegGrad P W u v = mkDualState P
      (WithLp.toLp 2 fun k ↦ -(localResidual P k (u 0 k) + commAction W (u 2) k))
      (WithLp.toLp 2 fun k ↦ -sharedResidual P (u 1 k))
      (-commAction W (u 1)) := by rfl

@[simp, grind =] theorem distDualNegGrad_zero {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ) (u : PrimalState P) (v : DualState P) :
    distDualNegGrad P W u v 0 =
      WithLp.toLp 2 fun k ↦ -(localResidual P k (u 0 k) + commAction W (u 2) k) := by rfl

@[simp, grind =] theorem distDualNegGrad_one {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ) (u : PrimalState P) (v : DualState P) :
    distDualNegGrad P W u v 1 = WithLp.toLp 2 fun k ↦ -sharedResidual P (u 1 k) := by rfl

@[simp, grind =] theorem distDualNegGrad_two {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ) (u : PrimalState P) (v : DualState P) :
    distDualNegGrad P W u v 2 = -commAction W (u 1) := by rfl

/-- Six-block monotone saddle operator `F(z) = (∇_u G_w, -∇_v G_w)` on `SaddleState P`. -/
noncomputable def distSaddleOp {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (z : SaddleState P) : SaddleState P :=
  Optimization.sumJoinPiLp
    (distPrimalGrad P W gX gTx (Optimization.sumLeftPiLp z) (Optimization.sumRightPiLp z))
    (distDualNegGrad P W (Optimization.sumLeftPiLp z) (Optimization.sumRightPiLp z))

theorem distSaddleOp_def {l : ℕ} (P : DistributedProgram l) (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (z : SaddleState P) :
    distSaddleOp P W gX gTx z = Optimization.sumJoinPiLp
      (distPrimalGrad P W gX gTx (Optimization.sumLeftPiLp z) (Optimization.sumRightPiLp z))
      (distDualNegGrad P W (Optimization.sumLeftPiLp z) (Optimization.sumRightPiLp z)) := by rfl

@[simp, grind =] theorem sumLeftPiLp_distSaddleOp {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (z : SaddleState P) :
    Optimization.sumLeftPiLp (distSaddleOp P W gX gTx z) =
      distPrimalGrad P W gX gTx (Optimization.sumLeftPiLp z) (Optimization.sumRightPiLp z) := by
  rw [distSaddleOp_def, Optimization.sumLeftPiLp_sumJoinPiLp]

@[simp, grind =] theorem sumRightPiLp_distSaddleOp {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (z : SaddleState P) :
    Optimization.sumRightPiLp (distSaddleOp P W gX gTx z) =
      distDualNegGrad P W (Optimization.sumLeftPiLp z) (Optimization.sumRightPiLp z) := by
  rw [distSaddleOp_def, Optimization.sumRightPiLp_sumJoinPiLp]

private lemma hasGradientAt_of_affine_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {g x : E}
    (h : ∀ y, φ y - φ x = ⟪g, y - x⟫_ℝ) : HasGradientAt φ g x := by
  have hrew : φ = fun y ↦ ⟪g, y⟫_ℝ + (φ x - ⟪g, x⟫_ℝ) := funext fun y ↦ by
    have hy := h y; rw [inner_sub_right] at hy; linarith
  rw [hrew, hasGradientAt_iff_hasFDerivAt]
  exact (innerSL ℝ g).hasFDerivAt.add_const _

private lemma hasGradientAt_fin_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {l : ℕ} {f : Fin l → E → ℝ} {g : Fin l → E} {x : E}
    (h : ∀ k, HasGradientAt (f k) (g k) x) :
    HasGradientAt (fun y ↦ ∑ k : Fin l, f k y) (∑ k : Fin l, g k) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  convert HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ (h k).hasFDerivAt
  simp [Finset.sum_apply]

/-- Primal `HasGradientAt` for `distSaddlePhi` under symmetric `W` and `HasSmoothConvexObj`. -/
theorem hasGradientAt_distSaddlePhi_primal {l : ℕ} {P : DistributedProgram l}
    {W : Matrix (Fin l) (Fin l) ℝ} (hW : W.IsSymm)
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L)
    (u : PrimalState P) (v : DualState P) :
    HasGradientAt (fun u' ↦ distSaddlePhi P W u' v) (distPrimalGrad P W gX gTx u v) u := by
  let fkGrad (k : Fin l) : PrimalState P := mkPrimalState P
    (WithLp.toLp 2 fun j ↦ if hj : j = k then hj ▸ gX k (u 0 k) (u 1 k) else 0)
    (WithLp.toLp 2 fun j ↦ if j = k then gTx k (u 0 k) (u 1 k) else 0) 0
  have hfk (k : Fin l) : HasGradientAt (fun u' : PrimalState P ↦ P.f k (u' 0 k) (u' 1 k))
      (fkGrad k) u := by
    let πkL : PrimalState P →ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) :=
      ⟨⟨fun u' ↦ WithLp.toLp 2 (u' 0 k, u' 1 k),
        fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl rfl)⟩,
        fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl rfl)⟩
    let πk : PrimalState P →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) :=
      ⟨πkL, πkL.continuous_of_finiteDimensional⟩
    have hcomp := (hObj.hasGradientAt k (u 0 k) (u 1 k)).hasFDerivAt.comp u πk.hasFDerivAt
    have hderiv : InnerProductSpace.toDual ℝ (PrimalState P) (fkGrad k) =
        (InnerProductSpace.toDual ℝ _
          (WithLp.toLp 2 (gX k (u 0 k) (u 1 k), gTx k (u 0 k) (u 1 k)))).comp πk := by
      ext w
      change ⟪fkGrad k, w⟫_ℝ = ⟪WithLp.toLp 2 (gX k (u 0 k) (u 1 k), gTx k (u 0 k) (u 1 k)),
        WithLp.toLp 2 (w 0 k, w 1 k)⟫_ℝ
      rw [PiLp.inner_apply (fkGrad k) w, Fin.sum_univ_three, WithLp.prod_inner_apply]
      change ⟪fkGrad k 0, w 0⟫_ℝ + ⟪fkGrad k 1, w 1⟫_ℝ + ⟪fkGrad k 2, w 2⟫_ℝ =
        ⟪gX k (u 0 k) (u 1 k), w 0 k⟫_ℝ + ⟪gTx k (u 0 k) (u 1 k), w 1 k⟫_ℝ
      simp only [fkGrad, mkPrimalState_zero, mkPrimalState_one, mkPrimalState_two, inner_zero_left,
        add_zero, PiLp.inner_apply]
      rw [Finset.sum_eq_single k (fun j _ hj ↦ by
          change ⟪if h : j = k then h ▸ gX k (u 0 k) (u 1 k) else 0, w 0 j⟫_ℝ = 0
          simp only [hj, ↓reduceDIte, inner_zero_left]) (by simp),
        Finset.sum_eq_single k (fun j _ hj ↦ by
          change ⟪if j = k then gTx k (u 0 k) (u 1 k) else 0, w 1 j⟫_ℝ = 0
          simp only [hj, ↓reduceIte, inner_zero_left]) (by simp)]
      change ⟪if h : k = k then h ▸ gX k (u 0 k) (u 1 k) else 0, w 0 k⟫_ℝ +
          ⟪if k = k then gTx k (u 0 k) (u 1 k) else 0, w 1 k⟫_ℝ =
        ⟪gX k (u 0 k) (u 1 k), w 0 k⟫_ℝ + ⟪gTx k (u 0 k) (u 1 k), w 1 k⟫_ℝ
      simp only [↓reduceDIte, ↓reduceIte]
    rw [hasGradientAt_iff_hasFDerivAt, hderiv]; exact hcomp
  let aff (u' : PrimalState P) : ℝ :=
    (∑ k : Fin l, (⟪v 0 k, localResidual P k (u' 0 k)⟫_ℝ +
      ⟪v 1 k, sharedResidual P (u' 1 k)⟫_ℝ)) +
    ⟪u' 2, commAction W (v 0)⟫_ℝ + ⟪v 2, commAction W (u' 1)⟫_ℝ
  let affGrad : PrimalState P := mkPrimalState P
    (WithLp.toLp 2 fun k ↦ localAdjoint P k (v 0 k))
    (WithLp.toLp 2 fun k ↦ sharedAdjoint P (v 1 k) + commAction W (v 2) k)
    (commAction W (v 0))
  have haff : HasGradientAt aff affGrad u := hasGradientAt_of_affine_sub fun u' ↦ by
    dsimp only [aff]
    rw [inner_commAction_comm hW (v 2) (u' 1), inner_commAction_comm hW (v 2) (u 1),
      PiLp.inner_apply affGrad (u' - u), Fin.sum_univ_three]
    change (∑ k : Fin l, (⟪v 0 k, localResidual P k (u' 0 k)⟫_ℝ +
          ⟪v 1 k, sharedResidual P (u' 1 k)⟫_ℝ)) +
        ⟪u' 2, commAction W (v 0)⟫_ℝ + ⟪commAction W (v 2), u' 1⟫_ℝ -
      ((∑ k : Fin l, (⟪v 0 k, localResidual P k (u 0 k)⟫_ℝ +
          ⟪v 1 k, sharedResidual P (u 1 k)⟫_ℝ)) +
        ⟪u 2, commAction W (v 0)⟫_ℝ + ⟪commAction W (v 2), u 1⟫_ℝ) =
      ⟪affGrad 0, (u' - u) 0⟫_ℝ + ⟪affGrad 1, (u' - u) 1⟫_ℝ + ⟪affGrad 2, (u' - u) 2⟫_ℝ
    simp only [affGrad, mkPrimalState_zero, mkPrimalState_one, mkPrimalState_two, PiLp.sub_apply,
      Finset.sum_add_distrib]
    rw [PiLp.inner_apply (WithLp.toLp 2 fun k ↦ localAdjoint P k (v 0 k)),
      PiLp.inner_apply (WithLp.toLp 2 fun k ↦ sharedAdjoint P (v 1 k) + commAction W (v 2) k)]
    simp only [PiLp.sub_apply, inner_add_left, Finset.sum_add_distrib,
      real_inner_comm (commAction W (v 0))]
    have h1 : ∑ k : Fin l, ⟪v 0 k, localResidual P k (u' 0 k)⟫_ℝ -
        ∑ k : Fin l, ⟪v 0 k, localResidual P k (u 0 k)⟫_ℝ =
        ∑ k : Fin l, ⟪localAdjoint P k (v 0 k), u' 0 k - u 0 k⟫_ℝ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ localResidual_inner_sub P (v 0 k) k (u' 0 k) (u 0 k)
    have h2 : ∑ k : Fin l, ⟪v 1 k, sharedResidual P (u' 1 k)⟫_ℝ -
        ∑ k : Fin l, ⟪v 1 k, sharedResidual P (u 1 k)⟫_ℝ =
        ∑ k : Fin l, ⟪sharedAdjoint P (v 1 k), u' 1 k - u 1 k⟫_ℝ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ sharedResidual_inner_sub P (v 1 k) (u' 1 k) (u 1 k)
    have h3 : ⟪commAction W (v 0), u' 2⟫_ℝ - ⟪commAction W (v 0), u 2⟫_ℝ =
        ⟪commAction W (v 0), u' 2 - u 2⟫_ℝ := (inner_sub_right _ _ _).symm
    have h4 : ⟪commAction W (v 2), u' 1⟫_ℝ - ⟪commAction W (v 2), u 1⟫_ℝ =
        ∑ k : Fin l, ⟪commAction W (v 2) k, u' 1 k - u 1 k⟫_ℝ := by
      rw [← inner_sub_right, PiLp.inner_apply]; rfl
    linarith
  have hphi_eq : (fun u' : PrimalState P ↦ distSaddlePhi P W u' v) =
      fun u' ↦ (∑ k : Fin l, P.f k (u' 0 k) (u' 1 k)) + aff u' := funext fun u' ↦ by
    simp only [aff, distSaddlePhi_def, distLagrangian_def, Finset.sum_add_distrib]; ring
  have hgrad_eq : distPrimalGrad P W gX gTx u v = (∑ k : Fin l, fkGrad k) + affGrad := by
    ext i; fin_cases i
    · change (distPrimalGrad P W gX gTx u v 0) = (∑ k : Fin l, fkGrad k) 0 + affGrad 0
      ext k r
      simp only [distPrimalGrad_zero, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, fkGrad,
        affGrad, mkPrimalState_zero]
      rw [Finset.sum_eq_single k (fun j _ hj ↦ by
        change (if h : k = j then h ▸ gX j (u 0 j) (u 1 j) else 0) r = 0
        simp only [hj.symm, ↓reduceDIte, PiLp.zero_apply]) (by simp)]
      change _ = (if h : k = k then h ▸ gX k (u 0 k) (u 1 k) else 0) r +
        localAdjoint P k (v 0 k) r
      simp only [↓reduceDIte]
    · change (distPrimalGrad P W gX gTx u v 1) = (∑ k : Fin l, fkGrad k) 1 + affGrad 1
      ext k r
      simp only [distPrimalGrad_one, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, fkGrad,
        affGrad, mkPrimalState_one]
      rw [Finset.sum_eq_single k (fun j _ hj ↦ by
        change (if k = j then gTx j (u 0 j) (u 1 j) else 0) r = 0
        simp only [hj.symm, ↓reduceIte, PiLp.zero_apply]) (by simp)]
      change _ = (if k = k then gTx k (u 0 k) (u 1 k) else 0) r +
        (sharedAdjoint P (v 1 k) r + commAction W (v 2) k r)
      simp only [↓reduceIte, add_assoc]
    · change (distPrimalGrad P W gX gTx u v 2) = (∑ k : Fin l, fkGrad k) 2 + affGrad 2
      simp [fkGrad, affGrad, WithLp.ofLp_sum]
  rw [hphi_eq, hgrad_eq, hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_fin_sum hfk).hasFDerivAt.add haff.hasFDerivAt

/-- Dual `HasGradientAt` for `-distSaddlePhi` under symmetric `W`. -/
theorem hasGradientAt_neg_distSaddlePhi_dual {l : ℕ} (P : DistributedProgram l)
    {W : Matrix (Fin l) (Fin l) ℝ} (hW : W.IsSymm) (u : PrimalState P) (v : DualState P) :
    HasGradientAt (fun v' ↦ -distSaddlePhi P W u v') (distDualNegGrad P W u v) v :=
  hasGradientAt_of_affine_sub fun v' ↦ by
    rw [distSaddlePhi_def, distSaddlePhi_def, distLagrangian_def, distLagrangian_def,
      inner_commAction_comm hW (u 2) (v' 0), inner_commAction_comm hW (u 2) (v 0),
      PiLp.inner_apply (distDualNegGrad P W u v) (v' - v), Fin.sum_univ_three]
    change -(∑ k : Fin l, (P.f k (u 0 k) (u 1 k) + ⟪v' 0 k, localResidual P k (u 0 k)⟫_ℝ +
          ⟪v' 1 k, sharedResidual P (u 1 k)⟫_ℝ) +
        ⟪commAction W (u 2), v' 0⟫_ℝ + ⟪v' 2, commAction W (u 1)⟫_ℝ) -
      -(∑ k : Fin l, (P.f k (u 0 k) (u 1 k) + ⟪v 0 k, localResidual P k (u 0 k)⟫_ℝ +
          ⟪v 1 k, sharedResidual P (u 1 k)⟫_ℝ) +
        ⟪commAction W (u 2), v 0⟫_ℝ + ⟪v 2, commAction W (u 1)⟫_ℝ) =
      ⟪distDualNegGrad P W u v 0, (v' - v) 0⟫_ℝ +
        ⟪distDualNegGrad P W u v 1, (v' - v) 1⟫_ℝ +
        ⟪distDualNegGrad P W u v 2, (v' - v) 2⟫_ℝ
    simp only [distDualNegGrad_zero, distDualNegGrad_one, distDualNegGrad_two, PiLp.sub_apply,
      Finset.sum_add_distrib, inner_neg_left]
    rw [PiLp.inner_apply (WithLp.toLp 2 fun k ↦ -(localResidual P k (u 0 k) +
      commAction W (u 2) k)), PiLp.inner_apply (WithLp.toLp 2 fun k ↦ -sharedResidual P (u 1 k))]
    simp only [PiLp.sub_apply, inner_neg_left, inner_add_left, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    have h1 : ∑ k : Fin l, ⟪v' 0 k, localResidual P k (u 0 k)⟫_ℝ -
        ∑ k : Fin l, ⟪v 0 k, localResidual P k (u 0 k)⟫_ℝ =
        ∑ k : Fin l, ⟪localResidual P k (u 0 k), v' 0 k - v 0 k⟫_ℝ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← inner_sub_left, real_inner_comm]
    have h2 : ∑ k : Fin l, ⟪v' 1 k, sharedResidual P (u 1 k)⟫_ℝ -
        ∑ k : Fin l, ⟪v 1 k, sharedResidual P (u 1 k)⟫_ℝ =
        ∑ k : Fin l, ⟪sharedResidual P (u 1 k), v' 1 k - v 1 k⟫_ℝ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← inner_sub_left, real_inner_comm]
    have h3 : ⟪commAction W (u 2), v' 0⟫_ℝ - ⟪commAction W (u 2), v 0⟫_ℝ =
        ∑ k : Fin l, ⟪commAction W (u 2) k, v' 0 k - v 0 k⟫_ℝ := by
      rw [← inner_sub_right, PiLp.inner_apply]; rfl
    have h4 : ⟪v' 2, commAction W (u 1)⟫_ℝ - ⟪v 2, commAction W (u 1)⟫_ℝ =
        ⟪commAction W (u 1), v' 2 - v 2⟫_ℝ := by rw [← inner_sub_left, real_inner_comm]
    linarith

/-- Primal convexity of `distSaddlePhi` on any product of convex subsets `Q k ⊆ privateBox P k`,
`QTilde ⊆ sharedBox P`, and convex `ZSet`. -/
theorem convexOn_distSaddlePhi_primal {l : ℕ} {P : DistributedProgram l}
    (W : Matrix (Fin l) (Fin l) ℝ)
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L)
    {Q : ∀ k : Fin l, Set (EuclideanSpace ℝ (Fin (P.n k)))} (hQ_sub : ∀ k, Q k ⊆ privateBox P k)
    (hQ_cv : ∀ k, Convex ℝ (Q k)) {QTilde : Set (SharedSpace P)}
    (hQT_sub : QTilde ⊆ sharedBox P) (hQT_cv : Convex ℝ QTilde)
    {ZSet : Set (DistDualSpace l P.m P.h)} (hZ_cv : Convex ℝ ZSet) (v : DualState P) :
    ConvexOn ℝ (Optimization.productSet (primalBlocksGen P Q QTilde ZSet))
      (fun u ↦ distSaddlePhi P W u v) := by
  have hS_cv : Convex ℝ (Optimization.productSet (primalBlocksGen P Q QTilde ZSet)) :=
    Optimization.convex_productSet fun i ↦ by
      fin_cases i
      · exact Optimization.convex_productSet hQ_cv
      · exact Optimization.convex_productSet fun _ ↦ hQT_cv
      · exact hZ_cv
  refine ⟨hS_cv, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
  have hfk (k : Fin l) : P.f k ((a • u₁ + b • u₂) 0 k) ((a • u₁ + b • u₂) 1 k) ≤
      a * P.f k (u₁ 0 k) (u₁ 1 k) + b * P.f k (u₂ 0 k) (u₂ 1 k) := by
    have hz₁ : WithLp.toLp 2 (u₁ 0 k, u₁ 1 k) ∈
        {z : WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) |
          z.fst ∈ privateBox P k ∧ z.snd ∈ sharedBox P} := ⟨hQ_sub k (hu₁ 0 k), hQT_sub (hu₁ 1 k)⟩
    have hz₂ : WithLp.toLp 2 (u₂ 0 k, u₂ 1 k) ∈
        {z : WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) |
          z.fst ∈ privateBox P k ∧ z.snd ∈ sharedBox P} := ⟨hQ_sub k (hu₂ 0 k), hQT_sub (hu₂ 1 k)⟩
    simpa [smul_eq_mul] using (hObj.convexOn k).2 hz₁ hz₂ ha hb hab
  have hres1 (k : Fin l) : localResidual P k ((a • u₁ + b • u₂) 0 k) =
      a • localResidual P k (u₁ 0 k) + b • localResidual P k (u₂ 0 k) := by
    simp only [localResidual_eq_toEuclideanLin_sub, PiLp.add_apply, PiLp.smul_apply, map_add,
      map_smul, smul_sub]
    nth_rw 1 [← one_smul ℝ (localConRhs P k), ← hab, add_smul]; abel
  have hres2 (k : Fin l) : sharedResidual P ((a • u₁ + b • u₂) 1 k) =
      a • sharedResidual P (u₁ 1 k) + b • sharedResidual P (u₂ 1 k) := by
    simp only [sharedResidual_eq_toEuclideanLin_sub, PiLp.add_apply, PiLp.smul_apply, map_add,
      map_smul, smul_sub]
    nth_rw 1 [← one_smul ℝ (sharedConRhs P), ← hab, add_smul]; abel
  have hcomm1 : commAction W ((a • u₁ + b • u₂) 1) =
      a • commAction W (u₁ 1) + b • commAction W (u₂ 1) := by
    change commAction W (a • u₁ 1 + b • u₂ 1) = _
    rw [commAction_add, commAction_smul, commAction_smul]
  simp only [distSaddlePhi_def, distLagrangian_def, smul_eq_mul]
  have hsum_f := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hfk k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_f
  simp_rw [hres1, hres2]
  rw [hcomm1, show (a • u₁ + b • u₂) 2 = a • u₁ 2 + b • u₂ 2 from rfl]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- Dual concavity of `distSaddlePhi` on any product of convex sets `YSet`, `TYSet`, `TZSet`. -/
theorem concaveOn_distSaddlePhi_dual {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ) {YSet : Set (DistDualSpace l P.m P.h)} (hY_cv : Convex ℝ YSet)
    {TYSet : Set (DistDualSpace l P.mShared P.hShared)} (hTY_cv : Convex ℝ TYSet)
    {TZSet : Set (SharedCopies P)} (hTZ_cv : Convex ℝ TZSet) (u : PrimalState P) :
    ConcaveOn ℝ (Optimization.productSet (dualBlocksGen P YSet TYSet TZSet))
      (fun v ↦ distSaddlePhi P W u v) := by
  have hS_cv : Convex ℝ (Optimization.productSet (dualBlocksGen P YSet TYSet TZSet)) :=
    Optimization.convex_productSet fun j ↦ by
      fin_cases j
      · exact hY_cv
      · exact hTY_cv
      · exact hTZ_cv
  refine ⟨hS_cv, fun v₁ _ v₂ _ a b _ _ hab ↦ ?_⟩
  have hcomm0 : commAction W ((a • v₁ + b • v₂) 0) =
      a • commAction W (v₁ 0) + b • commAction W (v₂ 0) := by
    change commAction W (a • v₁ 0 + b • v₂ 0) = _
    rw [commAction_add, commAction_smul, commAction_smul]
  simp only [distSaddlePhi_def, distLagrangian_def, smul_eq_mul]
  rw [hcomm0, show (a • v₁ + b • v₂) 2 = a • v₁ 2 + b • v₂ 2 from rfl]
  simp only [PiLp.add_apply, PiLp.smul_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hconst : ∑ k : Fin l, P.f k (u 0 k) (u 1 k) =
      (a + b) * ∑ k : Fin l, P.f k (u 0 k) (u 1 k) := by rw [hab, one_mul]
  exact le_of_eq (by linarith)

end SaddleOperator

section BlockProjectionAPI

theorem nonempty_algBlocks {l : ℕ} {P : DistributedProgram l}
    (hx : ∀ k i, P.xLo k i ≤ P.xHi k i) (htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i)
    (idx : Fin 3 ⊕ Fin 3) :
    (Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
      (algPrimalBlocks P) (algDualBlocks P) idx).Nonempty := by
  cases idx with
  | inl i => exact nonempty_algPrimalBlocks hx htx i
  | inr j => exact nonempty_algDualBlocks P j

theorem isClosed_algBlocks {l : ℕ} (P : DistributedProgram l) (idx : Fin 3 ⊕ Fin 3) :
    IsClosed (Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
      (algPrimalBlocks P) (algDualBlocks P) idx) := by
  cases idx with
  | inl i => exact isClosed_algPrimalBlocks P i
  | inr j => exact isClosed_algDualBlocks P j

theorem convex_algBlocks {l : ℕ} (P : DistributedProgram l) (idx : Fin 3 ⊕ Fin 3) :
    Convex ℝ (Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
      (algPrimalBlocks P) (algDualBlocks P) idx) := by
  cases idx with
  | inl i => exact convex_algPrimalBlocks P i
  | inr j => exact convex_algDualBlocks P j

theorem metricProj_algSaddleSet_apply {l : ℕ} {P : DistributedProgram l}
    (hx : ∀ k i, P.xLo k i ≤ P.xHi k i) (htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i)
    (q : SaddleState P) (idx : Fin 3 ⊕ Fin 3) :
    Optimization.metricProj (algSaddleSet P) q idx =
      Optimization.metricProj (Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
        (algPrimalBlocks P) (algDualBlocks P) idx) (q idx) := by
  rw [algSaddleSet_def]
  exact Optimization.metricProj_productSet (nonempty_algBlocks hx htx)
    (isClosed_algBlocks P) (convex_algBlocks P) q idx

@[simp, grind =] theorem distSaddleOp_inl_zero_apply {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (z : SaddleState P) (k : Fin l) :
    distSaddleOp P W gX gTx z (.inl 0) k =
      gX k (z (.inl 0) k) (z (.inl 1) k) + localAdjoint P k (z (.inr 0) k) := by rfl

@[simp, grind =] theorem distSaddleOp_inl_one_apply {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (z : SaddleState P) (k : Fin l) :
    distSaddleOp P W gX gTx z (.inl 1) k =
      gTx k (z (.inl 0) k) (z (.inl 1) k) + sharedAdjoint P (z (.inr 1) k) +
        commAction W (z (.inr 2)) k := by rfl

@[grind =] theorem distSaddleOp_inl_two_apply {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (z : SaddleState P) (k : Fin l) :
    distSaddleOp P W gX gTx z (.inl 2) k = commAction W (z (.inr 0)) k := by rfl

@[simp, grind =] theorem distSaddleOp_inr_zero_apply {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (z : SaddleState P) (k : Fin l) :
    distSaddleOp P W gX gTx z (.inr 0) k =
      -(localResidual P k (z (.inl 0) k) + commAction W (z (.inl 2)) k) := by rfl

@[simp, grind =] theorem distSaddleOp_inr_one_apply {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (z : SaddleState P) (k : Fin l) :
    distSaddleOp P W gX gTx z (.inr 1) k = -sharedResidual P (z (.inl 1) k) := by rfl

@[grind =] theorem distSaddleOp_inr_two_apply {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (z : SaddleState P) (k : Fin l) :
    distSaddleOp P W gX gTx z (.inr 2) k = -commAction W (z (.inl 1)) k := by rfl


end BlockProjectionAPI

@[simp] theorem distSaddleOp_inl_two {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (z : SaddleState P) :
    distSaddleOp P W gX gTx z (.inl 2) = commAction W (z (.inr 0)) := by rfl

@[simp] theorem distSaddleOp_inr_two {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (z : SaddleState P) :
    distSaddleOp P W gX gTx z (.inr 2) = -commAction W (z (.inl 1)) := by rfl

end Papers.arxiv_2203_16686
