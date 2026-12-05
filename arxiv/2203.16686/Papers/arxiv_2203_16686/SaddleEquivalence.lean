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

public import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
public import Papers.arxiv_2203_16686.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Distributed Saddle-Point Formulations, Polyhedral KKT, and Khamisov Comparison

Formalization of Section 4 (`4.1` and `4.2`) of D. Yarmoshik, A. Rogozin, O. O. Khamisov,
P. Dvurechensky, and A. Gasnikov, *Decentralized convex optimization under affine constraints
for power systems control* (`arXiv:2203.16686v1`).

## Main declarations

- **Dual cones and projections**: `dualCone`, `DistDualSpace`, `constDistDual`, `distDualCone`,
  `metricProj_dualCone`.
- **Centralized and distributed saddle objectives**: `localSaddleTerm` (`g^k`), `sepSaddleObj`
  (`G`), `centralPrimalSet`, `centralDualSet`, `centralLagrangian` (`eq:sf-sp`),
  `IsCentralSaddlePoint`, `distPrimalSet`, `distDualSet`, `distLagrangian` (`G_w`, `eq:sf-sp:d`),
  `IsDistSaddlePoint`, `distLagrangian_eq_primalObj_of_isDistSaddlePoint`.
- **Saddle-point and optimality equivalences**: `centralSaddlePoint_to_isCentralizedOpt`,
  `isCentralizedOpt_to_exists_centralSaddlePoint`, `isCentralizedOpt_iff_exists_centralSaddlePoint`,
  `distSaddlePoint_to_centralSaddlePoint`, `centralSaddlePoint_to_distSaddlePoint`, and
  `isCentralizedOpt_iff_exists_distSaddlePoint`.
- **Comparison with Khamisov's equality-only formulation**: `khamisovMatrix`,
  `khamisovLagrangian`, `khamisovMatrix_eq_submatrix_commMatrix`, `khamisovMatrix_mulVec_swap`,
  and `distSaddlePoint_eqOnly_iff_khamisovSaddlePoint`.

## Source correspondence

- Section 4.1 (`eq:sf-sp`, `eq:sf-sp:d`, definitions of `g^k`, `G`, `G_w`) and Section 4.2
  (`eq:zero`, `eq:g`, `eq:dp:mp`, `eq:rf-lg-uf`, `eq:sf-sp:d:m`) of
  `main.tex` (`arXiv:2203.16686v1`).

## Formalization Notes

In Section 4.2 (`main.tex:396-398`), the column permutation relating `\mW^m` and `\mW = W ⊗ I_m`
permutes the coordinates of the minimized auxiliary multiplier variable (`\by` in `eq:rf-lg-uf`
corresponding to `\bz` in `eq:sf-sp:d:m`).
-/

@[expose] public section

open Module InnerProductSpace
open scoped BigOperators InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2203_16686

/-! ### 1. Dual Cones, Metric Projections, and Centralized / Distributed Lagrangians -/

section SaddleFormulations

/-- Dual cone `ℝ^m × ℝ^h_+` inside `EuclideanSpace ℝ (Fin m ⊕ Fin h)`. -/
def dualCone (m h : ℕ) : Set (EuclideanSpace ℝ (Fin m ⊕ Fin h)) :=
  {y | ∀ j : Fin h, 0 ≤ y (Sum.inr j)}

theorem dualCone_def (m h : ℕ) :
    dualCone m h = {y : EuclideanSpace ℝ (Fin m ⊕ Fin h) | ∀ j : Fin h, 0 ≤ y (Sum.inr j)} := rfl

@[simp, grind =]
theorem mem_dualCone_iff {m h : ℕ} {y : EuclideanSpace ℝ (Fin m ⊕ Fin h)} :
    y ∈ dualCone m h ↔ ∀ j : Fin h, 0 ≤ y (Sum.inr j) := Iff.rfl

/-- Zero belongs to `dualCone m h`. -/
theorem zero_mem_dualCone (m h : ℕ) : (0 : EuclideanSpace ℝ (Fin m ⊕ Fin h)) ∈ dualCone m h :=
  fun _ ↦ le_rfl

/-- `dualCone m h` is closed under addition. -/
theorem add_mem_dualCone {m h : ℕ} {y₁ y₂ : EuclideanSpace ℝ (Fin m ⊕ Fin h)}
    (hy₁ : y₁ ∈ dualCone m h) (hy₂ : y₂ ∈ dualCone m h) : y₁ + y₂ ∈ dualCone m h :=
  fun j ↦ add_nonneg (hy₁ j) (hy₂ j)

/-- `dualCone m h` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_dualCone {m h : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {y : EuclideanSpace ℝ (Fin m ⊕ Fin h)} (hy : y ∈ dualCone m h) : c • y ∈ dualCone m h :=
  fun j ↦ mul_nonneg hc (hy j)

/-- `dualCone m h` is closed. -/
theorem isClosed_dualCone (m h : ℕ) : IsClosed (dualCone m h) := by
  rw [dualCone_def, Set.ofPred_forall]
  exact isClosed_iInter fun j ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ (Sum.inr j))

/-- `dualCone m h` is convex. -/
theorem convex_dualCone (m h : ℕ) : Convex ℝ (dualCone m h) :=
  fun _ hy₁ _ hy₂ _ _ ha hb _ ↦
    add_mem_dualCone (smul_mem_dualCone ha hy₁) (smul_mem_dualCone hb hy₂)

/-- Metric projection onto `dualCone m h` leaves equality multipliers untouched and clips
inequality multipliers at `0`. -/
theorem metricProj_dualCone (m h : ℕ) (y : EuclideanSpace ℝ (Fin m ⊕ Fin h)) :
    Optimization.metricProj (dualCone m h) y =
      WithLp.toLp 2 (Sum.elim (fun i ↦ y (Sum.inl i)) (fun j ↦ max 0 (y (Sum.inr j)))) := by
  symm
  rw [Optimization.eq_metricProj_iff ⟨0, zero_mem_dualCone m h⟩
    (isClosed_dualCone m h) (convex_dualCone m h)]
  refine ⟨fun j ↦ le_max_left 0 (y (Sum.inr j)), fun z hz ↦ ?_⟩
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Finset.sum_eq_zero (fun i _ ↦ by simp), zero_add]
  apply Finset.sum_nonpos; intro j _
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  change (z.ofLp (Sum.inr j) - max 0 (y (Sum.inr j))) *
    (y (Sum.inr j) - max 0 (y (Sum.inr j))) ≤ 0
  rcases le_total 0 (y (Sum.inr j)) with hy | hy
  · rw [max_eq_right hy, sub_self, mul_zero]
  · rw [max_eq_left hy]; nlinarith [hz j]

/-- Distributed dual space `∏_{k : Fin l} ℝ^{m + h}`. -/
abbrev DistDualSpace (l m h : ℕ) : Type :=
  PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ (Fin m ⊕ Fin h))

/-- Constant lift into `DistDualSpace l m h`. -/
def constDistDual (l : ℕ) {m h : ℕ} (y : EuclideanSpace ℝ (Fin m ⊕ Fin h)) : DistDualSpace l m h :=
  WithLp.toLp 2 (fun _ : Fin l ↦ y)

theorem constDistDual_def (l : ℕ) {m h : ℕ} (y : EuclideanSpace ℝ (Fin m ⊕ Fin h)) :
    constDistDual l y = WithLp.toLp 2 (fun _ : Fin l ↦ y) := rfl

@[simp, grind =]
theorem constDistDual_apply (l : ℕ) {m h : ℕ} (y : EuclideanSpace ℝ (Fin m ⊕ Fin h)) (k : Fin l) :
    constDistDual l y k = y := rfl

/-- Norm of `constDistDual l y` equals `√l * ‖y‖`. -/
theorem norm_constDistDual (l : ℕ) {m h : ℕ} (y : EuclideanSpace ℝ (Fin m ⊕ Fin h)) :
    ‖constDistDual l y‖ = Real.sqrt l * ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    PiLp.norm_sq_eq_of_L2]
  simp only [constDistDual_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg l)]

theorem commAction_constDistDual {l m h : ℕ} {G : SimpleGraph (Fin l)}
    {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W)
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin h)) : commAction W (constDistDual l y) = 0 :=
  commAction_const hW y

/-- Distributed dual cone `(dualCone m h)^l` inside `DistDualSpace l m h`. -/
def distDualCone (l m h : ℕ) : Set (DistDualSpace l m h) :=
  Optimization.productSet (fun _ : Fin l ↦ dualCone m h)

theorem distDualCone_def (l m h : ℕ) :
    distDualCone l m h = Optimization.productSet (fun _ : Fin l ↦ dualCone m h) := rfl

@[simp, grind =]
theorem mem_distDualCone_iff {l m h : ℕ} {by_ : DistDualSpace l m h} :
    by_ ∈ distDualCone l m h ↔ ∀ k, by_ k ∈ dualCone m h := Iff.rfl

theorem constDistDual_mem_distDualCone_iff {l m h : ℕ} [NeZero l]
    {y : EuclideanSpace ℝ (Fin m ⊕ Fin h)} :
    constDistDual l y ∈ distDualCone l m h ↔ y ∈ dualCone m h := by
  simp only [mem_distDualCone_iff, constDistDual_apply]; exact ⟨fun hy ↦ hy 0, fun hy _ ↦ hy⟩

/-- `distDualCone l m h` is closed. -/
theorem isClosed_distDualCone (l m h : ℕ) : IsClosed (distDualCone l m h) :=
  Optimization.isClosed_productSet fun _ ↦ isClosed_dualCone m h

/-- `distDualCone l m h` is convex. -/
theorem convex_distDualCone (l m h : ℕ) : Convex ℝ (distDualCone l m h) :=
  Optimization.convex_productSet fun _ ↦ convex_dualCone m h

/-- Local saddle-point summand `g^k(x^k, x̃^k, y^k, ỹ^k)` (`main.tex:297-303, 308`). -/
noncomputable def localSaddleTerm {l : ℕ} (P : DistributedProgram l) (k : Fin l)
    (x : EuclideanSpace ℝ (Fin (P.n k))) (tx : SharedSpace P)
    (y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h))
    (ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)) : ℝ :=
  P.f k x tx + ⟪y, localResidual P k x⟫_ℝ + ⟪ty, sharedResidual P tx⟫_ℝ

theorem localSaddleTerm_def {l : ℕ} (P : DistributedProgram l) (k : Fin l)
    (x : EuclideanSpace ℝ (Fin (P.n k))) (tx : SharedSpace P)
    (y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h))
    (ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)) :
    localSaddleTerm P k x tx y ty =
      P.f k x tx + ⟪y, localResidual P k x⟫_ℝ + ⟪ty, sharedResidual P tx⟫_ℝ := rfl

/-- Separable saddle-point function `G(x, x̃, y, ỹ) = ∑_k g^k(x^k, x̃^k, y^k, ỹ^k)`
(`main.tex:320`). -/
noncomputable def sepSaddleObj {l : ℕ} (P : DistributedProgram l)
    (bx : PrivateSpace P) (tbx : SharedCopies P)
    (by_ : DistDualSpace l P.m P.h) (tby : DistDualSpace l P.mShared P.hShared) : ℝ :=
  ∑ k : Fin l, localSaddleTerm P k (bx k) (tbx k) (by_ k) (tby k)

theorem sepSaddleObj_def {l : ℕ} (P : DistributedProgram l)
    (bx : PrivateSpace P) (tbx : SharedCopies P)
    (by_ : DistDualSpace l P.m P.h) (tby : DistDualSpace l P.mShared P.hShared) :
    sepSaddleObj P bx tbx by_ tby =
      ∑ k : Fin l, localSaddleTerm P k (bx k) (tbx k) (by_ k) (tby k) := rfl

/-- Centralized primal constraint domain `privateBoxSet P ×ˢ sharedBox P`. -/
def centralPrimalSet {l : ℕ} (P : DistributedProgram l) : Set (PrivateSpace P × SharedSpace P) :=
  privateBoxSet P ×ˢ sharedBox P

theorem centralPrimalSet_def {l : ℕ} (P : DistributedProgram l) :
    centralPrimalSet P = privateBoxSet P ×ˢ sharedBox P := rfl

@[simp, grind =]
theorem mem_centralPrimalSet_iff {l : ℕ} {P : DistributedProgram l}
    {p : PrivateSpace P × SharedSpace P} :
    p ∈ centralPrimalSet P ↔ p.1 ∈ privateBoxSet P ∧ p.2 ∈ sharedBox P := Iff.rfl

/-- Centralized dual constraint domain `dualCone P.m P.h ×ˢ dualCone P.mShared P.hShared`. -/
def centralDualSet {l : ℕ} (P : DistributedProgram l) :
    Set (EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h) ×
      EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)) :=
  dualCone P.m P.h ×ˢ dualCone P.mShared P.hShared

theorem centralDualSet_def {l : ℕ} (P : DistributedProgram l) :
    centralDualSet P = dualCone P.m P.h ×ˢ dualCone P.mShared P.hShared := rfl

@[simp, grind =]
theorem mem_centralDualSet_iff {l : ℕ} {P : DistributedProgram l}
    {d : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h) ×
      EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)} :
    d ∈ centralDualSet P ↔
      d.1 ∈ dualCone P.m P.h ∧ d.2 ∈ dualCone P.mShared P.hShared := Iff.rfl

/-- Centralized Lagrangian `L((x, x̃), (y, ỹ))` for `(eq:sf-sp)`. -/
noncomputable def centralLagrangian {l : ℕ} (P : DistributedProgram l)
    (primal : PrivateSpace P × SharedSpace P)
    (dual : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h) ×
      EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)) : ℝ :=
  primalObj P primal.1 primal.2 + ⟪dual.1, coupledResidual P primal.1⟫_ℝ +
    ⟪dual.2, sharedResidual P primal.2⟫_ℝ

theorem centralLagrangian_def {l : ℕ} (P : DistributedProgram l)
    (primal : PrivateSpace P × SharedSpace P)
    (dual : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h) ×
      EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)) :
    centralLagrangian P primal dual = primalObj P primal.1 primal.2 +
      ⟪dual.1, coupledResidual P primal.1⟫_ℝ + ⟪dual.2, sharedResidual P primal.2⟫_ℝ := rfl

/-- Centralized saddle-point predicate on `centralPrimalSet × centralDualSet`. -/
def IsCentralSaddlePoint {l : ℕ} (P : DistributedProgram l)
    (bx : PrivateSpace P) (tx : SharedSpace P) (y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h))
    (ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)) : Prop :=
  (bx, tx) ∈ centralPrimalSet P ∧ (y, ty) ∈ centralDualSet P ∧
    IsSaddlePointOn (centralPrimalSet P) (centralDualSet P) (centralLagrangian P) (bx, tx) (y, ty)

theorem isCentralSaddlePoint_def {l : ℕ} (P : DistributedProgram l)
    (bx : PrivateSpace P) (tx : SharedSpace P) (y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h))
    (ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)) :
    IsCentralSaddlePoint P bx tx y ty ↔
      (bx, tx) ∈ centralPrimalSet P ∧ (y, ty) ∈ centralDualSet P ∧
        IsSaddlePointOn (centralPrimalSet P) (centralDualSet P)
          (centralLagrangian P) (bx, tx) (y, ty) := Iff.rfl

/-- Distributed primal domain `privateBoxSet P ×ˢ sharedCopiesBox P ×ˢ Set.univ`. -/
def distPrimalSet {l : ℕ} (P : DistributedProgram l) :
    Set (PrivateSpace P × SharedCopies P × DistDualSpace l P.m P.h) :=
  privateBoxSet P ×ˢ sharedCopiesBox P ×ˢ Set.univ

theorem distPrimalSet_def {l : ℕ} (P : DistributedProgram l) :
    distPrimalSet P = privateBoxSet P ×ˢ sharedCopiesBox P ×ˢ Set.univ := rfl

@[simp, grind =]
theorem mem_distPrimalSet_iff {l : ℕ} {P : DistributedProgram l}
    {p : PrivateSpace P × SharedCopies P × DistDualSpace l P.m P.h} :
    p ∈ distPrimalSet P ↔
      p.1 ∈ privateBoxSet P ∧ p.2.1 ∈ sharedCopiesBox P ∧ p.2.2 ∈ Set.univ := Iff.rfl

/-- Distributed dual domain `distDualCone ×ˢ distDualCone ×ˢ Set.univ`. -/
def distDualSet {l : ℕ} (P : DistributedProgram l) :
    Set (DistDualSpace l P.m P.h × DistDualSpace l P.mShared P.hShared × SharedCopies P) :=
  distDualCone l P.m P.h ×ˢ distDualCone l P.mShared P.hShared ×ˢ Set.univ

theorem distDualSet_def {l : ℕ} (P : DistributedProgram l) :
    distDualSet P = distDualCone l P.m P.h ×ˢ distDualCone l P.mShared P.hShared ×ˢ Set.univ := rfl

@[simp, grind =]
theorem mem_distDualSet_iff {l : ℕ} {P : DistributedProgram l}
    {d : DistDualSpace l P.m P.h × DistDualSpace l P.mShared P.hShared × SharedCopies P} :
    d ∈ distDualSet P ↔ d.1 ∈ distDualCone l P.m P.h ∧
      d.2.1 ∈ distDualCone l P.mShared P.hShared ∧ d.2.2 ∈ Set.univ := Iff.rfl

/-- Distributed saddle-point Lagrangian `G_w((x, x̃, z), (y, ỹ, z̃))` (`eq:sf-sp:d`). -/
noncomputable def distLagrangian {l : ℕ} (P : DistributedProgram l) (W : Matrix (Fin l) (Fin l) ℝ)
    (primal : PrivateSpace P × SharedCopies P × DistDualSpace l P.m P.h)
    (dual : DistDualSpace l P.m P.h × DistDualSpace l P.mShared P.hShared × SharedCopies P) : ℝ :=
  sepSaddleObj P primal.1 primal.2.1 dual.1 dual.2.1 +
    ⟪primal.2.2, commAction W dual.1⟫_ℝ + ⟪dual.2.2, commAction W primal.2.1⟫_ℝ

theorem distLagrangian_def {l : ℕ} (P : DistributedProgram l) (W : Matrix (Fin l) (Fin l) ℝ)
    (primal : PrivateSpace P × SharedCopies P × DistDualSpace l P.m P.h)
    (dual : DistDualSpace l P.m P.h × DistDualSpace l P.mShared P.hShared × SharedCopies P) :
    distLagrangian P W primal dual =
      ∑ k : Fin l, (P.f k (primal.1 k) (primal.2.1 k) +
        ⟪dual.1 k, localResidual P k (primal.1 k)⟫_ℝ +
        ⟪dual.2.1 k, sharedResidual P (primal.2.1 k)⟫_ℝ) +
      ⟪primal.2.2, commAction W dual.1⟫_ℝ + ⟪dual.2.2, commAction W primal.2.1⟫_ℝ := rfl

/-- Decomposition `G_w = G + zᵀ W y + z̃ᵀ W̃ x̃` (`main.tex:324-326`). -/
theorem distLagrangian_eq_sepSaddleObj_add {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (primal : PrivateSpace P × SharedCopies P × DistDualSpace l P.m P.h)
    (dual : DistDualSpace l P.m P.h × DistDualSpace l P.mShared P.hShared × SharedCopies P) :
    distLagrangian P W primal dual =
      sepSaddleObj P primal.1 primal.2.1 dual.1 dual.2.1 +
        ⟪primal.2.2, commAction W dual.1⟫_ℝ + ⟪dual.2.2, commAction W primal.2.1⟫_ℝ := rfl

/-- At zero dual/consensus multipliers, `distLagrangian` evaluates to `distPrimalObj`. -/
@[simp]
theorem distLagrangian_zero_dual {l : ℕ} (P : DistributedProgram l) (W : Matrix (Fin l) (Fin l) ℝ)
    (bx : PrivateSpace P) (tbx : SharedCopies P) (bz : DistDualSpace l P.m P.h) :
    distLagrangian P W (bx, tbx, bz) (0, 0, 0) = distPrimalObj P bx tbx := by
  simp [distLagrangian_def, distPrimalObj_def]

/-- Distributed saddle-point predicate for `distLagrangian` (`eq:sf-sp:d`). -/
def IsDistSaddlePoint {l : ℕ} (P : DistributedProgram l) (W : Matrix (Fin l) (Fin l) ℝ)
    (bx : PrivateSpace P) (tbx : SharedCopies P) (bz : DistDualSpace l P.m P.h)
    (by_ : DistDualSpace l P.m P.h) (tby : DistDualSpace l P.mShared P.hShared)
    (tbz : SharedCopies P) : Prop :=
  (bx, tbx, bz) ∈ distPrimalSet P ∧ (by_, tby, tbz) ∈ distDualSet P ∧
    IsSaddlePointOn (distPrimalSet P) (distDualSet P)
      (distLagrangian P W) (bx, tbx, bz) (by_, tby, tbz)

theorem isDistSaddlePoint_def {l : ℕ} (P : DistributedProgram l) (W : Matrix (Fin l) (Fin l) ℝ)
    (bx : PrivateSpace P) (tbx : SharedCopies P) (bz : DistDualSpace l P.m P.h)
    (by_ : DistDualSpace l P.m P.h) (tby : DistDualSpace l P.mShared P.hShared)
    (tbz : SharedCopies P) :
    IsDistSaddlePoint P W bx tbx bz by_ tby tbz ↔
      (bx, tbx, bz) ∈ distPrimalSet P ∧ (by_, tby, tbz) ∈ distDualSet P ∧
        IsSaddlePointOn (distPrimalSet P) (distDualSet P)
          (distLagrangian P W) (bx, tbx, bz) (by_, tby, tbz) := Iff.rfl

/-- Cone-feasible inner-product sign lemma: for `y ∈ dualCone m h` and feasible residual `r`,
`⟪y, r⟫ ≤ 0`. -/
theorem dualCone_inner_nonpos_of_feasible {m h : ℕ}
    {y r : EuclideanSpace ℝ (Fin m ⊕ Fin h)} (hy : y ∈ dualCone m h)
    (hr_eq : ∀ i, r (Sum.inl i) = 0) (hr_ineq : ∀ j, r (Sum.inr j) ≤ 0) : ⟪y, r⟫_ℝ ≤ 0 := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [RCLike.inner_apply, conj_trivial, hr_eq, zero_mul, Finset.sum_const_zero, zero_add]
  exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hr_ineq j) (hy j)

private lemma eq_zero_and_ineq_nonpos_of_cone_max {m h : ℕ}
    {y r : EuclideanSpace ℝ (Fin m ⊕ Fin h)} (hy : y ∈ dualCone m h)
    (hmax : ∀ y' ∈ dualCone m h, ⟪y', r⟫_ℝ ≤ ⟪y, r⟫_ℝ) :
    (∀ i, r (Sum.inl i) = 0) ∧ (∀ j, r (Sum.inr j) ≤ 0) ∧ ⟪y, r⟫_ℝ = 0 := by
  have h0 : 0 ≤ ⟪y, r⟫_ℝ := by simpa using hmax 0 (zero_mem_dualCone m h)
  have h2 : 2 * ⟪y, r⟫_ℝ ≤ ⟪y, r⟫_ℝ := by
    have := hmax ((2 : ℝ) • y) (smul_mem_dualCone (by norm_num) hy)
    rwa [real_inner_smul_left] at this
  have hyr : ⟪y, r⟫_ℝ = 0 := by linarith
  have heq : ∀ i, r (Sum.inl i) = 0 := fun i ↦ by
    have hpos (t : ℝ) : ⟪y + t • EuclideanSpace.single (Sum.inl i) 1, r⟫_ℝ ≤ ⟪y, r⟫_ℝ :=
      hmax _ fun j ↦ by simpa [EuclideanSpace.single, PiLp.single_apply] using hy j
    have h1 := hpos 1; have hneg := hpos (-1)
    rw [inner_add_left, one_smul, EuclideanSpace.inner_single_left] at h1
    rw [inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left] at hneg
    simp only [conj_trivial, one_mul] at h1 hneg; linarith
  have hineq : ∀ j, r (Sum.inr j) ≤ 0 := fun j ↦ by
    have hmem : y + EuclideanSpace.single (Sum.inr j) (1 : ℝ) ∈ dualCone m h := fun j' ↦ by
      simp only [PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply, Sum.inr.injEq]
      split_ifs <;> linarith [hy j']
    have := hmax _ hmem; rw [inner_add_left, EuclideanSpace.inner_single_left] at this
    simp only [conj_trivial, one_mul] at this; linarith
  exact ⟨heq, hineq, hyr⟩

/-- At any centralized saddle point `(bx, tx, y, ty)`, complementary slackness gives
`centralLagrangian P (bx, tx) (y, ty) = primalObj P bx tx`. -/
theorem centralLagrangian_eq_primalObj_of_isCentralSaddlePoint {l : ℕ} {P : DistributedProgram l}
    {bx : PrivateSpace P} {tx : SharedSpace P}
    {y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)}
    {ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)}
    (hsp : IsCentralSaddlePoint P bx tx y ty) :
    centralLagrangian P (bx, tx) (y, ty) = primalObj P bx tx := by
  obtain ⟨hprim, hdual, hsaddle⟩ := hsp
  obtain ⟨-, -, hyr⟩ := eq_zero_and_ineq_nonpos_of_cone_max hdual.1 fun y' hy' ↦ by
    have h := hsaddle (bx, tx) hprim (y', ty) ⟨hy', hdual.2⟩
    simp only [centralLagrangian_def] at h; linarith
  obtain ⟨-, -, htyr⟩ := eq_zero_and_ineq_nonpos_of_cone_max hdual.2 fun ty' hty' ↦ by
    have h := hsaddle (bx, tx) hprim (y, ty') ⟨hdual.1, hty'⟩
    simp only [centralLagrangian_def] at h; linarith
  simp [centralLagrangian_def, hyr, htyr]

/-- Any centralized saddle point `(bx, tx, y, ty)` of `centralLagrangian` yields a centralized
optimal solution `(bx, tx)` of `(eq:cpc:p)`. -/
theorem centralSaddlePoint_to_isCentralizedOpt {l : ℕ} {P : DistributedProgram l}
    {bx : PrivateSpace P} {tx : SharedSpace P}
    {y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)}
    {ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)}
    (hsp : IsCentralSaddlePoint P bx tx y ty) : IsCentralizedOpt P bx tx := by
  obtain ⟨hprim, hdual, hsaddle⟩ := hsp
  have hmax1 : ∀ y' ∈ dualCone P.m P.h,
      ⟪y', coupledResidual P bx⟫_ℝ ≤ ⟪y, coupledResidual P bx⟫_ℝ := fun y' hy' ↦ by
    have h := hsaddle (bx, tx) hprim (y', ty) ⟨hy', hdual.2⟩
    simp only [centralLagrangian_def] at h; linarith
  have hmax2 : ∀ ty' ∈ dualCone P.mShared P.hShared,
      ⟪ty', sharedResidual P tx⟫_ℝ ≤ ⟪ty, sharedResidual P tx⟫_ℝ := fun ty' hty' ↦ by
    have h := hsaddle (bx, tx) hprim (y, ty') ⟨hdual.1, hty'⟩
    simp only [centralLagrangian_def] at h; linarith
  obtain ⟨heq, hineq, hyr⟩ := eq_zero_and_ineq_nonpos_of_cone_max hdual.1 hmax1
  obtain ⟨hseq, hsineq, htyr⟩ := eq_zero_and_ineq_nonpos_of_cone_max hdual.2 hmax2
  have hfeas : IsCentralizedFeasible P bx tx :=
    ⟨hprim.1, hprim.2, funext fun i ↦ by simpa using heq i,
      fun j ↦ by simpa using hineq j, funext fun i ↦ by simpa using hseq i,
      fun j ↦ by simpa using hsineq j⟩
  refine ⟨hfeas, fun bx' tx' hfeas' ↦ ?_⟩
  have hmin := hsaddle (bx', tx') ⟨hfeas'.1, hfeas'.2.1⟩ (y, ty) hdual
  simp only [centralLagrangian_def] at hmin
  have h1 : ⟪y, coupledResidual P bx'⟫_ℝ ≤ 0 := dualCone_inner_nonpos_of_feasible hdual.1
    (fun i ↦ by rw [coupledResidual_inl, hfeas'.2.2.1]; rfl)
    (fun j ↦ by rw [coupledResidual_inr]; exact hfeas'.2.2.2.1 j)
  have h2 : ⟪ty, sharedResidual P tx'⟫_ℝ ≤ 0 := dualCone_inner_nonpos_of_feasible hdual.2
    (fun i ↦ by rw [sharedResidual_inl, hfeas'.2.2.2.2.1]; rfl)
    (fun j ↦ by rw [sharedResidual_inr]; exact hfeas'.2.2.2.2.2 j)
  linarith

private lemma hasGradientAt_sum {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {s : Finset ι} {f : ι → E → ℝ} {g : ι → E} {x : E}
    (h : ∀ i ∈ s, HasGradientAt (f i) (g i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, g i) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  convert HasFDerivAt.sum fun i hi ↦ (h i hi).hasFDerivAt
  simp [Finset.sum_apply]

private lemma isConvexPolyhedron_centralPrimal {l : ℕ} (P : DistributedProgram l) :
    TauCeti.IsConvexPolyhedron
      {z : WithLp 2 (PrivateSpace P × SharedSpace P) |
        WithLp.fst z ∈ privateBoxSet P ∧ WithLp.snd z ∈ sharedBox P} := by
  let E := WithLp 2 (PrivateSpace P × SharedSpace P)
  let coordL : ((Σ k : Fin l, Fin (P.n k)) ⊕ Fin P.nShared) → E →ₗ[ℝ] ℝ := fun idx ↦
    match idx with
    | .inl ⟨k, i⟩ => ⟨⟨fun z ↦ WithLp.fst z k i, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    | .inr j => ⟨⟨fun z ↦ WithLp.snd z j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let coord : ((Σ k : Fin l, Fin (P.n k)) ⊕ Fin P.nShared) → E →L[ℝ] ℝ := fun idx ↦
    ⟨coordL idx, (coordL idx).continuous_of_finiteDimensional⟩
  let gBox : (((Σ k : Fin l, Fin (P.n k)) ⊕ Fin P.nShared) × Bool) → (E →ᴬ[ℝ] ℝ) :=
    fun ⟨idx, hi⟩ ↦
      let bnd : ℝ := match idx with
        | .inl ⟨k, i⟩ => if hi then P.xHi k i else -P.xLo k i
        | .inr j => if hi then P.xTildeHi j else -P.xTildeLo j
      (if hi then coord idx else -coord idx).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ E (-bnd)
  have hset : {z : E | WithLp.fst z ∈ privateBoxSet P ∧ WithLp.snd z ∈ sharedBox P} =
      {z : E | ∀ idx, gBox idx z ≤ 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_privateBoxSet_iff, mem_privateBox_iff, mem_sharedBox_iff]
    have hg_eval (idx : (Σ k : Fin l, Fin (P.n k)) ⊕ Fin P.nShared) (hi : Bool) :
        gBox (idx, hi) z = (if hi then coordL idx z else -coordL idx z) -
          (match idx with
            | .inl ⟨k, i⟩ => if hi then P.xHi k i else -P.xLo k i
            | .inr j => if hi then P.xTildeHi j else -P.xTildeLo j) := by
      cases hi <;> simp [gBox, coord, sub_eq_add_neg]
    constructor
    · rintro ⟨h1, h2⟩ ⟨(⟨k, i⟩ | j), hi⟩ <;> simp only [hg_eval] <;> cases hi
      · change -(WithLp.fst z k i) - (-P.xLo k i) ≤ 0; linarith [(h1 k i).1]
      · change WithLp.fst z k i - P.xHi k i ≤ 0; linarith [(h1 k i).2]
      · change -(WithLp.snd z j) - (-P.xTildeLo j) ≤ 0; linarith [(h2 j).1]
      · change WithLp.snd z j - P.xTildeHi j ≤ 0; linarith [(h2 j).2]
    · intro h; refine ⟨fun k i ↦ ⟨?_, ?_⟩, fun j ↦ ⟨?_, ?_⟩⟩
      · have := h (Sum.inl ⟨k, i⟩, false); simp only [hg_eval] at this
        change -(WithLp.fst z k i) - (-P.xLo k i) ≤ 0 at this; linarith
      · have := h (Sum.inl ⟨k, i⟩, true); simp only [hg_eval] at this
        change WithLp.fst z k i - P.xHi k i ≤ 0 at this; linarith
      · have := h (Sum.inr j, false); simp only [hg_eval] at this
        change -(WithLp.snd z j) - (-P.xTildeLo j) ≤ 0 at this; linarith
      · have := h (Sum.inr j, true); simp only [hg_eval] at this
        change WithLp.snd z j - P.xTildeHi j ≤ 0 at this; linarith
  rw [hset]; exact TauCeti.isConvexPolyhedron_setOf_forall gBox

private lemma inner_privateMatrix_eq {l d : ℕ} {P : DistributedProgram l}
    (M : ∀ k : Fin l, Matrix (Fin d) (Fin (P.n k)) ℝ) (i : Fin d)
    (z : WithLp 2 (PrivateSpace P × SharedSpace P)) :
    ⟪WithLp.toLp 2 (WithLp.toLp 2 (fun k ↦ WithLp.toLp 2 fun j ↦ M k i j), (0 : SharedSpace P)),
      z⟫_ℝ = ∑ k : Fin l, (M k *ᵥ (WithLp.fst z k).ofLp) i := by
  rw [WithLp.prod_inner_apply, inner_zero_left, add_zero, PiLp.inner_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma inner_sharedMatrix_eq {l d : ℕ} {P : DistributedProgram l}
    (M : Matrix (Fin d) (Fin P.nShared) ℝ) (i : Fin d)
    (z : WithLp 2 (PrivateSpace P × SharedSpace P)) :
    ⟪WithLp.toLp 2 ((0 : PrivateSpace P), WithLp.toLp 2 fun j ↦ M i j), z⟫_ℝ =
      (M *ᵥ (WithLp.snd z).ofLp) i := by
  rw [WithLp.prod_inner_apply, inner_zero_left, zero_add, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma inner_sum_sub_split {m h : ℕ} (y r' r : EuclideanSpace ℝ (Fin m ⊕ Fin h)) :
    ⟪y, r'⟫_ℝ - ⟪y, r⟫_ℝ =
      ∑ i : Fin m, y (Sum.inl i) * (r' (Sum.inl i) - r (Sum.inl i)) +
      ∑ j : Fin h, y (Sum.inr j) * (r' (Sum.inr j) - r (Sum.inr j)) := by
  rw [← inner_sub_right, PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- KKT necessity under Assumption 1 (`HasSmoothConvexObj`): any centralized optimal solution
`(bx, tx)` of `(eq:cpc:p)` admits dual multipliers `(y, ty) ∈ dualCone ×ˢ dualCone` forming a
centralized saddle point of `centralLagrangian`. -/
theorem isCentralizedOpt_to_exists_centralSaddlePoint {l : ℕ} {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L)
    {bx : PrivateSpace P} {tx : SharedSpace P} (hopt : IsCentralizedOpt P bx tx) :
    ∃ (y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h))
      (ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)),
      IsCentralSaddlePoint P bx tx y ty := by
  let E := WithLp 2 (PrivateSpace P × SharedSpace P)
  let X : Set E := {z | WithLp.fst z ∈ privateBoxSet P ∧ WithLp.snd z ∈ sharedBox P}
  have hX : TauCeti.IsConvexPolyhedron X := isConvexPolyhedron_centralPrimal P
  let cEq : Fin P.m → E := fun i ↦
    WithLp.toLp 2 (WithLp.toLp 2 fun k ↦ WithLp.toLp 2 fun j ↦ P.A k i j, 0)
  let cIneq : Fin P.h → E := fun i ↦
    WithLp.toLp 2 (WithLp.toLp 2 fun k ↦ WithLp.toLp 2 fun j ↦ P.C k i j, 0)
  let cSeq : Fin P.mShared → E := fun i ↦ WithLp.toLp 2 (0, WithLp.toLp 2 fun j ↦ P.ATilde i j)
  let cSineq : Fin P.hShared → E := fun i ↦ WithLp.toLp 2 (0, WithLp.toLp 2 fun j ↦ P.CTilde i j)
  let ιCon := ((Fin P.m ⊕ Fin P.m) ⊕ Fin P.h) ⊕ ((Fin P.mShared ⊕ Fin P.mShared) ⊕ Fin P.hShared)
  let c : ιCon → E := Sum.elim (Sum.elim (Sum.elim cEq (fun i ↦ -cEq i)) cIneq)
    (Sum.elim (Sum.elim cSeq (fun i ↦ -cSeq i)) cSineq)
  let d : ιCon → ℝ := Sum.elim
    (Sum.elim (Sum.elim (fun i ↦ ∑ k, P.b k i) (fun i ↦ -∑ k, P.b k i)) (fun i ↦ ∑ k, P.d k i))
    (Sum.elim (Sum.elim P.bTilde (fun i ↦ -P.bTilde i)) P.dTilde)
  have hcEq (i : Fin P.m) (z : E) : ⟪cEq i, z⟫_ℝ - ∑ k, P.b k i =
      coupledEqResidual P (WithLp.fst z) i := by
    rw [inner_privateMatrix_eq P.A i z, coupledEqResidual_def, Finset.sum_apply,
      ← Finset.sum_sub_distrib]; rfl
  have hcIneq (i : Fin P.h) (z : E) : ⟪cIneq i, z⟫_ℝ - ∑ k, P.d k i =
      coupledIneqResidual P (WithLp.fst z) i := by
    rw [inner_privateMatrix_eq P.C i z, coupledIneqResidual_def, Finset.sum_apply,
      ← Finset.sum_sub_distrib]; rfl
  have hcSeq (i : Fin P.mShared) (z : E) : ⟪cSeq i, z⟫_ℝ - P.bTilde i =
      sharedEqResidual P (WithLp.snd z) i := by
    rw [inner_sharedMatrix_eq P.ATilde i z]; rfl
  have hcSineq (i : Fin P.hShared) (z : E) : ⟪cSineq i, z⟫_ℝ - P.dTilde i =
      sharedIneqResidual P (WithLp.snd z) i := by
    rw [inner_sharedMatrix_eq P.CTilde i z]; rfl
  have hfeas_iff (z : E) : z ∈ X ∩ {w | ∀ idx : ιCon, ⟪c idx, w⟫_ℝ ≤ d idx} ↔
      IsCentralizedFeasible P (WithLp.fst z) (WithLp.snd z) := by
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, X, ιCon, Sum.forall, c, d, Sum.elim_inl,
      Sum.elim_inr, inner_neg_left, neg_le_neg_iff]
    rw [isCentralizedFeasible_def]; constructor
    · rintro ⟨⟨h1, h2⟩, ⟨⟨he1, he2⟩, hi⟩, ⟨⟨hse1, hse2⟩, hsi⟩⟩
      refine ⟨h1, h2, funext fun i ↦ ?_, fun j ↦ ?_, funext fun i ↦ ?_, fun j ↦ ?_⟩
      · exact le_antisymm (sub_nonpos.mpr (he1 i) |> (hcEq i z ▸ ·))
          (sub_nonneg.mpr (he2 i) |> (hcEq i z ▸ ·))
      · exact (hcIneq j z).symm ▸ sub_nonpos.mpr (hi j)
      · exact le_antisymm (sub_nonpos.mpr (hse1 i) |> (hcSeq i z ▸ ·))
          (sub_nonneg.mpr (hse2 i) |> (hcSeq i z ▸ ·))
      · exact (hcSineq j z).symm ▸ sub_nonpos.mpr (hsi j)
    · rintro ⟨h1, h2, heq, hineq, hseq, hsineq⟩
      refine ⟨⟨h1, h2⟩, ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun j ↦ ?_⟩,
          ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun j ↦ ?_⟩⟩
      · exact sub_nonpos.mp ((hcEq i z).symm ▸ (congr_fun heq i).le)
      · exact sub_nonneg.mp ((hcEq i z).symm ▸ (congr_fun heq i).ge)
      · exact sub_nonpos.mp ((hcIneq j z).symm ▸ hineq j)
      · exact sub_nonpos.mp ((hcSeq i z).symm ▸ (congr_fun hseq i).le)
      · exact sub_nonneg.mp ((hcSeq i z).symm ▸ (congr_fun hseq i).ge)
      · exact sub_nonpos.mp ((hcSineq j z).symm ▸ hsineq j)
  let z₀ : E := WithLp.toLp 2 (bx, tx)
  have hz₀ : z₀ ∈ X ∩ {w | ∀ idx : ιCon, ⟪c idx, w⟫_ℝ ≤ d idx} := (hfeas_iff z₀).mpr hopt.1
  let F : E → ℝ := fun z ↦ primalObj P (WithLp.fst z) (WithLp.snd z)
  have hmin : IsLocalMinOn F (X ∩ {w | ∀ idx : ιCon, ⟪c idx, w⟫_ℝ ≤ d idx}) z₀ :=
    eventually_nhdsWithin_of_forall fun w hw ↦ hopt.2 (WithLp.fst w) (WithLp.snd w)
      ((hfeas_iff w).mp hw)
  let g : E := WithLp.toLp 2 (WithLp.toLp 2 (fun k ↦ gX k (bx k) tx), ∑ k, gTx k (bx k) tx)
  have hgrad_fk (k : Fin l) : HasGradientAt (fun z : E ↦ P.f k (WithLp.fst z k) (WithLp.snd z))
      (WithLp.toLp 2 (WithLp.toLp 2 (fun j ↦ if hj : j = k then hj ▸ gX k (bx k) tx else 0),
        gTx k (bx k) tx)) z₀ := by
    let πkL : E →ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) :=
      ⟨⟨fun z ↦ WithLp.toLp 2 (WithLp.fst z k, WithLp.snd z),
        fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl rfl)⟩,
        fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl rfl)⟩
    let πk : E →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) :=
      ⟨πkL, πkL.continuous_of_finiteDimensional⟩
    have hcomp := (hObj.hasGradientAt k (bx k) tx).hasFDerivAt.comp z₀ πk.hasFDerivAt
    have hderiv : InnerProductSpace.toDual ℝ E
        (WithLp.toLp 2 (WithLp.toLp 2 (fun j ↦ if hj : j = k then hj ▸ gX k (bx k) tx else 0),
          gTx k (bx k) tx)) =
        (InnerProductSpace.toDual ℝ _
          (WithLp.toLp 2 (gX k (bx k) tx, gTx k (bx k) tx))).comp πk := by
      ext v
      change ⟪WithLp.toLp 2 (WithLp.toLp 2 (fun j ↦ if hj : j = k then hj ▸ gX k (bx k) tx else 0),
          gTx k (bx k) tx), v⟫_ℝ =
        ⟪WithLp.toLp 2 (gX k (bx k) tx, gTx k (bx k) tx),
          WithLp.toLp 2 (WithLp.fst v k, WithLp.snd v)⟫_ℝ
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, PiLp.inner_apply,
        Finset.sum_eq_single k
          (fun j _ hj ↦ by
            change ⟪if h : j = k then h ▸ gX k (bx k) tx else 0, WithLp.fst v j⟫_ℝ = 0
            simp only [hj, ↓reduceDIte, inner_zero_left])
          (by simp)]
      change ⟪if h : k = k then h ▸ gX k (bx k) tx else 0, WithLp.fst v k⟫_ℝ +
        ⟪gTx k (bx k) tx, WithLp.snd v⟫_ℝ =
        ⟪gX k (bx k) tx, WithLp.fst v k⟫_ℝ + ⟪gTx k (bx k) tx, WithLp.snd v⟫_ℝ
      simp only [↓reduceDIte]
    rw [hasGradientAt_iff_hasFDerivAt, hderiv]; exact hcomp
  have hgrad : HasGradientAt F g z₀ := by
    have hsum := hasGradientAt_sum fun k (_ : k ∈ Finset.univ) ↦ hgrad_fk k
    have hF_eq : (fun y : E ↦ ∑ k : Fin l, P.f k (WithLp.fst y k) (WithLp.snd y)) = F :=
      funext fun y ↦ (primalObj_def P (WithLp.fst y) (WithLp.snd y)).symm
    have hg_eq : ∑ k : Fin l, WithLp.toLp 2
        (WithLp.toLp 2 (fun j ↦ if hj : j = k then hj ▸ gX k (bx k) tx else 0),
          gTx k (bx k) tx) = g := by
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · change (AddMonoidHom.fst (PrivateSpace P) (SharedSpace P))
            (WithLp.ofLp (∑ k : Fin l, WithLp.toLp 2
              (WithLp.toLp 2 (fun j ↦ if hj : j = k then hj ▸ gX k (bx k) tx else 0),
                gTx k (bx k) tx))) = _
        rw [WithLp.ofLp_sum, map_sum]; ext k i
        rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
          Finset.sum_eq_single k
            (fun j _ hj ↦ by
              change (if h : k = j then h ▸ gX j (bx j) tx else 0) i = 0
              simp only [hj.symm, ↓reduceDIte, PiLp.zero_apply])
            (by simp)]
        change (if h : k = k then h ▸ gX k (bx k) tx else 0) i = gX k (bx k) tx i
        simp only [↓reduceDIte]
      · change (AddMonoidHom.snd (PrivateSpace P) (SharedSpace P))
            (WithLp.ofLp (∑ k : Fin l, WithLp.toLp 2
              (WithLp.toLp 2 (fun j ↦ if hj : j = k then hj ▸ gX k (bx k) tx else 0),
                gTx k (bx k) tx))) = _
        rw [WithLp.ofLp_sum, map_sum]; rfl
    rw [hF_eq, hg_eq] at hsum; exact hsum
  obtain ⟨μ, hnonneg, hcomp, hvi, -⟩ :=
    VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron hX c d hz₀ hmin hgrad
  let y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h) := WithLp.toLp 2 <| Sum.elim
    (fun i ↦ μ (.inl (.inl (.inl i))) - μ (.inl (.inl (.inr i)))) (fun i ↦ μ (.inl (.inr i)))
  let ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared) := WithLp.toLp 2 <| Sum.elim
    (fun i ↦ μ (.inr (.inl (.inl i))) - μ (.inr (.inl (.inr i)))) (fun i ↦ μ (.inr (.inr i)))
  obtain ⟨hbx_mem, htx_mem, hceq, hcineq, hseq, hsineq⟩ := hopt.1
  have hcompl_y : ⟪y, coupledResidual P bx⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type]
    simp only [RCLike.inner_apply, conj_trivial, coupledResidual_inl, coupledResidual_inr,
      congr_fun hceq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have hj := hcomp (.inl (.inr j))
      simp only [c, d, Sum.elim_inl, Sum.elim_inr, hcIneq j z₀] at hj
      change μ (.inl (.inr j)) * coupledIneqResidual P bx j = 0 at hj
      simpa [y, mul_comm] using hj
  have hcompl_ty : ⟪ty, sharedResidual P tx⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type]
    simp only [RCLike.inner_apply, conj_trivial, sharedResidual_inl, sharedResidual_inr,
      congr_fun hseq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have hj := hcomp (.inr (.inr j))
      simp only [c, d, Sum.elim_inr, hcSineq j z₀] at hj
      change μ (.inr (.inr j)) * sharedIneqResidual P tx j = 0 at hj
      simpa [ty, mul_comm] using hj
  refine ⟨y, ty, ⟨hbx_mem, htx_mem⟩, ⟨fun j ↦ hnonneg _, fun j ↦ hnonneg _⟩,
      fun ⟨bx', tx'⟩ ⟨hbx', htx'⟩ ⟨y', ty'⟩ ⟨hy', hty'⟩ ↦ ?_⟩
  have hmax_side : centralLagrangian P (bx, tx) (y', ty') ≤
      centralLagrangian P (bx, tx) (y, ty) := by
    simp only [centralLagrangian_def, hcompl_y, hcompl_ty, add_zero]
    have h1 := dualCone_inner_nonpos_of_feasible hy'
      (fun i ↦ by rw [coupledResidual_inl, hceq]; rfl)
      (fun j ↦ by rw [coupledResidual_inr]; exact hcineq j)
    have h2 := dualCone_inner_nonpos_of_feasible hty'
      (fun i ↦ by rw [sharedResidual_inl, hseq]; rfl)
      (fun j ↦ by rw [sharedResidual_inr]; exact hsineq j)
    linarith
  have hmin_side : centralLagrangian P (bx, tx) (y, ty) ≤
      centralLagrangian P (bx', tx') (y, ty) := by
    let w : E := WithLp.toLp 2 (bx', tx')
    have hvi' := hvi w ⟨hbx', htx'⟩
    have hμ_inner : ⟪∑ idx : ιCon, μ idx • c idx, w - z₀⟫_ℝ =
        (⟪y, coupledResidual P bx'⟫_ℝ - ⟪y, coupledResidual P bx⟫_ℝ) +
        (⟪ty, sharedResidual P tx'⟫_ℝ - ⟪ty, sharedResidual P tx⟫_ℝ) := by
      have hsub_cEq (i : Fin P.m) : coupledEqResidual P bx' i - coupledEqResidual P bx i =
          ⟪cEq i, w - z₀⟫_ℝ := by
        change coupledEqResidual P (WithLp.fst w) i - coupledEqResidual P (WithLp.fst z₀) i = _
        rw [← hcEq i w, ← hcEq i z₀, inner_sub_right]; ring
      have hsub_cIneq (j : Fin P.h) : coupledIneqResidual P bx' j - coupledIneqResidual P bx j =
          ⟪cIneq j, w - z₀⟫_ℝ := by
        change coupledIneqResidual P (WithLp.fst w) j - coupledIneqResidual P (WithLp.fst z₀) j = _
        rw [← hcIneq j w, ← hcIneq j z₀, inner_sub_right]; ring
      have hsub_cSeq (i : Fin P.mShared) : sharedEqResidual P tx' i - sharedEqResidual P tx i =
          ⟪cSeq i, w - z₀⟫_ℝ := by
        change sharedEqResidual P (WithLp.snd w) i - sharedEqResidual P (WithLp.snd z₀) i = _
        rw [← hcSeq i w, ← hcSeq i z₀, inner_sub_right]; ring
      have hsub_cSineq (j : Fin P.hShared) :
          sharedIneqResidual P tx' j - sharedIneqResidual P tx j = ⟪cSineq j, w - z₀⟫_ℝ := by
        change sharedIneqResidual P (WithLp.snd w) j - sharedIneqResidual P (WithLp.snd z₀) j = _
        rw [← hcSineq j w, ← hcSineq j z₀, inner_sub_right]; ring
      have hc1 : (∑ i : Fin P.m, μ (.inl (.inl (.inl i))) * ⟪cEq i, w - z₀⟫_ℝ) +
          ∑ i : Fin P.m, -(μ (.inl (.inl (.inr i))) * ⟪cEq i, w - z₀⟫_ℝ) =
          ∑ i : Fin P.m,
            y (Sum.inl i) * (coupledEqResidual P bx' i - coupledEqResidual P bx i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [y, hsub_cEq i, Sum.elim_inl]; ring
      have hc2 : ∑ j : Fin P.h, μ (.inl (.inr j)) * ⟪cIneq j, w - z₀⟫_ℝ =
          ∑ j : Fin P.h, y (Sum.inr j) *
            (coupledIneqResidual P bx' j - coupledIneqResidual P bx j) :=
        Finset.sum_congr rfl fun j _ ↦ by
          simp only [y, hsub_cIneq j, Sum.elim_inr]
      have hs1 : (∑ i : Fin P.mShared, μ (.inr (.inl (.inl i))) * ⟪cSeq i, w - z₀⟫_ℝ) +
          ∑ i : Fin P.mShared, -(μ (.inr (.inl (.inr i))) * ⟪cSeq i, w - z₀⟫_ℝ) =
          ∑ i : Fin P.mShared, ty (Sum.inl i) *
            (sharedEqResidual P tx' i - sharedEqResidual P tx i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [ty, hsub_cSeq i, Sum.elim_inl]; ring
      have hs2 : ∑ j : Fin P.hShared, μ (.inr (.inr j)) * ⟪cSineq j, w - z₀⟫_ℝ =
          ∑ j : Fin P.hShared, ty (Sum.inr j) *
            (sharedIneqResidual P tx' j - sharedIneqResidual P tx j) :=
        Finset.sum_congr rfl fun j _ ↦ by
          simp only [ty, hsub_cSineq j, Sum.elim_inr]
      have hy_sub := inner_sum_sub_split y (coupledResidual P bx') (coupledResidual P bx)
      have hty_sub := inner_sum_sub_split ty (sharedResidual P tx') (sharedResidual P tx)
      simp only [coupledResidual_inl, coupledResidual_inr] at hy_sub
      simp only [sharedResidual_inl, sharedResidual_inr] at hty_sub
      rw [sum_inner]; simp only [real_inner_smul_left]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [c, Sum.elim_inl, Sum.elim_inr, inner_neg_left, mul_neg]
      rw [hy_sub, hty_sub, ← hc1, ← hc2, ← hs1, ← hs2]
    have hg_inner : ⟪g, w - z₀⟫_ℝ =
        ∑ k : Fin l, (⟪gX k (bx k) tx, bx' k - bx k⟫_ℝ + ⟪gTx k (bx k) tx, tx' - tx⟫_ℝ) := by
      rw [show w - z₀ = WithLp.toLp 2 (bx' - bx, tx' - tx) from rfl, WithLp.prod_inner_apply]
      simp only [g, PiLp.inner_apply, sum_inner, PiLp.sub_apply, Finset.sum_add_distrib]
    have hobj_le : primalObj P bx tx + ⟪g, w - z₀⟫_ℝ ≤ primalObj P bx' tx' := by
      rw [hg_inner, primalObj_def, primalObj_def, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ by
        have := hObj.sub_le_inner_grad (hopt.1.1 k) hopt.1.2.1 (hbx' k) htx'; linarith
    rw [inner_add_left] at hvi'; simp only [centralLagrangian_def]; linarith
  exact hmax_side.trans hmin_side

/-- Exact centralized equivalence under Assumption 1: `(bx, tx)` is a centralized optimum if and
only if it extends to a centralized saddle point of `centralLagrangian`. -/
theorem isCentralizedOpt_iff_exists_centralSaddlePoint {l : ℕ} {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L)
    {bx : PrivateSpace P} {tx : SharedSpace P} :
    IsCentralizedOpt P bx tx ↔
      ∃ (y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h))
        (ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)),
        IsCentralSaddlePoint P bx tx y ty :=
  ⟨fun h ↦ isCentralizedOpt_to_exists_centralSaddlePoint hObj h,
    fun ⟨_, _, hsp⟩ ↦ centralSaddlePoint_to_isCentralizedOpt hsp⟩

/-- Any distributed saddle point of `distLagrangian` projects to consensus and a centralized saddle
point of `centralLagrangian` (without smoothness/convexity). -/
theorem distSaddlePoint_to_centralSaddlePoint {l : ℕ} [NeZero l]
    {G : SimpleGraph (Fin l)} {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W)
    {P : DistributedProgram l} {bx : PrivateSpace P} {tbx : SharedCopies P}
    {bz : DistDualSpace l P.m P.h} {by_ : DistDualSpace l P.m P.h}
    {tby : DistDualSpace l P.mShared P.hShared} {tbz : SharedCopies P}
    (hsp : IsDistSaddlePoint P W bx tbx bz by_ tby tbz) :
    tbx = constSharedCopies P (tbx 0) ∧
      by_ = constDistDual l (by_ 0) ∧
      IsCentralSaddlePoint P bx (tbx 0) (by_ 0) (∑ k : Fin l, tby k) := by
  obtain ⟨hprim, hdual, hsaddle⟩ := hsp
  have hW_tbx : commAction W tbx = 0 := by
    have horth : ∀ v : SharedCopies P, ⟪v, commAction W tbx⟫_ℝ = 0 := fun v ↦ by
      have hpos := hsaddle (bx, tbx, bz) hprim (by_, tby, tbz + v)
        ⟨hdual.1, hdual.2.1, Set.mem_univ _⟩
      have hneg := hsaddle (bx, tbx, bz) hprim (by_, tby, tbz - v)
        ⟨hdual.1, hdual.2.1, Set.mem_univ _⟩
      simp only [distLagrangian_def, inner_add_left, inner_sub_left] at hpos hneg; linarith
    have := horth (commAction W tbx)
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at this
  have hW_by : commAction W by_ = 0 := by
    have horth : ∀ v : DistDualSpace l P.m P.h, ⟪v, commAction W by_⟫_ℝ = 0 := fun v ↦ by
      have hpos := hsaddle (bx, tbx, bz + v) ⟨hprim.1, hprim.2.1, Set.mem_univ _⟩
        (by_, tby, tbz) hdual
      have hneg := hsaddle (bx, tbx, bz - v) ⟨hprim.1, hprim.2.1, Set.mem_univ _⟩
        (by_, tby, tbz) hdual
      simp only [distLagrangian_def, inner_add_left, inner_sub_left] at hpos hneg; linarith
    have := horth (commAction W by_)
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at this
  have htbx_eq : tbx = constSharedCopies P (tbx 0) :=
    WithLp.ofLp_injective 2 (funext fun k ↦ (commAction_eq_zero_iff_const hW tbx).mp hW_tbx k 0)
  have hby_eq : by_ = constDistDual l (by_ 0) :=
    WithLp.ofLp_injective 2 (funext fun k ↦ (commAction_eq_zero_iff_const hW by_).mp hW_by k 0)
  have hty_mem : ∑ k : Fin l, tby k ∈ dualCone P.mShared P.hShared := fun j ↦ by
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_nonneg fun k _ ↦ hdual.2.1 k j
  refine ⟨htbx_eq, hby_eq, ⟨hprim.1, hprim.2.1 0⟩, ⟨hdual.1 0, hty_mem⟩,
    fun ⟨bx', tx'⟩ ⟨hbx', htx'⟩ ⟨y', ty'⟩ ⟨hy', hty'⟩ ↦ ?_⟩
  have hdist := hsaddle (bx', constSharedCopies P tx', bz)
    ⟨hbx', constSharedCopies_mem_sharedCopiesBox_iff.mpr htx', Set.mem_univ _⟩
    (constDistDual l y', constDistDual l ((l : ℝ)⁻¹ • ty'), tbz)
    ⟨constDistDual_mem_distDualCone_iff.mpr hy',
      constDistDual_mem_distDualCone_iff.mpr
        (smul_mem_dualCone (inv_nonneg.mpr (Nat.cast_nonneg l)) hty'), Set.mem_univ _⟩
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  have hlhs : distLagrangian P W (bx, tbx, bz)
      (constDistDual l y', constDistDual l ((l : ℝ)⁻¹ • ty'), tbz) =
      centralLagrangian P (bx, tbx 0) (y', ty') := by
    conv_lhs => rw [htbx_eq]
    simp only [distLagrangian_def, commAction_constSharedCopies hW, commAction_constDistDual hW,
      constSharedCopies_apply, constDistDual_apply, inner_zero_right, add_zero]
    simp only [centralLagrangian_def, primalObj_def, coupledResidual_def, inner_sum,
      Finset.sum_add_distrib]
    rw [← sum_inner, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ l,
      smul_smul, mul_inv_cancel₀ hl_pos.ne', one_smul]
  have hrhs : distLagrangian P W (bx', constSharedCopies P tx', bz) (by_, tby, tbz) =
      centralLagrangian P (bx', tx') (by_ 0, ∑ k : Fin l, tby k) := by
    conv_lhs => rw [hby_eq]
    simp only [distLagrangian_def, commAction_constSharedCopies hW, commAction_constDistDual hW,
      constSharedCopies_apply, constDistDual_apply, inner_zero_right, add_zero]
    simp only [centralLagrangian_def, primalObj_def, coupledResidual_def, inner_sum,
      Finset.sum_add_distrib, sum_inner]
  rw [hlhs, hrhs] at hdist
  exact hdist

/-- At any distributed saddle point, `distLagrangian` equals the optimal primal objective value. -/
theorem distLagrangian_eq_primalObj_of_isDistSaddlePoint {l : ℕ} [NeZero l]
    {G : SimpleGraph (Fin l)} {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W)
    {P : DistributedProgram l} {bx : PrivateSpace P} {tbx : SharedCopies P}
    {bz : DistDualSpace l P.m P.h} {by_ : DistDualSpace l P.m P.h}
    {tby : DistDualSpace l P.mShared P.hShared} {tbz : SharedCopies P}
    (hsp : IsDistSaddlePoint P W bx tbx bz by_ tby tbz) :
    distLagrangian P W (bx, tbx, bz) (by_, tby, tbz) = primalObj P bx (tbx 0) := by
  obtain ⟨htbx_eq, hby_eq, hsp_c⟩ := distSaddlePoint_to_centralSaddlePoint hW hsp
  have hlag : distLagrangian P W (bx, tbx, bz) (by_, tby, tbz) =
      centralLagrangian P (bx, tbx 0) (by_ 0, ∑ k : Fin l, tby k) := by
    conv_lhs => rw [htbx_eq, hby_eq]
    simp only [distLagrangian_def, commAction_constSharedCopies hW, commAction_constDistDual hW,
      constSharedCopies_apply, constDistDual_apply, inner_zero_right, add_zero,
      centralLagrangian_def, primalObj_def, coupledResidual_def, inner_sum,
      Finset.sum_add_distrib, sum_inner]
  rw [hlag, centralLagrangian_eq_primalObj_of_isCentralSaddlePoint hsp_c]

/-- Lifting of centralized saddle points to distributed saddle points (`eq:sf-sp:d`) with
minimum-norm kernel-orthogonal consensus multipliers `bz, tbz` and explicit norm bounds. -/
theorem centralSaddlePoint_to_distSaddlePoint {l : ℕ} [NeZero l]
    {G : SimpleGraph (Fin l)} {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W)
    {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L)
    {bx : PrivateSpace P} {tx : SharedSpace P}
    {y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)}
    {ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)}
    (hsp : IsCentralSaddlePoint P bx tx y ty) :
    ∃ (bz : DistDualSpace l P.m P.h) (tbz : SharedCopies P),
      IsDistSaddlePoint P W bx (constSharedCopies P tx) bz
        (constDistDual l y) (constDistDual l ((l : ℝ)⁻¹ • ty)) tbz ∧
      (∀ w, commAction W w = 0 → ⟪w, bz⟫_ℝ = 0) ∧
      (∀ w, commAction W w = 0 → ⟪w, tbz⟫_ℝ = 0) ∧
      ‖bz‖ ≤ (W.lambdaMinPos)⁻¹ * ‖WithLp.toLp 2 fun k ↦ localResidual P k (bx k)‖ ∧
      ‖tbz‖ ≤ (W.lambdaMinPos)⁻¹ *
        ‖WithLp.toLp 2 fun k ↦ gTx k (bx k) tx + (l : ℝ)⁻¹ • sharedAdjoint P ty‖ := by
  obtain ⟨hprim, hdual, hsaddle⟩ := hsp
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  let uDual : DistDualSpace l P.m P.h := WithLp.toLp 2 fun k ↦ localResidual P k (bx k)
  obtain ⟨bz, hbz_act, hbz_orth, hbz_norm⟩ := exists_commAction_eq_neg_centering hW uDual
  let vShared : SharedSpace P := sharedAdjoint P ty
  have hvShared (tx' : SharedSpace P) :
      ⟪ty, sharedResidual P tx'⟫_ℝ - ⟪ty, sharedResidual P tx⟫_ℝ = ⟪vShared, tx' - tx⟫_ℝ :=
    sharedResidual_inner_sub P ty tx' tx
  let uPrimal : SharedCopies P := WithLp.toLp 2 fun k ↦ gTx k (bx k) tx + (l : ℝ)⁻¹ • vShared
  obtain ⟨tbz, htbz_act, htbz_orth, htbz_norm⟩ := exists_commAction_eq_neg_centering hW uPrimal
  refine ⟨bz, tbz, ⟨⟨hprim.1, constSharedCopies_mem_sharedCopiesBox_iff.mpr hprim.2,
      Set.mem_univ _⟩, ⟨constDistDual_mem_distDualCone_iff.mpr hdual.1,
      constDistDual_mem_distDualCone_iff.mpr
        (smul_mem_dualCone (inv_nonneg.mpr hl_pos.le) hdual.2), Set.mem_univ _⟩, ?_⟩,
    hbz_orth, htbz_orth, hbz_norm, htbz_norm⟩
  intro ⟨bx', tbx', bz'⟩ ⟨hbx', htbx', _⟩ ⟨by', tby', tbz'⟩ ⟨hby', htby', _⟩
  have hmax_side : distLagrangian P W (bx, constSharedCopies P tx, bz) (by', tby', tbz') ≤
      centralLagrangian P (bx, tx) (y, ty) := by
    simp only [distLagrangian_def, commAction_constSharedCopies hW, constSharedCopies_apply,
      inner_zero_right, add_zero]
    rw [inner_commAction_comm hW.isSymm bz by', PiLp.inner_apply]
    simp only [Finset.sum_add_distrib]
    have hsum_y : ∑ k : Fin l, ⟪by' k, localResidual P k (bx k)⟫_ℝ +
        ∑ k : Fin l, ⟪commAction W bz k, by' k⟫_ℝ =
        ⟪(l : ℝ)⁻¹ • ∑ k : Fin l, by' k, coupledResidual P bx⟫_ℝ := by
      have h1 (k : Fin l) : ⟪by' k, localResidual P k (bx k)⟫_ℝ + ⟪commAction W bz k, by' k⟫_ℝ =
          ⟪by' k, (l : ℝ)⁻¹ • coupledResidual P bx⟫_ℝ := by
        have hcomm : ⟪commAction W bz k, by' k⟫_ℝ = ⟪by' k, commAction W bz k⟫_ℝ :=
          real_inner_comm _ _
        rw [hcomm, hbz_act k,
          show (l : ℝ)⁻¹ • ∑ j : Fin l, uDual j - uDual k =
            (l : ℝ)⁻¹ • coupledResidual P bx - localResidual P k (bx k) from
              by simp [uDual, coupledResidual_def],
          inner_sub_right]
        ring
      rw [← Finset.sum_add_distrib]
      simp_rw [h1, ← sum_inner, real_inner_smul_right, ← real_inner_smul_left]
    have hsum_ty : ∑ k : Fin l, ⟪tby' k, sharedResidual P tx⟫_ℝ =
        ⟪∑ k : Fin l, tby' k, sharedResidual P tx⟫_ℝ := (sum_inner _ _ _).symm
    have hsum_by_mem : (l : ℝ)⁻¹ • ∑ k : Fin l, by' k ∈ dualCone P.m P.h :=
      smul_mem_dualCone (inv_nonneg.mpr hl_pos.le) fun j ↦ by
        simp only [WithLp.ofLp_sum, Finset.sum_apply]
        exact Finset.sum_nonneg fun k _ ↦ hby' k j
    have hsum_tby_mem : ∑ k : Fin l, tby' k ∈ dualCone P.mShared P.hShared := fun j ↦ by
      simp only [WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_nonneg fun k _ ↦ htby' k j
    have hc_le := hsaddle (bx, tx) hprim ((l : ℝ)⁻¹ • ∑ k, by' k, ∑ k, tby' k)
      ⟨hsum_by_mem, hsum_tby_mem⟩
    simp only [centralLagrangian_def, primalObj_def] at hc_le ⊢
    linarith
  have hmin_side : centralLagrangian P (bx, tx) (y, ty) ≤
      distLagrangian P W (bx', tbx', bz')
        (constDistDual l y, constDistDual l ((l : ℝ)⁻¹ • ty), tbz) := by
    simp only [distLagrangian_def, commAction_constDistDual hW, constDistDual_apply,
      inner_zero_right, add_zero]
    rw [inner_commAction_comm hW.isSymm tbz tbx']
    have htbz_shift : ⟪commAction W tbz, tbx'⟫_ℝ =
        ∑ k : Fin l, ⟪commAction W tbz k, tbx' k - tx⟫_ℝ := by
      have hsh : ⟪commAction W tbz, tbx'⟫_ℝ =
          ⟪commAction W tbz, tbx' - constSharedCopies P tx⟫_ℝ := by
        rw [inner_sub_right, ← inner_commAction_comm hW.isSymm tbz (constSharedCopies P tx),
          commAction_constSharedCopies hW, inner_zero_right, sub_zero]
      rw [hsh, PiLp.inner_apply]
      simp only [PiLp.sub_apply, constSharedCopies_apply]
    rw [htbz_shift]
    let vLk (k : Fin l) : EuclideanSpace ℝ (Fin (P.n k)) := localAdjoint P k y
    have hvLk (k : Fin l) (x' x : EuclideanSpace ℝ (Fin (P.n k))) :
        ⟪y, localResidual P k x'⟫_ℝ - ⟪y, localResidual P k x⟫_ℝ = ⟪vLk k, x' - x⟫_ℝ :=
      localResidual_inner_sub P y k x' x
    have hgrad_bx : 0 ≤ ∑ k : Fin l, ⟪gX k (bx k) tx + vLk k, bx' k - bx k⟫_ℝ := by
      let φx : PrivateSpace P → ℝ := fun u ↦ centralLagrangian P (u, tx) (y, ty)
      have hmin_x : ∀ u ∈ privateBoxSet P, φx bx ≤ φx u := fun u hu ↦
        hsaddle (u, tx) ⟨hu, hprim.2⟩ (y, ty) hdual
      have hgrad_part (k : Fin l) : HasGradientAt
          (fun u : PrivateSpace P ↦ P.f k (u k) tx + ⟪y, localResidual P k (u k)⟫_ℝ)
          (WithLp.toLp 2 fun j ↦ if hj : j = k then hj ▸ (gX k (bx k) tx + vLk k) else 0) bx := by
        let πkL : PrivateSpace P →ₗ[ℝ]
            WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) :=
          ⟨⟨fun u ↦ WithLp.toLp 2 (u k, 0),
            fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (by simp))⟩,
            fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (by simp))⟩
        let πk : PrivateSpace P →L[ℝ]
            WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) :=
          ⟨πkL, πkL.continuous_of_finiteDimensional⟩
        have hpt : πk bx + WithLp.toLp 2 (0, tx) = WithLp.toLp 2 (bx k, tx) :=
          WithLp.ofLp_injective 2 (Prod.ext (by simp [πk, πkL]) (by simp [πk, πkL]))
        have hcomp := (hpt ▸ (hObj.hasGradientAt k (bx k) tx).hasFDerivAt).comp bx
          (πk.hasFDerivAt.add_const (WithLp.toLp 2 (0, tx)))
        have hfun : ((fun z : WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) ↦
            P.f k z.fst z.snd) ∘ fun u ↦ πk u + WithLp.toLp 2 (0, tx)) =
            fun u ↦ P.f k (u k) tx := funext fun u ↦ by simp [πk, πkL]
        rw [hfun] at hcomp
        let gk : PrivateSpace P := WithLp.toLp 2 fun j ↦ if hj : j = k then hj ▸ vLk k else 0
        have hlin : HasFDerivAt (fun u : PrivateSpace P ↦ ⟪y, localResidual P k (u k)⟫_ℝ)
            (InnerProductSpace.toDual ℝ (PrivateSpace P) gk) bx := by
          have hrew : (fun u : PrivateSpace P ↦ ⟪y, localResidual P k (u k)⟫_ℝ) =
              fun u ↦ ⟪gk, u⟫_ℝ + (⟪y, localResidual P k (bx k)⟫_ℝ - ⟪gk, bx⟫_ℝ) := by
            funext u; have hv := hvLk k (u k) (bx k)
            have hgu : ⟪gk, u - bx⟫_ℝ = ⟪vLk k, u k - bx k⟫_ℝ := by
              rw [PiLp.inner_apply, Finset.sum_eq_single k
                (fun j _ hj ↦ by
                  change ⟪if h : j = k then h ▸ vLk k else 0, u j - bx j⟫_ℝ = 0
                  simp only [hj, ↓reduceDIte, inner_zero_left])
                (by simp)]
              change ⟪if h : k = k then h ▸ vLk k else 0, u k - bx k⟫_ℝ = ⟪vLk k, u k - bx k⟫_ℝ
              simp only [↓reduceDIte]
            rw [inner_sub_right] at hgu; linarith
          rw [hrew]; exact (innerSL ℝ gk).hasFDerivAt.add_const _
        have hderiv : InnerProductSpace.toDual ℝ (PrivateSpace P)
            (WithLp.toLp 2 fun j ↦ if hj : j = k then hj ▸ (gX k (bx k) tx + vLk k) else 0) =
            ((InnerProductSpace.toDual ℝ _
              (WithLp.toLp 2 (gX k (bx k) tx, gTx k (bx k) tx))).comp πk) +
              InnerProductSpace.toDual ℝ (PrivateSpace P) gk := by
          ext u
          change ⟪WithLp.toLp 2 fun j ↦
              if hj : j = k then hj ▸ (gX k (bx k) tx + vLk k) else 0, u⟫_ℝ =
            ⟪WithLp.toLp 2 (gX k (bx k) tx, gTx k (bx k) tx),
              WithLp.toLp 2 (u k, (0 : SharedSpace P))⟫_ℝ + ⟪gk, u⟫_ℝ
          rw [WithLp.prod_inner_apply, inner_zero_right, add_zero, PiLp.inner_apply,
            Finset.sum_eq_single k
              (fun j _ hj ↦ by
                change ⟪if h : j = k then h ▸ (gX k (bx k) tx + vLk k) else 0, u j⟫_ℝ = 0
                simp only [hj, ↓reduceDIte, inner_zero_left])
              (by simp)]
          have hgk_u : ⟪gk, u⟫_ℝ = ⟪vLk k, u k⟫_ℝ := by
            rw [PiLp.inner_apply, Finset.sum_eq_single k
              (fun j _ hj ↦ by
                change ⟪if h : j = k then h ▸ vLk k else 0, u j⟫_ℝ = 0
                simp only [hj, ↓reduceDIte, inner_zero_left])
              (by simp)]
            change ⟪if h : k = k then h ▸ vLk k else 0, u k⟫_ℝ = ⟪vLk k, u k⟫_ℝ
            simp only [↓reduceDIte]
          rw [hgk_u]
          change ⟪if h : k = k then h ▸ (gX k (bx k) tx + vLk k) else 0, u k⟫_ℝ =
            ⟪gX k (bx k) tx, u k⟫_ℝ + ⟪vLk k, u k⟫_ℝ
          simp only [↓reduceDIte, inner_add_left]
        rw [hasGradientAt_iff_hasFDerivAt, hderiv]; exact hcomp.add hlin
      have hgrad_x : HasGradientAt φx (WithLp.toLp 2 fun k ↦ gX k (bx k) tx + vLk k) bx := by
        have hsum := hasGradientAt_sum fun k (_ : k ∈ Finset.univ) ↦ hgrad_part k
        have hφ_eq : φx = fun u ↦ (∑ k : Fin l, (P.f k (u k) tx + ⟪y, localResidual P k (u k)⟫_ℝ)) +
            ⟪ty, sharedResidual P tx⟫_ℝ := by
          funext u
          simp [φx, centralLagrangian_def, primalObj_def, coupledResidual_def, inner_sum,
            Finset.sum_add_distrib]
        have hg_eq : (∑ k : Fin l, WithLp.toLp 2
            (fun j ↦ if hj : j = k then hj ▸ (gX k (bx k) tx + vLk k) else 0)) =
            WithLp.toLp 2 fun k ↦ gX k (bx k) tx + vLk k := by
          ext k i; simp only [WithLp.ofLp_sum, Finset.sum_apply]
          rw [Finset.sum_eq_single k
            (fun j _ hj ↦ by
              change (if h : k = j then h ▸ (gX j (bx j) tx + vLk j) else 0) i = 0
              simp only [hj.symm, ↓reduceDIte, PiLp.zero_apply])
            (by simp)]
          change (if h : k = k then h ▸ (gX k (bx k) tx + vLk k) else 0) i =
            (gX k (bx k) tx + vLk k) i
          simp only [↓reduceDIte]
        rw [hφ_eq, ← hg_eq, hasGradientAt_iff_hasFDerivAt]
        exact hsum.hasFDerivAt.add_const ⟪ty, sharedResidual P tx⟫_ℝ
      have hvi := VariationalAnalysis.inner_grad_nonneg_of_isLocalMinOn_feasibleDirCone
        hprim.1 (convex_privateBoxSet P) (eventually_nhdsWithin_of_forall hmin_x) hgrad_x
        (bx' - bx) ⟨1, zero_lt_one, by simpa using hbx'⟩
      simpa [PiLp.inner_apply, PiLp.sub_apply] using hvi
    let txAvg : SharedSpace P := (l : ℝ)⁻¹ • ∑ k : Fin l, tbx' k
    have htxAvg_mem : txAvg ∈ sharedBox P := by
      rw [show txAvg = ∑ k : Fin l, (l : ℝ)⁻¹ • tbx' k from Finset.smul_sum]
      exact (convex_sharedBox P).sum_mem (fun _ _ ↦ inv_nonneg.mpr hl_pos.le)
        (by simp [hl_pos.ne']) (fun k _ ↦ htbx' k)
    have hgrad_tx : 0 ≤ ⟪(∑ k : Fin l, gTx k (bx k) tx) + vShared, txAvg - tx⟫_ℝ := by
      let φtx : SharedSpace P → ℝ := fun w ↦ centralLagrangian P (bx, w) (y, ty)
      have hmin_tx : ∀ w ∈ sharedBox P, φtx tx ≤ φtx w := fun w hw ↦
        hsaddle (bx, w) ⟨hprim.1, hw⟩ (y, ty) hdual
      have hgrad_fk (k : Fin l) : HasGradientAt (fun w : SharedSpace P ↦ P.f k (bx k) w)
          (gTx k (bx k) tx) tx := by
        let πkL : SharedSpace P →ₗ[ℝ]
            WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) :=
          ⟨⟨fun w ↦ WithLp.toLp 2 (0, w),
            fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) rfl)⟩,
            fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) rfl)⟩
        let πk : SharedSpace P →L[ℝ]
            WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) :=
          ⟨πkL, πkL.continuous_of_finiteDimensional⟩
        have hpt : πk tx + WithLp.toLp 2 (bx k, 0) = WithLp.toLp 2 (bx k, tx) :=
          WithLp.ofLp_injective 2 (Prod.ext (by simp [πk, πkL]) (by simp [πk, πkL]))
        have hcomp := (hpt ▸ (hObj.hasGradientAt k (bx k) tx).hasFDerivAt).comp tx
          (πk.hasFDerivAt.add_const (WithLp.toLp 2 (bx k, 0)))
        have hfun : ((fun z : WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) ↦
            P.f k z.fst z.snd) ∘ fun w ↦ πk w + WithLp.toLp 2 (bx k, 0)) =
            fun w ↦ P.f k (bx k) w := funext fun w ↦ by simp [πk, πkL]
        rw [hfun] at hcomp; rw [hasGradientAt_iff_hasFDerivAt]
        convert hcomp using 1; ext w; simp [πk, πkL]
      have hgrad_res : HasGradientAt (fun w : SharedSpace P ↦ ⟪ty, sharedResidual P w⟫_ℝ)
          vShared tx := by
        have hrew : (fun w : SharedSpace P ↦ ⟪ty, sharedResidual P w⟫_ℝ) =
            fun w ↦ ⟪vShared, w⟫_ℝ + (⟪ty, sharedResidual P tx⟫_ℝ - ⟪vShared, tx⟫_ℝ) := by
          funext w; have hv := hvShared w; rw [inner_sub_right] at hv; linarith
        rw [hrew, hasGradientAt_iff_hasFDerivAt]
        exact (innerSL ℝ vShared).hasFDerivAt.add_const _
      have hgrad_tot : HasGradientAt φtx ((∑ k : Fin l, gTx k (bx k) tx) + vShared) tx := by
        have hsum := hasGradientAt_sum fun k (_ : k ∈ Finset.univ) ↦ hgrad_fk k
        have hφ_eq : φtx = fun w ↦ ((∑ k : Fin l, P.f k (bx k) w) +
            ⟪ty, sharedResidual P w⟫_ℝ) + ⟪y, coupledResidual P bx⟫_ℝ := by
          funext w; simp [φtx, centralLagrangian_def, primalObj_def]; ring
        rw [hφ_eq, hasGradientAt_iff_hasFDerivAt, map_add]
        exact (hsum.hasFDerivAt.add hgrad_res.hasFDerivAt).add_const _
      exact VariationalAnalysis.inner_grad_nonneg_of_isLocalMinOn_feasibleDirCone
        hprim.2 (convex_sharedBox P) (eventually_nhdsWithin_of_forall hmin_tx) hgrad_tot
        (txAvg - tx) ⟨1, zero_lt_one, by simpa using htxAvg_mem⟩
    have hgrad_tbx : 0 ≤ ∑ k : Fin l, ⟪gTx k (bx k) tx + (l : ℝ)⁻¹ • vShared +
        commAction W tbz k, tbx' k - tx⟫_ℝ := by
      have hterm (k : Fin l) : gTx k (bx k) tx + (l : ℝ)⁻¹ • vShared + commAction W tbz k =
          (l : ℝ)⁻¹ • ((∑ j : Fin l, gTx j (bx j) tx) + vShared) := by
        rw [htbz_act k]; simp only [uPrimal, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ l, smul_smul, mul_inv_cancel₀ hl_pos.ne',
          one_smul]; abel
      simp_rw [hterm, real_inner_smul_left, ← Finset.mul_sum, ← inner_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ l]
      rw [← real_inner_smul_right, smul_sub, smul_smul, inv_mul_cancel₀ hl_pos.ne', one_smul]
      exact hgrad_tx
    have hconv_sum : ∑ k : Fin l, P.f k (bx k) tx + ∑ k : Fin l, ⟪gX k (bx k) tx, bx' k - bx k⟫_ℝ +
        ∑ k : Fin l, ⟪gTx k (bx k) tx, tbx' k - tx⟫_ℝ ≤ ∑ k : Fin l, P.f k (bx' k) (tbx' k) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦
        hObj.sub_le_inner_grad (hprim.1 k) hprim.2 (hbx' k) (htbx' k)
    have hres_y : ∑ k : Fin l, ⟪y, localResidual P k (bx' k)⟫_ℝ -
        ∑ k : Fin l, ⟪y, localResidual P k (bx k)⟫_ℝ = ∑ k : Fin l, ⟪vLk k, bx' k - bx k⟫_ℝ := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ hvLk k (bx' k) (bx k)
    have hres_ty : ∑ k : Fin l, ⟪(l : ℝ)⁻¹ • ty, sharedResidual P (tbx' k)⟫_ℝ -
        ⟪ty, sharedResidual P tx⟫_ℝ = ∑ k : Fin l, ⟪(l : ℝ)⁻¹ • vShared, tbx' k - tx⟫_ℝ := by
      have hty_const : ⟪ty, sharedResidual P tx⟫_ℝ =
          ∑ k : Fin l, ⟪(l : ℝ)⁻¹ • ty, sharedResidual P tx⟫_ℝ := by
        simp_rw [real_inner_smul_left]
        rw [← Finset.sum_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ hl_pos.ne', one_mul]
      rw [hty_const, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [real_inner_smul_left, ← hvShared (tbx' k)]; ring
    simp only [centralLagrangian_def, primalObj_def, coupledResidual_def, inner_sum,
      Finset.sum_add_distrib] at *
    have hsplit_bx : ∑ k : Fin l, ⟪gX k (bx k) tx + vLk k, bx' k - bx k⟫_ℝ =
        ∑ k : Fin l, ⟪gX k (bx k) tx, bx' k - bx k⟫_ℝ +
        ∑ k : Fin l, ⟪vLk k, bx' k - bx k⟫_ℝ := by simp_rw [inner_add_left, Finset.sum_add_distrib]
    have hsplit_tbx : ∑ k : Fin l, ⟪gTx k (bx k) tx + (l : ℝ)⁻¹ • vShared +
        commAction W tbz k, tbx' k - tx⟫_ℝ = ∑ k : Fin l, ⟪gTx k (bx k) tx, tbx' k - tx⟫_ℝ +
        ∑ k : Fin l, ⟪(l : ℝ)⁻¹ • vShared, tbx' k - tx⟫_ℝ +
        ∑ k : Fin l, ⟪commAction W tbz k, tbx' k - tx⟫_ℝ := by
      simp_rw [inner_add_left, Finset.sum_add_distrib]
    linarith
  exact hmax_side.trans hmin_side

/-- Exact centralized-to-distributed saddle equivalence under Assumption 1 for `l ≥ 1`. -/
theorem isCentralizedOpt_iff_exists_distSaddlePoint {l : ℕ} [NeZero l]
    {G : SimpleGraph (Fin l)} {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W)
    {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L)
    {bx : PrivateSpace P} {tx : SharedSpace P} :
    IsCentralizedOpt P bx tx ↔
      ∃ bz by_ tby tbz,
        IsDistSaddlePoint P W bx (constSharedCopies P tx) bz by_ tby tbz := by
  constructor
  · intro hopt
    obtain ⟨y, ty, hsp⟩ := isCentralizedOpt_to_exists_centralSaddlePoint hObj hopt
    obtain ⟨bz, tbz, hsp_d, -⟩ := centralSaddlePoint_to_distSaddlePoint hW hObj hsp
    exact ⟨bz, constDistDual l y, constDistDual l ((l : ℝ)⁻¹ • ty), tbz, hsp_d⟩
  · rintro ⟨bz, by_, tby, tbz, hsp_d⟩
    obtain ⟨-, -, hsp_c⟩ := distSaddlePoint_to_centralSaddlePoint hW hsp_d
    exact centralSaddlePoint_to_isCentralizedOpt hsp_c

end SaddleFormulations

/-! ### 2. Section 4.2 Comparison with Khamisov's Equality-Only Formulation -/

section KhamisovComparison

/-- Khamisov block communication matrix `\mW^m` (`eq:g`) on `(Fin l × Fin m) × (Fin m × Fin l)`. -/
def khamisovMatrix {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ) (m : ℕ) :
    Matrix (Fin l × Fin m) (Fin m × Fin l) ℝ :=
  Matrix.of fun (k, i) (i', k') ↦ if i = i' then W k k' else 0

theorem khamisovMatrix_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ) (m : ℕ) :
    khamisovMatrix W m = Matrix.of fun (k, i) (i', k') ↦ if i = i' then W k k' else 0 := rfl

@[simp, grind =]
theorem khamisovMatrix_apply {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ) (m : ℕ)
    (k k' : Fin l) (i i' : Fin m) :
    khamisovMatrix W m (k, i) (i', k') = if i = i' then W k k' else 0 := rfl

/-- Column permutation identity relating `khamisovMatrix W m` (`eq:g`) and `commMatrix W m`. -/
theorem khamisovMatrix_eq_submatrix_commMatrix {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ) (m : ℕ) :
    khamisovMatrix W m = (commMatrix W m).submatrix id Prod.swap := by
  ext ⟨k, i⟩ ⟨i', k'⟩; simp [khamisovMatrix_apply, commMatrix_apply]

/-- Action equivalence `khamisovMatrix W m *ᵥ v = commMatrix W m *ᵥ (v ∘ Prod.swap)`. -/
theorem khamisovMatrix_mulVec_swap {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ) (m : ℕ)
    (v : Fin m × Fin l → ℝ) :
    khamisovMatrix W m *ᵥ v = commMatrix W m *ᵥ (v ∘ Prod.swap) := by
  ext ⟨k, i⟩; rw [khamisovMatrix_eq_submatrix_commMatrix]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Prod.swap_prod_mk,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Khamisov equality-only Lagrangian `L(x, y, z) = f(x) + z^T (A x - b + \mW^m y)`
(`eq:rf-lg-uf`) for programs without shared variables or inequality constraints. -/
noncomputable def khamisovLagrangian {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (primal : PrivateSpace P × (Fin P.m × Fin l → ℝ)) (dual : Fin l × Fin P.m → ℝ) : ℝ :=
  ∑ k : Fin l, P.f k (primal.1 k) 0 +
    ∑ p : Fin l × Fin P.m, dual p *
      (localEqResidual P p.1 (primal.1 p.1) p.2 + (khamisovMatrix W P.m *ᵥ primal.2) p)

theorem khamisovLagrangian_def {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (primal : PrivateSpace P × (Fin P.m × Fin l → ℝ)) (dual : Fin l × Fin P.m → ℝ) :
    khamisovLagrangian P W primal dual =
      ∑ k : Fin l, P.f k (primal.1 k) 0 +
        ∑ p : Fin l × Fin P.m, dual p *
          (localEqResidual P p.1 (primal.1 p.1) p.2 + (khamisovMatrix W P.m *ᵥ primal.2) p) := rfl

/-- Equivalence between `IsDistSaddlePoint` (`eq:sf-sp:d:m`) and Khamisov's saddle point
(`eq:rf-lg-uf`) when `P.nShared = 0`, `P.h = 0`, `P.mShared = 0`, `P.hShared = 0`, and
`W.IsSymm`. -/
theorem distSaddlePoint_eqOnly_iff_khamisovSaddlePoint {l : ℕ}
    {W : Matrix (Fin l) (Fin l) ℝ} (hW : W.IsSymm) {P : DistributedProgram l}
    (hnS : P.nShared = 0) (hh : P.h = 0) (hmS : P.mShared = 0) (hhS : P.hShared = 0)
    {bx : PrivateSpace P} {tbx : SharedCopies P} {bz by_ : DistDualSpace l P.m P.h}
    {tby : DistDualSpace l P.mShared P.hShared} {tbz : SharedCopies P} :
    IsDistSaddlePoint P W bx tbx bz by_ tby tbz ↔
      bx ∈ privateBoxSet P ∧
      IsSaddlePointOn (privateBoxSet P ×ˢ Set.univ) Set.univ (khamisovLagrangian P W)
        (bx, fun (i, k) ↦ bz k (Sum.inl i)) (fun (k, i) ↦ by_ k (Sum.inl i)) := by
  have : IsEmpty (Fin P.nShared) := ⟨fun i ↦ by have := i.isLt; omega⟩
  have : IsEmpty (Fin P.h) := ⟨fun i ↦ by have := i.isLt; omega⟩
  have : IsEmpty (Fin P.mShared) := ⟨fun i ↦ by have := i.isLt; omega⟩
  have : IsEmpty (Fin P.hShared) := ⟨fun i ↦ by have := i.isLt; omega⟩
  have hlag (bx' : PrivateSpace P) (tbx' : SharedCopies P) (bz' by_' : DistDualSpace l P.m P.h)
      (tby' : DistDualSpace l P.mShared P.hShared) (tbz' : SharedCopies P) :
      distLagrangian P W (bx', tbx', bz') (by_', tby', tbz') =
        khamisovLagrangian P W (bx', fun (i, k) ↦ bz' k (Sum.inl i))
          (fun (k, i) ↦ by_' k (Sum.inl i)) := by
    rw [distLagrangian_def, khamisovLagrangian_def, inner_commAction_comm hW]
    have h0_tbx : tbx' = 0 := Subsingleton.elim _ _
    have h0_tbz : tbz' = 0 := Subsingleton.elim _ _
    have h0_tby : tby' = 0 := Subsingleton.elim _ _
    simp only [h0_tbx, h0_tbz, h0_tby, PiLp.zero_apply, commAction_zero, inner_zero_left,
      inner_zero_right, add_zero, Fintype.sum_prod_type]
    have h1 : ∑ k : Fin l, (P.f k (bx' k) 0 + ⟪by_' k, localResidual P k (bx' k)⟫_ℝ) =
        ∑ k : Fin l, P.f k (bx' k) 0 +
          ∑ k : Fin l, ∑ i : Fin P.m, by_' k (Sum.inl i) * localEqResidual P k (bx' k) i := by
      rw [Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PiLp.inner_apply, Fintype.sum_sum_type]
      simp only [RCLike.inner_apply, conj_trivial, localResidual_inl, Finset.univ_eq_empty,
        Finset.sum_empty, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have h2 : ⟪commAction W bz', by_'⟫_ℝ =
        ∑ k : Fin l, ∑ i : Fin P.m, by_' k (Sum.inl i) *
          (khamisovMatrix W P.m *ᵥ (fun (i', k') ↦ bz' k' (Sum.inl i'))) (k, i) := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PiLp.inner_apply, Fintype.sum_sum_type]
      simp only [RCLike.inner_apply, conj_trivial, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [khamisovMatrix_mulVec_swap, commMatrix_mulVec_apply, commAction_apply_apply]
      simp only [Function.comp_apply, Prod.swap_prod_mk]
    rw [h1, h2]; simp only [mul_add, Finset.sum_add_distrib]; ring
  have hcone_dual (u : DistDualSpace l P.m P.h) : u ∈ distDualCone l P.m P.h :=
    fun _ j ↦ isEmptyElim j
  have hcone_sdual (u : DistDualSpace l P.mShared P.hShared) :
      u ∈ distDualCone l P.mShared P.hShared := fun _ j ↦ isEmptyElim j
  have hbox_s (u : SharedCopies P) : u ∈ sharedCopiesBox P := fun _ i ↦ isEmptyElim i
  rw [isDistSaddlePoint_def]; constructor
  · rintro ⟨⟨hbx, -, -⟩, -, hsaddle⟩
    refine ⟨hbx, fun ⟨bx', z_kham⟩ ⟨hbx', _⟩ y_kham _ ↦ ?_⟩
    let bz' : DistDualSpace l P.m P.h := WithLp.toLp 2 fun k ↦
      WithLp.toLp 2 (Sum.elim (fun i ↦ z_kham (i, k)) isEmptyElim)
    let by_' : DistDualSpace l P.m P.h := WithLp.toLp 2 fun k ↦
      WithLp.toLp 2 (Sum.elim (fun i ↦ y_kham (k, i)) isEmptyElim)
    have hsp := hsaddle (bx', 0, bz') ⟨hbx', hbox_s 0, Set.mem_univ _⟩
      (by_', 0, 0) ⟨hcone_dual by_', hcone_sdual 0, Set.mem_univ _⟩
    rw [hlag, hlag] at hsp; simpa [bz', by_'] using hsp
  · rintro ⟨hbx, hsaddle⟩
    refine ⟨⟨hbx, hbox_s tbx, Set.mem_univ _⟩,
      ⟨hcone_dual by_, hcone_sdual tby, Set.mem_univ _⟩,
      fun ⟨bx', tbx', bz'⟩ ⟨hbx', _, _⟩ ⟨by_', tby', tbz'⟩ _ ↦ ?_⟩
    rw [hlag, hlag]
    exact hsaddle (bx', fun (i, k) ↦ bz' k (Sum.inl i)) ⟨hbx', Set.mem_univ _⟩
      (fun (k, i) ↦ by_' k (Sum.inl i)) (Set.mem_univ _)

end KhamisovComparison

end Papers.arxiv_2203_16686
