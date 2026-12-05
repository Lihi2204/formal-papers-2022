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

public import PaperLib.Analysis.Matrix.PositiveSpectralGap.Basic
public import PaperLib.Analysis.Matrix.PositiveSpectralGap.Kronecker
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.Optimization.PrimalDual.DualDecomposition.Basic
public import PaperLib.Optimization.FirstOrder.Extragradient
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Problem Statement, Box Domains, Smooth Convex Objectives, and Consensus Matrices

Formalization of Sections 2 and 3 of D. Yarmoshik, A. Rogozin, O. O. Khamisov,
P. Dvurechensky, and A. Gasnikov, *Decentralized convex optimization under affine constraints
for power systems control* (`arXiv:2203.16686v1`).

## Main declarations

- **Problem data and Euclidean carrier spaces**: `DistributedProgram`, `PrivateSpace`,
  `SharedSpace`, `SharedCopies`, `constSharedCopies`.
- **Box constraints and componentwise clipping**: `privateBox`, `privateBoxSet`, `sharedBox`,
  `sharedCopiesBox`, `metricProj_privateBox`, `metricProj_sharedBox`.
- **Objectives, affine constraint matrices, residuals, and optimality**: `primalObj`,
  `distPrimalObj`, `localConMatrix`, `localConRhs`, `sharedConMatrix`, `sharedConRhs`,
  `localAdjoint`, `sharedAdjoint`, `matrixChi`, `posPartVec`, `IsCentralizedFeasible`,
  `IsCentralizedOpt`, `IsDistributedFeasible`, `IsDistributedOpt`, and centralized/distributed
  equivalence theorems.
- **Smoothness and convexity assumption**: `HasSmoothConvexObj`,
  `HasSmoothConvexObj.sub_le_inner_grad`.
- **Communication matrices and Kronecker consensus**: `IsCommMatrix`,
  `connected_lapMatrix_isCommMatrix`, `commMatrix`, `commAction`,
  `commAction_eq_zero_iff_const`, `lambdaMinPos_commMatrix`, `l2_opNorm_commMatrix`,
  `lambdaMinPos_mul_norm_sq_le_inner_commAction`, and `exists_commAction_eq_neg_centering`.

## Source correspondence

- Section 2 (`eq:cp:p`, `eq:cpc:p`) and Section 3 (`ass:fk`, `ass:blocks`, spectral notation,
  communication matrix `W`, `eq:boldsymW`), plus Section 4.1 consensus constraint system
  (`eq:cpc:p:W`), of `main.tex` (`arXiv:2203.16686v1`).

## Formalization Notes

In `eq:cpc:p:W` (`main.tex:284-285`), the replicated shared constraints are written with `+ b̃`
and `+ d̃`; they are formalized with `- b̃` and `- d̃` consistent with `eq:cpc:p`
(`main.tex:163-164`) and `eq:sf-sp:d` (`main.tex:300-302`).
-/

@[expose] public section

open Module InnerProductSpace
open scoped BigOperators InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2203_16686

/-! ### 1. Problem Formulation, Box Domains, Clipping, and Optimality -/

section ProblemFormulation

/-- Input data for the decentralized convex optimization problem with private variables `x^k`,
shared variable `x̃`, coupled affine constraints `∑_k (A^k x^k - b^k) = 0` and
`∑_k (C^k x^k - d^k) ≤ 0`, shared affine constraints `Ã x̃ - b̃ = 0` and `C̃ x̃ - d̃ ≤ 0`, and
box domains `X^k = ∏_i [xLo k i, xHi k i]`, `X̃ = ∏_i [xTildeLo i, xTildeHi i]`. -/
@[ext]
structure DistributedProgram (l : ℕ) where
  /-- Dimension `n_k` of agent `k`'s private variable `x^k`. -/
  n : Fin l → ℕ
  /-- Dimension `ñ` of the shared variable `x̃`. -/
  nShared : ℕ
  /-- Number `m` of coupled scalar equality constraints. -/
  m : ℕ
  /-- Number `h` of coupled scalar inequality constraints. -/
  h : ℕ
  /-- Number `m̃` of shared scalar equality constraints. -/
  mShared : ℕ
  /-- Number `h̃` of shared scalar inequality constraints. -/
  hShared : ℕ
  /-- Local objective `f^k(x^k, x̃)` known to agent `k`. -/
  f : ∀ k : Fin l, EuclideanSpace ℝ (Fin (n k)) → EuclideanSpace ℝ (Fin nShared) → ℝ
  /-- Agent `k`'s coupled equality matrix `A^k ∈ ℝ^{m × n_k}`. -/
  A : ∀ k : Fin l, Matrix (Fin m) (Fin (n k)) ℝ
  /-- Agent `k`'s coupled equality vector `b^k ∈ ℝ^m`. -/
  b : Fin l → Fin m → ℝ
  /-- Agent `k`'s coupled inequality matrix `C^k ∈ ℝ^{h × n_k}`. -/
  C : ∀ k : Fin l, Matrix (Fin h) (Fin (n k)) ℝ
  /-- Agent `k`'s coupled inequality vector `d^k ∈ ℝ^h`. -/
  d : Fin l → Fin h → ℝ
  /-- Shared equality matrix `Ã ∈ ℝ^{m̃ × ñ}`. -/
  ATilde : Matrix (Fin mShared) (Fin nShared) ℝ
  /-- Shared equality vector `b̃ ∈ ℝ^{m̃}`. -/
  bTilde : Fin mShared → ℝ
  /-- Shared inequality matrix `C̃ ∈ ℝ^{h̃ × ñ}`. -/
  CTilde : Matrix (Fin hShared) (Fin nShared) ℝ
  /-- Shared inequality vector `d̃ ∈ ℝ^{h̃}`. -/
  dTilde : Fin hShared → ℝ
  /-- Coordinatewise lower bounds `ξ^{k,i}` for `x^k`. -/
  xLo : ∀ k : Fin l, Fin (n k) → ℝ
  /-- Coordinatewise upper bounds `η^{k,i}` for `x^k`. -/
  xHi : ∀ k : Fin l, Fin (n k) → ℝ
  /-- Coordinatewise lower bounds `ξ̃^i` for `x̃`. -/
  xTildeLo : Fin nShared → ℝ
  /-- Coordinatewise upper bounds `η̃^i` for `x̃`. -/
  xTildeHi : Fin nShared → ℝ

variable {l : ℕ}

/-- Stacked private Euclidean space `∏_{k : Fin l} ℝ^{n_k}` with `ℓ₂` product norm. -/
abbrev PrivateSpace (P : DistributedProgram l) : Type :=
  PiLp 2 (fun k : Fin l ↦ EuclideanSpace ℝ (Fin (P.n k)))

/-- Shared Euclidean space `ℝ^{ñ}`. -/
abbrev SharedSpace (P : DistributedProgram l) : Type := EuclideanSpace ℝ (Fin P.nShared)

/-- Replicated shared-variable space `∏_{k : Fin l} ℝ^{ñ}` across agents. -/
abbrev SharedCopies (P : DistributedProgram l) : Type :=
  PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ (Fin P.nShared))

/-- Constant lift of a single shared vector `tx : SharedSpace P` into `SharedCopies P`. -/
def constSharedCopies (P : DistributedProgram l) (tx : SharedSpace P) : SharedCopies P :=
  WithLp.toLp 2 (fun _ : Fin l ↦ tx)

theorem constSharedCopies_def (P : DistributedProgram l) (tx : SharedSpace P) :
    constSharedCopies P tx = WithLp.toLp 2 (fun _ : Fin l ↦ tx) := rfl

@[simp, grind =]
theorem constSharedCopies_apply (P : DistributedProgram l) (tx : SharedSpace P) (k : Fin l) :
    constSharedCopies P tx k = tx := rfl

/-- Norm of `constSharedCopies P tx` equals `√l * ‖tx‖`. -/
theorem norm_constSharedCopies (P : DistributedProgram l) (tx : SharedSpace P) :
    ‖constSharedCopies P tx‖ = Real.sqrt l * ‖tx‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    PiLp.norm_sq_eq_of_L2]
  simp only [constSharedCopies_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg l)]

/-- Local box constraint `X^k = ∏_{i} [xLo k i, xHi k i]` for agent `k`. -/
def privateBox (P : DistributedProgram l) (k : Fin l) : Set (EuclideanSpace ℝ (Fin (P.n k))) :=
  {x | ∀ i, P.xLo k i ≤ x i ∧ x i ≤ P.xHi k i}

theorem privateBox_def (P : DistributedProgram l) (k : Fin l) :
    privateBox P k = {x | ∀ i, P.xLo k i ≤ x i ∧ x i ≤ P.xHi k i} := rfl

@[simp, grind =]
theorem mem_privateBox_iff {P : DistributedProgram l} {k : Fin l}
    {x : EuclideanSpace ℝ (Fin (P.n k))} :
    x ∈ privateBox P k ↔ ∀ i, P.xLo k i ≤ x i ∧ x i ≤ P.xHi k i := Iff.rfl

/-- Product private box `X = ∏_{k} X^k` in `PrivateSpace P`. -/
def privateBoxSet (P : DistributedProgram l) : Set (PrivateSpace P) :=
  Optimization.productSet (privateBox P)

theorem privateBoxSet_def (P : DistributedProgram l) :
    privateBoxSet P = Optimization.productSet (privateBox P) := rfl

@[simp, grind =]
theorem mem_privateBoxSet_iff {P : DistributedProgram l} {bx : PrivateSpace P} :
    bx ∈ privateBoxSet P ↔ ∀ k, bx k ∈ privateBox P k := Iff.rfl

/-- Shared box constraint `X̃ = ∏_{i} [xTildeLo i, xTildeHi i]` in `SharedSpace P`. -/
def sharedBox (P : DistributedProgram l) : Set (SharedSpace P) :=
  {tx | ∀ i, P.xTildeLo i ≤ tx i ∧ tx i ≤ P.xTildeHi i}

theorem sharedBox_def (P : DistributedProgram l) :
    sharedBox P = {tx | ∀ i, P.xTildeLo i ≤ tx i ∧ tx i ≤ P.xTildeHi i} := rfl

@[simp, grind =]
theorem mem_sharedBox_iff {P : DistributedProgram l} {tx : SharedSpace P} :
    tx ∈ sharedBox P ↔ ∀ i, P.xTildeLo i ≤ tx i ∧ tx i ≤ P.xTildeHi i := Iff.rfl

/-- Replicated shared box constraint `X̃^l` in `SharedCopies P`. -/
def sharedCopiesBox (P : DistributedProgram l) : Set (SharedCopies P) :=
  Optimization.productSet (fun _ : Fin l ↦ sharedBox P)

theorem sharedCopiesBox_def (P : DistributedProgram l) :
    sharedCopiesBox P = Optimization.productSet (fun _ : Fin l ↦ sharedBox P) := rfl

@[simp, grind =]
theorem mem_sharedCopiesBox_iff {P : DistributedProgram l} {tbx : SharedCopies P} :
    tbx ∈ sharedCopiesBox P ↔ ∀ k, tbx k ∈ sharedBox P := Iff.rfl

theorem constSharedCopies_mem_sharedCopiesBox_iff {P : DistributedProgram l} [NeZero l]
    {tx : SharedSpace P} : constSharedCopies P tx ∈ sharedCopiesBox P ↔ tx ∈ sharedBox P := by
  simp only [mem_sharedCopiesBox_iff, constSharedCopies_apply]
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

private lemma isClosed_box {d : ℕ} (lo hi : Fin d → ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ i, lo i ≤ x i ∧ x i ≤ hi i} := by
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun i ↦ (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
    (isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const)

private lemma convex_box {d : ℕ} (lo hi : Fin d → ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) | ∀ i, lo i ≤ x i ∧ x i ≤ hi i} := by
  intro x hx y hy a b ha hb hab i
  have hx' := hx i; have hy' := hy i
  change lo i ≤ (a • x + b • y) i ∧ (a • x + b • y) i ≤ hi i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by calc lo i = a * lo i + b * lo i := by rw [← add_mul, hab, one_mul]
      _ ≤ a * x i + b * y i :=
        add_le_add (mul_le_mul_of_nonneg_left hx'.1 ha) (mul_le_mul_of_nonneg_left hy'.1 hb),
    by calc a * x i + b * y i ≤ a * hi i + b * hi i :=
        add_le_add (mul_le_mul_of_nonneg_left hx'.2 ha) (mul_le_mul_of_nonneg_left hy'.2 hb)
      _ = hi i := by rw [← add_mul, hab, one_mul]⟩

private lemma isCompact_box {d : ℕ} (lo hi : Fin d → ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin d) | ∀ i, lo i ≤ x i ∧ x i ≤ hi i} := by
  have himg : {x : EuclideanSpace ℝ (Fin d) | ∀ i, lo i ≤ x i ∧ x i ≤ hi i} =
      (EuclideanSpace.equiv (Fin d) ℝ).symm ''
        {v : Fin d → ℝ | ∀ i, v i ∈ Set.Icc (lo i) (hi i)} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨x.ofLp, h, rfl⟩, fun ⟨v, hv, hvx⟩ ↦ hvx ▸ hv⟩
  rw [himg]
  exact (isCompact_pi_infinite fun i ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

/-- Every local box `privateBox P k` is closed. -/
theorem isClosed_privateBox (P : DistributedProgram l) (k : Fin l) :
    IsClosed (privateBox P k) := isClosed_box (P.xLo k) (P.xHi k)

/-- Every local box `privateBox P k` is convex. -/
theorem convex_privateBox (P : DistributedProgram l) (k : Fin l) :
    Convex ℝ (privateBox P k) := convex_box (P.xLo k) (P.xHi k)

/-- Every local box `privateBox P k` is compact. -/
theorem isCompact_privateBox (P : DistributedProgram l) (k : Fin l) :
    IsCompact (privateBox P k) := isCompact_box (P.xLo k) (P.xHi k)

/-- The product private box `privateBoxSet P` is closed. -/
theorem isClosed_privateBoxSet (P : DistributedProgram l) :
    IsClosed (privateBoxSet P) := Optimization.isClosed_productSet (isClosed_privateBox P)

/-- The product private box `privateBoxSet P` is convex. -/
theorem convex_privateBoxSet (P : DistributedProgram l) :
    Convex ℝ (privateBoxSet P) := Optimization.convex_productSet (convex_privateBox P)

/-- The product private box `privateBoxSet P` is compact. -/
theorem isCompact_privateBoxSet (P : DistributedProgram l) :
    IsCompact (privateBoxSet P) := by
  have himg : privateBoxSet P = (PiLp.homeomorph 2 (fun k ↦ EuclideanSpace ℝ (Fin (P.n k)))).symm ''
      {v : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) | ∀ k, v k ∈ privateBox P k} := by
    ext x; simp only [mem_privateBoxSet_iff, Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun h ↦ ⟨x.ofLp, h, rfl⟩, fun ⟨v, hv, hvx⟩ ↦ hvx ▸ hv⟩
  rw [himg]
  exact (isCompact_pi_infinite fun k ↦ isCompact_privateBox P k).image
    (PiLp.homeomorph 2 _).symm.continuous

/-- The shared box `sharedBox P` is closed. -/
theorem isClosed_sharedBox (P : DistributedProgram l) :
    IsClosed (sharedBox P) := isClosed_box P.xTildeLo P.xTildeHi

/-- The shared box `sharedBox P` is convex. -/
theorem convex_sharedBox (P : DistributedProgram l) :
    Convex ℝ (sharedBox P) := convex_box P.xTildeLo P.xTildeHi

/-- The shared box `sharedBox P` is compact. -/
theorem isCompact_sharedBox (P : DistributedProgram l) :
    IsCompact (sharedBox P) := isCompact_box P.xTildeLo P.xTildeHi

/-- The replicated shared box `sharedCopiesBox P` is closed. -/
theorem isClosed_sharedCopiesBox (P : DistributedProgram l) :
    IsClosed (sharedCopiesBox P) := Optimization.isClosed_productSet fun _ ↦ isClosed_sharedBox P

/-- The replicated shared box `sharedCopiesBox P` is convex. -/
theorem convex_sharedCopiesBox (P : DistributedProgram l) :
    Convex ℝ (sharedCopiesBox P) := Optimization.convex_productSet fun _ ↦ convex_sharedBox P

/-- Nonemptiness criterion for `privateBox P k`. -/
theorem nonempty_privateBox_iff {P : DistributedProgram l} {k : Fin l} :
    (privateBox P k).Nonempty ↔ ∀ i, P.xLo k i ≤ P.xHi k i :=
  ⟨fun ⟨_, hx⟩ i ↦ (hx i).1.trans (hx i).2,
    fun h ↦ ⟨WithLp.toLp 2 (P.xLo k), fun i ↦ ⟨le_rfl, h i⟩⟩⟩

/-- Nonemptiness criterion for `sharedBox P`. -/
theorem nonempty_sharedBox_iff {P : DistributedProgram l} :
    (sharedBox P).Nonempty ↔ ∀ i, P.xTildeLo i ≤ P.xTildeHi i :=
  ⟨fun ⟨_, htx⟩ i ↦ (htx i).1.trans (htx i).2,
    fun h ↦ ⟨WithLp.toLp 2 P.xTildeLo, fun i ↦ ⟨le_rfl, h i⟩⟩⟩

private lemma metricProj_box_eq {d : ℕ} {lo hi : Fin d → ℝ} (hle : ∀ i, lo i ≤ hi i)
    (x : EuclideanSpace ℝ (Fin d)) :
    Optimization.metricProj {z : EuclideanSpace ℝ (Fin d) | ∀ i, lo i ≤ z i ∧ z i ≤ hi i} x =
      WithLp.toLp 2 (fun i ↦ max (lo i) (min (hi i) (x i))) := by
  symm
  rw [Optimization.eq_metricProj_iff ⟨WithLp.toLp 2 lo, fun i ↦ ⟨le_rfl, hle i⟩⟩
    (isClosed_box lo hi) (convex_box lo hi)]
  refine ⟨fun i ↦ ⟨le_max_left _ _, max_le (hle i) (min_le_left _ _)⟩, fun y hy ↦ ?_⟩
  rw [PiLp.inner_apply]; apply Finset.sum_nonpos; intro i _
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  have hyi := hy i
  change (y.ofLp i - max (lo i) (min (hi i) (x i))) * (x i - max (lo i) (min (hi i) (x i))) ≤ 0
  rcases le_total (x i) (lo i) with h1 | h1
  · have hm : max (lo i) (min (hi i) (x i)) = lo i := by
      rw [min_eq_right (h1.trans (hle i)), max_eq_left h1]
    rw [hm]; nlinarith [hyi.1]
  · rcases le_total (x i) (hi i) with h2 | h2
    · have hm : max (lo i) (min (hi i) (x i)) = x i := by
        rw [min_eq_right h2, max_eq_right h1]
      rw [hm, sub_self, mul_zero]
    · have hm : max (lo i) (min (hi i) (x i)) = hi i := by
        rw [min_eq_left h2, max_eq_right (hle i)]
      rw [hm]; nlinarith [hyi.2]

/-- Metric projection onto `privateBox P k` is coordinatewise clipping `[xLo k i, xHi k i]`. -/
theorem metricProj_privateBox {P : DistributedProgram l} {k : Fin l}
    (hle : ∀ i, P.xLo k i ≤ P.xHi k i) (x : EuclideanSpace ℝ (Fin (P.n k))) :
    Optimization.metricProj (privateBox P k) x =
      WithLp.toLp 2 (fun i ↦ max (P.xLo k i) (min (P.xHi k i) (x i))) :=
  metricProj_box_eq hle x

/-- Metric projection onto `sharedBox P` is coordinatewise clipping `[xTildeLo i, xTildeHi i]`. -/
theorem metricProj_sharedBox {P : DistributedProgram l}
    (hle : ∀ i, P.xTildeLo i ≤ P.xTildeHi i) (tx : SharedSpace P) :
    Optimization.metricProj (sharedBox P) tx =
      WithLp.toLp 2 (fun i ↦ max (P.xTildeLo i) (min (P.xTildeHi i) (tx i))) :=
  metricProj_box_eq hle tx

/-- Centralized primal objective `∑_{k} f^k(x^k, x̃)`. -/
def primalObj (P : DistributedProgram l) (bx : PrivateSpace P) (tx : SharedSpace P) : ℝ :=
  ∑ k : Fin l, P.f k (bx k) tx

theorem primalObj_def (P : DistributedProgram l) (bx : PrivateSpace P) (tx : SharedSpace P) :
    primalObj P bx tx = ∑ k : Fin l, P.f k (bx k) tx := rfl

/-- Distributed primal objective `∑_{k} f^k(x^k, x̃^k)` with agent-local shared copies. -/
def distPrimalObj (P : DistributedProgram l) (bx : PrivateSpace P) (tbx : SharedCopies P) : ℝ :=
  ∑ k : Fin l, P.f k (bx k) (tbx k)

theorem distPrimalObj_def (P : DistributedProgram l) (bx : PrivateSpace P) (tbx : SharedCopies P) :
    distPrimalObj P bx tbx = ∑ k : Fin l, P.f k (bx k) (tbx k) := rfl

@[simp]
theorem distPrimalObj_constSharedCopies (P : DistributedProgram l) (bx : PrivateSpace P)
    (tx : SharedSpace P) : distPrimalObj P bx (constSharedCopies P tx) = primalObj P bx tx := by
  simp [distPrimalObj_def, primalObj_def]

/-- Local equality residual `A^k x^k - b^k` for agent `k`. -/
def localEqResidual (P : DistributedProgram l) (k : Fin l) (x : EuclideanSpace ℝ (Fin (P.n k))) :
    Fin P.m → ℝ := P.A k *ᵥ x.ofLp - P.b k

theorem localEqResidual_def (P : DistributedProgram l) (k : Fin l)
    (x : EuclideanSpace ℝ (Fin (P.n k))) : localEqResidual P k x = P.A k *ᵥ x.ofLp - P.b k := rfl

/-- Local inequality residual `C^k x^k - d^k` for agent `k`. -/
def localIneqResidual (P : DistributedProgram l) (k : Fin l) (x : EuclideanSpace ℝ (Fin (P.n k))) :
    Fin P.h → ℝ := P.C k *ᵥ x.ofLp - P.d k

theorem localIneqResidual_def (P : DistributedProgram l) (k : Fin l)
    (x : EuclideanSpace ℝ (Fin (P.n k))) : localIneqResidual P k x = P.C k *ᵥ x.ofLp - P.d k := rfl

/-- Coupled equality residual `∑_k (A^k x^k - b^k)`. -/
def coupledEqResidual (P : DistributedProgram l) (bx : PrivateSpace P) : Fin P.m → ℝ :=
  ∑ k : Fin l, localEqResidual P k (bx k)

theorem coupledEqResidual_def (P : DistributedProgram l) (bx : PrivateSpace P) :
    coupledEqResidual P bx = ∑ k : Fin l, localEqResidual P k (bx k) := rfl

/-- Coupled inequality residual `∑_k (C^k x^k - d^k)`. -/
def coupledIneqResidual (P : DistributedProgram l) (bx : PrivateSpace P) : Fin P.h → ℝ :=
  ∑ k : Fin l, localIneqResidual P k (bx k)

theorem coupledIneqResidual_def (P : DistributedProgram l) (bx : PrivateSpace P) :
    coupledIneqResidual P bx = ∑ k : Fin l, localIneqResidual P k (bx k) := rfl

/-- Shared equality residual `Ã x̃ - b̃`. -/
def sharedEqResidual (P : DistributedProgram l) (tx : SharedSpace P) : Fin P.mShared → ℝ :=
  P.ATilde *ᵥ tx.ofLp - P.bTilde

theorem sharedEqResidual_def (P : DistributedProgram l) (tx : SharedSpace P) :
    sharedEqResidual P tx = P.ATilde *ᵥ tx.ofLp - P.bTilde := rfl

/-- Shared inequality residual `C̃ x̃ - d̃`. -/
def sharedIneqResidual (P : DistributedProgram l) (tx : SharedSpace P) : Fin P.hShared → ℝ :=
  P.CTilde *ᵥ tx.ofLp - P.dTilde

theorem sharedIneqResidual_def (P : DistributedProgram l) (tx : SharedSpace P) :
    sharedIneqResidual P tx = P.CTilde *ᵥ tx.ofLp - P.dTilde := rfl

/-- Stacked local constraint matrix `(A^k; C^k)` in `ℝ^{(m + h) × n_k}` (`(A^{k⊤}, C^{k⊤})ᵀ`). -/
def localConMatrix (P : DistributedProgram l) (k : Fin l) :
    Matrix (Fin P.m ⊕ Fin P.h) (Fin (P.n k)) ℝ :=
  Matrix.of (Sum.elim (P.A k) (P.C k))

theorem localConMatrix_def (P : DistributedProgram l) (k : Fin l) :
    localConMatrix P k = Matrix.of (Sum.elim (P.A k) (P.C k)) := rfl

@[simp]
theorem localConMatrix_inl (P : DistributedProgram l) (k : Fin l) (i : Fin P.m)
    (j : Fin (P.n k)) : localConMatrix P k (Sum.inl i) j = P.A k i j := rfl

@[simp]
theorem localConMatrix_inr (P : DistributedProgram l) (k : Fin l) (i : Fin P.h)
    (j : Fin (P.n k)) : localConMatrix P k (Sum.inr i) j = P.C k i j := rfl

/-- Stacked local right-hand side `(b^k, d^k)` in `ℝ^{m + h}`. -/
def localConRhs (P : DistributedProgram l) (k : Fin l) :
    EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h) :=
  WithLp.toLp 2 (Sum.elim (P.b k) (P.d k))

theorem localConRhs_def (P : DistributedProgram l) (k : Fin l) :
    localConRhs P k = WithLp.toLp 2 (Sum.elim (P.b k) (P.d k)) := rfl

/-- Stacked coupled constraint matrix `(A; C)` across all agents `(k, j)`. -/
def coupledConMatrix (P : DistributedProgram l) :
    Matrix (Fin P.m ⊕ Fin P.h) (Σ k : Fin l, Fin (P.n k)) ℝ :=
  Matrix.of fun r p ↦ localConMatrix P p.1 r p.2

theorem coupledConMatrix_def (P : DistributedProgram l) :
    coupledConMatrix P = Matrix.of fun r p ↦ localConMatrix P p.1 r p.2 := rfl

@[simp]
theorem coupledConMatrix_apply (P : DistributedProgram l) (r : Fin P.m ⊕ Fin P.h)
    (p : Σ k : Fin l, Fin (P.n k)) :
    coupledConMatrix P r p = localConMatrix P p.1 r p.2 := rfl

/-- Stacked shared constraint matrix `(Ã; C̃)` in `ℝ^{(m̃ + h̃) × ñ}` (`(Ãᵀ, C̃ᵀ)ᵀ`). -/
def sharedConMatrix (P : DistributedProgram l) :
    Matrix (Fin P.mShared ⊕ Fin P.hShared) (Fin P.nShared) ℝ :=
  Matrix.of (Sum.elim P.ATilde P.CTilde)

theorem sharedConMatrix_def (P : DistributedProgram l) :
    sharedConMatrix P = Matrix.of (Sum.elim P.ATilde P.CTilde) := rfl

@[simp]
theorem sharedConMatrix_inl (P : DistributedProgram l) (i : Fin P.mShared) (j : Fin P.nShared) :
    sharedConMatrix P (Sum.inl i) j = P.ATilde i j := rfl

@[simp]
theorem sharedConMatrix_inr (P : DistributedProgram l) (i : Fin P.hShared) (j : Fin P.nShared) :
    sharedConMatrix P (Sum.inr i) j = P.CTilde i j := rfl

/-- Stacked shared right-hand side `(b̃, d̃)` in `ℝ^{m̃ + h̃}`. -/
def sharedConRhs (P : DistributedProgram l) :
    EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared) :=
  WithLp.toLp 2 (Sum.elim P.bTilde P.dTilde)

theorem sharedConRhs_def (P : DistributedProgram l) :
    sharedConRhs P = WithLp.toLp 2 (Sum.elim P.bTilde P.dTilde) := rfl

/-- Effective condition number `χ(M) = σ_max(M) / σ_min^+(M)` on `(ker M)ᗮ` (`main.tex:203`). -/
noncomputable def matrixChi {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) : ℝ :=
  ‖M‖ / M.minPosSingularValue

theorem matrixChi_def {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) :
    matrixChi M = ‖M‖ / M.minPosSingularValue := rfl

/-- Coordinatewise positive-part Euclidean vector `(max (v i) 0)_i` for inequality violations. -/
def posPartVec {ι : Type*} (v : ι → ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ max (v i) 0)

theorem posPartVec_def {ι : Type*} (v : ι → ℝ) :
    posPartVec v = WithLp.toLp 2 (fun i ↦ max (v i) 0) := rfl

@[simp, grind =]
theorem posPartVec_apply {ι : Type*} (v : ι → ℝ) (i : ι) :
    posPartVec v i = max (v i) 0 := rfl

/-- `posPartVec v = 0` if and only if `v i ≤ 0` for every coordinate `i`. -/
theorem posPartVec_eq_zero_iff {ι : Type*} {v : ι → ℝ} :
    posPartVec v = 0 ↔ ∀ i, v i ≤ 0 := by
  constructor
  · intro h i
    have hi := congr_fun (congrArg WithLp.ofLp h) i
    simp only [posPartVec_apply, PiLp.zero_apply] at hi
    exact (le_max_left (v i) 0).trans hi.le
  · intro h; ext i; simp [max_eq_right (h i)]

/-- Stacked local residual `(A^k x^k - b^k, C^k x^k - d^k)` in `ℝ^{m + h}`. -/
def localResidual (P : DistributedProgram l) (k : Fin l) (x : EuclideanSpace ℝ (Fin (P.n k))) :
    EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h) :=
  WithLp.toLp 2 (Sum.elim (localEqResidual P k x) (localIneqResidual P k x))

theorem localResidual_def (P : DistributedProgram l) (k : Fin l)
    (x : EuclideanSpace ℝ (Fin (P.n k))) :
    localResidual P k x =
      WithLp.toLp 2 (Sum.elim (localEqResidual P k x) (localIneqResidual P k x)) := rfl

@[simp, grind =]
theorem localResidual_inl (P : DistributedProgram l) (k : Fin l)
    (x : EuclideanSpace ℝ (Fin (P.n k))) (i : Fin P.m) :
    localResidual P k x (Sum.inl i) = localEqResidual P k x i := rfl

@[simp, grind =]
theorem localResidual_inr (P : DistributedProgram l) (k : Fin l)
    (x : EuclideanSpace ℝ (Fin (P.n k))) (j : Fin P.h) :
    localResidual P k x (Sum.inr j) = localIneqResidual P k x j := rfl

/-- Matrix-operator representation
`localResidual P k x = (localConMatrix P k) x - localConRhs P k`. -/
theorem localResidual_eq_toEuclideanLin_sub (P : DistributedProgram l) (k : Fin l)
    (x : EuclideanSpace ℝ (Fin (P.n k))) :
    localResidual P k x = (localConMatrix P k).toEuclideanLin x - localConRhs P k := by
  ext (i | j) <;> {
    simp only [localResidual_def, localConMatrix_def, localConRhs_def, localEqResidual_def,
      localIneqResidual_def, PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec]
    rfl }

/-- Stacked coupled residual `∑_k (A^k x^k - b^k, C^k x^k - d^k)` in `ℝ^{m + h}`. -/
def coupledResidual (P : DistributedProgram l) (bx : PrivateSpace P) :
    EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h) := ∑ k : Fin l, localResidual P k (bx k)

theorem coupledResidual_def (P : DistributedProgram l) (bx : PrivateSpace P) :
    coupledResidual P bx = ∑ k : Fin l, localResidual P k (bx k) := rfl

@[simp, grind =]
theorem coupledResidual_inl (P : DistributedProgram l) (bx : PrivateSpace P) (i : Fin P.m) :
    coupledResidual P bx (Sum.inl i) = coupledEqResidual P bx i := by
  simp [coupledResidual_def, coupledEqResidual_def, Finset.sum_apply, WithLp.ofLp_sum]

@[simp, grind =]
theorem coupledResidual_inr (P : DistributedProgram l) (bx : PrivateSpace P) (j : Fin P.h) :
    coupledResidual P bx (Sum.inr j) = coupledIneqResidual P bx j := by
  simp [coupledResidual_def, coupledIneqResidual_def, Finset.sum_apply, WithLp.ofLp_sum]

/-- Stacked shared residual `(Ã x̃ - b̃, C̃ x̃ - d̃)` in `ℝ^{m̃ + h̃}`. -/
def sharedResidual (P : DistributedProgram l) (tx : SharedSpace P) :
    EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared) :=
  WithLp.toLp 2 (Sum.elim (sharedEqResidual P tx) (sharedIneqResidual P tx))

theorem sharedResidual_def (P : DistributedProgram l) (tx : SharedSpace P) :
    sharedResidual P tx =
      WithLp.toLp 2 (Sum.elim (sharedEqResidual P tx) (sharedIneqResidual P tx)) := rfl

@[simp, grind =]
theorem sharedResidual_inl (P : DistributedProgram l) (tx : SharedSpace P) (i : Fin P.mShared) :
    sharedResidual P tx (Sum.inl i) = sharedEqResidual P tx i := rfl

@[simp, grind =]
theorem sharedResidual_inr (P : DistributedProgram l) (tx : SharedSpace P) (j : Fin P.hShared) :
    sharedResidual P tx (Sum.inr j) = sharedIneqResidual P tx j := rfl

/-- Matrix-operator representation
`sharedResidual P tx = (sharedConMatrix P) tx - sharedConRhs P`. -/
theorem sharedResidual_eq_toEuclideanLin_sub (P : DistributedProgram l) (tx : SharedSpace P) :
    sharedResidual P tx = (sharedConMatrix P).toEuclideanLin tx - sharedConRhs P := by
  ext (i | j) <;> {
    simp only [sharedResidual_def, sharedConMatrix_def, sharedConRhs_def, sharedEqResidual_def,
      sharedIneqResidual_def, PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec]
    rfl }

/-- Local constraint adjoint `(A^{k⊤}, C^{k⊤}) y^k` in `ℝ^{n_k}`. -/
noncomputable def localAdjoint (P : DistributedProgram l) (k : Fin l)
    (y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)) : EuclideanSpace ℝ (Fin (P.n k)) :=
  (localConMatrix P k)ᵀ.toEuclideanLin y

theorem localAdjoint_def (P : DistributedProgram l) (k : Fin l)
    (y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)) :
    localAdjoint P k y = (localConMatrix P k)ᵀ.toEuclideanLin y := rfl

@[simp]
theorem localAdjoint_zero (P : DistributedProgram l) (k : Fin l) : localAdjoint P k 0 = 0 :=
  map_zero _

theorem localAdjoint_sub (P : DistributedProgram l) (k : Fin l)
    (y₁ y₂ : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)) :
    localAdjoint P k (y₁ - y₂) = localAdjoint P k y₁ - localAdjoint P k y₂ := map_sub _ y₁ y₂

/-- Norm bound `‖localAdjoint P k y‖ ≤ ‖(localConMatrix P k)ᵀ‖ * ‖y‖`. -/
theorem norm_localAdjoint_le (P : DistributedProgram l) (k : Fin l)
    (y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)) :
    ‖localAdjoint P k y‖ ≤ ‖(localConMatrix P k)ᵀ‖ * ‖y‖ :=
  ((localConMatrix P k)ᵀ).l2_opNorm_mulVec y

/-- Shared constraint adjoint `(Ãᵀ, C̃ᵀ) ỹ` in `ℝ^{ñ}`. -/
noncomputable def sharedAdjoint (P : DistributedProgram l)
    (ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)) : SharedSpace P :=
  (sharedConMatrix P)ᵀ.toEuclideanLin ty

theorem sharedAdjoint_def (P : DistributedProgram l)
    (ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)) :
    sharedAdjoint P ty = (sharedConMatrix P)ᵀ.toEuclideanLin ty := rfl

@[simp]
theorem sharedAdjoint_zero (P : DistributedProgram l) : sharedAdjoint P 0 = 0 := map_zero _

theorem sharedAdjoint_sub (P : DistributedProgram l)
    (ty₁ ty₂ : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)) :
    sharedAdjoint P (ty₁ - ty₂) = sharedAdjoint P ty₁ - sharedAdjoint P ty₂ := map_sub _ ty₁ ty₂

theorem sharedAdjoint_smul (P : DistributedProgram l) (c : ℝ)
    (ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)) :
    sharedAdjoint P (c • ty) = c • sharedAdjoint P ty := map_smul _ c ty

/-- Norm bound `‖sharedAdjoint P ty‖ ≤ ‖(sharedConMatrix P)ᵀ‖ * ‖ty‖`. -/
theorem norm_sharedAdjoint_le (P : DistributedProgram l)
    (ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)) :
    ‖sharedAdjoint P ty‖ ≤ ‖(sharedConMatrix P)ᵀ‖ * ‖ty‖ :=
  ((sharedConMatrix P)ᵀ).l2_opNorm_mulVec ty

private lemma sum_affine_sub_mul_eq {d r : ℕ} (M : Matrix (Fin d) (Fin r) ℝ) (b : Fin d → ℝ)
    (x' x : Fin r → ℝ) (y : Fin d → ℝ) :
    ∑ i : Fin d, ((∑ j : Fin r, M i j * x' j - b i) - (∑ j : Fin r, M i j * x j - b i)) * y i =
      ∑ j : Fin r, (x' j - x j) * ∑ i : Fin d, y i * M i j := by
  calc ∑ i : Fin d, ((∑ j : Fin r, M i j * x' j - b i) -
          (∑ j : Fin r, M i j * x j - b i)) * y i
      = ∑ i : Fin d, ∑ j : Fin r, y i * M i j * (x' j - x j) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ j : Fin r, (x' j - x j) * ∑ i : Fin d, y i * M i j := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Adjoint pairing identity `⟪y, localResidual P k x'⟫ - ⟪y, localResidual P k x⟫ =
⟪localAdjoint P k y, x' - x⟫`. -/
theorem localResidual_inner_sub (P : DistributedProgram l)
    (y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)) (k : Fin l)
    (x' x : EuclideanSpace ℝ (Fin (P.n k))) :
    ⟪y, localResidual P k x'⟫_ℝ - ⟪y, localResidual P k x⟫_ℝ =
      ⟪localAdjoint P k y, x' - x⟫_ℝ := by
  rw [← inner_sub_right, PiLp.inner_apply, Fintype.sum_sum_type, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, localResidual_inl,
    localResidual_inr, localEqResidual_def, localIneqResidual_def, Pi.sub_apply,
    localAdjoint_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Fintype.sum_sum_type, localConMatrix_inl, localConMatrix_inr]
  rw [sum_affine_sub_mul_eq (P.A k) (P.b k) x' x (fun i ↦ y (Sum.inl i)),
    sum_affine_sub_mul_eq (P.C k) (P.d k) x' x (fun i ↦ y (Sum.inr i)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    have h1 : ∑ i : Fin P.m, y (Sum.inl i) * P.A k i j =
        ∑ i : Fin P.m, P.A k i j * y (Sum.inl i) := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h2 : ∑ i : Fin P.h, y (Sum.inr i) * P.C k i j =
        ∑ i : Fin P.h, P.C k i j * y (Sum.inr i) := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h1, h2]; ring

/-- Adjoint pairing identity `⟪ty, sharedResidual P tx'⟫ - ⟪ty, sharedResidual P tx⟫ =
⟪sharedAdjoint P ty, tx' - tx⟫`. -/
theorem sharedResidual_inner_sub (P : DistributedProgram l)
    (ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)) (tx' tx : SharedSpace P) :
    ⟪ty, sharedResidual P tx'⟫_ℝ - ⟪ty, sharedResidual P tx⟫_ℝ =
      ⟪sharedAdjoint P ty, tx' - tx⟫_ℝ := by
  rw [← inner_sub_right, PiLp.inner_apply, Fintype.sum_sum_type, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, sharedResidual_inl,
    sharedResidual_inr, sharedEqResidual_def, sharedIneqResidual_def, Pi.sub_apply,
    sharedAdjoint_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Fintype.sum_sum_type, sharedConMatrix_inl, sharedConMatrix_inr]
  rw [sum_affine_sub_mul_eq P.ATilde P.bTilde tx' tx (fun i ↦ ty (Sum.inl i)),
    sum_affine_sub_mul_eq P.CTilde P.dTilde tx' tx (fun i ↦ ty (Sum.inr i)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    have h1 : ∑ i : Fin P.mShared, ty (Sum.inl i) * P.ATilde i j =
        ∑ i : Fin P.mShared, P.ATilde i j * ty (Sum.inl i) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h2 : ∑ i : Fin P.hShared, ty (Sum.inr i) * P.CTilde i j =
        ∑ i : Fin P.hShared, P.CTilde i j * ty (Sum.inr i) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h1, h2]; ring

/-- Centralized feasibility for the constrained problem `(eq:cpc:p)` with Assumption 2 box
domains `X^k`, `X̃`. -/
def IsCentralizedFeasible (P : DistributedProgram l) (bx : PrivateSpace P)
    (tx : SharedSpace P) : Prop :=
  bx ∈ privateBoxSet P ∧ tx ∈ sharedBox P ∧ coupledEqResidual P bx = 0 ∧
    (∀ j, coupledIneqResidual P bx j ≤ 0) ∧ sharedEqResidual P tx = 0 ∧
    (∀ j, sharedIneqResidual P tx j ≤ 0)

theorem isCentralizedFeasible_def (P : DistributedProgram l) (bx : PrivateSpace P)
    (tx : SharedSpace P) :
    IsCentralizedFeasible P bx tx ↔ bx ∈ privateBoxSet P ∧ tx ∈ sharedBox P ∧
      coupledEqResidual P bx = 0 ∧ (∀ j, coupledIneqResidual P bx j ≤ 0) ∧
      sharedEqResidual P tx = 0 ∧ (∀ j, sharedIneqResidual P tx j ≤ 0) := Iff.rfl

/-- Centralized global optimality for `(eq:cpc:p)`. -/
def IsCentralizedOpt (P : DistributedProgram l) (bx : PrivateSpace P) (tx : SharedSpace P) :
    Prop :=
  IsCentralizedFeasible P bx tx ∧
    ∀ bx' tx', IsCentralizedFeasible P bx' tx' → primalObj P bx tx ≤ primalObj P bx' tx'

theorem isCentralizedOpt_def (P : DistributedProgram l) (bx : PrivateSpace P)
    (tx : SharedSpace P) :
    IsCentralizedOpt P bx tx ↔ IsCentralizedFeasible P bx tx ∧
      ∀ bx' tx', IsCentralizedFeasible P bx' tx' → primalObj P bx tx ≤ primalObj P bx' tx' :=
  Iff.rfl

/-- Distributed feasibility for the consensus-constrained reformulation `(eq:cpc:p:W)`. -/
def IsDistributedFeasible (P : DistributedProgram l) (bx : PrivateSpace P)
    (tbx : SharedCopies P) : Prop :=
  bx ∈ privateBoxSet P ∧ tbx ∈ sharedCopiesBox P ∧ (∀ k₁ k₂, tbx k₁ = tbx k₂) ∧
    coupledEqResidual P bx = 0 ∧ (∀ j, coupledIneqResidual P bx j ≤ 0) ∧
    (∀ k, sharedEqResidual P (tbx k) = 0) ∧ (∀ k j, sharedIneqResidual P (tbx k) j ≤ 0)

theorem isDistributedFeasible_def (P : DistributedProgram l) (bx : PrivateSpace P)
    (tbx : SharedCopies P) :
    IsDistributedFeasible P bx tbx ↔ bx ∈ privateBoxSet P ∧ tbx ∈ sharedCopiesBox P ∧
      (∀ k₁ k₂, tbx k₁ = tbx k₂) ∧ coupledEqResidual P bx = 0 ∧
      (∀ j, coupledIneqResidual P bx j ≤ 0) ∧ (∀ k, sharedEqResidual P (tbx k) = 0) ∧
      (∀ k j, sharedIneqResidual P (tbx k) j ≤ 0) := Iff.rfl

/-- Distributed global optimality for `(eq:cpc:p:W)`. -/
def IsDistributedOpt (P : DistributedProgram l) (bx : PrivateSpace P)
    (tbx : SharedCopies P) : Prop :=
  IsDistributedFeasible P bx tbx ∧
    ∀ bx' tbx', IsDistributedFeasible P bx' tbx' → distPrimalObj P bx tbx ≤ distPrimalObj P bx' tbx'

theorem isDistributedOpt_def (P : DistributedProgram l) (bx : PrivateSpace P)
    (tbx : SharedCopies P) :
    IsDistributedOpt P bx tbx ↔ IsDistributedFeasible P bx tbx ∧
      ∀ bx' tbx', IsDistributedFeasible P bx' tbx' →
        distPrimalObj P bx tbx ≤ distPrimalObj P bx' tbx' := Iff.rfl

/-- Equivalence between centralized feasibility and distributed feasibility of the constant lift
for `l ≥ 1`. -/
theorem isCentralizedFeasible_iff_isDistributedFeasible_const [NeZero l]
    (P : DistributedProgram l) (bx : PrivateSpace P) (tx : SharedSpace P) :
    IsCentralizedFeasible P bx tx ↔ IsDistributedFeasible P bx (constSharedCopies P tx) := by
  rw [isCentralizedFeasible_def, isDistributedFeasible_def]
  simp only [constSharedCopies_mem_sharedCopiesBox_iff, constSharedCopies_apply, implies_true,
    true_and]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, fun _ ↦ h5, fun _ ↦ h6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5 0, h6 0⟩⟩

/-- Equivalence between distributed feasibility and consensus plus centralized feasibility for
`l ≥ 1`. -/
theorem isDistributedFeasible_iff_const_isCentralizedFeasible [NeZero l]
    (P : DistributedProgram l) (bx : PrivateSpace P) (tbx : SharedCopies P) :
    IsDistributedFeasible P bx tbx ↔
      tbx = constSharedCopies P (tbx 0) ∧ IsCentralizedFeasible P bx (tbx 0) := by
  constructor
  · intro h
    have hconst : tbx = constSharedCopies P (tbx 0) :=
      WithLp.ofLp_injective 2 (funext fun k ↦ h.2.2.1 k 0)
    rw [hconst] at h
    exact ⟨hconst, (isCentralizedFeasible_iff_isDistributedFeasible_const P bx (tbx 0)).mpr h⟩
  · rintro ⟨hconst, hfeas⟩; rw [hconst]
    exact (isCentralizedFeasible_iff_isDistributedFeasible_const P bx (tbx 0)).mp hfeas

/-- Equivalence between centralized optimality and distributed optimality of the constant lift for
`l ≥ 1`. -/
theorem isCentralizedOpt_iff_isDistributedOpt_const [NeZero l] (P : DistributedProgram l)
    (bx : PrivateSpace P) (tx : SharedSpace P) :
    IsCentralizedOpt P bx tx ↔ IsDistributedOpt P bx (constSharedCopies P tx) := by
  rw [isCentralizedOpt_def, isDistributedOpt_def,
    ← isCentralizedFeasible_iff_isDistributedFeasible_const]
  refine and_congr_right fun _ ↦ ⟨fun h bx' tbx' hfeas ↦ ?_, fun h bx' tx' hfeas ↦ ?_⟩
  · obtain ⟨htbx, hfeas'⟩ :=
      (isDistributedFeasible_iff_const_isCentralizedFeasible P bx' tbx').mp hfeas
    rw [htbx, distPrimalObj_constSharedCopies, distPrimalObj_constSharedCopies]
    exact h bx' (tbx' 0) hfeas'
  · simpa only [distPrimalObj_constSharedCopies] using h bx' (constSharedCopies P tx')
      ((isCentralizedFeasible_iff_isDistributedFeasible_const P bx' tx').mp hfeas)

/-- Equivalence between distributed optimality and consensus plus centralized optimality for
`l ≥ 1`. -/
theorem isDistributedOpt_iff_const_isCentralizedOpt [NeZero l] (P : DistributedProgram l)
    (bx : PrivateSpace P) (tbx : SharedCopies P) :
    IsDistributedOpt P bx tbx ↔
      tbx = constSharedCopies P (tbx 0) ∧ IsCentralizedOpt P bx (tbx 0) := by
  constructor
  · intro h
    obtain ⟨hconst, _⟩ := (isDistributedFeasible_iff_const_isCentralizedFeasible P bx tbx).mp h.1
    rw [hconst] at h
    exact ⟨hconst, (isCentralizedOpt_iff_isDistributedOpt_const P bx (tbx 0)).mpr h⟩
  · rintro ⟨hconst, hopt⟩; rw [hconst]
    exact (isCentralizedOpt_iff_isDistributedOpt_const P bx (tbx 0)).mp hopt

/-- Assumption 1 (`ass:fk`): for each agent `k`, `f^k(x^k, x̃)` is differentiable everywhere,
convex on `X^k × X̃`, and has `L_k`-Lipschitz continuous gradient on `X^k × X̃`. -/
structure HasSmoothConvexObj (P : DistributedProgram l)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (L : Fin l → ℝ) : Prop where
  /-- Nonnegativity of each local Lipschitz smoothness constant `L_k`. -/
  nonneg_L : ∀ k, 0 ≤ L k
  /-- Convexity of `f^k` on the product box `X^k × X̃`. -/
  convexOn : ∀ k, ConvexOn ℝ
    {z : WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) |
      z.fst ∈ privateBox P k ∧ z.snd ∈ sharedBox P} (fun z ↦ P.f k z.fst z.snd)
  /-- Everywhere differentiability of `f^k` with gradient `(gX k, gTx k)`. -/
  hasGradientAt : ∀ k x tx,
    HasGradientAt (fun z : WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) ↦
        P.f k z.fst z.snd) (WithLp.toLp 2 (gX k x tx, gTx k x tx)) (WithLp.toLp 2 (x, tx))
  /-- `L_k`-Lipschitz continuity of `(gX k, gTx k)` on `X^k × X̃`. -/
  grad_lipschitz : ∀ k x₁ tx₁ x₂ tx₂,
    x₁ ∈ privateBox P k → tx₁ ∈ sharedBox P → x₂ ∈ privateBox P k → tx₂ ∈ sharedBox P →
    ‖WithLp.toLp 2 (gX k x₁ tx₁ - gX k x₂ tx₂, gTx k x₁ tx₁ - gTx k x₂ tx₂)‖ ≤
      L k * ‖WithLp.toLp 2 (x₁ - x₂, tx₁ - tx₂)‖

/-- First-order convexity inequality (`ass:fk`, part 2) derived from `HasSmoothConvexObj`. -/
theorem HasSmoothConvexObj.sub_le_inner_grad {P : DistributedProgram l}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    {L : Fin l → ℝ} (hObj : HasSmoothConvexObj P gX gTx L) {k : Fin l}
    {x x' : EuclideanSpace ℝ (Fin (P.n k))} {tx tx' : SharedSpace P}
    (hx : x ∈ privateBox P k) (htx : tx ∈ sharedBox P)
    (hx' : x' ∈ privateBox P k) (htx' : tx' ∈ sharedBox P) :
    P.f k x tx + ⟪gX k x tx, x' - x⟫_ℝ + ⟪gTx k x tx, tx' - tx⟫_ℝ ≤ P.f k x' tx' := by
  have h1 := Optimization.convexOn_inner_sub_le_of_hasGradientAt (hObj.convexOn k)
    (show WithLp.toLp 2 (x, tx) ∈
        {z : WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) |
          z.fst ∈ privateBox P k ∧ z.snd ∈ sharedBox P} from ⟨hx, htx⟩)
    (show WithLp.toLp 2 (x', tx') ∈
        {z : WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) |
          z.fst ∈ privateBox P k ∧ z.snd ∈ sharedBox P} from ⟨hx', htx'⟩)
    (hObj.hasGradientAt k x tx)
  have hinner : ⟪WithLp.toLp 2 (gX k x tx, gTx k x tx),
      WithLp.toLp 2 (x, tx) - WithLp.toLp 2 (x', tx')⟫_ℝ =
      -(⟪gX k x tx, x' - x⟫_ℝ + ⟪gTx k x tx, tx' - tx⟫_ℝ) := by
    rw [show WithLp.toLp 2 (x, tx) - WithLp.toLp 2 (x', tx') =
        WithLp.toLp 2 (x - x', tx - tx') from rfl, WithLp.prod_inner_apply]
    change ⟪gX k x tx, x - x'⟫_ℝ + ⟪gTx k x tx, tx - tx'⟫_ℝ = _
    rw [show x - x' = -(x' - x) by abel, show tx - tx' = -(tx' - tx) by abel,
      inner_neg_right, inner_neg_right]; ring
  change P.f k x tx - P.f k x' tx' ≤ _ at h1
  rw [hinner] at h1; linarith

end ProblemFormulation

/-! ### 2. Communication Matrix, Kronecker Lifting, and Consensus Coercivity -/

section CommunicationMatrix

/-- Admissible gossip/Laplacian communication matrix `W` on a graph `G` (Section 3):
`W` is symmetric positive semidefinite, supported on edges/diagonal of `G`, and its kernel
consists precisely of the constant vectors. -/
structure IsCommMatrix {l : ℕ} (G : SimpleGraph (Fin l)) (W : Matrix (Fin l) (Fin l) ℝ) :
    Prop where
  /-- Positive semidefiniteness (and symmetry) of `W`. -/
  posSemidef : W.PosSemidef
  /-- Off-diagonal sparsity compatible with `G`. -/
  adj_compatible : ∀ i j, i ≠ j → ¬ G.Adj i j → W i j = 0
  /-- Exact consensus kernel `ker W = span {1}`. -/
  ker_eq_const : ∀ v : Fin l → ℝ, W *ᵥ v = 0 ↔ ∀ i j, v i = v j

theorem isCommMatrix_def {l : ℕ} (G : SimpleGraph (Fin l)) (W : Matrix (Fin l) (Fin l) ℝ) :
    IsCommMatrix G W ↔ W.PosSemidef ∧ (∀ i j, i ≠ j → ¬ G.Adj i j → W i j = 0) ∧
      (∀ v : Fin l → ℝ, W *ᵥ v = 0 ↔ ∀ i j, v i = v j) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Every admissible communication matrix is Hermitian. -/
theorem IsCommMatrix.isHermitian {l : ℕ} {G : SimpleGraph (Fin l)}
    {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W) : W.IsHermitian :=
  hW.posSemidef.isHermitian

/-- Every admissible communication matrix is symmetric. -/
theorem IsCommMatrix.isSymm {l : ℕ} {G : SimpleGraph (Fin l)}
    {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W) : W.IsSymm :=
  hW.posSemidef.isHermitian.eq

/-- Constant scalar vectors lie in `ker W`. -/
theorem IsCommMatrix.mulVec_const_eq_zero {l : ℕ} {G : SimpleGraph (Fin l)}
    {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W) (c : ℝ) : W *ᵥ (fun _ ↦ c) = 0 :=
  (hW.ker_eq_const _).mpr fun _ _ ↦ rfl

/-- Every column of `W` sums to `0`. -/
theorem IsCommMatrix.sum_col_eq_zero {l : ℕ} {G : SimpleGraph (Fin l)}
    {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W) (j : Fin l) :
    ∑ i : Fin l, W i j = 0 := by
  calc ∑ i : Fin l, W i j = ∑ i : Fin l, W j i * 1 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [mul_one, show W i j = W j i from congr_fun₂ hW.isSymm.symm i j]
    _ = 0 := congr_fun (hW.mulVec_const_eq_zero 1) j

/-- For `l ≥ 2`, `W.lambdaMinPos` is strictly positive. -/
theorem IsCommMatrix.lambdaMinPos_pos {l : ℕ} (hl : 2 ≤ l) {G : SimpleGraph (Fin l)}
    {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W) : 0 < W.lambdaMinPos := by
  rw [hW.posSemidef.lambdaMinPos_pos_iff]; intro h0
  let v : Fin l → ℝ := fun i ↦ if i.val = 0 then 1 else 0
  have hker : W *ᵥ v = 0 := by rw [h0, Matrix.zero_mulVec]
  have hconst := (hW.ker_eq_const v).mp hker ⟨0, by omega⟩ ⟨1, by omega⟩
  simp [v] at hconst

/-- The combinatorial graph Laplacian `G.lapMatrix ℝ` of any connected finite simple graph `G`
is an admissible communication matrix on `G`. -/
theorem connected_lapMatrix_isCommMatrix {l : ℕ} {G : SimpleGraph (Fin l)}
    [DecidableRel G.Adj] (hG : G.Connected) : IsCommMatrix G (G.lapMatrix ℝ) where
  posSemidef := SimpleGraph.posSemidef_lapMatrix ℝ G
  adj_compatible i j hij hadj := by
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hij, hadj]
  ker_eq_const v := by
    rw [SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_adj]
    exact PaperLib.Optimization.connected_consensus_iff_const hG v

/-- Kronecker-lifted block communication matrix `W ⊗ₖ I_d` on `Fin l × Fin d` (`eq:boldsymW`). -/
def commMatrix {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ) (d : ℕ) :
    Matrix (Fin l × Fin d) (Fin l × Fin d) ℝ := W ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)

theorem commMatrix_def {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ) (d : ℕ) :
    commMatrix W d = W ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

@[simp, grind =]
theorem commMatrix_apply {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ) (d : ℕ)
    (i j : Fin l) (r s : Fin d) :
    commMatrix W d (i, r) (j, s) = if r = s then W i j else 0 := by
  simp only [commMatrix_def, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero]

/-- Entrywise action of `commMatrix W d` on `Fin l × Fin d → ℝ`. -/
theorem commMatrix_mulVec_apply {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ) (d : ℕ)
    (v : Fin l × Fin d → ℝ) (i : Fin l) (r : Fin d) :
    (commMatrix W d *ᵥ v) (i, r) = ∑ j : Fin l, W i j * v (j, r) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, commMatrix_apply, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single r (fun s _ hs ↦ by simp [hs.symm]) (by simp)]; simp

/-- Positive semidefiniteness of `commMatrix W d`. -/
theorem posSemidef_commMatrix {l : ℕ} {W : Matrix (Fin l) (Fin l) ℝ}
    (hW : W.PosSemidef) (d : ℕ) : (commMatrix W d).PosSemidef := hW.kronecker .one

/-- Spectral-gap invariance `(W ⊗ I_d).lambdaMinPos = W.lambdaMinPos` for `d ≥ 1`. -/
theorem lambdaMinPos_commMatrix {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ) (d : ℕ)
    [NeZero d] : (commMatrix W d).lambdaMinPos = W.lambdaMinPos :=
  Matrix.lambdaMinPos_kronecker_one W

/-- Operator-norm invariance `‖W ⊗ I_d‖ = ‖W‖` for `d ≥ 1`. -/
theorem l2_opNorm_commMatrix {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ) (d : ℕ)
    [NeZero d] : ‖commMatrix W d‖ = ‖W‖ := Matrix.l2_opNorm_kronecker_one W

/-- Block-matrix action `(W ⊗ I) v` on `PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι)`. -/
def commAction {l : ℕ} {ι : Type*} (W : Matrix (Fin l) (Fin l) ℝ)
    (v : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι)) :
    PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι) :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin l, W i j • v j

theorem commAction_def {l : ℕ} {ι : Type*} (W : Matrix (Fin l) (Fin l) ℝ)
    (v : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι)) :
    commAction W v = WithLp.toLp 2 fun i ↦ ∑ j : Fin l, W i j • v j := rfl

@[simp, grind =]
theorem commAction_apply {l : ℕ} {ι : Type*} (W : Matrix (Fin l) (Fin l) ℝ)
    (v : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι)) (i : Fin l) :
    commAction W v i = ∑ j : Fin l, W i j • v j := rfl

@[grind =]
theorem commAction_apply_apply {l : ℕ} {ι : Type*} (W : Matrix (Fin l) (Fin l) ℝ)
    (v : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι)) (i : Fin l) (r : ι) :
    commAction W v i r = ∑ j : Fin l, W i j * v j r := by
  rw [commAction_apply, WithLp.ofLp_sum]; simp [smul_eq_mul]

@[simp]
theorem commAction_zero {l : ℕ} {ι : Type*} (W : Matrix (Fin l) (Fin l) ℝ) :
    commAction W (0 : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι)) = 0 := by
  apply WithLp.ofLp_injective 2; funext i
  change ∑ j : Fin l, W i j • (0 : EuclideanSpace ℝ ι) = 0
  simp

theorem commAction_add {l : ℕ} {ι : Type*} (W : Matrix (Fin l) (Fin l) ℝ)
    (u v : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι)) :
    commAction W (u + v) = commAction W u + commAction W v := by
  apply WithLp.ofLp_injective 2; funext i
  change ∑ j : Fin l, W i j • (u.ofLp j + v.ofLp j) =
    (∑ j : Fin l, W i j • u.ofLp j) + ∑ j : Fin l, W i j • v.ofLp j
  simp [smul_add, Finset.sum_add_distrib]

theorem commAction_sub {l : ℕ} {ι : Type*} (W : Matrix (Fin l) (Fin l) ℝ)
    (u v : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι)) :
    commAction W (u - v) = commAction W u - commAction W v := by
  apply WithLp.ofLp_injective 2; funext i
  change ∑ j : Fin l, W i j • (u.ofLp j - v.ofLp j) =
    (∑ j : Fin l, W i j • u.ofLp j) - ∑ j : Fin l, W i j • v.ofLp j
  simp [smul_sub, Finset.sum_sub_distrib]

theorem commAction_smul {l : ℕ} {ι : Type*} (W : Matrix (Fin l) (Fin l) ℝ)
    (c : ℝ) (v : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι)) :
    commAction W (c • v) = c • commAction W v := by
  apply WithLp.ofLp_injective 2; funext i
  change ∑ j : Fin l, W i j • (c • v.ofLp j) = c • ∑ j : Fin l, W i j • v.ofLp j
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- `commAction W` annihilates constant block vectors. -/
theorem commAction_const {l : ℕ} {ι : Type*} {G : SimpleGraph (Fin l)}
    {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W) (c : EuclideanSpace ℝ ι) :
    commAction W (WithLp.toLp 2 (fun _ : Fin l ↦ c)) = 0 := by
  apply WithLp.ofLp_injective 2; funext i
  change ∑ j : Fin l, W i j • c = 0
  rw [← Finset.sum_smul, show ∑ j : Fin l, W i j = ∑ j : Fin l, W i j * 1 by simp,
    show ∑ j : Fin l, W i j * 1 = (W *ᵥ fun _ ↦ 1) i from rfl,
    hW.mulVec_const_eq_zero 1, Pi.zero_apply, zero_smul]

theorem commAction_constSharedCopies {l : ℕ} {G : SimpleGraph (Fin l)}
    {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W) {P : DistributedProgram l}
    (tx : SharedSpace P) : commAction W (constSharedCopies P tx) = 0 := commAction_const hW tx

/-- Identification between `commAction W` and `commMatrix W d *ᵥ ·`. -/
theorem commAction_apply_eq_commMatrix_mulVec {l : ℕ} (W : Matrix (Fin l) (Fin l) ℝ) (d : ℕ)
    (v : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ (Fin d))) (i : Fin l) (r : Fin d) :
    commAction W v i r = (commMatrix W d *ᵥ (fun p : Fin l × Fin d ↦ v p.1 p.2)) (i, r) := by
  rw [commAction_apply_apply, commMatrix_mulVec_apply]

/-- Self-adjointness of `commAction W` when `W` is symmetric. -/
theorem inner_commAction_comm {l : ℕ} {ι : Type*} [Fintype ι] {W : Matrix (Fin l) (Fin l) ℝ}
    (hW : W.IsSymm) (u v : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι)) :
    ⟪u, commAction W v⟫_ℝ = ⟪commAction W u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, commAction_apply_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  calc ∑ i : Fin l, ∑ r : ι, ∑ j : Fin l, W i j * v j r * u i r
      = ∑ i : Fin l, ∑ j : Fin l, ∑ r : ι, W i j * v j r * u i r :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j : Fin l, ∑ i : Fin l, ∑ r : ι, v j r * (W j i * u i r) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        rw [show W i j = W j i from congr_fun₂ hW.symm i j]; ring
    _ = ∑ j : Fin l, ∑ r : ι, ∑ i : Fin l, v j r * (W j i * u i r) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Consensus characterization: `commAction W v = 0 ↔ ∀ i j, v i = v j`. -/
theorem commAction_eq_zero_iff_const {l : ℕ} {ι : Type*} {G : SimpleGraph (Fin l)}
    {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W)
    (v : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι)) :
    commAction W v = 0 ↔ ∀ i j : Fin l, v i = v j := by
  constructor
  · intro h0 i j; apply WithLp.ofLp_injective 2; funext r
    have hmul : W *ᵥ (fun k ↦ (v.ofLp k).ofLp r) = 0 := funext fun k ↦ by
      have hk := congr_fun (congrArg WithLp.ofLp (congr_fun (congrArg WithLp.ofLp h0) k)) r
      have happ := commAction_apply_apply W v k r
      change ((commAction W v).ofLp k).ofLp r = ∑ a : Fin l, W k a * (v.ofLp a).ofLp r at happ
      rw [hk] at happ; exact happ.symm
    exact (hW.ker_eq_const _).mp hmul i j
  · intro hconst; apply WithLp.ofLp_injective 2; funext i; apply WithLp.ofLp_injective 2; funext r
    have hmul : W *ᵥ (fun k ↦ (v.ofLp k).ofLp r) = 0 :=
      (hW.ker_eq_const _).mpr fun a b ↦ congr_fun (congrArg WithLp.ofLp (hconst a b)) r
    have happ := commAction_apply_apply W v i r
    change ((commAction W v).ofLp i).ofLp r = ∑ a : Fin l, W i a * (v.ofLp a).ofLp r at happ
    exact happ.trans (congr_fun hmul i)

/-- Every vector in the range of `commAction W` has zero sum across agents. -/
theorem sum_commAction_eq_zero {l : ℕ} {ι : Type*} {G : SimpleGraph (Fin l)}
    {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W)
    (v : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι)) : ∑ i : Fin l, commAction W v i = 0 := by
  apply WithLp.ofLp_injective 2; funext r
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hr : (∑ i : Fin l, ((commAction W v).ofLp i).ofLp r) =
      ∑ i : Fin l, ∑ j : Fin l, W i j * (v.ofLp j).ofLp r :=
    Finset.sum_congr rfl fun i _ ↦ commAction_apply_apply W v i r
  change (∑ i : Fin l, ((commAction W v).ofLp i).ofLp r) = 0
  rw [hr, Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.sum_mul, hW.sum_col_eq_zero j, zero_mul]

private lemma piLp_eucl_norm_sq {l : ℕ} {ι : Type*} [Fintype ι]
    (v : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι)) :
    ‖v‖ ^ 2 = ∑ r : ι, ∑ i : Fin l, v i r ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp_rw [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_comm

private lemma piLp_eucl_inner_commAction {l : ℕ} {ι : Type*} [Fintype ι]
    (W : Matrix (Fin l) (Fin l) ℝ) (v : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι)) :
    ⟪v, commAction W v⟫_ℝ = ∑ r : ι, (fun i ↦ v i r) ⬝ᵥ W *ᵥ (fun i ↦ v i r) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, commAction_apply_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Operator-norm upper bound `‖commAction W v‖ ≤ ‖W‖ * ‖v‖`. -/
theorem norm_commAction_le {l : ℕ} {ι : Type*} [Fintype ι] (W : Matrix (Fin l) (Fin l) ℝ)
    (v : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι)) : ‖commAction W v‖ ≤ ‖W‖ * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg W) (norm_nonneg v)),
    piLp_eucl_norm_sq, mul_pow, piLp_eucl_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  let xr : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (fun i ↦ v i r)
  have h1 : ∑ i : Fin l, commAction W v i r ^ 2 = ‖W.toEuclideanLin xr‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp [xr, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have h2 : ∑ i : Fin l, v i r ^ 2 = ‖xr‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp [xr]
  rw [h1, h2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (W.l2_opNorm_mulVec xr) 2

/-- Spectral-gap Rayleigh lower bound for `commAction W` on mean-zero block vectors:
if `IsCommMatrix G W` and `∑ i, v i = 0`, then `W.lambdaMinPos * ‖v‖ ^ 2 ≤ ⟪v, commAction W v⟫`. -/
theorem lambdaMinPos_mul_norm_sq_le_inner_commAction {l : ℕ} {ι : Type*} [Fintype ι]
    {G : SimpleGraph (Fin l)} {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W)
    {v : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι)} (hv : ∑ i : Fin l, v i = 0) :
    W.lambdaMinPos * ‖v‖ ^ 2 ≤ ⟪v, commAction W v⟫_ℝ := by
  rw [piLp_eucl_norm_sq, piLp_eucl_inner_commAction, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hsum_r : ∑ i : Fin l, v i r = 0 := by
    simpa [WithLp.ofLp_sum] using congr_fun (congrArg WithLp.ofLp hv) r
  have horth : ∀ y : Fin l → ℝ, W *ᵥ y = 0 → y ⬝ᵥ (fun i ↦ v i r) = 0 := fun y hy ↦ by
    rcases isEmpty_or_nonempty (Fin l) with _ | ⟨⟨i₀⟩⟩
    · simp
    · have hconst := (hW.ker_eq_const y).mp hy
      calc ∑ i : Fin l, y i * v i r = ∑ i : Fin l, y i₀ * v i r :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hconst i i₀]
        _ = y i₀ * ∑ i : Fin l, v i r := (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [hsum_r, mul_zero]
  simpa [dotProduct, sq] using hW.posSemidef.lambdaMinPos_mul_dotProduct_le horth

/-- Minimum-norm consensus lift: for `l ≥ 1` and `IsCommMatrix G W`, any block vector `u` has a
kernel-orthogonal lift `z` satisfying `commAction W z k = l⁻¹ • (∑ j, u j) - u k` and
`‖z‖ ≤ W.lambdaMinPos⁻¹ * ‖u‖`. -/
theorem exists_commAction_eq_neg_centering {l : ℕ} [NeZero l] {ι : Type*} [Fintype ι]
    {G : SimpleGraph (Fin l)} {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W)
    (u : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι)) :
    ∃ z : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι),
      (∀ k : Fin l, commAction W z k = (l : ℝ)⁻¹ • (∑ j : Fin l, u j) - u k) ∧
      (∀ w : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι), commAction W w = 0 → ⟪w, z⟫_ℝ = 0) ∧
      ‖z‖ ≤ (W.lambdaMinPos)⁻¹ * ‖u‖ := by
  let uBar : EuclideanSpace ℝ ι := (l : ℝ)⁻¹ • ∑ j : Fin l, u j
  let uCent : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι) := WithLp.toLp 2 fun k ↦ uBar - u k
  let z : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι) := commAction W.hermitianPseudoInverse uCent
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  have hsum_cent : ∑ k : Fin l, uCent k = 0 := by
    simp only [uCent, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin]
    change (l : ℕ) • uBar - ∑ x : Fin l, u x = 0
    rw [← Nat.cast_smul_eq_nsmul ℝ l uBar]; simp [uBar, smul_smul, mul_inv_cancel₀ hl_pos.ne']
  have hact : ∀ k : Fin l, commAction W z k = uBar - u k := fun k ↦ by
    ext r
    let cr : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 fun j ↦ uCent j r
    have hcr_sum : ∑ j : Fin l, cr j = 0 := by
      simpa [cr, WithLp.ofLp_sum] using congr_fun (congrArg WithLp.ofLp hsum_cent) r
    have hcr_orth : cr ∈ (LinearMap.ker W.toEuclideanLin)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro y hy
      have hy_const := (hW.ker_eq_const y.ofLp).mp (congrArg WithLp.ofLp (LinearMap.mem_ker.mp hy))
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      calc ∑ j : Fin l, cr j * y j = ∑ j : Fin l, cr j * y 0 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hy_const j 0]
        _ = (∑ j : Fin l, cr j) * y 0 := (Finset.sum_mul _ _ _).symm
        _ = 0 := by rw [hcr_sum, zero_mul]
    have hcr_range : cr ∈ LinearMap.range W.toEuclideanLin := by
      have hW_eq : W.toEuclideanLin = LinearMap.adjoint W.toEuclideanLin := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hW.isHermitian.eq]
      rw [hW_eq, ← LinearMap.orthogonal_ker]; exact hcr_orth
    have hproj := (Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hW.isHermitian cr).mpr
      hcr_range
    have hmul := congr_fun (congrArg WithLp.ofLp hproj) k
    rw [Matrix.hermitianRangeProj_def, Matrix.toLpLin_apply, ← Matrix.mulVec_mulVec] at hmul
    simpa only [commAction_apply_apply, z, cr, uCent, Matrix.mulVec, dotProduct] using hmul
  have horth_z : ∀ w : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι),
      commAction W w = 0 → ⟪w, z⟫_ℝ = 0 := by
    intro w hw; have hw_const := (commAction_eq_zero_iff_const hW w).mp hw
    have hW1 : W *ᵥ (1 : Fin l → ℝ) = 0 := hW.mulVec_const_eq_zero 1
    have hWp1 : W.hermitianPseudoInverse *ᵥ (1 : Fin l → ℝ) = 0 := by
      have hcomm : W.hermitianPseudoInverse * W = W * W.hermitianPseudoInverse :=
        (Matrix.commute_hermitianPseudoInverse W).symm.eq
      calc W.hermitianPseudoInverse *ᵥ (1 : Fin l → ℝ)
          = (W.hermitianPseudoInverse * W * W.hermitianPseudoInverse) *ᵥ 1 := by
            rw [Matrix.hermitianPseudoInverse_mul_self_mul]
        _ = (W.hermitianPseudoInverse * W.hermitianPseudoInverse * W) *ᵥ 1 := by
            rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, hW1, Matrix.mulVec_zero]
    have hsum_z : ∑ j : Fin l, z j = 0 := by
      ext r; rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [z, commAction_apply_apply, PiLp.zero_apply]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hj : ∑ i : Fin l, W.hermitianPseudoInverse i j = 0 := by
          have hsym := (Matrix.isHermitian_hermitianPseudoInverse W).eq
          calc ∑ i : Fin l, W.hermitianPseudoInverse i j
              = ∑ i : Fin l, W.hermitianPseudoInverse j i * 1 :=
                Finset.sum_congr rfl fun i _ ↦ by
                  rw [mul_one,
                    show W.hermitianPseudoInverse i j = W.hermitianPseudoInverse j i from
                      congr_fun₂ hsym.symm i j]
            _ = 0 := congr_fun hWp1 j
        rw [← Finset.sum_mul, hj, zero_mul]
    rw [PiLp.inner_apply]
    calc ∑ j : Fin l, ⟪w j, z j⟫_ℝ = ∑ j : Fin l, ⟪w 0, z j⟫_ℝ :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hw_const j 0]
      _ = ⟪w 0, ∑ j : Fin l, z j⟫_ℝ := (inner_sum _ _ _).symm
      _ = 0 := by rw [hsum_z, inner_zero_right]
  have hnorm_z : ‖z‖ ≤ (W.lambdaMinPos)⁻¹ * ‖u‖ := by
    have hz_le_cent : ‖z‖ ≤ (W.lambdaMinPos)⁻¹ * ‖uCent‖ := by
      rw [← hW.posSemidef.l2_opNorm_hermitianPseudoInverse_eq_inv_lambdaMinPos]
      exact norm_commAction_le W.hermitianPseudoInverse uCent
    have hcent_le_u : ‖uCent‖ ≤ ‖u‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2]
      have hsq_exp : ∑ k : Fin l, ‖uCent k‖ ^ 2 =
          ∑ k : Fin l, (‖uBar‖ ^ 2 - 2 * ⟪uBar, u k⟫_ℝ + ‖u k‖ ^ 2) :=
        Finset.sum_congr rfl fun k _ ↦ by simpa [uCent] using norm_sub_sq_real uBar (u k)
      rw [hsq_exp]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum]
      have hbar_sq : ⟪uBar, ∑ k : Fin l, u k⟫_ℝ = (l : ℝ) * ‖uBar‖ ^ 2 := by
        have hsum_u : ∑ k : Fin l, u k = (l : ℝ) • uBar := by
          simp [uBar, smul_smul, mul_inv_cancel₀ hl_pos.ne']
        rw [hsum_u, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [hbar_sq]; linarith [mul_nonneg hl_pos.le (sq_nonneg ‖uBar‖)]
    exact hz_le_cent.trans (mul_le_mul_of_nonneg_left hcent_le_u
      (inv_nonneg.mpr (Matrix.lambdaMinPos_nonneg W)))
  exact ⟨z, hact, horth_z, hnorm_z⟩

end CommunicationMatrix

end Papers.arxiv_2203_16686
