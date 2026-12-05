module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gondzio, Francisco N. C. Sobral,
   "Polynomial worst-case iteration complexity of quasi-Newton primal-dual interior point
   algorithms for linear programming", arXiv:2208.08771, https://arxiv.org/abs/2208.08771.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.InteriorPoint.InfeasibleComplexity

import Mathlib.Tactic.Ring

/-!
# Definitions for Quasi-Newton Primal–Dual Interior-Point Algorithms (`arXiv:2208.08771`)

Foundational definitions for Gondzio and Sobral (2022), *"Polynomial worst-case iteration
complexity of quasi-Newton primal-dual interior point algorithms for linear programming"*,
built on `PaperLib.Optimization.InteriorPoint.{StandardFormQP, InfeasibleComplexity}`:

1. Block KKT vectors `packKKT`, nonlinear KKT map `kktMap` (`def:f`), unreduced Jacobian
   `kktJacobian` (`def:j`), Newton RHS `newtonRhs`, and `IsNewtonStep` (`def:newtonsys`).
2. Broyden "bad" updates `broydenProj`, `broydenBadStep` (`bbroyd1`), `broydenBadChain` (`bbroyd2`),
   multi-step matrix products `matProdSeq`, and scalar coefficients `broydenGamma`.
3. LP secant vectors `secantS`, `secantY` (`def:skyk`), quasi-Newton steps `IsQNStep` (`def:qnsys`),
   Algorithm 1 step/trace predicates `IsAlgo1Step`, `IsAlgo1Trace` (`alg:pdqnipm`), and
   consecutive Newton/quasi-Newton pair predicate `IsNewtonQNPair`.
4. Central-path neighborhoods `InFeasibleSet` (`a:pdfeas`), `InN2Nbhd`, `InNsNbhd`,
   `InInfeasibleNsNbhd`, and sufficient decrease `InfSufficientDecrease` (`t:inf:sufdec`).
-/

public section

namespace Papers.arxiv_2208_08771

open Optimization.InteriorPoint
open scoped Matrix

section BlockKKT

variable {m n : Type*}

/-- Pack primal (`n → ℝ`), dual multiplier (`m → ℝ`), and dual slack (`n → ℝ`) vectors into
a single block vector on `n ⊕ m ⊕ n`. -/
def packKKT (u : n → ℝ) (v : m → ℝ) (w : n → ℝ) : n ⊕ m ⊕ n → ℝ :=
  Sum.elim u (Sum.elim v w)

theorem packKKT_def (u : n → ℝ) (v : m → ℝ) (w : n → ℝ) :
    packKKT u v w = Sum.elim u (Sum.elim v w) := by rfl

@[simp, grind =] theorem packKKT_inl (u : n → ℝ) (v : m → ℝ) (w : n → ℝ) (i : n) :
    packKKT u v w (Sum.inl i) = u i := by rfl

@[simp, grind =] theorem packKKT_inr_inl (u : n → ℝ) (v : m → ℝ) (w : n → ℝ) (p : m) :
    packKKT u v w (Sum.inr (Sum.inl p)) = v p := by rfl

@[simp, grind =] theorem packKKT_inr_inr (u : n → ℝ) (v : m → ℝ) (w : n → ℝ) (q : n) :
    packKKT u v w (Sum.inr (Sum.inr q)) = w q := by rfl

@[simp] theorem packKKT_zero : packKKT (0 : n → ℝ) (0 : m → ℝ) (0 : n → ℝ) = 0 := by
  ext (i | p | q) <;> rfl

theorem packKKT_add (u₁ u₂ : n → ℝ) (v₁ v₂ : m → ℝ) (w₁ w₂ : n → ℝ) :
    packKKT u₁ v₁ w₁ + packKKT u₂ v₂ w₂ = packKKT (u₁ + u₂) (v₁ + v₂) (w₁ + w₂) := by
  ext (i | p | q) <;> rfl

theorem packKKT_sub (u₁ u₂ : n → ℝ) (v₁ v₂ : m → ℝ) (w₁ w₂ : n → ℝ) :
    packKKT u₁ v₁ w₁ - packKKT u₂ v₂ w₂ = packKKT (u₁ - u₂) (v₁ - v₂) (w₁ - w₂) := by
  ext (i | p | q) <;> rfl

theorem packKKT_smul (a : ℝ) (u : n → ℝ) (v : m → ℝ) (w : n → ℝ) :
    a • packKKT u v w = packKKT (a • u) (a • v) (a • w) := by
  ext (i | p | q) <;> rfl

theorem packKKT_inj_iff {u₁ u₂ : n → ℝ} {v₁ v₂ : m → ℝ} {w₁ w₂ : n → ℝ} :
    packKKT u₁ v₁ w₁ = packKKT u₂ v₂ w₂ ↔ u₁ = u₂ ∧ v₁ = v₂ ∧ w₁ = w₂ := by
  constructor
  · intro h
    exact ⟨funext fun i ↦ congrFun h (Sum.inl i),
      funext fun p ↦ congrFun h (Sum.inr (Sum.inl p)),
      funext fun q ↦ congrFun h (Sum.inr (Sum.inr q))⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem packKKT_dotProduct [Fintype m] [Fintype n]
    (u₁ u₂ : n → ℝ) (v₁ v₂ : m → ℝ) (w₁ w₂ : n → ℝ) :
    packKKT u₁ v₁ w₁ ⬝ᵥ packKKT u₂ v₂ w₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ + w₁ ⬝ᵥ w₂ := by
  simp only [dotProduct, Fintype.sum_sum_type, packKKT_inl, packKKT_inr_inl, packKKT_inr_inr]
  ring

theorem vecNorm_packKKT_sq [Fintype m] [Fintype n] (u : n → ℝ) (v : m → ℝ) (w : n → ℝ) :
    vecNorm (packKKT u v w) ^ 2 = vecNorm u ^ 2 + vecNorm v ^ 2 + vecNorm w ^ 2 := by
  rw [vecNorm_sq, packKKT_dotProduct, vecNorm_sq, vecNorm_sq, vecNorm_sq]

theorem vecNorm_sumElim_sq [Fintype m] [Fintype n] (u : m → ℝ) (v : n → ℝ) :
    vecNorm (Sum.elim u v) ^ 2 = vecNorm u ^ 2 + vecNorm v ^ 2 := by
  rw [vecNorm_sq, dotProduct, Fintype.sum_sum_type, vecNorm_sq, vecNorm_sq, dotProduct, dotProduct]
  simp

theorem vecNorm_inl_le_packKKT [Fintype m] [Fintype n] (u : n → ℝ) (v : m → ℝ) (w : n → ℝ) :
    vecNorm u ≤ vecNorm (packKKT u v w) := by
  apply le_of_sq_le_sq _ (vecNorm_nonneg _)
  rw [vecNorm_packKKT_sq]
  linarith [sq_nonneg (vecNorm v), sq_nonneg (vecNorm w)]

theorem vecNorm_inr_inr_le_packKKT [Fintype m] [Fintype n] (u : n → ℝ) (v : m → ℝ) (w : n → ℝ) :
    vecNorm w ≤ vecNorm (packKKT u v w) := by
  apply le_of_sq_le_sq _ (vecNorm_nonneg _)
  rw [vecNorm_packKKT_sq]
  linarith [sq_nonneg (vecNorm u), sq_nonneg (vecNorm v)]

end BlockKKT

section KKTSystem

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Nonlinear KKT residual map `F(x, λ, z) = [Aᵀ λ + z - c, A x - b, X Z e]` (`def:f`). -/
def kktMap (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) : n ⊕ m ⊕ n → ℝ :=
  packKKT (-dualResidual 0 A c x lam z) (-primalResidual A b x) (fun j ↦ x j * z j)

theorem kktMap_def (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) :
    kktMap A b c x lam z =
      packKKT (-dualResidual 0 A c x lam z) (-primalResidual A b x) (fun j ↦ x j * z j) := by rfl

@[simp] theorem kktMap_inl (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) (j : n) :
    kktMap A b c x lam z (Sum.inl j) = (Aᵀ *ᵥ lam) j + z j - c j := by
  simp only [kktMap_def, packKKT_inl, Pi.neg_apply, dualResidual_apply, Matrix.zero_mulVec,
    Pi.zero_apply]
  ring

@[simp] theorem kktMap_inr_inl (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) (i : m) :
    kktMap A b c x lam z (Sum.inr (Sum.inl i)) = (A *ᵥ x) i - b i := by
  simp only [kktMap_def, packKKT_inr_inl, Pi.neg_apply, primalResidual_apply]
  ring

@[simp] theorem kktMap_inr_inr (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) (j : n) :
    kktMap A b c x lam z (Sum.inr (Sum.inr j)) = x j * z j := by rfl

omit [Fintype m] [Fintype n] in
/-- Unreduced KKT Jacobian `J(x, λ, z)` (`def:j`). -/
def kktJacobian [DecidableEq n] (A : Matrix m n ℝ) (x z : n → ℝ) :
    Matrix (n ⊕ m ⊕ n) (n ⊕ m ⊕ n) ℝ :=
  Matrix.of fun r c ↦ match r, c with
  | Sum.inl i, Sum.inr (Sum.inl p) => A p i
  | Sum.inl i, Sum.inr (Sum.inr q) => if i = q then 1 else 0
  | Sum.inr (Sum.inl p), Sum.inl j => A p j
  | Sum.inr (Sum.inr i), Sum.inl j => if i = j then z i else 0
  | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => if i = j then x i else 0
  | _, _ => 0

omit [Fintype m] [Fintype n] in
theorem kktJacobian_def [DecidableEq n] (A : Matrix m n ℝ) (x z : n → ℝ) :
    kktJacobian A x z =
      Matrix.of fun r c ↦ match r, c with
      | Sum.inl i, Sum.inr (Sum.inl p) => A p i
      | Sum.inl i, Sum.inr (Sum.inr q) => if i = q then 1 else 0
      | Sum.inr (Sum.inl p), Sum.inl j => A p j
      | Sum.inr (Sum.inr i), Sum.inl j => if i = j then z i else 0
      | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => if i = j then x i else 0
      | _, _ => 0 := by rfl

@[simp] theorem kktJacobian_mulVec_packKKT [DecidableEq n] (A : Matrix m n ℝ)
    (x z dx : n → ℝ) (dlam : m → ℝ) (dz : n → ℝ) :
    kktJacobian A x z *ᵥ packKKT dx dlam dz =
      packKKT (Aᵀ *ᵥ dlam + dz) (A *ᵥ dx) (fun j ↦ z j * dx j + x j * dz j) := by
  ext (i | p | q)
  · simp [kktJacobian_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply]
  · simp [kktJacobian_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · simp [kktJacobian_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Right-hand side of the Newton system (`def:newtonsys`). -/
noncomputable def newtonRhs (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) (σ : ℝ) : n ⊕ m ⊕ n → ℝ :=
  packKKT (dualResidual 0 A c x lam z) (primalResidual A b x)
    (compResidual x z σ (compMeasure x z))

theorem newtonRhs_def (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) (σ : ℝ) :
    newtonRhs A b c x lam z σ =
      packKKT (dualResidual 0 A c x lam z) (primalResidual A b x)
        (compResidual x z σ (compMeasure x z)) := by rfl

@[simp] theorem newtonRhs_inl (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) (σ : ℝ) (j : n) :
    newtonRhs A b c x lam z σ (Sum.inl j) = c j - (Aᵀ *ᵥ lam) j - z j := by
  simp [newtonRhs_def]

@[simp] theorem newtonRhs_inr_inl (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) (σ : ℝ) (i : m) :
    newtonRhs A b c x lam z σ (Sum.inr (Sum.inl i)) = b i - (A *ᵥ x) i := by rfl

@[simp] theorem newtonRhs_inr_inr (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) (σ : ℝ) (j : n) :
    newtonRhs A b c x lam z σ (Sum.inr (Sum.inr j)) =
      σ * compMeasure x z - x j * z j := by rfl

theorem newtonRhs_eq_target_sub_kktMap (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) (σ : ℝ) :
    newtonRhs A b c x lam z σ =
      packKKT 0 0 (fun _ ↦ σ * compMeasure x z) - kktMap A b c x lam z := by
  ext (j | i | j) <;> simp; ring

/-- Unreduced Newton step (`def:newtonsys`) via `IsUnreducedNewtonStep` (`Q = 0`). -/
def IsNewtonStep (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) (σ : ℝ)
    (dx : n → ℝ) (dlam : m → ℝ) (dz : n → ℝ) : Prop :=
  IsUnreducedNewtonStep 0 A x z (primalResidual A b x) (dualResidual 0 A c x lam z)
    (compResidual x z σ (compMeasure x z)) dx dlam dz

theorem isNewtonStep_def (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) (σ : ℝ)
    (dx : n → ℝ) (dlam : m → ℝ) (dz : n → ℝ) :
    IsNewtonStep A b c x lam z σ dx dlam dz =
      IsUnreducedNewtonStep 0 A x z (primalResidual A b x) (dualResidual 0 A c x lam z)
        (compResidual x z σ (compMeasure x z)) dx dlam dz := by rfl

@[simp] theorem isNewtonStep_iff {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} {σ : ℝ}
    {dx : n → ℝ} {dlam : m → ℝ} {dz : n → ℝ} :
    IsNewtonStep A b c x lam z σ dx dlam dz ↔
      A *ᵥ dx = primalResidual A b x ∧
      Aᵀ *ᵥ dlam + dz = dualResidual 0 A c x lam z ∧
      (fun j ↦ z j * dx j + x j * dz j) = compResidual x z σ (compMeasure x z) := by
  simp [isNewtonStep_def, isUnreducedNewtonStep_iff]

theorem isNewtonStep_iff_kktJacobian [DecidableEq n] {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} {σ : ℝ}
    {dx : n → ℝ} {dlam : m → ℝ} {dz : n → ℝ} :
    IsNewtonStep A b c x lam z σ dx dlam dz ↔
      kktJacobian A x z *ᵥ packKKT dx dlam dz = newtonRhs A b c x lam z σ := by
  rw [isNewtonStep_iff, kktJacobian_mulVec_packKKT, newtonRhs_def, packKKT_inj_iff, and_comm,
    and_assoc]
  exact and_congr_right fun _ ↦ and_comm

theorem IsNewtonStep.primal_eq {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} {σ : ℝ}
    {dx : n → ℝ} {dlam : m → ℝ} {dz : n → ℝ}
    (h : IsNewtonStep A b c x lam z σ dx dlam dz) :
    A *ᵥ dx = primalResidual A b x := (isNewtonStep_iff.mp h).1

theorem IsNewtonStep.dual_eq {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} {σ : ℝ}
    {dx : n → ℝ} {dlam : m → ℝ} {dz : n → ℝ}
    (h : IsNewtonStep A b c x lam z σ dx dlam dz) :
    Aᵀ *ᵥ dlam + dz = dualResidual 0 A c x lam z := (isNewtonStep_iff.mp h).2.1

theorem IsNewtonStep.comp_eq {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} {σ : ℝ}
    {dx : n → ℝ} {dlam : m → ℝ} {dz : n → ℝ}
    (h : IsNewtonStep A b c x lam z σ dx dlam dz) (j : n) :
    z j * dx j + x j * dz j = σ * compMeasure x z - x j * z j := by
  have := congrFun (isNewtonStep_iff.mp h).2.2 j
  simpa using this

end KKTSystem

section BroydenUpdate

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Projection factor `V = I - y yᵀ / (yᵀ y)` in Broyden's "bad" update (`bbroyd1`). -/
noncomputable def broydenProj (y : N → ℝ) : Matrix N N ℝ :=
  1 - (1 / (y ⬝ᵥ y)) • Matrix.vecMulVec y y

theorem broydenProj_def (y : N → ℝ) :
    broydenProj y = 1 - (1 / (y ⬝ᵥ y)) • Matrix.vecMulVec y y := by rfl

/-- Single Broyden "bad" inverse-Jacobian update (`bbroyd1`):
`H * (I - y yᵀ / (yᵀ y)) + s yᵀ / (yᵀ y)`. -/
noncomputable def broydenBadStep (H : Matrix N N ℝ) (s y : N → ℝ) : Matrix N N ℝ :=
  H * broydenProj y + (1 / (y ⬝ᵥ y)) • Matrix.vecMulVec s y

theorem broydenBadStep_def (H : Matrix N N ℝ) (s y : N → ℝ) :
    broydenBadStep H s y = H * broydenProj y + (1 / (y ⬝ᵥ y)) • Matrix.vecMulVec s y := by rfl

/-- Ordered sequential matrix product `f base * f (base + 1) * ... * f (base + len - 1)`. -/
def matProdSeq (f : ℕ → Matrix N N ℝ) (base : ℕ) : ℕ → Matrix N N ℝ
  | 0 => 1
  | len + 1 => matProdSeq f base len * f (base + len)

@[simp] theorem matProdSeq_zero (f : ℕ → Matrix N N ℝ) (base : ℕ) :
    matProdSeq f base 0 = 1 := by rfl

@[simp] theorem matProdSeq_succ (f : ℕ → Matrix N N ℝ) (base len : ℕ) :
    matProdSeq f base (len + 1) = matProdSeq f base len * f (base + len) := by rfl

/-- Multi-step Broyden "bad" approximation after `ℓ` updates from `H0` (`bbroyd2`). -/
noncomputable def broydenBadChain (H0 : Matrix N N ℝ) (s y : ℕ → N → ℝ) (base : ℕ) :
    ℕ → Matrix N N ℝ
  | 0 => H0
  | ℓ + 1 => broydenBadStep (broydenBadChain H0 s y base ℓ) (s (base + ℓ)) (y (base + ℓ))

@[simp] theorem broydenBadChain_zero (H0 : Matrix N N ℝ) (s y : ℕ → N → ℝ) (base : ℕ) :
    broydenBadChain H0 s y base 0 = H0 := by rfl

@[simp] theorem broydenBadChain_succ (H0 : Matrix N N ℝ) (s y : ℕ → N → ℝ) (base ℓ : ℕ) :
    broydenBadChain H0 s y base (ℓ + 1) =
      broydenBadStep (broydenBadChain H0 s y base ℓ) (s (base + ℓ)) (y (base + ℓ)) := by rfl

/-- Broyden scalar coefficient `γ_i` in Lemma `l:bbroyd` (`i = 1, ..., ℓ`), given `v`. -/
noncomputable def broydenGamma (y : ℕ → N → ℝ) (k i : ℕ) (v : N → ℝ) : ℝ :=
  ((y (k - i) ᵥ* matProdSeq (fun m ↦ broydenProj (y m)) (k - i + 1) (i - 1)) ⬝ᵥ v) /
    (y (k - i) ⬝ᵥ y (k - i))

theorem broydenGamma_def (y : ℕ → N → ℝ) (k i : ℕ) (v : N → ℝ) :
    broydenGamma y k i v =
      ((y (k - i) ᵥ* matProdSeq (fun m ↦ broydenProj (y m)) (k - i + 1) (i - 1)) ⬝ᵥ v) /
        (y (k - i) ⬝ᵥ y (k - i)) := by rfl

@[simp] theorem broydenGamma_one (y : ℕ → N → ℝ) (k : ℕ) (v : N → ℝ) :
    broydenGamma y k 1 v = (y (k - 1) ⬝ᵥ v) / (y (k - 1) ⬝ᵥ y (k - 1)) := by
  simp [broydenGamma_def]

end BroydenUpdate

section Algorithm1

variable {m n : Type*}

/-- Secant step vector `s_{j} = α_{j} [Δx^j, Δλ^j, Δz^j]` (`def:skyk`). -/
def secantS (α : ℝ) (dx : n → ℝ) (dlam : m → ℝ) (dz : n → ℝ) : n ⊕ m ⊕ n → ℝ :=
  α • packKKT dx dlam dz

theorem secantS_def (α : ℝ) (dx : n → ℝ) (dlam : m → ℝ) (dz : n → ℝ) :
    secantS α dx dlam dz = α • packKKT dx dlam dz := by rfl

variable [Fintype m] [Fintype n]

/-- Secant residual difference `y_j = F_{j+1} - F_j` (`def:skyk`). -/
def secantY (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ)
    (xNext : n → ℝ) (lamNext : m → ℝ) (zNext : n → ℝ) : n ⊕ m ⊕ n → ℝ :=
  kktMap A b c xNext lamNext zNext - kktMap A b c x lam z

theorem secantY_def (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ)
    (xNext : n → ℝ) (lamNext : m → ℝ) (zNext : n → ℝ) :
    secantY A b c x lam z xNext lamNext zNext =
      kktMap A b c xNext lamNext zNext - kktMap A b c x lam z := by rfl

/-- Single quasi-Newton direction equation `Δ = H_k v_k` (`def:qnsys`) with `ℓ = 1` Broyden
"bad" update from `J_{k-1}⁻¹`. -/
noncomputable def IsQNStep [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (Hprev : Matrix (n ⊕ m ⊕ n) (n ⊕ m ⊕ n) ℝ)
    (sprev yprev : n ⊕ m ⊕ n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) (σ : ℝ)
    (dx : n → ℝ) (dlam : m → ℝ) (dz : n → ℝ) : Prop :=
  packKKT dx dlam dz = broydenBadStep Hprev sprev yprev *ᵥ newtonRhs A b c x lam z σ

theorem isQNStep_def [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (Hprev : Matrix (n ⊕ m ⊕ n) (n ⊕ m ⊕ n) ℝ) (sprev yprev : n ⊕ m ⊕ n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) (σ : ℝ)
    (dx : n → ℝ) (dlam : m → ℝ) (dz : n → ℝ) :
    IsQNStep A b c Hprev sprev yprev x lam z σ dx dlam dz =
      (packKKT dx dlam dz = broydenBadStep Hprev sprev yprev *ᵥ newtonRhs A b c x lam z σ) := by
  rfl

@[simp] theorem isQNStep_iff [DecidableEq m] [DecidableEq n] {A : Matrix m n ℝ} {b : m → ℝ}
    {c : n → ℝ} {Hprev : Matrix (n ⊕ m ⊕ n) (n ⊕ m ⊕ n) ℝ} {sprev yprev : n ⊕ m ⊕ n → ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} {σ : ℝ}
    {dx : n → ℝ} {dlam : m → ℝ} {dz : n → ℝ} :
    IsQNStep A b c Hprev sprev yprev x lam z σ dx dlam dz ↔
      packKKT dx dlam dz = broydenBadStep Hprev sprev yprev *ᵥ newtonRhs A b c x lam z σ :=
  Iff.rfl

/-- One iteration step of Algorithm 1 (`alg:pdqnipm`) at index `k`: even `k` takes Newton (`ℓ = 0`),
odd `k` takes Broyden "bad" quasi-Newton (`ℓ = 1`) from `(J_{k-1})⁻¹`, updating with
`α k ∈ [0, 1]` while preserving `x (k + 1), z (k + 1) > 0`. -/
noncomputable def IsAlgo1Step [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (x : ℕ → n → ℝ) (lam : ℕ → m → ℝ) (z : ℕ → n → ℝ)
    (dx : ℕ → n → ℝ) (dlam : ℕ → m → ℝ) (dz : ℕ → n → ℝ)
    (α σ : ℕ → ℝ) (k : ℕ) : Prop :=
  (Even k → IsNewtonStep A b c (x k) (lam k) (z k) (σ k) (dx k) (dlam k) (dz k)) ∧
  (Odd k →
    IsQNStep A b c (kktJacobian A (x (k - 1)) (z (k - 1)))⁻¹
      (secantS (α (k - 1)) (dx (k - 1)) (dlam (k - 1)) (dz (k - 1)))
      (secantY A b c (x (k - 1)) (lam (k - 1)) (z (k - 1)) (x k) (lam k) (z k))
      (x k) (lam k) (z k) (σ k) (dx k) (dlam k) (dz k)) ∧
  x (k + 1) = x k + α k • dx k ∧
  lam (k + 1) = lam k + α k • dlam k ∧
  z (k + 1) = z k + α k • dz k ∧
  α k ∈ Set.Icc 0 1 ∧
  (∀ j, 0 < x (k + 1) j) ∧ (∀ j, 0 < z (k + 1) j)

theorem isAlgo1Step_def [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (x : ℕ → n → ℝ) (lam : ℕ → m → ℝ) (z : ℕ → n → ℝ)
    (dx : ℕ → n → ℝ) (dlam : ℕ → m → ℝ) (dz : ℕ → n → ℝ)
    (α σ : ℕ → ℝ) (k : ℕ) :
    IsAlgo1Step A b c x lam z dx dlam dz α σ k =
      ((Even k → IsNewtonStep A b c (x k) (lam k) (z k) (σ k) (dx k) (dlam k) (dz k)) ∧
      (Odd k →
        IsQNStep A b c (kktJacobian A (x (k - 1)) (z (k - 1)))⁻¹
          (secantS (α (k - 1)) (dx (k - 1)) (dlam (k - 1)) (dz (k - 1)))
          (secantY A b c (x (k - 1)) (lam (k - 1)) (z (k - 1)) (x k) (lam k) (z k))
          (x k) (lam k) (z k) (σ k) (dx k) (dlam k) (dz k)) ∧
      x (k + 1) = x k + α k • dx k ∧
      lam (k + 1) = lam k + α k • dlam k ∧
      z (k + 1) = z k + α k • dz k ∧
      α k ∈ Set.Icc 0 1 ∧
      (∀ j, 0 < x (k + 1) j) ∧ (∀ j, 0 < z (k + 1) j)) := by rfl

@[simp] theorem isAlgo1Step_iff [DecidableEq m] [DecidableEq n] {A : Matrix m n ℝ} {b : m → ℝ}
    {c : n → ℝ} {x : ℕ → n → ℝ} {lam : ℕ → m → ℝ} {z : ℕ → n → ℝ}
    {dx : ℕ → n → ℝ} {dlam : ℕ → m → ℝ} {dz : ℕ → n → ℝ}
    {α σ : ℕ → ℝ} {k : ℕ} :
    IsAlgo1Step A b c x lam z dx dlam dz α σ k ↔
      (Even k → IsNewtonStep A b c (x k) (lam k) (z k) (σ k) (dx k) (dlam k) (dz k)) ∧
      (Odd k →
        IsQNStep A b c (kktJacobian A (x (k - 1)) (z (k - 1)))⁻¹
          (secantS (α (k - 1)) (dx (k - 1)) (dlam (k - 1)) (dz (k - 1)))
          (secantY A b c (x (k - 1)) (lam (k - 1)) (z (k - 1)) (x k) (lam k) (z k))
          (x k) (lam k) (z k) (σ k) (dx k) (dlam k) (dz k)) ∧
      x (k + 1) = x k + α k • dx k ∧
      lam (k + 1) = lam k + α k • dlam k ∧
      z (k + 1) = z k + α k • dz k ∧
      α k ∈ Set.Icc 0 1 ∧
      (∀ j, 0 < x (k + 1) j) ∧ (∀ j, 0 < z (k + 1) j) := Iff.rfl

/-- Full sequence trace of Algorithm 1 (`alg:pdqnipm`) initialized at `(x 0, lam 0, z 0) > 0`. -/
noncomputable def IsAlgo1Trace [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (x : ℕ → n → ℝ) (lam : ℕ → m → ℝ) (z : ℕ → n → ℝ)
    (dx : ℕ → n → ℝ) (dlam : ℕ → m → ℝ) (dz : ℕ → n → ℝ)
    (α σ : ℕ → ℝ) : Prop :=
  (∀ j, 0 < x 0 j) ∧ (∀ j, 0 < z 0 j) ∧
  ∀ k, IsAlgo1Step A b c x lam z dx dlam dz α σ k

theorem isAlgo1Trace_def [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (x : ℕ → n → ℝ) (lam : ℕ → m → ℝ) (z : ℕ → n → ℝ)
    (dx : ℕ → n → ℝ) (dlam : ℕ → m → ℝ) (dz : ℕ → n → ℝ)
    (α σ : ℕ → ℝ) :
    IsAlgo1Trace A b c x lam z dx dlam dz α σ =
      ((∀ j, 0 < x 0 j) ∧ (∀ j, 0 < z 0 j) ∧
      ∀ k, IsAlgo1Step A b c x lam z dx dlam dz α σ k) := by rfl

@[simp] theorem isAlgo1Trace_iff [DecidableEq m] [DecidableEq n] {A : Matrix m n ℝ} {b : m → ℝ}
    {c : n → ℝ} {x : ℕ → n → ℝ} {lam : ℕ → m → ℝ} {z : ℕ → n → ℝ}
    {dx : ℕ → n → ℝ} {dlam : ℕ → m → ℝ} {dz : ℕ → n → ℝ}
    {α σ : ℕ → ℝ} :
    IsAlgo1Trace A b c x lam z dx dlam dz α σ ↔
      (∀ j, 0 < x 0 j) ∧ (∀ j, 0 < z 0 j) ∧
      ∀ k, IsAlgo1Step A b c x lam z dx dlam dz α σ k := Iff.rfl

theorem IsAlgo1Trace.x_pos [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {x : ℕ → n → ℝ} {lam : ℕ → m → ℝ} {z : ℕ → n → ℝ}
    {dx : ℕ → n → ℝ} {dlam : ℕ → m → ℝ} {dz : ℕ → n → ℝ} {α σ : ℕ → ℝ}
    (ht : IsAlgo1Trace A b c x lam z dx dlam dz α σ) (k : ℕ) (j : n) : 0 < x k j := by
  cases k with
  | zero => exact ht.1 j
  | succ k => exact (ht.2.2 k).2.2.2.2.2.2.1 j

theorem IsAlgo1Trace.z_pos [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {x : ℕ → n → ℝ} {lam : ℕ → m → ℝ} {z : ℕ → n → ℝ}
    {dx : ℕ → n → ℝ} {dlam : ℕ → m → ℝ} {dz : ℕ → n → ℝ} {α σ : ℕ → ℝ}
    (ht : IsAlgo1Trace A b c x lam z dx dlam dz α σ) (k : ℕ) (j : n) : 0 < z k j := by
  cases k with
  | zero => exact ht.2.1 j
  | succ k => exact (ht.2.2 k).2.2.2.2.2.2.2 j

/-- Consecutive two-step Newton (iteration `k`) followed by `ℓ = 1` quasi-Newton
(iteration `k + 1`) configuration, capturing the recurring setting of Sections 2–4. -/
noncomputable def IsNewtonQNPair [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (xk : n → ℝ) (lamk : m → ℝ) (zk : n → ℝ) (σk αk : ℝ)
    (dxk : n → ℝ) (dlamk : m → ℝ) (dzk : n → ℝ)
    (xk1 : n → ℝ) (lamk1 : m → ℝ) (zk1 : n → ℝ) (σk1 αbar : ℝ)
    (dxk1 : n → ℝ) (dlamk1 : m → ℝ) (dzk1 : n → ℝ)
    (xk2 : n → ℝ) (lamk2 : m → ℝ) (zk2 : n → ℝ) : Prop :=
  (∀ j, 0 < xk j) ∧ (∀ j, 0 < zk j) ∧
  (∀ j, 0 < xk1 j) ∧ (∀ j, 0 < zk1 j) ∧
  IsNewtonStep A b c xk lamk zk σk dxk dlamk dzk ∧
  xk1 = xk + αk • dxk ∧ lamk1 = lamk + αk • dlamk ∧ zk1 = zk + αk • dzk ∧
  IsQNStep A b c (kktJacobian A xk zk)⁻¹
    (secantS αk dxk dlamk dzk) (secantY A b c xk lamk zk xk1 lamk1 zk1)
    xk1 lamk1 zk1 σk1 dxk1 dlamk1 dzk1 ∧
  xk2 = xk1 + αbar • dxk1 ∧ lamk2 = lamk1 + αbar • dlamk1 ∧ zk2 = zk1 + αbar • dzk1

theorem isNewtonQNPair_def [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (xk : n → ℝ) (lamk : m → ℝ) (zk : n → ℝ) (σk αk : ℝ)
    (dxk : n → ℝ) (dlamk : m → ℝ) (dzk : n → ℝ)
    (xk1 : n → ℝ) (lamk1 : m → ℝ) (zk1 : n → ℝ) (σk1 αbar : ℝ)
    (dxk1 : n → ℝ) (dlamk1 : m → ℝ) (dzk1 : n → ℝ)
    (xk2 : n → ℝ) (lamk2 : m → ℝ) (zk2 : n → ℝ) :
    IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
        xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2 =
      ((∀ j, 0 < xk j) ∧ (∀ j, 0 < zk j) ∧
      (∀ j, 0 < xk1 j) ∧ (∀ j, 0 < zk1 j) ∧
      IsNewtonStep A b c xk lamk zk σk dxk dlamk dzk ∧
      xk1 = xk + αk • dxk ∧ lamk1 = lamk + αk • dlamk ∧ zk1 = zk + αk • dzk ∧
      IsQNStep A b c (kktJacobian A xk zk)⁻¹
        (secantS αk dxk dlamk dzk) (secantY A b c xk lamk zk xk1 lamk1 zk1)
        xk1 lamk1 zk1 σk1 dxk1 dlamk1 dzk1 ∧
      xk2 = xk1 + αbar • dxk1 ∧ lamk2 = lamk1 + αbar • dlamk1 ∧
      zk2 = zk1 + αbar • dzk1) := by rfl

@[simp] theorem isNewtonQNPair_iff [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {σk1 αbar : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    {xk2 : n → ℝ} {lamk2 : m → ℝ} {zk2 : n → ℝ} :
    IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
        xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2 ↔
      (∀ j, 0 < xk j) ∧ (∀ j, 0 < zk j) ∧
      (∀ j, 0 < xk1 j) ∧ (∀ j, 0 < zk1 j) ∧
      IsNewtonStep A b c xk lamk zk σk dxk dlamk dzk ∧
      xk1 = xk + αk • dxk ∧ lamk1 = lamk + αk • dlamk ∧ zk1 = zk + αk • dzk ∧
      IsQNStep A b c (kktJacobian A xk zk)⁻¹
        (secantS αk dxk dlamk dzk) (secantY A b c xk lamk zk xk1 lamk1 zk1)
        xk1 lamk1 zk1 σk1 dxk1 dlamk1 dzk1 ∧
      xk2 = xk1 + αbar • dxk1 ∧ lamk2 = lamk1 + αbar • dlamk1 ∧
      zk2 = zk1 + αbar • dzk1 := Iff.rfl

theorem IsAlgo1Trace.newtonQNPair_at_two_mul [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {x : ℕ → n → ℝ} {lam : ℕ → m → ℝ} {z : ℕ → n → ℝ}
    {dx : ℕ → n → ℝ} {dlam : ℕ → m → ℝ} {dz : ℕ → n → ℝ} {α σ : ℕ → ℝ}
    (ht : IsAlgo1Trace A b c x lam z dx dlam dz α σ) (j : ℕ) :
    IsNewtonQNPair A b c (x (2 * j)) (lam (2 * j)) (z (2 * j)) (σ (2 * j)) (α (2 * j))
      (dx (2 * j)) (dlam (2 * j)) (dz (2 * j))
      (x (2 * j + 1)) (lam (2 * j + 1)) (z (2 * j + 1)) (σ (2 * j + 1)) (α (2 * j + 1))
      (dx (2 * j + 1)) (dlam (2 * j + 1)) (dz (2 * j + 1))
      (x (2 * j + 2)) (lam (2 * j + 2)) (z (2 * j + 2)) := by
  have hk := ht.2.2 (2 * j)
  have hk1 := ht.2.2 (2 * j + 1)
  have heven : Even (2 * j) := ⟨j, by ring⟩
  have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
  refine ⟨ht.x_pos (2 * j), ht.z_pos (2 * j), ht.x_pos (2 * j + 1), ht.z_pos (2 * j + 1),
    hk.1 heven, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, ?_, hk1.2.2.1, hk1.2.2.2.1, hk1.2.2.2.2.1⟩
  have hq := hk1.2.1 hodd
  simpa only [Nat.add_sub_cancel] using hq

end Algorithm1

section Neighborhoods

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Strictly feasible primal–dual set `ℱ` (`a:pdfeas`). -/
def InFeasibleSet (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) : Prop :=
  A *ᵥ x = b ∧ Aᵀ *ᵥ lam + z = c ∧ (∀ j, 0 < x j) ∧ (∀ j, 0 < z j)

theorem inFeasibleSet_def (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) :
    InFeasibleSet A b c x lam z =
      (A *ᵥ x = b ∧ Aᵀ *ᵥ lam + z = c ∧ (∀ j, 0 < x j) ∧ (∀ j, 0 < z j)) := by rfl

@[simp] theorem inFeasibleSet_iff {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} :
    InFeasibleSet A b c x lam z ↔
      A *ᵥ x = b ∧ Aᵀ *ᵥ lam + z = c ∧ (∀ j, 0 < x j) ∧ (∀ j, 0 < z j) := Iff.rfl

theorem InFeasibleSet.primal_eq {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} (h : InFeasibleSet A b c x lam z) : A *ᵥ x = b := h.1

theorem InFeasibleSet.dual_eq {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} (h : InFeasibleSet A b c x lam z) :
    Aᵀ *ᵥ lam + z = c := h.2.1

theorem InFeasibleSet.x_pos {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} (h : InFeasibleSet A b c x lam z) (j : n) :
    0 < x j := h.2.2.1 j

theorem InFeasibleSet.z_pos {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} (h : InFeasibleSet A b c x lam z) (j : n) :
    0 < z j := h.2.2.2 j

theorem InFeasibleSet.primalResidual_eq_zero {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} (h : InFeasibleSet A b c x lam z) :
    primalResidual A b x = 0 := primalResidual_eq_zero_iff.mpr h.primal_eq

theorem InFeasibleSet.dualResidual_eq_zero {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} (h : InFeasibleSet A b c x lam z) :
    dualResidual 0 A c x lam z = 0 := by
  rw [dualResidual_eq_zero_iff, Matrix.zero_mulVec, sub_zero]
  exact h.dual_eq

/-- Short-step Euclidean neighborhood `𝒩₂(θ)` (`n2`). -/
def InN2Nbhd (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (θ : ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) : Prop :=
  InFeasibleSet A b c x lam z ∧
    vecNorm (fun j ↦ x j * z j - compMeasure x z) ≤ θ * compMeasure x z

theorem inN2Nbhd_def (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (θ : ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) :
    InN2Nbhd A b c θ x lam z =
      (InFeasibleSet A b c x lam z ∧
        vecNorm (fun j ↦ x j * z j - compMeasure x z) ≤ θ * compMeasure x z) := by rfl

@[simp] theorem inN2Nbhd_iff {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {θ : ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} :
    InN2Nbhd A b c θ x lam z ↔
      InFeasibleSet A b c x lam z ∧
        vecNorm (fun j ↦ x j * z j - compMeasure x z) ≤ θ * compMeasure x z := Iff.rfl

theorem InN2Nbhd.inFeasibleSet {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {θ : ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} (h : InN2Nbhd A b c θ x lam z) :
    InFeasibleSet A b c x lam z := h.1

theorem InN2Nbhd.norm_le {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {θ : ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} (h : InN2Nbhd A b c θ x lam z) :
    vecNorm (fun j ↦ x j * z j - compMeasure x z) ≤ θ * compMeasure x z := h.2

/-- Feasible symmetric neighborhood `𝒩_s(γ)` (`ns`). -/
def InNsNbhd (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (γ : ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) : Prop :=
  InFeasibleSet A b c x lam z ∧
    ∀ j, γ * compMeasure x z ≤ x j * z j ∧ x j * z j ≤ compMeasure x z / γ

theorem inNsNbhd_def (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (γ : ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) :
    InNsNbhd A b c γ x lam z =
      (InFeasibleSet A b c x lam z ∧
        ∀ j, γ * compMeasure x z ≤ x j * z j ∧ x j * z j ≤ compMeasure x z / γ) := by rfl

@[simp] theorem inNsNbhd_iff {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {γ : ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} :
    InNsNbhd A b c γ x lam z ↔
      InFeasibleSet A b c x lam z ∧
        ∀ j, γ * compMeasure x z ≤ x j * z j ∧ x j * z j ≤ compMeasure x z / γ := Iff.rfl

theorem InNsNbhd.inFeasibleSet {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {γ : ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} (h : InNsNbhd A b c γ x lam z) :
    InFeasibleSet A b c x lam z := h.1

theorem InNsNbhd.comp_lower {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {γ : ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} (h : InNsNbhd A b c γ x lam z) (j : n) :
    γ * compMeasure x z ≤ x j * z j := (h.2 j).1

theorem InNsNbhd.comp_upper {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {γ : ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} (h : InNsNbhd A b c γ x lam z) (j : n) :
    x j * z j ≤ compMeasure x z / γ := (h.2 j).2

theorem inNsNbhd_iff_feasible_inCentralPathNbhd {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {γ β mu0 : ℝ} {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} :
    InNsNbhd A b c γ x lam z ↔
      A *ᵥ x = b ∧ Aᵀ *ᵥ lam + z = c ∧
        InCentralPathNbhd 0 A b c γ β 0 0 mu0 x lam z := by
  constructor
  · rintro ⟨hf, hcomp⟩
    refine ⟨hf.primal_eq, hf.dual_eq, ?_⟩
    rw [inCentralPathNbhd_iff, hf.primalResidual_eq_zero, hf.dualResidual_eq_zero, vecNorm_zero]
    exact ⟨hf.x_pos, hf.z_pos, hcomp, by simp, by simp⟩
  · rintro ⟨hp, hd, hcp⟩
    exact ⟨⟨hp, hd, hcp.x_pos, hcp.s_pos⟩, fun j ↦ ⟨hcp.comp_lower j, hcp.comp_upper j⟩⟩

/-- Combined primal–dual infeasibility vector `(r_b, r_c) = (A x - b, Aᵀ λ + z - c)`. -/
def combinedResidual (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) : m ⊕ n → ℝ :=
  Sum.elim (-primalResidual A b x) (-dualResidual 0 A c x lam z)

theorem combinedResidual_def (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) :
    combinedResidual A b c x lam z =
      Sum.elim (-primalResidual A b x) (-dualResidual 0 A c x lam z) := by rfl

@[simp] theorem combinedResidual_inl (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) (i : m) :
    combinedResidual A b c x lam z (Sum.inl i) = (A *ᵥ x) i - b i := by
  simp [combinedResidual_def, primalResidual_apply]

@[simp] theorem combinedResidual_inr (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) (j : n) :
    combinedResidual A b c x lam z (Sum.inr j) = (Aᵀ *ᵥ lam) j + z j - c j := by
  simp only [combinedResidual_def, Sum.elim_inr, Pi.neg_apply, dualResidual_apply,
    Matrix.zero_mulVec, Pi.zero_apply]
  ring

/-- Infeasible symmetric neighborhood `𝒩_s(γ, β)` (`infeas`). -/
def InInfeasibleNsNbhd (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (γ β r0Norm mu0 : ℝ) (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) : Prop :=
  vecNorm (combinedResidual A b c x lam z) ≤ (r0Norm / mu0) * β * compMeasure x z ∧
    (∀ j, 0 < x j) ∧ (∀ j, 0 < z j) ∧
    ∀ j, γ * compMeasure x z ≤ x j * z j ∧ x j * z j ≤ compMeasure x z / γ

theorem inInfeasibleNsNbhd_def (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (γ β r0Norm mu0 : ℝ) (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) :
    InInfeasibleNsNbhd A b c γ β r0Norm mu0 x lam z =
      (vecNorm (combinedResidual A b c x lam z) ≤ (r0Norm / mu0) * β * compMeasure x z ∧
        (∀ j, 0 < x j) ∧ (∀ j, 0 < z j) ∧
        ∀ j, γ * compMeasure x z ≤ x j * z j ∧ x j * z j ≤ compMeasure x z / γ) := by rfl

@[simp] theorem inInfeasibleNsNbhd_iff {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {γ β r0Norm mu0 : ℝ} {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} :
    InInfeasibleNsNbhd A b c γ β r0Norm mu0 x lam z ↔
      vecNorm (combinedResidual A b c x lam z) ≤ (r0Norm / mu0) * β * compMeasure x z ∧
        (∀ j, 0 < x j) ∧ (∀ j, 0 < z j) ∧
        ∀ j, γ * compMeasure x z ≤ x j * z j ∧ x j * z j ≤ compMeasure x z / γ := Iff.rfl

theorem InInfeasibleNsNbhd.residual_le {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {γ β r0Norm mu0 : ℝ} {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ}
    (h : InInfeasibleNsNbhd A b c γ β r0Norm mu0 x lam z) :
    vecNorm (combinedResidual A b c x lam z) ≤ (r0Norm / mu0) * β * compMeasure x z := h.1

theorem InInfeasibleNsNbhd.x_pos {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {γ β r0Norm mu0 : ℝ} {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ}
    (h : InInfeasibleNsNbhd A b c γ β r0Norm mu0 x lam z) (j : n) : 0 < x j := h.2.1 j

theorem InInfeasibleNsNbhd.z_pos {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {γ β r0Norm mu0 : ℝ} {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ}
    (h : InInfeasibleNsNbhd A b c γ β r0Norm mu0 x lam z) (j : n) : 0 < z j := h.2.2.1 j

theorem InInfeasibleNsNbhd.comp_lower {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {γ β r0Norm mu0 : ℝ} {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ}
    (h : InInfeasibleNsNbhd A b c γ β r0Norm mu0 x lam z) (j : n) :
    γ * compMeasure x z ≤ x j * z j := (h.2.2.2 j).1

theorem InInfeasibleNsNbhd.comp_upper {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {γ β r0Norm mu0 : ℝ} {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ}
    (h : InInfeasibleNsNbhd A b c γ β r0Norm mu0 x lam z) (j : n) :
    x j * z j ≤ compMeasure x z / γ := (h.2.2.2 j).2

theorem InInfeasibleNsNbhd.to_inCentralPathNbhd {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {γ β r0Norm mu0 : ℝ} {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ}
    (h : InInfeasibleNsNbhd A b c γ β r0Norm mu0 x lam z) :
    InCentralPathNbhd 0 A b c γ β r0Norm r0Norm mu0 x lam z := by
  have hsq : vecNorm (combinedResidual A b c x lam z) ^ 2 =
      vecNorm (primalResidual A b x) ^ 2 + vecNorm (dualResidual 0 A c x lam z) ^ 2 := by
    rw [combinedResidual_def, vecNorm_sumElim_sq, vecNorm_neg, vecNorm_neg]
  have hpr : vecNorm (primalResidual A b x) ≤ vecNorm (combinedResidual A b c x lam z) := by
    apply le_of_sq_le_sq _ (vecNorm_nonneg _)
    linarith [sq_nonneg (vecNorm (dualResidual 0 A c x lam z))]
  have hdr : vecNorm (dualResidual 0 A c x lam z) ≤ vecNorm (combinedResidual A b c x lam z) := by
    apply le_of_sq_le_sq _ (vecNorm_nonneg _)
    linarith [sq_nonneg (vecNorm (primalResidual A b x))]
  have hmul : (r0Norm / mu0) * β * compMeasure x z = r0Norm * β * (compMeasure x z / mu0) := by
    ring
  rw [inCentralPathNbhd_iff]
  exact ⟨h.x_pos, h.z_pos, h.2.2.2, hpr.trans (h.residual_le.trans_eq hmul),
    hdr.trans (h.residual_le.trans_eq hmul)⟩

/-- Infeasible sufficient-decrease and neighborhood preservation condition (`t:inf:sufdec`). -/
def InfSufficientDecrease (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (γ β r0Norm mu0 αDec : ℝ) (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ)
    (dx : n → ℝ) (dlam : m → ℝ) (dz : n → ℝ) (α : ℝ) : Prop :=
  InInfeasibleNsNbhd A b c γ β r0Norm mu0 (x + α • dx) (lam + α • dlam) (z + α • dz) ∧
    compMeasure (x + α • dx) (z + α • dz) ≤ (1 - αDec * α) * compMeasure x z

theorem infSufficientDecrease_def (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (γ β r0Norm mu0 αDec : ℝ) (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ)
    (dx : n → ℝ) (dlam : m → ℝ) (dz : n → ℝ) (α : ℝ) :
    InfSufficientDecrease A b c γ β r0Norm mu0 αDec x lam z dx dlam dz α =
      (InInfeasibleNsNbhd A b c γ β r0Norm mu0 (x + α • dx) (lam + α • dlam) (z + α • dz) ∧
        compMeasure (x + α • dx) (z + α • dz) ≤ (1 - αDec * α) * compMeasure x z) := by rfl

@[simp] theorem infSufficientDecrease_iff {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {γ β r0Norm mu0 αDec : ℝ} {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ}
    {dx : n → ℝ} {dlam : m → ℝ} {dz : n → ℝ} {α : ℝ} :
    InfSufficientDecrease A b c γ β r0Norm mu0 αDec x lam z dx dlam dz α ↔
      InInfeasibleNsNbhd A b c γ β r0Norm mu0 (x + α • dx) (lam + α • dlam) (z + α • dz) ∧
        compMeasure (x + α • dx) (z + α • dz) ≤ (1 - αDec * α) * compMeasure x z := Iff.rfl

end Neighborhoods

end Papers.arxiv_2208_08771
