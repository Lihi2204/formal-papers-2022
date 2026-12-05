module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Kanzow, Alexandra Schwarz, Felix Weiß, "The Sparse(st) Optimization Problem:
Reformulations, Optimality, Stationarity, and Numerical Results", arXiv:2210.09589 (v1,
preprint dated October 6, 2022; arXiv submission 2022-10-18), https://arxiv.org/abs/2210.09589.
Original paper copyright (c) 2022 Christian Kanzow, Alexandra Schwarz, Felix Weiß, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.CriticalCone
public import Papers.arxiv_2210_09589.Stationarity

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Sparse Second-Order Optimality Conditions

Second-order optimality theory for `(SPO)` from `arXiv:2210.09589v1` (Section 5):

1. **Sparse critical cone and critical subspace (Definition 5.1)**:
   `criticalConeSPO`, `criticalSubspaceSPO`, and their identification with `kktCriticalCone` and
   `strongCriticalSubspace` of `tightenedNLP`, `(SPOlin)`, and `(SPOsq)`.
2. **Sparse second-order sufficiency (Definition 5.2: `HasSPSOSC`, `HasStrongSPSOSC`)**:
   weak and strong sparse second-order sufficient conditions on `hessianMatrix (lagrangianSP ...)`,
   together with the block Hessian decomposition `\eqref{AuxEq1}`.
3. **Second-order sufficiency theorem (Theorem 5.3)**:
   transfer of (strong) `SP-SOSC` to (strong) SOSC of `(SPOlin)` and `(SPOsq)` and local
   (indeed strict local) optimality for `(SPO)`.
4. **Second-order necessary condition (Theorem 5.4, lines 1136–1144)**:
   under `SP-LICQ`, any local minimizer of `(SPO)` admits unique S-stationarity multipliers
   satisfying nonnegative curvature of `L^{SP}` on `criticalConeSPO`.

## Main declarations

- `criticalConeSPO`, `criticalSubspaceSPO`,
  `strongCriticalSubspace`, `HasStrongSOSC`,
  `HasSPSOSC`, `HasStrongSPSOSC`.
- `criticalConeSPO_eq_tightenedNLP`,
  `mem_criticalCone_spoLinNLP_iff`,
  `mem_criticalCone_spoSqNLP_iff`.
- `spoLinNLP_lagrangianSecondDeriv_eq`,
  `spoSqNLP_lagrangianSecondDeriv_eq`.
- `spoLinNLP_hasSOSC_of_hasSPSOSC`,
  `spoLinNLP_hasStrongSOSC_of_hasStrongSPSOSC`,
  `spoSqNLP_hasSOSC_of_hasSPSOSC`,
  `spoSqNLP_hasStrongSOSC_of_hasStrongSPSOSC`,
  `isStrictLocalMinOn_spoObj_of_hasSPSOSC`,
  `isLocalMinOn_spoObj_of_hasSPSOSC`.
- `secondOrder_necessity_of_isLocalMinOn_hasSPLICQ`.

## Source correspondence

Corresponds to `PaperUmformulierung.tex` Section 5:
- Definition 5.1 (`Def:SOSC`, lines 995–1010): `criticalConeSPO`, `criticalSubspaceSPO`,
  `criticalConeSPO_eq_tightenedNLP`.
- Definition 5.2 (lines 1024–1037): `HasSPSOSC`, `HasStrongSPSOSC`.
- Lines 1071–1097: `mem_criticalCone_spoLinNLP_iff`, `mem_strongCriticalSubspace_spoLinNLP_iff`,
  `mem_criticalCone_spoSqNLP_iff`, `mem_strongCriticalSubspace_spoSqNLP_iff`.
- `\eqref{AuxEq1}` (lines 1099–1105): `spoLinNLP_lagrangianSecondDeriv_eq`,
  `spoSqNLP_lagrangianSecondDeriv_eq`.
- Theorem 5.3 (`Thm:SP-SOSC`, lines 1045–1053): `spoLinNLP_hasSOSC_of_hasSPSOSC`,
  `spoLinNLP_hasStrongSOSC_of_hasStrongSPSOSC`, `spoSqNLP_hasSOSC_of_hasSPSOSC`,
  `spoSqNLP_hasStrongSOSC_of_hasStrongSPSOSC`, `isLocalMinOn_spoObj_of_hasSPSOSC`,
  `isStrictLocalMinOn_spoObj_of_hasSPSOSC`.
- Theorem 5.4 (lines 1136–1144): `secondOrder_necessity_of_isLocalMinOn_hasSPLICQ`.
-/

public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2210_09589

/-! ### 1. Sparse Critical Cone, Critical Subspace, and Strong Critical Subspace -/

section CriticalCones

/-- **Definition 5.1**: Sparse critical cone `C^{SPO}(x*, λ*)` of `(SPO)` at
`x*` with multiplier `λ*`. -/
def criticalConeSPO {n m p : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {d | (∀ j ∈ activeIneqSet g xStar, 0 < lam j → ⟪∇ (fun x ↦ g x j) xStar, d⟫_ℝ = 0) ∧
    (∀ j ∈ activeIneqSet g xStar, lam j = 0 → ⟪∇ (fun x ↦ g x j) xStar, d⟫_ℝ ≤ 0) ∧
    (∀ k : Fin p, ⟪∇ (fun x ↦ h x k) xStar, d⟫_ℝ = 0) ∧
    (∀ i ∈ zeroIndexSet xStar, d i = 0)}

/-- Membership characterization for `criticalConeSPO`. -/
@[grind =] theorem mem_criticalConeSPO_iff {n m p : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {xStar : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {d : EuclideanSpace ℝ (Fin n)} :
    d ∈ criticalConeSPO g h xStar lam ↔
      (∀ j ∈ activeIneqSet g xStar, 0 < lam j → ⟪∇ (fun x ↦ g x j) xStar, d⟫_ℝ = 0) ∧
      (∀ j ∈ activeIneqSet g xStar, lam j = 0 → ⟪∇ (fun x ↦ g x j) xStar, d⟫_ℝ ≤ 0) ∧
      (∀ k : Fin p, ⟪∇ (fun x ↦ h x k) xStar, d⟫_ℝ = 0) ∧
      (∀ i ∈ zeroIndexSet xStar, d i = 0) := by rfl

/-- **Definition 5.1**: Sparse critical subspace `SC^{SPO}(x*, λ*)` of `(SPO)`
at `x*` with multiplier `λ*`. -/
noncomputable def criticalSubspaceSPO {n m p : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {d | (∀ j ∈ activeIneqSet g xStar, 0 < lam j → ⟪∇ (fun x ↦ g x j) xStar, d⟫_ℝ = 0) ∧
    (∀ k : Fin p, ⟪∇ (fun x ↦ h x k) xStar, d⟫_ℝ = 0) ∧
    (∀ i ∈ zeroIndexSet xStar, d i = 0)}
  add_mem' ha hb :=
    ⟨fun j hj hlam ↦ by rw [inner_add_right, ha.1 j hj hlam, hb.1 j hj hlam, add_zero],
      fun k ↦ by rw [inner_add_right, ha.2.1 k, hb.2.1 k, add_zero],
      fun i hi ↦ by simp [ha.2.2 i hi, hb.2.2 i hi]⟩
  zero_mem' := ⟨fun _ _ _ ↦ inner_zero_right _, fun _ ↦ inner_zero_right _, fun _ _ ↦ rfl⟩
  smul_mem' c _ ha :=
    ⟨fun j hj hlam ↦ by rw [inner_smul_right, ha.1 j hj hlam, mul_zero],
      fun k ↦ by rw [inner_smul_right, ha.2.1 k, mul_zero],
      fun i hi ↦ by simp [ha.2.2 i hi]⟩

/-- Membership characterization for `criticalSubspaceSPO`. -/
@[grind =] theorem mem_criticalSubspaceSPO_iff {n m p : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {xStar : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {d : EuclideanSpace ℝ (Fin n)} :
    d ∈ criticalSubspaceSPO g h xStar lam ↔
      (∀ j ∈ activeIneqSet g xStar, 0 < lam j → ⟪∇ (fun x ↦ g x j) xStar, d⟫_ℝ = 0) ∧
      (∀ k : Fin p, ⟪∇ (fun x ↦ h x k) xStar, d⟫_ℝ = 0) ∧
      (∀ i ∈ zeroIndexSet xStar, d i = 0) := by rfl

/-- Inclusion of `criticalConeSPO` in `criticalSubspaceSPO`. -/
theorem criticalConeSPO_subset_criticalSubspaceSPO {n m p : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    criticalConeSPO g h xStar lam ⊆ (criticalSubspaceSPO g h xStar lam : Set _) := by
  intro _ hd
  rw [mem_criticalConeSPO_iff] at hd
  rw [SetLike.mem_coe, mem_criticalSubspaceSPO_iff]
  exact ⟨hd.1, hd.2.2⟩

/-- Strong critical subspace `SC(x, λ)` of an `Optimization.NonlinearProgram`, enforcing equality
on equalities and on active inequalities with strictly positive multiplier `λ_j > 0`. -/
def strongCriticalSubspace {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Optimization.NonlinearProgram E ιEq ιIneq) (x : E) (lam : ιIneq → ℝ) : Submodule ℝ E where
  carrier := {d | (∀ i, fderiv ℝ (P.eqCon i) x d = 0) ∧
    (∀ j ∈ P.activeSet x, 0 < lam j → fderiv ℝ (P.ineqCon j) x d = 0)}
  add_mem' ha hb :=
    ⟨fun i ↦ by rw [map_add, ha.1 i, hb.1 i, add_zero],
      fun j hj hl ↦ by rw [map_add, ha.2 j hj hl, hb.2 j hj hl, add_zero]⟩
  zero_mem' := ⟨fun _ ↦ map_zero _, fun _ _ _ ↦ map_zero _⟩
  smul_mem' c _ ha :=
    ⟨fun i ↦ by rw [map_smul, ha.1 i, smul_zero],
      fun j hj hl ↦ by rw [map_smul, ha.2 j hj hl, smul_zero]⟩

/-- Membership characterization for `strongCriticalSubspace`. -/
@[grind =] theorem mem_strongCriticalSubspace_iff {E ιEq ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Optimization.NonlinearProgram E ιEq ιIneq) {x d : E} {lam : ιIneq → ℝ} :
    d ∈ strongCriticalSubspace P x lam ↔
      (∀ i, fderiv ℝ (P.eqCon i) x d = 0) ∧
      (∀ j ∈ P.activeSet x, 0 < lam j → fderiv ℝ (P.ineqCon j) x d = 0) := by rfl

/-- Inclusion of `P.kktCriticalCone` in `strongCriticalSubspace`. -/
theorem criticalCone_subset_strongCriticalSubspace {E ιEq ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Optimization.NonlinearProgram E ιEq ιIneq) (x : E) (lam : ιIneq → ℝ) :
    P.kktCriticalCone x lam ⊆ (strongCriticalSubspace P x lam : Set E) := by
  intro _ hd
  rw [P.mem_kktCriticalCone_iff, P.mem_linearizedFeasibleCone_iff] at hd
  rw [SetLike.mem_coe, mem_strongCriticalSubspace_iff]
  exact ⟨hd.1.1, hd.2⟩

/-- Submodule inclusion of `P.activeKernel` in `strongCriticalSubspace`. -/
theorem activeKernel_subset_strongCriticalSubspace {E ιEq ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Optimization.NonlinearProgram E ιEq ιIneq) (x : E) (lam : ιIneq → ℝ) :
    P.activeKernel x ≤ strongCriticalSubspace P x lam := by
  intro _ hd
  rw [P.mem_activeKernel_iff] at hd
  rw [mem_strongCriticalSubspace_iff]
  exact ⟨hd.1, fun j hj _ ↦ hd.2 j hj⟩

/-- Strong Second-Order Sufficient Condition on `strongCriticalSubspace P x lam`. -/
def HasStrongSOSC {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEq] [Fintype ιIneq] (P : Optimization.NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) : Prop :=
  ∀ d ∈ strongCriticalSubspace P x lam, d ≠ 0 → 0 < P.lagrangianSecondDeriv x μ lam d d

/-- Expanded characterization of `HasStrongSOSC`. -/
@[grind =] theorem hasStrongSOSC_iff {E ιEq ιIneq : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (P : Optimization.NonlinearProgram E ιEq ιIneq) (x : E) (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    HasStrongSOSC P x μ lam ↔
      ∀ d ∈ strongCriticalSubspace P x lam, d ≠ 0 → 0 < P.lagrangianSecondDeriv x μ lam d d := by
  rfl

/-- `HasStrongSOSC` implies `HasSOSC` on `kktCriticalCone`. -/
theorem HasStrongSOSC.hasSOSC {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEq] [Fintype ιIneq] {P : Optimization.NonlinearProgram E ιEq ιIneq} {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (h : HasStrongSOSC P x μ lam) : P.HasSOSC x μ lam := by
  intro d hd hne
  exact (hasStrongSOSC_iff P x μ lam).1 h d
    (criticalCone_subset_strongCriticalSubspace P x lam hd) hne

/-- `HasStrongSOSC` implies `HasSSOSC` on `activeKernel`. -/
theorem HasStrongSOSC.hasSSOSC {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEq] [Fintype ιIneq] {P : Optimization.NonlinearProgram E ιEq ιIneq} {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (h : HasStrongSOSC P x μ lam) : P.HasSSOSC x μ lam :=
  h.hasSOSC.hasSSOSC

end CriticalCones

/-! ### 2. Sparse Second-Order Sufficiency Predicates -/

section SparseSOSC

/-- **Definition 5.2(i) (`SP-SOSC`, `PaperUmformulierung.tex:1024–1037`)**: Sparse
Second-Order Sufficiency Condition (`SP-SOSC`) requiring positive curvature of
`∇²_{xx} L^{SP}` on nonzero directions in `criticalConeSPO`. -/
def HasSPSOSC {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ d ∈ criticalConeSPO g h xStar lam, d ≠ 0 →
    0 < d.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun z ↦ lagrangianSP f g h z lam mu) xStar *ᵥ
      d.ofLp)

/-- Expanded characterization of `HasSPSOSC`. -/
@[grind =] theorem hasSPSOSC_iff {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) :
    HasSPSOSC f g h xStar lam mu ↔
      ∀ d ∈ criticalConeSPO g h xStar lam, d ≠ 0 →
        0 < d.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun z ↦ lagrangianSP f g h z lam mu) xStar *ᵥ
          d.ofLp) := by rfl

/-- **Definition 5.2(ii) (`strong SP-SOSC`, `PaperUmformulierung.tex:1024–1037`)**: Strong
Sparse Second-Order Sufficiency Condition (`strong SP-SOSC`) requiring positive curvature of
`∇²_{xx} L^{SP}` on nonzero directions in `criticalSubspaceSPO`. -/
def HasStrongSPSOSC {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ d ∈ criticalSubspaceSPO g h xStar lam, d ≠ 0 →
    0 < d.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun z ↦ lagrangianSP f g h z lam mu) xStar *ᵥ
      d.ofLp)

/-- Expanded characterization of `HasStrongSPSOSC`. -/
@[grind =] theorem hasStrongSPSOSC_iff {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) :
    HasStrongSPSOSC f g h xStar lam mu ↔
      ∀ d ∈ criticalSubspaceSPO g h xStar lam, d ≠ 0 →
        0 < d.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun z ↦ lagrangianSP f g h z lam mu) xStar *ᵥ
          d.ofLp) := by rfl

/-- `HasStrongSPSOSC` implies `HasSPSOSC` on `criticalConeSPO`. -/
theorem HasStrongSPSOSC.hasSPSOSC {n m p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {xStar : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} (hs : HasStrongSPSOSC f g h xStar lam mu) :
    HasSPSOSC f g h xStar lam mu := by
  intro d hd hne
  exact (hasStrongSPSOSC_iff f g h xStar lam mu).1 hs d
    (criticalConeSPO_subset_criticalSubspaceSPO g h xStar lam hd) hne

end SparseSOSC

/-! ### 3. Critical Cone and Subspace Bridges for `tightenedNLP`, `(SPOlin)`, and `(SPOsq)` -/

section ConeBridges

private lemma inner_grad_eq_fderiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (x d : E) : ⟪∇ φ x, d⟫_ℝ = fderiv ℝ φ x d := by
  change InnerProductSpace.toDual ℝ E (∇ φ x) d = fderiv ℝ φ x d; simp [gradient]

private lemma prod_fderiv_fst_eval {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar yStar dx dy : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ xStar) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ φ z.1)
        (xStar, yStar) (dx, dy) =
      ⟪∇ φ xStar, dx⟫_ℝ := by
  let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  have h1 := (hφ.hasFDerivAt.comp (xStar, yStar) fstL.hasFDerivAt).fderiv
  change (fderiv ℝ (φ ∘ fstL) (xStar, yStar)) (dx, dy) = _
  rw [h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', inner_grad_eq_fderiv]

private lemma prod_fderiv_neg_fst_eval {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar yStar dx dy : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ xStar) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ -φ z.1)
        (xStar, yStar) (dx, dy) =
      -⟪∇ φ xStar, dx⟫_ℝ := by
  let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  have h1 := ((hφ.hasFDerivAt.comp (xStar, yStar) fstL.hasFDerivAt).neg).fderiv
  change (fderiv ℝ (-φ ∘ fstL) (xStar, yStar)) (dx, dy) = _
  rw [h1, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', inner_grad_eq_fderiv]

private lemma prod_fderiv_mul_eval {n : ℕ} (i : Fin n)
    (xStar yStar dx dy : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.1 i * z.2 i)
        (xStar, yStar) (dx, dy) =
      yStar i * dx i + xStar i * dy i := by
  let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (xStar, yStar)
    fstL.hasFDerivAt).fun_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (xStar, yStar) sndL.hasFDerivAt)
  change (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ fstL) z *
      ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ sndL) z) (xStar, yStar)) (dx, dy) = _
  rw [h1.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, fstL, sndL,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', PiLp.proj_apply, smul_eq_mul,
    Function.comp_apply]
  ring

private lemma prod_fderiv_one_sub_snd_eval {n : ℕ} (i : Fin n)
    (xStar yStar dx dy : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ 1 - z.2 i)
        (xStar, yStar) (dx, dy) = -dy i := by
  let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  have h1 := (hasFDerivAt_const (1 : ℝ) (xStar, yStar)).fun_sub
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (xStar, yStar) sndL.hasFDerivAt)
  change (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
    1 - ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ sndL) z) (xStar, yStar)) (dx, dy) = _
  rw [h1.fderiv]
  simp [sndL]

private lemma spo_ineq_cone_conds_iff {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar d : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hlam : ∀ j, 0 ≤ lam j) :
    ((∀ j ∈ activeIneqSet g xStar, 0 < lam j → ⟪∇ (fun x ↦ g x j) xStar, d⟫_ℝ = 0) ∧
     (∀ j ∈ activeIneqSet g xStar, lam j = 0 → ⟪∇ (fun x ↦ g x j) xStar, d⟫_ℝ ≤ 0)) ↔
    ((∀ j ∈ activeIneqSet g xStar, 0 ≤ -⟪∇ (fun x ↦ g x j) xStar, d⟫_ℝ) ∧
     (∀ j ∈ activeIneqSet g xStar, 0 < lam j → -⟪∇ (fun x ↦ g x j) xStar, d⟫_ℝ = 0)) := by
  constructor
  · rintro ⟨hpos, hzero⟩
    refine ⟨fun j hj ↦ ?_, fun j hj hp ↦ by rw [hpos j hj hp, neg_zero]⟩
    rcases (hlam j).eq_or_lt with h0 | hp
    · exact neg_nonneg.2 (hzero j hj h0.symm)
    · rw [hpos j hj hp, neg_zero]
  · rintro ⟨hle, hpos⟩
    exact ⟨fun j hj hp ↦ neg_eq_zero.1 (hpos j hj hp),
      fun j hj _ ↦ neg_nonneg.1 (hle j hj)⟩

/-- Identification of `criticalConeSPO` with `(tightenedNLP f g h xStar).kktCriticalCone`. -/
theorem criticalConeSPO_eq_tightenedNLP {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {xStar : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hlam : ∀ j, 0 ≤ lam j) :
    criticalConeSPO g h xStar lam = (tightenedNLP f g h xStar).kktCriticalCone xStar lam.ofLp := by
  ext d
  rw [mem_criticalConeSPO_iff, (tightenedNLP f g h xStar).mem_kktCriticalCone_iff,
    (tightenedNLP f g h xStar).mem_linearizedFeasibleCone_iff]
  have hact (j : Fin m) : j ∈ (tightenedNLP f g h xStar).activeSet xStar ↔
      j ∈ activeIneqSet g xStar := by
    simp [Optimization.NonlinearProgram.mem_activeSet_iff]
  have heq_fderiv (k : Fin p) :
      fderiv ℝ ((tightenedNLP f g h xStar).eqCon (Sum.inl k)) xStar d =
        ⟪∇ (fun x ↦ h x k) xStar, d⟫_ℝ := by
    rw [tightenedNLP_eqCon_inl, inner_grad_eq_fderiv]
  have hcoord_fderiv (i : {i : Fin n // xStar i = 0}) :
      fderiv ℝ ((tightenedNLP f g h xStar).eqCon (Sum.inr i)) xStar d = d i.1 := by
    rw [tightenedNLP_eqCon_inr]
    exact congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦ L d)
      (EuclideanSpace.proj (𝕜 := ℝ) i.1).hasFDerivAt.fderiv
  have hineq_fderiv (j : Fin m) :
      fderiv ℝ ((tightenedNLP f g h xStar).ineqCon j) xStar d =
        -⟪∇ (fun x ↦ g x j) xStar, d⟫_ℝ := by
    rw [tightenedNLP_ineqCon, inner_grad_eq_fderiv]
    exact congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦ L d) fderiv_neg
  have hcone_split :
      ((∀ j ∈ activeIneqSet g xStar, 0 < lam j → ⟪∇ (fun x ↦ g x j) xStar, d⟫_ℝ = 0) ∧
        (∀ j ∈ activeIneqSet g xStar, lam j = 0 → ⟪∇ (fun x ↦ g x j) xStar, d⟫_ℝ ≤ 0) ∧
        (∀ k : Fin p, ⟪∇ (fun x ↦ h x k) xStar, d⟫_ℝ = 0) ∧
        (∀ i ∈ zeroIndexSet xStar, d i = 0)) ↔
      ((∀ j ∈ activeIneqSet g xStar, 0 ≤ -⟪∇ (fun x ↦ g x j) xStar, d⟫_ℝ) ∧
        (∀ j ∈ activeIneqSet g xStar, 0 < lam j → -⟪∇ (fun x ↦ g x j) xStar, d⟫_ℝ = 0)) ∧
        (∀ k : Fin p, ⟪∇ (fun x ↦ h x k) xStar, d⟫_ℝ = 0) ∧
        (∀ i ∈ zeroIndexSet xStar, d i = 0) := by
    rw [← and_assoc, spo_ineq_cone_conds_iff hlam]
  rw [hcone_split]
  constructor
  · rintro ⟨⟨hle, hpos⟩, hh, hz⟩
    refine ⟨⟨fun r ↦ match r with
      | Sum.inl k => (heq_fderiv k).trans (hh k)
      | Sum.inr i => (hcoord_fderiv i).trans (hz i.1 (mem_zeroIndexSet_iff.2 i.2)),
      fun j hj ↦ (hineq_fderiv j).symm ▸ hle j ((hact j).1 hj)⟩,
      fun j hj hp ↦ (hineq_fderiv j).trans (hpos j ((hact j).1 hj) hp)⟩
  · rintro ⟨⟨heq, hle⟩, hpos⟩
    refine ⟨⟨fun j hj ↦ (hineq_fderiv j) ▸ hle j ((hact j).2 hj),
      fun j hj hp ↦ (hineq_fderiv j) ▸ hpos j ((hact j).2 hj) hp⟩,
      fun k ↦ (heq_fderiv k).symm.trans (heq (Sum.inl k)),
      fun i hi ↦
        (hcoord_fderiv ⟨i, mem_zeroIndexSet_iff.1 hi⟩).symm.trans
          (heq (Sum.inr ⟨i, mem_zeroIndexSet_iff.1 hi⟩))⟩

/-- Characterization of the critical cone of `(SPOlin)` at `(x*, optY x*)`. -/
theorem mem_criticalCone_spoLinNLP_iff {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hlam : ∀ j, 0 ≤ lam j) (hg : DifferentiableAt ℝ g xStar) (hh : DifferentiableAt ℝ h xStar)
    {dx dy : EuclideanSpace ℝ (Fin n)} :
    (dx, dy) ∈ (spoLinNLP f g h ρ).kktCriticalCone (xStar, optY xStar)
        (Sum.elim lam.ofLp (optSigma ρ xStar).ofLp) ↔
      dx ∈ criticalConeSPO g h xStar lam ∧ dy = 0 := by
  classical
  let P := spoLinNLP f g h ρ
  have hdg := differentiableAt_euclidean_iff.1 hg
  have hdh := differentiableAt_euclidean_iff.1 hh
  rw [P.mem_kktCriticalCone_iff, P.mem_linearizedFeasibleCone_iff, mem_criticalConeSPO_iff]
  have hact_inl (j : Fin m) : Sum.inl j ∈ P.activeSet (xStar, optY xStar) ↔
      j ∈ activeIneqSet g xStar := by
    simp [P, Optimization.NonlinearProgram.mem_activeSet_iff]
  have hact_inr (i : Fin n) : Sum.inr i ∈ P.activeSet (xStar, optY xStar) ↔
      i ∈ zeroIndexSet xStar := by
    simp only [P, Optimization.NonlinearProgram.mem_activeSet_iff, spoLinNLP_ineqCon_inr,
      optY_apply, sub_eq_zero, mem_zeroIndexSet_iff]
    by_cases hx : xStar i = 0 <;> simp [hx]
  constructor
  · rintro ⟨⟨heq, hineq⟩, hpos⟩
    have hdy : dy = 0 := by
      ext i
      by_cases hx : xStar i = 0
      · have hp := hpos (Sum.inr i) ((hact_inr i).2 (mem_zeroIndexSet_iff.2 hx))
          (by simpa [optSigma_apply, hx] using hρ)
        rw [spoLinNLP_ineqCon_inr, prod_fderiv_one_sub_snd_eval] at hp
        exact neg_eq_zero.1 hp
      · have he := heq (Sum.inr i)
        rw [spoLinNLP_eqCon_inr, prod_fderiv_mul_eval, optY_apply, ite_eq_right hx,
          zero_mul, zero_add] at he
        exact (mul_eq_zero.1 he).resolve_left hx
    have hgi :
        (∀ j ∈ activeIneqSet g xStar, 0 < lam j → ⟪∇ (fun x ↦ g x j) xStar, dx⟫_ℝ = 0) ∧
        (∀ j ∈ activeIneqSet g xStar, lam j = 0 → ⟪∇ (fun x ↦ g x j) xStar, dx⟫_ℝ ≤ 0) :=
      (spo_ineq_cone_conds_iff hlam).2
        ⟨fun j hj ↦ by
          have hj' := hineq (Sum.inl j) ((hact_inl j).2 hj)
          rwa [spoLinNLP_ineqCon_inl, prod_fderiv_neg_fst_eval (hdg j)] at hj',
         fun j hj hp ↦ by
          have hj' := hpos (Sum.inl j) ((hact_inl j).2 hj) hp
          rwa [spoLinNLP_ineqCon_inl, prod_fderiv_neg_fst_eval (hdg j)] at hj'⟩
    refine ⟨⟨hgi.1, hgi.2, fun k ↦ ?_, fun i hi ↦ ?_⟩, hdy⟩
    · have hk' := heq (Sum.inl k)
      rwa [spoLinNLP_eqCon_inl, prod_fderiv_fst_eval (hdh k)] at hk'
    · have hi' := heq (Sum.inr i)
      have hx : xStar i = 0 := mem_zeroIndexSet_iff.1 hi
      rwa [spoLinNLP_eqCon_inr, prod_fderiv_mul_eval, optY_apply, ite_eq_left hx,
        hx, zero_mul, add_zero, one_mul] at hi'
  · rintro ⟨⟨hpos, hzero, hh0, hz0⟩, rfl⟩
    have hgi := (spo_ineq_cone_conds_iff hlam).1 ⟨hpos, hzero⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro (k | i)
      · rw [spoLinNLP_eqCon_inl, prod_fderiv_fst_eval (hdh k)]; exact hh0 k
      · rw [spoLinNLP_eqCon_inr, prod_fderiv_mul_eval, PiLp.zero_apply, mul_zero, add_zero]
        by_cases hx : xStar i = 0
        · rw [optY_apply, ite_eq_left hx, one_mul]; exact hz0 i (mem_zeroIndexSet_iff.2 hx)
        · rw [optY_apply, ite_eq_right hx, zero_mul]
    · rintro (j | i) hj
      · rw [spoLinNLP_ineqCon_inl, prod_fderiv_neg_fst_eval (hdg j)]
        exact hgi.1 j ((hact_inl j).1 hj)
      · rw [spoLinNLP_ineqCon_inr, prod_fderiv_one_sub_snd_eval, PiLp.zero_apply, neg_zero]
    · rintro (j | i) hj hp
      · rw [spoLinNLP_ineqCon_inl, prod_fderiv_neg_fst_eval (hdg j)]
        exact hgi.2 j ((hact_inl j).1 hj) hp
      · rw [spoLinNLP_ineqCon_inr, prod_fderiv_one_sub_snd_eval, PiLp.zero_apply, neg_zero]

/-- Characterization of the strong critical subspace of `(SPOlin)` at `(x*, optY x*)`. -/
theorem mem_strongCriticalSubspace_spoLinNLP_iff {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hg : DifferentiableAt ℝ g xStar) (hh : DifferentiableAt ℝ h xStar)
    {dx dy : EuclideanSpace ℝ (Fin n)} :
    (dx, dy) ∈ strongCriticalSubspace (spoLinNLP f g h ρ) (xStar, optY xStar)
        (Sum.elim lam.ofLp (optSigma ρ xStar).ofLp) ↔
      dx ∈ criticalSubspaceSPO g h xStar lam ∧ dy = 0 := by
  classical
  let P := spoLinNLP f g h ρ
  have hdg := differentiableAt_euclidean_iff.1 hg
  have hdh := differentiableAt_euclidean_iff.1 hh
  rw [mem_strongCriticalSubspace_iff, mem_criticalSubspaceSPO_iff]
  have hact_inl (j : Fin m) : Sum.inl j ∈ P.activeSet (xStar, optY xStar) ↔
      j ∈ activeIneqSet g xStar := by
    simp [P, Optimization.NonlinearProgram.mem_activeSet_iff]
  have hact_inr (i : Fin n) : Sum.inr i ∈ P.activeSet (xStar, optY xStar) ↔
      i ∈ zeroIndexSet xStar := by
    simp only [P, Optimization.NonlinearProgram.mem_activeSet_iff, spoLinNLP_ineqCon_inr,
      optY_apply, sub_eq_zero, mem_zeroIndexSet_iff]
    by_cases hx : xStar i = 0 <;> simp [hx]
  constructor
  · rintro ⟨heq, hpos⟩
    have hdy : dy = 0 := by
      ext i
      by_cases hx : xStar i = 0
      · have hp := hpos (Sum.inr i) ((hact_inr i).2 (mem_zeroIndexSet_iff.2 hx))
          (by simpa [optSigma_apply, hx] using hρ)
        rw [spoLinNLP_ineqCon_inr, prod_fderiv_one_sub_snd_eval] at hp
        exact neg_eq_zero.1 hp
      · have he := heq (Sum.inr i)
        rw [spoLinNLP_eqCon_inr, prod_fderiv_mul_eval, optY_apply, ite_eq_right hx,
          zero_mul, zero_add] at he
        exact (mul_eq_zero.1 he).resolve_left hx
    refine ⟨⟨fun j hj hp ↦ ?_, fun k ↦ ?_, fun i hi ↦ ?_⟩, hdy⟩
    · have hj' := hpos (Sum.inl j) ((hact_inl j).2 hj) hp
      rw [spoLinNLP_ineqCon_inl, prod_fderiv_neg_fst_eval (hdg j)] at hj'
      exact neg_eq_zero.1 hj'
    · have hk' := heq (Sum.inl k)
      rwa [spoLinNLP_eqCon_inl, prod_fderiv_fst_eval (hdh k)] at hk'
    · have hi' := heq (Sum.inr i)
      have hx : xStar i = 0 := mem_zeroIndexSet_iff.1 hi
      rwa [spoLinNLP_eqCon_inr, prod_fderiv_mul_eval, optY_apply, ite_eq_left hx,
        hx, zero_mul, add_zero, one_mul] at hi'
  · rintro ⟨⟨hpos, hh0, hz0⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro (k | i)
      · rw [spoLinNLP_eqCon_inl, prod_fderiv_fst_eval (hdh k)]; exact hh0 k
      · rw [spoLinNLP_eqCon_inr, prod_fderiv_mul_eval, PiLp.zero_apply, mul_zero, add_zero]
        by_cases hx : xStar i = 0
        · rw [optY_apply, ite_eq_left hx, one_mul]; exact hz0 i (mem_zeroIndexSet_iff.2 hx)
        · rw [optY_apply, ite_eq_right hx, zero_mul]
    · rintro (j | i) hj hp
      · rw [spoLinNLP_ineqCon_inl, prod_fderiv_neg_fst_eval (hdg j), hpos j ((hact_inl j).1 hj) hp,
          neg_zero]
      · rw [spoLinNLP_ineqCon_inr, prod_fderiv_one_sub_snd_eval, PiLp.zero_apply, neg_zero]

/-- Characterization of the critical cone of `(SPOsq)` at `(x*, optY x*)`. -/
theorem mem_criticalCone_spoSqNLP_iff {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (ρ : ℝ)
    {xStar : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hlam : ∀ j, 0 ≤ lam j) (hg : DifferentiableAt ℝ g xStar) (hh : DifferentiableAt ℝ h xStar)
    {dx dy : EuclideanSpace ℝ (Fin n)} :
    (dx, dy) ∈ (spoSqNLP f g h ρ).kktCriticalCone (xStar, optY xStar) lam.ofLp ↔
      dx ∈ criticalConeSPO g h xStar lam ∧ ∀ i ∉ zeroIndexSet xStar, dy i = 0 := by
  classical
  let P := spoSqNLP f g h ρ
  have hdg := differentiableAt_euclidean_iff.1 hg
  have hdh := differentiableAt_euclidean_iff.1 hh
  rw [P.mem_kktCriticalCone_iff, P.mem_linearizedFeasibleCone_iff, mem_criticalConeSPO_iff]
  have hact (j : Fin m) : j ∈ P.activeSet (xStar, optY xStar) ↔ j ∈ activeIneqSet g xStar := by
    simp [P, Optimization.NonlinearProgram.mem_activeSet_iff]
  constructor
  · rintro ⟨⟨heq, hineq⟩, hpos⟩
    have hgi := (spo_ineq_cone_conds_iff hlam).2
      ⟨fun j hj ↦ by
        have hj' := hineq j ((hact j).2 hj)
        rwa [spoSqNLP_ineqCon, prod_fderiv_neg_fst_eval (hdg j)] at hj',
       fun j hj hp ↦ by
        have hj' := hpos j ((hact j).2 hj) hp
        rwa [spoSqNLP_ineqCon, prod_fderiv_neg_fst_eval (hdg j)] at hj'⟩
    refine ⟨⟨hgi.1, hgi.2, fun k ↦ ?_, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
    · have hk' := heq (Sum.inl k)
      rwa [spoSqNLP_eqCon_inl, prod_fderiv_fst_eval (hdh k)] at hk'
    · have hi' := heq (Sum.inr i)
      have hx : xStar i = 0 := mem_zeroIndexSet_iff.1 hi
      rwa [spoSqNLP_eqCon_inr, prod_fderiv_mul_eval, optY_apply, ite_eq_left hx,
        hx, zero_mul, add_zero, one_mul] at hi'
    · have hi' := heq (Sum.inr i)
      have hx : xStar i ≠ 0 := mt mem_zeroIndexSet_iff.2 hi
      rw [spoSqNLP_eqCon_inr, prod_fderiv_mul_eval, optY_apply, ite_eq_right hx,
        zero_mul, zero_add] at hi'
      exact (mul_eq_zero.1 hi').resolve_left hx
  · rintro ⟨⟨hpos, hzero, hh0, hz0⟩, hdy⟩
    have hgi := (spo_ineq_cone_conds_iff hlam).1 ⟨hpos, hzero⟩
    refine ⟨⟨?_, fun j hj ↦ ?_⟩, fun j hj hp ↦ ?_⟩
    · rintro (k | i)
      · rw [spoSqNLP_eqCon_inl, prod_fderiv_fst_eval (hdh k)]; exact hh0 k
      · rw [spoSqNLP_eqCon_inr, prod_fderiv_mul_eval]
        by_cases hx : xStar i = 0
        · rw [optY_apply, ite_eq_left hx, hx, zero_mul, add_zero, one_mul]
          exact hz0 i (mem_zeroIndexSet_iff.2 hx)
        · rw [optY_apply, ite_eq_right hx, hdy i (mt mem_zeroIndexSet_iff.1 hx),
            mul_zero, zero_mul, add_zero]
    · rw [spoSqNLP_ineqCon, prod_fderiv_neg_fst_eval (hdg j)]
      exact hgi.1 j ((hact j).1 hj)
    · rw [spoSqNLP_ineqCon, prod_fderiv_neg_fst_eval (hdg j)]
      exact hgi.2 j ((hact j).1 hj) hp

/-- Characterization of the strong critical subspace of `(SPOsq)` at `(x*, optY x*)`. -/
theorem mem_strongCriticalSubspace_spoSqNLP_iff {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (ρ : ℝ)
    {xStar : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hg : DifferentiableAt ℝ g xStar) (hh : DifferentiableAt ℝ h xStar)
    {dx dy : EuclideanSpace ℝ (Fin n)} :
    (dx, dy) ∈ strongCriticalSubspace (spoSqNLP f g h ρ) (xStar, optY xStar) lam.ofLp ↔
      dx ∈ criticalSubspaceSPO g h xStar lam ∧ ∀ i ∉ zeroIndexSet xStar, dy i = 0 := by
  classical
  let P := spoSqNLP f g h ρ
  have hdg := differentiableAt_euclidean_iff.1 hg
  have hdh := differentiableAt_euclidean_iff.1 hh
  rw [mem_strongCriticalSubspace_iff, mem_criticalSubspaceSPO_iff]
  have hact (j : Fin m) : j ∈ P.activeSet (xStar, optY xStar) ↔ j ∈ activeIneqSet g xStar := by
    simp [P, Optimization.NonlinearProgram.mem_activeSet_iff]
  constructor
  · rintro ⟨heq, hpos⟩
    refine ⟨⟨fun j hj hp ↦ ?_, fun k ↦ ?_, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
    · have hj' := hpos j ((hact j).2 hj) hp
      rw [spoSqNLP_ineqCon, prod_fderiv_neg_fst_eval (hdg j)] at hj'
      exact neg_eq_zero.1 hj'
    · have hk' := heq (Sum.inl k)
      rwa [spoSqNLP_eqCon_inl, prod_fderiv_fst_eval (hdh k)] at hk'
    · have hi' := heq (Sum.inr i)
      have hx : xStar i = 0 := mem_zeroIndexSet_iff.1 hi
      rwa [spoSqNLP_eqCon_inr, prod_fderiv_mul_eval, optY_apply, ite_eq_left hx,
        hx, zero_mul, add_zero, one_mul] at hi'
    · have hi' := heq (Sum.inr i)
      have hx : xStar i ≠ 0 := mt mem_zeroIndexSet_iff.2 hi
      rw [spoSqNLP_eqCon_inr, prod_fderiv_mul_eval, optY_apply, ite_eq_right hx,
        zero_mul, zero_add] at hi'
      exact (mul_eq_zero.1 hi').resolve_left hx
  · rintro ⟨⟨hpos, hh0, hz0⟩, hdy⟩
    refine ⟨?_, fun j hj hp ↦ ?_⟩
    · rintro (k | i)
      · rw [spoSqNLP_eqCon_inl, prod_fderiv_fst_eval (hdh k)]; exact hh0 k
      · rw [spoSqNLP_eqCon_inr, prod_fderiv_mul_eval]
        by_cases hx : xStar i = 0
        · rw [optY_apply, ite_eq_left hx, hx, zero_mul, add_zero, one_mul]
          exact hz0 i (mem_zeroIndexSet_iff.2 hx)
        · rw [optY_apply, ite_eq_right hx, hdy i (mt mem_zeroIndexSet_iff.1 hx),
            mul_zero, zero_mul, add_zero]
    · rw [spoSqNLP_ineqCon, prod_fderiv_neg_fst_eval (hdg j), hpos j ((hact j).1 hj) hp, neg_zero]

end ConeBridges

/-! ### 4. Second-Order Derivative Decomposition `\eqref{AuxEq1}` and $C^2$ Regularity -/

section SecondDerivDecomposition

private lemma spoLinNLP_contDiffAt_components {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (ρ : ℝ)
    {xStar yStar : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f xStar)
    (hg : ContDiffAt ℝ 2 g xStar) (hh : ContDiffAt ℝ 2 h xStar) :
    ContDiffAt ℝ 2 (spoLinNLP f g h ρ).obj (xStar, yStar) ∧
    (∀ k, ContDiffAt ℝ 2 ((spoLinNLP f g h ρ).eqCon k) (xStar, yStar)) ∧
    (∀ j, ContDiffAt ℝ 2 ((spoLinNLP f g h ρ).ineqCon j) (xStar, yStar)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [spoLinNLP_obj]
    simp_rw [spoLinObj_apply]
    exact (hf.comp (xStar, yStar) contDiffAt_fst).add
      (contDiffAt_const.mul ((contDiffAt_const (c := (n : ℝ))).sub
        ((InnerProductSpace.toDual ℝ _
          (allOnes n)).contDiff.contDiffAt.comp (xStar, yStar) contDiffAt_snd)))
  · rintro (k | i)
    · rw [spoLinNLP_eqCon_inl]
      exact (contDiffAt_euclidean_iff.1 hh k).comp (xStar, yStar) contDiffAt_fst
    · rw [spoLinNLP_eqCon_inr]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (xStar, yStar)
        contDiffAt_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (xStar, yStar) contDiffAt_snd)
  · rintro (j | i)
    · rw [spoLinNLP_ineqCon_inl]
      exact ((contDiffAt_euclidean_iff.1 hg j).comp (xStar, yStar) contDiffAt_fst).neg
    · rw [spoLinNLP_ineqCon_inr]
      exact contDiffAt_const.sub
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (xStar, yStar) contDiffAt_snd)

private lemma spoSqNLP_contDiffAt_components {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (ρ : ℝ)
    {xStar yStar : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f xStar)
    (hg : ContDiffAt ℝ 2 g xStar) (hh : ContDiffAt ℝ 2 h xStar) :
    ContDiffAt ℝ 2 (spoSqNLP f g h ρ).obj (xStar, yStar) ∧
    (∀ k, ContDiffAt ℝ 2 ((spoSqNLP f g h ρ).eqCon k) (xStar, yStar)) ∧
    (∀ j, ContDiffAt ℝ 2 ((spoSqNLP f g h ρ).ineqCon j) (xStar, yStar)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [spoSqNLP_obj]
    simp_rw [spoSqObj_apply]
    exact (hf.comp (xStar, yStar) contDiffAt_fst).add
      (contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (xStar, yStar)
          contDiffAt_snd).mul
          (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (xStar, yStar)
            contDiffAt_snd).sub contDiffAt_const)))
  · rintro (k | i)
    · rw [spoSqNLP_eqCon_inl]
      exact (contDiffAt_euclidean_iff.1 hh k).comp (xStar, yStar) contDiffAt_fst
    · rw [spoSqNLP_eqCon_inr]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (xStar, yStar)
        contDiffAt_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (xStar, yStar) contDiffAt_snd)
  · intro j
    rw [spoSqNLP_ineqCon]
    exact ((contDiffAt_euclidean_iff.1 hg j).comp (xStar, yStar) contDiffAt_fst).neg

private lemma hadamard_clm_comp {n : ℕ} (gam : EuclideanSpace ℝ (Fin n)) :
    let E := EuclideanSpace ℝ (Fin n)
    let had : E →L[ℝ] E :=
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun i ↦ gam i • EuclideanSpace.proj (𝕜 := ℝ) i
    (∀ v : E, had v = hadamard gam v) := by
  intro E had v
  ext i
  rw [hadamard_apply]
  rfl

private lemma lagrangianSecondDeriv_of_fderiv_eq {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {xStar yStar : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (gam wConst : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffAt ℝ 2 f xStar) (hg : ContDiffAt ℝ 2 g xStar) (hh : ContDiffAt ℝ 2 h xStar)
    (hΦ : ∀ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      DifferentiableAt ℝ f z.1 → DifferentiableAt ℝ g z.1 → DifferentiableAt ℝ h z.1 →
      fderiv ℝ Φ z =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (∇ (fun u ↦ lagrangianSP f g h u lam mu) z.1 + hadamard gam z.2)).comp
          (ContinuousLinearMap.fst ℝ _ _) +
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (c • z.2 + hadamard gam z.1 + wConst)).comp
          (ContinuousLinearMap.snd ℝ _ _))
    (dx dy : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ Φ) (xStar, yStar) (dx, dy) (dx, dy) =
      dx.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun z ↦ lagrangianSP f g h z lam mu) xStar *ᵥ
        dx.ofLp) + 2 * ⟪gam, hadamard dx dy⟫_ℝ + c * ‖dy‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  let Z := E × E
  let Lsp : E → ℝ := fun u ↦ lagrangianSP f g h u lam mu
  let fstL := ContinuousLinearMap.fst ℝ E E
  let sndL := ContinuousLinearMap.snd ℝ E E
  let compFst : StrongDual ℝ E →L[ℝ] StrongDual ℝ Z :=
    (ContinuousLinearMap.compL ℝ Z E ℝ).flip fstL
  let compSnd : StrongDual ℝ E →L[ℝ] StrongDual ℝ Z :=
    (ContinuousLinearMap.compL ℝ Z E ℝ).flip sndL
  let toD : E →L[ℝ] StrongDual ℝ E :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearMap
  let had : E →L[ℝ] E :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i ↦ gam i • EuclideanSpace.proj (𝕜 := ℝ) i
  let mapY : Z →L[ℝ] StrongDual ℝ Z := compFst ∘L toD ∘L had ∘L sndL
  let mapX : Z →L[ℝ] StrongDual ℝ Z := compSnd ∘L toD ∘L had ∘L fstL
  let mapSnd : Z →L[ℝ] StrongDual ℝ Z := c • (compSnd ∘L toD ∘L sndL)
  let mapLsp : Z → StrongDual ℝ Z := fun z ↦ compFst (fderiv ℝ Lsp z.1)
  let cTerm : StrongDual ℝ Z := compSnd (toD wConst)
  have hhad := hadamard_clm_comp gam
  have hdiff_ev : ∀ᶠ z : Z in 𝓝 (xStar, yStar),
      DifferentiableAt ℝ f z.1 ∧ DifferentiableAt ℝ g z.1 ∧ DifferentiableAt ℝ h z.1 :=
    (continuousAt_fst (p := (xStar, yStar))).tendsto.eventually
      (((hf.eventually (by norm_num)).mono fun _ a ↦ a.differentiableAt (by norm_num)).and
        (((hg.eventually (by norm_num)).mono fun _ a ↦ a.differentiableAt (by norm_num)).and
          ((hh.eventually (by norm_num)).mono fun _ a ↦ a.differentiableAt (by norm_num))))
  have hev : fderiv ℝ Φ =ᶠ[𝓝 (xStar, yStar)]
      fun z : Z ↦ mapLsp z + mapY z + mapX z + mapSnd z + cTerm := by
    filter_upwards [hdiff_ev] with z ⟨hzf, hzg, hzh⟩
    rw [hΦ z hzf hzg hzh]
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    have hgrad : ⟪∇ Lsp z.1, u⟫_ℝ = fderiv ℝ Lsp z.1 u := by
      change InnerProductSpace.toDual ℝ E (∇ Lsp z.1) u = fderiv ℝ Lsp z.1 u
      simp [gradient]
    have hfst_apply :
        ((InnerProductSpace.toDual ℝ E (∇ Lsp z.1 + hadamard gam z.2)).comp fstL) (u, v) =
          fderiv ℝ Lsp z.1 u + ⟪hadamard gam z.2, u⟫_ℝ := by
      change ⟪∇ Lsp z.1 + hadamard gam z.2, u⟫_ℝ = _
      rw [inner_add_left, hgrad]
    have hsnd_apply :
        ((InnerProductSpace.toDual ℝ E (c • z.2 + hadamard gam z.1 + wConst)).comp sndL) (u, v) =
          c * ⟪z.2, v⟫_ℝ + ⟪hadamard gam z.1, v⟫_ℝ + ⟪wConst, v⟫_ℝ := by
      change ⟪c • z.2 + hadamard gam z.1 + wConst, v⟫_ℝ = _
      rw [inner_add_left, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have hrhs_apply :
        (mapLsp z + mapY z + mapX z + mapSnd z + cTerm) (u, v) =
          fderiv ℝ Lsp z.1 u + ⟪hadamard gam z.2, u⟫_ℝ + ⟪hadamard gam z.1, v⟫_ℝ +
            c * ⟪z.2, v⟫_ℝ + ⟪wConst, v⟫_ℝ := by
      change fderiv ℝ Lsp z.1 u + ⟪had z.2, u⟫_ℝ + ⟪had z.1, v⟫_ℝ +
          c * ⟪z.2, v⟫_ℝ + ⟪wConst, v⟫_ℝ = _
      rw [hhad z.2, hhad z.1]
    change ((InnerProductSpace.toDual ℝ E (∇ Lsp z.1 + hadamard gam z.2)).comp fstL) (u, v) +
        ((InnerProductSpace.toDual ℝ E (c • z.2 + hadamard gam z.1 + wConst)).comp sndL) (u, v) =
      (mapLsp z + mapY z + mapX z + mapSnd z + cTerm) (u, v)
    rw [hfst_apply, hsnd_apply, hrhs_apply]
    ring
  rw [hev.fderiv_eq]
  have hLsp_cd : ContDiffAt ℝ 2 Lsp xStar := contDiffAt_lagrangianSP lam mu hf hg hh
  have hLsp2 : HasFDerivAt (fderiv ℝ Lsp) (fderiv ℝ (fderiv ℝ Lsp) xStar) xStar :=
    ((hLsp_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h1 : HasFDerivAt mapLsp (compFst ∘L ((fderiv ℝ (fderiv ℝ Lsp) xStar).comp fstL))
      (xStar, yStar) :=
    compFst.hasFDerivAt.comp (xStar, yStar) (hLsp2.comp (xStar, yStar) fstL.hasFDerivAt)
  have htot := (((h1.fun_add mapY.hasFDerivAt).fun_add mapX.hasFDerivAt).fun_add
    mapSnd.hasFDerivAt).add_const cTerm
  rw [htot.fderiv]
  have hlsp_eval :
      (compFst ∘L ((fderiv ℝ (fderiv ℝ Lsp) xStar).comp fstL)) (dx, dy) (dx, dy) =
        dx.ofLp ⬝ᵥ (Optimization.hessianMatrix Lsp xStar *ᵥ dx.ofLp) := by
    change fderiv ℝ (fderiv ℝ Lsp) xStar dx dx = _
    exact Optimization.fderiv_fderiv_eq_dotProduct_mulVec Lsp xStar dx dx
  have hy_eval : mapY (dx, dy) (dx, dy) = ⟪gam, hadamard dx dy⟫_ℝ := by
    change ⟪had dy, dx⟫_ℝ = _
    rw [hhad dy, real_inner_comm, inner_hadamard_eq_sum, inner_hadamard_eq_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hx_eval : mapX (dx, dy) (dx, dy) = ⟪gam, hadamard dx dy⟫_ℝ := by
    change ⟪had dx, dy⟫_ℝ = _
    rw [hhad dx, real_inner_comm, inner_hadamard_eq_sum, inner_hadamard_eq_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsnd_eval : mapSnd (dx, dy) (dx, dy) = c * ‖dy‖ ^ 2 := by
    change c * ⟪dy, dy⟫_ℝ = _
    rw [real_inner_self_eq_norm_sq]
  change (compFst ∘L ((fderiv ℝ (fderiv ℝ Lsp) xStar).comp fstL)) (dx, dy) (dx, dy) +
      mapY (dx, dy) (dx, dy) + mapX (dx, dy) (dx, dy) + mapSnd (dx, dy) (dx, dy) = _
  rw [hlsp_eval, hy_eval, hx_eval, hsnd_eval]
  ring

/-- Block Hessian quadratic form identity (`\eqref{AuxEq1}`, `PaperUmformulierung.tex:1099–1105`)
for `(SPOlin)` at any point `(x*, y*)`. -/
theorem spoLinNLP_lagrangianSecondDeriv_eq {n m p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (ρ : ℝ)
    {xStar yStar : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (gam sig : EuclideanSpace ℝ (Fin n))
    (hf : ContDiffAt ℝ 2 f xStar) (hg : ContDiffAt ℝ 2 g xStar) (hh : ContDiffAt ℝ 2 h xStar)
    (dx dy : EuclideanSpace ℝ (Fin n)) :
    (spoLinNLP f g h ρ).lagrangianSecondDeriv (xStar, yStar)
        (Sum.elim (-mu.ofLp) (-gam.ofLp)) (Sum.elim lam.ofLp sig.ofLp) (dx, dy) (dx, dy) =
      dx.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun z ↦ lagrangianSP f g h z lam mu) xStar *ᵥ
        dx.ofLp) + 2 * ⟪gam, hadamard dx dy⟫_ℝ := by
  rw [Optimization.NonlinearProgram.lagrangianSecondDeriv_def]
  have h0 := lagrangianSecondDeriv_of_fderiv_eq (yStar := yStar) lam mu gam
    (-(ρ • allOnes n) + sig) 0 hf hg hh
    (Φ := fun w ↦ (spoLinNLP f g h ρ).lagrangian w (Sum.elim (-mu.ofLp) (-gam.ofLp))
      (Sum.elim lam.ofLp sig.ofLp))
    (fun z hzf hzg hzh ↦ by
      rw [fderiv_lagrangianLin_eq lam mu gam sig hzf hzg hzh]
      have hvec : -(ρ • allOnes n) + hadamard gam z.1 + sig =
          (0 : ℝ) • z.2 + hadamard gam z.1 + (-(ρ • allOnes n) + sig) := by
        simp [add_left_comm, add_comm]
      rw [hvec]) dx dy
  simpa using h0

/-- Block Hessian quadratic form identity (`\eqref{AuxEq1}`, `PaperUmformulierung.tex:1099–1105`)
for `(SPOsq)` at any point `(x*, y*)`. -/
theorem spoSqNLP_lagrangianSecondDeriv_eq {n m p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (ρ : ℝ)
    {xStar yStar : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (gam : EuclideanSpace ℝ (Fin n))
    (hf : ContDiffAt ℝ 2 f xStar) (hg : ContDiffAt ℝ 2 g xStar) (hh : ContDiffAt ℝ 2 h xStar)
    (dx dy : EuclideanSpace ℝ (Fin n)) :
    (spoSqNLP f g h ρ).lagrangianSecondDeriv (xStar, yStar)
        (Sum.elim (-mu.ofLp) (-gam.ofLp)) lam.ofLp (dx, dy) (dx, dy) =
      dx.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun z ↦ lagrangianSP f g h z lam mu) xStar *ᵥ
        dx.ofLp) + 2 * ⟪gam, hadamard dx dy⟫_ℝ + ρ * ‖dy‖ ^ 2 := by
  rw [Optimization.NonlinearProgram.lagrangianSecondDeriv_def]
  exact lagrangianSecondDeriv_of_fderiv_eq (yStar := yStar) lam mu gam
    (-(ρ • allOnes n)) ρ hf hg hh
    (Φ := fun w ↦ (spoSqNLP f g h ρ).lagrangian w (Sum.elim (-mu.ofLp) (-gam.ofLp)) lam.ofLp)
    (fun z hzf hzg hzh ↦ by
      rw [fderiv_lagrangianSq_eq lam mu gam hzf hzg hzh]
      have hvec : ρ • (z.2 - allOnes n) + hadamard gam z.1 =
          ρ • z.2 + hadamard gam z.1 + -(ρ • allOnes n) := by
        rw [smul_sub]; abel
      rw [hvec]) dx dy

end SecondDerivDecomposition

/-! ### 5. Second-Order Sufficiency Theorem (Theorem 5.3) -/

section SecondOrderSufficiency

private lemma hadamard_eq_zero_of_cone {n : ℕ} {xStar dx dy : EuclideanSpace ℝ (Fin n)}
    (hx0 : ∀ i ∈ zeroIndexSet xStar, dx i = 0)
    (hy0 : ∀ i ∉ zeroIndexSet xStar, dy i = 0) :
    hadamard dx dy = 0 := by
  rw [hadamard_eq_zero_iff]
  intro i
  by_cases hi : xStar i = 0
  · rw [hx0 i (mem_zeroIndexSet_iff.2 hi), zero_mul]
  · rw [hy0 i (mt mem_zeroIndexSet_iff.1 hi), mul_zero]

private lemma isSStationaryWith_to_spoLin_kkt {n m p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} (hstat : IsSStationaryWith f g h xStar lam mu) :
    IsKKTSPOLin f g h ρ xStar (optY xStar) lam mu
      (optGamma f g h ρ xStar lam mu) (optSigma ρ xStar) :=
  (isKKTSPOSq_iff_exists_isKKTSPOLin hρ).1
    ((isSStationaryWith_iff_isKKTSPOSq_opt f g h ρ xStar lam mu).1 hstat) |>.elim fun sig hlin ↦
      by
        obtain ⟨_, _, hsig⟩ := eq_opt_of_isKKTSPOLin hρ hlin
        rwa [← hsig]

/-- **Theorem 5.3(i) (`\label{Thm:SP-SOSC}`, SOSC for `(SPOlin)`)**: Under `IsSStationaryWith`
and `ρ > 0`, `HasSPSOSC` implies standard SOSC of `(SPOlin)` at
`(x*, optY x*, λ*, μ*, γ*, σ*)`. -/
theorem spoLinNLP_hasSOSC_of_hasSPSOSC {n m p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} (hstat : IsSStationaryWith f g h xStar lam mu)
    (hsosc : HasSPSOSC f g h xStar lam mu)
    (hf : ContDiffAt ℝ 2 f xStar) (hg : ContDiffAt ℝ 2 g xStar) (hh : ContDiffAt ℝ 2 h xStar) :
    (spoLinNLP f g h ρ).HasSOSC (xStar, optY xStar)
      (Sum.elim (-mu.ofLp) (-(optGamma f g h ρ xStar lam mu).ofLp))
      (Sum.elim lam.ofLp (optSigma ρ xStar).ofLp) := by
  rintro ⟨dx, dy⟩ hd hne
  rw [mem_criticalCone_spoLinNLP_iff f hρ
    ((isSStationaryWith_iff f g h xStar lam mu).1 hstat).2.1
    (hg.differentiableAt (by norm_num)) (hh.differentiableAt (by norm_num))] at hd
  rcases hd with ⟨hdx_cone, rfl⟩
  have hdx_ne : dx ≠ 0 := fun h0 ↦ hne (Prod.ext h0 rfl)
  rw [spoLinNLP_lagrangianSecondDeriv_eq ρ lam mu _ _ hf hg hh, hadamard_zero_right,
    inner_zero_right, mul_zero, add_zero]
  exact (hasSPSOSC_iff f g h xStar lam mu).1 hsosc dx hdx_cone hdx_ne

/-- **Theorem 5.3(i) (`\label{Thm:SP-SOSC}`, strong SOSC for `(SPOlin)`)**: For `ρ > 0`,
`HasStrongSPSOSC` implies strong SOSC of `(SPOlin)` at `(x*, optY x*, λ*, μ*, γ*, σ*)`. -/
theorem spoLinNLP_hasStrongSOSC_of_hasStrongSPSOSC {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} (hssosc : HasStrongSPSOSC f g h xStar lam mu)
    (hf : ContDiffAt ℝ 2 f xStar) (hg : ContDiffAt ℝ 2 g xStar) (hh : ContDiffAt ℝ 2 h xStar) :
    HasStrongSOSC (spoLinNLP f g h ρ) (xStar, optY xStar)
      (Sum.elim (-mu.ofLp) (-(optGamma f g h ρ xStar lam mu).ofLp))
      (Sum.elim lam.ofLp (optSigma ρ xStar).ofLp) := by
  rintro ⟨dx, dy⟩ hd hne
  rw [mem_strongCriticalSubspace_spoLinNLP_iff f hρ (hg.differentiableAt (by norm_num))
    (hh.differentiableAt (by norm_num))] at hd
  rcases hd with ⟨hdx_sub, rfl⟩
  have hdx_ne : dx ≠ 0 := fun h0 ↦ hne (Prod.ext h0 rfl)
  rw [spoLinNLP_lagrangianSecondDeriv_eq ρ lam mu _ _ hf hg hh, hadamard_zero_right,
    inner_zero_right, mul_zero, add_zero]
  exact (hasStrongSPSOSC_iff f g h xStar lam mu).1 hssosc dx hdx_sub hdx_ne

/-- **Theorem 5.3(ii) (`\label{Thm:SP-SOSC}`, SOSC for `(SPOsq)`)**: Under `IsSStationaryWith`
and `ρ > 0`, `HasSPSOSC` implies standard SOSC of `(SPOsq)` at `(x*, optY x*, λ*, μ*, γ*)`. -/
theorem spoSqNLP_hasSOSC_of_hasSPSOSC {n m p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} (hstat : IsSStationaryWith f g h xStar lam mu)
    (hsosc : HasSPSOSC f g h xStar lam mu)
    (hf : ContDiffAt ℝ 2 f xStar) (hg : ContDiffAt ℝ 2 g xStar) (hh : ContDiffAt ℝ 2 h xStar) :
    (spoSqNLP f g h ρ).HasSOSC (xStar, optY xStar)
      (Sum.elim (-mu.ofLp) (-(optGamma f g h ρ xStar lam mu).ofLp)) lam.ofLp := by
  rintro ⟨dx, dy⟩ hd hne
  rw [mem_criticalCone_spoSqNLP_iff f ρ
    ((isSStationaryWith_iff f g h xStar lam mu).1 hstat).2.1
    (hg.differentiableAt (by norm_num)) (hh.differentiableAt (by norm_num))] at hd
  rcases hd with ⟨hdx_cone, hdy⟩
  have hhad : hadamard dx dy = 0 := hadamard_eq_zero_of_cone hdx_cone.2.2.2 hdy
  rw [spoSqNLP_lagrangianSecondDeriv_eq ρ lam mu _ hf hg hh, hhad, inner_zero_right,
    mul_zero, add_zero]
  by_cases hdx : dx = 0
  · have hdy_ne : dy ≠ 0 := fun h0 ↦ hne (Prod.ext hdx h0)
    have hnorm : 0 < ρ * ‖dy‖ ^ 2 := mul_pos hρ (sq_pos_of_pos (norm_pos_iff.2 hdy_ne))
    have hquad0 : dx.ofLp ⬝ᵥ (Optimization.hessianMatrix
        (fun z ↦ lagrangianSP f g h z lam mu) xStar *ᵥ dx.ofLp) = 0 := by
      simp [hdx]
    linarith
  · exact add_pos_of_pos_of_nonneg
      ((hasSPSOSC_iff f g h xStar lam mu).1 hsosc dx hdx_cone hdx)
      (mul_nonneg hρ.le (sq_nonneg _))

/-- **Theorem 5.3(ii) (`\label{Thm:SP-SOSC}`, strong SOSC for `(SPOsq)`)**: For `ρ > 0`,
`HasStrongSPSOSC` implies strong SOSC of `(SPOsq)` at `(x*, optY x*, λ*, μ*, γ*)`. -/
theorem spoSqNLP_hasStrongSOSC_of_hasStrongSPSOSC {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} (hssosc : HasStrongSPSOSC f g h xStar lam mu)
    (hf : ContDiffAt ℝ 2 f xStar) (hg : ContDiffAt ℝ 2 g xStar) (hh : ContDiffAt ℝ 2 h xStar) :
    HasStrongSOSC (spoSqNLP f g h ρ) (xStar, optY xStar)
      (Sum.elim (-mu.ofLp) (-(optGamma f g h ρ xStar lam mu).ofLp)) lam.ofLp := by
  rintro ⟨dx, dy⟩ hd hne
  rw [mem_strongCriticalSubspace_spoSqNLP_iff f ρ (hg.differentiableAt (by norm_num))
    (hh.differentiableAt (by norm_num))] at hd
  rcases hd with ⟨hdx_sub, hdy⟩
  have hhad : hadamard dx dy = 0 := hadamard_eq_zero_of_cone hdx_sub.2.2 hdy
  rw [spoSqNLP_lagrangianSecondDeriv_eq ρ lam mu _ hf hg hh, hhad, inner_zero_right,
    mul_zero, add_zero]
  by_cases hdx : dx = 0
  · have hdy_ne : dy ≠ 0 := fun h0 ↦ hne (Prod.ext hdx h0)
    have hnorm : 0 < ρ * ‖dy‖ ^ 2 := mul_pos hρ (sq_pos_of_pos (norm_pos_iff.2 hdy_ne))
    have hquad0 : dx.ofLp ⬝ᵥ (Optimization.hessianMatrix
        (fun z ↦ lagrangianSP f g h z lam mu) xStar *ᵥ dx.ofLp) = 0 := by
      simp [hdx]
    linarith
  · exact add_pos_of_pos_of_nonneg
      ((hasStrongSPSOSC_iff f g h xStar lam mu).1 hssosc dx hdx_sub hdx)
      (mul_nonneg hρ.le (sq_nonneg _))

/-- **Theorem 5.3(iii) (`\label{Thm:SP-SOSC}`, strict local minimizer)**: At a $C^2$ S-stationary
point `(x*, λ*, μ*)` satisfying `HasSPSOSC`, `x*` is a strict local minimizer of `(SPO)` for any
`ρ > 0`. -/
theorem isStrictLocalMinOn_spoObj_of_hasSPSOSC {n m p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} (hstat : IsSStationaryWith f g h xStar lam mu)
    (hsosc : HasSPSOSC f g h xStar lam mu)
    (hf : ContDiffAt ℝ 2 f xStar) (hg : ContDiffAt ℝ 2 g xStar) (hh : ContDiffAt ℝ 2 h xStar) :
    Optimization.IsStrictLocalMinOn (spoObj f ρ) (constrainedSet g h) xStar := by
  classical
  have hkkt_lin := isSStationaryWith_to_spoLin_kkt hρ hstat
  have hkkt_P : (spoLinNLP f g h ρ).IsKKTPoint (xStar, optY xStar)
      (Sum.elim (-mu.ofLp) (-(optGamma f g h ρ xStar lam mu).ofLp))
      (Sum.elim lam.ofLp (optSigma ρ xStar).ofLp) :=
    (isKKTSPOLin_iff_nonlinearProgram ρ (hf.differentiableAt (by norm_num))
      (hg.differentiableAt (by norm_num)) (hh.differentiableAt (by norm_num))).1 hkkt_lin
  have hsosc_P := spoLinNLP_hasSOSC_of_hasSPSOSC hρ hstat hsosc hf hg hh
  obtain ⟨ho_cd, heq_cd, hineq_cd⟩ := spoLinNLP_contDiffAt_components ρ hf hg hh
  have hstrict_P := (spoLinNLP f g h ρ).isStrictLocalMinOn_of_sosc ho_cd heq_cd hineq_cd hkkt_P
    hsosc_P
  rw [spoLinNLP_obj, spoLinNLP_feasibleSet_eq] at hstrict_P
  have hstat' := (isSStationaryWith_iff f g h xStar lam mu).1 hstat
  have hxStar : xStar ∈ constrainedSet g h :=
    mem_constrainedSet_iff.2 ⟨hstat'.2.2.1, fun k ↦ by rw [hstat'.2.2.2.2]; rfl⟩
  refine ⟨hxStar, ?_⟩
  have hslice : ContinuousAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (x, optY xStar)) xStar :=
    continuousAt_id.prodMk continuousAt_const
  have hne_all : ∀ᶠ x : EuclideanSpace ℝ (Fin n) in 𝓝 xStar,
      ∀ i : Fin n, xStar i ≠ 0 → x i ≠ 0 := by
    refine Filter.eventually_all.2 fun i ↦ ?_
    by_cases hi : xStar i = 0
    · exact Eventually.of_forall fun _ h ↦ absurd hi h
    · have hi' : (EuclideanSpace.proj (𝕜 := ℝ) i) xStar ≠ 0 := hi
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.eventually_ne hi').mono
        fun _ h _ ↦ h
  have hcont_ev : ∀ᶠ x in 𝓝 xStar, f xStar < f x + ρ :=
    hf.continuousAt.tendsto.eventually
      (Ioi_mem_nhds (show f xStar - ρ < f xStar by linarith)) |>.mono fun x hx ↦ by linarith
  have hstrict_slice : ∀ᶠ x in 𝓝 xStar,
      (x, optY xStar) ∈ spoLinFeasibleSet (constrainedSet g h) →
      (x, optY xStar) ≠ (xStar, optY xStar) →
      spoLinObj f ρ xStar (optY xStar) < spoLinObj f ρ x (optY xStar) :=
    hslice.tendsto.eventually hstrict_P.2
  filter_upwards [hne_all, hcont_ev, hstrict_slice] with x hne_i hf_lt hs_slice hxX hxne
  have hl0 : EuclideanSpace.l0Norm xStar ≤ EuclideanSpace.l0Norm x := by
    rw [EuclideanSpace.l0Norm_def, EuclideanSpace.l0Norm_def]
    exact Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hne_i i hi
  rcases eq_or_lt_of_le hl0 with heq | hlt
  · have hsub : (Finset.univ.filter fun i : Fin n ↦ xStar i ≠ 0) ⊆
        Finset.univ.filter fun i : Fin n ↦ x i ≠ 0 := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hne_i i hi
    have hset := Finset.eq_of_subset_of_card_le hsub (by
      rw [← EuclideanSpace.l0Norm_def, ← EuclideanSpace.l0Norm_def]; exact heq.ge)
    have hxfeas : (x, optY xStar) ∈ spoLinFeasibleSet (constrainedSet g h) := by
      rw [mem_spoLinFeasibleSet_iff, spoLinFeasible_iff]
      refine ⟨hxX, hadamard_eq_zero_iff.2 fun i ↦ ?_,
        (spoLinFeasible_iff.1 (optY_mem_spoLinFeasible hxStar)).2.2⟩
      by_cases hi : xStar i = 0
      · have hnot : i ∉ Finset.univ.filter (fun j : Fin n ↦ xStar j ≠ 0) := by simp [hi]
        rw [hset] at hnot
        have hxi : x i = 0 := by simpa using hnot
        simp [hxi]
      · simp [optY_apply, hi]
    have hlt_lin := hs_slice hxfeas (fun h ↦ hxne (congr_arg Prod.fst h))
    rw [spoLinObj_apply, spoLinObj_apply] at hlt_lin
    have hl0_eq : (EuclideanSpace.l0Norm xStar : ℝ) = (EuclideanSpace.l0Norm x : ℝ) := by
      exact_mod_cast heq
    rw [spoObj_apply, spoObj_apply, hl0_eq]
    linarith
  · have hstep : (EuclideanSpace.l0Norm xStar : ℝ) + 1 ≤ (EuclideanSpace.l0Norm x : ℝ) := by
      exact_mod_cast hlt
    rw [spoObj_apply, spoObj_apply]
    nlinarith [mul_le_mul_of_nonneg_left hstep hρ.le]

/-- **Theorem 5.3(iii) (`\label{Thm:SP-SOSC}`, local minimizer)**: At a $C^2$ S-stationary point
`(x*, λ*, μ*)` satisfying `HasSPSOSC`, `x*` is a local minimizer of `(SPO)` for any `ρ > 0`. -/
theorem isLocalMinOn_spoObj_of_hasSPSOSC {n m p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} (hstat : IsSStationaryWith f g h xStar lam mu)
    (hsosc : HasSPSOSC f g h xStar lam mu)
    (hf : ContDiffAt ℝ 2 f xStar) (hg : ContDiffAt ℝ 2 g xStar) (hh : ContDiffAt ℝ 2 h xStar) :
    IsLocalMinOn (spoObj f ρ) (constrainedSet g h) xStar :=
  (isStrictLocalMinOn_spoObj_of_hasSPSOSC hρ hstat hsosc hf hg hh).isLocalMinOn

end SecondOrderSufficiency

/-! ### 6. Theorem 5.4: Second-Order Necessary Condition (`PaperUmformulierung.tex:1136–1144`) -/

section SecondOrderNecessity

/-- **Theorem 5.4 (Second-Order Necessary Condition, `PaperUmformulierung.tex:1136–1144`)**:
if `x*` is a $C^2$ local minimizer of `(SPO)` with `ρ > 0` satisfying `HasSPLICQ`, then there
exist unique multipliers `(λ*, μ*)` making `(x*, λ*, μ*)` S-stationary and satisfying
`dᵀ ∇²_{xx} L^{SP}(x*, λ*, μ*) d ≥ 0` for all `d ∈ criticalConeSPO g h x* λ*`. -/
theorem secondOrder_necessity_of_isLocalMinOn_hasSPLICQ {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : xStar ∈ constrainedSet g h)
    (hmin : IsLocalMinOn (spoObj f ρ) (constrainedSet g h) xStar)
    (hf : ContDiffAt ℝ 2 f xStar) (hg : ContDiffAt ℝ 2 g xStar) (hh : ContDiffAt ℝ 2 h xStar)
    (hlicq : HasSPLICQ g h xStar) :
    ∃! pair : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p),
      IsSStationaryWith f g h xStar pair.1 pair.2 ∧
      ∀ d ∈ criticalConeSPO g h xStar pair.1,
        0 ≤ d.ofLp ⬝ᵥ
          (Optimization.hessianMatrix (fun z ↦ lagrangianSP f g h z pair.1 pair.2) xStar *ᵥ
            d.ofLp) := by
  obtain ⟨⟨lam, mu⟩, hstat, huniq⟩ := existsUnique_isSStationaryWith_of_isLocalMinOn_hasSPLICQ
    hρ hx hmin (hf.differentiableAt (by norm_num)) (hg.of_le one_le_two)
    (hh.of_le one_le_two) hlicq
  have hf_cont : ContinuousWithinAt f (constrainedSet g h) xStar :=
    hf.continuousAt.continuousWithinAt
  have hmin_sq : IsLocalMinOn (fun z ↦ spoSqObj f ρ z.1 z.2)
      (spoSqFeasibleSet (constrainedSet g h)) (xStar, optY xStar) := by
    obtain ⟨yStar, hfeas, hmin'⟩ := (isLocalMinOn_spoObj_iff_exists_spoSq hρ hf_cont).1 ⟨hx, hmin⟩
    have hy : yStar = optY xStar := eq_optY_of_isLocalMinOn_spoSq hρ hfeas hmin'
    rwa [← hy]
  have hfeas_sq : spoSqFeasible (constrainedSet g h) xStar (optY xStar) :=
    optY_mem_spoSqFeasible hx
  have hbi : ∀ i : Fin n, ¬(xStar i = 0 ∧ optY xStar i = 0) := by
    rintro i ⟨hxi, hyi⟩; simp [optY_apply, hxi] at hyi
  have hlicq_P : (spoSqNLP f g h ρ).HasLICQ (xStar, optY xStar) :=
    (hasSPLICQ_iff_spoSqNLP f ρ hfeas_sq hbi
      (hg.differentiableAt (by norm_num)) (hh.differentiableAt (by norm_num))).1 hlicq
  have hkkt_sq : IsKKTSPOSq f g h ρ xStar (optY xStar) lam mu (optGamma f g h ρ xStar lam mu) :=
    (isSStationaryWith_iff_isKKTSPOSq_opt f g h ρ xStar lam mu).1 hstat
  have hkkt_P : (spoSqNLP f g h ρ).IsKKTPoint (xStar, optY xStar)
      (Sum.elim (-mu.ofLp) (-(optGamma f g h ρ xStar lam mu).ofLp)) lam.ofLp :=
    (isKKTSPOSq_iff_nonlinearProgram ρ (hf.differentiableAt (by norm_num))
      (hg.differentiableAt (by norm_num)) (hh.differentiableAt (by norm_num))).1 hkkt_sq
  obtain ⟨ho_cd, heq_cd, hineq_cd⟩ := spoSqNLP_contDiffAt_components ρ hf hg hh
  have hmin_P : IsLocalMinOn (spoSqNLP f g h ρ).obj (spoSqNLP f g h ρ).feasibleSet
      (xStar, optY xStar) := by
    rw [spoSqNLP_obj, spoSqNLP_feasibleSet_eq]
    exact hmin_sq
  have hsec : ∀ d ∈ criticalConeSPO g h xStar lam,
      0 ≤ d.ofLp ⬝ᵥ
        (Optimization.hessianMatrix (fun z ↦ lagrangianSP f g h z lam mu) xStar *ᵥ d.ofLp) := by
    intro d hd
    have hd_P : (d, (0 : EuclideanSpace ℝ (Fin n))) ∈
        (spoSqNLP f g h ρ).kktCriticalCone (xStar, optY xStar) lam.ofLp :=
      (mem_criticalCone_spoSqNLP_iff f ρ
        ((isSStationaryWith_iff f g h xStar lam mu).1 hstat).2.1
        (hg.differentiableAt (by norm_num)) (hh.differentiableAt (by norm_num))).2
        ⟨hd, fun _ _ ↦ rfl⟩
    let P := spoSqNLP f g h ρ
    have hnn := P.lagrangianSecondDeriv_nonneg_on_kktCriticalCone_of_isLocalMinOn_hasLICQ
      hmin_P ho_cd heq_cd hineq_cd hlicq_P hkkt_P hd_P
    rw [spoSqNLP_lagrangianSecondDeriv_eq ρ lam mu _ hf hg hh, hadamard_zero_right,
      inner_zero_right, mul_zero, norm_zero, sq, mul_zero, add_zero, mul_zero, add_zero] at hnn
    exact hnn
  exact ⟨(lam, mu), ⟨hstat, hsec⟩, fun _ ⟨hstat', _⟩ ↦ huniq _ hstat'⟩

end SecondOrderNecessity

end Papers.arxiv_2210_09589
