module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naghmeh Akhavan, James A. Yorke,
   "Extinction of multiple populations and a team of Die-out Lyapunov functions",
   arXiv:2203.01432, https://arxiv.org/abs/2203.01432, DOI: https://doi.org/10.1137/22m1500253.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LyapunovLimit.FirstOrder
public import PaperLib.LinearAlgebra.Matrix.CircuitImbalance.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fintype.Order

/-!
# Core Definitions for Trophic Lotka-Volterra Systems and Die-Out Lyapunov Teams

This module defines the shared mathematical objects and basic API for the formalization of
Naghmeh Akhavan and James A. Yorke, *"Extinction of multiple populations and a team of Die-out
Lyapunov functions"* (`arXiv:2203.01432`, *SIAM J. Appl. Dyn. Syst.* 2023):

- The nonnegative and open positive orthants `nonnegOrthant d` and `posOrthant d` in `Fin d → ℝ`.
- The autonomous generalized Lotka-Volterra vector field `lvVectorField`, the trophic condition
  `IsTrophic` (`T1` and `T2`), forward Lotka-Volterra trajectories `IsLVTrajectory`, globally
  attracting trapping regions `IsGloballyAttractingTrappingRegion`, and the geometric trapping
  Lyapunov function `trappingLyapunov` and sublevel sets `trappingRegion`.
- The non-autonomous resource/island differential equation `resourceVectorField`, forward solutions
  `IsResourceSolutionOn` / `IsPosResourceSolution` / `IsNonnegResourceSolution`, bounded and doubly
  bounded solutions, and exponential die-out `DiesOutExponentially`.
- Die-out Lyapunov functions `IsDieOutLyapunov`, left null vectors `nullSpace S`, logarithmic
  Lyapunov functions `logLyapunov`, positive-part sums `posPartSum`, explicit decay constants
  `dieOutA` / `dieOutB`, the minimal-support team `team S` (bridged directly to
  `Submodule.IsElementaryVector`), the negative-drift team `negTeam S C`, uniform team bounds
  `teamA` / `teamB`, and kernel coordinates `kernelCoords S`.

## Main declarations

- `Papers.arxiv_2203_01432.nonnegOrthant`, `Papers.arxiv_2203_01432.posOrthant`.
- `Papers.arxiv_2203_01432.lvVectorField`, `Papers.arxiv_2203_01432.IsTrophic`,
  `Papers.arxiv_2203_01432.IsLVTrajectory`,
  `Papers.arxiv_2203_01432.IsGloballyAttractingTrappingRegion`,
  `Papers.arxiv_2203_01432.trappingWeight`, `Papers.arxiv_2203_01432.trappingLyapunov`,
  `Papers.arxiv_2203_01432.trappingRegion`.
- `Papers.arxiv_2203_01432.resourceVectorField`,
  `Papers.arxiv_2203_01432.IsResourceSolutionOn`,
  `Papers.arxiv_2203_01432.IsPosResourceSolution`,
  `Papers.arxiv_2203_01432.IsNonnegResourceSolution`,
  `Papers.arxiv_2203_01432.IsBoundedPosResourceSolution`,
  `Papers.arxiv_2203_01432.IsBoundedNonnegResourceSolution`,
  `Papers.arxiv_2203_01432.IsDoublyBoundedSolution`,
  `Papers.arxiv_2203_01432.DiesOutExponentially`.
- `Papers.arxiv_2203_01432.IsDieOutLyapunov`, `Papers.arxiv_2203_01432.nullSpace`,
  `Papers.arxiv_2203_01432.logLyapunov`, `Papers.arxiv_2203_01432.posPartSum`,
  `Papers.arxiv_2203_01432.dieOutA`, `Papers.arxiv_2203_01432.dieOutB`,
  `Papers.arxiv_2203_01432.team`, `Papers.arxiv_2203_01432.negTeam`,
  `Papers.arxiv_2203_01432.teamA`, `Papers.arxiv_2203_01432.teamB`,
  `Papers.arxiv_2203_01432.kernelCoords`.

## Source correspondence

`main.tex` (`arXiv:2203.01432`):
- `eq:LV`, `eq:LV1`: `lvVectorField`, `IsLVTrajectory`.
- `trophic-def`: `IsTrophic`.
- Section 1 trapping-region definition: `nonnegOrthant`, `IsGloballyAttractingTrappingRegion`.
- `eq:Z`, `eq:Z1`, `def dieout`: `resourceVectorField`, `IsResourceSolutionOn`,
  `IsPosResourceSolution`, `IsNonnegResourceSolution`, `IsBoundedPosResourceSolution`,
  `IsBoundedNonnegResourceSolution`, `DiesOutExponentially`.
- `def Die-out`, `def:nuS`, `lyap`: `IsDieOutLyapunov`, `nullSpace`, `logLyapunov`.
- Section 4 doubly bounded definition: `IsDoublyBoundedSolution`.
- `nu plus`, `def a b`: `posPartSum`, `dieOutA`, `dieOutB`.
- `support`, `a cT`, `b cT`, Section 4 kernel-coordinate definition: `team`, `negTeam`, `teamA`,
  `teamB`, `kernelCoords`.
- `vdot`: `trappingWeight`, `trappingLyapunov`, `trappingRegion`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Set
open scoped Topology

namespace Papers.arxiv_2203_01432

/-! ### Orthants -/

section Orthants

/-- The closed nonnegative orthant `{X : Fin d → ℝ | ∀ i, 0 ≤ X i}` in `ℝ^d`. -/
def nonnegOrthant (d : ℕ) : Set (Fin d → ℝ) :=
  {X | ∀ i, 0 ≤ X i}

/-- Definitional unfolding of `nonnegOrthant`. -/
theorem nonnegOrthant_def (d : ℕ) :
    nonnegOrthant d = {X | ∀ i, 0 ≤ X i} := by
  rfl

@[simp, grind =]
theorem mem_nonnegOrthant_iff {d : ℕ} {X : Fin d → ℝ} :
    X ∈ nonnegOrthant d ↔ ∀ i, 0 ≤ X i := by
  rfl

/-- The open positive orthant `{X : Fin d → ℝ | ∀ i, 0 < X i}` in `ℝ^d`. -/
def posOrthant (d : ℕ) : Set (Fin d → ℝ) :=
  {X | ∀ i, 0 < X i}

/-- Definitional unfolding of `posOrthant`. -/
theorem posOrthant_def (d : ℕ) :
    posOrthant d = {X | ∀ i, 0 < X i} := by
  rfl

@[simp, grind =]
theorem mem_posOrthant_iff {d : ℕ} {X : Fin d → ℝ} :
    X ∈ posOrthant d ↔ ∀ i, 0 < X i := by
  rfl

/-- The open positive orthant is contained in the closed nonnegative orthant. -/
theorem posOrthant_subset_nonnegOrthant (d : ℕ) :
    posOrthant d ⊆ nonnegOrthant d := fun _ hX i ↦ (hX i).le

/-- The open positive orthant is open in `Fin d → ℝ`. -/
theorem isOpen_posOrthant (d : ℕ) : IsOpen (posOrthant d) := by
  have heq : posOrthant d = ⋂ i : Fin d, (fun X : Fin d → ℝ ↦ X i) ⁻¹' Ioi 0 := by
    ext X
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)

/-- The closed nonnegative orthant is closed in `Fin d → ℝ`. -/
theorem isClosed_nonnegOrthant (d : ℕ) : IsClosed (nonnegOrthant d) := by
  have heq : nonnegOrthant d = ⋂ i : Fin d, (fun X : Fin d → ℝ ↦ X i) ⁻¹' Ici 0 := by
    ext X
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)

/-- The open positive orthant is convex. -/
theorem convex_posOrthant (d : ℕ) : Convex ℝ (posOrthant d) := by
  intro X hX Y hY a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · have hb' : b = 1 := by linarith
    subst hb'
    simpa using hY i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hX i)) (mul_nonneg hb (hY i).le)

/-- The closed nonnegative orthant is convex. -/
theorem convex_nonnegOrthant (d : ℕ) : Convex ℝ (nonnegOrthant d) := by
  intro X hX Y hY a b ha hb _ i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hX i)) (mul_nonneg hb (hY i))

/-- The open positive orthant is nonempty (it contains the all-ones vector). -/
theorem nonempty_posOrthant (d : ℕ) : (posOrthant d).Nonempty :=
  ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩

end Orthants

/-! ### Lotka-Volterra Systems, Trophic Condition, and Trapping Regions -/

section LotkaVolterra

/-- Right-hand side `X ↦ X · (C + S *ᵥ X)` of the generalized Lotka-Volterra system
`xᵢ' = xᵢ (cᵢ + ∑ⱼ sᵢⱼ xⱼ)`. -/
def lvVectorField {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (C : Fin d → ℝ)
    (X : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ X i * (C i + (S *ᵥ X) i)

/-- Definitional unfolding of `lvVectorField`. -/
theorem lvVectorField_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (C : Fin d → ℝ) :
    lvVectorField S C = fun X i ↦ X i * (C i + (S *ᵥ X) i) := by
  rfl

@[simp, grind =]
theorem lvVectorField_apply {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (C : Fin d → ℝ)
    (X : Fin d → ℝ) (i : Fin d) :
    lvVectorField S C X i = X i * (C i + (S *ᵥ X) i) := by
  rfl

/-- The Lotka-Volterra vector field is smooth (`C^∞`) on `Fin d → ℝ`. -/
theorem contDiff_lvVectorField {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (C : Fin d → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (lvVectorField S C) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun X : Fin d → ℝ ↦ (S *ᵥ X) i) := by
    have heq : (fun X : Fin d → ℝ ↦ (S *ᵥ X) i) =
        fun X ↦ ∑ j : Fin d, S i j * X j := by
      ext X
      simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j)
  exact (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).mul (contDiff_const.add hlin)

/-- A generalized Lotka-Volterra system `(S, C)` is trophic if:
- `(T1)` whenever `0 ≤ C n`, the self-interaction entry satisfies `S n n < 0`;
- `(T2)` whenever `0 < S n m`, one has `m < n` and `S m n < 0`. -/
def IsTrophic {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (C : Fin d → ℝ) : Prop :=
  (∀ n : Fin d, 0 ≤ C n → S n n < 0) ∧
    (∀ n m : Fin d, 0 < S n m → m < n ∧ S m n < 0)

/-- Definitional unfolding of `IsTrophic`. -/
theorem isTrophic_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (C : Fin d → ℝ) :
    IsTrophic S C =
      ((∀ n : Fin d, 0 ≤ C n → S n n < 0) ∧
        (∀ n m : Fin d, 0 < S n m → m < n ∧ S m n < 0)) := by
  rfl

@[simp, grind =]
theorem isTrophic_iff {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ} :
    IsTrophic S C ↔
      (∀ n : Fin d, 0 ≤ C n → S n n < 0) ∧
        (∀ n m : Fin d, 0 < S n m → m < n ∧ S m n < 0) := by
  rfl

/-- Condition `(T1)` of a trophic system: nonnegative growth rate forces negative
self-interaction. -/
theorem IsTrophic.diag_lt_zero {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ}
    (h : IsTrophic S C) {n : Fin d} (hc : 0 ≤ C n) : S n n < 0 :=
  h.1 n hc

/-- Condition `(T2)` of a trophic system: every positive entry lies strictly below the diagonal and
its transpose entry is strictly negative. -/
theorem IsTrophic.pos_implies_lt_and_symm_neg {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ}
    (h : IsTrophic S C) {n m : Fin d} (hpos : 0 < S n m) : m < n ∧ S m n < 0 :=
  h.2 n m hpos

/-- Condition `(T2)` implies that all diagonal entries of a trophic matrix are nonpositive. -/
theorem IsTrophic.diag_nonpos {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ}
    (h : IsTrophic S C) (n : Fin d) : S n n ≤ 0 := by
  by_contra hlt
  exact lt_irrefl n (h.2 n n (not_le.mp hlt)).1

/-- Condition `(T2)` implies that all entries strictly above the diagonal (`n < m`) are
nonpositive. -/
theorem IsTrophic.upper_nonpos {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ}
    (h : IsTrophic S C) {n m : Fin d} (hnm : n < m) : S n m ≤ 0 := by
  by_contra hlt
  exact lt_asymm hnm (h.2 n m (not_le.mp hlt)).1

/-- A forward trajectory of the generalized Lotka-Volterra system `(S, C)` in the nonnegative
orthant starting at time `t₀`. -/
def IsLVTrajectory {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (C : Fin d → ℝ)
    (t₀ : ℝ) (X : ℝ → Fin d → ℝ) : Prop :=
  ODE.IsForwardTrajectoryOn (lvVectorField S C) (nonnegOrthant d) t₀ X

/-- Definitional unfolding of `IsLVTrajectory`. -/
theorem isLVTrajectory_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (C : Fin d → ℝ)
    (t₀ : ℝ) (X : ℝ → Fin d → ℝ) :
    IsLVTrajectory S C t₀ X =
      ODE.IsForwardTrajectoryOn (lvVectorField S C) (nonnegOrthant d) t₀ X := by
  rfl

@[simp, grind =]
theorem isLVTrajectory_iff {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {C : Fin d → ℝ}
    {t₀ : ℝ} {X : ℝ → Fin d → ℝ} :
    IsLVTrajectory S C t₀ X ↔
      ∀ t ≥ t₀, X t ∈ nonnegOrthant d ∧
        HasDerivWithinAt X (lvVectorField S C (X t)) (Ici t₀) t := by
  rw [isLVTrajectory_def, ODE.isForwardTrajectoryOn_iff]

/-- A subset `Γ ⊆ ℝ^d` is a globally attracting trapping region for the Lotka-Volterra system
`(S, C)` on the nonnegative orthant if `Γ` is bounded and every forward trajectory `X` in
`nonnegOrthant d` eventually enters `Γ` and never leaves `Γ` once inside. -/
def IsGloballyAttractingTrappingRegion {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (C : Fin d → ℝ)
    (Γ : Set (Fin d → ℝ)) : Prop :=
  Bornology.IsBounded Γ ∧
    ∀ (t₀ : ℝ) (X : ℝ → Fin d → ℝ), IsLVTrajectory S C t₀ X →
      (∃ T ≥ t₀, ∀ t ≥ T, X t ∈ Γ) ∧
      (∀ t₁ ≥ t₀, X t₁ ∈ Γ → ∀ t ≥ t₁, X t ∈ Γ)

/-- Definitional unfolding of `IsGloballyAttractingTrappingRegion`. -/
theorem isGloballyAttractingTrappingRegion_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (C : Fin d → ℝ) (Γ : Set (Fin d → ℝ)) :
    IsGloballyAttractingTrappingRegion S C Γ =
      (Bornology.IsBounded Γ ∧
        ∀ (t₀ : ℝ) (X : ℝ → Fin d → ℝ), IsLVTrajectory S C t₀ X →
          (∃ T ≥ t₀, ∀ t ≥ T, X t ∈ Γ) ∧
          (∀ t₁ ≥ t₀, X t₁ ∈ Γ → ∀ t ≥ t₁, X t ∈ Γ)) := by
  rfl

@[simp, grind =]
theorem isGloballyAttractingTrappingRegion_iff {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {C : Fin d → ℝ} {Γ : Set (Fin d → ℝ)} :
    IsGloballyAttractingTrappingRegion S C Γ ↔
      Bornology.IsBounded Γ ∧
        ∀ (t₀ : ℝ) (X : ℝ → Fin d → ℝ), IsLVTrajectory S C t₀ X →
          (∃ T ≥ t₀, ∀ t ≥ T, X t ∈ Γ) ∧
          (∀ t₁ ≥ t₀, X t₁ ∈ Γ → ∀ t ≥ t₁, X t ∈ Γ) := by
  rfl

/-- Geometric weight vector `ℰ = (ε, ε², …, ε^d)` indexed by `Fin d`. -/
def trappingWeight (d : ℕ) (ε : ℝ) : Fin d → ℝ :=
  fun n ↦ ε ^ ((n : ℕ) + 1)

/-- Definitional unfolding of `trappingWeight`. -/
theorem trappingWeight_def (d : ℕ) (ε : ℝ) :
    trappingWeight d ε = fun n : Fin d ↦ ε ^ ((n : ℕ) + 1) := by
  rfl

@[simp, grind =]
theorem trappingWeight_apply (d : ℕ) (ε : ℝ) (n : Fin d) :
    trappingWeight d ε n = ε ^ ((n : ℕ) + 1) := by
  rfl

/-- Every coordinate of `trappingWeight d ε` is strictly positive when `0 < ε`. -/
theorem trappingWeight_pos {d : ℕ} {ε : ℝ} (hε : 0 < ε) (n : Fin d) :
    0 < trappingWeight d ε n :=
  pow_pos hε _

/-- Trapping Lyapunov function `V(X) = ∑_{n=1}^d ε^n x_n = ℰ · X`. -/
def trappingLyapunov (d : ℕ) (ε : ℝ) (X : Fin d → ℝ) : ℝ :=
  dotProduct (trappingWeight d ε) X

/-- Definitional unfolding of `trappingLyapunov`. -/
theorem trappingLyapunov_def (d : ℕ) (ε : ℝ) :
    trappingLyapunov d ε = fun X ↦ dotProduct (trappingWeight d ε) X := by
  rfl

@[simp, grind =]
theorem trappingLyapunov_apply (d : ℕ) (ε : ℝ) (X : Fin d → ℝ) :
    trappingLyapunov d ε X = ∑ n : Fin d, ε ^ ((n : ℕ) + 1) * X n := by
  rfl

/-- On the nonnegative orthant, `trappingLyapunov d ε X ≥ 0` whenever `0 ≤ ε`. -/
theorem trappingLyapunov_nonneg {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {X : Fin d → ℝ}
    (hX : X ∈ nonnegOrthant d) : 0 ≤ trappingLyapunov d ε X := by
  rw [trappingLyapunov_apply]
  exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (pow_nonneg hε ((n : ℕ) + 1)) (hX n)

/-- `trappingLyapunov d ε` is Fréchet differentiable everywhere on `Fin d → ℝ`, with derivative
given by the linear functional `v ↦ ∑ n, ε ^ (n + 1) * v n`. -/
theorem hasFDerivAt_trappingLyapunov (d : ℕ) (ε : ℝ) (X : Fin d → ℝ) :
    HasFDerivAt (trappingLyapunov d ε)
      (∑ n : Fin d,
        (ε ^ ((n : ℕ) + 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) n) X := by
  have hfun : trappingLyapunov d ε =
      fun Y : Fin d → ℝ ↦ ∑ n : Fin d, ε ^ ((n : ℕ) + 1) * Y n := by
    ext Y
    simp
  rw [hfun]
  have hterm : ∀ n : Fin d,
      HasFDerivAt (fun Y : Fin d → ℝ ↦ ε ^ ((n : ℕ) + 1) * Y n)
        ((ε ^ ((n : ℕ) + 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) n) X := fun n ↦ by
    simpa [smul_eq_mul] using
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) n).hasFDerivAt
        (x := X)).const_mul (ε ^ ((n : ℕ) + 1))
  exact HasFDerivAt.fun_sum fun n _ ↦ hterm n

/-- `trappingLyapunov d ε` is Fréchet differentiable everywhere on `Fin d → ℝ`. -/
theorem differentiable_trappingLyapunov (d : ℕ) (ε : ℝ) :
    Differentiable ℝ (trappingLyapunov d ε) := fun X ↦
  (hasFDerivAt_trappingLyapunov d ε X).differentiableAt

/-- Exact formula for the Lie derivative of `trappingLyapunov d ε` along any vector field `F`. -/
theorem lieDeriv_trappingLyapunov {d : ℕ} (ε : ℝ) (F : (Fin d → ℝ) → Fin d → ℝ)
    (X : Fin d → ℝ) :
    ODE.orbitalDeriv (trappingLyapunov d ε) F X =
      ∑ n : Fin d, ε ^ ((n : ℕ) + 1) * F X n := by
  rw [ODE.orbitalDeriv_def, (hasFDerivAt_trappingLyapunov d ε X).fderiv]
  simp [smul_eq_mul]

/-- The sublevel set `Γ_λ = {X ∈ nonnegOrthant d | trappingLyapunov d ε X ≤ lam}`. -/
def trappingRegion (d : ℕ) (ε lam : ℝ) : Set (Fin d → ℝ) :=
  {X ∈ nonnegOrthant d | trappingLyapunov d ε X ≤ lam}

/-- Definitional unfolding of `trappingRegion`. -/
theorem trappingRegion_def (d : ℕ) (ε lam : ℝ) :
    trappingRegion d ε lam = {X ∈ nonnegOrthant d | trappingLyapunov d ε X ≤ lam} := by
  rfl

@[simp, grind =]
theorem mem_trappingRegion_iff {d : ℕ} {ε lam : ℝ} {X : Fin d → ℝ} :
    X ∈ trappingRegion d ε lam ↔ X ∈ nonnegOrthant d ∧ trappingLyapunov d ε X ≤ lam := by
  rfl

/-- For `0 < ε`, the sublevel region `trappingRegion d ε lam` is bounded in `Fin d → ℝ`. -/
theorem isBounded_trappingRegion {d : ℕ} {ε lam : ℝ} (hε : 0 < ε) :
    Bornology.IsBounded (trappingRegion d ε lam) := by
  let M : ℝ := max 0 lam / min 1 (ε ^ d)
  have hden : 0 < min 1 (ε ^ d) := lt_min zero_lt_one (pow_pos hε d)
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨M, fun X hX ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg
    (div_nonneg (le_max_left 0 lam) hden.le)]
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (hX.1 n)]
  have hterm : ε ^ ((n : ℕ) + 1) * X n ≤ trappingLyapunov d ε X := by
    rw [trappingLyapunov_apply]
    exact Finset.single_le_sum (f := fun m : Fin d ↦ ε ^ ((m : ℕ) + 1) * X m)
      (fun m _ ↦ mul_nonneg (pow_nonneg hε.le ((m : ℕ) + 1)) (hX.1 m)) (Finset.mem_univ n)
  have hpow_ge : min 1 (ε ^ d) ≤ ε ^ ((n : ℕ) + 1) := by
    by_cases hε1 : ε ≤ 1
    · exact (min_le_right _ _).trans (pow_le_pow_of_le_one hε.le hε1 n.isLt)
    · have h1le : (1 : ℝ) ≤ ε := le_of_not_ge hε1
      exact (min_le_left _ _).trans (one_le_pow₀ h1le)
  have hle : min 1 (ε ^ d) * X n ≤ max 0 lam :=
    (mul_le_mul_of_nonneg_right hpow_ge (hX.1 n)).trans
      (hterm.trans (hX.2.trans (le_max_right 0 lam)))
  exact (le_div_iff₀ hden).mpr (by linarith)

end LotkaVolterra

/-! ### Non-Autonomous Resource System and Exponential Die-Out -/

section ResourceSystem

/-- Right-hand side `X ↦ X · (C + S *ᵥ Z)` of the non-autonomous resource model
`xᵢ'(t) = xᵢ(t) (cᵢ + ∑ⱼ sᵢⱼ zⱼ(t))`. -/
def resourceVectorField {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) (C : Fin d → ℝ)
    (Z : Fin d' → ℝ) (X : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ X i * (C i + (S *ᵥ Z) i)

/-- Definitional unfolding of `resourceVectorField`. -/
theorem resourceVectorField_def {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) (C : Fin d → ℝ) :
    resourceVectorField S C = fun Z X i ↦ X i * (C i + (S *ᵥ Z) i) := by
  rfl

@[simp, grind =]
theorem resourceVectorField_apply {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) (C : Fin d → ℝ)
    (Z : Fin d' → ℝ) (X : Fin d → ℝ) (i : Fin d) :
    resourceVectorField S C Z X i = X i * (C i + (S *ᵥ Z) i) := by
  rfl

/-- A forward solution `X` on `[0, ∞)` of the non-autonomous resource differential equation
`X'(t) = X(t) · (C + S *ᵥ Z(t))` staying inside `U`, with continuous resource forcing `Z` on
`[0, ∞)`. -/
def IsResourceSolutionOn {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) (C : Fin d → ℝ)
    (U : Set (Fin d → ℝ)) (Z : ℝ → Fin d' → ℝ) (X : ℝ → Fin d → ℝ) : Prop :=
  ContinuousOn Z (Ici 0) ∧
    (∀ t ≥ 0, X t ∈ U) ∧
    ∀ t ≥ 0, HasDerivWithinAt X (resourceVectorField S C (Z t) (X t)) (Ici 0) t

/-- Definitional unfolding of `IsResourceSolutionOn`. -/
theorem isResourceSolutionOn_def {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) (C : Fin d → ℝ)
    (U : Set (Fin d → ℝ)) (Z : ℝ → Fin d' → ℝ) (X : ℝ → Fin d → ℝ) :
    IsResourceSolutionOn S C U Z X =
      (ContinuousOn Z (Ici 0) ∧
        (∀ t ≥ 0, X t ∈ U) ∧
        ∀ t ≥ 0, HasDerivWithinAt X (resourceVectorField S C (Z t) (X t)) (Ici 0) t) := by
  rfl

@[simp, grind =]
theorem isResourceSolutionOn_iff {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ} {C : Fin d → ℝ}
    {U : Set (Fin d → ℝ)} {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ} :
    IsResourceSolutionOn S C U Z X ↔
      ContinuousOn Z (Ici 0) ∧
        (∀ t ≥ 0, X t ∈ U) ∧
        ∀ t ≥ 0, HasDerivWithinAt X (resourceVectorField S C (Z t) (X t)) (Ici 0) t := by
  rfl

/-- Coordinatewise derivative of a resource solution on `[0, ∞)`. -/
theorem IsResourceSolutionOn.hasDerivWithinAt_coord {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} {U : Set (Fin d → ℝ)} {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ}
    (hX : IsResourceSolutionOn S C U Z X) {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    HasDerivWithinAt (fun s ↦ X s i) (X t i * (C i + (S *ᵥ Z t) i)) (Ici 0) t := by
  have hpi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt
    (x := X t) |>.comp_hasDerivWithinAt t (hX.2.2 t ht)
  simpa [Function.comp_def, resourceVectorField_apply] using hpi

/-- Two-sided coordinatewise derivative of a resource solution at any `t > 0`. -/
theorem IsResourceSolutionOn.hasDerivAt_coord {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} {U : Set (Fin d → ℝ)} {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ}
    (hX : IsResourceSolutionOn S C U Z X) {t : ℝ} (ht : 0 < t) (i : Fin d) :
    HasDerivAt (fun s ↦ X s i) (X t i * (C i + (S *ᵥ Z t) i)) t :=
  (hX.hasDerivWithinAt_coord ht.le i).hasDerivAt (Ici_mem_nhds ht)

/-- Forward solution of the resource differential equation in the open positive orthant
`posOrthant d`. -/
def IsPosResourceSolution {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) (C : Fin d → ℝ)
    (Z : ℝ → Fin d' → ℝ) (X : ℝ → Fin d → ℝ) : Prop :=
  IsResourceSolutionOn S C (posOrthant d) Z X

/-- Definitional unfolding of `IsPosResourceSolution`. -/
theorem isPosResourceSolution_def {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) (C : Fin d → ℝ)
    (Z : ℝ → Fin d' → ℝ) (X : ℝ → Fin d → ℝ) :
    IsPosResourceSolution S C Z X = IsResourceSolutionOn S C (posOrthant d) Z X := by
  rfl

@[simp, grind =]
theorem isPosResourceSolution_iff {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ} {C : Fin d → ℝ}
    {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ} :
    IsPosResourceSolution S C Z X ↔ IsResourceSolutionOn S C (posOrthant d) Z X := by
  rfl

/-- Forward solution of the resource differential equation in the closed nonnegative orthant
`nonnegOrthant d`. -/
def IsNonnegResourceSolution {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) (C : Fin d → ℝ)
    (Z : ℝ → Fin d' → ℝ) (X : ℝ → Fin d → ℝ) : Prop :=
  IsResourceSolutionOn S C (nonnegOrthant d) Z X

/-- Definitional unfolding of `IsNonnegResourceSolution`. -/
theorem isNonnegResourceSolution_def {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) (C : Fin d → ℝ)
    (Z : ℝ → Fin d' → ℝ) (X : ℝ → Fin d → ℝ) :
    IsNonnegResourceSolution S C Z X = IsResourceSolutionOn S C (nonnegOrthant d) Z X := by
  rfl

@[simp, grind =]
theorem isNonnegResourceSolution_iff {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ} {C : Fin d → ℝ}
    {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ} :
    IsNonnegResourceSolution S C Z X ↔ IsResourceSolutionOn S C (nonnegOrthant d) Z X := by
  rfl

/-- A bounded positive solution of the resource model with coordinate upper bound `β`. -/
def IsBoundedPosResourceSolution {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) (C : Fin d → ℝ)
    (Z : ℝ → Fin d' → ℝ) (X : ℝ → Fin d → ℝ) (β : ℝ) : Prop :=
  IsPosResourceSolution S C Z X ∧ ∀ t ≥ 0, ∀ i : Fin d, X t i ≤ β

/-- Definitional unfolding of `IsBoundedPosResourceSolution`. -/
theorem isBoundedPosResourceSolution_def {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) (C : Fin d → ℝ)
    (Z : ℝ → Fin d' → ℝ) (X : ℝ → Fin d → ℝ) (β : ℝ) :
    IsBoundedPosResourceSolution S C Z X β =
      (IsPosResourceSolution S C Z X ∧ ∀ t ≥ 0, ∀ i : Fin d, X t i ≤ β) := by
  rfl

@[simp, grind =]
theorem isBoundedPosResourceSolution_iff {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ} {β : ℝ} :
    IsBoundedPosResourceSolution S C Z X β ↔
      IsPosResourceSolution S C Z X ∧ ∀ t ≥ 0, ∀ i : Fin d, X t i ≤ β := by
  rfl

/-- A bounded nonnegative solution of the resource model with coordinate upper bound `β`. -/
def IsBoundedNonnegResourceSolution {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) (C : Fin d → ℝ)
    (Z : ℝ → Fin d' → ℝ) (X : ℝ → Fin d → ℝ) (β : ℝ) : Prop :=
  IsNonnegResourceSolution S C Z X ∧ ∀ t ≥ 0, ∀ i : Fin d, X t i ≤ β

/-- Definitional unfolding of `IsBoundedNonnegResourceSolution`. -/
theorem isBoundedNonnegResourceSolution_def {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ)
    (C : Fin d → ℝ) (Z : ℝ → Fin d' → ℝ) (X : ℝ → Fin d → ℝ) (β : ℝ) :
    IsBoundedNonnegResourceSolution S C Z X β =
      (IsNonnegResourceSolution S C Z X ∧ ∀ t ≥ 0, ∀ i : Fin d, X t i ≤ β) := by
  rfl

@[simp, grind =]
theorem isBoundedNonnegResourceSolution_iff {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ}
    {C : Fin d → ℝ} {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ} {β : ℝ} :
    IsBoundedNonnegResourceSolution S C Z X β ↔
      IsNonnegResourceSolution S C Z X ∧ ∀ t ≥ 0, ∀ i : Fin d, X t i ≤ β := by
  rfl

/-- A doubly bounded solution of the resource model: there exists `β > 0` such that
`1 / β < X t i < β` for all `t ≥ 0` and all coordinates `i`. -/
def IsDoublyBoundedSolution {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) (C : Fin d → ℝ)
    (Z : ℝ → Fin d' → ℝ) (X : ℝ → Fin d → ℝ) : Prop :=
  IsPosResourceSolution S C Z X ∧
    ∃ β > 0, ∀ t ≥ 0, ∀ i : Fin d, 1 / β < X t i ∧ X t i < β

/-- Definitional unfolding of `IsDoublyBoundedSolution`. -/
theorem isDoublyBoundedSolution_def {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) (C : Fin d → ℝ)
    (Z : ℝ → Fin d' → ℝ) (X : ℝ → Fin d → ℝ) :
    IsDoublyBoundedSolution S C Z X =
      (IsPosResourceSolution S C Z X ∧
        ∃ β > 0, ∀ t ≥ 0, ∀ i : Fin d, 1 / β < X t i ∧ X t i < β) := by
  rfl

@[simp, grind =]
theorem isDoublyBoundedSolution_iff {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ} {C : Fin d → ℝ}
    {Z : ℝ → Fin d' → ℝ} {X : ℝ → Fin d → ℝ} :
    IsDoublyBoundedSolution S C Z X ↔
      IsPosResourceSolution S C Z X ∧
        ∃ β > 0, ∀ t ≥ 0, ∀ i : Fin d, 1 / β < X t i ∧ X t i < β := by
  rfl

/-- Every forward Lotka-Volterra trajectory on `[0, ∞)` is a non-autonomous resource solution with
`Z = X`. -/
theorem IsLVTrajectory.toNonnegResourceSolution {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {C : Fin d → ℝ} {X : ℝ → Fin d → ℝ} (hX : IsLVTrajectory S C 0 X) :
    IsNonnegResourceSolution S C X X := by
  rw [isLVTrajectory_def] at hX
  refine ⟨hX.continuousOn, fun t ht ↦ hX.mem ht, fun t ht ↦ ?_⟩
  simpa [resourceVectorField_def, lvVectorField_def] using hX.hasDerivWithinAt ht

/-- Extracting a focal subsystem from an `N`-species Lotka-Volterra trajectory: if the species
indexed by `rowIdx : Fin d → Fin N` interact only with the species indexed by
`colIdx : Fin d' → Fin N` (where `colIdx` is injective and `S (rowIdx i) k = 0` for all `k`
outside the range of `colIdx`), then `t ↦ X t ∘ rowIdx` is a nonnegative resource solution with
submatrix `S.submatrix rowIdx colIdx`, growth rates `C ∘ rowIdx`, and resource forcing
`t ↦ X t ∘ colIdx`. -/
theorem IsLVTrajectory.submatrix_toNonnegResourceSolution {N d d' : ℕ}
    {S : Matrix (Fin N) (Fin N) ℝ} {C : Fin N → ℝ} {X : ℝ → Fin N → ℝ}
    (hX : IsLVTrajectory S C 0 X) (rowIdx : Fin d → Fin N) (colIdx : Fin d' → Fin N)
    (hcol_inj : Function.Injective colIdx)
    (hzero : ∀ (i : Fin d) (k : Fin N), k ∉ Set.range colIdx → S (rowIdx i) k = 0) :
    IsNonnegResourceSolution (S.submatrix rowIdx colIdx) (C ∘ rowIdx)
      (fun t j ↦ X t (colIdx j)) (fun t i ↦ X t (rowIdx i)) := by
  rw [isLVTrajectory_def] at hX
  refine ⟨?_, fun t ht i ↦ hX.mem ht (rowIdx i), fun t ht ↦ ?_⟩
  · exact continuousOn_pi.mpr fun j ↦
      (continuous_apply (colIdx j)).comp_continuousOn hX.continuousOn
  · refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
    have hcoord := (hasDerivWithinAt_pi.mp (hX.hasDerivWithinAt ht)) (rowIdx i)
    have hsum :
        (S *ᵥ X t) (rowIdx i) =
          (S.submatrix rowIdx colIdx *ᵥ fun j ↦ X t (colIdx j)) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      symm
      calc ∑ j : Fin d', S (rowIdx i) (colIdx j) * X t (colIdx j)
          = ∑ k ∈ Finset.univ.image colIdx, S (rowIdx i) k * X t k := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ hcol_inj hab)]
        _ = ∑ k : Fin N, S (rowIdx i) k * X t k := by
            refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
            have hnot : k ∉ Set.range colIdx := by
              rintro ⟨j, rfl⟩
              exact hk (Finset.mem_image_of_mem colIdx (Finset.mem_univ j))
            rw [hzero i k hnot, zero_mul]
    simpa [lvVectorField_apply, resourceVectorField_apply, Function.comp_apply, hsum] using hcoord

/-- At least `k` species (coordinates of `X`) die out exponentially fast if there exist `aStar`
and `bStar > 0` such that at every time `t ≥ 0` there are at least `k` coordinates satisfying
`X t i ≤ exp (aStar - bStar * t)`. -/
def DiesOutExponentially {d : ℕ} (k : ℕ) (X : ℝ → Fin d → ℝ) : Prop :=
  ∃ (aStar bStar : ℝ), 0 < bStar ∧
    ∀ t ≥ 0, ∃ I : Finset (Fin d), k ≤ I.card ∧ ∀ i ∈ I, X t i ≤ Real.exp (aStar - bStar * t)

/-- Definitional unfolding of `DiesOutExponentially`. -/
theorem diesOutExponentially_def {d : ℕ} (k : ℕ) (X : ℝ → Fin d → ℝ) :
    DiesOutExponentially k X =
      (∃ (aStar bStar : ℝ), 0 < bStar ∧
        ∀ t ≥ 0, ∃ I : Finset (Fin d), k ≤ I.card ∧
          ∀ i ∈ I, X t i ≤ Real.exp (aStar - bStar * t)) := by
  rfl

@[simp, grind =]
theorem diesOutExponentially_iff {d : ℕ} {k : ℕ} {X : ℝ → Fin d → ℝ} :
    DiesOutExponentially k X ↔
      ∃ (aStar bStar : ℝ), 0 < bStar ∧
        ∀ t ≥ 0, ∃ I : Finset (Fin d), k ≤ I.card ∧
          ∀ i ∈ I, X t i ≤ Real.exp (aStar - bStar * t) := by
  rfl

/-- If `k` species die out exponentially fast and `k' ≤ k`, then `k'` species die out
exponentially fast. -/
theorem DiesOutExponentially.mono {d k k' : ℕ} {X : ℝ → Fin d → ℝ}
    (h : DiesOutExponentially k X) (hkk' : k' ≤ k) : DiesOutExponentially k' X := by
  rcases h with ⟨aStar, bStar, hb, hI⟩
  refine ⟨aStar, bStar, hb, fun t ht ↦ ?_⟩
  rcases hI t ht with ⟨I, hcard, hbound⟩
  exact ⟨I, hkk'.trans hcard, hbound⟩

end ResourceSystem

/-! ### Die-Out Lyapunov Functions, Null Space, Minimal-Support Team, and Decay Constants -/

section DieOutTeamDefs

/-- A scalar function `V : (Fin d → ℝ) → ℝ` is a die-out Lyapunov function for a vector field `F`
on the open positive orthant if `V` is Fréchet differentiable on `posOrthant d` and
`ODE.orbitalDeriv V F X < 0` for every `X ∈ posOrthant d`. -/
def IsDieOutLyapunov {d : ℕ} (F : (Fin d → ℝ) → Fin d → ℝ) (V : (Fin d → ℝ) → ℝ) : Prop :=
  DifferentiableOn ℝ V (posOrthant d) ∧ ∀ X ∈ posOrthant d, ODE.orbitalDeriv V F X < 0

/-- Definitional unfolding of `IsDieOutLyapunov`. -/
theorem isDieOutLyapunov_def {d : ℕ} (F : (Fin d → ℝ) → Fin d → ℝ) (V : (Fin d → ℝ) → ℝ) :
    IsDieOutLyapunov F V =
      (DifferentiableOn ℝ V (posOrthant d) ∧ ∀ X ∈ posOrthant d, ODE.orbitalDeriv V F X < 0) := by
  rfl

@[simp, grind =]
theorem isDieOutLyapunov_iff {d : ℕ} {F : (Fin d → ℝ) → Fin d → ℝ} {V : (Fin d → ℝ) → ℝ} :
    IsDieOutLyapunov F V ↔
      DifferentiableOn ℝ V (posOrthant d) ∧ ∀ X ∈ posOrthant d, ODE.orbitalDeriv V F X < 0 := by
  rfl

/-- The kernel `ker(Sᵀ)` of the transpose of `S : Matrix (Fin d) (Fin d') ℝ`, i.e., the submodule
of left null vectors `ν` satisfying `Sᵀ *ᵥ ν = 0` (equivalently `ν ᵥ* S = 0`). -/
def nullSpace {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) : Submodule ℝ (Fin d → ℝ) :=
  LinearMap.ker Sᵀ.mulVecLin

/-- Definitional unfolding of `nullSpace`. -/
theorem nullSpace_def {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) :
    nullSpace S = LinearMap.ker Sᵀ.mulVecLin := by
  rfl

@[simp, grind =]
theorem mem_nullSpace_iff {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ} {ν : Fin d → ℝ} :
    ν ∈ nullSpace S ↔ Sᵀ *ᵥ ν = 0 := by
  rw [nullSpace_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- Characterization of `nullSpace S` via row-vector multiplication `ν ᵥ* S = 0`. -/
theorem mem_nullSpace_iff_vecMul {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ} {ν : Fin d → ℝ} :
    ν ∈ nullSpace S ↔ ν ᵥ* S = 0 := by
  rw [mem_nullSpace_iff, Matrix.mulVec_transpose]

/-- Logarithmic die-out Lyapunov function `Λ_ν(X) = ∑ i, ν i * log (X i) = ν · ln X`. -/
noncomputable def logLyapunov {d : ℕ} (ν : Fin d → ℝ) (X : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ν i * Real.log (X i)

/-- Definitional unfolding of `logLyapunov`. -/
theorem logLyapunov_def {d : ℕ} (ν : Fin d → ℝ) :
    logLyapunov ν = fun X ↦ ∑ i : Fin d, ν i * Real.log (X i) := by
  rfl

@[simp, grind =]
theorem logLyapunov_apply {d : ℕ} (ν : Fin d → ℝ) (X : Fin d → ℝ) :
    logLyapunov ν X = ∑ i : Fin d, ν i * Real.log (X i) := by
  rfl

/-- Negating the null vector negates `logLyapunov`. -/
theorem logLyapunov_neg {d : ℕ} (ν : Fin d → ℝ) (X : Fin d → ℝ) :
    logLyapunov (-ν) X = -logLyapunov ν X := by
  simp [logLyapunov_apply, Finset.sum_neg_distrib]

/-- Scaling the null vector scales `logLyapunov`. -/
theorem logLyapunov_smul {d : ℕ} (α : ℝ) (ν : Fin d → ℝ) (X : Fin d → ℝ) :
    logLyapunov (α • ν) X = α * logLyapunov ν X := by
  simp [logLyapunov_apply, Finset.mul_sum, mul_assoc]

/-- Exact Fréchet derivative of `logLyapunov ν` at any point `X ∈ posOrthant d`. -/
theorem hasFDerivAt_logLyapunov {d : ℕ} (ν : Fin d → ℝ) {X : Fin d → ℝ}
    (hX : X ∈ posOrthant d) :
    HasFDerivAt (logLyapunov ν)
      (∑ i : Fin d,
        (ν i / X i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) X := by
  have hfun : logLyapunov ν = fun Y : Fin d → ℝ ↦ ∑ i : Fin d, ν i * Real.log (Y i) := by
    ext Y
    simp
  rw [hfun]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hcoord : HasFDerivAt (fun Y : Fin d → ℝ ↦ Y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) X :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt
  have hlog : HasFDerivAt (fun Y : Fin d → ℝ ↦ Real.log (Y i))
      ((X i)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) X := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log (hX i).ne').comp_hasFDerivAt X hcoord
  simpa [div_eq_mul_inv, mul_smul] using hlog.const_mul (ν i)

/-- `logLyapunov ν` is Fréchet differentiable on the open positive orthant `posOrthant d`. -/
theorem differentiableOn_logLyapunov {d : ℕ} (ν : Fin d → ℝ) :
    DifferentiableOn ℝ (logLyapunov ν) (posOrthant d) := fun _ hX ↦
  (hasFDerivAt_logLyapunov ν hX).differentiableAt.differentiableWithinAt

/-- Sum `ν⁺ = ∑_{j : ν j > 0} ν j` of the strictly positive coordinates of `ν`. -/
noncomputable def posPartSum {d : ℕ} (ν : Fin d → ℝ) : ℝ :=
  by classical exact ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < ν j), ν j

/-- Definitional unfolding of `posPartSum`. -/
theorem posPartSum_def {d : ℕ} (ν : Fin d → ℝ) :
    posPartSum ν =
      by classical exact ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < ν j), ν j := by
  rfl

/-- `posPartSum ν` is always nonnegative. -/
theorem posPartSum_nonneg {d : ℕ} (ν : Fin d → ℝ) : 0 ≤ posPartSum ν := by
  classical
  rw [posPartSum_def]
  exact Finset.sum_nonneg fun j hj ↦ (Finset.mem_filter.mp hj).2.le

/-- `0 < posPartSum ν` holds if and only if `ν` has at least one strictly positive coordinate. -/
theorem posPartSum_pos_iff {d : ℕ} {ν : Fin d → ℝ} :
    0 < posPartSum ν ↔ ∃ j : Fin d, 0 < ν j := by
  classical
  rw [posPartSum_def]
  constructor
  · intro hpos
    by_contra hall
    push Not at hall
    have hfilt : Finset.univ.filter (fun j : Fin d ↦ 0 < ν j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _
      exact not_lt.mpr (hall j)
    rw [hfilt, Finset.sum_empty] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨j, hj⟩
    exact Finset.sum_pos (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

/-- Positive scalar homogeneity of `posPartSum`: for `0 < α`, `(α • ν)⁺ = α * ν⁺`. -/
theorem posPartSum_smul_pos {d : ℕ} {α : ℝ} (hα : 0 < α) (ν : Fin d → ℝ) :
    posPartSum (α • ν) = α * posPartSum ν := by
  classical
  simp only [posPartSum_def, Pi.smul_apply, smul_eq_mul]
  have hfilt :
      Finset.univ.filter (fun j : Fin d ↦ 0 < α * ν j) =
        Finset.univ.filter (fun j : Fin d ↦ 0 < ν j) := by
    ext j
    simp [mul_pos_iff_of_pos_left hα]
  rw [hfilt, Finset.mul_sum]

/-- Explicit exponential prefactor `a_ν` associated with a left null vector `ν`, initial state `X₀`,
and uniform coordinate upper bound `β`:
`a_ν = -log β * (∑_{i : ν i < 0} ν i / ν⁺) + ∑_i (ν i / ν⁺) * log (X₀ i)`. -/
noncomputable def dieOutA {d : ℕ} (ν : Fin d → ℝ) (X₀ : Fin d → ℝ) (β : ℝ) : ℝ :=
  by classical
  exact -Real.log β *
      (∑ i ∈ Finset.univ.filter (fun i ↦ ν i < 0), ν i / posPartSum ν) +
    ∑ i : Fin d, (ν i / posPartSum ν) * Real.log (X₀ i)

/-- Definitional unfolding of `dieOutA`. -/
theorem dieOutA_def {d : ℕ} (ν : Fin d → ℝ) (X₀ : Fin d → ℝ) (β : ℝ) :
    dieOutA ν X₀ β =
      (by classical
       exact -Real.log β *
           (∑ i ∈ Finset.univ.filter (fun i ↦ ν i < 0), ν i / posPartSum ν) +
         ∑ i : Fin d, (ν i / posPartSum ν) * Real.log (X₀ i)) := by
  rfl

/-- Positive scale invariance of `dieOutA`: `a_{α • ν} = a_ν` for every `α > 0`. -/
theorem dieOutA_smul_pos {d : ℕ} {α : ℝ} (hα : 0 < α) (ν X₀ : Fin d → ℝ) (β : ℝ) :
    dieOutA (α • ν) X₀ β = dieOutA ν X₀ β := by
  classical
  simp only [dieOutA_def, Pi.smul_apply, smul_eq_mul, posPartSum_smul_pos hα]
  have hfilt :
      Finset.univ.filter (fun i : Fin d ↦ α * ν i < 0) =
        Finset.univ.filter (fun i : Fin d ↦ ν i < 0) := by
    ext i
    simp [mul_neg_iff, hα, not_lt.mpr hα.le]
  rw [hfilt]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact mul_div_mul_left (ν i) (posPartSum ν) hα.ne'
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_div_mul_left (ν i) (posPartSum ν) hα.ne']

/-- Explicit exponential decay rate `b_ν = |(ν / ν⁺) · C|` associated with a left null vector `ν`
and intrinsic growth-rate vector `C`. -/
noncomputable def dieOutB {d : ℕ} (ν : Fin d → ℝ) (C : Fin d → ℝ) : ℝ :=
  |dotProduct (fun i ↦ ν i / posPartSum ν) C|

/-- Definitional unfolding of `dieOutB`. -/
theorem dieOutB_def {d : ℕ} (ν : Fin d → ℝ) (C : Fin d → ℝ) :
    dieOutB ν C = |dotProduct (fun i ↦ ν i / posPartSum ν) C| := by
  rfl

/-- Positive scale invariance of `dieOutB`: `b_{α • ν} = b_ν` for every `α > 0`. -/
theorem dieOutB_smul_pos {d : ℕ} {α : ℝ} (hα : 0 < α) (ν C : Fin d → ℝ) :
    dieOutB (α • ν) C = dieOutB ν C := by
  simp only [dieOutB_def, Pi.smul_apply, smul_eq_mul, posPartSum_smul_pos hα]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [mul_div_mul_left (ν i) (posPartSum ν) hα.ne']

/-- The team `𝒯` of minimal-support null vectors of `Sᵀ`, defined directly as the elementary
vectors of `nullSpace S` (`PaperLib.CircuitImbalance.IsElementaryVector`). -/
def team {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) : Set (Fin d → ℝ) :=
  {ν | PaperLib.CircuitImbalance.IsElementaryVector (nullSpace S) ν}

/-- Definitional unfolding of `team`. -/
theorem team_def {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) :
    team S = {ν | PaperLib.CircuitImbalance.IsElementaryVector (nullSpace S) ν} := by
  rfl

@[simp, grind =]
theorem mem_team_iff {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ} {ν : Fin d → ℝ} :
    ν ∈ team S ↔ PaperLib.CircuitImbalance.IsElementaryVector (nullSpace S) ν := by
  rfl

/-- Explicit support-minimality characterization of membership in `team S`. -/
theorem mem_team_iff_minimal_support {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ} {ν : Fin d → ℝ} :
    ν ∈ team S ↔
      ν ∈ nullSpace S ∧ ν ≠ 0 ∧
        ∀ η ∈ nullSpace S, η ≠ 0 →
          Function.support η ⊆ Function.support ν → Function.support η = Function.support ν := by
  rw [mem_team_iff, PaperLib.CircuitImbalance.isElementaryVector_iff]

/-- The team `team S` is closed under negation. -/
theorem team_neg {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ} {ν : Fin d → ℝ} (hν : ν ∈ team S) :
    -ν ∈ team S :=
  PaperLib.CircuitImbalance.IsElementaryVector.neg hν

/-- The team `team S` is closed under nonzero scalar multiplication. -/
theorem team_smul {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ} {ν : Fin d → ℝ} (hν : ν ∈ team S)
    {α : ℝ} (hα : α ≠ 0) : α • ν ∈ team S :=
  PaperLib.CircuitImbalance.IsElementaryVector.smul hν hα

/-- The negative-drift subteam `𝒯_C = {ν ∈ 𝒯 | ν · C < 0}`. -/
def negTeam {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) (C : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {ν ∈ team S | dotProduct ν C < 0}

/-- Definitional unfolding of `negTeam`. -/
theorem negTeam_def {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) (C : Fin d → ℝ) :
    negTeam S C = {ν ∈ team S | dotProduct ν C < 0} := by
  rfl

@[simp, grind =]
theorem mem_negTeam_iff {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ} {C : Fin d → ℝ}
    {ν : Fin d → ℝ} :
    ν ∈ negTeam S C ↔ ν ∈ team S ∧ dotProduct ν C < 0 := by
  rfl

/-- Uniform prefactor `a(𝒯) = sup {a_ν | ν ∈ 𝒯_C}` across the negative-drift team. -/
noncomputable def teamA {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) (C : Fin d → ℝ)
    (X₀ : Fin d → ℝ) (β : ℝ) : ℝ :=
  sSup ((fun ν ↦ dieOutA ν X₀ β) '' negTeam S C)

/-- Definitional unfolding of `teamA`. -/
theorem teamA_def {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) (C : Fin d → ℝ)
    (X₀ : Fin d → ℝ) (β : ℝ) :
    teamA S C X₀ β = sSup ((fun ν ↦ dieOutA ν X₀ β) '' negTeam S C) := by
  rfl

/-- Uniform exponential decay rate `b(𝒯) = inf {b_ν | ν ∈ 𝒯_C}` across the negative-drift team. -/
noncomputable def teamB {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) (C : Fin d → ℝ) : ℝ :=
  sInf ((fun ν ↦ dieOutB ν C) '' negTeam S C)

/-- Definitional unfolding of `teamB`. -/
theorem teamB_def {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) (C : Fin d → ℝ) :
    teamB S C = sInf ((fun ν ↦ dieOutB ν C) '' negTeam S C) := by
  rfl

/-- The set `𝒦` of kernel coordinates of `Sᵀ`: coordinates `j` for which some null vector `ν` of
`Sᵀ` has `ν j ≠ 0`. -/
def kernelCoords {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) : Set (Fin d) :=
  {j | ∃ ν ∈ nullSpace S, ν j ≠ 0}

/-- Definitional unfolding of `kernelCoords`. -/
theorem kernelCoords_def {d d' : ℕ} (S : Matrix (Fin d) (Fin d') ℝ) :
    kernelCoords S = {j | ∃ ν ∈ nullSpace S, ν j ≠ 0} := by
  rfl

@[simp, grind =]
theorem mem_kernelCoords_iff {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ} {j : Fin d} :
    j ∈ kernelCoords S ↔ ∃ ν ∈ nullSpace S, ν j ≠ 0 := by
  rfl

/-- Equivalent characterization of kernel coordinates via strictly positive entry `0 < ν j`. -/
theorem mem_kernelCoords_iff_exists_pos {d d' : ℕ} {S : Matrix (Fin d) (Fin d') ℝ} {j : Fin d} :
    j ∈ kernelCoords S ↔ ∃ ν ∈ nullSpace S, ν ≠ 0 ∧ 0 < ν j := by
  constructor
  · rintro ⟨ν, hν, hne⟩
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · refine ⟨-ν, (nullSpace S).neg_mem hν, ?_, by simp [hneg]⟩
      intro h0
      have : ν j = 0 := by simpa using congrArg (fun f : Fin d → ℝ ↦ f j) h0
      exact hne this
    · refine ⟨ν, hν, ?_, hpos⟩
      intro h0
      have : ν j = 0 := congrArg (fun f : Fin d → ℝ ↦ f j) h0
      exact hne this
  · rintro ⟨ν, hν, _, hpos⟩
    exact ⟨ν, hν, hpos.ne'⟩

end DieOutTeamDefs

end Papers.arxiv_2203_01432
